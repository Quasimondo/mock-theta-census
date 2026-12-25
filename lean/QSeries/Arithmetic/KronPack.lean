module

public import QSeries.Arithmetic.KronList
import Mathlib.Tactic
import Mathlib.Data.List.GetD

/-!
# A faster form of the Kronecker-list check

`QSeries.KronList.check` computes the coefficient `f_k(2^B)` of `T^k` for each `k` by a
convolution of lists. `check2` packs the `T`-coefficients once more, at `2^C`: one product of two
large integers per pair gives all `f_k(2^B)` as balanced digits (`dl C K`), valid when twice the
`ℓ¹`-norm bound `S` is below `2^C`; the per-coefficient norm bounds are replaced by one uniform
bound, and the degree conditions by maximal lengths; values and digits are computed in `ℕ` where
possible (`evF`, `dlF`). Soundness: `check2_sound`.
-/

@[expose] public section

open Polynomial Finset QSeries.KronInt

namespace QSeries.KronList

/-- The maximal length of the lists in a list. -/
def mlen : List (List ℤ) → ℕ
  | [] => 0
  | a :: l => max a.length (mlen l)

lemma length_le_mlen {l : List (List ℤ)} {a : List ℤ} (h : a ∈ l) : a.length ≤ mlen l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [mlen]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- `Σ lᵢ` in `ℕ`. -/
def lsum : List ℕ → ℕ
  | [] => 0
  | a :: l => a + lsum l

lemma getD_le_lsum (l : List ℕ) (i : ℕ) : l.getD i 0 ≤ lsum l := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    rcases i with _ | i
    · simp [lsum]
    · simpa [lsum] using (ih i).trans (Nat.le_add_left _ _)

lemma rsN_getD_le_lsum (l : List ℕ) (n : ℕ) : rsN (fun i ↦ l.getD i 0) n ≤ lsum l := by
  induction l generalizing n with
  | nil =>
    induction n with
    | zero => simp [rsN]
    | succ n ih => simpa [rsN] using ih
  | cons a l ih =>
    rcases n with _ | n
    · simp [rsN]
    · have e : ∀ m, rsN (fun i ↦ (a :: l).getD i 0) (m + 1) =
          a + rsN (fun i ↦ l.getD i 0) m := by
        intro m
        induction m with
        | zero => simp [rsN]
        | succ m ihm => rw [rsN, ihm, rsN]; simp; ring
      rw [e, lsum]
      exact Nat.add_le_add_left (ih n) _

lemma tbP_le (aa : List (List ℕ × List ℕ)) (ca k : ℕ) :
    tbP aa ca k ≤ (aa.map fun pq ↦ lsum pq.1 * lsum pq.2).sum + ca := by
  rw [tbP]
  refine Nat.add_le_add (List.sum_le_sum fun pq _ ↦ ?_) (by split_ifs <;> omega)
  calc rsN (fun i ↦ pq.1.getD i 0 * pq.2.getD (k - i) 0) (k + 1)
      ≤ rsN (fun i ↦ pq.1.getD i 0 * lsum pq.2) (k + 1) := by
        rw [rsN_eq, rsN_eq]
        exact sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (getD_le_lsum _ _)
    _ = rsN (fun i ↦ pq.1.getD i 0) (k + 1) * lsum pq.2 := by
        rw [rsN_eq, rsN_eq, sum_mul]
    _ ≤ lsum pq.1 * lsum pq.2 := Nat.mul_le_mul_right _ (rsN_getD_le_lsum _ _)

lemma getD_dl (B : ℕ) : ∀ (n : ℕ) (w : ℤ) (i : ℕ), i < n → (dl B n w).getD i 0 = digit B i w
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, w, 0, _ => by simp [dl, digit]
  | n + 1, w, i + 1, h => by
    simp only [dl, List.getD_cons_succ]
    rw [getD_dl B n _ i (by omega), digit]

/-- The values of all `T`-coefficients, packed at `2^C`, combined. -/
def packF (C : ℕ) (pp : List (List ℤ × List ℤ)) (cv : ℤ) : ℤ :=
  (pp.map fun pq ↦ ev C pq.1 * ev C pq.2).sum - cv

/-- The bound for the packed convolution. -/
def packS (pp : List (List ℤ × List ℤ)) (cv : ℤ) : ℕ :=
  (pp.map fun pq ↦ asum pq.1 * asum pq.2).sum + cv.natAbs

lemma coeff_lp_mul (a b : List ℤ) (k : ℕ) :
    (lp a * lp b).coeff k = rs (fun i ↦ a.getD i 0 * b.getD (k - i) 0) (k + 1) := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, rs_eq]
  simp [coeff_lp]

lemma fvP_eq_digit {C K : ℕ} {pp : List (List ℤ × List ℤ)} {cv : ℤ}
    (hS : 2 * packS pp cv < 2 ^ C) {k : ℕ} (hk : k < K) :
    fvP pp cv k = (dl C K (packF C pp cv)).getD k 0 := by
  set G : ℤ[X] := (pp.map fun pq ↦ lp pq.1 * lp pq.2).sum - Polynomial.C cv
  have hc : ∀ j, G.coeff j = fvP pp cv j := by
    intro j
    rw [fvP, coeff_sub, coeff_C, ← lcoeff_apply, map_list_sum, List.map_map]
    congr 1
    · congr 1
      refine List.map_congr_left fun pq _ ↦ ?_
      simp [coeff_lp_mul]
  have htl : tl K G ≤ packS pp cv := by
    refine (tl_sub K _ _).trans (Nat.add_le_add ?_ ?_)
    · refine (tl_list_sum K _).trans ?_
      rw [List.map_map]
      exact List.sum_le_sum fun pq _ ↦ (tl_mul K _ _).trans
        (Nat.mul_le_mul (tl_lp K _) (tl_lp K _))
    · have := tl_C_mul K cv 1
      rw [mul_one] at this
      rw [this]
      exact (Nat.mul_le_mul_left _ (tl_one K)).trans (by simp)
  have hev : G.eval (2 ^ C) = packF C pp cv := by
    rw [packF, eval_sub, eval_C, ← coe_evalRingHom, map_list_sum, List.map_map]
    congr 2
    refine List.map_congr_left fun pq _ ↦ ?_
    simp [lp_eval]
  rw [← hc, getD_dl C K _ k hk]
  refine coeff_eq_digit K G _ (fun i hi ↦ ?_) (by rw [hev]) k hk
  have h1 := abs_coeff_le_tl G hi
  have h2 : (2 * packS pp cv : ℤ) < 2 ^ C := by exact_mod_cast hS
  have h3 : (tl K G : ℤ) ≤ packS pp cv := by exact_mod_cast htl
  linarith

/-! ### Kernel-friendly evaluation and digits

Values of lists with entries of both signs are computed as a difference of two natural numbers
(`evF`), and digit lists through an offset in `ℕ` (`dlF`); in the kernel this avoids chains of
unevaluated negative integers. Only `evF = ev` is needed; `dlF` is any list of length `n`, its use
is justified by the check `evF B (dlF B n w) = w`. -/

/-- `Σ lᵢ 2^{Bi}` in `ℕ`. -/
def evN (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => a + 2 ^ B * evN B l

/-- `ev` as a difference of two values in `ℕ`. -/
def evF (B : ℕ) (l : List ℤ) : ℤ :=
  (evN B (l.map Int.toNat) : ℤ) - evN B (l.map fun a ↦ (-a).toNat)

lemma evF_eq (B : ℕ) (l : List ℤ) : evF B l = ev B l := by
  induction l with
  | nil => simp [evF, evN, ev]
  | cons a l ih =>
    rw [evF] at ih ⊢
    simp only [List.map_cons, evN, ev, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← ih]
    have h1 : ((a.toNat : ℕ) : ℤ) - ((-a).toNat : ℕ) = a := by omega
    linear_combination h1

/-- Digits `((u / 2^{Bi}) mod 2^B) − 2^{B−1}`, `i < n`. -/
def dlN (B : ℕ) : ℕ → ℕ → List ℤ
  | 0, _ => []
  | n + 1, u => (((u % 2 ^ B : ℕ) : ℤ) - 2 ^ (B - 1)) :: dlN B n (u / 2 ^ B)

/-- Balanced digits through the offset `Σ_{i<n} 2^{B−1} 2^{Bi}`. -/
def dlF (B n : ℕ) (w : ℤ) : List ℤ :=
  dlN B n (w + evN B (List.replicate n (2 ^ (B - 1)))).toNat

lemma length_dlN (B : ℕ) : ∀ n u, (dlN B n u).length = n
  | 0, _ => rfl
  | n + 1, u => by simp [dlN, length_dlN B n]

lemma length_dlF (B n : ℕ) (w : ℤ) : (dlF B n w).length = n := length_dlN B n _

/-- **Division check** with any list `D` of digits. -/
theorem eq_mul_of_eval_list {B L : ℕ} {f P : ℤ[X]} {w : ℤ} {D : List ℤ}
    (hw : f.eval (2 ^ B) = P.eval (2 ^ B) * w) (hrec : ev B D = w)
    (hb : 2 * (tl L f + tl L P * asum D) < 2 ^ B)
    (hdegf : ∀ i, L ≤ i → f.coeff i = 0) (hdegP : ∀ i, L + 1 ≤ i + D.length → P.coeff i = 0) :
    f = P * lp D := by
  rw [← sub_eq_zero]
  refine eq_zero_of_eval (L := L) (B := B) ?_ (fun i hi ↦ ?_) ?_
  · refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 ((tl_sub L _ _).trans
      (Nat.add_le_add_left ((tl_mul L _ _).trans (Nat.mul_le_mul_left _ (tl_lp L _))) _))) hb
  · rw [coeff_sub, hdegf i hi, zero_sub, neg_eq_zero, coeff_mul]
    refine sum_eq_zero fun j hj ↦ ?_
    rw [mem_antidiagonal] at hj
    by_cases h : L + 1 ≤ j.1 + D.length
    · rw [hdegP _ h, zero_mul]
    · rw [coeff_lp_eq_zero (by omega), mul_zero]
  · rw [eval_sub, eval_mul, lp_eval, hrec, hw, sub_self]

/-- `pk` with `evF`. -/
def pkF (B : ℕ) (pairs : List (List (List ℤ) × List (List ℤ))) : List (List ℤ × List ℤ) :=
  pairs.map fun pq ↦ (pq.1.map (evF B), pq.2.map (evF B))

lemma pkF_eq (B : ℕ) (pairs : List (List (List ℤ) × List (List ℤ))) :
    pkF B pairs = pk B pairs := by
  have : evF B = ev B := funext (evF_eq B)
  simp [pkF, pk, this]

/-- `packF` with `evF`. -/
def packFF (C : ℕ) (pp : List (List ℤ × List ℤ)) (cv : ℤ) : ℤ :=
  (pp.map fun pq ↦ evF C pq.1 * evF C pq.2).sum - cv

lemma packFF_eq (C : ℕ) (pp : List (List ℤ × List ℤ)) (cv : ℤ) :
    packFF C pp cv = packF C pp cv := by
  have : evF C = ev C := funext (evF_eq C)
  simp [packFF, packF, this]

/-- One coefficient, with the digit `f` of the packed product given. -/
def chk2 (B n : ℕ) (ds : List ℤ) (tbU : ℕ) (pv : ℤ) (pa : ℕ) (k : ℕ) : Bool :=
  (fun f : ℤ ↦ (fun w : ℤ ↦ (fun D : List ℤ ↦ f == pv * w && evF B D == w &&
    decide (2 * (tbU + pa * asum D) < 2 ^ B)) (dlF B n w)) (f / pv)) (ds.getD k 0)

/-- **The faster check.** -/
def check2 (B C n L K : ℕ) (pairs : List (List (List ℤ) × List (List ℤ))) (c Φ : List ℤ) :
    Bool :=
  (fun (pp : List (List ℤ × List ℤ)) (cv : ℤ) ↦
    decide (1 ≤ K) && decide (c.length ≤ L) && decide (Φ.length + n ≤ L + 1) &&
    pairs.all (fun pq ↦ decide (pq.1.length + pq.2.length ≤ K + 1) &&
      decide (mlen pq.1 + mlen pq.2 ≤ L + 1)) &&
    decide (2 * packS pp cv < 2 ^ C) &&
    (List.range K).all (chk2 B n (dl C K (packFF C pp cv))
      (((ak pairs).map (fun pq ↦ lsum pq.1 * lsum pq.2)).sum + asum c) (evF B Φ) (asum Φ)))
    (pkF B pairs) (evF B c)

/-- **Soundness of `check2`.** For every `x` with `Φ(x) = 0` in a commutative ring and every
`t`: `Σ_s 𝐏_s(x, t) 𝐐_s(x, t) = c(x)`. -/
theorem check2_sound {B C n L K : ℕ} {pairs : List (List (List ℤ) × List (List ℤ))}
    {c Φ : List ℤ} (h : check2 B C n L K pairs c Φ = true) {D : Type*} [CommRing D] (x t : D)
    (hx : (lp Φ).eval₂ (Int.castRingHom D) x = 0) :
    (pairs.map fun pq ↦ evT pq.1 x t * evT pq.2 x t).sum = (lp c).eval₂ (Int.castRingHom D) x := by
  simp only [check2, pkF_eq, evF_eq, packFF_eq, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hK, hc⟩, hΦ⟩, hpl⟩, hS⟩, hk⟩ := h
  have hpl2 : ∀ pq ∈ pairs, ∀ a ∈ pq.1, ∀ b ∈ pq.2, a.length + b.length ≤ L + 1 :=
    fun pq hpq a ha b hb ↦
      (Nat.add_le_add (length_le_mlen ha) (length_le_mlen hb)).trans (hpl pq hpq).2
  -- degrees
  have hdeg : ∀ k i, L ≤ i → (Fk pairs c k).coeff i = 0 := by
    intro k i hi
    rw [Fk, coeff_sub, ← lcoeff_apply, map_list_sum, List.map_map]
    rw [List.sum_eq_zero fun y hy ↦ ?_]
    · split_ifs
      · rw [coeff_lp_eq_zero (by omega), sub_zero]
      · simp
    obtain ⟨pq, hpq, rfl⟩ := List.mem_map.1 hy
    simp only [Function.comp_apply, lcoeff_apply, finsetSum_coeff]
    refine sum_eq_zero fun j _ ↦ ?_
    by_cases h1 : j < pq.1.length
    · by_cases h2 : k - j < pq.2.length
      · exact coeff_lp_mul_eq_zero (by
          have := hpl2 pq hpq _ (lp_getD_mem h1) _ (lp_getD_mem h2); omega)
      · rw [List.getD_eq_default pq.2 _ (by omega), lp_nil, mul_zero, coeff_zero]
    · rw [List.getD_eq_default pq.1 _ (by omega), lp_nil, zero_mul, coeff_zero]
  -- each coefficient is a multiple of `lp Φ`
  have hcoef : ∀ k, ∃ W : ℤ[X], Fk pairs c k = lp Φ * W ∧ (K ≤ k → W = 0) := by
    intro k
    by_cases hkK : k < K
    · have h1 := hk k (List.mem_range.2 hkK)
      simp only [chk2, evF_eq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
      rw [← fvP_eq_digit hS hkK, fvP_pk] at h1
      obtain ⟨⟨hdiv, hrec⟩, hbd⟩ := h1
      refine ⟨_, eq_mul_of_eval_list (L := L) ?_ hrec ((Nat.mul_le_mul_left 2 (Nat.add_le_add
        ((Fk_tl L pairs c k).trans ?_) (Nat.mul_le_mul_right _ (tl_lp L Φ)))).trans_lt hbd)
        (hdeg k) (fun i hi ↦ coeff_lp_eq_zero (by rw [length_dlF] at hi; omega)),
        fun h ↦ absurd h (by omega)⟩
      · rw [Fk_eval, lp_eval]; exact hdiv
      · rw [← tbP_ak]; exact tbP_le _ _ _
    · refine ⟨0, ?_, fun _ ↦ rfl⟩
      rw [mul_zero, Fk, ite_eq_right (by omega), sub_zero]
      refine List.sum_eq_zero fun y hy ↦ ?_
      obtain ⟨pq, hpq, rfl⟩ := List.mem_map.1 hy
      refine sum_eq_zero fun j hj ↦ ?_
      have hj := mem_range.1 hj
      have hl := (hpl pq hpq).1
      by_cases h1 : j < pq.1.length
      · rw [List.getD_eq_default pq.2 _ (by omega), lp_nil, mul_zero]
      · rw [List.getD_eq_default pq.1 _ (by omega), lp_nil, zero_mul]
  choose W hW hW0 using hcoef
  have hGW : (pairs.map fun pq ↦ T2 pq.1 * T2 pq.2).sum - Polynomial.C (lp c) =
      Polynomial.C (lp Φ) * ∑ k ∈ range K, Polynomial.C (W k) * X ^ k := by
    refine AddMonoidAlgebra.coeff_inj.1 (Finsupp.ext fun k ↦ ?_)
    rw [coeff_G, hW, coeff_C_mul, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    by_cases hkK : k < K
    · rw [sum_eq_single k (fun j _ hj ↦ ite_eq_right (Ne.symm hj))
        (fun h ↦ absurd (mem_range.2 hkK) h), ite_eq_left rfl]
    · rw [sum_eq_zero fun j hj ↦ ite_eq_right (by have := mem_range.1 hj; omega),
        hW0 k (by omega)]
  have e := congrArg (fun F ↦ (F.map (eval₂RingHom (Int.castRingHom D) x)).eval t) hGW
  simp only [Polynomial.map_sub, Polynomial.map_mul, map_C, eval_sub, eval_mul, eval_C,
    coe_eval₂RingHom, hx, zero_mul] at e
  rw [← sub_eq_zero, ← e, ← coe_mapRingHom, map_list_sum, ← coe_evalRingHom, map_list_sum,
    List.map_map, List.map_map]
  congr 2
  refine List.map_congr_left fun pq _ ↦ ?_
  simp [T2_map_eval]

end QSeries.KronList
