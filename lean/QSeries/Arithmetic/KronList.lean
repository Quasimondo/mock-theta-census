module

public import QSeries.Arithmetic.KronInt
public import Mathlib.NumberTheory.Divisors
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Tactic
import Mathlib.Data.List.GetD

/-!
# Kernel-checked polynomial identities modulo a polynomial, by Kronecker substitution

Polynomials over `ℤ` are given as coefficient lists (`lp`), their values at `2^B` are computable
(`ev`), and so are bounds for their truncated `ℓ¹` norms (`asum`).

* `eq_mul_of_eval`: if `f(2^B) = P(2^B)·w`, the balanced base-`2^B` digits of `w` (`dl B n w`)
  give back `w`, and `2(tl f + tl P · Σ|digits|) < 2^B`, then `f = P·W` with `W` the digit
  polynomial (degrees below `L`). The quotient `W` need not be stored.
* `check` and `check_sound`: an identity `Σ_s 𝐏_s 𝐐_s ≡ c (mod Φ)` between polynomials in `T`
  whose coefficients are integer polynomials in `x` (lists of lists) is checked coefficient by
  coefficient in `T`, each by one division of large integers; it then holds at every `x` with
  `Φ(x) = 0` in every commutative ring.
* `eq_zero_of_eval`: `f = 0` from `f(2^B) = 0` and `2 tl f < 2^B` (degrees below `L`).
-/

@[expose] public section

open Polynomial Finset QSeries.KronInt

namespace QSeries.KronList

/-! ### Coefficient lists -/

/-- The polynomial `Σ lᵢ Xⁱ` of a coefficient list. -/
noncomputable def lp : List ℤ → ℤ[X]
  | [] => 0
  | a :: l => C a + X * lp l

/-- The value of `lp l` at `2^B`, computably. -/
def ev (B : ℕ) : List ℤ → ℤ
  | [] => 0
  | a :: l => a + 2 ^ B * ev B l

/-- `Σ |lᵢ|`. -/
def asum : List ℤ → ℕ
  | [] => 0
  | a :: l => a.natAbs + asum l

@[simp] lemma lp_nil : lp [] = 0 := rfl

lemma lp_eval (B : ℕ) (l : List ℤ) : (lp l).eval (2 ^ B) = ev B l := by
  induction l with
  | nil => simp [ev]
  | cons a l ih => simp [lp, ev, ih]

lemma coeff_lp (l : List ℤ) (i : ℕ) : (lp l).coeff i = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    rcases i with _ | i
    · simp [lp]
    · rw [lp, coeff_add, coeff_C, coeff_X_mul, ih]; simp

lemma coeff_lp_eq_zero {l : List ℤ} {i : ℕ} (h : l.length ≤ i) : (lp l).coeff i = 0 := by
  rw [coeff_lp, List.getD_eq_default _ _ h]

lemma tl_lp (L : ℕ) (l : List ℤ) : tl L (lp l) ≤ asum l := by
  induction l generalizing L with
  | nil => simp [asum]
  | cons a l ih =>
    rw [lp, asum]
    refine (tl_add L _ _).trans (Nat.add_le_add ?_ ((tl_X_mul L _).trans (ih L)))
    have e := tl_C_mul L a 1
    rw [mul_one] at e
    rw [e]
    exact (Nat.mul_le_mul_left _ (tl_one L)).trans (by simp)

lemma lp_eval₂ {D : Type*} [CommRing D] (x : D) (a : ℤ) (l : List ℤ) :
    (lp (a :: l)).eval₂ (Int.castRingHom D) x = a + x * (lp l).eval₂ (Int.castRingHom D) x := by
  rw [lp, eval₂_add, eval₂_C, eval₂_mul, eval₂_X]; rfl

/-- `C a · X^e` as a list. -/
def mono (e : ℕ) (a : ℤ) : List ℤ := List.replicate e 0 ++ [a]

lemma lp_mono (e : ℕ) (a : ℤ) : lp (mono e a) = C a * X ^ e := by
  induction e with
  | zero => simp [mono, lp]
  | succ e ih =>
    rw [mono, List.replicate_succ, List.cons_append, lp, ← mono, ih]
    simp; ring

/-- The coefficient `k` of a product, by coefficient lists. -/
lemma coeff_lp_mul_eq_zero {a b : List ℤ} {i : ℕ} (h : a.length + b.length ≤ i + 1) :
    (lp a * lp b).coeff i = 0 := by
  rw [coeff_mul]
  refine sum_eq_zero fun j hj ↦ ?_
  rw [mem_antidiagonal] at hj
  by_cases ha : a.length ≤ j.1
  · rw [coeff_lp_eq_zero ha, zero_mul]
  · rw [coeff_lp_eq_zero (l := b) (by omega), mul_zero]

/-! ### Balanced digits as a list -/

/-- The first `n` balanced base-`2^B` digits of `w`. -/
def dl (B : ℕ) : ℕ → ℤ → List ℤ
  | 0, _ => []
  | n + 1, w => bal B w :: dl B n ((w - bal B w) / 2 ^ B)

lemma length_dl (B n : ℕ) (w : ℤ) : (dl B n w).length = n := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp [dl, ih]

/-! ### Identities from values at `2^B` -/

/-- `f = 0` from `f(2^B) = 0`, `2 tl L f < 2^B` and `fᵢ = 0` for `i ≥ L`. -/
theorem eq_zero_of_eval {B L : ℕ} {f : ℤ[X]} (hb : 2 * tl L f < 2 ^ B)
    (hdeg : ∀ i, L ≤ i → f.coeff i = 0) (h0 : f.eval (2 ^ B) = 0) : f = 0 := by
  ext i
  rw [coeff_zero]
  by_cases hi : i < L
  · refine coeff_eq_zero_of_dvd (B := B) (L := L) (fun j hj ↦ ?_) (by rw [h0]; exact dvd_zero _)
      i hi
    have := abs_coeff_le_tl f hj
    have h2 : (2 * tl L f : ℤ) < 2 ^ B := by exact_mod_cast hb
    linarith
  · exact hdeg i (by omega)

/-- **Division check.** If `f(2^B) = P(2^B)·w`, the digits `dl B n w` give back `w`, the bound
holds and the degrees are below `L`, then `f = P · lp (dl B n w)`. -/
theorem eq_mul_of_eval {B L n : ℕ} {f P : ℤ[X]} {w : ℤ}
    (hw : f.eval (2 ^ B) = P.eval (2 ^ B) * w) (hrec : ev B (dl B n w) = w)
    (hb : 2 * (tl L f + tl L P * asum (dl B n w)) < 2 ^ B)
    (hdegf : ∀ i, L ≤ i → f.coeff i = 0) (hdegP : ∀ i, L + 1 ≤ i + n → P.coeff i = 0) :
    f = P * lp (dl B n w) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_eval (L := L) (B := B) ?_ (fun i hi ↦ ?_) ?_
  · refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 ((tl_sub L _ _).trans
      (Nat.add_le_add_left ((tl_mul L _ _).trans (Nat.mul_le_mul_left _ (tl_lp L _))) _))) hb
  · rw [coeff_sub, hdegf i hi, zero_sub, neg_eq_zero, coeff_mul]
    refine sum_eq_zero fun j hj ↦ ?_
    rw [mem_antidiagonal] at hj
    by_cases h : L + 1 ≤ j.1 + n
    · rw [hdegP _ h, zero_mul]
    · rw [coeff_lp_eq_zero (by rw [length_dl]; omega), mul_zero]
  · rw [eval_sub, eval_mul, lp_eval, hrec, hw, sub_self]

/-! ### Polynomials in `T` with coefficients in `ℤ[x]` -/

/-- `Σ_{m<n} f m` computably. -/
def rs (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => rs f n + f n

lemma rs_eq (f : ℕ → ℤ) (n : ℕ) : rs f n = ∑ m ∈ range n, f m := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rs, ih, sum_range_succ]

/-- `Σ_{m<n} f m` in `ℕ`, computably. -/
def rsN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => rsN f n + f n

lemma rsN_eq (f : ℕ → ℕ) (n : ℕ) : rsN f n = ∑ m ∈ range n, f m := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rsN, ih, sum_range_succ]

/-- `𝐏 = Σ_i C (lp Pᵢ) Tⁱ`. -/
noncomputable def T2 (P : List (List ℤ)) : ℤ[X][X] :=
  ∑ i ∈ range P.length, C (lp (P.getD i [])) * X ^ i

lemma coeff_T2 (P : List (List ℤ)) (k : ℕ) : (T2 P).coeff k = lp (P.getD k []) := by
  rw [T2, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hk : k < P.length
  · rw [sum_eq_single k (fun j _ hj ↦ ite_eq_right (Ne.symm hj))
      (fun h ↦ absurd (mem_range.2 hk) h), ite_eq_left rfl]
  · rw [sum_eq_zero fun j hj ↦ ite_eq_right (by have := mem_range.1 hj; omega),
      List.getD_eq_default _ _ (by omega), lp_nil]

/-- `𝐏(x, t) = Σ_i Pᵢ(x) tⁱ` in a commutative ring. -/
noncomputable def evT {D : Type*} [CommRing D] (P : List (List ℤ)) (x t : D) : D :=
  ∑ i ∈ range P.length, (lp (P.getD i [])).eval₂ (Int.castRingHom D) x * t ^ i

lemma T2_map_eval {D : Type*} [CommRing D] (P : List (List ℤ)) (x t : D) :
    ((T2 P).map (eval₂RingHom (Int.castRingHom D) x)).eval t = evT P x t := by
  rw [T2, evT, Polynomial.map_sum, eval_finsetSum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, eval_mul, eval_C, eval_pow, eval_X,
    coe_eval₂RingHom]

/-- The coefficient of `T^k` in `Σ_s 𝐏_s 𝐐_s − c`, value at `2^B`. -/
def fv (B : ℕ) (pairs : List (List (List ℤ) × List (List ℤ))) (c : List ℤ) (k : ℕ) : ℤ :=
  (pairs.map fun pq ↦ rs (fun i ↦ ev B (pq.1.getD i []) * ev B (pq.2.getD (k - i) [])) (k + 1)).sum
    - if k = 0 then ev B c else 0

/-- A bound for its truncated `ℓ¹` norm. -/
def tb (pairs : List (List (List ℤ) × List (List ℤ))) (c : List ℤ) (k : ℕ) : ℕ :=
  (pairs.map fun pq ↦ rsN (fun i ↦ asum (pq.1.getD i []) * asum (pq.2.getD (k - i) []))
    (k + 1)).sum + if k = 0 then asum c else 0

/-- `fv` from the values `ev B` of all coefficients, computed once (`pk`). -/
def fvP (pp : List (List ℤ × List ℤ)) (cv : ℤ) (k : ℕ) : ℤ :=
  (pp.map fun pq ↦ rs (fun i ↦ pq.1.getD i 0 * pq.2.getD (k - i) 0) (k + 1)).sum
    - if k = 0 then cv else 0

/-- `tb` from the norms `asum` of all coefficients, computed once (`ak`). -/
def tbP (aa : List (List ℕ × List ℕ)) (ca : ℕ) (k : ℕ) : ℕ :=
  (aa.map fun pq ↦ rsN (fun i ↦ pq.1.getD i 0 * pq.2.getD (k - i) 0) (k + 1)).sum
    + if k = 0 then ca else 0

/-- The values at `2^B` of all coefficients. -/
def pk (B : ℕ) (pairs : List (List (List ℤ) × List (List ℤ))) : List (List ℤ × List ℤ) :=
  pairs.map fun pq ↦ (pq.1.map (ev B), pq.2.map (ev B))

/-- The norms of all coefficients. -/
def ak (pairs : List (List (List ℤ) × List (List ℤ))) : List (List ℕ × List ℕ) :=
  pairs.map fun pq ↦ (pq.1.map asum, pq.2.map asum)

lemma fvP_pk (B : ℕ) (pairs : List (List (List ℤ) × List (List ℤ))) (c : List ℤ) (k : ℕ) :
    fvP (pk B pairs) (ev B c) k = fv B pairs c k := by
  rw [fvP, fv, pk, List.map_map]
  congr 2
  refine List.map_congr_left fun pq _ ↦ ?_
  have e : (0 : ℤ) = ev B [] := rfl
  simp only [Function.comp_apply]
  rw [e]
  simp only [List.getD_map]

lemma tbP_ak (pairs : List (List (List ℤ) × List (List ℤ))) (c : List ℤ) (k : ℕ) :
    tbP (ak pairs) (asum c) k = tb pairs c k := by
  rw [tbP, tb, ak, List.map_map]
  congr 2
  refine List.map_congr_left fun pq _ ↦ ?_
  have e : (0 : ℕ) = asum [] := rfl
  simp only [Function.comp_apply]
  rw [e]
  simp only [List.getD_map]

/-- The check of one coefficient: `w = f_k(2^B)/Φ(2^B)` is exact, its digits give it back, and
the bound holds (`pv = Φ(2^B)`, `pa = asum Φ`). -/
def chkK (B n : ℕ) (pp : List (List ℤ × List ℤ)) (aa : List (List ℕ × List ℕ)) (cv : ℤ)
    (ca : ℕ) (pv : ℤ) (pa : ℕ) (k : ℕ) : Bool :=
  let f := fvP pp cv k
  let w := f / pv
  let ds := dl B n w
  f == pv * w && ev B ds == w && decide (2 * (tbP aa ca k + pa * asum ds) < 2 ^ B)

/-- The whole check of `Σ_s 𝐏_s 𝐐_s ≡ c (mod Φ)`: lengths, and every coefficient `k < K`. -/
def check (B n L K : ℕ) (pairs : List (List (List ℤ) × List (List ℤ))) (c Φ : List ℤ) : Bool :=
  decide (1 ≤ K) && decide (c.length ≤ L) && decide (Φ.length + n ≤ L + 1) &&
    pairs.all (fun pq ↦ decide (pq.1.length + pq.2.length ≤ K + 1) &&
      pq.1.all (fun a ↦ pq.2.all fun b ↦ decide (a.length + b.length ≤ L + 1))) &&
    (List.range K).all (chkK B n (pk B pairs) (ak pairs) (ev B c) (asum c) (ev B Φ) (asum Φ))

/-- The coefficient of `T^k` in `Σ_s 𝐏_s 𝐐_s − c`. -/
noncomputable def Fk (pairs : List (List (List ℤ) × List (List ℤ))) (c : List ℤ) (k : ℕ) : ℤ[X] :=
  (pairs.map fun pq ↦ ∑ i ∈ range (k + 1), lp (pq.1.getD i []) * lp (pq.2.getD (k - i) [])).sum
    - if k = 0 then lp c else 0

lemma coeff_G (pairs : List (List (List ℤ) × List (List ℤ))) (c : List ℤ) (k : ℕ) :
    ((pairs.map fun pq ↦ T2 pq.1 * T2 pq.2).sum - C (lp c)).coeff k = Fk pairs c k := by
  rw [coeff_sub, coeff_C, Fk]
  congr 1
  rw [← lcoeff_apply, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun pq _ ↦ ?_
  simp [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_T2]

lemma Fk_eval (B : ℕ) (pairs : List (List (List ℤ) × List (List ℤ))) (c : List ℤ) (k : ℕ) :
    (Fk pairs c k).eval (2 ^ B) = fv B pairs c k := by
  rw [Fk, fv, eval_sub, ← coe_evalRingHom, map_list_sum, List.map_map]
  congr 1
  · congr 1
    refine List.map_congr_left fun pq _ ↦ ?_
    simp [eval_finsetSum, lp_eval, rs_eq]
  · split_ifs <;> simp [lp_eval]

lemma tl_list_sum (L : ℕ) (l : List ℤ[X]) : tl L l.sum ≤ (l.map (tl L)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simpa using (tl_add L _ _).trans (Nat.add_le_add_left ih _)

lemma Fk_tl (L : ℕ) (pairs : List (List (List ℤ) × List (List ℤ))) (c : List ℤ) (k : ℕ) :
    tl L (Fk pairs c k) ≤ tb pairs c k := by
  rw [Fk, tb]
  refine (tl_sub L _ _).trans (Nat.add_le_add ?_ ?_)
  · refine (tl_list_sum L _).trans ?_
    rw [List.map_map]
    refine List.sum_le_sum fun pq _ ↦ ?_
    simp only [Function.comp_apply, rsN_eq]
    exact (tl_sum L _ _).trans (sum_le_sum fun i _ ↦ (tl_mul L _ _).trans
      (Nat.mul_le_mul (tl_lp L _) (tl_lp L _)))
  · split_ifs <;> simp [tl_lp]

lemma lp_getD_mem {P : List (List ℤ)} {i : ℕ} (h : i < P.length) : P.getD i [] ∈ P := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

/-- **Soundness of `check`.** For every `x` with `Φ(x) = 0` in a commutative ring and every `t`:
`Σ_s 𝐏_s(x, t) 𝐐_s(x, t) = c(x)`. -/
theorem check_sound {B n L K : ℕ} {pairs : List (List (List ℤ) × List (List ℤ))} {c Φ : List ℤ}
    (h : check B n L K pairs c Φ = true) {D : Type*} [CommRing D] (x t : D)
    (hx : (lp Φ).eval₂ (Int.castRingHom D) x = 0) :
    (pairs.map fun pq ↦ evT pq.1 x t * evT pq.2 x t).sum = (lp c).eval₂ (Int.castRingHom D) x := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hK, hc⟩, hΦ⟩, hpl⟩, hk⟩ := h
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
          have := ((hpl pq hpq).2 _ (lp_getD_mem h1)) _ (lp_getD_mem h2); omega)
      · rw [List.getD_eq_default pq.2 _ (by omega), lp_nil, mul_zero, coeff_zero]
    · rw [List.getD_eq_default pq.1 _ (by omega), lp_nil, zero_mul, coeff_zero]
  -- each coefficient is a multiple of `lp Φ`
  have hcoef : ∀ k, ∃ W : ℤ[X], Fk pairs c k = lp Φ * W ∧ (K ≤ k → W = 0) := by
    intro k
    by_cases hkK : k < K
    · have h1 := hk k (List.mem_range.2 hkK)
      simp only [chkK, fvP_pk, tbP_ak, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
      obtain ⟨⟨hdiv, hrec⟩, hbd⟩ := h1
      refine ⟨_, eq_mul_of_eval (L := L) ?_ hrec ((Nat.mul_le_mul_left 2 (Nat.add_le_add
        (Fk_tl L pairs c k) (Nat.mul_le_mul_right _ (tl_lp L Φ)))).trans_lt hbd) (hdeg k)
        (fun i hi ↦ coeff_lp_eq_zero (by omega)), fun h ↦ absurd h (by omega)⟩
      rw [Fk_eval, lp_eval]; exact hdiv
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
  have hGW : (pairs.map fun pq ↦ T2 pq.1 * T2 pq.2).sum - C (lp c) =
      C (lp Φ) * ∑ k ∈ range K, C (W k) * X ^ k := by
    refine AddMonoidAlgebra.coeff_inj.1 (Finsupp.ext fun k ↦ ?_)
    rw [coeff_G, hW, coeff_C_mul, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    by_cases hkK : k < K
    · rw [sum_eq_single k (fun j _ hj ↦ ite_eq_right (Ne.symm hj))
        (fun h ↦ absurd (mem_range.2 hkK) h), ite_eq_left rfl]
    · rw [sum_eq_zero fun j hj ↦ ite_eq_right (by have := mem_range.1 hj; omega), hW0 k (by omega)]
  have e := congrArg (fun F ↦ (F.map (eval₂RingHom (Int.castRingHom D) x)).eval t) hGW
  simp only [Polynomial.map_sub, Polynomial.map_mul, map_C, eval_sub, eval_mul, eval_C,
    coe_eval₂RingHom, hx, zero_mul] at e
  rw [← sub_eq_zero, ← e, ← coe_mapRingHom, map_list_sum, ← coe_evalRingHom, map_list_sum,
    List.map_map, List.map_map]
  congr 2
  refine List.map_congr_left fun pq _ ↦ ?_
  simp [T2_map_eval]

/-! ### Cyclotomic polynomials from a table -/

lemma natDegree_lp_le (l : List ℤ) : (lp l).natDegree ≤ l.length - 1 :=
  natDegree_le_iff_coeff_eq_zero.2 fun N hN ↦ coeff_lp_eq_zero (by
    have : l.length - 1 < N := by exact_mod_cast hN
    omega)

lemma tl_prod {ι : Type*} (L : ℕ) (s : Finset ι) (F : ι → ℤ[X]) :
    tl L (∏ i ∈ s, F i) ≤ ∏ i ∈ s, tl L (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tl_one L
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (tl_mul L _ _).trans (Nat.mul_le_mul_left _ ih)

/-- The check of one entry `r` of a table of cyclotomic polynomials: `Φ_r · Π_{d ∣ r, d < r} Φ_d`
and `X^r − 1` agree at `2^B`, with the bound and the degrees. -/
def cycOK (B : ℕ) (tab : List (List ℤ)) (r : ℕ) : Bool :=
  (Nat.properDivisors r).prod (fun d ↦ ev B (tab.getD d [])) * ev B (tab.getD r []) ==
      2 ^ (B * r) - 1 &&
    decide (2 * ((Nat.properDivisors r).prod (fun d ↦ asum (tab.getD d [])) *
      asum (tab.getD r []) + 2) < 2 ^ B) &&
    decide ((tab.getD r []).length - 1 +
      (Nat.properDivisors r).sum (fun d ↦ (tab.getD d []).length - 1) ≤ r)

/-- A table of cyclotomic polynomials for the odd `r ≤ M`, checked entry by entry (`cycOK`). -/
theorem cyc_of_check {B M : ℕ} {tab : List (List ℤ)}
    (h : ∀ r, r ≤ M → Odd r → cycOK B tab r = true) :
    ∀ r, r ≤ M → Odd r → lp (tab.getD r []) = cyclotomic r ℤ := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro hrM hodd
  have hr0 : 0 < r := hodd.pos
  have hc := h r hrM hodd
  simp only [cycOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨hv, hb⟩, hd⟩ := hc
  have hpd : ∀ d ∈ Nat.properDivisors r, lp (tab.getD d []) = cyclotomic d ℤ := fun d hd ↦ by
    have hdr := Nat.mem_properDivisors.1 hd
    exact ih d hdr.2 (by omega) (Odd.of_dvd_nat hodd hdr.1)
  set P := ∏ d ∈ Nat.properDivisors r, lp (tab.getD d [])
  have hF : lp (tab.getD r []) * P - (X ^ r - 1) = 0 := by
    refine eq_zero_of_eval (L := r + 1) (B := B) ?_ (fun i hi ↦ ?_) ?_
    · refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 ((tl_sub _ _ _).trans (Nat.add_le_add
        ((tl_mul _ _ _).trans (Nat.mul_le_mul (tl_lp _ _) (tl_prod _ _ _)))
        ((tl_sub _ _ _).trans (Nat.add_le_add (tl_X_pow _ _) (tl_one _)))))) ?_
      refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left _
        (prod_le_prod fun d _ ↦ tl_lp (r + 1) (tab.getD d []))) _)) ?_
      rw [mul_comm (asum _)]; exact hb
    · rw [coeff_sub]
      have h1 : (lp (tab.getD r []) * P).coeff i = 0 := by
        refine coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le).trans_lt ?_)
        refine lt_of_le_of_lt (Nat.add_le_add (natDegree_lp_le _)
          ((natDegree_prod_le _ _).trans (sum_le_sum fun d _ ↦ natDegree_lp_le _))) (by omega)
      have h2 : (X ^ r - 1 : ℤ[X]).coeff i = 0 := by
        rw [coeff_sub, coeff_X_pow, coeff_one]
        simp [show i ≠ r by omega, show i ≠ 0 by omega]
      rw [h1, h2, sub_zero]
    · rw [eval_sub, eval_mul, lp_eval, eval_prod, eval_sub, eval_pow, eval_X, eval_one]
      simp only [lp_eval]
      rw [mul_comm, hv, pow_mul]; push_cast; ring
  rw [sub_eq_zero, ← prod_cyclotomic_eq_X_pow_sub_one hr0, ← Nat.cons_self_properDivisors
    hr0.ne', prod_cons] at hF
  rw [show P = ∏ d ∈ Nat.properDivisors r, cyclotomic d ℤ from prod_congr rfl hpd] at hF
  exact mul_right_cancel₀ (prod_ne_zero_iff.2 fun d _ ↦ cyclotomic_ne_zero d ℤ) hF

end QSeries.KronList
