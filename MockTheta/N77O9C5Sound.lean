module

public import MockTheta.N77O9C5Chk
public import MockTheta.N17Sound
import Mathlib.Tactic

/-!
# v278 Corollary 146 (5): soundness of the checker

`n77_o9_chk_sound`: a certificate `C = (h, q, ρ, ρ', ps)` with `n77_o9_chk C = true` gives
`n77_o9_NZ h`. The checker's numbers give: `q` prime, `ρ` of order `2h` in `𝔽_q`, `ρ' = ρ⁻¹`,
the coefficient lists `c_j(ρ)`, `c_j(ρ')` (`n77_o9_cl_sound`), and the identity
`U·A + V·B = c + q·W` between natural numbers with digit bounds; by Kronecker substitution
(`QSeries.Kron.sig_identity`) `U·Ã_h + V·B̃_h = c ≠ 0` in `𝔽_q[T]`, so `Ã_h`, `B̃_h` are coprime
and Theorem 312 (1) (`n77_o9_t312_one`) applies.
-/

@[expose] public section

open Finset Polynomial
open scoped QTheory

namespace MockTheta.N77

open MockTheta.N1 MockTheta.N17 MockTheta.Z2 QSeries.Kron

lemma n77_o9_pr_sound {q : ℕ} (h : n77_o9_pr q = true) : q.Prime := by
  simp only [n77_o9_pr, Bool.and_eq_true] at h
  exact Nat.prime_def_le_sqrt.2 ⟨Nat.le_of_ble_eq_true h.1, fun m hm hs ↦
    n17_prA_sound q 1000 2 h.2 m hm (Nat.le_sqrt.1 hs)⟩

/-- `((a % q : ℕ) : R) = a` if `q = 0` in `R`. -/
lemma n77_o9_cast_mod {R : Type*} [CommRing R] {q : ℕ} (hq0 : (q : R) = 0) (a : ℕ) :
    ((a % q : ℕ) : R) = a := by
  conv_rhs => rw [← Nat.mod_add_div a q]
  rw [Nat.cast_add, Nat.cast_mul, hq0, zero_mul, add_zero]

/-- The coefficient lists. -/
lemma n77_o9_cl_sound {q : ℕ} (hq : 1 ≤ q) {R : Type} [CommRing R] (hq0 : (q : R) = 0)
    {y y2 : ℕ} {yR : R} (hy : (y : R) = yR) (hy2 : (y2 : R) = yR ^ 2) :
    ∀ (n p c n0 : ℕ), (p : R) = yR ^ (2 * n0 + 1) → (c : R) = n1_c yR n0 → c < q →
      (n77_o9_cl q y y2 n p c).length = n ∧
      ∀ j, j < n → (n77_o9_cl q y y2 n p c).getD j 0 < q ∧
        ((n77_o9_cl q y y2 n p c).getD j 0 : R) = n1_c yR (n0 + j) := by
  have hqR : ((q - 1 : ℕ) : R) = -1 := by rw [Nat.cast_sub hq, hq0]; simp
  intro n
  induction n with
  | zero => intro p c n0 _ _ _; exact ⟨rfl, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro p c n0 hp hc hcq
    have e : n77_o9_cl q y y2 (n + 1) p c = c :: n77_o9_cl q y y2 n (p * y2 % q)
        ((c * (p * y % q)) % q * ((p + (q - 1)) % q) % q) := by
      simp only [n77_o9_cl, n17_frc_eq]; rfl
    rw [e]
    have hp' : (((p * y2) % q : ℕ) : R) = yR ^ (2 * (n0 + 1) + 1) := by
      rw [n77_o9_cast_mod hq0, Nat.cast_mul, hp, hy2]; ring
    have hc' : ((((c * ((p * y) % q)) % q * ((p + (q - 1)) % q)) % q : ℕ) : R) =
        n1_c yR (n0 + 1) := by
      simp only [n77_o9_cast_mod hq0, Nat.cast_mul, Nat.cast_add, hqR, hp, hc, hy]
      rw [n17_c_succ]; ring
    obtain ⟨hlen, hall⟩ := ih _ _ (n0 + 1) hp' hc' (Nat.mod_lt _ (by omega))
    refine ⟨by simp only [List.length_cons, hlen], fun j hj ↦ ?_⟩
    rcases j with _ | j
    · exact ⟨hcq, by simpa using hc⟩
    · rw [List.getD_cons_succ]
      obtain ⟨h1, h2⟩ := hall j (by omega)
      exact ⟨h1, by rw [h2]; congr 1; omega⟩

/-- A number `< 2^K` read as a constant. -/
lemma n77_o9_sig_small {R : Type} [CommRing R] {K : ℕ} (hK : 0 < K) {a : ℕ} (ha : a < 2 ^ K)
    (x t : R) : sig 1 x t (up (2 ^ K) a) = a := by
  have hB := two_le_pow hK
  rw [← up_unique hB (P := C a) (fun i ↦ by rw [coeff_C]; split_ifs <;> omega) (by simp),
    ← mul_one (C a), sig_C_mul x t one_pos, sig_one, mul_one]

lemma n77_o9_dg_small {K k a : ℕ} (hk : k ≤ K) (ha : a < 2 ^ k) : Dg K (2 ^ k) a := fun i ↦ by
  have h2 : 2 ^ k ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hk
  rcases i with _ | i
  · simp only [pow_zero, Nat.div_one]; exact lt_of_le_of_lt (Nat.mod_le _ _) ha
  · rw [Nat.div_eq_of_lt (lt_of_lt_of_le ha (h2.trans
      (Nat.le_self_pow (by omega) _)))]
    simp

/-- A list of numbers `< 2^k` packed in base `2^K`. -/
lemma n77_o9_pack {R : Type} [CommRing R] {K k : ℕ} (hK : 0 < K) (hk : k ≤ K) (L : List ℕ)
    (hL : ∀ a ∈ L, a < 2 ^ k) (x t : R) :
    Dg K (2 ^ k) (asm (2 ^ K) L) ∧
      sig 1 x t (up (2 ^ K) (asm (2 ^ K) L)) = ∑ j ∈ range L.length, (L.getD j 0 : R) * t ^ j := by
  have h2 : 2 ^ k ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hk
  have := asm_spec (R := R) x t (K := K) (m := 1) (f := 1) (b := 2 ^ k) hK one_pos le_rfl
    (by positivity) L (fun a ha ↦ ⟨by rw [pow_one]; exact lt_of_lt_of_le (hL a ha) h2,
      n77_o9_dg_small hk (hL a ha)⟩)
  simp only [pow_one] at this
  refine ⟨this.1, this.2.2.2.trans (sum_congr rfl fun j hj ↦ ?_)⟩
  rw [n77_o9_sig_small hK]
  by_cases hjl : j < L.length
  · rw [List.getD_eq_getElem _ _ hjl]
    exact lt_of_lt_of_le (hL _ (List.getElem_mem hjl)) h2
  · rw [List.getD_eq_default _ _ (not_lt.1 hjl)]; positivity

/-- The order check: `ρ` has order `2h` in `𝔽_q`. -/
lemma n77_o9_ord_sound {q h ρ : ℕ} {ps : List ℕ} (hq : 2 ≤ q)
    (H : n77_o9_ord q h ρ ps = true) : IsPrimitiveRoot (ρ : ZMod q) (2 * h) := by
  simp only [n77_o9_ord, Bool.and_eq_true, List.all_eq_true] at H
  obtain ⟨⟨h1, hall⟩, hprod⟩ := H
  have hq0 : ((q : ℕ) : ZMod q) = 0 := ZMod.natCast_self q
  have hcast : ∀ n : ℕ, (ρ : ZMod q) ^ n = 1 ↔ ρ ^ n % q = 1 := fun n ↦ by
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hq]
  have hpow : (ρ : ZMod q) ^ (2 * h) = 1 := (hcast _).2 (Nat.eq_of_beq_eq_true h1)
  have hps : ∀ p ∈ ps, p.Prime := fun p hp ↦ by
    exact n77_o9_pr_sound (hall p hp).1.1
  have ho := orderOf_eq_of_pow_and_pow_div_prime hpow fun p hp hpd hc ↦ by
    have h2 : 2 * h ∣ ps.prod ^ (2 * h) := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hprod)
    have hmem := n77_o9_mem_of_dvd hp hps (hp.dvd_of_dvd_pow (hpd.trans h2))
    have := (hall p hmem).2
    simp only [Bool.not_eq_true'] at this
    exact Nat.ne_of_beq_eq_false this ((hcast _).1 hc)
  rw [← ho]
  exact IsPrimitiveRoot.orderOf _

/-- `zf_cR = n1_c`. -/
lemma n77_o9_cR_eq {R : Type*} [CommRing R] (p : R) (n : ℕ) : zf_cR p n = n1_c p n := rfl

/-- **Soundness of the checker**: a certificate `(h, q, ρ, ρ', ps)` that passes gives
`𝒲̃_{[h]}(T; p₀) ≠ 0` on `|T| = 1` for every primitive `2h`-th root of unity `p₀`. -/
theorem n77_o9_chk_sound {C : N77O9Cert} (hC : n77_o9_chk C = true) : n77_o9_NZ C.1 := by
  obtain ⟨h, q, ρ, ρ', ps⟩ := C
  simp only [n77_o9_chk, n17_frc_eq, Bool.and_eq_true, decide_eq_true_eq] at hC
  obtain ⟨⟨⟨⟨hcond, hpr⟩, hinv⟩, hord⟩, hmain⟩ := hC
  obtain ⟨hh, hq2, hqk, hk1, hkK, hbd⟩ := hcond
  set k := Nat.log2 q + 1
  set K := 4 * k + 4
  have hK0 : 0 < K := by omega
  have hkK' : k ≤ K := by omega
  have hB := two_le_pow hK0
  have hq := n77_o9_pr_sound hpr
  have : Fact q.Prime := ⟨hq⟩
  have hρ := n77_o9_ord_sound hq2 hord
  have hq0 : ((q : ℕ) : ZMod q) = 0 := ZMod.natCast_self q
  have hρρ : (ρ : ZMod q) * ρ' = 1 := by
    have := Nat.eq_of_beq_eq_true hinv
    rw [← Nat.cast_mul, ← n77_o9_cast_mod hq0, show ρ * ρ' % q = 1 from this, Nat.cast_one]
  have hρ' : ((ρ' : ℕ) : ZMod q) = (ρ : ZMod q)⁻¹ := (inv_eq_of_mul_eq_one_right hρρ).symm
  -- the coefficient lists
  set LA := n77_o9_cl q ρ (Nat.mod (Nat.mul ρ ρ) q) h ρ 1 with hLA
  set LB := n77_o9_cl q ρ' (Nat.mod (Nat.mul ρ' ρ') q) h ρ' 1 with hLB
  have hsq : ∀ y : ℕ, ((Nat.mod (Nat.mul y y) q : ℕ) : ZMod q) = (y : ZMod q) ^ 2 := fun y ↦ by
    rw [show Nat.mod (Nat.mul y y) q = y * y % q from rfl, n77_o9_cast_mod hq0]; push_cast; ring
  obtain ⟨hlA, hA⟩ := n77_o9_cl_sound (R := ZMod q) (by omega) hq0 rfl (hsq ρ) h ρ 1 0
    (by ring) (by rw [n17_c_zero]; simp) (by omega)
  obtain ⟨hlB, hB'⟩ := n77_o9_cl_sound (R := ZMod q) (by omega) hq0 rfl (hsq ρ') h ρ' 1 0
    (by ring) (by rw [n17_c_zero]; simp) (by omega)
  have hlA' : LA.length = h := hlA
  have hlB' : LB.length = h := hlB
  have hLAk : ∀ a ∈ LA, a < 2 ^ k := fun a ha ↦ by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    have := (hA j (by omega)).1
    rw [List.getD_eq_getElem _ _ hj] at this; exact lt_of_lt_of_le this hqk
  have hLBk : ∀ a ∈ LB.reverse, a < 2 ^ k := fun a ha ↦ by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_reverse.1 ha)
    have := (hB' j (by omega)).1
    rw [List.getD_eq_getElem _ _ hj] at this; exact lt_of_lt_of_le this hqk
  -- the Euclidean algorithm's output
  split at hmain
  · exact absurd hmain (by simp)
  rename_i U V c _
  simp only [n77_o9_fin, Bool.and_eq_true, n17_frc_eq] at hmain
  obtain ⟨⟨⟨⟨hc0, hcq⟩, hU⟩, hV⟩, he, hW⟩ := hmain
  have hc0' : 0 < c := Nat.le_of_ble_eq_true hc0
  have hcq' : c < q := Nat.le_of_ble_eq_true hcq
  set Ap := asm (2 ^ K) LA
  set Bp := asm (2 ^ K) LB.reverse
  set W := Nat.div (Nat.sub (Nat.add (Nat.mul U Ap) (Nat.mul V Bp)) c) q
  have he' : U * Ap + V * Bp + 0 * 0 = c + q * W := by
    have e0 : c + q * W = U * Ap + V * Bp := Nat.eq_of_beq_eq_true he
    rw [mul_zero, add_zero]; exact e0.symm
  obtain ⟨hUd, hUl⟩ := mask_spec hK0 hkK' (Nat.eq_of_beq_eq_true hU)
  obtain ⟨hVd, hVl⟩ := mask_spec hK0 hkK' (Nat.eq_of_beq_eq_true hV)
  obtain ⟨hWd, -⟩ := mask_spec hK0 (by omega : K - k - 1 ≤ K) (Nat.eq_of_beq_eq_true hW)
  set R := (ZMod q)[X]
  obtain ⟨hAd, hAs⟩ := n77_o9_pack (R := R) hK0 hkK' LA hLAk 1 X
  obtain ⟨hBd, hBs⟩ := n77_o9_pack (R := R) hK0 hkK' LB.reverse hLBk 1 X
  have hco : ∀ {N : ℕ}, Dg K (2 ^ k) N → ∀ i, (up (2 ^ K) N).coeff i ≤ 2 ^ k - 1 :=
    fun hN i ↦ by rw [up_coeff hB]; have := hN i; omega
  have hlen : ∀ {N : ℕ}, N < (2 ^ K) ^ h → ∀ i, h ≤ i → (up (2 ^ K) N).coeff i = 0 :=
    fun hN i hi ↦ by rw [up_coeff hB]; exact digit_eq_zero (by positivity) hN hi
  have hb4 : (2 ^ k - 1) * (2 ^ k - 1) ≤ 4 ^ k := by
    have : (2 : ℕ) ^ k * 2 ^ k = 4 ^ k := by rw [← mul_pow]; norm_num
    rw [← this]; exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have hxs : ∀ N : ℕ, Xs K 1 1 N := fun N i hi ↦ absurd hi (by rw [Nat.mod_one]; omega)
  have hid := sig_identity (R := R) hK0 one_pos he'
    (coeff_mul_le (hco hUd) (hco hAd) (hlen hUl))
    (coeff_mul_le (hco hVd) (hco hBd) (hlen hVl))
    (B3 := 0) (fun i ↦ by rw [up_zero hB, zero_mul, coeff_zero])
    (by nlinarith)
    (fun i ↦ by
      have h1 : c / (2 ^ K) ^ i % 2 ^ K ≤ c := (Nat.mod_le _ _).trans (Nat.div_le_self _ _)
      have h2 := hWd i
      have h3 : 2 ^ k * 2 ^ (K - k - 1) = 2 ^ (K - 1) := by rw [← pow_add]; congr 1; omega
      have h4 : 2 ^ (K - 1) * 2 = 2 ^ K := by rw [← pow_succ, show K - 1 + 1 = K by omega]
      have h5 : q * (W / (2 ^ K) ^ i % 2 ^ K) ≤ 2 ^ k * (2 ^ (K - k - 1) - 1) :=
        Nat.mul_le_mul hqk (by omega)
      rw [Nat.mul_sub, mul_one, h3] at h5
      have h6 : 2 ^ k ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega)
    (hxs _) (hxs _) le_rfl (hxs _) (hxs _) le_rfl (hxs _) (hxs _) le_rfl 1 X
  have hqR : ((q : ℕ) : R) = 0 := by rw [← map_natCast C, hq0, map_zero]
  rw [up_zero hB, sig_zero, mul_zero, add_zero, hqR, zero_mul, add_zero,
    n77_o9_sig_small hK0 (lt_of_lt_of_le hcq' (hqk.trans (Nat.pow_le_pow_right (by norm_num)
      hkK'))), hAs, hBs, hlA, List.length_reverse, hlB] at hid
  -- identify the polynomials
  have hAp : ∑ j ∈ range h, (LA.getD j 0 : R) * X ^ j = zf_Apol (h - 1) (ρ : ZMod q) := by
    rw [zf_Apol, show h - 1 + 1 = h by omega]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [← map_natCast C, (hA j (mem_range.1 hj)).2, zero_add, n77_o9_cR_eq]
  have hBp : ∑ j ∈ range h, (LB.reverse.getD j 0 : R) * X ^ j =
      zf_Bpol (h - 1) (ρ : ZMod q)⁻¹ := by
    rw [zf_Bpol, show h - 1 + 1 = h by omega, ← hρ']
    refine Eq.trans ?_ (sum_range_reflect
      (fun n ↦ C (zf_cR ((ρ' : ℕ) : ZMod q) n) * X ^ (h - 1 - n)) h)
    refine sum_congr rfl fun j hj ↦ ?_
    have hj' := mem_range.1 hj
    rw [n17_getD_reverse (d := h - 1) (by omega) (by omega), ← map_natCast C,
      (hB' (h - 1 - j) (by omega)).2, zero_add, n77_o9_cR_eq]
    congr 2; omega
  rw [hAp, hBp] at hid
  have hcne : ((c : ℕ) : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd ↦ absurd (Nat.le_of_dvd hc0' hd) (by omega)
  have hcop : IsCoprime (zf_Apol (h - 1) (ρ : ZMod q)) (zf_Bpol (h - 1) (ρ : ZMod q)⁻¹) := by
    refine ⟨C ((c : ZMod q)⁻¹) * sig 1 1 X (up (2 ^ K) U),
      C ((c : ZMod q)⁻¹) * sig 1 1 X (up (2 ^ K) V), ?_⟩
    have : C ((c : ZMod q)⁻¹) * ((c : ℕ) : R) = 1 := by
      rw [← map_natCast C, ← C_mul, inv_mul_cancel₀ hcne, C_1]
    calc _ = C ((c : ZMod q)⁻¹) * (sig 1 1 X (up (2 ^ K) U) * zf_Apol (h - 1) (ρ : ZMod q) +
          sig 1 1 X (up (2 ^ K) V) * zf_Bpol (h - 1) (ρ : ZMod q)⁻¹) := by ring
      _ = 1 := by rw [hid, this]
  exact fun p hp T hT ↦ n77_o9_t312_one hh hq hρ hcop hp hT

end MockTheta.N77
