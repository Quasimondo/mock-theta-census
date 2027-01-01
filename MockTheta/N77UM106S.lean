module

public import MockTheta.N17Sound
public import MockTheta.N1Cor125
public import QSeries.Arithmetic.KronList
import Mathlib.Tactic

/-!
# v261 Observation M106: the criterion of Theorem 293 at all orbits, from certificates

`N1.n1_Cert r ℓ` says that `A_r`, `B_r` have no common root over any commutative ring with
`ℓ = 0` and `Φ_r(x) = 0` (all orbits of Frobenius on the primitive `r`-th roots of unity of
`𝔽̄_ℓ` at once). The certificates of Corollary 125 (4) (`N17`) use one irreducible factor `g` of
`Φ_r` modulo `ℓ`; the checker `N17.n17_chk` itself does not need `g` irreducible. Here `g` is all
of `Φ_r` modulo `ℓ` (checked coefficientwise against a table of cyclotomic polynomials,
`n77_uu_gok`), and `n77_uu_n1cert` turns a passing certificate into `n1_Cert r ℓ`. The table of
cyclotomic polynomials is checked by `n77_uu_cyc` (only the divisors of `r` are needed). For
`r = 3` the certificate is `2 ∈ (A₃, B₃, Φ₃)` (`n77_uu_cert3`).
-/

@[expose] public section

open Finset Polynomial QSeries.Kron MockTheta.N1 MockTheta.N17

namespace MockTheta.N77

/-! ### Cyclotomic polynomials for the divisors of `r` -/

/-- A table of cyclotomic polynomials checked at the divisors of an odd `r` gives `Φ_r`. -/
theorem n77_uu_cyc {B : ℕ} {tab : List (List ℤ)} :
    ∀ r, Odd r → (∀ d, d ∣ r → QSeries.KronList.cycOK B tab d = true) →
      QSeries.KronList.lp (tab.getD r []) = cyclotomic r ℤ := by
  open QSeries.KronList QSeries.KronInt in
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro hodd h
  have hr0 : 0 < r := hodd.pos
  have hc := h r dvd_rfl
  simp only [cycOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨hv, hb⟩, hd⟩ := hc
  have hpd : ∀ d ∈ Nat.properDivisors r, lp (tab.getD d []) = cyclotomic d ℤ := fun d hd ↦ by
    have hdr := Nat.mem_properDivisors.1 hd
    exact ih d hdr.2 (Odd.of_dvd_nat hodd hdr.1) fun e he ↦ h e (he.trans hdr.1)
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

/-! ### From a certificate with `g ≡ Φ_r` to `n1_Cert` -/

/-- `g ≡ Φ (mod ℓ)` coefficientwise, for the packed `g` of the certificate (digits base `2^K`). -/
def n77_uu_gok (C : N17Cert) (Φ : List ℤ) : Bool :=
  decide (Φ.length ≤ C.f + 1) &&
    (List.range (C.f + 1)).all fun i ↦
      ((((n17_load C.k C.K (C.f + 1) C.G) / (2 ^ C.K) ^ i % 2 ^ C.K : ℕ) : ℤ) - Φ.getD i 0) %
        (C.l : ℤ) == 0

/-- The check with the parameters as variables. -/
theorem n77_uu_core {r l f K k d G Mn mu s nt mq mH : ℕ} {U V : List ℕ}
    {inv : List (ℕ × List ℕ)} (hcond : n17_Cond r l f K k d G) (hl : l.Prime) (hd : d = (r - 1) / 2)
    (hmain : n17_main ⟨l, G, Mn, mu, s, mask K k f, mask K (K - k - 1) nt, mq, f * K,
      (f - 1) * K, mH⟩ K k f r d U V inv = true) {Φ : List ℤ}
    (hΦ : QSeries.KronList.lp Φ = cyclotomic r ℤ) (hlen : Φ.length ≤ f + 1)
    (hgd : ∀ i < f + 1, (((G / (2 ^ K) ^ i % 2 ^ K : ℕ) : ℤ) - Φ.getD i 0) % (l : ℤ) = 0) :
    n1_Cert r l := by
  obtain ⟨hodd, hr3, hf, hk, hl2, hK, hbd, hGm, hGtop⟩ := hcond
  set c : N17Ctx := ⟨l, G, Mn, mu, s, mask K k f, mask K (K - k - 1) nt, mq, f * K,
    (f - 1) * K, mH⟩ with hc
  have hK0 : 0 < K := by omega
  have hkK : k ≤ K := by omega
  have hB2 := two_le_pow hK0
  obtain ⟨hGd, hGl⟩ := mask_spec hK0 hkK hGm
  have H : N17Hyp c K k f nt :=
    { hf := hf, hk := hk, hl1 := hl.pos, hl := hl2, hK := hK
      hbd := lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hbd
      hmF := rfl, hmw := rfl, hG := hGl, hGd := hGd }
  have hbd2 : (4 * d * f + f + 1) * 4 ^ k < 2 ^ K :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hbd
  have hr : r = 2 * d + 1 := by omega
  have hd1 : 1 ≤ d := by omega
  set g : ℤ[X] := (up (2 ^ K) G).map (Nat.castRingHom ℤ) with hg
  have hgev : ∀ {R : Type} [CommRing R] (x t : R),
      g.eval₂ (Int.castRingHom R) x = n17_sg K f x t G := fun {R} _ x t ↦ by
    rw [hg, eval₂_map, n17_sg, sig_eq_eval₂ x t (fun i hi ↦ by
      rw [up_coeff hB2]; exact digit_eq_zero (by positivity) hGl (by omega))]
    congr 1
    exact RingHom.ext fun n ↦ by simp
  have hgdeg : g.natDegree ≤ f := by
    refine natDegree_le_iff_coeff_eq_zero.2 fun i hi ↦ ?_
    have hi' : f + 1 ≤ i := by exact_mod_cast hi
    rw [hg, coeff_map, up_coeff hB2, digit_eq_zero (by positivity) hGl hi', map_zero]
  intro R _ x u t hl0 hΦ0 hxu hA hB
  have hdiff : (g - QSeries.KronList.lp Φ).eval₂ (Int.castRingHom R) x = 0 := by
    have hnd : (g - QSeries.KronList.lp Φ).natDegree < f + 1 := by
      refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt (by omega) ?_)
      have := QSeries.KronList.natDegree_lp_le Φ
      omega
    rw [eval₂_eq_sum_range' _ hnd]
    refine sum_eq_zero fun i hi ↦ ?_
    have hi' := mem_range.1 hi
    obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero (hgd i hi')
    rw [coeff_sub, hg, coeff_map, up_coeff hB2, QSeries.KronList.coeff_lp]
    simp only [eq_natCast] at hm ⊢
    rw [show ((G / (2 ^ K) ^ i % 2 ^ K : ℕ) : ℤ) - Φ.getD i 0 = (l : ℤ) * m from hm]
    simp [hl0]
  have hg0 : g.eval₂ (Int.castRingHom R) x = 0 := by
    rw [eval₂_sub, sub_eq_zero] at hdiff
    rw [hdiff, hΦ]
    exact hΦ0
  have hG0 : n17_sg K f x t G = 0 := by rw [← hgev x t]; exact hg0
  obtain ⟨u0, hu0, -, -, α, β, hαβ⟩ := n17_main_sound H hr hd1 hbd2 hmain x t hl0 hG0
  have hu : u0 = u := by
    calc u0 = u0 * (x * u) := by rw [hxu, mul_one]
      _ = x * u0 * u := by ring
      _ = u := by rw [hu0, one_mul]
  rw [hu, hA, hB] at hαβ
  simpa using hαβ.symm

/-- **A passing certificate with `g ≡ Φ_r (mod ℓ)` gives `n1_Cert r ℓ`.** -/
theorem n77_uu_n1cert {C : N17Cert} (h : n17_chk C = true) (hℓ : C.l.Prime) {Φ : List ℤ}
    (hΦ : QSeries.KronList.lp Φ = cyclotomic C.r ℤ) (hg : n77_uu_gok C Φ = true) :
    n1_Cert C.r C.l := by
  simp only [n17_chk, n17_frc_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [n77_uu_gok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at hg
  exact n77_uu_core h.1 hℓ rfl h.2 hΦ hg.1 hg.2

/-! ### `r = 3` -/

/-- The certificate for `r = 3`: `2 ∈ (A₃, B₃, Φ₃)` (`R₃ = −2`). -/
lemma n77_uu_cert3 {ℓ : ℕ} (hℓ : Nat.Coprime 2 ℓ) : n1_Cert 3 ℓ := by
  refine n1_cert_of_int 2 hℓ fun R _ x u t hΦ hxu hA hB ↦ ?_
  have h3 : x ^ 3 = 1 := n1_pow_eq_one hΦ
  have hu : u = x ^ 2 := by linear_combination x ^ 2 * hxu - u * h3
  subst hu
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rw [n1_ev_prime] at hΦ
  simp only [n1_W, n1_B, n1_c, qPochhammer, sum_range_succ, prod_range_succ, sum_range_zero,
    prod_range_zero, Nat.reduceSub, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul] at hA hB hΦ
  push_cast
  linear_combination (exp := 1) (-x ^ 7 + 2 * x ^ 6 - 3 * x ^ 4 + 3 * x ^ 3 - 3 * x + 3) * hΦ
    - hA - x ^ 2 * (1 - x) * hB

end MockTheta.N77

end
