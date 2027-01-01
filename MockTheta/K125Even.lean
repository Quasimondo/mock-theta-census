module

public import MockTheta.K125T125
import Mathlib.Tactic

/-!
# Theorem 125 (v125) with the true even part

The formulas of `K125T125` write `⟨X(r)⟩` as `(X(r) + X(−r))/2`, with the same lattice values
`u_{−κ}` on both sides. Here `kf_sig` is the automorphism `r ↦ −r` of `K((r))` (on coefficients
`f_n ↦ (−1)ⁿf_n`) and `kf_even f` keeps the coefficients of even index. If the `u_{−κ}` are even
in `r` (series in `Q = r²`, as in v125), `(X(r) + X(−r))/2 = kf_even (X(r))`, and Theorem 125
holds with the true even part (`theorem125_even`).
-/

open Finset Filter WithZero Function
open scoped LaurentSeries QTheory

@[expose] public section

namespace MockTheta.K125

open MockTheta.Theorem31

variable {K : Type*} [Field K]

/-- The sign twist `f(r) ↦ f(−r)` on `K((r))`, coefficientwise. -/
noncomputable def kf_sigF (f : K⸨X⸩) : K⸨X⸩ where
  coeff n := (-1 : K) ^ n * f.coeff n
  isPWO_support' := f.isPWO_support.mono fun n hn ↦ by
    rw [HahnSeries.mem_support]
    exact right_ne_zero_of_mul hn

lemma kf_sigF_coeff (f : K⸨X⸩) (n : ℤ) : (kf_sigF f).coeff n = (-1 : K) ^ n * f.coeff n := rfl

lemma kf_sigF_support (f : K⸨X⸩) : (kf_sigF f).support ⊆ f.support := fun n hn ↦ by
  rw [HahnSeries.mem_support, kf_sigF_coeff] at hn
  rw [HahnSeries.mem_support]
  exact right_ne_zero_of_mul hn

lemma kf_sigF_mul (x y : K⸨X⸩) : kf_sigF (x * y) = kf_sigF x * kf_sigF y := by
  ext n
  rw [kf_sigF_coeff, HahnSeries.coeff_mul, HahnSeries.coeff_mul, mul_sum]
  have hsub : Finset.antidiagonal (kf_sigF x).isPWO_support (kf_sigF y).isPWO_support n ⊆
      Finset.antidiagonal x.isPWO_support y.isPWO_support n :=
    (Finset.antidiagonal_mono_left (kf_sigF_support x)).trans
      (Finset.antidiagonal_mono_right (kf_sigF_support y))
  rw [← sum_subset hsub fun ij hij hn ↦ ?_]
  · refine sum_congr rfl fun ij hij ↦ ?_
    rw [Finset.mem_antidiagonal] at hij
    rw [kf_sigF_coeff, kf_sigF_coeff, ← hij.2.2, zpow_add₀ (by norm_num)]
    ring
  · rw [Finset.mem_antidiagonal] at hij hn
    have hne : ∀ k : ℤ, (-1 : K) ^ k ≠ 0 := fun k ↦ zpow_ne_zero _ (by norm_num)
    by_cases h1 : (kf_sigF x).coeff ij.1 = 0
    · rw [kf_sigF_coeff, mul_eq_zero] at h1
      rw [h1.resolve_left (hne _), zero_mul, mul_zero]
    by_cases h2 : (kf_sigF y).coeff ij.2 = 0
    · rw [kf_sigF_coeff, mul_eq_zero] at h2
      rw [h2.resolve_left (hne _), mul_zero, mul_zero]
    exact absurd ⟨h1, h2, hij.2.2⟩ hn

/-- The sign twist as a ring hom. -/
noncomputable def kf_sig : K⸨X⸩ →+* K⸨X⸩ where
  toFun := kf_sigF
  map_one' := by
    ext n
    rw [kf_sigF_coeff, HahnSeries.coeff_one]
    by_cases h : n = 0 <;> simp [h]
  map_mul' := kf_sigF_mul
  map_zero' := by ext n; simp [kf_sigF_coeff]
  map_add' x y := by ext n; simp [kf_sigF_coeff, mul_add]

lemma kf_sig_coeff (f : K⸨X⸩) (n : ℤ) : (kf_sig f).coeff n = (-1 : K) ^ n * f.coeff n := rfl

lemma kf_sig_sig (f : K⸨X⸩) : kf_sig (kf_sig f) = f := by
  ext n
  rw [kf_sig_coeff, kf_sig_coeff, ← mul_assoc, ← mul_zpow]
  simp

lemma kf_sig_pp : kf_sig (pp : K⸨X⸩) = -pp := by
  ext n
  rw [HahnSeries.coeff_neg]
  rw [kf_sig_coeff]
  simp only [pp, HahnSeries.coeff_single]
  by_cases h : n = 1 <;> simp [h]

lemma kf_sig_coeff_eq_zero (f : K⸨X⸩) (n : ℤ) : (kf_sig f).coeff n = 0 ↔ f.coeff n = 0 := by
  rw [kf_sig_coeff, mul_eq_zero, or_iff_right (zpow_ne_zero _ (by norm_num))]

lemma kf_sig_v_le (f : K⸨X⸩) (D : ℤᵐ⁰) : Valued.v (kf_sig f) ≤ D ↔ Valued.v f ≤ D := by
  rcases eq_or_ne D 0 with rfl | hD
  · simp only [le_zero_iff, map_eq_zero]
  · rw [LaurentSeries.valuation_le_iff_coeff_lt_log_eq_zero K hD,
      LaurentSeries.valuation_le_iff_coeff_lt_log_eq_zero K hD]
    simp only [kf_sig_coeff_eq_zero]

lemma kf_sig_v (f : K⸨X⸩) : Valued.v (kf_sig f) = Valued.v f :=
  le_antisymm ((kf_sig_v_le f _).2 le_rfl) ((kf_sig_v_le f _).1 le_rfl)

lemma kf_sig_continuous : Continuous (kf_sig (K := K)) := by
  refine continuous_of_continuousAt_zero (kf_sig (K := K)) ?_
  rw [ContinuousAt, map_zero, (Valued.hasBasis_nhds_zero K⸨X⸩ ℤᵐ⁰).tendsto_iff
    (Valued.hasBasis_nhds_zero K⸨X⸩ ℤᵐ⁰)]
  intro γ _
  refine ⟨γ, trivial, fun x hx ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, Valued.v.restrict_lt_iff_lt_embedding, kf_sig_v] at hx ⊢
  exact hx

lemma kf_sig_hasSum {ι : Type*} {f : ι → K⸨X⸩} {a : K⸨X⸩} (h : HasSum f a) :
    HasSum (fun i ↦ kf_sig (f i)) (kf_sig a) :=
  h.map (kf_sig (K := K)) kf_sig_continuous

lemma kf_sig_tsum {ι : Type*} {f : ι → K⸨X⸩} (h : Summable f) :
    kf_sig (∑' i, f i) = ∑' i, kf_sig (f i) :=
  (kf_sig_hasSum h.hasSum).tsum_eq.symm

lemma kf_sig_q : kf_sig (kf_q : K⸨X⸩) = kf_q := by
  rw [kf_q, map_pow, kf_sig_pp, neg_sq]

lemma kf_sig_poch (a : K⸨X⸩) (n : ℕ) : kf_sig ((a; kf_q)_n) = (kf_sig a; kf_q)_n := by
  simp [qPochhammer, map_prod, kf_sig_q]


/-- The part of even index: `kf_even f = Σ_{n even} f_n rⁿ`. -/
noncomputable def kf_even (f : K⸨X⸩) : K⸨X⸩ where
  coeff n := if Even n then f.coeff n else 0
  isPWO_support' := f.isPWO_support.mono fun n hn ↦ by
    rw [HahnSeries.mem_support]
    intro h
    exact hn (by simp only [h, ite_self])

lemma kf_even_coeff (f : K⸨X⸩) (n : ℤ) :
    (kf_even f).coeff n = if Even n then f.coeff n else 0 := rfl

lemma kf_add_sig (f : K⸨X⸩) : f + kf_sig f = HahnSeries.C (2 : K) * kf_even f := by
  ext n
  rw [HahnSeries.coeff_add, kf_sig_coeff, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
    kf_even_coeff, smul_eq_mul]
  by_cases h : Even n
  · rw [ite_eq_left h, h.neg_one_zpow]; ring
  · rw [ite_eq_right h, (Int.not_even_iff_odd.1 h).neg_one_zpow]; ring

lemma kf_even_eq (h2 : (2 : K) ≠ 0) (f : K⸨X⸩) : (f + kf_sig f) / 2 = kf_even f := by
  rw [kf_add_sig, ← map_ofNat (HahnSeries.C (Γ := ℤ) (R := K)) 2]
  have : HahnSeries.C (Γ := ℤ) (2 : K) ≠ 0 := (map_ne_zero_iff _ HahnSeries.C_injective).2 h2
  field_simp

variable {u : ℕ → K⸨X⸩}

lemma kf_sig_negpp : kf_sig (-(pp : K⸨X⸩)) = pp := by rw [map_neg, kf_sig_pp, neg_neg]

lemma kf_sig_Ut (hσ : ∀ κ, kf_sig (u κ) = u κ) (i : ℕ) :
    kf_sig (kf_Ut u pp i) = kf_Ut u (-pp) i := by
  simp only [kf_Ut, map_div₀, map_mul, map_pow, kf_sig_poch, kf_sig_pp, kf_sig_negpp, kf_sig_q,
    hσ, neg_neg]

lemma kf_sig_Vt (hσ : ∀ κ, kf_sig (u κ) = u κ) (i : ℕ) :
    kf_sig (kf_Vt u pp i) = kf_Vt u (-pp) i := by
  simp only [kf_Vt, map_div₀, map_mul, map_pow, kf_sig_poch, kf_sig_pp, kf_sig_negpp, kf_sig_q,
    hσ, neg_neg]

lemma kf_sig_UU (hu : ∀ κ, Valued.v (u κ) ≤ 1) (hσ : ∀ κ, kf_sig (u κ) = u κ) :
    kf_sig (kf_UU u pp) = kf_UU u (-pp) := by
  rw [kf_UU, kf_UU, kf_sig_tsum (kf_summable_Ut hu pp v_pp)]
  simp only [kf_sig_Ut hσ]

lemma kf_sig_VV (hu : ∀ κ, Valued.v (u κ) ≤ 1) (hσ : ∀ κ, kf_sig (u κ) = u κ) :
    kf_sig (kf_VV u pp) = kf_VV u (-pp) := by
  rw [kf_VV, kf_VV, kf_sig_tsum (kf_summable_Vt hu pp v_pp)]
  simp only [kf_sig_Vt hσ]

lemma kf_sig_Z1 : kf_sig (kf_Z1 (pp : K⸨X⸩)) = kf_Z1 (-pp) := by
  rw [kf_Z1, kf_Z1, kf_sig_tsum (kf_summable_Z1t pp v_pp)]
  simp only [kf_Z1t, map_div₀, map_mul, map_pow, kf_sig_poch, kf_sig_pp, kf_sig_negpp,
    kf_sig_q, neg_neg]

lemma kf_sig_Z2 : kf_sig (kf_Z2 (pp : K⸨X⸩)) = kf_Z2 (-pp) := by
  rw [kf_Z2, kf_Z2, kf_sig_tsum (kf_summable_Z2t pp v_pp)]
  simp only [kf_Z2t, map_div₀, map_mul, map_pow, kf_sig_poch, kf_sig_pp, kf_sig_negpp,
    kf_sig_q, neg_neg]

lemma kf_sig_Z3 : kf_sig (kf_Z3 (pp : K⸨X⸩)) = kf_Z3 (-pp) := by
  rw [kf_Z3, kf_Z3, kf_sig_tsum (kf_summable_Z3t pp v_pp)]
  simp only [kf_Z3t, map_div₀, map_mul, map_pow, kf_sig_poch, kf_sig_pp, kf_sig_negpp,
    kf_sig_q, neg_neg]

lemma kf_even_ZW (h2 : (2 : K) ≠ 0) (Z W : K⸨X⸩ → K⸨X⸩) (hZ : kf_sig (Z pp) = Z (-pp))
    (hW : kf_sig (W pp) = W (-pp)) :
    (Z pp * W pp + Z (-pp) * W (-pp)) / 2 = kf_even (Z pp * W pp) := by
  rw [← kf_even_eq h2, map_mul, hZ, hW]

lemma kf_even_ZW3 (h2 : (2 : K) ≠ 0) (Z W : K⸨X⸩ → K⸨X⸩) (hZ : kf_sig (Z pp) = Z (-pp))
    (hW : kf_sig (W pp) = W (-pp)) :
    (Z pp * W pp / pp ^ 3 + Z (-pp) * W (-pp) / (-pp) ^ 3) / 2 =
      kf_even (Z pp * W pp / pp ^ 3) := by
  rw [← kf_even_eq h2, map_div₀, map_mul, map_pow, hZ, hW, kf_sig_pp]

/-- **Theorem 125** (v125) with `⟨·⟩` the true even part: for `ℓ = 1, 2, 3`,
`rule(F₁(3, ℓ)) = (−1)^χ(⟨Z_ℓ𝔘⟩ − ζ_ℓ𝔘°)` and `rule(F₃(3, ℓ)) = (−1)^{χ+1}(⟨r⁻³Z_ℓ𝔙⟩ − ζ_ℓ𝔙°)`.

Scope: as `theorem125`, with in addition the hypothesis that every `u_{−κ}` is even in `r`
(`kf_sig (u κ) = u κ`, that is, a Laurent series in `Q = r²`, as the lattice values of v125
are); then `⟨X⟩` is `kf_even X`, the part of `X` with even powers of `r`. Without that
hypothesis the statement with the true even part is false in general (the even part of
`Z_ℓ(r)·c(r)·u` is not `⟨Z_ℓ c⟩·u` when `u` has odd powers of `r`); `theorem125` is the form
for all `u`.

[formalises: v125 Theorem 125] -/
theorem theorem125_even (h2 : (2 : K) ≠ 0) (hu : ∀ κ, Valued.v (u κ) ≤ 1)
    (hσ : ∀ κ, kf_sig (u κ) = u κ) :
    kf_R u 0 0 = kf_even (kf_Z1 pp * kf_UU u pp) - kf_ζ1 * kf_UUo u ∧
    kf_R u 1 0 = -(kf_even (kf_Z2 pp * kf_UU u pp) - kf_ζ2 * kf_UUo u) ∧
    kf_R u 1 1 = kf_even (kf_Z3 pp * kf_UU u pp) - kf_ζ3 * kf_UUo u ∧
    kf_R3 u 0 0 = -(kf_even (kf_Z1 pp * kf_VV u pp / pp ^ 3) - kf_ζ1 * kf_VVo u) ∧
    kf_R3 u 1 0 = kf_even (kf_Z2 pp * kf_VV u pp / pp ^ 3) - kf_ζ2 * kf_VVo u ∧
    kf_R3 u 1 1 = -(kf_even (kf_Z3 pp * kf_VV u pp / pp ^ 3) - kf_ζ3 * kf_VVo u) := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := theorem125 h2 hu
  have hU := kf_sig_UU hu hσ
  have hV := kf_sig_VV hu hσ
  rw [kf_even_ZW h2 kf_Z1 (kf_UU u) kf_sig_Z1 hU] at e1
  rw [kf_even_ZW h2 kf_Z2 (kf_UU u) kf_sig_Z2 hU] at e2
  rw [kf_even_ZW h2 kf_Z3 (kf_UU u) kf_sig_Z3 hU] at e3
  rw [kf_even_ZW3 h2 kf_Z1 (kf_VV u) kf_sig_Z1 hV] at e4
  rw [kf_even_ZW3 h2 kf_Z2 (kf_VV u) kf_sig_Z2 hV] at e5
  rw [kf_even_ZW3 h2 kf_Z3 (kf_VV u) kf_sig_Z3 hV] at e6
  exact ⟨e1, e2, e3, e4, e5, e6⟩

end MockTheta.K125
