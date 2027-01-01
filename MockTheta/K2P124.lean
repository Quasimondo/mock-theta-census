module

public import MockTheta.Kronecker
public import MockTheta.MomentsK1
public import Mathlib.RingTheory.PowerSeries.Evaluation
import Mathlib.Tactic
public import Mathlib.RingTheory.MvPowerSeries.LinearTopology
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
public import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
public import RogersRamanujan.NumberTheory.QTheory.BinomialTheorem
public import RogersRamanujan.Algebra.Group.Units.Hom

/-!
# Lemma P124 (v148), whole

(i) `γ₁ = 1`, `γ₂ = 2`, `γ_{n+2} = Qⁿγ_n + 2` (`lemmaP124_i`), and the equivalent form
`L(x) = x²L(Qx) + x(1 + x)/(1 − x)` for `L(x) = Σ γ_n xⁿ` as a power series in `x` over `K[[s]]`;
(ii) `L(sz) − L(s/z) = s(Q)∞Θ(z)E(z)²/(z⁻¹ − z)`, multiplied out, is `lemmaP216` (v201) in
`K[z, z⁻¹][[s]]`. Evaluating it at `z = u`, a unit of `K[[s]]` (`k2_ev`, Mathlib's continuous
`PowerSeries.eval₂Hom`), gives (ii) for every `x = su` with `|Q| < |x| < 1` in `K((s))`, with
the division.
-/

@[expose] public section

open PowerSeries Finset
open scoped QTheory PowerSeries.DiscreteTopology LaurentSeries

namespace MockTheta.K2P124

open MockTheta.ZS

variable {K : Type*} [Field K]

/-- `L(x) = Σ_n γ_n xⁿ` as a power series in `x` with coefficients in `K[[s]]`. -/
noncomputable def k2_L : PowerSeries (K⟦X⟧) := PowerSeries.mk fun n ↦ γ n

/-- `L(x) = x²L(Qx) + x(1 + x)/(1 − x)`, with `1/(1 − x) = Σ xᵏ`. -/
theorem k2_L_fe : (k2_L : PowerSeries (K⟦X⟧)) =
    X ^ 2 * rescale ((X : K⟦X⟧) ^ 2) k2_L + X * (1 + X) * PowerSeries.mk 1 := by
  obtain ⟨g1, g2, gr⟩ := lemmaP124_i (K := K)
  refine PowerSeries.ext fun n ↦ ?_
  rcases n with _ | _ | n
  · simp [k2_L, γ]
  · simp [k2_L, g1, mul_add, add_mul, coeff_succ_X_mul, coeff_X_pow_mul', mul_assoc]
  · rw [k2_L, coeff_mk, gr, map_add, show n + 1 + 1 = n + 2 by ring,
      coeff_X_pow_mul, coeff_rescale, coeff_mk, mul_add, add_mul, mul_one, map_add,
      show n + 2 = (n + 1) + 1 by ring, mul_assoc, coeff_succ_X_mul, coeff_succ_X_mul,
      coeff_succ_X_mul, coeff_mk, coeff_mk, ← pow_mul]
    simp only [Pi.one_apply]
    norm_num

theorem k2_L_fe' : (1 - X) * ((k2_L : PowerSeries (K⟦X⟧)) - X ^ 2 * rescale ((X : K⟦X⟧) ^ 2) k2_L)
    = X * (1 + X) := by
  have h : (1 - X : PowerSeries (K⟦X⟧)) * PowerSeries.mk 1 = 1 := by
    ext n; rcases n with _ | n <;> simp [sub_mul, coeff_succ_X_mul]
  have e : (k2_L : PowerSeries (K⟦X⟧)) - X ^ 2 * rescale ((X : K⟦X⟧) ^ 2) k2_L =
      X * (1 + X) * PowerSeries.mk 1 := by
    rw [sub_eq_iff_eq_add, add_comm]; exact k2_L_fe
  rw [e]
  linear_combination (X * (1 + X)) * h

/-- Evaluation `K[z, z⁻¹][[s]] → K[[s]]` at `z = u`, a unit of `K[[s]]`. -/
noncomputable def k2_ev (u : K⟦X⟧ˣ) : ZR K →+* K⟦X⟧ :=
  letI : UniformSpace (LaurentPolynomial K) := ⊥
  letI : UniformSpace K := ⊥
  haveI : DiscreteTopology (LaurentPolynomial K) := ⟨rfl⟩
  haveI : DiscreteTopology K := ⟨rfl⟩
  PowerSeries.eval₂Hom
    (show Continuous (LaurentPolynomial.eval₂ PowerSeries.C u) from continuous_of_discreteTopology)
    (show PowerSeries.HasEval (X : K⟦X⟧) by simp [PowerSeries.HasEval])

lemma k2_ev_spec (u : K⟦X⟧ˣ) : Continuous (k2_ev u) ∧ k2_ev u X = X ∧
    ∀ p, k2_ev u (PowerSeries.C p) = LaurentPolynomial.eval₂ PowerSeries.C u p := by
  let _ : UniformSpace (LaurentPolynomial K) := ⊥
  let _ : UniformSpace K := ⊥
  have _ : DiscreteTopology (LaurentPolynomial K) := ⟨rfl⟩
  have _ : DiscreteTopology K := ⟨rfl⟩
  have hφ : Continuous (LaurentPolynomial.eval₂ (PowerSeries.C (R := K)) u) :=
    continuous_of_discreteTopology
  have ha : PowerSeries.HasEval (X : K⟦X⟧) := by simp [PowerSeries.HasEval]
  have e : ⇑(k2_ev u) = PowerSeries.eval₂ (LaurentPolynomial.eval₂ PowerSeries.C u) X :=
    PowerSeries.coe_eval₂Hom _ _
  refine ⟨?_, ?_, fun p ↦ ?_⟩
  · convert PowerSeries.continuous_eval₂ hφ ha using 2
  · rw [e, PowerSeries.eval₂_X]
  · rw [e, PowerSeries.eval₂_C]

lemma k2_ev_cont (u : K⟦X⟧ˣ) : Continuous (k2_ev u) := (k2_ev_spec u).1

lemma k2_ev_X (u : K⟦X⟧ˣ) : k2_ev u X = X := (k2_ev_spec u).2.1

lemma k2_ev_z (u : K⟦X⟧ˣ) (n : ℤ) : k2_ev u (z n) = ((u ^ n : K⟦X⟧ˣ) : K⟦X⟧) := by
  rw [z, (k2_ev_spec u).2.2, LaurentPolynomial.eval₂_T]

lemma k2_ev_ι (u : K⟦X⟧ˣ) (c : K⟦X⟧) : k2_ev u (ι c) = c := by
  have h := (PowerSeries.DiscreteTopology.hasSum_C_coeff_mul_X_pow (ι c : ZR K)).map (k2_ev u)
    (k2_ev_cont u)
  refine h.unique ?_
  convert PowerSeries.DiscreteTopology.hasSum_C_coeff_mul_X_pow c using 2 with n
  simp [ι, map_mul, map_pow, k2_ev_X, (k2_ev_spec u).2.2, LaurentPolynomial.eval₂_C]

lemma k2_ev_Q (u : K⟦X⟧ˣ) : k2_ev u Q = X ^ 2 := by rw [Q, map_pow, k2_ev_X]

lemma k2_ev_poch (u : K⟦X⟧ˣ) (a : ZR K) :
    k2_ev u (a; Q)_∞ = (k2_ev u a; X ^ 2)_∞ := by
  rw [map_qPochhammerInf (k2_ev u) (k2_ev_cont u) a isTopNil_Q, k2_ev_Q]


lemma k2_ev_Θ₀ (u : K⟦X⟧ˣ) : k2_ev u Θ₀ = PQ * ((((u⁻¹ : K⟦X⟧ˣ) : K⟦X⟧) ^ 2; X ^ 2)_∞ *
    (((X : K⟦X⟧) * u) ^ 2; X ^ 2)_∞) := by
  rw [Θ₀, map_mul, map_mul, k2_ev_poch, k2_ev_poch, k2_ev_poch, k2_ev_Q, k2_ev_z,
    map_mul, k2_ev_z, k2_ev_Q, PQ, mul_assoc]
  congr 3
  rw [show ((u ^ (2 : ℤ) : K⟦X⟧ˣ) : K⟦X⟧) = (u : K⟦X⟧) ^ 2 by rw [zpow_two, Units.val_mul, sq]]
  ring

lemma k2_ev_E (u : K⟦X⟧ˣ) : k2_ev u E = bInv (((X : K⟦X⟧) * u); X ^ 2)_∞ *
    bInv (((X : K⟦X⟧) * ((u⁻¹ : K⟦X⟧ˣ) : K⟦X⟧)); X ^ 2)_∞ := by
  have h1 : IsUnit ((X * z 1 : ZR K); Q)_∞ :=
    isUnit_qPochhammerInf (isTopNil_X.mul_right _) isTopNil_Q
  have h2 : IsUnit ((X * z (-1) : ZR K); Q)_∞ :=
    isUnit_qPochhammerInf (isTopNil_X.mul_right _) isTopNil_Q
  rw [E, map_mul, h1.map_bInv, h2.map_bInv, k2_ev_poch, k2_ev_poch, map_mul, map_mul, k2_ev_X,
    k2_ev_z, k2_ev_z]
  simp

/-- `L(sw) = Σ γ_n wⁿsⁿ` in `K[[s]]`. -/
noncomputable def k2_Lw (w : K⟦X⟧) : K⟦X⟧ := ∑' n : ℕ, γ n * (X * w) ^ n

lemma k2_ev_Lsz (u : K⟦X⟧ˣ) : k2_ev u Lsz = k2_Lw (u : K⟦X⟧) := by
  rw [((hasSum_Lsz (K := K)).map (k2_ev u) (k2_ev_cont u)).tsum_eq.symm, k2_Lw]
  congr 1 with n
  simp [map_mul, map_pow, k2_ev_ι, k2_ev_z, k2_ev_X, mul_pow]
  ring

lemma k2_ev_Lszi (u : K⟦X⟧ˣ) : k2_ev u Lszi = k2_Lw ((u⁻¹ : K⟦X⟧ˣ) : K⟦X⟧) := by
  have h : HasSum (fun n : ℕ ↦ ι (γ n) * z (-(n : ℤ)) * X ^ n) (Lszi : ZR K) :=
    (PowerSeries.DiscreteTopology.summable_mul_pow
      (f := fun n ↦ ι (γ n) * z (-(n : ℤ)))).hasSum
  rw [(h.map (k2_ev u) (k2_ev_cont u)).tsum_eq.symm, k2_Lw]
  congr 1 with n
  simp [map_mul, map_pow, k2_ev_ι, k2_ev_z, k2_ev_X, mul_pow, zpow_neg]
  ring

/-- Lemma P216 evaluated at `z = u`. -/
theorem k2_P216_at (h2 : (2 : K) ≠ 0) (u : K⟦X⟧ˣ) :
    X * PQ * ((1 - ((u : K⟦X⟧)) ^ 2) * (PQ * ((((u⁻¹ : K⟦X⟧ˣ) : K⟦X⟧) ^ 2; X ^ 2)_∞ *
      (((X : K⟦X⟧) * u) ^ 2; X ^ 2)_∞)) * (bInv (((X : K⟦X⟧) * u); X ^ 2)_∞ *
      bInv (((X : K⟦X⟧) * ((u⁻¹ : K⟦X⟧ˣ) : K⟦X⟧)); X ^ 2)_∞) ^ 2) =
    (((u⁻¹ : K⟦X⟧ˣ) : K⟦X⟧) - (u : K⟦X⟧)) * (k2_Lw (u : K⟦X⟧) - k2_Lw ((u⁻¹ : K⟦X⟧ˣ) : K⟦X⟧)) := by
  have h := congrArg (k2_ev u) (lemmaP216 (K := K) h2)
  rw [Θ_eq] at h
  simp only [map_mul, map_sub, map_one, k2_ev_ι, k2_ev_z, k2_ev_Θ₀, k2_ev_E, k2_ev_Lsz,
    k2_ev_Lszi] at h
  have e2 : ((u ^ (2 : ℤ) : K⟦X⟧ˣ) : K⟦X⟧) = (u : K⟦X⟧) ^ 2 := by
    rw [zpow_two, Units.val_mul, sq]
  rw [e2, zpow_neg_one, zpow_one] at h
  linear_combination h

/-- `(1; q)∞ = 0`. -/
lemma k2_poch_one : ((1 : K⟦X⟧); X ^ 2)_∞ = 0 := by
  rw [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf 1
    ((PowerSeries.DiscreteTopology.isTopologicallyNilpotent_X_pow 2).2 (by norm_num))]
  simp [qPochhammer]

/-- Lemma P124 (ii) for `x = su`, `u` a unit of `K[[s]]`:
`L(x) − L(Q/x) = x(Q)∞²(x²; Q)∞(Q/x²; Q)∞/((x; Q)∞(Q/x; Q)∞)²`. -/
theorem k2_P124_ii (h2 : (2 : K) ≠ 0) (u : K⟦X⟧ˣ) :
    k2_Lw (u : K⟦X⟧) - k2_Lw ((u⁻¹ : K⟦X⟧ˣ) : K⟦X⟧) =
      X * (u : K⟦X⟧) * PQ ^ 2 * (((X : K⟦X⟧) * u) ^ 2; X ^ 2)_∞ *
        (((u⁻¹ : K⟦X⟧ˣ) : K⟦X⟧) ^ 2; X ^ 2)_∞ *
        (bInv (((X : K⟦X⟧) * u); X ^ 2)_∞ *
          bInv (((X : K⟦X⟧) * ((u⁻¹ : K⟦X⟧ˣ) : K⟦X⟧)); X ^ 2)_∞) ^ 2 := by
  have h := k2_P216_at h2 u
  have hu : ((u⁻¹ : K⟦X⟧ˣ) : K⟦X⟧) * u = 1 := u.inv_mul
  by_cases h1 : 1 - (u : K⟦X⟧) ^ 2 = 0
  · have hu2 : (u : K⟦X⟧) ^ 2 = 1 := by linear_combination -h1
    have hi : ((u⁻¹ : K⟦X⟧ˣ) : K⟦X⟧) = u := by
      linear_combination (u : K⟦X⟧) * hu - (u⁻¹ : K⟦X⟧ˣ).val * hu2
    have hi2 : ((u⁻¹ : K⟦X⟧ˣ) : K⟦X⟧) ^ 2 = 1 := by rw [hi, hu2]
    rw [hi2, k2_poch_one, hi]
    ring
  · refine mul_left_cancel₀ h1 ?_
    have e : (1 - (u : K⟦X⟧) ^ 2) = u * (((u⁻¹ : K⟦X⟧ˣ) : K⟦X⟧) - u) := by
      linear_combination -hu
    linear_combination -(u : K⟦X⟧) * h +
      (k2_Lw (u : K⟦X⟧) - k2_Lw ((u⁻¹ : K⟦X⟧ˣ) : K⟦X⟧)) * e

/-- Lemma P124 (ii) in the form with the division, in `K((s))`. -/
theorem k2_P124_ii_div (h2 : (2 : K) ≠ 0) (u : K⟦X⟧ˣ) (hu : (u : K⟦X⟧) ^ 2 ≠ 1) :
    ((k2_Lw (u : K⟦X⟧) - k2_Lw ((u⁻¹ : K⟦X⟧ˣ) : K⟦X⟧) : K⟦X⟧) : K⸨X⸩) =
      ((X * PQ * k2_ev u Θ * k2_ev u E ^ 2 : K⟦X⟧) : K⸨X⸩) /
        ((((u⁻¹ : K⟦X⟧ˣ) : K⟦X⟧) : K⸨X⸩) - ((u : K⟦X⟧) : K⸨X⸩)) := by
  have hne : ((u⁻¹ : K⟦X⟧ˣ) : K⟦X⟧) - (u : K⟦X⟧) ≠ 0 := by
    intro h0
    have hu' : ((u⁻¹ : K⟦X⟧ˣ) : K⟦X⟧) * u = 1 := u.inv_mul
    apply hu
    linear_combination -(u : K⟦X⟧) * h0 + hu'
  have hne' : (((((u⁻¹ : K⟦X⟧ˣ) : K⟦X⟧)) : K⸨X⸩) - ((u : K⟦X⟧) : K⸨X⸩)) ≠ 0 := by
    rw [← map_sub]
    exact (map_ne_zero_iff _ (HahnSeries.ofPowerSeries_injective)).2 hne
  rw [eq_div_iff hne', ← map_sub, ← map_mul]
  congr 1
  have h := congrArg (k2_ev u) (lemmaP216 (K := K) h2)
  simp only [map_mul, map_sub, k2_ev_ι, k2_ev_z, k2_ev_Lsz, k2_ev_Lszi] at h
  simp only [zpow_neg, zpow_one] at h
  linear_combination -h

/-- Every `x ∈ K((s))` with `|Q| < |x| < 1`, i.e. `v(x) = v(s)`, is `s·u` with `u` a unit of
`K[[s]]`; then `Q/x = s·u⁻¹`. -/
lemma k2_exists_unit {x : K⸨X⸩} (hx : Valued.v x = Valued.v ((X : K⟦X⟧) : K⸨X⸩)) :
    ∃ u : K⟦X⟧ˣ, x = ((X * (u : K⟦X⟧) : K⟦X⟧) : K⸨X⸩) ∧
      ((X * ((u⁻¹ : K⟦X⟧ˣ) : K⟦X⟧) : K⟦X⟧) : K⸨X⸩) = ((X ^ 2 : K⟦X⟧) : K⸨X⸩) / x := by
  have hX : ((X : K⟦X⟧) : K⸨X⸩) ≠ 0 := by
    rw [Ne, ← map_zero (HahnSeries.ofPowerSeries ℤ K)]
    exact fun h ↦ PowerSeries.X_ne_zero (HahnSeries.ofPowerSeries_injective h)
  have hvX : Valued.v ((X : K⟦X⟧) : K⸨X⸩) ≠ 0 := (map_ne_zero _).2 hX
  have hx0 : x ≠ 0 := by
    rintro rfl; rw [map_zero] at hx; exact hvX hx.symm
  have hy : Valued.v (x / (X : K⟦X⟧)) ≤ 1 := by rw [map_div₀, hx, div_self hvX]
  have hy' : Valued.v ((X : K⟦X⟧) / x : K⸨X⸩) ≤ 1 := by
    rw [map_div₀, hx, div_self hvX]
  obtain ⟨F, hF⟩ := (LaurentSeries.val_le_one_iff_eq_coe K _).1 hy
  obtain ⟨G, hG⟩ := (LaurentSeries.val_le_one_iff_eq_coe K _).1 hy'
  have hFG : F * G = 1 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    rw [map_mul, map_one]
    rw [hF, hG]
    field_simp
  refine ⟨⟨F, G, hFG, by rw [mul_comm]; exact hFG⟩, ?_, ?_⟩
  · change x = HahnSeries.ofPowerSeries ℤ K (X * F)
    rw [map_mul]
    rw [hF]
    field_simp
  · change HahnSeries.ofPowerSeries ℤ K (X * G) = _
    rw [map_mul, map_pow]
    rw [hG]
    field_simp

/-- **Lemma P124** (v148): (i) `γ₁ = 1`, `γ₂ = 2`, `γ_{n+2} = Qⁿγ_n + 2`, equivalently
`L(x) = x²L(Qx) + x(1 + x)/(1 − x)`; (ii) for `Q < |x| < 1`,
`L(x) − L(Q/x) = x(Q)∞²(x²; Q)∞(Q/x²; Q)∞/((x; Q)∞(Q/x; Q)∞)²`, and for `x = sz`,
`L(sz) − L(s/z) = s(Q)∞Θ(z)E(z)²/(z⁻¹ − z)`.

Scope: `Q = s²`. (i) in `K[[s]]`, `K` any field, the recurrence for every `n ≥ 0` (`γ₀ = 0`);
`L` as a formal power series in `x` over `K[[s]]` (`k2_L`), `1/(1 − x)` as `Σ xᵏ`, also in the
form `(1 − x)(L(x) − x²L(Qx)) = x(1 + x)`. (ii) for `K` a field with `2 ≠ 0`, in three forms:
in `K[z, z⁻¹][[s]]` multiplied by `z⁻¹ − z`, `s(Q)∞·Θ·E·E = (z⁻¹ − z)(L(sz) − L(s/z))`
(`lemmaP216` of v201); for every `x ∈ K((s))` with `v(x) = v(s)` (the annulus `Q < |x| < 1`):
`x = su` with `u` a unit of `K[[s]]`, `Q/x = su⁻¹`, and the identity for `x` in `K[[s]]`,
`L(x) = Σ γ_n xⁿ` (`k2_Lw u`), the quotient by the unit `((x; Q)∞(Q/x; Q)∞)²` written with
`bInv`, no exclusion needed (both sides vanish at `x² = Q`); and the form with the division by
`z⁻¹ − z` in `K((s))` for `z = u` a unit of `K[[s]]` with `u² ≠ 1`, `Θ(u)`, `E(u)` the images
of `Θ`, `E` under the evaluation `z ↦ u` (`k2_ev`, continuous, from Mathlib's
`PowerSeries.eval₂Hom`). The analytic statement for complex `Q` follows by the same identity of
convergent series; not formalised.

[formalises: v148 Lemma P124] -/
theorem lemmaP124 (h2 : (2 : K) ≠ 0) :
    ((γ 1 : K⟦X⟧) = 1 ∧ (γ 2 : K⟦X⟧) = 2 ∧ ∀ n, (γ (n + 2) : K⟦X⟧) = X ^ (2 * n) * γ n + 2) ∧
    (k2_L : PowerSeries (K⟦X⟧)) =
      X ^ 2 * rescale ((X : K⟦X⟧) ^ 2) k2_L + X * (1 + X) * PowerSeries.mk 1 ∧
    (1 - X) * ((k2_L : PowerSeries (K⟦X⟧)) - X ^ 2 * rescale ((X : K⟦X⟧) ^ 2) k2_L) =
      X * (1 + X) ∧
    ι (X * PQ) * (Θ * E * E) = (z (-1) - z 1) * (Lsz - Lszi : ZR K) ∧
    (∀ x : K⸨X⸩, Valued.v x = Valued.v ((X : K⟦X⟧) : K⸨X⸩) →
      ∃ u : K⟦X⟧ˣ, x = ((X * (u : K⟦X⟧) : K⟦X⟧) : K⸨X⸩) ∧
        ((X * ((u⁻¹ : K⟦X⟧ˣ) : K⟦X⟧) : K⟦X⟧) : K⸨X⸩) = ((X ^ 2 : K⟦X⟧) : K⸨X⸩) / x ∧
        k2_Lw (u : K⟦X⟧) - k2_Lw ((u⁻¹ : K⟦X⟧ˣ) : K⟦X⟧) =
          X * (u : K⟦X⟧) * PQ ^ 2 * (((X : K⟦X⟧) * u) ^ 2; X ^ 2)_∞ *
            (((u⁻¹ : K⟦X⟧ˣ) : K⟦X⟧) ^ 2; X ^ 2)_∞ *
            (bInv (((X : K⟦X⟧) * u); X ^ 2)_∞ *
              bInv (((X : K⟦X⟧) * ((u⁻¹ : K⟦X⟧ˣ) : K⟦X⟧)); X ^ 2)_∞) ^ 2) ∧
    (∀ u : K⟦X⟧ˣ, (u : K⟦X⟧) ^ 2 ≠ 1 →
      ((k2_Lw (u : K⟦X⟧) - k2_Lw ((u⁻¹ : K⟦X⟧ˣ) : K⟦X⟧) : K⟦X⟧) : K⸨X⸩) =
        ((X * PQ * k2_ev u Θ * k2_ev u E ^ 2 : K⟦X⟧) : K⸨X⸩) /
          ((((u⁻¹ : K⟦X⟧ˣ) : K⟦X⟧) : K⸨X⸩) - ((u : K⟦X⟧) : K⸨X⸩))) := by
  refine ⟨lemmaP124_i, k2_L_fe, k2_L_fe', lemmaP216 h2, fun x hx ↦ ?_,
    fun u hu ↦ k2_P124_ii_div h2 u hu⟩
  obtain ⟨u, h1, h2'⟩ := k2_exists_unit hx
  exact ⟨u, h1, h2', k2_P124_ii h2 u⟩

end MockTheta.K2P124
