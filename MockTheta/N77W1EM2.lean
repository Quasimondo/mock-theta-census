module

public import MockTheta.N77W1Gauss
import Mathlib.Tactic

/-!
# The 2D Euler–Maclaurin expansion of `Σ_{a,b≥0} F(h(a + α), h(b + β))` (v283 §1)

With `F = n77_w1_F`, `c_k(α) = B_{k+1}(α)/(k+1)!`, `J_k = ∫₀^∞ ∂_z^kF(0, Y) dY` and the corner
coefficients `D(k, ℓ) = ∂_y^ℓ∂_z^kF(0, 0)`:

* `n77_w1_em2`: for `K ≥ 1`, `α, β ∈ [0, 1]` there is `C` with, for `0 < h ≤ 1`,
  `h·S = h⁻¹∬F − Σ_{k<K}(c_k(α) + c_k(β))hᵏJ_k + Σ_{k,ℓ<K}c_k(α)c_ℓ(β)h^{k+ℓ+1}D(k, ℓ) + E`,
  `|E| ≤ C·h^{K−1}`, where `S = Σ_b Σ_a F(h(a + α), h(b + β))`: the 1D formula
  (`QSeries.Analytic.hasSum_eulerMaclaurin_entire`) in `a` for each `b`, then in `b` for the
  integral `I`, the boundary functions `φ_k` and the summed remainders;
* `n77_w1_corner_refl`: the corner sum is invariant under `(α, β) ↦ (1 − β, 1 − α)`
  (`B_n(1 − x) = (−1)ⁿB_n(x)`, `D(k, ℓ) = D(ℓ, k)`, `D(k, ℓ) = 0` for `k + ℓ` odd).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Finset QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

/-- `c_k(α) = B_{k+1}(α)/(k+1)!`. -/
def n77_w1_c (k : ℕ) (α : ℝ) : ℂ := ((bernoulliFun (k + 1) α / (k + 1)! : ℝ) : ℂ)

/-- `J_k = ∫₀^∞ φ_k(Y) dY`. -/
def n77_w1_J (k : ℕ) : ℂ := ∫ Y in Ioi (0 : ℝ), n77_w1_phi k Y

/-- The double sum `S(α, β; h) = Σ_b Σ_a F(h(a + α), h(b + β))`. -/
def n77_w1_S (α β h : ℝ) : ℂ :=
  ∑' b : ℕ, ∑' a : ℕ, n77_w1_F ((h * (a + α) : ℝ) : ℂ) ((h * (b + β) : ℝ) : ℂ)

/-- The corner sum `Σ_{k,ℓ<K} c_k(α)c_ℓ(β)h^{k+ℓ+1}D(k, ℓ)`. -/
def n77_w1_corner (K : ℕ) (α β h : ℝ) : ℂ :=
  ∑ k ∈ range K, ∑ ℓ ∈ range K, n77_w1_c k α * n77_w1_c ℓ β * (h : ℂ) ^ (k + ℓ + 1) * n77_w1_D k ℓ

lemma n77_w1_F_decayY {Y : ℝ} (hY : 0 ≤ Y) :
    ExpDecayDisc (fun z ↦ n77_w1_F z Y) (Real.exp 501 * Real.exp (-Y)) := by
  intro X hX z hz
  have := n77_w1_F_bound hX hY (z := z) (y := Y) (by linarith) (by simp)
  linarith [show Real.exp 501 * Real.exp (-X) * Real.exp (-Y) =
    Real.exp 501 * Real.exp (-Y) * Real.exp (-X) by ring]

lemma n77_w1_geom_le {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) : h / (1 - Real.exp (-h)) ≤ 2 := by
  have h1 : 1 + h ≤ Real.exp h := by linarith [Real.add_one_le_exp h]
  have h2 : Real.exp (-h) * Real.exp h = 1 := by rw [← Real.exp_add]; simp
  have h3 : Real.exp (-h) ≤ 1 / (1 + h) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith [Real.exp_pos (-h)]
  have h4 : h / 2 ≤ 1 - Real.exp (-h) := by
    have : 1 / (1 + h) ≤ 1 - h / 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  rw [div_le_iff₀ (by linarith)]; linarith

/-- **The 2D Euler–Maclaurin expansion.** -/
theorem n77_w1_em2 {K : ℕ} (hK : 1 ≤ K) {α β : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (hβ : β ∈ Icc (0 : ℝ) 1) : ∃ C : ℝ, ∀ h : ℝ, 0 < h → h ≤ 1 → ∃ E : ℂ,
      ‖E‖ ≤ C * h ^ (K - 1) ∧
      (h : ℂ) * n77_w1_S α β h = (h : ℂ)⁻¹ * (∫ Y in Ioi (0 : ℝ), n77_w1_I Y) -
        ∑ k ∈ range K, (n77_w1_c k α + n77_w1_c k β) * (h : ℂ) ^ k * n77_w1_J k +
        n77_w1_corner K α β h + E := by
  obtain ⟨M, hM0, hEM⟩ := hasSum_eulerMaclaurin_entire hK
  set e5 := Real.exp 501
  refine ⟨M * e5 * (3 + ∑ k ∈ range K, ‖n77_w1_c k α‖ * k !), fun h hh hh1 ↦ ?_⟩
  set Yb : ℕ → ℝ := fun b ↦ h * (b + β)
  have hYb : ∀ b, 0 ≤ Yb b := fun b ↦ by have := hβ.1; positivity
  -- the expansion in `a` for each `b`
  set main : ℕ → ℂ := fun b ↦ (h : ℂ)⁻¹ * n77_w1_I (Yb b) -
    ∑ k ∈ range K, n77_w1_c k α * ((h : ℂ) ^ k * n77_w1_phi k (Yb b))
  set ρ : ℕ → ℂ := fun b ↦
    (∑' a : ℕ, n77_w1_F ((h * (a + α) : ℝ) : ℂ) (Yb b)) - main b
  have hρ : ∀ b, ‖ρ b‖ ≤ M * e5 * h ^ (K - 1) * Real.exp (-h) ^ b := by
    intro b
    obtain ⟨r, hr, hS⟩ := hEM (fun z ↦ n77_w1_F z (Yb b)) _ (n77_w1_F_diff _)
      (n77_w1_F_decayY (hYb b)) α hα h hh
    have : ρ b = r := by
      simp only [ρ, main, hS.tsum_eq, n77_w1_I, n77_w1_phi, n77_w1_c]; ring
    rw [this]
    refine hr.trans ?_
    have hb : Real.exp (-(Yb b)) ≤ Real.exp (-h) ^ b := by
      rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.2
      simp only [Yb]; nlinarith [hβ.1]
    calc M * (e5 * Real.exp (-(Yb b))) * h ^ (K - 1) ≤
        M * (e5 * Real.exp (-h) ^ b) * h ^ (K - 1) := by
          gcongr
      _ = _ := by ring
  have hq : Real.exp (-h) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hgeo := (hasSum_geometric_of_lt_one (Real.exp_pos (-h)).le hq).mul_left
    (M * e5 * h ^ (K - 1))
  have hρs : Summable ρ := Summable.of_norm_bounded hgeo.summable hρ
  have hρn : ‖∑' b, ρ b‖ ≤ M * e5 * h ^ (K - 1) * (1 - Real.exp (-h))⁻¹ :=
    tsum_of_norm_bounded hgeo hρ
  -- the sums over `b`
  obtain ⟨r1, hr1, hS1⟩ := hEM n77_w1_I _ n77_w1_I_diff n77_w1_I_decay β hβ h hh
  have h2 := fun k ↦ hEM (n77_w1_phi k) _ (n77_w1_phi_diff k) (n77_w1_phi_decay k) β hβ h hh
  choose r2 hr2 hS2 using h2
  have hsum : HasSum (fun b ↦ main b + ρ b) ((h : ℂ)⁻¹ * ((h : ℂ)⁻¹ *
      (∫ x in Ioi (0 : ℝ), n77_w1_I x) - ∑ ℓ ∈ range K, n77_w1_c ℓ β *
        ((h : ℂ) ^ ℓ * iteratedDeriv ℓ n77_w1_I 0) + r1) -
      ∑ k ∈ range K, n77_w1_c k α * ((h : ℂ) ^ k * ((h : ℂ)⁻¹ *
        (∫ x in Ioi (0 : ℝ), n77_w1_phi k x) - ∑ ℓ ∈ range K, n77_w1_c ℓ β *
          ((h : ℂ) ^ ℓ * iteratedDeriv ℓ (n77_w1_phi k) 0) + r2 k)) + ∑' b, ρ b) := by
    refine HasSum.add (HasSum.sub (hS1.mul_left _) (hasSum_sum fun k _ ↦ ?_)) hρs.hasSum
    exact ((hS2 k).mul_left _).mul_left _
  have hS : n77_w1_S α β h = ∑' b, (main b + ρ b) := by
    simp only [n77_w1_S, ρ]; congr 1; funext b; ring
  rw [hS, hsum.tsum_eq]
  refine ⟨r1 - ∑ k ∈ range K, n77_w1_c k α * (h : ℂ) ^ (k + 1) * r2 k + (h : ℂ) * ∑' b, ρ b, ?_, ?_⟩
  · have hk : ∀ k ∈ range K, ‖n77_w1_c k α * (h : ℂ) ^ (k + 1) * r2 k‖ ≤
        ‖n77_w1_c k α‖ * k ! * (M * e5 * h ^ (K - 1)) := by
      intro k _
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hh.le]
      have := hr2 k
      have hp : h ^ (k + 1) ≤ 1 := pow_le_one₀ hh.le hh1
      calc ‖n77_w1_c k α‖ * h ^ (k + 1) * ‖r2 k‖ ≤
          ‖n77_w1_c k α‖ * 1 * (M * (k ! * e5) * h ^ (K - 1)) := by
            gcongr
        _ = _ := by ring
    have h3 : ‖(h : ℂ) * ∑' b, ρ b‖ ≤ 2 * (M * e5 * h ^ (K - 1)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
      have hg := n77_w1_geom_le hh hh1
      have hpos : 0 < 1 - Real.exp (-h) := by linarith
      calc h * ‖∑' b, ρ b‖ ≤ h * (M * e5 * h ^ (K - 1) * (1 - Real.exp (-h))⁻¹) := by gcongr
        _ = h / (1 - Real.exp (-h)) * (M * e5 * h ^ (K - 1)) := by field_simp
        _ ≤ 2 * (M * e5 * h ^ (K - 1)) := by gcongr
    calc _ ≤ ‖r1 - ∑ k ∈ range K, n77_w1_c k α * (h : ℂ) ^ (k + 1) * r2 k‖ +
          ‖(h : ℂ) * ∑' b, ρ b‖ := norm_add_le _ _
      _ ≤ ‖r1‖ + ∑ k ∈ range K, ‖n77_w1_c k α * (h : ℂ) ^ (k + 1) * r2 k‖ +
          ‖(h : ℂ) * ∑' b, ρ b‖ := by
          gcongr; exact (norm_sub_le _ _).trans (by gcongr; exact norm_sum_le _ _)
      _ ≤ M * e5 * h ^ (K - 1) + ∑ k ∈ range K, ‖n77_w1_c k α‖ * k ! * (M * e5 * h ^ (K - 1)) +
          2 * (M * e5 * h ^ (K - 1)) := add_le_add (add_le_add hr1 (Finset.sum_le_sum hk)) h3
      _ = _ := by rw [← Finset.sum_mul]; ring
  · have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    have e1 : ∑ ℓ ∈ range K, n77_w1_c ℓ β * ((h : ℂ) ^ ℓ * iteratedDeriv ℓ n77_w1_I 0) =
        ∑ k ∈ range K, n77_w1_c k β * (h : ℂ) ^ k * n77_w1_J k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [n77_w1_I_deriv, n77_w1_J]; ring
    have e2 : ∀ k, (h : ℂ) * (n77_w1_c k α * ((h : ℂ) ^ k * ((h : ℂ)⁻¹ *
        (∫ x in Ioi (0 : ℝ), n77_w1_phi k x) - ∑ ℓ ∈ range K, n77_w1_c ℓ β *
          ((h : ℂ) ^ ℓ * iteratedDeriv ℓ (n77_w1_phi k) 0) + r2 k))) =
        n77_w1_c k α * (h : ℂ) ^ k * n77_w1_J k - ∑ ℓ ∈ range K, n77_w1_c k α * n77_w1_c ℓ β *
          (h : ℂ) ^ (k + ℓ + 1) * n77_w1_D k ℓ + n77_w1_c k α * (h : ℂ) ^ (k + 1) * r2 k := by
      intro k
      have : ∑ ℓ ∈ range K, n77_w1_c k α * n77_w1_c ℓ β * (h : ℂ) ^ (k + ℓ + 1) * n77_w1_D k ℓ =
          n77_w1_c k α * (h : ℂ) ^ (k + 1) * ∑ ℓ ∈ range K, n77_w1_c ℓ β *
            ((h : ℂ) ^ ℓ * iteratedDeriv ℓ (n77_w1_phi k) 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [n77_w1_D, pow_add, pow_add, pow_add]; ring
      rw [this, n77_w1_J]; field_simp; ring
    have e3 : (h : ℂ) * ∑ k ∈ range K, n77_w1_c k α * ((h : ℂ) ^ k * ((h : ℂ)⁻¹ *
        (∫ x in Ioi (0 : ℝ), n77_w1_phi k x) - ∑ ℓ ∈ range K, n77_w1_c ℓ β *
          ((h : ℂ) ^ ℓ * iteratedDeriv ℓ (n77_w1_phi k) 0) + r2 k)) =
        ∑ k ∈ range K, n77_w1_c k α * (h : ℂ) ^ k * n77_w1_J k - n77_w1_corner K α β h +
          ∑ k ∈ range K, n77_w1_c k α * (h : ℂ) ^ (k + 1) * r2 k := by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ ↦ e2 k, Finset.sum_add_distrib,
        Finset.sum_sub_distrib]
      rfl
    have e4 : ∑ k ∈ range K, (n77_w1_c k α + n77_w1_c k β) * (h : ℂ) ^ k * n77_w1_J k =
        ∑ k ∈ range K, n77_w1_c k α * (h : ℂ) ^ k * n77_w1_J k +
          ∑ k ∈ range K, n77_w1_c k β * (h : ℂ) ^ k * n77_w1_J k := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [mul_add, mul_sub, e3, e1, e4, ← mul_assoc, mul_add, mul_sub, ← mul_assoc,
      mul_inv_cancel₀ hh0, one_mul]
    ring

/-- The corner sum is invariant under `(α, β) ↦ (1 − β, 1 − α)`. -/
theorem n77_w1_corner_refl (K : ℕ) (α β h : ℝ) :
    n77_w1_corner K (1 - β) (1 - α) h = n77_w1_corner K α β h := by
  have hc : ∀ k x, n77_w1_c k (1 - x) = (-1) ^ (k + 1) * n77_w1_c k x := fun k x ↦ by
    simp only [n77_w1_c, bernoulliFun_eval_one_sub]; push_cast; ring
  unfold n77_w1_corner
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [hc, hc, n77_w1_D_symm ℓ k]
  rcases Nat.even_or_odd (k + ℓ) with he | ho
  · obtain ⟨p, hp⟩ := he
    have : ((-1 : ℂ) ^ (ℓ + 1) * (-1) ^ (k + 1)) = 1 := by
      rw [← pow_add, show ℓ + 1 + (k + 1) = 2 * (p + 1) by omega, pow_mul]; norm_num
    rw [show ℓ + k + 1 = k + ℓ + 1 by ring]
    linear_combination (n77_w1_c ℓ β * n77_w1_c k α * (h : ℂ) ^ (k + ℓ + 1) * n77_w1_D k ℓ) * this
  · rw [n77_w1_D_odd ho]; simp

end MockTheta.N77
