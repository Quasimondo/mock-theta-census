module

public import MockTheta.N75ET186
public import MockTheta.N46G0
import Mathlib.Tactic

/-!
# v180 Theorem 185: a factor `(−q)` and an alternating variable at even order

Case A of v180: `f = Σ_g T_g·I_g` with `T_g = s_g^g q^{(a_g g² + d_g g)/2}(−q)_g` and the
alternating sum `I_g = Σ_h σ^h q^{(αh² + δh)/2 + bgh}/(−q)_h` of v178, at `q = ζe^{−t}`, `ζ` a
primitive root of unity of even order `N = 2M`. Given Theorem 181 of v178 (the expansion of `I_g`
by the terms `c_j(g)` at negative indices, as the hypothesis `n75_H181`) and `S_F < 0`
(`n75_SFneg`), Lemma P174 of v180 gives `f = −Σ_{g<NJ} Σ_{j=1}^{NJ} T_g c_j(g) + O(t^J)`, the limit
`f^♮(ζ)` and the expansion to all orders.
-/

@[expose] public section

open Finset Complex Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open MockTheta.N55 MockTheta.N57 MockTheta.N69 MockTheta.N46 QSeries.Analytic

/-- `R(U; Θ) = π²/6 − Re Li₂(e^{−U−iΘ})`. -/
def n75_R (U Θ : ℝ) : ℝ := π ^ 2 / 6 - (V210.Li2 (cexp (-(U : ℂ) - Θ * I))).re

/-- `Θ₀ = π/(2α − 1)`. -/
def n75_Θ0 (α : ℤ) : ℝ := π / (2 * α - 1)

/-- `αΘ₀²/2 − πΘ₀`. -/
def n75_κ0 (α : ℤ) : ℝ := α * n75_Θ0 α ^ 2 / 2 - π * n75_Θ0 α

/-- `W(V) = sup_{U≥0} (−αU²/2 − bVU + R(U; Θ₀))` (Theorem 181 of v178). -/
def n75_W (α b : ℤ) (V : ℝ) : ℝ :=
  sSup ((fun U : ℝ ↦ -(α * U ^ 2 / 2) - b * V * U + n75_R U (n75_Θ0 α)) '' Set.Ici 0)

/-- `T_g = s_g^g q^{(a_g g² + d_g g)/2}(−q)_g`. -/
def n75_T (ag dg : ℤ) (sg q : ℂ) (g : ℕ) : ℂ :=
  sg ^ g * q ^ ((ag * g ^ 2 + dg * g) / 2) * qPochhammer (-q) q g

/-- The alternating sum `I_g = Σ_h σ^h q^{(αh² + δh)/2 + bgh}/(−q)_h`. -/
def n75_I (α δ b : ℤ) (σ q : ℂ) (g : ℕ) : ℂ :=
  ∑' h : ℕ, σ ^ h * q ^ ((α * h ^ 2 + δ * h) / 2 + b * g * h) / qPochhammer (-q) q h

/-- The exponent `((α − 1)j² − (δ − 1)j)/2` of `c_j`. -/
def n75_E0 (α δ : ℤ) (j : ℕ) : ℤ := ((α - 1) * j ^ 2 - (δ - 1) * j) / 2

/-- The term at `h = −j`: `c_j(g) = 2σ^j q^{((α−1)j²−(δ−1)j)/2 − bjg}(−q)_{j−1}`. -/
def n75_c (α δ b : ℤ) (σ q : ℂ) (g j : ℕ) : ℂ :=
  2 * σ ^ j * q ^ (n75_E0 α δ j - b * j * g) * qPochhammer (-q) q (j - 1)

/-- Case A: `f = Σ_g T_g·I_g`. -/
def n75_fA (ag dg α δ b : ℤ) (sg σ q : ℂ) : ℂ :=
  ∑' g : ℕ, n75_T ag dg sg q g * n75_I α δ b σ q g

/-- **Theorem 181 of v178** for the parameters `(α, δ, σ, b)` at `ζ`, as a hypothesis: for every
`J₁ ≥ 1` there are `C, C₁, p` with
`|I_g + Σ_{j=1}^{NJ₁} c_j(g)| ≤ C·e^{C₁v}·t^{J₁−1} + (C/t^p)·e^{C₁v}·e^{(W(V)+αΘ₀²/2−πΘ₀)/(N²t)}`,
`v = gt`, `V = Nv`, for all `g ≥ 0` and `0 < t ≤ 1`. -/
def n75_H181 (M : ℕ) (ζ : ℂ) (α δ b : ℤ) (σ : ℂ) : Prop :=
  ∀ J₁ : ℕ, 1 ≤ J₁ → ∃ C C₁ : ℝ, ∃ p : ℕ, ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ g : ℕ,
    ‖n75_I α δ b σ (ζ * cexp (-(t : ℂ))) g +
      ∑ j ∈ Icc 1 (2 * M * J₁), n75_c α δ b σ (ζ * cexp (-(t : ℂ))) g j‖ ≤
      C * Real.exp (C₁ * (g * t)) * t ^ (J₁ - 1) + C / t ^ p * Real.exp (C₁ * (g * t)) *
        Real.exp ((n75_W α b (2 * M * (g * t)) + n75_κ0 α) / ((2 * M) ^ 2 * t))

/-- `S_F < 0`: the supremum of `−αU²/2 − bUV − a_gV²/2 − A(V) + R(U; Θ₀) + αΘ₀²/2 − πΘ₀` over
`U, V ≥ 0` is negative. -/
def n75_SFneg (ag α b : ℤ) : Prop :=
  ∃ s : ℝ, s < 0 ∧ ∀ U V : ℝ, 0 ≤ U → 0 ≤ V →
    -(α * U ^ 2 / 2) - b * U * V - ag * V ^ 2 / 2 - n57c_A V + n75_R U (n75_Θ0 α) +
      n75_κ0 α ≤ s

/-! ### Real inequalities -/

lemma n75_R_le {U : ℝ} (hU : 0 ≤ U) (Θ : ℝ) : n75_R U Θ ≤ π ^ 2 / 3 := by
  unfold n75_R
  have hz : ‖cexp (-(U : ℂ) - Θ * I)‖ ≤ 1 := by
    rw [Complex.norm_exp]
    simp only [sub_re, neg_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, sub_zero]
    exact Real.exp_le_one_iff.2 (by linarith)
  have h1 := n46_norm_Li2_le hz
  have h2 := Complex.abs_re_le_norm (V210.Li2 (cexp (-(U : ℂ) - Θ * I)))
  have h3 := neg_abs_le (V210.Li2 (cexp (-(U : ℂ) - Θ * I))).re
  linarith

lemma n75_W_le {α : ℤ} (hα : 0 < α) (b : ℤ) (V : ℝ) :
    n75_W α b V ≤ (b : ℝ) ^ 2 * V ^ 2 / (2 * α) + π ^ 2 / 3 := by
  unfold n75_W
  have hα' : (0 : ℝ) < α := by exact_mod_cast hα
  refine csSup_le ⟨_, ⟨0, Set.mem_Ici.2 le_rfl, rfl⟩⟩ ?_
  rintro _ ⟨U, hU, rfl⟩
  have hR := n75_R_le (Set.mem_Ici.1 hU) (n75_Θ0 α)
  have hsq : -((α : ℝ) * U ^ 2 / 2) - b * V * U ≤ (b : ℝ) ^ 2 * V ^ 2 / (2 * α) := by
    rw [show (b : ℝ) ^ 2 * V ^ 2 / (2 * α) = -((α : ℝ) * U ^ 2 / 2) - b * V * U +
      ((α : ℝ) * U + b * V) ^ 2 / (2 * α) by field_simp; ring]
    have : 0 ≤ ((α : ℝ) * U + b * V) ^ 2 / (2 * α) := by positivity
    linarith
  linarith

lemma n75_A_nonneg {V : ℝ} (hV : 0 ≤ V) : 0 ≤ n57c_A V := by
  rw [n57c_A_eq_integral hV]
  refine intervalIntegral.integral_nonneg hV fun s hs ↦ ?_
  have h1 : 1 - Real.exp (-s) ≤ 1 := by linarith [Real.exp_pos (-s)]
  have h0 : 0 ≤ 1 - Real.exp (-s) := by
    have := Real.exp_le_one_iff.2 (by linarith [hs.1] : -s ≤ 0); linarith
  have := Real.log_nonpos h0 h1
  linarith

/-- The exponent `Ψ_F(V) = W(V) − a_gV²/2 − A(V) + αΘ₀²/2 − πΘ₀` is at most `s` (by `S_F ≤ s`)
and at most `K − λV²`; hence at most `s/2 − μV²` with `μ > 0`. -/
lemma n75_Psi_le {ag α b : ℤ} (hα : 0 < α) (hag : 0 < ag) (hb : b ^ 2 < ag * α) {s : ℝ}
    (hs : s < 0) (hS : ∀ U V : ℝ, 0 ≤ U → 0 ≤ V →
      -(α * U ^ 2 / 2) - b * U * V - ag * V ^ 2 / 2 - n57c_A V + n75_R U (n75_Θ0 α) +
        n75_κ0 α ≤ s) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ V : ℝ, 0 ≤ V →
      n75_W α b V - ag * V ^ 2 / 2 - n57c_A V + n75_κ0 α ≤ s / 2 - μ * V ^ 2 := by
  have hα' : (0 : ℝ) < α := by exact_mod_cast hα
  set K : ℝ := π ^ 2 / 3 + |n75_κ0 α| + 1 with hK
  have hK0 : 0 < K := by positivity
  set lam : ℝ := ((ag : ℝ) * α - b ^ 2) / (2 * α) with hlam
  have hlam0 : 0 < lam := by
    have : (0 : ℝ) < ag * α - b ^ 2 := by
      have : ((b : ℤ) : ℝ) ^ 2 < (ag : ℝ) * α := by exact_mod_cast hb
      linarith
    positivity
  refine ⟨lam * (-s / 2) / (K - s), by
    have : 0 < K - s := by linarith
    have : 0 < -s / 2 := by linarith
    positivity, fun V hV ↦ ?_⟩
  set x := n75_W α b V - ag * V ^ 2 / 2 - n57c_A V + n75_κ0 α
  have h1 : x ≤ s := by
    have : n75_W α b V ≤ s - n75_κ0 α + ag * V ^ 2 / 2 + n57c_A V := by
      unfold n75_W
      refine csSup_le ⟨_, ⟨0, Set.mem_Ici.2 le_rfl, rfl⟩⟩ ?_
      rintro _ ⟨U, hU, rfl⟩
      have := hS U V (Set.mem_Ici.1 hU) hV
      simp only
      nlinarith
    simp only [x]; linarith
  have h2 : x ≤ K - lam * V ^ 2 := by
    have hW := n75_W_le hα b V
    have hA := n75_A_nonneg hV
    have hk := le_abs_self (n75_κ0 α)
    have : (b : ℝ) ^ 2 * V ^ 2 / (2 * α) - ag * V ^ 2 / 2 = -(lam * V ^ 2) := by
      rw [hlam]; field_simp; ring
    simp only [x]; linarith
  have hKs : 0 < K - s := by linarith
  -- convex combination with `θ = (K − s/2)/(K − s)`
  have e : s / 2 - lam * (-s / 2) / (K - s) * V ^ 2 =
      (K - s / 2) / (K - s) * s + (-s / 2) / (K - s) * (K - lam * V ^ 2) := by
    field_simp; ring
  rw [e]
  have hθ1 : 0 ≤ (K - s / 2) / (K - s) := by
    have : 0 ≤ K - s / 2 := by linarith
    positivity
  have hθ2 : 0 ≤ (-s / 2) / (K - s) := by
    have : 0 ≤ -s / 2 := by linarith
    positivity
  have hsum : (K - s / 2) / (K - s) + (-s / 2) / (K - s) = 1 := by
    field_simp; ring
  calc x = (K - s / 2) / (K - s) * x + (-s / 2) / (K - s) * x := by
        rw [← add_mul, hsum, one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h1 hθ1) (mul_le_mul_of_nonneg_left h2 hθ2)

/-- `Σ_g e^{C₂tg − μtg²} ≤ e^{C₂²/(2μ)}(1 + 2/μ)/t` for `0 < t ≤ 1`. -/
lemma n75_gauss_sum {μ : ℝ} (hμ : 0 < μ) (C₂ : ℝ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    Summable (fun g : ℕ ↦ Real.exp (C₂ * (g * t) - μ * t * g ^ 2)) ∧
    ∑' g : ℕ, Real.exp (C₂ * (g * t) - μ * t * g ^ 2) ≤
      Real.exp (C₂ ^ 2 / (2 * μ)) * (1 + 2 / μ) / t := by
  set r := Real.exp (-(μ * t / 2)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hpt : ∀ g : ℕ, Real.exp (C₂ * (g * t) - μ * t * g ^ 2) ≤
      Real.exp (C₂ ^ 2 / (2 * μ)) * r ^ g := by
    intro g
    rw [hr, ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hg : (g : ℝ) ≤ (g : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos g with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ g := by exact_mod_cast h
        nlinarith
    have h1 : C₂ * (g * t) - μ * t * g ^ 2 ≤ -(μ * t * g ^ 2 / 2) + C₂ ^ 2 * t / (2 * μ) := by
      have : 0 ≤ t / (2 * μ) * (μ * g - C₂) ^ 2 := by positivity
      have e : t / (2 * μ) * (μ * g - C₂) ^ 2 = μ * t * g ^ 2 / 2 - C₂ * (g * t) +
        C₂ ^ 2 * t / (2 * μ) := by field_simp; ring
      linarith
    have h2 : C₂ ^ 2 * t / (2 * μ) ≤ C₂ ^ 2 / (2 * μ) := by
      have : C₂ ^ 2 * t ≤ C₂ ^ 2 := by nlinarith [sq_nonneg C₂]
      exact div_le_div_of_nonneg_right this (by positivity)
    have h3 : -(μ * t * g ^ 2 / 2) ≤ (g : ℝ) * -(μ * t / 2) := by
      have := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ μ * t / 2)
      linarith
    linarith
  have hgeo : Summable (fun g : ℕ ↦ Real.exp (C₂ ^ 2 / (2 * μ)) * r ^ g) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hs : Summable (fun g : ℕ ↦ Real.exp (C₂ * (g * t) - μ * t * g ^ 2)) :=
    Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hpt hgeo
  refine ⟨hs, (hs.tsum_le_tsum hpt hgeo).trans ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  -- `1/(1 − e^{−x}) ≤ 1 + 1/x`
  have hx : 0 < μ * t / 2 := by positivity
  have hle : 1 / (1 - r) ≤ 1 + 2 / (μ * t) := by
    have he := Real.add_one_le_exp (μ * t / 2)
    have hr' : r * Real.exp (μ * t / 2) = 1 := by
      rw [hr, ← Real.exp_add]; simp
    have h1r : 0 < 1 - r := by linarith
    have hE : 0 < Real.exp (μ * t / 2) := Real.exp_pos _
    have hmt : 0 < μ * t := by positivity
    have hrE : r = 1 / Real.exp (μ * t / 2) := by
      field_simp; linarith [hr']
    have hkey : 1 + 2 / (μ * t) ≤ 2 / (μ * t) * Real.exp (μ * t / 2) := by
      have : 2 / (μ * t) * (μ * t / 2 + 1) = 1 + 2 / (μ * t) := by field_simp
      rw [← this]
      exact mul_le_mul_of_nonneg_left he (by positivity)
    have hk2 : r * (1 + 2 / (μ * t)) ≤ 2 / (μ * t) := by
      rw [hrE, div_mul_eq_mul_div, one_mul, div_le_iff₀ hE]; linarith
    rw [div_le_iff₀ h1r]
    nlinarith
  have hfin : 1 + 2 / (μ * t) ≤ (1 + 2 / μ) / t := by
    rw [le_div_iff₀ ht]
    have : 2 / (μ * t) * t = 2 / μ := by field_simp
    nlinarith [div_pos two_pos hμ]
  have := hle.trans hfin
  calc Real.exp (C₂ ^ 2 / (2 * μ)) * (1 - r)⁻¹ = Real.exp (C₂ ^ 2 / (2 * μ)) * (1 / (1 - r)) := by
        rw [one_div]
    _ ≤ Real.exp (C₂ ^ 2 / (2 * μ)) * ((1 + 2 / μ) / t) :=
        mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
    _ = _ := by ring

/-- `t^{−k}·e^{−c/t} ≤ C·t^J` on `(0, 1]` for `c > 0`. -/
lemma n75_exp_neg_div_le {c : ℝ} (hc : 0 < c) (k J : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t : ℝ, 0 < t → t ≤ 1 → Real.exp (-(c / t)) / t ^ k ≤ C * t ^ J := by
  refine ⟨(J + k).factorial / c ^ (J + k), by positivity, fun t ht ht1 ↦ ?_⟩
  have h := Real.pow_div_factorial_le_exp (c / t) (by positivity) (J + k)
  have hpos : 0 < (c / t) ^ (J + k) / (J + k).factorial := by positivity
  have h1 : Real.exp (-(c / t)) ≤ ((c / t) ^ (J + k) / (J + k).factorial)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ hpos h
  have e : ((c / t) ^ (J + k) / (J + k).factorial)⁻¹ / t ^ k =
      (J + k).factorial / c ^ (J + k) * t ^ J := by
    rw [div_pow]; field_simp; ring
  calc Real.exp (-(c / t)) / t ^ k ≤ ((c / t) ^ (J + k) / (J + k).factorial)⁻¹ / t ^ k :=
        div_le_div_of_nonneg_right h1 (by positivity)
    _ = _ := e

end MockTheta.N75
