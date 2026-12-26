module

public import MockTheta.N77M9Kern
public import MockTheta.N77M9Cert
import Mathlib.Tactic

/-!
# From block descent to the integrand bound on a patch (v276 Lemma P377 (3))

A block `(g, α₁, α₂)` (`γ = g°`, `α ∈ [α₁°, α₂°]`) is *good* (`n77_m9_blkOK`) if
`−84 ≤ α₁ ≤ α₂ < g ≤ 83`, `g ≥ −83` and `|α + γ| ≤ 150°` on the block. For `x` with
`α = arg x − γ ∈ [α₁°, α₂°]` the contour is `Γ_γ`, `δ = γ − arg x/2`.

`n77_m9_patch_bound`: Lemma P377 (2) (with `α_max = 84°`, `γ_max = 83°`, `ε_max = 150°`), the
kernel bound and the descent inequalities on the block give
`|H_a(r e^{−iγ})| ≤ C_Φ c_K(83°)·e^{−κ|r|}`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N49 MockTheta.N62

/-- A good block `(g, α₁, α₂)`. -/
def n77_m9_blkOK (b : ℤ × ℤ × ℤ) : Prop :=
  -84 ≤ b.2.1 ∧ b.2.1 ≤ b.2.2 ∧ b.2.2 < b.1 ∧ b.1 ≤ 83 ∧ -83 ≤ b.1 ∧
    -150 ≤ b.2.1 + b.1 ∧ b.2.2 + b.1 ≤ 150

instance (b : ℤ × ℤ × ℤ) : Decidable (n77_m9_blkOK b) := by
  unfold n77_m9_blkOK; infer_instance

lemma n77_m9_deg_add (u v : ℤ) : n77_m9_deg (u + v) = n77_m9_deg u + n77_m9_deg v := by
  unfold n77_m9_deg; push_cast; ring

lemma n77_m9_deg_lt {u v : ℤ} (h : u < v) : n77_m9_deg u < n77_m9_deg v := by
  unfold n77_m9_deg
  have : (u : ℝ) < v := by exact_mod_cast h
  have := Real.pi_pos
  apply div_lt_div_of_pos_right _ (by norm_num); nlinarith

lemma n77_m9_deg84 : n77_m9_deg 84 < π / 2 := by
  have := n77_m9_deg_lt (show (84 : ℤ) < 90 by norm_num); rwa [n77_m9_deg_90] at this

/-- `c_K` decreases in `cos γ`. -/
lemma n77_m9_cK_le {γ γ' : ℝ} (h0 : 0 < Real.cos γ') (h : Real.cos γ' ≤ Real.cos γ) :
    n77_m9_cK γ ≤ n77_m9_cK γ' := by
  unfold n77_m9_cK
  have hpi := Real.pi_pos
  have h1 : Real.exp (-(π / 2 * Real.cos γ')) < 1 :=
    Real.exp_lt_one_iff.2 (by nlinarith)
  have h2 : Real.exp (-(π / 2 * Real.cos γ)) ≤ Real.exp (-(π / 2 * Real.cos γ')) :=
    Real.exp_le_exp.2 (by nlinarith)
  exact inv_anti₀ (by linarith) (by linarith)

/-- The Lemma P377 (2) bound in the form used here. -/
def n77_m9_PhiProp (C0 x0 : ℝ) : Prop :=
  ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x0 → |arg x| ≤ n77_m9_deg 150 →
    ∀ δ : ℝ, 0 < δ → |arg x / 2 - δ| ≤ n77_m9_deg 84 → |arg x / 2 + δ| ≤ n77_m9_deg 83 →
      ∀ r : ℝ, ‖n77_m9_PhiS x δ r‖ ≤ C0 * Real.exp ((cexp (-((arg x - π / 2 : ℝ) : ℂ) * I) *
        n77_m9_Gs x δ r).re / ‖n62_s_t x‖)

lemma n77_m9_PhiProp_ex : ∃ C0 x0 : ℝ, 0 < C0 ∧ 0 < x0 ∧ n77_m9_PhiProp C0 x0 := by
  have hpi := Real.pi_pos
  have a := n77_m9_deg_pos (show (0 : ℤ) < 84 by norm_num) (by norm_num)
  have b := n77_m9_deg_pos (show (0 : ℤ) < 83 by norm_num) (by norm_num)
  have c : 0 < n77_m9_deg 150 := by unfold n77_m9_deg; positivity
  have d : n77_m9_deg 150 < π := by
    have := n77_m9_deg_lt (show (150 : ℤ) < 180 by norm_num); rwa [n77_m9_deg_180] at this
  exact n77_m9_lemP377_two a.1 a.2 b.1 b.2 c d

/-- The contour data of a good block. -/
lemma n77_m9_blk_geom {g lo hi : ℤ} (hb : n77_m9_blkOK (g, lo, hi)) {x : ℂ}
    (h1 : n77_m9_deg lo ≤ arg x - n77_m9_deg g) (h2 : arg x - n77_m9_deg g ≤ n77_m9_deg hi) :
    n49_adm (arg x / 2) (n77_m9_deg g - arg x / 2) ∧ |arg x| ≤ n77_m9_deg 150 ∧
      |arg x / 2 - (n77_m9_deg g - arg x / 2)| ≤ n77_m9_deg 84 ∧
      |arg x / 2 + (n77_m9_deg g - arg x / 2)| ≤ n77_m9_deg 83 ∧
      0 < Real.cos (arg x / 2 + (n77_m9_deg g - arg x / 2)) := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hb
  simp only at b1 b2 b3 b4 b5 b6 b7
  have hpi := Real.pi_pos
  have l1 := n77_m9_deg_le b1; have l3 := n77_m9_deg_lt b3; have l4 := n77_m9_deg_le b4
  have l5 := n77_m9_deg_le b5; have l6 := n77_m9_deg_le b6; have l7 := n77_m9_deg_le b7
  have l2 := n77_m9_deg_le (show hi ≤ 84 by omega)
  rw [n77_m9_deg_neg] at l1 l5 l6
  rw [n77_m9_deg_add] at l6 l7
  have h84 := n77_m9_deg84
  have h83 : n77_m9_deg 83 < n77_m9_deg 84 := n77_m9_deg_lt (by norm_num)
  have e1 : arg x / 2 - (n77_m9_deg g - arg x / 2) = arg x - n77_m9_deg g := by ring
  have e2 : arg x / 2 + (n77_m9_deg g - arg x / 2) = n77_m9_deg g := by ring
  rw [e1, e2]
  refine ⟨⟨by linarith, ?_⟩, abs_le.2 ⟨by linarith, by linarith⟩,
    abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩⟩
  rcases abs_cases (arg x / 2) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

/-- **The integrand bound on a good block** from the descent inequalities. -/
theorem n77_m9_patch_bound {C0 x0 : ℝ} (hC0 : 0 < C0) (hΦ : n77_m9_PhiProp C0 x0)
    {g lo hi : ℤ} (hb : n77_m9_blkOK (g, lo, hi)) {a κ : ℝ}
    (hL : ∀ β δ : ℝ, n49_adm β δ → β + δ = n77_m9_deg g → n77_m9_deg lo ≤ β - δ →
      β - δ ≤ n77_m9_deg hi → ∀ ρ : ℝ, 0 ≤ ρ → n77_m9_EL β δ ρ a ≤ -(κ * ρ))
    (hR : ∀ β δ : ℝ, n49_adm β δ → β + δ = n77_m9_deg g → n77_m9_deg lo ≤ β - δ →
      β - δ ≤ n77_m9_deg hi → ∀ ρ : ℝ, 0 ≤ ρ → n77_m9_ER β δ ρ (1 - a) ≤ -(κ * ρ))
    {x : ℂ} (hx0 : x ≠ 0) (hxs : ‖x‖ ≤ x0) (h1 : n77_m9_deg lo ≤ arg x - n77_m9_deg g)
    (h2 : arg x - n77_m9_deg g ≤ n77_m9_deg hi) (r : ℝ) :
    ‖n77_m9_H x a ((r : ℂ) * n62_s_eg x (n77_m9_deg g - arg x / 2))‖ ≤
      C0 * n77_m9_cK (n77_m9_deg 83) * Real.exp (-(κ * |r|)) := by
  obtain ⟨hadm, hε, hα, hγ, hcos⟩ := n77_m9_blk_geom hb h1 h2
  set δ := n77_m9_deg g - arg x / 2 with hδ
  have e2 : arg x / 2 + δ = n77_m9_deg g := by rw [hδ]; ring
  have e1 : arg x / 2 - δ = arg x - n77_m9_deg g := by rw [hδ]; ring
  have hPhi : ∀ r : ℝ, ‖n77_m9_PhiS x δ r‖ ≤
      C0 * Real.exp ((n77_m9_Gs x δ r / n62_s_t x).re) := fun r ↦ by
    have := hΦ x hx0 hxs hε δ hadm.1 hα hγ r
    rw [n62_s_re_div_t hx0, show 2 * (arg x / 2) = arg x by ring]
    rwa [n62_s_norm_t] at this
  have hb' := n77_m9_H_of_desc hx0 hcos hC0.le hPhi
    (fun ρ hρ ↦ hL _ _ hadm e2 (by rw [e1]; exact h1) (by rw [e1]; exact h2) ρ hρ)
    (fun ρ hρ ↦ hR _ _ hadm e2 (by rw [e1]; exact h1) (by rw [e1]; exact h2) ρ hρ) r
  refine hb'.trans ?_
  have hK : n77_m9_cK (arg x / 2 + δ) ≤ n77_m9_cK (n77_m9_deg 83) := by
    have h83 := n77_m9_deg_pos (show (0 : ℤ) < 83 by norm_num) (by norm_num)
    refine n77_m9_cK_le (Real.cos_pos_of_mem_Ioo ⟨by linarith, h83.2⟩) ?_
    rw [← Real.cos_abs (arg x / 2 + δ)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hγ
  gcongr

end MockTheta.N77
