module

public import MockTheta.N77AF5P413b
public import MockTheta.N77AF3C159
import Mathlib.Tactic

/-!
# v290 Theorem 338 (1), given the patch inequalities of Lemma P414

`n77_af5_P414one` (resp. `n77_af5_P414two`) is the inequality part of Lemma P414 (1) (resp. (2)):
`h_{−,θ,φ}(λ) ≥ κmin(λ², |λ|)` (resp. `h_{+,θ,φ}`) on the 14 (resp. 15) patches of Table 1
(resp. Table 2), angles in degrees. The conditions `cos(φ − θ) > 0`, `cos(2θ − φ) > 0` on the
patches are proved here (`n77_af5_row`).

* `n77_af5_T338one`: Theorem 338 (1) given P414 (1): Lemma P413 on the 14 patches, glued along
  the common edges (`n77_af5_glue`, `n77_af5_Gev_unique`), the coefficients identified as
  `conj β_j` on the patch `[−55°, 10°] ∋ −45°` (`n77_af5_coef_m`).
* `n77_af5_GevIp_02`: the same for `I₊` on `[0.2°, 235.5°]` from P414 (2), coefficients `β_j`
  (patch `[35°, 90°] ∋ 45°`).
* `n77_af5_T338`, `n77_af5_C159`, `n77_af5_stokes`: `n77_af3_T338`, `n77_af3_C159`,
  `n77_af3_stokes` with the hypothesis Theorem 338 (1) replaced by P414 (1).
-/

@[expose] public section

open Complex Set Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.N48 MockTheta.N69 MockTheta.N76 MockTheta.V189

/-- Gevrey bounds on two sectors with a common edge glue. -/
lemma n77_af5_glue {a b b' e : ℝ} {F : ℂ → ℂ} {c : ℕ → ℂ} (h : n77_af3_Gev a b F c)
    (h' : n77_af3_Gev b' e F c) (hb : b' ≤ b) : n77_af3_Gev a e F c := by
  obtain ⟨C, A, hC⟩ := h
  obtain ⟨C', A', hC'⟩ := h'
  refine ⟨max |C| |C'|, max |A| |A'|, fun τ hτ h1 h2 h3 J hJ ↦ ?_⟩
  have hk : ∀ C₀ A₀ : ℝ, C₀ * A₀ ^ J * J.factorial * ‖τ‖ ^ J ≤
      max |C| |C'| * max |A| |A'| ^ J * J.factorial * ‖τ‖ ^ J →
      ‖F τ - ∑ j ∈ Finset.range J, c j * τ ^ j‖ ≤ C₀ * A₀ ^ J * J.factorial * ‖τ‖ ^ J →
      ‖F τ - ∑ j ∈ Finset.range J, c j * τ ^ j‖ ≤
        max |C| |C'| * max |A| |A'| ^ J * J.factorial * ‖τ‖ ^ J := fun _ _ h1 h2 ↦ h2.trans h1
  have hmono : ∀ C₀ A₀ : ℝ, |C₀| ≤ max |C| |C'| → |A₀| ≤ max |A| |A'| →
      C₀ * A₀ ^ J * J.factorial * ‖τ‖ ^ J ≤
        max |C| |C'| * max |A| |A'| ^ J * J.factorial * ‖τ‖ ^ J := by
    intro C₀ A₀ hC₀ hA₀
    have h0 : 0 ≤ (J.factorial : ℝ) * ‖τ‖ ^ J := by positivity
    have hm : C₀ * A₀ ^ J ≤ max |C| |C'| * max |A| |A'| ^ J :=
      calc C₀ * A₀ ^ J ≤ |C₀ * A₀ ^ J| := le_abs_self _
        _ = |C₀| * |A₀| ^ J := by rw [abs_mul, abs_pow]
        _ ≤ max |C| |C'| * max |A| |A'| ^ J := by gcongr
    calc C₀ * A₀ ^ J * J.factorial * ‖τ‖ ^ J = C₀ * A₀ ^ J * (J.factorial * ‖τ‖ ^ J) := by ring
      _ ≤ max |C| |C'| * max |A| |A'| ^ J * (J.factorial * ‖τ‖ ^ J) :=
          mul_le_mul_of_nonneg_right hm h0
      _ = _ := by ring
  rcases le_or_gt (n77_af2_phi τ) b with hφ | hφ
  · exact hk C A (hmono C A (le_max_left _ _) (le_max_left _ _)) (hC τ hτ h1 hφ h3 J hJ)
  · exact hk C' A' (hmono C' A' (le_max_right _ _) (le_max_right _ _))
      (hC' τ hτ (hb.trans hφ.le) h2 h3 J hJ)

lemma n77_af5_deg_le {a b : ℝ} (h : a ≤ b) : n77_af3_deg a ≤ n77_af3_deg b := by
  unfold n77_af3_deg
  have := mul_le_mul_of_nonneg_right h Real.pi_pos.le
  linarith

lemma n77_af5_deg_range {d : ℝ} (h0 : -90 < d) (h1 : d < 270) :
    -(π / 2) < n77_af3_deg d ∧ n77_af3_deg d < 3 * π / 2 := by
  unfold n77_af3_deg
  have hpi := Real.pi_pos
  have := mul_lt_mul_of_pos_right h0 hpi
  have := mul_lt_mul_of_pos_right h1 hpi
  constructor <;> linarith

/-- The inequality of Lemma P414 on one patch, angles in degrees. -/
def n77_af5_hrow (h : ℝ → ℝ → ℝ → ℝ) (θd a b κ : ℝ) : Prop :=
  ∀ φ ∈ Icc (n77_af3_deg a) (n77_af3_deg b), ∀ l : ℝ, κ * min (l ^ 2) |l| ≤
    h (n77_af3_deg θd) φ l

/-- A row of Table 1 or 2 is a descent patch. -/
lemma n77_af5_row {h : ℝ → ℝ → ℝ → ℝ} {θd a b κ : ℝ} (hθ0 : 0 < θd) (hθ1 : θd < 180)
    (ha : -90 < a) (hab : a ≤ b) (hb : b < 270) (hκ : 0 < κ) (c1 : θd - 90 < a)
    (c2 : b < θd + 90) (c3 : 2 * θd - 90 < a) (c4 : b < 2 * θd + 90)
    (hh : n77_af5_hrow h θd a b κ) :
    n77_af5_Patch h (n77_af3_deg θd) (n77_af3_deg a) (n77_af3_deg b) κ := by
  have hpi := Real.pi_pos
  have hd : ∀ x y : ℝ, x < y → x * π / 180 < y * π / 180 := fun x y hxy ↦ by
    have := mul_lt_mul_of_pos_right hxy hpi; linarith
  unfold n77_af3_deg
  refine ⟨by positivity, ?_, ?_, ?_, ?_, hκ, fun φ hφ ↦ ⟨?_, ?_⟩, hh⟩
  · have := hd _ _ hθ1; linarith
  · have := hd _ _ ha; linarith
  · have := mul_le_mul_of_nonneg_right hab hpi.le; linarith
  · have := hd _ _ hb; linarith
  · obtain ⟨h1, h2⟩ := hφ
    have := hd _ _ c1; have := hd _ _ c2
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  · obtain ⟨h1, h2⟩ := hφ
    have := hd _ _ c3; have := hd _ _ c4
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

/-- One step of the chain to the right. -/
lemma n77_af5_stepR {F : ℂ → ℂ} {c : ℕ → ℂ} {a b b' e : ℝ}
    (hG : n77_af3_Gev (n77_af3_deg a) (n77_af3_deg b) F c)
    (hP : ∃ γ, n77_af3_Gev (n77_af3_deg b') (n77_af3_deg e) F γ) (h1 : a ≤ b') (h2 : b' ≤ b)
    (h3 : b' ≤ e) (h4 : -90 < b') (h5 : b' < 270) :
    n77_af3_Gev (n77_af3_deg a) (n77_af3_deg e) F c := by
  obtain ⟨γ, hγ⟩ := hP
  obtain ⟨r0, r1⟩ := n77_af5_deg_range h4 h5
  have he := n77_af5_Gev_unique hG hγ ⟨n77_af5_deg_le h1, n77_af5_deg_le h2⟩
    ⟨le_rfl, n77_af5_deg_le h3⟩ r0 r1
  rw [← he] at hγ
  exact n77_af5_glue hG hγ (n77_af5_deg_le h2)

/-- One step of the chain to the left. -/
lemma n77_af5_stepL {F : ℂ → ℂ} {c : ℕ → ℂ} {a' b' a e : ℝ}
    (hP : ∃ γ, n77_af3_Gev (n77_af3_deg a') (n77_af3_deg b') F γ)
    (hG : n77_af3_Gev (n77_af3_deg a) (n77_af3_deg e) F c) (h1 : a' ≤ a) (h2 : a ≤ b')
    (h3 : a ≤ e) (h4 : -90 < a) (h5 : a < 270) :
    n77_af3_Gev (n77_af3_deg a') (n77_af3_deg e) F c := by
  obtain ⟨γ, hγ⟩ := hP
  obtain ⟨r0, r1⟩ := n77_af5_deg_range h4 h5
  have he := n77_af5_Gev_unique hγ hG ⟨n77_af5_deg_le h1, n77_af5_deg_le h2⟩
    ⟨le_rfl, n77_af5_deg_le h3⟩ r0 r1
  rw [he] at hγ
  exact n77_af5_glue hγ hG (n77_af5_deg_le h2)

/-- The inequality part of Lemma P414 (1): `h₋` on the 14 patches of Table 1. -/
def n77_af5_P414one : Prop :=
  n77_af5_hrow n77_af5_hm 0.5 (-88) (-84) 0.01 ∧ n77_af5_hrow n77_af5_hm 1.5 (-84) (-76) 0.02 ∧
  n77_af5_hrow n77_af5_hm 4 (-76) (-55) 0.05 ∧ n77_af5_hrow n77_af5_hm 12 (-55) 10 0.1 ∧
  n77_af5_hrow n77_af5_hm 45 10 100 0.1 ∧ n77_af5_hrow n77_af5_hm 90 100 175 0.1 ∧
  n77_af5_hrow n77_af5_hm 128 175 215 0.1 ∧ n77_af5_hrow n77_af5_hm 145 215 232 0.08 ∧
  n77_af5_hrow n77_af5_hm 157 232 244 0.05 ∧ n77_af5_hrow n77_af5_hm 165 244 253 0.04 ∧
  n77_af5_hrow n77_af5_hm 171 253 260 0.02 ∧ n77_af5_hrow n77_af5_hm 174.5 260 264 0.015 ∧
  n77_af5_hrow n77_af5_hm 176.8 264 266.5 0.01 ∧ n77_af5_hrow n77_af5_hm 178.1 266.5 268 0.005

/-- The inequality part of Lemma P414 (2): `h₊` on the 15 patches of Table 2. -/
def n77_af5_P414two : Prop :=
  n77_af5_hrow n77_af5_hp 0.1 0.2 1 0.0008 ∧ n77_af5_hrow n77_af5_hp 0.5 1 10 0.004 ∧
  n77_af5_hrow n77_af5_hp 3 10 35 0.02 ∧ n77_af5_hrow n77_af5_hp 15 35 90 0.05 ∧
  n77_af5_hrow n77_af5_hp 50 90 130 0.1 ∧ n77_af5_hrow n77_af5_hp 75 130 160 0.1 ∧
  n77_af5_hrow n77_af5_hp 95 160 183 0.1 ∧ n77_af5_hrow n77_af5_hp 110 183 198 0.08 ∧
  n77_af5_hrow n77_af5_hp 121 198 209 0.05 ∧ n77_af5_hrow n77_af5_hp 130 209 218 0.03 ∧
  n77_af5_hrow n77_af5_hp 137 218 225 0.015 ∧ n77_af5_hrow n77_af5_hp 140.5 225 229 0.008 ∧
  n77_af5_hrow n77_af5_hp 143 229 232 0.004 ∧ n77_af5_hrow n77_af5_hp 145 232 234.5 0.002 ∧
  n77_af5_hrow n77_af5_hp 146.2 234.5 235.5 0.0005

lemma n77_af5_m {θd a b κ : ℝ} (hθ0 : 0 < θd) (hθ1 : θd < 180)
    (ha : -90 < a) (hab : a ≤ b) (hb : b < 270) (hκ : 0 < κ) (c1 : θd - 90 < a)
    (c2 : b < θd + 90) (c3 : 2 * θd - 90 < a) (c4 : b < 2 * θd + 90)
    (hh : n77_af5_hrow n77_af5_hm θd a b κ) :
    ∃ γ, n77_af3_Gev (n77_af3_deg a) (n77_af3_deg b) n77_af3_Fm γ :=
  n77_af5_Gev_m (n77_af5_row hθ0 hθ1 ha hab hb hκ c1 c2 c3 c4 hh)

lemma n77_af5_p {θd a b κ : ℝ} (hθ0 : 0 < θd) (hθ1 : θd < 180)
    (ha : -90 < a) (hab : a ≤ b) (hb : b < 270) (hκ : 0 < κ) (c1 : θd - 90 < a)
    (c2 : b < θd + 90) (c3 : 2 * θd - 90 < a) (c4 : b < 2 * θd + 90)
    (hh : n77_af5_hrow n77_af5_hp θd a b κ) :
    ∃ γ, n77_af3_Gev (n77_af3_deg a) (n77_af3_deg b) n77_af3_Fp γ :=
  n77_af5_Gev_p (n77_af5_row hθ0 hθ1 ha hab hb hκ c1 c2 c3 c4 hh)

/-- **Theorem 338 (1)** of v290, given the patch inequalities of Lemma P414 (1): `I₋/((2/√3)^{1/2}
e^{−iV/(2τ)})` satisfies uniform Gevrey-1 bounds with the coefficients `conj β_j` on
`𝒮(−88°, 268°; 1/2)`.

Scope: `I₋ = n77_af2_Im` (Lemma P412 (3); `= K₋` on `Re τ > 0`), the statement is
`n77_af3_T338one`. Hypothesis: `h₋ ≥ κmin(λ², |λ|)` on the 14 patches of Table 1
(`n77_af5_P414one`, the Arb-certified part of Lemma P414 (1)); the conditions `cos(φ − θ) > 0`
of Lemma P414 (1) (and `cos(2θ − φ) > 0`) are proved here. The coefficients are identified on
the patch `[−55°, 10°]` through the direction `−45°` (`n77_af5_P413_two`), not through `±30°`.

[formalises: v290 Theorem 338 (1, given Lemma P414 part 1)] -/
theorem n77_af5_T338one (hP : n77_af5_P414one) : n77_af3_T338one := by
  have hpi := Real.pi_pos
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14⟩ := hP
  obtain ⟨γ, h4⟩ := n77_af5_m (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r4
  have hγ : γ = starRingEnd ℂ ∘ V190.bP := by
    refine n77_af5_coef_m h4 (ψ := -(π / 4)) ⟨?_, ?_⟩ (by linarith) (by linarith)
    · unfold n77_af3_deg; linarith
    · unfold n77_af3_deg; linarith
  rw [hγ] at h4
  have s5 := n77_af5_stepR h4 (n77_af5_m (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r5)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have s6 := n77_af5_stepR s5 (n77_af5_m (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r6)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have s7 := n77_af5_stepR s6 (n77_af5_m (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r7)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have s8 := n77_af5_stepR s7 (n77_af5_m (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r8)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have s9 := n77_af5_stepR s8 (n77_af5_m (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r9)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have s10 := n77_af5_stepR s9 (n77_af5_m (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) r10) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have s11 := n77_af5_stepR s10 (n77_af5_m (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) r11) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have s12 := n77_af5_stepR s11 (n77_af5_m (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) r12) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have s13 := n77_af5_stepR s12 (n77_af5_m (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) r13) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have s14 := n77_af5_stepR s13 (n77_af5_m (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) r14) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have s3 := n77_af5_stepL (n77_af5_m (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r3) s14
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have s2 := n77_af5_stepL (n77_af5_m (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r2) s3
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have s1 := n77_af5_stepL (n77_af5_m (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r1) s2
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  exact s1

/-- Uniform Gevrey-1 bounds for `I₊/((2/√3)^{1/2}e^{iV/(2τ)})` with the coefficients `β_j` on
`𝒮(0.2°, 235.5°; 1/2)`, given the patch inequalities of Lemma P414 (2) (`n77_af5_P414two`);
the coefficients are identified on the patch `[35°, 90°]` through the direction `45°`. This is
the part of the proof of Theorem 339 (1) that does not use the wedge Lemma P414 (3). -/
theorem n77_af5_GevIp_02 (hP : n77_af5_P414two) :
    n77_af3_Gev (n77_af3_deg 0.2) (n77_af3_deg 235.5) n77_af3_Fp V190.bP := by
  have hpi := Real.pi_pos
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩ := hP
  obtain ⟨γ, h4⟩ := n77_af5_p (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r4
  have hγ : γ = V190.bP := by
    refine n77_af5_coef_p h4 (φ := π / 4) ⟨?_, ?_⟩ (by linarith) (by linarith)
    · unfold n77_af3_deg; linarith
    · unfold n77_af3_deg; linarith
  rw [hγ] at h4
  have s5 := n77_af5_stepR h4 (n77_af5_p (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r5)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have s6 := n77_af5_stepR s5 (n77_af5_p (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r6)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have s7 := n77_af5_stepR s6 (n77_af5_p (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r7)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have s8 := n77_af5_stepR s7 (n77_af5_p (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r8)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have s9 := n77_af5_stepR s8 (n77_af5_p (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r9)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have s10 := n77_af5_stepR s9 (n77_af5_p (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) r10) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have s11 := n77_af5_stepR s10 (n77_af5_p (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) r11) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have s12 := n77_af5_stepR s11 (n77_af5_p (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) r12) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have s13 := n77_af5_stepR s12 (n77_af5_p (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) r13) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have s14 := n77_af5_stepR s13 (n77_af5_p (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) r14) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have s15 := n77_af5_stepR s14 (n77_af5_p (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) r15) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have s3 := n77_af5_stepL (n77_af5_p (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r3) s15
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have s2 := n77_af5_stepL (n77_af5_p (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r2) s3
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have s1 := n77_af5_stepL (n77_af5_p (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r1) s2
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  exact s1

/-- **Theorem 338** of v290, given the patch inequalities of Lemma P414 (1): (1) is
`n77_af5_T338one`; (2), (3) are the conclusions of `n77_af3_T338` (Borel summability of `K₋` in the
directions `ψ ∈ (2°, 178°)` and of `J₁` in the directions `ψ ∈ (−178°, −2°)`).

Scope: as in `n77_af5_T338one` and `n77_af3_T338`; the only hypothesis left is
`n77_af5_P414one` (the Arb-certified inequalities of Lemma P414 (1)).

[formalises: v290 Theorem 338 (given Lemma P414 part 1)] -/
theorem n77_af5_T338 (hP : n77_af5_P414one) :
    n77_af3_T338one ∧ type_of% (n77_af3_T338 (n77_af5_T338one hP)) :=
  ⟨n77_af5_T338one hP, n77_af3_T338 (n77_af5_T338one hP)⟩

/-- **Corollary 159** of v290, given the patch inequalities of Lemma P414 (1) and Theorem 339 (2):
`n77_af3_C159` with its hypothesis Theorem 338 (1) discharged by `n77_af5_T338one`.

Scope: as in `n77_af3_C159`; hypotheses `n77_af5_P414one` and Theorem 339 (2)
(`n77_af3_T339two`).

[formalises: v290 Corollary 159 (given Lemma P414 part 1 and Theorem 339 part 2)] -/
theorem n77_af5_C159 (hP : n77_af5_P414one) :
    type_of% (@n77_af3_C159 (n77_af5_T338one hP)) :=
  @n77_af3_C159 (n77_af5_T338one hP)

/-- **The Stokes jump of Theorem 339 (3)** of v290, given the patch inequalities of Lemma P414 (1)
and Theorem 339 (1), (2): `n77_af3_stokes` with its hypothesis Theorem 338 (1) discharged by
`n77_af5_T338one`.

Scope: as in `n77_af3_stokes`; hypotheses `n77_af5_P414one` and the conclusions of Theorem 339
(1), (2) in the two directions.

[formalises: v290 Theorem 339 (3 jump, given Lemma P414 part 1 and Theorem 339 parts 1 and 2)] -/
theorem n77_af5_stokes (hP : n77_af5_P414one) :
    type_of% (@n77_af3_stokes (n77_af5_T338one hP)) :=
  @n77_af3_stokes (n77_af5_T338one hP)

end MockTheta.N77
