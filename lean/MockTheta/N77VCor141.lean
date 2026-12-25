module

public import MockTheta.N77VLower
public import MockTheta.N77PV274R
public import MockTheta.N77VZwegers
import Mathlib.Tactic

/-!
# v274 Corollary 141 with the clause "in particular" (indefinite theta series)

`N77PV274R.n77_pp_corollary141W` proves v274 Corollary 141 for the classes of Theorem 305 without
the clause "in particular, none of these functions is an indefinite theta series of arbitrary
signature `(n − d, d)` with rational data divided by a modular form". That clause is added here.
Indefinite theta series are taken in the form `n77_vv_coneThetaK n` (`N77VCone`): sums over
`ℤⁿ` with bounded coefficients (sign kernels `∏ᵢ (sgn B(cᵢ, ν) − sgn B(cᵢ′, ν))/2`, characters,
shifts of the lattice) supported where the exponent is `≥ ε|ν|² − K`; the signature plays no
role, and Zwegers' series of signature `(n − 1, 1)` are of this kind (`N77VZwegers`). Finite
sums of such quotients are excluded too. The proof uses modular growth (`N77VLower`), not the
completions of Alexandrov–Banerjee–Manschot–Pioline or Nazaroglu.

At the cusp `0` the non-growth statements of v28 Theorem 19 (c) are needed in the form
`¬ n74_d_modGrowth` (bounds only near the cusp, because `1/f` may have poles away from it):
`n77_vv_key74` is `N67.n67_c_key` for that notion. The proof is the same.
-/

@[expose] public section

open Complex Filter Topology Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N21 MockTheta.N67 MockTheta.N74 MockTheta.V118C MockTheta.V189
open QSeries.Modular MockTheta.N58 MockTheta.N6 MockTheta.N47 MockTheta.N62

/-! ### Non-growth at `0` in the sense of `n74_d_modGrowth` -/

/-- `N67.n67_c_key` for `n74_d_modGrowth`: a function with
`|g(r·e^{iε})| ~ A·(2πr)^{−1/2}·e^{λ(ε)/(2πr)}`, `λ(ε) = Cl₂(π/3)·cos ε − κ·sin ε`,
`κ ≤ 7π²/3`, on all rays `0 < ε ≤ 2.5°` has no modular growth at `0`. -/
theorem n77_vv_key74 (g : ℂ → ℂ) (κ : ℝ) (hκ : κ ≤ 7 * π ^ 2 / 3)
    (hT : ∀ ε : ℝ, 0 < ε → ε ≤ π / 72 → ∃ A' : ℝ, 0 < A' ∧
      Tendsto (fun r : ℝ ↦ ‖g (r * cexp (ε * I))‖ / (A' * (2 * π * r) ^ (-(1 / 2) : ℝ) *
        Real.exp ((Cl2 (π / 3) * Real.cos ε - κ * Real.sin ε) / (2 * π * r))))
        (𝓝[>] 0) (𝓝 1)) : ¬ n74_d_modGrowth g := by
  rintro ⟨D, hmg⟩
  have hpi := Real.pi_pos
  obtain ⟨ε, hε, hε1, hgood⟩ := N66.n66_good_ray (2 * |D|) (by positivity : 0 < π / 72)
  obtain ⟨C, B, r₀, hr₀, hb⟩ := hmg ε hε
  obtain ⟨A', hA', hlim⟩ := hT ε hε hε1
  have hs : 0 ≤ Real.sin ε := Real.sin_nonneg_of_nonneg_of_le_pi hε.le (by linarith)
  refine n67_c_not_bound (g := fun r ↦ ‖g (r * cexp (ε * I))‖) hA' hlim
    (c := 2 * |D| * Real.sin ε) (C := max C 0) (B := B) ?_ ?_
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hr₀)] with r hr hr'
    have hr : 0 < r := hr
    have harg : arg (n62_u_x ε r) = ε := n62_u_arg_x hr (by linarith) (by linarith)
    have hnorm : ‖n62_u_x ε r‖ = r := n62_u_norm_x hr
    have him : (n62_u_x ε r).im = r * Real.sin ε := by
      have := Complex.sin_arg (n62_u_x ε r)
      rw [harg, hnorm] at this
      field_simp at this; linarith
    have h := hb (n62_u_x ε r) (n62_u_x_ne hr) harg.ge (by rw [harg]; linarith)
      (by rw [hnorm]; exact hr'.le)
    rw [hnorm, him] at h
    change ‖g (n62_u_x ε r)‖ ≤ _
    refine h.trans ?_
    have e1 : 2 * D * (r * Real.sin ε) / r ^ 2 ≤ 2 * |D| * Real.sin ε / r := by
      rw [show 2 * D * (r * Real.sin ε) / r ^ 2 = 2 * D * Real.sin ε / r by field_simp]
      gcongr
      exact le_abs_self D
    have hp : 0 < r ^ (-B) := Real.rpow_pos_of_pos hr _
    calc C * r ^ (-B) * Real.exp (2 * D * (r * Real.sin ε) / r ^ 2)
        ≤ max C 0 * r ^ (-B) * Real.exp (2 * D * (r * Real.sin ε) / r ^ 2) := by
          gcongr; exact le_max_left _ _
      _ ≤ max C 0 * r ^ (-B) * Real.exp (2 * |D| * Real.sin ε / r) := by
          gcongr

lemma n77_vv_thm19c74 :
    ¬ n74_d_modGrowth (fun x ↦ n21_F (qOf x) (-1)) ∧
    ¬ n74_d_modGrowth (fun x ↦ qOf x * n21_F (qOf x) (-qOf x)) ∧
    ¬ n74_d_modGrowth (fun x ↦ n21_Fc (qOf x) (-1)) ∧
    ¬ n74_d_modGrowth (fun x ↦ n21_Fc (qOf x) (-(qOf x)⁻¹)) := by
  have hpi := Real.pi_pos
  have hA : 0 < n62_A := by unfold n62_A; positivity
  have hT := fun ε (h0 : 0 < ε) ↦ n62_u_thm19 h0
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact n77_vv_key74 _ (π ^ 2 / 3) (by nlinarith) fun ε h0 h1 ↦
      ⟨n62_A, hA, ((hT ε h0).1 (h1.trans (by linarith))).1⟩
  · exact n77_vv_key74 _ (π ^ 2 / 3) (by nlinarith) fun ε h0 h1 ↦
      ⟨n62_A, hA, ((hT ε h0).1 (h1.trans (by linarith))).2⟩
  · exact n77_vv_key74 _ (7 * π ^ 2 / 3) le_rfl fun ε h0 h1 ↦
      ⟨2 * n62_A, by positivity, by simpa [mul_assoc] using ((hT ε h0).2 h1).1⟩
  · exact n77_vv_key74 _ (7 * π ^ 2 / 3) le_rfl fun ε h0 h1 ↦
      ⟨2 * n62_A, by positivity, by simpa [mul_assoc] using ((hT ε h0).2 h1).2⟩

lemma n77_vv_theta4R1_74 :
    ¬ n74_d_modGrowth fun x ↦ 2 * n21_F (qOf x) (-1) + -n21_Fc (qOf x) (-1) := by
  have hpi := Real.pi_pos
  have hA : 0 < n62_A := by unfold n62_A; positivity
  refine n77_vv_key74 _ (π ^ 2 / 3) (by nlinarith) fun ε h0 h1 ↦ ⟨2 * n62_A, by positivity, ?_⟩
  have ha := ((n62_u_thm19 h0).1 (h1.trans (by linarith))).1
  have hb := ((n62_u_thm19 h0).2 h1).1
  have hd := n77_pp_ratio h0 (by linarith)
  have := n77_pp_dom (c := 2) two_ne_zero ha (b := fun r ↦ -n21_Fc (qOf (r * cexp (ε * I))) (-1))
    (by simpa only [norm_neg] using hb) hd (by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      have : 0 < (2 * π * r) ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      constructor <;> positivity)
  refine this.congr fun r ↦ ?_
  simp only [Complex.norm_ofNat]
  ring_nf

lemma n77_vv_theta4R0_74 :
    ¬ n74_d_modGrowth fun x ↦
      -2 * (qOf x * n21_F (qOf x) (-qOf x)) + n21_Fc (qOf x) (-(qOf x)⁻¹) := by
  have hpi := Real.pi_pos
  have hA : 0 < n62_A := by unfold n62_A; positivity
  refine n77_vv_key74 _ (π ^ 2 / 3) (by nlinarith) fun ε h0 h1 ↦ ⟨2 * n62_A, by positivity, ?_⟩
  have ha := ((n62_u_thm19 h0).1 (h1.trans (by linarith))).2
  have hb := ((n62_u_thm19 h0).2 h1).2
  have hd := n77_pp_ratio h0 (by linarith)
  have := n77_pp_dom (c := -2) (by norm_num) ha hb hd (by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      have : 0 < (2 * π * r) ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      constructor <;> positivity)
  refine this.congr fun r ↦ ?_
  simp only [norm_neg, Complex.norm_ofNat]
  ring_nf

/-- `θ₄R₁` and `θ₄R₀` have no modular growth at `0` (`n74_d_modGrowth`). -/
lemma n77_vv_theta4R_74 :
    ¬ n74_d_modGrowth (fun x ↦ n6_c101_theta4 (qOf x) * n58_r_R 1 (qOf x)) ∧
    ¬ n74_d_modGrowth (fun x ↦ n6_c101_theta4 (qOf x) * n58_r_R 0 (qOf x)) := by
  refine ⟨fun h ↦ n77_vv_theta4R1_74 (n77_vv_mg_congr h fun x hx ↦ ?_),
    fun h ↦ n77_vv_theta4R0_74 (n77_vv_mg_congr h fun x hx ↦ ?_)⟩
  · have h := n58_r_identity_II (norm_qOf_lt_one hx)
    rw [n47_psi1s_eq, n77_pp_f1_eq] at h
    linear_combination h
  · have h := n58_r_identity_I (norm_qOf_lt_one hx)
    rw [n47_psi0s_eq, n77_pp_f0_eq (qOf_ne_zero x)] at h
    linear_combination -h

/-- `θ₄` has modular growth at `0`. -/
lemma n77_vv_theta4_mg : n74_d_modGrowth fun x ↦ n6_c101_theta4 (qOf x) := by
  have := n77_pp_theorem305a_decomp.2.2.2.2 _ n77_pp_theta4_classD 0
  exact n77_gg_mg_of_n67 (by simpa [n77_pp_MGat] using this)

/-! ### Quotients of indefinite theta series by modular forms -/

/-- `F` is a finite sum `Σᵢ Θᵢ/fᵢ` on the upper half-plane of theta series over positive cones
`Θᵢ` (`n77_vv_coneThetaK nᵢ`: indefinite theta series of any signature with sign kernels, any
rank `nᵢ`) divided by weakly holomorphic modular forms `fᵢ ≢ 0`. -/
def n77_vv_QuotTheta (F : ℂ → ℂ) : Prop :=
  ∃ (m : ℕ) (n : Fin m → ℕ) (H f : Fin m → ℂ → ℂ), (∀ i, n77_vv_coneThetaK (n i) (H i)) ∧
    (∀ i, n77_nn_WHF (f i)) ∧ (∀ i, ∃ X : ℂ, 0 < X.im ∧ f i X ≠ 0) ∧
    ∀ X : ℂ, 0 < X.im → F X = ∑ i, H i X / f i X

lemma n77_vv_quotTheta_mg {F : ℂ → ℂ} (h : n77_vv_QuotTheta F) : n74_d_modGrowth F := by
  obtain ⟨m, n, H, f, hH, hf, hne, hF⟩ := h
  exact n77_vv_mg_congr (n77_vv_mg_quot_zero (fun i ↦ n77_vv_coneThetaK_poly (hH i)) hf hne) hF

theorem n77_vv_not_quotTheta_half {G : ℂ → ℂ} (h : ¬ n74_d_modGrowth fun x ↦ G (n74_d_p x)) :
    ¬ n77_vv_QuotTheta fun X ↦ G (cexp (2 * π * I * X)) := by
  rintro ⟨m, n, H, f, hH, hf, hne, hG⟩
  exact n77_vv_not_quot_half h (fun i ↦ n77_vv_coneThetaK_poly (hH i)) hf hne hG

/-- The clause "in particular" of v274 Corollary 141 for indefinite theta series. -/
theorem n77_vv_cor141_theta :
    (¬ n77_vv_QuotTheta (fun x ↦ n21_F (qOf x) (-1)) ∧
      ¬ n77_vv_QuotTheta (fun x ↦ qOf x * n21_F (qOf x) (-qOf x)) ∧
      ¬ n77_vv_QuotTheta (fun x ↦ n21_Fc (qOf x) (-1)) ∧
      ¬ n77_vv_QuotTheta (fun x ↦ n21_Fc (qOf x) (-(qOf x)⁻¹)) ∧
      ¬ n77_vv_QuotTheta (fun x ↦ n6_c101_theta4 (qOf x) * n58_r_R 1 (qOf x)) ∧
      ¬ n77_vv_QuotTheta (fun x ↦ n6_c101_theta4 (qOf x) * n58_r_R 0 (qOf x)) ∧
      ¬ n77_vv_QuotTheta (fun x ↦ n58_r_R 0 (qOf x)) ∧
      ¬ n77_vv_QuotTheta (fun x ↦ n58_r_R 1 (qOf x))) ∧
    (¬ n77_vv_QuotTheta (fun X ↦ n74_d_G 1 (cexp (2 * π * I * X))) ∧
      ¬ n77_vv_QuotTheta (fun X ↦ -n74_d_G (-1) (cexp (2 * π * I * X))) ∧
      ¬ n77_vv_QuotTheta (fun X ↦ n74_d_Gp 1 (cexp (2 * π * I * X))) ∧
      ¬ n77_vv_QuotTheta (fun X ↦ n74_d_Gp (-1) (cexp (2 * π * I * X)))) ∧
    (∀ n : ℤ,
      ¬ n77_vv_QuotTheta (fun X ↦ cω (cexp (2 * π * I * X)) (cexp (2 * π * I * X) ^ (n + 1))) ∧
      ¬ n77_vv_QuotTheta
        (fun X ↦ cω (cexp (2 * π * I * X)) (-(cexp (2 * π * I * X) ^ (n + 1))))) := by
  obtain ⟨h1, h2, h3, h4⟩ := n77_vv_thm19c74
  obtain ⟨r1, r0⟩ := n77_vv_theta4R_74
  obtain ⟨⟨g1, -⟩, ⟨g2, -⟩, ⟨g3, -⟩, ⟨g4, -⟩⟩ := n77_tt_cor14
  obtain ⟨-, -, w⟩ := n77_tt_cor13
  refine ⟨⟨fun h ↦ h1 (n77_vv_quotTheta_mg h), fun h ↦ h2 (n77_vv_quotTheta_mg h),
    fun h ↦ h3 (n77_vv_quotTheta_mg h), fun h ↦ h4 (n77_vv_quotTheta_mg h),
    fun h ↦ r1 (n77_vv_quotTheta_mg h), fun h ↦ r0 (n77_vv_quotTheta_mg h),
    fun h ↦ r0 (n77_vv_mg_mul n77_vv_theta4_mg (n77_vv_quotTheta_mg h)),
    fun h ↦ r1 (n77_vv_mg_mul n77_vv_theta4_mg (n77_vv_quotTheta_mg h))⟩,
    ⟨n77_vv_not_quotTheta_half (G := fun p ↦ n74_d_G 1 p) g1,
      n77_vv_not_quotTheta_half (G := fun p ↦ -n74_d_G (-1) p) g2,
      n77_vv_not_quotTheta_half (G := fun p ↦ n74_d_Gp 1 p) g3,
      n77_vv_not_quotTheta_half (G := fun p ↦ n74_d_Gp (-1) p) g4⟩, fun n ↦ ⟨?_, ?_⟩⟩
  · exact n77_vv_not_quotTheta_half (G := fun p ↦ cω p (p ^ (n + 1))) (w n).1.1
  · exact n77_vv_not_quotTheta_half (G := fun p ↦ cω p (-(p ^ (n + 1)))) (w n).2.1

/-- Finite sums of Zwegers' indefinite theta series of signature `(nᵢ − 1, 1)` (`c₁`, `c₂` in the
same component of the negative cone) divided by weakly holomorphic modular forms `≢ 0` are in
`n77_vv_QuotTheta`. -/
theorem n77_vv_zwegers_quot {m : ℕ} (n : Fin m → ℕ) (A : ∀ i, Fin (n i) → Fin (n i) → ℝ)
    (a b c₁ c₂ : ∀ i, Fin (n i) → ℝ) (hA : ∀ i, n77_vv_lorentz (A i))
    (h₁ : ∀ i, n77_vv_Q (A i) (c₁ i) < 0) (h₂ : ∀ i, n77_vv_Q (A i) (c₂ i) < 0)
    (h₁₂ : ∀ i, n77_vv_B (A i) (c₁ i) (c₂ i) < 0) {f : Fin m → ℂ → ℂ}
    (hf : ∀ i, n77_nn_WHF (f i)) (hne : ∀ i, ∃ X : ℂ, 0 < X.im ∧ f i X ≠ 0) :
    n77_vv_QuotTheta fun X ↦ ∑ i, n77_vv_zwegers (A i) (a i) (b i) (c₁ i) (c₂ i) X / f i X :=
  ⟨m, n, fun i ↦ n77_vv_zwegers (A i) (a i) (b i) (c₁ i) (c₂ i), f,
    fun i ↦ n77_vv_zwegers_coneTheta (hA i) (h₁ i) (h₂ i) (h₁₂ i) (a i) (b i), hf, hne,
    fun _ _ ↦ rfl⟩

/-- **v274 Corollary 141**, for the classes of Theorem 305, with the clause "in particular" for
theta series over positive cones. None of (i) `ψ₁*`, `ψ₀*`, `f₁*`, `f₀*`, `θ₄R₁`, `θ₄R₀`, `R₀`,
`R₁` (cusp `0`), (ii) `S₊ = G(1)`, `S₋ = −G(−1)`, `G′(1)`, `G′(−1)` (cusp `½`), (iii)
`ω₀(±p^{n+1})`, `n ∈ ℤ` (cusp `½`) is in the class `n77_pp_ClassDW` of Theorem 305 (weakly
holomorphic and mock modular forms of every finite depth, partial and false theta functions,
sums and products); in particular none is an indefinite theta series divided by a modular form,
nor a finite sum of such.

Scope: the first part is `n77_pp_corollary141W` (see there; the higher-depth mock theta
functions of Males–Mono–Rolen §2.2 are the depth-`d` class of Theorem 305 per the text).
Indefinite theta series are `n77_vv_coneThetaK n` of any rank `n`, so any signature `(n − d, d)`:
bounded coefficients supported where the exponent is `≥ ε|ν|² − K` (cones whose boundary rays
are positive; real data allowed); Zwegers' sign-kernel series of signature `(n − 1, 1)` are
shown to be of this kind (`n77_vv_zwegers_quot`). Not formalised: that the higher-depth
kernels `∏ᵢ (sgn − sgn)` of Alexandrov–Banerjee–Manschot–Pioline (`d ≥ 2`) and cones with null
boundary vectors satisfy the support condition. Modular forms are `n77_nn_WHF`, `≢ 0`.
[formalises: v274 Corollary 141 (for the classes of Theorem 305 and positive-cone theta series)] -/
theorem n77_vv_corollary141 :
    ((¬ n77_pp_ClassDW (fun x ↦ n21_F (qOf x) (-1)) ∧
      ¬ n77_pp_ClassDW (fun x ↦ qOf x * n21_F (qOf x) (-qOf x)) ∧
      ¬ n77_pp_ClassDW (fun x ↦ n21_Fc (qOf x) (-1)) ∧
      ¬ n77_pp_ClassDW (fun x ↦ n21_Fc (qOf x) (-(qOf x)⁻¹)) ∧
      ¬ n77_pp_ClassDW (fun x ↦ n6_c101_theta4 (qOf x) * n58_r_R 1 (qOf x)) ∧
      ¬ n77_pp_ClassDW (fun x ↦ n6_c101_theta4 (qOf x) * n58_r_R 0 (qOf x)) ∧
      ¬ n77_pp_ClassDW (fun x ↦ n58_r_R 0 (qOf x)) ∧
      ¬ n77_pp_ClassDW (fun x ↦ n58_r_R 1 (qOf x))) ∧
    (¬ n77_pp_ClassDW (fun X ↦ n74_d_G 1 (cexp (2 * π * I * X))) ∧
      ¬ n77_pp_ClassDW (fun X ↦ -n74_d_G (-1) (cexp (2 * π * I * X))) ∧
      ¬ n77_pp_ClassDW (fun X ↦ n74_d_Gp 1 (cexp (2 * π * I * X))) ∧
      ¬ n77_pp_ClassDW (fun X ↦ n74_d_Gp (-1) (cexp (2 * π * I * X)))) ∧
    (∀ n : ℤ,
      ¬ n77_pp_ClassDW (fun X ↦ cω (cexp (2 * π * I * X)) (cexp (2 * π * I * X) ^ (n + 1))) ∧
      ¬ n77_pp_ClassDW
        (fun X ↦ cω (cexp (2 * π * I * X)) (-(cexp (2 * π * I * X) ^ (n + 1)))))) ∧
    ((¬ n77_vv_QuotTheta (fun x ↦ n21_F (qOf x) (-1)) ∧
      ¬ n77_vv_QuotTheta (fun x ↦ qOf x * n21_F (qOf x) (-qOf x)) ∧
      ¬ n77_vv_QuotTheta (fun x ↦ n21_Fc (qOf x) (-1)) ∧
      ¬ n77_vv_QuotTheta (fun x ↦ n21_Fc (qOf x) (-(qOf x)⁻¹)) ∧
      ¬ n77_vv_QuotTheta (fun x ↦ n6_c101_theta4 (qOf x) * n58_r_R 1 (qOf x)) ∧
      ¬ n77_vv_QuotTheta (fun x ↦ n6_c101_theta4 (qOf x) * n58_r_R 0 (qOf x)) ∧
      ¬ n77_vv_QuotTheta (fun x ↦ n58_r_R 0 (qOf x)) ∧
      ¬ n77_vv_QuotTheta (fun x ↦ n58_r_R 1 (qOf x))) ∧
    (¬ n77_vv_QuotTheta (fun X ↦ n74_d_G 1 (cexp (2 * π * I * X))) ∧
      ¬ n77_vv_QuotTheta (fun X ↦ -n74_d_G (-1) (cexp (2 * π * I * X))) ∧
      ¬ n77_vv_QuotTheta (fun X ↦ n74_d_Gp 1 (cexp (2 * π * I * X))) ∧
      ¬ n77_vv_QuotTheta (fun X ↦ n74_d_Gp (-1) (cexp (2 * π * I * X)))) ∧
    (∀ n : ℤ,
      ¬ n77_vv_QuotTheta (fun X ↦ cω (cexp (2 * π * I * X)) (cexp (2 * π * I * X) ^ (n + 1))) ∧
      ¬ n77_vv_QuotTheta
        (fun X ↦ cω (cexp (2 * π * I * X)) (-(cexp (2 * π * I * X) ^ (n + 1)))))) :=
  ⟨n77_pp_corollary141W, n77_vv_cor141_theta⟩

end MockTheta.N77

end
