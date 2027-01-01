module

public import MockTheta.N77S15M
public import MockTheta.N77S12Ctr
public import MockTheta.N77S11B
public import MockTheta.N77S11C
public import QSeries.Analytic.PrincipalSqrt
import Mathlib.Tactic

/-!
# v281 Theorem 319 (1) for `M_c` on `20° ≤ arg x ≤ ε_max`, uniformly in `|c| ≤ C₀ log(1/|t|)`

Notation of `MockTheta.N77S15M` and `MockTheta.N77S12Ctr` (`e₄ = e^{iπ/4}`, `w₊ = 2πi/3`).

* `n77_s15_taylor`: the Taylor expansion of `V` at `w₀` along every unit direction `d` with
  the cubic coefficient `a₃d³` (`a₃` independent of `d`; from the proof of `n74_f_taylor`);
* `n77_s15_sqrt_rot`: `e₄·(π/b₊)^{1/2} = (π/b₋)^{1/2}` for `b₋ = −A₂/(2t)`, `b₊ = e₄²b₋`;
* `n77_s15_M_large`: for `20° ≤ arg x ≤ ε_max < 90°`, `|c| ≤ C₀ log(1/|t|)`:
  `M_c = κe^{−iπc/3}exp(i·Cl₂/t)(1 + O((1 + c²)|t|))`.

Proof: `n77_s12_M_rep` writes `e^{A}M_c` as `(2πb)⁻¹e^{cw₊}(e₄S₊ + S₋)` with half-line integrals
along `Γ₊` (direction `e₄`) and `Γ₋` (direction `−1`) from the corner `w₊`; each is
`QSeries.Analytic.laplace_half_unif` (descent: Lemma P389 (1a), `n77_s11_P389_1a`; bounds of `Φ_b`:
Lemma P389 (1b), `n77_s11_P389_1b`, and v279 Lemma P382 (3)(ii) near `w₊` on `Γ₊`). The first and
third half-line moments cancel between the two rays and the Gaussian terms add up to
`(2πt/(−A₂))^{1/2}` — the text's local deformation to the straight segment `w₊ + se^{iε/2}` is
not needed.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C MockTheta.N74 MockTheta.N51

/-- The Taylor expansion of `V` at a critical point `w₀` along every unit direction `d`, with
cubic coefficient `a₃d³`. -/
theorem n77_s15_taylor {w₀ : ℂ} (hw₀ : |w₀.im| < π) (h1 : n74_f_V1 w₀ = 0) :
    ∃ r > 0, ∃ C₄ ≥ 0, ∃ a3 : ℂ, ∀ d : ℂ, ‖d‖ = 1 → ∀ s : ℝ, |s| ≤ r →
      ‖n74_f_V (w₀ + s * d) - n74_f_V w₀ -
        ((-(1 / 2) + cexp w₀ / (1 + cexp w₀)) * d ^ 2) / 2 * s ^ 2 - a3 * d ^ 3 * s ^ 3‖ ≤
        C₄ * s ^ 4 := by
  set R : ℝ := (π - |w₀.im|) / 2 with hRdef
  have hR : 0 < R := by simp only [R]; linarith
  set f : ℂ → ℂ := fun z ↦ n74_f_V (w₀ + z) with hf
  have hstrip : ∀ z ∈ closedBall (0 : ℂ) R, |(w₀ + z).im| < π := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    have h1 := abs_im_le_norm z
    rw [add_im]
    calc |w₀.im + z.im| ≤ |w₀.im| + |z.im| := abs_add_le _ _
      _ < π := by linarith
  have hfd : ∀ z ∈ closedBall (0 : ℂ) R, HasDerivAt f (n74_f_V1 (w₀ + z)) z := fun z hz ↦ by
    have := (n74_f_hasDerivAt_V (hstrip z hz)).comp z ((hasDerivAt_id z).const_add _)
    rw [mul_one] at this; exact this
  have hdiff : DifferentiableOn ℂ f (closedBall 0 R) := fun z hz ↦
    (hfd z hz).differentiableAt.differentiableWithinAt
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    hdiff.continuousOn
  have hball : ball (0 : ℂ) R ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 hR
  have hd1 : deriv f =ᶠ[𝓝 0] fun z ↦ n74_f_V1 (w₀ + z) := by
    filter_upwards [hball] with z hz
    exact (hfd z (ball_subset_closedBall hz)).deriv
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) R := mem_closedBall_self hR.le
  have hD1 : iteratedDeriv 1 f 0 = 0 := by
    rw [iteratedDeriv_one, (hfd 0 h0).deriv, add_zero, h1]
  have hD2 : iteratedDeriv 2 f 0 = -(1 / 2) + cexp w₀ / (1 + cexp w₀) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1.deriv_eq]
    have := (n74_f_hasDerivAt_V1 (hstrip 0 h0)).comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_add
      w₀)
    rw [mul_one] at this
    rw [show (fun z ↦ n74_f_V1 (w₀ + z)) = n74_f_V1 ∘ HAdd.hAdd w₀ from rfl, this.deriv]
    simp
  refine ⟨R / 2, by positivity, 2 * |B| / R ^ 4, by positivity,
    iteratedDeriv 3 f 0 / 6, fun d hd s hs ↦ ?_⟩
  have hz : ‖(s : ℂ) * d‖ ≤ R / 2 := by
    rwa [norm_mul, hd, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hT := norm_sub_taylor_le_of_sphere hR hdiff
    (fun z hz ↦ hB z (sphere_subset_closedBall hz)) 4 hz
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero, hD1, hD2,
    zero_add, Nat.factorial, Nat.cast_one, div_one, pow_zero, mul_one, zero_mul,
    add_zero] at hT
  have e : f (s * d) - (f 0 + (-(1 / 2) + cexp w₀ / (1 + cexp w₀)) /
      ((Nat.succ 1 * 1 : ℕ) : ℂ) * (s * d) ^ 2 + iteratedDeriv 3 f 0 /
      ((Nat.succ 2 * (Nat.succ 1 * 1) : ℕ) : ℂ) * (s * d) ^ 3) =
      n74_f_V (w₀ + s * d) - n74_f_V w₀ -
        ((-(1 / 2) + cexp w₀ / (1 + cexp w₀)) * d ^ 2) / 2 * s ^ 2 -
        iteratedDeriv 3 f 0 / 6 * d ^ 3 * s ^ 3 := by
    simp only [hf, add_zero]
    push_cast
    ring
  rw [e] at hT
  refine hT.trans ?_
  rw [norm_mul, hd, mul_one, Complex.norm_real, Real.norm_eq_abs,
    div_pow, show |s| ^ 4 = s ^ 4 by rw [pow_abs]; exact abs_of_nonneg (by positivity)]
  have : 2 * B ≤ 2 * |B| := by linarith [le_abs_self B]
  have hR4 : 0 < R ^ 4 := by positivity
  rw [mul_div_assoc', div_mul_eq_mul_div]
  gcongr


lemma n77_s15_e4_sq : n77_s12_e4 ^ 2 = I := by
  rw [n77_s12_e4_eq, mul_pow]
  have h : ((√2 / 2 : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    rw [← ofReal_pow, div_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  rw [h]; ring_nf; rw [I_sq]; ring

lemma n77_s15_e4_norm : ‖n77_s12_e4‖ = 1 := by
  rw [n77_s12_e4, Complex.norm_exp]; simp

/-- `π/b₋ = (8π²/√3)·x` for `b₋ = −A₂/(2t)`, `A₂ = i√3/2`, `t = −2πix`. -/
lemma n77_s15_Y_eq {x : ℂ} (hx0 : x ≠ 0) :
    π / (-(I * ((√3 / 2 : ℝ) : ℂ)) / (2 * (-2 * π * I * x))) =
      ((8 * π ^ 2 / √3 : ℝ) : ℂ) * x := by
  have h3 : (√3 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring_nf

/-- **The rotation of the Gaussian term**: `e₄·(π/b₊)^{1/2} = (π/b₋)^{1/2}`, `b₊ = e₄²b₋`. -/
lemma n77_s15_sqrt_rot {x : ℂ} (hxi : 0 < x.im) (hxr : 0 < x.re) :
    n77_s12_e4 * (π / (-(I * ((√3 / 2 : ℝ) : ℂ) * n77_s12_e4 ^ 2) /
      (2 * (-2 * π * I * x)))) ^ (1 / 2 : ℂ) =
    (π / (-(I * ((√3 / 2 : ℝ) : ℂ)) / (2 * (-2 * π * I * x)))) ^ (1 / 2 : ℂ) := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hxi
  have hK : 0 < 8 * π ^ 2 / √3 := by positivity
  set K := 8 * π ^ 2 / √3 with hKdef
  have hY := n77_s15_Y_eq hx0
  have hZ : π / (-(I * ((√3 / 2 : ℝ) : ℂ) * n77_s12_e4 ^ 2) / (2 * (-2 * π * I * x))) =
      -I * ((K : ℂ) * x) := by
    rw [← hY, n77_s15_e4_sq]
    have h3 : (√3 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring_nf
  rw [hZ, hY, one_div]
  set Z : ℂ := -I * ((K : ℂ) * x) with hZdef
  have hZre : 0 < Z.re := by simp [hZdef]; positivity
  have hZim : 0 < (starRingEnd ℂ Z).im := by simp [hZdef]; positivity
  have hslit : Z ∈ slitPlane := Or.inl hZre
  have h1 := re_sqrt_pos hslit
  have h2 : (Complex.sqrt Z).im < 0 := by
    have := im_sqrt_pos hZim
    rw [← conj_sqrt hslit, conj_im] at this
    linarith
  symm
  show Complex.sqrt ((K : ℂ) * x) = n77_s12_e4 * Complex.sqrt Z
  refine sqrt_eq_of_sq_of_re_pos ?_ ?_
  · rw [mul_pow, n77_s15_e4_sq, sqrt_sq_self, hZdef]; ring_nf; rw [I_sq]; ring
  · have key : (n77_s12_e4 * Complex.sqrt Z).re =
        √2 / 2 * ((Complex.sqrt Z).re - (Complex.sqrt Z).im) := by
      rw [n77_s12_e4_eq]; simp [mul_re]; ring
    rw [key]
    have : 0 < √2 / 2 := by positivity
    have : 0 < (Complex.sqrt Z).re - (Complex.sqrt Z).im := by linarith
    positivity

/-- `Re(Z·|t|/t) = E_ε(Z)`, `ε = arg x`. -/
lemma n77_s15_re_ratio {x : ℂ} (hx0 : x ≠ 0) (Z : ℂ) :
    (Z * (((‖-2 * π * I * x‖ : ℝ) : ℂ) / (-2 * π * I * x))).re = n77_s11_E (arg x) Z := by
  rw [n74_f_t_ratio hx0, n77_s11_E, Complex.sin_arg, Complex.cos_arg hx0]
  simp only [mul_re, add_re, add_im, ofReal_re, ofReal_im, mul_im, I_re, I_im]
  ring

/-- The cancellation of the first and third moments and the rotation of the Gaussian term. -/
lemma n77_s15_J_sum {x : ℂ} (hxi : 0 < x.im) (hxr : 0 < x.re) (c : ℝ) (a3 : ℂ) :
    n77_s12_e4 * ((π / (-(I * ((√3 / 2 : ℝ) : ℂ) * n77_s12_e4 ^ 2) / (2 * (-2 * π * I * x)))) ^
        (1 / 2 : ℂ) / 2 + c * n77_s12_e4 * (2 * (-(I * ((√3 / 2 : ℝ) : ℂ) * n77_s12_e4 ^ 2) /
        (2 * (-2 * π * I * x))))⁻¹ + a3 * n77_s12_e4 ^ 3 / (-2 * π * I * x) *
        (2 * (-(I * ((√3 / 2 : ℝ) : ℂ) * n77_s12_e4 ^ 2) / (2 * (-2 * π * I * x))) ^ 2)⁻¹) +
      ((π / (-(I * ((√3 / 2 : ℝ) : ℂ)) / (2 * (-2 * π * I * x)))) ^ (1 / 2 : ℂ) / 2 +
        -(c : ℂ) * (2 * (-(I * ((√3 / 2 : ℝ) : ℂ)) / (2 * (-2 * π * I * x))))⁻¹ +
        -a3 / (-2 * π * I * x) * (2 * (-(I * ((√3 / 2 : ℝ) : ℂ)) /
          (2 * (-2 * π * I * x))) ^ 2)⁻¹) =
    ((2 * π * n74_d_κ : ℝ) : ℂ) * z9_b x := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hxi
  have hrot := n77_s15_sqrt_rot hxi hxr
  have hroot := n74_f_root hxi
  have e1 : π / (-(I * ((√3 / 2 : ℝ) : ℂ)) / (2 * (-2 * π * I * x))) =
      2 * π * (-2 * π * I * x) / -(I * ((√3 / 2 : ℝ) : ℂ)) := by
    have h3 : (√3 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast; field_simp
  have he4 : n77_s12_e4 ≠ 0 := by rw [n77_s12_e4]; exact exp_ne_zero _
  have hA : I * ((√3 / 2 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < √3 / 2 := by positivity
    simp [this.ne']
  have ht : (-2 * π * I * x) ≠ 0 := by simp [hx0, Real.pi_ne_zero]
  set A := I * ((√3 / 2 : ℝ) : ℂ)
  set t := -2 * π * I * x
  set e := n77_s12_e4
  set R := (π / (-A / (2 * t))) ^ (1 / 2 : ℂ)
  have hc : e * (c * e * (2 * (-(A * e ^ 2) / (2 * t)))⁻¹) +
      -(c : ℂ) * (2 * (-A / (2 * t)))⁻¹ = 0 := by
    field_simp; ring
  have ha : e * (a3 * e ^ 3 / t * (2 * (-(A * e ^ 2) / (2 * t)) ^ 2)⁻¹) +
      -a3 / t * (2 * (-A / (2 * t)) ^ 2)⁻¹ = 0 := by
    field_simp; ring
  have hR : R = ((2 * π * n74_d_κ : ℝ) : ℂ) * z9_b x := by
    simp only [R]; rw [e1]; exact hroot
  rw [← hR]
  have : e * ((π / (-(A * e ^ 2) / (2 * t))) ^ (1 / 2 : ℂ) / 2) = R / 2 := by
    rw [mul_div_assoc', hrot]
  linear_combination this + hc + ha

lemma n77_s15_E_sub (ε : ℝ) (Z W : ℂ) : n77_s11_E ε (Z - W) = n77_s11_E ε Z - n77_s11_E ε W := by
  simp only [n77_s11_E, sub_re, sub_im]; ring

lemma n77_s15_P_meas {x : ℂ} (hxi : 0 < x.im) {g : ℝ → ℂ} (hg : Continuous g) :
    Measurable fun s ↦ n74_f_P x (g s) := by
  unfold n74_f_P z9_Phi
  have h1 : Continuous fun s ↦ g s / (2 * π * z9_b x) := hg.div_const _
  exact ((z9_differentiable_N hxi).continuous.comp h1).measurable.div
    ((z9_differentiable_D hxi).continuous.comp h1).measurable

lemma n77_s15_norm_cexp_le (z : ℂ) {Λ s : ℝ} (h : ‖z‖ ≤ Λ * s) : ‖cexp z‖ ≤ Real.exp (Λ * s) :=
  (Complex.norm_exp_le_exp_norm z).trans (Real.exp_le_exp.2 h)

set_option maxHeartbeats 6000000 in
-- two applications of the half-line Laplace lemma and the assembly
/-- **Theorem 319 (1) for `M_c` on `20° ≤ arg x ≤ ε_max`**: for `0 < ε_max < 90°` and `C₀ ≥ 0`
there are `K, r₀` with `‖M_c − κe^{−iπc/3}exp(i·Cl₂/t)‖ ≤ K(1 + c²)|t|·|exp(i·Cl₂/t)|` for
`π/9 ≤ arg x ≤ ε_max`, `|x| ≤ r₀`, `|c| ≤ C₀ log(1/|t|)`. -/
theorem n77_s15_M_large {εm : ℝ} (hεm0 : 0 < εm) (hεm : εm < π / 2) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ K r₀ : ℝ, 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → π / 9 ≤ arg x → arg x ≤ εm →
      ‖x‖ ≤ r₀ → ∀ c : ℝ, |c| ≤ C₀ * Real.log (1 / ‖n74_d_t x‖) →
        ‖cM x c - n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x‖ ≤
          K * (1 + c ^ 2) * ‖n74_d_t x‖ * ‖n74_d_eC x‖ := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hκ := n74_d_κ_pos
  have hcos : 0 < Real.cos εm := Real.cos_pos_of_mem_Ioo ⟨by linarith, hεm⟩
  obtain ⟨r₁, hr₁, C₄, hC₄, a3, hTay⟩ := n77_s15_taylor (w₀ := n74_f_ws)
    (by rw [n74_f_ws_im, abs_of_pos (by positivity)]; linarith) n74_f_V1_ws
  obtain ⟨CP, r₂, hr₂, hP⟩ := n77_s11_P389_1b hεm0 hεm
  obtain ⟨C₁, hC₁, hS⟩ := n77_p9_lemmaP382_3ii hεm (ε := π / 6) (by positivity)
  obtain ⟨hP1a, hP1a'⟩ := n77_s11_P389_1a
  set cd := min 0.02 (0.3374 * Real.cos εm) with hcd
  have hcd0 : 0 < cd := lt_min (by norm_num) (by positivity)
  set r := min r₁ (1 / 5) with hr
  have hr0 : 0 < r := lt_min hr₁ (by norm_num)
  set C : ℝ := |CP| + 2 * C₁ + 2 with hC
  have hC0 : 0 ≤ C := by positivity
  obtain ⟨T₀, hT₀, K, hK⟩ := laplace_half_unif hcd0 hr0 hC₄ (norm_nonneg a3) hC0
  obtain ⟨T₁, hT₁, hlog⟩ := lhu_log_cube hC₀
  set ρ : ℝ := min (min T₀ T₁) (min 1 (1 / (2 * C₁))) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min hT₀ hT₁) (lt_min one_pos (by positivity))
  set Kc : ℝ := 6 * |K| * √(√3 / (4 * π)) * n74_d_κ + 2 * n74_d_κ with hKc
  refine ⟨Kc, min (min (ρ / (2 * π)) r₂) (min (1 / 4) (Real.cos εm / 2)),
    lt_min (lt_min (by positivity) hr₂) (lt_min (by norm_num) (by positivity)),
    fun x hx0 h0 h1 hxr c hc ↦ ?_⟩
  have hxsec : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2) := hxr.trans (min_le_right _ _)
  have hxr₂ : ‖x‖ ≤ r₂ := hxr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have harg0 : 0 < arg x := lt_of_lt_of_le (by positivity) h0
  obtain ⟨hxi, hxre, hx2, harg⟩ := n77_s11_sec hεm hx0 harg0 h1 hxsec
  have hcx := n77_s11_half_lt_inv_re hx0 hx2
  set t : ℂ := -2 * π * I * x with ht_def
  have htn : ‖t‖ = 2 * π * ‖x‖ := n74_d_t_norm x
  set T := ‖t‖ with hT
  have htρ : T ≤ ρ := by
    have := hxr.trans ((min_le_left _ _).trans (min_le_left _ _))
    rw [htn]; rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have htT : T ≤ T₀ := htρ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htT₁ : T ≤ T₁ := htρ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hT1 : T ≤ 1 := htρ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hTC₁ : C₁ * T ≤ 1 / 2 := by
    have h := htρ.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h; linarith
  have ht0 : t ≠ 0 := by simp [ht_def, hx0, Real.pi_ne_zero]
  have hT0 : 0 < T := norm_pos_iff.2 ht0
  have hΛ3 : |c| ^ 3 * T ≤ 1 := by
    calc |c| ^ 3 * T ≤ (C₀ * Real.log (1 / T)) ^ 3 * T := by gcongr; exact hc
      _ ≤ 1 := hlog T hT0 htT₁
  have hcT : |c| * T ≤ 1 := n77_s15_abs_mul_le hT0.le hT1 hΛ3
  -- geometry of `x`
  have hsin : 0.3419 ≤ Real.sin (arg x) := n77_s11_sin_ge h0 (by linarith)
  have hcosx : Real.cos εm ≤ Real.cos (arg x) :=
    Real.cos_le_cos_of_nonneg_of_le_pi harg0.le (by linarith) h1
  have hsinx : Real.sin (arg x) = x.im / ‖x‖ := Complex.sin_arg x
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hre3 : x.re ≤ 3 * x.im := by
    have h1' : x.re ≤ ‖x‖ := (le_abs_self _).trans (abs_re_le_norm x)
    rw [hsinx, le_div_iff₀ hxn] at hsin
    nlinarith
  have h3 : (0 : ℝ) < √3 := by positivity
  have hs3 : 1.7 ≤ √3 := by rw [Real.le_sqrt] <;> norm_num
  have h2a : 1.4142 ≤ √2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h2b : √2 ≤ 1.4143 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  set e := n77_s12_e4 with he
  have hen : ‖e‖ = 1 := n77_s15_e4_norm
  set A : ℂ := I * ((√3 / 2 : ℝ) : ℂ) with hA
  set V0 := n74_f_V n74_f_ws with hV0
  set u : ℂ := ((T : ℝ) : ℂ) / t with hu
  have hwre : ∀ s : ℝ, (n74_f_ws + s * e).re = s * (√2 / 2) := fun s ↦ by
    rw [he, n77_s12_e4_eq]; simp [n74_f_ws_re]
  have hwim : ∀ s : ℝ, (n74_f_ws + s * e).im = 2 * π / 3 + s * (√2 / 2) := fun s ↦ by
    rw [he, n77_s12_e4_eq]; simp [n74_f_ws_im]
  have he' : e = cexp (((π / 4 : ℝ) : ℂ) * I) := rfl
  -- the integrands
  set fp : ℝ → ℂ := fun s ↦ n74_f_P x (n74_f_ws + s * e) *
    cexp (-((n74_f_ws + s * e) ^ 2 / (4 * t))) * cexp (c * e * s) with hfp
  set fm : ℝ → ℂ := fun s ↦ n74_f_P x (n74_f_ws - s) *
    cexp (-((n74_f_ws - s) ^ 2 / (4 * t))) * cexp (-(c : ℂ) * s) with hfm
  set Vp : ℝ → ℂ := fun s ↦ n74_f_Vp (n74_f_ws + s * e) with hVp
  set Vm : ℝ → ℂ := fun s ↦ n74_f_V (n74_f_ws - s) with hVm
  have hexpV : ∀ w : ℂ, cexp (-Li2c (-cexp w) / t) * cexp (-(w ^ 2 / (4 * t))) =
      cexp (n74_f_V w / t) := fun w ↦ by
    rw [← Complex.exp_add, n74_f_V]; congr 1; field_simp; ring
  have hexpVp : ∀ w : ℂ, ‖cexp ((w ^ 2 / 2 + (π : ℂ) ^ 2 / 6 + Li2c (-cexp (-w))) / t)‖ *
      ‖cexp (-(w ^ 2 / (4 * t)))‖ = ‖cexp (n74_f_Vp w / t)‖ := fun w ↦ by
    rw [← norm_mul, ← Complex.exp_add, n74_f_Vp]; congr 2; field_simp; ring
  have hcl : ‖(c : ℂ) * e‖ = |c| := by rw [norm_mul, hen, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  have hcl' : ‖-(c : ℂ)‖ = |c| := by rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
  have hampp : ∀ s : ℝ, 0 < s → ‖cexp (c * e * s)‖ ≤ Real.exp (|c| * s) := fun s hs ↦
    n77_s15_norm_cexp_le _ (by rw [norm_mul, hcl, Complex.norm_real, Real.norm_of_nonneg hs.le])
  have hampm : ∀ s : ℝ, 0 < s → ‖cexp (-(c : ℂ) * s)‖ ≤ Real.exp (|c| * s) := fun s hs ↦
    n77_s15_norm_cexp_le _ (by rw [norm_mul, hcl', Complex.norm_real, Real.norm_of_nonneg hs.le])
  -- the Γ₊ half-line
  have hplus := hK t ht0 htT |c| (c * e) V0 (A * e ^ 2) (a3 * e ^ 3) Vp fp (abs_nonneg c) hΛ3
    hcl.le (by rw [norm_mul, norm_pow, hen, one_pow, mul_one])
    (by
      have hAI : A * I = ((-(√3 / 2) : ℝ) : ℂ) := by
        rw [hA]; push_cast; ring_nf; rw [I_sq]; ring
      rw [n77_s15_re_ratio hx0, n77_s15_e4_sq, hAI, n77_s11_E, ofReal_re, ofReal_im]
      have key : Real.sin (arg x) * -(√3 / 2) - Real.cos (arg x) * 0 =
          -(√3 * Real.sin (arg x)) / 2 := by ring
      rw [key]
      have := mul_le_mul hs3 hsin (by norm_num) h3.le
      have := min_le_left (0.02 : ℝ) (0.3374 * Real.cos εm)
      linarith)
    (by
      refine Measurable.aestronglyMeasurable ?_
      refine Measurable.mul (Measurable.mul (n77_s15_P_meas hxi (by fun_prop)) ?_) ?_ <;>
        exact (by fun_prop : Continuous _).measurable)
    (fun s hs hsr ↦ by
      have hs1 : |s| ≤ r₁ := by rw [abs_of_pos hs]; exact hsr.trans (min_le_left _ _)
      have h := hTay e hen s hs1
      have him : |(n74_f_ws + s * e).im| < π := by
        rw [hwim, abs_of_pos (by positivity)]
        have : s ≤ 1 / 5 := hsr.trans (min_le_right _ _)
        nlinarith
      rw [n74_f_V2_ws] at h
      simp only [hVp]
      rw [← n74_f_V_eq_Vp him]
      exact h)
    (fun s hs ↦ by
      have h := hP1a (arg x) h0 (by linarith) s hs.le _ rfl
      rw [n77_s15_re_ratio hx0, n77_s15_E_sub]
      have hm : 0 ≤ min (s ^ 2) s := le_min (sq_nonneg s) hs.le
      have h2 := mul_le_mul_of_nonneg_right (min_le_left (0.02 : ℝ) (0.3374 * Real.cos εm)) hm
      rw [← hcd] at h2
      rw [← he'] at h
      simp only [hVp]; linarith)
    (fun s hs ↦ by
      have hb := (hP x hx0 harg0 h1 hxr₂).2 s hs.le _ rfl
      simp only [hfp]
      rw [norm_mul, norm_mul]
      have hE := norm_nonneg (cexp (-((n74_f_ws + s * e) ^ 2 / (4 * t))))
      calc ‖n74_f_P x (n74_f_ws + s * e)‖ * ‖cexp (-((n74_f_ws + s * e) ^ 2 / (4 * t)))‖ *
            ‖cexp (c * e * s)‖
          ≤ CP * Real.exp (CP * s) * ‖cexp (((n74_f_ws + s * e) ^ 2 / 2 + (π : ℂ) ^ 2 / 6 +
              Li2c (-cexp (-(n74_f_ws + s * e)))) / t)‖ *
              ‖cexp (-((n74_f_ws + s * e) ^ 2 / (4 * t)))‖ * Real.exp (|c| * s) := by
            have hnn : 0 ≤ CP * Real.exp (CP * s) * ‖cexp (((n74_f_ws + s * e) ^ 2 / 2 +
                (π : ℂ) ^ 2 / 6 + Li2c (-cexp (-(n74_f_ws + s * e)))) / t)‖ :=
              (norm_nonneg _).trans hb
            exact mul_le_mul (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) (hampp s hs)
              (norm_nonneg _) (mul_nonneg hnn (norm_nonneg _))
        _ = CP * (Real.exp (CP * s) * Real.exp (|c| * s)) * ‖cexp (Vp s / t)‖ := by
            rw [mul_assoc (CP * Real.exp (CP * s)), hexpVp]; ring
        _ ≤ C * Real.exp ((C + |c|) * s) * ‖cexp (Vp s / t)‖ := by
            rw [← Real.exp_add]
            have hCP : CP ≤ C := (le_abs_self CP).trans (by linarith)
            have hCP' : CP * s + |c| * s ≤ (C + |c|) * s := by nlinarith
            have := Real.exp_le_exp.2 hCP'
            have hC1 : 0 ≤ C := hC0
            gcongr)
    (fun s hs hsr ↦ by
      have hs5 : s ≤ 1 / 5 := hsr.trans (min_le_right _ _)
      set w := n74_f_ws + s * e with hw
      have hq : s * (√2 / 2) ≤ 0.15 := by nlinarith
      have hq0 : 0 ≤ s * (√2 / 2) := by positivity
      have hw1 : |w.im| ≤ π - π / 6 := by
        rw [hw, hwim, abs_of_pos (by positivity)]; linarith
      have hD : fadD x w ≠ 0 := n74_f_fadD_ne hxi (by
        rw [hw, hwre, hwim]
        have := mul_le_mul_of_nonneg_left hre3 hq0
        nlinarith [mul_le_mul_of_nonneg_right hq hxi.le])
      have hPe := n77_s11_P_eq_exp hxi hxre hcx (hw1.trans (by linarith)) hD
      have hB := hS x hx0 harg hxsec w hw1
      have hA0 : cexp (Li2c (-cexp w) / t) ≠ 0 := exp_ne_zero _
      have h := n77_s11_inv_sub hA0 hTC₁ (by rw [mul_assoc] at hB; linarith [hB])
      have e1 : (cexp (-fadInt x w (1 / 2)))⁻¹ = n74_f_P x w := by
        rw [hPe, ← Complex.exp_neg, neg_neg]
      have e2 : (cexp (Li2c (-cexp w) / t))⁻¹ = cexp (-Li2c (-cexp w) / t) := by
        rw [← Complex.exp_neg, neg_div]
      rw [e1, e2] at h
      have him : |w.im| < π := by linarith
      have hVw : Vp s = n74_f_V w := by simp only [hVp, hw]; rw [n74_f_V_eq_Vp him]
      rw [hVw, ← hexpV w]
      simp only [hfp, ← hw]
      have e3 : n74_f_P x w * cexp (-(w ^ 2 / (4 * t))) * cexp (c * e * s) -
          cexp (-Li2c (-cexp w) / t) * cexp (-(w ^ 2 / (4 * t))) * cexp (c * e * s) =
          (n74_f_P x w - cexp (-Li2c (-cexp w) / t)) * cexp (-(w ^ 2 / (4 * t))) *
            cexp (c * e * s) := by ring
      rw [e3, norm_mul, norm_mul, norm_mul (cexp (-Li2c (-cexp w) / t))]
      have := hampp s hs
      have hE := norm_nonneg (cexp (-(w ^ 2 / (4 * t))))
      have hE2 := norm_nonneg (cexp (-Li2c (-cexp w) / t))
      calc ‖n74_f_P x w - cexp (-Li2c (-cexp w) / t)‖ * ‖cexp (-(w ^ 2 / (4 * t)))‖ *
            ‖cexp (c * e * s)‖ ≤ 2 * (C₁ * T) * ‖cexp (-Li2c (-cexp w) / t)‖ *
            ‖cexp (-(w ^ 2 / (4 * t)))‖ * Real.exp (|c| * s) := by gcongr
        _ ≤ C * T * Real.exp (|c| * s) * (‖cexp (-Li2c (-cexp w) / t)‖ *
            ‖cexp (-(w ^ 2 / (4 * t)))‖) := by
            have : 2 * C₁ ≤ C := by have := abs_nonneg CP; linarith
            have h0' : 0 ≤ T * ‖cexp (-Li2c (-cexp w) / t)‖ * ‖cexp (-(w ^ 2 / (4 * t)))‖ *
              Real.exp (|c| * s) := by positivity
            nlinarith)
  -- the Γ₋ half-line
  have hminus := hK t ht0 htT |c| (-(c : ℂ)) V0 A (-a3) Vm fm (abs_nonneg c) hΛ3
    hcl'.le (by rw [norm_neg])
    (by
      rw [n77_s15_re_ratio hx0, hA, n77_s11_E]
      simp only [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
      have := min_le_right (0.02 : ℝ) (0.3374 * Real.cos εm)
      nlinarith)
    (by
      refine Measurable.aestronglyMeasurable ?_
      refine Measurable.mul (Measurable.mul (n77_s15_P_meas hxi (by fun_prop)) ?_) ?_ <;>
        exact (by fun_prop : Continuous _).measurable)
    (fun s hs hsr ↦ by
      have hs1 : |s| ≤ r₁ := by rw [abs_of_pos hs]; exact hsr.trans (min_le_left _ _)
      have h := hTay (-1) (by simp) s hs1
      rw [n74_f_V2_ws] at h
      simp only [hVm]
      convert h using 3
      · simp only [hA]; push_cast; ring_nf
      · ring)
    (fun s hs ↦ by
      have h := hP1a' (arg x) harg0.le (by linarith) (-s) (by linarith)
      rw [n77_s15_re_ratio hx0, n77_s15_E_sub]
      have hI2 := n77_s11_I2_nonneg (abs_nonneg (-s))
      have hsin0 : 0 ≤ Real.sin (arg x) := by linarith
      have hm : min ((-s) ^ 2) |-s| = min (s ^ 2) s := by
        rw [neg_sq, abs_neg, abs_of_pos hs]
      rw [hm] at h
      have hm0 : 0 ≤ min (s ^ 2) s := le_min (sq_nonneg s) hs.le
      have e1 : ((-s : ℝ) : ℂ) + n74_f_ws = n74_f_ws - s := by push_cast; ring
      rw [e1] at h
      have h2 : cd * min (s ^ 2) s ≤ 0.3374 * Real.cos (arg x) * min (s ^ 2) s := by
        have := min_le_right (0.02 : ℝ) (0.3374 * Real.cos εm)
        have : cd ≤ 0.3374 * Real.cos (arg x) := by nlinarith
        exact mul_le_mul_of_nonneg_right this hm0
      simp only [hVm]
      nlinarith [mul_nonneg hsin0 hI2])
    (fun s hs ↦ by
      have hb := (hP x hx0 harg0 h1 hxr₂).1 (-s) (by linarith) (n74_f_ws - s)
        (by push_cast; ring)
      have hPn : ‖n74_f_P x (n74_f_ws - s)‖ ≤
          (1 + |CP|) * ‖cexp (-Li2c (-cexp (n74_f_ws - s)) / t)‖ := by
        have := norm_sub_norm_le (n74_f_P x (n74_f_ws - s))
          (cexp (-Li2c (-cexp (n74_f_ws - s)) / t))
        have hCT : CP * T ≤ |CP| := by
          calc CP * T ≤ |CP| * T := by gcongr; exact le_abs_self CP
            _ ≤ |CP| * 1 := by gcongr
            _ = |CP| := mul_one _
        have hE := norm_nonneg (cexp (-Li2c (-cexp (n74_f_ws - s)) / t))
        nlinarith
      simp only [hfm, hVm]
      rw [norm_mul, norm_mul, ← hexpV, norm_mul]
      have hE := norm_nonneg (cexp (-((n74_f_ws - s) ^ 2 / (4 * t))))
      have hE2 := norm_nonneg (cexp (-Li2c (-cexp (n74_f_ws - s)) / t))
      have h1C : 1 + |CP| ≤ C := by linarith
      have hex : Real.exp (|c| * s) ≤ Real.exp ((C + |c|) * s) :=
        Real.exp_le_exp.2 (by nlinarith)
      calc ‖n74_f_P x (n74_f_ws - s)‖ * ‖cexp (-((n74_f_ws - s) ^ 2 / (4 * t)))‖ *
            ‖cexp (-(c : ℂ) * s)‖ ≤ (1 + |CP|) * ‖cexp (-Li2c (-cexp (n74_f_ws - s)) / t)‖ *
            ‖cexp (-((n74_f_ws - s) ^ 2 / (4 * t)))‖ * Real.exp ((C + |c|) * s) := by
            gcongr
            exact (hampm s hs).trans hex
        _ ≤ C * Real.exp ((C + |c|) * s) * (‖cexp (-Li2c (-cexp (n74_f_ws - s)) / t)‖ *
            ‖cexp (-((n74_f_ws - s) ^ 2 / (4 * t)))‖) := by
            have : 0 ≤ ‖cexp (-Li2c (-cexp (n74_f_ws - s)) / t)‖ *
              ‖cexp (-((n74_f_ws - s) ^ 2 / (4 * t)))‖ * Real.exp ((C + |c|) * s) := by positivity
            nlinarith)
    (fun s hs hsr ↦ by
      have hb := (hP x hx0 harg0 h1 hxr₂).1 (-s) (by linarith) (n74_f_ws - s)
        (by push_cast; ring)
      simp only [hfm, hVm]
      rw [← hexpV]
      have e3 : n74_f_P x (n74_f_ws - s) * cexp (-((n74_f_ws - s) ^ 2 / (4 * t))) *
          cexp (-(c : ℂ) * s) - cexp (-Li2c (-cexp (n74_f_ws - s)) / t) *
          cexp (-((n74_f_ws - s) ^ 2 / (4 * t))) * cexp (-(c : ℂ) * s) =
          (n74_f_P x (n74_f_ws - s) - cexp (-Li2c (-cexp (n74_f_ws - s)) / t)) *
            cexp (-((n74_f_ws - s) ^ 2 / (4 * t))) * cexp (-(c : ℂ) * s) := by ring
      rw [e3, norm_mul, norm_mul, norm_mul (cexp (-Li2c (-cexp (n74_f_ws - s)) / t))]
      have := hampm s hs
      have hE := norm_nonneg (cexp (-((n74_f_ws - s) ^ 2 / (4 * t))))
      have hE2 := norm_nonneg (cexp (-Li2c (-cexp (n74_f_ws - s)) / t))
      have hCP : CP ≤ C := (le_abs_self CP).trans (by linarith)
      calc ‖n74_f_P x (n74_f_ws - s) - cexp (-Li2c (-cexp (n74_f_ws - s)) / t)‖ *
            ‖cexp (-((n74_f_ws - s) ^ 2 / (4 * t)))‖ * ‖cexp (-(c : ℂ) * s)‖
          ≤ CP * T * ‖cexp (-Li2c (-cexp (n74_f_ws - s)) / t)‖ *
            ‖cexp (-((n74_f_ws - s) ^ 2 / (4 * t)))‖ * Real.exp (|c| * s) := by
            have hnn : 0 ≤ CP * T * ‖cexp (-Li2c (-cexp (n74_f_ws - s)) / t)‖ :=
              (norm_nonneg _).trans hb
            exact mul_le_mul (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) (hampm s hs)
              (norm_nonneg _) (mul_nonneg hnn (norm_nonneg _))
        _ ≤ C * T * Real.exp (|c| * s) * (‖cexp (-Li2c (-cexp (n74_f_ws - s)) / t)‖ *
            ‖cexp (-((n74_f_ws - s) ^ 2 / (4 * t)))‖) := by
            have h0' : 0 ≤ T * ‖cexp (-Li2c (-cexp (n74_f_ws - s)) / t)‖ *
              ‖cexp (-((n74_f_ws - s) ^ 2 / (4 * t)))‖ * Real.exp (|c| * s) := by positivity
            nlinarith)
  obtain ⟨hip, hbp⟩ := hplus
  obtain ⟨him, hbm⟩ := hminus
  -- assembly
  set Sp := ∫ s in Ioi (0 : ℝ), fp s with hSp
  set Sm := ∫ s in Ioi (0 : ℝ), fm s with hSm
  have hrep := n77_s12_M_rep hxi hxre c
  have hGp : (fun ρ : ℝ ↦ n74_f_P x (n74_f_ws + ρ * n77_s12_e4) *
      cexp (-((n74_f_ws + ρ * n77_s12_e4) ^ 2 / (4 * (-2 * π * I * x)))) *
      cexp (c * (n74_f_ws + ρ * n77_s12_e4))) = fun ρ ↦ cexp (c * n74_f_ws) * fp ρ := by
    funext ρ
    simp only [hfp, ht_def, he]
    rw [show (c : ℂ) * (n74_f_ws + ρ * n77_s12_e4) = c * n74_f_ws + c * n77_s12_e4 * ρ by ring,
      Complex.exp_add]
    ring
  have hGm : (fun ρ : ℝ ↦ n74_f_P x (n74_f_ws - ρ) *
      cexp (-((n74_f_ws - ρ) ^ 2 / (4 * (-2 * π * I * x)))) *
      cexp (c * (n74_f_ws - ρ))) = fun ρ ↦ cexp (c * n74_f_ws) * fm ρ := by
    funext ρ
    simp only [hfm, ht_def]
    rw [show (c : ℂ) * (n74_f_ws - ρ) = c * n74_f_ws + -(c : ℂ) * ρ by ring, Complex.exp_add]
    ring
  rw [hGp, hGm, integral_const_mul, integral_const_mul] at hrep
  set Aexp := π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2) with hAexp
  set Q := cexp (-Aexp) * (2 * π * z9_b x)⁻¹ * cexp (c * n74_f_ws) with hQ
  have hcM : cM x c = Q * (e * Sp + Sm) := by
    calc cM x c = cexp (-Aexp) * (cexp Aexp * cM x c) := by
          rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
      _ = Q * (e * Sp + Sm) := by rw [hrep, hQ, he]; ring
  have hmain := n74_f_main_term hxi c
  set Mm := ((2 * π * n74_d_κ : ℝ) : ℂ) * z9_b x * cexp (n74_f_V n74_f_ws / t) with hMm
  set q : ℂ := 1 / 48 + c / 2 with hq
  set E := n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x with hEdef
  have hQMm : Q * Mm = E * cexp (t * q) := by
    rw [hQ, hMm, hAexp, hEdef, hq, ht_def]; exact hmain
  have hJ := n77_s15_J_sum hxi hxre c a3
  rw [← he, ← hA, ← ht_def] at hJ
  have hroot : (π / (-A / (2 * t))) ^ (1 / 2 : ℂ) = ((2 * π * n74_d_κ : ℝ) : ℂ) * z9_b x := by
    have e1 : π / (-A / (2 * t)) = 2 * π * (-2 * π * I * x) / -(I * ((√3 / 2 : ℝ) : ℂ)) := by
      have hpi' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      rw [hA, ht_def]; push_cast; field_simp
    rw [e1]; exact n74_f_root hxi
  have hdiff : e * Sp + Sm - Mm = e * (Sp - cexp (V0 / t) * ((π / (-(A * e ^ 2) / (2 * t))) ^
      (1 / 2 : ℂ) / 2 + c * e * (2 * (-(A * e ^ 2) / (2 * t)))⁻¹ + a3 * e ^ 3 / t *
      (2 * (-(A * e ^ 2) / (2 * t)) ^ 2)⁻¹)) + (Sm - cexp (V0 / t) * ((π / (-A / (2 * t))) ^
      (1 / 2 : ℂ) / 2 + -(c : ℂ) * (2 * (-A / (2 * t)))⁻¹ + -a3 / t *
      (2 * (-A / (2 * t)) ^ 2)⁻¹)) := by
    have hM' : Mm = cexp (V0 / t) * (((2 * π * n74_d_κ : ℝ) : ℂ) * z9_b x) := by
      rw [hMm, hV0]; ring
    rw [hM', ← hJ]; ring
  have hbd : ‖e * Sp + Sm - Mm‖ ≤ 2 * K * (1 + c ^ 2) * (T * √T) * ‖cexp (V0 / t)‖ := by
    rw [hdiff]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hen, one_mul]
    rw [sq_abs] at hbp hbm
    linarith
  have hsqrt : √T * ‖cexp (V0 / t)‖ = √(√3 / (4 * π)) * ‖Mm‖ := by
    have hn : ‖π / (-A / (2 * t))‖ = 4 * π * T / √3 := by
      rw [hA, norm_div, norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_real,
        Complex.norm_real, norm_I, Complex.norm_two, Real.norm_of_nonneg hpi.le,
        Real.norm_of_nonneg (by positivity)]
      simp only [hT]
      field_simp
      ring
    have hM' : Mm = cexp (V0 / t) * (π / (-A / (2 * t))) ^ (1 / 2 : ℂ) := by
      rw [hroot, hMm, hV0]; ring
    rw [hM', norm_mul, lm_norm_sqrt, hn]
    have : √T = √(√3 / (4 * π)) * √(4 * π * T / √3) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
    rw [this]; ring
  have hbd' : ‖e * Sp + Sm - Mm‖ ≤ 2 * |K| * √(√3 / (4 * π)) * (1 + c ^ 2) * T * ‖Mm‖ := by
    refine hbd.trans ?_
    have hK' : K ≤ |K| := le_abs_self K
    have h0 : 0 ≤ (1 + c ^ 2) * T := by positivity
    calc 2 * K * (1 + c ^ 2) * (T * √T) * ‖cexp (V0 / t)‖
        = 2 * K * ((1 + c ^ 2) * T) * (√T * ‖cexp (V0 / t)‖) := by ring
      _ ≤ 2 * |K| * ((1 + c ^ 2) * T) * (√T * ‖cexp (V0 / t)‖) := by gcongr
      _ = _ := by rw [hsqrt]; ring
  have hqn : ‖t * q‖ ≤ (1 / 48 + |c| / 2) * T := by
    rw [norm_mul, mul_comm]
    gcongr
    refine (norm_add_le _ _).trans ?_
    simp
  have htqn : ‖t * q‖ ≤ 1 := hqn.trans (by nlinarith)
  have hE1 : ‖cexp (t * q)‖ ≤ 3 :=
    (Complex.norm_exp_le_exp_norm _).trans
      ((Real.exp_le_exp.2 htqn).trans Real.exp_one_lt_three.le)
  have hE2 : ‖cexp (t * q) - 1‖ ≤ 2 * ((1 / 48 + |c| / 2) * T) :=
    (Complex.norm_exp_sub_one_le htqn).trans (by linarith)
  have hEn : ‖E‖ = n74_d_κ * ‖n74_d_eC x‖ := by
    have : ‖cexp (-(π * I * c / 3))‖ = 1 := by rw [Complex.norm_exp]; simp
    rw [hEdef, norm_mul, norm_mul, this, Complex.norm_real, Real.norm_of_nonneg hκ.le, mul_one]
  have hsplit : cM x c - E = Q * (e * Sp + Sm - Mm) + E * (cexp (t * q) - 1) := by
    rw [hcM, mul_sub, hQMm]; ring
  have hQM : ‖Q‖ * ‖Mm‖ ≤ 3 * (n74_d_κ * ‖n74_d_eC x‖) := by
    rw [← norm_mul, hQMm, norm_mul, hEn]
    have := mul_le_mul_of_nonneg_left hE1 (mul_nonneg hκ.le (norm_nonneg (n74_d_eC x)))
    linarith
  have heC := norm_nonneg (n74_d_eC x)
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul Q, norm_mul E, hEn]
  have hcq : 2 * ((1 / 48 + |c| / 2) * T) ≤ 2 * (1 + c ^ 2) * T := by
    have := n77_s15_abs_le_sq (c := c)
    nlinarith
  have hA0 : 0 ≤ 2 * |K| * √(√3 / (4 * π)) * (1 + c ^ 2) * T := by positivity
  calc ‖Q‖ * ‖e * Sp + Sm - Mm‖ + n74_d_κ * ‖n74_d_eC x‖ * ‖cexp (t * q) - 1‖
      ≤ ‖Q‖ * (2 * |K| * √(√3 / (4 * π)) * (1 + c ^ 2) * T * ‖Mm‖) +
          n74_d_κ * ‖n74_d_eC x‖ * (2 * (1 + c ^ 2) * T) := by
        gcongr
        exact hE2.trans hcq
    _ = 2 * |K| * √(√3 / (4 * π)) * (1 + c ^ 2) * T * (‖Q‖ * ‖Mm‖) +
          n74_d_κ * ‖n74_d_eC x‖ * (2 * (1 + c ^ 2) * T) := by ring
    _ ≤ 2 * |K| * √(√3 / (4 * π)) * (1 + c ^ 2) * T * (3 * (n74_d_κ * ‖n74_d_eC x‖)) +
          n74_d_κ * ‖n74_d_eC x‖ * (2 * (1 + c ^ 2) * T) := by gcongr
    _ = Kc * (1 + c ^ 2) * ‖n74_d_t x‖ * ‖n74_d_eC x‖ := by
        rw [hKc, n74_d_t]; ring

lemma n77_s15_arctan_ge : π / 9 ≤ Real.arctan (1 / 2) := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  have h0 : 0 ≤ π / 9 := by positivity
  have hs : Real.sin (π / 9) ≤ π / 9 := Real.sin_le h0
  have hc : 1 - (π / 9) ^ 2 / 2 ≤ Real.cos (π / 9) := Real.one_sub_sq_div_two_le_cos
  have hc0 : 0 < Real.cos (π / 9) := by nlinarith
  have ht : Real.tan (π / 9) ≤ 1 / 2 := by
    rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hc0]; nlinarith
  calc π / 9 = Real.arctan (Real.tan (π / 9)) := by
        rw [Real.arctan_tan (by linarith) (by linarith)]
    _ ≤ Real.arctan (1 / 2) := Real.arctan_strictMono.monotone ht

/-- **v281 Theorem 319 (1) for `M_c`**: for `0 < ε_max < 90°` and `C₀ ≥ 0`, uniformly for
`0 < arg x ≤ ε_max` and real `c` with `|c| ≤ C₀ log(1/|t|)`, as `|t| → 0`:
`M_c = κe^{−iπc/3}exp(i·Cl₂/t)(1 + O((1 + c²)|t|))`.

Scope: `t = −2πix`, `M_c = cM x c`, `κ = 2^{1/2}3^{−1/4}`, `Cl₂ = Cl₂(π/3)` as in v118
(`MockTheta.N74DC12`); the error is stated as `‖M_c − main‖ ≤ K(1 + c²)|t|·|exp(i·Cl₂/t)|` for
`0 < |x| ≤ r₀`; on `20° ≤ arg x` the corner contour `Γ₋ ∪ Γ₊` is used directly (two half-line
Laplace integrals whose odd moments cancel) instead of the text's local straight segment.
[formalises: v281 Theorem 319 (1 for M_c)] -/
theorem n77_s15_T319_M {εm : ℝ} (hεm0 : 0 < εm) (hεm : εm < π / 2) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ K r₀ : ℝ, 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → 0 < arg x → arg x ≤ εm →
      ‖x‖ ≤ r₀ → ∀ c : ℝ, |c| ≤ C₀ * Real.log (1 / ‖n74_d_t x‖) →
        ‖cM x c - n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x‖ ≤
          K * (1 + c ^ 2) * ‖n74_d_t x‖ * ‖n74_d_eC x‖ := by
  obtain ⟨K₁, r₁, hr₁, h₁⟩ := n77_s15_M_small hC₀
  obtain ⟨K₂, r₂, hr₂, h₂⟩ := n77_s15_M_large hεm0 hεm hC₀
  refine ⟨max K₁ K₂, min r₁ r₂, lt_min hr₁ hr₂, fun x hx0 h0 h1 hxr c hc ↦ ?_⟩
  have hN : 0 ≤ (1 + c ^ 2) * ‖n74_d_t x‖ * ‖n74_d_eC x‖ := by positivity
  rcases le_or_gt (arg x) (Real.arctan (1 / 2)) with h | h
  · refine (h₁ x hx0 h0 h (hxr.trans (min_le_left _ _)) c hc).trans ?_
    have := mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) hN
    linarith [show K₁ * (1 + c ^ 2) * ‖n74_d_t x‖ * ‖n74_d_eC x‖ =
      K₁ * ((1 + c ^ 2) * ‖n74_d_t x‖ * ‖n74_d_eC x‖) by ring,
      show max K₁ K₂ * (1 + c ^ 2) * ‖n74_d_t x‖ * ‖n74_d_eC x‖ =
      max K₁ K₂ * ((1 + c ^ 2) * ‖n74_d_t x‖ * ‖n74_d_eC x‖) by ring]
  · have h9 : π / 9 ≤ arg x := n77_s15_arctan_ge.trans h.le
    refine (h₂ x hx0 h9 h1 (hxr.trans (min_le_right _ _)) c hc).trans ?_
    have := mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) hN
    linarith [show K₂ * (1 + c ^ 2) * ‖n74_d_t x‖ * ‖n74_d_eC x‖ =
      K₂ * ((1 + c ^ 2) * ‖n74_d_t x‖ * ‖n74_d_eC x‖) by ring,
      show max K₁ K₂ * (1 + c ^ 2) * ‖n74_d_t x‖ * ‖n74_d_eC x‖ =
      max K₁ K₂ * ((1 + c ^ 2) * ‖n74_d_t x‖ * ‖n74_d_eC x‖) by ring]

end MockTheta.N77
