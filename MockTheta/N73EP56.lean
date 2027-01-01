module

public import MockTheta.N39Glue
public import MockTheta.N67APsi
public import MockTheta.N28P58
import Mathlib.Tactic

/-!
# v88 Lemma P56: the relation `L_E·j₀ = 1` of the kernel integral on the cut plane

Notation of v88 and `MockTheta.N39Glue`: `x ∈ ℂ ∖ (−∞, 0]`, `b = √x` (`z9_b x`), `κ = c₀ + x/2`,
`E = e^{2πic₀}` (`n73e_E`), `Q = e^{−2πix}` (`n73e_Q`), `z = e^{2πia}`, and

  `L_E·u = u(a) − (z/Q)·u(a + x) − E·(z/Q²)·u(a + 2x)`  (`n73e_LE`).

`j₀(a) = ν_y(a)·J₀(a₁/b; w̃)` (`n73e_j0`), `a₁ = a − c₀`, with `ν_y = n39_nu` and `J₀` the kernel
integral `n39_J` along a line `e^{−iδ}(ih₀ + ℝ)` admissible for the strip `0` (`n34_l_adm`).

The proof is the one of the text: the line `L + ib` is admissible for the strip `1`
(`n73e_adm_one`); between the two lines lies the one kernel pole `s₀`, so `J₀ − J₁ = 2πi·Res`
(Lemma L (iii), (iv) on the cut plane, `n39_J_sub`), and `ν_y·2πi·Res = 1` (`n39_nu_res`). The
shift equation of `Φ_b` (`n73e_shift`; for `Im x ≠ 0` it is `n67_a_Psi_shift`, on the positive
axis it follows by continuity) turns `J₁(v)` into `e^{πix + 2πivb}·[J₀(v + b) + e^{πix}J₀(v + 2b)]`
(`n73e_J_shift`).

* `n73e_P56_j0`: `L_E·j₀ = 1` for every admissible line of the strip `0` and `κ ∉ P`;
* `n73e_adm_of_kh`: for `Im x < 0` and `κ̂ > −½` there is such a line;
* `n73e_lemmaP56`: Lemma P56.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N73

open MockTheta.Z9 MockTheta.N27 MockTheta.N28 MockTheta.N29 MockTheta.N33 MockTheta.N34
  MockTheta.N39 MockTheta.N67 QSeries.Analytic

variable {x c₀ : ℂ} {k : ℤ} {δ h₀ : ℝ}

/-! ### Definitions -/

/-- `w̃ = e^{2πic₀/x}`. -/
def n73e_wt (x c₀ : ℂ) : ℂ := cexp (2 * π * I * c₀ / x)

/-- `Q = e^{−2πix}`. -/
def n73e_Q (x : ℂ) : ℂ := cexp (-(2 * π * I * x))

/-- `E = e^{2πic₀}`. -/
def n73e_E (c₀ : ℂ) : ℂ := cexp (2 * π * I * c₀)

/-- `L_E·u = u(a) − (z/Q)·u(a + x) − E·(z/Q²)·u(a + 2x)`, `z = e^{2πia}` (v88). -/
def n73e_LE (x c₀ : ℂ) (u : ℂ → ℂ) (a : ℂ) : ℂ :=
  u a - cexp (2 * π * I * a) / n73e_Q x * u (a + x) -
    n73e_E c₀ * (cexp (2 * π * I * a) / n73e_Q x ^ 2) * u (a + 2 * x)

/-- `j₀(a) = ν_y(a)·J₀(a₁/b; w̃)` along the line `e^{−iδ}(ih₀ + ℝ)` (v88). -/
def n73e_j0 (x c₀ : ℂ) (δ h₀ : ℝ) (a : ℂ) : ℂ :=
  n39_nu x a c₀ * n39_J δ h₀ x c₀ ((a - c₀) / z9_b x)

/-! ### The shift equation of `Φ_b` on the cut plane -/

lemma n73e_shift_ne (hx : x.im ≠ 0) (hδ : 0 < δ) (hδ' : δ < π / 2 - |arg (z9_b x)|) {p : ℂ}
    (hp : n28_ht δ (-n34_l_cb x) < n28_ht δ p) :
    n34_e_iPhi x (p + I * z9_b x) =
      n34_e_iPhi x p * (1 + cexp (2 * π * z9_b x * p + π * I * x)) := by
  have hs : x ∈ slitPlane := Or.inr hx
  have hH := (n33_m_ht_pos (n33_b_ne hs) hδ hδ').1
  have hg : n29_good x p := n39_good_of_ht hs hδ hδ' hp
  have hg' : n29_good x (p + I * z9_b x) :=
    n39_good_of_ht hs hδ hδ' (by rw [n33_m_ht_add]; linarith)
  have h := n67_a_Psi_shift hx hg' (by rwa [add_sub_cancel_right])
  rw [add_sub_cancel_right] at h
  rw [← h]
  have hb2 := n33_b_sq hs
  have e : n29_w x (p + I * z9_b x) - π * I * x = 2 * π * z9_b x * p + π * I * x := by
    unfold n29_w; linear_combination (2 * π * I) * hb2
  rw [e]

/-- **The shift equation in the direction `ib` on the cut plane**:
`(1/Φ_b)(p + ib) = (1/Φ_b)(p)·(1 + e^{2πbp + πix})` for `p` above the height of `−c_b`. -/
theorem n73e_shift (hx : x ∈ slitPlane) (hδ : 0 < δ) (hδ' : δ < π / 2 - |arg (z9_b x)|)
    {p : ℂ} (hp : n28_ht δ (-n34_l_cb x) < n28_ht δ p) :
    n34_e_iPhi x (p + I * z9_b x) =
      n34_e_iPhi x p * (1 + cexp (2 * π * z9_b x * p + π * I * x)) := by
  by_cases hxi : x.im ≠ 0
  · exact n73e_shift_ne hxi hδ hδ' hp
  push_neg at hxi
  set φ : ℂ → ℂ := fun y ↦ n34_e_iPhi y (p + I * z9_b y) -
      n34_e_iPhi y p * (1 + cexp (2 * π * z9_b y * p + π * I * y)) with hφdef
  have hb : ContinuousAt z9_b x := (n33_differentiableAt_b hx).continuousAt
  have hb0 := n33_b_ne hx
  have hH := (n33_m_ht_pos hb0 hδ hδ').1
  have hg : n29_good x p := n39_good_of_ht hx hδ hδ' hp
  have hg' : n29_good x (p + I * z9_b x) :=
    n39_good_of_ht hx hδ hδ' (by rw [n33_m_ht_add]; linarith)
  have hc1 : ContinuousAt (fun y ↦ n34_e_iPhi y (p + I * z9_b y)) x :=
    (n39_iPhi_diff hx hg').continuousAt.comp (f := fun y ↦ (y, p + I * z9_b y)) (x := x)
      (continuousAt_id.prodMk (continuousAt_const.add (continuousAt_const.mul hb)))
  have hc2 : ContinuousAt (fun y ↦ n34_e_iPhi y p) x :=
    (n39_iPhi_diff hx hg).continuousAt.comp (f := fun y ↦ (y, p)) (x := x)
      (continuousAt_id.prodMk continuousAt_const)
  have hc3 : ContinuousAt (fun y ↦ 1 + cexp (2 * π * z9_b y * p + π * I * y)) x :=
    continuousAt_const.add (Complex.continuous_exp.continuousAt.comp
      (((continuousAt_const.mul hb).mul continuousAt_const).add
        (continuousAt_const.mul continuousAt_id)))
  have hφ : ContinuousAt φ x := hc1.sub (hc2.mul hc3)
  have hbs : z9_b x ∈ slitPlane := Or.inl (n33_b_re_pos hx)
  have harg : ContinuousAt (fun y ↦ π / 2 - |arg (z9_b y)|) x :=
    continuousAt_const.sub ((continuousAt_arg hbs).comp hb).abs
  have hcb : ContinuousAt (fun y ↦ n28_ht δ (-n34_l_cb y)) x := by
    have : ContinuousAt (fun y ↦ -n34_l_cb y) x := by
      unfold n34_l_cb
      exact ((continuousAt_const.mul (hb.add (continuousAt_const.div hb hb0))).div_const 2).neg
    exact (n34_l_ht_cont δ).continuousAt.comp this
  have hev : ∀ᶠ y in 𝓝 x, y ∈ slitPlane ∧ δ < π / 2 - |arg (z9_b y)| ∧
      n28_ht δ (-n34_l_cb y) < n28_ht δ p :=
    (isOpen_slitPlane.eventually_mem hx).and
      ((continuousAt_const.eventually_lt harg hδ').and (hcb.eventually_lt continuousAt_const hp))
  have hlim : Tendsto (fun ε : ℝ ↦ x + ε * I) (𝓝[>] 0) (𝓝 x) := by
    have h : Tendsto (fun ε : ℝ ↦ x + ε * I) (𝓝 0) (𝓝 (x + ((0 : ℝ) : ℂ) * I)) :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).tendsto 0
    simpa using h.mono_left nhdsWithin_le_nhds
  have h0 : ∀ᶠ ε : ℝ in 𝓝[>] 0, φ (x + (ε : ℂ) * I) = 0 := by
    filter_upwards [hlim.eventually hev, self_mem_nhdsWithin] with ε ⟨_, h2, h3⟩ hε
    have hne : (x + ε * I).im ≠ 0 := by
      simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, hxi,
        zero_add, add_zero]
      exact ne_of_gt (Set.mem_Ioi.1 hε)
    simp only [hφdef]
    rw [n73e_shift_ne hne (δ := δ) hδ h2 h3, sub_self]
  have hT : Tendsto (fun ε : ℝ ↦ φ (x + ε * I)) (𝓝[>] 0) (𝓝 (φ x)) := hφ.tendsto.comp hlim
  have hT0 : Tendsto (fun ε : ℝ ↦ φ (x + ε * I)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (h0.mono fun ε h ↦ h.symm)
  have := tendsto_nhds_unique hT hT0
  simp only [hφdef] at this
  exact sub_eq_zero.1 this

/-! ### Integrability -/

/-- The integrand of `n39_J` along an admissible line is integrable. -/
theorem n73e_integrable (hx : x ∈ slitPlane) (ha : n34_l_adm x c₀ k δ h₀) (v : ℂ) :
    Integrable (fun r : ℝ ↦ cexp (-(π * I * (n33_m_y0 δ h₀ + r * cexp (-(δ * I))) ^ 2) +
      2 * π * v * (n33_m_y0 δ h₀ + r * cexp (-(δ * I)))) * n39_A δ h₀ (x, c₀) r) := by
  set y₀ := n33_m_y0 δ h₀
  set e := cexp (-(δ * I))
  have hδ : 0 < δ := ha.1
  have hδ2 : δ < π / 2 := by have := ha.2.1; linarith [abs_nonneg (arg (z9_b x))]
  obtain ⟨C, hC, hbd, hker⟩ := n34_lemmaE (𝒦 := {(x, δ, y₀)}) isCompact_singleton
    (by rintro t rfl; exact ⟨hx, hδ, ha.2.1, n39_line_good hx ha⟩)
    (W := {((x, δ, y₀), cexp (2 * π * I * c₀ / x))}) isCompact_singleton
    (by rintro p rfl; rfl) (by rintro p rfl; exact ⟨Complex.exp_ne_zero _, n39_ker_ne hx ha⟩)
  refine integrable_gaussLine (C := C * Real.exp (π * ‖y₀‖ ^ 2) * C) (K := 2 * π * ‖y₀‖)
    hδ hδ2 ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    have hP : Continuous fun r : ℝ ↦ n34_e_iPhi x (y₀ + r * e) := by
      refine continuous_iff_continuousAt.2 fun r ↦ ?_
      exact (n39_iPhi_diff hx (n39_line_good hx ha r)).continuousAt.comp
        (f := fun r : ℝ ↦ (x, y₀ + r * e)) (x := r) (by fun_prop)
    have hKc : Continuous fun r : ℝ ↦ n33_m_ker x c₀ (y₀ + r * e) := by
      unfold n33_m_ker
      exact Continuous.inv₀ (by fun_prop) fun r ↦ n39_ker_ne hx ha r
    exact (hP.mul hKc).mul continuous_const
  · intro r
    have hPs := n39_exp_le (f := n34_e_iPhi x (y₀ + r * e)) (y₀ := y₀) (s := r) hδ hδ2
      (hbd _ (Set.mem_singleton _) r).1 (hbd _ (Set.mem_singleton _) r).2
    have hk0 : ‖n33_m_ker x c₀ (y₀ + r * e)‖ ≤ C := hker _ (Set.mem_singleton _) r
    change ‖n34_e_iPhi x (y₀ + r * e) * n33_m_ker x c₀ (y₀ + r * e) * e‖ ≤ _
    rw [norm_mul, norm_mul, n34_e_norm_dir, mul_one]
    calc _ ≤ (C * Real.exp (π * ‖y₀‖ ^ 2) * Real.exp (2 * π * ‖y₀‖ * |r|)) * C :=
          mul_le_mul hPs hk0 (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-! ### The line `L + ib` -/

/-- `L + ib` is admissible for the strip `1` when `L` is admissible for the strip `0`. -/
theorem n73e_adm_one (hx : x ∈ slitPlane) (ha : n34_l_adm x c₀ 0 δ h₀) :
    n34_l_adm x c₀ 1 δ (h₀ + n28_ht δ (I * z9_b x)) := by
  obtain ⟨hδ, hδ', h1, h2, h3⟩ := ha
  have hH := (n33_m_ht_pos (n33_b_ne hx) hδ hδ').1
  have e1 := n39_ht_s_sub δ x c₀ 0 (-1)
  have e2 := n39_ht_s_sub δ x c₀ 1 0
  norm_num at e1 e2 h1
  refine ⟨hδ, hδ', ?_, by linarith, ?_⟩
  · norm_num; linarith
  · linarith

/-- The pointwise identity of the shifted integrand. -/
lemma n73e_gauss_shift (hb2 : z9_b x ^ 2 = x) (v p : ℂ) :
    cexp (-(π * I * (p + I * z9_b x) ^ 2) + 2 * π * v * (p + I * z9_b x)) *
        (1 + cexp (2 * π * z9_b x * p + π * I * x)) =
      cexp (π * I * x + 2 * π * I * v * z9_b x) *
        (cexp (-(π * I * p ^ 2) + 2 * π * (v + z9_b x) * p) +
          cexp (π * I * x) * cexp (-(π * I * p ^ 2) + 2 * π * (v + 2 * z9_b x) * p)) := by
  have h1 : cexp (-(π * I * (p + I * z9_b x) ^ 2) + 2 * π * v * (p + I * z9_b x)) =
      cexp (π * I * x + 2 * π * I * v * z9_b x) *
        cexp (-(π * I * p ^ 2) + 2 * π * (v + z9_b x) * p) := by
    rw [← Complex.exp_add]; congr 1
    linear_combination (π * I) * hb2 + (-2 * π * p * z9_b x - π * I * z9_b x ^ 2) * I_sq
  have h2 : cexp (-(π * I * (p + I * z9_b x) ^ 2) + 2 * π * v * (p + I * z9_b x)) *
        cexp (2 * π * z9_b x * p + π * I * x) =
      cexp (π * I * x + 2 * π * I * v * z9_b x) *
        (cexp (π * I * x) * cexp (-(π * I * p ^ 2) + 2 * π * (v + 2 * z9_b x) * p)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1
    linear_combination (π * I) * hb2 + (-2 * π * p * z9_b x - π * I * z9_b x ^ 2) * I_sq
  linear_combination h1 + h2

/-- **The shifted line**: `J₁(v) = e^{πix + 2πivb}·[J₀(v + b) + e^{πix}·J₀(v + 2b)]`, `J₁` the
integral along `L + ib`. -/
theorem n73e_J_shift (hx : x ∈ slitPlane) (ha : n34_l_adm x c₀ 0 δ h₀) (v : ℂ) :
    n39_J δ (h₀ + n28_ht δ (I * z9_b x)) x c₀ v =
      cexp (π * I * x + 2 * π * I * v * z9_b x) *
        (n39_J δ h₀ x c₀ (v + z9_b x) +
          cexp (π * I * x) * n39_J δ h₀ x c₀ (v + 2 * z9_b x)) := by
  set b := z9_b x with hbdef
  have hb2 : b ^ 2 = x := n33_b_sq hx
  set e := cexp (-(δ * I)) with he
  set t : ℝ := (I * b * cexp (δ * I)).re
  set H := n28_ht δ (I * b) with hH
  have hee : e * cexp (δ * I) = 1 := by rw [he, ← Complex.exp_add]; simp
  have hpt : ∀ r : ℝ, n33_m_y0 δ (h₀ + H) + r * e =
      (n33_m_y0 δ h₀ + ((r - t : ℝ) : ℂ) * e) + I * b := by
    intro r
    have hIb : I * b = e * (t + H * I) := by
      have h1 : (t : ℂ) + H * I = I * b * cexp (δ * I) := by
        apply Complex.ext <;> simp [t, H, n28_ht, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
      rw [h1]; linear_combination (-(I * b)) * hee
    unfold n33_m_y0
    rw [hIb]; push_cast; ring
  set F : ℝ → ℂ := fun u ↦
    cexp (-(π * I * ((n33_m_y0 δ h₀ + u * e) + I * b) ^ 2) +
      2 * π * v * ((n33_m_y0 δ h₀ + u * e) + I * b)) *
    (n34_e_iPhi x ((n33_m_y0 δ h₀ + u * e) + I * b) *
      n33_m_ker x c₀ ((n33_m_y0 δ h₀ + u * e) + I * b) * e) with hF
  have h1 : n39_J δ (h₀ + H) x c₀ v = ∫ r : ℝ, F (r - t) := by
    unfold n39_J n39_A
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    simp only [hF]
    rw [hpt r]
  have hker : ∀ p : ℂ, n33_m_ker x c₀ (p + I * b) = n33_m_ker x c₀ p := by
    intro p
    unfold n33_m_ker
    have hb0 : b ≠ 0 := n33_b_ne hx
    have : cexp (2 * π * (p + I * b) / z9_b x) = cexp (2 * π * p / z9_b x) := by
      rw [← hbdef, show 2 * π * (p + I * b) / b = 2 * π * p / b + 2 * π * I by
        field_simp]
      rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [this]
  set c := cexp (π * I * x + 2 * π * I * v * b)
  have h2 : ∀ u : ℝ, F u = c * (cexp (-(π * I * (n33_m_y0 δ h₀ + u * e) ^ 2) +
        2 * π * (v + b) * (n33_m_y0 δ h₀ + u * e)) * n39_A δ h₀ (x, c₀) u) +
      c * cexp (π * I * x) * (cexp (-(π * I * (n33_m_y0 δ h₀ + u * e) ^ 2) +
        2 * π * (v + 2 * b) * (n33_m_y0 δ h₀ + u * e)) * n39_A δ h₀ (x, c₀) u) := by
    intro u
    have hp : n28_ht δ (-n34_l_cb x) < n28_ht δ (n33_m_y0 δ h₀ + u * e) := by
      rw [n39_ht_line]; exact ha.2.2.2.1
    have hs := n73e_shift hx ha.1 ha.2.1 hp
    have hg := n73e_gauss_shift hb2 v (n33_m_y0 δ h₀ + u * e)
    simp only [hF, n39_A]
    rw [hker, hs]
    linear_combination (n34_e_iPhi x (n33_m_y0 δ h₀ + ↑u * e) *
      n33_m_ker x c₀ (n33_m_y0 δ h₀ + ↑u * e) * e) * hg
  have i1 := (n73e_integrable hx ha (v + b)).const_mul c
  have i2 := (n73e_integrable hx ha (v + 2 * b)).const_mul (c * cexp (π * I * x))
  rw [show h₀ + n28_ht δ (I * z9_b x) = h₀ + H from rfl, h1, integral_sub_right_eq_self F t]
  simp only [h2]
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul]
  unfold n39_J
  ring

/-! ### `ν_y` under the shifts of `a` -/

lemma n73e_nu_add (x a c₀ t : ℂ) :
    n39_nu x (a + t) c₀ = n39_nu x a c₀ * cexp (-(π * I * t) - 2 * π * I * t * c₀ / x) := by
  unfold n39_nu
  have e1 : cexp (-(π * I * (a + t))) = cexp (-(π * I * a)) * cexp (-(π * I * t)) := by
    rw [← Complex.exp_add]; ring_nf
  have e2 : cexp (π * I * c₀ ^ 2 / x - 2 * π * I * (a + t) * c₀ / x) =
      cexp (π * I * c₀ ^ 2 / x - 2 * π * I * a * c₀ / x) * cexp (-(2 * π * I * t * c₀ / x)) := by
    rw [← Complex.exp_add]; ring_nf
  have e3 : cexp (-(π * I * t) - 2 * π * I * t * c₀ / x) =
      cexp (-(π * I * t)) * cexp (-(2 * π * I * t * c₀ / x)) := by
    rw [← Complex.exp_add]; ring_nf
  rw [e1, e2, e3]
  ring

/-! ### Lemma P56 -/

/-- **`L_E·j₀ = 1`** on the cut plane, for every line admissible for the strip `0` and
`κ ∉ P` (the poles of `ν_y`). -/
theorem n73e_P56_j0 (hx : x ∈ slitPlane) (ha : n34_l_adm x c₀ 0 δ h₀)
    (hP : c₀ + x / 2 ∉ n34_mc_P x) (a : ℂ) :
    n73e_LE x c₀ (n73e_j0 x c₀ δ h₀) a = 1 := by
  set b := z9_b x with hbdef
  have hb : b ≠ 0 := n33_b_ne hx
  have hb2 : b ^ 2 = x := n33_b_sq hx
  have hx0 : x ≠ 0 := slitPlane_ne_zero hx
  set v := (a - c₀) / b with hv
  have hvb : v * b = a - c₀ := by rw [hv]; field_simp
  have hsub := n39_J_sub hx v ha (n73e_adm_one hx ha)
  have hSb : n39_Sb (n39_F x c₀ v) 0 1 = n39_F x c₀ v 0 := by
    have : Finset.Ico (0 : ℤ) 1 = {0} := by ext n; simp; omega
    simp [n39_Sb, this]
  rw [hSb, n39_F] at hsub
  have hres := n39_nu_res (a := a) hx (le_refl 0) (n39_s_good hx ha (le_refl 0))
    ((n39_P_iff hx c₀).2 hP)
  have ht0 : n34_l_t x a c₀ 0 = 1 := by simp [n34_l_t, n34_l_poch]
  rw [ht0] at hres
  have hsh := n73e_J_shift hx ha v
  have hv1 : (a + x - c₀) / b = v + b := by rw [hv, ← hb2]; field_simp; ring
  have hv2 : (a + 2 * x - c₀) / b = v + 2 * b := by rw [hv, ← hb2]; field_simp; ring
  have hxc : 2 * π * I * x * c₀ / x = 2 * π * I * c₀ := by field_simp
  have hxc2 : 2 * π * I * (2 * x) * c₀ / x = 4 * π * I * c₀ := by field_simp; ring
  have hn1 := n73e_nu_add x a c₀ x
  have hn2 := n73e_nu_add x a c₀ (2 * x)
  rw [hxc] at hn1
  rw [hxc2] at hn2
  have hz1 : cexp (2 * π * I * a) / n73e_Q x * cexp (-(π * I * x) - 2 * π * I * c₀) =
      cexp (π * I * x + 2 * π * I * v * b) := by
    unfold n73e_Q
    rw [div_eq_mul_inv, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    linear_combination (-(2 * π * I)) * hvb
  have hz2 : n73e_E c₀ * (cexp (2 * π * I * a) / n73e_Q x ^ 2) *
      cexp (-(π * I * (2 * x)) - 4 * π * I * c₀) =
      cexp (π * I * x + 2 * π * I * v * b) * cexp (π * I * x) := by
    unfold n73e_Q n73e_E
    rw [← Complex.exp_nat_mul, div_eq_mul_inv, ← Complex.exp_neg, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination (-(2 * π * I)) * hvb
  unfold n73e_LE n73e_j0
  rw [← hbdef, hv1, hv2, hn1, hn2]
  linear_combination n39_nu x a c₀ * hsub + hres + n39_nu x a c₀ * hsh -
    n39_nu x a c₀ * n39_J δ h₀ x c₀ (v + b) * hz1 -
    n39_nu x a c₀ * n39_J δ h₀ x c₀ (v + 2 * b) * hz2

/-- `b = n27_b x` on the cut plane. -/
lemma n73e_n27_b (hx : x ∈ slitPlane) : n27_b x = z9_b x := by
  rw [n27_b, n33_b_inv hx, inv_inv]

/-- For `Im x < 0` and `κ̂ > −½` there is a line admissible for the strip `0` (Lemma P58 (ii)). -/
theorem n73e_adm_of_kh (hx : x.im < 0) (c₀ : ℂ) (hk : -(1 / 2) < n28_kh x c₀) :
    ∃ δ h₀ : ℝ, n34_l_adm x c₀ 0 δ h₀ := by
  set m := max (n28_kh x c₀ - 1) (-(1 / 2))
  have hm : m < n28_kh x c₀ := max_lt (by linarith) hk
  obtain ⟨⟨δ, h₀, hadm⟩, -⟩ := n28_lemmaP58_ii hx c₀ 0 (η := (m + n28_kh x c₀) / 2)
    (by have := le_max_right (n28_kh x c₀ - 1) (-(1 / 2)); linarith)
    (by have := le_max_left (n28_kh x c₀ - 1) (-(1 / 2)); linarith) (by linarith)
  refine ⟨δ, h₀, ?_⟩
  have hb := n73e_n27_b (n33_lower_slit hx)
  have hs : ∀ j : ℤ, n28_s x c₀ j = n34_l_s x c₀ j := fun j ↦ by
    rw [n28_s, n34_l_s, hb]
  have hc : n28_cb x = n34_l_cb x := by rw [n28_cb, n34_l_cb, hb]
  obtain ⟨h1, h2, h3, h4, h5⟩ := hadm
  refine ⟨h1, by rwa [← hb], ?_, by rwa [← hc], by rwa [← hs]⟩
  rw [← hs]; norm_num; exact h3

/-- **Lemma P56** (v88, the relation of the kernel integral). Let `x ∈ ℂ ∖ (−∞, 0]` and let
`L = e^{−iδ}(ih₀ + ℝ)` be a line admissible for the strip `0`. Then `L_E·j₀ = 1` for all `a`,
off the poles `κ ∈ P` of `ν_y`. For `Im x > 0` such a line exists iff `κ ∉ Σ(x)`, and for
`Im x < 0` it exists for every `κ` with `κ̂ > −½`.

Scope: `j₀ = ν_y·J₀` with `ν_y = n39_nu` and `J₀ = n39_J` along the given line (by Lemma L (iii)
of v35, `n39_J_sub`, independent of the line); the hypothesis `κ ∉ Σ(x)` of the text enters as
the existence of the admissible line, which is equivalent to it by Lemma L (i) of v35
(formalised for `Im x > 0`, `n34_l_lemmaL_i`); "identity of meromorphic functions of `κ`" is read
as the identity for all `κ ∉ P`. The second proof of the text (by continuation) is not
formalised.
[formalises: v88 Lemma P56] -/
theorem n73e_lemmaP56 :
    (∀ (x c₀ : ℂ) (δ h₀ : ℝ), x ∈ slitPlane → n34_l_adm x c₀ 0 δ h₀ →
      c₀ + x / 2 ∉ n34_mc_P x → ∀ a : ℂ, n73e_LE x c₀ (n73e_j0 x c₀ δ h₀) a = 1) ∧
    (∀ x c₀ : ℂ, 0 < x.im →
      ((∃ δ h₀ : ℝ, n34_l_adm x c₀ 0 δ h₀) ↔ c₀ + x / 2 ∉ n34_l_Sigma x)) ∧
    (∀ x c₀ : ℂ, x.im < 0 → -(1 / 2) < n28_kh x c₀ → ∃ δ h₀ : ℝ, n34_l_adm x c₀ 0 δ h₀) :=
  ⟨fun _ _ _ _ hx ha hP a ↦ n73e_P56_j0 hx ha hP a,
    fun x c₀ hx ↦ by simpa [n34_l_cA] using n34_l_lemmaL_i hx c₀ 0,
    fun _ c₀ hx hk ↦ n73e_adm_of_kh hx c₀ hk⟩

end MockTheta.N73
