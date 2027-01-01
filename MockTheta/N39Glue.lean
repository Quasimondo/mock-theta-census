module

public import MockTheta.N39Path
public import MockTheta.N37PropM
public import MockTheta.N33EGlobal
import Mathlib.Tactic

/-!
# Proposition M (iii) of v35: the continuation to the cut plane

For `x ∈ ℂ \ (−∞, 0]`, `κ = c₀ + x/2`, and a line admissible for the strip `k ≥ 0` at `(x, c₀)`:
`𝒥(a) = ν(a)·J_k(a₁/b) + Σ_{0≤n<k} t_n` (`n39_G`), with `J_k` the line integral `n39_J` (built from
`1/Φ_b` on the cut plane, `n34_e_iPhi`) and `ν` = `n39_nu`. Off `P` this does not depend on the
chart (`n39_G_agree`, from Lemma L (iii), (iv) on the cut plane, `n39_J_sub`, and
`ν·2πi·Res_{s_n} = t_n`, `n39_nu_res`); `n39_cJ` is the common value.

* `n39_cJ_upper`: for `Im x > 0` it is `n34_mc_cJ`, the continuation of Proposition M (i);
* `n39_cJ_diffAt`: `𝒥` is holomorphic in `(x, a, c₀)` off `P`;
* `n39_Sy`: the matrix `𝐒_y` on the cut plane, `I` = `n33_FI` (Proposition E of v30); for
  `Im x > 0` it is `n37_Sy` (`n39_Sy_upper`);
* `n39_Mer`: holomorphic off `P`, and near every point of `ℂ × ℂ × (ℂ \ (−∞, 0])` a holomorphic
  multiplier `g`, nonzero off `P`, makes `g·f` holomorphic. The multiplier is `1/Φ_b(s₀)` (or
  `1`); by the inversion relation `ν/Φ_b(s₀)` is an explicit nonvanishing function.
* `n39_propM_iii`, `n39_propM`.
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N39

open MockTheta.Z9 MockTheta.N21 MockTheta.N28 MockTheta.N29 MockTheta.N33 MockTheta.N34
  MockTheta.N37 QSeries.Analytic

/-! ### Charts and the glued function -/

/-- The chart `ν(a)·J_k(a₁/b) + Σ_{0≤n<k} t_n` on the cut plane. -/
def n39_G (k : ℤ) (δ h₀ : ℝ) (x a c₀ : ℂ) : ℂ :=
  n39_nu x a c₀ * n39_J δ h₀ x c₀ ((a - c₀) / z9_b x) + n34_mc_tsum x a c₀ k

/-- **Two charts with `k, k′ ≥ 0` agree off `P`.** -/
theorem n39_G_agree {x a c₀ : ℂ} (hx : x ∈ slitPlane) {k k' : ℤ} {δ h δ' h' : ℝ}
    (hk : 0 ≤ k) (hk' : 0 ≤ k') (h1 : n34_l_adm x c₀ k δ h) (h2 : n34_l_adm x c₀ k' δ' h')
    (hg : n29_good x (-n34_l_s x c₀ 0)) :
    n39_G k δ h x a c₀ = n39_G k' δ' h' x a c₀ := by
  set v := (a - c₀) / z9_b x
  have e := n39_J_sub hx v h1 h2
  have key : n39_nu x a c₀ * n39_Sb (n39_F x c₀ v) k k' =
      n39_Sb (fun n ↦ n34_l_t x a c₀ n) k k' := by
    unfold n39_Sb
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_Ico] at hn
      exact n39_nu_res hx (hk.trans hn.1) (n39_s_good hx h1 hn.1) hg
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_Ico] at hn
      exact n39_nu_res hx (hk'.trans hn.1) (n39_s_good hx h2 hn.1) hg
  have hS := n39_Sb_eq (fun n ↦ n34_l_t x a c₀ n) k k'
  unfold n39_G
  rw [n39_tsum_eq, n39_tsum_eq]
  linear_combination n39_nu x a c₀ * e + key + hS

/-- `𝒥(a)` on the cut plane: the value of a chart with `k ≥ 0` (`0` where there is none). -/
def n39_cJ (x a c₀ : ℂ) : ℂ :=
  open Classical in
  if h : ∃ k : ℤ, 0 ≤ k ∧ ∃ δ h₀ : ℝ, n34_l_adm x c₀ k δ h₀ then
    n39_G h.choose h.choose_spec.2.choose h.choose_spec.2.choose_spec.choose x a c₀
  else 0

theorem n39_cJ_eq {x a c₀ : ℂ} (hx : x ∈ slitPlane) {k : ℤ} {δ h₀ : ℝ} (hk : 0 ≤ k)
    (ha : n34_l_adm x c₀ k δ h₀) (hg : n29_good x (-n34_l_s x c₀ 0)) :
    n39_cJ x a c₀ = n39_G k δ h₀ x a c₀ := by
  have h : ∃ k : ℤ, 0 ≤ k ∧ ∃ δ h₀ : ℝ, n34_l_adm x c₀ k δ h₀ := ⟨k, hk, δ, h₀, ha⟩
  simp only [n39_cJ, h, ↓reduceDIte]
  exact n39_G_agree hx h.choose_spec.1 hk h.choose_spec.2.choose_spec.choose_spec ha hg

lemma n39_chart (hx : x ∈ slitPlane) (c₀ : ℂ) :
    ∃ k : ℤ, 0 ≤ k ∧ ∃ δ h₀ : ℝ, n34_l_adm x c₀ k δ h₀ := by
  obtain ⟨k, hk, δ, h₀, -, -, -, ha⟩ := n39_exists_chart hx c₀ 0 0 0
  exact ⟨k, hk, δ, h₀, ha⟩

lemma n39_slit_of_im {x : ℂ} (hx : 0 < x.im) : x ∈ slitPlane :=
  mem_slitPlane_iff.2 (Or.inr hx.ne')

/-- For `Im x > 0`, `𝒥` is the continuation `n34_mc_cJ` of Proposition M (i). -/
theorem n39_cJ_upper {x : ℂ} (hx : 0 < x.im) (a c₀ : ℂ) (hP : c₀ + x / 2 ∉ n34_mc_P x) :
    n39_cJ x a c₀ = n34_mc_cJ x a c₀ := by
  have hs := n39_slit_of_im hx
  obtain ⟨k, hk, δ, h₀, ha⟩ := n39_chart hs c₀
  rw [n39_cJ_eq hs hk ha ((n39_P_iff hs c₀).2 hP), n34_mc_cJ_eq hx ha (n34_mc_good_of hx hP),
    n39_G, n34_mc_G, n39_nu_upper hx, n39_J_upper hx]

/-! ### Holomorphy -/

/-- `ℂ \ (−∞, 0]` in the first coordinate of `(x, a, c₀)`. -/
def n39_S : Set (ℂ × ℂ × ℂ) := {q | q.1 ∈ slitPlane}

/-- `x ∈ ℂ \ (−∞, 0]` and `κ = c₀ + x/2 ∉ P`. -/
def n39_Om : Set (ℂ × ℂ × ℂ) := {q | q.1 ∈ slitPlane ∧ q.2.2 + q.1 / 2 ∉ n34_mc_P q.1}

lemma n39_S_open : IsOpen n39_S := isOpen_slitPlane.preimage continuous_fst

lemma n39_s3_diff (n : ℤ) {q : ℂ × ℂ × ℂ} (hq : q.1 ∈ slitPlane) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ n34_l_s q.1 q.2.2 n) q := by
  have h := (n39_s_diff n (p := (q.1, q.2.2)) hq).comp q
    (by fun_prop : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ (q.1, q.2.2)) q)
  exact h

lemma n39_good_open {F : ℂ × ℂ × ℂ → ℂ}
    (hF : ∀ q : ℂ × ℂ × ℂ, q.1 ∈ slitPlane → ContinuousAt F q) :
    IsOpen {q : ℂ × ℂ × ℂ | q.1 ∈ slitPlane ∧ n29_good q.1 (F q)} := by
  refine isOpen_iff_mem_nhds.2 fun q hq ↦ ?_
  have hc : ContinuousAt (fun z : ℂ × ℂ × ℂ ↦ (z.1, F z)) q :=
    continuousAt_fst.prodMk (hF q hq.1)
  filter_upwards [n39_S_open.mem_nhds hq.1, hc.eventually (n34_e_good_eventually hq.1 hq.2)]
    with z h1 h2
  exact ⟨h1, h2⟩

lemma n39_Om_eq :
    n39_Om = {q : ℂ × ℂ × ℂ | q.1 ∈ slitPlane ∧ n29_good q.1 (-n34_l_s q.1 q.2.2 0)} := by
  ext q
  simp only [n39_Om]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, (n39_P_iff h1 q.2.2).2 h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, (n39_P_iff h1 q.2.2).1 h2⟩

lemma n39_Om_open : IsOpen n39_Om := by
  rw [n39_Om_eq]
  exact n39_good_open fun q hq ↦ (n39_s3_diff 0 hq).continuousAt.neg

lemma n39_Om_good {q : ℂ × ℂ × ℂ} (hq : q ∈ n39_Om) : n29_good q.1 (-n34_l_s q.1 q.2.2 0) := by
  rw [n39_Om_eq] at hq; exact hq.2

lemma n39_Js_diff {k : ℤ} {δ h₀ : ℝ} {p : ℂ × ℂ × ℂ} (hx : p.1 ∈ slitPlane)
    (ha : n34_l_adm p.1 p.2.2 k δ h₀) :
    DifferentiableAt ℂ
      (fun q : ℂ × ℂ × ℂ ↦ n39_J δ h₀ q.1 q.2.2 ((q.2.1 - q.2.2) / z9_b q.1)) p := by
  have hJ := (n39_J_diff k δ h₀).differentiableAt (((n39_dom_open k δ h₀).prod isOpen_univ).mem_nhds
    (show ((p.1, p.2.2), (p.2.1 - p.2.2) / z9_b p.1) ∈ _ from ⟨⟨hx, ha⟩, mem_univ _⟩))
  have hb : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ z9_b q.1) p :=
    (n33_differentiableAt_b hx).comp p differentiableAt_fst
  have hψ : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦
      ((q.1, q.2.2), (q.2.1 - q.2.2) / z9_b q.1)) p :=
    (by fun_prop : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ (q.1, q.2.2)) p).prodMk (by
      simp only [div_eq_mul_inv]
      exact (by fun_prop : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ q.2.1 - q.2.2) p).mul
        (hb.inv (n33_b_ne hx)))
  have h := hJ.comp p hψ
  exact h

lemma n39_tsum_diff {k : ℤ} (hk : 0 ≤ k) :
    Differentiable ℂ (fun q : ℂ × ℂ × ℂ ↦ n34_mc_tsum q.1 q.2.1 q.2.2 k) := by
  intro p
  unfold n34_mc_tsum
  simp only [hk, ↓reduceIte]
  exact DifferentiableAt.fun_sum fun n hn ↦ n39_t_diff (Finset.mem_Ico.1 hn).1 p

lemma n39_G_diff {k : ℤ} {δ h₀ : ℝ} (hk : 0 ≤ k) {p : ℂ × ℂ × ℂ} (hx : p.1 ∈ slitPlane)
    (ha : n34_l_adm p.1 p.2.2 k δ h₀) (hg : n29_good p.1 (-n34_l_s p.1 p.2.2 0)) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ n39_G k δ h₀ q.1 q.2.1 q.2.2) p :=
  ((n39_nu_diff hx hg).mul (n39_Js_diff hx ha)).add (n39_tsum_diff hk p)

/-- The chart domain in `(x, a, c₀)`. -/
def n39_D (k : ℤ) (δ h₀ : ℝ) : Set (ℂ × ℂ × ℂ) :=
  {q | q.1 ∈ slitPlane ∧ n34_l_adm q.1 q.2.2 k δ h₀}

lemma n39_D_open (k : ℤ) (δ h₀ : ℝ) : IsOpen (n39_D k δ h₀) :=
  (n39_dom_open k δ h₀).preimage (by fun_prop : Continuous fun q : ℂ × ℂ × ℂ ↦ (q.1, q.2.2))

/-- **`𝒥` is holomorphic in `(x, a, c₀)` off `P`.** -/
theorem n39_cJ_diffAt {p : ℂ × ℂ × ℂ} (hp : p ∈ n39_Om) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ n39_cJ q.1 q.2.1 q.2.2) p := by
  obtain ⟨k, hk, δ, h₀, ha⟩ := n39_chart hp.1 p.2.2
  refine (n39_G_diff hk hp.1 ha (n39_Om_good hp)).congr_of_eventuallyEq ?_
  filter_upwards [(n39_D_open k δ h₀).mem_nhds (show p ∈ n39_D k δ h₀ from ⟨hp.1, ha⟩),
    n39_Om_open.mem_nhds hp] with q hq hq'
  exact n39_cJ_eq hq.1 hk hq.2 (n39_Om_good hq')

/-! ### Meromorphy -/

/-- `f` is holomorphic off `P`, and near every point `(x, a, c₀)`, `x ∈ ℂ \ (−∞, 0]`, there is a
holomorphic `g`, nonzero off `P`, with `g·f` holomorphic (equal off `P` to a holomorphic `H`). -/
def n39_Mer (f : ℂ × ℂ × ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f n39_Om ∧ ∀ p : ℂ × ℂ × ℂ, p.1 ∈ slitPlane → ∃ U ∈ 𝓝 p,
    ∃ g H : ℂ × ℂ × ℂ → ℂ, DifferentiableOn ℂ g U ∧ DifferentiableOn ℂ H U ∧
      ∀ q ∈ U, q ∈ n39_Om → g q ≠ 0 ∧ H q = g q * f q

lemma n39_Om_sub_S : n39_Om ⊆ n39_S := fun _ hq ↦ hq.1

lemma n39_mer_of_diff {f : ℂ × ℂ × ℂ → ℂ} (hf : DifferentiableOn ℂ f n39_S) : n39_Mer f :=
  ⟨hf.mono n39_Om_sub_S, fun _ hp ↦ ⟨n39_S, n39_S_open.mem_nhds hp, fun _ ↦ 1, f,
    differentiableOn_const _, hf, fun _ _ _ ↦ ⟨one_ne_zero, (one_mul _).symm⟩⟩⟩

lemma n39_mer_mul {f h : ℂ × ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h n39_S) (hf : n39_Mer f) :
    n39_Mer fun q ↦ h q * f q := by
  refine ⟨(hh.mono n39_Om_sub_S).mul hf.1, fun p hp ↦ ?_⟩
  obtain ⟨U, hU, g, H, hg, hH, e⟩ := hf.2 p hp
  refine ⟨U ∩ n39_S, inter_mem hU (n39_S_open.mem_nhds hp), g, fun q ↦ h q * H q,
    hg.mono inter_subset_left, (hh.mono inter_subset_right).mul (hH.mono inter_subset_left),
    fun q hq hΩ ↦ ⟨(e q hq.1 hΩ).1, ?_⟩⟩
  beta_reduce; rw [(e q hq.1 hΩ).2]; ring

lemma n39_mer_add {f₁ f₂ : ℂ × ℂ × ℂ → ℂ} (hf₁ : n39_Mer f₁) (hf₂ : n39_Mer f₂) :
    n39_Mer fun q ↦ f₁ q + f₂ q := by
  refine ⟨hf₁.1.add hf₂.1, fun p hp ↦ ?_⟩
  obtain ⟨U₁, hU₁, g₁, H₁, hg₁, hH₁, e₁⟩ := hf₁.2 p hp
  obtain ⟨U₂, hU₂, g₂, H₂, hg₂, hH₂, e₂⟩ := hf₂.2 p hp
  refine ⟨U₁ ∩ U₂, inter_mem hU₁ hU₂, fun q ↦ g₁ q * g₂ q, fun q ↦ g₂ q * H₁ q + g₁ q * H₂ q,
    (hg₁.mono inter_subset_left).mul (hg₂.mono inter_subset_right),
    ((hg₂.mono inter_subset_right).mul (hH₁.mono inter_subset_left)).add
      ((hg₁.mono inter_subset_left).mul (hH₂.mono inter_subset_right)),
    fun q hq hΩ ↦ ⟨mul_ne_zero (e₁ q hq.1 hΩ).1 (e₂ q hq.2 hΩ).1, ?_⟩⟩
  beta_reduce; rw [(e₁ q hq.1 hΩ).2, (e₂ q hq.2 hΩ).2]; ring

/-- The shift `a ↦ a + x`. -/
def n39_sh (q : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ := (q.1, q.2.1 + q.1, q.2.2)

lemma n39_mer_shift {f : ℂ × ℂ × ℂ → ℂ} (hf : n39_Mer f) : n39_Mer fun q ↦ f (n39_sh q) := by
  have hd : Differentiable ℂ n39_sh := by unfold n39_sh; fun_prop
  refine ⟨hf.1.comp hd.differentiableOn fun q hq ↦ hq, fun p hp ↦ ?_⟩
  obtain ⟨U, hU, g, H, hg, hH, e⟩ := hf.2 (n39_sh p) hp
  exact ⟨n39_sh ⁻¹' U, hd.continuous.continuousAt.preimage_mem_nhds hU, fun q ↦ g (n39_sh q),
    fun q ↦ H (n39_sh q), hg.comp hd.differentiableOn fun _ h ↦ h,
    hH.comp hd.differentiableOn fun _ h ↦ h, fun q hq hΩ ↦ e (n39_sh q) hq hΩ⟩

/-- At every point one of `y`, `−y` is not a zero of `Φ_b` (hence not a pole of `1/Φ_b`). -/
lemma n39_good_or (hx : x ∈ slitPlane) (y : ℂ) : n29_good x y ∨ n29_good x (-y) := by
  by_contra hc
  simp only [not_or, n29_good, not_forall, not_not] at hc
  obtain ⟨⟨m, n, h1⟩, ⟨m', n', h2⟩⟩ := hc
  have hre := n33_b_re_pos hx
  have hb0 := n33_b_ne hx
  have hire : 0 < ((z9_b x)⁻¹).re := by
    rw [inv_re]; exact div_pos hre (normSq_pos.2 hb0)
  have key : ((m + m' + 1 : ℝ) : ℂ) * (z9_b x)⁻¹ + ((n + n' + 1 : ℝ) : ℂ) * z9_b x = 0 := by
    apply mul_left_cancel₀ I_ne_zero
    push_cast
    simp only [div_eq_mul_inv] at h1 h2
    linear_combination h1 + h2
  have h := congrArg Complex.re key
  rw [add_re, re_ofReal_mul, re_ofReal_mul, zero_re] at h
  have : 0 < (m + m' + 1 : ℝ) * ((z9_b x)⁻¹).re := by positivity
  have : 0 < (n + n' + 1 : ℝ) * (z9_b x).re := by positivity
  linarith

/-- `ν/Φ_b(s₀)`: the explicit factor of `ν`. -/
def n39_nuE (x a c₀ : ℂ) : ℂ :=
  I * cexp (-(π * I * a)) * cexp (π * I * c₀ ^ 2 / x - 2 * π * I * a * c₀ / x) /
    (z9_b x * cexp (2 * π * I * x / 8))

lemma n39_iPhi_nu (hx : x ∈ slitPlane) (hg : n29_good x (n34_l_s x c₀ 0))
    (hg' : n29_good x (-n34_l_s x c₀ 0)) :
    n34_e_iPhi x (n34_l_s x c₀ 0) * n39_nu x a c₀ = n39_nuE x a c₀ := by
  have e := n39_inversion hx hg hg'
  unfold n39_nu n39_Phi n39_nuE
  linear_combination (I * cexp (-(π * I * a)) * cexp (π * I * c₀ ^ 2 / x - 2 * π * I * a * c₀ / x) /
    (z9_b x * cexp (2 * π * I * x / 8))) * e

lemma n39_iPhi_ne (hx : x ∈ slitPlane) (hg : n29_good x (n34_l_s x c₀ 0))
    (hg' : n29_good x (-n34_l_s x c₀ 0)) : n34_e_iPhi x (n34_l_s x c₀ 0) ≠ 0 := by
  intro h
  have e := n39_inversion hx hg hg'
  rw [h, zero_mul, zero_mul] at e
  exact zero_ne_one e

lemma n39_nuE_diff {p : ℂ × ℂ × ℂ} (hx : p.1 ∈ slitPlane) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ n39_nuE q.1 q.2.1 q.2.2) p := by
  have hx0 := slitPlane_ne_zero hx
  have hb : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ z9_b q.1) p :=
    (n33_differentiableAt_b hx).comp p differentiableAt_fst
  have hxi : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ q.1⁻¹) p :=
    (differentiableAt_fst (p := p)).inv hx0
  unfold n39_nuE
  simp only [div_eq_mul_inv]
  refine (((by fun_prop : DifferentiableAt ℂ
    (fun q : ℂ × ℂ × ℂ ↦ I * cexp (-(π * I * q.2.1))) p).mul
    ?_).mul ((hb.mul (by fun_prop)).inv (mul_ne_zero (n33_b_ne hx) (Complex.exp_ne_zero _))))
  have h1 : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦
      π * I * q.2.2 ^ 2 * q.1⁻¹ - 2 * π * I * q.2.1 * q.2.2 * q.1⁻¹) p :=
    ((by fun_prop : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ π * I * q.2.2 ^ 2) p).mul hxi).sub
      ((by fun_prop : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ 2 * π * I * q.2.1 * q.2.2) p).mul
        hxi)
  exact h1.cexp

/-- The open set where `s₀` is not a zero of `Φ_b`. -/
def n39_Ws : Set (ℂ × ℂ × ℂ) := {q | q.1 ∈ slitPlane ∧ n29_good q.1 (n34_l_s q.1 q.2.2 0)}

lemma n39_Ws_open : IsOpen n39_Ws := n39_good_open fun _ hq ↦ (n39_s3_diff 0 hq).continuousAt

lemma n39_g_diff : DifferentiableOn ℂ (fun q : ℂ × ℂ × ℂ ↦ n34_e_iPhi q.1 (n34_l_s q.1 q.2.2 0))
    n39_Ws := fun q hq ↦
  ((n39_iPhi_diff hq.1 hq.2).comp q (differentiableAt_fst.prodMk
    (n39_s3_diff 0 hq.1))).differentiableWithinAt

theorem n39_mer_nu : n39_Mer fun q ↦ n39_nu q.1 q.2.1 q.2.2 := by
  refine ⟨fun q hq ↦ (n39_nu_diff hq.1 (n39_Om_good hq)).differentiableWithinAt, fun p hp ↦ ?_⟩
  rcases n39_good_or hp (n34_l_s p.1 p.2.2 0) with hg | hg
  · refine ⟨n39_Ws, n39_Ws_open.mem_nhds ⟨hp, hg⟩, _, fun q ↦ n39_nuE q.1 q.2.1 q.2.2, n39_g_diff,
      fun q hq ↦ (n39_nuE_diff hq.1).differentiableWithinAt, fun q hq hΩ ↦
      ⟨n39_iPhi_ne hq.1 hq.2 (n39_Om_good hΩ), (n39_iPhi_nu hq.1 hq.2 (n39_Om_good hΩ)).symm⟩⟩
  · have hpΩ : p ∈ n39_Om := by rw [n39_Om_eq]; exact ⟨hp, hg⟩
    exact ⟨n39_Om, n39_Om_open.mem_nhds hpΩ, fun _ ↦ 1, _, differentiableOn_const _,
      fun q hq ↦ (n39_nu_diff hq.1 (n39_Om_good hq)).differentiableWithinAt,
      fun _ _ _ ↦ ⟨one_ne_zero, (one_mul _).symm⟩⟩

theorem n39_mer_cJ : n39_Mer fun q ↦ n39_cJ q.1 q.2.1 q.2.2 := by
  refine ⟨fun q hq ↦ (n39_cJ_diffAt hq).differentiableWithinAt, fun p hp ↦ ?_⟩
  rcases n39_good_or hp (n34_l_s p.1 p.2.2 0) with hg | hg
  · obtain ⟨k, hk, δ, h₀, ha⟩ := n39_chart hp p.2.2
    refine ⟨n39_Ws ∩ n39_D k δ h₀, inter_mem (n39_Ws_open.mem_nhds ⟨hp, hg⟩)
      ((n39_D_open k δ h₀).mem_nhds ⟨hp, ha⟩), _, fun q ↦ n39_nuE q.1 q.2.1 q.2.2 *
        n39_J δ h₀ q.1 q.2.2 ((q.2.1 - q.2.2) / z9_b q.1) +
        n34_e_iPhi q.1 (n34_l_s q.1 q.2.2 0) * n34_mc_tsum q.1 q.2.1 q.2.2 k,
      n39_g_diff.mono inter_subset_left, fun q hq ↦ ?_, fun q hq hΩ ↦
      ⟨n39_iPhi_ne hq.1.1 hq.1.2 (n39_Om_good hΩ), ?_⟩⟩
    · exact (((n39_nuE_diff hq.1.1).mul (n39_Js_diff hq.2.1 hq.2.2)).add
        ((n39_iPhi_diff hq.1.1 hq.1.2).comp q (differentiableAt_fst.prodMk
          (n39_s3_diff 0 hq.1.1)) |>.mul (n39_tsum_diff hk q))).differentiableWithinAt
    · beta_reduce
      rw [n39_cJ_eq hq.1.1 hk hq.2.2 (n39_Om_good hΩ), n39_G,
        ← n39_iPhi_nu hq.1.1 hq.1.2 (n39_Om_good hΩ)]
      ring
  · have hpΩ : p ∈ n39_Om := by rw [n39_Om_eq]; exact ⟨hp, hg⟩
    exact ⟨n39_Om, n39_Om_open.mem_nhds hpΩ, fun _ ↦ 1, _, differentiableOn_const _,
      fun q hq ↦ (n39_cJ_diffAt hq).differentiableWithinAt,
      fun _ _ _ ↦ ⟨one_ne_zero, (one_mul _).symm⟩⟩

/-! ### The matrix `𝐒_y` on the cut plane -/

/-- `𝒾₀(a) = ν(a)·I(a₁/b)`, `I` on the cut plane. -/
def n39_i0 (x a c₀ : ℂ) : ℂ := n39_nu x a c₀ * n33_FI x ((a - c₀) / z9_b x)

/-- `𝒾₁(a) = ν(a)·I((a₁ − 1)/b)`. -/
def n39_i1 (x a c₀ : ℂ) : ℂ := n39_nu x a c₀ * n33_FI x ((a - c₀ - 1) / z9_b x)

/-- `𝐒_y = [1, 𝒥(a), 𝒥(a+x); 0, 𝒾₀(a), 𝒾₀(a+x); 0, 𝒾₁(a), 𝒾₁(a+x)]` on the cut plane. -/
def n39_Sy (x a c₀ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, n39_cJ x a c₀, n39_cJ x (a + x) c₀;
    0, n39_i0 x a c₀, n39_i0 x (a + x) c₀;
    0, n39_i1 x a c₀, n39_i1 x (a + x) c₀]

/-- For `Im x > 0` and `κ ∉ P`, `n39_Sy` is `n37_Sy`. -/
theorem n39_Sy_upper {x : ℂ} {δ : ℝ} (hx : 0 < x.im) (hδ : 0 < δ)
    (hδ' : δ < π / 2 - arg (z9_b x)) (a c₀ : ℂ) (hP : c₀ + x / 2 ∉ n34_mc_P x) :
    n39_Sy x a c₀ = n37_Sy x δ a c₀ := by
  have hs := n39_slit_of_im hx
  have hJ : ∀ a, n39_cJ x a c₀ = n34_mc_cJ x a c₀ := fun a ↦ n39_cJ_upper hx a c₀ hP
  have hν : ∀ a, n39_nu x a c₀ = n34_l_nu x a c₀ := fun a ↦ n39_nu_upper hx a c₀
  have hI : ∀ u, n33_FI x u = n21_I x δ u := by
    intro u
    have harg : |arg (z9_b x)| = arg (z9_b x) := abs_of_pos (z9_arg_b hx).1
    rw [← (n33_eq hs hδ (by rw [harg]; exact hδ') u).1]
    simp only [n29_FI, hx, ↓reduceIte]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [n39_Sy, n37_Sy, n37_SyG, n39_i0, n39_i1, n37_i0, n37_i1, hJ, hν, hI]

lemma n39_FI_diff (t s : ℂ) :
    DifferentiableOn ℂ (fun q : ℂ × ℂ × ℂ ↦ n33_FI q.1 ((q.2.1 + t * q.1 - q.2.2 - s) / z9_b q.1))
      n39_S := by
  intro q hq
  have hb : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ z9_b q.1) q :=
    (n33_differentiableAt_b hq).comp q differentiableAt_fst
  have hψ : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦
      (q.1, (q.2.1 + t * q.1 - q.2.2 - s) / z9_b q.1)) q :=
    differentiableAt_fst.prodMk (by
      simp only [div_eq_mul_inv]
      exact (by fun_prop : DifferentiableAt ℂ
        (fun q : ℂ × ℂ × ℂ ↦ q.2.1 + t * q.1 - q.2.2 - s) q).mul (hb.inv (n33_b_ne hq)))
  have hI := n33_holo.1.differentiableAt ((isOpen_slitPlane.prod isOpen_univ).mem_nhds
    (show (q.1, (q.2.1 + t * q.1 - q.2.2 - s) / z9_b q.1) ∈ slitPlane ×ˢ univ from
      ⟨hq, mem_univ _⟩))
  have h := hI.comp q hψ
  exact h.differentiableWithinAt

lemma n39_mer_i (t s : ℂ) (ht : t = 0 ∨ t = 1) :
    n39_Mer fun q ↦ n39_nu q.1 (q.2.1 + t * q.1) q.2.2 *
      n33_FI q.1 ((q.2.1 + t * q.1 - q.2.2 - s) / z9_b q.1) := by
  have hν : n39_Mer fun q ↦ n39_nu q.1 (q.2.1 + t * q.1) q.2.2 := by
    rcases ht with rfl | rfl
    · simpa only [zero_mul, add_zero] using n39_mer_nu
    · simpa only [n39_sh, one_mul] using n39_mer_shift n39_mer_nu
  simpa only [mul_comm] using n39_mer_mul (n39_FI_diff t s) hν

/-- **Every entry of `𝐒_y` is meromorphic on `ℂ × ℂ × (ℂ \ (−∞, 0])`, with poles at most on
`P`.** -/
theorem n39_Sy_mer (i j : Fin 3) : n39_Mer fun q ↦ n39_Sy q.1 q.2.1 q.2.2 i j := by
  have h0 : ∀ c : ℂ, n39_Mer fun _ ↦ c := fun c ↦ n39_mer_of_diff (differentiableOn_const c)
  have hJ1 := n39_mer_shift n39_mer_cJ
  have i00 : n39_Mer fun q ↦ n39_i0 q.1 q.2.1 q.2.2 := by
    have h := n39_mer_i 0 0 (Or.inl rfl)
    simp only [zero_mul, add_zero, sub_zero] at h
    exact h
  have i10 : n39_Mer fun q ↦ n39_i0 q.1 (q.2.1 + q.1) q.2.2 := by
    have h := n39_mer_i 1 0 (Or.inr rfl)
    simp only [one_mul, sub_zero] at h
    exact h
  have i01 : n39_Mer fun q ↦ n39_i1 q.1 q.2.1 q.2.2 := by
    have h := n39_mer_i 0 1 (Or.inl rfl)
    simp only [zero_mul, add_zero] at h
    exact h
  have i11 : n39_Mer fun q ↦ n39_i1 q.1 (q.2.1 + q.1) q.2.2 := by
    have h := n39_mer_i 1 1 (Or.inr rfl)
    simp only [one_mul] at h
    exact h
  fin_cases i <;> fin_cases j
  · exact h0 1
  · exact n39_mer_cJ
  · exact hJ1
  · exact h0 0
  · exact i00
  · exact i10
  · exact h0 0
  · exact i01
  · exact i11

/-- **The same for `W = R·𝐒_y`.** -/
theorem n39_W_mer (i j : Fin 3) :
    n39_Mer fun q ↦ (n37_R q.1 q.2.1 q.2.2 * n39_Sy q.1 q.2.1 q.2.2) i j := by
  have hR : ∀ i l : Fin 3, DifferentiableOn ℂ (fun q : ℂ × ℂ × ℂ ↦ n37_R q.1 q.2.1 q.2.2 i l)
      n39_S := by
    intro i l q hq
    have hx0 := slitPlane_ne_zero (show q.1 ∈ slitPlane from hq)
    refine DifferentiableAt.differentiableWithinAt ?_
    fin_cases i <;> fin_cases l <;>
      simp only [n37_R, n37_wt, n37_T, n21_p, QSeries.Modular.qOf, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] <;>
        fun_prop (disch := exact hx0)
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  exact n39_mer_add (n39_mer_add (n39_mer_mul (hR i 0) (n39_Sy_mer 0 j))
    (n39_mer_mul (hR i 1) (n39_Sy_mer 1 j))) (n39_mer_mul (hR i 2) (n39_Sy_mer 2 j))

/-! ### Proposition M (iii) -/

/-- **Proposition M (iii) of v35.** The same formula defines the continuation for
`x ∈ ℂ \ (−∞, 0]`: `𝐒_y` is meromorphic in `(a, κ, x)` on `ℂ × ℂ × (ℂ \ (−∞, 0])` with poles at
most at `κ ∈ P = {(m + ½)x + n + ½ : m, n ≥ 0}`.

Scope: for `x` in the cut plane every `κ` has a line admissible for some strip `k ≥ 0`; Lemma L
(iii), (iv) holds there (`J_k − J_{k′}` is `2πi` times the residues between the lines, `J_k` the
line integral `n39_J` with `1/Φ_b` on the cut plane); `𝒥` (`n39_cJ`) is
`ν·J_k(a₁/b) + Σ_{0≤n<k} t_n` off `P` for every such line; for `Im x > 0` the matrix `n39_Sy` (with
`I` = `n33_FI` of Proposition E of v30) is `n37_Sy`, the matrix of (i), (ii); every entry of `𝐒_y`
and of `W = R·𝐒_y` satisfies `n39_Mer`: holomorphic in `(x, a, c₀)` off `P`, and near every point a
holomorphic multiplier, nonzero off `P`, makes it holomorphic (local meromorphy with poles at most
on `P`). That the points of `P` are actual poles is not claimed. `κ` enters as `c₀ = κ − x/2`.
[formalises: v35 Proposition M (iii)] -/
theorem n39_propM_iii :
    (∀ x c₀ : ℂ, x ∈ slitPlane → ∃ k : ℤ, 0 ≤ k ∧ ∃ δ h₀ : ℝ, n34_l_adm x c₀ k δ h₀) ∧
    (∀ (x c₀ v : ℂ) (k k' : ℤ) (δ h δ' h' : ℝ), x ∈ slitPlane → n34_l_adm x c₀ k δ h →
      n34_l_adm x c₀ k' δ' h' →
      n39_J δ h x c₀ v - n39_J δ' h' x c₀ v = n39_Sb (n39_F x c₀ v) k k') ∧
    (∀ (x a c₀ : ℂ) (k : ℤ) (δ h₀ : ℝ), x ∈ slitPlane → 0 ≤ k → n34_l_adm x c₀ k δ h₀ →
      c₀ + x / 2 ∉ n34_mc_P x →
      n39_cJ x a c₀ = n39_nu x a c₀ * n39_J δ h₀ x c₀ ((a - c₀) / z9_b x) +
        n34_mc_tsum x a c₀ k) ∧
    (∀ (x : ℂ) (δ : ℝ), 0 < x.im → 0 < δ → δ < π / 2 - arg (z9_b x) → ∀ a c₀ : ℂ,
      c₀ + x / 2 ∉ n34_mc_P x → n39_Sy x a c₀ = n37_Sy x δ a c₀) ∧
    (∀ i j : Fin 3, n39_Mer (fun q ↦ n39_Sy q.1 q.2.1 q.2.2 i j) ∧
      n39_Mer (fun q ↦ (n37_R q.1 q.2.1 q.2.2 * n39_Sy q.1 q.2.1 q.2.2) i j)) :=
  ⟨fun _ c₀ hx ↦ n39_chart hx c₀, fun _ _ v _ _ _ _ _ _ hx h1 h2 ↦ n39_J_sub hx v h1 h2,
    fun _ _ c₀ _ _ _ hx hk ha hP ↦ n39_cJ_eq hx hk ha ((n39_P_iff hx c₀).2 hP),
    fun _ _ hx hδ hδ' a c₀ hP ↦ n39_Sy_upper hx hδ hδ' a c₀ hP,
    fun i j ↦ ⟨n39_Sy_mer i j, n39_W_mer i j⟩⟩

/-- **Proposition M of v35** (meromorphic continuation), all three parts.

Scope: (i), (ii) as in `MockTheta.N37.n37_propM_i_ii` (for `Im x > 0`, a line `e^{−iδ}ℝ` with
`0 < δ < π/2 − arg b` for `I`, `κ ∉ P` in (ii)); (iii) as in `n39_propM_iii` (cut plane, poles at
most on `P` in the sense of `n39_Mer`). `κ` enters as `c₀ = κ − x/2`.
[formalises: v35 Proposition M] -/
theorem n39_propM :
    (∀ (x : ℂ) (δ : ℝ), 0 < x.im → 0 < δ → δ < π / 2 - arg (z9_b x) →
    ((∀ (a c₀ : ℂ) (k : ℤ) (δ h₀ : ℝ), n34_l_adm x c₀ k δ h₀ → c₀ + x / 2 ∉ n34_mc_P x →
      n34_mc_cJ x a c₀ = n34_l_nu x a c₀ * n33_m_Jup x c₀ δ h₀ ((a - c₀) / z9_b x) +
        n34_mc_tsum x a c₀ k) ∧
    (∀ (a c₀ : ℂ) (δ h₀ : ℝ), n28_adm x c₀ δ h₀ → c₀ + x / 2 ∉ n34_mc_P x →
      n34_mc_cJ x a c₀ = n34_l_nu x a c₀ * n33_m_Jup x c₀ δ h₀ ((a - c₀) / z9_b x)) ∧
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n34_mc_cJ x p.1 p.2) {p | p.2 + x / 2 ∉ n34_mc_P x} ∧
    (∃ H : ℂ × ℂ → ℂ, Differentiable ℂ H ∧ ∀ a c₀ : ℂ, c₀ + x / 2 ∉ n34_mc_P x →
      H (a, c₀) = qPochhammerInf (cexp (-(π * I / x)) * cexp (2 * π * I * c₀ / x)) (z9_Qt x) *
        n34_mc_cJ x a c₀) ∧
    Differentiable ℂ (fun c₀ ↦
      qPochhammerInf (cexp (-(π * I / x)) * cexp (2 * π * I * c₀ / x)) (z9_Qt x)) ∧
    (∀ c₀ : ℂ, ∀ᶠ c in 𝓝[≠] c₀,
      qPochhammerInf (cexp (-(π * I / x)) * cexp (2 * π * I * c / x)) (z9_Qt x) ≠ 0)) ∧
    (∀ i j : Fin 3, n37_Mer x (fun p ↦ n37_Sy x δ p.1 p.2 i j) ∧
      n37_Mer x (fun p ↦ (n37_R x p.1 p.2 * n37_Sy x δ p.1 p.2) i j)) ∧
    (∀ a c₀ : ℂ, c₀ + x / 2 ∉ n34_mc_P x →
      n37_K x a c₀ * n37_frame (-1 / x) (n37_Sa x a) (n37_Sc x c₀) *
        (n37_R x a c₀ * n37_Sy x δ a c₀) = n37_Del x a c₀ * n37_frame x a c₀)) ∧
    (∀ x c₀ : ℂ, x ∈ slitPlane → ∃ k : ℤ, 0 ≤ k ∧ ∃ δ h₀ : ℝ, n34_l_adm x c₀ k δ h₀) ∧
    (∀ (x c₀ v : ℂ) (k k' : ℤ) (δ h δ' h' : ℝ), x ∈ slitPlane → n34_l_adm x c₀ k δ h →
      n34_l_adm x c₀ k' δ' h' →
      n39_J δ h x c₀ v - n39_J δ' h' x c₀ v = n39_Sb (n39_F x c₀ v) k k') ∧
    (∀ (x a c₀ : ℂ) (k : ℤ) (δ h₀ : ℝ), x ∈ slitPlane → 0 ≤ k → n34_l_adm x c₀ k δ h₀ →
      c₀ + x / 2 ∉ n34_mc_P x →
      n39_cJ x a c₀ = n39_nu x a c₀ * n39_J δ h₀ x c₀ ((a - c₀) / z9_b x) +
        n34_mc_tsum x a c₀ k) ∧
    (∀ (x : ℂ) (δ : ℝ), 0 < x.im → 0 < δ → δ < π / 2 - arg (z9_b x) → ∀ a c₀ : ℂ,
      c₀ + x / 2 ∉ n34_mc_P x → n39_Sy x a c₀ = n37_Sy x δ a c₀) ∧
    (∀ i j : Fin 3, n39_Mer (fun q ↦ n39_Sy q.1 q.2.1 q.2.2 i j) ∧
      n39_Mer (fun q ↦ (n37_R q.1 q.2.1 q.2.2 * n39_Sy q.1 q.2.1 q.2.2) i j)) :=
  ⟨fun _ _ hx hδ hδ' ↦ n37_propM_i_ii hx hδ hδ', n39_propM_iii⟩

end MockTheta.N39
