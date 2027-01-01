module

public import MockTheta.N29Glue
public import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic

/-!
# The inversion relation of `Ψ` at every pair of good points (for v35 Lemma E′)

`n29_Psi_inversion` proves `Ψ(y)Ψ(−y) = Ψ(0)²e^{−πiy²}` on the lines `e^{−iδ}ℝ` through `0`.
Here it is proved at every `y` such that neither `y` nor `−y` is a pole of `Ψ`
(`n33_m_Psi_inversion`), for every `x` with `Re x > 0`. The numerator `N(y)` of `Φ_b` vanishes
only on a countable set (`n33_m_N_zero_countable`), so the relation `n29_inv_alg` holds on a
dense set of points `(x′, y′)` near `(x, y)` with `Im x′ > 0` (or at `x′ = x` with the modulus
`1/x` if `Im x < 0`), and both sides are continuous at `(x, y)`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N33

open MockTheta.Z9 MockTheta.N29 QSeries.Analytic

/-- For `Im X > 0` the zeros of `N(y) = (−e^{πiX}e^{2πby}; e^{2πiX})_∞` form a countable set. -/
theorem n33_m_N_zero_countable {X : ℂ} (hX : 0 < X.im) : {y : ℂ | z9_N X y = 0}.Countable := by
  have hq := z9_norm_Q_lt_one hX
  set u := 2 * π * z9_b X with hu
  have hu0 : u ≠ 0 := by
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [hu, hpi, z9_b_ne_zero hX]
  refine (countable_range fun p : ℕ × ℤ ↦
    (log (-(cexp (π * I * X) * z9_Q X ^ p.1))⁻¹ + p.2 * (2 * π * I)) / u).mono ?_
  intro y hy
  rw [mem_ofPred_eq, z9_N, qPochhammerInf_eq_zero_iff _ hq] at hy
  obtain ⟨i, hi⟩ := hy
  have hC : -(cexp (π * I * X) * z9_Q X ^ i) ≠ 0 :=
    neg_ne_zero.2 (mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero _ (z9_Q_ne_zero X)))
  have he : cexp (u * y) = cexp (log (-(cexp (π * I * X) * z9_Q X ^ i))⁻¹) := by
    rw [exp_log (inv_ne_zero hC)]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [z9_aN] at hi
    rw [← hi, hu]; ring_nf
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 he
  refine ⟨(i, k), ?_⟩
  simp only
  rw [← hk, mul_div_cancel_left₀ _ hu0]

/-- For `Im X > 0`, `N(y) ≠ 0` and `N(−y) ≠ 0` for all `y` outside a countable set. -/
lemma n33_m_N_pm_countable {X : ℂ} (hX : 0 < X.im) :
    {y : ℂ | z9_N X y = 0 ∨ z9_N X (-y) = 0}.Countable := by
  have h1 := n33_m_N_zero_countable hX
  have h2 : {y : ℂ | z9_N X (-y) = 0}.Countable := by
    have : {y : ℂ | z9_N X (-y) = 0} = (fun y ↦ -y) '' {y : ℂ | z9_N X y = 0} := by
      ext y; simp only [mem_ofPred_eq, mem_image]
      exact ⟨fun h ↦ ⟨-y, h, neg_neg y⟩, fun ⟨z, hz, e⟩ ↦ by rw [← e, neg_neg]; exact hz⟩
    rw [this]; exact h1.image _
  exact (h1.union h2).mono fun y hy ↦ hy

/-- `Re b > 0` for `Re x > 0`. -/
lemma n33_m_b_re_pos {x : ℂ} (hx : 0 < x.re) : 0 < (z9_b x).re := by
  have hx0 := n29_ne_zero_of_re hx
  have harg : |arg x| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hx)
  obtain ⟨h1, h2⟩ := abs_lt.1 harg
  have e : z9_b x = cexp (log x * (1 / 2)) := by
    rw [z9_b, Complex.sqrt, cpow_def_of_ne_zero hx0]; norm_num
  rw [e, exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
  · simp only [mul_im, log_re, log_im, one_div, inv_re, inv_im]; norm_num; linarith
  · simp only [mul_im, log_re, log_im, one_div, inv_re, inv_im]; norm_num; linarith

/-- `0` is not a pole of `Ψ`. -/
lemma n33_m_good_zero {x : ℂ} (hx : 0 < x.re) : n29_good x 0 := by
  intro m n h
  have hb := n33_m_b_re_pos hx
  have hb0 := n29_b_ne hx
  have hre : 0 < ((z9_b x)⁻¹).re := by
    rw [inv_re]; exact div_pos hb (normSq_pos.2 hb0)
  have h' : ((m + 1 / 2) / z9_b x + (n + 1 / 2) * z9_b x : ℂ) = 0 := by
    have := congrArg (fun z ↦ -z / I) h
    simp only [neg_zero, zero_div, neg_neg] at this
    rw [this, mul_div_cancel_left₀ _ I_ne_zero]
  have h'' : ((m + 1 / 2 : ℝ) : ℂ) * (z9_b x)⁻¹ + ((n + 1 / 2 : ℝ) : ℂ) * z9_b x = 0 := by
    rw [← h']; push_cast; ring
  have := congrArg Complex.re h''
  rw [add_re, re_ofReal_mul, re_ofReal_mul, zero_re] at this
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith [mul_pos (by linarith : (0 : ℝ) < m + 1 / 2) hre,
    mul_pos (by linarith : (0 : ℝ) < n + 1 / 2) hb]

/-- Two functions continuous at `p` that agree frequently near `p` agree at `p`. -/
lemma n33_m_eq_of_frequently {f g : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (hf : ContinuousAt f p)
    (hg : ContinuousAt g p) (h : ∃ᶠ q in 𝓝 p, f q = g q) : f p = g p := by
  have hne : (𝓝 p ⊓ 𝓟 {q : ℂ × ℂ | f q = g q}).NeBot := frequently_iff_neBot.1 h
  have h1 : Tendsto f (𝓝 p ⊓ 𝓟 {q : ℂ × ℂ | f q = g q}) (𝓝 (f p)) :=
    hf.tendsto.mono_left inf_le_left
  have h2 : Tendsto g (𝓝 p ⊓ 𝓟 {q : ℂ × ℂ | f q = g q}) (𝓝 (g p)) :=
    hg.tendsto.mono_left inf_le_left
  exact tendsto_nhds_unique h1
    (h2.congr' (eventually_inf_principal.2 (Eventually.of_forall fun q hq ↦ hq.symm)))

/-- **The inversion relation of `Ψ` at every good pair**: if neither `y` nor `−y` is a pole of
`Ψ`, then `Ψ(y)Ψ(−y) = Ψ(0)²e^{−πiy²}`, for every `x` with `Re x > 0` and
`0 < c < min(1, Re(1/x))`. -/
theorem n33_m_Psi_inversion {x y : ℂ} {c : ℝ} (hx : 0 < x.re) (hc : 0 < c) (hc1 : c < 1)
    (hcx : c < (x⁻¹).re) (hg : n29_good x y) (hg' : n29_good x (-y)) :
    n29_Psi x c y * n29_Psi x c (-y) = n29_Psi x c 0 ^ 2 * cexp (-(π * I * y ^ 2)) := by
  have hx0 := n29_ne_zero_of_re hx
  have hf : ContinuousAt (fun p : ℂ × ℂ ↦ n29_Psi p.1 c p.2 * n29_Psi p.1 c (-p.2)) (x, y) := by
    have h1 := n29_continuousAt_Psi hx hc hc1 hcx hg
    have h2 := (n29_continuousAt_Psi hx hc hc1 hcx hg').comp (x := (x, y))
      (f := fun p : ℂ × ℂ ↦ (p.1, -p.2)) (by fun_prop)
    exact h1.mul h2
  have hg0 : ContinuousAt (fun p : ℂ × ℂ ↦ n29_Psi p.1 c 0 ^ 2 * cexp (-(π * I * p.2 ^ 2)))
      (x, y) := by
    have h0 := (n29_continuousAt_Psi hx hc hc1 hcx (n33_m_good_zero hx)).comp (x := (x, y))
      (f := fun p : ℂ × ℂ ↦ (p.1, (0 : ℂ))) (by fun_prop)
    exact (h0.pow 2).mul (by fun_prop)
  refine n33_m_eq_of_frequently hf hg0 ?_
  rw [frequently_iff]
  intro U hU
  have hE : {q : ℂ × ℂ | 0 < q.1.re ∧ c < (q.1⁻¹).re} ∈ 𝓝 (x, y) := by
    have h1 : ∀ᶠ q : ℂ × ℂ in 𝓝 (x, y), 0 < q.1.re :=
      continuousAt_const.eventually_lt (continuous_re.comp continuous_fst).continuousAt hx
    have h2 : ∀ᶠ q : ℂ × ℂ in 𝓝 (x, y), c < (q.1⁻¹).re :=
      continuousAt_const.eventually_lt (continuous_re.continuousAt.comp
        ((continuousAt_inv₀ hx0).comp continuous_fst.continuousAt)) hcx
    filter_upwards [h1, h2] with q hq1 hq2 using ⟨hq1, hq2⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hU hE)
  -- a modulus `x′` near `x` and a modulus `X`, `Im X > 0`, with `Ψ(x′) = 1/Φ` at `X`
  obtain ⟨x', X, hxx, hX, hglue⟩ : ∃ x' X : ℂ, dist x' x < ε ∧ 0 < X.im ∧
      (0 < x'.re → c < (x'⁻¹).re →
        ∀ z, z9_N X z ≠ 0 → (z9_Phi X z)⁻¹ = n29_Psi x' c z) := by
    rcases lt_or_ge x.im 0 with hi | hi
    · refine ⟨x, x⁻¹, by simpa using hε, ?_, fun h1 h2 z hz ↦ n29_inv_Phi_lower hi h1 hc hc1 h2 hz⟩
      rw [inv_im]; exact div_pos (by linarith) (normSq_pos.2 hx0)
    · refine ⟨x + (ε / 2 : ℝ) * I, x + (ε / 2 : ℝ) * I, ?_, ?_,
        fun h1 h2 z hz ↦ n29_inv_Phi_upper ?_ h1 hc hc1 h2 hz⟩
      · rw [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
          Real.norm_of_nonneg (by positivity)]; linarith
      · simp; linarith
      · simp; linarith
  obtain ⟨y', hy', hgood⟩ : ∃ y' ∈ ball y ε, y' ∈ {y : ℂ | z9_N X y = 0 ∨ z9_N X (-y) = 0}ᶜ :=
    ((n33_m_N_pm_countable hX).dense_compl ℂ).inter_open_nonempty _ isOpen_ball
      ⟨y, mem_ball_self hε⟩
  simp only [mem_compl_iff, mem_ofPred_eq, not_or] at hgood
  have hq : (x', y') ∈ ball (x, y) ε := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨hxx, mem_ball.1 hy'⟩
  obtain ⟨hqU, hq1, hq2⟩ := hball hq
  refine ⟨(x', y'), hqU, ?_⟩
  have hgl := hglue hq1 hq2
  exact n29_inv_alg hX (hgl _ hgood.1).symm (hgl _ hgood.2).symm
    (hgl 0 (n29_N_zero_ne hX)).symm hgood.1 hgood.2

end MockTheta.N33
