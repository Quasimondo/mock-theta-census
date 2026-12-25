module

public import MockTheta.N33MLine
public import MockTheta.N33EBound
public import QSeries.Analytic.QPochhammerJoint
import Mathlib.Tactic

/-!
# `1/Φ_b` on the whole cut plane, continuous at every point that is not a pole

For `Im X > 0` the product formula gives `1/Φ_b = D/N`, `N(y) = (−Q^{1/2}e^{2πby}; Q)_∞`,
`D(y) = (−Q̃^{1/2}e^{2πy/b}; Q̃)_∞`. At the points `y = i[(m + ½)/b − (n + ½)b]`, `m, n ≥ 0`, both
`N` and `D` vanish; these are neither zeros nor poles of `Φ_b`. There the inversion relation
`N(y)N(−y) = K₀e^{πiy²}D(y)D(−y)` gives the value: `D(−y) ≠ 0` (`n34_e_D_neg_ne`).

* `n34_e_R X y`: `D(y)/N(y)` if `N(y) ≠ 0`, else `N(−y)/(K₀e^{πiy²}D(−y))`;
* `n34_e_iPhi x y`: `1/Φ_b(y)` for `x ∈ ℂ \ (−∞, 0]`: `n34_e_R x` for `Im x > 0`, `n34_e_R x⁻¹`
  for `Im x < 0` (`Φ_b = Φ_{1/b}`), and `Ψ = n29_Psi x (n29_c x)` (Faddeev's integral) for
  `x > 0`;
* `n34_e_iPhi_upper`: `n34_e_iPhi x y = 1/Φ_b(y)` (product formula) wherever `N(y) ≠ 0`;
* `n34_e_iPhi_eq_Psi`: `n34_e_iPhi x y = Ψ(y)` for `Re x > 0` at every `y` that is not a pole,
  for every admissible contour height `c`;
* `n34_e_continuousAt_iPhi`: `(x, y) ↦ n34_e_iPhi x y` is continuous at every `(x, y)` with
  `x ∈ ℂ \ (−∞, 0]` and `y` not a zero `−i((m + ½)/b + (n + ½)b)` of `Φ_b` (`n29_good x y`);
* `n34_e_good_eventually`: `n29_good` is an open condition.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N34

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 QSeries.Analytic

/-! ### Definitions -/

/-- `1/Φ_b(y)` at a modulus `X`, `Im X > 0`: `D(y)/N(y)`, and at the zeros of `N` the value
`N(−y)/(K₀e^{πiy²}D(−y))` given by the inversion relation. -/
def n34_e_R (X y : ℂ) : ℂ :=
  if z9_N X y = 0 then z9_N X (-y) / (z9_K0 X * cexp (π * I * y ^ 2) * z9_D X (-y))
  else z9_D X y / z9_N X y

/-- **`1/Φ_b` on the cut plane**: the product at the modulus `x` (`Im x > 0`), at the modulus
`1/x` (`Im x < 0`), and Faddeev's integral `Ψ` (`x > 0`). -/
def n34_e_iPhi (x y : ℂ) : ℂ :=
  if 0 < x.im then n34_e_R x y else if x.im < 0 then n34_e_R x⁻¹ y
  else n29_Psi x (n29_c x) y

variable {X x y : ℂ}

lemma n34_e_R_of_ne (h : z9_N X y ≠ 0) : n34_e_R X y = (z9_Phi X y)⁻¹ := by
  rw [n34_e_R, if_neg h, z9_Phi, inv_div]

/-- Where `D(−y) ≠ 0`, `n34_e_R` is given by the inversion relation. -/
lemma n34_e_R_inv (hX : 0 < X.im) (hD : z9_D X (-y) ≠ 0) :
    n34_e_R X y = z9_N X (-y) / (z9_K0 X * cexp (π * I * y ^ 2) * z9_D X (-y)) := by
  unfold n34_e_R
  split_ifs with h
  · rfl
  have hinv := z9_inversion hX y
  have hK := n33_K0_ne hX
  rw [div_eq_div_iff h (mul_ne_zero (mul_ne_zero hK (Complex.exp_ne_zero _)) hD)]
  linear_combination -hinv

lemma n34_e_iPhi_upper (hx : 0 < x.im) (h : z9_N x y ≠ 0) :
    n34_e_iPhi x y = (z9_Phi x y)⁻¹ := by
  rw [n34_e_iPhi, if_pos hx, n34_e_R_of_ne h]

lemma n34_e_iPhi_lower (hx : x.im < 0) (h : z9_N x⁻¹ y ≠ 0) :
    n34_e_iPhi x y = (z9_Phi x⁻¹ y)⁻¹ := by
  rw [n34_e_iPhi, if_neg (by linarith), if_pos hx, n34_e_R_of_ne h]

/-! ### Zeros -/

lemma n34_e_exp_eq_one {z : ℂ} (h : cexp z = 1) : ∃ k : ℤ, z = 2 * π * I * k := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
  exact ⟨k, by rw [hk]; ring⟩

/-- If `N(y) = 0` and `D(−y) = 0` then `y` is a zero of `Φ_b`. -/
lemma n34_e_N_D_bad (hX : 0 < X.im) (hN : z9_N X y = 0) (hD : z9_D X (-y) = 0) :
    ¬ n29_good X y := by
  have hb := z9_b_ne_zero hX
  have hb2 := z9_b_sq hX
  have hX0 := z9_ne_zero hX
  rw [z9_N, qPochhammerInf_eq_zero_iff _ (z9_norm_Q_lt_one hX)] at hN
  rw [z9_D, qPochhammerInf_eq_zero_iff _ (z9_norm_Qt_lt_one hX)] at hD
  obtain ⟨i, hi⟩ := hN
  obtain ⟨j, hj⟩ := hD
  have e1 : z9_aN X y * z9_Q X ^ i =
      cexp (π * I + π * I * X + 2 * π * z9_b X * y + i * (2 * π * I * X)) := by
    rw [z9_aN, z9_Q, ← Complex.exp_nat_mul, Complex.exp_add, Complex.exp_add,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have e2 : z9_aD X (-y) * z9_Qt X ^ j =
      cexp (π * I + -(π * I / X) + 2 * π * (-y) / z9_b X + j * (-(2 * π * I / X))) := by
    rw [z9_aD, z9_Qt, ← Complex.exp_nat_mul, Complex.exp_add, Complex.exp_add,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  rw [e1] at hi
  rw [e2] at hj
  obtain ⟨k, hk⟩ := n34_e_exp_eq_one hi
  obtain ⟨l, hl⟩ := n34_e_exp_eq_one hj
  -- eliminate `y`: `(k + j) + X(l − i − 1) = 0`
  have key : ((k + j : ℤ) : ℂ) + X * ((l - i - 1 : ℤ) : ℂ) = 0 := by
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h1 : 2 * π * z9_b X * y = 2 * π * I * k - π * I - π * I * X - i * (2 * π * I * X) := by
      linear_combination hk
    have h2 : 2 * π * y / z9_b X =
        -(2 * π * I * l) + π * I - π * I / X - j * (2 * π * I / X) := by
      linear_combination -hl
    have h3 : 2 * π * y / z9_b X * X = 2 * π * z9_b X * y := by
      rw [div_mul_eq_mul_div, div_eq_iff hb]; linear_combination (-(2 * π * y)) * hb2
    rw [h2, h1] at h3
    push_cast
    have hI : (2 * π * I : ℂ) ≠ 0 := by simp [hpi, I_ne_zero]
    apply mul_left_cancel₀ hI
    field_simp at h3 ⊢
    linear_combination (-1 / 2 : ℂ) * h3
  have him := congrArg Complex.im key
  simp only [add_im, intCast_im, mul_im, intCast_re, zero_add, mul_zero, zero_im] at him
  have hB : ((l - i - 1 : ℤ) : ℝ) = 0 := by
    rcases mul_eq_zero.1 him with h | h
    · linarith
    · exact h
  have hB' : l - i - 1 = 0 := by exact_mod_cast hB
  rw [hB'] at key
  have hA : k + j = 0 := by
    have := congrArg Complex.re key
    simp at this
    exact_mod_cast this
  intro hg
  apply hg j i
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hk' : (k : ℂ) = -j := by
    have : (k : ℤ) = -j := by omega
    exact_mod_cast this
  have h1 : 2 * π * z9_b X * y = 2 * π * I * k - π * I - π * I * X - i * (2 * π * I * X) := by
    linear_combination hk
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hb)
  have e : 2 * π * z9_b X * (-(I * ((j + 1 / 2) / z9_b X + (i + 1 / 2) * z9_b X))) =
      -(2 * π * I * (j + 1 / 2)) - 2 * π * I * (i + 1 / 2) * z9_b X ^ 2 := by
    field_simp; ring
  rw [e, h1, hk']
  linear_combination (2 * π * I * (i + 1 / 2)) * hb2

/-- At a zero `y` of `N` that is not a zero of `Φ_b`, `D(−y) ≠ 0`. -/
lemma n34_e_D_neg_ne (hX : 0 < X.im) (hN : z9_N X y = 0) (hg : n29_good X y) :
    z9_D X (-y) ≠ 0 := fun hD ↦ n34_e_N_D_bad hX hN hD hg

/-! ### Joint continuity of the products -/

lemma n34_e_continuousAt_b {X : ℂ} (hX : X ∈ slitPlane) {α : Type*} [TopologicalSpace α]
    {f : α → ℂ} {a : α} (hf : ContinuousAt f a) (ha : f a = X) :
    ContinuousAt (fun p ↦ z9_b (f p)) a := by
  subst ha; exact (n33_differentiableAt_b hX).continuousAt.comp hf

lemma n34_e_continuousAt_N (hX : 0 < X.im) (y : ℂ) :
    ContinuousAt (fun p : ℂ × ℂ ↦ z9_N p.1 p.2) (X, y) := by
  have hb := n34_e_continuousAt_b (n33_upper_slit hX) (f := fun p : ℂ × ℂ ↦ p.1)
    (a := (X, y)) continuous_fst.continuousAt rfl
  unfold z9_N z9_aN z9_Q
  refine continuousAt_qPochhammerInf_comp ?_ (by fun_prop) (by
    simpa [z9_Q] using z9_norm_Q_lt_one hX)
  exact (by fun_prop : ContinuousAt (fun p : ℂ × ℂ ↦ -cexp (π * I * p.1)) (X, y)).mul
    (((continuousAt_const.mul hb).mul continuous_snd.continuousAt).cexp)

lemma n34_e_continuousAt_D (hX : 0 < X.im) (y : ℂ) :
    ContinuousAt (fun p : ℂ × ℂ ↦ z9_D p.1 p.2) (X, y) := by
  have hb := n34_e_continuousAt_b (n33_upper_slit hX) (f := fun p : ℂ × ℂ ↦ p.1)
    (a := (X, y)) continuous_fst.continuousAt rfl
  have hX0 := z9_ne_zero hX
  have hb0 := z9_b_ne_zero hX
  have hinv : ContinuousAt (fun p : ℂ × ℂ ↦ p.1⁻¹) (X, y) :=
    (continuousAt_inv₀ hX0).comp continuous_fst.continuousAt
  unfold z9_D z9_aD z9_Qt
  simp only [div_eq_mul_inv]
  refine continuousAt_qPochhammerInf_comp ?_ ?_ ?_
  · exact ((continuousAt_const.mul hinv).neg.cexp).neg.mul
      (((continuousAt_const.mul continuous_snd.continuousAt).mul (hb.inv₀ hb0)).cexp)
  · exact (continuousAt_const.mul hinv).neg.cexp
  · simpa [z9_Qt, div_eq_mul_inv] using z9_norm_Qt_lt_one hX

lemma n34_e_continuousAt_neg {f : ℂ × ℂ → ℂ} {X y : ℂ} (h : ContinuousAt f (X, -y)) :
    ContinuousAt (fun p : ℂ × ℂ ↦ f (p.1, -p.2)) (X, y) :=
  h.comp (f := fun p : ℂ × ℂ ↦ (p.1, -p.2)) (by fun_prop)

lemma n34_e_continuousAt_K0 (hX : 0 < X.im) (y : ℂ) :
    ContinuousAt (fun p : ℂ × ℂ ↦ z9_K0 p.1) (X, y) :=
  ContinuousAt.comp (g := z9_K0) (f := fun p : ℂ × ℂ ↦ p.1) (x := (X, y))
    (n33_differentiableAt_K0 hX).continuousAt continuous_fst.continuousAt

/-- `n34_e_R` is jointly continuous at every `(X, y)`, `Im X > 0`, with `y` not a zero of
`Φ_b`. -/
theorem n34_e_continuousAt_R (hX : 0 < X.im) (hg : n29_good X y) :
    ContinuousAt (fun p : ℂ × ℂ ↦ n34_e_R p.1 p.2) (X, y) := by
  have hN := n34_e_continuousAt_N hX y
  have hD := n34_e_continuousAt_D hX y
  have hup : ∀ᶠ p : ℂ × ℂ in 𝓝 (X, y), 0 < p.1.im :=
    continuousAt_const.eventually_lt (continuous_im.comp continuous_fst).continuousAt hX
  by_cases h0 : z9_N X y = 0
  · have hD' := n34_e_D_neg_ne hX h0 hg
    have hDm : ContinuousAt (fun p : ℂ × ℂ ↦ z9_D p.1 (-p.2)) (X, y) :=
      n34_e_continuousAt_neg (f := fun p : ℂ × ℂ ↦ z9_D p.1 p.2) (n34_e_continuousAt_D hX (-y))
    have hNm : ContinuousAt (fun p : ℂ × ℂ ↦ z9_N p.1 (-p.2)) (X, y) :=
      n34_e_continuousAt_neg (f := fun p : ℂ × ℂ ↦ z9_N p.1 p.2) (n34_e_continuousAt_N hX (-y))
    have hev : ∀ᶠ p : ℂ × ℂ in 𝓝 (X, y), z9_D p.1 (-p.2) ≠ 0 := hDm.eventually_ne hD'
    have hc : ContinuousAt (fun p : ℂ × ℂ ↦
        z9_N p.1 (-p.2) / (z9_K0 p.1 * cexp (π * I * p.2 ^ 2) * z9_D p.1 (-p.2))) (X, y) :=
      hNm.div (((n34_e_continuousAt_K0 hX y).mul (by fun_prop)).mul hDm)
        (mul_ne_zero (mul_ne_zero (n33_K0_ne hX) (Complex.exp_ne_zero _)) hD')
    refine hc.congr ?_
    filter_upwards [hev, hup] with p h1 h2
    exact (n34_e_R_inv h2 h1).symm
  · have hev : ∀ᶠ p : ℂ × ℂ in 𝓝 (X, y), z9_N p.1 p.2 ≠ 0 := hN.eventually_ne h0
    refine (hD.div hN h0).congr ?_
    filter_upwards [hev] with p hp
    simp only [Pi.div_apply]
    rw [n34_e_R, if_neg hp]

/-! ### `n29_good` -/

lemma n34_e_good_inv (hx : x ∈ slitPlane) : n29_good x y ↔ n29_good x⁻¹ y := by
  unfold n29_good
  rw [n33_b_inv hx]
  constructor
  · intro h m n e
    exact h n m (by rw [e, div_inv_eq_mul, ← div_eq_mul_inv]; ring)
  · intro h m n e
    exact h n m (by rw [e, div_inv_eq_mul, ← div_eq_mul_inv]; ring)

/-- `n29_good` is an open condition on `slitPlane × ℂ`. -/
theorem n34_e_good_eventually (hx : x ∈ slitPlane) (hg : n29_good x y) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (x, y), n29_good p.1 p.2 := by
  have hb0 := n33_b_ne hx
  have hbre := n33_b_re_pos hx
  have hbire : 0 < ((z9_b x)⁻¹).re := by
    rw [inv_re]; exact div_pos hbre (normSq_pos.2 hb0)
  set γ := min (z9_b x).re ((z9_b x)⁻¹).re / 2
  have hγ : 0 < γ := by positivity
  have hγ1 : γ < (z9_b x).re := by
    have := min_le_left (z9_b x).re ((z9_b x)⁻¹).re; simp only [γ]; linarith
  have hγ2 : γ < ((z9_b x)⁻¹).re := by
    have := min_le_right (z9_b x).re ((z9_b x)⁻¹).re; simp only [γ]; linarith
  have hb := n34_e_continuousAt_b hx (f := fun p : ℂ × ℂ ↦ p.1) (a := (x, y))
    continuous_fst.continuousAt rfl
  have ev1 : ∀ᶠ p : ℂ × ℂ in 𝓝 (x, y), γ < (z9_b p.1).re :=
    (continuous_re.continuousAt.comp hb).eventually (lt_mem_nhds hγ1)
  have ev2 : ∀ᶠ p : ℂ × ℂ in 𝓝 (x, y), γ < ((z9_b p.1)⁻¹).re :=
    (continuous_re.continuousAt.comp (hb.inv₀ hb0)).eventually (lt_mem_nhds hγ2)
  have ev3 : ∀ᶠ p : ℂ × ℂ in 𝓝 (x, y), ‖p.2‖ < ‖y‖ + 1 :=
    (continuous_norm.continuousAt.comp continuous_snd.continuousAt).eventually
      (gt_mem_nhds (by simp))
  set N₀ := ⌈(‖y‖ + 1) / γ⌉₊
  have ev4 : ∀ᶠ p : ℂ × ℂ in 𝓝 (x, y), ∀ mn ∈ Finset.range N₀ ×ˢ Finset.range N₀,
      p.2 ≠ -(I * ((mn.1 + 1 / 2) / z9_b p.1 + (mn.2 + 1 / 2) * z9_b p.1)) := by
    refine (Finset.eventually_all _).2 fun mn _ ↦ ?_
    have hc : ContinuousAt (fun p : ℂ × ℂ ↦
        p.2 - -(I * ((mn.1 + 1 / 2) / z9_b p.1 + (mn.2 + 1 / 2) * z9_b p.1))) (x, y) :=
      continuous_snd.continuousAt.sub (((continuousAt_const.div hb hb0).add
        (continuousAt_const.mul hb)).const_mul I).neg
    filter_upwards [hc.eventually_ne (sub_ne_zero.2 (hg mn.1 mn.2))] with p hp
    exact sub_ne_zero.1 hp
  filter_upwards [ev1, ev2, ev3, ev4] with p h1 h2 h3 h4
  intro m n e
  by_cases hmn : m < N₀ ∧ n < N₀
  · exact h4 (m, n) (Finset.mem_product.2 ⟨Finset.mem_range.2 hmn.1,
      Finset.mem_range.2 hmn.2⟩) e
  · -- the pole is too far away
    have hN : (N₀ : ℝ) ≤ m + n + 1 := by
      rcases not_and_or.1 hmn with h | h
      · push Not at h
        have : (N₀ : ℝ) ≤ m := by exact_mod_cast h
        linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      · push Not at h
        have : (N₀ : ℝ) ≤ n := by exact_mod_cast h
        linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    have hN0 : (‖y‖ + 1) / γ ≤ N₀ := Nat.le_ceil _
    have hre : ((m + 1 / 2 : ℂ) / z9_b p.1 + (n + 1 / 2) * z9_b p.1).re =
        (m + 1 / 2) * ((z9_b p.1)⁻¹).re + (n + 1 / 2) * (z9_b p.1).re := by
      rw [div_eq_mul_inv]
      simp [add_re, mul_re]
    have hnorm : ‖p.2‖ = ‖((m + 1 / 2 : ℂ) / z9_b p.1 + (n + 1 / 2) * z9_b p.1)‖ := by
      rw [e, norm_neg, norm_mul, norm_I, one_mul]
    have hle := re_le_norm ((m + 1 / 2 : ℂ) / z9_b p.1 + (n + 1 / 2) * z9_b p.1)
    rw [hre, ← hnorm] at hle
    have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
    have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have k1 : (m + 1 / 2) * γ ≤ (m + 1 / 2) * ((z9_b p.1)⁻¹).re :=
      mul_le_mul_of_nonneg_left h2.le (by linarith)
    have k2 : (n + 1 / 2) * γ ≤ (n + 1 / 2) * (z9_b p.1).re :=
      mul_le_mul_of_nonneg_left h1.le (by linarith)
    have k3 : ‖y‖ + 1 ≤ N₀ * γ := by rwa [div_le_iff₀ hγ] at hN0
    have k4 : (N₀ : ℝ) * γ ≤ (m + n + 1) * γ := mul_le_mul_of_nonneg_right hN hγ.le
    nlinarith

/-! ### `n34_e_iPhi` and `Ψ` -/

/-- Two functions continuous at `y` that agree off a countable set agree at `y`. -/
lemma n34_e_eq_of_countable {f g : ℂ → ℂ} {S : Set ℂ} (hS : S.Countable)
    (hf : ContinuousAt f y) (hg : ContinuousAt g y) (h : ∀ z ∉ S, f z = g z) : f y = g y := by
  have hd : Dense Sᶜ := hS.dense_compl ℂ
  have hne : (𝓝[Sᶜ] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hd y)
  exact tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall
      (s := Sᶜ) fun z (hz : z ∈ Sᶜ) ↦ (h z hz).symm))

lemma n34_e_R_eq_Psi_upper {c : ℝ} (hxi : 0 < x.im) (hx : 0 < x.re) (hc : 0 < c)
    (hc1 : c < 1) (hcx : c < (x⁻¹).re) (hg : n29_good x y) : n34_e_R x y = n29_Psi x c y := by
  refine n34_e_eq_of_countable (n33_m_N_zero_countable hxi)
    ((n34_e_continuousAt_R hxi hg).comp (f := fun z ↦ (x, z)) (by fun_prop))
    ((n29_continuousAt_Psi hx hc hc1 hcx hg).comp (f := fun z ↦ (x, z)) (by fun_prop))
    fun z hz ↦ ?_
  have hz' : z9_N x z ≠ 0 := hz
  show n34_e_R x z = n29_Psi x c z
  rw [n34_e_R_of_ne hz', n29_inv_Phi_upper hxi hx hc hc1 hcx hz']

lemma n34_e_im_inv_pos (hxi : x.im < 0) : 0 < (x⁻¹).im := by
  rw [z9_im_inv]
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hxi; simp at hxi
  exact neg_pos.2 (div_neg_of_neg_of_pos hxi (normSq_pos.2 hx0))

lemma n34_e_R_eq_Psi_lower {c : ℝ} (hxi : x.im < 0) (hx : 0 < x.re) (hc : 0 < c)
    (hc1 : c < 1) (hcx : c < (x⁻¹).re) (hg : n29_good x y) :
    n34_e_R x⁻¹ y = n29_Psi x c y := by
  have hX := n34_e_im_inv_pos hxi
  have hg' := (n34_e_good_inv (n33_lower_slit hxi)).1 hg
  refine n34_e_eq_of_countable (n33_m_N_zero_countable hX)
    ((n34_e_continuousAt_R hX hg').comp (f := fun z ↦ (x⁻¹, z)) (by fun_prop))
    ((n29_continuousAt_Psi hx hc hc1 hcx hg).comp (f := fun z ↦ (x, z)) (by fun_prop))
    fun z hz ↦ ?_
  have hz' : z9_N x⁻¹ z ≠ 0 := hz
  show n34_e_R x⁻¹ z = n29_Psi x c z
  rw [n34_e_R_of_ne hz', n29_inv_Phi_lower hxi hx hc hc1 hcx hz']

lemma n34_e_inv_re_pos (hx : 0 < x.re) : 0 < (x⁻¹).re := by
  rw [inv_re]; exact div_pos hx (normSq_pos.2 (n29_ne_zero_of_re hx))

/-- `Ψ` does not depend on the contour height `c` at the points that are not poles. -/
theorem n34_e_Psi_indep {c c' : ℝ} (hx : 0 < x.re) (hc : 0 < c) (hc1 : c < 1)
    (hcx : c < (x⁻¹).re) (hc' : 0 < c') (hc1' : c' < 1) (hcx' : c' < (x⁻¹).re)
    (hg : n29_good x y) : n29_Psi x c y = n29_Psi x c' y := by
  rcases lt_or_ge x.im 0 with hxi | hxi
  · rw [← n34_e_R_eq_Psi_lower hxi hx hc hc1 hcx hg,
      n34_e_R_eq_Psi_lower hxi hx hc' hc1' hcx' hg]
  have hx0 := n29_ne_zero_of_re hx
  have hcA : ∀ d : ℝ, 0 < d → d < 1 → d < (x⁻¹).re →
      ContinuousAt (fun x' ↦ n29_Psi x' d y) x := fun d hd hd1 hdx ↦
    (n29_continuousAt_Psi hx hd hd1 hdx hg).comp (f := fun x' ↦ (x', y))
      (continuousAt_id.prodMk continuousAt_const)
  have hne : (𝓝[{z : ℂ | 0 < z.im}] x).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [closure_setOfPred_lt_im]; exact hxi
  have ev1 : ∀ᶠ x' in 𝓝 x, 0 < x'.re :=
    continuousAt_const.eventually_lt continuous_re.continuousAt hx
  have ev2 : ∀ᶠ x' in 𝓝 x, c < (x'⁻¹).re :=
    continuousAt_const.eventually_lt (continuous_re.continuousAt.comp (continuousAt_inv₀ hx0))
      hcx
  have ev3 : ∀ᶠ x' in 𝓝 x, c' < (x'⁻¹).re :=
    continuousAt_const.eventually_lt (continuous_re.continuousAt.comp (continuousAt_inv₀ hx0))
      hcx'
  have ev4 : ∀ᶠ x' in 𝓝 x, n29_good x' y :=
    ((by fun_prop : Continuous fun x' : ℂ ↦ (x', y)).tendsto x).eventually
      (n34_e_good_eventually (n29_slit hx) hg)
  have hev : (fun x' ↦ n29_Psi x' c y) =ᶠ[𝓝[{z : ℂ | 0 < z.im}] x] fun x' ↦ n29_Psi x' c' y := by
    filter_upwards [nhdsWithin_le_nhds (ev1.and (ev2.and (ev3.and ev4))), self_mem_nhdsWithin]
      with x' h h'
    rw [← n34_e_R_eq_Psi_upper h' h.1 hc hc1 h.2.1 h.2.2.2,
      n34_e_R_eq_Psi_upper h' h.1 hc' hc1' h.2.2.1 h.2.2.2]
  exact tendsto_nhds_unique ((hcA c hc hc1 hcx).tendsto.mono_left nhdsWithin_le_nhds)
    (((hcA c' hc' hc1' hcx').tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)

/-- For `Re x > 0`, `n34_e_iPhi x y = Ψ(y)` at every `y` that is not a pole of `Ψ`. -/
theorem n34_e_iPhi_eq_Psi {c : ℝ} (hx : 0 < x.re) (hc : 0 < c) (hc1 : c < 1)
    (hcx : c < (x⁻¹).re) (hg : n29_good x y) : n34_e_iPhi x y = n29_Psi x c y := by
  unfold n34_e_iPhi
  split_ifs with h1 h2
  · exact n34_e_R_eq_Psi_upper h1 hx hc hc1 hcx hg
  · exact n34_e_R_eq_Psi_lower h2 hx hc hc1 hcx hg
  · obtain ⟨k1, k2, k3⟩ := n29_c_valid (n34_e_inv_re_pos hx)
    exact n34_e_Psi_indep hx k1 k2 k3 hc hc1 hcx hg

/-- **Continuity of `1/Φ_b`**: `(x, y) ↦ n34_e_iPhi x y` is continuous at every `(x, y)` with
`x ∈ ℂ \ (−∞, 0]` and `y` not a zero of `Φ_b`. -/
theorem n34_e_continuousAt_iPhi (hx : x ∈ slitPlane) (hg : n29_good x y) :
    ContinuousAt (fun p : ℂ × ℂ ↦ n34_e_iPhi p.1 p.2) (x, y) := by
  rcases lt_trichotomy x.im 0 with hxi | hxi | hxi
  · have hX := n34_e_im_inv_pos hxi
    have hg' := (n34_e_good_inv hx).1 hg
    have hx0 := slitPlane_ne_zero hx
    have hc : ContinuousAt (fun p : ℂ × ℂ ↦ n34_e_R p.1⁻¹ p.2) (x, y) :=
      ContinuousAt.comp (g := fun p : ℂ × ℂ ↦ n34_e_R p.1 p.2)
        (f := fun p : ℂ × ℂ ↦ (p.1⁻¹, p.2)) (x := (x, y)) (n34_e_continuousAt_R hX hg')
        (((continuousAt_inv₀ hx0).comp continuous_fst.continuousAt).prodMk
          continuous_snd.continuousAt)
    refine hc.congr ?_
    have ev : ∀ᶠ p : ℂ × ℂ in 𝓝 (x, y), p.1.im < 0 :=
      (continuous_im.comp continuous_fst).continuousAt.eventually_lt
        (g := fun _ : ℂ × ℂ ↦ (0 : ℝ)) continuousAt_const hxi
    filter_upwards [ev] with p hp
    rw [n34_e_iPhi, if_neg (by linarith), if_pos hp]
  · have hre : 0 < x.re := by
      rcases hx with h | h
      · exact h
      · exact absurd hxi h
    obtain ⟨k1, k2, k3⟩ := n29_c_valid (n34_e_inv_re_pos hre)
    have hx0 := n29_ne_zero_of_re hre
    refine (n29_continuousAt_Psi hre k1 k2 k3 hg).congr ?_
    have ev1 : ∀ᶠ p : ℂ × ℂ in 𝓝 (x, y), 0 < p.1.re :=
      continuousAt_const.eventually_lt (continuous_re.comp continuous_fst).continuousAt hre
    have ev2 : ∀ᶠ p : ℂ × ℂ in 𝓝 (x, y), n29_c x < (p.1⁻¹).re :=
      continuousAt_const.eventually_lt (continuous_re.continuousAt.comp
        ((continuousAt_inv₀ hx0).comp continuous_fst.continuousAt)) k3
    filter_upwards [ev1, ev2, n34_e_good_eventually hx hg] with p h1 h2 h3
    exact (n34_e_iPhi_eq_Psi h1 k1 k2 h2 h3).symm
  · refine (n34_e_continuousAt_R hxi hg).congr ?_
    have ev : ∀ᶠ p : ℂ × ℂ in 𝓝 (x, y), 0 < p.1.im :=
      continuousAt_const.eventually_lt (f := fun _ : ℂ × ℂ ↦ (0 : ℝ))
        (continuous_im.comp continuous_fst).continuousAt hxi
    filter_upwards [ev] with p hp
    rw [n34_e_iPhi, if_pos hp]

end MockTheta.N34
