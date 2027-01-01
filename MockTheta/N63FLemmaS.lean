module

public import MockTheta.N63BP343
public import MockTheta.N49F
public import QSeries.Analytic.InvSinhComplex
public import QSeries.Analytic.SinhMoment
public import QSeries.Analytic.StripShift
public import QSeries.Analytic.FaddeevResidue
import Mathlib.Tactic

/-!
# v16 Lemma S: the expansion of `Λ(w)` to all orders in the strip

Notation of v16 §1–§2: `0 < |x| ≤ ¼`, `|arg x| ≤ 60°`, `t = −2πix`; `Λ(w) = fadInt x w (1/2)` is
Faddeev's integral `∫ e^{−iwσ}/(4σ·sinh(πσ)·sinh(πxσ)) dσ` over `Im σ = ½`; `B_n(x)` is
Mathlib's `Polynomial.bernoulli n` at `x`, `n63_b_coef j = B_{2j}(½)/(2j)!`.

* `n63_f_Li j w`: `Li_{2−2j}(−e^w)` on the strip `|Im w| < π`: `Li2c (−e^w)` (principal value)
  for `j = 0`, and `L₀^{(2j−2)}(w)` for `j ≥ 1`, `L₀(w) = −e^w/(1 + e^w) = Li₀(−e^w)`
  (`QSeries.Analytic.n63_f_L0`; `z·d/dz = d/dw` for `z = −e^w`);
* `n63_f_Li_eq_b`, `n63_f_S_eq_b`: for `Re w < 0` these are `n63_b_Li j (−e^w)` and the main
  term `n63_f_S K t w` is `n63_b_S K t (−e^w)` of `N63BP343`;
* `n63_f_lemmaS` (tagged): for `K ≥ 2`, `ε₁ > 0` there is `C` with
  `‖−Λ(w) − Σ_{j<K} B_{2j}(½)/(2j)!·t^{2j−1}·Li_{2−2j}(−e^w)‖ ≤ C‖t‖^{2K−1}` for all `x` in the
  sector, `|Im w| ≤ π − ε₁` and every `Re w`.

Proof as in v16: `1/sinh u = Σ_{j<K} B_{2j}(½)4^j/(2j)!·u^{2j−1} + r_K(u)` with
`|r_K(u)| ≤ C|u|^{2K−1}` for `|u| ≤ 1` or `|u| ≤ 16|Re u|` (`QSeries.Analytic.n63_f_inv_sinh`;
`n63_f_cone_u`: this covers `u = πxσ`, `0 ≤ Im σ ≤ ½`), inserted at `u = πxσ`; the term
integrals are `fadLi` (`j = 0`) and the moments `J_{2j−2}/4` (`QSeries.Analytic.n63_f_J`),
identified with `Li_{2−2j}(−e^w)` by differentiating `J_0 = 2i·L₀` under the integral. The
remainder integral is moved from `Im σ = ½` to `Im σ = c = 1/(2(1 + |Re w|))` (no pole crossed),
where `|e^{−iwσ}| ≤ e·e^{Re σ·Im w}` does not grow with `Re w` (the text takes `c → 0`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic Finset
open scoped Real Nat Interval

noncomputable section

namespace MockTheta.N63

open MockTheta.V189 MockTheta.N49

/-! ### `Li_{2−2j}(−e^w)` on the strip and the main term -/

/-- `Li_{2−2j}(−e^w)` on the strip: `Li₂(−e^w)` (principal value) for `j = 0`, and the
`(2j−2)`-th derivative of `L₀(w) = −e^w/(1 + e^w)` for `j ≥ 1`. -/
def n63_f_Li (j : ℕ) (w : ℂ) : ℂ :=
  if j = 0 then Li2c (-cexp w) else iteratedDeriv (2 * j - 2) n63_f_L0 w

/-- The main term `Σ_{j<K} B_{2j}(½)/(2j)!·t^{2j}/t·Li_{2−2j}(−e^w)`. -/
def n63_f_S (K : ℕ) (t w : ℂ) : ℂ :=
  ∑ j ∈ range K, n63_b_coef j * t ^ (2 * j) / t * n63_f_Li j w

lemma n63_f_Li_zero (w : ℂ) : n63_f_Li 0 w = Li2c (-cexp w) := by simp [n63_f_Li]

lemma n63_f_Li_succ (i : ℕ) (w : ℂ) :
    n63_f_Li (i + 1) w = iteratedDeriv (2 * i) n63_f_L0 w := by
  simp only [n63_f_Li, Nat.add_one_ne_zero, ↓reduceIte, show 2 * (i + 1) - 2 = 2 * i by omega]

/-- For `Re w < 0`, `n63_f_Li j w = Σ_{n≥1} n^{2j−2}(−e^w)ⁿ = n63_b_Li j (−e^w)`. -/
theorem n63_f_Li_eq_b {w : ℂ} (hw : w.re < 0) (j : ℕ) : n63_f_Li j w = n63_b_Li j (-cexp w) := by
  rcases j with _ | i
  · rw [n63_f_Li_zero, n63_b_Li_zero]
    refine n49_Li2c_eq_Li2_disc ?_
    rw [norm_neg, Complex.norm_exp]; exact Real.exp_le_one_iff.2 hw.le
  · rw [n63_f_Li_succ, n63_f_iteratedDeriv_L0_eq_T _ hw, n63_f_T, n63_b_Li]
    refine tsum_congr fun n ↦ ?_
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [show 2 * (i + 1) = 2 * i + 2 by ring, pow_add]
    field_simp
    ring

/-- For `Re w < 0` the main term is `n63_b_S K t (−e^w)` of `N63BP343`. -/
theorem n63_f_S_eq_b {w : ℂ} (hw : w.re < 0) (K : ℕ) (t : ℂ) :
    n63_f_S K t w = n63_b_S K t (-cexp w) := by
  simp only [n63_f_S, n63_b_S, n63_f_Li_eq_b hw]

/-! ### The term integrals -/

/-- The term integrand `e^{−iwσ}σ^{2j}/(4σ²·sinh πσ)`, `σ = τ + i/2`. -/
def n63_f_m (j : ℕ) (w : ℂ) (τ : ℝ) : ℂ :=
  cexp (-(I * w * halfPt τ)) * halfPt τ ^ (2 * j) / (4 * halfPt τ ^ 2 * Complex.sinh (π * halfPt τ))

lemma n63_f_m_zero (w : ℂ) (τ : ℝ) : n63_f_m 0 w τ =
    cexp (-(I * w * halfPt τ)) / (4 * halfPt τ ^ 2 * Complex.sinh (π * halfPt τ)) := by
  simp [n63_f_m]

lemma n63_f_m_succ (i : ℕ) (w : ℂ) (τ : ℝ) : n63_f_m (i + 1) w τ =
    cexp (-(I * w * halfPt τ)) * halfPt τ ^ (2 * i) / Complex.sinh (π * halfPt τ) / 4 := by
  have h0 := halfPt_ne_zero τ
  have hS := sinh_halfPt_ne_zero τ
  rw [n63_f_m, show 2 * (i + 1) = 2 * i + 2 by ring, pow_add]
  generalize halfPt τ = σ at h0 hS ⊢
  field_simp

lemma n63_f_integrable_m {w : ℂ} (hw : |w.im| < π) (j : ℕ) : Integrable (n63_f_m j w) := by
  rcases j with _ | i
  · exact (integrable_fadLi_integrand hw.le).congr
      (Eventually.of_forall fun τ ↦ (n63_f_m_zero w τ).symm)
  · exact ((n63_f_integrable_J hw (2 * i)).div_const 4).congr
      (Eventually.of_forall fun τ ↦ (n63_f_m_succ i w τ).symm)

/-- `∫ e^{−iwσ}σ^{2j}/(4σ² sinh πσ) dτ = (−1)^j·Li_{2−2j}(−e^w)/(2i)` for `|Im w| < π`. -/
theorem n63_f_integral_m {w : ℂ} (hw : |w.im| < π) (j : ℕ) :
    ∫ τ : ℝ, n63_f_m j w τ = (-1) ^ j * n63_f_Li j w / (2 * I) := by
  have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  rcases j with _ | i
  · have e : ∫ τ : ℝ, n63_f_m 0 w τ = fadLi w := by
      simp only [n63_f_m_zero]; rfl
    rw [e, n63_f_Li_zero, n49_Li2c_eq_fadLi hw]
    field_simp
  · have e : ∫ τ : ℝ, n63_f_m (i + 1) w τ = n63_f_J (2 * i) w / 4 := by
      simp only [n63_f_m_succ]; rw [integral_div]; rfl
    have hL := n63_f_iteratedDeriv_L0_eq_J (2 * i) hw
    rw [e, n63_f_Li_succ, hL]
    have h1 : (-I) ^ (2 * i) = (-1 : ℂ) ^ i := by
      rw [pow_mul, neg_sq, I_sq]
    rw [h1]
    field_simp
    have h3 : ((-1 : ℂ) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; norm_num
    linear_combination (4 * n63_f_J (2 * i) w) * h3 + (4 * n63_f_J (2 * i) w) * I_sq

/-! ### The remainder -/

/-- `r_K(u) = 1/sinh u − Σ_{j<K} B_{2j}(½)4^j/(2j)!·u^{2j}/u`. -/
def n63_f_r (K : ℕ) (u : ℂ) : ℂ :=
  1 / Complex.sinh u - ∑ j ∈ range K, (sb_ch j : ℂ) * u ^ (2 * j) / u

/-- The remainder integrand `e^{−iwσ}·r_K(πxσ)/(4σ·sinh πσ)`. -/
def n63_f_F (K : ℕ) (x w σ : ℂ) : ℂ :=
  cexp (-(I * w * σ)) * n63_f_r K (π * x * σ) / (4 * σ * Complex.sinh (π * σ))

/-- `|sinh(πσ)| ≥ 2|σ|` for `0 ≤ Im σ ≤ ½`. -/
lemma n63_f_two_norm_le_sinh {τ s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) :
    2 * ‖(τ : ℂ) + s * I‖ ≤ ‖Complex.sinh (π * ((τ : ℂ) + s * I))‖ := by
  have hpi := Real.pi_pos
  have e : (π : ℂ) * ((τ : ℂ) + s * I) = ((π * τ : ℝ) : ℂ) + ((π * s : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [e]
  have h1 := norm_sinh_add_mul_I_sq (π * τ) (π * s)
  have h2 : π * |τ| ≤ |Real.sinh (π * τ)| := by
    rw [Real.abs_sinh, abs_mul, abs_of_pos hpi]
    exact Real.self_le_sinh_iff.2 (by positivity)
  have h3 : 2 * s ≤ Real.sin (π * s) := by
    have := Real.mul_le_sin (x := π * s) (by positivity) (by nlinarith)
    have e2 : 2 / π * (π * s) = 2 * s := by field_simp
    linarith
  have hn : ‖(τ : ℂ) + s * I‖ ^ 2 = τ ^ 2 + s ^ 2 := by
    rw [Complex.sq_norm, normSq_add_mul_I]
  have h4 : (π * |τ|) ^ 2 ≤ Real.sinh (π * τ) ^ 2 := by
    rw [← sq_abs (Real.sinh _)]; exact pow_le_pow_left₀ (by positivity) h2 2
  have h5 : (2 * s) ^ 2 ≤ Real.sin (π * s) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
  have hsq : (2 * ‖(τ : ℂ) + s * I‖) ^ 2 ≤
      ‖Complex.sinh (((π * τ : ℝ) : ℂ) + ((π * s : ℝ) : ℂ) * I)‖ ^ 2 := by
    rw [h1, mul_pow, hn]
    have h6 : 4 * τ ^ 2 ≤ (π * |τ|) ^ 2 := by
      have hp : 4 ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
      rw [mul_pow, sq_abs]; nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg τ)]
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 hsq

/-- `|σ|^{2K−2}·e^{π|τ|} ≤ e^π(|τ|+1)^{2K−2}·|sinh πσ|` for `σ = τ + is`, `0 < s ≤ ½`, `K ≥ 2`. -/
lemma n63_f_G_le {K : ℕ} (hK : 2 ≤ K) {τ s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 2) :
    ‖(τ : ℂ) + s * I‖ ^ (2 * K - 2) * Real.exp (π * |τ|) ≤
      Real.exp π * (|τ| + 1) ^ (2 * K - 2) * ‖Complex.sinh (π * ((τ : ℂ) + s * I))‖ := by
  have hpi := Real.pi_pos
  have h2 := n63_f_two_norm_le_sinh (τ := τ) hs0.le hs
  have hb := half_exp_abs_re_sub_half_le_norm_sinh (π * ((τ : ℂ) + s * I))
  have hre : ((π : ℂ) * ((τ : ℂ) + s * I)).re = π * τ := by simp
  rw [hre, abs_mul, abs_of_pos hpi] at hb
  set σ : ℂ := (τ : ℂ) + s * I with hσ
  set S := ‖Complex.sinh (π * σ)‖
  have hσt : |τ| ≤ ‖σ‖ := by
    have := abs_re_le_norm σ; simpa [σ] using this
  have hσ1 : ‖σ‖ ≤ |τ| + 1 := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Complex.norm_I,
      Real.norm_eq_abs, abs_of_pos hs0]
    linarith
  have hexpπ : 5 / 2 ≤ Real.exp π := by
    have := Real.add_one_le_exp π; linarith [Real.pi_gt_three]
  have hp1 : 1 ≤ (|τ| + 1) ^ (2 * K - 2) := one_le_pow₀ (by linarith [abs_nonneg τ])
  have hS0 : 0 ≤ S := norm_nonneg _
  rcases le_or_gt ‖σ‖ 1 with h1 | h1
  · have hpow : ‖σ‖ ^ (2 * K - 2) ≤ ‖σ‖ := by
      calc ‖σ‖ ^ (2 * K - 2) ≤ ‖σ‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) h1 (by omega)
        _ = ‖σ‖ := pow_one _
    have he : Real.exp (π * |τ|) ≤ Real.exp π := Real.exp_le_exp.2 (by nlinarith)
    calc ‖σ‖ ^ (2 * K - 2) * Real.exp (π * |τ|) ≤ ‖σ‖ * Real.exp π := by gcongr
      _ ≤ S / 2 * Real.exp π := by gcongr; linarith
      _ ≤ Real.exp π * (|τ| + 1) ^ (2 * K - 2) * S := by
          have := Real.exp_pos π
          nlinarith [mul_nonneg this.le hS0]
  · have he : Real.exp (π * |τ|) ≤ 5 / 2 * S := by linarith
    have hpow : ‖σ‖ ^ (2 * K - 2) ≤ (|τ| + 1) ^ (2 * K - 2) :=
      pow_le_pow_left₀ (norm_nonneg _) hσ1 _
    calc ‖σ‖ ^ (2 * K - 2) * Real.exp (π * |τ|) ≤ (|τ| + 1) ^ (2 * K - 2) * (5 / 2 * S) := by
          gcongr
      _ ≤ _ := by
          have : 0 ≤ (|τ| + 1) ^ (2 * K - 2) * S := by positivity
          nlinarith

/-- In the cone `‖x‖ ≤ 2·Re x`, `‖x‖ ≤ ¼`, the point `u = πxσ`, `σ = τ + is`, `0 ≤ s ≤ ½`,
satisfies `‖u‖ ≤ 1` or `‖u‖ ≤ 16·|Re u|`. -/
lemma n63_f_cone_u {x : ℂ} (hx : ‖x‖ ≤ 1 / 4) (hcone : ‖x‖ ≤ 2 * x.re) {τ s : ℝ}
    (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) :
    ‖(π : ℂ) * x * ((τ : ℂ) + s * I)‖ ≤ 1 ∨
      ‖(π : ℂ) * x * ((τ : ℂ) + s * I)‖ ≤ 16 * |((π : ℂ) * x * ((τ : ℂ) + s * I)).re| := by
  have hpi := Real.pi_pos
  have hpi2 := Real.pi_lt_d2
  rcases le_or_gt ‖(π : ℂ) * x * ((τ : ℂ) + s * I)‖ 1 with h | h
  · exact Or.inl h
  right
  have hre : ((π : ℂ) * x * ((τ : ℂ) + s * I)).re = π * (x.re * τ - x.im * s) := by
    simp; ring
  rw [hre]
  set σ : ℂ := (τ : ℂ) + s * I with hσ
  have hn : ‖(π : ℂ) * x * σ‖ = π * ‖x‖ * ‖σ‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi]
  rw [hn] at h ⊢
  have hσ2 : ‖σ‖ ^ 2 = τ ^ 2 + s ^ 2 := by rw [Complex.sq_norm, normSq_add_mul_I]
  have hσ1 : ‖σ‖ ≤ |τ| + s := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Complex.norm_I,
      Real.norm_eq_abs, abs_of_nonneg hs0, mul_one]
  have hxr : 0 ≤ x.re := by linarith [norm_nonneg x]
  have hx2 : ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hxi2 : x.im ^ 2 ≤ 3 * x.re ^ 2 := by nlinarith [norm_nonneg x]
  have hxi : |x.im| ≤ 7 / 4 * x.re := by
    rw [abs_le]; constructor <;> nlinarith
  have hσn0 : 0 ≤ ‖σ‖ := norm_nonneg _
  have hσbig : 1.26 < ‖σ‖ := by
    have h1 : 1 < π * (1 / 4) * ‖σ‖ := lt_of_lt_of_le h (by gcongr)
    nlinarith
  have hτ : 1.1 ≤ |τ| := by
    by_contra hc
    push Not at hc
    have : τ ^ 2 < 1.21 := by
      rw [← sq_abs]; nlinarith [abs_nonneg τ]
    nlinarith
  have hab : x.re * |τ| - |x.im| * s ≤ |x.re * τ - x.im * s| := by
    have := abs_sub_abs_le_abs_sub (x.re * τ) (x.im * s)
    rwa [abs_mul, abs_mul, abs_of_nonneg hxr, abs_of_nonneg hs0] at this
  have hbs : |x.im| * s ≤ 7 / 8 * x.re := by nlinarith [abs_nonneg x.im]
  have h3 : π * ‖x‖ * ‖σ‖ ≤ π * (2 * x.re) * (|τ| + 1 / 2) := by gcongr; linarith
  have h4 : 2 * x.re * (|τ| + 1 / 2) ≤ 16 * (x.re * |τ| - 7 / 8 * x.re) := by nlinarith
  rw [abs_mul, abs_of_pos hpi]
  nlinarith

/-- **The remainder integrand on the line `Im σ = s`**, `0 < s ≤ ½`:
`|e^{−iwσ}r_K(πxσ)/(4σ sinh πσ)| ≤ e^{s Re w}·A·|x|^{2K−1}·e^{−ε|τ|/2}`. -/
lemma n63_f_norm_F_le {K : ℕ} (hK : 2 ≤ K) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u : ℂ, u ≠ 0 → (‖u‖ ≤ 1 ∨ ‖u‖ ≤ 16 * |u.re|) →
      Complex.sinh u ≠ 0 ∧ ‖n63_f_r K u‖ ≤ C * ‖u‖ ^ (2 * K - 1))
    {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 4) (hcone : ‖x‖ ≤ 2 * x.re) {w : ℂ} {ε : ℝ}
    (hε : 0 < ε) (hw : |w.im| ≤ π - ε)
    {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 2) (τ : ℝ) :
    ‖n63_f_F K x w ((τ : ℂ) + s * I)‖ ≤ Real.exp (s * w.re) *
      (C * π ^ (2 * K - 1) * Real.exp π / 4 *
        ((2 * K - 2)! * (2 / ε) ^ (2 * K - 2) * Real.exp (ε / 2))) *
      ‖x‖ ^ (2 * K - 1) * Real.exp (-(ε / 2 * |τ|)) := by
  have hpi := Real.pi_pos
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hcu := n63_f_cone_u hx hcone (τ := τ) hs0.le hs
  set σ : ℂ := (τ : ℂ) + s * I with hσ
  have hσn : s ≤ ‖σ‖ := by
    have := abs_im_le_norm σ; simpa [σ, abs_of_pos hs0] using this
  have hσ0 : 0 < ‖σ‖ := hs0.trans_le hσn
  have h2 := n63_f_two_norm_le_sinh (τ := τ) hs0.le hs
  set S := ‖Complex.sinh (π * σ)‖ with hSdef
  have hS0 : 0 < S := by linarith
  set u : ℂ := π * x * σ with hu
  have hun : ‖u‖ = π * ‖x‖ * ‖σ‖ := by
    rw [hu, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi]
  have hu0 : u ≠ 0 := by
    intro h; rw [h, norm_zero] at hun
    have : 0 < π * ‖x‖ * ‖σ‖ := by positivity
    linarith
  obtain ⟨-, hr⟩ := hC u hu0 hcu
  set m := 2 * K - 2 with hm
  have hm1 : 2 * K - 1 = m + 1 := by omega
  set P : ℝ := m ! * (2 / ε) ^ m * Real.exp (ε / 2) with hP
  -- the norm of `F`
  have hnorm : ‖n63_f_F K x w σ‖ =
      Real.exp (w.im * τ) * Real.exp (s * w.re) * ‖n63_f_r K u‖ / (4 * ‖σ‖ * S) := by
    rw [n63_f_F, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, hσ,
      norm_cexp_fad w s τ, Real.exp_add]
  rw [hnorm, div_le_iff₀ (by positivity)]
  -- `e^{τ Im w}|σ|^m ≤ e^π·S·P·e^{−ε|τ|/2}`
  have hE : Real.exp (w.im * τ) ≤ Real.exp (-(ε * |τ|)) * Real.exp (π * |τ|) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
    have : w.im * τ ≤ (π - ε) * |τ| := by
      calc w.im * τ ≤ |w.im| * |τ| := by rw [← abs_mul]; exact le_abs_self _
        _ ≤ (π - ε) * |τ| := mul_le_mul_of_nonneg_right hw (abs_nonneg _)
    linarith
  have hG := n63_f_G_le hK hs0 hs (τ := τ)
  rw [← hσ, ← hSdef, ← hm] at hG
  have hpe := n63_f_pow_exp_le hε m τ
  rw [← hP] at hpe
  have hkey : Real.exp (w.im * τ) * ‖σ‖ ^ m ≤
      Real.exp π * S * (P * Real.exp (-(ε / 2 * |τ|))) := by
    calc Real.exp (w.im * τ) * ‖σ‖ ^ m ≤
          Real.exp (-(ε * |τ|)) * (‖σ‖ ^ m * Real.exp (π * |τ|)) := by
          rw [mul_comm (‖σ‖ ^ m), ← mul_assoc]; gcongr
      _ ≤ Real.exp (-(ε * |τ|)) * (Real.exp π * (|τ| + 1) ^ m * S) := by gcongr
      _ = Real.exp π * S * ((|τ| + 1) ^ m * Real.exp (-(ε * |τ|))) := by ring
      _ ≤ _ := by gcongr
  have hru : ‖n63_f_r K u‖ ≤ C * (π ^ (2 * K - 1) * ‖x‖ ^ (2 * K - 1)) * (‖σ‖ ^ m * ‖σ‖) := by
    refine hr.trans (le_of_eq ?_)
    rw [hun, mul_pow, mul_pow, hm1, pow_succ]
    ring
  calc Real.exp (w.im * τ) * Real.exp (s * w.re) * ‖n63_f_r K u‖
      ≤ Real.exp (w.im * τ) * Real.exp (s * w.re) *
          (C * (π ^ (2 * K - 1) * ‖x‖ ^ (2 * K - 1)) * (‖σ‖ ^ m * ‖σ‖)) := by gcongr
    _ = Real.exp (s * w.re) * C * π ^ (2 * K - 1) * ‖x‖ ^ (2 * K - 1) * ‖σ‖ *
          (Real.exp (w.im * τ) * ‖σ‖ ^ m) := by ring
    _ ≤ Real.exp (s * w.re) * C * π ^ (2 * K - 1) * ‖x‖ ^ (2 * K - 1) * ‖σ‖ *
          (Real.exp π * S * (P * Real.exp (-(ε / 2 * |τ|)))) := by gcongr
    _ = _ := by ring

/-- `F` is holomorphic on `0 < Im σ ≤ ½`. -/
lemma n63_f_differentiableAt_F {K : ℕ}
    (hKs : ∀ u : ℂ, u ≠ 0 → (‖u‖ ≤ 1 ∨ ‖u‖ ≤ 16 * |u.re|) → Complex.sinh u ≠ 0)
    {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 4) (hcone : ‖x‖ ≤ 2 * x.re) (w : ℂ) {z : ℂ}
    (hz0 : 0 < z.im) (hz : z.im ≤ 1 / 2) :
    DifferentiableAt ℂ (n63_f_F K x w) z := by
  have hpi := Real.pi_pos
  have hz' : z = (z.re : ℂ) + z.im * I := (Complex.re_add_im z).symm
  have h2 := n63_f_two_norm_le_sinh (τ := z.re) hz0.le hz
  rw [← hz'] at h2
  have hzn : 0 < ‖z‖ := by
    have := abs_im_le_norm z; rw [abs_of_pos hz0] at this; linarith
  have hz0' : z ≠ 0 := norm_pos_iff.1 hzn
  have hS : Complex.sinh (π * z) ≠ 0 := by
    intro h; rw [h, norm_zero] at h2; linarith
  have hu0 : (π : ℂ) * x * z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast hpi.ne') hx0) hz0'
  have hcu := n63_f_cone_u hx hcone (τ := z.re) hz0.le hz
  rw [← hz'] at hcu
  have hSx := hKs _ hu0 hcu
  have hden : 4 * z * Complex.sinh (π * z) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hz0') hS
  have hr : DifferentiableAt ℂ (n63_f_r K) ((π : ℂ) * x * z) := by
    unfold n63_f_r
    refine (differentiableAt_const _ |>.div Complex.differentiableAt_sinh hSx).sub ?_
    refine DifferentiableAt.fun_sum fun j _ ↦ ?_
    exact ((differentiableAt_const _).mul (differentiableAt_id.pow _)).div differentiableAt_id hu0
  have hr' : DifferentiableAt ℂ (fun σ : ℂ ↦ n63_f_r K (π * x * σ)) z :=
    hr.comp z (by fun_prop)
  unfold n63_f_F
  refine DifferentiableAt.div ?_ (by fun_prop) hden
  exact (by fun_prop : DifferentiableAt ℂ (fun σ : ℂ ↦ cexp (-(I * w * σ))) z).mul hr'

/-! ### The decomposition on `Im σ = ½` -/

lemma n63_f_sb_ch_eq (j : ℕ) : (sb_ch j : ℂ) = n63_b_coef j * 4 ^ j := by
  simp only [sb_ch, n63_b_coef]
  push_cast
  ring

/-- `c_j·P^{2j}/P·((−1)^jL/(2i)) = −B_{2j}(½)/(2j)!·t^{2j}/t·L` for `t = −2iP`. -/
lemma n63_f_coef_alg (j : ℕ) {P : ℂ} (hP : P ≠ 0) (L : ℂ) :
    (sb_ch j : ℂ) * P ^ (2 * j) / P * ((-1) ^ j * L / (2 * I)) =
      -(n63_b_coef j * (-2 * I * P) ^ (2 * j) / (-2 * I * P) * L) := by
  have ht : (-2 * I * P) ^ (2 * j) = (-1) ^ j * 4 ^ j * P ^ (2 * j) := by
    rw [pow_mul, pow_mul, show (-2 * I * P) ^ 2 = (-1) * 4 * P ^ 2 by ring_nf; rw [I_sq]; ring,
      mul_pow, mul_pow]
  rw [ht, n63_f_sb_ch_eq]
  field_simp

/-- The integrand of `Λ` on `Im σ = ½` split into the term integrands and the remainder. -/
lemma n63_f_split {K : ℕ} {x : ℂ} (hx0 : x ≠ 0) (w : ℂ) (τ : ℝ) :
    cexp (-(I * w * (τ + (1 / 2 : ℝ) * I))) / fadDen x (1 / 2) τ =
      ∑ j ∈ range K, (sb_ch j : ℂ) * (π * x) ^ (2 * j) / (π * x) * n63_f_m j w τ +
        n63_f_F K x w (halfPt τ) := by
  have hpi := Real.pi_pos
  have h0 := halfPt_ne_zero τ
  have hS := sinh_halfPt_ne_zero τ
  have hpx : (π : ℂ) * x ≠ 0 := mul_ne_zero (by exact_mod_cast hpi.ne') hx0
  have hterm : ∀ j ∈ range K, (sb_ch j : ℂ) * (π * x) ^ (2 * j) / (π * x) * n63_f_m j w τ =
      cexp (-(I * w * halfPt τ)) / (4 * halfPt τ * Complex.sinh (π * halfPt τ)) *
        ((sb_ch j : ℂ) * (π * x * halfPt τ) ^ (2 * j) / (π * x * halfPt τ)) := by
    intro j _
    rw [n63_f_m, mul_pow ((π : ℂ) * x)]
    generalize halfPt τ = σ at h0 hS ⊢
    field_simp
  rw [sum_congr rfl hterm, ← mul_sum, n63_f_F, n63_f_r]
  change cexp (-(I * w * halfPt τ)) / (4 * halfPt τ * Complex.sinh (π * halfPt τ) *
    Complex.sinh (π * x * halfPt τ)) = _
  generalize halfPt τ = σ at h0 hS ⊢
  field_simp
  ring

/-! ### Lemma S -/

/-- **v16 Lemma S**: for every `K ≥ 2` and `ε₁ > 0` there is `C > 0` such that for all
`0 < |x| ≤ ¼` with `|arg x| ≤ 60°`, `t = −2πix`, and every `w` with `|Im w| ≤ π − ε₁` (any
`Re w`), `‖−Λ(w) − Σ_{j<K} B_{2j}(½)/(2j)!·t^{2j}/t·Li_{2−2j}(−e^w)‖ ≤ C‖t‖^{2K−1}`.

Scope: the whole sector of the text; `Λ(w) = fadInt x w (1/2)`, Faddeev's integral over
`Im σ = ½` (the text writes `ℝ + i0`; both agree in the strip, as in `N49.n49_lemmaF`);
`Li_{2−2j}(−e^w) = n63_f_Li j w`: the principal `Li₂` for `j = 0` and the `(2j−2)`-th derivative
of `−e^w/(1 + e^w)` for `j ≥ 1` (equal to `n63_b_Li j (−e^w)` for `Re w < 0`, `n63_f_Li_eq_b`).
The constant is not explicit (the factorial bookkeeping of §5 is not formalised).
[formalises: v16 Lemma S] -/
theorem n63_f_lemmaS {K : ℕ} (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ 1 / 4 → |arg x| ≤ π / 3 →
      ∀ w : ℂ, |w.im| ≤ π - ε →
        ‖-fadInt x w (1 / 2) - n63_f_S K (-2 * π * I * x) w‖ ≤
          C * ‖-2 * π * I * x‖ ^ (2 * K - 1) := by
  obtain ⟨C0, hC00, hC0⟩ := n63_f_inv_sinh (K := K) (by omega) (L := 16) (by norm_num)
  have hpi := Real.pi_pos
  set A : ℝ := C0 * π ^ (2 * K - 1) * Real.exp π / 4 *
    ((2 * K - 2)! * (2 / ε) ^ (2 * K - 2) * Real.exp (ε / 2)) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨Real.exp 1 * A * (4 / ε) + 1, by positivity, fun x hx0 hx harg w hw ↦ ?_⟩
  have hcone := n49_cone_of_arg harg
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hwπ : |w.im| < π := by linarith
  have hr : ∀ u : ℂ, u ≠ 0 → (‖u‖ ≤ 1 ∨ ‖u‖ ≤ 16 * |u.re|) →
      Complex.sinh u ≠ 0 ∧ ‖n63_f_r K u‖ ≤ C0 * ‖u‖ ^ (2 * K - 1) := hC0
  have hKs : ∀ u : ℂ, u ≠ 0 → (‖u‖ ≤ 1 ∨ ‖u‖ ≤ 16 * |u.re|) → Complex.sinh u ≠ 0 :=
    fun u h1 h2 ↦ (hr u h1 h2).1
  set c : ℝ := 1 / (2 * (1 + |w.re|)) with hc
  have hc0 : 0 < c := by positivity
  have hc2 : c ≤ 1 / 2 := by
    rw [hc]; gcongr; linarith [abs_nonneg w.re]
  have hcw : c * w.re ≤ 1 := by
    have h1 : c * w.re ≤ c * |w.re| := mul_le_mul_of_nonneg_left (le_abs_self _) hc0.le
    have h2 : c * |w.re| ≤ 1 := by
      rw [hc, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      linarith [abs_nonneg w.re]
    linarith
  set F := n63_f_F K x w
  -- the line bounds
  have hFb : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → ∀ τ : ℝ,
      ‖F ((τ : ℂ) + s * I)‖ ≤ Real.exp (s * w.re) * A * ‖x‖ ^ (2 * K - 1) *
        Real.exp (-(ε / 2 * |τ|)) :=
    fun s hs0 hs τ ↦ n63_f_norm_F_le hK hC00 hr hx0 hx hcone hε hw hs0 hs τ
  have hdF : ∀ z : ℂ, 0 < z.im → z.im ≤ 1 / 2 → DifferentiableAt ℂ F z :=
    fun z h1 h2 ↦ n63_f_differentiableAt_F hKs hx0 hx hcone w h1 h2
  have hε2 : 0 < ε / 2 := half_pos hε
  -- the shift from `Im σ = ½` to `Im σ = c`
  have hshift : ∫ τ : ℝ, F (τ + c * I) = ∫ τ : ℝ, F (halfPt τ) := by
    refine integral_horizontal_eq (C := Real.exp |w.re| * A * ‖x‖ ^ (2 * K - 1)) ?_ hε2 ?_
    · intro z hz
      rw [uIcc_of_le hc2] at hz
      exact hdF z (hc0.trans_le hz.1) hz.2
    · intro τ s hs
      rw [uIcc_of_le hc2] at hs
      refine (hFb s (hc0.trans_le hs.1) hs.2 τ).trans ?_
      have : Real.exp (s * w.re) ≤ Real.exp |w.re| := by
        refine Real.exp_le_exp.2 ?_
        have h1 : s * w.re ≤ s * |w.re| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (hc0.le.trans hs.1)
        have h2 : s * |w.re| ≤ |w.re| := by
          have := abs_nonneg w.re; nlinarith [hs.2]
        linarith
      gcongr
  have hcont : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → Continuous fun τ : ℝ ↦ F (τ + s * I) := by
    intro s hs0 hs
    refine continuous_iff_continuousAt.2 fun τ ↦ ?_
    have hd := hdF ((τ : ℂ) + s * I) (by simpa using hs0) (by simpa using hs)
    exact hd.continuousAt.comp (f := fun τ : ℝ ↦ (τ : ℂ) + s * I) (by fun_prop)
  have hFint : Integrable fun τ : ℝ ↦ F (halfPt τ) :=
    integrable_horizontal_of_bound (C := Real.exp (1 / 2 * w.re) * A * ‖x‖ ^ (2 * K - 1)) hε2
      (hcont (1 / 2) (by norm_num) le_rfl) fun τ ↦ hFb (1 / 2) (by norm_num) le_rfl τ
  -- the decomposition
  have hdec : fadInt x w (1 / 2) =
      ∑ j ∈ range K, (sb_ch j : ℂ) * (π * x) ^ (2 * j) / (π * x) * (∫ τ : ℝ, n63_f_m j w τ) +
        ∫ τ : ℝ, F (halfPt τ) := by
    have hpt : ∀ τ : ℝ, cexp (-(I * w * (τ + (1 / 2 : ℝ) * I))) / fadDen x (1 / 2) τ =
        ∑ j ∈ range K, (sb_ch j : ℂ) * (π * x) ^ (2 * j) / (π * x) * n63_f_m j w τ +
          F (halfPt τ) :=
      fun τ ↦ n63_f_split hx0 w τ
    rw [fadInt, integral_congr_ae (Eventually.of_forall hpt), integral_add _ hFint,
      integral_finsetSum]
    · simp only [integral_const_mul]
    · exact fun j _ ↦ (n63_f_integrable_m hwπ j).const_mul _
    · exact integrable_finsetSum _ fun j _ ↦ (n63_f_integrable_m hwπ j).const_mul _
  -- the main terms cancel
  set t : ℂ := -2 * π * I * x with ht
  have hP : (π : ℂ) * x ≠ 0 := mul_ne_zero (by exact_mod_cast hpi.ne') hx0
  have htP : t = -2 * I * (π * x) := by rw [ht]; ring
  have hmain : ∑ j ∈ range K, (sb_ch j : ℂ) * (π * x) ^ (2 * j) / (π * x) *
      (∫ τ : ℝ, n63_f_m j w τ) = -n63_f_S K t w := by
    rw [n63_f_S, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [n63_f_integral_m hwπ j, n63_f_coef_alg j hP, htP]
  have hR : -fadInt x w (1 / 2) - n63_f_S K t w = -∫ τ : ℝ, F (τ + c * I) := by
    rw [hdec, hshift]
    linear_combination (-1 : ℂ) * hmain
  rw [hR, norm_neg]
  -- the bound on `Im σ = c`
  have hbd : ‖∫ τ : ℝ, F (τ + c * I)‖ ≤
      ∫ τ : ℝ, Real.exp (c * w.re) * A * ‖x‖ ^ (2 * K - 1) * Real.exp (-(ε / 2 * |τ|)) :=
    norm_integral_le_of_norm_le ((integrable_exp_neg_mul_abs hε2).const_mul _)
      (Eventually.of_forall (hFb c hc0 hc2))
  rw [integral_const_mul, integral_exp_neg_mul_abs hε2] at hbd
  have htn : ‖t‖ = 2 * π * ‖x‖ := by
    rw [ht, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_two, norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hpi]
    ring
  have hxt : ‖x‖ ^ (2 * K - 1) ≤ ‖t‖ ^ (2 * K - 1) := by
    rw [htn]
    exact pow_le_pow_left₀ hxn.le (le_mul_of_one_le_left hxn.le (by linarith [Real.pi_gt_three]))
      _
  have he : Real.exp (c * w.re) ≤ Real.exp 1 := Real.exp_le_exp.2 hcw
  have htk : 0 ≤ ‖t‖ ^ (2 * K - 1) := by positivity
  calc ‖∫ τ : ℝ, F (τ + c * I)‖
      ≤ Real.exp (c * w.re) * A * ‖x‖ ^ (2 * K - 1) * (2 / (ε / 2)) := hbd
    _ ≤ Real.exp 1 * A * ‖t‖ ^ (2 * K - 1) * (2 / (ε / 2)) := by gcongr
    _ = Real.exp 1 * A * (4 / ε) * ‖t‖ ^ (2 * K - 1) := by field_simp; ring
    _ ≤ (Real.exp 1 * A * (4 / ε) + 1) * ‖t‖ ^ (2 * K - 1) := by nlinarith

end MockTheta.N63
