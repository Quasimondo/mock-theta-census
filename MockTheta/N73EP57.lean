module

public import MockTheta.N73EP56
public import MockTheta.N58QShift
import Mathlib.Tactic

/-!
# v88 Lemma P57: the relations of the three integrals `j₀`, `i₀`, `i₁`

Notation of v88 and `MockTheta.N73EP56`: `x ∈ ℂ ∖ (−∞, 0]`, `b = √x`, `w̃ = e^{2πic₀/x}`,
`P = e^{πi/x}` (`n73e_P`), `T = e^{πi(2a−1)/x}` (`n73e_T`), `a₁ = a − c₀`, `I = n33_FI` the state
integral on the cut plane (Proposition E of v30), and

* `j₀(a) = ν_y(a)·J₀(a₁/b; w̃)` (`n73e_j0`, along a line admissible for the strip `0`),
* `i₀(a) = −ν_y(a)·w̃·I((a₁−1)/b)` (`n73e_i0`), `i₁(a) = ν_y(a)·w̃·P⁻¹T·I(a₁/b)` (`n73e_i1`),
* `Φ_y[g](a) = j₀(a) + i₀(a)·g(−T) + i₁(a)·g(−T/P²)` (`n73e_Phi`),
  `𝒦_y[n](a) = i₀(a)·n(−T) + i₁(a)·n(−T/P²)` (`n73e_K`).

The two recursions of `I` (`n73e_I_rec` in the direction `b`, `n73e_I_B1`, the recursion (B1) of
v12, in the direction `1/b`) are read off from Proposition Q (i) of v30 (`n58_propQ_i`). The
kernel-free integral along a line above the poles of `1/Φ_b` is `I` (`n73e_Ifree_FI`): it is
`J₀(v) + w̃⁻¹J₀(v + 1/b)` along every admissible line, and the residues of the two terms cancel,
so it does not depend on the line (`n73e_Ifree_indep`).

* `n73e_lemmaP57`: Lemma P57 (a), (b), (c).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N73

open MockTheta.Z9 MockTheta.N21 MockTheta.N27 MockTheta.N28 MockTheta.N29 MockTheta.N33
  MockTheta.N34 MockTheta.N39 MockTheta.N58 QSeries.Analytic QSeries.Modular

variable {x c₀ : ℂ} {k : ℤ} {δ h₀ : ℝ}

/-! ### Definitions -/

/-- `P = e^{πi/x}`. -/
def n73e_P (x : ℂ) : ℂ := cexp (π * I / x)

/-- `T = e^{πi(2a−1)/x}`. -/
def n73e_T (x a : ℂ) : ℂ := cexp (π * I * (2 * a - 1) / x)

/-- `i₀(a) = −ν_y(a)·w̃·I((a₁ − 1)/b)` (v88). -/
def n73e_i0 (x c₀ a : ℂ) : ℂ := -(n39_nu x a c₀ * n73e_wt x c₀ * n33_FI x ((a - c₀ - 1) / z9_b x))

/-- `i₁(a) = ν_y(a)·w̃·P⁻¹T·I(a₁/b)` (v88). -/
def n73e_i1 (x c₀ a : ℂ) : ℂ :=
  n39_nu x a c₀ * n73e_wt x c₀ * (n73e_P x)⁻¹ * n73e_T x a * n33_FI x ((a - c₀) / z9_b x)

/-- `Φ_y[g](a) = j₀(a) + i₀(a)·g(−T) + i₁(a)·g(−T/P²)` (v88). -/
def n73e_Phi (x c₀ : ℂ) (δ h₀ : ℝ) (g : ℂ → ℂ) (a : ℂ) : ℂ :=
  n73e_j0 x c₀ δ h₀ a + n73e_i0 x c₀ a * g (-n73e_T x a) +
    n73e_i1 x c₀ a * g (-n73e_T x a / n73e_P x ^ 2)

/-- `𝒦_y[n](a) = i₀(a)·n(−T) + i₁(a)·n(−T/P²)` (v88). -/
def n73e_K (x c₀ : ℂ) (n : ℂ → ℂ) (a : ℂ) : ℂ :=
  n73e_i0 x c₀ a * n (-n73e_T x a) + n73e_i1 x c₀ a * n (-n73e_T x a / n73e_P x ^ 2)

/-! ### Elementary shifts -/

lemma n73e_T_add_x (hx0 : x ≠ 0) (a : ℂ) : n73e_T x (a + x) = n73e_T x a := by
  unfold n73e_T
  rw [show π * I * (2 * (a + x) - 1) / x = π * I * (2 * a - 1) / x + 2 * π * I by
    field_simp; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

lemma n73e_T_add_one (a : ℂ) : n73e_T x (a + 1) = n73e_T x a * n73e_P x ^ 2 := by
  unfold n73e_T n73e_P
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring

lemma n73e_T_ne (a : ℂ) : n73e_T x a ≠ 0 := Complex.exp_ne_zero _

lemma n73e_P_ne : n73e_P x ≠ 0 := Complex.exp_ne_zero _

lemma n73e_wt_ne : n73e_wt x c₀ ≠ 0 := Complex.exp_ne_zero _

lemma n73e_nu_add_x (hx0 : x ≠ 0) (a c₀ : ℂ) :
    n39_nu x (a + x) c₀ = n39_nu x a c₀ * cexp (-(π * I * x) - 2 * π * I * c₀) := by
  rw [n73e_nu_add, show 2 * π * I * x * c₀ / x = 2 * π * I * c₀ by field_simp]

lemma n73e_nu_add_one (a c₀ : ℂ) :
    n39_nu x (a + 1) c₀ = -(n39_nu x a c₀ * (n73e_wt x c₀)⁻¹) := by
  rw [n73e_nu_add]
  have e : cexp (-(π * I * 1) - 2 * π * I * 1 * c₀ / x) = -(n73e_wt x c₀)⁻¹ := by
    rw [n73e_wt, ← Complex.exp_neg,
      show -(π * I * 1) - 2 * π * I * 1 * c₀ / x = -(2 * π * I * c₀ / x) + -(π * I) by ring,
      Complex.exp_add, Complex.exp_neg (π * I), Complex.exp_pi_mul_I]
    ring
  rw [e]; ring

/-- `(w + t·x)/b = w/b + t·b`. -/
lemma n73e_div_b (hx : x ∈ slitPlane) (w t : ℂ) :
    (w + t * x) / z9_b x = w / z9_b x + t * z9_b x := by
  have hb := n33_b_ne hx
  have e : (w + t * x) / z9_b x = (w + t * z9_b x ^ 2) / z9_b x := by rw [n33_b_sq hx]
  rw [e]; field_simp

lemma n33_P_ne (hx : x ∈ slitPlane) : n33_P x ≠ 0 := by
  unfold n33_P
  refine div_ne_zero (mul_ne_zero (qOf_ne_zero _) (qOf_ne_zero _))
    (mul_ne_zero ?_ (n33_b_ne hx))
  exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'

lemma n73e_pre_add (x a t : ℂ) : n33_pre x (a + t) = n33_pre x a * cexp (-(π * I * t)) := by
  unfold n33_pre
  rw [show -(π * I * (a + t)) = -(π * I * a) + -(π * I * t) by ring, Complex.exp_add]
  ring

lemma n73e_pre_ne (hx : x ∈ slitPlane) (a : ℂ) : n33_pre x a ≠ 0 :=
  mul_ne_zero (mul_ne_zero I_ne_zero (n33_P_ne hx)) (Complex.exp_ne_zero _)

/-! ### The two recursions of `I` -/

/-- **The recursion of `I` in the direction `b`** (Proposition Q (i) of v30 for `𝒾₀`):
`I(u) = e^{2πiub + πix}·I(u + b) + e^{2πiub + 2πix}·I(u + 2b)`. -/
theorem n73e_I_rec (hx : x ∈ slitPlane) (u : ℂ) :
    n33_FI x u = cexp (2 * π * I * (u * z9_b x) + π * I * x) * n33_FI x (u + z9_b x) +
      cexp (2 * π * I * (u * z9_b x) + 2 * π * I * x) * n33_FI x (u + 2 * z9_b x) := by
  have hb := n33_b_ne hx
  have hb2 := n33_b_sq hx
  have h := (n58_propQ_i hx (u * z9_b x)).1.2.1
  have e0 : u * z9_b x / z9_b x = u := by field_simp
  have e1 : (u * z9_b x + x) / z9_b x = u + z9_b x := by
    rw [show u * z9_b x + x = u * z9_b x + 1 * x by ring, n73e_div_b hx, e0, one_mul]
  have e2 : (u * z9_b x + 2 * x) / z9_b x = u + 2 * z9_b x := by
    rw [n73e_div_b hx, e0]
  simp only [n33_i0, e0, e1, e2, n73e_pre_add] at h
  have hA : cexp (2 * π * I * (u * z9_b x)) * qOf x * cexp (-(π * I * x)) =
      cexp (2 * π * I * (u * z9_b x) + π * I * x) := by
    unfold qOf; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have hB : cexp (2 * π * I * (u * z9_b x)) * qOf x ^ 2 * cexp (-(π * I * (2 * x))) =
      cexp (2 * π * I * (u * z9_b x) + 2 * π * I * x) := by
    unfold qOf; rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]; congr 1
    push_cast; ring
  apply mul_left_cancel₀ (n73e_pre_ne hx (u * z9_b x))
  linear_combination h + n33_pre x (u * z9_b x) * n33_FI x (u + z9_b x) * hA +
    n33_pre x (u * z9_b x) * n33_FI x (u + 2 * z9_b x) * hB

/-- **The recursion (B1) of v12** in the direction `1/b`, on the cut plane:
`I(u − 1/b) = e^{2πiu/b}·(p·I(u) + I(u + 1/b))`, `p = e^{−πi/x}` (`n21_p`). -/
theorem n73e_I_B1 (hx : x ∈ slitPlane) (u : ℂ) :
    n33_FI x (u - 1 / z9_b x) =
      cexp (2 * π * I * u / z9_b x) * (n21_p x * n33_FI x u + n33_FI x (u + 1 / z9_b x)) := by
  have hb := n33_b_ne hx
  have hb2 := n33_b_sq hx
  have h := (n58_propQ_i hx (u * z9_b x)).2.2.2.2.1
  have e0 : u * z9_b x / z9_b x = u := by field_simp
  have e1 : (u * z9_b x + 1) / z9_b x = u + 1 / z9_b x := by field_simp
  have e2 : (u * z9_b x - 1) / z9_b x = u - 1 / z9_b x := by field_simp
  simp only [n33_i0, n33_i1, e0, e1, e2, n73e_pre_add] at h
  set E' := cexp (2 * π * I * u / z9_b x)
  have hT : n27_d_T x (u * z9_b x) = n21_p x * E' := by
    unfold n27_d_T; congr 2
    generalize z9_b x = b at hb hb2 ⊢; subst hb2; field_simp
  rw [hT] at h
  have hp : n21_p x ≠ 0 := qOf_ne_zero _
  have hE : E' ≠ 0 := Complex.exp_ne_zero _
  have hpE : n21_p x / (n21_p x * E') = E'⁻¹ := by field_simp
  rw [hpE, show -(π * I * 1) = -(π * I) by ring, Complex.exp_neg, Complex.exp_pi_mul_I] at h
  have hEinv : E' * E'⁻¹ = 1 := mul_inv_cancel₀ hE
  apply mul_left_cancel₀ (n73e_pre_ne hx (u * z9_b x))
  linear_combination E' * h - (n33_pre x (u * z9_b x) * n33_FI x (u - 1 / z9_b x)) * hEinv

/-! ### The kernel-free integral -/

/-- `∫_L e^{−πiy² + 2πvy}/Φ_b(y) dy` along `L = e^{−iδ}(ih₀ + ℝ)`. -/
def n73e_Ifree (δ h₀ : ℝ) (x v : ℂ) : ℂ :=
  ∫ r : ℝ, cexp (-(π * I * (n33_m_y0 δ h₀ + r * cexp (-(δ * I))) ^ 2) +
    2 * π * v * (n33_m_y0 δ h₀ + r * cexp (-(δ * I)))) *
      (n34_e_iPhi x (n33_m_y0 δ h₀ + r * cexp (-(δ * I))) * cexp (-(δ * I)))

/-- Along an admissible line, `∫_L e^{−πiy²+2πvy}/Φ_b = J₀(v) + w̃⁻¹·J₀(v + 1/b)`. -/
theorem n73e_Ifree_eq (hx : x ∈ slitPlane) (ha : n34_l_adm x c₀ k δ h₀) (v : ℂ) :
    n73e_Ifree δ h₀ x v =
      n39_J δ h₀ x c₀ v + (n73e_wt x c₀)⁻¹ * n39_J δ h₀ x c₀ (v + 1 / z9_b x) := by
  have hb := n33_b_ne hx
  unfold n39_J
  rw [← integral_const_mul, ← integral_add (n73e_integrable hx ha v)
    ((n73e_integrable hx ha _).const_mul _)]
  unfold n73e_Ifree
  refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  set y := n33_m_y0 δ h₀ + r * cexp (-(δ * I))
  have hk := n39_ker_ne hx ha r
  simp only [n39_A, n33_m_ker, n73e_wt]
  have e : cexp (-(π * I * y ^ 2) + 2 * π * (v + 1 / z9_b x) * y) =
      cexp (-(π * I * y ^ 2) + 2 * π * v * y) * cexp (2 * π * y / z9_b x) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [e]
  have hK := mul_inv_cancel₀ hk
  linear_combination (-(cexp (-(π * I * y ^ 2) + 2 * π * v * y) * n34_e_iPhi x y *
    cexp (-(δ * I)))) * hK

/-- `F(v + 1/b, n) = −w̃·F(v, n)` for the residue terms `F = 2πi·Res`. -/
lemma n73e_F_shift (hx : x ∈ slitPlane) (v : ℂ) (n : ℤ) :
    n39_F x c₀ (v + 1 / z9_b x) n = -n73e_wt x c₀ * n39_F x c₀ v n := by
  have hb := n33_b_ne hx
  have hs : cexp (2 * π * n34_l_s x c₀ n / z9_b x) = -n73e_wt x c₀ := by
    have e : 2 * π * n34_l_s x c₀ n / z9_b x = 2 * π * I * c₀ / x + π * I + n * (2 * π * I) := by
      unfold n34_l_s; field_simp; ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_add,
      Complex.exp_pi_mul_I, n73e_wt]
    ring
  unfold n39_F n39_R
  have e2 : cexp (-(π * I * n34_l_s x c₀ n ^ 2) + 2 * π * (v + 1 / z9_b x) * n34_l_s x c₀ n) =
      cexp (-(π * I * n34_l_s x c₀ n ^ 2) + 2 * π * v * n34_l_s x c₀ n) *
        cexp (2 * π * n34_l_s x c₀ n / z9_b x) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [e2, hs]
  ring

lemma n73e_Sb_smul (F : ℤ → ℂ) (c : ℂ) (k k' : ℤ) :
    n39_Sb (fun n ↦ c * F n) k k' = c * n39_Sb F k k' := by
  unfold n39_Sb; rw [mul_sub, Finset.mul_sum, Finset.mul_sum]

/-- The kernel-free integral is the same along any two admissible lines (for any strips). -/
theorem n73e_Ifree_indep (hx : x ∈ slitPlane) {k k' : ℤ} {δ h δ' h' : ℝ}
    (h1 : n34_l_adm x c₀ k δ h) (h2 : n34_l_adm x c₀ k' δ' h') (v : ℂ) :
    n73e_Ifree δ h x v = n73e_Ifree δ' h' x v := by
  rw [n73e_Ifree_eq hx h1, n73e_Ifree_eq hx h2]
  have s1 := n39_J_sub hx v h1 h2
  have s2 := n39_J_sub hx (v + 1 / z9_b x) h1 h2
  have hF : n39_F x c₀ (v + 1 / z9_b x) = fun n ↦ -n73e_wt x c₀ * n39_F x c₀ v n :=
    funext fun n ↦ n73e_F_shift hx v n
  rw [hF, n73e_Sb_smul] at s2
  have hw : n73e_wt x c₀ ≠ 0 := n73e_wt_ne
  have : (n73e_wt x c₀)⁻¹ * n73e_wt x c₀ = 1 := inv_mul_cancel₀ hw
  linear_combination s1 + (n73e_wt x c₀)⁻¹ * s2 - n39_Sb (n39_F x c₀ v) k k' * this

/-- Along the line `e^{−iδ}ℝ` through `0` the kernel-free integral is `n29_FI δ x v`. -/
theorem n73e_Ifree_zero (hx : x ∈ slitPlane) (v : ℂ) :
    n73e_Ifree δ 0 x v = n29_FI δ x v := by
  have hy : n33_m_y0 δ 0 = 0 := by simp [n33_m_y0]
  unfold n73e_Ifree n29_FI
  rw [hy]
  rcases lt_trichotomy x.im 0 with hi | hi | hi
  · have h0 : ¬ 0 < x.im := by linarith
    simp only [h0, hi, ↓reduceIte, zero_add]
    unfold n21_I
    refine integral_congr_ae ?_
    filter_upwards [n33_m_ae_N_ne_zero (n29_im_inv_pos hi) 0 (Complex.exp_ne_zero (-(δ * I)))]
      with r hr
    rw [zero_add] at hr
    rw [n34_e_iPhi_lower hi hr, n21_g, div_eq_mul_inv]
    ring
  · simp only [hi, lt_irrefl, ↓reduceIte, zero_add, n29_gI, n34_e_iPhi, mul_one]
    congr 1; ext r; ring_nf
  · simp only [hi, ↓reduceIte, zero_add]
    unfold n21_I
    refine integral_congr_ae ?_
    filter_upwards [n33_m_ae_N_ne_zero hi 0 (Complex.exp_ne_zero (-(δ * I)))] with r hr
    rw [zero_add] at hr
    rw [n34_e_iPhi_upper hi hr, n21_g, div_eq_mul_inv]
    ring

/-- The kernel pole heights at `c₀ = τx`: `h(s_n) = (n + ½ + τ)·h(ib)`. -/
lemma n73e_ht_s_tau (hx : x ∈ slitPlane) (δ τ : ℝ) (n : ℤ) :
    n28_ht δ (n34_l_s x (τ * x) n) = ((n : ℝ) + 1 / 2 + τ) * n28_ht δ (I * z9_b x) := by
  have hx0 := slitPlane_ne_zero hx
  have e : n34_l_s x (τ * x) n = (((n : ℝ) + 1 / 2 + τ : ℝ) : ℂ) * (I * z9_b x) := by
    unfold n34_l_s; push_cast; field_simp
  rw [e, n33_m_ht_smul]

/-- A line of an admissible direction above `−c_b`, avoiding the kernel pole heights at
`c₀ = τx`, is admissible for some strip. -/
lemma n73e_adm_tau (hx : x ∈ slitPlane) (hδ : 0 < δ) (hδ' : δ < π / 2 - |arg (z9_b x)|)
    {h τ : ℝ} (hcb : n28_ht δ (-n34_l_cb x) < h)
    (hn : ∀ n : ℤ, h ≠ ((n : ℝ) + 1 / 2 + τ) * n28_ht δ (I * z9_b x)) :
    ∃ k : ℤ, n34_l_adm x (τ * x) k δ h := by
  set H := n28_ht δ (I * z9_b x)
  have hH : 0 < H := (n33_m_ht_pos (n33_b_ne hx) hδ hδ').1
  set m := Int.floor (h / H - 1 / 2 - τ)
  have hm1 := Int.floor_le (h / H - 1 / 2 - τ)
  have hm2 := Int.lt_floor_add_one (h / H - 1 / 2 - τ)
  refine ⟨m + 1, hδ, hδ', ?_, hcb, ?_⟩
  · rw [n73e_ht_s_tau hx, show ((m + 1 - 1 : ℤ) : ℝ) = m by push_cast; ring]
    have hle : ((m : ℝ) + 1 / 2 + τ) * H ≤ h := by
      have := mul_le_mul_of_nonneg_right hm1 hH.le
      rw [sub_mul, sub_mul, div_mul_cancel₀ _ hH.ne'] at this
      nlinarith
    exact lt_of_le_of_ne hle (fun e ↦ hn m e.symm)
  · rw [n73e_ht_s_tau hx]
    push_cast
    have := mul_lt_mul_of_pos_right hm2 hH
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hH.ne'] at this
    nlinarith

/-- **The kernel-free integral along a line above the poles of `1/Φ_b` is `I`**. -/
theorem n73e_Ifree_FI (hx : x ∈ slitPlane) (hδ : 0 < δ) (hδ' : δ < π / 2 - |arg (z9_b x)|)
    {h : ℝ} (hcb : n28_ht δ (-n34_l_cb x) < h) (v : ℂ) :
    n73e_Ifree δ h x v = n33_FI x v := by
  set H := n28_ht δ (I * z9_b x)
  have hH : 0 < H := (n33_m_ht_pos (n33_b_ne hx) hδ hδ').1
  have h0 := n39_ht_cb_neg hx hδ hδ'
  rw [← (n33_eq hx hδ hδ' v).1, ← n73e_Ifree_zero hx v]
  -- choose `τ` so that neither `h` nor `0` is a kernel pole height at `c₀ = τx`
  have key : ∃ τ : ℝ, (∀ n : ℤ, h ≠ ((n : ℝ) + 1 / 2 + τ) * H) ∧
      ∀ n : ℤ, (0 : ℝ) ≠ ((n : ℝ) + 1 / 2 + τ) * H := by
    by_cases hc : ∃ n₀ : ℤ, h = ((n₀ : ℝ) + 1 / 2 + 0) * H
    · obtain ⟨n₀, hn₀⟩ := hc
      refine ⟨1 / 4, fun n e ↦ ?_, fun n e ↦ ?_⟩
      · rw [hn₀] at e
        have e' := mul_right_cancel₀ hH.ne' e
        have : (4 * n₀ + 2 : ℝ) = 4 * n + 3 := by linarith
        have : (4 * n₀ + 2 : ℤ) = 4 * n + 3 := by exact_mod_cast this
        omega
      · have e' : ((n : ℝ) + 1 / 2 + 1 / 4) = 0 := by
          rcases mul_eq_zero.1 e.symm with h' | h'
          · exact h'
          · exact absurd h' hH.ne'
        have : (4 * n + 3 : ℝ) = 0 := by linarith
        have : (4 * n + 3 : ℤ) = 0 := by exact_mod_cast this
        omega
    · push_neg at hc
      refine ⟨0, fun n e ↦ hc n e, fun n e ↦ ?_⟩
      have e' : ((n : ℝ) + 1 / 2 + 0) = 0 := by
        rcases mul_eq_zero.1 e.symm with h' | h'
        · exact h'
        · exact absurd h' hH.ne'
      have : (2 * n + 1 : ℝ) = 0 := by linarith
      have : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast this
      omega
  obtain ⟨τ, hτ1, hτ2⟩ := key
  obtain ⟨k₁, hk₁⟩ := n73e_adm_tau hx hδ hδ' hcb hτ1
  obtain ⟨k₂, hk₂⟩ := n73e_adm_tau hx hδ hδ' h0 hτ2
  exact n73e_Ifree_indep hx hk₁ hk₂ v

/-- `J₀(v) + w̃⁻¹·J₀(v + 1/b) = I(v)` along every admissible line. -/
theorem n73e_J_add_J (hx : x ∈ slitPlane) (ha : n34_l_adm x c₀ k δ h₀) (v : ℂ) :
    n39_J δ h₀ x c₀ v + (n73e_wt x c₀)⁻¹ * n39_J δ h₀ x c₀ (v + 1 / z9_b x) = n33_FI x v := by
  rw [← n73e_Ifree_eq hx ha, n73e_Ifree_FI hx ha.1 ha.2.1 ha.2.2.2.1]

/-! ### Lemma P57 -/

lemma n73e_zQ (a : ℂ) : cexp (2 * π * I * a) / n73e_Q x * cexp (-(π * I * x) - 2 * π * I * c₀) =
    cexp (2 * π * I * (a - c₀) + π * I * x) := by
  unfold n73e_Q
  rw [div_eq_mul_inv, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; ring

lemma n73e_EzQ (a : ℂ) : n73e_E c₀ * (cexp (2 * π * I * a) / n73e_Q x ^ 2) *
    cexp (-(π * I * (2 * x)) - 2 * π * I * (2 * x) * c₀ / x) =
    cexp (2 * π * I * (a - c₀) + 2 * π * I * x) ∨ x = 0 := by
  by_cases hx0 : x = 0
  · exact Or.inr hx0
  left
  unfold n73e_Q n73e_E
  rw [← Complex.exp_nat_mul, div_eq_mul_inv, ← Complex.exp_neg, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1; field_simp; push_cast; ring

/-- (a) for `i₁`: `L_E·i₁ = 0`. -/
theorem n73e_LE_i1 (hx : x ∈ slitPlane) (a : ℂ) : n73e_LE x c₀ (n73e_i1 x c₀) a = 0 := by
  have hb := n33_b_ne hx
  have hb2 := n33_b_sq hx
  have hx0 := slitPlane_ne_zero hx
  set v := (a - c₀) / z9_b x with hv
  have hvb : v * z9_b x = a - c₀ := by rw [hv]; field_simp
  have hv1 : (a + x - c₀) / z9_b x = v + z9_b x := by
    rw [hv, show a + x - c₀ = (a - c₀) + 1 * x by ring, n73e_div_b hx, one_mul]
  have hv2 : (a + 2 * x - c₀) / z9_b x = v + 2 * z9_b x := by
    rw [hv, show a + 2 * x - c₀ = (a - c₀) + 2 * x by ring, n73e_div_b hx]
  have hT1 := n73e_T_add_x hx0 a
  have hT2 : n73e_T x (a + 2 * x) = n73e_T x a := by
    rw [show a + 2 * x = a + x + x by ring, n73e_T_add_x hx0, hT1]
  have hn2 := n73e_nu_add x a c₀ (2 * x)
  rw [show 2 * π * I * (2 * x) * c₀ / x = 4 * π * I * c₀ by field_simp; ring] at hn2
  have hz1 := n73e_zQ (x := x) (c₀ := c₀) a
  have hz2 : n73e_E c₀ * (cexp (2 * π * I * a) / n73e_Q x ^ 2) *
      cexp (-(π * I * (2 * x)) - 4 * π * I * c₀) =
      cexp (2 * π * I * (a - c₀) + 2 * π * I * x) := by
    unfold n73e_Q n73e_E
    rw [← Complex.exp_nat_mul, div_eq_mul_inv, ← Complex.exp_neg, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hrec := n73e_I_rec hx v
  rw [hvb] at hrec
  unfold n73e_LE n73e_i1
  rw [hv1, hv2, hT1, hT2, n73e_nu_add_x hx0, hn2]
  linear_combination (n39_nu x a c₀ * n73e_wt x c₀ * (n73e_P x)⁻¹ * n73e_T x a) *
    (hrec - n33_FI x (v + z9_b x) * hz1 - n33_FI x (v + 2 * z9_b x) * hz2)

/-- (a) for `i₀`: `L_E·i₀ = 0`. -/
theorem n73e_LE_i0 (hx : x ∈ slitPlane) (a : ℂ) : n73e_LE x c₀ (n73e_i0 x c₀) a = 0 := by
  have hb := n33_b_ne hx
  have hb2 := n33_b_sq hx
  have hx0 := slitPlane_ne_zero hx
  set u := (a - c₀ - 1) / z9_b x with hu
  have hub : u * z9_b x = a - c₀ - 1 := by rw [hu]; field_simp
  have hu1 : (a + x - c₀ - 1) / z9_b x = u + z9_b x := by
    rw [hu, show a + x - c₀ - 1 = (a - c₀ - 1) + 1 * x by ring, n73e_div_b hx, one_mul]
  have hu2 : (a + 2 * x - c₀ - 1) / z9_b x = u + 2 * z9_b x := by
    rw [hu, show a + 2 * x - c₀ - 1 = (a - c₀ - 1) + 2 * x by ring, n73e_div_b hx]
  have hn2 := n73e_nu_add x a c₀ (2 * x)
  rw [show 2 * π * I * (2 * x) * c₀ / x = 4 * π * I * c₀ by field_simp; ring] at hn2
  have hper : ∀ w : ℂ, cexp (2 * π * I * (a - c₀ - 1) + w) = cexp (2 * π * I * (a - c₀) + w) := by
    intro w
    rw [show 2 * π * I * (a - c₀ - 1) + w = 2 * π * I * (a - c₀) + w - 2 * π * I * ((1 : ℤ) : ℂ)
      by push_cast; ring, n29_cexp_shift]
  have hz1 := n73e_zQ (x := x) (c₀ := c₀) a
  have hz2 : n73e_E c₀ * (cexp (2 * π * I * a) / n73e_Q x ^ 2) *
      cexp (-(π * I * (2 * x)) - 4 * π * I * c₀) =
      cexp (2 * π * I * (a - c₀) + 2 * π * I * x) := by
    unfold n73e_Q n73e_E
    rw [← Complex.exp_nat_mul, div_eq_mul_inv, ← Complex.exp_neg, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hrec := n73e_I_rec hx u
  rw [hub, hper, hper] at hrec
  unfold n73e_LE n73e_i0
  rw [show a + x - c₀ - 1 = a + x - c₀ - 1 from rfl, hu1, hu2, n73e_nu_add_x hx0, hn2]
  linear_combination (-(n39_nu x a c₀ * n73e_wt x c₀)) *
    (hrec - n33_FI x (u + z9_b x) * hz1 - n33_FI x (u + 2 * z9_b x) * hz2)

/-- (b), the first relation: `j₀(a + 1) + i₀(a + 1) = j₀(a)`. -/
theorem n73e_P57_b1 (hx : x ∈ slitPlane) (ha : n34_l_adm x c₀ k δ h₀) (a : ℂ) :
    n73e_j0 x c₀ δ h₀ (a + 1) + n73e_i0 x c₀ (a + 1) = n73e_j0 x c₀ δ h₀ a := by
  have hb := n33_b_ne hx
  have h1 : (a + 1 - c₀) / z9_b x = (a - c₀) / z9_b x + 1 / z9_b x := by
    rw [← add_div]; congr 1; ring
  have h2 : (a + 1 - c₀ - 1) / z9_b x = (a - c₀) / z9_b x := by ring_nf
  have hJ := n73e_J_add_J hx ha ((a - c₀) / z9_b x)
  have hw : n73e_wt x c₀ ≠ 0 := n73e_wt_ne
  unfold n73e_j0 n73e_i0
  rw [h1, h2, n73e_nu_add_one]
  have : (n73e_wt x c₀)⁻¹ * n73e_wt x c₀ = 1 := inv_mul_cancel₀ hw
  linear_combination (-(n39_nu x a c₀)) * hJ +
    (n39_nu x a c₀ * n33_FI x ((a - c₀) / z9_b x)) * this

/-- (b), the second relation: `−T·i₀(a + 1) + i₁(a + 1) = i₀(a)`. -/
theorem n73e_P57_b2 (hx : x ∈ slitPlane) (a : ℂ) :
    -n73e_T x a * n73e_i0 x c₀ (a + 1) + n73e_i1 x c₀ (a + 1) = n73e_i0 x c₀ a := by
  have hb := n33_b_ne hx
  have hb2 := n33_b_sq hx
  have hx0 := slitPlane_ne_zero hx
  set v := (a - c₀) / z9_b x with hv
  have h1 : (a + 1 - c₀) / z9_b x = v + 1 / z9_b x := by
    rw [hv, ← add_div]; congr 1; ring
  have h2 : (a + 1 - c₀ - 1) / z9_b x = v := by rw [hv]; ring_nf
  have h3 : (a - c₀ - 1) / z9_b x = v - 1 / z9_b x := by rw [hv]; field_simp
  have hB := n73e_I_B1 hx v
  -- `w̃·e^{2πiv/b}·p = T` and `w̃·e^{2πiv/b} = T·P`
  have hE : n73e_wt x c₀ * cexp (2 * π * I * v / z9_b x) = n73e_T x a * n73e_P x := by
    unfold n73e_wt n73e_T n73e_P
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
    rw [hv]; generalize z9_b x = b at hb hb2 ⊢; subst hb2; field_simp; ring
  have hp : n21_p x * n73e_P x = 1 := by
    unfold n21_p n73e_P qOf; rw [← Complex.exp_add]; field_simp; ring_nf; simp
  have hw : n73e_wt x c₀ ≠ 0 := n73e_wt_ne
  have hP := n73e_P_ne (x := x)
  have hw1 : (n73e_wt x c₀)⁻¹ * n73e_wt x c₀ = 1 := inv_mul_cancel₀ hw
  have hP1 : (n73e_P x)⁻¹ * n73e_P x = 1 := inv_mul_cancel₀ hP
  unfold n73e_i0 n73e_i1
  rw [h1, h2, h3, n73e_nu_add_one, n73e_T_add_one, hB]
  linear_combination n39_nu x a c₀ * (n21_p x * n33_FI x v + n33_FI x (v + 1 / z9_b x)) * hE +
    n39_nu x a c₀ * n73e_T x a * n33_FI x v * hp +
    (-(n73e_T x a * n39_nu x a c₀ * n33_FI x v) - n39_nu x a c₀ * n73e_T x a * n73e_P x *
      n33_FI x (v + 1 / z9_b x) * ((n73e_P x)⁻¹ * n73e_P x)) * hw1 -
    n39_nu x a c₀ * n73e_T x a * n73e_P x * n33_FI x (v + 1 / z9_b x) * hP1

/-- (b), the third relation: `(w̃T/P)·i₀(a + 1) = i₁(a)`. -/
theorem n73e_P57_b3 (a : ℂ) :
    n73e_wt x c₀ * n73e_T x a / n73e_P x * n73e_i0 x c₀ (a + 1) = n73e_i1 x c₀ a := by
  have hw : n73e_wt x c₀ ≠ 0 := n73e_wt_ne
  have h2 : (a + 1 - c₀ - 1) / z9_b x = (a - c₀) / z9_b x := by ring_nf
  unfold n73e_i0 n73e_i1
  rw [h2, n73e_nu_add_one]
  field_simp

/-- The equation `(E_{P², −w̃P})` at `w = −TP²`: `g(−TP²) = 1 − T·g(−T) + (w̃T/P)·g(−T/P²)`
(with `1` replaced by `γ`). -/
lemma n73e_eq_at (γ : ℂ) {g : ℂ → ℂ}
    (hg : ∀ w : ℂ, w ≠ 0 → g w = γ + w / n73e_P x ^ 2 * g (w / n73e_P x ^ 2) +
      -(n73e_wt x c₀ * n73e_P x) * (w / (n73e_P x ^ 2) ^ 2) * g (w / (n73e_P x ^ 2) ^ 2))
    (a : ℂ) :
    g (-(n73e_T x a * n73e_P x ^ 2)) = γ - n73e_T x a * g (-n73e_T x a) +
      n73e_wt x c₀ * n73e_T x a / n73e_P x * g (-n73e_T x a / n73e_P x ^ 2) := by
  have hP := n73e_P_ne (x := x)
  have hT := n73e_T_ne (x := x) a
  have h := hg _ (neg_ne_zero.2 (mul_ne_zero hT (pow_ne_zero 2 hP)))
  have e1 : -(n73e_T x a * n73e_P x ^ 2) / n73e_P x ^ 2 = -n73e_T x a := by field_simp
  have e2 : -(n73e_T x a * n73e_P x ^ 2) / (n73e_P x ^ 2) ^ 2 = -n73e_T x a / n73e_P x ^ 2 := by
    field_simp
  rw [e1, e2] at h
  rw [h]
  field_simp
  ring

/-- (c) for `Φ_y`: if `g` solves `(E_{P², −w̃P})`, then `Φ_y[g]` has period `1` in `a` and
`L_E·Φ_y[g] = 1`. -/
theorem n73e_P57_c_Phi (hx : x ∈ slitPlane) (ha : n34_l_adm x c₀ 0 δ h₀)
    (hP : c₀ + x / 2 ∉ n34_mc_P x) {g : ℂ → ℂ}
    (hg : ∀ w : ℂ, w ≠ 0 → g w = 1 + w / n73e_P x ^ 2 * g (w / n73e_P x ^ 2) +
      -(n73e_wt x c₀ * n73e_P x) * (w / (n73e_P x ^ 2) ^ 2) * g (w / (n73e_P x ^ 2) ^ 2))
    (a : ℂ) :
    n73e_Phi x c₀ δ h₀ g (a + 1) = n73e_Phi x c₀ δ h₀ g a ∧
      n73e_LE x c₀ (n73e_Phi x c₀ δ h₀ g) a = 1 := by
  have hx0 := slitPlane_ne_zero hx
  have hP0 := n73e_P_ne (x := x)
  constructor
  · have h1 := n73e_P57_b1 hx ha a
    have h2 := n73e_P57_b2 (c₀ := c₀) hx a
    have h3 := n73e_P57_b3 (x := x) (c₀ := c₀) a
    have he := n73e_eq_at 1 hg a
    have e1 : -(n73e_T x a * n73e_P x ^ 2) / n73e_P x ^ 2 = -n73e_T x a := by field_simp
    unfold n73e_Phi
    rw [n73e_T_add_one, neg_div, mul_div_assoc, div_self (pow_ne_zero 2 hP0), mul_one]
    linear_combination h1 + g (-n73e_T x a) * h2 + g (-n73e_T x a / n73e_P x ^ 2) * h3 +
      n73e_i0 x c₀ (a + 1) * he
  · have hj := n73e_P56_j0 hx ha hP a
    have hi0 := n73e_LE_i0 (c₀ := c₀) hx a
    have hi1 := n73e_LE_i1 (c₀ := c₀) hx a
    have hT1 := n73e_T_add_x hx0 a
    have hT2 : n73e_T x (a + 2 * x) = n73e_T x a := by
      rw [show a + 2 * x = a + x + x by ring, n73e_T_add_x hx0, hT1]
    unfold n73e_LE at hj hi0 hi1 ⊢
    unfold n73e_Phi
    rw [hT1, hT2]
    linear_combination hj + g (-n73e_T x a) * hi0 + g (-n73e_T x a / n73e_P x ^ 2) * hi1

/-- (c) for `𝒦_y`: if `n` solves `(E_{P², −w̃P})` without the `1`, then `𝒦_y[n]` has period `1`
in `a` and `L_E·𝒦_y[n] = 0`. -/
theorem n73e_P57_c_K (hx : x ∈ slitPlane) {n : ℂ → ℂ}
    (hn : ∀ w : ℂ, w ≠ 0 → n w = 0 + w / n73e_P x ^ 2 * n (w / n73e_P x ^ 2) +
      -(n73e_wt x c₀ * n73e_P x) * (w / (n73e_P x ^ 2) ^ 2) * n (w / (n73e_P x ^ 2) ^ 2))
    (a : ℂ) :
    n73e_K x c₀ n (a + 1) = n73e_K x c₀ n a ∧ n73e_LE x c₀ (n73e_K x c₀ n) a = 0 := by
  have hx0 := slitPlane_ne_zero hx
  have hP0 := n73e_P_ne (x := x)
  constructor
  · have h2 := n73e_P57_b2 (c₀ := c₀) hx a
    have h3 := n73e_P57_b3 (x := x) (c₀ := c₀) a
    have he := n73e_eq_at 0 hn a
    unfold n73e_K
    rw [n73e_T_add_one, neg_div, mul_div_assoc, div_self (pow_ne_zero 2 hP0), mul_one]
    linear_combination n (-n73e_T x a) * h2 + n (-n73e_T x a / n73e_P x ^ 2) * h3 +
      n73e_i0 x c₀ (a + 1) * he
  · have hi0 := n73e_LE_i0 (c₀ := c₀) hx a
    have hi1 := n73e_LE_i1 (c₀ := c₀) hx a
    have hT1 := n73e_T_add_x hx0 a
    have hT2 : n73e_T x (a + 2 * x) = n73e_T x a := by
      rw [show a + 2 * x = a + x + x by ring, n73e_T_add_x hx0, hT1]
    unfold n73e_LE at hi0 hi1 ⊢
    unfold n73e_K
    rw [hT1, hT2]
    linear_combination n (-n73e_T x a) * hi0 + n (-n73e_T x a / n73e_P x ^ 2) * hi1

/-- **Lemma P57** (v88, the relations of the integrals). For `x ∈ ℂ ∖ (−∞, 0]`, a line
admissible for the strip `0` and `κ ∉ P`:
(a) `L_E·j₀ = 1`, `L_E·i₀ = L_E·i₁ = 0`;
(b) `j₀(a + 1) + i₀(a + 1) = j₀(a)`, `−T·i₀(a + 1) + i₁(a + 1) = i₀(a)`,
`(w̃T/P)·i₀(a + 1) = i₁(a)`;
(c) if `g` solves `(E_{P², −w̃P})` then `Φ_y[g]` has period `1` and `L_E·Φ_y[g] = 1`; if `n`
solves it without the `1`, then `𝒦_y[n]` has period `1` and `L_E·𝒦_y[n] = 0`.

Scope: `j₀, i₀, i₁, Φ_y, 𝒦_y` as in the notation block of v88 (`n73e_j0`, `n73e_i0`, `n73e_i1`,
`n73e_Phi`, `n73e_K`), with `ν_y = n39_nu`, `I = n33_FI` (Proposition E of v30) and `J₀` along
the given line; the condition `κ ∉ Σ(x)` enters as the existence of that line (as in
`n73e_lemmaP56`); `κ ∉ P` (the poles of `ν_y`) is used only for `j₀` and `Φ_y`. The equation of
`g` is assumed at all `w ≠ 0` (meromorphy of `g` is not needed). (b) holds for lines admissible
for any strip.
[formalises: v88 Lemma P57] -/
theorem n73e_lemmaP57 (hx : x ∈ slitPlane) (ha : n34_l_adm x c₀ 0 δ h₀)
    (hP : c₀ + x / 2 ∉ n34_mc_P x) :
    (∀ a, n73e_LE x c₀ (n73e_j0 x c₀ δ h₀) a = 1 ∧ n73e_LE x c₀ (n73e_i0 x c₀) a = 0 ∧
      n73e_LE x c₀ (n73e_i1 x c₀) a = 0) ∧
    (∀ a, n73e_j0 x c₀ δ h₀ (a + 1) + n73e_i0 x c₀ (a + 1) = n73e_j0 x c₀ δ h₀ a ∧
      -n73e_T x a * n73e_i0 x c₀ (a + 1) + n73e_i1 x c₀ (a + 1) = n73e_i0 x c₀ a ∧
      n73e_wt x c₀ * n73e_T x a / n73e_P x * n73e_i0 x c₀ (a + 1) = n73e_i1 x c₀ a) ∧
    (∀ g : ℂ → ℂ, (∀ w : ℂ, w ≠ 0 → g w = 1 + w / n73e_P x ^ 2 * g (w / n73e_P x ^ 2) +
      -(n73e_wt x c₀ * n73e_P x) * (w / (n73e_P x ^ 2) ^ 2) * g (w / (n73e_P x ^ 2) ^ 2)) →
      ∀ a, n73e_Phi x c₀ δ h₀ g (a + 1) = n73e_Phi x c₀ δ h₀ g a ∧
        n73e_LE x c₀ (n73e_Phi x c₀ δ h₀ g) a = 1) ∧
    (∀ n : ℂ → ℂ, (∀ w : ℂ, w ≠ 0 → n w = 0 + w / n73e_P x ^ 2 * n (w / n73e_P x ^ 2) +
      -(n73e_wt x c₀ * n73e_P x) * (w / (n73e_P x ^ 2) ^ 2) * n (w / (n73e_P x ^ 2) ^ 2)) →
      ∀ a, n73e_K x c₀ n (a + 1) = n73e_K x c₀ n a ∧ n73e_LE x c₀ (n73e_K x c₀ n) a = 0) :=
  ⟨fun a ↦ ⟨n73e_P56_j0 hx ha hP a, n73e_LE_i0 hx a, n73e_LE_i1 hx a⟩,
    fun a ↦ ⟨n73e_P57_b1 hx ha a, n73e_P57_b2 hx a, n73e_P57_b3 a⟩,
    fun _ hg a ↦ n73e_P57_c_Phi hx ha hP hg a, fun _ hn a ↦ n73e_P57_c_K hx hn a⟩

end MockTheta.N73
