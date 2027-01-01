module

public import MockTheta.N39Line
public import MockTheta.N39Res
import Mathlib.Tactic

/-!
# Lemma L (iii), (iv) on the whole cut plane, by the identity theorem

For two lines admissible for strips `k`, `k′` at `(x, c₀)`, `x ∈ ℂ \ (−∞, 0]`:
`J_k(v) − J_{k′}(v) = 2πi·(Σ_{k≤n<k′} Res_{s_n} − Σ_{k′≤n<k} Res_{s_n})` (`n39_J_sub`).

For `Im x > 0` this is Lemma L (iii), (iv) (`n34_l_lemmaL_iii`, `n34_l_lemmaL_iv`). Both sides are
holomorphic in `((x, c₀), v)` on the open set where both lines are admissible (`n39_J_diff`,
`n39_R_diff`). Writing `b = √x = e^{σ + iβ}` and `κ/b = w`, the heights of the kernel poles are
`Re(w e^{iδ}) + n·Re(b e^{iδ})`; keeping the relative position of the two lines among the kernel
poles fixed, `w` is a continuous function of `(σ, β)` (two directions `δ ≠ δ′` determine `w`).
If the second line has `h₀′ ≥ 0`, the only remaining condition, `h(−c_b) < h₀`, holds along a
path that first moves `σ` (towards `+∞` or `−∞`) and then `β` to a positive value
(`n39_pp_mem`). The path joins the point to the upper half plane inside the domain, and the
identity theorem along preconnected sets (`eventuallyEq_of_isPreconnected`) carries the identity
over. Two arbitrary lines are compared through a third one with `h₀ ≥ 0` and another direction
(`n39_exists_chart`).
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N39

open MockTheta.Z9 MockTheta.N28 MockTheta.N29 MockTheta.N33 MockTheta.N34 QSeries.Analytic

/-! ### The sums of residues -/

/-- `Σ_{k≤n<k′} F n − Σ_{k′≤n<k} F n`. -/
def n39_Sb (F : ℤ → ℂ) (k k' : ℤ) : ℂ :=
  ∑ n ∈ Finset.Ico k k', F n - ∑ n ∈ Finset.Ico k' k, F n

/-- `Σ_{0≤n<k} F n`, read as `−Σ_{k≤n<0} F n` for `k < 0` (as `n34_mc_tsum`). -/
def n39_T (F : ℤ → ℂ) (k : ℤ) : ℂ :=
  if 0 ≤ k then ∑ n ∈ Finset.Ico 0 k, F n else -∑ n ∈ Finset.Ico k 0, F n

lemma n39_T_sub (F : ℤ → ℂ) {k k' : ℤ} (hk : k ≤ k') :
    n39_T F k' - n39_T F k = ∑ n ∈ Finset.Ico k k', F n := by
  unfold n39_T
  by_cases h0 : 0 ≤ k
  · simp only [h0.trans hk, h0, ↓reduceIte, ← n34_mc_sum_cons F h0 hk]; ring
  · by_cases h1 : 0 ≤ k'
    · simp only [h1, h0, ↓reduceIte, ← n34_mc_sum_cons F (not_le.1 h0).le h1]; ring
    · simp only [h1, h0, ↓reduceIte, ← n34_mc_sum_cons F hk (not_le.1 h1).le]; ring

lemma n39_Sb_eq (F : ℤ → ℂ) (k k' : ℤ) : n39_Sb F k k' = n39_T F k' - n39_T F k := by
  unfold n39_Sb
  rcases le_total k k' with h | h
  · rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty, sub_zero, n39_T_sub F h]
  · rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty, zero_sub, ← n39_T_sub F h]; ring

lemma n39_tsum_eq (x a c₀ : ℂ) (k : ℤ) :
    n34_mc_tsum x a c₀ k = n39_T (fun n ↦ n34_l_t x a c₀ n) k := rfl

/-- The residue terms `2πi·Res_{s_n}`. -/
def n39_F (x c₀ v : ℂ) (n : ℤ) : ℂ := 2 * π * I * n39_R x c₀ v n

/-! ### The upper half plane -/

/-- Lemma L (iii), (iv) for `Im x > 0`, for two arbitrary admissible lines. -/
theorem n39_J_sub_upper {x c₀ : ℂ} (hx : 0 < x.im) (v : ℂ) {k k' : ℤ} {δ h δ' h' : ℝ}
    (h1 : n34_l_adm x c₀ k δ h) (h2 : n34_l_adm x c₀ k' δ' h') :
    n39_J δ h x c₀ v - n39_J δ' h' x c₀ v = n39_Sb (n39_F x c₀ v) k k' := by
  rw [n39_J_upper hx, n39_J_upper hx]
  have hF : ∀ n, n39_F x c₀ v n = 2 * π * I * n34_l_R x c₀ v n := fun n ↦ by
    rw [n39_F, n39_R_upper hx]
  unfold n39_Sb
  simp only [hF]
  rcases le_total k k' with hk | hk
  · obtain ⟨h₁, ha⟩ := n34_l_g_adm_mono hx h1 k' hk
    rw [Finset.Ico_eq_empty_of_le hk, Finset.sum_empty, sub_zero,
      n34_l_lemmaL_iii hx c₀ v h2 ha]
    exact (n34_l_lemmaL_iv hx c₀ v hk h1 ha).2.1
  · obtain ⟨h₁, ha⟩ := n34_l_g_adm_mono hx h2 k hk
    rw [Finset.Ico_eq_empty_of_le hk, Finset.sum_empty, zero_sub,
      n34_l_lemmaL_iii hx c₀ v h1 ha, ← (n34_l_lemmaL_iv hx c₀ v hk h2 ha).2.1]
    ring

/-! ### Coordinates `b = e^{σ + iβ}` -/

/-- `b = e^σ·e^{iβ}`. -/
def n39_bb (σ β : ℝ) : ℂ := (Real.exp σ : ℂ) * cexp (β * I)

/-- The solution `w` of `Re(w e^{iδ}) = u₁`, `Re(w e^{iδ′}) = u₂`. -/
def n39_w (δ δ' u₁ u₂ : ℝ) : ℂ :=
  (((u₂ * Real.sin δ - u₁ * Real.sin δ') / Real.sin (δ - δ') : ℝ) : ℂ) +
    (((u₂ * Real.cos δ - u₁ * Real.cos δ') / Real.sin (δ - δ') : ℝ) : ℂ) * I

lemma n39_re_mul_exp (z : ℂ) (δ : ℝ) :
    (z * cexp (δ * I)).re = z.re * Real.cos δ - z.im * Real.sin δ := by
  simp [Complex.mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]

lemma n39_w_re1 {δ δ' : ℝ} (hD : Real.sin (δ - δ') ≠ 0) (u₁ u₂ : ℝ) :
    (n39_w δ δ' u₁ u₂ * cexp (δ * I)).re = u₁ := by
  rw [n39_re_mul_exp]
  simp only [n39_w, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, add_im, mul_im, zero_add]
  field_simp
  rw [Real.sin_sub]
  ring

lemma n39_w_re2 {δ δ' : ℝ} (hD : Real.sin (δ - δ') ≠ 0) (u₁ u₂ : ℝ) :
    (n39_w δ δ' u₁ u₂ * cexp (δ' * I)).re = u₂ := by
  rw [n39_re_mul_exp]
  simp only [n39_w, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, add_im, mul_im, zero_add]
  field_simp
  rw [Real.sin_sub]
  ring

lemma n39_w_eq {δ δ' : ℝ} (hD : Real.sin (δ - δ') ≠ 0) (z : ℂ) :
    n39_w δ δ' (z * cexp (δ * I)).re (z * cexp (δ' * I)).re = z := by
  rw [n39_re_mul_exp, n39_re_mul_exp]
  apply Complex.ext
  · simp only [n39_w, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero]
    field_simp
    rw [Real.sin_sub]
    ring
  · simp only [n39_w, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
      zero_add]
    field_simp
    rw [Real.sin_sub]
    ring

lemma n39_bb_re_mul (σ β δ : ℝ) :
    (n39_bb σ β * cexp (δ * I)).re = Real.exp σ * Real.cos (β + δ) := by
  have e : n39_bb σ β * cexp (δ * I) = (Real.exp σ : ℂ) * cexp (((β + δ : ℝ)) * I) := by
    rw [n39_bb, mul_assoc, ← Complex.exp_add]; push_cast; ring_nf
  rw [e, Complex.re_ofReal_mul, exp_ofReal_mul_I_re]

lemma n39_bb_inv (σ β : ℝ) : (n39_bb σ β)⁻¹ = n39_bb (-σ) (-β) := by
  rw [n39_bb, n39_bb, mul_inv, ← Complex.ofReal_inv, ← Real.exp_neg, ← Complex.exp_neg]
  push_cast; ring_nf

lemma n39_bb_re_pos (σ : ℝ) {β : ℝ} (hβ : |β| < π / 2) : 0 < (n39_bb σ β).re := by
  have h := n39_bb_re_mul σ β 0
  rw [ofReal_zero, zero_mul, Complex.exp_zero, mul_one, add_zero] at h
  rw [h]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le β],
    by linarith [le_abs_self β]⟩)

lemma n39_sq_slit {b : ℂ} (hb : 0 < b.re) : b ^ 2 ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases h : b.im = 0
  · left; rw [sq, mul_re, h]; nlinarith
  · right; rw [sq, mul_im]; intro h0
    have : 2 * b.re * b.im = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · exact h h1

lemma n39_b_of_sq {b : ℂ} (hb : 0 < b.re) : z9_b (b ^ 2) = b := by
  have hs := n39_sq_slit hb
  have h1 := n33_b_sq hs
  have h2 := n33_b_re_pos hs
  have h3 : (z9_b (b ^ 2) - b) * (z9_b (b ^ 2) + b) = 0 := by linear_combination h1
  rcases mul_eq_zero.1 h3 with h | h
  · linear_combination h
  · exfalso
    have := congrArg Complex.re h
    simp only [add_re, zero_re] at this
    linarith

lemma n39_arg_bb (σ : ℝ) {β : ℝ} (hβ : |β| < π / 2) : arg (n39_bb σ β) = β := by
  rw [n39_bb, arg_real_mul _ (Real.exp_pos σ), exp_mul_I]
  exact arg_cos_add_sin_mul_I ⟨by linarith [neg_abs_le β, Real.pi_pos],
    by linarith [le_abs_self β, Real.pi_pos]⟩

lemma n39_ht_I (δ : ℝ) (z : ℂ) : n28_ht δ (I * z) = (z * cexp (δ * I)).re := by
  rw [n28_ht, mul_assoc, I_mul_im]

lemma n39_ht_cb_bb (δ σ : ℝ) {β : ℝ} (hβ : |β| < π / 2) :
    n28_ht δ (-n34_l_cb (n39_bb σ β ^ 2)) =
      -(Real.exp σ * Real.cos (β + δ) + Real.exp (-σ) * Real.cos (-β + δ)) / 2 := by
  have hb := n39_b_of_sq (n39_bb_re_pos σ hβ)
  have e : -n34_l_cb (n39_bb σ β ^ 2) =
      I * (((-(1 / 2) : ℝ) : ℂ) * (n39_bb σ β + (n39_bb σ β)⁻¹)) := by
    rw [n34_l_cb, hb]; push_cast; ring
  rw [e, n39_ht_I, mul_assoc, Complex.re_ofReal_mul, add_mul, add_re, n39_bb_re_mul,
    n39_bb_inv, n39_bb_re_mul]
  ring

lemma n39_s_bb (σ : ℝ) {β : ℝ} (hβ : |β| < π / 2) (w : ℂ) (n : ℤ) :
    n34_l_s (n39_bb σ β ^ 2) (n39_bb σ β * w - n39_bb σ β ^ 2 / 2) n =
      I * (w + n * n39_bb σ β) := by
  have hre := n39_bb_re_pos σ hβ
  have hb0 : n39_bb σ β ≠ 0 := fun h ↦ by rw [h, zero_re] at hre; exact lt_irrefl _ hre
  rw [n34_l_s, n39_b_of_sq hre]
  field_simp
  ring

lemma n39_ht_s_bb (δ σ : ℝ) {β : ℝ} (hβ : |β| < π / 2) (w : ℂ) (n : ℤ) :
    n28_ht δ (n34_l_s (n39_bb σ β ^ 2) (n39_bb σ β * w - n39_bb σ β ^ 2 / 2) n) =
      (w * cexp (δ * I)).re + n * (n39_bb σ β * cexp (δ * I)).re := by
  rw [n39_s_bb σ hβ, n39_ht_I, add_mul, add_re, mul_assoc]
  simp only [mul_re, intCast_re, intCast_im, zero_mul, sub_zero]

/-! ### The path -/

/-- The point of the path at `(σ, β)`: `x = b²`, `c₀ = bw − b²/2`, with `w` chosen so that the
two lines keep their relative positions `θ₁`, `θ₂` among the kernel poles. -/
def n39_pw (δ δ' h h' : ℝ) (k k' : ℤ) (θ₁ θ₂ σ β : ℝ) : ℂ :=
  n39_w δ δ' (h + (θ₁ - k) * (n39_bb σ β * cexp (δ * I)).re)
    (h' + (θ₂ - k') * (n39_bb σ β * cexp (δ' * I)).re)

/-- `((x, c₀), v)` on the path. -/
def n39_pp (δ δ' h h' : ℝ) (k k' : ℤ) (θ₁ θ₂ : ℝ) (v : ℂ) (σ β : ℝ) : (ℂ × ℂ) × ℂ :=
  ((n39_bb σ β ^ 2, n39_bb σ β * n39_pw δ δ' h h' k k' θ₁ θ₂ σ β - n39_bb σ β ^ 2 / 2), v)

lemma n39_adm_strip {δ h : ℝ} {k : ℤ} {x c₀ : ℂ} {A u θ : ℝ} (hA : 0 < A)
    (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hs : ∀ n : ℤ, n28_ht δ (n34_l_s x c₀ n) = u + n * A) (hu : u = h + (θ - k) * A) :
    n28_ht δ (n34_l_s x c₀ (k - 1)) < h ∧ h < n28_ht δ (n34_l_s x c₀ k) := by
  rw [hs, hs, hu]
  push_cast
  constructor <;> nlinarith [hθ.1, hθ.2]

/-- The points of the path lie in the domain where both lines are admissible. -/
theorem n39_pp_mem {δ δ' h h' : ℝ} {k k' : ℤ} {θ₁ θ₂ : ℝ} (v : ℂ) {σ β : ℝ}
    (hδ : 0 < δ) (hδ' : 0 < δ') (hD : Real.sin (δ - δ') ≠ 0) (hh' : 0 ≤ h')
    (hθ₁ : θ₁ ∈ Ioo (0 : ℝ) 1) (hθ₂ : θ₂ ∈ Ioo (0 : ℝ) 1)
    (hβ : |β| < π / 2 - δ) (hβ' : |β| < π / 2 - δ')
    (hcb : -(2 * h) < Real.exp σ * Real.cos (β + δ) + Real.exp (-σ) * Real.cos (-β + δ)) :
    (n39_pp δ δ' h h' k k' θ₁ θ₂ v σ β).1.1 ∈ slitPlane ∧
      n34_l_adm (n39_pp δ δ' h h' k k' θ₁ θ₂ v σ β).1.1 (n39_pp δ δ' h h' k k' θ₁ θ₂ v σ β).1.2
        k δ h ∧
      n34_l_adm (n39_pp δ δ' h h' k k' θ₁ θ₂ v σ β).1.1 (n39_pp δ δ' h h' k k' θ₁ θ₂ v σ β).1.2
        k' δ' h' := by
  have hβ2 : |β| < π / 2 := by linarith
  have hre := n39_bb_re_pos σ hβ2
  have hs := n39_sq_slit hre
  have harg : |arg (z9_b (n39_bb σ β ^ 2))| = |β| := by rw [n39_b_of_sq hre, n39_arg_bb σ hβ2]
  have hcos : ∀ {d : ℝ}, 0 < d → |β| < π / 2 - d → 0 < Real.exp σ * Real.cos (β + d) := by
    intro d hd hb
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le β],
      by linarith [le_abs_self β]⟩)
  simp only [n39_pp]
  set w := n39_pw δ δ' h h' k k' θ₁ θ₂ σ β
  have hw1 : (w * cexp (δ * I)).re = h + (θ₁ - k) * (n39_bb σ β * cexp (δ * I)).re :=
    n39_w_re1 hD _ _
  have hw2 : (w * cexp (δ' * I)).re = h' + (θ₂ - k') * (n39_bb σ β * cexp (δ' * I)).re :=
    n39_w_re2 hD _ _
  have hA := hcos hδ hβ
  have hA' := hcos hδ' hβ'
  rw [← n39_bb_re_mul] at hA hA'
  refine ⟨hs, ⟨hδ, by rw [harg]; exact (by linarith), ?_⟩, ⟨hδ', by rw [harg]; linarith, ?_⟩⟩
  · obtain ⟨s1, s2⟩ := n39_adm_strip hA hθ₁ (n39_ht_s_bb δ σ hβ2 w) hw1
    refine ⟨s1, ?_, s2⟩
    rw [n39_ht_cb_bb δ σ hβ2]
    linarith
  · obtain ⟨s1, s2⟩ := n39_adm_strip hA' hθ₂ (n39_ht_s_bb δ' σ hβ2 w) hw2
    refine ⟨s1, ?_, s2⟩
    have := n39_ht_cb_neg hs hδ' (by rw [harg]; linarith)
    linarith

lemma n39_pp_cont (δ δ' h h' : ℝ) (k k' : ℤ) (θ₁ θ₂ : ℝ) (v : ℂ) :
    Continuous fun q : ℝ × ℝ ↦ n39_pp δ δ' h h' k k' θ₁ θ₂ v q.1 q.2 := by
  unfold n39_pp n39_pw n39_w n39_bb
  fun_prop

/-- The real inequality behind the radial part of the path. -/
lemma n39_radial {P Q σ₀ σ : ℝ} (_hP : 0 < P) (hQ : 0 < Q)
    (hdir : (Q * Real.exp (-σ₀) ≤ P * Real.exp σ₀ ∧ σ₀ ≤ σ) ∨
      (P * Real.exp σ₀ < Q * Real.exp (-σ₀) ∧ σ ≤ σ₀)) :
    Real.exp σ₀ * P + Real.exp (-σ₀) * Q ≤ Real.exp σ * P + Real.exp (-σ) * Q := by
  have key : Real.exp σ * P + Real.exp (-σ) * Q - (Real.exp σ₀ * P + Real.exp (-σ₀) * Q) =
      (Real.exp σ - Real.exp σ₀) * (P - Q * Real.exp (-σ) * Real.exp (-σ₀)) := by
    have e1 : Real.exp (-σ) * Real.exp σ = 1 := by rw [← Real.exp_add]; simp
    have e2 : Real.exp (-σ₀) * Real.exp σ₀ = 1 := by rw [← Real.exp_add]; simp
    linear_combination (Q * Real.exp (-σ₀)) * e1 - (Q * Real.exp (-σ)) * e2
  have e0 : Real.exp (-σ₀) * Real.exp σ₀ = 1 := by rw [← Real.exp_add]; simp
  rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have a1 : 0 ≤ Real.exp σ - Real.exp σ₀ := sub_nonneg.2 (Real.exp_le_exp.2 h2)
    have a2 : Real.exp (-σ) ≤ Real.exp (-σ₀) := Real.exp_le_exp.2 (by linarith)
    have a3 : 0 ≤ P - Q * Real.exp (-σ) * Real.exp (-σ₀) := by
      have : Q * Real.exp (-σ) * Real.exp (-σ₀) ≤ Q * Real.exp (-σ₀) * Real.exp (-σ₀) := by
        gcongr
      have h1' : Q * Real.exp (-σ₀) * Real.exp (-σ₀) ≤ P * Real.exp σ₀ * Real.exp (-σ₀) := by
        gcongr
      have : P * Real.exp σ₀ * Real.exp (-σ₀) = P := by
        rw [mul_assoc, mul_comm (Real.exp σ₀), e0, mul_one]
      linarith
    nlinarith [mul_nonneg a1 a3]
  · have a1 : Real.exp σ - Real.exp σ₀ ≤ 0 := sub_nonpos.2 (Real.exp_le_exp.2 h2)
    have a2 : Real.exp (-σ₀) ≤ Real.exp (-σ) := Real.exp_le_exp.2 (by linarith)
    have a3 : P - Q * Real.exp (-σ) * Real.exp (-σ₀) ≤ 0 := by
      have : Q * Real.exp (-σ₀) * Real.exp (-σ₀) ≤ Q * Real.exp (-σ) * Real.exp (-σ₀) := by
        gcongr
      have h1' : P * Real.exp σ₀ * Real.exp (-σ₀) < Q * Real.exp (-σ₀) * Real.exp (-σ₀) := by
        gcongr
      have : P * Real.exp σ₀ * Real.exp (-σ₀) = P := by
        rw [mul_assoc, mul_comm (Real.exp σ₀), e0, mul_one]
      linarith
    nlinarith [mul_nonneg_of_nonpos_of_nonpos a1 a3]

lemma n39_cos_ge {β d μ : ℝ} (hd : 0 ≤ d) (hβ : |β| ≤ μ) (hμ : μ + d < π / 2) :
    Real.cos (μ + d) ≤ Real.cos (β + d) ∧ Real.cos (μ + d) ≤ Real.cos (-β + d) := by
  have hμ0 : 0 ≤ μ := (abs_nonneg β).trans hβ
  have hpi := Real.pi_pos
  constructor
  · rw [← Real.cos_abs (β + d)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
      (by rw [abs_le]; constructor <;> linarith [abs_le.1 hβ])
  · rw [← Real.cos_abs (-β + d)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
      (by rw [abs_le]; constructor <;> linarith [abs_le.1 hβ])

/-! ### Lemma L (iii), (iv) on the cut plane -/

/-- The difference of the two sides of Lemma L (iii), (iv). -/
def n39_E (k k' : ℤ) (δ h δ' h' : ℝ) (q : (ℂ × ℂ) × ℂ) : ℂ :=
  n39_J δ h q.1.1 q.1.2 q.2 - n39_J δ' h' q.1.1 q.1.2 q.2 -
    n39_Sb (n39_F q.1.1 q.1.2 q.2) k k'

/-- The domain where both lines are admissible. -/
def n39_U (k k' : ℤ) (δ h δ' h' : ℝ) : Set ((ℂ × ℂ) × ℂ) :=
  {q | q.1.1 ∈ slitPlane ∧ n34_l_adm q.1.1 q.1.2 k δ h ∧ n34_l_adm q.1.1 q.1.2 k' δ' h'}

lemma n39_U_open (k k' : ℤ) (δ h δ' h' : ℝ) : IsOpen (n39_U k k' δ h δ' h') := by
  have e : n39_U k k' δ h δ' h' =
      (Prod.fst ⁻¹' {p : ℂ × ℂ | p.1 ∈ slitPlane ∧ n34_l_adm p.1 p.2 k δ h}) ∩
      (Prod.fst ⁻¹' {p : ℂ × ℂ | p.1 ∈ slitPlane ∧ n34_l_adm p.1 p.2 k' δ' h'}) := by
    ext q; simp only [n39_U, mem_inter_iff, mem_preimage, mem_ofPred_eq]; tauto
  rw [e]
  exact ((n39_dom_open k δ h).preimage continuous_fst).inter
    ((n39_dom_open k' δ' h').preimage continuous_fst)

lemma n39_E_diff (k k' : ℤ) (δ h δ' h' : ℝ) :
    DifferentiableOn ℂ (n39_E k k' δ h δ' h') (n39_U k k' δ h δ' h') := by
  intro q hq
  obtain ⟨hx, h1, h2⟩ := hq
  have hU := (n39_U_open k k' δ h δ' h').mem_nhds (show q ∈ n39_U k k' δ h δ' h' from ⟨hx, h1, h2⟩)
  have hJ1 : DifferentiableAt ℂ (fun q : (ℂ × ℂ) × ℂ ↦ n39_J δ h q.1.1 q.1.2 q.2) q :=
    (n39_J_diff k δ h).differentiableAt (((n39_dom_open k δ h).prod isOpen_univ).mem_nhds
      ⟨⟨hx, h1⟩, mem_univ _⟩)
  have hJ2 : DifferentiableAt ℂ (fun q : (ℂ × ℂ) × ℂ ↦ n39_J δ' h' q.1.1 q.1.2 q.2) q :=
    (n39_J_diff k' δ' h').differentiableAt (((n39_dom_open k' δ' h').prod isOpen_univ).mem_nhds
      ⟨⟨hx, h2⟩, mem_univ _⟩)
  have hS : DifferentiableAt ℂ (fun q : (ℂ × ℂ) × ℂ ↦ n39_Sb (n39_F q.1.1 q.1.2 q.2) k k') q := by
    unfold n39_Sb n39_F
    refine DifferentiableAt.sub (DifferentiableAt.fun_sum fun n hn ↦ ?_)
      (DifferentiableAt.fun_sum fun n hn ↦ ?_)
    · rw [Finset.mem_Ico] at hn
      exact (n39_R_diff n hx (n39_s_good hx h1 hn.1)).const_mul _
    · rw [Finset.mem_Ico] at hn
      exact (n39_R_diff n hx (n39_s_good hx h2 hn.1)).const_mul _
  exact ((hJ1.sub hJ2).sub hS).differentiableWithinAt

/-- **Lemma L (iii), (iv) on the cut plane, against a line with `h₀′ ≥ 0` of another
direction.** -/
theorem n39_J_sub_pos {x c₀ : ℂ} (hx : x ∈ slitPlane) (v : ℂ) {k k' : ℤ} {δ h δ' h' : ℝ}
    (h1 : n34_l_adm x c₀ k δ h) (h2 : n34_l_adm x c₀ k' δ' h') (hh' : 0 ≤ h') (hne : δ ≠ δ') :
    n39_J δ h x c₀ v - n39_J δ' h' x c₀ v = n39_Sb (n39_F x c₀ v) k k' := by
  have hpi := Real.pi_pos
  have hδ := h1.1
  have hδb := h1.2.1
  have hδ' := h2.1
  have hδb' := h2.2.1
  have hD : Real.sin (δ - δ') ≠ 0 := by
    intro h0
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := Real.sin_neg_of_neg_of_neg_pi_lt (x := δ - δ') (by linarith) (by
        linarith [abs_nonneg (arg (z9_b x))])
      linarith
    · have := Real.sin_pos_of_pos_of_lt_pi (x := δ - δ') (by linarith) (by
        linarith [abs_nonneg (arg (z9_b x))])
      linarith
  set b := z9_b x with hbdef
  have hb0 : b ≠ 0 := n33_b_ne hx
  set σ₀ := Real.log ‖b‖
  set β₀ := arg b
  have hbb : n39_bb σ₀ β₀ = b := by
    rw [n39_bb, Real.exp_log (norm_pos_iff.2 hb0)]
    exact norm_mul_exp_arg_mul_I b
  set w₀ := (c₀ + x / 2) / b
  have hx2 : b ^ 2 = x := n33_b_sq hx
  have hc₀ : c₀ = b * w₀ - b ^ 2 / 2 := by
    simp only [w₀]; field_simp; rw [hx2]; ring
  have hβ₀ : |β₀| < π / 2 := by linarith
  have hsx : ∀ (d : ℝ) (n : ℤ), n28_ht d (n34_l_s x c₀ n) =
      (w₀ * cexp (d * I)).re + n * (b * cexp (d * I)).re := by
    intro d n
    have := n39_ht_s_bb d σ₀ hβ₀ w₀ n
    rwa [hbb, ← hc₀, hx2] at this
  set A := (b * cexp (δ * I)).re
  set A' := (b * cexp (δ' * I)).re
  have hA : 0 < A := by
    have := (n33_m_ht_pos hb0 hδ hδb).1
    rwa [n39_ht_I] at this
  have hA' : 0 < A' := by
    have := (n33_m_ht_pos hb0 hδ' hδb').1
    rwa [n39_ht_I] at this
  -- the relative positions
  set θ₁ := (n28_ht δ (n34_l_s x c₀ k) - h) / A
  set θ₂ := (n28_ht δ' (n34_l_s x c₀ k') - h') / A'
  have hθ₁ : θ₁ ∈ Ioo (0 : ℝ) 1 := by
    have e1 := hsx δ (k - 1)
    have e2 := hsx δ k
    have a1 := h1.2.2.1
    have a2 := h1.2.2.2.2
    push_cast at e1
    constructor
    · exact div_pos (by linarith) hA
    · rw [div_lt_one hA]; nlinarith
  have hθ₂ : θ₂ ∈ Ioo (0 : ℝ) 1 := by
    have e1 := hsx δ' (k' - 1)
    have e2 := hsx δ' k'
    have a1 := h2.2.2.1
    have a2 := h2.2.2.2.2
    push_cast at e1
    constructor
    · exact div_pos (by linarith) hA'
    · rw [div_lt_one hA']; nlinarith
  have hstart : n39_pp δ δ' h h' k k' θ₁ θ₂ v σ₀ β₀ = ((x, c₀), v) := by
    have hu1 : h + (θ₁ - k) * A = (w₀ * cexp (δ * I)).re := by
      simp only [θ₁]; field_simp; rw [hsx δ k]; ring
    have hu2 : h' + (θ₂ - k') * A' = (w₀ * cexp (δ' * I)).re := by
      simp only [θ₂]; field_simp; rw [hsx δ' k']; ring
    simp only [n39_pp, n39_pw, hbb]
    rw [hu1, hu2, n39_w_eq hD, ← hc₀, hx2]
  -- the path
  set γ₀ := π / 2 - max δ δ'
  have hβγ : |β₀| < γ₀ := by
    simp only [γ₀]
    rcases le_total δ δ' with hm | hm
    · rw [max_eq_right hm]; linarith
    · rw [max_eq_left hm]; linarith
  have hγ0 : 0 < γ₀ := (abs_nonneg _).trans_lt hβγ
  have hγδ : γ₀ ≤ π / 2 - δ := by simp only [γ₀]; linarith [le_max_left δ δ']
  have hγδ' : γ₀ ≤ π / 2 - δ' := by simp only [γ₀]; linarith [le_max_right δ δ']
  set β₁ := γ₀ / 2
  have hβ₁ : 0 < β₁ := by positivity
  set μ := max |β₀| β₁
  have hμ : μ < γ₀ := max_lt hβγ (by simp only [β₁]; linarith)
  set c := Real.cos (μ + δ)
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [le_max_right |β₀| β₁], by linarith⟩
  set P := Real.cos (β₀ + δ)
  set Q := Real.cos (-β₀ + δ)
  have hPQ := n39_cos_ge hδ.le (le_max_left |β₀| β₁) (by linarith)
  have hP : 0 < P := hc.trans_le hPQ.1
  have hQ : 0 < Q := hc.trans_le hPQ.2
  have hcb0 : -(2 * h) < Real.exp σ₀ * P + Real.exp (-σ₀) * Q := by
    have e := n39_ht_cb_bb δ σ₀ hβ₀
    rw [hbb, hx2] at e
    have := h1.2.2.2.1
    rw [e] at this
    linarith
  set L := |σ₀| + |2 * h| / c + 1
  have hL : |2 * h| / c + 1 ≤ L - |σ₀| := by simp only [L]; linarith
  have hLpos : 0 < L := by
    have := div_nonneg (abs_nonneg (2 * h)) hc.le
    linarith [abs_nonneg σ₀]
  obtain ⟨σ₁, hrad, hfar⟩ : ∃ σ₁ : ℝ, (∀ σ ∈ uIcc σ₀ σ₁,
      Real.exp σ₀ * P + Real.exp (-σ₀) * Q ≤ Real.exp σ * P + Real.exp (-σ) * Q) ∧
      |2 * h| < (Real.exp σ₁ + Real.exp (-σ₁)) * c := by
    have hfar : ∀ t : ℝ, |2 * h| / c + 1 ≤ t → |2 * h| < (Real.exp t + Real.exp (-t)) * c := by
      intro t ht
      have h3 := Real.add_one_le_exp t
      have h4 : |2 * h| / c < Real.exp t := by linarith
      rw [div_lt_iff₀ hc] at h4
      have : 0 < Real.exp (-t) * c := by positivity
      nlinarith
    by_cases hdir : Q * Real.exp (-σ₀) ≤ P * Real.exp σ₀
    · refine ⟨σ₀ + L, fun σ hσ ↦ n39_radial hP hQ (Or.inl ⟨hdir, ?_⟩), ?_⟩
      · rcases mem_uIcc.1 hσ with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> linarith
      · exact hfar _ (by linarith [neg_abs_le σ₀])
    · refine ⟨σ₀ - L, fun σ hσ ↦ n39_radial hP hQ (Or.inr ⟨not_le.1 hdir, ?_⟩), ?_⟩
      · rcases mem_uIcc.1 hσ with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> linarith
      · have := hfar (-(σ₀ - L)) (by linarith [le_abs_self σ₀])
        rwa [neg_neg, add_comm] at this
  set pp := n39_pp δ δ' h h' k k' θ₁ θ₂ v
  set S₁ := (fun σ ↦ pp σ β₀) '' uIcc σ₀ σ₁
  set S₂ := (fun β ↦ pp σ₁ β) '' uIcc β₀ β₁
  have hcont := n39_pp_cont δ δ' h h' k k' θ₁ θ₂ v
  have hS₁ : IsPreconnected S₁ := isPreconnected_uIcc.image _
    (hcont.comp (by fun_prop : Continuous fun σ : ℝ ↦ (σ, β₀))).continuousOn
  have hS₂ : IsPreconnected S₂ := isPreconnected_uIcc.image _
    (hcont.comp (by fun_prop : Continuous fun β : ℝ ↦ (σ₁, β))).continuousOn
  have hS : IsPreconnected (S₁ ∪ S₂) := IsPreconnected.union (pp σ₁ β₀)
    ⟨σ₁, right_mem_uIcc, rfl⟩ ⟨β₀, left_mem_uIcc, rfl⟩ hS₁ hS₂
  have hSU : S₁ ∪ S₂ ⊆ n39_U k k' δ h δ' h' := by
    rintro q (⟨σ, hσ, rfl⟩ | ⟨β, hβ, rfl⟩)
    · exact n39_pp_mem v hδ hδ' hD hh' hθ₁ hθ₂ (by linarith) (by linarith)
        ((hcb0.trans_le (hrad σ hσ)))
    · have hβμ : |β| ≤ μ := by
        rw [mem_uIcc] at hβ
        rw [abs_le]
        have := abs_le.1 (le_max_left |β₀| β₁)
        constructor <;> rcases hβ with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
          linarith [le_max_right |β₀| β₁, abs_nonneg β₀, neg_abs_le β₀, le_abs_self β₀]
      have hcβ := n39_cos_ge hδ.le hβμ (by linarith)
      refine n39_pp_mem v hδ hδ' hD hh' hθ₁ hθ₂ (by linarith) (by linarith) ?_
      have e1 : 0 < Real.exp σ₁ := Real.exp_pos _
      have e2 : 0 < Real.exp (-σ₁) := Real.exp_pos _
      have := mul_le_mul_of_nonneg_left hcβ.1 e1.le
      have := mul_le_mul_of_nonneg_left hcβ.2 e2.le
      have := neg_abs_le (2 * h)
      nlinarith
  have hqS : ((x, c₀), v) ∈ S₁ ∪ S₂ := Or.inl ⟨σ₀, left_mem_uIcc, hstart⟩
  have hq₁S : pp σ₁ β₁ ∈ S₁ ∪ S₂ := Or.inr ⟨β₁, right_mem_uIcc, rfl⟩
  -- the end point lies in the upper half plane
  have him : 0 < (pp σ₁ β₁).1.1.im := by
    have e : (pp σ₁ β₁).1.1 = ((Real.exp σ₁ ^ 2 : ℝ) : ℂ) * cexp (((2 * β₁ : ℝ)) * I) := by
      simp only [pp, n39_pp, n39_bb]
      rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; ring_nf
    rw [e, Complex.im_ofReal_mul, exp_ofReal_mul_I_im]
    exact mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by
      simp only [β₁]; linarith))
  have hev : n39_E k k' δ h δ' h' =ᶠ[𝓝 (pp σ₁ β₁)] fun _ ↦ 0 := by
    have hm := hSU hq₁S
    filter_upwards [(n39_U_open k k' δ h δ' h').mem_nhds hm,
      (isOpen_lt continuous_const
        (continuous_im.comp (continuous_fst.comp continuous_fst))).mem_nhds
        him] with q hq hqi
    have hqi' : 0 < q.1.1.im := hqi
    simp only [n39_E]
    rw [n39_J_sub_upper hqi' q.2 hq.2.1 hq.2.2, sub_self]
  have := (eventuallyEq_of_isPreconnected (n39_U_open k k' δ h δ' h') hSU hS
    (n39_E_diff k k' δ h δ' h') (differentiableOn_const 0) hq₁S hqS hev).eq_of_nhds
  simp only [n39_E] at this
  exact sub_eq_zero.1 this

/-- **Lemma L (iii), (iv) on the cut plane**: for two lines admissible for strips `k`, `k′`,
`J_k − J_{k′} = 2πi·(Σ_{k≤n<k′} Res_{s_n} − Σ_{k′≤n<k} Res_{s_n})`. -/
theorem n39_J_sub {x c₀ : ℂ} (hx : x ∈ slitPlane) (v : ℂ) {k k' : ℤ} {δ h δ' h' : ℝ}
    (h1 : n34_l_adm x c₀ k δ h) (h2 : n34_l_adm x c₀ k' δ' h') :
    n39_J δ h x c₀ v - n39_J δ' h' x c₀ v = n39_Sb (n39_F x c₀ v) k k' := by
  obtain ⟨k'', -, δ'', h'', hn1, hn2, hh'', h3⟩ := n39_exists_chart hx c₀ δ δ' 0
  have e1 := n39_J_sub_pos hx v h1 h3 hh'' hn1.symm
  have e2 := n39_J_sub_pos hx v h2 h3 hh'' hn2.symm
  rw [n39_Sb_eq] at e1 e2 ⊢
  linear_combination e1 - e2

end MockTheta.N39
