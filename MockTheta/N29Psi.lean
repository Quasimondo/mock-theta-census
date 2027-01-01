module

public import MockTheta.N21Defs
public import QSeries.Analytic.FaddeevProduct
public import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic

/-!
# The continuation of `1/Φ_b` across the positive real axis
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N29

open MockTheta.Z9 QSeries.Analytic

/-- The factor `1 + p^{2j+1}e^{w/x} = 1 + e^{(w − 2πij − πi)/x}` of the shift relation. -/
def n29_f (x w : ℂ) (j : ℤ) : ℂ := 1 + cexp ((w - 2 * π * I * j - π * I) / x)

/-- `P_N = ∏_{0≤j<N} f_j` for `N ≥ 0` and `(∏_{N≤j<0} f_j)⁻¹` for `N < 0`. -/
def n29_P (x w : ℂ) (N : ℤ) : ℂ :=
  if 0 ≤ N then ∏ j ∈ Finset.range N.toNat, n29_f x w j
  else (∏ k ∈ Finset.range (-N).toNat, n29_f x w (-1 - k))⁻¹

/-- `T_N(w) = e^{−F(w − 2πiN)}·P_N(w)`, `F` Faddeev's integral on the line `Im σ = c`. -/
def n29_T (x : ℂ) (c : ℝ) (w : ℂ) (N : ℤ) : ℂ :=
  cexp (-fadInt x (w - 2 * π * I * N) c) * n29_P x w N

/-- The integer nearest to `Im w/(2π)`: `⌊Im w/(2π) + ½⌋`. -/
def n29_N (w : ℂ) : ℤ := ⌊w.im / (2 * π) + 1 / 2⌋

/-- `w = 2πby`. -/
def n29_w (x y : ℂ) : ℂ := 2 * π * z9_b x * y

/-- The continuation `Ψ(x, y)` of `1/Φ_b(y)` to `Re x > 0`: `T_N(2πby)` with `N` the integer
nearest to `Im(by)`. -/
def n29_Psi (x : ℂ) (c : ℝ) (y : ℂ) : ℂ := n29_T x c (n29_w x y) (n29_N (n29_w x y))

variable {x w : ℂ} {c : ℝ}

lemma n29_P_succ {N : ℤ} (hf : n29_f x w N ≠ 0) :
    n29_P x w (N + 1) = n29_P x w N * n29_f x w N := by
  unfold n29_P
  rcases le_or_gt 0 N with h | h
  · rw [if_pos (by omega), if_pos h,
      show (N + 1).toNat = N.toNat + 1 by omega, Finset.prod_range_succ,
      show ((N.toNat : ℕ) : ℤ) = N by omega]
  · have hm : (-N).toNat = (-(N + 1)).toNat + 1 := by omega
    rw [if_neg (by omega : ¬ (0 : ℤ) ≤ N), hm, Finset.prod_range_succ,
      show (-1 : ℤ) - ((-(N + 1)).toNat : ℕ) = N by omega]
    split_ifs with h0
    · have : N = -1 := by omega
      subst this
      simp [hf]
    · rw [mul_inv, mul_assoc, inv_mul_cancel₀ hf, mul_one]

lemma n29_N_spec (w : ℂ) :
    -π ≤ w.im - 2 * π * n29_N w ∧ w.im - 2 * π * n29_N w < π := by
  have hpi := Real.pi_pos
  have h1 := Int.floor_le (w.im / (2 * π) + 1 / 2)
  have h2 := Int.lt_floor_add_one (w.im / (2 * π) + 1 / 2)
  rw [n29_N]
  set N := ⌊w.im / (2 * π) + 1 / 2⌋
  have e : w.im = 2 * π * (w.im / (2 * π)) := by field_simp
  constructor <;> nlinarith

lemma n29_im_shift (N : ℤ) : (w - 2 * π * I * N).im = w.im - 2 * π * N := by simp

/-- The shift relation `T_{N+1} = T_N`, from the functional equation of `F` in the direction
`i/b`, valid when `|Im(w − 2πiN) − π| < π·Re x`. -/
theorem n29_T_succ (hx : 0 < x.re) (hc : 0 < c) (hc1 : c < 1) (hcx : c < (x⁻¹).re) {N : ℤ}
    (h : |w.im - 2 * π * N - π| < π * x.re) : n29_T x c w (N + 1) = n29_T x c w N := by
  have hs := fadInt_exp_shift_one (w := w - 2 * π * I * N - π * I) hx hc hc1 hcx
    (by simpa using h)
  rw [show w - 2 * π * I * N - π * I - π * I = w - 2 * π * I * ((N + 1 : ℤ) : ℂ) by
      push_cast; ring, show w - 2 * π * I * N - π * I + π * I = w - 2 * π * I * N by ring,
    show (w - 2 * π * I * N - π * I) / x = (w - 2 * π * I * N - π * I) / x from rfl] at hs
  have hf : n29_f x w N = 1 + cexp ((w - 2 * π * I * N - π * I) / x) := rfl
  rw [← hf] at hs
  have hf0 : n29_f x w N ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hs; exact Complex.exp_ne_zero _ hs
  rw [n29_T, n29_T, n29_P_succ hf0, Complex.exp_neg, Complex.exp_neg, hs]
  field_simp

/-! ### Local representation and holomorphy -/

lemma n29_differentiableAt_prod_range {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : ℕ → E → ℂ} {p : E} (n : ℕ) (hg : ∀ j < n, DifferentiableAt ℂ (g j) p) :
    DifferentiableAt ℂ (fun q ↦ ∏ j ∈ Finset.range n, g j q) p := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.prod_range_succ]
    exact (ih fun j hj ↦ hg j (by omega)).mul (hg n (by omega))

lemma n29_slit {x : ℂ} (hx : 0 < x.re) : x ∈ slitPlane := Or.inl hx

lemma n29_differentiableAt_b {x : ℂ} (hx : 0 < x.re) : DifferentiableAt ℂ z9_b x :=
  differentiableAt_sqrt (n29_slit hx)

lemma n29_differentiableAt_w {x : ℂ} (hx : 0 < x.re) (y : ℂ) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ n29_w p.1 p.2) (x, y) := by
  unfold n29_w
  have hb : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ z9_b p.1) (x, y) :=
    (n29_differentiableAt_b hx).comp (x, y) (f := fun p : ℂ × ℂ ↦ p.1) differentiableAt_fst
  exact ((differentiableAt_const _).mul hb).mul differentiableAt_snd

lemma n29_continuousAt_w {x : ℂ} (hx : 0 < x.re) (y : ℂ) :
    ContinuousAt (fun p : ℂ × ℂ ↦ n29_w p.1 p.2) (x, y) :=
  (n29_differentiableAt_w hx y).continuousAt

lemma n29_differentiableAt_f {x : ℂ} (hx : 0 < x.re) (y : ℂ) (j : ℤ) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ n29_f p.1 (n29_w p.1 p.2) j) (x, y) := by
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hx; simp at hx
  unfold n29_f
  simp only [div_eq_mul_inv]
  refine (differentiableAt_const _).add (DifferentiableAt.cexp ?_)
  exact (((n29_differentiableAt_w hx y).sub (differentiableAt_const _)).sub
    (differentiableAt_const _)).mul
    ((differentiableAt_fst (p := (x, y)) :
      DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ p.1) (x, y)).inv hx0)

/-- Near `(x₀, y₀)` the continuation is `T_{N₀}` with the fixed `N₀ = N(2πb₀y₀)`. -/
theorem n29_Psi_eventually {x₀ : ℂ} (hx₀ : 0 < x₀.re) (hc : 0 < c) (hc1 : c < 1)
    (hcx : c < (x₀⁻¹).re) (y₀ : ℂ) :
    ∀ᶠ p in 𝓝 (x₀, y₀), n29_Psi p.1 c p.2 =
      n29_T p.1 c (n29_w p.1 p.2) (n29_N (n29_w x₀ y₀)) ∧
      |(n29_w p.1 p.2).im - 2 * π * n29_N (n29_w x₀ y₀)| < π * (1 + p.1.re) ∧
      0 < p.1.re ∧ c < (p.1⁻¹).re := by
  have hpi := Real.pi_pos
  have hx0 : x₀ ≠ 0 := fun h ↦ by rw [h] at hx₀; simp at hx₀
  set w₀ := n29_w x₀ y₀
  set N₀ := n29_N w₀
  obtain ⟨h0a, h0b⟩ := n29_N_spec w₀
  set η := min (π * x₀.re / 2) (π / 2) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : η ≤ π * x₀.re / 2 := min_le_left _ _
  have hη2 : η ≤ π / 2 := min_le_right _ _
  have e1 : ∀ᶠ p in 𝓝 (x₀, y₀), |(n29_w p.1 p.2).im - w₀.im| < η := by
    have := ((continuous_im.continuousAt).comp (n29_continuousAt_w hx₀ y₀))
    have h := Metric.tendsto_nhds.1 this η hη0
    filter_upwards [h] with p hp
    simpa [Real.dist_eq] using hp
  have e2 : ∀ᶠ p in 𝓝 (x₀, y₀), x₀.re / 2 < p.1.re :=
    continuousAt_const.eventually_lt (f := fun _ : ℂ × ℂ ↦ x₀.re / 2)
      (g := fun p : ℂ × ℂ ↦ p.1.re) (continuous_re.comp continuous_fst).continuousAt
      (by simp only; linarith)
  have e3 : ∀ᶠ p in 𝓝 (x₀, y₀), c < (p.1⁻¹).re :=
    continuousAt_const.eventually_lt ((continuous_re.continuousAt).comp
      ((continuousAt_inv₀ hx0).comp continuous_fst.continuousAt)) hcx
  filter_upwards [e1, e2, e3] with p h1 h2 h3
  have hp0 : 0 < p.1.re := by linarith
  set w := n29_w p.1 p.2
  obtain ⟨ha, hb⟩ := n29_N_spec w
  have habs := abs_lt.1 h1
  refine ⟨?_, ?_, hp0, h3⟩
  · -- `|N(w) − N₀| ≤ 1`
    have hd1 : (2 * π) * ((n29_N w : ℝ) - N₀) < 2 * π * 2 := by nlinarith
    have hd2 : -(2 * π * 2) < (2 * π) * ((n29_N w : ℝ) - N₀) := by nlinarith
    have hd1' : ((n29_N w : ℝ) - N₀) < 2 := lt_of_mul_lt_mul_left hd1 (by positivity)
    have hd2' : -2 < ((n29_N w : ℝ) - N₀) := by
      by_contra hcon; push Not at hcon; nlinarith
    have k1 : n29_N w - N₀ < 2 := by exact_mod_cast hd1'
    have k2 : -2 < n29_N w - N₀ := by exact_mod_cast hd2'
    unfold n29_Psi
    rcases (show n29_N w = N₀ - 1 ∨ n29_N w = N₀ ∨ n29_N w = N₀ + 1 by omega) with h | h | h
    · rw [h]
      refine (n29_T_succ hp0 hc hc1 h3 ?_).symm.trans (by rw [sub_add_cancel])
      rw [h] at ha hb
      push_cast at ha hb ⊢
      rw [abs_lt]; constructor <;> nlinarith
    · rw [h]
    · rw [h]
      refine n29_T_succ hp0 hc hc1 h3 ?_
      rw [h] at ha hb
      push_cast at ha hb ⊢
      rw [abs_lt]; constructor <;> nlinarith
  · rw [abs_lt]; constructor <;> nlinarith

/-! ### Zeros of the factors, poles and zeros of `Ψ` -/

/-- `y` is not a zero `−i((m + ½)/b + (n + ½)b)` (`m, n ≥ 0`) of `Φ_b`, i.e. not a pole of `Ψ`. -/
def n29_good (x y : ℂ) : Prop :=
  ∀ m n : ℕ, y ≠ -(I * ((m + 1 / 2) / z9_b x + (n + 1 / 2) * z9_b x))

lemma n29_b_ne {x : ℂ} (hx : 0 < x.re) : z9_b x ≠ 0 :=
  MockTheta.Z7.z7_sqrt_ne fun h ↦ by rw [h] at hx; simp at hx

lemma n29_b_sq {x : ℂ} (hx : 0 < x.re) : z9_b x ^ 2 = x :=
  MockTheta.Z7.z7_sqrt_sq fun h ↦ by rw [h] at hx; simp at hx

/-- A zero of `f_j` at `w = 2πby` is a point `y = i((j + ½)/b + (k + ½)b)`. -/
lemma n29_f_eq_zero {x y : ℂ} (hx : 0 < x.re) {j : ℤ} (h : n29_f x (n29_w x y) j = 0) :
    ∃ k : ℤ, y = I * ((j + 1 / 2) / z9_b x + (k + 1 / 2) * z9_b x) ∧
      (n29_w x y).im = 2 * π * j + π + π * (2 * k + 1) * x.re := by
  have hb := n29_b_ne hx
  have hb2 := n29_b_sq hx
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hx; simp at hx
  have h1 : cexp ((n29_w x y - 2 * π * I * j - π * I) / x - π * I) = 1 := by
    rw [Complex.exp_sub, Complex.exp_pi_mul_I]
    have : cexp ((n29_w x y - 2 * π * I * j - π * I) / x) = -1 := by
      unfold n29_f at h; linear_combination h
    rw [this]; norm_num
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h1
  have hw : n29_w x y = 2 * π * I * j + π * I + π * I * (2 * k + 1) * x := by
    field_simp at hk; linear_combination hk
  refine ⟨k, ?_, ?_⟩
  · have e : n29_w x y = 2 * π * z9_b x * y := rfl
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have key : 2 * π * z9_b x * y =
        2 * π * z9_b x * (I * ((j + 1 / 2) / z9_b x + (k + 1 / 2) * z9_b x)) := by
      rw [← e, hw]; field_simp; linear_combination (-(2 * k + 1 : ℂ)) * hb2
    exact mul_left_cancel₀ (by simp [hb, hpi]) key
  · rw [hw]; simp

/-- For `N(w) < 0` the factors `f_j`, `N(w) ≤ j < 0`, do not vanish at good points. -/
lemma n29_f_ne_zero_neg {x y : ℂ} (hx : 0 < x.re) (hg : n29_good x y) {j : ℤ}
    (hj : n29_N (n29_w x y) ≤ j) (hj0 : j < 0) : n29_f x (n29_w x y) j ≠ 0 := by
  intro h
  obtain ⟨k, hy, him⟩ := n29_f_eq_zero hx h
  obtain ⟨-, h2⟩ := n29_N_spec (n29_w x y)
  have hpi := Real.pi_pos
  have hj' : (n29_N (n29_w x y) : ℝ) ≤ j := by exact_mod_cast hj
  have hk : k < 0 := by
    by_contra hk; push Not at hk
    have : (0 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [mul_pos hpi hx]
  apply hg (-1 - j).toNat (-1 - k).toNat
  rw [hy]
  have e1 : (((-1 - j).toNat : ℕ) : ℂ) = -1 - j := by
    have : (((-1 - j).toNat : ℕ) : ℤ) = -1 - j := by omega
    exact_mod_cast this
  have e2 : (((-1 - k).toNat : ℕ) : ℂ) = -1 - k := by
    have : (((-1 - k).toNat : ℕ) : ℤ) = -1 - k := by omega
    exact_mod_cast this
  rw [e1, e2]; ring

/-- For `N(w) > 0` the factors `f_j`, `0 ≤ j < N(w)`, vanish only at `y = i((j + ½)/b + (k + ½)b)`,
`k ≥ 0`, i.e. when `−y` is not good. -/
lemma n29_f_ne_zero_pos {x y : ℂ} (hx : 0 < x.re) (hg : n29_good x (-y)) {j : ℤ}
    (hj : j < n29_N (n29_w x y)) (hj0 : 0 ≤ j) : n29_f x (n29_w x y) j ≠ 0 := by
  intro h
  obtain ⟨k, hy, him⟩ := n29_f_eq_zero hx h
  obtain ⟨h1, -⟩ := n29_N_spec (n29_w x y)
  have hpi := Real.pi_pos
  have hj' : (j : ℝ) + 1 ≤ n29_N (n29_w x y) := by exact_mod_cast hj
  have hk : 0 ≤ k := by
    by_contra hk; push Not at hk
    have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    nlinarith [mul_pos hpi hx]
  apply hg j.toNat k.toNat
  rw [hy]
  have e1 : ((j.toNat : ℕ) : ℂ) = j := by
    have : ((j.toNat : ℕ) : ℤ) = j := by omega
    exact_mod_cast this
  have e2 : ((k.toNat : ℕ) : ℂ) = k := by
    have : ((k.toNat : ℕ) : ℤ) = k := by omega
    exact_mod_cast this
  rw [e1, e2]

lemma n29_P_ne_zero {x y : ℂ} (hx : 0 < x.re) (hg : n29_good x y) (hg' : n29_good x (-y)) :
    n29_P x (n29_w x y) (n29_N (n29_w x y)) ≠ 0 := by
  unfold n29_P
  split_ifs with h
  · rw [Finset.prod_ne_zero_iff]
    intro j hj
    rw [Finset.mem_range] at hj
    exact n29_f_ne_zero_pos hx hg' (by omega) (by omega)
  · refine inv_ne_zero ?_
    rw [Finset.prod_ne_zero_iff]
    intro k hk
    rw [Finset.mem_range] at hk
    exact n29_f_ne_zero_neg hx hg (by omega) (by omega)

/-- `Ψ` has no zero where `−y` is good. -/
theorem n29_Psi_ne_zero {x y : ℂ} (hx : 0 < x.re) (hg : n29_good x y) (hg' : n29_good x (-y)) :
    n29_Psi x c y ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (n29_P_ne_zero hx hg hg')

/-! ### Holomorphy of `Ψ` -/

lemma n29_differentiableAt_P {x₀ y₀ : ℂ} (hx₀ : 0 < x₀.re) (hg : n29_good x₀ y₀) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ n29_P p.1 (n29_w p.1 p.2) (n29_N (n29_w x₀ y₀)))
      (x₀, y₀) := by
  unfold n29_P
  split_ifs with h
  · exact n29_differentiableAt_prod_range _ fun j _ ↦ n29_differentiableAt_f hx₀ y₀ _
  · refine (n29_differentiableAt_prod_range _ fun k _ ↦ n29_differentiableAt_f hx₀ y₀ _).inv ?_
    rw [Finset.prod_ne_zero_iff]
    intro k hk
    rw [Finset.mem_range] at hk
    exact n29_f_ne_zero_neg hx₀ hg (by omega) (by omega)

/-- `Ψ` is holomorphic in `(x, y)` at every good point with `Re x > 0`. -/
theorem n29_differentiableAt_Psi {x₀ y₀ : ℂ} (hx₀ : 0 < x₀.re) (hc : 0 < c) (hc1 : c < 1)
    (hcx : c < (x₀⁻¹).re) (hg : n29_good x₀ y₀) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ n29_Psi p.1 c p.2) (x₀, y₀) := by
  have hev := n29_Psi_eventually hx₀ hc hc1 hcx y₀
  refine DifferentiableAt.congr_of_eventuallyEq ?_ (hev.mono fun p hp ↦ hp.1)
  obtain ⟨-, hdom, -, -⟩ := hev.self_of_nhds
  unfold n29_T
  refine DifferentiableAt.mul ?_ (n29_differentiableAt_P hx₀ hg)
  refine DifferentiableAt.cexp (DifferentiableAt.neg ?_)
  set N₀ := n29_N (n29_w x₀ y₀)
  have hmem : (x₀, n29_w x₀ y₀ - 2 * π * I * N₀) ∈ fadDom c := by
    refine ⟨hx₀, hcx, ?_⟩
    simpa [n29_im_shift] using hdom
  have h1 := (differentiableOn_fadInt hc hc1).differentiableAt
    ((isOpen_fadDom c).mem_nhds hmem)
  have h2 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ (p.1, n29_w p.1 p.2 - 2 * π * I * N₀))
      (x₀, y₀) :=
    differentiableAt_fst.prodMk ((n29_differentiableAt_w hx₀ y₀).sub (differentiableAt_const _))
  exact DifferentiableAt.comp (g := fun q : ℂ × ℂ ↦ fadInt q.1 q.2 c) (x₀, y₀) h1 h2

theorem n29_continuousAt_Psi {x₀ y₀ : ℂ} (hx₀ : 0 < x₀.re) (hc : 0 < c) (hc1 : c < 1)
    (hcx : c < (x₀⁻¹).re) (hg : n29_good x₀ y₀) :
    ContinuousAt (fun p : ℂ × ℂ ↦ n29_Psi p.1 c p.2) (x₀, y₀) :=
  (n29_differentiableAt_Psi hx₀ hc hc1 hcx hg).continuousAt

end MockTheta.N29
