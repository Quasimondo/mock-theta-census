module

public import MockTheta.N65EP95
public import QSeries.Analytic.CircleCountableVanish
import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Tactic

/-!
# v114 Lemma P95 (i) and the uniqueness clause of (iii), analytically

With the notation of `MockTheta.N65EP95` (`0 < |p| < 1`):

* `n65e_lemmaP95_i`: `ℱ̃` converges for `y ≠ 0` off the points `−p^{2i+1}`, is holomorphic
  there, has at most simple poles at these points, satisfies
  `ℱ̃(y) = (1 − p) + p(1 + yp)·ℱ̃(p²y)`, and tends to `0` as `y → ∞`;
* `n65e_P95_unique`: a solution `g` of the recurrence that is holomorphic outside a countable
  set `Z` of singularities, closed together with `0` and invariant under `y ↦ p²y` (e.g. finitely
  many orbits of poles), and tends to `0` along the circles `|y| = R|p|^{−2n}`, is `ℱ̃`.

The uniqueness: `h = g·P + (1 − p)E` (which is `(g − ℱ̃)·P` off the poles of `ℱ̃`) is
holomorphic off `Z ∪ {0}` and satisfies `h(y) = p²y·h(p²y)`; along `y_n = y·p^{−2n}` this gives
`|h(y_n)| = |h(y)|·Rⁿ|p|^{−n(n−1)}`, while `h(y_n) → 0`; so `h = 0` on the circle `|y| = R`
off `Z`, hence on the connected set `ℂ ∖ (Z ∪ {0})` by the identity theorem.
-/

@[expose] public section

noncomputable section

namespace MockTheta.N65

open Complex Filter Topology Finset QSeries.Analytic

variable {p : ℂ}

/-! ### (i) -/

lemma n65e_differentiableOn_Ft (hp : ‖p‖ < 1) (hp0 : p ≠ 0) :
    DifferentiableOn ℂ (n65e_Ft p) {y | y ≠ 0 ∧ n65e_P p y ≠ 0} := by
  have hE := n65e_differentiableOn_E hp hp0
  have hP := n65e_differentiableOn_P hp
  refine DifferentiableOn.congr (f := fun y ↦ -(1 - p) * (n65e_E p y / n65e_P p y)) ?_ ?_
  · intro y hy
    exact ((hE y hy.1).div (hP y hy.1) hy.2).const_mul _ |>.mono fun z hz ↦ hz.1
  · intro y hy
    exact n65e_Ft_eq hp hp0 hy.1 hy.2

/-- `(−p/y₀)·(p²)^j = (p²)^j/(p²)^i` at `y₀ = −p^{2i+1}`. -/
lemma n65e_arg_pole (hp0 : p ≠ 0) (i j : ℕ) :
    -p / (-p ^ (2 * i + 1)) * (p ^ 2) ^ j = (p ^ 2) ^ j / (p ^ 2) ^ i := by
  rw [← pow_mul, ← pow_mul, pow_succ]
  field_simp

lemma n65e_one_sub_arg_ne (hp : ‖p‖ < 1) (hp0 : p ≠ 0) {i j : ℕ} (hij : j ≠ i) :
    1 - -p / (-p ^ (2 * i + 1)) * (p ^ 2) ^ j ≠ 0 := by
  rw [n65e_arg_pole hp0, sub_ne_zero, ne_comm, Ne, div_eq_one_iff_eq (pow_ne_zero _ (pow_ne_zero _
    hp0))]
  intro h
  have := congrArg norm h
  simp only [norm_pow] at this
  have h1 : ‖p‖ ^ 2 < 1 := by nlinarith [norm_nonneg p]
  have h0 : 0 < ‖p‖ ^ 2 := by positivity
  exact hij ((pow_right_injective₀ h0 h1.ne) this)

/-- At most simple poles: at `y₀ = −p^{2i+1}`, `(y − y₀)·ℱ̃(y)` is a function holomorphic at
`y₀`. -/
theorem n65e_Ft_simple_pole (hp : ‖p‖ < 1) (hp0 : p ≠ 0) (i : ℕ) :
    ∃ g : ℂ → ℂ, DifferentiableAt ℂ g (-p ^ (2 * i + 1)) ∧
      ∀ y : ℂ, y ≠ 0 → n65e_P p y ≠ 0 → (y - -p ^ (2 * i + 1)) * n65e_Ft p y = g y := by
  set y₀ := -p ^ (2 * i + 1) with hy₀
  have hq := n65e_nq hp
  have hy₀0 : y₀ ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ hp0)
  set den : ℂ → ℂ := fun y ↦ qPochhammer (-p / y) (p ^ 2) i *
    qPochhammerInf (-p / y * (p ^ 2) ^ (i + 1)) (p ^ 2)
  refine ⟨fun y ↦ -(1 - p) * n65e_E p y * y / den y, ?_, fun y hy hP ↦ ?_⟩
  · have hpoch : Differentiable ℂ fun a ↦ qPochhammer a (p ^ 2) i := by
      simp only [qPochhammer]
      exact Differentiable.fun_finsetProd fun k _ ↦
        (differentiable_const _).sub (differentiable_id.mul_const _)
    have harg : DifferentiableAt ℂ (fun y ↦ -p / y) y₀ :=
      (differentiableAt_const _).div differentiableAt_id hy₀0
    have hden : DifferentiableAt ℂ den y₀ :=
      (hpoch.differentiableAt.comp y₀ harg).mul
        ((differentiable_qPochhammerInf hq).differentiableAt.comp y₀ (harg.mul_const _))
    have hden0 : den y₀ ≠ 0 := by
      refine mul_ne_zero ?_ ?_
      · rw [qPochhammer, prod_ne_zero_iff]
        intro j hj
        exact n65e_one_sub_arg_ne hp hp0 (Finset.mem_range.1 hj).ne
      · refine qPochhammerInf_ne_zero _ hq fun m h ↦ ?_
        rw [mul_assoc, ← pow_add, n65e_arg_pole hp0] at h
        rw [div_eq_one_iff_eq (pow_ne_zero _ (pow_ne_zero _ hp0))] at h
        have := congrArg norm h
        simp only [norm_pow] at this
        have h1 : ‖p‖ ^ 2 < 1 := by nlinarith [norm_nonneg p]
        have h0 : 0 < ‖p‖ ^ 2 := by positivity
        have := pow_right_injective₀ h0 h1.ne this
        omega
    have hE := (n65e_differentiableOn_E hp hp0) y₀ hy₀0
    exact (((hE.differentiableAt (isOpen_compl_singleton.mem_nhds hy₀0)).const_mul _).mul
      differentiableAt_id).div hden hden0
  · have hsplit : n65e_P p y = den y * ((y - y₀) / y) := by
      simp only [den]
      rw [n65e_P_split hp y (i + 1), qPochhammer_succ']
      have : 1 - -p / y * (p ^ 2) ^ i = (y - y₀) / y := by
        rw [hy₀, ← pow_mul, pow_succ]; field_simp
      rw [this]; ring
    rw [n65e_Ft_eq hp hp0 hy hP, hsplit]
    rw [hsplit] at hP
    have hd : den y ≠ 0 := left_ne_zero_of_mul hP
    have hyy : y - y₀ ≠ 0 := fun h ↦ hP (by rw [h, zero_div, mul_zero])
    field_simp

/-- The recurrence of `ℱ̃` off its poles, `y ≠ −1/p`. -/
theorem n65e_Ft_rec (hp : ‖p‖ < 1) (hp0 : p ≠ 0) {y : ℂ} (hy : y ≠ 0) (hP : n65e_P p y ≠ 0)
    (hy1 : y ≠ -1 / p) :
    n65e_Ft p y = (1 - p) + p * (1 + y * p) * n65e_Ft p (p ^ 2 * y) := by
  have hy2 : p ^ 2 * y ≠ 0 := mul_ne_zero (pow_ne_zero _ hp0) hy
  have hyp : 1 + 1 / (y * p) ≠ 0 := by
    intro h
    apply hy1
    field_simp at h ⊢
    linear_combination h
  have hP2 : n65e_P p (p ^ 2 * y) ≠ 0 := by
    rw [n65e_P_shift hp hp0 hy]; exact mul_ne_zero hyp hP
  rw [n65e_Ft_eq hp hp0 hy hP, n65e_Ft_eq hp hp0 hy2 hP2, n65e_P_shift hp hp0 hy]
  have hE := n65e_E_fe hp hp0 hy
  have hyp' : y * p + 1 ≠ 0 := by
    intro h; apply hyp; field_simp; linear_combination h
  have key : p * (1 + y * p) / (1 + 1 / (y * p)) = p ^ 2 * y := by
    rw [div_eq_iff hyp]; field_simp; ring
  have e1 : p * (1 + y * p) * (-(1 - p) * (n65e_E p (p ^ 2 * y) /
      ((1 + 1 / (y * p)) * n65e_P p y))) =
      -(1 - p) * (p * (1 + y * p) / (1 + 1 / (y * p))) * n65e_E p (p ^ 2 * y) / n65e_P p y := by
    field_simp
  rw [e1, key, mul_assoc (-(1 - p)), ← hE]
  field_simp
  ring

lemma n65e_norm_E_le (hp : ‖p‖ < 1) (hp0 : p ≠ 0) {y : ℂ} (hy : 1 ≤ ‖y‖) :
    ‖n65e_E p y‖ ≤ (Real.exp (‖p‖ / 1 / (1 - ‖p ^ 2‖)) *
      ∑' k : ℕ, (‖p‖ ^ 2) ^ (k + 1).choose 2 * 1 ^ (k + 1)) * ‖y‖⁻¹ := by
  have hy0 : 0 < ‖y‖ := one_pos.trans_le hy
  rw [mul_assoc, ← tsum_mul_right, ← tsum_mul_left]
  refine tsum_of_norm_bounded (((n65e_summable_bound hp hp0 1).mul_right ‖y‖⁻¹).mul_left
    _).hasSum fun k ↦ ?_
  refine (n65e_norm_eT_le hp hy0 le_rfl k).trans ?_
  have hq : ‖p ^ 2‖ < 1 := n65e_nq hp
  have h1 : Real.exp (‖p‖ / ‖y‖ / (1 - ‖p ^ 2‖)) ≤ Real.exp (‖p‖ / 1 / (1 - ‖p ^ 2‖)) := by
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (by linarith))
    exact div_le_div_of_nonneg_left (norm_nonneg _) one_pos hy
  have h2 : ‖y‖⁻¹ ^ (k + 1) ≤ 1 ^ (k + 1) * ‖y‖⁻¹ := by
    rw [one_pow, one_mul, pow_succ]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity)
      (inv_le_one_of_one_le₀ hy))
  calc Real.exp (‖p‖ / ‖y‖ / (1 - ‖p ^ 2‖)) * ((‖p‖ ^ 2) ^ (k + 1).choose 2 * ‖y‖⁻¹ ^ (k + 1))
      ≤ Real.exp (‖p‖ / 1 / (1 - ‖p ^ 2‖)) *
          ((‖p‖ ^ 2) ^ (k + 1).choose 2 * (1 ^ (k + 1) * ‖y‖⁻¹)) := by gcongr
    _ = _ := by ring

lemma n65e_tendsto_E (hp : ‖p‖ < 1) (hp0 : p ≠ 0) :
    Tendsto (n65e_E p) (Bornology.cobounded ℂ) (𝓝 0) := by
  set C := Real.exp (‖p‖ / 1 / (1 - ‖p ^ 2‖)) *
      ∑' k : ℕ, (‖p‖ ^ 2) ^ (k + 1).choose 2 * 1 ^ (k + 1)
  have hn : Tendsto (fun y : ℂ ↦ ‖y‖) (Bornology.cobounded ℂ) atTop := tendsto_norm_cobounded_atTop
  have hinv : Tendsto (fun y : ℂ ↦ C * ‖y‖⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hn).const_mul C
  refine squeeze_zero_norm' ?_ hinv
  filter_upwards [hn.eventually_ge_atTop 1] with y hy
  exact n65e_norm_E_le hp hp0 hy

lemma n65e_tendsto_P (hp : ‖p‖ < 1) :
    Tendsto (n65e_P p) (Bornology.cobounded ℂ) (𝓝 1) := by
  have h : Tendsto (fun y : ℂ ↦ -p / y) (Bornology.cobounded ℂ) (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv₀_cobounded (α := ℂ)).const_mul (-p)
  exact (tendsto_qPochhammerInf_nhds_zero (n65e_nq hp)).comp h

lemma n65e_P_ne_of_norm (hp : ‖p‖ < 1) {y : ℂ} (hy : ‖p‖ < ‖y‖) : n65e_P p y ≠ 0 := by
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy; linarith [norm_nonneg p]
  rw [Ne, n65e_P_eq_zero_iff hp y hy0]
  rintro ⟨i, rfl⟩
  rw [norm_neg, norm_pow, pow_succ] at hy
  have : ‖p‖ ^ (2 * i) ≤ 1 := pow_le_one₀ (norm_nonneg _) hp.le
  nlinarith [norm_nonneg p]

/-- `ℱ̃(y) → 0` as `y → ∞`. -/
theorem n65e_tendsto_Ft (hp : ‖p‖ < 1) (hp0 : p ≠ 0) :
    Tendsto (n65e_Ft p) (Bornology.cobounded ℂ) (𝓝 0) := by
  have h := ((n65e_tendsto_E hp hp0).div (n65e_tendsto_P hp) one_ne_zero).const_mul (-(1 - p))
  rw [zero_div, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop ‖p‖] with y hy
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy; linarith [norm_nonneg p]
  exact (n65e_Ft_eq hp hp0 hy0 (n65e_P_ne_of_norm hp hy)).symm

/-- **Lemma P95 (i)** of v114, analytically: for `0 < |p| < 1`, `ℱ̃` converges for `y ≠ 0`
outside the points `−p^{2i+1}` (`i ≥ 0`, the zeros of `P(y) = (−p/y; p²)∞`) and is holomorphic
there, it has at most simple poles at these points, it satisfies
`ℱ̃(y) = (1 − p) + p(1 + yp)·ℱ̃(p²y)` (where both sides are defined: `y`, `p²y` not poles), and
`ℱ̃(y) → 0` as `y → ∞`.

Scope: `p ∈ ℂ` with `0 < |p| < 1` (the series is not defined at `p = 0`); "converges" is the
summability of the series of `ℱ̃`; a simple pole at `y₀` is expressed as
`(y − y₀)ℱ̃(y) = g(y)` with `g` holomorphic at `y₀`; the recurrence excludes `y = −1/p`, where
`p²y = −p` is a pole and the right side is `0·∞`.
[formalises: v114 Lemma P95 (i)] -/
theorem n65e_lemmaP95_i (hp : ‖p‖ < 1) (hp0 : p ≠ 0) :
    (∀ y : ℂ, y ≠ 0 → (n65e_P p y = 0 ↔ ∃ i : ℕ, y = -p ^ (2 * i + 1))) ∧
    (∀ y : ℂ, y ≠ 0 → n65e_P p y ≠ 0 → Summable (n65e_ftT p y)) ∧
    DifferentiableOn ℂ (n65e_Ft p) {y | y ≠ 0 ∧ n65e_P p y ≠ 0} ∧
    (∀ i : ℕ, ∃ g : ℂ → ℂ, DifferentiableAt ℂ g (-p ^ (2 * i + 1)) ∧
      ∀ y : ℂ, y ≠ 0 → n65e_P p y ≠ 0 → (y - -p ^ (2 * i + 1)) * n65e_Ft p y = g y) ∧
    (∀ y : ℂ, y ≠ 0 → n65e_P p y ≠ 0 → y ≠ -1 / p →
      n65e_Ft p y = (1 - p) + p * (1 + y * p) * n65e_Ft p (p ^ 2 * y)) ∧
    Tendsto (n65e_Ft p) (Bornology.cobounded ℂ) (𝓝 0) :=
  ⟨fun y hy ↦ n65e_P_eq_zero_iff hp y hy,
    fun _ hy hP ↦ (n65e_hasSum_ftT hp hp0 hy hP).summable,
    n65e_differentiableOn_Ft hp hp0, n65e_Ft_simple_pole hp hp0,
    fun _ hy hP hy1 ↦ n65e_Ft_rec hp hp0 hy hP hy1, n65e_tendsto_Ft hp hp0⟩

/-! ### Uniqueness -/

/-- `h = g·P + (1 − p)E` satisfies `h(y) = p²y·h(p²y)` where `g` satisfies the recurrence. -/
lemma n65e_h_fe (hp : ‖p‖ < 1) (hp0 : p ≠ 0) {g : ℂ → ℂ} {y : ℂ} (hy : y ≠ 0)
    (hrec : g y = (1 - p) + p * (1 + y * p) * g (p ^ 2 * y)) :
    g y * n65e_P p y + (1 - p) * n65e_E p y =
      p ^ 2 * y * (g (p ^ 2 * y) * n65e_P p (p ^ 2 * y) + (1 - p) * n65e_E p (p ^ 2 * y)) := by
  have hE := n65e_E_fe hp hp0 hy
  rw [n65e_P_shift hp hp0 hy]
  have e : p ^ 2 * y * (1 + 1 / (y * p)) = p * (1 + y * p) := by field_simp; ring
  linear_combination (n65e_P p y) * hrec + (1 - p) * hE - g (p ^ 2 * y) * n65e_P p y * e

/-- **Uniqueness in Lemma P95 (iii).** Let `Z ⊆ ℂ` be countable, with `Z ∪ {0}` closed and
`p²y ∈ Z ↔ y ∈ Z`, and let `g` be holomorphic on `ℂ ∖ (Z ∪ {0})`, satisfy the recurrence
`g(y) = (1 − p) + p(1 + yp)·g(p²y)` there, and tend to `0` along the circles
`|y| = R|p|^{−2n}` (uniformly on them, outside `Z`). Then `g = ℱ̃` outside `Z ∪ {0}` and the
poles of `ℱ̃`. -/
theorem n65e_P95_unique (hp : ‖p‖ < 1) (hp0 : p ≠ 0) {g : ℂ → ℂ} {Z : Set ℂ}
    (hZc : Z.Countable) (hZcl : IsClosed (insert 0 Z)) (hZinv : ∀ y, p ^ 2 * y ∈ Z ↔ y ∈ Z)
    (hg : DifferentiableOn ℂ g (insert 0 Z)ᶜ)
    (hrec : ∀ y, y ∉ insert 0 Z → g y = (1 - p) + p * (1 + y * p) * g (p ^ 2 * y))
    {R : ℝ} (hR : 0 < R)
    (hlim : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ y, y ∉ insert 0 Z → ‖y‖ = R / ‖p‖ ^ (2 * n) →
      ‖g y‖ ≤ ε) :
    ∀ y, y ∉ insert 0 Z → n65e_P p y ≠ 0 → g y = n65e_Ft p y := by
  set W := (insert 0 Z)ᶜ
  set h : ℂ → ℂ := fun y ↦ g y * n65e_P p y + (1 - p) * n65e_E p y
  have hpn : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  have hW0 : ∀ {y}, y ∈ W → y ≠ 0 := fun hy h0 ↦ hy (by rw [h0]; exact Set.mem_insert _ _)
  have hWinv : ∀ y, y ∈ W → (p ^ 2)⁻¹ * y ∈ W := by
    intro y hy hy'
    rcases hy' with h0 | hz
    · exact hW0 hy (by
        have := h0; rw [mul_eq_zero] at this
        exact this.resolve_left (inv_ne_zero (pow_ne_zero _ hp0)))
    · apply hy; right
      have := (hZinv _).2 hz
      rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp0), one_mul] at this
  -- the orbit `y_n = y·p^{−2n}`
  have hyn : ∀ y, y ∈ W → ∀ n : ℕ, ((p ^ 2)⁻¹) ^ n * y ∈ W := by
    intro y hy n
    induction n with
    | zero => simpa using hy
    | succ n ih => rw [pow_succ, mul_comm _ ((p ^ 2)⁻¹), mul_assoc]; exact hWinv _ ih
  have hfe : ∀ y, y ∈ W → h y = p ^ 2 * y * h (p ^ 2 * y) := fun y hy ↦
    n65e_h_fe hp hp0 (hW0 hy) (hrec y hy)
  -- `h(y_n) = (∏_{m<n} y_m)·h(y)`
  have hprod : ∀ y, y ∈ W → ∀ n : ℕ, h (((p ^ 2)⁻¹) ^ n * y) =
      (∏ m ∈ range n, ((p ^ 2)⁻¹) ^ m * y) * h y := by
    intro y hy n
    induction n with
    | zero => simp
    | succ n ih =>
      have := hfe _ (hyn y hy (n + 1))
      rw [show p ^ 2 * ((p ^ 2)⁻¹ ^ (n + 1) * y) = (p ^ 2)⁻¹ ^ n * y by
        rw [inv_pow, inv_pow, pow_succ]; field_simp; ring] at this
      rw [this, ih, prod_range_succ]
      ring
  -- `h = 0` on the circle `|y| = R`
  have hcirc : ∀ y, y ∉ insert 0 Z → ‖y‖ = R → h y = 0 := by
    intro y hy hyR
    have hnorm : ∀ n : ℕ, ‖((p ^ 2)⁻¹) ^ n * y‖ = R / ‖p‖ ^ (2 * n) := fun n ↦ by
      rw [norm_mul, norm_pow, norm_inv, norm_pow, hyR, inv_pow, ← pow_mul]; ring
    -- `h(y_n) → 0`
    have hT : Tendsto (fun n : ℕ ↦ ((p ^ 2)⁻¹) ^ n * y) atTop (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      simp_rw [hnorm]
      have : Tendsto (fun n : ℕ ↦ (‖p‖ ^ 2)⁻¹ ^ n) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (one_lt_inv₀ (by positivity) |>.2
          (by nlinarith [norm_nonneg p]))
      refine (this.const_mul_atTop hR).congr fun n ↦ ?_
      rw [inv_pow, ← pow_mul]; ring
    have hg0 : Tendsto (fun n : ℕ ↦ g (((p ^ 2)⁻¹) ^ n * y)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := hlim (ε / 2) (half_pos hε)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_zero_right]
      exact (hN n hn _ (hyn y hy n) (hnorm n)).trans_lt (half_lt_self hε)
    have hh0 : Tendsto (fun n : ℕ ↦ h (((p ^ 2)⁻¹) ^ n * y)) atTop (𝓝 0) := by
      have := (hg0.mul ((n65e_tendsto_P hp).comp hT)).add
        (((n65e_tendsto_E hp hp0).comp hT).const_mul (1 - p))
      simpa using this
    -- the product grows
    have hgrow : ∀ᶠ n : ℕ in atTop, 1 ≤ ‖∏ m ∈ range n, ((p ^ 2)⁻¹) ^ m * y‖ := by
      have hb : ∀ᶠ m : ℕ in atTop, 1 ≤ ‖((p ^ 2)⁻¹) ^ m * y‖ :=
        (tendsto_norm_atTop_iff_cobounded.2 hT).eventually_ge_atTop 1
      obtain ⟨M, hM⟩ := eventually_atTop.1 hb
      have hpos : 0 < ∏ m ∈ range M, ‖((p ^ 2)⁻¹) ^ m * y‖ := by
        refine prod_pos fun m _ ↦ norm_pos_iff.mpr (hW0 (hyn y hy m))
      -- the tail product beyond `M` grows at least like `‖y_M‖^{n−M}` with `‖y_m‖ → ∞`
      have hT2 : ∀ᶠ m : ℕ in atTop, (∏ m ∈ range M, ‖((p ^ 2)⁻¹) ^ m * y‖)⁻¹ ≤
          ‖((p ^ 2)⁻¹) ^ m * y‖ :=
        (tendsto_norm_atTop_iff_cobounded.2 hT).eventually_ge_atTop _
      obtain ⟨M2, hM2⟩ := eventually_atTop.1 hT2
      refine eventually_atTop.2 ⟨max M M2 + 1, fun n hn ↦ ?_⟩
      rw [norm_prod]
      have hsplit := prod_range_mul_prod_Ico (fun m ↦ ‖((p ^ 2)⁻¹) ^ m * y‖)
        (show M ≤ n by omega)
      rw [← hsplit]
      have htail : ‖((p ^ 2)⁻¹) ^ (n - 1) * y‖ ≤
          ∏ m ∈ Ico M n, ‖((p ^ 2)⁻¹) ^ m * y‖ := by
        rw [← prod_erase_mul _ _ (show n - 1 ∈ Ico M n from Finset.mem_Ico.2 ⟨by omega,
          by omega⟩)]
        refine le_mul_of_one_le_left (norm_nonneg _) (one_le_prod₀ fun m hm ↦ ?_)
        exact hM m (Finset.mem_Ico.1 (Finset.mem_of_mem_erase hm)).1
      have h2 := hM2 (n - 1) (by omega)
      calc (1 : ℝ) = (∏ m ∈ range M, ‖((p ^ 2)⁻¹) ^ m * y‖) *
            (∏ m ∈ range M, ‖((p ^ 2)⁻¹) ^ m * y‖)⁻¹ := (mul_inv_cancel₀ hpos.ne').symm
        _ ≤ _ := by gcongr; exact h2.trans htail
    -- conclude
    by_contra hne
    have hpos : 0 < ‖h y‖ := norm_pos_iff.mpr hne
    have hlow : ∀ᶠ n : ℕ in atTop, ‖h y‖ ≤ ‖h (((p ^ 2)⁻¹) ^ n * y)‖ := by
      filter_upwards [hgrow] with n hn
      rw [hprod y hy n, norm_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) hn
    have := hh0.norm.eventually (eventually_lt_nhds (show ‖(0 : ℂ)‖ < ‖h y‖ by
      simpa using hpos))
    obtain ⟨n, h1, h2⟩ := (hlow.and this).exists
    linarith
  -- the identity theorem
  have hhd : DifferentiableOn ℂ h W := by
    have hE := n65e_differentiableOn_E hp hp0
    have hP := n65e_differentiableOn_P hp
    exact (hg.mul (hP.mono fun y hy ↦ hW0 hy)).add ((hE.mono fun y hy ↦ hW0 hy).const_mul _)
  have hzero := eqOn_zero_of_circle_compl_countable (hZc.insert 0) hZcl hhd hR hcirc
  intro y hy hP
  have h0 := hzero hy
  simp only [Pi.zero_apply, h] at h0
  rw [n65e_Ft_eq hp hp0 (hW0 hy) hP]
  field_simp
  linear_combination h0

/-- **Lemma P95 (iii)** of v114, analytically: for `0 < |p| < 1` and `y ≠ 0` off the poles
`−p^{2i+1}` of `ℱ̃`,
`ℱ(y) − ℱ̃(y) = (1 − p)·j(−yp²; p²)/((p; p²)∞(−p/y; p²)∞)`; and `ℱ̃` is the only solution of the
recurrence `g(y) = (1 − p) + p(1 + yp)·g(p²y)` that is holomorphic on `y ≠ 0` outside a set `Z`
of singularities as below and tends to `0` along the circles `|y| = R|p|^{−2n}`.

Scope: `p ∈ ℂ`, `0 < |p| < 1`; the identity is stated where `ℱ̃` is defined (off its poles,
where the right side is finite as well); in the uniqueness clause "meromorphic with poles on
finitely many orbits" is replaced by the weaker hypothesis "holomorphic outside a countable set
`Z` with `Z ∪ {0}` closed and `p²Z = Z`" (finitely many orbits `y₀p^{2ℤ}` are such a set), the
recurrence is assumed off `Z ∪ {0}`, the decay is uniform on the circles outside `Z`, and the
conclusion `g = ℱ̃` holds off `Z ∪ {0}` and the poles of `ℱ̃`.
[formalises: v114 Lemma P95 (iii)] -/
theorem n65e_lemmaP95_iii (hp : ‖p‖ < 1) (hp0 : p ≠ 0) :
    (∀ y : ℂ, y ≠ 0 → n65e_P p y ≠ 0 →
      n65e_F p y - n65e_Ft p y =
        (1 - p) * n65e_j (-y * p ^ 2) (p ^ 2) / (qPochhammerInf p (p ^ 2) * n65e_P p y)) ∧
    ∀ (g : ℂ → ℂ) (Z : Set ℂ), Z.Countable → IsClosed (insert 0 Z) →
      (∀ y, p ^ 2 * y ∈ Z ↔ y ∈ Z) → DifferentiableOn ℂ g (insert 0 Z)ᶜ →
      (∀ y, y ∉ insert 0 Z → g y = (1 - p) + p * (1 + y * p) * g (p ^ 2 * y)) →
      ∀ R : ℝ, 0 < R →
      (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ y, y ∉ insert 0 Z → ‖y‖ = R / ‖p‖ ^ (2 * n) →
        ‖g y‖ ≤ ε) →
      ∀ y, y ∉ insert 0 Z → n65e_P p y ≠ 0 → g y = n65e_Ft p y :=
  ⟨fun _ hy hP ↦ n65e_F_sub_Ft hp hp0 hy hP,
    fun _ _ hZc hZcl hZinv hg hrec _ hR hlim ↦
      n65e_P95_unique hp hp0 hZc hZcl hZinv hg hrec hR hlim⟩

end MockTheta.N65
