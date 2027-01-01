module

public import MockTheta.N21ALine
public import QSeries.Analytic.RaySector
import Mathlib.Tactic

/-!
# v88 Lemma P58: turning the line of a kernel integral (the analysis at the modulus `X`)

Notation of `MockTheta.N21Defs`, `MockTheta.N21ABound`: `Im X > 0`, `b = √X` (`z9_b X`),
points `y = i(Mb + N/b)` (`z9_pt X M N`), `G_v = n21_a_G X v` the holomorphic form of
`g_v(y) = e^{−πiy²+2πvy}/Φ_b(y)`. For `ω ≠ 0` the kernel is `1/(1 + e^{2πby}/ω)`
(`n28_den X ω y = 1 + e^{2πby}/ω`), and `n28_F X ω v = G_v/n28_den` is the holomorphic kernel
integrand. (Below the axis, at `X = 1/x`, `e^{2πby} = e^{2πy/√x}`: this is the kernel of v55,
v56.)

* `n28_den_far`: `|n28_den| ≥ ½` for `M ≤ M₋` and for `M ≥ M₊` (`|e^{2πby}| = e^{−2πM·Im X}`).
* `n28_rot`: rotation of the ray from `i(M₁b + η/b)` in a direction `(m, n)` onto the direction
  `(e, 0)` (`e = ±1`, `em > 0`, `n² < |X|²m²`), if `n28_F` is holomorphic on the closed sector
  and `G_v` satisfies a region bound of `MockTheta.N21ABound` far out in it.
* `n28_core`: for `η > −½` the integral of `g_v/n28_den` over the line `{i(Mb + η/b)}` (direction
  `−ib`) equals its integral over every line `y₀ + ℝ·i(mb + n/b)` (`m < 0 < n`,
  `n² < |X|²m²`) through a point `i(M₁b + η/b)`, provided the two closed sectors between the lines
  contain no kernel pole and the lower right one no pole of `1/Φ_b`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N28

open MockTheta.Z9 MockTheta.N21

variable {X : ℂ}

/-- The denominator `1 + e^{2πby}/ω` of the kernel, `b = √X`. -/
def n28_den (X ω y : ℂ) : ℂ := 1 + cexp (2 * π * z9_b X * y) / ω

/-- The holomorphic kernel integrand `G_v(y)/(1 + e^{2πby}/ω)`. -/
def n28_F (X ω v y : ℂ) : ℂ := n21_a_G X v y / n28_den X ω y

lemma n28_exp_pt (hX : 0 < X.im) (M N : ℝ) :
    cexp (2 * π * z9_b X * z9_pt X M N) = cexp (2 * π * I * (M * X + N)) := by
  rw [mul_assoc, z9_b_mul_pt hX]; ring_nf

lemma n28_norm_exp_pt (hX : 0 < X.im) (M N : ℝ) :
    ‖cexp (2 * π * z9_b X * z9_pt X M N)‖ = Real.exp (-(2 * π * X.im * M)) := by
  rw [n28_exp_pt hX, norm_exp]
  congr 1
  simp [mul_re, mul_im]
  ring

/-- `|1 + e^{2πby}/ω| ≥ ½` far to the left and far to the right. -/
lemma n28_den_far (hX : 0 < X.im) {ω : ℂ} (hω : ω ≠ 0) :
    ∃ Mm Mp : ℝ, ∀ M N : ℝ, M ≤ Mm ∨ Mp ≤ M → 1 / 2 ≤ ‖n28_den X ω (z9_pt X M N)‖ := by
  have hw := norm_pos_iff.2 hω
  have hc : 0 < 2 * π * X.im := by have := Real.pi_pos; positivity
  have t1 : Tendsto (fun M : ℝ ↦ Real.exp (-(2 * π * X.im * M))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop hc))
  have t2 : Tendsto (fun M : ℝ ↦ Real.exp (-(2 * π * X.im * M))) atBot atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_neg_atBot_atTop.comp
      (tendsto_id.const_mul_atBot hc))
  obtain ⟨Mp, hp⟩ := eventually_atTop.1 (t1.eventually (gt_mem_nhds (by positivity :
    (0 : ℝ) < ‖ω‖ / 2)))
  obtain ⟨Mm, hm⟩ := eventually_atBot.1 (t2.eventually (eventually_ge_atTop (3 / 2 * ‖ω‖)))
  refine ⟨Mm, Mp, fun M N hM ↦ ?_⟩
  have hn : ‖cexp (2 * π * z9_b X * z9_pt X M N) / ω‖ =
      Real.exp (-(2 * π * X.im * M)) / ‖ω‖ := by
    rw [norm_div, n28_norm_exp_pt hX]
  rw [n28_den]
  rcases hM with hM | hM
  · have h1 := hm M hM
    have h2 : 3 / 2 ≤ ‖cexp (2 * π * z9_b X * z9_pt X M N) / ω‖ := by
      rw [hn, le_div_iff₀ hw]; exact h1
    have h3 := norm_sub_norm_le (cexp (2 * π * z9_b X * z9_pt X M N) / ω) (-1)
    rw [sub_neg_eq_add, norm_neg, norm_one, add_comm] at h3
    linarith
  · have h1 := hp M hM
    have h2 : ‖cexp (2 * π * z9_b X * z9_pt X M N) / ω‖ ≤ 1 / 2 := by
      rw [hn, div_le_iff₀ hw]; linarith
    have h3 := norm_sub_norm_le (1 : ℂ) (-(cexp (2 * π * z9_b X * z9_pt X M N) / ω))
    rw [sub_neg_eq_add, norm_neg, norm_one] at h3
    linarith

lemma n28_differentiableAt_den (X ω y : ℂ) : DifferentiableAt ℂ (n28_den X ω) y := by
  unfold n28_den; fun_prop

/-- `n28_F` is holomorphic where `G_v` is and the kernel has no pole. -/
lemma n28_differentiableAt_F (hX : 0 < X.im) (ω v : ℂ) {M N : ℝ}
    (h : -(1 / 2) < M ∨ -(1 / 2) < N) (hK : n28_den X ω (z9_pt X M N) ≠ 0) :
    DifferentiableAt ℂ (n28_F X ω v) (z9_pt X M N) :=
  (n21_a_differentiableAt_G_pt hX v h).div (n28_differentiableAt_den X ω _) hK

/-- `e·(am + ce) ≥ min(em, 1)·(a + c)` for `e = ±1`. -/
lemma n28_far_lin {e m a c : ℝ} (he : e = 1 ∨ e = -1) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    min (e * m) 1 * (a + c) ≤ e * (a * m + c * e) := by
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have e1 : e * (a * m + c * e) = a * (e * m) + c := by linear_combination c * hee
  rw [e1]
  have := mul_le_mul_of_nonneg_left (min_le_left (e * m) 1) ha
  have := mul_le_mul_of_nonneg_left (min_le_right (e * m) 1) hc
  nlinarith

/-- The quadratic form along the directions `t(m, n) + (1 − t)(e, 0)` of the sector. -/
lemma n28_quad {m n t e : ℝ} (he : e = 1 ∨ e = -1) (hm : 0 < e * m) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (ρ : ℝ) (hρ : 0 < ρ) (hk : n ^ 2 < ρ * m ^ 2) :
    min ρ (ρ * m ^ 2 - n ^ 2) / 2 ≤ ρ * (t * m + (1 - t) * e) ^ 2 - (t * n) ^ 2 := by
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  set μ := min ρ (ρ * m ^ 2 - n ^ 2)
  have hμ1 : μ ≤ ρ := min_le_left _ _
  have hμ2 : μ ≤ ρ * m ^ 2 - n ^ 2 := min_le_right _ _
  have h1t : 0 ≤ 1 - t := by linarith
  have e1 : (t * m + (1 - t) * e) ^ 2 = t ^ 2 * m ^ 2 + 2 * t * (1 - t) * (e * m) +
      (1 - t) ^ 2 := by linear_combination (1 - t) ^ 2 * hee
  have c1 : 0 ≤ ρ * (2 * t * (1 - t) * (e * m)) := by
    have := mul_nonneg (mul_nonneg ht0 h1t) hm.le; nlinarith
  have c2 : μ * t ^ 2 ≤ (ρ * m ^ 2 - n ^ 2) * t ^ 2 :=
    mul_le_mul_of_nonneg_right hμ2 (sq_nonneg t)
  have c3 : μ * (1 - t) ^ 2 ≤ ρ * (1 - t) ^ 2 := mul_le_mul_of_nonneg_right hμ1 (sq_nonneg _)
  have c4 : μ / 2 ≤ μ * (t ^ 2 + (1 - t) ^ 2) := by
    have hμ0 : 0 < μ := lt_min hρ (by linarith)
    nlinarith [sq_nonneg (2 * t - 1)]
  rw [e1]
  nlinarith

/-- **Rotating a ray of the kernel integrand** from the apex `i(M₁b + η/b)`, direction
`(m, n)`, onto the direction `(e, 0)`, `e = ±1`, `em > 0`, `n² < |X|²m²`: `n28_F` holomorphic
on the closed sector and `G_v` bounded by `n21_a_Bd` far out in it. -/
theorem n28_rot (hX : 0 < X.im) (ω v : ℂ) (hω : ω ≠ 0) {M₁ η m n e Q C : ℝ}
    (he : e = 1 ∨ e = -1) (hm : 0 < e * m) (hk : n ^ 2 < normSq X * m ^ 2) (hQ : 0 < Q)
    (hC : 0 < C)
    (hd : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c →
      DifferentiableAt ℂ (n28_F X ω v) (z9_pt X (M₁ + a * m + c * e) (η + a * n + c * 0)))
    (hG : ∃ R₁ : ℝ, ∀ a c : ℝ, 0 ≤ a → 0 ≤ c → R₁ ≤ a + c →
      n21_a_Bd X v (n21_a_G X v) Q C (M₁ + a * m + c * e) (η + a * n + c * 0)) :
    n21_a_rayI (n28_F X ω v) (z9_pt X M₁ η) (z9_pt X m n) ∧
      n21_a_rayI (n28_F X ω v) (z9_pt X M₁ η) (z9_pt X e 0) ∧
      n21_a_ray (n28_F X ω v) (z9_pt X M₁ η) (z9_pt X m n) =
        n21_a_ray (n28_F X ω v) (z9_pt X M₁ η) (z9_pt X e 0) := by
  obtain ⟨R₁, hG⟩ := hG
  obtain ⟨Mm, Mp, hden⟩ := n28_den_far hX hω
  have hρ : 0 < normSq X := normSq_pos.2 (z9_ne_zero hX)
  set μ₀ := min (e * m) 1 with hμ₀
  have hμ0 : 0 < μ₀ := lt_min hm one_pos
  set R₂ := max (max R₁ 1) ((|Mm| + |Mp| + |M₁|) / μ₀) with hR₂
  set κm := min (normSq X) (normSq X * m ^ 2 - n ^ 2) / 2
  have hκm : 0 < κm := by have := lt_min hρ (by linarith : 0 < normSq X * m ^ 2 - n ^ 2); positivity
  set K := 1 + |m| + |n| + |M₁| + |η|
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have hea : |e| = 1 := by rcases he with rfl | rfl <;> norm_num
  have hpt : ∀ a c : ℝ, z9_pt X M₁ η + (a : ℂ) * z9_pt X m n + (c : ℂ) * z9_pt X e 0 =
      z9_pt X (M₁ + a * m + c * e) (η + a * n + c * 0) := fun a c ↦ z9_pt3 _ _ _ _ _ _ _ _
  refine ray_rotate_of_sector_bound (fun a ha c hc ↦ by rw [hpt]; exact hd a c ha hc)
    (C := 2 * C * Real.exp ((|-(Q * normSq X)| + |Q|) * K ^ 2 + 2 * z9_c0 X v * K))
    (L := 2 * (|-(Q * normSq X)| + |Q|) * K ^ 2 + 2 * z9_c0 X v * K) (R₀ := R₂)
    (κ := Q * κm) (by positivity) fun a c ha hc hS ↦ ?_
  rw [hpt]
  set S := a + c with hSdef
  have hS1 : 1 ≤ S := (le_max_right _ _).trans ((le_max_left _ _).trans hS)
  have hS0 : 0 < S := by linarith
  have hSR : R₁ ≤ S := (le_max_left _ _).trans ((le_max_left _ _).trans hS)
  have hSM : (|Mm| + |Mp| + |M₁|) / μ₀ ≤ S := (le_max_right _ _).trans hS
  have hfar := n28_far_lin (m := m) he ha hc
  rw [← hμ₀] at hfar
  have hSM' : |Mm| + |Mp| + |M₁| ≤ μ₀ * S := by rwa [div_le_iff₀ hμ0, mul_comm] at hSM
  -- the kernel
  have hK : 1 / 2 ≤ ‖n28_den X ω (z9_pt X (M₁ + a * m + c * e) (η + a * n + c * 0))‖ := by
    refine hden _ _ ?_
    rcases he with rfl | rfl
    · right
      have := le_abs_self Mp; have := neg_abs_le M₁; have := abs_nonneg Mm
      linarith
    · left
      have := neg_abs_le Mm; have := le_abs_self M₁; have := abs_nonneg Mp
      linarith
  -- the coordinates `t(m, n) + (1 − t)(e, 0)` times `S`
  set t := a / S with ht
  have ht0 : 0 ≤ t := div_nonneg ha hS0.le
  have ht1 : t ≤ 1 := (div_le_one hS0).2 (by linarith)
  have eM : M₁ + a * m + c * e = (t * m + (1 - t) * e) * S + M₁ := by
    rw [ht]; field_simp; ring
  have eN : η + a * n + c * 0 = (t * n) * S + η := by rw [ht]; field_simp; ring
  have hq := n28_quad he hm ht0 ht1 (normSq X) hρ hk
  have hb := hG a c ha hc hSR
  unfold n21_a_Bd at hb
  rw [eM, eN] at hb ⊢
  have hb' : ‖n28_F X ω v (z9_pt X ((t * m + (1 - t) * e) * S + M₁) (t * n * S + η))‖ ≤
      2 * C * Real.exp (-(Q * normSq X) * ((t * m + (1 - t) * e) * S + M₁) ^ 2 +
        Q * (t * n * S + η) ^ 2 + z9_c0 X v * (|(t * m + (1 - t) * e) * S + M₁| +
          |t * n * S + η|)) := by
    rw [eM, eN] at hK
    set Gv := ‖n21_a_G X v (z9_pt X ((t * m + (1 - t) * e) * S + M₁) (t * n * S + η))‖
    set Dv := ‖n28_den X ω (z9_pt X ((t * m + (1 - t) * e) * S + M₁) (t * n * S + η))‖
    have hD0 : 0 < Dv := by linarith
    rw [n28_F, norm_div, div_le_iff₀ hD0]
    have h1 : Gv ≤ 2 * Gv * Dv := by
      have := norm_nonneg (n21_a_G X v (z9_pt X ((t * m + (1 - t) * e) * S + M₁)
        (t * n * S + η)))
      nlinarith
    have h2 := mul_le_mul_of_nonneg_right hb (by positivity : (0 : ℝ) ≤ 2 * Dv)
    linarith
  have hmK : |t * m + (1 - t) * e| ≤ K := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg (by linarith : 0 ≤ 1 - t), hea]
    have := mul_le_of_le_one_left (abs_nonneg m) ht1
    linarith [abs_nonneg n, abs_nonneg M₁, abs_nonneg η]
  have hnK : |t * n| ≤ K := by
    rw [abs_mul, abs_of_nonneg ht0]
    have := mul_le_of_le_one_left (abs_nonneg n) ht1
    linarith [abs_nonneg m, abs_nonneg M₁, abs_nonneg η]
  have hq' : -(Q * normSq X) * (t * m + (1 - t) * e) ^ 2 + Q * (t * n) ^ 2 ≤ -(Q * κm) := by
    have := mul_le_mul_of_nonneg_left hq hQ.le
    linear_combination this
  have h := z9_bound_affine (x := X) (f := n28_F X ω v) (P := -(Q * normSq X)) (Q := Q)
    (C := 2 * C) (K := K) (κ := Q * κm) (by positivity) v hmK hnK
    (by linarith [abs_nonneg m, abs_nonneg n, abs_nonneg η])
    (by linarith [abs_nonneg m, abs_nonneg n, abs_nonneg M₁]) hS0.le
    hq' hb'
  refine h.trans_eq ?_
  rw [mul_assoc (2 * C), ← Real.exp_add]

/-! ### Lines as differences of rays -/

/-- The line `{i(Mb + η/b)}`, run in the direction `−ib`, as rays from `i(M₁b + η/b)`. -/
lemma n28_lineH (hX : 0 < X.im) {f : ℂ → ℂ} {M₁ η : ℝ}
    (i1 : n21_a_rayI f (z9_pt X M₁ η) (z9_pt X 1 0))
    (i2 : n21_a_rayI f (z9_pt X M₁ η) (z9_pt X (-1) 0)) :
    -(I * z9_b X) * ∫ M : ℝ, f (z9_pt X M η) =
      n21_a_ray f (z9_pt X M₁ η) (z9_pt X (-1) 0) - n21_a_ray f (z9_pt X M₁ η) (z9_pt X 1 0) := by
  set f' : ℂ → ℂ := fun y ↦ f (y + z9_pt X M₁ 0) with hf'
  have hsh : ∀ d : ℂ, ∀ r : ℝ, f' (z9_pt X 0 η + r * d) = f (z9_pt X M₁ η + r * d) :=
    fun d r ↦ by
      simp only [hf']; congr 1; simp only [z9_pt]; push_cast; ring
  have hray : ∀ d : ℂ, n21_a_ray f' (z9_pt X 0 η) d = n21_a_ray f (z9_pt X M₁ η) d :=
    fun d ↦ by unfold n21_a_ray; simp only [hsh]
  have hrayI : ∀ d : ℂ, n21_a_rayI f' (z9_pt X 0 η) d ↔ n21_a_rayI f (z9_pt X M₁ η) d :=
    fun d ↦ by unfold n21_a_rayI; simp only [hsh]
  obtain ⟨-, h⟩ := n21_a_lineM_of_rays hX (f := f') ((hrayI _).2 i1) ((hrayI _).2 i2)
  rw [hray, hray] at h
  rw [← h]
  congr 1
  have e : ∀ M : ℝ, f' (z9_pt X M η) = f (z9_pt X (M + M₁) η) := fun M ↦ by
    simp only [hf']; congr 1; simp only [z9_pt]; push_cast; ring
  simp only [e]
  exact (integral_add_right_eq_self (μ := volume) (fun M : ℝ ↦ f (z9_pt X M η)) M₁).symm

/-- The line `y₀ + ℝd` as rays from a point `p = y₀ + r₁d` of it. -/
lemma n28_lineD {f : ℂ → ℂ} {y₀ d p : ℂ} {r₁ : ℝ} (hp : p = y₀ + r₁ * d)
    (i1 : n21_a_rayI f p d) (i2 : n21_a_rayI f p (-d)) :
    ∫ r : ℝ, f (y₀ + r * d) * d = n21_a_ray f p d - n21_a_ray f p (-d) := by
  rw [← (n21_a_line_of_rays i1 i2).2, ← integral_add_right_eq_self (μ := volume) _ r₁]
  congr 1
  funext r
  rw [hp]; push_cast; ring_nf

/-! ### The turn of the line -/

/-- **The turn of the line** (v88 Lemma P58, at the modulus `X`): for `η > −½` the integral of
`g_v/(1 + e^{2πby}/ω)` over the line `{i(Mb + η/b)}` (direction `−ib`) is its integral over the
line `y₀ + ℝ·i(mb + n/b)`, `m < 0 < n`, `n² < |X|²m²`, through `i(M₁b + η/b)`, if the closed
upper left sector between the lines contains no kernel pole and the closed lower right sector
neither a kernel pole nor a point with `M, N ≤ −½`. -/
theorem n28_core (hX : 0 < X.im) (ω v : ℂ) (hω : ω ≠ 0) {η M₁ m n : ℝ} (hη : -(1 / 2) < η)
    (hm : m < 0) (hn : 0 < n) (hk : n ^ 2 < normSq X * m ^ 2)
    (hKu : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c →
      n28_den X ω (z9_pt X (M₁ + a * m + c * (-1)) (η + a * n + c * 0)) ≠ 0)
    (hKl : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c →
      n28_den X ω (z9_pt X (M₁ + a * (-m) + c * 1) (η + a * (-n) + c * 0)) ≠ 0)
    (hP : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c →
      -(1 / 2) < M₁ + a * (-m) + c * 1 ∨ -(1 / 2) < η + a * (-n) + c * 0)
    {y₀ : ℂ} {r₁ : ℝ} (hp : z9_pt X M₁ η = y₀ + r₁ * z9_pt X m n) :
    -(I * z9_b X) * ∫ M : ℝ, n21_g X v (z9_pt X M η) / n28_den X ω (z9_pt X M η) =
      ∫ r : ℝ, n21_g X v (y₀ + r * z9_pt X m n) / n28_den X ω (y₀ + r * z9_pt X m n) *
        z9_pt X m n := by
  have hlam := z9_lam_pos hX
  have hmn0 : z9_pt X m n ≠ 0 := fun h ↦ by
    have := z9_cM_pt hX m n; rw [h] at this; simp [z9_cM] at this; linarith
  -- the upper left sector: region II
  obtain ⟨C₂, hC₂, hG₂⟩ := n21_a_norm_G_le_II hX v (η := η + 1 / 2) (by linarith)
  obtain ⟨iu1, iu2, eu⟩ := n28_rot hX ω v hω (M₁ := M₁) (η := η) (m := m) (n := n) (e := -1)
    (Q := z9_lam X) (C := C₂) (Or.inr rfl) (by linarith) hk hlam hC₂
    (fun a c ha hc ↦ n28_differentiableAt_F hX ω v (Or.inr (by nlinarith)) (hKu a c ha hc))
    ⟨(|M₁| + 1) / min (-1 * m) 1, fun a c ha hc hS ↦ by
      have hfar := n28_far_lin (e := -1) (m := m) (Or.inr rfl) ha hc
      have hμ : 0 < min (-1 * m) 1 := lt_min (by linarith) one_pos
      rw [div_le_iff₀ hμ] at hS
      refine hG₂ _ _ ?_ (by nlinarith)
      have := le_abs_self M₁
      nlinarith⟩
  -- the lower right sector: region I
  obtain ⟨C₁, hC₁, hG₁⟩ := n21_a_norm_G_le_I hX v η
  obtain ⟨il1, il2, el⟩ := n28_rot hX ω v hω (M₁ := M₁) (η := η) (m := -m) (n := -n) (e := 1)
    (Q := z9_lam X / 2) (C := C₁) (Or.inl rfl) (by linarith) (by rw [neg_sq, neg_sq]; exact hk)
    (by positivity) hC₁
    (fun a c ha hc ↦ n28_differentiableAt_F hX ω v (hP a c ha hc) (hKl a c ha hc))
    ⟨(|M₁| + 1) / min (1 * -m) 1, fun a c ha hc hS ↦ by
      have hfar := n28_far_lin (e := 1) (m := -m) (Or.inl rfl) ha hc
      have hμ : 0 < min (1 * -m) 1 := lt_min (by linarith) one_pos
      rw [div_le_iff₀ hμ] at hS
      refine hG₁ _ _ ?_ (by nlinarith)
      have := neg_abs_le M₁
      nlinarith⟩
  rw [← z9_neg_pt] at il1 el
  -- replace `g` by `G` on both lines
  have eH : ∫ M : ℝ, n21_g X v (z9_pt X M η) / n28_den X ω (z9_pt X M η) =
      ∫ M : ℝ, n28_F X ω v (z9_pt X M η) := by
    refine integral_congr_ae ?_
    filter_upwards [n21_a_ae_line hX v (z9_pt X 0 η) (z9_pt X 1 0) (n21_a_pt_one_ne hX)]
      with r hr
    have e : z9_pt X 0 η + r * z9_pt X 1 0 = z9_pt X r η := by
      simp only [z9_pt]; push_cast; ring
    rw [e] at hr
    rw [n28_F, hr]
  have eD : ∫ r : ℝ, n21_g X v (y₀ + r * z9_pt X m n) / n28_den X ω (y₀ + r * z9_pt X m n) *
      z9_pt X m n = ∫ r : ℝ, n28_F X ω v (y₀ + r * z9_pt X m n) * z9_pt X m n := by
    refine integral_congr_ae ?_
    filter_upwards [n21_a_ae_line hX v y₀ (z9_pt X m n) hmn0] with r hr
    rw [n28_F, hr]
  rw [eH, eD, n28_lineH hX il2 iu2, n28_lineD hp iu1 il1, eu, el]

end MockTheta.N28
