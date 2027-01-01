module

public import MockTheta.N77AD3P409
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# v288 Lemma P409 (3): `ξ_{1/2}𝓡_D = 6g`

For `τ ∈ ℍ`, `y = Im τ`, `𝓡_D(τ) = 1 − 3Σ_{n≥0}aₙ(τ)` with
`aₙ(τ) = (−1)ⁿ(n/3)(1 − E(2n√y))e^{−2πin²τ}` (`E(2n√y) = erf(2n√(πy))`). With the
directional derivatives `F_x = d/dt 𝓡_D(τ + t)`, `F_y = d/dt 𝓡_D(τ + it)` at `t = 0` (termwise,
`n77_ad6_RD_deriv_x`, `n77_ad6_RD_deriv_y`) and `∂_τ̄ = ½(∂_x + i∂_y)`:
`ξ_{1/2}𝓡_D := 2iy^{1/2}·conj(½(F_x + iF_y)) = 6g(τ)` (`n77_ad6_xi_RD`), where
`g(τ) = Σ_{n≥1}(−1)ⁿ(n/3)n e^{2πin²τ}`.
-/

@[expose] public section

open Filter Topology Complex Real Set
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.Indefinite

/-- `aₙ(τ) = (−1)ⁿ(n/3)(1 − E(2n√(Im τ)))e^{−2πin²τ}`. -/
def n77_ad6_a (τ : ℂ) (n : ℕ) : ℂ :=
  (-1) ^ n * n77_ad1_chi3 n * ((1 - erfE (2 * n * √τ.im) : ℝ) : ℂ) *
    cexp (-(2 * π * I * (n : ℂ) ^ 2 * τ))

lemma n77_ad6_RD_eq {τ : ℂ} (hτ : 0 < τ.im) :
    n77_ad2_RD τ = 1 - 3 * ∑' n, n77_ad6_a τ n := by
  have h := (n77_ad2_RD_hasSum0 hτ).tsum_eq
  have e : (fun n : ℕ ↦ (-1) ^ n * n77_ad1_chi3 n * (1 - (erfE (2 * n * √τ.im) : ℂ)) *
      cexp (-(2 * π * I * (n : ℂ) ^ 2 * τ))) = n77_ad6_a τ := by
    funext n; simp [n77_ad6_a]
  rw [e] at h
  rw [h]; ring

lemma n77_ad6_norm_c (n : ℕ) : ‖(-1 : ℂ) ^ n * n77_ad1_chi3 n‖ ≤ 1 := by
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  unfold n77_ad1_chi3
  split_ifs <;> simp

lemma n77_ad6_conj_c (n : ℕ) :
    (starRingEnd ℂ) ((-1 : ℂ) ^ n * n77_ad1_chi3 n) = (-1 : ℂ) ^ n * n77_ad1_chi3 n := by
  rw [map_mul, map_pow, map_neg, map_one]
  unfold n77_ad1_chi3
  split_ifs <;> simp

lemma n77_ad6_norm_E (τ : ℂ) (n : ℕ) :
    ‖cexp (-(2 * π * I * (n : ℂ) ^ 2 * τ))‖ = rexp (2 * π * n ^ 2 * τ.im) := by
  rw [norm_exp]
  congr 1; simp [mul_re, mul_im, pow_two]

/-- `(1 − E(2n√Y))e^{2πn²Y} ≤ e^{−2πn²Y}`. -/
lemma n77_ad6_phi_bound {Y : ℝ} (hY : 0 < Y) (n : ℕ) :
    0 ≤ 1 - erfE (2 * n * √Y) ∧
      (1 - erfE (2 * n * √Y)) * rexp (2 * π * n ^ 2 * Y) ≤ rexp (-(2 * π * n ^ 2 * Y)) := by
  refine ⟨by linarith [erfE_le_one (2 * n * √Y)], ?_⟩
  have h := one_sub_erfE_le (x := 2 * n * √Y) (by positivity)
  have hs : (2 * n * √Y) ^ 2 = 4 * n ^ 2 * Y := by
    rw [mul_pow, Real.sq_sqrt hY.le]; ring
  rw [hs] at h
  calc (1 - erfE (2 * n * √Y)) * rexp (2 * π * n ^ 2 * Y)
      ≤ rexp (-π * (4 * n ^ 2 * Y)) * rexp (2 * π * n ^ 2 * Y) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

lemma n77_ad6_exp_le_geom {y : ℝ} (hy : 0 < y) (n : ℕ) {Y : ℝ} (hY : y / 2 ≤ Y) :
    rexp (-(2 * π * n ^ 2 * Y)) ≤ rexp (-(π * y)) ^ n := by
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have hn : (n : ℝ) ≤ n ^ 2 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith
  have h1 : π * y * n ≤ π * y * n ^ 2 := by
    apply mul_le_mul_of_nonneg_left hn; positivity
  have h2 : 2 * π * n ^ 2 * (y / 2) ≤ 2 * π * n ^ 2 * Y :=
    mul_le_mul_of_nonneg_left hY (by positivity)
  nlinarith

lemma n77_ad6_summable_u {y : ℝ} (hy : 0 < y) (K : ℝ) :
    Summable fun n : ℕ ↦ K * ((n : ℝ) ^ 2 * rexp (-(π * y)) ^ n) := by
  refine Summable.mul_left K ?_
  apply summable_pow_mul_geometric_of_norm_lt_one
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos]

/-- `‖aₙ(τ)‖ ≤ e^{−2πn²y}`. -/
lemma n77_ad6_norm_a {τ : ℂ} (hτ : 0 < τ.im) (n : ℕ) :
    ‖n77_ad6_a τ n‖ ≤ rexp (-(2 * π * n ^ 2 * τ.im)) := by
  obtain ⟨h0, h1⟩ := n77_ad6_phi_bound hτ n
  rw [n77_ad6_a, norm_mul, norm_mul, n77_ad6_norm_E, norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
  calc ‖(-1 : ℂ) ^ n * n77_ad1_chi3 n‖ * (1 - erfE (2 * n * √τ.im)) *
        rexp (2 * π * n ^ 2 * τ.im)
      ≤ 1 * (1 - erfE (2 * n * √τ.im)) * rexp (2 * π * n ^ 2 * τ.im) := by
        gcongr; exact n77_ad6_norm_c n
    _ ≤ _ := by rw [one_mul]; exact h1

lemma n77_ad6_summable_a {τ : ℂ} (hτ : 0 < τ.im) : Summable (n77_ad6_a τ) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (Real.exp_pos (-(π * τ.im))).le
    ?_) fun n ↦ (n77_ad6_norm_a hτ n).trans (n77_ad6_exp_le_geom hτ n (by linarith))
  rw [Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]

/-- The `x`-derivative of `aₙ(τ + t)`. -/
lemma n77_ad6_hasDerivAt_x (τ : ℂ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ n77_ad6_a (τ + s) n)
      (-(2 * π * I * (n : ℂ) ^ 2) * n77_ad6_a (τ + t) n) t := by
  have hE : HasDerivAt (fun s : ℝ ↦ cexp (-(2 * π * I * (n : ℂ) ^ 2 * (τ + s))))
      (cexp (-(2 * π * I * (n : ℂ) ^ 2 * (τ + t))) * (-(2 * π * I * (n : ℂ) ^ 2))) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(2 * π * I * (n : ℂ) ^ 2 * (τ + s)))
        (-(2 * π * I * (n : ℂ) ^ 2)) t := by
      have := ((hasDerivAt_id t).ofReal_comp.const_add τ).const_mul (-(2 * π * I * (n : ℂ) ^ 2))
      simpa using this
    exact h1.cexp
  have hy : ∀ s : ℝ, (τ + s).im = τ.im := fun s ↦ by simp
  simp only [n77_ad6_a, hy]
  convert hE.const_mul ((-1) ^ n * n77_ad1_chi3 n * ((1 - erfE (2 * n * √τ.im) : ℝ) : ℂ))
    using 1
  ring

/-- `φₙ(Y) = 1 − E(2n√Y)` has derivative `−2n e^{−4πn²Y}/√Y` at `Y > 0`. -/
lemma n77_ad6_hasDerivAt_phi (n : ℕ) {Y : ℝ} (hY : 0 < Y) :
    HasDerivAt (fun Z : ℝ ↦ 1 - erfE (2 * n * √Z))
      (-(2 * n * rexp (-(4 * π * n ^ 2 * Y)) / √Y)) Y := by
  have hs := Real.hasDerivAt_sqrt hY.ne'
  have h := ((hasDerivAt_erfE (2 * n * √Y)).comp Y (hs.const_mul (2 * (n : ℝ)))).const_sub 1
  have hsY : 0 < √Y := Real.sqrt_pos.2 hY
  have e : -π * (2 * n * √Y) ^ 2 = -(4 * π * n ^ 2 * Y) := by
    rw [mul_pow, Real.sq_sqrt hY.le]; ring
  refine h.congr_deriv ?_
  rw [e]; field_simp

/-- The `y`-derivative of `aₙ(τ + it)` at `t` with `Im τ + t > 0`. -/
def n77_ad6_ay (τ : ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  (-1) ^ n * n77_ad1_chi3 n *
    (((-(2 * n * rexp (-(4 * π * n ^ 2 * (τ.im + t))) / √(τ.im + t))) : ℝ) : ℂ) *
      cexp (-(2 * π * I * (n : ℂ) ^ 2 * (τ + t * I))) +
    2 * π * (n : ℂ) ^ 2 * n77_ad6_a (τ + t * I) n

lemma n77_ad6_hasDerivAt_y (τ : ℂ) (n : ℕ) {t : ℝ} (ht : 0 < τ.im + t) :
    HasDerivAt (fun s : ℝ ↦ n77_ad6_a (τ + s * I) n) (n77_ad6_ay τ n t) t := by
  have hE : HasDerivAt (fun s : ℝ ↦ cexp (-(2 * π * I * (n : ℂ) ^ 2 * (τ + s * I))))
      (cexp (-(2 * π * I * (n : ℂ) ^ 2 * (τ + t * I))) * (2 * π * (n : ℂ) ^ 2)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(2 * π * I * (n : ℂ) ^ 2 * (τ + s * I)))
        (2 * π * (n : ℂ) ^ 2) t := by
      have := (((hasDerivAt_id t).ofReal_comp.mul_const I).const_add τ).const_mul
        (-(2 * π * I * (n : ℂ) ^ 2))
      convert this using 1
      all_goals first
        | rfl
        | (funext s; simp)
        | (push_cast; ring_nf; rw [I_sq]; ring)
    exact h1.cexp
  have hφ : HasDerivAt (fun s : ℝ ↦ ((1 - erfE (2 * n * √(τ.im + s)) : ℝ) : ℂ))
      (((-(2 * n * rexp (-(4 * π * n ^ 2 * (τ.im + t))) / √(τ.im + t))) : ℝ) : ℂ) t := by
    have := (n77_ad6_hasDerivAt_phi n ht).comp t ((hasDerivAt_id t).const_add τ.im)
    simpa using this.ofReal_comp
  have hy : ∀ s : ℝ, (τ + s * I).im = τ.im + s := fun s ↦ by simp
  simp only [n77_ad6_a, hy]
  have := (hφ.mul hE).const_mul ((-1) ^ n * n77_ad1_chi3 n)
  convert this using 1
  · funext s; simp only [Pi.mul_apply]; ring
  · rw [n77_ad6_ay, n77_ad6_a, hy]; ring

/-- Bound of the `y`-derivative on `|t| < y/2`. -/
lemma n77_ad6_norm_ay {τ : ℂ} (hτ : 0 < τ.im) (n : ℕ) {t : ℝ} (ht : t ∈ Ioo (-(τ.im / 2))
    (τ.im / 2)) :
    ‖n77_ad6_ay τ n t‖ ≤ (2 / √(τ.im / 2) + 2 * π) * ((n : ℝ) ^ 2 * rexp (-(π * τ.im)) ^ n) := by
  obtain ⟨ht1, ht2⟩ := ht
  set Y := τ.im + t with hYdef
  have hY : τ.im / 2 < Y := by linarith
  have hY0 : 0 < Y := by linarith
  have hy2 : 0 < τ.im / 2 := by linarith
  have hgeo := n77_ad6_exp_le_geom hτ n hY.le
  have hEn : ‖cexp (-(2 * π * I * (n : ℂ) ^ 2 * (τ + t * I)))‖ = rexp (2 * π * n ^ 2 * Y) := by
    rw [n77_ad6_norm_E]; simp [hYdef]
  have ha := n77_ad6_norm_a (τ := τ + t * I) (by simp; linarith) n
  have hIm : (τ + t * I).im = Y := by simp [hYdef]
  rw [hIm] at ha
  have hn : (n : ℝ) ≤ n ^ 2 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith
  -- first term
  have h1 : ‖(-1 : ℂ) ^ n * n77_ad1_chi3 n *
      (((-(2 * n * rexp (-(4 * π * n ^ 2 * Y)) / √Y)) : ℝ) : ℂ) *
        cexp (-(2 * π * I * (n : ℂ) ^ 2 * (τ + t * I)))‖ ≤
      2 / √(τ.im / 2) * ((n : ℝ) ^ 2 * rexp (-(π * τ.im)) ^ n) := by
    rw [norm_mul, norm_mul, hEn, norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity)]
    have hsq : √(τ.im / 2) ≤ √Y := Real.sqrt_le_sqrt hY.le
    have hsq0 : 0 < √(τ.im / 2) := Real.sqrt_pos.2 hy2
    have he : rexp (-(4 * π * n ^ 2 * Y)) * rexp (2 * π * n ^ 2 * Y) =
        rexp (-(2 * π * n ^ 2 * Y)) := by rw [← Real.exp_add]; congr 1; ring
    calc ‖(-1 : ℂ) ^ n * n77_ad1_chi3 n‖ * (2 * n * rexp (-(4 * π * n ^ 2 * Y)) / √Y) *
          rexp (2 * π * n ^ 2 * Y)
        ≤ 1 * (2 * n * rexp (-(4 * π * n ^ 2 * Y)) / √Y) * rexp (2 * π * n ^ 2 * Y) := by
          gcongr; exact n77_ad6_norm_c n
      _ = 2 * n / √Y * rexp (-(2 * π * n ^ 2 * Y)) := by rw [← he]; ring
      _ ≤ 2 * n ^ 2 / √(τ.im / 2) * rexp (-(π * τ.im)) ^ n := by
          gcongr
      _ = _ := by ring
  have h2 : ‖2 * π * (n : ℂ) ^ 2 * n77_ad6_a (τ + t * I) n‖ ≤
      2 * π * ((n : ℝ) ^ 2 * rexp (-(π * τ.im)) ^ n) := by
    rw [norm_mul]
    have : ‖2 * π * (n : ℂ) ^ 2‖ = 2 * π * n ^ 2 := by
      rw [norm_mul, norm_mul, norm_pow]; simp [abs_of_pos Real.pi_pos]
    rw [this]
    calc 2 * π * n ^ 2 * ‖n77_ad6_a (τ + t * I) n‖ ≤ 2 * π * n ^ 2 * rexp (-(π * τ.im)) ^ n := by
          gcongr; exact ha.trans hgeo
      _ = _ := by ring
  rw [n77_ad6_ay]
  refine (norm_add_le _ _).trans ?_
  rw [add_mul]
  exact add_le_add h1 h2

/-- `d/dt 𝓡_D(τ + t)|_{t=0} = −3Σ(−2πin²)aₙ(τ)`. -/
theorem n77_ad6_RD_deriv_x {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt (fun t : ℝ ↦ n77_ad2_RD (τ + t))
      (-3 * ∑' n : ℕ, -(2 * π * I * (n : ℂ) ^ 2) * n77_ad6_a τ n) 0 := by
  have hb : ∀ n : ℕ, ∀ t : ℝ, ‖-(2 * π * I * (n : ℂ) ^ 2) * n77_ad6_a (τ + t) n‖ ≤
      2 * π * ((n : ℝ) ^ 2 * rexp (-(π * τ.im)) ^ n) := by
    intro n t
    have ha := n77_ad6_norm_a (τ := τ + t) (by simpa using hτ) n
    simp only [add_im, ofReal_im, add_zero] at ha
    rw [norm_mul]
    have : ‖-(2 * π * I * (n : ℂ) ^ 2)‖ = 2 * π * n ^ 2 := by
      rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_pow]; simp [abs_of_pos Real.pi_pos]
    rw [this]
    calc 2 * π * n ^ 2 * ‖n77_ad6_a (τ + t) n‖ ≤ 2 * π * n ^ 2 * rexp (-(π * τ.im)) ^ n := by
          gcongr; exact ha.trans (n77_ad6_exp_le_geom hτ n (by linarith))
      _ = _ := by ring
  have h := hasDerivAt_tsum (n77_ad6_summable_u hτ (2 * π)) (fun n t ↦ n77_ad6_hasDerivAt_x τ n t)
    hb (y₀ := 0) (by simpa using n77_ad6_summable_a hτ) 0
  simp only [ofReal_zero, add_zero] at h
  have h2 := (h.const_mul (-3)).const_add 1
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  simp only
  rw [n77_ad6_RD_eq (by simpa using hτ)]
  ring

/-- `d/dt 𝓡_D(τ + it)|_{t=0} = −3Σ aₙ'`. -/
theorem n77_ad6_RD_deriv_y {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt (fun t : ℝ ↦ n77_ad2_RD (τ + t * I)) (-3 * ∑' n : ℕ, n77_ad6_ay τ n 0) 0 := by
  have hy2 : 0 < τ.im / 2 := by linarith
  have hmem : (0 : ℝ) ∈ Ioo (-(τ.im / 2)) (τ.im / 2) := ⟨by linarith, hy2⟩
  have h := hasDerivAt_tsum_of_isPreconnected (n77_ad6_summable_u hτ (2 / √(τ.im / 2) + 2 * π))
    isOpen_Ioo isPreconnected_Ioo
    (fun n t ht ↦ n77_ad6_hasDerivAt_y τ n (by linarith [ht.1]))
    (fun n t ht ↦ n77_ad6_norm_ay hτ n ht) hmem
    (by simpa using n77_ad6_summable_a hτ) hmem
  have h2 := (h.const_mul (-3)).const_add 1
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hmem] with t ht
  rw [n77_ad6_RD_eq (by simp; linarith [ht.1])]
  ring

/-- **`ξ_{1/2}𝓡_D = 6g`**: with `F_x`, `F_y` the derivatives of `𝓡_D` along `τ + t` and
`τ + it` at `t = 0`, `2i√y·conj(½(F_x + iF_y)) = 6g(τ)`. -/
theorem n77_ad6_xi_RD {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ Fx Fy : ℂ, HasDerivAt (fun t : ℝ ↦ n77_ad2_RD (τ + t)) Fx 0 ∧
      HasDerivAt (fun t : ℝ ↦ n77_ad2_RD (τ + t * I)) Fy 0 ∧
      2 * I * ((√τ.im : ℝ) : ℂ) * (starRingEnd ℂ) ((Fx + I * Fy) / 2) = 6 * n77_ad2_g τ := by
  refine ⟨_, _, n77_ad6_RD_deriv_x hτ, n77_ad6_RD_deriv_y hτ, ?_⟩
  have hy2 : 0 < τ.im / 2 := by linarith
  have sx : Summable fun n : ℕ ↦ -(2 * π * I * (n : ℂ) ^ 2) * n77_ad6_a τ n := by
    refine Summable.of_norm_bounded (n77_ad6_summable_u hτ (2 * π)) fun n ↦ ?_
    have ha := (n77_ad6_norm_a hτ n).trans (n77_ad6_exp_le_geom hτ n (by linarith))
    rw [norm_mul]
    have : ‖-(2 * π * I * (n : ℂ) ^ 2)‖ = 2 * π * n ^ 2 := by
      rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_pow]; simp [abs_of_pos Real.pi_pos]
    rw [this]
    calc 2 * π * n ^ 2 * ‖n77_ad6_a τ n‖ ≤ 2 * π * n ^ 2 * rexp (-(π * τ.im)) ^ n := by gcongr
      _ = _ := by ring
  have sy : Summable fun n : ℕ ↦ n77_ad6_ay τ n 0 :=
    Summable.of_norm_bounded (n77_ad6_summable_u hτ (2 / √(τ.im / 2) + 2 * π))
      fun n ↦ n77_ad6_norm_ay hτ n ⟨by linarith, hy2⟩
  -- termwise identity
  set T : ℕ → ℂ := fun n ↦ (-3 * (-(2 * π * I * (n : ℂ) ^ 2) * n77_ad6_a τ n) +
    I * (-3 * n77_ad6_ay τ n 0)) / 2 with hT
  have hsum : HasSum T ((-3 * ∑' n : ℕ, -(2 * π * I * (n : ℂ) ^ 2) * n77_ad6_a τ n +
      I * (-3 * ∑' n : ℕ, n77_ad6_ay τ n 0)) / 2) := by
    have := ((sx.hasSum.mul_left (-3)).add ((sy.hasSum.mul_left (-3)).mul_left I)).div_const 2
    exact this
  have hconj := (Complex.hasSum_conj'.2 hsum).mul_left (2 * I * ((√τ.im : ℝ) : ℂ))
  have hy : 0 < √τ.im := Real.sqrt_pos.2 hτ
  have hg : HasSum (fun n : ℕ ↦ 6 * ((-1) ^ n * n77_ad1_chi3 n * n *
      cexp (2 * π * I * (n : ℂ) ^ 2 * τ))) (6 * n77_ad2_g τ) := by
    refine HasSum.mul_left 6 (Summable.hasSum ?_)
    refine Summable.of_norm_bounded (n77_ad6_summable_u hτ 1) fun n ↦ ?_
    rw [norm_mul, norm_mul]
    have hE : ‖cexp (2 * π * I * (n : ℂ) ^ 2 * τ)‖ = rexp (-(2 * π * n ^ 2 * τ.im)) := by
      rw [norm_exp]
      congr 1; simp [mul_re, mul_im, pow_two]
    rw [hE, Complex.norm_natCast]
    have hn : (n : ℝ) ≤ n ^ 2 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith
    calc ‖(-1 : ℂ) ^ n * n77_ad1_chi3 n‖ * n * rexp (-(2 * π * n ^ 2 * τ.im))
        ≤ 1 * n ^ 2 * rexp (-(π * τ.im)) ^ n := by
          gcongr
          · exact n77_ad6_norm_c n
          · exact n77_ad6_exp_le_geom hτ n (by linarith)
      _ = _ := by ring
  refine hconj.unique (hg.congr_fun fun n ↦ ?_)
  -- the `n`-th terms agree
  set c : ℂ := (-1) ^ n * n77_ad1_chi3 n with hcdef
  set φd : ℝ := -(2 * n * rexp (-(4 * π * n ^ 2 * τ.im)) / √τ.im) with hφd
  set E := cexp (-(2 * π * I * (n : ℂ) ^ 2 * τ)) with hEdef
  have hTn : T n = -(3 / 2) * I * (c * (φd : ℂ) * E) := by
    simp only [hT, n77_ad6_ay, n77_ad6_a, ofReal_zero, zero_mul, add_zero]
    rw [← hcdef, ← hEdef]
    simp only [hφd]
    ring_nf
  rw [hTn]
  have hc := n77_ad6_conj_c n
  rw [← hcdef] at hc
  have hE2 : (starRingEnd ℂ) E * ((rexp (-(4 * π * n ^ 2 * τ.im)) : ℝ) : ℂ) =
      cexp (2 * π * I * (n : ℂ) ^ 2 * τ) := by
    rw [hEdef, ← Complex.exp_conj, ofReal_exp, ← Complex.exp_add]; congr 1
    apply Complex.ext <;> simp [mul_re, mul_im, pow_two] <;> ring
  have hs0 : ((√τ.im : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  simp only [map_mul, map_neg, map_div₀, map_ofNat, conj_I, Complex.conj_ofReal, hc]
  rw [← hE2, hφd]
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

end MockTheta.N77
