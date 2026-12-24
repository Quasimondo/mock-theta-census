module

public import MockTheta.N74KG
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# v121 Lemma P102 (i): finite and infinite products against the integrals `g₁`, `g₂`

Let `z ∈ ℂ` with `|z| = 1`, `s = Re z > 0` (in v121 `z = t̂ = sin ε − i·cos ε` on the ray
`arg x = ε`), `h = |t| > 0`, `Q^u = e^{−uhz}`, and `|η| = 1`. With
`φ_σ(w) = e^{−σw}/(1 − e^{−w}) − 1/w` and `E(x) = e^{−xz}`:

  `−log|Π_{j<m} (1 − η·E((j + σ)h))| − g_η(mh)/h
    = Re Σ_{n ≥ 1} η^n (1 − E(nmh))/n · φ_σ(nhz)`

(the series of `−log(1 − ·)`, the geometric sum in `j`, and `g_η(b) = Re[(Li₂(η) −
Li₂(ηE(b)))/z]`). Since `|φ_σ(w)| ≤ 8` for `|w| ≤ ½` and `|φ_σ(w)| ≤ e^{−σ Re w}/(1 − e^{−s/2})
+ 1/|w|` beyond, the right side is at most `2K(1 + log(1/h)) + 4/((1 − e^{−s})s) + 4`
(`n74_k_P102_fin`). This replaces the bounded-variation argument of v121 by the series; the
statement is the same. For `m = ∞` the bound passes to the limit (`n74_k_P102_inf`).
-/

@[expose] public section

open Complex Filter Topology Finset
open scoped Real

noncomputable section

namespace MockTheta.N74

open MockTheta.V210

/-- `E(x) = e^{−xz}`. -/
def n74_k_E (z : ℂ) (x : ℝ) : ℂ := cexp (-((x : ℂ) * z))

/-- `φ_σ(uz) = e^{−σuz}/(1 − e^{−uz}) − 1/(uz)`. -/
def n74_k_φ (z : ℂ) (σ u : ℝ) : ℂ := n74_k_E z (σ * u) / (1 - n74_k_E z u) - 1 / ((u : ℂ) * z)

lemma n74_k_E_norm (z : ℂ) (x : ℝ) : ‖n74_k_E z x‖ = Real.exp (-(x * z.re)) := by
  rw [n74_k_E, n74_k_norm_exp_neg]

lemma n74_k_E_add (z : ℂ) (x y : ℝ) : n74_k_E z (x + y) = n74_k_E z x * n74_k_E z y := by
  simp only [n74_k_E, ← Complex.exp_add]; push_cast; ring_nf

lemma n74_k_E_pow (z : ℂ) (x : ℝ) (n : ℕ) : n74_k_E z x ^ n = n74_k_E z (n * x) := by
  simp only [n74_k_E, ← Complex.exp_nat_mul]; push_cast; ring_nf

lemma n74_k_E_lt {z : ℂ} (hz : 0 < z.re) {x : ℝ} (hx : 0 < x) : ‖n74_k_E z x‖ < 1 := by
  rw [n74_k_E_norm, Real.exp_lt_one_iff]; have := mul_pos hx hz; linarith

lemma n74_k_E_ne {z : ℂ} (hz : 0 < z.re) {x : ℝ} (hx : 0 < x) : 1 - n74_k_E z x ≠ 0 := by
  intro h
  have := n74_k_E_lt hz hx
  rw [← sub_eq_zero.1 h, norm_one] at this
  exact lt_irrefl _ this

/-! ### Bounds for `φ_σ` -/

/-- `|φ_σ(uz)| ≤ 8` for `0 < u ≤ ½`, `0 ≤ σ ≤ 3/2`. -/
lemma n74_k_φ_small {z : ℂ} (hz1 : ‖z‖ = 1) {σ u : ℝ} (hσ0 : 0 ≤ σ)
    (hσ : σ ≤ 3 / 2) (hu0 : 0 < u) (hu : u ≤ 1 / 2) : ‖n74_k_φ z σ u‖ ≤ 8 := by
  set w : ℂ := (u : ℂ) * z
  have hw : ‖w‖ = u := by simp [w, hz1, abs_of_pos hu0]
  have hw0 : w ≠ 0 := by rw [← norm_pos_iff, hw]; exact hu0
  have hE : n74_k_E z u = cexp (-w) := rfl
  have hF : n74_k_E z (σ * u) = cexp (-((σ : ℂ) * w)) := by
    simp only [n74_k_E, w]; push_cast; ring_nf
  have h1 : ‖cexp (-w) - 1 - (-w)‖ ≤ u ^ 2 := by
    have := Complex.norm_exp_sub_one_sub_id_le (x := -w) (by rw [norm_neg, hw]; linarith)
    rwa [norm_neg, hw] at this
  have hσw : ‖-((σ : ℂ) * w)‖ = σ * u := by
    rw [norm_neg, norm_mul, hw, Complex.norm_real, Real.norm_of_nonneg hσ0]
  have h2 : ‖cexp (-((σ : ℂ) * w)) - 1‖ ≤ 2 * (σ * u) := by
    have := Complex.norm_exp_sub_one_le (x := -((σ : ℂ) * w)) (by rw [hσw]; nlinarith)
    rwa [hσw] at this
  have hd : u / 2 ≤ ‖1 - cexp (-w)‖ := by
    have : ‖w‖ - ‖cexp (-w) - 1 - (-w)‖ ≤ ‖1 - cexp (-w)‖ := by
      have := norm_sub_norm_le w (cexp (-w) - 1 - (-w))
      calc ‖w‖ - ‖cexp (-w) - 1 - (-w)‖ ≤ ‖w - (cexp (-w) - 1 - (-w))‖ := this
        _ = ‖1 - cexp (-w)‖ := by congr 1; ring
    rw [hw] at this; nlinarith
  have hne : 1 - cexp (-w) ≠ 0 := by
    intro h; rw [h, norm_zero] at hd; linarith
  have key : n74_k_φ z σ u = (w * (cexp (-((σ : ℂ) * w)) - 1) + (cexp (-w) - 1 - (-w))) /
      (w * (1 - cexp (-w))) := by
    rw [n74_k_φ, hF, hE]
    change cexp (-((σ : ℂ) * w)) / (1 - cexp (-w)) - 1 / w = _
    field_simp
    ring
  rw [key, norm_div, norm_mul, hw]
  have hn : ‖w * (cexp (-((σ : ℂ) * w)) - 1) + (cexp (-w) - 1 - (-w))‖ ≤ 4 * u ^ 2 := by
    calc _ ≤ ‖w * (cexp (-((σ : ℂ) * w)) - 1)‖ + ‖cexp (-w) - 1 - (-w)‖ := norm_add_le _ _
      _ ≤ u * (2 * (σ * u)) + u ^ 2 := by
        rw [norm_mul, hw]; gcongr
      _ ≤ 4 * u ^ 2 := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ 4 * u ^ 2 := hn
    _ = 8 * (u * (u / 2)) := by ring
    _ ≤ 8 * (u * ‖1 - cexp (-w)‖) := by gcongr

/-- `|φ_σ(uz)| ≤ e^{−σsu}/(1 − e^{−su₀}) + 1/u` for `u ≥ u₀ > 0`. -/
lemma n74_k_φ_large {z : ℂ} (hz1 : ‖z‖ = 1) (hz : 0 < z.re) {σ u u₀ : ℝ} (hu₀ : 0 < u₀)
    (hu : u₀ ≤ u) :
    ‖n74_k_φ z σ u‖ ≤ Real.exp (-(σ * u * z.re)) / (1 - Real.exp (-(z.re * u₀))) + 1 / u := by
  have hu0 : 0 < u := hu₀.trans_le hu
  have hc : 0 < 1 - Real.exp (-(z.re * u₀)) := by
    rw [sub_pos, Real.exp_lt_one_iff]; have := mul_pos hz hu₀; linarith
  have hd : 1 - Real.exp (-(z.re * u₀)) ≤ ‖1 - n74_k_E z u‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (n74_k_E z u)
    rw [norm_one, n74_k_E_norm] at h1
    have : Real.exp (-(u * z.re)) ≤ Real.exp (-(z.re * u₀)) :=
      Real.exp_le_exp.2 (by nlinarith)
    linarith
  rw [n74_k_φ]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div, n74_k_E_norm]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le hc hd
  · rw [norm_div, norm_one, norm_mul, hz1, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hu0.le]

/-! ### The series identity -/

/-- The `n`-th term `η^{n+1}(1 − E((n+1)mh))/(n+1)·φ_σ((n+1)h)`. -/
def n74_k_T (η z : ℂ) (σ h : ℝ) (m n : ℕ) : ℂ :=
  η ^ (n + 1) * (1 - n74_k_E z ((n + 1 : ℕ) * (m * h))) / ((n : ℂ) + 1) *
    n74_k_φ z σ ((n + 1 : ℕ) * h)

/-- The series identity for the finite products. -/
theorem n74_k_hasSum_T {η z : ℂ} (hη : ‖η‖ = 1) (hz : 0 < z.re) {σ h : ℝ} (hσ : 0 < σ)
    (hh : 0 < h) (m : ℕ) :
    HasSum (n74_k_T η z σ h m)
      (∑ j ∈ range m, -Complex.log (1 - η * n74_k_E z ((j + σ) * h)) -
        (Li2 η - Li2 (η * n74_k_E z (m * h))) / ((h : ℂ) * z)) := by
  have hz0 : z ≠ 0 := by intro h0; rw [h0] at hz; simp at hz
  have hjpos : ∀ j : ℕ, 0 < ((j : ℝ) + σ) * h := fun j ↦ by positivity
  have hw : ∀ j : ℕ, ‖η * n74_k_E z ((j + σ) * h)‖ < 1 := fun j ↦ by
    rw [norm_mul, hη, one_mul]; exact n74_k_E_lt hz (hjpos j)
  -- the logarithms
  have hL := hasSum_sum (s := range m) fun j _ ↦ hasSum_log_succ (hw j)
  -- the dilogarithms
  have hm1 : ‖η * n74_k_E z (m * h)‖ ≤ 1 := by
    rw [norm_mul, hη, one_mul, n74_k_E_norm]
    have := mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hh.le) hz.le
    exact Real.exp_le_one_iff.2 (by linarith)
  have hD := ((n74_k_Li2_hasSum hη.le).sub (n74_k_Li2_hasSum hm1)).div_const ((h : ℂ) * z)
  convert hL.sub hD using 1
  funext n
  -- the geometric sum
  set x : ℂ := n74_k_E z ((n + 1 : ℕ) * h)
  have hx : x ≠ 1 := fun h1 ↦ n74_k_E_ne hz (by positivity : (0 : ℝ) < (n + 1 : ℕ) * h)
    (by rw [show n74_k_E z ((n + 1 : ℕ) * h) = x from rfl, h1, sub_self])
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
  have hgeo : ∑ j ∈ range m, (η * n74_k_E z ((j + σ) * h)) ^ (n + 1) / ((n : ℂ) + 1) =
      η ^ (n + 1) * n74_k_E z (σ * ((n + 1 : ℕ) * h)) * (1 - n74_k_E z ((n + 1 : ℕ) * (m * h))) /
        ((1 - x) * ((n : ℂ) + 1)) := by
    have e1 : ∀ j : ℕ, (η * n74_k_E z ((j + σ) * h)) ^ (n + 1) / ((n : ℂ) + 1) =
        η ^ (n + 1) * n74_k_E z (σ * ((n + 1 : ℕ) * h)) / ((n : ℂ) + 1) * x ^ j := by
      intro j
      rw [mul_pow, n74_k_E_pow, n74_k_E_pow]
      have : n74_k_E z (((n + 1 : ℕ) : ℝ) * ((j + σ) * h)) =
          n74_k_E z (σ * ((n + 1 : ℕ) * h)) * n74_k_E z (j * ((n + 1 : ℕ) * h)) := by
        rw [← n74_k_E_add]; congr 1; ring
      rw [this]; ring
    simp_rw [e1, ← mul_sum, geom_sum_eq hx]
    have e2 : x ^ m = n74_k_E z ((n + 1 : ℕ) * (m * h)) := by
      rw [n74_k_E_pow]; push_cast; ring_nf
    rw [e2]
    have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp
    ring
  rw [hgeo, n74_k_T, n74_k_φ, mul_pow, n74_k_E_pow]
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hu0 : (((n + 1 : ℕ) : ℝ) * h : ℝ) ≠ 0 := by positivity
  have hu0' : (((((n + 1 : ℕ) : ℝ) * h : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hu0
  rw [show n74_k_E z ((n + 1 : ℕ) * h) = x from rfl]
  have e3 : ((((n + 1 : ℕ) : ℝ) * h : ℝ) : ℂ) = ((n : ℂ) + 1) * h := by push_cast; ring
  rw [e3]
  field_simp

/-! ### The bound -/

/-- The constant `K = 10 + 1/(1 − e^{−s/2})` bounding `|φ_σ(uz)|` for all `u > 0`. -/
def n74_k_K (z : ℂ) : ℝ := 10 + 1 / (1 - Real.exp (-(z.re * (1 / 2))))

lemma n74_k_φ_le_K {z : ℂ} (hz1 : ‖z‖ = 1) (hz : 0 < z.re) {σ u : ℝ} (hσ0 : 0 ≤ σ)
    (hσ : σ ≤ 3 / 2) (hu0 : 0 < u) : ‖n74_k_φ z σ u‖ ≤ n74_k_K z := by
  have hc : 0 < 1 - Real.exp (-(z.re * (1 / 2))) := by
    rw [sub_pos, Real.exp_lt_one_iff]; linarith
  have hc' : 0 ≤ 1 / (1 - Real.exp (-(z.re * (1 / 2)))) := (one_div_pos.2 hc).le
  rcases le_or_gt u (1 / 2) with h | h
  · have := n74_k_φ_small hz1 hσ0 hσ hu0 h
    unfold n74_k_K; linarith
  · have := n74_k_φ_large (σ := σ) hz1 hz (by norm_num : (0 : ℝ) < 1 / 2) h.le
    have h1 : Real.exp (-(σ * u * z.re)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by have := mul_nonneg (mul_nonneg hσ0 hu0.le) hz.le; linarith)
    have h2 : Real.exp (-(σ * u * z.re)) / (1 - Real.exp (-(z.re * (1 / 2)))) ≤
        1 / (1 - Real.exp (-(z.re * (1 / 2)))) := div_le_div_of_nonneg_right h1 hc.le
    have h3 : 1 / u ≤ 2 := by rw [div_le_iff₀ hu0]; linarith
    unfold n74_k_K; linarith

lemma n74_k_T_norm {η z : ℂ} (hη : ‖η‖ = 1) (hz : 0 < z.re) {σ h : ℝ} (hh : 0 < h) (m n : ℕ) :
    ‖n74_k_T η z σ h m n‖ ≤ 2 / ((n : ℝ) + 1) * ‖n74_k_φ z σ ((n + 1 : ℕ) * h)‖ := by
  rw [n74_k_T, norm_mul, norm_div, norm_mul, norm_pow, hη, one_pow, one_mul, n74_k_norm_succ]
  gcongr
  calc ‖1 - n74_k_E z ((n + 1 : ℕ) * (m * h))‖ ≤ ‖(1 : ℂ)‖ + ‖n74_k_E z ((n + 1 : ℕ) * (m * h))‖ :=
        norm_sub_le _ _
    _ ≤ 1 + 1 := by
      rw [norm_one, n74_k_E_norm]
      gcongr
      exact Real.exp_le_one_iff.2 (by
        have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (n + 1)) (mul_nonneg (Nat.cast_nonneg m)
          hh.le)) hz.le
        linarith)
    _ = 2 := by norm_num

/-- The bound for the series: `|Σ T| ≤ 2K(1 + log(1/h)) + 4/((1 − e^{−s})s) + 4` for
`0 < h ≤ ½`, `½ ≤ σ ≤ 3/2`. -/
theorem n74_k_tsum_T_le {η z : ℂ} (hη : ‖η‖ = 1) (hz1 : ‖z‖ = 1) (hz : 0 < z.re) {σ h : ℝ}
    (hσ1 : 1 / 2 ≤ σ) (hσ2 : σ ≤ 3 / 2) (hh : 0 < h) (hh2 : h ≤ 1 / 2) (m : ℕ) :
    ‖∑' n, n74_k_T η z σ h m n‖ ≤ 2 * n74_k_K z * (1 + Real.log (1 / h)) +
      4 / ((1 - Real.exp (-z.re)) * z.re) + 4 := by
  set s := z.re
  set N := ⌊1 / h⌋₊
  have hN1 : (N : ℝ) ≤ 1 / h := Nat.floor_le (by positivity)
  have hN2 : 1 / h < N + 1 := Nat.lt_floor_add_one _
  have hNpos : 1 ≤ N := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hh]; linarith)
  have hNpos' : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have hNh : 1 / (N : ℝ) ≤ 2 * h := by
    rw [div_le_iff₀ (by linarith)]
    have : 1 / h - 1 < N := by linarith
    have h2 : 1 / h - 1 ≥ 1 / (2 * h) := by
      rw [ge_iff_le, div_le_iff₀ (by positivity)]
      have : 1 / h * (2 * h) = 2 := by field_simp
      nlinarith
    have : 1 / (2 * h) < N := by linarith
    rw [div_lt_iff₀ (by positivity)] at this; linarith
  set c := 1 - Real.exp (-s)
  have hc : 0 < c := by simp only [c]; rw [sub_pos, Real.exp_lt_one_iff]; linarith
  set r := Real.exp (-(s * h / 2))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by have := mul_pos hz hh; linarith)
  -- the tail bound
  set b : ℕ → ℝ := fun n ↦ 2 * h / c * r ^ (n + 1) + 2 / h * (1 / ((n : ℝ) + N + 1) ^ 2)
  have htail : ∀ n, ‖n74_k_T η z σ h m (n + N)‖ ≤ b n := by
    intro n
    set u : ℝ := ((n + N + 1 : ℕ) : ℝ) * h
    have hu1 : 1 ≤ u := by
      simp only [u]; push_cast
      have : 1 / h < n + N + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
      rw [div_lt_iff₀ hh] at this; linarith
    have hu0 : 0 < u := by linarith
    have h1 := n74_k_T_norm hη hz (σ := σ) hh m (n + N)
    have h2 := n74_k_φ_large (σ := σ) hz1 hz one_pos hu1
    have hφ : ‖n74_k_φ z σ ((n + N + 1 : ℕ) * h)‖ ≤ Real.exp (-(u * s / 2)) / c + 1 / u := by
      have h3 : Real.exp (-(σ * u * z.re)) ≤ Real.exp (-(u * s / 2)) := by
        apply Real.exp_le_exp.2
        have := mul_nonneg (sub_nonneg.2 hσ1) (mul_pos hu0 hz).le
        simp only [s] at this ⊢; nlinarith
      have h4 : (1 - Real.exp (-(z.re * 1))) = c := by simp [c, s]
      rw [h4] at h2
      calc ‖n74_k_φ z σ ((n + N + 1 : ℕ) * h)‖ ≤ _ := h2
        _ ≤ _ := by gcongr
    have hk : (0 : ℝ) < ((n + N : ℕ) : ℝ) + 1 := by positivity
    have e1 : 2 / (((n + N : ℕ) : ℝ) + 1) = 2 * h / u := by
      simp only [u]; push_cast; field_simp
    have hex : Real.exp (-(u * s / 2)) ≤ r ^ (n + 1) := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.2
      simp only [u]; push_cast
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (mul_pos hh hz).le
      nlinarith
    calc ‖n74_k_T η z σ h m (n + N)‖
        ≤ 2 / (((n + N : ℕ) : ℝ) + 1) * ‖n74_k_φ z σ ((n + N + 1 : ℕ) * h)‖ := h1
      _ ≤ 2 * h / u * (Real.exp (-(u * s / 2)) / c + 1 / u) := by
        rw [e1]; gcongr
      _ = 2 * h / u / c * Real.exp (-(u * s / 2)) + 2 * h / u ^ 2 := by ring
      _ ≤ 2 * h / c * r ^ (n + 1) + 2 / h * (1 / ((n : ℝ) + N + 1) ^ 2) := by
        have hA : 2 * h / u / c * Real.exp (-(u * s / 2)) ≤ 2 * h / c * r ^ (n + 1) := by
          have h6 : 2 * h / u ≤ 2 * h := by rw [div_le_iff₀ hu0]; nlinarith
          have h5 : 2 * h / u / c ≤ 2 * h / c := div_le_div_of_nonneg_right h6 hc.le
          exact mul_le_mul h5 hex (Real.exp_pos _).le (by positivity)
        have hB : 2 * h / u ^ 2 = 2 / h * (1 / ((n : ℝ) + N + 1) ^ 2) := by
          simp only [u]; push_cast; field_simp
        linarith
  have hsr : Summable fun n : ℕ ↦ r ^ (n + 1) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left r |>.congr fun n ↦ by ring
  have hsq : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + N + 1) ^ 2 := by
    have := (summable_nat_add_iff (N + 1)).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    exact this.congr fun n ↦ by push_cast; ring_nf
  have hsb : Summable b := (hsr.mul_left _).add (hsq.mul_left _)
  have hsT' : Summable fun n ↦ ‖n74_k_T η z σ h m (n + N)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) htail hsb
  have hsT : Summable fun n ↦ ‖n74_k_T η z σ h m n‖ := (summable_nat_add_iff N).1 hsT'
  -- the head
  have hhead : ∑ i ∈ range N, ‖n74_k_T η z σ h m i‖ ≤ 2 * n74_k_K z * (1 + Real.log (1 / h)) := by
    have hK : ∀ i ∈ range N, ‖n74_k_T η z σ h m i‖ ≤ 2 * n74_k_K z * (1 / ((i : ℝ) + 1)) := by
      intro i _
      have h1 := n74_k_T_norm hη hz (σ := σ) hh m i
      have h2 := n74_k_φ_le_K hz1 hz (σ := σ) (u := ((i + 1 : ℕ) : ℝ) * h) (by linarith) hσ2
        (by positivity)
      calc _ ≤ 2 / ((i : ℝ) + 1) * ‖n74_k_φ z σ ((i + 1 : ℕ) * h)‖ := h1
        _ ≤ 2 / ((i : ℝ) + 1) * n74_k_K z := by gcongr
        _ = _ := by ring
    refine (Finset.sum_le_sum hK).trans ?_
    rw [← Finset.mul_sum]
    have hH : ∑ i ∈ range N, 1 / ((i : ℝ) + 1) = (harmonic N : ℝ) := by
      simp [harmonic]
    rw [hH]
    have hK0 : 0 ≤ n74_k_K z := by
      unfold n74_k_K
      have : 0 < 1 - Real.exp (-(z.re * (1 / 2))) := by
        rw [sub_pos, Real.exp_lt_one_iff]; linarith
      have := one_div_pos.2 this; linarith
    gcongr
    refine (harmonic_le_one_add_log N).trans ?_
    gcongr
  -- the tail
  have htsum : ∑' n, ‖n74_k_T η z σ h m (n + N)‖ ≤ 4 / (c * s) + 4 := by
    refine (Summable.tsum_le_tsum htail hsT' hsb).trans ?_
    have e : ∑' n, b n = 2 * h / c * ∑' n : ℕ, r ^ (n + 1) +
        2 / h * ∑' n : ℕ, 1 / ((n : ℝ) + N + 1) ^ 2 := by
      simp only [b]
      rw [Summable.tsum_add (hsr.mul_left _) (hsq.mul_left _), tsum_mul_left, tsum_mul_left]
    rw [e]
    have hg : ∑' n : ℕ, r ^ (n + 1) ≤ 2 / (s * h) := by
      have : ∑' n : ℕ, r ^ (n + 1) = r * (1 - r)⁻¹ := by
        rw [← tsum_geometric_of_lt_one hr0 hr1, ← tsum_mul_left]; congr 1; funext n; ring
      rw [this]
      have hy := Real.add_one_le_exp (s * h / 2)
      have hey : Real.exp (s * h / 2) * r = 1 := by
        simp only [r]; rw [← Real.exp_add]; simp
      have hsh : 0 < s * h := mul_pos hz hh
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) hsh]
      nlinarith
    have hq : ∑' n : ℕ, 1 / ((n : ℝ) + N + 1) ^ 2 ≤ 1 / (N : ℝ) := by
      refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun M ↦ ?_
      have hle : ∀ i ∈ range M, 1 / ((i : ℝ) + N + 1) ^ 2 ≤
          1 / ((i : ℝ) + N) - 1 / (((i + 1 : ℕ) : ℝ) + N) := by
        intro i _
        push_cast
        have h0 : 0 < (i : ℝ) + N := by positivity
        rw [div_sub_div _ _ h0.ne' (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      refine (Finset.sum_le_sum hle).trans ?_
      rw [Finset.sum_range_sub' (fun i : ℕ ↦ 1 / ((i : ℝ) + N))]
      simp only [Nat.cast_zero, zero_add]
      have : 0 ≤ 1 / ((M : ℝ) + N) := by positivity
      linarith
    have hsh : 0 < s * h := mul_pos hz hh
    calc 2 * h / c * ∑' n : ℕ, r ^ (n + 1) + 2 / h * ∑' n : ℕ, 1 / ((n : ℝ) + N + 1) ^ 2
        ≤ 2 * h / c * (2 / (s * h)) + 2 / h * (2 * h) := by
          gcongr
          exact hq.trans hNh
      _ = 4 / (c * s) + 4 := by field_simp; ring
  calc ‖∑' n, n74_k_T η z σ h m n‖ ≤ ∑' n, ‖n74_k_T η z σ h m n‖ := norm_tsum_le_tsum_norm hsT
    _ = ∑ i ∈ range N, ‖n74_k_T η z σ h m i‖ + ∑' n, ‖n74_k_T η z σ h m (n + N)‖ :=
        (Summable.sum_add_tsum_nat_add N hsT).symm
    _ ≤ _ := by linarith

/-- **The finite products** (general `η`): for `0 < h ≤ ½`, `½ ≤ σ ≤ 3/2`, every `m`,
`|log|Π_{j<m} (1 − η·e^{−(j+σ)hz})| + g_η(mh)/h| ≤ 2K(1 + log(1/h)) + 4/((1 − e^{−s})s) + 4`. -/
theorem n74_k_P102_fin {η z : ℂ} (hη : ‖η‖ = 1) (hz1 : ‖z‖ = 1) (hz : 0 < z.re) {σ h : ℝ}
    (hσ1 : 1 / 2 ≤ σ) (hσ2 : σ ≤ 3 / 2) (hh : 0 < h) (hh2 : h ≤ 1 / 2) (m : ℕ) :
    |Real.log ‖∏ j ∈ range m, (1 - η * n74_k_E z ((j + σ) * h))‖ + n74_k_gη η z (m * h) / h| ≤
      2 * n74_k_K z * (1 + Real.log (1 / h)) + 4 / ((1 - Real.exp (-z.re)) * z.re) + 4 := by
  have hσ : 0 < σ := by linarith
  have hS := (n74_k_hasSum_T hη hz hσ hh m).tsum_eq
  have hB := n74_k_tsum_T_le hη hz1 hz hσ1 hσ2 hh hh2 m
  rw [hS] at hB
  refine le_trans ?_ hB
  have hne : ∀ j ∈ range m, ‖1 - η * n74_k_E z ((j + σ) * h)‖ ≠ 0 := by
    intro j _
    rw [norm_ne_zero_iff]
    intro h0
    have h1 : ‖η * n74_k_E z ((j + σ) * h)‖ < 1 := by
      rw [norm_mul, hη, one_mul]; exact n74_k_E_lt hz (by positivity)
    rw [← sub_eq_zero.1 h0, norm_one] at h1
    exact lt_irrefl _ h1
  have hre : (∑ j ∈ range m, -Complex.log (1 - η * n74_k_E z ((j + σ) * h)) -
      (Li2 η - Li2 (η * n74_k_E z (m * h))) / ((h : ℂ) * z)).re =
      -(Real.log ‖∏ j ∈ range m, (1 - η * n74_k_E z ((j + σ) * h))‖ +
        n74_k_gη η z (m * h) / h) := by
    rw [Complex.sub_re, Complex.re_sum, norm_prod, Real.log_prod hne,
      n74_k_gη_eq hη hz (by positivity), mul_comm (h : ℂ) z, ← div_div, Complex.div_ofReal_re]
    simp only [n74_k_re_clog, Finset.sum_neg_distrib, n74_k_E]
    ring
  rw [← abs_neg, ← hre]
  exact Complex.abs_re_le_norm _

/-! ### `m = ∞` -/

lemma n74_k_Li2_small {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) : ‖Li2 w‖ ≤ 2 * ‖w‖ := by
  have h1 : ‖w‖ ≤ 1 := by linarith
  have hg : HasSum (fun n : ℕ ↦ ‖w‖ * (1 / 2) ^ n) (‖w‖ * 2) := by
    have := (hasSum_geometric_two).mul_left ‖w‖
    simpa using this
  rw [mul_comm]
  refine (n74_k_Li2_hasSum h1).norm_le_of_bounded hg fun n ↦ ?_
  rw [norm_div, norm_pow, norm_pow, n74_k_norm_succ, pow_succ']
  have h2 : 1 ≤ ((n : ℝ) + 1) ^ 2 := one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have h3 : ‖w‖ ^ n ≤ (1 / 2) ^ n := pow_le_pow_left₀ (norm_nonneg _) hw n
  rw [div_le_iff₀ (by positivity)]
  have h4 : 0 ≤ ‖w‖ * (1 / 2 : ℝ) ^ n := by positivity
  calc ‖w‖ * ‖w‖ ^ n ≤ ‖w‖ * (1 / 2) ^ n := by gcongr
    _ = ‖w‖ * (1 / 2) ^ n * 1 := by ring
    _ ≤ ‖w‖ * (1 / 2) ^ n * ((n : ℝ) + 1) ^ 2 := by gcongr

/-- `g_η(∞) = Re(Li₂(η)/z)`. -/
def n74_k_gInf (η z : ℂ) : ℝ := (Li2 η / z).re

/-- `|g_η(b) − g_η(∞)| ≤ 2e^{−sb}` once `e^{−sb} ≤ ½`. -/
lemma n74_k_g_sub_inf {η z : ℂ} (hη : ‖η‖ = 1) (hz1 : ‖z‖ = 1) (hz : 0 < z.re) {b : ℝ}
    (hb : 0 ≤ b) (hb2 : Real.exp (-(b * z.re)) ≤ 1 / 2) :
    |n74_k_gη η z b - n74_k_gInf η z| ≤ 2 * Real.exp (-(b * z.re)) := by
  rw [n74_k_gη_eq hη hz hb, n74_k_gInf, ← Complex.sub_re, sub_div, sub_sub_cancel_left,
    Complex.neg_re, abs_neg]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_div, hz1, div_one]
  have hw : ‖η * cexp (-(b * z))‖ = Real.exp (-(b * z.re)) := by
    rw [norm_mul, hη, one_mul, n74_k_norm_exp_neg]
  rw [← hw]
  exact n74_k_Li2_small (hw ▸ hb2)

lemma n74_k_tendsto_g {η z : ℂ} (hη : ‖η‖ = 1) (hz1 : ‖z‖ = 1) (hz : 0 < z.re) :
    Tendsto (n74_k_gη η z) atTop (𝓝 (n74_k_gInf η z)) := by
  have he : Tendsto (fun b : ℝ ↦ Real.exp (-(b * z.re))) atTop (𝓝 0) := by
    have : Tendsto (fun b : ℝ ↦ -(b * z.re)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hz)
    exact Real.tendsto_exp_atBot.comp this
  have he2 : ∀ᶠ b in atTop, Real.exp (-(b * z.re)) ≤ 1 / 2 :=
    he.eventually (ge_mem_nhds (by norm_num))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using he.const_mul 2)
  filter_upwards [he2, eventually_ge_atTop 0] with b hb hb0
  rw [Real.norm_eq_abs]
  exact n74_k_g_sub_inf hη hz1 hz hb0 hb

/-- **The infinite products** (general `η`): the bound of `n74_k_P102_fin` for `m = ∞`, with
`g_η(∞) = Re(Li₂(η)/z)` in place of `g_η(mh)`. -/
theorem n74_k_P102_inf {η z : ℂ} (hη : ‖η‖ = 1) (hz1 : ‖z‖ = 1) (hz : 0 < z.re) {σ h : ℝ}
    (hσ1 : 1 / 2 ≤ σ) (hσ2 : σ ≤ 3 / 2) (hh : 0 < h) (hh2 : h ≤ 1 / 2) :
    |Real.log ‖∏' j : ℕ, (1 - η * n74_k_E z ((j + σ) * h))‖ + n74_k_gInf η z / h| ≤
      2 * n74_k_K z * (1 + Real.log (1 / h)) + 4 / ((1 - Real.exp (-z.re)) * z.re) + 4 := by
  set B := 2 * n74_k_K z * (1 + Real.log (1 / h)) + 4 / ((1 - Real.exp (-z.re)) * z.re) + 4
  set f : ℕ → ℂ := fun j ↦ 1 - η * n74_k_E z ((j + σ) * h)
  -- multipliability
  have hsum : Summable fun j : ℕ ↦ -(η * n74_k_E z ((j + σ) * h)) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (Real.exp_pos (-(h * z.re))).le
        (Real.exp_lt_one_iff.2 (by have := mul_pos hh hz; linarith))).mul_left
        (Real.exp (-(σ * h * z.re)))) fun j ↦ ?_
    rw [norm_neg, norm_mul, hη, one_mul, n74_k_E_norm, ← Real.exp_nat_mul, ← Real.exp_add]
    exact le_of_eq (by congr 1; ring)
  have hmul : Multipliable f := by
    have := Complex.multipliable_one_add_of_summable hsum
    simpa [f, sub_eq_add_neg] using this
  have hP := hmul.hasProd.tendsto_prod_nat
  set P := ∏' j, f j
  -- the bounds for finite `m`
  have hfin : ∀ m : ℕ, |Real.log ‖∏ j ∈ range m, f j‖ + n74_k_gη η z (m * h) / h| ≤ B :=
    fun m ↦ n74_k_P102_fin hη hz1 hz hσ1 hσ2 hh hh2 m
  -- `P ≠ 0`
  set δ := Real.exp (-(π ^ 2 / (6 * z.re)) / h - B)
  have hδ : ∀ m : ℕ, δ ≤ ‖∏ j ∈ range m, f j‖ := by
    intro m
    have h1 := (abs_le.1 (hfin m)).1
    have h2 := n74_k_g_le hη hz (by positivity : (0 : ℝ) ≤ m * h)
    have h3 : n74_k_gη η z (m * h) / h ≤ π ^ 2 / (6 * z.re) / h :=
      div_le_div_of_nonneg_right h2 hh.le
    have hpos : 0 < ‖∏ j ∈ range m, f j‖ := by
      refine norm_pos_iff.2 ?_
      rw [Finset.prod_ne_zero_iff]
      intro j _ h0'
      have h5 : ‖η * n74_k_E z ((j + σ) * h)‖ < 1 := by
        rw [norm_mul, hη, one_mul]; exact n74_k_E_lt hz (by positivity)
      rw [← sub_eq_zero.1 h0', norm_one] at h5
      exact lt_irrefl _ h5
    rw [← Real.exp_log hpos]
    have e : -(π ^ 2 / (6 * z.re)) / h = -(π ^ 2 / (6 * z.re) / h) := by ring
    exact Real.exp_le_exp.2 (by rw [e]; linarith)
  have hPδ : δ ≤ ‖P‖ :=
    ge_of_tendsto (hP.norm) (Eventually.of_forall hδ)
  have hPpos : 0 < ‖P‖ := (Real.exp_pos _).trans_le hPδ
  -- passing to the limit
  have hlog : Tendsto (fun m : ℕ ↦ Real.log ‖∏ j ∈ range m, f j‖) atTop (𝓝 (Real.log ‖P‖)) :=
    (Real.continuousAt_log hPpos.ne').tendsto.comp hP.norm
  have hg : Tendsto (fun m : ℕ ↦ n74_k_gη η z (m * h) / h) atTop (𝓝 (n74_k_gInf η z / h)) := by
    have : Tendsto (fun m : ℕ ↦ (m : ℝ) * h) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hh
    exact ((n74_k_tendsto_g hη hz1 hz).comp this).div_const h
  have hlim := (hlog.add hg).abs
  exact le_of_tendsto' hlim hfin

/-! ### Lemma P102 (i) -/

lemma n74_k_div_re {z : ℂ} (hz1 : ‖z‖ = 1) (c : ℝ) : ((c : ℂ) / z).re = c * z.re := by
  have hz0 : z ≠ 0 := by rw [← norm_ne_zero_iff, hz1]; exact one_ne_zero
  have hn : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz1, one_pow]
  rw [div_eq_mul_inv, Complex.inv_def, hn]
  simp

lemma n74_k_gInf_one {z : ℂ} (hz1 : ‖z‖ = 1) : n74_k_gInf 1 z = π ^ 2 / 6 * z.re := by
  rw [n74_k_gInf, n74_k_Li2_one, ← n74_k_div_re hz1]; push_cast; ring_nf

lemma n74_k_gInf_neg_one {z : ℂ} (hz1 : ‖z‖ = 1) :
    n74_k_gInf (-1) z = -(π ^ 2 / 12) * z.re := by
  rw [n74_k_gInf, n74_k_Li2_neg_one, ← n74_k_div_re hz1]; push_cast; ring_nf

/-- The constant of Lemma P102 (i). -/
def n74_k_C (z : ℂ) : ℝ := 4 * n74_k_K z + 4 / ((1 - Real.exp (-z.re)) * z.re) + 4

lemma n74_k_B_le {z : ℂ} (hz : 0 < z.re) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ Real.exp (-1)) :
    2 * n74_k_K z * (1 + Real.log (1 / h)) + 4 / ((1 - Real.exp (-z.re)) * z.re) + 4 ≤
      n74_k_C z * Real.log (1 / h) := by
  have hL : 1 ≤ Real.log (1 / h) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hh]
    have := Real.exp_pos 1
    have e : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  have hK : 0 ≤ n74_k_K z := by
    unfold n74_k_K
    have : 0 < 1 - Real.exp (-(z.re * (1 / 2))) := by
      rw [sub_pos, Real.exp_lt_one_iff]; linarith
    have := one_div_pos.2 this; linarith
  have hA : 0 ≤ 4 / ((1 - Real.exp (-z.re)) * z.re) := by
    have : 0 < 1 - Real.exp (-z.re) := by rw [sub_pos, Real.exp_lt_one_iff]; linarith
    positivity
  unfold n74_k_C
  nlinarith

/-- **v121 Lemma P102 (i)**. On a fixed ray (`z = t̂`, `|z| = 1`, `Re z = sin ε > 0`), with
`h = |t|` and `Q^{j+σ} = e^{−(j+σ)hz}`: for `0 < h ≤ e^{−1}`, `σ ∈ {½, 1, 3/2}` and every
`m ≤ ∞`, `log|Π_{j<m} (1 ∓ Q^{j+σ})|` differs from `−g₁(mh)/h` resp. `−g₂(mh)/h` by at most
`C·log(1/h)`; `g₁(∞) = (π²/6)·sin ε`, `g₂(∞) = −(π²/12)·sin ε`; and `g₁, g₂ ≤ π²/(6·sin ε)`.

Scope: the statement of v121 for every `z` with `|z| = 1`, `Re z > 0` (the ray `ε` is
`z = sin ε − i·cos ε`), with explicit `ρ₀ = e^{−1}` and `C = n74_k_C z`; `m = ∞` is the infinite
product `∏'` with `g(∞)` the limit of `g` (`Tendsto … atTop`). The proof is by the series of
`−log(1 − ·)` and of `Li₂` (`n74_k_hasSum_T`), not by the bounded-variation argument of v121.
[formalises: v121 Lemma P102 (i)] -/
theorem n74_k_P102_i {z : ℂ} (hz1 : ‖z‖ = 1) (hz : 0 < z.re) :
    (∀ h : ℝ, 0 < h → h ≤ Real.exp (-1) → ∀ σ ∈ ({1 / 2, 1, 3 / 2} : Set ℝ),
      (∀ m : ℕ,
        |Real.log ‖∏ j ∈ range m, (1 - n74_k_E z ((j + σ) * h))‖ + n74_k_g1 z (m * h) / h| ≤
          n74_k_C z * Real.log (1 / h) ∧
        |Real.log ‖∏ j ∈ range m, (1 + n74_k_E z ((j + σ) * h))‖ + n74_k_g2 z (m * h) / h| ≤
          n74_k_C z * Real.log (1 / h)) ∧
      |Real.log ‖∏' j : ℕ, (1 - n74_k_E z ((j + σ) * h))‖ + π ^ 2 / 6 * z.re / h| ≤
          n74_k_C z * Real.log (1 / h) ∧
      |Real.log ‖∏' j : ℕ, (1 + n74_k_E z ((j + σ) * h))‖ + -(π ^ 2 / 12) * z.re / h| ≤
          n74_k_C z * Real.log (1 / h)) ∧
    Tendsto (n74_k_g1 z) atTop (𝓝 (π ^ 2 / 6 * z.re)) ∧
    Tendsto (n74_k_g2 z) atTop (𝓝 (-(π ^ 2 / 12) * z.re)) ∧
    ∀ b : ℝ, 0 ≤ b → n74_k_g1 z b ≤ π ^ 2 / (6 * z.re) ∧ n74_k_g2 z b ≤ π ^ 2 / (6 * z.re) := by
  have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have h2 : ‖(-1 : ℂ)‖ = 1 := by simp
  have e1 : ∀ x : ℂ, 1 - 1 * x = 1 - x := fun x ↦ by ring
  have e2 : ∀ x : ℂ, 1 - (-1) * x = 1 + x := fun x ↦ by ring
  refine ⟨fun h hh hh1 σ hσ ↦ ?_, ?_, ?_, fun b hb ↦ ?_⟩
  · have hσ1 : 1 / 2 ≤ σ := by
      rcases hσ with rfl | rfl | rfl <;> norm_num
    have hσ2 : σ ≤ 3 / 2 := by
      rcases hσ with rfl | rfl | rfl <;> norm_num
    have hh2 : h ≤ 1 / 2 := hh1.trans (Real.exp_neg_one_lt_half).le
    have hB := n74_k_B_le hz hh hh1
    refine ⟨fun m ↦ ⟨?_, ?_⟩, ?_, ?_⟩
    · have := n74_k_P102_fin h1 hz1 hz hσ1 hσ2 hh hh2 m
      simp only [e1, ← n74_k_g1_eq_gη] at this
      linarith
    · have := n74_k_P102_fin h2 hz1 hz hσ1 hσ2 hh hh2 m
      simp only [e2, ← n74_k_g2_eq_gη] at this
      linarith
    · have := n74_k_P102_inf h1 hz1 hz hσ1 hσ2 hh hh2
      simp only [e1, n74_k_gInf_one hz1] at this
      linarith
    · have := n74_k_P102_inf h2 hz1 hz hσ1 hσ2 hh hh2
      simp only [e2, n74_k_gInf_neg_one hz1] at this
      linarith
  · rw [n74_k_g1_eq_gη, ← n74_k_gInf_one hz1]; exact n74_k_tendsto_g h1 hz1 hz
  · rw [n74_k_g2_eq_gη, ← n74_k_gInf_neg_one hz1]; exact n74_k_tendsto_g h2 hz1 hz
  · rw [n74_k_g1_eq_gη, n74_k_g2_eq_gη]
    exact ⟨n74_k_g_le h1 hz hb, n74_k_g_le h2 hz hb⟩

end MockTheta.N74
