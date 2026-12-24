module

public import MockTheta.N58RIdent
public import MockTheta.N54AR
public import MockTheta.N9T248
public import MockTheta.N9Theta
public import QSeries.Analytic.CubeRootPochhammer
import Mathlib.Tactic

/-!
# v25 Theorem 18 (b): the radial limits at `X = 1` and `X = 3`

Theorem 18 (b) of v25 says that Theorem 11 of v21 holds for `X = 1` and `X = 3`:
`lim_{r→1⁻} ψ₁*(rq₀) = A/3`, `lim_{r→1⁻} ψ₀*(rq₀) = A₀/3`, `q₀ = e^{2πi/X}`,
`A = Σ_{n<X} (−1)ⁿq₀^{n(n+1)/2}(−q₀; q₀)_n`, `A₀ = Σ_{n<X} (−1)ⁿq₀^{(n+1)(n+2)/2}(−q₀; q₀)_n`
(the odd-root rule of v3 §1), and these values equal the integral formulas; the formulas are
`MockTheta.N54.n54_a_thm18`, with `A = A₀ = 1` at `X = 1` and `A = 3`, `A₀ = 0` at `X = 3`.

The proof of the limits is v3's, for the orders `m = X = 1, 3`:

* by identities (II), (I) (`n58_r_identity_II`, `n58_r_identity_I`),
  `2ψ₁* = f₁* + θ₄R₁` and `2ψ₀* = f₀* − θ₄R₀`;
* `f₁*(rζ) → f₁*(ζ) = (2/3)A` and `f₀*(rζ) → f₀*(ζ) = (2/3)A₀` (the radial continuity
  `MockTheta.N9.n9_radial` and the block ratio `−½`, `MockTheta.N9.n9_p314_a` at `z = −1` and
  `z = −ζ`);
* `|R_s(ζe^{−t})| ≤ m·e^{1/(m²t)}` (`n58_r_R_bound`; `QSeries.Analytic.norm_tsum_div_qPochhammer_le`
  with `(Q; Q)_{⌊n/m⌋} ≤ |(q; q)_n|`, `Q = e^{−m²t}`, exact at `m = 1` and
  `QSeries.Analytic.qPochhammer_le_norm_cubeRoot` at `m = 3`), and
  `|θ₄(ζe^{−t})| ≤ Ct^{−1/2}e^{−π²/(4m²t)}` (`MockTheta.N9.n9_th4_bound`); since `π²/4 > 1`,
  `θ₄R_s → 0` radially.

The whole theorem is `n58_r_thm18`.
-/

@[expose] public section

open Complex Finset Filter Topology QSeries.Analytic
open scoped QTheory Real

noncomputable section

namespace MockTheta.N58

open MockTheta.N47 MockTheta.N6 MockTheta.N9 MockTheta.N54 MockTheta.N50 MockTheta.N21 MockTheta.Z9
  MockTheta.N29 MockTheta.N33

/-! ### The bound for `R_s` -/

lemma n58_r_q0_eq (X : ℕ) : n47_q0 X = cexp (2 * π * I * (((1 : ℕ) : ℂ) / ((X : ℕ) : ℂ))) := by
  rw [n47_q0]; congr 1; push_cast; ring

lemma n58_r_prim {X : ℕ} (hX : 0 < X) : IsPrimitiveRoot (n47_q0 X) X :=
  (n58_r_q0_eq X) ▸ Complex.isPrimitiveRoot_exp_of_coprime 1 X hX.ne' (Nat.coprime_one_left X)

lemma n58_r_qPoch_ofReal (r : ℝ) (n : ℕ) : ((r : ℂ); (r : ℂ))_n = (((r; r)_n : ℝ) : ℂ) := by
  unfold qPochhammer; push_cast; rfl

/-- `Q/(1 − Q) ≤ 1/(m²t)` for `Q = e^{−m²t}`. -/
lemma n58_r_Q_le {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    Real.exp (-t) ^ (m ^ 2) / (1 - Real.exp (-t) ^ (m ^ 2)) ≤ 1 / (m ^ 2 * t) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set y : ℝ := m ^ 2 * t with hy
  have hy0 : 0 < y := by positivity
  have hQ : Real.exp (-t) ^ (m ^ 2) = Real.exp (-y) := by
    rw [← Real.exp_nat_mul, hy]; push_cast; ring_nf
  rw [hQ]
  have h1 : Real.exp (-y) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h2 : y + 1 ≤ Real.exp y := Real.add_one_le_exp y
  have h3 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
  rw [div_le_div_iff₀ (by linarith) hy0]
  nlinarith [Real.exp_pos (-y)]

/-- **The bound for `R_s`** at `q = q₀e^{−t}`, `X ∈ {1, 3}`: `|R_s(q)| ≤ X·e^{1/(X²t)}`. -/
theorem n58_r_R_bound {X : ℕ} (hX : X = 1 ∨ X = 3) (s : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖n58_r_R s (n47_q0 X * (Real.exp (-t) : ℂ))‖ ≤ X * Real.exp (1 / (X ^ 2 * t)) := by
  have hX0 : 0 < X := by rcases hX with rfl | rfl <;> norm_num
  set r := Real.exp (-t)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hn : ‖n47_q0 X‖ = 1 := (n58_r_prim hX0).norm'_eq_one hX0.ne'
  have hq : ‖n47_q0 X * (r : ℂ)‖ = r := by
    rw [norm_mul, hn, one_mul, norm_real, Real.norm_of_nonneg hr0]
  have hP : ∀ n, (r ^ (X ^ 2); r ^ (X ^ 2))_(n / X) ≤ ‖(n47_q0 X * r; n47_q0 X * r)_n‖ := by
    rcases hX with rfl | rfl
    · intro n
      rw [n54_a_q0_one, one_mul, n58_r_qPoch_ofReal, norm_real, Real.norm_of_nonneg
        (qPochhammer_self_pos hr0 hr1 n).le]
      simp
    · intro n
      have hζ : n47_q0 3 ^ 2 + n47_q0 3 + 1 = 0 := by linear_combination n54_a_omega.2
      exact qPochhammer_le_norm_cubeRoot hζ hr0 hr1.le n
  have h := (norm_tsum_div_qPochhammer_le hX0 hr0 hr1 hq hP (d := fun n ↦ (-1) ^ n)
    (fun n ↦ by simp) (e := fun n ↦ n ^ 2 + s * n) (fun n ↦ Nat.le_add_right _ _)).2
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
  exact n58_r_Q_le hX0 ht

/-! ### `θ₄R_s → 0` -/

lemma n58_r_kappa_pos : 0 < 1 / 4 - 1 / π ^ 2 := by
  have h := Real.pi_gt_three
  have : 1 / π ^ 2 < 1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  linarith

/-- `θ₄R_s(q₀e^{−t}) = O(t^{−1/2}e^{−(π²/4 − 1)/(X²t)})`, `X ∈ {1, 3}`. -/
lemma n58_r_decay {X : ℕ} (hX : X = 1 ∨ X = 3) (s : ℕ) :
    n9_decay X (1 / 4 - 1 / π ^ 2) (n47_q0 X) (fun q ↦ n6_c101_theta4 q * n58_r_R s q) := by
  have hX0 : 0 < X := by rcases hX with rfl | rfl <;> norm_num
  have hodd : Odd X := by rcases hX with rfl | rfl <;> decide
  obtain ⟨C, t₀, ht₀, hb⟩ := n9_th4_bound hodd (Nat.coprime_one_left X) (n58_r_q0_eq X)
  refine ⟨C * X, t₀ / 2, by positivity, fun t ht ht1 ↦ ?_⟩
  have hθ := hb t ht (by linarith)
  have hR := n58_r_R_bound hX s ht
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX0
  have hpi := Real.pi_pos
  rw [norm_mul]
  have hc : 0 ≤ C * t ^ (-(1 / 2 : ℝ)) * Real.exp (-(π ^ 2 / (4 * X ^ 2 * t))) :=
    (norm_nonneg _).trans hθ
  calc ‖n6_c101_theta4 (n47_q0 X * (Real.exp (-t) : ℂ))‖ *
        ‖n58_r_R s (n47_q0 X * (Real.exp (-t) : ℂ))‖
      ≤ (C * t ^ (-(1 / 2 : ℝ)) * Real.exp (-(π ^ 2 / (4 * X ^ 2 * t)))) *
        (X * Real.exp (1 / (X ^ 2 * t))) := mul_le_mul hθ hR (norm_nonneg _) hc
    _ = C * X * t ^ (-(1 / 2 : ℝ)) *
        (Real.exp (-(π ^ 2 / (4 * X ^ 2 * t))) * Real.exp (1 / (X ^ 2 * t))) := by ring
    _ = C * X * t ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((1 / 4 - 1 / π ^ 2) * π ^ 2 / (X ^ 2 * t))) := by
      rw [← Real.exp_add]
      congr 2
      field_simp
      ring

/-! ### The limits of `f₁*`, `f₀*` -/

lemma n58_r_f1_eq (q : ℂ) : n58_r_f 1 q = n9_f1z (-1) q := by
  unfold n58_r_f n9_f1z
  exact tsum_congr fun n ↦ by simp

lemma n58_r_f0_root {ζ : ℂ} (hζ : ζ ≠ 0) : n58_r_f 0 ζ = n9_f1z (-ζ) ζ := by
  unfold n58_r_f n9_f1z
  refine tsum_congr fun n ↦ ?_
  have h1 : ((-1 : ℂ) ^ n)⁻¹ = (-1) ^ n := by rw [← inv_pow, inv_neg_one]
  have h2 : (-ζ) ^ n = (-1) ^ n * ζ ^ n := neg_pow ζ n
  rw [zero_mul, add_zero, pow_add, inv_pow, h2, mul_inv, h1]
  field_simp

/-- `f₁*(rq₀) → (2/3)A`, `f₀*(rq₀) → (2/3)A₀` for odd `X`. -/
lemma n58_r_f_limits {X : ℕ} (hX : Odd X) :
    Tendsto (fun r : ℝ ↦ n58_r_f 1 (r * n47_q0 X)) (𝓝[<] 1)
        (𝓝 (2 / 3 * n50_t282_S X (-1))) ∧
      Tendsto (fun r : ℝ ↦ n58_r_f 0 (r * n47_q0 X)) (𝓝[<] 1)
        (𝓝 (2 / 3 * (n47_q0 X * n50_t282_S X (-n47_q0 X)))) := by
  have hX0 := hX.pos
  have hprim := n58_r_prim hX0
  have hζ0 : n47_q0 X ≠ 0 := hprim.ne_zero hX0.ne'
  have hn : ‖n47_q0 X‖ = 1 := hprim.norm'_eq_one hX0.ne'
  have hlt := n9_two_rpow_lt_one hX0
  have hqX : n47_q0 X ^ X = 1 := hprim.pow_eq_one
  constructor
  · have h1 := (n9_rho_to_t (n9_f1z_rho hprim hX (z := -1) (by simp))).2
    have hv := (n9_p314_a hX (Nat.coprime_one_left X) (n58_r_q0_eq X) (z := -1)
      (by simpa using hlt)).2.2
    rw [hX.neg_one_pow] at hv
    have hv' : n9_f1z (-1) (n47_q0 X) = 2 / 3 * n50_t282_S X (-1) := by
      have e : n9_Fm X (-1) (n47_q0 X) = n50_t282_S X (-1) := rfl
      rw [e] at hv
      linear_combination (-2 : ℂ) * hv
    simp only [n58_r_f1_eq]
    rw [← hv']
    exact h1
  · have h0 := (n9_rho_to_t (G := n58_r_f 0) (L := n58_r_f 0 (n47_q0 X)) (by
      have h := n9_radial hprim hX (Nat.coprime_one_left X) one_le_two 1 0
        (fun q n ↦ (-q; q)_n) (n9_poch11 (n47_q0 X)) (d := fun n ↦ (-1) ^ n)
        (e := fun n ↦ n ^ 2 + 0 * n) (E := 1) (fun n ↦ by simp) (fun n ↦ Nat.le_add_right _ _)
        (fun n ↦ by nlinarith)
      simpa only [add_zero, n58_r_f] using h)).2
    have hv := (n9_p314_a hX (Nat.coprime_one_left X) (n58_r_q0_eq X) (z := -n47_q0 X)
      (by rw [norm_neg, hn]; exact hlt)).2.2
    rw [neg_pow, hX.neg_one_pow, hqX] at hv
    have hv' : n58_r_f 0 (n47_q0 X) = 2 / 3 * (n47_q0 X * n50_t282_S X (-n47_q0 X)) := by
      have e : n9_Fm X (-n47_q0 X) (n47_q0 X) = n50_t282_S X (-n47_q0 X) := rfl
      rw [e] at hv
      rw [n58_r_f0_root hζ0]
      field_simp at hv
      linear_combination (1 / 3 : ℂ) * hv
    rw [← hv']
    exact h0

/-! ### The radial limits -/

/-- **The radial limits** of `ψ₁*`, `ψ₀*` at `q₀ = e^{2πi/X}` for `X ∈ {1, 3}`:
`lim_{r→1⁻} ψ₁*(rq₀) = A/3`, `lim_{r→1⁻} ψ₀*(rq₀) = A₀/3` (`A = S_X(−1)`, `A₀ = q₀S_X(−q₀)`). -/
theorem n58_r_radial {X : ℕ} (hX : X = 1 ∨ X = 3) :
    Tendsto (fun r : ℝ ↦ n47_psi1s (r * n47_q0 X)) (𝓝[<] 1) (𝓝 (n50_t282_S X (-1) / 3)) ∧
      Tendsto (fun r : ℝ ↦ n47_psi0s (r * n47_q0 X)) (𝓝[<] 1)
        (𝓝 (n47_q0 X * n50_t282_S X (-n47_q0 X) / 3)) := by
  have hX0 : 0 < X := by rcases hX with rfl | rfl <;> norm_num
  have hodd : Odd X := by rcases hX with rfl | rfl <;> decide
  have hn : ‖n47_q0 X‖ = 1 := (n58_r_prim hX0).norm'_eq_one hX0.ne'
  obtain ⟨hf1, hf0⟩ := n58_r_f_limits hodd
  have hd1 := n9_decay_tendsto hX0 n58_r_kappa_pos (n58_r_decay hX 1)
  have hd0 := n9_decay_tendsto hX0 n58_r_kappa_pos (n58_r_decay hX 0)
  have hin : ∀ᶠ r : ℝ in 𝓝[<] 1, ‖(r : ℂ) * n47_q0 X‖ < 1 := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    rw [norm_mul, hn, mul_one, norm_real, Real.norm_of_nonneg hr.1.le]
    exact hr.2
  constructor
  · have h := (hf1.add hd1).div_const 2
    rw [add_zero, show 2 / 3 * n50_t282_S X (-1) / 2 = n50_t282_S X (-1) / 3 by ring] at h
    refine h.congr' ?_
    filter_upwards [hin] with r hr
    have := n58_r_identity_II hr
    linear_combination -this / 2
  · have h := (hf0.sub hd0).div_const 2
    rw [sub_zero, show 2 / 3 * (n47_q0 X * n50_t282_S X (-n47_q0 X)) / 2 =
      n47_q0 X * n50_t282_S X (-n47_q0 X) / 3 by ring] at h
    refine h.congr' ?_
    filter_upwards [hin] with r hr
    have := n58_r_identity_I hr
    linear_combination -this / 2

/-! ### Theorem 18 -/

/-- At `X = 2` (Lemma R1 of v20 at `M = 1`): `ψ₁*(−r) → 1`, `ψ₀*(−r) → −1`. -/
lemma n58_r_radial_two :
    Tendsto (fun r : ℝ ↦ n47_psi1s (r * n47_q0 2)) (𝓝[<] 1) (𝓝 1) ∧
      Tendsto (fun r : ℝ ↦ n47_psi0s (r * n47_q0 2)) (𝓝[<] 1) (𝓝 (-1)) := by
  have h := n47_lemmaR1 (M := 1) one_pos
  simp only [Finset.sum_range_one, pow_zero, one_mul, qPochhammer_zero, mul_one,
    Nat.reduceAdd, Nat.reduceDiv, pow_one, n54_a_q0_two] at h
  rw [n54_a_q0_two]
  exact h

/-- The values `A/3`, `A₀/3`: `⅓`, `⅓` at `X = 1` and `1`, `0` at `X = 3`. -/
lemma n58_r_values :
    n50_t282_S 1 (-1) / 3 = 1 / 3 ∧ n47_q0 1 * n50_t282_S 1 (-n47_q0 1) / 3 = 1 / 3 ∧
      n50_t282_S 3 (-1) / 3 = 1 ∧ n47_q0 3 * n50_t282_S 3 (-n47_q0 3) / 3 = 0 := by
  refine ⟨by rw [n54_a_S1], by rw [n54_a_S1, n54_a_q0_one, one_mul], ?_, ?_⟩
  · rw [n54_a_S3_neg_one]; norm_num
  · rw [n54_a_S3_neg_omega, zero_div]

/-- **Theorem 18** of v25 (Theorems 9, 11, 14 of v20–v22 at `X = 1, 2, 3`), with
`P = 2^{−1/2}e^{π²/(12t) + t/6}/b`, `t = −2πi/X`, `b = X^{−1/2}`, `q₀ = e^{2πi/X}`:
(a) `X = 2` (`q₀ = −1`): `lim_{r→1⁻} ψ₁*(rq₀) = 1 = P·[J(1/(2b)) + I(1/(2b)) − I(−1/(2b))]` and
`lim_{r→1⁻} ψ₀*(rq₀) = −1 = i·P·[J(b + 1/(2b)) + I(b + 1/(2b)) − I(b − 1/(2b))]`;
(b) `X = 1, 3`: `lim_{r→1⁻} ψ₁*(rq₀) = A/3 = P·[J(1/(2b)) − ⅓I(1/(2b)) − ⅓I(−1/(2b))]` and
`lim_{r→1⁻} ψ₀*(rq₀) = A₀/3 = e^{πi/X}·P·[J(b + 1/(2b)) − ⅓I(b + 1/(2b)) − ⅓I(b − 1/(2b))]`,
`A = Σ_{n<X}(−1)ⁿq₀^{n(n+1)/2}(−q₀; q₀)_n`, `A₀ = Σ_{n<X}(−1)ⁿq₀^{(n+1)(n+2)/2}(−q₀; q₀)_n`;
`A = A₀ = 1` at `X = 1` (`b = 1`: `⅓ = P·[J(½) − ⅓I(½) − ⅓I(−½)]`,
`⅓ = −P·[J(3/2) − ⅓I(3/2) − ⅓I(½)]`), `A = 3`, `A₀ = 0` at `X = 3`
(`1 = P·[J(1/(2b)) − ⅓I(1/(2b)) − ⅓I(−1/(2b))]`,
`J(b + 1/(2b)) = ⅓·[I(b + 1/(2b)) + I(b − 1/(2b))]`);
(c) `X = 2`, `z = e^{2πia}`: `1 = i·P·e^{−πia}·[J(a/b) − I((a−1)/b) + z²·I(a/b)]`.

Scope: the identities are `MockTheta.N54.n54_a_thm18` (see its Scope: `I`, `J` are
`n29_FI (π/18)`, `n29_FJ (π/18)` at real `x₀ = 1/X`, `P = n33_P x₀`; in (c) `a ≤ 1` real, the
text: `0 < a < 1`). The radial limits: at `X = 2` Lemma R1 of v20 (`n47_lemmaR1`, `M = 1`); at
`X = 1, 3` the odd-root rule of v3 for `m = 1, 3` (`n58_r_radial`, with identities (I), (II) of
v2 for complex `|q| < 1`, `n58_r_identity_I`, `n58_r_identity_II`, and the bound
`|R_s(q₀e^{−t})| ≤ X·e^{1/(X²t)}` in place of `e^{(1+ε)/(m²t)}`); `A`, `A₀` are
`n50_t282_S X (−1)`, `q₀·n50_t282_S X (−q₀)`, and `q₀ = n47_q0 X`. The limits are along real
`r → 1⁻` (`𝓝[<] 1`); the remark of the text that they are approached like `ε` is not formalised.
[formalises: v25 Theorem 18] -/
theorem n58_r_thm18 :
    ((Tendsto (fun r : ℝ ↦ n47_psi1s (r * n47_q0 2)) (𝓝[<] 1) (𝓝 1) ∧
      Tendsto (fun r : ℝ ↦ n47_psi0s (r * n47_q0 2)) (𝓝[<] 1) (𝓝 (-1))) ∧
    (∀ X : ℕ, X = 1 ∨ X = 3 →
      Tendsto (fun r : ℝ ↦ n47_psi1s (r * n47_q0 X)) (𝓝[<] 1) (𝓝 (n50_t282_S X (-1) / 3)) ∧
      Tendsto (fun r : ℝ ↦ n47_psi0s (r * n47_q0 X)) (𝓝[<] 1)
        (𝓝 (n47_q0 X * n50_t282_S X (-n47_q0 X) / 3))) ∧
    (n50_t282_S 1 (-1) / 3 = 1 / 3 ∧ n47_q0 1 * n50_t282_S 1 (-n47_q0 1) / 3 = 1 / 3 ∧
      n50_t282_S 3 (-1) / 3 = 1 ∧ n47_q0 3 * n50_t282_S 3 (-n47_q0 3) / 3 = 0)) ∧
    (1 = n33_P (n47_x0 1) * (n29_FJ (π / 18) (n47_x0 1) (1 / (2 * z9_b (n47_x0 1))) +
        n29_FI (π / 18) (n47_x0 1) (1 / (2 * z9_b (n47_x0 1))) -
        n29_FI (π / 18) (n47_x0 1) (-(1 / (2 * z9_b (n47_x0 1))))) ∧
      -1 = I * n33_P (n47_x0 1) *
        (n29_FJ (π / 18) (n47_x0 1) (z9_b (n47_x0 1) + 1 / (2 * z9_b (n47_x0 1))) +
        n29_FI (π / 18) (n47_x0 1) (z9_b (n47_x0 1) + 1 / (2 * z9_b (n47_x0 1))) -
        n29_FI (π / 18) (n47_x0 1) (z9_b (n47_x0 1) - 1 / (2 * z9_b (n47_x0 1))))) ∧
    (∀ a : ℝ, a ≤ 1 → 1 = I * n33_P (n47_x0 1) * cexp (-(π * I * a)) *
        (n29_FJ (π / 18) (n47_x0 1) (a / z9_b (n47_x0 1)) -
          n29_FI (π / 18) (n47_x0 1) ((a - 1) / z9_b (n47_x0 1)) +
          cexp (2 * π * I * a) ^ 2 * n29_FI (π / 18) (n47_x0 1) (a / z9_b (n47_x0 1)))) ∧
    (1 / 3 = n33_P 1 * (n29_FJ (π / 18) 1 (1 / 2) - 1 / 3 * n29_FI (π / 18) 1 (1 / 2) -
        1 / 3 * n29_FI (π / 18) 1 (-(1 / 2))) ∧
      1 / 3 = -n33_P 1 * (n29_FJ (π / 18) 1 (3 / 2) - 1 / 3 * n29_FI (π / 18) 1 (3 / 2) -
        1 / 3 * n29_FI (π / 18) 1 (1 / 2)) ∧
      1 = n33_P (n50_t282_x0 3) *
        (n29_FJ (π / 18) (n50_t282_x0 3) (1 / (2 * z9_b (n50_t282_x0 3))) -
        1 / 3 * n29_FI (π / 18) (n50_t282_x0 3) (1 / (2 * z9_b (n50_t282_x0 3))) -
        1 / 3 * n29_FI (π / 18) (n50_t282_x0 3) (-(1 / (2 * z9_b (n50_t282_x0 3))))) ∧
      n29_FJ (π / 18) (n50_t282_x0 3) (z9_b (n50_t282_x0 3) + 1 / (2 * z9_b (n50_t282_x0 3))) =
        1 / 3 * (n29_FI (π / 18) (n50_t282_x0 3)
          (z9_b (n50_t282_x0 3) + 1 / (2 * z9_b (n50_t282_x0 3))) +
        n29_FI (π / 18) (n50_t282_x0 3)
          (z9_b (n50_t282_x0 3) - 1 / (2 * z9_b (n50_t282_x0 3))))) :=
  ⟨⟨n58_r_radial_two, fun _ hX ↦ n58_r_radial hX, n58_r_values⟩, n54_a_thm18⟩

end MockTheta.N58
