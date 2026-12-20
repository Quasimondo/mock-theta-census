module

public import MockTheta.IrrMockDefs
public import MockTheta.IrrMaassSeries
import Mathlib.Tactic

/-!
# v240, Theorem 255 Step 1 and Theorem 256: the third-order values as values of `H_u(z; q²)`

For `0 < q ≤ 1/2`, with `H_u(z; Q) = Σ_{n ≥ 0} (u; Q)_n zⁿ` (`Hs`):

* `ψ(q) = q H_{−q²}(q; q²)` and `ψ(−q) = −q H_{−q²}(−q; q²)`;
* `φ(q) = 1 + q H_q(−q²; q²)` and `φ(−q) = 1 − q H_{−q}(−q²; q²)`;
* `ν(q) = H_q(−q; q²)` and `ν(−q) = H_{−q}(q; q²)`;
* `Ψ₃(q) = H_q(q; q²)`.

Each is proved for `|q| ≤ 1/2` (the values at `−q` are the same statements at `−q`) by the
first-order functional equations of v240: `F₁(z) = Σ_{n ≥ 1} zⁿ q^{n(n−1)}/(z; q²)_n`,
`F₂(z) = Σ_{n ≥ 0} zⁿ q^{n(n−1)}/(−zq; q²)_n` and `F₃(z) = Σ_{n ≥ 0} zⁿ q^{n²}/(−z; q²)_{n+1}`
satisfy the same first-order equations as `z H_{−q²}(z)`, `1 + z H_q(−zq)` and `H_q(−z)`, so
along the orbit `zₙ = q q^{2n}` the differences contract and vanish. For `Ψ₃`, the Rogers–Fine
series `G(t) = Σ_n (−1)ⁿ q^{3n²} t^{2n} (1 − t q^{4n+1}) (q; q²)_n/(t; q²)_{n+1}` satisfies
`(1 − t) G(t) + q t G(q² t) = 1` by telescoping (`h_n − h_{n+1}`,
`h_n = (−1)ⁿ q^{3n²} t^{2n} (q; q²)_n/(q² t; q²)_n`), like `H_q(t; q²)`, and `G(q) = Ψ₃(q)`.
-/

@[expose] public section

open Finset Filter Topology

namespace MockTheta.V239

/-! ### Generic facts -/

lemma ms_abs_one_sub_ge (x : ℝ) : 1 - |x| ≤ |1 - x| := by
  have := abs_sub_abs_le_abs_sub 1 x; rwa [abs_one] at this

lemma ms_abs_mul_pow_le {a Q ε : ℝ} (ha : |a| ≤ ε) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) (m : ℕ) :
    |a * Q ^ m| ≤ ε := by
  rw [abs_mul, abs_of_nonneg (pow_nonneg hQ0 _)]
  exact (mul_le_of_le_one_right (abs_nonneg a) (pow_le_one₀ hQ0 hQ1)).trans ha

lemma ms_apoch_ge {a Q ε : ℝ} (ha : |a| ≤ ε) (hε : ε ≤ 1) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1)
    (k n : ℕ) : (1 - ε) ^ n ≤ |apoch a Q k n| := by
  rw [apoch, abs_prod, show (1 - ε) ^ n = ∏ _i ∈ range n, (1 - ε) by
    rw [prod_const, card_range]]
  refine prod_le_prod₀ (fun _ _ ↦ by linarith) fun i _ ↦ ?_
  linarith [ms_abs_one_sub_ge (a * Q ^ (k + i)), ms_abs_mul_pow_le ha hQ0 hQ1 (k + i)]

lemma ms_apoch_le {a Q ε : ℝ} (ha : |a| ≤ ε) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) (k n : ℕ) :
    |apoch a Q k n| ≤ (1 + ε) ^ n := by
  rw [apoch, abs_prod, show (1 + ε) ^ n = ∏ _i ∈ range n, (1 + ε) by
    rw [prod_const, card_range]]
  refine prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
  have h := ms_abs_mul_pow_le ha hQ0 hQ1 (k + i)
  calc |1 - a * Q ^ (k + i)| ≤ |1| + |a * Q ^ (k + i)| := abs_sub _ _
    _ ≤ 1 + ε := by rw [abs_one]; linarith

lemma ms_apoch_succ (a Q : ℝ) (n : ℕ) :
    apoch a Q 0 (n + 1) = apoch a Q 0 n * (1 - a * Q ^ n) := by
  simp [apoch, prod_range_succ]

lemma ms_apoch_ne {a Q : ℝ} (ha : |a| ≤ 1 / 2) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) (k n : ℕ) :
    apoch a Q k n ≠ 0 := by
  have h := ms_apoch_ge ha (by norm_num) hQ0 hQ1 k n
  intro h0; rw [h0, abs_zero] at h
  have : (0 : ℝ) < (1 - 1 / 2) ^ n := by positivity
  linarith

/-- Contraction along an orbit: if `D n = c n D (n+1)` with `|c n| ≤ r < 1` for `n ≥ 1` and `D`
bounded, then `D 0 = 0`. -/
lemma ms_orbit {D c : ℕ → ℝ} {B r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1)
    (hD : ∀ n, D n = c n * D (n + 1)) (hB : ∀ n, |D n| ≤ B) (hc : ∀ n, 1 ≤ n → |c n| ≤ r) :
    D 0 = 0 := by
  have hall : ∀ k n, 1 ≤ n → |D n| ≤ r ^ k * B := by
    intro k
    induction k with
    | zero => intro n _; simpa using hB n
    | succ k ih =>
      intro n hn
      calc |D n| = |c n| * |D (n + 1)| := by rw [hD n, abs_mul]
        _ ≤ r * (r ^ k * B) := mul_le_mul (hc n hn) (ih _ (by omega)) (abs_nonneg _) hr0
        _ = r ^ (k + 1) * B := by ring
  have hlim : Tendsto (fun k : ℕ ↦ r ^ k * B) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).mul_const B
  have h1 : D 1 = 0 := abs_nonpos_iff.1 (ge_of_tendsto' hlim fun k ↦ hall k 1 le_rfl)
  rw [hD 0, h1, mul_zero]

lemma ms_ratio {a d : ℝ} (ha : |a| ≤ 1 / 8) (hd : 7 / 8 ≤ |d|) : |a / d| ≤ 1 / 7 := by
  rw [abs_div, div_le_iff₀ (by linarith)]; linarith

lemma ms_sq_le {q : ℝ} (hq : |q| ≤ 1 / 2) : q ^ 2 ≤ 1 / 4 := by
  rw [← sq_abs]; nlinarith [abs_nonneg q]

lemma ms_zn_le {q : ℝ} (hq : |q| ≤ 1 / 2) (n : ℕ) : |q * (q ^ 2) ^ n| ≤ 1 / 2 := by
  have h1 := ms_sq_le hq
  exact ms_abs_mul_pow_le hq (sq_nonneg q) (by linarith) n

lemma ms_zn_le' {q : ℝ} (hq : |q| ≤ 1 / 2) {n : ℕ} (hn : 1 ≤ n) : |q * (q ^ 2) ^ n| ≤ 1 / 8 := by
  have h1 := ms_sq_le hq
  have h2 : (q ^ 2) ^ n ≤ q ^ 2 := pow_le_of_le_one (sq_nonneg q) (by linarith) (by omega)
  rw [abs_mul, abs_of_nonneg (pow_nonneg (sq_nonneg q) _)]
  calc |q| * (q ^ 2) ^ n ≤ 1 / 2 * (1 / 4) :=
        mul_le_mul hq (h2.trans h1) (pow_nonneg (sq_nonneg q) _) (by norm_num)
    _ = 1 / 8 := by norm_num

lemma ms_abs_mul_le {Q z : ℝ} (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) (hz : |z| ≤ 1 / 2) :
    |Q * z| ≤ 1 / 2 := by
  rw [abs_mul, abs_of_nonneg hQ0]; nlinarith [abs_nonneg z]

lemma ms_Q0 (q : ℝ) : 0 ≤ q ^ 2 := sq_nonneg q

lemma ms_one_sub_ne {z : ℝ} (hz : |z| ≤ 1 / 2) : 1 - z ≠ 0 := by
  intro h; have : z = 1 := by linarith
  rw [this, abs_one] at hz; norm_num at hz

lemma ms_one_add_ne' {z : ℝ} (hz : |z| ≤ 1 / 2) : 1 + z ≠ 0 := by
  intro h; have : z = -1 := by linarith
  rw [this] at hz; norm_num at hz

/-! ### `H_u(z; Q)` -/

section H

variable {Q u : ℝ} (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) (hu : |u| ≤ 1 / 2)
include hQ0 hQ1 hu

lemma ms_H_term {z : ℝ} (hz : |z| ≤ 1 / 2) (n : ℕ) :
    |apoch u Q 0 n * z ^ n| ≤ 1 * (3 / 4) ^ n := by
  have h1 := ms_apoch_le hu hQ0 hQ1 0 n
  rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at h1
  rw [abs_mul, abs_pow, one_mul, show ((3 : ℝ) / 4) ^ n = (3 / 2) ^ n * (1 / 2) ^ n by
    rw [← mul_pow]; norm_num]
  exact mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg _) hz n) (by positivity) (by positivity)

lemma ms_H_bound {z : ℝ} (hz : |z| ≤ 1 / 2) :
    Summable (fun n ↦ apoch u Q 0 n * z ^ n) ∧ |Hs Q u z| ≤ 4 := by
  have h := tsum_geom_bound (by norm_num) (by norm_num) (ms_H_term hQ0 hQ1 hu hz)
  refine ⟨h.1, ?_⟩
  calc |Hs Q u z| ≤ 1 / (1 - 3 / 4) := h.2
    _ = 4 := by norm_num

/-- `(1 − z) H_u(z) = 1 − u z H_u(Qz)` (v240 Lemma P323 (a), first part). -/
lemma ms_H_func {z : ℝ} (hz : |z| ≤ 1 / 2) :
    (1 - z) * Hs Q u z = 1 - u * z * Hs Q u (Q * z) := by
  have s1 := (ms_H_bound hQ0 hQ1 hu hz).1
  have s2 := (ms_H_bound hQ0 hQ1 hu (ms_abs_mul_le hQ0 hQ1 hz)).1
  have hsucc : ∀ n, apoch u Q 0 (n + 1) * z ^ (n + 1) =
      z * (apoch u Q 0 n * z ^ n) - u * z * (apoch u Q 0 n * (Q * z) ^ n) := by
    intro n
    rw [ms_apoch_succ]; ring
  have e := s1.tsum_eq_zero_add
  simp_rw [hsucc] at e
  rw [(s1.mul_left z).tsum_sub (s2.mul_left (u * z)), tsum_mul_left, tsum_mul_left] at e
  have h0 : apoch u Q 0 0 * z ^ 0 = 1 := by simp [apoch]
  rw [h0] at e
  unfold Hs
  linear_combination e

lemma ms_H_eq {z : ℝ} (hz : |z| ≤ 1 / 2) :
    Hs Q u z = (1 - u * z * Hs Q u (Q * z)) / (1 - z) := by
  have hz1 : 1 - z ≠ 0 := by
    intro h; have : z = 1 := by linarith
    rw [this, abs_one] at hz; norm_num at hz
  rw [eq_div_iff hz1]; linear_combination ms_H_func hQ0 hQ1 hu hz

end H

/-! ### `ψ` -/

/-- The terms `z^{n+1} q^{(n+1)n}/(z; q²)_{n+1}` of `F₁(z)`. -/
noncomputable def ms_tψ (q z : ℝ) (n : ℕ) : ℝ :=
  z ^ (n + 1) * q ^ ((n + 1) * n) / apoch z (q ^ 2) 0 (n + 1)

/-- `F₁(z) = Σ_{n ≥ 1} zⁿ q^{n(n−1)}/(z; q²)_n`. -/
noncomputable def ms_F1 (q z : ℝ) : ℝ := ∑' n, ms_tψ q z n

/-- The terms `zⁿ q^{n(n−1)}/(−zq; q²)_n` of `F₂(z)`. -/
noncomputable def ms_tφ (q z : ℝ) (n : ℕ) : ℝ :=
  z ^ n * q ^ (n * (n - 1)) / apoch (-(z * q)) (q ^ 2) 0 n

/-- `F₂(z) = Σ_{n ≥ 0} zⁿ q^{n(n−1)}/(−zq; q²)_n`. -/
noncomputable def ms_F2 (q z : ℝ) : ℝ := ∑' n, ms_tφ q z n

/-- The terms `zⁿ q^{n²}/(−z; q²)_{n+1}` of `F₃(z)`. -/
noncomputable def ms_tν (q z : ℝ) (n : ℕ) : ℝ :=
  z ^ n * q ^ (n ^ 2) / apoch (-z) (q ^ 2) 0 (n + 1)

/-- `F₃(z) = Σ_{n ≥ 0} zⁿ q^{n²}/(−z; q²)_{n+1}`. -/
noncomputable def ms_F3 (q z : ℝ) : ℝ := ∑' n, ms_tν q z n

/-- The Rogers–Fine terms `(−1)ⁿ q^{3n²} t^{2n} (1 − t q^{4n+1}) (q; q²)_n/(t; q²)_{n+1}`. -/
noncomputable def ms_g (q t : ℝ) (n : ℕ) : ℝ :=
  (-1) ^ n * q ^ (3 * n ^ 2) * t ^ (2 * n) * (1 - t * q ^ (4 * n + 1)) *
    apoch q (q ^ 2) 0 n / apoch t (q ^ 2) 0 (n + 1)

/-- The Rogers–Fine series `G(t)`. -/
noncomputable def ms_G (q t : ℝ) : ℝ := ∑' n, ms_g q t n

/-- The telescoping certificate `(−1)ⁿ q^{3n²} t^{2n} (q; q²)_n/(q² t; q²)_n`. -/
noncomputable def ms_h (q t : ℝ) (n : ℕ) : ℝ :=
  (-1) ^ n * q ^ (3 * n ^ 2) * t ^ (2 * n) * apoch q (q ^ 2) 0 n / apoch (q ^ 2 * t) (q ^ 2) 0 n

/-- The rational identity behind the telescoping step `ms_g_tel`. -/
lemma ms_tel_alg (q t s T R A P : ℝ) (ht : 1 - t ≠ 0) (hA : A ≠ 0) (hB : 1 - q ^ 2 * t * R ≠ 0) :
    (1 - t) * (s * T * (1 - t * (q * R ^ 2)) * P / ((1 - t) * A)) +
        q * t * (s * (R ^ 2 * T) * (1 - q ^ 2 * t * (q * R ^ 2)) * P / (A * (1 - q ^ 2 * t * R)))
      = s * T * P / A -
        -(s * (q ^ 3 * R ^ 3) * (T * t ^ 2) * (P * (1 - q * R)) / (A * (1 - q ^ 2 * t * R))) := by
  rw [← mul_div_assoc, ← mul_div_assoc, div_add_div _ _ (mul_ne_zero ht hA) (mul_ne_zero hA hB),
    sub_neg_eq_add,
    div_add_div _ _ hA (mul_ne_zero hA hB), div_eq_div_iff (mul_ne_zero (mul_ne_zero ht hA)
      (mul_ne_zero hA hB)) (mul_ne_zero hA (mul_ne_zero hA hB))]
  ring

section series

variable {q : ℝ} (hq : |q| ≤ 1 / 2)
include hq

lemma ms_Q1 : q ^ 2 ≤ 1 := by linarith [ms_sq_le hq]

lemma ms_tψ_le {z : ℝ} (hz : |z| ≤ 1 / 2) (n : ℕ) : |ms_tψ q z n| ≤ 1 * (1 / 2) ^ n := by
  have hd := ms_apoch_ge hz (by norm_num) (ms_Q0 q) (ms_Q1 hq) 0 (n + 1)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hd
  have hdp : 0 < |apoch z (q ^ 2) 0 (n + 1)| := lt_of_lt_of_le (by positivity) hd
  have h1 : |z ^ (n + 1)| ≤ (1 / 2) ^ (n + 1) := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz _
  have h2 : |q ^ ((n + 1) * n)| ≤ (1 / 2) ^ n := by
    rw [abs_pow]
    calc |q| ^ ((n + 1) * n) ≤ (1 / 2) ^ ((n + 1) * n) := pow_le_pow_left₀ (abs_nonneg _) hq _
      _ ≤ (1 / 2) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
  rw [ms_tψ, abs_div, abs_mul, div_le_iff₀ hdp, one_mul]
  calc |z ^ (n + 1)| * |q ^ ((n + 1) * n)| ≤ (1 / 2) ^ (n + 1) * (1 / 2) ^ n :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = (1 / 2) ^ n * (1 / 2) ^ (n + 1) := by ring
    _ ≤ (1 / 2) ^ n * |apoch z (q ^ 2) 0 (n + 1)| := by gcongr

lemma ms_F1_bound {z : ℝ} (hz : |z| ≤ 1 / 2) : Summable (ms_tψ q z) ∧ |ms_F1 q z| ≤ 2 := by
  have h := tsum_geom_bound (by norm_num) (by norm_num) (ms_tψ_le hq hz)
  refine ⟨h.1, ?_⟩
  calc |ms_F1 q z| ≤ 1 / (1 - 1 / 2) := h.2
    _ = 2 := by norm_num

lemma ms_tψ_succ {z : ℝ} (hz : |z| ≤ 1 / 2) (n : ℕ) :
    ms_tψ q z (n + 1) = z / (1 - z) * ms_tψ q (q ^ 2 * z) n := by
  have hz1 := ms_one_sub_ne hz
  have hd := ms_apoch_ne (ms_abs_mul_le (ms_Q0 q) (ms_Q1 hq) hz) (ms_Q0 q) (ms_Q1 hq) 0 (n + 1)
  rw [ms_tψ, ms_tψ, apoch_succ_zero z (q ^ 2) (n + 1), show z * q ^ 2 = q ^ 2 * z by ring]
  field_simp
  ring

lemma ms_F1_func {z : ℝ} (hz : |z| ≤ 1 / 2) :
    ms_F1 q z = z / (1 - z) + z / (1 - z) * ms_F1 q (q ^ 2 * z) := by
  have s1 := (ms_F1_bound hq hz).1
  rw [ms_F1, s1.tsum_eq_zero_add]
  simp_rw [ms_tψ_succ hq hz]
  rw [tsum_mul_left, ← ms_F1]
  simp [ms_tψ, apoch]

lemma ms_psi_gen : psi3 q = q * Hs (q ^ 2) (-(q ^ 2)) q := by
  have hQ0 := ms_Q0 q
  have hQ1 := ms_Q1 hq
  have hu : |-(q ^ 2)| ≤ 1 / 2 := by rw [abs_neg, abs_of_nonneg hQ0]; linarith [ms_sq_le hq]
  have e1 : psi3 q = ms_F1 q q := tsum_congr fun n ↦ by rw [ms_tψ]; congr 1; ring
  set zf : ℕ → ℝ := fun n ↦ q * (q ^ 2) ^ n
  have hzf : ∀ n, |zf n| ≤ 1 / 2 := ms_zn_le hq
  have hsucc : ∀ n, zf (n + 1) = q ^ 2 * zf n := fun n ↦ by simp only [zf]; ring
  set D : ℕ → ℝ := fun n ↦ ms_F1 q (zf n) - zf n * Hs (q ^ 2) (-(q ^ 2)) (zf n)
  have hD : ∀ n, D n = zf n / (1 - zf n) * D (n + 1) := by
    intro n
    have hF := ms_F1_func hq (hzf n)
    have hH := ms_H_eq hQ0 hQ1 hu (hzf n)
    simp only [D]
    rw [hsucc, hF, hH]
    ring
  have hB : ∀ n, |D n| ≤ 4 := by
    intro n
    have h1 := (ms_F1_bound hq (hzf n)).2
    have h2 := (ms_H_bound hQ0 hQ1 hu (hzf n)).2
    have h3 : |zf n * Hs (q ^ 2) (-(q ^ 2)) (zf n)| ≤ 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg (zf n), abs_nonneg (Hs (q ^ 2) (-(q ^ 2)) (zf n)), hzf n]
    calc |D n| ≤ |ms_F1 q (zf n)| + |zf n * Hs (q ^ 2) (-(q ^ 2)) (zf n)| := abs_sub _ _
      _ ≤ 4 := by linarith
  have hc : ∀ n, 1 ≤ n → |zf n / (1 - zf n)| ≤ 1 / 7 := by
    intro n hn
    have h := ms_zn_le' hq hn
    exact ms_ratio h (by linarith [ms_abs_one_sub_ge (zf n)])
  have h0 := ms_orbit (by norm_num) (by norm_num) hD hB hc
  simp only [D, zf, pow_zero, mul_one] at h0
  rw [e1]; linarith

/-! ### `φ` -/

lemma ms_tφ_le {z : ℝ} (hz : |z| ≤ 1 / 2) (n : ℕ) : |ms_tφ q z n| ≤ 1 * (2 / 3) ^ n := by
  have hzq : |-(z * q)| ≤ 1 / 4 := by
    rw [abs_neg, abs_mul]; nlinarith [abs_nonneg z, abs_nonneg q]
  have hd := ms_apoch_ge hzq (by norm_num) (ms_Q0 q) (ms_Q1 hq) 0 n
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at hd
  have hdp : 0 < |apoch (-(z * q)) (q ^ 2) 0 n| := lt_of_lt_of_le (by positivity) hd
  have h1 : |z ^ n| ≤ (1 / 2) ^ n := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz _
  have h2 : |q ^ (n * (n - 1))| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (by linarith)
  rw [ms_tφ, abs_div, abs_mul, div_le_iff₀ hdp, one_mul]
  calc |z ^ n| * |q ^ (n * (n - 1))| ≤ (1 / 2) ^ n * 1 :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = (2 / 3) ^ n * (3 / 4) ^ n := by rw [mul_one, ← mul_pow]; norm_num
    _ ≤ (2 / 3) ^ n * |apoch (-(z * q)) (q ^ 2) 0 n| := by gcongr

lemma ms_F2_bound {z : ℝ} (hz : |z| ≤ 1 / 2) : Summable (ms_tφ q z) ∧ |ms_F2 q z| ≤ 3 := by
  have h := tsum_geom_bound (by norm_num) (by norm_num) (ms_tφ_le hq hz)
  refine ⟨h.1, ?_⟩
  calc |ms_F2 q z| ≤ 1 / (1 - 2 / 3) := h.2
    _ = 3 := by norm_num

lemma ms_one_add_ne {z : ℝ} (hz : |z| ≤ 1 / 2) : 1 + z * q ≠ 0 := by
  have hzq : |z * q| ≤ 1 / 4 := by rw [abs_mul]; nlinarith [abs_nonneg z, abs_nonneg q]
  intro h
  rw [show z * q = -1 by linarith] at hzq; norm_num at hzq

lemma ms_tφ_succ {z : ℝ} (hz : |z| ≤ 1 / 2) (n : ℕ) :
    ms_tφ q z (n + 1) = z / (1 + z * q) * ms_tφ q (q ^ 2 * z) n := by
  have h1 := ms_one_add_ne hq hz
  have hzq : |-(q ^ 2 * z * q)| ≤ 1 / 2 := by
    have hzq0 : |z| * |q| ≤ 1 / 4 := by nlinarith [abs_nonneg z, abs_nonneg q]
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (ms_Q0 q), mul_assoc]
    nlinarith [ms_sq_le hq, sq_nonneg q, mul_nonneg (abs_nonneg z) (abs_nonneg q)]
  have hd := ms_apoch_ne hzq (ms_Q0 q) (ms_Q1 hq) 0 n
  have hexp : q ^ ((n + 1) * (n + 1 - 1)) = (q ^ 2) ^ n * q ^ (n * (n - 1)) := by
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; ring
  rw [ms_tφ, ms_tφ, apoch_succ_zero, show -(z * q) * q ^ 2 = -(q ^ 2 * z * q) by ring, hexp,
    show 1 - -(z * q) = 1 + z * q by ring]
  field_simp
  ring

lemma ms_F2_func {z : ℝ} (hz : |z| ≤ 1 / 2) :
    ms_F2 q z = 1 + z / (1 + z * q) * ms_F2 q (q ^ 2 * z) := by
  have s1 := (ms_F2_bound hq hz).1
  rw [ms_F2, s1.tsum_eq_zero_add]
  simp_rw [ms_tφ_succ hq hz]
  rw [tsum_mul_left, ← ms_F2]
  simp [ms_tφ, apoch]

lemma ms_phi_gen : phi3 q = 1 + q * Hs (q ^ 2) q (-(q ^ 2)) := by
  have hQ0 := ms_Q0 q
  have hQ1 := ms_Q1 hq
  have e1 : phi3 q = ms_F2 q q := tsum_congr fun n ↦ by
    rw [ms_tφ, show q * q = q ^ 2 by ring]
    congr 1
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; ring
  set zf : ℕ → ℝ := fun n ↦ q * (q ^ 2) ^ n
  have hzf : ∀ n, |zf n| ≤ 1 / 2 := ms_zn_le hq
  have hsucc : ∀ n, zf (n + 1) = q ^ 2 * zf n := fun n ↦ by simp only [zf]; ring
  have hw : ∀ n, |-(zf n * q)| ≤ 1 / 2 := fun n ↦ by
    rw [abs_neg, abs_mul]; nlinarith [abs_nonneg (zf n), abs_nonneg q, hzf n]
  set D : ℕ → ℝ := fun n ↦ ms_F2 q (zf n) - (1 + zf n * Hs (q ^ 2) q (-(zf n * q)))
  have hD : ∀ n, D n = zf n / (1 + zf n * q) * D (n + 1) := by
    intro n
    have hF := ms_F2_func hq (hzf n)
    have hH := ms_H_eq hQ0 hQ1 hq (hw n)
    have h1 := ms_one_add_ne hq (hzf n)
    simp only [D]
    rw [hsucc, hF, hH, show q ^ 2 * -(zf n * q) = -(q ^ 2 * zf n * q) by ring,
      show 1 - -(zf n * q) = 1 + zf n * q by ring]
    field_simp
    ring
  have hB : ∀ n, |D n| ≤ 6 := by
    intro n
    have h1 := (ms_F2_bound hq (hzf n)).2
    have h2 := (ms_H_bound hQ0 hQ1 hq (hw n)).2
    have h3 : |zf n * Hs (q ^ 2) q (-(zf n * q))| ≤ 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg (zf n), abs_nonneg (Hs (q ^ 2) q (-(zf n * q))), hzf n]
    calc |D n| ≤ |ms_F2 q (zf n)| + |1 + zf n * Hs (q ^ 2) q (-(zf n * q))| := abs_sub _ _
      _ ≤ 3 + (|1| + |zf n * Hs (q ^ 2) q (-(zf n * q))|) := by gcongr; exact abs_add_le _ _
      _ ≤ 6 := by rw [abs_one]; linarith
  have hc : ∀ n, 1 ≤ n → |zf n / (1 + zf n * q)| ≤ 1 / 7 := by
    intro n hn
    have h := ms_zn_le' hq hn
    have h2 : |zf n * q| ≤ 1 / 8 := by
      rw [abs_mul]; nlinarith [abs_nonneg (zf n), abs_nonneg q]
    have h3 := ms_abs_one_sub_ge (-(zf n * q))
    rw [sub_neg_eq_add, abs_neg] at h3
    exact ms_ratio h (by linarith)
  have h0 := ms_orbit (by norm_num) (by norm_num) hD hB hc
  simp only [D, zf, pow_zero, mul_one, show q * q = q ^ 2 by ring] at h0
  rw [e1]; linarith

/-! ### `ν` -/

lemma ms_tν_le {z : ℝ} (hz : |z| ≤ 1 / 2) (n : ℕ) : |ms_tν q z n| ≤ 2 * (1 / 2) ^ n := by
  have hz' : |-z| ≤ 1 / 2 := by rwa [abs_neg]
  have hd := ms_apoch_ge hz' (by norm_num) (ms_Q0 q) (ms_Q1 hq) 0 (n + 1)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hd
  have hdp : 0 < |apoch (-z) (q ^ 2) 0 (n + 1)| := lt_of_lt_of_le (by positivity) hd
  have h1 : |z ^ n| ≤ (1 / 2) ^ n := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz _
  have h2 : |q ^ (n ^ 2)| ≤ (1 / 2) ^ n := by
    rw [abs_pow]
    calc |q| ^ (n ^ 2) ≤ (1 / 2) ^ (n ^ 2) := pow_le_pow_left₀ (abs_nonneg _) hq _
      _ ≤ (1 / 2) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
  rw [ms_tν, abs_div, abs_mul, div_le_iff₀ hdp]
  calc |z ^ n| * |q ^ (n ^ 2)| ≤ (1 / 2) ^ n * (1 / 2) ^ n :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = 2 * (1 / 2) ^ n * (1 / 2) ^ (n + 1) := by ring
    _ ≤ 2 * (1 / 2) ^ n * |apoch (-z) (q ^ 2) 0 (n + 1)| := by gcongr

lemma ms_F3_bound {z : ℝ} (hz : |z| ≤ 1 / 2) : Summable (ms_tν q z) ∧ |ms_F3 q z| ≤ 4 := by
  have h := tsum_geom_bound (by norm_num) (by norm_num) (ms_tν_le hq hz)
  refine ⟨h.1, ?_⟩
  calc |ms_F3 q z| ≤ 2 / (1 - 1 / 2) := h.2
    _ = 4 := by norm_num

lemma ms_tν_succ {z : ℝ} (hz : |z| ≤ 1 / 2) (n : ℕ) :
    ms_tν q z (n + 1) = q * z / (1 + z) * ms_tν q (q ^ 2 * z) n := by
  have h1 := ms_one_add_ne' hz
  have hz' : |-(q ^ 2 * z)| ≤ 1 / 2 := by
    rw [abs_neg]; exact ms_abs_mul_le (ms_Q0 q) (ms_Q1 hq) hz
  have hd := ms_apoch_ne hz' (ms_Q0 q) (ms_Q1 hq) 0 (n + 1)
  rw [ms_tν, ms_tν, apoch_succ_zero (-z) (q ^ 2) (n + 1), show -z * q ^ 2 = -(q ^ 2 * z) by ring,
    show 1 - -z = 1 + z by ring]
  field_simp
  ring

lemma ms_F3_func {z : ℝ} (hz : |z| ≤ 1 / 2) :
    ms_F3 q z = 1 / (1 + z) + q * z / (1 + z) * ms_F3 q (q ^ 2 * z) := by
  have s1 := (ms_F3_bound hq hz).1
  rw [ms_F3, s1.tsum_eq_zero_add]
  simp_rw [ms_tν_succ hq hz]
  rw [tsum_mul_left, ← ms_F3]
  simp [ms_tν, apoch]

lemma ms_nu_gen_z {z : ℝ} (hz : |z| ≤ 1 / 2) : ms_F3 q z = Hs (q ^ 2) q (-z) := by
  have hQ0 := ms_Q0 q
  have hQ1 := ms_Q1 hq
  have hq2 := ms_sq_le hq
  set zf : ℕ → ℝ := fun n ↦ z * (q ^ 2) ^ n
  have hzf : ∀ n, |zf n| ≤ 1 / 2 := fun n ↦ ms_abs_mul_pow_le hz hQ0 hQ1 n
  have hzf1 : ∀ n, 1 ≤ n → |zf n| ≤ 1 / 8 := by
    intro n hn
    have h2 : (q ^ 2) ^ n ≤ q ^ 2 := pow_le_of_le_one hQ0 hQ1 (by omega)
    simp only [zf]
    rw [abs_mul, abs_of_nonneg (pow_nonneg hQ0 _)]
    calc |z| * (q ^ 2) ^ n ≤ 1 / 2 * (1 / 4) :=
          mul_le_mul hz (h2.trans hq2) (pow_nonneg hQ0 _) (by norm_num)
      _ = 1 / 8 := by norm_num
  have hsucc : ∀ n, zf (n + 1) = q ^ 2 * zf n := fun n ↦ by simp only [zf]; ring
  have hw : ∀ n, |-zf n| ≤ 1 / 2 := fun n ↦ by rw [abs_neg]; exact hzf n
  set D : ℕ → ℝ := fun n ↦ ms_F3 q (zf n) - Hs (q ^ 2) q (-zf n)
  have hD : ∀ n, D n = q * zf n / (1 + zf n) * D (n + 1) := by
    intro n
    have hF := ms_F3_func hq (hzf n)
    have hH := ms_H_eq hQ0 hQ1 hq (hw n)
    have h1 := ms_one_add_ne' (hzf n)
    simp only [D]
    rw [hsucc, hF, hH, show q ^ 2 * -zf n = -(q ^ 2 * zf n) by ring,
      show 1 - -zf n = 1 + zf n by ring]
    field_simp
    ring
  have hB : ∀ n, |D n| ≤ 8 := by
    intro n
    have h1 := (ms_F3_bound hq (hzf n)).2
    have h2 := (ms_H_bound hQ0 hQ1 hq (hw n)).2
    calc |D n| ≤ |ms_F3 q (zf n)| + |Hs (q ^ 2) q (-zf n)| := abs_sub _ _
      _ ≤ 8 := by linarith
  have hc : ∀ n, 1 ≤ n → |q * zf n / (1 + zf n)| ≤ 1 / 7 := by
    intro n hn
    have h := hzf1 n hn
    have h2 : |q * zf n| ≤ 1 / 8 := by
      rw [abs_mul]; nlinarith [abs_nonneg (zf n), abs_nonneg q]
    have h3 := ms_abs_one_sub_ge (-zf n)
    rw [sub_neg_eq_add, abs_neg] at h3
    exact ms_ratio h2 (by linarith)
  have h0 := ms_orbit (by norm_num) (by norm_num) hD hB hc
  simp only [D, zf, pow_zero, mul_one] at h0
  linarith

lemma ms_nu_gen : nu3 q = Hs (q ^ 2) q (-q) := by
  rw [← ms_nu_gen_z hq hq]
  exact tsum_congr fun n ↦ by rw [ms_tν, show -q = -q by rfl]; congr 1; ring

/-! ### `Ψ₃` -/

lemma ms_g_le {t : ℝ} (ht : |t| ≤ 1 / 2) (n : ℕ) : |ms_g q t n| ≤ 4 * (3 / 4) ^ n := by
  have hd := ms_apoch_ge ht (by norm_num) (ms_Q0 q) (ms_Q1 hq) 0 (n + 1)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hd
  have hdp : 0 < |apoch t (q ^ 2) 0 (n + 1)| := lt_of_lt_of_le (by positivity) hd
  have hn := ms_apoch_le hq (ms_Q0 q) (ms_Q1 hq) 0 n
  rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at hn
  have h1 : |q ^ (3 * n ^ 2)| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (by linarith)
  have h2 : |t ^ (2 * n)| ≤ (1 / 4) ^ n := by
    rw [abs_pow, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [abs_nonneg t]) n
  have h3 : |1 - t * q ^ (4 * n + 1)| ≤ 2 := by
    have : |t * q ^ (4 * n + 1)| ≤ 1 := by
      rw [abs_mul, abs_pow]
      have : |q| ^ (4 * n + 1) ≤ 1 := pow_le_one₀ (abs_nonneg _) (by linarith)
      nlinarith [abs_nonneg t, pow_nonneg (abs_nonneg q) (4 * n + 1)]
    calc _ ≤ |1| + |t * q ^ (4 * n + 1)| := abs_sub _ _
      _ ≤ 2 := by rw [abs_one]; linarith
  rw [ms_g, abs_div, div_le_iff₀ hdp]
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [← abs_pow, ← abs_pow]
  calc |q ^ (3 * n ^ 2)| * |t ^ (2 * n)| * |1 - t * q ^ (4 * n + 1)| *
        |apoch q (q ^ 2) 0 n| ≤ 1 * (1 / 4) ^ n * 2 * (3 / 2) ^ n := by
        gcongr
    _ = 4 * (3 / 4) ^ n * (1 / 2) ^ (n + 1) := by
        rw [show ((3 : ℝ) / 4) ^ n = (1 / 4) ^ n * 3 ^ n by rw [← mul_pow]; norm_num,
          show ((3 : ℝ) / 2) ^ n = (1 / 2) ^ n * 3 ^ n by rw [← mul_pow]; norm_num]
        ring
    _ ≤ 4 * (3 / 4) ^ n * |apoch t (q ^ 2) 0 (n + 1)| := by gcongr

lemma ms_G_bound {t : ℝ} (ht : |t| ≤ 1 / 2) : Summable (ms_g q t) ∧ |ms_G q t| ≤ 16 := by
  have h := tsum_geom_bound (by norm_num) (by norm_num) (ms_g_le hq ht)
  refine ⟨h.1, ?_⟩
  calc |ms_G q t| ≤ 4 / (1 - 3 / 4) := h.2
    _ = 16 := by norm_num

lemma ms_h_le {t : ℝ} (ht : |t| ≤ 1 / 2) (n : ℕ) : |ms_h q t n| ≤ 1 * (3 / 4) ^ n := by
  have ht' := ms_abs_mul_le (ms_Q0 q) (ms_Q1 hq) ht
  have hd := ms_apoch_ge ht' (by norm_num) (ms_Q0 q) (ms_Q1 hq) 0 n
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hd
  have hdp : 0 < |apoch (q ^ 2 * t) (q ^ 2) 0 n| := lt_of_lt_of_le (by positivity) hd
  have hn := ms_apoch_le hq (ms_Q0 q) (ms_Q1 hq) 0 n
  rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at hn
  have h1 : |q ^ (3 * n ^ 2)| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (by linarith)
  have h2 : |t ^ (2 * n)| ≤ (1 / 4) ^ n := by
    rw [abs_pow, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [abs_nonneg t]) n
  rw [ms_h, abs_div, div_le_iff₀ hdp]
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [← abs_pow, ← abs_pow]
  calc |q ^ (3 * n ^ 2)| * |t ^ (2 * n)| * |apoch q (q ^ 2) 0 n| ≤
        1 * (1 / 4) ^ n * (3 / 2) ^ n := by gcongr
    _ = (3 / 4) ^ n * (1 / 2) ^ n := by
        rw [show ((3 : ℝ) / 4) ^ n = (1 / 4) ^ n * 3 ^ n by rw [← mul_pow]; norm_num,
          show ((3 : ℝ) / 2) ^ n = (1 / 2) ^ n * 3 ^ n by rw [← mul_pow]; norm_num]
        ring
    _ ≤ (3 / 4) ^ n * |apoch (q ^ 2 * t) (q ^ 2) 0 n| := by gcongr

/-- The telescoping step `(1 − t) g_n(t) + q t g_n(q² t) = h_n(t) − h_{n+1}(t)`. -/
lemma ms_g_tel {t : ℝ} (ht : |t| ≤ 1 / 2) (n : ℕ) :
    (1 - t) * ms_g q t n + q * t * ms_g q (q ^ 2 * t) n = ms_h q t n - ms_h q t (n + 1) := by
  have hQ0 := ms_Q0 q
  have hQ1 := ms_Q1 hq
  have ht' := ms_abs_mul_le hQ0 hQ1 ht
  have ht1 := ms_one_sub_ne ht
  have hA := ms_apoch_ne ht' hQ0 hQ1 0 n
  have hB : 1 - q ^ 2 * t * (q ^ 2) ^ n ≠ 0 := by
    have h3 := ms_abs_mul_pow_le ht' hQ0 hQ1 n
    intro h
    rw [show q ^ 2 * t * (q ^ 2) ^ n = 1 by linarith, abs_one] at h3
    norm_num at h3
  have key := ms_tel_alg q t ((-1) ^ n * q ^ (3 * n ^ 2)) (t ^ (2 * n)) ((q ^ 2) ^ n)
    (apoch (q ^ 2 * t) (q ^ 2) 0 n) (apoch q (q ^ 2) 0 n) ht1 hA hB
  rw [ms_g, ms_g, ms_h, ms_h, apoch_succ_zero t (q ^ 2) n, ms_apoch_succ (q ^ 2 * t) (q ^ 2) n,
    ms_apoch_succ q (q ^ 2) n, show t * q ^ 2 = q ^ 2 * t by ring]
  linear_combination key

lemma ms_G_func {t : ℝ} (ht : |t| ≤ 1 / 2) :
    (1 - t) * ms_G q t + q * t * ms_G q (q ^ 2 * t) = 1 := by
  have ht' := ms_abs_mul_le (ms_Q0 q) (ms_Q1 hq) ht
  have s1 := (ms_G_bound hq ht).1
  have s2 := (ms_G_bound hq ht').1
  have sh : Summable (ms_h q t) :=
    (tsum_geom_bound (by norm_num) (by norm_num) (ms_h_le hq ht)).1
  have sh1 : Summable (fun n ↦ ms_h q t (n + 1)) := (summable_nat_add_iff 1).2 sh
  have e : (1 - t) * ms_G q t + q * t * ms_G q (q ^ 2 * t) =
      ∑' n, (ms_h q t n - ms_h q t (n + 1)) := by
    rw [ms_G, ms_G, ← tsum_mul_left, ← tsum_mul_left,
      ← (s1.mul_left _).tsum_add (s2.mul_left _)]
    exact tsum_congr fun n ↦ ms_g_tel hq ht n
  rw [e, sh.tsum_sub sh1, sh.tsum_eq_zero_add]
  simp [ms_h, apoch]

lemma ms_Psi3_G : Psi3 q = ms_G q q := by
  have hQ0 := ms_Q0 q
  have hQ1 := ms_Q1 hq
  refine tsum_congr fun k ↦ ?_
  have hA := ms_apoch_ne hq hQ0 hQ1 0 k
  have hB : 1 - q * (q ^ 2) ^ k ≠ 0 := by
    have h3 := ms_zn_le hq k
    intro h
    rw [show q * (q ^ 2) ^ k = 1 by linarith, abs_one] at h3
    norm_num at h3
  rw [ms_g, ms_apoch_succ q (q ^ 2) k]
  field_simp
  ring

lemma ms_Psi3_gen : Psi3 q = Hs (q ^ 2) q q := by
  have hQ0 := ms_Q0 q
  have hQ1 := ms_Q1 hq
  rw [ms_Psi3_G hq]
  set zf : ℕ → ℝ := fun n ↦ q * (q ^ 2) ^ n
  have hzf : ∀ n, |zf n| ≤ 1 / 2 := ms_zn_le hq
  have hsucc : ∀ n, zf (n + 1) = q ^ 2 * zf n := fun n ↦ by simp only [zf]; ring
  set D : ℕ → ℝ := fun n ↦ ms_G q (zf n) - Hs (q ^ 2) q (zf n)
  have hD : ∀ n, D n = -(q * zf n) / (1 - zf n) * D (n + 1) := by
    intro n
    have hG := ms_G_func hq (hzf n)
    have hH := ms_H_func hQ0 hQ1 hq (hzf n)
    have h1 := ms_one_sub_ne (hzf n)
    simp only [D]
    rw [hsucc]
    field_simp
    linear_combination hG - hH
  have hB : ∀ n, |D n| ≤ 20 := by
    intro n
    have h1 := (ms_G_bound hq (hzf n)).2
    have h2 := (ms_H_bound hQ0 hQ1 hq (hzf n)).2
    calc |D n| ≤ |ms_G q (zf n)| + |Hs (q ^ 2) q (zf n)| := abs_sub _ _
      _ ≤ 20 := by linarith
  have hc : ∀ n, 1 ≤ n → |-(q * zf n) / (1 - zf n)| ≤ 1 / 7 := by
    intro n hn
    have h := ms_zn_le' hq hn
    have h2 : |-(q * zf n)| ≤ 1 / 8 := by
      rw [abs_neg, abs_mul]; nlinarith [abs_nonneg (zf n), abs_nonneg q]
    exact ms_ratio h2 (by linarith [ms_abs_one_sub_ge (zf n)])
  have h0 := ms_orbit (by norm_num) (by norm_num) hD hB hc
  simp only [D, zf, pow_zero, mul_one] at h0
  linarith

end series

/-! ### The statements -/

lemma ms_abs_le {q : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 2) : |q| ≤ 1 / 2 := by
  rwa [abs_of_pos hq0]

lemma ms_abs_neg_le {q : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 2) : |-q| ≤ 1 / 2 := by
  rwa [abs_neg, abs_of_pos hq0]

/-- `ψ(q) = q H_{−q²}(q; q²)` (v240 Theorem 255, Step 1). -/
theorem psi3_eq {q : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 2) :
    psi3 q = q * Hs (q ^ 2) (-(q ^ 2)) q :=
  ms_psi_gen (ms_abs_le hq0 hq)

/-- `ψ(−q) = −q H_{−q²}(−q; q²)` (v240 Theorem 255, Step 1). -/
theorem psi3_neg_eq {q : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 2) :
    psi3 (-q) = -q * Hs (q ^ 2) (-(q ^ 2)) (-q) := by
  have h := ms_psi_gen (ms_abs_neg_le hq0 hq)
  rwa [neg_sq] at h

/-- `φ(q) = 1 + q H_q(−q²; q²)` (v240 Theorem 255, Step 1). -/
theorem phi3_eq {q : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 2) :
    phi3 q = 1 + q * Hs (q ^ 2) q (-(q ^ 2)) :=
  ms_phi_gen (ms_abs_le hq0 hq)

/-- `φ(−q) = 1 − q H_{−q}(−q²; q²)` (v240 Theorem 255, Step 1). -/
theorem phi3_neg_eq {q : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 2) :
    phi3 (-q) = 1 - q * Hs (q ^ 2) (-q) (-(q ^ 2)) := by
  have h := ms_phi_gen (ms_abs_neg_le hq0 hq)
  rw [neg_sq] at h
  rw [h]; ring

/-- `ν(q) = H_q(−q; q²)` (v240 Theorem 255, Step 1). -/
theorem nu3_eq {q : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 2) :
    nu3 q = Hs (q ^ 2) q (-q) :=
  ms_nu_gen (ms_abs_le hq0 hq)

/-- `ν(−q) = H_{−q}(q; q²)` (v240 Theorem 255, Step 1). -/
theorem nu3_neg_eq {q : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 2) :
    nu3 (-q) = Hs (q ^ 2) (-q) q := by
  have h := ms_nu_gen (ms_abs_neg_le hq0 hq)
  rwa [neg_sq, neg_neg] at h

/-- `Ψ₃(q) = H_q(q; q²) = Σ_{n ≥ 0} (q; q²)_n qⁿ` (v240 Theorem 256, first step; the
Rogers–Fine identity). -/
theorem Psi3_eq {q : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 2) :
    Psi3 q = Hs (q ^ 2) q q :=
  ms_Psi3_gen (ms_abs_le hq0 hq)

end MockTheta.V239
