module

public import MockTheta.N75DT177
import Mathlib.Tactic

/-!
# v176 Theorem 176: the functions with `(−q)_m`, `(−q)_n` and a sign

With `q = e^{−t}`, `β_n = q^{(cn²+en)/2}(−q)_n` (`n75_d_beta`), `ψ = Σ_n β_n` (`n75_d_psi`, the
single sum `ψ^{(c,e)}`) and `f = Σ_n β_n·I_n` (`n75_d_f176`). Let `v_c > 0` with
`c·v_c = log(1 + e^{−v_c})` (i.e. `y_c = e^{−v_c}` solves `y^c(1 + y) = 1`, `n75_d_vc_iff`) and
`k_c(v) = −cv²/2 + B(v)` (`n75_d_k`). If `log²2·(a + c − 2b)/(2(ac − b²)) < π²/(2a + 1)`, then
`f/ψ → 1/(1 + 2y_c^b)` and `t·log|f| → k_c(v_c)` (`n75_d_thm176`).

The proof is the text's. The bounds `½e^{B(nt)/t} ≤ (−q)_n ≤ e^{B(nt)/t}` (`n75_d_poch_bounds`,
from `B′ = log(1 + e^{−u})` decreasing; the text quotes them from Theorem 169 of v174) and
`k_c(v) ≤ k_c(v_c) − c(v − v_c)²/2` (`n75_d_k_le`) give `c₁e^{k_c(v_c)/t} ≤ ψ ≤ (C/t)e^{k_c(v_c)/t}`
(the text quotes the lower bound from Theorem 169), so no input from v174 is needed.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N75

open MockTheta.N57 MockTheta.N60

/-- `β_n = q^{(cn²+en)/2}(−q)_n` at `q = e^{−t}`. -/
def n75_d_beta (c e t : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(t * (c * n ^ 2 + e * n) / 2)) * n75_d_poch t n

/-- `ψ^{(c,e)} = Σ_n q^{(cn²+en)/2}(−q)_n` at `q = e^{−t}`. -/
def n75_d_psi (c e t : ℝ) : ℝ := ∑' n : ℕ, n75_d_beta c e t n

/-- `f(e^{−t}) = Σ_n β_n·I_n = Σ_n q^{(cn²+en)/2}(−q)_n·Σ_m (−1)^m q^{(am²+dm)/2+bmn}(−q)_m`. -/
def n75_d_f176 (a b c d e t : ℝ) : ℂ := ∑' n : ℕ, (n75_d_beta c e t n : ℂ) * n75_d_I a b d t n

/-- `k_c(v) = −cv²/2 + B(v)`. -/
def n75_d_k (c v : ℝ) : ℝ := -(c * v ^ 2 / 2) + n60c_B v

/-- `y = e^{−v}` solves `y^c(1 + y) = 1` iff `c·v = log(1 + e^{−v})`. -/
lemma n75_d_vc_iff (c v : ℝ) :
    Real.exp (-v) ^ c * (1 + Real.exp (-v)) = 1 ↔ c * v = Real.log (1 + Real.exp (-v)) := by
  have hp : 0 < 1 + Real.exp (-v) := by positivity
  rw [← Real.exp_mul, ← Real.exp_log hp, ← Real.exp_add, Real.exp_log hp, Real.exp_eq_one_iff]
  constructor <;> intro h <;> linarith

lemma n75_d_beta_pos (c e t : ℝ) (n : ℕ) : 0 < n75_d_beta c e t n :=
  mul_pos (Real.exp_pos _) (n75_d_poch_pos t n)

/-! ### `(−q)_n` against `e^{B(nt)/t}` -/

lemma n75_d_log_poch (t : ℝ) (n : ℕ) :
    Real.log (n75_d_poch t n) = ∑ i ∈ Finset.range n, n60c_h (t * (i + 1)) := by
  rw [n75_d_poch, Real.log_prod (fun i _ ↦ by positivity)]
  rfl

lemma n75_d_sum_h_bounds {t : ℝ} (ht : 0 < t) (n : ℕ) :
    t * ∑ i ∈ Finset.range n, n60c_h (t * (i + 1)) ≤ n60c_B (n * t) ∧
    n60c_B (n * t) ≤ t * ∑ i ∈ Finset.range n, n60c_h (t * (i + 1)) + t * Real.log 2 := by
  obtain ⟨d0, c0, a0⟩ := n60c_B_data (le_refl (0 : ℝ))
  have h1 := antitoneDeriv_le_sum d0 c0 a0 ht n
  have h2 := antitoneDeriv_sum_le d0 c0 a0 ht n
  have e1 : ∑ i ∈ Finset.range n, n60c_h (0 + (i + 1) * t) =
      ∑ i ∈ Finset.range n, n60c_h (t * (i + 1)) :=
    Finset.sum_congr rfl fun i _ ↦ by ring_nf
  rw [e1, n60c_B_zero, zero_add, sub_zero] at h1
  rw [n60c_B_zero, zero_add, sub_zero] at h2
  refine ⟨h1, h2.trans ?_⟩
  have s1 := Finset.sum_range_succ (fun i : ℕ ↦ n60c_h (0 + i * t)) n
  have s2 := Finset.sum_range_succ' (fun i : ℕ ↦ n60c_h (0 + i * t)) n
  have e2 : ∑ i ∈ Finset.range n, n60c_h (0 + ((i + 1 : ℕ) : ℝ) * t) =
      ∑ i ∈ Finset.range n, n60c_h (t * (i + 1)) :=
    Finset.sum_congr rfl fun i _ ↦ by push_cast; ring_nf
  rw [e2] at s2
  have h0 : n60c_h (0 + ((0 : ℕ) : ℝ) * t) = Real.log 2 := by
    simp only [n60c_h, Nat.cast_zero, zero_mul, add_zero, neg_zero, Real.exp_zero]; norm_num
  have hn := n60c_h_pos (0 + (n : ℝ) * t)
  have : ∑ i ∈ Finset.range n, n60c_h (0 + i * t) ≤
      ∑ i ∈ Finset.range n, n60c_h (t * (i + 1)) + Real.log 2 := by linarith
  nlinarith

lemma n75_d_poch_bounds {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Real.exp (n60c_B (n * t) / t) / 2 ≤ n75_d_poch t n ∧
      n75_d_poch t n ≤ Real.exp (n60c_B (n * t) / t) := by
  obtain ⟨h1, h2⟩ := n75_d_sum_h_bounds ht n
  set S := ∑ i ∈ Finset.range n, n60c_h (t * (i + 1)) with hS
  have hP : n75_d_poch t n = Real.exp S := by
    rw [hS, ← n75_d_log_poch, Real.exp_log (n75_d_poch_pos t n)]
  rw [hP]
  constructor
  · have : n60c_B (n * t) / t ≤ S + Real.log 2 := by rw [div_le_iff₀ ht]; linarith
    calc Real.exp (n60c_B (n * t) / t) / 2 ≤ Real.exp (S + Real.log 2) / 2 := by gcongr
      _ = Real.exp S := by rw [Real.exp_add, Real.exp_log two_pos]; ring
  · exact Real.exp_le_exp.2 (by rw [le_div_iff₀ ht]; linarith)

lemma n75_d_beta_eq {c e t : ℝ} (ht : 0 < t) (n : ℕ) :
    -(t * (c * n ^ 2 + e * n) / 2) + n60c_B (n * t) / t =
      n75_d_k c (n * t) / t - e * (n * t) / 2 := by
  rw [n75_d_k]; field_simp; ring

lemma n75_d_beta_le {c e t : ℝ} (ht : 0 < t) (n : ℕ) :
    n75_d_beta c e t n ≤ Real.exp (n75_d_k c (n * t) / t + |e| / 2 * (n * t)) := by
  have h := (n75_d_poch_bounds ht n).2
  calc n75_d_beta c e t n ≤ Real.exp (-(t * (c * n ^ 2 + e * n) / 2)) *
        Real.exp (n60c_B (n * t) / t) := by
        rw [n75_d_beta]; gcongr
    _ = Real.exp (n75_d_k c (n * t) / t - e * (n * t) / 2) := by
        rw [← Real.exp_add, n75_d_beta_eq ht]
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have : 0 ≤ (n : ℝ) * t := by positivity
        nlinarith [neg_abs_le e]

lemma n75_d_beta_ge {c e t : ℝ} (ht : 0 < t) (n : ℕ) :
    Real.exp (n75_d_k c (n * t) / t - |e| / 2 * (n * t)) / 2 ≤ n75_d_beta c e t n := by
  have h := (n75_d_poch_bounds ht n).1
  calc Real.exp (n75_d_k c (n * t) / t - |e| / 2 * (n * t)) / 2 ≤
        Real.exp (n75_d_k c (n * t) / t - e * (n * t) / 2) / 2 := by
        gcongr
        have : 0 ≤ (n : ℝ) * t := by positivity
        nlinarith [le_abs_self e]
    _ = Real.exp (-(t * (c * n ^ 2 + e * n) / 2)) * (Real.exp (n60c_B (n * t) / t) / 2) := by
        rw [← n75_d_beta_eq ht, Real.exp_add]; ring
    _ ≤ _ := by rw [n75_d_beta]; gcongr

/-! ### `k_c` and the generic Gaussian sums -/

/-- `k_c(v) ≤ k_c(v_c) − c(v − v_c)²/2` for `v ≥ 0` (`B` is concave and `B′(v_c) = c·v_c`). -/
lemma n75_d_k_le {c vc : ℝ} (hvc0 : 0 < vc) (hvc : c * vc = n60c_h vc) {v : ℝ} (hv : 0 ≤ v) :
    n75_d_k c v ≤ n75_d_k c vc - c * (v - vc) ^ 2 / 2 := by
  have hB : n60c_B v - n60c_B vc ≤ (v - vc) * n60c_h vc := by
    rcases lt_trichotomy v vc with h | h | h
    · obtain ⟨d, co, an⟩ := n60c_B_data hv
      have := (antitoneDeriv_step d co an le_rfl h).1
      linarith
    · subst h; simp
    · obtain ⟨d, co, an⟩ := n60c_B_data hvc0.le
      have := (antitoneDeriv_step d co an le_rfl h).2
      linarith
  rw [← hvc] at hB
  rw [n75_d_k, n75_d_k]
  nlinarith [hB]

lemma n75_d_k_vc_nonneg {c vc : ℝ} (hc : 0 < c) (hvc0 : 0 < vc) (hvc : c * vc = n60c_h vc) :
    0 ≤ n75_d_k c vc := by
  have h := n75_d_k_le hvc0 hvc le_rfl
  rw [show n75_d_k c 0 = 0 by simp [n75_d_k, n60c_B_zero]] at h
  nlinarith [sq_nonneg vc]

/-- `Kv − lam·(v − v₀)²/t ≤ K₂ − v` for `0 < t ≤ 1`. -/
lemma n75_d_quad_lin {lam : ℝ} (hlam : 0 < lam) (K v₀ : ℝ) : ∃ K₂ : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
    ∀ v : ℝ, K * v - lam * (v - v₀) ^ 2 / t ≤ K₂ - v := by
  refine ⟨(K + 1) * v₀ + (K + 1) ^ 2 / (4 * lam), fun t ht ht1 v ↦ ?_⟩
  have h1 : lam * (v - v₀) ^ 2 ≤ lam * (v - v₀) ^ 2 / t := le_div_self (by positivity) ht ht1
  have h2 : (K + 1) * (v - v₀) - lam * (v - v₀) ^ 2 ≤ (K + 1) ^ 2 / (4 * lam) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * lam * (v - v₀) - (K + 1))]
  nlinarith

lemma n75_d_exp_lin (K₂ t : ℝ) (n : ℕ) :
    Real.exp (K₂ - n * t) = Real.exp K₂ * Real.exp (-t) ^ n := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf

lemma n75_d_geom {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    Summable (fun n : ℕ ↦ Real.exp (-t) ^ n) ∧ ∑' n : ℕ, Real.exp (-t) ^ n ≤ 2 / t := by
  have h1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  refine ⟨summable_geometric_of_lt_one (Real.exp_pos _).le h1, ?_⟩
  rw [tsum_geometric_of_lt_one (Real.exp_pos _).le h1]
  have hge := n75_d_one_sub_exp_ge ht ht1
  rw [inv_le_comm₀ (by linarith) (by positivity), inv_div]
  exact hge

/-- `(A/t^2)·e^{−δ/t} → 0`. -/
lemma n75_d_tendsto_exp_div (A : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t : ℝ ↦ A / t ^ 2 * Real.exp (-(δ / t))) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ δ / t) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hδ
  have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp h1).const_mul (A / δ ^ 2)
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : (t : ℝ) ≠ 0 := (show (0 : ℝ) < t from ht).ne'
  simp only [Function.comp_def]
  field_simp

/-! ### The single sum `ψ` -/

section Psi

variable {c e vc : ℝ} (hc : 0 < c) (hvc0 : 0 < vc) (hvc : c * vc = n60c_h vc)
include hc hvc0 hvc

/-- `β_n ≤ e^{k_c(v_c)/t}·e^{Kv − c(v−v_c)²/(2t)}`. -/
lemma n75_d_beta_gauss {t : ℝ} (ht : 0 < t) (n : ℕ) (K : ℝ) (hK : |e| / 2 ≤ K) :
    n75_d_beta c e t n ≤ Real.exp (n75_d_k c vc / t) *
      Real.exp (K * (n * t) - c / 2 * (n * t - vc) ^ 2 / t) := by
  have hv : 0 ≤ (n : ℝ) * t := by positivity
  have hk := n75_d_k_le hvc0 hvc hv
  refine (n75_d_beta_le ht n).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : n75_d_k c (n * t) / t ≤ (n75_d_k c vc - c * (n * t - vc) ^ 2 / 2) / t :=
    div_le_div_of_nonneg_right hk ht.le
  have h2 : (n75_d_k c vc - c * (n * t - vc) ^ 2 / 2) / t =
      n75_d_k c vc / t - c / 2 * (n * t - vc) ^ 2 / t := by ring
  have h3 : |e| / 2 * (n * t) ≤ K * (n * t) := mul_le_mul_of_nonneg_right hK hv
  linarith

lemma n75_d_beta_summable_bound (K : ℝ) (hK : |e| / 2 ≤ K) : ∃ A : ℝ, 0 < A ∧
    ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ n : ℕ, n75_d_beta c e t n * Real.exp ((K - |e| / 2) * (n * t)) ≤
      A * Real.exp (n75_d_k c vc / t) * Real.exp (-t) ^ n := by
  obtain ⟨K₂, hK₂⟩ := n75_d_quad_lin (lam := c / 2) (by positivity) K vc
  refine ⟨Real.exp K₂, Real.exp_pos _, fun t ht ht1 n ↦ ?_⟩
  have hb := n75_d_beta_gauss hc hvc0 hvc ht n (|e| / 2) le_rfl
  calc n75_d_beta c e t n * Real.exp ((K - |e| / 2) * (n * t)) ≤
      Real.exp (n75_d_k c vc / t) * Real.exp (|e| / 2 * (n * t) - c / 2 * (n * t - vc) ^ 2 / t) *
        Real.exp ((K - |e| / 2) * (n * t)) := by gcongr
    _ = Real.exp (n75_d_k c vc / t) * Real.exp (K * (n * t) - c / 2 * (n * t - vc) ^ 2 / t) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (n75_d_k c vc / t) * Real.exp (K₂ - n * t) := by
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hK₂ t ht ht1 _)) (Real.exp_pos _).le
    _ = _ := by rw [n75_d_exp_lin]; ring

lemma n75_d_psi_bounds : ∃ A c₁ : ℝ, 0 < A ∧ 0 < c₁ ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
    Summable (fun n ↦ n75_d_beta c e t n) ∧
    c₁ * Real.exp (n75_d_k c vc / t) ≤ n75_d_psi c e t ∧
    n75_d_psi c e t ≤ A / t * Real.exp (n75_d_k c vc / t) := by
  obtain ⟨A, hA, hb⟩ := n75_d_beta_summable_bound hc hvc0 hvc (|e| / 2) le_rfl
  refine ⟨2 * A, Real.exp (-(|e| / 2 * vc)) / 4, by positivity, by positivity,
    fun t ht ht1 ↦ ?_⟩
  simp only [sub_self, zero_mul, Real.exp_zero, mul_one] at hb
  obtain ⟨hg, hg2⟩ := n75_d_geom ht ht1
  have hs : Summable (fun n ↦ n75_d_beta c e t n) :=
    Summable.of_nonneg_of_le (fun n ↦ (n75_d_beta_pos c e t n).le) (hb t ht ht1)
      (hg.mul_left _)
  refine ⟨hs, ?_, ?_⟩
  · -- the term at `N = ⌊v_c/t⌋`
    set N := ⌊vc / t⌋₊ with hN
    have hN1 : (N : ℝ) * t ≤ vc := by
      have := Nat.floor_le (div_nonneg hvc0.le ht.le)
      rw [← hN, le_div_iff₀ ht] at this; exact this
    have hN2 : vc < (N + 1) * t := by
      have := Nat.lt_floor_add_one (vc / t)
      rw [← hN, div_lt_iff₀ ht] at this; exact this
    have hNt : 0 ≤ (N : ℝ) * t := by positivity
    have hk : n75_d_k c vc - t * Real.log 2 ≤ n75_d_k c (N * t) := by
      have hB : n60c_B vc - n60c_B (N * t) ≤ t * Real.log 2 := by
        rcases hN1.lt_or_eq with h | h
        · obtain ⟨d, co, an⟩ := n60c_B_data hNt
          have h1 := (antitoneDeriv_step d co an le_rfl h).2
          have h2 := n60c_h_le_log_two hNt
          have h3 := (n60c_h_pos (N * t)).le
          have h4 : vc - N * t ≤ t := by linarith
          nlinarith
        · rw [h]; simp; positivity
      rw [n75_d_k, n75_d_k]
      have : c * ((N : ℝ) * t) ^ 2 ≤ c * vc ^ 2 := by
        gcongr
      linarith
    have hbN := n75_d_beta_ge (c := c) (e := e) ht N
    calc Real.exp (-(|e| / 2 * vc)) / 4 * Real.exp (n75_d_k c vc / t) =
        Real.exp ((n75_d_k c vc - t * Real.log 2) / t - |e| / 2 * vc) / 2 := by
          have e1 : (n75_d_k c vc - t * Real.log 2) / t - |e| / 2 * vc =
              n75_d_k c vc / t + -(|e| / 2 * vc) - Real.log 2 := by field_simp; ring
          rw [e1, Real.exp_sub, Real.exp_add, Real.exp_log two_pos]; ring
      _ ≤ Real.exp (n75_d_k c (N * t) / t - |e| / 2 * (N * t)) / 2 := by
          gcongr
      _ ≤ n75_d_beta c e t N := hbN
      _ ≤ _ := hs.le_tsum N fun j _ ↦ (n75_d_beta_pos c e t j).le
  · calc n75_d_psi c e t ≤ ∑' n : ℕ, A * Real.exp (n75_d_k c vc / t) * Real.exp (-t) ^ n :=
          hs.tsum_le_tsum (hb t ht ht1) (hg.mul_left _)
      _ = A * Real.exp (n75_d_k c vc / t) * ∑' n : ℕ, Real.exp (-t) ^ n := tsum_mul_left
      _ ≤ A * Real.exp (n75_d_k c vc / t) * (2 / t) := by gcongr
      _ = _ := by ring

end Psi

/-! ### The part `Σ β_n T_n` -/

lemma n75_d_T176_pt (a b c d e : ℝ) (ha : 1 ≤ a) (hD : 0 < a * c - b ^ 2) :
    ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ n : ℕ,
      ‖(n75_d_beta c e t n : ℂ) * (n75_d_I a b d t n - n75_d_L a b d t n)‖ ≤
        A / t * Real.exp (-((π ^ 2 / (2 * a + 1) -
          Real.log 2 ^ 2 * (a + c - 2 * b) / (2 * (a * c - b ^ 2))) / t)) * Real.exp (-t) ^ n := by
  obtain ⟨C, C₁, hC, hC₁, hT0, -⟩ := n75_d_thm175 a b d ha
  have hT := fun t ht ht1 n ↦ (hT0 t ht ht1 n).2.2
  have ha0 : 0 < a := by linarith
  set l := Real.log 2 with hl
  have hl0 : 0 < l := Real.log_pos one_lt_two
  set D := a * c - b ^ 2 with hDdef
  set Q := l ^ 2 * (a + c - 2 * b) / (2 * D) with hQ
  set P := π ^ 2 / (2 * a + 1) with hP
  set K := C₁ + |e| / 2 with hK
  set α := D / (2 * a) with hα
  have hα0 : 0 < α := by positivity
  set β := K + 1 + l * (1 - b / a) with hβ
  set K₂ := β ^ 2 / (4 * α) + l ^ 2 / (2 * a) - Q with hK₂
  refine ⟨C * Real.exp K₂, by positivity, fun t ht ht1 n ↦ ?_⟩
  set v : ℝ := n * t with hv
  have hv0 : 0 ≤ v := by positivity
  set R := l ^ 2 / (2 * a) + l * (1 - b / a) * v - α * v ^ 2 with hR
  have hkM : n75_d_k c v + n75_d_M a b v ≤ R := by
    have h1 := n75_d_M_sub_le (b := b) 0 ha0 (v := v)
    have h2 := n75_d_B_le hv0
    have e1 : Real.log 2 ^ 2 / (2 * a) - b * Real.log 2 / a * v - (a * 0 - b ^ 2) / (2 * a) * v ^ 2
        - c * v ^ 2 / 2 + v * l = R := by
      rw [hR, hα, hDdef, hl]; field_simp; ring
    rw [n75_d_k]
    linarith
  have hRQ : R - Q ≤ 0 := by
    have e : Q - R = (l * (a - b) - D * v) ^ 2 / (2 * a * D) := by
      rw [hQ, hR, hα]; field_simp; ring
    have : 0 ≤ Q - R := by rw [e]; positivity
    linarith
  have hRQt : (R - Q) / t ≤ R - Q := by
    rw [div_le_iff₀ ht]; nlinarith
  have hquad : K * v + (R - Q) ≤ K₂ - v := by
    have e : K₂ - v - (K * v + (R - Q)) = (2 * α * v - β) ^ 2 / (4 * α) := by
      rw [hK₂, hR, hβ]; field_simp; ring
    have : 0 ≤ (2 * α * v - β) ^ 2 / (4 * α) := by positivity
    linarith
  have hb := n75_d_beta_le (c := c) (e := e) ht n
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (n75_d_beta_pos c e t n).le]
  have hTn := hT t ht ht1 n
  have hexp : n75_d_k c v / t + |e| / 2 * v + C₁ * v + (n75_d_M a b v - P) / t ≤
      -((P - Q) / t) + K₂ + -v := by
    have h3 : n75_d_k c v / t + (n75_d_M a b v - P) / t =
        (n75_d_k c v + n75_d_M a b v - R) / t + (R - Q) / t - (P - Q) / t := by
      field_simp; ring
    have h4 : (n75_d_k c v + n75_d_M a b v - R) / t ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) ht.le
    have hKv : K * v = C₁ * v + |e| / 2 * v := by rw [hK]; ring
    linarith
  calc n75_d_beta c e t n * ‖n75_d_I a b d t n - n75_d_L a b d t n‖ ≤
      Real.exp (n75_d_k c v / t + |e| / 2 * v) *
        (C / t * Real.exp (C₁ * v) * Real.exp ((n75_d_M a b v - P) / t)) :=
        mul_le_mul hb hTn (norm_nonneg _) (Real.exp_pos _).le
    _ = C / t * Real.exp (n75_d_k c v / t + |e| / 2 * v + C₁ * v +
          (n75_d_M a b v - P) / t) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]; ring
    _ ≤ C / t * Real.exp (-((P - Q) / t) + K₂ + -v) := by gcongr
    _ = _ := by
        rw [show -((P - Q) / t) + K₂ + -v = -((P - Q) / t) + (K₂ - n * t) by rw [hv]; ring,
          Real.exp_add, n75_d_exp_lin]
        ring

/-! ### Theorem 176 -/

lemma n75_d_den_ne (b v : ℝ) : (1 + 2 * (Real.exp (-(b * v)) : ℂ)) ≠ 0 := by
  have : (1 + 2 * (Real.exp (-(b * v)) : ℂ)) = ((1 + 2 * Real.exp (-(b * v)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [this]
  exact_mod_cast (by positivity : (0 : ℝ) < 1 + 2 * Real.exp (-(b * v))).ne'

set_option maxHeartbeats 2000000 in
-- one long estimate in a single proof
/-- Theorem 176 without the logarithm: the summability and `f/ψ → 1/(1 + 2y_c^b)`. -/
lemma n75_d_thm176_ratio (a b c d e vc : ℝ) (ha : 1 ≤ a) (hD : 0 < a * c - b ^ 2) (hvc0 : 0 < vc)
    (hvc : c * vc = Real.log (1 + Real.exp (-vc)))
    (hyp : Real.log 2 ^ 2 * (a + c - 2 * b) / (2 * (a * c - b ^ 2)) < π ^ 2 / (2 * a + 1)) :
    (∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (fun n : ℕ ↦ (n75_d_beta c e t n : ℂ) * n75_d_I a b d t n) ∧
      Summable (fun n : ℕ ↦ n75_d_beta c e t n) ∧ 0 < n75_d_psi c e t) ∧
    Tendsto (fun t ↦ n75_d_f176 a b c d e t / (n75_d_psi c e t : ℂ)) (𝓝[>] 0)
      (𝓝 (1 / (1 + 2 * (Real.exp (-(b * vc)) : ℂ)))) := by
  have ha0 : 0 < a := by linarith
  have hc : 0 < c := by nlinarith [sq_nonneg b]
  have hvc' : c * vc = n60c_h vc := hvc
  obtain ⟨Aψ, c₁, hAψ, hc₁, hψ⟩ := n75_d_psi_bounds (e := e) hc hvc0 hvc'
  have hk0 := n75_d_k_vc_nonneg hc hvc0 hvc'
  set kv := n75_d_k c vc with hkv
  set Ls : ℂ := 1 / (1 + 2 * (Real.exp (-(b * vc)) : ℂ)) with hLsdef
  have hψpos : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 < n75_d_psi c e t := fun t ht ht1 ↦
    lt_of_lt_of_le (mul_pos hc₁ (Real.exp_pos _)) (hψ t ht ht1).2.1
  -- the part with `T_n`
  obtain ⟨AT, hAT, hTpt⟩ := n75_d_T176_pt a b c d e ha hD
  set δ := π ^ 2 / (2 * a + 1) - Real.log 2 ^ 2 * (a + c - 2 * b) / (2 * (a * c - b ^ 2))
    with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hTs : ∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (fun n : ℕ ↦ (n75_d_beta c e t n : ℂ) * (n75_d_I a b d t n - n75_d_L a b d t n)) :=
    fun t ht ht1 ↦ Summable.of_norm_bounded (((n75_d_geom ht ht1).1).mul_left _) (hTpt t ht ht1)
  have hTb : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖∑' n : ℕ, (n75_d_beta c e t n : ℂ) *
      (n75_d_I a b d t n - n75_d_L a b d t n)‖ ≤ 2 * AT / t ^ 2 * Real.exp (-(δ / t)) := by
    intro t ht ht1
    obtain ⟨hg, hg2⟩ := n75_d_geom ht ht1
    refine (norm_tsum_le_tsum_norm (hTs t ht ht1).norm).trans ?_
    refine ((hTs t ht ht1).norm.tsum_le_tsum (hTpt t ht ht1) (hg.mul_left _)).trans ?_
    rw [tsum_mul_left]
    calc AT / t * Real.exp (-(δ / t)) * ∑' n : ℕ, Real.exp (-t) ^ n ≤
        AT / t * Real.exp (-(δ / t)) * (2 / t) := by gcongr
      _ = _ := by field_simp
  -- the part with `L_n`: summability
  obtain ⟨CL, hCL, hL⟩ := n75_d_L_bound b d ha
  obtain ⟨AL, hAL, hbL⟩ := n75_d_beta_summable_bound (e := e) hc hvc0 hvc' (|e| / 2 + |b| / 2)
    (by linarith [abs_nonneg b])
  have hLpt : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ n : ℕ,
      n75_d_beta c e t n * (CL * Real.exp (|b| / 2 * (n * t))) ≤
        CL * (AL * Real.exp (kv / t) * Real.exp (-t) ^ n) := by
    intro t ht ht1 n
    have := hbL t ht ht1 n
    rw [show |e| / 2 + |b| / 2 - |e| / 2 = |b| / 2 by ring] at this
    nlinarith
  have hLn : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ n : ℕ,
      ‖n75_d_L a b d t n‖ ≤ CL * Real.exp (|b| / 2 * (n * t)) := by
    intro t ht ht1 n
    refine (hL t ht ht1 n).trans ?_
    gcongr
    have : 0 ≤ (n : ℝ) * t := by positivity
    nlinarith [le_abs_self b]
  have hLs : ∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (fun n : ℕ ↦ (n75_d_beta c e t n : ℂ) * n75_d_L a b d t n) := by
    intro t ht ht1
    refine Summable.of_norm_bounded ((((n75_d_geom ht ht1).1).mul_left
      (AL * Real.exp (kv / t))).mul_left CL) fun n ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (n75_d_beta_pos c e t n).le]
    exact (mul_le_mul_of_nonneg_left (hLn t ht ht1 n) (n75_d_beta_pos c e t n).le).trans
      (hLpt t ht ht1 n)
  have hsplit : ∀ t n, (n75_d_beta c e t n : ℂ) * n75_d_I a b d t n =
      (n75_d_beta c e t n : ℂ) * n75_d_L a b d t n +
        (n75_d_beta c e t n : ℂ) * (n75_d_I a b d t n - n75_d_L a b d t n) := fun _ _ ↦ by ring
  have hfs : ∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (fun n : ℕ ↦ (n75_d_beta c e t n : ℂ) * n75_d_I a b d t n) := fun t ht ht1 ↦ by
    simpa only [← hsplit t] using (hLs t ht ht1).add (hTs t ht ht1)
  refine ⟨fun t ht ht1 ↦ ⟨hfs t ht ht1, (hψ t ht ht1).1, hψpos t ht ht1⟩, ?_⟩
  -- `f/ψ → L*`
  have hratio : Tendsto (fun t ↦ n75_d_f176 a b c d e t / (n75_d_psi c e t : ℂ)) (𝓝[>] 0)
      (𝓝 Ls) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro η hη
    -- continuity of `r` at `v_c`
    have hrc : ContinuousAt (fun v : ℝ ↦ 1 / (1 + 2 * (Real.exp (-(b * v)) : ℂ))) vc := by
      exact ContinuousAt.div continuousAt_const (by fun_prop) (n75_d_den_ne b vc)
    obtain ⟨ε₀, hε₀, hr⟩ := Metric.continuousAt_iff.1 hrc (η / 4) (by positivity)
    set ε := min (ε₀ / 2) 1 with hε
    have hε0 : 0 < ε := lt_min (by positivity) one_pos
    have hεε : ε < ε₀ := (min_le_left _ _).trans_lt (by linarith)
    obtain ⟨t₁, ht₁, hU⟩ := n75_d_L_unif b d ha (vc + 1) (by linarith) (η / 4) (by positivity)
    -- the far part
    have hLsn : ‖Ls‖ ≤ 1 := by
      rw [hLsdef, norm_div, norm_one]
      have h1 : 1 ≤ ‖1 + 2 * (Real.exp (-(b * vc)) : ℂ)‖ := by
        have : (1 + 2 * (Real.exp (-(b * vc)) : ℂ)) = ((1 + 2 * Real.exp (-(b * vc)) : ℝ) : ℂ) := by
          push_cast; ring
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith [Real.exp_pos (-(b * vc))]
      exact div_le_one_of_le₀ h1 (by positivity)
    obtain ⟨K₃, hK₃⟩ := n75_d_quad_lin (lam := c / 4) (by positivity) (|e| / 2 + |b| / 2) vc
    set CF := (CL + 1) * Real.exp K₃ with hCF
    have hfar : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ n : ℕ, ε ≤ |n * t - vc| →
        n75_d_beta c e t n * ‖n75_d_L a b d t n - Ls‖ ≤
          CF * Real.exp ((kv - c * ε ^ 2 / 4) / t) * Real.exp (-t) ^ n := by
      intro t ht ht1 n hn
      have hv : 0 ≤ (n : ℝ) * t := by positivity
      have h1 : ‖n75_d_L a b d t n - Ls‖ ≤ (CL + 1) * Real.exp (|b| / 2 * (n * t)) := by
        have h2 : 1 ≤ Real.exp (|b| / 2 * (n * t)) := Real.one_le_exp (by positivity)
        calc _ ≤ ‖n75_d_L a b d t n‖ + ‖Ls‖ := norm_sub_le _ _
          _ ≤ CL * Real.exp (|b| / 2 * (n * t)) + Real.exp (|b| / 2 * (n * t)) := by
              linarith [hLn t ht ht1 n]
          _ = _ := by ring
      have hb := n75_d_beta_gauss hc hvc0 hvc' ht n (|e| / 2) le_rfl
      have hsq : ε ^ 2 ≤ (n * t - vc) ^ 2 := by
        rw [← sq_abs (n * t - vc)]; exact pow_le_pow_left₀ hε0.le hn 2
      have hex : |e| / 2 * (n * t) - c / 2 * (n * t - vc) ^ 2 / t + |b| / 2 * (n * t) ≤
          -(c * ε ^ 2 / 4 / t) + (K₃ - n * t) := by
        have h3 := hK₃ t ht ht1 (n * t)
        have h4 : c / 2 * (n * t - vc) ^ 2 / t =
            c / 4 * (n * t - vc) ^ 2 / t + c / 4 * (n * t - vc) ^ 2 / t := by ring
        have h5 : c * ε ^ 2 / 4 / t ≤ c / 4 * (n * t - vc) ^ 2 / t :=
          div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hsq hc.le]) ht.le
        have h6 : (|e| / 2 + |b| / 2) * (n * t) = |e| / 2 * (n * t) + |b| / 2 * (n * t) := by
          ring
        linarith
      calc n75_d_beta c e t n * ‖n75_d_L a b d t n - Ls‖ ≤
          Real.exp (kv / t) * Real.exp (|e| / 2 * (n * t) - c / 2 * (n * t - vc) ^ 2 / t) *
            ((CL + 1) * Real.exp (|b| / 2 * (n * t))) :=
            mul_le_mul hb h1 (norm_nonneg _) (by positivity)
        _ = (CL + 1) * Real.exp (kv / t) * Real.exp (|e| / 2 * (n * t) -
              c / 2 * (n * t - vc) ^ 2 / t + |b| / 2 * (n * t)) := by
            rw [Real.exp_add]; ring
        _ ≤ (CL + 1) * Real.exp (kv / t) * Real.exp (-(c * ε ^ 2 / 4 / t) + (K₃ - n * t)) := by
            gcongr
        _ = _ := by
            rw [Real.exp_add, n75_d_exp_lin, hCF,
              show (kv - c * ε ^ 2 / 4) / t = kv / t + -(c * ε ^ 2 / 4 / t) by ring, Real.exp_add]
            ring
    -- the near part
    have hnear : ∀ t : ℝ, 0 < t → t ≤ min 1 t₁ → ∀ n : ℕ, |n * t - vc| < ε →
        ‖n75_d_L a b d t n - Ls‖ ≤ η / 2 := by
      intro t ht htt n hn
      have hnt : (n : ℝ) * t ≤ vc + 1 := by
        have := (abs_lt.1 hn).2
        linarith [min_le_right (ε₀ / 2) 1]
      have h1 := hU t ht (htt.trans (min_le_right _ _)) n hnt
      have h2 : dist (1 / (1 + 2 * (Real.exp (-(b * (n * t))) : ℂ))) Ls < η / 4 :=
        hr (by rw [Real.dist_eq]; exact hn.trans hεε)
      rw [dist_eq_norm] at h2
      calc _ ≤ ‖n75_d_L a b d t n - 1 / (1 + 2 * (Real.exp (-(b * (n * t))) : ℂ))‖ +
            ‖1 / (1 + 2 * (Real.exp (-(b * (n * t))) : ℂ)) - Ls‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ η / 4 + η / 4 := add_le_add h1 h2.le
        _ = η / 2 := by ring
    -- all `n`
    have hall : ∀ t : ℝ, 0 < t → t ≤ min 1 t₁ → ∀ n : ℕ,
        ‖(n75_d_beta c e t n : ℂ) * (n75_d_L a b d t n - Ls)‖ ≤
          η / 2 * n75_d_beta c e t n + CF * Real.exp ((kv - c * ε ^ 2 / 4) / t) *
            Real.exp (-t) ^ n := by
      intro t ht htt n
      have ht1 : t ≤ 1 := htt.trans (min_le_left _ _)
      have hβ := n75_d_beta_pos c e t n
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le]
      have hF : 0 ≤ CF * Real.exp ((kv - c * ε ^ 2 / 4) / t) * Real.exp (-t) ^ n := by positivity
      rcases lt_or_ge |n * t - vc| ε with h | h
      · have := hnear t ht htt n h
        nlinarith
      · have := hfar t ht ht1 n h
        nlinarith
    -- the limits of the error terms
    have hlimF : Tendsto (fun t : ℝ ↦ 2 * CF / c₁ * t / t ^ 2 *
        Real.exp (-(c * ε ^ 2 / 4 / t))) (𝓝[>] 0) (𝓝 0) := by
      have h := (n75_d_tendsto_exp_div (2 * CF / c₁) (δ := c * ε ^ 2 / 4) (by positivity)).mul
        (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ))))
      rw [zero_mul] at h
      refine h.congr' ?_
      filter_upwards with t
      simp only [id]; ring
    have hlimT := n75_d_tendsto_exp_div (2 * AT / c₁) hδ0
    obtain ⟨s₁, hs₁, hs₁'⟩ := Metric.mem_nhdsWithin_iff.1
      ((hlimF.eventually (gt_mem_nhds (show (0 : ℝ) < η / 4 by positivity))).and
        (hlimT.eventually (gt_mem_nhds (show (0 : ℝ) < η / 8 by positivity))))
    refine ⟨min s₁ (min 1 t₁), lt_min hs₁ (lt_min one_pos ht₁), fun t ht hdt ↦ ?_⟩
    have ht0 : 0 < t := ht
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0] at hdt
    have htt : t ≤ min 1 t₁ := (hdt.trans_le (min_le_right _ _)).le
    have ht1 : t ≤ 1 := htt.trans (min_le_left _ _)
    have hmem : t ∈ Metric.ball (0 : ℝ) s₁ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
      exact hdt.trans_le (min_le_left _ _)
    have hball := hs₁' ⟨hmem, ht⟩
    obtain ⟨hF1, hT1⟩ := hball
    obtain ⟨hsψ, hψlo, -⟩ := hψ t ht0 ht1
    have hψ0 := hψpos t ht0 ht1
    have hekv : 1 ≤ Real.exp (kv / t) := Real.one_le_exp (div_nonneg hk0 ht0.le)
    -- `f − L*ψ = Σ β_n (L_n − L*) + Σ β_n T_n`
    have hsL : Summable (fun n : ℕ ↦ (n75_d_beta c e t n : ℂ) * (n75_d_L a b d t n - Ls)) := by
      have : Summable (fun n : ℕ ↦ (n75_d_beta c e t n : ℂ) * Ls) :=
        (Complex.summable_ofReal.2 hsψ).mul_right Ls
      simpa only [mul_sub] using (hLs t ht0 ht1).sub this
    have hψc : ((n75_d_psi c e t : ℝ) : ℂ) = ∑' n : ℕ, (n75_d_beta c e t n : ℂ) := by
      rw [n75_d_psi, Complex.ofReal_tsum]
    have hdec : n75_d_f176 a b c d e t - Ls * (n75_d_psi c e t : ℂ) =
        (∑' n : ℕ, (n75_d_beta c e t n : ℂ) * (n75_d_L a b d t n - Ls)) +
          ∑' n : ℕ, (n75_d_beta c e t n : ℂ) * (n75_d_I a b d t n - n75_d_L a b d t n) := by
      rw [hψc, ← tsum_mul_left, n75_d_f176, ← (hfs t ht0 ht1).tsum_sub
        ((Complex.summable_ofReal.2 hsψ).mul_left Ls), ← hsL.tsum_add (hTs t ht0 ht1)]
      exact tsum_congr fun n ↦ by ring
    -- the bound for the `L` part
    obtain ⟨hg, hg2⟩ := n75_d_geom ht0 ht1
    have hLpart : ‖∑' n : ℕ, (n75_d_beta c e t n : ℂ) * (n75_d_L a b d t n - Ls)‖ ≤
        η / 2 * n75_d_psi c e t + CF * Real.exp ((kv - c * ε ^ 2 / 4) / t) * (2 / t) := by
      have hsb : Summable (fun n : ℕ ↦ η / 2 * n75_d_beta c e t n +
          CF * Real.exp ((kv - c * ε ^ 2 / 4) / t) * Real.exp (-t) ^ n) :=
        (hsψ.mul_left _).add (hg.mul_left _)
      refine (norm_tsum_le_tsum_norm hsL.norm).trans ?_
      refine (hsL.norm.tsum_le_tsum (hall t ht0 htt) hsb).trans ?_
      rw [(hsψ.mul_left _).tsum_add (hg.mul_left _), tsum_mul_left, tsum_mul_left, n75_d_psi]
      gcongr
    have hTpart := hTb t ht0 ht1
    -- divide by `ψ ≥ c₁ e^{k/t}`
    have hψlo' : c₁ * Real.exp (kv / t) ≤ n75_d_psi c e t := hψlo
    have hFψ : CF * Real.exp ((kv - c * ε ^ 2 / 4) / t) * (2 / t) ≤
        η / 4 * n75_d_psi c e t := by
      have e1 : CF * Real.exp ((kv - c * ε ^ 2 / 4) / t) * (2 / t) =
          c₁ * Real.exp (kv / t) * (2 * CF / c₁ * t / t ^ 2 * Real.exp (-(c * ε ^ 2 / 4 / t))) := by
        rw [show (kv - c * ε ^ 2 / 4) / t = kv / t + -(c * ε ^ 2 / 4 / t) by ring, Real.exp_add]
        field_simp
      rw [e1]
      calc _ ≤ c₁ * Real.exp (kv / t) * (η / 4) := by gcongr
        _ ≤ n75_d_psi c e t * (η / 4) := by gcongr
        _ = _ := by ring
    have hTψ : 2 * AT / t ^ 2 * Real.exp (-(δ / t)) ≤ η / 8 * n75_d_psi c e t := by
      have e1 : 2 * AT / t ^ 2 * Real.exp (-(δ / t)) =
          c₁ * (2 * AT / c₁ / t ^ 2 * Real.exp (-(δ / t))) := by field_simp
      rw [e1]
      calc _ ≤ c₁ * (η / 8) := by gcongr
        _ ≤ c₁ * Real.exp (kv / t) * (η / 8) := by
            gcongr; exact le_mul_of_one_le_right hc₁.le hekv
        _ ≤ n75_d_psi c e t * (η / 8) := by gcongr
        _ = _ := by ring
    rw [dist_eq_norm]
    have hψne : (n75_d_psi c e t : ℂ) ≠ 0 := by exact_mod_cast hψ0.ne'
    have e2 : n75_d_f176 a b c d e t / (n75_d_psi c e t : ℂ) - Ls =
        (n75_d_f176 a b c d e t - Ls * (n75_d_psi c e t : ℂ)) / (n75_d_psi c e t : ℂ) := by
      field_simp
    rw [e2, norm_div, Complex.norm_real, Real.norm_of_nonneg hψ0.le, hdec,
      div_lt_iff₀ hψ0]
    calc _ ≤ ‖∑' n : ℕ, (n75_d_beta c e t n : ℂ) * (n75_d_L a b d t n - Ls)‖ +
          ‖∑' n : ℕ, (n75_d_beta c e t n : ℂ) * (n75_d_I a b d t n - n75_d_L a b d t n)‖ :=
          norm_add_le _ _
      _ ≤ η / 2 * n75_d_psi c e t + η / 4 * n75_d_psi c e t + η / 8 * n75_d_psi c e t := by
          linarith
      _ < η * n75_d_psi c e t := by nlinarith
  exact hratio

/-- From `c₁e^{k/t} ≤ ψ ≤ (A/t)e^{k/t}` and `f/ψ → L ≠ 0`: `t·log|f| → k`. -/
lemma n75_d_log_limit {f : ℝ → ℂ} {ψ : ℝ → ℝ} {Ls : ℂ} {A c₁ k : ℝ} (hA : 0 < A) (hc₁ : 0 < c₁)
    (hLs0 : Ls ≠ 0)
    (hψ : ∀ t : ℝ, 0 < t → t ≤ 1 → c₁ * Real.exp (k / t) ≤ ψ t ∧ ψ t ≤ A / t * Real.exp (k / t))
    (hratio : Tendsto (fun t ↦ f t / (ψ t : ℂ)) (𝓝[>] 0) (𝓝 Ls)) :
    Tendsto (fun t ↦ t * Real.log ‖f t‖) (𝓝[>] 0) (𝓝 k) := by
  have hψpos : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 < ψ t := fun t ht ht1 ↦
    lt_of_lt_of_le (mul_pos hc₁ (Real.exp_pos _)) (hψ t ht ht1).1
  have hLs : 0 < ‖Ls‖ := norm_pos_iff.2 hLs0
  have hlogr : Tendsto (fun t ↦ t * Real.log ‖f t / (ψ t : ℂ)‖) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ Real.log ‖f t / (ψ t : ℂ)‖) (𝓝[>] 0) (𝓝 (Real.log ‖Ls‖)) :=
      ((Real.continuousAt_log hLs.ne').tendsto.comp
        ((continuous_norm.tendsto Ls).comp hratio))
    have h2 := (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).mul h1
    simpa using h2
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlogψ : Tendsto (fun t ↦ t * Real.log (ψ t)) (𝓝[>] 0) (𝓝 k) := by
    have hlo : Tendsto (fun t : ℝ ↦ t * Real.log c₁ + k) (𝓝[>] 0) (𝓝 k) := by
      simpa using (hid.mul_const (Real.log c₁)).add_const k
    have hhi : Tendsto (fun t : ℝ ↦ t * Real.log A - t * Real.log t + k) (𝓝[>] 0) (𝓝 k) := by
      have h1 := hid.mul_const (Real.log A)
      have h2 : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
        have := Real.continuous_mul_log.tendsto 0
        simp only [zero_mul] at this
        exact tendsto_nhdsWithin_of_tendsto_nhds this
      simpa using (h1.sub h2).add_const k
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with t ht
      have h := (hψ t ht.1 ht.2.le).1
      have h1 := Real.log_le_log (mul_pos hc₁ (Real.exp_pos _)) h
      rw [Real.log_mul hc₁.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
      have : t * (Real.log c₁ + k / t) = t * Real.log c₁ + k := by field_simp [ht.1.ne']
      nlinarith [ht.1]
    · filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with t ht
      have h := (hψ t ht.1 ht.2.le).2
      have h1 := Real.log_le_log (hψpos t ht.1 ht.2.le) h
      rw [Real.log_mul (div_pos hA ht.1).ne' (Real.exp_pos _).ne', Real.log_exp,
        Real.log_div hA.ne' ht.1.ne'] at h1
      have : t * (Real.log A - Real.log t + k / t) = t * Real.log A - t * Real.log t + k := by
        field_simp [ht.1.ne']
      nlinarith [ht.1]
  have hsum := hlogψ.add hlogr
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1),
    hratio.eventually (Metric.ball_mem_nhds Ls hLs)] with t ht hr
  have hψ0 := hψpos t ht.1 ht.2.le
  have hne : f t / (ψ t : ℂ) ≠ 0 := by
    intro h
    rw [h, dist_zero_left] at hr
    exact lt_irrefl _ hr
  have e1 : ‖f t‖ = ψ t * ‖f t / (ψ t : ℂ)‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hψ0.le, mul_div_cancel₀ _ hψ0.ne']
  rw [e1, Real.log_mul hψ0.ne' (norm_ne_zero_iff.2 hne)]
  ring

/-- **Theorem 176** of v176: if `log²2·(a + c − 2b)/(2(ac − b²)) < π²/(2a + 1)`, then
`f/ψ^{(c,e)} → 1/(1 + 2y_c^b)` and `t·log|f| → k_c(v_c)`.

Scope: `q = e^{−t}`, real `a ≥ 1`, `b, c, d, e` with `ac − b² > 0`; `f = Σ_n β_n I_n`
(`n75_d_f176`) with `β_n = q^{(cn²+en)/2}(−q)_n`, `I_n` as in Theorem 175, `ψ = Σ_n β_n`;
`y_c = e^{−v_c}` with `c·v_c = log(1 + e^{−v_c})` (equivalent to `y_c^c(1 + y_c) = 1`,
`n75_d_vc_iff`), `k_c(v) = −cv²/2 + B(v)`. Hypotheses that differ: the double sum is summed over
`m` first; the bounds the text quotes from Theorem 169 of v174 are proved here. Not formalised:
nothing.
[formalises: v176 Theorem 176] -/
theorem n75_d_thm176 (a b c d e vc : ℝ) (ha : 1 ≤ a) (hD : 0 < a * c - b ^ 2) (hvc0 : 0 < vc)
    (hvc : c * vc = Real.log (1 + Real.exp (-vc)))
    (hyp : Real.log 2 ^ 2 * (a + c - 2 * b) / (2 * (a * c - b ^ 2)) < π ^ 2 / (2 * a + 1)) :
    (∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (fun n : ℕ ↦ (n75_d_beta c e t n : ℂ) * n75_d_I a b d t n) ∧
      Summable (fun n : ℕ ↦ n75_d_beta c e t n) ∧ 0 < n75_d_psi c e t) ∧
    Tendsto (fun t ↦ n75_d_f176 a b c d e t / (n75_d_psi c e t : ℂ)) (𝓝[>] 0)
      (𝓝 (1 / (1 + 2 * (Real.exp (-(b * vc)) : ℂ)))) ∧
    Tendsto (fun t ↦ t * Real.log ‖n75_d_f176 a b c d e t‖) (𝓝[>] 0) (𝓝 (n75_d_k c vc)) := by
  have hc : 0 < c := by nlinarith [sq_nonneg b]
  obtain ⟨Aψ, c₁, hAψ, hc₁, hψ⟩ :=
    n75_d_psi_bounds (e := e) hc hvc0 (show c * vc = n60c_h vc from hvc)
  obtain ⟨h1, h2⟩ := n75_d_thm176_ratio a b c d e vc ha hD hvc0 hvc hyp
  exact ⟨h1, h2, n75_d_log_limit hAψ hc₁ (one_div_ne_zero (n75_d_den_ne b vc))
    (fun t ht ht1 ↦ (hψ t ht ht1).2) h2⟩

end MockTheta.N75
