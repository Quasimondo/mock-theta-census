module

public import MockTheta.N75DT179
public import MockTheta.N75DT176
public import QSeries.Analytic.OddRootRadial
import Mathlib.Tactic

/-!
# v177 Theorem 180, part 1: the terms `β_n` at a root of unity of odd order

`ζ` a primitive root of unity of odd order `N`, `q = ζe^{−t}`, `τ = N²t`, `β_n = q^{E₂(n)}(−q)_n`
(`n75_d_beta180`). By Lemma P166 (a), `|β_n| = e^{k_c(V)/τ − ev/2 + O(1)}` with `v = nt`,
`V = Nv` (`n75_d_beta180_bd`); with `k_c(V) ≤ k_c(v_c) − c(V − v_c)²/2` this gives the Gaussian
bound `n75_d_beta180_gauss`. The part `Σ β_n T_n` is bounded as in Theorem 176
(`n75_d_T180_pt`). The blocks: `β_{Nk+j} = β_{Nk}·R_j(kτ, t)` (`n75_d_beta180_block`) with
`R_j(u, t) = ζ^{E₂(j)}e^{−cuj/N}e^{−tE₂(j)}(−qe^{−u/N}; q)_j` (`n75_d_R180`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.N60

/-- `β_n = q^{E₂(n)}(−q)_n` at `q = ζe^{−t}`. -/
def n75_d_beta180 (ζ : ℂ) (c e : ℤ) (t : ℝ) (n : ℕ) : ℂ :=
  (ζ * (Real.exp (-t) : ℂ)) ^ n75_d_E1 c e n *
    qPochhammer (-(ζ * (Real.exp (-t) : ℂ))) (ζ * (Real.exp (-t) : ℂ)) n

/-- `R_j(u, t) = ζ^{E₂(j)}·e^{−cuj/N}·e^{−tE₂(j)}·(−q·e^{−u/N}; q)_j`. -/
def n75_d_R180 (N : ℕ) (ζ : ℂ) (c e : ℤ) (j : ℕ) (u t : ℝ) : ℂ :=
  ζ ^ n75_d_E1 c e j * (Real.exp (-(c * u * j / N)) : ℂ) *
    (Real.exp (-(t * n75_d_E1 c e j)) : ℂ) *
    qPochhammer (-(ζ * (Real.exp (-t) : ℂ)) * (Real.exp (-(u / N)) : ℂ))
      (ζ * (Real.exp (-t) : ℂ)) j

/-! ### `|β_n|` from Lemma P166 (a) -/

/-- `∫₀^x log(1 + e^{−Ns}) ds = B(Nx)/N` for `x ≥ 0`. -/
lemma n75_d_int_h {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : 0 ≤ x) :
    ∫ s in (0 : ℝ)..x, Real.log (1 + Real.exp (-(N * s))) = n60c_B (N * x) / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
    (f := fun s ↦ n60c_B (N * s) / N) (f' := fun s ↦ Real.log (1 + Real.exp (-(N * s))))
    ?_ ?_ ?_
  · rw [h]; simp [n60c_B_zero]
  · refine ContinuousOn.div_const ?_ _
    refine n60c_continuousOn_B.comp (continuous_const.mul continuous_id).continuousOn ?_
    intro s hs
    simp only [mem_Ici]
    exact mul_nonneg hNr.le hs.1
  · intro s hs
    have h1 := (n60c_hasDerivAt_B (u := N * s) (by nlinarith [hs.1])).comp s
      ((hasDerivAt_id s).const_mul (N : ℝ))
    have h2 : HasDerivAt (fun s ↦ n60c_B (N * s) / N) (n60c_h (N * s) * (N * 1) / N) s :=
      h1.div_const _
    convert h2 using 1
    rw [n60c_h, mul_one, mul_div_assoc, div_self hNr.ne', mul_one]
  · refine Continuous.intervalIntegrable ?_ _ _
    exact (by fun_prop : Continuous fun s : ℝ ↦ 1 + Real.exp (-(N * s))).log
      fun s ↦ by positivity

/-- From Lemma P166 (a): `e^{−C}·e^{k_c(V)/τ − ev/2} ≤ |β_n| ≤ e^C·e^{k_c(V)/τ − ev/2}`. -/
lemma n75_d_beta180_bd {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {c e : ℤ}
    (hce : Even (c + e)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ n : ℕ,
      Real.exp (-C) * Real.exp (n75_d_k c (N * (n * t)) / (N ^ 2 * t) - e * (n * t) / 2) ≤
        ‖n75_d_beta180 ζ c e t n‖ ∧
      ‖n75_d_beta180 ζ c e t n‖ ≤
        Real.exp C * Real.exp (n75_d_k c (N * (n * t)) / (N ^ 2 * t) - e * (n * t) / 2) := by
  obtain ⟨C, hC, h⟩ := (MockTheta.N74.n74_b_lemmaP166 hN hζ).1
  obtain ⟨C', -, hP'⟩ := n75_d_poch179 hN hζ
  refine ⟨C, hC, fun t ht n ↦ ?_⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN.pos
  set P := qPochhammer (-(ζ * (Real.exp (-t) : ℂ))) (ζ * (Real.exp (-t) : ℂ)) n with hP
  have hPpos : 0 < ‖P‖ := (hP' t ht n).1
  have hcast : ((Real.exp (-t) : ℝ) : ℂ) = cexp (-(t : ℂ)) := by
    rw [Complex.ofReal_exp, Complex.ofReal_neg]
  have hlog := h t ht n
  rw [← hcast, ← hP, n75_d_int_h hN.pos (by positivity)] at hlog
  have e1 : 1 / (N * t) * (n60c_B (N * (n * t)) / N) = n60c_B (N * (n * t)) / (N ^ 2 * t) := by
    field_simp
  rw [e1] at hlog
  obtain ⟨hl1, hl2⟩ := abs_le.1 hlog
  have hq := n75_d_norm_qpow hN.pos hζ t (n75_d_E1 c e n)
  have h2 := n75_d_E1_two hce n
  have h2' : (2 : ℝ) * (n75_d_E1 c e n : ℝ) = c * (n : ℝ) ^ 2 + e * n := by exact_mod_cast h2
  have hqE : -(t * (n75_d_E1 c e n : ℝ)) = -(c * (N * (n * t)) ^ 2 / 2) / (N ^ 2 * t) -
      e * (n * t) / 2 := by
    have hE' : (n75_d_E1 c e n : ℝ) = (c * (n : ℝ) ^ 2 + e * n) / 2 := by linarith
    rw [hE']
    field_simp
    ring
  have hnorm : ‖n75_d_beta180 ζ c e t n‖ =
      Real.exp (-(c * (N * (n * t)) ^ 2 / 2) / (N ^ 2 * t) - e * (n * t) / 2) *
        Real.exp (Real.log ‖P‖) := by
    rw [n75_d_beta180, norm_mul, hq, hqE, ← hP, Real.exp_log hPpos]
  have hk : n75_d_k c (N * (n * t)) / (N ^ 2 * t) = -(c * (N * (n * t)) ^ 2 / 2) / (N ^ 2 * t) +
      n60c_B (N * (n * t)) / (N ^ 2 * t) := by
    rw [n75_d_k]; ring
  rw [hnorm, hk]
  constructor
  · rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  · rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)

/-- The Gaussian bound: `|β_n| ≤ e^C·e^{k_c(v_c)/τ}·e^{Kv − c(v − v_c/N)²/(2t)}`. -/
lemma n75_d_beta180_gauss {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {c e : ℤ}
    (hce : Even (c + e)) {vc : ℝ} (hvc0 : 0 < vc) (hvc : c * vc = n60c_h vc) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ n : ℕ, ‖n75_d_beta180 ζ c e t n‖ ≤
      Real.exp C * Real.exp (n75_d_k c vc / (N ^ 2 * t)) *
        Real.exp (|(e : ℝ)| / 2 * (n * t) - c / 2 * (n * t - vc / N) ^ 2 / t) := by
  obtain ⟨C, hC, h⟩ := n75_d_beta180_bd hN hζ hce
  refine ⟨C, hC, fun t ht n ↦ (h t ht n).2.trans ?_⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN.pos
  have hk := n75_d_k_le hvc0 hvc (v := N * (n * t)) (by positivity)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : n75_d_k c (N * (n * t)) / (N ^ 2 * t) ≤
      (n75_d_k c vc - c * (N * (n * t) - vc) ^ 2 / 2) / (N ^ 2 * t) :=
    div_le_div_of_nonneg_right hk (by positivity)
  have h2 : (n75_d_k c vc - c * (N * (n * t) - vc) ^ 2 / 2) / (N ^ 2 * t) =
      n75_d_k c vc / (N ^ 2 * t) - c / 2 * (n * t - vc / N) ^ 2 / t := by
    field_simp
  have h3 : -(e * (n * t) / 2) ≤ |(e : ℝ)| / 2 * (n * t) := by
    have := mul_le_mul_of_nonneg_right (neg_le_abs (e : ℝ)) (by positivity : (0 : ℝ) ≤ n * t)
    linarith
  linarith

/-- `Σ_n |β_n|·e^{K'v}` is at most `(A/t)·e^{k_c(v_c)/τ}`, termwise `A·e^{k_c(v_c)/τ}e^{−tn}`. -/
lemma n75_d_beta180_sum {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {c e : ℤ}
    (hc : 0 < c) (hce : Even (c + e)) {vc : ℝ} (hvc0 : 0 < vc) (hvc : c * vc = n60c_h vc)
    (K : ℝ) : ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ n : ℕ,
      ‖n75_d_beta180 ζ c e t n‖ * Real.exp (K * (n * t)) ≤
        A * Real.exp (n75_d_k c vc / (N ^ 2 * t)) * Real.exp (-t) ^ n := by
  obtain ⟨C, hC, hb⟩ := n75_d_beta180_gauss hN hζ hce hvc0 hvc
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  obtain ⟨K₂, hK₂⟩ := n75_d_quad_lin (lam := c / 2) (by positivity) (|(e : ℝ)| / 2 + K) (vc / N)
  refine ⟨Real.exp C * Real.exp K₂, by positivity, fun t ht ht1 n ↦ ?_⟩
  calc ‖n75_d_beta180 ζ c e t n‖ * Real.exp (K * (n * t)) ≤
      Real.exp C * Real.exp (n75_d_k c vc / (N ^ 2 * t)) *
        Real.exp (|(e : ℝ)| / 2 * (n * t) - c / 2 * (n * t - vc / N) ^ 2 / t) *
        Real.exp (K * (n * t)) :=
        mul_le_mul_of_nonneg_right (hb t ht n) (Real.exp_pos _).le
    _ = Real.exp C * Real.exp (n75_d_k c vc / (N ^ 2 * t)) *
        Real.exp ((|(e : ℝ)| / 2 + K) * (n * t) - c / 2 * (n * t - vc / N) ^ 2 / t) := by
        have : Real.exp (|(e : ℝ)| / 2 * (n * t) - c / 2 * (n * t - vc / N) ^ 2 / t) *
            Real.exp (K * (n * t)) =
            Real.exp ((|(e : ℝ)| / 2 + K) * (n * t) - c / 2 * (n * t - vc / N) ^ 2 / t) := by
          rw [← Real.exp_add]; ring_nf
        rw [mul_assoc (Real.exp C * Real.exp (n75_d_k c vc / (N ^ 2 * t))), this]
    _ ≤ Real.exp C * Real.exp (n75_d_k c vc / (N ^ 2 * t)) * Real.exp (K₂ - n * t) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hK₂ t ht ht1 _)) (by positivity)
    _ = _ := by rw [n75_d_exp_lin]; ring

end MockTheta.N75
