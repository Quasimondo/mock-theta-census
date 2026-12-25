module

public import MockTheta.N15T244
import Mathlib.Tactic

/-!
# v231 Observation M96 (b) at `α = 0`: `c₁ = 11/60` exactly

At `m = 1`, `z = 1` (`α = 0`), `F = ψ₁` and the leading term of v231 Theorem 241 is
`𝔏(t) = (1 + w)w^{1/2}(π/(t(1 + 2w)))^{1/2}e^{π²/(60t)}`, `w = φ⁻¹ = (√5 − 1)/2`. The modular
transformation of v233 Theorem 244 (`N15.n15_asymp_full` at `h = 0`, `m = 1`, `γ = S`) gives
`ψ₁(e^{−t}) = q^{−11/60}E(t)ϱ(S)₁₁ + O(1)` with `|E(t)| = (π/t)^{1/2}e^{π²/(60t)}`, and
`|ϱ(S)₁₁| = (2/√5)sin(2π/5)` (`N15.n15_table`) `= (1 + w)w^{1/2}(1 + 2w)^{−1/2}`. Since `ψ₁(e^{−t})`
is positive, `ψ₁(e^{−t}) = e^{11t/60}𝔏(t) + O(1)`, so

  `ψ₁(e^{−t})/𝔏(t) = e^{11t/60} + O(t^{1/2}e^{−π²/(60t)})`,  `F/𝔏 − 1 = (11/60)t + O(t²)`

(`n77_rr_m96_b`). In fact all coefficients of the expansion in `t` are those of `e^{11t/60}`.
-/

@[expose] public section

open Complex Finset Filter Topology Matrix ModularGroup
open scoped QTheory Real MatrixGroups

noncomputable section

namespace MockTheta.N77

open MockTheta.N6 MockTheta.N15 QSeries.Analytic QSeries.Modular

/-- `w = φ⁻¹ = (√5 − 1)/2`. -/
def n77_rr_w : ℝ := (√5 - 1) / 2

/-- The leading term `𝔏(t) = (1 + w)w^{1/2}(π/(t(1 + 2w)))^{1/2}e^{π²/(60t)}` at `m = 1`,
`z = 1`. -/
def n77_rr_L (t : ℝ) : ℝ :=
  (1 + n77_rr_w) * √n77_rr_w * √(π / (t * (1 + 2 * n77_rr_w))) * Real.exp (π ^ 2 / (60 * t))

lemma n77_rr_s5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)

lemma n77_rr_s5_gt : 2 < √5 := by
  rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma n77_rr_w_pos : 0 < n77_rr_w := by unfold n77_rr_w; linarith [n77_rr_s5_gt]

/-- `(2/√5)sin(2π/5) = (1 + w)w^{1/2}(1 + 2w)^{−1/2}`, multiplied by `√(π/t)`. -/
lemma n77_rr_const {t : ℝ} (ht : 0 < t) :
    √(π / (1 * t)) * (2 / √5 * Real.sin (2 * π / 5)) =
      (1 + n77_rr_w) * √n77_rr_w * √(π / (t * (1 + 2 * n77_rr_w))) := by
  have hw := n77_rr_w_pos
  have h5 := n77_rr_s5
  have h5g := n77_rr_s5_gt
  have hsin : 0 < Real.sin (2 * π / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have h12 : 1 + 2 * n77_rr_w = √5 := by unfold n77_rr_w; ring
  have hc : Real.cos (2 * π / 5) = (√5 - 1) / 4 := by
    rw [show 2 * π / 5 = 2 * (π / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
    linear_combination (1 / 8 : ℝ) * h5
  have hs2 : Real.sin (2 * π / 5) ^ 2 = (5 + √5) / 8 := by
    rw [Real.sin_sq, hc]; linear_combination (-(1 / 16) : ℝ) * h5
  have h1w : 0 < 1 + 2 * n77_rr_w := by linarith
  refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
  simp only [mul_pow, div_pow]
  rw [Real.sq_sqrt (div_nonneg Real.pi_pos.le (by positivity)), Real.sq_sqrt hw.le,
    Real.sq_sqrt (div_nonneg Real.pi_pos.le (mul_pos ht h1w).le),
    Real.sq_sqrt (by norm_num), hs2, h12]
  unfold n77_rr_w
  have h50 : √5 ≠ 0 := by positivity
  have h52 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  field_simp
  linear_combination (-40 * √5 - 8) * h52

/-- `ψ₁(x)` is a nonnegative real number for `0 < x < 1`. -/
lemma n77_rr_psi1_real {x : ℝ} (hx : 0 < x) :
    n6_c101_psi1 (x : ℂ) = ((‖n6_c101_psi1 (x : ℂ)‖ : ℝ) : ℂ) := by
  have e : n6_c101_psi1 (x : ℂ) =
      ((∑' n : ℕ, x ^ (n * (n + 1) / 2) * qPochhammer (-x) x n : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    simp [qPochhammer]
  have hn : 0 ≤ ∑' n : ℕ, x ^ (n * (n + 1) / 2) * qPochhammer (-x) x n :=
    tsum_nonneg fun n ↦ mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦ by
      have : 0 ≤ x * x ^ i := by positivity
      linarith)
  rw [e, Complex.norm_real, Real.norm_of_nonneg hn]

/-- **v231 Observation M96 (b) at `α = 0`**: at `m = 1`, `z = 1` (`F = ψ₁`),
`F/𝔏 − 1 = (11/60)t + O(t²)` as `t → 0⁺`; more precisely
`|F/𝔏 − e^{11t/60}| ≤ Ct^{1/2}e^{−π²/(60t)}`, so every coefficient of the expansion in `t` is
that of `e^{11t/60}`.

Scope: `F(1; e^{−t}) = ψ₁(e^{−t})` is `N6.n6_c101_psi1`, `𝔏 = n77_rr_L` (the leading term of
v231 Theorem 241 at `m = 1`, `a = 0`). Not formalised: the numerical values of `c₁(α)` at
`α = 0.05, 0.09, 0.1` (complex, by Richardson extrapolation in the text).
[formalises: v231 Observation M96 (b at α = 0)] -/
theorem n77_rr_m96_b :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖n6_c101_psi1 (Real.exp (-t) : ℂ) / (n77_rr_L t : ℂ) - Real.exp (11 * t / 60)‖ ≤
        C * (√t * Real.exp (-(π ^ 2 / (60 * t)))) ∧
      ‖n6_c101_psi1 (Real.exp (-t) : ℂ) / (n77_rr_L t : ℂ) - 1 - 11 / 60 * t‖ ≤ C * t ^ 2 := by
  have hdet : ((1 : ℕ) : ℤ) * 1 + ((0 : ℕ) : ℤ) * 0 = 1 := by norm_num
  have hγ : ((S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![-((0 : ℕ) : ℤ), -1; ((1 : ℕ) : ℤ), -0] := by
    rw [coe_S]; simp
  obtain ⟨E, C, t₀, ht₀, hmt, hE, hb⟩ := n15_asymp_full (m := 1) (h := 0) odd_one hdet
    Even.zero hγ (ζ := cexp (2 * π * I * (((0 : ℕ) : ℂ) / ((1 : ℕ) : ℂ)))) rfl
  have hρ := ((n15_table hdet hγ).1 (Or.inl rfl)).1
  have hζ : cexp (2 * π * I * (((0 : ℕ) : ℂ) / ((1 : ℕ) : ℂ))) = 1 := by simp
  set K := (1 + n77_rr_w) * √n77_rr_w * √(π / (1 * (1 + 2 * n77_rr_w)))
  have hw := n77_rr_w_pos
  have hK : 0 < K := by positivity
  -- the error constant
  set C₁ := max C 0 / K with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨C₁ + 1 + 6 * (60 / π ^ 2) ^ 3 * C₁, min t₀ 1, lt_min ht₀ one_pos,
    fun t ht htt ↦ ?_⟩
  have ht1 : t ≤ 1 := htt.trans (min_le_right _ _)
  have htt₀ : t ≤ t₀ := htt.trans (min_le_left _ _)
  obtain ⟨-, hn1, -⟩ := hE t ht
  obtain ⟨-, hψ, -⟩ := hb t ht htt₀
  rw [hζ, one_mul] at hψ
  set A := qOf (-11 * (((0 : ℕ) : ℂ) / ((1 : ℕ) : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I) / 60) * E t *
    rrRho S 0 0
  set ψ := n6_c101_psi1 (Real.exp (-t) : ℂ)
  have hL : n77_rr_L t = √(π / (1 * t)) * (2 / √5 * Real.sin (2 * π / 5)) *
      Real.exp (π ^ 2 / (60 * t)) := by
    rw [n77_rr_const ht, n77_rr_L]
  have hLpos : 0 < n77_rr_L t := by
    rw [n77_rr_L]; have : 0 < 1 + 2 * n77_rr_w := by linarith
    positivity
  have hA : ‖A‖ = Real.exp (11 * t / 60) * n77_rr_L t := by
    simp only [A, norm_mul, hn1, hρ, hL]; push_cast; ring_nf
  -- `|ψ − |A|| ≤ C`
  have hψr : ψ = ((‖ψ‖ : ℝ) : ℂ) := n77_rr_psi1_real (Real.exp_pos (-t))
  have h1 : |‖ψ‖ - ‖A‖| ≤ max C 0 := (abs_norm_sub_norm_le ψ A).trans (hψ.trans (le_max_left _ _))
  have hdiv : ψ / (n77_rr_L t : ℂ) - Real.exp (11 * t / 60) =
      (((‖ψ‖ - ‖A‖) / n77_rr_L t : ℝ) : ℂ) := by
    have hL0 : (n77_rr_L t : ℂ) ≠ 0 := by exact_mod_cast hLpos.ne'
    nth_rewrite 1 [hψr]; rw [hA]; push_cast
    rw [sub_div, mul_div_cancel_right₀ _ hL0]
  -- `1/𝔏 = t^{1/2}e^{−π²/(60t)}/K`
  have hLt : n77_rr_L t = K * (√t)⁻¹ * Real.exp (π ^ 2 / (60 * t)) := by
    rw [n77_rr_L]
    have h3 : √(π / (t * (1 + 2 * n77_rr_w))) = √(π / (1 * (1 + 2 * n77_rr_w))) * (√t)⁻¹ := by
      have h1w : 0 < 1 + 2 * n77_rr_w := by linarith
      rw [show π / (t * (1 + 2 * n77_rr_w)) = π / (1 * (1 + 2 * n77_rr_w)) * t⁻¹ by
        field_simp, Real.sqrt_mul (by positivity), Real.sqrt_inv]
    rw [h3]; simp only [K]; ring
  have hmain : ‖ψ / (n77_rr_L t : ℂ) - Real.exp (11 * t / 60)‖ ≤
      C₁ * (√t * Real.exp (-(π ^ 2 / (60 * t)))) := by
    rw [hdiv, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hLpos,
      div_le_iff₀ hLpos, hLt]
    have hst : 0 < √t := Real.sqrt_pos.2 ht
    have he : Real.exp (-(π ^ 2 / (60 * t))) * Real.exp (π ^ 2 / (60 * t)) = 1 := by
      rw [← Real.exp_add]; simp
    calc |‖ψ‖ - ‖A‖| ≤ max C 0 := h1
      _ = C₁ * (√t * Real.exp (-(π ^ 2 / (60 * t)))) *
          (K * (√t)⁻¹ * Real.exp (π ^ 2 / (60 * t))) := by
        rw [show C₁ * (√t * Real.exp (-(π ^ 2 / (60 * t)))) *
            (K * (√t)⁻¹ * Real.exp (π ^ 2 / (60 * t))) = C₁ * K * (√t * (√t)⁻¹) *
            (Real.exp (-(π ^ 2 / (60 * t))) * Real.exp (π ^ 2 / (60 * t))) by ring, he,
          mul_inv_cancel₀ hst.ne', hC₁, div_mul_cancel₀ _ hK.ne']
        ring
  -- the exponentially small term is `O(t²)`
  have hsmall : √t * Real.exp (-(π ^ 2 / (60 * t))) ≤ 6 * (60 / π ^ 2) ^ 3 * t ^ 2 := by
    set a := π ^ 2 / (60 * t)
    have ha : 0 < a := by positivity
    have h3 : a ^ 3 / 6 ≤ Real.exp a := by
      have := Real.pow_div_factorial_le_exp a ha.le 3
      simpa [Nat.factorial] using this
    have hexp : Real.exp (-a) ≤ 6 / a ^ 3 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos a) (by positivity)]
      calc (6 / a ^ 3)⁻¹ = a ^ 3 / 6 := by field_simp
        _ ≤ _ := h3
    have hst : √t ≤ 1 := Real.sqrt_le_one.2 ht1
    have hst0 : 0 ≤ √t := Real.sqrt_nonneg t
    have : 6 / a ^ 3 = 6 * (60 / π ^ 2) ^ 3 * t ^ 3 := by
      simp only [a]; field_simp
    calc √t * Real.exp (-a) ≤ 1 * (6 / a ^ 3) :=
          mul_le_mul hst hexp (Real.exp_pos _).le zero_le_one
      _ = 6 * (60 / π ^ 2) ^ 3 * t ^ 3 := by rw [one_mul, this]
      _ ≤ 6 * (60 / π ^ 2) ^ 3 * t ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht1 (by norm_num)) (by positivity)
  have hC₁le : C₁ ≤ C₁ + 1 + 6 * (60 / π ^ 2) ^ 3 * C₁ := by
    have : 0 ≤ 6 * (60 / π ^ 2) ^ 3 * C₁ := by positivity
    linarith
  refine ⟨hmain.trans (mul_le_mul_of_nonneg_right hC₁le (by positivity)), ?_⟩
  have hx : |11 * t / 60| ≤ 1 := by rw [abs_of_pos (by positivity)]; linarith
  have hexp := Real.abs_exp_sub_one_sub_id_le hx
  have e2 : ψ / (n77_rr_L t : ℂ) - 1 - 11 / 60 * t =
      (ψ / (n77_rr_L t : ℂ) - Real.exp (11 * t / 60)) +
        (((Real.exp (11 * t / 60) - 1 - 11 * t / 60 : ℝ)) : ℂ) := by
    push_cast; ring
  rw [e2]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  have hq : (11 * t / 60) ^ 2 ≤ t ^ 2 := by nlinarith
  calc _ ≤ C₁ * (6 * (60 / π ^ 2) ^ 3 * t ^ 2) + t ^ 2 :=
        add_le_add (hmain.trans (mul_le_mul_of_nonneg_left hsmall hC₁0)) (hexp.trans hq)
    _ = (6 * (60 / π ^ 2) ^ 3 * C₁ + 1) * t ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end MockTheta.N77
