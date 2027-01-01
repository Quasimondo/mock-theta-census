module

public import MockTheta.N21Defs
public import QSeries.Analytic.RecurrenceSum
import Mathlib.Tactic

/-!
# v12 Theorem B: the dual sums, from the three-term relation (B1)

Let `I : ℂ → ℂ` satisfy (B1), `I(u) = p⁻¹e^{2πiu/b}[I(u + 1/b) + p⁻¹I(u + 2/b)]`, where
`p = e(−1/(2x))`, `b² = x`. Then the sequences `I(u ± m/b)` satisfy the two recurrences of
`QSeries/Analytic/RecurrenceSum.lean`, and their alternating sums are, with `T = p·e^{2πiu/b}`
(the variable `t` of v12):

* `n21_B2_down_of_B1`: `Σ_{m≥0} (−1)ᵐ I(u + m/b) = I(u)·𝒢₀(T) − I(u + 1/b)·𝒢₁(T)`;
* `n21_B2_up_of_B1`: `Σ_{m≥1} (−1)ᵐ I(u − m/b) = I(u)·[𝒲(T/p²) − 1] − (T/p)·I(u + 1/b)·𝒲(T)`;
* `n21_B2_strip_of_B1`: `Σ_{m≥1} (−1)ᵐ I(u − m/b) = −I(u − 1/b)·𝒲(T) + p·T·I(u)·𝒲(p²T)`,

whenever the sum on the left converges absolutely. The function `I` is abstract here; in
`N21Z.lean` it is the state integral `n21_I x δ`.
-/

@[expose] public section

open Complex MockTheta.Z9 QSeries.Modular QSeries.Analytic
open scoped QTheory Real

noncomputable section

namespace MockTheta.N21

variable {x : ℂ}

lemma n21_p_eq (x : ℂ) : n21_p x = cexp (-(π * I / x)) := by
  rw [n21_p, qOf]; congr 1; ring

lemma n21_p_ne (x : ℂ) : n21_p x ≠ 0 := qOf_ne_zero _

lemma n21_im_dual (hx : 0 < x.im) : 0 < (-1 / x / 2).im := by
  have hx0 : x ≠ 0 := z9_ne_zero hx
  have : (-1 / x / 2).im = x.im / normSq x / 2 := by
    rw [show -1 / x / 2 = -(x⁻¹) / 2 by ring, Complex.div_im]
    simp [inv_im]
    ring
  rw [this]
  exact div_pos (div_pos hx (normSq_pos.2 hx0)) two_pos

lemma n21_p_norm_lt (hx : 0 < x.im) : ‖n21_p x‖ < 1 := norm_qOf_lt_one (n21_im_dual hx)

/-- `e^{2πi(u + j/b)/b} = e^{2πiu/b}·p^{−2j}`. -/
lemma n21_exp_add (hx : 0 < x.im) (u : ℂ) (j : ℕ) :
    cexp (2 * π * I * (u + j / z9_b x) / z9_b x) =
      cexp (2 * π * I * u / z9_b x) * (n21_p x ^ (2 * j))⁻¹ := by
  have hb := z9_b_ne_zero hx
  have hx0 := z9_ne_zero hx
  rw [n21_p_eq, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  have h2 : z9_b x * z9_b x = x := by rw [← sq, z9_b_sq hx]
  have : (j : ℂ) / z9_b x / z9_b x = j / x := by rw [div_div, h2]
  push_cast
  rw [mul_add, add_div, mul_div_assoc _ ((j : ℂ) / z9_b x), this]
  field_simp

/-- `e^{2πi(u − j/b)/b} = e^{2πiu/b}·p^{2j}`. -/
lemma n21_exp_sub (hx : 0 < x.im) (u : ℂ) (j : ℕ) :
    cexp (2 * π * I * (u - j / z9_b x) / z9_b x) =
      cexp (2 * π * I * u / z9_b x) * n21_p x ^ (2 * j) := by
  have hb := z9_b_ne_zero hx
  have hx0 := z9_ne_zero hx
  rw [n21_p_eq, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  have h2 : z9_b x * z9_b x = x := by rw [← sq, z9_b_sq hx]
  have : (j : ℂ) / z9_b x / z9_b x = j / x := by rw [div_div, h2]
  push_cast
  rw [mul_sub, sub_div, mul_div_assoc _ ((j : ℂ) / z9_b x), this]
  field_simp
  ring

/-- Absolute convergence of the series `𝒲` and of its companion with `p^{k(k−1)}`. -/
lemma n21_summable_W {p : ℂ} (hp : ‖p‖ < 1) (T : ℂ) :
    Summable (fun k : ℕ ↦ (-T) ^ k * p ^ (k ^ 2 + k) * (p; p ^ 2)_k) ∧
    Summable (fun k : ℕ ↦ (-T) ^ k * p ^ (k * (k - 1)) * (p; p ^ 2)_k) := by
  have h0 : 0 ≤ ‖p‖ := norm_nonneg p
  have hp2 : ‖p ^ 2‖ < 1 := by rw [norm_pow]; nlinarith
  have hC : ∀ k : ℕ, ‖(p; p ^ 2)_k‖ ≤ Real.exp (‖p‖ / (1 - ‖p ^ 2‖)) :=
    fun k ↦ norm_qPochhammer_le p hp2 k
  constructor
  · exact Summable.of_norm (summable_norm_pow_mul_pow_mul hp (-T) (e := fun k ↦ k ^ 2 + k)
      (fun k ↦ by
        rw [Nat.choose_two_right]
        exact (Nat.div_le_self _ _).trans
          ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (by nlinarith))) hC)
  · exact Summable.of_norm (summable_norm_pow_mul_pow_mul hp (-T) (e := fun k ↦ k * (k - 1))
      (fun k ↦ by rw [Nat.choose_two_right]; exact Nat.div_le_self _ _) hC)

/-- `𝒲(T/p²) = Σ_k (−T)ᵏ p^{k(k−1)} (p; p²)_k`. -/
lemma n21_W_div_sq {p : ℂ} (hp0 : p ≠ 0) (T : ℂ) :
    n21_W p (T / p ^ 2) = ∑' k : ℕ, (-T) ^ k * p ^ (k * (k - 1)) * (p; p ^ 2)_k := by
  rw [n21_W]
  refine tsum_congr fun k ↦ ?_
  have hexp : k ^ 2 + k = k * (k - 1) + 2 * k := by
    cases k with
    | zero => rfl
    | succ k => simp only [Nat.add_sub_cancel]; ring
  rw [hexp, pow_add, ← neg_div, div_pow]
  field_simp
  ring

section Abstract

variable {Iu : ℂ → ℂ}

/-- **(B2), downward sum**, for a function with (B1):
`Σ_{m≥0} (−1)ᵐ I(u + m/b) = I(u)·𝒢₀(T) − I(u + 1/b)·𝒢₁(T)`, `T = p·e^{2πiu/b}`. -/
theorem n21_B2_down_of_B1 (hx : 0 < x.im)
    (hB1 : ∀ u, Iu u = (n21_p x)⁻¹ * cexp (2 * π * I * u / z9_b x) *
      (Iu (u + 1 / z9_b x) + (n21_p x)⁻¹ * Iu (u + 2 / z9_b x)))
    (u : ℂ) (hs : Summable fun m : ℕ ↦ ‖Iu (u + m / z9_b x)‖) :
    ∑' m : ℕ, (-1) ^ m * Iu (u + m / z9_b x) =
      Iu u * n21_G0 (n21_p x) (n21_p x * cexp (2 * π * I * u / z9_b x)) -
      Iu (u + 1 / z9_b x) * n21_G1 (n21_p x) (n21_p x * cexp (2 * π * I * u / z9_b x)) := by
  have hp0 := n21_p_ne x
  set p := n21_p x with hp
  set E := cexp (2 * π * I * u / z9_b x) with hE
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hrec : ∀ j : ℕ, Iu (u + (j + 2 : ℕ) / z9_b x) =
      -(p * Iu (u + (j + 1 : ℕ) / z9_b x)) + (p * E)⁻¹ * p ^ (2 * j + 3) *
        Iu (u + j / z9_b x) := by
    intro j
    have h := hB1 (u + j / z9_b x)
    rw [n21_exp_add hx, ← hp, ← hE,
      show u + (j : ℂ) / z9_b x + 1 / z9_b x = u + ((j + 1 : ℕ) : ℂ) / z9_b x by
        push_cast; ring,
      show u + (j : ℂ) / z9_b x + 2 / z9_b x = u + ((j + 2 : ℕ) : ℂ) / z9_b x by
        push_cast; ring] at h
    rw [h]
    have hpj : p ^ (2 * j) ≠ 0 := pow_ne_zero _ hp0
    field_simp
    ring
  have key := tsum_alt_of_rec_down (n21_p_norm_lt hx) (b := fun j : ℕ ↦ Iu (u + j / z9_b x))
    hs hrec
  simp only [Nat.cast_zero, zero_div, add_zero, Nat.cast_one] at key
  rw [key, n21_G0, n21_G1]

/-- **(B2), upward sum**, for a function with (B1):
`Σ_{m≥1} (−1)ᵐ I(u − m/b) = I(u)·[𝒲(T/p²) − 1] − (T/p)·I(u + 1/b)·𝒲(T)`, `T = p·e^{2πiu/b}`. -/
theorem n21_B2_up_of_B1 (hx : 0 < x.im)
    (hB1 : ∀ u, Iu u = (n21_p x)⁻¹ * cexp (2 * π * I * u / z9_b x) *
      (Iu (u + 1 / z9_b x) + (n21_p x)⁻¹ * Iu (u + 2 / z9_b x)))
    (u : ℂ) (hs : Summable fun m : ℕ ↦ ‖Iu (u - (m + 1) / z9_b x)‖) :
    ∑' m : ℕ, (-1) ^ (m + 1) * Iu (u - (m + 1) / z9_b x) =
      Iu u * (n21_W (n21_p x) (n21_p x * cexp (2 * π * I * u / z9_b x) / n21_p x ^ 2) - 1) -
      n21_p x * cexp (2 * π * I * u / z9_b x) / n21_p x * Iu (u + 1 / z9_b x) *
        n21_W (n21_p x) (n21_p x * cexp (2 * π * I * u / z9_b x)) := by
  have hp0 := n21_p_ne x
  have hpn := n21_p_norm_lt hx
  set p := n21_p x with hp
  set E := cexp (2 * π * I * u / z9_b x) with hE
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  set c : ℕ → ℂ := fun m ↦ Iu (u - m / z9_b x) with hc
  have hcs : Summable fun m ↦ ‖c m‖ := by
    refine (summable_nat_add_iff 1).1 ?_
    simpa only [hc, Nat.cast_add, Nat.cast_one] using hs
  have hrec : ∀ m : ℕ, c (m + 2) = p * E * p ^ (2 * m + 1) * (c m + p * c (m + 1)) := by
    intro m
    have h := hB1 (u - (m + 2 : ℕ) / z9_b x)
    rw [n21_exp_sub hx, ← hp, ← hE,
      show u - ((m + 2 : ℕ) : ℂ) / z9_b x + 1 / z9_b x = u - ((m + 1 : ℕ) : ℂ) / z9_b x by
        push_cast; ring,
      show u - ((m + 2 : ℕ) : ℂ) / z9_b x + 2 / z9_b x = u - (m : ℂ) / z9_b x by
        push_cast; ring] at h
    simp only [hc]
    rw [h]
    field_simp
    ring
  have key := tsum_alt_of_rec_up hpn hcs hrec
  obtain ⟨hW1, hW2⟩ := n21_summable_W hpn (p * E)
  have hX : ∑' k : ℕ, (-(p * E)) ^ k * p ^ (k * (k - 1)) * (p; p ^ 2)_k *
      (1 + p * E * p ^ (2 * k)) = n21_W p (p * E / p ^ 2) + p * E * n21_W p (p * E) := by
    rw [n21_W_div_sq hp0, n21_W, ← tsum_mul_left, ← hW2.tsum_add (hW1.mul_left _)]
    refine tsum_congr fun k ↦ ?_
    have hexp : k ^ 2 + k = k * (k - 1) + 2 * k := by
      cases k with
      | zero => rfl
      | succ k => simp only [Nat.add_sub_cancel]; ring
    rw [hexp, pow_add]
    ring
  have hY : ∑' k : ℕ, (-(p * E)) ^ k * p ^ (k ^ 2 + k) * (p; p ^ 2)_k = n21_W p (p * E) := rfl
  rw [hX, hY] at key
  have hsplit := (Summable.of_norm (f := fun m : ℕ ↦ (-1) ^ m * c m) (by
    simpa using hcs)).sum_add_tsum_nat_add 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul] at hsplit
  have hc0 : c 0 = Iu u := by simp [hc]
  have hc1 : c 1 = p * E * (Iu u + p⁻¹ * Iu (u + 1 / z9_b x)) := by
    have h := hB1 (u - (1 : ℕ) / z9_b x)
    rw [n21_exp_sub hx, ← hp, ← hE,
      show u - ((1 : ℕ) : ℂ) / z9_b x + 1 / z9_b x = u by push_cast; ring,
      show u - ((1 : ℕ) : ℂ) / z9_b x + 2 / z9_b x = u + 1 / z9_b x by push_cast; ring] at h
    simp only [hc]
    rw [h]
    field_simp
  have hL : ∑' m : ℕ, (-1) ^ (m + 1) * Iu (u - (m + 1) / z9_b x) =
      ∑' m : ℕ, (-1) ^ (m + 1) * c (m + 1) := by
    refine tsum_congr fun m ↦ ?_
    simp only [hc, Nat.cast_add, Nat.cast_one]
  rw [hL]
  rw [hc0, hc1] at key
  rw [hc0] at hsplit
  have e1 : p * E / p = E := by field_simp
  have e2 : p * E * (Iu u + p⁻¹ * Iu (u + 1 / z9_b x)) =
      p * E * Iu u + E * Iu (u + 1 / z9_b x) := by field_simp
  rw [e2] at key
  rw [e1]
  linear_combination hsplit + key

/-- **(B2), strip form**, for a function with (B1):
`Σ_{m≥1} (−1)ᵐ I(u − m/b) = −I(u − 1/b)·𝒲(T) + p·T·I(u)·𝒲(p²T)`, `T = p·e^{2πiu/b}`. -/
theorem n21_B2_strip_of_B1 (hx : 0 < x.im)
    (hB1 : ∀ u, Iu u = (n21_p x)⁻¹ * cexp (2 * π * I * u / z9_b x) *
      (Iu (u + 1 / z9_b x) + (n21_p x)⁻¹ * Iu (u + 2 / z9_b x)))
    (u : ℂ) (hs : Summable fun m : ℕ ↦ ‖Iu (u - (m + 1) / z9_b x)‖) :
    ∑' m : ℕ, (-1) ^ (m + 1) * Iu (u - (m + 1) / z9_b x) =
      -(Iu (u - 1 / z9_b x) * n21_W (n21_p x) (n21_p x * cexp (2 * π * I * u / z9_b x))) +
      n21_p x * (n21_p x * cexp (2 * π * I * u / z9_b x)) * Iu u *
        n21_W (n21_p x) (n21_p x ^ 2 * (n21_p x * cexp (2 * π * I * u / z9_b x))) := by
  have hp0 := n21_p_ne x
  have hs' : Summable fun m : ℕ ↦ ‖Iu (u - 1 / z9_b x - (m + 1) / z9_b x)‖ := by
    have := (summable_nat_add_iff 1).2 hs
    refine this.congr fun m ↦ ?_
    congr 2
    push_cast
    ring
  have key := n21_B2_up_of_B1 hx hB1 (u - 1 / z9_b x) hs'
  have hsplit := (Summable.of_norm (f := fun m : ℕ ↦ (-1) ^ (m + 1) *
    Iu (u - (m + 1) / z9_b x)) (by simpa using hs)).sum_add_tsum_nat_add 1
  simp only [Finset.range_one, Finset.sum_singleton] at hsplit
  have hL : ∑' m : ℕ, (-1) ^ (m + 1 + 1) * Iu (u - ((m + 1 : ℕ) + 1) / z9_b x) =
      -∑' m : ℕ, (-1) ^ (m + 1) * Iu (u - 1 / z9_b x - (m + 1) / z9_b x) := by
    rw [← tsum_neg]
    refine tsum_congr fun m ↦ ?_
    rw [pow_succ (-1 : ℂ) (m + 1)]
    have : u - (((m + 1 : ℕ) : ℂ) + 1) / z9_b x = u - 1 / z9_b x - (m + 1) / z9_b x := by
      push_cast; ring
    rw [this]
    ring
  rw [hL, key] at hsplit
  have hexp := n21_exp_sub hx u 1
  simp only [Nat.cast_one, mul_one] at hexp
  rw [hexp] at hsplit
  rw [show u - 1 / z9_b x + 1 / z9_b x = u by ring] at hsplit
  rw [← hsplit]
  simp only [Nat.cast_zero, zero_add, pow_one]
  have e1 : n21_p x * (cexp (2 * π * I * u / z9_b x) * n21_p x ^ 2) / n21_p x ^ 2 =
      n21_p x * cexp (2 * π * I * u / z9_b x) := by field_simp
  have e2 : n21_p x * (cexp (2 * π * I * u / z9_b x) * n21_p x ^ 2) =
      n21_p x ^ 2 * (n21_p x * cexp (2 * π * I * u / z9_b x)) := by ring
  rw [e1, e2]
  field_simp
  ring

end Abstract

end MockTheta.N21
