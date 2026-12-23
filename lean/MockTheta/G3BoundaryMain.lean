module

public import MockTheta.G3BoundaryAux
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# The main range of the boundary radial limit (v242 §3, Step 2)

An abstract form of Step 2 of the proof of Theorem 260. For `0 < T ≤ δ ≤ 1/64`, blocks
`s ≤ S` with `ST ≤ δ`, factors `P_r` with `P_r e^{(r+1/2)T} = 1 + T/2 + r²T² + κT + O(r³T³ + rT² + T²)`
and block values `F_s = F₀ + F₁ sT + O(s²T² + T)`, `G_s = −F₀ + G₁ sT + O(s²T² + T)`:
`Σ_{s≤S} (e^{−s²T} Π_s^{−1} F_s + Π_s G_s)` (`Π_s = Π_{r<s} P_r`) equals
`Σ_{s≤S} e^{−s²T/2}((F₁ + G₁) sT − 2F₀ ψ(s))`, `ψ(s) = sT/2 + s³T²/3 + κsT`, up to `O(T^{1/2})`.
-/

@[expose] public section

open Finset Complex Filter Topology

noncomputable section

namespace MockTheta.G3

/-- `L = K + 3`. -/
def g3_L (K : ℝ) : ℝ := K + 3

/-- The constant of the expansions of `Π(1 + aᵣ)` and its inverse. -/
def g3_CE (K : ℝ) : ℝ := 16 * g3_L K ^ 2 * Real.exp (16 * g3_L K ^ 2)

/-- The constant of one block. -/
def g3_CD (K : ℝ) : ℝ := 4 * K * g3_CE K + 10 * K * (1 + K)

section block

variable {T δ K : ℝ} {S : ℕ} {κ F₀ F₁ G₁ : ℂ} {P : ℕ → ℂ}

/-- One factor: `‖aᵣ‖ ≤ LT + 2(rT)²` and `‖aᵣ‖ ≤ 1/2`. -/
lemma g3_a_bound (hT : 0 < T) (hTδ : T ≤ δ) (hδ : δ ≤ 1 / 64) (hK : 0 ≤ K)
    (hKδ : K * δ ≤ 1 / 8) (hκ : ‖κ‖ ≤ K) {r : ℕ} (hr : r * T ≤ δ) {a : ℂ}
    (ha : ‖a - (((T / 2 + (r * T) ^ 2 : ℝ) : ℂ) + κ * (T : ℂ))‖ ≤
      K * ((r * T) ^ 3 + r * T * T + T ^ 2)) :
    ‖a‖ ≤ g3_L K * T + 2 * (r * T) ^ 2 ∧ ‖a‖ ≤ 1 / 2 := by
  have hy0 : 0 ≤ (r : ℝ) * T := by positivity
  have h1 : ‖((T / 2 + (r * T) ^ 2 : ℝ) : ℂ) + κ * (T : ℂ)‖ ≤ T / 2 + (r * T) ^ 2 + K * T := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_real, Real.norm_of_nonneg (by positivity), norm_mul, norm_real,
      Real.norm_of_nonneg hT.le]
    gcongr
  have h2 := norm_le_insert' a (((T / 2 + (r * T) ^ 2 : ℝ) : ℂ) + κ * (T : ℂ))
  have e1 : K * (r * T) ^ 3 ≤ (r * T) ^ 2 / 8 := by
    have : K * (r * T) ≤ 1 / 8 := (mul_le_mul_of_nonneg_left hr hK).trans hKδ
    have := mul_le_mul_of_nonneg_right this (sq_nonneg ((r : ℝ) * T))
    nlinarith
  have e2 : K * (r * T * T) ≤ T / 8 := by
    have : K * (r * T) ≤ 1 / 8 := (mul_le_mul_of_nonneg_left hr hK).trans hKδ
    nlinarith
  have e3 : K * T ^ 2 ≤ T / 8 := by
    have : K * T ≤ 1 / 8 := (mul_le_mul_of_nonneg_left hTδ hK).trans hKδ
    nlinarith
  have hb : ‖a‖ ≤ g3_L K * T + 2 * (r * T) ^ 2 := by
    unfold g3_L; nlinarith
  refine ⟨hb, hb.trans ?_⟩
  have : K * T ≤ 1 / 8 := (mul_le_mul_of_nonneg_left hTδ hK).trans hKδ
  have : (r * T) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hy0 hr 2
  unfold g3_L; nlinarith

/-- `Σ_{r<s} ‖aᵣ‖ ≤ L sT + s³T²`. -/
lemma g3_x_bound {L T : ℝ} (hL : 0 ≤ L) (hT : 0 < T) {s : ℕ} {a : ℕ → ℂ}
    (ha : ∀ r ∈ range s, ‖a r‖ ≤ L * T + 2 * (r * T) ^ 2) :
    ∑ r ∈ range s, ‖a r‖ ≤ L * (s * T) + s ^ 3 * T ^ 2 := by
  calc _ ≤ ∑ r ∈ range s, (L * T + 2 * T ^ 2 * (r : ℝ) ^ 2) := sum_le_sum fun r hr ↦ by
        have := ha r hr; nlinarith
    _ = L * (s * T) + 2 * T ^ 2 * (s ^ 3 / 3 - s ^ 2 / 2 + s / 6) := by
        rw [sum_add_distrib, ← mul_sum (range s) (fun r : ℕ ↦ (r : ℝ) ^ 2), g3_sum_sq]
        simp only [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ _ := by
        have hs : (s : ℝ) / 6 ≤ s ^ 2 / 2 := by
          rcases Nat.eq_zero_or_pos s with h | h
          · simp [h]
          · have : (1 : ℝ) ≤ s := by exact_mod_cast h
            nlinarith
        have : (0 : ℝ) ≤ T ^ 2 * s ^ 3 := by positivity
        nlinarith

/-- `2x ≤ 16L² + 3s²T/32` for `x ≤ L sT + s³T²`, `sT ≤ 1/64`, `T ≤ 1`. -/
lemma g3_two_x_le {L T x : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) {s : ℝ} (hs : 0 ≤ s)
    (hsT : s * T ≤ 1 / 64) (hx : x ≤ L * (s * T) + s ^ 3 * T ^ 2) :
    2 * x ≤ 16 * L ^ 2 + 3 * (s ^ 2 * T) / 32 := by
  have hu := Real.sqrt_pos.2 hT
  have hT2 : T = √T ^ 2 := (Real.sq_sqrt hT.le).symm
  have hu1 : √T ≤ 1 := Real.sqrt_le_one.2 hT1
  set u := √T
  set σ := s * u
  have h1 : L * (s * T) ≤ 8 * L ^ 2 + (s ^ 2 * T) / 32 := by
    have e : L * (s * T) = (L * σ) * u := by simp only [σ]; rw [hT2]; ring
    have e2 : s ^ 2 * T = σ ^ 2 := by simp only [σ]; rw [hT2]; ring
    rw [e, e2]
    have hσ : 0 ≤ σ := by positivity
    rcases le_total 0 L with hL | hL
    · have : L * σ * u ≤ L * σ := mul_le_of_le_one_right (by positivity) hu1
      nlinarith [sq_nonneg (σ / 4 - 4 * L)]
    · have : L * σ * u ≤ 0 := by
        have : L * σ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hL hσ
        nlinarith
      nlinarith [sq_nonneg L, sq_nonneg σ]
  have h2 : s ^ 3 * T ^ 2 ≤ (s ^ 2 * T) / 64 := by
    have : s ^ 3 * T ^ 2 = (s ^ 2 * T) * (s * T) := by ring
    rw [this]
    have : 0 ≤ s ^ 2 * T := by positivity
    nlinarith
  nlinarith

lemma g3_w_eq {T : ℝ} (hT : 0 ≤ T) (s : ℝ) :
    g3_w (s * √T) = 1 + s ^ 2 * T + (s ^ 2 * T) ^ 2 + (s ^ 2 * T) ^ 3 := by
  have h := Real.sq_sqrt hT
  unfold g3_w
  have e : (s * √T) ^ 2 = s ^ 2 * T := by rw [mul_pow, h]
  rw [show (s * √T) ^ 4 = ((s * √T) ^ 2) ^ 2 by ring,
    show (s * √T) ^ 6 = ((s * √T) ^ 2) ^ 3 by ring, e]

lemma g3_one_add_inv_sub {a : ℂ} (ha : ‖a‖ ≤ 1 / 2) :
    ‖(1 + a)⁻¹ - 1‖ ≤ 2 * ‖a‖ ∧ ‖((1 + a)⁻¹ - 1) + a‖ ≤ 2 * ‖a‖ ^ 2 := by
  have h1 : 1 / 2 ≤ ‖1 + a‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-a)
    rw [norm_one, norm_neg, sub_neg_eq_add] at this; linarith
  have h0 : 1 + a ≠ 0 := by rw [← norm_pos_iff]; linarith
  have e1 : (1 + a)⁻¹ - 1 = -a / (1 + a) := by field_simp; ring
  have e2 : ((1 + a)⁻¹ - 1) + a = a ^ 2 / (1 + a) := by field_simp; ring
  constructor
  · rw [e1, norm_div, norm_neg, div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg a]
  · rw [e2, norm_div, norm_pow, div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg a, sq_nonneg ‖a‖]

lemma g3_sum_c (T : ℝ) (κ : ℂ) (s : ℕ) :
    ∑ r ∈ range s, (((T / 2 + (r * T) ^ 2 : ℝ) : ℂ) + κ * (T : ℂ)) =
      (((s * T / 2 + T ^ 2 * ∑ r ∈ range s, (r : ℝ) ^ 2 : ℝ)) : ℂ) + κ * ((s * T : ℝ) : ℂ) := by
  rw [sum_add_distrib, ← ofReal_sum, sum_const, card_range, nsmul_eq_mul]
  congr 1
  · congr 1
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_sum]
    congr 1
    · ring
    · exact sum_congr rfl fun r _ ↦ by ring
  · push_cast; ring

/-- `Σ_{r<s} aᵣ − ψ(s)` is `O(T(1 + v + v² + v³))`, `v = s²T`. -/
lemma g3_psi_sum {T K : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (hK : 0 ≤ K) {κ : ℂ} {s : ℕ}
    {a : ℕ → ℂ}
    (ha : ∀ r ∈ range s, ‖a r - (((T / 2 + (r * T) ^ 2 : ℝ) : ℂ) + κ * (T : ℂ))‖ ≤
      K * ((r * T) ^ 3 + r * T * T + T ^ 2)) :
    ‖∑ r ∈ range s, a r -
      ((((s * T / 2 + s ^ 3 * T ^ 2 / 3 : ℝ)) : ℂ) + κ * ((s * T : ℝ) : ℂ))‖ ≤
        2 * (K + 1) * T * (1 + s ^ 2 * T + (s ^ 2 * T) ^ 2 + (s ^ 2 * T) ^ 3) := by
  have e : ∑ r ∈ range s, a r -
      ((((s * T / 2 + s ^ 3 * T ^ 2 / 3 : ℝ)) : ℂ) + κ * ((s * T : ℝ) : ℂ)) =
      ∑ r ∈ range s, (a r - (((T / 2 + (r * T) ^ 2 : ℝ) : ℂ) + κ * (T : ℂ))) +
        ((T ^ 2 * (∑ r ∈ range s, (r : ℝ) ^ 2 - s ^ 3 / 3) : ℝ) : ℂ) := by
    rw [sum_sub_distrib, g3_sum_c]; push_cast; ring
  rw [e, g3_sum_sq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_real, Real.norm_eq_abs]
  have hs0 : (0 : ℝ) ≤ s := s.cast_nonneg
  have b1 : ‖∑ r ∈ range s, (a r - (((T / 2 + (r * T) ^ 2 : ℝ) : ℂ) + κ * (T : ℂ)))‖ ≤
      s * (K * ((s * T) ^ 3 + s * T * T + T ^ 2)) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum ha).trans ?_)
    calc _ ≤ ∑ _r ∈ range s, K * ((s * T) ^ 3 + s * T * T + T ^ 2) := sum_le_sum fun r hr ↦ by
          have : (r : ℝ) ≤ s := by exact_mod_cast (mem_range.1 hr).le
          gcongr
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have b2 : |T ^ 2 * (s ^ 3 / 3 - s ^ 2 / 2 + s / 6 - s ^ 3 / 3)| ≤ T ^ 2 * s ^ 2 / 2 +
      s * T ^ 2 / 6 := by
    rw [show T ^ 2 * ((s : ℝ) ^ 3 / 3 - s ^ 2 / 2 + s / 6 - s ^ 3 / 3) =
      -(T ^ 2 * s ^ 2 / 2) + s * T ^ 2 / 6 by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  set v := (s : ℝ) ^ 2 * T
  have hv : 0 ≤ v := by positivity
  have hsTv : (s : ℝ) * T ^ 2 ≤ T * (1 + v) := by
    have : (s : ℝ) * T ≤ 1 + v := by
      have : ((s : ℝ) * T) ^ 2 ≤ v := by
        rw [show ((s : ℝ) * T) ^ 2 = v * T by simp only [v]; ring]
        exact mul_le_of_le_one_right hv hT1
      nlinarith [sq_nonneg ((s : ℝ) * T - 1)]
    nlinarith
  have e1 : (s : ℝ) * (K * ((s * T) ^ 3 + s * T * T + T ^ 2)) =
      K * (T * v ^ 2 + T * v + s * T ^ 2) := by simp only [v]; ring
  have e2 : T ^ 2 * (s : ℝ) ^ 2 / 2 = T * v / 2 := by simp only [v]; ring
  rw [e1] at b1
  rw [e2] at b2
  have c1 : K * (T * v ^ 2 + T * v + s * T ^ 2) ≤ K * (T * (1 + 2 * v + v ^ 2)) := by
    gcongr; nlinarith
  have c2 : T * v / 2 + s * T ^ 2 / 6 ≤ T * (1 + 2 * v + v ^ 2) := by
    nlinarith [mul_nonneg hT.le hv, mul_nonneg hT.le (sq_nonneg v)]
  have c3 : 1 + 2 * v + v ^ 2 ≤ 2 * (1 + v + v ^ 2 + v ^ 3) := by
    nlinarith [pow_nonneg hv 3]
  have hKT : 0 ≤ K * T := by positivity
  calc _ ≤ K * (T * (1 + 2 * v + v ^ 2)) + T * (1 + 2 * v + v ^ 2) :=
        add_le_add (b1.trans c1) (b2.trans c2)
    _ = (K + 1) * T * (1 + 2 * v + v ^ 2) := by ring
    _ ≤ (K + 1) * T * (2 * (1 + v + v ^ 2 + v ^ 3)) := by gcongr
    _ = _ := by ring

lemma g3_fin1 {L T v X : ℝ} (hL : 3 ≤ L) (hT : 0 ≤ T) (hv : 0 ≤ v) (hX : 1 ≤ X) :
    T * (2 * L ^ 2 * v + 2 * v ^ 3) * X + 2 * L * T * (1 + v + v ^ 2 + v ^ 3) ≤
      16 * L ^ 2 * X * T * (1 + v + v ^ 2 + v ^ 3) := by
  have hTX : 0 ≤ T * X := by positivity
  have h1 : 2 * L * T * (1 + v + v ^ 2 + v ^ 3) ≤ T * X * (2 * L * (1 + v + v ^ 2 + v ^ 3)) := by
    have : 0 ≤ T * (2 * L * (1 + v + v ^ 2 + v ^ 3)) := by positivity
    nlinarith
  have h3 : 2 * L ^ 2 * v + 2 * v ^ 3 + 2 * L * (1 + v + v ^ 2 + v ^ 3) ≤
      16 * L ^ 2 * (1 + v + v ^ 2 + v ^ 3) := by
    have hv2 := sq_nonneg v
    have hv3 := pow_nonneg hv 3
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ L) (by linarith : (0 : ℝ) ≤ L))
      hv, mul_nonneg (by linarith : (0 : ℝ) ≤ L - 1) hv, mul_nonneg (by linarith : (0 : ℝ) ≤ L)
      hv2, mul_nonneg (by linarith : (0 : ℝ) ≤ L) hv3, mul_nonneg (by linarith : (0 : ℝ) ≤ L) hv]
  calc _ ≤ T * X * (2 * L ^ 2 * v + 2 * v ^ 3) + T * X * (2 * L * (1 + v + v ^ 2 + v ^ 3)) := by
        nlinarith
    _ = T * X * (2 * L ^ 2 * v + 2 * v ^ 3 + 2 * L * (1 + v + v ^ 2 + v ^ 3)) := by ring
    _ ≤ T * X * (16 * L ^ 2 * (1 + v + v ^ 2 + v ^ 3)) := mul_le_mul_of_nonneg_left h3 hTX
    _ = _ := by ring

lemma g3_fin2 {L T v X : ℝ} (hL : 3 ≤ L) (hT : 0 ≤ T) (hv : 0 ≤ v) (hX : 1 ≤ X) :
    4 * (T * (2 * L ^ 2 * v + 2 * v ^ 3)) * X +
      T * (4 * L ^ 2 * (1 + v) + 16 * (v ^ 2 + v ^ 3)) + 2 * L * T * (1 + v + v ^ 2 + v ^ 3) ≤
      16 * L ^ 2 * X * T * (1 + v + v ^ 2 + v ^ 3) := by
  have hTX : 0 ≤ T * X := by positivity
  set R := 4 * L ^ 2 * (1 + v) + 16 * (v ^ 2 + v ^ 3) + 2 * L * (1 + v + v ^ 2 + v ^ 3)
  have hR : 0 ≤ R := by positivity
  have h1 : T * (4 * L ^ 2 * (1 + v) + 16 * (v ^ 2 + v ^ 3)) +
      2 * L * T * (1 + v + v ^ 2 + v ^ 3) ≤ T * X * R := by
    have e : T * (4 * L ^ 2 * (1 + v) + 16 * (v ^ 2 + v ^ 3)) +
        2 * L * T * (1 + v + v ^ 2 + v ^ 3) = T * R := by simp only [R]; ring
    rw [e]; nlinarith [mul_nonneg hT hR]
  have h3 : 8 * L ^ 2 * v + 8 * v ^ 3 + R ≤ 16 * L ^ 2 * (1 + v + v ^ 2 + v ^ 3) := by
    have hv2 := sq_nonneg v
    have hv3 := pow_nonneg hv 3
    have hL0 : (0 : ℝ) ≤ L := by linarith
    simp only [R]
    nlinarith [mul_nonneg (mul_nonneg hL0 hL0) hv, mul_nonneg (by linarith : (0 : ℝ) ≤ L - 1) hv,
      mul_nonneg hL0 hv2, mul_nonneg hL0 hv3, mul_nonneg hL0 hv,
      mul_nonneg (mul_nonneg hL0 hL0) hv2, mul_nonneg (mul_nonneg hL0 hL0) hv3]
  calc _ ≤ T * X * (8 * L ^ 2 * v + 8 * v ^ 3) + T * X * R := by nlinarith
    _ = T * X * (8 * L ^ 2 * v + 8 * v ^ 3 + R) := by ring
    _ ≤ T * X * (16 * L ^ 2 * (1 + v + v ^ 2 + v ^ 3)) := mul_le_mul_of_nonneg_left h3 hTX
    _ = _ := by ring

/-- `Σ ‖aᵣ‖² ≤ T(4L²(1 + v) + 16(v² + v³))`. -/
lemma g3_sq_sum {L T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) {s : ℕ} {a : ℕ → ℂ}
    (ha : ∀ r ∈ range s, ‖a r‖ ≤ L * T + 2 * (r * T) ^ 2) :
    ∑ r ∈ range s, 2 * ‖a r‖ ^ 2 ≤
      T * (4 * L ^ 2 * (1 + s ^ 2 * T) + 16 * ((s ^ 2 * T) ^ 2 + (s ^ 2 * T) ^ 3)) := by
  set v := (s : ℝ) ^ 2 * T
  have hv : 0 ≤ v := by positivity
  have hs0 : (0 : ℝ) ≤ s := s.cast_nonneg
  have hsTv : (s : ℝ) * T ^ 2 ≤ T * (1 + v) := by
    have : (s : ℝ) * T ≤ 1 + v := by
      have : ((s : ℝ) * T) ^ 2 ≤ v := by
        rw [show ((s : ℝ) * T) ^ 2 = v * T by simp only [v]; ring]
        exact mul_le_of_le_one_right hv hT1
      nlinarith [sq_nonneg ((s : ℝ) * T - 1)]
    nlinarith
  calc _ ≤ ∑ _r ∈ range s, (4 * L ^ 2 * T ^ 2 + 16 * T ^ 4 * (s : ℝ) ^ 4) :=
        sum_le_sum fun r hr ↦ by
          have h := ha r hr
          have h0 := norm_nonneg (a r)
          have hr' : (r : ℝ) ≤ s := by exact_mod_cast (mem_range.1 hr).le
          have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
          have : ‖a r‖ ^ 2 ≤ (L * T + 2 * (r * T) ^ 2) ^ 2 := pow_le_pow_left₀ h0 h 2
          have : (r : ℝ) ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ hr0 hr' 4
          have e : (L * T + 2 * (r * T) ^ 2) ^ 2 ≤ 2 * L ^ 2 * T ^ 2 + 8 * T ^ 4 * r ^ 4 := by
            nlinarith [sq_nonneg (L * T - 2 * (r * T) ^ 2)]
          nlinarith [pow_pos hT 4]
    _ = 4 * L ^ 2 * (s * T ^ 2) + 16 * (v ^ 2 * (s * T ^ 2)) := by
        rw [sum_const, card_range, nsmul_eq_mul]; simp only [v]; ring
    _ ≤ 4 * L ^ 2 * (T * (1 + v)) + 16 * (v ^ 2 * (T * (1 + v))) := by gcongr
    _ = _ := by ring

/-- **The expansions of `Π(1 + aᵣ)` and of its inverse.** -/
theorem g3_E_bounds (hT : 0 < T) (hTδ : T ≤ δ) (hδ : δ ≤ 1 / 64) (hK : 0 ≤ K)
    (hKδ : K * δ ≤ 1 / 8) (hκ : ‖κ‖ ≤ K) {s : ℕ} (hs : s * T ≤ δ) {a : ℕ → ℂ}
    (ha : ∀ r ∈ range s, ‖a r - (((T / 2 + (r * T) ^ 2 : ℝ) : ℂ) + κ * (T : ℂ))‖ ≤
      K * ((r * T) ^ 3 + r * T * T + T ^ 2)) :
    ‖∏ r ∈ range s, (1 + a r) - 1 -
        ((((s * T / 2 + s ^ 3 * T ^ 2 / 3 : ℝ)) : ℂ) + κ * ((s * T : ℝ) : ℂ))‖ ≤
      g3_CE K * Real.exp (3 * (s ^ 2 * T) / 32) * T * g3_w (s * √T) ∧
    ‖(∏ r ∈ range s, (1 + a r))⁻¹ - 1 +
        ((((s * T / 2 + s ^ 3 * T ^ 2 / 3 : ℝ)) : ℂ) + κ * ((s * T : ℝ) : ℂ))‖ ≤
      g3_CE K * Real.exp (3 * (s ^ 2 * T) / 32) * T * g3_w (s * √T) := by
  have hL3 : 3 ≤ g3_L K := by simp only [g3_L]; linarith
  have hT1 : T ≤ 1 := by linarith
  have hs0 : (0 : ℝ) ≤ s := s.cast_nonneg
  have hsT1 : (s : ℝ) * T ≤ 1 := by linarith
  have hrT : ∀ r ∈ range s, (r : ℝ) * T ≤ δ := fun r hr ↦ by
    have : (r : ℝ) ≤ s := by exact_mod_cast (mem_range.1 hr).le
    exact (mul_le_mul_of_nonneg_right this hT.le).trans hs
  have hab := fun r (hr : r ∈ range s) ↦ g3_a_bound hT hTδ hδ hK hKδ hκ (hrT r hr) (ha r hr)
  have hx0 : 0 ≤ ∑ r ∈ range s, ‖a r‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hx := g3_x_bound (by linarith) hT (fun r hr ↦ (hab r hr).1)
  have hv0 : 0 ≤ (s : ℝ) ^ 2 * T := by positivity
  have h2x := g3_two_x_le hT hT1 hs0 (hs.trans hδ) hx
  rw [g3_w_eq hT.le]
  have hX1 : 1 ≤ Real.exp (16 * g3_L K ^ 2) * Real.exp (3 * (s ^ 2 * T) / 32) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
      (Real.one_le_exp (by positivity))
  have hexp2 : Real.exp (2 * ∑ r ∈ range s, ‖a r‖) ≤
      Real.exp (16 * g3_L K ^ 2) * Real.exp (3 * (s ^ 2 * T) / 32) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 h2x
  have hexp1 : Real.exp (∑ r ∈ range s, ‖a r‖) ≤
      Real.exp (16 * g3_L K ^ 2) * Real.exp (3 * (s ^ 2 * T) / 32) :=
    (Real.exp_le_exp.2 (by linarith)).trans hexp2
  have hx2 : (∑ r ∈ range s, ‖a r‖) ^ 2 ≤
      T * (2 * g3_L K ^ 2 * (s ^ 2 * T) + 2 * (s ^ 2 * T) ^ 3) := by
    have h1 : 0 ≤ g3_L K * (s * T) := by positivity
    have h2 : 0 ≤ (s : ℝ) ^ 3 * T ^ 2 := by positivity
    have := pow_le_pow_left₀ hx0 hx 2
    have e : T * (2 * g3_L K ^ 2 * (s ^ 2 * T) + 2 * (s ^ 2 * T) ^ 3) =
        2 * (g3_L K * (s * T)) ^ 2 + 2 * ((s : ℝ) ^ 3 * T ^ 2) ^ 2 := by ring
    rw [e]; nlinarith [sq_nonneg (g3_L K * (s * T) - s ^ 3 * T ^ 2)]
  have hsum := g3_psi_sum hT hT1 hK ha
  have hKL : 2 * (K + 1) * T * (1 + s ^ 2 * T + (s ^ 2 * T) ^ 2 + (s ^ 2 * T) ^ 3) ≤
      2 * g3_L K * T * (1 + s ^ 2 * T + (s ^ 2 * T) ^ 2 + (s ^ 2 * T) ^ 3) := by
    gcongr; simp only [g3_L]; linarith
  have hfin : g3_CE K * Real.exp (3 * (s ^ 2 * T) / 32) * T *
      (1 + s ^ 2 * T + (s ^ 2 * T) ^ 2 + (s ^ 2 * T) ^ 3) = 16 * g3_L K ^ 2 *
        (Real.exp (16 * g3_L K ^ 2) * Real.exp (3 * (s ^ 2 * T) / 32)) * T *
          (1 + s ^ 2 * T + (s ^ 2 * T) ^ 2 + (s ^ 2 * T) ^ 3) := by
    simp only [g3_CE]; ring
  rw [hfin]
  constructor
  · obtain ⟨p1, -⟩ := g3_prod_expand (range s) a
    have q1 := (g3_exp_sub_one_sub_le hx0).trans (mul_le_mul hx2 hexp1 (by positivity)
      (by positivity))
    calc _ = ‖(∏ r ∈ range s, (1 + a r) - 1 - ∑ r ∈ range s, a r) + (∑ r ∈ range s, a r -
          ((((s * T / 2 + s ^ 3 * T ^ 2 / 3 : ℝ)) : ℂ) + κ * ((s * T : ℝ) : ℂ)))‖ := by
          congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (p1.trans q1) (hsum.trans hKL))
      _ ≤ _ := g3_fin1 hL3 hT.le hv0 hX1
  · -- the inverse
    have ha' := fun r (hr : r ∈ range s) ↦ g3_one_add_inv_sub (hab r hr).2
    have hinv : (∏ r ∈ range s, (1 + a r))⁻¹ = ∏ r ∈ range s, (1 + ((1 + a r)⁻¹ - 1)) := by
      rw [← prod_inv_distrib]; exact prod_congr rfl fun r _ ↦ by ring
    rw [hinv]
    have hx'0 : 0 ≤ ∑ r ∈ range s, ‖(1 + a r)⁻¹ - 1‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
    have hx' : ∑ r ∈ range s, ‖(1 + a r)⁻¹ - 1‖ ≤ 2 * ∑ r ∈ range s, ‖a r‖ := by
      rw [mul_sum]; exact sum_le_sum fun r hr ↦ (ha' r hr).1
    obtain ⟨p1, -⟩ := g3_prod_expand (range s) (fun r ↦ (1 + a r)⁻¹ - 1)
    have q1 : Real.exp (∑ r ∈ range s, ‖(1 + a r)⁻¹ - 1‖) - 1 -
        ∑ r ∈ range s, ‖(1 + a r)⁻¹ - 1‖ ≤
        4 * (T * (2 * g3_L K ^ 2 * (s ^ 2 * T) + 2 * (s ^ 2 * T) ^ 3)) *
          (Real.exp (16 * g3_L K ^ 2) * Real.exp (3 * (s ^ 2 * T) / 32)) := by
      refine (g3_exp_sub_one_sub_le hx'0).trans ?_
      have h4 : (∑ r ∈ range s, ‖(1 + a r)⁻¹ - 1‖) ^ 2 ≤
          4 * (T * (2 * g3_L K ^ 2 * (s ^ 2 * T) + 2 * (s ^ 2 * T) ^ 3)) := by
        have := pow_le_pow_left₀ hx'0 hx' 2
        nlinarith
      exact mul_le_mul h4 ((Real.exp_le_exp.2 hx').trans hexp2) (Real.exp_pos _).le
        (by positivity)
    have hsq : ‖∑ r ∈ range s, ((1 + a r)⁻¹ - 1) + ∑ r ∈ range s, a r‖ ≤
        T * (4 * g3_L K ^ 2 * (1 + s ^ 2 * T) + 16 * ((s ^ 2 * T) ^ 2 + (s ^ 2 * T) ^ 3)) := by
      rw [← sum_add_distrib]
      refine (norm_sum_le _ _).trans ((sum_le_sum fun r hr ↦ (ha' r hr).2).trans ?_)
      exact g3_sq_sum hT hT1 fun r hr ↦ (hab r hr).1
    calc _ = ‖(∏ r ∈ range s, (1 + ((1 + a r)⁻¹ - 1)) - 1 - ∑ r ∈ range s, ((1 + a r)⁻¹ - 1)) +
          (∑ r ∈ range s, ((1 + a r)⁻¹ - 1) + ∑ r ∈ range s, a r) - (∑ r ∈ range s, a r -
          ((((s * T / 2 + s ^ 3 * T ^ 2 / 3 : ℝ)) : ℂ) + κ * ((s * T : ℝ) : ℂ)))‖ := by
          congr 1; ring
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add (p1.trans q1) hsq)) (hsum.trans hKL))
      _ ≤ _ := g3_fin2 hL3 hT.le hv0 hX1

lemma g3_sum_half (T : ℝ) (s : ℕ) : ∑ r ∈ range s, ((r : ℝ) + 1 / 2) * T = s ^ 2 * T / 2 := by
  induction s with
  | zero => simp
  | succ s ih => rw [sum_range_succ, ih]; push_cast; ring

lemma g3_prod_exp (T : ℝ) (s : ℕ) :
    ∏ r ∈ range s, ((Real.exp (-(((r : ℝ) + 1 / 2) * T)) : ℝ) : ℂ) =
      ((Real.exp (-(s ^ 2 * T / 2)) : ℝ) : ℂ) := by
  rw [← ofReal_prod, ← Real.exp_sum, sum_neg_distrib, g3_sum_half]

/-- The algebra of one block. -/
lemma g3_block_alg {E F G F₀ F₁ G₁ ψ y : ℂ} (hE : E ≠ 0) :
    E⁻¹ * F + E * G - (F₁ + G₁) * y + 2 * F₀ * ψ =
      (E⁻¹ - 1 + ψ) * F + (E - 1 - ψ) * G + (F - F₀ - F₁ * y) + (G + F₀ - G₁ * y) +
        ψ * ((G + F₀ - G₁ * y) - (F - F₀ - F₁ * y) + (G₁ - F₁) * y) := by
  ring

set_option maxHeartbeats 1000000 in
-- one long estimate
/-- **One block of the main range.** -/
theorem g3_block_est (hT : 0 < T) (hTδ : T ≤ δ) (hδ : δ ≤ 1 / 64) (hK : 0 ≤ K)
    (hKδ : K * δ ≤ 1 / 8) (hκ : ‖κ‖ ≤ K) (hF₀ : ‖F₀‖ ≤ K) (hF₁ : ‖F₁‖ ≤ K) (hG₁ : ‖G₁‖ ≤ K)
    {F G : ℕ → ℂ} {s : ℕ} (hs : s * T ≤ δ)
    (hP : ∀ r ∈ range s, ‖P r * ((Real.exp ((r + 1 / 2) * T) : ℝ) : ℂ) - 1 -
      (((T / 2 + (r * T) ^ 2 : ℝ) : ℂ) + κ * (T : ℂ))‖ ≤ K * ((r * T) ^ 3 + r * T * T + T ^ 2))
    (hF : ‖F s - F₀ - F₁ * ((s * T : ℝ) : ℂ)‖ ≤ K * ((s * T) ^ 2 + T))
    (hG : ‖G s + F₀ - G₁ * ((s * T : ℝ) : ℂ)‖ ≤ K * ((s * T) ^ 2 + T)) :
    ‖(((Real.exp (-(s ^ 2 * T)) : ℝ) : ℂ) * (∏ r ∈ range s, P r)⁻¹ * F s +
        (∏ r ∈ range s, P r) * G s) - ((Real.exp (-(s ^ 2 * T / 2)) : ℝ) : ℂ) *
        ((F₁ + G₁) * ((s * T : ℝ) : ℂ) - 2 * F₀ *
          ((((s * T / 2 + s ^ 3 * T ^ 2 / 3 : ℝ)) : ℂ) + κ * ((s * T : ℝ) : ℂ)))‖ ≤
      g3_CD K * T * (Real.exp (-(s ^ 2 * T / 4)) * g3_w (s * √T)) := by
  set a : ℕ → ℂ := fun r ↦ P r * ((Real.exp ((r + 1 / 2) * T) : ℝ) : ℂ) - 1
  have hPa : ∀ r, P r = (1 + a r) * ((Real.exp (-(((r : ℝ) + 1 / 2) * T)) : ℝ) : ℂ) := fun r ↦ by
    simp only [a]
    rw [add_sub_cancel, mul_assoc, ← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      ofReal_one, mul_one]
  have hprod : ∏ r ∈ range s, P r =
      ((Real.exp (-(s ^ 2 * T / 2)) : ℝ) : ℂ) * ∏ r ∈ range s, (1 + a r) := by
    rw [prod_congr rfl fun r _ ↦ hPa r, prod_mul_distrib, g3_prod_exp, mul_comm]
  have ha : ∀ r ∈ range s, ‖a r - (((T / 2 + (r * T) ^ 2 : ℝ) : ℂ) + κ * (T : ℂ))‖ ≤
      K * ((r * T) ^ 3 + r * T * T + T ^ 2) := fun r hr ↦ by
    simpa [a, sub_sub] using hP r hr
  obtain ⟨hE2, hE1⟩ := g3_E_bounds hT hTδ hδ hK hKδ hκ hs ha
  set E := ∏ r ∈ range s, (1 + a r)
  set ψ : ℂ := (((s * T / 2 + s ^ 3 * T ^ 2 / 3 : ℝ)) : ℂ) + κ * ((s * T : ℝ) : ℂ)
  set y : ℂ := ((s * T : ℝ) : ℂ)
  have hT1 : T ≤ 1 := by linarith
  have hs0 : (0 : ℝ) ≤ s := s.cast_nonneg
  have hy0 : (0 : ℝ) ≤ s * T := by positivity
  have hy1 : (s : ℝ) * T ≤ 1 / 64 := hs.trans hδ
  have hyn : ‖y‖ = s * T := by simp only [y]; rw [norm_real, Real.norm_of_nonneg hy0]
  -- `E ≠ 0`
  have hE0 : E ≠ 0 := by
    refine prod_ne_zero_iff.2 fun r hr ↦ ?_
    have hrT : (r : ℝ) * T ≤ δ := by
      have : (r : ℝ) ≤ s := by exact_mod_cast (mem_range.1 hr).le
      exact (mul_le_mul_of_nonneg_right this hT.le).trans hs
    have h := (g3_a_bound hT hTδ hδ hK hKδ hκ hrT (ha r hr)).2
    intro h0
    have : a r = -1 := by linear_combination h0
    rw [this, norm_neg, norm_one] at h; norm_num at h
  set e2 : ℂ := ((Real.exp (-(s ^ 2 * T / 2)) : ℝ) : ℂ)
  have he2 : e2 ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have he1 : ((Real.exp (-(s ^ 2 * T)) : ℝ) : ℂ) = e2 * e2 := by
    simp only [e2]; rw [← ofReal_mul, ← Real.exp_add]; ring_nf
  have hdiff : (((Real.exp (-(s ^ 2 * T)) : ℝ) : ℂ) * (∏ r ∈ range s, P r)⁻¹ * F s +
        (∏ r ∈ range s, P r) * G s) - e2 * ((F₁ + G₁) * y - 2 * F₀ * ψ) =
      e2 * (E⁻¹ * F s + E * G s - (F₁ + G₁) * y + 2 * F₀ * ψ) := by
    rw [hprod, he1]; field_simp; ring
  rw [hdiff, g3_block_alg hE0, norm_mul]
  have hW := g3_w_eq hT.le (s : ℝ)
  set W := g3_w (s * √T)
  set v := (s : ℝ) ^ 2 * T
  have hv0 : 0 ≤ v := by positivity
  have hW1 : 1 ≤ W := g3_w_ge_one _
  have hvW : 1 + 3 * v + 2 * v ^ 2 ≤ 3 * W := by rw [hW]; nlinarith [pow_nonneg hv0 3]
  have hyy : ((s : ℝ) * T) ^ 2 = v * T := by simp only [v]; ring
  set X := Real.exp (3 * v / 32)
  have hX1 : 1 ≤ X := Real.one_le_exp (by positivity)
  -- the pieces
  have hFn : ‖F s‖ ≤ 2 * K := by
    have h1 : ‖F s‖ ≤ ‖F₀‖ + ‖F₁‖ * ‖y‖ + ‖F s - F₀ - F₁ * y‖ := by
      have := norm_le_insert' (F s) (F₀ + F₁ * y)
      have h2 := norm_add_le F₀ (F₁ * y)
      rw [norm_mul] at h2
      calc ‖F s‖ ≤ ‖F₀ + F₁ * y‖ + ‖F s - (F₀ + F₁ * y)‖ := by linarith
        _ ≤ _ := by rw [show F s - (F₀ + F₁ * y) = F s - F₀ - F₁ * y by ring]; linarith
    rw [hyn] at h1
    have : ‖F₁‖ * (s * T) ≤ K * (1 / 64) := mul_le_mul hF₁ hy1 hy0 hK
    have : K * ((s * T) ^ 2 + T) ≤ K * (1 / 32) := by
      gcongr; nlinarith
    linarith
  have hGn : ‖G s‖ ≤ 2 * K := by
    have h1 : ‖G s‖ ≤ ‖G s + F₀ - G₁ * y‖ + ‖F₀‖ + ‖G₁‖ * ‖y‖ := by
      have := norm_le_insert' (G s) (G s + F₀ - G₁ * y)
      have h2 := norm_sub_le F₀ (G₁ * y)
      rw [norm_mul] at h2
      have e : G s - (G s + F₀ - G₁ * y) = -(F₀ - G₁ * y) := by ring
      rw [e, norm_neg] at this
      linarith
    rw [hyn] at h1
    have : ‖G₁‖ * (s * T) ≤ K * (1 / 64) := mul_le_mul hG₁ hy1 hy0 hK
    have : K * ((s * T) ^ 2 + T) ≤ K * (1 / 32) := by
      gcongr; nlinarith
    linarith
  have hψ : ‖ψ‖ ≤ (1 + K) * (1 + v) * (s * T) := by
    simp only [ψ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_real, Real.norm_of_nonneg (by positivity), norm_mul, hyn]
    have e : (s : ℝ) ^ 3 * T ^ 2 = v * (s * T) := by simp only [v]; ring
    rw [e]
    have : ‖κ‖ * (s * T) ≤ K * (s * T) := mul_le_mul_of_nonneg_right hκ hy0
    nlinarith [mul_nonneg hv0 hy0, mul_nonneg hK (mul_nonneg hv0 hy0)]
  have hQ : ‖(G s + F₀ - G₁ * y) - (F s - F₀ - F₁ * y) + (G₁ - F₁) * y‖ ≤
      2 * K * ((s * T) ^ 2 + T) + 2 * K * (s * T) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hyn]
    have := norm_sub_le (G s + F₀ - G₁ * y) (F s - F₀ - F₁ * y)
    have := norm_sub_le G₁ F₁
    have : ‖G₁ - F₁‖ * (s * T) ≤ 2 * K * (s * T) :=
      mul_le_mul_of_nonneg_right (by linarith) hy0
    linarith
  have hψQ : ‖ψ‖ * ‖(G s + F₀ - G₁ * y) - (F s - F₀ - F₁ * y) + (G₁ - F₁) * y‖ ≤
      6 * K * (1 + K) * T * W := by
    have hy1' : (s : ℝ) * T ≤ 1 := by linarith
    have h1 : (s * T) * (((s : ℝ) * T) ^ 2 + T + s * T) ≤ T * (2 * v + 1) := by
      have a1 : (s : ℝ) * T * (v * T) ≤ v * T :=
        mul_le_of_le_one_left (by positivity) hy1'
      have a2 : (s : ℝ) * T * T ≤ T := mul_le_of_le_one_left hT.le hy1'
      have e : (s * T) * (((s : ℝ) * T) ^ 2 + T + s * T) =
          (s : ℝ) * T * (v * T) + (s : ℝ) * T * T + ((s : ℝ) * T) ^ 2 := by rw [hyy]; ring
      rw [e, hyy]; linarith
    calc _ ≤ ((1 + K) * (1 + v) * (s * T)) * (2 * K * ((s * T) ^ 2 + T) + 2 * K * (s * T)) :=
          mul_le_mul hψ hQ (norm_nonneg _) (by positivity)
      _ = 2 * K * (1 + K) * (1 + v) * ((s * T) * (((s : ℝ) * T) ^ 2 + T + s * T)) := by ring
      _ ≤ 2 * K * (1 + K) * (1 + v) * (T * (2 * v + 1)) := by gcongr
      _ = 2 * K * (1 + K) * T * (1 + 3 * v + 2 * v ^ 2) := by ring
      _ ≤ 2 * K * (1 + K) * T * (3 * W) := by gcongr
      _ = _ := by ring
  have hφ : ‖F s - F₀ - F₁ * y‖ + ‖G s + F₀ - G₁ * y‖ ≤ 2 * K * T * W := by
    have : K * ((s * T) ^ 2 + T) ≤ K * T * W := by
      rw [hyy, hW]
      have : 0 ≤ K * T := by positivity
      nlinarith [sq_nonneg v, pow_nonneg hv0 3, mul_nonneg this (sq_nonneg v),
        mul_nonneg this (pow_nonneg hv0 3)]
    linarith
  have hε : ‖(E⁻¹ - 1 + ψ) * F s‖ + ‖(E - 1 - ψ) * G s‖ ≤ 4 * K * g3_CE K * X * T * W := by
    rw [norm_mul, norm_mul]
    have hCE0 : 0 ≤ g3_CE K := by unfold g3_CE; positivity
    have h0 : 0 ≤ g3_CE K * X * T * W :=
      mul_nonneg (mul_nonneg (mul_nonneg hCE0 (by linarith)) hT.le) (by linarith)
    have := mul_le_mul hE1 hFn (norm_nonneg _) h0
    have := mul_le_mul hE2 hGn (norm_nonneg _) h0
    have e : g3_CE K * X * T * W * (2 * K) + g3_CE K * X * T * W * (2 * K) =
      4 * K * g3_CE K * X * T * W := by ring
    linarith
  have hD : ‖(E⁻¹ - 1 + ψ) * F s + (E - 1 - ψ) * G s + (F s - F₀ - F₁ * y) +
      (G s + F₀ - G₁ * y) + ψ * ((G s + F₀ - G₁ * y) - (F s - F₀ - F₁ * y) + (G₁ - F₁) * y)‖ ≤
        g3_CD K * X * T * W := by
    have n1 := norm_add_le ((E⁻¹ - 1 + ψ) * F s + (E - 1 - ψ) * G s + (F s - F₀ - F₁ * y) +
      (G s + F₀ - G₁ * y)) (ψ * ((G s + F₀ - G₁ * y) - (F s - F₀ - F₁ * y) + (G₁ - F₁) * y))
    have n2 := norm_add_le ((E⁻¹ - 1 + ψ) * F s + (E - 1 - ψ) * G s + (F s - F₀ - F₁ * y))
      (G s + F₀ - G₁ * y)
    have n3 := norm_add_le ((E⁻¹ - 1 + ψ) * F s + (E - 1 - ψ) * G s) (F s - F₀ - F₁ * y)
    have n4 := norm_add_le ((E⁻¹ - 1 + ψ) * F s) ((E - 1 - ψ) * G s)
    rw [norm_mul ψ] at n1
    have hTW : 0 ≤ T * W := by positivity
    have hX' : 6 * K * (1 + K) * T * W + 2 * K * T * W ≤ 10 * K * (1 + K) * X * T * W := by
      have h1 : 6 * K * (1 + K) * T * W + 2 * K * T * W ≤ 10 * K * (1 + K) * (T * W) := by
        nlinarith [mul_nonneg hK hTW, mul_nonneg (mul_nonneg hK hK) hTW]
      have h2 : 10 * K * (1 + K) * (T * W) ≤ 10 * K * (1 + K) * X * (T * W) := by
        have : 0 ≤ 10 * K * (1 + K) * (T * W) := by positivity
        nlinarith
      nlinarith
    have e : g3_CD K * X * T * W = 4 * K * g3_CE K * X * T * W + 10 * K * (1 + K) * X * T * W :=
      by simp only [g3_CD]; ring
    linarith
  calc ‖e2‖ * _ ≤ Real.exp (-(v / 2)) * (g3_CD K * X * T * W) := by
        rw [show ‖e2‖ = Real.exp (-(v / 2)) by
          simp only [e2, v]; rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]]
        exact mul_le_mul_of_nonneg_left hD (Real.exp_pos _).le
    _ = g3_CD K * T * (Real.exp (-(v / 2) + 3 * v / 32) * W) := by
        simp only [X]; rw [Real.exp_add]; ring
    _ ≤ g3_CD K * T * (Real.exp (-(v / 4)) * W) := by
        have hCE0 : 0 ≤ g3_CE K := by unfold g3_CE; positivity
        have : 0 ≤ g3_CD K := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK) hCE0)
          (mul_nonneg (mul_nonneg (by norm_num) hK) (by linarith))
        gcongr; linarith
    _ = _ := by simp only [v]

/-- **The main range.** The blocks `s ≤ S` against the Gaussian model, up to
`4e^{64} C_D (T + T^{1/2})`. -/
theorem g3_main_range (hT : 0 < T) (hTδ : T ≤ δ) (hδ : δ ≤ 1 / 64) (hK : 0 ≤ K)
    (hKδ : K * δ ≤ 1 / 8) (hκ : ‖κ‖ ≤ K) (hF₀ : ‖F₀‖ ≤ K) (hF₁ : ‖F₁‖ ≤ K) (hG₁ : ‖G₁‖ ≤ K)
    {F G : ℕ → ℂ} (hS : S * T ≤ δ)
    (hP : ∀ r : ℕ, r < S → ‖P r * ((Real.exp ((r + 1 / 2) * T) : ℝ) : ℂ) - 1 -
      (((T / 2 + (r * T) ^ 2 : ℝ) : ℂ) + κ * (T : ℂ))‖ ≤ K * ((r * T) ^ 3 + r * T * T + T ^ 2))
    (hF : ∀ s : ℕ, s ≤ S → ‖F s - F₀ - F₁ * ((s * T : ℝ) : ℂ)‖ ≤ K * ((s * T) ^ 2 + T))
    (hG : ∀ s : ℕ, s ≤ S → ‖G s + F₀ - G₁ * ((s * T : ℝ) : ℂ)‖ ≤ K * ((s * T) ^ 2 + T)) :
    ‖∑ s ∈ range (S + 1), ((((Real.exp (-(s ^ 2 * T)) : ℝ) : ℂ) * (∏ r ∈ range s, P r)⁻¹ * F s +
        (∏ r ∈ range s, P r) * G s) - ((Real.exp (-(s ^ 2 * T / 2)) : ℝ) : ℂ) *
        ((F₁ + G₁) * ((s * T : ℝ) : ℂ) - 2 * F₀ *
          ((((s * T / 2 + s ^ 3 * T ^ 2 / 3 : ℝ)) : ℂ) + κ * ((s * T : ℝ) : ℂ))))‖ ≤
      4 * Real.exp 64 * g3_CD K * (T + √T) := by
  have hb : ∀ s ∈ range (S + 1), ‖(((Real.exp (-(s ^ 2 * T)) : ℝ) : ℂ) *
      (∏ r ∈ range s, P r)⁻¹ * F s + (∏ r ∈ range s, P r) * G s) -
      ((Real.exp (-(s ^ 2 * T / 2)) : ℝ) : ℂ) * ((F₁ + G₁) * ((s * T : ℝ) : ℂ) - 2 * F₀ *
        ((((s * T / 2 + s ^ 3 * T ^ 2 / 3 : ℝ)) : ℂ) + κ * ((s * T : ℝ) : ℂ)))‖ ≤
      g3_CD K * T * (Real.exp (-(s ^ 2 * T / 4)) * g3_w (s * √T)) := fun s hs ↦ by
    have hsS : s ≤ S := Nat.lt_succ_iff.1 (mem_range.1 hs)
    have hsT : (s : ℝ) * T ≤ δ :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hsS) hT.le).trans hS
    exact g3_block_est hT hTδ hδ hK hKδ hκ hF₀ hF₁ hG₁ hsT
      (fun r hr ↦ hP r (lt_of_lt_of_le (mem_range.1 hr) hsS)) (hF s hsS) (hG s hsS)
  have hCE0 : 0 ≤ g3_CE K := by unfold g3_CE; positivity
  have hCD : 0 ≤ g3_CD K := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK) hCE0)
    (mul_nonneg (mul_nonneg (by norm_num) hK) (by linarith))
  set c : ℕ → ℝ := fun s ↦ g3_CD K * T * (Real.exp (-(s ^ 2 * T / 4)) * g3_w (s * √T))
  have hc0 : ∀ s, 0 ≤ c s := fun s ↦ mul_nonneg (mul_nonneg hCD hT.le)
    (mul_nonneg (Real.exp_pos _).le (g3_w_pos _).le)
  obtain ⟨hcs, hcb⟩ := g3_gauss_err6 (K := g3_CD K) hT c fun s ↦ by
    rw [abs_of_nonneg (hc0 s)]
  have hu := Real.sqrt_pos.2 hT
  have hsT : T / √T = √T := by
    rw [div_eq_iff hu.ne']; exact (Real.mul_self_sqrt hT.le).symm
  calc _ ≤ ∑ s ∈ range (S + 1), c s := (norm_sum_le _ _).trans (sum_le_sum hb)
    _ ≤ ∑' s, c s := hcs.sum_le_tsum _ fun s _ ↦ hc0 s
    _ ≤ |∑' s, c s| := le_abs_self _
    _ ≤ _ := hcb
    _ = 4 * Real.exp 64 * g3_CD K * (T + T / √T) := by ring
    _ = _ := by rw [hsT]

end block

end MockTheta.G3
