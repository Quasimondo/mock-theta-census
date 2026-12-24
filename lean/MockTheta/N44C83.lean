module

public import MockTheta.Clausen
import Mathlib.Tactic

/-!
# v219 Corollary 83 (a): the main term of Folsom, Males, Rolen and Storzer is `F₄(n)`

`M(n) = (−1)^{⌊n/2⌋}n^{−1/2}e^{w}(γ⁺ + (−1)ⁿγ⁻)(cos w − (−1)ⁿ sin w)`, `w = √(Vn)/2`,
`γ⁺ = a₋/2`, `γ⁻ = a₊/2`, and
`F₄(n) = e^{w}/√(2n)·[a₊cos(w + π/4 − πn/2) + a₋cos(w + π/4 + πn/2)]` (v218),
`a_± = (3(2 ± √3))^{−1/4}`: `(−1)ⁿM(n) = F₄(n)`, by `n` modulo 4 and
`cos(w + π/4) = (cos w − sin w)/√2`, `sin(w + π/4) = (cos w + sin w)/√2`.
-/

@[expose] public section

open Real

noncomputable section

namespace MockTheta.N44

open MockTheta.V210

/-- `a_± = (3(2 ± √3))^{−1/4}`. -/
def n44_ap : ℝ := (3 * (2 + √3)) ^ (-(1 / 4) : ℝ)

def n44_am : ℝ := (3 * (2 - √3)) ^ (-(1 / 4) : ℝ)

/-- `w = √(Vn)/2`. -/
def n44_wn (n : ℕ) : ℝ := √(Vcl * n) / 2

/-- `F₄(n) = e^{w}/√(2n)·[a₊cos(w + π/4 − πn/2) + a₋cos(w + π/4 + πn/2)]` (v218). -/
def n44_F4 (n : ℕ) : ℝ :=
  exp (n44_wn n) / √(2 * n) * (n44_ap * cos (n44_wn n + π / 4 - π * n / 2) +
    n44_am * cos (n44_wn n + π / 4 + π * n / 2))

/-- The main term `M(n)` of Theorem 1.3 of Folsom, Males, Rolen and Storzer, as recorded in v47:
`(−1)^{⌊n/2⌋}n^{−1/2}e^{w}(γ⁺ + (−1)ⁿγ⁻)(cos w − (−1)ⁿ sin w)`, `γ⁺ = a₋/2`, `γ⁻ = a₊/2`. -/
def n44_M (n : ℕ) : ℝ :=
  (-1) ^ (n / 2) * (√n)⁻¹ * exp (n44_wn n) * (n44_am / 2 + (-1) ^ n * (n44_ap / 2)) *
    (cos (n44_wn n) - (-1) ^ n * sin (n44_wn n))

lemma n44_C83_aux (x p q : ℝ) (m r : ℕ) (hr : r < 4) :
    (-1 : ℝ) ^ (4 * m + r) * ((-1) ^ ((4 * m + r) / 2) * (q / 2 + (-1) ^ (4 * m + r) * (p / 2)) *
      (cos x - (-1) ^ (4 * m + r) * sin x)) =
    (p * cos (x + π / 4 - π * ((4 * m + r : ℕ) : ℝ) / 2) +
      q * cos (x + π / 4 + π * ((4 * m + r : ℕ) : ℝ) / 2)) / √2 := by
  have h1 : x + π / 4 - π * ((4 * m + r : ℕ) : ℝ) / 2 = (x + π / 4 - π * r / 2) - m * (2 * π) := by
    push_cast; ring
  have h2 : x + π / 4 + π * ((4 * m + r : ℕ) : ℝ) / 2 = (x + π / 4 + π * r / 2) + m * (2 * π) := by
    push_cast; ring
  have h3 : (4 * m + r) / 2 = 2 * m + r / 2 := by omega
  have h4 : (-1 : ℝ) ^ (4 * m + r) = (-1) ^ r := by
    rw [pow_add, pow_mul]; norm_num
  have h5 : (-1 : ℝ) ^ (2 * m + r / 2) = (-1) ^ (r / 2) := by
    rw [pow_add, pow_mul]; norm_num
  rw [h1, h2, cos_sub_nat_mul_two_pi, cos_add_nat_mul_two_pi, h3, h4, h5]
  have hs : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have hs0 : 0 < √2 := by positivity
  have hc4 := cos_add x (π / 4)
  have hs4 := sin_add x (π / 4)
  rw [cos_pi_div_four, sin_pi_div_four] at hc4 hs4
  interval_cases r
  · simp only [Nat.cast_zero, mul_zero, zero_div, sub_zero, add_zero, pow_zero, one_mul,
      Nat.zero_div]
    rw [hc4]; field_simp; ring_nf
  · simp only [Nat.cast_one, mul_one, pow_one, Nat.reduceDiv, pow_zero, one_mul]
    rw [cos_sub_pi_div_two, cos_add_pi_div_two, hs4]; field_simp; ring_nf
  · simp only [Nat.cast_ofNat, Nat.reduceDiv, pow_one]
    rw [show x + π / 4 - π * 2 / 2 = (x + π / 4) - π by ring,
      show x + π / 4 + π * 2 / 2 = (x + π / 4) + π by ring, cos_sub_pi, cos_add_pi, hc4]
    norm_num; field_simp; ring_nf
  · simp only [Nat.cast_ofNat, Nat.reduceDiv, pow_one]
    rw [show x + π / 4 - π * 3 / 2 = (x + π / 4 + π / 2) - 2 * π by ring,
      show x + π / 4 + π * 3 / 2 = (x + π / 4 - π / 2) + 2 * π by ring, cos_sub_two_pi,
      cos_add_two_pi, cos_add_pi_div_two, cos_sub_pi_div_two, hs4]
    norm_num; field_simp; ring_nf

/-- **Corollary 83 (a)** of v219: `(−1)ⁿM(n) = F₄(n)` for every `n ≥ 1`, where `M(n)` is the main
term of Theorem 1.3 of Folsom, Males, Rolen and Storzer (as recorded in v47) and `F₄(n)` the term
of v218.

[formalises: v219 Corollary 83 (a)]

Scope: `M(n)` and `F₄(n)` are the explicit expressions `n44_M`, `n44_F4` (with
`a_± = (3(2 ± √3))^{−1/4}`, `γ⁺ = a₋/2`, `γ⁻ = a₊/2`, `w = √(Vn)/2`, `V = Cl₂(π/3)`); the
literature statement itself (that `M(n)` is the main term of `V₁(n)`) is not formalised. -/
theorem n44_C83a {n : ℕ} (hn : 1 ≤ n) : (-1 : ℝ) ^ n * n44_M n = n44_F4 n := by
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 4 ∧ n = 4 * m + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 4).symm⟩
  have key := n44_C83_aux (n44_wn (4 * m + r)) n44_ap n44_am m r hr
  have hn0 : (0 : ℝ) < ((4 * m + r : ℕ) : ℝ) := by exact_mod_cast hn
  have hsq : √(2 * ((4 * m + r : ℕ) : ℝ)) = √2 * √((4 * m + r : ℕ) : ℝ) :=
    sqrt_mul (by norm_num) _
  have hs0 : 0 < √((4 * m + r : ℕ) : ℝ) := sqrt_pos.2 hn0
  have hs2 : 0 < √2 := by positivity
  unfold n44_F4 n44_M
  rw [hsq]
  calc (-1 : ℝ) ^ (4 * m + r) * ((-1) ^ ((4 * m + r) / 2) * (√((4 * m + r : ℕ) : ℝ))⁻¹ *
        exp (n44_wn (4 * m + r)) * (n44_am / 2 + (-1) ^ (4 * m + r) * (n44_ap / 2)) *
        (cos (n44_wn (4 * m + r)) - (-1) ^ (4 * m + r) * sin (n44_wn (4 * m + r)))) =
      exp (n44_wn (4 * m + r)) / √((4 * m + r : ℕ) : ℝ) * ((-1 : ℝ) ^ (4 * m + r) *
        ((-1) ^ ((4 * m + r) / 2) * (n44_am / 2 + (-1) ^ (4 * m + r) * (n44_ap / 2)) *
        (cos (n44_wn (4 * m + r)) - (-1) ^ (4 * m + r) * sin (n44_wn (4 * m + r))))) := by
        field_simp
    _ = _ := by rw [key]; field_simp

end MockTheta.N44
