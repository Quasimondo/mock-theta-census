module

public import MockTheta.N55CP179
import Mathlib.Tactic

/-!
# v185 Lemma P180 (a): the negative quadrant of `T_σ`, term by term

`T_σ(t₁, t₂; q) = (−1)^{dt₁+et₂} q^{at₁² + 2bt₁t₂ + ct₂² − 2mt₁ − 2nt₂}`
`/((q; q²)_{t₁+ρ₁}(q; q²)_{t₂+ρ₂})`
with the continuation `1/(q; q²)_{−k} = (−1)^k q^{−k²}(q; q²)_k` (`k ≥ 0`), which satisfies
`(q; q²)_{u+1} = (1 − q^{2u+1})(q; q²)_u` for all `u ∈ ℤ` (`n55c_iP_succ`). At `t_i = −1 − n_i`:
`T_σ(−1 − n₁, −1 − n₂) = (−1)^{ρ₁+ρ₂} q^K · q^{(a−1)n₁² + 2bn₁n₂ + (c−1)n₂² − 2m′n₁ − 2n′n₂}
(q; q²)_{n₁+ρ̄₁}(q; q²)_{n₂+ρ̄₂}`, the summand of `Ω♭_σ` at the mirror saddle (`ρ′ = ρ̄`, and
`(m′, n′)` of Lemma P179 (b)), `K = a + 2b + c + 2m + 2n − ρ̄₁ − ρ̄₂`.

Since `2m`, `2n` are integers, the exponents are written with `M = 2m`, `N = 2n ∈ ℤ`.
-/

@[expose] public section

open Finset

noncomputable section

namespace MockTheta.N55

variable {F : Type*} [Field F]

/-- `(q; q²)_k = ∏_{j<k} (1 − q^{2j+1})` for `k ≥ 0`. -/
def n55c_P (q : F) (k : ℕ) : F := ∏ j ∈ range k, (1 - q ^ (2 * j + 1))

/-- `1/(q; q²)_u` for `u ∈ ℤ`, continued by `1/(q; q²)_{−k} = (−1)^k q^{−k²}(q; q²)_k`. -/
def n55c_iP (q : F) : ℤ → F
  | (k : ℕ) => (n55c_P q k)⁻¹
  | Int.negSucc j => (-1) ^ (j + 1) * q ^ (-(((j + 1 : ℕ) : ℤ) ^ 2)) * n55c_P q (j + 1)

lemma n55c_iP_neg (q : F) (j : ℕ) :
    n55c_iP q (-(j : ℤ)) = (-1) ^ j * q ^ (-((j : ℤ) ^ 2)) * n55c_P q j := by
  cases j with
  | zero => simp [n55c_iP, n55c_P]
  | succ j => rfl

/-- The continuation satisfies `1/(q; q²)_u = (1 − q^{2u+1})/(q; q²)_{u+1}` for all `u ∈ ℤ`. -/
theorem n55c_iP_succ {q : F} (hq : q ≠ 0) (h1 : ∀ j : ℕ, q ^ (2 * j + 1) ≠ 1) (u : ℤ) :
    n55c_iP q u = n55c_iP q (u + 1) * (1 - q ^ (2 * u + 1)) := by
  rcases u with k | j
  · have hne : 1 - q ^ (2 * k + 1) ≠ 0 := sub_ne_zero.2 (h1 k).symm
    change (n55c_P q k)⁻¹ = (n55c_P q (k + 1))⁻¹ * (1 - q ^ (2 * (k : ℤ) + 1))
    rw [show (2 * (k : ℤ) + 1) = ((2 * k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    simp only [n55c_P]
    rw [prod_range_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hne, mul_one]
  · rw [show Int.negSucc j + 1 = -(j : ℤ) by rw [Int.negSucc_eq]; ring, n55c_iP_neg]
    change (-1) ^ (j + 1) * q ^ (-(((j + 1 : ℕ) : ℤ) ^ 2)) * n55c_P q (j + 1) = _
    rw [n55c_P, prod_range_succ, ← n55c_P, Int.negSucc_eq]
    have e : -(((j + 1 : ℕ) : ℤ) ^ 2) = -((j : ℤ) ^ 2) + (-(2 * (j : ℤ) + 1)) := by
      push_cast; ring
    rw [e, zpow_add₀ hq, show 2 * (-((j : ℤ) + 1)) + 1 = -(2 * (j : ℤ) + 1) by ring,
      show (2 * (j : ℤ) + 1) = ((2 * j + 1 : ℕ) : ℤ) by push_cast; ring]
    simp only [zpow_neg, zpow_natCast]
    have hp : q ^ (2 * j + 1) ≠ 0 := pow_ne_zero _ hq
    have hp2 : q ^ ((j : ℤ) ^ 2) ≠ 0 := zpow_ne_zero _ hq
    field_simp
    ring

/-- `T_σ(t₁, t₂)` with `M = 2m`, `N = 2n`. -/
def n55c_T (q : F) (a b c d e M N : ℤ) (ρ₁ ρ₂ : ℕ) (t₁ t₂ : ℤ) : F :=
  (-1) ^ (d * t₁ + e * t₂) * q ^ (a * t₁ ^ 2 + 2 * b * t₁ * t₂ + c * t₂ ^ 2 - M * t₁ - N * t₂) *
    n55c_iP q (t₁ + ρ₁) * n55c_iP q (t₂ + ρ₂)

/-- The summand of `Ω♭_σ` with `M′ = 2m′`, `N′ = 2n′` and `ρ′`. -/
def n55c_Tb (q : F) (a b c M N : ℤ) (ρ₁ ρ₂ : ℕ) (n₁ n₂ : ℕ) : F :=
  q ^ ((a - 1) * n₁ ^ 2 + 2 * b * n₁ * n₂ + (c - 1) * n₂ ^ 2 - M * n₁ - N * n₂) *
    n55c_P q (n₁ + ρ₁) * n55c_P q (n₂ + ρ₂)

/-- `2m′ = −2m − 2aρ₁ − 2bρ₂ − 2(a − 1)ρ̄₁ − 2bρ̄₂` (Lemma P179 (b)). -/
def n55c_Mp (a b M : ℤ) (ρ₁ ρ₂ : ℕ) : ℤ :=
  -M - 2 * a * ρ₁ - 2 * b * ρ₂ - 2 * (a - 1) * (1 - (ρ₁ : ℤ)) - 2 * b * (1 - (ρ₂ : ℤ))

lemma n55c_Mp_eq (a b M : ℤ) (m : ℂ) (hM : (M : ℂ) = 2 * m) (ρ₁ ρ₂ : ℕ) :
    ((n55c_Mp a b M ρ₁ ρ₂ : ℤ) : ℂ) = 2 * n55c_mp a b m ρ₁ ρ₂ := by
  simp only [n55c_Mp, n55c_mp]; push_cast; rw [hM]; ring

lemma n55c_neg_one_zpow_eq {x y : ℤ} (h : Even (x - y)) : (-1 : F) ^ x = (-1) ^ y := by
  rw [show x = y + (x - y) by ring, zpow_add₀ (by norm_num), h.neg_one_zpow, mul_one]

/-- [formalises: v185 Lemma P180 (a)]

Term by term: `T_σ(−1 − n₁, −1 − n₂) = (−1)^{ρ₁+ρ₂}·q^K·(summand of Ω♭_σ at (n₁, n₂))`, with
`ρ′ = ρ̄`, `2m′`, `2n′` from Lemma P179 (b) (`n55c_Mp`, equal to `2·n55c_mp` by `n55c_Mp_eq`)
and `K = a + 2b + c + 2m + 2n − ρ̄₁ − ρ̄₂`; so `N_σ(q) = (−1)^{ρ₁+ρ₂}q^K·Ω♭_σ(q)` term by term.

Scope: an identity of the summands in any field with `q ≠ 0`, for any integers `a, b, c`, odd
`d, e`, `ρ_i ∈ {0, 1}`, and `M = 2m`, `N = 2n ∈ ℤ` (the saddle equations are not needed); the
continuation of `1/(q; q²)_u` is the text's formula (`n55c_iP`, with its recursion
`n55c_iP_succ`). Not formalised: the sums `N_σ`, `Ω♭_σ` themselves, the finiteness at roots of
odd order, and part (b). -/
theorem n55c_lemmaP180a {q : F} (hq : q ≠ 0) (a b c d e M N : ℤ) (hd : Odd d) (he : Odd e)
    {ρ₁ ρ₂ : ℕ} (hρ₁ : ρ₁ ≤ 1) (hρ₂ : ρ₂ ≤ 1) (n₁ n₂ : ℕ) :
    n55c_T q a b c d e M N ρ₁ ρ₂ (-1 - n₁) (-1 - n₂) =
      (-1) ^ (ρ₁ + ρ₂) * q ^ (a + 2 * b + c + M + N - (1 - (ρ₁ : ℤ)) - (1 - (ρ₂ : ℤ))) *
        n55c_Tb q a b c (n55c_Mp a b M ρ₁ ρ₂) (n55c_Mp c b N ρ₂ ρ₁) (1 - ρ₁) (1 - ρ₂) n₁ n₂ := by
  have k1 : (-1 - (n₁ : ℤ) + ρ₁) = -((n₁ + (1 - ρ₁) : ℕ) : ℤ) := by push_cast [hρ₁]; ring
  have k2 : (-1 - (n₂ : ℤ) + ρ₂) = -((n₂ + (1 - ρ₂) : ℕ) : ℤ) := by push_cast [hρ₂]; ring
  simp only [n55c_T, n55c_Tb, k1, k2, n55c_iP_neg]
  set P1 := n55c_P q (n₁ + (1 - ρ₁))
  set P2 := n55c_P q (n₂ + (1 - ρ₂))
  -- signs
  obtain ⟨d', rfl⟩ := hd
  obtain ⟨e', rfl⟩ := he
  have hs : (-1 : F) ^ ((2 * d' + 1) * (-1 - (n₁ : ℤ)) + (2 * e' + 1) * (-1 - (n₂ : ℤ))) *
      (-1) ^ (n₁ + (1 - ρ₁)) * (-1) ^ (n₂ + (1 - ρ₂)) = (-1) ^ (ρ₁ + ρ₂) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num),
      ← zpow_add₀ (by norm_num)]
    refine n55c_neg_one_zpow_eq ⟨-d' * (1 + n₁) - e' * (1 + n₂) - ρ₁ - ρ₂, ?_⟩
    push_cast [hρ₁, hρ₂]; ring
  -- powers of `q`
  have hp : q ^ (a * (-1 - (n₁ : ℤ)) ^ 2 + 2 * b * (-1 - (n₁ : ℤ)) * (-1 - (n₂ : ℤ)) +
      c * (-1 - (n₂ : ℤ)) ^ 2 - M * (-1 - (n₁ : ℤ)) - N * (-1 - (n₂ : ℤ))) *
      q ^ (-(((n₁ + (1 - ρ₁) : ℕ) : ℤ) ^ 2)) * q ^ (-(((n₂ + (1 - ρ₂) : ℕ) : ℤ) ^ 2)) =
      q ^ (a + 2 * b + c + M + N - (1 - (ρ₁ : ℤ)) - (1 - (ρ₂ : ℤ))) *
      q ^ ((a - 1) * (n₁ : ℤ) ^ 2 + 2 * b * n₁ * n₂ + (c - 1) * (n₂ : ℤ) ^ 2 -
        n55c_Mp a b M ρ₁ ρ₂ * n₁ - n55c_Mp c b N ρ₂ ρ₁ * n₂) := by
    rw [← zpow_add₀ hq, ← zpow_add₀ hq, ← zpow_add₀ hq]
    congr 1
    have r1 : (ρ₁ : ℤ) * ρ₁ = ρ₁ := by interval_cases ρ₁ <;> simp
    have r2 : (ρ₂ : ℤ) * ρ₂ = ρ₂ := by interval_cases ρ₂ <;> simp
    simp only [n55c_Mp]
    push_cast [hρ₁, hρ₂]
    linear_combination (-1 : ℤ) * r1 - r2
  calc _ = ((-1 : F) ^ ((2 * d' + 1) * (-1 - (n₁ : ℤ)) + (2 * e' + 1) * (-1 - (n₂ : ℤ))) *
        (-1) ^ (n₁ + (1 - ρ₁)) * (-1) ^ (n₂ + (1 - ρ₂))) *
        (q ^ (a * (-1 - (n₁ : ℤ)) ^ 2 + 2 * b * (-1 - (n₁ : ℤ)) * (-1 - (n₂ : ℤ)) +
          c * (-1 - (n₂ : ℤ)) ^ 2 - M * (-1 - (n₁ : ℤ)) - N * (-1 - (n₂ : ℤ))) *
        q ^ (-(((n₁ + (1 - ρ₁) : ℕ) : ℤ) ^ 2)) * q ^ (-(((n₂ + (1 - ρ₂) : ℕ) : ℤ) ^ 2))) *
        (P1 * P2) := by push_cast; ring
    _ = _ := by rw [hs, hp]; ring

end MockTheta.N55
