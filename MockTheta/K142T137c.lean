module

public import MockTheta.K142T137
import Mathlib.Tactic

/-!
# v142: Theorem 137 (c), the sixteen coefficient sequences in one formula

The table of Theorem 136 (b) of v141 (`kf_gab`: the exponent `g` and the pair `(α, β)` of row `ℓ`
at `s`), the four coefficient sequences `coef_{ℓ,j}(s)` (`kf_coef`) as they enter `Λ_{ℓ,j}`, the
columns `ρ₁, …, ρ₄ = 1, 3, 2, 4` (`kf_rho`) and the monomials `η_{ℓ,j}` (`kf_eta`) of v142. The
column "even κ" of row `ℓ` is the set of `s` with `s + ℓ` odd, the column "odd κ" those with
`s + ℓ` even; in both cases this is every `s ≥ 0` of that parity (v142 §3).
-/

@[expose] public section

namespace MockTheta.K4

variable {K : Type*} [Field K]

/-- `ρ₁, ρ₂, ρ₃, ρ₄ = 1, 3, 2, 4`. -/
def kf_rho : ℕ → ℤ
  | 1 => 1
  | 2 => 3
  | 3 => 2
  | 4 => 4
  | _ => 0

/-- The monomials `η_{ℓ,j}` of the table of Observation M28 (a) (v141, v142). -/
def kf_eta (Q : K) : ℕ → ℕ → K
  | 1, 1 => 1
  | 1, 2 => -Q
  | 1, 3 => -1
  | 1, 4 => -Q ^ 2
  | 2, 1 => -Q
  | 2, 2 => 1
  | 2, 3 => 1
  | 2, 4 => 1
  | 3, 1 => Q ^ 3
  | 3, 2 => -1
  | 3, 3 => -Q
  | 3, 4 => -Q⁻¹
  | 4, 1 => -Q ^ 6
  | 4, 2 => Q
  | 4, 3 => Q ^ 3
  | 4, 4 => Q⁻¹
  | _, _ => 0

/-- The table of Theorem 136 (b) (v141): `(g, α, β)` of row `ℓ` at `s`, from the column "even κ"
when `s + ℓ` is odd and from the column "odd κ" when `s + ℓ` is even. The `G, H, G°, H°` of
`K139` are indexed by `n' = n + 1`. -/
def kf_gab (Q : K) (ℓ s : ℕ) : ℕ × K × K :=
  match ℓ with
  | 1 => if s % 2 = 0 then ((s / 2) ^ 2, kf_a Q (s / 2), kf_b Q (s / 2))
      else ((s / 2) ^ 2 + s / 2, kf_A Q (s / 2), kf_B Q (s / 2))
  | 2 => if s % 2 = 1 then ((s / 2) ^ 2 + s / 2 + 1, kf_g Q (s / 2), kf_h Q (s / 2))
      else ((s / 2) ^ 2, kf_go Q (s / 2), kf_ho Q (s / 2))
  | 3 => if s % 2 = 0 then ((s / 2) ^ 2 + 2, kf_G Q (s / 2), kf_H Q (s / 2))
      else ((s / 2) ^ 2 + s / 2 + 1, kf_Go Q (s / 2 + 1), kf_Ho Q (s / 2 + 1))
  | 4 => if s % 2 = 1 then ((s / 2) ^ 2 + 2 * (s / 2) + 3, kf_G Q (s / 2), kf_H Q (s / 2))
      else ((s / 2) ^ 2 + s / 2 + 1, kf_Go Q (s / 2), kf_Ho Q (s / 2))
  | _ => (0, 0, 0)

/-- `coef_{ℓ,j}(s)` of v142: `α`, `β` in the column "even κ" (`j = 1, 2`), `α + (1 + Q)β`, `β`
in the column "odd κ" (`j = 3, 4`), and `0` outside the column. -/
def kf_coef (Q : K) (ℓ j s : ℕ) : K :=
  match j with
  | 1 => if (s + ℓ) % 2 = 1 then (kf_gab Q ℓ s).2.1 else 0
  | 2 => if (s + ℓ) % 2 = 1 then (kf_gab Q ℓ s).2.2 else 0
  | 3 => if (s + ℓ) % 2 = 0 then (kf_gab Q ℓ s).2.1 + (1 + Q) * (kf_gab Q ℓ s).2.2 else 0
  | 4 => if (s + ℓ) % 2 = 0 then (kf_gab Q ℓ s).2.2 else 0
  | _ => 0

/-- `(−1)ˢ·Q^g·coef_{ℓ,j}(s)`, the numerator of the term `s` of `Λ_{ℓ,j}` (Theorem 136 (c)). -/
def kf_Lt (Q : K) (ℓ j s : ℕ) : K := (-1) ^ s * Q ^ (kf_gab Q ℓ s).1 * kf_coef Q ℓ j s

/-- **Theorem 137 (c)** (v142): for `ℓ, j = 1, …, 4` and every `s ≥ 0`,
`(−1)ˢ·Q^g·coef_{ℓ,j}(s) = η_{ℓ,j}·Q^{(s²−(ℓ−ρ_j)²)/4}·X_s(ℓ, ρ_j)` when `s ≡ ℓ − ρ_j mod 2`,
that is for `s` in the column of `j`, and both sides vanish otherwise.

Scope: for every `Q ≠ 0` in a field `K`, with the sequences defined by their recurrences and
initial values (`K137T131`, `K138`, `K139`); the exponent `(s² − (ℓ − ρ_j)²)/4` is an integer on
the column.

[formalises: v142 Theorem 137 (c)] -/
theorem kf_thm137c (Q : K) (hQ : Q ≠ 0) (ℓ j s : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 4) (hj1 : 1 ≤ j)
    (hj : j ≤ 4) :
    kf_Lt Q ℓ j s = if (2 : ℤ) ∣ (s : ℤ) - (ℓ - kf_rho j) then
      kf_eta Q ℓ j * Q ^ (((s : ℤ) ^ 2 - (ℓ - kf_rho j) ^ 2) / 4) * kf_X Q s ℓ (kf_rho j)
    else 0 := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' s
  · obtain ⟨a1, b1, -, -, -, -, -, -⟩ := kf_thm137a Q hQ m
    obtain ⟨-, -, go1, ho1, ⟨-, G1, -⟩, ⟨-, H1, -⟩, ⟨-, Go1, -⟩, ⟨-, Ho1, -⟩⟩ :=
      kf_thm137b Q hQ m m
    have e0 : (2 * (m : ℤ)) ^ 2 / 4 = ((m ^ 2 : ℕ) : ℤ) := by
      rw [show (2 * (m : ℤ)) ^ 2 = 4 * ((m ^ 2 : ℕ) : ℤ) by push_cast; ring,
        Int.mul_ediv_cancel_left _ (by norm_num)]
    have e4 : ((2 * (m : ℤ)) ^ 2 - 4) / 4 = ((m ^ 2 : ℕ) : ℤ) - 1 := by
      rw [show (2 * (m : ℤ)) ^ 2 - 4 = 4 * (((m ^ 2 : ℕ) : ℤ) - 1) by push_cast; ring,
        Int.mul_ediv_cancel_left _ (by norm_num)]
    interval_cases ℓ <;> interval_cases j <;>
      simp only [Even.mul_right, Even.neg_pow, Int.dvd_self_mul_add, Int.mul_sub_emod_self_left,
        Int.neg_emod_two, Int.one_emod_two, Int.reduceDvd, Int.reduceMod, Int.reduceNeg,
        Int.reducePow, Int.reduceSub, Int.two_dvd_ne_zero, IsEmpty.forall_iff, Nat.add_mod,
        Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.mod_succ,
        Nat.mul_mod_right, Nat.reduceMod, Nat.zero_mod, OfNat.ofNat_ne_zero, add_zero,
        dvd_add_self_right, dvd_mul_right, dvd_sub_self_right, even_two, isEmpty_Prop, kf_Lt,
        kf_coef, kf_eta, kf_gab, kf_rho, mul_div_cancel_left₀, mul_eq_zero, mul_zero, ne_eq,
        neg_mul, not_false_eq_true, one_mul, one_ne_zero, one_pow, pow_eq_zero_iff,
        right_eq_ite_iff, sub_neg_eq_add, sub_self, sub_zero, zero_add, zero_eq_mul, zero_eq_neg,
        zero_ne_one, zero_pow, ↓reduceIte] <;>
      (try simp only [go1, Go1]) <;>
      simp only [a1, b1, ho1, G1, H1, Ho1, kf_xs, Nat.cast_zero, add_zero, e0, e4] <;>
      simp only [zpow_sub₀ hQ, zpow_neg, zpow_natCast, zpow_one] <;>
      field_simp <;> ring
  · obtain ⟨-, -, -, -, A1, B1, -, -⟩ := kf_thm137a Q hQ m
    obtain ⟨g1, h1, -, -, ⟨-, -, G1⟩, ⟨-, -, H1⟩, ⟨-, -, Go1⟩, ⟨-, -, Ho1⟩⟩ :=
      kf_thm137b Q hQ m (m + 1)
    have Go1 := Go1 m rfl
    have Ho1 := Ho1 m rfl
    obtain ⟨-, -, -, -, ⟨-, -, G1⟩, ⟨-, -, H1⟩, -, -⟩ := kf_thm137b Q hQ m m
    have hm : (2 * m + 1) / 2 = m := by omega
    have d1 : (2 : ℤ) ∣ 2 * m + 1 + 1 := ⟨m + 1, by ring⟩
    have d3 : (2 : ℤ) ∣ 2 * m + 1 + 3 := ⟨m + 2, by ring⟩
    have d3' : (2 : ℤ) ∣ 2 * m + 1 - 3 := ⟨m - 1, by ring⟩
    have e1 : ((2 * (m : ℤ) + 1) ^ 2 - 1) / 4 = ((m ^ 2 + m : ℕ) : ℤ) := by
      rw [show (2 * (m : ℤ) + 1) ^ 2 - 1 = 4 * ((m ^ 2 + m : ℕ) : ℤ) by push_cast; ring,
        Int.mul_ediv_cancel_left _ (by norm_num)]
    have e9 : ((2 * (m : ℤ) + 1) ^ 2 - 9) / 4 = ((m ^ 2 + m : ℕ) : ℤ) - 2 := by
      rw [show (2 * (m : ℤ) + 1) ^ 2 - 9 = 4 * (((m ^ 2 + m : ℕ) : ℤ) - 2) by push_cast; ring,
        Int.mul_ediv_cancel_left _ (by norm_num)]
    interval_cases ℓ <;> interval_cases j <;>
      simp only [Even.neg_pow, Int.dvd_self_mul_add, Int.reduceDvd, Int.reducePow, Int.reduceSub,
        Nat.add_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        Nat.mod_self, Nat.mod_succ, Nat.mul_mod_right, Nat.reduceAdd, Nat.reduceMod,
        add_sub_cancel_right, add_zero, d1, d3, d3', dvd_add_self_right, dvd_mul_right,
        dvd_sub_self_right, even_two, hm, kf_Lt, kf_coef, kf_eta, kf_gab, kf_rho, mul_zero,
        neg_mul, one_mul, one_ne_zero, one_pow, sub_neg_eq_add, sub_self, sub_zero, zero_add,
        zero_ne_one, ↓reduceIte] <;>
      (try simp only [A1, Go1]) <;>
      simp only [B1, g1, h1, G1, H1, Ho1, kf_xs, Nat.cast_one, e1, e9] <;>
      simp only [zpow_sub₀ hQ, zpow_neg, zpow_natCast, zpow_one, pow_succ, pow_mul] <;>
      field_simp <;> ring

end MockTheta.K4
