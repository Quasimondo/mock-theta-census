module

public import MockTheta.N25LSum
public import MockTheta.N25P312B
import Mathlib.Tactic

/-!
# v235 Lemma P313 (c): `S_χ(D)` on `15y² − x² = D`

`docs/addendum-v235.md` §4. For `D ≡ 11, 59 (mod 60)` every ideal of norm `D` is `(x + y√15)`
for exactly one point of `dom D = {15y² − x² = D, y > 0, −3y < x < 3y}`
(`QSeries.Arithmetic.SqrtFifteen.sum_ideals_eq_sum_dom`), and `(−x + y√15)` is the conjugate
ideal, with the same value of `χ` (`n25_lχ_conj`); so `S_χ(D) = 2Σ_{𝓕(D)} χ₀(x + y√15)`
(`n25_l_S_dom`). On `15y² − x² = D` the value `χ₀(x + y√15)` is a function of `x mod 30`
(`y ≡ x + 1 mod 2`; `n25_l_gχ0_val`): `+1` on `±1, ±4`, `−1` on `±11, ±14`, `+i` on `±2, ±7`,
`−i` on `±8, ±13 (mod 30)`. Hence (`n25_l_S59`, `n25_l_S11`) `S_χ(D) = 2(A₀ − B₀)` for
`D ≡ 59 (mod 60)` and `S_χ(D) = 2i(A₁ − B₁)` for `D ≡ 11 (mod 60)`; and the number of ideals of
norm `D` is `2(A₀ + B₀)`, resp. `2(A₁ + B₁)` (`n25_l_rI59`, `n25_l_rI11`).
-/

@[expose] public section

noncomputable section

namespace MockTheta.N25

open QSeries.Arithmetic.SqrtFifteen Ideal Finset

/-- `χ₀(x + y√15)` depends only on `x mod 30` and `y mod 2`. -/
lemma n25_l_gχ0_mod (x y : ℤ) : n25_gχ0 ⟨x, y⟩ = n25_gχ0 ⟨x % 30, y % 2⟩ := by
  simp only [n25_gχ0, n25_gsign_eq, n25_gleg3, n25_gψ5, Int.emod_emod,
    Int.emod_emod_of_dvd x (by norm_num : (3 : ℤ) ∣ 30),
    Int.emod_emod_of_dvd x (by norm_num : (5 : ℤ) ∣ 30)]

/-- The table of `χ₀(x + y√15)` for `x + y` odd, by `x mod 30`. -/
lemma n25_l_gχ0_val {x y : ℤ} (h2 : (x + y) % 2 = 1) :
    ((x % 30 = 1 ∨ x % 30 = 4 ∨ x % 30 = 26 ∨ x % 30 = 29) → n25_gχ0 ⟨x, y⟩ = 1) ∧
    ((x % 30 = 11 ∨ x % 30 = 14 ∨ x % 30 = 16 ∨ x % 30 = 19) → n25_gχ0 ⟨x, y⟩ = -1) ∧
    ((x % 30 = 2 ∨ x % 30 = 7 ∨ x % 30 = 23 ∨ x % 30 = 28) → n25_gχ0 ⟨x, y⟩ = ⟨0, 1⟩) ∧
    ((x % 30 = 8 ∨ x % 30 = 13 ∨ x % 30 = 17 ∨ x % 30 = 22) →
      n25_gχ0 ⟨x, y⟩ = ⟨0, -1⟩) := by
  have hy : y % 2 = (x % 30 + 1) % 2 := by omega
  rw [n25_l_gχ0_mod, hy]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hx <;>
    rcases hx with hx | hx | hx | hx <;> rw [hx] <;> decide +kernel

/-- `S_χ(D) = Σ_{𝓕(D)} 2χ₀(x + y√15)` for `D ≡ 11, 59 (mod 60)`. -/
lemma n25_l_S_dom {D : ℕ} (hD : D % 60 = 11 ∨ D % 60 = 59) :
    n25_lSf n25_lχ D =
      ∑ a ∈ n25_dFD D, 2 * GaussianInt.toComplex (n25_gχ0 ⟨a.1, a.2⟩) := by
  have hD20 : D % 20 = 11 ∨ D % 20 = 19 := by omega
  have hD15 : D % 15 ≠ 0 := by omega
  have hD30 : Nat.Coprime D 30 :=
    Nat.Coprime.coprime_dvd_right (by norm_num : 30 ∣ 60) (n25_i_coprime hD)
  rw [n25_lSf, n25_lF, sum_ideals_eq_sum_dom hD20, sum_dom hD15]
  refine sum_congr rfl fun a ha ↦ ?_
  have hc : Nat.Coprime (absNorm (span {(⟨a.1, a.2⟩ : ZSqrt15)})) 30 := by
    rw [absNorm_span_of_mem_dom (mem_domPos.1 ha).1]; exact hD30
  rw [← map_conj_span_mk, (n25_lχ_conj hc).1 ⟨_, rfl⟩, n25_lχ_span hc, n25_lχ0, toZsqrtd_mk]
  ring

/-- **`S_χ(D) = 2(A₀ − B₀)`** for `D ≡ 59 (mod 60)`. -/
theorem n25_l_S59 {D : ℕ} (hD : D % 60 = 59) :
    n25_lSf n25_lχ D = 2 * ((n25_dA0 D : ℂ) - n25_dB0 D) := by
  have e : (D : ℤ) = 60 * (((D : ℤ) + 1) / 60) + -1 := by omega
  rw [n25_l_S_dom (Or.inr hD), ← mul_sum]
  congr 1
  have key : ∀ a ∈ n25_dFD D, GaussianInt.toComplex (n25_gχ0 ⟨a.1, a.2⟩) =
      ((if (a.1 % 30 = 1 ∨ a.1 % 30 = 4 ∨ a.1 % 30 = 26 ∨ a.1 % 30 = 29) then 1 else -1 : ℤ) :
        ℂ) := by
    rintro ⟨x, y⟩ ha
    rw [n25_d_mem_FD, e] at ha
    have h2 := (n25_d_res (Or.inl ⟨rfl, rfl⟩) ha.1).1
    have hv := n25_l_gχ0_val h2
    rcases n25_d_sign1 ha.1 with ⟨h, -⟩ | ⟨h, -⟩
    · rw [hv.1 h, ite_eq_left h]; simp
    · rw [hv.2.1 h, ite_eq_right (by omega)]; simp
  rw [sum_congr rfl key, ← Int.cast_sum, n25_dA0, n25_dB0]
  rw [n25_d_sum_signs (n25_dFD D) _ (fun p : ℤ × ℤ ↦
      p.1 % 30 = 1 ∨ p.1 % 30 = 4 ∨ p.1 % 30 = 26 ∨ p.1 % 30 = 29)
    (fun p : ℤ × ℤ ↦ p.1 % 30 = 11 ∨ p.1 % 30 = 14 ∨ p.1 % 30 = 16 ∨ p.1 % 30 = 19)]
  · push_cast; rfl
  · rintro ⟨x, y⟩ ha
    rw [n25_d_mem_FD, e] at ha
    rcases n25_d_sign1 ha.1 with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl ⟨h, by omega, ite_eq_left h⟩
    · exact Or.inr ⟨h, by omega, ite_eq_right (by omega)⟩

/-- **`S_χ(D) = 2i(A₁ − B₁)`** for `D ≡ 11 (mod 60)`. -/
theorem n25_l_S11 {D : ℕ} (hD : D % 60 = 11) :
    n25_lSf n25_lχ D = 2 * Complex.I * ((n25_dA1 D : ℂ) - n25_dB1 D) := by
  have e : (D : ℤ) = 60 * (((D : ℤ) - 11) / 60) + 11 := by omega
  rw [n25_l_S_dom (Or.inl hD), ← mul_sum, mul_assoc]
  congr 1
  have key : ∀ a ∈ n25_dFD D, GaussianInt.toComplex (n25_gχ0 ⟨a.1, a.2⟩) =
      Complex.I * ((if (a.1 % 30 = 2 ∨ a.1 % 30 = 7 ∨ a.1 % 30 = 23 ∨ a.1 % 30 = 28) then 1
        else -1 : ℤ) : ℂ) := by
    rintro ⟨x, y⟩ ha
    rw [n25_d_mem_FD, e] at ha
    have h2 := (n25_d_res (Or.inr ⟨rfl, rfl⟩) ha.1).1
    have hv := n25_l_gχ0_val h2
    rcases n25_d_sign3 ha.1 with ⟨h, -⟩ | ⟨h, -⟩
    · rw [hv.2.2.1 h, ite_eq_left h, GaussianInt.toComplex_def']; simp
    · rw [hv.2.2.2 h, ite_eq_right (by omega), GaussianInt.toComplex_def']; simp
  rw [sum_congr rfl key, ← mul_sum, ← Int.cast_sum, n25_dA1, n25_dB1]
  rw [n25_d_sum_signs (n25_dFD D) _ (fun p : ℤ × ℤ ↦
      p.1 % 30 = 2 ∨ p.1 % 30 = 7 ∨ p.1 % 30 = 23 ∨ p.1 % 30 = 28)
    (fun p : ℤ × ℤ ↦ p.1 % 30 = 8 ∨ p.1 % 30 = 13 ∨ p.1 % 30 = 17 ∨ p.1 % 30 = 22)]
  · push_cast; rfl
  · rintro ⟨x, y⟩ ha
    rw [n25_d_mem_FD, e] at ha
    rcases n25_d_sign3 ha.1 with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl ⟨h, by omega, ite_eq_left h⟩
    · exact Or.inr ⟨h, by omega, ite_eq_right (by omega)⟩

/-- The number of ideals of norm `D ≡ 11, 59 (mod 60)` is `2#𝓕(D)`. -/
lemma n25_l_rI_FD {D : ℕ} (hD : D % 60 = 11 ∨ D % 60 = 59) :
    rI D = 2 * (n25_dFD D).card := by
  rw [← card_dom (by omega), card_dom_eq_two_mul (by omega)]
  rfl

/-- `r(D) = 2(A₀ + B₀)` for `D ≡ 59 (mod 60)`. -/
lemma n25_l_rI59 {D : ℕ} (hD : D % 60 = 59) : rI D = 2 * (n25_dA0 D + n25_dB0 D) := by
  rw [n25_l_rI_FD (Or.inr hD), ← n25_i_R0_card hD, n25_iR0]

/-- `r(D) = 2(A₁ + B₁)` for `D ≡ 11 (mod 60)`. -/
lemma n25_l_rI11 {D : ℕ} (hD : D % 60 = 11) : rI D = 2 * (n25_dA1 D + n25_dB1 D) := by
  rw [n25_l_rI_FD (Or.inl hD), ← n25_i_R1_card hD, n25_iR1]

end MockTheta.N25
