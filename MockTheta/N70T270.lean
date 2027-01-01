module

public import MockTheta.N41T270
import Mathlib.Tactic

/-!
# v247 Theorem 270 (1): the lattice form of the congruence, and the case `(D/5) = +1`

The congruence `3c_D(F₁₀) ≡ 3H(D) (mod 2)` of v247 Theorem 270 (1) (`n25_HypT270`, proved in the
text by holomorphic projection and Sturm's theorem modulo `2`) is restated here with small divisors
only (`3H(N) ≡ #small(N) (mod 2)` for `N ≡ 3 (mod 4)`, `Z4.z4_H3_mod`):

* `n70_LatT270`: for `D ≡ 3 (mod 8)`,
  `Σ_{j ≥ 1 odd, 5j² < D} #small((D − 5j²)/2) + Σ_{𝓟(D)} (5j − 3m)/2 ≡ #small(D) (mod 2)`,
  where `𝓟(D) = {5j² − 2m² = D, j > 0 odd, 0 < 2m < 3j}` (`n25_e_pell`);
* `n70_hypT270_iff_lat`: `n25_HypT270 ↔ n70_LatT270`;
* `n70_theorem270_one`: the congruence for `D ≡ ±1 (mod 5)` (where `𝓟(D) = ∅`), from the
  elementary proof of part (2) (`n41_parT270`).

For `(D/5) = −1` the congruence is not proved here. Numerically (`D < 40000`) it is not a genus
statement there: for prime `D ≡ 3 (mod 8)`, `(D/5) = −1`, `𝓟(D)` has exactly one point and the
parity of `(5j − 3m)/2` at it takes both values about equally often, so the congruence is a
reciprocity between that parity and `Σ_j #small((D − 5j²)/2)`.
-/

@[expose] public section

open Finset

namespace MockTheta.N70

open MockTheta.Z4 MockTheta.N25 MockTheta.N40 MockTheta.N41

/-- The congruence of v247 Theorem 270 (1) with small divisors: for `D ≡ 3 (mod 8)`,
`Σ_{j ≥ 1 odd, 5j² < D} #small((D − 5j²)/2) + Σ_{(j,m) ∈ 𝓟(D)} (5j − 3m)/2 ≡ #small(D)
(mod 2)`. -/
def n70_LatT270 : Prop :=
  ∀ D : ℕ, D % 8 = 3 →
    ∑ j ∈ (range (D + 1)).filter (fun j ↦ j % 2 = 1 ∧ 5 * j ^ 2 < D),
      ((z4_small ((D - 5 * j ^ 2) / 2)).card : ℤ) +
      ∑ p ∈ n25_e_pell D, (5 * p.1 - 3 * p.2) / 2 ≡ (z4_small D).card [ZMOD 2]

/-- On `𝓟(D)`, `D ≡ 3 (mod 8)`: `m` is odd, so `5j − 3m` is even. -/
lemma n70_pell_even {D : ℕ} (h8 : D % 8 = 3) {p : ℤ × ℤ} (hp : p ∈ n25_e_pell D) :
    5 * p.1 - 3 * p.2 = 2 * ((5 * p.1 - 3 * p.2) / 2) := by
  obtain ⟨j, m⟩ := p
  rw [n25_e_mem_pell] at hp
  obtain ⟨hE, -, hj, -, -⟩ := hp
  have hm : m % 2 = 1 := by
    obtain ⟨j', rfl⟩ : ∃ j', j = 2 * j' + 1 := ⟨j / 2, by omega⟩
    obtain ⟨w, hw⟩ := Int.even_mul_succ_self j'
    obtain ⟨m', rfl | rfl⟩ := Int.even_or_odd' m
    · have : (D : ℤ) = 8 * (5 * w - m' ^ 2) + 5 := by linear_combination -hE + 20 * hw
      omega
    · omega
  simp only
  omega

/-- The non-holomorphic part of `3c_D(F₁₀)` as an integer sum. -/
lemma n70_F10non_eq {D : ℕ} (h8 : D % 8 = 3) :
    n25_e_F10non D = ((∑ p ∈ n25_e_pell D, (5 * p.1 - 3 * p.2) / 2 : ℤ) : ℚ) := by
  rw [n25_e_F10non, Int.cast_sum]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [n70_pell_even h8 hp]
  push_cast
  rw [Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
  ring

/-- `3c_D(F₁₀)` is an integer `≡ Σ_j #small((D − 5j²)/2) + Σ_{𝓟(D)} (5j − 3m)/2 (mod 2)`. -/
lemma n70_F10_small {D : ℕ} (h8 : D % 8 = 3) :
    ∃ a : ℤ, n25_F10 D = a ∧
      a ≡ ∑ j ∈ (range (D + 1)).filter (fun j ↦ j % 2 = 1 ∧ 5 * j ^ 2 < D),
        ((z4_small ((D - 5 * j ^ 2) / 2)).card : ℤ) +
        ∑ p ∈ n25_e_pell D, (5 * p.1 - 3 * p.2) / 2 [ZMOD 2] := by
  obtain ⟨a, ha, has⟩ := n40_F10hol_small h8
  refine ⟨a + ∑ p ∈ n25_e_pell D, (5 * p.1 - 3 * p.2) / 2, ?_, Int.ModEq.add_right _ has⟩
  rw [n25_F10, ha, n70_F10non_eq h8]
  push_cast
  ring

/-- The congruence of v247 Theorem 270 (1) is equivalent to its small-divisor form. -/
theorem n70_hypT270_iff_lat : n25_HypT270 ↔ n70_LatT270 := by
  constructor
  · intro hT D h8
    obtain ⟨a, b, ha, hb, hab⟩ := hT D h8
    obtain ⟨a', ha', has⟩ := n70_F10_small h8
    obtain ⟨b', hb', hbs⟩ := z4_H3_mod (D := D) (by omega)
    obtain rfl : a = a' := by rw [ha] at ha'; exact_mod_cast ha'
    obtain rfl : b = b' := by rw [hb] at hb'; exact_mod_cast hb'
    exact has.symm.trans (hab.trans hbs)
  · intro hL D h8
    obtain ⟨a, ha, has⟩ := n70_F10_small h8
    obtain ⟨b, hb, hbs⟩ := z4_H3_mod (D := D) (by omega)
    exact ⟨a, b, ha, hb, has.trans ((hL D h8).trans hbs.symm)⟩

/-- **v247 Theorem 270 (1) for `(D/5) = +1`.** For every `D ≡ 3 (mod 8)` with `D ≡ ±1 (mod 5)`,
`3c_D(F₁₀)` and `3H(D)` are integers and `3c_D(F₁₀) ≡ 3H(D) (mod 2)`.

Scope: `3c_D(F₁₀)` is by definition the right-hand side `n25_F10 D` of the formula of part (1)
(that it is a Fourier coefficient of a holomorphic projection is not formalised), and `3H` is
`Z4.z4_H3`. The integrality holds for all `D ≡ 3 (mod 8)` (`n25_e_F10_int`); the congruence is
proved only for `D ≡ ±1 (mod 5)`, elementarily (`n41_parT270`), not by Sturm's theorem.
[formalises: v247 Theorem 270 (1, the congruence for D ≡ ±1 mod 5)] -/
theorem n70_theorem270_one (D : ℕ) (h8 : D % 8 = 3) (h5 : D % 5 = 1 ∨ D % 5 = 4) :
    (∃ a : ℤ, n25_F10 D = a) ∧
      ∃ a b : ℤ, n25_F10 D = a ∧ z4_H3 D = b ∧ a ≡ b [ZMOD 2] := by
  refine ⟨n25_e_F10_int h8, ?_⟩
  obtain ⟨a, ha, has⟩ := n70_F10_small h8
  obtain ⟨b, hb, hbs⟩ := z4_H3_mod (D := D) (by omega)
  refine ⟨a, b, ha, hb, has.trans ?_⟩
  rw [n25_e_pell_empty h5, sum_empty, add_zero]
  exact (n41_parT270 D h8 h5).trans hbs.symm

end MockTheta.N70
