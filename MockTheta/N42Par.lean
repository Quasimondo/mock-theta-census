module

public import MockTheta.N40Par
public import MockTheta.N41Par
public import MockTheta.N25T246
public import QSeries.Arithmetic.SqrtFifteen
public import QSeries.Arithmetic.DivisorPairing
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic

/-!
# P330 modulo `4`: the part modulo `2`, the lattice form, and the part outside `n25_kOne`

`n40_ParP330` (`N40Par`) is the congruence
`#red(D) + 2Σ_{k ≥ 1} #small(D − 60k²) ≡ Σ_{(x,y)∈𝓕(D)} (−1)^{y−1}(3y − x) (mod 4)` for
`D ≡ 11, 59 (mod 60)`. Here:

* `n42_card_FD_mod`: `#𝓕(N) ≡ #small(N) (mod 2)` for `N ≡ 11, 59 (mod 60)`
  (`2#𝓕(N) = Σ_{d∣N} χ₆₀(d)`, `SqrtFifteen.card_fundDomain`, and the pairing of divisors
  `DivisorPairing.sum_divisors_modEq_four`, as `χ₆₀(N) = 1`);
* `n42_parP330_mod_two`: the congruence holds modulo `2` for every such `D` (both sides are
  `≡ #small(D)`);
* `n42_LatP330`, `n42_parP330_iff_lat`: `n40_ParP330` is equivalent to the same congruence with
  `#small(D − 60k²)` replaced by `#𝓕(D − 60k²)`, i.e. to
  `#red(D) + 2#{(x, y, k) : k ≥ 1, 15y² + 60k² − x² = D, 0 < x < 3y} ≡ Σ_{𝓕(D)} σ₂ (mod 4)`,
  a statement about reduced forms and lattice points of one ternary form only;
* `n42_ParP330W`: the part of `n40_ParP330` for `D` outside the case `n25_kOne D`
  (`D = p^{4a+1}m²`); it suffices for v235 Theorem 246, Corollary 100 and v244 Corollary 106
  (`N42T246`). In the case `n25_kOne D` (e.g. `D = p` prime) the congruence determines
  `H(D) = h(−p)` modulo `4`, which is not given by congruence conditions on `p`.
-/

@[expose] public section

open Finset

namespace MockTheta.N42

open MockTheta.Z4 MockTheta.N25 MockTheta.N40 QSeries.Arithmetic

/-! ## `#𝓕(N)` modulo `2` -/

lemma n42_chi_pm {N : ℕ} (hN : N % 60 = 11 ∨ N % 60 = 59) :
    ∀ d ∈ N.divisors, SqrtFifteen.chi d = 1 ∨ SqrtFifteen.chi d = -1 := by
  intro d hd
  have hdvd := Nat.dvd_of_mem_divisors hd
  have h2 : ¬ 2 ∣ d := fun h ↦ by have := h.trans hdvd; omega
  have h3 : ¬ 3 ∣ d := fun h ↦ by have := h.trans hdvd; omega
  have h5 : ¬ 5 ∣ d := fun h ↦ by have := h.trans hdvd; omega
  rw [Nat.dvd_iff_mod_eq_zero] at h2 h3 h5
  rw [SqrtFifteen.chi_eq_one_iff, SqrtFifteen.chi_eq_neg_one_iff]
  have hr := Nat.mod_lt d (show 0 < 60 by norm_num)
  have e2 : d % 60 % 2 = d % 2 := Nat.mod_mod_of_dvd d (by norm_num)
  have e3 : d % 60 % 3 = d % 3 := Nat.mod_mod_of_dvd d (by norm_num)
  have e5 : d % 60 % 5 = d % 5 := Nat.mod_mod_of_dvd d (by norm_num)
  generalize d % 60 = r at hr e2 e3 e5 ⊢
  interval_cases r <;> omega

/-- For `N ≡ 11, 59 (mod 60)`: `#𝓕(N) ≡ #small(N) (mod 2)`. -/
theorem n42_card_FD_mod {N : ℕ} (hN : N % 60 = 11 ∨ N % 60 = 59) :
    ((n25_dFD N).card : ℤ) ≡ (z4_small N).card [ZMOD 2] := by
  have h := SqrtFifteen.card_fundDomain hN
  rw [← SqrtFifteen.rD_eq_sum_jacobiSym (Nat.odd_iff.2 (by omega))] at h
  have hm := DivisorPairing.sum_divisors_modEq_four (f := SqrtFifteen.chi) SqrtFifteen.chi_mul
    (N := N) (by omega) (N41.n41_nat_nsq (by omega)) (n42_chi_pm hN)
    (by rw [SqrtFifteen.chi_eq_one_iff]; omega)
  have e : SqrtFifteen.rD N = ∑ d ∈ N.divisors, SqrtFifteen.chi d := rfl
  rw [← e, ← h] at hm
  change 2 * ((n25_dFD N).card : ℤ) ≡ 2 * ((z4_small N).card : ℤ) [ZMOD 4] at hm
  unfold Int.ModEq at hm ⊢
  omega

/-- `σ₂ = (−1)^{y−1}(3y − x)` is odd on `𝓕(D)` for odd `D`. -/
lemma n42_σ2_odd {D : ℕ} (hD : D % 2 = 1) {p : ℤ × ℤ} (hp : p ∈ n25_dFD D) :
    n25_dσ2 p ≡ 1 [ZMOD 2] := by
  obtain ⟨x, y⟩ := p
  rw [n25_d_mem_FD] at hp
  obtain ⟨a, ha⟩ := Int.even_mul_pred_self x
  obtain ⟨b, hb⟩ := Int.even_mul_pred_self y
  have key : (D : ℤ) = 2 * (15 * b - a + 7 * y) + (y - x) := by
    linear_combination (-1 : ℤ) * hp.1 + 15 * hb - ha
  have hxy : (3 * y - x) % 2 = 1 := by omega
  unfold n25_dσ2 Int.ModEq
  rcases neg_one_pow_eq_or ℤ (y - 1).natAbs with h | h <;> rw [h] <;> omega

/-- `Σ_{𝓕(D)} σ₂ ≡ #𝓕(D) (mod 2)` for odd `D`. -/
lemma n42_sum_σ2_mod {D : ℕ} (hD : D % 2 = 1) :
    ∑ p ∈ n25_dFD D, n25_dσ2 p ≡ (n25_dFD D).card [ZMOD 2] := by
  rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  exact Int.ModEq.sum fun p hp ↦ n42_σ2_odd hD hp

/-- **`n40_ParP330` modulo `2`** holds for all `D ≡ 11, 59 (mod 60)`: both sides are
`≡ #small(D) (mod 2)`. -/
theorem n42_parP330_mod_two {D : ℕ} (hD : D % 60 = 11 ∨ D % 60 = 59) :
    ((z4_red D).card : ℤ) + 2 * ∑ k ∈ Icc 1 D, ((z4_small (D - 60 * k ^ 2)).card : ℤ) ≡
      ∑ p ∈ n25_dFD D, n25_dσ2 p [ZMOD 2] := by
  have h1 := n25_e_card_red_mod (D := D) (by omega) (by omega)
  have h2 := (n42_card_FD_mod hD).symm.trans (n42_sum_σ2_mod (D := D) (by omega)).symm
  have h3 := h1.trans h2
  unfold Int.ModEq at h3 ⊢
  omega

/-! ## The lattice form -/

/-- `n40_ParP330` with `#small(D − 60k²)` replaced by `#𝓕(D − 60k²)`: for `D ≡ 11, 59 (mod 60)`,
`#red(D) + 2Σ_{k ≥ 1, 60k² < D} #𝓕(D − 60k²) ≡ Σ_{(x,y)∈𝓕(D)} (−1)^{y−1}(3y − x) (mod 4)`;
the sum counts the points `(x, y, k)`, `k ≥ 1`, of `15y² + 60k² − x² = D` with `0 < x < 3y`. -/
def n42_LatP330 : Prop :=
  ∀ D : ℕ, (D % 60 = 11 ∨ D % 60 = 59) →
    ((z4_red D).card : ℤ) + 2 * ∑ k ∈ (Icc 1 D).filter (fun k ↦ 60 * k ^ 2 < D),
      ((n25_dFD (D - 60 * k ^ 2)).card : ℤ) ≡ ∑ p ∈ n25_dFD D, n25_dσ2 p [ZMOD 4]

lemma n42_small_lat {D : ℕ} (hD : D % 60 = 11 ∨ D % 60 = 59) :
    2 * ∑ k ∈ Icc 1 D, ((z4_small (D - 60 * k ^ 2)).card : ℤ) ≡
      2 * ∑ k ∈ (Icc 1 D).filter (fun k ↦ 60 * k ^ 2 < D),
        ((n25_dFD (D - 60 * k ^ 2)).card : ℤ) [ZMOD 4] := by
  rw [sum_filter]
  refine Int.ModEq.mul_left' (c := 2) (n := 2) (Int.ModEq.sum fun k _ ↦ ?_)
  split_ifs with hk
  · exact (n42_card_FD_mod (N := D - 60 * k ^ 2) (by omega)).symm
  · rw [show D - 60 * k ^ 2 = 0 by omega, n40_small_zero]; rfl

/-- `n40_ParP330` is equivalent to its lattice form `n42_LatP330`. -/
theorem n42_parP330_iff_lat : n40_ParP330 ↔ n42_LatP330 := by
  constructor
  · intro h D hD
    exact (Int.ModEq.add_left _ (n42_small_lat hD)).symm.trans (h D hD)
  · intro h D hD
    exact (Int.ModEq.add_left _ (n42_small_lat hD)).trans (h D hD)

/-! ## The part outside `n25_kOne` -/

/-- The part of `n40_ParP330` for `D` not of the form `p^{4a+1}m²` (`¬ n25_kOne D`). -/
def n42_ParP330W : Prop :=
  ∀ D : ℕ, (D % 60 = 11 ∨ D % 60 = 59) → ¬ n25_kOne D →
    ((z4_red D).card : ℤ) + 2 * ∑ k ∈ Icc 1 D, ((z4_small (D - 60 * k ^ 2)).card : ℤ) ≡
      ∑ p ∈ n25_dFD D, n25_dσ2 p [ZMOD 4]

lemma n42_parP330W_of (h : n40_ParP330) : n42_ParP330W := fun D hD _ ↦ h D hD

end MockTheta.N42
