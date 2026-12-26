module

public import MockTheta.N77O9C146
public import MockTheta.N77O9C5D01
public import MockTheta.N77O9C5D02
public import MockTheta.N77O9C5D03
public import MockTheta.N77O9C5D04
public import MockTheta.N77O9C5D05
public import MockTheta.N77O9C5D06
public import MockTheta.N77O9C5D07
public import MockTheta.N77O9C5D08
public import MockTheta.N77O9C5D09
public import MockTheta.N77O9C5D10
public import MockTheta.N77O9C5D11
public import MockTheta.N77O9C5D12
public import MockTheta.N77O9C5D13
public import MockTheta.N77O9C5D14
public import MockTheta.N77O9C5D15
public import MockTheta.N77O9C5D16
public import MockTheta.N77O9C5D17
import Mathlib.Tactic

/-!
# v278 Corollary 146 (5) and Corollary 146 whole

`n77_o9_c146_five`: `𝒲̃_{[h]}(T; p₀) ≠ 0` on `|T| = 1` for every primitive `2h`-th root of unity
`p₀` and every `1 ≤ h ≤ 2000`, `h ≠ 3`: `h = 1` directly, every other `h` by a certificate for
Theorem 312 (1) checked in the kernel (`N77O9C5D01`–`N77O9C5D17`, checker `n77_o9_chk`, sound by
`n77_o9_chk_sound`). `n77_o9_c146_whole` combines this with (1)–(4) and the consequence.
-/

@[expose] public section

open Complex Filter Topology
open scoped Real

namespace MockTheta.N77

open MockTheta.Z2 MockTheta.N50 MockTheta.N53

/-- **Corollary 146 (5)**: no zero on `|T| = 1` for every `1 ≤ h ≤ 2000`, `h ≠ 3`. -/
theorem n77_o9_c146_five : ∀ h : ℕ, 1 ≤ h → h ≤ 2000 → h ≠ 3 → n77_o9_NZ h := by
  intro h h1 h2 h3
  rcases Nat.lt_or_ge h 2 with hl0 | hg0
  · obtain rfl : h = 1 := by omega
    exact n77_o9_nz_one
  rcases Nat.lt_or_ge h 631 with hl1 | hg1
  · exact n77_o9_nzD01 h (by omega) (by omega) h3
  rcases Nat.lt_or_ge h 845 with hl2 | hg2
  · exact n77_o9_nzD02 h (by omega) (by omega) h3
  rcases Nat.lt_or_ge h 1000 with hl3 | hg3
  · exact n77_o9_nzD03 h (by omega) (by omega) h3
  rcases Nat.lt_or_ge h 1126 with hl4 | hg4
  · exact n77_o9_nzD04 h (by omega) (by omega) h3
  rcases Nat.lt_or_ge h 1234 with hl5 | hg5
  · exact n77_o9_nzD05 h (by omega) (by omega) h3
  rcases Nat.lt_or_ge h 1329 with hl6 | hg6
  · exact n77_o9_nzD06 h (by omega) (by omega) h3
  rcases Nat.lt_or_ge h 1415 with hl7 | hg7
  · exact n77_o9_nzD07 h (by omega) (by omega) h3
  rcases Nat.lt_or_ge h 1494 with hl8 | hg8
  · exact n77_o9_nzD08 h (by omega) (by omega) h3
  rcases Nat.lt_or_ge h 1567 with hl9 | hg9
  · exact n77_o9_nzD09 h (by omega) (by omega) h3
  rcases Nat.lt_or_ge h 1636 with hl10 | hg10
  · exact n77_o9_nzD10 h (by omega) (by omega) h3
  rcases Nat.lt_or_ge h 1700 with hl11 | hg11
  · exact n77_o9_nzD11 h (by omega) (by omega) h3
  rcases Nat.lt_or_ge h 1761 with hl12 | hg12
  · exact n77_o9_nzD12 h (by omega) (by omega) h3
  rcases Nat.lt_or_ge h 1819 with hl13 | hg13
  · exact n77_o9_nzD13 h (by omega) (by omega) h3
  rcases Nat.lt_or_ge h 1874 with hl14 | hg14
  · exact n77_o9_nzD14 h (by omega) (by omega) h3
  rcases Nat.lt_or_ge h 1927 with hl15 | hg15
  · exact n77_o9_nzD15 h (by omega) (by omega) h3
  rcases Nat.lt_or_ge h 1978 with hl16 | hg16
  · exact n77_o9_nzD16 h (by omega) (by omega) h3
  exact n77_o9_nzD17 h (by omega) (by omega) h3

/-- **v278 Corollary 146**: `𝒲̃_{[h]}(T; p₀) ≠ 0` on `|T| = 1` for every primitive `2h`-th root of
unity `p₀` (`n77_o9_NZ h`) in the cases (1)–(4) of `n77_o9_c146` and (5) every `1 ≤ h ≤ 2000`,
`h ≠ 3`; for every `h > 0` with `n77_o9_NZ h` and `0 < a < 1`,
`S_{h,k}(z) = 𝒲̃_{[h]}(T₀; p₀)Π(z; h/k)(1 + O(h/k))` and `(1/k)log|S_{h,k}(z)| → Vol(z)/(2πh)`.

Scope: as in `n77_o9_c146` for (1)–(4). (5): the `𝔽_q`-gcd computations of the text are replaced
by 1998 certificates `(h, q, ρ, ρ', ps)` for Theorem 312 (1) (`h = 2` and `4 ≤ h ≤ 2000`; `h = 1`
directly), each checked in the kernel by `n77_o9_chk` (the extended Euclidean algorithm on
Kronecker-packed polynomials, its result verified by one identity between natural numbers;
`n77_o9_chk_sound`); `q` is the first prime `≡ 1 (mod 2h)` for which the chosen `ρ` works
(`q = 73` for `h = 4`).
[formalises: v278 Corollary 146] -/
theorem n77_o9_c146_whole :
    (n77_o9_NZ 1 ∧ ∀ a : ℕ, 1 ≤ a → n77_o9_NZ (2 ^ a)) ∧
    (∀ ℓ a : ℕ, ℓ.Prime → 5 ≤ ℓ → 1 ≤ a → n77_o9_NZ (ℓ ^ a)) ∧
    (∀ a r : ℕ, 1 ≤ a → Odd r → ¬ (2 : ℤ) ∣ zf_N r → n77_o9_NZ (2 ^ a * r)) ∧
    (∀ a r : ℕ, 1 ≤ a → r ∈ ({5, 9, 11, 13, 15} : Finset ℕ) → n77_o9_NZ (2 ^ a * r)) ∧
    (∀ ℓ a : ℕ, ℓ.Prime → 5 ≤ ℓ → 1 ≤ a → ℓ ≠ 17 → n77_o9_NZ (2 * ℓ ^ a)) ∧
    (∀ ℓ a : ℕ, ℓ.Prime → 5 ≤ ℓ → 1 ≤ a → ℓ ∉ ({17, 41, 73, 89, 3217} : Finset ℕ) →
      n77_o9_NZ (4 * ℓ ^ a)) ∧
    (∀ h : ℕ, 1 ≤ h → h ≤ 2000 → h ≠ 3 → n77_o9_NZ h) ∧
    (∀ h : ℕ, 0 < h → n77_o9_NZ h → ∀ a : ℝ, 0 < a → a < 1 →
      (∃ k₀ : ℕ, ∃ C : ℝ, ∀ k : ℕ, Odd k → h.Coprime k → k₀ ≤ k →
        ‖n77_o9_S h k (cexp (2 * π * I * a)) -
            n77_o9_W h (n50_t291_p0 h k) (n77_o9_T0 h k a) * n53_Pi a (k / h)‖ ≤
          C * (h / k) * ‖n77_o9_W h (n50_t291_p0 h k) (n77_o9_T0 h k a) * n53_Pi a (k / h)‖) ∧
      (∀ ks : ℕ → ℕ, (∀ n, Odd (ks n) ∧ h.Coprime (ks n)) → Tendsto ks atTop atTop →
        Tendsto (fun n ↦ Real.log ‖n77_o9_S h (ks n) (cexp (2 * π * I * a))‖ / ks n) atTop
          (𝓝 (n53_Vol a / (2 * π * h))))) :=
  ⟨n77_o9_c146.1, n77_o9_c146.2.1, n77_o9_c146.2.2.1, n77_o9_c146.2.2.2.1,
    n77_o9_c146.2.2.2.2.1, n77_o9_c146.2.2.2.2.2.1, n77_o9_c146_five,
    n77_o9_c146.2.2.2.2.2.2⟩

end MockTheta.N77
