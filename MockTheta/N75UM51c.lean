module

public import MockTheta.N75UM51
import Mathlib.Tactic

/-!
# v175 Observation M51 (a) for the even orders `106 ≤ N ≤ 120`

For each `N` a prime `P ≡ 1 mod N` and an element `w` of order `N` modulo `P`; the kernel
evaluates `n75_u_primCheck` and `n75_u_check` (`N75UM51.lean`).
-/

@[expose] public section

namespace MockTheta.N75

open MockTheta.RK

/-- Observation M51 (a) at `N = 106` (certificate modulo `1000429`, `w = 978716`). -/
theorem n75_u_M51_N106 : ∀ p : ℂ, IsPrimitiveRoot p 106 → ∀ s : ℕ, s < 106 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 106 s k) :=
  haveI : Fact (Nat.Prime 1000429) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000429 106 978716 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 108` (certificate modulo `1000081`, `w = 367175`). -/
theorem n75_u_M51_N108 : ∀ p : ℂ, IsPrimitiveRoot p 108 → ∀ s : ℕ, s < 108 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 108 s k) :=
  haveI : Fact (Nat.Prime 1000081) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000081 108 367175 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 110` (certificate modulo `1000121`, `w = 457133`). -/
theorem n75_u_M51_N110 : ∀ p : ℂ, IsPrimitiveRoot p 110 → ∀ s : ℕ, s < 110 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 110 s k) :=
  haveI : Fact (Nat.Prime 1000121) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000121 110 457133 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 112` (certificate modulo `1000273`, `w = 730924`). -/
theorem n75_u_M51_N112 : ∀ p : ℂ, IsPrimitiveRoot p 112 → ∀ s : ℕ, s < 112 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 112 s k) :=
  haveI : Fact (Nat.Prime 1000273) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000273 112 730924 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 114` (certificate modulo `1000579`, `w = 519604`). -/
theorem n75_u_M51_N114 : ∀ p : ℂ, IsPrimitiveRoot p 114 → ∀ s : ℕ, s < 114 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 114 s k) :=
  haveI : Fact (Nat.Prime 1000579) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000579 114 519604 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 116` (certificate modulo `1000037`, `w = 575066`). -/
theorem n75_u_M51_N116 : ∀ p : ℂ, IsPrimitiveRoot p 116 → ∀ s : ℕ, s < 116 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 116 s k) :=
  haveI : Fact (Nat.Prime 1000037) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000037 116 575066 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 118` (certificate modulo `1001467`, `w = 121670`). -/
theorem n75_u_M51_N118 : ∀ p : ℂ, IsPrimitiveRoot p 118 → ∀ s : ℕ, s < 118 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 118 s k) :=
  haveI : Fact (Nat.Prime 1001467) := ⟨by norm_num⟩
  n75_u_M51_of_check 1001467 118 121670 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 120` (certificate modulo `999961`, `w = 882429`). -/
theorem n75_u_M51_N120 : ∀ p : ℂ, IsPrimitiveRoot p 120 → ∀ s : ℕ, s < 120 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 120 s k) :=
  haveI : Fact (Nat.Prime 999961) := ⟨by norm_num⟩
  n75_u_M51_of_check 999961 120 882429 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

end MockTheta.N75
