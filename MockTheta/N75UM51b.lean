module

public import MockTheta.N75UM51
import Mathlib.Tactic

/-!
# v175 Observation M51 (a) for the even orders `82 ≤ N ≤ 104`

For each `N` a prime `P ≡ 1 mod N` and an element `w` of order `N` modulo `P`; the kernel
evaluates `n75_u_primCheck` and `n75_u_check` (`N75UM51.lean`).
-/

@[expose] public section

namespace MockTheta.N75

open MockTheta.RK

/-- Observation M51 (a) at `N = 82` (certificate modulo `1001303`, `w = 60393`). -/
theorem n75_u_M51_N82 : ∀ p : ℂ, IsPrimitiveRoot p 82 → ∀ s : ℕ, s < 82 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 82 s k) :=
  haveI : Fact (Nat.Prime 1001303) := ⟨by norm_num⟩
  n75_u_M51_of_check 1001303 82 60393 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 84` (certificate modulo `1000273`, `w = 836846`). -/
theorem n75_u_M51_N84 : ∀ p : ℂ, IsPrimitiveRoot p 84 → ∀ s : ℕ, s < 84 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 84 s k) :=
  haveI : Fact (Nat.Prime 1000273) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000273 84 836846 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 86` (certificate modulo `1000697`, `w = 818439`). -/
theorem n75_u_M51_N86 : ∀ p : ℂ, IsPrimitiveRoot p 86 → ∀ s : ℕ, s < 86 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 86 s k) :=
  haveI : Fact (Nat.Prime 1000697) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000697 86 818439 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 88` (certificate modulo `1000033`, `w = 716784`). -/
theorem n75_u_M51_N88 : ∀ p : ℂ, IsPrimitiveRoot p 88 → ∀ s : ℕ, s < 88 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 88 s k) :=
  haveI : Fact (Nat.Prime 1000033) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000033 88 716784 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 90` (certificate modulo `1000081`, `w = 515506`). -/
theorem n75_u_M51_N90 : ∀ p : ℂ, IsPrimitiveRoot p 90 → ∀ s : ℕ, s < 90 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 90 s k) :=
  haveI : Fact (Nat.Prime 1000081) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000081 90 515506 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 92` (certificate modulo `1000133`, `w = 656007`). -/
theorem n75_u_M51_N92 : ∀ p : ℂ, IsPrimitiveRoot p 92 → ∀ s : ℕ, s < 92 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 92 s k) :=
  haveI : Fact (Nat.Prime 1000133) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000133 92 656007 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 94` (certificate modulo `1000537`, `w = 518144`). -/
theorem n75_u_M51_N94 : ∀ p : ℂ, IsPrimitiveRoot p 94 → ∀ s : ℕ, s < 94 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 94 s k) :=
  haveI : Fact (Nat.Prime 1000537) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000537 94 518144 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 96` (certificate modulo `1000033`, `w = 995866`). -/
theorem n75_u_M51_N96 : ∀ p : ℂ, IsPrimitiveRoot p 96 → ∀ s : ℕ, s < 96 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 96 s k) :=
  haveI : Fact (Nat.Prime 1000033) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000033 96 995866 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 98` (certificate modulo `1000679`, `w = 229772`). -/
theorem n75_u_M51_N98 : ∀ p : ℂ, IsPrimitiveRoot p 98 → ∀ s : ℕ, s < 98 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 98 s k) :=
  haveI : Fact (Nat.Prime 1000679) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000679 98 229772 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 100` (certificate modulo `1001401`, `w = 787229`). -/
theorem n75_u_M51_N100 : ∀ p : ℂ, IsPrimitiveRoot p 100 → ∀ s : ℕ, s < 100 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 100 s k) :=
  haveI : Fact (Nat.Prime 1001401) := ⟨by norm_num⟩
  n75_u_M51_of_check 1001401 100 787229 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 102` (certificate modulo `999907`, `w = 149151`). -/
theorem n75_u_M51_N102 : ∀ p : ℂ, IsPrimitiveRoot p 102 → ∀ s : ℕ, s < 102 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 102 s k) :=
  haveI : Fact (Nat.Prime 999907) := ⟨by norm_num⟩
  n75_u_M51_of_check 999907 102 149151 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 104` (certificate modulo `999961`, `w = 780538`). -/
theorem n75_u_M51_N104 : ∀ p : ℂ, IsPrimitiveRoot p 104 → ∀ s : ℕ, s < 104 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 104 s k) :=
  haveI : Fact (Nat.Prime 999961) := ⟨by norm_num⟩
  n75_u_M51_of_check 999961 104 780538 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

end MockTheta.N75
