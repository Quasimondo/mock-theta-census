module

public import MockTheta.N75UM51
import Mathlib.Tactic

/-!
# v175 Observation M51 (a) for the even orders `2 ≤ N ≤ 80`

For each `N` a prime `P ≡ 1 mod N` and an element `w` of order `N` modulo `P`; the kernel
evaluates `n75_u_primCheck` and `n75_u_check` (`N75UM51.lean`).
-/

@[expose] public section

namespace MockTheta.N75

open MockTheta.RK

/-- Observation M51 (a) at `N = 2` (certificate modulo `1000003`, `w = 1000002`). -/
theorem n75_u_M51_N2 : ∀ p : ℂ, IsPrimitiveRoot p 2 → ∀ s : ℕ, s < 2 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 2 s k) :=
  haveI : Fact (Nat.Prime 1000003) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000003 2 1000002 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 4` (certificate modulo `1000033`, `w = 649529`). -/
theorem n75_u_M51_N4 : ∀ p : ℂ, IsPrimitiveRoot p 4 → ∀ s : ℕ, s < 4 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 4 s k) :=
  haveI : Fact (Nat.Prime 1000033) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000033 4 649529 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 6` (certificate modulo `1000003`, `w = 499502`). -/
theorem n75_u_M51_N6 : ∀ p : ℂ, IsPrimitiveRoot p 6 → ∀ s : ℕ, s < 6 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 6 s k) :=
  haveI : Fact (Nat.Prime 1000003) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000003 6 499502 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 8` (certificate modulo `1000033`, `w = 842472`). -/
theorem n75_u_M51_N8 : ∀ p : ℂ, IsPrimitiveRoot p 8 → ∀ s : ℕ, s < 8 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 8 s k) :=
  haveI : Fact (Nat.Prime 1000033) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000033 8 842472 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 10` (certificate modulo `1000081`, `w = 379427`). -/
theorem n75_u_M51_N10 : ∀ p : ℂ, IsPrimitiveRoot p 10 → ∀ s : ℕ, s < 10 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 10 s k) :=
  haveI : Fact (Nat.Prime 1000081) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000081 10 379427 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 12` (certificate modulo `1000033`, `w = 385966`). -/
theorem n75_u_M51_N12 : ∀ p : ℂ, IsPrimitiveRoot p 12 → ∀ s : ℕ, s < 12 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 12 s k) :=
  haveI : Fact (Nat.Prime 1000033) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000033 12 385966 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 14` (certificate modulo `1000133`, `w = 199730`). -/
theorem n75_u_M51_N14 : ∀ p : ℂ, IsPrimitiveRoot p 14 → ∀ s : ℕ, s < 14 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 14 s k) :=
  haveI : Fact (Nat.Prime 1000133) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000133 14 199730 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 16` (certificate modulo `1000033`, `w = 971018`). -/
theorem n75_u_M51_N16 : ∀ p : ℂ, IsPrimitiveRoot p 16 → ∀ s : ℕ, s < 16 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 16 s k) :=
  haveI : Fact (Nat.Prime 1000033) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000033 16 971018 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 18` (certificate modulo `1000081`, `w = 6329`). -/
theorem n75_u_M51_N18 : ∀ p : ℂ, IsPrimitiveRoot p 18 → ∀ s : ℕ, s < 18 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 18 s k) :=
  haveI : Fact (Nat.Prime 1000081) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000081 18 6329 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 20` (certificate modulo `1000081`, `w = 605181`). -/
theorem n75_u_M51_N20 : ∀ p : ℂ, IsPrimitiveRoot p 20 → ∀ s : ℕ, s < 20 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 20 s k) :=
  haveI : Fact (Nat.Prime 1000081) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000081 20 605181 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 22` (certificate modulo `1000033`, `w = 212085`). -/
theorem n75_u_M51_N22 : ∀ p : ℂ, IsPrimitiveRoot p 22 → ∀ s : ℕ, s < 22 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 22 s k) :=
  haveI : Fact (Nat.Prime 1000033) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000033 22 212085 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 24` (certificate modulo `1000033`, `w = 879518`). -/
theorem n75_u_M51_N24 : ∀ p : ℂ, IsPrimitiveRoot p 24 → ∀ s : ℕ, s < 24 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 24 s k) :=
  haveI : Fact (Nat.Prime 1000033) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000033 24 879518 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 26` (certificate modulo `1000039`, `w = 980076`). -/
theorem n75_u_M51_N26 : ∀ p : ℂ, IsPrimitiveRoot p 26 → ∀ s : ℕ, s < 26 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 26 s k) :=
  haveI : Fact (Nat.Prime 1000039) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000039 26 980076 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 28` (certificate modulo `1000133`, `w = 317239`). -/
theorem n75_u_M51_N28 : ∀ p : ℂ, IsPrimitiveRoot p 28 → ∀ s : ℕ, s < 28 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 28 s k) :=
  haveI : Fact (Nat.Prime 1000133) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000133 28 317239 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 30` (certificate modulo `1000081`, `w = 455647`). -/
theorem n75_u_M51_N30 : ∀ p : ℂ, IsPrimitiveRoot p 30 → ∀ s : ℕ, s < 30 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 30 s k) :=
  haveI : Fact (Nat.Prime 1000081) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000081 30 455647 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 32` (certificate modulo `1000033`, `w = 62186`). -/
theorem n75_u_M51_N32 : ∀ p : ℂ, IsPrimitiveRoot p 32 → ∀ s : ℕ, s < 32 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 32 s k) :=
  haveI : Fact (Nat.Prime 1000033) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000033 32 62186 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 34` (certificate modulo `1000213`, `w = 146034`). -/
theorem n75_u_M51_N34 : ∀ p : ℂ, IsPrimitiveRoot p 34 → ∀ s : ℕ, s < 34 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 34 s k) :=
  haveI : Fact (Nat.Prime 1000213) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000213 34 146034 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 36` (certificate modulo `1000081`, `w = 953873`). -/
theorem n75_u_M51_N36 : ∀ p : ℂ, IsPrimitiveRoot p 36 → ∀ s : ℕ, s < 36 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 36 s k) :=
  haveI : Fact (Nat.Prime 1000081) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000081 36 953873 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 38` (certificate modulo `1000199`, `w = 58148`). -/
theorem n75_u_M51_N38 : ∀ p : ℂ, IsPrimitiveRoot p 38 → ∀ s : ℕ, s < 38 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 38 s k) :=
  haveI : Fact (Nat.Prime 1000199) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000199 38 58148 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 40` (certificate modulo `1000081`, `w = 666498`). -/
theorem n75_u_M51_N40 : ∀ p : ℂ, IsPrimitiveRoot p 40 → ∀ s : ℕ, s < 40 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 40 s k) :=
  haveI : Fact (Nat.Prime 1000081) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000081 40 666498 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 42` (certificate modulo `999979`, `w = 867761`). -/
theorem n75_u_M51_N42 : ∀ p : ℂ, IsPrimitiveRoot p 42 → ∀ s : ℕ, s < 42 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 42 s k) :=
  haveI : Fact (Nat.Prime 999979) := ⟨by norm_num⟩
  n75_u_M51_of_check 999979 42 867761 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 44` (certificate modulo `1000033`, `w = 348510`). -/
theorem n75_u_M51_N44 : ∀ p : ℂ, IsPrimitiveRoot p 44 → ∀ s : ℕ, s < 44 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 44 s k) :=
  haveI : Fact (Nat.Prime 1000033) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000033 44 348510 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 46` (certificate modulo `1000133`, `w = 955878`). -/
theorem n75_u_M51_N46 : ∀ p : ℂ, IsPrimitiveRoot p 46 → ∀ s : ℕ, s < 46 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 46 s k) :=
  haveI : Fact (Nat.Prime 1000133) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000133 46 955878 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 48` (certificate modulo `1000033`, `w = 363328`). -/
theorem n75_u_M51_N48 : ∀ p : ℂ, IsPrimitiveRoot p 48 → ∀ s : ℕ, s < 48 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 48 s k) :=
  haveI : Fact (Nat.Prime 1000033) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000033 48 363328 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 50` (certificate modulo `1000151`, `w = 790104`). -/
theorem n75_u_M51_N50 : ∀ p : ℂ, IsPrimitiveRoot p 50 → ∀ s : ℕ, s < 50 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 50 s k) :=
  haveI : Fact (Nat.Prime 1000151) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000151 50 790104 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 52` (certificate modulo `999961`, `w = 330701`). -/
theorem n75_u_M51_N52 : ∀ p : ℂ, IsPrimitiveRoot p 52 → ∀ s : ℕ, s < 52 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 52 s k) :=
  haveI : Fact (Nat.Prime 999961) := ⟨by norm_num⟩
  n75_u_M51_of_check 999961 52 330701 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 54` (certificate modulo `1000081`, `w = 561339`). -/
theorem n75_u_M51_N54 : ∀ p : ℂ, IsPrimitiveRoot p 54 → ∀ s : ℕ, s < 54 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 54 s k) :=
  haveI : Fact (Nat.Prime 1000081) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000081 54 561339 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 56` (certificate modulo `1000273`, `w = 83384`). -/
theorem n75_u_M51_N56 : ∀ p : ℂ, IsPrimitiveRoot p 56 → ∀ s : ℕ, s < 56 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 56 s k) :=
  haveI : Fact (Nat.Prime 1000273) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000273 56 83384 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 58` (certificate modulo `999979`, `w = 952739`). -/
theorem n75_u_M51_N58 : ∀ p : ℂ, IsPrimitiveRoot p 58 → ∀ s : ℕ, s < 58 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 58 s k) :=
  haveI : Fact (Nat.Prime 999979) := ⟨by norm_num⟩
  n75_u_M51_of_check 999979 58 952739 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 60` (certificate modulo `999961`, `w = 309770`). -/
theorem n75_u_M51_N60 : ∀ p : ℂ, IsPrimitiveRoot p 60 → ∀ s : ℕ, s < 60 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 60 s k) :=
  haveI : Fact (Nat.Prime 999961) := ⟨by norm_num⟩
  n75_u_M51_of_check 999961 60 309770 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 62` (certificate modulo `1000619`, `w = 861174`). -/
theorem n75_u_M51_N62 : ∀ p : ℂ, IsPrimitiveRoot p 62 → ∀ s : ℕ, s < 62 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 62 s k) :=
  haveI : Fact (Nat.Prime 1000619) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000619 62 861174 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 64` (certificate modulo `1000193`, `w = 896301`). -/
theorem n75_u_M51_N64 : ∀ p : ℂ, IsPrimitiveRoot p 64 → ∀ s : ℕ, s < 64 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 64 s k) :=
  haveI : Fact (Nat.Prime 1000193) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000193 64 896301 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 66` (certificate modulo `1000033`, `w = 249777`). -/
theorem n75_u_M51_N66 : ∀ p : ℂ, IsPrimitiveRoot p 66 → ∀ s : ℕ, s < 66 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 66 s k) :=
  haveI : Fact (Nat.Prime 1000033) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000033 66 249777 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 68` (certificate modulo `1000213`, `w = 361400`). -/
theorem n75_u_M51_N68 : ∀ p : ℂ, IsPrimitiveRoot p 68 → ∀ s : ℕ, s < 68 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 68 s k) :=
  haveI : Fact (Nat.Prime 1000213) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000213 68 361400 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 70` (certificate modulo `1000231`, `w = 173894`). -/
theorem n75_u_M51_N70 : ∀ p : ℂ, IsPrimitiveRoot p 70 → ∀ s : ℕ, s < 70 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 70 s k) :=
  haveI : Fact (Nat.Prime 1000231) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000231 70 173894 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 72` (certificate modulo `1000081`, `w = 957736`). -/
theorem n75_u_M51_N72 : ∀ p : ℂ, IsPrimitiveRoot p 72 → ∀ s : ℕ, s < 72 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 72 s k) :=
  haveI : Fact (Nat.Prime 1000081) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000081 72 957736 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 74` (certificate modulo `1000037`, `w = 262783`). -/
theorem n75_u_M51_N74 : ∀ p : ℂ, IsPrimitiveRoot p 74 → ∀ s : ℕ, s < 74 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 74 s k) :=
  haveI : Fact (Nat.Prime 1000037) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000037 74 262783 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 76` (certificate modulo `1000313`, `w = 814406`). -/
theorem n75_u_M51_N76 : ∀ p : ℂ, IsPrimitiveRoot p 76 → ∀ s : ℕ, s < 76 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 76 s k) :=
  haveI : Fact (Nat.Prime 1000313) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000313 76 814406 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 78` (certificate modulo `999961`, `w = 969814`). -/
theorem n75_u_M51_N78 : ∀ p : ℂ, IsPrimitiveRoot p 78 → ∀ s : ℕ, s < 78 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 78 s k) :=
  haveI : Fact (Nat.Prime 999961) := ⟨by norm_num⟩
  n75_u_M51_of_check 999961 78 969814 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- Observation M51 (a) at `N = 80` (certificate modulo `1000081`, `w = 956967`). -/
theorem n75_u_M51_N80 : ∀ p : ℂ, IsPrimitiveRoot p 80 → ∀ s : ℕ, s < 80 → ∀ k : ℤ,
    (rk_Ts p s k = 0 ↔ n75_u_famP 80 s k) :=
  haveI : Fact (Nat.Prime 1000081) := ⟨by norm_num⟩
  n75_u_M51_of_check 1000081 80 956967 (by decide) (by norm_num) (by decide +kernel)
    (by decide +kernel)

end MockTheta.N75
