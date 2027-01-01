module

public import MockTheta.N23Defs
public import MockTheta.N22Defs
import Mathlib.Tactic

/-!
# The objects of v85/v86 over `ℂ`: `MockTheta.N23Defs` and `MockTheta.N22Defs` agree

`MockTheta.N22Defs` defines `Hi`, `t_n`, `Tt`, `Θ_d`, `𝒯̂_d`, `Ĝ_d` of v85/v86 as functions of
complex variables (`n22_Hi`, …, `n22_Ghat`); `MockTheta.N23Defs` has the same definitions
(`n23_Hi`, …, `n23_Ghat`), written independently at the same time. They are equal, the first
five by `rfl`. The tagged results of the `N23` files on `Ĝ_d` are stated with `n22_Ghat`.
-/

@[expose] public section

namespace MockTheta.N23

open MockTheta.N22

theorem n23_Hi_eq_n22 (s ζ : ℂ) : n23_Hi s ζ = n22_Hi s ζ := rfl

theorem n23_tail_eq_n22 (s : ℂ) (n : ℕ) : n23_tail s n = n22_t s n := rfl

theorem n23_Tt_eq_n22 (s ζ : ℂ) : n23_Tt s ζ = n22_Tt s ζ := rfl

theorem n23_Theta_eq_n22 (s d ζ : ℂ) : n23_Theta s d ζ = n22_Theta s d ζ := rfl

theorem n23_That_eq_n22 (s d ζ : ℂ) : n23_That s d ζ = n22_That s d ζ := rfl

theorem n23_Ghat_eq_n22 (s d ζ : ℂ) : n23_Ghat s d ζ = n22_Ghat s d ζ := by
  rw [n23_Ghat, n22_Ghat, n23_Hi_eq_n22, n23_Hi_eq_n22, n23_That_eq_n22, n23_That_eq_n22]
  ring

end MockTheta.N23
