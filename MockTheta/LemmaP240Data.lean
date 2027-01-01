module

public import MockTheta.BallF
import Mathlib.Tactic

/-!
# v210, Lemma P240: the polynomials `V`, `U`

`V(𝗌) = Σ_n V_n𝗌ⁿ` approximates `(u(𝗌) − u₀)/𝗌` and `U = (𝗌V)′`, from the Taylor coefficients of
`u(𝗌)` computed numerically (`tmp/p240/coeffs.py`, not part of the proof), rounded to multiples of
`2⁻⁶⁴`; `V_n` is real for even `n` and imaginary for odd `n`.
-/

@[expose] public section

namespace MockTheta.Ball

/-- The coefficients of `V`. -/
def Vc : List B := [⟨13715081703137661861, 0, 0⟩,
  ⟨0, -1989830592923640128, 0⟩,
  ⟨845014371625487365, 0, 0⟩,
  ⟨0, 424062523299133144, 0⟩,
  ⟨-257833473286359643, 0, 0⟩,
  ⟨0, -181996041084372507, 0⟩,
  ⟨142830192996309530, 0, 0⟩,
  ⟨0, 120845454848481752, 0⟩,
  ⟨-107956719490400753, 0, 0⟩,
  ⟨0, -100433344071714227, 0⟩,
  ⟨96404012905765224, 0, 0⟩,
  ⟨0, 94868893461790383, 0⟩,
  ⟨-95273769214933683, 0, 0⟩]

/-- The coefficients of `U`. -/
def Uc : List B := [⟨13715081703137661861, 0, 0⟩,
  ⟨0, -3979661185847280256, 0⟩,
  ⟨2535043114876462095, 0, 0⟩,
  ⟨0, 1696250093196532576, 0⟩,
  ⟨-1289167366431798215, 0, 0⟩,
  ⟨0, -1091976246506235042, 0⟩,
  ⟨999811350974166710, 0, 0⟩,
  ⟨0, 966763638787854016, 0⟩,
  ⟨-971610475413606777, 0, 0⟩,
  ⟨0, -1004333440717142270, 0⟩,
  ⟨1060444141963417464, 0, 0⟩,
  ⟨0, 1138426721541484596, 0⟩,
  ⟨-1238558999794137879, 0, 0⟩]

end MockTheta.Ball
