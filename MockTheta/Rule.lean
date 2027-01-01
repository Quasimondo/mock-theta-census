module

public import MockTheta.Theorem148
import Mathlib.Tactic

/-!
# The rule of v101 and v105 for the series `A_α`, `B_α`

The series (`docs/blr-components-theorems-v1.md` §0.2, v105 §1): with `p = 2k + 3`,

* `B_α(k, ℓ; q) = Σ_{n≥0} (−1)ⁿq^{n(n+1)/2}(q)ₙ·ψ_m(qⁿ)·H_n(k, ℓ; 0; q)`, `α = p − 2m`;
* `A_α(k, ℓ; q) = Σ_{n≥1} (−1)ⁿq^{n(n−1)/2}(q)_{n−1}·φ_α(qⁿ)·H_n(k, ℓ; 1; q)`;

with `H_n(k, ℓ; b; q) = Σ_{n = n_k ≥ n_{k−1} ≥ … ≥ n₁ ≥ 0} Π_{i=1}^{k−1} q^{n_i²+(1−b)n_i}·
[n_{i+1} − n_i + c_i; n_{i+1} − n_i]_q`, `c_i = Σ_{r≤i}(2n_r + χ_r) − b·i`, `χ_r = [ℓ > r]`.

**The rule** (v101 §1, v105 §2). At `q = 1/Q` only the factor `i = k − 1` of `H_n` and the weight
depend on `n`; with `x = qⁿ = Q^{−n}` they are a Laurent polynomial in `x`. Sum over `n` first and
put, for every `j ∈ ℤ`,

* `Σ_{n≥0} Q^{jn}·Q^{−n(n+1)}(Q)ₙ := u_j` (family of `B_α`,
  `(−1)ⁿq^{n(n+1)/2}(q)ₙ = Q^{−n(n+1)}(Q)ₙ`),
* `Σ_{n≥1} Q^{jn}·Q^{−n²}(Q)_{n−1} := Q^{j−1}u_{j−1}` (family of `A_α`,
  `(−1)ⁿq^{n(n−1)/2}(q)_{n−1} = −Qⁿ·Q^{−n²}(Q)_{n−1}`),

with the lattice values `u_j` of `k = 1` (`uZ`: `u₀ = −𝒩⁻_{(3,1)}`, `u₋₁ = −Q𝒩⁻_{(1,1)}` and the
three-term relation, as in Theorem 144 of v149). In terms of `x`, `Q^{jn} = x^{−j}`, so the sum over
`n` of the kernel times a Laurent polynomial `F(x)` is `Λ[F] = Σ_e F_e·u_{−e}` (`Lam uZ`) for
`B_α`, and `Σ_e F_e·Q^{−e−1}u_{−e−1}` (`Lam uRA`) for `A_α`. The rule of the series is then the sum
over the tuples `(n₁, …, n_{k−1})` (Theorem 141 of v145 for its convergence).

Conventions here: `k = K + 2` (`k ≥ 2`); a tuple is given by its increments
`d : Fin (K + 1) → ℕ`, `n_i = d₁ + … + d_i`, written with indices from `0` (`nN`, `cN`); the factor
`[n − m + c; n − m]_q` (`m = n_{k−1}`, `c = c_{k−1}`) is the polynomial
`Π_{t=1}^{c} (1 − q^{t−m}x)/(1 − q^t)` in `x = qⁿ`, as in v101 §1, where the sum over `n ≥ m` is
written as the sum over `n ≥ 0`; tuples with some `c_i < 0` contribute `0` (v101 §1).
-/

@[expose] public section

open Finset PowerSeries Filter
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

namespace MockTheta.V152

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ K

/-! ## The tuples of `H_n(k, ℓ; b; q)` -/

/-- `q = 1/Q` in `K((s))`. -/
noncomputable def qi : K⸨X⸩ := ((sL : K⸨X⸩) ^ 2)⁻¹

/-- The increments of a tuple, extended by `0`: `extD d r = d_{r+1}` for `r ≤ K`. -/
def extD {K' : ℕ} (d : Fin (K' + 1) → ℕ) (r : ℕ) : ℕ := if h : r < K' + 1 then d ⟨r, h⟩ else 0

/-- `χ_{i+1} = [ℓ > i + 1]` (index `i` from `0`). -/
def chiR (ℓ i : ℕ) : ℤ := if i + 1 < ℓ then 1 else 0

/-- `n_{i+1} = d₁ + … + d_{i+1}` (index `i` from `0`). -/
def nN (e : ℕ → ℕ) (i : ℕ) : ℕ := ∑ r ∈ range (i + 1), e r

/-- `c_{i+1} = Σ_{r≤i+1}(2n_r + χ_r) − b·(i + 1)` (index `i` from `0`). -/
def cN (ℓ b : ℕ) (e : ℕ → ℕ) (i : ℕ) : ℤ :=
  ∑ r ∈ range (i + 1), (2 * (nN e r : ℤ) + chiR ℓ r) - b * ((i : ℤ) + 1)

/-- `[a + c; a]_q` at `q = 1/Q`, `0` for `a + c < 0`. -/
noncomputable def gaussQi (top : ℤ) (a : ℕ) : K⸨X⸩ :=
  if 0 ≤ top then qChoose (qi (K := K)) top.toNat a else 0

/-- The factors of `H_n(k, ℓ; b; q)` at `q = 1/Q` that do not depend on `n`, for `k = K + 2` and
the increments `e`: `Π_{i≤k−1} q^{n_i²+(1−b)n_i}·Π_{i≤k−2} [n_{i+1} − n_i + c_i; n_{i+1} − n_i]_q`
(`b ∈ {0, 1}`). -/
noncomputable def constH (ℓ b K' : ℕ) (e : ℕ → ℕ) : K⸨X⸩ :=
  (∏ i ∈ range (K' + 1), qi (K := K) ^ (nN e i ^ 2 + (1 - b) * nN e i)) *
    ∏ i ∈ range K', gaussQi (K := K) ((e (i + 1) : ℤ) + cN ℓ b e i) (e (i + 1))

/-- `[n − m + c; n − m]_q = Π_{t=1}^{c}(1 − q^{t−m}x)/(1 − q^t)` as a polynomial in `x = qⁿ`, at
`q = 1/Q`; `0` for `c < 0`. -/
noncomputable def nPoly (c : ℤ) (m : ℕ) : LaurentPolynomial K⸨X⸩ :=
  if 0 ≤ c then
    LaurentPolynomial.C ((((qi (K := K)); qi)_(c.toNat))⁻¹) *
      ∏ t ∈ range c.toNat,
        (1 - LaurentPolynomial.C (qi ^ ((t : ℤ) + 1 - m)) * LaurentPolynomial.T 1)
  else 0

/-- The values `Q^{j−1}u_{j−1}` that the rule gives to `Σ_{n≥1} Q^{jn}·Q^{−n²}(Q)_{n−1}`. -/
noncomputable def uRA (j : ℤ) : K⸨X⸩ := ((sL : K⸨X⸩) ^ 2) ^ (j - 1) * uZ (j - 1)

/-! ## The rules -/

/-- The term of the rule of `B_α(k, ℓ)` (weight `W = ψ̃_m`, the weight at `q = 1/Q` as a Laurent
polynomial in `x = qⁿ`) for the tuple `d`: the constant factors of `H_n(k, ℓ; 0; q)` times
`Λ[W(x)·[n − m + c; n − m]_q]`, `Λ[x^e] = u_{−e}`. -/
noncomputable def ruleBt (ℓ : ℕ) {K' : ℕ} (W : LaurentPolynomial K⸨X⸩) (d : Fin (K' + 1) → ℕ) :
    K⸨X⸩ :=
  constH ℓ 0 K' (extD d) * Lam uZ (W * nPoly (cN ℓ 0 (extD d) K') (nN (extD d) K'))

/-- The term of the rule of `A_α(k, ℓ)` (weight `W = φ̃_α` at `q = 1/Q`) for the tuple `d`: the
constant factors of `H_n(k, ℓ; 1; q)` times the rule applied to
`−x⁻¹·W(x)·[n − m + c; n − m]_q` (`−Qⁿ = −x⁻¹` from `(−1)ⁿq^{n(n−1)/2}(q)_{n−1}`), with
`Σ_{n≥1} Q^{jn}Q^{−n²}(Q)_{n−1} := Q^{j−1}u_{j−1}`. -/
noncomputable def ruleAt (ℓ : ℕ) {K' : ℕ} (W : LaurentPolynomial K⸨X⸩) (d : Fin (K' + 1) → ℕ) :
    K⸨X⸩ :=
  constH ℓ 1 K' (extD d) *
    Lam uRA (-LaurentPolynomial.T (-1) * W * nPoly (cN ℓ 1 (extD d) K') (nN (extD d) K'))

/-- `rule(B_α(k, ℓ))` for `k = K + 2` and the weight `W` (`ψ̃_m` for `B_α`). -/
noncomputable def ruleB (K' ℓ : ℕ) (W : LaurentPolynomial K⸨X⸩) : K⸨X⸩ :=
  ∑' d : Fin (K' + 1) → ℕ, ruleBt ℓ W d

/-- `rule(A_α(k, ℓ))` for `k = K + 2` and the weight `W` (`φ̃_α` for `A_α`). -/
noncomputable def ruleA (K' ℓ : ℕ) (W : LaurentPolynomial K⸨X⸩) : K⸨X⸩ :=
  ∑' d : Fin (K' + 1) → ℕ, ruleAt ℓ W d

end MockTheta.V152
