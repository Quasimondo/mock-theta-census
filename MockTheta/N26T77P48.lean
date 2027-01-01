module

public import MockTheta.N14AppellLerch
public import QSeries.AppellLerch.KroneckerSum
import Mathlib.Tactic

/-!
# Lemma P48 (v79): Kronecker's formula and the difference of two values of `m(1, Q, ·)`

Notation of v64, v77 (`MockTheta.N14AppellLerch`): `j(x) = j(x; Q)` (`n14_j`), `m` (`n14_m`),
`T(z) = j(z)/j(−z)` (`n14_T`), `ψ` (`n14_psi`), `J₁ = (Q; Q)∞`, `c = J₁³/(4ψ²)`.

* `n26_t77_P48_i`: for `|Q| < |x| < 1`, `y ∉ Q^ℤ`:
  `Σ_{r∈ℤ} xʳ/(1 − yQʳ) = J₁³·j(xy)/(j(x)·j(y))` (Kronecker;
  `QSeries.AppellLerch.hasSum_kronecker`);
* `n26_t77_P48_ii`: for `z ∉ −Q^ℤ`, `μ ∉ Q^ℤ`:
  `m(1, Q, −z) − m(1, Q, μ) = c·[T(−μ)² − T(z)²] = μ·J₁³·j(−zμ)·j(−z/μ)/(j(−z)²·j(μ)²)`;
* `n26_t77_lemmaP48`: the whole lemma.
-/

@[expose] public section

namespace MockTheta.N26

open QSeries.AppellLerch QSeries.Identities QSeries.Analytic MockTheta.N14

variable {Q μ : ℂ}

/-- **Lemma P48 (i)** (v79), Kronecker's formula: for `|Q| < |x| < 1` and `y ∉ Q^ℤ`,
`Σ_{r∈ℤ} xʳ/(1 − yQʳ) = J₁³·j(xy)/(j(x)·j(y))`.

Scope: `Q, x, y ∈ ℂ`, `0 < |Q|`, `y ≠ 0` (for `y = 0` the series diverges and `j(y)` has no
meaning); `j(x) = j(x; Q)` is `n14_j`, `J₁ = (Q; Q)∞`; the sum over `ℤ` is a `HasSum`, and the
series converges absolutely (first clause). The lemma is quoted as classical in v79; it is
proved here (`QSeries.AppellLerch.hasSum_kronecker`): the series times `j(y)` is holomorphic in
`y ≠ 0`, and its difference with `J₁³·j(xy)/j(x)` is `j(y)·g(y)` with `x·g(Qy) = g(y)`, so
`g = 0` because `|Q| < |x| < 1`.
[formalises: v79 Lemma P48 (i)] -/
theorem n26_t77_P48_i (hQ0 : Q ≠ 0) {x y : ℂ} (hQx : ‖Q‖ < ‖x‖) (hx : ‖x‖ < 1) (hy0 : y ≠ 0)
    (hy : ∀ k : ℤ, y ≠ Q ^ k) :
    Summable (fun r : ℤ ↦ ‖x ^ r / (1 - y * Q ^ r)‖) ∧
    HasSum (fun r : ℤ ↦ x ^ r / (1 - y * Q ^ r))
      (qPochhammerInf Q Q ^ 3 * n14_j (x * y) Q / (n14_j x Q * n14_j y Q)) :=
  ⟨summable_norm_kronTerm hQ0 hQx hx hy0 hy, hasSum_kronecker hQ0 hQx hx hy0 hy⟩

/-- **Lemma P48 (ii)** (v79): for `z ∉ −Q^ℤ` and `μ ∉ Q^ℤ`,
`m(1, Q, −z) − m(1, Q, μ) = c·[T(−μ)² − T(z)²] = μ·J₁³·j(−zμ)·j(−z/μ)/(j(−z)²·j(μ)²)`, with
`c = J₁³/(4ψ²)`, `T(z) = j(z)/j(−z)`.

Scope: `Q, z, μ ∈ ℂ`, `0 < |Q| < 1`, `z, μ ≠ 0`; `m` is `n14_m`, `j(x) = j(x; Q)` is `n14_j`,
`T` is `n14_T`, `ψ` is `n14_psi`, `J₁ = (Q; Q)∞`. The first equality is Theorem 74 (b) of v77
at `z` and at `−μ`, as in the text; the second is the change of `z` in the Appell–Lerch sum
(`QSeries.AppellLerch.appellLerch_one_sub`), not the comparison of principal parts of the text.
[formalises: v79 Lemma P48 (ii)] -/
theorem n26_t77_P48_ii (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) {z : ℂ} (hz0 : z ≠ 0)
    (hnz : ∀ k : ℤ, z ≠ -Q ^ k) (hμ0 : μ ≠ 0) (hμ : ∀ k : ℤ, μ ≠ Q ^ k) :
    n14_m 1 Q (-z) - n14_m 1 Q μ =
      qPochhammerInf Q Q ^ 3 / (4 * n14_psi Q ^ 2) * (n14_T Q (-μ) ^ 2 - n14_T Q z ^ 2) ∧
    n14_m 1 Q (-z) - n14_m 1 Q μ =
      μ * qPochhammerInf Q Q ^ 3 * n14_j (-(z * μ)) Q * n14_j (-(z / μ)) Q /
        (n14_j (-z) Q ^ 2 * n14_j μ Q ^ 2) := by
  have hb1 := (n14_theorem74_b hQ0 hQ).2 z hz0 hnz
  have hb2 := (n14_theorem74_b hQ0 hQ).2 (-μ) (neg_ne_zero.mpr hμ0)
    fun k h ↦ hμ k (neg_injective h)
  rw [neg_neg] at hb2
  refine ⟨by rw [hb1, hb2]; ring, ?_⟩
  have h := appellLerch_one_sub hQ0 hQ hμ0 (neg_ne_zero.mpr hz0) hμ
    fun k h ↦ hnz k (by rw [← h, neg_neg])
  change appellLerch 1 Q (-z) - appellLerch 1 Q μ =
    μ * qPochhammerInf Q Q ^ 3 * jTheta Q (-(z * μ)) * jTheta Q (-(z / μ)) /
      (jTheta Q (-z) ^ 2 * jTheta Q μ ^ 2)
  rw [h, show -z / μ = -(z / μ) by ring, show μ * -z = -(z * μ) by ring]
  ring

/-- **Lemma P48** (v79). (i) (Kronecker) For `|Q| < |x| < 1` and `y ∉ Q^ℤ`:
`Σ_{r∈ℤ} xʳ/(1 − yQʳ) = J₁³·j(xy)/(j(x)·j(y))`. (ii) For `z ∉ −Q^ℤ` and `μ ∉ Q^ℤ`:
`m(1, Q, −z) − m(1, Q, μ) = c·[T(−μ)² − T(z)²] = μ·J₁³·j(−zμ)·j(−z/μ)/(j(−z)²·j(μ)²)`.

Scope: `Q ∈ ℂ`, `0 < |Q| < 1`; as in `n26_t77_P48_i` (with `y ≠ 0`, a `HasSum` and absolute
convergence) and `n26_t77_P48_ii` (with `z, μ ≠ 0`); `j`, `m`, `T`, `ψ` are `n14_j`, `n14_m`,
`n14_T`, `n14_psi`, `J₁ = (Q; Q)∞`, `c = J₁³/(4ψ²)`. Both parts are proved (the text quotes (i)
as classical).
[formalises: v79 Lemma P48] -/
theorem n26_t77_lemmaP48 (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) :
    (∀ x y : ℂ, ‖Q‖ < ‖x‖ → ‖x‖ < 1 → y ≠ 0 → (∀ k : ℤ, y ≠ Q ^ k) →
      Summable (fun r : ℤ ↦ ‖x ^ r / (1 - y * Q ^ r)‖) ∧
      HasSum (fun r : ℤ ↦ x ^ r / (1 - y * Q ^ r))
        (qPochhammerInf Q Q ^ 3 * n14_j (x * y) Q / (n14_j x Q * n14_j y Q))) ∧
    ∀ z μ : ℂ, z ≠ 0 → (∀ k : ℤ, z ≠ -Q ^ k) → μ ≠ 0 → (∀ k : ℤ, μ ≠ Q ^ k) →
      n14_m 1 Q (-z) - n14_m 1 Q μ =
        qPochhammerInf Q Q ^ 3 / (4 * n14_psi Q ^ 2) * (n14_T Q (-μ) ^ 2 - n14_T Q z ^ 2) ∧
      n14_m 1 Q (-z) - n14_m 1 Q μ =
        μ * qPochhammerInf Q Q ^ 3 * n14_j (-(z * μ)) Q * n14_j (-(z / μ)) Q /
          (n14_j (-z) Q ^ 2 * n14_j μ Q ^ 2) :=
  ⟨fun _ _ hQx hx hy0 hy ↦ n26_t77_P48_i hQ0 hQx hx hy0 hy,
    fun _ _ hz0 hnz hμ0 hμ ↦ n26_t77_P48_ii hQ0 hQ hz0 hnz hμ0 hμ⟩

end MockTheta.N26
