module

public import MockTheta.N25P332
import Mathlib.Tactic

/-!
# v235 Lemma P311 (b): definitions

`docs/addendum-v235.md` §1, Lemma P311 (b): the Hecke–Rogers double sums of `θ₄(0, q)(F₀(q) − 1)`
and `θ₄(0, q)F₁(q)` over the cone of `5a² − 6b²`, for the fifth order mock theta functions
`F₀(q) = Σ_{n≥0} q^{2n²}/(q; q²)_n`, `F₁(q) = Σ_{n≥0} q^{2n(n+1)}/(q; q²)_{n+1}`. This file has the
definitions that the files `MockTheta/N25J*.lean` share.

Bailey pairs (over a field `F`, relative to `a = q`):

* `n25_jι r`: the bilateral index `j` of `r ≥ 0`: `ι(2k) = k`, `ι(2k + 1) = −k − 1`;
* `n25_jα q t r = (−1)^j q^{−j²−tj}/(1 − q)`, `j = ι(r)` (`t = 1` for `F₁`, `t = −1` for `F₀`);
* `n25_jβ q t n = Σ_{r≤n} α_r/((q; q)_{n−r}(q²; q)_{n+r})`;
* `n25_je q N k = (−1)^k q^{N²+2N+C(N−k,2)}(q²; q²)_N/((q²; q²)_k(q; q)_{N−k}(q; q)_{2N+1})` for
  `k ≤ N` (and `0` for `k > N`): the coefficients of
  `q^{2N²+2N}(z²q²; q²)_N/(q; q)_{2N+1} = Σ_{k≤N} e_{N,k}(zq; q)_{N+k}`.

Series in `K⸨X⸩` (`q = X`) and in `ℤ⟦X⟧`:

* `n25_jF1 = F₁`, `n25_jF0 = F₀ − 1 = Σ_{n≥0} q^{2(n+1)²}/(q; q²)_{n+1}`;
* `n25_jgF1`, `n25_jgF0 : ℤ⟦X⟧` and the coefficients `n25_jcF1 n = c(F₁; n)`,
  `n25_jcF0 n = c(F₀ − 1; n)` (in the style of `n25_phi10`);
* `n25_jW c m = Σ_{r≤m} (−1)^j q^{−j(5j+c)}`, `j = ι(r)`: the inner sums
  `Σ_{−m−1≤2j≤m} (−1)^j q^{−j(5j+c)}` (`c = 3` for `F₁`, `c = 1` for `F₀`).

The cone of `5a² − 6b²`:

* `n25_jχ3 a = (−3/a)`, `n25_jχ20 b = χ₂₀(b)`;
* `n25_jCone c p`: the conditions `a, b > 0` odd, `6b < 5a`, `3 ∤ a`, `b ≡ ±c (mod 10)` on
  `p = (a, b)` (`c = 1`: `b` odd and `b ≡ ±1 (mod 5)`; `c = 3`: `b` odd and `b ≡ ±2 (mod 5)`);
* `n25_jN c κ p = (−3/a)χ₂₀(b)q^{(5a²−6b²+κ)/120}` on the cone and `0` elsewhere;
* `n25_jconeSet c D`: the points of the cone with `5a² − 6b² = D`, and
  `n25_jcone c D = Σ (−3/a)χ₂₀(b)` over them.
-/

@[expose] public section

open Finset Filter WithZero Function
open scoped QTheory LaurentSeries PowerSeries

namespace MockTheta.N25

open MockTheta.Theorem31 MockTheta.PropN MockTheta.V104 MockTheta.V105 MockTheta.T2 MockTheta.T4

/-! ## The Bailey pairs -/

/-- The bilateral index: `ι(2k) = k`, `ι(2k + 1) = −k − 1`. -/
def n25_jι (r : ℕ) : ℤ := if r % 2 = 0 then ((r / 2 : ℕ) : ℤ) else -(((r + 1) / 2 : ℕ) : ℤ)

section field

variable {F : Type*} [Field F]

/-- `α^{(t)}_r = (−1)^j q^{−j²−tj}/(1 − q)`, `j = ι(r)`. -/
noncomputable def n25_jα (q : F) (t : ℤ) (r : ℕ) : F :=
  (-1) ^ n25_jι r * q ^ (-n25_jι r ^ 2 - t * n25_jι r) / (1 - q)

/-- `β^{(t)}_n = Σ_{r≤n} α^{(t)}_r/((q; q)_{n−r}(q²; q)_{n+r})`. -/
noncomputable def n25_jβ (q : F) (t : ℤ) (n : ℕ) : F :=
  ∑ r ∈ range (n + 1), n25_jα q t r / ((q; q)_(n - r) * (q * q; q)_(n + r))

/-- `e_{N,k} = (−1)^k q^{N²+2N+C(N−k,2)}(q²; q²)_N/((q²; q²)_k(q; q)_{N−k}(q; q)_{2N+1})` for
`k ≤ N`, and `0` for `k > N`. -/
noncomputable def n25_je (q : F) (N k : ℕ) : F :=
  if k ≤ N then (-1) ^ k * q ^ (N ^ 2 + 2 * N + (N - k).choose 2) * (q ^ 2; q ^ 2)_N /
    ((q ^ 2; q ^ 2)_k * (q; q)_(N - k) * (q; q)_(2 * N + 1)) else 0

end field

/-! ## The series -/

section series

variable {K : Type*} [Field K]

/-- `F₁(q) = Σ_{n≥0} q^{2n(n+1)}/(q; q²)_{n+1}`. -/
noncomputable def n25_jF1 : K⸨X⸩ :=
  ∑' n : ℕ, (pp : K⸨X⸩) ^ (2 * n * (n + 1)) / (pp; pp ^ 2)_(n + 1)

/-- `F₀(q) − 1 = Σ_{n≥0} q^{2(n+1)²}/(q; q²)_{n+1}`. -/
noncomputable def n25_jF0 : K⸨X⸩ :=
  ∑' n : ℕ, (pp : K⸨X⸩) ^ (2 * (n + 1) ^ 2) / (pp; pp ^ 2)_(n + 1)

/-- `W^{(c)}_m = Σ_{r≤m} (−1)^j q^{−j(5j+c)}`, `j = ι(r)`, i.e. the sum over `−m − 1 ≤ 2j ≤ m`. -/
noncomputable def n25_jW (c : ℤ) (m : ℕ) : K⸨X⸩ :=
  ∑ r ∈ range (m + 1), (-1) ^ n25_jι r * (pp : K⸨X⸩) ^ (-(n25_jι r * (5 * n25_jι r + c)))

end series

/-- `F₁(q) ∈ ℤ⟦X⟧`. -/
noncomputable def n25_jgF1 : ℤ⟦X⟧ := PowerSeries.mk fun m ↦
  ∑ n ∈ range (m + 1),
    PowerSeries.coeff m ((PowerSeries.X : ℤ⟦X⟧) ^ (2 * n * (n + 1)) * n25_invOdd n)

/-- `F₀(q) − 1 ∈ ℤ⟦X⟧`. -/
noncomputable def n25_jgF0 : ℤ⟦X⟧ := PowerSeries.mk fun m ↦
  ∑ n ∈ range (m + 1),
    PowerSeries.coeff m ((PowerSeries.X : ℤ⟦X⟧) ^ (2 * (n + 1) ^ 2) * n25_invOdd n)

/-- `c(F₁; n)`. -/
noncomputable def n25_jcF1 (n : ℕ) : ℤ := PowerSeries.coeff n n25_jgF1

/-- `c(F₀ − 1; n)`. -/
noncomputable def n25_jcF0 (n : ℕ) : ℤ := PowerSeries.coeff n n25_jgF0

/-! ## The cone of `5a² − 6b²` -/

/-- The Kronecker symbol `(−3/a)`: `1`, `−1`, `0` for `a ≡ 1, 2, 0 (mod 3)`. -/
def n25_jχ3 (a : ℤ) : ℤ := if a % 3 = 1 then 1 else if a % 3 = 2 then -1 else 0

/-- `χ₂₀(b) = 1` for `b ≡ ±1, ±3 (mod 20)`, `−1` for `b ≡ ±7, ±9 (mod 20)`, `0` otherwise. -/
def n25_jχ20 (b : ℤ) : ℤ :=
  if b % 20 = 1 ∨ b % 20 = 3 ∨ b % 20 = 17 ∨ b % 20 = 19 then 1
  else if b % 20 = 7 ∨ b % 20 = 9 ∨ b % 20 = 11 ∨ b % 20 = 13 then -1 else 0

/-- The conditions on `p = (a, b)`: `a, b > 0` odd, `6b < 5a`, `3 ∤ a`, `b ≡ ±c (mod 10)`. -/
def n25_jCone (c : ℤ) (p : ℤ × ℤ) : Prop :=
  0 < p.1 ∧ 0 < p.2 ∧ p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ 6 * p.2 < 5 * p.1 ∧ p.1 % 3 ≠ 0 ∧
    (p.2 % 10 = c ∨ p.2 % 10 = 10 - c)

instance (c : ℤ) (p : ℤ × ℤ) : Decidable (n25_jCone c p) := by
  unfold n25_jCone; infer_instance

/-- The term `(−3/a)χ₂₀(b)q^{(5a²−6b²+κ)/120}` on the cone, `0` elsewhere. -/
noncomputable def n25_jN {K : Type*} [Field K] (c κ : ℤ) (p : ℤ × ℤ) : K⸨X⸩ :=
  if n25_jCone c p then
    ((n25_jχ3 p.1 * n25_jχ20 p.2 : ℤ) : K⸨X⸩) * pp ^ ((5 * p.1 ^ 2 - 6 * p.2 ^ 2 + κ) / 120)
  else 0

/-- The points of the cone with `5a² − 6b² = D` (in the box `1 ≤ a, b ≤ 2D`). -/
def n25_jconeSet (c D : ℤ) : Finset (ℤ × ℤ) :=
  ((Icc (1 : ℤ) (2 * D)) ×ˢ (Icc (1 : ℤ) (2 * D))).filter fun p : ℤ × ℤ ↦
    5 * p.1 ^ 2 - 6 * p.2 ^ 2 = D ∧ n25_jCone c p

/-- `Σ (−3/a)χ₂₀(b)` over the points of the cone with `5a² − 6b² = D`. -/
def n25_jcone (c D : ℤ) : ℤ := ∑ p ∈ n25_jconeSet c D, n25_jχ3 p.1 * n25_jχ20 p.2

end MockTheta.N25
