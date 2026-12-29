# QSeries

General-purpose Lean 4 material extracted from the `MockTheta` formalisation of this repository,
cleaned up and documented so that it can be used on its own. None of it was available in Mathlib
or in [RogersRamanujan](https://github.com/AxiomMath/RogersRamanujan) (the q-series library we
build on) when it was written.

The library is meant to become a separate repository later; until then it lives here as its own
Lake library (`lean_lib QSeries` in `../lakefile.toml`). It imports only Mathlib and
RogersRamanujan, never `MockTheta`.

## Conventions

- Namespace `QSeries.<Area>`; file names in `UpperCamelCase` under `QSeries/<Area>/`.
- Finite and infinite q-Pochhammer symbols are RogersRamanujan's `qPochhammer a q n` and
  `qPochhammerInf a q` wherever they fit; a local definition (e.g. for analytic infinite products
  over `ℂ`) states its relation to them.
- Statements in the generality the proof allows (any commutative ring, any field, any normed
  field), with general names; no project prefixes, no fixed `Q = s²` or `q = 1/b`.
- Every file has a module docstring (what, sources, what is not covered); every public theorem a
  docstring with the mathematical statement and, for classical identities, a reference.
- No `sorry`, no `native_decide`, no warnings; axioms only `propext`, `Classical.choice`,
  `Quot.sound`; lines at most 100 characters.

## Contents

(filled in per area)

### Irrationality exponents (`QSeries/Irrationality/`)

- `Basic.lean`: `ExponentLE ξ m` (`μ(ξ) ≤ m`), its link to Mathlib's `LiouvilleWith`, and the
  criterion `irrational_and_exponentLE_of_approx`: approximations `p_M, q_M` in a subring
  `𝒪 ⊆ ℂ` whose nonzero elements have norm `≥ 1` (`ℤ`, the Eisenstein integers, …) with
  `|q_M| ≤ e^{(α+o(1))a_M}`, `|q_Mξ − p_M| = e^{−(β+o(1))a_M}` give `ξ ∉ ℚ`, `μ(ξ) ≤ 1 + α/β`;
  `…_int` for `𝒪 = ℤ`.
- `Pade.lean`: the method of Padé-type approximants with a cancelled common divisor at `q = 1/b`,
  `|b| ≥ 2`: `irrational_and_exponentLE_of_pade` (over `𝒪`) and `…_pade_int` (over `ℤ`) give
  `μ ≤ 1 + (d₀ − c₀)/(e₀ − d₀ + c₀)` from degree, remainder and divisor growth rates
  `d₀M², e₀M², c₀M²`.
- `Eisenstein.lean`: `ℤ[ω]` as a `Subring ℂ` with `‖x‖ ≥ 1` on nonzero elements.

### Ball arithmetic (`QSeries/Ball/`)

- `Basic.lean`: complex balls with integer centre and radius at the fixed scale `2⁶⁴`, with
  `add`, `neg`, `mul`, `divInt`, `mulI`, conjugation, rationals, `π`, and the checks `absGe`,
  `absLe`; each operation has a membership lemma, so a `Bool` check evaluated by
  `decide +kernel` proves a numerical statement without `native_decide`.
- `Series.lean`: `e^z` (`expB`, `expB8`), the series `Σ z^{j+1}/(j+1)^e` with the geometric tail
  (`polylogSeries`: `Li₂`, `−log(1 − z)`), polynomials; two worked examples.
- `RatPoly.lean`: positivity of a polynomial with rational coefficients on an interval `[l, r]`
  (`check`, sound by `check_spec`): exact rational Taylor shifts at both ends, a lower bound on
  each piece, bisection; evaluated by `decide +kernel`.
- `PowNorm.lean`: sharp upper bounds for the norm of a ball (`sqrtUp`, a few Newton steps,
  checked by `normUpOK`), the product `mulS` with these bounds (radii no longer grow like `√2ⁿ`
  in long products), powers `powB`, and balls of the golden ratio `φ` and of `φ⁻¹`.
- `Scaled.lean`: the same balls read at any scale `s > 0` (`MemS s`): products `mulGS`, `mulSS`,
  `divInt`, rationals, powers, `e^z` (`expBS s N`, `expB8S s N`), real numbers from two-sided
  bounds (`memS_ofReal`), `φ` (`goldenBS`), and the checks `absGe`, `normUpOK`; for long
  recurrences whose radii grow exponentially.
- `Pi128.lean`: `(c − 1)/2¹²⁸ < π < (c + 1)/2¹²⁸`, `c = ⌊2¹²⁸π⌋` (Mathlib's `pi_lower_bound`,
  `pi_upper_bound` with 72-step witnesses), and the ball `piB128` of `π` at scale `2¹²⁸`.
- `Dilog.lean`: the dilogarithm `Li₂` (`Analytic.li2`, the series) on balls: geometric tail for
  `‖z‖ ≤ ρ < 1`; near and on the unit circle (`‖z‖ ≤ 1`, `z ≠ 1`) the tail
  `2/((N + 1)²|1 − z|)` by summation by parts (`li2_tail_abel`, `li2AbelB`, `li2B`); outside the
  disc the right side `−Li₂(1/z) − π²/6 − ½ℓ²` of the inversion formula with a caller-supplied
  ball for `ℓ = log(−z)` (`li2InvB`); and `Li₂(e^{iw})` continued across `(0, 2π)` (`li2e`: the
  series above the axis, `−Li₂(e^{−iw}) − π²/6 + (w − π)²/2` below) on any ball, also across the
  axis (`li2eB`, `mem_li2eB`). Helpers: `normLo`/`normHi` (lower/upper bounds for the norm of
  the centre), `mulH`, the reciprocal `invB`, the join `hull`, `e^z` for any `z` (`expA`). The
  agreement with the census's principal `Li2c` (inversion formula, strip) is in
  `MockTheta/N76GLi2.lean`.
- `SqrtLog.lean`: balls of the principal square root (`sqrtB`, centred at a candidate `s`,
  `|z^{1/2} − s| ≤ |z − s²|/Re s`, refined to `/(2|s| − r₁)`; `mem_sqrtB`) and of the principal
  logarithm (`logB`, `log z = l + log(z·e^{−l})` for `|z·e^{−l} − 1| ≤ 1/2`; `mem_logB`), with
  Newton candidates (`sqrtNewton`, `logNewton`); real intervals as balls (`realB`); `e^z` on wide
  balls as `e^c·e^h` (`expC`) and the matching `Li₂(e^{iw})` (`li2eC`, geometric tail at
  `ρ = |centre| + rad`).
- `RootOfUnity.lean`: a ball of `e^{2πi/q}` at scale `2¹²⁸` (`rootB128`, `mem_rootB128`) and a
  `Bool` loop over the balls of its powers `e^{2πik/q}`, `i ≤ k < i + n` (`powLoop`, sound by
  `powLoop_spec`), for kernel checks at all roots of unity of one order.

### Classical q-series identities (`QSeries/Identities/`)

- `RogersSzego.lean`: Rogers–Szegő polynomials `rogersSzego q m x = Σ [m; i]_q xⁱ` with
  `H_{m+1}(qx) = H_m(qx) + q^{m+1}x H_m(x)` (and the form with `x/q`), continuous q-Hermite
  polynomials `qHermite q ζ n = Σ [n; i]_q ζ^{n−2i}` with the three-term recurrence; any
  commutative ring.
- `Mehler.lean`: in `B⟦X⟧` (any commutative ring `B`), the generating function
  `Σ tⁿH_n(z)/(Q)_n = 1/((tz)_∞(t/z)_∞)` and the **q-Mehler formula**
  `Σ H_κ(z) h_κ(t,u)/(Q)_κ = (tu)_∞/((tz)_∞(t/z)_∞(uz)_∞(u/z)_∞)`.
- `RogersFine.lean`: Fine's function `fineF Q c z = Σ zⁿ/(c; Q)_n` over `ℝ`/`ℂ` and the
  **Rogers–Fine identity** for `a = 0`, `‖Q‖, ‖c‖, ‖z‖ ≤ 1/2`.
- `Pade.lean`: explicit `[M/M]` **Padé approximants** of `Σ zⁿ/(c; Q)_n` with the closed-form
  remainder (q-Chu–Vandermonde through Rothe), the homogeneous Rothe identity, and the
  q-difference equation of `F_c` with its iteration; any commutative ring.
- `QGauss.lean`: in `K⸨X⸩` (any field `K`, `X`-adic valuation), the **q-Gauss sum in the limit
  `b → ∞`** (`₁φ₁`): `Σ (A; q)_i(−1)ⁱq^{C(i,2)}Bⁱ/((q; q)_i(AB; q)_i) = (B; q)_∞/(AB; q)_∞` for
  `v(q) < 1`, `v(A), v(B) ≤ 1`, `v(AB) < 1`; the finite identity `Σ [N; i](A)_i A^{N−i} = 1` (any
  commutative ring); `v((a; b)_n) = 1` and the convergence criterion `tendsto_zero_of_valuation_le`.
- `QPochhammerSplit.lean`: in a complete strong non-archimedean ring, `q` topologically
  nilpotent, `(a; q)_∞ = (a; q²)_∞ (aq; q²)_∞` and `(a; q)_∞ (−a; q)_∞ = (a²; q²)_∞` (with the
  finite versions over any commutative ring).
- `Theta.lean`: Ramanujan's `φ(q) = Σ q^{n²} = (q²;q²)_∞(−q;q²)_∞²` (Jacobi's triple product)
  and its 2-dissection `(q²;q²)(−q;q²)² = (q⁸;q⁸)(−q⁴;q⁸)² + 2q(q⁸;q⁸)(−q⁸;q⁸)²` in a complete
  strong non-archimedean ring; `φ(q)² + φ(−q)² = 2φ(q²)²` in product form in `K⸨X⸩`; the split of
  a sum over `ℤ` into even and odd indices (`HasSum.int_even_odd`).
- `Expand.lean`: the substitution `X ↦ X^N` on Laurent series, `expandL N : K⸨X⸩ →+* K⸨X⸩`
  (`N ≥ 1`, any field `K`): its coefficients, `X ↦ X^N`, `C a ↦ C a`, injectivity, the valuation
  `v(f(X^N)) = v(f)^N`, continuity for the `X`-adic topology, so it preserves `HasSum`/`tsum` and
  `(a; q)_∞` (`q` topologically nilpotent); on power series it is Mathlib's `PowerSeries.expand`.
- `LaurentLeading.lean`: leading terms in `K⸨X⸩` (any field `K`): `IsLead f n α` for
  `f = αXⁿ + O(X^{n+1})`, closed under products (finite products, powers), sums in a fixed degree,
  adding terms of higher order and inversion (`α ≠ 0`); for a base `q = X^{−e} + …`, `e ≥ 1`, the
  leading terms `[n; k]_q = X^{−ek(n−k)} + …` and `(q; q)_c = (−1)^c X^{−e c(c+1)/2} + …`.
- `FalseTheta.lean`: in `K⸨X⸩` (any field `K`), `v(q) < 1`, **Rogers' false theta identity**
  `Σ (−1)^m q^{m(m+1)/2}/(−q; q)_m = Σ q^{n(3n+1)/2}(1 − q^{2n+1})` (`falseTheta`), through the
  functional equation `E(w) = 2 − (1 + wq)E(wq)` of both sides; the ultrametric bound
  `valuation_le_of_hasSum_exp` for a convergent series.
- `SeriesInT.lean`: series in an extra variable `T` over `K⸨X⸩`: uniqueness of coefficients
  (`eq_of_hasSum_mul_pow`), the Cauchy product (`hasSum_cauchy_mul_pow`), regrouping
  (`hasSum_regroup`), summability of products (`summable_prod_of_valuation_le`), valuation bounds
  (`exists_valuation_le_exp`, `eq_zero_of_valuation_le_exp_neg`), and the identity
  `(Q^{−N};Q)_b(Q;Q)_{N−b}Q^{N(N+1)/2} = (−1)^b Q^{(N−b)(N−b+1)/2}(Q;Q)_N`
  (`qPochhammer_zpow_neg_mul`).
- `JacobiTheta.lean`: the bilateral theta function `j(t; q)` (`jacobiJ`) and
  `θ(x; q) = j(−x; q)` (`jacobiThetaOne`) with quasi-periodicity, and the Jacobi triple product
  for any topologically nilpotent `q ≠ 0` and `t ≠ 0` (`hasSum_jacobiJ`).
- `QuintupleProduct.lean`: in a complete strong non-archimedean ring, `q` topologically
  nilpotent, `z` a unit, the **quintuple product identity**
  `Σ q^{n(3n+1)/2}(z^{3n} − z^{−3n−1}) = (q, zq, z⁻¹; q)∞(z²q, qz⁻²; q²)∞` (`hasSum_quintuple`),
  from the Jacobi triple product and the pentagonal number theorem only: the coefficient of `z^N`
  in the product of two theta series is evaluated by a shift (`N ≡ 0, 2 mod 3`) or cancels in
  pairs (`N ≡ 1`).
- `MacdonaldRing.lean`, `MacdonaldQP.lean`, `MacdonaldTheta.lean`, `MacdonaldCn.lean` (work in
  progress towards the Macdonald identity of type `Cₙ` in the determinant form of
  Rosengren–Schlosser, Prop. 6.1): the ring `K[x₁^±, …, xₙ^±]⟦p⟧`, quasi-periodicity on
  coefficients (`IsQP`, closed under sums and products), the theta functions `thq` with their
  Jacobi triple product expansion, and the quasi-periodicity of both sides (`isQP_Lc`, `isQP_Wc`); `MacdonaldSym.lean`,
  `MacdonaldDim.lean`: antisymmetry under signed permutations, and the space of `Cₙ` theta
  functions is a line (`eq_zero_of_isCn`), so `a_ρ(W)·L = a_ρ(L)·W` (`sc_ac_rho_mul_Lc`). `MacdonaldWeyl.lean`: the finite `Cₙ` Weyl
  denominator formula (`det_weyl_C`); `MacdonaldRoots.lean`: the root-of-unity product
  `(1 − y)ⁿ∏(1 − ζ^{±2i}y)∏(1 − ζ^{±i±k}y) = (1 − y^N)^{n−1}(1 − y^{n+1})(1 + y)` (`phi_eq`). `MacdonaldEval.lean`: the **Macdonald identity of type `Cₙ`** in the
  determinant form of Rosengren–Schlosser (Prop. 6.1), `(p; p)∞^{n(n−1)}·L = W`, for every
  `n ≥ 1` over a field of characteristic 0 with a primitive `(2n+2)`-th root of unity
  (`macdonald_Cn_of_root`), the constant by evaluation at `x_i = ζ^i`;
  `MacdonaldBase.lean`: over every field of characteristic 0 (`macdonald_Cn`, by base change to
  the algebraic closure) and in the form of Rosengren–Schlosser (`macdonald_Cn_RS`).
- `BaileyInversion.lean`: **Bailey inversion**: for any `β`, `(alpha a q β, β)` is a Bailey pair
  relative to `a` when `(q; q)_k ≠ 0` and `(aq; q)_k ≠ 0` for all `k` (`isBaileyPair_alpha`).
- `ThetaPartialFractions.lean`: in `K⸨X⸩`, the partial fractions of `1/θ` (Kronecker, Lerch)
  `Σ_{n∈ℤ} (−1)ⁿq^{n(n+1)/2}/(1 − zqⁿ) = (q; q)∞²/((z; q)∞(q/z; q)∞)` (`hasSum_inv_theta`), at
  `z = −1` (`hasSum_inv_theta_neg_one`), `θ₄ = (q)∞/(−q)∞`, the Lambert series
  `θ₄² = 1 + 4Σ_{n≥1}(−1)ⁿq^{n(n+1)/2}/(1 + qⁿ)` and `A(−1) = −½θ₄²` (`hasSum_appell_neg_one`).
- `WeightFiltration.lean`: weight filtrations `wI a b V` of `A[X][X]` (spanned by the monomials
  `C (X^j) * X^i` with `a·j + b·i ≥ V`), closed under products, substitution, derivatives and
  second-order Taylor expansion, with the matrix predicate `MI` for "every entry in the ideal".
- `QHermiteConnection.lean`: the q-binomial theorem as a `HasSum`, and the connection formula
  `(βtζ)∞(βt/ζ)∞/((tζ)∞(t/ζ)∞) = Σ_N t^N Σ_{κ+2k=N} (H_κ(ζ)/(Q)_κ)(−β)ᵏQ^{C(k,2)}(β)_{κ+k}/(Q)_k`
  for the continuous q-Hermite polynomials, in complete strongly non-archimedean rings.
- `MultisetSeries.lean`: the generating function of the multisets in `{0, …, c − 1}` by size
  and sum, `multisetSeries q c = Σ_j [j + c − 1; j]_q zʲ` in `R⟦X⟧` (any commutative ring; `1`
  for `c = 0`), with `(1 − z)·M_{c+1}(z) = M_c(qz)` (`one_sub_X_mul_multisetSeries`).
- `RogersSzegoEval.lean`: the three-term recurrence `H_{n+2}(x) = (1 + x)H_{n+1}(x) −
  (1 − q^{n+1})xH_n(x)` of the Rogers–Szegő polynomials, Gauss' evaluation
  `Σ_j (−1)ʲ[2M; j]_q = (q; q²)_M` (odd case `0`), `Σ_j [N; j]_{x²}xʲ = (−x; x)_N`, and the
  reflection `Σ_j [N; j]_q x^{N−j} = H_N(x)` (`rogersSzego_neg_one`, `rogersSzego_sq`).
- `QBinomialPF.lean`: over a field, the finite partial fractions `Σ_{k≤N}
  (−1)ᵏq^{k(k+1)/2}q^{(N−k)m}/((q)_k(q)_{N−k}(1 − wqᵏ)) = (wq^N)ᵐ/(w; q)_{N+1}` for `m ≤ N`
  (`sum_inv_qPochhammer_pf`, `sum_pow_div_qPochhammer_pf`), and two Bailey pairs: `β_n = 1/(−q;
  q)_n²` relative to `a = 1` (`bailey_pair_neg_one`) and `β_n = 1/(q; q²)_{n+1}²` relative to `a =
  q²` in base `q²` (`bailey_pair_odd`).
- `FalseThetaFine.lean`: in `K⸨X⸩`, `v(q) < 1`, `v(b), v(c) ≤ 1`, the **Rogers–Fine identity in
  the limit `a → ∞`** with general `b`: `Σ (−c)^m q^{m(m+1)/2}/(bq; q)_m =
  Σ (−c)ⁿ q^{n(3n+1)/2} ∏_{i<n}(b − cq^{i+1})(1 − cq^{2n+1})/(bq; q)_n` (`hasSum_falseThetaFine`;
  `b = −1` is `falseTheta`), by the functional equation `E(c) = (1 − b) + (b − cq)E(cq)`.
- `QBinomialDual.lean`: the dual q-binomial sum
  `Σ_d (−z)^d q^{C(d,2)}/((q)_d(q)_{M−d}) = (z;q)_M/(q)_M` (`sum_div_poch`), and
  `(q^T;q)_M/(q)_M = [M+T−1; M]` (`poch_div_poch`).
- `RootPochSum.lean`: at a primitive `N`-th root of unity `ζ` in a field,
  `Σ_{n<N} (x; ζ)_n = Σ_{k<N} ζ^{−k}(ζ; ζ)_{N−1−k}xᵏ` for every `x` (`sum_poch_eq`; both sides
  agree at the `N` points `ζ^{−j}`); for `N = 2M`, `Σ_{i<M} (−ζ; ζ)_i = −Σ_{n<2M} (−1)ⁿ(ζ; ζ)_n`
  (`sum_neg_poch_eq`) and `2Σ_{i<M} (−ζ; ζ)_i = −σ^{(2M)}(ζ)` with Cohen's
  `σ^{(K)}(q) = 1 + Σ_{n<K} (−1)ⁿq^{n+1}(q; q)_n` (`two_sum_neg_poch_eq_neg_sigma`); the
  summation by parts `σ^{(K)}(q) = 2Σ_{n<K} (−1)ⁿ(q; q)_n + (−1)^K(q; q)_K` in any commutative
  ring (`sigma_trunc_eq`).
- `RootPochAlt.lean`: for `ζ^M = −1` and `1 + ζ^j ≠ 0` (`j < M`) in a field, with
  `P(y) = Σ_{i<M} (−ζ; ζ)_i yⁱ`: `(1 − y)P(y) = 1 + ζyP(ζy)` (`fe`), and unrolled from `y = −1`
  to `y = 1`, `Σ_{i<M} (−1)ⁱ(−ζ; ζ)_i = ½Σ_{k<M} Π_{j<k} (−ζ^{j+1}/(1 + ζ^{j+1})) +
  Π_{j<M} (−ζ^{j+1}/(1 + ζ^j))·Σ_{i<M} (−ζ; ζ)_i` (`alt_sum_eq`): the unsigned and the
  alternating sum of `(−ζ; ζ)_i` up to a sum of reciprocals.
- `PentagonalQBinomial.lean`: finite pentagonal q-binomial identities (any commutative ring,
  `[N; m]` extended by `0` to `m < 0`): `Σ_j (−1)ʲq^{j(3j−1)/2}[N; ⌊(N+1−3j)/2⌋] = 1`
  (`aSum_eq_one`) and `Σ_j (−1)ʲq^{j(3j−1)/2}[N; m(N, j)] = 1 − q^N` (`sSum_eq`), by q-Pascal and
  telescoping; Slater's Bailey pairs `βₙ = 1/(q; q)_{2n}` relative to `a = q` (`baileyPairA`) and
  `βₙ = (1 − q)/(q; q)_{2n+1}` relative to `a = q²` (`baileyPairB`) over a field.
- `BaileyPairA2.lean`: Slater's Bailey pair `A(2)` relative to `a = q` over a field:
  `βₙ = 1/(q²; q)_{2n}`, `α_{3k} = q^{6k²+k}`, `α_{3k+1} = −q^{6k²+5k+1} − q^{6k²+7k+2}`,
  `α_{3k+2} = q^{6k²+11k+5}` (`baileyPairA2`), from `aSum_eq_one` with `N = 2n + 1`.

### Arithmetic (`QSeries/Arithmetic/`)

- `GoldenInt.lean`: `ℤ[φ]` as `QuadraticAlgebra ℤ 1 1`: norm-Euclidean, hence a PID; `absNorm` of
  principal ideals; primes `p ≡ ±2 (mod 5)` are inert, `p ≡ ±1 (mod 5)` split (quadratic
  reciprocity), `√5` is prime; the number of ideals of norm `M` is `Σ_{d∣M} χ₅(d)` (`rI_eq_rD`).
- `Kronecker.lean`: Kronecker substitution, for checking polynomial identities over
  `𝔽_ℓ[x]/(g)` by a few operations on large natural numbers: the digit polynomial `up B N`;
  an identity between numbers is an identity between digit polynomials when no coefficient
  reaches `B` (`eq_of_eval_eq`, `coeff_mul_le`); digit bounds for all digits from one `and` with a
  mask (`mask_spec`, `mask2_spec`); two variables packed in rows (`sig`, `sig_mul`, `asm_spec`);
  `sig_identity`: `a₁b₁ + a₂b₂ + GQ = c + ℓW` in `ℕ` gives the identity between the values in
  every commutative semiring.
- `SqrtNegFive.lean`: `ℤ[√−5]` as `QuadraticAlgebra ℤ (-5) 0`: a Dedekind domain (class number
  `2`, so the arithmetic is done with ideals); the primes above `p` as kernels of `√−5 ↦ b`,
  `b² ≡ −5 (mod p)` (`primeAbove`, `eq_primeAbove`), `2` and `5` ramified, `p ≠ 2, 5` split or
  inert as `(−5/p) = χ₋₄(p)χ₅(p)` is `±1` (`legendreSym_neg_five`); the number of ideals of norm
  `M` is `Σ_{d∣M} χ₋₄(d)χ₅(d)` (`rI_eq_rD`); ideals of norm `≡ ±1 (mod 5)` are principal
  (`exists_eq_span`, by pigeonhole and the ideals of norm `≤ 6`); hence
  `#{(s, k) ∈ ℤ² : s² + 5k² = M} = 2Σ_{d∣M} χ₋₄(d)χ₅(d)` for `M ≡ ±1 (mod 5)`
  (`card_sq_add_five_sq`), and `(1 + χ₅(M))Σ_{d∣5^a M} χ₋₄(d)χ₅(d)` for all `5^a M`, `5 ∤ M`
  (`card_rep_pow_mul`).
- `SqrtFifteen.lean`: `ℤ[√15]` as `QuadraticAlgebra ℤ 15 0` (class number `2`, isomorphic to
  Mathlib's `ℤ√15` by `toZsqrtd`): a Dedekind domain; the units are `±(4 + √15)^k` (`units_eq`)
  with the fundamental domain `y > 0`, `−3y < x ≤ 3y` on the elements of negative norm
  (`exists_unit_mul_inDom`, `inDom_unique`); the primes above `p` (`primeAbove`, `eq_primeAbove`,
  `span_natCast_eq_mul`, `prime_natCast`); the number of ideals of norm `M` is `Σ_{d∣M} χ₆₀(d)`
  (`rI_eq_rD`, `chi_eq_jacobiSym`); ideals of norm `≡ ±1 (mod 5)` are principal and those of norm
  `≡ ±2 (mod 5)` are not (`exists_eq_span`, `ne_span_of_absNorm`); every ideal `I` is principal
  or `I·(7, 1 + √15)` is (`exists_eq_span_or`, `not_exists_eq_span_iff`, `exists_mul_eq_span`,
  `primeAbove_principal_iff`); `I · conj(I) = (N(I))` (`mul_map_conj`); for
  `D ≡ 11, 19 (mod 20)` the ideals of norm `D` correspond to the points of `15y² − x² = D`,
  `y > 0`, `−3y < x < 3y` (`domEquiv`, `domEquiv_neg`, `sum_ideals_eq_sum_dom`, `sum_dom`), hence
  `2·#{15y² − x² = D, y > 0, 0 < x < 3y} = Σ_{d∣D} (15/d)` for `D ≡ 11, 59 (mod 60)`
  (`card_fundDomain`).
- `BinQuadForm.lean`: binary quadratic forms `[a, b, c]` and the right action of integer matrices
  (`act`, `act_mul`, `disc_act`); Gauss's reduction theory: every positive definite form is
  `SL₂(ℤ)`-equivalent to a reduced one (`exists_red`), equivalent reduced forms are equal
  (`red_unique`), the automorphisms are `±1` for `b ≠ 0`, not `[a, a, a]` (`red_stab`); the
  reduced representative `rd`.
- `BinQuadHecke.lean`: the recursion `H(Np²) = (p + 1 − (−N/p))H(N) − pH(N/p²)` for the number of
  reduced forms (`card_red_mul_sq`, `N ≡ 3 (mod 4)`, `3 ∤ N`, `p ≠ 2, 3`), by double counting
  the sublattices of index `p` (`exists_coset`, `coset_unique`, `sum_card_V`, `card_roots`).
- `BinQuadGenusPsi.lean`: genus characters `chi` (`chi_val`, `chi_act`) and the bijection `Ψ` of
  the reduced forms given by the sublattices of index `ℓ` for a split prime `ℓ` (`Ψ_inv`,
  `chi_Ψ`; `ℓ` from Dirichlet's theorem, `exists_good`).
- `BinQuadGenus.lean`: for squarefree `D ≡ 3 (mod 4)`, `4 ∣ h(−D)` if `ω(D) ≥ 3`
  (`four_dvd_card_red`) and Rédei's `h(−pq) ≡ 2` or `0 (mod 4)` as `(p/q) = −1` or `+1`
  (`card_red_mul_mod_four`); ambiguous forms (`card_amb`).
- `SqrtNegTen.lean`: `ℤ[√−10]` as `QuadraticAlgebra ℤ (-10) 0`, as `SqrtNegFive.lean`: a Dedekind
  domain of class number `2`; `p ≠ 2, 5` split or inert as `(−10/p) = χ₋₈(p)χ₅(p)`
  (`legendreSym_neg_ten`); the number of ideals of norm `M` is `Σ_{d∣M} χ₋₈(d)χ₅(d)`
  (`rI_eq_rD`); ideals of norm `≡ ±1 (mod 5)` are principal (`exists_eq_span`, pigeonhole and
  the ideals of norm `≤ 11`); hence `#{(s, k) ∈ ℤ² : s² + 10k² = M} = 2Σ_{d∣M} χ₋₈(d)χ₅(d)` for
  `M ≡ ±1 (mod 5)` (`card_sq_add_ten_sq`).
- `DivisorPairing.lean`: for a completely multiplicative `±1`-valued `f` with `f(N) = 1`, `N` not
  a square, `Σ_{d∣N} f(d) ≡ 2#{d ∣ N : d² < N} (mod 4)` (`sum_divisors_modEq_four`); the integer
  solutions of `s² + ck² = M` are `4` times the positive ones if none has a zero coordinate
  (`card_quadrants`).
- `KronInt.lean`: Kronecker substitution over `ℤ`: the coefficients of `f ∈ ℤ[X]` below `L` are
  the balanced base-`2^B` digits of any `w ≡ f(2^B) mod 2^{BL}` when `2|fᵢ| < 2^B`
  (`coeff_eq_digit`, `coeff_eq_zero_of_dvd`); the truncated `ℓ¹` norm `tl L f = Σ_{i<L}|fᵢ|`,
  subadditive, submultiplicative (`tl_mul`), `tl L [n; k]_X ≤ C(n, k)` (`tl_qChoose`).
- `KronList.lean`: integer polynomials as coefficient lists (`lp`, values `ev B` at `2^B`, norms
  `asum`); `eq_mul_of_eval`: `f = P·W` from one exact division `f(2^B) = P(2^B)·w` and a bound,
  with `W` the balanced digits of `w` (not stored); `check_sound`: a kernel-checkable identity
  `Σ_s 𝐏_s(x,t)𝐐_s(x,t) = c(x)` for `x` a root of `Φ` in any commutative ring, with `𝐏_s, 𝐐_s`
  polynomials in `t` over `ℤ[x]`; `cyc_of_check`: a table of cyclotomic polynomials from
  `Φ_r Π_{d∣r, d<r} Φ_d = X^r − 1` checked at `2^B`.
- `KronListCyc.lean`: helpers for `KronList` certificates: `cycAll` checks a whole table of
  cyclotomic polynomials (all odd `r ≤ M`) in one Boolean (`cyc_of_cycAll`); `lgcd`, the gcd of
  the entries of an integer list, with `dvd_lgcd`.
- `KronPack.lean`: a faster kernel check for `KronList` identities (`check2`, `check2_sound`): the
  `T`-coefficients are packed once more, so one product of large integers per pair gives all
  coefficient values (`fvP_eq_digit`, from `coeff_eq_digit`); one uniform norm bound; values and
  digit lists computed in `ℕ` (`evF`, `dlF`), which avoids slow chains of negative integers in
  the kernel; `eq_mul_of_eval_list`: the division check with any digit list.
- `RamanujanSum.lean`: Ramanujan sums `c_n(k) = Σ_{d ∣ n} μ(n/d) [d ∣ k] d` (`ram`): in every
  domain with a primitive `n`-th root of unity, `Σ_{x primitive} x^k = c_n(k)`
  (`sum_primitiveRoots_pow`) and `Σ_{x primitive} q(x) = trZ n q` for `q ∈ ℤ[X]`
  (`sum_primitiveRoots_eval`; the same integer in characteristic 0 and in characteristic `ℓ ∤ n`).
- `KronTrunc.lean`: truncated power series with coefficients in `ℕ` packed as one natural number
  `enc B N c = Σ_{n<N} c(n)Bⁿ` (Kronecker packing) for kernel computations: digits
  (`enc_digit`), truncated products with a sparse series `Σ_j B^{e(j)}` reduced modulo `B^N`
  (`enc_mul_mod`, valid while the product coefficients stay below `B`), the closed form of
  `Σ_j B^{kj}` (`geom_pow`), and a divide-and-conquer digit list (`digs`, `digs_getD`).

### Cyclotomic factors of q-Pochhammer windows (`QSeries/Cyclotomic/`)

- `Window.lean`: counting in windows of consecutive indices: `c^{#}` divides `∏_{i<L} f(a+i)`
  when `c ∣ f i` on a residue class (`pow_dvd_prod_window`, `pow_div_dvd_prod_window`), and a
  periodic predicate that holds somewhere holds `⌊n/p⌋` times in `[0, n)`.
- `Factors.lean`: `Φ_d ∣ 1 − Xⁿ` for `d ∣ n`; `Φ_{2r} ∣ 1 + Xⁿ` for `n ≡ r (mod 2r)`.
- `QPochhammer.lean`: `Φ_d^{#{i<n : d ∣ s+δi}} ∣ (Xˢ; X^δ)_n`,
  `Φ_{2r}^{#{i<n : s+δi ≡ r (2r)}} ∣ (−Xˢ; X^δ)_n`, and `Φ_d^{⌊M/d⌋}` divides every such window
  of length `n ≥ M` once the congruence is solvable (RogersRamanujan's `qPochhammer`).
- `Product.lean`: products `∏ Φ_{f(d)}^{e(d)}` of distinct cyclotomic polynomials: divisibility
  from the factors (in `ℤ[X]` and in `K[X]`, `char K = 0`), monic, degree `Σ e(d)φ(f(d))`;
  `Φ_d^e ∣ P` from multiplicity `≥ e` at every primitive `d`-th root; the root-level window count;
  descent of a monic integer divisor along an injective ring map (e.g. `ℤ[ω] → ℂ`).
- `Divisor.lean`: `∏_{d ∈ S} Φ_d^{⌊M/d⌋} ∣ (Xˢ; X^δ)_n` and the `(−Xˢ; X^δ)_n` version for all
  windows of length `n ≥ M`; the cases `∏_{d ≤ M odd} Φ_d^{⌊M/d⌋} ∣ (Xˢ; X²)_n` and
  `∏_{d ≤ M even} Φ_d^{⌊M/d⌋} ∣ (−Xˢ; X)_n`.
- `Totient.lean`: Gauss's `Σ_{d≤k} ⌊k/d⌋φ(d) = k(k+1)/2`; `Σ_{d≤n} φ(d) ~ 3n²/π²`;
  `Σ_{d≤n odd} φ(d) ~ 2n²/π²`; `Σ_{d odd} ν_d(k)φ(d) = k²`.
- `Degree.lean`: `∏_{d≤M} Φ_d^{⌊M/d⌋} = ∏_{n≤M}(Xⁿ − 1)`; `T(M) = Σ_{d≤M odd} ⌊M/d⌋φ(d)` with
  `M² ≤ 3T(M) ≤ M² + 2M`; degrees of the odd and even window divisors `~ M²/3`, `~ M²/6`.
- `LogBound.lean`: `|log |Φ_n(x)|| ≤ 2` for real `|x| ≤ 1/2`, hence
  `|log |∏_{d∈S} Φ_{f(d)}(x)^{⌊M/d⌋}|| ≤ 2M(1 + log M)` for `S ⊆ [1, M]`.
- `Pade.lean`: cyclotomic factors of the Padé approximants of Fine's series
  (`QSeries.Identities.Pade`) with `Q = q^δ`: if `Φ_d ∣ cᵖ + zᵖ − 1`, `p = d/gcd(d, δ)`, then
  `Φ_d^{⌈⌊M/p⌋/2⌉} ∣ Q_M(z)` and (for `c ≠ 1`) `Φ_d^{⌊M/(2p)⌋} ∣ P_M(z)`, over `ℂ[q]` and over
  `S[q]` for every domain `S ↪ ℂ` (`cyclotomic_pow_dvd_padeDenom_padeNum`).
- `Transfer.lean`: identities at primitive `m`-th roots of unity transfer through `Φ_m`: a
  polynomial vanishing at one complex primitive root is divisible by `Φ_m` and so vanishes at every
  root of `Φ_m` in any commutative ring (`aeval_eq_zero_of_cyclotomic`).
- `ReduceModPrime.lean`: reduction of a primitive `rℓ^a`-th root of unity `p` modulo a chosen
  prime above `ℓ`: for a primitive `r`-th root `x₀` in a field `k` of characteristic `ℓ` there
  is a ring map `f` from the algebraic integers to a domain of characteristic `ℓ` such that
  `q(f(p)) = 0` for every `q ∈ ℤ[X]` with `q(x₀) = 0` (`exists_reduction_of_primitiveRoot`).
- `SqrtFive.lean`: `√5 ∉ ℚ(ζ_N)` and `φ ∉ ℚ(ζ_N)` for `5 ∤ N` (by degrees: `ζ_N ζ_5` has degree
  `4φ(N)`, while `ζ_5` would be quadratic over `ℚ(ζ_N)`), and the conjugation `√5 ↦ −√5` as an
  `F`-algebra map `F(√5) → ℂ` whenever `√5 ∉ F` (`exists_sqrt_five_conj`).
- `ModPrimeCheck.lean`: `P(ω) ≠ 0` at every primitive `N`-th root of unity in characteristic `0`
  from one value `P(g) ≢ 0 (mod p)` at a primitive `N`-th root `g` of `ZMod p`
  (`aeval_ne_zero_of_modp`); the kernel-checkable form with `primCheck p g N` (a `Bool` on `ℕ`
  certifying that `g` has order `N` modulo `p`) and a natural number `v ≡ P(g)`
  (`aeval_ne_zero_of_natCast`).

### Analytic q-series (`QSeries/Analytic/`)

- `QPochhammerInf.lean`: RogersRamanujan's `qPochhammerInf a q` in a complete normed field
  (`‖q‖ < 1`) is the convergent product `∏(1 − aqⁱ)`, the limit of `(a; q)_n`;
  `(a; q)_∞ = (1 − a)(aq; q)_∞ = (a; q)_n(aqⁿ; q)_∞`, `‖(a; q)_∞‖ ≤ exp(‖a‖/(1 − ‖q‖))`,
  `(a; q)_∞ → 1` as `a → 0`, and Euler's sum `Σ_r q^{(i+1)r}(q^{r+1}; q)_∞ = (q; q)_i`.
- `RootOfUnity.lean`: `(Qⁿ; Q)_∞` for `Q = ζe^{−t}` near a primitive `m`-th root of unity:
  `‖1 − ζ^D y‖ ≥ c_m` (`c_m = sin(2π/m)` for `m ≥ 5`, `1` for `m ≤ 4`) for `m ∤ D`, `y ≥ 0`;
  `log ‖(Qⁿ; Q)_∞‖ ≤ −e^{−mnt}/(m²t) + C_m log(1/(1 − e^{−nt}))`; the three regimes in `n`
  (`≤ e t³` up to `S₀(t)`, `≤ e` beyond); a bound for all `t > 0`; `(Qⁿ; Q)_∞ → 0` radially.
- `FormalToAnalytic.lean`: if `f = Σ_i p_i` coefficientwise (`p_i` polynomials) and
  `Σ_{i,k} ‖[X^k]p_i‖‖Q‖^k < ∞` (e.g. from a majorant), then `Σ_k ([X^k]f)Q^k` converges
  absolutely to `Σ_i p_i(Q)`; also for `ℤ[X]`, `ℤ⟦X⟧`, and for sums over the even numbers.
- `RealBounds.lean`: `1/(1 − e^{−s}) ≤ 1 + 1/s`, `(1/t)^N e^{−a/t} → 0`, `t^ρ(A − log t) → 0`
  as `t → 0⁺`, and `Σ_{i,j≥0} e^{−l(i+1)(j+1)} ≤ (1 + log(1 + 1/l))/l`.
- `PeriodicAnnulus.lean`: for `0 < ‖q‖ < 1`, a function holomorphic on the annulus
  `‖q‖ < ‖x‖ < ‖q‖⁻¹` with `E(xq) = E(x)` is constant there
  (`eqOn_const_of_mul_periodic_annulus`), by the maximum principle on a compact sub-annulus; the
  annulus is open and preconnected.
- `QPochhammerHolo.lean`: `‖(a; q)_n‖ ≤ exp(‖a‖/(1 − ‖q‖))`, uniform convergence of `(a; q)_n` on
  balls, `(a; q)_∞ = 0 ↔ ∃ i, aqⁱ = 1` (`qPochhammerInf_eq_zero_iff`), and over `ℂ` the function
  `a ↦ (a; q)_∞` is entire (`differentiable_qPochhammerInf`).
- `EulerExpansion.lean`: Euler's expansions in a complete normed field, `‖q‖ < 1`:
  `Σ yⁿ/(q; q)_n = 1/(y; q)∞` for `‖y‖ < 1` (`hasSum_inv_qPochhammerInf`) and
  `Σ (−1)ᵏq^{k(k−1)/2}aᵏ/(q; q)_k = (a; q)∞` for every `a` (`hasSum_qPochhammerInf_euler`);
  `(q; q)_n ≠ 0`.
- `QPochhammerZeros.lean`: `(a; q)∞ = (1 − aqⁱ)(a; q)_i(aq^{i+1}; q)∞`, and over `ℂ` with
  `0 < ‖q‖ < 1` the zeros `a = q^{−i}` of `a ↦ (a; q)∞` are simple (`deriv_qPochhammerInf_ne_zero`).
- `JacobiTripleProduct.lean`: in a complete normed field with `0 < ‖q‖ < 1`, Cauchy's identity
  `Σ q^{n(n+N)}/((q)ₙ(q)_{n+N}) = 1/(q)∞` (`hasSum_cauchy`) and the **Jacobi triple product**
  `Σ_{n∈ℤ} (−1)ⁿq^{n(n−1)/2}tⁿ = (q; q)∞(t; q)∞(q/t; q)∞` for `t ≠ 0` (`hasSum_jacobi_triple`).
- `LaurentUnique.lean`: uniqueness of Laurent coefficients: two absolutely convergent Laurent
  series that agree on a circle `|z| = R` have the same coefficients (`laurent_coeff_eq`).
- `BlochWigner.lean`: the dilogarithm `li2` on the closed unit disc and the **Bloch–Wigner
  dilogarithm** `D` on `ℂ` (by inversion outside the disc), with `D(z̄) = −D(z)` and `D = 0` on `ℝ`.
- `TsumHolo.lean`: Cauchy's bound on the derivative of a bounded holomorphic function on a ball
  in a normed space over `ℂ` (`norm_fderiv_le_of_ball`), and Weierstrass's theorem in several
  variables: a series of holomorphic functions with a summable bound on each ball is holomorphic
  (`differentiableOn_tsum_of_locally_bounded`).
- `LaurentEval.lean`: evaluation of formal series at a complex `Q`: `LEv f Q v B` says that
  `f ∈ 𝕜⸨X⸩` has no negative terms and `Σ coeff_k f·Q^k = v` converges absolutely (norm sum
  `≤ B`); closed under sums, Cauchy products, powers and `X`-adic sums with summable bounds.
- `Recurrence.lean`: second-order recurrences `Y_i − Y_{i+1} + c_iY_{i+2} = 0` on `ℤ` with all
  `c_i ≠ 0`: uniqueness from two values, the Casoratian step `c_iW_{i+1} = W_i`, two solutions with
  `W₀ ≠ 0` span all solutions; boundedness of real sequences with summable perturbations.
- `LaurentEvalInv.lean`: `LEv` for geometric series, `1/(x; x)_n` and `1/(x; x)_∞` (formal and
  analytic Euler), and absolute convergence over `k ∈ ℤ` for Laurent series with a pole at `0`.
- `LaurentEvalZ.lean`: `LEvZ f s v`, evaluation of Laurent series with a pole at `0` (`s ≠ 0`):
  the value `lev s f = Σ_{k∈ℤ} coeff_k f·s^k`, closed under ring operations, finite sums and
  products, determinants, `X^n` (`n ∈ ℤ`) and Gaussian binomials.
- `Hankel.lean`: for `g` holomorphic on `ℂ∖{0}`, the integral over a Hankel contour (two
  horizontal rays from `−∞` joined by a C¹ path in the slit plane) equals `∮_{|z|=1} g`
  (`hankel_eq_circleIntegral`, via a primitive of `g(e^w)e^w`); circle integrals of absolutely
  convergent Laurent-type sums pick out the `z^{−1}` coefficients.
- `MidpointCauchy.lean`: `|f″| ≤ 4M/r²` by Cauchy's estimate twice, the midpoint rule
  `|∫_{c−½}^{c+½} f − f(c)| ≤ M/r²` for holomorphic `f`, and elementary sum/exponential bounds.
- `HankelPath.lean`: the fundamental theorem along paths in the slit plane that are
  differentiable off a countable set (so piecewise C¹), and a lemma excluding `|g(γ)| ≥ δ` at the
  ends of an infinite path with integrable `g(γ)γ′`; used for Hankel contours in general.
- `QuadCauchy.lean`: Cauchy's theorem on quadrilaterals and parallelograms (divergence theorem),
  the residue theorem on a parallelogram for simple zeros of the denominator
  (`pgramInt_div_eq_sum_residues`), and moving rays by translation and rotation.
- `QPochhammerLower.lean`: lower bounds for `‖(v; q)_∞‖` away from its zeros over any complete
  normed field (`norm_qPochhammerInf_ge`), and the derivative of `(z; q)_∞` at `0`.
- `RectSum.lean`: sums of holomorphic functions as shifted contour integrals with the kernel
  `(e^{2πix} − 1)⁻¹` on rectangles, plus error terms (`sum_eq_shifted_contour`).
- `HankelLift.lean`: continuous logarithms along paths in `ℂ∖{0}` (`exists_continuous_log`, via
  the covering map `exp`), and path integrals of `g` through a primitive of `g(e^w)e^w` along such
  a logarithm; Hankel contours that cross the negative real axis.
- `LaurentEvalExpand.lean`: evaluation commutes with the substitution X ↦ X^N
  (`LEv.expandL_iff`: `LEv (expandL N f) s v B ↔ LEv f (s ^ N) v B`).
- `OneSubExp.lean`: `|1 − e^ξ| ≥ e⁻¹·min(1, |ξ − 2πik|)` for a suitable `k ∈ ℤ`, i.e. a lower
  bound by the distance of `ξ` to `2πiℤ`.
- `SqEval.lean`: `SqEv f Q v` for a power series `f` in `s = Q^{1/2}`: the odd coefficients
  vanish and `Σ_k [s^{2k}]f·Q^k = v`, the value of `f` as a series in `Q = s²` (no square root
  chosen); closed under sums, differences, scalars and the multiplication by `s^{2j}`, holds for
  polynomials in `s²` (`SqEv.eval₂`), unique values, and the evaluation at `s` (`SqEv.hasSum_sq`).
- `UniformBound.lean`: uniform convergence on a set from an error bound `‖F i x − f x‖ ≤ E i`,
  `E → 0` (`tendstoUniformlyOn_of_norm_sub_le`); `e^{−z} ≤ 2/z²` for `z > 0`.
- `LaplaceQuad.lean`: Laplace's method for an amplitude vanishing to second order at the
  saddle: if `‖Ψ(v) + (β/2)v²‖ ≤ C₃|v|³` on `|v| ≤ δ` (`C₃δ ≤ β/4`) and
  `‖Q(v) − (av² + bτ)‖ ≤ C_R(|v|³ + τ|v| + τ²)` with `0 ≤ τ ≤ T ≤ 1`, then
  `∫_{−δ}^{δ} e^{Ψ(v)/T} Q(v) dv = (2πT/β)^{1/2}(aT/β + bτ) + O(T²)`, the constant depending only
  on `β, δ, C₃, C_R, a, b` (`laplace_quad`); `∫ x² e^{−bx²} dx = √(π/b)/(2b)`.
- `OddRootRadial.lean`: series with block ratio (`f(n+m) = c·f(n)`, `‖c‖ < 1`: absolutely
  convergent, sum `(Σ_{n<m} f n)/(1 − c)`); `Π_{l<m}(1 + xη^l) = 1 + x^m` and
  `‖1 + yw‖ ≥ c > 0` at roots of unity of odd order; `oddRoot_radial`: for `ζ` primitive of odd
  order `m`, `a ≤ 2` coprime to `m`, `G(ρ) = Σ_n d_n ρ^{e_n}/Π_{j<n+s}(1 + (ρζ)^{aj+b})`
  (`‖d_n‖ ≤ 1`, `n² ≤ e_n ≤ E(n+1)²`) converges absolutely on `ρ₀ ≤ ρ ≤ 1` with
  `‖G(ρ) − G(1)‖ ≤ C(1 − ρ)` (block domination `ρ^{n²}/|P_{n+s}(ρ)| ≤ D(4/7)^{⌊n/m⌋}` and the
  mean value inequality per term).
- `ThetaOddRoot.lean`: `θ₄(q) = Σ_{k∈ℤ} (−1)^k q^{k²}` at `q = ζe^{−t}`, `ζ = e^{2πih/m}`, `m` odd:
  `|θ₄| ≤ C t^{−1/2} e^{−π²/(4m²t)}` for `0 < t ≤ 1` (`norm_theta4_odd_root_le`), by residue
  classes mod `m` and Poisson summation of `Σ_j (−1)^j e^{−t(r+Mj)²}` (`norm_tsum_alt_gauss_le`);
  the one- and two-sided series agree (`theta4_nat_eq_tsum_int`).
- `RogersRamanujanEval.lean`: the Rogers–Ramanujan sums in a complete normed field in Bailey
  form, `G(Q) = (Q; Q)∞⁻¹ Σ_r Q^{r²} αt₁ Q r`, `H(Q) = (1 − Q)(Q; Q)∞⁻¹ Σ_r Q^{r+r²} αt₂ Q r`
  (`hasSum_rr_first_bailey`, `hasSum_rr_second_bailey`), hence
  `|G(Q)| ≤ 2/((1 − ‖Q‖)|(Q; Q)∞|)`, `|H(Q)| ≤ 2/((1 − ‖Q‖)²|(Q; Q)∞|)`.
- `RootOfUnityLower.lean`: `‖(Q; Q)∞‖ ≥ exp(−π²/(6m²t) + C_m log(1 − e^{−t}))` for `Q = ζe^{−t}`,
  `ζ` a primitive `m`-th root of unity (`norm_qPochhammerInf_self_ge`), the counterpart of
  `log_norm_qPochhammerInf_le`.
- `EulerSwap.lean`: in a complete normed field, `‖p‖, ‖r‖, ‖x‖ < 1`, `‖t‖ ≤ 1`, the interchange
  of Euler's two expansions `Σ_i xⁱ(ytⁱ; r)_∞/(p; p)_i = Σ_k (−1)ᵏr^{k(k−1)/2}yᵏ/((r; r)_k
  (xtᵏ; p)_∞)` (`exists_hasSum_euler_swap`; the rearrangement behind Watson's relations for the
  fifth-order mock theta functions); `(a; q)_∞ = (a; q²)_∞(aq; q²)_∞`,
  `(a; q)_∞(−a; q)_∞ = (a²; q²)_∞`, `(q; q)_∞ ≠ 0`, `(−q; q)_∞ ≠ 0` for `‖q‖ < 1`; Gauss's
  `1 + 2Σ_{n≥1}(−1)ⁿq^{n²} = (q; q)_∞/(−q; q)_∞` over `ℂ` (`theta4_eq_qPochhammerInf_div`).
- `MordellBound.lean`: the Mordell integrals
  `L_a(α) = ∫₀^∞ e^{−3αu²/2}·2cosh(aαu)/(2cosh(αu) − 1) du` (`mordellInt`): the ray can be turned
  to the direction on which `αu² ≥ 0` (`mordellInt_eq_turned`), `|2cosh Z − 1| ≥ e^{Re Z}/15` on
  `|Im Z| ≤ Re Z`, and `|L_a(α)| ≤ 15·(2π/(3|α|))^{1/2}` for `|a| ≤ 1` on the whole half-plane
  `Re α > 0` (`norm_mordellInt_le`).
- `InvQPochhammerPF.lean`: in a complete normed field, `0 < ‖q‖ < 1`, the partial fractions
  `Σ_{j≥0} (−1)ʲq^{j(j+1)/2}/((q; q)_j(1 − wqʲ)) = (q; q)_∞/(w; q)_∞` for `wqʲ ≠ 1`
  (`hasSum_inv_qPochhammerInf_pf`, from `(1 − w)F(w) = F(wq)`, without continuation), the form
  with two Lambert denominators (`hasSum_pf_two`), and `inf_j ‖1 − wqʲ‖ > 0`
  (`exists_le_norm_one_sub_mul_pow`).
- `RecurrenceSum.lean`: alternating sums of absolutely summable solutions of the `q`-recurrences
  `b_{j+2} = −p·b_{j+1} + s·p^{2j+3}·b_j` and `b_{m+2} = t·p^{2m+1}(b_m + p·b_{m+1})`:
  `Σ(−1)ʲb_j = b₀·Σ sᵏp^{2k²+k}/(p; p²)_k − b₁·Σ sᵏp^{2k²+3k}/(p; p²)_{k+1}` and
  `Σ(−1)ᵐb_m = b₀·Σ(−t)ᵏp^{k(k−1)}(p; p²)_k(1 + tp^{2k}) − b₁·Σ(−t)ᵏp^{k²+k}(p; p²)_k`
  (`tsum_alt_of_rec_down`, `tsum_alt_of_rec_up`), by iterating the functional equation of the
  generating function along `z = p^{2k}`; the dual sums of state integrals of Faddeev's
  quantum dilogarithm are of this form.
- `EvenOddParts.lean`: even and odd parts of a series: for a summable `f : ℕ → R` in a complete
  normed ring, `2·Σ_n f(2n) = Σ_n f(n) + Σ_n (−1)ⁿf(n)` and
  `2·Σ_n f(2n + 1) = Σ_n f(n) − Σ_n (−1)ⁿf(n)` (`two_mul_tsum_even`, `two_mul_tsum_odd`), with
  the summability of `(−1)ⁿf(n)` (`summable_neg_one_pow_mul`).
- `QDifferenceVanish.lean`: over `ℂ`, `0 < ‖q‖ < 1`, `β ≠ 0`: a function `F` holomorphic on
  `ℂ ∖ {0}` with `d²·F(d) = α·F(qd) + β·F(q²d)` is `0` (`eq_zero_of_sq_mul_eq_qDilations`; a
  growth argument with Liouville's theorem in place of Laurent coefficients), and the version
  for removable singularities with the equation off a discrete set
  (`eq_zero_of_sq_mul_eq_qDilations_of_removable`).
- `QPochhammerDeriv.lean`: over `ℂ`, `‖q‖ < 1`, the derivative in `a` off the zeros:
  `d/da (a; q)_∞ = −(a; q)_∞·Σ_{i≥0} qⁱ/(1 − aqⁱ)` for `aqⁱ ≠ 1` (`hasDerivAt_qPochhammerInf`,
  from `P(a) = (1 − a)·P(aq)`, without differentiating the product), and the convergence of the
  series (`summable_pow_div_one_sub_mul_pow`).
- `QPochhammerParam.lean`: `‖(a; q)_∞ − 1‖ ≤ exp(‖a‖/(1 − ‖q‖)) − 1` (also for `(a; q)_n`), `≤
  2e²‖a‖` for `‖a‖ ≤ 1`, `‖q‖ ≤ ½`, and the `O` form `isBigO_qPochhammerInf_sub_one`; `(0; q)_∞ =
  1`; `differentiableOn_qPochhammerInf_comp`: `z ↦ (a(z); q(z))_∞` is holomorphic on an open set
  where `a`, `q` are holomorphic and `‖q‖ < 1` (e.g. `p ↦ (−p; p²)_∞` on the unit disc).
- `DilationVanish.lean`: over `ℂ`, `0 < ‖q‖ < ‖c‖ < 1`: a function `F` holomorphic on `ℂ ∖ {0}` with
  `c·F(qd) = F(d)` for all `d ≠ 0` vanishes (`eq_zero_of_mul_dilation_eq`; growth argument and
  Liouville, no Laurent expansion); `zpow_mul_dilation_eq` (`cⁿF(qⁿd) = F(d)`, `n ∈ ℤ`),
  `exists_zpow_mul_mem_annulus`.
- `OnePhiOne.lean`: the `₁φ₁` sum (q-Gauss, `b → ∞`) over a complete normed field: `Σ_i (A;
  q)_i(−1)ⁱq^{i(i−1)/2}Bⁱ/((q; q)_i(AB; q)_i) = (B; q)∞/(AB; q)∞` (`hasSum_onePhiOne`); the analytic
  counterpart of `Identities.hasSum_qGauss_limit`.
- `RaySector.lean`: rotating a ray across a sector `g + ℝ₊v + ℝ₊w` on which `f` is holomorphic
  and bounded by `Ce^{−κ(a+c)² + L(a+c)}` at `g + av + cw` far out: both ray integrals converge
  absolutely and agree (`ray_rotate_of_sector_bound`).
- `ParamHolo.lean`: in a finite-dimensional normed space over `ℂ`, a parametric integral
  `∫ F z t dμ(t)` of holomorphic functions (each `F z` a.e. strongly measurable) with an integrable
  bound on a ball around each point of `U` is holomorphic on `U`
  (`differentiableOn_integral_of_locally_bounded`, one variable
  `differentiableOn_integral_of_locally_bounded_complex`); `t ↦ D(F · t)(z₀)` is a.e. strongly
  measurable (`aestronglyMeasurable_fderiv_of_differentiableOn`).
- `SinhFourier.lean`: for `Re a > 0`, `0 < c < Re(1/a)`, `|Im w| < π Re a` and `σ = t + ic`, the
  integrals `K_a(w) = ∫_ℝ e^{−iwσ}/sinh(πaσ) dt` (`sinhK`) and
  `G_a(w) = ∫_ℝ e^{−iwσ}/(σ sinh(πaσ)) dt` (`sinhG`) converge absolutely and satisfy
  `K_a(w)(1 + e^{w/a}) = −2ie^{w/a}/a` (`sinhK_mul_one_add_exp`, residue theorem on a
  parallelogram), `G_a' = −iK_a` (`hasDerivAt_sinhG`) and `exp(−G_a(w)/2) = 1 + e^{w/a}`
  (`exp_neg_sinhG_half`).
- `Faddeev.lean`: Faddeev's integral `F(x, w) = ∫_{Im σ = c} e^{−iwσ}/(4σ sinh(πσ) sinh(πxσ)) dσ`
  (`fadInt`) for `Re x > 0`, `0 < c < min(1, Re(1/x))`, `|Im w| < π(1 + Re x)`: a lower bound for
  the denominator locally uniform in `x` (`fadDen_lower`), the bound
  `|F| ≤ e^{c Re w}·2/(κ(l − |Im w|))` (`fadInt_bound`) and holomorphy in `(x, w)`
  (`differentiableOn_fadInt`).
- `FaddeevProduct.lean`: the two functional equations
  `e^{F(w − πix)} = (1 + e^w)e^{F(w + πix)}` and `e^{F(w − πi)} = (1 + e^{w/x})e^{F(w + πi)}`
  (`fadInt_exp_shift_x`, `fadInt_exp_shift_one`), and Faddeev's integral as the product formula:
  `e^{F(w)}·(−e^{−πi/x}e^{w/x}; e^{−2πi/x})∞ = (−e^{πix}e^w; e^{2πix})∞` for `Im x > 0`
  (`fad_product_upper`) and `e^{F(w)}·(−e^{−πix}e^w; e^{−2πix})∞ = (−e^{πi/x}e^{w/x}; e^{2πi/x})∞`
  for `Im x < 0` (`fad_product_lower`), both for `Re x > 0`.
- `GaussLine.lean`: on a line `y = y₀ + r·e^{−iδ}`, `0 < δ < π/2`,
  `‖e^{−πiy² + 2πuy}‖ ≤ exp(π‖y₀‖² + 2π‖u‖‖y₀‖ + (2π‖y₀‖ + 2π‖u‖)|r| − π sin(2δ) r²)`
  (`gaussLine_norm_le`); if `A(p, r)` is a.e. strongly measurable in `r`, holomorphic in `p ∈ V`
  (open, finite-dimensional) and `‖A(p, r)‖ ≤ Ce^{K|r|}`, then
  `(p, u) ↦ ∫ e^{−πiy² + 2πuy}A(p, r) dr` is holomorphic on `V × ℂ`
  (`differentiableOn_integral_gaussLine`) and the integrand is integrable (`integrable_gaussLine`).
- `QPochhammerExpLower.lean`: for `‖a‖ ≤ α < 1` and `‖q‖ ≤ ρ < 1`,
  `exp(−α/((1 − α)(1 − ρ))) ≤ ‖(a; q)∞‖ ≤ exp(α/(1 − ρ))`
  (`norm_qPochhammerInf_ge_exp_of_le`, `norm_qPochhammerInf_le_exp_of_le`).
- `StripShift.lean`: if `f` is holomorphic on the closed strip between `Im z = c₁` and
  `Im z = c₂` and `‖f(t + is)‖ ≤ Ce^{−κ|t|}` there, then `∫ f(t + ic₁) dt = ∫ f(t + ic₂) dt`
  (`integral_horizontal_eq`).
- `FaddeevB.lean`: Faddeev's integral in the symmetric form
  `F_b(u) = ∫_{Im σ = c} e^{−iuσ}/(4σ sinh(πbσ) sinh(πσ/b)) dσ` (`fadB`) for every `b` with
  `Re b > 0`, `0 < c < min(Re b, Re(1/b))`, `|Im u| < π(Re b + Re(1/b))`: holomorphy in `(b, u)`
  (`differentiableOn_fadB`), independence of `c` (`fadB_height`), `F_{1/b} = F_b` (`fadB_inv`),
  `F_β(u) = F(β², βu)` at height `c/β` for real `β > 0` (`fadB_real`), and the functional
  equations `e^{F(u − πib^{±1})} = (1 + e^{ub^{±1}})e^{F(u + πib^{±1})}` (`fadB_exp_shift`,
  `fadB_exp_shift_inv`).
- `QPochhammerJoint.lean`: `(a, q) ↦ (a; q)_∞` is jointly continuous on `ℂ × {‖q‖ < 1}`
  (`continuousAt_qPochhammerInf`, and `continuousAt_qPochhammerInf_comp` for
  `p ↦ (a(p); q(p))_∞` on any topological space).
- `LineStrip.lean`: integrals over slanted lines as differences of rays, independence of the
  base point, the residue theorem for one simple pole on a parallelogram, and shifting a line
  across a strip with or without a pole (`integral_line_sub_strip`, `integral_line_eq_strip`).
- `LineHolo.lean`: holomorphy of parametric line integrals under locally uniform Gaussian bounds
  (`differentiableOn_integral_of_gauss_bound`), and one integrable Gaussian dominating function
  on compact parameter sets (`exists_gauss_dom`).
- `RecurrenceSumW.lean`: the weighted version of the second sum: for `‖p‖ < 1`, `‖w‖ ≤ 1` and
  `b_{m+2} = t·p^{2m+1}(b_m + p·b_{m+1})`, `Σ(−1)ᵐwᵐb_m = b₀·Σ(−tw)ᵏp^{k(k−1)}(wp; p²)_k(1 +
  twp^{2k}) − b₁·w·Σ(−tw)ᵏp^{k(k−1)}(wp; p²)_k·p^{2k}` (`tsum_alt_w_of_rec_up`).
- `IdentityPreconnected.lean`: the identity theorem along a preconnected set inside the domain of
  holomorphy, in any normed space (`eventuallyEq_of_isPreconnected`), and the cut plane minus a
  countable set is preconnected (`isPreconnected_slitPlane_diff_countable`).
- `QPochhammerJointHolo.lean`: `(a, q) ↦ (a; q)_∞` is jointly holomorphic on `ℂ × {‖q‖ < 1}`
  (`differentiableAt_qPochhammerInf_prod`).
- `RaySectorExp.lean`: the same with an exponential bound `Ce^{−κ(a+c)}` on the sector
  (`ray_rotate_of_sector_bound_exp`), absolute convergence of ray integrals with such a bound, and
  integrability of a continuous `g : ℝ → ℂ` with `‖g(r)‖ ≤ Ce^{−κ|r|}` far out
  (`integrable_of_bound_exp_abs`).
- `LogisticIntegral.lean`: `∫_ℝ e^{2πas}/(1 + e^{2πs}) ds = 1/(2 sin πa)` for `0 < a < 1`
  (`integral_exp_mul_div_one_add_exp`, and the scaled form with `y = βs`), via the real Beta
  integral `∫₀¹ x^{α−1}(1 − x)^{β−1} dx = B(α, β)` and the logistic substitution.
- `RadialBlocks.lean`: radial limits at a primitive even root of unity `ζ` of order `X`: for
  coefficients `‖c_n(q)‖ ≤ 1` continuous at `ζ`,
  `Σ c_n(ρζ)(ρζ)^{n(n+1)/2}(−ρζ; ρζ)_n → Σ_{n<X/2} c_n(ζ)ζ^{n(n+1)/2}(−ζ; ζ)_n` as `ρ → 1⁻`
  (`tendsto_radial_sum`), from a geometric bound uniform in `ρ` (`norm_radial_term_le`).
- `StolzDual.lean`: Stolz-angle limit at `1`: for `‖c_k(p)‖ ≤ 1` continuous at `1`, `c_0 = 1`,
  `Σ c_k(p)p^{k²+k}(p; p²)_k → 1` as `p → 1` in `‖1 − p‖ ≤ (3/2)(1 − ‖p‖)` (`tendsto_stolz_sum`).
- `FaddeevLeading.lean`: the leading term of Faddeev's integral at height `½` for small real `x`:
  `Λ(w) = ∫_ℝ e^{−iwσ}/(4σ² sinh(πσ)) dt`, `σ = t + i/2` (`fadLi`), with
  `Λ' = (i/2)·log(1 + e^w)` for `|Im w| < π` (`hasDerivAt_fadLi`, `sinhG_one_eq_log`),
  `Λ → 0` along `w → −∞` (`tendsto_fadLi_atBot`), and
  `‖F(x, w) − Λ(w)/(πx)‖ ≤ 5πe^{Re w/2}` for `0 < x ≤ ¼`, `|Im w| ≤ π`
  (`norm_fadInt_sub_fadLi_le`).
- `FaddeevCone.lean`: the same for complex `x` with `‖x‖ ≤ ¼`, `‖x‖ ≤ 2·Re x` (`|arg x| ≤ 60°`):
  `|1/sinh u − 1/u| ≤ 42|u|/(1 + |u|²)` on the line `u = πx(t + i/2)` (`cone_line`,
  `norm_inv_sinh_sub_inv_le_cone`), `‖F(x, w) − Λ(w)/(πx)‖ ≤ 21πe^{Re w/2}` for `|Im w| ≤ π`
  (`norm_fadInt_sub_fadLi_le_cone`) and `≤ 42π‖x‖e^{Re w/2}/ε` for `|Im w| ≤ π − ε`
  (`norm_fadInt_sub_fadLi_le_small`).
- `TaylorBall.lean`: uniform Taylor remainders for functions holomorphic on a closed disc:
  `‖f z − Σ_{n<K} f⁽ⁿ⁾(0)zⁿ/n!‖ ≤ 2B(‖z‖/R)^K` for `‖z‖ ≤ R/2` when `‖f‖ ≤ B` on the circle
  of radius `R` (`norm_sub_taylor_le_of_sphere`).
- `ConvExp.lean`: the convolution exponential `convExp K = Σ_n K^{*n}` of a kernel
  `K(u, s)` along segments on a set star-shaped in `s` (`IsStarS`): holomorphy
  (`convExp_differentiableOn`), the bound `‖E‖ ≤ c·e^{2√(c|s|)}` (`norm_convExp_le`) and the
  Laplace transform `∫₀^∞ e^{−ξx}E = exp(∫₀^∞ e^{−ξx}K) − 1` (`laplace_convExp`).
- `LineStripExp.lean`: shifting a line across a strip with one simple pole under an exponential
  bound `Ce^{−κ|r|}` in the strip (`integral_line_sub_strip_exp`, `integral_line_sub_of_pgram_exp`).
- `LogisticLine.lean`: `∫ e^{μre}/(1 + e^{re})·e dr = π/sin πμ` along a tilted line `ℝe`
  (`Re e > 0`) for complex `μ` with `Re(μe) > 0 > Re((μ − 1)e)`, so also for `Re μ > 1`
  (`integral_logistic_line`; the line is moved by `2πi` across the pole `iπ`).
- `SteepestDescent.lean`: Laplace's method along a line with complex quadratic coefficient `β`
  (`Re β ≥ β₀ > 0`): if `|Ψ(v) + βv²/2 − φ₃v³| ≤ C₄v⁴` and `|g(v) − g₀ − g₁v| ≤ Lv²` on
  `|v| ≤ δ`, then `∫_{−δ}^{δ} e^{Ψ/T}g = (2πT/β)^{1/2}g₀ + O(T^{3/2})` (`laplace_local`), and
  over `ℝ` given `|e^{Ψ/T}g| ≤ Ae^{−c₁|v|/T}` for `|v| ≥ δ` (`laplace_line`); the constant is
  uniform in `β`, `Ψ`, `g` and `T`.
- `MidpointTaylor.lean`: the midpoint rule on `[a − 1, a + 1]` along a line: if `G′ = G₁`,
  `G₁′ = G₂` and `‖G₂‖ ≤ M` there, then `‖∫_{a−1}^{a+1} G − 2G(a)‖ ≤ 2M/3`
  (`norm_integral_sub_two_mul_le_midpoint`).
- `OddRootPochhammer.lean`: `(p; p²)ₙ = O(|τ|)` for all `n ≥ (h + 1)/2` when `p = ζe^{−τ}`, `ζ`
  a primitive root of unity of odd order `h`, `Re τ > 0`, `|Im τ| ≤ K|τ|²`, `τ` small
  (`norm_qPochhammer_near_oddRoot_le`), via `Π_{m<h}(1 − ζ^{2m+1}V) = 1 − V^h`.
- `FaddeevResidue.lean`: Faddeev's integral at real `x` moved from `Im σ = ½` up across the
  poles `σ = in`, residues `−i(−e^u)ⁿ/(2n·sin πnx)` (`fadInt_half_eq_sum`), and a bound on the
  line `Im σ = h` with `sin²(πh) = 1` (`norm_fadInt_le_of_sin`).
- `SectorRotation.lean`: rotating a ray across a sector containing poles: linearity of
  `segInt`/`pgramInt` (`segInt_add`, `pgramInt_add`, `pgramInt_const_mul`), and
  `∫₀^∞ f(g + rv)v − ∫₀^∞ f(g + rw)w = K` when the boundary integrals of the parallelograms
  `g + [0, R_m]v + [0, R_m]w` tend to `K` and their far sides tend to `0`
  (`integral_ray_sub_ray_of_pgram`), or under an exponential bound on the far sides
  (`integral_ray_sub_ray_of_pgram_exp`).
- `RealImplicit.lean`: the real-analytic implicit function theorem for a scalar equation in two
  real variables (`exists_analyticAt_implicit`, from Mathlib's `ContDiff ω` implicit function
  theorem), and analyticity of a left inverse of an analytic function with nonzero derivative
  (`analyticAt_of_eventually_leftInverse`).
- `LaplaceMethod.lean`: Laplace's method with complex `t` on a contour parametrised by `s ∈ ℝ`:
  if `|V(s) − V₀ − A₂s²/2 − A₃s³| ≤ C₄s⁴` near `0`, `Re((V(s) − V₀)|t|/t) ≤ −c·min(s², |s|)`,
  `|f| ≤ Ce^{C|s|}|e^{V/t}|` and `f = e^{V/t}(1 + O(|t|))` near `0`, then
  `∫ f = (2πt/(−A₂))^{1/2}e^{V₀/t} + O(|t|^{3/2}|e^{V₀/t}|)` (`laplace_method`), relative error
  `O(|t|)` given `0 < |A₂| ≤ A` (`laplace_method_rel`); reduces to `laplace_line`.
- `LaplaceAmp.lean`: the same with an amplitude, `f ≈ e^{V/t}g` near `0`,
  `|g − g₀ − g₁s| ≤ Ls²`: `∫ f = (2πt/(−A₂))^{1/2}e^{V₀/t}g₀ + O(|t|^{3/2}|e^{V₀/t}|)`
  (`laplace_amp`, `laplace_amp_rel`); first-order amplitudes `1 + g₁s` (`laplace_method_amp`).
- `SegPrimitiveRay.lean`: segment integrals of a function holomorphic on a disc via a primitive
  (`exists_segInt_primitive_ball`), shifted half-line integrals, and moving the base point of a
  ray integral along the ray (`ray_integral_shift`).
- `StolzDualPow.lean`: `Σ_k c_k(p)p^{k²+k}(p; p²)_k → 1` as `p → 1` in a Stolz angle when
  `‖c_k(p)‖·‖p‖^k ≤ 1`, `c_0 = 1`, `c_k` continuous at `1` (`tendsto_stolz_sum_pow`).
- `FreqDisjoint.lean`: absolutely convergent trigonometric series `Σ c_i e^{2πiz_iu/L}` with
  integer frequencies: the coefficient of frequency `m` as `(1/L)∫₀^L` (`fourier_fiber_eq`), and
  two such series that agree everywhere with disjoint frequency sets vanish
  (`tsum_freq_eq_zero_of_disjoint`).
- `ConvexMidpoint.lean`: midpoint and trapezoid bounds for convex functions (`F′ = g`, `g′`
  monotone): `2s·g(m) ≤ F(m+s) − F(m−s) ≤ s(g(m−s) + g(m+s)) ≤ 2s·g(m) + s²(g′(m+s) − g′(m−s))`,
  the telescoped midpoint-sum bounds (`convex_midpoint_sum_bounds`), and MVT helpers
  `le_of_hasDerivAt_nonneg(_Ioo)`, `lt_of_hasDerivAt_pos_Ioo`.
- `PeriodicFourier.lean`: Fourier expansion of a periodic entire function `g(w+T) = g(w)` with
  `c_m = (1/T)∫₀^T g(t)e^{−2πimt/T}dt` (`periodicFourierCoeff`): contour shift to any horizontal
  line, `|c_m| ≤ B_y e^{2πmy/T}`, decay `c_m = O(e^{−Km})` for every `K`, and
  `g(w) = Σ_m c_m e^{2πimw/T}` on `ℂ` (`hasSum_periodicFourier`).
- `PrincipalSqrt.lean`: facts on the principal square root: `(√z)² = z` (`sqrt_sq_self`),
  `Re √z > 0` off `(−∞, 0]`, `Im √z > 0` for `Im z > 0`, uniqueness from the square and the sign
  of `Re` or `Im` (`sqrt_eq_of_sq_of_re_pos`, `sqrt_eq_of_sq_of_im_pos`), `conj √z = √(conj z)`.
- `ConjConjHolo.lean`: `z ↦ conj(g(conj z))` is holomorphic on `ℂ²` when `g` is
  (`differentiableOn_conj_conj_prod`), and the entries of `M(p)⁻¹` for a holomorphic `3 × 3`
  matrix `M` are holomorphic where `det M ≠ 0` (`differentiableOn_inv_fin_three`).
- `SechFourier.lean`: the Fourier transform of `1/cosh`: `∫_ℝ e^{−iwt}/cosh(πt) dt = 1/cosh(w/2)`
  for `|Im w| < π` (`integral_cexp_div_cosh`, from `sinhK_mul_one_add_exp`), and the consequences
  `∫_ℝ e^{κt}/cosh(πt) dt = 1/cos(κ/2)`, `∫₀^∞ cosh(by)/cosh(cy) dy = (π/(2c))/cos(πb/(2c))` for
  `|b| < c` (`integral_Ioi_cosh_div_cosh`) and `½∫_ℝ r^{−½+iτ}/cosh(πτ) dτ = 1/(1 + r)`
  (`integral_cpow_div_cosh`).
- `PeriodicLaurent.lean`: an entire function of period `1` is a Laurent series in `z = e^{2πiw}`
  on `ℂ \ {0}`: `Σ_{n∈ℤ} |c_n|rⁿ < ∞` for every `r > 0` (`periodicLaurent_summable`) and
  `g(w) = Σ_n c_n(e^{2πiw})ⁿ` (`periodicLaurent_hasSum`).
- `BoundaryTaylor.lean`: derivatives of a series of holomorphic functions up to the boundary: if
  each term is bounded by `Mₙ` on discs of radius `ρₙ` about the points of `K` and
  `Σ Mₙ/ρₙᵏ < ∞` for every `k`, the series of `k`-th derivatives is continuous on `K`, termwise
  differentiation holds on open `V ⊆ K` (`iteratedDeriv_tsum_of_bound`) and the derivatives have
  boundary limits (`tendsto_iteratedDeriv_tsum_of_bound`); comparison of Taylor series through
  boundary limits for `L = O₀ + F₁O₁ + F₂O₂` (`powerSeries_eq_of_boundary_limits`).
- `LaurentEvalPoch.lean`: `LEv` evaluation of `(cx; x)_n`, `1/(cx; x)_n` (`‖c‖ ≤ 1`) and
  `(cx; x)_∞` (Euler's expansion) at `‖Q‖ < 1` (`LEv.qPochhammer_C`, `LEv.inv_qPochhammer_C`,
  `LEv.qPochhammerInf_C`).
- `CubeRootPochhammer.lean`: `Q^{J²}/(Q;Q)_J ≤ (Q/(1−Q))^J/J!`; `‖1 − wa‖² = 1 + a + a²` for
  `w² + w + 1 = 0`; `(r⁹;r⁹)_{⌊n/3⌋} ≤ ‖(ζr;ζr)_n‖` at a primitive cube root
  (`qPochhammer_le_norm_cubeRoot`); `‖Σ d_n q^{e_n}/(q;q)_n‖ ≤ m·exp(Q/(1−Q))` under a block
  bound (`norm_tsum_div_qPochhammer_le`).
- `LocMer.lean`: `LocMer U Z E f`, local meromorphy in several variables with a prescribed pole
  set `Z` (near each point of `U` a holomorphic `g`, nonzero off `Z`, with `g·f` holomorphic off
  `Z ∪ E`); closed under sums, products, finite sums and products, pull-back along holomorphic
  maps, matrix products, `det`, `adjugate`; holomorphic representatives off `Z` (`diffAt`).
- `TaylorTwoLittleO.lean`: second-order Taylor expansion with little-o remainder for complex
  functions: if `f′ = f₁` on a ball and `f₁′(z₀) = f₂`, then for every `ε > 0` there is `δ > 0`
  with `‖f(z₀ + w) − f(z₀) − f₁(z₀)w − f₂w²/2‖ ≤ ε‖w‖²` for `‖w‖ < δ` (`norm_sub_taylor_two_le`).
- `DecreasingLaplaceSum.lean`: Laplace-type sums `Σ_n exp(−aεn² − bεn + Σ_{k<n+m} g((α + kβ)ε))`
  for a decreasing integrable `g > 0` with a logarithmic singularity at `0`: the maximum `Φ*` of
  `Φ(ξ) = −aξ² + G(βξ)/β` exists (`laplaceSum_exists_max`) and the largest term and the sum are
  `ε^{±κ}e^{Φ*/ε}` (`laplaceSum_bounds`; Lemma P34 of v71).
- `HankelGamma.lean`: Hankel's formula for `1/Γ(s)`, all complex `s`, on the contour
  ray–segment–ray (`hankel_gamma`, `tendsto_hankelV`), and its termwise form with `e^{A/τ}`
  (`hankel_exp_series`).
- `CircleLaurentRadius.lean`: if `f(z) = Σ_i c_i z^{e_i}` on `|z| = R` with `Σ‖c_i‖R^{e_i} < ∞`,
  then `∮_{|z|=R} f = 2πi·Σ_{e_i=−1} c_i` (`hasSum_circleIntegral_of_laurent_radius`).
- `CoshRatioCos.lean`: `∫₀^∞ cos(xy)·cosh y/cosh 2y dy = π/(2√2)·cosh(πx/4)/cosh(πx/2)`
  (`integral_Ioi_cos_mul_cosh_div_cosh_two`).
- `WronskianZero.lean`: a vanishing Wronskian `fg′ − gf′ = 0` on a connected open set with
  `g(z₀) ≠ 0` forces `f = (f(z₀)/g(z₀))·g` (`eq_const_mul_of_wronskian_eq_zero`).
- `AntitoneSum.lean`: sums of an antitone derivative compared with its primitive, by the mean
  value theorem (`antitoneDeriv_sum_le`, `antitoneDeriv_le_sum`).
- `OddRootLogDeriv.lean`: for `η` a primitive `m`-th root of unity, `m` odd:
  `Σ_{l<m} xη^l/(1 + xη^l) = m·x^m/(1 + x^m)` (`sum_mul_div_one_add_mul_pow`).
- `AltSumLimit.lean`: `Σ(−1)^j g_j = g₀/2 + (g₀ − g₁)/4 + ¼Σ(−1)^jΔ²g_j` (`alt_tsum_eq`), the
  limit `Σ(−1)^j g_s(j) → L/2` by Tannery's theorem (`tendsto_alt_tsum`), and
  `|W(x+2h) − 2W(x+h) + W(x)| ≤ h²·sup|W″|` (`norm_second_diff_le`).
- `TaylorCoeffZero.lean`: Taylor coefficients at `0` (`taylorCoeff f k = f⁽ᵏ⁾(0)/k!`) and the
  Taylor series as a formal power series; additive and multiplicative on functions analytic at `0`,
  a truncated substitution formula for `W·(A∘Y)` with `Y(0) = 0` (`taylorCoeff_mul_comp`), and
  termwise expansion of a series under a summable bound (`taylorCoeff_tsum`).
- `ParamTaylorCoeff.lean`: if `(a, x) ↦ f a x` is holomorphic on an open set containing `U × {0}`,
  then `a ↦ taylorCoeff (f a) k` is holomorphic on `U` (`differentiableOn_taylorCoeff_param`).
- `PolyGrowthPowerSeries.lean`: power series with coefficients bounded by `C(n+1)^p`
  (`PolyGrowth`): summability on the unit disc, closure lemmas, the shift `u·Σbₙuⁿ` and termwise
  `θ = u·d/du` (`PolyGrowth.theta`).
- `GevreyTail.lean`: elementary bounds for factorial remainders: `Σ nᴷrⁿ ≤ K!/(1 − r)^{K+1}`,
  `e^{−a/x} ≤ K!(x/a)ᴷ`, tails of geometrically bounded series, and
  `Σ_{k<K} uᵏ ≤ (u/u₀)ᴷ/(1 − u₀)`.
- `GaussEvenMoment.lean`: even Gaussian moments `∫₀^∞ u^{2m}e^{−bu²} du = (2m)!/(m!(4b)^m)·√π/(2√b)`
  and the polar forms `z^{1/2} = √|z|·e^{i·arg z/2}`, `z^{−1/2} = e^{−i·arg z/2}/√|z|`.
- `GevreyMul.lean`: coefficient bounds `‖aₖ‖ ≤ 2A·k!·Bᵏ` from a Gevrey-1 remainder bound at points of
  every small modulus (`gevrey_coeff_le`), and the Gevrey-1 bound for `e^{βt}·f` with the Cauchy
  product coefficients `gevreyExpMul` (`gevrey_exp_mul`).
- `CoshSectorBound.lean`: `e^{|Re z|} ≤ e·|2cosh z|` and `|1/(2cosh z)| ≤ e·e^{−|Re z|}` on the
  double sector `|Im z| ≤ |Re z|`.
- `RayShiftNonneg.lean`: moving the base point of a ray integral forward by `t ≥ 0`, with
  continuity needed only on the ray (`ray_integral_shift_of_nonneg`).
- `PsiNegExp.lean`: `2ψ(−e^{−w}) = θ(τ/2, τ)` with `τ = ½ + iw/(2π)`
  (`two_mul_tsum_psi_neg_exp_eq_jacobiTheta₂`) and, by the theta functional equation twice,
  `|ψ(−e^{−w})| ≤ K(Re w)^{−1/2}e^{−π² Re w/(8|w|²)}` near `0` (`exists_norm_psi_neg_exp_le`).
- `AltSumRate.lean`: error bounds for alternating sums by two Euler transformations:
  `‖Σ(−1)^j W(x₀+hj) − W(x₀)/2‖ ≤ h·sup|W′|/4 + h²·Σ_j sup_{[x₀+hj,∞)}|W″|/4`
  (`norm_alt_tsum_sample_sub_le`), and `Σ_j e^{−aj²} ≤ e(1 + 1/(2√a))` (`tsum_exp_neg_mul_sq_le`).
- `ThetaFunctionalEq.lean`: a function holomorphic on `ℂ ∖ {0}` with `D(y) = qy·D(qy)`
  (`0 < |q| < 1`) is `c·(q;q)∞(−qy;q)∞(−1/y;q)∞` (`eq_mul_jacobi_of_functionalEq`), via the Laurent
  expansion of `w ↦ D(e^{2πiw})` (`laurentCoeffPunct`, `hasSum_laurentCoeffPunct`), the recursion
  `c_n = qⁿc_{n−1}` and Jacobi's triple product.
- `CircleCountableVanish.lean`: a function holomorphic on `ℂ ∖ C` (`C` countable, closed) vanishing
  on a circle `|z| = R > 0` outside `C` vanishes on `ℂ ∖ C` (`eqOn_zero_of_circle_compl_countable`,
  from `exists_frequently_circle_compl` and the identity theorem).
- `CoshMomentODE.lean`: `coshMoment j t = ∫₀^∞ coshʲs·e^{−t cosh s} ds` (`K₀`, `K₁` for `j = 0, 1`):
  integrability, `d/dt coshMoment j = −coshMoment (j+1)` (`hasDerivAt_coshMoment`), Bessel's equation
  `t(coshMoment 2 − coshMoment 0) = coshMoment 1` (`coshMoment_ode`), `coshMoment_le_exp`; for
  `√y·K₀(αy)` (`sqrtK0`) the second derivative `(α² − 1/(4y²))·√y·K₀(αy)` (`hasDerivAt_sqrtK0D`).
- `MidpointSum.lean`: Euler–Maclaurin to first order: the midpoint rule on `[a, a + 1]`, and
  `Σ_{n<N} F(n + ½) → L − Φ(0) + E` (`Φ' = F → L`, `|F'(y)| ≤ Ae^{−λy}`,
  `|E| ≤ A/(2(1 − e^{−λ}))`), with the product version for `F = log g`.
- `CoshSectorMu.lean`: on the wider double sector `μ|Im z| ≤ |Re z|` (`μ > 0`),
  `|1 + e^z| ≥ c_μ = min(1, 1 − e^{−μπ/2})` and `|1/(2cosh z)| ≤ c_μ⁻¹·e^{−|Re z|}`.
- `LaplaceInvSqrt.lean`: for `A, B > 0`, `∫₀^∞ y^{−3/2}e^{−A/y−By} dy = √(π/A)·e^{−2√(AB)}`
  (`integral_rpow_exp_inv_add`) and integrability (`integrableOn_rpow_exp_inv_add`).
- `CircleTsumBound.lean`: termwise circle integration of a countable sum of functions continuous
  on the circle with a summable uniform bound (`hasSum_circleIntegral_of_bound`, M-test for `∮`).
- `SlitPrimitive.lean`: a primitive on the slit plane of any `f` with `f(z)·z = G(log z)`, `G` entire
  (`exists_slit_primitive`), and the fundamental theorem along any path in the slit plane that is
  continuous and differentiable off a countable set (`integral_slit_eq_prim_sub_of_countable`).
- `TaylorExp.lean`: the formal exponential `fexp F` (`[Xᵏ] = Σ_{j ≤ k} [Xᵏ]F^j/j!`) over a
  `ℂ`-algebra, its compatibility with algebra maps (`map_fexp`), the Taylor series of `e^{Y}` for
  `Y(0) = 0` (`taylorSer_cexp_comp`), and `[xᵏ] f(cx) = cᵏ[xᵏ]f`.
- `FactorThrough.lean`: a holomorphic `F` constant on the fibres of an analytic nonconstant `Z` is
  `E∘Z` with `E` holomorphic on `Z(U)` (`exists_differentiableOn_comp_of_fiber`); `y/D` is holomorphic
  when `D` has only simple zeros and `y` vanishes there (`differentiableOn_div_of_simple_zeros`).
- `LocalDegree.lean`: at a zero of order `≥ 3` every neighbourhood contains three distinct points
  with the same value (`exists_three_points_of_order`).
- `DiscLog.lean`: a zero-free holomorphic function on a disc has a holomorphic logarithm
  (`exists_log_of_ne_zero`, via Morera).
- `PolyGrowth.lean`: an entire `E` with `|E(z)| ≤ C|z|^β` for large `|z|` has `E⁽ⁿ⁾(0) = 0` for
  `n > β` (`iteratedDeriv_eq_zero_of_growth`) and is a polynomial (`exists_polynomial_of_growth`).
- `InvSinhComplex.lean`: the Laurent expansion of `1/sinh u` with remainder for complex `u`:
  `|1/sinh u − Σ_{j<K} B_{2j}(½)4^j/(2j)!·u^{2j−1}| ≤ C_{K,L}|u|^{2K−1}` for `u ≠ 0` with
  `|u| ≤ 1` or `|u| ≤ L|Re u|` (`n63_f_inv_sinh`); complex Taylor bounds for `sinh`
  (`n63_f_sinh_taylor`) and `u/sinh u` (`n63_f_u_div_sinh`).
- `LaplaceAllOrdersData.lean`: inputs for the all-orders Laplace method: Taylor polynomials along
  a direction with Cauchy-bounded coefficients (`n63_g_taylor_dir`, `n63_g_coef_le`), rotation
  invariance of `lao_coeff` (`n63_g_lao_coeff_rotate`), the exponential of an odd power series to
  order `N` with uniform remainder (`n63_g_exp_ampc`).
- `LaplaceAllOrdersGauss.lean`: the coefficients of the all-orders Laplace expansion:
  `lao_coeff N A₂ A B k`, the formal Gaussian expectation
  `[t^k]E[P(αu√t, t)exp(Σ_j A_jα^j t^{j/2−1}u^j)]` (`α² = −1/A₂`) as an explicit finite sum (no
  square roots); complex Gaussian moments; the exact Gaussian integral of the comparison
  polynomial (`lao_integral_gauss`), its truncation (`lao_trunc`); `c₀ = B₀₀` (`lao_coeff_zero`)
  and the closed form of `c₁` (`lao_coeff_one`).
- `LaplaceAllOrders.lean`: Laplace's method with complex `t` to all orders
  (`lao_laplace_all_orders`): under a Taylor bound of order `2N + 1` for the exponent, (L1), a
  global bound and a local amplitude expansion `Σ_{m<N, l<2N} B_{m,l}s^l t^m` with error
  `C(|t| + s²)^N`, `∫ f = (2πt/(−A₂))^{1/2}e^{V₀/t}(Σ_{k<N} c_k t^k + O(|t|^N))` uniformly.
- `LineRotate45.lean`: rotating the integration line `ℝv` (direction angle in `(−45°, 0)`) onto a
  `−45°` line `w₀ + ℝd`, given holomorphy on the region between them and a Gaussian-type bound
  `Ce^{C|w| + μ·Re w·Im w}` there: both line integrals converge and agree (`lr45_rotate`).
- `SinBernoulli.lean`: Bernoulli expansions with remainder:
  `θ/sin θ = Σ_{j<K} B_{2j}(½)(−4)^jθ^{2j}/(2j)! + O(θ^{2K})` on `0 < |θ| ≤ π/2`
  (`sb_theta_div_sin`) and `1/sinh u = Σ_{j<K} B_{2j}(½)4^j u^{2j−1}/(2j)! + O(|u|^{2K−1})` on
  all real `u ≠ 0` (`sb_inv_sinh`), from the generating function of the Bernoulli polynomials.
- `SinhMoment.lean`: the moments `J_m(w) = ∫_{Im σ=½} e^{−iwσ}σ^m/sinh(πσ)` (`n63_f_J`): integrable
  for `|Im w| < π`, `J_m′ = −iJ_{m+1}` (`n63_f_hasDerivAt_J`), `J_0 = 2iL₀`,
  `L₀(w) = −e^w/(1 + e^w)` (`n63_f_J_zero`), `L₀^{(n)} = (−i)^n J_n/(2i)` on the strip
  (`n63_f_iteratedDeriv_L0_eq_J`), `L₀^{(n)}(w) = Σ_{k≥1} k^n(−e^w)^k` for `Re w < 0`
  (`n63_f_iteratedDeriv_L0_eq_T`).
- `ExpSumBound.lean`: `x^A ≤ (1 + ⌈A⌉!)eˣ`, the bound
  `Σ_{n≥0} (n+1)^A e^{−cy(n+1)} ≤ C·y^{−(A+1)}` (`tsum_rpow_mul_exp_le`), and the upper
  incomplete gamma function `upperGamma s u = Γ(s, u)` with `0 ≤ Γ(s, u) ≤ C(1 + u^{s−1})e^{−u}`
  (`upperGamma_le`).
- `BesselKMellin.lean`: `K_ν(x) = ½∫e^{−x cosh u+νu}du` (`besselK`): bounds, holomorphy in `x`, Mellin
  transform `2^{ρ−2}Γ((ρ+ν)/2)Γ((ρ−ν)/2)`.
- `MellinSector.lean`: rotation of Mellin contours, exponential decay of Mellin transforms in
  vertical strips, Gamma bounds, open sectors `sectorSet`.
- `MaassBessel.lean`: coefficient data `MaassCoeffs` and K-Bessel sums `besselSum`; a functional
  equation `φ(1/y) = ±yWφ(y)` makes the Mellin transforms entire and decaying.
- `MaassLFunction.lean`: `φ₀`, `φ₁` of a K-Bessel Fourier series (`maassPhi0`, `maassPhi1`) and their
  Mellin transforms (Dirichlet series times Bessel–Mellin factors).
- `MaassGammaFactors.lean`: the Lewis–Zagier gamma factors (`maassAlpha`, `maassBeta`, …):
  duplication identities, `sin`/`cos` product formulas, decay `e^{−(π/2−1/16)|Im ρ|}`.
- `MaassLineIntegral.lean`: line integrals `∫h(c+iτ)w^{−c−iτ}dτ` (`lineInt`): holomorphy on sectors,
  contour shift, the Cahen–Mellin formula.
- `MaassPeriodMellin.lean`: L-functions `maassL0`, `maassL1` of vectors of Maass forms, their
  functional equations (`MaassFE`), the kernel `maassG` and its decay.
- `MaassPeriod.lean`: period functions of vectors of Maass forms (Lewis–Zagier I §4, vector form):
  `F(z) − z^{−2s}WF(−1/z)` continues to `ℂ∖(−∞,0]` and is `O(|z|^{−C})` on `Re z ≥ 0`, `0 < C < 2 Re s`
  (`maass_period_function`).
- `EulerianSigmoid.lean`: Eulerian-type polynomials `P₀ = X`, `P_{m+1} = X(1 − X)P_m′`
  (`eul_P`); iterated derivatives of `e^{r(w − a)}Q(σ(w))`, `σ = e^w/(1 + e^w)`
  (`eul_iteratedDeriv_exp`, `eul_iteratedDeriv`); `lao_coeff` lies in every `ℚ`-subalgebra of
  `ι → ℂ` containing its data (`eul_lao_coeff_mem`).
- `LeftLimitPrimitive.lean`: limits of primitives towards `Re w → −∞`: if `F′ = g` on a convex
  set `S ⊆ {Re w ≤ −1}` stable under `w ↦ w − u` (`u ≥ 0`), `g` continuous,
  `‖g(w)‖ ≤ K·e^{n·Re w}‖w‖^p`, then `F(w − X) → L` and `‖F(w) − L‖ ≤ K′e^{n·Re w}‖w‖^p` on `S`
  (`exists_left_limit_of_deriv_bound`); a path differentiable off a countable set with derivative
  integrable on `(a, ∞)` converges (`exists_tendsto_of_integrableOn_deriv`).
- `AsymptoticPolyUnique.lean`: a polynomial in `ux` that is `O(x^n)` as `x → 0⁺` has no
  coefficients below `n` (`apu_coeff_zero`); uniqueness of finite asymptotic expansions
  (`apu_coeff_eq`).
- `EulerMaclaurinOffset.lean`: Euler–Maclaurin summation to any order `K` with offset
  `a ∈ [0,1]` for complex functions of a real variable: one interval
  (`norm_eulerMaclaurin_interval_le`, remainder `≤ (M/K!)∫₀¹‖f^{(K)}‖`, `M ≥ |B_K|` on `[0,1]`)
  and on `[0,∞)` (`tendsto_eulerMaclaurin_sum`: `Σ_{n<N} f(n+a) → ∫₀^∞ f −
  Σ_{k=1}^{K} B_k(a)/k!·f^{(k−1)}(0) + ρ`, `‖ρ‖ ≤ (M/K!)·A/u` when `‖f^{(K)}(y)‖ ≤ A·e^{−uy}`).
- `OneAddExpLattice.lean`: `1 + e^ζ` away from the lattice `iπ(2ℤ+1)`: its zeros, values in the
  slit plane, a uniform lower bound for `Re ζ ≤ B` (`exists_pos_le_norm_one_add_exp`, by
  periodicity and compactness), and Cauchy estimates for the derivatives of `e^ζ/(1+e^ζ)`
  (`norm_iteratedDeriv_expRatio_le`).
- `ExpMulTrunc.lean`: `e^{λt}·Σ_{k<N} c_k t^k` equals its truncated Cauchy product
  `Σ_{k<N} (Σ_{i≤k} λ^i/i!·c_{k−i})t^k` up to `O(|t|^N)` for `|t|, |λ| ≤ 1` (`emt_exp_mul`).
- `EulerMaclaurinL1.lean`: `|B_{2k}(x)| ≤ |B_{2k}|` on `[0, 1]`
  (`abs_bernoulliFun_two_mul_le`, from the Fourier series); Euler–Maclaurin on `[0, ∞)` with
  offset `a ∈ [0, 1]` and an `L¹` remainder `‖ρ‖ ≤ (M/K!)·∫₀^∞ ‖f^{(K)}‖` for integrable
  `f^{(K)}` (`tendsto_eulerMaclaurin_sum_L1`).
- `LaplaceLocal.lean`: Laplace's method to all orders for a holomorphic exponent and amplitude
  near a nondegenerate critical point: `f(0) = f′(0) = 0`, `f″(0) = β ≠ 0`, a continuous amplitude
  `A` with `|A(l) − Σ_{k<K} a_k(l)τ^k| ≤ C₀|τ|^K`, the `a_k` holomorphic, and a descent bound
  `Re(f(l)/τ) ≥ κl²/|τ|` on `|l| ≤ δ`: `∫_{−δ}^{δ} A(l)e^{−f(l)/τ}dl = (2πτ/β)^{1/2}(Σ_{j<K} γ_jτ^j
  + O(|τ|^K))` with `γ₀ = a₀(0)` (`laplace_local_all_orders`), reduced to `lao_laplace_all_orders`.
- `GaussSumBound.lean`: `Σ_{n≥0} e^{−εn² + an} ≤ (1 + √(π/ε))·e^{a²/(4ε)}` for `ε > 0`, with
  summability (`tsum_exp_quad_le`; a unimodal sum is at most its maximum plus its integral).
- `QuotientLaw.lean`: if `N = Φ·D` on a connected open `U` with `Φ` holomorphic, and `N`, `D`
  have the same multiplier `m ≠ 0` under a holomorphic self-map `g` of `U`, `D ≢ 0` continuous,
  then `Φ ∘ g = Φ` (`comp_eq_of_quotient_law`).
- `ProperLocalInverse.lean`: a holomorphic `σ` on an open `E` with `σ′ ≠ 0`, mapping `E` properly
  into `ball 0 R` (`E ∩ σ⁻¹(closedBall 0 r)` compact for `r < R`), is a covering map onto the disc,
  so it has a holomorphic section `u` with `σ ∘ u = id` and `u 0 = x₀` for any `x₀ ∈ σ⁻¹(0)`
  (`pli_exists_inverse`); if `E` is preconnected, also `u ∘ σ = id` on `E`
  (`pli_exists_inverse_conn`).
- `EvenSquare.lean`: an even function holomorphic on `|s| < r` is a holomorphic function of `s²`:
  `q ↦ f(q^{1/2})` is holomorphic on `|q| < r²` (`differentiableOn_even_comp_sqrt`; removable
  singularity at `0`).
- `TwoSidedGeom.lean`: `Σ_{n≥0} e^{−a|n − v|} ≤ 2eᵃ/(1 − e^{−a})` for `a > 0`, uniformly in the
  real shift `v` (`tsum_exp_neg_abs_sub_le`).
- `SectorPL.lean`: Phragmén–Lindelöf in a truncated sector `{|ζ| ≥ R₀, 0 ≤ arg ζ ≤ φ₀}`,
  `φ₀ < π/2`: exponential growth and a bound `M` on the arc and the two rays give `|g| ≤ M`
  (`truncSector_bound`); `y^B ≤ M·e^{ηy}` (`rpow_le_mul_exp_eta`).
- `WeightedPolyTail.lean`: polynomials `p = Σ_m c_m(s)tᵐ ∈ ℂ[s][t]` of weighted degree
  `deg c_m ≤ 2m` (`WDeg2`, closed under ring operations), evaluation `ev2 s t`, and the tail bound
  `|p(s, t) − Σ_{m<N} c_m(s)tᵐ| ≤ C·(|t|(1 + |s|)²)^N` (`wdeg2_tail_le`).
- `SignPersist.lean`: if `h` is continuous on `[a, b]`, `h(a) = 0`, has a right derivative
  `d > 0` (`d < 0`) at `a` and no zero on `(a, b]`, then `h > 0` (`h < 0`) on `(a, b]`.
- `StarPrimitive.lean`: holomorphic functions on star-convex or convex open sets have a
  primitive (`exists_primitive_of_starConvex`, `exists_primitive_of_convex`); the fundamental
  theorem along paths differentiable off a countable set, and a length bound for it.
- `GaussHalfSum.lean`: `Σ_{n≥0} e^{−an²} ≤ 1 + ½√(π/a)` for `a > 0`, with convergence
  (`tsum_exp_neg_mul_sq_le_sharp`; the terms `n ≥ 1` against `∫₀^∞ e^{−ax²}`).
- `MaassLDecay.lean`: the L-functions `L₀`, `L₁` of `MaassPeriodMellin` decay like `e^{−β|Im ρ|}`
  in vertical strips for every `β < π/2` (`maassL_decay_angle`).
- `MaassPeriodExpansion.lean`: at `s = 1/2`, the period function on every sector `|arg z| < π` is
  the line integral of `G` (`maass_period_eq_lineInt`); residues of `G` at `−j`
  (`tendsto_maassG_half_res`); the complete expansion `Ψ(z) = Σ_{j<N} R_j z^j + O(|z|^N)` at `0`
  on `|arg z| ≤ π − δ` (`maass_period_expansion`, `maass_period_at_zero`,
  `maass_period_bound_sector`).
- `MaassLValues.lean`: the Dirichlet series `L_ε = 4L*_ε/Γ_ℝ(·+ε)²` (`maassLD`,
  `hasSum_maassLD_zero`, `hasSum_maassLD_one`), `L_ε(−k) = 0` for `k ≡ ε` (`maassLD_neg_self`),
  `R_k = ((2πi)^k/k!)D⁺(−k)` (`maassRes_eq_maassDPlus`); Gamma reflection/duplication at
  half-integers.
- `PeriodRationalLimits.lean`: from `F(z) = Ψ(z) + z⁻¹NF(−1/z)` (`N² = 1`), `F(z + 1) = DF(z)`,
  exponential decay and a limit of `Ψ` at `0`, `F` has limits inside every double cone
  `|Re z − x₀| ≤ K|Im z|` at every rational `x₀` (`ntCone`, `HasNTLimit`, `ntlim_rational`).
- `DiscTaylorBound.lean`: for `F` holomorphic on the unit disc, `|F(s) − F(0)| ≤ B|s|` and, if
  `F′(0) = 0` (e.g. `F` even, `deriv_zero_of_even`), `≤ B|s|²` on `|s| ≤ ρ < 1`; `‖xⁿ − 1‖ ≤
  (1 + ‖x − 1‖)ⁿ − 1`; a positive lower bound for a zero-free continuous function on a compact set.
- `PeriodRationalExpansions.lean`: the same with asymptotic expansions to all orders: if `Ψ` is
  analytic on the positive reals and has expansions at `0` inside the cones, `F` has expansions
  inside every double cone at every rational point (`HasPolyExp`, `NTE`, `ntexp_rational`).
- `FalseThetaDual.lean`: for `‖q‖ < 1`, `z ∈ ℂ`: `Σ(−z)^m q^{m(m+1)/2}/(−q;q)_m =
  1 − zΣ(−1)^j q^{j+1}(−zq;q)_j` (`falseTheta_eq_dual`), via the step `F(z) = 2 − (1+zq)F(zq)`.
- `FalseThetaAnalytic.lean`: Rogers' false theta identity over `ℂ`,
  `Σ(−1)^m q^{m(m+1)/2}/(−q;q)_m = Σ q^{n(3n+1)/2}(1 − q^{2n+1})` (`falseTheta_complex`); uniqueness
  for the step equation (`falseTheta_eq_zero_of_step`).
- `ThetaDerivSin.lean`: the `a`-derivative of the theta transformation in sine form,
  `Σ_{k≥1} k sin(2πka)e^{−βk²} = π/(2β)(π/β)^{1/2}Σ_n (n+a)e^{−π²(n+a)²/β}`
  (`hasSum_nat_mul_sin_exp`).
- `DawsonAux.lean`: Abel-summation bounds for `Σ s_k(k+1)e^{−β(k+1)²}`, and
  `∫₀¹e^{−c(1−u²)}du = ∫₀^∞e^{−c/(1+w²)}(1+w²)^{−3/2}dw` (`integral_exp_one_sub_sq_eq`).
- `PeriodicGaussLimit.lean`: for `σ` periodic with mean zero and `E → 0` in `‖E‖ ≤ 2 Re E`,
  `Σσ_k e^{−E(k+1)²} → −(1/P)Σ_{r<P} rσ_r` (`tendsto_periodic_gauss`).
- `ErfcxDawson.lean`: `erfcx w = (2/√π)∫₀^∞e^{−t²−2wt}dt` over `ℂ` (`erfcx_eq`,
  `continuous_erfcx`, shifted half-line integral `integral_exp_neg_sq_add`), Dawson's function via
  `erfcx` (`dawson_eq_erfcx`), `‖erfcx w − 1/(√π w)‖ ≤ C/‖w‖²` for `Re w ≥ 0` (`norm_erfcx_sub_le`).
- `MaassLValuesFE.lean`: `D⁺(−k) = (−1)^{k+1}(2k!²/(2π)^{2k+2})·W·L_{k+1}(k + 1)` for `k ≥ 0` from
  the functional equation (`maassDPlus_neg_nat`).
- `SumPathFormula.lean`: the classical summation formula with infinite paths:
  `Σ_{j≥1} f(j) = ∫_{Γ(η₀)} f + ∫_{Γ(η₊)} f·e^{2πix}/(1 − e^{2πix}) + ∫_{Γ(−η₋)} f·e^{−2πix}/(1 − e^{−2πix})`
  for `f` holomorphic near `{Re x ≥ ½, |Im x| ≤ η}` with `|f| ≤ C/(1 + |x|²)` (`sumPath_hasSum`);
  `Γ(c)` runs from `½` to `½ + ic` and then to `+∞ + ic`.
- `SeriesExpansion.lean`: expansions with a prescribed formal power series (`HasSerExp`): products
  (Cauchy product), entire functions (Taylor series), `w ↦ −w` (`rescale (−1)`), uniqueness along
  a vertical ray and passage from the ray to a cone (`HasSerExp.of_ray`, `HasSerExp.unique_ray`);
  `taylorSer_comp_neg`.
- `AltRectSum.lean`: alternating sums `Σ(−1)^m g(m)` over a rectangle written as boundary contour
  integrals of `g(s)/sin(πs)` (the contour step of Theorem 175 of v176).
- `LaplaceAllOrdersEval.lean`: evaluating `c_k = lao_coeff N A₂ A B k` for small `k`: the
  weighted sums `lao_wsum n p w c s = Σ_{f : Fin p → Fin n} [Σ w(fᵢ) = s]∏ c(fᵢ)` with their
  recursion (`lao_wsum_succ`, `lao_wsum_succ_le`) and `c_k` as a finite sum over `(m, l, p)` of
  `B_{m,l}/p!·lao_wsum(…)·(2(k + p − m) − 1)!!·(−1/A₂)^{k+p−m}` (`lao_coeff_eq_wsum`).
- `EntireApproxExpansion.lean`: if `‖f(t) − P_J(t)‖ ≤ C_J t^J` on `(0, 1]` for every `J` with
  entire `P_J`, then `f` has an expansion `Σ_{k<J} a_k t^k + O(t^J)` to all orders with coefficients
  independent of `J` (`expansion_of_entire_approx`).
- `SegmentInvExp.lean`: `∫₀¹ (1 − t)^{−1/2}t^{−3/2}e^{−b/t} dt = e^{−b}(π/b)^{1/2}` for
  `Re b > 0` (substitution `t = 1/(1 + s²)` to the complex Gaussian), integrability, the norm of
  the integrand and its integral `e^{−Re b}(π/Re b)^{1/2}`.
- `WronskianDet.lean`: the Wronskian `det(v_i^{(m)})` of `d` holomorphic functions
  (`wronskian`): `W(f·(v∘s)) = f^d·(s′)^{d(d−1)/2}·W(v)∘s` (`wronskian_mul_comp`, via
  `iteratedDeriv_mul_comp`), `W(ρv) = det ρ·W(v)` (`wronskian_linear`), and on a connected open
  set `W ≡ 0` forces linear dependence (`exists_dep_of_wronskian_eq_zero`,
  `exists_wronskian_ne_zero`).
- `TaylorExpPolyRat.lean`: the subring `ratSer c` of series with `[Xᵐ] ∈ cᵐ·ℚ`; it contains the
  Taylor series of `e^{crw}` (`r ∈ ℚ`) and of `P(e^{cw})` for `P ∈ ℤ[X]`; for `P = Σ a·Xᵐ` the
  coefficient `[wᵏ] T(e^{cκw})·T(P(e^{cw})) = cᵏ/k!·Σ a(κ + m)ᵏ`.
- `SectorStripPL.lean`: Phragmén–Lindelöf in a closed sector `{z₀ + re^{iθ} : r ≥ 0, α ≤ θ ≤ β}`
  of any opening `β − α`: growth `A·e^{B·r^c}` with `0 ≤ c < π/(β − α)` and the bound `C` on the two
  rays give `‖f‖ ≤ C` (`sector_phragmen`; Mathlib's strip version for `f(z₀ + e^w)`).
- `QPochhammerUpperLog.lean`: `‖(v; q)_∞‖ ≤ 2e^{1/(1−‖q‖)}·exp(𝖫/8 + (log‖v‖)²/(2𝖫) +
  (½ + log 2/𝖫)·log‖v‖)` for `‖v‖ ≥ 1`, `𝖫 = log(1/‖q‖)` (`norm_qPochhammerInf_le_log`), from the
  same bound for `∏_{j<n}(1 + X·rʲ)` (`prod_one_add_le_log`); for every `v` with `log⁺‖v‖`
  (`norm_qPochhammerInf_le_logPos`).
- `PgramSimplePole.lean`: the residue theorem on a parallelogram for functions with at most
  simple poles, residues given as limits of `(w − p)f(w)` (`pgramInt_eq_sum_residues_of_tendsto`);
  `(z − y)f(z)` has a limit at points of order `≥ −1`; bounds on compacts from local bounds.
- `DecreasingLaplaceMax.lean`: the data of `DecreasingLaplaceSum.lean` from an antiderivative:
  `G(x) = F(x) − F(0)` for `F′ = g` on `x > 0` (`lapG_eq_of_deriv`, `lapG_integrableOn_of_deriv`),
  and `ξ*` with `g(βξ*) = 2aξ*` maximises `Φ` (`lapPhi_le_of_root`).
- `LaurentEvalPochPow.lean`: `LEv` evaluation of `(c·x^a; x^d)_n` and `1/(c·x^a; x^d)_n`
  (`‖c‖ ≤ 1`, `a, d ≥ 1`) at `‖Q‖ < 1`, with the norm sum bounded uniformly in `n` by
  `1/(‖Q‖; ‖Q‖)_∞` (`LEv.qPochhammer_C_pow_le`, `LEv.inv_qPochhammer_C_pow_le`), for termwise
  evaluation of sums `Σ_n σ_n x^{e_n}·(…)_n` with `e_n ≥ n`.
- `BaileyAvgLimit.lean`: Bailey's lemma at `a = q`, `ρ₁ = q`, `ρ₂ = −q` (BLR (2.5)) for averaged
  partial sums: for `0 < ‖q‖ < 1` and `Σ‖α_r‖/‖q‖^r < ∞`, the averages of the `2M`- and `(2M+1)`-term
  partial sums of `Σ(−1)^j(q²;q²)_jβ_j` tend to `((1−q)/2)Σ(−1)^rα_r` (`tendsto_avg`); the finite
  identity (`finite_identity`).
- `BaileyOneLimit.lean`: Bailey's lemma (2.3) for pairs relative to 1: for `α₀ = 0` and
  `Σ‖α_r‖ < ∞`, `Σ_{j≥1}(q²;q²)_{j−1}(−q)^jβ_j = Σ_r(−q)^rα_r/(1−q^{2r})` (`tendsto_one`); the kernel
  of the finite form is a balanced ₃φ₂ summed by q-Pfaff–Saalschütz (`kernel_one`).
- `RemovableQuot.lean`: for holomorphic `g`, `h`, the quotient `g/h` filled in with `g′/h′` at the
  zeros of `h` (`removableQuot`) is holomorphic at every simple zero of `h` where `g` vanishes
  (`analyticAt_removableQuot`); simple zeros are isolated; `g/h` has order `−1` at a simple zero of
  `h` with `g ≠ 0` (`meromorphicOrderAt_div_eq_neg_one`) and order `≥ 0` elsewhere.
- `RealTaylorBound.lean`: Taylor's theorem with a uniform remainder bound over `ℝ`,
  `|F₀(a + s) − Σ_{k<n} F_k(a)s^k/k!| ≤ M|s|^n` for a chain `F_k′ = F_{k+1}` with `|F_n| ≤ M`
  (`real_taylor_abs_le`), and `R ≤ 0` from `R(0) = R′(0) = 0`, `R″ ≤ 0`.
- `QPochhammerSelfLower.lean`: `1 − 2r ≤ (r; r)_n` for `0 ≤ r ≤ 1/2`, hence
  `1 − 2‖q‖ ≤ ‖(q; q)_n‖` for `‖q‖ ≤ 1/2` over any normed field.
- `PochPowerSeries.lean`: `Σ_n (a; q)_n zⁿ = Σ_k (−az)^k q^{k(k−1)/2}/(z; q)_{k+1}` for
  `|q|, |z| < 1` over `ℂ` (`pochPow_hasSum`), with `|(a; q)_n| ≤ e^{|a|/(1−|q|)}` and a lower bound
  for `|(w; q)_n|` on `|w| ≤ r < 1`.
- `PolylineShift.lean`: moving `∫_ℝ f` onto a polygonal path `p₀, …, p_n` with a horizontal ray
  from `−∞` to `p₀` and one from `p_n` to `+∞`, for `f` holomorphic on `{Im w > c}` (`c < 0`) with
  `‖f(w)‖ ≤ Ce^{−κ|Re w|}` far out in the strips between `ℝ` and the two rays
  (`integral_eq_polyline`, which also gives the integrability of the line and of the two rays).
- `LocalTaylorBound.lean`: Taylor's theorem with a local remainder for `Cⁿ` maps `ℝ → E`,
  `‖f(s) − Σ_{k<n} (sᵏ/k!)f⁽ᵏ⁾(0)‖ ≤ C|s|ⁿ` for `|s| ≤ r` (`contDiff_taylor_local`).
- `PolyMulTrunc.lean`: the product of two polynomials of degree `< N` truncated at degree `N`,
  error `≤ (Σ‖p_i‖)(Σ‖q_j‖)‖x‖ᴺ` for `‖x‖ ≤ 1` (`poly_mul_trunc_norm_le`, `polyMulCoeff`).
- `LaplaceMonomial.lean`: the Laplace transform of a monomial with a complex parameter: for
  `Re ξ > 0`, `x^k e^{−ξx}` is integrable on `(0, ∞)` (`integrableOn_pow_mul_cexp_neg_Ioi`) and
  `∫₀^∞ x^k e^{−ξx} dx = k!/ξ^{k+1}` (`integral_pow_mul_cexp_neg_Ioi`).
- `RootOfUnityDilog.lean`: at a primitive `m`-th root of unity `ζ`, `q = ζe^{−t}`:
  `|log|(a; q)_∞| + Re Li₂(a^m)/(m²t)| ≤ (1 + C_m)·log(1/(1 − |a|))`
  (`abs_log_norm_qPochhammerInf_add_li2_le`); `0 ≤ 1/(1 − e^{−x}) − 1/x ≤ 1`
  (`inv_one_sub_exp_neg_sub_inv`).
- `RectIntSides.lean`: boundary integrals over rectangles: `rectInt_const_mul`, `rectInt_finset_sum`
  (under `RectSidesIntegrable`), `norm_rectInt_le_of_bounds` (the norm is at most the sum of the
  integrals of bounds on the four sides), `intervalIntegrable_sides_mul_altKer`, `continuousAt_altKer`.
- `SectorPLExp.lean`: exponential decay `‖f(g + ae^{iα} + ce^{i(α+β)})‖ ≤ C·e^{−κ cos(β/2)(a+c)/2}`
  in a sector of opening `β < π/2` from `‖f‖ ≤ C·e^{−κr}` on its two rays and growth `A·e^{B(1+r)²}`
  (`sector_exp_of_rays`, via `sector_phragmen`); then the two ray integrals agree
  (`ray_rotate_of_rays`); polar form of `ae^{iα} + ce^{i(α+β)}` with `r ≥ (a + c)/2`
  (`sector_coords`).
- `SectorGevreyZero.lean`: Watson's uniqueness: a function holomorphic on a closed sector
  `{0 < |x| ≤ r, α ≤ arg x ≤ β}` of opening `β − α > π` with `|g(x)| ≤ A·K!·(B|x|)ᴷ` for all `K`
  vanishes on the open sector (`eq_zero_of_gevrey_sector`, via optimal truncation
  `le_two_mul_exp_of_forall_factorial` and Phragmén–Lindelöf in strip coordinates); the open
  sector `openSector r α β` is open and preconnected.
- `EulerMaclaurinEntire.lean`: scaled Euler–Maclaurin summation for an entire `f` with
  `|f(z)| ≤ C·e^{−X}` on the discs `|z − X| ≤ 1` (`ExpDecayDisc`): for `K ≥ 1`, `α ∈ [0, 1]`, `h > 0`,
  `Σ_{a≥0} f(h(a + α)) = h⁻¹∫₀^∞ f − Σ_{k<K} B_{k+1}(α)/(k+1)!·hᵏf⁽ᵏ⁾(0) + ρ`, `|ρ| ≤ M_K·C·h^{K−1}`
  (`hasSum_eulerMaclaurin_entire`); Cauchy estimates `norm_iteratedDeriv_le_of_decay`.
- `GaussTaylor.lean`: Taylor coefficients of `e^{cz²}` at `0`: `u⁽²ᵐ⁾(0) = cᵐ(2m)!/m!`,
  `u⁽²ᵐ⁺¹⁾(0) = 0` (`iteratedDeriv_cexp_sq_even`, `iteratedDeriv_cexp_sq_odd`).
- `GaussCotPV.lean`: `sin(nv)cos(v/2) = P_n(v)sin(v/2)`, the kernel `cotK v = 1 + i·cot(v/2)` and its
  Fourier pieces `cotQ` with `∫₀^π cotQ n = ±2π`, the Gaussian `gaussShift β c u = e^{−βu²+icu}` and
  its Poisson coefficients `gaussCoef`.
- `GaussCotPVLimit.lean`: the principal value of `∫ e^{−βu²+icu}(1 + i·cot(u/2)) du` over the sets
  `{u : ∀k, ε ≤ |u−2πk|}` tends to `Σ_n gaussCoef β c n·(±2π)` (`tendsto_integral_gaussShift_cotK`).
- `ErfcxExpansion.lean`: `|e^{−s} − Σ_{m<J}(−s)^m/m!| ≤ s^J/J!`; the asymptotic expansion of `erfcx`
  with explicit remainder for `Re w > 0` (`norm_erfcx_sub_sum_le`); `erfcx` is entire
  (`differentiable_erfcx`).
- `LogCosBound.lean`: `g_c(s) = −½ log(1 − 2c·e^{−s} + e^{−2s})` (`= −log|1 − e^{−s−iΘ}|` for
  `c = cos Θ`): positivity of the argument for `c < 1`, the derivative `X(X − c)/m_c` (`X = e^{−s}`),
  `g_c(s) ≤ g_c(0) + s/2` for `s ≥ 0`, `g_c ≤ −½ log(1 − c²)` for `|c| < 1`; integrated forms
  (`le_of_hasDerivAt_logCosG`, `le_add_mul_of_hasDerivAt_le`).
- `ConvExpReal.lean`: holomorphy of the convolution exponential on an open set that is only
  star-shaped under real factors `s ↦ ts`, `t ∈ [0, 1]` (`IsStarR`,
  `convExp_differentiableOn_of_isStarR`).
- `RealAnalyticExt.lean`: a function real-analytic at every point of `[a, b]` is the restriction
  of a function holomorphic on a convex `δ`-neighbourhood of `[a, b]` (`exists_holo_ext_Icc`,
  local version `exists_local_holo_ext`), and the identity theorem from a real interval
  (`eqOn_of_eq_real`).
- `EntireApproxCoeff.lean`: if `f(t) = Σ_{k<J} a_k t^k + O(t^J)` and `f(t) = P(t) + O(t^J)` on
  `(0, 1]` with `P` entire, then `a_k = P⁽ᵏ⁾(0)/k!` (`expansion_coeff_eq_taylor`); an entire `P` with
  `‖P(t)‖ ≤ C·t^J` on `(0, 1]` has `P⁽ᵏ⁾(0) = 0` for `k < J` (`taylor_coeff_eq_zero_of_bound`);
  `iteratedDeriv_finset_sum`.
- `RootBall.lean`: a root of `f(z) = v` in `|z − c| ≤ r` from `|f(c + r) − f(c)|`, `|v − f(c)|`
  and a bound `M` on `f″` (`exists_root_of_ball`, open mapping theorem; Taylor bound
  `norm_sub_taylor_le`), and `k ≥ 0` on `[a, b]` from `k″ ≤ 0`, `k(a), k(b) ≥ 0`
  (`nonneg_of_concave_ends`).
- `PrimitiveStepSums.lean`: sums over an arithmetic progression against a primitive via the mean
  value theorem (`primStep_ge`, `primStep_le`, `lip_sum_le`, `lip_sum_ge`); midpoint and trapezoid
  rules for concave `g` (`concave_midpoint_sum`, `concave_trap_sum`); `unimodal_sum_le`; facts on
  `log‖1 − we^{−x}‖` for `‖w‖ = 1` (concavity, monotone comparison, Lipschitz bound).
- `DilationVanishZpow.lean`: the same for every `c ∉ q^ℤ` (`0 < ‖q‖ < 1`):
  `eq_zero_of_mul_dilation_eq_of_ne_zpow` (multiplication by `dᵐ` moves `‖c‖` into `(‖q‖, 1]`;
  for `‖c‖ = 1`, `c ≠ 1`, Liouville for the bounded `F`, `eq_zero_of_mul_dilation_eq_of_norm_one`).
- `RecurrenceMaxPrinciple.lean`: a maximum principle for `f(n + 1) + f(n − 1) = (2 + c(n))f(n)`,
  `c ≥ 0`, on `n ∈ ℤ`: a real solution bounded on `ℕ` with `f(n) → 0` as `n → −∞` vanishes
  (`eq_zero_of_two_add_mul`; positive values propagate to `−∞`, since `f(n) > 0`,
  `f(n + 1) > f(n)` would force linear growth).
- `BetaKernel.lean`: the Beta integral
  `∫₀¹ y^{2m}(1 − y²)^i dy = (2m − 1)!!·2^i·i!/(2m + 2i + 1)!!` (`integral_pow_mul_one_sub_sq_pow`),
  and the expansion of `∫₀¹ K(yw, (1 − y²)w²/2) dy` as `w → 0⁺` for `K` holomorphic on a bidisc,
  with the coefficients `[p^a][x^b]K` and the Beta integrals (`betaKernel_expansion`).
- `RectWinding.lean`: winding numbers around `0` of closed curves in `ℂ∖{0}` (`loopWinding`, via
  Mathlib's `AddCircle.windingNumber` of `t ↦ arg γ(t)` in `ℝ/2πℤ`; `loopWinding_eq_of_exp`: the
  change of the imaginary part of a continuous logarithm over `2π`); rectangles `Rect` with a
  boundary loop `Rect.loop` (range = boundary, `Rect.range_loop`); `rectWinding f R`, and
  `rectWinding_of_factor`: if `f = (u − c)ⁿ·g` near the closed rectangle, `g(c) ≠ 0` and `c` is the
  only zero of `f` there, the winding number of `f` along the boundary is `n`.
- `KusminLandau.lean`: exponential sums by summation by parts: for unimodular `z_j` with
  `z_{j+1} = z_j·e(θ_j)`, `‖Σ_{j<n} z_j‖ ≤ 1 + |cot(πθ_{n−1})| + Σ|cot(πθ_{i+1}) − cot(πθ_i)|`
  (`norm_sum_le_kusminLandau`, via `1/(e(θ) − 1) = −1/2 − (i/2)cot(πθ)`); summation by parts
  against `(−1)^j` and real weights; `cot` antitone on each half of `(−π, π) \ {0}`,
  `0 < cot y ≤ 1/y`, `cot y − 1/y` antitone on `(0, π)`; Leibniz with the error `1/(2k + 1)`.
- `SlitContinuation.lean`: continuation from the upper half plane: two functions holomorphic on an
  open `V ⊆ ℂ \ (−∞, 0]` with countable complement that agree on `V ∩ ℍ` off a countable set agree
  on `V`.
- `SlitContinuation2.lean`: continuation from the lower half plane along any open preconnected
  set meeting it (`eqOn_of_preconnected_lower`); a function continuous at `c` that is constant off
  a countable set takes that value at `c` (`eq_of_countable_compl_continuousAt`).
- `LocMerReflect.lean`: `LocMer.reflect`, a locally meromorphic `f` reflected by
  `p ↦ conj (f (v − star p))` is locally meromorphic on the reflected set, with the reflected pole
  sets.
- `CountableEventually.lean`: a function continuous at `c` that equals `b` near `c` off a
  countable set takes the value `b` at `c` (`eq_of_eventually_countable_compl`).
- `StripFourier.lean`: Fourier coefficients of a periodic holomorphic function on a horizontal
  strip are independent of the height (`stripFourierCoeff_eq`), with the expansion
  `hasSum_stripFourier`, a growth bound and uniqueness.
- `PowLogIndep.lean`: a finite sum `Σ β y^a (log y)^m` bounded by `C e^{−δy}` for large `y` has all
  coefficients zero (`powLog_coeff_zero`).
- `LatticeGaussBound.lean`: `Σ_{m∈ℤ} r^{|m|} = (1 + r)/(1 − r)` (`hasSum_int_pow_natAbs`),
  `Σ_{ν : Fin n → α} ∏ᵢ g(νᵢ) = (Σ g)ⁿ` for `g ≥ 0` (`hasSum_pi_prod`), and for `ε > 0`,
  `0 < t ≤ T`: `Σ_{ν∈ℤⁿ} e^{−t·Σᵢ(ενᵢ² − A|νᵢ|)} ≤ C·t^{−n}` (`int_gauss_bound`,
  `lattice_gauss_bound`): theta series over positive cones grow at most like `(Im τ)^{−n}`.
- `BaileyRhoInf.lean`: Bailey's lemma with `ρ₁ → ∞`, `ρ₂ = aq` over `ℂ` for absolutely summable
  `α`: for pairs relative to `q`, `Σ_n (−1)ⁿq^{n(n+1)/2}(q)_nβ_n = (1 − q)Σ_r (−1)^r q^{r(r+1)/2}α_r`
  (`hasSum_q`); for pairs relative to `1` with `α₀ = 0`, `Σ_{n≥1} (−1)ⁿq^{n(n+1)/2}(q)_{n−1}β_n =
  Σ_{r≥1} (−1)^r q^{r(r+1)/2}α_r/(1 − q^r)` (`hasSum_one`); the inner sums are `₁φ₁`.
- `RootPochTwoSided.lean`: at `q = ρξ`, `ξ` a primitive `m`-th root of unity, `Q = ρ^{m²}`:
  `c·(Q; Q)_{⌊N/m⌋} ≤ ‖(q; q)_N‖ ≤ C·(Q; Q)_{⌊N/m⌋}` for `ρ` near `1` (`qPoch_root_two_sided`),
  `‖[A + B; A]_q‖ ≤ K·binom(⌊A/m⌋ + ⌊B/m⌋, ⌊A/m⌋)` (`norm_qChoose_root_le`),
  `0 ≤ [n; k]_Q ≤ binom(n, k)` for `0 ≤ Q ≤ 1` (`qChoose_real_le_choose`), and
  `ρ^{N(N+1)/2}(Q; Q)_ν ≤ (2ν + 1)/4^ν` for `mν ≤ N` (`pow_tri_mul_prod_le`).
- `RootPochLayers.lean`: the layered form of `pow_tri_mul_prod_le`:
  `Π_{l<ν}(1 − x^{2l+2})x^{(2l+1)c_l} ≤ (2ν + 1)Π G_l` for `0 ≤ x ≤ 1` if `(1 − w)w^{c_l} ≤ G_l`
  on `[0, 1]` (`prod_layers_le`); `(1 − w)w^c ≤ 1/4, 27/256, 3125/46656` for `c = 1, 3, 5`.
- `RootQBinomReal.lean`: at `q = ρξ`, `ξ` a primitive `m`-th root of unity: the real form of
  `norm_qChoose_root_le`, `‖[A + B; A]_q‖ ≤ K·[⌊A/m⌋ + ⌊B/m⌋; ⌊A/m⌋]_{ρ^{m²}}` together with
  `‖(q; q)_N‖ ≤ K·(Q; Q)_{⌊N/m⌋}` (`norm_qChoose_root_le_real`); monotonicity of `[n; k]_Q`.
- `QPochDilog.lean`: `Φ(t) = −Σ_{r≥1}(1 − e^{−rt})/r²` (`qdPhi`, `= Li₂(e^{−t}) − π²/6`), its
  monotonicity and bounds `−π²/6 ≤ Φ ≤ 0`, and
  `[a + c; a]_Q ≤ exp((Φ(ε(a + c)) − Φ(εa) − Φ(εc))/ε)`, `ε = −log Q` (`qChoose_le_exp_qdPhi`).
- `QDilogTangent.lean`: `Φ' = log(1 − e^{−t})` (`hasDerivAt_qdPhi`, `qdLog`),
  `(Q; Q)_ν ≤ exp((Φ(εν) − Φ(ε))/ε)` (`qPoch_le_exp_qdPhi`), and the concave function
  `G(a, c) = Φ(u₁(a + c))/u₁ − Φ(u₀a)/u₀ − Φ(u₀c)/u₀` below its tangent planes (`qdG_tangent`).
- `QDilogRate.lean`: for `u₀ ≤ εν ≤ u₁`: `[A + C; A]_Q ≤ exp(νG(A/ν, C/ν))` and the tangent-plane
  bound (`qChoose_le_exp_tangent`); `(Q; Q)_ν ≤ (ν/u₀)e^{1 + u₁/4}e^{νΦ(u₁)/u₁}`
  (`qPoch_le_rate`), `(Q; Q)_ν ≤ (εν)^ν` (`qPoch_le_small`), `[A + C; A]_Q ≤ e^{π²/(6ε)}`
  (`qChoose_le_exp_pi`) and `≤ 2^{A+C}` (`qChoose_le_two_pow`).
- `AltConvexGauss.lean`: an alternating sum of a monotone convex sequence is half its end terms up
  to the last difference (`alt_sum_convex`), monotone convex sequences `X^{E(i)}` and products
  (`convex_seq_pow`, `convex_seq_mul`), and Abelian limits as `ρ → 1⁻` against the weights
  `ρ^{r²} − ρ^{(r+1)²}` (`tendsto_tsum_sq_diff_mul`) with Gaussian error terms
  (`tendsto_tsum_gauss_err`).
- `LatticeExpBound.lean`: `Σ_{ν∈ℤⁿ} e^{−t·Σᵢ|νᵢ|} = ((1 + e^{−t})/(1 − e^{−t}))ⁿ ≤ C·t^{−n}` for
  `0 < t ≤ T` (`lattice_exp_bound`, with `exp_ratio_le`).
- `DawsonExpansion.lean`: Taylor's bound `0 ≤ e^y − Σ_{m<J}y^m/m! ≤ y^Je^y/J!` for `y ≥ 0`
  (`exp_sub_sum_le`); Dawson's function `F(x) = x∫₀¹e^{−x²(1−u²)}du = ∫₀ˣe^{r²−2xr}dr`
  (`dawson_eq_integral`) and its asymptotic expansion for real `x ≥ 1`:
  `|F(x) − Σ_{m<J}(2m)!/(m!2^{2m+1})x^{−2m−1}| ≤ (J + 1)(2J)!x^{−2J−1}` (`abs_dawson_sub_sum_le`).
- `FaddeevConeAngle.lean`: the same on every sector `|arg x| ≤ ε_max < 90°`, written as
  `‖x‖ ≤ κ·Re x`, `2κ‖x‖ ≤ 1`, `κ ≥ 2`: `‖u‖ ≤ 1` or `‖u‖ ≤ 10κ|Re u|` on the line
  (`cone_line_sector`), `|1/sinh u − 1/u| ≤ (2M + 2)|u|/(1 + |u|²)` for `‖u‖ ≤ M|Re u|`, `M ≥ 20`
  (`norm_inv_sinh_sub_inv_le_coneM`), `‖F(x, w) − Λ(w)/(πx)‖ ≤ (10κ + 1)πe^{Re w/2}`
  (`norm_fadInt_sub_fadLi_le_sector`) and `≤ (20κ + 2)π‖x‖e^{Re w/2}/ε` for `|Im w| ≤ π − ε`
  (`norm_fadInt_sub_fadLi_le_small_sector`).
- `LaurentEvalPochInfPow.lean`: `LEv` is closed under finite products (`LEv.finset_prod`), and
  `(c·x^a; x^d)_∞` evaluates to `(c·Q^a; Q^d)_∞` for `‖c‖ ≤ 1`, `‖Q‖ < 1`, `a, d ≥ 1`
  (`LEv.qPochhammerInf_C_pow`, Euler's expansion formally and analytically).
- `QPochhammerInfSplit.lean`: analytic `(a; q)_∞(−a; q)_∞ = (a²; q²)_∞`
  (`qPochhammerInf_mul_neg_an`) and `(a; q)_∞ = (a; q²)_∞(aq; q²)_∞` (`qPochhammerInf_split_an`).
- `SectorOnePlus.lean`: `OnePlusO f`, i.e. `f(t) = 1 + O(|t|)` as `t → 0` in every sector
  `κ|t| ≤ Re t`; closed under products, inverses, powers, quotients, finite products, averages,
  `e^{at}`, `(a(t); q(t))_∞` with `|a|, |q| ≤ e^{−c Re(1/t)}` (`OnePlusO.poch`), and adding
  `c·e^{−A/t}·G(t)` with `G = 1 + O(|t|)` (`OnePlusO.add_exp_small`).
- `AltGaussRate.lean`: `2∑_{j≥0}(−1)^j e^{−x(Aj² + Bj + C)} = 1 + O(|x|)` in every sector
  (`onePlusO_alt_gauss`), via one Euler summation step with third-derivative bounds.
- `SinPiSeven.lean`: `sin(π/7) sin(2π/7) sin(3π/7) = √7/8` (`sin_pi_div_seven_mul`).
- `QPochhammerDissect.lean`: `K`-dissection `(a; q)_∞ = ∏_{j<K}(aq^j; q^K)_∞`
  (`qPochhammerInf_dissect`) and its finite form `(a; q)_{Kn} = ∏_{j<K}(aq^j; q^K)_n`.
- `CuspRate.lean`: `CuspRate f x b`, i.e. `log‖f(t)‖ = x·Re(1/t) + b·log‖t‖ + O(1)` (and `f ≠ 0`)
  as `t → 0` in every sector `κ‖t‖ ≤ Re t`; closed under products, quotients, powers, `n`-th roots
  (`CuspRate.of_pow`), cancellation (`CuspRate.cancel_right`) and `t ↦ λt`; contains constants,
  `1 + O(|t|)` functions, `e^{c/t}`, `t`, `1 − e^{−λt}` and `1 − ζe^{−t}` (`ζ ≠ 1`).
- `AbelExpBound.lean`: `‖e^{−at} − e^{−bt}‖ ≤ (‖t‖/Re t)(e^{−a Re t} − e^{−b Re t})`; Abel
  summation `‖Σ_j χ(j)e^{−f(j)t}‖ ≤ B‖t‖/Re t` for partial sums of `χ` bounded by `B` and `f`
  nondecreasing (`norm_tsum_mul_cexp_le`); antiperiodic `χ(j + m) = −χ(j)` have partial sums
  `≤ 2m` (`norm_sum_range_le_of_antiperiodic`).
- `CuspAsy.lean`: `CuspAsy f K m x`, i.e. `K > 0` and `f(t) = K·(t^{1/2})^m·e^{x/t}(1 + O(|t|))`
  for `Re t > 0` (`OnePlusO`); closed under products, inverses, quotients, powers, positive
  multiples and sums with the same `(m, x)` (`CuspAsy.add`: the constants add, no cancellation).
- `QPochMidDilog.lean`: the uniform midpoint estimate for `q = e^{−t}`, `‖z‖ ≤ 1`:
  `|log‖(ze^{−t/2}; e^{−t})_∞‖ + Re Li₂(z)/t| ≤ 5/4` for all `t > 0`
  (`abs_log_norm_qPochhammerInf_mid_add_li2_le`).
- `HalfStripCauchy.lean`: Cauchy's theorem on a left half-strip: if `f` is holomorphic at every
  point of `Re z ≤ 0`, `a ≤ Im z ≤ b` and `‖f(z)‖ ≤ Me^{−α(Re z)² + β|Re z|}` there (`α > 0`), then
  `∫_{−∞}^0 f(s + ib) ds = ∫_{−∞}^0 f(s + ia) ds + i∫_a^b f(iy) dy` (`halfStrip_cauchy`).
- `QPochEulerMaclaurin.lean`: Euler–Maclaurin for one class of a q-product:
  `(ae^{−cτ}; e^{−τ})_∞ = exp(−Li₂(a)/τ + (½ − c)log(1 − a) + E)`, `|E| ≤ |τ|/(12δ) +
  |τ|/(12κδ²)`, for `|a| ≤ 1`, `0 ≤ c ≤ 1`, `κ|τ| ≤ Re τ` and `|1 − ae^{−yτ}| ≥ δ` on `y ≥ 0`
  (`qPochhammerInf_em`); `Li₂` is holomorphic on `|z| < 1` (`hasDerivAt_li2`), `Li₂(1) = π²/6`
  (`li2_one`) and the distribution relation `Σ_{b<k} Li₂(ηᵇy) = Li₂(y^k)/k` (`sum_li2_root_mul`).
- `QPochRatioNear.lean`: `(e^{−v}q; q)_∞ = (q; q)_∞·e^E`, `|E| ≤ 6√|v|/σ`, for `Re v ≥ 0`,
  `|q| ≤ e^{−σ}` (`qPochhammerInf_ratio_near`).
- `RaySumFormula.lean`: `Σ_{j≥1} F(j) = ∫_{1/2}^∞ F` plus the two kernel rays from `½ ∓ iη` with
  slopes `∓m` and the two kernel segments on `Re z = ½`, for entire `F` with a Gaussian bound
  `C e^{−κ(Re z − ½)²}` on the region between the rays (`hasSum_eq_ray_contour`).
- `LaplaceHalfUnif.lean`: Laplace's method on a half-line with amplitude `e^{ℓs}`, uniformly in
  `|ℓ| ≤ Λ`, `Λ³|t| ≤ 1`: `∫₀^∞ f = e^{V₀/t}(½(π/b)^{1/2} + ℓ/(2b) + (A₃/t)/(2b²)) +
  O((1 + Λ²)|t|^{3/2}|e^{V₀/t}|)`, `b = −B/(2t)` (`laplace_half_unif`); the line version
  (`laplace_line_unif`); half-line Gaussian third moment (`lhu_moment3`); `(C₀ log(1/T))³T ≤ 1`
  for small `T` (`lhu_log_cube`).
- `SqSeriesCasoratian.lean`: `G(y) = Σ yᵐQ^{m²}/(Q⁴; Q⁴)_m` (`sqSeries`, `0 < |Q| < 1`) satisfies
  `G(y) = G(Q⁴y) + yQ·G(Q²y)` (`sqSeries_shift`) and the Casoratian
  `G(y)G(−Q²y) + G(−y)G(Q²y) = 2` (`sqSeries_casoratian`); `conj G(Q; y) = G(Q; conj y)` for real
  `Q`; `‖(q; q)_n‖ ≥ 1 − 2‖q‖` for `‖q‖ ≤ ½`; `Σ sᵐp^{m(m+1)/2}/(p²; p²)_m ≠ 0` for `‖s‖ ≤ 1`,
  `‖p‖ ≤ ¼` (`halfTri_ne_zero`).
- `RogersRamanujanProd.lean`: the Rogers–Ramanujan identities in product form over a complete
  normed field, `(Q; Q⁵)∞(Q⁴; Q⁵)∞ Σ_j Q^{j²}/(Q; Q)_j = 1` and
  `(Q²; Q⁵)∞(Q³; Q⁵)∞ Σ_j Q^{j²+j}/(Q; Q)_j = 1` for `‖Q‖ < 1` (`rr_first_prod`,
  `rr_second_prod`), the formal identities of RogersRamanujan evaluated with `LEv`.
- `SumIntegralVariation.lean`: for `f` with continuous derivative and a step `h > 0`,
  `Σ_{j<k} f((j + 1)h) ≤ (1/h)∫_0^{kh} f + ∫_0^{kh} |f′|` (`sum_le_integral_div_add_variation`).
- `LogQuarterIntegrals.lean`: `∫_0^{π/2} log|1 + re^{iθ}| dθ ≥ r − r³/9` for `0 ≤ r < 1`
  (`integral_log_norm_one_add_exp_ge`, termwise integration and the alternating series of
  `Ti₂`); `∫_{π/2}^{π} log sin = ∫_{π}^{3π/2} log sin = −(π/2) log 2`.
- `JacobiCubeEval.lean`: Jacobi's identity `Σ_n (−1)ⁿ(2n + 1)q^{n(n+1)/2} = (q; q)∞³` over a
  complete normed field (`hasSum_jacobi_cube`, `LEv` transfer), the five-fold dissection
  `(a; q)∞ = Π_{j<5} (aqʲ; q⁵)∞` (`qPochhammerInf_split_five`), and the Rogers–Ramanujan theta
  series `Σ_{n∈ℤ} (−1)ⁿq^{n(5n+1)/2} = (q², q³, q⁵; q⁵)∞`,
  `Σ_{n∈ℤ} (−1)ⁿq^{n(5n+3)/2} = (q, q⁴, q⁵; q⁵)∞` (`hasSum_rr_theta_one`, `hasSum_rr_theta_two`).
- `BaileyRhoQ.lean`: Bailey's lemma with `ρ₁ = q`, `ρ₂ → ∞` over `ℂ` (`0 < ‖q‖ < 1`): for pairs
  relative to `q` with `Σ‖α_r‖‖q‖^{r(r+1)/2} < ∞`, `Σ_n (−1)ⁿq^{n(n+1)/2}(q)_nβ_n =
  (1 − q)Σ_r (−1)^r q^{r(r+1)/2}α_r` (`hasSum_q_q`); for pairs relative to `1` with
  `Σ‖α_r‖‖q‖^{r(r−1)/2} < ∞`, `Σ_n (−1)ⁿq^{n(n−1)/2}(q)_nβ_n = Σ_r (−1)^r q^{r(r−1)/2}(1 − q^r)α_r`
  (`hasSum_one_q`); the inner sums are evaluated by Euler's two expansions.
- `RogersFineZero.lean`: the Rogers–Fine identity at `α = 0` over `ℂ` for all `‖Q‖ < 1`,
  `‖τ‖ < 1`, `β ∉ Q^{−ℕ}`: `Σ τⁿ/(β; Q)_n = Σ βⁿτⁿQ^{n(n−1)}/((β; Q)_n(τ; Q)_{n+1})`
  (`hasSum_rf0`), by iterating the one-step equation (`one_step`, `iterate`).
- `RogersFineInf.lean`: the Rogers–Fine identity in the limit `α → ∞` (`ατ = c`) over `ℂ` for
  `‖Q‖ < 1`, any `c`, `β ∉ Q^{−ℕ}`: `Σ (−c)ⁿQ^{n(n−1)/2}/(β; Q)_n = Σ (−c)ⁿQ^{3n(n−1)/2}
  ∏_{k<n}(β − cQ^{k+1})(1 − cQ^{2n})/(β; Q)_n` (`hasSum_rfInf`), by iterating the one-step
  equation `G(β, c) = 1 − c − c(β − cQ)/(1 − β)·G(βQ, cQ²)`.
- `QPochReverse.lean`: finite-product reversal `(u; Q)_k(Q/u; Q)_∞ = (−u)^k Q^{k(k−1)/2}(Q/(uQ^k); Q)_∞`
  (`qPochhammer_mul_qPochhammerInf_inv`) and `(u; Q)_∞(Q/u; Q)_∞ = (−u)^k Q^{k(k−1)/2}(uQ^k; Q)_∞(Q/(uQ^k); Q)_∞`
  (`qPochhammerInf_reverse`), which moves an argument `|u| > 1` into the unit disc.
- `QuintupleAnalytic.lean`: the **quintuple product identity over `ℂ`** for `0 < ‖q‖ < 1`, `z ≠ 0`:
  `Σ_{n∈ℤ} q^{n(3n+1)/2}(z^{3n} − z^{−3n−1}) = (q, zq, z⁻¹; q)∞(z²q, q/z²; q²)∞`
  (`hasSum_quintuple_an`), by the proof of the formal version (product of two Jacobi triple
  products, coefficients by Euler's pentagonal theorem `hasSum_pent`); integer exponents.
- `PowerSeriesCauchyExp.lean`: Cauchy's coefficient formula on `|q| = e^{−t}`: if
  `f(x) = Σ c_m x^m` for `|x| < 1`, then `c_n = (1/2π)∫_a^{a+2π} f(e^{−(t−iθ)})e^{n(t−iθ)}dθ`
  (`coeff_eq_integral_exp`), with absolute convergence on the circle (`summable_norm_coeff_exp`).
- `SegmentSmooth.lean`: one-sided smoothness of a series of holomorphic functions on a real
  segment `[a, b]`: if `τ n` is bounded by `M n` on discs of radius `ρ n` about `[a, b]` with
  `Σ M n/ρ nᵏ < ∞` for every `k`, then `t ↦ Σ τ n (t)` is `C^∞` on `[a, b]` with the termwise
  derivatives as `iteratedDerivWithin` (`SegmentData.tower`) and Taylor's formula at `a`
  (`SegmentData.taylor`); a tower with quadratic Taylor bounds is a tower of derivatives within
  `[a, b]` (`hasDerivWithinAt_tower`).
- `ConvExpLaplaceInt.lean`: absolute convergence of `∫₀^∞ e^{−ξx}·convExp K (u, x) dx` for
  `Re ξ > 0`, `x ↦ K(u, x)` continuous and bounded (`integrableOn_laplace_convExp`).
- `RamanujanPartialTheta.lean`: Ramanujan's two-parameter partial theta identity over `ℂ` for
  `‖Q‖ < 1`, `a ≠ 0`, `a, b ∉ Q^{−ℕ_{>0}}`: `Σ Qⁿ/((aQ)_n(bQ)_n) = (1 − a⁻¹)Σ (−bQ/a)ⁿQ^{n(n−1)/2}/(bQ)_n
  + Σ (−bQ/a)ⁿQ^{n(n−1)/2}/(a(aQ)_∞(bQ)_∞)` (`hasSum_two`, iterating `b ↦ bQ`), and Andrews'
  identity `Σ Qⁿ/((aQ)_n(Q/a)_n) = (1 − a)Σ (−1)ⁿa^{3n}Q^{n(3n+1)/2}(1 − a²Q^{2n+1})
  + a/((aQ)_∞(Q/a)_∞)·Σ (−1)ⁿa^{2n}Q^{n(n+1)/2}` (`hasSum_andrews`).
- `BesselLaplace.lean`: the Bessel-type integral at large complex argument, for
  `Re ξ ≥ c₀|ξ|`, `k ∈ ℤ`: `∫_{−π}^{π} e^{ξ cos s}e^{iks} ds = (2π/ξ)^{1/2}e^ξ +
  O(|ξ|^{−3/2}|e^ξ|)` (`besselInt_asymp`, by `laplace_amp`), i.e. `I_k(ξ)` to first order.
- `GaussHalfMoment.lean`: Gaussian moments on the half line with a complex parameter
  (`Re b > 0`): `∫₀^∞ t^{2n}e^{−bt²} = (2n − 1)!!/(2b)^n·(π/b)^{1/2}/2` (`ghm_even`),
  `∫₀^∞ t^{2n+1}e^{−bt²} = n!/(2b^{n+1})` (`ghm_odd`), and the Gevrey bounds
  `∫₀^∞ t^{2N}e^{−Xt²} ≤ N!/(X^N√X)`, `∫₁^∞ t^me^{−Xt²} ≤ N!/(X^N√X)` for `m ≤ 2N`.
- `GevreyRadialPrim.lean`: Gevrey-1 expansion of the radial primitive
  `Φ(v) = ∫₀¹ b(tv)e^{−c(tv)²}v dt` between two points `s±` of opposite decay sectors
  (`Re(cs±²) ≥ X`, `|s±| ≤ R/2`, `b` holomorphic with `|b| ≤ M` on `|s| ≤ R`):
  `|Φ(s₊) − Φ(s₋) − q(s₊)Σ_{n<N} b_{2n}(2n − 1)!!/(2c)^n| ≤ 4MR·N!/(X^N√X)` (`grp_main`).
- `GevreyMorse.lean`: uniform Gevrey-1 Laplace expansion at a nondegenerate critical point: for
  `g = z²G(z)`, `G(0) ≠ 0`, there are `δ, r, C` such that every amplitude `a` holomorphic on
  `|z| < r` with `|a| ≤ M_a` has numbers `d_n` with
  `|∫_{−δ}^{δ} a(λω)e^{−g(λω)/τ}ω dλ − ω(πτ/(G(0)ω²))^{1/2}Σ_{n<N} d_nτ^n| ≤ C·M_a·N!/(X^N√X)`,
  `X = κδ²/|τ|`, whenever `Re(g(λω)/τ) ≥ κλ²/|τ|` on `[−δ, δ]` (`gm_main`; Morse coordinate
  `m = z(G/G(0))^{1/2}` with analytic local inverse).
- `BesselLaplace2.lean`: the same integral to second order,
  `(2π/ξ)^{1/2}e^ξ(1 + (1/8 − k²/2)/ξ) + O(|ξ|^{−5/2}|e^ξ|)` (`besselInt_asymp2`, by
  `lao_laplace_all_orders` with `N = 2`), and the bound `(π³/(2 Re ξ))^{1/2}e^{Re ξ}` uniform in the
  amplitude `|g| ≤ 1` (`besselInt_norm_le`).
- `GevreyMorseRadius.lean`: `gm_main` with the extra conclusion `δ < r` (the segment
  `[−δ, δ]·ω` lies in the disc where the amplitudes are given) (`gm_main_rad`).
- `PeriodicGaussExpansion.lean`: for `σ` of period `P` with mean zero, the all-orders expansion
  `Σσ_k e^{−t(k+1)²} = Σ_{j<K}(−1)ʲL(−2j, σ)tʲ/j! + O(t^K)` on `0 < t ≤ 1`
  (`periodic_gauss_expansion`, by `hasSum_eulerMaclaurin_entire` with `f = e^{−z²}` in residue
  classes), `L(−k, σ) = −Pᵏ/(k + 1)Σ_{r<P}σ_r B_{k+1}((r + 1)/P)` (`periodicL`).
- `QPochNegBase.lean`: `(b; −b)_∞(b²; b²)_∞² = (b; b)_∞(b⁴; b⁴)_∞` and
  `(−b; −b)_∞(b; b)_∞(b⁴; b⁴)_∞ = (b²; b²)_∞³` for `‖b‖ < 1` (`qPochhammerInf_neg_base`,
  `qPochhammerInf_neg_neg_base`).
- `PeriodicErfcExpansion.lean`: the same for any entire `f` with `ExpDecayDisc` and odd
  `L`-values zero (`periodic_entire_expansion`; `L(−(2j+1), σ) = 0` for `σ` odd about `P − 1`,
  `periodicL_odd_eq_zero`), applied to `f(z) = e^{z²}erfc(√(2/π)z)` (`erfcGauss`):
  `Σσ_k e^{t(k+1)²}erfc(√(2t/π)(k+1)) = Σ_{j<K}L(−2j, σ)tʲ/j! + O(t^K)`
  (`periodic_erfc_expansion`).
- `PeriodRationalFricke.lean`: the level-2 (Fricke) version: from `G_k(w) = Ψ_k(w) +
  w⁻¹Σ_j N_{kj}G_j(−1/w)` with `G_k(w + √2) = d_kG_k(w)`, decay, `N² = 1` and a sector bound for
  `Ψ`, `G` has limits inside every double cone at every point `√2·x`, `x ∈ ℚ`
  (`ntlim_rational_fricke`); scaling of cone limits (`NTP.comp_mul`), sector bound ⇒ cone limit
  (`hasNTLimit_zero_of_sector`).
- `MaassFPlusDecay.lean`: `|F⁺_k(z)| ≤ Ce^{−2πδ_k Im z}` for `Im z ≥ 1` and the same for `F⁻`
  (`norm_maassFPlus_le_exp`, `norm_maassFMinus_le_exp`).
- `MaassPeriodIntegral.lean`: the period function at `s = 1/2` as an integral along the imaginary
  axis, `Φ_k(w) = (i/π)∫₀^∞ w(t² + w²)^{−3/2}tφ₀_k(t)dt + 2∫₀^∞ (t² + w²)^{−1/2}φ₁_k(t)dt` on
  `Re w > 0` (`maass_period_eq_integral`), via the Mellin convolution theorem (`lineInt_mellin_mul`),
  `∫₀^∞ u^{2a−1}(1 + u²)^{−(a+b)}du = B(a, b)/2` (`integral_Ioi_cpow_one_add_sq`) and holomorphy of
  `∫₀^∞ w^m(t² + w²)^{−a}ψ(t)dt` (`differentiableOn_integral_sq_add_sq`).
- `BinomialRemainder.lean`: the alternating remainder bound
  `|(1 + w)^{−a} − Σ_{k<K}(−1)^k((a)_k/k!)w^k| ≤ ((a)_K/K!)w^K` for `a > 0`, `w ≥ 0`
  (`abs_binRem_le`), with `(1/2)_k/k! = (2k)!/(4^k k!²)` (`binR_half`); `K₀` is real and
  nonnegative on `(0, ∞)` (`besselK_zero_ofReal`) and `∫₀^∞ t^{2k+1}K₀(at)dt = 4^k k!²/a^{2k+2}`
  (`integral_rpow_besselKZero`).
- `BesselKHyperbolic.lean`: `∫₀^∞ v^{−1/2}e^{−v−b²/v} dv = √π·e^{−2b}`, `K₀`, `K₁` as integrals of
  `e^{−v−x²/(4v)}`, `∫₀^∞ K₀(α√(w² + a²)) dw = ∫₀^∞ aK₁(α√(w² + a²))/√(w² + a²) dw = (π/(2α))e^{−αa}`,
  the substitutions `v ↦ c/v`, `v = ceˢ`, `y = √(w² + a²)`, and the one-mode Green's-form integral of
  `√y·K₀(αy)e^{±iαx}` along a vertical ray, `∫_a^∞ besselKMode s α a = −(π/4)(1 + s/α)e^{−αa}`
  (`integral_besselKMode`), with a bound for its absolute value uniform in `α ≥ α₀`.
- `SlitClosedForm.lean`: closed 1-forms `P dx + Q dy` on the upper half-plane slit along
  `{a} × (0, b]`: an explicit primitive (`slitPrim_hasFDerivAt`, limits at the tip and at `i∞`),
  path independence for paths from the tip to `i∞` (`slitDom_path_integral`), and closedness of the
  Lewis–Zagier Green's form of two solutions of `Δ₀f = kf` (`greenForm_closed`,
  `greenForm_slit_path_integral`).
- `PentagonalConjPair.lean`: over `ℂ`, `0 < ‖q‖ < 1`: the q-binomial theorem
  (`hasSum_qbinomial`), the Heine sum `Σ q^k(b)_k(b²q^k)_∞/(q)_k = (b)_∞/(q)_∞·Σ(b)_m b^m`
  (`hasSum_heine`), Andrews' Exercise 10 at `x = qⁿ` (`pcH_eq`), Garvan's conjugate Bailey pair
  `δₙ = qⁿ(q; q)ₙ`, `γₙ = (1 − q)/(q)_∞·Σ_t (−1)^t q^{n+3nt+3t(t−1)/2+4t}(1 + q^{n+1+t})`
  relative to `a = q` (`hasSum_conj`), and Bailey's transform `Σαγ = Σβδ`
  (`hasSum_bailey_transform`).
- `ChiMaster.lean`: for `‖q‖ < 1` and `s ∈ ℕ`, the master identity behind Watson's relations
  for the fifth-order `χ₀`, `χ₁` (`hasSum_chiMaster`):
  `Σ (−1)ᵐq^{m²+2sm}(q; q²)_m = 2Σ q^{2n²+2sn}/(q; q²)_{n+s} − Σ qⁿ/((q; q²)_{n+s}(−q; q)_n)`,
  with `K_r = Σ q^{rn}/(−q; q)_n` (`K_1 = 2 − (q; q²)_∞`, `K_{r+1} = 2 − (1 − q^r)K_r`) and
  `(q^{n+1}; q)_n = (q; q²)_n(−q; q)_n`; an analytic version of `chi_master_identity` of the
  Ramanujan Lost Notebook Lean 4 project (github.com/sneed-and-feed/ramanujan-lost-notebook-lean,
  Apache 2.0).
- `ConeCasoratian.lean`: for `‖t‖ < 1`, `Q = t²`, the Rogers–Ramanujan sum with a Jacobi variable
  `N(u) = Σ Q^{j²}uʲ/(Q; Q)_j` (`rrSq`) and the alternating cone sum
  `s(u) = Σ_{j>m≥0} (−1)^{j+m}uᵐt^{j²+2jm−m²+j−m−1}/(Q; Q)_j` (`coneSum`): the recursions
  `N(u) = N(Qu) + Qu·N(Q²u)` (`rrSq_shift`), `t·s(Q²u) + (1 − Qu)N(Q²u) = N(Qu) + t·s(Qu) +
  tu·s(u)` (`coneSum_shift`), and the Casoratian `N(u)N(Qu) + t[N(u)s(Qu) + uN(Qu)s(u)] =
  (Q; Q)_∞` for every `u` (`rrSq_coneSum_casoratian`; elementary, by Euler's series).
- `RootNear.lean`: a monic `p ∈ ℂ[X]` of degree `n ≥ 1` has a root `r` with
  `|c − r|ⁿ ≤ |p(c)|` for every `c` (`exists_isRoot_norm_sub_pow_le`), so `|p(c)| ≤ δⁿ` puts a
  root within `δ` of `c` (`exists_isRoot_norm_sub_le`): certified enclosures of algebraic numbers.
- `DiscTsumHolo.lean`: a series of functions holomorphic on the unit disc, dominated on each closed
  disc `‖q‖ ≤ ρ < 1` by a summable majorant, is holomorphic on the disc
  (`differentiableOn_tsum_unitDisc`); `‖qⁿ/(q; q)_j‖ ≤ ρⁿ/(ρ; ρ)_∞`
  (`norm_pow_div_qPochhammer_disc_le`); `(−q; q)_∞` is holomorphic and nonzero on the disc.
- `DiscConeSqHolo.lean`: cone series in `h` with denominators `(h²; h²)_j`,
  `Σ_j Σ_{m<j} h^{e(j,m)}/(h²; h²)_j` with `e(j,m) ≥ 2·C(j, 2)`, are holomorphic on the unit disc
  (`differentiableOn_tsum_cone_sq`): series in `Q^{1/2}` over a cone, written in `h = Q^{1/2}`.

### Modular transformations of theta functions (`QSeries/Modular/`)

- `ThetaChar.lean`: the odd theta function `ϑ(z, τ)` (`= −θ₁`) and theta functions with
  characteristics `Θ_{(a,b)}(τ) = e^{πi(ab + a²τ)}ϑ(aτ + b, τ)`; T and S laws, integer shifts
  of `z` and of the characteristic (an explicit phase).
- `ThetaTransform.lean`: the Jacobi-form law of `ϑ` for every `γ ∈ SL₂(ℤ)` with a nowhere-zero
  multiplier `J_γ` (induction over `S`, `T`), and `Θ_{(a,b)}(γτ) = J_γ(τ)Θ_{(a,b)γ}(τ)` without
  phase.
- `ThetaProduct.lean`: Jacobi's triple product for `jacobiTheta₂`; `∂_zϑ(0, τ) = −2πη(τ)³`
  (`thetaD`) and its law `thetaD(γτ) = (cτ + d)J_γ thetaD(τ)`; holomorphy of `Θ`, `thetaD`;
  `Θ_{(a,b)} ≠ 0` on `ℍ` for non-integral real `(a, b)`.
- `ThetaQuotient.lean`: one multiplier for all characteristics in `(1/L)ℤ²` on `Γ(2L²)`;
  quotients `thetaD(Mτ)^k ∏Θᵢ(Mτ)^{eᵢ}` with `Σeᵢ + k = 0` have weight `k` and trivial
  multiplier on `Γ(2ML²)`.
- `ThetaBounds.lean`: `‖(z; q)_∞‖ ≥ e^{−2‖z‖/(1−‖q‖)}` (`‖z‖ ≤ 1/2`); for `Im w ≥ 1` and real
  characteristics, `‖Θ‖ ≤ e⁶`, `‖Θ‖ ≥ L e^{−π Im w/4}` (non-integral), `‖thetaD‖ ≤ 2πe⁶`.
- `ThetaCusp.lean`: Hermite decomposition `diag(B, 1)γ = γ''(a' b'; 0 d')`; moderate growth at
  every cusp of `thetaD Θ₁²/(Θ₂²Θ₃)` at `Bτ`.
- `EtaTransform.lean`: `η(γτ) = κ_γ (cτ + d)^{1/2} η(τ)` with `κ_γ²⁴ = 1` for every
  `γ ∈ SL₂(ℤ)` (from Mathlib's `Δ`); `η = e^{2πiτ/24}(q; q)_∞`, a lower bound for `‖η‖`,
  `thetaD = −2πη³`, and the theta multiplier `J_γ(τ) = ζ_γ (cτ + d)^{1/2}` with `ζ_γ⁸ = 1`.
- `ThetaMixed.lean`: one 8th-root multiplier for all `Θ_{(r/L,s/L)}(Mτ)` on `Γ(2ML²)`, the law of
  `η²`, bounds for `Θ` at scaled arguments and for `‖η(γτ)²‖`; a function multiplied by roots of
  unity of bounded order under a finite-index subgroup is invariant under a smaller finite-index
  subgroup (`exists_finiteIndex_invariant`).
- `ThetaGauss.lean`: quadratic Gauss sums `g(a, c) = Σ_{r<c} e^{πiar²/c}` (multiplicativity,
  periodicity, the quadratic-character twist at odd primes) and the transformation
  `θ((aτ+b)/(cτ+d)) = (−i(cτ+d)/c)^{1/2} g(a, c) θ(τ)` by Poisson summation in residue classes; the
  multipliers of `Θ_{(r/L,s/L)}(Mγτ)` on `Γ(8ML²)` as Gauss sums.
- `ThetaCongruence.lean`: weight-0 quotients `Θ(M₁τ)Θ(M₂τ)/(Θ(M₃τ)Θ(M₄τ))` are invariant under a
  principal congruence subgroup (Dirichlet's theorem and the twisted Gauss sums);
  `η(τ) = −iΘ_{(−2/3,0)}(3τ)`.
- `Valence.lean`: the valence bound on `Γ(N)` (`N ≥ 3`): `2N·ord_∞ f ≤ ⌊km/12⌋` with
  `m = [SL₂(ℤ) : Γ(N)] ≤ N³`, by the norm to level one and Mathlib's Sturm bound; a form whose
  `q_N`-expansion vanishes below `B` with `kN³ < 24B` is zero (`eq_zero_of_qExpansion_coeff'`).
- `ThetaResidue.lean`: residue-class theta series `Σ_{M≡ν (K)} e^{πiM²σ/K}` and their
  transformation through a Gauss sum (`thetaRes_moebius`); `g(1, 2A) = (1 + i)√A`.
- `ThetaPairForm.lean`: Schoeneberg's theorem for products of two unary theta series: weight-1
  forms on `Γ(N)` with trivial multiplier (`thetaPair_Gamma`), packaged as `ModularForm (Gamma N) 1`.
- `ValenceIndex.lean`: `−1 ∉ Γ(N)` and `[SL₂(ℤ) : Γ(N)] = 2μ` for `N ≥ 3`; the valence bound
  `ord_∞ f ≤ kμ/(12N)`; the index via unimodular rows mod `N`.
- `Index840.lean`: the index of `Γ(840)` (kernel count of unimodular rows); a weight-1 form on
  `Γ(840)` whose `q₈₄₀`-coefficients vanish below `840·18433` is zero.
- `ThetaCount.lean`, `ThetaKron.lean`: sums of products of unary theta series as lattice-point
  counts, and the kernel-checked comparison of counts by Kronecker substitution (`kron_sound`,
  `counts_eq_of_kron`): equal counts below the valence bound give equal forms.
- `CycloCheck.lean`: kernel-checked identities in ℤ[ζ₁₄₀] through integer polynomial arithmetic
  modulo Φ₁₄₀ (`cyPev_phi140`), with 2cos(πn/70) and √5 written in powers of ζ₁₄₀.
- `ThetaSign.lean`: the signed theta series Σ(−1)^s e^{πiz(Ns+a)²/(2N)}, its S-transformation
  (Poisson summation), the cosine form, and η(−1/t) = (−it)^{1/2}η(t).
- `OddCuspDescent.lean`: vector-valued laws at the cusps `h/m` with odd `m` (the `Γ₀(2)`-orbit
  of `0`): a pair `(V, U)` with `V(x + 1) = μΔV(x)`, `U(y + 2) = μΞU(y)`,
  `V(x) = σ𝒮U(−1/x)` (`OddCuspData`, unitary `𝒮`, `Δ`, `Ξ`, weight exponent `e`) satisfies
  `V(x) = λ·M·U(−(cx + d)/(mx − h))` with `|λ|²(2|mx − h|)^e = 1`, `md + hc = 1`, `c` even,
  and one unitary `M` for all pairs with the same matrices (`exists_cuspLaw`, Euclidean
  descent), for every such `(c, d)` (`exists_cuspLaw_of_det`); `M` is the word in `𝒮`, `Δ⁻¹` of
  a word in `S`, `T` for `±(−h, −d; m, −c)` (`CuspWord`, `CuspWord.mem_closure`); the dual law
  for `U` (`cuspLaw_dual`); unitary `2 × 2` matrices with a zero entry.
- `RogersRamanujanTheta.lean`: `G(q) = q^{1/60}ϑ_{10,1}/η`, `H(q) = q^{−11/60}ϑ_{10,3}/η`
  (signed theta series over `η`, from Euler's pentagonal number theorem and the
  Rogers–Ramanujan identities); `rrG = q^{−1/60}G`, `rrH = q^{11/60}H` and their laws under
  `x ↦ x + 1`, `x ↦ −1/x`.
- `RogersRamanujanCusp.lean`: `|rrG(y)| ≥ L·e^{π Im y/30}` and `|rrH(y)| ≤ e⁸` for `Im y ≥ 1`;
  at a cusp `H/m` with `5 ∣ m`: `rrG` is bounded on the vertical line if `H ≡ ±2 (mod 5)`, `rrH`
  if `H ≡ ±1 (mod 5)` (`norm_rrG_cusp_le`, `norm_rrH_cusp_le`, through the transformation of
  theta functions with characteristics and of `η`).
- `RogersRamanujanVector.lean`: the `S`-matrix `(2/√5)(cos(π/10), cos(3π/10); cos(3π/10),
  −cos(π/10))` and `T`-matrix of `(rrH, −rrG)` as unitary matrices (`rrS`, `rrT`,
  `oddCuspData_rrVec`); the shape of the matrix `M` of `exists_cuspLaw` at `5 ∣ m`
  (`rr_cusp_shape`: an entry vanishes according to `h mod 5`); `θ₄`, `θ₂` (`th4`, `th2`) with
  their `S`-laws, `q`-series and the product `ψ(q) = (q²; q²)_∞/(q; q²)_∞` (`ramPsi`); the
  `S`-law `trB(x) = (−2ix)^{−1/2}·𝒮·trD(−1/x)` of the vectors of products of `θ₂`, `θ₄` with the
  Rogers–Ramanujan functions (`trB_S`).
- `RogersRamanujanRep.lean`: the Rogers–Ramanujan representation
  `rrRho : SL(2, ℤ) →* unitaryGroup (Fin 2) ℂ`: `ϱ(γ)` is the matrix with
  `(g(γz), h(γz)) = ϱ(γ)(g(z), h(z))` for `g = rrG`, `h = rrH` (`rrW_smul`; it exists by the two
  laws and is unique because `g`, `h` are linearly independent, `rr_linearIndependent`);
  `ϱ(S) = 𝒮`, `ϱ(T) = diag(e(−1/60), e(11/60))`, `ϱ(−γ) = ϱ(γ)`, uniqueness of the homomorphism
  (`rrRho_unique`), `𝒮² = (𝒮ϱ(T))³ = 1`.
- `IcosahedralWord.lean`: a normal form for homomorphisms `φ : SL₂(ℤ) → P` whose values
  `s = φ(S)`, `t = φ(T)` satisfy `s² = t⁵ = (st)³ = 1` and `st²s = t²set²` for an involution `e`
  with `es = se`, `tet = e` (`IcoRel`): `φ(γ) = t^{ab}e^{ε(d)}` for `5 ∣ c` and
  `t^{a/c}se^{ε(c)}t^{d/c}` for `5 ∤ c` (`IcoRel.map_eq_eval`), so `φ` factors through
  `PSL₂(𝔽₅)`; the Bruhat normal form is carried along a word in `S`, `T` (the two step tables
  are checked by `decide`), no presentation of `SL₂(𝔽₅)` is used.
- `RogersRamanujanMod5.lean`: modulo scalars `𝒮`, `ϱ(T)`, `E = (0, 1; −1, 0)` satisfy `IcoRel`
  (`rrIcoRel`; the relation `𝒮ϱ(T)²𝒮 = λϱ(T)²𝒮Eϱ(T)²` is `rr_r4`); hence `ϱ(γ) = u·N(γ)` with
  the normal form `N(γ)` (`rrRho_eq_smul_eval`), `ϱ(γ) = u·ϱ(γ')` for `γ ≡ ±γ' (mod 5)`
  (`rrRho_congr`), and the entries: `ϱ(γ)` is diagonal or antidiagonal for `5 ∣ c` (`d ≡ ±1`,
  `±2`) and has the absolute values `(2/√5)sin(2π/5)`, `(2/√5)sin(π/5)` of the entries of `𝒮`
  for `c ≡ ±1`, exchanged for `c ≡ ±2 (mod 5)` (`rrRho_entries`); `ϱ(Tⁿ)` (`rrRho_T_zpow`);
  the matrices of the words of `OddCuspDescent.lean` for `rrS`, `rrT` are `u·ϱ(γ)`
  (`rrRho_of_mem_closure`).
- `RogersSlater.lean`: six series of Rogers for `G`, `H` (analytic, `‖q‖ < 1`):
  `(−q²; q²)_∞Σq^{n²}/(q⁴; q⁴)_n = G(q)`, `(−q²; q²)_∞Σq^{n²+2n}/(q⁴; q⁴)_n = H(q)`,
  `(q; q²)_∞Σq^{m²}/(q; q)_{2m} = G(q⁴)`, `(q; q²)_∞Σq^{m²+2m}/(q; q)_{2m+1} = H(q⁴)`,
  `(q; q²)_∞Σq^{m²+m}/(q; q)_{2m} = G(−q)`, `(q; q²)_∞Σq^{m²+m}/(q; q)_{2m+1} = H(−q)`
  (`rogers_sum_*`), all from one Euler rearrangement (`hasSum_euler_antidiagonal`) and the
  Rogers–Szegő evaluations of `Identities/RogersSzegoEval.lean`.
- `RogersRamanujanHalf.lean`: `rrG`, `rrH` at `4x` in terms of `−1/(4x)` (`rrG_four_mul`,
  `rrH_four_mul`) and at `x + ½` in terms of `−1/(4x) + ½` (`rrG_add_half`, `rrH_add_half`:
  `g(x + ½) = B·g(σ + ½) + A·e^{−πi/5}·h(σ + ½)`, `h(x + ½) = A·e^{πi/5}·g(σ + ½) − B·h(σ + ½)`),
  the matrix product `T𝒮T²𝒮` being evaluated in `ℚ(e^{πi/10})`.
- `EtaDual.lean`: for `Im x > 0`, `q = e(x)`, `q̃ = e(−1/x)`, `p = e(−1/(2x))`:
  `q̃^{1/24}(q̃; q̃)_∞ = (−ix)^{1/2}q^{1/24}(q; q)_∞` (`qPochhammerInf_self_dual`) and
  `(−q; q)_∞ = 2^{−1/2}q^{−1/24}p^{−1/24}(p; p²)_∞` (`qPochhammerInf_neg_self_dual`), from
  `η(−1/x) = (−ix)^{1/2}η(x)` at `x` and at `2x`.
- `ThetaOddChar.lean`: unary theta series of weight 3/2. `thetaResDeriv M a z = Σ_k (Mk +
  a)e^{πi(Mk+a)²z/M}` with its vector `S`-law `thetaResDeriv_S` (from Mathlib's
  `jacobiTheta₂'_functional_equation`); `oddCharTheta M c z = F_c(z) = Σ_{n≥1} n·c(n)e^{πin²z/M}`
  and `oddCharHat M c = ĉ` for an odd `M`-periodic `c`, with `F_c = ½Σ_a c(a)D_{M,a}`
  (`oddCharTheta_eq_sum`), the sine form of `ĉ` (`oddCharHat_eq_sin`), the `S`-law `F_ĉ(−1/z) =
  (−iz)^{3/2}F_c(z)` (`oddCharTheta_S`, `oddCharTheta_S_inv`) and the bound `|F_c(w)| ≤ C·e^{−π Im
  w/M}` for `Im w ≥ Y` (`oddCharTheta_norm_le`); also `tsum_int_residue` (a sum over `ℤ` by residue
  classes), `tsum_sign_thetaResDeriv`, and `sin(kπ/6)`, `sin(kπ/5)` for integer `k`
  (`sin_int_mul_pi_div_six`, `sin_int_mul_pi_div_five`).
- `Weber.lean`: Weber's functions `𝔣 = r^{−1/24}(−r; r²)_∞`, `𝔣₁ = r^{−1/24}(r; r²)_∞`, `𝔣₂ =
  √2·r^{1/12}(−r²; r²)_∞`, `r = e^{πiu}` (`weberF`, `weberF1`, `weberF2`); the η-quotients `𝔣 =
  e^{−πi/24}η((u+1)/2)/η(u)`, `𝔣₁ = η(u/2)/η(u)`, `𝔣₂ = √2·η(2u)/η(u)`; `𝔣𝔣₁𝔣₂ = √2`, `𝔣⁸ = 𝔣₁⁸ +
  𝔣₂⁸`, `(𝔣₁⁸ − 𝔣₂⁸)² = 𝔣¹⁶ − 64/𝔣⁸`; `θ₃ = η𝔣²`; the laws under `u → u + 1` (`𝔣 → e^{−πi/24}𝔣₁`,
  `𝔣₁ → e^{−πi/24}𝔣`, `𝔣₂ → e^{πi/12}𝔣₂`, `η → e^{πi/12}η`) and `u → −1/u` (`𝔣 → 𝔣`, `𝔣₁ ↔ 𝔣₂`); at
  the cusp `1`, `u = 1 − 1/w`: `𝔣(u) = e^{−πi/24}𝔣₂(w)`, `𝔣₁(u) = e^{−πi/24}𝔣(w)`, `𝔣₂(u) =
  e^{πi/12}𝔣₁(w)`, `η(u) = e^{πi/12}(−iw)^{1/2}η(w)`.
- `QSeriesBounds.lean`: `qser a τ = Σ a(n)e^{2πiτn}` for polynomially bounded `a` (`PolyBdC`):
  summability, holomorphy on `ℍ`, polynomial growth `K(1 + Im τ^{−A})`, decay `O(e^{−2πB Im τ})`
  if `a(n) = 0` for `n < B`, uniqueness of coefficients (`qser_eq_zero`), periodicity.
- `ProjValence.lean`: the projective valence bound: a holomorphic `f` on `ℍ` with
  `f(γτ) = C_γ(cτ + d)^k f(τ)` on `Γ(N)`, `N ≥ 3`, polynomial growth and
  `f = O(e^{−2πB Im τ})` at `i∞` with `k·#unimodRows(N) < 24B` vanishes
  (`eq_zero_of_projInvariant`, index form `eq_zero_of_projInvariant_index`).
- `GaussSquare.lean`: `g(a, 4B) = 2g(a, B)`, `g(a, A)² = iAχ₋₄(a)` (Dirichlet + quadratic Gauss
  sums), `|g(a, A)|² = A`, `moebGauss N a C = g(aN, C)`.
- `ThetaResUnit.lean`: the law of `θ_{K,ν}` for any `a` prime to `K`: the class `ν` moves to `aν`
  (`thetaRes_moebius_unit`).
- `ProjValenceSet.lean`: the same with any finite set `S` of matrices, pairwise inequivalent mod
  `Γ(N)`, on which `f` is projectively invariant: `k·[SL₂(ℤ) : Γ(N)] < 12|S|B`
  (`eq_zero_of_projInvariant_set`, rows form); `#unimodRows(40) = 1152`.
- `OddCharCusp.lean`: twists of `oddCharTheta` by `e^{πin²w/M}` (`oddCharTheta_add`), and the
  cusp bound `oddCharTheta_cusp_le`: `|F_c(z)| ≤ C|z|^{−3/2}e^{−π Im(−1/z)/M}` in sectors.
- `EichlerPeriod.lean`: Eichler and period integrals of a weight-`3/2` theta vector `h` with
  `h(−1/w) = −(−iw)^{3/2}ρh(w)` and decay at `i∞` (`EichlerHyp`): the laws
  `G(u) = c(u)ρG(−1/u) + N(u)` below the axis (`eichler_below`, uniqueness `eichler_unique` for
  `ρ² = 1`) and `R(u) = c(u)ρR(−1/u) + N(u)` above it (`eichler_above`); the lower-limit
  derivative `hasDerivAt_eichlerQ`; `c(u)c(−1/u) = −1` (`eichlerC_mul_neg_inv`).
- `ThetaEichler.lean`: holomorphy of `Σ n·a(n)e^{πin²z/M}` (`differentiableOn_theta`) and the
  termwise Eichler integral `integral_theta_vert` (from `−τ`, `Im τ < 0`, it is
  `e^{πi/4}√M·Σ a(n)e^{−πin²τ/M}`).
- `ProjLevelOne.lean`: projective invariance under `S`, `T` extends to `SL(2, ℤ)`
  (`projInv_SL2Z_of_generators`); a holomorphic projectively invariant `F` of weight `w` with
  `F = O(e^{−2πB·Im τ})` and `w < 12B` is `0` (`eq_zero_of_projInv_levelOne`).
- `MordellPeriod.lean`: `ϑ_c(z) = Σ_{n≥0}(−1)ⁿ(n+½)cos(2πc(n+½))e^{πi(n+½)²z}` (`mordellTheta`), its
  transformation on the imaginary axis (`hasSum_mordellDual`), the Mordell integral as a period
  integral `∫_ℝ e^{πiσw²}cosh(2πcw)/cosh(πw)dw = 2e^{−πi/4}∫₀^{i∞}ϑ_c(z)(z+σ)^{−1/2}dz` for
  `Im σ > 0`, `|c| < ½` (`mordell_eq_period`), the version for `L_a(α)` (`mordellInt_eq_period`) and
  the Gaussian `∫_ℝe^{πiζw²} = e^{πi/4}ζ^{−1/2}` (`integral_cexp_pi_I_mul_sq`).
- `ThetaGroupDomain.lean`: the theta group `Γ_θ = ⟨S, T²⟩` (`thetaGroup`); invariance under `S`, `T²`
  gives `Γ_θ`-invariance (`thetaGroup_smul_invariant`); every point of `ℍ` is equivalent to one with
  `|Re u| ≤ 1`, `|u| ≥ 1` (`exists_smul_mem_thetaDomain`).
- `HauptmodulCount.lean`: degree one without a valence formula: a proper nonconstant holomorphic
  `Z` on `ℍ` invariant under `G ⊆ SL(2,ℤ)` takes every `c ≠ 0` (`surjective_of_proper`) and has
  `G`-orbits as fibres near `0` (`fiber_eq_orbit_of_proper`); zeros of holomorphic functions on `ℍ`
  are countable (`countable_zeros_upper`).
- `WeberHauptmodul.lean`: `Z = 𝔣⁻²⁴ = r/(−r;r²)²⁴∞` (`weberZ`) is a Hauptmodul for `Γ_θ`: `𝔣(i)²⁴ = 64`,
  `𝔣(1−1/w)²⁴ = −𝔣₂(w)²⁴`, fibres are orbits (`weberZ_fiber`), image `ℂ∖{0}`, and a holomorphic
  `Γ_θ`-invariant `F` is `E(Z)` with `E` entire if `F` is a power series in `r`
  (`exists_entire_comp_weberZ`).
- `WeberEllipticZero.lean`: `𝔣²⁴ − 64 = 𝔣⁸(𝔣₁⁸ − 𝔣₂⁸)²`; the zeros of `𝔣₁⁸ − 𝔣₂⁸` in `ℍ` are exactly
  `Γ_θ·i`, simple (`weberF1_sub_weberF2_eq_zero_iff`, `deriv_weberF1_sub_weberF2_ne_zero`).
- `WeberPow.lean`: real powers `𝔣^a` (`weberFpow`, branch `1` at `R = 0`): `|𝔣^a| = |𝔣|^a`,
  `𝔣^a(−1/u) = 𝔣^a(u)`, `|𝔣^a(1−1/w)| = |𝔣₂(w)|^a`, holomorphic and zero-free.
- `Gamma0TwoPresentation.lean`: relations of `Γ₀(2)` in `T` and `E₂ = (1 −1; 2 −1)`: a hom from
  `FreeGroup Bool` with `e⁴ = 1` and `e²t = te²` kills every word whose matrix is `1`
  (`gamma0Two_eq_one_of_rel`; ping-pong for `ℤ ∗ ℤ/2` on `ℍ` plus the central extension by
  `e² = −1`), so a map defined on words depends only on the matrix (`gamma0Two_eq_of_gen_eq`).
- `ValenceSubgroup.lean`: the valence bound for functions projectively invariant under any
  subgroup `Γ(N) ≤ G` (`N ≥ 3`): `k·[SL₂(ℤ) : G] < 12B` forces `f = 0`
  (`eq_zero_of_projInvariant_subgroup`; `Γ₀(N)` versions `eq_zero_of_projInvariant_Gamma0_index`,
  `eq_zero_of_projInvariant_Gamma0`); `[SL₂(ℤ) : Γ₀(N)]·φ(N) ≤ #unimodRows N`, hence
  `[SL₂(ℤ) : Γ₀(N)] ≤ 144, 288, 576, 2880` for `N = 80, 160, 240, 1200` (kernel counts).
- `RogersRamanujanWronskian.lean`: the Wronskian of the Rogers–Ramanujan functions,
  `𝔤·𝔥′ − 𝔥·𝔤′ = (2πi/5)·η⁴` (`rr_wronskian`, i.e. `𝔤D𝔥 − 𝔥D𝔤 = η⁴/5`), via invariance of
  `W/η⁴` under `T` and `S` and the expansion at `q = 0`; holomorphy of `rrSer a q =
  Σ q^{j²+aj}/(q;q)_j` on the unit disc and the derivatives of `rrG`, `rrH`.
- `E2Transform.lean`: `E₂` as a function on `ℂ` (`e2C`), with `E₂(−1/z) = z²E₂(z) + 6z/(πi)` and
  `E₂(z + 1) = E₂(z)` (from Mathlib's `EisensteinSeries.E2`).
- `EichlerCont.lean`: continuation of the period integral `N(u) = ∫₀^{ω∞} h(w)(w+u)^{−1/2}dw`
  to the cut plane: the ray may be turned (`eichlerN_ray_eq`), the continuation `eichlerP`
  (holomorphic on `slitPlane`, `differentiableOn_eichlerP`) and its uniqueness (`eqOn_eichlerP`);
  at a real cusp where `h` is sector-bounded the vertical limit `tendsto_eichlerQ_vert` and the
  horizontal estimate `norm_eichlerQ_sub_le`; `oddCharTheta_bdd_sector`.
- `EichlerCusp.lean`: the period relation `Q(x₀, u) = c(u)ρQ(−1/x₀, −1/u) + N(u)` from a real
  cusp `x₀ ≠ 0` where `h` is sector-bounded (`eichler_above_cusp`), `c(u)c(−1/u) = 1` above the
  axis (`eichlerC_mul_neg_inv_up`) and `N(u) = −c(u)ρN(−1/u)` for `ρ² = 1` (`eichlerN_above_law`).
- `ResidueProjection.lean`: projection of a q-series onto residue classes of the exponent:
  orthogonality of roots of unity (`sum_range_cexp_int_mul`), `projCoef M S j = (1/M)Σ_{s∈S}
  e(−sj/M)` with `Σ_{j<M} projCoef M S j·e(nj/M) = [n mod M ∈ S]` (`sum_projCoef_mul_cexp`), and
  `Σ_{j<M} projCoef M S j·qser a (τ + j/M) = qser (residueProj M S a) τ` (`qser_residueProj`).
- `Gamma0TwoVanish.lean`: a holomorphic `G` on `ℍ` of even weight `k` for `τ ↦ τ + 1` and
  `τ ↦ τ/(1 − 2τ)`, `O(e^{−2πB·Im τ})` at `∞` and with `τ^{−k}G(−1/τ)` bounded at `∞`, vanishes if
  `3k < 12B` (`eq_zero_of_gamma0Two`; the product over `Γ₀(2)\SL₂(ℤ)` is of level one).
- `RogersRamanujanEisenstein.lean`: `E = (5/2πi)·R′/R` for the Rogers–Ramanujan ratio
  `R = ϑ_{10,3}/ϑ_{10,1}` (`rrEis`): `q`-expansion `1 − 5Σ σ₁^{χ₅}(N)q^N` (`rrEis_hasSum`, triple
  products and Lambert series mod 5) and the law `E(γτ) = (d/5)(cτ + d)²E(τ)` on `Γ₀(5)`
  (`rrEis_moebius`); `PolyBdC.add`, `PolyBdC.const_mul`.
- `ValenceFourHundred.lean`: `[SL₂(ℤ) : Γ₀(400)] ≤ 720` (`index_Gamma0_fourHundred_le`, kernel
  count of unimodular rows).
- `ValenceThreeTwenty.lean`: `[SL₂(ℤ) : Γ₀(320)] ≤ 576` (`index_Gamma0_threeTwenty_le`, kernel
  count of unimodular rows).
- `EichlerJoint.lean`: joint (complex) differentiability of `(a, u) ↦ Q(a, u)` from a jointly
  continuous `∂_a Q` and `∂_u Q` at one point (`hasFDerivAt_uncurry_of_hasDerivAt_fst`, via
  `Q(a, u) = Q(a₀, u) + (a − a₀)∫₀¹ ∂_aQ(a₀ + t(a − a₀), u) dt`); `u ↦ eichlerQ h k a u`
  holomorphic; the real derivative of `R(u) = eichlerQ h k (−ū) u` with Wirtinger derivative
  `∂R/∂ū = k(2i·Im u)^{−1/2}h(−ū)` (`hasFDerivAt_eichlerQ_conj_real`).
- `NormValence.lean`: the valence bound in real weight: `W = e^{2πiΛτ}·h(q)` with
  `|W(−1/τ)| = |τ|^K·|W(τ)|` and `Λ > K/12` vanishes (`eq_zero_of_norm_neg_inv`,
  `le_of_norm_neg_inv`); maximum principle for `|W|/|η|^{2K}` on the fundamental domain.
- `WronskianBound.lean`: the Wronskian bound: independent `v_j = e^{2πiλ_jτ}·h_j(q)` with
  `v(−1/τ) = (−iτ)^k·ρ·v(τ)` have `Σλ_j ≤ d(k + d − 1)/12` (`wronskian_bound`).
- `SL2Presentation.lean`: words in `S^{±1}, T^{±1}` and the elementary moves `TT⁻¹, T⁻¹T, SS⁻¹,
  S⁻¹S, S⁴ ↔ ∅`, `TSTST ↔ S`; two words with the same matrix are connected by moves
  (`SL2Word.eqv_of_wmat_eq`, the presentation `SL₂(ℤ) = ⟨S, T | S⁴, (TST)(ST) = S⟩`), via a
  normal form and ping-pong.
- `PeriodicGrowth.lean`: Hecke's argument: an `h`-periodic holomorphic `f` on `ℍ` with
  `‖f(z)‖ ≤ K(1 + (Im z)^A)` on the strip `0 ≤ Re z ≤ h`, `Im z ≥ y₀`, is bounded on a half-plane
  `Im z ≥ y₁` (`bdd_of_periodic_growth`; removable singularity of the cusp function).
- `ThetaPairS.lean`: S-transformations of the theta pairs `(q^c; q)_∞(q^{1−c}; q)_∞` and
  `(−q^c; q)_∞(−q^{1−c}; q)_∞` with their exact exponential factors (`pairPlus_S`,
  `pairMinus_S`), and the same in the cusp variable `q = e^{−lt}`, `Re t > 0` (`pairPlus_t`,
  `pairMinus_t`, `weberOne_t`, `weber_t`, `eta_t`).
- `BernTwoSum.lean`: `B₂(u) = u² − u + 1/6` (`bernTwo`): `Σ_{r<n}B₂((r + s)/n) = B₂(s)/n`, the
  distribution relation `Σ_{i<n}B₂({w + i/n}) = B₂({nw})/n` (`sum_bernTwo_fract`) and
  `Σ_{j<k}B₂({(u + vj)/k}) = (g²/k)B₂({u/g})`, `g = gcd(v, k)`
  (`sum_bernTwo_fract_progression`).
- `CuspPair.lean`: rates at every rational cusp `q = e(h/k)e^{−t}` (`cuspQ`): the twisted theta
  pair `(e(θ)e^{−cλt}; e^{−λt})_∞(e(−θ)e^{−(1−c)λt}; e^{−λt})_∞` in dual form (`pairTwist_t`,
  from `pairPlus_S` at complex `c + θ/σ`) with rate `(−2π²B₂(θ)/λ, 0)` (`cuspRate_pairTwist`);
  `(qⁿ; q^L)_∞(q^{L−n}; q^L)_∞` (`cuspRate_cuspPair`), `(q; q)_∞` with rate
  `(−π²gcd(h, k)²/(6k²), −1/2)` (`cuspRate_euler`), `η` (`cuspRate_eta`) and
  `(q^a; q^M)_∞(q^{M−a}; q^M)_∞` with rate `(−2π²g²B₂({ha/g})/(Mk²), 0)`, `g = gcd(hM, k)`
  (`cuspRate_pairProd`).
- `GaussEval.lean`: evaluation of the quadratic Gauss sum `g(a, 2ᵉm)` for `a ≡ 1 mod 4`, `m` odd,
  `e ≥ 1`, `a` prime to `m`: `g(a, 2ᵉm) = e^{πi/4}√(2ᵉm)·χ₈(a)^{e+1}·(a/m)` (`gaussQ_eval`), with
  the twists `gaussQ_two_pow_twist` and `gaussQ_odd_twist`.
- `SignedTheta.lean`: `S_{K,ν}(w) = Σ(−1)ⁿe^{πi(Kn+ν)²w/K}` (`signedTheta`), its translation law
  (`signedTheta_add_int`) and its law under `(a b; c d)` with `c = 4KMN`, `N` even, `2K ∣ Mb`,
  acting on `Mτ`: `S(M·γτ) = ε·X·(cτ + d)^{1/2}·S(Mτ)` with `ε = ±1` from the class of `aν`
  and `g(a, N) = e^{πi/4}√N·X` (`signedTheta_moebius_eval`).
- `ThetaCuspDecay.lean`: decay of `Θ_{(c, d)}` at every cusp: `‖Θ_{(c, d)}(w)‖ ≤ e⁶e^{−π Im w ({c} − 1/2)²}`
  (`norm_thetaChar_le_decay`) and, for `γ ∈ SL₂(ℤ)`, `Im τ ≥ B`,
  `‖Θ_{(A/2B, 0)}(B·γτ)‖ ≤ e⁶‖cτ + d‖^{1/2}e^{−π Im τ D²/(4B)}` with `D` the distance from `Aa` to
  the odd multiples of `gcd(B, c)` (`hermDist`, `norm_thetaChar_scaled_decay`).
- `ExpGrouping.lean`: grouping equal exponents in `Σ_i b_i e^{2πiμ_i w}` (countable index,
  absolutely convergent on `ℍ`, finitely many nonzero terms below each bound): either `≡ 0` on `ℍ`
  or `Σ_j A_j e^{2πiν_j w}` with `A₀ ≠ 0` and a gap `ν_j ≥ ν₀ + δ` (`expSeries_group`).
- `WeakForms.lean`: definitions of weakly holomorphic modular forms
  (`IsWeaklyHolomorphicModularForm`: complex weight, finite-index `Γ ⊆ SL₂(ℤ)`, unitary
  multiplier, expansions `Σ_{n≥n₀} c(n)e^{2πi(n+κ)τ/N}` at every cusp) and weak Jacobi forms
  (`IsWeakJacobiForm`: index `m ≥ 0`, modular and elliptic laws, cusp expansions with
  `(r + ρ)² ≤ 4m(n + κ)/N + D₀`); at the cusp `0` both (the latter at real `z = b`) are `≡ 0` or
  `τ^{−k}Σ_j A_j e^{2πiν_j(−1/τ)}` with a leading term and a gap (`*.expansion_zero`);
  `(−1/τ)^k = e^{πik}τ^{−k}` on `ℍ` (`upper_neg_inv_cpow`).
- `OddCharHatInv.lean`: the transform `ĉ` of `ThetaOddChar.lean` is an involution on odd
  `M`-periodic functions (`oddCharHat_oddCharHat`), from `Σ_{a<M} e^{2πina/M} = M·[M ∣ n]`
  (`sum_range_cexp_int`); and the `S`-law with the hat on the right, `F_c(−1/z) =
  (−iz)^{3/2}F_ĉ(z)` for `Im z > 0` (`oddCharTheta_S_hat`).
- `EtaRealAsymp.lean`: for `s > 0`,
  `(e^{−s}; e^{−s})_∞ = √(2π/s)e^{s/24 − π²/(6s)}(e^{−4π²/s}; e^{−4π²/s})_∞`
  (`qPochhammerInf_exp_neg`); for `s ≤ 8` the dual factor is within `2e²e^{−4π²/s} ≤ 1/2` of `1`
  (`norm_etaDual_sub_one_le`, `etaDual_bounds`).
- `ThetaEichlerUp.lean`: the termwise Eichler integral from `−τ̄` above the axis
  (`integral_theta_vert_up`): for `Im τ > 0`,
  `∫_0^∞ i(−τ̄+is+τ)^{−1/2}Σ n·a(n)e^{πin²(−τ̄+is)/M}ds = e^{πi/4}√M·Σ a(n)(1 − E(n√(2Im τ/M)))
  e^{−πin²τ/M}` (erfc series).
- `EtaGamma0.lean`: `η(Mτ)` on `Γ₀(M)`: for `M ∣ c`, `η(M·γτ) = κ(cτ + d)^{1/2}η(Mτ)` with
  `κ²⁴ = 1` (`eta_mul_transform`, from `eta_transform` for `(a Mb; c/M d)`, `sl2Scale`).
- `HalfWeightCuspVanish.lean`: if `D`, `K` are holomorphic on the unit disc, `κ ≠ 0` and
  `D(e^{−2πix}) = κ·x^{−1/2}·e^{3πi/(8x)}·K(e^{πi/x})` for all `Im x < 0`, then `D = K = 0`
  (`eq_zero_of_halfWeight_cusp`): `e^{12πiτ}K(e^{2πiτ})¹⁶` is a weight-8 form for `Γ₀(2)` with
  too many zeros, by `eq_zero_of_gamma0Two`.

### Linear algebra (`QSeries/LinearAlgebra/`)

- `TriangularRank.lean`: rows with distinct first nonzero positions are independent; the rank of
  `M·G` for invertible `M` and `G` with such rows on a set `P` is `|P|`.
- `SingularMinMax.lean`: one half of Courant–Fischer: `c‖x‖ ≤ ‖Tx‖` on a subspace of dimension
  `j + 1` gives `c ≤ σ_j(T)` (Mathlib's `LinearMap.singularValues`).
- `GramCert.lean`: certificates for lower bounds of singular values of complex matrices: rows
  `z_κ·B_κ` with `|z_κ| ≥ 1`, a real approximation `B₀` of `B` with entrywise errors, test
  vectors `V` and the strict diagonal dominance of `VᵀB₀ᵀB₀V − c²VᵀV`.
- `Fin2Reflection.lean`: a `2 × 2` matrix with linearly independent eigenvectors for `+1` and
  `−1` has trace `0`, determinant `−1`, square `1`, and these eigenspaces are the two lines.
- `PowerSeriesBits.lean`: truncated power series over `𝔽₂` packed into natural numbers
  (`Rep2 K n P`: bit `k < K` of `n` is the coefficient of `X^k`); sums (`xor`), shifts, products
  by `Π(1 + X^{i+1})` and truncated products, cheap for `decide +kernel`.
- `ModPIndep.lean`: integer columns independent modulo a prime are independent over `ℚ`
  (fraction-free elimination over a domain, or bit-packed elimination over `𝔽₂`); hence no
  polynomial relation of degree `≤ D` among Laurent series whose first `K` coefficients give
  independent shifted columns (`no_poly_relation`, `no_poly_relation_two`).
- `ShiftCocycle.lean`: the `ℤ`-cocycle `M_n(x) = A(x)A(ex)⋯A(e^{n−1}x)` of a permutation `e` and
  step map `A : X → G`, and the `ℤ²`-cocycle of two commuting permutations with step maps `A`, `B`
  satisfying `A(x)B(ex) = B(x)A(fx)`: cocycle laws, closure in a subgroup, naturality.
- `PowerSeriesBitsDiv.lean`: division by `1 + X^i` of such bit-packed series (`divBin2`, by
  `Σ_{j ≤ K/i} X^{ij}`), for denominators `1/(−q; q)_n` modulo `2`.

### Appell–Lerch (`QSeries/AppellLerch/`)

Over a complete normed field (`Theta`, `Basic`, `Special`, the products of `HalfPeriod`) or over
`ℂ` (the rest), `0 < |q| < 1`.

- `Theta.lean`: `jTheta q z = j(z; q) = (z; q)∞(q/z; q)∞(q; q)∞` with its series (Jacobi's triple
  product, `hasSum_jTheta`), `j(qz) = −j(z)/z`, `j(1/z) = −j(z)/z`, `j(q^k z)`, the zeros
  (`jTheta_eq_zero_iff`: exactly `q^ℤ`); over `ℂ`: holomorphy on `ℂ ∖ {0}`, division of a
  holomorphic function vanishing on `q^ℤ/a` by `j(ax)` (`exists_eq_jTheta_mul`), a holomorphic
  `q`-periodic function on `ℂ ∖ {0}` is constant (`eq_of_mul_periodic`), and continuous
  functions equal off a countable set are equal (`eq_of_eq_off_countable`).
- `Basic.lean`: the Appell–Lerch sum of Hickerson and Mortenson,
  `appellLerch x q z = m(x, q, z) = j(z; q)⁻¹·Σ_r (−1)ʳq^{r(r−1)/2}zʳ/(1 − q^{r−1}xz)`: absolute
  convergence (`hasSum_alTerm`), the form with `q^{r(r+1)/2}` (`appellLerch_eq_tri`),
  `m(x, q, qz) = m(x, q, z)` (`appellLerch_mul_q`), `m(x⁻¹, q, z⁻¹) = x·m(x, q, z)`
  (`appellLerch_inv`), `m(qx, q, z) = 1 − x·m(x, q, z)` (`appellLerch_q_mul`).
- `ZChange.lean`: the change of `z` (`appellLerch_sub`):
  `m(x, q, z₁) − m(x, q, z₀) = z₀(q)∞³·j(z₁/z₀)·j(xz₀z₁)/(j(z₀)·j(z₁)·j(xz₀)·j(xz₁))`, proved by
  division by theta functions (the entire numerators `jDiv`, `alHat`); consequences
  `m(x, q, 1/(xz)) = m(x, q, z)`, the closed form of `m(−1, q, z)` (`appellLerch_neg_one`),
  `m(−1, q, −z) = −m(−1, q, z)`, and `m(1, q, ζ) − m(1, q, −1)` as a theta quotient.
- `Special.lean`: `m(q^M x, q, z)` (`appellLerch_pow_mul`), `j(−1; q) = 2(−q; q)∞²(q; q)∞ =
  2Σ_{n≥0} q^{n(n+1)/2}`, the Lambert series of `m(1, q, −1)` (`appellLerch_one_neg_one`), and
  `m(p, p², −1) = ½`.
- `WeierstrassP.lean`: `weierP q ζ = −Σ_{k∈ℤ} ζqᵏ/(1 − ζqᵏ)²`, `P(qζ) = P(1/ζ) = P(ζ)`, the
  formula `P(ζ) − P(z₀) = z₀(q)∞⁶·j(ζ/z₀)·j(z₀ζ)/(j(z₀)²·j(ζ)²)` (`weierP_sub`), and
  `m(1, q, z₁) − m(1, q, z₀) = [P(z₁) − P(z₀)]/(q)∞³` (`appellLerch_one_sub_eq_weierP`).
- `HalfPeriod.lean`: `(a; q)∞(−a; q)∞ = (a²; q²)∞`, `(a; q)∞ = (a; q²)∞(aq; q²)∞`, Euler's
  `(−q; q)∞(q; q²)∞ = 1`, `Σ_{n∈ℤ} r^{n²} = j(−r; r²)`, and
  `m(1, r², r) = m(1, r², −1) − j(−r; r²)⁴/(4(r²; r²)∞³)` (`appellLerch_one_half_period`).
- `ThetaQuotient.lean`: the partial fractions of `j(z; q)/j(−z; q)` (`jTheta_div_jTheta_neg`)
  and its Laurent series `[j(−1; q)/(q)∞³]·Σ_{m∈ℤ} (−1)ᵐzᵐ/(1 + qᵐ)` in `|q| < |z| < 1`
  (`hasSum_tqS_int`, `hasSum_tqS_laurent`).
- `ThetaLog.lean`: the logarithmic derivative of theta, `thetaL q ζ = Σ_{k≥0} ζqᵏ/(1 − ζqᵏ) −
  Σ_{k≥1} (qᵏ/ζ)/(1 − qᵏ/ζ)`, and the elliptic function `thetaEll q x ζ = L(ζ) − L(xζ)` as a sum
  over `ℤ` (`thetaEll_eq_sub`, `thetaEll_mul_q`); its difference as a theta quotient
  (`thetaEll_sub`); `m(x, q, z₁) − m(x, q, z₀) = [ℓ_x(z₁) − ℓ_x(z₀)]/j(x; q)`
  (`appellLerch_sub_eq_thetaEll`); the duplication `P(z; q) + P(−z; q) = 4P(z²; q²)`
  (`weierP_add_neg`).
- `EllipticPoles.lean`: analyticity of `j`, `P` and `ℓ_x` off their poles, the simple zero of
  `j(·; q)` at `qᵏ` (`meromorphicOrderAt_jTheta_zpow`), pole orders of a quotient
  (`neg_le_meromorphicOrderAt_of_eq_div`), and the leading terms `(1 − ζ)²P(ζ) → −1`,
  `(1 − ζ)ℓ_x(ζ) → 1` at `ζ = 1` (`tendsto_weierP_one`, `tendsto_thetaEll_one`).
- `EulerSum.lean`: the bilateral sum `calA q u ζ = Σ_r (−1)ʳq^{r(r+1)/2}ζʳ/((1 − ζqʳ)(ζuqʳ; q)∞)`
  and `Σ_j c_j·m(qʲu, q, ζ) = (q; q)∞·[m(1, q, ζ)/(u; q)∞ + ζ·calA/j(ζ; q)]` with
  `c_j = (−1)ʲq^{j(j−1)/2}qʲ·uqʲ/((q; q)_j(1 − uqʲ))` (`hasSum_calACoeff_mul_appellLerch`, by the
  partial fractions of `1/(w; q)∞`); the even part of Euler's identity
  (`hasSum_eulerCoeff_even`).
- `JacobiQuartic.lean`: Jacobi's `φ(r)⁴ − φ(−r)⁴ = 16r·ψ(r²)⁴` as
  `j(−r; r²)⁴ − j(r; r²)⁴ = 16r(r²; r²)∞⁴(−r²; r²)∞⁸` (`jTheta_quartic`) and
  `(−r; r²)∞⁸ − (r; r²)∞⁸ = 16r(−r²; r²)∞⁸` (`qPochhammerInf_quartic`), from the two evaluations
  of `m(1, r², −r) − m(1, r², r)`.
- `QuasiPeriodic.lean`: an entire `F` with `F(z + 1) = F(z)` and `F(z + ω) = e^{2πi(z + c)}F(z)`,
  `Im ω > 0`, is zero (`eq_zero_of_quasi_periodic`; multiplication by a theta function and
  Liouville's theorem): the uniqueness step of Zwegers' proofs.
- `Mordell.lean`: the Mordell integral `mordellH z τ = h(z; τ) = ∫_ℝ e^{πiτx² − 2πzx}/cosh(πx) dx`
  (`Im τ > 0`): `h(z) + h(z + 1) = 2(−iτ)^{−1/2}e^{πi(z + ½)²/τ}` (`mordellH_add_one`),
  `h(z) + e^{−2πiz − πiτ}h(z + τ) = 2e^{−πiz − πiτ/4}` (`mordellH_add_tau`, by residues),
  `h(−z) = h(z)`, `h` is entire in `z`, and `h(z/τ; −1/τ) = (−iτ)^{1/2}e^{−πiz²/τ}h(z; τ)`
  (`mordellH_inv`); the normalisation `mordellM` with `𝔐(z + τ) = e^{2πi(z + τ/2)}(𝔐(z) − 1)`
  (`mordellM_add_tau`, `mordellM_add_one`).
- `MordellInt.lean`: the integrals `L_a(α)` of `Analytic/MordellBound.lean` are
  `(π/(3α))·[h((2a + 1)/6; τ) + h((2a − 1)/6; τ)]`, `τ = 2πi/(3α)`, for `|a| ≤ 1`, `Re α > 0`
  (`mordellInt_eq_mordellH`).
- `ThetaCube.lean`: `(a; q)∞ = (a; q³)∞(aq; q³)∞(aq²; q³)∞`, `j(q; q³) = j(q²; q³) = (q; q)∞`
  (`jTheta_cube_self`, `jTheta_cube_sq`; Euler's pentagonal number theorem), and Mathlib's
  `jacobiTheta₂ z τ = j(−e^{2πiz}e^{πiτ}; e^{2πiτ})` (`jacobiTheta₂_eq_jTheta`).
- `Residue.lean`: the simple poles of the Appell–Lerch sum in `x`: for `xz ∉ q^ℤ`,
  `(1 − q^{r−1}xz)·Σ_n (−1)ⁿq^{n(n−1)/2}zⁿ/(1 − q^{n−1}xz) = Ŝ(xz)/ĵ_{r−1}(xz)`
  (`one_sub_mul_alSum`), and its limit `(−1)^r q^{r(r−1)/2}zʳ` as `xz → q^{−(r−1)}`
  (`tendsto_one_sub_mul_alSum`); `alSum` is continuous in `x` off the poles
  (`continuousAt_alSum`).
- `PsiProduct.lean`: Gauss' product for Ramanujan's `ψ` in a complete normed field with `2 ≠ 0`,
  `‖q‖ < 1`: `Σ_{n≥0} q^{n(n+1)/2} = (q²; q²)∞/(q; q²)∞` (`tsum_psi_eq_qPochhammerInf_div`).
- `ThetaInvSum.lean`: in a complete normed field, `0 < ‖q‖ < 1`, the sum of `1/j` over a
  `q`-spiral: `Σ_{n∈ℤ} 1/j(qⁿz; q) = 1` for `z ∉ q^ℤ` (`hasSum_one_div_jTheta_zpow_mul`), with
  the terms `1/j(qⁿz) = (−1)ⁿq^{n(n−1)/2}zⁿ/j(z)` (`one_div_jTheta_zpow_mul`).
- `KroneckerSum.lean`: Kronecker's formula `Σ_{r∈ℤ} xʳ/(1 − yqʳ) = (q; q)∞³·j(xy)/(j(x)·j(y))` for
  `0 < |q| < |x| < 1`, `y ∉ q^ℤ` (`hasSum_kronecker`, absolute convergence
  `summable_norm_kronTerm`); `kronHat q x y = Σ_r xʳ·jDiv q r y` holomorphic on `ℂ ∖ {0}`
  (`differentiableOn_kronHat`), `kronHat_mul_q` (`K̂(qy) = −K̂(y)/(xy)`), `kronHat_one`,
  `kronHat_eq`, `jDiv_mul_q`.
- `InvJTheta.lean`: over `ℂ`, the partial fractions of `1/j`, `Σ_{r∈ℤ} (−1)ʳq^{r(r+1)/2}/(1 − xqʳ) =
  (q; q)∞³/j(x; q)` (`hasSum_inv_jTheta`); the Lambert series `1 + 4Σ_{n≥1} (−1)ⁿq^{n(n+1)/2}/(1 +
  qⁿ) = (q; q)∞²/(−q; q)∞²` of `φ(−q)²` (`hasSum_lambert_alt_nat`,
  `one_add_four_mul_tsum_lambert_alt`).
- `PhiDissection.lean`: over `ℂ`, in product form, the 2-dissection `φ(q) = φ(q⁴) + 2qψ(q⁸)`
  (`qPochhammerInf_phi_dissection`) and `φ(q)² + φ(−q)² = 2φ(q²)²` (`qPochhammerInf_phi_sq_add_sq`).
- `MordellIntLimit.lean`: for `|a| < 1`, `Re α > 0`: the turned ray
  `α·L_a(α) = ∫₀^∞ e^{−3y²/(2α)}K_a(y) dy` with the positive kernel
  `K_a(y) = [cosh((a + ½)y) + cosh((a − ½)y)]/cosh(3y/2)` (`mul_mordellInt_eq`),
  `∫₀^∞ K_a = C_a = (π/3)[sec((2a + 1)π/6) + sec((2a − 1)π/6)]` (`integral_mordellKerR`),
  `|α·L_a(α)| ≤ C_a` (`norm_mul_mordellInt_le`) and `α·L_a(α) → C_a` as `|α| → ∞`
  (`tendsto_mul_mordellInt`).
- `ThetaPairProduct.lean`: `j(z; q)·j(−z; q) = (q; q)∞(q; q²)∞·j(z²; q²)`, the Laurent series
  `j(−z; t²)·j(tz; t²) = j(t; t⁴)·Σ_N ε_N·t^{N(N−1)/2}z^N`, `ε_N = (−1)^{⌊N/2⌋}`, and its twin
  at `−z`; absolute convergence of `Σ_n q^{n(n−1)/2}wⁿ` (`summable_norm_jTheta_term`).
- `ThetaLogDeriv.lean`: `ζ∂_ζ L = P`, the derivative of `thetaL` is `weierP q ζ / ζ` off `q^ℤ`
  (`hasDerivAt_thetaL`); term-by-term differentiation of a series over `ℕ` with a uniformly
  summable holomorphic tail on a ball (`hasDerivAt_tsum_of_tail`).
- `RankBilateral.lean`: **Entry 3.4.7 of Ramanujan's lost notebook** (Andrews–Berndt, Part II),
  multiplied by `b(−q/b)∞`: for `a ≠ 0`, `1 + aqᵏ ≠ 0` (`k ∈ ℤ`), `b ≠ 0`,
  `Σ_{n≥0} e_{n+1}b·b^{−n}q^{n²}(−q^{n+1}/b)∞ + Σ_{n≥0} b(−q/b)∞(−aq)_n(−b)_{n+1}q^{n+1} =
  (−aq)∞/(q)∞·Σ_r q^{r(r−1)/2}bʳ/(1 + aq^{r−1})`, `e_n = ∏_{i<n}(a + qⁱ)⁻¹` (`rankBil_eq`), by
  the `q`-difference equation `F(b) + (a/q)F(qb) = φ(b)` of each side (telescoping) and
  `eq_zero_of_mul_dilation_eq_of_ne_zpow`; holomorphy in `b` of the three series, a telescoping
  `HasSum` (`hasSum_sub_succ_of_tendsto`). At `a = −1/x`, `b = −x` it is the bilateral identity
  of Jang–Löbrich for `g̃` (`MockTheta.N77.n77_g3_JL7`).
- `ZwegersMu.lean`: Zwegers' `ϑ(z; τ)`, `μ(u, v; τ)`, `R(u; τ)` (in terms of `erfE`) and
  `μ̂ = μ + (i/2)R(u − v)` from his general definitions (`zwTheta`, `zwMu`, `zwR`, `zwMuHat`);
  `ϑ(τ; 2τ) = −ie^{−πiτ/2}ϑ₄(q)` (`zwTheta_two`) and the `q`-series of `μ(u, τ; 2τ)`
  (`zwMu_two`), `q = e^{2πiτ}`.
- `ZwegersThetaS.lean`: Zwegers' Proposition 1.3 for `ϑ(z; τ)`: the forms through `jacobiTheta₂`
  and `j(e^{2πiz}; q)` (`zwTheta_eq_jTheta`), `ϑ(z + 1) = −ϑ(z)`, `ϑ(z + τ) = −e^{−πiτ−2πiz}ϑ(z)`,
  zeros only on `ℤ + ℤτ` (`zwTheta_ne_zero`, predicate `ZwOff`), the `T`-law `zwTheta_T` and the
  `S`-law `ϑ(z/τ; −1/τ) = −i(−iτ)^{1/2}e^{πiz²/τ}ϑ(z; τ)` (`zwTheta_S`).
- `ZwegersMuS.lean`: Zwegers' Propositions 1.4 (1), (2) and 1.5 for `μ(u, v; τ)`: `μ` as a
  Hickerson–Mortenson sum (`zwMu_eq_alSum`), `zwMu_add_one`, `zwMu_add_tau`, the `T`-law
  `zwMu_T` and the `S`-law `μ(u, v; τ) + (−iτ)^{−1/2}e^{πi(u−v)²/τ}μ(u/τ, v/τ; −1/τ) =
  (1/2i)h(u − v; τ)` for `u, v ∉ ℤ + ℤτ` (`zwMu_S`, with the Mordell integral `mordellH`);
  uniqueness of entire `E` with `E(u + 1) = E(u)`, `E(u + τ) = e^{−2πiv}E(u)`
  (`eq_zero_of_periodic_mul`).
- `ZwegersR.lean`: Zwegers' `R(u; τ)`: absolute convergence (`hasSum_zwRTerm`), Proposition
  1.9 (1), (2), (5) (`zwR_add_one`, `zwR_add_tau`, `zwR_T`), and the two-variable function
  `zwR2 τ z w` with `R(u) = zwR2 τ u ū` (`zwR_eq_zwR2`), holomorphic in `z` and in `w`
  (`differentiable_zwR2_left`, `differentiable_zwR2_right`) with `∂_w zwR2 =
  −(√(2y)/y)e^{π(z−w)²/(2y)}ϑ(−w; −τ̄)` (`hasDerivAt_zwR2_right`).
- `ZwegersRS.lean`: Proposition 1.9 (7), `(−iτ)^{−1/2}e^{πiu²/τ}R(u/τ; −1/τ) + R(u; τ) =
  h(u; τ)` for all `u` (`zwR_S`); `ϑ(−z) = −ϑ(z)` (`zwTheta_neg`).
- `ZwegersMuHat.lean`: Theorem 1.11 for `μ̂ = μ + (i/2)R(u − v)`: `zwMuHat_add_one`,
  `zwMuHat_add_tau`, the `T`-law `μ̂(τ + 1) = e^{−πi/4}μ̂` (`zwMuHat_T`) and the `S`-law
  `μ̂(u/τ, v/τ; −1/τ) = −(−iτ)^{1/2}e^{−πi(u−v)²/τ}μ̂(u, v; τ)` (`zwMuHat_S`).
- `ZwegersMuCusp.lean`: `μ` and `R` at `τ = iY` with `u = −aiY`, `v = 1/2 − βiY` as real
  series (`zwMu_cusp_eq`, `zwR_cusp_eq`, `zwTheta_cusp_eq`), `ϑ(1/2; iY)`, `ϑ(1/2 − iY/2; iY)`
  (`zwTheta_cusp_zero`, `zwTheta_cusp_half`) and the tail bounds beyond the `n = 0` terms
  (`zwCuspS_tail`, `zwCuspRT_tail`, `abs_zwCuspRT_le`).
- `ThreeTerm.lean`: Weierstrass' three-term relation for `j(z; q)`,
  `Σ_cyc z₀j(z₁/z₀)j(xz₀z₁)j(z₂)j(xz₂) = 0` for `zᵢ, xzᵢ ∉ q^ℤ` (`jTheta_three_term`, the sum of
  three changes of `z`), and `qᵃ ∉ (q^N)^ℤ` for `N ∤ a`, `−qᵃ ∉ (q^N)^ℤ` (`zpow_ne_pow_pow`,
  `neg_zpow_ne_pow_pow`).
- `HeckeSum.lean`: the Hecke-type double sum of Hickerson–Mortenson,
  `heckeF a b c x y q = f_{a,b,c}(x, y, q) = Σ_{sg r = sg s} sg(r)(−1)^{r+s}x^r y^s
  q^{a·r(r−1)/2 + brs + c·s(s−1)/2}`: absolute convergence for `a, c ≥ 1`, `b ≥ 0`
  (`hasSum_heckeF`), the symmetry `f_{a,b,c}(x, y) = f_{c,b,a}(y, x)` (`heckeF_swap`) and the
  shifts `f(x, y) = −x·f(q^a x, q^b y) + j(y; q^c)` (`heckeF_shift_left`),
  `f(x, y) = −y·f(q^b x, q^c y) + j(x; q^a)` (`heckeF_shift_right`).
- `HeckeShift.lean`: iterated shifts of `f_{a,b,c}` in `r` and in `s` (H–M (5.5) with `k = 0` or
  `ℓ = 0`: `heckeF_shift_left_iter`, `heckeF_shift_right_iter`) and the functional equation in
  `x` for fixed `y`, `f(q^{b²−ac}x, y)` through `f(x, y)` and theta functions (H–M Proposition 5.5,
  `heckeF_fe_x`).
- `NegDegree.lean`: a holomorphic `D` on `ℂ ∖ {0}` with `D(Qx) = κ·xⁿ·D(x)`, `n ≥ 1`,
  `0 < |Q| < 1`, vanishes (`eq_zero_of_mul_pow_dilation`; multiplication by `j(αx; Q)ⁿ` and
  `eq_of_mul_periodic`): the uniqueness step of H–M's proof of their Theorem 0.3.
- `HeckeG.lean`: Hickerson–Mortenson's Appell–Lerch expression `heckeG a b c x y q z₁ z₀ =
  g_{a,b,c}(x, y, q, z₁, z₀)` ((0.5)) from the blocks `heckeGT` (`G_t = (−y)ᵗq^{c·t(t−1)/2}
  j(q^{bt}x; q^a) m(arg_t, q^{a(b²−ac)}, z)`, `t ∈ ℤ`): `G_t(q^Dx) = K·G_{t+b}`,
  `G_{t+a} = G_t − (−y)ᵗq^{c·t(t−1)/2}j(q^{bt}x; q^a)`, the shift in `y`, and the functional
  equation of `g` in `x` (`heckeG_fe_x`), the same as that of `f_{a,b,c}` (`heckeF_fe_x_K`;
  H–M Proposition 5.5 for any constant `z₀`, `z₁` off the poles).
- `HeckeTheta.lean`: the theta part `heckeTheta h p x y q = θ_{n,p}(x, y, q)` of H–M's Theorem
  0.3 for odd `n = 2h + 1` (sum of `p²` theta quotients `heckeThetaT`), its terms `p`-periodic
  in both indices, and H–M Lemma 5.9 `θ(q^D x, y) = κ·θ(x, y)`, `D = p(2n + p)`, with the
  multiplier of `f_{n,n+p,n}` (`heckeTheta_shift_x`, `heckeK_eq_thetaK`); a tactic `ht_mono` for
  monomial identities via `q = e^τ`.
- `JThetaDissect.lean`: the `m`-dissection (H–M (1.2f)) `j(z; q) = Σ_{k<m} (−1)ᵏq^{k(k−1)/2}zᵏ
  j((−1)^{m+1}q^{m(m−1)/2+km}z^m; q^{m²})` (`jTheta_dissect`), over any `m` consecutive `k`
  (`jTheta_dissect_shift`).
- `HeckePoles.lean`: simple poles in `x`: `(x − x₀)/φ(x) → 1/φ′(x₀)`, the residues of
  `1/j(c(ax)^N; P)` at `c(ax₀)^N = P^ℓ` (`tendsto_sub_div_jTheta_pow`) and of the Appell–Lerch
  numerator `alSum (c(ax)^N/z) Q z` (`tendsto_sub_mul_alSum_pow`).
- `HeckeResidue.lean`: the residue identities of H–M Proposition 5.11: at poles of type I and II
  the summed residues of `θ_{n,p}` equal those of `g_{n,n+p,n}(x, y, q, −1, −1)`
  (`heckeRes_I`, `heckeRes_II`, termwise from (1.2f)).
- `HeckeAnalytic.lean`: `f_{a,b,c}(x, y, q)` is holomorphic in `x` and in `y` on `ℂ ∖ {0}`
  (`differentiableAt_heckeF_x`, `differentiableAt_heckeF_y`; `M`-test on annuli).
- `HeckeThm03.lean`: **H–M Theorem 0.3** for odd `n = 2h + 1`: `f_{n,n+p,n}(x, y, q) =
  g_{n,n+p,n}(x, y, q, −1, −1) + θ_{n,p}(x, y, q)/J̄_{0,nD}` for `y` with no common pole of type I
  and II and `x` off the poles (`heckeF_eq_heckeG_add_theta`): pole sets, holomorphy off them,
  residue cancellation, functional equation, `eq_zero_of_mul_pow_dilation_of_removable`.
- `HeckeThm03Y.lean`: H–M Theorem 0.3 for odd `n` without the genericity hypothesis on `y`
  (`heckeF_eq_heckeG_add_theta_of_notMem`; `x, y ≠ 0`, `x` off the poles), by continuity in `y`
  and density of the complement of a countable set.
- `G3Lambert.lean`: the Lambert series of the universal mock theta function: `(q; q)_∞ g₃(x, q) =
  Σ_n (−1)ⁿq^{3n(n+1)/2}/(1 − qⁿx)` for `x ∉ q^ℤ` (`qPochhammerInf_mul_g3Ser`) and its split
  into `S(x³, q³, q³) + x·S(x³/q, q³, q⁴) + x²·S(x³/q², q³, q⁵)`
  (`qPochhammerInf_mul_g3Ser_eq_alSum`); functional equations of the holomorphic numerators and
  `eq_zero_of_mul_pow_dilation`.
- `JThetaParity.lean`: even and odd parts in `z`: `j(z; q) + j(−z; q) = 2j(−qz²; q⁴)`
  (`jTheta_add_neg`), `j(z; q) − j(−z; q) = −2z·j(−q³z²; q⁴)` (`jTheta_sub_neg`).
- `ThetaZeroCount.lean`: **zero counting** (Hickerson–Mortenson Proposition 1.3): a holomorphic
  `F` on `ℂ ∖ {0}` with `F(Qx)·xⁿ = κ·F(x)`, `0 < |Q| < 1`, vanishing at `n + 1` points in
  pairwise distinct `Q`-orbits is zero (`eq_zero_of_theta_zeros`; division by `j(x/a; Q)`), and
  the orbit condition for points `iᶜsᵉ` (`orbit_ne_of_pow`).
- `ThetaHM19.lean`: **H–M (1.9)**, `J̄_{5,20}j(−q⁶x; q³⁰)j(−q³x³; q³⁰) −
  q²x²J̄_{30,120}j(−qx; q⁵)j(−q²⁷x²; q³⁰) = j(q²x²; q²⁰)j(q⁶x; q¹⁵)j(q¹²x²; q⁶⁰)` (`jTheta_hm19`, by
  zero counting at eleven points); `j(Qᵏz; Q)` (`jTheta_pow_mul_eq_div`), `j(Q/z; Q) = j(z; Q)`
  (`jTheta_eq_of_mul_eq`), `j(−1; Q) = 2j(−Q; Q⁴)` (`jTheta_neg_one_eq_two`),
  `j(z; t⁴)j(−z; t⁴) = j(it; t²)j(z²; t⁸)` (`jTheta_pair_I`).
- `JThetaProdSq.lean`: `j(x; q)j(y; q²) = Σ_{k<3} (−1)ᵏq^{k(k−1)/2}xᵏ j(−qᵏxy; q³)
  j(q^{3−2k}y/x²; q⁶)` (`jTheta_mul_jTheta_sq`, H–M (1.4f) type) and the quintuple product in
  `j`-form `j(−p²z³; p³) − j(−p²z⁻³; p³)/z = (p, zp, z⁻¹; p)∞(z²p, p/z²; p²)∞` (`jTheta_quintuple`).
- `KroneckerDissect.lean`: the `n`-dissection of Kronecker's quotient,
  `(p; p)∞³j(xy; p)/(j(x; p)j(y; p)) = Σ_{k<n} xᵏ(pⁿ; pⁿ)∞³j(xⁿypᵏ; pⁿ)/(j(xⁿ; pⁿ)j(ypᵏ; pⁿ))`
  for `0 < |p| < |x| < 1` (`kronecker_dissect`; residue classes of `hasSum_kronecker`).
- `HeckeThetaEven.lean`: the theta part `heckeEvTheta h p x y q = θ_{n,p}(x, y, q)` of H–M's
  Theorem 0.3 for **even** `n = 2h` (half-integral `r*, s*` shifted to integers: `R = r − h + 1`,
  `S = s + h + 1`, `E = 3ph + p²`), its periodicity and H–M Lemma 5.9 `θ(q^D x) = κθ(x)`
  (`heckeEvTheta_shift_x`, `heckeEvK_eq_thetaK`).
- `HeckeResidueEven.lean`: the residue identities of H–M Proposition 5.11 for even `n`
  (`heckeEvRes_I`, `heckeEvRes_II`).
- `HeckeThm03Even.lean`: **H–M Theorem 0.3** for even `n = 2h`, `h ≥ 1`: `f_{n,n+p,n}(x, y, q) =
  g_{n,n+p,n}(x, y, q, −1, −1) + θ_{n,p}(x, y, q)/J̄_{0,nD}` for generic `y` and `x` off the pole
  sets `heckeEvPoleI`, `heckeEvPoleII` (`heckeEvF_eq_heckeG_add_theta`).
- `HeckeThm03EvenY.lean`: H–M Theorem 0.3 for even `n` without the genericity hypothesis on `y`
  (`heckeEvF_eq_heckeG_add_theta_of_notMem`; `x, y ≠ 0`, `x` off the poles).
- `HeckeNat.lean`: `f_{a,b,c}(x, y, q)` as the sum over `r, s ≥ 0` of
  `C(r, s) − C(−1 − r, −1 − s)`, `C` the uncut term (`hasSum_heckeF_nat`).
- `ALSplitTwo.lean`: the `2`-splitting of an Appell–Lerch sum, `m(x, q, z)` through
  `m(−qx², q⁴, ·)` and `m(−x²/q, q⁴, ·)` (H–M Theorem 3.5 for `n = 2`, before the change of `z`)
- `ALSplitTwoZ.lean`: the `2`-splitting with `z = −1`: `m(x, q, z) = m(−qx², q⁴, −1)
  − (x/q)m(−x²/q, q⁴, −1) + D(q, x, z)` with an explicit theta remainder (`alSplitTwoCorr`, built
  from the change of `z` `alZDelta`) (`appellLerch_split_two_neg_one`)

### Indefinite theta series (`QSeries/Indefinite/`)

Zwegers' completion (thesis, Ch. 2) of indefinite theta series of signature `(1, 1)` for
`A = diag(N₁, −N₂)`, `Q(r) = (N₁r₁² − N₂r₂²)/2`, `B(r, s) = N₁r₁s₁ − N₂r₂s₂`.

- `ErrorFunction.lean`: `E(x) = 2∫₀^x e^{−πu²} du` (`erfE`): odd, `E′ = 2e^{−πx²}`, strictly
  increasing, `E → ±1` at `±∞`, `|E(x) − sgn x| ≤ e^{−πx²}` (`abs_erfE_sub_sign_le`).
- `GaussPoisson.lean`: the generic part of `MockTheta.ZwegersS`: Poisson summation for the 2-D
  Gaussian with complex linear term (`tsum_G`), the S-law of the Siegel theta function
  `Σ_{r∈a+ℤ²} q^{Q(r)} e^{−πvB(r,c)²} e(B(r,b))` for `Q(c) = −1` (`siegel_S`), bounds,
  `tsum_coset`, `dual_split`.
- `SiegelLinear.lean`: the same with the linear factor `B(r, w)`, `B(w, c) = 0`:
  `Σ B(r,w)θ_{−1/τ} = −τ|τ|/√(N₁N₂)·e(B(a,b))·Σ_{A⁻¹ℤ²−b} B(r,w)θ_τ` (`siegel_S_lin`), by
  differentiating `siegel_S` in the characteristic; `summable_explin_gauss`.
- `ThetaHat.lean`: `ϑ̂^{c₁,c₂}_{a,b}(τ) = Σ_{r∈a+ℤ²} (ρ^{c₁} − ρ^{c₂})(r√v) q^{Q(r)} e(B(r,b))`,
  `ρ^c(x) = E(B(c,x)/√(−Q(c)))`, for `c₁, c₂` in the cone `Q(c) < 0`, `c₂ > 0` (`thetaHat`,
  `NegCone`); absolute convergence (`summable_norm_thetaHatTerm`); the path integral along
  `c(t) = (√(2/N₁) sinh t, √(2/N₂) cosh t)` (`thetaHat_eq_integral`); elliptic laws
  `thetaHat_add_int`, `thetaHat_add_dual`, `thetaHat_neg`; `thetaHat_T`
  (`ϑ̂_{a,b}(τ+1) = e(−Q(a) − B(a,h))ϑ̂_{a,a+b+h}(τ)`, `h = (½, ½)`); `thetaHat_S` (Zwegers
  Cor. 2.9: `ϑ̂_{a,b}(−1/τ) = −τ e(B(a,b))/√(N₁N₂)·Σ_{p∈A⁻¹ℤ²/ℤ²} ϑ̂_{−b+p,a}(τ)`).
- `ThetaHatSL2.lean`: for every `γ ∈ SL₂(ℤ)`, `ϑ̂_{a,b}(γτ) = (cτ+d)·Σᵢ κᵢ ϑ̂_{aᵢ,bᵢ}(τ)` with a
  finite family (`thetaHat_SL2`, `HatLaw`), by induction over `S^{±1}`, `T^{±1}`.
- `ThetaHatInstances.lean`: `|ρ^c(r√v) − sgn B(c,r)| ≤ e^{−πvB(c,r)²/(−Q(c))}`
  (`rhoC_sub_sign_le`); the lattices `diag(10, −2)` with `c = (±1/10, 1/2)` and `diag(20, −8)`
  with `c = (±3/20, 1/4)`: the cones `|5y| < x`, `|10y| < 3x` of `ℚ(√5)`, `ℚ(√10)` in the
  coordinates `r = (x/10, y/2)`, `(x/20, y/4)` (`cone5_iff`, `cone10_iff`), and their S-, T- and
  `SL₂(ℤ)`-laws.
- `ThetaHol.lean`: the holomorphic sign sum `ϑ^{c₁,c₂}_{a,b} = Σ (sgn B(c₁,r) − sgn B(c₂,r))
  q^{Q(r)} e(B(r,b))` (`thetaHol`, `summable_thetaHolTerm`) and `ϑ̂ = ϑ + ϑ_corr(c₁) − ϑ_corr(c₂)`
  with the absolutely convergent correction series `Σ (ρ^c − sgn B(c,r)) q^{Q(r)} e(B(r,b))`
  (`thetaHat_eq_hol_add`); summation tools `tsum_even_sub_odd`, `tsum_mul_shift`.
- `ShadowTen.lean`: on `diag(20, −8)`, `F̂_u = (ϑ̂_{(u/10,0),0} − ϑ̂_{(u/10,1/2),0})/2` and its
  holomorphic part `F_u`: `F̂_u − F_u = θ₄·G_{u₀}` with the unary erfc series `G_{u₀}`
  (`shadowTen_phi`, `shadowTen_psi`).
- `ShadowFive.lean`: on `diag(10, −2)`, `Θ̂_u − Θ_u = θ₄·H_{w₀}` (`shadowFive_phi`,
  `shadowFive_psi`).
- `ShadowCancel.lean`: `θ₃θ₄ = θ₄(2τ)²` (`th3_mul_th4`), the dissection `U_{2,0}H_{w₀} = G_{w₀}`
  (`H5_dissect`), and the cancellation of the non-holomorphic parts in
  `½(θ₃Θ̂_u(τ/2) + e(−ε/10)θ₃Θ̂_u((τ+1)/2)) − θ₄F̂_{u′}` (`shadow_cancel_phi`, `shadow_cancel_psi`).
- `HolCone.lean`: `F_u`, `Θ_u` as explicit two-sided sign sums (`F10hol_eq`, `Th5hol_eq`) and the
  regrouping tools `tsum_progression`, `tsum_symm`, `tsum_fiber`.
- `ThetaHatMoebius.lean`: the Möbius law `ϑ̂_{(k₁/N₁, k₂/N₂),0}(γτ) = (cτ + d)·K_γ·ϑ̂(τ)` for
  `γ ≡ 1` modulo `(2N₁, 2N₂)` in `b, c` and `(N₁, N₂)` in `d`, `c > 0`, with `K_γ` an explicit
  product of Gauss sums independent of the characteristic (`thetaHat_moebius`,
  `thetaHat_moebius_explicit`).
- `ThetaLaws.lean`: `θ₃(τ) = θ(2τ)`, `θ₄(τ) = θ(2τ + 1)`, `θ₃, θ₄ ≠ 0` on `ℍ`, and the Möbius laws
  of `θ₃(τ/2)`, `θ₃((τ+1)/2)`, `θ₄(τ)` from `jacobiTheta_moebius`.
- `ThetaHolDiff.lean`: `ϑ^{c₁,c₂}_{a,b}` is holomorphic on `ℍ` (`thetaHol_differentiableOn`,
  via `0 ≤ Q(r)` where the signs differ); holomorphy of `θ₃`, `θ₄`, `Θ_u`, `F_u`, `U_u`, `R`, `L`.
- `ShadowModes.lean`: means over a period of holomorphic periodic functions do not depend on the
  height (`periodic_integral_eq`); a combination `X·H_{w₀}(τ/2) + Y·H_{w₀}((τ+1)/2)` is
  holomorphic only if `X = Y = 0` (`H5_modes_holo`).
- `DeltaMoebius.lean`: if `Û(τ/2)`, `Û((τ+1)/2)`, `R̂(τ)` transform under some `g` with a common
  factor and constants `C₁, C₂, C_R`, then `C₁ = C₂ = C_R` and `Δ = L̂ − R̂` transforms with
  `C_R` (`delta_moebius_of`; no Gauss sums needed).
- `DeltaLevel.lean`: `Δ(γτ) = C_γ(cτ + d)(−i(cτ + d)/c)^{1/2}Δ(τ)` and `Δ(γτ)² =
  C′_γ(cτ + d)³Δ(τ)²` for `γ ≡ 1 (mod 80)`, `c > 0` (`delta_moebius`, `delta_sq_moebius`);
  `projInv_of_lev80`: from such laws and period `80` to all of `Γ(80)`.
- `DeltaVanish.lean`: the valence step: if `Δ = q^{±1/10}Σ a(n)qⁿ` with polynomially bounded
  `a` and `a(n) = 0` for `n ≤ 288`, then `a = 0` (`delta_vanish`).
- `ShadowModesEight.lean`: `Σ_n X(n)·H_{w₀}(τ/8)_n` with bounded `X` is holomorphic only if
  `X = 0` (`H5_modes_eight`; period `40`).
- `ErfcLaplace.lean`: `∫₀^∞ e^{−πc²s}/√(b + s) ds = e^{πc²b}/c·(1 − E(c√b))` for `b, c > 0`
  (`integral_exp_div_sqrt_add`, with integrability), the termwise Eichler integral behind erfc
  series.
- `ErfcComplex.lean`: the entire complementary error function `erfcC x = 2∫₀^∞ e^{−π(x+t)²}dt`
  with `erfcC' = −2e^{−πx²}` (`hasDerivAt_erfcC`), `erfcC x + erfcC (−x) = 2`, `erfcC r =
  1 − E(r)` on ℝ (`erfcC_ofReal`) and the Gaussian bound `norm_erfcC_le`.
- `SiegelQuad.lean`: the same with the quadratic factor `Q(r)` on the imaginary axis:
  `Σ Q(r)θ_{i/y} = −y³/√(N₁N₂)·e(B(a,b))·Σ_{A⁻¹ℤ²−b} Q(r)θ_{iy}` (`siegel_S_quad`), by
  differentiating `siegel_S` along `τ = x + iy` at `x = 0`.

### Borel summation (`QSeries/Borel/`)

- `Watson.lean`: Watson's lemma in Gevrey form: the Borel sum of `B`, holomorphic and of
  exponential type `1/R` on a strip, has Gevrey-1 asymptotics on `C_{R′}`, `R′ < R`
  (`watson_gevrey`, explicit, coefficient and rotated versions).
- `Sokal.lean`: the Nevanlinna–Sokal theorem: Gevrey-1 asymptotics on `C_R` give a Borel transform
  holomorphic on a strip with explicit exponential bound and `f = 𝒮B` (`nevanlinna_sokal`, rotated
  version), and uniqueness (`GevreyAsymp.eqOn`).
- `SokalSector.lean`: the Nevanlinna–Sokal theorem in a family of directions: one Borel transform,
  holomorphic on the union of the rotated strips with a uniform exponential bound, whose Borel sum
  in every direction is `f` (`nevanlinna_sokal_sector`).
- `Defs.lean`: the Borel transform, the Laplace transform (along a ray), the Borel sum, the disc
  `C_R` (`borelDisc`) and the strip around `[0, ∞)` (`borelStrip`).
- `Basic.lean`: convergence and holomorphy of the Borel transform under `‖aₖ‖ ≤ Aσᵏk!`, Laplace
  transforms of `tᵏ/k!`, integrability, bounds and holomorphy of Laplace transforms and Borel sums
  of exponentially bounded functions.
- `Fourier.lean`: Laplace inversion by Fourier inversion (`LineDecay.laplace_lineInt`) and the
  inverse Laplace transform of `w⁻²` (`lineInt_inv_sq`).
- `Line.lean`: vertical line integrals `∫e^{t(a+iy)}G(a+iy)dy` of `G` holomorphic on a half-plane
  with `|G| ≤ C/|w|²`: independence of `a`, vanishing for `t ≤ 0`, differentiation in `t`.
- `Conj.lean`: Schwarz reflection of Borel sums: `𝒮_{−θ}[B^*](z) = conj 𝒮_θ[B](z̄)` for
  `B^*(ξ) = conj B(ξ̄)` (`borelSum_conj`), conjugation of `C_R` and of the rotated strips,
  holomorphy of `B^*`, and `B^* = B` near `0` for real coefficients (`hasSum_conj_borel`).
- `ConjDeriv.lean`: if `f` is holomorphic on an open conjugation-invariant set and
  `f(ū) = conj f(u)` there, so is every `f^{(k)}` (`iteratedDeriv_conj_symm`); the Taylor
  coefficients at a real point are real (`iteratedDeriv_real_of_conj_symm`).
- `RayDiff.lean`: two Laplace integrals along nearby rays of functions that agree near the rays
  with a function holomorphic on a disc differ by `O(e^{−(a−c)R′})` (`laplaceRay_sub_le`, Cauchy
  through a primitive); a strip function and a disc function with the same series near `0` agree
  on the ray segment (`eq_on_ray_of_hasSum`).

### Holomorphic projection coefficients (`QSeries/HolProj/`)

- `BetaIntegral.lean`: Zagier's `β(t) = ∫₁^∞ w^{−3/2}e^{−tw} dw` (`betaInt`; integrable for
  `t ≥ 0`, `0 ≤ β(t) ≤ 2e^{−t}`) and `∫₀^∞ v^{−1/2}β(av)e^{−bv} dv = 2√π(√(a+b) − √a)/b` for
  `a ≥ 0`, `b > 0` (`integral_rpow_betaInt_exp`, Tonelli and `Γ(1/2) = √π`), specialised to
  `(√(x²+D) − |x|)/D` (`integral_rpow_betaInt_exp_sq`).
- `PellOrbit.lean`: sums over Pell conics `dy² − x² = D` by orbits of a unit `ε = a + b√d`
  (`PellData`, `a − 1 = bc`, fundamental domain `|x| < cy`): the orbit sum
  `Σ_n σⁿ min(εⁿα, ε⁻ⁿβ)` (`hasSum_orbit_min`) and
  `Σ_{p∈S} wt(p)(√d|y| − |x|) = 2Σ_{y>0, |x|<cy} wt(p)(κy − |x|)`, `κ = c` (`σ = −1`), `d/c`
  (`σ = 1`) (`PellData.hasSum_indicator`, `kappa_neg_one`, `kappa_one`).
- `Sturm.lean`: the Fourier coefficient `fourierCoeffAt f D v = ∫₀¹ f(u + iv)e^{−2πiDu} du` and
  Sturm's weight-`2` coefficient formula `holProjCoeff f D = 4πD ∫₀^∞ a_D(v)e^{−2πDv} dv` of the
  holomorphic projection; `∫₀¹ e^{2πiku} du = [k = 0]` (`intervalIntegral_cexp_int`); the
  coefficients of an absolutely convergent series `Σ c_i e^{2πiN_iu}` (`fourierCoeffAt_tsum`);
  `holProjCoeff` of a holomorphic term (`four_pi_mul_integral_exp`).

### Weight-2 indefinite theta series (`QSeries/IndefTwo/`)

- `ThetaHatLin.lean`: `Θ̂_w(a,b;τ) = Σ [B(r,w)(ρ^{c₁}−ρ^{c₂})(r√v) − (g^{c₁}_w−g^{c₂}_w)(r)/(4πv)]
  q^{Q(r)}e(B(r,b))` with `g^c_w = 2√v B(c,w)/√(−Q(c))·e^{−πvB(c,r)²/(−Q(c))}` (`thetaHatLin`);
  absolute convergence (`summable_norm_linTerm`); `Θ̂_w = L − G/(4πv)` (`thetaHatLin_eq`); the
  derivatives of `ϑ̂` in the characteristics (`hasDerivAt_thetaHat_char`,
  `hasDerivAt_thetaHat_shift`); `Θ̂_w = Σ(sgn B(c₁,r) − sgn B(c₂,r))B(r,w)q^{Q(r)}e(B(r,b)) +
  Σ_{c₁} − Σ_{c₂}` (`thetaHatLin_eq_hol_add`, `thetaCorrLin`).
- `ThetaHatLinLaws.lean`: `thetaHatLin_T`; `thetaHatLin_S` (`Θ̂_w(a,b;−1/τ) =
  τ²e(B(a,b))/√(N₁N₂)·Σ_{p∈A⁻¹ℤ²/ℤ²} Θ̂_w(−b+p,a;τ)`, by differentiating `thetaHat_S` in `a`, `b`);
  `thetaHatLin_SL2` (`(cτ+d)²·Σκᵢ Θ̂_w(aᵢ,bᵢ)`, `LinLaw`).
- `Factor.lean`: for `c = (0,κ)`, `Σ_c = N₁w₁T₁U₁ + w₂T₀U₂` with unary theta series `T_k` and unary
  erfc series `U₁`, `U₂` (completed `−N₂|x|`) (`thetaCorrLin_factor`); `T₁ = 0` for even
  characters (`unaryT1_eq_zero`, `thetaCorrLin_factor_even`).
- `Isometry.lean`: lattice isometries `f` with adjoint `g`: `Σ^{fc}_{w;a,b} = Σ^{c}_{gw;a′,gb}`,
  `Θ̂^{fc₁,fc₂}_{w;a,b} = Θ̂^{c₁,c₂}_{gw;a′,gb}` (`thetaCorrLin_isometry`, `thetaHatLin_isometry`),
  for `c₂ = εc₁`.
- `Moebius.lean`: the direct Möbius law of `Θ̂_w(0, ν)` (2-torsion twist
  `ν = (ε₁/(2N₁), ε₂/(2N₂))`, `N₁, N₂` even) for every `γ ∈ SL₂(ℤ)` with `2N₁, 2N₂ ∣ c`:
  `Θ̂_w(0, ν; γτ) = (cτ + d)²·K·Θ̂_w(0, ν; τ)`, `K = T₁·conj(T₂)/(c√(N₁N₂))` with twisted Gauss
  sums `Tᵢ = Σ_{r mod c} e(aNᵢr²/(2c) + εᵢr/2)` (`thetaHatLin_moebius`, `_pos`, `_SL2`).
- `MoebiusGauss.lean`: `K = e^{−πia(ε₁²c/N₁ − ε₂²c/N₂)/4}·(N₁N₂/a)` (`moebKpos_eq`); on
  `Γ₀(4N₁N₂)` with `8Nᵢ ∣ εᵢ²c`: `Θ̂_w(0, ν; γτ) = (N₁N₂/±d)(cτ + d)²Θ̂_w(0, ν; τ)`
  (`thetaHatLin_moebius_chi`), a function of `d mod 4N₁N₂`.
- `CosetSum.lean`: `Θ̂_w(a,b) = e(B(a,b))Θ̂_w(a,0)` for integral `B(ℤ², b)` (`thetaHatLin_twist`);
  for `χ` periodic mod `(N₁, N₂)` and bounded, `Σ_{j,l}χ(j,l)Σ_n T(a_{jl}+n) = Σ_{x∈ℤ²}χ(x)T(x/N)`
  (`tsum_coset_char`, `summable_coset_char`, `summable_of_coset`).

### Class numbers (`QSeries/ClassNumber/`)

- `Hurwitz.lean`: the Hurwitz class number `hurwitzH N` as a weighted count of `BQF.red N`
  (weights `1/2` for `[a,0,a]`, `1/3` for `[a,a,a]`), `H(0) = −1/12`; `H(N) = 0` for
  `N ≡ 1, 2 (mod 4)`, `H(N) > 0` for `N ≡ 0, 3`; `classSum M = Σ_s H(M − s²)` and its vanishing
  for `M ≡ 2 (mod 4)`; small values.
- `DivisorMin.lean`: `λ(n) = Σ_{d∣n} min(d, n/d)` (`lamMin`), `Σ max(d, n/d) + λ = 2σ`,
  `2λ + Σ|d − n/d| = 2σ`, `λ(n) = 2Σ_{d²<n} d + Σ_{d²=n} d`, `λ(p)`, `λ(p²)`.
- `MatrixCount.lean`: `Σ_{t²<4n} H(4n − t²)` is the weighted number of integer matrices of
  determinant `n` with reduced symmetric part (`sum_hurwitzH_eq_sum_redMat`; trace `t = w − u`).
- `Beta.lean`: `β(t) = ∫₁^∞ w^{−3/2}e^{−tw} dw` (`betaZ`): integrability, `β(0) = 2`,
  `0 < β(t) ≤ 2e^{−t}`, decreasing (the same function as `HolProj.betaInt`).
- `BetaErfc.lean`: `β(t) = 2e^{−t} − 2√(πt)(1 − E(√(t/π)))` for `t ≥ 0` (`betaZ_eq_erfE`,
  `betaInt_eq_erfE`); the completion function of `U₂` is `φ(x) = √(2Nv)/(4πv)·β(2πNvx²)`
  (`phiU_eq_betaZ`), `= 8β(4πvx²)/(16π√v)` for `N = 2` (`phiU_two_eq_betaZ`).
- `ZagierHat.lean`: Zagier's `Ĥ(τ) = Σ H(n)qⁿ + (1/(16π√v))Σ_x β(4πx²v)q^{−x²}` on ℍ
  (`zagierHat`); `|H(n)| ≤ 27n³ + 1` (`abs_hurwitzH_le`); absolute convergence; the
  non-holomorphic part is `U₂(0, 0; τ)/8` (`zagierNonHol_eq_unaryU2`, `zagierHat_eq`); regrouping
  a series into finite fibres (`hasSum_fiber_finset`). Modularity of `Ĥ` is not proved here.
- `LambdaHat.lean`: the completed `|a − b|`-series
  `Ψ̂ = −1/12 − 1/(4πv) + Σ_{(a,b)∈ℤ²} T(a, b)q^{ab}` (`psiHat`) with holomorphic part
  `Ψ = Σ_{a,b≥1}|a − b|q^{ab}` (`psiCoef_eq`); absolute convergence (`summable_norm_psiTerm`,
  gauge `(1+|a|)(1+|b|)e^{−κ(|a|+|b|)}`), `psiHat_add_one`.
- `LambdaHatIso.lean`: the isotropic line sum `Σ_a [|a|(1 − E(s|a|)) − e^{−πs²a²}/(πs)] =
  −1/(2πs²) − Σ_{n≥1}(1 − e^{−πn²/s²})/(π²n²)` (`tsum_isoTerm`, derivative trick and Jacobi
  inversion), its limit `−1/6` as `s → 0⁺` (`tendsto_tsum_isoTerm`, `ζ(2)`).
- `LambdaHatApprox.lean`: approximants `Ψ̂_ε = −½[Θ̂^{c₀,c_ε}_w(0, 0) + Θ̂^{c₀,c_ε}_w((½, ½), 0)]`
  (`N₁ = N₂ = 2`, `c_ε = (1 − ε², 1 + ε²)` tending to an isotropic vector; `psiEps_eq_theta`)
  and their exact `S`-law (`psiEps_S`).
- `LambdaHatLimit.lean`: splitting off the isotropic line `b = 0` (`tsum_eq_offLine_add`) and
  the uniform bound off the line (`norm_psiEpsTerm_le`).
- `LambdaHatS.lean`: `Ψ̂_ε → Ψ̂` (`tendsto_psiEps`: dominated convergence, antisymmetry, the
  line limit `−1/12 − 1/(4πv)`), hence the `S`-law `Ψ̂(−1/τ) = τ²Ψ̂(τ)` (`psiHat_S`).
- `HurwitzFast.lean`: `H(N)` as a sum over pairs `(a, b)`, `1 ≤ a ≤ √N`, `|b| ≤ √N`, with
  `c = (b² + N)/(4a)` (`redAB`, `red_eq_image`, `hurwitzH_eq_fast`), for kernel evaluation.
- `ConeCount.lean`: elementary count of half-reduced integer matrices of determinant `n` (form
  `[c, d − a, −b]`, `0 ≤ d − a ≤ c ≤ −b`, angle weights): `hrSum n = Σ_{qp=n, q<p} p +
  [n = m²](m/2 + 1/12)` (`hrSum_eq`), from the local identity
  `κ(N) = w(N) + w(NS) + κ(NL) + κ(NR)` (`coneW_rec`) by telescoping over the Stern–Brocot
  children (`sum_tw_posSet`); Popa–Zagier's tessellation proof without geometry.
- `KroneckerHurwitz.lean`: the Kronecker–Hurwitz relation `Σ_{t∈ℤ} H(4n − t²) = 2σ(n) − λ(n)`
  for `n ≥ 1` (`classSum_four_mul`) and `Σ_{t²<4n} H(4n − t²) = Σ_{d∣n} max(d, n/d) + [n = □]/6`
  (`sum_traceSet_hurwitzH`), via reduced versus half-reduced matrices (`sum_redW_eq`). The odd
  relation (`M` odd) is not proved here.
- `WeightTwo.lean`: weight-2 laws `f(γτ) = (cτ+d)²f(τ)` on SL₂(ℤ) (`IsWtTwo`) and Γ₀(4)
  (`IsWtTwoG4`, also via Mathlib's `Gamma0 4`, `isWtTwoG4_iff_Gamma0`); S and T give all of
  SL₂(ℤ) (`isWtTwo_of_S_T`); `f(τ+½)`, `f(4τ)` are Γ₀(4)-laws by conjugation; `E₂* = E₂ − 3/(πv)`
  and `Ψ̂` have weight 2 on SL₂(ℤ) (`isWtTwo_e2Star`, `isWtTwo_psiHat`).
- `ZagierLevel4.lean`: `Λ̂₁ = −E₂*/24 − Ψ̂/2` (weight 2 on SL₂(ℤ)); `Λ̂ = (Λ̂₁(τ) − Λ̂₁(τ+½))/4 +
  Λ̂₁(4τ)` and `Ê = (E₂*(τ+½) − E₂*(τ))/144 − E₂*(4τ)/12` (weight 2 on Γ₀(4)).
- `ZagierProduct.lean`: `θĤ = Ê − Λ̂` on ℍ given the odd Kronecker–Hurwitz relation `KHOdd`
  (`zagierHat_mul_th3`): holomorphic parts by coefficients (Lambert regrouping, E₂ expansion),
  non-holomorphic parts by the reindexing `(x, k) ↦ (k + x, k − x)`.
- `ZagierModular.lean`: `θ⁴` has weight 2 with trivial character on Γ₀(4) (`th3_pow_four_G4`);
  **Zagier's theorem** under `KHOdd`: `Ĥ(γτ)θ(τ)³ = θ(γτ)³Ĥ(τ)` for γ ∈ Γ₀(4) (`zagierHat_G4`,
  `zagierHat_div_th3_G4`), multiplier `((−i(cτ+d)/(2k))^{1/2} g(a, 2k))³` for `c = 4k > 0`
  (`zagierHat_moebius_G4`).
- `HeckeElement.lean`: Popa–Zagier's Hecke element `T̃` (`heckeW`) on integer quadruples and its
  pointwise identities (14), (16) (`heckeW_eq_E`, `heckeW_eq_F`, `heckeW_eq_G`, `heckeW_axis`),
  by sign-case splitting.
- `HeckeTrace.lean`: finite sums over matrices of determinant `n` (`detSum`) and Popa–Zagier's
  relation (A): for odd `n`, `Σ_{c even}(T̃(N) − T̃(S⁻¹N)) = 2σ(n)` (`detSum_zeta_even`,
  `detSum_hk_even`), via bottom-row sums and descent.
- `KroneckerHurwitzOdd.lean`: the Kronecker–Hurwitz relation for odd `M`:
  `Σ_{s²<M} H(M − s²) = σ(M)/3 − λ(M)/2 + [M = □]/6` (`sum_oddTraceSet_hurwitzH`), i.e.
  `classSum M = σ(M)/3 − λ(M)/2` (`classSum_odd`), from residue sums over the six classes of
  `SL₂(F₂)` and the bijection `N = [[s − B, −2C], [2A, s + B]] ≡ I`.
- `ZagierTheorem.lean`: **Zagier's theorem** without hypotheses: `Ĥ(γτ)θ(τ)³ = θ(γτ)³Ĥ(τ)` for
  `γ ∈ Γ₀(4)` (`zagierHat_Gamma0_four`) and the explicit multiplier (`zagierHat_moebius_four`);
  `khOdd`.
- `ScaledTheta.lean`: `θ(Mτ)`, `Ĥ(Mτ)` on `Γ₀(4M)`: `θ(Mγτ)θ(τ) = (M/d)θ(γτ)θ(Mτ)`
  (`th3_scale_moebius`), the same for `Ĥ` with `θ³` (`zagierHat_scale_moebius`); the odd theta
  series `oddTh = (θ(τ) − θ(4τ))/2` on `Γ₀(16M)` (`oddTh_scale_moebius`); Jacobi-symbol helpers.
- `OddThetaProduct.lean`: `Π oddTh(aᵢτ) = Σ oddCount·q^D` for four factors (`hasSum_oddTh_four`)
  and the `√D` box for kernel evaluation (`oddCount_eq_sqrt`).

### Bloch groups (`QSeries/Bloch/`)

- `MaresChallenge.lean`: the definitions of `Challenge.lean` of B. Mares,
  *degree-three-ramakrishnan* (github.com/maresb/degree-three-ramakrishnan, commit `d623bac`,
  hexagon:2612.03158; this file is under the Apache License 2.0 of that repository): Mares'
  dilogarithm `complexLi2` (the straight-path integral), Rogers `complexRogers`, Bloch–Wigner
  `blochWigner`, the rational Bloch group `BlochGroup K` (cycles `BlochCycle K` modulo the
  five-term relations), the regulator data `RegulatorData`; the statements of its four theorems
  as `Prop`s `MaresTheorem1` (injectivity and transcendence of the regulator), `MaresCorollary2`,
  `MaresBorel`, `MaresVolumeEq`, not proved here (to be used as explicit hypotheses).
- `MaresCycle.lean`: `1 ∧ x = 0` in `ℂ ⊗_ℚ ℂ` only for rational `x` (`wedgeQ_one_eq_zero_iff`,
  `oneWedgeNegTwo_injective`); one-point cycles `n[z]` with `z = gᵃ`, `1 − z = gᵇ`
  (`single_mem_blochCycle`) and their Neumann–Yang element; given `MaresTheorem1`, a cycle with a
  nonzero Bloch–Wigner volume at some embedding has transcendental regulator representatives
  (`transcendental_of_bwPre_ne_zero`, `transcendental_rogers_single`: `−n·R(s(z))/(4π²)`).

## Licence

MIT, as the rest of the repository (`../../LICENSE`).
