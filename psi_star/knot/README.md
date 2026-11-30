# ψ₁* and the figure-eight knot (`fig8.py`)

Comparison of ψ₁*(e^{2πi/X}) (exact values, addendum-v3 §1) with the Kashaev invariant
J_N = Σ_{n<N} |(q;q)ₙ|², q = e^{2πi/N}, of the figure-eight knot 4₁ (2026-11-26).

- Control: J_N / (3^{−1/4} N^{3/2} e^{Vol·N/2π}) → 1 (1.0056, 1.0028, 1.0014, 1.0007 at N = 100 … 800).
- Same exponential at N = X/2: |ψ₁*(e^{2πi/X})| / J_{X/2} · X = 1.9908, 1.9954, 1.9977, 1.9989 at X = 200 … 1,600,
  tending to exactly 2. So ψ₁* carries the 4₁ volume and the 4₁ torsion 3^{−1/4}, with weight ½ instead of 3/2.
- Different perturbative series: in the common variable the first correction is 0.17641i·t for 4₁ (Zagier's
  11/(72√−3)·h with h = −2t) and (1/4 + i/(18√3))·t for ψ₁*; the imaginary parts differ by a factor of ≈ 5.5.

Reading: ψ₁* is not J_{4₁}(q²) in disguise, but it belongs to the same arithmetic family (regular ideal
tetrahedron, field ℚ(√−3), torsion 3^{−1/4}). Whether it is one of the weight-½ q-series that Garoufalidis–Zagier
attach to 4₁ ("Knots and their related q-series") is not yet checked.

## First-principles derivation of the constants (`phib_asym.py`, `saddle_B.py`)

- `phib_asym.py`: checks log Φ_b(z/2πb) ~ Li₂(−e^z)/ħ + Σ B₂ₙ(½)ħ^{2n−1}/(2n)!·Li_{2−2n}(−e^z), ħ = 2πib², against
  the product formula (errors scale as ħ³, ħ⁵).
- `saddle_B.py`: stationary phase through first order for the four state integrals of addendum-v7, with the exact
  prefactor. It reproduces the saddles (z = 2πi/3, 4πi/3), |c| = (4/3)^{1/4} and all four first-order coefficients
  of addendum-v6 §2 (∓1/24 ∓ i/(18√3)) to 10⁻³², i.e. exactly; nothing fitted. The overall phase agrees up to a
  factor i common to all four, from a square-root branch in the prefactor that was not pinned down.

## The Garoufalidis–Zagier recipe applied to ψ₁* (`gz_recipe.py`, `check_term.py`, `check_term2.py`)

Garoufalidis–Zagier, *Knots, perturbative series and quantum modularity* (SIGMA 20 (2024) 055, arXiv:2111.06645),
§6.3 define the perturbative Φ-series of a (generalized) Nahm sum by writing Pochhammer symbols with their expansion
(6.8), replacing the sum by an integral and expanding formally at the stationary points. ψ₁* = Σ(−1)ⁿq^{n(n+1)/2}(−q;q)ₙ
is not of their form (6.6) (it has (−q;q)ₙ = (q²;q²)ₙ/(q;q)ₙ), but it is one of the "even more general Nahm sums" they
mention, and the recipe applies verbatim:

- `check_term2.py`: for the factor (−q^{n+1};q)∞ the expansion (6.8) is used with Bernoulli argument 0 (checked
  numerically; arguments ±1 fail).
- `check_term.py`: the expansion of log T(n) to first order agrees with the exact summand to O(h²) (10⁻⁹ … 10⁻¹⁰).
- `gz_recipe.py`: the stationary points are x = 2πi/3, 4πi/3 with values −S, −S̄ (S = π²/3 − i·Cl₂(π/3)); at the one
  with value −S̄ the first correction is **1/4 + i/(18√3)**, exactly the growing-sector constant measured in
  addendum-v3 §5.3 and rechecked in `psi_star/v3/check_law.py`; the other gives its conjugate, the decaying sector of
  addendum-v5 §5. So ψ₁*'s perturbative series are the Garoufalidis–Zagier Φ-series of a rank-1 generalized Nahm sum.

## The 4₁ descendants of Garoufalidis–Zagier (`gz_descendants.py`, `gz_controls.py`; Claude Opus, 30 Nov 2026)

Garoufalidis–Zagier, *Knots and their related q-series*, SIGMA 19 (2023) 082, arXiv:2304.09377 (PDF from Mario), §2–§4: the 4₁ knot has two q-series G₀ = Σ(−1)ⁿq^{n(n+1)/2}/(q;q)ₙ², G₁ = Σ(−1)ⁿq^{n(n+1)/2}/(q;q)ₙ²·(E₁ + 2Σ_{j≤n}(1+q^j)/(1−q^j)) with 2i(q̃/q)^{1/24}Z_{4₁}(τ) = τ^{1/2}G₁(q)G₀(q̃) − τ^{−1/2}G₀(q)G₁(q̃) (their (2.11)), and descendants G_j^{(m)} (§4.1: q^{n(n+1)/2+mn} in the summand, 2m added in G₁) with y_{m+1} − (2 − q^m)y_m + y_{m−1} = 0 and det w_m = 2. By the recursion every descendant is a Laurent-polynomial combination of G_j^{(0)}, G_j^{(1)}.

- **Controls** (`gz_controls.py`, log `gz_controls_log.txt`): G₀, G₁ and Ind₄₁ = G₀G₁ agree with the coefficients printed in (2.4), (2.9), (2.13); the recursion (4.1) holds for j = 0, 1; det w₀ = 2; the search below finds the known relations for G₀^{(2)}(q) and G₁^{(2)}(q²). (Reading note: in the text extraction (q;q)ₙ² looks like (q;q)_{2n}; the page image settles it.)
- **Search** (`gz_descendants.py 1000 4 [0|1]`, log `gz_descendants_log.txt`): relations p₀(q)·T(q) = Σ_k p_k(q)·B_k(q^s) with Laurent polynomials of degree ≤ 4, B_k = G_j^{(m)}(q^s), j, m ∈ {0, 1}, s ∈ {1, 2} (72 independent columns), T = ψ₁\*, ψ₀\*, f₁\*, f₀\* times (q;q)^a(q²;q²)^b(q⁴;q⁴)^c, a, b, c ∈ {−2, …, 2}, on 1000 coefficients, modulo 1000003 and 999983: **no relation.**

Reading: within this space ψ₁\* is not a 4₁ q-series. s = 2 is the natural scale (ψ₁\*(e^{2πi/X}) grows like the Kashaev invariant at N = X/2), and the eta factors cover the extra real part π²/3 in ψ₁\*'s exponent. Not ruled out: coefficients that are not Laurent polynomials (theta functions, q^{1/2}-powers), higher degree, other manifolds with the same volume and trace field ℚ(√−3) (the figure-eight sister m003 is the obvious one), and a relation at the level of the asymptotic series only.

- **Why the asymptotic series alone cannot decide this** (30 Nov, before computing it). Near q = 1 the 4₁ module has two series, Φ and Ψ, with coefficients in ℚ(√−3) up to fixed constants. A Laurent-polynomial combination of descendants has the asymptotics α(t)Φ + β(t)Ψ with α, β ∈ ℚ[[t]] (the polynomials evaluated at q = e^{−t}). For any series f with coefficients in ℚ(√−3), solving f = αΦ + βΨ together with its Galois conjugate gives α, β, and they are automatically Galois-invariant, i.e. rational. So matching ψ₁\*'s series to many orders would always succeed: the test only discriminates against a single 4₁ series, and made strict (the same polynomials at all roots of unity) it becomes the exact search above. The coarse invariants are already known: the volume (the same), the real part π²/3 of the exponent (consistent with eta factors), the torsion 3^{−1/4} (the same).
- **The index** (`gz_index.py 500 3`, log `gz_index_log.txt`): products T₁T₂ of two of ψ₁\*, ψ₀\*, f₁\*, f₀\*, times (q;q)^a(q²;q²)^b(q⁴;q⁴)^c (a, b ∈ {−3, …, 3}, c ∈ {−2, …, 2}), against Ind₄₁ = G₀G₁, G₀², G₁² at q and q² with Laurent-polynomial coefficients of degree ≤ 3, on 500 coefficients: **no relation.**
- **Next**, if pursued: m003, and wider coefficient spaces (theta functions as coefficients).

## The sister m003 (`index3d.py`, log `index3d_log.txt`; SnapPy 3.x; Claude Opus, 30 Nov 2026)

- **Data (SnapPy).** m003 and m004 = 4₁ are the two orientable cusped hyperbolic 3-manifolds of smallest volume (Cao–Meyerhoff), each triangulated by two regular ideal tetrahedra (shapes e^{iπ/3}). Complex volumes: m004 2.0298832 + 0·i, m003 2.0298832 + 4.9348022·i (= π²/2, so a nonzero Chern–Simons invariant); H₁(m003) = ℤ/5 ⊕ ℤ. Gluing equations as in the log (SnapPy orders the columns per tetrahedron, (z₁, z₁′, z₁″, z₂, z₂′, z₂″)).
- **3D index** I(0,0) = Σ_k q^{ν·k/2} Π_j I_Δ(−b_j·k, a_j·k) (Garoufalidis, arXiv:1208.1663, Def. 2.3, 2.11). Controls: I_Δ(0,0) = G₀; GZ's rotated Ind₄₁ = Σ I_Δ(k₁,k₂)I_Δ(k₂,k₁) = 1 − 8q − 9q² + 18q³ + 46q⁴ + 90q⁵ (their (2.13)); m004 from SnapPy's data reproduces DGG's I₄₁(0,0) = 1 − 2q − 3q² + 2q³ + 8q⁴ + 18q⁵ + 18q⁶ + 14q⁷ − 12q⁸ − 52q⁹ − 106q¹⁰ (arXiv:1112.5179 (4.18), also printed in arXiv:1604.02688), and I₄₁(1,1) = −q − q² + 2q³ + 7q⁴ + 11q⁵.
- **Finding.** m003 has the **same** I(0,0) as 4₁: with A = (1, 1), B = (−1, −1), ν = 0 its sum is Σ_k I_Δ(k,k)², which is the 4₁ sum. So the index at (0,0) does not distinguish the sisters; they differ in the peripheral data (meridian, longitude) and in the state integral.
- **Why the sisters share their basic q-series.** Under the symmetries of I_Δ (the change of quad type), m003's edge data A = (1, 1), B = (−1, −1) go over into 4₁'s, A = (2, −1), B = (1, −2): both index sums become Σ_k I_Δ(k,k)². The edge equation is what determines the 1-dimensional state integral and its q-series by Garoufalidis–Kashaev's method (*From state integrals to q-series*, arXiv:1304.2705, PDF from Mario; for 4₁ it is I_{1,2} = ∫Φ_b(x)²e^{−πix²}dx with the series g, G of their Corollary 1.7 = GZ's G₀, G₁). So, as far as these data go, m003's G₀, G₁ are 4₁'s (an inference from the edge data, not a computation of m003's state integral). The sisters differ in the peripheral insertions, i.e. in the descendants q^{λn}: λ ∈ ℤ for 4₁ (GZ §4.1), some other lattice for m003 (its peripheral rows, H₁ = ℤ/5 ⊕ ℤ). Garoufalidis–Kashaev's meromorphic index paper (arXiv:1706.08132, §4.3) gives m003's invariant with half-integer powers s^{±1/2} of the meridian variable.
- **The widened search** (`gz_halfint.py 900 3`, log `gz_halfint_log.txt`). At nome q², the scale ψ₁\*'s growth requires, a descendant G_j^{(λ)}(q²) = Σ(−1)ⁿq^{n(n+1)+2λn}/(q²;q²)ₙ²·(…) has integer powers only if 2λ ∈ ℤ. So the basis is widened by λ = ½, 3/2 at q² (with the recursion these span all λ ∈ ½ℤ over Laurent polynomials). Controls: the recursion holds at λ = ½; the integer-λ entries agree with `gz_descendants.py`. 84 independent columns, the same targets and prefactors, 900 coefficients: **no relation.**
- **Reading.** Within this framework neither 4₁ nor its sister m003 has ψ₁\*, ψ₀\*, f₁\*, f₀\* among its q-series (as Laurent-polynomial combinations of degree ≤ 3–4, with eta prefactors). The most likely remaining explanation is the third one of the discussion of 30 Nov: the census series share the arithmetic of the regular ideal tetrahedron (volume 2·Cl₂(π/3), field ℚ(√−3), torsion 3^{−1/4}) without being a quantum invariant of either manifold. Not excluded: coefficients outside Laurent polynomials, much higher degree, and descendants that mix q- and q̃-side insertions.
