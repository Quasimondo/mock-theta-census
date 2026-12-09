# What can be formalised, and in which order

This page sorts the 605 statements of `docs/status-table-v1.md` by what a Lean formalisation of
each would need. The data, one entry per statement, is in [`classification.json`](classification.json).

## The classes

| Class | Meaning | Count |
|---|---|---|
| **A** | Formal, now: an exact identity of formal power series, polynomials or finite sums, a q-difference equation, a finite check at roots of unity, integer matrix arithmetic. Provable with Mathlib and `AxiomMath/RogersRamanujan` plus new definitions. | 188 |
| **B** | Formal, but needs theory that does not exist in Lean: modular transformation laws τ → −1/τ, Appell–Lerch sums, indefinite theta series, Macdonald identities, Bloch groups. | 33 |
| **C** | Analytic: state integrals, Φ_b, Mordell integrals, contours and residues, asymptotics, radial limits, Borel sums, continuation, Maass forms. | 331 |
| **D** | Not a proof target: numerical observations, conjectures, citations of the literature, superseded statements. | 53 |

The column `lean` in the data also follows the declared inputs ("given" in the labels): a
statement of class A whose inputs, transitively, include a statement of class C is
`A-blocked-by-C`. That holds for 4 of the 188 (v73 Proposition U, v169 Observation M46,
v170 Lemma P164 and Theorem 164; the last three rest on v168 Theorem 161, Lemma P162 and
v169 Theorem 162). So **184 statements are formalisable now**, by this reading.

## How it was made, and its limits

- The classes were assigned by AI models (six in parallel, one rubric) from the text of each
  statement, and 21 of them were checked again by hand after a fault in the extraction; four
  were changed. They are a working estimate, not a referee's judgement. A statement can move
  when its Lean proof is attempted.
- The class is that of the **main claim**. Where one part of a statement is of class A and
  the rest is not, the note says so (e.g. v41 Theorem 31, v55 Theorem 37, v92 Theorem 96).
- "Given" lists only what a label declares. A proof labelled "proved" may still use earlier
  results in its text, so a statement of class A may turn out to rest on an analytic result.
  Lean will show this exactly.
- An exact identity whose only proof is analytic is class C even if its statement is formal
  (v96 Theorem 103, v92 Observation M8, v93 M9: the cone sums for k = 1, proved through Maass
  forms). A formal proof of these would be new.
- The early addenda v2–v11 state their results as numbered identities, which the status table
  does not list. Their exact identities, (I), (II) of v2 and (III), (IV) of `docs/twists.md`, are
  class A and are added to the order below.

## What this shows

1. **The "exact layer" of `docs/referee-questions-v1.md` §7 is mostly analytic.** Of the
   foundations named there, Theorem C of v12, Proposition E of v30, Lemma L and Proposition M
   of v35, Lemma U of v31 and Lemma C of v37 are class C: they are about state integrals and
   holomorphic solutions. Only the combinatorial lemmas W, B (v33) and W2 (v37) are class A.
   So the exact layer in that sense cannot be formalised now; its algebraic skeleton can.
2. **The largest formal block is the work on the Maass forms of Bringmann, Lovejoy and
   Rolen** (v99–v158): 125 of its statements are class A, among them the whole chain to
   Corollary 28 (the negative coefficients for every k and every series, through Theorems 145–148).
   Its starting point, Theorem 113 of v105, is proved from Bailey pairs, and Bailey's lemma is
   in the dependency. This is the best candidate for a formally verified result of the project.
3. **The case k = 1 is the exception**: Theorem 103 (v96) is a formal identity proved only
   through Maass forms and period functions. A formal proof of it would be a separate project.

## Formalised

| Statement | Lean | Notes |
|---|---|---|
| Theorem 32 (a)–(d) (v42) | `MockTheta.theorem32_a` … `theorem32_d` in `MockTheta/Theorem32.lean` | Formal power series in ζ over any field with `p = q^{1/4} ≠ 0`, `(q;q)ₘ ≠ 0` (and `2 ≠ 0` for (b)). The limit in the proof of (c) is replaced by a finite identity. The analytic version for complex `|q| < 1` is not done. |
| Theorem 31 (v41): (b) for every J, and the second equality of (a) | `MockTheta.Theorem31.theorem31_b`, `theorem31_a` in `MockTheta/Theorem31.lean` | Theorem 32 (c), (b) evaluated at `ζ = x·r^{1/2}` in the field of formal Laurent series in `r^{1/2}` (X-adic topology), for every `x` with `v x ≤ 1`. Identities of formal power series in `r`; the analytic statement for complex `|r| < 1` is not derived. Not done: the first equality of (a) (the sum over `j`), and (c) (real and imaginary parts). |
| Lemma W (v30) | `MockTheta.lemmaW_v30` in `MockTheta/Stage1.lean` | Power series in `y` over a field, `r = p⁴`. Its second identity is Theorem 32 (c). |
| Lemma P47 (v78) | `MockTheta.lemmaP47_whole` (parts `lemmaP47`, `lemmaP47_O`, `lemmaP47_bilateral`) in `MockTheta/Stage1.lean` | F: power series in `z` over any commutative ring (general `y`: `fam_functional_eq`). O: power series in `w = 1/z` over a field, with `q ≠ 0`, `(−q;q)_n ≠ 0`, `2 ≠ 0`. F − O: its coefficients over ℤ satisfy `a_n = qⁿ(1 + qⁿ)a_{n−1}` (the equation without the 1). |
| Proposition C1 (v29) | `MockTheta.propositionC1` | In any commutative ring with a ring endomorphism `σ` for `z ↦ zq`: the proof uses only `L·h = 0`, `L·F = 1`, so it covers the bilateral series `B`. |
| Proposition C2 (i) (v29) | `MockTheta.propositionC2_i` | Algebra; parts (ii)–(iv) (bilateral series, Rogers' false theta identity) are not done. |
| Proposition H (v39), all parts | `MockTheta.propositionH` in `MockTheta/Law.lean` | For any involution `σ` of any set (not only `τ ↦ −1/τ` on a half-plane), `M` with values in any algebra over a field of characteristic 0 acting on a vector space. |
| Proposition X (v38), all parts | `MockTheta.propositionX` | (i) with the principal branch of `τ^{−1/2}`; (ii), (iii) from Proposition H (E = ±1), for any matrix `𝒮` with `𝒮² = 1`. |
| Lemma P70 (v93) | `MockTheta.lemmaP70` | From Proposition H (E = −1). |
| Lemma P16 (v61), finite identity | `MockTheta.lemmaP16_finite` in `MockTheta/Stage3Finite.lean` | The recursion of W_i and its iteration to every I, in any commutative ring. The limit I → ∞ (bounded Y) is not done. |
| Lemma P68 (v92) | `MockTheta.lemmaP68` | Over a field with (Q)_m ≠ 0; by the q-binomial theorem and the vanishing factor (Q^{−N};Q)_n = 0 for n > N (no generating functions). |
| Lemma P69 (v92) | `MockTheta.lemmaP69` | All claims except "preserve the summand of P", which is the preserved form 3X² − 5Y² and parity. |
| Proposition N (v28), (N1), (N2), (N4), (N5) | `MockTheta.PropN.propN_N1`, `propN_N2` in `MockTheta/PropN.lean`; `propN_N4`, `propN_N5` in `MockTheta/PropN45.lean` | Infinite sums in the field of formal Laurent series in q (X-adic topology); double sums over ℕ × ℕ (ℤ × ℕ for N4), unordered. Euler's identity and the Jacobi triple product (for Gauss's θ₄ = Σ(−1)ⁿq^{n²}, `hasSum_gauss`) from AxiomMath/RogersRamanujan. (N3) not done: it needs identities (I), (II) of v2. |
| Lemma P14 (v60), formal version | `MockTheta.PropN.lemmaP14` in `MockTheta/LemmaP14.lean` | In Laurent series in p, for coefficients with v(c_m) ≤ 1 (the formal analogue of v60's growth bound \|c_m\| ≤ C·K^m). The analytic statement is not formalised, so it is tagged as a part. |
| Theorem 42 (v60), (I3) | `MockTheta.PropN.theorem42` in `MockTheta/Theorem42.lean` | Identity in Laurent series in p (inner sum over m > n written with an `if`). Uses Lemma P14, Gauss's alternating q-binomial sum (`ForMathlib/GaussAlternating.lean`) and Euler's (−p;p)∞(p;p²)∞ = 1. The analytic statement for \|p\| < 1 is not formalised (both sides are power series convergent there). |
| Lemma P15 (v61) | `MockTheta.V61.lemmaP15` in `MockTheta/Theorem44.lean` | The three recurrences L(n) = 0, L(Υ) = τ̂, L(Ψ) = σ, as identities of Laurent series in p (θ_j written as 1 + 2Σ_{n=1}^{j}(−1)ⁿp^{−n²}). |
| Lemma P16 (v61), limit | `MockTheta.V61.lemmaP16_limit` | The limit I → ∞, under formal bounds v(Y_i) ≤ 1, v(Ψ_i) ≤ exp(i² − i) (counterparts of "Y bounded" and v61's bound on Ψ); tagged as a part. The finite identity is `lemmaP16_finite`. |
| Theorem 44 (v61), (I2−) and (I2+) | `MockTheta.V61.theorem44` (bundle), `theorem44_minus`, `theorem44_plus` | Identities of Laurent series in p. Proof as in v61: P15, the P16 limit, the geometric double sum, and Z = 0 by regrouping along s = j + k and the q-binomial theorem (1;Q)_s = 0. |
| Lemma P36 (v72), (i)–(iii) | `MockTheta.V72.lemmaP36` (bundle), `lemmaP36_i`, `lemmaP36_ii`, `lemmaP36_iii` in `MockTheta/LemmaP36.lean` | Laurent series in Q^{1/4} over a field with I² = −1 and 2 ≠ 0. (i) is Theorem 32 (c) evaluated at ζ = i, split into even and odd parts, with det[U₊, U₋] = Q; (ii) tail-sum identities with τ_n; (iii) the frame algebra (stated doubled, without ½) and the expansions of 𝒯₁(±i), 𝒯₀(±i). |
| Lemma P37 (v73) | `MockTheta.V73.lemmaP37` in `MockTheta/LemmaP37.lean` (core: `nu_eq`, any `Q` with v(Q) ≤ exp(−1)) | Laurent series in Q^{1/4} (Q = pp⁴). ν₀ = (Q;Q²)∞h_e, ν₁ = (Q;Q²)∞Q^{−1/4}h′_o, and 𝐧 = (Q;Q²)∞·U₊. Euler in the base Q², regrouping by antidiagonals, and (RS) Σ_k [n;k]_{Q²}Qᵏ = (−Q;Q)_n. |
| Lemma P38 (v73), (i)–(iii) | `MockTheta.V73.lemmaP38` (bundle) in `MockTheta/LemmaP38.lean`; `lemmaP38_ii_tendsto` for the limits | Laurent series over a field in any base Q with v(Q) = exp(−d), d > 0 (`IsBase`; Q = pp⁴ is one). (i) the recurrences L(ν) = L(Υ) = 0, L(Ψ) = σ; (ii) the limits as explicit X-adic error bounds (and as limits); (iii) the three Casoratians, via the finite identity, Z = 0 (q-binomial theorem at a = 1) and the alternating sums Λ, 𝒮. |
| Lemma P39 (v73) | `MockTheta.V73.lemmaP39` in `MockTheta/LemmaP39.lean` (steps: `kk_eq_sum`, `weighted_omg`, `euler_odd_gen`) | Laurent series in Q^{1/4} (Q = pp⁴). 𝔨 = −(−Q;Q)∞Λ, ν₀Ψ₁ − ν₁Ψ₀ = (−Q;Q)∞ − 2𝔨, and = 2Y when 2 ≠ 0 in K. Summation by parts with τ_{2l−1} − τ_{2l+1} = Q^{l(2l+1)}/(Q;Q)_{2l+1}, the weighted double sum of P37 with ω_l, G_{n+1} = (−Q;Q)_n, Euler. |
| Theorem 72 (v76), (a) second statement and (b) for ν | `MockTheta.V76.theorem72_a_nu`, `theorem72_b_nu` in `MockTheta/Theorem72.lean` | Laurent series in a base Q with v(Q) = exp(−d). ν_i for all i ∈ ℤ (`nuZ`), with 1/(q;q)_n = 0 for n < 0 (`invPoch`). Proof by recurrence instead of the generating function: both sides solve qⁱS_i = S_{i+1} − S_{i+2} on ℤ and agree at i = 0, 1 by Lemma P37. Not done: the generating functions (a), (c), the Υ part of (b) and (d) (whose base case i = 0, 1 is Proposition U). |
| Lemma P88 (v107), Schur's identities | `MockTheta.V107.lemmaP88` in `MockTheta/Schur.lean` | In a field with q ≠ 0; sums over n ∈ ℤ as `finsum`; [L; c] with c ∈ ℤ (`gb`), Pascal's rules (P1), (P2) for all c. The cancellations of v107 (n = 2m against 2m ± 1) as telescoping sums over ℤ. The ℤ[q] version (K = ℚ(q)) not formalised. |
| Lemma P87 (v107), (a) and (b) | `MockTheta.V107.lemmaP87` in `MockTheta/Schur.lean` (parts `lemmaP87_a`, `lemmaP87_R00` … `lemmaP87_R11`) | Same setting as P88. (a) by P(N+1) = P(N) with the telescoping of P88; (b) by the split λ = −2n, −2n−1, the symmetry of [L; c], (P3) and shifts of the summation index. |
| Lemma P84 (v105), whole | `MockTheta.V107.lemmaP84` in `MockTheta/SchurForms.lean` | From Lemma P88 (`lemmaP88`): parity split of Schur's sums and Pascal's rules; (O1′), (O2′) with a telescoping shift. Field `K`, `q ≠ 0`. |
| Lemma P82 (v104), whole | `MockTheta.V107.lemmaP82` in `MockTheta/SchurForms.lean` | From Lemma P88: (P3) termwise for (E1), (E2); reflection [L; c] = [L; L−c] and n ↦ −n, −n−1 for (O1), (O2). Field `K`, `q ≠ 0`. |
| Theorem 115 (v105), whole | `MockTheta.V104.theorem115` in `MockTheta/Characters.lean` | In `K⸨X⸩` at `q = X`. Cauchy's summation `Σ q^{n(n+N)}/((q)ₙ(q)_{n+N}) = 1/(q)∞` proved here (`cauchy`: Euler plus the finite q-binomial theorem on antidiagonals); then Lemma P84, interchange of sums over `ℕ × ℤ`, reindexing of theta sums. |
| Theorem 112 (v104), whole | `MockTheta.V104.theorem112` in `MockTheta/Characters.lean` | Same setting and method as Theorem 115; Lemma P82 for the first two rows, Schur's identities split by parity (`schur_e2`, `schur_D2`, `schur_e1`, `schur_D1`) for the last two; the third row with `i ↦ i + 1`. |
| Theorem 118 (v107), whole | `MockTheta.V104.theorem118` in `MockTheta/Characters.lean` | Rogers' identities `(q)∞z_{ab} = T_a` in `K⸨X⸩` at `q = X`; Lemma P87 (b), Cauchy's summation, interchange with `3n` (`hasSum_swap3`). The product form of `T_a` (quintuple product) is not formalised. |
| Lemma P83 (v104), whole | `MockTheta.V104.lemmaP83_whole` (value at `x = 1`: `lemmaP83`) in `MockTheta/LemmaP83.lean` | In `K⸨X⸩` at `Q = X`. The identity for all `x` in the variable `y = x²`: `e(y)e(Qy) − Qy·o(y)o(Qy) = 1` as power series in `y` (`E(x) = e(x²)`, `O(x)O(rx) = Qx²o(x²)o(Qx²)`, no quarter powers), by v104's functional equations (`PowerSeries.rescale`); then Cauchy products at `y = 1` for `z₀₀z₁₀ − Q·z₀₁z₁₁ = 1`. |
| Theorem 111 (v104), whole | `MockTheta.V104.theorem111` in `MockTheta/Theorem111.lean` | The double sums `R_{2,ℓ}`, `R^{(3)}_{2,ℓ}` (as quoted in v104 from v101 §1) for any sequence `u` with `v(u_κ) ≤ 1`, in `K⸨X⸩` at `Q = X`; the double sum as an unordered sum over `ℕ × ℕ`, split by the parity of `j` into two products (`hasSum_collapse`). That the `u_j` are the lattice values, and Observation M11, are not part of it. |
| Corollary 8 (v104), table and products | `MockTheta.V104.corollary8` (table), `corollary8_products` in `MockTheta/Theorem111.lean` | `(Q)∞𝒜*`, `(Q)∞ℬ*` with `𝒜* = R(a)`, `ℬ* = R(b)` as in v103, from Theorems 111 and 112; `(Q)∞²𝒜*`, `(Q)∞²ℬ*` as sums of products `T_a·N(r, s)` with Theorem 118. "Modular functions" and the theta identities (M14) are not formalised. |
| Theorem 113 (v105), whole, (i) and (ii) | `MockTheta.V105.theorem113` (whole), `MockTheta.V128.theorem113_closed` (whole, weights of Lemma P104), `theorem113_i`, `theorem113_ii` (end cases `theorem113_A1`, `theorem113_B1`) in `MockTheta/Theorem113.lean` | In `K⸨X⸩` at `q = X`. The γ-identities of Bailey's lemma at `ρ₁ = q^{1+j}` and `ρ₁ → 1` (D1) are proved, from one ₁φ₁-type summation (`hasSum_T`: Euler's formula and `Σ_s [N; s](b)_s b^{−s} = b^{−N}`) and an interchange of sums (`transfer`). `φ_α`, `ψ_m` are any Laurent polynomials with the defining property (hypothesis at `x = qⁿ`); their existence (D2) is discharged by Lemma P104 in `theorem113_closed`. `β_n` is defined from the `α_n` of Lemma 3.1 of the paper by the Bailey relation; `β_n = H_n` (Lemma 3.1) is not formalised. Toward it: the steps of Lovejoy 2014 §3 (the change of base of Bressoud–Ismail–Stanton, the dual pair, Lovejoy's lattice with `b → 0`, the step of Agarwal–Andrews–Bressoud with `ρ = σ = √q`) are proved over any field with `q` not a root of unity in `MockTheta/LovejoyPairs.lean` (untagged), and assembled into Lovejoy's Theorem 1.1 (i) as a pair relative to `q` (`lovejoy_i`); `β2_eq` shows that `β2 k ℓ` (`ℓ ≤ k`) is the `β` built step by step from the unit pair. What remains is the expansion of that `β` into `H_n` ((1.8) → (1.1)). |
| Lemma P104 (v128), part: existence | `MockTheta.V128.lemmaP104_φ`, `lemmaP104_ψ` in `MockTheta/LemmaP104.lean` | In `K⸨X⸩` at `q = X`, at the points `x = qⁿ`; the identities behind them (`Sφ_eq`, `Sψ_eq`) hold for any `x ≠ 0`, `q ≠ 0` in any field. Proof as in v128: the q-binomial identity (∗) (`qChoose_star`), the three-term recurrences of the coefficients, and one recurrence for the Newton sums (`newton_rec`). Uniqueness (Step 3) not formalised. |
| Lemma P126 (v149), part: (i), (ii) for `j ≥ 0`, `−m < j < 0` and the other parity, (iii) for `j ≥ 0` | `MockTheta.ZS.hasSum_Θ`, `CT_Θ_H` in `MockTheta/ZSeries.lean`; `CT_Θ_H_neg`, `CT_Θ_H_odd`, `lemmaP126_iii` in `MockTheta/MomentsK1.lean` | In `K[z, z⁻¹][[s]]` = `K[T;T⁻¹]⟦X⟧` (coefficientwise topology; `Q = s²`), the ring of v148–v153; `CT` is the constant term in `z`. (i) from the library's Jacobi triple product (which needs only `Q` topologically nilpotent and `ab = Q`); (ii) with the q-binomial theorem; the vanishing for `0 < −j < m` through the injective map to `K⸨X⸩`, where `(Q^{1−t}; Q)_m = (Q^{−t}; Q)_m = 0`. Not formalised: (ii) for `j ≤ −m`, (iii) for `j < 0` (negative powers of `Q`). First block of the way to Corollary 28 (`docs/lean-hints.md` §1). |
| Lemma P123 (v148), part: (i) | `MockTheta.ZS.lemmaP123_i` in `MockTheta/LemmaP123.lean` | In `K[z, z⁻¹][[s]]`, `Q = s²`: `(Q²; Q²)∞·Θ·E = (1 − z⁻²)·S₁·S₂` with the two theta series as `HasSum`; the division by `(Q²; Q²)∞` is written as a product. |
| Lemma P123 (v148), part: (ii) | `MockTheta.ZS.lemmaP123_ii` in `MockTheta/LemmaP123.lean` | `θ_N = τ(N) − τ(N − 2)` for all `N` and `θ_{−N} = θ_N`, from (i), the Jacobi triple product and Euler's pentagonal theorem of the library. The listed values `θ₀, …, θ₅` are not stated separately. |
| Lemma P124 (v148), part: (i), the recurrence | `MockTheta.ZS.lemmaP124_i` in `MockTheta/MomentsK1.lean` | In `K[[s]]`, `Q = s²`, `γ_n = Σ_{j<n} Q^{j(n−1−j)}`. The generating-function form of (i) and (ii) (Kronecker's identity, not needed for Corollary 28) are not formalised. |
| Lemma P127 (v149), part: (i), (ii), (iii) | `MockTheta.ZS.hasSum_xm`, `lemmaP127_ii`, `lemmaP127_iii` in `MockTheta/MomentsK1.lean` | In `K[z, z⁻¹][[s]]`, `x_m = s^m·CT[Θ·H_m·L(sz)]` with `L(sz) = Σ γ_n sⁿzⁿ`. (ii) through the identity (C) (`identC`, over a field, and `identC_X`) and a summation by parts with `HasSum`; (iii) as a sum over pairs grouped along antidiagonals. Not formalised: that `x_m` has integer coefficients. |
| Lemma P128 (v149), part: (ii) | `MockTheta.ZS.lemmaP128_ii` in `MockTheta/LemmaP129.lean`; the steps in `MockTheta/ThetaE.lean` | In `K[z, z⁻¹][[s]]`, `E = 1/((sz; Q)∞(s/z; Q)∞)` with the library's `bInv`; `ỹ_κ = s^κ·CT[Θ·E·H_κ·L(sz)]`. In place of the q-Mehler formula (i) (two variables, not formalised) its coefficient of `w^κ` at `t = s`, `u = sw`: `E·s^κH_κ = Σ_i [κ; i]Q^{κ−i}A_i`, `A_i = Σ_l s^{i+l}H_{i+l}/(Q)_l` (`E_mul_H`), by induction from the q-Hermite recurrence, the Rogers–Szegő series of `E` and the recurrence of the `A_i`. |
| Lemma P129 (v149), whole | `MockTheta.ZS.lemmaP129` in `MockTheta/LemmaP129.lean` | In `K[[s]]`, `Q = s²`, `v`, `c` any power series in `s`. The addendum's proof: `D`, `T` on `K[[s]][[w]]`, `e = Σ Q^κw^κ/(Q)_κ` with inverse `(Qw; Q)∞`, `D(eV) = e(D + QT)V`. |
| Theorem 144 (v149), part: (γ) | `MockTheta.ZS.theorem144_γ` in `MockTheta/LemmaP129.lean` | `ỹ_{κ+2} = Q^{κ+2}(ỹ_κ + 2) + Q·ỹ_{κ+1}` from Lemmas P127 (ii), (iii), P128 (ii), P129 with `c = −2`, through `G_{i+2} + Q^{i+2}G_{i+1} − Q^{i+2}G_i = 2Q^{i+2}(Q)_i` (`Gp_rel`). (α), (β) are Lemma P130; the whole theorem is `theorem144`. |
| Lemma P130 (v149) | `MockTheta.ZS.lemmaP130` (parts `lemmaP130_α`, `lemmaP130_β`) in `MockTheta/LemmaP130.lean` | In `K[[s]]`, `Q = s²`, `K` a field with `2 ≠ 0`; `P₁ = 𝒩⁻_{(3,1)}`, `P₃ = 𝒩⁻_{(1,1)}` as `tsum` over `(ν, n′) ∈ ℤ²` with the weight `½` on the edge (`Nminus`); the double sums as `HasSum` over `ℕ × ℕ`. The folding is an injection into the points `(X, \|Y\|)` with a flag for `a < b`. |
| Theorem 144 (v149) | `MockTheta.ZS.theorem144` in `MockTheta/LemmaP130.lean` | `u_{−κ} = −½·ỹ_κ` for every `κ`, with `u` defined from the cone sums and the three-term relation (`uK`), `K` a field with `2 ≠ 0`. From (γ) and Lemma P130. |
| Lemma P134 (v150) | `MockTheta.RS.lemmaP134` in `MockTheta/LemmaP134.lean` | In `K[[s]]`, `Q = s²`, `K` a field with `2 ≠ 0`, for all `k ≥ 1`, `0 ≤ j ≤ k`, `1 ≤ ℓ ≤ k` (`P = 2k + 1`, `α = P − 2j`, `β = P − 2ℓ`); `𝒩⁻` with `p = 2k + 3`, `p′ = P` as `tsum` over `ℤ²` (`NminusG`, which is `Nminus` for `k = 1`), `b_β` with its exponent as `((m + 1)² − ℓ²)/P + ℓ − 1` (`bβ`). The folding as for Lemma P130, with the residues of `m + 1` mod `P`. Remark 3 is not stated. |
| Lemma P135 (ii) (v151) | `MockTheta.RS.lemmaP135_ii` in `MockTheta/LemmaP135.lean` | In `K[z, z⁻¹][[s]]`, `Q = s²`, `K` a field with `2 ≠ 0`; `μ_{N,κ} = CT[Θ·H_κ·z^N]` (`μ`), `[κ; (κ+t)/2]` as `gb` (0 off parity or for `|t| > κ`), `1/(Q)_κ` as `Pinv`; the sum written over `κ ≤ |N|` (the rest vanish by the first statement). Via orthogonality of the `H_κ` against `Θ` and the expansion `z^N + z^{−N} = Σ_κ μ_{N,κ}H_κ/(Q)_κ` (`expand_z`). (iv) not yet. |
| Lemma P135 (i) (v151) | `MockTheta.RS.lemmaP135_i` in `MockTheta/LemmaP135.lean` | In `K((s))`, `Q = s²`, `K` any field, `1 ≤ ρ ≤ k`; `X̃_κ(r, ρ)` written directly at `1/Q` (`Xt`, the finitized character of v143), `Y_κ(r, ρ)` (`Y`), both as sums over `|j| ≤ κ + |r| + |ρ|` (the other terms vanish: `Xt_win`, `Y_win`). The identity for `κ ≡ ρ − r mod 2`; for the other parity both are `0`. Integer coefficients as `Y = P(Q)`, `P ∈ ℤ[q]`. Via `[n; m]_{1/q} = q^{−m(n−m)}[n; m]_q` (`qChoose_inv`). |
| Lemma P135 (iii) (v151) | `MockTheta.RS.lemmaP135_iii` in `MockTheta/LemmaP135.lean` | In `K[z, z⁻¹][[s]]`, `Q = s²`, `2 ≠ 0`, `1 ≤ ρ ≤ k`; `ϑ_ρ` as a `tsum` over `ℤ` (`ϑ`, with `hasSum_ϑ`), `G_{r,ρ}` (`G`); the coefficient of `z^N` as `CT[G·z^{−N}]`, `G(1/z) = G(z)` for the coefficients; sum over `κ ≤ |N|`. |
| Lemma P136 (v151) | `MockTheta.RS.lemmaP136` in `MockTheta/LemmaP136.lean` | In `K[z, z⁻¹][[s]]`, `Q = s²`, `K` any field, `1 ≤ ℓ ≤ k`; `N^{(k)}(ρ, σ)`, `J`, `B_β` as `tsum`s over `ℤ` (`Nk`, `J`, `Bβ`; `b_β` of v150), `(Q)∞C_{ℓ,ρ}` as `Cco`, `C_{ℓ,ρ}` as `Cm`; `J = (Q)∞/E` as `J·E = (Q)∞` (from the Jacobi triple product of the library). The proof by coefficients of `z^d`: `b_β` split into the progressions `m + 1 ≡ ±ℓ mod P`, matched with the two halves of `N^{(k)}` by `n = t ∓ j`, and cancelling by a reflection for `d ≡ 0, k + 1 mod 2(k+1)`, instead of the function `S(c)` of the text. |
| Lemma P137 (v151), and its parts (i), (ii), (iii) | `MockTheta.RS.lemmaP137`, `lemmaP137_i`, `lemmaP137_ii`, `lemmaP137_iii` in `MockTheta/LemmaP137.lean` | `K` a field with `2 ≠ 0`, `Q = s²`; `𝔑_{r,ρ}` as a `tsum` in `K((s))` (`frakN`), with `u_{−κ}` the lattice values `uK` of Theorem 144 and `X̃` as `Xt`; sums in `K[[s]]` carried to `K((s))` by `hasSum_coe`. Lemma P119 (a) is not used as a hypothesis: the order `ord u_{−κ} ≥ κ` is proved for `uK` (`dvd_uK`), and the convergence of the `(κ, N)` family comes from the coefficients of `z^N` in `E·L(sz)` having order `≥ |N|` (`IsCone`). The sum over `n ≥ 1` is written from `n = 0` (`γ₀ = 0`); (iii) with the double sum `famR` over `ℕ × ℕ`. |
| Theorem 146 (v151) | `MockTheta.RS.theorem146` in `MockTheta/LemmaP137.lean` | `K` a field with `2 ≠ 0`, `1 ≤ ℓ ≤ k`, `1 ≤ r ≤ k + 1`; in `K((s))`, `C_{ℓ,ρ}` as `Cm`, `𝒩⁻` as `NminusG` of Lemma P134. From Lemma P137 (iii) and Lemma P134 with `j = r − 1`. |
| Lemma P138 (v152), and its parts (i), (ii) | `MockTheta.V152.lemmaP138`, `lemmaP138_i`, `lemmaP138_ii` in `MockTheta/LemmaP138.lean` | `Q ≠ 0`, `x ≠ 0` in any field; `ψ̃_r` is the closed form of Lemma P104 at `q = 1/Q` (`psiT`), as a function of `x`. (i) from the recurrence of the coefficients of Lemma P104 (`Bψ_rec`) and `(x⁻¹ + qx)f_r(x) + (1 − qx)f_r(qx) = f_{r+1}(x) + (q^{r+1} + q^{−r})f_r(x)` for `f_r = x^{−r}(qx)_r`. (ii) as in v152 (the generating function and the telescoping, in `F((w))`), except that `T = Σ_n T_n` is read off from the generating functions of the columns of the coefficients `B_{r,n}` rather than from the values `ψ̃_r(Q^{−n})`; `γ_{n+2} = Qⁿγ_n + 2` reproved for the finite sums (`γg_rec`), Lemma P124 not used. |
| Lemma P139 (v152), and its parts (i), (ii), (iii) | `MockTheta.V152.lemmaP139_i`, `lemmaP139_iii` in `MockTheta/LemmaP139.lean`; `lemmaP139_ii`, `lemmaP139` in `MockTheta/Theorem147.lean` | (i), (iii) over any field with `s` a unit, `Q = s²`; `Λ_v` as `Lam`, `ψ̃_r` as `psiV`, `Sym` in the basis `H_κ` as polynomials in `Y`, `ζ`, `𝒰_r`, `P_r` as `zeta`, `calU`, `Pop`. (iii) by a direct induction on `Λ_v[ψ̃_r·τf]` (no separate `W_r`, `c_r = d_r`). (ii) `τ(ζf) = 𝐙τf` over any field; `ζ` is multiplication by `z + 1/z` on the `H_κ` of v149 (`Hsum_zetaA`) and `(τf)(Q) = ½CT[Θ·E·f]` in `K((s))` with `2 ≠ 0`. The whole lemma stated in `K((s))`. |
| Theorem 147 (v152) | `MockTheta.V152.theorem147` in `MockTheta/Theorem147.lean` | `K` a field with `2 ≠ 0`, `1 ≤ ℓ ≤ k`, `1 ≤ r ≤ k + 1`; in `K((s))`. `𝔐_ρ[ψ_r]` as `frakM` (sum over `κ`, with `u_{−κ}` replaced by `Λ_u[xᵏψ̃_r]`; lattice values of positive index from the three-term relation, `uZ`); `𝒩⁻` as `NminusG`, the polynomial as `γ (r − ℓ)`. `rule(B_α) = Σ_ρ C_{ℓ,ρ}𝔐_ρ[ψ_r]` (Corollary 21 (a) of v144) not formalised. |
| Lemma P140 (v152), parts (i), (ii) | `MockTheta.V152.lemmaP140_i`, `lemmaP140_ii` in `MockTheta/LemmaP140.lean` | Over any field, `q = 1/Q` and `s` units, `Q = s²`. (i) `m_{n−2}` as `mV q n` in `R[x′, x′⁻¹]`, built from the `A_φ` of Lemma P104; `F(x′) ↦ F(x′/Q)` as `sb q`. (ii) for every `v` with the three-term relation (`IsSol`), with `n = j + 1`: `m_j(x/Q)` as `mX s (n+1)`, `U_{j+1} − U_j` as `Ud n`, `τ″` as `tau2`, the sum of the `m_i(1/Q)·Σ(U_{j−1−i}f)` as `Kc`. `Sym` in the basis `H_λ` as polynomials, as in Lemma P139. |
| Corollary 9 (v105), whole, `A_α` and `B_α` | `MockTheta.V105.corollary9` (whole), `corollary9_A`, `corollary9_B` in `MockTheta/Corollary9.lean` | In `K⸨X⸩` at `q = X`. `A_α = −𝒩⁺ − Σ_{i=1}^{d−1}q^{−i(d−i)}`, `B_α = 𝒩⁺ + Σ_{i=0}^{e}q^{−i(e−i)}` with `𝒩⁺` the cone sum over `ℤ²`, from Theorem 113 as formalised (same caveats: `φ_α`, `ψ_m` by hypothesis, `β_n = H_n` not formalised). The set comparison (D4) of the Hecke domains with the cone is proved for all `k` (`cone_iff_A`, `cone_iff_B`). |
| Theorem 114 (v105), whole | `MockTheta.V105.theorem114` in `MockTheta/Theorem114.lean` | `rule(A₃(2, 1)) = z₀₁𝔴₊ − Q⁻¹z₀₀𝔴₋`, `rule(A₃(2, 2)) = −z₁₀𝔴₊ + z₁₁𝔴₋` for any sequence `u` with `v(u_κ) ≤ 1`, in `K⸨X⸩` at `Q = X`; the rule of `A₃` is the double sum of Theorem 111 with `Q^j u_j` for `Q^{j−1}u_{j−1}` (`RA3`), and the statement follows from Theorem 111. The lattice values and M15 are not part of it. |
| Lemma P89 (v109), whole | `MockTheta.V109.lemmaP89` in `MockTheta/LemmaP89.lean` | `H_n(2, ℓ; 0; q)` bilinear in the even and odd parts of `ω` at `−q^{n+1}`, in `K⸨X⸩` at `q = X`, with the quarter powers divided out and `E(1), O(1), E(r), O(r)` written as Rogers' series. `H_n(2, ℓ; 0)` in the form `Σ_m q^{m²+m}[n+m+χ; 2m+χ]` of the proof (and `[n+m+χ; n−m]`); (1.1) of the paper is not formalised. The proof: q-binomial theorem for `[n+m+χ; c]` (also `m > n`), then the parity split of Theorem 111. |
| Lemma W (v33) | `MockTheta.lemmaW_v33`, `lemmaW_v33_word` in `MockTheta/Words.lean` | All claims of the step, including positivity and the two moduli (as matrix identities), and the iterated word with all `m_j ≥ 1`. |
| Lemma W2 (v37) | `MockTheta.lemmaW2`, `lemmaW2_word` | The step, and the iterated word with `n_j ≥ 1` in the middle and both forms of every partial product positive where `Cx + D > 0`. |

## Order

Each stage uses only what the earlier stages provide.

1. **The family as formal series.** Define 𝔉(z, y; q), H, 𝒯_y over formal power series (with
   q = p⁴ for the quarter powers). Theorem 32 (v42) and its special case Theorem 31 (v41);
   Propositions C1, C2 (v29); Lemma W (v30); Lemma P47 (v78), the functional equations.
2. **Finite lemmas.** Lemmas W, B (v33), W2 (v37); Observation W, Proposition X (v38);
   Proposition H (v39); Lemma P70 (v93). Integer matrices, words in SL₂(ℤ), finite algebra at
   roots of unity.
3. **Identities of ψ\* and of the family below the axis.** (I), (II) of v2, (III), (IV); Proposition
   N (v28); v60–v63 (Lemma P14, Theorems 42–44, Proposition B, Corollary B); v72–v78 (Lemmas
   P36–P39, P43, Theorems 72, 73, 76, Proposition V); Theorem 86 (v85); v89–v92 (Lemmas P62,
   P64, P65, P68, P69, Theorems 94–96 in their formal parts). Needs theta functions as formal
   series, which the Jacobi triple product of the dependency provides.
4. **The Maass forms of Bringmann, Lovejoy and Rolen.** From Theorem 113 (v105, Bailey pairs)
   through the arrays of v137–v140 (Theorems 131–135) to Theorems 145–148 and Corollary 28
   (v150–v153). Its own order is the chain of `docs/blr-components-theorems-v1.md` §0.3.
5. **The classes of the rank-2 census and later addenda.** v159–v175 (Lemmas P155–P159,
   P163, P169, Theorems 153–157, 172, Corollary 32) and v182–v187 (Lemmas P176, P181–P183,
   Theorem 192).

Statements of class B are left until the theory they need exists, in Mathlib or here; class C
and D are out of scope.
