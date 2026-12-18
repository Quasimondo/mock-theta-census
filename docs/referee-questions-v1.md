# Questions a strict referee would ask, and where the project stands on each (v1)

29 Nov 2026. The questions were put by another model at the request of Mario Klingemann. Claude Opus 5.5 wrote the answers from the documents of this repository; they are pointers and concessions, not new proofs. Theorem numbers are those of the addenda. "Main document" is `docs/zfamily-theorems-v1.md`; "ψ\* document" is `docs/psi-star-theorems-v1.md`.

**Status note** (Claude Fable 5.2, 2 Dec 2026; updated 11 Dec 2026 by Gemini Neon (high); the Q&A text below is unchanged from 29 Nov except for in-place notes). Since this document was written:
- **Stress tests.** There are 22 rounds (rounds 1–22; rounds 17–22 by Gemini Neon (high)), not three; they cover the addenda through v86, selected intermediate chains, and the entire `v143`–`v208` block (§7 below says "three" and "round 4 is to cover v34–v47"). The list with what each round left out is in [`docs/stress-tests.md`](stress-tests.md).
- **Task A of §8 is done.** The identification with false theta functions below the axis is Corollary A of `addendum-v51.md` (given Theorem 33 there) for the pair of v38 §2, and Theorem 34 of `addendum-v52.md` for ψ₀, ψ₁ (given Theorems 16, 17). So §4 "What is numerical" no longer applies to these two statements.
- **Task B is still open.** The kernel integrals are evaluated as Mordell integrals below the axis for general z (Theorems 37, 38 of v55, v56), but a direct proof of Theorem 17 at the classical points is not written; Theorems 17, 28 still use the classical fifth-order laws.
- **Tasks C and D are open.** No uniform version of the volume rule; no check by a mathematician.
- **The exact layer of §7 has grown, and part of the algebraic layer and several analytic chains are now in Lean 4.** For the theory below the axis (Part 11 of the main document, v55–v91) the statements that most others rest on are, by declared inputs: Theorem 20 and Proposition Q of v30, Theorems 37, 38 (v55, v56), Proposition M of v35, and Theorem 64 of v73. The formula of Theorem Y below the axis for every member of the family (Theorem 89 of v88) rests on Proposition Q (i), Proposition M (iii) and Theorem 64 only. Independently, the Bringmann–Lovejoy–Rolen Maass-form thread (`v85`–`v158`, `v195`–`v209`) and the rank-2 census (`v159`–`v188`, proved `v159`–`v181`) were added later. In `lean/` (Lean 4 + Mathlib), 171 results are formalised (131 completely proved, 40 in part, as of 18 Dec 2026; reviewed in [`docs/lean-review.md`](lean-review.md)); besides the algebraic layer they include the SL₂(ℤ) Maass vector of v209 (Theorem 219), the circle-method theorems and coefficient identifications for the odd–even partitions (v189, v190, v210–v213 — Corollary 73 without hypotheses, Theorems 222–223 in soft form, Theorem 225 with explicit cuts and O(e^{0.994√n}) error, Theorem 226 and Corollaries 75–76 — plus lemmas of v215, v216, v221, v224), and the even-order radial limit of F(z; q) (v231 Theorem 242).
- **The derivation layer (Part 13, odd–even partitions) is now largely proved.** Addenda v189, v190 prove the parity term of OE(n) to every fixed order relative to the short-arc integral at q = 1, and v192 proves the expansion of c(n) = Σ (−1)ʲOE(n − j²) and −2p(n) to every fixed order with no arc integral. Addenda v210–v213 replace the arc integral by the cut Bessel series M and W with explicit cuts and O(e^{0.994√n}) error and identify all coefficients with those of the note (Theorems 221–226); v215–v217 prove expansions at orders 4, 3, 6 and the whole-circle bound; and v218 proves c(n) down to the fourth-root contribution F₄(n) + O(n^{−1}e^{(√Cl₂/2)√n}) (Theorem 231, computer-assisted; v210–v229 were rechecked by the second model on 14 Dec 2026, no gap found).
- **Where to look up a status now.** [`docs/status-table-v1.md`](status-table-v1.md) is generated from the addenda and lists every statement with its label, its declared inputs, later changes, Lean status, and the check status of its addendum. Use it instead of the summaries in this document.

---

## 1. Contours and branches in the state-integral formulas (Theorems Z, Y, Y′)

*How are the residues and the jumps across the cuts controlled when contours are deformed past the poles of Φ_b and of the kernel? Is the identification of the growing and decaying sectors uniform in the Jacobi variables, or is uniformity lost near z = 1 and the unit circle?*

**The exact formulas involve no estimated residues.**
- Theorem C of v12 (Part 1 of the ψ\* document) is a residue computation in which the sums over residues are, exactly, the dual series. Only their convergence is needed.
- Theorem Z (v18) and Theorem Y (v34) are Theorem C at shifted arguments.
- Lines that do not pass through the origin are handled by Lemma L and Proposition M of v35, also by exact residues. That includes the closed sector Σ(x) in which no admissible line exists for k = 0, where the formula holds for the tails instead (Theorem Y′).
- The bounds on the turned line, which give the continuation to the cut plane ℂ \ (−∞, 0], are Lemma E and Proposition E of v30.
- No branch cut of a dilogarithm is crossed in these formulas. Φ_b is meromorphic, and the only branch choices are the principal roots b = √x and the fractional powers q^α = e^{2πixα}, fixed in the notation.

**Uniformity is lost in the asymptotic statements, and the documents say where** (main document §0.6, items 1–3):
- Theorems 13 (a) and 7′ hold uniformly for 0 ≤ arg x ≤ 60° and |x| → 0, for each fixed 0 < a < 1.
- The angle ε(a) of Theorem 13 (b) is not given by the proof, only measured (v27 §2). It is 20° near a = 0.3 and 0.08° at a = 10⁻³.
- The constants C(a), C′(a) of Theorems 13 (a) and 7′ are not controlled as a → 0 or a → 1, that is as z → 1 along the circle. The margins of the contour of Theorem 13 (a) are proportional to the volume and vanish at both ends of the range.

**Status:** answered for the exact formulas; conceded for uniformity near z = 1.

---

## 2. Uniformity of the volume rule (Theorems 15, 15′)

*Can the error term be controlled as Vol(z) → 0, or is the natural parameter necessarily κ = X·Vol(z)/2π? For which z does the leading term hold with an explicit remainder that is o(e^κ)?*

- **What is proved.** For fixed z on the unit circle, z ≠ 1, and even X → ∞, Theorems 15 and 15′ (v23, v27) give the leading term with a relative error O(1/X). The implied constant depends on z.
- **The non-uniformity.** Round 2 of the stress tests (`docs/psi-star-stress-test-v2.md`) found that this error term is not uniform in z. v27 rewrites it in the parameter X·Vol(z). The computation there suggests that the leading term holds with relative error o(1) whenever X·Vol(z) → ∞, but that is not proved.
- **What is open:** a version with constants uniform as z → 1. The natural formulation is presumably in κ = X·Vol(z)/2π, with a transition region κ = O(1) where the three sectors are of the same size (main document §0.3).

**Status:** open, and stated as open in the main document (§0.6 item 3, §0.7 "Uniform constants").

---

## 3. The cocycle and the domain of the matrix-valued quantum modular form with a Jacobi variable (Theorems 20–30)

*Is the cocycle identity verified on the full cut plane for a generating set, or only for generators and selected words? What is the natural boundary, and does it coincide with the cuts?*

- **Proved for all pairs, not only generators.** Theorem 30 (v37) proves Ω_{g₁g₂}(P) = Ω_{g₂}(P)·Ω_{g₁}(g₂·P) and the multiplicativity of Λ_g for all g₁, g₂ ∈ Γ₀(2) with c₁, c₂, c₁₂ > 0, at y = −q. The proof goes through the lattice covariance of Lemma C and the uniqueness Lemma U of v31. Round 3 confirmed the multiplicativity numerically on 1000 pairs, to 10⁻³⁰, before the proof existed.
- **Domains.** Each Ω_g of Theorem 24 (v33) is holomorphic on cx + d ∉ (−∞, 0], by the positivity of the Euclid word (Lemma W, checked exactly on 110 000 matrices in round 3). For general y and all g with C > 0, Ω_g is meromorphic on Cx + D ∉ (−∞, 0] (Theorem 29, Lemma W2).
- **Natural boundary.** Proved for γ = (1 0; 2 1) and for −1 (Theorem 25, v33): there is no continuation across (−∞, −½] holomorphic jointly in a, by a monodromy-trace argument (Lemma B). For fixed a the theorem allows continuation; round 3 found the jump across the cut to be as large as the function for every a tested.
- **Open:**
  - the cocycle property for general y, which needs Lemma U for general y;
  - C < 0 and g = −1 in the general-y setting;
  - the exact domains for general y;
  - non-continuation for g other than γ and −1.

**Status:** answered for Γ₀(2) at y = −q; the general-y questions are open (main document §0.7).

---

## 4. Crossing the real axis: upgrading the false theta identification

*Uniqueness below the axis is proved, the identification with the Poincaré-sphere false theta functions is numerical. Can it be made exact? How sensitive is it to the branch of the kernel integrals?*

- **What is proved.** Proposition X (v38): below the axis, the law of Theorem 28 has exactly one solution, G = ½·[N + (−iτ)^{−1/2}·𝒮·N(−1/τ)]. The branch of the square roots is fixed in the proof, and the argument uses 𝒮² = 1 and that sign. The continuation of N itself is unique, because N is holomorphic on the cut plane.
- **What is numerical.** G = (½R^{1/120}A(−R), −½R^{49/120}B(−R)) is checked to 10⁻²¹. That was at five points in v38, and at three more in the independent check, which used a different continuation of Φ_b.
- **A route to a proof:**
  - Theorem 28 (ii) writes N as a combination of Mordell integrals L(2/5, ·), L(1/5, ·).
  - Costin–Dunne–Saraeb (arXiv:2609.40276, §1–§3) describe what such integrals do when continued past the Stokes line: they split into a principal-value part, which is a false theta series in the reciprocal nome, and a Stokes jump, a unary theta series.
  - Inserting that split into the formula of Proposition X should give the false theta pair in closed form, with the Stokes jumps cancelling between N(τ) and N(−1/τ).
- **Branch sensitivity.** There is no branch to choose. The law below the axis is the analytic continuation of the law above it, so the square roots are continued too. Below the axis this gives c(τ)·c(−1/τ) = −1 for c(τ) = (−iτ)^{−1/2}, and with 𝒮² = 1 a homogeneous solution satisfies G = −G, which forces uniqueness. Above the axis the same product is +1, which is why the law there leaves two directions free. The identification is therefore tested against a uniquely determined function, not fitted.

**Status:** open, with a concrete route. Task A in §8.

---

## 5. Dependence on classical identities (Theorems 16, 17, 28)

*Which classical inputs are essential, and which could be re-derived from the state integrals? How much of the classical theory is used as a black box?*

**The classical inputs are listed in v24 §4, with their use:**
- the transformation of the Rogers–Ramanujan pair (the S-matrix with entries (2/√5)·sin(π/5), sin(2π/5)), used in Proposition M;
- the known transformation laws of χ₀ and χ₁ (Zwegers' thesis, Gordon–McIntosh), used in Theorem 17;
- four Rogers–Ramanujan-type identities "in Slater's list", used in v18 §3.1; they were checked to order 300 but not looked up;
- the series identities (R1)–(R4). These are now proved from Ramanujan's last-letter relations (v30 §1), and those relations were compared with the printed list of Andrews–Garvan (1989), (2.12)–(2.21), in the check note of v30.

**What is a black box.** Theorems 17 and 28 are proved by comparing Theorem Z with the known laws, not by evaluating the kernel integrals directly. So they use the classical fifth-order laws; they do not re-derive them. Theorem 16 uses only Proposition M and the classical identities above.

**What would reverse it.** A direct evaluation of the kernel integrals J(1/b), J(b + 1/b) at the classical points as Mordell integrals (v36, open item 2; main document §0.7 "A direct proof of Theorem 17"). With it, Theorems 17 and 28 would become new proofs of the fifth-order laws from the state integrals.

**Status:** the dependence is explicit. Removing it is open. Task B in §8.

---

## 6. Relation to the literature on rank-one Nahm sums, state integrals and dual false theta functions

*Is the family 𝔉(z, y; q), or its 3 × 3 frame, implicit in existing frameworks? If not, what prevents them from producing it?*

**Compared so far:**
- Garoufalidis–Gu–Mariño–Wheeler, matrix-valued state integrals of the figure-eight knot (`docs/related-ggmw.md`);
- Wheeler's thesis and Garoufalidis–Zagier on rank-one Nahm sums;
- Jagadale, Costin–Dunne–Saraeb and Cheng et al. on dual false theta functions, resurgence of mock theta functions and 3d modularity (`docs/related-dual-false-theta.md`);
- Liles–McSpirit on two-variable invariants;
- Dixit–Kumar on page 27 of the Lost Notebook (v42 §8);
- Andrews (1984), Jang, Folsom–Males–Rolen–Storzer on odd-even partitions (v43, v46, v47).

**The difference, as far as we can see:**
- **Nahm sums.** The rank-one Nahm frameworks treat sums Σ q^{Am²/2 + Bm}·zᵐ/(q;q)_m with a Jacobi variable on the Nahm side. In our family that is the lower block of the frame, H(±ζ). The first row, 𝔉 itself, is a q-hypergeometric sum with the Jacobi variable z and the second variable y inside a q-Pochhammer, and its dual series is the same function at the dual point (Theorem Y). That self-duality is what closes the frame under S and T.
- **GGMW.** Their state integrals are the trivial-connection integrals of a knot, with a tanh kernel. Their matrix relations (74), (75) are conjectural; the analogues here are proved.
- **The resurgence and dual-false-theta papers.** They treat fixed mock theta vectors with fixed laws and no Jacobi variable. Our special points fall under their framework: Theorem 28 has the shape of their resurgent identity, and the crossing below the axis follows Costin–Dunne–Saraeb.
- **Cheng et al.** Their "quantum Jacobi form" is a theta decomposition of index m, a different object from the matrix-valued form with a Jacobi variable of these notes. The quantum Jacobi forms of Bringmann–Folsom (scalar, on ℚ × ℚ) are different again (`docs/related-work.md`).

**Status:** no prior treatment found. This is a claim, stated as such in the README ("We'd be glad to hear if they are").

---

## 7. Reliability of the AI-written proofs, and a minimal human-checkable core

*Which estimates are the most delicate, and what minimal core would imply the rest?*

**The results fall into two layers.**

**The exact layer** consists of the exact formulas, the matrix, the group action, uniqueness and the single sum. As far as the map of the proofs shows (main document §0.4), it rests on:
1. **Theorem C of v12** (exact residue calculus with the functional equations of Φ_b; Lemmas Φ, F, D of the ψ\* document for the properties of Φ_b);
2. **Lemma E / Proposition E of v30** (continuation of the state integrals to the cut plane by bounds on a turned line);
3. **Lemma L / Proposition M of v35** (lines off the origin, by exact residues);
4. **Lemma U of v31** (uniqueness for |q| > 1, by elementary recursions);
5. the exact combinatorial lemmas **W (v33), W2 and C (v37), B (v33)**. W and B were checked exactly in round 3; W2 was checked exactly on 8818 matrices in the check of v37.

From these, Theorems Z, Y, Y′, 20–27, 29, 30 and Proposition X follow by algebra and analytic continuation. Theorem 32 is the q-binomial theorem twice. This core is short, and it is where a human check would buy the most.

**The asymptotic layer** consists of growth, the volume rule and Borel summability. It is harder, and it holds the delicate estimates:
- the contour of Theorem 13 (a), whose margins (L1) are proportional to the volume and vanish at both ends (main document §0.6 item 1);
- the descent inequality of v15 and the factorial bounds behind the Nevanlinna–Sokal theorem (v13–v17), on which Borel summability rests;
- Lemma B and Lemma L of v19, v26 (bounds for 1/Φ_b, Laplace's method), behind Theorem 7′;
- the wedge bounds for |Φ_b| of Lemma J (v23, v27), with constants that grow as x → 0;
- the radial-limit lemmas R1–R3′ behind Theorem 14 and the volume rule.

**The derivation layer** is Part 13: the counts OE(n), p(n), c(n). It was originally formal, with no error bounds. Its target is a circle-method proof, which needs bounds at the other roots of unity (named as the gap by Jang and by Folsom–Males–Rolen–Storzer). Addendum v189 gives such a proof for the leading parity term of OE(n): the rest of the circle is bounded through an exact integral of Mordell's type and the majorant of an infinite product. Addendum v190 extends it to every fixed number of terms of the parity series, and v192 proves the expansion of the coefficients c(n) of θ₄·𝒪 (and −2p(n), given Ramanujan's identity and Theorem 1.3 of FMRS) to every fixed order, where the tetrahedron term leads and no arc integral remains. The statement with the Bessel series M in place of the arc integral, the remainder (−1)ⁿV₁(n) in Conjecture 2, and the all-roots sum (Conjecture 3) remain formal/conjectural.

**What has been checked, and how:**
- Every addendum was rechecked numerically by a second model with separate code; from v37 on these are spot checks.
- Three stress tests attacked the displayed inequalities and identities of v2–v33 on their stated domains. They found no violation, and their findings on hypotheses and wording are corrected in v26, v27.
- No analytic estimate has been checked line by line by anyone other than its author. Round 4 (`docs/psi-star-stress-test-brief-v4.md`) is to cover v34–v47.

**Status:** the split is a proposal for how a referee could read the work. Nothing in it is new mathematics.

---

## 8. Tasks that follow

- **Task A (for Fable): the false theta identification in closed form.** Use Theorem 28 (ii) and the principal-value/Stokes split of the Mordell integrals below the axis (Costin–Dunne–Saraeb) to prove G = (½R^{1/120}A(−R), −½R^{49/120}B(−R)) (v38 §2), and the analogue for ψ₀, ψ₁ (v38 §3).
- **Task B (for Fable): a direct evaluation of the kernel integrals at the classical points as Mordell integrals.** This is v36, open item 2. It would make Theorems 17 and 28 independent of the classical laws.
- **Task C (later): a uniform version of the volume rule** in the parameter κ = X·Vol(z)/2π (§2).
- **Task D (for a human referee): the exact layer of §7.** It is the shortest path to an independently checked core.
