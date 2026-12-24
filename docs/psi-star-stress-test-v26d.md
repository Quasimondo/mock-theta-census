# Stress test, round 26d: the old ψ\* chapter (readings of Theorems 64 and 77 (a), v98 Corollary 5, v128 Lemma P104)

24 Dec 2026. **Tester: Claude Opus 5.5**, the session that ran rounds 15–26c. Brief: `docs/psi-star-stress-test-brief-v26d.md`. Scripts: `psi_star/stress26d/` (README there). Output: `psi_star/stress26d/run_log.txt`. Branch: `stress-test-v26d`.

**Own code.** Nothing from `psi_star/v73` … `v130` (including the check scripts) or from `stress13*` … `stress16*`, `stress24e` was imported, copied or opened. `p2_v128.py` and `laurent.py` are my own code of round 26b (`psi_star/stress26b`, not on the forbidden list), copied and extended. No source was read. L12 and L13 have no answers yet (`docs/literature-requests.md`), so the comparisons with Serre, Zhu, Schoeneberg and Lewis–Zagier are not done.

**Tools.** mpmath (40 digits), numpy, python-flint, exact rationals.

## Summary

- **Nothing is violated.** Of Priority 1 I did the two readings and v98 Corollary 5. Theorem 121, Lemma P97, Observations M22–M25 and M7 were not done: they need the off-lattice solutions of v86, which I did not rebuild. Of Priority 2 I did Lemma P104; Priority 3 was not done.
- **v73 Theorem 64, read line by line.** Every step that does not use the state integrals was checked at three x below the axis (0.3 − 0.8i, −0.45 − 0.6i, 0.1 − 0.35i), each to ≤ 10⁻³⁷:
  - the two forms of Lemma W;
  - the inverse and the determinant of M̃ (Step 2);
  - A₁(−P) = h₊, B₁(−P) = h₋, A₀(−P) = g₊, B₀(−P) = g₋ term by term, and 𝐡σV₊(−P) = (0, 2), 𝐡σV₋(−P) = (2, 0) (Step 3);
  - the two column identities with U₊, U₋ (Step 4);
  - the exponent bookkeeping (ζ = −P^{−1/2}, μ = −P^{−1}, ζ̃ = −iQ^{−1/2}, e^{−πi(α+1)} = −P^{1/2}, e^{−πi(α+1)²x/2} = iQ^{1/4}P^{−1/8});
  - K, and the two constants κ₊ = −(ix)^{−1/2}Q^{5/24}P^{−1/6}, κ₋ = iQ^{−1/4}κ₊ (Step 5).
  - **No gap.** Read but not checked: Step 1's use of Proposition Q (ii) (I(a′/b; x) = I(a′x\*/b\*; x\*)) and Theorem 20 of v30 at x\*. These are the stated inputs.
- **v79 Theorem 77 (a), read line by line.** Each step was checked at Q = 0.28 + 0.21i, μ = 0.53 + 0.31i:
  - θ₁ = j(−·) and its two shift rules;
  - the formal equation of h_n;
  - the closed form of the Borel transform φ_∞ against its series (5·10⁻⁴³), and ξφ(Qξ) = 1 + φ(Qξ) + φ(Q²ξ) also outside |ξ| < |Q| (≤ 8·10⁻⁴²);
  - the three rules for 𝓛: 𝓛[φ(Q·)](x) = 𝓛[φ](Qx), 𝓛[ξφ(Qξ)] = x𝓛[φ], 𝓛[1] = 1 (≤ 3·10⁻⁴¹);
  - the functional equation of f_μ at three z (≤ 4·10⁻⁴⁰);
  - simple poles at −Q^k/μ for k = 0, ±1 (ε·f(z_k + ε) is the same at ε = 10⁻¹⁰ and 10⁻¹⁴), and none at −μQ.
  - **No gap.** Part (b) also holds at two new directions μ = −0.37 + 0.62i and 1.9 + 0.4i: 2·10⁻¹³ and 9·10⁻¹⁶, limited by the truncation of the sum over n. The re-indexing of the proof of (b) agrees with the definition of H_μ to 10⁻⁴⁰.
- **v98 Corollary 5:**
  - (a): the D_j⁺(−k) recomputed exactly from the two generating functions agree with the table (k ≤ 5). 60^k·D_j⁺(−k) is an integer for every k ≤ 10 (the text: ≤ 8). The values for k = 6 … 10 are in the log.
  - **(b), with the L-values as lattice sums over the two cones** (the weights of v99 Lemma P79 at k = 1, N of v95 Theorem 98): N·L_{k+1}(k + 1) = (−1)^{k+1}((2π)^{2k+2}/(2·k!²))·D⁺(−k) holds for k = 1 … 5, to 10⁻¹⁵ relative (k ≤ 3) and 3·10⁻¹⁵ (k = 4, 5). The alternating sums converge fast: truncation at |Q| ≤ 10⁴ already gives it.
  - The comparison of the constants of Lemmas P75, P77 with Lewis–Zagier waits for L13.
- **v128 Lemma P104:** the closed forms satisfy their defining equations exactly for j ≤ 40, m ≤ 40 (the text: j ≤ 7, m ≤ 8; round 26b: 30). A control with one power of q changed fails.

## Table

| # | item | test | label |
|---|---|---|---|
| 1 | v73 Theorem 64 | reading; Steps 2–5 numerically, three x | **holds** (Step 1's inputs not checked) |
| 2 | v79 Theorem 77 (a) | reading; every step numerically | **holds** |
| 3 | v79 Theorem 77 (b) | two new directions | **holds** |
| 4 | v98 Corollary 5 (a) | exact, k ≤ 10 | **holds** |
| 5 | v98 Corollary 5 (b) | lattice sums, k = 1 … 5 | **holds** (10⁻¹⁵) |
| 6 | v128 Lemma P104 | exact, j, m ≤ 40 | **holds** |
| 7 | v110/v111 Theorem 121 (0.5°, 0.25°, second u), Lemma P97, M22–M25, v89 M7, Theorems 122–124 | — | **could not test** (not run) |
| 8 | v106 (S), (V); constants of P75, P77 against Lewis–Zagier | — | **could not test** (L12, L13 not answered) |

## Readings

- **Theorem 64 (v73 §1).** Steps 2–5 were checked line by line by hand and numerically as listed above.
  - The only inputs not checked are Proposition Q (ii) and Theorem 20 of v30, as the label of the theorem says.
  - In Step 1 the four arguments −½, ½, x − ½, x + ½ become α, α + x\*, α + 1, α + 1 + x\* with α = −x\*/2; this, and c_{½} = P₀, c_{½+x} = P₀Q^{1/2}, are right.
- **Theorem 77 (a) (v79 §1).** All three steps of the proof were checked: the 𝓛-rules (with θ₁(y/Q) = (y/Q)θ₁(y)), the Borel image of xĤ = 1 + Ĥ(Qx) + Ĥ(Q²x), and the translation to f_μ(z) = z^{−1}H_μ(1/z).
  - The pole set −μ^{−1}Q^ℤ follows from the zeros of θ₁(μQ^{−n}/x) at x ∈ −μQ^ℤ; checked.

## Not tested

- **Priority 1:** Theorem 121 at 0.5°, 0.25° and a second u; Lemma P97; Observations M22–M25 at further cusps; v89 Observation M7. All of these need the solutions of v86 (Hi, Tt, Θ_d), which I did not rebuild in this round.
- **Priority 2:** Theorems 122–124 at new points; v106 (S), (V) (L12 not answered).
- **Lewis–Zagier constants** of P75, P77 (L13 not answered).
- **Priority 3:** Theorem 33 at the four hard points.
