# Brief: stress test, round 13b: "not mock modular": Theorems 120–124, Corollaries 13, 14 (v110–v127)

Written 5 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. Round 13 is split into four briefs (13a: the k = 2 chain; **13b, this one**; 13c: the vector of all k; 13d: k = 3 and k = 4); see `docs/psi-star-stress-test-brief-v13a.md` for the list.

Every round so far has finished Priority 1 and dropped the rest. Here, Priority 1 is the part that matters most.

The author of this brief wrote none of the addenda. It spot-checked v113–v120 (check notes there; scripts `psi_star/v114/check_v113_114.py`, `psi_star/v120/check_v115_120.py`): the exact lemmas, and Corollary 13 (iii) and Observation M22 numerically at a few points. It did not check v110–v112 or v121–v127, and it read none of the proofs.

## 1. Why these items

Corollary 14 of v121 says that the double sums G′(1), G′(−1) and the series S₊, S₋ of v113 are not modular, mock modular (of depth one) or false theta functions, nor finite sums of products of these. It is in `docs/novelty-markers.md` as not found in the literature. The proof is long and analytic:

- Theorem 120 of v110: a state integral for the blocks (with Lemma P90).
- Theorems 122 (v118) and 123 (v120): Laplace's method at two saddle points, uniformly for 0 < arg x ≤ arctan ½; Corollary 13 for both blocks.
- Lemma P101 (v121): one ray is enough, by Phragmén–Lindelöf.
- Lemma P102 (v121): bounds for products against integrals, and for the blocks on the contours.
- Theorem 124 (v121): the sums on the ray arg x = arctan ½, given the inequalities (I), (I′), certified by interval arithmetic in Lemma P103 (v122).

Four audits by another model (v123, v124, v126, v127) found and fixed: five constants rounded in the wrong direction (g(1) in Step 5 of Theorem 122; 3 ln 2/(16π) in Theorem 123; the eigenvalue (3 − √5)/4 in Step 3 of Theorem 124; −λ_{70°} in Proposition 1 (iv) of v15; a tail exponent in Lemma P103 (e)); a lower bound that holds only for β ≤ π/4 (Lemma P90 (ii)); a principal value without its half residue (Lemma Φ (i) of v16); a sum over lattice pairs wrongly called bounded; a factor ρ^{−C} left out of the tail. All statements survived. That is many repairs for one proof, all made by one reader, and the audits themselves say what they did not cover (v124 §0 item 6).

## 2. Rules

As in rounds 1–12 (`docs/psi-star-stress-test-brief-v1.md` §2):
- own code;
- edges first;
- explicit constants;
- reproduce any violation by a second method at higher precision;
- do not edit the addenda or the consolidated documents;
- labels **holds** (with how close), **holds, different constant**, **violated**, **could not test**, and for readings **holds** / **gap** (what is missing, and whether you could fill it).

"Own code" means nothing from:
- `psi_star/v109` … `v127`, including the check scripts of the other instance (`check_v113_114.py`, `check_v115_120.py`) and the certificate script of v122.

Your own code from rounds 4–12 (`psi_star/stress4/` … `stress12b/`) may be reused: Φ_b, the state integrals of rounds 4 and 6, the tetrahedron laws of earlier rounds.

**Readings count as tests.** For each proof read, say whether you read it line by line, and what it leans on that you did not re-read.

**New for this round: every constant is a test.** Recompute every numerical constant that a proof uses as a bound (lower or upper), with directed rounding (interval arithmetic: `python-flint` `arb`, or `mpmath.iv`), and say for each one whether the printed value is on the right side. Report them in one table: where, printed value, enclosure, right side or not.

## 3. Numerical pitfalls

- **Cancellation in G′(±1) and S_± near p = −1.** The terms grow like exp(c/|t|) for several c (v121 §0 item 6: exp(1.07/|t|), exp(1.62/|t|)) while the sum grows like exp(0.9078 cos ε/|t|). At |t| = 0.05 that is tens of digits lost. Set the working precision from the largest term, and confirm every value at two precisions.
- **The ray matters.** Theorem 124 is on arg x = arctan ½ only; Lemma P101 extends the conclusion, not the asymptotics. Report the asymptotics on other rays as measurements, not as tests of Theorem 124.
- **Uniformity as arg x → 0.** Theorems 122, 123 claim uniformity on 0 < arg x ≤ arctan ½. Test at arg x = 1°, 0.3°, where the decaying block changes character (v118 §0 item 4: ε > 5.87°).
- **Laplace constants.** 𝔄_± ≠ 0 is used in Corollary 14. Compute 𝔄_± from your own saddle-point evaluation and compare with the fitted values.

## 4. What to test, in order of priority

**Priority 1: the end of the chain (Theorem 124, Lemma P103, Lemma P101, Corollary 14).**

- **Theorem 124 numerically.** G(±1), G′(±1), S_± on arg x = arctan ½, for |t| from 0.5 down as far as your precision allows (aim for 0.03), against 𝔄_±·exp(−i·Cl₂(π/3)/t). Report the relative error and fit its rate (o(1) is claimed; O(|t|) is measured in v116). Control: the same on the ray arg x = 0.1° (outside the theorem), and the wrong sign of the exponent.
- **Lemma P103 again, with your own certificate.** Certify (I) Λ(a, b) ≤ 0.82 for a ≥ 0.4, b ≥ 0, and (I′) J₁(a) ≤ 0.27, J₂(a) ≤ 1.6 for a ≥ 0, from the definitions in v121 §4, with your own interval arithmetic and your own handling of the unbounded ranges (the tails a ≥ 6 and the constant T\* of v127). Report your certified maxima against 0.8168, 0.2650, 1.5116.
- **The constants of Theorem 124 and Lemma P102.** The three exponents 0.7357, 0.8092 against 0.9078; 0.0371; 0.683697; λ₀ = (3 − √5)/4; the tail exponents −6.6183…, −6.79. Directed rounding, table as in §2.
- **Lemma P101.** Read the proof. Check the hypotheses that the application needs: modular growth at the cusp, the bound on the radius arg x = 90° (Lemma P102 (iii)), and the conclusion limsup |t|·log|f| ≤ K·sin ε. Then test the inequality Cl₂·cos ε₁ > K·sin ε₁ at ε₁ = arctan ½ with the K the proof uses.
- **Corollary 14 and the Lemma of v28.** Read: which classes of functions have modular growth by that lemma, and what "mock modular" covers (v126: depth one only). Say whether the summary in the README states the scope correctly.

**Priority 2: the blocks (Theorems 120, 122, 123, Corollary 13, Lemma P90).**

- **Theorem 120** (v110): the integral identity at six new points, two with arg x below 2°.
- **Theorems 122, 123:** M_c, N_c for c ∈ {−0.2/|t|, −1, 0, 0.7, 2} and arg x ∈ {0.3°, 1°, 10°, 26.5°}, |t| down to 0.05, against κ·e^{∓iπc/3}·exp(±i·Cl₂/t); fit the O(|t|) term. Read the proofs of both, including Steps 3, 5, 6 as corrected in v123.
- **Lemma P90 (ii)** of v110, region (b), as corrected in v124: test the corrected bound on a grid of (β, t), and confirm that the old bound ½ tan β fails for β > π/4.
- **Corollary 13 (iii):** ω₀(±p^{n+1}) at p = −e^{−t/2} for n = −1, 0, 3, 10, and the factor ½(1 ∓ si).
- **Lemma Φ (i) of v16** with the half residue (v124 item 2): one numerical test of the contour integral against −i·(1 + tanh(u/2)).

**Priority 3: the measured laws (only if time remains).**

- **Observation M22** (v115) at the other cusps: odd k = 3, 5 and even k = 2, 4, two values of h each; and **Observation M25** (where absolute values of the bulk suffice).
- **Lemmas P95 (v114), P96 (v115), P99 (v118)**: exact tests of the identities.

## 5. Deliverables

- `psi_star/stress13b/`: one script per block, fixed seeds, `README.md`, complete output as `run_log.txt`; the table of constants as `constants.md`.
- `docs/psi-star-stress-test-v13b.md` in the format of round 12a, with separate sections **Readings** and **Constants**.
- Work on a branch `stress-test-v13b`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

- `docs/addendum-v110.md` (Theorems 120, 121, Lemma P90), `v113.md`, `v114.md` (S_±, G′(±1), Lemma P95), `v115.md` (Lemma P96, Observation M22, Corollary 11), `v116.md` (Observation M23), `v118.md` (Theorem 122, Lemma P99, Corollary 12), `v120.md` (Theorem 123, Corollary 13), `v121.md` (Lemmas P101, P102, Theorem 124, Corollary 14, Observation M25), `v122.md` (Lemma P103), the audits `v123.md`, `v124.md`, `v126.md`, `v127.md`;
- `docs/addendum-v16.md` (Lemmas Φ, S, F), `v19.md` (Lemmas B, L), `v28.md` §1 (the Lemma on modular growth).
