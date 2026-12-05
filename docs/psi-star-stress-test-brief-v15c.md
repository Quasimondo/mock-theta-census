# Brief: stress test, round 15c: k = 3 and k = 4: Theorems 125, 126 (Step 2), 129, 130, v142 and v143

Written 6 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. Round 15 is split into five briefs (15a: k = 1; 15b: k = 2, the analytic side; **15c, this one**; 15d: k = 2, the algebraic side; 15e: what round 14d left); see `docs/psi-star-stress-test-brief-v15a.md` for the list. Run each in a fresh session.

Every round so far has finished Priority 1. Here, Priority 1 is the part that matters most.

The author of this brief wrote none of the addenda. It checked v131–v136, v141 and v142 exactly (check notes there; scripts `psi_star/v135/check_v131_135.py`, `v136/check_v136.py`, `v141/check_v141.py`, `v142/check_v142.py`): the statements agree far beyond the ranges of the addenda, and controls fail. It read none of the proofs.

## 1. Why these items

As in round 13d: for k = 3 and 4 the statements are exact identities that hold far beyond where an error could hide, so the risk is in the proofs. Two rounds (13d, 14c) did not reach the k = 3 proofs, and v142 is new.

- **k = 3:** Theorem 125 (v125: the collapse to three single sums), Step 2 of Theorem 126 (v131), Theorem 129 (v134: Rogers' identities of modulus 14 by one Bailey pair), Theorem 130 (v135: the eight pairings from Lemma P82 and the q-Gauss sum).
- **k = 4, v142:** Lemma P114 (the finitized characters of M(4,5), recursion (R1)), Theorem 137 (the sixteen coefficient sequences of the collapse are these characters), Lemma P115 and Theorem 138 (their sums are the characters of M(5,9), given the Durfee rectangle identity), Theorem 139 (det = Q⁻¹, given the Macdonald identity of type C₄ in the determinant form of Rosengren and Schlosser; and its general form for M(k+1, 2k+1), a derivation verified for k ≤ 5, by the author of this brief for k ≤ 6), Corollaries 18 (the systems of v137, v138 have order three), 19.
- **Every k, v143** (added after the brief was first written): Observation M29 (the terms of the rules for F₁(k, ℓ) and F₃(k, ℓ) are bilinear in finitized characters of M(k, k+1), at Q in s and at 1/Q in κ; verified for 2 ≤ k ≤ 7), Theorem 140 (M29 proved for k = 2, and (a) for k = 4), Lemmas P116, P117 (P114, P115 for every k), Corollary 20 (one matrix of characters of M(k+1, 2k+1) for F₁ and F₃; a derivation).

## 2. Rules

As in rounds 1–14 (`docs/psi-star-stress-test-brief-v1.md` §2):
- own code;
- edges first;
- explicit constants;
- reproduce any violation by a second method at higher precision;
- do not edit the addenda or the consolidated documents;
- labels **holds** (with how close), **holds, different constant**, **violated**, **could not test**, and for readings **holds** / **gap**.

"Own code" means nothing from `psi_star/v104`, `v125`, `v131` … `v143`, including the check scripts of the other instance there. Your own code from rounds 13d, 14c may be reused.

**Readings are the main test here.** For each proof read, say whether you read it line by line, and what it leans on that you did not re-read. A step that is "checked by computation" counts as proved only if the computation is a finite verification of an exact identity.

## 3. Pitfalls

- **Literature identities.** Theorem 138 rests on the Durfee rectangle identity (classical), Theorem 139 on the Macdonald identity of type C₄ (read by Fable in Rosengren–Schlosser). Check that the form used is the form in the source (Rosengren and Schlosser, *Elliptic determinant evaluations and the Macdonald identities for affine root systems*, Compositio Math. 142 (2006), arXiv:math/0505213, Proposition 6, as v142 cites it), and test it numerically at random arguments in any case.
- **Recursions on all integers.** Lemma P114 (R1) is claimed for all integers r, s. Test outside 1 ≤ r, s ≤ 4, where boundary effects would show.

## 4. What to test, in order of priority

**Priority 1: the proofs of v142.**
- Lemma P114: read the proof of (R1) and of (e), (f); test (f) (not covered by the checks so far) exactly for L ≤ 30.
- Theorem 137: read the proof (via the recursions of Theorems 131–134); the identities of (a), (b) for the sequences a_m … H°_n, exactly for m, n ≤ 20, computed from their definitions in v137–v139.
- Lemma P115 and Theorem 138: read; the Durfee rectangle identity in the form used, symbolically for small cases and as series to Q³⁰⁰.
- Theorem 139: read; the Macdonald identity of type C₄ in the determinant form, numerically at five random arguments; the general form for k ≤ 7.
- Corollary 18: read (it is a consequence of Theorems 131, 132 and Theorem 137).
- v143: Theorem 140 read; Observation M29 (a), (b) against the rule for k = 5, 6 in a range of your own, with a control; Lemmas P116, P117 for k = 5, 6. Whether M29 is in Foda–Lee–Welsh (arXiv:q-alg/9710025, `docs/library.md` B18), if you can reach it.

**Priority 2: the k = 3 proofs.**
- Theorem 125 (v125): read; the collapse with formal u_{−κ}, exactly to Q³⁰⁰, all three ℓ.
- Step 2 of Theorem 126 (v131): read.
- Theorems 129, 130 (v134, v135): read the Bailey pair argument and the use of the q-Gauss sum and of Lemma P82 (v104); the q-Gauss step symbolically at the parameters used.

**Priority 3 (only if time remains).**
- The analogue of Theorem 136 (summability, part (d)) for k = 3: is the passage from terms to R_{3,ℓ} in Theorem 125 justified as in v141?

## 5. Deliverables

- `psi_star/stress15c/`: one script per block, fixed seeds, `README.md`, complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v15c.md` in the format of round 13d, with sections **Readings** (here the longest) and **Not tested**.
- Work on a branch `stress-test-v15c`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

- `docs/addendum-v101.md` (the rule), `v104.md` (Lemma P82), `v107.md` (Lemma P88), `v125.md`, `v131.md` … `v143.md`;
- the reports of rounds 13d, 14c.
