# Brief: stress test, round 14c: the rule and the rest of k = 2, 3, 4 (v101–v105, v128, v125, v134, v135, v141)

Written 5 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. Round 14 is split into four briefs (**14a**: the foundations of "not mock modular"; **14b**: the member y = q and the two halves; **14c, this one**; **14d**: old leftovers); see `docs/psi-star-stress-test-brief-v14a.md` for the list.

Every round so far has finished Priority 1. Here, Priority 1 is the part that matters most.

The author of this brief wrote none of the addenda. It spot-checked v101, v102, v104, v105, v131–v136 (check notes there), and not v103, v125, v128, v141. It read none of the proofs.

## 1. Why these items

Everything for k ≥ 2 is about the **rule of v101**: the negative halves are the same multiple sums as the positive halves, read at 1/q, with the lattice values of k = 1 in place of the divergent sums. The rule itself is a definition; the conjecture (Observations M11, M15) is that it gives the negative halves. Around it:

- **Theorem 110** (v102): the rule as one contour integral, with Lemma P81 given Kronecker's identity, which v102 quotes from memory.
- **Theorem 113, Corollary 9** (v105): two q-series for every component as Hecke-type double sums, given Lemma 3.1 of Bringmann–Lovejoy–Rolen and Bailey's lemma; **Lemma P104** (v128): closed forms of the Laurent polynomials φ_α, ψ_m.
- **k = 2:** round 13a tested Theorems 112, 114, 115, 118 and Lemma P88 exactly, but did not read their proofs.
- **k = 3:** round 13d did not reach **Theorem 125** (v125, the collapse to three single sums), **Theorem 129** (v134, Rogers' identities of modulus 14 by one Bailey pair), **Theorem 130** (v135, the eight pairings, from Lemma P82 and the q-Gauss sum), Step 2 of Theorem 126.
- **k = 4: Theorem 136** (v141, new): the terms of the rule form a summable family in ℚ((Q)) and R_{4,ℓ} is a combination of four single sums with sixteen explicit coefficient series. This is part (d) of Observation M27, the step that nobody had examined. **Observation M28** (verified): the sixteen series are characters of M(5,9), with determinant Q⁻¹.

## 2. Rules

As in rounds 1–13 (`docs/psi-star-stress-test-brief-v1.md` §2):
- own code;
- edges first;
- explicit constants;
- reproduce any violation by a second method at higher precision;
- do not edit the addenda or the consolidated documents;
- labels **holds** (with how close), **holds, different constant**, **violated**, **could not test**, and for readings **holds** / **gap** (what is missing, and whether you could fill it).

"Own code" means nothing from:
- `psi_star/v101` … `v108`, `v125`, `v128`, `v131` … `v141`, including the check scripts of the other instance there.

Your own code from rounds 13a and 13d may be reused (the rule with formal symbols u_{−κ}, the k = 4 terms).

**Readings count as tests.** For each proof read, say whether you read it line by line, and what it leans on that you did not re-read.

## 3. Pitfalls

- **Summability in ℚ((Q)) (Theorem 136).** A family is summable if for every N only finitely many members have a nonzero coefficient below Q^N. Check this with the actual orders: give, for N = 50, 100, 200, the largest s whose term contributes below Q^N, and compare with the bound the proof gives.
- **Formal series against functions.** The rule is a statement about formal series in Q; say where (if anywhere) a proof uses convergence for |Q| < 1.
- **Quoted from memory.** Kronecker's identity (Lemma P81) and Lemma 3.1 of the paper (Theorem 113): check the form used against a source if you can reach one; if not, test the identity numerically at random arguments.

## 4. What to test, in order of priority

**Priority 1: Theorem 136 and the k = 3 proofs.**

- **Theorem 136 (v141):** read the proof. Recompute the sixteen coefficient series Λ_{ℓ,j} from their single sums over s, and R_{4,ℓ} from the rule with formal u_{−κ}, and check R_{4,ℓ} = Σ_j Λ_{ℓ,j}𝔏_j exactly to Q²⁰⁰, coefficient by coefficient in the u_{−κ}. The summability, as in §3.
- **Observation M28:** (a) (Q)∞Λ_{ℓ,j} = ±Q^c·N(ρ_j, 2ℓ) beyond Q²⁸⁸ (to Q⁶⁰⁰), and (b) det = Q⁻¹ beyond Q²¹⁶. Control: one character replaced by its neighbour.
- **Theorem 125 (v125):** read; test the collapse with formal u_{−κ} exactly to Q³⁰⁰ for all three ℓ.
- **Theorems 129, 130 (v134, v135):** read the Bailey pair argument and the use of the q-Gauss sum and Lemma P82 (v104); check the q-Gauss step symbolically at the parameters used.
- **Theorem 126, Step 2 (v131):** read.

**Priority 2: the rule as an integral, and the double sums of v105.**

- **Theorem 110 (v102)** with Lemmas P80, P81: read; test the contour integral against the rule at three Q for k = 2 and k = 3; Kronecker's identity at random arguments.
- **Theorem 113, Corollary 9 (v105)** with Lemma P104 (v128): A_α, B_α against their Hecke-type double sums to Q³⁰⁰ for k = 2, 3, all α; the closed forms of φ_α, ψ_m for α ≤ 15.
- **Observation M15:** the 76 identities at higher order (k = 2, 3 to Q⁶⁰⁰; k = 4 to Q²⁰⁰).

**Priority 3: readings that round 13a left (only if time remains).**

- The proofs of Theorems 112, 114, 115, 118 and Lemma P88 (all tested exactly in 13a).

## 5. Deliverables

- `psi_star/stress14c/`: one script per block, fixed seeds, `README.md`, complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v14c.md` in the format of round 13d, with a separate section **Readings**.
- Work on a branch `stress-test-v14c`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

- `docs/addendum-v101.md` … `v108.md`, `v125.md`, `v128.md`, `v131.md` … `v141.md`;
- `docs/blr-components-theorems-v1.md` §0.2 (notation);
- the reports of rounds 13a, 13d; Bringmann–Lovejoy–Rolen, arXiv:1603.01783.
