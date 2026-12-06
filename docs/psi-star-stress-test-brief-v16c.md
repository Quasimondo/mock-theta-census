# Brief: stress test, round 16c: what rounds 13–15 skipped on the algebraic side, k = 2, 3, 4

Written 6 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. Round 16 has four briefs (see `docs/psi-star-stress-test-brief-v16a.md` §0); this is **16c**. Run it in a fresh session.

## 1. Why these items

- **Round 15c** (`docs/psi-star-stress-test-v15c.md`) tested v142, Theorem 125 and Lemma P108. It did not reach:
  - Theorem 129 (v134, Rogers' identities of modulus 14);
  - the eight pairings of Theorem 130 as exact series (they need a_κ, b_κ of Lemma P82, v104);
  - the weighted generating functions of v142 §6.
- **Round 15d** (`docs/psi-star-stress-test-v15d.md`) checked all 76 identities of Observation M15, but at a lower order than its brief asked:
  - k = 3 only to Q³⁰⁰ (asked: Q⁶⁰⁰);
  - k = 4 only to Q⁶⁰, below v105's own Q¹⁰⁰ (asked: Q²⁰⁰).

  It did not reach the readings of Theorems 112, 114, 115, 118 and Lemma P88, or Schoeneberg's theorem and Serre's valence formula against their sources.

## 2. Rules

As in `docs/psi-star-stress-test-brief-v16a.md` §2. "Own code" means nothing from `psi_star/v101` … `v108`, `v125`, `v128`, `v131` … `v142`. Your rounds 13d, 14c, 15c, 15d code may be reused:
- `stress13d/`: rule terms from v101, the sums K, J, K°, J°, the sequences of Theorems 131–134;
- `stress14c/t136.py`: truncated series, 1/(Q)_n;
- `stress15d/m15.py`: φ_α, ψ_m solved from their definitions; the rule with the factors; 2u_j by the recurrence; the cone sums.

## 3. Pitfalls

- **The cost of M15 at k = 4.** Round 15d's rule loop needed about 9 minutes per component at Q¹⁰⁰. Two remedies, not mutually exclusive:
  - group the terms by the lattice index and by c before multiplying by 1/(Q)_c and u_j;
  - use Theorem 135 (the closed form of the terms, exact in round 13d) for the coefficient of each u_{−κ}, and Theorem 141 of v145 for general k if you trust it. Say which.

  Check against round 15d at Q⁶⁰ first.
- **Negative exponents** in N(ρ, σ) and X_L(r, s) for parameters outside 1 … 4: carry the extra precision (round 15c saw false failures).

## 4. What to test, in order of priority

**Priority 1: Observation M15 at the orders asked.**
- k = 3: all 24 identities to Q⁶⁰⁰.
- k = 4: all 40 to Q²⁰⁰.
- Report the time per component and the route.

**Priority 2: Theorems 129, 130 (v134, v135; Lemma P82 of v104).**
- Theorem 129: read the proof; test the identities of modulus 14 as exact series to Q⁵⁰⁰.
- Lemma P82: implement a_κ, b_κ from v104; test (E1), (E2), (O1), (O2) exactly.
- Theorem 130: all eight pairings as exact series to Q³⁰⁰, with a control (a wrong N(ρ, σ)).
- v142 §6: the weighted generating functions, to Q²⁰⁰.

**Priority 3: readings (only if time remains).**
- The proofs of Theorems 112, 114, 115, 118 and Lemma P88, line by line, each with one new numerical test.
- Schoeneberg's theorem (coset theta series) and Serre's valence formula against a printed source, if you can reach one; if not, say so.

## 5. Deliverables

- `psi_star/stress16c/` (scripts, `README.md`, `run_log.txt`).
- `docs/psi-star-stress-test-v16c.md` with **Readings** and **Not tested**, on a branch `stress-test-v16c`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

- the reports of rounds 13d, 14c, 15c, 15d;
- `docs/addendum-v101.md` … `v108.md`, `v125.md`, `v134.md`, `v135.md`, `v140.md`, `v142.md`, `v145.md`.
