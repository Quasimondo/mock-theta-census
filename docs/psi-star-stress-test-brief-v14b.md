# Brief: stress test, round 14b: the member y = q (v89–v92) and the two halves at roots of unity (v97–v99)

Written 5 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. Round 14 is split into four briefs (**14a**: the foundations of "not mock modular"; **14b, this one**; **14c**: the rule and the rest of k = 2, 3, 4; **14d**: old leftovers); see `docs/psi-star-stress-test-brief-v14a.md` for the list.

Every round so far has finished Priority 1. Here, Priority 1 is the part that matters most.

The author of this brief wrote none of the addenda. It spot-checked v89–v92 and v97–v99 at a few points (check notes there), without the integrals, and read none of the proofs.

## 1. Why these items

- **v97–v99, the two halves at roots of unity.** Round 13c tested Theorem 108 (the vector of all k) and stopped before its Priority 2. Theorems 104–107 and 109 say that the positive and negative halves of each Maass form agree at every root of unity, as limits and to all orders, and that the negative half there is minus the q-series at the inverse root ("𝒢(−1; 1/q) = −P₁(q)"). Corollary 6 says this for all k, and was verified for k = 2 only. These are the statements that give the negative halves their meaning as "the same series at 1/q".
- **v89–v92, the member y = q below the axis.** Theorems 90 (the regularised sums), 91 (the law in every direction), 92 (Observation M7, which round 12a listed as not tested), 93 (a second proof of the main step of Theorem 89), 94 (the triple sum of v85 is a double sum; the solution on the lattice), 95, 96. Theorem 94 is where the double sums of M8, M9 come from.

## 2. Rules

As in rounds 1–13 (`docs/psi-star-stress-test-brief-v1.md` §2):
- own code;
- edges first;
- explicit constants;
- reproduce any violation by a second method at higher precision;
- do not edit the addenda or the consolidated documents;
- labels **holds** (with how close), **holds, different constant**, **violated**, **could not test**, and for readings **holds** / **gap** (what is missing, and whether you could fill it).

"Own code" means nothing from:
- `psi_star/v85` … `v99`, including the check scripts of the other instance there.

Your own code from rounds 9–13 may be reused: the sums with a direction (round 9), the law below the axis (rounds 10, 12a), the Maass forms and period functions (rounds 11, 13c).

**Readings count as tests.** For each proof read, say whether you read it line by line, and what it leans on that you did not re-read.

## 3. Numerical pitfalls

- **Limits at roots of unity.** Radial and non-tangential limits converge slowly. Use Richardson extrapolation in the height, report the extrapolated value with its spread over three extrapolation orders, and test both a radial and a tangential-but-non-tangential path.
- **Asymptotic expansions to all orders.** Fit the first five coefficients at ζe^{−s} from several s, and compare with the formal series at the inverse root; report digits per order. A wrong coefficient at order 3 is invisible at order 1.
- **Regularised sums (Theorem 90).** The regularisation is a choice; test that the stated value does not depend on the cut-off where the theorem says it does not, and that it does where it says it does.

## 4. What to test, in order of priority

**Priority 1: the two halves at roots of unity.**

- **Corollary 6 for k = 3** (and k = 2 again as control): Q^{Q(a)}·N_a^−(Q) → −F₁(k, ℓ; ζ⁻¹) and +F₃(k, ℓ; ζ⁻¹) as Q → ζ non-tangentially, for ζ = −1, i, e^{2πi/3}, e^{2πi/5}, e^{2πi·2/7}, all ℓ.
- **Theorems 106, 109:** the first five coefficients of the expansions at ζe^{−s} for the same ζ, k = 1 and k = 2, against the formal series at the inverse root; Theorem 107: Ĝ(−Qᵏ) against 𝒢(−q^{−k}; q) for k = −2 … 3.
- **Theorem 104:** the limits of F at x₀ = 0, ½, ⅓, 2/5, −3/7, 5/8 from above and from below at more digits than v97 (6·10⁻¹¹ … 4·10⁻⁹ there).
- **Lemma P76:** radial limits of 𝒢(−qʲ; q) at ten roots of unity against the finite sums.
- **Read** the proofs of Theorems 104, 106, 109, and Lemmas P75, P77 against their source (Lewis–Zagier, Ann. of Math. 153 (2001) 191–258) if you can reach it; if not, say so.

**Priority 2: the member y = q (v89–v92).**

- **Theorem 94 (a), (b):** the triple sum against the double sum exactly to Q⁶⁰⁰; the solution on the lattice. Read the proof.
- **Theorem 92 (Observation M7)** at four x below the axis and three directions; Lemmas P65, P66 (the connection formula, the method). Read.
- **Theorems 90, 91:** the regularised sums and the law in every direction at three new x and four directions; control: the wrong pairing of directions (round 12a §3).
- **Theorems 93, 95, 96** and Lemma P69: numerically, one point each.

**Priority 3: the L-values (only if time remains).**

- Corollary 5: the first ten D⁺(−k) from the formal series against L_{k+1}(k + 1) computed from the coefficients.

## 5. Deliverables

- `psi_star/stress14b/`: one script per block, fixed seeds, `README.md`, complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v14b.md` in the format of round 13c, with a separate section **Readings**.
- Work on a branch `stress-test-v14b`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

- `docs/addendum-v85.md` (the member y = q, M1–M3), `v86.md`, `v88.md` (Theorem 89), `v89.md` … `v92.md`, `v94.md` (Lemma P71), `v95.md` (Theorem 98), `v96.md` (Theorem 103), `v97.md` … `v99.md`;
- the reports of rounds 11, 12a, 13c.
