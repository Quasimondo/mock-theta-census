# Brief: stress test, round 13c: the vector of all k: Theorems 104–109 (v97–v99)

Written 5 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. Round 13 is split into four briefs (13a: the k = 2 chain; 13b: "not mock modular"; **13c, this one**; 13d: k = 3 and k = 4); see `docs/psi-star-stress-test-brief-v13a.md` for the list.

Every round so far has finished Priority 1 and dropped the rest. Here, Priority 1 is the part that matters most.

The author of this brief wrote none of the addenda. It spot-checked v97–v99 (check notes there) at a few points, and read none of the proofs.

## 1. Why these items

Round 11 tested the proof of M8 and M9 for the member y = q (k = 1; Theorem 103 of v96), and round 12a the foundations under it. v97–v99 build on that:

- **Theorem 108 of v99:** for every k, the Maass forms of Bringmann, Lovejoy and Rolen for F₁(k, ℓ) and F₃(k, ℓ) are components of one vector U_k of k(k + 1) Maass forms of eigenvalue ¼ for the full modular group, with U_k(τ + 1) = D_k·U_k(τ), U_k(−1/τ) = W_k·U_k(τ), W_k² = 1, and explicit D_k, W_k. It rests on Zwegers' theorem as quoted in the paper and on the paper's criterion for Φ̂ = Φ, and is verified for k = 2, 3 from the series.
- **Theorems 104, 105 (v97), 106, 107 (v98), 109 (v99), Corollaries 5, 6:** the two halves of every component agree at every root of unity, as limits and to all orders; the negative half at a root of unity is minus the q-series at the inverse root.

Everything for k = 2, 3, 4 (rounds 13a, 13d) uses the vector of v99: the matrices W₂, D₂ of Theorem 119, the period function Ψ_k of v108, the components α of v105.

## 2. Rules

As in rounds 1–12 (`docs/psi-star-stress-test-brief-v1.md` §2):
- own code;
- edges first;
- explicit constants;
- reproduce any violation by a second method at higher precision;
- do not edit the addenda or the consolidated documents;
- labels **holds** (with how close), **holds, different constant**, **violated**, **could not test**, and for readings **holds** / **gap** (what is missing, and whether you could fill it).

"Own code" means nothing from:
- `psi_star/v94` … `v99`, including the check scripts of the other instance there.

Your own code from rounds 4–12 may be reused, in particular round 11's Maass forms for k = 1 and its period functions.

**Readings count as tests.** For each proof read, say whether you read it line by line, and what it leans on that you did not re-read.

## 3. Numerical pitfalls

- **K₀-series.** u_{α,β} is a series Σ c(r)·√y·K₀(2π|Q(r)|y)·e(Q(r)x) over a lattice with an indefinite form. At small y the series converges slowly; at large y it is dominated by few terms and tests little. Use y between 0.3 and 2, and τ and −1/τ both in that range where possible (|τ| near 1).
- **The weight w(r).** It is 1, ½ or 0 depending on the cone (Lemma P79). Boundary points of the cone are where an error in the weight shows; make sure they occur in your truncation.
- **Asymptotic expansions at roots of unity.** Theorem 106 is about all orders. Test the first five coefficients at each root by fitting at several s with Richardson extrapolation, and compare with the coefficients of the formal series; report how many digits each order agrees to.

## 4. What to test, in order of priority

**Priority 1: Theorem 108 for k = 2 and k = 3.**

- Compute the u_{α,β}, (α, β) ∈ 𝒜_k, from the definitions quoted in v95 §1 and Lemma P79 (your own K₀-series).
- Check U_k(τ + 1) = D_k·U_k(τ) and U_k(−1/τ) = W_k·U_k(τ) at five random τ (one with |Re τ| near ½, one with Im τ near 0.5), relative to the size of the entries.
- Check W_k² = 1 and that W_k is the matrix printed (4/√(pp′))·cos(παα′/(2p))·cos(πββ′/(2p′)) with the right p, p′ for k = 2, 3.
- Eigenvalue ¼: the Laplacian of one component by finite differences at two points.
- Lemma P79: the parities, û_{a+λ} = (−1)^{λ₁+λ₂}û_a, û = 0 on a₁ or a₂ ∈ ½ + ℤ, on random a.
- Controls: W_k with sin in place of cos, and D_k with the sign of β² flipped, must fail.
- Read the proof of Theorem 108 and of Lemma P79, and the quotation of Zwegers' theorem and of the criterion for Φ̂ = Φ against Bringmann–Lovejoy–Rolen §2.3 and §3 (arXiv:1603.01783). Say what is quoted and what is derived.

**Priority 2: the two halves at roots of unity (Theorems 104–107, 109, Corollary 6).**

- **Corollary 6 for k = 3** (verified for k = 2 only): Q^{Q(a)}·N_a^−(Q) → −F₁(k, ℓ; ζ⁻¹) and +F₃(k, ℓ; ζ⁻¹) as Q → ζ non-tangentially, for ζ = −1, i, e^{2πi/3}, e^{2πi/5}, all ℓ.
- **Theorem 106 / 109:** the first five coefficients of the expansions in s at ζe^{−s} for the same ζ, k = 1 and k = 2, against the formal series at the inverse root.
- **Theorem 104:** the limits of F at x₀ = 0, ½, ⅓, 2/5, −3/7 from above and from below at more digits than v97 (6·10⁻¹¹ … 4·10⁻⁹ there).
- **Lemma P76:** the radial limit of 𝒢(−qʲ; q) at ten roots of unity against the finite sum.
- Read the proofs of Theorems 104, 106, 109.

**Priority 3: Lewis–Zagier and the L-values (only if time remains).**

- Lemmas P75, P77: the statements against Lewis–Zagier (Ann. of Math. 153 (2001) 191–258), if you can reach it; if not, say so.
- Corollary 5: the first ten D⁺(−k) from the formal series against the L-values L_{k+1}(k + 1) computed directly.

## 5. Deliverables

- `psi_star/stress13c/`: one script per block, fixed seeds, `README.md`, complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v13c.md` in the format of round 12a, with a separate section **Readings**.
- Work on a branch `stress-test-v13c`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

- `docs/addendum-v94.md` (Lemma P71), `v95.md` (the paper read; Theorems 98, 99; §1 the definitions), `v96.md` (Theorem 103), `v97.md`, `v98.md`, `v99.md`;
- the reports of rounds 11 and 12a (`docs/psi-star-stress-test-v11.md`, `-v12a.md`);
- `docs/blr-components-theorems-v1.md` §0.2 (notation), and Bringmann–Lovejoy–Rolen, arXiv:1603.01783.
