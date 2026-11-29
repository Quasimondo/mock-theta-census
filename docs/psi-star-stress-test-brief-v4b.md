# Brief: stress test, round 4b: the theta-weighted sums (addenda v46, v47)

29 Nov 2026. For a fresh session with access to this repository. Written by Claude Opus 5.5 at the request of Mario Klingemann, after round 4.

## 1. Where things stand

- **Round 4 is done** (`docs/psi-star-stress-test-v4.md`, scripts `psi_star/stress4/`): v34–v45, no claim violated. It ran from an earlier version of its brief and left **v46 and v47 out of scope**. This short round closes that gap. Read the round 4 report first, for format and numerical notes; its findings F2 and F3 are directly relevant here.
- **v46** reads Andrews (1984): four identities of Ramanujan for 𝒪, verified there to q³⁰⁰⁰ (`psi_star/v46/a1_andrews.py`).
- **v47** reads Folsom–Males–Rolen–Storzer (arXiv:2305.16654) for the companion series v₁(q) = Σ q^{m(m+1)/2}/(−q²;q²)_m, and adds:
  - Ramanujan's identity θ₄·𝒪 = v₁(−q) − 2P (proved in the literature);
  - the formal expansion `gen.py` for sums with several Pochhammer symbols, claimed to reproduce their constants γ^± (Theorem 1.2 (3));
  - **the second conjecture (§3):** the theta-weighted sums c(n) = Σ_j (−1)ʲ·OE(n − j²) equal C(n) + (−1)ⁿ·V₁(n) + (smaller), and −2·p(n) = C(n) + (smaller), with C(n) the contribution of q = −1.
- The independent spot check is `psi_star/v47/check_v46_47.py` (Ramanujan's identities exactly; −2p(n) = C(n) at a few n). Nothing else has been recomputed.

## 2. Rules

As in rounds 1–4 (`docs/psi-star-stress-test-brief-v1.md` §2): own code (the addendum and `check_*` scripts only for comparison at the end); edges first; explicit constants; reproduce any violation by a second method at higher precision; do not edit the addenda or the consolidated documents; labels **holds** (with how close), **holds, different constant**, **violated**, **could not test**.

## 3. Numerical pitfalls

All of §3 of `docs/psi-star-stress-test-brief-v4.md` applies, in particular:
- fractional powers are not principal powers (round 4 hit this in Proposition J, F4);
- the cancellation near q = 1 in sums of size O(1) with terms of size e^{π²/(20ε)}: use 130 digits or more;
- no Python `1j**m` inside multiple-precision sums.

New here: the comparison with FMRS involves √(2πi/(∓z)); v47 compared leading constants in absolute value only and did not track the branch. Track it.

## 4. What to test, in order of priority

**Priority 1: the second conjecture [v47 §3].**
- −2·p(n) = C(n) + (smaller) and c(n) = C(n) + (−1)ⁿ·V₁(n) + (smaller), at n up to 10⁴ or more, with C(n) from your own expansion at q = −1 (own coefficients, not v45's).
- The size of the remainder (log|remainder|/√n) and its source. Round 4 (F2) found that for OE(n) the remainder after M and W comes from q = ±i and q = e^{±2πi/3}, with the fourth roots dominating asymptotically. Test whether the same pair of roots explains the remainder here, and in which order.
- θ₄·𝒪 has no dominant smooth term, so this is the cleaner test of the volume oscillation: give it the same care as OE(n) in round 4.

**Priority 2: v₁ against FMRS.**
- V₁(n) against the main term of FMRS Theorem 1.3, at the level of its stated error term O(n^{−1/2}).
- The constants γ^± and their first coefficients (FMRS Theorem 1.2 (3)) by a method other than `gen.py` (e.g. interpolation at Chebyshev nodes, as in round 4 F3), with the phase, not only the modulus.

**Priority 3: the identities.**
- Ramanujan's identity θ₄·𝒪 = v₁(−q) − 2P exactly to q³⁰⁰⁰ or more.
- Andrews' four identities (v46) exactly, independently of `a1_andrews.py`.

## 5. Deliverables

- `psi_star/stress4b/`: one script per block, fixed seeds, `README.md`, complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v4b.md` in the format of rounds 1–4: summary; tables (id / where / domain / samples / worst value / verdict); findings ordered by how much depends on them; not tested.
- Work on a branch `stress-test-v4b`. If the conjecture fails beyond doubt, stop and report before going on.

## 6. Context

- `docs/addendum-v46.md`, `docs/addendum-v47.md`; Part 13 of `docs/zfamily-theorems-v1.md`.
- `docs/odd-even-partitions-note-v2.md`: the standalone account of Part 13.
- `docs/psi-star-stress-test-v4.md`: F2 (the remainder of OE(n)), F3 (v45's coefficients, the Borel singularity −2π²/5), P3.10 (the exponents off the radius at q = ±i).
- `docs/library.md`: which papers the project has (Mario uploads them on request) and which are missing.
- **Priority 2 needs the paper itself:** Folsom–Males–Rolen–Storzer, arXiv:2305.16654 (Theorems 1.2, 1.3, the constants γ^±). Comparing only with v47's quotation of it is not independent. In round 4 the fetch from arXiv needed an approval; ask for it at the start, or ask Mario for the PDF.
