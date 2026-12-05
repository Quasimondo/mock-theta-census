# Brief: stress test, round 13a: the k = 2 chain: the collapse, Observation M14 and the valence formula (v104–v108)

Written 5 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. Round 13 is split into four briefs, which can run in parallel:
- **13a, this one:** k = 2: the collapse of the rule (Theorems 111–115), Observation M14 = Theorems 116, 117 (by the valence formula on Γ(840)), the proofs of Rogers' and Schur's identities (v107), Theorem 119 (Observation M16).
- **13b** (`docs/psi-star-stress-test-brief-v13b.md`): "not mock modular": Theorems 120–124, Corollaries 13, 14 (v110–v127).
- **13c** (`docs/psi-star-stress-test-brief-v13c.md`): the vector of all k: Theorems 104–109 (v97–v99).
- **13d** (`docs/psi-star-stress-test-brief-v13d.md`): the proofs for k = 3 and k = 4: Theorems 125–135 (v125, v131–v140).

Every round so far has finished Priority 1 and dropped the rest. Here, Priority 1 is the part that matters most.

The author of this brief wrote none of the addenda. It spot-checked v104–v108 (check notes there, scripts `psi_star/v106/check_v104_106.py`, `psi_star/v108/check_v108.py`): the identities of Theorems 116, 117 exactly to Q¹⁰⁸⁸, not to the bound of the valence formula, and it did not read the proofs.

## 1. Why these items

Nothing from v89 on has been stress-tested except v93–v96 and the chain under it (rounds 11, 12a). The k = 2 chain carries one of the results marked in `docs/novelty-markers.md` as not found in the literature: Theorems 116 and 117, the negative halves of the six components of k = 2 as single theta series of modulus 35 over (Q)∞.

Its proof has one decisive step: two holomorphic modular forms of weight 1 on Γ(840) agree because their q-expansions agree up to the bound of the valence formula (Lemma P86: Q¹⁸⁴³²), checked exactly to Q¹⁸⁵⁰⁰. If the weight, the group, the holomorphy at the cusps or the bound is wrong, the computation proves nothing, however far it goes. That step was checked by Fable and by a note of another model, not by anyone adversarial.

Underneath:
- Theorems 111, 114 (the collapse of the rule to single sums over the lattice values of k = 1, with Rogers' four series as coefficients) and Lemma P83;
- Theorems 112, 115 and Corollary 8 (the sums with a_κ, b_κ are characters of M(5,7));
- Lemmas P87, P88, Theorem 118 (v107): Schur's polynomial identities and Rogers' identities as theta series, by Pascal's rule; before v107 these were quoted from memory.

On top: Theorem 119 (Observation M16 of v108): the matrix m of theta quotients intertwines the transformation matrices of k = 1 and k = 2.

## 2. Rules

As in rounds 1–12 (`docs/psi-star-stress-test-brief-v1.md` §2):
- own code;
- edges first;
- explicit constants;
- reproduce any violation by a second method at higher precision;
- do not edit the addenda or the consolidated documents;
- labels **holds** (with how close), **holds, different constant**, **violated**, **could not test**, and for readings **holds** / **gap** (what is missing, and whether you could fill it).

"Own code" means nothing from:
- `psi_star/v101` … `v108`, including the check scripts of the other instance there (`check_v104_106.py`, `check_v108.py`).

Your own code from rounds 4–12 (`psi_star/stress4/` … `stress12b/`) may be reused.

**Readings count as tests.** For each proof read, say whether you read it line by line, and what it leans on that you did not re-read.

## 3. Numerical pitfalls

- **Exact arithmetic to Q¹⁸⁵⁰⁰.** Integer series of that length are fine with FLINT (`fmpz_poly`, or `nmod_poly` modulo several primes of 60 bits; two primes with a combined size larger than every coefficient, or one prime with an explicit coefficient bound, make it exact). Products of theta series must be truncated at every step, not only at the end.
- **Fractional powers of Q.** Each identity has a power Q^c in front of each theta series. The identity between modular forms is the one after the powers are matched; check that they match *before* comparing coefficients (v106 says they do).
- **Weight 1, level 420 against 840.** The lattice of v106 §2 has level 420. The forms are taken on Γ(840). Check which one the argument needs, and why.
- **Theorem 119 near the real axis.** m(z) involves η(z) in the denominator: test at z with Im z as small as 0.05, where the series converge slowly, at enough digits.

## 4. What to test, in order of priority

**Priority 1: the valence step (v106 §2, Lemma P86) and the identities to the bound.**

- **Lemma P86.** Read the proof line by line: the product F = Π_δ f|_kδ over Γ(N)∖SL₂(ℤ), the index (μ in PSL₂(ℤ), m = 2μ in SL₂(ℤ)), the width N of every cusp of Γ(N), the step from Serre's v_∞(F) ≤ κ/6 to the least exponent of f. Report whether the bound kμ/(12N) is right as stated, and its value for k = 1, N = 840 (v106: Q¹⁸⁴³²). Compute μ yourself.
- **The hypotheses of Lemma P86 for each of the eight differences** (and the four of Theorem 117):
  - weight 1 and trivial multiplier on Γ(840): from Schoeneberg's theorem (S) for the binary lattices of v106 §2; check the lattice, its dual, its level, and that every product of two theta series of weight ½ in the identities is a theta series of a binary lattice coset of that kind;
  - holomorphy at every cusp (f|δ a series in non-negative powers of e^{2πiτ/N} for every δ ∈ SL₂(ℤ));
  - the powers Q^c in front: the same on both sides of each identity.
- **(S) numerically:** |θ_{L+γ}(Aτ) − (cτ + d)θ_{L+γ}(τ)| for ten random A ∈ Γ(840) with large lower left entries, random cosets γ, at 40 digits. Control: A ∈ Γ(420) ∖ Γ(840), and A ∈ Γ₀(840) ∖ Γ(840), to see what fails.
- **The twelve identities of Theorems 116, 117, exactly past the bound:** to Q¹⁸⁵⁰⁰ at least, from your own theta series and products. Control: one theta series replaced by its neighbour (f(29) by f(31)) must fail, and report the first exponent where it fails.
- **Corollary 8 of v104** (𝒜\*, ℬ\* as the combinations of Rogers' series with the characters) and the reduction of M14 to the eight identities (v104 §0 item 6): read; test the first 2000 coefficients.

**Priority 2: the collapse and the identities underneath.**

- **Theorems 111 and 114, Lemma P83.** Read the proof (the coefficient of u_{−κ} does not depend on κ). Test exactly, as formal series in Q to Q⁴⁰⁰, with the rule of v101 computed by your own code, for all six components; and the "sum over s does not depend on κ" claim term by term.
- **Lemmas P87, P88, Theorem 118 (v107).** Read the Pascal-rule proofs line by line. Test Schur's identities for κ ≤ 200 exactly and Rogers' identities as theta series to Q³⁰⁰⁰.
- **Theorems 112, 115** (the eight sums with a_κ, b_κ against the characters N(r, s) of M(5,7)): to Q²⁰⁰⁰.

**Priority 3: Theorem 119 (Observation M16).**

- m(z)·W₁ = W₂·m(−1/z) and m(z + 1) = D₂·m(z)·D₁⁻¹, at six new points, two with Im z ≤ 0.1, one with |Re z| > 3. Report the largest entry of the difference relative to the size of the entries of m.
- Read the proof: the transformation formulas of η and of ϑ_a, with their normalisations (the audit of v124 says that the normalisations of v6 were not re-derived; check them here for the ϑ_a of v108).
- Control: W₂ with one row permuted must fail.

## 5. Deliverables

- `psi_star/stress13a/`: one script per block, fixed seeds, `README.md`, complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v13a.md` in the format of round 12a, with a separate section **Readings**.
- Work on a branch `stress-test-v13a`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

- `docs/addendum-v101.md` (the rule), `v103.md` (Observation M14), `v104.md` (Theorems 111, 112, Lemma P83, Corollary 8), `v105.md` (Theorems 113–115, Observation M15), `v106.md` (Theorems 116, 117, §2 with (S), (V), Lemma P86 and the source checks), `v107.md` (Lemmas P87, P88, Theorem 118), `v108.md` (Theorem 119, Observation M16);
- `docs/addendum-v99.md` (W_k, D_k; tested in 13c);
- `docs/blr-components-theorems-v1.md` §0.2 (notation).
