# Brief: stress test, round 23e: the congruences mod 4 and mod 8 for the fifth- and tenth-order functions (v235, v244, v245, v247)

Written 23 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. Round 23 has five briefs; see `docs/psi-star-stress-test-brief-v23a.md` §0. This is **23e**. Run it in a fresh session.

**Who should run it.** These four addenda were written by Gemini Neon. If possible, the round should go to another model, or at least to a session that has not seen the addenda's scripts. One model attacking its own area is the weakest form of a stress test.

## 1. Why these items

Section 8 of the README ("Congruences mod 4 and mod 8 for fifth- and tenth-order functions") has no Lean and no stress test. The results are exact statements about integers for all n, proved from modular-form arguments with stated givens.

- **v235** (fifth order, mod 4):
  - Lemma P311: the modular and mock halves, from Watson's identities;
  - Lemma P312: the link to the BLR k = 1 forms;
  - Lemma P313: a quartic character on ℚ(√15);
  - Observation M98 (M0), (M1): c(ψ₀; n) ≡ H(60n − 1) + … (mod 4), proved in v244;
  - Theorem 246, Corollary 100: the classification of all even coefficients mod 4, for D = 60n − 1 or 60n + 11.
- **v244:**
  - Lemma P329: two Bailey pairs, proved from scratch;
  - Lemma P330: a Hurwitz–Hecke–Rogers class number relation, given Zagier's completion of ℋ, Shimura's theta and twist laws, holomorphic projection at weight 2 and the valence formula on X₀(1200);
  - Lemma P331: parity of H(D − 15y²);
  - Theorem 263, Corollary 106: M98 unconditional.
- **v245** (tenth order φ₁₀, ψ₁₀):
  - Lemma P332: Choi's ℚ(√5) double sums, cited;
  - Theorem 264, Corollary 107: mod 4 for all n;
  - Theorem 265, Corollary 108: the 8-dissection and congruences mod 8;
  - Lemma P333, Theorem 266: a mod-8 Hurwitz congruence;
  - Observation M101.
- **v247:**
  - Theorem 269, Corollary 110: ℚ(√10) identities;
  - Lemma P336, Theorem 270, Corollary 111: the mod-2 Hurwitz congruence on all D ≡ 3 (mod 8), with Sturm's theorem on M₄(Γ₀(160)).

The second instance checked each addendum (18–20 Dec) by exact coefficients to a few thousand terms and by reading. The proofs rest on finite verifications up to a Sturm or valence bound. **A wrong level, character, weight or bound makes such a proof void even if every tested coefficient agrees.** That is what this round should attack first.

## 2. Rules

As in `docs/psi-star-stress-test-brief-v23a.md` §2. "Own code" means nothing from `psi_star/v30`, `v235`, `v244`, `v245`, `v247`, including the check scripts. PARI/GP (`qfbhclassno`, `mfinit`, `mfsturm`) and Sage are allowed as independent tools; say which you use.

## 3. Pitfalls

- **Hurwitz class numbers H(D)** come in two normalisations: with weights ½, ⅓ at D = 3, 4·square, or without. Fix one, state it, and check H(3) = ⅓, H(4) = ½, H(11) = 1, H(59) = 3 before anything else.
- **Sturm bounds** depend on the weight, the level and the index of the subgroup. For the congruence subgroups "Γ₀(N) ∩ {d ≡ ±1 mod 5}" of v245 and v247 the index is not that of Γ₀(N); recompute it. For the mod-2 and mod-8 statements, Sturm's theorem applies to forms with integral coefficients; check that the forms compared are integral (or 2-integral) after the normalisations of the text.
- **Holomorphic projection at weight 2** has a correction term (a multiple of E₂, or of a weight-2 Eisenstein series at the level). The text's formulas include it; check the constant against the first 50 coefficients independently.
- **The coefficients are exact integers.** Test to q^{100 000} at least for the mod-4 statements (the original checks went to 10⁴–3·10⁴).

## 4. What to test, in order of priority

**Priority 1: the finite verifications behind the proofs.**
For each of Lemma P330 (X₀(1200)), Theorem 265 (Γ₀(40) ∩ {d ≡ ±1 mod 5}), Lemma P333 (X₀(400)), Theorem 269 (Γ₀(80) ∩ {d ≡ ±1 mod 5}) and Theorem 270 (M₄(Γ₀(160)), mod 2):
- recompute the weight, level, character and index;
- recompute the Sturm or valence bound;
- check the identity, or the congruence, to that bound with your own code.

Report each bound next to the text's.

**Priority 2: the congruences against exact coefficients.**
- Theorem 263 (M0), (M1) and Theorem 246, Corollary 100 (the mod-4 classification) for all n ≤ 10⁵.
- Theorem 264, Corollary 107 for φ₁₀, ψ₁₀, n ≤ 10⁵.
- Corollary 108 (mod 8) and Theorem 266 (the mod-8 Hurwitz congruence).
- Corollary 111 (mod 2 on all D ≡ 3 mod 8) to D ≤ 10⁶.

**Priority 3: the exact identities.**
- Lemma P329: the Bailey pairs, as exact polynomials for n ≤ 40.
- Lemma P332 (Choi's double sums) against the definition of φ₁₀, ψ₁₀ to q^{5000}. Read Choi 1999 if you can reach it; otherwise mark the citation **not checked**.
- Theorem 265 and Theorem 269: the 8-dissection and the ℚ(√10) identities to q^{5000}.

**Priority 4: readings.** Lemma P313 (the quartic character on ℚ(√15)), Lemma P331 (genus theory), and the ideal-factorisation argument of Theorem 264 in ℚ(i, √5).

## 5. Deliverables

- `psi_star/stress23e/`: scripts, `README.md`, `run_log.txt`.
- `docs/psi-star-stress-test-v23e.md` in the format of round 22, with sections **Readings** and **Not tested**.
- Work on a branch `stress-test-v23e`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

- `docs/addendum-v30.md` §1 (Watson's identities, the dissections), `docs/addendum-v235.md`, `v244.md`, `v245.md`, `v247.md` with their check notes;
- `docs/checking-pitfalls.md`.
