# Brief: stress test, round 6b: what round 6 left (v49 §4, v50, v55, v56) and the sign twist below the axis (v57–v66)

30 Nov 2026. For a fresh session with access to this repository. Written by Claude Opus 5.5 at the request of Mario Klingemann, after round 6. The author of this brief wrote none of v49–v66; it spot-checked each of them (check notes at the top of each addendum).

**The round in one paragraph.** Round 6 (`docs/psi-star-stress-test-v6.md`) found no violation in v49–v56 but, for lack of time, left three blocks: the complete expansion of 𝒪 at q = 1 (v49 §4), the Habiro-ring test (v50), and Theorems 37, 38 with Corollaries E, F (v55, v56). Since then Fable wrote v57 and v58 on the sign twist below the axis: the solutions of its continued law split into a rigid half, an explicit series, and a free half carrying a mock modular form Y with shadow g₂ (v57). Y is identified with a second-order mock theta function, R^{−1/8}·[¼μ(−R) − A(R)] (Theorem 39 of v58, proved given a transformation formula (L) quoted from Andrews 1981 via McIntosh 2007). v57's two central statements, S1 and S2, are **observations, not proved**. v59 then reduced them (Theorem 41) to five identities between power series in one variable, (P), (I1)–(I4), true to order 600 but not proved, plus Theorem 38 and three formulas quoted from the literature. v60 and v61 proved four of them; with that **S1 (and Observation T of v39) is a theorem** (Theorem 45 of v61, given Theorems 20, 37, 38), and the law has a proved q-series solution G\* (Theorem 46). v62–v64 then proved (I4) (Theorem 47 of v64, by classical identities: the partial sums are Appell–Lerch values), so **S2 is a theorem too** (Theorem 48). v65, v66 then proved the two Mordell laws directly (Theorems 49, 51), so S2, in the wording of v57, rests on Theorems 20, 37, 38 only and on no formula from the literature (Theorems 50, 52). The whole chain v57–v64 is now proved on paper and spot-checked, never attacked. It is the best target.

## 1. Where things stand

- **Round 6 left** (its section "Not tested"):
  - Priority 2 of the round-6 brief: the complete expansion at q = 1 (v49 §2, §4: A and B separately, a third exponential, the sign rule of the extra term at N = 1, 3, 5, 7).
  - Priority 3: the Habiro test of v50 (own exact series; the statement of Garoufalidis–Scholze–Wheeler–Zagier §1.6–1.7; the figure-eight coefficients quoted from memory; the traces).
  - Priority 7, most of it: Theorems 37, 38 (v55, v56), Lemma P10, Corollaries E, F; c₀ near the ends of its range, a near the poles. Round 6 tested only the integration line, (M1), (M2) and (★).
  - Also not done: Theorem 33 directly below the negative real axis within |Im τ| < 0.1 (no independent N there); Dabholkar–Murthy–Zagier §9.5; (W3) against a printed source.
- **v57** (`docs/addendum-v57.md`, `psi_star/v57/`): the sign-twist law w(r) = N(τ) + M(τ)·w(r̃) of v39, continued below the axis.
  - Proved (algebra): under r → 1/R the two directions d± above become V∓(R) below, crosswise.
  - Verified: the eigen-relations M·V±(R̃) = ρ±·V±(R).
  - **Observation S1 (verified, not proved):** N + M·N′ = t(R)·V₋(R) with the explicit series t(R); so the V₋-component of every solution is ½t(R).
  - **Observation S2 (verified, not proved):** the solutions are G = ½t(R)V₋ + ½[s₀(R) + R^{1/8}(−R;R²)∞·Y(τ)]V₊, with Y any solution of Y − i·c·Y′ = k₂∫₀^{i∞}g₂(w)(w − τ)^{−1/2}dw.
  - Derivation, given S2: Observation T of v39 (the solvability condition) is the antisymmetry of the period integral of g₂.
  - Verified: the Mordell integrals of Theorem 38 sit only in the V₊-component; two product formulas for A₁, A₀.
- **v58** (`docs/addendum-v58.md`, `psi_star/v58/`):
  - Literature (as read, checked numerically to 30 digits): (L) q^{−1/8}A(q) = √(π/(16α))q₁^{−1/8}μ(−q₁) − √(α/(2π))K(α), and μ(q) + 4A(−q) = (q;q²)⁵∞(q²;q²)∞.
  - Lemma P11 (proved): N₂ as a Mordell integral; N₂(u) = c(u)N₂(−1/u).
  - **Theorem 39 (proved, given (L)):** Ŷ = R^{−1/8}[¼μ(−R) − A(R)] solves Ŷ(u) + c(u)Ŷ(−1/u) = N₂(u). Unique among λμ(−R) + νA(R); not unique among all holomorphic functions (an explicit solution h of the homogeneous law is given).
  - **Corollary H (proved, given Theorem 39 and Proposition P7):** below the axis ¼μ(−q) − A(q) ↦ Σ ε_n Q^{n(n+1)/2}; the termwise image of the q-series is not this (as for χ₀, χ₁).
  - Verified, resting on S1, S2: an explicit q-series vector G with N = G(R) − M·G(R̃) (§0 item 3).
- **v59** (`docs/addendum-v59.md`, `psi_star/v59/`):
  - Lemma P12 (proved): μ((j + ½)τ) = ½R^{(j+½)²}[(iτ)^{−1/2} + iθ_j(R)]; the Mordell integral μ(τ/2) of v57 is elementary.
  - **Theorem 40 (proved, given Theorem 38):** N in closed form at the fixed point, through three vectors of single sums in R and C(P); the only transcendental piece is μ(½; τ).
  - **The identities (P), (I1)–(I4) (verified to t⁶⁰⁰, (I4) to t²⁹⁹; not proved).**
  - **Theorem 41 (proved, given Theorem 38, the identities, and (L), (L1), (L3)):** n₋ = ½[𝔱(R) − ρ₋𝔱(P)], n₊ = ½[W(R) − ρ₊W(P)], i.e. N = G(R) − M·G(P); S1, S2 follow.
  - Proposition T′ (proved, given Theorem 20): the second eigen-relation M·V₋(P) = ρ₋V₋(R).
  - Lemma P13 (proved, given (L1), (L3)): μ(½; τ) = H₀(τ) − i·c·H₀(−1/τ), H₀ = ⅛R^{−1/4}[μ(R²) − 4A(−R²) − 4R·B_o(R)].
- **v60** (`docs/addendum-v60.md`, `psi_star/v60/`): in the base p = −t the period-4 signs disappear; Lemma P14 (a transform to Gaussian binomial sums); (P) proved via Gauss's identity; **Theorem 42** (proved): (I3), the tail series 𝔱 = (p;p²)∞Σp^{2k²+3k+1}/((p²;p²)ₖ(1 − p^{2k+1})); **Theorem 43** (proved, given Theorems 20, 37): (I1), by comparing two formulas for the same state integrals. Open: (I2) (its V₋-part is the scalar identity (I2−), which alone gives the rigid component) and (I4).
- **v61** (`docs/addendum-v61.md`, `psi_star/v61/`): Lemmas P15, P16 (recurrences with sources, a Wronskian identity); **Theorem 44** (proved): (I2); **Theorem 45** (proved, given Theorems 20, 37, 38): S1 and T; **Theorem 46** (proved, given also (L1), (L3)): N = G\*(R) − M·G\*(P) with an explicit W\*. Open: (I4), i.e. W\* = W.
- **v62–v64** (`docs/addendum-v62.md`–`v64.md`): (I4) rewritten without B, (I4′), and with U₀, (I4″); (B) proved from a Gordon–McIntosh relation (K5), whose printed form as read had (q⁸;q⁸)∞ on the wrong side; **Theorem 47** (proved, classical identities only): s₀ − Δ = −Π𝔪(−t) + 2𝔪(t²)/Π² − ¼Π⁶(t²;t²)∞ with the Appell–Lerch sum 𝔪(q) = m(1, q, −1); **Theorem 48**: 𝔪 = ¼μ(q) − A(−q) given the Lambert series (AL) of μ, hence (I4) and S2. S2 rests on Theorems 20, 37, 38 and five literature formulas: (L1), (L3), (K5), Andrews' relation, (AL).
- **v65, v66** (`docs/addendum-v65.md`, `v66.md`): Zwegers-style proofs of two Mordell laws: **Theorem 49** μ(½;τ) = R^{−1/4}𝔪(R²) − i·c·P^{−1/4}𝔪(P²) − R^{−1/4}φ(R)⁴/(4(R²;R²)³∞); **Theorem 51** R^{−1/8}𝔪(−R) + c(u)P^{−1/8}𝔪(−P) = N₂(u) (= Theorem 39 (III) of v58 without (L)). Both by: the Mordell integral is the only entire function with two quasi-periodicity relations, and a pair of Appell-type sums in R and P satisfies them with cancelling poles. **Theorems 50, 52**: S2 given Theorems 20, 37, 38 only.
- **Spot checks already made** (compare at the end; do not make them your main test):
  - v57: the product formulas and A₁B₀ + A₀B₁ = 2 exactly to R³⁰⁰; the first terms of t(R).
  - v58: μ(q) + 4A(−q) = theta product exactly to q³⁰⁰; Theorem 39 (III) above the axis with N₂ as the period integral of g₂ (four u, 2·10⁻³¹); Corollary H below the axis, continued across the positive real axis (four u, 3·10⁻³⁰). Script `psi_star/v58/check_v57_58.py`.
  - v58 against Mortenson: the Appell forms of A, B, μ and y = m(q, −1; q⁴) + m(q, q²; q⁴) − ¼·theta quotient (`psi_star/v58/mortenson_compare.py`). A test of Theorem 39 through these Appell functions and Zwegers' transformation of m would be independent of (L).
  - v59: the five identities exactly to t³⁰⁰; the first terms of H₀; Lemma P12 at two τ (one with Re τ = −1.1, where the convention R^α = e^{−πiατ} matters). Script `psi_star/v59/check_v59.py`. Theorems 40, 41, T′ and the reduction itself are unchecked.
  - v60: Lemma P14 (random coefficients), the finite identities, Theorem 42 and (I2−) exactly; the modular facts of Step C numerically. Steps A, B of Theorem 43 are unchecked. Script `psi_star/v60/check_v60.py`.
  - v61: Lemma P15, Theorem 44 and Z = 0 exactly to p²⁵⁰; Mordell reciprocity and Lemma P13 numerically. Theorems 45, 46 against an independent N, M are unchecked. Script `psi_star/v61/check_v61.py`.
  - v62–v64: (I4′), (B), (K5) (both placements of e₈), (I4″), Theorem 47 and Theorem 48.1 exactly to t³⁰⁰ against the original definitions of s₀, S[θ]; Lemmas P17–P19 and Steps A, B of Theorem 47 to 40 digits with an own implementation of m and a(ζ). Script `psi_star/v64/check_v62_64.py`.
  - v65, v66: Lemmas P20–P24, Propositions M, M₂, Theorems 49, 51 by quadrature to 30–40 digits at three points each (one with |Re| > 1). Script `psi_star/v66/check_v65_66.py`.
  - v55, v56: Theorems 37, 38 by direct quadrature against the typed-in right sides (`psi_star/v56/check_v55_56.py`); (★) to q¹⁵⁰⁰.
- **Where this round's subjects look weakest** (this brief's view):
  1. S1 and S2 are verified numerically at three τ (3·10⁻²³), all at moderate |τ|. v59 explains them by a reduction whose ingredients are unproved identities (exact to order 600, so unlikely to be false) and a chain of steps (Theorem 40, the projection onto V±, Theorem 41) that only Fable has checked, at three τ with 22 digits.
  2. (L) comes from a paper read through an automatic text extraction that garbled exponents, of a formula that McIntosh says Andrews stated incorrectly in places. It was checked numerically at five α (2·10⁻³⁰), which makes an error unlikely, but the printed statement has not been seen.
  3. Theorem 39 picks one solution in a family; the choice ¼μ(−R) − A(R) is natural but not canonical (v58 §4 item 1).
  4. Theorems 37, 38 have one external check (the spot check), at five points, none near the edges of the range of c₀ or near the poles in a.
  5. The fit of v49 §4 (14 free coefficients on one design) and the Habiro test (rational reconstruction) are as in the round-6 brief.

## 2. Rules

As in rounds 1–6 (`docs/psi-star-stress-test-brief-v1.md` §2): own code; edges first; explicit constants; reproduce any violation by a second method at higher precision; do not edit the addenda or the consolidated documents; labels **holds** (with how close), **holds, different constant**, **violated**, **could not test**.

"Own code": nothing from `psi_star/v38`, `v45/formal.py`, `v48/roots.py`, `v50/habiro_lib.py`, or `v49`–`v66` (including the check scripts of the other instance there). Your own code from earlier rounds (`psi_star/stress4/`, `stress5/`, `stress6/`) may be reused, as round 6 did.

## 3. Numerical pitfalls

All of §3 of `docs/psi-star-stress-test-brief-v6.md` applies (terms beyond all orders, directions, P^{3/4}, rational reconstruction, branches in period integrals, theta pairs near the cusps, Φ_b below the axis). New here:

- **c(u) below the axis.** c(u) = e^{πi/4}u^{−1/2} with the principal root is the continuation from above only across the positive real axis. Continuing across the negative real axis changes the branch. State which continuation you test; the spot check of Corollary H used only Re u > 0.
- **Turning the ray of Lemma P11 (i).** The integrand cosh(πw/2)/cosh(πw) has poles at ±i(k + ½); a ray close to the imaginary axis passes close to i/2 and needs breakpoints there (the spot check lost 23 digits at a ray angle of 1.54).
- **Two variables.** v57 uses τ with Im τ < 0 and R = e^{−πiτ}; v58 uses u = −τ with Im u > 0 and the same R. A prime means "at −1/τ" in v57 and "at −1/u" in v58.
- **McIntosh's μ and A** are second-order functions; this A is not the false theta function A of the Poincaré sphere used in v38–v56. The definitions are in v58's notation.

## 4. What to test, in order of priority

**Priority 1: Observations S1, S2 [v57 §2, §3], now Theorems 45, 50, 52 [v59–v66].**
- The whole sign-twist chapter now rests on Theorems 20 (v30), 37 (v55), 38 (v56). Those three are the single point of failure; test them hardest (Priority 3 below is part of this).
- Theorems 45 and 46 at many τ with your own N, M: n₋ = ½[𝔱(R) − ρ₋𝔱(P)], n₊ + ρ₊n₊′ = 0, N = G\*(R) − M·G\*(P). Fable used three τ, all with |Re τ| < 1. A violation here would mean an error in Theorems 20, 37, 38 or in v59–v61.
- The proof of Theorem 47 (v64 §2–§4) by reading, and Lemma P19 (the elliptic function a and its constant) at points near its poles; Theorems 49, 51 near the real axis (small Im u) and for large |u|, where the quadratures and the Appell sums are hardest; the literature formulas (K5), (AL), (L), (L1), (L3) are no longer needed for S2 and are lower priority.
- Theorem 40 and Theorem 41 at many τ, with your own N (as below): Theorem 40's closed form against N, and the components n± against ½[𝔱(R) − ρ₋𝔱(P)], ½[W(R) − ρ₊W(P)]. v59 used three τ, all with |Re τ| < 1.
- Lemma P13 at many τ; the proofs of Lemmas P14–P16 and Theorems 42, 44 by reading (they are elementary; spot-checked exactly).
- v60's proofs: Steps A and B of Theorem 43 against your own Theorems 20, 37 at many τ; Lemma P14 and Theorem 42 are elementary and spot-checked, so lower priority.
- Branches: v59 sets R^α = e^{−πiατ}; with the principal power the formulas fail for |Re τ| > 1. Test there on purpose. (Correction after round 6b: for powers of P they fail already when |Re(1/τ)| > 1, e.g. τ = 0.5 − 0.05i.)
- Test N + M·N′ = t(R)·V₋(R) and the form of G with your own N, M (round 6's kernel and state integrals, or Theorems 37, 38 implemented by you from the text), at many τ below the axis: near both real half-axes, |τ| small and large, and τ where R̃ is close to the unit circle. v57 used three τ.
- Test the eigen-relations M·V±(R̃) = ρ±·V±(R) and ρ₋ρ₋′ = −1 at the same points.

**Priority 2: Theorem 39 and (L) [v58 §1, §2].**
- (L) at many α, including |α| large and small and arg α near ±π/2; and the two other formulas McIntosh quotes (v58 §3 line b).
- If you can reach a printed source (Andrews 1981; McIntosh 2007; see `docs/library.md` B13, B14), compare (L) as printed.
- Corollary H below the axis on both sides (Re u > 0 and Re u < 0, with your stated branch of c), and near the real axis.
- The explicit solution h of the homogeneous law (v58 §2 remark): is it really a solution, and is h + Ŷ another valid Y in v57's S2 (it should be, if S2 is right)?

**Priority 3: Theorems 37, 38 and Corollaries E, F [v55, v56]** (round 6's Priority 7, left).
- Your own implementation of the right sides from the text, against your own quadrature, at the edges: c₀ with κ̂ near −½ and 3⁄2, a near the poles (a ∈ ℤ + ℤx and a ∈ ½ + ℤ + ℤx), |x| small and large, Im x close to 0.
- Corollaries E and F.

**Priority 4: the complete expansion at q = 1 [v49 §2, §4]** (round 6's Priority 2, left). As in the round-6 brief.

**Priority 5: the Habiro test [v50]** (round 6's Priority 3, left). As in the round-6 brief; Garoufalidis–Scholze–Wheeler–Zagier is in the library (`docs/library.md`) and read in `docs/related-arithmetic.md` §3.

## 5. Deliverables

- `psi_star/stress6b/`: one script per block, fixed seeds, `README.md`, complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v6b.md` in the format of rounds 1–6.
- Work on a branch `stress-test-v6b`. If S1 or S2 fails beyond doubt, stop and report before going on. If time runs short, do Priorities 1–3 and say what was left.

## 6. Context

- `docs/addendum-v39.md`–`v41.md` (the sign twist above the axis: Observation T, Theorem 31, Proposition G′), `docs/addendum-v55.md`–`v66.md`.
- `docs/psi-star-stress-test-v6.md` (what round 6 did, and its code in `psi_star/stress6/`), `docs/psi-star-stress-test-brief-v6.md` (Priorities 2, 3, 7 there).
- `docs/addendum-v53.md` (Proposition P7), `docs/addendum-v51.md` (Lemmas P1, P2, the ϑ_c of §2).
- `docs/library.md`: papers available on request from Mario; Mortenson arXiv:2209.13472 is there (the Appell forms of A, B, μ; note in v58); McIntosh 2007 and Andrews 1981 are wanted.
