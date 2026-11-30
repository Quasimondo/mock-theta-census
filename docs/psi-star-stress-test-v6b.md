# Stress test, round 6b: the sign twist below the axis (v57–v66), Theorem 39 and (L), Theorems 37, 38 at the edges

30 Nov 2026. Written by Claude Opus 5.5 at the request of Mario Klingemann, following `docs/psi-star-stress-test-brief-v6b.md`. Subjects: `docs/addendum-v55.md`–`v66.md` (and v39 for the law). Scripts: `psi_star/stress6b/` (README, complete output in `run_log.txt`). Own code throughout: nothing from `psi_star/v38`, `v45/formal.py`, `v48/roots.py`, `v50/habiro_lib.py` or `v49`–`v66`, including the check scripts there. N and M of the sign-twist law come from my round-4 quadratures of the kernel and state integrals (`psi_star/stress4/h_block.py`). Those quadratures are independent of Theorems 20, 37 and 38, so every test of the chain below is also a test of those three theorems.

Done: Priorities 1, 2 and 3. **Not done: Priorities 4 (the complete expansion at q = 1) and 5 (the Habiro test)**, as well as Theorem 40, Lemma P13 and Steps A, B of Theorem 43 (see the last section).

## Summary

**Nothing is violated. S1 and S2 (Theorems 45, 50, 52) hold at 33 points below the axis with N and M that owe nothing to Theorems 20, 37, 38 or to v59–v66.** Every deviation I met was numerical. In each case it went away at higher precision or with a finer quadrature, and the eigen-relation (a proved statement) was off by the same amount at the same point.

- **The sign twist (P1): holds.**
  - At 25 τ with N, M from the round-4 quadratures, each identity holds to the precision of N, M (20 digits). The τ include Im τ = −0.05 … −3, |τ| = 0.07 … 8.1, Re τ from −8 to 8, and points where |R| or |P| reaches 0.93–0.95.
    - The eigen-relations M·V±(P) = ρ±V±(R): ≤ 6·10⁻²⁰; ρ₋ρ₋′ = −1: ≤ 2·10⁻²¹.
    - S1, N + M·N′ = t(R)·V₋(R): ≤ 1·10⁻¹⁷. That worst value is at 3 − 4i, where N + M·N′ is small (|R| = 10⁻⁵).
    - n₋ = ½[t(R) − ρ₋t(P)]: ≤ 1.7·10⁻¹⁸. Observation T: ≤ 10⁻¹⁹.
    - S2 in v57's form, with my own Π₂: ≤ 1.7·10⁻¹⁸.
    - Theorem 50, N = G(R) − M·G(P) with 𝔪: ≤ 3·10⁻¹⁷. The same with Theorem 39's Y: ≤ 4·10⁻¹⁷.
  - At 8 more points closer to the axis, Im τ = −0.01 … −0.1, N and M come from my implementation of Theorems 37, 38. The round-4 lines are too long there, and my Theorems 37, 38 are tested separately in P3. Everything holds, with |P| up to 0.985 (τ = 8 − 0.3i). Two points reached only 10⁻¹⁰ and 5·10⁻¹⁴ at 20 digits; at 32 digits they hold to 10⁻¹⁹ and 10⁻²³.
  - The branch convention matters, as v59 warns, and earlier than |Re τ| > 1. With the principal power (R/P)^{1/6} instead of e^{−πiτ/6}e^{−πi/(6τ)}, the eigen-relation fails by 1.0 or 1.73 at 30 of the 33 points, including Re τ = 0.5 and −0.5 (where |Re(1/τ)| > 1).
  - v64:
    - Step A of Theorem 47 holds for five z per p, two of them within 10⁻⁶ and 10⁻⁵ of a pole: 10⁻²⁷ generically, 10⁻¹² … 10⁻¹⁶ next to the poles (the pole's size).
    - Step B holds to 2·10⁻²⁹. Lemma P19 holds: a − P/(Π(Q;Q)³∞) − βℓ is constant, to 10⁻¹³ … 10⁻¹⁴ within 10⁻⁷ of the double poles, with β = −𝔱/(Π³(Q;Q)²∞) as in the remark.
    - a(−1/p) − a(−1) = −e₁⁷/(4e₂⁶) to 5·10⁻³⁰, and Theorem 47 to 8·10⁻²⁵, at |p| up to 0.86. I read the proof of Theorem 47 (Lemmas P17–P19, Steps A, B) and found no gap.
  - Theorems 49 and 51 hold near both real half-axes (Im = 0.02–0.05), at |u| = 0.03 and |u| = 10, and with |Re| up to 9: ≤ 10⁻²³ at 25 digits. The three worst points (10⁻¹⁶ … 10⁻¹⁸, Lambert series near |q| = 1) give ≤ 10⁻³¹ at 40 digits. With principal powers Theorem 49 fails at 8 of 11 points.
- **Theorem 39 and (L) (P2): hold.**
  - (L), (L1), (L3) hold at 14 α, with |α| from 0.05 to 40, arg α = ±1.45 and ±1.5, and |q| or |q₁| up to 0.98: ≤ 5·10⁻²⁴. My McIntosh B (typed from memory) agrees with its second form to 10⁻²⁵.
  - Corollary H below the axis holds on both sides of the imaginary axis, with N₂ continued across the positive real axis and c principal: ≤ 5·10⁻²⁵ at 11 u, including ±0.3 − 0.02i and −1.5 − 0.05i. I computed N₂ in two ways (a turned ray, and the period integral with the root continued by hand). Near the negative real axis the ray would have to pass within 0.02 of the poles at ±i/2, so there only the period integral was used.
  - The homogeneous solution h of v58 §2 holds: h + c·h′ = 0 to 6·10⁻²⁵ at four u, |h| up to 69. Replacing Y by Y + h in the sign-twist law keeps the law to 2·10⁻¹⁹ at three τ, while Y + 1 breaks it by 1.5–6.5. So "Y is free up to such h" (S2) is confirmed with my own N, M.
- **Theorems 37, 38 at the edges (P3): hold.**
  - Theorem 37 (J and I) and Corollary F hold at 12 (x, a), against quadrature along b·L\*. The points include a within 10⁻⁷ of 1 + x and of ½ + x, a = 2, ½, −2.3 + 0.4i (|I| = 10⁹) and 3.1 + 1.2i, |x| = 0.09 and 5, and Im x = −0.25. All hold to ≤ 4·10⁻²⁵, except 3.1 + 1.2i, which reaches 8·10⁻¹⁹ at 25 digits and 2·10⁻³⁴ at 40.
  - Theorem 38 and Corollary E hold with κ̂ = −0.49, −0.45, 0, 0.3, 0.5, 1.3, 1.45, 1.49 and −0.3 (x = 4 − 3i): ≤ 8·10⁻²⁵. At κ̂ = −0.49 and 1.49 the admissible strip is 0.01 wide. There the default quadrature gave 10⁻¹¹ and 3·10⁻¹³; with 401 pieces it gives 8·10⁻²⁶ and 2·10⁻²⁵, unchanged with 2001.

---

## Table

### Priority 1: the sign twist below the axis (v57, v59–v66)

| id | where | domain tested | samples | worst value | verdict |
|---|---|---|---|---|---|
| 1.1 | [v39 Prop. T, v57 §1, v59 Prop. T′] M·V±(R̃) = ρ±V±(R); ρ₋ρ₋′ = −1 | 25 τ with N, M from quadrature: 0.3 − 0.6i, −0.2 − 0.5i, 0.7 − 0.9i, 0.5 − 0.05i, −0.5 − 0.1i, −2 − 0.15i, −1 − 0.08i, 0.05 − 0.05i, −0.04 − 0.06i, 0.02 − 0.1i, 3 − 4i, −5 − 2i, 8 − i, −8 − 1.5i, 1.7 − 0.4i, −1.6 − 0.5i, −3.2 − 0.8i, 2.5 − 0.3i, −1.2 − 0.3i, 4.5 − 2i, −0.9 − 1.4i, 0.1 − 3i (22 shown; the remaining three are in the log) | 25 | 6·10⁻²⁰; 2·10⁻²¹ | holds |
| 1.2 | [v57 S1 = Thm 45] N + M·N′ = t(R)·V₋(R) | the same | 25 | 1.0·10⁻¹⁷ (3 − 4i, where \|N + MN′\| is small) | holds |
| 1.3 | [v59 Thm 41, v61 Thm 45] n₋ = ½[t(R) − ρ₋t(P)] | the same | 25 | 1.7·10⁻¹⁸ | holds |
| 1.4 | [v39 Observation T] n₊ + ρ₊n₊′ = 0 | the same | 25 | 1.0·10⁻¹⁹ | holds |
| 1.5 | [v57 S2 / v66 Thm 52] n₊ = ½s₀(R) − ½ρ₊s₀(P) + ½R^{1/8}(−R;R²)∞k₂Π₂, Π₂ by own quadrature | the same | 25 | 1.7·10⁻¹⁸ | holds |
| 1.6 | [v65 Thm 50] N = G(R) − M·G(P), G with 𝔪(−R) = m(1, −R, −1) | the same | 25 | 2.9·10⁻¹⁷ | holds |
| 1.7 | [v58 §0 item 3] the same with Y = R^{−1/8}[¼μ(−R) − A(R)] | the same | 25 | 3.7·10⁻¹⁷ | holds |
| 1.8 | 1.1–1.7 near the real axis, N, M from my Theorems 37, 38 | τ = 1.5 − 0.06i, 2 − 0.1i, 0.5 − 0.02i, −0.5 − 0.03i, −2 − 0.05i, −1 − 0.02i, 0.9 − 0.01i (\|R\| = 0.97), 8 − 0.3i (\|P\| = 0.985) | 8 | at 20 digits ≤ 2·10⁻¹⁶ except −2 − 0.05i (5·10⁻¹⁴) and −1 − 0.02i (10⁻¹⁰, eigen-relation equally off); at 32 digits these two give 10⁻¹⁹ and 10⁻²³ | holds |
| 1.9 | [v59 §0] R^α = e^{−πiατ}; principal powers as control | all 33 points | 33 | principal (R/P)^{1/6}: eigen-relation off by 1.0 or 1.73 at 30 points (from \|Re(1/τ)\| > 1, i.e. already at Re τ = ±0.5) | as claimed |
| 1.10 | [v64 Step A] s₀ = −Π·m(1, p, z) + [a(z) + a(z/p)]/Π for all z | p = −0.4 + 0.2i, 0.55 − 0.3i, −0.8 + 0.05i, 0.1 + 0.85i; z = −1, 0.3 + 1.1i, 2.5 − 0.7i, Q(1 + 10⁻⁶), (1 − 10⁻⁵)/p | 20 | 10⁻²⁴ (\|p\| = 0.86); 10⁻¹² … 10⁻¹⁶ next to the poles | holds |
| 1.11 | [v64 Step B] Δ = −2m(1, Q, −1)/Π² + 2a(−1)/Π | the 4 p | 4 | 1.7·10⁻²⁹ | holds |
| 1.12 | [v64 Lemma P19] a − P/(Π(Q;Q)³∞) − βℓ = C, β = −𝔱/(Π³(Q;Q)²∞) | ζ = 0.7 + 0.4i, 1 + 10⁻⁷, 1/p + 10⁻⁷, Q(1 + 10⁻⁶), −1, −1/p, 3 − 2i | 4 × 7 | 10⁻¹³ (next to double poles of size 10¹⁴) | holds |
| 1.13 | [v64 Lemma P19] a(−1/p) − a(−1) = −e₁⁷/(4e₂⁶); Theorem 47 | the 4 p | 4 | 4.7·10⁻³⁰; 8·10⁻²⁵ | holds |
| 1.14 | [v64 §2–§4] proof of Theorem 47 | read: Lemmas P17, P18, P19, Steps A, B, the conclusion | – | no gap found | correct |
| 1.15 | [v66 Thm 51] R^{−1/8}𝔪(−R) + c(u)P^{−1/8}𝔪(−P) = N₂(u); N₂ by the period integral and by Lemma P11 (i) | u = 0.2 + 0.9i, ±0.5 + 0.05i, 2 + 0.03i, −1.7 + 0.04i, 0.03 + 0.02i, −0.02 + 0.05i, 6 + 8i, −9 + 2i, 1.3 + 0.2i, −2.6 + 0.5i, 0.001 + 0.03i | 12 | 25 digits: 1.9·10⁻¹⁷ (2 + 0.03i), 10⁻¹⁸ (0.001 + 0.03i); at 40 digits 7·10⁻³³ and 4·10⁻³⁴ | holds |
| 1.16 | [v65 Thm 49] μ(½;τ) = R^{−1/4}𝔪(R²) − i·c·P^{−1/4}𝔪(P²) − R^{−1/4}φ(R)⁴/(4(R²;R²)³∞) | τ = 0.3 − 0.8i, ±0.5 − 0.04i, 2 − 0.05i, −1.7 − 0.03i, 0.03 − 0.02i, −0.02 − 0.05i, 6 − 8i, −9 − 2i, −1.1 − 0.5i, 3.3 − 0.4i | 11 | 25 digits: 3·10⁻¹⁶ (2 − 0.05i); at 40 digits ≤ 10⁻³¹; principal powers fail at 8 points (to 10⁷) | holds |

### Priority 2: Theorem 39 and (L) (v58)

| id | where | domain tested | samples | worst value | verdict |
|---|---|---|---|---|---|
| 2.1 | (L) q^{−1/8}A(q) = √(π/(16α))q₁^{−1/8}μ(−q₁) − √(α/(2π))K(α) | α = 1, 2.5, 0.6, 0.05, 0.15, 12, 40, 1.3 + 0.8i, 0.9 − 1.1i, 2e^{±1.45i}, 0.5e^{1.5i}, 8e^{−1.5i}, 0.02 + 0.3i (\|q\| = 0.98) | 14 | 4.8·10⁻²⁴ (α = 0.05) | holds |
| 2.2 | (L1), (L3) (v59 §2, as read in McIntosh) | the same α; B typed from memory, checked against its second form (1.2·10⁻²⁵) | 14 | 3.4·10⁻²⁵ | holds |
| 2.3 | printed statement of (L) | Andrews 1981 and McIntosh 2007 not in reach | – | – | could not test |
| 2.4 | [v58 Cor. H] F(u) + c(u)F(−1/u) = N₂(u) below the axis, N₂ continued across the positive real axis, c principal | u = ±0.4 − 0.7i, ±1.5 − 0.05i, ±0.3 − 0.02i, ±4 − 3i, ±0.02 − 0.03i, −1 − 0.2i | 11 | 5.1·10⁻²⁵ | holds |
| 2.5 | [v58 §2 remark] h + c·h′ = 0 | u = 0.2 + 0.9i, −0.6 + 0.4i, 1.7 + 0.3i, 0.05 + 0.1i | 4 | 6.2·10⁻²⁵ | holds |
| 2.6 | is Y + h another valid Y in S2? | sign-twist law with own N, M at τ = 0.3 − 0.6i, −1.6 − 0.5i, 1.7 − 0.4i; control Y + 1 | 3 | 1.6·10⁻¹⁹; control 1.5 … 6.5 | yes (holds) |

### Priority 3: Theorems 37, 38, Corollaries E, F (v55, v56)

| id | where | domain tested | samples | worst value | verdict |
|---|---|---|---|---|---|
| 3.1 | [v55 Thm 37] J(a/b), I(a/b) against quadrature along b·L\* | x = 0.3 − 0.8i with a = 0.37, 1 + x + 10⁻⁷, ½ + x + 10⁻⁷, 2, ½, 3.1 + 1.2i; x = −0.5 − 0.6i, a = −2.3 + 0.4i (\|I\| = 10⁹); x = 0.05 − 0.08i, 4 − 3i, 2 − 0.25i, −1.5 − 0.25i, 0.8 − 0.15i | 12 | ≤ 4.4·10⁻²⁵, except a = 3.1 + 1.2i: 8.8·10⁻¹⁹ at 25 digits, 2·10⁻³⁴ at 40 | holds |
| 3.2 | [v56 Cor. F] | the same 12 | 12 | 7·10⁻²⁵ | holds |
| 3.3 | [v56 Thm 38] with κ̂ near −½ and 3⁄2 | (x, κ̂) = (0.3 − 0.8i; 0, −0.45, −0.49, 1.45, 1.49), (−0.5 − 0.6i; 1.3), (2 − 0.25i; 0.5), (0.05 − 0.08i; 0.3), (4 − 3i; −0.3) | 9 | 2.5·10⁻²⁵; at ±0.49-type ends 10⁻¹¹ with the default quadrature, 8·10⁻²⁶ with 401 pieces | holds |
| 3.4 | [v56 Cor. E] | the same 9 | 9 | 7.7·10⁻²⁵ | holds |
| 3.5 | my Theorems 37, 38 used for N, M of the law near the axis (1.8) | against the round-4 quadratures at τ = 0.3 − 0.6i, −1.6 − 0.5i | 2 | 3.7·10⁻²¹ | consistent |

---

## Findings, by how much depends on them

1. **The sign-twist chapter stands, and its single point of failure, Theorems 20, 37 and 38, holds where I could test it (1.1–1.8, 3.1–3.5).** N and M from quadrature satisfy S1, S2, Observation T, Theorem 41's components, Theorem 50 and Theorem 52 at 25 points. None of these points was used by Fable, and they include |Re τ| up to 8, |τ| down to 0.07 and |P| up to 0.93. Near the axis (8 more points, Im τ down to −0.01) the same holds with my Theorems 37, 38 in place of quadrature.
2. **The branch convention is necessary well inside |Re τ| ≤ 1 (1.9, 1.16).** With principal fractional powers the eigen-relation fails as soon as |Re(1/τ)| > 1, e.g. at τ = 0.5 − 0.05i. v59 states the convention R^α = e^{−πiατ}, P^α = e^{πiα/τ}, and every formula holds with it; anyone re-implementing must use it for P as well as for R.
3. **Theorem 47's ingredients hold at their singular points (1.10–1.14).** Step A for general z, Lemma P19's constant within 10⁻⁷ of double poles, β = −𝔱/(Π³(Q;Q)²∞) as remarked.
4. **(L) and its companions hold at 14 α, including |α| = 40 and arg α = ±1.5 (2.1, 2.2).** The printed statement remains unseen. The family freedom of Theorem 39 is real: h is homogeneous, and Y + h solves the sign-twist law as well as Y does (2.5, 2.6).
5. **Numerical notes for anyone repeating this:**
   - (a) Near the negative real axis of x, L\* runs within 0.02 of the poles ±i/2 of the Mordell integrand. Computing μ on L\* there cost 10 digits in my first run of 1.8. The line through 0 at the angle (−π/2 − arg x)/2 is a pure Gaussian and is safe.
   - (b) At the ends of the κ̂ range the admissible strip is 0.01 wide and the quadrature needs about 400 pieces.
   - (c) The Lambert series of 𝔪 lose about 8 digits at |q| = 0.91–0.94.
   - (d) Near the negative real axis from below, the turned ray of Lemma P11 (i) must pass within 0.02 of ±i/2. The period integral with the root continued by hand is the better route.

## Not tested

- **Priority 4** (the complete expansion at q = 1, v49 §2, §4) and **Priority 5** (the Habiro test, v50): not done; time.
- **Priority 1:** Theorem 40's closed form; Lemma P13 (superseded for S2 by Theorem 49, which was tested); Steps A, B of Theorem 43 against Theorems 20, 37; the proofs of Lemmas P14–P16 and Theorems 42, 44 by reading; τ with |τ| > 10 near the real axis (12 − 0.5i: the round-4 line is too long, and I did not run my Theorems 37, 38 there).
- **Priority 2:** the printed statement of (L) (Andrews 1981, McIntosh 2007 not in reach).
- From round 6: Theorem 33 directly below the negative real axis within |Im τ| < 0.1; Dabholkar–Murthy–Zagier §9.5; (W3) against a printed source.
