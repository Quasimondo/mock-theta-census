# Stress test, round 12a: the foundations under the proof of M8 and M9 (v35, v87, v88)

2 Dec 2026. Written by Claude Opus 5.5 at the request of Mario Klingemann, following `docs/psi-star-stress-test-brief-v12a.md`.

Scripts: `psi_star/stress12a/` (README, complete output in `run_log.txt`). Own code throughout: nothing from `psi_star/v30`, `v34`, `v35`, `v55`, `v79`–`v99`. Reused: my round 4 (v35's lines, J and I on tilted lines, 𝔉, Φ_b), round 6 (my Theorems 37, 38, line quadrature along b(L* + iη)) and round 9 (q-Borel sums). New: a graded adaptive quadrature on v35's lines, which works right up to the sector, where round 4's trapezoid needed 10⁶–10⁹ nodes.

**Done:** Priority 1 and Priority 2, numerically and by reading.

**Not done:** Priority 3. As in round 11, Zwegers 2012 could not be reached (not open access), and I did not search further, as the brief asks.

## Summary

**Nothing is violated, and the readings found no gap.** Two points in Proposition M (iii) and Lemma P59 are sketched rather than written out; details under Readings.

- **Theorem Y′ holds right up to the sector, to 10⁻²⁰.** κ was placed at distances 10⁻¹, 10⁻², 10⁻³ outside Σ(x), along the normal of each boundary ray, at x = 0.5 + 0.4i, −0.6 + 0.5i, 1.8 + 1.6i (|x| = 2.4). All 18 points hold to 3·10⁻²¹ … 5·10⁻²⁰ with the new quadrature on v35's lines.
  - The line becomes very flat next to one ray (angle 6·10⁻⁴ at distance 10⁻³) and very narrow next to the other (half-window 8·10⁻⁵). Round 4 had stopped at distance 0.03.
  - Where round 4's trapezoid still works (distance 10⁻¹, and 10⁻² at two points) the two quadratures agree.
- **Inside Σ(x) the k = 0 line does not exist, and the next line computes the tail.** At six κ inside (signed distance −0.24 to −1.2), round 4's search finds no line for k = 0. The first strip with a line is k = 1, 2 or 5. There:
  - the full series misses the formula by exactly |Σ_{n<k} tₙ| (1.0 to 13);
  - the tail Σ_{n≥k} meets it to 1.3·10⁻²¹ … 1.5·10⁻²⁰, relative to the larger of |tail| and |νJ_k|. At k = 5 the tail is 2·10⁻¹⁸ against terms of size 750: 20 digits cancel.
- **c₀ = ½ is far from the sector.** κ = (x + 1)/2 lies at distance 0.12 to 3.2 from Σ(x) at five x, including x = −1.5 + 0.15i (the closest) and x = 0.05 + 0.03i.
  - The formula holds at c₀ = ½ + δ, δ = 10⁻¹ … 10⁻⁴, to 10⁻²¹·|ν|.
  - The loss grows like |ν| (up to 10⁴): ν has the pole there and the bracket cancels.
- **Proposition M (iii): ν·J₀ has the predicted pole and no other.** Take a = 0.31 + 0.12i, c₀ = 0.85 + 0.1i. ν has a pole at x* = c₀ − ½ (y = q²).
  - Around x*, (1/2πi)∮ν·J₀ dx = −0.0586818594 − 0.1033523899i at 40 and at 64 nodes. This equals lim(x − x*)·ν·J₀ to all ten digits printed.
  - J₀ itself stays finite (|J₀| = 0.2132).
  - Around a nearby point without pole the integral is 10⁻²³.
  - Around a circle of radius 0.3 crossing the positive real axis it is 10⁻²² (64 nodes). So J₀, computed on v35's lines on both sides, is the holomorphic continuation through the axis.
- **Theorem 89 holds at six new members, and the wrong pairing fails by 1.1 to 7.8.**
  - The members: κ̂ = −0.45, −0.48, −0.499; y within 7·10⁻³ of q, within 7·10⁻³ of q², and within 7·10⁻⁵ of q.
  - Two x, two directions, two a: worst 8.9·10⁻³⁰ at 30 digits.
  - Near y = q the two sides have nearly coinciding poles (|κ_y| up to 211). The 30 digits suffice at these distances.
- **The inputs of Theorem 89 hold at the same members** (two x, 30 digits):
  - Theorem 78: both sums solve their equations to 3·10⁻²⁹.
  - Lemma P51 (ii): (f_μ − f_μ′)/n_Q is invariant under z → Qz to 10⁻³⁰.
  - Lemma P56: L_E·j₀ = 1 to 1.5·10⁻²⁸.
  - Lemma P57 (b): all three relations to 1.4·10⁻²⁹.
  - **Lemma P59 with v91's closed form κ_y = (w̃P;P²)∞/(x·(−E;Q)∞): to 2.5·10⁻³⁰.**
  - Lemma P58 at three new x (one with Re x < 0, one with |x| = 1.6): Theorems 37, 38 (series), the lines b(L* + iη) at two η each, and v35's tilted lines agree to 1.4·10⁻²⁵. All three are my own independent routes.
- **Theorem 88 holds direction by direction off the lattice, and Theorem 84's pairing is settled.**
  - Three x, five z, three α: 1.3·10⁻²⁹ or better.
  - With ν → 1/ν (Theorem 84 as written) it fails at every point. The margin is 0.1 to 9.5 at generic z and α, and it shrinks where it should. At α = 0.48 + 0.03i, near ½ where the two directions coincide, it is 0.025 to 0.41. At 10⁻² from z = −1 it is 0.003 to 0.19. At 10⁻³ from z = −1/Q it is 1.1·10⁻⁴ to 0.008. The smallest margin found is 1.1·10⁻⁴ (x = −1.1 − 0.4i, α = 0.48 + 0.03i, 10⁻³ from −1/Q).
  - So the wrong pairing is not blind off the lattice. Its failure goes to zero exactly at the lattice points, which is round 9's blindness.
  - v87's relation of the kernel integral (Lemma P56 at c₀ = −x/2) holds at x = 1.3 − 0.25i and −2.2 − 0.9i to 2.5·10⁻³⁰.

## Table

### Priority 1

| id | where | domain tested | samples | worst value | verdict |
|---|---|---|---|---|---|
| 1.1 | [v35 Thm Y′, Lemma L (i)] k = 0 outside Σ(x), approaching it | x = 0.5+0.4i, −0.6+0.5i, 1.8+1.6i; both boundary rays; distance 10⁻¹, 10⁻², 10⁻³; 20 digits | 18 | 5·10⁻²⁰ (all distances) | holds |
| 1.2 | the same, round 4's uniform trapezoid (second method) | where ≤ 1.5·10⁵ nodes suffice | 8 | 4.7·10⁻²⁰ | holds; agrees with 1.1 |
| 1.3 | [v35 Lemma L (i), (iv)] inside Σ(x): no line for k = 0; full series against the formula of strip k (control) | 6 κ, signed distance −0.24 … −1.2; k = 1, 2, 5 | 6 | control fails by exactly \|Σ_{n<k} tₙ\| = 1.0 … 13 | as stated |
| 1.4 | [v35 Thm Y′] the tail Σ_{n≥k} inside Σ(x) | the same | 6 | 1.5·10⁻²⁰ (round 4); adaptive 9·10⁻¹⁴ at k = 5, where 20 digits cancel | holds |
| 1.5 | [v96 Thm 100's case] κ = (x+1)/2 ∉ Σ(x); the formula at c₀ = ½ + δ | 5 x (incl. −1.5+0.15i, 0.05+0.03i); δ = 10⁻¹ … 10⁻⁴ | 5 + 16 | distance to Σ ≥ 0.125; formula 2·10⁻¹⁷ at δ = 10⁻⁴ (= 10⁻²¹·\|ν\|) | holds |
| 1.6 | [v35 Prop M (iii)] ν·J₀ in x: residue at the pole of ν, no other pole, continuation across the positive axis | a = 0.31+0.12i, c₀ = 0.85+0.1i; circles around x* = 0.35+0.1i, around 0.5+0.2i, around 1.2 (radius 0.3) | 3 circles × 2 rules | residue = lim(x − x*)νJ₀ to 10 digits; empty circles 1.6·10⁻²³, 1.2·10⁻²²; J₀(x*) finite | holds |
| 1.7 | [v88 Thm 89] new members | x = 0.3−0.6i, −0.4−0.7i; κ̂ = −0.45, −0.48, −0.499; \|y/q − 1\| = 7·10⁻³, 7·10⁻⁵; \|y/q² − 1\| = 7·10⁻³; α = 0.2+0.1i, −0.33+0.27i; 2 a; 30 digits | 24 (× 2 a) | 8.9·10⁻³⁰; control (ν → 1/ν) 1.13 … 7.8 | holds |
| 1.8 | [v81 Thm 78] the sums solve (E_{Q,E}), (E_{P²,−w̃P}) | the members of 1.7 (4 each x) | 16 | 3.0·10⁻²⁹ | holds |
| 1.9 | [v84 Lemma P51 (ii)] (f_μ − f_μ′)/n_Q invariant under z → Qz | the same | 8 | 1.1·10⁻³⁰ | holds |
| 1.10 | [v88 Lemma P56] L_E·j₀ = 1 | the same | 8 | 1.5·10⁻²⁸ | holds |
| 1.11 | [v88 Lemma P57 (b)] the three relations | the same | 24 | 1.4·10⁻²⁹ | holds |
| 1.12 | [v88 Lemma P59, v91] 𝒦_y[n_P] = κ_y·n_Q, κ_y = (w̃P;P²)∞/(x(−E;Q)∞) | the same; \|κ_y\| = 1.1 … 211 | 8 | 2.5·10⁻³⁰ | holds |
| 1.13 | [v88 Lemma P58] the lines b(L* + iη) give I and J₀; also v35's tilted lines below the axis | x = 1.1−0.35i, −0.7−0.45i, 0.2−1.6i; two η each, κ̂ = 0.64, −0.17, −0.13 | 3 × 6 | 1.4·10⁻²⁵ (25 digits) | holds |
| 1.14 | [v30 Prop Q (i)] below the axis | covered by round 9 (p1.py c) and by 1.11 here | – | – | holds (earlier round) |

### Priority 2

| id | where | domain tested | samples | worst value | verdict |
|---|---|---|---|---|---|
| 2.1 | [v87 Thm 88] the pair off the lattice, direction by direction | x = 0.3−0.6i, −1.1−0.4i, 0.9−1.3i; three generic z, z 10⁻² from −1, 10⁻³ from −1/Q; α = 0.2+0.1i, −0.33+0.27i, 0.48+0.03i | 45 | 1.3·10⁻²⁹ | holds |
| 2.2 | [v84 Thm 84's pairing] ν → 1/ν off the lattice | the same | 45 | fails everywhere; margin 0.1 … 9.5 generic, 0.025 … 0.41 at α near ½; smallest 1.1·10⁻⁴ (10⁻³ from −1/Q, α near ½) | the written pairing is wrong off the lattice; v87's is right |
| 2.3 | [v87 §4 item 1 = Lemma P56 at c₀ = −x/2] | x = 1.3−0.25i, −2.2−0.9i; two a | 4 | 2.5·10⁻³⁰ | holds |

## Readings

| item | read | verdict |
|---|---|---|
| v35 Lemma L (i)–(iv) | line by line | **holds** |
| v35 Theorem Y′ | line by line | **holds** |
| v35 Proposition M (i)–(iii) | line by line | **holds**; (iii) is a sketch (see below), fillable, and confirmed numerically (1.6) |
| v30 Lemma E, Proposition E (as used by Prop M (iii)) | line by line | **holds**, given Lemma Φ of v16 (not re-read) |
| v88 Lemma P56, both proofs | line by line | **holds** |
| v88 Lemma P57 | line by line | **holds**, given (B1) of v12 and Proposition Q (i) of v30 (not re-read; both tested numerically, 1.11 and round 9) |
| v88 Lemma P58 | line by line | **holds** |
| v88 Lemma P59 | the proof's reduction to c₀ = 0 | **holds**, given Lemma P50 of v83 and Theorem 64 of v73 (not re-read); the constant agrees with v91 (1.12) |
| v88 Theorem 89, steps 0–1 (steps 2–4 and Lemma P60 in round 11) | line by line | **holds** |
| v81 Theorem 78 | line by line | **holds**, given Theorem 77 (a) of v79 (not re-read) |

**Lemma L.**
- (i) I redid the computation. h(s_k) − h(−c_b) = Re(e^{i(δ−β)}u)/|b| with u = κ + kx + (x+1)/2, using (b + 1/b)/2 = (x + 1)/(2b). The failing set for θ ∈ (−β, π/2 − |β| − β) is the set of directions [π/2 + β, π + β + |β|]. For β ≥ 0 these run from ib to −x; for β < 0 from ib to −1. Each is the cone of the three generators.
- The other half of the window, h(s_k) > h(s_{k−1}), always holds: h(ix/b) = |b|cos(δ + β) > 0.
- (ii)–(iv) are correct. The residue in (iv) I checked again under P56 below.

**Theorem Y′.**
- The proof for k = 0 is continuation in κ on ℂ ∖ Σ(x). That set is connected: the complement of a closed convex sector of opening π/2 + |β| < π.
- At the poles of ν the bracket must vanish, because the left side is entire in y. The proof says "the statement is a limit". That is the identity theorem for a meromorphic right side equal to a holomorphic left side on an open set. Correct.
- Numerically (1.5) the loss next to such a pole is the expected cancellation ~|ν|.

**Proposition M (iii).** It extends Lemma E of v30 from lines through 0 to shifted lines "with the same proof and other constants". I checked the three places that change:
- Re(by) ≤ const instead of ≤ 0 on the left half;
- the factor e^{2π|y₀|/|b|} in the product;
- the Faddeev-integral bound near x₀ > 0, which picks up e^{const}.

Each needs, besides what is said, that the shifted line stays at positive distance from the zeros of the finitely many factors 1 + q^{n+½}e^{2πby} that can be large. The proposition assumes exactly this ("at positive distance from the zeros and poles"). The sketch is right, but it is a sketch: the constants are not written out. Test 1.6 confirms the content, including the crossing of the positive axis.

**Lemma P56.**
- *The shift.* 1/Φ_b(s + ib) = (1 + e^{πix}e^{2πbs})/Φ_b(s), from the shift equation at y = s + ib/2. The exponent is −πi(s+ib)² + 2πv(s+ib) = −πis² + 2πbs + πix + 2πvs + 2πivb. Correct.
- *The residue.* The kernel's residue at s₀ is −b/2π. e^{−πis₀² + 2πvs₀} = e^{−πic₀²/x + 2πiac₀/x + πia + πix/4} (I expanded κ² and a₁κ). So 2πi·Res = 1/ν_y(a). Correct.
- *The multiplier.* ν_y(a + x) = (Q^{1/2}/E)ν_y(a). With e^{2πivb} = z/E this gives L_E·j₀ = 1 term by term.
- *The half-plane κ̂ > −½.* Checked through the map κ ↦ iκ/x: the apex goes to height −½, the generators to heights Re b/Im x < 0, 0 and −1.
- The second proof (continuation on 𝒟) is also correct.

**Lemma P57.**
- (a) For i₀, i₁, the step a → a₁ (z → z/E) and the multipliers are right.
- (b) The first relation is the kernel identity k + (1 − k) = 1, on a line above all poles of 1/Φ_b. The second uses (B1) of v12 with P·e^{2πiu/b} = T/w̃ at u = (a₁ − 1)/b. The third is the definition.
- (c) is algebra with the equation of g at w = −TP².

**Lemma P58.** I checked the geometry of the double sector S: no poles in S for small θ₁, the bound for r ≥ 0 by shifting the height by k units, and the Gaussian. The bound on the product, C·X^C·exp((log X)²/(2 log(1/|Q|))), is the standard estimate for Π(1 + |Q|^{j+½}X). Correct. Numerically the series route, two η and the tilted line agree (1.13).

**Theorem 89, steps 0–1.**
- *Step 0.* w̃P = e^{πi(2c₀+1)/x} ∈ P^{−2ℕ₀} gives c₀ = −½ − k + mx with m = κ̂ − ½. Then m ≥ 0 because m is an integer > −1, and −E = Q^{−m}. In the other direction, −E = Q^N gives κ̂ = ½ − N. So y ∉ q^ℕ together with κ̂ > −½ gives −E ∉ Q^ℤ. Correct.
- *Step 1.* The poles of f_μ (θ₁(μQ^{−n}z) = 0, i.e. −μz ∈ Q^ℤ) and of g_ν(−T) (νT ∈ P^{2ℤ}) are both a ≡ ½ − α mod ℤ + xℤ; I checked both reductions. j₀, i₀, i₁ are entire in a.

**Theorem 78.**
- (a) h₀ = −1/(1 + s) and h_{n−1} = h_n·Bⁿ(1 + sBⁿ). Correct.
- (b) Euler's expansion and the geometric series give B^{j(j−1)/2 + j} = B^{j(j+1)/2}. Correct.
- (c) The Borel images xĤ ↦ ξφ(Bξ) and Ĥ(Bx) ↦ φ(Bξ) are correct. The convergence and the operator identities are taken from Theorem 77 (a) of v79.

## Findings, by how much depends on them

1. **The foundations hold.** Theorem Y′ holds right up to the closed sector, and Proposition M (iii) holds, including the continuation across the positive axis and the residue at a pole of ν. Theorem 89 holds at members near both boundaries of its domain, with all its inputs, including v91's closed form of κ_y. These are the results Theorem 100 and the law below the axis rest on.
2. **Theorem 84's pairing is settled off the lattice.** As written (β ↦ β/u, here ν → 1/ν) it fails at every point off the lattice: margins 0.1 to 9.5 generically, never zero. v87's pairing holds to 10⁻²⁹. The failure tends to zero exactly as z approaches the lattice points (10⁻⁴ at 10⁻³ from −1/Q), which is why round 9 could not see it.
3. **A method for J next to the sector.** Round 4's trapezoid needs up to 10⁹ nodes at distance 10⁻³. A tanh-sinh quadrature on the same line, graded towards the projections of the nearby poles, needs a few seconds. It is reusable for later rounds.
4. **Proposition M (iii) is a sketch.** It is correct, and confirmed numerically, but the constants of the extended Lemma E are not written out. Worth one paragraph in v35 if it is consolidated.

## Not tested

- Zwegers 2012 (Priority 3): not reachable; not searched again.
- Not re-read, but each tested numerically here or earlier:
  - Lemma Φ of v16 (under Lemma E);
  - (B1) of v12 (under P57 (b): 1.11);
  - Proposition Q (i) of v30 (round 9, 1.11);
  - Lemma P50 of v83 and Theorem 64 of v73 (under P59: 1.12);
  - Theorem 77 (a) of v79 (under Theorem 78: 1.8).
- Theorem Y′ for k < 0 (poles at y = q, …, q^{−k}): not tested.
