# Brief: stress test, round 6: the complete expansion at q = 1, the Habiro-ring test, the period integrals behind v38, the other sides of all fifth-order functions, and the state integrals below the axis (addenda v49–v56)

30 Nov 2026. For a fresh session with access to this repository. Written by Claude Opus 5.5 at the request of Mario Klingemann, after round 5, and extended as v51–v56 came in. The author of this brief wrote none of v49–v56; it spot-checked each of them (check notes at the top of each addendum).

**The round in one paragraph.** Eight addenda, written in one day. Two of them are numerical studies (v49: the complete expansion of 𝒪 at q = 1; v50: the Habiro-ring integrality test). Six contain new theorems, all with a single author and no reader yet: Proposition K′ (v49), Theorems 33, 34 (v51, v52: the kernel integrals are period integrals of a weight-3/2 theta pair; the false theta pairs of v38 are their Eichler integrals), Proposition P7 and Theorems 35, 36 (v53, v54: the general principle, and the other sides of all ten fifth-order functions and of the third-order pair), Theorems 37, 38 (v55, v56: every state integral of the family below the axis in closed form). The theorems are the priority; v51–v53 carry the most weight, because v54–v56 and the README's main finding about "the other side" rest on them.

## 1. Where things stand

- **Round 5 is done** (`docs/psi-star-stress-test-v5.md`, scripts `psi_star/stress5/`): v48, no claim about the expansions, the dual factor or Proposition K violated; three corrections (rounding of the 34-term sum fails at 31 of 418 n; a second exponential beyond all orders at odd N; the dual coefficients at real w depend on the resummation). Read it first: its methods (growth scans with free exponents, rays near the imaginary axis where the dual nome is visible above the truncation) are the ones this round needs.
- **v49** (`docs/addendum-v49.md`, `psi_star/v49/`) answers round 5. Its claims, with their labels:
  - **Verified (§2):** at q = 1 the extra term is ∓i·c₀·e^{−31π²/(20w)}·S^σ(w), S^σ the primary series with √5 → −√5; −i for arg w > 0, +i for arg w < 0.
  - **Proved, given Proposition J (v43) and Theorem 32 (c) (v42) (§3): Proposition K′.** 𝒪(q) = A(P)·J₀ + i·P^{3/4}·B(P)·J₂ and Σ(−1)ᵐq^{m(m+1)/2}/(q²;q²)_m = O₂·J₀ + E₀·J₂, with P = p², A(P) = Σ(−1)ᵏP^{k²}/(P;P)_{2k}, B(P) = Σ(−1)ᵏP^{k(k+2)}/(P;P)_{2k+1}. Checked by its author at seven w, 5·10⁻²⁶.
  - **Verified (§3):** J₀ ~ c₀e^{π²/(20w)}S(w), J₂ ~ c₀e^{−π²/(20w)}S^σ(w): the two state integrals are the two saddles.
  - **Verified (§4): the complete expansion at q = 1**, 𝒪(e^{−w}) = c₀e^{π²/(20w)}S(w)A(P) + i·c₀e^{−31π²/(20w)}S^σ(w)B(P) for arg w < 0 (complex conjugate for arg w > 0), from a 14-coefficient fit on 44 points near the imaginary axis.
  - **Verified (§5):** at ζ = e(1/3) the extra term is ±i·conj(c₀(ζ))·e^{−31π²/(180w)} times the Galois-conjugate series. The sign rule across N is unknown (opposite at N = 1 and N = 3).
  - **Remark (§6):** the Bessel series of each primary term Z_N(n) converges (ratio of consecutive terms → −1/8 for N odd, modulus ½ for N even); those of the dual terms diverge.
- **v50** (`docs/addendum-v50.md`, `psi_star/v50/`): the Habiro-ring integrality test of `docs/related-arithmetic.md` §3.3.
  - **Verified to order 30 (§2):** for R₀, R₁ (the Nahm sums behind ψ₁\*, ψ₀\*), f(h)f(−h) written in u = q − 1 has denominators that are powers of 3 only; for G(i), G(ir) powers of 2 and 3; at the golden saddle of 𝒪 the series f itself is integral away from 2, 3, 5. Controls: f itself, f(h)·f̄(−h) and the Rogers–Ramanujan sum.
  - **Verified to order 16 (§3):** for Σ sᵏq^{k²}/(q;q)_k with s of order N = 2, 3, 4, 5, 6, 8, 12, the trace of f(h)f(−h) over all saddles has denominators only at the primes dividing the norm of 1 + 4s.
  - **§4:** S^σ(w) = S(−w), so J₂ is asymptotically J₀ at −w.
  - The figure-eight validation uses coefficients quoted **from memory**, and the prediction itself is taken from `related-arithmetic.md` §3 (the author of v50 could not open the paper; the author of this brief read it).
- **Spot checks already made** (do not repeat them as your main test, but you may compare at the end):
  - v49 §2, §4: the extra term at q = 1 is ∓i·c₀e^{−31π²/(20w)}S^σ(w), to 1.2·10⁻¹⁷ at |w| = 1/40 on arg w = ±1.5, with S from v45's `formal.py` (`psi_star/v49/check_v49.py`).
  - v50 §2: R₀, R₁ with v45's `formal.py` (exact over ℚ(√−3)) to order 16: f(h)f(−h) only 3, f itself every prime up to 17; §4: S^σ(w) = S(−w) to w²⁰ (`psi_star/v50/check_v50.py`).
  - v51, v52: Theorem 33 from the q-series of φ₀, φ₁; Theorem 16 with Lemma P5 (i); Theorem 34 through the continued period integral (`psi_star/v52/check_v51_52.py`, 10⁻³¹). Zwegers' Proposition 4.13 compared: his G_{5,2} in the block (φ₀, φ₁) equals v51's R to 3·10⁻²⁵ (`psi_star/v52/zwegers_compare.py`), so the shadow normalisation of Corollary B is his.
  - v53, v54: the factor −3/2 against Costin–Dunne–Saraeb (literature); χ₀, χ₁, f⋆ outside the disc by direct summation (`psi_star/v54/check_v53_54.py`).
  - v55, v56: Theorems 37, 38 by direct quadrature against the typed-in right sides; (★) to q¹⁵⁰⁰ (`psi_star/v56/check_v55_56.py`).
- **Where v49 and v50 look weakest** (this brief's view):
  1. Proposition K′ is the only proved statement, checked by its author only, at seven points, three of them with a sizable dual nome.
  2. The complete expansion at q = 1 (v49 §4) rests on one fit with 14 free coefficients on one design of points; B(P) is seen only from P⁰ to P⁶, and the fit errors grow to 10⁻³ at P⁶.
  3. The sign of the extra term has no rule (N = 1 against N = 3), and its constant at N ≥ 5 is not known in closed form.
  4. "The Bessel series converges" depends on the large-order behaviour c_j ~ K·Γ(j)/Sʲ, verified only to about 40 orders.
  5. v50 builds its exact coefficients by rational reconstruction from ball arithmetic; the reconstruction was not checked against an exact computation beyond the first coefficients, except by the spot check above (to order 16, for R₀ and R₁ only).
- **Where v51–v56 look weakest** (this brief's view):
  6. Square-root branches. Theorems 33, 34 and Lemmas P5, P6 turn on which branch of (z + τ)^{−1/2} is meant on which part of a path, and on continuations across cuts onto a second sheet. A sign error there is invisible at generic points and shows only near the cuts; all checks so far (the author's and the spot checks) are at generic points.
  7. Everything about the fifth order inherits the law (Q2) of χ₀, χ₁ through Theorem 17 (v24). (Q2) is now confirmed by two transcriptions of Gordon–McIntosh (arXiv:2604.20034 and Costin–Dunne–Saraeb (153)) and numerically to 6·10⁻³¹, but nobody in the project has read Gordon–McIntosh's derivation.
  8. Proposition P7 is stated generally; it is used at three kinds of points (τ, −1/x, 4x). Its uniqueness part is Proposition X (iii) of v38 and needs a law of a vector into itself (with ρ² = 1); for Ψ̂ (v52) that is not the case and v53 says so, so there the statement is Theorem 34, not uniqueness. Check in each use which of the two is claimed and that the hypotheses (a), (b) of P7 hold.
  9. Theorem 36 rests on the third-order law (W3), quoted from memory.
  10. Theorems 37, 38 are proved for the integrals along the line b·L\*; that this is the same integral as along the line of v38 is claimed "by turning the line" and checked numerically by the author only. The range condition −½ < κ̂ < 3⁄2 of Theorem 38 is an edge to test.

## 2. Rules

As in rounds 1–5 (`docs/psi-star-stress-test-brief-v1.md` §2): own code; edges first; explicit constants; reproduce any violation by a second method at higher precision; do not edit the addenda or the consolidated documents; labels **holds** (with how close), **holds, different constant**, **violated**, **could not test**.

"Own code" here means: **do not use `psi_star/v48/roots.py`, `psi_star/v50/habiro_lib.py`, `psi_star/v45/formal.py`, or any script of `psi_star/v38`, `v51`–`v56` (including the check scripts of the other instance there) to produce the numbers under test.** Write your own saddle-point expansion (exact over ℚ(√d), or high precision plus reconstruction checked against exact arithmetic), or fit from direct sums as rounds 4–5 did. The state integrals may be computed with your own quadrature; `psi_star/v12/common.py` only for comparison.

## 3. Numerical pitfalls

All of §3 of `docs/psi-star-stress-test-brief-v5.md` applies (precision from the largest term in direct sums; the expansion parameter; branch cuts in ball arithmetic; close rates). New here:

- **Terms beyond all orders.** The extra term at q = 1 is 10⁻²⁰ of the primary at |w| = 1/40 on arg w = 1.5 and 10⁻³⁰ at 1/60. The primary series must be truncated so that its error is far below that: about 30 orders at |w| = 1/60 (with 22 orders the spot check saw 10⁻⁵ relative error at 1/60, entirely truncation). Its factor A(P) = 1 − P − P² − … must be included: |P| is only e^{−11} below the extra term at |w| = 1/40, arg w = 1.5.
- **Directions.** The extra term is invisible for |arg w| ≲ 1.3 (it is below the truncation there). Work at |arg w| between 1.45 and 1.57.
- **P^{3/4}** is e^{−3πi/(2x)} in Proposition K′, not a principal power of P.
- **Branches in period integrals.** In ∫₀^{i∞} g(z)(z + τ)^{−1/2}dz the root is principal only while z + τ stays in the upper half-plane. When −τ lies in the upper half-plane (τ below the axis) the path must pass to the right of −τ, and the second-sheet versions (Lemma P5 (ii)) use the branch 0 < arg < 2π. Test both sides of each cut explicitly.
- **Theta pairs near the cusps.** ĝ and g^{AB} converge slowly near z = 0 and z = −1; use their transformation laws (Lemmas P1, P4) there, and check those laws first.
- **Φ_b below the axis.** v55 §1 writes it as the product (−P·e^{2πy/b}; P²)∞/(−Q^{1/2}·e^{2πby}; Q)∞, which is convenient and was used by the spot check; for an independent test, also compute it the way v38 did (unitarity), or by Faddeev's integral where it converges.
- **Rational reconstruction.** If you reconstruct exact coefficients from floating point, check the reconstruction against exact arithmetic for the first orders, and work with enough digits that the denominators (81–114 digits at order 30 in v50) are far from the uniqueness limit.

## 4. What to test, in order of priority

**Priority 1: Proposition K′ [v49 §3].**
- Read the proof (it uses Proposition J for k = 0 and k = 2, and Theorem 32 (c) for the determinant). Is every step right, in particular the sign patterns and the identification E₂ = A(P), O₀ = i·P^{3/4}·B(P)?
- Test both identities with your own state integrals at edges: |p| close to 1, Re x < 0, x near the real axis, and points where q is near a root of unity other than 1. v49 tested seven points, three with |p| ≥ 0.002.
- Test the asymptotic claims J₀ ~ first saddle, J₂ ~ second saddle by quadrature at small |w| in several directions, and whether J₂/J₀ at −w is what §4 of v50 (S^σ(w) = S(−w)) implies.

**Priority 2: the complete expansion at q = 1 [v49 §2, §4].**
- On rays near the imaginary axis (|arg w| from 1.45 to 1.5655, both signs), with your own primary series to enough orders: is 𝒪 − c₀e^{E/w}S(w)A(P) equal to ±i·c₀e^{−31π²/(20w)}S^σ(w)B(P) to the precision available? Determine the coefficients of A and B **separately** from the fit of v49 (for example one at a time by Richardson in |P|, or by changing the design of points), and as far as you can: v49 has A to P⁷ and B to P⁶, with the last ones at 2 % and 10⁻³.
- Is anything else present below the extra term (a third exponential)? v49's fit residual was 7·10⁻³⁰; is that the size of the next layer, or noise?
- The sign: −i for arg w > 0 at q = 1. Check it, and check at ζ = e(1/3) that it is +i·conj(c₀) for arg w > 0 (v49 §5). If you can, find the extra term at N = 5 and N = 7 (round 5 found its exponent and modulus) and its constant and sign. A rule for the sign would be a finding.

**Priority 3: the Habiro test [v50 §2, §3].**
- With your own exact series: R₀, R₁, G(i), G(ir) and the golden saddle of 𝒪, to order 30 or beyond. Do the denominators of f(h)f(−h) in u stay at 3 (R₀, R₁) and at 2, 3 (G)? Is f at the golden saddle integral away from 30 to higher orders?
- **The prediction itself.** Read §1.6–1.7 of Garoufalidis–Scholze–Wheeler–Zagier (arXiv:2412.04241; see `docs/related-arithmetic.md` §3 and `docs/library.md`) and say whether the statement v50 tests is their statement (symmetrisation, the variable u = q − 1, which primes may appear), and whether their theorems cover these sums (half-integral A with the base q², a phase s). If they do not, the test is still evidence, but say so.
- **The figure-eight validation** quotes coefficients from memory (11/(72√−3), 697/(2(72√−3)²)). Check them against a printed source if you can reach one (Garoufalidis–Zagier; `docs/library.md`), or against your own expansion of the Kashaev invariant's series.
- **Traces (§3):** reproduce at least N = 3, 4, 6 (the quartic fields of `related-arithmetic.md` §1) to order 16, and say whether the prime set {primes of the norm of 1 + 4s} also holds for N = 7 or 10.

**Priority 4: the Bessel series [v49 §6].**
- Does Σ_j c_j·(E/n)^{(j+1)/2}·I_{j+1}(2√(En)) converge for the primary terms at q = 1, −1, i? Compute the ratio of consecutive terms to j = 60 or more at several n, and compare the full sum with v48's truncated one at the n of round 5's rounding test (P3). Does using the full sum change any of round 5's 31 rounding failures?

**Priority 5 (added after v51, v52): the period integrals [v51, v52].**
- **What they claim.** Theorem 33 (v51, proved given Theorem 28 (ii)): the kernel integrals N(τ) of (φ₀, φ₁) are the period integral κ∫₀^{i∞} ĝ(z)(z + τ)^{−1/2}dz of a weight-3/2 theta pair ĝ with the characters of v38; consequences: Observation F1 of v38 as a theorem (Corollary A), the shadow of (φ₀, φ₁) (Corollary B), the Mordell pair of v24 as a period integral (Corollary C). Theorem 34 (v52, proved given Theorems 16, 17): the other side of ψ₀, ψ₁ is −½(A(Q²), Q·B(Q²)), via the second sheet of the period integral (Lemma P5) and the involution z → −4/z (Lemma P4).
- **Already spot-checked** (`psi_star/v52/check_v51_52.py`, own code): (F0) for all m; Lemmas P1 (ii), P4 at two points; Theorem 33 from the q-series of φ₀, φ₁ at three τ above the axis; Lemma P5 (i) with Theorem 16 from the q-series at two x; Theorem 34 through the continued period integral at three x below the axis; all to 10⁻³⁰.
- **What is left for you:** read the proofs (Lemma P2 with the interchange of sum and integral; the root bookkeeping in the second half of Theorem 33's proof and in Lemma P5 (ii), where a sign error would be invisible at generic points but would show near the cuts); test at edges: τ near the negative real axis from both sides, x near the positive and negative real axes, |τ| small and large; test Corollary B (the completion transforms under τ → −1/τ and τ → τ + 2, with the stated ∂/∂τ̄) at points of your choice; the shadow normalisation is already confirmed against Zwegers' thesis (Proposition 4.13; see above); compare it with Dabholkar–Murthy–Zagier §9.5 (their Q₃₀, whose theta coefficients are 2 − χ₀, χ₁) if you can work out their normalisation.

**Priority 6 (added after v53, v54): the other sides of all ten fifth-order functions, and order 3 [v53, v54].**
- **What they claim.**
  - Proposition P7 (v53, proved): if the remainder of a weight-½ S-law is a period integral k·∫₀^{i∞}h(w)(w + u)^{−1/2}dw of a weight-3/2 theta vector, the unique solution below the axis is the Eichler integral k·∫_{−u}^{i∞}h(w)(w + u)^{−1/2}dw, and k·∫_{−ū}^{i∞} completes every solution above.
  - Lemma P6 (v53): M(x) = 2κ·J₀·Π(4x) on the whole cut plane (in the variable 4x the kernel integral stays on the first sheet).
  - Theorem 35 (v53): the other sides of all ten fifth-order functions, with Q = 1/q: φ₀(−q) → ½A(Q), φ₁(−q) → −½B(Q); F₀ − 1 → −½A(Q), F₁ → −½Q·B(Q); χ₀ − 2 → −(3/2)A(Q), χ₁ → −(3/2)Q·B(Q) (a uniqueness statement, given the law (Q2)); ψ₀ → −½A(Q²), ψ₁ → −½Q·B(Q²); f₀ → A(Q²), f₁ → Q·B(Q²).
  - Theorem 36 (v54, given the classical third-order law (W3), quoted from memory): below the axis f → 2ψ(Q), ω → −Q·W(Q). The q-series f⋆ has the same outside value; the defining series of χ₀, χ₁ outside the disc give only 2/3 of the law's value: χ₀(1/q) = 2 − A(q), χ₁(1/q) = −q·B(q).
- **Already checked** (notes at the top of v53, v54): the factor −3/2 is Costin–Dunne–Saraeb's (their X⁽⁵⁾ = −⅔(χ₀ − 2, Qχ₁) continues to (A, Q·B), their Theorem 3.28), and (Q2) equals their printed (153); the table satisfies (R1), (R2), (A0) exactly; the q-series values of χ₀, χ₁, f⋆ outside the disc by direct summation at a few points.
- **What is left for you:**
  - Read Proposition P7 (the uniqueness part and the completion) and Lemma P6 (the change of variable 4x and the claim that the path stays on the first sheet).
  - Test Theorem 35 for F₀, F₁, f₀, f₁ and χ₀, χ₁ directly: continue each law below the axis with your own kernel or Mordell integrals and check that the stated vector satisfies it, at points of your choice including near the real axis. v53 tested a few points per pair.
  - Theorem 36: test (W3) against a printed source if you can reach one (Watson 1936; Zwegers 2001, his ref. [30] — the thesis in the library states the third-order vector but does not prove its law), and the solution below the axis independently.
  - The 2/3: confirm that the law's other side and the q-series outside of χ₀, χ₁ really differ (both computed by you), and look for any other q-series representation of χ₀ that converges outside the disc (for example through Ramanujan's relations, or a Hecke-type double sum) and has the law's value.

**Priority 7 (added after v55, v56; lowest priority): the state integrals below the axis for general z and y [v55, v56].**
- **Claims:** Theorem 37 (v55): below the axis J(a/b) and I(a/b) are a Rogers–Ramanujan-type sum N_Q(1/z) times Mordell integrals μ(a), μ(a − ½) in the Jacobi variable, plus explicit series; Theorem 38 (v56): the same for the kernel integrals of every type y; Corollaries E, F (v56): the kernel integral as a combination of state integrals below the axis; the identity (★) of v55 §0 item 6. v55's first inference about the other side of F(z) was withdrawn in v56.
- **Already spot-checked** (`psi_star/v56/check_v55_56.py`): Theorems 37 (three points, I and J) and 38 (y = −q^{1/2} and a generic y) by direct quadrature against the typed-in right sides, to 10⁻²⁴–10⁻²⁷; (★) exactly to q¹⁵⁰⁰.
- **Left:** the proofs (the term-by-term integration on L\*, the partial fractions of Lemma P10, the shifts (M1), (M2)); points near the edges of the range of c₀ (κ̂ near −½ and 3⁄2) and with a near the poles; whether the line b·L\* gives the same integral as the line of v38 (claimed by turning the line; tested numerically by the author only); Corollaries E, F.

## 5. Deliverables

- `psi_star/stress6/`: one script per block, fixed seeds, `README.md`, complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v6.md` in the format of rounds 1–5: summary; tables (id / where / domain / samples / worst value / verdict); findings ordered by how much depends on them; not tested.
- Work on a branch `stress-test-v6`. If Proposition K′, Theorem 33 or Proposition P7 fails beyond doubt, stop and report before going on. The round is large. Suggested order if time runs short: Priority 5 (v51, v52: everything after rests on it), Priority 6 (v53, v54), Priority 1 (Proposition K′), then Priority 7, 2, 3, 4; say in the report what was left.

## 6. Context

- `docs/addendum-v49.md` … `docs/addendum-v56.md`; `docs/addendum-v38.md` (the observations F1, F2), `docs/related-dual-false-theta.md` (Garvan, Dabholkar–Murthy–Zagier); `docs/addendum-v48.md` (the expansions); Part 13 of `docs/zfamily-theorems-v1.md`.
- `docs/psi-star-stress-test-v5.md`: F1 (the extra term), F2 (the dual factor in the w-plane), P3 (rounding).
- `docs/addendum-v43.md` §1 (Proposition J), `docs/addendum-v42.md` (Theorem 32 (c)), `docs/addendum-v45.md` (the series at q = 1).
- `docs/related-arithmetic.md` §1 (the Bloch-group elements and the fields), §3 (the reading of Garoufalidis–Scholze–Wheeler–Zagier).
- `docs/library.md`: which papers the project has (Mario uploads them on request). Garoufalidis–Scholze–Wheeler–Zagier, Zwegers' thesis, Costin–Dunne–Saraeb, Garvan, Dabholkar–Murthy–Zagier and Bringmann–Folsom–Rhoades are there; Garoufalidis–Zagier, *Knots and their related q-series*, and Gordon–McIntosh are wanted, not had.
- `docs/related-dual-false-theta.md`: the literature behind v51–v54 (Jagadale, Costin–Dunne–Saraeb, Bringmann–Folsom–Rhoades, Garvan, Dabholkar–Murthy–Zagier).
