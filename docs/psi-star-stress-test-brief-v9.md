# Brief: stress test, round 9: the other halves, the lattice, and the q-Borel sums on the other side (v75–v84)

Written 1 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. The author of this brief wrote none of v75–v83. It spot-checked the parts of each that need no integrals (the "Independent check" notes; scripts `psi_star/v75/check_v75.py`, `v77/check_v76_79.py`, `v82/check_v79_82.py`, `v83/check_v83.py`). The steps that need the state integrals J, I below the axis, which is most of v80–v83, have been checked by nobody but their author. This round is for them first.

**The round in one paragraph.** Round 8 (`docs/psi-star-stress-test-v8.md`) tested the law at the cusp 1 (v70–v74) and found no violation. Fable then extended the other side of the sign twist:

- **v75:** the other halves f₁\*, f₀\* and the bilateral sum (Theorems 70, 71).
- **v76–v78:** sums on the integer lattice, their generating functions as theta quotients and Appell–Lerch sums, and the image of the functional equation (Theorems 72–76, Proposition V). These proved Proposition U and Theorem 43 without integrals.
- **v79–v83:** q-Borel sums of the divergent series on the other side; the canonical solution as the mean of the sums in two directions of order two (Theorems 77–80); and the exact formula, Theorem Z of v18, below the axis at every z, with means of q-Borel sums on both sides (Theorems 81, 82).

The chain to Theorem 82 runs through:
- Theorems 20, 37 and Proposition Q (via Theorems 64, 66, 67);
- Proposition Q (i) for the difference equations of the integrals (Lemma P49);
- Theorem 64 again (Lemma P50);
- Lemma U0 of v31 (a holomorphic solution of the homogeneous equation with period 1 vanishes).

## 1. What is new (v75–v83)

- **v75** (`docs/addendum-v75.md`): Lemma P43 (the bilateral sum of the pair is 𝔣^{−2}·D₊); Theorem 70 (the other halves satisfy the pair's law with the same kernel integrals); Lemma P44 (both halves through the same integrals above the axis); Theorem 71 (below the axis both halves have the same set of other sides; with the canonical solution f₁\* ↦ 2Ψ₁, f₀\* ↦ 2Ψ₀/Q).
- **v76** (`docs/addendum-v76.md`):
  - Theorem 72: closed forms of ν_i, Υ_i for all i ∈ ℤ; generating functions E(z) and z(q/z;q)∞B(z).
  - Theorem 73: the half-integer lattice, (I1) of v59.
  - Lemma P45: B and K as theta quotients.
- **v77**: Theorem 74, m(1, q, −z) = 𝔪 − J₁³T(z)²/(4ψ²). Theorem 75: the canonical other sides as Laurent coefficients, with ĉ in place of 𝔪; the Lambert formula in the Rogers–Ramanujan sums.
- **v78**: the recurrence (R) on the lattice; Theorem 76 (the two divergent expansions fix the rigid component, not the free one); Proposition V.
- **v79**: the q-Borel transform; Theorem 77 (the sum in the direction μ is Ψ − m(1, Q, μ)ν on the lattice); the corollary F° = ½(f_{Q^{1/2}} + f_{−Q^{1/2}}) gives Ψ₁°, Ψ₀°.
- **v80** (numerical): Observation L1, F°(−qᵏ) = the other side by the integrals at a = ½ + kx, k = −3 … 4.
- **v81**: Theorem 78 (the sums for the equation (E_{B,s})); Observations D1, D2.
- **v82**: Theorem 79 (the sums as Appell–Lerch series); Theorem 80 (D1; no integrals); Theorem 81 (D2 at z = −1, −q, given Theorems 64, 66, 67).
- **v83**: Lemmas P49 (the integrals respect the functional equations), P50 (𝒦[n_P] = κ·n_Q), P51 (differences of the sums); Theorem 82 (D2 at every z).

## 2. Rules

As in rounds 1–8 (`docs/psi-star-stress-test-brief-v1.md` §2):
- own code;
- edges first;
- explicit constants;
- reproduce any violation by a second method at higher precision;
- do not edit the addenda or the consolidated documents;
- labels **holds** (with how close), **holds, different constant**, **violated**, **could not test**.

"Own code" means nothing from:
- `psi_star/v38`, `v45/formal.py`, `v48/roots.py`, `v50/habiro_lib.py`;
- `v49`–`v83`, including the other instance's check scripts there;
- `psi_star/resurgence/`.

Your own code from earlier rounds (`psi_star/stress4/` … `stress8/`) may be reused, in particular your own Theorem 37, your N, M of the pair, and your G, W, 𝔱.

## 3. Numerical pitfalls

Everything in §3 of the round 8 brief applies (branches below the axis, sums of tails, the 24th roots of unity). New here:

- **q-Borel sums.** The transform has poles on a spiral (Q^{1−ℕ₀}, B^{1−ℕ₀}). A direction close to that spiral makes the sum ill-conditioned. Test the three directions of order two and at least one generic direction, and report how far each is from the spiral. The sum over n converges like a Gaussian in n, but φ at νB^{−n} for large n needs the j-series to many terms.
- **θ₁ conventions.** v79 and v81 use θ₁(νB^{−n}z) with θ₁(Qz/μ) = (μ/z)·j(−z/μ). A mismatch here gives a sum that still solves the functional equation but in the wrong direction. Check a lattice value (Theorem 77 (b)) before anything else.
- **Lattice generating functions.** For |q| < |z| < 1 the terms decay like |z|ⁱ for i → +∞ and like |q/z|^{|i|} for i → −∞. The spot check first saw a false failure from truncating at |i| = 14; it needed |i| ≈ 150 at |q/z| = 0.6. The sequences β_n, α_n for n < −1 follow the stated rules (β_{−n−2} = −β_n, α_{−n−2} = α_n). Getting one wrong breaks only the generating functions, not Theorem 72 (a) at small i.
- **Off the lattice.** At general z, Theorem Z below the axis evaluates the dual sums at −T and −T/P², which move with a. A test that only uses lattice points z = −qᵏ (where T = 1) does not test the general-z statement (v80 §2 explains why).

## 4. What to test, in order of priority

**Priority 1: the steps through the integrals [v80–v83, v75].**
- **Theorem 82 (D2 at every z), end to end, with your own J, I below the axis and your own q-Borel sums:**
  - f_{μ_k}(e^{2πia}) = Φ[g_{ν_k}](a) for the three pairs (Q^{1/2}, −1), (−Q^{1/2}, R), (−1, −R);
  - at a off the lattice (Re a and Im a generic, and near the poles −μ_k⁻¹Q^ℤ);
  - at x with Re x ∈ {−2.3, −0.4, 0.3, 1.7} and Im x from −0.1 to −2.
  - Then the mean form F°(z) = c_a[J − I·U°(−T) + P⁻¹T·I·U°(−T/P²)].
- **v84 (written as this brief was finished) corrects that control.** v81 and v83 paired μ = e^{2πiα} with ν = e^{−2πiα/x}, and the duality holds for every direction with ν = e^{2πiα/x} (Theorem 83). Test Theorem 83 at generic α, together with the failure for the wrong pairing that v81 saw.
  - Test Lemma P52, the constants as means of S over points of order two.
  - Test Theorem 84, the law of the pair for the Borel sums in every direction.
  - Include v84 in the round.
- **Lemma P49:** Φ[g] has period 1 in a and solves (E_{Q,1}) in z, for g = g_ν and for an arbitrary solution of the pair's equation (add a multiple of n_P). Proposition Q (i) enters here; test it on its own at the shifts a → a + x and a → a + 1.
- **Lemma P50:** 𝒦[n_P] = κ·n_Q with the stated κ, at several a and x, including the residues at z = −Q^k.
- **Theorem 81 / the constant identity** ε(ν)κ₊ = ½(Q;Q²)²∞[ĉ − c_QT_Q(−μ)²] for the three pairs (an eta-quotient transformation law; test it as an identity in x, and at the cusp limit).
- **Observation L1 of v80** on the lattice, k = −6 … 6, beyond v80's k = −3 … 4, at your 12 points of round 8.
- **v75:** Theorem 70 (the law for the other halves, with your own N, M of the pair) and Lemma P44 above the axis, at the points of round 4. Theorem 71: the bilateral sum below the axis, (E − Ě)(Z)σ^hU₊, for E ≠ Ě.

**Priority 2: the q-series statements at their edges [v76–v79, v81, v82].**
- **Theorem 72 (a)** for |i| up to 30. The generating functions near |z| → |q| and |z| → 1. **Theorem 73 (the half-integer lattice)** and Lemma P45 (b): not spot-checked at all.
- **Theorems 74, 75:** the Lambert formula of Theorem 75 (c) term by term against the exact series 2Ψ₁, 2Ψ₀ to Q³⁰ (round 8 has them).
- **Theorem 76 (b)–(d):** the two expansions, and that b ≠ 0 destroys the expansion at z → ∞.
- **Theorem 80 completely:** G = ½(g₋₁ + g_R) against your own G (W, 𝔱, V±), and ε(−R) = −s^h/8, g_{−R} = W − ¼s^h. The spot check confirmed only the structure: the differences are proportional to one vector, with ratios given by m(1, R², ν).
- **v79 Remark 2:** the series at z = 0 and its sums with b(λ) = T(−λ).

**Priority 3: what earlier rounds left.** These have been skipped by rounds 6, 6b, 7 and 8:
- the complete expansion at q = 1 [v49 §2, §4];
- the Habiro test [v50];
- in v59–v61, Theorem 40's closed form, Lemma P13, and Steps A and B of Theorem 43. Theorem 43 now has a proof without integrals in v76, Theorem 73, so test Theorem 73 instead.

If time runs short again, say so: Priority 3 may need a round of its own.

## 5. Deliverables

- `psi_star/stress9/`: one script per block, fixed seeds, `README.md`, complete output.
- `docs/psi-star-stress-test-v9.md` in the format of rounds 1–8.
- Work on a branch `stress-test-v9`.
- If Theorem 82, Lemma P49 or Lemma P50 fails beyond doubt, stop and report before going on.

## 6. Context

- `docs/addendum-v75.md`–`v83.md`. For what they build on:
  - v18 (Theorem Z);
  - v30 (Theorem 20, Proposition Q);
  - v31 (Lemma U0);
  - v39 (Theorem 26, Proposition S);
  - v55 (Theorem 37);
  - v56, v57 (V±, 𝔱, s₀, W);
  - v59–v61 ((I1), Theorems 42–44);
  - v64 (m(x, q, z));
  - v67 (s^h, Theorems 53, 54);
  - v72, v73 (Theorems 63–67).
- `docs/psi-star-stress-test-v8.md` and `psi_star/stress8/`.
- The spot checks named at the top (not to be reused as code).
