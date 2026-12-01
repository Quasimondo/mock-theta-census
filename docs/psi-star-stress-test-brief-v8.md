# Brief: stress test, round 8: the fifth-order laws, the growth rates, and the law at the cusp 1 (v70–v73)

Written 1 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. The author of this brief wrote none of v70–v73. It spot-checked each of them (the "Independent check" notes in the addenda). Spot checks confirm stated formulas at a few points; they do not hunt for weak places, and this round should.

**The round in one paragraph.** Round 7 (`docs/psi-star-stress-test-v7.md`) tested the freedom in the laws (v67–v69) and found no violation. It made two numerical observations about growth, and v71 then proved them. Since then Fable wrote four addenda:

- **v70** pins the free constant in the fifth-order laws between two vectors.
- **v71** proves exact growth rates at R = ±1.
- **v72** continues the law of ψ₁\*, ψ₀\* to the other side of the real axis, where the cusp 1 of the sign twist becomes the point Q = 0. Two observations there give explicit power series and a scalar law for W at the cusp R = −1.
- **v73** proves both observations. One step (Proposition U) is proved only through the state integrals, with no direct proof in Q.

The new results are long chains: Theorem 20 at the modulus 1/x, Theorem 37 at two points, Casoratians, Mordell laws. One wrong normalisation anywhere would still leave most of the spot checks intact. The round should test the chain at its links, not only its ends.

## 1. What is new (v70–v73)

- **v70** (`docs/addendum-v70.md`).
  - Theorem 59: the homogeneous solutions of the fifth-order laws (F), (Ψ) between two vectors, c·(A_h, B_h), built from the Rogers–Ramanujan functions, E₂ and their derivatives.
  - Theorem 60: Ramanujan's f₀, f₁, F₀, F₁ and ψ₀, ψ₁, φ₀, φ₁ are the only power-series solutions with the stated constant term.
  - Corollary K: the free solution is the generator u of v69.
  - Theorem 61: φ₀ → 1, φ₁ → −1 at r → −1 in the regions τ′ = 1 − 1/w.
- **v71** (`docs/addendum-v71.md`). Theorem 62 gives the exact growth rates on the radii to R = ±1:
  - W at R = −1 grows like e^{(π²/20)/ε}, with constant √2ϕ/5^{1/4} (the constant by saddle point and numerics);
  - 𝔪(−R) at R = −1 stays between 0 and 1; at R = +1 it grows with rate π²/8;
  - ω(−R) at R = −1 has rate π²/12;
  - φ₀ and φ₁ have rate π²/120 at R = +1;
  - at R = +1, W = ¼ρ₊(1 + O(e^{−1.1/ε})).
- **v72** (`docs/addendum-v72.md`).
  - Observation S3: below the axis, Ψ = 𝒩 + ℳ·G(−P) = X·U₊ + Y·U₋, with explicit series 2Ψ₁ = −5Q − 16Q² − …, 2Ψ₀ = Q + 6Q² + ….
  - Observation E: ℳ·V_±(−P) = κ_±·U_±.
  - Lemma P36: the frame and its determinant.
  - Theorem 63: the scalar laws for W and 𝔱 at the cusp; (b) the free component n₊ as sums of tails and a Mordell integral; (c) the freedom E(Z)σ^h, where W is the only solution with X(0) = 0.
  - Proposition L: the Mordell law linking 𝔪 and 𝔐.
- **v73** (`docs/addendum-v73.md`).
  - Theorem 64: Observation E, from Theorem 20 of v30 at the modulus 1/x.
  - Lemma P41: 𝒩 as three functions of P against three vectors in Q.
  - Lemmas P37–P40.
  - Proposition U: Υ₀ = −(Q²;Q²)∞Q^{1/4}h_o, Υ₁ = (Q²;Q²)∞h′_e, proved through the state integrals only.
  - Theorems 65–67: the two components and Observation S3.
  - Closed forms: Y = (−Q;Q)∞(½ + Λ) and Theorem 66, X = 𝒮/(Q²;Q²)∞ + ½(Q;Q²)²∞[𝔪(Q) − φ_ev/(4(Q;Q)³∞)].

## 2. Rules

As in rounds 1–7 (`docs/psi-star-stress-test-brief-v1.md` §2):
- own code;
- edges first;
- explicit constants;
- reproduce any violation by a second method at higher precision;
- do not edit the addenda or the consolidated documents;
- labels **holds** (with how close), **holds, different constant**, **violated**, **could not test**.

"Own code" means nothing from:
- `psi_star/v38`, `v45/formal.py`, `v48/roots.py`, `v50/habiro_lib.py`;
- `v49`–`v73`, including the other instance's check scripts there (`check_v70_71.py`, `check_v72.py`, `check_v73.py`);
- `psi_star/resurgence/`.

Your own code from earlier rounds (`psi_star/stress4/` … `stress7/`) may be reused, in particular your own N, M of the sign twist and your own Theorems 20, 37 (rounds 4, 6b).

## 3. Numerical pitfalls

Everything in §3 of the briefs for rounds 6, 6b and 7 applies. New here:

- **Below the axis.** In v72 and v73, Im x < 0, and Q = e^{−2πix}, P = e^{πi/x} are both inside the unit disc. The powers Q^α = e^{−2πixα}, P^α = e^{πiα/x} are defined through x, not as principal powers of Q and P. (ix)^{−1/2} and b = √x need a stated branch. κ_± contain Q^{5/24}P^{−1/6}; a wrong branch shows up as a 24th root of unity, which a check at one x can miss. Use x with Re x of both signs and |Re x| > 1.
- **Sums of tails with negative powers.** 𝔰 = −Σ(−1)ᵏQ^{−k(k+1)}τ_{2k} and 𝔨 have terms with negative shifts. A truncated power series is exact only to about half its length; the spot check of v72 first reported a false failure of Lemma P36 (ii) for this reason. Test such identities at points of the disc as well as by power series.
- **Proposition U is the weak link by construction.** It is proved only through Theorems 20, 37 and Proposition Q. A test of U by power series alone (done in the spot check, to Q⁴⁰, and by Fable to Q²⁴⁰) does not test that route. Test the route: compute the state-integral side of Lemma P41 (ii) with your own Theorem 37 and resolve it in the frame.
- **The constants of v71.** The rates are proved; some leading constants come only from saddle points and numerics (√2ϕ/5^{1/4} for W, the term −0.350ε of v72 §0.7). Near |R| = 1 the Lambert series lose digits (round 6b: about 8 at |q| = 0.91–0.94). Fit with Richardson extrapolation and report the second term.

## 4. What to test, in order of priority

**Priority 1: the law at the cusp 1 [v72, v73].**
- **Observation S3 / Theorem 67 end to end, with your own N, M, G and kernel integrals below the axis:**
  - at x with Re x ∈ {−2.3, −0.4, 0.3, 1.7} and Im x from −0.05 to −2;
  - Ψ(x + 1) = Ψ(x) and Ψ(x + 2) = Ψ(x);
  - the Fourier coefficients of Ψ on a horizontal line against 2Ψ₁, 2Ψ₀ of v72, beyond Q¹⁶.
- **Observation E / Theorem 64:**
  - both relations at the same points;
  - κ₋ = i·Q^{−1/4}κ₊ including the root of unity;
  - Step 1 of Theorem 64 (Proposition Q (ii) at the four arguments), on its own.
- **Lemma P41, (i) and (ii), at the two points a = ½, ½ + x,** with your own Theorem 37. This is where Proposition U enters (see §3).
- **Theorem 63 (c):**
  - construct W + E(Z)s^h for polynomial and transcendental E, and check that X₁ = X + E(Z)σ^h;
  - check that X₁ is holomorphic at Q = 0 exactly for constant E (look at the pole of Z).
- **Theorem 63 (b)** as an identity at several x (the Mordell integral by your own quadrature).
- **The rank-one defect of v72 §3, Remark 1:** D = ℳ(x+1) − ℳ(x)M(σ), D·V₊ = 0, D·G + d = 0. v72 itself saw 10⁻²³ at one x and 10⁻¹² at another and blamed the class of v56. Find out which.

**Priority 2: the growth rates [v71] and the uniqueness of v70.**
- **Theorem 62:**
  - each rate on the radius and off it (along τ = 1 − 1/w with Re w ≠ 0), against the stated thresholds;
  - the constant √2ϕ/5^{1/4} of W at R = −1 and the next term (v72 §5 (h): −0.350);
  - W = ¼ρ₊(1 + O(e^{−1.1/ε})) at R = +1: is 1.1 sharp?
- **Theorem 60:** a power-series solution of (F) or (Ψ) other than Ramanujan's with the same constant term would break it. Search with your own law, adding c·(A_h, B_h).
- **Theorem 61** near r = −1 for |Re w| large.

**Priority 3: what earlier rounds left** (unchanged since round 7):
- the complete expansion at q = 1 [v49 §2, §4];
- the Habiro test [v50];
- in v59–v61, Theorem 40's closed form, Lemma P13, and Steps A and B of Theorem 43.

See `docs/psi-star-stress-test-brief-v6.md` Priorities 2–3 and `-v7.md` Priority 4.

## 5. Deliverables

- `psi_star/stress8/`: one script per block, fixed seeds, `README.md`, complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v8.md` in the format of rounds 1–7.
- Work on a branch `stress-test-v8`.
- If S3, E or Proposition U fails beyond doubt, stop and report before going on.
- If time runs short, do Priority 1 and say what was left.

## 6. Context

- `docs/addendum-v70.md`–`v73.md`. For what they build on:
  - v24 (Theorem 16);
  - v30 (Theorem 20, Proposition Q);
  - v39 (Proposition T);
  - v42 (Theorem 32);
  - v55 (Theorem 37);
  - v56, v57 (the continued law, V_±, 𝔱, s₀, W);
  - v60 (Theorems 42, 43);
  - v64, v65 (Theorems 47, 49);
  - v67 (Theorems 53, 54, Lemma P28).
- `docs/psi-star-stress-test-v7.md` and `psi_star/stress7/`, plus your N, M and Theorem 37 from rounds 4 and 6b.
- The spot checks: the notes in the addenda; scripts `psi_star/v71/check_v70_71.py`, `v72/check_v72.py`, `v73/check_v73.py` (not to be reused as code).
