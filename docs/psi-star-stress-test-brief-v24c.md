# Brief: stress test, round 24c: the z-family at roots of unity of any order — the amplitude, its zeros and the growth off z = 1 (v231, v234, v236, v237, v241, v246)

Written 24 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. This is **24c**; round 24 is described in `docs/psi-star-stress-test-brief-v24a.md` §0. Run it in a fresh session.

## 1. Why these items

v231–v246 describe F(z; q) = Σ zⁿq^{n(n+1)/2}(−q; q)_n as q → ζ = e^{2πih/m} radially, for roots of unity of every order m and every |z| = 1. The ingredients are:
- the radial growth (v231 Theorems 241, 242);
- the amplitude A(h/m; z) as a cyclic Rogers–Ramanujan system (v234);
- its zeros on |z| = 1 (v234 Observation M97, v246);
- the bounded arcs and the fixed-z function at 5 | m (v236, v237, v241).

**Lean** has v231 Theorems 241, 242 and Lemma P302, v233 Theorem 244 and Corollary 98, v234 Theorem 245 and Corollary 99, v236 Theorem 248 and Corollary 101, v237 Theorem 249, v241 Theorem 258, and v246 Theorems 267, 268.

**Not in Lean:**
- the corollaries that turn these into the growth statements: v231 Corollary 96, v236 Theorem 247, v241 Theorem 259;
- the computer-assisted v246 Corollary 109 (exact finite-field arithmetic for all odd m ≤ 501);
- the numerical Observations M96 (v231), M97 (v234) and M99 (v237).

v235–v247 were written by Gemini Neon, v231, v233, v234 by Claude Fable 5.2. None was stress-tested; round 23e tested only the congruences of v235, v244, v245, v247.

Notation as in v231 §0: m odd, ζ = e(h/m), z = e^{2πia}, α ≡ m·a (mod 1) in (−½, ½], w² + w = e^{−2πiα} with |w| < 1, X\* = −log w, y = e^{−X\*/m}, β = (1 + 2w)/(1 + w), and κ₁.

## 2. Rules

As in `docs/psi-star-stress-test-brief-v23a.md` §2. "Own code" means nothing from `psi_star/v231` … `v246`, including the check scripts and `census3/psi1_amp.py`.

## 3. Pitfalls

- **Radial limits at a root of unity of order m** need t well below 1/m² before the asymptotics show. F has to be summed to n of order (log(1/ε))/t terms, at enough digits to carry the growth (4π²/m²)κ₁/t. Take m ≤ 45 for the growth statements, and t down to 10⁻³/m.
- **Zeros of A on |z| = 1 are degenerate events.** A numerical |A| < 10⁻²² means nothing without the accuracy of A. Compute A exactly where you can: it is an algebraic number in ℚ(ζ_m, φ^{1/m}), so use exact or interval arithmetic. Otherwise report |A| at two precisions.
- **Corollary 109 is a finite-field certificate.** Rebuild it independently, as round 23d did for Theorem 304:
  - reduce modulo primes p ≡ 1 (mod m) with your own choice of p;
  - check the claimed coprimality (★);
  - say why coprimality mod p implies coprimality in characteristic 0 here (monicity, as the text says).
- **The case 5 | m is special everywhere:** zeros at z = 1 for h ≡ ±2 (mod 5), and at z = ζ for h ≡ ±1. Test both residue classes and a 5 ∤ m case for each statement.

## 4. What to test, in order of priority

**Priority 1: the growth statements (not in Lean).**
- **v231 Corollary 96:** log|F| = (4π²/m²)κ₁(m·a)/t + ½log(1/t) + O(1) for κ₁ > 0 and A ≠ 0, and F = O(1) for κ₁ < 0. Test at m = 1, 3, 5, 7, 15, 25, several h and a, including a near the sign change of κ₁.
- **v236 Theorem 247:** the bounded arcs, parts (a) and (b), at the same m.
- **v241 Theorem 259:**
  - (a), the odd order, with V₁ = yζA(h/m; ζ);
  - the even-order part, against direct summation.
- **v237 Theorem 249 (in Lean) at the boundary:** the fixed-z function F(ζ; ζe^{−t}) at 5 | m, h ≡ ±1 grows like (πt/(5m))^{1/2}·…. Test the claimed rate, since the Lean statement is the algebraic part.

**Priority 2: the zeros of the amplitude.**
- **v246 Corollary 109:** rebuild the finite-field certificate for all odd m ≤ 501, or for as many as time allows, at least m ≤ 201.
- **v234 Observation M97 (a), (b):** the zeros of A(h/m; z) on |z| = 1 for odd m ≤ 45, exactly or with intervals. Compare with Theorems 267, 268 of v246 (Lean): every zero found must be one of theirs.
- **v231 Observation M96 (a):** |A(h/m; 1)| for odd m ≤ 45. **(b):** c₁(α) = 0.1834 … 0.1839 at m = 1. 11/60 = 0.18333 is the value at α = 0. Is c₁ really α-dependent at the level the text gives?
- **v237 Observation M99:** S′_{m−1}(1; ζ) ≠ 0 at the 136 fractions, and the 𝔭₅-adic valuations 1 and 9.

**Priority 3: readings.**
- v231 Lemmas P300, P301 (the classical ingredients of Theorem 241);
- v246 Lemmas P334, P335 (in Lean; read only the step that turns them into Corollary 109);
- the proof of Corollary 96 from Theorems 241, 242.

## 5. Deliverables

- `psi_star/stress24c/`: one script per block, fixed seeds, a `README.md`, and the complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v24c.md` in the format of round 23, with sections **Readings** and **Not tested**.
- Work on a branch `stress-test-v24c`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

- `docs/addendum-v231.md`, `v233.md`, `v234.md`, `v236.md`, `v237.md`, `v241.md`, `v246.md`, with the check notes at their tops;
- `docs/lean-review.md` (what Lean proves for these addenda);
- `docs/psi-star-stress-test-v23d.md` (multi-modular certificates, as a model);
- `docs/checking-pitfalls.md`.
