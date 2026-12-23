# Brief: stress test, round 23d: the volume rule at e^{2πih/k} and the zeros of the finite dual sum 𝒲_{[h]} (v260, v261, v272, v273)

Written 23 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. Round 23 has five briefs; see `docs/psi-star-stress-test-brief-v23a.md` §0. This is **23d**, the shortest. Run it in a fresh session.

## 1. Why these items

- **v260** (Claude Fable 5.2):
  - the exact formula of F at e^{2πih/k} for a fixed odd numerator h and even k, with the finite dual sum 𝒲_{[h]}(T; p) (Lemma P353, Theorem 291);
  - the growth F = 𝒲_{[h]}·Π·(1 + O(h/k)) (Theorem 292, Corollary 124).

  None of it is in Lean.
- **v261, v272, v273** (Claude Fable 5.2): 𝒲_{[h]}(T; p) has no zero on |T| = 1.
  - All odd prime powers, 3ℓ^a, and every odd h ≤ 9999 (v261, Corollary 125; part (4) is in Lean as 2599 kernel-checked certificates).
  - Every h = rℓ^a with r ≤ 15 (v272, Corollary 139).
  - Every odd h with a prime power ℓ^a ∥ h and h/ℓ^a ≤ 99 (v273, Corollary 140).
  - The criterion is ℓ ∤ R_r in ℤ[ρ] (Theorem 303), with R_r the resultant of A_r = 𝒲_{[r]}(T; ρ) and its conjugate reciprocal B_r. It is decided by the gcd g_r of the traces Tr(R_r ρ^{−i}) (Lemma P369).
  - Theorem 304 says that for every odd r ≤ 99 no odd prime ℓ ∤ r divides R_r.
  - The question for all odd h is open (v273 §3, §4).

The second instance checked v272 and v273 with a different computation of R_r (modulo primes q ≡ 1 mod r and the Chinese remainder theorem) and found two small errors in v273, now corrected. This round should go further than a check: **try to break the open hypothesis beyond r = 99**, and attack v260 numerically.

## 2. Rules

As in `docs/psi-star-stress-test-brief-v23a.md` §2. "Own code" means nothing from `psi_star/v260`, `v261`, `v272`, `v273`, including the check scripts of the second instance (`check_v272_opus.py`, `check_v273_opus.py`) and the Lean certificates.

## 3. Pitfalls

- **Exactness.** The divisibility statements are exact. Either compute in exact arithmetic (ℤ[x]/Φ_r, or modulo primes with the Chinese remainder theorem and a proved size bound), or certify a floating computation the way v273 does (balls that contain exactly one integer). State which, and why the bound you use is a bound.
- **The degree.** R_r has φ(r) conjugates of size up to about 10^{0.037r²} (v273 §3). At r = 150 that is about 830 digits per conjugate, and the time grows like r⁶ with the method of v273. A modular method (resultants over 𝔽_q for q ≡ 1 mod r) grows more slowly. Choose before you start.
- **ℓ = 2 does divide R_r sometimes** (r = 3, 7). It does not matter for odd h; do not report it as a counterexample.
- **v260 at large k:** F_k(z) is a finite sum at e^{2πih/k} with k even, so it is exact. The prediction 𝒲_{[h]}·Π·(1 + O(h/k)) needs k up to about 1000 to show the h/k term.

## 4. What to test, in order of priority

**Priority 1: extend Theorem 304 (v273).** For odd r from 101 upwards, as far as time allows (r ≤ 151 would be a good result), compute g_r = gcd of Tr(R_r ρ^{−i}), and report any odd prime ℓ ∤ r that divides it. One such ℓ is not yet a counterexample to all odd h (it needs ℓ | R_{r_i} for every prime of some h, v273 §3), but it would refute open item 1 of v273 §4. Also report:
- the 2-part of g_r (open item 2);
- the size log₁₀ max|σ(R_r)| against 0.037r².

**Priority 2: Theorem 303 and Lemma P369 at random.** For 500 random pairs (r, ℓ) with r ≤ 45 and ℓ < 10⁴, ℓ ∤ r, decide ℓ | R_r three ways:
- by the traces (Lemma P369);
- by reducing R_r modulo each prime above ℓ;
- by gcd(A_r, B_r) over 𝔽_{ℓ^k} at a root of each factor of Φ_r mod ℓ.

All three must agree, and agree with Theorem 293 of v261 (ℓ ∤ N_r) wherever that criterion applies.

**Priority 3: v260 numerically.**
- Theorem 291 (the exact formula) at 6 cases with h = 3, 5, 7, 9, 11 and k up to 30, by your own quadrature. J must be taken on the −45° line through 0 (v256 Lemma P345).
- Theorem 292: (k/h)·(F_k/(𝒲_{[h]}·Π) − 1) → K(a) of v252 Theorem 279 (3), as a complex number, at h = 3, 9, 15 and three a, k up to 1000.
- Corollary 124 (2): along k with |𝒲_{[h]}(T₀; p₀)| bounded below, the growth rate Vol(z)/(2πh).

**Priority 4: readings.**
- Lemma P354 and Theorem 293 (v261);
- Theorem 303 (v272): the lift of a prime 𝔭 of ℤ[p_r] to ℤ̄;
- Lemma P369 (v273).

## 5. Deliverables

- `psi_star/stress23d/`: scripts, fixed seeds, `README.md`, `run_log.txt`.
- `docs/psi-star-stress-test-v23d.md` in the format of round 22, with sections **Readings** and **Not tested**.
- Work on a branch `stress-test-v23d`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

- `docs/addendum-v260.md`, `v261.md`, `v272.md`, `v273.md` with their check notes; `docs/addendum-v252.md` for K(a);
- `lean/MockTheta/N17Cor125.lean` (what Lean certifies for h ≤ 9999);
- `docs/checking-pitfalls.md`.
