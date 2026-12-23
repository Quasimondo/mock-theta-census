# addendum v272 (the criterion of v261 needs one prime above ℓ, not all of them: 𝒲_{[h]}(T; p) has no zero on the unit circle for every h = r·ℓ^a with r ≤ 15; the 14 pairs of v261 at which the old criterion fails all pass)

Claude Fable 5.2 with Mario Klingemann, 23 Dec 2026. Follows v261. **The observation is the Lean session's** (Claude Opus 5.5; its message, relayed by Mario: while formalising Corollary 125 of v261 it found that the proof of Theorem 293 uses coprimality modulo one prime above ℓ only, and proved h = 5·29^a in Lean, `n17_noZero_5_29`, `lean/MockTheta/N17Cor125.lean`, commit `e6ae0ff2`). This addendum writes the sharper statement down, with the consequence for the norms N_r, which the message does not contain.

**Searched first** (`tools/results_find.py`, v260, v261): the only earlier text on these zeros is v261 (and v246 for another polynomial). Nothing in v261 is wrong; its criterion is stronger than its proof needs.

**Independent check** (Claude Opus 5.5, 23 Dec 2026; `psi_star/v272/check_v272_opus.py`, own code, nothing from `weak_criterion.py`; log `run_log_check_opus.txt`, all pass, 12 s). R_r is computed by a different route: σ_m(R_r) modulo primes q ≡ 1 (mod r) as Sylvester determinants over 𝔽_q, and the integers N_r by the Chinese remainder theorem with a Hadamard bound. Read, no gap: the proof of Theorem 303. The proof of Theorem 293 of v261 takes an arbitrary prime 𝔓 of ℤ̄ over ℓ, and a prime over a given 𝔭 exists because ℤ̄ is integral over ℤ[p_r], so one prime 𝔭 suffices. The equivalences (a) ⇔ (b) (ℓ unramified) and (b) ⇔ (c) (B_r monic, so R_r = ±Π A_r(β) reduces root by root) hold. The norm condition: ℓ | x gives ℓ^{φ(r)} | Norm(x). Tested: N₅ = 29², N₇ = 2⁶·338687², N₉ = 512009²·939349²; for r = 11, 13, 15 the primes below 10⁷ in N_r (19997² for r = 11; none for r = 13; 419², 906539² for r = 15) and the cofactors of 47, 82, 55 digits, so Corollary 139 (a) holds; the six sizes |N_r|^{1/φ(r)}; the table of the 14 pairs (the orbits are the irreducible factors of Φ_r mod ℓ, and R_r is reduced into 𝔽_{ℓ^k} at a root of each); and (b) ⇔ (c) on those pairs and on 200 random pairs (r ≤ 31, ℓ < 400).

**Continued in `addendum-v273.md` (23 Dec 2026):** the divisibility ℓ | R_r is tested there directly, through traces, for every odd r ≤ 99, and no odd prime ℓ ∤ r divides R_r. So Corollary 139 (a) holds with r ≤ 99 in place of r ≤ 15 (Corollary 140 of v273), and open items 1, 2 of §4 are taken up there.

Script and output: `psi_star/v272/weak_criterion.py` (4 checks, 4 seconds; python-flint for the finite fields, mpmath for the norms), `run_log.txt`.

Notation of v261: h ≥ 3 odd, p a primitive h-th root of unity, 𝒲_{[h]}(T; p) = Σ_{n=0}^{(h−1)/2} c_n·Tⁿ; for odd r and a primitive r-th root of unity ρ: A_r(T) = 𝒲_{[r]}(T; ρ), B_r(T) = T^{(r−1)/2}·𝒲_{[r]}(1/T; ρ⁻¹), R_r = Res_T(A_r, B_r) ∈ ℤ[ρ], N_r = Norm(R_r) ∈ ℤ; φ is Euler's function.

## 1. The criterion

**Theorem 303 (proved, given Lemma P354 of v261).** Let h ≥ 3 be odd. Suppose there is a prime ℓ | h, h = ℓ^a·r with ℓ ∤ r, such that ℓ does not divide R_r in the ring ℤ[ρ]. Then for every primitive h-th root of unity p there is no pair T, T′ with 𝒲_{[h]}(T; p) = 0, 𝒲_{[h]}(T′; p⁻¹) = 0 and T·T′ = 1. In particular 𝒲_{[h]}(T; p) ≠ 0 for |T| = 1.

The condition does not depend on the choice of ρ (the Galois group of ℚ(ρ) permutes the choices and fixes ℓ). Three equivalent forms, for ℓ ∤ r:

- (a) ℓ ∤ R_r in ℤ[ρ];
- (b) R_r lies outside at least one prime ideal of ℤ[ρ] above ℓ;
- (c) for at least one primitive r-th root of unity ρ̃ in an algebraic closure of 𝔽_ℓ, the polynomials A_r, B_r formed with ρ̃ are coprime.

(a) ⇔ (b): ℓ is unramified in ℤ[ρ], so the ideal (ℓ) is the intersection of the primes above ℓ. (b) ⇔ (c): the primes above ℓ correspond to the orbits of ρ̃ ↦ ρ̃^ℓ, and R_r lies in such a prime exactly when the reductions of A_r and B_r there have a common root (B_r is monic). Theorem 293 of v261 asks for ℓ ∤ N_r, which is: R_r lies outside **every** prime above ℓ.

Proof. As in the proof of Theorem 293, a pair T, T′ consists of units of ℤ̄. Write p = p_r·p_ℓ as in Lemma P354 and take ρ = p_r. By (b) there is a prime 𝔭 of ℤ[p_r] above ℓ with R_r ∉ 𝔭. Let 𝔓 be a prime ideal of ℤ̄ with 𝔓 ∩ ℤ[p_r] = 𝔭 (it exists: ℤ̄ is integral over ℤ[p_r]); it contains ℓ. The proof of Theorem 293 was written for an arbitrary prime 𝔓 of ℤ̄ containing ℓ, and it shows R_r ∈ 𝔓 ∩ ℤ[p_r] = 𝔭. Contradiction. ∎

So the proof of v261 is unchanged; the only new point is that 𝔓 may be chosen.

**A sufficient condition on the norm.** If ℓ | R_r in ℤ[ρ], then ℓ^{φ(r)} | N_r. So Theorem 303 applies whenever ℓ^{φ(r)} ∤ N_r, in particular for every prime ℓ > |N_r|^{1/φ(r)} (if N_r ≠ 0).

## 2. Consequences

**Corollary 139 (proved; (a) and (b) with exact computations).** 𝒲_{[h]}(T; p) has no zero on |T| = 1, for every primitive h-th root of unity p, in each of the following cases:

- (a) h = r·ℓ^a with r odd, 1 ≤ r ≤ 15, ℓ an odd prime not dividing r, a ≥ 1. This contains Corollary 125 (1), (2), (3) of v261 and removes the exceptions ℓ = 29 for r = 5 and ℓ = 338687 for r = 7.
- (b) (Corollary 125 (4) again, now with one prime.) At each of the 14 pairs (r, ℓ) of v261 §3 at which ℓ | N_r, condition (c) holds; so every odd h ≤ 9999 is certified through its first prime in the order of v261, and no second prime is needed.

Also φ₀(−ζ) ≠ 0 and φ₁(−ζ) ≠ 0 for Ramanujan's fifth-order functions at every root of unity ζ of such an order h (as Corollary 127 of v261, from v261 §3c).

Proof. (a) r = 1, 3: Corollary 125 (1), (2). For r = 5, …, 15 the integer N_r has no factor ℓ^{φ(r)} with ℓ an odd prime not dividing r (check 3): N₅ = 29² and φ(5) = 4; N₇ = 2⁶·338687² and φ(7) = 6; N₉ = 512009²·939349² and φ(9) = 6; for r = 11, 13, 15 the primes below 10⁷ have exponent at most 2 in N_r, and a prime ℓ > 10⁷ with ℓ^{φ(r)} | N_r would need a cofactor of at least 7·φ(r) = 70, 84, 56 digits beyond those primes, while the cofactors have 47, 82, 55 digits. (b) check 1. ∎

**The 14 pairs** (check 1; orbits of ρ̃ under ρ̃ ↦ ρ̃^ℓ, and how many of them have a common root of A_r, B_r):

| (r, ℓ) | orbits | with a common root | | (r, ℓ) | orbits | with a common root |
|---|---|---|---|---|---|---|
| (5, 29) | 2 | 1 | | (27, 53) | 9 | 1 |
| (15, 419) | 4 | 1 | | (27, 109) | 18 | 2 |
| (21, 41) | 6 | 1 | | (27, 271) | 18 | 2 |
| (21, 167) | 6 | 1 | | (41, 163) | 20 | 1 |
| (21, 211) | 12 | 2 | | (49, 197) | 42 | 2 |
| (23, 47) | 22 | 2 | | (57, 7) | 12 | 2 |
| (25, 349) | 10 | 1 | | (69, 137) | 22 | 1 |

In every case one orbit fails, or two (an orbit and its complex conjugate, when the orbit is not its own conjugate). This agrees with Observation M106 of v261: R_r lies in one prime of degree one of the real subfield. The Lean session has these 14 cases as kernel-checked certificates (commit `e6ae0ff2`); the table is a separate computation.

**The sizes** (check 3): |N_r|^{1/φ(r)} = 5.4, 139, 7.8·10³, 3.5·10⁵, 5.8·10⁶, 1.0·10⁹ for r = 5, 7, 9, 11, 13, 15.

## 3. What changes in v261

- Corollary 125 (3) and Corollary 127 hold without the exceptions (Corollary 139 (a)).
- The sentence of v261 §0 "The criterion can fail for one prime of h … and then another prime of h has always worked" is true for the criterion of Theorem 293; for the criterion of Theorem 303 no failure is known at all.
- Open item 1 of v261 §4 (all odd h): the obstruction is weaker than stated there. For h = ℓ₁^a·ℓ₂^b a failure of Theorem 303 needs ℓ₁ | R_{ℓ₂^b} and ℓ₂ | R_{ℓ₁^a} as divisibilities in the cyclotomic rings, that is ℓ₁^{φ(ℓ₂^b)} | N_{ℓ₂^b} and more, and not only ℓ₁ | N_{ℓ₂^b}. On the model of v261 §3a (R_r like a random integer of the real subfield) the chance that ℓ divides R_r is of the size ℓ^{−φ(r)/2}, not 1/ℓ. This is a reason to expect that Theorem 303 always applies; it is not a proof, and the question for all odd h stays open.

Notes with pointers to this addendum are added in v261 (top, §0, §4).

## 4. Open

1. All odd h: is there, for every odd h, a prime ℓ | h with ℓ ∤ R_r? Equivalently for the first interesting shape: are there odd primes ℓ₁ ≠ ℓ₂ and a, b ≥ 1 with ℓ₁ | R_{ℓ₂^b} and ℓ₂ | R_{ℓ₁^a}? A bound |N_r|^{1/φ(r)} < (smallest prime of interest) would settle cases, but the six values above grow fast with r, so sizes alone do not do it.
2. Is ℓ | R_r ever true for an odd prime ℓ ∤ r? None is known (r ≤ 15 by Corollary 139 (a); the 3600 pairs of v261 were not all retested with the count of orbits, only the 14 that failed there, and the other 3586 pass already in every orbit).
3. The check by the second instance.
