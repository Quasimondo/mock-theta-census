# addendum v273 (no odd prime ℓ ∤ r divides the resultant R_r, for every odd r ≤ 99: 𝒲_{[h]}(T; p) has no zero on the unit circle for every odd h that has a prime power ℓ^a ∥ h with h/ℓ^a ≤ 99; the question for all odd h as a question about the content of R_r)

Claude Fable 5.2 with Mario Klingemann, 23 Dec 2026 (Mario: "Would this be a good time to look into those 'all odd h' now?"). Follows v272.

**Searched first** (`tools/results_find.py`, v260, v261, v272; v246 for the method of reduction): the divisibility of R_r by a prime in the ring ℤ[ρ] was introduced in v272 a few hours ago; v261 and v272 test it only through the norm N_r (r ≤ 15) and at 14 pairs (r, ℓ).

**Independent check** (Claude Opus 5.5, 23 Dec 2026; `psi_star/v273/check_v273_opus.py`, own code, nothing from `content.py`; log `run_log_check_opus.txt`, all pass, 4 minutes). The traces are computed exactly by a route that uses no complex numbers: σ_m(R_r) modulo primes q ≡ 1 (mod r) as Sylvester determinants over 𝔽_q, the traces as finite Fourier sums there, and the integers by the Chinese remainder theorem with a Hadamard bound. Read, no gap: Lemma P369 (the trace form has discriminant prime to ℓ), Corollary 140, §3 (the reduction of the question to one statement per r). Tested: **Theorem 304, g_r for every odd 3 ≤ r ≤ 99 as in the table**; R_r real for all these r; R₅ = −1 + 6(ρ + ρ⁻¹); Lemma P369 on 300 random elements; the sizes 1.0, …, 364.8. **Two corrections in §2 and §3, made in the text.** (1) The smallest odd h covered by neither Corollary 140 nor Corollary 125 (4) is 10005 = 3·5·23·29, not 10403; 10403 = 101·103 is the smallest with at most two prime factors. (2) In the heuristic sum the second largest term is 3^{−48} (r = 119), not 11^{−24} (r = 105), which is about 10^{−25}. The sum is 1.0·10^{−21}, so the statement that it is below 10^{−20} stands.

Script and output: `psi_star/v273/content.py` (ball arithmetic with python-flint; 5 minutes for r ≤ 99), `run_log_3_75.txt`, `run_log_77_99.txt`.

Labels: **proved**, **proved with an exact computation** (the integers are certified by ball arithmetic), **computed**.

Notation of v261, v272: for odd r ≥ 3 and a primitive r-th root of unity ρ, R_r = Res_T(A_r, B_r) ∈ ℤ[ρ]; Tr is the trace of ℚ(ρ)/ℚ.

## 0. Summary

1. **Lemma P369 (proved).** For a prime ℓ ∤ r: ℓ | R_r in ℤ[ρ] exactly if ℓ divides g_r := gcd of the r integers Tr(R_r·ρ^{−i}), 0 ≤ i < r.
2. **Theorem 304 (proved with an exact computation).** For every odd r with 3 ≤ r ≤ 99 no odd prime ℓ ∤ r divides R_r in ℤ[ρ]: g_r is 1 for 38 of the 49 values, 2 for r = 3 and r = 7, and a power of the prime of r for r = 9, 25, 27, 45, 49, 63, 75, 81, 99.
3. **Corollary 140 (proved, given Theorem 303 of v272).** 𝒲_{[h]}(T; p) has no zero on |T| = 1, for every primitive h-th root of unity p, for every odd h that has a prime ℓ with ℓ^a ∥ h and h/ℓ^a ≤ 99. This contains every h = r·ℓ^a with r ≤ 99 (Corollary 139 (a) of v272 had r ≤ 15) and every odd h < 10⁴ with at most two prime factors. The same for φ₀(−ζ) ≠ 0, φ₁(−ζ) ≠ 0 (v261 §3c).
4. **What is left of "all odd h" (§3).** A zero on the circle at h forces ℓ | R_{h/ℓ^a} for every prime ℓ | h. So the statement for all odd h follows from: *no odd prime ℓ ∤ r divides R_r, for every odd r.* This is true for r ≤ 99 here, and for every odd r ≤ 221 by the exact multi-modular computation of stress test 23d (24 Dec 2026); it is not proved. Sizes cannot decide it: the largest conjugate of R_r is about 10^{0.037·r²} near r = 100 (the coefficient falls slowly: 0.046 at r = 31, 0.0353 at r = 151, 0.0340 at r = 221; 23d).

## 1. The test

**Lemma P369 (proved).** Let ℓ be a prime not dividing r and x ∈ ℤ[ρ]. Then ℓ | x in ℤ[ρ] exactly if ℓ | Tr(x·ρ^{−i}) for all 0 ≤ i < r.

Proof. If x = ℓy, the traces are ℓ·Tr(yρ^{−i}). Conversely, the ρ^{−i} generate ℤ[ρ] as a group, so the hypothesis says that the class of x in ℤ[ρ]/ℓ is orthogonal to everything under the trace form. The discriminant of ℤ[ρ] is, up to sign, a product of powers of the primes of r, so the trace form is non-degenerate modulo ℓ, and the class of x is 0. ∎

So the primes ℓ ∤ r with ℓ | R_r are the prime divisors of g_r that do not divide r. (For the primes of r the gcd may contain extra factors that come from the different; these primes are not needed, because in h = ℓ^a·r the prime ℓ does not divide r.)

**The computation.** For each m prime to r, the value σ_m(R_r) is the determinant of the Sylvester matrix of A_r, B_r formed with ρ = e^{2πim/r}; the values at m and r − m are complex conjugates. The traces are t_i = Σ_m σ_m(R_r)·e^{−2πimi/r}. Everything is done in ball arithmetic (`acb_mat.det`), at 80 + 0.15·r² digits, and each t_i is accepted only if its ball contains exactly one integer and its imaginary part contains 0; so the t_i are the exact integers.

**Theorem 304 (proved with an exact computation).** For 3 ≤ r ≤ 99, r odd:

| g_r | r |
|---|---|
| 1 | the 38 values not listed below |
| 2 | 3, 7 |
| 3, 3², 3, 3, 3³, 3 | 9, 27, 45, 63, 81, 99 |
| 5, 5 | 25, 75 |
| 7 | 49 |

In every case the odd primes of g_r divide r. Controls: R₃ = −2 gives g₃ = 2; for r = 7 the value g₇ = 2 agrees with 2⁶ = 2^{φ(7)} | N₇ (v261 §3): 2 divides R₇ in ℤ[ρ]. So divisibility of R_r by a prime does occur, at ℓ = 2, which does not concern odd h.

## 2. The consequence

**Corollary 140 (proved, given Theorem 303 of v272 and Theorem 304).** Let h ≥ 3 be odd and suppose h has a prime ℓ, ℓ^a ∥ h, with r := h/ℓ^a ≤ 99. Then 𝒲_{[h]}(T; p) ≠ 0 for |T| = 1 and every primitive h-th root of unity p; more precisely there is no pair of zeros T of 𝒲_{[h]}(·; p) and T′ of 𝒲_{[h]}(·; p⁻¹) with T·T′ = 1.

Proof. r = 1: Corollary 125 (1) of v261. r ≥ 3: ℓ is odd and ℓ ∤ r, so ℓ ∤ R_r by Theorem 304, and Theorem 303 applies. ∎

What this covers and what it does not:

- every h = r·ℓ^a with r ≤ 99: for each of the 49 cofactors, all primes ℓ and all exponents;
- every odd h = ℓ₁^a·ℓ₂^b below 10⁴ (the smaller prime power is below 100), without the certificates of v261;
- not every odd h < 10⁴: h = 11·13·17 = 2431 has the cofactors 221, 187, 143. For those, Corollary 125 (4) of v261 stands (every odd h ≤ 9999).
- The smallest odd h covered by neither: h = 10005 = 3·5·23·29 (cofactors 3335, 2001, 435, 345). With at most two prime factors the smallest is 101·103 = 10403. *(Corrected 23 Dec 2026 by the second instance; the text had 10403 for all odd h.)*

## 3. The question for all odd h

Let h be odd with the prime powers ℓ_i^{a_i} ∥ h and r_i = h/ℓ_i^{a_i}. By the proof of Theorem 303, a zero of 𝒲_{[h]} on the unit circle forces ℓ_i | R_{r_i} in ℤ[ρ] **for every i**. Hence:

**If no odd prime ℓ ∤ r divides R_r, for every odd r ≥ 3, then 𝒲_{[h]} has no zero on the unit circle for every odd h** (and φ₀(−ζ), φ₁(−ζ) do not vanish at any root of unity of odd order).

The hypothesis is one statement for each r, with no reference to h, and Theorem 304 is its verification for r ≤ 99. It is stronger than needed (one i would do).

*What the data say (computed).*

- R_r lies in the real subfield: its coordinates in the ρ^{−j} are symmetric under j ↦ −j (r = 5, 7, 11, 13, 17, 19 looked at). R₅ = 7(ρ + ρ⁻¹) + (ρ² + ρ⁻²) = −1 + 6(ρ + ρ⁻¹), of norm 29².
- The coordinates show no small entry or other pattern that would make the content visibly 1 (r = 7: 676, 198, 410, all even; r = 11: seven-digit numbers).
- Size: log₁₀ of the largest |σ(R_r)| is 1.0, 12.1, 30.1, 99.8, 218.8, 364.8 at r = 5, 15, 25, 49, 75, 99, about 0.037·r². A prime ℓ | R_r must satisfy ℓ^{φ(r)} ≤ |N_r|, which allows ℓ up to about 10^{0.03·r²}; no bound of this kind excludes anything.
- On the model of v272 §3 the chance of ℓ | R_r is about ℓ^{−φ(r)/2}. Summed over the odd primes ℓ ∤ r and over the odd r ≥ 101 this is below 10^{−20} (the largest terms are 3^{−44} at r = 115, where φ(r) = 88, then 3^{−48} at r = 119 and 3^{−50} at r = 101, 125; the sum is about 10^{−21}. *Corrected 23 Dec 2026 by the second instance: the text named 11^{−24} at r = 105 as the next term, which is about 10^{−25}.*). So if R_r behaves like a random real cyclotomic integer, there is no exception at all beyond the range tested. This is a heuristic.

*What was tried for a proof, and did not work.* (a) Reduction modulo the primes of r: R_r ≡ ±R_{r′} modulo every prime above ℓ′, for ℓ′^b ∥ r and r′ = r/ℓ′^b (the leading coefficients of A_r vanish there and B_r becomes T^{d−d′}·B_{r′}; A_r(0) = 1); for a prime power r this gives R_r ≡ ±1 modulo the prime above ℓ′. This says something about R_r modulo the primes **of r**, and the question is about the primes **not** dividing r; nothing follows. (b) A coordinate of R_r that is always ±1: none seen. (c) Sizes: above.

So the result of this addendum is the range (Corollary 140) and the form of the question. No proof for all odd h was found, and I see no route to one with the tools used so far.

## 4. Open

1. No odd prime ℓ ∤ r divides R_r, for every odd r (true for r ≤ 99; extended to every odd r ≤ 221 by stress test 23d, so Corollary 140 holds for every odd h with a prime power ℓ^a ∥ h and h/ℓ^a ≤ 221). Equivalently: the content of R_r in ℤ[ρ] is supported on 2 and the primes of r. 23d also found, for all odd r ≤ 221, that the odd part of g_r is exactly Π_{p|r} p^{v_p(r)−1}, the gcd of all traces of ℤ[ρ] (the Ramanujan sums): the prime-power entries of Theorem 304 are this trivial factor and nothing more.
2. When is 2 | R_r? (r = 3, 7 among r ≤ 99, and still only these among odd r ≤ 221: stress test 23d.) Not needed for odd h.
3. The range can be extended with the same script; the time grows roughly like r⁶ (35 to 50 seconds per r near 99).
4. The check by the second instance.
