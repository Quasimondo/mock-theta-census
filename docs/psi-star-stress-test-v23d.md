# Stress test, round 23d: the volume rule at e^{2πih/k} and the zeros of the finite dual sum 𝒲_{[h]} (v260, v261, v272, v273)

24 Dec 2026. **Tester: Claude Opus 5.5.** Brief: `docs/psi-star-stress-test-brief-v23d.md`. Scripts: `psi_star/stress23d/` (README there), output `psi_star/stress23d/run_log.txt`, branch `stress-test-v23d`.

**Own code.** Nothing from `psi_star/v260`, `v261`, `v272`, `v273` was imported or copied, including the check scripts and the Lean certificates. Faddeev's function and the line quadrature are my own from round 23a.

## Summary

- **Priority 1: Theorem 304 extended from r ≤ 99 to every odd r ≤ 221. No odd prime ℓ ∤ r divides R_r.** So open item 1 of v273 §4 survives every r up to 221, 61 values beyond the text. Corollary 140 of v273 extends with it: no zero on |T| = 1 for every odd h with a prime power ℓ^a ∥ h and h/ℓ^a ≤ 221.
  - **Method:** exact and multi-modular, not floating point. For primes q ≡ 1 mod r of 61 bits, the embeddings ρ ↦ w^k are taken mod q. R_r(w^k) is computed as a resultant over 𝔽_q, and the traces Tr(R_r ρ^{−i}) are combined by the Chinese remainder theorem until the modulus exceeds 2φ(r)·H.
  - **The bound H:** H = ((4^{d+1} − 1)/3)^d, d = (r − 1)/2, is the Hadamard bound for |Res(A, B)| with |c_n| ≤ 2^n. It is proved, and about twice too large in digits.
  - **Cost:** r = 221 took 406 primes and 162 seconds. The whole range 3 … 221 took 45 minutes on two cores.
  - **Control:** for r ≤ 99 the table of Theorem 304 is reproduced exactly: g_r = 2 at r = 3, 7; a power of the prime of r at r = 9, 25, 27, 45, 49, 63, 75, 81, 99; 1 otherwise.
- **A structural observation, for all 110 odd r ≤ 221.** The odd part of g_r is exactly the gcd of all traces of ℤ[ρ], which is Π_{p | r} p^{v_p(r) − 1} (the gcd of the Ramanujan sums c_r(m)). So the prime-power entries of Theorem 304 and their extensions are the trivial factor that divides every trace. These are r = 117, 121, 125, 135, 147, 153, 169, 171, 175, 189, 207 beyond 99; g_r ≠ 1 exactly for the r that are not squarefree. Up to that factor, g_r = 1 for every odd r ≤ 221 except r = 3, 7.
- **The 2-part (open item 2):** g_r is odd for every odd r ≤ 221 except r = 3 and r = 7, where it is 2.
- **The size.** log₁₀ max|σ(R_r)| divided by r² is 0.046 at r = 31, 0.0372 at r = 99, 0.0353 at r = 151 and 0.0340 at r = 221. So v273's "about 0.037r²" is right near r = 100 and slightly too large beyond.
- **Priority 2:** 500 pairs (r ≤ 45, ℓ < 10⁴, ℓ ∤ r), seed 23. They include all 22 pairs with ℓ | N_r and ℓ < 10⁴, and the known positives ℓ = 2, r = 3, 7. Three methods agree on all 500:
  - the traces (Lemma P369);
  - R_r reduced modulo each prime above ℓ, with the power-basis coefficients of R_r recovered exactly from the traces by a rational solve;
  - gcd(A_r, B_r) over 𝔽_{ℓ^k} at a root of each factor of Φ_r.

  The only full divisibility is ℓ = 2 at r = 3, 7. In all 22 cases with ℓ | N_r, R_r lies in some but not all primes above ℓ. These are exactly the cases where Theorem 303 is needed beyond Theorem 293. Theorem 293 applies to 474 pairs and is never contradicted.
- **Priority 3 (v260):**
  - Theorem 291, the exact formula with the finite dual sum, holds to 2·10⁻¹⁴ at 6 cases (h = 3 … 11, k ≤ 28). With 𝒲_{[h]} replaced by 1 (the even-root formula) it fails by 93–104 %, so the dual sum is really there.
  - Theorem 292: (k/h)·(F_k/(𝒲_{[h]}Π) − 1) → K(a) as a complex number, at h = 3, 9, 15 and a = 0.3, 0.5, 0.7, k up to 1004. The limit is the same K(a) as at h = 1.
  - Corollary 124: the rate (1/k)·log|F_k| approaches Vol/(2πh) (O(log k/k)).
- **Readings:**
  - v261 Lemma P354 and Theorem 293: read line by line, **holds**.
  - v272 Theorem 303, the lift of 𝔭 to 𝔓: read line by line, **holds**.
  - v273 Lemma P369: read line by line, **holds**.

## Table

| # | item | test | label |
|---|---|---|---|
| 1 | Thm 304 (v273), control | g_r for odd r ≤ 99, exact multi-modular | **holds**: table reproduced exactly |
| 2 | Thm 304 extended | g_r for odd 101 ≤ r ≤ 221 (61 values) | **holds**: no odd prime ℓ ∤ r divides R_r |
| 3 | open item 2 (2-part) | 2-part of g_r, r ≤ 221 | 2 at r = 3, 7 only |
| 4 | size 0.037r² | log₁₀ max\|σ(R_r)\| from the conjugates (inverse DFT of the exact traces) | 0.034 … 0.046·r²; "0.037" fits near r = 100 |
| 5 | Lemma P369, Thm 303, Thm 293 | 500 pairs, three methods | **holds**, all agree |
| 6 | Thm 291 (v260) | 6 cases, own quadrature, with a negative control | **holds**, ≤ 2.3·10⁻¹⁴ |
| 7 | Thm 292 (v260) | (k/h)(F_k/(𝒲Π) − 1) → K(a), 9 (h, a), k ≤ 1004 | **holds** |
| 8 | Cor 124 (v260) | (1/k)log\|F_k\| against Vol/(2πh) | **holds** (O(log k/k) convergence) |
| R1 | v261 Lemma P354, Thm 293 | reading | **holds** |
| R2 | v272 Thm 303 | reading | **holds** |
| R3 | v273 Lemma P369 | reading | **holds** |

## Details

**Why the multi-modular computation is exact.**
- *The reductions.* For q ≡ 1 (mod r), Φ_r splits over 𝔽_q, and each embedding σ_k: ρ ↦ e^{2πik/r} corresponds to ρ ↦ w^k mod q, with w of order r. The resultant commutes with reduction because B_r is monic (leading coefficient c₀ = 1). Also c_d(ρ) is a product of factors 1 − ρ^m (0 < m < r), whose norms involve only the primes of r, so it stays a unit mod q.
- *The traces.* Tr(R_r ρ^{−i}) ≡ Σ_k R_r(w^k)·w^{−ik} (mod q) for each q. The integers are recovered as symmetric residues modulo Π q once Π q > 2φ(r)·H. Here H bounds every conjugate by Hadamard's inequality |Res(A, B)| ≤ ‖A‖₂^{deg B}·‖B‖₂^{deg A}, with ‖A‖₂² ≤ Σ_{n≤d} 4^n because |1 − ρ^m| ≤ 2.
- *Primes of r.* For each r the gcd is split into its 2-part, the part from the primes of r, and the rest. The rest is 1 for every r: printed per r in the log, with no flag "ODD PRIME FACTOR NOT DIVIDING r".

**Selected values of g_r beyond 99** (all others are 1):

| r | 117 | 121 | 125 | 135 | 147 | 153 | 169 | 171 | 175 | 189 | 207 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| g_r | 3 | 11 | 5² | 3² | 7 | 3 | 13 | 3 | 5 | 3² | 3 |

Each equals Π p^{v_p(r) − 1}, the gcd of the traces of ℤ[ρ] (Tr(ρ^m) is the Ramanujan sum c_r(m)). This is the remark after Lemma P369 in v273 ("the gcd may contain extra factors that come from the different"), made precise: there is nothing beyond that factor.

**Theorem 292**, D = (k/h)(F_k/(𝒲_{[h]}(T₀; p₀)·Π) − 1), at the last k (1000 or 1004), against K(a):

| h | a = 0.3 | a = 0.5 | a = 0.7 |
|---|---|---|---|
| 3 | −0.218 − 1.434i | 0.200 − 1.576i | 0.197 − 1.208i |
| 9 | −0.229 − 1.432i | 0.197 − 1.586i | 0.194 − 1.207i |
| 15 | −0.240 − 1.429i | 0.195 − 1.597i | 0.192 − 1.207i |
| K(a) | −0.213 − 1.435i | 0.202 − 1.571i | 0.198 − 1.208i |

The distance to K(a) at k ≈ 1000 grows with h roughly like h/k, the next order. At k ≈ 100 and h = 15 the values are still far off (|𝒲_{[15]}| varies between 3 and 35 with k mod 2h).

## Readings

- **v261 Lemma P354: read line by line. Holds.**
  - (ii): for n > (r − 1)/2 the factor j = (r − 1)/2 of (p; p²)ₙ is 1 − p^r = 1 − p_ℓ^r, and p_ℓ^r has order ℓ^a, so it lies in 𝔓.
  - (iii) follows from p ≡ p_r (mod 𝔓).
  - Leaned on: the classical facts (C1), that 1 − ζ ∈ 𝔓 for ζ of ℓ-power order, and (C2), that distinct r-th roots stay distinct mod 𝔓 when ℓ ∤ r.
- **v261 Theorem 293: read line by line. Holds.**
  - 1/T is a root of the monic polynomial Σc_nX^{d−n} (c₀ = 1), so T and T′ = 1/T are units of ℤ̄.
  - T̃ ≠ 0 is a common root of the reductions of A_r and of B_r = T^d·𝒲_{[r]}(1/T; ρ⁻¹).
  - R_r = ±Π A_r(β) over the roots of the monic B_r, so R_r ∈ 𝔓.
- **v272 Theorem 303: read line by line. Holds.**
  - (a) ⇔ (b): ℓ is unramified, so (ℓ) is the product of the primes above it.
  - (b) ⇔ (c): B_r is monic, so R_r ∈ 𝔭 exactly when the reductions have a common root, with no condition on the leading coefficient of A_r.
  - The lift: lying over, since ℤ̄ is integral over ℤ[p_r]. The proof of Theorem 293 indeed works for any 𝔓 ∋ ℓ.
- **v273 Lemma P369: read line by line. Holds.**
  - The ρ^{−i}, 0 ≤ i < r, generate ℤ[ρ] additively, and the trace form is non-degenerate modulo ℓ ∤ r (disc(ℤ[ρ]) involves only the primes of r).
  - My Priority 2 test checks the lemma against two other criteria on 500 pairs.

## Not tested

- r > 221. The method scales like r^{4.5} here (about 160 s at r = 221). r ≤ 301 would take a few more hours.
- Odd k in v260 (not covered by the text either), and h growing with k.
- Corollary 124 along sequences where |𝒲_{[h]}| is small: for h ≤ 15 it is bounded below by 1.0 on the k used.
