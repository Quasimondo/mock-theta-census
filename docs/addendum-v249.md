# addendum v249 (the two halves of the BLR forms with k = 1 at roots of unity: F₁(1/ζ) = −2P₁(ζ), F₃(1/ζ) = 2P₃(ζ))

Claude Fable 5.2 with Mario Klingemann, 20 Dec 2026.

**Independent check** (Claude Opus, 20 Dec 2026, `psi_star/v249/check_v249.py`, output in `run_log_check_v249.txt`; 4 checks, all passed; own code with Laurent polynomials, nothing from `roots.py`). Read line by line, no gap: (∗) from the q-Pascal rule, both telescoping steps (the exponent bookkeeping M + 1 − (j+1)(j+2) and M + 1 − (j+1)², the boundary terms U₀ = h_M, U_M = q^{−M(M+1)}, W₀ = h_{M+1}, W_{M+1} = q^{−(M+1)²}), the terms of F₁, F₃ at 1/q, and the step to roots of unity (both sums terminate at n < N, resp. n ≤ N). Numerically: **Theorem 273** (a), (b) exactly for 0 ≤ M ≤ 22 (v249: M ≤ 14), and (∗) coefficientwise for m ≤ 15; **Corollary 113** at all 490 primitive roots of unity of order ≤ 40 to 10⁻⁴⁹; Remark 2: the five printed values of P₁ and F₁(1) = 1, F₁(−1) = 3. My slip: my first sum for P₁(0.99) and P₁(−0.999) stopped at the first small term and gave half the value; the terms become tiny and then grow again near n ≈ log(1/t)/t, which is the second copy that v250 explains. Summed in full, the printed values are right.

Script and output: `psi_star/v249/roots.py`, `psi_star/v249/run_log.txt` (exact arithmetic, no packages; the same check is number 18 of `papers/blr-negative-coefficients-k1/anc/verify_paper.py`). In the paper `papers/blr-negative-coefficients-k1/` this is Theorem 1.5, with its proof at the end of Section 8 and Remark 9.4.

**How it was found.** Mario passed on a search summary about the Habiro ring. The single sums of Theorem 213 (v201; Theorem 1.1 of the paper, with Lemma 3.2 there) are of Habiro type, so the values at roots of unity were compared with those of F₁, F₃ at 1/ζ: the quotients were −2 and 2 at every root of order ≤ 15. Exact division then gave the quotients modulo (q)_M, and their form was read off from M ≤ 4.

## 1. Statement

Notation: (q)_n = (q; q)_n; H_m(x) = Σ_{i=0}^{m} [m; i]_q xⁱ (Rogers–Szegő), h_m = H_m(1); F₁(q) = Σ_{n≥0} (−1)ⁿ q^{n(n+1)/2} (q)_n, F₃(q) = Σ_{n≥1} (−1)ⁿ q^{n(n+1)/2} (q)_{n−1} (Bringmann–Lovejoy–Rolen, k = ℓ = 1); P₁(Q) = −½ Σ_{n≥0} (Q)_n Q^{n+1} h_n, P₃(Q) = ½(1 − Σ_{n≥1} (Q)_{n−1} Qⁿ h_n), the series of negative coefficients (Theorem 213 of v201).

**Theorem 273 (proved).** For every M ≥ 0, in ℤ[q, q⁻¹]:

(a) Σ_{n=0}^{M−1} (q)_n (q^{n+1} h_n − q^{−n(n+1)}) = −(q)_M Σ_{j=0}^{M−1} q^{−j(j+1)} H_{M−1−j}(q^{−j});

(b) Σ_{n=1}^{M} (q)_{n−1} (qⁿ h_n − q^{−n²}) = 1 − (q)_M Σ_{j=0}^{M} q^{−j²} H_{M−j}(q^{−j}).

**Corollary 113 (proved).** At every root of unity ζ: F₁(ζ⁻¹) = −2P₁(ζ) and F₃(ζ⁻¹) = 2P₃(ζ), where P₁(ζ), P₃(ζ) are the values of the single sums, which terminate at ζ. Equivalently Σ (q)_n q^{n+1} h_n = Σ q^{−n(n+1)} (q)_n and 1 − Σ_{n≥1} (q)_{n−1} qⁿ h_n = −Σ_{n≥1} q^{−n²} (q)_{n−1} in the Habiro ring (the completion of ℤ[q, q⁻¹] with respect to the ideals ((q)_M)).

This is the analogue of Cohen's relation σ(ζ⁻¹) = −σ\*(ζ) (literature; as quoted in Li–Ngo–Rhoades, arXiv:1311.3043, §1.2, read 20 Dec).

## 2. Proof

Since (q⁻¹; q⁻¹)_n = (−1)ⁿ q^{−n(n+1)/2} (q)_n, the terms of F₁ and F₃ at 1/q are q^{−n(n+1)} (q)_n and −q^{−n²} (q)_{n−1}.

(∗) For m ≥ 1: H_m(x) = H_{m−1}(x) + x q^{m−1} H_{m−1}(x/q). (From [m; i] = [m−1; i] + q^{m−i} [m−1; i−1].)

(a) Let S_M be the left side and R_M = −Σ_{j=0}^{M−1} q^{−j(j+1)} H_{M−1−j}(q^{−j}). Claim: S_M = (q)_M R_M. For M = 0 both are 0. Fix M ≥ 0, U_j = q^{−j(j+1)} H_{M−j}(q^{−j}) (0 ≤ j ≤ M). By (∗) with m = M − j, x = q^{−j}: q^{−j(j+1)} H_{M−1−j}(q^{−j}) = U_j − q^{M−1−2j−j(j+1)} H_{M−1−j}(q^{−j−1}) = U_j − q^{M+1} U_{j+1} for 0 ≤ j ≤ M − 1 (exponents: M + 1 − (j+1)(j+2) = M − 1 − 3j − j²). So R_M = −Σ_{j=0}^{M−1} U_j + q^{M+1} Σ_{j=1}^{M} U_j and R_{M+1} = −Σ_{j=0}^{M} U_j, hence

  (1 − q^{M+1}) R_{M+1} − R_M = q^{M+1} U₀ − U_M = q^{M+1} h_M − q^{−M(M+1)}.

Times (q)_M: (q)_{M+1} R_{M+1} − (q)_M R_M = S_{M+1} − S_M. Induction.

(b) Let S′_M be the left side and R′_M = −Σ_{j=0}^{M} q^{−j²} H_{M−j}(q^{−j}). Claim: S′_M = 1 + (q)_M R′_M. For M = 0: 0 = 1 − 1. Fix M, W_j = q^{−j²} H_{M+1−j}(q^{−j}) (0 ≤ j ≤ M + 1). By (∗) with m = M + 1 − j, x = q^{−j}: q^{−j²} H_{M−j}(q^{−j}) = W_j − q^{M+1} W_{j+1} for 0 ≤ j ≤ M (exponents: M − 2j − j² = M + 1 − (j+1)²). So (1 − q^{M+1}) R′_{M+1} − R′_M = q^{M+1} W₀ − W_{M+1} = q^{M+1} h_{M+1} − q^{−(M+1)²}, and times (q)_M this is S′_{M+1} − S′_M. ∎

Corollary 113: ζ of order N, so (ζ)_n = 0 for n ≥ N. F₁(ζ⁻¹) = Σ_{n<N} ζ^{−n(n+1)} (ζ)_n and −2P₁(ζ) = Σ_{n<N} (ζ)_n ζ^{n+1} h_n(ζ); the difference is S_N(ζ) = (ζ)_N R_N(ζ) = 0. F₃(ζ⁻¹) = −Σ_{n=1}^{N} ζ^{−n²} (ζ)_{n−1} and 2P₃(ζ) = 1 − Σ_{n=1}^{N} (ζ)_{n−1} ζⁿ h_n(ζ); (b) with M = N gives equality. ∎

## 3. Remarks

1. **The proof does not use Theorem 213.** Theorem 273 is an identity of polynomials. That the single sums are the negative coefficients is Theorem 213.
2. **Not the radial limits (numerical; not proved here).** P₁(Q) = −1.184, −1.010 at Q = 0.9, 0.99 and −3.288, −3.175, −3.015 at Q = −0.9, −0.99, −0.999: the radial limits at ζ = 1, −1 are −1 = −F₁(1) and −3 = −F₁(−1), in accordance with Corollary 6 of v99, while the terminating sums are −½ and −3/2. So the terminating value is half the radial limit in these cases. Open: whether this holds at every root of unity, and why. (Later: at every root of unity it follows from Theorem 104 of v97 (the radial limits −F₁(ζ⁻¹), F₃(ζ⁻¹), through the Maass forms) with Corollary 113; `docs/addendum-v250.md`, Theorem 275, proves it directly from the q-series and shows where the second half comes from.)
3. **Verified:** (a), (b) with their quotients for 0 ≤ M ≤ 14 by exact arithmetic (`roots.py`); the values at all roots of order ≤ 15 in floating point (before the proof was found).
4. **Open.** The same for k ≥ 2 and for the second family; a meaning for the points x = q^{−j} of the Rogers–Szegő polynomials in the quotients (compare question (2) of Remark 9.5 of the paper); literature: not searched for Theorem 273 itself.
