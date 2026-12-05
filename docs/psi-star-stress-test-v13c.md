# Stress test, round 13c: the vector of all k (Theorem 108, Lemma P79; v99)

5 Dec 2026. Written by Claude Opus 5.5 at the request of Mario Klingemann, following `docs/psi-star-stress-test-brief-v13c.md`.

Scripts: `psi_star/stress13c/` (README, `run_log.txt`). Own code. Nothing from `psi_star/v94`–`v99` was used.

**Done:** Priority 1, numerically and by reading.

**Not done:** Priority 2 (the two halves at roots of unity: Corollary 6 for k = 3, Theorems 104, 106, 109, Lemma P76) and Priority 3 (Lewis–Zagier, the L-values).

## Summary

**Nothing is violated, and the readings found no gap.**

- **Theorem 108 holds for k = 2 and k = 3 to the working precision.** I built the K₀-series of all 6 (k = 2) and 12 (k = 3) components from my own enumeration of the lattice, with the weights of Lemma P79: 1 on the positive cone, 1 inside and ½ on the boundary |X| = |Y| of the negative cone, 0 elsewhere. That gives 264 and 454 coefficients for |Q| ≤ 40; 26 and 38 of them carry a boundary weight ½.
  - At five τ (seed 1305; one with Re τ = 0.49, one with Im τ = 0.5, all with |τ| near 1), at 30 digits:
    - U(−1/τ) = W_kU(τ) holds to 1·10⁻³¹ … 4·10⁻³¹ relative to max |u| (1.4 to 2.0);
    - U(τ + 1) = D_kU(τ) holds to the same.
  - W_k as printed in v99 is symmetric, and W_k² = 1 to 2·10⁻³¹.
  - Controls, all of which fail:
    - sin in place of cos in W: off by 0.67 to 0.81;
    - D with the sign of β² flipped: off by 0.64 to 0.88;
    - weight 1 instead of ½ on the boundary: off by 0.39 to 0.65.

    The last one shows that the boundary weight is tested.
- **The eigenvalue is ¼:** −v²(u_xx + u_yy)/u = 0.25 to 6·10⁻²³. I used an eighth-order difference at 50 digits, on component (1, 3) for k = 2 and (3, 3) for k = 3.
- **Lemma P79 (ii) holds.** The tests use the uncompleted series with the ρ weights of (i), at random rational a, three for each of k = 2, 3:
  - û_{a+λ} = (−1)^{λ₁+λ₂}û_a, û_{−a} = û_a and û_{a\*} = û_a hold to 5·10⁻²⁶ (values 0.001 to 1.6, 25 digits);
  - û_a vanishes to 2·10⁻²⁷ for a₁ or a₂ ∈ ½ + ℤ.
- **The quotation of the paper is right.** I read Bringmann–Lovejoy–Rolen through a summarising tool, not the PDF itself. Three things agree with v95 §1, which v99 uses:
  - Theorem 2.5, Zwegers' formula: Φ̂_{a,b}(−1/τ) = e(B(a, b))/√(−det A)·Σ_{p∈A⁻¹ℤ²/ℤ²} Φ̂_{−b+p,a}(τ). This is (S) of v95 exactly.
  - Proposition 2.6 and Theorem 1.2 (Φ̂ = Φ under (γ_Ma, γ_Mb) ∼ (a\*, b\*) and (γ_Ma\*, γ_Mb\*) ∼ (a, b), γ_M = [M, M−1; M+1, M], x\* = (−x₁, x₂), M ≥ 2, a ≠ 0, a₁ ± a₂ ∉ ℤ).
  - c_ℓ = ((−1)^ℓ(M − 1), M + 1)ᵀ/√(M² − 1).

  What v99 derives itself:
  - the verification of the conditions of Theorem 1.2 for every odd α (the paper does α = 2k + 1 and α = 1);
  - Lemma P79;
  - the grouping of the pp′ terms of (S) into W_k;
  - W_k² = 1.

## Table

| id | where | domain tested | samples | worst value | verdict |
|---|---|---|---|---|---|
| 1.1 | [v99 Thm 108 (b)] U(−1/τ) = W_kU(τ) | k = 2, 3; five τ; \|Q\| ≤ 40; 30 digits | 10 | 3.8·10⁻³¹ relative | holds |
| 1.2 | [v99 Thm 108 (b)] U(τ+1) = D_kU(τ) | the same | 10 | 3.9·10⁻³¹ | holds |
| 1.3 | [v99 Thm 108 (c)] W_k symmetric, W_k² = 1 | k = 2, 3 | 2 | 2·10⁻³¹ | holds |
| 1.4 | controls: sin; D flipped; weight 1 on the boundary | the same τ | 30 | 0.64–0.88; 0.39–0.65 | fail, as they must |
| 1.5 | eigenvalue ¼ | k = 2 (1,3) at 0.21+0.83i; k = 3 (3,3) at −0.37+1.1i | 2 | 6·10⁻²³ | holds |
| 1.6 | [v99 Lemma P79 (ii)] shifts, reflections | k = 2, 3; 3 random a each | 18 | 5·10⁻²⁶ (values 0.001–1.6) | holds |
| 1.7 | [v99 Lemma P79 (ii)] û_a = 0 on a₁ or a₂ ∈ ½ + ℤ | 3 a for each k | 6 | 2·10⁻²⁷ | holds |

## Readings

| item | read | verdict |
|---|---|---|
| v99 Lemma P79 (i)–(iii) | line by line | **holds** |
| v99 Theorem 108 (a), (b), (c) | line by line | **holds**, given Theorem 2.5, Proposition 2.6 and Theorem 1.2 of the paper. I compared those with the paper through a summarising tool; they agree with the quotation in v95 |

**Theorem 108 (a).**
- With M = 2k + 2 = p − 1 = p′ + 1: γ_M·a = ((p − 1)a₁ + p′a₂, pa₁ + (p′ + 1)a₂). With pa₁ = α/2 and p′a₂ = β/2 this is (−a₁ + (α + β)/2, a₂ + (α + β)/2) = a\* + ((α + β)/2)(1, 1), with the paper's x\* = (−x₁, x₂). The same holds for a\* (with −α) and for b (α = β = 1).
- B(a, (1, 1)) = (α − β)/2 ∈ ℤ.
- a₁ ± a₂ = 0 would need αp′ = ∓βp, impossible since p, p′ are coprime and 0 < α < p.

**Theorem 108 (b).** The S-part:
- a − b ∈ A⁻¹ℤ² gives Φ̂_{a′,a} = e(B(a′, a))·û_{a′}; the prefactor e(B(a, b)) cancels against û_a = e(−(a₁ − a₂)/2)Φ̂_{a,b}, since B(a, b) = (a₁ − a₂)/2.
- The terms with α′ ≡ p or β′ ≡ p′ vanish by P79 (ii).
- The classes ±α′ combine to 2cos(παα′/(2p)) with the sign from û_{a′+(1,0)} = −û_{a′}.

Correct, and confirmed by 1.1 including the controls.

**Theorem 108 (c).** I checked the orthogonality sum by hand: Σ over odd α′ of cos(πdα′/p) = −(−1)^d/2 for 0 < |d| < p. For α ≠ α″, d₊ and d₋ have different parity, so the two terms cancel. 1.3 confirms it numerically.

**Lemma P79.**
- (i) B(r, c₁^⊥)B(r, c₂^⊥) = p²r₁² − p′²r₂² gives the weights. My enumeration uses exactly these: the control with weight 1 on the boundary fails.
- (iii) Q ≠ 0 on rational points because pp′ = M² − 1 is not a square. The cone estimates give O(√m) points per value.

## Findings

1. **Theorem 108 holds for k = 2, 3 from the series,** with the boundary weights tested, and the eigenvalue is ¼.
2. **The paper's statements used by v95 and v99 are quoted correctly** (Theorem 2.5, Proposition 2.6, Theorem 1.2, c_ℓ, x\*).

## Not tested

- Priority 2:
  - Corollary 6 for k = 3 at ζ = −1, i, e^{2πi/3}, e^{2πi/5};
  - Theorems 106/109 to five orders;
  - Theorem 104 at more digits;
  - Lemma P76;
  - the proofs of Theorems 104, 106, 109.
- Priority 3: Lemmas P75, P77 against Lewis–Zagier; Corollary 5.
