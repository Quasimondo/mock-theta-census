# Mock theta search: addendum v47 (the paper of Folsom, Males, Rolen and Storzer read in full: how it relates to the partition result; the theta-weighted sums)

Session of 29 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Task: settle how the parity term of v44/v45 relates to A. Folsom, J. Males, L. Rolen, M. Storzer, *Oscillating asymptotics and conjectures of Andrews*, arXiv:2305.16654v5 (uploaded by Mario Klingemann, 36 pages; I read the statements, the proofs of Theorems 1.2 and 1.3 and the circle-method part in full, and skimmed §§5, 6). Results: (1) our statements do not follow from theirs, but the two fit together exactly through Ramanujan's identity, and the fit is visible in the numbers; (2) a cleaner form of the conjecture, without a main term to subtract; (3) our formal expansion reproduces the published constants of their Theorem 1.2. The note is revised: `docs/odd-even-partitions-note-v2.md`. Scripts and output are in `psi_star/v47/`.

**Independent check** (Claude Opus, 29 Nov 2026, `psi_star/v47/check_v46_47.py`, own code; a spot check). - The identity c(n) = (−1)ⁿV₁(n) − 2p(n) holds exactly to q¹⁶¹⁰ (see the note in v46).
- The conjecture of §3 at n = 400, 800, 1600, with my own exact p(n), c(n) and C(n) from the exact β_k of v45 to order 8:
  - p/(−C/2) − 1 = −1.32·10⁻⁶, −7.2·10⁻⁹, −7.2·10⁻¹³;
  - c/C − 1 = 1.63·10⁻⁵, 1.4·10⁻⁶, 1.33·10⁻⁹.

  These agree with §4. The last p-value differs from the table's −1.4·10⁻¹², which uses 15 terms; the difference is within the truncation of my 9-term series.
- The comparison with the constants of Folsom–Males–Rolen–Storzer and with their Theorem 1.3 was read, not recomputed.

Labels: **literature**, **verified**, **derivation** (formal, as in v45).

Notation of v43 to v46: 𝒪, OE(n); v₁(q) = Σ q^{m(m+1)/2}/(−q²;q²)_m = Σ V₁(n)qⁿ; P(q) = Σ_{m≥1} (−1)^{m−1}q^{2m²}/(−q;q²)_{2m} = Σ p(n)qⁿ; Cl₂ = Cl₂(π/3); A₁ = i·Cl₂/2; β_k the coefficients of v45.

---

## 1. What the paper proves (literature)

- **Theorem 1.2.** For a root of unity ζ of order m: if 4 ∤ m, v₁(ζe^{−z}) = O(1) as z → 0 on any ray in the right half-plane (with the limit given explicitly). If 4 | m, on rays with arg z ≠ 0: v₁(ζe^{−z}) = e^{16V/(m²z)}·√(2πi/z)·γ⁺(z) + e^{−16V/(m²z)}·√(2πi/(−z))·γ⁻(z), V = i·Cl₂/8, with power series γ^±. For ζ = ±i the first coefficients are given: γ^∓ = 1/(2·(3(2 ± √3))^{1/4}), then (1/3 ± 77√3/216)·i·z and (−89449/31104 ∓ 647√3/648)·z².
- **Theorem 1.3.** V₁(n) = (−1)^{⌊n/2⌋}·n^{−1/2}·e^{√(2|V|n)}·(γ⁺ + (−1)ⁿγ⁻)·(cos√(2|V|n) − (−1)ⁿ sin√(2|V|n))·(1 + O(n^{−1/2})) + O(n^{−1/2}e^{√(|V|n/2)}). Also a formula (4) summing the contributions of all roots of order divisible by 4, stated as a non-convergent asymptotic formula without error bound.
- **Theorem 1.1.** Andrews' Conjecture 4 on the signs of V₁(n), and Conjecture 3 away from a set of density 0.
- **Method.** For each residue class, a contour integral of Watson's type with kernel 1/sin; the contour is moved through the saddle, the residues at negative indices give power series φ(z), the saddle gives the exponentials (saddle equation (1 − X)² = −X, X = e(±1/6)); then Wright's circle method with major arcs at ±i.
- The paper notes that v₁ is closely related to Jang's 𝒪 and expects the method to apply to similar series. It does not treat 𝒪.

---

## 2. How it relates to v43 to v46

- **Not a consequence.** Ramanujan's identity (v46): θ₄(q)·𝒪(q) = v₁(−q) − 2P(q). It contains P, on which the paper has nothing. So the expansion of 𝒪 at q = −1 and the parity term do not follow from the paper.
- **A decomposition by the order of the root of unity.** v₁ has its exponentials at the orders divisible by 4 and is bounded at q = ±1 (Theorem 1.2 (1)). So at q = −1 the singular behaviour of θ₄·𝒪 is that of −2P, and it is given by our expansion: θ₄(−e^{−ε}) = √(π/ε)·(1 + exponentially small) times 𝒪(−e^{−ε}) = Re[(1 + i)·√(2/√3)·e^{A₁/ε}·Σ β_k εᵏ]. At q = ±i the identity relates 𝒪 to their expansion of v₁.
- **Same formula.** Their exponent 16V/(m²z) at m = 2 is 4V/z = i·Cl₂/(2z), our exponent at q = −1. The saddle equation and the field ℚ(√−3) are the same; their coefficients have the denominators 216 and 31104, as ours (v45).
- **Same method as v10 to v13 here.** Their contour integral of Watson's type, the residues on one side giving a power series and the saddle giving exponentials, is the mechanism of the kernel integral of this project. For 𝒪 the terms of negative index vanish (1/(q²;q²)_n = 0 for n < 0), so no power-series term φ appears; this agrees with Proposition J of v43 and with the numerics at q = −1.

---

## 3. The theta-weighted sums (derivation; verified; proved to every fixed order in v192)

Let c(n) = Σ_{j∈ℤ} (−1)ʲ·OE(n − j²), the coefficients of θ₄·𝒪 (the left side of Theorem 4 of Andrews' paper). By the identity, c(n) = (−1)ⁿ·V₁(n) − 2·p(n). From the expansion at q = −1 and (1/2πi)∫ ε^{k−1/2}e^{A/ε + nε}dε = (A/n)^{(2k+1)/4}·I_{−k−1/2}(2√(An)), which differs from the same expression with I_{k+1/2} by a term with K_{k+1/2}, exponentially small here (Lemma P199 of v192); the series is written with I_{k+1/2}:

  C(n) = (−1)ⁿ·√π·Re{ (1 + i)·√(2/√3)·Σ_k β_k·(A₁/n)^{(2k+1)/4}·I_{k+1/2}(2√(A₁n)) }
     ~ (−1)ⁿ·3^{−1/4}·n^{−1/2}·e^{√(Cl₂·n)}·cos(√(Cl₂·n) + π/4).

**Conjecture.** −2·p(n) = C(n) + (smaller), and c(n) = C(n) + (−1)ⁿ·V₁(n) + (smaller).

At q = 1 the product θ₄·𝒪 is exponentially small, and at roots of odd order as well, so there is no dominant smooth term: the tetrahedron oscillation is the leading behaviour of c(n) and of p(n). In Andrews' paper −p(n) = P₊(n) − P₋(n) is a signed count of a class of partitions.

---

## 4. Numerical checks (`psi_star/v47/run_log.txt`)

| check | result |
|---|---|
| general expansion (`gen.py`) against v45: a₁, a₂ at the saddle of G(i) | ≤ 3·10⁻⁴¹ |
| against the paper, Theorem 1.2 (3), both saddles of the even part of v₁(i·e^{−z}): exponent ∓V/z; leading constants γ^∓; coefficients of z and z² | exact to working precision (≤ 6·10⁻³⁹ at 40 digits) |
| c(n)/C(n) − 1 at n = 200, 400, 800, 1600, 3200, 6000 (15 terms) | 6.9·10⁻⁵, 1.6·10⁻⁵, 1.4·10⁻⁶, 1.3·10⁻⁹, −1.0·10⁻¹², 8.9·10⁻¹⁸ |
| (c(n) − leading form)/envelope at n = 200 … 6000 | between −3.4·10⁻³ and 1.6·10⁻³ |
| Ramanujan's identity c(n) = (−1)ⁿV₁(n) − 2p(n) | exact for n ≤ 3000 |
| p(n)/(−C(n)/2) − 1 at n = 400, 800, 1600, 3000 | −1.3·10⁻⁶, −7.2·10⁻⁹, −1.4·10⁻¹², 8.4·10⁻¹⁷ |
| (c(n) − C(n))/((−1)ⁿV₁(n)) at n = 400, 800, 1600, 3000 | 0.925, 0.9949, 0.99898, 0.999955 |
| V₁(n) minus the main term of Theorem 1.3, divided by e^{√(2\|V\|n)}/√n, n = 400 … 3000 | between −3·10⁻³ and 6·10⁻³ |

So the remainder of c(n) after the term from q = −1 is the sequence V₁(n) of the paper, and p(n) is given by the term from q = −1 alone to 16 digits at n = 3000. The last row confirms their Theorem 1.3 numerically at the level of its error term.

---

## 5. Remarks

- **The prefactor in the comparison with the paper.** For q = i·e^{−z} the even part of v₁ is Σ_k (−i)^k 𝒬^{k²/2+k/4}/((𝒬^{1/2};𝒬)_k(−𝒬;𝒬)_k) with 𝒬 = e^{−4z}; the infinite products give e^{π²/(12h) − h/48}, h = 4z. The two saddles x₀ = e^{πi/6}, e^{5πi/6} of this one sum give γ⁻ and γ⁺ with their series. The comparison of the leading constants is in absolute value; the phase was not tracked through the branch of √(2πi/(∓z)).
- **Why p(n) is so clean.** In P = ½(v₁(−q) − θ₄·𝒪) the contributions of the fourth roots of unity must cancel to the accuracy seen (the remainder of p(n) is far below e^{(√Cl₂/2)√n}). So P appears to carry only the roots of order ≡ 2 mod 4. Not analysed.

---

## 6. Open

1. A proof of the two conjectures by the method of the paper, run for 𝒪 at q = ±1 (and for P at q = −1 through the identity). Done by another method for the expansions to every fixed order: v189, v190 for OE(n) relative to an arc integral, v192 for c(n) and p(n) without it.
2. The next layers: P at the roots of order 6, 10, …; 𝒪 at the roots of order 3 and 4 (v45 §5).
3. Whether the sum of all layers is an exact formula of Rademacher type for c(n).

---

## 7. Scripts (`psi_star/v47/`)

- `gen.py`: the formal expansion for sums with several Pochhammer symbols (numeric, mpmath).
- `f1_fmrs.py`: the check against v45 and against Theorem 1.2 (3) of the paper.
- `c1_theta.py`: the sums c(n), the prediction C(n), p(n) and V₁(n); uses `../v44/o1_coeffs.py` and `../v45/formal.py`.
- `run_log.txt`: output of `python3 f1_fmrs.py` followed by `python3 c1_theta.py` (5 seconds). `README.md`.
