# Mock theta search: addendum v214 (the odd-even partitions: the large orders of the coefficients α_j, β_j; with v213 the large-order relation of v48 becomes a relation of each series with itself, verified to 20 digits at the order 60; the saddles on all sheets; a singularity of the split integrand that cancels in the product; the rate Cl₂ of the β_j is not proved; the summability theorem of Fantini and Wheeler as a route)

Session of 11 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v213.md`. Task: record the growth of the coefficients β_j at q = −1 and try to prove that its rate is Cl₂(π/3).

Not yet checked by the second instance.

Labels: **proved** (a complete argument is written here), **verified** (numerical or exact computation at finitely many orders), **derivation**, **interpretation**, **literature** (here: from a machine-made summary of the arXiv text of one paper, which I have not read in full; marked where used).

Notation. As in v213: α_j = 2^j·a_j(½, ¼; (√5 − 1)/2) and β_j = 2^j·a_j(½, ¼; e^{−2πi/3}) are the coefficients of the note; by Theorem 226 of v213 they are the coefficients a_j, b_j of the proved expansions g₁(τ) ~ (2/√5)^{1/2}·e^{A₀/τ}·Σ α_jτ^j and g_i(τ) ~ (2/√3)^{1/2}·e^{A₁/τ}·Σ β_jτ^j, with A₀ = π²/20, A₁ = iV/2, V = Cl₂(π/3) = 1.0149416. Φ₁(u) = −u²/2 + Li₂(e^{iu})/2 and Φ_i(u) = −u²/2 + Li₂(i·e^{iu})/2 are the potentials of the integral of Lemma P184 of v189. For a series Σ_{j≥0} c_jτ^j its Borel transform is 𝔅(σ) = Σ_{j≥1} c_j·σ^{j−1}/Γ(j).

---

## 0. Summary

1. **What was known (v48 §5, v50 §4; verified there).** The coefficients grow like Γ(j)·|S|^{−j} with S = −2π²/5 at q = 1 and S = i·Cl₂ at q = −1, and satisfy c_j ≈ (±1/(2πi))·Σ_k c_k′·Γ(j − k)/S^{j−k} with the coefficients c_k′ of a partner saddle, with the constants 1/π and 1/(2π) (to 10⁻¹⁴, 70 and 46 terms). At q = 1 the partner series was found to be the series at −w (v50 §4).
2. **Observation M86 (verified to 4·10⁻²⁰ and 9·10⁻²⁰ at j = 60; §1).** By Corollary 76 of v213 the partner coefficients are (−1)^k times the coefficients themselves, at both points. So the relation is one of each series with itself:

       β_j ≈ (1/(2π))·Σ_{k≥0} (−1)^k·β_k·Γ(j − k)/(iV)^{j−k},        α_j ≈ (1/π)·Σ_{k≥0} (−1)^k·α_k·Γ(j − k)/(−2π²/5)^{j−k}.

   In particular |β_j| ~ Γ(j)·V^{−j}/(2π): the rate is V = Cl₂(π/3), with no sign of a nearer singularity.
3. **Lemma P255 (proved; §2).** The saddles of Φ₁ and Φ_i on all sheets of the dilogarithm and their values: A₀ + 2π²ℤ and 9π²/20 + 2π²ℤ at q = 1; A₁ + π²ℤ and Ā₁ + π²ℤ at q = −1. The nearest other value is at the distance 2π²/5, resp. V. These are the numbers S above.
4. **A singularity that cancels (verified; §3).** If the Bernoulli terms of the recipe are dropped (the dilogarithm and the factor (1 − x)^{−1/2} alone), the coefficients grow at the rate |A| (V/2 = 0.5075 at q = −1, π²/20 = 0.4935 at q = 1), not V or 2π²/5. The point responsible is the branch point of the dilogarithm, the end m = 0 of the sum. So the two factors into which every proof so far splits the integrand are each singular at a distance where their product is not.
5. **The rate is not proved (§4).** Proved remain |β_j| ≤ K·j!·0.28^{−j} (v212) and |α_j| ≤ K·j!·0.26^{−j} (v210). The method of v210 to v212 cannot pass the distance of the branch point (0.653 and 0.329 in that picture). No argument from the proved expansions in the sector can show a singularity either (§4).
6. **A route through the literature (§5; literature, not read in full).** Fantini and Wheeler (arXiv:2410.20973, 2024) prove Borel–Laplace summability for formal Gaussian integrals of Faddeev's dilogarithm to a power B times a Gaussian with coefficient A, for positive integers A ≠ B; the figure-eight knot is (A, B) = (1, 2). In the form of Lemma P184 the series at q = 1 has the saddle equation of the pair (2, 1). The series at q = −1 is not of their form as stated. What their theorem gives for the rates has to be read from the paper.

---

## 1. The large orders

**The data.** The script computes α_j and β_j exactly to the order 60 (4 and 8 seconds) by the recipe (S) in the form e^{S(√h·x, h)} = Σ_n h^{n/2}·E_n(x), n·E_n = Σ_{k=1}^n k·P_k·E_{n−k}, with polynomials in x over the field ℚ[y]/(y² + y ∓ 1); the moments are ⟨x^{2m}⟩ = (2m − 1)!!/D^m with D² = ¼ ± 1 rational. They agree with `formal.py` of v45 for j ≤ 10, and the parity of Corollary 76 of v213 holds for j ≤ 60.

**Observation M86 (verified at the orders j ≤ 60).** Let c_j = β_j, S = iV, κ = 1/(2π), or c_j = α_j, S = −2π²/5, κ = 1/π. Then, as j → ∞, for every fixed K,

    c_j = κ·Σ_{k<K} (−1)^k·c_k·Γ(j − k)/S^{j−k}·(1 + O(j^{−K})).

*Evidence* (part B). Let κ(j, K) = c_j/Σ_{k<K} (−1)^k c_k Γ(j − k)S^{k−j}. At q = −1 it is real and positive to the precision of the computation, and

| j | K = 1 | K = 2 | K = 4 | K = 8 | K = j/2 |
|---|---|---|---|---|---|
| 20 | 0.15805555 | 0.15921493 | 0.15915621 | 0.15915497 | 0.1591549566978 |
| 40 | 0.15860488 | 0.15916955 | 0.15915501 | 0.15915494 | 0.15915494309190449 |
| 60 | 0.15878814 | 0.15916138 | 0.15915496 | 0.15915494 | 0.159154943091895335776 |

against 1/(2π) = 0.159154943091895335769: the relative difference at j = 60 is 4.5·10⁻²⁰, of the size 2^{−j} that the smallest term of the sum over k allows. At q = 1: 0.31714957, 0.31834033, 0.31830994, 0.31830989, 0.318309886183790671566 at j = 60, against 1/π = 0.318309886183790671538 (relative 9·10⁻²⁰).

*What is new against v48.* There the partner coefficients c_k′ were computed from a second saddle. Corollary 76 of v213 (proved) says that they are (−1)^k·c_k: at q = −1 the partner is the complex conjugate series, at q = 1 the Galois conjugate, and both are the series at −τ. The constant and its sign are now fixed: κ is exactly 1/(2π), resp. 1/π, as far as 20 digits show.

*In the Borel plane (interpretation; a formal computation).* Σ_{j>k} Γ(j − k)/Γ(j)·x^{j−1} = −(x − 1)^{k−1}·log(1 − x)/Γ(k) + (a polynomial), so the relation says that near σ = S

    𝔅(σ) = κ·[1/(S − σ) + 𝔅(S − σ)·log(1 − σ/S)] + (a function analytic at S):

the singular part of the Borel transform at its nearest singularity is the Borel transform itself, reflected at S/2. In the language of resurgence the Stokes constant is i at q = −1 and 2i at q = 1 (κ = 𝒮/(2πi)), and the series that appears is S(−τ).

*What the data do not show.* A singularity at a distance r < |S| would add a term of the relative size (|S|/r)^j; none is seen to 10⁻²⁰. The further values of Lemma P255 (distance π² and more at q = −1, 8π²/5 and more at q = 1) are too far to be seen at j = 60.

---

## 2. The saddles on all sheets

Write w = e^{iu}, γ = 0 at q = 1 and w = i·e^{iu}, γ = π/2 at q = −1, so that log w = i(u + γ). All branches of the dilogarithm are Li₂(w) + 2πia·log w + 4π²b with integers a, b (**classical**: the monodromy around 1 is Li₂ ↦ Li₂ − 2πi·log w, around 0 it is log w ↦ log w + 2πi). So the branches of the potential, as functions of u, are

    Φ^{(a,b)}(u) = −u²/2 + Li₂(w)/2 − πa·(u + γ) + 2π²b,        (d/du)Φ^{(a,b)} = −u − (i/2)·Log(1 − w) − πa,

with the principal Li₂ and Log for w ∉ [1, ∞).

**Lemma P255 (the saddles on all sheets; proved).** (a) q = 1. For every (a, b) the function Φ₁^{(a,b)} has exactly one saddle with w ∉ [1, ∞): for even a at u = −πa + i·log φ, w = 1/φ, with the value A₀ + π²a²/2 + 2π²b; for odd a at u = −πa − i·log φ, w = −φ, with the value −A₀ + π²a²/2 + 2π²b. The set of the values is (A₀ + 2π²ℤ) ∪ (9π²/20 + 2π²ℤ).

(b) q = −1. For even a the saddle is at u = −πa − π/6, w = e^{iπ/3}, with the value A₁ + π²·a(a − 1)/2 + 2π²b; for odd a at u = −πa + π/6, w = e^{−iπ/3}, with the value Ā₁ + π²·a(a − 1)/2 + 2π²b. The set of the values is (A₁ + π²ℤ) ∪ (Ā₁ + π²ℤ).

(c) The smallest non-zero distance of a value from A₀ is 2π²/5 = 3.9478 (the value 9π²/20, for a = ±1, b = 0 among others); from A₁ it is V (the value Ā₁ = A₁ − iV, for a = 1, b = 0 among others). The next distances are 8π²/5 and π².

*Proof.* A saddle has u = −πa − (i/2)·Log(1 − w), so e^{iu} = (−1)^a·(1 − w)^{1/2} with the principal root. (a) w = (−1)^a(1 − w)^{1/2} gives w² = 1 − w; for even a the root is positive, w = 1/φ (and (1 − w)^{1/2} = 1/φ); for odd a it is negative, w = −φ (and (1 + φ)^{1/2} = φ). With Li₂(1/φ) = π²/10 − log²φ and Li₂(−φ) = −π²/10 − log²φ (**classical**): for even a, −u²/2 = −π²a²/2 + iπa·log φ + log²φ/2 and −πau = π²a² − iπa·log φ, so the value is π²/20 + π²a²/2 + 2π²b; a² ≡ 0 mod 4. For odd a, −u²/2 = −π²a²/2 − iπa·log φ + log²φ/2 and −πau = π²a² + iπa·log φ, so the value is −π²/20 + π²a²/2 + 2π²b; a² ≡ 1 mod 8, so π²a²/2 ∈ π²/2 + 4π²ℤ.

(b) w = i(−1)^a(1 − w)^{1/2} gives w² = −(1 − w), w = e^{±iπ/3}. For w = e^{iπ/3}: (1 − w)^{1/2} = e^{−iπ/6} and i·e^{−iπ/6} = w, so a is even, and u = −πa − π/6. For w = e^{−iπ/3}: i·e^{iπ/6} = −w, so a is odd, and u = −πa + π/6. With Li₂(e^{±iπ/3}) = π²/36 ± iV: for even a, −u²/2 = −π²a²/2 − π²a/6 − π²/72 and −πa(u + π/2) = π²a² − π²a/3, so the value is iV/2 + π²(a² − a)/2 + 2π²b. For odd a, −u²/2 = −π²a²/2 + π²a/6 − π²/72 and −πa(u + π/2) = π²a² − 2π²a/3, so the value is −iV/2 + π²(a² − a)/2 + 2π²b. The numbers a(a − 1)/2 + 2b run through all integers in both cases.

(c) From (a): the differences are 2π²k and 2π²/5 + 2π²k. From (b): π²k and −iV + π²k. ∎

*Check* (part C): the saddle equation and the values for −3 ≤ a ≤ 3 at 30 digits.

**Remark.** This is the identification of v48 §5 (there in the variable x of the sum, with the values −4π²/15 + π²(1 − 4j)), now also at q = −1 and as a statement about all sheets. The lemma lists candidates: it does not say that a value is a singularity of the Borel transform, nor with which constant. For the constants v48 counts two sheets at q = 1; I have no count that explains 1 at q = −1 and 2 at q = 1 from the lemma alone (the same value occurs for infinitely many (a, b)).

---

## 3. A singularity that cancels

**Test (part D).** The recursion of §1 with the Bernoulli terms dropped, that is with S(t, h) = (1/h)·Σ_{m≥3} φ_m t^m/m! + Σ_{m≥1} ℓ_m t^m/m! (the dilogarithm and the factor e^{−Bμ}(1 − x)^{−1/2} of the summand, without −h/24 and the terms with B_{2k}), to the order 40. With c_j the coefficient of τ^j:

| | (j − 1)·\|c_{j−1}/c_j\| at j = 20 | 30 | 40 | \|A\| |
|---|---|---|---|---|
| q = −1 | 0.508725 | 0.508336 | 0.508127 | V/2 = 0.507471 |
| q = 1 | 0.494704 | 0.494323 | 0.494119 | π²/20 = 0.493480 |

The differences from |A| are 0.026/j in both rows. So these coefficients grow like Γ(j)·|A|^{−j}, twice, resp. eight times, as fast per order as the true ones.

**Reading (interpretation).** In the picture of the sum the potential Ψ(μ) of v213 §2 has its only finite branch point at μ = 0 (x = 1), the end m = 0 of the sum, with Ψ(0) = 0; the saddle value is 2A (in h = 2τ). An integral ∫ e^{Ψ/h}·(amplitude independent of h) has a Borel singularity at the difference, |A| in the variable τ. The Bernoulli series, the other factor, is the expansion of the product (xQ; Q)_∞ and is singular in its own Borel variable at distances that tend to 0 as x → 1 (Lemma P238 of v210: the points ±πn(2πk − u)). The product is the summand itself, an entire function of m, and has neither singularity.

In the picture of the integral of Lemma P184 the same happens at u = −π/2 (w = 1): |A₁ − Φ_i(−π/2)| = |iV/2 + π²/24| = 0.653 (v212) and |A₀ − Φ₁(0)| = π²/30 = 0.329 (v210, part C2).

---

## 4. What a proof of the rate needs, and what was tried

The rate V for the β_j means: the Borel transform 𝔅 of Σ β_jτ^j is analytic in |σ| < V and has a singularity on |σ| = V. Proved is the analyticity in |σ| ≤ 0.28 (Lemma P250 of v212).

| what was tried | test and outcome | what it means |
|---|---|---|
| extend the method of v210 to v212 (local coordinate 𝗌 with 𝗌²/2 = A − Φ, the product through Lemma P238) to larger discs | the region where the coordinate exists ends at the branch point w = 1, at the distance 0.653; §3 shows by computation that the split itself has a singularity there (in the other picture at 0.5075) | this method cannot give more than 0.653; the product has to be treated as one function near w = 1 |
| show a singularity on \|σ\| = V from the proved expansions | no computation made: the singularity is at σ = iV, the direction arg τ = π/2, the boundary of the half-plane where g_i lives; in the sector \|arg τ\| ≤ arctan √15 the term it would switch on has the relative size e^{−0.97·V/\|τ\|}, far below the proved remainders (of the order e^{−0.157·Re(1/τ)} in v212) | no contradiction can be drawn from Theorems 197 to 225 if the radius were larger |
| count sheets to get the constants 1/(2π), 1/π from Lemma P255 | the nearest value is taken on infinitely many sheets | the lemma gives the places, not the constants |
| the relation of §1 as a starting point | it is verified, not proved; a proof of it would give the rate at once | the statement to aim at is the one of Observation M86 |

So a proof needs the continuation of the Borel transform across the branch point, that is the exact structure of the integrand there (poles of 1/(w; Q)_∞ on one side, the product formula on the other), and the identification of the function on the other sheet. For integrals of this kind that is the content of §5.

---

## 5. A route through the literature

**The paper (literature; from a machine-made summary of the arXiv text, not read in full, no statement checked against the text).** V. Fantini and C. Wheeler, "Summability for state integrals of hyperbolic knots", arXiv:2410.20973 (2024). As summarised: for data (A, B) of positive integers with A ≠ B and a critical point of the potential V(z) = B·Li₂(e^{2πiz})/(2πi)² + (A/2)z(z + 1) + mz + B/24 (critical points: the roots of (−x)^A = (1 − x)^B), the formal Gaussian integral of (a series for Faddeev's dilogarithm)^B times the Gaussian is Borel–Laplace summable away from countably many Stokes rays, in the directions given by the differences of critical values (which are defined up to integers), and the sum is a combination of state integrals with coefficients in ℤ[q^{±1}]. The pair (1, 2) is the figure-eight knot, (2, 3) is 5₂; for these two the paper proves the conjectures of Garoufalidis, Gu and Mariño on resurgence. The Borel transform of Faddeev's dilogarithm itself is in Garoufalidis and Kashaev, arXiv:2008.12465; the peacock patterns of Stokes constants in Garoufalidis, Gu and Mariño, arXiv:2007.10190 and arXiv:2012.00062.

**The dictionary (derivation; checked only at the level of the saddle equations).**
- q = 1, in the form of Lemma P184: the exponent is (1/(2τ))·(Li₂(w) − u²), one dilogarithm and a Gaussian, with the saddle equation w² = 1 − w. This is (−x)^A = (1 − x)^B for (A, B) = (2, 1). The shifts of the critical values by integers correspond to the shifts by 2π² of Lemma P255 (a). So the series Σ α_jτ^j looks like a member of their family, with two state integrals (their number is max(A, B) = 2), which fits Proposition K′ of v49.
- q = −1: the saddle equation is w² = −(1 − w), not of the form (−x)^A = (1 − x)^B with A = 2, B = 1. In the picture of the sum it is (1 − X)² = −X, the equation of the pair (1, 2), with the same solutions e^{±iπ/3} as the figure-eight knot; this fits V = Cl₂(π/3) and the field ℚ(√−3). But the integrand is not literally theirs: it is the expansion at the root of unity −1 of the nome, where (q²; q²)_m = (q; q)_m(−q; q)_m carries a sign. Their theorem as summarised is for q → 1.

**What would follow, and what has to be read.** Summability gives the directions of the singularities; the rate needs their positions (that the first one on the ray is the critical value) and that the constant there is not 0. Whether the paper states this for general (A, B), and whether its normalisation covers (2, 1) with our Gaussian, I have not seen. If it does, the rate 2π²/5 of the α_j, the statement that g₁ is a Borel sum, and a cut of M at the smallest term would be "proved, given" that theorem. The case q = −1 would need its analogue at a root of unity.

---

## 6. Numerics

| quantity | value | where |
|---|---|---|
| exact α_j, β_j, j ≤ 60 | 4 s, 8 s | part A |
| agreement with `formal.py` of v45, j ≤ 10; parity for j ≤ 60 | yes | part A |
| κ(60, 30) at q = −1 | 0.159154943091895335776; 1/(2π) to 4.5·10⁻²⁰ | part B |
| κ(60, 30) at q = 1 | 0.318309886183790671566; 1/π to 8.9·10⁻²⁰ | part B |
| κ(60) − κ(59) | 2.2·10⁻²⁰, 8.7·10⁻²⁰ | part B |
| saddles for −3 ≤ a ≤ 3, both points | equation and value to 10⁻³⁰ | part C |
| rate without the Bernoulli terms, j = 40 | 0.508127 (V/2 = 0.507471), 0.494119 (π²/20 = 0.493480) | part D |

---

## 7. Open

1. The rate V of the β_j and the rate 2π²/5 of the α_j; Observation M86 as a theorem. First step: read arXiv:2410.20973 in full and decide whether its summability theorem contains the series at q = 1 (the pair (2, 1)), with which normalisation, and what it says about the positions of the singularities.
2. The analogue at q = −1 (a root of unity of the nome), by their method or from Proposition K of v48.
3. With either: cuts of the two series at their smallest terms (the clause on optimal truncation in Conjecture 1), and the convergence of the Bessel series for fixed n (v49).
4. For the second instance: Lemma P255 (the sign and parity bookkeeping); that the recursion of part A is the recipe (S); the reading of §3.

---

## Scripts

`psi_star/v214/large_orders.py` with `run_log.txt` (order 60; 4 checks, 10 seconds; python-flint, mpmath; imports `../v45/formal.py`); `psi_star/v214/README.md`.
