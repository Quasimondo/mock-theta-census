# Mock theta search: addendum v214 (the odd-even partitions: the large orders of the coefficients α_j, β_j; with v213 the large-order relation of v48 becomes a relation of each series with itself, verified to 20 digits at the order 60; the saddles on all sheets; a singularity of the split integrand that cancels in the product; the rate Cl₂ of the β_j is not proved; the summability theorem of Fantini and Wheeler as a route, with a numerical test: the state integral J₀ is its series in the cut plane, and jumps by 2i times the partner series)

Session of 11 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v213.md`. Task: record the growth of the coefficients β_j at q = −1 and try to prove that its rate is Cl₂(π/3).

**Independent check** (Claude Opus, 14 Dec 2026, `psi_star/v214/check_v214.py`, own code: the recipe (S) in ball arithmetic (python-flint acb_poly, 600 bits, with t = √h·x as in §1), checked against my exact recipe (R) for j ≤ 26; nothing from `large_orders.py`, `state_integral.py` or `formal.py`; 22 seconds). The proof of **Lemma P255** was read (the sign and parity bookkeeping of §7 item 4: the values for even and odd a, a² mod 4 and mod 8, a(a − 1)/2 + 2b); no gap. Tested: α_j, β_j for j ≤ 60 (relative radii below 10⁻⁷⁹), containing the exact values for j ≤ 26; the parity of Corollary 76 of v213 for j ≤ 60; **Observation M86**: κ(60, 30) = 1/(2π) to 4.5·10⁻²⁰ at q = −1 and 1/π to 8.9·10⁻²⁰ at q = 1, and the row j = 20 of the table; **Lemma P255**: the saddle equation and the value for −3 ≤ a ≤ 3, |b| ≤ 1 at both points, and the nearest distances 2π²/5 and V; **§3**: without the Bernoulli terms (j − 1)|c_{j−1}/c_j| = 0.508725, 0.508336, 0.508127 at q = −1 and 0.494704, 0.494323, 0.494119 at q = 1 for j = 20, 30, 40, as in the table. Not repeated: the test with the state integrals J₀, J₂ in §5 (evidence, not a proof step). The reading of the Fantini–Wheeler paper was not checked against the paper.

Labels: **proved** (a complete argument is written here), **verified** (numerical or exact computation at finitely many orders), **derivation**, **interpretation**, **literature** (one preprint, read in full, described in my words).

Notation. As in v213: α_j = 2^j·a_j(½, ¼; (√5 − 1)/2) and β_j = 2^j·a_j(½, ¼; e^{−2πi/3}) are the coefficients of the note; by Theorem 226 of v213 they are the coefficients a_j, b_j of the proved expansions g₁(τ) ~ (2/√5)^{1/2}·e^{A₀/τ}·Σ α_jτ^j and g_i(τ) ~ (2/√3)^{1/2}·e^{A₁/τ}·Σ β_jτ^j, with A₀ = π²/20, A₁ = iV/2, V = Cl₂(π/3) = 1.0149416. Φ₁(u) = −u²/2 + Li₂(e^{iu})/2 and Φ_i(u) = −u²/2 + Li₂(i·e^{iu})/2 are the potentials of the integral of Lemma P184 of v189. For a series Σ_{j≥0} c_jτ^j its Borel transform is 𝔅(σ) = Σ_{j≥1} c_j·σ^{j−1}/Γ(j).

---

## 0. Summary

1. **What was known (v48 §5, v50 §4; verified there).** The coefficients grow like Γ(j)·|S|^{−j} with S = −2π²/5 at q = 1 and S = i·Cl₂ at q = −1, and satisfy c_j ≈ (±1/(2πi))·Σ_k c_k′·Γ(j − k)/S^{j−k} with the coefficients c_k′ of a partner saddle, with the constants 1/π and 1/(2π) (to 10⁻¹⁴, 70 and 46 terms). At q = 1 the partner series was found to be the series at −w (v50 §4).
2. **Observation M86 (verified to 4·10⁻²⁰ and 9·10⁻²⁰ at j = 60; §1; its half at q = 1 proved in v291, Theorem 340 (4)).** By Corollary 76 of v213 the partner coefficients are (−1)^k times the coefficients themselves, at both points. So the relation is one of each series with itself:

       β_j ≈ (1/(2π))·Σ_{k≥0} (−1)^k·β_k·Γ(j − k)/(iV)^{j−k},        α_j ≈ (1/π)·Σ_{k≥0} (−1)^k·α_k·Γ(j − k)/(−2π²/5)^{j−k}.

   In particular |β_j| ~ Γ(j)·V^{−j}/(2π): the rate is V = Cl₂(π/3), with no sign of a nearer singularity.
3. **Lemma P255 (proved; §2).** The saddles of Φ₁ and Φ_i on all sheets of the dilogarithm and their values: A₀ + 2π²ℤ and 9π²/20 + 2π²ℤ at q = 1; A₁ + π²ℤ and Ā₁ + π²ℤ at q = −1. The nearest other value is at the distance 2π²/5, resp. V. These are the numbers S above.
4. **A singularity that cancels (verified; §3).** If the Bernoulli terms of the recipe are dropped (the dilogarithm and the factor (1 − x)^{−1/2} alone), the coefficients grow at the rate |A| (V/2 = 0.5075 at q = −1, π²/20 = 0.4935 at q = 1), not V or 2π²/5. The point responsible is the branch point of the dilogarithm, the end m = 0 of the sum. So the two factors into which every proof so far splits the integrand are each singular at a distance where their product is not.
5. **The rate is not proved (§4).** Proved remain |β_j| ≤ K·j!·0.28^{−j} (v212; 0.385^{−j} in v218, Lemma P271; 0.48^{−j} in v222, Theorem 235) and |α_j| ≤ K·j!·0.26^{−j} (v210). The method of v210 to v212 cannot pass the distance of the branch point (0.653 and 0.329 in that picture). No argument from the proved expansions in the sector can show a singularity either (§4).
6. **The paper of Fantini and Wheeler (§5; literature, read in full).** arXiv:2410.20973 proves Borel–Laplace summability for formal Gaussian integrals of Faddeev's dilogarithm to a power B times a Gaussian with coefficient A, for positive integers A ≠ B, and identifies the sum with a combination of state integrals; the figure-eight knot is (A, B) = (1, 2). Both of our series belong to the pair (2, 1), but with half-integers where the paper has integers (a factor e(jz) with j = −½; at q = −1 also the sheet label m ∈ ½ + ℤ), so neither is covered as stated. And the theorem gives directions of singularities, not their positions: the rates would need the jump computation of the paper's examples, for which Propositions K and K′ (v48, v49) are the inputs. A plan with five steps; nothing of it is done. A numerical test agrees with what the theorem would give: the state integral J₀ of v43 matches its series through Re w < 0, and beyond the negative real axis differs from it by 2i times the partner series (to 10⁻⁶), the constant 1/π of item 2 seen in the integral.

---

## 1. The large orders

**The data.** The script computes α_j and β_j exactly to the order 60 (4 and 8 seconds) by the recipe (S) in the form e^{S(√h·x, h)} = Σ_n h^{n/2}·E_n(x), n·E_n = Σ_{k=1}^n k·P_k·E_{n−k}, with polynomials in x over the field ℚ[y]/(y² + y ∓ 1); the moments are ⟨x^{2m}⟩ = (2m − 1)!!/D^m with D² = ¼ ± 1 rational. They agree with `formal.py` of v45 for j ≤ 10, and the parity of Corollary 76 of v213 holds for j ≤ 60.

**Observation M86 (verified at the orders j ≤ 60; the case c_j = α_j, at q = 1, is now a theorem: Theorem 340 (4) of `docs/addendum-v291.md`, checked 28 Dec 2026; the case c_j = β_j, at q = −1, is still an observation).** Let c_j = β_j, S = iV, κ = 1/(2π), or c_j = α_j, S = −2π²/5, κ = 1/π. Then, as j → ∞, for every fixed K,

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

## 5. The paper of Fantini and Wheeler, read against the two series

**The paper (literature; read in full: arXiv:2410.20973v1, 44 pages, a preprint of October 2024; described in my words).** V. Fantini and C. Wheeler, "Summability for state integrals of hyperbolic knots".

- *The family.* Positive integers A ≠ B. The potential is V(z, m) = B·Li₂(e(z))/(2πi)² + B/24 + (A/2)·z(z + 1) + mz, e(z) = e^{2πiz}, on a Riemann surface of pairs (z, m) with m ∈ ℤ, glued by (z, m + A) ∼ (z + 1, m) and by m ↦ m + B across the cuts below the integers; V is defined modulo ℤ. The critical points correspond to the roots of (−x)^A = (1 − x)^B, x = e(z). The series Φ_Ξ(ħ) is the formal Gaussian integral, at a critical point, of Ψ(z, ħ)^B times a Gaussian, where Ψ is the normalised expansion of 1/(e(z); e^ħ)_∞ (its terms are the B_k·Li_{2−k}(e(z))·ħ^{k−1} of our recipes); there are variants Φ_{Ξ,j} with an extra factor e(jz), j ∈ ℤ.
- *State integrals.* I_{m,ℓ}(τ): the same integrand with Faddeev's function in the place of Ψ, ħ = −2πi/τ; analytic for τ ∈ ℂ∖ℝ_{≤0}.
- *Their Theorem 3.4.* For a closed interval of directions without Stokes rays there is a combination of the q^n·I_{m,ℓ} with integer coefficients, found by an algorithm that follows the steepest descent curve of V and replaces its pieces by contours of state integrals, which has the series as its expansion with remainders at most C·ε^{−K}·K!·|τ|^{−K}, uniformly in a sector of opening larger than π.
- *Their Theorem 1.4* (from 3.4 by Nevanlinna's theorem). Φ_Ξ is Borel–Laplace summable in every direction that is not a Stokes ray; the Stokes rays are among the directions of the differences of the critical values (with all their lifts by integers); away from them the sum is that combination of state integrals.
- *What is not in Theorem 1.4.* The positions of the singularities on the rays and the constants. These are obtained in two examples, (1, 2) (the figure-eight knot) and (4, 1): the first constants by running the algorithm on both sides of a ray, with plotted curves; all of them from the formulas that write state integrals as bilinear combinations of series in q and q̃ (their §4.1.8).

**The dictionary (derivation; checked by hand at the saddle points).** ħ = −2τ. Their q̃ is our Q = e^{−2τ}; their q = e(τ_FW) is e^{−2π²/τ}, the square of the dual nome p of v48; arg τ_FW = π/2 − arg τ. Put ũ = 2π(z + (1 + m)/2). Then the integrand of Lemma P184 of v189, in the form of the remark after it, is their integrand for

    (A, B) = (2, 1),        c = e^{−iπ(1+m)},        j = −½,

up to factors that do not depend on z (e^{π²/(12τ)} from their normalisation of Ψ, e^{−π²(1+m)²/(2τ)} from the square, and e^{τ/24}). The sign of the term with m is the one of their equation (10) and of V; their equation (8) has the other sign.

- *q = 1* (c = 1): m is odd. The saddle of g₁ is (z₀, m₀) = (i·log φ/(2π), −1), x₀ = 1/φ; the second critical point x = −φ lies on the sheets with even m. With A = π²/12 − 2π²·V the critical values are V = 1/60 and V = −11/60 modulo ℤ, which is Lemma P255 (a). All of them are real: the only Stokes directions are arg τ_FW = ±π/2, that is arg τ = 0 and π, and all singularities of the Borel transform would lie on the real axis.
- *q = −1* (c = i): m ∈ ½ + ℤ. The saddle of g_i is (z₀, m₀) = (−5/6, ½), x₀ = e^{iπ/3}; the other critical point x = e^{−iπ/3} is at m = −½ (there c = −i: it is the principal saddle of g_{−i}), on a sheet joined to the first through a cut. The saddle equation is −x² = 1 − x. V is then defined modulo ½ℤ, which is the π² of Lemma P255 (b). The Stokes directions are those of iV + π²k: a pattern of rays that accumulate at the real axis of τ, the first one at arg τ = π/2.

So both series belong to the pair (2, 1), with two parameters at half-integers where the paper has integers: j = −½ for both, and m ∈ ½ + ℤ at q = −1. Neither is covered by the theorems as stated. In the proofs j enters through an entire factor that does not depend on ħ, and m through the relations under z ↦ z + 1 (their (14)), where half-integers give signs and half-integral powers of q. I see no other place where the integrality is used; this is my reading of a proof that is short in places, not a statement of the paper.

**What would follow, and what it needs (not proved).**

1. *Summability.* For q = 1: Σ α_jτ^j is Borel–Laplace summable in every direction except arg τ = 0, π; the Borel transform is analytic off the real axis; for 0 < arg τ < π the sum is a combination of the two state integrals of Proposition K′ of v49, presumably J₀ alone (v49 §3 found J₀ ~ c₀·e^{π²/(20w)}·S(w) numerically, and for the figure-eight knot the paper finds a single state integral at one of the two critical points), analytic in the plane cut along the negative imaginary axis.
2. *The rate.* By the proof of Proposition K′, J₀ = E₀·G(1; q) − O₀·G(−1; q). For real τ > 0 the series E₀, G(±1; q) are real and O₀ is i times a real series, so Im J₀ = −(O₀/i)·G(−1; q), of the exact order e^{−31π²/(20τ)} if J₂ is as in v49 §3. If J₀ is the sum from above, this is half the jump across the positive real axis: a singularity at +8π²/5 and none before it, as observed in v49 §4. The jump across the negative axis, at −2π²/5, needs the same formulas on the other side (Re τ_FW < 0, their integrals I⁻), that is Proposition J of v43 continued to |q| > 1. From the two jumps the radius of convergence 2π²/5 and the constant 1/π of Observation M86 would follow, by an argument that the support of the jump is the set of singularities (to be written).
3. *q = −1.* The same with Proposition K of v48; the first ray is arg τ = π/2, on the boundary of the half-plane of g_i, so the jump has to be computed for the state integrals, which are analytic across it.

**A test of item 1 and of the constant (verified; `state_integral.py`).** The state integrals J₀, J₂ of Proposition J (v43) are analytic for −3π/2 < arg w < π/2 (the cut of Faddeev's function is the positive imaginary axis of w; q = e^{−w}). If the variant of the theorem holds, each is the Borel sum of its series from the directions −π < ϑ < 0, in that whole region. The script computes them on |w| = 0.2 in 18 directions from arg w = 1.0 down to −4.3, through Re w < 0, by the trapezoidal rule in double precision on up to 52 lines per point (accepted if at least three lines agree to 10⁻⁹; they agree to 10⁻¹¹), and compares with T₀ = c₀e^{A₀/w}·Σ_{j<20} α_jw^j and T₂ = c₀e^{−A₀/w}·Σ_{j<20} α_j(−w)^j, cut at the smallest term 4.7·10⁻¹⁰. With S = 2π²/5:

| arg w | \|J₀/T₀ − 1\| | 2·e^{S·cos(arg w)/\|w\|} | \|J₂/T₂ − 1\| | 2·e^{−S·cos(arg w)/\|w\|} |
|---|---|---|---|---|
| 1.0 | 2.7·10⁻¹⁰ | | 4.61·10⁻⁵ | 4.7·10⁻⁵ |
| 0.5 | 2.5·10⁻¹⁰ | | 5.80·10⁻⁸ | 6.0·10⁻⁸ |
| −0.5 | 2.5·10⁻¹⁰ | | 8.3·10⁻¹⁰ | |
| −1.3 | 3.0·10⁻¹⁰ | | 3.9·10⁻¹⁰ | |
| −2.3 | 5.5·10⁻¹⁰ | 3.9·10⁻⁶ | 2.6·10⁻¹⁰ | |
| −π | 2.62·10⁻⁹ | 5.4·10⁻⁹ | 2.4·10⁻¹⁰ | |
| −3.6 | 3.94·10⁻⁸ | 4.1·10⁻⁸ | 2.5·10⁻¹⁰ | |
| −3.9 | 1.18·10⁻⁶ | 1.2·10⁻⁶ | 2.6·10⁻¹⁰ | |
| −4.1 | 2.33·10⁻⁵ | 2.4·10⁻⁵ | 2.7·10⁻¹⁰ | |
| −4.3 | 7.27·10⁻⁴ | 7.3·10⁻⁴ | 2.9·10⁻¹⁰ | |

- J₀ equals its truncated series to the size of the smallest term from arg w = 1.0 to −2.3, far into Re w < 0, where e^{A₀/w} is exponentially small; J₂ does from −0.25 to −4.3.
- Beyond the negative real axis, the ray of the singularity −2π²/5, J₀ − T₀ is the partner term: (J₀ − T₀)/(c₀·e^{(A₀+S)/w}·Σ α_j(−w)^j) = 1.00002i at arg w = −π (half, on the ray), 1.517i, 1.957i, 1.99962i, 2.00003i, 2.00000i at −3.3, −3.6, −3.9, −4.1, −4.3 (the last to 10⁻⁶). For J₂ and the ray arg w = 0 of its singularity +2π²/5: (J₂ − T₂)/(c₀·e^{−(A₀+S)/w}·Σ α_jw^j) = −1.731i, −1.973i, −2.00002i at arg w = 0.25, 0.5, 1.0.
- So the jump of J₀ across the ray is 2i times the series at −w, which is the constant κ = 2i/(2πi) = 1/π of Observation M86, found here from the integral and there from the coefficients.

What the test does not do: Proposition J is proved for Re w > 0 only, so for Re w < 0 the quadrature is checked by the agreement of the lines alone; one radius; double precision; the direction arg w = 0.8 for J₂ had too few lines. It is evidence that the two state integrals are the Borel sums in the cut plane, as the paper's theorem would give, not a proof.

Needed: (a) Theorem 3.4 for j = −½ and m ∈ ½ + ℤ, by an argument that the proof applies, or from the authors; (b) the identification of the integrals J_k of Proposition J (v43) with their I_{m,ℓ}; (c) the algorithm in one direction on each side; (d) the bilinear formulas in the other half-plane; (e) the step from jumps to singularities. None of this is done here. **The rates are not "proved, given the paper" today.** What the reading gives is that the question is of a kind that has just been solved for the figure-eight knot, by a method whose inputs (state integrals with bilinear formulas) exist in the repository since v43, v48 and v49.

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
| \|J₀/T₀ − 1\| on \|w\| = 0.2, arg w from 1.0 to −2.3 | 2.4·10⁻¹⁰ to 5.5·10⁻¹⁰ (smallest term 4.7·10⁻¹⁰) | `state_integral.py`, part A |
| (J₀ − T₀)/(partner term) at arg w = −4.3; (J₂ − T₂)/(partner term) at arg w = 1.0 | 2.00000i; −2.00002i | `state_integral.py`, part B |

---

## 7. Open

1. *(q = 1 half resolved unconditionally in `docs/addendum-v291.md`, 27 Dec 2026, Gemini Neon; checked by Claude Opus 5.5 on 28 Dec 2026, no gap: Lemmas P415–P416, Theorems 340–341, Corollary 160; q = −1 upper bound $R_{\mathrm{conv}}(B_+) \le V$ and Stokes multiplier $+i$ proved in `docs/addendum-v290.md`.)* **The rate $2\pi^2/5$ of $\alpha_j$ and Observation M86 at $q = 1$ are now proved unconditionally** (computer-assisted via 128-bit Arb certification of $5 + 5$ descent patches, executing all five steps `(a)–(e)` of §5 self-containedly without Fantini–Wheeler: exact half-turn involution $\widetilde{J}_0(e^{i\pi}r) = J_2(r)$, Borel summability on every non-real ray, exact all-instanton Stokes jumps across both real half-axes, Cauchy–Borel integral on the maximal doubly-cut plane $\mathbb{C} \setminus ((-\infty, -\frac{2\pi^2}{5}] \cup [\frac{8\pi^2}{5}, \infty))$, exact $R_{\mathrm{conv}}(B_1) = \frac{2\pi^2}{5}$, and Observation M86 for $\alpha_j$ to every fixed order $K$). Still open: the sharp lower bound $R_{\mathrm{conv}}(B_+) \ge V$ and Observation M86 for $\beta_j$ at $q = -1$.
2. The same at q = −1, where the sheet label is a half-integer and the first Stokes ray is the imaginary axis.
3. *(Convergence of the primary Bessel series at $q = 1$ for fixed $n$ proved unconditionally in `docs/addendum-v291.md` Theorem 340 (4), with term ratio $\to -\frac{1}{8}$.)* Open: optimal-truncation cuts of the two series (Conjecture 1) and convergence of the $q = -1$ Bessel series.
4. For the second instance: Lemma P255 (the sign and parity bookkeeping); that the recursion of part A is the recipe (S); the reading of §3.

---

## Scripts

`psi_star/v214/large_orders.py` with `run_log.txt` (order 60; 4 checks, 10 seconds; python-flint, mpmath; imports `../v45/formal.py`); `psi_star/v214/state_integral.py` with `state_integral_log.txt` (4 checks, 45 seconds; numpy; imports `large_orders.py`); `psi_star/v214/README.md`.
