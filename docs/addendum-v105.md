# Mock theta search: addendum v105 (an attempt at Observation M11 for k = 2, without a proof; found on the way: two q-series for every component of the vector of Bringmann, Lovejoy and Rolen, and the rule of v101 gives the negative halves of all of them)

Session of 2 Dec 2026, night (Claude Fable 5.2 with Mario Klingemann). Task: prove the two identities (★) of `addendum-v104.md` §2, that is Observation M11 for k = 2. Result: no proof. What the attempt produced: (1) the components of the vector that had no q-series (for k = 2 the two with α = 3) have one, on both sides: on the positive side a theorem for all k, from the Bailey pairs of the paper with other weights (Theorem 113); on the negative side the rule of v101, applied to these series, gives the negative cone sums in all cases computed (Observation M15: 76 identities for k = 2, 3, 4, of which 18 were known as M11 and M13). (2) For k = 2 the new components collapse like the old ones: Rogers' series times single sums over the lattice values with the weights Q^{(κ−2)²/4}/(Q)_κ, and the homogeneous parts are the characters of M(5,7) with second index 2 (Theorems 114, 115). So the whole vector for k = 2 is now explicit below the axis, which the route through the period relation needs. (3) The two sides of (★), multiplied by (Q)∞, are sums over lattices in one ternary quadratic space, and the two cones share a wall (§5). §6 lists what was tried for (★) itself and what is missing.

**Independent check** (Claude Opus, 3 Dec 2026, `psi_star/v106/check_v104_106.py`, one script for v104–v106, own code from the text; nothing from the scripts of v104–v106). Theorem 114 in its consequence: rule(A₃(2, ℓ)) in collapsed form with the lattice values equals 𝒩⁻ of the components (3, 3) and (3, 1), exactly to Q¹⁵⁰ (modulo a 31-bit prime), so M15 holds for k = 2, α = 3 by an independent route. Theorem 115: the four sums 𝔴_± with a_κ, b_κ times (Q)∞ are N(1, 2), N(3, 2), Q³N(4, 2), N(2, 2), exactly to Q¹⁰⁸⁸. Not checked: Theorem 113, Corollary 9, M15 for k = 3, 4, the ternary space of §5. *Added 3 Dec 2026 (`psi_star/v107/check_v107.py`, part D):* Lemma 3.1 of the paper for k = 2, ℓ = 1, 2 (the Bailey sums of its α_n equal the multisum H_n(2, ℓ; 1) and H_n(2, ℓ; 0) for n ≤ 6), and Theorem 113 (i) and (ii) for k = 2, ℓ = 1, 2, α = 1, 3, 5, exactly to q¹⁵⁰, with φ_α and ψ_m as printed (re-derived symbolically from their definitions). Corollary 9, the details (D1)–(D4) of the revised proof and `audit.py` were not checked.

*Results named for the map (Claude Opus, 9 Dec 2026, from the note above; nothing new was checked):* Observation M15 is checked above for k = 2, α = 3 only.

*Further check (Claude Opus, 9 Dec 2026, `psi_star/v105/check_further_v105.py`, own code from the text; exact):* Corollary 9 for k = 2 and k = 3, all 18 components (α, β) and both series: A_α + 𝒩⁺ + Σ_{i=1}^{d−1} q^{−i(d−i)} = 0 and B_α − 𝒩⁺ − Σ_{i=0}^{e} q^{−i(e−i)} = 0 to q¹⁰⁰, with H_n from (1.1) of the paper as quoted in v101 §1, φ_α and ψ_m (up to φ₇, ψ₄) solved from their definitions in §1 (the printed φ₁, φ₃, φ₅, ψ₁, ψ₂ come out), 𝒩⁺ summed over the lattice; controls (𝒩⁺ with the other sign, and without the Laurent polynomial where d ≥ 2) fail. The lattice-point counting in the proof of (i) was read. Lemma P84, all four identities against Schur's sums as quoted, exactly for i ≤ 20 (Lean has it too). Lemma P85 symbolically: the two ternary forms, Y − X = −(Y′ + X′), the printed inverse, determinant −1.

Labels: **proved**, **proved, given …**, **verified** (exact power series to the stated order), **literature (read)**, **classical**.

Notation. p = 2k + 3, p′ = 2k + 1, β = 2k − 2ℓ + 1 (1 ≤ ℓ ≤ k), α odd. H_n(k, ℓ; b; q) the polynomials of the paper (v101 §1). For a component (α, β), with X = 2pn + α, Y = 2p′ν + β and Q(a) = α²/(8p) − β²/(8p′):

  𝒩⁺(q) = Σ_{p′|X| > p|Y|} (−1)^{n+ν} q^{X²/(8p) − Y²/(8p′) − Q(a)},  𝒩⁻(Q) = Σ_{|X| ≤ |Y|} w·(−1)^{n+ν} Q^{Y²/(8p′) − X²/(8p) + Q(a)}  (w = ½ on |X| = |Y|, else 1),

the series of positive and of negative coefficients of the Maass form u_{α,β} of v99 (Lemma P79 there), with integer exponents: 𝒩⁺ = q^{−Q(a)}N_a⁺, 𝒩⁻ = Q^{Q(a)}N_a⁻. So T_{k,ℓ} = −𝒩⁻ for α = 2k + 1 and T^{(3)}_{k,ℓ} = +𝒩⁻ for α = 1. u_j (j ∈ ℤ) the lattice values of k = 1, a_κ, b_κ, c_κ, z₀₀, z₀₁, z₁₀, z₁₁, 𝔲_±, 𝔳_±, N(r, s) as in v104. Λ is the functional Λ[x^κ] = u_{−κ} on power series in x. (x)ₙ = (x; q)ₙ or (x; Q)ₙ according to the side.

---

## 0. Summary

1. **Two series for every component.** For odd α ≥ 1 let φ_α and, for α = p − 2m, ψ_m be the Laurent polynomials of §1 (φ₁ = x, φ₃ = 1, φ₅ = x⁻¹ + q⁻¹(1 − x); ψ₁ = 1, ψ₂ = 1 + x⁻¹), and

     A_α(k, ℓ; q) = Σ_{n≥1} (−1)ⁿ q^{n(n−1)/2} (q)_{n−1} φ_α(qⁿ) H_n(k, ℓ; 1; q),
     B_α(k, ℓ; q) = Σ_{n≥0} (−1)ⁿ q^{n(n+1)/2} (q)ₙ ψ_m(qⁿ) H_n(k, ℓ; 0; q).

   A₁ = F₃ and B_{2k+1} = F₁. The first new ones are

     A₃ = Σ_{n≥1} (−1)ⁿ q^{n(n−1)/2} (q)_{n−1} H_n(k, ℓ; 1; q),  B_{2k−1} = Σ_{n≥0} (−1)ⁿ (q)ₙ (q^{n(n+1)/2} + q^{n(n−1)/2}) H_n(k, ℓ; 0; q).

2. **Theorem 113 (proved, given Lemma 3.1 of the paper and Bailey's lemma).** A_α and B_α are Hecke-type double sums for the coset α (formulas in §1).
3. **Corollary 9 (proved, given Theorem 113).** For 1 ≤ α ≤ 2k + 1:

     A_α = −𝒩⁺ − Σ_{i=1}^{d−1} q^{−i(d−i)},  d = (α − β)/2;   B_α = +𝒩⁺ + Σ_{i=0}^{e} q^{−i(e−i)},  e = (β − α)/2

   (empty sums are 0). So every component of the vector of v99 has two q-hypergeometric series for its positive half, up to a Laurent polynomial. The paper has α = 2k + 1 and α = 1.
4. **Observation M15 (verified here: k = 2, 3 to Q³⁰⁰, k = 4 to Q¹⁰⁰; proved, given Theorem 147 of v152 (the series B_α) and Theorem 148 of v153 (the series A_α), which together are this statement for every k ≥ 2).** The rule of v101, applied to A_α and to B_α, gives

     rule(A_α) = +𝒩⁻ − Σ_{i=1}^{d−1} Q^{i(d−i)},   rule(B_α) = −𝒩⁻ + Σ_{i=0}^{e} Q^{i(e−i)}

   for all components: 12 + 24 + 40 = 76 identities. Observation M11 is the cases B_{2k+1}, A₁. So the negative halves of all components are the same multiple sums as the positive halves, read at 1/q with the lattice values of k = 1; the Laurent polynomials go over by q ↦ 1/Q. (In v144 the collapsed form of the rule, which rests on Observation M29 of v143, gives these right sides for all components with k ≤ 8 below Q¹⁵⁰, and a formula for 𝒩⁻ without the Laurent polynomials: Observation M30 there.)
5. **Theorem 114 (proved, given Theorem 111 of v104; the collapse for k = 2, α = 3).** With

     𝔴₊ = Σ_{i≥0} Q^{i²−2i}·u_{−2i}/(Q)_{2i},  𝔴₋ = Σ_{i≥0} Q^{i²−i}·u_{−2i−1}/(Q)_{2i+1}:

     rule(A₃(2, 1)) = z₀₁·𝔴₊ − Q⁻¹·z₀₀·𝔴₋,   rule(A₃(2, 2)) = −z₁₀·𝔴₊ + z₁₁·𝔴₋.

   With M15 these are 𝒩⁻ of the components (3, 3) and (3, 1) (verified to Q³⁰⁰). The weights of the three values of α are Taylor coefficients of one function at three arguments (§3).
6. **Theorem 115 (proved, given Lemma P88 of v107 (Schur's identities)).** The sums 𝔴_± with a_κ, b_κ in place of u_{−κ} are N(1, 2), N(3, 2) (even) and Q³N(4, 2), N(2, 2) (odd), divided by (Q)∞. With Theorem 112 of v104: the component α of k = 2 belongs to the characters χ_{r,s} of M(5,7) with s = (7 − α)/2.
7. **One ternary space (§5; the isometry proved, the statement on the lattices verified).** The exponents of the products P(·)·T_{2,ℓ} and N(·)·P_j in (★)×(Q)∞ are the same ternary form in two coordinate systems, 14M² + 21Y² − 15X² = 6S² + 35Y′² − 21X′², and Y − X = −(Y′ + X′): one wall of the cone of k = 2 is a wall of the cone of k = 1. On the points where both lattice measures are nonzero (half of each support) they have the same sign.
8. **(★)** was not proved here (§6); it is proved in v150 (Corollary 26).

---

## 1. Theorem 113: the series and their Hecke forms

**The pairs (literature, read: Lemma 3.1 of the paper).** Relative to a = 1: β_n = H_n(k, ℓ; 1; q) for n ≥ 1, β₀ = 0, α_n = −q^{(k+1)n²−n}(1 − q^{2n})·Σ_{ν=−n}^{n−1} (−1)^ν q^{−(p′ν²+βν)/2}. Relative to a = q: β_n = H_n(k, ℓ; 0; q), α_n = ((1 − q^{2n+1})/(1 − q))·q^{(k+1)n²+kn}·Σ_{|ν|≤n} (−1)^ν q^{−(p′ν²+βν)/2}.

*Where the pairs come from (note of 6 Dec 2026, Claude Opus; Lovejoy 2014 and Hikami–Lovejoy read in full, PDFs uploaded by Mario Klingemann).* The proof of Lemma 3.1 in the paper takes the pair relative to 1 from Hikami–Lovejoy (*Torus knots and quantum modular forms*, §5) and the pair relative to q from Lovejoy, *Bailey pairs and indefinite quadratic forms*, J. Math. Anal. Appl. 410 (2014) 1002–1013, Theorem 1.1 (i), with K → k and ℓ → k − ℓ. **Verified:** Lovejoy's β_n of (1.8) with K = k, ℓ_L = k − ℓ equals H_n(k, ℓ; 0; q) (27 cases, k ≤ 3, n ≤ 4; `psi_star/v105/check_lovejoy_pairs.py`); his α_n of (1.7) is the α_n above (linear coefficient 2(k − ℓ) + 1 = β). Lovejoy's construction (§3, Steps 1–8): from the unit pair relative to 1, alternate a chain step (ρ₁, ρ₂ → ∞) and Lemma 2.3, the "Bailey lattice replacement" of Bressoud–Ismail–Stanton (*Change of base in Bailey pairs*, Prop. 4.1: β_n ↦ qⁿβ_n, the exponent A of the unit-type α raised by one), ℓ_L times; then k − ℓ_L chain steps; the dual pair (Lemma 2.5); Lovejoy's own lattice step (Lemma 2.4, *A Bailey lattice*, PAMS 132 (2004), with a = 1, b → 0: relative to q, β unchanged); then m + 1 chain steps relative to q (part (i) at m = K − 1). For part (ii) Step 7 applies the lattice step of Agarwal–Andrews–Bressoud (Lemma 1.2 there) with a = q and ρ = σ = √q, which leaves β unchanged and only turns α into α_n(1 − q)/(1 − q^{2n+1}) − α_{n−1}q^{2n−1}(1 − q)/(1 − q^{2n−1}). So ℓ enters only through the number ℓ_L = k − ℓ of Bressoud–Ismail–Stanton steps, which put the linear term −Σ_{i≤ℓ_L} n_i into β; the step of Agarwal–Andrews–Bressoud occurs only in the degenerate form that does not change β. The shape of the linear term is the same as in Corollary 4.2 of Agarwal–Andrews–Bressoud, the mechanism is not. **The pair relative to 1 (Hikami–Lovejoy, *Torus knots and quantum modular forms*, read in full, accepted version uploaded by Mario Klingemann).** Their Proposition 5.2 is this pair with t = k, m = ℓ (α′_n has the linear coefficient 2t − (2m − 1) = β), and β_n = −q^{t−n}C^{(t,m)}_{n−1}, where C^{(t,m)}_n are the coefficients of the cyclotomic (Habiro) expansion (5.9) of J^{(t,m)}_N, defined in (5.6); for m = 1, J^{(t,1)}_N is the colored Jones polynomial of the left-handed torus knot T*(2, 2t+1). Their Proposition 5.3 writes C^{(t,m)}_n with Gaussian binomials whose top entries contain χ(m > j): this is (1.1) of Bringmann–Lovejoy–Rolen. **Verified:** H_n(k, ℓ; 1; q) = q^{k−n}·C^{(k,ℓ)}_{n−1}(q), the right side from their bosonic formula (5.10), for k ≤ 4, n ≤ 5, all ℓ (42 cases; `psi_star/v105/check_hikami_lovejoy.py`). So the polynomials of the components of type b = 1 (F₁, …) are the Habiro coefficients of the torus knots T*(2, 2k+1) and of their companions J^{(k,ℓ)}. Their proof of 5.2 (as of 3.1): Lovejoy's Theorem 1.1 (ii) with k = K = t, ℓ → t − m, m = 0 (Steps 1–8 above, with the step of Agarwal–Andrews–Bressoud only in its degenerate form ρ = σ = √q), minus a second pair ((3.11), (3.12) with ℓ = t − m − 1, iterated t times along the chain); the Gaussian form then follows by the q-binomial identities (3.17), (3.18), which turn the linear term −Σ_{i≤t−m} n_i into the χ(m > j) of the top entries. So for the pair relative to 1, too, ℓ enters through the Bressoud–Ismail–Stanton steps; the step of Agarwal–Andrews–Bressoud is used only to pass from the pair relative to q to one relative to 1 with the same β. Related, not used here: the same pair with b = 1/c = x in Bailey's lemma gives their U^{(m)}_t(x; q) and its Hecke form (Theorem 5.6), and U^{(m)}_t(−1; ζ_N) = F^{(m)}_t(ζ_N^{−1}) with Hikami's generalised Kontsevich–Zagier series (Theorem 5.5), quantum modular with the Andrews–Gordon theta functions (5.4).

**Bailey's lemma (classical), ρ₂ → ∞.** Σ_n (ρ₁)ₙ(−aq/ρ₁)ⁿq^{n(n−1)/2}β_n = ((aq/ρ₁)∞/(aq)∞)·Σ_n (ρ₁)ₙ(−aq/ρ₁)ⁿq^{n(n−1)/2}α_n/(aq/ρ₁)ₙ. Since (y)∞/(y)ₙ = (yqⁿ)∞, the right side is Σ_n ((aq^{n+1}/ρ₁)∞/(aq)∞)(ρ₁)ₙ(−aq/ρ₁)ⁿq^{n(n−1)/2}α_n, which is analytic in ρ₁ also where aq/ρ₁ is a power q^{−i}.

**Family 1 (a = 1).** Write A[φ] = Σ_{n≥1} (−1)ⁿq^{n(n−1)/2}(q)_{n−1}φ(qⁿ)β_n for a Laurent polynomial φ, and x = qⁿ.

- ρ₁ → 1, after division by 1 − ρ₁ ((2.2) of the paper): A[x] = Σ_{n≥1} (−1)ⁿq^{n(n−1)/2}·(x/(1 − x))·α_n.
- ρ₁ = q^{1+j}, j ≥ 0: (q^{1+j})ₙ = (q)_{n+j}/(q)_j and (q^{n−j})∞/(q)∞ = 1/(q)_{n−j−1} for n > j, zero for n ≤ j. Multiplied by (q)_j: Σ_{n≥1} (−1)ⁿq^{n(n−1)/2−jn}(q)_{n+j}β_n = Σ_{n>j} (−1)ⁿq^{n(n−1)/2−jn}(q^{n−j})_{2j+1}α_n. Since (q)_{n+j} = (q)_{n−1}(x)_{j+1}, this is A[x^{−j}(x)_{j+1}] = Σ_n (−1)ⁿq^{n(n−1)/2}·x^{−j}(xq^{−j})_{2j+1}·α_n.

So A[φ] = Σ_{n≥1} (−1)ⁿq^{n(n−1)/2}·(𝒯₁φ)(qⁿ)·α_n/(1 − qⁿ), with the linear map 𝒯₁x = x, 𝒯₁[x^{−j}(x)_{j+1}] = x^{−j}(1 − x)(xq^{−j})_{2j+1}. The images g satisfy g(1/x) = x⁻²g(x); the functions x, x^{−j}(x)_{j+1} (0 ≤ j ≤ J) are a basis of the Laurent polynomials with exponents in [−J, 1], and their images are a basis of those with exponents in [−J, J + 2] and this symmetry (dimension J + 2; leading exponents). The function x^{−j}(1 + x^{2j+3})/(1 + x) = x^{−j} − x^{1−j} + … + x^{j+2} is one of them. **Definition:** for α = 2j + 3 (j ≥ −1), φ_α is the Laurent polynomial with 𝒯₁φ_α = x^{−j}(1 + x^α)/(1 + x). The first ones:

  φ₁ = x,  φ₃ = 1,  φ₅ = x⁻¹ + q⁻¹(1 − x),  φ₇ = x⁻² + (q⁻¹ + q⁻²)x⁻¹ − q⁻¹ − q⁻²x,  φ₉ = x⁻³ + (q⁻¹ + q⁻² + q⁻³)x⁻² + (q⁻⁴ − q⁻¹)x⁻¹ − q⁻² − q⁻³ − q⁻⁴.

(φ₃ = 1 because (q)_{n−1} = (q)ₙ + qⁿ(q)_{n−1}: 𝒯₁1 = (1 − x)² + x.)

**Family 2 (a = q).** Write B[ψ] = Σ_{n≥0} (−1)ⁿq^{n(n+1)/2}(q)ₙψ(qⁿ)β_n. With ρ₁ = q^{1+j}, j ≥ 0, multiplied by (q)_j: B[x^{−j}(qx)_j] = (1 − q)·Σ_n (−1)ⁿq^{n(n+1)/2}·x^{−j}(xq^{1−j})_{2j}·α_n (the factor is (q)_{n+j}/(q)_{n−j}, zero for n < j). Let 𝒯₂[x^{−j}(qx)_j] = x^{−j}(xq^{1−j})_{2j}; the images are the Laurent polynomials with g(1/(qx)) = g(x). **Definition:** ψ_m (m ≥ 1) is the Laurent polynomial with exponents in [1 − m, 0] and 𝒯₂ψ_m = x^{1−m}(1 − q^m x^{2m})/(1 − qx²). The first ones:

  ψ₁ = 1,  ψ₂ = 1 + x⁻¹,  ψ₃ = x⁻² + (1 + q⁻¹)x⁻¹,  ψ₄ = x⁻³ + (1 + q⁻¹ + q⁻²)x⁻² + q⁻²x⁻¹ − q⁻¹.

**Theorem 113 (proved, given Lemma 3.1 of the paper and Bailey's lemma).** For k ≥ 1, 1 ≤ ℓ ≤ k, |q| < 1:

- (i) for odd α ≥ 1:  A_α(k, ℓ; q) = −Σ_{n≥1} Σ_{ν=−n}^{n−1} (−1)^{n+ν} q^{pn²/2 − αn/2 − (p′ν²+βν)/2}·(1 + q^{αn});
- (ii) for α = p − 2m, m ≥ 1:  B_α(k, ℓ; q) = Σ_{n≥0} Σ_{|ν|≤n} (−1)^{n+ν} q^{pn²/2 + αn/2 − (p′ν²+βν)/2}·(1 − q^{m(2n+1)}).

*Proof.* (i) A_α = A[φ_α] = Σ_n (−1)ⁿq^{n(n−1)/2−jn}(1 + q^{αn})α_n/(1 − q^{2n}), and α_n/(1 − q^{2n}) = −q^{(k+1)n²−n}Σ_ν; the exponent of q in n is (k+1)n² − n + n(n−1)/2 − jn = pn²/2 − αn/2. (ii) B_α = B[ψ_m] = (1 − q)Σ_n (−1)ⁿq^{n(n+1)/2+(1−m)n}((1 − q^{m(2n+1)})/(1 − q^{2n+1}))α_n, and the exponent is (k+1)n² + kn + n(n+1)/2 + (1 − m)n = pn²/2 + αn/2. All series converge absolutely for |q| < 1. ∎

For α = 1 and α = 2k + 1 these are the formulas for F₃ and F₁ in Proposition 3.2 of the paper.

**Corollary 9 (proved, given Theorem 113).** For odd 1 ≤ α ≤ 2k + 1 the formulas of §0 item 3 hold.

*Proof.* In (i) the term with q^{αn} is the term of the point −n. So A_α = −Σ_{(n,ν)∈D} (−1)^{n+ν}q^{e(n,ν)} with e(n, ν) = pn²/2 − αn/2 − (p′ν² + βν)/2 = X²/(8p) − Y²/(8p′) − Q(a) for X = 2pn − α, Y = 2p′ν + β (the coset (−α, β); the cone sum of (α, β) equals that of (−α, β) by (n, ν) ↦ (−n, −ν) and ν ↦ −ν), and D = {n ≥ 1, −n ≤ ν ≤ n − 1} ∪ {n ≤ −1, n ≤ ν ≤ −n − 1}. The cone is C = {|n − α/(2p)| > |ν + β/(2p′)|}. For n ≥ 1 it contains ν ∈ [1 − n, n − 1], and ν = −n exactly if αp′ < βp; for n = −m ≤ −1 it contains ν ∈ [−m, m − 1], and ν = m exactly if αp′ > βp; for n = 0 it contains ν = 0 exactly if αp′ > βp. So D = C if αp′ < βp, and otherwise D∖C = {(n, −n): n ≥ 1}, C∖D = {(−m, m): m ≥ 0}, all with sign +, with exponents n² − dn and m² + dm. Σ_{n≥1} q^{n²−dn} − Σ_{m≥0} q^{m²+dm} = Σ_{m=1−d}^{−1} q^{m²+dm} = Σ_{i=1}^{d−1} q^{−i(d−i)}, which is empty for d ≤ 1; and α > β implies αp′ > βp. For (ii): the term with q^{m(2n+1)} is the term of the point −n − 1 with the opposite sign of (−1)ⁿ, so B_α = Σ_{D₂} (−1)^{n+ν}q^{e₂} with X = 2pn + α and D₂ = {n ≥ 0, |ν| ≤ n} ∪ {n ≤ −1, |ν| ≤ −n − 1}. For n ≥ 0 the cone contains ν ∈ [−n, n − 1], and ν = n exactly if αp′ > βp; for n = −m ≤ −1 it contains ν ∈ [1 − m, m − 1], and ν = −m exactly if αp′ < βp. So D₂ = C if αp′ > βp, and otherwise D₂∖C = {(n, n): n ≥ 0}, C∖D₂ = {(−m, −m): m ≥ 1}, with exponents n² − en and m² + em; the difference of the two sums is Σ_{i=0}^{e} q^{−i(e−i)}; and α ≤ β implies αp′ < βp. ∎

*Remarks.*

1. **Consequences.** A_α + B_α is a Laurent polynomial. For instance F₁(k, ℓ; q) = −A_{2k+1}(k, ℓ; q) − Σ_{i=1}^{ℓ−1} q^{−i(ℓ−i)}: a second series for F₁, with the polynomials H_n(k, ℓ; 1; q).
2. **Against v103.** v103 §3 item 3 found that no single tilt q^{in} of the series of F₁ is a component. The components are sums of tilts: B_{2k−1} is the series of F₁ plus its tilt by q^{−n}, and A₃ is the series of F₃ tilted by q^{−n}; the tilts of F₃ were not tried there.
3. **Roots of unity.** A_α and B_α terminate at every root of unity. The argument of Corollary 6 of v99 (not repeated here) then gives for every component: 𝒩⁻(Q) tends to −B_α(ζ⁻¹) + Σ_{i=0}^{e} ζ^{i(e−i)} as Q → ζ. This is what Observation M15 predicts at the roots of unity, as in v101 §0 item 3.
4. **Novelty (literature, read: §4 of the paper).** The paper has F₁ and F₃ only (and F₂, F₄ for its other family). Its question 2) in §4 asks whether there are q-hypergeometric interpretations for the positive or negative coefficients of the other components of the vector-valued forms; its question 1) asks the same for the negative coefficients of the forms of F₁, …, F₄ and says that the authors could not find suitable Bailey pairs for it. Theorem 113 answers question 2) for the positive coefficients, with the paper's own pairs; Observation M15 would answer both questions for the negative coefficients. A search by another model (passed on by Mario Klingemann, 3 Dec 2026) found no earlier statement of these families; I have not searched further, and this is no claim of priority.

**Details of the proof (added 3 Dec 2026, after a review by another model passed on by Mario Klingemann; the points it asked for).**

- (D1) *The specialisations of ρ₁.* For a ∈ {1, q}, r ≥ 0 and ρ ≠ 0 let δ_n(ρ) = (ρ)ₙ(−aq/ρ)ⁿq^{n(n−1)/2} and γ_r(ρ) = Σ_{n≥r} δ_n(ρ)/((q)_{n−r}(aq)_{n+r}). For a Bailey pair, Σ_n δ_n(ρ)β_n = Σ_r α_rγ_r(ρ) by inserting β_n = Σ_{r≤n} α_r/((q)_{n−r}(aq)_{n+r}) and interchanging the sums; this is allowed for our two pairs for every ρ ≠ 0, since |α_r| ≤ 4(r + 1)|q|^{r²/2 − cr} (the exponent (k+1)r² minus p′r²/2 is r²/2), |δ_n(ρ)| ≤ Cⁿ|q|^{n(n−1)/2}, and the denominators are bounded below. The limiting form (2.1) of the paper with ρ₂ → ∞, applied to the pair α_n = δ_{n,r}, says γ_r(ρ) = E_r(ρ) := ((aq^{r+1}/ρ; q)∞/(aq)∞)·(ρ)_r(−aq/ρ)^r q^{r(r−1)/2} for generic ρ. Both sides are analytic in ρ ≠ 0 (the terms of γ_r are Laurent polynomials in ρ, and the series converges uniformly on compact sets), so the equality holds for all ρ ≠ 0, in particular at ρ = q^{1+j}, where a factor of the product may vanish. This gives the two families of identities of §1 without a limit in the final formulas. Each of them is checked separately as a power series (`audit.py`, part 1: k = 2, 3, j ≤ 3).
- (D2) *The bases.* x has lowest term x¹, and x^{−j}(x)_{j+1} has lowest term x^{−j} with coefficient 1 and highest term x¹. So x, x^{−j}(x)_{j+1} (0 ≤ j ≤ J) are J + 2 elements of the space V_J of Laurent polynomials with exponents in [−J, 1] (dimension J + 2) with different lowest exponents: a basis. 𝒯₁ is defined on this basis. The images x and x^{−j}(1 − x)(xq^{−j})_{2j+1} again have the lowest terms x¹ and x^{−j}, so they are independent; they have exponents in [−J, J + 2] and satisfy g(1/x) = x^{−2}g(x) (for the second: (xq^{−j})_{2j+1} = Π_{i=−j}^{j}(1 − xq^i), and x ↦ 1/x maps the product to −x^{−2j−1} times itself). The space W_J of such g has dimension J + 2 (x^{−1}g is a symmetric Laurent polynomial with exponents in [−J−1, J+1]). So 𝒯₁: V_J → W_J is bijective. The target x^{−j} − x^{1−j} + … + x^{j+2} lies in W_j, so φ_α exists and is unique in V_j. For the second family: x^{−j}(qx)_j (0 ≤ j ≤ J) is a basis of the Laurent polynomials with exponents in [−J, 0] (lowest terms x^{−j}); the images x^{−j}Π_{i=1−j}^{j}(1 − xq^i) have lowest terms x^{−j}, exponents in [−J, J], and are invariant under x ↦ 1/(qx); the space of such functions has dimension J + 1; the target x^{1−m}(1 + qx² + … + q^{m−1}x^{2m−2}) lies in it for J = m − 1. Checked symbolically for J ≤ 6 (`audit.py`, part 2).
- (D3) *The end cases.* A₁ and B_{2k+1} are the formulas of Proposition 3.2 of the paper for F₃ and F₁ (φ₁ = x, ψ₁ = 1).
- (D4) *The boundary of the cone.* αp′ = βp does not occur: p and p′ are coprime (odd, difference 2) and 0 < α < p. The comparison of the set D of the Hecke form with the cone in the proof of Corollary 9 is checked on the level of sets for all components with k ≤ 8 (`audit.py`, part 3): D equals the cone, or differs from it exactly by the two diagonal families of the proof.

---

## 2. Observation M15: the rule on all components

At q = 1/Q: (−1)ⁿq^{n(n+1)/2}(q)ₙ = Q^{−n(n+1)}(Q)ₙ and (−1)ⁿq^{n(n−1)/2}(q)_{n−1} = −Qⁿ·Q^{−n²}(Q)_{n−1}; the weights and the polynomials H_n are Laurent polynomials in Qⁿ with coefficients in ℤ[Q, Q⁻¹] (v101 §1). **The rule of v101:** sum over n first and put

  Σ_{n≥0} Q^{jn}Q^{−n(n+1)}(Q)ₙ := u_j  (family 2),   Σ_{n≥1} Q^{jn}Q^{−n²}(Q)_{n−1} := Q^{j−1}u_{j−1}  (family 1),

for all j ∈ ℤ (for j > 0: u₁ = 1 − u₀ + Q⁻¹u₋₁ and u_j = 1 − Q^{j−1}u_{j−1} + Q^{j−2}u_{j−2}).

**Observation M15 (verified here exactly: k = 2 and 3 to Q³⁰⁰, k = 4 to Q¹⁰⁰; proved, given Theorem 147 of v152 (the series B_α) and Theorem 148 of v153 (the series A_α), which together are this statement for every k ≥ 2).** For every k, ℓ and odd 1 ≤ α ≤ 2k + 1:

  rule(A_α(k, ℓ)) = 𝒩⁻(Q) − Σ_{i=1}^{d−1} Q^{i(d−i)},   rule(B_α(k, ℓ)) = −𝒩⁻(Q) + Σ_{i=0}^{e} Q^{i(e−i)}.

*Remarks.*

1. Together with Corollary 9: the pair (series, rule of the series) is, up to one Laurent polynomial read at q and at 1/Q, (∓𝒩⁺, ±𝒩⁻). In particular rule(A_α) + rule(B_α) is the Laurent polynomial of A_α + B_α at 1/Q: the rule respects the linear relation between the two families. This is not obvious from the rule (the two families use different polynomials H_n) and is a test of it.
2. For k = 2 this gives all six components, each twice.

---

## 3. k = 2: the components with α = 3

**Theorem 114 (proved, given Theorem 111 of v104).** The two formulas of §0 item 5.

*Proof.* By v104 (proof of Theorem 111), rule(F₃(2, ℓ)) = Σ_{κ≥1} h⁽³⁾_κ u_{−κ} with h⁽³⁾_κ = −(−1)^{κ−χ}Q^{((κ−3)²−(χ−1)²−8)/4}·Z_{χ,[κ−χ]}/(Q)_{κ−1}, where Z_{χ,ε} = Σ_{s≡ε (2)} Q^{s²/4+χs/2}/(Q)_s and χ = ℓ − 1. A₃ is the series of F₃ with qⁿ removed, that is with one more factor Qⁿ at 1/Q; so where the rule for F₃ gives Q^{j−1}u_{j−1} it now gives Q^j u_j, and rule(A₃(2, ℓ)) = Q·Σ_{κ≥0} h⁽³⁾_{κ+1} u_{−κ}. The coefficient is (−1)^{κ−χ}Q^{((κ−2)²−(χ−1)²−4)/4}·Z_{χ,[κ+1−χ]}/(Q)_κ. For χ = 0: Z_{0,1} = Q^{1/4}z₀₁, Z_{0,0} = z₀₀, and the coefficient is Q^{i²−2i}z₀₁/(Q)_{2i} for κ = 2i and −Q^{i²−i−1}z₀₀/(Q)_{2i+1} for κ = 2i + 1. For χ = 1: Z_{1,0} = z₁₀, Z_{1,1} = Q^{3/4}z₁₁, and the coefficient is −Q^{i²−2i}z₁₀/(Q)_{2i} and +Q^{i²−i}z₁₁/(Q)_{2i+1}. ∎

**With Observation M15 (verified to Q³⁰⁰; for these two identities proved, Theorem 145 of v150):** 𝒩⁻_{(3,3)} = z₀₁𝔴₊ − Q⁻¹z₀₀𝔴₋ and 𝒩⁻_{(3,1)} = −z₁₀𝔴₊ + z₁₁𝔴₋. The matrix has determinant −Q⁻¹ (Lemma P83 of v104), so equivalently

  𝔴₊ = −Q·z₁₁·𝒩⁻_{(3,3)} − z₀₀·𝒩⁻_{(3,1)},   𝔴₋ = −Q·z₁₀·𝒩⁻_{(3,3)} − Q·z₀₁·𝒩⁻_{(3,1)}.   (★₃)

**One kernel (proved; a comparison of exponents).** Let ω(x) = Σ_{s≥0} Q^{s²/4}xˢ/(Q)_s (v104 §2). The weights of the three pairs of sums are Taylor coefficients:

  Q^{(κ−1)²/4}/(Q)_κ of Q^{1/4}·ω(x/Q^{1/2})  (𝔲_±, α = 5);   Q^{(κ−2)²/4}/(Q)_κ of Q·ω(x/Q)  (𝔴_±, α = 3);   Q^{(κ−3)²/4}/(Q)_{κ−1} of Q·x·ω(x/Q)  (𝔳_±, α = 1).

So Q^{1/4}𝔲₊ + 𝔲₋ = Q^{1/4}Λ[ω(x/Q^{1/2})], Q𝔴₊ + Q^{1/4}𝔴₋ = QΛ[ω(x/Q)], Q^{1/4}𝔳₊ + 𝔳₋ = QΛ[x·ω(x/Q)]: the sums of F₃ are Λ of x times the kernel of α = 3. All six components are Rogers' series (values of the even and odd parts of ω at 1 and Q^{1/2}) times values of the one function y ↦ Λ[ω(xy)] and of its tilt, at y = Q^{−1/2} and Q⁻¹.

**Schur's identities (classical; as in v104 §3).** e_κ = Σ_n (−1)ⁿQ^{n(5n−3)/2}[κ−1; ⌊(κ−1−5n)/2⌋+1], D_κ = Σ_n (−1)ⁿQ^{n(5n+1)/2}[κ−1; ⌊(κ−1−5n)/2⌋], with a_κ = Q^κ e_κ, b_κ = Q^{κ−1}D_κ. They are proved in v107 (Lemma P88 there), so Lemma P84 and Theorem 115 are proved given Cauchy's summation only.

**Lemma P84 (proved, given Lemma P88 of v107 (Schur's identities)).** For i ≥ 0, sums over n ∈ ℤ:

- (E1′) e_{2i} = Σ_n (Q^{10n²−3n}[2i; i−5n] − Q^{10n²+7n+1}[2i; i−5n−1]),
- (E2′) D_{2i} = Σ_n (Q^{10n²+n}[2i; i−5n−1] − Q^{10n²+11n+3}[2i; i−5n−2]),
- (O1′) e_{2i+1} = Σ_n (Q^{10n²−3n}[2i+1; i−5n+2] − Q^{10n²+7n+1}[2i+1; i−5n−2]),
- (O2′) D_{2i+1} = Σ_n (Q^{10n²+n}[2i+1; i−5n+1] − Q^{10n²+11n+3}[2i+1; i−5n−3]).

*Proof.* Schur's sums, split by the parity of the summation index, are the same four expressions with the upper index lowered by 1 and the lower indices (i−5n, i−5n−2), (i−5n−1, i−5n−3), (i−5n+1, i−5n−2), (i−5n, i−5n−3). Use [L; m] = [L−1; m] + Q^{L−m}[L−1; m−1] or [L; m] = [L−1; m−1] + Q^m[L−1; m]. (E1′): the differences are Q^{i+5n}[2i−1; i−5n−1] and Q^{i−5n−1}[2i−1; i−5n−1], with the factors Q^{10n²−3n} and Q^{10n²+7n+1}: both Q^{10n²+2n+i}, and they cancel. (E2′): Q^{i+5n+1}[2i−1; i−5n−2] and Q^{i−5n−2}[2i−1; i−5n−2], both with total exponent 10n²+6n+1+i. (O1′): Q^{i−5n+2}[2i; i−5n+2] with total exponent 10n²−8n+2+i, and Q^{i+5n+3}[2i; i−5n−3] with 10n²+12n+4+i, equal after n ↦ n−1. (O2′): Q^{i−5n+1}[2i; i−5n+1] with 10n²−4n+1+i, and Q^{i+5n+4}[2i; i−5n−4] with 10n²+16n+7+i, equal after n ↦ n−1. ∎

**Theorem 115 (proved, given Lemma P88 of v107 (Schur's identities)).**

  Σ_i Q^{i²−2i}a_{2i}/(Q)_{2i} = N(1,2)/(Q)∞,  Σ_i Q^{i²−2i}b_{2i}/(Q)_{2i} = N(3,2)/(Q)∞,
  Σ_i Q^{i²−i}a_{2i+1}/(Q)_{2i+1} = Q³N(4,2)/(Q)∞,  Σ_i Q^{i²−i}b_{2i+1}/(Q)_{2i+1} = N(2,2)/(Q)∞.

*Proof.* As for Theorem 112 of v104: insert Lemma P84 and use Σ_i Q^{i²}[2i; i−ρ]/(Q)_{2i} = Q^{ρ²}/(Q)∞, Σ_i Q^{i²+i}[2i+1; i−ρ]/(Q)_{2i+1} = Q^{ρ²+ρ}/(Q)∞. For instance Σ_i Q^{i²}e_{2i}/(Q)_{2i} = (Q)∞⁻¹Σ_n (Q^{25n²+10n²−3n} − Q^{(5n+1)²+10n²+7n+1}) = N(1,2)/(Q)∞; the other three in the same way, the last two after writing the lower indices as i − ρ with ρ = 5n − 2, 5n + 2 and ρ = 5n − 1, 5n + 3 (by [L; m] = [L; L − m] where needed). ∎

So rule(A₃(2, ℓ)) = 𝒜\*u₀ + ℬ\*u₋₁ + 𝒞\* with (Q)∞𝒜\* = z₀₁N(1,2) − Q²z₀₀N(4,2), (Q)∞ℬ\* = z₀₁N(3,2) − Q⁻¹z₀₀N(2,2) for ℓ = 1, and −z₁₀N(1,2) + Q³z₁₁N(4,2), −z₁₀N(3,2) + z₁₁N(2,2) for ℓ = 2. These 𝒜\*, ℬ\* are single theta series over (Q)∞ (Theorem 117 of v106), as for F₁ and F₃ (Theorem 116 of v106, Observation M14 of v103).

**The pattern (proved, given Schur's identities; from Theorems 112 and 115).** N(r, s) = N(5 − r, 7 − s). For the component α of k = 2 put s = (7 − α)/2. The sums over even κ pair with a, b to the characters with r = 1, 3; the sums over odd κ to r = 4, 2; the second index is s throughout:

| α | sums | even κ: a, b | odd κ: a, b |
|---|---|---|---|
| 5 (F₁) | 𝔲_± | N(1,1), Q·N(3,1) | Q⁴N(4,1), N(2,1) |
| 3 | 𝔴_± | N(1,2), N(3,2) | Q³N(4,2), N(2,2) |
| 1 (F₃) | 𝔳_± | Q²N(1,3), Q·N(3,3) | Q³N(4,3), Q·N(2,3) |

The matrix W₂ of v99 acts on α through cos(παα′/14), and the S-matrix of M(5,7) acts on s through sin(5πss′/7) (the S-matrix of the minimal models from memory): the index s of the characters is the index α of the components.

---

## 4. What this gives for a proof of M11 at k = 2

The proof for k = 1 (v94 to v96) needs the whole vector on both sides: the period relation mixes the components. For k = 2 the vector below the axis is now explicit:

  (𝒩⁻_{(5,3)}, 𝒩⁻_{(5,1)}, 𝒩⁻_{(3,3)}, 𝒩⁻_{(3,1)}, 𝒩⁻_{(1,3)}, 𝒩⁻_{(1,1)}) = (fixed matrix of Rogers' series)·(𝔲₊, 𝔲₋, 𝔴₊, 𝔴₋, 𝔳₊, 𝔳₋)   (given M15),

and (𝔲₊, …, 𝔳₋) = (matrix of characters of M(5,7))·(u₀, u₋₁) + 𝔠, with 𝔠 the six sums with c_κ in place of u_{−κ}. The transformation under τ ↦ −1/τ of Rogers' series, of the characters and of (u₀, u₋₁) (Theorem 102 of v96) is known. So the statement to be proved is the transformation of the six functions 𝔠 below the axis; above the axis the same six series of rational functions (terms at q and at 1/Q correspond) have the transformation that Theorem 113 and the paper give them. This is the missing step; I have no proof of it. A necessary condition that can be checked without it: W₂·(Z·Ch)(−1/τ) = (Z·Ch)(τ)·N for the 6 × 2 matrix Z·Ch of modular functions. Done in `addendum-v108.md` (Observation M16: it holds to 80 digits; the remaining statement is (†) there).

---

## 5. One ternary space

(★)×(Q)∞, with Theorem 112 of v104 and u₀ = −P₁, u₋₁ = −QP₃, reads

  P(1,8)·T_{2,1} + P(3,4)·T_{2,2} + N(1,1)·P₁ + Q²·N(3,1)·P₃ = (Q)∞·Σ_i Q^{i²−i}c_{2i}/(Q)_{2i}.

Rogers' products are theta series **(verified to Q³⁰⁰ in `ternary.py`; classical)**: P(1,8) = Σ_{M≡2 (30)} Q^{(M²−4)/60} − Σ_{M≡22 (30)} Q^{(M²−4)/60}, P(3,4) = Σ_{M≡4 (30)} Q^{(M²−16)/60} − Σ_{M≡16 (30)} Q^{(M²−16)/60}; N(r, s) = Σ_{S≡7r−5s (70)} Q^{(S²−(7r−5s)²)/140} − Σ_{S≡7r+5s (70)} (the same). So the four products are, up to sign, Q^{13/84} times sums over points (M; Y, X), resp. (S; Y′, X′), with exponents

  M²/60 + Y²/40 − X²/56  (Y = 10ν + 3 or 1, X = 14n + 5, |X| ≤ |Y|),   S²/140 + Y′²/24 − X′²/40  (Y′ = 6ν + 1, X′ = 10n + 3 or 1, |X′| ≤ |Y′|).

**Lemma P85 (proved; a computation).** With Y′ = M − 3(X − Y)/2, X′ = 5(X − Y)/2 − M, S = (7Y − 5X)/2 (inverse: M = (5Y′ + 3X′)/2, Y = S + 5(Y′ + X′)/2, X = S + 7(Y′ + X′)/2; determinant ±1):

  14M² + 21Y² − 15X² = 6S² + 35Y′² − 21X′²,   Y − X = −(Y′ + X′).

So the two ternary forms (840 times the exponents) are equivalent over ℚ; the axis of the second cone, (M, Y, X) = (0, 1, 1), lies on the wall Y = X of the first, and that wall is the wall Y′ = −X′ of the second. *Proof:* expand. ∎

**Verified (a box of 121³ points, `ternary.py`).** Symmetrise each of the two lattice measures (signs (−1)^{n+ν} times the signs of the theta series) over the sign changes of its three coordinates, which do not change the four functions. The two supports have the same density (32 classes modulo a lattice of covolume 30·10·14 = 70·6·10 = 4200 on either side, and the map has determinant ±1). Under the map of Lemma P85, half of the support of the first measure lies in the support of the second, and there the two measures have the same sign at every point. The other halves are disjoint. (A search over isometries with entries of denominator at most 2 and numerators up to 12 found only this one, up to the sign changes; scratch computation, not in the scripts.)

*Remarks.*

1. In the picture of the hyperbolic plane (vectors of negative norm are points, vectors of positive norm are geodesics): the two cone sums count, with signs, the lattice geodesics that cross a segment [p₁, p₂] of the closed geodesic of ℚ(√35), resp. a segment [p₁, p₃] of that of ℚ(√15), and the two segments start at the same point p₁. On the common half of the lattice the difference of the two indicator functions is ±1 on the geodesics that cross the third side [p₂, p₃] of the triangle and 0 elsewhere. The right side of (★)×(Q)∞ would have to account for this and for the two disjoint halves; I could not carry this through.

   *Coordinates adapted to the shared wall (a note by another model, ChatGPT, passed on by Mario Klingemann, 6 Dec 2026; the algebra checked here by Claude Opus with sympy, the rest by hand).* Put a = (Y − X)/2, b = (Y + X)/2, c = M + 2(Y − X); a, b are integers since X, Y are odd. Then M = c − 4a, Y = a + b, X = b − a, S = 6a + b, Y′ = c − a, X′ = −c − a, and both sides of Lemma P85 are F(a, b, c) = 14c² − 112ac + 230a² + 72ab + 6b² (the exponent is F/840 up to the common constant). Y² − X² = 4ab and Y′² − X′² = −4ac, so the cones are ab ≥ 0 and ac ≤ 0, with the common wall a = 0 (the point p₁). Off the planes a, b, c = 0 the difference of the indicators is 1_{ab>0} − 1_{ac<0} = sgn(ab)·1_{bc>0}: the third side is the region bc > 0. With the half weights on the walls the difference is 0 on a = 0, ½sgn(ac) on b = 0 (a, c ≠ 0), ½sgn(ab) on c = 0 (a, b ≠ 0). In these coordinates the supports are M ≡ 2, 22 (P(1,8)) or 4, 16 (P(3,4)) mod 30, Y ≡ 3, 1 mod 10, X ≡ 5 mod 14 on the first side and S ≡ 2, 12 (N(1,1)) or 16, 26 (N(3,1)) mod 70, Y′ ≡ 1 mod 6, X′ ≡ 3, 1 mod 10 on the second. This restates the remark, it does not go beyond it: the open step is still to identify the three pieces (the third side on the common half, the two disjoint halves) with the right side (Q)∞·Σ_i Q^{i²−i}c_{2i}/(Q)_{2i}, which is not a lattice sum. A low-order split by the same model (not checked piece by piece here; the totals agree with the right side to Q¹⁵, recomputed): at Q¹ the third side gives 3/2, the first half alone −½, the second half alone −1, total 0; at Q² −3, 1, 1, total −1; so all three pieces are needed from the first term on, and none of them alone resembles the right side.
2. The ternary form is anisotropic exactly at 2 and 3 (**classical computation**, by hand: both forms are isotropic at 5 and 7 and anisotropic at 3): it is the norm form on the trace-zero part of the quaternion algebra of discriminant 6, up to scaling. With (Q)∞ in place of Rogers' products the discriminants do not match (v103 §2); Rogers' series are what puts the two sides into one space.

---

## 6. What was tried for (★), and what is missing

1. **A Bailey pair for the remainder.** The sequence dual to Q^{−i}c_{2i}/(Q)_{2i} relative to a = 1 was computed for ρ ≤ 9: polynomials with coefficients of absolute value at most 5, not sparse (for a and b they are monomials). So (Q)∞Σ_i Q^{i²−i}c_{2i}/(Q)_{2i} = Σ_ρ Q^{ρ²}γ_ρ with γ_ρ in no closed form. They are not without structure (looked at again on 6 Dec 2026, ρ ≤ 18, `psi_star/v105/dual_remainder.py`): the power series γ_ρ/(Q^{ρ−1}(Q)_{2ρ}) begins 2 − 2Q − 2Q^{2ρ−6} + 2Q^{2ρ−3} − 2Q^{2ρ+1} + 2Q^{4ρ−17} − 2Q^{4ρ−12} + … (exact below Q^{4ρ−6} for 14 ≤ ρ ≤ 18, and below Q^{4ρ−17} for 9 ≤ ρ ≤ 18). It is sparse there, with exponents linear in ρ in families of slope 0, 2, 4, and the leading exponents of the families are 2jρ − (5j² + 7j)/2. Together with the factor Q^{ρ²} this is the quadratic form (ρ + j)² − 7j²/2, an indefinite form with the 7 and the 5 of the cone sums of k = 2. The pattern is worked out in v147 (Observation M32): γ_ρ is 2Q^{ρ−1}(Q)∞·Σ_j (−1)ʲQ^{2jρ−(5j²+7j)/2}(1 − Q^{2j+1}) up to the place where the exponents turn back (j about 2ρ/5), a cut-off piece of an indefinite theta series, and the dual sequence of the lattice values themselves has the same form as a series. (Found again on 6 Dec 2026 by another model, ChatGPT, with the same result: γ₀ = 0, γ₁ = −Q, γ₂ = Q(1 − Q)², γ₃ = Q²(Q + 2)(2Q² − 2Q + 1), γ₄ = −Q³(Q⁸ + 2Q⁶ − 2Q⁵ − 2Q³ + 4Q − 2), checked by Claude Opus.) Relative to a = Q^s instead of 1 (same β, β_n = Σ_r α_r/((Q)_{n−r}(aQ)_{n+r}); proposed by the same model, computed by Claude Opus, `psi_star/v105/tried_bailey_a.py`) it gets worse, not better: for n ≤ 8 the largest coefficients are 4 (s = 0), 8 (s = 1, also with the factor (1 − Q^{2n+1})/(1 − Q) divided out), 59 (s = 2), and 149 at n = 6 for s = 3. Note also that at a ≠ 1 the limiting Bailey lemma evaluates Σ aⁿQ^{n²}β_n, not the target; going back to a = 1 would need a Bailey lattice, which was not set up. An idea of Claude Opus (6 Dec 2026), not tried: a variation of Lovejoy's recipe for the pairs of §1 (unit pair, change of base alternating with chain steps, dual pair, lattice step to a = q, chain steps) as the source of a pair whose β is the remainder; v147 gives the α to compare with, and a second route through a generating function in a second variable (Observation M33) (Agarwal–Andrews–Bressoud, *The Bailey lattice* (1987), Lemma 1.2, verified numerically in `psi_star/v105/check_bailey_lattice.py`; also quoted, with a misprint, in Ding–Sun, arXiv:2403.11608; see `library.md`).
2. **Residues.** In the contour integral of v102 the residues inside the contour are the terms of the divergent series; those outside, at t = Q^{−j}, grow like Q^{−j(j−1)/2}, since Φ₀(Q^{−j}s) = (−1)^j Q^{−j(j−1)/2} s^j Φ₀(s)/(Q/s)_j **(derivation)**. Neither sum converges.
3. **Appell–Lerch sums.** The cone sums here have the weight ½(1 + sgn·sgn) of Zwegers' Maass case, not the difference of signs of the mock case, so the formulas that express Hecke-type double sums by Appell–Lerch sums do not apply.
4. **The ternary lattice** (§5): half of the picture.
5. **The period route** (§4): needs the transformation of the six remainders.

So (★) and M11 for k = 2 were open after this session (they are proved in v150, and M11 for every k in v151). What the session adds for a proof: the vector is complete (§3, §4), and M15 is a much stronger test of the rule than M11 was (76 identities, with two independent series for each component).

---

## 7. Numerics

All exact (python-flint), in `psi_star/v105/`.

| script | statement | result |
|---|---|---|
| `components.py 300 3` | Theorem 113, Corollary 9, Observation M15 for k = 2, 3: all 18 components, both families | equal to Q³⁰⁰ |
| `components.py 100 4` | the same for k = 2, 3, 4 (20 more components) | equal to Q¹⁰⁰ |
| `alpha3.py 300`, A | 𝒩⁻_{(3,3)}, 𝒩⁻_{(3,1)} as in §3; (★₃) | equal to Q³⁰⁰ |
| B | Theorem 115, four evaluations | equal to Q³⁰⁰ |
| C | Lemma P84, κ ≤ 45 | hold (compared to Q³⁰⁰) |
| D | the weights as Taylor coefficients of ω at three arguments | hold |
| `audit.py` | the Bailey steps of Theorem 113 one by one (k = 2, 3, j ≤ 3, to q¹⁵⁰); the two bases (J ≤ 6); the sets of Corollary 9 (k ≤ 8) | all hold |
| `ternary.py 60` | Rogers' products P(1,8), P(3,4) as theta series; Lemma P85 on 1000 random points; the two measures on a box | equal to Q³⁰⁰; holds; 6144 points in both supports, none with opposite signs; 6144 only in the first, 6912 only in the second |

In `components.py` the rule uses the lattice values from the cone sums of k = 1 (Theorem 103 of v96) and the three-term relation; the positive side uses the definitions only. The weights φ_α, ψ_m are computed from their definitions (sympy).

---

## 8. Open

1. (★), (★₃) and the analogue for 𝔳_±: Observation M15 for k = 2. The missing step in the form of §4: the transformation of the six remainders below the axis.
2. The check of §4: that the 6 × 2 matrix of Rogers' series times characters intertwines N and W₂.
3. A closed form for φ_α and ψ_m.
4. The collapse for k = 3 (v104 §6 item 4), now for all twelve components.
5. Whether the series of Theorem 113 are known.
6. Independent check of v103 to v105.

---

## 9. Scripts

`psi_star/v105/components.py`, `alpha3.py`, `ternary.py`, `audit.py` (added 3 Dec 2026, log `run_log_audit.txt`), with `run_log.txt` (order 300, k ≤ 3), `run_log_k4.txt` (order 100, k ≤ 4), `run_log_alpha3.txt`, `run_log_ternary.txt`, and `README.md`.
