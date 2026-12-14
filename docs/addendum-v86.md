# Mock theta search: addendum v86 (the member y = q for general z: three other sides, permuted by the modular group; the law through the integrals)

Session of 1 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Task: the open items of `addendum-v85.md` §6. Results. (1) General z: the divergent theta series of v85 is summed by Appell–Lerch sums with a direction d, and the rule "the bilateral theta series is 0" holds for all z exactly for the means over d and 1/d (Theorem 87, proved). (2) The law of this member through the integrals is written out, as the limit c₀ → ½ of Theorem Y, and tested on both sides of the axis. Below the axis it does not choose one direction. There are three distinguished solutions, with poles on z ∈ Q^{ℤ+1/2}, −Q^{ℤ+1/2} and Q^ℤ; the law fixes the first and exchanges the other two, and x → x + 1 exchanges the first two and fixes the third (Observations M4, M5; numerical). So the modular group permutes them like the three points of order two. (3) On the lattice z = −qᵏ the three coincide: there the other side is one function, the negative half of the Maass waveform, and it satisfies the law of the integrals. (4) Off the lattice no single other side is established: the mean of the three is the only combination that the whole group respects, but only the second solution has the values of the member at q → 1 as radial limits (Observation M6). (5) The proofs of M1 to M3 of v85 are missing here (M2 is proved in v96, M1 and M3 in v97); I found no short proof and no statement in the literature that I could quote for M1. (6) z = 1: the member is not of the type of z = −1. Scripts and output are in `psi_star/v86/`.

**Independent check** (Claude Opus, 14 Dec 2026, `psi_star/v86/check_v86.py`, own code from `psi_star/v88/check_lib_v88.py`: Appell–Lerch sums, Hi, t_n, Tt, Θ_d and the three solutions from the definitions of the notation; the integrals below the axis by quadrature; 22 to 32 digits, up to 300 digits at Q → 1; nothing from `law_q.py` or the stress-test scripts). (m1), (m2), (m3) ≤ 8·10⁻³³. **Theorem 87** (a), (b), (c) for d = −1, 0.4 + 0.9i, iQ^{1/4} at three ζ, and the equation of Ĝ_d at three z: ≤ 1.4·10⁻³¹; the proof was read. The three solutions agree at z = −Q^k, k = −1 … 2 (≤ 2·10⁻³²) and differ off the lattice (0.9 and 1.3 at z = 0.7 − 0.4i). **Observation M4** at x = 0.3 − 0.6i (a = 0.37 + 0.1i, 0.45 + 0.2i, ½) and x = −0.4 − 0.7i (a = 0.6 − 0.05i, ½ + x), with L typed in from §0 item 4 and ℬ₀′(½) by Cauchy's formula on a circle of radius 0.04 in c₀: Ĝ^{(1)} = L[Ĝ^{(1)}], Ĝ^{(2)} = L[Ĝ^{(3)}], Ĝ^{(3)} = L[Ĝ^{(2)}] to ≤ 6.8·10⁻¹⁸; off the lattice the controls fail by 0.03 to 0.37. So the 10⁻⁷ of the table is the error of the difference quotient, as round 10 found. M4 holds; the proof given for it rests on Theorem 91 of v89, which my check of v89 did not test as such. **Observation M5** at two x and two z: ≤ 2.5·10⁻³³, the six other differences ≥ 0.07. **Observation M6** at Q = e^{−ε}: |Ĝ^{(1)}| at ε = 1/80 is 5.5·10¹², 7.5·10¹¹, 1.2·10²⁰, 1.01 at the four z, as in the table, and Ĝ^{(1)} = Ĝ^{(3)} to all digits; |Ĝ^{(2)} − 1| is 0.02, 0.01, 0.0067 at ε = 1/40, 1/80, 1/120 (about linear in ε), and the quadratic extrapolation to ε = 0 gives 1 to between 6·10⁻⁶ and 4·10⁻⁵. At Q = −e^{−ε}, z = 0.7 − 0.4i: Ĝ^{(1)} = Ĝ^{(2)} = −0.407 + 0.844i at ε = 1/80 (from −0.399 + 0.876i at 1/40), moving towards −0.4 + 0.8i; smaller ε not computed. §5: the three rows of the table on circles (max |𝒢(1; q)| = 16.95, 49.88, 316.4 at |arg q|/2π = 0.091, 0.049, 0.028; max |𝒢(−1; q)| = 8.4, 12.6, 17.8) and the five radial values at ε = 0.0025 agree with the text. Not tested here: the law above the axis of §0 item 3 (it is Theorem 100 of v96). No slips of mine in the mathematics.

**Stress test (round 10)** (Claude Fable 5.2, 2 Dec 2026; report `docs/psi-star-stress-test-v10.md`): nothing violated. Theorem 87, M5, M6 at Q → 1 and the law above the axis were confirmed with own code; M4 holds to 3·10⁻⁴⁰ at 16 points with an eight-point derivative (the 10⁻⁷ here was the error of the five-point quotient). One correction: in §0 item 9 the growth constant at z = 1 is about 0.013 and still falling in the range tested (local slopes 0.0142, 0.0134, 0.0129), not 0.02, which was ε·log(max) at one ε; the maximum lies at arg q ≈ 40ε. Not reached: M6 at Q → −1 and Q → i, and part of M4.

**Stress test (round 12b)** (Claude Fable 5.2, 2 Dec 2026, summarising the tester's report; report `docs/psi-star-stress-test-v12b.md`, scripts `psi_star/stress12b/`): nothing violated; Observation M6 is extended. At the roots Q → −1 and Q → i the solution that tends to the value of the member is Ĝ^{(3)} (to between 6·10⁻⁹ and 10⁻¹¹ at −1 and between 9·10⁻⁷ and 7·10⁻¹⁰ at i, at three z; at z = 2 + 0.5i it has not converged at the ε reached), while Ĝ^{(1)} and Ĝ^{(2)} coincide exactly on these radii. At Q → 1 it is Ĝ^{(2)}, as here, and Ĝ^{(1)} = Ĝ^{(3)}. So at each of the three cusps tested exactly one solution glues to the member, the one fixed by the stabiliser of the cusp, and the other two coincide on the radius: the pattern of §0 item 8 and Remark 2. At −1 the two differ from Ĝ^{(3)} only by a term exponentially small in 1/ε, which is why §0 item 7 found the same limit for all three there. The rest of M4 holds to 1.2·10⁻³⁸ at nine further pairs (x, a); the wrong assignments fail by 0.02 to 1.0. §3 Remark 1 holds as stated: single directions fail by 0.5 to 6.2, the means over {d, 1/d} by 1.4 to 17, for four candidate pairings.

Labels: **proved**, **classical** (quoted from memory, checked numerically here), **derivation** (a limit of a proved formula, not written as a proof), **verified** (numerics to the stated accuracy).

Notation of v85. 𝒢(z; q) = Σ zⁿq^{n(n+1)/2}(q;q)ₙ; on the other side Q = 1/q, B = Q^{1/2}, Hi, t_n, Tt; Theorem 86: for Θr with Θr(ζ) − ζQ^{−3/4}Θr(ζQ^{−1/2}) = 1, the function Ĝ(z) = ½[Hi(−ζ)𝒯̂(ζ) + Hi(ζ)𝒯̂(−ζ)], 𝒯̂ = (Q;Q)∞Θr − Tt, z = −ζ², solves Ĝ(z) = 1 + (z/Q)Ĝ(z/Q) − (z/Q²)Ĝ(z/Q²). New:

- **Appell–Lerch sums.** j(d; B) = (d;B)∞(B/d;B)∞(B;B)∞ and m(x, B, d) = j(d;B)⁻¹·Σ_{r∈ℤ} (−1)^r B^{r(r−1)/2} d^r/(1 − B^{r−1}xd) (the m of v64, v77).
- **Sums of the theta series in a direction.** Θ_d(ζ) = m(−ζQ^{−1/4}, Q^{1/2}, d); 𝒯̂_d, Ĝ_d built from it; for a set D of directions Ĝ_D is the mean of Ĝ_d over d ∈ D.
- **Three sets.** C₁ = {i, −i}, C₂ = {−1}, C₃ = {iQ^{1/4}, −iQ^{−1/4}}; Ĝ^{(k)} = Ĝ_{C_k}.
- **The integrals.** As in v34: x, b = √x, p = e^{−πi/x}, z = e^{2πia}, T = e^{πi(2a−1)/x}, I(u), J(v; w); for a point (a, c₀): w̃ = e^{2πic₀/x}. Below the axis P = 1/p = e^{πi/x} and Q = e^{−2πix}.

---

## 0. Summary

1. **Theorem 87 (proved, given three classical properties of m).** For every direction d ∉ B^ℤ:
   - (a) Θ_d(ζ) − ζQ^{−3/4}·Θ_d(ζQ^{−1/2}) = 1. So Ĝ_d is a meromorphic solution of the equation of 𝒢 at 1/q for all z, with poles at most on z ∈ −d^{−2}Q^{ℤ+1/2}.
   - (b) Θ_d(ζ) + ζ⁻¹Q^{1/4} + ζ⁻²·Θ_{1/d}(1/ζ) = 0. So the mean over d and 1/d satisfies "the bilateral theta series is 0" for every ζ, and at ζ = ±1 it has the values ∓½Q^{1/4} of the rule of v85, whatever d is.
   - (c) 𝒯̂_d(ζ) = Σ_{j≥0} [(−ζ)ʲQ^{j²/4}/(Q;Q)_j]·m(−ζQ^{−(2j+1)/4}, Q^{1/2}, d): a Nahm sum with Appell–Lerch weights, as in Theorem 79 (b) of v82.
2. **Three solutions.** Ĝ^{(1)}, Ĝ^{(2)}, Ĝ^{(3)} have their poles on z ∈ Q^{ℤ+1/2}, −Q^{ℤ+1/2}, Q^ℤ. These are the pole sets of the three sums f_{−Q^{1/2}}, f_{Q^{1/2}}, f₋₁ of F in v79–v84. On the lattice z = −Qᵏ all three equal the Ĝ of v85 (by (b)).
3. **The law above the axis (derivation from Theorem Y′ of v35; verified to 5·10⁻⁸).** With ℬ₀(c₀) = J((a − c₀)/b; w̃) − w̃·I((a − c₀ − 1)/b) + w̃pT·I((a − c₀)/b), which vanishes at c₀ = ½, and a₁ = a − ½:

     𝒢(z; q) = ν₀·{ℬ₀′(½) + (2πi/x)·[−pT·I((a₁−1)/b)·𝒢(−p²T; p²) + p⁴T²·I(a₁/b)·𝒢(−p⁴T; p²)]},

   ν₀ = −(b/2π)·(q;q)∞·e^{−πia + πi/(4x) − πia/x}/(q^{1/8}(p²;p²)∞). The member is its own dual: the same series appears on the right at the nome p². This law is proved in v96 (Theorem 100 there; see §2).
4. **Observation M4 (verified here to 10⁻⁷, the accuracy of the numerical derivative; proved, given Theorem 92 of v90 and Theorem 91 of v89: the Corollary of v89 §4).** Below the axis let L[g] = ν₀^♭·{ℬ₀′(½) + (2πi/x)·[−P⁻¹T·I((a₁−1)/b)·g(−T/P²) + P⁻⁴T²·I(a₁/b)·g(−T/P⁴)]} with ν₀^♭ = −(1/(2πb))·(P²;P²)∞·e^{−πia + πi/(4x) − πia/x}/(q^{1/8}(Q;Q)∞). Then, with the functions on the right taken at the nome P²,

     Ĝ^{(1)} = L[Ĝ^{(1)}],  Ĝ^{(2)} = L[Ĝ^{(3)}],  Ĝ^{(3)} = L[Ĝ^{(2)}]

   at five values of a (two of them on the lattice) and two x. The controls Ĝ^{(2)} = L[Ĝ^{(2)}], Ĝ^{(1)} = L[Ĝ^{(2)}] fail by 0.03 to 0.4 off the lattice.
5. **Observation M5 (verified here to 30 digits; proved, given Theorem 92 of v90: the Corollary of v89 §4).** Under x → x + 1, which leaves Q unchanged and changes Q^{1/4} to −iQ^{1/4}: Ĝ^{(1)} ↔ Ĝ^{(2)}, and Ĝ^{(3)} is unchanged.
6. **The picture.** S acts as the transposition (2 3) and T as (1 2): the modular group permutes the three solutions through its quotient of order six, as it permutes the three points of order two of a curve. For F in v84 the group was smaller and left one sum fixed and exchanged two; here all three are in one orbit. Consequences:
   - On the lattice z = −qᵏ the three coincide. So there the other side is a single function of Q, it is the one of v85 (the negative half of the Maass waveform at z = −1), and it satisfies the law of the integrals (the rows a = ½ and a = ½ + x of M4). In this sense the rule of v85 is what the integrals give. On the lattice the law of M4 has elementary coefficients (v93, Observation M10; 21 digits): with g = (Q^{−11/60}Ĝ(−1), Q^{−59/60}Ĝ(−1/Q)) it reads g(x) = x⁻¹N·g(−1/x) + ψ(x), N = (2/√5)[−s₂, s₁; s₁, s₂], ψ made of kernel integrals only. Since N² = 1, g is ½[ψ(x) + x⁻¹Nψ(−1/x)].
   - Off the lattice, a combination λ₁Ĝ^{(1)} + λ₂Ĝ^{(2)} + λ₃Ĝ^{(3)} with λ₁ + λ₂ + λ₃ = 1 is respected by S if and only if λ₂ = λ₃ and by T if and only if λ₁ = λ₂. Only the mean of all three is respected by both.
7. **Observation M6 (verified).** For Q = e^{−ε} → 1 and z = 0.7 − 0.4i, e^{0.6i}, 2 + 0.5i, −0.5 + 0.3i: Ĝ^{(2)}(z) → 1, the value of the member at q = 1, to 10⁻⁸ and better. Ĝ^{(1)} and Ĝ^{(3)} grow like e^{c/ε} at the first three z (10²³ to 10³⁸ at ε = 1/160) and agree with Ĝ^{(2)} at the fourth. For Q → −1 and z = 0.7 − 0.4i all three have the limit −0.4 + 0.8i, the value of the member at q = −1 (2·10⁻⁵).
8. **What is not settled off the lattice.** The solution that glues to the member at Q^{1/2} → 1 is Ĝ^{(2)}, the one fixed by the stabiliser of that cusp; it is moved by T. The mean of the three is respected by the group and does not glue there. I do not know which, if any, should be called the other side of 𝒢(z; q) for general z. For F the same question was decided by a growth condition (v67, v84); no analogue is examined here.
9. **z = 1.** 𝒢(1; q) has finite radial limits at the roots of unity tested (the finite sums), but on the circle |q| = e^{−ε} its maximum grows like e^{c/ε}, c ≈ 0.02 (17, 50, 316, 7392 at ε = 0.02, 0.01, 0.005, 0.0025), at arg q ≈ 37ε. At z = −1 the maximum is 8, 13, 18, 26. So z = 1 is not a Maass form in disguise; what it is, I do not know.
10. **Still open from v85.** M1, M2, M3 are not proved. For M1 I looked for a statement that the two halves of a Maass cusp form agree at the roots of unity; the text of Li, Ngo and Rhoades that I read treats σ and one Eisenstein case only. For M2 the dual Bailey pair (q → 1/q) leads to a definite quadratic form, not to the cone of P, in agreement with the remark of Bringmann, Lovejoy and Rolen that they found no Bailey pairs.

---

## 1. The sums of the divergent theta series

**(m) (classical; Hickerson and Mortenson, from memory; checked in §6 line 1).** For x, d with d, xd ∉ B^ℤ:

- (m1) m(Bx, B, d) = 1 − x·m(x, B, d);
- (m2) m(x, B, d) = x⁻¹·m(x⁻¹, B, d⁻¹);
- (m3) m(x, B, Bd) = m(x, B, d).

**Theorem 87 (proved, given (m)).** As in §0 item 1.

*Proof.* (a) (m1) with x = −ζB^{−3/2}: m(−ζB^{−1/2}, B, d) = 1 + ζB^{−3/2}·m(−ζB^{−3/2}, B, d), and B^{−3/2} = Q^{−3/4}, −ζB^{−3/2} = −(ζQ^{−1/2})B^{−1/2}. Theorem 86 (c) applies with Λ the set where Θ_d(±ζQ^{−k/2}) are finite. The poles of Θ_d(±ζ) are at ∓ζd ∈ B^{ℤ+1/2}, that is ζ²d² ∈ Q^{ℤ+1/2}.

(b) By (m2) and then (m1): Θ_d(ζ) = −ζ⁻¹B^{1/2}·m(−ζ⁻¹B^{1/2}, B, 1/d) = −ζ⁻¹B^{1/2}·[1 + ζ⁻¹B^{−1/2}·m(−ζ⁻¹B^{−1/2}, B, 1/d)] = −ζ⁻¹Q^{1/4} − ζ⁻²Θ_{1/d}(1/ζ). At ζ = ±1: Θ_d(±1) + Θ_{1/d}(±1) = ∓Q^{1/4}.

(c) Iterating (a): Θ_d(ζ) = Σ_{n<j} ζⁿQ^{−n(n+2)/4} + ζʲQ^{−j(j+2)/4}·Θ_d(ζQ^{−j/2}). Multiply by (−1)ʲQ^{j(j+1)/2}/(Q;Q)_j and sum over j ≥ 0: the left side gives (Q;Q)∞Θ_d(ζ) (Euler), the first term on the right gives Σ_n ζⁿQ^{−n(n+2)/4}t_n = Tt(ζ) (the double series converges absolutely), and the second is the series of (c), because Q^{j(j+1)/2 − j(j+2)/4} = Q^{j²/4}. ∎

*Remarks.*

1. **The rule of v85 for all z.** The bilateral series Σ_{n∈ℤ} ζⁿQ^{−n(n+2)/4} is formally Θ(ζ) + ζ⁻¹Q^{1/4} + ζ⁻²Θ(1/ζ). So (b) says: summing the two halves in the directions d and 1/d makes the bilateral series 0. The directions equal to their inverse modulo B^ℤ are −1 and ±Q^{1/4}; the last two have poles on the lattice.
2. **The three sets.** Ĝ_D has its poles on z ∈ −d^{−2}Q^{ℤ+1/2}, d ∈ D. For C₁, C₂, C₃ this is one set each: Q^{ℤ+1/2}, −Q^{ℤ+1/2}, Q^ℤ. The fourth possibility, −Q^ℤ, is the lattice itself (the directions ±Q^{1/4}).
3. **Differences.** Two solutions Ĝ_d, Ĝ_{d′} differ by (Q;Q)∞·½[Hi(−ζ)h(ζ) + Hi(ζ)h(−ζ)] with h = Θ_d − Θ_{d′}, a quotient of theta functions in ζ. Unlike the sums of F, which differ by multiples of one flat solution (Lemma P51), these differences span both flat solutions.

(Checks: §6 line 1.)

---

## 2. The law above the axis

**Derivation.** In Theorem Y (v34; Theorem Y′ of v35 for the lines) put c₀ = ½ + δ. Then y = q·e^{2πiδ}; the dual parameter is w̃p = e^{2πiδ/x} =: 1 + η; the factor ν contains 1/(pw̃; p²)∞ = −1/(η·(p²;p²)∞) + O(1); and 𝔉(Z, 1 + η; r) = 1 − η·Zr·𝒢(Zr; r) + O(η²) (§1 (b) of v85). The left side of Theorem Y is finite at δ = 0, so the bracket vanishes there, and the terms of first order in δ give the formula of §0 item 3: the derivative of ℬ₀ comes from the integrals, and the two terms with 𝒢 from the dual series at Z = −T and Z = −p²T with r = p².

**Verified.** At x = 0.25 + 0.9i, −0.2 + 1.1i, 0.3 + 0.45i with a = 0.37 + 0.1i, 0.6 − 0.05i, 0.45 + 0.15i: |ℬ₀(½)| ≤ 2·10⁻²⁰, and the two sides agree to 5·10⁻⁹, 5·10⁻⁹, 5·10⁻⁸; ℬ₀′ is a five-point difference quotient with step 0.004 of integrals computed by quadrature with the code of v35.

The derivation is made a proof in v96: the law above the axis of §0 item 3 is Theorem 100 there, the limit of Theorem Y′ of v35 at c₀ = ½, which lies outside the sector Σ(x). On the lattice v96 tested it to 10⁻¹³ with the derivative by Cauchy's formula.

*Remark.* The kernel of J at c₀ = ½ has its poles for k ≥ 0 at the zeros of 1/Φ_b, which is why the residues of the dual series disappear and the dual member is trivial. In the derivative the kernel is squared and the poles return; they carry 𝒢 at the dual point.

---

## 3. The law below the axis

Below the axis the integrals are given by Theorems 37, 38 (the code of v55, v56; the kernel integral for general c₀ needs −½ < Im(c₀ + x/2)/Im x < 3/2, which holds at c₀ = ½). The factor Φ_b(iκ/b) = (Pw̃; P²)∞/(−e^{2πic₀}; Q)∞ has its pole at c₀ = ½ in the denominator now, which gives ν₀^♭. The dual series near the trivial member is taken as 1 − η·Zr·g(Zr) with g an other side of the member at the nome P²; this is the relation (b) of v85 §1 applied to whatever continues the family.

**Observation M4 (verified here; proved, given Theorem 92 of v90 and Theorem 91 of v89: the Corollary of v89 §4).** As in §0 item 4. Table of |Ĝ^{(j)}(z; Q) − L[Ĝ^{(k)}(·; P²)](a)|:

| x | a | 1 → 1 | 2 → 3 | 3 → 2 | control 2 → 2 | \|Ĝ^{(1)} − Ĝ^{(2)}\| |
|---|---|---|---|---|---|---|
| 0.3 − 0.6i | 0.37 + 0.1i | 4·10⁻⁷ | 4·10⁻⁷ | 4·10⁻⁷ | 0.17 | 0.22 |
| | 0.6 − 0.05i | 2·10⁻⁷ | 2·10⁻⁷ | 2·10⁻⁷ | 0.07 | 0.09 |
| | 0.45 + 0.2i | 4·10⁻⁷ | 4·10⁻⁷ | 4·10⁻⁷ | 0.37 | 0.41 |
| | ½ | 3·10⁻⁷ | 3·10⁻⁷ | 3·10⁻⁷ | 3·10⁻⁷ | 10⁻²³ |
| | ½ + x | 3·10⁻⁸ | 3·10⁻⁸ | 3·10⁻⁸ | 3·10⁻⁸ | 10⁻²⁴ |
| −0.4 − 0.7i | 0.37 + 0.1i | 2·10⁻⁷ | 2·10⁻⁷ | 2·10⁻⁷ | 0.09 | 0.15 |
| | 0.6 − 0.05i | 6·10⁻⁸ | 6·10⁻⁸ | 6·10⁻⁸ | 0.04 | 0.06 |
| | 0.45 + 0.2i | 2·10⁻⁷ | 2·10⁻⁷ | 2·10⁻⁷ | 0.16 | 0.24 |
| | ½ | 8·10⁻⁸ | 8·10⁻⁸ | 8·10⁻⁸ | 8·10⁻⁸ | 10⁻²³ |
| | ½ + x | 3·10⁻⁹ | 3·10⁻⁹ | 3·10⁻⁹ | 3·10⁻⁹ | 10⁻²⁵ |

The three differences in a row are equal because the same numerical ℬ₀′ enters; its error is the 10⁻⁷. The values of Ĝ are of size 0.01 to 0.3.

**Observation M5 (verified here; proved, given Theorem 92 of v90: the Corollary of v89 §4).** As in §0 item 5: at x = 0.3 − 0.6i, −0.4 − 0.7i and z = 0.7 − 0.4i, 1.07 + 0.73i, with every fractional power of Q computed from log Q and log Q − 2πi: |Ĝ^{(1)}(x + 1) − Ĝ^{(2)}(x)|, |Ĝ^{(2)}(x + 1) − Ĝ^{(1)}(x)|, |Ĝ^{(3)}(x + 1) − Ĝ^{(3)}(x)| ≤ 9·10⁻³¹; the other six differences are between 0.07 and 0.33.

*Remarks.*

1. **Single directions.** With one direction on each side the law failed in every combination I tried, also for d = i. The means over d and 1/d are needed, that is the rule of Theorem 87 (b). For a general direction I did not find the set that corresponds to it on the dual side (the pole sets suggest α ↦ α/x + ¼ − 1/(4x) for d = e^{2πiα}, and this fails for general α). So the analogue of Theorem 83 of v84 is open here. v89 answers this remark. It derives the law of this member from Theorem 89 of v88 by expanding at c₀ = ½. The functions that satisfy it in every direction are regularised q-Borel sums 𝒰_μ, not the Ĝ_d of this addendum: Ĝ_d = 𝒰_μ + τ(d)·R_μ with μ = d²Q^{1/2}, R_μ a solution of the equation without the 1, and τ(d) = λ_{Q^{1/2}}(d) − ½ − λ_Q(μ), τ(1/d) = −τ(d) (Observation M7 of v89, to 10⁻³¹; proved in v90, Theorem 92). The pairing of directions is α ↦ α/x as for all members, but a single Ĝ_d carries the term τ(d)R_μ, which the law does not preserve; for the three sets the means are 𝒰_μ at the three points of order two.
2. **Why three.** The poles of Ĝ_D in the variable a lie on ½ − 2α − x/2 + ℤ + xℤ. For the law to map a set of directions to a set of the same kind, this point has to be of order two on ℂ/(ℤ + xℤ): 0, ½, x/2, ½ + x/2. The second is the lattice z ∈ −Q^ℤ; the other three are C₃, C₁, C₂ in this order.
3. **Comparison with v84.** There the sums f_{±Q^{1/2}}, f₋₁ of F corresponded to g₋₁, g_R, g_{−R} of the pair, and the law of the pair exchanged two and fixed one. Here the member is its own dual and the full modular group acts: no solution is fixed by the whole group.
4. **Proofs.** M4 should be provable by the method of Theorems 82, 83: the difference equations of the integrals, the flat solutions, and the lattice points. For that the law at the lattice points has to be proved first, which is M1 to M3 in the language of the integrals. M5 is an identity between Appell–Lerch sums at the bases B and −B; I did not look for its proof. Both are proved by another route in v89 and v90; see §7 item 2.

---

## 4. Radial limits at general z

For every z the series of 𝒢(z; q) is a finite sum at a root of unity, so "the same values at the roots of unity" makes sense for all z. (For |q| < 1 the member tends to these values radially at least for small z; at q → 1 the terms stay bounded for |z| < 4.)

**Observation M6 (verified).** Q = e^{−ε}, ε = 1/40, …, 1/224, 360 digits:

| z | lim Ĝ^{(2)} − 1 | \|Ĝ^{(1)}\|, \|Ĝ^{(3)}\| at ε = 1/80 | at ε = 1/160 |
|---|---|---|---|
| 0.7 − 0.4i | 2·10⁻¹⁰ | 5.5·10¹² | 3.1·10²³ |
| e^{0.6i} | 6·10⁻¹⁰ | 7.5·10¹¹ | 6.5·10²¹ |
| 2 + 0.5i | 5·10⁻⁹ | 1.2·10²⁰ | 2.2·10³⁸ |
| −0.5 + 0.3i | 2·10⁻⁹ | 1.01 | 1.00 |

In all rows Ĝ^{(1)} and Ĝ^{(3)} agree with each other to the digits computed. At Q → −1 (ε down to 1/320, 500 digits; session run) and z = 0.7 − 0.4i: Ĝ^{(1)}, Ĝ^{(2)} and a third symmetric mean all tend to −0.39999688 + 0.79998432i against the finite sum −0.4 + 0.8i; at z = e^{0.6i} the difference was 3·10⁻³ at this ε; at z = 2 + 0.5i there was no convergence.

*Remarks.*

1. The differences between the solutions are (Q;Q)∞ times quotients of theta functions; near a root of unity they are exponentially small in some sectors of z and exponentially large in others. At Q → 1 the solution without growth is Ĝ^{(2)}.
2. The stabiliser of the cusp x → 0 acts on the three solutions as STS = (1 3). So the solution that glues there is the one it fixes, and the two it exchanges grow together. By M5 the roles of Ĝ^{(1)} and Ĝ^{(2)} are exchanged at x → 1 (the same Q, the other sign of Q^{1/2}).
3. For the mock members no such test exists, because they have no values at the roots of unity.

---

## 5. z = 1

**Verified.** Radial values of 𝒢(1; q) at q = ζe^{−ε}, ε = 0.0025, against the finite sums at ζ: 1.0025 (1); −0.983 (−1); 4.055 + 1.763i (4 + 1.732i at e^{2πi/3}); 9.657 + 3.106i (9.354 + 2.992i at e^{2πi/5}); 2.661 + 6.080i (2.646 + 5.792i at e^{4πi/5}): convergent, slowly. On circles:

| ε | max \|𝒢(1; q)\| on \|q\| = e^{−ε} | at arg q/2π | max \|𝒢(−1; q)\| |
|---|---|---|---|
| 0.02 | 17.0 | 0.091 | 8.4 |
| 0.01 | 49.9 | 0.049 | 12.6 |
| 0.005 | 316 | 0.028 | 17.9 |
| 0.0025 | 7392 | 0.015 | 25.7 |

(The row ε = 0.0025 and the radial values are from the session; the script computes the first three rows.) So at z = 1 there is exponential growth e^{c/ε}, c ≈ 0.02, along directions that approach q = 1 at a fixed small angle (arg q ≈ 37ε), and none radially. This fits the growth e^{0.19√N} of the coefficients (v85) only roughly (2√c ≈ 0.28). At z = −1 the growth is slower than any exponential, as for a series with bounded mean square of coefficients. The lattice z = qᵏ is spanned by 𝒢(1; q) and 𝒢(q; q) and is of this second kind throughout.

---

## 6. Numerics (`psi_star/v86/run_log.txt`)

| line | statement | result |
|---|---|---|
| 1 | (m1), (m2), (m3) at Q = 0.21 + 0.13i | ≤ 3·10⁻³¹ |
| 1 | Theorem 87 (a), (b), (c), the equation of Ĝ_d at general ζ, the lattice values, for d = −1, 0.4 + 0.9i, iQ^{1/4} | ≤ 3·10⁻³⁰ |
| 1 | Ĝ^{(1)} = Ĝ^{(2)} = Ĝ^{(3)} at z = −1 | ≤ 1·10⁻³⁰ |
| 2 | M5 | ≤ 9·10⁻³¹ |
| 3 | the law above the axis, three points | 4·10⁻⁹, 5·10⁻⁹, 5·10⁻⁸ |
| 4 | M4, ten points; controls | ≤ 4·10⁻⁷; 0.03 … 0.4 |
| 5 | M6 at Q → 1 | as in §4 |
| 6 | §5 (ε = 0.02, 0.01, 0.005; grid of 4001 arguments) | as in §5 |

---

## 7. Open items

1. Which solution, or which mean, is the other side of 𝒢(z; q) off the lattice (§0 item 8). A criterion of the kind of Theorem 54 or Theorem 85 (c) for this member.
2. Proofs: M1 to M3 of v85; M4 (the method of Theorems 82, 83); M5. For M4 and M5 this is done in v88, v89 and v90. v88 proves the law below the axis for every member y ∉ {q, q², …} with q-Borel sums in single directions on both sides (Theorem 89); the member y = q is the limit c₀ → ½ there, where both sides have a pole. v89 derives the law of this member from Theorem 89 by expanding at c₀ = ½ (see §3 Remark 1); given its Observation M7, M4 and M5 are consequences of Theorem 91 of v89. v90 proves M7, Ĝ_d = 𝒰_μ + τ(d)·R_μ (Theorem 92), and with Theorem 91 of v89 this gives M4 (given Theorem 89 of v88) and M5.
3. The law for general directions (§3 Remark 1). Done in v89, with Theorem 92 of v90; see §3 Remark 1.
4. z = 1: the nature of 𝒢(1; q); its asymptotics at q → 1 along tilted directions.
5. The literature: a statement on the two halves of a Maass cusp form at the roots of unity that covers the waveform of Bringmann, Lovejoy and Rolen; work after 2016 on their question.
6. The points of order three of the family.
7. An independent check. For M4 it needs the integrals J, I below the axis for general c₀ (`psi_star/v56/y1_below.py`) and should use other code.

## Scripts

`psi_star/v86/law_q.py` (7 minutes; `up` runs the part above the axis alone; `long` adds Q → −1, 20 minutes), `run_log.txt` (complete output of the short run), `run_log_long.txt` (the session run for Q → −1), `README.md`.
