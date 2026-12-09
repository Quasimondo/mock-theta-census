# Mock theta search: addendum v92 (the member y = q at z = −1: the closed form of v85 for the negative half of the Maass waveform is a double sum; Observation M2 becomes one identity, exact for all coefficients below Q⁶⁰⁰⁰, and is not proved here; it is proved in v96)

Session of 2 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Task: open item 1 of `addendum-v85.md` §6, a proof of Observation M2 there (the closed form for the negative half of the Maass waveform of Bringmann, Lovejoy and Rolen, which those authors ask for). Result: no proof here; the proof is completed in v96. What is proved: the triple sum of v85 is a double sum, the solution of v85 on the lattice has the same shape, and the double sum has five other forms, among them a mean of the partial sums of the divergent series and an Appell–Lerch type function of a second variable. With this, M2 is equivalent to one identity between the cone sum and −½(Q;Q)∞·Σ_{a,b≥1} Q^{ab}/(Q;Q)_{a+b−1}, which holds exactly to Q⁵⁹⁹⁹. Why the usual method (Bailey pairs) does not reach it is explained in §5. Scripts and output are in `psi_star/v92/`.

**Independent check** (Claude Opus, 2 Dec 2026, `psi_star/v92/check_v92.py`, own code from the text, Hi and Tt as in my v85 check; nothing from `forms.py`, `m8.py`, `structure.py`; 40 digits at Q = 0.3 + 0.2i). Theorem 94 (a) at ζ = 0.7 + 0.3i (4·10⁻⁴¹); (b) at k = 0, Ĝ(−1) = ½𝔐 and C(1) = −½(𝔐 + 𝔇) (4·10⁻⁴¹); Theorem 95 (i) (at Q = 0.1 + 0.1i with 2400 digits, because the terms cancel to about |Q|^{(n+1)²}; 7·10⁻⁴³), (ii) with Σw_m = 1, (iii), (iv) (≤ 9·10⁻⁴¹); Theorem 96, F(1) = 𝔐 and the functional equation at x = 1.3 − 0.4i (1.3·10⁻⁴⁰; the series converges for |Q| < |x| < 1/|Q|, so x and xQ must both lie there); Observation M8 exactly as integer power series to Q⁵⁰⁰, with P from the cone sum with weights 1 and ½. Not checked: Theorem 95 (v), Lemma P69 and §5, the companion at k = −1.

*Further check (Claude Opus, 9 Dec 2026, `psi_star/v92/check_further_v92.py`, own code from the text):* Lemma P68 exactly as integer power series to Q¹²⁰ for N ≤ 8 and four L ≥ N each; Lemma P69, every claim (involutions, the action on (X, Y), 3X² − 5Y², the parity of n + ν, the exponent (5Y² − 3X² + 22)/120 of the summand, the fixed points, the sign of Y on 5Y² > 3X², the open cone mapped to |X′| > |Y′|) at all lattice points with |n|, |ν| ≤ 60, and the determinants. §5 and Theorem 95 (v) are still not checked.

Labels: **proved** (a complete argument is written here; it has not been checked by anyone else), **verified** (numerics or exact series to the stated order), **classical** (a known identity, quoted from memory and verified numerically here), **literature** (as quoted in v85).

Notation of v85. |Q| < 1, (Q)ₙ = (Q;Q)ₙ, (Q)∞ = (Q;Q)∞, and 1/(Q)ₙ = 0 for n < 0.

  Hi(ζ) = Σ_{m≥0} (−ζ)^m Q^{(m²+2m)/4}/(Q)_m,  t_k = Σ_{j>k} (−1)ʲ Q^{j(j+1)/2}/(Q)_j,  Tt(ζ) = Σ_{k≥0} ζᵏ Q^{−k(k+2)/4}·t_k,

  C(ζ) = ½[Hi(−ζ)·Tt(ζ) + Hi(ζ)·Tt(−ζ)]  (entire and even in ζ; z = −ζ²),

  P(Q) = Σ_{(n,ν)∈ℤ²} w·(−1)^{n+ν}·Q^{(3ν²+ν)/2 − (5n²+3n)/2},  w = 1, ½, 0 for |10n + 3| <, =, > |6ν + 1|.

P is the candidate of v85 for the negative half of the waveform (the cone sum with Zwegers' weights). Ĝ is the solution of the equation of the member at 1/q that v85 §4 defines on the lattice z = −Qᵏ by "the rule" (the divergent bilateral theta series is set to 0 at ζ = ±1). Observation M2 of v85 says (i) C(1) is the sum over the open cone |10n + 3| < |6ν + 1|, and (ii) the sum over the boundary of the cone is (Q)∞·Σ_{a≥1} Q^{a²}/(Q)_{2a−1} (a classical identity); together P = C(1) + ½·(boundary) = −Ĝ(−1).

New notation.

  𝔐(Q) = (Q)∞·Σ_{a,b≥1} Q^{ab}/(Q)_{a+b−1},  𝔇(Q) = (Q)∞·Σ_{a≥1} Q^{a²}/(Q)_{2a−1}  (the terms a = b of 𝔐),

  h_j = (−1)ʲ Q^{−j(j+1)/2}/(Q)_j,  H_k = Σ_{j=0}^{k} h_j,  Φ_L = Σ_{n=0}^{L} Q^{−n(n+1)}(Q)ₙ.

h_j is the j-th term of the Rogers–Ramanujan series Σ q^{j²+j}/(q;q)_j at q = 1/Q, and Φ_L is the L-th partial sum of 𝒢(−1; q) = Σ (−1)ⁿq^{n(n+1)/2}(q;q)ₙ at q = 1/Q. Both series diverge; only the partial sums are used.

---

## 0. Summary

1. **The triple sum is a double sum (Theorem 94 (a), proved).** For every ζ:

     C(ζ) = −(Q)∞·Σ_{b≥a≥1} ζ^{2(a−1)}·Q^{ab}/(Q)_{a+b−1}.

   The proof is one finite identity (Lemma P68) and Euler's two series.
2. **The solution of v85 on the lattice (Theorem 94 (b), proved).** For k ≥ 0:

     Ĝ(−Qᵏ) = ½(Q)∞·Σ_{a≥1} Q^{k(a−1)}·[Σ_{b≥a} + Σ_{b≥a+1−2k}] Q^{ab}/(Q)_{a+b−1},

   and a similar formula for k < 0. At k = 0: **Ĝ(−1) = ½·𝔐**, and C(1) = −½(𝔐 + 𝔇).
3. **What M2 now says (Corollary 1; Observation M8, verified).** M2 (i) is the statement "open cone = −½(𝔐 + 𝔇)", and with the classical identity M2 (ii) the whole of M2 is

     P(Q) = −½·(Q;Q)∞·Σ_{a,b≥1} Q^{ab}/(Q;Q)_{a+b−1}.

   This holds exactly for all coefficients up to Q⁵⁹⁹⁹ (v85: Q⁴⁰; the check of the second instance: Q⁶⁰). The comparison is made after division by (Q)∞, where the coefficients have up to 82 digits. It is not proved here; it is proved in v96 (Theorem 103 there), given the chain of results listed in v96 §4.
4. **Other forms of 𝔐 (Theorem 95, proved).** (i) the divergent series Σ Q^{−n(n+1)}(Q)ₙ with (Q)ₙ replaced by (Q)ₙ − (Q)∞·Σ_{N≤n} Q^{(n+1)N}/(Q)_N; (ii) the mean Σ_m w_m·Φ_{m−1} of the partial sums of the divergent series with the weights w_m = (Q)∞Q^{m²}/(Q)_m² of the Durfee square, which add up to 1; (iii) Σ_j h_j·D_j with the truncated divisor sums D_j = Σ_{A,B>j} Q^{AB}; (iv) the Lambert series Σ_{A≥1} Q^{A²}·(1 + Q^A)/(1 − Q^A)·H_{A−1}; (v) (Q)∞⁻¹·Σ_m Q^{m²}J_m/(Q)_m with the partial sums J_m of Jacobi's series for (q)∞³ at 1/Q.
5. **A second variable (Theorem 96, proved).** F(x) = Σ_{a,b≥1} x^{a−b}Q^{ab}(Q^{a+b};Q)∞ has F(1) = 𝔐 and constant term 𝔇, and

     F(xQ) = Q·x²·F(x) + Q·x·(Q)∞·[1/(1/x;Q)∞ − 1/(xQ;Q)∞].

   So 𝔐 is the value at x = 1 of a function of Appell–Lerch type: a first-order equation, simple poles at x = Q^{±i}, i ≥ 1. The difference to a true Appell–Lerch sum is that the right side is a difference of two Euler products and not a theta function; accordingly the residues carry the partial sums H_{i−1} of the Rogers–Ramanujan series at 1/Q as an extra factor.
6. **Why Bailey pairs do not apply as they stand (§5; Lemma P69 proved, the rest verified).** The summand of P is invariant under two reflections of the lattice, the two halves of the cone are chambers of the group they generate, and the points with weight ½ are the fixed points. The two boundary lines have determinant 30 in the lattice; for the positive half (the sum of Bringmann, Lovejoy and Rolen) the determinant is 2, and 2 is what a sum Σ_n Σ_{|j|≤n} from a Bailey pair has. Two Bailey pairs that would give M8 in one step were computed; neither has a simple form.
7. **Not done.** A proof of M8 (done in v96, Theorem 103, given the chain of v96 §4; see §7 item 1). Observation M1 (the radial limits) and the identification of P with the negative half in the normalisation of Bringmann, Lovejoy and Rolen are untouched. The companion F₃(1, 1; q) (the lattice point k = −1) was not compared with a cone sum here (done in v93, Observation M9; see §7 item 3).

**For the question of Bringmann, Lovejoy and Rolen** (literature, as quoted in v85 §2: whether the negative coefficients have a q-hypergeometric representation, and its relation to q → q⁻¹): the candidate is now a double sum, −½(Q)∞ΣQ^{ab}/(Q)_{a+b−1}, and by item 4 (ii) it is −½ times a mean of the partial sums of their series F₁(1, 1; q) at q = 1/Q. Both statements rest on M8.

---

## 1. The double sum

**Lemma P68 (proved).** For integers N ≥ 0 and L ≥ N:

  Σ_{m,j≥0, m+j≤L} (−1)ʲ Q^{m(N+1) + j(j+1)/2}/((Q)_m(Q)_j) = (Q)_N.

*Proof.* For |x| small, Σ_m xᵐQ^{m(N+1)}/(Q)_m = 1/(xQ^{N+1};Q)∞ and Σ_j (−x)ʲQ^{j(j+1)/2}/(Q)_j = (xQ;Q)∞ (Euler). The product is (xQ;Q)_N, a polynomial of degree N in x. Its coefficient of xⁿ is the part m + j = n of the sum; it is 0 for n > N. So the sum over m + j ≤ L is the sum of all coefficients, the value (Q;Q)_N at x = 1. ∎

**Theorem 94 (proved).** Let 0 < |Q| < 1.

- (a) For all ζ ∈ ℂ: C(ζ) = −(Q)∞·Σ_{b≥a≥1} ζ^{2(a−1)}·Q^{ab}/(Q)_{a+b−1}.
- (b) For k ≥ 0, with 1/(Q)ₙ = 0 for n < 0:

    Ĝ(−Qᵏ) = ½(Q)∞·Σ_{a≥1} Q^{k(a−1)}·[Σ_{b≥a} + Σ_{b≥a+1−2k}] Q^{ab}/(Q)_{a+b−1}.

  For k < 0:

    Ĝ(−Qᵏ) = (Q)∞·Σ_{a≥1} Σ_{b≥a} Q^{k(a−1)+ab}/(Q)_{a+b−1} − ½(Q)∞·Σ_{a∈ℤ} Σ_{b=a}^{a−2k} Q^{k(a−1)+ab}/(Q)_{a+b−1}.

- (c) C(1) = −½(𝔐 + 𝔇) and Ĝ(−1) = ½·𝔐.

*Proof.* (a) Since t_k = O(Q^{(k+1)(k+2)/2}), the product Hi(−ζ)Tt(ζ) = Σ_{m,k} ζ^{m+k}Q^{(m²+2m−k²−2k)/4}·t_k/(Q)_m converges absolutely, and Hi(ζ)Tt(−ζ) is the same series with the sign (−1)^{m+k}. So C(ζ) = Σ_{N≥0} ζ^{2N}c_N with

  c_N = Σ_{m+k=2N} Q^{(m−N)(N+1)}·t_k/(Q)_m,

because (m − k)(m + k + 2)/4 = (m − N)(N + 1) for m + k = 2N. By Euler's identity t_k = (Q)∞ − Σ_{j≤k} (−1)ʲQ^{j(j+1)/2}/(Q)_j, so

  Q^{N(N+1)}·c_N = (Q)∞·Σ_{m=0}^{2N} Q^{m(N+1)}/(Q)_m − Σ_{m+j≤2N} (−1)ʲQ^{m(N+1)+j(j+1)/2}/((Q)_m(Q)_j).

The second sum is (Q)_N by Lemma P68 with L = 2N, and (Q)_N = (Q)∞/(Q^{N+1};Q)∞ = (Q)∞·Σ_{m≥0} Q^{m(N+1)}/(Q)_m. Hence c_N = −(Q)∞·Σ_{m>2N} Q^{(m−N)(N+1)}/(Q)_m. Put a = N + 1 and b = m − N, so that b ≥ a, (m − N)(N + 1) = ab and m = a + b − 1.

(b) By Theorem 86 (c) of v85, Ĝ(z) = −C(ζ) + ½(Q)∞·[Hi(−ζ)Θr(ζ) + Hi(ζ)Θr(−ζ)], where Θr(ζ) = 1 + c·Θr(ζ′), c = ζQ^{−3/4}, ζ′ = ζQ^{−1/2}, and the rule is Θr(±1) = ∓½Q^{1/4}. Let θ_n(ζ) = ζⁿQ^{−n(n+2)/4} for n ∈ ℤ; then θ₀ = 1, θ_n(ζ) = c·θ_{n−1}(ζ′), and the rule reads Θr(ε) = −½θ_{−1}(ε) for ε = ±1. By induction on k in both directions, for ζ = εQ^{k/2}:

  Θr(ζ) = Σ_{n=0}^{k−1} θ_n(ζ) − ½θ_{k−1}(ζ) (k ≥ 0),  Θr(ζ) = −Σ_{n=k}^{−1} θ_n(ζ) − ½θ_{k−1}(ζ) (k ≤ 0).

At ζ = εQ^{k/2}, θ_n(ζ) = εⁿQ^{n(2k−2−n)/4} is symmetric under n → 2k − 2 − n. So Θr(ζ) = ½Σ_{n=0}^{2k−2} θ_n(ζ) for k ≥ 1 and Θr(ζ) = −½Σ_{n=2k−1}^{−1} θ_n(ζ) for k ≤ 0. Now ½[Hi(−ζ)θ_n(ζ) + Hi(ζ)θ_n(−ζ)] = Σ_{m≡n (2)} ζ^{m+n}Q^{(m²+2m−n²−2n)/4}/(Q)_m, and with m = a + b − 1, n = a − 1 − b the term is ζ^{2(a−1)}Q^{ab}/(Q)_{a+b−1}, as in (a). The window 0 ≤ n ≤ 2k − 2 is a + 1 − 2k ≤ b ≤ a − 1 (then a ≥ 1, because m, n ≥ 0), with the weight ½; together with −C(ζ), which is the sum over b ≥ a with the weight 1, this is the formula for k ≥ 1. For k = 0 the term −½θ_{−1} is the diagonal b = a with the weight −½, which is the same formula. For k < 0 the window 2k − 1 ≤ n ≤ −1 is a ≤ b ≤ a − 2k with the weight −½, and a runs over all integers with a + b − 1 ≥ 0.

(c) The case ζ = 1 of (a) and k = 0 of (b): Σ_{b≥a} = ½(Σ_{a,b} + Σ_{a=b}) by the symmetry of the summand. ∎

*Remarks.*

1. **The convergent part and the divergent part of the image.** In the proof of (a), the terms m ≤ 2N are the part that v85 calls (Q)∞ times the divergent theta series: (Q)∞·Σ_{a≥1} ζ^{2(a−1)}·Σ_{b=1−a}^{a−1} Q^{ab}/(Q)_{a+b−1}, with exponents down to −a(a − 1). The rule of v85 keeps a finite window of it with the weight ½.
2. **Lemma P68 allows every L ≥ N.** The truncation at L = 2N is what the product Hi·Tt gives. Form (i) of Theorem 95 is the truncation at L = N.
3. **The lattice in one formula.** With B = b + k, the exponent k(a − 1) + ab is aB − k, and for k ≥ 0 the weight is ½[1 + s_k(B − a)], where s_k(d) = 1 for d ≥ k, −1 for d ≤ −k, 0 otherwise (and s₀ = sign). So Ĝ(−Qᵏ) = ½Q^{−k}(Q)∞·Σ_{a≥1} Σ_B [1 + s_k(B − a)]·Q^{aB}/(Q)_{a+B−k−1}. v102 writes (b) for all k in one line, u_k = ½Q^{−k}(Q)∞·[Σ_{a,B≥1} − Σ_{a,B≤0}] Q^{aB}/(Q)_{a+B−k−1} (Lemma P80 there, B = b + k), and as a contour integral against Kronecker's theta quotient (Theorem 110 there).

**Corollary 1 (proved; the second sentence given Theorem 118 of v107, which contains the identity M2 (ii) of v85).** Observation M2 (i) of v85 is equivalent to: the sum of (−1)^{n+ν}Q^{(3ν²+ν)/2 − (5n²+3n)/2} over the open cone |10n + 3| < |6ν + 1| equals −½(𝔐 + 𝔇). If the sum over the boundary of the cone is 𝔇, then M2 is equivalent to P = −½𝔐.

*Proof.* Theorem 94 (c); P is the open cone plus one half of the boundary. ∎

(M2 (ii), classical: 𝔇 = Q·(Q²;Q²)∞/(Q⁸, Q¹²; Q²⁰)∞ is Rogers' identity Σ q^{n²+2n}/(q)_{2n+1} = 1/((q;q²)∞(q⁸, q¹²; q²⁰)∞), number 96 in Slater's list, from memory; and the product is the boundary series Q·Σ_m (Q^{15m²+7m} − Q^{15m²+13m+2}). Verified here: both equalities to 60 digits at three Q; 𝔇 = boundary series as power series to Q⁵⁹⁹⁹.)

---

## 2. Forms of 𝔐

**Theorem 95 (proved).** For 0 < |Q| < 1:

- (i) 𝔐 = Σ_{n≥0} Q^{−n(n+1)}·[(Q)ₙ − (Q)∞·Σ_{N=0}^{n} Q^{(n+1)N}/(Q)_N].
- (ii) 𝔐 = Σ_{m≥1} w_m·Φ_{m−1} with w_m = (Q)∞·Q^{m²}/(Q)_m², and Σ_{m≥0} w_m = 1.
- (iii) 𝔐 = Σ_{j≥0} h_j·D_j with D_j = Σ_{A,B>j} Q^{AB}.
- (iv) 𝔐 = Σ_{A≥1} Q^{A²}·(1 + Q^A)/(1 − Q^A)·H_{A−1}, 𝔇 = Σ_{A≥1} Q^{A²}·H_{A−1}, C(1) = −Σ_{A≥1} Q^{A²}·H_{A−1}/(1 − Q^A).
- (v) 𝔐 = (Q)∞⁻¹·Σ_{m≥1} Q^{m²}·J_m/(Q)_m with J_m = Σ_{k=0}^{m−1} (−1)ᵏ(2k + 1)Q^{−k(k+1)/2}.

*Proof.* (i) (Q)ₙ = (Q)∞·Σ_{N≥0} Q^{(n+1)N}/(Q)_N, so the bracket is (Q)∞·Σ_{N>n} Q^{(n+1)N}/(Q)_N; with a = n + 1, b = N − n this is the definition of 𝔐.

(ii) Σ w_m = 1 is the Durfee square identity Σ_m Q^{m²}/(Q)_m² = 1/(Q)∞. For n ≥ 0,

  (Q)ₙ·Σ_{m>n} Q^{m²}/(Q)_m² = Σ_{N>n} Q^{(n+1)N}/(Q)_N.

Both sides are the generating function of the partitions with all parts ≥ n + 1 and at least n + 1 parts. On the right N is the number of parts. On the left m is the side of the Durfee square: Q^{m²}/(Q)_m counts the square with the part to its right, and (Q)ₙ/(Q)_m = 1/(Q^{n+1};Q)_{m−n} counts the part below the square with parts between n + 1 and m; a partition with Durfee square m > n has all parts ≥ n + 1 exactly when the parts below the square are ≥ n + 1. With (i): 𝔐 = Σ_n Q^{−n(n+1)}(Q)ₙ·Σ_{m>n} w_m = Σ_{m≥1} w_m·Σ_{n<m} Q^{−n(n+1)}(Q)ₙ; the double series converges absolutely, its terms being O(|Q|^{m²−n²−n}) with m > n.

(iii) (Q)∞/(Q)_{a+b−1} = (Q^{a+b};Q)∞ = Σ_j (−1)ʲQ^{j(j−1)/2+j(a+b)}/(Q)_j (Euler), and ab + j(a + b) + j(j − 1)/2 = (a + j)(b + j) − j(j + 1)/2. Put A = a + j, B = b + j. The triple series converges absolutely, because D_j = O(Q^{(j+1)²}).

(iv) By (iii), 𝔐 = Σ_{A,B≥1} Q^{AB}·H_{min(A,B)−1} = Σ_A H_{A−1}·[Q^{A²} + 2Σ_{B>A} Q^{AB}], and Q^{A²} + 2Q^{A²+A}/(1 − Q^A) = Q^{A²}(1 + Q^A)/(1 − Q^A). The diagonal alone gives 𝔇 (the same expansion of (Q^{2a};Q)∞), and C(1) = −½(𝔐 + 𝔇).

(v) Theorem 96 (d) below. ∎

*Remarks.*

1. **(ii) as a summation of the divergent series.** Σ_n Q^{−n(n+1)}(Q)ₙ is 𝒢(−1; q) at q = 1/Q, term by term. 𝔐 is a weighted mean of its partial sums with positive weights (for 0 < Q < 1) of total mass 1 − (Q)∞. With M8 the candidate P is −½ of this mean; the factor ½ has no explanation here. v102 explains it (Theorem 110 there, the contour integral of §1 Remark 3): it is the factor that makes the residues of the integrand equal to the terms of the divergent series. For general z the same mean of the partial sums of Σ (−z)ⁿQ^{−n(n+1)}(Q)ₙ is (Q)∞·Σ_{a,b≥1} (−z)^{a−1}Q^{ab}/(Q)_{a+b−1}, an entire function of z; I have not examined whether it solves the equation of the member (the solutions of Theorem 94 (b) weight b < a differently).
2. **(iv) and (iii) contain the Rogers–Ramanujan series at 1/Q.** Its theta series is Σ (−1)ⁿq^{n(5n+3)/2}, which at q = 1/Q has the exponents −(5n² + 3n)/2 of P. I could not turn this into a proof: the partial sums H_k are not sharp partial sums of the theta series. (H_k·(1/Q;1/Q)_k is a polynomial in 1/Q whose coefficients for k ≤ 8 are 0, ±1, with one 2 at k = 6; it agrees with the theta series only up to the power k.)

---

## 3. A second variable

**Theorem 96 (proved).** Let 0 < |Q| < 1 and F(x) = Σ_{a,b≥1} x^{a−b}·Q^{ab}·(Q^{a+b};Q)∞ for |Q| < |x| < |Q|⁻¹.

- (a) The series converges absolutely; F(1/x) = F(x), F(1) = 𝔐, and the constant term of F is 𝔇.
- (b) For 1 < |x| < |Q|⁻¹: F(xQ) = Q·x²·F(x) + Q·x·(Q)∞·[1/(1/x;Q)∞ − 1/(xQ;Q)∞].
- (c) F̃(x) = (1/x;Q)∞·(xQ;Q)∞·F(x) extends to a holomorphic function on ℂ ∖ {0} with

    F̃(xQ) + x·F̃(x) = (Q)∞·[(1/x;Q)∞ − (xQ;Q)∞],  F̃(1/x) = −x·F̃(x),

    F̃(x) = Σ_{k≥0} f_k·(xᵏ − x^{−k−1}),  f_k = (−1)ᵏQ^{−k(k+1)/2}·Σ_{m>k} Q^{m²}·(Q^{m+1};Q)∞.

- (d) F is meromorphic on ℂ ∖ {0} with at most simple poles at x = Q^{±i}, i ≥ 1; F̃(Qⁱ) = (−1)ⁱQ^{i(i−1)/2}·(Q)∞²·H_{i−1} for i ≥ 1; and 𝔐 = F̃′(1)/(Q)∞² = (Q)∞⁻²·Σ_{k≥0} (2k + 1)·f_k, which is form (v) of Theorem 95.

*Proof.* (a) Write |x| = |Q|^{−s} with |s| < 1. Then |x^{a−b}Q^{ab}| = |Q|^{ab−s(a−b)} and ab − s(a − b) ≥ max(a, b)·(1 − |s|), because ab ≥ max(a, b). The rest is the symmetry of the summand and the definitions.

(b) ab + a − b = (a − 1)(b + 1) + 1. With a′ = a − 1 ≥ 0 and b′ = b + 1 ≥ 2,

  F(xQ) = Q·x²·Σ_{a′≥0, b′≥2} x^{a′−b′}Q^{a′b′}(Q^{a′+b′};Q)∞ = Q·x²·[F(x) + Σ_{b≥2} x^{−b}(Q^b;Q)∞ − Σ_{a≥1} x^{a−1}Q^a(Q^{a+1};Q)∞]:

the terms a′ = 0 are new and the terms b′ = 1 are missing. For |y| < 1, Σ_{b≥1} y^b(Q^b;Q)∞ = (Q)∞·Σ_{b≥1} y^b/(Q)_{b−1} = (Q)∞·y/(y;Q)∞. So the first new series is (Q)∞x⁻¹·[1/(1/x;Q)∞ − 1] (it needs |x| > 1) and the second is (Q)∞x⁻¹·[1/(xQ;Q)∞ − 1] (it needs |xQ| < 1).

(c) (1/(xQ);Q)∞ = (1 − 1/(xQ))·(1/x;Q)∞ and (xQ²;Q)∞ = (xQ;Q)∞/(1 − xQ), so F̃(xQ) = −(xQ)⁻¹·(1/x;Q)∞(xQ;Q)∞·F(xQ), and (b) gives the first relation for 1 < |x| < |Q|⁻¹. Its right side is holomorphic on ℂ ∖ {0}, so the relation continues F̃ from the annulus |Q| < |x| < |Q|⁻¹, where it is holomorphic, to ℂ ∖ {0}. The second relation follows from F(1/x) = F(x) and (x;Q)∞(Q/x;Q)∞ = −x·(xQ;Q)∞(1/x;Q)∞. Let F̃ = Σ_{k∈ℤ} f_k xᵏ. For k ≥ 1 the first relation gives Qᵏf_k + f_{k−1} = −(−1)ᵏQ^{k(k+1)/2}(Q^{k+1};Q)∞ (the coefficient of xᵏ in −(Q)∞(xQ;Q)∞). With f_k = (−1)ᵏQ^{−k(k+1)/2}ρ_k this is ρ_{k−1} − ρ_k = Q^{k²}(Q^{k+1};Q)∞. The Laurent series converges for all x ≠ 0, so ρ_k = (−1)ᵏQ^{k(k+1)/2}f_k → 0, and ρ_k = Σ_{m>k} Q^{m²}(Q^{m+1};Q)∞. The second relation gives f_{−k−1} = −f_k.

(d) The zeros of (1/x;Q)∞(xQ;Q)∞ are simple and lie at x = Qⁱ (i ≥ 0) and x = Q^{−i} (i ≥ 1). F̃(1) = Σ f_k·(1 − 1) = 0, and the derivative of (1/x;Q)∞(xQ;Q)∞ at x = 1 is (Q)∞², so F(1) = F̃′(1)/(Q)∞² and F̃′(1) = Σ_{k≥0} (2k + 1)f_k. Inserting f_k and exchanging the sums gives (v). At x = Qⁱ with i ≥ 0, (1/x;Q)∞ = 0, so the first relation of (c) reads F̃(Q^{i+1}) = −QⁱF̃(Qⁱ) − (Q)∞(Q^{i+1};Q)∞, and the formula for F̃(Qⁱ) follows by induction from F̃(1) = 0, because (−1)^{i+1}Q^{i(i+1)/2}(Q)∞²·h_i = −(Q)∞²/(Q)_i. ∎

*Remarks.*

1. **The type.** F̃(xQ) + x·F̃(x) = (given) is the equation of a function of Appell–Lerch type of level 1, and 1/(x(1/x;Q)∞(xQ;Q)∞) is 1/θ₁. The given side is not a theta function but a difference of two Euler products. In the notation of the family: this is the first-order pattern of v29 with a right side from the equation one level down.
2. **The coefficients of F.** The coefficient of x^{2k} is Q^{−k²}·Σ_{i>|k|} Q^{i²}(Q^{2i};Q)∞, a tail of the series for 𝔇; that of x^{2k+1} is Q^{−k²−k} times a tail of (Q)∞·Σ_{i≥0} Q^{i²+i}/(Q)_{2i}, which is again a theta function: it equals (Q, Q⁹, Q¹⁰; Q¹⁰)∞(Q⁸, Q¹²; Q²⁰)∞ (classical: Slater's list, number 99, from memory; verified to 60 digits). So F is "theta function times divergent theta series", made convergent by tails, as in v85. The tails are tails of the q-hypergeometric series, not of the theta series; that is the obstacle of §5.

---

## 4. Observation M8

**Observation M8 (verified here exactly to Q⁵⁹⁹⁹; proved, given Theorem 103 of v96, which is this statement).**

  P(Q) = −½·(Q;Q)∞·Σ_{a,b≥1} Q^{ab}/(Q;Q)_{a+b−1}.

Equivalently, by Theorem 94: P = −Ĝ(−1); the open cone is C(1); M2 of v85.

How it was checked (`m8.py`): the three power series 2P/(Q)∞, (open cone)/(Q)∞ and (boundary)/(Q)∞ are compared with −Σ_{a,b}, −Σ_{a≤b} and Σ_{a=b} of Q^{ab}/(Q)_{a+b−1}, in exact integer arithmetic, for all coefficients up to Q⁵⁹⁹⁹. The coefficients of the right sides are positive and reach 10⁸¹; those of 2P are at most 8 in absolute value in this range, and 55.5 % of them are 0.

What it would give, if proved, together with Theorem 94 and Theorem 95:

- the negative half of the candidate waveform as a double sum, and as −½ times a mean of the partial sums of the positive half at 1/q (the two parts of the question of Bringmann, Lovejoy and Rolen, for F₁(1, 1; q); the identification of P with their negative half and Observation M1 would still be needed);
- M2 of v85, and with it the statement of v85 that the rule on the lattice gives −P at z = −1.

---

## 5. What stands in the way of a proof

**Lemma P69 (proved).** Let X = 10n + 3, Y = 6ν + 1. The maps

  R₁(n, ν) = (−4n − 3ν − 2, 5n + 4ν + 2),  R₂(n, ν) = (−4n + 3ν − 1, −5n + 4ν − 1)

are involutions of ℤ². They act on (X, Y) by R₁: (X, Y) ↦ (−4X − 5Y, 3X + 4Y) and R₂: (X, Y) ↦ (−4X + 5Y, −3X + 4Y), preserve 3X² − 5Y² and the parity of n + ν, and so preserve the summand of P. The fixed points of R₁ are the lattice points with X = −Y, those of R₂ the points with X = Y. On the set 5Y² > 3X² both preserve the sign of Y, and both map the open cone |X| < |Y| into its complement.

*Proof.* The formulas are verified by substitution; the determinants are −1 and the squares are the identity. 3X′² − 5Y′² = 3X² − 5Y² for both, and the exponent of Q is (5Y² − 3X² + 22)/120. n′ + ν′ = n + ν for R₁ and −9n + 7ν − 2 for R₂. If 5Y² > 3X² then 9X² < 16Y², so Y′ = ±3X + 4Y has the sign of Y. For R₂: X′ − Y′ = −(X − Y) and X′ + Y′ = 9Y − 7X, so (X′ − Y′)(X′ + Y′) = (Y − X)(9Y − 7X), which is positive when |X| < |Y| (both factors have the sign of Y); that is |X′| > |Y′|. For R₁ replace X by −X. ∎

*Remarks.*

1. **The cone as a chamber.** R₁R₂ acts on (X, Y) by the matrix (31, −40; −24, 31), the inverse of the square of the automorph (4, 5; 3, 4) of v85 §2 in these coordinates (the unit 4 + √15). The two halves Y > |X| and Y < −|X| of the cone are bounded by the two fixed lines. So the weight ½ of the boundary points in Zwegers' formula is the weight of a fixed point of a reflection. (That the halves are fundamental domains of the group generated by R₁, R₂ on the two components of 5Y² > 3X² is not proved here; it is not used.)
2. **The determinant.** In the lattice of (n, ν) the boundary lines are 5n − 3ν + 1 = 0 and 5n + 3ν + 2 = 0, with primitive normal vectors (5, −3), (5, 3) of determinant 30. The positive half, the sum Σ_{n≥0} Σ_{|ν|≤n} of Bringmann, Lovejoy and Rolen, is bounded by lines with the normal vectors (1, −1), (1, 1) of determinant 2. A Bailey pair with α_n a sum over |j| ≤ n gives a sum of the second kind, and a unimodular change of the summation variables does not change the determinant. So P is not such a sum in any coordinates of its lattice: for fixed ν the window of n has the length 6|ν|/5, and its ends move with period 5. This agrees with the remark of those authors that they found no Bailey pairs for the negative coefficients (literature, as quoted in v85). In the residue classes ν mod 5, n mod 3 the slopes are 1, so P is a sum of 15 sums of the shape of the positive half in the nome Q¹⁵; I did not pursue this, and v93 set this lead aside as well.

**What was tried (verified; `structure.py` parts 2 to 4).**

- *A Bailey pair from Theorem 95 (ii).* M = Σ_m Q^{m²}·β_m with β_m = Φ_{m−1}/(Q)_m² is of the form of the Bailey lemma relative to a = 1, which would give 𝔐 = Σ_r Q^{r²}α_r. The α_r are not sparse: α₁ = 1 + Q, α₂ = Q⁻² + 1 − 2Q − 2Q³, α₃ has 11 terms.
- *The Bailey pair of the cone sum.* Conversely, α_r = −(−1)ʳ[Q^{r(r+1)/2}·2S_r + Q^{r(r−1)/2}·2S_{−r}], with S_ν the window sums of P, has Σ Q^{r²}α_r = −2P. Its β_m·(Q)_{2m} are Laurent polynomials without a visible pattern (2Q + 1; Q⁻¹(2Q⁵ + Q⁴ + 5Q³ + Q² + 3Q + 1); …). The pairing relative to a = Q is no better.
- *The diagonals.* For fixed d = b − a, Σ_a Q^{a(a+d)}/(Q)_{2a+d−1} is a sum of Slater's type with β_n = qⁿ/(aq;q)_{2n} relative to a = Q^{d±1}. For a = 1 and a = q the α_n are single powers or sums of two (−1, −q⁴, q⁴(1 + q⁴), −q⁸ at a = 1), with the period 3 that produces the exponents 15m² of the boundary. For general a the inverse pair, computed symbolically for n ≤ 4, does not factor.
- *Sharp tails against q-hypergeometric tails.* By Remark 2 of §3, 𝔐 is a sum of Q^{−k²} or Q^{−k²−k} times tails of two theta functions in their q-hypergeometric form. A Hecke-type sum has sharp tails of the theta series instead. For 𝔇 = Σ_U χ(U)Q^{(U²+11)/60} (U ≡ 7, 13 modulo 30 with the signs +, −) the difference between the terms |U| ≤ 8k and the first k terms of Σ Q^{i²}(Q^{2i};Q)∞ is not small and has no visible structure (at k = 1 it is Q³ + Q⁴ + Q⁵ − Q⁸ − … − Q¹² + …, runs of equal coefficients).
- *Sylvester's identity* for (Q^{a+b};Q)∞ seemed to give the exponents −(5n² + 3n)/2 at once, but from a misremembered form of the identity (x^{2j} in place of x^j); with the correct form they do not appear. The error was found by a coefficient that did not match (session notes; not in the scripts).

**What a proof would need, as far as I can see.** Either a treatment of the 15 residue classes (Remark 2), each by a Bailey pair in the nome Q¹⁵, together with a dissection of 𝔐; or an identification of F(x) of Theorem 96 with a Hecke-type sum that has a second variable, through the first-order equation; or the theory of the waveform itself (the two halves and their radial limits), which gives M1 but by itself does not give an identity of power series.

---

## 6. Numerics (`psi_star/v92/`)

| line | statement | result |
|---|---|---|
| 1 | Lemma P68, exact rational arithmetic, N ≤ 5, N ≤ L ≤ 2N + 2, Q = 2/7, −3/5 | exact |
| 2 | Theorem 94 (a): C(ζ) from Hi, Tt against the double sum; Q = 0.21 + 0.13i, −0.3 + 0.25i, 0.35; four ζ; 60 digits | ≤ 6·10⁻³⁸ |
| 3 | Theorem 94 (b): Ĝ(−Qᵏ) from the rule of v85 against the double sums, k = −3, …, 4, three Q | ≤ 6·10⁻³⁸ |
| 4 | the three-term relation of the values of line 3, k = −1, …, 4 | ≤ 6·10⁻⁵⁹ |
| 5 | Theorem 94 (c): Ĝ(−1) = 𝔐/2, C(1) = −(𝔐 + 𝔇)/2 | ≤ 2·10⁻³⁷ |
| 6 | Theorem 95 (i)–(v), three Q | ≤ 4·10⁻³⁷ |
| 7 | Theorem 96 (b), (c), (d): the equation of F at one x, F̃ against its Laurent series, the symmetry, F(1), F̃(Qⁱ) for i ≤ 6, the coefficients of x^d for d ≤ 7; two Q | ≤ 3·10⁻³⁷ |
| 8 | 𝔇 against the product and the boundary series, three Q; Slater's product for the odd coefficients of F, two Q | ≤ 3·10⁻⁶¹ |
| 9 | Observation M8 and its two parts (open cone, boundary), exact power series | all coefficients to Q⁵⁹⁹⁹ |
| 10 | Lemma P69 on the box \|n\|, \|ν\| ≤ 60 (14,641 points, 48 on the boundary) | exact |

The errors of lines 2, 3, 5, 6 are the truncation of the double sums at 90 terms (|Q|⁹⁰ ≈ 10⁻³⁷ at the second Q); at the first Q they are below 10⁻⁵⁴.

---

## 7. Open

1. **A proof of M8.** See the end of §5. Done in v93 to v96. v93 set aside the lead of the 15 residue classes. The law of v86 on the lattice is a period relation g(x) = x⁻¹N·g(−1/x) + ψ(x) with the matrix N of the Rogers–Ramanujan functions, N² = 1, which has at most one solution; so M8 and M9 (§7 item 3) are equivalent to the same relation for the two cone sums (Corollary 2 there), the statement of Lewis and Zagier for the two halves of a Maass cusp form. v93 did not prove it; its §4 lists what was missing. v94: with the theorem of Lewis and Zagier (read; extended to vectors in Lemma P71 there), M8 follows from three named inputs (Theorem 97 there); two of them were ours and not complete, one was literature not yet read in the source. v95: that literature input has been read in Bringmann–Lovejoy–Rolen (Zwegers' theorem as quoted there); M8 then follows from the two period relations of our side (Theorem 99 there), which were not complete. v96: both relations are proved there, so M8 is a theorem (Theorem 103 of v96), given the chain of results listed in v96 §4.
2. **M1 of v85** (the radial limits of P are −𝒢(−1; 1/ζ)). With form (i) of Theorem 95 this is now a statement about one series with slowly decaying terms at a root of unity; not examined.
3. **The companion.** Ĝ(−1/Q) (Theorem 94 (b), k = −1) should be minus the negative half belonging to F₃(1, 1; q) = −q·𝒢(−q; q). Its series begins 2Ĝ(−1/Q) = −Q + 2Q² + 3Q³ + 2Q⁴ + 2Q⁵ + Q⁷ − 2Q⁸ − …, with small coefficients, as a Hecke-type sum would have. The cone sum to compare with was not written down. Done in v93: a second identity of the same kind holds for the lattice point k = −1 (Observation M9 there, exact to Q³⁰⁰⁰).
4. **The mean of Theorem 95 (ii) for general z** (Remark 1 of §2).
5. Unchanged: the open items of v85, v86, v89.

---

## 8. Scripts (`psi_star/v92/`)

- `forms.py` (mpmath, 60 digits, 30 seconds): lines 1–8; output `run_log_forms.txt`.
- `m8.py [order]` (python-flint, exact; order 6000: 70 seconds): line 9; output `run_log_m8.txt`.
- `structure.py` (sympy, 30 seconds): line 10; the two Bailey pairs, the pair of the diagonals for general a, and the comparison of the tails of §5; output `run_log_structure.txt`.
- `README.md`.
