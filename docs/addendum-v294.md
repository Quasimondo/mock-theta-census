# Mock theta search: addendum v294 (a second, elementary proof of Theorem 342 of v292: a Bailey pair with the pole 1/(1 − q^{2n+1}) turns the Rogers–Ramanujan sum with a pole into a double sum over a cone of the positive form 2N² + 3J², and a change of lattice with a finite check turns that into ½[H(q²)A(q) + G(q²)B(q)]·(q²;q²)_∞; no state integral, no modular form)

Session of 29 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v293.md`. Task: the answer to search request S15 named a change of Bailey pairs (Lovejoy–Osburn, arXiv:1502.00387, Theorem 1.3) as a candidate for a proof of Theorem 342 by q-series, 'not tested'; Mario: 'So when you write "nobody has tested" - should we test it?'

**What came out.** The test works, without their theorem (which I have not seen; literature request L27 asks for it): the Bailey pair can be written down and proved in a few lines, and the rest is a change of variables in a double sum and a check of 3600 residue classes. So Theorem 342 now has two proofs that share nothing: the one of v292 (state integrals below the axis, the valence formula) and this one.

Checked by a second model (note below).

**Independent check** (Claude Opus 5.5, 29 Dec 2026; own script `psi_star/v292/check_v292_v294_opus.py`, log `psi_star/v292/run_log_check_opus.txt`; one script for v292–v294, 23 checks, all pass; the authors' scripts were not used). *Read:* Lemma P420 (a): the reduction to an identity linear in X. Lemma P420 (b): the two rearrangements Σα_rU = Σd_r[U(n, r) − Q^{2r+2}U(n, r + 1)] and Σd_r[…] = ΣU(n, r)(1 − q^{2r+1})(d_r + q^{2r−1}d_{r−1}); e_r − e_{r−1}; and the cancellation of the extra terms by T_{2r+1} = T_{2r} + 2r + 1. Theorem 345: n′ = −n − 1 and the range |J| < 2|N|/3. §4: the map (N, J) ↦ (M, b), and 6M² + b² = 10N² + 15J². All correct. *Tested:* (B3) and Lemma P420 (a), (b), in exact rationals at four values of q, n ≤ 12; the reduced identity of (a), symbolically. Theorem 345 (i), (ii), Lemma P421 and the triple-product forms of θ_G, θ_H, to q⁴⁰⁰. The finite comparison of §4, redone from my own coding of c_L and c_R: 0 mismatches in 3600 classes, 192 of them non-zero; the periods hold; and the lattice sums reproduce the series to q⁴⁰⁰. (B3) was tested at rational q only, not proved here; it and (WBL) are the classical inputs, as the addendum says. **No error found.** One correction in §6 item 2 (inline).


Labels: **proved** (a complete argument is written here), **proved, given …**, **classical** (quoted from memory; the reference is asked for in L27).

## 0. Notation

q with |q| < 1, Q = q². T_j = j(j + 1)/2. S_n = Σ_{j=0}^{2n} q^{T_j} (the partial theta sum 1 + q + q³ + … + q^{n(2n+1)}).

L(q) = Σ_{k≥0} q^{2k²+2k}/((q²;q²)ₖ(1 − q^{2k+1})), as in v292. G, H the Rogers–Ramanujan functions, A, B the false theta functions of v292 §0 (characters χ_A, χ_B modulo 60, odd). θ_G(q) = (q;q)_∞G(q) = Σ_{a∈ℤ} (−1)^a q^{(5a²+a)/2} and θ_H(q) = (q;q)_∞H(q) = Σ_{a∈ℤ} (−1)^a q^{(5a²+3a)/2} (Jacobi's triple product; classical).

Bailey pairs are taken **relative to a = Q with base Q**: for n ≥ r ≥ 0 let U(n, r) = 1/((Q;Q)_{n−r}(Q²;Q)_{n+r}), and U(n, r) = 0 for r > n. A pair (α, β) satisfies βₙ = Σ_{r=0}^{n} α_r·U(n, r).

Two classical facts (from memory; L27):
- **(B3)** the pair α⁰_r = (−1)^r Q^{r(3r+1)/2}(1 − Q^{2r+1})/(1 − Q), β⁰ₙ = 1/(Q;Q)ₙ. *(Reference, from the answer to L27, 30 Dec 2026: Mc Laughlin–Sills–Zimmer, Electron. J. Combin. Dynamic Survey DS15, Example 1 with x = q, read on the page. The name (B3) is right: Slater's paper was obtained later on 30 Dec 2026 and read by the research session on the page, Proc. London Math. Soc. (2) 53 (1951), p. 468, group B: the pair is her B(3); an earlier form of this note said 'very likely B(2)', which was an inference from a survey and wrong.)*;
- **(WBL)** the weak form of Bailey's lemma: Σ_{n≥0} aⁿQ^{n²}βₙ = (1/(aQ;Q)_∞)·Σ_{n≥0} aⁿQ^{n²}αₙ, here with a = Q. *(Reference, L27: Andrews, Pacific J. Math. 114 (1984), Theorem 2, (3.1) with k = 1, p. 273; Bailey, Proc. London Math. Soc. (2) 50 (1949), 1–10.)*

## 1. Statements

**Lemma P420 (a Bailey pair with the pole; proved, given (B3)).**
(a) For all n, r ≥ 0: (1 − q^{2n+1})·[U(n, r) − Q^{2r+2}U(n, r + 1)] = (1 − q^{2r+1})·U(n, r) + q^{2r+1}(1 − q^{2r+3})·U(n, r + 1).
(b) αₙ = (−1)ⁿq^{n²}(1 + q^{2n+1})·Sₙ/(1 − q²) and βₙ = 1/((q²;q²)ₙ(1 − q^{2n+1})) form a Bailey pair relative to a = q² with base q².

**Theorem 345 (L as a double sum over a cone; proved, given Lemma P420 and (WBL)).**
(i) (q²;q²)_∞·L(q) = Σ_{n≥0} (−1)ⁿ q^{3n²+2n}(1 + q^{2n+1})·Σ_{j=0}^{2n} q^{j(j+1)/2} = 1 + q − q⁵ − q⁶ − 2q⁸ − q⁹ − q¹¹ − ….
(ii) The same sum is ½·Σ sg(2N − 3J)·(−1)^{(N−2)/6}·q^{(2N²+3J²−11)/24} over all N ≡ 2 (mod 6) and all odd J. Half of the terms cancel in pairs J ↔ −J; what is left is the sum over the two cones |J| < 2|N|/3, with the sign sg(N)(−1)^{(N−2)/6}.

**Lemma P421 (the double sum is theta times false theta; proved, with a finite check by program).** Σ_{n≥0} (−1)ⁿ q^{3n²+2n}(1 + q^{2n+1})·Sₙ = ½[θ_H(q²)A(q) + θ_G(q²)B(q)].

**Corollary 163 (Theorem 342 of v292 again; proved, given Theorem 345 and Lemma P421).** L(q) = ½[H(q²)A(q) + G(q²)B(q)].

## 2. Proof of Lemma P420

(a) For r > n both sides are 0. For r = n, U(n, n + 1) = 0 and both sides are (1 − q^{2n+1})U(n, n). For r < n, U(n, r + 1) = U(n, r)·(1 − Q^{n−r})/(1 − Q^{n+r+2}); after multiplication by (1 − Q^{n+r+2})/U(n, r) the claim is, with X = Qⁿ,

(1 − qX)(1 − Q^{2r+2}) = (1 − qQ^r)(1 − XQ^{r+2}) + qQ^r(1 − qQ^{r+1})(1 − XQ^{−r}).

Both sides are of degree one in X. Constant terms: 1 − Q^{2r+2} and 1 − qQ^r + qQ^r − q²Q^{2r+1}, equal since q² = Q. Coefficients of X: −q(1 − Q^{2r+2}) and −Q^{r+2} + qQ^{2r+2} − q + q²Q^{r+1}, equal for the same reason. (How it was found: the bracket on the left is the combination for which the factor in n drops out, U(n, r) − Q^{2r+2}U(n, r + 1) = (1 − Q^{2r+2})U(n, r)/(1 − Q^{n+r+2}); the two coefficients on the right are then fixed by two linear equations, and the second one factors because q² = Q.)

(b) Put e_r = (1 − q²)^{−1}·Σ_{j=0}^{2r+1} q^{T_j} for r ≥ 0, e_{−1} = 0, and d_r = (−1)^r q^{r²}e_r. Then:

- e_r − e_{r−1} = (q^{T_{2r}} + q^{T_{2r+1}})/(1 − q²) = q^{2r²+r}(1 + q^{2r+1})/(1 − q²), also for r = 0;
- so d_r + q^{2r−1}d_{r−1} = (−1)^r q^{r²}(e_r − e_{r−1}) (because (r − 1)² + 2r − 1 = r²) = (−1)^r q^{3r²+r}(1 + q^{2r+1})/(1 − q²) = α⁰_r/(1 − q^{2r+1});
- and d_r − Q^{2r}d_{r−1} = (−1)^r q^{r²}[e_r + q^{2r+1}e_{r−1}] (because (r − 1)² + 4r = r² + 2r + 1) = α_r: with (1 − q²)e_r = S_r + q^{T_{2r+1}} and (1 − q²)e_{r−1} = S_r − q^{T_{2r}}, the two extra terms cancel since T_{2r+1} = T_{2r} + 2r + 1.

Now, for fixed n, all sums finite:

Σ_r α_r U(n, r) = Σ_r (d_r − Q^{2r}d_{r−1})U(n, r) = Σ_r d_r·[U(n, r) − Q^{2r+2}U(n, r + 1)].

Multiply by 1 − q^{2n+1} and use (a):

(1 − q^{2n+1})·Σ_r α_r U(n, r) = Σ_r d_r·[(1 − q^{2r+1})U(n, r) + q^{2r+1}(1 − q^{2r+3})U(n, r + 1)] = Σ_r U(n, r)(1 − q^{2r+1})·[d_r + q^{2r−1}d_{r−1}] = Σ_r α⁰_r U(n, r) = 1/(Q;Q)ₙ

by (B3). ∎

**Remark 1.** With a general number c in place of q, the relation (a) reads (1 − cQⁿ)[U(n, r) − Q^{2r+2}U(n, r + 1)] = (1 − cQ^r)U(n, r) + (cQ^r − Q^{2r+2})U(n, r + 1), and the recursion for d_r has no closed solution that I see (the α computed by machine for n ≤ 4 are irregular polynomials in c). The value c = Q^{1/2} is special: the second coefficient factors and the recursion telescopes.

## 3. Proof of Theorem 345

(i) (WBL) with a = Q: Σ Q^{n²+n}βₙ = L(q), and (aQ;Q)_∞ = (Q;Q)_∞/(1 − Q). So (Q;Q)_∞L(q) = (1 − Q)·Σ Q^{n²+n}αₙ = Σ (−1)ⁿ q^{2n²+2n+n²}(1 + q^{2n+1})Sₙ.

(ii) The term with the factor q^{2n+1} is the term of n′ = −n − 1 in the first shape, with the opposite sign: 3n′² + 2n′ = 3n² + 4n + 1 and (−1)^{n′} = −(−1)ⁿ. And Sₙ = ½·Σ_{j=−2n−1}^{2n} q^{T_j}, since T_{−1−j} = T_j. So the sum is ½·Σ_{n∈ℤ} ε(n)(−1)ⁿ q^{3n²+2n}·Σ_{j} q^{T_j}, with ε(n) = 1 for n ≥ 0 and −1 for n < 0, and j over −2n − 1 ≤ j ≤ 2n for n ≥ 0, over 2n + 1 ≤ j ≤ −2n − 2 for n < 0.

Put N = 6n + 2 and J = 2j + 1. Then 3n² + 2n + T_j = (2N² + 3J² − 11)/24, ε(n) = sg(N), and the range of j is in both cases |J| < 2|N|/3 (for n ≥ 0: |J| ≤ 4n + 1 and 2N/3 = 4n + 4/3; for n = −m − 1: |J| ≤ 4m + 1 and 2|N|/3 = 4m + 8/3; J is odd). On this cone sg(2N − 3J) = sg(2N + 3J) = sg(N); outside it the two signs are opposite; and 2N ± 3J is odd, so never 0. Hence the sum is ½·Σ_{N,J} ½[sg(2N − 3J) + sg(2N + 3J)]·(−1)^{(N−2)/6}q^{(2N²+3J²−11)/24}, and the two halves are equal by J ↦ −J. The series converges absolutely (a positive definite form). ∎

## 4. Proof of Lemma P421

**The right side.** 5a² + 3a = ((10a + 3)² − 9)/20 and 5a² + a = ((10a + 1)² − 1)/20; with (b² − 1)/120 and (b² − 49)/120 both products have the exponent (6M² + b² − 55)/120, with M = 10a + 3 or 10a + 1. So

θ_H(q²)A(q) + θ_G(q²)B(q) = Σ_{M∈ℤ, b>0} c_R(M, b)·q^{(6M²+b²−55)/120},

c_R(M, b) = (−1)^{(M−3)/10}χ_A(b) for M ≡ 3 (mod 10), (−1)^{(M−1)/10}χ_B(b) for M ≡ 1 (mod 10), and 0 otherwise. Period 20 in M, 60 in b.

**The left side.** By Theorem 345 (ii) twice the left side is Σ_{N,J} sg(2N − 3J)(−1)^{(N−2)/6}q^{(10N²+15J²−55)/120}. Put

M = N + J, b = 2N − 3J, so that N = (3M + b)/5, J = (2M − b)/5 and **6M² + b² = 10N² + 15J²**.

The pairs (N, J) with N ≡ 2 (mod 6), J odd go to the pairs (M, b) with 5 | 3M + b, (3M + b)/5 ≡ 2 (mod 6), (2M − b)/5 odd; write c⁰_L(M, b) = (−1)^{((3M+b)/5−2)/6} on these and 0 elsewhere. It has period 60 in M and in b (a shift of M by 60 moves N by 36 and J by 24; a shift of b by 60 moves N by 12 and J by −12; the sign depends on N modulo 12). So twice the left side is

Σ_{M, b} sg(b)·c⁰_L(M, b)·q^{(6M²+b²−55)/120} = Σ_{M∈ℤ, b>0} c_L(M, b)·q^{(6M²+b²−55)/120}, c_L(M, b) = c⁰_L(M, b) − c⁰_L(M, −b).

**The comparison.** The exponent is even in M. So the two series agree if

c_L(M, b) + c_L(−M, b) = c_R(M, b) + c_R(−M, b) for all M and all b > 0,

and both sides have period 60 in M and in b. This is a statement about 3600 classes, checked by `psi_star/v294/bailey_proof.py` (check C2; the common value is non-zero on 192 classes, and on 24 classes terms of the left side cancel each other). ∎

**Remark 2 (what the check contains).** The left side lives on a sublattice of index 5 with its own congruences; the right side on M ≡ ±1, ±3 (mod 10) and b prime to 30. That the two supports and signs agree after the two symmetries is the content of the identity; I have not looked for a way to say it without the table.

**Remark 3 (the shape).** Theorem 345 (ii) writes (q²;q²)_∞L(q) as a sum over a cone of a positive definite form, with boundary lines 2N = ±3J: a false theta function of a binary form. The change of lattice turns the cone into a half plane (b > 0) at the cost of the index 5; on the half plane the sum factors into a theta function in M and a false theta function in b.

## 5. Checks

`psi_star/v294/bailey_proof.py` (standard library, 0.4 s, 8 checks, all pass; log `run_log.txt`):

| check | what | result |
|---|---|---|
| A1 | (B3) in exact rational arithmetic at q = 1/3, 2/5, −3/7, n ≤ 14 | equal |
| A2 | Lemma P420 (a) at the same q, 0 ≤ r ≤ n ≤ 14 | equal |
| A3 | Lemma P420 (b) at the same q, n ≤ 14 | equal |
| B1 | Theorem 345 (i) as power series to q⁴⁰⁰ | equal |
| B2 | Theorem 345 (ii) to q⁴⁰⁰ | equal |
| B3 | Lemma P421 to q⁴⁰⁰ | equal |
| C1 | the periods used in §4 | hold |
| C2 | the comparison of §4 on a full period; **part of the proof** | 0 mismatches in 3600 classes |

Before the proof the pair was found by machine: α_n computed from β_n by the inversion formula for n ≤ 5 with sympy, and factored.

## 6. Remarks and open

1. *[Done 29 Dec 2026, Claude Opus 5.5: independent check note at the top; no error.]* Not read by a second model. Places to look at first: the index shifts in §2 (b) (the two rearrangements Σ α_rU = Σ d_r[…] and Σ d_r[…] = Σ U(…)), and in §4 that the symmetrisation in M is the only one needed (it is sufficient, not necessary; the check shows it is enough).
2. **What this changes for v292.** Theorem 342 no longer rests on Theorem 37 of v55, Proposition M, Lemma P6 or the valence formula. In the other direction, v292 §3 can now be read backwards: Theorem 342 (from here) and Theorem 343 of v293 (elementary) are two of its three inputs, so the valence argument becomes a proof of Corollary 161 with fewer assumptions. *[Check instance, 29 Dec 2026: with Theorem 342 known, the valence argument is not needed at all. The second form of Ψ in v292 §4 is then identically 0, so Ψ = 0, and its first form is Corollary 161. The inputs that remain are Lemma P417 (a) (Theorem 37 of v55), Lemma P6 of v53, and Theorem 343 of v293 in place of Lemma P418.]* I have not rewritten v292.
3. **For the Lean session.** This proof needs only finite sums, Jacobi's triple product, (B3) and (WBL), and a decidable finite check; no valence formula. It should be the route for Theorem 342.
4. **The same for the other identities?** Lemma P418 and Corollary 161 (v292) and Theorem 344 (iii) (v293) have sums over a cone of the indefinite form ((j + m)² − 2m²)/2 with 1/(Q;Q)_j; a Bailey-type proof would start from pairs of another kind. **Probe of 29 Dec 2026, 22:37 CET (Mario: 'Would it be worth trying the same route for those?'), negative.** After the inner sum is turned round (m ↦ j − 1 − m), the four cone sums are of Bailey shape: T₀ = Q^{−1/2}·Σ_j Q^{j²}β_j with β_j = (Q;Q)_j^{−1}·Σ_{m<j} Q^{−m(m+1)/2} (relative to a = 1), T₁ = Q^{−3/2}·Σ_j Q^{j²+j}β′_j with β′_j = (Q;Q)_j^{−1}·Σ_{m<j} Q^{−m(m+3)/2} (relative to a = Q), and S₀, S₁ the same with the sign (−1)^{j+m}. I computed α_n from β_n by the inversion formula for n ≤ 5 (sympy), for all four: apart from the factor 1 − Q^{2n} or 1 − Q^{2n+1} each α_n has an irregular factor (for T₀, n = 2: Q³ + Q − 1; n = 3: a polynomial of degree 12 with coefficients between −2 and 2), with no pattern, where the pair of Lemma P420 showed its form at n = 2. So the route of this addendum does not carry over as it stands. That fits the statements: in Lemma P418 and Corollary 161 the cone sums occur only in combinations with G and H, not alone, and for the signed ones the elementary proof (Theorem 343 of v293) goes through a second variable u, not through a Bailey pair. For Corollary 161 and Theorem 344 (iii) the analogue would be a q-difference equation in u for the sum 𝒜 of Corollary 162 (b) (v293 §6 item 3); that is open-ended work, not a test.
5. **Literature.** Whether Lemma P420 is a case of Lovejoy–Osburn's Theorem 1.3, and the exact references for (B3) and (WBL): L27 (extended today). Until it is answered: Lemma P420 is not called new. **Answered 30 Dec 2026: Lemma P420 is known.** Up to the factor 1 − q it is Lovejoy, *A Bailey lattice*, Proc. Amer. Math. Soc. 132 (2004), Theorem 2.3 with k = 1 (equations (2.4), (2.5), p. 1510, read by the research session on the page), in the base q² with a = 1, b = q, applied to the pair βₙ = 1/(Q;Q)ₙ, αₙ = (−1)ⁿQ^{n(3n−1)/2}(1 + Qⁿ) behind the first Rogers–Ramanujan identity (checked there numerically to 10⁻⁴⁰). It is not a case of Lovejoy–Osburn's Theorem 1.3 (base q, from a pair relative to 1 to a pair relative to q). The proof in §2 stays as an independent short proof; in his formula the telescoping of §2 is the quotient (b;Q)_r/(Q/b;Q)_r = 1 at b = q. **The identity of Theorem 345 (i) and Theorem 342 were not found** in Lovejoy–Osburn or in the three papers of Lovejoy that were read. Remark 1 needs one correction, from Opus's proofreading of the paper: the special values are c = ±Q^{1/2}, not only c = Q^{1/2}.
6. Part III (hexagon:2612.11533) prints the identity as unproved in Remark 13.4 (b). A second version could now quote a two-page elementary proof. Mario's decision. *(Decided the same evening: a draft of version 2 with this proof as its Section 14 is in `papers/zfamily-3-other-side/`, README §8.)* *(Version 2 was submitted on 30 Dec 2026 as a revision of hexagon:2612.11533.)*
