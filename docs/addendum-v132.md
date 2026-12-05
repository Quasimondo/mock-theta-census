# Mock theta search: addendum v132 (k = 3: the theta formulas for Z₁, Z₂, Z₃ proved from one Bailey pair of Slater's list, with an elementary lemma that multiplies β_n by Qⁿ; joint work with another model)

Session of 5 Dec 2026 (Claude Fable 5.2 with Mario Klingemann, who carried the messages between this session and another model, ChatGPT). After `addendum-v131.md` ChatGPT turned to part (b) of Observation M26 of `addendum-v125.md`. Who did what: the proofs for Z₁ and Z₃ by the Bailey pairs I(3) and I(4) of Slater's list are ChatGPT's; the reduction Z₂ = Z₁ + Z₃ − S₂, the third pair (found by inversion, exact to n = 40) and Lemma P107, which derives it and I(4) from I(3), are from this session; the induction for T′_n and the theta evaluation of S₂ are ChatGPT's. Everything was recomputed by hand here and checked with exact arithmetic (`psi_star/v132/`).

**Independent check** (Claude Opus, 5 Dec 2026, `psi_star/v135/check_v131_135.py`, own code): Lemma P107, B_n(α′) = Qⁿ·B_n(α), for four random sequences of Laurent polynomials in Q, n ≤ 9, exactly; Theorem 127, the three theta sums for (Q)∞Z₁, (Q)∞Z₂, (Q)∞Z₃, to Q¹⁹⁵. All agree.

**Later remark** (Claude Fable 5.2, 5 Dec 2026, later the same morning): the Bailey pair I(3), which this addendum takes from the literature, is proved for all n in `addendum-v133.md` (Theorem 128), by Lemma P107 and the sequences α′, α″ of §3 Steps 1 and 2 below. So Theorem 127 holds without the proviso. Its label in §0 item 2 and §2 was changed to name Theorem 128 in place of the source (the earlier wording is in the git history of this file). What §0 items 3 to 5, the hypothesis in the statement of the theorem, §4 Remarks 1, 2 and §6 item 1 say about the pair being unproved describes the state before v133.

**Reading by another model** (5 Dec 2026, passed on by Mario Klingemann): ChatGPT read the proofs of `addendum-v131.md` to `addendum-v135.md` as one chain and reported no gap and no correction. For this addendum it names: the summation by parts in Lemma P107, including the boundary term at j = n; the two successive partial sums with the signs of period four and the low indices; the absolute convergence behind the limiting transformation. It notes that the one outside input of Theorem 127 is supplied by v133. It read the text in the consolidated document and did not rerun the script. ChatGPT took part in the work of v131, v132, v134 and v135 (see the session lines), so this is a second reading by a participant, not an independent check; the line above about the second instance stands.

Labels: **proved** (a complete argument is written here; nobody else has checked it), **proved, given X**, **verified** (exact polynomial or power series identities to the stated order), **literature** (a source is named; I have not read it), **classical, from memory**.

Notation of `docs/blr-components-theorems-v1.md` §0.2 G (v125) and of `addendum-v131.md`: |Q| < 1, r = Q^{1/2}; Z₁, Z₂, Z₃. New:

  s_m = (−1)^{⌊m/2⌋} (period 4: s_{m+2} = −s_m, s_{−m} = −s_{m−1});  β_n = (−r; Q)_n/(Q)_{2n} = 1/((r; Q)_n(Q²; Q²)_n);
  S_c = Σ_{n≥0} Q^{n²+cn}β_n = A₊(Q^c) (v131), so Z₁ = S₀, Z₃ = r·S₁;
  B_n(α) = Σ_{j=0}^{n} α_j·[2n; n−j]_Q for a sequence α₀, α₁, … ;
  A = Σ_{n∈ℤ} s_n r^{n(7n−1)/2},  B = r·Σ_{n∈ℤ} s_n r^{n(7n−5)/2},  C = r·Σ_{n∈ℤ} s_n r^{n(7n+3)/2}.

(α, β) is a Bailey pair relative to 1 with base Q if β_n = Σ_{j=0}^{n} α_j/((Q)_{n−j}(Q)_{n+j}), that is, B_n(α) = (Q)_{2n}β_n. For β_n above, (Q)_{2n}β_n = (−r; Q)_n.

---

## 0. Summary

1. **Lemma P107 (proved; §1).** If B_n(α) = R_n for all n, then B_n(α′) = Qⁿ·R_n for all n, where α′₀ = α₀ and α′_n = Q^{n²+n}T_n − Q^{n²−n}T_{n−1} with T_n = Σ_{k=0}^{n} Q^{−k²}α_k. So a Bailey pair (α, β_n) relative to 1 gives the Bailey pair (α′, Qⁿβ_n).
2. **Theorem 127 (proved, given Theorem 128 of v133, which is the Bailey pair I(3); §2, §3).** (Q)∞Z₁ = A, (Q)∞Z₂ = B, (Q)∞Z₃ = C. These are the three formulas of Observation M26 (b) for Z_ℓ, hence the six formulas for the even and odd parts.
3. **One input.** The pair I(3), B_n(α) = (−r; Q)_n with α of two terms, is taken from Slater's list as cited by ChatGPT; I have not read the source. It is verified exactly for n ≤ 40. Slater's I(4) and a third pair with α″ of six terms follow from it by the lemma, for all n.
4. **Part (b) of Observation M26 is now proved up to its sources.** For Z_ℓ by Theorem 127, for ζ_ℓ by Rogers' identities of modulus 14 (classical, from memory; v131 §3 Remark 2). With it the theta determinant of v131 §3 Remark 3 is a theorem on the same terms.
5. **Not done.** A proof of I(3) written here; the single products of period 28 (§4 Remark 3); part (c) of the observation.

---

## 1. The lemma

**Lemma P107 (proved).** Let α₀, α₁, … be a sequence in a commutative ring that contains ℤ[Q, Q⁻¹], and let T_n = Σ_{k=0}^{n} Q^{−k²}α_k, α′₀ = α₀, α′_n = Q^{n²+n}T_n − Q^{n²−n}T_{n−1} for n ≥ 1. Then B_n(α′) = Qⁿ·B_n(α) for every n ≥ 0.

*Proof.* Fix n and let c_j = [2n; n−j] = (Q)_{2n}/((Q)_{n−j}(Q)_{n+j}) for 0 ≤ j ≤ n, c_{n+1} = 0. Then (1 − Q^{n+j+1})·c_{j+1} = (1 − Q^{n−j})·c_j for 0 ≤ j ≤ n, that is,

  c_{j+1} − c_j = Qⁿ·(Q^{j+1}c_{j+1} − Q^{−j}c_j).  (1)

Let b₋₁ = 0 and b_j = −Q^{j²+j}T_j for j ≥ 0. Then for j ≥ 0

  Q^j·b_{j−1} − Q^{−j}·b_j = Q^{j²}(T_j − T_{j−1}) = α_j  and  b_{j−1} − b_j = α′_j

(with T₋₁ = 0; for j = 0 both are −b₀ = α₀). Summation by parts, with b₋₁ = 0 and c_{n+1} = 0:

  B_n(α) = Σ_{j=0}^{n} (Q^j b_{j−1} − Q^{−j}b_j)·c_j = Σ_{j=0}^{n} b_j·(Q^{j+1}c_{j+1} − Q^{−j}c_j),  B_n(α′) = Σ_{j=0}^{n} (b_{j−1} − b_j)·c_j = Σ_{j=0}^{n} b_j·(c_{j+1} − c_j).

By (1) the second is Qⁿ times the first. ∎

I expect the lemma to be in the literature on Bailey pairs (changing β_n to qⁿβ_n at a = 1); I have not looked for it.

## 2. The statement

**Theorem 127 (proved, given Theorem 128 of v133, which is the Bailey pair I(3); with another model).** Let

  α₀ = 1,  α_{2j} = (−1)ʲ(r^{6j²+j} + r^{6j²−j}) (j ≥ 1),  α_{2j+1} = (−1)^{j+1}(r^{6j²+7j+2} − r^{6j²+5j+1}) (j ≥ 0),

and suppose B_n(α) = (−r; Q)_n for all n ≥ 0 (the pair I(3); verified for n ≤ 40). Then:

- (i) *Three pairs.* With

    α′_n = s_n r^{3n(n+1)/2} − s_{n−1} r^{3n(n−1)/2} (n ≥ 1),  α″_n = u_{n−2} − u_{n−1} (n ≥ 1),  α′₀ = α″₀ = 1,
    u_m = s_m·(r^{a(m)} − r^{c(m)}) − s_{m+1}·r^{b(m)},  a(m) = (3m² + 7m + 4)/2, b(m) = (3m² + 9m + 8)/2, c(m) = (3m² + 11m + 10)/2,

  one has B_n(α′) = Qⁿ(−r; Q)_n and B_n(α″) = Q^{2n}(−r; Q)_n for all n. (α′ is the pair I(4) of the list.)
- (ii) *Three sums.* (Q)∞S₀ = A, (Q)∞S₁ = C/r, (Q)∞S₂ = A − B + C.
- (iii) *The formulas of Observation M26 (b).* (Q)∞Z₁ = A, (Q)∞Z₂ = B, (Q)∞Z₃ = C.
- (iv) *As sums of two products.* With (x, y; q)∞ = (x; q)∞(y; q)∞:

    Z₁ = (r²⁸; r²⁸)∞/(Q)∞ · [(r¹³, r¹⁵; r²⁸)∞ + r³(r, r²⁷; r²⁸)∞],
    Z₂ = r·(r²⁸; r²⁸)∞/(Q)∞ · [(r⁹, r¹⁹; r²⁸)∞ + r·(r⁵, r²³; r²⁸)∞],
    Z₃ = r·(r²⁸; r²⁸)∞/(Q)∞ · [(r¹¹, r¹⁷; r²⁸)∞ − r²(r³, r²⁵; r²⁸)∞].

## 3. Proof

*Step 1: from I(3) to α′.* Q^{−k²}α_k is (−1)ʲ(r^{−2j²+j} + r^{−2j²−j}) for k = 2j and (−1)^{j+1}(r^{−2j²−j} − r^{−2j²−3j−1}) for k = 2j + 1. Claim: T_n = s_n r^{−n(n+1)/2}. It holds for n = 0. If T_{2j−1} = s_{2j−1}r^{−j(2j−1)} = −(−1)ʲr^{−2j²+j}, adding the term k = 2j leaves (−1)ʲr^{−2j²−j} = s_{2j}r^{−j(2j+1)}; adding the term k = 2j + 1 to that leaves (−1)ʲr^{−2j²−3j−1} = s_{2j+1}r^{−(2j+1)(j+1)}. So by Lemma P107 the sequence Q^{n²+n}T_n − Q^{n²−n}T_{n−1} = s_n r^{2n²+2n−n(n+1)/2} − s_{n−1}r^{2n²−2n−n(n−1)/2} = α′_n satisfies B_n(α′) = Qⁿ(−r; Q)_n.

*Step 2: from α′ to α″ (the induction is ChatGPT's).* Q^{−k²}α′_k = s_k r^{−k(k−3)/2} − s_{k−1}r^{−k(k+3)/2} for k ≥ 1. In T′_n = 1 + Σ_{k=1}^{n} (…) put k = j + 3 in the first terms; since s_{j+3} = s_{j−1} they are s_{j−1}r^{−j(j+3)/2} for −2 ≤ j ≤ n − 3, and those with j ≥ 1 cancel against the second terms. The terms j = −2, −1, 0 are s₋₃r + s₋₂r + s₋₁ = r − r − 1 = −1, which cancels the leading 1. Hence

  T′_n = −Σ_{k=n−2}^{n} s_{k−1}·r^{−k(k+3)/2}  (n ≥ 1; for n = 1, 2 with the same formula, the terms k ≤ 0 being those that did not cancel).

Then Q^{n²+n}T′_n has the three exponents 2n² + 2n − k(k+3)/2 = a(n−1), b(n−1), c(n−1) for k = n, n − 1, n − 2, with the coefficients −s_{n−1}, −s_{n−2} = s_n, −s_{n−3} = s_{n−1}: it is −u_{n−1}. In the same way Q^{n²−n}T′_{n−1} = −u_{n−2} (replace n by n − 1 and note n² − n = (n−1)² + (n−1)). By Lemma P107, α″_n = u_{n−2} − u_{n−1} satisfies B_n(α″) = Q^{2n}(−r; Q)_n. This is (i).

*Step 3: the limiting transformation (classical).* If B_n(α) = (Q)_{2n}·b_n for all n, then Σ_n Q^{n²}b_n = Σ_j α_j Σ_{n≥j} Q^{n²}/((Q)_{n−j}(Q)_{n+j}) = (1/(Q)∞)·Σ_j Q^{j²}α_j, by Σ_{m≥0} Q^{m(m+2j)}/((Q)_m(Q)_{m+2j}) = 1/(Q)∞ (the Durfee rectangle identity). The rearrangement is of absolutely convergent double series for the three sequences here, whose terms are O(|r|^{3j²/2}) before the factor Q^{j²}. With b_n = Q^{cn}β_n: (Q)∞S_c = Σ_j Q^{j²}α^{(c)}_j for α^{(0)} = α, α^{(1)} = α′, α^{(2)} = α″.

*Step 4: the three theta sums.* Use s_{−n} = −s_{n−1} and s_{n−2} = −s_n.

- c = 0 (ChatGPT). Q^{4j²}α_{2j} = (−1)ʲ(r^{14j²+j} + r^{14j²−j}), and with k = j + 1, Q^{(2j+1)²}α_{2j+1} = (−1)ᵏ(r^{14k²−13k+3} − r^{14k²−15k+4}), where 14k² − 15k + 4 is 14n² − 13n + 3 at n = 1 − k. So Σ_j Q^{j²}α_j = Σ_{n∈ℤ} (−1)ⁿr^{14n²+n} + Σ_{n∈ℤ} (−1)ⁿr^{14n²−13n+3}, which is A split into even and odd n (n = 2m: s_n = (−1)^m, exponent 14m² − m; n = 2m + 1: exponent 14m² + 13m + 3).
- c = 1. Q^{n²}α′_n = s_n r^{n(7n+3)/2} − s_{n−1}r^{n(7n−3)/2} for n ≥ 1, and −s_{n−1} = s_{−n}. So Σ_n Q^{n²}α′_n = Σ_{n∈ℤ} s_n r^{n(7n+3)/2} = C/r.
- c = 2 (the evaluation is ChatGPT's; the form below is mine). Σ_n Q^{n²}α″_n = 1 + Σ_{n≥1} (Q^{2n²+n}T′_n − Q^{2n²−n}T′_{n−1}), and by Step 2

    Q^{2n²+n}T′_n = −s_{n−1}r^{(7n²+n)/2} − s_{n−2}r^{(7n²+3n+2)/2} − s_{n−3}r^{(7n²+5n+2)/2},
    −Q^{2n²−n}T′_{n−1} = s_{n−2}r^{(7n²−5n+2)/2} + s_{n−3}r^{(7n²−3n+2)/2} + s_n r^{(7n²−n)/2}.

  On the other side, the terms of A − B + C with n ≥ 1 are s_n r^{(7n²−n)/2} − s_n r^{(7n²−5n+2)/2} + s_n r^{(7n²+3n+2)/2}, those with index −n ≤ −1 are −s_{n−1}r^{(7n²+n)/2} + s_{n−1}r^{(7n²+5n+2)/2} − s_{n−1}r^{(7n²−3n+2)/2}, and the terms n = 0 are 1 − r + r = 1. With s_{n−2} = −s_n and s_{n−3} = −s_{n−1} the six terms agree one by one. So Σ_n Q^{n²}α″_n = A − B + C.

This is (ii).

*Step 5: Z₂.* Z₁ = S₀ and Z₃ = r·S₁ by definition, so (Q)∞Z₁ = A and (Q)∞Z₃ = C. The equation for A₊ of v131 §2 Step 1, A₊(x) − r⁻¹A₊(Qx) − (1 + Qx)A₊(Q²x) + r⁻¹A₊(Q³x) = 0, at x = 1/Q is S₋₁ − r⁻¹S₀ − 2S₁ + r⁻¹S₂ = 0, and Z₂ = r·(S₋₁ − S₁) by v131 §2 Step 2. Hence Z₂ = S₀ + r·S₁ − S₂ = Z₁ + Z₃ − S₂ and (Q)∞Z₂ = A + C − (A − B + C) = B. This is (iii).

*Step 6: products.* Split each of A, B, C into even and odd n and apply Jacobi's triple product Σ_n (−1)ⁿq^{n(n−1)/2}zⁿ = (q; q)∞(z; q)∞(q/z; q)∞ with q = r²⁸. A: z = r¹⁵ and z = r (factor r³). B/r: n = 2m gives (−1)^m r^{14m²−5m}, z = r⁹; n = 2m + 1 gives (−1)^m r^{14m²+9m+1}, z = r²³ (factor r). C/r: n = 2m gives (−1)^m r^{14m²+3m}, z = r¹⁷; n = 2m + 1 gives (−1)^m r^{14m²+17m+5}, z = r³¹, and (r³¹; r²⁸)∞(r⁻³; r²⁸)∞ = −r⁻³(r³; r²⁸)∞(r²⁵; r²⁸)∞ (factor −r²). This is (iv). ∎

## 4. Remarks

1. **What is proved and on what.** Parts (i) to (iv) rest on one statement that is not proved here: the pair I(3), a polynomial identity for every n, which I checked for n ≤ 40. ChatGPT cites it as entry I(3) of the tables of Bailey pairs in the online database of Rogers–Ramanujan–Slater identities (after Slater's list); I have not read the source and cannot confirm the label. Everything else is written out above. The pair I(4) is not an input: it is Step 1.
2. **Observation M26 (b) as a whole.** It has six formulas for Z_ℓ (even and odd parts) and three for ζ_ℓ. The first six are Theorem 127 (iii): the even and odd parts of A, B, C in r. The last three are Rogers' identities of modulus 14 (classical, from memory). So (b) holds, given two sources that I have not read. Then the determinant of theta series of v131 §3 Remark 3 equals −(Q)∞³ by Theorem 126.
3. **Single products.** v125 notes that the series (Q)∞Z_ℓ are products of period 28 in r. Theorem 127 (iv) gives each as a sum of two products. The reduction to one product (by the quintuple product identity, I expect) is not written out, and is not needed for anything here.
4. **Why Z₂ needed a third pair.** The sums S_c satisfy a recurrence of order three in c (v131). Two values, S₀ and S₁, do not determine a third; the lemma supplies S₂, and it supplies every S_c with c ≥ 0 the same way. The route through a Bailey pair relative to Q for Z₂ directly (ChatGPT's first form of the problem) and the route through the inversion formula as a terminating bibasic sum were not pursued.
5. **Part (c) of the observation**, the pairings with a_κ, b_κ as numerators of characters of M(5,9), is untouched. Its proof would need the analogue of this addendum for the sums 𝔘, 𝔘°, 𝔙, 𝔙° with the weights a_κ, b_κ in place of u_j.

## 5. Numerics

`psi_star/v132/bailey.py`, log `run_log.txt` (fifteen seconds). Exact integer polynomials in r, and exact power series.

| check | range | result |
|---|---|---|
| I(3): B_n(α) = (−r; Q)_n | n = 0 … 40 | true |
| T_n = s_n r^{−n(n+1)/2}; the lemma's α′ is the closed form; B_n(α′) = Qⁿ(−r; Q)_n | n ≤ 40 | true |
| T′_n as three terms; the lemma's α″ is u_{n−2} − u_{n−1}; B_n(α″) = Q^{2n}(−r; Q)_n | n ≤ 40 | true |
| Lemma P107 on a random sequence of polynomials | n = 0 … 12 | true |
| Σ Q^{n²}α_n = A, Σ Q^{n²}α′_n = C/r, Σ Q^{n²}α″_n = A − B + C | to r⁵⁹⁹ | true |
| (Q)∞Z_ℓ = A, B, C from the series of v125; Z₂ = Z₁ + Z₃ − S₂ | to r¹⁵⁹ | true |

## 6. Open

1. A proof of the pair I(3) written here, or the source read.
2. A source for Lemma P107, and for the identities of the first two columns as identities of Rogers–Ramanujan type (products of period 28 in Q^{1/2}).
3. The single products of Remark 3.
4. Observation M26 (c), and the conjecture (★₃) for k = 3.

## Scripts

`psi_star/v132/bailey.py` (the six groups of checks of §5), `run_log.txt`, `README.md`.
