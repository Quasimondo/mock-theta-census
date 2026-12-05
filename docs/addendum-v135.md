# Mock theta search: addendum v135 (k = 3: the eight pairings with a_κ, b_κ are numerators of characters of M(5,9), proved from Lemma P82 and the q-Gauss sum; Observation M26 (c); joint work with another model)

Session of 5 Dec 2026 (Claude Fable 5.2 with Mario Klingemann, who carried the messages to and from another model, ChatGPT). After `addendum-v134.md` part (c) of Observation M26 of `addendum-v125.md` was the last exact statement about k = 3 without a proof. Who did what: ChatGPT proved the rows 𝔘 and 𝔘° of the table, with the sums D_a and S_a below; that these sums are cases of the q-Gauss sum, the relation between neighbouring weights that gives H_a and K_a, and the rows 𝔙 and 𝔙° are from this session. Everything was computed by hand here and checked with exact series (`psi_star/v135/`). ChatGPT has not seen the rows 𝔙 and 𝔙°.

**Independent check** (Claude Opus, 5 Dec 2026, `psi_star/v135/check_v131_135.py`, own code, exact series in r to r⁴⁰⁰): the six sums of Lemma P108 for a = −6 … 6; the eight entries of Theorem 130 from the definitions of 𝔘, 𝔘°, 𝔙, 𝔙° in v125, with a_κ = Q^κe_κ and b_κ = Q^{κ−1}D_κ from the recurrence of Lemma P88, to r³⁸⁰. All agree; with N(1,2) in place of N(1,1) the first entry fails.

**Check and correction** (5 Dec 2026): ChatGPT checked the rows 𝔙 and 𝔙° and the two three-term relations against the text of Lemma P82 in v104 and found no error. It also pointed out that §0 item 3, §3 Remark 1 and §5 item 3 named Schur's identities as an input quoted from memory, although `addendum-v107.md` proves them (Lemma P88). The three passages are corrected below (the earlier wording is in the git history of this file). The only input of this addendum that is not proved in the repository is the q-Gauss sum.

**Reading by another model** (5 Dec 2026, passed on by Mario Klingemann): ChatGPT read the proofs of `addendum-v131.md` to `addendum-v135.md` as one chain and reported no gap and no correction. For this addendum it names: the six sums of Lemma P108 (the four cases of the q-Gauss sum, the two three-term relations with the substitutions y = Q⁻¹ and y = Q^{−3/2}, the symmetries for negative a) and the eight pairings of Theorem 130 with their shifts, prefactors and exponents, using the sums over all j ∈ ℤ of Lemma P82. It asks that two things stay explicit: Lemma P82 and the q-Gauss sum are inputs of Theorem 130. It read the text in the consolidated document and did not rerun the script. ChatGPT took part in the work of v131, v132, v134 and v135 (see the session lines), so this is a second reading by a participant, not an independent check; the line above about the second instance stands.

Labels: **proved, given X**, **verified** (exact power series to the stated order), **classical, from memory**.

Notation of `docs/blr-components-theorems-v1.md` §0.2 G (v125): |Q| < 1, r = Q^{1/2}; a_κ, b_κ (v103; a_κ = Q^κe_κ, b_κ = Q^{κ−1}D_κ with Schur's polynomials); for a sequence x

  𝔘[x] = Σ_{i≥0} r^{i²−2i}(−r; Q)_i·x_{2i}/(Q)_{2i},  𝔘°[x] = Σ_{i≥0} Q^{i(i−1)/2}(−Q; Q)_i·x_{2i+1}/(Q)_{2i+1},
  𝔙[x] = Σ_{i≥0} r^{i²−4i}(−r; Q)_i·x_{2i+1}/(Q)_{2i},  𝔙°[x] = Σ_{i≥1} Q^{(i²−5i)/2}(−Q; Q)_{i−1}·x_{2i}/(Q)_{2i−1}

(the sums 𝔘, 𝔘°, 𝔙, 𝔙° of Theorem 125 with x_κ in place of u_{−κ}); N(ρ, σ) = Σ_{n∈ℤ} (r^{45n²+(9ρ−5σ)n} − r^{45n²+(9ρ+5σ)n+ρσ}); Π_r = (−r; Q)∞/(Q)∞, Π_Q = (−Q; Q)∞/(Q)∞; 1/(Q)_m = 0 for m < 0, so every sum over i below runs over the i for which both factorials are defined.

---

## 0. Summary

1. **Lemma P108 (proved, given the q-Gauss sum, classical; §1).** Six sums over i with two factorials (Q)_{i−a}(Q)_{i+a} or (Q)_{i−a}(Q)_{i+a+1} in the denominator, for every integer a, in closed form: one, two or four powers of r times Π_r or Π_Q.
2. **Theorem 130 (proved, given Lemma P82 of v104 and the q-Gauss sum; §2).** The table of Observation M26 (c): 𝔘[a] = Π_r·N(1,1), 𝔘[b] = Π_r·r·N(3,1), 𝔘°[a] = Π_Q·Q³·N(4,1), 𝔘°[b] = Π_Q·N(2,1), 𝔙[a] = Π_r·r³·N(4,4), 𝔙[b] = Π_r·N(2,4), 𝔙°[a] = Π_Q·N(1,4), 𝔙°[b] = Π_Q·Q⁻¹·N(3,4).
3. **Observation M26 after this.** (a), (b), (c) are proved: Theorems 126 to 130. The inputs from outside are the q-Gauss sum, the Durfee rectangle identity and the triple product; Schur's two polynomial identities, which enter through Lemma P82, are Lemma P88 of v107. (d), the ranks for k = 4, 5, is numerical.
4. **The same scheme as for k = 2** (Theorems 112, 115): the finite identities of Lemma P82 turn each pairing into a sum over j of differences of the sums of Lemma P108. What is new is the weight (−r; Q)_i or (−Q; Q)_i, which the q-Gauss sum absorbs, and the shifted weights of 𝔙, 𝔙°, which need one relation more.

---

## 1. The six sums

**The q-Gauss sum in the limit (classical, from memory).** Σ_{n≥0} (b; Q)_n·(−1)ⁿQ^{n(n−1)/2}(c/b)ⁿ/((Q)_n(c; Q)_n) = (c/b; Q)∞/(c; Q)∞. (Heine's sum ₂φ₁(A, b; c; Q, c/(Ab)) = (c/A, c/b; Q)∞/(c, c/(Ab); Q)∞ as A → ∞.)

**Lemma P108 (proved, given the q-Gauss sum).** For every integer a:

- (D) Σ_i r^{i²}(−r; Q)_i/((Q)_{i−a}(Q)_{i+a}) = r^{a²}·Π_r;
- (V) Σ_i r^{i²}(−r; Q)_{i+1}/((Q)_{i−a}(Q)_{i+a+1}) = (r^{a²} + r^{(a+1)²})·Π_r;
- (H) H_a := Σ_i r^{i²−2i}(1 − Q^{2i+1})(−r; Q)_i/((Q)_{i−a}(Q)_{i+a+1}) = r⁻¹·(r^{(a−1)²} + r^{a²} + r^{(a+1)²} + r^{(a+2)²})·Π_r;
- (S) S_a := Σ_i Q^{i(i+1)/2}(−Q; Q)_i/((Q)_{i−a}(Q)_{i+a+1}) = Q^{a(a+1)/2}·Π_Q;
- (E) Σ_i Q^{i(i−1)/2}(−Q; Q)_i/((Q)_{i−a}(Q)_{i+a}) = (Q^{a(a−1)/2} + Q^{a(a+1)/2})·Π_Q;
- (K) K_a := Σ_i Q^{i(i−3)/2}(1 − Qⁱ)(−Q; Q)_i/((Q)_{i−a}(Q)_{i+a}) = Q⁻¹·(Q^{(a−1)(a−2)/2} + Q^{a(a−1)/2} + Q^{a(a+1)/2} + Q^{(a+1)(a+2)/2})·Π_Q.

Hence H_a − H_{a+1} = r⁻¹(r^{(a−1)²} − r^{(a+3)²})·Π_r and K_a − K_{a+1} = Q⁻¹(Q^{(a−1)(a−2)/2} − Q^{(a+2)(a+3)/2})·Π_Q.

*Proof.* Both sides of (D), (E), (K) are unchanged under a → −a, and both sides of (V), (H), (S) under a → −a − 1. So let a ≥ 0; the sums run over i ≥ a. Put i = n + a.

(D), (V), (S), (E) (D and S are ChatGPT's). In each case the summand is a factor free of n times (b; Q)_n(−1)ⁿQ^{n(n−1)/2}(c/b)ⁿ/((Q)_n(c; Q)_n):

| | factor free of n | b | c | c/b | value of the sum over n |
|---|---|---|---|---|---|
| (D) | r^{a²}(−r; Q)_a/(Q)_{2a} | −rQ^a | Q^{2a+1} | −r^{2a+1} | (−rQ^a; Q)∞/(Q^{2a+1}; Q)∞ |
| (V) | r^{a²}(−r; Q)_{a+1}/(Q)_{2a+1} | −rQ^{a+1} | Q^{2a+2} | −r^{2a+1} | (−rQ^a; Q)∞/(Q^{2a+2}; Q)∞ |
| (S) | Q^{a(a+1)/2}(−Q; Q)_a/(Q)_{2a+1} | −Q^{a+1} | Q^{2a+2} | −Q^{a+1} | (−Q^{a+1}; Q)∞/(Q^{2a+2}; Q)∞ |
| (E) | Q^{a(a−1)/2}(−Q; Q)_a/(Q)_{2a} | −Q^{a+1} | Q^{2a+1} | −Q^a | (−Q^a; Q)∞/(Q^{2a+1}; Q)∞ |

(for (D): r^{(n+a)²} = r^{a²}·r^{n²+2an} and (−1)ⁿQ^{n(n−1)/2}(−r^{2a+1})ⁿ = r^{n²+2an}; the others in the same way). The products combine to Π_r or Π_Q times 1 for (D), (S), times 1 + rQ^a = 1 + r^{2a+1} for (V), and times 1 + Q^a for (E).

(H). Let F(y) = Σ_i r^{i²}yⁱ(−r; Q)_{i+1}/((Q)_{i−a}(Q)_{i+a+1}), so F(1) is the sum (V). Multiply the summand by (1 − Q^{i−a})(1 − Q^{i+a+1}) = 1 − Qⁱ(Q^{−a} + Q^{a+1}) + Q·Q^{2i}. On one hand this gives F(y) − (Q^{−a} + Q^{a+1})·F(Qy) + Q·F(Q²y). On the other it replaces the factorials by (Q)_{i−1−a}(Q)_{i+a}; with i = m + 1, r^{(m+1)²} = r·r^{m²}Q^m and (−r; Q)_{m+2} = (1 + rQ·Q^m)(−r; Q)_{m+1}, it is r·y·[F(Qy) + rQ·F(Q²y)]. So

  F(y) − (Q^{−a} + Q^{a+1} + r·y)·F(Qy) + Q·(1 − Q·y)·F(Q²y) = 0.

At y = Q⁻¹ the last coefficient vanishes: F(Q⁻¹) = (Q^{−a} + Q^{a+1} + r⁻¹)·F(1). Since (1 − Q^{2i+1})(−r; Q)_i = (1 − rQⁱ)(−r; Q)_{i+1}, H_a = F(Q⁻¹) − r·F(1) = (r^{−2a} + r^{2a+2} + r⁻¹ − r)(r^{a²} + r^{(a+1)²})·Π_r, and the product of the two brackets is r^{(a−1)²−1} + r^{a²−1} + r^{(a+1)²−1} + r^{(a+2)²−1} (the terms ±r^{a²+1} and ±r^{a²+2a+2} cancel).

(K). Let G(y) = Σ_i Q^{i²/2}yⁱ(−Q; Q)_i/((Q)_{i−a}(Q)_{i+a}), so G(Q^{−1/2}) is the sum (E). Multiplying the summand by (1 − Q^{i−a})(1 − Q^{i+a}) gives in the same way

  G(y) − (Q^a + Q^{−a} + Q^{1/2}y)·G(Qy) + (1 − Q^{3/2}y)·G(Q²y) = 0,

and at y = Q^{−3/2}: G(Q^{−3/2}) = (Q^a + Q^{−a} + Q⁻¹)·G(Q^{−1/2}). K_a = G(Q^{−3/2}) − G(Q^{−1/2}) = (Q^a + Q^{−a} + Q⁻¹ − 1)(Q^{a(a−1)/2} + Q^{a(a+1)/2})·Π_Q, and the product is Q^{a(a−3)/2} + Q^{a(a−1)/2−1} + Q^{a(a+1)/2−1} + Q^{a(a+3)/2}. ∎

## 2. The pairings

**Theorem 130 (proved, given Lemma P82 of v104 and the q-Gauss sum; with another model).**

| sum | κ | prefactor | with a_κ | with b_κ |
|---|---|---|---|---|
| 𝔘 | even | Π_r | N(1,1) | r·N(3,1) |
| 𝔘° | odd | Π_Q | Q³·N(4,1) | N(2,1) |
| 𝔙 | odd | Π_r | r³·N(4,4) | N(2,4) |
| 𝔙° | even | Π_Q | N(1,4) | Q⁻¹·N(3,4) |

*Proof.* Lemma P82 gives, with sums over j ∈ ℤ: (E1) a_{2i} = Qⁱ·Σ Q^{10j²+2j}([2i; i−5j] − [2i; i−5j−1]); (E2) b_{2i} = Qⁱ·Σ Q^{10j²+6j}([2i; i−5j−1] − [2i; i−5j−2]); (O1) a_{2i+1} = Q^{i+2}·Σ Q^{10j²+8j}([2i+1; i−5j−1] − [2i+1; i−5j−2]); (O2) b_{2i+1} = Qⁱ·Σ Q^{10j²+4j}([2i+1; i−5j] − [2i+1; i−5j−1]). The double series converge absolutely, so the sum over i can be taken first. Write D_a for the sum (D).

*𝔘 (ChatGPT).* [2i; i−m]/(Q)_{2i} = 1/((Q)_{i−m}(Q)_{i+m}) and r^{i²−2i}Qⁱ = r^{i²}. So 𝔘[a] = Σ_j Q^{10j²+2j}(D_{5j} − D_{5j+1}) = Π_r·Σ_j (r^{45j²+4j} − r^{45j²+14j+1}) = Π_r·N(1,1), and 𝔘[b] = Σ_j Q^{10j²+6j}(D_{5j+1} − D_{5j+2}) = Π_r·Σ_j (r^{45j²+22j+1} − r^{45j²+32j+4}) = Π_r·r·N(3,1).

*𝔘° (ChatGPT).* [2i+1; i−m]/(Q)_{2i+1} = 1/((Q)_{i−m}(Q)_{i+m+1}) and Q^{i(i−1)/2}Qⁱ = Q^{i(i+1)/2}. So 𝔘°[a] = Q²·Σ_j Q^{10j²+8j}(S_{5j+1} − S_{5j+2}) = Π_Q·Σ_j (r^{45j²+31j+6} − r^{45j²+41j+10}) = Π_Q·Q³·N(4,1), and 𝔘°[b] = Σ_j Q^{10j²+4j}(S_{5j} − S_{5j+1}) = Π_Q·Σ_j (r^{45j²+13j} − r^{45j²+23j+2}) = Π_Q·N(2,1).

*𝔙.* [2i+1; i−m]/(Q)_{2i} = (1 − Q^{2i+1})/((Q)_{i−m}(Q)_{i+m+1}) and r^{i²−4i}Qⁱ = r^{i²−2i}. So with (H): 𝔙[b] = Σ_j Q^{10j²+4j}(H_{5j} − H_{5j+1}) = Π_r·Σ_j r^{20j²+8j−1}(r^{(5j−1)²} − r^{(5j+3)²}) = Π_r·Σ_j (r^{45j²−2j} − r^{45j²+38j+8}) = Π_r·N(2,4), and 𝔙[a] = Q²·Σ_j Q^{10j²+8j}(H_{5j+1} − H_{5j+2}) = Π_r·Σ_j r^{20j²+16j+3}(r^{25j²} − r^{(5j+4)²}) = Π_r·r³·Σ_j (r^{45j²+16j} − r^{45j²+56j+16}) = Π_r·r³·N(4,4).

*𝔙°.* [2i; i−m]/(Q)_{2i−1} = (1 − Q^{2i})/((Q)_{i−m}(Q)_{i+m}), (1 − Q^{2i})(−Q; Q)_{i−1} = (1 − Qⁱ)(−Q; Q)_i, and Q^{(i²−5i)/2}Qⁱ = Q^{i(i−3)/2}; the term i = 0, which 𝔙° does not have, vanishes in K_a. So with (K): 𝔙°[a] = Σ_j Q^{10j²+2j}(K_{5j} − K_{5j+1}) = Π_Q·Σ_j Q^{10j²+2j−1}(Q^{(5j−1)(5j−2)/2} − Q^{(5j+2)(5j+3)/2}) = Π_Q·Σ_j (r^{45j²−11j} − r^{45j²+29j+4}) = Π_Q·N(1,4), and 𝔙°[b] = Σ_j Q^{10j²+6j}(K_{5j+1} − K_{5j+2}) = Π_Q·Q⁻¹·Σ_j (r^{45j²+7j} − r^{45j²+47j+12}) = Π_Q·Q⁻¹·N(3,4).

In each line the last step compares with N(ρ, σ): N(1,1), N(3,1), N(4,1), N(2,1) have the exponents 45n² + 4n and 45n² + 14n + 1; 45n² + 22n and 45n² + 32n + 3; 45n² + 31n and 45n² + 41n + 4; 45n² + 13n and 45n² + 23n + 2; N(2,4), N(4,4), N(1,4), N(3,4) have 45n² − 2n and 45n² + 38n + 8; 45n² + 16n and 45n² + 56n + 16; 45n² − 11n and 45n² + 29n + 4; 45n² + 7n and 45n² + 47n + 12. ∎

## 3. Remarks

1. **Inputs.** Lemma P82 is proved in v104 from Schur's two polynomial identities, and these are proved in v107 (Lemma P88). The q-Gauss sum is quoted from memory here; the four sums that use it are verified for −7 ≤ a ≤ 7. Its source was not read.
2. **The mechanism for (H) and (K).** The weights of 𝔙, 𝔙° are one step of Q below those that the q-Gauss sum evaluates. The relation between three neighbouring weights, obtained by multiplying with the two factors that shorten the factorials, has a coefficient that vanishes exactly at this step. The same device, in the variable n, is relation (2) of v133.
3. **What the pairings are for.** As for k = 2 (Theorem 112), they say what the single sums become when the lattice values u_{−κ} are replaced by a_κ or b_κ, the homogeneous parts of v103: numerators of characters of M(5,9) at the nome r. The conjecture (★₃) concerns the remainders 𝒞\*, which this addendum does not touch.
4. **General k.** For k = 2 the model is M(5,7) at the nome Q, for k = 3 it is M(5,9) at the nome Q^{1/2}. The kernels for k ≥ 4 are not known in closed form (v125 §3 (d)).

## 4. Numerics

`psi_star/v135/pairings.py`, log `run_log.txt` (one second). Exact power series in r, compared to r⁹⁹.

| check | range | result |
|---|---|---|
| the six sums of Lemma P108 | −7 ≤ a ≤ 7 | true |
| (E1), (E2), (O1), (O2) of Lemma P82 | κ ≤ 23 | true |
| the eight pairings from the definitions of v125 | to r⁹⁹ | true |

(v125 has the eight pairings to Q¹⁰⁰ with the sums written with u_{−κ}.)

## 5. Open

1. The conjecture (★₃) for k = 3: the three identities for single sums, equivalently the relation for the remainders 𝒞\*.
2. Observation M26 (d) and the kernels for k ≥ 4.
3. The single products of period 28 (v132 §4 Remark 3); the q-Gauss sum proved here or its source read.

## Scripts

`psi_star/v135/pairings.py` (the three groups of checks of §4), `run_log.txt`, `README.md`.
