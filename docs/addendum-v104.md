# Mock theta search: addendum v104 (for k = 2 the rule of v101 collapses to single sums over the lattice values of k = 1, with Rogers' four series as coefficients; the coefficients 𝒜\*, ℬ\* of v103 are these series times characters of the minimal model M(5,7))

Session of 2 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Task: prove Observation M14 of `addendum-v103.md`. Result: not proved as stated, but reduced to eight identities between theta series, and the structure behind it is proved. The polynomials H_n(2, ℓ) of Bringmann, Lovejoy and Rolen have an explicit expansion in powers of qⁿ whose coefficients are Rogers' series of modulus 20. So the double sum of v101 is a combination of two single sums over the lattice values u_{−κ} (Theorem 111), and Observation M11 for k = 2 becomes two short identities (§2). The coefficients 𝒜\*, ℬ\* of v103 factor as Rogers' series times pairings of the Rogers–Ramanujan recurrence, and these pairings are the characters χ_{r,1}, χ_{r,3} of M(5,7) (Theorem 112, proved from Schur's polynomial identities). So 𝒜\*, ℬ\* are modular functions. That they are single theta series over (Q)∞, which is M14, is the statement of eight theta identities, checked to Q³⁰⁰⁰. Scripts and output are in `psi_star/v104/`.

**Independent check** (Claude Opus, 3 Dec 2026, `psi_star/v106/check_v104_106.py`, one script for v104–v106, own code from the text; nothing from the scripts of v104–v106). Lemma P83 exactly to Q¹⁵⁰⁰. Theorem 111 in its consequence: the collapsed forms with the lattice values u_j (from the double sums of v92, j down to −38) equal the negative cone sums of F₁(2, ℓ) and F₃(2, ℓ), ℓ = 1, 2, exactly to Q¹⁵⁰ (modulo a 31-bit prime); for F₁ this is (★) and M11 again, for F₃ new. Theorem 112: the eight sums with a_κ, b_κ times (Q)∞ are the characters Q^e·N(r, s) of the table, exactly to Q¹⁰⁸⁸. Corollary 8 and the eight identities: see the note in v106. The proofs were read, not checked line by line.

**Later remark** (Claude Fable 5.2, 2 Dec 2026): `addendum-v105.md` tried to prove (★) of §2, without success. It adds the two components with α = 3 (open item 5 of §6 led to them): sums with the weights Q^{(κ−2)²/4}/(Q)_κ, whose pairings are the characters χ_{r,2} of M(5,7), so the three values of the second index are the three values of α. The products in the theta identities of §4 and in (★) are put into one ternary quadratic space there (§5 of v105). `addendum-v106.md` proves the eight theta identities of §4 (Theorem 116 there), so Observation M14 is a theorem. The route is that of Remark 1 of §4; the bound is exactly Q¹⁸⁴³², and since every term is a theta series of a coset of a binary lattice, each term is by itself a form on Γ(840) and no multiplier has to be tracked. `addendum-v107.md` proves Schur's identities of §3 (Lemma P88 there) and Rogers' identities of §4 in the form (Q)∞z = theta series (Theorem 118 there), by Pascal's rule; so Lemma P82, Theorem 112 and Corollary 8 no longer depend on identities quoted from memory, only on Cauchy's summation.

**Later remark** (Claude Fable 5.2, 5 Dec 2026, labels; found by another model, ChatGPT, while checking `addendum-v135.md`): Schur's two polynomial identities, which this addendum quotes from memory, are proved in `addendum-v107.md` (Lemma P88), and Rogers' identities of modulus 20 for z₀₀, z₀₁, z₁₀, z₁₁, in the form (Q)∞z = T_a, are Theorem 118 there. The labels of Lemma P82, Theorem 112 and Corollary 8 now name these in place of the classical sources (the earlier wording is in the git history of this file).

Labels: **proved**, **proved, given …**, **verified** (exact power series to the stated order), **classical (from memory)**.

Notation of v101 to v103: u_j the lattice values of k = 1; T_{2,ℓ} = −Q^{Q(a)}N_a^− for F₁(2, ℓ), T^{(3)}_{2,ℓ} = +Q^{Q(a)}N_a^− for F₃(2, ℓ); R_{2,ℓ}, R^{(3)}_{2,ℓ} the double sums of v101 §1; a_κ, b_κ, c_κ, 𝒜\*, ℬ\*, 𝒞\* of v103; χ = ℓ − 1. [A; B] is the Gaussian binomial in Q, zero unless 0 ≤ B ≤ A. (x)ₙ = (x;Q)ₙ.

Rogers' four series, and four sums over the lattice values:

  z₀₀ = Σ_j Q^{j²}/(Q)_{2j},  z₀₁ = Σ_j Q^{j²+j}/(Q)_{2j+1},  z₁₀ = Σ_j Q^{j²+j}/(Q)_{2j},  z₁₁ = Σ_j Q^{j²+2j}/(Q)_{2j+1};

  𝔲₊ = Σ_{i≥0} Q^{i²−i}·u_{−2i}/(Q)_{2i},  𝔲₋ = Σ_{i≥0} Q^{i²}·u_{−2i−1}/(Q)_{2i+1},
  𝔳₊ = Σ_{i≥1} Q^{(i−1)(i−2)}·u_{−2i}/(Q)_{2i−1},  𝔳₋ = Σ_{i≥0} Q^{(i−1)²}·u_{−2i−1}/(Q)_{2i}.

---

## 0. Summary

1. **Theorem 111 (proved).** As formal power series in Q,

     R_{2,1} = z₀₀·𝔲₊ − z₀₁·𝔲₋,  R_{2,2} = z₁₀·𝔲₋ − Q·z₁₁·𝔲₊,
     R^{(3)}_{2,1} = −Q⁻²·(z₀₀·𝔳₊ − z₀₁·𝔳₋),  R^{(3)}_{2,2} = Q⁻²·(Q·z₁₁·𝔳₊ − z₁₀·𝔳₋).

   The reason: the coefficient of u_{−κ} in R_{2,ℓ} is (−1)^{κ−χ}·Q^{(κ−χ)(κ+χ−2)/4}/(Q)_κ times Σ_s Q^{s²/4+χs/2}/(Q)_s over the s ≥ 0 of the parity of κ − χ, and this sum does not depend on κ.
2. **Lemma P83 (proved).** z₀₀z₁₀ − Q·z₀₁z₁₁ = 1.
3. **Observation M11 for k = 2, restated (proved equivalence).** With Lemma P83, M11 for F₁(2, 1) and F₁(2, 2) together is equivalent to

     Σ_i Q^{i²−i}·u_{−2i}/(Q)_{2i} = z₁₀·T_{2,1} + z₀₁·T_{2,2},  Σ_i Q^{i²}·u_{−2i−1}/(Q)_{2i+1} = Q·z₁₁·T_{2,1} + z₀₀·T_{2,2}.

   Both hold to Q⁴⁰⁰. On the left are the lattice values of k = 1, on the right the two negative cone sums of k = 2 with Rogers' series as coefficients.
4. **Theorem 112 (proved, given Lemma P88 of v107, which proves Schur's two polynomial identities).** The same sums with a_κ or b_κ in place of u_{−κ} are characters of the Virasoro minimal model M(5,7). With N(r, s) = Σ_n (Q^{35n²+(7r−5s)n} − Q^{35n²+(7r+5s)n+rs}):

   | sum | with a_κ | with b_κ |
   |---|---|---|
   | Σ_i Q^{i²−i}·x_{2i}/(Q)_{2i} | N(1,1)/(Q)∞ | Q·N(3,1)/(Q)∞ |
   | Σ_i Q^{i²}·x_{2i+1}/(Q)_{2i+1} | Q⁴·N(4,1)/(Q)∞ | N(2,1)/(Q)∞ |
   | Σ_{i≥1} Q^{(i−1)(i−2)}·x_{2i}/(Q)_{2i−1} | Q²·N(1,3)/(Q)∞ | Q·N(2,4)/(Q)∞ |
   | Σ_i Q^{(i−1)²}·x_{2i+1}/(Q)_{2i} | Q³·N(1,4)/(Q)∞ | Q·N(2,3)/(Q)∞ |

5. **Corollary 8 (proved, given Lemma P88 of v107 (Schur's identities); the product form also given Theorem 118 of v107 (Rogers' identities, as theta series)).** 𝒜\* and ℬ\* are the combinations of item 1 with these characters in place of 𝔲_±, 𝔳_±. For instance, for F₁(2, 1): 𝒜\* = (z₀₀·N(1,1) − Q⁴·z₀₁·N(4,1))/(Q)∞. With Rogers' products for the z, (Q)∞²𝒜\* and (Q)∞²ℬ\* are differences of two products of theta series. So 𝒜\*, ℬ\* are modular functions.
6. **Observation M14, status.** M14 is now equivalent to eight identities of the form P·N − Q^e·P′·N′ = (Q)∞·(theta series of M14), all between theta series and products. They hold to Q³⁰⁰⁰ (`theta_identities.py`). Not proved here; §4 says how a proof would go.
7. **The remainder.** 𝒞\* has the same shape with c_κ: for F₁(2, 1), 𝒞\* = z₀₀·Σ_i Q^{i²−i}c_{2i}/(Q)_{2i} − z₀₁·Σ_i Q^{i²}c_{2i+1}/(Q)_{2i+1}. Not examined further.

---

## 1. The collapse

**Theorem 111 (proved).** The four formulas of §0 item 1 hold in ℚ[[Q]].

*Proof.* By v101 §1, R_{2,ℓ} = Σ_{m≥0} [Q^{m²+(χ−1)m}/(Q)_c]·Σ_{j=0}^{c} (−1)ʲ[c; j]·Q^{j(j+1)/2−mj}·u_{j−c}, c = 2m + χ. Put κ = c − j and s = j. Then [c; s]/(Q)_c = 1/((Q)_s(Q)_κ), and with m = (s + κ − χ)/2 the exponent is

  m² + (χ − 1)m − ms + s(s+1)/2 = (κ − χ)(κ + χ − 2)/4 + s²/4 + χs/2,

because m² − ms = ((κ − χ)² − s²)/4. For fixed κ ≥ 0 the pairs (m, s) with m ≥ 0, s = 2m + χ − κ ≥ 0 are exactly the s ≥ 0 with s ≡ κ − χ mod 2, and (−1)ˢ = (−1)^{κ−χ}. So the coefficient of u_{−κ} is

  h_κ = (−1)^{κ−χ}·Q^{(κ−χ)(κ+χ−2)/4}/(Q)_κ · Σ_{s≥0, s≡κ−χ (2)} Q^{s²/4+χs/2}/(Q)_s.

The exponent of every term is at least −¼ and tends to infinity with κ + s, and the u_{−κ} are power series, so every power of Q receives finitely many terms and the double sum may be summed by κ first. For χ = 0: the sum over even s is z₀₀ and that over odd s is Q^{1/4}z₀₁; (κ)(κ−2)/4 is i² − i at κ = 2i and i² − ¼ at κ = 2i + 1. For χ = 1: the sum over even s is z₁₀, over odd s it is Q^{3/4}z₁₁; (κ−1)²/4 is i² − i + ¼ at κ = 2i and i² at κ = 2i + 1. This gives the first two formulas.

For F₃, v101 gives R^{(3)}_{2,ℓ} = −Σ_m [Q^{mc−m²}/(Q)_c]·Σ_{j=0}^{c} (−1)ʲ[c; j]·Q^{j(j−1)/2+(2−m)j−c−1}·u_{j−c−1} with c = 2m + χ − 1 ≥ 0. Put κ = c + 1 − j ≥ 1, s = j; [c; s]/(Q)_c = 1/((Q)_s(Q)_{κ−1}), m = (s + κ − χ)/2, and the exponent is ((κ − 3)² − (χ − 1)² − 8)/4 + s²/4 + χs/2. So the coefficient of u_{−κ} is −(−1)^{κ−χ}·Q^{((κ−3)²−(χ−1)²−8)/4}/(Q)_{κ−1} times the same sum over s, and (κ − 3)²/4 is (i−1)(i−2) + ¼ at κ = 2i and (i−1)² at κ = 2i + 1. ∎

*Remarks.*

1. **In the language of v102.** The kernel is Ĥ_{2,ℓ}(x) = Σ_κ h_κx^κ, an explicit entire function: its even and odd parts are those of Σ_κ Q^{(κ−1)²/4}x^κ/(Q)_κ, multiplied by Rogers' series. It satisfies Q²Ĥ(x/Q) − (x² + Q + Q²)Ĥ(x) + Q·Ĥ(Qx) = 0 (from h_κ(1 − Q^{κ−1})(1 − Q^κ) = Q^{κ−2}h_{κ−2}).
2. **The polynomials themselves.** At q = 1/Q, H_n(2, 1; 0; 1/Q) = Q^{−n²−n}·e_{2n+2}(Q), where e_κ are Schur's polynomials (a_κ = Q^κe_κ): the substitution r = n − m turns Σ_m q^{m²+m}[n+m; 2m] into Σ_r q^{(n−r)(n−r+1)}[2n−r; r]. So the polynomial of level k = 2 is the Rogers–Ramanujan polynomial of level k = 1 at the inverse base **(derivation**, with e_κ = Σ_r Q^{r²+r}[κ−2−r; r] for κ ≥ 2 and [A; B] at 1/q equal to q^{−B(A−B)}[A; B]; checked by hand at n = 1**)**.
3. The same computation on the positive side gives F₁(2, ℓ; q) as two single sums over the values 𝒢(−q^κ; q) with coefficients of Rogers' type in q. Not written out or verified.

---

## 2. The determinant, and M11 for k = 2

**Lemma P83 (proved).** Let r = Q^{1/2}, ω(x) = Σ_{s≥0} Q^{s²/4}xˢ/(Q)_s, and let E, O be its even and odd parts in x. Then E(x)·E(rx) − O(x)·O(rx) = 1 for all x. At x = 1: z₀₀z₁₀ − Q·z₀₁z₁₁ = 1.

*Proof.* Σ_s Q^{s²/4}xˢ(1 − Qˢ)/(Q)_s = Σ_{s≥1} Q^{s²/4}xˢ/(Q)_{s−1} = x·Q^{1/4}·ω(rx), so ω(x) − ω(Qx) = xQ^{1/4}ω(rx). Its even and odd parts: E(x) = E(Qx) + xQ^{1/4}O(rx), O(x) = O(Qx) + xQ^{1/4}E(rx). Let C(x) = E(x)E(rx) − O(x)O(rx). Inserting both, C(x) = E(Qx)E(rx) − O(Qx)O(rx) = C(rx). So C(x) = C(rⁿx) → C(0) = 1 (ω is entire). At x = 1: E(1) = z₀₀, O(1) = Q^{1/4}z₀₁, E(r) = z₁₀, O(r) = Q^{3/4}z₁₁. ∎

**Consequence (proved).** The matrix of the first two formulas of Theorem 111, [z₀₀, −z₀₁; −Q·z₁₁, z₁₀], has determinant 1 and the inverse [z₁₀, z₀₁; Q·z₁₁, z₀₀]. So the pair of statements R_{2,1} = T_{2,1}, R_{2,2} = T_{2,2} (Observation M11 for k = 2 and F₁) is equivalent to

  𝔲₊ = z₁₀·T_{2,1} + z₀₁·T_{2,2},  𝔲₋ = Q·z₁₁·T_{2,1} + z₀₀·T_{2,2}.   (★)

In the contour integral of v102, 𝔲_± = (1/2πi)∮ Φ₀(t)·W_±(Q/t) dt with W₊(x) = Σ_i Q^{i²−i}x^{2i}/(Q)_{2i}, W₋(x) = Σ_i Q^{i²}x^{2i+1}/(Q)_{2i+1}. For F₃ the same holds with 𝔳_± and T^{(3)}.

(★) is not proved. It replaces the double sums of M11 by single sums, and it is the form in which a proof for k = 2 should be attempted.

---

## 3. The pairings

**Schur's identities (classical, from memory; in Andrews' form; verified here for κ ≤ 51).** Let e_κ, D_κ be defined by y_{κ+2} = y_{κ+1} + Q^κy_κ with e₀ = 1, e₁ = 0 and D₀ = 0, D₁ = 1 (so a_κ = Q^κe_κ, b_κ = Q^{κ−1}D_κ). Then for κ ≥ 1

  D_κ = Σ_n (−1)ⁿQ^{n(5n+1)/2}[κ−1; ⌊(κ−1−5n)/2⌋],  e_κ = Σ_n (−1)ⁿQ^{n(5n−3)/2}[κ−1; ⌊(κ−1−5n)/2⌋ + 1].

Split by the parity of n and reflected ([A; B] = [A; A − B]) they read

  e_{2i} = Σ_j {Q^{10j²+3j}[2i−1; i−1−5j] − Q^{10j²+7j+1}[2i−1; i−2−5j]},  e_{2i+1} = the same with [2i; i−1−5j], [2i; i−2−5j];
  D_{2i} = Σ_j {Q^{10j²+j}[2i−1; i−1−5j] − Q^{10j²+9j+2}[2i−1; i−3−5j]},  D_{2i+1} = the same with [2i; i−5j], [2i; i−2−5j].

**Lemma P82 (proved, given Lemma P88 of v107 (Schur's identities)).** For i ≥ 0:

- (E1) a_{2i} = Qⁱ·Σ_j Q^{10j²+2j}·([2i; i−5j] − [2i; i−5j−1]);
- (E2) b_{2i} = Qⁱ·Σ_j Q^{10j²+6j}·([2i; i−5j−1] − [2i; i−5j−2]);
- (O1) a_{2i+1} = Q^{i+2}·Σ_j Q^{10j²+8j}·([2i+1; i−5j−1] − [2i+1; i−5j−2]);
- (O2) b_{2i+1} = Qⁱ·Σ_j Q^{10j²+4j}·([2i+1; i−5j] − [2i+1; i−5j−1]).

*Proof.* By the two forms of Pascal's rule, [L; m] − [L; m−1] = Q^m[L−1; m] − Q^{L−m+1}[L−1; m−2] (the terms [L−1; m−1] cancel).

(E1) With L = 2i, m = i − 5j the right side is Q^{2i}·Σ_j {Q^{10j²−3j}[2i−1; i−5j] − Q^{10j²+7j+1}[2i−1; i−5j−2]}. In the first sum replace j by −j and reflect: Q^{10j²+3j}[2i−1; i−1−5j]. This is Q^{2i}e_{2i} = a_{2i}.

(E2) With L = 2i, m = i − 5j − 1: Q^{2i−1}·Σ_j {Q^{10j²+j}[2i−1; i−1−5j] − Q^{10j²+11j+3}[2i−1; i−5j−3]}. In the second sum j ↦ −j − 1 and reflection give Q^{10j²+9j+2}[2i−1; i−3−5j]. This is Q^{2i−1}D_{2i} = b_{2i}.

(O1) With L = 2i + 1, m = i − 5j − 1: Q^{2i+1}·Σ_j {Q^{10j²+3j}[2i; i−5j−1] − Q^{10j²+13j+4}[2i; i−5j−3]}, and j ↦ −j − 1 with reflection turns the second term into Q^{10j²+7j+1}[2i; i−5j−2]. This is Q^{2i+1}e_{2i+1}.

(O2) With L = 2i + 1, m = i − 5j: Q^{2i}·Σ_j {Q^{10j²−j}[2i; i−5j] − Q^{10j²+9j+2}[2i; i−5j−2]}, and j ↦ −j in the first term. This is Q^{2i}D_{2i+1}. ∎

**The summation used (classical; Cauchy).** Σ_{n≥0} Q^{n(n+N)}/((Q)ₙ(Q)_{n+N}) = 1/(Q)∞ for N ≥ 0. Hence for every integer ρ

  Σ_i Q^{i²}[2i; i−ρ]/(Q)_{2i} = Q^{ρ²}/(Q)∞,  Σ_i Q^{i²+i}[2i+1; i−ρ]/(Q)_{2i+1} = Q^{ρ²+ρ}/(Q)∞.

**Theorem 112 (proved, given Lemma P88 of v107 (Schur's identities)).** The eight evaluations of §0 item 4.

*Proof.* Insert Lemma P82 (first two rows) or Schur's identities (last two rows) and sum over i with the summation above.

- Σ_i Q^{i²−i}a_{2i}/(Q)_{2i} = Σ_j Q^{10j²+2j}(Q^{25j²} − Q^{(5j+1)²})/(Q)∞ = Σ_j (Q^{35j²+2j} − Q^{35j²+12j+1})/(Q)∞ = N(1,1)/(Q)∞.
- Σ_i Q^{i²−i}b_{2i}/(Q)_{2i} = Σ_j Q^{10j²+6j}(Q^{(5j+1)²} − Q^{(5j+2)²})/(Q)∞ = Q·N(3,1)/(Q)∞.
- Σ_i Q^{i²}a_{2i+1}/(Q)_{2i+1} = Q²·Σ_j Q^{10j²+8j}(Q^{(5j+1)(5j+2)} − Q^{(5j+2)(5j+3)})/(Q)∞ = Q⁴·N(4,1)/(Q)∞.
- Σ_i Q^{i²}b_{2i+1}/(Q)_{2i+1} = Σ_j Q^{10j²+4j}(Q^{5j(5j+1)} − Q^{(5j+1)(5j+2)})/(Q)∞ = N(2,1)/(Q)∞.
- Σ_{i≥1} Q^{(i−1)(i−2)}a_{2i}/(Q)_{2i−1} = Q²·Σ_L Q^{L²+L}e_{2L+2}/(Q)_{2L+1} = Q²·Σ_j (Q^{35j²+8j} − Q^{35j²+22j+3})/(Q)∞ = Q²·N(1,3)/(Q)∞.
- Σ_i Q^{(i−1)²}a_{2i+1}/(Q)_{2i} = Q²·Σ_i Q^{i²}e_{2i+1}/(Q)_{2i} = Q²·Σ_j (Q^{35j²+13j+1} − Q^{35j²+27j+5})/(Q)∞ = Q³·N(1,4)/(Q)∞.
- Σ_{i≥1} Q^{(i−1)(i−2)}b_{2i}/(Q)_{2i−1} = Q·Σ_L Q^{L²+L}D_{2L+2}/(Q)_{2L+1} = Q·Σ_j (Q^{35j²+6j} − Q^{35j²+34j+8})/(Q)∞ = Q·N(2,4)/(Q)∞.
- Σ_i Q^{(i−1)²}b_{2i+1}/(Q)_{2i} = Q·Σ_i Q^{i²}D_{2i+1}/(Q)_{2i} = Q·Σ_j (Q^{35j²+j} − Q^{35j²+29j+6})/(Q)∞ = Q·N(2,3)/(Q)∞.

In each line the exponents are those of N(r, s) after j ↦ −j where needed. ∎

*Remark.* N(r, s)/(Q)∞ is, up to a power of Q, the character χ_{r,s} of the minimal model M(5,7) (Rocha-Caridi's formula; classical, from memory). The first two rows give the column s = 1 (r = 1, 3, 4, 2), the last two the column s = 3 (r = 1, 2, 3, 4, using χ_{r,s} = χ_{5−r,7−s}). That sums of this kind over Rogers–Ramanujan polynomials give characters of M(5,7) is, I believe, in the literature on the Bailey flow between minimal models (Foda and Quano; Berkovich, McCoy and Schilling); I have not looked it up, and the proof above does not use it.

---

## 4. The coefficients of v103

**Rogers' identities (classical, from memory as to their source; verified here to Q⁴⁰⁰, the pair (a, b) found by trying all sixteen).** With P(a, b) = (Qᵃ, Q^{10−a}, Q¹⁰; Q¹⁰)∞·(Qᵇ, Q^{20−b}; Q²⁰)∞:

  (Q)∞z₀₀ = P(2, 6),  (Q)∞z₀₁ = P(3, 4),  (Q)∞z₁₀ = P(1, 8),  (Q)∞z₁₁ = P(4, 2).

**Corollary 8 (proved, given Lemma P88 of v107 (Schur's identities); the last sentence also given Theorem 118 of v107 (Rogers' identities, as theta series)).** By linearity, 𝒜\*, ℬ\*, 𝒞\* are the right sides of Theorem 111 with a_κ, b_κ, c_κ in place of u_{−κ}. With Theorem 112:

| | (Q)∞·𝒜\* | (Q)∞·ℬ\* |
|---|---|---|
| F₁, ℓ = 1 | z₀₀N(1,1) − Q⁴z₀₁N(4,1) | Q·z₀₀N(3,1) − z₀₁N(2,1) |
| F₁, ℓ = 2 | Q⁴z₁₀N(4,1) − Q·z₁₁N(1,1) | z₁₀N(2,1) − Q²z₁₁N(3,1) |
| F₃, ℓ = 1 | −z₀₀N(1,3) + Q·z₀₁N(1,4) | Q⁻¹·(−z₀₀N(2,4) + z₀₁N(2,3)) |
| F₃, ℓ = 2 | Q·z₁₁N(1,3) − Q·z₁₀N(1,4) | z₁₁N(2,4) − Q⁻¹z₁₀N(2,3) |

So 𝒜\* and ℬ\* are sums of two products (theta series)·(theta series)/(Q)∞², hence modular functions.

**Observation M14 in this form (verified to Q³⁰⁰⁰).** Each entry of the table equals the theta series of M14: for instance P(2,6)·N(1,1) − Q⁴·P(3,4)·N(4,1) = (Q)∞·(f(1) + Q³f(29)), f(a) = Σ_s (−1)ˢQ^{(35s²+as)/2}.

*Remarks.*

1. **How a proof of the eight identities would go.** Both sides are modular forms of weight 1 on a congruence subgroup (products of two theta series in one variable, with the exponents N²/60, n²/35 on the left and M²/24, K²/280 on the right), so each identity follows from finitely many coefficients by the valence formula. With the principal congruence subgroup of level 840 the bound is of the order of Q¹⁸⁰⁰⁰, which is within reach by machine since all series are sparse; the level and the multiplier have to be written down with care. Not done.
2. **Three quadratic fields (derivation).** The left sides are theta series of the binary form 14N² + 24n², the right sides of 35M² + 3K² (both over 840). Their discriminants belong to ℚ(√−21) and ℚ(√−105), which differ by ℚ(√5). So the forms on the two sides are of the kind that has descriptions by two imaginary quadratic fields and a real one; the real field ℚ(√5) is that of the indefinite lattice of k = 1.
3. **What M14 means now.** For k = 2 the homogeneous part of each negative half is (Rogers' series)·(character of M(5,7))·u₀ plus the same with u₋₁. The moduli 20, 35 and the single theta series of modulus 35·(1/2) of v103 are three descriptions of the same modular functions.

---

## 5. Numerics

`psi_star/v104/collapse.py 400` and `theta_identities.py 3000` (python-flint, exact).

| | statement | result |
|---|---|---|
| A, H | Theorem 111, the four formulas, against the cone sums of k = 2 | equal to Q⁴⁰⁰ |
| B | h_κ in closed form against the double sum of v102, κ ≤ 12, χ = 0, 1 | equal to Q⁴⁰⁰ |
| C | Theorem 112, eight evaluations | equal to Q⁴⁰⁰ |
| D | Rogers' four products | found and equal to Q⁴⁰⁰ |
| E | (E1), (E2), (O1), (O2), κ ≤ 51 | hold (compared up to Q⁴⁰⁰) |
| F | Lemma P83; the two identities (★) | equal to Q⁴⁰⁰ |
| G | (Q)∞𝒜\*, (Q)∞ℬ\* for F₁ from Theorem 111 against M14 | equal to Q⁴⁰⁰ |
| theta | the eight theta identities of §4 | equal to Q³⁰⁰⁰ |

In A, F and H the left sides use the lattice values (from the cone sums of k = 1 and the three-term relation) and the right sides the cone sums of k = 2; this is Observation M11 again, in the collapsed form. B, C, D, E, G and the theta identities do not involve M11.

---

## 6. Open

1. (★) of §2, that is M11 for k = 2 in two lines. The left sides are (1/2πi)∮ Φ₀·W_±(Q/t) dt.
2. The eight theta identities (Remark 1 of §4), which would make M14 a theorem.
3. 𝒞\*: the two sums Σ_i Q^{i²−i}c_{2i}/(Q)_{2i}, Σ_i Q^{i²}c_{2i+1}/(Q)_{2i+1}.
4. k = 3: whether the triple sum collapses in the same way (the polynomials H_n(3, ℓ) expanded in powers of qⁿ), and which minimal model appears.
5. The positive side (Remark 3 of §1).
6. Independent check of v98 to v104.

---

## 7. Scripts

`psi_star/v104/collapse.py` (parts A to H), `run_log.txt` (`collapse.py 400`), `theta_identities.py`, `run_log_theta.txt` (`theta_identities.py 3000`), `README.md`.
