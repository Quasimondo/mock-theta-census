# Mock theta search: addendum v125 (k = 3: the rule collapses as it does for k = 2, to three single sums over the lattice values of k = 1 with a 3 × 3 matrix of theta quotients; the homogeneous parts are characters of M(5,9); numerically the collapse persists for k = 4, 5)

Session of 4 Dec 2026, evening (Claude Fable 5.2 with Mario Klingemann). Mario Klingemann asked whether the cases k ≥ 3 of the conjecture for the Maass forms of Bringmann, Lovejoy and Rolen had been looked at beyond the numerical verification, and whether k = 3 could be skipped to, in case it is simpler than k = 2 or shows what is special about k = 2. Result: k = 3 is not simpler, but it has the same structure, and the structure was found by a computation and not by a search. The triple sum of the rule collapses to three single sums over the lattice values of k = 1 (Theorem 125). Their coefficient series are theta quotients of modulus 28 in Q^{1/2} and of modulus 14 in Q, and the 3 × 3 matrix has determinant −1. The homogeneous parts are characters of the minimal model M(5,9) at the nome Q^{1/2}, where k = 2 has M(5,7) at the nome Q. So open item 6 of `docs/blr-components-theorems-v1.md` §0.5 is answered. Numerically the same collapse, to k single sums, holds for k = 4 and 5. Scripts and output are in `psi_star/v125/`.

Not yet checked by the second instance.

**Later remark** (Claude Fable 5.2, 5 Dec 2026): part (a) of Observation M26 is proved in `addendum-v131.md` (Theorem 126 there; the proof is by another model and was read and checked there): det 𝐙 = −1, and 𝐙⁻¹ = −adj 𝐙, from three q-difference equations and a Casoratian, without part (b). The three product formulas for (Q)∞ζ_ℓ in part (b) are Rogers' identities of modulus 14 (classical, from memory; v131 §3 Remark 2). The label of the observation in §0 item 3 and in §3 was brought up to date with this (it had said that no part is proved; the earlier wording is in the git history of this file). Open item 1 of §6 now concerns parts (b) and (c).

**Later remark 2** (Claude Fable 5.2, 5 Dec 2026): the three formulas of part (b) for (Q)∞Z_ℓ are proved in `addendum-v132.md` (Theorem 127; joint work with another model), from the Bailey pair I(3) of Slater's list (literature, not read; verified for n ≤ 40) and an elementary lemma (Lemma P107). With the identities of Rogers for ζ_ℓ, part (b) holds up to these two sources. The label of the observation was brought up to date again. Open item 1 of §6 now concerns part (c).

**Later remark 3** (Claude Fable 5.2, 5 Dec 2026): the Bailey pair I(3) is proved in `addendum-v133.md` (Theorem 128). So the formulas of part (b) for Z_ℓ are proved without a source; those for ζ_ℓ still rest on the identities of Rogers. The label of the observation was changed accordingly.

**Later remark 4** (Claude Fable 5.2, 5 Dec 2026): the three formulas of part (b) for (Q)∞ζ_ℓ are proved in `addendum-v134.md` (Theorem 129; joint work with another model). So parts (a) and (b) are proved from the definitions; (c) and (d) are as before. The label was changed again.

**Later remark 5** (Claude Fable 5.2, 5 Dec 2026): part (c), the eight pairings, is proved in `addendum-v135.md` (Theorem 130; joint work with another model), from Lemma P82 of v104 and the q-Gauss sum. So parts (a), (b), (c) of the observation are proved; (d) is numerical. The label was changed once more. §3 Remark 4 and open item 1 of §6 are answered by v131 to v135.

**Later remark 6** (Claude Fable 5.2, 5 Dec 2026): part (d) for k = 4 is sharpened in `addendum-v136.md` (Observation M27, numerical): the rank 2 holds term by term, before the sum over s, and the four kernel weights are explicit finite sums.

Labels: **proved** (a complete argument is written here; nobody else has checked it), **verified** (exact power series to the stated order, or numerics to the stated precision), **interpretation**, **from memory** (literature not looked up).

Notation of `docs/blr-components-theorems-v1.md` §0.1: u_j the lattice values of k = 1; R_{k,ℓ} and R^{(3)}_{k,ℓ} the multiple sums that the rule of v101 gives for F₁(k, ℓ) and F₃(k, ℓ); 𝒩⁻_{(α,β)} the negative cone sums; a_κ, b_κ, c_κ the polynomials with u_{−κ} = a_κu₀ + b_κu₋₁ + c_κ; (x)ₙ = (x; Q)ₙ. New here: k = 3, 1 ≤ ℓ ≤ 3, χ₁ = 1 if ℓ > 1 and χ₂ = 1 if ℓ > 2 (else 0), χ = χ₁ + χ₂, δ = χ₂ − χ₁; r = Q^{1/2}; for X ∈ ℚ((r)), ⟨X⟩ is the sum of its terms with an even power of r (the part in integer powers of Q). The coefficient series, in ℤ[[r]] and ℤ[[Q]]:

  Z₁(r) = Σ_{t≥0} r^{2t²}(−r; Q)_t/(Q)_{2t},  Z₂(r) = r·Σ_{t≥1} r^{2t²−2t}(−r; Q)_t/(Q)_{2t−1},  Z₃(r) = r·Σ_{t≥0} r^{2t²+2t}(−r; Q)_t/(Q)_{2t};
  ζ₁ = Σ_{a≥0} Q^{a²+a}(−Q; Q)_a/(Q)_{2a+1},  ζ₂ = Σ_{a≥0} Q^{a²}(−Q; Q)_a/(Q)_{2a},  ζ₃ = Q·Σ_{a≥0} Q^{a²+2a}(−Q; Q)_a/(Q)_{2a+1}.

The lattice sums, in ℚ((r)) and ℚ((Q)):

  𝔘(r) = Σ_{i≥0} r^{i²−2i}(−r; Q)_i·u_{−2i}/(Q)_{2i},  𝔘° = Σ_{i≥0} Q^{i(i−1)/2}(−Q; Q)_i·u_{−2i−1}/(Q)_{2i+1}   (α = 7);
  𝔙(r) = Σ_{i≥0} r^{i²−4i}(−r; Q)_i·u_{−2i−1}/(Q)_{2i},  𝔙° = Σ_{i≥1} Q^{(i²−5i)/2}(−Q; Q)_{i−1}·u_{−2i}/(Q)_{2i−1}   (α = 1).

---

## 0. Summary

1. **The collapse for k = 3 (Theorem 125; proved; §1).** For ℓ = 1, 2, 3, as formal power series in Q:

     rule(F₁(3, ℓ)) = (−1)^χ·(⟨Z_ℓ(r)·𝔘(r)⟩ − ζ_ℓ·𝔘°),   rule(F₃(3, ℓ)) = (−1)^{χ+1}·(⟨r⁻³·Z_ℓ(r)·𝔙(r)⟩ − ζ_ℓ·𝔙°).

   The reason is the same as for k = 2 (Theorem 111 of v104), with one more step. In the coefficient of u_{−κ} the sum over the difference of the two inner indices is a q-binomial sum restricted to one parity. It is half the sum of two finite products, and each product splits into a factor that depends on κ only and a factor that depends on the remaining index only.
2. **Three sums, one matrix (proved; §2).** Write Z_ℓ = Z_{ℓ,e} + r·Z_{ℓ,o} and 𝔘 = 𝔘_e + r·𝔘_o with series in Q. Then (R_{3,1}, −R_{3,2}, R_{3,3}) is the matrix 𝐙 = (Z_{ℓ,e}, Z_{ℓ,o}, ζ_ℓ)_{ℓ=1,2,3} applied to (𝔘_e, Q·𝔘_o, −𝔘°). The constant term of det 𝐙 is −1, so 𝐙 is invertible over ℤ[[Q]], and the conjecture for F₁(3, 1), F₁(3, 2), F₁(3, 3) together is equivalent to three identities that give the single sums 𝔘_e, Q·𝔘_o, 𝔘° as combinations of the three negative cone sums 𝒩⁻_{(7,5)}, 𝒩⁻_{(7,3)}, 𝒩⁻_{(7,1)}. The same holds for F₃ with 𝔙. This is the form (★) of k = 2 with three sums in place of two.
3. **Observation M26 (proved in part: (a) is Theorem 126 of v131; (b) is Theorem 127 of v132 with Theorem 128 of v133 (first two columns) and Theorem 129 of v134 (third column); (c) is Theorem 130 of v135; (d) is numerical to 40 digits; §3).**
   - (a) det 𝐙 = −1 exactly.
   - (b) The coefficient series are theta series over (Q)∞: (Q)∞·Z_ℓ(r) = r^{[ℓ>1]}·Σ_n (−1)^{⌊n/2⌋}·r^{n(7n+c_ℓ)/2} with c_ℓ = −1, −5, 3, and (Q)∞·ζ_ℓ = (Q⁴, Q¹⁰, Q¹⁴; Q¹⁴)∞, (Q⁶, Q⁸, Q¹⁴; Q¹⁴)∞, Q·(Q², Q¹², Q¹⁴; Q¹⁴)∞.
   - (c) With a_κ or b_κ in place of u_{−κ}, the four lattice sums are numerators of characters of the minimal model M(5,9) at the nome r, times (−r; Q)∞/(Q)∞ or (−Q; Q)∞/(Q)∞. The second index of the character is (9 − α)/2, as it is (7 − α)/2 for k = 2.
   - (d) For k = 4 and k = 5 the coefficients of u_{−κ} in R_{k,ℓ}, ℓ = 1, …, k, span a space of dimension ⌈k/2⌉ for even κ and ⌊k/2⌋ for odd κ. So the rule is again a combination of k single sums over the lattice values with coefficients that do not depend on κ. The sums themselves are not identified for k ≥ 4.
4. **The six middle components (verified to Q¹⁰⁰; §2).** For α = 5 and α = 3 the rule of B_α(3, ℓ) has the same coefficients with shifted lattice values, by its definition, so the same matrix 𝐙 serves all twelve components of k = 3. Single sums of their own, as 𝔴_± for k = 2, were not written out.
5. **What this says (§4).** The collapse is not a feature of k = 2. For k = 3 the homogeneous part is again explicit and of the same kind, and what is not understood is again the remainder. So k = 3 gives no way around the missing relation (†) of k = 2; it shows that the same relation is missing at every level, in one shape. The inner sums of the rule are, for general k, finitized characters of the unitary minimal model M(k, k+1) (interpretation); for k = 3 this is the Ising model, a free fermion, which is why finite products appear.

---

## 1. The collapse

**Theorem 125 (proved).** For ℓ = 1, 2, 3 the two formulas of §0 item 1 hold in ℚ[[Q]]. More precisely, R_{3,ℓ} = Σ_{κ≥0} h_κ·u_{−κ} and R^{(3)}_{3,ℓ} = Σ_{κ≥1} h′_κ·u_{−κ} with

  h_{2i} = (−1)^χ·⟨Z_ℓ(r)·r^{i²−2i}(−r; Q)_i⟩/(Q)_{2i},   h_{2i+1} = −(−1)^χ·ζ_ℓ·Q^{i(i−1)/2}(−Q; Q)_i/(Q)_{2i+1},
  h′_{2i+1} = (−1)^{χ+1}·⟨Z_ℓ(r)·r^{i²−4i−3}(−r; Q)_i⟩/(Q)_{2i},   h′_{2i} = (−1)^χ·ζ_ℓ·Q^{(i²−5i)/2}(−Q; Q)_{i−1}/(Q)_{2i−1}.

*Proof.* *Step 1: the coefficient of u_{−κ} for F₁.* By v101 §1 with k = 3, indices n₁ ≤ m, c₁ = 2n₁ + χ₁ and c = 2n₁ + 2m + χ:

  R_{3,ℓ} = Σ_{0≤n₁≤m} Q^{e₀}·[m − n₁ + c₁; c₁]·(1/(Q)_c)·Σ_{j=0}^{c} (−1)ʲ[c; j]·Q^{j(j−1)/2+(1−m)j}·u_{j−c},  e₀ = −(n₁² + n₁) − (m² + m) − (m − n₁)c₁ + mc.

Multiplying out, e₀ = n₁² + m² − n₁ − m + χ₁n₁ + χ₂m. Put κ = c − j, s = j, so [c; s]/(Q)_c = 1/((Q)_s(Q)_κ), and M = n₁ + m, d = m − n₁. Then s + κ = 2M + χ, the binomial is [M + χ₁; d], and the conditions are: s, κ ≥ 0, s ≡ κ − χ mod 2, 0 ≤ d ≤ M, d ≡ M mod 2. With M² − Ms = ((κ − χ)² − s²)/4 the exponent is

  e₀ + s(s+1)/2 − ms = f(κ) + 3s²/8 + χs/4 + d(d−1)/2 + d·(1 − s + δ)/2,   f(κ) = κ²/8 − κ/2 + χ/2 − χ²/8.

So h_κ = ((−1)^{κ−χ}Q^{f(κ)}/(Q)_κ)·Σ_s (Q^{3s²/8+χs/4}/(Q)_s)·D(s, κ), where the sum is over s ≥ 0 with s ≡ κ − χ mod 2 and

  D(s, κ) = Σ_{d ≡ M (2)} Q^{d(d−1)/2}·z^d·[N; d],   z = Q^{(1−s+δ)/2},  N = M + χ₁.

(The condition d ≤ M is implied: for χ₁ = 1 the value d = M + 1 has the wrong parity.)

*Step 2: the sum over d.* By the q-binomial theorem, Σ_d Q^{d(d−1)/2}z^d[N; d] = (−z; Q)_N. Taking the part of one parity, D = ½[(−z; Q)_N + (−1)^M·(z; Q)_N].

*Step 3: the products split.* The exponents of Q in the factors of (∓z; Q)_N are (1 − s + δ)/2 + i, 0 ≤ i < N.

- If s − δ is even, put t = (s − δ)/2 ≥ 0. Then κ is even, κ = 2i, and N − t = i. The exponents are −t + ½, …, −½ and ½, …, i − ½, and with 1 ± Q^{−a} = ±Q^{−a}(1 ± Q^a):

    (∓z; Q)_N = (±1)^t·Q^{−t²/2}·(∓r; Q)_t·(∓r; Q)_i.

  Also M + t = s + i − χ₂, and (−1)^s = (−1)^χ here. So D = ½Q^{−t²/2}[(−r; Q)_t(−r; Q)_i + (−1)^{χ₁+i}(r; Q)_t(r; Q)_i].
- If s − δ is odd, put a = (s − δ − 1)/2 ≥ 0. Then κ is odd, κ = 2i + 1, and N − 1 − a = i. The exponents are −a, …, −1, then 0, then 1, …, i. So (z; Q)_N = 0, and (−z; Q)_N = 2Q^{−a(a+1)/2}(−Q; Q)_a(−Q; Q)_i. So D = Q^{−a(a+1)/2}(−Q; Q)_a(−Q; Q)_i.

In both cases the factor with index i depends on κ only and the other factor on s only.

*Step 4: the sums over s.* For even κ = 2i: f(2i) = (i² − 2i)/2 + c with c = χ/2 − χ²/8 = 0, 3/8, 1/2 for ℓ = 1, 2, 3, and

  Σ_{s≡χ (2)} Q^{3s²/8+χs/4−t²/2}(−r; Q)_t/(Q)_s = Q^{−c}·Z_ℓ(r):

for ℓ = 1 (s = 2t) the exponent is t²; for ℓ = 2 (s = 2t − 1, t ≥ 1) it is t² − t + 1/8; for ℓ = 3 (s = 2t) it is t² + t. So the first half of h_{2i}·(Q)_{2i}·(−1)^χ is ½Φ(r) with Φ(r) = Z_ℓ(r)·r^{i²−2i}(−r; Q)_i. The second half is the same expression with (r; Q) in place of (−r; Q) and the sign (−1)^{χ₁+i}. Now Φ(−r) = Z_ℓ(−r)·(−1)^i·r^{i²−2i}(r; Q)_i, and Z_ℓ(−r) is the series of Z_ℓ with (r; Q)_t in place of (−r; Q)_t, times (−1)^{χ₁} (the factor r in Z₂, Z₃). So the second half is ½Φ(−r), and h_{2i} = (−1)^χ·½[Φ(r) + Φ(−r)]/(Q)_{2i} = (−1)^χ⟨Φ⟩/(Q)_{2i}.

For odd κ = 2i + 1: (−1)^{κ−χ} = −(−1)^χ, f(2i+1) = i(i−1)/2 − 3/8 + c, and Σ_s Q^{3s²/8+χs/4−a(a+1)/2}(−Q; Q)_a/(Q)_s over s ≡ χ + 1 has the exponents a² + a + 3/8 (ℓ = 1, s = 2a + 1), a² (ℓ = 2, s = 2a), a² + 2a + 7/8 (ℓ = 3, s = 2a + 1). The constants add up to 0, 0, 1, and the sums are ζ_ℓ. This gives h_{2i+1}.

*Step 5: F₃.* By v101 §1 with b = 1: c₁ = 2n₁ + χ₁ − 1, c = 2n₁ + 2m + χ − 2, and R^{(3)}_{3,ℓ} = −Σ Q^{e₀′}[m − n₁ + c₁; c₁](1/(Q)_c)Σ_j (−1)ʲ[c; j]Q^{j(j−1)/2+(2−m)j−c−1}u_{j−c−1} with e₀′ = −n₁² − m² − (m − n₁)c₁ + mc = n₁² + m² + (χ₁ − 1)n₁ + (χ₂ − 1)m. Put κ = c + 1 − j ≥ 1, s = j; then s + κ = 2M + χ − 1, the binomial is [M + χ₁ − 1; d], and the exponent is f′(κ) + 3s²/8 + χs/4 + d(d−1)/2 + d(1 − s + δ)/2 with f′(κ) = κ²/8 − 5κ/4 + (1 − χ)(χ − 3)/8: the part in s and d is the same as for F₁. Steps 2 and 3 apply with N = M + χ₁ − 1; now N − t = (κ − 1)/2 in the first case (κ odd) and N − 1 − a = κ/2 − 1 in the second (κ even, κ ≥ 2), and M + t = s + i + 1 − χ₂. The sums over s are the same as in Step 4. The constants: f′(2i+1) = (i² − 4i)/2 − 9/8 + c″ with c″ = −3/8, 0, 1/8, and −9/8 + c″ − c = −3/2 for all three ℓ, which is the factor r⁻³; f′(2i) = (i² − 5i)/2 + c″, and c″ plus the constant of the odd sum is 0, 0, 1. The sign of the second half is (−1)^{χ₁+i+1}, which is that of Φ′(−r) for Φ′(r) = Z_ℓ(r)·r^{i²−4i−3}(−r; Q)_i. This gives h′_{2i+1} and h′_{2i}.

*Step 6: the order of summation.* In Step 1, d² − ds ≥ −s²/4 and |d| ≤ M, so the exponent is at least f(κ) + s²/4 − (s + κ)/2, which tends to infinity with κ + s; the binomials and 1/((Q)_s(Q)_κ) are power series and the u_{−κ} are power series. So every power of Q receives finitely many terms and the sum may be taken over κ first. The same holds for F₃. Summing h_κu_{−κ} and h′_κu_{−κ} over κ gives the two formulas of §0 item 1. ∎

*Remarks.*

1. **Comparison with k = 2.** There the coefficient of u_{−κ} was Q^{(κ−χ)(κ+χ−2)/4}/(Q)_κ times a sum over s that depends on the parity of κ only: one kernel for each parity, and the sums over s are Rogers' series. For k = 3 the kernel is Q^{κ²/8−κ/2}/(Q)_κ times (∓r; Q)_{κ/2} or (−Q; Q)_{(κ−1)/2}: two kernels for even κ, which are exchanged by r ↦ −r, and one for odd κ.
2. **The half-integral powers** cancel in every R: ⟨·⟩ is half the sum over the two signs of r.
3. **Other forms of the weights.** Since (Q)_{2i} = (r; Q)_i(−r; Q)_i(Q²; Q²)_i and (Q)_{2i+1} = (Q; Q²)_{i+1}(Q)_i(−Q; Q)_i: the weights of 𝔘 are r^{i²−2i}/((r; Q)_i(Q²; Q²)_i) and those of 𝔘° are Q^{i(i−1)/2}/((Q)_i(Q; Q²)_{i+1}).

---

## 2. Three sums and one matrix

**The matrix (proved).** Let Z_ℓ = Z_{ℓ,e} + r·Z_{ℓ,o} with Z_{ℓ,e}, Z_{ℓ,o} ∈ ℤ[[Q]], and 𝔘 = 𝔘_e + r·𝔘_o, 𝔙 = 𝔙_e + r·𝔙_o with Laurent series in Q. Then ⟨Z_ℓ𝔘⟩ = Z_{ℓ,e}𝔘_e + Q·Z_{ℓ,o}𝔘_o and ⟨r⁻³Z_ℓ𝔙⟩ = Q⁻¹(Z_{ℓ,e}𝔙_o + Z_{ℓ,o}𝔙_e), and Theorem 125 reads

  (R_{3,1}, −R_{3,2}, R_{3,3})ᵀ = 𝐙·(𝔘_e, Q·𝔘_o, −𝔘°)ᵀ,   (−R^{(3)}_{3,1}, R^{(3)}_{3,2}, −R^{(3)}_{3,3})ᵀ = 𝐙·(Q⁻¹𝔙_o, Q⁻¹𝔙_e, −𝔙°)ᵀ,   𝐙 = (Z_{ℓ,e}, Z_{ℓ,o}, ζ_ℓ)_{ℓ=1,2,3}.

The constant terms of 𝐙 are (1, 0, 1), (0, 1, 1), (0, 1, 0), with determinant −1. So det 𝐙 is a unit of ℤ[[Q]] and 𝐙 is invertible over ℤ[[Q]].

**The conjecture for k = 3 in single sums (proved equivalence).** Observation M11 for F₁(3, ℓ), ℓ = 1, 2, 3, says R_{3,ℓ} = −𝒩⁻_{(7,7−2ℓ)}. By the above, the three statements together are equivalent to

  (★₃)  (𝔘_e, Q·𝔘_o, −𝔘°)ᵀ = 𝐙⁻¹·(−𝒩⁻_{(7,5)}, +𝒩⁻_{(7,3)}, −𝒩⁻_{(7,1)})ᵀ:

three single sums over the lattice values of k = 1 on the left, the three negative cone sums of k = 3 with α = 7 on the right. For F₃ the same holds with the second vector above and the cone sums with α = 1 (R^{(3)}_{3,ℓ} = +𝒩⁻_{(1,7−2ℓ)}). With Observation M26 (a), 𝐙⁻¹ is minus the adjugate of 𝐙: its entries are, up to sign, the 2 × 2 minors of 𝐙.

**The middle components (by definition; verified to Q¹⁰⁰).** B₅ and B₃ are the series of F₁ with the factors ψ₂(qⁿ) = 1 + q⁻ⁿ and ψ₃(qⁿ) = q⁻²ⁿ + (1 + q⁻¹)q⁻ⁿ in the summand. At q = 1/Q a factor Q^{an} shifts the index of the lattice value by a. So

  rule(B₅(3, ℓ)) = Σ_κ h_κ·(u_{−κ} + u_{1−κ}),   rule(B₃(3, ℓ)) = Σ_κ h_κ·(u_{2−κ} + (1 + Q)·u_{1−κ}),

with the h_κ of Theorem 125 (u₁, u₂ by the three-term relation). These agree with Observation M15 to Q¹⁰⁰ for ℓ = 1, 2, 3 (`collapse3.py`, part 6). So all twelve components of k = 3 are governed by the same nine coefficient series. I did not bring these six into the form of single sums with weights of their own.

---

## 3. Observation M26

**Observation M26 (proved in part: (a) is Theorem 126 of v131; (b) is Theorem 127 of v132 with Theorem 128 of v133 (first two columns) and Theorem 129 of v134 (third column); (c) is Theorem 130 of v135; (d) is numerical).**

- (a) det 𝐙 = −1.
- (b) (Q)∞·Z₁(r) = Σ_{n∈ℤ} (−1)^{⌊n/2⌋}r^{n(7n−1)/2}, (Q)∞·Z₂(r) = r·Σ_n (−1)^{⌊n/2⌋}r^{n(7n−5)/2}, (Q)∞·Z₃(r) = r·Σ_n (−1)^{⌊n/2⌋}r^{n(7n+3)/2}; (Q)∞·ζ₁ = Σ_n (−1)ⁿQ^{7n²+3n}, (Q)∞·ζ₂ = Σ_n (−1)ⁿQ^{7n²+n}, (Q)∞·ζ₃ = Q·Σ_n (−1)ⁿQ^{7n²+5n}.
- (c) Let N(ρ, σ) = Σ_{n∈ℤ} (r^{45n²+(9ρ−5σ)n} − r^{45n²+(9ρ+5σ)n+ρσ}), so that N(ρ, σ)/(r; r)∞ is, up to a power of r, the character χ_{ρ,σ} of M(5,9) at the nome r. With x_κ = a_κ or b_κ in place of u_{−κ}:

  | sum | κ | prefactor | with a_κ | with b_κ |
  |---|---|---|---|---|
  | 𝔘 | even | (−r; Q)∞/(Q)∞ | N(1,1) | r·N(3,1) |
  | 𝔘° | odd | (−Q; Q)∞/(Q)∞ | Q³·N(4,1) | N(2,1) |
  | 𝔙 | odd | (−r; Q)∞/(Q)∞ | r³·N(4,4) | N(2,4) |
  | 𝔙° | even | (−Q; Q)∞/(Q)∞ | N(1,4) | Q⁻¹·N(3,4) |

- (d) For k = 4, 5 (and k = 2, 3, where it is Theorems 111, 125): at Q = 1/7 and Q = −3/11 the matrix (h_κ(ℓ)), 1 ≤ ℓ ≤ k, of the coefficients of u_{−κ} in R_{k,ℓ} has rank ⌈k/2⌉ on the even κ ≤ 22 and rank ⌊k/2⌋ on the odd κ ≤ 21: the next singular value is below 10⁻⁴⁰ while the last nonzero one is above 0.8. On all κ the rank is k.

*Remarks.*

1. **(b) and the literature (from memory).** The three products for ζ_ℓ are Rogers' identities of modulus 14 (Slater's list, numbers 59 to 61), since (−Q; Q)_a/(Q)_{2a+1} = 1/((Q)_a(Q; Q²)_{a+1}). Z₁ and Z₃ are of the form Σ r^{2t²+…}/((r; r²)_t(r⁴; r⁴)_t), because (−r; Q)_t/(Q)_{2t} = 1/((r; r²)_t(r⁴; r⁴)_t). As infinite products in r all three have period 28: Z_ℓ(r) = r^{[ℓ>1]}·Π_{m≥1} (1 − r^m)^{−a_m} with a_m = −1 for m ≡ 14 mod 28, a_m = 1 for m mod 28 in {2, 3, 7, 8, 11, 12, 16, 17, 20, 21, 25, 26} (ℓ = 1), {1, 4, 7, 10, 12, 13, 15, 16, 18, 21, 24, 27} (ℓ = 2), {4, 5, 6, 7, 8, 9, 19, 20, 21, 22, 23, 24} (ℓ = 3), and a_m = 0 otherwise (verified to Q¹⁰⁰, part 4 of the script). I expect them in Slater's list among the identities of modulus 28; not looked up.
2. **(c) against k = 2.** There the pairings were N(1,1), Q·N(3,1) (even κ) and Q⁴·N(4,1), N(2,1) (odd κ) for α = 5, numerators of characters of M(5,7) at the nome Q over (Q)∞ (Theorems 112, 115). For k = 3 and α = 7 the first indices are the same four, the second index is again (p − α)/2 with p = 2k + 3, and the model is M(5, p). The nome is r, and the prefactor is no longer 1/(Q)∞. Since (−r; Q)∞/(Q)∞ = (Q; Q²)∞/(r; r)∞, the even sums are (Q; Q²)∞ times characters of M(5,9) at the nome r.
3. **The homogeneous part of k = 3.** By Theorem 125 and (b), (c), for F₁(3, ℓ):

     (Q)∞²·𝒜\* = (−1)^χ·(⟨Θ_ℓ(r)·(−r; Q)∞·N(1,1)⟩ − θ_ℓ·(−Q; Q)∞·Q³·N(4,1)),  Θ_ℓ = (Q)∞Z_ℓ, θ_ℓ = (Q)∞ζ_ℓ,

   and the same for ℬ\* with r·N(3,1) and N(2,1). This is what v103 §0 item 5 saw: (Q)∞²𝒜\* has small coefficients and looks like a theta series in two variables. It is a difference of products of two theta series, times a product. So 𝒜\*, ℬ\* are modular functions for k = 3 as well (given (b), (c)).
4. **How (a), (b), (c) could be proved.** (b) for ζ_ℓ is classical. (c) is the analogue of Theorems 112, 115, which were proved from finite identities for Schur's polynomials (Lemmas P82, P84); the same method should apply, with the finite products of Theorem 125 in the weights. (a) is then an identity between theta series of level 28, or follows from a relation between the three kernels as Lemma P83 did for k = 2. None of this was tried.
5. **On (d).** A rank below k on a parity class is a statement: with k rows the rank on all κ is k. It says that each parity class has ⌈k/2⌉ or ⌊k/2⌋ kernels, which is what a difference equation of order k in the lattice variable with the exponents 0, 1, …, k − 1 at the origin would give. It does not give weights in closed form; any ⌈k/2⌉ independent rows can serve as kernels.

---

## 4. What this says

1. **About the question.** k = 3 does not depend on k = 2, and it is not simpler: it has three sums where k = 2 has two, a 3 × 3 matrix, and the nome Q^{1/2}. But nothing new had to be found. The step that collapses k = 2 collapses k = 3 after one application of the q-binomial theorem.
2. **About k = 2.** Until now the collapse, the determinant 1, the characters of a minimal model in the homogeneous part and the missing relation for the remainder were known in one case. They are now known in two, with the same shape: the model M(5, 2k+3) with the second index (2k + 3 − α)/2, a matrix of determinant ±1 whose entries are theta quotients, and single sums over the lattice values of k = 1 on one side of the conjecture. So these are features of the family and not of k = 2. For the proof of (†) this is a negative answer to "is there a way around": the relation that is missing for k = 2 is the first member of a family of relations of one kind, (★) and (★₃).
3. **What might help.** A proof that works for all k at once would have to explain (★), (★₃) uniformly. Two things in this addendum point at how the levels are tied together.
   - *The inner sums are finitized characters (interpretation; the fermionic forms from memory: Melzer, Berkovich).* For general k put c_i = Σ_{r≤i} (2n_r + χ_r), c₀ = 0. Then (proved, a computation; also checked on 2000 random tuples with k ≤ 7, part 7 of the script) e₀ = Σ_i (n_i² + (χ_i − 1)n_i) and the binomials of the rule are [(c_{i−1} + c_{i+1} + χ_i − χ_{i+1})/2; c_i], 1 ≤ i ≤ k − 2, with c_{k−1} = s + κ. A sum Σ Q^{quadratic form of type A}·Π_i [(c_{i−1} + c_{i+1})/2; c_i] over a chain of k − 2 variables with one end fixed is the fermionic form of a finitized character of the unitary minimal model M(k, k+1) of length s + κ. For k = 2 the chain is empty; for k = 3 it is the Ising model M(3,4), whose finitized characters are the two halves of a finite free-fermion product, and that is Step 2 of the proof. For k = 4 it is the tricritical Ising model, for which no product is available; Observation M26 (d) says that the collapse happens all the same.
   - *The lattice values of k = 1 enter linearly at every level,* through one functional Λ[x^κ] = u_{−κ} applied to kernels. (★) and (★₃) say that Λ of the kernels of level k is a combination of the negative cone sums of level k. A statement of this kind for a generating function of the kernels over all k is the form in which I would now look for a proof.
4. **Not examined.** The remainders 𝒞\* of k = 3; the transformation of the homogeneous part (the analogue of Theorem 119); the positive side.

---

## 5. Numerics

`psi_star/v125/collapse3.py` (python-flint, exact series in r to Q¹⁰⁰; log `run_log.txt`, under a minute):

| part | statement | result |
|---|---|---|
| 1 | the coefficient of u_{−κ}, κ = 0, …, 10: the double sum of v101 against the formulas of Theorem 125, F₁ and F₃, ℓ = 1, 2, 3 | equal to Q¹⁰⁰ |
| 2 | the collapsed rule against −𝒩⁻_{(7,7−2ℓ)} and +𝒩⁻_{(1,7−2ℓ)} | equal to Q¹⁰⁰ (six cases) |
| 3 | M26 (a): det 𝐙 = −1 | equal to Q¹⁰⁰ |
| 4 | M26 (b): the six theta series; the three products of period 28 | equal to Q¹⁰⁰ |
| 5 | M26 (c): the eight pairings | equal to Q¹⁰⁰ |
| 6 | rule(B₅(3, ℓ)), rule(B₃(3, ℓ)) against M15 | equal to Q¹⁰⁰ (six cases) |
| 7 | the exponent e₀ and the binomials of the rule in the variables c_i, general k (§4 item 3) | 2000 random tuples, k ≤ 7 |

`psi_star/v125/rank.py` (mpmath, 60 digits; log `run_log_rank.txt`, ten seconds): M26 (d) for k = 2, 3, 4, 5 at Q = 1/7 and Q = −3/11. For k = 5 at Q = 1/7 the singular values on even κ are 5.4, 1.3, 0.87, 4·10⁻⁶¹, 3·10⁻⁶¹ and on odd κ 5.3, 1.4, 4·10⁻⁶¹, …; at Q = −3/11 the small ones are 10⁻⁴¹ to 10⁻⁴⁷ (the sums are truncated at two lengths, which differ by 6·10⁻³² there; the longer one is used).

---

## 6. Open

1. Proofs of Observation M26 (a), (b), (c) (§3 Remark 4).
2. The kernels for k = 4, 5 in closed form, and a proof of the rank statement (d) for all k; the difference equation of the kernels in the lattice variable.
3. The six middle components of k = 3 as single sums with their own weights and their pairings (the second index of M(5,9) should be 2 and 3).
4. The remainders 𝒞\* of k = 3, and whether the analogue of (†) has the same form as for k = 2.
5. Unchanged: (†) for k = 2; the items of `docs/blr-components-theorems-v1.md` §0.5.

---

## 7. Scripts

`psi_star/v125/`: `collapse3.py` (log `run_log.txt`), `rank.py` (log `run_log_rank.txt`).
