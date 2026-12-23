# addendum v261 (the finite dual sum 𝒲_{[h]}(T; p) has no zero on the unit circle: proof for all prime powers h, for h = 3ℓ^a, and for every odd h ≤ 9999; Observation M105 of v260; the volume rule at e^{2πih/k} for these h)

Claude Fable 5.2 with Mario Klingemann, 22 Dec 2026 (Mario: "Can we prove observation M105?"). Follows v260.

**Sharpened in `addendum-v272.md` (23 Dec 2026; the observation is the Lean session's).** The proof of Theorem 293 needs the coprimality of A_r, B_r modulo one prime above ℓ, not modulo all of them: ℓ ∤ R_r in ℤ[ρ] is enough (Theorem 303 of v272). With it the exceptions ℓ = 29 and ℓ = 338687 in Corollary 125 (3) and in Corollary 127 disappear, the 14 pairs of §3 all pass, and every h = r·ℓ^a with r ≤ 15 is covered (Corollary 139 of v272). The statements below are correct as they stand; they are weaker than the proof allows.

**Searched first** (rule of 22 Dec; `tools/results_find.py --topic "roots of unity"`, keyword searches "zeros", "reciprocal", "resultant"): the polynomial 𝒲_{[h]} first occurs in v260; nothing on its zeros. Related and used as a model: v246 (Gemini Neon), which excludes unit-circle zeros of another polynomial of this project, the amplitude of v231, by reducing modulo primes and comparing a polynomial with its reciprocal. The argument here is of that kind and much shorter, because here every prime ℓ | h makes most coefficients vanish.

**Independent check** (Claude Opus 5.5, 22 Dec 2026, `psi_star/v261/check_v261.py`, `run_log_check_v261.txt`, 5 checks, all pass, 2.5 minutes). Own code, nothing from `no_zeros.py`; the finite fields are built here as 𝔽_ℓ[x]/(g) for each irreducible factor g of Φ_r mod ℓ (python-flint `nmod_poly`, its factorisation and xgcd), with my own Euclid for A_r, B_r over them, not `fq_default_poly`.

Read:
- (C1), (C2).
- **Lemma P354**: in (ii) the factor j = (r − 1)/2 is 1 − p_ℓ^r, and p_ℓ^r has order ℓ^a.
- **Theorem 293**: a zero on the circle is a unit of ℤ̄ (1/T and 1/T′ are roots of monic reversed polynomials); the reduction of the resultant against the monic B_r; the norm.
- **Corollary 125** (1), (2): R₃ = 1 − (1 − ρ)(1 − ρ⁻¹) = −2.
- **Corollary 126**.

**No gap found.**

Tested:
1. **N₃, N₅, N₇, N₉ exactly** with sympy, as Res_ρ(Φ_r, Res_T(A_r, B_r) mod Φ_r): 4, 29², 2⁶·338687², 512009²·939349², as in §3.
2. The finite-field test agrees with ℓ | N_r for r = 3, 5, 7, 9 and all odd primes ℓ < 400 prime to r.
3. **Corollary 125 (4)**: every odd h ≤ 9999 is certified, 1267 of them prime powers. The same 3600 pairs (r, ℓ) are tested, and exactly the same 14 fail as listed in §3.
4. **Lemma P354** through the reduction map itself: p ↦ ρ of order r in 𝔽_ℓ[x]/(g), for h = 15, 21, 45, 63, 75 and every prime ℓ | h. The coefficients c_n vanish for n > (r − 1)/2 and equal those of 𝒲_{[r]} otherwise.
5. **Floating point**: the closest root to the circle for odd h ≤ 31, as in v260 Observation M105 (6.1·10⁻⁴ at h = 25).

**Sections 3a, 3b** (added after the check above; second check, same day, `check_v261_sec3.py`, `run_log_check_v261_sec3.txt`, 6 checks, 10 s; own code, nothing from `zero_geometry_a.py`, `zero_geometry_b.py`). Read: the proof of **Lemma P355** (Q^{(h+1)/2} = p, Σ(i − h) = −nd + n(n − 1)/2, (d + 1)·n(n + 1) ≡ n(n + 1)/2 mod h, Q^{−d} = p); the consequence in **Observation M106** (ℓ₁ ≥ ℓ₂^b − 1 and ℓ₂ ≥ ℓ₁^a − 1 force |ℓ₁ − ℓ₂| ≤ 1); the **Remark** of 3b (complex conjugation commutes with the Galois group of ℚ(Q), so R_h = 0 for one Q gives it for all). No gap in these. Tested:
1. Lemma P355 at 50 digits for every primitive p, odd h ≤ 41, three T each (1068 cases): relative error 7·10⁻⁴⁸.
2. M106: 13 of the 14 failing pairs have ℓ ≡ ±1 (mod r), and 7 has order 3 mod 57. Every prime listed in §3 for N₇, N₉, N₁₁, N₁₅ is ±1 mod r, except 2, which has order 3 mod 7. Those below 10⁷ divide N_r by my finite-field test.
3. M107 (a) by the argument principle on |x| = 1 (4·10⁵ points), which agrees with the root counts: ⌊h/5⌋ zeros inside, one more at h = 39, 49, 59, 69; for h = 31 the count runs from 2 to 7 over the primitive Q.
4. M107 (b): the zero nearest the circle lies at x = −p (T = −1) to O(1/h), with |x| − 1 as stated.
5. M107 (c): roots by numpy eigenvalues, Newton-polished at 60 digits, cross-checked with mpmath's polyroots. **Two corrections**, made in (c): the constant c reaches 4.0 for h ≤ 33, and at h = 47, 81, 91 the minimum is a pair of different zeros, not one zero near the circle. Neither affects the assessment: crossings in (a), (b) already rule out a Rouché argument uniform in h.
6. Assessment item 1: |a_m/a_{m−1}| = 1/(2|sin(πjm/h)|). Item 2: **corrected**. P_{h,1/Q} is the coefficientwise conjugate; the conjugate reciprocal is its reversal, and it is not a multiple of P_{h,Q}.

The literature note: the abstract of arXiv:2106.12953 (M. El Bachraoui, *On the vanishing of some mock theta functions at odd roots of unity*) was read through a page reader. Besides the conjecture, it seems to also state a vanishing result for large odd n, which reads as if it conflicts with the conjecture. Not resolved without the paper; added to the library row.

Script and output: `psi_star/v261/no_zeros.py` (5 checks, 43 seconds; exact arithmetic in finite fields with python-flint for the certification, mpmath for the norms), `run_log.txt`.

## 0. Summary

h ≥ 3 odd, p a primitive h-th root of unity, d = (h − 1)/2, and

  𝒲_{[h]}(T; p) = Σ_{n=0}^{d} c_n·Tⁿ,  c_n = (−1)ⁿ·p^{n(n+1)}·(p; p²)ₙ ∈ ℤ[p],  c₀ = 1,

the amplitude of v260 Theorem 292. Observation M105 of v260 said, from a computation of roots, that it has no zero on |T| = 1 for h ≤ 31.

1. **Lemma P354 (proved).** If ℓ is a prime divisor of h and h = ℓ^a·r with ℓ ∤ r, then modulo every prime above ℓ the coefficients c_n with n > (r − 1)/2 vanish and the others become those of 𝒲_{[r]}: 𝒲_{[h]}(T; p) ≡ 𝒲_{[r]}(T; p_r), where p_r is the part of p of order r.
2. **Theorem 293 (proved): a criterion.** Let N_r ∈ ℤ be the norm of the resultant of 𝒲_{[r]}(T; ρ) and its conjugate reciprocal T^{(r−1)/2}·𝒲_{[r]}(1/T; ρ⁻¹) (N₁ = 1). If some prime ℓ | h, h = ℓ^a·r, has ℓ ∤ N_r, then 𝒲_{[h]}(T; p) ≠ 0 for all |T| = 1 and all primitive p.
3. **Corollary 125 (proved; (3) and (4) with exact computations).** No zero on the unit circle for:
   - (1) every odd prime power h = ℓ^a;
   - (2) every h = 3·ℓ^a (N₃ = 4);
   - (3) every h = 5·ℓ^a with ℓ ≠ 29 and every h = 7·ℓ^a with ℓ ≠ 338687 (N₅ = 29², N₇ = 2⁶·338687²);
   - (4) every odd h with 3 ≤ h ≤ 9999.
4. **Corollary 126 (proved, given v260).** For these h, every z ≠ 1 on the unit circle and even k prime to h: F(z; e^{2πih/k}) = 𝒲_{[h]}(T₀; p₀)·Π(z; h/k)·(1 + O(h/k)), and (1/k)·log|F(z; e^{2πih/k})| → Vol(z)/(2πh).

So Observation M105 is now a theorem, in a much larger range. Not proved: all odd h. The criterion can fail for one prime of h (it does for 14 pairs (r, ℓ) with ℓ·r ≤ 9999) and then another prime of h has always worked. *(23 Dec 2026: with the criterion of Theorem 303 of v272, one prime above ℓ, these 14 pairs pass as well; no failure of that criterion is known.)*

## 1. The reduction

**Two standard facts** (cyclotomic fields; e.g. Washington, *Introduction to cyclotomic fields*, §1–2, quoted from memory). Let ξ be a root of unity of order N > 1 and 𝔓 a prime ideal of the ring ℤ̄ of all algebraic integers, containing the prime number ℓ.

- (C1) If N is a power of ℓ, then 1 − ξ ∈ 𝔓. (Π over the primitive N-th roots of (1 − ξ′) = Φ_N(1) = ℓ, and each 1 − ξ′ is a unit multiple of 1 − ξ; so (1 − ξ)^{φ(N)} ∈ 𝔓.)
- (C2) If ℓ ∤ N, then 1 − ξ ∉ 𝔓. (Π_{j=1}^{N−1}(1 − ξ^j) = N, so 1 − ξ divides N, and N ∉ 𝔓.)

**Lemma P354 (proved).** Let ℓ be a prime divisor of h, h = ℓ^a·r with ℓ ∤ r, and write p = p_r·p_ℓ with p_r of order r and p_ℓ of order ℓ^a. Let 𝔓 ⊂ ℤ̄ be a prime ideal containing ℓ. Then:

- (i) p ≡ p_r (mod 𝔓), and p_r has order exactly r modulo 𝔓;
- (ii) c_n ∈ 𝔓 for (r − 1)/2 < n ≤ (h − 1)/2;
- (iii) c_n ≡ (−1)ⁿ·p_r^{n(n+1)}·(p_r; p_r²)ₙ (mod 𝔓) for 0 ≤ n ≤ (r − 1)/2.

So 𝒲_{[h]}(T; p) ≡ 𝒲_{[r]}(T; p_r) (mod 𝔓) coefficient by coefficient, with 𝒲_{[1]} := 1. The same holds for p⁻¹ in place of p, with p_r⁻¹.

Proof. (i) p_ℓ ≡ 1 by (C1); the powers p_r^j, 0 ≤ j < r, are different modulo 𝔓 by (C2). (ii) For n > (r − 1)/2 the product (p; p²)ₙ contains the factor with j = (r − 1)/2, which is 1 − p^r = 1 − p_ℓ^r, and p_ℓ^r has order ℓ^a; (C1). (iii) from (i). ∎

Check 1 confirms the pattern of divisibility on the norms of the c_n for h = 9, 15, 21, 25, 45.

## 2. The criterion

For odd r ≥ 1 and a primitive r-th root of unity ρ put d_r = (r − 1)/2 and

  A_r(T) := 𝒲_{[r]}(T; ρ),  B_r(T) := T^{d_r}·𝒲_{[r]}(1/T; ρ⁻¹),  R_r := Res_T(A_r, B_r) ∈ ℤ[ρ],  N_r := Norm_{ℚ(ρ)/ℚ}(R_r) ∈ ℤ.

B_r is monic of degree d_r (its leading coefficient is the constant term 1 of 𝒲_{[r]}), so R_r = ±Π_{B_r(β)=0} A_r(β). N_r does not depend on ρ. For r = 1: A₁ = B₁ = 1, R₁ = N₁ = 1.

**Theorem 293 (proved, given Lemma P354).** Let h ≥ 3 be odd. Suppose there is a prime ℓ | h, h = ℓ^a·r with ℓ ∤ r, such that ℓ ∤ N_r. Then for every primitive h-th root of unity p there is no pair T, T′ with 𝒲_{[h]}(T; p) = 0, 𝒲_{[h]}(T′; p⁻¹) = 0 and T·T′ = 1. In particular 𝒲_{[h]}(T; p) ≠ 0 for |T| = 1.

Proof. If |T| = 1 and 𝒲_{[h]}(T; p) = 0, then T′ := T̄ = 1/T satisfies 𝒲_{[h]}(T′; p⁻¹) = 0, because the conjugates of the coefficients c_n(p) are c_n(p⁻¹). So it is enough to exclude such pairs.

Let T, T′ be such a pair. Since c₀ = 1, the number 1/T is a root of the monic polynomial Σ c_n·X^{d−n} with coefficients in ℤ̄; so 1/T ∈ ℤ̄, and likewise 1/T′ ∈ ℤ̄. As T = 1/T′ and T′ = 1/T, both T and T′ are units of ℤ̄.

Take a prime ideal 𝔓 of ℤ̄ containing ℓ, and write x̃ for the class of x in the field ℤ̄/𝔓. By Lemma P354, 0 = 𝒲_{[h]}(T; p) ≡ 𝒲_{[r]}(T̃; p̃_r) and 0 = 𝒲_{[h]}(T′; p⁻¹) ≡ 𝒲_{[r]}(T̃⁻¹; p̃_r⁻¹). For r = 1 the first says 0 = 1: impossible. For r ≥ 3, T̃ ≠ 0 is a common root of the reductions of A_r and B_r formed with ρ = p_r. The roots β of the monic polynomial B_r are algebraic integers, and their classes are the roots of its reduction, so T̃ = β̃ for one of them and R_r = ±Π A_r(β) ≡ 0 (mod 𝔓). Hence R_r lies in the prime ideal 𝔓 ∩ ℤ[p_r] above ℓ, and ℓ divides its norm N_r. This contradicts the assumption. ∎

The proof for a prime power is one line: modulo a prime above ℓ, 𝒲_{[ℓ^a]}(T; p) ≡ 1 for every algebraic integer T, and a zero on the unit circle is an algebraic integer.

**Corollary 125 (proved; (3), (4) with the exact computations of §3).** 𝒲_{[h]}(T; p) has no zero on |T| = 1, for every primitive h-th root of unity p, in each of the following cases:

1. h = ℓ^a, ℓ an odd prime, a ≥ 1;
2. h = 3·ℓ^a, ℓ ≥ 5 prime, a ≥ 1;
3. h = 5·ℓ^a with ℓ ∉ {5, 29}, and h = 7·ℓ^a with ℓ ∉ {7, 338687};
4. every odd h with 3 ≤ h ≤ 9999.

Proof. (1) r = 1. (2) r = 3: A₃ = 1 − c·T with c = ρ²(1 − ρ), B₃ = T − c′ with c′ = ρ⁻²(1 − ρ⁻¹), R₃ = 1 − c·c′ = 1 − (1 − ρ)(1 − ρ⁻¹) = 1 − 3 = −2, N₃ = 4, and ℓ is odd. (3) N₅ = 29² and N₇ = 2⁶·338687² (§3). (4) §3. ∎

**Corollary 126 (proved, given Corollary 125 and Theorem 292, Corollary 124 of v260).** Let h be as in Corollary 125 and 0 < a < 1, z = e^{2πia}. Then m_h := min over |T| = 1 and the primitive h-th roots p of |𝒲_{[h]}(T; p)| is positive, and as k → ∞ through the even numbers prime to h:

  F(z; e^{2πih/k}) = 𝒲_{[h]}(T₀; p₀)·Π(z; h/k)·(1 + O_{a,h}(h/k)),  (1/k)·log|F(z; e^{2πih/k})| → Vol(z)/(2πh).

So for these numerators the volume rule holds at every z ≠ 1 on the unit circle, without exceptional sequences of denominators.

## 3. The computations (`psi_star/v261/no_zeros.py`)

**The norms N_r** (check 2). R_r is an algebraic integer, so N_r is an integer; it is computed as the product over the φ(r) embeddings of the Sylvester determinant, at a precision of 60 + 6r(r − 1) digits, and rounded (the distance to the nearest integer is below 10⁻⁴⁰ in each case). N₃ = 4, N₅ = 841 = 29², N₇ = 7341368574016 = 2⁶·338687², N₉ = 512009²·939349², N₁₁ = 19997²·2564930611²·104869399204747², N₁₃ = (a number of 41 digits)², N₁₅ = 419²·906539²·1589743711²·(19 digits)². All are squares, as they must be: complex conjugation sends R_r to ±R_r.

**The test in characteristic ℓ** (checks 3, 4). ℓ ∤ N_r is equivalent to: for every primitive r-th root of unity ρ in an algebraic closure of 𝔽_ℓ, the polynomials A_r, B_r formed with ρ are coprime. (R_r lies in a prime above ℓ exactly when the reductions have a common root; the primes above ℓ correspond to the orbits of ρ under ρ ↦ ρ^ℓ.) This is decided exactly: in 𝔽_{ℓ^f}, f the order of ℓ modulo r, one representative ρ of each orbit, and the gcd of two polynomials of degree (r − 1)/2 (python-flint, `fq_default_poly`). For r ≤ 15 and the 531 odd primes ℓ < 400 prime to r the test agrees with the divisibility of the integers N_r above (check 3).

**Odd h ≤ 9999** (check 4). For each of the 4999 numbers, the primes ℓ | h are tried in the order of increasing cofactor r; 1267 are prime powers. 3600 pairs (r, ℓ) were tested; 14 of them fail: (5, 29), (15, 419), (21, 41), (21, 167), (21, 211), (23, 47), (25, 349), (27, 53), (27, 109), (27, 271), (41, 163), (49, 197), (57, 7), (69, 137). In each of these cases the other prime of h, or one of the others, passes; for example h = 145 = 5·29 is certified through ℓ = 5, r = 29, and h = 399 = 57·7 through ℓ = 3 or 19. No odd h ≤ 9999 is left.

Check 5 (floating point, only a sanity test): the minimum of |𝒲_{[h]}| on 20000 points of the circle is 0.075, 0.21, 0.024, 0.054 for h = 15, 21, 45, 105.

## 3a. Another form of the statement, and why two failures at once are unlikely (added 22 Dec, after Mario's question "What about odd h?")

**Lemma P355 (proved).** Let Q = p², again a primitive h-th root of unity, and G_d(x; Q) := Σ_{m=0}^{d} Q^{m²}·x^m/(Q; Q)_m, the Rogers–Ramanujan series in x cut off at m = d = (h − 1)/2. Then

  𝒲_{[h]}(T; p) = (Q; Q)_d·T^d·G_d(p/T; Q).

So the statement "𝒲_{[h]} has no zero on |T| = 1" is the same as: **the cut-off Rogers–Ramanujan sum Σ_{m ≤ (h−1)/2} Q^{m²}x^m/(Q; Q)_m has no zero on |x| = 1, for every primitive h-th root of unity Q, h odd.**

Proof. Q^{(h+1)/2} = p^{h+1} = p, so p^{2j+1} = Q^{j+d+1} and (p; p²)ₙ = Π_{i=d+1}^{d+n}(1 − Q^i). With 1 − Q^i = −Q^{i−h}·(1 − Q^{h−i}) and h − i running from d down to d + 1 − n: (p; p²)ₙ = (−1)ⁿ·Q^{−nd+n(n−1)/2}·(Q; Q)_d/(Q; Q)_{d−n}. Hence c_n = Q^{n(n−d)}·(Q; Q)_d/(Q; Q)_{d−n}. Put m = d − n: n(n − d) = m(m − d) = m² − md and Q^{−d} = p^{1−h} = p, so c_n·Tⁿ = (Q; Q)_d·T^d·Q^{m²}(p/T)^m/(Q; Q)_m. ∎ (Checked in floating point for h = 5, 9, 15, 21: differences below 10⁻¹².)

**Observation M106 (computed, with a one-line proof of its consequence).** Of the 14 pairs (r, ℓ) with ℓ·r ≤ 9999 at which the criterion fails, 13 have ℓ ≡ ±1 (mod r); the exception is (57, 7), where 7 has order 3 modulo 57. The primes found in N_r for r ≤ 15 are of the same kind (29 ≡ −1 mod 5; 338687 ≡ −1 mod 7; 512009 ≡ −1, 939349 ≡ 1 mod 9; 19997 ≡ −1 mod 11; 419 ≡ −1 mod 15), next to 2 | N₇, where 2 has order 3. This is what one expects if R_r behaves like a random integer of the real subfield of ℚ(ρ): a prime ℓ divides its norm with a chance of about 1/ℓ for each prime ideal of degree one. *Consequence (proved):* for h = ℓ₁^a·ℓ₂^b the two conditions ℓ₁ ≡ ±1 (mod ℓ₂^b) and ℓ₂ ≡ ±1 (mod ℓ₁^a) cannot hold together (they give ℓ₁ ≥ ℓ₂ − 1 and ℓ₂ ≥ ℓ₁ − 1, and two odd primes do not differ by 1). So a number with two prime factors can escape Theorem 293 only through a failure of the rare second kind. This is a reason to expect that the criterion always works; it is not a proof.

## 3b. The zeros as h grows: no argument from the shape of the zero set alone (added 22 Dec; three directions proposed by ChatGPT, relayed by Mario: sizes of the coefficients, a reciprocal relation, the winding number)

Notation of Lemma P355: P_{h,Q}(x) = Σ_{m=0}^{d} a_m·x^m, a_m = Q^{m²}/(Q; Q)_m, Q any primitive h-th root of unity, h odd. The conjecture is for **every** primitive Q.

**Remark (proved; it is in the proof of Theorem 293).** A zero of P_{h,Q} on the circle gives a pair of zeros x, x′ of P_{h,Q} with x′ = 1/x̄ (a pair mirrored in the circle; x′ = x on the circle), and this is the vanishing of the resultant R_h. R_h = 0 does not depend on the choice of Q (the Galois group of ℚ(Q) permutes the choices). So **it is enough to show, for one primitive Q of one's choice, that P_{h,Q} has no mirrored pair of zeros**; this then gives the statement for all Q of order h. A proof may use a particular root, at the price of the stronger property.

**Observation M107 (computed; `psi_star/v261/zero_geometry_a.py`, `zero_geometry_b.py`, roots with mpmath at 40 and 60 digits).**

- (a) For Q = e^{2πi/h} the number of zeros of P_{h,Q} in |x| < 1 is ⌊h/5⌋ for all odd 5 ≤ h ≤ 71 and h = 81, 91, 101, 111, **except h = 39, 49, 59, 69, where it is ⌊h/5⌋ + 1**. For Q = e^{4πi/h} it is about h/10. For the other Q it varies irregularly (h = 31: between 2 and 7).
- (b) The exceptions come from one zero that lies close to the circle near x = Q^{1/2}·(1 + O(1/h)), that is near T = −1 in the variable of 𝒲: |x| − 1 = −0.002, −0.004, −0.004, −0.005 at h = 39, 49, 59, 69, and +0.009, +0.006 at h = 53, 63. As h grows, zeros move through the circle there.
- (c) The smallest mirror distance min |x·x̄′ − 1| over pairs of zeros is, for the best Q, between 0.07 and 0.54 for h ≤ 33; for Q = e^{2πi/h} it is of the size c/h with c between 0.12 and 3.3 for 35 ≤ h ≤ 111, and between 0.15 and 4.0 for h ≤ 33 (4.0 at h = 17; corrected by Opus's check, which took the range over all h). It is attained by one zero near the circle, except at h = 47, 81, 91 (Q = e^{2πi/h}). There the minimum comes from two different zeros with nearly the same argument, one at |x| ≈ 0.42–0.47 and one at |x| ≈ 2.1–2.3 (gap 0.050, 0.038, 0.012 against 0.054, 0.040, 0.034 for the zero nearest the circle; corrected by Opus's check, which recomputed the roots with two root finders). So R_h is also made small by mirrored pairs away from the circle.

**What this means for the three directions (assessment).**

1. *Sizes of the coefficients.* |a_m/a_{m−1}| = 1/(2|sin(πjm/h)|) for Q = e^{2πij/h}. For every Q some m ≤ d has jm/h close to an integer, so the sizes jump by factors of order h; no coefficient dominates on the circle, and the zeros come within 6·10⁻⁴ of it (v260). No sector or dominance argument was found.
2. *A reciprocal relation.* The coefficientwise conjugate of P_{h,Q} is P_{h,1/Q}, so the conjugate reciprocal of P_{h,Q} is the reversed polynomial x^d·P_{h,1/Q}(1/x) (corrected by Opus's check; it said P_{h,1/Q} itself). It is not a multiple of P_{h,Q}, since then every zero would lie in a mirrored pair; no relation between the two beyond the Remark above was found.
3. *Winding number.* By (a), (b) the winding number of P_{h,Q}(e^{it}) is not a fixed function of h such as ⌊h/5⌋: zeros cross the circle as h grows. So there is no deformation in h that keeps the circle free of zeros, and a proof by Rouché's theorem uniform in h is excluded. An analytic proof for Q = e^{2πi/h} would have to locate one zero near T = −1 to better than its distance from the circle (below 0.1/h); the statement is of arithmetic kind there, not of geometric kind.

So the reduction modulo the primes of h (Theorem 293) stays the only argument that proves anything, and the three directions give no proof. What they give is the Remark (one Q is enough) and the picture (a), (b).

## 3c. The fifth-order mock theta functions φ₀, φ₁ at odd roots of unity (added 22 Dec by Claude Opus 5.5, after reading arXiv:2106.12953, sent by Mario; not yet checked by a second instance)

Ramanujan's fifth-order functions are φ₀(q) = Σ q^{k²}(−q; q²)_k and φ₁(q) = Σ q^{(k+1)²}(−q; q²)_k. At an odd root of unity ζ the series for φ₀(−ζ), φ₁(−ζ) terminate at k = (h − 1)/2, and they are values of 𝒲_{[h]} on the unit circle:

  φ₀(−ζ) = Σ_k (−1)^k ζ^{k²}(ζ; ζ²)_k = 𝒲_{[h]}(1/ζ; ζ),  φ₁(−ζ) = −ζ·𝒲_{[h]}(ζ; ζ).

(Put T = 1/p or T = p in 𝒲_{[h]}(T; p) = Σ(−T)ⁿp^{n²+n}(p; p²)ₙ; (−1)^{k²} = (−1)^k and (−1)^{(k+1)²} = (−1)^{k+1}. Checked at 250 digits for all 788 primitive roots of odd order h ≤ 61, `psi_star/v261/el_bachraoui.py`.)

**Independent check of §3c** (Claude Fable 5.2, 22 Dec 2026, at Mario's request to check the e-mail draft to the author; `psi_star/v261/check_3c.py`, `run_log_check_3c.txt`, own code). **One correction, made in place: the sign of φ₁.** φ₁(−ζ) = −ζ·𝒲_{[h]}(ζ; ζ), not +ζ·𝒲_{[h]}(ζ; ζ): the first version, the library row and `el_bachraoui.py` (its function `phi` puts (−1)^k in front of ζ^{(k+1)²}, which is −φ₁(−ζ); the script is left as it is) had the plus sign. Nothing else depends on the sign; Corollary 127 is unaffected. Tested: (1) both identities with φ₀, φ₁ evaluated from their definitions at q = −ζ, 788 roots, error 10⁻⁷⁶; (2) the last term has modulus √h and the sum of the others is 10.3, 25.6, 52.2 at h = 51, 201, 801, as stated below; (3) the smallest moduli over all primitive roots of odd order h ≤ 151 are |φ₀(−ζ)| = 0.105 (h = 135) and |φ₁(−ζ)| = 0.157 (h = 55). The reading of the paper below was compared with the text of arXiv:2106.12953 (HTML copy, read in parts through a page reader, not the PDF): Definition 1 sets M_{j,ζ} := sup{f(ζ)}, a set with one element, and M_j := inf over the primitive roots ζ of odd order; the proof of Theorem 1 ends with |φ(ζ)| ≥ √n − |Σ_{k ≤ (n−3)/2} …| ≥ √n − M₁ > 0. So the description is right, and one can say more: M_j is an infimum of the function's own values, so it is not an upper bound for anything. The paper is published (Springer, September 2021, according to the author's university page; journal not looked up, published text not seen); its published abstract says 'does not vanish'. **No gap found in Corollary 127.** *(Added 22 Dec 2026, evening: the author, asked by Mario about this step, confirmed that the constants of Definition 1 do not provide the upper bounds used in the proofs, and wrote that he has submitted a corrected version with new proofs of Theorems 1 to 5 to arXiv under the same number. Not yet announced; not yet read. When it is: compare the new constants with Corollary 127. If the new proof gives an explicit bound C ≤ 9999 for φ₀(−q) or φ₁(−q), then together with Corollary 127 (every odd order ≤ 9999) the non-vanishing would hold for every odd order, which is the paper's Conjecture 1 for these two functions. That is a possibility to test, not a claim.)*

**Corollary 127 (proved, from Corollary 125).** φ₀(−ζ) ≠ 0 and φ₁(−ζ) ≠ 0 for every primitive root of unity ζ whose odd order h is in the range of Corollary 125: all prime powers, 3ℓ^a, 5ℓ^a (ℓ ≠ 29), 7ℓ^a (ℓ ≠ 338687), and every odd h ≤ 9999. Proof: |1/ζ| = |ζ| = 1, and 𝒲_{[h]}(·; ζ) has no zero on the circle. ∎

**The literature.** M. El Bachraoui, *On the vanishing of some mock theta functions at odd roots of unity*, arXiv:2106.12953 (2021), states as Theorem 4 that φ₀(−q), φ₁(−q) do not vanish at the primitive n-th roots of unity for odd n > M₆², M₇² (constants defined there). It does the same for the sixth-order φ, ψ, λ, μ, ρ, σ, the eighth-order S₀, S₁, U₀, U₁ and the second-order u (Theorems 1–5), and conjectures non-vanishing for every odd n (Conjecture 1). The abstract says "does vanish" for large n; the body says the opposite, so that is a slip in the abstract. The method: the last term of the terminating sum has modulus exactly √n (a Gauss-sum computation, his (11), (12); for us |c_{(h−1)/2}| = |(p; p²)_{(h−1)/2}| = √h). The sum of the other terms is then bounded by a constant M_j. **That step is not justified.** M_j is defined as an infimum over ζ of a bound on the function's value f(ζ), but the sum it is applied to is f(ζ) minus the last term, a different quantity. Numerically these partial sums are not bounded: for φ₀(−ζ) they exceed √h already at h = 51 (10.3 against 7.1), and they reach 52.2 against √801 = 28.3 at h = 801 (`run_log_el_bachraoui.txt`). So the large-n theorems of that paper are unproved as written. Corollary 127 is a proof for φ₀, φ₁ in the range above, by a different, arithmetic route; for all odd h it is the open question 1 of §4. The paper's other functions have denominators (−ζ; ζ)_{2k} or (−ζ²; ζ²)_k and are not values of 𝒲_{[h]}; whether Lemma P354's reduction applies to them was not looked at.

## 4. Open

1. All odd h. *(23 Dec 2026: the obstruction is weaker than this item says; see v272 §3. A failure needs ℓ | R_r in ℤ[ρ], hence ℓ^{φ(r)} | N_r, for every prime ℓ of h, not only ℓ | N_r.)* Theorem 293 needs, for one prime ℓ of h, that ℓ ∤ N_r for the cofactor r. For h with two prime factors, h = ℓ₁^a·ℓ₂^b, this could fail only if ℓ₁ | N_{ℓ₂^b} and ℓ₂ | N_{ℓ₁^a} at the same time; no such pair exists below 10⁴. Whether one exists at all is not known. A proof for all h would need a second argument for such pairs, for example one that uses both primes, or the size of the roots. What was tried on 22 Dec and did not give a proof: an argument from sizes (the roots come within 6·10⁻⁴ of the circle, so there is no margin); a closed form for R_r (R₃ = −2, but N₅ = 29² shows no pattern); induction over the prime factors (the reduction gives a common root in characteristic ℓ only, not in characteristic 0). The form of Lemma P355 is the one to show to a number theorist or to look for in the literature. Literature (one web search on 22 Dec, "zeros of the truncated Rogers–Ramanujan series at roots of unity"): nothing found on this cut-off sum; that is 'not found', not 'new'. arXiv:2106.12953 (El Bachraoui): read on 22 Dec by Opus, see §3c; its functions φ₀(−q), φ₁(−q) are values of 𝒲_{[h]} on the circle, so for those two the question is the same one (Corollary 127), and its large-n proof has a gap. Status after 22 Dec (agreed with ChatGPT's relayed assessment): stop here until there is a new arithmetic idea; the resultant of P_{h,Q} with its conjugate reciprocal, proposed there as the object to study, is R_h of Theorem 293. Observation M107 is a diagnostic and not a conjecture to pursue.
2. N_r ≠ 0 for every r (it is the statement itself, for r, in the stronger form "no pair of reciprocal roots"); known for r ≤ 9999 only through Corollary 125 (4), which certifies the weaker statement for each h and the stronger one for the cofactors that pass.
3. The size of m_h, the minimum of |𝒲_{[h]}| on the circle (it enters the constant of Corollary 126): 0.73 for h = 3; the roots come as close as 6·10⁻⁴ to the circle at h = 25 (v260).
