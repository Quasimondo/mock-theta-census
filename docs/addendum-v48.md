# Mock theta search: addendum v48 (answers to stress test round 4: 𝒪(q) at every root of unity; OE(n) as a sum over roots of unity with dual terms)

Session of 29 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Task: answer the findings of `docs/psi-star-stress-test-v4.md` on Part 13 (F2, F3, F5), in particular derive the constants it fitted at q = ±i and e^{±2πi/3}, settle the irregularity it saw at sixth roots of unity, and extend the conjecture on OE(n). Scripts and output are in `psi_star/v48/`.

**Independent check** (Claude Opus, 30 Nov 2026, `psi_star/v48/check_v48.py`, own code: direct summation of 𝒪(ζe^{−w}) with the precision set from the largest term; nothing from `roots.py`; a spot check of §3–§4, while stress test round 5 runs). (a) N = 3: with v48's closed forms (c₀² and c₁/c₀ … c₄/c₀), (𝒪e^{−π²/(180w)}/series)²/c₀² − 1 is 2.6·10⁻⁹ at |w| = 1/200 and 8.5·10⁻¹¹ at 1/400 on arg w = 0, ±0.6, 1.2, falling by 2⁵ as the first omitted term w⁵ does; |c₀|² = 4/√5. (b) N = 6, the vanishing constant (§4): on arg w = +0.6 the sum is w·c₁e^{iCl₂/(18w)}(1 + c₂/c₁·w + c₃/c₁·w²) + c₀e^{−iCl₂/(18w)}(…) with c₁ = e^{πi/4}3^{1/12}, to 6.5·10⁻⁴, 8·10⁻⁵, 1·10⁻⁵ at |w| = 1/200, 1/400, 1/800 (falling as w³, the truncation); |𝒪| = 3.285 at 1/200 as in §4; on arg w = −0.6, c₀ = e^{πi/4}3^{−1/12} with the series to w² holds to 1.2·10⁻⁶ … 1.8·10⁻⁸, and |𝒪| = 531.5. (c) N = 4: the constants i(3(2+√3))^{−1/4} and (3(2−√3))^{−1/4} with c₁/c₀ on the rays where each dominates, to 2.9·10⁻⁵ → 7.2·10⁻⁶ and 7.2·10⁻⁶ → 1.8·10⁻⁶ (falling as w²). Not checked here: the selection rule beyond these three roots, the large orders (§5), the counts and the dual terms (§6, §7), Proposition K; these are the subject of round 5 (`docs/psi-star-stress-test-brief-v5.md`).

*Further check (Claude Opus, 9 Dec 2026, `psi_star/v49/check_further_v48_49.py`, own Φ_b and contour from my check of v12; the state integrals by quadrature, not from Proposition J; 30 digits):* Proposition K at x = 0.3 + 0.2i, 0.7 + 0.5i, −0.4 + 0.6i (≤ 1.1·10⁻²⁷ relative), and B₁(p) = 𝒪(−p).

- §0 item 7, §8 and §10 item 4, the 34-term sum: it gives OE(n) by rounding at the eight n listed in §8, not in general (it is off by ½ or more at 31 of 418 further n ≤ 6001).
- §2, the selection rule: it describes the expansion to all orders in w. At odd N a second exponential is present beyond all orders (the second saddle; v49 §2–§5).
- §0 item 6 and §7, the dual factor: it is the factor seen in directions near the imaginary axis of w. At real w the dual coefficients depend on the resummation. Round 5 confirms the factor 𝒪(ζ̄·e^{−4π²/(N²w)}) at N = 2, 4, 6, 8 in those directions.

Labels: **proved** (a complete argument is written here or in an earlier addendum; nobody else has checked it), **derivation** (formal, no error bounds), **verified** (numerics), **literature**.

Notation. 𝒪(q) = Σ_{m≥0} q^{m(m+1)/2}/(q²;q²)_m = Σ OE(n)qⁿ, the generating function of odd-even partitions (v43). e(t) = e^{2πit}, Cl₂ = Cl₂(π/3) = 1.0149416. ζ = e(p/N) is a primitive N-th root of unity, and q = ζ·e^{−w} with Re w > 0.

---

## 0. Summary

1. **The expansion at every root of unity (derivation; selection of saddles verified numerically).**
   - N odd: 𝒪(ζe^{−w}) ~ e^{π²/(20N²w)}·(c₀ + c₁w + c₂w² + …).
   - N even: 𝒪(ζe^{−w}) ~ e^{2iCl₂/(N²w)}·(c₀⁺ + c₁⁺w + …) + e^{−2iCl₂/(N²w)}·(c₀⁻ + c₁⁻w + …).
   - The coefficients are computed to any order by `roots.py` (§1). Against direct summation the truncated expansions have errors of the size of the first omitted term, on five rays, for all 24 classes of roots with N ≤ 12 (§2).
2. **Closed forms at N = 3, 4, 6 (verified by PSLQ at 120 digits; §3).**
   - N = 3: c₀² = 3/2 − √5/10 + i·(√3/2 + √15/10), c₁/c₀ = −11√5/40 − i√3/20, c₂/c₀ = 4089/3200 + 17i√15/160. This confirms the stress test's fitted values, including the real part of c₂/c₀ that it could not identify.
   - N = 4: the two constants are (3(2 ± √3))^{−1/4}, and the first coefficients are those published by Folsom–Males–Rolen–Storzer for v₁, with z = −w.
   - N = 6: c₀⁻ = e^{πi/4}·3^{−1/12}, and **c₀⁺ = 0**. (The expansions at N = 3 and N = 6 are proved to every order in v216, Theorems 228 and 229, and c₀⁺ = 0 is Corollary 79 there.)
3. **The irregularity at sixth roots of unity is explained (§4).** At ζ = e(1/6) the exponential e^{+iCl₂/(18w)} has leading constant zero. Its series starts one order later, w·e^{iCl₂/(18w)}·(c₁⁺ + …) with c₁⁺ = e^{πi/4}·3^{1/12}. A fit of the form C·e^{E/w} to such a function returns a shifted exponent, which is what the stress test saw.
4. **Large orders (verified to 10⁻¹²–10⁻¹⁵; §5).**
   - The Borel singularity −2π²/5 of the q = 1 series is the second solution x = (3 + √5)/2 of the saddle equation (1 − x)² = x. The Stokes constant is 1/π. This answers open item 3 of v45.
   - At q = ±i the large-order behaviour of each series is governed by a saddle that is **not** present in the expansion.
5. **The counts: a sum over all roots of unity (derivation; verified against exact OE(n) to n = 40 001; §6).** Each root contributes Bessel sums Z_N(n), of size e^{ρ_N√n} with ρ_N = π/(√5·N) for N odd and 2√Cl₂/N for N even. So after N = 1, 2 the order is N = 4, 3, 6, 5, 8, 10, 7, 12, …, as the stress test found for 4 and 3.
6. **Dual terms (§7).** After all Z_N with N ≤ 30 a remainder of size e^{0.16√n} is left. It is −1 times the N = 2 term with the exponents ±iCl₂/2 replaced by ±iCl₂/2 − π².
   - **Proposition K (proved, given Proposition J of v43 and Theorem 31 of v41):** an exact formula for 𝒪(−q) as two state integrals times two q-series in the dual nome p = e^{−π²/w}, one of which is 𝒪(−p).
   - **Numerically**, in directions near the imaginary axis of w, the whole expansion at q = −1 is multiplied by 𝒪(−p) = 1 − p − 2p³ − …: the coefficient of p is −1 to 4·10⁻⁶, that of p² is 0 to 0.02, that of p³ is −2 to 0.03.
   - At q = ±i the first dual coefficient is ∓i (fitted: −0.12 − 1.01i and −0.04 − 1.05i).
7. **With all 34 terms of rate ≥ 0.067** the formula gives OE(40 000), a 118-digit number, up to 5·10², and OE(n) up to less than 0.4 for the eight tested n ≤ 2001 (§6, §8). At other n the difference reaches ½ and more (v49 §1), so the sum is an approximation with an error of order 1 there, not a formula for OE(n) by rounding.

What is not done: error bounds (everything in §1–§7 except Proposition K is formal or numerical), a derivation of the selection rule of §2, the dual series at roots of order ≥ 4, and a proof that the factor at q = −1 is 𝒪(−p).

---

## 1. The expansion at a root of unity (derivation)

**Setting.** Let N′ be the order of ζ² (N′ = N for N odd, N/2 for N even). Let L be the smallest multiple of N′ with N | L² (L = N/2 if 4 | N, L = N otherwise), and t = L/N′ ∈ {1, 2}. Write m = Lk + r with 0 ≤ r < L, Q = e^{−h}, h = 2Lw.

- ζ^{m(m+1)/2} = ζ^{r(r+1)/2}·sᵏ with s = ζ^{L(L+2r+1)/2}.
- e^{−w·m(m+1)/2} = Q^{Ak²/2 + Bk + r(r+1)/(4L)} with A = L/2, B = (2r+1)/4.
- 1/(q²;q²)_m = (1/(q²;q²)_∞)·Π_{j=1}^{L} (c_j·Q^{a_j+k}; Q)_∞ with c_j = ζ^{2j}, a_j = j/L + [j ≤ r].

**Poisson.** As a function of k the summand is entire and vanishes at k = −1, −2, … (the factor j = L). So Σ_{k≥0} = Σ_{n∈ℤ} ∫_ℝ (summand)·e^{2πink} dk.

**The integrand.** From log(c·x·Q^a; Q)_∞ = −Σ_{j≥0} B_j(1 − a)·h^{j−1}·Li_{2−j}(cx)/j! (B_j the Bernoulli polynomials), with u = −hk and x = e^u, the integrand is exp(Φ(u)/h + ℓ₀(u) + h·ℓ₁(u) + …), where

  Φ(u) = −Σ_j Li₂(c_j e^u) − Au²/2 − λ_n u,  λ_n = log s + 2πin.

**Saddles.** Σ_j log(1 − c_j x) = t·log(1 − x^{N′}), so the saddles satisfy (1 − y)² = σy with y = x₀^{N′} and σᵗ = s². The ones used below have σ = 1, y = (3 − √5)/2 for N odd, and σ = −1, y = e^{±πi/3} for N even. `roots.candidates` lists all of them with their Poisson index n.

**The expansion at one saddle.** With D = −Φ″(u₀) = A + Σ_j c_jx₀/(1 − c_jx₀) and g₀ = x₀^B·Π_j (1 − c_jx₀)^{1/2 − a_j},

  ∫ ~ (1/h)·e^{Φ(u₀)/h}·g₀·√(2πh/D)·(1 + a₁h + a₂h² + …).

The a_k are computed by substituting u = u₀ + √h·v and expanding. The exponent is a series in √h with polynomial coefficients E_i(v), its exponential F satisfies i·F_i = Σ_k k·E_k·F_{i−k}, and the Gaussian moments of F_{2k} give a_k. `roots.series` does this in ball arithmetic. Order 78 at q = 1 takes 18 seconds.

**The prefactor.** By the transformation of η, 1/(q²;q²)_∞ = ω·√(N′w/π)·e^{π²/(12N′²w) − w/12}·(1 + O(e^{−2π²/(N′²w)})), with ω = e^{πi·s(h, N′)}, s the Dedekind sum and h/N′ = 2p/N in lowest terms.

**Result.** Each saddle contributes C·e^{E/w}·(1 + d₁w + d₂w² + …) with

  E = Φ(u₀)/(2L) + π²/(12N′²),  C = ω·ζ^{r(r+1)/2}·g₀/√(tD),

and the d_k from the a_k and the factor e^{−w(1/12 + r(r+1)/2)}.

Checks of the machinery: at q = 1 it gives √(2/√5), π²/20 and −√5/40; at q = −1 it gives the constant (1 ± i)·½·√(2/√3), ±iCl₂/2 and ∓17√3·i/216, as in v45, by a different decomposition (L = 2 and two residues here; one sum with s = i there).

---

## 2. Which saddles are present (verified)

The derivation does not say which saddles each Poisson integral passes through. I decided it numerically.

**Rule.** In every direction |arg w| < π/2 the asymptotic expansion in powers of w consists of the principal saddles only: x₀ = y^{1/N′} with the principal root, y = (3 − √5)/2 for N odd and y = e^{±πi/3} for N even. This is a statement about the expansion to all orders in w, not about everything that is present: at odd N a second exponential, with exponent E′ = E − 8π²/(5N²), is there beyond all orders and is visible near the imaginary axis (the second saddle; v49 §2–§5).

- For N odd each residue r has one such saddle.
- For N ≡ 2 (mod 4) each residue has both, x₀ = e^{±πi/(3N′)}.
- For 4 | N each residue has exactly one of the two: its partial sum over m ≡ r (mod L) is a single exponential.

**Evidence.**
- `s1_select.py` fits, for each residue class separately, the directly summed partial sum by all saddles of that class with free multipliers. At q = i the multipliers are 1.00000 for the principal saddle and below 10⁻⁷ for the other one where that one would dominate (for example |S₀| = 1.36·10⁻⁴ on arg w = 0.6, where the other saddle of r = 0 would give 4.2·10³).
- `s2_rule.py` compares 𝒪(ζe^{−w}), summed directly, with the expansion truncated at w¹², on the rays arg w = 0, ±0.6, ±1.2. The error falls by 4^{12.2}…4^{13.8} from |w| = 1/100 to 1/400 for N ≤ 9, as the first omitted term does. For N = 10, 11, 12 the series is not yet useful at |w| = 1/100 (h = 2Lw is too large), and at 1/400 the errors are 10⁻⁷…10⁻⁶ (§8).

A first guess at the rule, "the saddles with Re x₀ > 0", was wrong and was caught by the second test: it gives exactly twice the right answer for N = 8, 10, 12.

---

## 3. Results

**Shape.**
- N odd: one exponential, E = π²/(20N²).
- N even: two exponentials, E = ±2iCl₂/N² (N = 2: ±iCl₂/2; N = 4: ±iCl₂/8; N = 6: ±iCl₂/18).

This is the picture of the stress test's P3.9 and P3.10, now with all constants.

**N = 3, ζ = e(1/3)** (exact identification by PSLQ in ℚ(√5, √−3), 120 digits):

  c₀² = 3/2 − √5/10 + i·(√3/2 + √15/10)  (|c₀|² = 4/√5),
  c₁/c₀ = −11√5/40 − i·√3/20,
  c₂/c₀ = 4089/3200 + i·17√15/160,
  c₃/c₀ = −1137419√5/384000 − i·195559√3/192000,
  c₄/c₀ = 939698507/20480000 + i·5229373√15/1536000.

**N = 4, ζ = i** (in ℚ(√3, i); the expansion with these constants and coefficients is proved in v215, Theorem 227 and Corollary 77, to every order):

| E | c₀ | c₁/c₀ | c₂/c₀ | c₃/c₀ |
|---|---|---|---|---|
| +iCl₂/8 | i·(3(2 + √3))^{−1/4} = 0.5466795 i | −(1/3 + 77√3/216)·i | −89449/31104 − 647√3/648 | (1281421/93312 + 1342779241√3/100776960)·i |
| −iCl₂/8 | (3(2 − √3))^{−1/4} = 1.0561037 | −(1/3 − 77√3/216)·i | −89449/31104 + 647√3/648 | (1281421/93312 − 1342779241√3/100776960)·i |

- The stress test found the two moduli numerically (C₊, C₋ with C₋² ± |C₊|² = √2, √(2/3)).
- **Literature.** The two constants are 2γ^∓ of Theorem 1.2 (3) of Folsom–Males–Rolen–Storzer (arXiv:2305.16654) for v₁(q), and c₁/c₀, c₂/c₀ are their two published coefficients with z = −w (reproduced in v47). So the two exponentials of 𝒪 at q = i carry the same series as those of v₁ at fourth roots, as far as these are published. c₃/c₀ and c₄/c₀ (in the run log) are not in their paper. Stress test round 4b (`docs/psi-star-stress-test-v4b.md`, written while this addendum was in progress) makes the same identification of the constants from its own fits.

**N = 6, ζ = e(1/6)**:

- E = −iCl₂/18: c₀ = e^{πi/4}·3^{−1/12} (c₀¹² = −1/3), c₁/c₀ = −5√3·i/72, c₂/c₀ = 101/128, c₃/c₀ = 19480177√3·i/3732480.
- E = +iCl₂/18: c₀ = 0 (to 270 digits), c₁ = e^{πi/4}·3^{1/12} (c₁¹² = −3), c₂/c₁ = −439√3·i/72, c₃/c₁ = −642881/3456.

**All N.** `c1_closed.py` (d) lists E, c₀ and |c₀|² for the 24 classes with N ≤ 12. Two observations (verified, not explained):
- For N odd the numbers v(ζ) = (√5/2)·|c₀(ζ)|² over the classes p < N/2 have integer sum and integer product for N = 3, …, 15: (2, 2), (5, 5), (11, 13), (15, 19), (38, 2861), (59, 2575), (95, 775). For N = 5 they are (5 ∓ √5)/2. So they look like algebraic integers of the real cyclotomic field.
- For N even they are not of this kind (N = 6 has 3^{−1/6}).

---

## 4. The sixth roots of unity

The stress test (F2, P3.10) found at q = e(1/6) the exponent −iCl₂/18 on one side and "≈ −0.0008 + 0.0554i instead of +iCl₂/18 = 0.0564i" on the other.

At ζ = e(1/6) each residue class r = 0, …, 5 has both saddles x₀ = e^{±πi/9}, with constants C_r^±. The six constants C_r^+ of the exponential e^{+iCl₂/(18w)} are

  0.508751, 0.332064·i, −0.176687, −0.508751·i, −0.332064, 0.176687·i,

and their sum is zero. The series of the six classes differ, so the sum of the six terms is

  e^{iCl₂/(18w)}·(c₁w + c₂w² + …),  c₁ = e^{πi/4}·3^{1/12} = 0.774899·(1 + i).

So the exponent is +iCl₂/18, as expected, and the leading power of w is one higher. On the ray arg w = 0.6 at |w| = 1/200 this gives |𝒪| = 3.29, against 531 on the ray arg w = −0.6, where the other exponential has c₀ ≠ 0. At ζ = e(5/6) the two exponentials change roles.

I found no such zero at the other roots with N ≤ 12 (the table of `c1_closed.py`).

---

## 5. Large orders

For a series e^{E/w}·(c₀ + c₁w + …) whose partner saddle has exponent E′ and series c₀′ + c₁′w + …, resurgence predicts

  c_j ~ (±1/(2πi))·Σ_k c_k′·Γ(j − k)/S^{j−k},  S = E − E′.

All limits below are taken by Richardson extrapolation in 1/j (`b1_borel.py`). At q = 1 and q = −1 the partner coefficients are c_k′ = (−1)^k·c_k·(c₀′/c₀) (v213, Corollary 76), and with them the relation holds with the constants 1/π and 1/(2π) to 10⁻¹⁹ at j = 60 (v214, Observation M86).

| point | series | S | prediction | found |
|---|---|---|---|---|
| q = 1 | 70 terms | −2π²/5 | c_j·S^j/(c₀Γ(j)) → 1/π | 0.3183098861837973 (relative 2·10⁻¹⁴) |
| q = −1 | E = iCl₂/2, 46 terms | iCl₂ | modulus 1/(2π) | to 5·10⁻¹⁵ |
| q = i | E = −iCl₂/8, 40 terms | −iCl₂/4 | \|c₀′/(2πc₀)\| = 0.0823846607888 | to 2·10⁻¹⁴ |
| q = i | E = +iCl₂/8, 40 terms | +iCl₂/4 | 0.307463739828 | to 2·10⁻¹⁵ |
| q = e(1/6) | E = −iCl₂/18 (partner has c₀′ = 0), 34 terms | −iCl₂/9 | c_j·S^{j−1}/(c₀Γ(j−1)) → c₁′/(2πi·c₀) | to 10⁻¹² |
| q = e(1/6) | E = +iCl₂/18 (own c₀ = 0), 34 terms | +iCl₂/9 | c_j·S^j/Γ(j) → c₀′/(2πi) | to 10⁻¹⁴ |

**q = 1 (derivation and verification).** The stress test identified S = −2π²/5 as a number and asked which saddle it is. The saddle equation (1 − x)² = x has the second solution x = (3 + √5)/2. On the sheets where it is a saddle of the continued integrand, Φ = −4π²/15 + π²·(1 − 4j), j ∈ ℤ. For j = 0 this is 11π²/15, against Φ = −π²/15 at the first saddle. The difference −4π²/5 in the variable h = 2w is −2π²/5 in w. There are two conjugate sheets with |g₀/√D| equal to that of the first saddle, which gives 2/(2π) = 1/π.

**q = ±i.** Here the partner of each series is the saddle of the same residue class that the selection rule excludes (x₀ = e^{±5πi/6}). Its constant is the constant of the *other* exponential. So the absent saddles are seen in the large orders, as resurgence says they should be.

**Sixth roots.** The vanishing constant of §4 shifts the Gamma function by one, in both directions.

---

## 6. The counts (derivation; verified)

**Primary terms.** The expansion at ζ gives, with (1/2πi)∮ wʲ·e^{E/w + nw} dw = (E/n)^{(j+1)/2}·I_{j+1}(2√(En)),

  Z_ζ(n) = ζ^{−n}·Σ_E Σ_j c_j·(E/n)^{(j+1)/2}·I_{j+1}(2√(En)),  Z_N(n) = Σ_{ζ of order N} Z_ζ(n).

Z₁ = M and Z₂ = (−1)ⁿ·W of v44, v45. Z_N grows like e^{ρ_N√n} with

  ρ_N = π/(√5·N) (N odd),  ρ_N = 2√Cl₂/N (N even):

1.4050, 1.0074, then N = 4: 0.5037, 3: 0.4683, 6: 0.3358, 5: 0.2810, 8: 0.2519, 10: 0.2015, 7: 0.2007, 12: 0.1679, 9: 0.1561, …

**Test.** Exact OE(n) for n ≤ 40 001 (integer arithmetic), minus the terms in the order of their rates (`n1_counts.py`; 78 terms of the series at N = 1, 92 at N = 2, 40 at N = 3, 4, 26 for N ≤ 8, 14 for N ≤ 30). At n = 40 000 (OE has 118 digits), log₁₀ of the remainder before each term and of the term:

| term | rate | remainder before | term | remainder/term − 1 |
|---|---|---|---|---|
| Z₁ | 1.4050 | 117.931 | 117.931 | −1.7·10⁻³⁶ |
| Z₂ | 1.0074 | 82.151 | 82.151 | −2.6·10⁻⁴³ |
| Z₄ | 0.5037 | 39.572 | 39.572 | −2.2·10⁻⁴ |
| Z₃ | 0.4683 | 35.918 | 35.918 | 4.3·10⁻¹² |
| Z₆ | 0.3358 | 24.552 | 24.552 | −1.2·10⁻⁴ |
| Z₅ | 0.2810 | 20.636 | 20.635 | 2.1·10⁻³ |
| Z₈ | 0.2519 | 17.959 | 17.959 | −1.0·10⁻⁴ |
| Z₁₀ | 0.2015 | 13.969 | 13.843 | 0.34 |
| Z₇ | 0.2007 | 13.372 | 13.373 | −3.2·10⁻³ |
| Z₁₂ | 0.1679 | 10.880 | 10.844 | 0.086 |
| D₂,₁ (§7) | 0.1615 | 9.778 | 10.049 | −0.46 |
| Z₉ | 0.1561 | 9.715 | 9.726 | −0.023 |
| Z₁₄ | 0.1439 | 8.093 | 8.057 | 0.086 |
| … | | | | |
| after all 34 terms of rate ≥ 0.067 | | 2.728 | | |

The last column is small when the next term is well separated from the following ones (it is the relative size of what follows). Where two rates are close (Z₁₀ and Z₇; D₂,₁ and Z₉) it is not small for the first of the pair. The full table for n = 40 000 and 40 001 is in the run log.

So the stress test's F2 is confirmed and extended: the remainder after M and W is Z₄ + Z₃ + Z₆ + Z₅ + …, the fourth roots come first, and the sixth roots come before the fifth.

---

## 7. Dual terms at q = −1

**The observation.** With the Z_N for all N ≤ 30 subtracted, X(n) = OE(n) − Σ_{N≤30} Z_N(n) is not of the size of the next layer (ρ₃₂ = 0.063). It is 10^{5.9} at n = 20 000 and 10^{10.05} at n = 40 000, a rate near 0.16.

**What it is (verified).** Let Y_T(n) be Z₂(n) with the two exponents ±iCl₂/2 replaced by ±iCl₂/2 − π²T, and the same constants and series. Then (`d1_dual.py`)

| n | X/Y₁ | (X + Y₁)/Y₂ | (X + Y₁)/Y₃ |
|---|---|---|---|
| 12 000 | −1.00318 | −0.54 | −2.018 |
| 12 001 | −1.00300 | −0.58 | −1.998 |
| 40 000 | −1.0000038 | 0.021 | −2.026 |
| 40 001 | −1.0000036 | 0.022 | −2.118 |

(At n = 12 000 the terms Y₂ and Y₃ are of the same size, so the column for Y₂ is not informative there.) So X = −Y₁ − 2Y₃ + (smaller). Y_T has rate 2·Re√(−π²T + iCl₂/2) ≈ Cl₂/(2π√T): 0.1615 for T = 1, 0.0933 for T = 3.

In terms of the expansion: near q = −1, in directions near the imaginary axis of w (arg w close to ±π/2; these are the directions that the transfer to the coefficients uses),

  𝒪(−e^{−w}) ~ (1 − p − 2p³ + …)·[e^{iCl₂/(2w)}·(c₀⁺ + c₁⁺w + …) + e^{−iCl₂/(2w)}·(c₀⁻ + c₁⁻w + …)],  p = e^{−π²/w}.

The factor agrees with 𝒪(−p) = 1 − p − 2p³ − 2p⁵ + p⁶ − … as far as it is determined. At real w the dual coefficients depend on how the primary series is resummed (v49 §1), so the factor is defined by the directions near the imaginary axis. These terms are exponentially small beyond all orders in the w-plane on the radius. They matter for the coefficients because the exponent −π²T ± iCl₂/2 is not real: I_ν(2√(En)) still grows.

**Proposition K (proved, given Proposition J of v43 and Theorem 31 of v41).** Let Im x > 0, q = e^{πix}, p = e^{−πi/x}, u_k = b/2 + k/(2b), and J_k = e^{πiu_k²/2}·I(u_k)/c, the state integral of Proposition J. Then

  𝒪(−q) = ½·(1 + i)·J₁·A₃(p) + ½·(1 − i)·J₋₁·B₁(p),

with A₃(p) = Σ ε_n·p^{n(n+3)/2}/(p²;p²)_n, ε = (+, +, −, −), and B₁(p) = Σ ε′_n·p^{n(n+1)/2}/(p²;p²)_n, ε′ = (+, −, −, +). B₁(p) = 𝒪(−p).

Proof. Write G(z; q) = Σ zᵐq^{m(m+1)/2}/(q²;q²)_m, and e₁, o₁ for the even and odd parts in n of G(i; p), e₂, o₂ for those of G(ip; p). Proposition J for k = 1 and k = −1 reads J₁ = e₁·G(i; q) − o₁·G(−i; q) and J₋₁ = e₂·G(−i; q) − o₂·G(i; q). The determinant e₁e₂ − o₁o₂ is ½·[G(i; p)G(−ip; p) + G(ip; p)G(−i; p)] = 1 by Theorem 31 of v41 (its nome r is p here). So G(i; q) = e₂J₁ + o₁J₋₁ and G(−i; q) = o₂J₁ + e₁J₋₁. Now 𝒪(−q) = ½[(1 + i)G(i; q) + (1 − i)G(−i; q)], because (−1)^{m(m+1)/2} = Re((1 + i)·iᵐ). Collecting, the coefficient of J₋₁ is ½(1 − i)·(e₁ + i·o₁) and that of J₁ is ½(1 + i)·(e₂ − i·o₂), and e₁ + i·o₁ = B₁(p), e₂ − i·o₂ = A₃(p) by their sign patterns. ∎

Checked with the state integrals by quadrature at five x (|p| from 7·10⁻¹⁸ to 0.2): 10⁻²⁰ (`k1_dual.py`).

**What Proposition K does and does not give.**
- It shows where the dual nome comes from, and that 𝒪(−p) multiplies J₋₁ exactly.
- It does not give the factor in front of e^{+iCl₂/(2w)}: that needs the exponentially small terms of the state integrals themselves.
- For real q the same identities give 𝒪(−q) = Re[(1 + i)·J₁]/A₁(p), with A₁(p) = e₁ − i·o₁ = 1 + p − p⁶ − … (sign pattern (+, +, −, −); checked in `k1_dual.py`). If J₁ were a single exponential times its series beyond all orders, the factor would be 1/A₁(p) = 1 − p + p² − p³ + …. The counts rule this out: the coefficient of p² is 0 and that of p³ is −2. So the observed factor 𝒪(−p) means that J₁ itself carries the factor A₁(p)·𝒪(−p) = 1 − p² − 2p³ − ….

**q = ±i (verified, weaker).** After subtracting the terms of 𝒪(−p) up to p⁹ at q = −1, a least-squares fit over n = 40 000, …, 40 039 of the remainder by the two sums of Z₄ with E → E − π²/4 gives the coefficients −0.118 − 1.014i and −0.039 − 1.047i. With both fixed at −i the residual norm is 0.313, against 4.10 without the term and 0.306 for the free fit. So at q = i the expansion is multiplied by 1 − i·e^{−π²/(4w)} + …, the first two terms of 𝒪(−i·p′) with p′ = e^{−π²/(4w)}. The rate of this term is Cl₂/(4π) = 0.0808.

**The pattern.** At q = −1 and at q = ±i the data are consistent with: the expansion at ζ is multiplied by 𝒪(ζ̄·e^{−4π²/(N²w)}). I have not tested it at N ≥ 6 (rates below 0.054).

---

## 8. Numerical checks (`psi_star/v48/run_log.txt`)

| what | result |
|---|---|
| Selection rule: partial sums by residue, q = i, free multipliers (`s1_select.py`) | principal saddle 1.0000, the other \|μ\| < 4·10⁻⁸ where it would dominate |
| the same at q = −1 | both saddles of each residue 1.000000 (10⁻¹¹) |
| Expansion to w¹² against direct sums, 5 rays, \|w\| = 1/100 → 1/400 (`s2_rule.py`) | N = 1: 2.6·10⁻²⁶ → 3.9·10⁻³⁴; N = 2: 1.9·10⁻¹⁸ → 9.6·10⁻²⁷; N = 3: 5.9·10⁻¹⁴ → 9.7·10⁻²²; N = 4: 1.4·10⁻¹⁰ → 1.4·10⁻¹⁸; N = 5: 2.7·10⁻⁸ → 5.4·10⁻¹⁶; N = 6: 2.3·10⁻⁴ → 1.1·10⁻¹¹; N = 7: 1.3·10⁻⁴ → 3.2·10⁻¹²; N = 8: 4·10⁻³ → 1.1·10⁻¹⁰; N = 9: 0.06 → 1.9·10⁻⁹; N = 10, 11, 12 at 1/400: 1.1·10⁻⁷, 3·10⁻⁷, 3.5·10⁻⁶ |
| Closed forms at N = 3, 4, 6 (`c1_closed.py`) | PSLQ at 120 digits, coefficients up to order 5 (N = 3, 6) and 4 (N = 4) |
| c₀ = 0 at e(1/6), E = +iCl₂/18 | \|c₀\| < 10⁻²⁷⁰ |
| Large orders (`b1_borel.py`) | six limits, 10⁻¹² to 10⁻¹⁵ (§5) |
| Proposition K with state integrals (`k1_dual.py`) | ≤ 1.3·10⁻²⁰ at five x; with A₃ = B₁ = 1 the error is of order p |
| OE(n) − all 34 terms, n = 200, 201, 500, 501, 1000, 1001, 2000, 2001 | 0.003, −0.07, 0.09, −0.02, 0.21, −0.37, 0.05, −0.06 (rounding gives OE(n) at these eight n; not in general, see v49 §1) |
| the same at n = 6000, 6001, 12 000, 12 001, 20 000, 20 001 | 0.18, −0.67, −3.2, 3.8, −1.4, −5.8 |
| the same at n = 40 000, 40 001 (OE ≈ 10¹¹⁸) | 5.3·10², 5.3·10²: relative 6·10⁻¹¹⁶ |
| Dual coefficients at q = −1 (`d1_dual.py`) | −1 (4·10⁻⁶), 0 (0.02), −2 (0.03 to 0.12) |
| First dual coefficient at q = i | −0.118 − 1.014i, −0.039 − 1.047i |

---

## 9. Remarks on the other findings of the stress test

- **F3 (the coefficients of v45).** Confirmed there by an independent method. `roots.py` is a third route (L = 2 at q = −1) and agrees with v45 in the coefficients I compared (c₀, c₁, c₂ at q = ±1).
- **F5 (the growth of σ of v40).** The constants found there are explained by the expansions at q = 1: 𝒪(e^{−ε}) ~ e^{π²/(20ε)} and 1/(r²;r²)_∞ ~ e^{π²/(12ε)}, so the product has exponent π²/20 + π²/12 = 2π²/15, and 2√(2π²/15) = π√(8/15) = 2.2943. For μ alone, 2√(π²/20) = π/√5. This is a derivation at the level of exponents; σ itself is still not identified.
- **F4 (Proposition J, k = 3).** Agreed: for G(−i) use k = −1. Proposition K uses k = 1 and k = −1.
- **"Not tested" in the report** (Theorem 30 (ii), Theorem 29 (ii)–(iii), Theorem Y′ within 0.03 of the sector): unchanged, open for a later round.

---

## 10. Open

1. **Error bounds.** A proof of the expansions of §1–§3 and of the transfer to the coefficients. For v₁ the first is done at orders divisible by 4 by Folsom–Males–Rolen–Storzer; the methods should carry over.
2. **The selection rule of §2**, from the steepest-descent geometry of the Poisson integrals.
3. **The dual factor.** A proof that the expansion at q = −1 is multiplied by 𝒪(−p): this is a statement about the exponentially small terms of the state integrals J₁, J₋₁ of Proposition K. The analogue at every even N, and whether the pattern 𝒪(ζ̄·e^{−4π²/(N²w)}) is right.
4. **An exact formula.** With primary and dual terms the sum reproduces OE(n) to within 1 at the n tested up to 6001 (the eight n of §8, and 418 further n in v49 §1, where the largest difference is 0.80). Whether the full sum converges to OE(n), as Rademacher's series does for p(n), is open. The dual terms show that it cannot be a sum of primary terms only.
5. **The constants at odd N** as algebraic integers (§3), and a closed formula for c₀(ζ) in general.
6. **The zero at sixth roots** (§4): a structural reason.
7. **The theta-weighted sums of v47**: the same sum over roots of unity for c(n) and for the coefficients of P. Round 4b finds numerically that P has exponentials only at the orders 6 and 10 (presumably all orders ≡ 2 mod 4), with the exponents ±2iCl₂/N² of §3. By θ₄·𝒪 = v₁(−q) − 2P this fits the picture here: v₁(−q) carries the orders divisible by 4 and P the orders ≡ 2 mod 4. The expansions of §1 times those of θ₄ should give its constants; not done.

---

## 11. Scripts (`psi_star/v48/`)

- `roots.py`: the library. `series` (Laplace expansion at one saddle to any order, ball arithmetic), `candidates` (all saddles of all residues), `expansion` (the expansion of 𝒪(ζe^{−w}) with the selection rule), `direct` (direct summation).
- `s1_select.py`: fit of the partial sums by all saddles, per residue and ray.
- `s2_rule.py`: the expansion against direct sums for all roots up to a given order.
- `c1_closed.py`: closed forms at N = 3, 4, 6; table for N ≤ 12; the integers for N odd.
- `b1_borel.py`: large orders.
- `k1_dual.py`: Proposition K with state integrals by quadrature (uses `psi_star/v12/common.py`).
- `n1_counts.py`: exact OE(n) against the sum of the primary and dual terms.
- `d1_dual.py`: the dual coefficients at q = −1 and q = ±i from the exact counts.
- `run_log.txt`: complete output. `README.md`: how to run, and run times.
