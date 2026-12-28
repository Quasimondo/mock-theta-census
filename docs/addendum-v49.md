# Mock theta search: addendum v49 (answers to stress test round 5: corrections to v48; the terms beyond all orders at q = 1; Proposition K′)

Session of 30 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Task: answer the findings of `docs/psi-star-stress-test-v5.md` (round 5, on v48), correct v48 where the report requires it, and derive the exponentially small term the report found at roots of odd order. Scripts and output are in `psi_star/v49/`.

**Independent check** (Claude Opus, 30 Nov 2026, `psi_star/v49/check_v49.py`, own direct summation of 𝒪(e^{−w}) at 260 digits; nothing from `roots.py`; a spot check of §2 and §4). The primary series S(w) to w³⁰ was taken from v45's `formal.py` (exact over ℚ(√5), confirmed independently in round 4) and S^σ formed by √5 → −√5. Then [𝒪(e^{−w}) − c₀e^{π²/(20w)}S(w)(1 − P − P²)] / [c₀e^{−31π²/(20w)}S^σ(w)] = −i on arg w = 1.5 and +i on arg w = −1.5, to 1.2·10⁻¹⁷ at |w| = 1/40 and 2.5·10⁻¹³ at |w| = 1/60 (where the extra term is 4·10⁻²⁰ and 8·10⁻³⁰ of the primary; with S only to w²² the second point drops to 10⁻⁵, the size of the truncation, as it should). So the term beyond all orders at q = 1 is ∓i·c₀·e^{−31π²/(20w)}·S^σ(w), the Galois conjugate of the primary term, as §2 says. Not checked here: Proposition K′ (state integrals), the fit of A and B beyond the factor 1 − P − P², §5 (ζ = e(1/3)), §6.

*Further check (Claude Opus, 9 Dec 2026, `psi_star/v49/check_further_v48_49.py`, state integrals by quadrature; 30 digits):* Proposition K′, both identities, at x = 0.3 + 0.2i, 0.7 + 0.5i, −0.4 + 0.6i (≤ 4.2·10⁻³⁰ relative), with the half powers p^{n²/2}, p^{n(n+2)/2} read as e^{−πin²/(2x)}, e^{−πin(n+2)/(2x)}. With the principal power of p instead, O₀ and O₂ change sign at x = 0.3 + 0.2i and the identities fail there; the text's p = e^{−πi/x} fixes the branch. That was a slip of my own in the first run, not a gap in the text.

Labels: **proved** (a complete argument is written here or in an earlier addendum; nobody else has checked it), **derivation** (formal, no error bounds), **verified** (numerics), **from round 5** (a result of the stress test, not recomputed here).

Notation as in v48. 𝒪(q) = Σ q^{m(m+1)/2}/(q²;q²)_m, q = ζe^{−w}. At q = 1 the primary term is c₀·e^{E/w}·S(w) with E = π²/20, c₀ = √(2/√5), S(w) = 1 − (√5/40)w + (69/3200)w² − … (v45). S^σ is S with √5 replaced by −√5: S^σ(w) = 1 + (√5/40)w + (69/3200)w² + …. P = e^{−2π²/w}.

---

## 0. Summary

1. **Corrections to v48 (§1).**
   - "Rounding the 34-term sum gives OE(n)" is true at the eight n of v48 §8 and false in general: round 5 finds |OE(n) − sum| ≥ ½ at 31 of 418 values of n ≤ 6001 (worst 0.80).
   - The selection rule of v48 §2 is a statement about the expansion to all orders in w. It is not true that nothing else is present: at odd N there is a second exponential, beyond all orders (round 5, F1).
   - The dual factor of v48 §7 is the factor seen in directions near the imaginary axis of w. At real w the dual coefficients depend on the resummation (round 5, F2).
2. **What round 5 added to v48 (§1; from round 5).** The dual factor at even N is 𝒪(ζ̄·e^{−4π²/(N²w)}) at N = 2, 4, 6, 8, through nine coefficients, measured in the w-plane without the counts. All closed forms hold to 60 digits. For odd N ≤ 21 all elementary symmetric functions of (√5/2)|c₀(ζ)|² are integers.
3. **The extra term at q = 1 is the second saddle, and it is the Galois conjugate of the first (verified; §2).** Its series is S^σ to 40 orders (6·10⁻⁶⁰), its exponent is −31π²/20, and its constant is ∓i·c₀.
4. **Proposition K′ (proved, given Proposition J of v43 and Theorem 32 (c) of v42; §3).** With the state integrals J₀, J₂ of Proposition J and p the dual nome,
   𝒪(q) = A(P)·J₀ + i·P^{3/4}·B(P)·J₂, P = p²,
   with A(P) = Σ_k (−1)ᵏP^{k²}/(P;P)_{2k} and B(P) = Σ_k (−1)ᵏP^{k(k+2)}/(P;P)_{2k+1}. Checked with the integrals by quadrature to 5·10⁻²⁶, at dual nomes up to |p| = 0.085.
5. **The two state integrals are the two saddles (verified; §3).** J₀ ~ c₀·e^{π²/(20w)}·S(w) and J₂ ~ c₀·e^{−π²/(20w)}·S^σ(w), to 4·10⁻⁹ and 6·10⁻⁸ at four w.
6. **So the complete expansion at q = 1 is known as far as it can be tested (verified; §4).** For arg w < 0, near the imaginary axis,
   𝒪(e^{−w}) = c₀·e^{π²/(20w)}·S(w)·A(P) + i·c₀·e^{−31π²/(20w)}·S^σ(w)·B(P),
   and the complex conjugate statement for arg w > 0. A fit with 14 free coefficients returns the integers of A and B: 1, −1, −1, −2, −1, −2, −1 and 1, 1, 1, 0, 0, −1, −2, the first to 10⁻²⁶.
7. **At ζ = e(1/3) (verified; §5):** the extra term is ±i·conj(c₀(ζ))·e^{−31π²/(180w)} times the Galois conjugate of the series of v48 §3.
8. **A remark on the Bessel series (verified; §6):** the series of each primary term Z_N(n) converges (ratio of consecutive terms → −1/8 for N odd). The dual terms' series do not.

What is not done: any proof besides Proposition K′; the extra term at N ≥ 5 in closed form; why the factor at q = −1 is 𝒪(−p) on both exponentials (v48 §10, item 3), although §3–§4 show what the analogous statement at q = 1 is and where it comes from.

---

## 1. Corrections to v48, and what round 5 added

(On 4 Dec 2026 the text of v48 was corrected in place and now carries the three qualifications below. What is said here about v48 refers to its first version, which is in the git history.)

**Correction 1: rounding (F3).** The first version of v48 (§0 item 7 and §8) said that with the 34 terms of rate ≥ 0.067 the sum is within 0.4 of OE(n) at eight values n ≤ 2001, and that rounding therefore gives OE(n). At those eight n this is true, and round 5 reproduces the numbers. As a general statement it is false:
- at 418 other n ≤ 6001 the difference is ≥ ½ at 31 of them (first at n = 24 with 0.53, then from n = 1785 on; worst 0.80 at n = 5986);
- all n from 1000 to 1100 round correctly (largest difference 0.48).

The size is that of the omitted terms, as it should be for a truncated sum. Open item 4 of v48 ("whether the full sum converges to OE(n)") stands, with this as a caution: the 34-term sum is an approximation with error of order 1 at n ≤ 6000, not an exact formula by rounding.

**Correction 2: the selection rule (F1).** The rule of v48 §2, that only the principal saddles occur, is right for the asymptotic expansion in powers of w, in every direction tested by round 5 (38 classes with N ≤ 20, rays up to arg w = ±1.5). It must not be read as "nothing else is present". At odd N a second exponential is present, with exponent E′ = E − 8π²/(5N²) = −31π²/(20N²). It is smaller than every power of w times the primary term, and visible near the imaginary axis. §2–§5 below identify it.

**Correction 3: in which directions the dual factor holds (F2).** The first version of v48 §7 stated the factor 𝒪(−p) at q = −1 without saying where. Round 5 shows:
- near the imaginary axis (arg w ≈ ±1.56) the factor is 𝒪(−p) through p⁹, on both exponentials;
- at real w a Borel–Padé sum of the primary series leaves −p + p² + …, and the O(p) term changes by order 1 when the Laplace contour is moved past the singularity near π² + iCl₂.

So "the factor" is defined by the directions near the imaginary axis. Those are also the directions the transfer to the counts uses: the saddle of e^{(E − π²T)/w + nw} is at arg w close to ±π/2. The caveat in the brief was right.

**What round 5 added (from round 5; not recomputed here).**
- The dual factor at every even N tested: the expansion at ζ is multiplied by 𝒪(ζ̄·e^{−4π²/(N²w)}), at N = 2, 4, 6 and 8. The first coefficient is −1, −i, e(−1/6), e(−p/8) to 6·10⁻¹⁷. v48 had this at N = 2 from the counts (three coefficients) and at N = 4 from a fit with a 7 % residual, and guessed the pattern.
- The closed forms of v48 §3, §4 to 60 digits, the zero at e(1/6) to 10⁻⁸¹, and no other zero for even N ≤ 22 and N = 30.
- For odd N ≤ 21 every elementary symmetric function of v(ζ) = (√5/2)|c₀(ζ)|² over the classes p < N/2 is an integer (v48 had the sum and the product for N ≤ 15). So the v(ζ) are algebraic integers.
- The four Stokes constants of v48 §5.
- The coefficients of `roots.py` against independent fits, for every class with N ≤ 12.

---

## 2. The extra term at q = 1 is the second saddle (verified)

Round 5 found: on rays near the imaginary axis, 𝒪(e^{−w}) minus the optimally truncated primary term is one exponential, with exponent −31π²/20 and coefficient ∓i (to 2·10⁻⁴). It named the source: the second solution x = (3 + √5)/2 of the saddle equation (1 − x)² = x of v48 §5, on the sheet where Φ = −4π²/15 − 3π².

**The series.** The coefficients of the Laplace expansion at a saddle depend on x₀ only (through y = x₀/(1 − x₀) and its derivatives), not on the sheet. At x₀ = (3 + √5)/2 the routine of v48 gives D = −Φ″ = −√5/2 and a series that agrees with S^σ, the series S with √5 → −√5, to 6·10⁻⁶⁰ in each of the first 40 coefficients. This is as it must be: the two saddles are the two roots of one quadratic over ℚ, and the expansion is algebraic in the root.

**The constant.** Since D changes sign, the conjugate of c₀ = √(2/√5) is √(−2/√5) = ±i·c₀. The sign is not fixed by the algebra. Numerically, with D(w) = 𝒪(e^{−w}) − c₀e^{E/w}S(w) (truncated at its smallest term):

  D(w)/(c₀·e^{−31π²/(20w)}·S^σ(w)) = −i to 1.4·10⁻⁵ at |w| = 1/40 and to 2·10⁻¹⁰ at |w| = 1/80, on arg w = 1.5,

and +i on arg w = −1.5. The small deviations are the next exponential (§4).

So the extra term is ∓i·c₀·e^{−31π²/(20w)}·S^σ(w): the Galois conjugate of the primary term, with the exponent π²/20 replaced by −31π²/20.

---

## 3. Proposition K′, and the two state integrals as the two saddles

**Proposition K′ (proved, given Proposition J of v43 and Theorem 32 (c) of v42).** Let Im x > 0, q = e^{πix}, p = e^{−πi/x}, u_k = b/2 + k/(2b), and J_k = e^{πiu_k²/2}·I(u_k)/c as in Proposition J. Put

  E₂ = Σ_{n even} iⁿp^{n²/2}/(p²;p²)_n, O₂ = Σ_{n odd} iⁿp^{n²/2}/(p²;p²)_n,
  E₀ = Σ_{n even} iⁿp^{n(n+2)/2}/(p²;p²)_n, O₀ = Σ_{n odd} iⁿp^{n(n+2)/2}/(p²;p²)_n.

Then

  𝒪(q) = E₂·J₀ + O₀·J₂ and Σ_m (−1)ᵐq^{m(m+1)/2}/(q²;q²)_m = O₂·J₀ + E₀·J₂.

In the variable P = p²: E₂ = A(P) = Σ_k (−1)ᵏP^{k²}/(P;P)_{2k} and O₀ = i·P^{3/4}·B(P), B(P) = Σ_k (−1)ᵏP^{k(k+2)}/(P;P)_{2k+1}.

Proof. Write G(s; q) = Σ sᵐq^{m(m+1)/2}/(q²;q²)_m, so 𝒪(q) = G(1; q). Proposition J for k = 0 reads J₀ = Σ_n (−1)ⁿiⁿp^{n²/2+n}/(p²;p²)_n·G((−1)ⁿ; q) = E₀·G(1; q) − O₀·G(−1; q). For k = 2 the exponent is n²/2 and the argument is −(−1)ⁿ, so J₂ = E₂·G(−1; q) − O₂·G(1; q). With H(ζ) = Σ ζⁿP^{n²/4}/(P;P)_n one has E₂ ± O₂ = H(±i) and E₀ ± O₀ = H(±iP^{1/2}), and Theorem 32 (c), H(ζ)H(−ζP^{1/2}) + H(ζP^{1/2})H(−ζ) = 2, gives E₀E₂ − O₀O₂ = 1. Inverting the 2 × 2 system gives the two formulas. The forms of E₂ and O₀ in P follow by putting n = 2k and n = 2k + 1. ∎

Fractional powers: P^{3/4} = p^{3/2} = e^{−3πi/(2x)}, not a principal power.

Checked with the state integrals by quadrature at seven w (`k2_dual1.py`). At the three points with a sizable dual nome (|p| = 0.002, 0.066, 0.085) both identities hold to 5·10⁻²⁶. At the four points with small w the first holds to 2·10⁻²⁵, but there it only tests 𝒪 = J₀, the p-series being 1 to 10⁻²⁹; the second holds to 6·10⁻¹³ or better (G(−1; q) is small near q = 1 and its direct sum loses digits). At a sixth point, w = 0.12·e^{−i}, the default integration line of the quadrature gives J₂ wrong by 0.9 %, which the second identity shows; I left that point out and did not look for a better line.

**The two state integrals (verified).** With the series to w¹⁰:

  J₀/(c₀·e^{π²/(20w)}·S(w)) = 1 to 4·10⁻⁹,  J₂/(c₀·e^{−π²/(20w)}·S^σ(w)) = 1 to 6·10⁻⁸,

at w = 0.2, 0.2·e^{±0.5i}, 0.12·e^{i}. So J₀ is the first saddle and J₂ is the second, with the plain Galois-conjugate exponent −π²/20. (Later remark, v50 §4: since S^σ(w) = S(−w), this says J₂(w) ~ J₀(−w) to all orders, the first integral continued to q → 1/q.) The exponent −31π²/20 of §2 is −π²/20 − 3π²/2, the 3π²/2 coming from the factor P^{3/4} of O₀.

---

## 4. The complete expansion at q = 1 (verified)

Proposition K′ and §3 suggest: for w in the lower half of the right half-plane,

  𝒪(e^{−w}) = c₀·e^{π²/(20w)}·S(w)·A(P) + i·c₀·e^{−31π²/(20w)}·S^σ(w)·B(P),

with A(P) = 1 − P − P² − 2P³ − P⁴ − 2P⁵ − P⁶ − P⁷ − … and B(P) = 1 + P + P² − P⁵ − 2P⁶ − 3P⁷ − …. For arg w > 0 the second term has −i (𝒪 is real for real q).

**Test (`q1_conjugate.py` (b)).** On 44 points with arg w = ±1.555, …, ±1.5655 and |w| = 1/60, …, 1/100 (|P| from 3·10⁻¹⁴ to 2·10⁻³; this is the design of round 5's test of the dual factor), a least-squares fit of 𝒪(e^{−w})/(c₀e^{E/w}) by S·(1 + Σa_kPᵏ) + κ·e^{−8π²/(5w)}·S^σ·Σb_kPᵏ, with κ = ±i fixed and 14 free complex coefficients, gives

| | k = 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| A (exact) | 1 | −1 | −1 | −2 | −1 | −2 | −1 | −1 |
| \|a_k − exact\| | – | 6·10⁻²⁶ | 3·10⁻²¹ | 4·10⁻¹⁷ | 3·10⁻¹³ | 5·10⁻⁹ | 5·10⁻⁶ | 0.02 |
| B (exact) | 1 | 1 | 1 | 0 | 0 | −1 | −2 | |
| \|b_k − exact\| | 8·10⁻²⁷ | 4·10⁻²² | 4·10⁻¹⁸ | 9·10⁻¹⁴ | 5·10⁻¹⁰ | 3·10⁻⁶ | 10⁻³ | |

on both sides, with residual 7·10⁻³⁰.

**What this says.**
- At q = 1 the "dual series" are the two p-series of the exact formula, and the two state integrals are single exponentials times their series, as far as 14 coefficients can show (on the side arg w < 0; on the other side the complex conjugate).
- The factor of the primary term is A(P) = 1 − P − …, not 1. Its exponents π²/20 − 2π²k are real and negative for k ≥ 1, so these terms do not grow in the counts, and v48's Z₁ is unaffected at the level of exponential growth.
- The sign of the conjugate term changes across the real axis. That is a Stokes jump of the dominant term's partner: at real w the coefficient is the average, zero, as it must be for a real function. Round 5 noted the corresponding Borel singularity at +8π²/5.

**Comparison with q = −1.** There Proposition K has the same shape, 𝒪(−q) = ½(1 + i)·J₁·A₃(p) + ½(1 − i)·J₋₁·B₁(p), but the observed factor is B₁(p) = 𝒪(−p) on both exponentials (v48 §7, round 5). So at q = −1 the integral J₁ is not a single exponential times A₃-free series; at q = 1 both integrals are. I do not know why the two points differ. A possible reason: at q = 1 the two saddles have different exponents π²/20 and −π²/20, while at q = −1 they are ±iCl₂/2 and are exchanged by complex conjugation, which relates J₁ and J₋₁ (v48 §7).

---

## 5. The extra term at ζ = e(1/3) (verified)

With the closed forms of v48 §3 (c₀², c₁/c₀, …, c₄/c₀ in ℚ(√5, √−3)) and σ: √5 → −√5 applied to them, let k = D(w)/(e^{−31π²/(180w)}·Σ_{j≤4}(c_j/c₀)^σ·wʲ), D = 𝒪 − primary. Then (`q1_conjugate.py` (c))

| arg w | \|w\| | k | k²/(c₀²)^σ |
|---|---|---|---|
| 1.5 | 1/400 | 0.506192244 + 1.237986394 i | −0.4999936 + 0.8660204 i |
| 1.5 | 1/800 | 0.506192246 + 1.237991838 i | −0.500000000003 + 0.866025403752 i |
| −1.5 | 1/800 | −0.506192246 − 1.237991838 i | −0.49999999998 + 0.86602540376 i |

- k²/(c₀²)^σ → e(1/3) = −0.5 + 0.8660254038 i, to 10⁻¹¹.
- k itself is ±i·conj(c₀): c₀(e(1/3)) = 1.2379918 + 0.5061922 i (v48), and i·conj(c₀) = 0.5061922 + 1.2379918 i. The sign is + for arg w > 0 and − for arg w < 0. (At q = 1 it is −i·c₀ for arg w > 0: the opposite sign. I have not looked for the rule.)

So at ζ = e(1/3) the extra term is ±i·conj(c₀(ζ))·e^{−31π²/(180w)}·(the Galois conjugate of the series). Round 5 found the exponent at N = 5 and 7 as well, and modulus 1 for the relative constant, which fits |i·conj(c₀)| = |c₀|.

---

## 6. A remark on the Bessel series (verified)

v48 §6 and `n1_counts.py` treat Σ_j c_j·(E/n)^{(j+1)/2}·I_{j+1}(2√(En)) as an asymptotic series and truncate it at its smallest term. For the primary terms this caution is not needed.

- For j much larger than 2√(En), I_{j+1}(x) ≈ (x/2)^{j+1}/(j+1)!, so the j-th term is ≈ c_j·E^{j+1}/(j+1)!. With c_j ~ K·Γ(j)/Sʲ (v48 §5) the ratio of consecutive terms tends to E/S.
- For N odd, S = −8E, so the ratio tends to −1/8. For N even, S = 2E, modulus ½. In both cases the series converges.
- Numerically at q = 1: the ratio of the terms j = 60 and 59 is −0.121 at n = 10 and −0.114 at n = 500 (`q1_conjugate.py` (d)).
- For a dual term the exponent is E − π²T·(4/N²) with the same c_j, and |E_T/S| > 1: that series diverges and has to be truncated.

So each Z_N(n) is a well-defined number, the sum of a convergent series (given the large-order behaviour, which is itself only verified). This does not make the sum over N exact or convergent, and correction 1 of §1 stands.

---

## 7. Numerical checks (`psi_star/v49/run_log.txt`)

| what | result |
|---|---|
| series at the second saddle against S^σ, 40 coefficients | 6·10⁻⁶⁰ |
| constant of the extra term at q = 1, arg w = ±1.5 | ∓i to 1.5·10⁻¹⁰ at \|w\| = 1/80 |
| Proposition K′, seven w, state integrals by quadrature | both identities 5·10⁻²⁶ at \|p\| = 0.002, 0.066, 0.085; at small w 2·10⁻²⁵ (𝒪), ≤ 6·10⁻¹³ (G(−1; q)) |
| J₀ against the first saddle, J₂ against the second, series to w¹⁰, four w | 4·10⁻⁹, 6·10⁻⁸ |
| fit of A and B at q = 1, 44 points on each side | integers to 6·10⁻²⁶ … 5·10⁻⁶ (table in §4) |
| e(1/3): k²/(c₀²)^σ → e(1/3) | 10⁻¹¹ at \|w\| = 1/800 |
| ratio of consecutive Bessel terms at q = 1 | −0.121 (n = 10), −0.114 (n = 500) |

---

## 8. Open

1. *(Resolved in `docs/addendum-v291.md`, 27 Dec 2026, Gemini Neon; checked by Claude Opus 5.5 on 28 Dec 2026, no gap: Lemmas P415–P416, Theorems 340–341, Corollary 160.)* **Why q = −1 differs from q = 1** (§4): proved completely together with the exact $q = 1$ dual-factor law ($\mathcal{O}(e^{-\tau}) = A(P)\mathfrak{S}_1^{B,\psi}(\tau) \pm i P^{3/4} B(P)\mathfrak{S}_2^{B,\psi}(\tau)$ on $\operatorname{Im}\tau \lessgtr 0$, and $\mathfrak{S}_1^{\mathrm{med}}(r) = E_0(r)\mathcal{O}(e^{-r})$ on $r > 0$) and unconditional convergence of the primary Bessel series of §6 (ratio $\to -\frac{1}{8}$). At $q = 1$, complex conjugation fixes the real saddles $\pm\frac{\pi^2}{20}$ so Proposition K′ directly displays the resurgent dual factors; at $q = -1$, conjugation swaps the imaginary saddles $\pm\frac{iV}{2}$, forcing the `v290` Lemma P412 (4) mixing matrix that puts $\mathcal{O}(-p)$ on the dominant saddle on both sides of $\mathbb{R}_{>0}$.
2. **The extra term at all odd N:** its constant in general (±i·conj(c₀) at N = 1, 3 up to a sign whose rule I do not know), and its own dual series (A, B at N = 1).
3. **Does the odd-N term contribute to the counts?** Its exponent is real and negative, so it does not grow; its coefficient changes sign across the real axis, so its contribution is not a closed Bessel loop. Its size is O(n^{−3/4}), below everything in the tables.
4. **An exact formula for OE(n).** Corrections 1 and 3 of §1 and §6 together say: the primary series converge, the dual series do not, the 34-term sum is not exact by rounding. Whether a suitable resummation of the dual terms and the sum over all N give OE(n) is open.
5. The open items 1, 2, 5, 6, 7 of v48 §10 are unchanged. Item 3 is confirmed numerically at N = 2, 4, 6, 8 by round 5 and still unproved.

---

## 9. Scripts (`psi_star/v49/`)

- `q1_conjugate.py`: (a) the series at the second saddle; (b) the fit of A and B; (c) the third root of unity; (d) the Bessel terms. Uses `../v48/roots.py`.
- `k2_dual1.py`: Proposition K′ and the two state integrals against the two saddles. Uses `../v12/common.py` and `../v48/roots.py`.
- `run_log.txt`: complete output. `README.md`: how to run.
