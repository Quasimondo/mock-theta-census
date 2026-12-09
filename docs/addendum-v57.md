# Mock theta search: addendum v57 (the sign twist at the fixed point below the real axis: an explicit rigid half, and a free half that is the mock partner of a false theta function)

Session of 30 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Task: open item 1 of `addendum-v56.md` §4 and the "not done" of `addendum-v39.md`: what the solutions of the continued law of the sign-twist pair (u, v) are below the axis, now that the entries of the law are explicit there (v55, v56). Scripts and output are in `psi_star/v57/`.

**Independent check** (Claude Opus, 30 Nov 2026, `psi_star/v58/check_v57_58.py`, own code: integer power series, own series for μ, A, own quadratures; nothing from `psi_star/v57`, `v58`; a spot check). Exact as power series to R³⁰⁰: the two product formulas of §0 item 6, A₁(R) = (−R;R²)∞·Σ(−1)ʲR^{2j²+j}/(R²;R²)ⱼ and A₀(R) = −R·(−R;R²)∞·Σ(−1)ʲR^{2j²+3j}/(R²;R²)ⱼ, and A₁B₀ + A₀B₁ = 2; the first terms of t(R) as in §0 item 2. Not checked here: Observations S1, S2 (the rigid and the free half), the eigen-relations M·V±(R̃) = ρ±V±(R), §0 items 6, 7 beyond the product formulas.

*Further check (Claude Opus, 9 Dec 2026, `psi_star/v59/check_further_v57_59.py`, N and M from the quadratures and the continuation below the axis of my `psi_star/v39/check_v39.py`, the q-series typed in from v57, v59, v65; 20 digits):* **Observation S1**, N + M·N′ = t(R)·V₋(R), and **Observation S2** in the wording of §3 with Π₂ by quadrature of g₂ (whose law g₂(−1/w) = (−iw)^{3/2}g₂(w) holds to 2·10⁻²¹), at τ = 0.6 − 0.7i, −0.3 − 0.9i, 1.3 − 0.6i, 0.15 − 0.35i (the last two with |Re τ| > 1 and |Re 1/τ| > 1): relative errors ≤ 6·10⁻²¹. Both are the statements of Theorem 45 of v61 and Theorem 52 of v66, so this is a test of those against N, M computed without Theorems 37, 38.

Labels: **proved** (a complete argument is written here or in an earlier addendum), **verified** (numerics to the stated precision, or exact power series to a stated order; no proof), **derivation** (a short argument from verified statements).

Notation of v39–v41. u(r) = Σ (−1)ⁿr^{n²+n}(−r;r²)ₙ, v(r) = Σ (−1)ⁿr^{n²+3n}(−r;r²)ₙ, w = (u, v)ᵀ, r = e^{πiτ}. The law w(r) = N(τ) + M(τ)·w(r̃), with N two kernel integrals and M four state integrals (v39 §1), continued to Im τ < 0; there R = 1/r = e^{−πiτ}, R̃ = e^{πi/τ}, and a prime means "at −1/τ". c(τ) = e^{πi/4}·τ^{−1/2}. Signs of period 4: ε = (+, +, −, −), ε′ = (+, −, −, +). Nahm-type sums

  A₁(t) = Σ ε_m t^{m(m+1)/2}/(t²;t²)_m, B₁ the same with ε′;  A₀(t) = Σ ε′_m t^{m(m−1)/2}/(t²;t²)_m, B₀ the same with ε;  A₂, A₃ with exponent m(m+3)/2 and signs ε′, ε.

Above the axis (Theorem 31 of v41): w = ½μ₊·d₊ + ½μ₋·d₋ with d₊ = (A₁(r), −A₂(r)/r)ᵀ, d₋ = (B₁(r), A₃(r)/r)ᵀ and

  μ₊ = Σ_{n≥0} ε′_n·r^{n(n+1)/2}·T_n,  μ₋ = Σ_{n≥0} ε_n·r^{n(n+1)/2}·T_n,  T_n = Σ_{m=0}^{n} (−r)^m/(r²;r²)_m.

μ₊ is the free direction above the axis, μ₋ the rigid one (Proposition G′ of v41).

---

## 0. Summary

1. **Below the axis the two directions are the termwise images of the two directions above, crosswise (proved, algebra).** Under r → 1/R, term by term, d₊ becomes V₋(R) = (B₁(R), −R·B₀(R))ᵀ and d₋ becomes V₊(R) = (A₁(R), R·A₀(R))ᵀ. V₊ is the free direction below (v39); V₋ is the rigid one (verified here; proved in v59, Proposition T′): M·V₋(R̃) = ρ₋·V₋(R) with ρ₋ = c(τ)·(R/R̃)^{1/6}, ρ₋ρ₋′ = −1. The multiplier of the free direction above continues to the multiplier of the rigid direction below, and conversely.
2. **The rigid half is an explicit series (Observation S1; verified to 10⁻²³ at three τ, and with the quadratures of v39).**

     N + M·N′ = t(R)·V₋(R),  t(R) = −Σ_{n≥0} ε′_n·R^{−n(n+1)/2}·Σ_{m>n} R^{m²}/(R²;R²)_m = −R − R⁴ + R⁷ + R¹¹ + R¹² + R¹³ + 2R¹⁴ + ….

   So every solution of the continued law has the V₋-component ½·t(R)·V₋(R). t(R) is the termwise image of μ₊ with its divergent part removed (item 4). S1 is proved in v61 (Theorem 45 there; given Theorems 20, 37, 38).
3. **The free half (Observation S2; verified to 10⁻²³).** The solutions of the continued law are

     G = ½·t(R)·V₋(R) + ½·[ s₀(R) + R^{1/8}·(−R;R²)∞·Y(τ) ]·V₊(R),

   where s₀(R) = −Σ_{n≥0} ε_n·R^{−n(n+1)/2}·Σ_{m>n} R^{m²}/(R²;R²)_m and Y is any solution of

     Y(τ) − i·c(τ)·Y(−1/τ) = k₂·∫₀^{i∞} g₂(w)·(w − τ)^{−1/2} dw,  g₂(w) = Σ_{m odd > 0} m·(−2/m)·e^{πim²w/8},  k₂ = e^{−πi/4}/(2√2).

   In the variable −τ this is the law of a mock modular form of weight ½ whose shadow is g₂ (Proposition P7 of v53, with the sign ρ = −1). S2 is proved in v66 (Theorem 52 there; given Theorems 20, 37, 38).
4. **What Y is the partner of.** With the constant k₂, the Eichler integral of g₂ is exactly Σ_{m odd>0} (−2/m)·r^{m²/8} = r^{1/8}·Σ_{n≥0} ε_n·r^{n(n+1)/2}, the false theta function that leads μ₋ (v41 §3). So the recipe for the other side of w = ½μ₊d₊ + ½μ₋d₋ is:
   - apply r → 1/R term by term, with T_n = 1/(−r;r²)∞ − (tail) and 1/(−r;r²)∞ ↦ (−R;R²)∞;
   - the leading theta function of μ₊, Σ ε′_n r^{n(n+1)/2}, is a modular form: replace it by 0;
   - the leading false theta function of μ₋, Σ ε_n r^{n(n+1)/2}, is replaced by its mock partner R^{1/8}·Y.

   This is the principle of v53 (modular forms go to 0, mock and false are exchanged) applied inside one q-hypergeometric expression.
5. **The freedom of v39 is the freedom of a mock partner.** v39 found a one-function family of solutions and no selection. The family is: mock modular forms with the shadow g₂, which differ by modular forms. A non-holomorphic member is explicit, Y_nh = k₂·∫_{τ̄}^{i∞} g₂(w)(w − τ)^{−1/2}dw, and with it the law holds to 2·10⁻²³ (§4 line s).
6. **Where the Mordell integrals of Theorem 38 go (verified).** N contains μ(½) and μ(τ/2). Their coefficient vectors are multiples of V₊: the rigid half is free of Mordell integrals, the free half carries them. Behind this are two product formulas, A₁(R) = (−R;R²)∞·Σ (−1)ʲR^{2j²+j}/(R²;R²)ⱼ and A₀(R) = −R·(−R;R²)∞·Σ (−1)ʲR^{2j²+3j}/(R²;R²)ⱼ (exact to R¹²⁰).
7. **Observation T of v39 follows (derivation, given S2).** The solvability condition of the continued law, which v39 verified but did not prove, is the antisymmetry of the period integral of g₂ under τ → −1/τ. Observation T is also a theorem by v61.
8. **Not done.** Proofs of S1, S2 (done in v61, Theorem 45, and v66, Theorem 52). An explicit mock theta function for Y (its shadow is e^{−πi/8}·η((w+1)/2)³; by Zwegers' theory an Appell–Lerch sum at a quarter-period, which points to the second- or eighth-order functions); done in v58 (Theorem 39) and v66 (Theorem 51), see §5 item 2. The same analysis for ψ₁\* itself (type y = −q, z = −1).

---

## 1. The two directions

**Lemma (proved).** For a sum S(t) = Σ s_m t^{m(m+k)/2}/(t²;t²)_m, the series obtained by putting t = 1/R in every term is Σ (−1)^m s_m R^{m(m+2−k)/2}/(R²;R²)_m; and (−1)^m ε_m = ε′_m. Hence, term by term,

  A₁(1/R) = B₁(R), B₁(1/R) = A₁(R), A₂(1/R) = B₀(R), A₃(1/R) = A₀(R),  d₊ ↦ V₋(R) := (B₁(R), −R·B₀(R))ᵀ,  d₋ ↦ V₊(R) := (A₁(R), R·A₀(R))ᵀ,

and T_n ↦ Σ_{m=0}^{n} R^{m²}/(R²;R²)_m = (−R;R²)∞ − Σ_{m>n} R^{m²}/(R²;R²)_m.

Proof. 1/(R^{−2};R^{−2})_m = (−1)^m R^{m(m+1)}/(R²;R²)_m; (−1/R)^m/(R^{−2};R^{−2})_m = R^{m²}/(R²;R²)_m; Euler's Σ R^{m²}/(R²;R²)_m = (−R;R²)∞. ∎

**The eigen-relations (the first proved in v39, Proposition T; the second verified, §4 line e).**

  M·V₊(R̃) = ρ₊·V₊(R), ρ₊ = i·c(τ)·(R/R̃)^{1/6};  M·V₋(R̃) = ρ₋·V₋(R), ρ₋ = c(τ)·(R/R̃)^{1/6}.

Below the axis c·c′ = −1, so ρ₊ρ₊′ = +1 and ρ₋ρ₋′ = −1: V₊ spans the (+1)-eigenspace of E = M·M′ and V₋ the (−1)-eigenspace. (The second relation should follow as in the proof of Proposition T, with (1, −i) in place of (1, i); it is proved in v59, Proposition T′ there.) Above the axis the multipliers are λ₊ = c·(r̃/r)^{1/6} for μ₊ and λ₋ = i·λ₊ for μ₋ (v41), with c·c′ = +1. So ρ₋ is λ₊ and ρ₊ is λ₋, continued: free above ↔ rigid below.

Writing N = n₊V₊(R) + n₋V₋(R) and G = g₊V₊(R) + g₋V₋(R), the continued law splits into

  g₋ = n₋ + ρ₋·g₋′ (rigid: g₋ = ½(n₋ + ρ₋n₋′)),  g₊ = n₊ + ρ₊·g₊′ (free; solvable iff n₊ + ρ₊n₊′ = 0).

---

## 2. The rigid half

For s = ε or ε′ let 𝔗_s(R) = −Σ_{n≥0} s_n·R^{−n(n+1)/2}·Σ_{m>n} R^{m²}/(R²;R²)_m; the inner sum is O(R^{(n+1)²}), so the series converges for |R| < 1. t = 𝔗_{ε′}, s₀ = 𝔗_ε:

  t = −R − R⁴ + R⁷ + R¹¹ + R¹² + R¹³ + 2R¹⁴ + R¹⁵ + R¹⁶ + R¹⁷ + 2R¹⁸ + …,  s₀ = −R − 2R³ − R⁴ − 2R⁵ − 3R⁷ − 2R⁸ − 4R⁹ − 5R¹¹ − ….

With (I3) of v59: t(R)/(−R;R²)∞ = −Σ_k (−1)ᵏR^{2k²+3k+1}/((R²;R²)ₖ(1 + R^{2k+1})) (added 30 Nov 2026).

**Observation S1 (verified here; proved, given Theorem 45 of v61, whose part (iii) is this statement).** For Im τ < 0: n₋ + ρ₋·n₋′ = t(R), that is N + M·N′ = t(R)·V₋(R). The rigid component of every solution is g₋ = ½·t(R).

- How it was found: the V₋-component of N + M·N′, sampled over one period of τ → τ + 2, is 2-periodic and has integer Fourier coefficients (to about R¹⁷), which are those of 𝔗_{ε′}.
- By the Lemma, the termwise image of μ₊ is (−R;R²)∞·Σ ε′_n R^{−n(n+1)/2} + t(R). The first term is a divergent series; formally it is (−R;R²)∞·R^{1/8} times the theta function Σ_{m odd>0} (2/m)·r^{m²/8} at r = 1/R. Dropping it gives t.
- The coefficients of t are small (|coefficient| ≤ 5 up to R³⁹), like those of μ₋ in v41.

---

## 3. The free half

**The Mordell integrals lie in the free direction (verified, §4 lines p, m).** By Theorem 38 the two components of N, at (a, a₁) = (½, (1+τ)/2) and (½ + τ, (1+3τ)/2), contain μ(½), μ(τ/2) and, after the shift rule (M2), the same two again. Their coefficient vectors are

  ν·b·r̂₀·(N_Q(−R), −R²·N_Q(−R³))ᵀ and ν·b·C_{−1}(a₁)·(N_Q(−R), −R²·N_Q(−R³))ᵀ,

and (N_Q(−R), −R²N_Q(−R³)) = V₊(R)/(−R;R²)∞ by the two product formulas of §0 item 6 (power series, exact to R¹²⁰). So n₋ contains no Mordell integral.

**Observation S2 (verified here; proved, given Theorem 52 of v66, which is this statement).** For Im τ < 0:

  n₊ = ½·s₀(R) − ρ₊·½·s₀(R̃) + ½·R^{1/8}·(−R;R²)∞·k₂·Π₂(τ),  Π₂(τ) = ∫₀^{i∞} g₂(w)·(w − τ)^{−1/2} dw.

**Corollary (derivation, given S1, S2).**

- (i) R^{1/8}(−R;R²)∞ = R^{1/6}·𝔣(−τ) with Weber's function 𝔣(u) = e^{−πiu/24}·(−e^{πiu}; e^{2πiu})∞, and 𝔣(−1/u) = 𝔣(u) (classical; used in v36 §1). So for any function Y, the scalar s₁ = ½R^{1/8}(−R;R²)∞·Y satisfies s₁ − ρ₊s₁′ = ½R^{1/8}(−R;R²)∞·[Y − i·c·Y′].
- (ii) Hence g₊ solves the free law if and only if g₊ = ½s₀(R) + ½R^{1/8}(−R;R²)∞·Y(τ) with Y(τ) − i·c(τ)·Y(−1/τ) = k₂·Π₂(τ). Together with S1 this is item 3 of the summary.
- (iii) Put u = −τ (Im u > 0) and Ŷ(u) = Y(−u). Then i·c(τ) = −c(u), and the law reads Ŷ(u) + c(u)·Ŷ(−1/u) = k₂·∫₀^{i∞} g₂(w)(w + u)^{−1/2}dw. The character (−2/·) is odd and primitive modulo 8 with Gauss sum i√8, so by Lemma P1 (i) of v51 (modulus 8) g₂(−1/w) = (−iw)^{3/2}·g₂(w): the hypothesis of Proposition P7 with ρ = −1. Therefore:
  - the right side N₂(u) satisfies N₂(u) = c(u)·N₂(−1/u) (from Proposition P7 (ii) at u and at −1/u, with c·c′ = 1: N₂ + c·ρ·N₂′ = 0). With (i) this is 𝔶 + i·c(τ)·𝔶′ = 0 for 𝔶 = k₂Π₂, hence n₊ + ρ₊n₊′ = ½s₀(1 − ρ₊ρ₊′) = 0: **Observation T of v39** (the solvability of the continued law);
  - Ŷ_nh(u) = k₂·∫_{−ū}^{i∞} g₂(w)(w + u)^{−1/2}dw is a non-holomorphic solution, and the holomorphic solutions are the mock modular forms of weight ½ with shadow g₂ and this law;
  - on the other side of its own axis (Im u < 0, that is τ above the axis) the unique solution is the Eichler integral k₂·∫_{−u}^{−u+i∞} g₂(w)(w + u)^{−1/2}dw = Σ_{m odd>0} (−2/m)·e^{−πim²u/8} = r^{1/8}·Σ_{n≥0} ε_n·r^{n(n+1)/2} (termwise: k₂·e^{πi/4}·√8 = 1).

Remarks.

- **The picture.** Above the axis μ₋ = ϑ_ε(r)/(−r;r²)∞ − (tails) with the false theta function ϑ_ε = Σ ε_n r^{n(n+1)/2}, and μ₊ = ϑ_{ε′}(r)/(−r;r²)∞ − (tails) with the theta function ϑ_{ε′} (v41 §3). Below the axis the tails become s₀ and t, the prefactor becomes (−R;R²)∞, ϑ_{ε′} becomes 0 and ϑ_ε becomes its mock partner. A true theta function has no other side; a false theta function has a mock one, determined up to modular forms. That is why the sign twist is "half rigid, half free" below the axis.
- **g₂ and η.** By Jacobi's identity g₂(w) = e^{−πi/8}·η((w + 1)/2)³ (checked numerically). The Mordell integrals μ(½) and μ(τ/2) of Theorem 38 are period integrals of ½η³ and of a second image of η³ (v55 §4.1); Π₂ is their combination along V₊.
- **Periodicity.** t, s₀ and V_± are functions of R. For G to be a function of R one needs Y(τ + 2) = e^{πi/4}·Y(τ), the behaviour of the false theta function Σ (−2/m)r^{m²/8}. With this and a growth condition at the cusps the family of v39 becomes small; whether it becomes a single function was not examined.
- **Compared with v38–v53.** For the classical pairs the other side is a false theta function because the function inside is mock. Here the function inside is a product-type expression with a theta part and a false theta part, and each part goes its own way.

---

## 4. Numerics (`psi_star/v57/run_log.txt`, 22 digits; τ = 0.3 − 0.6i, −0.2 − 0.5i, 0.7 − 0.9i)

| line | check | result |
|---|---|---|
| p | the two product formulas and A₁B₀ + A₀B₁ = 2, as power series | exact to R¹²⁰ |
| e | M·V₊(R̃) − ρ₊V₊(R), M·V₋(R̃) − ρ₋V₋(R); trace E, det E + 1 | ≤ 3·10⁻²²; ≤ 6·10⁻²⁰ |
| r | Observation S1: the V₊-component of N + M·N′, and its V₋-component minus t(R) | ≤ 5·10⁻²³; ≤ 3·10⁻²³ |
| m | the V₋-components of the two coefficient vectors of the Mordell integrals, relative | ≤ 6·10⁻²⁴ |
| f | Observation S2: both sides; the constant e^{−πi/4}/(2√2) = (1 − i)/4 recovered to 16 digits | ≤ 10⁻²³ |
| s | the law G = N + M·G′ for the solution with Y_nh, two τ | ≤ 3·10⁻²³ |

In lines e, r, f a fourth run at τ = 0.3 − 0.6i takes N and M from the quadratures of v39 instead of the formulas of v55, v56, with the same results (≤ 2·10⁻²²). At τ = 0.3 − 0.6i: t = −0.08881509020435674 + 0.1225247670167854i.

---

## 5. Open

1. **Proofs** of S1, S2 and of the second eigen-relation. S1 says that a combination of bilinear series in R and R̃ is a function of R alone; a proof from Theorem 38 needs the identities behind it. Done in later addenda (added 30 Nov 2026). v59 reduces S1 and S2 to five identities between power series in one variable (true to order 600) and proves the second eigen-relation (Proposition T′ there); v60 and v61 prove four of the five identities. S1 is Theorem 45 of v61 (given Theorems 20, 37, 38), and Observation T of v39 is a theorem too. Without the last identity (I4) of v59, Theorem 46 of v61 gives a proved q-series solution of the continued law (given two formulas of the literature). v64 proves (I4) (Theorem 48 there), so S2 is a theorem given five formulas from the literature. v65, Theorem 50: N = G(R) − M·G(R̃) with G = ½𝔱V₋ + ½[s₀ + (−R;R²)∞·m(1, −R, −1)]V₊ is proved given Theorems 20, 37, 38 only, with no formula from the literature; the wording of S2 in §3, with the integral Π₂, is equivalent to it given Theorem 39 of v58, which still uses (L). S2 in the wording of §3 is Theorem 52 of v66: proved given Theorems 20, 37, 38 and no formula from the literature.
2. **An explicit Y.** A classical mock theta function with shadow e^{−πi/8}η((w+1)/2)³ and the law of Corollary (iii); and whether periodicity and growth at the cusps single one out. Answered in v58: Y(τ) = R^{−1/8}·[¼μ(−R) − A(R)] with McIntosh's second-order mock theta functions μ, A (Theorem 39 there; proved given a transformation formula from the literature). It is one solution; the freedom of item 5 of the summary remains. By v64, Y is the Appell–Lerch sum m(1, −R, −1) up to the factor R^{−1/8}. In v66 the mock partner is Y(τ) = Ŷ(−τ), Ŷ(u) = R^{−1/8}·m(1, −R, −1) (Theorem 51 there).
3. **ψ₁\*** (type y = −q, z = −1): its formula is ψ₁\* = P·[J − I·u(−p) + p·I·v(−p)] (v39 §1). With the other sides of u, v from here and Theorems 37, 38, its other side can be written down; not done.
4. **Above the axis:** the same splitting suggests that r^{1/6}μ₊ is a mock modular form up to the modular form Σ (2/m)r^{m²/8}/𝔣(τ); its shadow was not determined (a first guess, the Mordell integral ∫ e^{πiτs²}/cosh(πs) ds times a Weber function, fails: it has the wrong symmetry at τ = i).
5. Unchanged: v56 §4 items 2–4.

---

## 6. Scripts (`psi_star/v57/`)

- `w1_twist.py [p e r m f s] [quad]`: all checks of §4. 12 minutes with `quad`.
- `run_log.txt`: the complete output. `README.md`: requirements, and how t(R) was found.
