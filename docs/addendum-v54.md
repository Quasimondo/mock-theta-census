# Mock theta search: addendum v54 (the other side at order 3, where a q-series reaches it too; the two outsides of χ₀, χ₁)

Session of 30 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Task: test the principle of `addendum-v53.md` (Proposition P7) outside the fifth order, and against the q-hypergeometric route to the outside of the disc (Bringmann–Folsom–Rhoades, as reported in `docs/related-dual-false-theta.md`; item 1 of the project's remarks there). Scripts and output are in `psi_star/v54/`.

**Independent check** (Claude Opus, 30 Nov 2026, `psi_star/v54/check_v53_54.py`, own direct summation outside the disc; 30 digits; a spot check of §0 items 2–3). χ₀(X) = 2 − A(1/X) and χ₁(X) = −B(1/X)/X at X = 1.3 + 0.6i, −0.9 + 1.1i, 0.2 − 1.5i (2·10⁻³¹), with A, B summed from the characters; f⋆(1/q) = 2ψ(q) at two q (2·10⁻³¹). For the comparison of the factor 3/2 with Costin–Dunne–Saraeb (it is theirs) see the note at the top of `addendum-v53.md`.

**Note on (W3) in print** (Claude Opus, 2 Dec 2026; stress test round 10, line 1.12). Zwegers' Theorem 3.6 is restated in Waldherr, arXiv:1003.4433, Theorem 4.1. Read there in the PDF itself (page 12, rendered as an image), it prints G₃(z) = +Σ(n + ⅓)e^{3πi(n+⅓)²z} and H(τ + 1) with ζ₃ in the (2, 3) and (3, 2) entries. With these, the T-law cannot hold. G₂(z − 1) = e^{−πi/3}G₃(z), because e^{−πi(3n² + 2n + ⅓)} = (−1)ⁿe^{−πi/3}. So the non-holomorphic part of H₂(τ + 1) is −ζ₃ times that of H₃(τ), while F₂(τ + 1) = ζ₃F₃(τ). So the restatement has a sign error in G₃ (or in Zwegers' original, which was not available here). With −G₃, round 10 found the printed S- and T-laws to hold from the q-series to 4·10⁻²⁶. The vector h₃ = (g₁, g₀, −g₂) of (W3) is the consistent form, and (W3) holds against the printed theorem with that one sign corrected.

*Further check (Claude Opus, 9 Dec 2026, `psi_star/v54/check_further_v54.py`, own code; 25 digits):* **Lemma P8**: the three sine sums ĉ₁ = −c₀, ĉ₀ = −c₁, ĉ₂ = c₂ for all m mod 12 and h₃(−1/z) = −(−iz)^{3/2}ρ₃h₃(z) at three z (≤ 8·10⁻²⁷); the hypothesis (W3) from the q-series of f, ω at τ = 0.3 + 0.9i, −0.2 + 1.1i (≤ 4·10⁻²⁶). **Theorem 36**: k₃e^{πi/4}/√3 = −2; the Eichler integral k₃∫_{−τ}^{−τ+i∞}h₃(z)(z + τ)^{−1/2}dz by quadrature equals the explicit vector at τ = 0.4 − 0.7i, −0.3 − 0.9i, −0.8 − 0.4i (≤ 10⁻²⁵), that vector satisfies the continued law with N₃ by quadrature (≤ 10⁻²⁵), and the second and third components are 2q^{1/3}·(−P·W(P)) and 2q^{1/3}·(P·W(−P)) in the nome P = Q^{1/2} (≤ 3·10⁻²⁶). The identity f⋆(1/q) = 2ψ(q) of §2, both forms of ψ and f⋆ = f inside the disc, as integer power series to q¹²⁰. The proofs of Lemma P8, Theorem 36 and of f⋆(1/q) = 2ψ(q) were read; no gap. My slip, as in v53: N₃ first taken on the imaginary axis at Re τ < 0 (off by 1.7), where the continued N₃ needs a path to the right of −τ.

Labels: **proved**, **proved, given …**, **verified** (numerics or exact power series to a stated order), **from memory**, **literature (as reported)**: what `docs/related-dual-false-theta.md` (Claude Opus 5.5) reports of papers I have not read.

Notation. q = e^{2πiτ}, Q = 1/q; c(τ) = e^{πi/4}·τ^{−1/2}. Ramanujan's third-order functions f(q) = Σ q^{n²}/(−q;q)ₙ², ω(q) = Σ q^{2n(n+1)}/(q;q²)²ₙ₊₁. Rogers' false theta function ψ(q) = Σ_{n≥0} (−1)ⁿq^{n(n+1)/2}/(−q;q)ₙ = Σ_{n≥0} q^{n(3n+1)/2}(1 − q^{2n+1}) = 1 − q + q² − q⁵ + q⁷ − … (identity (iv) of v29). A, B are the false theta functions of v38.

---

## 0. Summary

1. **Theorem 36 (order 3; proved, given the classical third-order law in the form (W3) of §1, which is quoted from memory and verified to 10⁻²² at four points).** Below the axis the continued law of the vector (f, ω(q^{1/2}), ω(−q^{1/2})) has exactly one solution. In it

     f(q) ↦ 2·ψ(Q),  ω(q) ↦ −Q·W(Q),  W(Q) = Σ_{n∈ℤ} (−1)ⁿ·sgn(3n + 1)·Q^{n(3n+2)} = 1 + Q − Q⁵ − Q⁸ + Q¹⁶ + Q²¹ − ….

2. **Here the law and a q-series agree.** f⋆(q) = 1 + Σ_{n≥1} (−1)^{n+1}qⁿ/(−q;q)ₙ equals f(q) inside the disc (literature, as reported; verified to q¹⁵⁰), its series also converges outside, and f⋆(1/q) = 2ψ(q) (proved, §2). So the solution selected by the continued law is the outside value of f⋆. This is the first case in the project where the other side is reached both ways.
3. **At order 5 they do not agree for the standard series (verified to q¹⁵⁰).** The defining series of χ₀, χ₁ converge outside the disc, and there

     χ₀(1/q) = 2 − A(q),  χ₁(1/q) = −q·B(q),

   while the continued law gives 2 − (3/2)·A(q) and −(3/2)·q·B(q) (Theorem 35 of v53). The q-series value is 2/3 of the law value. It is the pairing of χ₀ − 2 with the false theta function of the Poincaré sphere used for Ẑ(∓Σ(2,3,5)) (literature, as reported), and the one guessed in v38 §2.
4. **What this means.** A q-hypergeometric series can have several outsides, one for each representation (Bringmann–Folsom–Rhoades: f and f⋆ agree inside and differ outside). The continued law has one, and it is the Eichler integral of the shadow (Proposition P7). For f⋆ the two coincide; for the standard series of χ₀, χ₁ the q-series outside is a different multiple of the same false theta functions; for the standard series of f it differs by a partial theta function (as reported). For χ the two differ by ½·(A(Q), Q·B(Q)), which is the contribution of the φ-terms in Ramanujan's relations: the q-series outside of χ₀ − 2 = 2(F₀ − 1) − φ₀(−q) and of χ₁ = 2F₁ + q⁻¹φ₁(−q) equals the law's other side of 2(F₀ − 1) and of 2F₁ alone.
5. **No universal factor ½.** f ↦ 2ψ(Q) starts with 2, φ₀ ↦ ½A starts with ½; the constant is that of the period integral in each case.

---

## 1. Order 3

Put F₃(τ) = (q^{−1/24}·f(q), 2q^{1/3}·ω(q^{1/2}), 2q^{1/3}·ω(−q^{1/2}))ᵀ, ρ₃ = [0, 1, 0; 1, 0, 0; 0, 0, −1], and for Im z > 0

  g₀(z) = Σ_{n∈ℤ} (−1)ⁿ(n + ⅓)·e^{3πi(n+⅓)²z},  g₁(z) = −Σ_{n∈ℤ} (n + ⅙)·e^{3πi(n+⅙)²z},  g₂(z) = Σ_{n∈ℤ} (n + ⅓)·e^{3πi(n+⅓)²z},

h₃ = (g₁, g₀, −g₂)ᵀ, k₃ = −2√3·e^{−πi/4}.

**(W3) (classical: Watson 1936 with Mordell integrals, Zwegers 2001 with these theta functions; quoted from memory; verified, §3 line b).** For Im τ > 0:

  F₃(τ) = (−iτ)^{−1/2}·ρ₃·F₃(−1/τ) + N₃(τ),  N₃(τ) = k₃·∫₀^{i∞} h₃(z)·(z + τ)^{−1/2} dz.

**Lemma P8 (proved).** h₃(−1/z) = −(−iz)^{3/2}·ρ₃·h₃(z).

Proof. Lemma P1 (i) of v51 holds with 120 replaced by any modulus M, with the same proof: for an odd M-periodic c, F_c(z) = Σ_{n≥1} n·c(n)·e^{πin²z/M} satisfies F_c(z) = (−iz)^{−3/2}·F_ĉ(−1/z), ĉ(m) = (2/√M)·Σ_{0<a<M/2} c(a)·sin(2πma/M). With M = 12 and m = 6n + 1 resp. 6n + 2, folding negative m to positive:

- g₁ = F_{c₁}, c₁ = −⅙ on 1, 7 and +⅙ on 5, 11 (mod 12);
- g₀ = F_{c₀}, c₀ = +⅙ on 2, 4 and −⅙ on 8, 10;
- g₂ = F_{c₂}, c₂ = +⅙ on 2, 8 and −⅙ on 4, 10.

The sine sums: ĉ₁(m) = (1/(3√12))·[−sin(πm/6) + sin(5πm/6)] = −(1/(3√12))·(1 + (−1)^m)·sin(πm/6), which is −⅙ at m = 2, 4 and +⅙ at 8, 10: ĉ₁ = −c₀. In the same way ĉ₀(m) = (1/(3√12))·(1 − (−1)^m)·sin(πm/3) = −c₁(m), and ĉ₂(m) = (1/(3√12))·(1 + (−1)^m)·sin(πm/3) = c₂(m). So g₁(z) = −(−iz)^{−3/2}g₀(−1/z), g₀(z) = −(−iz)^{−3/2}g₁(−1/z), g₂(z) = (−iz)^{−3/2}g₂(−1/z), which is h₃(z) = −(−iz)^{−3/2}ρ₃h₃(−1/z). ∎

**Theorem 36 (proved, given (W3)).** For Im τ < 0 the law G(τ) = c(τ)·ρ₃·G(−1/τ) + N₃(τ), with N₃ continued to the cut plane, has exactly one solution:

  G(τ) = ( 2·Q^{1/24}·ψ(Q),  −2·Σ_{n∈ℤ} (−1)ⁿ·sgn(3n + 1)·Q^{(3n+1)²/6},  2·Σ_{n∈ℤ} sgn(3n + 1)·Q^{(3n+1)²/6} )ᵀ.

In the functions themselves: f° = 2ψ(Q), and ω° = −Q·W(Q) in the nome of ω (the third component is the same statement at −q^{1/2}).

Proof. Proposition P7 of v53 with h₃, ρ₃, k₃ (hypothesis (a) is Lemma P8, (b) is clear): the unique solution is k₃·∫_{−τ}^{−τ+i∞} h₃(z)(z + τ)^{−1/2}dz. Termwise ∫ e^{3πia²z}(z + τ)^{−1/2}dz = e^{−3πia²τ}·e^{πi/4}/(√3·|a|), and k₃·e^{πi/4}/√3 = −2. So a term c·a·e^{3πia²z} of h₃ gives −2c·sgn(a)·Q^{3a²/2}.
- First component: −2·(−1)·Σ sgn(6n + 1)·Q^{(6n+1)²/24} = 2Q^{1/24}·Σ sgn(6n + 1)·Q^{n(3n+1)/2}; the terms n ≥ 0 and n = −k − 1 give Q^{k(3k+1)/2} and −Q^{k(3k+1)/2 + 2k + 1}: this is 2Q^{1/24}ψ(Q).
- Second and third: a = n + ⅓, 3a²/2 = (3n+1)²/6.
- ω: with P = Q^{1/2}, 2q^{1/3}·ω° = −2Σ(−1)ⁿsgn(3n+1)P^{(3n+1)²/3} gives ω° = −P·Σ(−1)ⁿsgn(3n+1)P^{n(3n+2)} at the nome P. Since n(3n+2) ≡ n (mod 2), replacing P by −P removes the sign (−1)ⁿ, which is the third component. ∎

---

## 2. The q-series routes

**f⋆ (proved).** For |q| < 1, summing f⋆ at 1/q term by term: f⋆(1/q) = 1 + Σ_{n≥1} (−1)^{n+1}q^{n(n−1)/2}/(−q;q)ₙ = 2ψ(q).

Proof. With m = n − 1 the sum is Σ_{m≥0} (−1)^m q^{m(m+1)/2}/(−q;q)_{m+1}. And 1/(−q;q)_m − 1/(−q;q)_{m+1} = q^{m+1}/(−q;q)_{m+1}, so ψ(q) − Σ_m (−1)^m q^{m(m+1)/2}/(−q;q)_{m+1} = Σ_m (−1)^m q^{(m+1)(m+2)/2}/(−q;q)_{m+1} = 1 − ψ(q). ∎

That f⋆ = f for |q| < 1 is in Bringmann–Folsom–Rhoades (as reported); here it is verified as an identity of power series to q¹⁵⁰. By the same report f(1/q), from the defining series of f, is 2ψ(q) − S(q) with a partial theta function S over (−q;q)²∞: f(1/q) = 2ψ(q) − (−q;q)∞⁻² Σ_{n≥0}(−1)ⁿq^{n(n+1)/2} *[Check instance, 27 Dec 2026: denominator squared, verified to q¹⁶⁰ in `psi_star/v286/check_v286_opus.py`; v286 had quoted it with the first power.]*

**χ₀, χ₁ (verified to q¹⁵⁰).** χ₀(q) = Σ qⁿ/(q^{n+1};q)ₙ and χ₁(q) = Σ qⁿ/(q^{n+1};q)ₙ₊₁. At 1/q, term by term (|q| < 1):

  χ₀(1/q) = Σ_{n≥0} (−1)ⁿ·q^{n(3n−1)/2}/(q^{n+1};q)ₙ = 2 − A(q),
  χ₁(1/q) = −q·Σ_{n≥0} (−1)ⁿ·q^{3n(n+1)/2}/(q^{n+1};q)ₙ₊₁ = −q·B(q).

The left equalities are algebra; the right ones are identities of power series checked to q¹⁵⁰ (I have no proof; they look like classical false theta identities). The series of the other eight fifth-order functions diverge outside the disc term by term.

**Comparison.**

| function | outside by its q-series | by the continued law |
|---|---|---|
| f (through f⋆) | 2ψ(Q) | 2ψ(Q) |
| f (own series) | 2ψ(Q) − S(Q) (as reported) | 2ψ(Q) |
| χ₀ − 2 | −A(Q) | −(3/2)·A(Q) |
| χ₁ | −Q·B(Q) | −(3/2)·Q·B(Q) |

Remarks.

- **The pairing of the Ẑ literature is the q-series one.** As reported, Ẑ(−Σ(2,3,5)) = χ₀ − 2, and from memory Ẑ(Σ(2,3,5)) = q^{−3/2}(2 − A(q)): this is χ₀(1/q) = 2 − A(q). The dual false theta function in the modular sense (shadow fixed, coefficients in (1/N_a)ℤ, as reported of Jagadale §2.1) would instead be normalised by the shadow, which is what the continued law does; the factor 3/2 here and the factor 3 in "−3·Q₃₀" of Dabholkar–Murthy–Zagier (as reported) are the same number: (χ₀ − 2)/3 has the same other side, −½A, as F₀ − 1 and −φ₀(−q).
- **A question.** Is there a second q-hypergeometric representation of χ₀ (as f⋆ is of f) whose outside is 2 − (3/2)A(Q)? By the mock theta conjectures (from memory) χ₀ − 2 is 3Φ(q) up to a modular form, and Φ is a value of the universal function g₃; Bringmann–Folsom–Rhoades treat g₃ outside the disc (their Theorems 3.1, 3.2, as reported). For the instance that has the paper.
- **Asymptotics.** Above and below the axis the solution of the law has the asymptotic series of N at the cusp 0 (the other term of the law is exponentially small when its nome is). For f this is visible at q = 1: f(1) = Σ 4⁻ⁿ = 4/3 and 2ψ(1) = 2·Σ (−½)ⁿ = 4/3.

---

## 3. Numerics (`psi_star/v54/run_log.txt`)

| line | check | result |
|---|---|---|
| a | Lemma P8 at three z, both sides by their series | ≤ 10⁻²³ |
| b | (W3): F₃(τ) − (−iτ)^{−1/2}ρ₃F₃(−1/τ) from the q-series of f, ω against k₃∫₀^{i∞}h₃(z)(z + τ)^{−1/2}dz, τ = 0.3 + 0.9i, −0.2 + 1.1i, i, 0.45 + 0.7i | ≤ 6·10⁻²³ |
| c | below the axis: ½[N₃ + c·ρ₃·N₃(−1/τ)] against the vector of Theorem 36, τ = 0.4 − 0.7i, −0.3 − 0.9i, 0.8 − i | ≤ 3·10⁻²¹ |
| d | f⋆ = f, and f⋆(1/q) = 2ψ(q), as power series | exact to q¹⁵⁰ |
| e | χ₀(1/q) = 2 − A(q), χ₁(1/q) = −q·B(q), as power series | exact to q¹⁵⁰ |

At τ = i: N₃ = (1.032642688, −1.032642688, 0.4526166484).

---

## 4. Open

1. **Proofs** of χ₀(1/q) = 2 − A(q) and χ₁(1/q) = −q·B(q) (Bailey pairs, or the literature), and of f⋆ = f inside this project. **Resolved in `docs/addendum-v286.md`** (Lemma P404 and Theorem 330, self-contained).
2. **A representation of χ₀, χ₁ whose outside is the law's** (remark above), and the same question for the other fifth-order functions through g₃. **Resolved in `docs/addendum-v286.md`** (Theorem 332 and Corollary 155: explicit convergent-both-sides $q$-hypergeometric representations for $\chi_0, \chi_1$ and all ten fifth-order mock theta functions matching every entry of `v53` Theorem 35 outside).
3. **Orders 7 and 11** (v38 §7 item 5): Proposition P7 applies as soon as the law is written with a period integral; the laws are in Costin–Dunne–Saraeb (as reported), not in the project. **Resolved in `docs/addendum-v287.md`** (Lemma P406 and Theorem 333 apply `v53` Proposition P7 uniformly to all prime orders $p \ge 5$, specifically orders 7 and 11; Lemma P407, Theorem 334, and Corollary 156 prove $\mathcal{F}_0(1/q) = -\Phi_1^{(7)}(q)$, $\mathcal{F}_1(1/q) = -\Phi_2^{(7)}(q)$, $\mathcal{F}_2(1/q) = -q\Phi_3^{(7)}(q)$ directly by $q$-reversal Bailey pairs, showing exact factor-1 agreement with the continued law at order 7).
4. **ω outside.** The defining series of ω at 1/q is Σ q^{2n+2}/(q;q²)²ₙ₊₁, which converges; its relation to −Q·W(Q) was not examined. **Resolved in `docs/addendum-v286.md`** (Lemma P405 and Theorem 331: $\omega(1/q) = -q W(q) + \frac{q}{(q; q^2)_\infty^2}\sum_{n \ge 0} (-1)^n q^{n(n+1)}$, and $\omega^\star(q) = \sum_{n \ge 0} \frac{q^n}{(q; q^2)_{n+1}} = g_{3,3}(q; q^2)$ equals $\omega$ inside and $-q W(q)$ outside).
5. Unchanged: v53 §5 (general z; the sign twists; Theorems 17, 28 (ii) without the quoted law).

---

## 5. Scripts (`psi_star/v54/`)

- `t1_third.py [a b c d e]`: Lemma P8; (W3) from the q-series; the unique solution below the axis; the power series identities for f⋆ and for χ₀, χ₁ at 1/q. 3 minutes.
- `run_log.txt`: the complete output. `README.md`: requirements.
