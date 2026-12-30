# Mock theta search: addendum v295 (the second solution M(c) of v293 and the 'little μ-function' of Shibukawa–Tsuchimi: the little μ-function is the cone sum s(u) plus the Rogers–Ramanujan sum N(u) times an Appell–Lerch sum, and M(c) is the little μ-function in the nome Q plus N(u) times Zwegers' μ-function in the dual nome: a transformation law for the little μ-function under τ ↦ −1/τ, with M(c) as its Mordell integral)

Session of 30 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v294.md`. Task: the comparison promised in literature request L27 and left open in `addendum-v293.md` §6 item 2: is the cone sum s(u) of Theorem 343, or the function M(c) of Lemma P419, the 'little μ-function' lμ̂ of Shibukawa–Tsuchimi (arXiv:2603.03693v2), whose definition L27 transcribed? Mario: 'Can you do it'.

**Answer.** Neither is lμ̂, and both are tied to it by exact formulas. (1) (Q;Q)_∞·lμ̂ = iQ^{3/8}·s(u) + N(u)·(an Appell–Lerch sum): the cone sum is what is left of the little μ-function when N times an Appell–Lerch sum is taken away, and it does not depend on their second variable. (2) M(c) = e^{−πic}(Q;Q)_∞·lμ̂ + N(u)·(Gaussian)·(Zwegers' μ in the nome of −1/τ). So M(c) plays for lμ̂ the part that the Mordell integral h plays for Zwegers' μ.

**Second proof (30 Dec 2026, `addendum-v296.md`).** Theorem 346 has an elementary proof that uses neither (ST) nor Theorem 343 nor the elliptic-function argument of §2: partial fractions of 1/(z;Q)_∞ and the recurrence of Lemma P422 (a) (Theorem 348 there). With it (ST) follows from Theorem 343 (Corollary 165), so nothing in this addendum rests on the preprint's relation any more; Theorem 347 rests on Zwegers' Proposition 1.5 (2) only.

Checked by a second model (note below). **In print?** Search request S16 (answered 30 Dec 2026, `psi_star/literature/s16-readings-2026-12-30.md`): neither theorem was found as stated, but both have analogues at the other parameter values: Shibukawa–Tsuchimi, SIGMA 19 (2023) 014 (arXiv:2206.15137), Corollary 3.6 (3.17) writes their generalized μ-function at a = q^{k+1} as (a function of u − v) × Zwegers' μ plus (a function of u − v), and Proposition 4.1 (4.2) carries Zwegers' law under τ ↦ −1/τ over to it, for integer k. The limit a → 0 is taken in none of their three papers; the research session checked numerically that the factor in front of Zwegers' μ tends to N. **So the right words are: Theorems 346 and 347 are the a → 0 analogues of Corollary 3.6 and Proposition 4.1 of that paper; the explicit cone sum and the law with M(c) were not found in print.** They are not called new beyond that.

**Independent check** (Claude Opus 5.5, 30 Dec 2026; own script `psi_star/v295/check_v295_opus.py`, log `run_log_check_opus.txt`, 18 checks, all pass; `little_mu.py` not used). *Read:* Lemma P422 (a), the shift n ↦ n − 1 and Q^{−n} − QX = Q^{−n}(1 − Q^{n+1}X). Lemma P422 (b): the triple product, e^{πi(c+U)} = ie^{πiV}, and the root ζ^{1/2}, which cancels. Theorem 346: in Step 1, Theorem 343 and (a) with X = u/(QY); in Step 2, the specialisation X = u/Y of (ST) and ρ(uQ) = ρ(u). Step 3, the two places named in §5: the poles of D lie in YQ^ℤ, one per annulus, and they are simple; a pole of ρ at a zero u₀ of N would repeat at u₀Q^k → 0, where N ≠ 0, so u₀ ∈ YQ^ℤ, which is excluded for generic Y. Step 4: θ(1) = 0, N(1) = G(Q) ≠ 0. Corollary 164. Theorem 347: μ(c) = ½h(½ − c), then (Z). All correct. *Tested* (at x = 0.3 − 0.8i and x = −0.2 − 0.35i, with errors ≤ 3·10⁻³²): (ST) for lμ̂ as transcribed; Lemma P422 (a); Lemma P422 (b), at three points and for two branches of V and c; Theorem 346 at three (X, Y), and the claim that the remainder depends on XY only (two pairs with the same product); (Z) with h by quadrature; μ(c) = ½h(½ − c); Theorem 347 at two Y with μ(c) by quadrature; Corollary 164. **No error found.** (ST) itself is still quoted from the preprint and tested numerically, as §5 item 3 says.

Labels: **proved** (a complete argument is written here), **proved, given …**.

## 0. Notation

x with Im x < 0, τ = −x, Q = e^{2πiτ}, |Q| < 1, Q^α = e^{2πiτα}. N(u) = Σ_{j≥0} Q^{j²}uʲ/(Q;Q)ⱼ and s(u) = Σ_{j>m≥0} (−1)^{j+m}u^m Q^{(j²+2jm−m²+j−m−1)/2}/(Q;Q)ⱼ as in v293; both are entire functions of u. μ(c) = ∫_ℝ e^{−πixs²+2πcs}/(1 + e^{2πs}) ds; M(c) = Σ_j (−1)ʲeⱼμ(c + jx) = N(u)μ(c) + iQ^{3/8}e^{−πic}s(u) with **u = −e^{−2πic}** (Lemma P419).

From Shibukawa–Tsuchimi, as transcribed in `psi_star/literature/l27-transcriptions.md` from the page images, with their q written Q:

- θ(X) = (X;Q)_∞(Q/X;Q)_∞ = (Q;Q)_∞^{−1}·Σ_{n∈ℤ} (−X)ⁿQ^{n(n−1)/2}; θ(QX) = −θ(X)/X;
- **lμ̂(X, Y) = iQ^{−1/8}·[Σ_{n∈ℤ} (X;Q)ₙ(−1)ⁿQ^{n(n−1)/2}Y^{−n}] / ((X;Q)_∞(Q;Q)_∞θ(QY))** (their Definition 1; (X;Q)ₙ = (X;Q)_∞/(XQⁿ;Q)_∞ for all n ∈ ℤ);
- **(ST)** their (1.45): N(XY)·lμ̂(X, Y) + XY·N(XYQ)·lμ̂(X/Q, Y) = iQ^{−1/8}.

The Appell–Lerch sum used here: for X ∉ Q^ℤ, Y ∉ Q^ℤ,

**A(X, Y) = −iQ^{−1/8}/(Y·(Q;Q)_∞θ(1/Y)) · Σ_{n∈ℤ} (−1)ⁿQ^{n(n+1)/2}Y^{−n}/(1 − Q^{n+1}X).**

Zwegers' functions (thesis, arXiv:0807.4834, Chapter 1; the numbers are as read by the research session on the page images, answer to S16: ϑ and μ in Propositions 1.3, 1.4, p. 8, h in Definition 1.1, p. 6): ϑ(v; τ) = Σ_{ν∈ℤ+½} e^{πiν²τ+2πiν(v+½)}, μ_Z(U, V; τ) = e^{πiU}ϑ(V; τ)^{−1}·Σ_{n∈ℤ} (−1)ⁿe^{πi(n²+n)τ+2πinV}/(1 − e^{2πinτ+2πiU}), h(z; τ) = ∫_ℝ e^{πiτs²−2πzs}/cosh(πs) ds, and **(Z)** his Proposition 1.5 (2), p. 11 (in the first version of this addendum I called it Theorem 1.11 (2) from memory; that is a different statement, the law of the completed function): (−iτ)^{−1/2}e^{πi(U−V)²/τ}μ_Z(U/τ, V/τ; −1/τ) + μ_Z(U, V; τ) = h(U − V; τ)/(2i).

## 1. Statements

**Lemma P422 (the Appell–Lerch sum; proved).**
(a) A(QX, Y) + QXY·A(X, Y) = iQ^{−1/8}.
(b) If e^{2πiV} = 1/Y, U = V + ½ − c and QXY = −e^{−2πic}, then A(X, Y) = i·e^{πic}·μ_Z(U, V; τ).

**Theorem 346 (the little μ-function is the cone sum plus N times an Appell–Lerch sum; proved: Theorem 348 of v296 proves it without assumptions, the proof in §2 here uses (ST) and Theorem 343 of v293).** For X, Y ∉ Q^ℤ, with u = QXY:

(Q;Q)_∞·lμ̂(X, Y) = iQ^{3/8}·s(u) + N(u)·A(X, Y).

In particular (Q;Q)_∞·lμ̂(X, Y) − N(QXY)·A(X, Y) depends on the product XY only, and is entire in it.

**Corollary 164 (the two relations are one; proved, given Theorem 343).** For m̃(c) = e^{πic}M(c): N(u)·m̃(c + x) + u·N(uQ)·m̃(c) = iQ^{−1/8}(Q;Q)_∞. This is the relation (ST) for the function (Q;Q)_∞·lμ̂(u/(QY), Y) of u, with the same right side. So, through Theorem 346 and Lemma P422 (a), Theorem 343 and (ST) are one relation written for the two sides of Theorem 346.

**Theorem 347 (M(c) is the little μ-function plus N times the dual μ-function; proved, given Theorem 346 and (Z)).** For every Y ∉ Q^ℤ, with e^{2πiV} = 1/Y, U = V + ½ − c and u = −e^{−2πic}:

M(c) = e^{−πic}·(Q;Q)_∞·lμ̂(u/(QY), Y) + N(u)·i·(−iτ)^{−1/2}e^{πi(½−c)²/τ}·μ_Z(U/τ, V/τ; −1/τ).

The left side does not depend on Y.

## 2. Proofs

**Lemma P422.** (a) Let S(X) = Σ_n (−1)ⁿQ^{n(n+1)/2}Y^{−n}/(1 − Q^{n+1}X). The shift n ↦ n − 1 gives S(QX) = −Y·Σ_n (−1)ⁿQ^{n(n+1)/2}Q^{−n}Y^{−n}/(1 − Q^{n+1}X). So S(QX) + QXY·S(X) = −Y·Σ_n (−1)ⁿQ^{n(n+1)/2}Y^{−n}(Q^{−n} − QX)/(1 − Q^{n+1}X) = −Y·Σ_n (−1)ⁿQ^{n(n−1)/2}Y^{−n} = −Y(Q;Q)_∞θ(1/Y), and the factor in front of A turns this into iQ^{−1/8}.
(b) By Jacobi's triple product (Zwegers, Proposition 1.3 (8)) ϑ(V; τ) = −iQ^{1/8}ζ^{−1/2}(Q;Q)_∞θ(ζ) with ζ = e^{2πiV} = 1/Y; e^{πic}e^{πiU} = i·e^{πiV}; and e^{2πiU} = −e^{−2πic}/Y = QX, so the denominators are 1 − Q^{n+1}X. Collecting: i·e^{πic}μ_Z(U, V; τ) = i·i·ζ^{1/2}·S(X)/(−iQ^{1/8}ζ^{−1/2}(Q;Q)_∞θ(1/Y)) = A(X, Y). (The same root ζ^{1/2} = e^{πiV} stands in the numerator and, inverted, in the denominator, so only ζ occurs.) ∎

**Theorem 346.** Fix Y ∉ Q^ℤ and write, as functions of u, Λ(u) = lμ̂(u/(QY), Y) and F(u) = iQ^{3/8}s(u) + N(u)·A(u/(QY), Y).

*Step 1: F satisfies (ST).* By Theorem 343, N(u)s(uQ) + u·N(uQ)s(u) = Q^{−1/2}[(Q;Q)_∞ − N(u)N(uQ)]. Hence N(u)F(uQ) + u·N(uQ)F(u) = iQ^{−1/8}(Q;Q)_∞ + N(u)N(uQ)·[A(u/Y, Y) + u·A(u/(QY), Y) − iQ^{−1/8}], and the bracket is 0 by Lemma P422 (a) with X = u/(QY).

*Step 2.* (ST) with X = u/Y says N(u)Λ(uQ) + u·N(uQ)Λ(u) = iQ^{−1/8}. So D(u) = (Q;Q)_∞Λ(u) − F(u) satisfies N(u)D(uQ) = −u·N(uQ)D(u), and with θ(Qu) = −θ(u)/u the function ρ(u) = D(u)θ(u)/N(u) satisfies ρ(uQ) = ρ(u).

*Step 3: ρ is constant.* ρ is meromorphic on ℂ∖{0}. D has poles at most at u ∈ Y·Q^ℤ, and they are simple: for A this is clear; for lμ̂(X, Y) the factor 1/(X;Q)_∞ has simple poles at X = Q^{−k}, k ≥ 0, and the coefficients (X;Q)ₙ with n < 0 have simple poles at X = Q^k, 1 ≤ k ≤ |n|, two disjoint sets. A pole of ρ at a zero u₀ of N would, by the periodicity, repeat at all u₀Q^k; for large k these points are near 0, where N ≠ 0, so they would have to be poles of D, that is u₀ ∈ Y·Q^ℤ. For Y outside the countable set (zeros of N)·Q^ℤ this does not happen. So for such Y, ρ has at most one simple pole in a period annulus; an elliptic function of order at most one is constant.

*Step 4: the constant is 0.* At u = 1: θ(1) = 0, N(1) = G(Q) ≠ 0 (a product), and D is finite at 1 since Y ∉ Q^ℤ. So ρ = 0 and D = 0 for Y outside a countable set, hence for all Y ∉ Q^ℤ by continuity. ∎

**Corollary 164.** From M(c) = N(u)μ(c) + iQ^{3/8}e^{−πic}s(u), the rule μ(c + x) = −Q^{1/2}u·μ(c) + iQ^{3/8}e^{−πic} (v55) and Theorem 343: N(u)M(c + x) + Q^{1/2}u·N(uQ)M(c) = iQ^{3/8}e^{−πic}·{N(u)N(uQ) + Q^{1/2}[N(u)s(uQ) + u·N(uQ)s(u)]} = iQ^{3/8}e^{−πic}(Q;Q)_∞; multiply by Q^{−1/2}e^{πic} and use e^{πi(c+x)} = Q^{−1/2}e^{πic}. The last sentence: Step 1 of the proof of Theorem 346 can be read in both directions. ∎

**Theorem 347.** μ(c) = ½·h(½ − c; τ) (write 1 + e^{2πs} = 2e^{πs}cosh πs). By (Z) with U − V = ½ − c: μ(c) = i·μ_Z(U, V; τ) + i·(−iτ)^{−1/2}e^{πi(½−c)²/τ}μ_Z(U/τ, V/τ; −1/τ). Multiply by N(u), add iQ^{3/8}e^{−πic}s(u), and use Lemma P422 (b) and Theorem 346 with X = u/(QY): N(u)·i·μ_Z(U, V; τ) + iQ^{3/8}e^{−πic}s(u) = e^{−πic}[N(u)A(X, Y) + iQ^{3/8}s(u)] = e^{−πic}(Q;Q)_∞·lμ̂(X, Y). ∎

## 3. Remarks

1. **The answer to S15 item 4 and L27.** s(u) is not the little μ-function, and Theorem 343 is not a new relation: by Theorem 346 and the elementary Lemma P422 (a) it is their (1.45), written for the other side (Corollary 164). What is not in their paper (L27: 'no Appell–Lerch form, no double sum, no continuous integral') is Theorem 346, which gives all three at once: an Appell–Lerch form, a double sum, and through Theorem 347 an integral, since M(c) is an integral along the line L* (Lemma P419 of v293).
2. **The shape of Theorem 347.** It is Zwegers' law (Z) one level down. (Z) says: μ in the nome Q plus Gaussian times μ in the dual nome is the Mordell integral. Theorem 347 says: (Q;Q)_∞e^{−πic}·lμ̂ in the nome Q plus N(u) times Gaussian times μ in the dual nome is M(c). The dual partner of the little μ-function is not a little μ-function but N times the big one.
3. **The second variable.** In Theorem 347 the two terms on the right each depend on Y, the sum does not. For Zwegers' μ the same happens with U, V at fixed U − V.
4. **For the z-family.** In Part III, Theorem 12.1, the integrals below the axis are N_Q(1/z)·μ plus cone sums 𝒬₁. By Theorem 346 the combination N·μ(…) + 𝒬₁ is, up to the explicit factors, a little μ-function plus N times a dual μ-function. Not written out.

## 4. Checks

`psi_star/v295/little_mu.py` (mpmath, 30 digits, 11 s, **28 checks, all pass**; log `run_log.txt`), at x = 0.3 − 0.8i (|Q| = 0.007) and x = 0.3 − 0.25i (|Q| = 0.21):

| check | what | largest difference |
|---|---|---|
| 1 | their (1.45) and (1.25) with the transcribed definition | 5·10⁻³¹ |
| 2 | Lemma P422 (b), two Y | 2·10⁻³⁰ |
| 3 | Lemma P422 (a), two Y | 9·10⁻³¹ |
| 4 | Theorem 346 at three (X, Y) | 7·10⁻³¹ |
| 5 | (Z), Zwegers' Proposition 1.5 (2), in the form used, two Y | 4·10⁻³⁰ |
| 6 | Theorem 347 with M(c) from the integral μ(c), two Y | 2·10⁻³⁰ |
| 7 | Corollary 164 | 10⁻³¹ |

How it was found: the two relations (Corollary 164 and (ST)) were seen to agree; the periodic remainder was computed numerically and compared with Zwegers' dual term for several choices of the second variable; e^{2πiV} = 1/Y gave agreement to 31 digits.

## 5. Open

1. *[Done 30 Dec 2026, Claude Opus 5.5: independent check note at the top; no error.]* Not read by a second model. Places to look at first: Step 3 of the proof of Theorem 346 (that the poles are simple and that zeros of N give no poles), and the signs and roots in Lemma P422 (b).
2. *(Answered 30 Dec 2026, see the top.)* Is Theorem 346 or 347 in print? Not as stated; they are the a → 0 analogues of Shibukawa–Tsuchimi 2023, Corollary 3.6 and Proposition 4.1. *[Done 30 Dec 2026, `addendum-v296.md`: the limit of their Definition 1.1 and Corollary 1.5 is carried through, and Theorem 346 is proved directly in the limit form.]* Open on our side: to carry the limit a → 0 through their (3.17) and see Theorem 346 come out (the research session did not; it would be a second proof that does not use the elliptic-function argument). Nothing was found on a law under τ ↦ −1/τ for the Ramanujan equation elsewhere (Garoufalidis–Wheeler treat the case a = q only).
3. *[Done 30 Dec 2026: Corollary 165 (a) of v296 proves (ST) from Theorem 343.]* (ST) is quoted from a preprint; here it is checked numerically only. With Corollary 164 it could be proved from Theorem 343 if Theorem 346 had a proof that does not use it; I do not have one.
4. Remark 4: rewrite Theorem 12.1 of Part III with the little μ-function. Not done.
