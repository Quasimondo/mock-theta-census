# Mock theta search: addendum v93 (the member y = q on the lattice: a second cone sum, and the law of the integrals as a period relation with the matrix of the Rogers–Ramanujan functions; what a proof of M8 needs is the theorem of Lewis and Zagier for this waveform)

Session of 2 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Task: a proof of Observation M8 of `addendum-v92.md` by the lead named there (the 15 residue classes). That lead was examined and set aside (§5). A different route was found and tested: the law of v86 on the lattice is a period relation of weight 1 with a constant matrix N, N² = 1, and such a relation has at most one solution. So M8 is equivalent to the statement that the cone sums satisfy the same relation, which is what the theory of Maass waveforms (Lewis and Zagier) asserts for the two halves of a cusp form. M8 is not proved here: the steps that are missing are listed in §4, and they are done in v94 to v96. Scripts and output are in `psi_star/v93/`.

**Independent check** (Claude Opus, 2 Dec 2026, `psi_star/v96/check_v93_96.py`, one script for v93–v96, own code from the text; nothing from `m9.py`, `period.py`, `zwegers.py`, `law_lattice.py`; only q-series, no state or kernel integrals). M9 exactly to Q⁶⁹⁹: the cone sum P₃ against −Q⁻¹Ĝ(−1/Q) from Theorem 94 (b) of v92 at k = −1, and Ĝ(−Q) = 1 + P₁ − P₃; M8 again to the same order. Lemma P70 read (two lines). Not checked: Observation M10 and the transform of the kernel integrals (§4 numerics), which need the integrals.

*Results named for the map (Claude Opus, 9 Dec 2026, from the note above; nothing new was checked):* Observation M9 is the statement checked exactly above.

Labels: **proved** (a complete argument is written here; it has not been checked by anyone else), **proved, given …**, **verified** (numerics or exact series to the stated order), **literature** / **from memory** (not read today unless stated).

Notation of v85, v86, v92. Im x < 0, Q = e^{−2πix}, Q̃ = e^{2πi/x} (the nome at −1/x; it is P² of v86), u_k = Ĝ(−Qᵏ) (the solution of v85 on the lattice; double sums in Theorem 94 of v92), ũ_k the same at the nome Q̃. P₁ = P of v85. s_j = sin(jπ/5).

New notation.

  P₃(Q) = Σ_{(n,ν)∈ℤ²} w·(−1)^{n+ν}·Q^{(3ν²+ν)/2 − (5n²+n)/2},  w = 1, ½, 0 for |10n + 1| <, =, > |6ν + 1|,

  g(x) = (Q^{−11/60}·u₀, Q^{−59/60}·u₋₁)ᵀ,  f(x) = (Q^{−11/60}·P₁, Q^{1/60}·P₃)ᵀ,  N = (2/√5)·[−s₂, s₁; s₁, s₂].

P₃ is the cone sum of P₁ on the coset X = 10n + 1 in place of 10n + 3; its exponent is (5Y² − 3X² − 2)/120. N is symmetric and N² = 1, because s₁² + s₂² = 5/4.

---

## 0. Summary

1. **A second cone sum (Observation M9, verified exactly to Q³⁰⁰⁰).** P₃(Q) = −Q⁻¹·Ĝ(−1/Q). With M8 (P₁ = −Ĝ(−1)) and the three-term relation, every lattice value is a combination of 1, P₁, P₃ with coefficients in ℤ[Q, Q⁻¹]; for example Ĝ(−Q) = 1 + P₁ − P₃. In the vector notation M8 and M9 together read f = −g.
2. **The law on the lattice is a period relation (Observation M10, the constants verified to 22 digits).** At a = ½ and a = ½ + x the law of v86 (Observation M4 there; proved since v90, given Theorem 89) has elementary coefficients:

     g(x) = x⁻¹·N·g(−1/x) + ψ(x)  (Im x < 0),

   where ψ = (ψ₁, ψ₃) consists of kernel integrals only: ψ_j = Q^{−e_j}·ν₀^♭·{ℬ₀′(½) − (2πi/x)·I(a_j − ½)} at a₁ = ½, a₃ = ½ + x, with e = (11/60, 59/60). The matrix and the exponents are those of the Rogers–Ramanujan functions and of the fifth-order mock theta functions (𝒮 of v24, with other signs).
3. **Such a relation has one solution (Lemma P70, proved).** If N² = 1, then g(x) = x⁻¹N·g(−1/x) + ψ(x) on the lower half-plane implies 2g(x) = ψ(x) + x⁻¹N·ψ(−1/x). So the lattice values are an explicit transform of the kernel integrals, and (verified to 10⁻¹¹) so are the cone sums: f = −½[ψ(x) + x⁻¹Nψ(−1/x)].
4. **What M8 is equivalent to (Corollary 2; proved, given the relation of item 2).** M8 and M9 together hold if and only if f(x) = x⁻¹·N·f(−1/x) − ψ(x) for Im x < 0: the two cone sums satisfy the period relation of the lattice values.
5. **Why this should be a theorem (from memory; §4).** Above the axis ψ is the same function (the kernel integrals are holomorphic on the cut plane) and the relation is the law of the member 𝒢 itself (v86 §2). For a Maass cusp form of eigenvalue ¼, Lewis and Zagier prove that the period function of the series of positive coefficients continues across the positive real axis and is there the period function of minus the series of negative coefficients. P₁ and P₃ are, by their definition in v85, the negative halves in Zwegers' formula. So M8 and M9 would follow from that theorem. I have not read it today, and four steps on our side are not written (§4). v94 read it, and v94 to v96 supply the four steps (§4); M8 and M9 are Theorem 103 of v96, proved given the chain of v96 §4.
6. **The lead of v92 (the 15 residue classes).** Each class is a sum of the shape of the positive half in the nome Q¹⁵, with fractional characteristics. Bailey pairs for those would need a second free parameter, and nothing connects the 15 pieces to the double sum of v92, which is not dissected by the classes. Set aside.

---

## 1. The companion

**Observation M9 (verified here exactly to Q³⁰⁰⁰; proved, given Theorem 103 of v96, whose second formula is this statement).** P₃(Q) = −Q⁻¹·Ĝ(−1/Q), where by Theorem 94 (b) of v92

  Ĝ(−1/Q) = (Q)∞·{Σ_{a≥1} Q^{1−a}·[½Σ_{b=a}^{a+2} + Σ_{b≥a+3}] Q^{ab}/(Q)_{a+b−1} − ½Q − ½Q/(1 − Q)}.

2P₃ = 1 − 2Q − 3Q² − 2Q³ − 2Q⁴ − Q⁶ + 2Q⁷ + 2Q⁹ + …; the odd coefficients are at the exponents (t² − 1)/60, t ≡ ±1, ±11 modulo 30, the boundary points of the cone. Checked after division by (Q)∞, all coefficients up to Q³⁰⁰⁰ (`m9.py`). The coefficients of 2P₃ are at most 8 in absolute value in this range.

*Remarks.* (1) This is the negative half that belongs to F₃(1, 1; q) = −q·𝒢(−q; q) of Bringmann, Lovejoy and Rolen in the same sense as P₁ belongs to F₁(1, 1; q): q·𝒢(−q; q) is the sum of (−1)^{n+ν}q^{(3X²−5Y²+2)/120} over the positive cone 5|Y| < 3|X| of the same coset (verified to q²⁹⁹ in the session; not compared with their Proposition 3.2). (2) The coset X = 10n + 5 gives nothing new: its cone sum is 0, because n → −n − 1 changes the sign.

---

## 2. The law on the lattice

By v90 §0 item 2 (proved, given Theorem 89 of v88) the lattice values satisfy the law of v86: for a = ½ + kx, where z = e^{2πia} = −Q^{−k} and T = 1,

  u₋ₖ(Q) = ν₀^♭·{ℬ₀′(½) + (2πi/x)·[−Q̃^{−1/2}·I(a₁ − 1)·ũ₋₁ + Q̃^{−2}·I(a₁)·ũ₋₂]},  a₁ = a − ½,

in the notation of v86 §0 item 4 (ν₀^♭, ℬ₀ and I depend on a and x; the argument of I is written as in the scripts). With ũ₋₂ = Q̃²(ũ₀ − 1) + Q̃ũ₋₁ (the three-term relation at the nome Q̃) this is

  u₋ₖ(Q) = ψ^{raw} + A·ũ₀ + B·ũ₋₁,  A = ν₀^♭(2πi/x)·I(a₁),  B = ν₀^♭(2πi/x)·[Q̃^{−1}I(a₁) − Q̃^{−1/2}I(a₁ − 1)],  ψ^{raw} = ν₀^♭·{ℬ₀′(½) − (2πi/x)·I(a₁)}.

**Observation M10 (verified here to 3·10⁻²¹ at two x; proved, given Theorem 101 of v96, which is this statement).**

- at a = ½ (k = 0): x·A = −(2/√5)s₂·Q^{11/60}Q̃^{−11/60} and x·B = (2/√5)s₁·Q^{11/60}Q̃^{−59/60};
- at a = ½ + x (k = 1, the value u₋₁): x·A = (2/√5)s₁·Q^{59/60}Q̃^{−11/60} and x·B = (2/√5)s₂·Q^{59/60}Q̃^{−59/60}.

Hence g(x) = x⁻¹·N·g(−1/x) + ψ(x) with ψ_j = Q^{−e_j}ψ^{raw}_j. At a = ½ − x (the value u₁) the coefficients are not of this form: u₁ = 1 − u₀ + u₋₁/Q, so they are sums of two such terms.

*Remarks.* (1) The constants are those of the modular transformation of the Rogers–Ramanujan functions. A proof of M10 should be short: below the axis I is given by Theorem 37 of v55 as a combination of theta-type series and Mordell integrals at half-periods, and at these two points it must reduce to the two Rogers–Ramanujan products. Not done here. v96 proves M10 (Theorem 101 there): the integrals are I(0), I(1/b), I(b), I(b + 1/b) of Proposition M of v24, and the route through Theorem 37 of v55 suggested here was not needed. (2) The relation itself, with ψ computed from the integrals (the derivative by a circle of 16 points), holds to 8·10⁻¹² and 4·10⁻¹¹ at x = 0.3 − 0.6i and to 3·10⁻¹³ at x = −0.4 − 0.7i; the accuracy is that of the derivative.

---

## 3. Uniqueness and what M8 is equivalent to

**Lemma P70 (proved).** Let N be a constant matrix with N² = 1 and let g, ψ be functions on the lower half-plane with g(x) = x⁻¹·N·g(−1/x) + ψ(x) for all x. Then

  2·g(x) = ψ(x) + x⁻¹·N·ψ(−1/x).

In particular g is determined by ψ, and the only solution with ψ = 0 is g = 0.

*Proof.* The map x ↦ −1/x preserves the lower half-plane. The relation at −1/x is g(−1/x) = −x·N·g(x) + ψ(−1/x). Insert this into the relation at x: g(x) = −N²g(x) + x⁻¹Nψ(−1/x) + ψ(x). ∎

(For weight 1 the two applications of S give the factor x⁻¹·(−x) = −1; with N² = 1 this excludes a homogeneous solution. No count of modular forms is needed.)

**Corollary 2 (proved, given the relation of §2, that is: the law of v90 on the lattice, which is proved given Theorem 89 of v88, and Observation M10).** The following are equivalent:

- (a) M8 of v92 and M9: f = −g;
- (b) f(x) = x⁻¹·N·f(−1/x) − ψ(x) for Im x < 0;
- (c) 2f(x) = −ψ(x) − x⁻¹·N·ψ(−1/x) for Im x < 0.

*Proof.* (a) ⟹ (b) is the relation for g. (b) ⟹ (c) and (c) ⟹ (a) by Lemma P70 applied to −f and to g. ∎

(c) was tested directly: the right side, from the kernel integrals at x and −1/x, against the cone sums: 4·10⁻¹², 2·10⁻¹¹ at x = 0.3 − 0.6i and 2·10⁻¹³, 8·10⁻¹⁴ at x = −0.4 − 0.7i (`period.py` part 3). This is a check of M8 and M9 that uses no q-hypergeometric series for the cone sums.

---

## 4. The route to a proof, and what is missing

**The statement to use (from memory; J. Lewis and D. Zagier, *Period functions for Maass wave forms. I*, Ann. of Math. 153 (2001); for general groups R. Bruggeman, J. Lewis, D. Zagier, *Period functions for Maass wave forms and cohomology*, Mem. Amer. Math. Soc. 2015; neither read today).** For a Maass cusp form with spectral parameter s and Fourier coefficients A_n, let F(z) = Σ_{n>0} n^{s−1/2}A_n e^{2πinz} for Im z > 0 and F(z) = −Σ_{n<0} |n|^{s−1/2}A_n e^{2πinz} for Im z < 0. Then F(z) − z^{−2s}F(−1/z), defined off the real axis, extends holomorphically across the positive real axis. For eigenvalue ¼ one has s = ½ and the factor is z⁻¹. The paper of Lewis and Zagier has been read in v94: this statement is their Theorem 1 with (1.11), for the full modular group and Re s > 0, with the minus sign and s = ½ as stated here. Congruence subgroups and vector-valued forms are not in the paper; the direction that is needed is proved for vectors in Lemma P71 of v94 by their argument.

**How it would give M8 and M9.** Above the axis put G⁺(x) = (q^{11/60}·𝒢(−1; q), q^{59/60}·𝒢(−q; q))ᵀ, q = e^{2πix}. The law of v86 §2 above the axis has the same coefficient functions, continued; so G⁺(x) = x⁻¹N·G⁺(−1/x) + ψ(x) there, with the same ψ. If the vector with positive halves G⁺ and negative halves (−Q^{−11/60}P₁, −Q^{1/60}P₃) = −f is a (vector-valued) Maass cusp form of eigenvalue ¼ with u(−1/z) = N·u(z), then the theorem says that −f satisfies the relation below the axis with the continued ψ, which is (b) of Corollary 2.

**What is missing.**

1. *The theorem in the form needed* (vector-valued, or for the congruence subgroup of Bringmann, Lovejoy and Rolen, at s = ½), read in the sources, with its normalisation of the two halves. Done in v94: Lemma P71 there proves the needed direction for vectors by the argument of Lewis and Zagier. Theorem 97 there: M8 and M9 follow from three named inputs (the period relation above the axis, the same below, and the waveform of Zwegers and of Bringmann, Lovejoy and Rolen with the cone sums as its halves).
2. *That P₁, P₃ are the negative halves* of the forms G_{1,1,1}, G_{3,1,1} of Bringmann, Lovejoy and Rolen in their normalisation (v85 took P from Zwegers' formula as they quote it; open item of v85), and that the pair is closed under S. The second part would follow from item 3 below, by comparing two period relations for the same positive halves. Done in v95, which read the paper of Bringmann, Lovejoy and Rolen: Lemma P74 there (P₁, P₃ are the negative halves in the normalisation of Zwegers' functions) and Theorem 98 there (the pair is closed under S with the matrix N). By Theorem 97 of v94 the second part (closure under S) is not needed.
3. *The law above the axis as a theorem.* In v86 it is a derivation (the limit c₀ → ½ of Theorem Y′ of v35), verified to 5·10⁻⁸. Done in v96 (Theorem 100 there).
4. *A proof of M10* (Remark 1 of §2). Done in v96 (Theorem 101 there; see §2 Remark 1).
5. *The law below the axis* is proved, given Theorem 89 of v88 and what that rests on.

So the open identity of v92 is now on a standard path: the same statement for σ and σ\* is Cohen's theorem, proved through the waveform. What is new on our side is the relation for the q-hypergeometric double sums (items 3 to 5), which comes from the state integrals.

*Caveat.* The reading of the theorem of Lewis and Zagier above was from memory. v94 checked it against the paper: the case s = ½ is covered, congruence subgroups and vector-valued forms are not, and the needed direction for vectors is Lemma P71 of v94.

---

## 5. The 15 residue classes

With ν = 5μ + ρ and n = 3m + σ the cone |10n + 3| < |6ν + 1| becomes |30m + 10σ + 3| < |30μ + 6ρ + 1|, of slope 1, and the exponent is 15(5μ² − 3m²)/2 plus linear terms: each of the 15 classes is a sum of the shape of the positive half Σ_n Σ_{|j|≤n} in the nome Q¹⁵. Two obstacles:

- the linear terms are fractional multiples of the nome (x₀/10, y₀/6 in units of Q¹⁵), so each class needs a Bailey pair with window sums Σ_{|j|≤n} (−1)ʲ yʲ q^{−3j²/2} for a free y and a second free parameter for the other variable; the pair β_n = 1 of the positive half has neither;
- the classes are not classes of the exponent modulo 15, so they do not dissect the double sum of v92, and I found no other decomposition of the double sum into 15 pieces. v95 explains the 15 classes: they are the 15 terms of Zwegers' formula for S; 7 vanish and 8 give the two forms back.

Also tried in this session, without result (not in the scripts): the Bailey pairs relative to a = Q^e with β_n = Qⁿ/(Q^{e+1};Q)_{2n}, which give 𝔐 = 𝔇 + 2Σd(n)Qⁿ + 2Σ_{d≥1}Σ_{n≥1} Q^{n²+(d−1)n}α_n^{(d−1)} (proved by the Bailey lemma; checked to Q¹¹; the α are sparse for e = 0, 1 and have growing coefficients for e ≥ 3); a pairing of the Euler series with step functions (Shanks' formula for the tails of the pentagonal series); the constant-term form 𝔐 = −(Q)∞³·CT_t[t·θ(t²)/(θ(t)²(t;Q)∞)], θ(t) = (t;Q)∞(Q/t;Q)∞, on |Q| < |t| < 1 (from Kronecker's formula; checked to 10⁻²⁵ at two Q). Sharp partial sums of the Rogers–Ramanujan theta series do have a finite form (Andrews' Problem 83-13; S. O. Warnaar, *Partial-sum analogues of the Rogers–Ramanujan identities*, arXiv:math/0108193: weighted sums over Schur polynomials; literature, read through a summary); inserting it into the cone sum gives a fourfold sum that I could not match with the forms of v92.

---

## 6. Numerics (`psi_star/v93/`)

| line | statement | result |
|---|---|---|
| 1 | Observation M9: Q·2P₃/(Q)∞ = −2Ĝ(−1/Q)/(Q)∞, exact integer series | all coefficients to Q³⁰⁰⁰ |
| 2 | Observation M10: x·A, x·B divided by the nome powers against the entries of N; x = 0.3 − 0.6i, −0.4 − 0.7i; both rows | ≤ 3·10⁻²¹ |
| 3 | the relation g(x) − x⁻¹N·g(−1/x) = ψ(x), g from the double sums of v92, ψ from the integrals | ≤ 5·10⁻¹¹ |
| 4 | Lemma P70 for g: ψ(x) + x⁻¹Nψ(−1/x) − 2g(x) | ≤ 5·10⁻¹¹ |
| 5 | Corollary 2 (c): the same transform of ψ against the cone sums P₁, P₃ | ≤ 3·10⁻¹¹ |

(Lines 3 to 5: 22 digits working precision; the error is that of ℬ₀′(½), computed by Cauchy's formula on a circle of radius 0.12 with 16 points. In the session the nome exponents of line 2 were also fitted at five x near 0.3 − 0.6i, giving 11 and 59 over 60 to 20 digits; at a = ½ − x the same fit fails.)

---

## 7. Open

1. The five items of §4. Items 1 to 4 are done in v94, v95 and v96 (see §4); M8 and M9 are Theorem 103 of v96, proved given the chain of v96 §4.
2. Whether Lemma P70 has an analogue off the lattice (the three solutions of v86), where the relation involves three functions.
3. Unchanged: M1 of v85 (it would also follow from the route of §4), the open items of v92.

---

## 8. Scripts (`psi_star/v93/`)

- `m9.py [order]` (python-flint, exact; order 3000 in 15 seconds): line 1; output `run_log_m9.txt`.
- `period.py` (mpmath, 22 digits, 90 seconds; uses `psi_star/v55/k1_below.py`, `psi_star/v56/y1_below.py`): lines 2–5; output `run_log_period.txt`.
- `README.md`.
