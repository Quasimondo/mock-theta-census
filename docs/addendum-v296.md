# Mock theta search: addendum v296 (an elementary proof of Theorem 346 of v295: partial fractions of 1/(z;Q)_∞ turn the little μ-function of Shibukawa–Tsuchimi into a series of Appell–Lerch sums, and the first-order recurrence of the Appell–Lerch sum turns that series into N(u) times one Appell–Lerch sum plus the cone sum s(u); this is the limit a → 0 of their finite formulas carried through; with it their relation (1.45) follows from Theorem 343 of v293)

Session of 30 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v295.md`. Task: item 2 of v295 §5, 'to carry the limit a → 0 through their (3.17) and see Theorem 346 come out … a second proof that does not use the elliptic-function argument'. Mario: 'Try that second proof first'.

**Answer.** The limit can be carried through, and in the limit both steps are short and need nothing quoted. Step one: the partial fractions of 1/(z;Q)_∞ (classical, proved below) write the little μ-function as a series of Appell–Lerch sums at X, XQ, XQ², … (Lemma P423 (b); the research session had noted this series as a side remark in its S16 report). Step two: the Appell–Lerch sum obeys a first-order recurrence (Lemma P422 (a) of v295), so each term of the series is a multiple of the first one plus a finite sum; summed up, the multiples give N(u) and the finite sums give the cone sum s(u), exponent for exponent. **So Theorem 346 holds without (ST), without Theorem 343 and without the elliptic-function argument (Theorem 348).** Two consequences: Shibukawa–Tsuchimi's relation (1.45), which v295 had to quote from a preprint, now follows from Theorem 343 of v293 (Corollary 165 (a)); and Theorem 347 of v295 rests on Zwegers' published law alone.

Checked by a second model (note below). **In print?** As for Theorem 346 (S16): the statement was not found in print; it is the a → 0 analogue of Shibukawa–Tsuchimi, SIGMA 19 (2023) 014, Corollary 3.6. The route here is the a → 0 form of their Corollary 1.5, whose proof (their p. 14, read by the research session for L29) also starts from partial fractions (see §3, Remarks 1, 2). Nothing is called new beyond that.

**Independent check** (Claude Opus 5.5, 30 Dec 2026; own script `psi_star/v296/check_v296_opus.py`, log `run_log_check_opus.txt`, 13 checks, all pass; `second_proof.py` not used). *Read:* Lemma P423 (a): Euler's second sum at w = Q^{m+1}, and the continuation through uniform convergence on compact sets away from Q^{−ℕ}. Lemma P423 (b): (X;Q)ₙ/(X;Q)_∞ = 1/(XQⁿ;Q)_∞ for n ∈ ℤ; the bound δ = inf|1 − XQᵏ| > 0 and the dominating double series (the first place named in §5); the shift n = n′ + 1 giving −S(XQⁱ)/Y (the third place); θ(QY) = θ(1/Y). Lemma P423 (c): the induction, with exponent (i−1) + (i−1)(i−2)/2 = i(i−1)/2 and m′i − m′(m′+1)/2. Theorem 348: the coefficient Q^{i²}uⁱ; the exponent i(i+1) + 2mi − m(m+1) = (exponent of s) + 1; and the splitting (the second place), which is justified because m(2i − m − 1) ≥ 0. Corollary 165: (*) is Step 1 of v295 read as an identity; (a) and (b) follow. All correct. *Tested* (at x = 0.3 − 0.8i and 0.3 − 0.25i; errors ≤ 2·10⁻³², with my definitions of v295 and lμ̂ from Definition 1 with (X;Q)ₙ, n ∈ ℤ): P423 (a) at |z| < 1 and two points with |z| > 1; P423 (b); P423 (c) for i = 0, …, 7; Theorem 348 at three (X, Y), one with |X| > 1/|Q|; (ST) = Corollary 165 (a); Theorem 343; the exponent identity, exactly. *Not tested:* Remarks 1, 2 (the finite form and the misprint in (1.33)), which are not used in the proofs. **No error found.**

Labels: **proved** (a complete argument is written here), **proved, given …**, **classical**.

## 0. Notation

As in v295 §0: |Q| < 1; N(u) = Σ_{j≥0} Q^{j²}uʲ/(Q;Q)ⱼ; s(u) = Σ_{j>m≥0} (−1)^{j+m}u^m Q^{(j²+2jm−m²+j−m−1)/2}/(Q;Q)ⱼ; θ(X) = (X;Q)_∞(Q/X;Q)_∞; for X, Y ∉ Q^ℤ

- lμ̂(X, Y) = iQ^{−1/8}·[Σ_{n∈ℤ} (X;Q)ₙ(−1)ⁿQ^{n(n−1)/2}Y^{−n}] / ((X;Q)_∞(Q;Q)_∞θ(QY)) (Shibukawa–Tsuchimi, arXiv:2603.03693v2, Definition 1, as transcribed in L27 from the page image). Since (X;Q)ₙ/(X;Q)_∞ = 1/(XQⁿ;Q)_∞ for every n ∈ ℤ, this is **lμ̂(X, Y) = iQ^{−1/8}/((Q;Q)_∞θ(QY)) · Σ_{n∈ℤ} (−1)ⁿQ^{n(n−1)/2}Y^{−n}/(XQⁿ;Q)_∞**;
- A(X, Y) = −iQ^{−1/8}/(Y·(Q;Q)_∞θ(1/Y)) · S(X), S(X) = Σ_{n∈ℤ} (−1)ⁿQ^{n(n+1)/2}Y^{−n}/(1 − Q^{n+1}X);
- Lemma P422 (a) of v295 (proved there by a shift of the summation index): A(QX, Y) + QXY·A(X, Y) = iQ^{−1/8}.

Euler's two sums: Σ_{m≥0} z^m/(Q;Q)_m = 1/(z;Q)_∞ for |z| < 1, and Σ_{i≥0} (−1)^iQ^{i(i−1)/2}w^i/(Q;Q)_i = (w;Q)_∞ for all w.

## 1. Statements

**Lemma P423 (partial fractions, the series of Appell–Lerch sums, the solved recurrence; (a) classical, with a proof; (b), (c) proved).**
(a) For z ∉ {Q^{−i} : i ≥ 0}: (Q;Q)_∞/(z;Q)_∞ = Σ_{i≥0} (−1)^i Q^{i(i+1)/2} / ((Q;Q)_i·(1 − zQ^i)).
(b) For X, Y ∉ Q^ℤ: (Q;Q)_∞·lμ̂(X, Y) = Σ_{i≥0} (−1)^i Q^{i(i+1)/2}/(Q;Q)_i · A(XQ^i, Y).
(c) For X, Y ∉ Q^ℤ, u = QXY and i ≥ 0: A(XQ^i, Y) = (−u)^i Q^{i(i−1)/2}·A(X, Y) + iQ^{−1/8}·Σ_{m=0}^{i−1} (−u)^m Q^{mi − m(m+1)/2}.

**Theorem 348 (the little μ-function is the cone sum plus N times an Appell–Lerch sum, with no assumption; proved).** For X, Y ∉ Q^ℤ, with u = QXY:

(Q;Q)_∞·lμ̂(X, Y) = iQ^{3/8}·s(u) + N(u)·A(X, Y).

**Corollary 165 (the relation (1.45) of Shibukawa–Tsuchimi and Theorem 343; proved, given the statement named in each part).**
(a) (Given Theorem 343 of v293, which is proved there.) For X, Y ∉ Q^ℤ: N(XY)·lμ̂(X, Y) + XY·N(XYQ)·lμ̂(X/Q, Y) = iQ^{−1/8}. This is their (1.45), called (ST) in v295.
(b) (Given (ST).) Conversely (ST) gives Theorem 343: N(u)N(uQ) + Q^{1/2}[N(u)s(uQ) + u·N(uQ)s(u)] = (Q;Q)_∞ for all u.
(c) Hence Theorem 346 and Corollary 164 of v295 hold without (ST), and Theorem 347 of v295 holds given Zwegers' Proposition 1.5 (2) alone.

## 2. Proofs

**Lemma P423.** (a) Let |z| < 1. Then 1/(1 − zQ^i) = Σ_{m≥0} z^mQ^{im}, and the double series Σ_i Σ_m |Q|^{i(i+1)/2}|z|^m|Q|^{im}/|(Q;Q)_i| converges, so the order may be changed: the right side is Σ_m z^m·Σ_i (−1)^iQ^{i(i−1)/2}(Q^{m+1})^i/(Q;Q)_i = Σ_m z^m·(Q^{m+1};Q)_∞ by Euler's second sum, and (Q^{m+1};Q)_∞ = (Q;Q)_∞/(Q;Q)_m, so by Euler's first sum the right side is (Q;Q)_∞/(z;Q)_∞. For the other z: on a compact set K that contains no point Q^{−i}, the numbers |1 − zQ^i| (z ∈ K, i ≥ 0) are bounded below, because 1 − zQ^i → 1 uniformly on K; so the series converges uniformly on K, both sides are meromorphic in z with poles at most at the points Q^{−i}, and they agree for |z| < 1, hence everywhere.

(b) Put z = XQⁿ in (a); this is not a pole because X ∉ Q^ℤ. By the formula for lμ̂ in §0,

lμ̂(X, Y) = iQ^{−1/8}/((Q;Q)_∞²·θ(QY)) · Σ_{n∈ℤ} Σ_{i≥0} (−1)ⁿQ^{n(n−1)/2}Y^{−n}·(−1)^iQ^{i(i+1)/2} / ((Q;Q)_i·(1 − XQ^{n+i})).

Let δ = inf_{k∈ℤ} |1 − XQ^k|; δ > 0, since X ∉ Q^ℤ, 1 − XQ^k → 1 for k → +∞ and |1 − XQ^k| → ∞ for k → −∞. So the double series is dominated by δ^{−1}·Σ_n |Q|^{n(n−1)/2}|Y|^{−n}·Σ_i |Q|^{i(i+1)/2}/|(Q;Q)_i| < ∞, and the order may be changed. For fixed i the sum over n is, with n = n′ + 1,

Σ_{n′} (−1)^{n′+1}Q^{n′(n′+1)/2}Y^{−n′−1}/(1 − Q^{n′+1}·XQ^i) = −S(XQ^i)/Y = (Q;Q)_∞θ(1/Y)·A(XQ^i, Y)/(iQ^{−1/8}).

Since θ(QY) = (QY;Q)_∞(1/Y;Q)_∞ = θ(1/Y), the factors in front cancel up to 1/(Q;Q)_∞. This is (b).

(c) Lemma P422 (a) of v295 at the point XQ^{i−1} says A(XQ^i, Y) = iQ^{−1/8} − uQ^{i−1}·A(XQ^{i−1}, Y) (i ≥ 1). The case i = 0 of (c) is trivial. If (c) holds for i − 1, then

A(XQ^i, Y) = iQ^{−1/8} + (−u)^iQ^{(i−1)+(i−1)(i−2)/2}A(X, Y) + iQ^{−1/8}Σ_{m=0}^{i−2} (−u)^{m+1}Q^{(i−1)+m(i−1)−m(m+1)/2},

and (i−1) + (i−1)(i−2)/2 = i(i−1)/2, while with m′ = m + 1 the last exponent is m′(i−1) − m′(m′−1)/2 = m′i − m′(m′+1)/2; the first term iQ^{−1/8} is the term m′ = 0. ∎

**Theorem 348.** Only Lemma P423 is used. Insert (c) into (b). The terms with A(X, Y) give

A(X, Y)·Σ_{i≥0} (−1)^iQ^{i(i+1)/2}(−u)^iQ^{i(i−1)/2}/(Q;Q)_i = A(X, Y)·Σ_i Q^{i²}u^i/(Q;Q)_i = N(u)·A(X, Y).

The other terms give

iQ^{−1/8}·Σ_{i>m≥0} (−1)^{i+m}u^m Q^{[i(i+1) + 2mi − m(m+1)]/2}/(Q;Q)_i,

and [i(i+1) + 2mi − m(m+1)]/2 = (i² + 2im − m² + i − m − 1)/2 + ½, which is the exponent of s(u) plus ½; so this part is iQ^{−1/8}Q^{1/2}s(u) = iQ^{3/8}s(u). Splitting the series of (b) into the two parts is allowed because each part converges absolutely: the first is the series of N(u); in the second, 2mi − m(m+1) = m(2i − m − 1) ≥ 0 for 0 ≤ m < i, so its terms are at most |Q|^{i(i+1)/2}·max(1, |u|)^i/|(Q;Q)_i|, and there are i of them for each i. ∎

**Corollary 165.** Fix Y ∉ Q^ℤ and put F(u) = iQ^{3/8}s(u) + N(u)·A(u/(QY), Y), as in the proof of Theorem 346 in v295. By Lemma P422 (a) with X = u/(QY),

N(u)F(uQ) + u·N(uQ)F(u) = iQ^{3/8}[N(u)s(uQ) + u·N(uQ)s(u)] + iQ^{−1/8}N(u)N(uQ)   (*)

(this is Step 1 of that proof, read as an identity), and by Theorem 348 F(u) = (Q;Q)_∞·lμ̂(u/(QY), Y), F(uQ) = (Q;Q)_∞·lμ̂(u/Y, Y).
(a) By Theorem 343 the right side of (*) is iQ^{−1/8}(Q;Q)_∞. Divide by (Q;Q)_∞ and write u = XY.
(b) By (ST) the left side of (*) is iQ^{−1/8}(Q;Q)_∞ whenever Y and u/Y are not in Q^ℤ; multiply (*) by −iQ^{1/8}. For every u ≠ 0 there is such a Y, and both sides of Theorem 343 are entire in u, so u = 0 follows by continuity.
(c) Theorem 346 is Theorem 348. In v295, Corollary 164 uses Theorem 343 for its first sentence and Theorem 346 with Lemma P422 (a) for the rest; Theorem 347 uses Theorem 346, Lemma P422 (b) and Zwegers' law (Z). ∎

## 3. Remarks

1. **This is the limit a → 0.** Shibukawa–Tsuchimi's generalized μ-function (SIGMA 19 (2023) 014, Definition 1.1, as transcribed in the S16 report) at α = k + 1 has the terms (e^{2πiu}Q^{n+1};Q)_∞/(e^{2πiu}Q^{n−k};Q)_∞ = 1/(e^{2πiu}Q^{n−k};Q)_{k+1}. Put e^{2πiu} = XQ^k and e^{2πiv} = 1/(QY). Then
   e^{−πi(k+1)(u−v)}·ϑ(v)·μ(u, v; k+1) = Σ_n (−1)ⁿe^{2πi(n+½)v}Q^{n(n+1)/2}/(XQⁿ;Q)_{k+1} → e^{πiv}·(Q;Q)_∞θ(QY)·lμ̂(X, Y)/(iQ^{−1/8})   (k → ∞),
   term by term, because e^{2πinv}Q^{n(n+1)/2} = Y^{−n}Q^{n(n−1)/2}. (Numerical, check 6: the difference falls like |Q|^k. I have not written out the domination; the limit is not used in the proofs above. Compare their (1.24) in arXiv:2603.03693, which states such a limit in their normalisation; I have not matched the two normalisations.) For finite k the partial fractions of 1/(z;Q)_k, a finite sum with the coefficients (−1)^jQ^{j(j+1)/2}/((Q;Q)_j(Q;Q)_{k−1−j}), give in the same way
   μ(u, v; k) = e^{πi(k−1)(u−v+τ)}·Σ_{j<k} (−1)^{k−1−j}Q^{(k−1−j)²/2}/((Q;Q)_j(Q;Q)_{k−1−j})·μ_Z(u − jτ, v)
   (checked for k = 2, 3, 4 to 30 digits, check 7). This is the content of their Corollary 1.5 (1.33); Lemma P423 (a), (b) are its limit k → ∞, where 1/(Q;Q)_{k−1−j} becomes 1/(Q;Q)_∞. Their Corollary 3.6 (3.17) is then the finite form of Theorem 348: F_{k+1} tends to N (S16 report) and the part with the q-Hermite polynomials must tend to the cone sum. I have not derived (3.17) from (1.33), and I have not taken the limit of (3.17) itself: Theorem 348 is proved directly.
2. **A misprint in the statement of their Corollary 1.5 (L29, answered 30 Dec 2026; erratum 27 in `docs/errata.md`).** The research session compared with the page images (arXiv v4 and the SIGMA PDF, identical there): the statement (1.33) on p. 7 is printed with e^{−πi(k−1)(u−v−τ)} in front, while the authors' own proof on p. 14 ends with e^{πi(k−1)(u−v+τ)}, everything else the same. The proof's form is the correct one: it agrees with Definition 1.1 to 30 digits (check 7 here; 10⁻³² in the research session's own script `psi_star/literature/l29_checks/st1_133.py`), the printed statement is off by 0.43, 0.023, 0.005 for k = 2, 3, 4 at |Q| = 0.21. The S16 report had transcribed the page faithfully. Their proof starts from the partial fractions of Π_{l<k} 1/(1 − e^{2πiu}q^{n−l}); so the finite form of step one of the proof above is theirs, and Lemma P423 (a), (b) are its limit. Nothing here depended on the answer.
3. **What the proof shows about the little μ-function.** The second variable Y enters lμ̂ only through the one Appell–Lerch sum A(X, Y); the rest, iQ^{3/8}s(QXY), is entire in the product. In v295 this needed the elliptic-function argument; here it is read off from the recurrence.
4. **(ST) from our side.** (ST) is a Casoratian-type relation between the Rogers–Ramanujan sum and the little μ-function. By Corollary 165 it is the same statement as Theorem 343, which v293 proved through the second solution M(c), a sum of Mordell integrals (its Lemma P419). So the chain v293 → v296 proves (1.45) of arXiv:2603.03693 independently of that preprint; their own proof is not known to me (the transcription L27 gives statements only).
5. **The same two steps for other bilateral sums.** Nothing in the proof is special to this sum except that the coefficient of the bilateral series is 1/(XQⁿ;Q)_∞. Not tried for other kernels.

## 4. Checks

`psi_star/v296/second_proof.py` (mpmath, 30 digits, 20 s, **34 checks, all pass**; log `run_log.txt`), at x = 0.3 − 0.8i (|Q| = 0.007) and x = 0.3 − 0.25i (|Q| = 0.21), τ = −x:

| check | what | largest difference |
|---|---|---|
| 1 | Lemma P423 (a) at three z, two of them with \|z\| > 1 | 10⁻²⁹ |
| 2 | Lemma P423 (b) at three (X, Y), lμ̂ from its definition | 8·10⁻³¹ |
| 3 | Lemma P423 (c), i = 1, …, 6 | 10⁻³⁰ |
| 4 | Theorem 348 at three (X, Y) | 8·10⁻³¹ |
| 5 | Theorem 343 and (ST), the two sides of Corollary 165 | 7·10⁻³¹ |
| 6 | Remark 1: the limit of Definition 1.1; differences at k = 10, 20, 40 | 3·10⁻⁸, 4·10⁻¹⁵, 9·10⁻²⁹ at \|Q\| = 0.21 |
| 7 | Remark 1: the finite form for k = 2, 3, 4, and its limit against Lemma P423 (b) | 10⁻³⁰ |

## 5. Open

1. *[Done 30 Dec 2026, Claude Opus 5.5: independent check note at the top; no error.]* Not read by a second model. Places to look at first: the two interchanges of summation (Lemma P423 (b): the bound δ; Theorem 348: the splitting), and the index shift in the proof of (b).
2. *[Answered 30 Dec 2026: a misprint in the printed statement, Remark 2.]* L29: the sign in the transcription of (1.33).
3. Remark 1 is not a proof that Theorem 348 is the limit of (3.17); it shows the limit of Definition 1.1 and of (1.33). Not needed for anything here.
4. v295 §5 item 4 (rewriting Theorem 12.1 of Part III with the little μ-function) is still not done.
