# Mock theta search: addendum v238 (universal mock theta function g₃: proof and erratum of Jang–Löbrich Conjecture 2.8, four-way rational unification with Schneider's formula, and unified radial limits closing the 3 | k′ case)

Session of 18 Dec 2026 (Antigravity / Gemini Neon with Mario Klingemann). After `addendum-v237.md`. Task: the literature challenge noted in `docs/open-questions.md` on 18 Dec 2026 — Conjecture 2.8 of M.-J. Jang and S. Löbrich, *Radial limits of the universal mock theta function g₃*, arXiv:1504.05365v3 (2015; published Proc. Amer. Math. Soc. 145 (2017), 925–935; we read the arXiv v3 PDF in full and have not seen the journal version), p. 5: *"We challenge the interested reader to find a proof for this identity."*

**Independent check** (Claude Opus, 18 Dec 2026, `psi_star/v238/check_v238.py`, output in `run_log_check_v238.txt`; 11 checks, all passed; separate code throughout, nothing from `g3_radial_limits.py`, no sympy; theta functions by their series, g₃ and the Appell–Lerch sum by my own sums). All arguments were read line by line; no gap. By hand: **Lemma P317** (a), (b) (the iteration and the exponent identity −(3j + 1)j/2 + (3j − 2) = −(3i + 1)i/2 − 1), (c); **Lemma P318** (a) (the case m = 1 and the step), (b) (the telescoping); **Theorem 250** steps 1, 2, 4 ((q/x; q)_{m−1}(x; q)_{m+1} = −xΔ_m(x), the coprimality of 1 + x^m and 1 − x^m + x^{2m}); **Corollary 102** (a) (the ratios −q^{2k}, −q^k for both parities of k, 1 + q^k = −q^{2k}), (c); **Lemma P319** (a) (the substitution z = XQ_h, (4.2) in both parities, |1 − w_n| ≥ (2^{k′} − 1)^{−1}, the three theta exponents adding to (1/6 − ‖α‖)/2) and (b) (P_s(0) = 1 − 2cY + Y², the two ranges of s); **Theorem 251**, **Corollary 103** from these and Theorem 2.5 of Jang–Löbrich. Numerically: **Lemma P318** (a), (b) at 30 random (x, q) with m ≤ 10 (v238: symbolically for m ≤ 6), ≤ 4·10⁻⁴⁰; **Lemma P317** (b), (c), **Theorem 250** (all four functions equal) and the divisibility (1 + x^m) | N_m at all 72 primitive q of order ≤ 15 with random x (v238: m ≤ 12), ≤ 8·10⁻³⁸; **Corollary 102** (a) at random x for k ≤ 6, (b) (3.2) at every x^{3k} = 1 for k ≤ 6 and (3.3) for all m ≤ 12, (c) the printed left side −1 − ζ₆ against −1 at k = 2, q = x = ζ₆, and the printed form failing for each k = 2, …, 6 (largest miss 5.2); **Lemma P319** (a), (4.3) at two generic (X, Q) for both signs, ≤ 5·10⁻³⁹, and the printed (q)∞ of Lemma 3.6 of Jang–Löbrich failing (miss 3.7), which confirms errata item 14 independently; **Theorem 251** at three cases not used in v238, all in the new regime 3 | k′, 0 < ‖α‖ < 1/6 (α exact): (a, b, A, B, h/k) = (1, 5, 1, 3, 1/9) with k′ = 3, ε = +1; (2, 5, 5, 2, 11/12) with k′ = 6, ε = +1; (1, 5, 5, 3, 8/9) with k′ = 3, ε = −1: |g₃ − M^ε − G_{k′}(X₀; Q₀)| halves with each halving of t (0.087, 0.047, 0.025; 0.41, 0.24, 0.13; 0.10, 0.054, 0.028 at k′²Bt = 0.08, 0.04, 0.02), so the limit is G_{k′}(X₀; Q₀) with an error O(t); and the point that the reading note asks to test first (Remark 2): in the third case, with the other sign +1, the difference grows (2.5·10⁴, 5.8·10⁷, 2.2·10¹⁴), so the choice ε = (−1)^{hB′−1} is needed, and with it the "naive formula" is the limit, as v238 says against Remark 2.7 of Jang–Löbrich. My slips: in the first runs Theorem 251 seemed to fail at the smallest t; the causes were mine — a stopping rule for g₃ that ended at the first small term, an inexact α (a case with α = 0 slipped in through rounding) and too few digits for j(X, Q), which is about 10⁻⁸⁰ there; with a stopping rule from the Gaussian decay, exact α and 260 digits all cases converge. The first pass criterion (distance below 10⁻³ at k′²Bt = 0.02) was too strict for an O(t) rate and was replaced by the halving test.

**Further check** (Claude Opus, 18 Dec 2026, a second session, written without seeing the check above; `psi_star/v238/check_v238b.py`, output in `run_log_check_v238b.txt`; 39 checks, all passed; own code; the arXiv v3 PDF fetched again and read in our own text extraction, which confirms both misprints of errata item 14). **Exact algebra** (own Laurent polynomials with rational coefficients, reduced modulo Φ_m(q)): Lemma P318 (a), (b) as identities in ℚ(x, q) for m ≤ 10; Lemma P317 (a), (b), (c), Theorem 250 (all four functions, by cross-multiplication) and (1 + x^m) | N_m in ℚ(ζ_m)[x, 1/x] for m ≤ 12; Corollary 102 (a) for k ≤ 4. Numerically: Theorem 250 at every primitive root of order ≤ 18; (3.2) for k ≤ 8 and (3.3) for m ≤ 18 at every x = q^r. **Theorem 251** at seven more cusps, among them the cases the check above did not cover: 3 ∤ k′ (k′ = 5 with hB′ even, k′ = 2), α = 0 (Theorem 2.2 of Jang–Löbrich) and α = 1/3 (their Theorem 2.5, M = 0), besides 3 | k′ with k′ = 6 and k′ = 3, hB′ odd and even. In each, the extrapolation of g₃ − M^ε to t = 0 approaches G_{k′}(X₀; Q₀); the Appell–Lerch part is below the rate (4.5); the tail part alone has error c·k′²Bt with c between 0.5 and 2.9 (to k′²Bt = 1/2560). At odd k′ with hB′ even, the other sign of ε gives no limit (growth to 10⁵ at k′²Bt = 0.05, for k′ = 3 and 5), as above. **New: a third misprint in Jang–Löbrich.** Kang's identity (1), as they quote it with their j(x, q) = (x, q/x, q; q)∞, has the factor 3i where 3 is right. At three generic points g₃(x, q) + g₃(ζ₃x, q) + g₃(ζ₃²x, q) = 3(q³; q³)∞³/((q)∞ j(x³, q³)) holds to 4·10⁻⁴⁰, and the form with 3i misses by more than 2. Theorem 2.6, as printed, subtracts the form with 3i, so g₃ minus that form has no radial limit: at both of our cusps with 3 ∤ k′ it grows like the Appell–Lerch term, to 10⁵ at k′²Bt = 0.05. With 3, g₃ minus the form has the limit G_{k′}(X₀; Q₀), so the limit values of Theorem 2.6 and Remark 3 here are not affected. Kang's paper was not seen, so the i may come from the normalisation there. Added to errata item 14; it was found after the authors had been written to.

**Read for soundness** (Claude Fable 5.2, 18 Dec 2026; the arguments were read, the script was not rerun and no second code was written): no gap found. The print: the page of arXiv:1504.05365v3 with Conjecture 2.8 was looked at again as an image; it has q(1 + x^{3k}q^k), without the exponent j, and Lemma 3.6 has (q)∞ where (7) has (q)∞². By hand: Lemma P317 (a), (b); Lemma P318 (a) (the case m = 1 and the step) and (b); in Theorem 250 the step F^{tail} = G (with (q/x; q)_{m−1}(x; q)_{m+1} = −xΔ); Corollary 102 (a) (the ratios −q^{2k}, −q^k and the factor 1 + x^{3k}) and (c), where at k = 2, q = x = ζ₆ the printed left side is −1 − ζ₆, the right side −1, and the corrected left side −1; in Lemma P319 the passage from Lemma 3.6 to (4.3) with z = XQ_h, (4.2), the lower bound for |1 − w_n|, the exponents of the three theta factors and their sum (1/6 − ‖α‖)/2, and the domination of the blocks (P_s(0) = 1 − 2cY + Y², the two ranges of s). Step 3 of Theorem 250 (the reversal) was read, not redone. Three points for the reader. (1) Question 1.2 was not open as a question: by the introduction of Jang and Löbrich a positive answer follows from Bringmann and Rolen's work on g₂ through a relation between g₃ and g₂; what they left open is a direct answer with explicit forms and limits for 3 | k′ in the divergent range, and that is what Theorem 251 gives. (2) Their Remark 2.7 says that the naive formula does not seem to be true in general; Theorem 251 with Theorem 250 says that it is the radial limit at every cusp with ‖α‖ ≠ 1/6 once the right form is subtracted, and by the uniqueness theorem of Choi, Lim and Rhoades no other value is possible. Remark 2 here gives a likely reason (the sign of the square root for odd k′ and even hB′), but this disagreement with a printed remark is the point the independent check should test first. (3) Literature: two web searches on 18 Dec 2026 found no proof of Conjecture 2.8; Folsom and Metacarpa, *Quantum q-series and mock theta functions* (Res. Math. Sci. 11 (2024) 41), which treats truncated universal mock theta functions at roots of unity and cites Jang–Löbrich, was looked at through a summarising page reader and does not mention the conjecture or the case 3 | k′; the journal version of Jang–Löbrich was not seen, so the misprint may be corrected there. All five computational checks below were run in `psi_star/v238/g3_radial_limits.py` (output in `psi_star/v238/run_log.txt`, 30.9 s, all passed).

Labels: **proved** (a complete argument is written here), **classical**, **verified**.

Notation. For $|q| < 1$ and $x \in \mathbb{C} \setminus \{0\}$, the odd-order universal mock theta function of Gordon–McIntosh is

    g₃(x, q) := Σ_{n ≥ 1} q^{n(n−1)} / (x, q/x; q)_n,

with $(a; q)_n = \prod_{j=0}^{n-1}(1 - a q^j)$, $(a_1, \dots, a_r; q)_n = \prod_{i=1}^r (a_i; q)_n$, and Jacobi triple product $j(x, q) := (x, q/x, q; q)_\infty$. We write $\zeta_m^h := e^{2\pi i h / m}$ and $\{u\} := u - \lfloor u \rfloor \in [0, 1)$, $\|u\| := \min(\{u\}, 1 - \{u\}) \in [0, \frac{1}{2}]$.

For any integer $m \ge 1$ and any primitive $m$-th root of unity $q$, define $\Delta_m(x) := (1 - x^m)(1 - x^{-m}) = 2 - x^m - x^{-m}$ (so $1 - \Delta_m(x) = x^m + x^{-m} - 1 = x^{-m}(1 - x^m + x^{2m})$) and the four rational functions in $\mathbb{Q}(q)(x)$:

    G_m(x; q)      := (1 + x^{3m})^{−1} · Σ_{j=1}^{m} (−1)^j x^{3j−2} q^{−(3j+1)j/2} (q^j + x),
    F_m^{tail}(x; q) := −x^{−1} + x^{−2} (1 − Δ_m(x))^{−1} · Σ_{j=1}^{m} (q/x; q)_{j−1} (x; q)_j q^j,
    F_m^{fwd}(x; q)  := (1 − Δ_m(x)^{−1})^{−1} · Σ_{j=1}^{m} q^{j(j−1)} / (x, q/x; q)_j,
    F_m^{Sch}(x; q)  := (1 − x^m − x^{−m})^{−1} · Σ_{n=0}^{m−1} q^n (x; q)_n (q/x; q)_n.

Here $F_m^{fwd}$ is the block-resummed formula of Jang–Löbrich Theorem 2.5 (arXiv:1504.05365v3, p. 4), $F_m^{tail}$ at $x^m = 1$ (where $\Delta_m(x) = 0$) is the right-hand side of their Theorem 2.2 and Conjecture 2.8, and $F_m^{Sch}$ is the finite formula of R. Schneider, *Jacobi's triple product, mock theta functions, unimodal sequences and the q-bracket*, arXiv:1608.07842v5 (2017), Theorem 6.

---

## 0. Summary

1. **Four-way rational unification (Lemmas P317–P318, Theorem 250; proved; §§1–2).** For every integer $m \ge 1$ and every primitive $m$-th root of unity $q$, the four rational functions are identically equal in $\mathbb{Q}(q)(x)$:

       G_m(x; q) = F_m^{tail}(x; q) = F_m^{fwd}(x; q) = F_m^{Sch}(x; q),

   and are uniquely characterized in $\mathbb{Q}(q)(x)$ by the cyclic shift equation $f(xq) + x^3 f(x) + x^2 + x = 0$. The factor $1 + x^m$ divides the numerator of $G_m(x; q)$ for every $m \ge 1$, so the only poles of $G_m(x; q)$ in $\mathbb{C}^\times$ lie where $1 - x^m + x^{2m} = 0$ ($x^m$ a primitive sixth root of unity). Moreover $G_m(x; q) + G_m(\zeta_3 x; q) + G_m(\zeta_3^2 x; q) \equiv 0$, so Jang–Löbrich's Theorem 2.6 ($3 \nmid m$) also equals $G_m(x; q)$. All proofs are purely algebraic (two finite telescoping identities and $q$-Pochhammer reversal).

2. **Resolution and erratum of Jang–Löbrich Conjecture 2.8 (Corollary 102; proved; §3).**
   - **Misprint in arXiv:1504.05365v3 (p. 5).** Conjecture 2.8 prints $q(1 + x^{3k} q^k)$ inside the sum $\sum_{j=1}^k$, missing the exponent $j$ on $q$. As printed, the identity holds at $k = 1$ (where $j = 1$) and **fails** for every $k \ge 2$: at $k = 2$, $q = x = \zeta_6$, the right-hand side is $-1$ while the printed left-hand side is $-1 - \zeta_6 = -\frac{3}{2} - \frac{\sqrt{3}}{2} i$ (difference $-\zeta_6$, modulus $1$). Recorded as item 14 of `docs/errata.md` (together with a separate local misprint $(q)_\infty$ for $(q)_\infty^2$ in Lemma 3.6, p. 8, which eq. (7) right below it already writes correctly).
   - **Proof of the corrected identity.** With $q^j(1 + x^{3k} q^k)$ restored, the left-hand side of Conjecture 2.8 equals $G_{3k}(x; q)$ identically in $\mathbb{Q}(q)(x)$ (by cancelling $1 + x^{3k}$ from numerator and denominator of $G_{3k}$). Evaluating $G_{3k}(x; q) = F_{3k}^{tail}(x; q)$ at any $x$ with $(x, q/x; q)_\infty = 0$ (equivalently $x^{3k} = 1$, so $\Delta_{3k}(x) = 0$ and $1 - x^{3k} + x^{6k} = 1$) proves the corrected Conjecture 2.8 for all $k \ge 1$ and all primitive $3k$-th roots of unity $q$ — and indeed for all $m \ge 1$ without the $3 \mid m$ restriction via $G_m = F_m^{tail}$.

3. **Unified radial limits for $g_3$ closing Jang–Löbrich's open $3 \mid k'$ case (Lemma P319, Theorem 251, Corollary 103; proved; §4).** Jang–Löbrich's Theorem 2.6 leaves open the regime $3 \mid k'$ with $\alpha := \{k'(\frac{a}{b} + \frac{Ah}{k})\} \in (0, \frac{1}{6}) \cup (\frac{5}{6}, 1)$ (Remark 2.7 and §4.4 of arXiv:1504.05365v3). We show that Jang–Löbrich's own eq. (7) — with the choice of square-root sign $\varepsilon = (-1)^{hB'-1} \in \{+1, -1\}$ so that $(\varepsilon q^{B/2})^{k'} \to -1$ — already resolves **all** $\|\alpha\| < \frac{1}{6}$ uniformly, with no restriction on $3 \mid k'$ and no separation between $\alpha = 0$ and $\alpha \neq 0$:

       lim_{t → 0⁺} (g₃(ζ_b^a q^A, q^B) − M_{a,b,A,B}^{ε}(q)) = G_{k′}(X₀; Q₀),

   where $M_{a,b,A,B}^{\pm}(q)$ are two fixed weight-$\frac{1}{2}$ weakly holomorphic modular forms independent of $h, k$, the Appell–Lerch remainder decays exponentially as $O(\exp(-\frac{2\pi^2}{(k')^2 B t}(\frac{1}{6} - \|\alpha\|)))$, and the tail sum converges by dominated convergence. Combined with Jang–Löbrich Theorem 2.5 ($\alpha \in (\frac{1}{6}, \frac{5}{6})$, $M = 0$), this answers Rhoades' Question 1.2 directly (that it has a positive answer follows, by the introduction of Jang–Löbrich, from Bringmann–Rolen's work on $g_2$; open was a direct answer with explicit forms and limits) for all $\alpha \notin \{\frac{1}{6}, \frac{5}{6}\}$ using at most **three** fixed modular forms $\{0, M_{a,b,A,B}^+, M_{a,b,A,B}^-\}$, with the single universal radial limit $G_{k'}(X_0; Q_0)$ (the corrected "naive formula" of Remark 2.7 when $3 \mid k'$).

---

## 1. Cyclic shift equation and uniqueness (Lemma P317)

**Lemma P317 (proved).** *Let $m \ge 1$ be an integer and $q$ be a primitive $m$-th root of unity.*
*(a) For every $m \ge 1$, $(-1)^m q^{-3m(m+1)/2} = -1$.*
*(b) The rational function $G_m(x; q) \in \mathbb{Q}(q)(x)$ is the unique solution in $\mathbb{Q}(q)(x)$ of the cyclic shift equation*

    f(xq) + x³ f(x) + x² + x = 0.                                         (1.1)

*(c) In $\mathbb{Q}(q, \zeta_3)(x)$, $G_m(x; q) + G_m(\zeta_3 x; q) + G_m(\zeta_3^2 x; q) = 0$.*

*Proof.*
(a) If $m$ is odd, then $(-1)^m = -1$ and $2 \mid (m+1)$, so $q^{-3m(m+1)/2} = (q^m)^{-3(m+1)/2} = 1$, giving product $-1$. If $m$ is even, then $(-1)^m = +1$, $2 \nmid (m+1)$, and since $q$ is a *primitive* $m$-th root of unity we have $q^{m/2} = -1$, so $q^{-3m(m+1)/2} = (q^{m/2})^{-3(m+1)} = (-1)^{-3(m+1)} = -1$, again giving product $-1$.

(b) *Uniqueness.* Suppose $f \in \mathbb{Q}(q)(x)$ satisfies (1.1). Replacing $x$ by $x q^{-1}$ gives

    f(x) = −(x² q^{−2} + x q^{−1}) − (x q^{−1})³ f(x q^{−1}).

Iterating this $m$ times and noting $\sum_{r=1}^{j-1} 3r = 3j(j-1)/2$, the $j$-th inhomogeneous term ($1 \le j \le m$) is

    (−1)^j x^{3(j−1)} q^{−3j(j−1)/2} (x² q^{−2j} + x q^{−j}) = (−1)^j x^{3j−2} q^{−(3j+1)j/2} (x + q^j),

and the remainder after $m$ steps is $(-1)^m x^{3m} q^{-3m(m+1)/2} f(x q^{-m}) = -x^{3m} f(x)$ by (a) and $q^m = 1$. Moving $-x^{3m} f(x)$ to the left yields $(1 + x^{3m}) f(x) = N_m(x; q) := \sum_{j=1}^m (-1)^j x^{3j-2} q^{-(3j+1)j/2}(q^j + x)$. Since $1 + x^{3m} \neq 0$ in $\mathbb{Q}(q)[x]$, $f(x) = G_m(x; q)$ is unique.

*Existence.* Substituting $x \mapsto xq$ in $N_m(x; q)$ and reindexing $i = j - 1$ ($0 \le i \le m - 1$), we observe that for $j = i + 1$,

    −(3j+1)j/2 + (3j − 2) = −(3i² + 7i + 4)/2 + 3i + 1 = −(3i+1)i/2 − 1,

while $q^j + xq = q(q^i + x)$. The factors $q^{-1}$ and $q$ cancel, giving

    N_m(xq; q) = Σ_{i=0}^{m−1} (−1)^{i+1} x^{3i+1} q^{−(3i+1)i/2} (q^i + x).

Adding $x^3 N_m(x; q) = \sum_{i=1}^m (-1)^i x^{3i+1} q^{-(3i+1)i/2}(q^i + x)$, every term $1 \le i \le m - 1$ cancels identically, leaving only $i = 0$ from $N_m(xq; q)$ and $i = m$ from $x^3 N_m(x; q)$:

    N_m(xq; q) + x³ N_m(x; q) = −x(1 + x) + (−1)^m x^{3m+1} q^{−(3m+1)m/2} (q^m + x).

Since $-(3m+1)m/2 = m - 3m(m+1)/2$, part (a) and $q^m = 1$ give $(-1)^m q^{-(3m+1)m/2} = -1$. Thus $N_m(xq; q) + x^3 N_m(x; q) = -(1 + x^{3m})(x^2 + x)$. Dividing by $1 + x^{3m}$ (which is invariant under $x \mapsto xq$) proves (1.1) for $G_m$.

(c) Every monomial $x^{3j-2}$ or $x^{3j-1}$ in $N_m(x; q)$ has degree $\equiv 1$ or $2 \pmod 3$, so its average over $\{x, \zeta_3 x, \zeta_3^2 x\}$ vanishes, while the denominator $1 + x^{3m}$ is invariant under $x \mapsto \zeta_3 x$. $\square$

---

## 2. Two exact telescoping identities and the four-way unification (Lemma P318, Theorem 250)

**Lemma P318 (proved).** *For every integer $m \ge 1$ and indeterminates $x, q$, set $S_m(x, q) := \sum_{j=1}^m (q/x; q)_{j-1} (x; q)_j q^j$ and $T_m(x, q) := \sum_{n=0}^{m-1} q^n (x; q)_n (q/x; q)_n$. Then in $\mathbb{Q}(x, q)$:*

*(a)*  $S_m(xq, q) + x^3 q^2 S_m(x, q) + x^3 q^2 - xq = q(1 - x^2 q)(q/x; q)_{m-1}(x; q)_{m+1}.$

*(b)*  $S_m(x, q) + x^2 T_m(x, q) = x\bigl(1 - (x; q)_m (q/x; q)_m\bigr).$

*Proof.*
(a) Induct on $m \ge 1$. Let $A_m$ and $B_m$ denote the left- and right-hand sides. For $m = 1$:

    A₁ = (1 − xq)q + x³q³(1 − x) + x³q² − xq = q(1 − x − xq + x³q + x³q² − x⁴q²) = q(1 − x²q)(1 − x)(1 − xq) = B₁.

For $m \ge 2$, use $(1/x; q)_{m-1} = (1 - x^{-1})(q/x; q)_{m-2}$, $(xq; q)_m = (x; q)_{m+1}/(1 - x)$, and $(1 - x^{-1})/(1 - x) = -x^{-1}$ to obtain

    A_m − A_{m−1} = (1/x; q)_{m−1}(xq; q)_m q^m + x³q²(q/x; q)_{m−1}(x; q)_m q^m
                  = q^m (q/x; q)_{m−2}(x; q)_m [ −x^{−1}(1 − xq^m) + x³q²(1 − q^{m−1}/x) ]
                  = q^m (q/x; q)_{m−2}(x; q)_m [ −x^{−1} + q^m + x³q² − x²q^{m+1} ].

On the other hand,

    B_m − B_{m−1} = q(1 − x²q)(q/x; q)_{m−2}(x; q)_m [ (1 − q^{m−1}/x)(1 − xq^m) − 1 ]
                  = q^m (q/x; q)_{m−2}(x; q)_m (1 − x²q)(−x^{−1} − xq + q^m)
                  = q^m (q/x; q)_{m−2}(x; q)_m [ −x^{−1} + q^m + x³q² − x²q^{m+1} ],

since the $\pm xq$ terms cancel identically. Hence $A_m = B_m$ for all $m \ge 1$.

(b) Reindexing $j = n + 1$ ($0 \le n \le m - 1$) in $S_m(x, q)$ and writing $(x; q)_{n+1} = (x; q)_n (1 - x q^n)$:

    S_m(x, q) + x² T_m(x, q) = Σ_{n=0}^{m−1} (x; q)_n (q/x; q)_n [ q^{n+1}(1 − xq^n) + x²q^n ]
                             = x · Σ_{n=0}^{m−1} (x; q)_n (q/x; q)_n [ x^{−1}q^{n+1} − q^{2n+1} + xq^n ]
                             = x · Σ_{n=0}^{m−1} (x; q)_n (q/x; q)_n [ 1 − (1 − xq^n)(1 − x^{−1}q^{n+1}) ]
                             = x · Σ_{n=0}^{m−1} [ (x; q)_n (q/x; q)_n − (x; q)_{n+1} (q/x; q)_{n+1} ]
                             = x (1 − (x; q)_m (q/x; q)_m).  □

**Theorem 250 (proved).** *For every integer $m \ge 1$ and every primitive $m$-th root of unity $q$, the four rational functions are identically equal in $\mathbb{Q}(q)(x)$:*

    G_m(x; q) = F_m^{tail}(x; q) = F_m^{Sch}(x; q) = F_m^{fwd}(x; q).      (2.1)

*In particular, $(1 + x^m)$ divides $N_m(x; q) = \sum_{j=1}^m (-1)^j x^{3j-2} q^{-(3j+1)j/2}(q^j + x)$ in $\mathbb{Q}(q)[x]$ for every $m \ge 1$, so the only poles of $G_m(x; q)$ in $\mathbb{C}^\times$ are the points where $1 - x^m + x^{2m} = 0$ ($x^m$ a primitive sixth root of unity).*

*Proof.*
1. **$F_m^{tail} = G_m$.** Since $q$ is a primitive $m$-th root of unity, $(a; q)_m = 1 - a^m$, so $(x; q)_m(q/x; q)_m = (1 - x^m)(1 - x^{-m}) = \Delta_m(x)$, which is invariant under $x \mapsto xq$. Moreover,

       (q/x; q)_{m−1}(x; q)_{m+1} = (q/x; q)_m (x; q)_m · (1 − xq^m)/(1 − q^m/x) = Δ_m(x) · (1 − x)/(1 − x^{−1}) = −x · Δ_m(x).

   Hence, multiplying $F_m^{tail}(xq) + x^3 F_m^{tail}(x) + x^2 + x$ by $x^2 q^2 (1 - \Delta_m(x))$ and applying Lemma P318 (a):

       x²q²(1 − Δ_m(x))(F_m^{tail}(xq) + x³F_m^{tail}(x) + x² + x)
         = (1 − Δ_m(x))(x³q² − xq) + S_m(xq, q) + x³q² S_m(x, q)
         = −Δ_m(x) xq(x²q − 1) + q(1 − x²q)(−x · Δ_m(x)) = 0.

   Thus $F_m^{tail}(x; q)$ satisfies (1.1), so $F_m^{tail} = G_m$ by Lemma P317 (b).

2. **$F_m^{tail} = F_m^{Sch}$.** Dividing Lemma P318 (b) by $x^2(1 - \Delta_m(x))$ (using $(x; q)_m(q/x; q)_m = \Delta_m(x)$ and $1 - x^m - x^{-m} = -(1 - \Delta_m(x))$) gives

       −x^{−1} + x^{−2}(1 − Δ_m(x))^{−1} S_m(x, q) = −(1 − Δ_m(x))^{−1} T_m(x, q) = F_m^{Sch}(x; q).

3. **$F_m^{fwd} = F_m^{Sch}$** (the reversal argument of Schneider, arXiv:1608.07842v5, (18) and (35)–(37), valid for any primitive $m$-th root of unity $q$). For each $0 \le i \le n - 1$,

       (1 − xq^i)(1 − x^{−1}q^{i+1}) = (−xq^i)(1 − x^{−1}q^{−i})(−x^{−1}q^{i+1})(1 − xq^{−i−1}) = q^{2i+1}(1 − x^{−1}q^{−i})(1 − xq^{−i−1}).

   Taking the product over $0 \le i \le n - 1$ gives $(x; q)_n(q/x; q)_n = q^{n^2}(x^{-1}; q^{-1})_n(xq^{-1}; q^{-1})_n$, so $q^{n(n-1)}/((x; q)_n(q/x; q)_n) = q^{-n}/((x^{-1}; q^{-1})_n(xq^{-1}; q^{-1})_n)$. Since $q^m = 1$, for every $1 \le r \le m$ and indeterminate $a$,

       (a; q^{−1})_r = (1 − a) · Π_{i=1}^{r−1} (1 − a q^{m−i}) = (1 − a)(a; q)_m / (a; q)_{m−r+1} = (1 − a)(1 − a^m)/(a; q)_{m−r+1}.

   Setting $r = m - n$ ($0 \le n \le m - 1$) with $a = x^{-1}$ and $a = x q^{-1}$, noting $(x^{-1}; q)_{n+1} = (1 - x^{-1})(q/x; q)_n$ and $(xq^{-1}; q)_{n+1} = (1 - xq^{-1})(x; q)_n$, the factors $(1 - x^{-1})(1 - xq^{-1})$ cancel and we obtain

       q^{−(m−n)} / ((x^{−1}; q^{−1})_{m−n}(xq^{−1}; q^{−1})_{m−n}) = q^n (q/x; q)_n (x; q)_n / Δ_m(x).

   Summing over $n = 0, \dots, m - 1$ and multiplying by $(1 - \Delta_m(x)^{-1})^{-1} = -\Delta_m(x)/(1 - \Delta_m(x)) = \Delta_m(x)/(1 - x^m - x^{-m})$ gives $F_m^{fwd}(x; q) = F_m^{Sch}(x; q)$.

4. **Denominator.** Since $F_m^{Sch}(x; q) = -x^m(1 - x^m + x^{2m})^{-1} T_m(x, q)$ has no pole at the roots of $1 + x^m = 0$ (as $\gcd(1 + x^m, 1 - x^m + x^{2m}) = 1$ in $\mathbb{Q}[x]$), the identity $N_m(x; q)/(1 + x^{3m}) = F_m^{Sch}(x; q)$ with $1 + x^{3m} = (1 + x^m)(1 - x^m + x^{2m})$ implies $(1 + x^m) \mid N_m(x; q)$ in $\mathbb{Q}(q)[x]$. $\square$

*Checks 1 and 2* (`psi_star/v238/g3_radial_limits.py`): Lemma P318 (a), (b) verified symbolically to exact zero in `sympy` for $m = 1, \dots, 6$; Theorem 250, Lemma P317 (b), and Lemma P317 (c) verified to $\le 3.1 \times 10^{-58}$ across all $m = 1, \dots, 12$, all primitive $m$-th roots of unity $q$, and three complex values of $x$.

---

## 3. Resolution and erratum of Jang–Löbrich Conjecture 2.8 (Corollary 102)

**Corollary 102 (proved).** *Let $k \ge 1$ be an integer and $q$ be a primitive $3k$-th root of unity.*

*(a) (Exact $3k$-reduction.) Identically in $\mathbb{Q}(q)(x)$,*

    G_{3k}(x; q) = (1 − x^{3k} + x^{6k})^{−1} · Σ_{j=1}^{k} (−1)^j x^{3j−2} q^{−(3j+1)j/2} ( q^j (1 + x^{3k} q^k) + x (1 + x^{3k} q^{2k}) ).    (3.1)

*(b) (Proof of the corrected Conjecture 2.8 of Jang–Löbrich.) For every $x \in \mathbb{C}^\times$ with $(x, q/x; q)_\infty = 0$ (equivalently $x^{3k} = 1$, which automatically implies $x^{3k}$ is not a primitive sixth root of unity),*

    (1 − x^{3k} + x^{6k})^{−1} · Σ_{j=1}^{k} (−1)^j x^{3j−2} q^{−(3j+1)j/2} ( q^j (1 + x^{3k} q^k) + x (1 + x^{3k} q^{2k}) )
      = −x^{−1} + x^{−2} · Σ_{j=1}^{3k} (q/x; q)_{j−1} (x; q)_j q^j.                                                                          (3.2)

*More generally, for every integer $m \ge 1$ (without requiring $3 \mid m$), every primitive $m$-th root of unity $q$, and every $x$ with $x^m = 1$,*

    (1/2) · Σ_{j=1}^{m} (−1)^j x^{3j−2} q^{−(3j+1)j/2} (q^j + x) = −x^{−1} + x^{−2} · Σ_{j=1}^{m} (q/x; q)_{j−1} (x; q)_j q^j.               (3.3)

*(c) (Disproof of the misprinted version in arXiv:1504.05365v3, p. 5.) If $q^j$ inside the parenthesis of (3.2) is replaced by $q$ (as printed in Conjecture 2.8 of arXiv:1504.05365v3), the equality holds for $k = 1$ (where $j = 1$) and fails for $k = 2$: at $q = \zeta_6$, $x = \zeta_6$, the right-hand side of (3.2) is $-1$ whereas the printed left-hand side is $-1 - \zeta_6 = -\frac{3}{2} - \frac{\sqrt{3}}{2} i \neq -1$.*

*Proof.*
(a) Split the $3k$-term numerator $N_{3k}(x; q) = \sum_{j=1}^{3k} (a_j x^{3j-2} + b_j x^{3j-1})$ into three blocks $j, j + k, j + 2k$ ($1 \le j \le k$), where $a_j := (-1)^j q^{-j(3j-1)/2}$ and $b_j := (-1)^j q^{-j(3j+1)/2}$. Since $q^{3k} = 1$, we have $q^{-3jk} = 1$, and therefore

    a_{j+k} / a_j = (−1)^k q^{−k(3k−1)/2} = (−1)^k q^{2k − 3k(k+1)/2},
    b_{j+k} / b_j = (−1)^k q^{−k(3k+1)/2} = (−1)^k q^{k − 3k(k+1)/2}.

To evaluate the sign $(-1)^k q^{-3k(k+1)/2}$ for a primitive $3k$-th root of unity $q$:
- If $k$ is odd, $(-1)^k = -1$ and $2 \mid (k+1)$, so $q^{-3k(k+1)/2} = (q^{3k})^{-(k+1)/2} = 1$; product $= -1$.
- If $k$ is even, $(-1)^k = +1$ and $2 \nmid (k+1)$, while $q^{3k/2} = -1$ (as $q$ is primitive of order $3k$), so $q^{-3k(k+1)/2} = (q^{3k/2})^{-(k+1)} = (-1)^{-(k+1)} = -1$; product $= -1$.

Hence for every $k \ge 1$ and every $j$, $a_{j+k}/a_j = -q^{2k}$ and $b_{j+k}/b_j = -q^k$, independent of $j$. Applying each ratio twice gives $a_{j+2k}/a_j = q^{4k} = q^k$ and $b_{j+2k}/b_j = q^{2k}$. Because $q^k$ is a primitive cube root of unity, $1 + q^k + q^{2k} = 0$, so $1 + q^k = -q^{2k}$ and $1 + q^{2k} = -q^k$. Therefore

    a_j x^{3j−2} + a_{j+k} x^{3j−2+3k} + a_{j+2k} x^{3j−2+6k} = a_j x^{3j−2} (1 − q^{2k} x^{3k} + q^k x^{6k}) = a_j x^{3j−2} (1 + x^{3k})(1 + x^{3k} q^k),
    b_j x^{3j−1} + b_{j+k} x^{3j−1+3k} + b_{j+2k} x^{3j−1+6k} = b_j x^{3j−1} (1 − q^k x^{3k} + q^{2k} x^{6k}) = b_j x^{3j−1} (1 + x^{3k})(1 + x^{3k} q^{2k}).

Summing over $j = 1, \dots, k$ and dividing by $1 + x^{9k} = (1 + x^{3k})(1 - x^{3k} + x^{6k})$ cancels $(1 + x^{3k})$ and yields (3.1).

(b) For a primitive $m$-th root of unity $q$, the product $(x, q/x; q)_\infty$ vanishes (i.e. some factor $1 - x q^r$ or $1 - q^{r+1}/x$ vanishes) if and only if $x = q^s$ for some $s \in \mathbb{Z}$, equivalently $x^m = 1$. Then $\Delta_m(x) = 0$, $1 + x^{3m} = 2$, and $1 - x^{3k} + x^{6k} = 1$ (when $m = 3k$). Evaluating Theorem 250 ($G_m = F_m^{tail}$) at $x^m = 1$ gives (3.3), and combining with (3.1) for $m = 3k$ gives (3.2).

(c) At $k = 2$, $q = \zeta_6$, $x = q$: $q/x = 1$, so $(q/x; q)_{j-1} = 0$ for $j \ge 2$ and the right-hand side is $-q^{-1} + q^{-2}(1 - q)q = -1$. On the printed left-hand side, $x^6 = 1$, $1 - x^6 + x^{12} = 1$, $q^2 + q^4 = -1$, so $q(1 + q^2) + q(1 + q^4) = q(2 - 1) = q$. The sum $\sum_{j=1}^2 (-1)^j q^{3j-2-(3j+1)j/2} = -q^{-1} + q^{-3} = -q^{-1} - 1$ (since $q^3 = -1$). Multiplying by $q$ yields $-1 - q = -1 - \zeta_6 \neq -1$. $\square$

*Remark 1 (Why Conjecture 2.8 retained $x^{3k}$ and excluded primitive sixth roots of unity).* Equation (3.1) holds for *arbitrary* $x \in \mathbb{C}^\times$ (not just $x^{3k} = 1$): it is the exact "naive formula" of Jang–Löbrich Remark 2.7 for $3 \mid k'$, whose denominator $1 - x^{3k} + x^{6k}$ vanishes precisely when $x^{3k}$ is a primitive sixth root of unity. In the overlap case $x^{3k} = 1$ of Conjecture 2.8, $1 - x^{3k} + x^{6k} = 1$ automatically; the printed $q$ for $q^j$ is a transcription misprint in arXiv:1504.05365v3 (and *Check 3* confirms that the printed formula fails at $x = q = \zeta_{3k}$ for every $k = 2, \dots, 8$, with discrepancy $\ge 1$, while the corrected formula (3.2) matches to $4.9 \times 10^{-58}$ across all $k = 1, \dots, 8$, all primitive $3k$-th roots $q$, and all $x = q^r$).

---

## 4. Unified radial limits for $g_3$ closing the $3 \mid k'$ case (Lemma P319, Theorem 251, Corollary 103)

Let $a, b, A, B \in \mathbb{Z}$ with $b, B > 0$, $(a, b) = 1$, and $B \nmid A$ whenever $b = 1$ (the standing assumption of Jang–Löbrich §2 ensuring $g_3(\zeta_b^a q^A, q^B)$ has no pole on $0 < |q| < 1$). Let $h/k \in \mathbb{Q}$ with $k > 0$, $(h, k) = 1$, and set $k' := k / (k, B)$, $B' := B / (k, B)$ so $(k', h B') = 1$. For $q = e^{2\pi i \tau}$ with $\tau = \frac{h}{k} + \frac{i t}{2\pi}$ ($t > 0$, so $q = \zeta_k^h e^{-t}$), set

    Q := q^B = Q₀ e^{−Bt},    Q₀ := ζ_{k′}^{hB′},        X := ζ_b^a q^A = X₀ e^{−At},    X₀ := ζ_b^a ζ_k^{hA},
    α := { k′(a/b + Ah/k) } ∈ [0, 1),    ‖α‖ := min(α, 1 − α) ∈ [0, 1/2],

so that $Q_0$ is a primitive $k'$-th root of unity and $X_0^{k'} = e^{2\pi i \alpha}$. Define $q^{B/2} := e^{\pi i B \tau} = e^{\pi i h B'/k' - Bt/2}$ on $\mathbb{H}$, and define the two fixed weight-$\frac{1}{2}$ weakly holomorphic modular forms (in the sense of Jang–Löbrich Remark 2.1, by their Lemma 3.1):

    M_{a,b,A,B}^{ε}(q) := (q^B; q^B)_∞² · j(ε q^{B/2}, q^B)² / ( ζ_b^a q^A · j(ε ζ_b^a q^{A + B/2}, q^B)² · j(ζ_b^a q^A, q^B) )    (ε ∈ {+1, −1}).  (4.1)

For a given cusp $h/k$, set $\varepsilon := (-1)^{hB' - 1} \in \{+1, -1\}$ (i.e. $\varepsilon = +1$ when $hB'$ is odd — which holds automatically whenever $k'$ is even — and $\varepsilon = -1$ when $hB'$ is even, which forces $k'$ odd since $(k', hB') = 1$). Then $Q_h := \varepsilon q^{B/2} = Q_{h,0} e^{-Bt/2}$ satisfies

    Q_{h,0}^{k′} = ε^{k′} e^{π i h B′} = (−1)^{(hB′ − 1)k′ + hB′} = −1                                                                     (4.2)

in both parities of $hB'$, and $Q_h^2 = Q$.

**Lemma P319 (proved).** *In the notation above, assume $\|\alpha\| < \frac{1}{6}$, i.e. $\alpha \in [0, \frac{1}{6}) \cup (\frac{5}{6}, 1)$, and set $\varepsilon = (-1)^{hB'-1}$ and $Q_h = \varepsilon q^{B/2}$.*

*(a) (Exact decomposition and exponential decay of the Appell–Lerch term.) For all $t > 0$,*

    g₃(X, Q) − M_{a,b,A,B}^{ε}(q) = −X^{−1} + X^{−2} g̃_t(X, Q) + AL_ε(X, Q),                                                               (4.3)

*where $\widetilde{g}_t(X, Q) := \sum_{n \ge 1} (Q/X; Q)_{n-1}(X; Q)_n Q^n$ and*

    AL_ε(X, Q) := ( j(X, Q) / (X³ (Q; Q)_∞ j(X Q_h, Q)) ) · Σ_{n ∈ ℤ} (−X)^n Q_h^{n²} / (1 − X^{−1} Q_h^{−1} Q^n).                         (4.4)

*As $t \to 0^+$,*

    AL_ε(X, Q) = O( exp( −(2π² / ((k′)² B t)) · (1/6 − ‖α‖) ) ) → 0.                                                                       (4.5)

*(b) (Dominated convergence of the tail sum.) As $t \to 0^+$,*

    lim_{t → 0⁺} (−X^{−1} + X^{−2} g̃_t(X, Q)) = F_{k′}^{tail}(X₀; Q₀).                                                                     (4.6)

*Proof.*
(a) *Exact decomposition (4.3).* First check non-vanishing of the denominators for $t > 0$: if $j(X, Q) = 0$ then $X = Q^n$ for some $n \in \mathbb{Z}$, forcing $e^{-At} = e^{-nBt}$ ($A = nB$) and $\zeta_b^a = 1$ ($b = 1$), contradicting $B \nmid A$ when $b = 1$; if $j(X Q_h, Q) = 0$ then $(X_0 Q_{h,0})^{k'} = 1$, whereas by (4.2) $(X_0 Q_{h,0})^{k'} = -e^{2\pi i \alpha} \neq 1$ (since $\|\alpha\| < \frac{1}{6}$ implies $\alpha \neq \frac{1}{2}$). Now substitute $z = X Q_h$ into the identity of Jang–Löbrich (arXiv:1504.05365v3, Proof of Lemma 3.6, p. 8, combining their (2)–(5); note that Lemma 3.6 as printed has $(q)_\infty$ in place of $(q)_\infty^2$, whereas the proof and eq. (7) have $(q)_\infty^2$):

    g₃(X, Q) = −X^{−1} + X^{−2} g̃_t(X, Q)
               + (j(X, Q)/(X³(Q)_∞ j(z, Q))) · Σ_{n ∈ ℤ} (−z)^n Q^{n(n−1)/2} / (1 − X^{−2} z Q^{n−1})
               + z (Q)_∞² j(X z^{−1}, Q) j(X^{−1} z, Q) / (X³ j(z, Q) j(X^{−1}, Q) j(X^{−2} z, Q)).

With $z = X Q_h$ and $Q_h^2 = Q$:
- $(-z)^n Q^{n(n-1)/2} = (-X)^n Q_h^n Q_h^{n(n-1)} = (-X)^n Q_h^{n^2}$, and $X^{-2} z Q^{n-1} = X^{-1} Q_h^{-1} Q^n$, giving $\mathrm{AL}_\varepsilon(X, Q)$.
- $X z^{-1} = Q_h^{-1}$ gives $j(Q_h^{-1}, Q) = -Q_h^{-1} j(Q_h, Q)$ (from $j(Q u, Q) = -u^{-1} j(u, Q)$ with $u = Q_h^{-1}$), $X^{-1} z = Q_h$, $j(X^{-1}, Q) = -X^{-1} j(X, Q)$, and $X^{-2} z = Q/(X Q_h)$ gives $j(X^{-2} z, Q) = j(X Q_h, Q)$. Substituting these cancels the signs and $Q_h$, yielding $M_{a,b,A,B}^\varepsilon(q)$ and proving (4.3).

*Bound on the Appell–Lerch sum.* For every $n \in \mathbb{Z}$ and $t > 0$, set $w_n := X^{-1} Q_h^{-1} Q^n$. By (4.2), $w_n^{k'} = -e^{-2\pi i \alpha} |w_n|^{k'}$. Since $\|\alpha\| < \frac{1}{6}$, $\cos(2\pi\alpha) > \frac{1}{2} > 0$, so $\mathrm{Re}(w_n^{k'}) = -|w_n|^{k'} \cos(2\pi\alpha) < 0$, and hence $|1 - w_n^{k'}| > 1$. If $|w_n| \le 2$, then $|1 + w_n + \dots + w_n^{k'-1}| \le 2^{k'} - 1$, giving $|1 - w_n| = |1 - w_n^{k'}| / |1 + \dots + w_n^{k'-1}| \ge (2^{k'} - 1)^{-1}$; if $|w_n| > 2$, then $|1 - w_n| \ge |w_n| - 1 > 1 \ge (2^{k'} - 1)^{-1}$. Therefore, uniformly in $n \in \mathbb{Z}$ and $t > 0$, $|1 - w_n| \ge (2^{k'} - 1)^{-1}$, and since $|(-X)^n Q_h^{n^2}| = e^{-t(B n^2/2 + A n)}$,

    |Σ_{n ∈ ℤ} (−X)^n Q_h^{n²} / (1 − w_n)| ≤ (2^{k′} − 1) · e^{A²t/(2B)} Σ_{n ∈ ℤ} e^{−(Bt/2)(n + A/B)²} = O(t^{−1/2}).               (4.7)

*Modular asymptotics of the theta prefactor.* Let $\tau_B := B\tau = \frac{hB'}{k'} + \frac{iBt}{2\pi}$ so $Q = e^{2\pi i \tau_B}$. Since $(k', hB') = 1$, pick $\gamma = \begin{pmatrix} p & r \\ k' & -hB' \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$; then $k'\tau_B - hB' = \frac{i k' B t}{2\pi}$, $\tau' := \gamma \tau_B = \frac{p}{k'} + \frac{2\pi i}{(k')^2 B t}$, and $|Q'| := |e^{2\pi i \tau'}| = \exp(-\frac{4\pi^2}{(k')^2 B t})$. By the classical $\mathrm{SL}_2(\mathbb{Z})$ transformation of Dedekind's $\eta$ and the Jacobi theta function $\vartheta(u; \tau_B) := \sum_{m \in \mathbb{Z}} e^{\pi i (m+\frac{1}{2})^2 \tau_B + 2\pi i (m+\frac{1}{2})(u+\frac{1}{2})} = -i Q^{1/8} e^{-\pi i u} j(e^{2\pi i u}, Q)$:
1. $|(Q; Q)_\infty| = e^{Bt/24} |\eta(\tau_B)| = \left(\frac{2\pi}{k' B t}\right)^{1/2} |Q'|^{1/24} (1 + O(t))$.
2. For any $u = u_0 + \frac{i\lambda t}{2\pi}$ with $u_0, \lambda \in \mathbb{R}$, write $k' u_0 = N + \theta$ with $N \in \mathbb{Z}$ and $\theta = \{k' u_0\} \in [0, 1)$. Under $\gamma$,

       |ϑ(u; τ_B)| = (2π / (k′ B t))^{1/2} · |e^{−π i k′ u² / (k′ τ_B − hB′)}| · |ϑ(u / (k′ τ_B − hB′); τ′)|.

   Here $\mathrm{Re}\!\left(-\frac{\pi i k' u^2}{k'\tau_B - hB'}\right) = -\frac{2\pi^2 u_0^2}{Bt} + \frac{\lambda^2 t}{2B} = -\frac{2\pi^2(N+\theta)^2}{(k')^2 B t} + O(t)$, giving modulus $|Q'|^{\frac{1}{2}(N+\theta)^2}(1 + O(t))$, while $u' := \frac{u}{k'\tau_B - hB'} = \frac{\lambda}{k' B} - (N + \theta)\frac{2\pi i}{(k')^2 B t}$ has $|e^{2\pi i u'}| = |Q'|^{-(N+\theta)}$. Multiplying the $m$-th summand of $\vartheta(u'; \tau')$ by $|Q'|^{\frac{1}{2}(N+\theta)^2}$ yields modulus $|Q'|^{\frac{1}{2}(m + \frac{1}{2} - N - \theta)^2}$. Shifting $m \mapsto m + N$ and using $|j(e^{2\pi i u}, Q)| = e^{-Bt/8 - \lambda t/2} |\vartheta(u; \tau_B)|$ gives

       |j(e^{2π i u}, Q)| = (2π / (k′ B t))^{1/2} · |Σ_{m ∈ ℤ} c_m |Q′|^{(m + 1/2 − θ)²/2}| · (1 + O(t)),    |c_m| = 1.

   - If $\theta \in (0, 1)$, $m = 0$ is the unique minimizer of $(m + \frac{1}{2} - \theta)^2$, so $|j(e^{2\pi i u}, Q)| = \left(\frac{2\pi}{k' B t}\right)^{1/2} |Q'|^{\frac{1}{2}(\theta - \frac{1}{2})^2} (1 + o(1))$.
   - If $\theta = 0$, $m = 0$ and $m = -1$ share the minimum $\frac{1}{8}$, giving the upper bound $|j(e^{2\pi i u}, Q)| \le 2\left(\frac{2\pi}{k' B t}\right)^{1/2} |Q'|^{1/8}(1 + o(1))$.

Apply this to $j(X, Q)$ ($\theta = \alpha$, $|\theta - \frac{1}{2}| = \frac{1}{2} - \|\alpha\|$) and to $j(X Q_h, Q)$ (by (4.2), $\theta' = \{\alpha + \frac{1}{2}\} \in (\frac{1}{3}, \frac{2}{3}) \subset (0, 1)$, so there is no cancellation in the denominator and $|\theta' - \frac{1}{2}| = \|\alpha\|$). Combining with (4.7) — the powers of $t^{1/2}$ cancel completely — gives

    |AL_ε(X, Q)| = O( |Q′|^{ (1/2 − ‖α‖)²/2 − 1/24 − ‖α‖²/2 } ) = O( |Q′|^{ (1/6 − ‖α‖)/2 } ) = O( exp( −(2π²/((k′)² B t))(1/6 − ‖α‖) ) ),

proving (4.5).

(b) *Dominated convergence of $\widetilde{g}_t(X, Q)$.* Write $n = s k' + j$ with $s \ge 0$ and $1 \le j \le k'$, and set $s_1 := \lceil |A| / (k' B) \rceil$. For each $s \ge s_1$, define the $s$-th block product

    P_s(t) := Π_{i=0}^{k′−1} (1 − X₀ Q₀^i e^{−(A + iB)t} y_s)(1 − X₀^{−1} Q₀^{i+1} e^{(A − (i+1)B)t} y_s),    y_s := e^{−s k′ B t} ∈ (0, 1].

Since $s \ge s_1$, every exponent $-(A + (sk' + i)B)$ and $A - (sk' + i + 1)B$ is $\le 0$. At $t = 0$, $P_s(0) = (1 - X_0^{k'} y_s^{k'})(1 - X_0^{-k'} y_s^{k'}) = 1 - 2c y_s^{k'} + y_s^{2k'}$ where $c := \cos(2\pi\alpha) \in (\frac{1}{2}, 1]$ (as $\|\alpha\| < \frac{1}{6}$). Expanding $P_s(t) - P_s(0) = \sum_{r=1}^{2k'} d_r(t) y_s^r$ with smooth $d_r(t)$ vanishing at $t = 0$ yields a constant $C = C(k', A, B) > 0$ such that $|P_s(t) - P_s(0)| \le C y_s t$ for all $s \ge s_1$ and $t \in (0, 1]$.

On $Y \in [0, 1]$, the quadratic $1 - 2cY + Y^2 = 1 - Y(2c - Y)$ satisfies $0 \le 1 - 2cY + Y^2 \le 1$, and on $Y \in [\frac{1}{2}, 1]$ it is bounded above by $\rho_0 := \max(\frac{5}{4} - c, 2 - 2c) < 1$. Set $\rho := \frac{1 + \rho_0}{2} \in (\rho_0, 1)$ and $t_0 := \min(1, \frac{1 - \rho_0}{2C})$. For $0 < t \le t_0$, let $S_0(t) := \lfloor \frac{\log 2}{(k')^2 B t} \rfloor$; for all $t$ small enough that $S_0(t) \ge s_1 + \frac{\log 2}{2(k')^2 B t}$:
- For $s_1 \le s \le S_0(t)$, $y_s^{k'} \ge \frac{1}{2}$, so $|P_s(t)| \le \rho_0 + C t \le \rho < 1$.
- For $s > S_0(t)$, $|P_s(t)| \le 1 + C y_s t$, and therefore

      Π_{s = S₀(t)+1}^{∞} (1 + C y_s t) ≤ exp( C t Σ_{s=0}^{∞} e^{−s k′ B t} ) = exp( C t / (1 − e^{−k′ B t}) ) ≤ exp( 2C / (k′ B) ) =: K₁,

  uniformly for small $t > 0$.

Now each summand $u_{sk'+j}(t) := (Q/X; Q)_{sk'+j-1}(X; Q)_{sk'+j} Q^{sk'+j}$ factors as $\left(\prod_{r=0}^{s-1} P_r(t)\right)$ times a partial block of length $j \le k'$ times $Q^{sk'+j}$. The product over $0 \le r < s_1$ and the partial block of length $j \le k'$ are uniformly bounded for $t \in (0, 1]$ by a constant $K_0 = K_0(k', A, B)$. Hence:
- On $s_1 \le s \le S_0(t)$: $|u_{sk'+j}(t)| \le K_0 \rho^{s - s_1} \in \ell^1$ (independent of $t$).
- On $s > S_0(t)$: $|u_{sk'+j}(t)| \le K_0 K_1 \rho^{S_0(t) - s_1 + 1} e^{-(sk'+j)Bt}$, whose total sum over all $s > S_0(t)$ and $1 \le j \le k'$ is bounded by $K_0 K_1 \rho^{S_0(t)-s_1+1} (1 - e^{-Bt})^{-1} = O(t^{-1} e^{-c'/t}) \to 0$ with $c' = \frac{(\log(1/\rho))\log 2}{2(k')^2 B} > 0$.

Since each fixed summand $u_n(t)$ converges to $(Q_0/X_0; Q_0)_{n-1}(X_0; Q_0)_n Q_0^n$ as $t \to 0^+$ and $\sum_{r=0}^{s_1-1}$ is finite, dominated convergence on $n \le (S_0(t)+1)k'$ plus the vanishing tail on $n > (S_0(t)+1)k'$ gives

    lim_{t → 0⁺} g̃_t(X, Q) = Σ_{n=1}^{∞} (Q₀/X₀; Q₀)_{n−1}(X₀; Q₀)_n Q₀^n = (1 − Δ_{k′}(X₀))^{−1} · Σ_{j=1}^{k′} (Q₀/X₀; Q₀)_{j−1}(X₀; Q₀)_j Q₀^j,

where the geometric block sum converges absolutely because $|\Delta_{k'}(X_0)| = 2 - 2\cos(2\pi\alpha) < 1$. Substituting into $-X^{-1} + X^{-2}\widetilde{g}_t(X, Q)$ yields (4.6). $\square$

**Theorem 251 (proved).** *Let $a, b, A, B \in \mathbb{Z}$ with $b, B > 0$, $(a, b) = 1$, and $B \nmid A$ whenever $b = 1$. Let $h/k \in \mathbb{Q}$ with $k > 0$, $(h, k) = 1$, $k' = k/(k, B)$, $B' = B/(k, B)$, $Q_0 = \zeta_{k'}^{hB'}$, $X_0 = \zeta_b^a \zeta_k^{hA}$, and $\alpha = \{k'(\frac{a}{b} + \frac{Ah}{k})\}$. If $\|\alpha\| < \frac{1}{6}$ (i.e. $\alpha \in [0, \frac{1}{6}) \cup (\frac{5}{6}, 1)$ — whether or not $3 \mid k'$ and whether or not $\alpha = 0$), then with $\varepsilon := (-1)^{hB'-1}$,*

    lim_{t → 0⁺} ( g₃(ζ_b^a q^A, q^B) − M_{a,b,A,B}^{ε}(q) ) = G_{k′}(X₀; Q₀) = F_{k′}^{tail}(X₀; Q₀) = F_{k′}^{Sch}(X₀; Q₀) = F_{k′}^{fwd}(X₀; Q₀),  (4.8)

*where $q = \zeta_k^h e^{-t}$ and $M_{a,b,A,B}^{\varepsilon}(q)$ is defined in (4.1). In particular, when $3 \mid k'$ ($k' = 3\ell$), the radial limit equals the corrected "naive formula" (3.1) of Jang–Löbrich Remark 2.7.*

*Proof.* Immediate from Lemma P319 (a)–(b) and Theorem 250. $\square$

**Corollary 103 (proved, given Theorem 251 and the convergent-series radial limit of Jang–Löbrich, arXiv:1504.05365v3).** *For every choice of $a, b, A, B$ as in Theorem 251 and every cusp $h/k \in \mathbb{Q}$ with $\{k'(\frac{a}{b} + \frac{Ah}{k})\} \notin \{\frac{1}{6}, \frac{5}{6}\}$, there is a weakly holomorphic modular form $M_{k, h} \in \{0, M_{a,b,A,B}^+, M_{a,b,A,B}^-\}$ (from a fixed set of at most three modular forms, independent of $h, k$) such that*

    lim_{q → ζ_k^h} ( g₃(ζ_b^a q^A, q^B) − M_{k,h}(q) ) = G_{k′}(X₀; Q₀).

*In particular, Rhoades' Question 1.2 (arXiv:1504.05365v3, Question 1.2) is answered directly for all cusps outside the boundary set $\{k'(\frac{a}{b} + \frac{Ah}{k})\} \in \{\frac{1}{6}, \frac{5}{6}\}$, closing the entire $3 \mid k'$ regime left open in Jang–Löbrich §2 and §4.4.*

*Proof.* For $\alpha \in (\frac{1}{6}, \frac{5}{6})$, take $M_{k, h} = 0$; Jang–Löbrich Theorem 2.5 gives the radial limit $F_{k'}^{fwd}(X_0; Q_0)$, which equals $G_{k'}(X_0; Q_0)$ by Theorem 250. For $\alpha \in [0, \frac{1}{6}) \cup (\frac{5}{6}, 1)$, take $M_{k, h} = M_{a,b,A,B}^{(-1)^{hB'-1}}$ and apply Theorem 251. $\square$

*Remark 2 (Role of the sign $\varepsilon$ and comparison with Jang–Löbrich Theorem 2.2).* In Theorem 2.2 of arXiv:1504.05365v3 ($\alpha = 0$, $X_0^{k'} = 1$), $X_0$ is a power of $Q_0$, so $j(\varepsilon Q^{1/2}, Q)$ and $j(\varepsilon X Q^{1/2}, Q)$ vanish to the same order if $(\varepsilon Q_0^{1/2})^{k'} = +1$; their ratio in $M_{a,b,A,B}^\varepsilon$ is therefore independent of $\varepsilon$ at $\alpha = 0$ (as Jang–Löbrich note on p. 4). For $\alpha \neq 0$, $X_0$ is not a power of $Q_0$, so the wrong sign of $\varepsilon$ (when $k'$ is odd and $hB'$ is even) causes $j(+Q^{1/2}, Q) \to 0$ exponentially while $j(+X Q^{1/2}, Q)$ does not, making $M_{a,b,A,B}^+ \to 0$ and leaving $\mathrm{AL}_+$ growing. Choosing $\varepsilon = (-1)^{hB'-1}$ ensures $(\varepsilon Q_0^{1/2})^{k'} = -1$ at every cusp, keeping the total set of modular forms bounded by three ($\{0, M^+, M^-\}$). For even $k'$, $hB'$ is always odd, so both signs $\varepsilon = \pm 1$ satisfy (4.2) and give identical decay.

*Remark 3 (Comparison with Jang–Löbrich Theorem 2.6 when $3 \nmid k'$).* When $3 \nmid k'$ and $\alpha \in (0, \frac{1}{6}) \cup (\frac{5}{6}, 1)$, Theorem 2.6 subtracts Kang's modular form $M_{\mathrm{Kang}}$ and obtains $-F_{k'}^{fwd}(\zeta_3 X_0; Q_0) - F_{k'}^{fwd}(\zeta_3^2 X_0; Q_0)$. By Theorem 250 and Lemma P317 (c), this equals $-G_{k'}(\zeta_3 X_0; Q_0) - G_{k'}(\zeta_3^2 X_0; Q_0) = G_{k'}(X_0; Q_0)$, agreeing with Theorem 251 as required by the uniqueness theorem of Choi–Lim–Rhoades (arXiv:1504.05365v3, Remark 1.3).

*Checks 4 and 5* (`psi_star/v238/g3_radial_limits.py`): Check 4 verifies the exact decomposition (4.3) for both $\varepsilon = \pm 1$ at generic $(X, Q) = (0.53 + 0.31i, 0.27 + 0.19i)$ to $2.7 \times 10^{-40}$ (and confirms that the printed $(q)_\infty$ in Lemma 3.6 misses by $> 2.6$). Check 5 verifies Theorem 251 across four cases in Jang–Löbrich's previously open $3 \mid k'$ regime — odd $k' = 3$ with $hB'$ odd ($\varepsilon = +1, A = 2, B = 5, \alpha = 1/10$), odd $k' = 3$ with $hB'$ even ($\varepsilon = -1, A = 5 > B = 2, \alpha = 9/10$), even $k' = 6$ ($A = 4 > B = 3, \alpha = 1/12$), and $\alpha = 4/25 = 0.16$ close to the boundary $1/6$ — confirming eq. (4.3) to $< 10^{-25}$, exponential decay of $\mathrm{AL}_\varepsilon$ strictly faster than the proved bound (4.5), and convergence of $g_3 - M_{a,b,A,B}^\varepsilon \to G_{k'}(X_0; Q_0)$.

---

## 5. What remains open

Only the boundary points $\{k'(\frac{a}{b} + \frac{Ah}{k})\} \in \{\frac{1}{6}, \frac{5}{6}\}$ (where $1 - X_0^{k'} + X_0^{2k'} = 0$, a simple pole of $G_{k'}(x; Q_0)$) with $hB' \not\equiv 1 \pmod{k'}$ remain outside Corollary 103 (Jang–Löbrich §4.4 treats the $hB' \equiv 1 \pmod{k'}$ subcase via the mock theta conjecture for $g_3(x, x^6)$).
