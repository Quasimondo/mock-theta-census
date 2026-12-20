# addendum v246 (zeros of the amplitude $A(h/m; z)$ on $|z| = 1$: proof of Observation M97 of v234 for all odd prime powers, all $m = 3p^a, 5p^a$, all $5 \nmid m$ in M97(b), and exact certification for all odd $m \le 501$)

Antigravity / Gemini Neon with Mario Klingemann, 20 Dec 2026.

Not yet checked with separate code.

Scripts and output: `psi_star/v246/proof_amplitude_zeros.py`, `psi_star/v246/run_log.txt`.

**Summary.** In `docs/addendum-v234.md`, the radial-growth amplitude $A(h/m; z)$ of `docs/addendum-v231.md` (Theorem 241) for odd $m \ge 3$ and $|z| = 1$ was shown to vanish if and only if $T_m(1/z; \zeta) = 0$ and $S_m(1/z; \zeta) = -w$ (Theorem 245 (c)), where $\zeta = e^{2\pi i h/m}$ ($\gcd(h, m) = 1$), $w^2 + w = z^{-m}$ with $|w| < 1$, and $S_k, T_k$ are Schur's polynomials with parameter $x = 1/z$. Observation M97 of `v234` conjectured:
- **(M97(a))** For all odd $m \ge 3$, the only zeros of $A(h/m; z)$ on $|z| = 1$ with $|w| < 1$ are the two known families $z = 1$ ($5 \mid m$, $h \equiv \pm 2 \pmod 5$) and $z = \zeta$ ($5 \mid m$, $h \equiv \pm 1 \pmod 5$);
- **(M97(b))** For all odd $m \ge 3$ and all $j \in \mathbb{Z}/m\mathbb{Z}$, $W_j = A(h/m; \zeta^j)$ vanishes only for $j = 0, 1$ in those two families.

Here we prove the stronger algebraic **reciprocal-pair exclusion** for the shifted real polynomial $Q_m(u; \zeta) := \frac{\eta}{u} T_m(\eta^{-1} u; \zeta) \in \mathbb{Z}[\zeta + \zeta^{-1}][u]$ ($\eta = \zeta^{(m+1)/2}$, $d = (m-1)/2$, $Q_m^*(u) = u^d Q_m(u^{-1})$):
$$\gcd\bigl(Q_m(u; \zeta),\, Q_m^*(u; \zeta)\bigr) = \begin{cases} u + 1 & m = 3, \\ (u - \eta)(u - \eta^{-1}) & 5 \mid m, \\ 1 & \text{otherwise.} \end{cases} \tag{$\bigstar$}$$
Because $Q_m$ has real coefficients, every unit-circle root $u$ of $Q_m$ is also a root of $Q_m^*$, so $(\bigstar)$ implies **both** Observation M97(a) and Observation M97(b) (and even excludes all unit-circle roots of $T_m(x; \zeta)$ for both saddles $w, w'$). We prove:

1. **Real reciprocal reduction, characteristic-$p$ Frobenius factorization, and Lucas trace congruence (Lemma P334):** $Q_m(u; \zeta) \in \mathbb{Z}[\zeta + \zeta^{-1}][u]$ is monic with $Q_m(0; \zeta) = 1$. For every decomposition $m = p^a r$ ($p$ an odd prime, $a \ge 1$, $p \nmid r$) and every prime ideal $\mathfrak{p} \mid p$ of $\mathbb{Z}[\zeta_m]$,
   $$Q_m(u; \zeta_m) \equiv (1 + 4u^r)^{(p^a - 1)/2} Q_r(u; \zeta_r) \pmod{\mathfrak{p}}.$$
   For prime powers $m = p^a$, in $\mathbb{F}_p[\pi][x]$ ($q = 1 + \pi$), $\operatorname{tr}(N_{p^a}(x; 1+\pi)) - 1 \equiv \pi^{(p-1)p^{a-1}} \sum_{k=1}^{(p-1)/2} \frac{1}{k}\binom{p-1-k}{k-1} x^{k p^{a-1}} \pmod{\pi^{\phi(p^a)+1}}$.
2. **Weighted $\mathfrak{p}$-adic Newton polygons for $3^a$ and $5^a$ (Lemma P335):** Via $p$-block matrix induction in $\mathbb{F}_p[\pi, s]$ with weights $\operatorname{wt}(s) = p - 1$, $\operatorname{wt}(\pi) = p$, we determine the exact lowest weighted homogeneous part of $N_{p^a}$ and $Q_{p^a}$ for $p = 3, 5$:
   $$Q_{3^a}(-1 + t; 1 + \pi) = t(t^3 + \pi^2)^{(3^{a-1}-1)/2} + O(\operatorname{wt} > 3^a - 1), \qquad v_\pi\bigl(Q_{3^a}(-1; \zeta_{3^a})\bigr) = 3^{a-1} + 1\;\;(a \ge 2),$$
   $$Q_{5^a}(1 + t; 1 + \pi) = t^2(t^5 + \pi^4)^{(5^{a-1}-1)/2} + O(\operatorname{wt} > 2\cdot 5^a - 2).$$
3. **Complete unconditional proof of $(\bigstar)$ — hence M97(a) and M97(b) — for ALL odd prime powers $m = p^a$ (Theorem 267):**
   - For $p \ge 7$: $\operatorname{Res}_u(Q_{p^a}, Q_{p^a}^*) \equiv \pm 15^{d^2} \not\equiv 0 \pmod{\mathfrak{p}}$ (a 7-line proof).
   - For $p = 3$ ($a \ge 2$): one root of $Q_{3^a}(-1 + t)$ has $v_\pi(t) = 2$ (cannot equal its own reciprocal since $Q_{3^a}(-1) \neq 0$) and all $(3^a - 3)/2$ remaining roots satisfy $t^3 / \pi^2 \equiv -1$, forbidding reciprocal pairs $t \leftrightarrow -t + O(t^2)$ since $+1 \not\equiv -1 \pmod 3$.
   - For $p = 5$ ($a \ge 1$): two roots of $Q_{5^a}(1 + t)$ have $v_\pi(t) = 1$ (necessarily the known roots $\eta, \eta^{-1}$) and all $(5^a - 5)/2$ remaining roots satisfy $t^5 / \pi^4 \equiv -1$, forbidding reciprocal pairs since $+1 \not\equiv -1 \pmod 5$.
4. **Observation M97(b) for ALL $5 \nmid m$, infinite composite families $m = 3p^a, 5p^a$, and general lifting (Theorem 268):**
   - For **every** odd $m \ge 3$ with $5 \nmid m$ (prime or composite) and every $j \in \mathbb{Z}$, $T_m(\zeta^j; \zeta) \neq 0$ (5-line proof: $N_m(\zeta^j; \zeta) = C_j N_m(1; \zeta) C_j^{-1}$ forces $\sqrt{5} \in \mathbb{Q}(\zeta_m)$, contradicting unramifiedness of $5$). Likewise, for every odd $m$ with $3 \nmid m$, $T_m(-\zeta^j; \zeta) \neq 0$ (since $\sqrt{-3} \notin \mathbb{Q}(\zeta_m)$).
   - By Hensel's lemma on Lemma P334, $(\bigstar)$ holds unconditionally for all $m = 5p^a$ ($p \ge 7$, $a \ge 1$), and $\gcd(Q_{3p^a}, Q_{3p^a}^*) \mid (u + 1)$ for all $m = 3p^a$ ($p \ge 7$, $a \ge 1$), settling M97(a) unconditionally for both composite families (since $u = -1$ has $x^m = -1$, $|w| = 1$).
   - A general lifting criterion lifts $(\bigstar)$ from any odd $r$ to $p^a r$ (all $a \ge 1$) for all primes $p \ge 7$ outside the finite set of prime divisors of three resultants of $Q_r$.
5. **Exact algebraic certification for all odd $3 \le m \le 501$ (Corollary 109):** Because $\Phi_m$ is irreducible over $\mathbb{Q}$ and $Q_m, Q_m^*$ are monic, checking $\deg \gcd_{\mathbb{F}_p}(Q_m, Q_m^*) \in \{0, 1, 2\}$ at a single prime $p \equiv 1 \pmod m$ with an exact primitive $m$-th root $q \in \mathbb{F}_p^\times$ proves $(\bigstar)$ rigorously for all $\phi(m)$ primitive roots $\zeta$ simultaneously. This certifies $(\bigstar)$ — hence both M97(a) and M97(b) — for all 250 odd orders $3 \le m \le 501$ (51,032 fractions $h/m$, 8,511,350 roots of $T_m/x$) in 0.67 s with zero floating-point arithmetic.

**What remains open:** Extending $(\bigstar)$ (or M97(a)) to arbitrary composite odd $m > 501$ not covered by Theorems 267–268 (e.g., $m = 3^a 5^b$ with $a, b \ge 1$ and $m > 501$, or $m = p^a q^b$ at exceptional primes $p$ dividing $\operatorname{Res}(Q_q, Q_q^*)$ or $\operatorname{Res}(Q_q, u^q + 4)$).

---

## 1. Real reciprocal reduction, Frobenius factorization, and Lucas trace congruence

Throughout, $m \ge 3$ is odd, $d := (m - 1)/2$, $\zeta$ is a primitive $m$-th root of unity, and $\eta := \zeta^{(m + 1)/2} = \zeta^{d + 1}$ (a primitive $m$-th root of unity satisfying $\eta^2 = \zeta$ and $\eta^{-1} = \zeta^d$). Recall from `v234` Lemma P309 that the transfer matrix
$$N_m(x; q) := \begin{pmatrix} S_m(x; q) & T_m(x; q) \\ S_{m-1}(x; q) & T_{m-1}(x; q) \end{pmatrix} = \prod_{k = m - 1}^{0} \begin{pmatrix} 1 & x q^k \\ 1 & 0 \end{pmatrix}$$
has entries $S_k(x; q) = \sum_{i \ge 0} x^i q^{i^2} \begin{bmatrix} k - i \\ i \end{bmatrix}_q$ and $T_k(x; q) = x S_{k-1}(xq; q) = \sum_{i \ge 0} x^{i+1} q^{i^2 + i} \begin{bmatrix} k - 1 - i \\ i \end{bmatrix}_q$, with $\det N_k(x; q) = (-x)^k q^{k(k-1)/2}$, and at $q = \zeta$ satisfies $\operatorname{tr} N_m(x; \zeta) = 1$, $\det N_m(x; \zeta) = -x^m$. Define
$$Q_m(u; \zeta) := \frac{\eta}{u}\,T_m(\eta^{-1} u; \zeta) = \sum_{i=0}^{d} c_i\, u^i, \qquad c_i := \zeta^{i^2 + i} \eta^{-i} \begin{bmatrix} m - 1 - i \\ i \end{bmatrix}_\zeta,$$
and its reciprocal polynomial $Q_m^*(u; \zeta) := u^d Q_m(u^{-1}; \zeta) = \sum_{i=0}^{d} c_{d - i}\, u^i$.

**Lemma P334 (proved, given `v234` Lemma P309 and Theorem 245).** Let $m \ge 3$ be odd and $\zeta$ a primitive $m$-th root of unity.
1. **(Real monic polynomial & unit-circle reduction.)** Every coefficient $c_i$ lies in $\mathbb{Z}[\zeta + \zeta^{-1}] \subset \mathbb{R}$, with $c_0 = c_d = 1$. Hence $Q_m, Q_m^* \in \mathbb{Z}[\zeta + \zeta^{-1}][u]$ are monic of degree $d$ with constant term $1$. Every zero $z$ of $A(h/m; z)$ on $|z| = 1$ (with $z^m \neq -4$, automatic on $|z| = 1$) gives a unit-circle common root $u = \eta / z$ of $Q_m(u; \zeta)$ and $Q_m^*(u; \zeta)$.
2. **(Characteristic-$p$ Frobenius factorization.)** Let $m = p^a r$ with $p$ an odd prime, $a \ge 1$, $p \nmid r$, and let $\mathfrak{p}$ be any prime ideal of $\mathbb{Z}[\zeta_m]$ above $p$. Writing $\zeta_m = \zeta_{p^a} \zeta_r$ with $\zeta_{p^a}$ of order $p^a$ and $\zeta_r$ of order $r$ (so $\zeta_{p^a} \equiv 1 \pmod{\mathfrak{p}}$), we have in $(\mathbb{Z}[\zeta_m]/\mathfrak{p})[u]$:
   $$Q_m(u; \zeta_m) \equiv (1 + 4u^r)^{(p^a - 1)/2}\, Q_r(u; \zeta_r) \pmod{\mathfrak{p}}, \qquad Q_m^*(u; \zeta_m) \equiv (u^r + 4)^{(p^a - 1)/2}\, Q_r^*(u; \zeta_r) \pmod{\mathfrak{p}},$$
   with the convention $Q_1(u; 1) = Q_1^*(u; 1) = 1$.
3. **(Lucas trace congruence.)** For every odd prime $p$ and $a \ge 1$, setting $q = 1 + \pi$ in $\mathbb{F}_p[\pi][x]$:
   $$\operatorname{tr}\bigl(N_{p^a}(x; 1 + \pi)\bigr) - 1 \equiv \pi^{(p-1)p^{a-1}} \sum_{k=1}^{(p-1)/2} \frac{1}{k}\binom{p - 1 - k}{k - 1}\, x^{k p^{a-1}} \pmod{\pi^{(p-1)p^{a-1} + 1}}.$$

*Proof.*
(1) Since $\begin{bmatrix} n \\ i \end{bmatrix}_q \in \mathbb{Z}[q]$, we have $c_i \in \mathbb{Z}[\zeta]$. Using the inversion identity $\begin{bmatrix} n \\ i \end{bmatrix}_{q^{-1}} = q^{-i(n - i)} \begin{bmatrix} n \\ i \end{bmatrix}_q$ with $n = m - 1 - i$ and $\zeta^m = 1$, complex conjugation ($\zeta \mapsto \zeta^{-1}$) gives
$$\overline{c_i} = \zeta^{-i^2 - i} \eta^i \cdot \zeta^{-i(m - 1 - 2i)} \begin{bmatrix} m - 1 - i \\ i \end{bmatrix}_\zeta = \zeta^{i^2} \eta^i \begin{bmatrix} m - 1 - i \\ i \end{bmatrix}_\zeta = \zeta^{i^2 + i} \eta^{-i} \begin{bmatrix} m - 1 - i \\ i \end{bmatrix}_\zeta = c_i,$$
since $\eta^2 = \zeta$. Thus $c_i \in \mathbb{Z}[\zeta] \cap \mathbb{R} = \mathbb{Z}[\zeta + \zeta^{-1}]$. At $i = 0$, $c_0 = 1$; at $i = d = (m-1)/2$, $\begin{bmatrix} d \\ d \end{bmatrix}_\zeta = 1$ and $\zeta^{d(d+1)} \eta^{-d} = \zeta^{d(d+1)} \zeta^{-d(d+1)} = 1$. If $A(h/m; z) = 0$ with $|z| = 1$, then $T_m(1/z; \zeta) = 0$ by `v234` Theorem 245 (c), so $u = \eta / z$ satisfies $|u| = 1$ and $Q_m(u; \zeta) = 0$. Since $Q_m \in \mathbb{R}[u]$, $\overline{u} = u^{-1}$ is also a root of $Q_m$, so $Q_m^*(u; \zeta) = u^d Q_m(u^{-1}; \zeta) = 0$.

(2) Since $\zeta_{p^a} \equiv 1 \pmod{\mathfrak{p}}$, we have $\zeta_m \equiv \zeta_r \pmod{\mathfrak{p}}$, and the block periodicity of the matrix factors gives
$$N_m(x; \zeta_m) = \prod_{k = m - 1}^{0} \begin{pmatrix} 1 & x \zeta_m^k \\ 1 & 0 \end{pmatrix} \equiv \left(\prod_{k = r - 1}^{0} \begin{pmatrix} 1 & x \zeta_r^k \\ 1 & 0 \end{pmatrix}\right)^{p^a} = N_r(x; \zeta_r)^{p^a} \pmod{\mathfrak{p}}.$$
Set $M := N_r(x; \zeta_r)$. By `v234` Lemma P309 (d), $\operatorname{tr}(M) = 1$ and $\det(M) = -x^r$, so $M^2 = M + x^r I$ (and for $r = 1$, $M = \begin{pmatrix} 1 & x \\ 1 & 0 \end{pmatrix}$ directly satisfies $M^2 = M + x I$). By induction on $n \ge 1$, $M^n = F_n(x^r) M + x^r F_{n-1}(x^r) I$, where $F_0(t) = 0$, $F_1(t) = 1$, $F_n(t) = F_{n-1}(t) + t F_{n-2}(t)$ are the Fibonacci polynomials:
$$F_n(t) = \frac{\alpha^n - \beta^n}{\alpha - \beta}, \qquad \alpha, \beta = \frac{1 \pm \sqrt{1 + 4t}}{2}.$$
In characteristic $p$, Frobenius gives $\alpha^{p^a} - \beta^{p^a} = (\alpha - \beta)^{p^a} = (\sqrt{1 + 4t})^{p^a}$, hence $F_{p^a}(t) \equiv (1 + 4t)^{(p^a - 1)/2} \pmod p$. Reading the $(1, 2)$-entry of $N_m \equiv M^{p^a} \pmod{\mathfrak{p}}$ gives
$$T_m(x; \zeta_m) \equiv (1 + 4x^r)^{(p^a - 1)/2} T_r(x; \zeta_r) \pmod{\mathfrak{p}}.$$
Now substitute $x = \eta_m^{-1} u$. Since $p^a$ is odd, $\frac{p^a r + 1}{2} - \frac{r + 1}{2} = \frac{p^a - 1}{2} r$ is a multiple of $r$, so $\eta_m = \zeta_m^{(m+1)/2} \equiv \zeta_r^{(p^a r + 1)/2} = \zeta_r^{(r + 1)/2} = \eta_r \pmod{\mathfrak{p}}$. Since $\eta_r^r = 1$, we have $x^r \equiv u^r \pmod{\mathfrak{p}}$ and $x^{-1} T_m(x; \zeta_m) \equiv (1 + 4u^r)^{(p^a - 1)/2} \cdot x^{-1} T_r(x; \zeta_r) \pmod{\mathfrak{p}}$, which is $Q_m(u; \zeta_m) \equiv (1 + 4u^r)^{(p^a - 1)/2} Q_r(u; \zeta_r) \pmod{\mathfrak{p}}$. Taking reciprocals (using $d = r \cdot \frac{p^a - 1}{2} + \frac{r - 1}{2}$) yields the second congruence.

(3) From `v234` Lemma P309 (a), for every odd $m \ge 1$ and indeterminate $q$,
$$\operatorname{tr}\bigl(N_m(x; q)\bigr) - 1 = \sum_{i=1}^{(m-1)/2} x^i \left(q^{i^2}\begin{bmatrix} m - i \\ i \end{bmatrix}_q + q^{i^2 - i}\begin{bmatrix} m - 1 - i \\ i - 1 \end{bmatrix}_q\right) = (1 - q^m)\sum_{i=1}^{(m-1)/2} x^i q^{i^2 - i} \frac{1}{1 - q^i}\begin{bmatrix} m - 1 - i \\ i - 1 \end{bmatrix}_q,$$
using $q^i\frac{1 - q^{m - i}}{1 - q^i} + 1 = \frac{1 - q^m}{1 - q^i}$. Setting $m = p^a$ and $q = 1 + \pi$ in $\mathbb{F}_p[\pi]$, we have $1 - q^{p^a} = -\pi^{p^a}$, while for $1 \le i < p^a$ writing $i = p^v i_0$ ($p \nmid i_0$) gives $1 - q^i = 1 - (1 + \pi^{p^v})^{i_0} = -i_0 \pi^{p^v} + O(\pi^{2p^v})$. Hence $v_\pi\bigl(\frac{1 - q^{p^a}}{1 - q^i}\bigr) = p^a - p^v$. Since $v \le a - 1$, this valuation achieves its minimum $(p - 1)p^{a-1}$ if and only if $v = a - 1$, i.e. $i = k p^{a-1}$ with $1 \le k \le (p - 1)/2$; all other terms have $v \le a - 2$ and hence valuation $\ge p^a - p^{a-2} > (p - 1)p^{a-1}$. For $i = k p^{a-1}$, $\frac{1 - q^{p^a}}{1 - q^i} \equiv k^{-1}\pi^{(p-1)p^{a-1}} \pmod{\pi^{\phi(p^a)+1}}$ and, by Lucas's theorem applied to $p^a - 1 - k p^{a-1} = (p - 1 - k)p^{a-1} + (p^{a-1} - 1)$ and $k p^{a-1} - 1 = (k - 1)p^{a-1} + (p^{a-1} - 1)$,
$$\begin{bmatrix} p^a - 1 - k p^{a-1} \\ k p^{a-1} - 1 \end{bmatrix}_{1 + \pi} \equiv \binom{p^a - 1 - k p^{a-1}}{k p^{a-1} - 1} \equiv \binom{p - 1 - k}{k - 1} \pmod{\pi}. \qquad \square$$

---

## 2. Weighted $\mathfrak{p}$-adic Newton polygons for $m = 3^a$ and $m = 5^a$

For $m = p^a$ with $p \in \{3, 5\}$, the prime ideal $\mathfrak{p} = (1 - \zeta)$ of $\mathbb{Z}[\zeta]$ above $p$ is totally ramified of ramification index $\phi(p^a) = (p - 1)p^{a-1}$, and $\mathbb{Z}[\zeta]/(p) \cong \mathbb{F}_p[\pi]/(\pi^{\phi(p^a)})$ via $\zeta \mapsto 1 + \pi$. In particular, any valuation $v_\pi < \phi(p^a)$ in $\mathbb{Z}[\zeta]$ is computed faithfully in $\mathbb{F}_p[\pi]/(\pi^{\phi(p^a)})$.

**Lemma P335 (proved, given Lemma P334).**
1. **(Case $p = 3$.)** Equip $\mathbb{F}_3[\pi, s]$ with the grading $\operatorname{wt}(s) = 2$, $\operatorname{wt}(\pi) = 3$, and set $J_3 := \begin{pmatrix} -1 & -1 \\ 1 & 1 \end{pmatrix} \in M_2(\mathbb{F}_3)$. Then for every $a \ge 1$:
   $$N_{3^a}(-1 + s; 1 + \pi) = -I + s(s^3 + \pi^2)^{(3^{a-1} - 1)/2} J_3 + O(\operatorname{wt} > 3^a - 1),$$
   and hence in $\mathbb{F}_3[\pi, t]$ ($\operatorname{wt}(t) = 2$, $\operatorname{wt}(\pi) = 3$),
   $$Q_{3^a}(-1 + t; 1 + \pi) = t(t^3 + \pi^2)^{(3^{a-1} - 1)/2} + O(\operatorname{wt} > 3^a - 1).$$
   Furthermore, for every $a \ge 2$, at $x = -\eta_a^{-1} = -(1 + \pi)^{(3^a - 1)/2}$ in $\mathbb{F}_3[\pi]/(\pi^{2 \cdot 3^{a-1}})$,
   $$N_{3^a}(-\eta_a^{-1}; 1 + \pi) = -I + \pi^{3^{a-1}}\begin{pmatrix} 1 & 0 \\ 1 & 2 \end{pmatrix} + \pi^{3^{a-1} + 1}\begin{pmatrix} 1 & 1 \\ 0 & 2 \end{pmatrix} + O(\pi^{3^{a-1} + 2}),$$
   so $v_\pi\bigl(Q_{3^a}(-1; \zeta_{3^a})\bigr) = 3^{a-1} + 1 < 2 \cdot 3^{a-1} = \phi(3^a)$, and in particular $Q_{3^a}(-1; \zeta_{3^a}) \neq 0$.
2. **(Case $p = 5$.)** Equip $\mathbb{F}_5[\pi, s]$ with the grading $\operatorname{wt}(s) = 4$, $\operatorname{wt}(\pi) = 5$, and set $J_5 := \begin{pmatrix} 3 & 1 \\ 1 & 2 \end{pmatrix} \in M_2(\mathbb{F}_5)$. Then for every $a \ge 1$:
   $$N_{5^a}(1 + s; 1 + \pi) = 3I + s^2(s^5 + \pi^4)^{(5^{a-1} - 1)/2} J_5 + O(\operatorname{wt} > 2 \cdot 5^a - 2),$$
   and hence in $\mathbb{F}_5[\pi, t]$ ($\operatorname{wt}(t) = 4$, $\operatorname{wt}(\pi) = 5$),
   $$Q_{5^a}(1 + t; 1 + \pi) = t^2(t^5 + \pi^4)^{(5^{a-1} - 1)/2} + O(\operatorname{wt} > 2 \cdot 5^a - 2).$$

*Proof.*
**(1) Weighted expansion for $p = 3$.** We induct on $a \ge 1$ in $\mathbb{F}_3[\pi, s]$.
- *Base case $a = 1$:* Direct multiplication gives $N_3(-1 + s; 1) = \begin{pmatrix} -1 - s & -s + s^2 \\ s & -1 + s \end{pmatrix} = -I + s J_3 + O(\operatorname{wt} \ge 4)$, while any $\pi$-dependent term has $\operatorname{wt} \ge 3 > 2 = 3^1 - 1$.
- *Inductive step $a - 1 \to a$ ($a \ge 2$):* Set $L := 3^{a-1}$ and $A_b(s) := N_{3^b}(-1 + s; 1 + \pi)$. Partitioning the $3L$ factors into $3$ blocks of length $L$ and using $(1 + \pi)^{kL} = 1 + k\pi^L + k(k-1)\pi^{2L}/2$ gives
  $$A_a(s) = \prod_{k = 2}^{0} A_{a-1}\bigl(s + k(-1 + s)\pi^L + O(\pi^{2L})\bigr).$$
  Write $A_{a-1}(s) = -I + E$ with $\operatorname{wt}(E) = L - 1$, and expand each factor by Hasse derivatives in $s$: $A_{a-1}(s + \Delta) = -I + E + \sum_{r \ge 1} \Delta^r D_s^{(r)} E$, where $\operatorname{wt}(\Delta) = 3L$. Since $D_s^{(r)}$ lowers weight by at most $2r$, every term with $r \ge 1$ has
  $$\operatorname{wt}\bigl(\Delta^r D_s^{(r)} E\bigr) \ge 3Lr + (L - 1) - 2r = (3L - 1) + (3r - 2)L - 2r \ge (3L - 1) + 7r - 6 > 3L - 1$$
  (as $L \ge 3$ and $r \ge 1$). Therefore $A_a(s) = A_{a-1}(s)^3 + O(\operatorname{wt} > 3L - 1)$. In characteristic $3$, $A_{a-1}^3 = (-I + E)^3 = -I + E^3$, and Cayley–Hamilton ($E^2 = \tau E - \delta I$) gives $E^3 = (\tau^2 - \delta)E - \tau\delta I$, where:
  - by Lemma P334 (3), $\tau = \operatorname{tr}(E) = \operatorname{tr}(A_{a-1}) - 1 \equiv (-1 + s)^{L/3} \pi^{2L/3} \equiv -\pi^{2L/3} \pmod{\operatorname{wt} > 2L}$ (weight $2L$);
  - by `v234` Lemma P309 (b), $\det(A_{a-1}) = -(-1 + s)^L(1 + \pi)^{L(L-1)/2} = (1 - s^L)(1 + \pi^L)^{(L-1)/2} = 1 - s^L + O(\pi^L)$, where $\operatorname{wt}(\pi^L) = 3L > 2L = \operatorname{wt}(s^L)$;
  - hence $\delta = \det(E) = 1 + \operatorname{tr}(A_{a-1}) + \det(A_{a-1}) \equiv \tau - s^L = -(s^L + \pi^{2L/3}) + O(\operatorname{wt} > 2L) = -(s^3 + \pi^2)^{L/3} + O(\operatorname{wt} > 2L)$.
  Since $\operatorname{wt}(\tau^2) = 4L > 2L$ and $\operatorname{wt}(\tau\delta) = 4L > 3L - 1$, we obtain
  $$E^3 = (s^3 + \pi^2)^{L/3} \cdot s(s^3 + \pi^2)^{(L/3 - 1)/2} J_3 + O(\operatorname{wt} > 3L - 1) = s(s^3 + \pi^2)^{(L - 1)/2} J_3 + O(\operatorname{wt} > 3^a - 1),$$
  completing the induction. Setting $x = \eta_a^{-1}(-1 + t) = (1 + \pi)^{(3^a - 1)/2}(-1 + t) = -1 + t + O(\operatorname{wt} \ge 3)$ gives $s = t + O(\operatorname{wt} \ge 3)$, and since $Q_{3^a}(-1 + t; 1 + \pi) = \frac{\eta_a}{-1 + t} T_{3^a}(x; 1 + \pi) = (-1 + O(\operatorname{wt} \ge 2)) \cdot (-t(t^3 + \pi^2)^{(3^{a-1}-1)/2} + O(\operatorname{wt} > 3^a - 1))$, we get $Q_{3^a}(-1 + t; 1 + \pi) = t(t^3 + \pi^2)^{(3^{a-1}-1)/2} + O(\operatorname{wt} > 3^a - 1)$.

- *Exact valuation at $u = -1$ ($a \ge 2$):* We induct on $a \ge 2$ in $\mathbb{F}_3[\pi]/(\pi^{2 \cdot 3^{a-1}})$. The base case $a = 2$ ($m = 9$) is verified directly (Check 2): $N_9(-\eta_2^{-1}; 1 + \pi) = -I + \pi^3 \begin{pmatrix} 1 & 0 \\ 1 & 2 \end{pmatrix} + \pi^4 \begin{pmatrix} 1 & 1 \\ 0 & 2 \end{pmatrix} + O(\pi^5)$. For $a \ge 3$, set $L := 3^{a-1} \ge 9$ and $x_0 := -\eta_{a-1}^{-1} = -(1 + \pi)^{(L - 1)/2}$; then $-\eta_a^{-1} = -(1 + \pi)^{(3L - 1)/2} = x_0 (1 + \pi)^L = x_0(1 + \pi^L)$. In $\mathbb{F}_3[\pi]/(\pi^{2L})$, the three blocks of $N_{3L}(x_0 q^L; q)$ are $N_L(x_0 q^{3L}; q) \cdot N_L(x_0 q^{2L}; q) \cdot N_L(x_0 q^L; q) \equiv M_0 (M_0 - \pi^L M_1)(M_0 + \pi^L M_1) \equiv M_0^3 + \pi^L M_0 [M_0, M_1] \pmod{\pi^{2L}}$, where $M_0 = N_L(x_0; q) = -I + E$ and $M_1 = x_0 \frac{\partial N_L}{\partial x}\big|_{x = x_0}$. By the weighted expansion above (at $s = x_0 + 1 = O(\pi)$), $v_\pi(M_1) \ge 2 \cdot \frac{L/3 - 1}{2} = \frac{L}{3} - 1$, while by the induction hypothesis $v_\pi(E) = \frac{L}{3}$, so $v_\pi(\pi^L M_0 [M_0, M_1]) = v_\pi(\pi^L M_0 [E, M_1]) \ge L + \frac{L}{3} + (\frac{L}{3} - 1) = \frac{5L}{3} - 1 \ge L + 5 > L + 1$ (since $L \ge 9$). Meanwhile $M_0^3 = -I + (\tau_0^2 - \delta_0)E - \tau_0\delta_0 I$ with $\tau_0 = \operatorname{tr}(M_0) - 1$. In the sum formula of Lemma P334 (3) for $\tau_0$ at $m = L \ge 9$: every index $i \neq L/3$ has $v_3(i) \le a - 3$, hence valuation $\ge L - L/9 = \frac{2L}{3} + \frac{2L}{9} \ge \frac{2L}{3} + 2$; at $i = L/3$, $\frac{1 - q^L}{1 - q^{L/3}} = \pi^{2L/3}$ exactly, $x_0^{L/3} = -(1 + \pi^{L/3})^{(L-1)/2} = -1 + O(\pi^{L/3})$ and $q^{i^2 - i} = 1 + O(\pi^{L/3})$ have no $\pi^1$ term (since $L/3 \ge 3$), and the palindromic polynomial $P(q) := \begin{bmatrix} 2L/3 - 1 \\ L/3 - 1 \end{bmatrix}_q$ of degree $D = (L/3 - 1)(L/3) \equiv 0 \pmod 3$ satisfies $2P'(1) = D P(1) \equiv 0 \pmod 3$, so $P(1 + \pi) = 1 + O(\pi^2)$. Hence $\tau_0 = -\pi^{2L/3} + O(\pi^{2L/3 + 2})$. Moreover $\det(M_0) = (-x_0)^L q^{L(L-1)/2} = q^{L(L-1)} = (1 + \pi^L)^{L-1} \equiv 1 - \pi^L \pmod{\pi^{2L}}$, so $\delta_0 = 1 + (1 + \tau_0) + \det(M_0) = \tau_0 - \pi^L = -\pi^{2L/3} + O(\pi^{2L/3 + 2})$ (as $L \ge 2L/3 + 3$ for $L \ge 9$) and $v_\pi(\tau_0\delta_0) = \frac{4L}{3} \ge L + 3 > L + 1$. Thus $M_0^3 = -I + \pi^{2L/3} E + O(\pi^{L+2}) = -I + \pi^L \begin{pmatrix} 1 & 0 \\ 1 & 2 \end{pmatrix} + \pi^{L+1} \begin{pmatrix} 1 & 1 \\ 0 & 2 \end{pmatrix} + O(\pi^{L+2})$, giving $v_\pi(T_{3^a}(-\eta_a^{-1}; 1+\pi)) = L + 1 = 3^{a-1} + 1$. Since $Q_{3^a}(-1; \zeta_{3^a}) = -\eta_a T_{3^a}(-\eta_a^{-1}; \zeta_{3^a})$ and $3^{a-1} + 1 < 2 \cdot 3^{a-1} = \phi(3^a)$, we obtain $v_\pi(Q_{3^a}(-1; \zeta_{3^a})) = 3^{a-1} + 1$ in $\mathbb{Z}[\zeta_{3^a}]$.

**(2) Weighted expansion for $p = 5$.** We induct on $a \ge 1$ in $\mathbb{F}_5[\pi, s]$ ($\operatorname{wt}(s) = 4, \operatorname{wt}(\pi) = 5$).
- *Base case $a = 1$:* Evaluating at $\pi = 0$ modulo $5$ gives $S_5(1+s; 1) \equiv 3 + 3s^2$, $T_5(1+s; 1) \equiv s^2 + s^3$, $S_4(1+s; 1) \equiv s^2$, $T_4(1+s; 1) \equiv 3 + 2s^2$, i.e. $N_5(1+s; 1) = 3I + s^2 J_5 + O(s^3)$. The only monomials of weight $\le 8$ involving $\pi$ are $\pi^1$ ($\operatorname{wt} = 5$), whose coefficient in $N_5(1; 1 + \pi)$ is $\frac{\partial N_5}{\partial q}(1; 1)$: directly from Lemma P309 (a), $S_5'(1; 1) = 10 + 15 = 25$, $T_5'(1; 1) = 9 + 6 = 15$, $S_4'(1; 1) = 6 + 4 = 10$, $T_4'(1; 1) = 5$, all $\equiv 0 \pmod 5$. Hence $N_5(1+s; 1+\pi) = 3I + s^2 J_5 + O(\operatorname{wt} \ge 9)$.
- *Inductive step $a - 1 \to a$ ($a \ge 2$):* Set $L := 5^{a-1}$ and $A_b(s) := N_{5^b}(1 + s; 1 + \pi) = 3I + E$ with $\operatorname{wt}(E) = 2L - 2$; the target weight at level $a$ is $W_{\mathrm{target}} := 2 \cdot 5^a - 2 = 10L - 2$. Expanding $A_a(s) = \prod_{k = 4}^{0} A_{a-1}\bigl(s + k(1+s)\pi^L + O(\pi^{2L})\bigr)$ via Hasse derivatives in $s$, each term $\delta_r := ((1+s)\pi^L)^r D_s^{(r)} E$ ($r \ge 1$) has weight $\ge 5Lr + (2L - 2) - 4r = (5r + 2)L - (4r + 2)$. For every $r \ge 2$, $\operatorname{wt}(\delta_r) \ge 12L - 10 > 10L - 2$ (as $L \ge 5$). Thus $A_a(s) \equiv \prod_{k = 4}^{0} (3I + E + k\delta_1) \pmod{\operatorname{wt} > 10L - 2}$ with $\operatorname{wt}(\delta_1) \ge 7L - 6$. Expanding this $5$-fold product in powers of $E$ and $\delta_1$:
  - any term with $\ge 2$ copies of $\delta_1$ has weight $\ge 2(7L - 6) = 14L - 12 > 10L - 2$;
  - any term with $1$ copy of $\delta_1$ and $\ge 3$ copies of $E$ has weight $\ge 3(2L - 2) + (7L - 6) = 13L - 12 > 10L - 2$;
  - the terms with $1$ copy of $\delta_1$ and $0, 1$, or $2$ copies of $E$ vanish identically modulo $5$ by the elementary sums over $\{0, 1, 2, 3, 4\}$:
    $$\sum_{k=0}^{4} k = 10 \equiv 0, \qquad \sum_{0 \le i < j \le 4} i = 10 \equiv 0, \qquad \sum_{0 \le j < i \le 4} i = 30 \equiv 0,$$
    $$\sum_{0 \le k_3 < k_2 < k_1 \le 4} k_3 = 5 \equiv 0, \qquad \sum_{0 \le k_3 < k_2 < k_1 \le 4} k_2 = 20 \equiv 0, \qquad \sum_{0 \le k_3 < k_2 < k_1 \le 4} k_1 = 35 \equiv 0 \pmod 5.$$
  Therefore $A_a(s) = A_{a-1}(s)^5 + O(\operatorname{wt} > 10L - 2)$. In characteristic $5$, $A_{a-1}^5 = (3I + E)^5 = 3I + E^5$, and Cayley–Hamilton ($E^2 = \tau E - \delta I$) gives $E^5 = (\tau^4 - 3\tau^2\delta + \delta^2) E - (\tau^3 - 2\tau\delta)\delta I \equiv (\tau^2 - 4\delta)^2 E - (\tau^3 - 2\tau\delta)\delta I \pmod 5$. Here:
  - by Lemma P334 (3), $\tau = \operatorname{tr}(E) = \operatorname{tr}(A_{a-1}) - 1 \equiv (2 + 3s^{L/5} + s^{2L/5})\pi^{4L/5} \equiv 2\pi^{4L/5} \pmod{\operatorname{wt} > 4L}$ (weight $4L$);
  - by `v234` Lemma P309 (b), $\det(A_{a-1}) = -(1 + s)^L(1 + \pi)^{L(L-1)/2} = -1 - s^L + O(\pi^L)$, where $\operatorname{wt}(\pi^L) = 5L > 4L = \operatorname{wt}(s^L)$;
  - hence $\delta = \det(E) = 9 - 3\operatorname{tr}(A_{a-1}) + \det(A_{a-1}) \equiv 1 + 2\tau + \det(A_{a-1}) \equiv 4\pi^{4L/5} - s^L = -(s^5 + \pi^4)^{L/5} + O(\operatorname{wt} > 4L)$.
  Since $\operatorname{wt}(\tau^2) = 8L > 4L$ and $\operatorname{wt}((\tau^3 - 2\tau\delta)\delta) \ge 12L > 10L - 2$, we obtain $(\tau^2 - 4\delta)^2 = (s^5 + \pi^4)^{2L/5} + O(\operatorname{wt} > 8L)$ and
  $$E^5 = (s^5 + \pi^4)^{2L/5} \cdot s^2(s^5 + \pi^4)^{(L/5 - 1)/2} J_5 + O(\operatorname{wt} > 10L - 2) = s^2(s^5 + \pi^4)^{(L - 1)/2} J_5 + O(\operatorname{wt} > 2 \cdot 5^a - 2).$$
  Finally, substituting $x = \eta_a^{-1}(1 + t) = 1 + t + O(\operatorname{wt} \ge 5)$ gives $s = t + O(\operatorname{wt} \ge 5)$, and $Q_{5^a}(1 + t; 1 + \pi) = \frac{\eta_a}{1 + t} T_{5^a}(x; 1 + \pi) = t^2(t^5 + \pi^4)^{(5^{a-1} - 1)/2} + O(\operatorname{wt} > 2 \cdot 5^a - 2)$. $\square$

---

## 3. Complete proof of Observation M97 for all odd prime powers

**Theorem 267 (proved, given `v234` Theorem 245, Corollary 99, and Lemmas P334–P335).** Let $m = p^a$ be any odd prime power ($p \ge 3$ prime, $a \ge 1$) and $\zeta$ a primitive $m$-th root of unity. Then
$$\gcd\bigl(Q_m(u; \zeta),\, Q_m^*(u; \zeta)\bigr) = \begin{cases} u + 1 & m = 3, \\ (u - \eta)(u - \eta^{-1}) & p = 5, \\ 1 & p \ge 7\text{ or } (p = 3,\; a \ge 2). \end{cases}$$
Consequently, both Observation M97(a) and Observation M97(b) of `v234` hold unconditionally for every odd prime power $m = p^a$: on $|z| = 1$ with $|w| < 1$, $A(h/m; z) = 0$ if and only if $p = 5$ and either ($z = 1$, $h \equiv \pm 2 \pmod 5$) or ($z = \zeta$, $h \equiv \pm 1 \pmod 5$).

*Proof.* The case $m = 3$ is direct ($Q_3(u) = 1 + u$, with unique root $u = -1$ giving $z^3 = -1$, $|w| = 1$, outside $|w| < 1$). For all remaining prime powers $m = p^a$, let $\mathfrak{p} = (1 - \zeta)$ be the unique prime ideal of $\mathbb{Z}[\zeta]$ above $p$ ($v_\pi(p) = \phi(p^a)$).

- **Case 1: $p \ge 7$ ($a \ge 1$).** By Lemma P334 (2) with $r = 1$, $Q_m(u) \equiv (1 + 4u)^d \pmod{\mathfrak{p}}$ and $Q_m^*(u) \equiv (u + 4)^d \pmod{\mathfrak{p}}$ where $d = (p^a - 1)/2$. Note that $4^d = 2^{p^a - 1} \equiv 1 \pmod p$, so $(1 + 4u)^d$ is monic modulo $p$, matching the monicity of $Q_m, Q_m^* \in \mathbb{Z}[\zeta][u]$. Therefore
  $$\operatorname{Res}_u\bigl(Q_m, Q_m^*\bigr) \equiv \operatorname{Res}_u\bigl((1 + 4u)^d,\, (u + 4)^d\bigr) = \pm 15^{d^2} \pmod{\mathfrak{p}}.$$
  Since $p \ge 7$, $p \nmid 15$, so $\operatorname{Res}_u(Q_m, Q_m^*) \neq 0$, hence $\gcd(Q_m, Q_m^*) = 1$.

- **Case 2: $p = 3$, $a \ge 2$.** Suppose for contradiction that $u_0 \in \overline{\mathbb{Q}}$ is a common root of $Q_m(u)$ and $Q_m^*(u)$, so both $u_0$ and $u_0^{-1}$ are roots of $Q_m(u)$. Fix an extension of $v_\pi$ to $\overline{\mathbb{Q}}_3$. Since $Q_m(u) \equiv (1 + u)^d \pmod{\mathfrak{p}}$, every root of $Q_m$ satisfies $u = -1 + t$ with $v_\pi(t) > 0$. In $\mathbb{Z}[\zeta]$, $v_\pi(3) = 2 \cdot 3^{a-1}$, whose weight under $\operatorname{wt}(t) = 2$, $\operatorname{wt}(\pi) = 3$ is $6 \cdot 3^{a-1} = 2 \cdot 3^a > 3^a - 1$, so Lemma P335 (1) determines the exact $\pi$-adic Newton polygon of $Q_m(-1 + t)$ over $\mathbb{Q}_3(\zeta)$:
  - for $i \ge 1$, the lower convex hull of $\{(i, v_\pi(c_i))\}$ is the single segment from $(1, 3^{a-1} - 1)$ to $(d, 0)$ of slope $-2/3$, with edge polynomial $(X + 1)^{(3^{a-1} - 1)/2}$ where $X = (t/\pi^{2/3})^3$;
  - at $i = 0$, $v_\pi(Q_m(-1)) = 3^{a-1} + 1$, giving a second segment from $(0, 3^{a-1} + 1)$ to $(1, 3^{a-1} - 1)$ of slope $-2$.
  Thus $Q_m(-1 + t)$ has a unique root with $v_\pi(t) = 2$, and $(3^a - 3)/2$ roots with $v_\pi(t) = 2/3$, each satisfying $t^3 / \pi^2 \equiv -1$ in the residue field $\overline{\mathbb{F}}_3$. Writing $u_0 = -1 + t_0$, its reciprocal is $u_0^{-1} = -1 + t_0'$ where $t_0' = -t_0/(1 - t_0) = -t_0 + O(t_0^2)$, so $v_\pi(t_0') = v_\pi(t_0)$.
  - If $v_\pi(t_0) = 2$, then $u_0$ and $u_0^{-1}$ are both the unique root of slope $2$, forcing $u_0 = u_0^{-1} = -1$, contradicting $Q_m(-1) \neq 0$ (since $v_\pi(Q_m(-1)) = 3^{a-1} + 1 < \infty$).
  - If $v_\pi(t_0) = 2/3$, then both $t_0$ and $t_0' = -t_0 + O(t_0^2)$ satisfy $(t/\pi^{2/3})^3 \equiv -1$, which gives $(t_0'/\pi^{2/3})^3 \equiv -(t_0/\pi^{2/3})^3 \equiv +1 \equiv -1 \pmod{\mathfrak{M}}$, contradicting $2 \not\equiv 0 \pmod 3$.
  Hence $\gcd(Q_{3^a}, Q_{3^a}^*) = 1$.

- **Case 3: $p = 5$, $a \ge 1$.** For $a = 1$, $Q_5(u) = (u - \eta)(u - \eta^{-1})$ directly. For $a \ge 2$, we already know by `v234` Corollary 99 (c) that $x = 1$ and $x = \zeta^{-1}$ are roots of $T_m(x; \zeta) = 0$, so $u = \eta$ and $u = \eta^{-1}$ are distinct roots of both $Q_m$ and $Q_m^*$. In $\mathbb{Z}[\zeta]$, $v_\pi(5) = 4 \cdot 5^{a-1}$, whose weight under $\operatorname{wt}(t) = 4$, $\operatorname{wt}(\pi) = 5$ is $4 \cdot 5^a > 2 \cdot 5^a - 2$, so Lemma P335 (2) gives the exact Newton polygon of $Q_m(1 + t)$ for $i \ge 2$: a single segment from $(2, 2(5^{a-1} - 1))$ to $(d, 0)$ of slope $-4/5$, with edge polynomial $(X + 1)^{(5^{a-1} - 1)/2}$ where $X = (t/\pi^{4/5})^5$, while $v_\pi(c_0) \ge 2 \cdot 5^{a-1}$ and $v_\pi(c_1) \ge 2 \cdot 5^{a-1} - 1$ (since both have weight $> 2 \cdot 5^a - 2$). Hence $Q_m(1 + t)$ has **exactly $2$** roots with $v_\pi(t) > 4/5$, and $(5^a - 5)/2$ roots with $v_\pi(t) = 4/5$ satisfying $t^5/\pi^4 \equiv -1$. Because $\eta = (1 + \pi)^{(5^a + 1)/2} \equiv 1 + 3\pi \pmod{\pi^2}$ and $\eta^{-1} \equiv 1 - 3\pi \pmod{\pi^2}$, the two known roots $u = \eta, \eta^{-1}$ have $v_\pi(t) = 1 > 4/5$, so they account for **all** roots of valuation $> 4/5$. Any other common root $u_0 = 1 + t_0$ of $Q_m$ and $Q_m^*$ must therefore have $v_\pi(t_0) = 4/5$; its reciprocal $u_0^{-1} = 1 + t_0'$ has $t_0' = -t_0/(1 + t_0) = -t_0 + O(t_0^2)$, forcing $(t_0'/\pi^{4/5})^5 \equiv -(t_0/\pi^{4/5})^5 \equiv +1 \equiv -1 \pmod{\mathfrak{M}}$, contradicting $2 \not\equiv 0 \pmod 5$. Thus $\gcd(Q_{5^a}, Q_{5^a}^*) = (u - \eta)(u - \eta^{-1})$.

Finally, by Lemma P334 (1), every unit-circle zero of $A(h/m; z)$ with $|w| < 1$ corresponds to a root of $\gcd(Q_m, Q_m^*)$ on $|u| = 1$, leaving only $u \in \{\eta, \eta^{-1}\}$ ($z \in \{1, \zeta\}$) for $p = 5$, where `v234` Corollary 99 (c) determines the exact residue classes of $h \bmod 5$. $\square$

---

## 4. Observation M97(b) for all $5 \nmid m$, composite families, and exact certification to $m \le 501$

**Theorem 268 (proved, given `v234` Lemma P310, Theorem 245, Corollary 99, and Lemma P334).** Let $m \ge 3$ be odd and $\zeta$ a primitive $m$-th root of unity.
1. **(Observation M97(b) for all $5 \nmid m$, and nonvanishing at $-\zeta^j$ for all $3 \nmid m$.)**
   - If $5 \nmid m$ (prime or composite), then $T_m(\zeta^j; \zeta) \neq 0$ for every $j \in \mathbb{Z}$; hence $W_j = A(h/m; \zeta^j) \neq 0$ for every $j \in \mathbb{Z}/m\mathbb{Z}$.
   - If $3 \nmid m$ (prime or composite), then $T_m(-\zeta^j; \zeta) \neq 0$ for every $j \in \mathbb{Z}$; in particular $Q_m(-1; \zeta) \neq 0$.
2. **(Composite family $m = 5 p^a$.)** For every prime $p \ge 7$ and every $a \ge 1$, $\gcd(Q_{5p^a}(u; \zeta), Q_{5p^a}^*(u; \zeta)) = (u - \eta)(u - \eta^{-1})$. Hence both Observation M97(a) and Observation M97(b) hold unconditionally for all $m = 5p^a$.
3. **(Composite family $m = 3 p^a$.)** For every prime $p \ge 7$ and every $a \ge 1$, $\gcd(Q_{3p^a}(u; \zeta), Q_{3p^a}^*(u; \zeta))$ divides $u + 1$. Since $u = -1$ corresponds to $x^m = -1$ ($|w| = 1$), Observation M97(a) holds unconditionally for all $m = 3p^a$.
4. **(General lifting criterion.)** Let $r \ge 3$ be odd, $p \ge 7$ a prime with $p \nmid r$, and $\mathfrak{p}$ a prime ideal of $\mathbb{Z}[\zeta_r]$ above $p$. Write $e_r := 2$ if $5 \mid r$ and $e_r := 0$ otherwise. If $\deg \gcd_{(\mathbb{Z}[\zeta_r]/\mathfrak{p})[u]}(Q_r, Q_r^*) = e_r$ and $\gcd_{(\mathbb{Z}[\zeta_r]/\mathfrak{p})[u]}(Q_r, u^r + 4) = \gcd_{(\mathbb{Z}[\zeta_r]/\mathfrak{p})[u]}(Q_r, 1 + 4u^r) = 1$, then $(\bigstar)$ holds for $m = p^a r$ for **every** $a \ge 1$.

*Proof.*
(1) For any $j \in \mathbb{Z}$, if $T_m(x; \zeta) = 0$ at some $x \in \mathbb{Q}(\zeta)$, then $\operatorname{tr} N_m(x; \zeta) = 1$ and $\det N_m(x; \zeta) = -x^m$ give $S_m(x; \zeta)(1 - S_m(x; \zeta)) = -x^m$, i.e.
$$\bigl(2 S_m(x; \zeta) - 1\bigr)^2 = 1 + 4 x^m.$$
- Taking $x = \zeta^j$ gives $x^m = 1$, so $(2S_m(\zeta^j; \zeta) - 1)^2 = 5$, hence $\sqrt{5} \in \mathbb{Q}(\zeta_m)$. Since $5 \nmid m$, the prime $5$ is unramified in $\mathbb{Q}(\zeta_m)$ whereas $5$ ramifies in $\mathbb{Q}(\sqrt{5})$, contradiction. (Equivalently, from $N_m(\zeta^j; \zeta) = C_j N_m(1; \zeta) C_j^{-1}$ with $C_j = N_j(1; \zeta)$, one reads $T_m(\zeta^j; \zeta) = (\det C_j)^{-1}(\alpha S_j^2 + (1 - 2\delta) S_j T_j - \alpha^{-1} T_j^2)$ where $\alpha = T_m(1; \zeta) = \pm \zeta^k$ and $\delta = S_m(1; \zeta) \in \{0, 1\}$, yielding the same quadratic irrationality $\alpha S_j / T_j \in \mathbb{Q}(\sqrt{5}) \setminus \mathbb{Q}$.) By `v234` Theorem 245 (c), $W_{-j} = A(h/m; \zeta^{-j}) \neq 0$ for all $j$.
- Taking $x = -\zeta^j$ gives $x^m = -1$, so $(2S_m(-\zeta^j; \zeta) - 1)^2 = -3$, hence $\sqrt{-3} \in \mathbb{Q}(\zeta_m)$, contradicting unramifiedness of $3$ in $\mathbb{Q}(\zeta_m)$ whenever $3 \nmid m$.

(4) Let $m = p^a r$ ($p \ge 7$, $p \nmid r$), and extend $\mathfrak{p}$ to a prime ideal $\mathfrak{P} \mid \mathfrak{p}$ of $\mathbb{Z}[\zeta_m]$ (with $\mathbb{Z}[\zeta_m]/\mathfrak{P} = \mathbb{Z}[\zeta_r]/\mathfrak{p} =: k$). By Lemma P334 (2), in $k[u]$:
$$Q_m \equiv (1 + 4u^r)^{(p^a - 1)/2} Q_r, \qquad Q_m^* \equiv (u^r + 4)^{(p^a - 1)/2} Q_r^* \pmod{\mathfrak{P}}.$$
Since $p \ge 7$, $p \nmid 15$, so $\gcd(1 + 4u^r, u^r + 4) = 1$ in $k[u]$. The hypotheses $\gcd(Q_r, u^r + 4) = 1$ and $\gcd(Q_r, 1 + 4u^r) = 1$ (which by reciprocality also gives $\gcd(Q_r^*, 1 + 4u^r) = \gcd(Q_r^*, u^r + 4) = 1$) therefore imply
$$\gcd_{k[u]}\bigl(Q_m, Q_m^*\bigr) = \gcd_{k[u]}\bigl(Q_r, Q_r^*\bigr),$$
which has degree $e_r$.
- If $5 \nmid r$ ($e_r = 0$): then $\operatorname{Res}_u(Q_m, Q_m^*) \not\equiv 0 \pmod{\mathfrak{P}}$, so $\gcd(Q_m, Q_m^*) = 1$ in $\mathbb{Q}(\zeta_m)[u]$.
- If $5 \mid r$ ($e_r = 2$): by `v234` Corollary 99 (c), $F_m(u) := (u - \eta_m)(u - \eta_m^{-1}) \in \mathbb{Z}[\zeta_m][u]$ is monic and divides both $Q_m$ and $Q_m^*$ in $\mathbb{Z}[\zeta_m][u]$. Writing $\widetilde{Q}_m := Q_m / F_m \in \mathbb{Z}[\zeta_m][u]$ (monic, $\widetilde{Q}_m(0) = 1$), we have $\widetilde{Q}_m^* = Q_m^* / F_m$ and $\deg \gcd_{k[u]}(\widetilde{Q}_m, \widetilde{Q}_m^*) = \deg \gcd_{k[u]}(Q_m, Q_m^*) - \deg F_m = 2 - 2 = 0$. Hence $\operatorname{Res}_u(\widetilde{Q}_m, \widetilde{Q}_m^*) \not\equiv 0 \pmod{\mathfrak{P}}$, so $\gcd(Q_m, Q_m^*) = F_m$.

(2) Apply (4) with $r = 5$: $Q_5(u; \zeta_5) = (u - \eta_5)(u - \eta_5^{-1})$ has degree $2 = e_5$ and roots satisfying $u^5 = 1$, where $1 + 4u^5 = u^5 + 4 = 5 \not\equiv 0 \pmod p$ for every $p \ge 7$.

(3) Apply the same reduction with $r = 3$: $Q_3(u; \zeta_3) = u + 1$ has unique root $u = -1$, where $1 + 4(-1)^3 = -3 \not\equiv 0 \pmod p$ and $(-1)^3 + 4 = 3 \not\equiv 0 \pmod p$ for every $p \ge 7$. Thus $\gcd_{k[u]}(Q_{3p^a}, Q_{3p^a}^*) = u + 1$ (degree $1$). Because $Q_{3p^a}, Q_{3p^a}^*$ are monic, any common divisor $G \in \mathbb{Z}[\zeta_{3p^a}][u]$ in characteristic $0$ has $\deg G \le 1$, and its root (if $\deg G = 1$) must be fixed by $u \mapsto u^{-1}$ and congruent to $-1 \pmod{\mathfrak{P}}$, forcing $G(u) = u + 1$. $\square$

**Corollary 109 (proved, computer-assisted via exact finite-field arithmetic, given Lemma P334 and Theorems 267–268).** For every odd integer $m$ with $3 \le m \le 501$ (all $250$ odd orders, covering $51{,}032$ primitive fractions $h/m$) and every primitive $m$-th root of unity $\zeta$, $(\bigstar)$ holds unconditionally. In particular, both Observation M97(a) and Observation M97(b) of `v234` hold unconditionally for all odd $3 \le m \le 501$.

*Proof.* Fix an odd $m \ge 5$, and set $F_m(u) := (u - \eta)(u - \eta^{-1})$ if $5 \mid m$ and $F_m(u) := 1$ if $5 \nmid m$; set $\widetilde{Q}_m := Q_m / F_m \in \mathbb{Z}[\zeta_m][u]$. As in the proof of Theorem 268 (4), $\widetilde{Q}_m$ and $\widetilde{Q}_m^*$ are monic in $\mathbb{Z}[\zeta_m][u]$. Let $p \equiv 1 \pmod m$ be a prime and $q \in \mathbb{F}_p^\times$ an element of exact order $m$ ($q^m \equiv 1$ and $q^{m/\ell} \not\equiv 1 \pmod p$ for every prime $\ell \mid m$). Because the cyclotomic polynomial $\Phi_m$ is irreducible over $\mathbb{Q}$, sending $\zeta_m \mapsto q$ defines a ring homomorphism $\varphi: \mathbb{Z}[\zeta_m] \to \mathbb{F}_p$, under which $\varphi(\operatorname{Res}_u(\widetilde{Q}_m, \widetilde{Q}_m^*)) = \operatorname{Res}_u(\varphi(\widetilde{Q}_m), \varphi(\widetilde{Q}_m^*))$. Hence $\deg \gcd_{\mathbb{F}_p[u]}(\varphi(Q_m), \varphi(Q_m^*)) = \deg F_m$ implies $\operatorname{Res}_u(\widetilde{Q}_m, \widetilde{Q}_m^*) \neq 0$ in $\mathbb{Z}[\zeta_m]$ (which, by irreducibility of $\Phi_m$, holds simultaneously for all $\phi(m)$ embeddings $\zeta_m \mapsto e^{2\pi i h/m}$), proving $(\bigstar)$. Check 5 of `psi_star/v246/proof_amplitude_zeros.py` finds such a certifying prime $p \equiv 1 \pmod m$ and exact order-$m$ element $q \in \mathbb{F}_p^\times$ for every odd $m \in [5, 501]$ in $0.67\text{ s}$. $\square$

---

## 5. Verification summary

Script `psi_star/v246/proof_amplitude_zeros.py` (output in `psi_star/v246/run_log.txt`, 5 checks, total runtime 1.69 s):

| Check | Statements verified | Scope & outcome |
|---|---|---|
| 1 | Lemma P334 | Real $Q_m$ (`max_imag = 7.67e-13`, `max_Tm_err = 1.63e-12`, exact symbolic $\mathbb{Z}[\zeta]$ check for $m \le 19$); 27 characteristic-$p$ Frobenius factorizations ($m \le 105$); 8 Lucas trace congruences |
| 2 | Lemma P335 | Weighted expansions for $N_{3^a}, Q_{3^a}$ ($a \le 4, m \le 81$) and $N_{5^a}, Q_{5^a}$ ($a \le 3, m \le 125$); exact $2 \times 2$ matrix expansion at $-\eta_a^{-1}$ with $v_\pi(Q_{3^a}(-1)) = 3^{a-1}+1$ ($a = 2, 3, 4$); mod-5 binomial sums $(5, 20, 35)$ |
| 3 | Theorem 267 | Resultant $\pm 15^{d^2} \not\equiv 0 \pmod p$ for $7 \le p \le 37$; floating-point cross-check of all unit-circle roots of $Q_m$ for prime powers $m \le 29$ (50 known roots, 0 extras) |
| 4 | Theorem 268 | Conjugation identity $N_m(\zeta^j; \zeta) = C_j N_m(1; \zeta) C_j^{-1}$ (`err = 3.32e-10`) and explicit $T_m(\zeta^j; \zeta)$ for $m \le 25$; Hensel checks for $3p, 5p$ ($p \le 23$) and 7 general lifting pairs |
| 5 | Corollary 109 | Exact $\mathbb{F}_p$ certification of $(\bigstar)$ for all 250 odd orders $3 \le m \le 501$ (51,032 fractions $h/m$, 8,511,350 roots of $T_m/x$) + 26 direct $A(h/m; z)$ checks |
