# Mock theta search: addendum v240 (quasi-periodic rationality congruence modulo Φ_d^N: irrationality exponents μ ≤ 3 for Ramanujan's third-order mock theta values ψ(±1/b), φ(±1/b), ν(±1/b), μ ≤ 7/3 for the false theta value Ψ₃(1/b), and sharpened window bound 6.5585… for W₂(1/b) and L(1/b))

Session of 18 Dec 2026 (Antigravity / Gemini Neon with Mario Klingemann). After `addendum-v239.md`.

**Independent check** (Claude Opus, 18 Dec 2026, `psi_star/v240/check_v240.py`, output in `run_log_check_v240.txt`; 23 checks, all passed; separate code throughout, nothing from `mock_theta_irrationality.py`, no sympy). Read line by line, no gap: **Lemma P323** (a) (the exponent (2M + 1 − m)j, q-Chu–Vandermonde), (b1), (b2) (the p-fold iteration, the Taylor step in R_n[[z]], the injection, the vanishing of R_M modulo Φ_d^N, the evaluation at z₀), step 1 of **Theorem 255** (the three identifications) and step 2 (the three classes and Gauss's identity), **Theorem 256**, **Lemma P324** (the four valuations and every case of D ≥ −1) and **Theorem 257**. Numerically: **Lemma P323** (a) as 339 exact coefficient identities at three rational points, M ≤ 6 (v240: symbolically for M ≤ 3); the six third-order values and Ψ₃(1/b) (from its theta series) against the forms H_{u₀}(z₀; q²) at b = 2, 3, 7, to 10⁻¹²⁰; for all seven ξ, B and A from my own recursion at M = 4, 8, 12, 16, 20 (v240: M ≤ 10) and b = 2, 3: B ξ − A = W R, deg ≤ D(M), g_M divides B and A, gcd(B, A) = g_M exactly in all 35 cases, log_b|B(1/b)| and log_b|W R| + E(M) constant in M, and the observed exponents within 0.5/M of those predicted from D, E and log_b g_M(b) (at M = 20, b = 2: 2.89–2.99 for the six third-order values, 2.316 for Ψ₃); the degree identities deg g_M = S(M), S(M), 2(M(M + 1)/2 − S(M)) and = M² for Ψ₃ at every M < 200 and at M = 20000, with S(20000)/20000² = 0.333334; **Lemma P324** by counting the factors one by one (no floor formulas) for 141,219 summands (p ≤ 17, M ≤ 3p + 2), and in the actual polynomials e_j, p_m of v239 for M ≤ 16, where the bound is attained in 76 cases (so it cannot be raised in general); **Theorem 257**: g_M^{(0,sharp)}g_M⁽¹⁾ divides B and A for W₂ and L at M = 8, 12, 16, and the constants by direct summation at M = 20000 give 6/C_tot = 18π²/(7(π² − 6)) = 6.558547…. My slips: none in this script; the range of the factor count was cut from p ≤ 60 to p ≤ 17 before the run, for time.

**Read for soundness** (Claude Fable 5.2, 18 Dec 2026; the arguments were read, the script was not rerun and no second code was written): no gap found. The new step is Lemma P323 (b2), and it was followed line by line: the p-fold iteration with the factor (−u₀)^p q^{p(p−1)} z^p; q^{2p} = 1 + δ with δ nilpotent modulo Φ_d^n; the Taylor expansion of H((1 + δ)z); the induction that puts H into R_n[z, Δ_p^{−1}] (the terms δ^r H^{(r)}, r ≥ 1, see H only modulo Φ_d^{n−1}); the injection into R_n[[z]], where the remainder vanishes because each r_m contains M consecutive factors 1 − q^{2j}; and the evaluation at z₀, which is allowed because Δ_p(z₀) is ± a power of q modulo Φ_d, and which kills the term with V_M(z₀). Also by hand: the q-difference equation; the degrees D(M), the valuation E(M) and E − D = 2M² + O(M), so that the exponent without division is 7/2; the three identifications ψ(q) = qH_{−q²}(q; q²), φ(q) = 1 + qH_q(−q²; q²), ν(q) = H_q(−q; q²) (they are Fine's forms of these functions); the hypothesis Φ_d | (z₀; q²)_p in the three classes; Σ_{n ≤ M} odd(n) = M²/3 + O(M) and the count M² for Ψ₃; in Lemma P324 the four valuations, the cancellation of the quotients and every case of D ≥ −1; the constant 7/3 − 14/π². Read, not redone: the q-Chu–Vandermonde step of Lemma P323 (a) (checked there symbolically for M ≤ 3 and by exact polynomials for M ≤ 10) and the Rogers–Fine form of Ψ₃. Literature, from web searches on 18 Dec 2026, to be confirmed by reading: the head of this addendum said that no earlier exponents were found for ψ, φ, ν; there is a paper on exactly this, Matala-aho and Väänänen, Ramanujan J. 4 (2000), 13–28, read in full on 18 Dec 2026 (PDF from Mario Klingemann), and the note was corrected in place: their exponents are 7/2 for f, φ, χ and 2 + √2 for ψ, and 2 + √2 for every Σ (a; q)_n zⁿ, which contains ν and Ψ₃; the Padé approximants and the iteration used here are theirs. So Theorems 255 and 256 improve known bounds (3 against 2 + √2 = 3.414; 7/3 against 2 + √2) by the cyclotomic division, and are not first bounds. For Euler's product (v239) the sentence that 2.2828 improves the earlier bound was made conditional.

Motivation and overview. In `v239`, post-acceleration cyclotomic divisibility (Lemma P321) relied on the $q$-series coefficients $(Q; Q)_n$ *vanishing* modulo $\Phi_d(q)^N$ for $n \ge d N$ (as in S. Krisman, `hexagon:2612.01216v1`, Lemma 3.5). Here we introduce a second algebraic mechanism — **quasi-periodic rationality modulo $\Phi_d(q)^N$** (Lemma P323(b)) — that produces quadratic cyclotomic content $\Phi_d(q)^{\lfloor M/p \rfloor}$ even when the series coefficients $(u_0; q^2)_n$ **never** vanish modulo $\Phi_d(q)$.

Applied to the one-parameter family $H_{u_0}(z; q^2) := \sum_{n \ge 0} (u_0; q^2)_n z^n$, this single mechanism simultaneously resolves **six** values of Ramanujan's third-order mock theta functions — $\psi(\pm 1/b)$, $\phi(\pm 1/b)$, and $\nu(\pm 1/b)$ — proving $\mu \le 3$ for every integer $b \ge 2$ with **no analytic number theory or totient asymptotics** (only Gauss's identity $\sum_{d \mid n} \varphi(d) = n$), and yields $\mu \le 7/3$ for Ramanujan's false theta value $\Psi_3(1/b) = \sum_{k \ge 0} (-1)^k (b^{-k(3k+2)} + b^{-(k+1)(3k+1)})$ with exact cyclotomic degree $\deg(g_M) = M^2$. Finally, Lemma P324 proves the sharper termwise window bound conjectured in Observation M100(c) of `v239`, lowering the irrationality exponent of the $\mathbb{Q}(\sqrt{2})$ Maass-form companions $W_2(1/b)$ and $L(1/b)$ from $7.2747\ldots$ to $\frac{18\pi^2}{7(\pi^2 - 6)} = 6.5585471058\ldots$ (asymptotically exhausting the full cyclotomic gcd of $(B_{M, M}, A_{M, M})$).

**Literature note.**
- Irrationality (without quantitative exponents) of several third- and fifth-order mock theta values at $q = \pm 1/b$ was studied by Mingarelli and subsequent authors using Cantor-series / Oppenheim criteria. For quantitative irrationality exponents of mock theta values, Krisman (`hexagon:2612.01216v1`) proved $\mu(f(1/b)) \le 3$ for the single third-order mock theta function $f(q)$ via a custom $3\times 2$ window construction. Watson's classical third-order relations (e.g. $2\phi(-q) - f(q) = \vartheta_4(0, q)(q; q^2)_\infty$, $4\psi(-q) + f(q) = \vartheta_4(0, q)^2 / (q; q)_\infty$) link $\phi, \psi, \nu$ to $f$ only modulo irrational theta quotients, so $\mu(\psi(\pm 1/b)), \mu(\phi(\pm 1/b)), \mu(\nu(\pm 1/b)) \le 3$ do not follow from $\mu(f(1/b)) \le 3$. Prior bounds (read in full on 18 Dec 2026): T. Matala-aho and K. Väänänen, *On Diophantine approximations of mock theta functions of third order*, Ramanujan J. 4 (2000), 13–28. Its Theorem 1 gives, for $q = 1/b$ and rational approximations, the exponent $7/2$ for $f(1/b)$, $\phi(1/b)$, $\chi(1/b)$ (through Fine's forms $\sum z^n/(c; q)_n$, their case 2) and $2 + \sqrt{2} = 3.4142\ldots$ for $\psi(1/b)$ (through $\psi(q) = q\sum (-q^2; q^2)_n q^n$, their case 5). Their case 5 is $\sum (a; q)_n z^n$ in general, that is our $H_{u_0}(z; Q)$, so the same $2 + \sqrt{2}$ follows from their theorem for $\phi(\pm 1/b)$, $\nu(\pm 1/b)$, $\psi(-1/b)$ and $\Psi_3(1/b)$ in the forms used here, although $\nu$ and $\Psi_3$ are not named there. The Padé approximants of Lemma P323 (a) are their Lemma 1, and the iteration of the $q$-difference equation is their §4; they optimise the number $K = \gamma n$ of iterations ($\gamma = \sqrt{2}$ for case 5), while we take $K = M$, which without division gives $7/2$. So Theorem 255 improves $2 + \sqrt{2}$ to $3$ and Theorem 256 improves $2 + \sqrt{2}$ to $7/3$, by the division by the common cyclotomic factor; the new step is Lemma P323 (b2). Whether these bounds were improved between 2000 and now has not been searched. (Their formula for $\psi$ prints $F(-q, 1, 0, 1; q^2; q)$, a misprint for $-q^2$: `docs/errata.md`, item 15.) Irrationality alone is in A. B. Mingarelli, arXiv:0712.4002. For $\Psi_3(1/b)$ we have not found a prior bound in our library or `hexagon:2612.01216v1` (a full literature search remains to be done).
- Remark on Euler's products (`v239` Theorem 253 follow-up): we also tested off-diagonal $[L/M]$ Padé approximants for $(1/b; 1/b)_\infty$, $\sigma^*(1/b)$, and $(-1/b; 1/b)_\infty = 1/(1/b; 1/b^2)_\infty$, as well as direct Padé approximants to $E_q(z) = (-z; q)_\infty$. Diagonal $L = M$ is already optimal for $G_0(z; Q)$; $E_q(z)$ has zero cyclotomic content; and for $(-1/b; 1/b)_\infty$ via $H_q(q^2; q^2)$, our cyclotomic method gives $\approx 2.317$, which does not beat the bound $13/6 = 2.1667\ldots$ that a survey of Bundschuh reports for $\prod(1 + q^{-j})$ (whereas `v239` Theorem 253's $2.2828\ldots$ for $(1/b; 1/b)_\infty$ is below Bundschuh's $7/3 = 2.3333\ldots$ of 1969, which arXiv:1412.4115 called the record for this number in 2014; whether a sharper unrestricted bound has appeared since has not been checked, see the reading note on `v239`).

All five verification checks are in `psi_star/v240/mock_theta_irrationality.py` (output in `psi_star/v240/run_log.txt`, all passed).

Labels: **proved** (a complete self-contained proof is written here), **verified**.

Notation. As in `v239`: $(x; Q)_n = \prod_{i=0}^{n-1}(1 - x Q^i)$, $\begin{bmatrix}n \\ j\end{bmatrix}_Q = \frac{(Q; Q)_n}{(Q; Q)_j (Q; Q)_{n-j}}$, $\Phi_d(q)$ is the $d$-th cyclotomic polynomial of degree $\varphi(d)$, and $\mathrm{odd}(n)$ denotes the largest odd divisor of a positive integer $n$.

---

## 0. Summary

1. **Master $[M/M]$ Padé approximants and quasi-periodic rationality congruence (Lemma P323; proved; §1).** For $H_{u_0}(z; Q) := \sum_{n \ge 0} (u_0; Q)_n z^n$, the polynomials $e_j = (-1)^j \begin{bmatrix}M \\ j\end{bmatrix}_Q Q^{\binom{j}{2}} (u_0 Q^{M+1-j}; Q)_j$ yield the exact remainder $r_m^{\mathrm{full}} = u_0^M Q^{M^2} (Q^{m-2M}; Q)_M (u_0; Q)_{m-M}$ ($m \ge 2M + 1$) by $q$-Chu–Vandermonde. When $Q = q^2$, $u_0 = \pm q^{u_{\mathrm{pow}}}$, $z_0 = \pm q^{z_{\mathrm{pow}}}$ ($u_{\mathrm{pow}}, z_{\mathrm{pow}} \in \{1, 2\}$), and $d \mid 2p$ with $\Phi_d(q) \mid (z_0; q^2)_p$, iterating the $q$-difference equation $p$ times exhibits $H_{u_0}(z; q^2) \bmod \Phi_d^N$ as a rational function of $z$ in $R_N[z, \Delta_p(z)^{-1}]$ whose denominator $\Delta_p(z)$ evaluates at $z = z_0$ to a monomial unit $\pm q^E \bmod \Phi_d$. Specializing the Padé identity at $z = z_0$ forces $\Phi_d^{\lfloor M/p \rfloor} \mid B_{M, M}, A_{M, M}$ in $\mathbb{Z}[q]$ even though $(u_0; q^2)_n$ never vanishes mod $\Phi_d$.

2. **Irrationality exponents $\mu \le 3$ for six third-order mock theta values (Theorem 255; proved; §2).** For every integer $b \ge 2$,
   $$\psi(q) = \sum_{n \ge 1} \frac{q^{n^2}}{(q; q^2)_n}, \qquad \phi(q) = \sum_{n \ge 0} \frac{q^{n^2}}{(-q^2; q^2)_n}, \qquad \nu(q) = \sum_{n \ge 0} \frac{q^{n^2+n}}{(-q; q^2)_{n+1}}$$
   at both $q = 1/b$ and $q = -1/b$ are irrational and satisfy
   $$\mu\bigl(\psi(\pm 1/b)\bigr) \le 3, \qquad \mu\bigl(\phi(\pm 1/b)\bigr) \le 3, \qquad \mu\bigl(\nu(\pm 1/b)\bigr) \le 3.$$
   By Gauss's identity $\sum_{d \mid n} \varphi(d) = n$, the cyclotomic degree is $\sum_{n=1}^M \mathrm{odd}(n)$ (for $\psi(\pm 1/b), \nu(\pm 1/b)$) or $2\sum_{n=1}^M (n - \mathrm{odd}(n))$ (for $\phi(\pm 1/b)$), both equal to $\frac{1}{3} M^2 + O(M)$, giving $\mu \le \frac{7}{2 + 1/3} = 3$ with zero analytic number theory.

3. **Irrationality exponent $\mu \le 7/3$ for Ramanujan's false theta value $\Psi_3(1/b)$ (Theorem 256; proved; §2).** For every integer $b \ge 2$,
   $$\Psi_3(1/b) := \sum_{k=0}^\infty (-1)^k \left(b^{-k(3k+2)} + b^{-(k+1)(3k+1)}\right) = \sum_{n=0}^\infty (1/b; 1/b^2)_n b^{-n} = \sum_{n=0}^\infty \frac{(-1)^n b^{-(n^2+n)}}{(1/b; 1/b^2)_{n+1}}$$
   is irrational and satisfies $\mu(\Psi_3(1/b)) \le \frac{7}{3}$, with exact cyclotomic degree $\deg(g_M) = M^2$ for every $M \ge 1$.

4. **Sharpened window bound for $W_2(1/b)$ and $L(1/b)$ (Lemma P324, Theorem 257; proved; §3).** Including Kummer's valuation of $\begin{bmatrix}M \\ j\end{bmatrix}_{q^2}$ and the residue-coupled exact count of $\Phi_{2p}$ in $(-q^{s + 2(m-j)}; q^2)_{2M - m}$ proves $v_{\Phi_{2p}}(e_j), v_{\Phi_{2p}}(p_m) \ge \max(\lfloor M/p \rfloor, \lfloor 2M/p \rfloor - 1)$ for all $M \ge 1$ (settling Observation M100(c) of `v239`). This improves `v239` Theorem 254 from $7.2747\ldots$ to
   $$\mu\bigl(W_2(1/b)\bigr), \; \mu\bigl(L(1/b)\bigr) \le \frac{18\pi^2}{7(\pi^2 - 6)} = 6.55854710587825\ldots$$
   for every integer $b \ge 2$.

---

## 1. Master $[M/M]$ Padé approximants and quasi-periodic rationality congruence

**Lemma P323 (proved).** Let $H_{u_0}(z; Q) := \sum_{n \ge 0} (u_0; Q)_n z^n$ as a formal power series in $z$ over $\mathbb{Q}(u_0, Q)$.

(a) *(First-order $q$-difference equation and $[M/M]$ Padé approximants.)* $H_{u_0}(z; Q)$ satisfies $(1 - z) H_{u_0}(z; Q) = 1 - u_0 z H_{u_0}(Qz; Q)$. For every integer $M \ge 1$, set $Q_M(z) := \sum_{j=0}^M e_j z^j$ and $P_M(z) := \sum_{m=0}^M p_m z^m$ in $\mathbb{Z}[u_0, Q][z]$ by
$$e_j := (-1)^j \begin{bmatrix}M \\ j\end{bmatrix}_Q Q^{\binom{j}{2}} (u_0 Q^{M+1-j}; Q)_j, \qquad p_m := \sum_{j=0}^m e_j (u_0; Q)_{m-j}.$$
Then $Q_M(z) H_{u_0}(z; Q) - P_M(z) = \sum_{m \ge 2M+1} r_m^{\mathrm{full}} z^m$, where $r_m^{\mathrm{full}} = 0$ for $M + 1 \le m \le 2M$ and
$$r_m^{\mathrm{full}} = u_0^M Q^{M^2} (Q^{m-2M}; Q)_M (u_0; Q)_{m-M} \qquad (m \ge 2M + 1).$$

(b) *(Quasi-periodic rationality congruence modulo $\Phi_d^N$.)* Specialize $Q = q^2$, $u_0 = u_{\mathrm{sign}} q^{u_{\mathrm{pow}}}$, and $z_0 = z_{\mathrm{sign}} q^{z_{\mathrm{pow}}}$ with $u_{\mathrm{sign}}, z_{\mathrm{sign}} \in \{+1, -1\}$ and $u_{\mathrm{pow}}, z_{\mathrm{pow}} \in \{1, 2\}$. Define $W_k(z, q), U_k(z, q), V_k(z, q) \in \mathbb{Z}[q][z]$ by $W_0 = 1$, $U_0 = 0$, $V_0 = 1$, and
$$W_{i+1} = (u_0 q^{2i} z) W_i, \qquad U_{i+1} = W_i - (1 - q^{2i} z) U_i, \qquad V_{i+1} = -(1 - q^{2i} z) V_i \qquad (i \ge 0),$$
and set $B_{M, M}(q) := Q_M(q^{2M} z_0) V_M(z_0, q)$ and $A_{M, M}(q) := W_M(z_0, q) P_M(q^{2M} z_0) - Q_M(q^{2M} z_0) U_M(z_0, q) \in \mathbb{Z}[q]$. Then:

(b1) *(Degrees and remainder.)* Both $B_{M, M}$ and $A_{M, M}$ have $q$-degree at most $D(M) := 5M^2 + (2 u_{\mathrm{pow}} + 2 z_{\mathrm{pow}} - 1)M$, and $B_{M, M}(q) H_{u_0}(z_0; q^2) - A_{M, M}(q) = W_M(z_0, q) R_M(q^{2M} z_0)$, where for every integer $b \ge 2$ at $q = 1/b$:
   $$|B_{M, M}(1/b)| = O_b(M), \qquad |W_M(z_0, 1/b) R_M(q^{2M} z_0)| = \Theta_b\bigl(b^{-E(M)}\bigr),$$
   with $E(M) := 7M^2 + (2 u_{\mathrm{pow}} + 3 z_{\mathrm{pow}} + 1) M + z_{\mathrm{pow}}$ (so $E(M) - D(M) = 2M^2 + O(M)$).

(b2) *(Quasi-periodic cyclotomic divisibility.)* Let $d, p \ge 1$ be integers such that $d \mid 2p$ and $\Phi_d(q) \mid (z_0; q^2)_p$ in $\mathbb{Z}[q]$, and set $N := \lfloor M / p \rfloor$. Then $\Phi_d(q)^N$ divides both $B_{M, M}(q)$ and $A_{M, M}(q)$ in $\mathbb{Z}[q]$.

*Proof.*
(a) Comparing $[z^n]$ in $(1 - z) H_{u_0}(z; Q) = 1 - u_0 z H_{u_0}(Qz; Q)$ gives $1 = 1$ at $n = 0$ and $(u_0; Q)_n - (u_0; Q)_{n-1} = -u_0 Q^{n-1} (u_0; Q)_{n-1}$ for $n \ge 1$. For $m \ge M + 1$, using $\begin{bmatrix}M \\ j\end{bmatrix}_Q = (-1)^j Q^{Mj - \binom{j}{2}} \frac{(Q^{-M}; Q)_j}{(Q; Q)_j}$, $(u_0 Q^{M+1-j}; Q)_j = (-u_0)^j Q^{(M+1)j - \binom{j+1}{2}} (Q^{-M}/u_0; Q)_j$, and $\frac{(u_0; Q)_{m-j}}{(u_0; Q)_m} = (-u_0)^{-j} Q^{-mj + \binom{j+1}{2}} / (Q^{1-m}/u_0; Q)_j$, all signs and powers of $u_0$ cancel and the $Q$-exponent is $(2M + 1 - m)j$. Thus, by the $q$-Chu–Vandermonde sum (Gasper–Rahman, eq. (II.6), with $A = Q^{-M}/u_0$, $C = Q^{1-m}/u_0$, $C Q^M / A = Q^{2M+1-m}$),
$$r_m^{\mathrm{full}} = (u_0; Q)_m \, {}_2\phi_1\left[\begin{matrix} Q^{-M}, \; Q^{-M}/u_0 \\ Q^{1-m}/u_0 \end{matrix}; Q, \; Q^{2M+1-m}\right] = (u_0; Q)_m \frac{(Q^{M+1-m}; Q)_M}{(Q^{1-m}/u_0; Q)_M}.$$
For $M + 1 \le m \le 2M$, $(Q^{M+1-m}; Q)_M = 0$. For $m \ge 2M + 1$, reversing $(Q^{M+1-m}; Q)_M = (-1)^M Q^{(M+1-m)M + \binom{M}{2}} (Q^{m-2M}; Q)_M$ and $(Q^{1-m}/u_0; Q)_M = (-u_0)^{-M} Q^{(1-m)M + \binom{M}{2}} (u_0; Q)_m / (u_0; Q)_{m-M}$ yields $r_m^{\mathrm{full}} = u_0^M Q^{M^2} (Q^{m-2M}; Q)_M (u_0; Q)_{m-M}$.

(b1) By induction on $k$, $W_k(z, q) H_{u_0}(q^{2k} z; q^2) = U_k(z, q) + V_k(z, q) H_{u_0}(z; q^2)$, with $V_k(z, q) = (-1)^k (z; q^2)_k$ and $W_k(z, q) = u_0^k q^{k(k-1)} z^k$. Hence at $k = M$ and $z = z_0$, $B_{M, M} H_{u_0}(z_0; q^2) - A_{M, M} = W_M(z_0, q) R_M(q^{2M} z_0)$.
For the degrees: $\deg_q(e_j) = 2j(M - j) + j(j - 1) + j u_{\mathrm{pow}} + 2j(M + 1 - j) + j(j - 1) = 4Mj - 2j^2 + u_{\mathrm{pow}} j$, so $\deg_q(e_j (q^{2M} z_0)^j) = (6M + u_{\mathrm{pow}} + z_{\mathrm{pow}})j - 2j^2$ is maximized at $j = M$, giving $\deg_q Q_M(q^{2M} z_0) \le 4M^2 + (u_{\mathrm{pow}} + z_{\mathrm{pow}})M$. In $p_m = \sum_{j=0}^m e_j (u_0; q^2)_{m-j}$, the $j$-th summand has $q$-degree $m u_{\mathrm{pow}} + m(m - 1) + (4M - 2m + 1)j - j^2$, strictly increasing on $0 \le j \le m$, hence maximized at $j = m$, so $\deg_q P_M(q^{2M} z_0) \le 4M^2 + (u_{\mathrm{pow}} + z_{\mathrm{pow}})M$ as well. Next, $\deg_q V_M(z_0, q) = M^2 + (z_{\mathrm{pow}} - 1)M$, $\deg_q W_M(z_0, q) = M^2 + (u_{\mathrm{pow}} + z_{\mathrm{pow}} - 1)M$, and induction on $i$ gives $\deg_q U_i(z_0, q) \le i^2 + (u_{\mathrm{pow}} + z_{\mathrm{pow}} - 1)i$ (base $U_0 = 0$; step: $\deg W_i \le (i+1)^2 + (u_{\mathrm{pow}} + z_{\mathrm{pow}} - 1)(i+1)$ and $\deg(z_i U_i) \le (2i + z_{\mathrm{pow}}) + i^2 + (u_{\mathrm{pow}} + z_{\mathrm{pow}} - 1)i = (i+1)^2 + (u_{\mathrm{pow}} + z_{\mathrm{pow}} - 1)(i+1) - u_{\mathrm{pow}}$). Combining gives $\deg_q B_{M, M}, \deg_q A_{M, M} \le D(M) = 5M^2 + (2 u_{\mathrm{pow}} + 2 z_{\mathrm{pow}} - 1)M$.

At $q = 1/b \in (0, 1/2]$, $|V_M(z_0, 1/b)| \le (-1/b; 1/b^2)_\infty = O_b(1)$ and $|e_j| \le (1/b^2; 1/b^2)_\infty^{-2} (-1/b; 1/b^2)_\infty = O_b(1)$, so $|B_{M, M}(1/b)| = O_b(M)$. For $R_M(q^{2M} z_0) = \sum_{m \ge 2M+1} r_m^{\mathrm{full}} (q^{2M} z_0)^m$, the consecutive term ratio for $m \ge 2M + 1$ satisfies
$$\left|\frac{r_{m+1}^{\mathrm{full}} (q^{2M} z_0)^{m+1}}{r_m^{\mathrm{full}} (q^{2M} z_0)^m}\right| = \left|\frac{(1 - q^{2(m-M)})(1 - u_0 q^{2(m-M)})}{1 - q^{2(m-2M)}} q^{2M} z_0\right| \le \frac{1 + q}{1 - q^2} q^{2M + 1} = \frac{q^{2M+1}}{1 - q} \le \frac{1}{4}$$
for all $M \ge 1$ and $b \ge 2$. Thus $R_M(q^{2M} z_0)$ lies between $\frac{3}{4}$ and $\frac{5}{4}$ of its leading ($m = 2M + 1$) term, whose valuation is $u_{\mathrm{pow}} M + 2M^2 + (2M + z_{\mathrm{pow}})(2M + 1) = 6M^2 + (u_{\mathrm{pow}} + 2 z_{\mathrm{pow}} + 2)M + z_{\mathrm{pow}}$ and whose remaining Pochhammer factor $(q^2; q^2)_M (u_0; q^2)_{M+1}$ is bounded above and below by positive constants depending only on $b$. Multiplying by $|W_M(z_0, 1/b)| = b^{-(M^2 + (u_{\mathrm{pow}} + z_{\mathrm{pow}} - 1)M)}$ gives $|W_M(z_0, 1/b) R_M(q^{2M} z_0)| = \Theta_b(b^{-E(M)})$.

(b2) If $N = 0$ there is nothing to prove; assume $N \ge 1$. Set $\mathcal{O}_d := \mathbb{Q}[q]_{(\Phi_d)}$ and $R_n := \mathcal{O}_d / (\Phi_d^n)$ for $1 \le n \le N$. Since $d \mid 2p$, we have $q^{2p} = 1 + \delta$ with $\delta \in \Phi_d \mathcal{O}_d$ (so $\delta^n = 0$ in $R_n$).
- First, for every $a \ge 0$, $q^{2ap} \equiv 1 \pmod{\Phi_d}$ implies $(z_0 q^{2ap}; q^2)_p \equiv (z_0; q^2)_p \equiv 0 \pmod{\Phi_d}$. Splitting $V_M(z_0, q) = (-1)^M (z_0; q^2)_M$ into $N = \lfloor M / p \rfloor$ disjoint blocks of length $p$ (plus a remainder) shows $\Phi_d(q)^N \mid V_M(z_0, q)$ in $\mathbb{Z}[q]$, hence $\Phi_d(q)^N \mid B_{M, M}(q)$.
- Second, iterating $(1 - z) H_{u_0}(z; q^2) = 1 - u_0 z H_{u_0}(q^2 z; q^2)$ $p$ times yields
  $$(z; q^2)_p H_{u_0}(z; q^2) - (-u_0)^p q^{p(p-1)} z^p H_{u_0}(q^{2p} z; q^2) = S_p(z, q) \in \mathbb{Z}[q][z].$$
  Set $\Delta_p(z) := (z; q^2)_p - (-u_0)^p q^{p(p-1)} z^p \in \mathbb{Z}[q][z]$; note $\Delta_p(0) = 1$, so $\Delta_p(z)$ is a unit in $R_n[[z]]$ and the natural map $R_n[z, \Delta_p(z)^{-1}] \hookrightarrow R_n[[z]]$ is injective. In $R_n[[z]]$, since $(1 + \delta)^m = \sum_{r=0}^{n-1} \binom{m}{r} \delta^r$, formal Taylor expansion gives $H_{u_0}((1 + \delta)z; q^2) = \sum_{r=0}^{n-1} \frac{\delta^r z^r}{r!} H_{u_0}^{(r)}(z; q^2)$ (where $H_{u_0}^{(r)}$ is the $r$-th formal $z$-derivative), so
  $$\Delta_p(z) H_{u_0}(z; q^2) = S_p(z, q) + (-u_0)^p q^{p(p-1)} z^p \sum_{r=1}^{n-1} \frac{\delta^r z^r}{r!} H_{u_0}^{(r)}(z; q^2) \quad \text{in } R_n[[z]].$$
  We deduce by induction on $n \in \{1, \dots, N\}$ that $H_{u_0}(z; q^2) \in R_n[z, \Delta_p(z)^{-1}]$: at $n = 1$, $\delta = 0$ gives $H_{u_0}(z; q^2) = S_p(z, q)/\Delta_p(z)$; for $n \ge 2$, each term $\delta^r H_{u_0}^{(r)}$ ($r \ge 1$) depends only on $H_{u_0} \bmod \Phi_d^{n-1}$, which by induction lies in $R_{n-1}[z, \Delta_p(z)^{-1}]$, and formal differentiation preserves $R_n[z, \Delta_p(z)^{-1}]$, so dividing by $\Delta_p(z)$ puts $H_{u_0}(z; q^2) \in R_n[z, \Delta_p(z)^{-1}]$.
- Third, consider the formal power series identity in $R_N[[z]]$:
  $$Q_M(q^{2M} z) V_M(z, q) H_{u_0}(z; q^2) - \bigl(W_M(z, q) P_M(q^{2M} z) - Q_M(q^{2M} z) U_M(z, q)\bigr) = W_M(z, q) R_M(q^{2M} z).$$
  By (a), every coefficient $r_m^{\mathrm{full}}$ ($m \ge 2M + 1$) contains $(q^{2(m-2M)}; q^2)_M$, a product of $M$ consecutive factors $(1 - q^{2j})$; at least $\lfloor M / p \rfloor = N$ of those indices $j$ satisfy $p \mid j$, hence $d \mid 2p \mid 2j$ and $\Phi_d(q) \mid (1 - q^{2j})$. Therefore $R_M(q^{2M} z) = 0$ in $R_N[[z]]$. Since the left-hand side lies in $R_N[z, \Delta_p(z)^{-1}] \hookrightarrow R_N[[z]]$, it vanishes identically in $R_N[z, \Delta_p(z)^{-1}]$.
- Finally, since $\Phi_d(q) \mid (z_0; q^2)_p$, we have $\Delta_p(z_0) \equiv -(-u_0)^p q^{p(p-1)} z_0^p = \pm q^{p(u_{\mathrm{pow}} + z_{\mathrm{pow}} + p - 1)} \pmod{\Phi_d}$. Since $\Phi_d(0) = \pm 1$, $q$ is a unit in $R_N$, so $\Delta_p(z_0)$ is a unit in $R_N$. Thus evaluation $z \mapsto z_0$ is a well-defined ring homomorphism $R_N[z, \Delta_p(z)^{-1}] \to R_N$. Applying it to the vanishing identity above and using $V_M(z_0, q) = 0$ in $R_N$ gives $A_{M, M}(q) = 0$ in $R_N$. Hence $\Phi_d(q)^N \mid A_{M, M}(q)$ in $\mathbb{Q}[q]$, and by Gauss's lemma (as $\Phi_d^N \in \mathbb{Z}[q]$ is monic) $\Phi_d(q)^N \mid A_{M, M}(q)$ in $\mathbb{Z}[q]$. $\square$

---

## 2. Irrationality exponents for Ramanujan's third-order mock theta functions and false theta function

**Theorem 255 (proved, given Lemma P323, and Lemma P321 of v239).** For every integer $b \ge 2$, the six values of Ramanujan's third-order mock theta functions
$$\psi(\pm 1/b), \qquad \phi(\pm 1/b), \qquad \nu(\pm 1/b)$$
are irrational and satisfy
$$\mu\bigl(\psi(\pm 1/b)\bigr) \le 3, \qquad \mu\bigl(\phi(\pm 1/b)\bigr) \le 3, \qquad \mu\bigl(\nu(\pm 1/b)\bigr) \le 3.$$

*Proof.*
*Step 1 (Series identifications with $H_{u_0}(z_0; q^2)$).* For $|z|, |q| < 1$:
- Let $F_1(z) := \sum_{n \ge 1} \frac{z^n q^{n(n-1)}}{(z; q^2)_n}$. Splitting $(z; q^2)_n^{-1} = (1 - z)^{-1}(z q^2; q^2)_{n-1}^{-1}$ and shifting $n = m + 1$ gives $(1 - z) F_1(z) = z + z F_1(z q^2)$. Dividing by $z$ shows $F_1(z)/z$ satisfies Lemma P323(a) with $u_0 = -q^2$, $Q = q^2$ and constant term $1$, so $F_1(z) = z H_{-q^2}(z; q^2)$. Evaluating at $z = q$ and $z = -q$ (noting $(-q)^n q^{n(n-1)} = (-q)^{n^2}$ as $n^2 \equiv n \pmod 2$) gives
  $$\psi(q) = q H_{-q^2}(q; q^2), \qquad \psi(-q) = -q H_{-q^2}(-q; q^2).$$
- Let $F_2(z) := \sum_{n \ge 0} \frac{z^n q^{n(n-1)}}{(-zq; q^2)_n}$. Separating $n = 0$ and shifting $n = m + 1$ gives $(1 + zq) F_2(z) = (1 + zq) + z F_2(z q^2)$. Setting $F_2(z) = 1 + z \widetilde{H}(-zq)$ gives $(1 - w) \widetilde{H}(w) = 1 - q w \widetilde{H}(q^2 w)$ ($w = -zq$), so $\widetilde{H}(w) = H_q(w; q^2)$ and $F_2(z) = 1 + z H_q(-zq; q^2)$. Setting $z = q$ gives $\phi(q) = 1 + q H_q(-q^2; q^2)$, and replacing $q \mapsto -q$ gives $\phi(-q) = 1 - q H_{-q}(-q^2; q^2)$.
- Let $F_3(z) := \sum_{n \ge 0} \frac{z^n q^{n^2}}{(-z; q^2)_{n+1}}$. Splitting $(-z; q^2)_{n+1}^{-1} = (1 + z)^{-1}(-z q^2; q^2)_n^{-1}$ gives $(1 + z) F_3(z) = 1 + q z F_3(z q^2)$, so $F_3(-w) = H_q(w; q^2)$, i.e. $F_3(z) = H_q(-z; q^2)$. Setting $z = q$ gives $\nu(q) = H_q(-q; q^2)$, and replacing $q \mapsto -q$ gives $\nu(-q) = H_{-q}(q; q^2)$.

Thus every one of the six values $\psi(\pm 1/b), \phi(\pm 1/b), \nu(\pm 1/b)$ has the same irrationality exponent as $\xi := H_{u_0}(z_0; b^{-2})$ for $(u_0, z_0)$ one of $(-q^2, q)$, $(-q^2, -q)$, $(q, -q^2)$, $(-q, -q^2)$, $(q, -q)$, $(-q, q)$ evaluated at $q = 1/b$.

*Step 2 (Cyclotomic divisors and exact Gauss-identity degree evaluation).* In each of the three $z_0$-classes, we check the hypothesis $d \mid 2p$ and $\Phi_d(q) \mid (z_0; q^2)_p$ of Lemma P323(b2):
- **$z_0 = q$ ($\psi(1/b), \nu(-1/b)$):** Take $d = p$ odd ($1 \le p \le M$). At any primitive $p$-th root of unity $\zeta$, $\zeta^{2i+1}$ runs over all $p$-th roots of unity (including $1$) as $0 \le i \le p - 1$, so $\Phi_p \mid (q; q^2)_p$. Set $g_M(q) := \prod_{1 \le p \le M,\, p \text{ odd}} \Phi_p(q)^{\lfloor M/p \rfloor}$.
- **$z_0 = -q$ ($\psi(-1/b), \nu(1/b)$):** Take $d = 2p$ with $p$ odd ($1 \le p \le M$). At any primitive $2p$-th root of unity $\zeta$, $\zeta^p = -1$ and $\zeta^{2i+1}$ runs over all $p$-th roots of $-1$ (including $-1$) as $0 \le i \le p - 1$, so $\Phi_{2p} \mid (-q; q^2)_p$. Set $g_M(q) := \prod_{1 \le p \le M,\, p \text{ odd}} \Phi_{2p}(q)^{\lfloor M/p \rfloor}$.
- **$z_0 = -q^2$ ($\phi(1/b), \phi(-1/b)$):** Take $d = 2p$ with $p$ even ($2 \le p \le M$). At any primitive $2p$-th root of unity $\zeta$, $\zeta^p = -1$, so $i = p/2 - 1 \in \{0, \dots, p - 1\}$ gives $1 + \zeta^{2i+2} = 1 + \zeta^p = 0$, hence $\Phi_{2p} \mid (-q^2; q^2)_p$. Set $g_M(q) := \prod_{2 \le p \le M,\, p \text{ even}} \Phi_{2p}(q)^{\lfloor M/p \rfloor}$.

By Lemma P323(b2), $g_M(q)$ divides both $B_{M, M}(q)$ and $A_{M, M}(q)$ in $\mathbb{Z}[q]$. We evaluate $\deg(g_M)$ directly via Gauss's identity $\sum_{d \mid n} \varphi(d) = n$:
- For $z_0 = q$ and $z_0 = -q$ (since $\varphi(2p) = \varphi(p)$ for odd $p$):
  $$\deg(g_M) = \sum_{\substack{1 \le p \le M \\ p \text{ odd}}} \varphi(p) \left\lfloor\frac{M}{p}\right\rfloor = \sum_{n=1}^M \sum_{\substack{p \mid n \\ p \text{ odd}}} \varphi(p) = \sum_{n=1}^M \mathrm{odd}(n).$$
  Let $S(M) := \sum_{n=1}^M \mathrm{odd}(n)$. Separating odd $n$ (sum $\lceil M/2 \rceil^2$) from even $n = 2m$ (where $\mathrm{odd}(2m) = \mathrm{odd}(m)$) gives the exact recursion $S(M) = \lceil M/2 \rceil^2 + S(\lfloor M/2 \rfloor)$. Inducting on $M$ (or iterating $\lfloor \log_2 M \rfloor$ times) yields $S(M) = \frac{M^2}{4}\sum_{j \ge 0} 4^{-j} + O(M) = \frac{1}{3} M^2 + O(M)$.
- For $z_0 = -q^2$ (since $\varphi(2p) = 2\varphi(p)$ for even $p$):
  $$\deg(g_M) = \sum_{\substack{2 \le p \le M \\ p \text{ even}}} 2\varphi(p) \left\lfloor\frac{M}{p}\right\rfloor = 2 \sum_{n=1}^M \sum_{\substack{p \mid n \\ p \text{ even}}} \varphi(p) = 2 \sum_{n=1}^M \bigl(n - \mathrm{odd}(n)\bigr) = 2\left(\frac{M(M+1)}{2} - S(M)\right) = \frac{1}{3} M^2 + O(M).$$

*Step 3 (Conclusion).* Evaluating the reciprocal polynomials $q^{D(M)} B_{M, M}(1/q)$ and $q^{D(M)} A_{M, M}(1/q)$ at $q = b$ and dividing by $g_M(b)$ produces integers $q_M, p_M \in \mathbb{Z}$ with $\mathcal{L}_M := q_M \xi - p_M \neq 0$. Since the sum of multiplicities of $g_M$ is at most $\sum_{p \le M} M/p = O(M \log M)$, Lemma P321(b) of `v239` gives $\log_b g_M(b) = \frac{1}{3} M^2 + O_b(M \log M)$. By Lemma P323(b1), $D(M) = 5M^2 + O(M)$ and $E(M) = 7M^2 + O(M)$, so
$$\limsup_{M \to \infty} \frac{\log_b \max(1, |q_M|)}{M^2} \le 5 - \frac{1}{3} = \frac{14}{3}, \qquad \lim_{M \to \infty} \frac{-\log_b |\mathcal{L}_M|}{M^2} = (7 - 5) + \frac{1}{3} = \frac{7}{3}.$$
Applying Lemma P321(c) of `v239` with $a_M = M^2 \log b$ proves $\xi \notin \mathbb{Q}$ and $\mu(\xi) \le 1 + \frac{14/3}{7/3} = 3$. $\square$

---

**Theorem 256 (proved, given Lemma P323, and Lemma P321 of v239).** For every integer $b \ge 2$, Ramanujan's false theta value
$$\Psi_3(1/b) := \sum_{k=0}^\infty (-1)^k \left(b^{-k(3k+2)} + b^{-(k+1)(3k+1)}\right) = \sum_{n=0}^\infty (1/b; 1/b^2)_n b^{-n} = \sum_{n=0}^\infty \frac{(-1)^n b^{-(n^2+n)}}{(1/b; 1/b^2)_{n+1}}$$
is irrational and satisfies $\mu(\Psi_3(1/b)) \le \frac{7}{3}$.

*Proof.*
First, in the proof of Theorem 255 we saw $F_3(z) = \sum_{n \ge 0} \frac{z^n q^{n^2}}{(-z; q^2)_{n+1}} = H_q(-z; q^2)$; evaluating at $z = -q$ gives $\sum_{n \ge 0} \frac{(-1)^n q^{n^2+n}}{(q; q^2)_{n+1}} = H_q(q; q^2) = \sum_{n \ge 0} (q; q^2)_n q^n$. For the false theta representation, take $b \to 0$ in the Rogers–Fine identity $\sum_{n \ge 0} \frac{(a; Q)_n}{(b; Q)_n} t^n = \sum_{n \ge 0} \frac{(a; Q)_n (atQ/b; Q)_n b^n t^n Q^{n^2-n}(1 - atQ^{2n})}{(b; Q)_n (t; Q)_{n+1}}$, which gives
$$\sum_{n \ge 0} (a; Q)_n t^n = \sum_{n \ge 0} (-1)^n a^n t^{2n} Q^{n(3n-1)/2} (1 - atQ^{2n}) \frac{(a; Q)_n}{(t; Q)_{n+1}}$$
(or verify directly by observing both sides satisfy $(1 - t) f(t) = 1 - at f(Qt)$ with $f(0) = 1$: at $a = t = q, Q = q^2$, the factor $(1 - q^{4n+2})/(1 - q^{2n+1}) = 1 + q^{2n+1}$ cancels $(q; q^2)_n/(q; q^2)_{n+1}$ identically, leaving $\sum_{n \ge 0} (-1)^n q^{3n^2 + 2n}(1 + q^{2n+1}) = \Psi_3(q)$).

Now apply Lemma P323 with $u_0 = q$, $z_0 = q$, $k = M$. For every **odd** $d \ge 1$, set $N_d := \lfloor M / d + \frac{1}{2} \rfloor = \lfloor (2M + d)/(2d) \rfloor = \#\{0 \le i \le M - 1 : d \mid (2i + 1)\}$.
- In $V_M(q, q) = (-1)^M (q; q^2)_M$, $\Phi_d(q)$ divides $1 - q^{2i+1}$ for each of the $N_d$ indices $i$ with $d \mid (2i + 1)$, so $\Phi_d(q)^{N_d} \mid B_{M, M}(q)$.
- In $R_M(q^{2M+1})$, by Lemma P323(a) every $r_m^{\mathrm{full}}$ ($m \ge 2M + 1$) contains $(q^{2(m-2M)}; q^2)_M (q; q^2)_{m-M}$, where $(q; q^2)_{m-M}$ ($m - M \ge M + 1$) already contains at least $\lfloor (M + 1)/d + \frac{1}{2} \rfloor \ge N_d$ factors divisible by $\Phi_d(q)$. Moreover, $(q; q^2)_n \equiv 0 \pmod{\Phi_d^{N_d}}$ for all $n \ge d N_d$. By the exact finite-truncation argument of Lemma P321(a) of `v239` (with $L = \max(2M + 1, d N_d + M)$, no denominators to localize), $\Phi_d(q)^{N_d} \mid A_{M, M}(q)$ in $\mathbb{Z}[q]$.

Setting $g_M(q) := \prod_{1 \le d \le 2M - 1,\, d \text{ odd}} \Phi_d(q)^{N_d}$, Gauss's identity $\sum_{d \mid n} \varphi(d) = n$ gives the **exact** degree for every $M \ge 1$:
$$\deg(g_M) = \sum_{\substack{1 \le d \le 2M - 1 \\ d \text{ odd}}} \varphi(d) \cdot \#\{\text{odd } n \le 2M - 1 : d \mid n\} = \sum_{\substack{1 \le n \le 2M - 1 \\ n \text{ odd}}} \sum_{d \mid n} \varphi(d) = \sum_{j=0}^{M-1} (2j + 1) = M^2.$$
By Lemma P321(b) of `v239`, $\log_b g_M(b) = M^2 + O_b(M \log M)$. With $D(M) = 5M^2 + 3M$ and $E(M) = 7M^2 + 6M + 1$ from Lemma P323(b1), Lemma P321(c) of `v239` with $\alpha = 5 - 1 = 4$ and $\beta = (7 - 5) + 1 = 3$ yields $\Psi_3(1/b) \notin \mathbb{Q}$ and $\mu(\Psi_3(1/b)) \le 1 + \frac{4}{3} = \frac{7}{3}$. $\square$

---

## 3. Sharpened window bound for $W_2(1/b)$ and $L(1/b)$

We now settle Observation M100(c) of `v239` by including Kummer's valuation of $\begin{bmatrix}M \\ j\end{bmatrix}_{q^2}$ and the residue-coupled exact count of $\Phi_{2p}$ in the shifted Pochhammer block of $p_m$.

**Lemma P324 (proved, given Lemma P320 of v239).** Let $Q = q^2$, $a = -q^s$ ($s \in \{3, 4\}$), $M \ge 1$, and let $e_j$ ($0 \le j \le M$) and $p_m$ ($0 \le m \le M$) be the diagonal Padé coefficients of $G_{-q^s}(z; q^2)$ from Lemma P320(b) of `v239`. Define
$$g_M^{(0, \mathrm{sharp})}(q) := \begin{cases} \displaystyle\prod_{\substack{1 \le r \le M \\ r \text{ odd}}} \Phi_{2r}(q)^{n_0^{\mathrm{sharp}}(r)} & (s = 3), \\[10pt] \displaystyle\prod_{\substack{2 \le e \le M \\ e \text{ even}}} \Phi_{2e}(q)^{n_0^{\mathrm{sharp}}(e)} & (s = 4), \end{cases} \qquad n_0^{\mathrm{sharp}}(p) := \max\left(\left\lfloor\frac{M}{p}\right\rfloor, \; \left\lfloor\frac{2M}{p}\right\rfloor - 1\right).$$
Then $g_M^{(0, \mathrm{sharp})}(q)$ divides every $e_j$ and every $p_m$ in $\mathbb{Z}[q]$, hence divides both $B_{M, M}(q)$ and $A_{M, M}(q)$ in $\mathbb{Z}[q]$, and is coprime to $g_M^{(1)}(q)$ of Lemma P321(a) of `v239`.

*Proof.*
Let $p$ denote odd $r \le M$ when $s = 3$, or even $e \le M$ when $s = 4$. For $e_j$, Lemma P322(b) of `v239` already proved $v_{\Phi_{2p}}(e_j) \ge \max(\lfloor M/p \rfloor, \lfloor 2M/p \rfloor - 1)$. For $p_m$, the third factor alone already gives $\lfloor (2M - m)/p \rfloor \ge \lfloor M/p \rfloor$, so it suffices to prove that the $j$-th summand of $p_m$,
$$(-1)^j \begin{bmatrix}M \\ j\end{bmatrix}_{q^2} q^{j(j-1)} (q^{2(M+2-j)}; q^2)_j (q^2; q^2)_{m-j} (-q^{s + 2(m-j)}; q^2)_{2M - m},$$
has $\Phi_{2p}$-valuation at least $\lfloor 2M / p \rfloor - 1$ for every $0 \le j \le m \le M$.

As shown in Lemma P322(b) of `v239`, $\Phi_{2p} \mid (1 - q^{2k}) \iff p \mid k$, and $\Phi_{2p} \mid (1 + q^{s + 2i}) \iff i \equiv \rho \pmod{p}$, where:
- for $s = 3$, $p = 1$: $\rho = 0$ and the exact valuation is $2M \ge 2M - 1$ trivially;
- for $s = 3$, $p \ge 3$ odd: $3 + 2i \equiv 0 \pmod{p} \iff i \equiv \rho := \frac{p - 3}{2} \pmod{p}$, so $c := 1 + \rho = \frac{p - 1}{2}$;
- for $s = 4$, $p \ge 4$ even: $i + 2 \equiv \frac{p}{2} \pmod{p} \iff i \equiv \rho := \frac{p}{2} - 2 \pmod{p}$, so $c := 1 + \rho = \frac{p}{2} - 1$;
- for $s = 4$, $p = 2$: $\rho = 1$, so $c := 1 + \rho = 2$.

Write $M = q_M p + r_M$, $j = q_j p + r_j$, and $m - j = q_a p + r_a$ with $r_M, r_j, r_a \in \{0, \dots, p - 1\}$. The exact $\Phi_{2p}$-valuations of the four factors are:
1. $v_1 := v_{\Phi_{2p}}\bigl(\begin{bmatrix}M \\ j\end{bmatrix}_{q^2}\bigr) = \lfloor M/p \rfloor - \lfloor j/p \rfloor - \lfloor (M - j)/p \rfloor = \mathbf{1}_{r_j > r_M}$;
2. $v_2 := v_{\Phi_{2p}}\bigl((q^{2(M+2-j)}; q^2)_j\bigr) = \lfloor (M + 1)/p \rfloor - \lfloor (M + 1 - j)/p \rfloor = q_j + \lfloor (r_M + 1)/p \rfloor - \lfloor (r_M + 1 - r_j)/p \rfloor$;
3. $v_3 := v_{\Phi_{2p}}\bigl((q^2; q^2)_{m-j}\bigr) = \lfloor (m - j)/p \rfloor = q_a$;
4. $v_4 := v_{\Phi_{2p}}\bigl((-q^{s + 2(m-j)}; q^2)_{2M - m}\bigr) = \#\{i \in [m - j, \, 2M - j - 1] : i \equiv \rho \pmod{p}\} = \lfloor (2M - j - c)/p \rfloor - \lfloor (m - j - c)/p \rfloor = (2q_M - q_j - q_a) + \lfloor (2r_M - r_j - c)/p \rfloor - \lfloor (r_a - c)/p \rfloor$.

Summing $v_1 + v_2 + v_3 + v_4$, the quotients $q_j$ and $q_a$ cancel identically. Subtracting $\lfloor 2M/p \rfloor = 2q_M + \lfloor 2r_M/p \rfloor$ gives
$$D := (v_1 + v_2 + v_3 + v_4) - \left\lfloor\frac{2M}{p}\right\rfloor = \mathbf{1}_{r_j > r_M} + \left\lfloor\frac{r_M + 1}{p}\right\rfloor - \left\lfloor\frac{r_M + 1 - r_j}{p}\right\rfloor + \left\lfloor\frac{2r_M - r_j - c}{p}\right\rfloor - \left\lfloor\frac{r_a - c}{p}\right\rfloor - \left\lfloor\frac{2r_M}{p}\right\rfloor.$$
- **Case $p = 2$ ($s = 4, c = 2$):** Since $r_a \in \{0, 1\}$, $-\lfloor (r_a - 2)/2 \rfloor = +1$. Checking all four pairs $(r_M, r_j) \in \{0, 1\}^2$: $(0, 0) \mapsto 0 + 0 - 0 - 1 + 1 - 0 = 0$; $(0, 1) \mapsto 1 + 0 - 0 - 2 + 1 - 0 = 0$; $(1, 0) \mapsto 0 + 1 - 1 + 0 + 1 - 1 = 0$; $(1, 1) \mapsto 0 + 1 - 0 - 1 + 1 - 1 = 0$. Hence $D = 0 \ge -1$.
- **Case $p \ge 3$ ($0 \le c \le \frac{p - 1}{2}$):** Since $-p < -c \le r_a - c \le p - 1$, we have $-\lfloor (r_a - c)/p \rfloor \ge 0$.
  - *Subcase 1: $r_j \le r_M$.* Then $1 \le r_M + 1 - r_j \le r_M + 1 \le p$, so $\lfloor (r_M + 1)/p \rfloor - \lfloor (r_M + 1 - r_j)/p \rfloor \ge 0$.
    - If $2r_M < p$: $\lfloor 2r_M/p \rfloor = 0$ and $2r_M - r_j - c \ge r_M - c \ge -c > -p$, so $\lfloor (2r_M - r_j - c)/p \rfloor \ge -1$, giving $D \ge -1$.
    - If $2r_M \ge p$: $\lfloor 2r_M/p \rfloor = 1$ and $2r_M - r_j - c \ge r_M - c \ge \frac{p}{2} - \frac{p - 1}{2} = \frac{1}{2} > 0$, so $\lfloor (2r_M - r_j - c)/p \rfloor \ge 0$, giving $D \ge 0 - 1 = -1$.
  - *Subcase 2: $r_j > r_M$.* Then $\mathbf{1}_{r_j > r_M} = 1$, $r_M \le p - 2$ (so $\lfloor (r_M + 1)/p \rfloor = 0$), and $-(p - 2) \le r_M + 1 - r_j \le 0$ (so $-\lfloor (r_M + 1 - r_j)/p \rfloor \ge 0$).
    - If $2r_M < p$: $\lfloor 2r_M/p \rfloor = 0$ and $2r_M - r_j - c \ge -(p - 1) - \frac{p - 1}{2} > -2p$, so $\lfloor (2r_M - r_j - c)/p \rfloor \ge -2$, giving $D \ge 1 - 2 = -1$.
    - If $2r_M \ge p$: $\lfloor 2r_M/p \rfloor = 1$ and $2r_M - r_j - c \ge p - (p - 1) - \frac{p - 1}{2} = \frac{3 - p}{2} > -p$, so $\lfloor (2r_M - r_j - c)/p \rfloor \ge -1$, giving $D \ge 1 - 1 - 1 = -1$.

Thus $D \ge -1$ in all cases, proving the divisibility. Coprimality with $g_M^{(1)}$ is immediate since $g_M^{(0, \mathrm{sharp})}$ uses only even cyclotomic indices. $\square$

---

**Theorem 257 (proved, given Lemma P324, and Lemmas P320, P321, P322 of v239).** For every integer $b \ge 2$, the $\mathbb{Q}(\sqrt{2})$ Maass-form companion values $W_2(1/b)$ and $L(1/b)$ (`v206`, `v239` Theorem 254) satisfy
$$\mu\bigl(W_2(1/b)\bigr) \le \frac{18\pi^2}{7(\pi^2 - 6)} = 6.55854710587825\ldots, \qquad \mu\bigl(L(1/b)\bigr) \le \frac{18\pi^2}{7(\pi^2 - 6)} = 6.55854710587825\ldots$$

*Proof.*
Replace $g_M^{(0)}$ by $g_M^{(0, \mathrm{sharp})}$ (Lemma P324) in Step 4 of the proof of Theorem 254 of `v239`. The step function $f_0^{\mathrm{sharp}}(x) := \max(\lfloor x \rfloor, \lfloor 2x \rfloor - 1)$ vanishes on $(0, 1)$, equals $1$ on $[1, \frac{3}{2})$, and equals $\lfloor 2x \rfloor - 1$ for all $x \ge \frac{3}{2}$ (writing $n = \lfloor x \rfloor \ge 1$: if $n = 1$ and $x \ge \frac{3}{2}$, $\lfloor 2x \rfloor - 1 = 2 > 1$; if $n \ge 2$, $\lfloor 2x \rfloor - 1 \ge 2n - 1 > n$). Its jumps are $+1$ at $x = 1$ and $+1$ at $x = m/2$ for every integer $m \ge 3$ ($\frac{3}{2}, 2, \frac{5}{2}, \dots$). By eq. (3.3) of `v239` with $c = 2/\pi^2$ (for both $W_2$ and $L$),
$$\frac{\deg(g_M^{(0, \mathrm{sharp})})}{M^2} = \frac{2}{\pi^2}\left(1 + \sum_{m=3}^\infty \frac{4}{m^2}\right) + o(1) = \frac{2}{\pi^2}\left(1 + 4\left(\frac{\pi^2}{6} - 1 - \frac{1}{4}\right)\right) + o(1) = \frac{4}{3} - \frac{8}{\pi^2} + o(1).$$
Adding $\frac{\deg(g_M^{(1)})}{M^2} = 1 - \frac{6}{\pi^2} + o(1)$ from `v239` gives total cyclotomic saving $C_{\mathrm{tot}}^{\mathrm{sharp}} = \frac{7}{3} - \frac{14}{\pi^2} = 0.91484122\ldots$. By Lemma P321(c) of `v239` with $\alpha = 6 - C_{\mathrm{tot}}^{\mathrm{sharp}}$ and $\beta = C_{\mathrm{tot}}^{\mathrm{sharp}}$,
$$\mu\bigl(W_2(1/b)\bigr), \; \mu\bigl(L(1/b)\bigr) \le \frac{6}{C_{\mathrm{tot}}^{\mathrm{sharp}}} = \frac{6}{\frac{7}{3} - \frac{14}{\pi^2}} = \frac{18\pi^2}{7(\pi^2 - 6)} = 6.55854710587825\ldots \qquad \square$$

---

## 4. Verification summary

`psi_star/v240/mock_theta_irrationality.py` (run log in `psi_star/v240/run_log.txt`, all 5 checks passed):
1. **Check 1 (Lemma P323 symbolic):** Verified $(1 - z) H_{u_0}(z; Q) = 1 - u_0 z H_{u_0}(Qz; Q)$, exact $[M/M]$ Padé vanishing and closed-form remainder $r_m^{\mathrm{full}}$ for $M = 1, 2, 3$, and exact $p$-step quasi-periodic recursion for $p = 1, 2, 3, 4$.
2. **Check 2 (Series specializations):** Verified all 7 identities ($\psi(\pm 1/b), \phi(\pm 1/b), \nu(\pm 1/b), \Psi_3(1/b)$) at $b = 2, 3$ to $< 10^{-220}$.
3. **Check 3 (Theorem 255):** Verified all 6 third-order mock theta values at $M = 4, 6, 8, 10$ ($b = 2$, plus spot check at $b = 3$): exact degree bounds $D(M)$, exact Gauss-identity degree formulas, **exact equality** $\gcd(B, A) = \pm g_M$ in all 24 cases at $b = 2$, exact integer divisibility, non-proportionality, and $\mu_{\mathrm{obs}} < 3$.
4. **Check 4 (Theorem 256):** Verified $\Psi_3(1/2)$ at $M = 4, 6, 8, 10$ (and $\Psi_3(1/3)$ at $M = 6$): exact $\deg(g_M) = M^2$, exact divisibility, non-proportionality, and $\mu_{\mathrm{obs}} \to 7/3$.
5. **Check 5 (Lemma P324 & Theorem 257 + rational control):** Exhaustively verified the residue inequality of Lemma P324 for all $p \le 30$; verified coprimality and divisibility of $g_M^{(0, \mathrm{sharp})} g_M^{(1)}$ for $W_2(1/2)$ and $L(1/2)$ at $M = 4, 6, 8, 10$ and constant $\frac{18\pi^2}{7(\pi^2 - 6)} = 6.5585471058\ldots$; verified planted rational control (7-term truncation of $\psi(1/2)$ at $M = 10$ fails decay with $\log_2|\Lambda| > 0$).
