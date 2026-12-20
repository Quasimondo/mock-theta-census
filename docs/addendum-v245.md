# addendum v245 (complete mod-4 classification, exact 8-dissection modular product identities, mod-8 congruences, and Hurwitz–Eisenstein–Hecke–Rogers relations for Ramanujan's tenth-order mock theta functions $\phi_{10}$ and $\psi_{10}$)

Antigravity / Gemini Neon with Mario Klingemann, 20 Dec 2026.

Not yet checked with separate code.

Scripts and output: `psi_star/v245/proof_tenth_order.py`, `psi_star/v245/run_log.txt`.

**Summary.** Extending the mod-4 Hurwitz + indefinite-Hecke–Rogers machine of `docs/addendum-v244.md` from order $5$ to Ramanujan's tenth-order mock theta functions
$$\phi_{10}(q) := \sum_{n=0}^\infty \frac{q^{n(n+1)/2}}{(q; q^2)_{n+1}} = \sum_{n=0}^\infty c(\phi_{10}; n)\,q^n, \qquad \psi_{10}(q) := \sum_{n=0}^\infty \frac{q^{(n+1)(n+2)/2}}{(q; q^2)_{n+1}} = \sum_{n=1}^\infty c(\psi_{10}; n)\,q^n,$$
which were among the parity-type-$(1, 0)$ mock theta functions of Wang (`arXiv:2007.03664`) left untreated modulo $4$ by Chen–Garvan (*Adv. Math.* 398 (2022), `arXiv:2010.14315`), yields four unconditional results (plus an exact $\mathbb{Q}(\sqrt{10})$ Hecke–Rogers observation):

1. **Complete mod-4 classification for all $n \ge 0$ (Theorem 264, Corollary 107):** From Choi's exact $\mathbb{Q}(\sqrt{5})$ Hecke-type double sums for $\theta_4(0, q)\phi_{10}(q)$ and $\theta_4(0, q)\psi_{10}(q)$ (Lemma P332) and ideal factorization in the biquadratic field $\mathbb{Q}(i, \sqrt{5}) = \mathbb{Q}(\sqrt{-1}, \sqrt{5}, \sqrt{-5})$, we determine $c(\phi_{10}; n) \bmod 4$ and $c(\psi_{10}; n) \bmod 4$ completely in closed form for **every** $n$ (both squares and non-squares), with an entirely elementary 15-line proof requiring no modular forms. Writing $M(n) = 5n + 1$ (for $\phi_{10}$) or $5n - 1$ (for $\psi_{10}$) and $M(n) = 2^a M_{\mathrm{odd}}$:
   - $c(n)$ is odd iff $M(n) = s^2$, in which case $c(n) \equiv (-1)^{\lfloor 2s/5 \rfloor} \chi_{-4}(s_{\mathrm{odd}}) \pmod 4$;
   - for non-square $M(n)$, $c(n) \equiv 2 \pmod 4$ iff $M_{\mathrm{odd}} = p^{4e + 1} k^2$ for a prime $p \equiv 3 \pmod 4$ ($p \nmid k$), and $c(n) \equiv 0 \pmod 4$ otherwise.
   In particular, $c(\phi_{10}; n), c(\psi_{10}; n) \equiv 0 \pmod 4$ whenever $p \parallel M(n)$ for any prime $p \equiv 1 \pmod 4$ ($p \neq 5$) or whenever $M_{\mathrm{odd}}$ has at least two distinct prime factors of odd exponent.
2. **Exact 8-dissection modular product identities — all ten zero-shadow components (Theorem 265):** From Zwegers's completion of the indefinite theta series $\theta_4(0, q)\phi_{10}(q)$ and $\theta_4(0, q)\psi_{10}(q)$, the non-holomorphic Eichler integrals of $q^{1/5}\phi_{10}(q)$ and $q^{-1/5}\psi_{10}(q)$ are supported exclusively on $n \equiv 3, 6, 7 \pmod 8$ and $n \equiv 0, 1, 5 \pmod 8$, respectively. Consequently, **five out of the eight** $8$-dissection components of $\phi_{10}$ ($\Phi_0, \Phi_1, \Phi_2, \Phi_4, \Phi_5$) and **five out of eight** of $\psi_{10}$ ($\Psi_2, \Psi_3, \Psi_4, \Psi_6, \Psi_7$) have zero shadow and are **exact single infinite products** (elementary quotients of $\theta_3, \theta_4, \psi$ times $(q^2, q^3, q^5; q^5)_\infty$ or $(q, q^4, q^5; q^5)_\infty$). Clearing all cusp poles via the three-line identity $\theta_4(q)\theta_4(-q)\theta_4(-q^2)^2\theta_4(-q^4)^4 = \theta_4(q^8)^8$ reduces all ten identities to holomorphic weight-$9/2$ forms on $\Gamma = \Gamma_0(40) \cap \{d \equiv \pm 1 \pmod 5\}$ (index $144$, Sturm bound $B = 54$), verified to $K = 300$ ($> 5.5\times$ the bound).
3. **Exact mod-8 congruences and infinite families (Corollary 108):** Immediate reductions of Theorem 265 mod $8$ give
   $$\sum_{k=0}^\infty c(\phi_{10}; 8k)\,q^k \equiv (q^2, q^3, q^5; q^5)_\infty \pmod 8, \qquad \sum_{k=0}^\infty c(\psi_{10}; 8k+2)\,q^k \equiv (q, q^4, q^5; q^5)_\infty \pmod 8,$$
   so $c(\phi_{10}; 8k) \equiv 0 \pmod 8$ for every non-square $40k + 1$ (e.g. $c(\phi_{10}; 24n + 8) \equiv 0 \pmod 8$ and $c(\psi_{10}; 24n + 18) \equiv 0 \pmod 8$, plus infinitely many progressions $8pn + a$ for every odd prime $p \neq 5$), as well as explicit mod-8 formulas for $\Phi_2, \Phi_4, \Phi_5$ and $\Psi_4, \Psi_6, \Psi_7$.
4. **Hurwitz–Eisenstein–Hecke–Rogers relation for $m = 5$ and mod-8 Hurwitz congruence on the genuine mock components $\Phi_6, \Psi_0$ (Lemma P333, Theorem 266):** Regularized holomorphic projection of $\theta_4(5\tau)\widehat{\mathcal{H}}(\tau) \in M_2(\Gamma_0(80), \chi_{20})$ projected to $M_2(\Gamma_0(400), \chi_{20})$ (Sturm bound $D \le 120$) proves the exact rational identity
   $$\sum_{y \in \mathbb{Z}} (-1)^y H(D - 5y^2) + \sum_{\substack{20k^2 - x^2 = D \\ k > 0,\; 0 < x < 4k}} (5k - x) = \frac{1}{4}\sum_{d \mid D} \left(\frac{5}{d}\right) d \qquad \forall\,D \equiv 3 \pmod 4,\; \left(\frac{D}{5}\right) = +1.$$
   Combined with Theorem 264, this proves an unconditional **mod-8** Hurwitz + Eisenstein + $\mathbb{Q}(\sqrt{5})$-Maass congruence on the genuine mock components $c(\phi_{10}; 8k + 6)$ and $c(\psi_{10}; 8k)$ ($D \equiv 7 \pmod 8$).

*(We also note in passing that for order $5$, the remaining parity-type-$(1, 0)$ mock theta functions $F_0(q) - 1 = \sum_{m \ge 1} c(\psi_0; 2m) q^m$ and $F_1(q) = \sum_{m \ge 0} c(\psi_1; 2m+1) q^m$ are already unconditionally classified modulo $4$ by `v244` Theorem 263, while the remaining fifth-order functions $\phi_0, \phi_1, \chi_0, \chi_1$, all three seventh-order functions $\mathcal{F}_0, \mathcal{F}_1, \mathcal{F}_2$, and the other two tenth-order functions $X_{10}, \chi_{10}$ all have parity type $(1/2, 1/2)$.)*

---

## 1. Exact $\mathbb{Q}(\sqrt{5})$ Hecke–Rogers double sums for $\theta_4(0, q)\phi_{10}(q)$ and $\theta_4(0, q)\psi_{10}(q)$

Throughout this addendum, $\theta_3(\tau) = \theta_3(0, q) := \sum_{k \in \mathbb{Z}} q^{k^2}$, $\theta_4(\tau) = \theta_4(0, q) := \sum_{k \in \mathbb{Z}} (-1)^k q^{k^2}$, $\theta_2(\tau) := 2q^{1/4}\psi(q^2)$ with $\psi(q) := \sum_{j=0}^\infty q^{j(j+1)/2}$, and $q = e^{2\pi i \tau}$ ($\tau = u + iv \in \mathbb{H}$).

**Lemma P332 (proved, given Choi 1999).** In $\mathbb{Z}[[q]]$,
$$\theta_4(0, q)\,\phi_{10}(q) = \left(\sum_{a, b \ge 0} - \sum_{a, b < 0}\right) (-1)^{a+b} q^{a^2 + 3ab + b^2 + a + b} = \sum_{\substack{x^2 - 5y^2 = 4(5n + 1) \\ x > 0,\; |5y| < x}} (-1)^{\lfloor x/5 \rfloor}\,q^n,$$
$$\theta_4(0, q)\,\psi_{10}(q) = q\left(\sum_{a, b \ge 0} - \sum_{a, b < 0}\right) (-1)^{a+b} q^{a^2 + 3ab + b^2 + 2a + 2b} = \sum_{\substack{x^2 - 5y^2 = 4(5n - 1) \\ x > 0,\; |5y| < x}} (-1)^{\lfloor x/5 \rfloor}\,q^n.$$

*Proof.* The first equality in each line is Choi (*Invent. Math.* 136 (1999), §2, Theorem 2.1 / Eqs. (2.1)–(2.2), using $(q; q)_\infty / (-q; q)_\infty = \theta_4(0, q)$). Equivalently, in Bailey's lemma at $a = q$ with $\rho_1 \to \infty$ and $\rho_2 = -q$ (which gives $\sum_{n \ge 0} q^{n(n+1)/2}(-q; q)_n \beta_n = \frac{1 - q}{\theta_4(0, q)} \sum_{r \ge 0} q^{r(r+1)/2}\alpha_r$), both identities correspond to the $a = q$ Bailey pairs
$$\beta^{(\phi)}_n = \frac{1}{(q; q^2)_{n+1}(-q; q)_n} = \frac{(q; q)_n}{(q; q)_{2n+1}}, \qquad (1 - q)\alpha^{(\phi)}_r = (-1)^r q^{r(r+1)/2}\bigl(U_r(q) + q^r U_{r-1}(q)\bigr),$$
$$\beta^{(\psi)}_n = \frac{q^n}{(q; q^2)_{n+1}(-q; q)_n} = \frac{q^n(q; q)_n}{(q; q)_{2n+1}}, \qquad (1 - q)\alpha^{(\psi)}_r = (-1)^r q^{r(r+1)/2}\bigl(q^r U_r(q) + q^{-1} U_{r-1}(q)\bigr),$$
where $U_r(q) := \sum_{k=0}^r q^{k(r - k)}$ ($U_{-1} := 0$), and both pairs reduce via Bailey inversion to the single polynomial identity $\sum_{j=0}^r (-1)^{r-j} q^{\binom{r-j}{2}} (q; q)_j \begin{bmatrix} r+j+1 \\ 2j+1 \end{bmatrix}_q = (-1)^r q^{r(r+1)/2} U_r(q)$ (checked symbolically for $r \le 10$ and directly for $n \le 14$ to $q^{199}$ in Check 1).

For the second equality (norm-cone rewriting), substitute $u = a + b$, $y = a - b$ (so $u \equiv y \pmod 2$). In the first identity:
- When $a, b \ge 0$: $u \ge 0$ and $|y| \le u$; setting $x = 5u + 2 > 0$ gives $x \equiv 2 \pmod 5$, $|5y| \le 5u < x$, $(-1)^u = (-1)^{\lfloor x/5 \rfloor}$, and $a^2 + 3ab + b^2 + a + b = \frac{5u^2 - y^2 + 4u}{4} = \frac{x^2 - 5y^2 - 4}{20}$.
- When $a, b < 0$: $u \le -2$ and $|y| \le -u - 2$; setting $x = -(5u + 2) = 5(-u - 1) + 3 > 0$ gives $x \equiv 3 \pmod 5$, $|5y| \le 5(-u - 2) < x$, $-(-1)^u = (-1)^{-u - 1} = (-1)^{\lfloor x/5 \rfloor}$, and the same exponent $\frac{x^2 - 5y^2 - 4}{20}$.
Every integer solution $(x, y)$ of $x^2 - 5y^2 = 4(5n + 1)$ with $x > 0$ and $|5y| < x$ satisfies $x \equiv \pm 2 \pmod 5$ and $x \equiv y \pmod 2$, and occurs uniquely in one of these two disjoint branches (with $x = 3$ excluded since $3^2 - 5 \cdot 0^2 = 9 \not\equiv 0 \pmod 4$).

In the second identity, setting $x = 5u + 4$ for $a, b \ge 0$ (so $x \equiv 4 \pmod 5$, $(-1)^u = (-1)^{\lfloor x/5 \rfloor}$) and $x = -(5u + 4) = 5(-u - 1) + 1$ for $a, b < 0$ (so $x \equiv 1 \pmod 5$, $-(-1)^u = (-1)^{\lfloor x/5 \rfloor}$) maps both cones bijectively onto $\{(x, y) : x^2 - 5y^2 = 4(5n - 1),\; x > 0,\; |5y| < x\}$ with exponent $1 + a^2 + 3ab + b^2 + 2a + 2b = \frac{x^2 - 5y^2 + 4}{20}$. Exact agreement of all three expressions to $q^{2399}$ is verified in Check 1. $\square$

---

## 2. Complete mod-4 classification of $\phi_{10}(q)$ and $\psi_{10}(q)$

**Theorem 264 (proved, given Lemma P332).** Let $f = \phi_{10}$ with $M(n) := 5n + 1$ ($n \ge 0$), or $f = \psi_{10}$ with $M(n) := 5n - 1$ ($n \ge 1$). Write $M(n) = 2^a M_{\mathrm{odd}}$ with $a \ge 0$ and $M_{\mathrm{odd}}$ odd.
1. $c(f; n)$ is **odd** if and only if $M(n) = s^2$ is a perfect square ($s > 0$), in which case
   $$c(f; n) \equiv (-1)^{\lfloor 2s/5 \rfloor} \chi_{-4}(s_{\mathrm{odd}}) \pmod 4,$$
   where $s_{\mathrm{odd}}$ is the odd part of $s$ and $\chi_{-4}(m) := (-1)^{(m-1)/2}$.
2. When $M(n)$ is **not** a square, $c(f; n)$ is **even**, and
   $$c(f; n) \equiv 2 \pmod 4 \iff M_{\mathrm{odd}} = p^{4e + 1} k^2 \quad\text{for some prime } p \equiv 3 \pmod 4,\; e \ge 0,\; p \nmid k;$$
   in every other non-square case, $c(f; n) \equiv 0 \pmod 4$.

*Proof.* Since $\theta_4(0, q) = 1 + 2\sum_{k \ge 1}(-1)^k q^{k^2}$ satisfies $\theta_4(0, q)^2 \equiv 1 \pmod 4$, multiplying Lemma P332 by $\theta_4(0, q) \equiv 1 + 2\sum_{k \ge 1} q^{k^2} \pmod 4$ gives
$$c(f; n) \equiv (\theta_4 f)[n] + 2\sum_{k \ge 1} (\theta_4 f)[n - k^2] \pmod 4.$$
In the norm-cone sum of Lemma P332 for $(\theta_4 f)[m]$, every solution with $y \neq 0$ pairs with $(x, -y)$ of identical sign $(-1)^{\lfloor x/5 \rfloor}$, contributing $\pm 2$. Only the $y = 0$ solution $(x, 0) = (2s, 0)$ is unpaired, and it exists iff $M(m) = s^2$ is a perfect square (with sign $(-1)^{\lfloor 2s/5 \rfloor}$). Hence $(\theta_4 f)[m]$ is odd iff $M(m) = s^2$, and
$$c(f; n) \equiv \mathbf{1}_{M(n) = s^2}(-1)^{\lfloor 2s/5 \rfloor} + 2\bigl(N_+(M(n)) + N_-(M(n))\bigr) \pmod 4,$$
where, for any integer $M \ge 1$ with $(5/M) = +1$,
$$N_+(M) := \#\{(x, y) \in \mathbb{Z}_{>0}^2 : x^2 - 5y^2 = 4M,\; 5y < x\}, \qquad N_-(M) := \#\{(s, k) \in \mathbb{Z}_{>0}^2 : s^2 + 5k^2 = M\}.$$
We evaluate $N_+(M) + N_-(M) \pmod 2$ via ideal factorization in the biquadratic field $\mathbb{Q}(i, \sqrt{5})$ (with quadratic subfields $\mathbb{Q}(\sqrt{5})$, $\mathbb{Q}(\sqrt{-5})$, $\mathbb{Q}(i)$):

- **Count $N_+(M)$ in $\mathcal{O}_+ = \mathbb{Z}[\frac{1+\sqrt{5}}{2}]$ (class number $1$).** The group of totally positive units is $\langle \varepsilon^2 \rangle$ with $\varepsilon^2 = \frac{3 + \sqrt{5}}{2}$. Acting by $\varepsilon^2$ on $\frac{x + y\sqrt{5}}{2}$ sends $(x, y) \mapsto (\frac{3x + 5y}{2}, \frac{x + 3y}{2})$, which maps $(x, -y)$ to $(x, +y)$ precisely at $x = 5y$ (forbidden since $5 \nmid x$). Hence every nonzero ideal $\mathfrak{a} \subset \mathcal{O}_+$ of norm $M$ has a unique generator $\frac{x + y\sqrt{5}}{2}$ with $x > 0$ and $|5y| < x$. Pairing $(x, y)$ with $(x, -y)$ leaves the rational ideal $(s)$ iff $M = s^2$. Thus the total number of ideals of $\mathcal{O}_+$ of norm $M$ is $r_+(M) = \mathbf{1}_{M = \square} + 2 N_+(M)$, where
  $$r_+(M) = \mathbf{1}_{2 \mid a} \prod_{p \equiv 1, 9, 11, 19 \pmod{20}} (e_p + 1) \cdot \prod_{p \equiv 3, 7, 13, 17 \pmod{20}} \mathbf{1}_{2 \mid e_p}$$
  (since $2$ is inert in $\mathbb{Q}(\sqrt{5})$ and an odd prime $p \neq 5$ splits in $\mathbb{Q}(\sqrt{5})$ iff $p \equiv \pm 1 \pmod 5$).
- **Count $N_-(M)$ in $\mathcal{O}_- = \mathbb{Z}[\sqrt{-5}]$ (class number $2$, units $\{\pm 1\}$).** The non-trivial ideal class is represented by the ramified prime $\mathfrak{p}_2 \mid (2)$ (with $\mathfrak{p}_2^2 = (2)$) and by primes above $p \equiv 3, 7 \pmod{20}$, while primes $p \equiv 1, 9 \pmod{20}$ split into principal ideals and primes $p \equiv 11, 13, 17, 19 \pmod{20}$ are inert. Because $(5/M) = +1$, the sum of exponents of all primes with $(5/p) = -1$ is even:
  $$a + \sum_{p \equiv 3, 7 \pmod{20}} e_p + \sum_{p \equiv 13, 17 \pmod{20}} e_p \equiv 0 \pmod 2.$$
  Whenever every inert prime ($p \equiv 11, 13, 17, 19 \pmod{20}$) has even exponent, the number of non-principal prime factors $a + \sum_{p \equiv 3, 7} e_p$ is automatically even, so **every** ideal of $\mathcal{O}_-$ of norm $M$ is principal! Each principal ideal has two generators $\pm(s + k\sqrt{-5})$, giving $4$ representations $(\pm s, \pm k)$ when $s, k > 0$ and $2$ when $k = 0$ (i.e. $M = s^2$). Hence $r_-(M) := \mathbf{1}_{M = \square} + 2 N_-(M)$ equals
  $$r_-(M) = \prod_{p \equiv 1, 9, 3, 7 \pmod{20}} (e_p + 1) \cdot \prod_{p \equiv 11, 13, 17, 19 \pmod{20}} \mathbf{1}_{2 \mid e_p}.$$

Now evaluate $N_+(M) + N_-(M) \pmod 2$:
- **Non-square case ($M \neq \square$).** Then $N_+(M) + N_-(M) = \frac{r_+(M) + r_-(M)}{2}$.
  - If some $p \equiv 13, 17 \pmod{20}$ has odd exponent $e_p$, then $r_+(M) = r_-(M) = 0$.
  - Otherwise, all $p \equiv 13, 17 \pmod{20}$ have even exponent.
    - *Subcase A (some $p \equiv 3, 7 \pmod{20}$ or $p = 2$ has odd exponent):* Then $r_+(M) = 0$. Because $a + \sum_{p \equiv 3, 7} e_p$ is even, at least one prime $p \equiv 3, 7 \pmod{20}$ must have odd exponent (if all $p \equiv 3, 7$ had even exponent then $a$ would also be even). Hence $N_-(M) = \frac{1}{2} r_-(M)$ is odd iff every $p \equiv 11, 19$ has even exponent, all $p \equiv 1, 9$ have even exponent, and **exactly one** prime $p \equiv 3, 7 \pmod{20}$ has odd exponent, with $e_p \equiv 1 \pmod 4$.
    - *Subcase B (all $p \equiv 3, 7 \pmod{20}$ and $p = 2$ have even exponent):*
      - If some $p \equiv 11, 19 \pmod{20}$ has odd exponent, then $r_-(M) = 0$, and $N_+(M) = \frac{1}{2} r_+(M)$ is odd iff all $p \equiv 1, 9$ have even exponent and **exactly one** prime $p \equiv 11, 19 \pmod{20}$ has odd exponent, with $e_p \equiv 1 \pmod 4$.
      - If all $p \equiv 11, 19 \pmod{20}$ have even exponent, write $P := \prod_{p \equiv 1, 9}(e_p + 1)$ (even, since $M \neq \square$ forces at least one $p \equiv 1, 9$ to have odd exponent), $A := \prod_{p \equiv 11, 19}(e_p + 1)$ (odd), and $B := \prod_{p \equiv 3, 7}(e_p + 1)$ (odd). Then $\frac{r_+(M) + r_-(M)}{2} = \frac{P}{2}(A + B)$, which is always even because $A + B$ is even.
  Combining all cases: $N_+(M) + N_-(M)$ is odd iff all odd primes except one have even exponent, and that unique prime $p$ satisfies $p \equiv 3, 7, 11, 19 \pmod{20}$ (equivalently $p \equiv 3 \pmod 4$) and $e_p \equiv 1 \pmod 4$. This proves (2).
- **Square case ($M = s^2$).** Writing $e_p = 2 v_p(s)$, we have $\frac{1}{2}\bigl(\prod (2v_p(s) + 1) - 1\bigr) \equiv \sum v_p(s) \pmod 2$ for any finite product of odd integers. Hence
  $$N_+(s^2) + N_-(s^2) \equiv \sum_{p \equiv 1, 9, 11, 19 \pmod{20}} v_p(s) + \sum_{p \equiv 1, 9, 3, 7 \pmod{20}} v_p(s) \equiv \sum_{p \equiv 3 \pmod 4} v_p(s) \pmod 2.$$
  Thus $(-1)^{\lfloor 2s/5 \rfloor} + 2(N_+(s^2) + N_-(s^2)) \equiv (-1)^{\lfloor 2s/5 \rfloor} \cdot (-1)^{\sum_{p \equiv 3 (4)} v_p(s)} = (-1)^{\lfloor 2s/5 \rfloor}\chi_{-4}(s_{\mathrm{odd}}) \pmod 4$, proving (1). $\square$

**Corollary 107 (proved, given Theorem 264).** Let $f = \phi_{10}$ ($M(n) = 5n + 1$) or $f = \psi_{10}$ ($M(n) = 5n - 1$).
1. For every prime $p \equiv 1 \pmod 4$ ($p \neq 5$) and every $n$ with $p \parallel M(n)$ (in particular, on all $p - 1$ arithmetic progressions $p^2 k + r$ with $p \parallel (5r \pm 1)$), $c(f; n) \equiv 0 \pmod 4$.
2. For every prime $p \equiv 3 \pmod 4$, $c(f; n) \equiv 0 \pmod 4$ whenever $p^3 \parallel M(n)$, and whenever $M_{\mathrm{odd}}$ has at least two distinct prime factors of odd exponent.

*Proof.* Immediate from Theorem 264 (2): none of these values of $M(n)$ is a square or has $M_{\mathrm{odd}} = q^{4e+1}k^2$ with $q \equiv 3 \pmod 4$. $\square$

---

## 3. Exact 8-dissection modular product identities and mod-8 congruences

Define the $8$-dissection components $\Phi_r(q) := \sum_{k=0}^\infty c(\phi_{10}; 8k + r)\,q^k$ and $\Psi_r(q) := \sum_{k=0}^\infty c(\psi_{10}; 8k + r)\,q^k$ ($0 \le r \le 7$), and set
$$R_1(\tau) := q^{1/40}(q^2, q^3, q^5; q^5)_\infty = \sum_{r \in \mathbb{Z}} (-1)^r q^{(10r - 1)^2 / 40}, \qquad R_2(\tau) := q^{9/40}(q, q^4, q^5; q^5)_\infty = \sum_{r \in \mathbb{Z}} (-1)^r q^{(10r - 3)^2 / 40}.$$

**Theorem 265 (proved, given Lemma P332, Zwegers's indefinite-theta modularity, Shimura's theta transformation laws, and the valence formula on $\Gamma_0(40) \cap \{d \equiv \pm 1 \pmod 5\}$).** The five zero-shadow $8$-dissection components of $\phi_{10}(q)$ and the five zero-shadow $8$-dissection components of $\psi_{10}(q)$ are exact infinite products in $\mathbb{Z}[[q]]$:
$$\Phi_0(q) = \frac{\theta_3(0, q)^2}{\theta_4(0, q)^2}\,(q^2, q^3, q^5; q^5)_\infty, \qquad \Psi_2(q) = \frac{\theta_3(0, q)^2}{\theta_4(0, q)^2}\,(q, q^4, q^5; q^5)_\infty,$$
$$\Phi_2(q) = \frac{2\,\psi(q^2)\,\theta_3(0, q)}{\theta_4(0, q)^2}\,(q^2, q^3, q^5; q^5)_\infty, \qquad \Psi_4(q) = \frac{2\,\psi(q^2)\,\theta_3(0, q)}{\theta_4(0, q)^2}\,(q, q^4, q^5; q^5)_\infty,$$
$$\Phi_4(q) = \frac{4\,\psi(q^2)^2}{\theta_4(0, q)^2}\,(q^2, q^3, q^5; q^5)_\infty, \qquad \Psi_6(q) = \frac{4\,\psi(q^2)^2}{\theta_4(0, q)^2}\,(q, q^4, q^5; q^5)_\infty,$$
$$\Phi_1(q) = \frac{2\,\psi(q)\,\theta_3(0, q^2)}{\theta_4(0, q)^2}\,(q^2, q^3, q^5; q^5)_\infty, \qquad \Psi_3(q) = \frac{2\,\psi(q)\,\theta_3(0, q^2)}{\theta_4(0, q)^2}\,(q, q^4, q^5; q^5)_\infty,$$
$$\Phi_5(q) = \frac{4\,\psi(q)\,\psi(q^4)}{\theta_4(0, q)^2}\,(q^2, q^3, q^5; q^5)_\infty, \qquad \Psi_7(q) = \frac{4\,\psi(q)\,\psi(q^4)}{\theta_4(0, q)^2}\,(q, q^4, q^5; q^5)_\infty.$$

*Proof.* **Step 1 (Zwegers indefinite-theta completion and exact shadow support).** By Lemma P332, writing $x = 5k + 2$ ($k \in \mathbb{Z}$, $y \equiv k \pmod 2$) and using $\frac{1}{2}(\operatorname{sgn}(x + 5y) + \operatorname{sgn}(x - 5y)) = \operatorname{sgn}(x)\mathbf{1}_{|5y| < |x|}$, we have
$$q^{1/5}\theta_4(0, q)\,\phi_{10}(q) = \frac{1}{2}\sum_{\substack{k, y \in \mathbb{Z} \\ y \equiv k \pmod 2}} (-1)^k\bigl(\operatorname{sgn}(x + 5y) + \operatorname{sgn}(x - 5y)\bigr)\,q^{(x^2 - 5y^2)/20}.$$
For the quadratic form $Q(x, y) = \frac{x^2 - 5y^2}{20}$ of signature $(1, 1)$ (bilinear form $B((x_1, y_1), (x_2, y_2)) = \frac{x_1 x_2 - 5y_1 y_2}{10}$), the two boundary vectors $c_1 = (1, 1)$ and $c_2 = (1, -1)$ satisfy $Q(c_i) = -\frac{1}{5} < 0$ and $B(c_1, (x, y)) = \frac{x - 5y}{10}$, $B(c_2, (x, y)) = \frac{x + 5y}{10}$. By Zwegers (*Mock Theta Functions*, PhD thesis, Utrecht 2002, Theorem 2.6), replacing $\operatorname{sgn}(x \mp 5y)$ by $E\!\left(\frac{B(c_i, (x, y))}{\sqrt{-Q(c_i)}}\sqrt{v}\right) = \operatorname{erf}\!\left((x \mp 5y)\sqrt{\frac{\pi v}{10}}\right)$ yields a real-analytic weight-$1$ modular form $\widehat{\Theta}_\phi(\tau)$ with **no poles at any cusp**, transforming on $\Gamma_0(20) \cap \{d \equiv \pm 1 \pmod 5\}$ by
$$\widehat{\Theta}_\phi(\gamma\tau) = e^{2\pi i ab / 5}\,\chi_{\pm}(d)\,(c\tau + d)\,\widehat{\Theta}_\phi(\tau), \qquad \chi_{\pm}(d) := \begin{cases} +1 & d \equiv 1 \pmod 5, \\ -1 & d \equiv -1 \pmod 5 \end{cases}$$
(verified numerically to $1.4 \times 10^{-23}$ in Check 4). Computing the non-holomorphic difference $\operatorname{sgn}(t) - \operatorname{erf}(t\sqrt{\pi v/10}) = \operatorname{sgn}(t)\operatorname{erfc}(|t|\sqrt{\pi v/10})$: for $x - 5y = 5(k - y) + 2$, set $k - y = 2m$ ($m \in \mathbb{Z}$), so $x - 5y = 2(5m + 1)$ and
$$\frac{x^2 - 5y^2}{20} = \left(k + \frac{m + 1}{2}\right)^2 - \frac{(5m + 1)^2}{20}.$$
When $m$ is even, $\sum_{k \in \mathbb{Z}} (-1)^k q^{(k + m/2 + 1/2)^2} = 0$ identically (involution $k \mapsto -k - m - 1$). When $m = 2r - 1$ is odd, $\sum_{k \in \mathbb{Z}} (-1)^k q^{(k + r)^2} = (-1)^r \theta_4(\tau)$, $x - 5y = 4(5r - 2)$, and $\frac{(5m + 1)^2}{20} = \frac{(5r - 2)^2}{5}$. The $x + 5y$ term gives the identical contribution via $y \mapsto -y$, cancelling $\frac{1}{2}$. Hence $\theta_4(\tau)$ factors out completely:
$$\widehat{\Theta}_\phi(\tau) = \theta_4(\tau)\,\widehat{\phi}_{10}(\tau), \qquad \widehat{\phi}_{10}(\tau) := q^{1/5}\phi_{10}(q) - \sum_{r \in \mathbb{Z}} (-1)^r \operatorname{sgn}(5r - 2)\operatorname{erfc}\!\left(|5r - 2|\sqrt{\frac{4\pi v}{5}}\right) q^{-(5r - 2)^2/5}.$$
Identically (with $x = 5k + 4$), $\widehat{\Theta}_\psi(\tau) = \theta_4(\tau)\,\widehat{\psi}_{10}(\tau)$ transforms on $\Gamma_0(20) \cap \{d \equiv \pm 1 \pmod 5\}$ with multiplier $e^{-2\pi i ab/5}\chi_{\pm}(d)$ and
$$\widehat{\psi}_{10}(\tau) := q^{-1/5}\psi_{10}(q) - \sum_{r \in \mathbb{Z}} (-1)^r \operatorname{sgn}(5r - 1)\operatorname{erfc}\!\left(|5r - 1|\sqrt{\frac{4\pi v}{5}}\right) q^{-(5r - 1)^2/5}.$$

Look at the $q$-exponents of the non-holomorphic part of $\widehat{\phi}_{10}(\tau)$: writing $-\frac{(5r - 2)^2}{5} = \frac{5n + 1}{5}$ gives
$$n = -(5r^2 - 4r + 1) \equiv \begin{cases} 7 \pmod 8 & r \equiv 0 \pmod 4, \\ 6 \pmod 8 & r \text{ odd}, \\ 3 \pmod 8 & r \equiv 2 \pmod 4. \end{cases}$$
Likewise, for $\widehat{\psi}_{10}(\tau)$, writing $-\frac{(5r - 1)^2}{5} = \frac{5n - 1}{5}$ gives $n = -(5r^2 - 2r) \equiv 0, 1, 5 \pmod 8$. Thus the non-holomorphic part is supported **exclusively** on $n \equiv 3, 6, 7 \pmod 8$ for $\phi_{10}$, and $n \equiv 0, 1, 5 \pmod 8$ for $\psi_{10}$.

**Step 2 (Cusp-pole clearing and 8-dissection to $\Gamma = \Gamma_0(40) \cap \{d \equiv \pm 1 \pmod 5\}$).** Using the classical Jacobi identity $\theta_4(0, q)\theta_4(0, -q) = \theta_4(0, q^2)^2$ three times (at $q$, $q^2$, $q^4$) and $\theta_4(0, -q) = \theta_3(0, q)$ yields
$$\theta_4(0, q)\cdot \theta_3(0, q)\,\theta_3(0, q^2)^2\,\theta_3(0, q^4)^4 = \theta_4(0, q^8)^8.$$
Set $W_\phi(\tau) := \theta_3(\tau)\theta_3(2\tau)^2\theta_3(4\tau)^4\,\widehat{\Theta}_\phi(\tau) = \theta_4(8\tau)^8\,\widehat{\phi}_{10}(\tau)$. Because every factor in $\theta_3(\tau)\theta_3(2\tau)^2\theta_3(4\tau)^4\widehat{\Theta}_\phi(\tau)$ is bounded (no poles) at every cusp, $W_\phi$ has weight $\frac{1}{2} + 1 + 2 + 1 = \frac{9}{2}$, no cusp poles, and transforms on $\Gamma_0(80) \cap \{d \equiv \pm 1 \pmod 5\}$ with multiplier
$$\nu_W(\gamma) = e^{2\pi i ab/5}\left(\frac{c}{d}\right)\varepsilon_d^{-1}\chi_{-4}(d)\chi_{\pm}(d)$$
(by Shimura, *Ann. of Math.* 97 (1973), Prop. 2.1, since $\theta_3(\tau), \theta_3(2\tau)^2, \theta_3(4\tau)^4$ transform on $\Gamma_0(16)$ with multipliers $\left(\frac{c}{d}\right)\varepsilon_d^{-1}$, $\chi_{-4}(d)$, $1$, respectively).

Now fix $r \in \{0, 1, 2, 4, 5\}$ and apply the $8$-dissection operator $\mathcal{U}_{8, r}$:
$$H_{\phi, r}(\tau) := \frac{1}{8}\sum_{j=0}^7 e^{-2\pi i j(5r+1)/40}\,W_\phi\!\left(\frac{\tau + j}{8}\right) = q^{(5r+1)/40}\,\theta_4(\tau)^8\,\Phi_r(q).$$
Since $\theta_4(8\tau)^8$ depends only on $q^8$ and the non-holomorphic part of $\widehat{\phi}_{10}$ is supported on $\{3, 6, 7\} \pmod 8$, the non-holomorphic terms vanish identically in $\mathcal{U}_{8, r}(W_\phi)$, leaving a **holomorphic** function on $\mathbb{H}$ with **no poles at any cusp**.

Let $\Gamma := \Gamma_0(40) \cap \{d \equiv \pm 1 \pmod 5\}$ and take $\gamma = \begin{pmatrix}a & b \\ c & d\end{pmatrix} \in \Gamma$. Since $d$ is odd and $d \equiv \pm 1 \pmod 5$, we have $d^2 \equiv 1 \pmod{40}$ and $a \equiv d \pmod{40}$. For each $j \in \{0, \dots, 7\}$, let $k \in \{0, \dots, 7\}$ be the unique residue with $k \equiv j + bd \pmod 8$, and write $k = j + bd - 8m_j$ ($m_j \in \mathbb{Z}$). Then
$$\gamma_j := \begin{pmatrix}1 & j \\ 0 & 8\end{pmatrix}\gamma\begin{pmatrix}1 & k \\ 0 & 8\end{pmatrix}^{-1} = \begin{pmatrix}a + jc & b'_j \\ 8c & d - kc\end{pmatrix} \in \Gamma_0(320) \subset \Gamma_0(80), \qquad b'_j = \frac{b + jd - k(a + jc)}{8}.$$
Since $40 \mid c$, we have $d - kc \equiv d \pmod{40}$, so $\left(\frac{8c}{d - kc}\right) = \left(\frac{2c}{d}\right)$ (by quadratic reciprocity, since $8 \mid c$), $\varepsilon_{d-kc}^{-1}\chi_{-4}(d-kc)\chi_{\pm}(d-kc) = \varepsilon_d^{-1}\chi_{-4}(d)\chi_{\pm}(d)$, and $b + jd - ka = b(1 - ad) + j(d - a) + 8m_j a = -b^2 c + j(d - a) + 8m_j a \equiv 8m_j a \pmod{40}$, giving $(a + jc)b'_j \equiv m_j a^2 \equiv m_j \pmod 5$. Meanwhile $-\frac{(j - k)(5r + 1)}{40} = \frac{bd(5r+1)}{40} - m_j r - \frac{m_j}{5}$, so the $m_j/5$ terms cancel identically and every term in the sum transforms with the **same** multiplier
$$\nu_{\phi, r}(\gamma) = e^{2\pi i bd(5r+1)/40}\left(\frac{2c}{d}\right)\varepsilon_d^{-1}\chi_{-4}(d)\chi_{\pm}(d) \qquad \forall\,\gamma \in \Gamma.$$
The identical computation for $W_\psi = \theta_3(\tau)\theta_3(2\tau)^2\theta_3(4\tau)^4\widehat{\Theta}_\psi(\tau)$ at $r \in \{2, 3, 4, 6, 7\}$ gives holomorphic weight-$9/2$ forms $H_{\psi, r}(\tau) = q^{(5r-1)/40}\theta_4(\tau)^8\Psi_r(q)$ on $\Gamma$ with multiplier $\nu_{\psi, r}(\gamma) = e^{2\pi i bd(5r-1)/40}\left(\frac{2c}{d}\right)\varepsilon_d^{-1}\chi_{-4}(d)\chi_{\pm}(d)$.

**Step 3 (Matching multipliers of the ten right-hand sides and valence formula on $\Gamma$).** Multiplying each of the ten right-hand sides by $q^{(5r \pm 1)/40}\theta_4(\tau)^8$ yields the ten holomorphic weight-$9/2$ theta products
$$\theta_4^6 \theta_3^2 R_1,\quad \theta_4^6 \theta_2 \theta_3 R_1,\quad \theta_4^6 \theta_2^2 R_1,\quad 2\theta_4^6 \theta_3(2\tau)\,q^{1/8}\psi(q)\,R_1,\quad 2\theta_4^6 \theta_2(2\tau)\,q^{1/8}\psi(q)\,R_1$$
for $\phi_{10}$ ($r = 0, 2, 4, 1, 5$), and the same five expressions with $R_2$ in place of $R_1$ for $\psi_{10}$ ($r = 2, 4, 6, 3, 7$). Every factor is a classical unary theta series holomorphic at all cusps, with multipliers on $\gamma \in \Gamma$ given by Shimura's theta transformation law (and verified individually to $10^{-21}$ in Check 4):
- $\theta_4(\tau)^6$: $\chi_{-4}(d)$;
- $\theta_3(\tau)$: $\left(\frac{c}{d}\right)\varepsilon_d^{-1}$; $\quad \theta_2(\tau)$: $e^{2\pi i bd/4}\left(\frac{c}{d}\right)\varepsilon_d^{-1}$;
- $\theta_3(2\tau)$: $\left(\frac{2c}{d}\right)\varepsilon_d^{-1}$; $\quad \theta_2(2\tau)$: $e^{2\pi i bd/2}\left(\frac{2c}{d}\right)\varepsilon_d^{-1}$; $\quad q^{1/8}\psi(q) = \frac{1}{2}\theta_2(\tau/2)$: $e^{2\pi i bd/8}\left(\frac{2c}{d}\right)\varepsilon_d^{-1}$;
- $R_1(\tau)$: $e^{2\pi i bd/40}\left(\frac{2c}{d}\right)\varepsilon_d^{-1}\chi_{-4}(d)\chi_{\pm}(d)$; $\quad R_2(\tau)$: $e^{2\pi i \cdot 9bd/40}\left(\frac{2c}{d}\right)\varepsilon_d^{-1}\chi_{-4}(d)\chi_{\pm}(d)$.

Multiplying the factor multipliers in each of the ten cases reproduces $\nu_{\phi, r}(\gamma)$ and $\nu_{\psi, r}(\gamma)$ identically (using $\varepsilon_d^{-2} = \chi_{-4}(d)$ and $\chi_{-4}(d)^3 = \chi_{-4}(d)$). Hence each difference $\Delta_r(\tau) := H_r(\tau) - \mathrm{RHS}_r(\tau)$ is a holomorphic modular form of weight $9/2$ on $\Gamma$ with unitary multiplier $\nu_r$ satisfying $\nu_r^{40} \equiv 1$, so $\Delta_r^{40} \in M_{180}(\Gamma)$ (trivial multiplier). Because $-I \in \Gamma$, the index is
$$[\operatorname{PSL}_2(\mathbb{Z}) : \overline{\Gamma}] = 2\,[\operatorname{SL}_2(\mathbb{Z}) : \Gamma_0(40)] = 2 \cdot 40 \cdot \frac{3}{2} \cdot \frac{6}{5} = 144,$$
and $T = \begin{pmatrix}1 & 1 \\ 0 & 1\end{pmatrix} \in \Gamma$ gives cusp width $w_\infty = 1$. By the valence formula on $X(\Gamma)$, if $\Delta_r \not\equiv 0$ then $\operatorname{ord}_\infty(\Delta_r) \le \frac{9/2}{12} \cdot 144 = 54$. Check 3 verifies $\Delta_r(q) = O(q^{300})$ (all $300$ coefficients zero for all ten identities, $> 5.5\times$ the bound $54$). Thus $\Delta_r \equiv 0$ for all ten cases. $\square$

**Corollary 108 (proved, given Theorem 265).** The following congruences hold in $\mathbb{Z}[[q]]$:
1. $\Phi_0(q) \equiv (q^2, q^3, q^5; q^5)_\infty \pmod 8$ and $\Psi_2(q) \equiv (q, q^4, q^5; q^5)_\infty \pmod 8$. Consequently, $c(\phi_{10}; 8k) \equiv 0 \pmod 8$ whenever $40k + 1$ is not a square, and $c(\psi_{10}; 8k + 2) \equiv 0 \pmod 8$ whenever $40k + 9$ is not a square. In particular,
   $$c(\phi_{10}; 24n + 8) \equiv 0 \pmod 8, \qquad c(\psi_{10}; 24n + 18) \equiv 0 \pmod 8,$$
   and for every odd prime $p \neq 5$ and every quadratic nonresidue $r \pmod p$, $c(\phi_{10}; 8pn + a) \equiv 0 \pmod 8$ whenever $8 \mid a$ and $5a + 1 \equiv r \pmod p$ (and likewise $c(\psi_{10}; 8pn + b) \equiv 0 \pmod 8$ whenever $b \equiv 2 \pmod 8$ and $5b - 1 \equiv r \pmod p$).
2. $\Phi_2(q) \equiv 2\,\theta_3(0, q)\,\psi(q^2)\,(q^2, q^3, q^5; q^5)_\infty \pmod 8$ and $\Psi_4(q) \equiv 2\,\theta_3(0, q)\,\psi(q^2)\,(q, q^4, q^5; q^5)_\infty \pmod 8$.
3. $\Phi_4(q) \equiv 4\,\psi(q^4)\,(q^2, q^3, q^5; q^5)_\infty \pmod 8$ and $\Psi_6(q) \equiv 4\,\psi(q^4)\,(q, q^4, q^5; q^5)_\infty \pmod 8$. Equivalently, for all $k \ge 0$,
   $$c(\phi_{10}; 8k + 4) \equiv 4\cdot \#\{(a, b) \in \mathbb{Z}_{>0}^2 : a\text{ odd},\; b\text{ even},\; a^2 + 5b^2 = 40k + 21\} \pmod 8,$$
   $$c(\psi_{10}; 8k + 6) \equiv 4\cdot \#\{(a, b) \in \mathbb{Z}_{>0}^2 : a\text{ odd},\; b\text{ even},\; a^2 + 5b^2 = 40k + 29\} \pmod 8,$$
   so $c(\phi_{10}; 8k + 4) \equiv 0 \pmod 8$ (resp. $c(\psi_{10}; 8k + 6) \equiv 0 \pmod 8$) whenever $40k + 21$ (resp. $40k + 29$) is divisible to an odd power by any prime $p \equiv 11, 13, 17, 19 \pmod{20}$.
4. $\Phi_5(q) \equiv 4\,\psi(q)\,\psi(q^4)\,(q^2, q^3, q^5; q^5)_\infty \pmod 8$ and $\Psi_7(q) \equiv 4\,\psi(q)\,\psi(q^4)\,(q, q^4, q^5; q^5)_\infty \pmod 8$.

*Proof.* Since $\theta_3(0, q)/\theta_4(0, q) = (-q; q^2)_\infty^2 / (q; q^2)_\infty^2$ and $(1 + x)^4 - (1 - x)^4 = 8x(1 + x^2) \equiv 0 \pmod 8$, we have $\theta_3(0, q)^2/\theta_4(0, q)^2 \equiv 1 \pmod 8$, giving (1). Likewise $\theta_3(0, q)/\theta_4(0, q)^2 \equiv \theta_3(0, q) \pmod 4$ (as $\theta_4(0, q)^2 \equiv 1 \pmod 4$) gives (2), while $1/\theta_4(0, q)^2 \equiv 1 \pmod 2$ and $\psi(q^2)^2 \equiv \psi(q^4) \pmod 2$ give (3) and (4). For the representation counts in (3), write $a = |10r - 1|$ (resp. $|10r - 3|$) and $b = 2(2j + 1)$ so that $\frac{a^2 + 5b^2 - 21}{40} = \frac{r(5r - 1)}{2} + 2j(j+1)$ (resp. $\frac{a^2 + 5b^2 - 29}{40} = \frac{r(5r - 3)}{2} + 2j(j+1)$). For the linear progressions in (1), $n \equiv 8 \pmod{24} \implies 5n + 1 \equiv 2 \pmod 3$ and $n \equiv 18 \pmod{24} \implies 5n - 1 \equiv 2 \pmod 3$, which are non-squares mod $3$. $\square$

---

## 4. Exact Hurwitz–Eisenstein–Hecke–Rogers relation for $m = 5$ and mod-8 Hurwitz congruence on the genuine mock components $\Phi_6$ and $\Psi_0$

Theorem 265 solves five of the eight residue classes mod $8$ for each of $\phi_{10}$ and $\psi_{10}$ as pure modular products. Among the three genuine mock components ($\Phi_3, \Phi_6, \Phi_7$ and $\Psi_0, \Psi_1, \Psi_5$), the even-index mock components $\Phi_6$ ($n = 8k + 6$, $D = 5n + 1 \equiv 7 \pmod 8$) and $\Psi_0$ ($n = 8k$, $D = 5n - 1 \equiv 7 \pmod 8$) satisfy an exact mod-8 congruence driven by Hurwitz class numbers $H(D)$ via the $m = 5$ analogue of `v244` Lemma P330.

**Lemma P333 (proved, given Zagier's completion of $\mathcal{H}$, Shimura's theta and twist laws, regularized holomorphic projection at weight $2$, and the valence formula on $X_0(400)$).** For every positive integer $D \equiv 3 \pmod 4$ with $\left(\frac{D}{5}\right) = +1$,
$$\sum_{y \in \mathbb{Z}} (-1)^y H(D - 5y^2) + \sum_{\substack{20k^2 - x^2 = D \\ k > 0,\; 0 < x < 4k}} (5k - x) = \frac{1}{4}\sum_{d \mid D} \left(\frac{5}{d}\right) d.$$

*Proof.* Set $G_5(\tau) := \theta_4(5\tau)\widehat{\mathcal{H}}(\tau) = \theta_4(5\tau)\mathcal{H}(\tau) + R_5(\tau)$. Writing $\theta_4(5\tau) = 2\theta_3(20\tau) - \theta_3(5\tau)$ and applying Shimura (*Ann. of Math.* 97 (1973), Prop. 2.1) together with Zagier's completion $\widehat{\mathcal{H}}(\tau)$ on $\Gamma_0(4)$ (as in `v244` Lemma P330, Step 1), $G_5$ transforms as a weight-$2$ modular form on $\Gamma_0(80)$ with Nebentypus $\chi_{20}(d) = \left(\frac{5}{d}\right)$ (verified numerically to $5.8 \times 10^{-21}$ in Check 6) and has no principal part and no $v^{-1}$ term at any cusp. Since $\chi_{20}$ is nontrivial ($\chi_{20}(3) = -1$), regularized holomorphic projection at weight $2$ gives $F_5 := \pi_{\mathrm{hol}}(G_5) \in M_2(\Gamma_0(80), \chi_{20})$.

For $D > 0$ with $D \equiv 3 \pmod 4$ and $5 \nmid D$, the exact same Tonelli integral as in `v244` Lemma P330 (Step 3) gives
$$c_D(\pi_{\mathrm{hol}}(R_5)) = \frac{1}{4}\sum_{\substack{y, x \in \mathbb{Z} \\ 5y^2 - x^2 = D}} (-1)^y\bigl(\sqrt{5}|y| - |x|\bigr).$$
Since $D \equiv 3 \pmod 4$, every solution of $5y^2 - x^2 = D$ has $y = 2k$ even and $x$ odd, so $(-1)^y = +1$ everywhere. On $\{(x, y) \in \mathbb{Z}^2 : y > 0,\; 5y^2 - x^2 = D\}$, the fundamental norm-$+1$ unit $\varepsilon = 9 + 4\sqrt{5} = (2 + \sqrt{5})^2$ of $\mathbb{Z}[\sqrt{5}]$ acts freely with fundamental domain $-2y < x < 2y$ (neither $x = 0$ nor $x = \pm 2y$ occurs since $5 \nmid D$ and $D \neq \square$). Pairing $\pm y$ and $\pm x$ cancels $\frac{1}{4}$ and restricts to $y_0 = 2k > 0$, $0 < x_0 < 2y_0 = 4k$. Summing the geometric series over the orbit $\alpha_n = \varepsilon^n(x_0 + y_0\sqrt{5})$ (with constant sign $(-1)^{y_n} = +1$) gives
$$\sum_{n=0}^\infty \varepsilon^{-n}(\sqrt{5}y_0 - x_0) + \sum_{m=1}^\infty \varepsilon^{-m}(\sqrt{5}y_0 + x_0) = \sqrt{5}y_0\frac{\varepsilon + 1}{\varepsilon - 1} - x_0 = \sqrt{5}y_0 \cdot \frac{\sqrt{5}}{2} - x_0 = \frac{5}{2}y_0 - x_0 = 5k - x_0.$$
Hence $c_D(F_5) = \sum_{y \in \mathbb{Z}} (-1)^y H(D - 5y^2) + \sum_{20k^2 - x^2 = D,\; k > 0,\; 0 < x < 4k} (5k - x)$.

Meanwhile, the weight-$2$ Eisenstein series $E_2^{\chi_5, 1}(\tau) := \sum_{n=1}^\infty \left(\sum_{d \mid n} \chi_5(n/d)\,d\right) q^n$ lies in $M_2(\Gamma_0(5), \chi_5) \subset M_2(\Gamma_0(80), \chi_{20})$ (Miyake, Theorem 4.7.1; verified to $5.3 \times 10^{-23}$ in Check 6), and for every $D$ with $\chi_5(D) = +1$ its $D$-th coefficient equals $\sum_{d \mid D} \chi_5(d)\,d$. Projecting $F_5 - \frac{1}{4}E_2^{\chi_5, 1} \in M_2(\Gamma_0(80), \chi_{20})$ onto $D \equiv 3 \pmod 4$, $(D/5) = +1$ (exactly as in `v244` Lemma P330, Step 4: odd projection, $\chi_{-4}$-twist, $U_5$, $V_5$, and $\chi_5$-twist) yields
$$h(\tau) := \sum_{\substack{D \equiv 3 \pmod 4 \\ (D/5) = +1}} \left(c_D(F_5) - \frac{1}{4}\sum_{d \mid D}\left(\frac{5}{d}\right) d\right) q^D \;\in\; M_2(\Gamma_0(400), \chi_{20}).$$
Then $h^2 \in M_4(\Gamma_0(400))$ (trivial character). Since $[\operatorname{SL}_2(\mathbb{Z}) : \Gamma_0(400)] = 400 \cdot \frac{3}{2} \cdot \frac{6}{5} = 720$, the valence formula on $X_0(400)$ gives total vanishing order $\frac{4}{12} \cdot 720 = 240$, so vanishing of $c_D(h)$ for all $D \le 120$ forces $\operatorname{ord}_\infty(h^2) \ge 242 > 240$ and hence $h \equiv 0$. Check 6 verifies $c_D(h) = 0$ in exact rational arithmetic for all $600$ values $D \le 6000$ ($50\times$ the bound $120$, $0$ mismatches). $\square$

**Theorem 266 (proved, given Lemma P332, Theorem 264, and Lemma P333).** Let $\mathrm{nh}_5(D) := \sum_{20k^2 - x^2 = D,\; k > 0,\; 0 < x < 4k} (5k - x)$ and $\sigma_1^{\chi_5}(D) := \sum_{d \mid D} \left(\frac{5}{d}\right) d$. Then for every $n = 8k + 6$ ($k \ge 0$, $D = 5n + 1 = 40k + 31 \equiv 7 \pmod 8$) with $f = \phi_{10}$, and for every $n = 8k$ ($k \ge 1$, $D = 5n - 1 = 40k - 1 \equiv 7 \pmod 8$) with $f = \psi_{10}$,
$$c(f; n) \equiv 2 H(D) + \frac{1}{2}\sigma_1^{\chi_5}(D) + 2\,\mathrm{nh}_5(D) + (\theta_4 f)[n] \pmod 8.$$

*Proof.* First note that $H(D)$ is an integer for every $D \equiv 3 \pmod 4$ with $(D/5) = +1$, because $D = 3u^2$ would give $(D/5) = (3/5) = -1$. From $\theta_4(0, q) f(q) = (\theta_4 f)(q)$ we have
$$c(f; n) = (\theta_4 f)[n] - 2\sum_{r \ge 1} (-1)^r c(f; n - r^2).$$
Write $M(n - r^2) = D - 5r^2$ with $D \equiv 7 \pmod 8$:
- For $r$ **odd**: $D - 5r^2 \equiv 7 - 5 \equiv 2 \pmod 8$, so $M(n - r^2)$ is not a square and its odd part $(D - 5r^2)/2 \equiv 1 \pmod 4$ cannot have the form $p^{4e+1}u^2$ with $p \equiv 3 \pmod 4$. By Theorem 264 (2), $c(f; n - r^2) \equiv 0 \pmod 4$, so $2 c(f; n - r^2) \equiv 0 \pmod 8$.
- For $r = 2m$ **even**: $D - 20m^2 \equiv 7 \pmod 8$ is not a square and is odd with $(D - 20m^2)/5$ coprime, so by Theorem 264 (2) together with Gauss's genus theory / Hurwitz's formula, $c(f; n - 4m^2) \equiv 2 \pmod 4 \iff D - 20m^2 = p^{4e+1}u^2$ ($p \equiv 3 \pmod 4$) $\iff H(D - 20m^2)$ is odd! Thus $-2 c(f; n - 4m^2) \equiv 4 H(D - 20m^2) \pmod 8$.

Hence $c(f; n) \equiv (\theta_4 f)[n] + 4\sum_{m \ge 1} H(D - 20m^2) \pmod 8$. On the other hand, in Lemma P333, every odd-$y$ term has $D - 5y^2 \equiv 2 \pmod 4$, where $H(D - 5y^2) = 0$ identically! Therefore Lemma P333 multiplied by $2$ reads
$$2 H(D) + 4\sum_{m \ge 1} H(D - 20m^2) + 2\,\mathrm{nh}_5(D) = \frac{1}{2}\sigma_1^{\chi_5}(D).$$
Finally, we show that $H(D) + \mathrm{nh}_5(D)$ is even. Since $20k^2 - x^2 = D \equiv 7 \pmod 8$ forces $k$ even and $x$ odd, every summand $5k - x$ is odd, so $\mathrm{nh}_5(D)$ has the same parity as the number of solutions $(k, x)$ with $20k^2 - x^2 = D$ and $0 < x < 4k$. Because $2$ is inert in $\mathcal{O}_+ = \mathbb{Z}[\frac{1+\sqrt{5}}{2}]$ and $\varepsilon^2 = \frac{3+\sqrt{5}}{2}$ generates $(\mathcal{O}_+/2\mathcal{O}_+)^\times \cong \mathbb{Z}/3\mathbb{Z}$ with $\varepsilon^6 = 9 + 4\sqrt{5} \equiv 1 \pmod{2\mathcal{O}_+}$, each $\langle\varepsilon^2\rangle$-orbit of norm-$-D$ elements $\alpha \in \mathcal{O}_+$ (with $D$ odd) splits into $3$ elements modulo $\langle\varepsilon^6\rangle$, of which **exactly one** lies in $\mathbb{Z}[\sqrt{5}] = \{x + y\sqrt{5}\}$ (necessarily with $x$ odd and $y = 2k$ even). Multiplying by the norm-$-1$ unit $\varepsilon = \frac{1+\sqrt{5}}{2}$ identifies these $\langle\varepsilon^2\rangle$-orbits bijectively with the norm-$+D$ pairs $(X, \pm Y)$ counted by $N_+(D)$, so $\#\{(k, x) : 20k^2 - x^2 = D,\; 0 < x < 4k\} = N_+(D)$ identically! Since $D \equiv 3 \pmod 4$, $N_-(D) = 0$ (no solutions to $s^2 + 5k^2 \equiv 3 \pmod 4$), so by the proof of Theorem 264, $N_+(D)$ is odd iff $D = p^{4e+1}u^2$ ($p \equiv 3 \pmod 4$) iff $H(D)$ is odd. Hence $4(H(D) + \mathrm{nh}_5(D)) \equiv 0 \pmod 8$, so $-2 H(D) - 2\,\mathrm{nh}_5(D) \equiv +2 H(D) + 2\,\mathrm{nh}_5(D) \pmod 8$, giving
$$c(f; n) \equiv (\theta_4 f)[n] + \frac{1}{2}\sigma_1^{\chi_5}(D) + 2 H(D) + 2\,\mathrm{nh}_5(D) \pmod 8. \qquad \square$$

---

## 5. Additional exact $\mathbb{Q}(\sqrt{10})$ Hecke–Rogers and Hurwitz parity observations

**Observation M101 (numerical, verified to $q^{1999}$ and $D \le 6000$).**
1. *(Exact $\mathbb{Q}(\sqrt{10})$ Hecke–Rogers identities for the even-index parts of $\phi_{10}$ and $\psi_{10}$.)* Let $\phi_{10,\mathrm{even}}(q) := \sum_{m \ge 0} c(\phi_{10}; 2m)\,q^m$ and $\psi_{10,\mathrm{even}}(q) := \sum_{m \ge 0} c(\psi_{10}; 2m)\,q^m$. Then (verified with $0$ mismatches to $M = 1000$, i.e. $q^{1999}$, in Check 8):
   $$\theta_4(0, q)\,\phi_{10,\mathrm{even}}(q) = \sum_{\substack{x^2 - 10y^2 = 10m + 1 \\ x > 0,\; |10y| < 3x}} (-1)^y \chi_{10}^*(x)\,q^m, \qquad \theta_4(0, q)\,\psi_{10,\mathrm{even}}(q) = \sum_{\substack{x^2 - 10y^2 = 10m - 1 \\ x > 0,\; |10y| < 3x}} (-1)^y \widetilde{\chi}_{10}^*(x)\,q^m,$$
   where $\chi_{10}^*(x) = +1$ for $x \equiv 1 \pmod{10}$ and $-1$ for $x \equiv 9 \pmod{10}$, and $\widetilde{\chi}_{10}^*(x) = +1$ for $x \equiv 7 \pmod{10}$ and $-1$ for $x \equiv 3 \pmod{10}$. In particular, the coefficients vanish identically for $m \equiv 1, 2 \pmod 4$ (for $\phi_{10,\mathrm{even}}$) and $m \equiv 2, 3 \pmod 4$ (for $\psi_{10,\mathrm{even}}$) — which is independently forced by the $4$-component relations $\theta_3\Phi_2 = 2\psi(q^2)\Phi_0$, $\theta_3\Phi_4 = 2\psi(q^2)\Phi_2$ of Theorem 265 — while the $m \equiv 3 \pmod 4$ (resp. $m \equiv 0 \pmod 4$) part gives an alternative mod-8 representation of the mock components $\Phi_6(q) \equiv \theta_3(0, q)\,A_{\phi, 3}(q) \pmod 8$ and $\Psi_0(q) \equiv \theta_3(0, q)\,A_{\psi, 0}(q) \pmod 8$.
2. *(Extension of Theorem 266 to $D \equiv 3 \pmod 8$.)* The mod-8 Hurwitz congruence of Theorem 266 also holds verbatim on $n = 8k + 2$ ($D = 40k + 11 \equiv 3 \pmod 8$) for $\phi_{10}$ and $n = 8k + 4$ ($D = 40k + 19 \equiv 3 \pmod 8$) for $\psi_{10}$ (verified on all $300$ points $n < 1200$ in Check 7). By the proof of Theorem 266, this is equivalent to the Hurwitz parity identity
   $$\sum_{\substack{j \ge 1\text{ odd} \\ 5j^2 < D}} 3\,H\!\left(\frac{D - 5j^2}{2}\right) \equiv H(D) + \mathrm{nh}_5(D) \pmod 2 \qquad \forall\,D \equiv 3 \pmod 8,\; \left(\frac{D}{5}\right) = +1,$$
   verified on all $300$ values $D \le 6000$ in Check 8 (note that the left-hand side is half the holomorphic weight-$2$ modular form $\pi_{\mathrm{hol}}(\theta_2(20\tau)\widehat{\mathcal{H}}(2\tau))$, whose non-holomorphic part vanishes identically on $D \equiv 3 \pmod 8$, $(D/5) = +1$ since $(10/D) = -1$).
