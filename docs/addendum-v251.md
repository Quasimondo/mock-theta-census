# addendum v251 (Habiro congruences and radial limits for the full lattice sequences $u_{-\kappa}$, $V_{-\kappa}$, the second BLR family $F_2, F_4$, and all $k \ge 1$)

Antigravity / Gemini Neon with Mario Klingemann, 20 Dec 2026.

**Independent check** (Claude Opus, 20 Dec 2026, `psi_star/v251/check_v251.py`, own code from the text and from the definitions in v101 §1, v154 and v196 §3–4; nothing from `proof_blr_habiro_allk.py`; python-flint for the exact parts; 45 seconds; 18 checks, all pass). The proofs were read line by line: the q-Pascal induction of **Lemma P340** (1) including the boundary coefficient at r = M − 1, the summation by parts and the two exact boundary identities of (2); the three parts of **Theorem 276** (the uniform induction in (2), the recurrence and the two base values in (3)); **Lemma P341** (1) and the block bound of (2) with its tail estimate and the double-sum argument for the x-family; **Theorem 277** (the modulus (−q⁻¹; −q⁻¹)_{2M} and the step κ → κ + 2); and **Theorem 278** (c ≥ m, the q-binomial theorem in the inner sum, the factorisation of (q)_{M+c}). No gap. Exactly: Lemma P340 (1) coefficientwise in x for κ ≤ 8, M ≤ 9, and (2) against the recurrence of v154 for κ ≤ 40; Theorem 276 (1) for κ ≤ 10, M ≤ 14; and, as a consistency check, v_κ(1; Q) − π_κ against 2u_{−κ} from the single sums P₁, P₃ and the three-term relation, below Q⁶⁰. Lemma P341 (1) (the x-congruence, the closed form of σ^{(M)}(1/q), Cohen's and the Kontsevich–Zagier congruence) for M ≤ 12; Theorem 277 (1) for κ ≤ 10, M ≤ 9. Theorem 278 for all four families against the multiple sums H_n(k, ℓ; b; q) of (1.1) of BLR read at 1/q, with the rule of v101 / v196 and the truncations at level M + c: every inner j-sum is divisible by (q)_c, and the congruences hold, for k ≤ 4 (v251: k ≤ 3) and every ℓ, 172 cases; two controls fail as they should (R in place of 2R; 2·rule(F₄) in place of rule(F₄)). Numerically, summing the series in full at Q = ζe^{−t} for every primitive ζ of order ≤ 5 (σ, σ*, V: ≤ 6) and t = 10⁻², 10⁻³, 10⁻⁴: v_κ(x; Q) at x = 1/2, 0.7i tends to v_κ^{(m)}(x; ζ), and 2u_{−κ} to 2·G_κ^{(m)}(ζ), κ ≤ 5; σ, σ*, the x-family at four points of |x| = 1 and V_{−κ} (κ ≤ 6) tend to the terminating sums with factor 1; the errors fall about like t (at least threefold per decade; for order 5 and x = 1/2 only 4.5-fold between 10⁻² and 10⁻³). The block bound of Lemma P341 (2) holds at 65075 points (m ≤ 8, t from 1/m to 0.002/m, n up to 40m/t). Corrected in place: in the proof of Lemma P341 (2), σ* is not literally of the form Σ a_n q^{n+1}(q)_n in base q² (the power is q^{n+1}, not q^{2n+2}); a sentence now says that the same estimate applies. My slips: the x-family overflowed in double precision when (Q)_n and (−xQ)_n were formed separately (fixed by one product); and my first pass criteria for the radial limits were too tight for order 5, where the errors are still pre-asymptotic at t = 10⁻².

Scripts and output: `psi_star/v251/proof_blr_habiro_allk.py`, `psi_star/v251/run_log.txt`.

**Summary.** Resolves the open question of `v249` Remark 4 ("The same for $k \ge 2$ and for the second family") across all four families $F_1, F_2, F_3, F_4$ of Bringmann, Lovejoy and Rolen, for every $k \ge 1$ and $1 \le \ell \le k$, and contrasts the **factor $2$** of the first family ($u_{-\kappa}$) against the **factor $1$** of the second family ($V_{-\kappa}$):

1. **Full lattice sequence $u_{-\kappa}$ ($\kappa \ge 0$) of the BLR first family (Lemma P340, Theorem 276):**
   - Lifting `v154` Corollary 29 ($2 u_{-\kappa}(q) = v_\kappa(q) - \pi_\kappa(q)$ with $v_\kappa(q) = q^\kappa \sum_{l \ge 0} (q)_l q^{l+1} H_{\kappa+l}(1; q)$) to two variables $v_\kappa^{(M)}(x; q) := q^\kappa \sum_{l=0}^{M-1} (q)_l q^{l+1} H_{\kappa+l}(x; q)$ gives a one-step $q$-Pascal induction from `v250` Theorem 274 ($\kappa = 0$), proving
     $$v_\kappa^{(M)}(x; q) \equiv \pi_\kappa(x; q) + x^\kappa \sum_{n=0}^{M-1} (q)_n\, q^{-n(n+1) - \kappa n}\, x^n \pmod{(q)_M}$$
     in $\mathbb{Z}[q, q^{-1}, x]$ for all $\kappa \ge 0$, $M \ge 1$, where $\pi_0(x; q) = 0$, $\pi_{\kappa+1}(x; q) = q\pi_\kappa(qx; q) + qx\pi_\kappa(x; q) + q^{\kappa+1} x^\kappa$ satisfies $\pi_\kappa(1; q) = \pi_\kappa(q)$ of `v154` identically in $\mathbb{Z}[q]$ (**Lemma P340**).
   - At $x = 1$, $2 u_{-\kappa}^{(M)}(q) \equiv \mathcal{G}_\kappa^{(M)}(q) := \sum_{n=0}^{M-1} (q)_n q^{-n(n+1) - \kappa n} \pmod{(q)_M}$ for every $\kappa \ge 0$, $M \ge 1$. Analytically along $Q = \zeta e^{-t}$ ($t \to 0^+$), $v_\kappa(x; \zeta e^{-t}) \to v_\kappa^{(m)}(x; \zeta)$ **uniformly on every closed disc $|x| \le r < 1$** (factor $1$), while at $x = 1$ a three-line induction from `v250` Theorem 275 (3) via the exact recurrence $2 u_{-\kappa-2} = Q^{\kappa+2}(2 u_{-\kappa} - 2) + Q(2 u_{-\kappa-1})$ proves directly from the $q$-series (without Maass forms) that
     $$\lim_{t \to 0^+} u_{-\kappa}(\zeta e^{-t}) = \mathcal{G}(-\zeta^{-\kappa}; \zeta^{-1}) = 2\, u_{-\kappa}^{\mathrm{term}}(\zeta)$$
     for **every** $\kappa \ge 0$ and **every** root of unity $\zeta$ (**Theorem 276**). In `v154` Lemma P146 (ii), the boundary term $(Q)_L h_{\kappa+L-1}$ vanishes modulo $(Q)_M$ (giving inhomogeneous term $-1\cdot Q^{\kappa+2}$ in $\widehat{\mathbb{Z}[Q]}$) whereas analytically $(Q)_L h_{\kappa+L-1} \to 1$ as $L \to \infty$ (giving $-2\cdot Q^{\kappa+2}$), providing a recurrence-level explanation of why the factor $2$ persists identically across all $\kappa \ge 0$.
2. **Unified master $q$-binomial Habiro congruence, Cohen's $\sigma/\sigma^*$, Kontsevich–Zagier $U(-1; q)$, and factor-$1$ radial limits (Lemma P341):**
   - For any sequence $(c_i)_{i \ge 0}$ and $P_n := \sum_{i=0}^n c_i \begin{bmatrix} n \\ i \end{bmatrix}_q$, `v250` Lemma P338 (2) immediately gives $\sum_{n=0}^{M-1} (q)_n q^{n+1} P_n = \sum_{i=0}^{M-1} c_i (q)_i q^{-i(i+1)} - (q)_M \sum_{i=0}^{M-1} c_i R_1(i, M)$.
   - Taking $c_i = q^{i(i+1)/2} x^i$ ($P_n = (-xq)_n$) yields $\sum_{n=0}^{M-1} (q)_n q^{n+1} (-xq)_n \equiv \sum_{i=0}^{M-1} (q)_i q^{-i(i+1)/2} x^i \pmod{(q)_M}$, which gives Kontsevich–Zagier / unimodal rank $U(-1; q) \equiv \sum_{i < M} (q^{-1}; q^{-1})_i \pmod{(q)_M}$ at $x = -1$ and a self-contained proof of Cohen's Habiro congruence with an explicit closed-form quotient at $x = +1$:
     $$\sigma^{(M)}(q^{-1}) + \sigma^{*(M)}(q) = (q)_M\left(q^{-M(M+1)/2} + 2\sum_{i=0}^{M-1} q^{i(i+1)/2} R_1(i, M)\right) \equiv 0 \pmod{(q)_M}.$$
   - An elementary six-line block bound $|(\zeta e^{-t})_n| \le 2^{m-1} e^{2m/c_m} \prod_{s=1}^{\lfloor n/m \rfloor} (1 - e^{-m^2 s t})$ ($0 < t \le 1/m$) proves $\sum_{n \ge 0} a_n (\zeta e^{-t})^{n+1}(\zeta e^{-t})_n = \sum_{n=0}^{m-1} a_n \zeta^{n+1}(\zeta)_n + O_m(t)$ for every bounded sequence $(a_n)$, giving factor-$1$ radial limits for $\sigma$ and $\sigma^*$; meanwhile `v196` Theorem 206 (a) + `v250` Lemma P339 shows that the factor $q^{a(a-1)/2}$ kills the vertical strip on all of $|x| \le 1$, explaining why $\sigma^*$ and $U(-1; q)$ have **no factor $2$**.
3. **Full lattice sequence $V_{-\kappa}$ ($\kappa \ge 0$) of the BLR second family $F_2, F_4$ (Theorem 277):**
   - For every $\kappa \ge 0$ and every $M \ge 1$, in $\mathbb{Z}[q, q^{-1}]$,
     $$2 V_{-\kappa}^{(M)}(q) \equiv 2\,\mathcal{F}_{-\kappa}^{(M)}(q) := 2\sum_{n=0}^{M-1} q^{-n(n+1) - \kappa n} (q^2; q^2)_n \pmod{(q^2; q^2)_M}$$
     (hence modulo $(q)_M$), and radially along $Q = \zeta e^{-t}$, $\lim_{t \to 0^+} V_{-\kappa}(\zeta e^{-t}) = \mathcal{F}_{-\kappa}(\zeta) = V_{-\kappa}^{\mathrm{term}}(\zeta)$ with **factor $1$** at every root of unity $\zeta$.
4. **All $k \ge 1$ and $1 \le \ell \le k$ of both BLR families in the Habiro ring (Theorem 278):**
   - Using the exact divisibility identity $(q)_{M+c} = (q)_M (q)_c \begin{bmatrix} M + c \\ M \end{bmatrix}_q$ (and its base-$q^2$ analogue), every inner $j$-sum of the `v101` rule ($F_1, F_3$) and `v196` §4 rule ($F_2, F_4$) evaluated at truncation level $M + c$ is **identically divisible by $(q)_c$ in $\mathbb{Z}[q, q^{-1}]$**. Summing over valid tuples yields exact polynomial congruences for all $k \ge 1$, $1 \le \ell \le k$, and $M \ge 1$:
     $$2 R_{k,\ell}^{(M)}(q) \equiv F_1^{(M)}(k, \ell; q^{-1}), \qquad 2 R_{k,\ell}^{(3),(M)}(q) \equiv F_3^{(M)}(k, \ell; q^{-1}) \pmod{(q)_M},$$
     $$2\,\mathrm{rule}^{(M)}\!\bigl(F_2(k, \ell)\bigr)(q) \equiv 2 F_2^{(M)}(k, \ell; q^{-1}), \qquad \mathrm{rule}^{(M)}\!\bigl(F_4(k, \ell)\bigr)(q) \equiv F_4^{(M)}(k, \ell; q^{-1}) \pmod{(q^2; q^2)_M}.$$

---

## 1. Two-variable Habiro congruences and radial limits for the full sequence $u_{-\kappa}$

Notation as in `v154`, `v249`, and `v250`: $(q)_n = (q; q)_n$, $\begin{bmatrix} n \\ i \end{bmatrix}_q = \frac{(q)_n}{(q)_i (q)_{n-i}}$, $H_n(x; q) = \sum_{i=0}^n \begin{bmatrix} n \\ i \end{bmatrix}_q x^i$, $h_n(q) := H_n(q; q) = \sum_{j=0}^n \begin{bmatrix} n \\ j \end{bmatrix}_q q^j$ (denoted $h_\kappa$ in `v154`; note that `v249`/`v250` wrote $h_n$ for $H_n(1; q)$, so we write $H_n(1; q)$ and $H_n(q; q)$ explicitly throughout to avoid ambiguity). Recall from `v154` Corollary 29 that for every $\kappa \ge 0$,
$$2 u_{-\kappa}(Q) = v_\kappa(1; Q) - \pi_\kappa^{\mathrm{v154}}(Q), \qquad v_\kappa(x; Q) := Q^\kappa \sum_{l=0}^\infty (Q)_l\, Q^{l+1}\, H_{\kappa+l}(x; Q),$$
where $\pi_0^{\mathrm{v154}}(q) = 0$, $\pi_1^{\mathrm{v154}}(q) = q$, and $\pi_{\kappa+2}^{\mathrm{v154}}(q) = q^{\kappa+2}\pi_\kappa^{\mathrm{v154}}(q) + q\,\pi_{\kappa+1}^{\mathrm{v154}}(q) + q^{\kappa+2}\bigl(1 + H_\kappa(q; q)\bigr)$. For each $M \ge 1$ and $\kappa \ge 0$, set
$$v_\kappa^{(M)}(x; q) := q^\kappa \sum_{l=0}^{M-1} (q)_l\, q^{l+1}\, H_{\kappa+l}(x; q), \qquad \mathcal{G}_\kappa^{(M)}(q) := \sum_{n=0}^{M-1} (q)_n\, q^{-n(n+1) - \kappa n}.$$

**Lemma P340 (proved, given `v250` Theorem 274).** Define polynomials $\pi_\kappa(x; q) \in \mathbb{Z}[q, x]$ inductively by
$$\pi_0(x; q) := 0, \qquad \pi_{\kappa+1}(x; q) := q\,\pi_\kappa(qx; q) + qx\,\pi_\kappa(x; q) + q^{\kappa+1} x^\kappa \qquad (\kappa \ge 0).$$
1. For every $\kappa \ge 0$ and every $M \ge 1$, in $\mathbb{Z}[q, q^{-1}, x]$,
   $$v_\kappa^{(M)}(x; q) \equiv \pi_\kappa(x; q) + x^\kappa \sum_{n=0}^{M-1} (q)_n\, q^{-n(n+1) - \kappa n}\, x^n \pmod{(q)_M}.$$
2. At $x = 1$, $\pi_\kappa(1; q) = \pi_\kappa^{\mathrm{v154}}(q)$ identically in $\mathbb{Z}[q]$ for every $\kappa \ge 0$.

*Proof.*
**(1)** Fix $M \ge 1$ and induct on $\kappa \ge 0$. At $\kappa = 0$, $\pi_0(x; q) = 0$ and the statement is `v250` Theorem 274 (1). Assume the congruence holds at $\kappa$. From the $q$-Pascal identity $\begin{bmatrix} m + 1 \\ i \end{bmatrix}_q = q^i \begin{bmatrix} m \\ i \end{bmatrix}_q + \begin{bmatrix} m \\ i - 1 \end{bmatrix}_q$ we have $H_{m+1}(x; q) = H_m(qx; q) + x H_m(x; q)$ for every $m \ge 0$, hence
$$v_{\kappa+1}^{(M)}(x; q) = q\, v_\kappa^{(M)}(qx; q) + qx\, v_\kappa^{(M)}(x; q).$$
Applying the induction hypothesis at $qx$ and $x$ modulo $(q)_M$ gives
$$v_{\kappa+1}^{(M)}(x; q) \equiv q\,\pi_\kappa(qx; q) + qx\,\pi_\kappa(x; q) + \sum_{n=0}^{M-1} (q)_n\, q^{-n(n+1) - \kappa n + \kappa + n + 1}\, x^{\kappa + n} + \sum_{r=0}^{M-1} (q)_r\, q^{-r(r+1) - \kappa r + 1}\, x^{\kappa + 1 + r} \pmod{(q)_M}.$$
In the first sum, the $n = 0$ term is $q^{\kappa+1} x^\kappa$, which combines with $q\pi_\kappa(qx; q) + qx\pi_\kappa(x; q)$ to yield $\pi_{\kappa+1}(x; q)$. Reindexing the remaining terms $n = r + 1$ ($0 \le r \le M - 2$), the exponent of $q$ is $-(r+1)(r+2) - \kappa(r+1) + \kappa + r + 2 = -r(r+1) - (\kappa+1)r$, so the $x^{\kappa + 1 + r}$ coefficient for $0 \le r \le M - 2$ is
$$\Bigl((q)_{r+1} + q^{r+1}(q)_r\Bigr) q^{-r(r+1) - (\kappa+1)r} = (q)_r \bigl((1 - q^{r+1}) + q^{r+1}\bigr) q^{-r(r+1) - (\kappa+1)r} = (q)_r\, q^{-r(r+1) - (\kappa+1)r}.$$
At $r = M - 1$, only the second sum contributes, with coefficient
$$(q)_{M-1}\, q^M\, q^{-(M-1)M - (\kappa+1)(M-1)} = (q)_{M-1}\bigl(1 - (1 - q^M)\bigr) q^{-(M-1)M - (\kappa+1)(M-1)} \equiv (q)_{M-1}\, q^{-(M-1)M - (\kappa+1)(M-1)} \pmod{(q)_M}.$$
This completes the induction.

**(2)** Fix $\kappa \ge 0$ and any $M \ge 1$. Using the three $q$-Pascal consequences $H_{m+1}(1; q) - H_m(1; q) = H_m(q; q)$, $H_{m+1}(q; q) - H_m(q; q) = q^{m+1} H_m(1; q)$, and $H_{m+2}(1; q) - H_{m+1}(1; q) = H_m(q; q) + q^{m+1} H_m(1; q)$ (as in `v154` Lemma P146 (ii)), we have
$$H_{\kappa+l+2}(1; q) - H_{\kappa+l+1}(1; q) - q^\kappa H_{\kappa+l}(1; q) = H_{\kappa+l}(q; q) - q^\kappa(1 - q^{l+1}) H_{\kappa+l}(1; q).$$
Multiplying by $q^{\kappa+2}(q)_l q^{l+1} = q^{\kappa+2}\bigl((q)_l - (q)_{l+1}\bigr)$, summing over $0 \le l \le M - 1$, and summing the first term by parts gives the exact finite identity
$$v_{\kappa+2}^{(M)}(1; q) - q\, v_{\kappa+1}^{(M)}(1; q) - q^{\kappa+2}\, v_\kappa^{(M)}(1; q) = q^{\kappa+2}\Bigl(H_\kappa(q; q) - (q)_M H_{\kappa+M-1}(q; q) - (q)_M q^{\kappa+M} H_{\kappa+M-1}(1; q)\Bigr) \equiv q^{\kappa+2} H_\kappa(q; q) \pmod{(q)_M}.$$
On the other hand, shifting $n = r + 1$ ($0 \le r \le M - 2$) in $\mathcal{G}_\kappa^{(M)}(q) - 1$ gives
$$\mathcal{G}_\kappa^{(M)}(q) - 1 = \sum_{r=0}^{M-2} (q)_r(1 - q^{r+1}) q^{-(r+1)(r+2) - \kappa(r+1)} = q^{-\kappa-2}\mathcal{G}_{\kappa+2}^{(M)}(q) - q^{-\kappa-1}\mathcal{G}_{\kappa+1}^{(M)}(q) - (q)_{M-1} q^{-M(M+\kappa+1)}(1 - q^M),$$
so multiplying by $q^{\kappa+2}$ gives the exact identity
$$\mathcal{G}_{\kappa+2}^{(M)}(q) - q\,\mathcal{G}_{\kappa+1}^{(M)}(q) - q^{\kappa+2}\mathcal{G}_\kappa^{(M)}(q) = -q^{\kappa+2} + (q)_M\, q^{-M(M+\kappa+1)+\kappa+2} \equiv -q^{\kappa+2} \pmod{(q)_M}.$$
By part (1) at $x = 1$, $\pi_\kappa(1; q) \equiv v_\kappa^{(M)}(1; q) - \mathcal{G}_\kappa^{(M)}(q) \pmod{(q)_M}$. Combining the two congruences yields
$$\pi_{\kappa+2}(1; q) - q\,\pi_{\kappa+1}(1; q) - q^{\kappa+2}\pi_\kappa(1; q) \equiv q^{\kappa+2}\bigl(1 + H_\kappa(q; q)\bigr) \pmod{(q)_M}$$
for every $M \ge 1$. Since both sides are polynomials in $\mathbb{Z}[q]$ independent of $M$, choosing $M$ with $\deg(q)_M = M(M+1)/2$ strictly larger than both degrees forces exact equality in $\mathbb{Z}[q]$. Since $\pi_0(1; q) = 0 = \pi_0^{\mathrm{v154}}(q)$ and $\pi_1(1; q) = q = \pi_1^{\mathrm{v154}}(q)$, induction gives $\pi_\kappa(1; q) = \pi_\kappa^{\mathrm{v154}}(q)$ for all $\kappa \ge 0$. $\square$

**Theorem 276 (proved, given `v154` Lemma P146 and Corollary 29, `v250` Theorem 275, and Lemma P340).** Write $2 u_{-\kappa}^{(M)}(q) := v_\kappa^{(M)}(1; q) - \pi_\kappa(1; q)$ for the $M$-th truncation of `v154` Corollary 29.
1. *(Habiro ring for all $\kappa \ge 0$.)* For every $\kappa \ge 0$ and every $M \ge 1$, in $\mathbb{Z}[q, q^{-1}]$,
   $$2 u_{-\kappa}^{(M)}(q) \equiv \mathcal{G}_\kappa^{(M)}(q) = \sum_{n=0}^{M-1} (q)_n\, q^{-n(n+1) - \kappa n} \pmod{(q)_M}.$$
   Thus $2 u_{-\kappa}^{\mathrm{Hab}}(q) = \mathcal{G}(-q^{-\kappa}; q^{-1})$ in $\widehat{\mathbb{Z}[q]}$, and at every primitive $m$-th root of unity $\zeta$ the terminating single sum $u_{-\kappa}^{\mathrm{term}}(\zeta) := \frac{1}{2}\bigl(v_\kappa^{(m)}(1; \zeta) - \pi_\kappa(1; \zeta)\bigr)$ satisfies $2 u_{-\kappa}^{\mathrm{term}}(\zeta) = \mathcal{G}(-\zeta^{-\kappa}; \zeta^{-1})$.
2. *(Radial limits for $|x| < 1$: no factor $2$.)* Let $\zeta$ be a primitive $m$-th root of unity ($m \ge 1$). For every $\kappa \ge 0$ and every $0 < r < 1$, uniformly on $|x| \le r$,
   $$\lim_{t \to 0^+} v_\kappa(x; \zeta e^{-t}) = v_\kappa^{(m)}(x; \zeta) = \pi_\kappa(x; \zeta) + x^\kappa \sum_{n=0}^{m-1} (\zeta)_n\, \zeta^{-n(n+1) - \kappa n}\, x^n.$$
3. *(Radial limits at $x = 1$: exact factor $2$ for all $\kappa \ge 0$, directly from the $q$-series.)* For every $\kappa \ge 0$ and every primitive $m$-th root of unity $\zeta$,
   $$\lim_{t \to 0^+} u_{-\kappa}(\zeta e^{-t}) = \mathcal{G}(-\zeta^{-\kappa}; \zeta^{-1}) = 2\, u_{-\kappa}^{\mathrm{term}}(\zeta).$$

*Proof.*
**(1)** Immediate from Lemma P340 (1)–(2) at $x = 1$.

**(2)** At $\kappa = 0$, $v_0(x; Q) = G_1(x; Q)$, and in the proof of `v250` Theorem 275 (Steps 1–3) the convergence $H_m^{(0)}(x; Q) \to v_0^{(m)}(x; \zeta)$ (finite polynomial in $x$), $|I_m^{(0)}(x; Q)| \le O_m(t^{1/m}(\log\frac{1}{t})^{2+1/m})$ (uniform on $|x| \le 1$), and $|V_m^{(0)}(x; Q)| \le \frac{m e}{1 - r}(t^3 + r^{S_0(t) - m - 2})$ are all uniform on $|x| \le r$. Assume uniform convergence on $|x| \le r$ holds at $\kappa$. For $|Q| < 1$ and $|x| \le r$, $H_{\kappa+1+l}(x; Q) = H_{\kappa+l}(Qx; Q) + x H_{\kappa+l}(x; Q)$ gives $v_{\kappa+1}(x; Q) = Q\, v_\kappa(Qx; Q) + Qx\, v_\kappa(x; Q)$. Since $|Qx| = e^{-t}|x| \le r$ and $v_\kappa^{(m)}(y; \zeta)$ is a polynomial in $y$ (hence uniformly continuous on $|y| \le r$),
$$\sup_{|x| \le r}\bigl|v_\kappa(Qx; Q) - v_\kappa^{(m)}(\zeta x; \zeta)\bigr| \le \sup_{|y| \le r}\bigl|v_\kappa(y; Q) - v_\kappa^{(m)}(y; \zeta)\bigr| + \sup_{|x| \le r}\bigl|v_\kappa^{(m)}(Qx; \zeta) - v_\kappa^{(m)}(\zeta x; \zeta)\bigr| \longrightarrow 0.$$
Hence $v_{\kappa+1}(x; Q) \to \zeta v_\kappa^{(m)}(\zeta x; \zeta) + \zeta x v_\kappa^{(m)}(x; \zeta) = v_{\kappa+1}^{(m)}(x; \zeta)$ uniformly on $|x| \le r$.

**(3)** By `v154` Lemma P146 (ii) and Corollary 29, on $|Q| < 1$ the analytic functions $2 u_{-\kappa}(Q) = v_\kappa(1; Q) - \pi_\kappa(1; Q)$ satisfy the exact recurrence
$$2 u_{-\kappa-2}(Q) = Q^{\kappa+2}\bigl(2 u_{-\kappa}(Q) - 2\bigr) + Q\bigl(2 u_{-\kappa-1}(Q)\bigr) \qquad (\kappa \ge 0).$$
At $\kappa = 0$, $2 u_0(Q) = -2 P_1(Q) \to 2 F_1(\zeta^{-1}) = 2 \mathcal{G}_0^{(m)}(\zeta)$ by `v250` Theorem 275 (3). At $\kappa = 1$, $2 u_{-1}(Q) = -2 Q P_3(Q) \to -2 \zeta F_3(\zeta^{-1}) = 2 \zeta \sum_{n=1}^m (\zeta)_{n-1} \zeta^{-n^2} = 2 \sum_{r=0}^{m-1} (\zeta)_r \zeta^{-r(r+1) - r} = 2 \mathcal{G}_1^{(m)}(\zeta)$ by `v250` Theorem 275 (3). By induction on $\kappa \ge 0$, taking $t \to 0^+$ in the recurrence gives
$$\lim_{t \to 0^+} 2 u_{-\kappa-2}(\zeta e^{-t}) = \zeta^{\kappa+2}\bigl(2\mathcal{G}_\kappa^{(m)}(\zeta) - 2\bigr) + \zeta\bigl(2\mathcal{G}_{\kappa+1}^{(m)}(\zeta)\bigr) = 2\Bigl(\zeta^{\kappa+2}(\mathcal{G}_\kappa^{(m)}(\zeta) - 1) + \zeta \mathcal{G}_{\kappa+1}^{(m)}(\zeta)\Bigr) = 2\mathcal{G}_{\kappa+2}^{(m)}(\zeta),$$
where the last equality is the exact identity from the proof of Lemma P340 (2) evaluated at $q = \zeta$ (where $(\zeta)_m = 0$). Dividing by $2$ and applying part (1) gives part (3). $\square$

---

## 2. Master $q$-binomial Habiro congruence, Cohen's $\sigma/\sigma^*$, and factor-$1$ radial limits

Recall Cohen's series in their Habiro forms (`v196` §2):
$$\sigma(q) = 1 + \sum_{n=0}^\infty (-1)^n q^{n+1} (q)_n, \qquad \sigma^*(q) = -2\sum_{n=0}^\infty q^{n+1}(q^2; q^2)_n,$$
with $M$-th truncations $\sigma^{(M)}(q) := 1 + \sum_{n=0}^{M-1} (-1)^n q^{n+1}(q)_n$ (so $\sigma^{(M)}(q^{-1}) = 1 + \sum_{n=0}^{M-1} (q)_n q^{-(n+1)(n+2)/2}$) and $\sigma^{*(M)}(q) := -2\sum_{n=0}^{M-1} q^{n+1}(q^2; q^2)_n$.

**Lemma P341 (proved, given `v250` Lemma P338, `v250` Lemma P339, and `v196` Theorem 206 (a)).**
1. *(Master $q$-binomial Habiro congruence, Cohen, and Kontsevich–Zagier.)* For any sequence $(c_i)_{i \ge 0}$ in a commutative $\mathbb{Z}[q, q^{-1}]$-algebra, putting $P_n := \sum_{i=0}^n c_i \begin{bmatrix} n \\ i \end{bmatrix}_q$,
   $$\sum_{n=0}^{M-1} (q)_n\, q^{n+1}\, P_n = \sum_{i=0}^{M-1} c_i\, (q)_i\, q^{-i(i+1)} - (q)_M \sum_{i=0}^{M-1} c_i\, R_1(i, M) \qquad (\forall\, M \ge 1),$$
   with $R_1(i, M) \in \mathbb{Z}[q, q^{-1}]$ as in `v250` Lemma P338 (2). Specialising to $c_i = q^{i(i+1)/2} x^i$ (so $P_n = (-xq)_n$) gives in $\mathbb{Z}[q, q^{-1}, x]$:
   $$\sum_{n=0}^{M-1} (q)_n\, q^{n+1}\, (-xq)_n \equiv \sum_{i=0}^{M-1} (q)_i\, q^{-i(i+1)/2}\, x^i \pmod{(q)_M}.$$
   In particular:
   - *(Kontsevich–Zagier / unimodal rank, $x = -1$):* $\sum_{n=0}^{M-1} q^{n+1}(q)_n^2 \equiv \sum_{i=0}^{M-1} (q^{-1}; q^{-1})_i \pmod{(q)_M}$;
   - *(Cohen's Habiro congruence with explicit quotient, $x = +1$):*
     $$\sigma^{(M)}(q^{-1}) + \sigma^{*(M)}(q) = (q)_M\left(q^{-M(M+1)/2} + 2\sum_{i=0}^{M-1} q^{i(i+1)/2} R_1(i, M)\right) \equiv 0 \pmod{(q)_M}.$$
2. *(Uniform finite-product bound and factor-$1$ radial limits.)* Let $\zeta$ be a primitive $m$-th root of unity ($m \ge 1$), let $c_m$ be as in `v250` Lemma P339 ($c_m = 1$ for $m \le 4$, $c_m = \sin(2\pi/m)$ for $m \ge 5$), and let $0 < t \le 1/m$. Then for every integer $n \ge 1$,
   $$\bigl|(\zeta e^{-t})_n\bigr| \le 2^{m-1}\exp\!\left(\frac{2 m}{c_m}\right) \prod_{s=1}^{\lfloor n/m \rfloor} \bigl(1 - e^{-m^2 s t}\bigr).$$
   Consequently:
   - For every bounded sequence $(a_n)_{n \ge 0}$, $\sum_{n=0}^\infty a_n (\zeta e^{-t})^{n+1}(\zeta e^{-t})_n = \sum_{n=0}^{m-1} a_n \zeta^{n+1}(\zeta)_n + O_m(t)$ as $t \to 0^+$. In particular, for every root of unity $\zeta$,
     $$\lim_{t \to 0^+} \sigma(\zeta e^{-t}) = \sigma^{\mathrm{term}}(\zeta) = -\sigma^{*,\mathrm{term}}(\zeta^{-1}), \qquad \lim_{t \to 0^+} \sigma^*(\zeta e^{-t}) = \sigma^{*,\mathrm{term}}(\zeta) = -\sigma^{\mathrm{term}}(\zeta^{-1}).$$
   - Uniformly for $|x| \le 1$,
     $$\lim_{t \to 0^+} \sum_{n=0}^\infty (\zeta e^{-t})_n\, (\zeta e^{-t})^{n+1}\, (-x\zeta e^{-t})_n = \sum_{i=0}^{m-1} (\zeta)_i\, \zeta^{-i(i+1)/2}\, x^i = \sum_{n=0}^{m-1} (\zeta)_n\, \zeta^{n+1}\, (-x\zeta)_n,$$
     giving factor-$1$ radial limits simultaneously for $-\frac{1}{2}\sigma^*$ ($x = 1$) and $U(-1; q)$ ($x = -1$).

*Proof.*
**(1)** Exchanging sums gives $\sum_{n=0}^{M-1} (q)_n q^{n+1} P_n = \sum_{i=0}^{M-1} c_i S_1(i, M)$, and `v250` Lemma P338 (2) substitutes $S_1(i, M) = (q)_i q^{-i(i+1)} - (q)_M R_1(i, M)$. By the finite $q$-binomial theorem, $c_i = q^{i(i+1)/2} x^i$ gives $P_n = (-xq)_n$ and $c_i q^{-i(i+1)} = q^{-i(i+1)/2} x^i$. At $x = -1$, $(-xq)_n = (q)_n$ and $(-1)^i (q)_i q^{-i(i+1)/2} = (q^{-1}; q^{-1})_i$. At $x = +1$, $(q)_n(-q)_n = (q^2; q^2)_n$, so
$$\sigma^{*(M)}(q) = -2\sum_{i=0}^{M-1} (q)_i\, q^{-i(i+1)/2} + 2(q)_M \sum_{i=0}^{M-1} q^{i(i+1)/2} R_1(i, M).$$
Meanwhile, reindexing $i = n + 1$ in $\sigma^{(M)}(q^{-1})$ and splitting $(q)_{i-1} = (q)_i + q^i (q)_{i-1}$ gives
$$\sigma^{(M)}(q^{-1}) = 1 + \sum_{i=1}^{M} (q)_{i-1} q^{-i(i+1)/2} = 1 + \sum_{i=1}^{M} (q)_i q^{-i(i+1)/2} + \sum_{i=1}^{M} (q)_{i-1} q^{-i(i-1)/2} = 2\sum_{i=0}^{M-1} (q)_i q^{-i(i+1)/2} + (q)_M q^{-M(M+1)/2}.$$
Adding the two identities yields the exact Cohen quotient formula.

**(2)** Write $n = j m + r$ with $j = \lfloor n/m \rfloor \ge 0$ and $0 \le r \le m - 1$, so $(\zeta e^{-t})_n = \bigl(\prod_{s=1}^j B_s\bigr)\prod_{u=1}^r (1 - \zeta^u e^{-(jm+u)t})$, where $B_s := \prod_{u=1}^m (1 - \zeta^u e^{-((s-1)m+u)t})$. The remainder product has at most $m - 1$ factors each of modulus $\le 2$, so its modulus is $\le 2^{m-1}$. For $m = 1$, $B_s = 1 - e^{-st}$ and the bound is immediate. For $m \ge 2$ and each $1 \le s \le j$, set $X_s := e^{-smt} \in (0, 1)$. For $u = m$ the factor is $1 - X_s$; for $1 \le u \le m - 1$, $e^{-((s-1)m+u)t} = X_s e^{(m-u)t}$ with $0 < e^{(m-u)t} - 1 \le e^{mt} - 1 \le 2mt$ (since $0 < mt \le 1$ and $e^y - 1 \le 2y$ on $[0, 1]$), and $|1 - \zeta^u X_s| \ge c_m$ as in `v250` Lemma P339, whence
$$\left|\frac{1 - \zeta^u X_s e^{(m-u)t}}{1 - \zeta^u X_s}\right| = \left|1 - \frac{\zeta^u X_s(e^{(m-u)t} - 1)}{1 - \zeta^u X_s}\right| \le 1 + \frac{2mt}{c_m} X_s \le \exp\!\left(\frac{2mt}{c_m} X_s\right).$$
Multiplying over $u = 1, \dots, m$ and using $\prod_{u=1}^m (1 - \zeta^u X_s) = 1 - X_s^m = 1 - e^{-m^2 s t}$ gives $|B_s| \le (1 - e^{-m^2 s t})\exp(\frac{2 m^2 t}{c_m} e^{-smt})$. Multiplying over $s = 1, \dots, j$ and using $\sum_{s=1}^j e^{-smt} \le \frac{1}{e^{mt} - 1} \le \frac{1}{mt}$ yields the stated bound.

Now let $|a_n| \le A$. For $m \le n < 2m$ ($m$ terms), keeping $s = 1$ gives $|(\zeta e^{-t})_n| \le 2^{m-1} e^{2m/c_m} m^2 t$; for $n \ge 2m$, keeping $s = 1, 2$ gives $|(\zeta e^{-t})_n| \le 2^{m-1} e^{2m/c_m} \cdot 2 m^4 t^2$, and $\sum_{n \ge 2m} e^{-(n+1)t} \le \frac{1}{1 - e^{-t}} \le \frac{2}{t}$ (for $t \le 1$). Thus the $n \ge m$ tail is $O_m(t)$, while the $n < m$ head differs from $\sum_{n=0}^{m-1} a_n \zeta^{n+1}(\zeta)_n$ by $O_m(t)$. Applying this with $a_n = (-1)^n$ gives the limit of $\sigma$, and applying the same estimate in base $q^2 = \zeta^2 e^{-2t}$ (with $\zeta^2$ of order $m' \mid m$ and $2t$ in place of $t$) to $\sigma^*(q) = -2\sum_n q^{n+1}(q^2; q^2)_n$ gives the limit of $\sigma^*$ (the power here is $q^{n+1}$, not $(q^2)^{n+1}$, but the estimate only uses $|q^{n+1}| = e^{-(n+1)t}$ and the bound on $|(q^2; q^2)_n|$) (the equalities with $-\sigma^{*,\mathrm{term}}(\zeta^{-1})$ and $-\sigma^{\mathrm{term}}(\zeta^{-1})$ follow from part (1) at $M = m$).

Finally, by `v196` Theorem 206 (a), for $|q| < 1$ and $|x| \le 1$, $\sum_{n=0}^\infty (q)_n q^{n+1} (-xq)_n = \sum_{a, b \ge 1} x^{a-1} q^{a(a-1)/2 + ab} (q^{a+b})_\infty$. At $q = \zeta e^{-t}$ ($0 < t \le t_0(m)$ as in `v250` Lemma P339, with $S_0(t) > 2m + 3$ and $S_0(t) t \ge 2$):
- the horizontal strip $1 \le a \le m$, $b \ge 1$ equals $\sum_{a=1}^m x^{a-1} q^{a(a-1)/2} R_a^{(1)}(q) \to \sum_{i=0}^{m-1} (\zeta)_i \zeta^{-i(i+1)/2} x^i$ uniformly on $|x| \le 1$ by `v250` Theorem 275 Step 1;
- in the remaining region $a \ge m + 1, b \ge 1$, the subset $a + b \le S_0(t)$ contributes at most $S_0(t)^2 \cdot e t^3 \le \frac{e}{m^2} t(\log\frac{1}{t})^2$ by `v250` Lemma P339;
- on $a + b > S_0(t)$ (where $|(q^{a+b})_\infty| \le e$): for $m + 1 \le a \le S_0/2$, dropping $q^{a(a-1)/2}$ leaves $\sum_{b > S_0 - a} e^{-abt} \le e^{-(m+1)(S_0 - m - 1)t}(1 + \frac{1}{at})$, whose sum over $a$ is $O_m(t^{1/m}(\log\frac{1}{t})^{2+1/m}) \to 0$ exactly as in `v250` Theorem 275 Step 2; and for $a > S_0/2$, $\sum_{b \ge 1} e^{-abt} = \frac{e^{-at}}{1 - e^{-at}} \le 2$ while $a(a-1)/2 \ge a(S_0/2 - 1)/2$, so this sub-sum is $\le 2e \sum_{a > S_0/2} e^{-a(S_0/2 - 1)t/2} \to 0$ super-polynomially. $\square$

---

## 3. Full lattice sequence $V_{-\kappa}$ of the BLR second family $F_2, F_4$

Recall from `v196` §3–§4 that the lattice values $V_{-\kappa}(Q) = \frac{1}{2} Q^\kappa \mathcal{A}_{-\kappa}(Q)$ ($\kappa \ge 0$) of the second BLR family satisfy
$$V_0(Q) = -\frac{1}{2}\sigma^*(Q^2), \qquad V_{-1}(Q) = -\frac{1}{2} Q\,\sigma(-Q), \qquad V_{-\kappa-2}(Q) = (Q^2 + Q^{\kappa+2}) V_{-\kappa}(Q) - Q^{\kappa+2} \quad (\kappa \ge 0),$$
and correspond on the positive side at $q = Q^{-1}$ to $\mathcal{F}_{-\kappa}(Q) := \sum_{n=0}^\infty Q^{-n(n+1) - \kappa n} (Q^2; Q^2)_n$. For $M \ge 1$, define $2 V_{-\kappa}^{(M)}(q) \in \mathbb{Z}[q]$ by
$$2 V_0^{(M)}(q) := -\sigma^{*(M)}(q^2) = 2\sum_{n=0}^{M-1} q^{2n+2}(q^4; q^4)_n, \qquad 2 V_{-1}^{(M)}(q) := -q\,\sigma^{(2M)}(-q) = -q\left(1 - \sum_{n=0}^{2M-1} q^{n+1}(-q; -q)_n\right),$$
$$2 V_{-\kappa-2}^{(M)}(q) := (q^2 + q^{\kappa+2})\bigl(2 V_{-\kappa}^{(M)}(q)\bigr) - 2 q^{\kappa+2} \qquad (\kappa \ge 0),$$
and set $\mathcal{F}_{-\kappa}^{(M)}(q) := \sum_{n=0}^{M-1} q^{-n(n+1) - \kappa n} (q^2; q^2)_n$.

**Theorem 277 (proved, given `v196` Lemma P209 and Corollary 57, and Lemma P341).**
1. *(Habiro ring modulo $(q^2; q^2)_M$.)* For every $\kappa \ge 0$ and every $M \ge 1$, in $\mathbb{Z}[q, q^{-1}]$,
   $$2 V_{-\kappa}^{(M)}(q) \equiv 2\,\mathcal{F}_{-\kappa}^{(M)}(q) \pmod{(q^2; q^2)_M}$$
   (and hence modulo $(q)_M$). In particular, at $k = 1$, $F_2(1, 1; q^{-1}) = -\frac{1}{2}\sigma^*(q^2)$ and $F_4(1, 1; q^{-1}) = \sigma(-q)$ in $\varprojlim_M \mathbb{Z}[q]/((q^2; q^2)_M)$ and at every root of unity $\zeta$.
2. *(Factor-$1$ radial limits for all $\kappa \ge 0$.)* For every $\kappa \ge 0$ and every primitive $m$-th root of unity $\zeta$,
   $$\lim_{t \to 0^+} V_{-\kappa}(\zeta e^{-t}) = \mathcal{F}_{-\kappa}^{(m)}(\zeta) = V_{-\kappa}^{\mathrm{term}}(\zeta).$$

*Proof.*
**(1)** Fix $M \ge 1$.
- *Base case $\kappa = 0$:* Replacing $q$ by $q^2$ in the $x = 1$ case of Lemma P341 (1) gives directly
  $$2 V_0^{(M)}(q) = -\sigma^{*(M)}(q^2) = 2\sum_{n=0}^{M-1} q^{2n+2}(q^4; q^4)_n \equiv 2\sum_{i=0}^{M-1} (q^2; q^2)_i\, q^{-i(i+1)} = 2\mathcal{F}_0^{(M)}(q) \pmod{(q^2; q^2)_M}.$$
- *Base case $\kappa = 1$:* Applying Cohen's congruence (Lemma P341 (1)) at $q \mapsto -q^{-1}$ and truncation level $2M$ gives
  $$\sigma^{(2M)}(-q) + \sigma^{*(2M)}(-q^{-1}) \equiv 0 \pmod{(-q^{-1}; -q^{-1})_{2M}}.$$
  Because $(-q^{-1}; -q^{-1})_{2M} = (-1)^M q^{-M(M+1)} (q^2; q^2)_M \prod_{j=1}^M (1 + q^{-(2j-1)})$, the modulus is divisible by $(q^2; q^2)_M$ in $\mathbb{Z}[q, q^{-1}]$. Using $((-q^{-1})^2; (-q^{-1})^2)_n = (-1)^n q^{-n(n+1)}(q^2; q^2)_n$ and $(-q^{-1})^{n+1} = (-1)^{n+1} q^{-n-1}$, we have
  $$\sigma^{*(2M)}(-q^{-1}) = 2 q^{-1} \sum_{n=0}^{2M-1} q^{-n(n+1) - n}(q^2; q^2)_n \equiv 2 q^{-1} \mathcal{F}_{-1}^{(M)}(q) \pmod{(q^2; q^2)_M},$$
  since $(q^2; q^2)_n$ is divisible by $(q^2; q^2)_M$ for $n \ge M$. Multiplying by $-q$ gives $2 V_{-1}^{(M)}(q) = -q\sigma^{(2M)}(-q) \equiv 2\mathcal{F}_{-1}^{(M)}(q) \pmod{(q^2; q^2)_M}$.
- *Induction $\kappa \to \kappa + 2$:* Shifting $n = r + 1$ ($0 \le r \le M - 2$) in $\mathcal{F}_{-\kappa}^{(M)}(q) - 1$ gives
  $$\mathcal{F}_{-\kappa}^{(M)}(q) - 1 = \sum_{r=0}^{M-2} (q^2; q^2)_r(1 - q^{2r+2}) q^{-(r+1)(r+2) - \kappa(r+1)} = q^{-\kappa-2}\mathcal{F}_{-\kappa-2}^{(M)}(q) - q^{-\kappa}\mathcal{F}_{-\kappa}^{(M)}(q) - (q^2; q^2)_M\, q^{-M(M+\kappa+1)}.$$
  Multiplying by $q^{\kappa+2}$ yields $\mathcal{F}_{-\kappa-2}^{(M)}(q) = (q^2 + q^{\kappa+2})\mathcal{F}_{-\kappa}^{(M)}(q) - q^{\kappa+2} + (q^2; q^2)_M q^{-M(M+\kappa+1)+\kappa+2} \equiv (q^2 + q^{\kappa+2})\mathcal{F}_{-\kappa}^{(M)}(q) - q^{\kappa+2} \pmod{(q^2; q^2)_M}$. Multiplying by $2$ matches the defining recurrence of $2 V_{-\kappa}^{(M)}(q)$ and completes the induction.

**(2)** For $\kappa = 0$, applying Lemma P341 (2) to $V_0(\zeta e^{-t}) = -\frac{1}{2}\sigma^*(\zeta^2 e^{-2t})$ gives $\lim_{t \to 0^+} V_0(\zeta e^{-t}) = -\frac{1}{2}\sigma^{*,\mathrm{term}}(\zeta^2) = V_0^{(m)}(\zeta) = \mathcal{F}_0^{(m)}(\zeta)$ (since $\operatorname{ord}(\zeta^4) \mid m$, the terminating sum at $m$ equals that at $\operatorname{ord}(\zeta^4)$). For $\kappa = 1$, applying Lemma P341 (2) to $V_{-1}(\zeta e^{-t}) = -\frac{1}{2}\zeta e^{-t}\sigma(-\zeta e^{-t})$ gives $\lim_{t \to 0^+} V_{-1}(\zeta e^{-t}) = -\frac{1}{2}\zeta\sigma^{\mathrm{term}}(-\zeta) = V_{-1}^{(m)}(\zeta) = \mathcal{F}_{-1}^{(m)}(\zeta)$ (since $\operatorname{ord}(-\zeta) \mid 2m$). Inducting on $\kappa \to \kappa + 2$ via $V_{-\kappa-2}(Q) = (Q^2 + Q^{\kappa+2})V_{-\kappa}(Q) - Q^{\kappa+2}$ and the recurrence of $\mathcal{F}_{-\kappa}^{(m)}(\zeta)$ (since $(\zeta^2; \zeta^2)_m = 0$) gives $\lim_{t \to 0^+} V_{-\kappa}(\zeta e^{-t}) = \mathcal{F}_{-\kappa}^{(m)}(\zeta) = V_{-\kappa}^{\mathrm{term}}(\zeta)$ for all $\kappa \ge 0$. $\square$

---

## 4. All $k \ge 1$ and $1 \le \ell \le k$ of both BLR families in the Habiro ring

Recall from `v101` §1 and `v196` §4 that for $k \ge 1$, $1 \le \ell \le k$, $b \in \{0, 1\}$, and $\chi_r := \mathbf{1}_{r < \ell}$, a tuple $0 \le n_1 \le \dots \le n_{k-1}$ is *valid* if $c_i := \sum_{r=1}^i (2 n_r + \chi_r) - b i \ge 0$ for every $1 \le i \le k - 1$ (empty tuple with $m = c = 0$ when $k = 1$). Write $m := n_{k-1}$ and $c := c_{k-1}$. The positive-side series at $q^{-1}$ truncated modulo $(q)_M$ (for $F_1, F_3$) or $(q^2; q^2)_M$ (for $F_2, F_4$) are
$$F_1^{(M)}(k, \ell; q^{-1}) := \sum_{n=0}^{M-1} (q)_n\, q^{-n(n+1)} H_n(k, \ell; 0; q^{-1}), \qquad F_3^{(M)}(k, \ell; q^{-1}) := -\sum_{n=1}^{M} (q)_{n-1}\, q^{-n^2} H_n(k, \ell; 1; q^{-1}),$$
$$F_2^{(M)}(k, \ell; q^{-1}) := \sum_{n=0}^{M-1} (q^2; q^2)_n\, q^{-n(n+1)} H_n(k, \ell; 0; q^{-1}), \qquad F_4^{(M)}(k, \ell; q^{-1}) := -2\sum_{n=1}^{M} (q^2; q^2)_{n-1}\, q^{-n^2} H_n(k, \ell; 1; q^{-1}).$$
On the negative side, the rules of `v101` §1 and `v196` §4 (proved to equal the negative cone sums for every $k \ge 1$ in `v151` Corollary 27 and `v200` Corollary 63) are built from the inner $j$-sums divided by $(q)_c$. For each $M \ge 1$ and each valid tuple with $m \le M - 1$ ($b = 0$) or $m \le M$ ($b = 1$), define the truncated rule sums by evaluating the lattice values at truncation level $M + c$:
$$2 R_{k,\ell}^{(M)}(q) := \sum_{\substack{0 \le n_1 \le \dots \le n_{k-1} \le M-1}} q^{e_0}\left(\prod_{i=1}^{k-2} \begin{bmatrix} n_{i+1} - n_i + c_i \\ c_i \end{bmatrix}_q\right) \frac{1}{(q)_c} \sum_{j=0}^{c} (-1)^j \begin{bmatrix} c \\ j \end{bmatrix}_q q^{j(j-1)/2 + (1-m)j}\bigl(2 u_{j-c}^{(M+c)}(q)\bigr),$$
$$2 R_{k,\ell}^{(3),(M)}(q) := -\sum_{\substack{0 \le n_1 \le \dots \le n_{k-1} \le M \\ \text{valid}}} q^{e_0'}\left(\prod_{i=1}^{k-2} \begin{bmatrix} n_{i+1} - n_i + c_i \\ c_i \end{bmatrix}_q\right) \frac{1}{(q)_c} \sum_{j=0}^{c} (-1)^j \begin{bmatrix} c \\ j \end{bmatrix}_q q^{j(j-1)/2 + (1-m)j + j - c - 1}\bigl(2 u_{j-c-1}^{(M+c)}(q)\bigr),$$
with $e_0, e_0'$ as in `v101` §1, and define $2\,\mathrm{rule}^{(M)}(F_2(k, \ell))(q)$ and $\mathrm{rule}^{(M)}(F_4(k, \ell))(q)$ by the identical formulas with $2 V_{j-c}^{(M+c)}(q)$ and $2 V_{j-c-1}^{(M+c)}(q)$ in place of $2 u_{j-c}^{(M+c)}(q)$ and $2 u_{j-c-1}^{(M+c)}(q)$ (recall $\mathrm{rule}(F_4)$ already carries the factor $-2$ in front of $V_{j-c-1}$, which combines with $V$ to give $-(2 V_{j-c-1})$).

**Theorem 278 (proved, given `v101` §1, `v196` §4, Theorem 276, and Theorem 277).** Let $k \ge 1$, $1 \le \ell \le k$, and $M \ge 1$.
1. *(First BLR family, all $k \ge 1$.)* For every valid tuple with $m \le M - 1$ ($F_1$) or $m \le M$ ($F_3$), the inner $j$-sum numerator in $2 R_{k,\ell}^{(M)}(q)$ (resp. $2 R_{k,\ell}^{(3),(M)}(q)$) is **divisible by $(q)_c$ in $\mathbb{Z}[q, q^{-1}]$**. Thus $2 R_{k,\ell}^{(M)}(q), 2 R_{k,\ell}^{(3),(M)}(q) \in \mathbb{Z}[q, q^{-1}]$, and
   $$2 R_{k,\ell}^{(M)}(q) \equiv F_1^{(M)}(k, \ell; q^{-1}) \pmod{(q)_M}, \qquad 2 R_{k,\ell}^{(3),(M)}(q) \equiv F_3^{(M)}(k, \ell; q^{-1}) \pmod{(q)_M}.$$
   In particular, in the Habiro ring $\widehat{\mathbb{Z}[q]}$ and at every root of unity $\zeta$, $F_1(k, \ell; \zeta^{-1}) = 2 R_{k,\ell}^{\mathrm{Hab}}(\zeta)$ and $F_3(k, \ell; \zeta^{-1}) = 2 R_{k,\ell}^{(3),\mathrm{Hab}}(\zeta)$ (half the radial limit of `v99` Corollary 6).
2. *(Second BLR family, all $k \ge 1$.)* For every valid tuple with $m \le M - 1$ ($F_2$) or $m \le M$ ($F_4$), the inner $j$-sum numerator in $2\,\mathrm{rule}^{(M)}(F_2(k, \ell))(q)$ (resp. $\mathrm{rule}^{(M)}(F_4(k, \ell))(q)$) is **divisible by $(q)_c$ in $\mathbb{Z}[q, q^{-1}]$**. Thus both lie in $\mathbb{Z}[q, q^{-1}]$, and
   $$2\,\mathrm{rule}^{(M)}\!\bigl(F_2(k, \ell)\bigr)(q) \equiv 2 F_2^{(M)}(k, \ell; q^{-1}) \pmod{(q^2; q^2)_M}, \qquad \mathrm{rule}^{(M)}\!\bigl(F_4(k, \ell)\bigr)(q) \equiv F_4^{(M)}(k, \ell; q^{-1}) \pmod{(q^2; q^2)_M}$$
   (hence also modulo $(q)_M$, with **factor $1$**).

*Proof.* First observe that every valid tuple satisfies $c \ge m$: for $b = 0$, $c = \sum_{r=1}^{k-1} (2 n_r + \chi_r) \ge 2m \ge m$; for $b = 1$, $c = c_{k-2} + 2m + \chi_{k-1} - 1$ (with $c_0 := 0$ when $k = 2$), so $c_{k-2} \ge 0$ gives $c \ge 2m - 1 \ge m$ when $m \ge 1$, while $c \ge 0 = m$ when $m = 0$ by validity.

Second, note the exact factorisation identities in $\mathbb{Z}[q]$:
$$(q)_{M+c} = (q)_M (q)_c \begin{bmatrix} M + c \\ M \end{bmatrix}_q, \qquad (q^2; q^2)_{M+c} = (q^2; q^2)_M (q^2; q^2)_c \begin{bmatrix} M + c \\ M \end{bmatrix}_{q^2},$$
with $(q)_c \mid (q^2; q^2)_c = (q)_c (-q)_c$.

**(1)** Fix a valid tuple for $F_1$ ($b = 0$, $m \le M - 1$). By Theorem 276 (1) at truncation level $M + c$, $2 u_{j-c}^{(M+c)}(q) = \mathcal{G}_{c-j}^{(M+c)}(q) + (q)_{M+c} A_j(q)$ with $A_j \in \mathbb{Z}[q, q^{-1}]$. In the inner $j$-sum:
- The $\mathcal{G}_{c-j}^{(M+c)}$ part equals
  $$\sum_{n=0}^{M+c-1} (q)_n\, q^{-n(n+1) - c n} \sum_{j=0}^{c} (-1)^j \begin{bmatrix} c \\ j \end{bmatrix}_q q^{j(j-1)/2 + (n - m + 1)j} = \sum_{n=0}^{M+c-1} (q)_n\, q^{-n(n+1) - c n} (q^{n - m + 1}; q)_c.$$
  Because $c \ge m$, for $0 \le n < m$ we have $1 - c \le n - m + 1 \le 0$, so $(q^{n - m + 1}; q)_c = 0$. For $n \ge m$, $(q^{n - m + 1}; q)_c = (q)_c \begin{bmatrix} n - m + c \\ c \end{bmatrix}_q$. Thus this part is divisible by $(q)_c$ in $\mathbb{Z}[q, q^{-1}]$, and after dividing by $(q)_c$ the terms with $M \le n \le M + c - 1$ carry $(q)_n \equiv 0 \pmod{(q)_M}$, leaving $\sum_{n=m}^{M-1} (q)_n q^{-n(n+1) - c n} \begin{bmatrix} n - m + c \\ c \end{bmatrix}_q \pmod{(q)_M}$.
- The $(q)_{M+c} A_j$ part is divisible by $(q)_{M+c} = (q)_c \cdot (q)_M \begin{bmatrix} M + c \\ M \end{bmatrix}_q$, so dividing by $(q)_c$ leaves a multiple of $(q)_M$ in $\mathbb{Z}[q, q^{-1}]$.

Multiplying by $q^{e_0} \prod_{i=1}^{k-2} \begin{bmatrix} n_{i+1} - n_i + c_i \\ c_i \end{bmatrix}_q$ and summing over all valid tuples with $m \le M - 1$ reproduces $F_1^{(M)}(k, \ell; q^{-1})$ modulo $(q)_M$ (compare `v101` §1).

For $F_3$ ($b = 1$, valid tuple with $m \le M$), substitute $2 u_{j-c-1}^{(M+c)}(q) = \mathcal{G}_{c+1-j}^{(M+c)}(q) + (q)_{M+c} B_j(q)$ and reindex $n = r + 1$ ($1 \le n \le M + c$) inside $\mathcal{G}_{c+1-j}^{(M+c)}(q)$. Since $j - c - 1 - (n - 1)n - (c + 1 - j)(n - 1) = -n^2 - c n + j n$, the $\mathcal{G}_{c+1-j}^{(M+c)}$ part of the inner $j$-sum equals
$$\sum_{n=1}^{M+c} (q)_{n-1}\, q^{-n^2 - c n} (q^{n - m + 1}; q)_c = (q)_c \sum_{n=\max(1, m)}^{M+c} (q)_{n-1}\, q^{-n^2 - c n} \begin{bmatrix} n - m + c \\ c \end{bmatrix}_q,$$
again vanishing for $1 \le n < m$ since $c \ge m$. Dividing by $(q)_c$, the terms $M + 1 \le n \le M + c$ carry $(q)_{n-1} \equiv 0 \pmod{(q)_M}$ and the $(q)_{M+c} B_j$ part divides to a multiple of $(q)_M$. Multiplying by $-q^{e_0'}\prod_{i=1}^{k-2}\begin{bmatrix} n_{i+1} - n_i + c_i \\ c_i \end{bmatrix}_q$ and summing over valid tuples with $m \le M$ yields $F_3^{(M)}(k, \ell; q^{-1}) \pmod{(q)_M}$.

**(2)** Identical, substituting Theorem 277 (1) ($2 V_{j-c}^{(M+c)} = 2\mathcal{F}_{j-c}^{(M+c)} + (q^2; q^2)_{M+c} \tilde{A}_j$, resp. $2 V_{j-c-1}^{(M+c)} = 2\mathcal{F}_{j-c-1}^{(M+c)} + (q^2; q^2)_{M+c} \tilde{B}_j$) and using $(q^2; q^2)_{M+c}/(q)_c = (-q)_c \begin{bmatrix} M + c \\ M \end{bmatrix}_{q^2} (q^2; q^2)_M \in (q^2; q^2)_M \mathbb{Z}[q]$. $\square$

---

## 5. Remarks

1. **Contrast between the two BLR families (factor $2$ vs factor $1$).** For the first family ($F_1, F_3$, lattice values $u_{-\kappa}$), the single sums carry the growing Rogers–Szegő factor $H_{\kappa+l}(1; Q)$ (equivalently, symmetric double sums where both strips survive at $x = 1$, and a recurrence boundary term $(Q)_L H_{\kappa+L-1}(Q; Q)$ that is $0$ in $\widehat{\mathbb{Z}[Q]}$ versus $1$ radially), creating the universal factor $2$ between radial limits and Habiro/terminating sums across all $\kappa \ge 0$ and all $k \ge 1$. For the second family ($F_2, F_4$, lattice values $V_{-\kappa}$), the base functions $V_0 = -\frac{1}{2}\sigma^*(Q^2)$ and $V_{-1} = -\frac{1}{2} Q \sigma(-Q)$ are ordinary bounded-coefficient Habiro series (equivalently, their double sums carry $Q^{a(a-1)/2}$, killing the vertical strip), and their recurrence $V_{-\kappa-2} = (Q^2 + Q^{\kappa+2}) V_{-\kappa} - Q^{\kappa+2}$ holds identically both analytically and modulo $(Q^2; Q^2)_M$, so there is **no factor $2$**.
2. **Scope for $k \ge 2$ radial limits.** Theorem 276 (3) and Theorem 277 (2) give direct $q$-series radial-limit proofs for every individual lattice value $u_{-\kappa}$ and $V_{-\kappa}$ ($\kappa \ge 0$), and Theorem 278 gives exact Habiro-ring congruences for every $k \ge 1$ and $1 \le \ell \le k$. Exchanging $\lim_{t \to 0^+}$ with the infinite outer $(k - 1)$-fold sum over $n_1, \dots, n_{k-1}$ in the `v101` / `v196` rule for $k \ge 2$ (where $(Q)_c$ sits in the denominator) is not proved directly from the $q$-series here; for $F_1, F_3$ the radial limit at every root of unity is already a theorem via the Maass-form vector (`v99` Corollary 6 + `v151` Corollary 27), matching $2 R_{k,\ell}^{\mathrm{Hab}}(\zeta)$ and $2 R_{k,\ell}^{(3),\mathrm{Hab}}(\zeta)$.
3. **Lean formalisation.** Lemma P340, Theorem 276 (1), Lemma P341 (1), Theorem 277 (1), and Theorem 278 are purely finite polynomial identities over $\mathbb{Z}[q, q^{-1}]$ and can be formalised directly on top of `v250` Lemma P338.

---

## 6. Verification

Script: `psi_star/v251/proof_blr_habiro_allk.py`, output in `psi_star/v251/run_log.txt` (all 6 checks pass in 10.62 s):

| Check | Statement tested | Result |
|---|---|---|
| 1 | Lemma P340: two-variable congruence mod $(q)_M$ ($0 \le \kappa \le 6$, $1 \le M \le 6$), exact equality $\pi_\kappa(1; q) = \pi_\kappa^{\mathrm{v154}}(q)$ ($0 \le \kappa \le 12$), and exact finite boundary terms for $v_\kappa^{(M)}(1; q)$ and $\mathcal{G}_\kappa^{(M)}(q)$ | All remainders identically $0$ |
| 2 | Theorem 276: univariate congruences $2 u_{-\kappa}^{(M)} \equiv \mathcal{G}_\kappa^{(M)} \pmod{(q)_M}$ ($0 \le \kappa \le 8$, $1 \le M \le 12$); radial limits at $m = 1, 2, 3$ ($t = 0.005$) for $x = 0.5$ ($\kappa \le 2$, factor $1$) and $x = 1$ ($\kappa \le 4$, factor $2$) | Exact congruences; radial limits confirmed |
| 3 | Lemma P341: two-variable Cohen/KZ congruence ($M \le 8$), exact closed-form Cohen quotient ($M \le 8$), KZ congruence ($M \le 16$), finite-product bound ($m = 1 \dots 6$), and factor-$1$ radial limits of $\sigma, \sigma^*, U(-1; q)$ | Exact; finite-product bound verified at 8,980 points ($\max$ ratio $0.1353 \le 1$) |
| 4 | Theorem 277: $2 V_{-\kappa}^{(M)} \equiv 2 \mathcal{F}_{-\kappa}^{(M)} \pmod{(q^2; q^2)_M}$ ($0 \le \kappa \le 8$, $1 \le M \le 8$); factor-$1$ radial limits $V_{-\kappa}(\zeta e^{-t}) \to \mathcal{F}_{-\kappa}(\zeta)$ ($\kappa \le 4$, $m = 1 \dots 4$) | Exact congruences; radial errors shrink cleanly from $t = 0.01$ to $t = 0.002$ |
| 5 | Theorem 278 (1): exact $(q)_c$ divisibility of every inner $j$-sum and mod $(q)_M$ congruences for $F_1(k, \ell), F_3(k, \ell)$ at $k = 2$ ($\ell = 1, 2$, $M \le 5$) and $k = 3$ ($\ell = 1, 2, 3$, $M \le 4$) | All $(q)_c$ divisions and mod $(q)_M$ remainders identically $0$ |
| 6 | Theorem 278 (2): exact $(q)_c$ divisibility of every inner $j$-sum and mod $(q^2; q^2)_M$ congruences for $F_2(k, \ell), F_4(k, \ell)$ at $k = 2$ ($\ell = 1, 2$, $M \le 4$) and $k = 3$ ($\ell = 1, 2, 3$, $M \le 3$) | All $(q)_c$ divisions and mod $(q^2; q^2)_M$ remainders identically $0$ |
