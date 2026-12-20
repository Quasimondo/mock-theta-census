# addendum v250 (two-variable Habiro congruences for the BLR $k = 1$ series and a direct $q$-series proof of the factor-$2$ radial limits at every root of unity)

Antigravity / Gemini Neon with Mario Klingemann, 20 Dec 2026.

**Independent check** (Claude Opus, 20 Dec 2026, `psi_star/v250/check_v250.py`, output in `run_log_check_v250.txt`; 5 checks, all passed; own code, nothing from `proof_blr_habiro.py`, no sympy). Read line by line, no gap: **Lemma P338** (the two q-Pascal identities and their combination, the telescoping from n = i − 1, the induction for R₁, the step from S₁ to S₂), **Theorem 274**, **Lemma P339** (the split d ≡ 0 / ≢ 0 mod m, |1 − re^{iθ}| ≥ |sin θ| when cos θ > 0, the three regimes and the conditions (i)–(iii) on t₀) and **Theorem 275** (absolute convergence through the Rogers–Szegő generating function, Euler's identity and the q-binomial theorem for the row sums, G₃ = G₁(Qx) + xG₁(x) and the cancellation, the closed forms of R_a^{(1)}, R_a^{(3)}, the three regions with the boundary term (Q^{m+1})_∞ in Step 1, both parts of Set 2 in Step 2, and the (a ↔ b) symmetry at x = 1). Numerically: **Lemma P338** (1)–(3), R₁, R₂ and Σ_j (q)_M/(q)_j q^{j²}[M; j] = 1 exactly for 1 ≤ M ≤ 14 (v250: M ≤ 9); **Theorem 274**: the x⁰ coefficient and both quotient identities against v249's quotients, M ≤ 14; **Theorem 275** (1): G₁, G₃ equal the double sums in ℤ[x][[Q]] to Q⁷⁰, and the row sums their closed forms for a ≤ 8 (v250: Q²⁸); **Lemma P339** (1) at 1182 points (m ≤ 12, every primitive root, t from 0.2 to 0.002, n across the three regimes), largest excess −9.7·10⁻⁷; **Theorem 275** (2), (3): G₁, G₃ summed in full along Q = ζe^{−t} for every ζ of order ≤ 4, t = 10⁻², 10⁻³, 10⁻⁴: at x = ½ and 9/10 they approach the terminating sums, at x = 1 twice them (for G₃: 1 − 2F₃(1/ζ)), the error falling like t (faster than the t^{1/m}(log 1/t)^{2+1/m} of the proof, which is only an upper bound). Corrected in place: in Step 3 the bound for the vertical strip had |x|^{S₀(t)−m−1}; since a > S₀ − m − 1 only gives a − 1 > S₀ − m − 2, it is |x|^{S₀(t)−m−2} (the limit is unchanged). Not new, as Remark 1 says: the limits at every root of unity also follow from Corollary 6 of v99 (through the Maass forms); Theorem 275 is the elementary proof. My slip: my first numerical run lost the second copy at t = 10⁻⁴, because (Q)_n H_n(x) falls below the range of double precision (about e^{−π²/(6m²t)}) before it grows back; with a running binary scale the sums are right.

Scripts and output: `psi_star/v250/proof_blr_habiro.py`, `psi_star/v250/run_log.txt`.

**Summary.** Refines `v249` Theorem 273 to two variables and settles the open problem of `v249` Remark 2 (and Remark 9.4 / Question (4) of the BLR $k = 1$ paper `papers/blr-negative-coefficients-k1/main.tex`) directly from the $q$-series:

1. **Two-variable refinement of `v249` Theorem 273 by finite $q$-Pascal telescoping (Lemma P338, Theorem 274):** Lifting $h_n(q) = \sum_{i=0}^n \begin{bmatrix} n \\ i \end{bmatrix}_q$ to the Rogers–Szegő polynomial $H_n(x; q) := \sum_{i=0}^n \begin{bmatrix} n \\ i \end{bmatrix}_q x^i$ splits both congruences of `v249` Theorem 273 coefficient-by-coefficient in $x^i$. Two $q$-Pascal identities give a three-line telescoping recurrence in $i$ for $S_1(i, M) := \sum_{n=i}^{M-1} (q)_n q^{n+1} \begin{bmatrix} n \\ i \end{bmatrix}_q$, yielding explicit closed-form quotients $R_1(i, M), R_2(i, M) \in \mathbb{Z}[q, q^{-1}]$ (**Lemma P338**) and proving the two-variable Habiro congruences
   $$\sum_{n=0}^{M-1} (q)_n\, q^{n+1}\, H_n(x; q) \equiv \sum_{i=0}^{M-1} (q)_i\, q^{-i(i+1)}\, x^i \pmod{(q)_M},$$
   $$\sum_{n=1}^{M} (q)_{n-1}\, q^n\, H_n(x; q) \equiv 1 + \sum_{i=1}^{M} (q)_{i-1}\, q^{-i^2}\, x^i \pmod{(q)_M}$$
   in $\mathbb{Z}[q, q^{-1}, x]$ for every $M \ge 1$ (**Theorem 274**). Setting $x = 1$ gives an independent proof of `v249` Theorem 273 and Corollary 113 ($F_1(\zeta^{-1}) = -2 P_1^{\mathrm{term}}(\zeta)$ and $F_3(\zeta^{-1}) = 2 P_3^{\mathrm{term}}(\zeta)$ at every root of unity $\zeta$), and equates $\sum_{i=0}^{M-1} R_1(i, M)$ and $1 + \sum_{i=1}^M R_2(i, M)$ with the quotients of `v249` Theorem 273.
2. **Direct $q$-series proof of the factor-$2$ radial limits at every root of unity and the two-variable jump at $x = 1$ (Lemma P339, Theorem 275):** Resolves `v249` Remark 2 ("Open: whether this holds at every root of unity, and why"). On $|Q| < 1$, $|x| \le 1$, the two-variable single sums equal the double sums
   $$G_1(x; Q) := \sum_{n=0}^\infty (Q)_n\, Q^{n+1}\, H_n(x; Q) = (Q)_\infty \sum_{a, b \ge 1} \frac{x^{a-1}\, Q^{ab}}{(Q)_{a+b-1}},$$
   $$G_3(x; Q) := \sum_{n=1}^\infty (Q)_{n-1}\, Q^n\, H_n(x; Q) = 1 - (Q)_\infty + (Q)_\infty \sum_{a, b \ge 1} \frac{x^a\, Q^{ab}}{(Q)_{a+b}}.$$
   An elementary logarithm bound on the tail product $(Q^n)_\infty$ at $Q = \zeta e^{-t}$ (**Lemma P339**) acts as a cutoff at $a + b \approx \frac{1}{mt}\log\frac{1}{t}$: the corner $1 \le a, b \le m$ decays exponentially ($O(e^{-1/(2m^2 \sqrt{t})})$) and the interior $a, b \ge m + 1$ decays as $O_m(t^{1/m}(\log\frac{1}{t})^{2 + 1/m})$. Along the horizontal strip $1 \le a \le m$, $b \ge 1$, exact $q$-binomial summation gives $\lim_{t \to 0^+} R_a^{(1)}(\zeta e^{-t}) = (\zeta)_{a-1}\zeta^{-a(a-1)}$ and $\lim_{t \to 0^+} R_a^{(3)}(\zeta e^{-t}) = (\zeta)_{a-1}\zeta^{-a^2}$, matching the terminating sums. For every $|x| < 1$, the vertical strip $1 \le b \le m$, $a \ge m + 1$ is damped by $x^a$ and vanishes, so there is **no factor $2$**: $\lim_{t \to 0^+} G_j(x; \zeta e^{-t}) = G_j^{\mathrm{term}}(x; \zeta)$. Right at the symmetric point $x = 1$, the vertical strip wakes up and, by exact $(a \leftrightarrow b)$ symmetry, contributes a **second identical copy** of $F_1(\zeta^{-1})$ (resp. $-F_3(\zeta^{-1})$), proving directly from the $q$-series (without Maass forms or Zwegers' transformation) that
   $$\lim_{t \to 0^+} P_1(\zeta e^{-t}) = -F_1(\zeta^{-1}) = 2\, P_1^{\mathrm{term}}(\zeta), \qquad \lim_{t \to 0^+} P_3(\zeta e^{-t}) = F_3(\zeta^{-1}) = 2\, P_3^{\mathrm{term}}(\zeta)$$
   at every root of unity $\zeta$, and showing that the single-sum tail $n \ge m$ (resp. $n \ge m + 1$) converges to a full second copy of the terminating sum even though every individual term vanishes at $Q = \zeta$.

---

## 1. Exact finite telescoping and two-variable Habiro congruences

Notation as in `v249`: $(q)_n := \prod_{k=1}^n (1 - q^k)$ ($(q)_0 := 1$), $\begin{bmatrix} n \\ i \end{bmatrix}_q := \frac{(q)_n}{(q)_i (q)_{n-i}} \in \mathbb{Z}[q]$ for $0 \le i \le n$ and $0$ otherwise, $H_n(x; q) := \sum_{i=0}^n \begin{bmatrix} n \\ i \end{bmatrix}_q x^i \in \mathbb{Z}[q, x]$, $h_n(q) := H_n(1; q)$,
$$F_1(q) = \sum_{n=0}^\infty (-1)^n q^{n(n+1)/2} (q)_n, \qquad F_3(q) = \sum_{n=1}^\infty (-1)^n q^{n(n+1)/2} (q)_{n-1},$$
and (Theorem 103 of `v96`/`v201`, Theorem 213 of `v201`)
$$P_1(Q) = -\frac{1}{2}\sum_{n=0}^\infty (Q)_n\, Q^{n+1}\, h_n(Q), \qquad P_3(Q) = \frac{1}{2}\left(1 - \sum_{n=1}^\infty (Q)_{n-1}\, Q^n\, h_n(Q)\right).$$

**Lemma P338 (proved).** For integers $M \ge 1$ and $0 \le i \le M$, define in $\mathbb{Z}[q]$
$$S_1(i, M) := \sum_{n=i}^{M-1} (q)_n\, q^{n+1} \begin{bmatrix} n \\ i \end{bmatrix}_q \quad (0 \le i \le M,\; S_1(M, M) := 0), \qquad S_2(i, M) := \sum_{n=i}^{M} (q)_{n-1}\, q^n \begin{bmatrix} n \\ i \end{bmatrix}_q \quad (1 \le i \le M).$$
Then in $\mathbb{Z}[q, q^{-1}]$:
1. $S_1(0, M) = 1 - (q)_M$, and for every $1 \le i \le M$,
   $$S_1(i, M) = (1 - q^i)\, q^{-2i}\, S_1(i - 1, M) - (q)_M\, q^{-i} \begin{bmatrix} M \\ i \end{bmatrix}_q.$$
2. For every $0 \le i \le M$,
   $$S_1(i, M) = (q)_i\, q^{-i(i+1)} - (q)_M\, R_1(i, M), \qquad R_1(i, M) := \sum_{j=0}^{i} \frac{(q)_i}{(q)_j}\, q^{-i(i+1) + j^2} \begin{bmatrix} M \\ j \end{bmatrix}_q \in \mathbb{Z}[q, q^{-1}].$$
3. For every $1 \le i \le M$,
   $$S_2(i, M) = q^i\, S_1(i, M) + S_1(i - 1, M) = (q)_{i-1}\, q^{-i^2} - (q)_M\, R_2(i, M),$$
   where
   $$R_2(i, M) := \begin{bmatrix} M \\ i \end{bmatrix}_q + \sum_{j=0}^{i-1} \frac{(q)_{i-1}}{(q)_j}\, q^{-i^2 + j^2} \begin{bmatrix} M \\ j \end{bmatrix}_q \in \mathbb{Z}[q, q^{-1}].$$

*Proof.*
**(1)** For $i = 0$, $S_1(0, M) = \sum_{n=0}^{M-1} (q)_n q^{n+1} = \sum_{n=0}^{M-1} \bigl((q)_n - (q)_{n+1}\bigr) = 1 - (q)_M$.

Now fix $1 \le i \le M$. For every integer $n \ge 0$, the two $q$-Pascal identities
$$\begin{bmatrix} n + 1 \\ i \end{bmatrix}_q - \begin{bmatrix} n \\ i \end{bmatrix}_q = q^{n + 1 - i} \begin{bmatrix} n \\ i - 1 \end{bmatrix}_q, \qquad \begin{bmatrix} n + 1 \\ i \end{bmatrix}_q = q^i \begin{bmatrix} n \\ i \end{bmatrix}_q + \begin{bmatrix} n \\ i - 1 \end{bmatrix}_q$$
(which hold also when $n < i$ under the convention $\begin{bmatrix} n \\ i \end{bmatrix}_q = 0$) combine immediately to give
$$(1 - q^{n+1}) \begin{bmatrix} n + 1 \\ i \end{bmatrix}_q - \begin{bmatrix} n \\ i \end{bmatrix}_q = q^{n + 1 - i} \begin{bmatrix} n \\ i - 1 \end{bmatrix}_q - q^{n+1}\!\left(q^i \begin{bmatrix} n \\ i \end{bmatrix}_q + \begin{bmatrix} n \\ i - 1 \end{bmatrix}_q\right) = (1 - q^i)\, q^{n + 1 - i} \begin{bmatrix} n \\ i - 1 \end{bmatrix}_q - q^{n + 1 + i} \begin{bmatrix} n \\ i \end{bmatrix}_q.$$
Multiplying both sides by $(q)_n\, q^{-i}$ and using $(q)_n (1 - q^{n+1}) = (q)_{n+1}$ yields the telescoping identity
$$(q)_{n+1}\, q^{-i} \begin{bmatrix} n + 1 \\ i \end{bmatrix}_q - (q)_n\, q^{-i} \begin{bmatrix} n \\ i \end{bmatrix}_q = (1 - q^i)\, q^{-2i}\, (q)_n\, q^{n+1} \begin{bmatrix} n \\ i - 1 \end{bmatrix}_q - (q)_n\, q^{n+1} \begin{bmatrix} n \\ i \end{bmatrix}_q.$$
Summing over $n = i - 1, i, \dots, M - 1$, the left-hand side telescopes from $n = i - 1$ (where $\begin{bmatrix} i - 1 \\ i \end{bmatrix}_q = 0$) to $n = M$, leaving
$$(q)_M\, q^{-i} \begin{bmatrix} M \\ i \end{bmatrix}_q = (1 - q^i)\, q^{-2i}\, S_1(i - 1, M) - S_1(i, M),$$
which rearranges to part (1).

**(2)** Induction on $i \in \{0, \dots, M\}$. At $i = 0$, $R_1(0, M) = 1$ and $S_1(0, M) = 1 - (q)_M$, matching part (2). Assuming the formula at $i - 1$, substituting into part (1) multiplies the main term $(q)_{i-1} q^{-(i-1)i}$ by $(1 - q^i) q^{-2i}$ to give $(q)_i q^{-i(i+1)}$, multiplies each $j$-th term of $R_1(i - 1, M)$ ($0 \le j \le i - 1$) by $(1 - q^i) q^{-2i}$ to give $\frac{(q)_i}{(q)_j} q^{-i(i+1) + j^2} \begin{bmatrix} M \\ j \end{bmatrix}_q$, and appends the $j = i$ term $q^{-i} \begin{bmatrix} M \\ i \end{bmatrix}_q = \frac{(q)_i}{(q)_i} q^{-i(i+1) + i^2} \begin{bmatrix} M \\ i \end{bmatrix}_q$. Because $\frac{(q)_i}{(q)_j} = (q^{j+1})_{i-j} \in \mathbb{Z}[q]$ for $0 \le j \le i$ and $\begin{bmatrix} M \\ j \end{bmatrix}_q \in \mathbb{Z}[q]$, we have $R_1(i, M) \in \mathbb{Z}[q, q^{-1}]$. (At $i = M$, $S_1(M, M) = 0$ also yields the finite identity $\sum_{j=0}^M \frac{(q)_M}{(q)_j} q^{j^2} \begin{bmatrix} M \\ j \end{bmatrix}_q = 1$.)

**(3)** For $1 \le i \le M$, substituting $\begin{bmatrix} n \\ i \end{bmatrix}_q = q^i \begin{bmatrix} n - 1 \\ i \end{bmatrix}_q + \begin{bmatrix} n - 1 \\ i - 1 \end{bmatrix}_q$ into $S_2(i, M)$ and shifting $m = n - 1$ ($i - 1 \le m \le M - 1$, with $\begin{bmatrix} i - 1 \\ i \end{bmatrix}_q = 0$) gives
$$S_2(i, M) = q^i \sum_{m=i}^{M-1} (q)_m\, q^{m+1} \begin{bmatrix} m \\ i \end{bmatrix}_q + \sum_{m=i-1}^{M-1} (q)_m\, q^{m+1} \begin{bmatrix} m \\ i - 1 \end{bmatrix}_q = q^i\, S_1(i, M) + S_1(i - 1, M).$$
Inserting part (2) at $i$ and $i - 1$:
- the main terms combine to
  $$q^i (q)_i\, q^{-i(i+1)} + (q)_{i-1}\, q^{-(i-1)i} = (q)_{i-1}\, q^{-i^2} \bigl((1 - q^i) + q^i\bigr) = (q)_{i-1}\, q^{-i^2};$$
- in the coefficient of $-(q)_M$, the $j = i$ term of $q^i R_1(i, M)$ is $\begin{bmatrix} M \\ i \end{bmatrix}_q$, and for each $0 \le j \le i - 1$ the $j$-th terms combine to
  $$\left(\frac{(q)_i}{(q)_j}\, q^{-i^2 + j^2} + \frac{(q)_{i-1}}{(q)_j}\, q^{-i(i-1) + j^2}\right)\begin{bmatrix} M \\ j \end{bmatrix}_q = \frac{(q)_{i-1}}{(q)_j}\, q^{-i^2 + j^2} \bigl((1 - q^i) + q^i\bigr) \begin{bmatrix} M \\ j \end{bmatrix}_q = \frac{(q)_{i-1}}{(q)_j}\, q^{-i^2 + j^2} \begin{bmatrix} M \\ j \end{bmatrix}_q,$$
  which is $R_2(i, M) \in \mathbb{Z}[q, q^{-1}]$. $\square$

**Theorem 274 (proved, given Lemma P338; refining Theorem 273 of `v249`).**
1. *(Two-variable Habiro congruences.)* For every integer $M \ge 1$, in $\mathbb{Z}[q, q^{-1}, x]$:
   $$\sum_{n=0}^{M-1} (q)_n\, q^{n+1}\, H_n(x; q) = \sum_{i=0}^{M-1} (q)_i\, q^{-i(i+1)}\, x^i - (q)_M \sum_{i=0}^{M-1} R_1(i, M)\, x^i \equiv \sum_{i=0}^{M-1} (q)_i\, q^{-i(i+1)}\, x^i \pmod{(q)_M},$$
   $$\sum_{n=1}^{M} (q)_{n-1}\, q^n\, H_n(x; q) = 1 + \sum_{i=1}^{M} (q)_{i-1}\, q^{-i^2}\, x^i - (q)_M \left(1 + \sum_{i=1}^{M} R_2(i, M)\, x^i\right) \equiv 1 + \sum_{i=1}^{M} (q)_{i-1}\, q^{-i^2}\, x^i \pmod{(q)_M}.$$
2. *(Specialisation to $x = 1$ and link to `v249` Theorem 273.)* Setting $x = 1$ recovers both congruences of `v249` Theorem 273 and Corollary 113 ($F_1(\zeta^{-1}) = -2 P_1^{\mathrm{term}}(\zeta)$, $F_3(\zeta^{-1}) = 2 P_3^{\mathrm{term}}(\zeta)$ at every root of unity $\zeta$, and equality in the Habiro ring $\widehat{\mathbb{Z}[q]} = \varprojlim_M \mathbb{Z}[q]/((q)_M)$, where $q$ is a unit since $(q)_M = 1 - q g_M(q)$ gives $q^{-1} \equiv g_M(q) \pmod{(q)_M}$), together with the polynomial quotient identities
   $$\sum_{i=0}^{M-1} R_1(i, M) = \sum_{j=0}^{M-1} q^{-j(j+1)} H_{M-1-j}(q^{-j}; q), \qquad 1 + \sum_{i=1}^{M} R_2(i, M) = \sum_{j=0}^{M} q^{-j^2} H_{M-j}(q^{-j}; q).$$

*Proof.*
**(1)** Expanding $H_n(x; q) = \sum_{i=0}^n \begin{bmatrix} n \\ i \end{bmatrix}_q x^i$ and exchanging sums:
- In the first sum, the coefficient of $x^i$ ($0 \le i \le M - 1$) is $S_1(i, M) = (q)_i q^{-i(i+1)} - (q)_M R_1(i, M)$ by Lemma P338 (2).
- In the second sum, the coefficient of $x^0$ is $\sum_{n=1}^M (q)_{n-1} q^n = \sum_{n=1}^M \bigl((q)_{n-1} - (q)_n\bigr) = 1 - (q)_M$, and for $1 \le i \le M$ the coefficient of $x^i$ is $S_2(i, M) = (q)_{i-1} q^{-i^2} - (q)_M R_2(i, M)$ by Lemma P338 (3).

**(2)** Setting $x = 1$ and comparing the quotient by $-(q)_M$ against `v249` Theorem 273 gives both identities immediately (verified directly in Check 2 for $1 \le M \le 8$). $\square$

---

## 2. Uniform radial tail-product bound

To prove the factor $2$ between the terminating sums and the radial limits at every root of unity directly from the $q$-series (without Maass forms or Zwegers' transformation), we first establish an elementary uniform upper bound for $|(Q^n)_\infty|$ along any radial ray $Q = \zeta e^{-t}$.

**Lemma P339 (proved).** Let $\zeta$ be a primitive $m$-th root of unity ($m \ge 1$), set $Q = \zeta e^{-t}$ with $t > 0$, and let
$$c_m := \begin{cases} 1 & \text{if } m \in \{1, 2, 3, 4\}, \\ \sin(2\pi/m) & \text{if } m \ge 5. \end{cases}$$
1. For every integer $n \ge 1$ and every $t > 0$,
   $$\log\bigl|(Q^n)_\infty\bigr| \le -\frac{e^{-m n t}}{m^2 t} + \frac{\mathbf{1}_{m \ge 2}}{c_m}\,\log\!\left(\frac{1}{1 - e^{-n t}}\right).$$
2. Set $S_0(t) := \frac{1}{m t} \log\!\left(\frac{1}{3 m^2 t \log(1/t)}\right)$. There exists $t_0(m) > 0$ such that for all $0 < t \le t_0(m)$:
   - *(Regime A)* for all $1 \le n \le \frac{1}{2 m t}\log\frac{1}{t}$, $\bigl|(Q^n)_\infty\bigr| \le \exp\!\left(-\frac{1}{2 m^2 \sqrt{t}}\right) \le e\, t^3$;
   - *(Regime B)* for all $\frac{1}{2 m t}\log\frac{1}{t} < n \le S_0(t)$, $\bigl|(Q^n)_\infty\bigr| \le e\, t^3$;
   - *(Regime C)* for all $n > S_0(t)$, $\bigl|(Q^n)_\infty\bigr| \le e$.

*Proof.*
**(1)** For $t > 0$ and $n \ge 1$, $\sum_{k=n}^\infty \sum_{d=1}^\infty \frac{|Q|^{kd}}{d} = \sum_{d=1}^\infty \frac{e^{-ndt}}{d(1 - e^{-dt})} \le \frac{-\log(1 - e^{-nt})}{1 - e^{-t}} < \infty$. Expanding $\log(1 - Q^k) = -\sum_{d=1}^\infty Q^{kd}/d$ and interchanging sums unconditionally yields
$$\log\bigl|(Q^n)_\infty\bigr| = \operatorname{Re}\sum_{k=n}^\infty \log(1 - Q^k) = -\sum_{d=1}^\infty \frac{e^{-ndt}}{d}\,\operatorname{Re}\!\left(\frac{\zeta^{nd}}{1 - \zeta^d e^{-dt}}\right).$$
Split the sum over $d \ge 1$ into $m \mid d$ and $m \nmid d$:
- For $d = m j$ ($j \ge 1$), $\zeta^{mj} = 1$, so every term is strictly positive; dropping $j \ge 2$ and using $1 - e^{-mt} \le m t$ gives
  $$\sum_{j=1}^\infty \frac{e^{-m n j t}}{m j (1 - e^{-m j t})} \ge \frac{e^{-m n t}}{m (1 - e^{-mt})} \ge \frac{e^{-m n t}}{m^2 t}.$$
- For $m \nmid d$ (empty if $m = 1$), write $\zeta^d = e^{i\theta}$ with $\theta \in (0, 2\pi)$ a multiple of $2\pi/m$, and $r = e^{-dt} \in (0, 1)$. Then
  $$|1 - r e^{i\theta}|^2 = (1 - r\cos\theta)^2 + r^2 \sin^2\theta = (r - \cos\theta)^2 + \sin^2\theta.$$
  If $\cos\theta \le 0$ then $1 - r\cos\theta \ge 1 \ge c_m$; if $\cos\theta > 0$ (which occurs only for $m \ge 5$) then $|1 - r e^{i\theta}| \ge |\sin\theta| \ge \sin(2\pi/m) = c_m$. Hence $\left|\operatorname{Re}\frac{\zeta^{nd}}{1 - \zeta^d e^{-dt}}\right| \le c_m^{-1}$, so
  $$\left|\sum_{\substack{d \ge 1 \\ m \nmid d}} \frac{e^{-ndt}}{d}\,\operatorname{Re}\!\left(\frac{\zeta^{nd}}{1 - \zeta^d e^{-dt}}\right)\right| \le \frac{1}{c_m}\sum_{d=1}^\infty \frac{e^{-ndt}}{d} = \frac{1}{c_m}\log\!\left(\frac{1}{1 - e^{-nt}}\right).$$
Combining the two bounds proves part (1).

**(2)** Choose $t_0(m) \in (0, e^{-1})$ small enough that for all $0 < t \le t_0(m)$:
(i) $3 m^2 t \log(1/t) < \sqrt{t}$ (so $\frac{1}{2mt}\log\frac{1}{t} < S_0(t) < \frac{1}{mt}\log\frac{1}{t}$);
(ii) $\frac{1}{c_m}\log\frac{2}{t} \le \frac{1}{2m^2 \sqrt{t}}$ and $\exp(-\frac{1}{2m^2\sqrt{t}}) \le e\, t^3$;
(iii) $t^{1/(2m)} \le \frac{1}{2}$ and $\frac{1}{c_m}\log\frac{1}{1 - t^{1/(2m)}} \le 1$.
Now apply part (1):
- If $1 \le n \le \frac{1}{2mt}\log\frac{1}{t}$, then $e^{-mnt} \ge \sqrt{t}$ and $1 - e^{-nt} \ge 1 - e^{-t} \ge t/2$, so $\log|(Q^n)_\infty| \le -\frac{1}{m^2\sqrt{t}} + \frac{1}{c_m}\log\frac{2}{t} \le -\frac{1}{2m^2\sqrt{t}}$.
- If $\frac{1}{2mt}\log\frac{1}{t} < n \le S_0(t)$, then $e^{-mnt} \ge 3m^2 t\log\frac{1}{t}$ and $e^{-nt} < t^{1/(2m)}$, so $\log|(Q^n)_\infty| \le -3\log\frac{1}{t} + 1$.
- If $n > S_0(t)$, then $e^{-nt} < t^{1/(2m)}$ and $-\frac{e^{-mnt}}{m^2 t} < 0$, so $\log|(Q^n)_\infty| \le 1$. $\square$

---

## 3. Direct $q$-series proof of the factor-$2$ radial limits and the two-variable jump at $x = 1$

For $|Q| < 1$ and $|x| \le 1$, define the two-variable analytic functions
$$G_1(x; Q) := \sum_{n=0}^\infty (Q)_n\, Q^{n+1}\, H_n(x; Q), \qquad G_3(x; Q) := \sum_{n=1}^\infty (Q)_{n-1}\, Q^n\, H_n(x; Q),$$
so that at $x = 1$ we have $G_1(1; Q) = -2 P_1(Q)$ and $1 - G_3(1; Q) = 2 P_3(Q)$.

**Theorem 275 (proved, given Lemma P338, Theorem 274, and Lemma P339).**
1. *(Exact two-variable double-sum and row-sum identities.)* For all $|Q| < 1$ and $|x| \le 1$, both series converge absolutely and satisfy
   $$G_1(x; Q) = \sum_{a=1}^\infty \sum_{b=1}^\infty x^{a-1}\, Q^{ab}\, (Q^{a+b})_\infty = (Q)_\infty \sum_{a, b \ge 1} \frac{x^{a-1}\, Q^{ab}}{(Q)_{a+b-1}},$$
   $$G_3(x; Q) = 1 - (Q)_\infty + \sum_{a=1}^\infty \sum_{b=1}^\infty x^a\, Q^{ab}\, (Q^{a+b+1})_\infty = 1 - (Q)_\infty + (Q)_\infty \sum_{a, b \ge 1} \frac{x^a\, Q^{ab}}{(Q)_{a+b}}.$$
   Moreover, for every integer $a \ge 1$, the $a$-th row sums $R_a^{(1)}(Q) := \sum_{b=1}^\infty Q^{ab} (Q^{a+b})_\infty$ and $R_a^{(3)}(Q) := \sum_{b=1}^\infty Q^{ab} (Q^{a+b+1})_\infty$ satisfy the exact identities
   $$R_a^{(1)}(Q) = \sum_{n=a-1}^\infty (Q)_n\, Q^{n+1} \begin{bmatrix} n \\ a - 1 \end{bmatrix}_Q = (Q)_{a-1}\, Q^{-a(a-1)} - (Q)_\infty\, Q^{-a(a-1)} \sum_{r=0}^{a-1} \frac{Q^{ar}}{(Q)_r},$$
   $$R_a^{(3)}(Q) = \sum_{n=a}^\infty (Q)_{n-1}\, Q^n \begin{bmatrix} n \\ a \end{bmatrix}_Q = (Q)_{a-1}\, Q^{-a^2} - (Q)_\infty\, Q^{-a^2} \sum_{r=0}^{a} \frac{Q^{ar}}{(Q)_r}.$$
2. *(Radial limits for $|x| < 1$: no factor $2$.)* Let $\zeta$ be a primitive $m$-th root of unity ($m \ge 1$). For every $x \in \mathbb{C}$ with $|x| < 1$,
   $$\lim_{t \to 0^+} G_1(x; \zeta e^{-t}) = \sum_{i=0}^{m-1} (\zeta)_i\, \zeta^{-i(i+1)}\, x^i = \sum_{n=0}^{m-1} (\zeta)_n\, \zeta^{n+1}\, H_n(x; \zeta),$$
   $$\lim_{t \to 0^+} G_3(x; \zeta e^{-t}) = 1 + \sum_{i=1}^{m} (\zeta)_{i-1}\, \zeta^{-i^2}\, x^i = \sum_{n=1}^{m} (\zeta)_{n-1}\, \zeta^n\, H_n(x; \zeta).$$
3. *(Radial limits at $x = 1$: exact factor $2$, and non-vanishing single-sum tails.)* At $x = 1$, for every primitive $m$-th root of unity $\zeta$ ($m \ge 1$),
   $$\lim_{t \to 0^+} G_1(1; \zeta e^{-t}) = 2\, F_1(\zeta^{-1}), \qquad \lim_{t \to 0^+} \bigl(1 - G_3(1; \zeta e^{-t})\bigr) = 2\, F_3(\zeta^{-1}),$$
   and hence (resolving `v249` Remark 2 for every root of unity)
   $$\lim_{t \to 0^+} P_1(\zeta e^{-t}) = -F_1(\zeta^{-1}) = 2\, P_1^{\mathrm{term}}(\zeta), \qquad \lim_{t \to 0^+} P_3(\zeta e^{-t}) = F_3(\zeta^{-1}) = 2\, P_3^{\mathrm{term}}(\zeta).$$
   Equivalently, the single-sum tails beyond the terminating indices do not vanish radially, but converge to a second copy of the terminating sum:
   $$\lim_{t \to 0^+} \sum_{n=m}^\infty (\zeta e^{-t})_n\, (\zeta e^{-t})^{n+1}\, h_n(\zeta e^{-t}) = F_1(\zeta^{-1}), \qquad \lim_{t \to 0^+} \sum_{n=m+1}^\infty (\zeta e^{-t})_{n-1}\, (\zeta e^{-t})^n\, h_n(\zeta e^{-t}) = -F_3(\zeta^{-1}).$$

*Proof.*
**(1)** Let $|Q| = r < 1$. From the Rogers–Szegő generating function $\sum_{n \ge 0} h_n(r) t^n / (r)_n = (t; r)_\infty^{-2}$ at $t = r < 1$, we have $\sum_{n \ge 0} h_n(r) r^n \le (r; r)_\infty^{-2} < \infty$; since $|(Q)_n| \le (-r; r)_\infty$ and $|H_n(x; Q)| \le h_n(r)$ for $|x| \le 1$, both $G_1(x; Q)$ and $G_3(x; Q)$ converge absolutely on $|Q| < 1$, $|x| \le 1$.

Fix $i \ge 0$ and put $a = i + 1$. Substituting $n = i + k$ ($k \ge 0$) and applying Euler's identity $(Q^{a})_k = (Q^a)_\infty / (Q^{a+k})_\infty = (Q^a)_\infty \sum_{r=0}^\infty Q^{(a+k)r}/(Q)_r$ followed by the $q$-binomial theorem $\sum_{k=0}^\infty \frac{(Q^a)_k}{(Q)_k} Q^{(r+1)k} = \frac{(Q^{a+r+1})_\infty}{(Q^{r+1})_\infty}$ (all sums absolutely convergent for $|Q| < 1$):
$$\sum_{n=i}^\infty (Q)_n\, Q^{n+1} \begin{bmatrix} n \\ i \end{bmatrix}_Q = (Q)_i\, Q^a \sum_{k=0}^\infty \frac{(Q^a)_k^2}{(Q)_k}\, Q^k = (Q)_\infty\, Q^a \sum_{r=0}^\infty \frac{Q^{ar}}{(Q)_r}\,\frac{(Q^{a+r+1})_\infty}{(Q^{r+1})_\infty} = \sum_{r=0}^\infty Q^{a(r+1)}\, (Q^{a+r+1})_\infty = R_a^{(1)}(Q),$$
setting $b = r + 1$ and using $(Q)_r (Q^{r+1})_\infty = (Q)_\infty$. Multiplying by $x^{a-1}$ and summing over $a \ge 1$ gives the double sum for $G_1(x; Q)$.

For $G_3(x; Q)$, the $q$-Pascal relation $H_n(x; Q) = H_{n-1}(Qx; Q) + x H_{n-1}(x; Q)$ ($n \ge 1$) gives $G_3(x; Q) = G_1(Qx; Q) + x G_1(x; Q)$. Inserting the double sum for $G_1$:
$$G_3(x; Q) = \sum_{a, b \ge 1} x^{a-1}\, Q^{a - 1 + ab}\, (Q^{a+b})_\infty + \sum_{a, b \ge 1} x^a\, Q^{ab}\, (Q^{a+b})_\infty.$$
The $a = 1$ terms of the first sum give $\sum_{b=1}^\infty Q^b (Q^{1+b})_\infty = 1 - (Q)_\infty$. Reindexing $a \mapsto a + 1$ in the remaining $a \ge 2$ terms of the first sum and combining $(Q^{a+b})_\infty = (1 - Q^{a+b})(Q^{a+b+1})_\infty$ in the second sum cancels $x^a Q^{a + (a+1)b} (Q^{a+1+b})_\infty$ term-by-term, leaving $G_3(x; Q) = 1 - (Q)_\infty + \sum_{a, b \ge 1} x^a Q^{ab} (Q^{a+b+1})_\infty$. Comparing coefficients of $x^a$ ($a \ge 1$) gives $\sum_{n=a}^\infty (Q)_{n-1} Q^n \begin{bmatrix} n \\ a \end{bmatrix}_Q = R_a^{(3)}(Q)$.

Finally, for every $a \ge 1$, shifting $r = a + b - 1 \ge a$ in $R_a^{(1)}(Q)$ and $r = a + b \ge a + 1$ in $R_a^{(3)}(Q)$, and applying Euler's identity $\sum_{r=0}^\infty Q^{ar}/(Q)_r = 1/(Q^a)_\infty = (Q)_{a-1}/(Q)_\infty$, yields
$$R_a^{(1)}(Q) = (Q)_\infty\, Q^{-a(a-1)} \sum_{r=a}^\infty \frac{Q^{ar}}{(Q)_r} = (Q)_{a-1}\, Q^{-a(a-1)} - (Q)_\infty\, Q^{-a(a-1)} \sum_{r=0}^{a-1} \frac{Q^{ar}}{(Q)_r},$$
$$R_a^{(3)}(Q) = (Q)_\infty\, Q^{-a^2} \sum_{r=a+1}^\infty \frac{Q^{ar}}{(Q)_r} = (Q)_{a-1}\, Q^{-a^2} - (Q)_\infty\, Q^{-a^2} \sum_{r=0}^{a} \frac{Q^{ar}}{(Q)_r}.$$

**(2) & (3)** Fix a primitive $m$-th root of unity $\zeta$, put $Q = \zeta e^{-t}$ ($0 < t \le t_0(m)$ as in Lemma P339), and let $\delta \in \{0, 1\}$. Decompose the quadrant $a, b \ge 1$ into three disjoint regions:
$$\sum_{a, b \ge 1} x^{a - 1 + \delta}\, Q^{ab}\, (Q^{a+b+\delta})_\infty = H_m^{(\delta)}(x; Q) + V_m^{(\delta)}(x; Q) + I_m^{(\delta)}(x; Q),$$
where
- $H_m^{(\delta)}(x; Q) := \sum_{a=1}^{m} x^{a - 1 + \delta} R_a^{(1 + 2\delta)}(Q)$ is the **horizontal strip** ($1 \le a \le m$, $b \ge 1$);
- $V_m^{(\delta)}(x; Q) := \sum_{b=1}^{m} \sum_{a=m+1}^\infty x^{a - 1 + \delta}\, Q^{ab}\, (Q^{a+b+\delta})_\infty$ is the **vertical strip** ($1 \le b \le m$, $a \ge m + 1$);
- $I_m^{(\delta)}(x; Q) := \sum_{a=m+1}^\infty \sum_{b=m+1}^\infty x^{a - 1 + \delta}\, Q^{ab}\, (Q^{a+b+\delta})_\infty$ is the **interior** ($a \ge m + 1$, $b \ge m + 1$).

We evaluate each of the three pieces as $t \to 0^+$.

*Step 1 (Horizontal strip $H_m^{(\delta)}$).* For every $1 \le a \le m$:
- In $R_a^{(1)}(Q)$, every denominator $(Q)_r$ ($0 \le r \le a - 1 \le m - 1$) converges to $(\zeta)_r \neq 0$, while $(Q)_\infty \to 0$ exponentially by Lemma P339 (Regime A at $n = 1$). Thus $\lim_{t \to 0^+} R_a^{(1)}(Q) = (\zeta)_{a-1} \zeta^{-a(a-1)}$.
- In $R_a^{(3)}(Q)$, the same holds for every $0 \le r \le m - 1$, and for the single boundary term $a = r = m$ we have $(Q)_\infty Q^{-m^2} \frac{Q^{m^2}}{(Q)_m} = (Q^{m+1})_\infty \to 0$ exponentially by Lemma P339 (Regime A at $n = m + 1$). Thus $\lim_{t \to 0^+} R_a^{(3)}(Q) = (\zeta)_{a-1} \zeta^{-a^2}$.

Summing over $1 \le a \le m$ (writing $i = a - 1$ for $\delta = 0$ and $i = a$ for $\delta = 1$) gives, for every $x \in \mathbb{C}$,
$$\lim_{t \to 0^+} H_m^{(0)}(x; Q) = \sum_{i=0}^{m-1} (\zeta)_i\, \zeta^{-i(i+1)}\, x^i, \qquad \lim_{t \to 0^+} H_m^{(1)}(x; Q) = \sum_{i=1}^{m} (\zeta)_{i-1}\, \zeta^{-i^2}\, x^i.$$

*Step 2 (Interior $I_m^{(\delta)} \to 0$ uniformly on $|x| \le 1$).* Assume $t \le t_0(m)$ is also small enough that $S_1(t) := S_0(t) - \delta > 2m + 3$ and $S_1(t) t \ge 2$. Since $|x| \le 1$,
$$\bigl|I_m^{(\delta)}(x; Q)\bigr| \le \sum_{a, b \ge m+1} e^{-abt}\, \bigl|(Q^{a+b+\delta})_\infty\bigr|.$$
Split into Set 1 ($a + b + \delta \le S_0(t)$) and Set 2 ($a + b + \delta > S_0(t)$, i.e. $a + b > S_1(t)$):
- On Set 1, Lemma P339 (Regimes A and B) gives $|(Q^{a+b+\delta})_\infty| \le e\, t^3$, while $e^{-abt} \le 1$ and the number of positive pairs with $a + b \le S_0(t)$ is at most $S_0(t)^2 \le \frac{1}{m^2 t^2} (\log\frac{1}{t})^2$. Thus Set 1 contributes at most $\frac{e}{m^2}\, t (\log\frac{1}{t})^2 \to 0$.
- On Set 2, Lemma P339 (Regime C) gives $|(Q^{a+b+\delta})_\infty| \le e$. By $(a \leftrightarrow b)$ symmetry, with $b_0(a) := \max(a,\, \lfloor S_1 \rfloor + 1 - a) \ge \max(a,\, S_1 - a)$,
  $$\sum_{\substack{a, b \ge m+1 \\ a + b > S_1}} e^{-abt} \le 2 \sum_{a=m+1}^\infty \sum_{b = b_0(a)}^\infty e^{-abt} = 2 \sum_{a=m+1}^\infty \frac{e^{-a\, b_0(a)\, t}}{1 - e^{-at}}.$$
  Split at $a \le S_1/2$ versus $a > S_1/2$:
  - For $m + 1 \le a \le S_1/2$: $a\, b_0(a) \ge a(S_1 - a) \ge (m + 1)(S_1 - m - 1)$ (concavity on $[m+1, S_1/2]$), and $1 - e^{-u} \ge \frac{u}{1 + u}$ ($u > 0$) gives $\frac{1}{1 - e^{-at}} \le 1 + \frac{1}{at}$, so
    $$\sum_{a=m+1}^{\lfloor S_1/2 \rfloor} \frac{1}{1 - e^{-at}} \le \frac{S_1}{2} + \frac{1}{t}(1 + \log S_1) \le \frac{3}{t}\log\frac{1}{t}$$
    for small $t$. Since $e^{-(m+1) S_0 t} = \bigl(3 m^2 t \log\frac{1}{t}\bigr)^{1 + 1/m}$, this sub-sum contributes at most
    $$2 e \cdot e^{(m+1)(m+1+\delta)t} \cdot \bigl(3 m^2 t \log\frac{1}{t}\bigr)^{1 + 1/m} \cdot \frac{3}{t}\log\frac{1}{t} = O_m\!\left(t^{1/m}\left(\log\frac{1}{t}\right)^{2 + 1/m}\right) \longrightarrow 0.$$
  - For $a > S_1/2$: $b_0(a) = a$, $at > S_1 t / 2 \ge 1$ so $1 - e^{-at} \ge 1 - e^{-1} > \frac{1}{2}$, and $a^2 t \ge a (S_1 t / 2)$, so this sub-sum contributes at most
    $$4 e \sum_{a = \lfloor S_1/2 \rfloor + 1}^\infty e^{-a (S_1 t / 2)} \le 8 e\, e^{-S_1^2 t / 4} \longrightarrow 0.$$

Hence $\lim_{t \to 0^+} I_m^{(\delta)}(x; \zeta e^{-t}) = 0$ uniformly for $|x| \le 1$.

*Step 3 (Vertical strip $V_m^{(\delta)}$: $|x| < 1$ versus $x = 1$).*
- **Case $|x| < 1$:** Using $|Q^{ab}| \le 1$ and splitting at $a + b + \delta \le S_0(t)$ versus $a + b + \delta > S_0(t)$ via Lemma P339,
  $$\bigl|V_m^{(\delta)}(x; Q)\bigr| \le \sum_{b=1}^{m} \left(\sum_{a=m+1}^{\lfloor S_0 \rfloor} |x|^{a-1}\, e\, t^3 + \sum_{a > S_0 - m - 1} |x|^{a-1}\, e\right) \le \frac{m e}{1 - |x|}\left(t^3 + |x|^{S_0(t) - m - 2}\right) \longrightarrow 0$$
  as $t \to 0^+$ (since $S_0(t) \to \infty$ and $|x| < 1$). Together with Steps 1–2, $(Q)_\infty \to 0$, and Theorem 274 (1) evaluated at $q = \zeta$, this proves part (2).
- **Case $x = 1$:** By the exact $(a \leftrightarrow b)$ symmetry of $Q^{ab} (Q^{a+b+\delta})_\infty$,
  $$V_m^{(\delta)}(1; Q) = H_m^{(\delta)}(1; Q) - \sum_{a=1}^{m} \sum_{b=1}^{m} Q^{ab}\, (Q^{a+b+\delta})_\infty.$$
  In the finite corner overlap $1 \le a, b \le m$, every index $a + b + \delta \le 2m + 1$ lies in Regime A of Lemma P339 for small $t$, so the overlap is at most $m^2 \exp(-\frac{1}{2m^2 \sqrt{t}}) \to 0$. Therefore $\lim_{t \to 0^+} V_m^{(\delta)}(1; Q) = \lim_{t \to 0^+} H_m^{(\delta)}(1; Q)$, which equals $F_1(\zeta^{-1})$ for $\delta = 0$ and $-F_3(\zeta^{-1})$ for $\delta = 1$. Combining Steps 1–3 with $(Q)_\infty \to 0$ gives
  $$\lim_{t \to 0^+} G_1(1; \zeta e^{-t}) = 2\, F_1(\zeta^{-1}), \qquad \lim_{t \to 0^+} G_3(1; \zeta e^{-t}) = 1 - 2\, F_3(\zeta^{-1}),$$
  and therefore $\lim_{t \to 0^+} P_1(\zeta e^{-t}) = -F_1(\zeta^{-1}) = 2 P_1^{\mathrm{term}}(\zeta)$ and $\lim_{t \to 0^+} P_3(\zeta e^{-t}) = F_3(\zeta^{-1}) = 2 P_3^{\mathrm{term}}(\zeta)$ by Theorem 274 (2) (and `v249` Corollary 113). Finally, subtracting the finite heads $\sum_{n=0}^{m-1} (Q)_n Q^{n+1} h_n(Q) \to F_1(\zeta^{-1})$ and $\sum_{n=1}^m (Q)_{n-1} Q^n h_n(Q) \to 1 - F_3(\zeta^{-1})$ (continuous at $Q = \zeta$) yields the stated limits of the single-sum tails. $\square$

---

## 4. Remarks

1. **Relationship to `v97`–`v99` and non-tangential limits.** In `v97` Theorem 104, `v98` Theorem 106, and `v99` Corollary 6, the non-tangential limits $\lim_{Q \to \zeta} P_1(Q) = -F_1(\zeta^{-1})$ and $\lim_{Q \to \zeta} P_3(Q) = F_3(\zeta^{-1})$ were proved from the Maass form / Zwegers transformation and Lewis–Zagier period functions (together with Theorem 103 of `v96`/`v201`). Theorem 275 gives a completely independent, elementary proof along every radial ray directly from the $q$-series, and identifies the exact mechanism behind the factor $2$: in the single sum $\sum_{n \ge 0} (Q)_n Q^{n+1} h_n(Q)$, every fixed $i < m$ has a vanishing $n \ge m$ tail ($R_{i+1}^{(1)}(Q) - S_1(i, m; Q) \to 0$), so the terminating sum $n < m$ captures the horizontal strip $1 \le a \le m$; the $n \ge m$ tail is asymptotically the sum over $a \ge m + 1$, which concentrates on the symmetric vertical strip $1 \le b \le m$ around $a \sim \frac{1}{mt}\log\frac{1}{t}$ and contributes a second identical copy of $F_1(\zeta^{-1})$.
2. **Remark 9.5 (2) of the BLR $k = 1$ paper (the second variable $x$).** Weighting $\begin{bmatrix} n \\ i \end{bmatrix}_Q$ by $x^i$ in $h_n(Q)$ inserts $x^{a-1}$ (for $P_1$) and $x^a$ (for $P_3$) into the double sums of Theorem 1.1 (Theorem 275 (1)), breaking their $(a \leftrightarrow b)$ symmetry. This damping of the vertical strip for $|x| < 1$ explains why the radial limit agrees with the terminating sum for every $|x| < 1$ and jumps discontinuously by a factor of $2$ right at $x = 1$. On the unit circle $|x| = 1$ with $x \neq 1$, the vertical strip can even diverge (for instance at $m = 2$, $\zeta = -1$, $x = -1$, where $R_b$ involves $(Q)_\infty / (-Q)_\infty \sim \sqrt{\pi/t}$). Whether there is a natural cone-sum deformation corresponding to $x$ remains open.
3. **Lean formalisation.** Lemma P338 and Theorem 274 use only the two $q$-Pascal identities and finite telescoping over $\mathbb{Z}[q, q^{-1}]$ and are immediately amenable to formalisation in Lean 4.

---

## 5. Verification

Script: `psi_star/v250/proof_blr_habiro.py`, output in `psi_star/v250/run_log.txt` (all 6 checks pass):

| Check | Statement tested | Result |
|---|---|---|
| 1 | Lemma P338 Parts 1–3 and bonus identity $\sum_{j=0}^M \frac{(q)_M}{(q)_j} q^{j^2} \begin{bmatrix} M \\ j \end{bmatrix}_q = 1$ symbolically in $\mathbb{Z}[q, q^{-1}]$ | Exact for all $1 \le M \le 9$, all $i$ |
| 2 | Theorem 274: two-variable congruences mod $(q)_M$ in $\mathbb{Z}[q, q^{-1}, x]$ and match with `v249` Theorem 273 quotients ($1 \le M \le 8$), univariate congruences in $\mathbb{Z}[q, q^{-1}]$ ($1 \le M \le 20$), and $F_1(\zeta^{-1}) = -2 P_1^{\mathrm{term}}(\zeta)$, $F_3(\zeta^{-1}) = 2 P_3^{\mathrm{term}}(\zeta)$ ($1 \le m \le 12$) | All remainders identically $0$; root evaluations match to $\le 7.5 \cdot 10^{-28}$ |
| 3 | Theorem 275 (1): exact two-variable double-sum and row-sum identities $R_a^{(1)}(Q), R_a^{(3)}(Q)$ in $\mathbb{Z}[[Q]]$ | Exact mod $Q^{28}$ for all $1 \le a \le 8$ |
| 4 | Lemma P339 (1): universal radial tail-product bound across $m = 1, \dots, 6$, primitive roots, $t \in \{0.05, 0.01\}$, and $n$ across Regimes A–C | Verified at 134 points; $\max(\mathrm{LHS} - \mathrm{RHS}) = -5.09 \cdot 10^{-5} \le 0$ |
| 5 | Theorem 275 (3): horizontal strip, vertical strip, overlap, interior, and total for both $P_1(\zeta e^{-t})$ and $P_3(\zeta e^{-t})$ at $m = 1, 2, 3, 4$ ($t = 0.02 \to 0.005$) | Monotonic shrinkage toward $-F_1(\zeta^{-1})$ and $F_3(\zeta^{-1})$; overlap $\le 6 \cdot 10^{-7}$ |
| 6 | Theorem 275 (2)–(3): discontinuous jump from $1\times$ ($x = 0.5, 0.8$) to $2\times$ ($x = 1.0$) at $m = 1, 2, 3$, plus direct single-sum split ($n < m$ vs $n \ge m$) at $\zeta = \pm 1$ ($t = 0.02 \to 0.005$) | Jump confirmed; single-sum $n \ge m$ tail converges to $F_1(\zeta^{-1})$ |
