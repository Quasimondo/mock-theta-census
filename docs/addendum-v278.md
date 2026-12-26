# Mock theta search: addendum v278 (the volume rule at the roots $e^{2\pi i h/k}$ for odd $k$ and every fixed $h \ge 1$ — odd and even; exact period-sum identity, the $h = 3$ unit-circle zero and cancellation to the trivial sector, and non-vanishing for all $h \ne 3$ up to $2000$)

Session of 26 Dec 2026 (Gemini Neon with Mario Klingemann). Settles the **odd-$k$** part of open marker **"The volume rule at the roots $e^{2\pi i h/k}$, $h \ne 1$"** in `docs/open-markers.md` (`docs/addendum-v260.md` §5 item 1 and `docs/addendum-v254.md` §5 item 3): extends v260 (fixed odd $h$, even $k$) and v254 ($h = 1$, odd $k$) to **odd $k$ and every fixed positive integer $h \ge 1$ (both odd and even)**.

**Independent check** (Claude Opus 5.5, 26 Dec 2026; own code, nothing imported from the author's script: `psi_star/v278/check_v278_opus.py`, log `run_log_check_opus.txt`). **All results hold as stated; one wrong example in item 4 of §0 is corrected there (1/14 is not in the cancellation locus).** Read in full and redone by hand:
- Lemma P380: both block multipliers (∏_{ω^k=1}(1 + ω) = 2 for odd k; the h roots of X^h = −1; the sign (−1)^h(−1)^{h+1}), T₀^h = −z^k, the two majorants.
- Theorem 310: the limit ε → 0⁺ in Theorem Z and the continuation in a.
- Theorem 311: the four estimates. The proof gives more than (1) states: the error O(h/k) multiplies W̃_{[h]}(T₀)Π, and the additive errors are O(1) and O(e^{−Vol·k/(πh)}|Π|). This is what (2) needs when |W̃| is only ≥ e^{−o(k)}.
- Corollary 145: the factorisation (with 1 − p₀ = p₀^{−1}, p₀^{−2} = −p₀), the reduction of (2a + 1)k ∈ 6ℤ to 6 | w′ and v′ | k, the two lower bounds in (3).
- Lemma P381 and Theorem 312: the congruences (Frobenius in 𝔽_ℓ[T]), T and T^{−1} integral because c₀ = 1, the leading coefficient c_{h−1} = ±p₀^{h(h−1)}·2/(1 − p₀^{−1}) prime to 𝔔, the four cases of (3).
- Corollary 146.

My own numerics:
- The block multipliers for h ≤ 8, odd k ≤ 13 (to 10⁻³⁸), and the radial limits of P380 (2) at Im a = 0.6.
- Theorem 311, against an independent volume: the slope in k of log|S_{h,k}/W̃_{[h]}(T₀)| − ½log(k/h) between k ≈ 301 and 601. Vol(z) = −Im ξ_ker(a) comes from my own saddle computation. The ratios to Vol(z)/(2πh) are 0.9996 to 1.0004 for h = 1, …, 6 at a = 0.3 and 0.62.
- Corollary 145: the factorisation. The locus rule against brute force over all a = u/v with v ≤ 60 agrees; the first members are 1/10, 7/10, 5/14, 11/14, 1/22, 7/22. Along 5 | k at a = 7/10, S_{3,k}/3 − 1/(1 − 2z) equals c₁t to first order (ratio 0.988 at k = 955); |S_{3,323}| = 1.73·10⁷.
- Corollary 146 (4): Ñ₂ = 1, M̃₂ = 17, Ñ₄ = 17²·41², M̃₄ = 3⁴·73·89·3217 (numerical norms of resultants).
- Corollary 146 (5): my own 𝔽_q coefficients and gcds for every h ≤ 2000, h ≠ 3. All pass at the first prime q ≡ 1 (mod 2h) except h = 4, which needs the third, as stated. h = 3 fails at each of the first 30 primes, as it must.

**Searched first:** `docs/open-markers.md`, `docs/addendum-v254.md`, `docs/addendum-v260.md`, `docs/addendum-v261.md`, `docs/addendum-v272.md`, `docs/addendum-v276.md`. Prior proved results: $h = 1$, odd $k$ (v254 Theorems 282–283); fixed odd $h$, even $k$ (v260 Theorems 291–292, Corollary 124; non-vanishing of $\mathcal{W}_{[h]}$ in v261 Theorem 293, Corollaries 125–126 and v272 Theorem 303, Corollary 139); radial limit of $F(z; q)$ at odd-order roots on the bounded arcs $|\arg z^k| > \theta_c$ (v236 Theorem 247). Nothing on odd $k$ with $h \ne 1$ (whether odd or even $h$) was proved.

Script and output: `psi_star/v278/verify_odd_k_hk.py`, log `psi_star/v278/run_log.txt` (11 s, sympy + mpmath 30/60 dps + vectorized complex128 + python-flint; all five check groups pass).

Labels: **proved** (a complete proof is written here; nobody else has checked it), **proved, given …** (complete once the named results are granted), **verified** (numerics), **exact** (symbolic / finite-field arithmetic).

**Notation.** Throughout: $h \ge 1$ is any positive integer (**odd or even**), $k \ge 1$ is an **odd** integer with $\gcd(h, k) = 1$, $x_0 := h/k$, $b := x_0^{1/2}$, $t := -2\pi i x_0$, $q_0 := e^{2\pi i h/k}$ (a primitive $k$-th root of unity), $p_0 := e^{-\pi i k/h}$ (a primitive $2h$-th root of unity, since $k$ is odd and $\gcd(k, h) = 1$), $a \in \mathbb{C}$, $z := e^{2\pi i a}$, $T_0 := e^{\pi i(2a - 1)k/h} = p_0\, z^{k/h}$, and $P = 2^{-1/2} b^{-1} e^{\pi^2/(12t) + t/6}$. Define the two finite period sums
$$S_{h, k}(z) := \sum_{n=0}^{k-1} z^n q_0^{n(n+1)/2}(-q_0; q_0)_n, \qquad \widetilde{\mathcal{W}}_{[h]}(T; p) := \sum_{n=0}^{h-1} (-T)^n p^{n(n+1)}(p; p^2)_n.$$
Note that $\widetilde{\mathcal{W}}_{[h]}$ has degree $h - 1$ (unlike the even-$k$ sum $\mathcal{W}_{[h]}$ of v260, which terminates at degree $(h - 1)/2$ for odd $h$ only). For $a \in (0, 1)$, $\Pi(z; x_0) = (1 + W) W^{1/2}(\pi/(t(1 + 2W)))^{1/2} e^{(V(w_0) + \pi^2/12)/t}$ is the growth factor of v23 Theorem 15 and v260 Theorem 292, with $|\Pi(z; h/k)| \asymp (k/h)^{1/2} e^{\operatorname{Vol}(z)\, k/(2\pi h)}$.

---

## 0. Summary

**Why odd $k$ works for both odd $h$ and even $h$ at once.** For odd $k$, the dual nome $p_0 = e^{-\pi i k/h}$ has **even** order $2h$, so $(p_0; p_0^2)_n$ never vanishes and $\mathcal{W}(T_0; p_0)$ does not terminate. However, as $j$ runs over a block of length $h$, $p_0^{2j+1}$ runs over all $h$ roots of $\zeta^h = -1$, whose product $\prod_{\zeta^h = -1}(1 - \zeta) = 2$ gives **both** $F(z; q_0)$ (in blocks of $k$) and $\mathcal{W}(T_0; p_0)$, $\mathcal{W}(p_0^2 T_0; p_0)$ (in blocks of $h$) the **exact same geometric block multiplier $+2 z^k$** (for even $h$, the two signs $(-1)^h$ and $(p_0^h)^{h+1} = -1$ cancel against $T_0^h = -z^k$). Following v254 Theorem 282 — taking $\operatorname{Im} a$ large enough that $|2 T_0| < 1$ and $|2 z^k| < 1$, passing to the radial limit by dominated convergence, multiplying by $1 - 2 z^k$, and analytically continuing in $a$ — yields the exact period-sum identity for all $a \in \mathbb{C}$.

1. **Block multipliers and radial limits for large $\operatorname{Im} a$ (Lemma P380; proved; §1).** For every $h \ge 1$ (odd or even), every odd $k \ge 1$ with $\gcd(h, k) = 1$, and every $a \in \mathbb{C}$ with $\operatorname{Im} a > \frac{h\log 2}{2\pi k}$ (so $|2 T_0| < 1$ and $|2 z^k| < 1$), as $x = h/k + i\varepsilon \to h/k$ ($\varepsilon \to 0^+$):
   $$F(z; q) \to \frac{S_{h, k}(z)}{1 - 2 z^k}, \qquad \mathcal{W}(T; p) \to \frac{\widetilde{\mathcal{W}}_{[h]}(T_0; p_0)}{1 - 2 z^k}, \qquad \mathcal{W}(p^2 T; p) \to \frac{\widetilde{\mathcal{W}}_{[h]}(p_0^2 T_0; p_0)}{1 - 2 z^k}.$$
2. **Exact period-sum state-integral identity (Theorem 310; proved, given Lemma P380, v18 Theorem Z, and v25 Lemma R3′; §2).** For every integer $h \ge 1$ (odd or even), every odd $k \ge h$ with $\gcd(h, k) = 1$, and every $a \in \mathbb{C}$, with the state integrals at the real point $x_0 = h/k$:
   $$S_{h, k}(z) = i P e^{-\pi i a}\Bigl[(1 - 2 z^k)\, J(a/b) - I((a - 1)/b)\,\widetilde{\mathcal{W}}_{[h]}(T_0; p_0) + p_0 T_0\, I(a/b)\,\widetilde{\mathcal{W}}_{[h]}(p_0^2 T_0; p_0)\Bigr].$$
   For $h = 1$ this is v254 Theorem 282 (multiplied by $1 - 2 z^k$).
3. **Odd-$k$ volume rule for every fixed $h \ge 1$ (Theorem 311; proved, given Theorem 310, v22 Theorem 13 (a), v258 Lemma P351, v23 Lemma J, and v236 Theorem 247; §3).** For every fixed $h \ge 1$ (odd or even) and compact $K \subset (0, 1)$, as $k \to \infty$ through odd integers coprime to $h$, uniformly in $a \in K$:
   $$S_{h, k}(z) = \widetilde{\mathcal{W}}_{[h]}(T_0; p_0)\,\Pi(z; h/k) + O_{h, K}\!\left(\frac{h}{k}\,|\Pi(z; h/k)|\right).$$
   Consequently $\limsup_{k\to\infty,\, k\text{ odd}} \frac{1}{k}\log|S_{h, k}(z)| \le \frac{\operatorname{Vol}(z)}{2\pi h}$, with equality along every sequence where $|\widetilde{\mathcal{W}}_{[h]}(T_0; p_0)| \ge e^{-o(k)}$. On the bounded arcs $|\arg z^k| > \theta_c$ of v236 Theorem 247, the radial limit of $F(z; q)$ at $q_0 = e^{2\pi i h/k}$ equals $S_{h, k}(z)/(1 - 2 z^k)$ and obeys the same law.
4. **The $h = 3$ exception: an exact unit-circle zero and cancellation to the trivial sector (Corollary 145; proved, given Theorem 310, Theorem 311, v276 Theorem 307 (1), and v19 Theorem 7; §4).** Unlike the even-$k$ amplitude $\mathcal{W}_{[3]}$ of v260 (which never vanishes on $|T| = 1$), the odd-$k$ amplitude at $h = 3$ factors as
   $$\widetilde{\mathcal{W}}_{[3]}(T; p_0) = 1 - p_0 T + 2 p_0^{-1} T^2 = (1 - p_0^{-2} T)(1 - 2 p_0 T),$$
   which has the **exact unit-circle zero $T = p_0^2$**. For a fixed rational $a = u/v \in (0, 1)$ ($\gcd(u, v) = 1$), $T_0 = p_0^2$ occurs for infinitely many odd $k$ ($3 \nmid k$) **if and only if** $v = 2 m_0$ with $m_0$ odd, $3 \nmid m_0$, and $3 \mid (u + m_0)$ (starting with $a = \frac{1}{10}, \frac{7}{10}, \frac{5}{14}, \frac{11}{14}, \dots$), and then for every odd $k$ with $m_0 \mid k$, $3 \nmid k$. Along this infinite arithmetic progression the growing saddle cancels identically and *[Corrected by the check instance, 26 Dec 2026: the text had 1/14 as the third example; for m₀ = 7 the rule 3 | (u + m₀) gives u = 5, 11.]*
   $$S_{3, k}(z) = 3 \sum_{m=0}^{M-1} c_m(z)\!\left(-\frac{6\pi i}{k}\right)^m + O_{a, M}(k^{-M}) = \frac{3}{1 - 2z} + O_a(1/k) = O(1),$$
   so $\liminf_{k\to\infty} \frac{1}{k}\log|S_{3, k}(z)| = 0 < \frac{\operatorname{Vol}(z)}{6\pi} = \limsup_{k\to\infty} \frac{1}{k}\log|S_{3, k}(z)|$. For all other rationals (including every odd-denominator rational and $a = \frac{1}{2}$) and all Diophantine irrationals (including all algebraic irrationals), $\frac{1}{k}\log|S_{3, k}(z)| \to \frac{\operatorname{Vol}(z)}{6\pi}$.
5. **Mod-$\ell$ congruences and non-vanishing of $\widetilde{\mathcal{W}}_{[h]}$ on $|T| = 1$ for $h \ne 3$ (Lemma P381, Theorem 312, Corollary 146; proved, with exact $\mathbb{F}_q$ computation for $h \le 2000$; §5).**
   - Modulo $\mathfrak{P} \mid 2$, $\widetilde{\mathcal{W}}_{[2^a r]}(T; p_0) \equiv \mathcal{W}_{[r]}(T; p_r)$ ($r$ odd); modulo $\mathfrak{P} \mid \ell$ ($\ell \ge 3$ odd, $h = \ell^a r$, $\ell \nmid r$), $\widetilde{\mathcal{W}}_{[h]}(T; p_0) \equiv \widetilde{\mathcal{W}}_{[r]}(T; p_{2r})\cdot(1 + 2 T^r)^{\ell^a - 1}$ (Lemma P381).
   - For prime powers $h = \ell^a$ ($\ell \ge 5$), a unit-circle zero forces $(2 T)^{\ell^a} \equiv (2 T^{-1})^{\ell^a} \equiv -1 \pmod{\mathfrak{P}}$, hence $4 \equiv 1 \pmod{\ell}$, i.e. **$\ell = 3$** — explaining arithmetically why $h = 3$ is the unique prime-power exception!
   - Consequently $\widetilde{\mathcal{W}}_{[h]}(T; p_0) \ne 0$ on $|T| = 1$ (for every primitive $2h$-th root $p_0$), and the odd-$k$ volume rule $\frac{1}{k}\log|S_{h, k}(z)| \to \frac{\operatorname{Vol}(z)}{2\pi h}$ holds for **every** $a \in (0, 1)$ without exceptional subsequences, for: (1) $h = 1$ and all powers of two $h = 2^a$; (2) all prime powers $h = \ell^a$ with $\ell \ge 5$; (3) all $h = 2^a r$ ($a \ge 1$) for odd $r$ with $2 \nmid N_r$ (in particular $r \in \{1, 5, 9, 11, 13, 15\}$); (4) all $h = 2\ell^a$ ($\ell \ge 5, \ell \ne 17$) and $h = 4\ell^a$ ($\ell \ge 5, \ell \notin \{17, 41, 73, 89, 3217\}$); and (5) **every integer $1 \le h \le 2000$ with $h \ne 3$** (exact $\mathbb{F}_q$-gcd certification, 4.5 s).

---

## 1. Block multipliers and radial limits for large $\operatorname{Im} a$

**Lemma P380 (proved).**
Let $h \ge 1$ be any integer, $k \ge 1$ an odd integer with $\gcd(h, k) = 1$, $q_0 = e^{2\pi i h/k}$, $p_0 = e^{-\pi i k/h}$, $a \in \mathbb{C}$, $z = e^{2\pi i a}$, and $T_0 = e^{\pi i(2a - 1)k/h}$.
1. For every $n \ge 0$, writing $\mathrm{term}_n(z) := z^n q_0^{n(n+1)/2}(-q_0; q_0)_n$ and $u_n(T; p_0) := (-T)^n p_0^{n(n+1)}(p_0; p_0^2)_n$:
   $$\mathrm{term}_{n+k}(z) = 2 z^k\,\mathrm{term}_n(z), \qquad u_{n+h}(T; p_0) = (-2 T^h)\, u_n(T; p_0) \quad (\forall\, T \in \mathbb{C}).$$
   In particular, for $T \in \{T_0,\, p_0^2 T_0\}$ we have $-2 T^h = +2 z^k$.
2. If $\operatorname{Im} a > \frac{h \log 2}{2\pi k}$, then $|2 T_0| < 1$ and $|2 z^k| < 1$, and as $x = h/k + i\varepsilon$ with $\varepsilon \to 0^+$ ($q = e^{2\pi i x}$, $p = e^{-\pi i/x}$, $T = e^{\pi i(2a-1)/x}$):
   $$\lim_{\varepsilon \to 0^+} F(z; q) = \frac{S_{h, k}(z)}{1 - 2 z^k}, \qquad \lim_{\varepsilon \to 0^+} \mathcal{W}(T; p) = \frac{\widetilde{\mathcal{W}}_{[h]}(T_0; p_0)}{1 - 2 z^k}, \qquad \lim_{\varepsilon \to 0^+} \mathcal{W}(p^2 T; p) = \frac{\widetilde{\mathcal{W}}_{[h]}(p_0^2 T_0; p_0)}{1 - 2 z^k}.$$

*Proof.* **(1)** For the $q$-side: since $k$ is odd, $(n+k)(n+k+1)/2 - n(n+1)/2 = kn + k(k+1)/2 \equiv 0 \pmod{k}$, so $q_0^{(n+k)(n+k+1)/2} = q_0^{n(n+1)/2}$. Since $q_0$ is a primitive $k$-th root of unity of odd order $k$, $\prod_{i=1}^k(1 + q_0^{n+i}) = \prod_{\omega^k = 1}(1 + \omega) = \left.(X^k + 1)\right|_{X=1} = 2$. Thus $\mathrm{term}_{n+k}(z) = 2 z^k\,\mathrm{term}_n(z)$.

For the $p$-side: since $k$ is odd and $\gcd(k, h) = 1$, $p_0 = e^{-\pi i k/h}$ has exact order $2h$, with $p_0^h = (-1)^k = -1$, $p_0^{2h} = 1$, and $\operatorname{ord}(p_0^2) = h$. Under $n \mapsto n + h$:
- $(-T)^{n+h}/(-T)^n = (-1)^h T^h$;
- $p_0^{(n+h)(n+h+1) - n(n+1)} = (p_0^{2h})^n (p_0^h)^{h+1} = (-1)^{h+1}$;
- $(p_0; p_0^2)_{n+h}/(p_0; p_0^2)_n = \prod_{j=0}^{h-1}(1 - \zeta_j)$ with $\zeta_j := p_0^{2n + 2j + 1}$. Every $\zeta_j$ satisfies $\zeta_j^h = (p_0^h)^{2n+2j+1} = -1$, and $\zeta_{j_1} = \zeta_{j_2} \iff p_0^{2(j_1 - j_2)} = 1 \iff h \mid (j_1 - j_2)$, so $\{\zeta_0, \dots, \zeta_{h-1}\}$ is the exact set of $h$ roots of $X^h + 1 = 0$. Hence $\prod_{j=0}^{h-1}(1 - \zeta_j) = 1^h + 1 = 2$.

Multiplying the three factors gives $(-1)^h T^h \cdot (-1)^{h+1} \cdot 2 = -2 T^h$. For $T = T_0 = e^{\pi i(2a-1)k/h}$, $T_0^h = e^{\pi i(2a-1)k} = (-1)^k e^{2\pi i a k} = -z^k$, and $(p_0^2 T_0)^h = p_0^{2h} T_0^h = -z^k$, so $-2 T^h = +2 z^k$ for both.

**(2)** Since $\operatorname{Im} a > \frac{h\log 2}{2\pi k}$ and $h \ge 1$, $|T_0| = e^{-2\pi(\operatorname{Im} a)k/h} < \frac{1}{2}$ and $|2 z^k| = 2|T_0|^h < 1$.
- *$q$-side:* Put $s := 2\pi\varepsilon$, so $q = q_0 e^{-s}$. Writing $n = m k + r$ ($0 \le r < k$), $(-q; q)_n = \prod_{j < m} B_j \cdot \prod_{i=1}^r (1 + q^{mk+i})$ with $B_j = \prod_{i=1}^k(1 + q_0^i y_j e^{-is})$, $y_j = e^{-jks} \in (0, 1]$. For $k = 1$, $|B_j| \le 2$. For odd $k \ge 3$, $\{q_0^i : 1 \le i \le k\}$ is the full set of $k$-th roots of unity (none equal to $-1$), so $\prod_{i=1}^k(1 + q_0^i y_j) = 1 + y_j^k \le 2$ and $|1 + q_0^i y| \ge \sin(\pi/k) > 0$ on $y \in [0, 1]$ (as in v254 Theorem 282), giving $|B_j| \le 2(1 + ks/\sin(\pi/k))^k$. Thus $|z^n q^{n(n+1)/2}(-q; q)_n| \le 2^k \max(1, |z|)^k \rho^m$ with $\rho = 2|z|^k(1 + ks/\sin(\pi/k))^k < 1$ for small $s$. Dominated convergence and part (1) give $F(z; q) \to \sum_{m \ge 0} (2 z^k)^m S_{h, k}(z) = S_{h, k}(z)/(1 - 2 z^k)$.
- *$p$-side:* As $\varepsilon \to 0^+$, $|p| < 1$, $p \to p_0$, and $T \to T_0$ with $|T| < \frac{1}{2}$ for small $\varepsilon$ (and $|p^2 T| < |T|$). Since $|(p; p^2)_n| \le 2^n$ and $|p^{n(n+1)}| \le 1$, $|u_n(T; p)| \le (2|T|)^n$ and $|u_n(p^2 T; p)| \le (2|T|)^n$ have a summable geometric majorant. Dominated convergence and part (1) give $\mathcal{W}(T; p) \to \widetilde{\mathcal{W}}_{[h]}(T_0; p_0)/(1 - 2 z^k)$ and $\mathcal{W}(p^2 T; p) \to \widetilde{\mathcal{W}}_{[h]}(p_0^2 T_0; p_0)/(1 - 2 z^k)$. $\square$

---

## 2. Exact period-sum state-integral identity

**Theorem 310 (proved, given Lemma P380, v18 Theorem Z, and v25 Lemma R3′).**
Let $h \ge 1$ be any integer (odd or even), $k \ge h$ an odd integer with $\gcd(h, k) = 1$, $x_0 = h/k$, $b = x_0^{1/2}$, $q_0 = e^{2\pi i h/k}$, $p_0 = e^{-\pi i k/h}$, and $T_0 = e^{\pi i(2a - 1)k/h}$. Then for every $a \in \mathbb{C}$, with the state integrals taken at the real point $x_0 = h/k$:
$$S_{h, k}(z) = i P e^{-\pi i a}\Bigl[(1 - 2 z^k)\, J(a/b) - I((a - 1)/b)\,\widetilde{\mathcal{W}}_{[h]}(T_0; p_0) + p_0 T_0\, I(a/b)\,\widetilde{\mathcal{W}}_{[h]}(p_0^2 T_0; p_0)\Bigr].$$

*Proof.* First fix $a \in \mathbb{C}$ with $\operatorname{Im} a > \frac{h\log 2}{2\pi k}$. For $x = x_0 + i\varepsilon$ ($\varepsilon > 0$), the strip form of Theorem Z (v18 §1) holds for every $a \in \mathbb{C}$:
$$F(z; q) = i P e^{-\pi i a}\Bigl[J(a/b) - I((a - 1)/b)\,\mathcal{W}(T; p) + p T\, I(a/b)\,\mathcal{W}(p^2 T; p)\Bigr].$$
Since $0 < x_0 = h/k \le 1$, Lemma R3′ of v25 §1 gives continuity of $I((a - 1)/b)$, $I(a/b)$, and $J(a/b)$ as $\varepsilon \to 0^+$; $P$ is continuous at $x_0$. Letting $\varepsilon \to 0^+$ using Lemma P380 (2) and multiplying both sides by $1 - 2 z^k \ne 0$ yields the stated identity for $\operatorname{Im} a > \frac{h\log 2}{2\pi k}$. Both sides are entire functions of $a \in \mathbb{C}$ ($S_{h, k}(z)$, $1 - 2 z^k$, $\widetilde{\mathcal{W}}_{[h]}(T_0; p_0)$, and $\widetilde{\mathcal{W}}_{[h]}(p_0^2 T_0; p_0)$ are finite exponential polynomials in $a$, and the state integrals at $x_0 > 0$ are entire in $a$, v18 §1). By the identity theorem the identity holds for all $a \in \mathbb{C}$. $\square$

---

## 3. The odd-$k$ volume rule for every fixed $h \ge 1$

**Theorem 311 (proved, given Theorem 310, v22 Theorem 13 (a), v258 Lemma P351, v23 Lemma J, and v236 Theorem 247).**
Let $h \ge 1$ be any fixed positive integer (odd or even) and $K \subset (0, 1)$ compact.
1. There exist $k_0, C > 0$ depending only on $h$ and $K$ such that for all odd $k \ge k_0$ with $\gcd(h, k) = 1$ and all $a \in K$,
   $$\bigl|S_{h, k}(z) - \widetilde{\mathcal{W}}_{[h]}(T_0; p_0)\,\Pi(z; h/k)\bigr| \le C\,\frac{h}{k}\,|\Pi(z; h/k)|.$$
2. For every $a \in (0, 1)$, $\limsup_{k\to\infty,\, k\text{ odd},\, \gcd(h,k)=1} \frac{1}{k}\log|S_{h, k}(z)| \le \frac{\operatorname{Vol}(z)}{2\pi h}$. Along every sequence of odd $k$ coprime to $h$ with $|\widetilde{\mathcal{W}}_{[h]}(T_0; p_0)| \ge e^{-o(k)}$, $\frac{1}{k}\log|S_{h, k}(z)| \to \frac{\operatorname{Vol}(z)}{2\pi h}$; if $|\widetilde{\mathcal{W}}_{[h]}(T_0; p_0)| \ge d > 0$ along the sequence, then $S_{h, k}(z) = \widetilde{\mathcal{W}}_{[h]}(T_0; p_0)\,\Pi(z; h/k)\cdot(1 + O_{h, a}(h/(dk)))$.
3. For any odd $k \ge k_0$ ($\gcd(h, k) = 1$) and $a \in K$ with $|\arg z^k| > \theta_c \approx 0.6746$ (i.e. $\|k a\| > a_0 \approx 0.107366$), the radial limit $F(z; q_0) := \lim_{s \to 0^+} F(z; q_0 e^{-s})$ exists and equals $S_{h, k}(z)/(1 - 2 z^k)$, hence $F(z; q_0) = \frac{\widetilde{\mathcal{W}}_{[h]}(T_0; p_0)}{1 - 2 z^k}\,\Pi(z; h/k) + O_{h, K}\!\bigl(\frac{h}{k}\,|\Pi(z; h/k)|\bigr)$.

*Proof.* **(1)** In Theorem 310 with real $x_0 = h/k \to 0^+$:
- $-i P e^{-\pi i a} I((a - 1)/b) = \Pi(z; x_0)(1 + O_K(x_0))$ (v22 Theorem 13 (a), locally uniform in $a$, v258 Lemma P351 (2));
- $|I(a/b)| \le 2\varphi\, e^{-\operatorname{Vol}(z) k/(\pi h)}|I((a - 1)/b)|$ for small $x_0$ (v258 Lemma P351 (3));
- $|(1 - 2 z^k)\, i P e^{-\pi i a} J(a/b)| \le 3/(2\sqrt{2}\sin\pi a) = O_K(1)$ for $x_0 \le \frac{1}{4}$ (v23 Lemma J and $|1 - 2 z^k| \le 3$);
- $|\widetilde{\mathcal{W}}_{[h]}(T; p_0)| \le \sum_{n=0}^{h-1} 2^n = 2^h - 1$ for $|T| = 1$.

Because $\min_{a \in K} \operatorname{Vol}(z) > 0$, both the kernel term $O_K(1)$ and the decaying-saddle term $O_{h, K}(e^{-\operatorname{Vol} k/(\pi h)}|\Pi|)$ are absorbed into $O_{h, K}((h/k)|\Pi|)$ for large $k$. **(2)** Immediate from (1) and $\log|\Pi(z; h/k)| = \frac{\operatorname{Vol}(z)}{2\pi h} k + \frac{1}{2}\log k + O(1)$. **(3)** By v236 Theorem 247, on $|\arg z^k| > \theta_c$ the radial limit of $F(z; q)$ at $q_0 = e^{2\pi i h/k}$ exists and equals $S_{h, k}(z)/(1 - 2 z^k)$, and $|1 - 2 z^k| \ge 1$ on $|z| = 1$. $\square$

---

## 4. The $h = 3$ exception: unit-circle zero and cancellation to the trivial sector

**Corollary 145 (proved, given Theorem 310, Theorem 311, v276 Theorem 307 (1), and v19 Theorem 7).**
Let $h = 3$ and $p_0 = e^{-\pi i k/3}$ ($k$ odd, $3 \nmid k$, so $p_0$ is a primitive $6$-th root of unity).
1. *(Exact factorization.)* $\widetilde{\mathcal{W}}_{[3]}(T; p_0) = 1 - p_0 T + 2 p_0^{-1} T^2 = (1 - p_0^{-2} T)(1 - 2 p_0 T)$, whose unique zero on $|T| = 1$ is $T = p_0^2 = -p_0^{-1}$.
2. *(Exact cancellation locus for rational $a$.)* Let $a = u/v \in (0, 1)$ be rational with $\gcd(u, v) = 1$. Then $\widetilde{\mathcal{W}}_{[3]}(T_0; p_0) = 0$ holds for infinitely many odd $k$ ($3 \nmid k$) if and only if
   $$v = 2 m_0 \quad \text{with } m_0 \ge 5 \text{ odd},\quad 3 \nmid m_0,\quad 3 \mid (u + m_0),$$
   and then it holds for every odd $k$ with $m_0 \mid k$, $3 \nmid k$ (e.g. $a = \frac{1}{10}, \frac{7}{10}$ along $k \equiv 5, 25 \pmod{30}$). Along this infinite arithmetic progression, $z^k = -1$ and for every $M \ge 1$:
   $$S_{3, k}(z) = 3 \sum_{m=0}^{M-1} c_m(z)\!\left(-\frac{6\pi i}{k}\right)^m + O_{a, M}(k^{-M}) = \frac{3}{1 - 2z} + O_a(1/k),$$
   where $c_m(z)$ are the rational coefficients of v33 §4. Consequently, for every such rational $a$, the limit $\lim_{k\to\infty,\, k\text{ odd},\, 3\nmid k} \frac{1}{k}\log|S_{3, k}(z)|$ does **not** exist:
   $$\liminf_{\substack{k\to\infty \\ k\text{ odd},\, 3\nmid k}} \frac{1}{k}\log|S_{3, k}(z)| = 0 < \frac{\operatorname{Vol}(z)}{6\pi} = \limsup_{\substack{k\to\infty \\ k\text{ odd},\, 3\nmid k}} \frac{1}{k}\log|S_{3, k}(z)|.$$
3. *(All other rationals and Diophantine irrationals.)* For every rational $a = u/v \in (0, 1)$ not of the form in (2) (in particular every $a$ with $v$ odd, $4 \mid v$, $3 \mid v$, or $3 \nmid (u + v/2)$, including $a = \frac{1}{2}$ where $|\widetilde{\mathcal{W}}_{[3]}(1; p_0)| = 3$), $|\widetilde{\mathcal{W}}_{[3]}(T_0; p_0)|$ is bounded below by a positive constant independent of $k$, so $S_{3, k}(z) = \widetilde{\mathcal{W}}_{[3]}(T_0; p_0)\,\Pi(z; 3/k)(1 + O_a(1/k))$ and $\frac{1}{k}\log|S_{3, k}(z)| \to \frac{\operatorname{Vol}(z)}{6\pi}$. The same limit holds for every irrational $a \in (0, 1)$ with $\|(2a + 1)k/6\| \ge e^{-o(k)}$ (in particular every algebraic irrational by Liouville's theorem, and Lebesgue-almost every $a \in (0, 1)$).

*Proof.* **(1)** Since $p_0^3 = -1$, $p_0^6 = 1$, $p_0^2 - p_0 + 1 = 0 \implies 1 - p_0 = -p_0^2 = p_0^{-1}$ and $p_0^{-2} = -p_0$. Thus
$$\widetilde{\mathcal{W}}_{[3]}(T; p_0) = 1 - T p_0^2(1 - p_0) + T^2 p_0^6(1 - p_0)(1 - p_0^3) = 1 - p_0 T + 2 p_0^{-1} T^2 = (1 + p_0 T)(1 - 2 p_0 T) = (1 - p_0^{-2} T)(1 - 2 p_0 T),$$
using $-2 p_0^2 = 2 p_0^{-1}$. Its roots are $T = p_0^2$ ($|T| = 1$) and $T = \frac{1}{2} p_0^{-1}$ ($|T| = \frac{1}{2}$).

**(2)** Since $T_0 = e^{\pi i(2a-1)k/3}$ and $p_0^2 = e^{-2\pi i k/3}$, $T_0 = p_0^2 \iff \frac{(2a-1)k}{3} \equiv -\frac{2k}{3} \pmod{2} \iff (2a + 1)k \in 6\mathbb{Z}$. For $a = u/v$ ($\gcd(u, v) = 1$), put $d_0 := \gcd(2, v) \in \{1, 2\}$, $v' := v/d_0$, $w' := (2u + v)/d_0$ (so $\gcd(v', w') = 1$). Then $(2a + 1)k \in 6\mathbb{Z} \iff 6 v' \mid w' k$. Since $\gcd(k, 6) = 1$ and $\gcd(v', w') = 1$, this holds if and only if $6 \mid w'$ and $v' \mid k$.
- If $v$ is odd ($d_0 = 1$), then $w' = 2u + v$ is odd, so $6 \mid w'$ is impossible.
- If $v = 2 m_0$ ($d_0 = 2$), then $v' = m_0$ and $w' = u + m_0$ with $u$ odd ($\gcd(u, 2m_0) = 1$). Since $m_0 \mid k$ and $\gcd(k, 6) = 1$, $m_0$ must be odd and $3 \nmid m_0$ (so $m_0 \ge 5$, as $m_0 = 1$ gives $u = 1$, $u + m_0 = 2$ not divisible by $3$). Since $u$ and $m_0$ are odd, $2 \mid (u + m_0)$ automatically, so $6 \mid (u + m_0) \iff 3 \mid (u + m_0)$.

When $m_0 \mid k$ and $3 \nmid k$ (odd $k$), $T_0 = p_0^2$ gives $\widetilde{\mathcal{W}}_{[3]}(T_0; p_0) = 0$ and $z^k = -T_0^3 = -p_0^6 = -1$, so $1 - 2 z^k = 3$. In Theorem 310 the growing term vanishes identically, $|I(a/b)| = O_a(k^{1/2} e^{-k\operatorname{Vol}(z)/(6\pi)})$ by v19 Theorem 7, and $i P e^{-\pi i a} J(a/b) = \sum_{m < M} c_m(z)(-6\pi i/k)^m + O_{a, M}(k^{-M})$ by v276 Theorem 307 (1). On the other hand, along $k$ with $m_0 \nmid k$, $\gcd(k, 6) = 1$, $|1 - p_0^{-2} T_0| = 2|\sin(\pi(2a+1)k/6)| \ge 2\sin(\pi/(3 m_0)) > 0$ and $|1 - 2 p_0 T_0| \ge 1$, so Theorem 311 (2) gives $\frac{1}{k}\log|S_{3, k}(z)| \to \frac{\operatorname{Vol}(z)}{6\pi}$.

**(3)** For every rational $a = u/v$ not in (2), $(2a + 1)k/6 \notin \mathbb{Z}$ for all odd $k$ with $3 \nmid k$, so $\|(2a+1)k/6\| \ge 1/(6v)$ and $|\widetilde{\mathcal{W}}_{[3]}(T_0; p_0)| \ge 2\sin(\pi/(6v)) > 0$. For irrational $a$ with $\|(2a+1)k/6\| \ge e^{-o(k)}$, $|\widetilde{\mathcal{W}}_{[3]}(T_0; p_0)| \ge 4\|(2a+1)k/6\| \ge e^{-o(k)}$, and Theorem 311 (2) applies. $\square$

---

## 5. Mod-$\ell$ congruences and non-vanishing of $\widetilde{\mathcal{W}}_{[h]}$ on $|T| = 1$ for $h \ne 3$

**Lemma P381 (proved).**
Let $h \ge 2$ be an integer, $p_0$ a primitive $2h$-th root of unity, $\ell$ a prime divisor of $h$, $h = \ell^a r$ with $\ell \nmid r$ ($a \ge 1$), and $\mathfrak{P} \subset \overline{\mathbb{Z}}$ a prime ideal containing $\ell$.
1. *(Case $\ell = 2$, $r$ odd.)* Write $p_0 = p_{2^{a+1}} p_r$ with $\operatorname{ord}(p_{2^{a+1}}) = 2^{a+1}$ and $\operatorname{ord}(p_r) = r$. Then coefficient by coefficient,
   $$\widetilde{\mathcal{W}}_{[h]}(T; p_0) \equiv \mathcal{W}_{[r]}(T; p_r) \pmod{\mathfrak{P}},$$
   where $\mathcal{W}_{[1]} := 1$ and $\mathcal{W}_{[r]}$ is the degree-$(r-1)/2$ even-$k$ polynomial of v260–v261.
2. *(Case $\ell \ge 3$ odd, $r \ge 1$ odd or even.)* Write $p_0 = p_{\ell^a} p_{2r}$ with $\operatorname{ord}(p_{\ell^a}) = \ell^a$ and $\operatorname{ord}(p_{2r}) = 2r$ ($p_2 = -1$ when $r = 1$). Then coefficient by coefficient,
   $$\widetilde{\mathcal{W}}_{[h]}(T; p_0) \equiv \widetilde{\mathcal{W}}_{[r]}(T; p_{2r})\cdot(1 + 2 T^r)^{\ell^a - 1} \pmod{\mathfrak{P}}.$$

*Proof.* **(1)** By (C1) of v261 §1, $p_{2^{a+1}} \equiv 1 \pmod{\mathfrak{P}}$, so $p_0 \equiv p_r \pmod{\mathfrak{P}}$. For every $n > (r - 1)/2$, $(p_0; p_0^2)_n$ contains the factor $j = (r - 1)/2$, namely $1 - p_0^r = 1 - p_{2^{a+1}}^r \in \mathfrak{P}$ (since $\operatorname{ord}(p_{2^{a+1}}^r) = 2^{a+1}$ is a power of $2$). For $0 \le n \le (r - 1)/2$, each coefficient reduces to that of $\mathcal{W}_{[r]}(T; p_r)$.

**(2)** By (C1), $p_{\ell^a} \equiv 1 \pmod{\mathfrak{P}}$, so $p_0 \equiv p_{2r} \pmod{\mathfrak{P}}$ and $c_n(p_0) \equiv c_n(p_{2r}) \pmod{\mathfrak{P}}$ for all $0 \le n \le h - 1$. By the block multiplier of Lemma P380 (1) applied to $p_{2r}$ (of order $2r$), $c_{mr+s}(p_{2r}) T^{mr+s} = (-2 T^r)^m c_s(p_{2r}) T^s$ for $0 \le m < \ell^a$ and $0 \le s < r$, whence
$$\widetilde{\mathcal{W}}_{[h]}(T; p_0) \equiv \widetilde{\mathcal{W}}_{[r]}(T; p_{2r}) \sum_{m=0}^{\ell^a - 1} (-2 T^r)^m \pmod{\mathfrak{P}}.$$
In $\mathbb{F}_\ell[T]$, since $\ell^a$ is odd, $(1 + 2 T^r)\sum_{m=0}^{\ell^a - 1}(-2 T^r)^m = 1 - (-2 T^r)^{\ell^a} = 1 + (2 T^r)^{\ell^a} = (1 + 2 T^r)^{\ell^a}$. Cancelling $1 + 2 T^r$ in $\mathbb{F}_\ell[T]$ gives $\sum_{m=0}^{\ell^a - 1}(-2 T^r)^m \equiv (1 + 2 T^r)^{\ell^a - 1} \pmod{\ell}$. $\square$

For any integer $r \ge 1$ and primitive $2r$-th root $\rho$, put $\widetilde{A}_r(T; \rho) := \widetilde{\mathcal{W}}_{[r]}(T; \rho)$, $\widetilde{B}_r(T; \rho^{-1}) := T^{r-1}\widetilde{\mathcal{W}}_{[r]}(1/T; \rho^{-1})$ (monic of degree $r - 1$),
$$\widetilde{R}_r := \operatorname{Res}_T\bigl(\widetilde{A}_r(T; \rho),\, \widetilde{B}_r(T; \rho^{-1})\bigr) \in \mathbb{Z}[\rho], \qquad \widetilde{N}_r := \operatorname{Norm}_{\mathbb{Q}(\rho)/\mathbb{Q}}(\widetilde{R}_r) \in \mathbb{Z},$$
$$\widetilde{M}_r := \operatorname{Norm}_{\mathbb{Q}(\rho)/\mathbb{Q}}\!\Bigl(\operatorname{Res}_T\bigl(\widetilde{A}_r(T; \rho),\, T^r + 2\bigr)\Bigr) \in \mathbb{Z},$$
with $\widetilde{N}_1 = \widetilde{M}_1 = 1$. Let $N_r \in \mathbb{Z}$ denote the even-$k$ resultant norm of v261 §2 (for odd $r$, $N_1 = 1$).

**Theorem 312 (proved, given Lemma P381).**
Let $h \ge 2$ be an integer. Each of the following conditions implies that $\widetilde{\mathcal{W}}_{[h]}(T; p_0) \ne 0$ for every $|T| = 1$ and every primitive $2h$-th root of unity $p_0$:
1. *(Direct prime-field criterion.)* There exists a prime $q \equiv 1 \pmod{2h}$ and a primitive $2h$-th root $\rho_q \in \mathbb{F}_q$ such that $\gcd_{\mathbb{F}_q[T]}(\widetilde{A}_h(T; \rho_q),\, \widetilde{B}_h(T; \rho_q^{-1})) = 1$.
2. *(Reduction at $\ell = 2$.)* $h = 2^a r$ ($a \ge 1$, $r$ odd) and $2 \nmid N_r$ (or more weakly, $R_r \notin \mathfrak{P}$ for some prime ideal $\mathfrak{P} \mid 2$).
3. *(Reduction at an odd prime $\ell \ge 5$.)* $h = \ell^a r$ ($a \ge 1$, $\ell \ge 5$ prime, $\ell \nmid r$) and $\ell \nmid \widetilde{N}_r \widetilde{M}_r$.

*Proof.* Suppose $|T| = 1$ and $\widetilde{\mathcal{W}}_{[h]}(T; p_0) = 0$. Then $T' := \bar T = 1/T$ satisfies $\widetilde{\mathcal{W}}_{[h]}(T'; p_0^{-1}) = 0$. Since $c_0 = 1$ and all $c_n \in \mathbb{Z}[p_0]$, both $1/T$ and $1/T' = T$ are roots of monic polynomials over $\mathbb{Z}[p_0]$, hence $T, T^{-1} \in \overline{\mathbb{Z}}^\times$ are units. Moreover, $T$ is a common root of $\widetilde{A}_h(T; p_0)$ and $\widetilde{B}_h(T; p_0^{-1})$, so $\widetilde{R}_h = 0$. Because complex conjugation commutes with $\operatorname{Gal}(\mathbb{Q}(p_0)/\mathbb{Q})$, $\widetilde{R}_h = 0$ for one primitive $2h$-th root $p_0$ implies it for every primitive $2h$-th root.

**(1)** Let $\mathfrak{Q}$ be the prime ideal of $\mathbb{Z}[p_0]$ above $q$ sending $p_0 \mapsto \rho_q \in \mathbb{F}_q$. The leading coefficient of $\widetilde{B}_h$ is $1$, and the leading coefficient of $\widetilde{A}_h$ is $c_{h-1}(p_0) = (-1)^{h-1} p_0^{h(h-1)} \cdot 2/(1 - p_0^{-1})$, which is nonzero mod $\mathfrak{Q}$ because $q$ is odd and $\rho_q \ne 1$. Since $\gcd_{\mathbb{F}_q[T]}(\widetilde{A}_h, \widetilde{B}_h) = 1$, $\widetilde{R}_h \not\equiv 0 \pmod{\mathfrak{Q}}$, hence $\widetilde{R}_h \ne 0$, contradiction.

**(2)** Take $\mathfrak{P} \subset \overline{\mathbb{Z}}$ above $2$ with $R_r \notin \mathfrak{P}$. By Lemma P381 (1), $\tilde T, \tilde T^{-1} \in (\overline{\mathbb{Z}}/\mathfrak{P})^\times$ satisfy $\mathcal{W}_{[r]}(\tilde T; \tilde p_r) = \mathcal{W}_{[r]}(\tilde T^{-1}; \tilde p_r^{-1}) = 0$. For $r = 1$ this gives $1 = 0$; for $r \ge 3$, $\tilde T$ is a common root of $A_r$ and the monic polynomial $B_r$ mod $\mathfrak{P}$, forcing $R_r \in \mathfrak{P}$, contradiction.

**(3)** Take any prime ideal $\mathfrak{P} \subset \overline{\mathbb{Z}}$ containing $\ell$. Since $\ell \nmid \widetilde{N}_r \widetilde{M}_r$, neither $\widetilde{R}_r$ nor $\operatorname{Res}_T(\widetilde{A}_r(T; p_{2r}), T^r + 2)$ nor $\operatorname{Res}_T(\widetilde{A}_r(T; p_{2r}^{-1}), T^r + 2)$ lies in $\mathfrak{P}$. By Lemma P381 (2), in $\overline{\mathbb{Z}}/\mathfrak{P}$:
$$\widetilde{\mathcal{W}}_{[r]}(\tilde T; \tilde p_{2r})(1 + 2\tilde T^r)^{\ell^a - 1} = 0, \qquad \widetilde{\mathcal{W}}_{[r]}(\tilde T^{-1}; \tilde p_{2r}^{-1})(1 + 2\tilde T^{-r})^{\ell^a - 1} = 0.$$
- If $\widetilde{\mathcal{W}}_{[r]}(\tilde T; \tilde p_{2r}) = \widetilde{\mathcal{W}}_{[r]}(\tilde T^{-1}; \tilde p_{2r}^{-1}) = 0$: for $r = 1$ this gives $1 = 0$; for $r \ge 2$ it forces $\widetilde{R}_r \in \mathfrak{P}$, contradiction.
- If $1 + 2\tilde T^r = 1 + 2\tilde T^{-r} = 0$: then $1 = \tilde T^r \tilde T^{-r} = (-1/2)^2 = 1/4$ in $\overline{\mathbb{Z}}/\mathfrak{P}$, forcing $3 \equiv 0 \pmod{\ell}$, impossible for $\ell \ge 5$.
- If $\widetilde{\mathcal{W}}_{[r]}(\tilde T; \tilde p_{2r}) = 0$ and $1 + 2\tilde T^{-r} = 0$: then $\tilde T^r = -2$, so $\tilde T$ is a common root of $\widetilde{A}_r(T; \tilde p_{2r})$ and the monic polynomial $T^r + 2$ in $(\overline{\mathbb{Z}}/\mathfrak{P})[T]$, forcing $\operatorname{Res}_T(\widetilde{A}_r(T; p_{2r}), T^r + 2) \in \mathfrak{P}$, contradiction.
- If $1 + 2\tilde T^r = 0$ and $\widetilde{\mathcal{W}}_{[r]}(\tilde T^{-1}; \tilde p_{2r}^{-1}) = 0$: then $(\tilde T^{-1})^r = -2$, forcing $\operatorname{Res}_T(\widetilde{A}_r(T; p_{2r}^{-1}), T^r + 2) \in \mathfrak{P}$, contradiction. $\square$

**Corollary 146 (proved, given Theorem 311, Theorem 312, and v261 §3; parts (4)–(5) with exact computations).**
In each of the following cases, $\widetilde{\mathcal{W}}_{[h]}(T; p_0)$ has no zero on $|T| = 1$ for any primitive $2h$-th root $p_0$, and consequently for every $a \in (0, 1)$, as $k \to \infty$ through odd integers coprime to $h$,
$$S_{h, k}(z) = \widetilde{\mathcal{W}}_{[h]}(T_0; p_0)\,\Pi(z; h/k)\cdot\bigl(1 + O_{a, h}(h/k)\bigr), \qquad \lim_{\substack{k\to\infty \\ k\text{ odd},\, \gcd(h,k)=1}} \frac{1}{k}\log|S_{h, k}(z)| = \frac{\operatorname{Vol}(z)}{2\pi h}:$$
1. $h = 1$ and every power of two $h = 2^a$ ($a \ge 1$);
2. every odd prime power $h = \ell^a$ with $\ell \ge 5$, $a \ge 1$;
3. every $h = 2^a r$ ($a \ge 1$) for odd $r$ with $2 \nmid N_r$ (in particular $r \in \{1, 5, 9, 11, 13, 15\}$);
4. every $h = 2\ell^a$ ($\ell \ge 5$, $\ell \ne 17$) and every $h = 4\ell^a$ ($\ell \ge 5$, $\ell \notin \{17, 41, 73, 89, 3217\}$);
5. **every integer $1 \le h \le 2000$ with $h \ne 3$** (both odd and even).

*Proof.* (1) $r = 1$ in Theorem 312 (2). (2) $r = 1$ in Theorem 312 (3). (3) Theorem 312 (2) with the odd norms $N_5 = 29^2$, $N_9 = 512009^2 \cdot 939349^2$, $N_{11}, N_{13}, N_{15}$ of v261 §3. (4) Direct resultant computation (Check 5B): $\widetilde{N}_2 = 1$, $\widetilde{M}_2 = 17$; $\widetilde{N}_4 = 17^2 \cdot 41^2$, $\widetilde{M}_4 = 3^4 \cdot 73 \cdot 89 \cdot 3217$; apply Theorem 312 (3). (5) Exact $\mathbb{F}_q$-gcd computation via Theorem 312 (1) (`python-flint`, Check 5C): every $h \in [1, 2000] \setminus \{3\}$ passes on the first prime $q \equiv 1 \pmod{2h}$ except $h = 4$ (where $q = 17, 41$ divide $\widetilde{N}_4$ and $q = 73$ passes). The asymptotic then follows from Theorem 311 (2) since $\min_{|T|=1}|\widetilde{\mathcal{W}}_{[h]}(T; p_0)| > 0$. $\square$

---

## 6. Verification (`psi_star/v278/verify_odd_k_hk.py`, `run_log.txt`)

Self-contained script (sympy + mpmath 30/60 dps + vectorized complex128 + python-flint; 11 s; all 5 checks pass):

| Check | Result |
|---|---|
| **Check 1** (Lemma P380): block limits for $F$, $\mathcal{W}(T_0)$, $\mathcal{W}(p_0^2 T_0)$ at 9 pairs $(h, k)$ with $h \in \{1..6\}$, $k \in \{5, 7\}$, $\operatorname{Im} a = 0.55$ | all errors $\le 2.0 \times 10^{-31}$ |
| **Check 2** (Theorem 310): exact period-sum identity by direct quadrature of $J, I$ at 10 cases $(h, k)$ ($h = 1..6$, odd & even, $k \le 11$, real $a$) | relative error $6.2 \times 10^{-17}$–$1.8 \times 10^{-15}$ |
| **Check 3** (Theorem 311): $(k/h)(S_{h, k}/(\widetilde{\mathcal{W}}_{[h]}\Pi) - 1) \to K(a)$ for $a = 0.30, 0.62$ and $h = 1..6$, $k \approx 181 \to 361$ | complex distance to $K(a)$ halves across all 12 cases (down to $4 \times 10^{-4}$–$3.1 \times 10^{-2}$) |
| **Check 4** (Corollary 145): symbolic factorization at $h = 3$; $a = \frac{7}{10}$ along $5 \mid k$ ($k = 115..655$) vs $k = 323$ ($5 \nmid k$) | exact `0` symbolic diff; along $5 \mid k$: $|S_{3, k}| \to |3/(1 - 2z)| = 1.20134$ with $|(S - 3(c_0 + c_1 t))/(3 c_2 t^2) - 1| = 0.0477$ at $k = 655$; at $k = 323$ ($5 \nmid k$): $|S_{3, 323}| = 1.73 \times 10^7$ |
| **Check 5** (Lemma P381, Theorem 312, Corollary 146): 8 mod-$\ell$ congruences; exact $\widetilde{N}_r, \widetilde{M}_r$ ($r = 2, 3, 4$); exact $\mathbb{F}_q$-gcd cert for all $h \in [1, 2000] \setminus \{3\}$ | all 8 congruences exact; $1999/1999$ certified in 4.47 s (only $h = 4$ needed $q = 73$ as 3rd prime) |

---

## 7. Open

1. **Non-vanishing of $\widetilde{\mathcal{W}}_{[h]}(T; p_0)$ on $|T| = 1$ for all $h \ne 3$:** proved in Corollary 146 for $2^a$, $\ell^a$ ($\ell \ge 5$), $2^a r$ ($2 \nmid N_r$), $2\ell^a$ ($\ell \ne 17$), $4\ell^a$, and all $1 \le h \le 2000$ ($h \ne 3$). A proof covering all $h \ne 3$ (especially $h = 3^a$ for $a \ge 2$, where $\ell = 3$ is the sole prime factor and $4 \equiv 1 \pmod 3$, and arbitrary composite $h$) stays open, alongside the analogous open question for $\mathcal{W}_{[h]}$ at even $k$ (v261).
2. **Even $h$ with even $k$:** does not arise for reduced fractions ($\gcd(h, k) = 1$).
3. **Uniformity in $h$ (growing $h$ with $k$):** remains open (v260 §5 item 3).
