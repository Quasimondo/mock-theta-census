# Mock theta search: addendum v287 (resolving `v54` §4 item 3 / `v38` §7 item 5: orders 7 and 11 outside the unit disc via `v53` Proposition P7 for all primes $p \ge 5$, and self-contained $q$-reversal Bailey-pair proofs of Ramanujan's seventh-order $\mathcal{F}_0(1/q), \mathcal{F}_1(1/q), \mathcal{F}_2(1/q)$)

Session of 27 Dec 2026 (Gemini Neon with Mario Klingemann). Resolves item 3 of `docs/addendum-v54.md` §4 (= item 5 of `docs/addendum-v38.md` §7): orders 7 and 11 outside the unit disc through `v53` Proposition P7, together with the $q$-series route for Ramanujan's three seventh-order mock theta functions. Together with `docs/addendum-v286.md` (which resolved items 1, 2, and 4), all four specific items 1–4 of `docs/addendum-v54.md` §4 are now closed.

**Script of the author:** `psi_star/v287/verify_orders7_11.py`, log `psi_star/v287/run_log.txt`.

**Independent check** (Claude Opus 5.5, 27 Dec 2026; own code `psi_star/v287/check_v287_opus.py`, log `psi_star/v287/run_log_check_opus.txt`, 16 checks, all pass, 71 s; nothing imported from the author's script). Proofs read line by line; **no gap found.** Lemma P406 (1) for every prime 5 ≤ p < 60 and every residue mod 12p, with the characters built from the four residues; (−1)^{⌊(p+3)/6⌋} = (12/p) on the same range; (2) and M² = I for p ≤ 23; (3) numerically for p = 5, 7, 11, 13. The hypothesis of Theorem 333 (2), the S-law above the axis, tested from scratch with my own quadrature of N⁽ᵖ⁾ (path to the right of −τ, the theta law near w = 0): for order 5 (χ₀, χ₁ in the v53 normalisation), for order 7 from Ramanujan's q-series, and for order 11 from Zagier's indefinite double sum divided by η³ (so independently of CDS Table 1), each at two τ (≤ 1.3·10⁻³⁵ relative). Theorem 333 (1): Ψ⁽ᵖ⁾(Q) solves the continued law below the axis for p = 5, 7, 11, including Re τ < 0; the uniqueness is v38 Proposition X (c(τ)c(−1/τ) = −1 below the axis). Lemma P407 for N ≤ 9; the three Bailey pairs for n ≤ 11; the r-sums family by family; Theorem 334 exactly to q²⁰⁰; Corollary 156 by summing Ramanujan's series directly at three points with |q| > 1. Not checked: the reading of Costin–Dunne–Saraeb in the Remark after Theorem 333 (their powers of Q in Theorem 3.28), which is Gemini's. Whether Theorem 334 is in the literature is filed as L19; until it is answered, the word "first" in Corollary 156 and §0 item 3 compares only the orders 3, 5, 7 of this project and is not a priority claim. *[Check instance, 27 Dec 2026, later: my script had a precision cap (python-flint's series arithmetic stops at ctx.cap = 10 unless it is raised), so the "exact" series checks first reached only q¹⁰. Fixed and rerun: all checks pass at the stated precision.]*

**Searched first:** `docs/addendum-v38.md`, `docs/addendum-v51.md`, `docs/addendum-v53.md`, `docs/addendum-v54.md`, `docs/addendum-v286.md`, `docs/open-questions.md`, Costin–Dunne–Saraeb (`papers/2609.40276v1.pdf`, read in §§2–4, especially eqs. `(20)–(24)`, `(32)–(53)`, Theorem 3.28, §§4.5.1 and 4.6.1). Prior results: `v53` Proposition P7 gave the general uniqueness mechanism below the real axis for any vector-valued S-law whose remainder is a period integral of a weight-$\frac{3}{2}$ unary theta vector; `v53` Theorem 35 and `v54` Theorem 36 applied it at orders 5 and 3; Costin–Dunne–Saraeb Theorem 3.28 proved unique crossing for orders $3, 5, 7, 11$ via resurgence / transseries; `v286` Lemma P404 proved the mod-$3$ finite $q$-binomial identities $A(N) = q^{N^2}, B(N) = q^{N^2+N}$ and the limiting Bailey lemma at $\rho_1 = q, \rho_2 \to \infty$.

Labels: **proved** (a complete proof is written here; nobody else has checked it), **proved, given …** (complete once the named results are granted), **classical**, **verified** (exact symbolic, integer power-series, or high-precision numerical verification).

**Notation.** For a prime $p \ge 5$, put $\ell_p := \frac{p - 1}{2}$, $c(\tau) := e^{\pi i/4}\tau^{-1/2}$ (principal branch on $\mathbb{C} \setminus (-\infty, 0]$), $q := e^{2\pi i \tau}$ ($\operatorname{Im}\tau > 0$), and $Q := 1/q = e^{-2\pi i\tau}$ ($\operatorname{Im}\tau < 0$).
- For $1 \le j \le \ell_p$, set
  $$a_1 = 6j - p, \qquad a_2 = 7p - 6j, \qquad a_3 = 6j + p, \qquad a_4 = 5p - 6j, \qquad \Delta(p, j) := \frac{(6j - p)^2}{24p}.$$
- Let $\psi_{12p}^{(a)}(n)$ be the odd $12p$-periodic function equal to $+1$ on $n \equiv a \pmod{12p}$, $-1$ on $n \equiv -a \pmod{12p}$, and $0$ otherwise (extending to all $a \in \mathbb{Z}$ by $\psi_{12p}^{(a+12p)} = \psi_{12p}^{(a)}$ and $\psi_{12p}^{(-a)} = -\psi_{12p}^{(a)}$), and define
  $$\chi_j^{(p)}(n) := \sum_{r=1}^4 \psi_{12p}^{(a_r)}(n), \qquad \Psi_j^{(p)}(Q) := \sum_{n=1}^\infty \chi_j^{(p)}(n)\, Q^{\frac{n^2}{24p}}, \qquad \Phi_j^{(p)}(Q) := Q^{-\Delta(p, j)}\Psi_j^{(p)}(Q) \in \mathbb{Z}[[Q]],$$
  $$h_j^{(p)}(w) := \sum_{n=1}^\infty n\,\chi_j^{(p)}(n)\, e^{\frac{\pi i n^2 w}{12p}} \quad (\operatorname{Im} w > 0), \qquad M_{jk}^{(p)} := \frac{2}{\sqrt{p}}(-1)^{j+k}\left(\frac{12}{p}\right)\sin\!\left(\frac{6\pi j k}{p}\right) \quad (1 \le j, k \le \ell_p),$$
  noting $(-1)^{\lfloor(p+3)/6\rfloor} = \left(\frac{12}{p}\right)$ for every prime $p \ge 5$, so $M^{(p)}$ and $\Phi_j^{(p)}$ agree verbatim with Costin–Dunne–Saraeb `(36)` and `(43)`.
- Seventh-order mock theta functions (Ramanujan):
  $$\mathcal{F}_0(q) := \sum_{n=0}^\infty \frac{q^{n^2}}{(q^{n+1}; q)_n}, \qquad \mathcal{F}_1(q) := \sum_{n=1}^\infty \frac{q^{n^2}}{(q^n; q)_n}, \qquad \mathcal{F}_2(q) := \sum_{n=0}^\infty \frac{q^{n^2 + n}}{(q^{n+1}; q)_{n+1}},$$
  and $X^{(7)}(q) := (-\mathcal{F}_0(q),\, -\mathcal{F}_1(q),\, -q\mathcal{F}_2(q))^T$.
- Order-11 mock theta vector (Zagier 2009; Costin–Dunne–Saraeb `(51)–(52)`):
  $$M_{11, j}(\tau) := \frac{1}{\eta(\tau)^3}\sum_{\substack{m > 2|n|/11 \\ n \equiv j \pmod{11}}} \left(\frac{-4}{m}\right)\left(\frac{12}{n}\right)\left(m\operatorname{sgn}(n) - \frac{n}{6}\right) q^{\frac{m^2}{8} - \frac{n^2}{264}},$$
  $$X^{(11)}(q) := \bigl(q^{\frac{25}{264}} M_{11, 5}(\tau),\; q^{\frac{1}{264}} M_{11, 1}(\tau),\; q^{\frac{49}{264}} M_{11, 4}(\tau),\; q^{\frac{169}{264}} M_{11, 2}(\tau),\; q^{\frac{361}{264}} M_{11, 3}(\tau)\bigr)^T.$$

---

## 0. Summary

1. **Uniform weight-$\frac{3}{2}$ theta transformation for every prime $p \ge 5$ (Lemma P406; proved, given `v51` Lemma P1 (i); §1).**
   A 7-line trigonometric evaluation of the character sine sum $\widehat{\chi}_j^{(p)}(m) = \frac{2}{\sqrt{12p}}\sum_{a=1}^{6p-1}\chi_j^{(p)}(a)\sin(\frac{\pi m a}{6p}) = \frac{2}{\sqrt{p}}\left(\frac{12}{m}\right)\sin(\frac{\pi m j}{p})$ together with the exact character factorization $\chi_k^{(p)}(m) = \varepsilon (-1)^k \left(\frac{12}{p}\right)\left(\frac{12}{m}\right)$ ($m \equiv 6\varepsilon k \pmod p$) proves
   $$h^{(p)}(-1/z) = (-i z)^{3/2} M^{(p)} h^{(p)}(z) = -(-i z)^{3/2} \rho_p\, h^{(p)}(z), \qquad \rho_p := -M^{(p)}, \qquad \rho_p^2 = I$$
   for **every** prime $p \ge 5$.
2. **Unique continued-law solution below the real axis for all prime orders $p \ge 5$, resolving `v54` §4 item 3 for orders 7 and 11 (Theorem 333; proved, given Lemma P406 and `v53` Proposition P7; §1).**
   Putting $N^{(p)}(\tau) := \frac{e^{-\pi i/4}}{\sqrt{12p}}\int_0^{i\infty} h^{(p)}(w)(w + \tau)^{-1/2}\,dw$ (ray passing to the right of $-\tau$), `v53` Proposition P7 yields that the continued S-law $G(\tau) = c(\tau)\rho_p G(-1/\tau) + N^{(p)}(\tau)$ on $\operatorname{Im}\tau < 0$ has the **unique** solution
   $$G^{(p)}(\tau) = \Bigl(\Psi_j^{(p)}(Q)\Bigr)_{j=1}^{\ell_p} = \Bigl(Q^{\Delta(p, j)}\,\Phi_j^{(p)}(Q)\Bigr)_{j=1}^{\ell_p} \qquad (Q = e^{-2\pi i\tau} = 1/q).$$
   In particular, for the normalized vectors $V^{(p)}(\tau) = \bigl(q^{-\Delta(p, j)} X_j^{(p)}(q)\bigr)_{j=1}^{\ell_p}$ satisfying $V^{(p)}(\tau) = c(\tau)\rho_p V^{(p)}(-1/\tau) + N^{(p)}(\tau)$ on $\operatorname{Im}\tau > 0$ (verified directly from the raw $q$-series to $\le 1.55 \times 10^{-33}$ for order 7 and $\le 2.70 \times 10^{-33}$ for order 11):
   - **Order 7 ($p = 7$):** $\mathcal{F}_0(q) \mapsto -\Phi_1^{(7)}(Q)$, $\mathcal{F}_1(q) \mapsto -\Phi_2^{(7)}(Q)$, $\mathcal{F}_2(q) \mapsto -Q\,\Phi_3^{(7)}(Q)$.
   - **Order 11 ($p = 11$):** $X_j^{(11)}(q) \mapsto \Phi_j^{(11)}(Q)$ for $1 \le j \le 5$, i.e. $(M_{11, 5}, M_{11, 1}, M_{11, 4}, M_{11, 2}, M_{11, 3})(\tau) \mapsto \bigl(Q^{25/264}\Phi_1^{(11)}(Q),\, Q^{1/264}\Phi_2^{(11)}(Q),\, Q^{49/264}\Phi_3^{(11)}(Q),\, Q^{169/264}\Phi_4^{(11)}(Q),\, Q^{361/264}\Phi_5^{(11)}(Q)\bigr)$.
   - **Order 5 ($p = 5$):** recovers `v53` Theorem 35 (i), $\chi_0 - 2 \mapsto -\frac{3}{2} A(Q)$ and $\chi_1 \mapsto -\frac{3}{2} Q B(Q)$.
3. **Self-contained $q$-reversal Bailey-pair proofs of $\mathcal{F}_0(1/q), \mathcal{F}_1(1/q), \mathcal{F}_2(1/q)$ and exact coincidence with the continued law at order 7 (Lemma P407, Theorem 334, and Corollary 156; proved; §2).** *[Check instance, 27 Dec 2026, after L19: the three 1/q-identities are in print: Hikami, *Mock (false) theta functions as quantum invariants*, Regul. Chaotic Dyn. 10 (2005), arXiv:math-ph/0506073, §5, (5.4)–(5.9), Proposition 9, proved there by the Bailey chain with Slater's pairs A(3), A(2), A(4). The proofs here are an independent route, not a new result.]*
   Replacing $q \mapsto q^{-1}$ in the two mod-$3$ finite $q$-binomial identities $A(N) = q^{N^2}, B(N) = q^{N^2+N}$ of `v286` Lemma P404 (1) and taking two $q$-Pascal steps proves the three seventh-order Bailey-pair identities $C_0(N) = q^N$, $C_1(N) = 1$, $C_2(N) = q^N$ (**Lemma P407**). Inserting them into `v286` Lemma P404 (2) gives complete, self-contained proofs that for all $|q| < 1$ (**Theorem 334**),
   $$\mathcal{F}_0(1/q) = -\Phi_1^{(7)}(q), \qquad \mathcal{F}_1(1/q) = -\Phi_2^{(7)}(q), \qquad \mathcal{F}_2(1/q) = -q\,\Phi_3^{(7)}(q).$$
   Consequently (**Corollary 156**), **order 7 is the first classical mock-theta family where Ramanujan's own defining $q$-series already equal the unique continued-law solution on $|q| > 1$ with factor $1$ in every component** — with zero partial-theta remainder (unlike order-3 $f, \omega$) and zero $2/3$-factor discrepancy or constant shift (unlike order-5 $\chi_0, \chi_1$). *[Check instance, 27 Dec 2026, after L19: "first" holds only among the families this project treats (order 3 with f, ω; order 5 with χ₀, χ₁; order 7). Hikami (2005) gives 1/q-formulas of the same kind for further families, some of them false theta series with no constant (third-order φ, ν; orders 6 and 10); whether those match their continued laws with factor 1 was not checked. The identification of the 1/q-vector with the Eichler integral in the lower half-plane is in Hikami (5.10), (5.12) and §8 as a remark; it follows rigorously from his Proposition 9 with Costin–Dunne–Saraeb Theorem 3.28 (3), and here from Theorems 333, 334.]*

---

## 1. General prime orders $p \ge 5$ via `v53` Proposition P7 (orders 7 and 11)

**Lemma P406 (proved, given `v51` Lemma P1 (i)).** Let $p \ge 5$ be prime and $\ell_p = \frac{p - 1}{2}$.
1. For every integer $m$ with $\gcd(m, 6p) = 1$, let $k \in \{1, \dots, \ell_p\}$ and $\varepsilon \in \{+1, -1\}$ be the unique pair such that $m \equiv 6\varepsilon k \pmod p$. Then
   $$\chi_j^{(p)}(m) = \begin{cases} \varepsilon (-1)^k \left(\frac{12}{p}\right)\left(\frac{12}{m}\right) & (j = k), \\ 0 & (j \ne k), \end{cases}$$
   and $\chi_j^{(p)}(m) = 0$ whenever $\gcd(m, 6p) > 1$.
2. For all $1 \le j \le \ell_p$ and $m \in \mathbb{Z}$, the level-$12p$ sine transform satisfies
   $$\widehat{\chi}_j^{(p)}(m) := \frac{2}{\sqrt{12p}}\sum_{a=1}^{6p-1}\chi_j^{(p)}(a)\sin\!\left(\frac{\pi m a}{6p}\right) = \sum_{k=1}^{\ell_p} M_{jk}^{(p)}\,\chi_k^{(p)}(m).$$
3. On the upper half-plane $\operatorname{Im} z > 0$, the vector $h^{(p)}(z) = (h_1^{(p)}(z), \dots, h_{\ell_p}^{(p)}(z))^T$ satisfies
   $$h^{(p)}(-1/z) = (-i z)^{3/2} M^{(p)} h^{(p)}(z) = -(-i z)^{3/2} \rho_p\, h^{(p)}(z), \qquad \rho_p := -M^{(p)}, \qquad \rho_p^2 = (M^{(p)})^2 = I_{\ell_p}.$$

*Proof.* **(1)** Fix $1 \le k \le \ell_p$. The four residues $a_1 = 6k - p$, $a_2 = 7p - 6k$, $a_3 = 6k + p$, $a_4 = 5p - 6k$ are all coprime to $6p$ (since $p \ge 5$ and $1 \le k < p/2$), and modulo $p$ we have $a_1, a_3 \equiv +6k \pmod p$ while $a_2, a_4 \equiv -6k \pmod p$. Hence $\chi_k^{(p)}(m) = 0$ unless $\gcd(m, 6p) = 1$ and $m \equiv \pm 6k \pmod p$. Since $\chi_k^{(p)}$ and $\varepsilon$ are odd under $m \mapsto -m$ while $\left(\frac{12}{m}\right)$ is even, it suffices to verify the case $\varepsilon = +1$, i.e. $m \equiv 6k \pmod p$ with $\gcd(m, 6) = 1$. Modulo $12p$, there are exactly four such residues, namely
$$a_1 = 6k - p, \qquad a_3 = 6k + p, \qquad -a_2 \equiv 6k + 5p, \qquad -a_4 \equiv 6k + 7p \pmod{12p}.$$
On these four residues, $\chi_k^{(p)}$ takes the values $+1, +1, -1, -1$ respectively. Meanwhile, modulo $12$, $a_1 \equiv 6k - p$, $a_3 \equiv 6k + p$, $-a_2 \equiv 6k + 5p \equiv 6k + p + 6$, and $-a_4 \equiv 6k + 7p \equiv 6k - p + 6$ (since $p$ is odd). Because $\left(\frac{12}{x + 6}\right) = -\left(\frac{12}{x}\right)$ and $\left(\frac{12}{6k \pm p}\right) = (-1)^k \left(\frac{12}{p}\right)$, the product $(-1)^k \left(\frac{12}{p}\right)\left(\frac{12}{m}\right)$ equals $+1, +1, -1, -1$ on the same four residues, proving (1).

**(2)** For any integer $b$ with $6p \nmid b$, oddness and $12p$-periodicity of $\psi_{12p}^{(b)}$ give $\sum_{a=1}^{6p-1}\psi_{12p}^{(b)}(a)\sin(\frac{\pi m a}{6p}) = \sin(\frac{\pi m b}{6p})$. Summing over $b \in \{a_1, a_2, a_3, a_4\}$, pairing $(a_1, a_3) = (6j - p, 6j + p)$ and $(a_2, a_4) = (6p - a_1, 6p - a_3)$, and using $\sin(\pi m - \theta) = (-1)^{m-1}\sin\theta$ yields
$$\sum_{r=1}^4 \sin\!\left(\frac{\pi m a_r}{6p}\right) = \bigl(1 + (-1)^{m-1}\bigr)\cdot 2\sin\!\left(\frac{\pi m j}{p}\right)\cos\!\left(\frac{\pi m}{6}\right) = 2\bigl(1 - (-1)^m\bigr)\cos\!\left(\frac{\pi m}{6}\right)\sin\!\left(\frac{\pi m j}{p}\right).$$
Testing $m \pmod{12}$ directly gives $2(1 - (-1)^m)\cos(\frac{\pi m}{6}) = 2\sqrt{3}\left(\frac{12}{m}\right)$ for every $m \in \mathbb{Z}$. Multiplying by $\frac{2}{\sqrt{12p}} = \frac{1}{\sqrt{3p}}$ cancels $\sqrt{3}$:
$$\widehat{\chi}_j^{(p)}(m) = \frac{2}{\sqrt{p}}\left(\frac{12}{m}\right)\sin\!\left(\frac{\pi m j}{p}\right).$$
If $\gcd(m, 6p) > 1$, both sides of (2) vanish (since either $\left(\frac{12}{m}\right) = 0$ or $p \mid m$). If $\gcd(m, 6p) = 1$, write $m = 6\varepsilon k + p t$ with the unique $k \in \{1, \dots, \ell_p\}$, $\varepsilon \in \{\pm 1\}$, and $t \in \mathbb{Z}$. Since $m$ and $p$ are odd while $6\varepsilon k$ is even, $t$ is odd, so $\sin(\frac{\pi m j}{p}) = \sin(\frac{6\pi\varepsilon j k}{p} + \pi t j) = \varepsilon (-1)^j \sin(\frac{6\pi j k}{p})$. Substituting this and part (1) gives
$$\widehat{\chi}_j^{(p)}(m) = \frac{2}{\sqrt{p}}(-1)^{j+k}\left(\frac{12}{p}\right)\sin\!\left(\frac{6\pi j k}{p}\right)\cdot \varepsilon(-1)^k\left(\frac{12}{p}\right)\left(\frac{12}{m}\right) = M_{jk}^{(p)}\,\chi_k^{(p)}(m) = \sum_{r=1}^{\ell_p} M_{jr}^{(p)}\,\chi_r^{(p)}(m).$$

**(3)** By `v51` Lemma P1 (i) at modulus $M = 12p$ (as stated in `v54` §1), $h_j^{(p)}(-1/z) = (-i z)^{3/2} F_{\widehat{\chi}_j^{(p)}}(z)$, so part (2) gives $h^{(p)}(-1/z) = (-i z)^{3/2} M^{(p)} h^{(p)}(z) = -(-i z)^{3/2}\rho_p h^{(p)}(z)$. Applying this relation twice yields $h^{(p)}(z) = (-i(-1/z))^{3/2}(-i z)^{3/2} (M^{(p)})^2 h^{(p)}(z) = (M^{(p)})^2 h^{(p)}(z)$ for all $\operatorname{Im} z > 0$. By part (1), the components $h_1^{(p)}, \dots, h_{\ell_p}^{(p)}$ have pairwise disjoint Fourier supports (modulo $p$) and are non-zero, hence linearly independent; therefore $(M^{(p)})^2 = \rho_p^2 = I_{\ell_p}$. $\square$

---

**Theorem 333 (proved, given Lemma P406 and `v53` Proposition P7).** Let $p \ge 5$ be prime, $\rho_p := -M^{(p)}$, $k_p := \frac{e^{-\pi i/4}}{\sqrt{12p}}$, and for $\tau \in \mathbb{C} \setminus (-\infty, 0]$ define
$$N^{(p)}(\tau) := k_p \int_0^{i\infty} h^{(p)}(w)(w + \tau)^{-1/2}\,dw$$
(along a ray in the upper half-plane passing to the right of $-\tau$, with principal root).
1. *(Unique solution below the real axis for every prime $p \ge 5$.)* On the lower half-plane $\operatorname{Im}\tau < 0$, the continued S-law
   $$G(\tau) = c(\tau)\,\rho_p\, G(-1/\tau) + N^{(p)}(\tau)$$
   has a **unique** solution, given explicitly by the unary false theta vector
   $$G^{(p)}(\tau) = \Bigl(\Psi_j^{(p)}(Q)\Bigr)_{j=1}^{\ell_p} = \Bigl(Q^{\Delta(p, j)}\,\Phi_j^{(p)}(Q)\Bigr)_{j=1}^{\ell_p}, \qquad Q = e^{-2\pi i\tau} = 1/q.$$
2. *(Specializations to orders 7 and 11, resolving `v54` §4 item 3.)* Given the upper-half-plane S-law $V^{(p)}(\tau) = c(\tau)\rho_p V^{(p)}(-1/\tau) + N^{(p)}(\tau)$ for $V^{(p)}(\tau) = \bigl(q^{-\Delta(p, j)} X_j^{(p)}(q)\bigr)_{j=1}^{\ell_p}$ (classical for $p = 7$, Gordon–McIntosh / Zwegers / Costin–Dunne–Saraeb `(47)`, `(50)`; Zagier 2009 / Costin–Dunne–Saraeb Proposition 2.18 for $p = 11$; verified directly from the raw $q$-series to $\le 2.7 \times 10^{-33}$ in §3):
   - **Order 7 ($p = 7$):** $V^{(7)}(\tau) = \bigl(-q^{-\frac{1}{168}}\mathcal{F}_0(q),\; -q^{-\frac{25}{168}}\mathcal{F}_1(q),\; -q^{-\frac{121}{168}}\cdot q\mathcal{F}_2(q)\bigr)^T$ continues uniquely below the real axis to $G^{(7)}(\tau) = \bigl(Q^{\frac{1}{168}}\Phi_1^{(7)}(Q),\; Q^{\frac{25}{168}}\Phi_2^{(7)}(Q),\; Q^{\frac{121}{168}}\Phi_3^{(7)}(Q)\bigr)^T$, i.e., in the mock theta functions themselves:
     $$\mathcal{F}_0(q) \longmapsto -\Phi_1^{(7)}(Q), \qquad \mathcal{F}_1(q) \longmapsto -\Phi_2^{(7)}(Q), \qquad \mathcal{F}_2(q) \longmapsto -Q\,\Phi_3^{(7)}(Q).$$
   - **Order 11 ($p = 11$):** $V^{(11)}(\tau) = \bigl(M_{11, 5}(\tau),\; M_{11, 1}(\tau),\; M_{11, 4}(\tau),\; M_{11, 2}(\tau),\; M_{11, 3}(\tau)\bigr)^T$ continues uniquely below the real axis to
     $$G^{(11)}(\tau) = \Bigl(Q^{\frac{25}{264}}\Phi_1^{(11)}(Q),\; Q^{\frac{1}{264}}\Phi_2^{(11)}(Q),\; Q^{\frac{49}{264}}\Phi_3^{(11)}(Q),\; Q^{\frac{169}{264}}\Phi_4^{(11)}(Q),\; Q^{\frac{361}{264}}\Phi_5^{(11)}(Q)\Bigr)^T,$$
     i.e., $X_j^{(11)}(q) \mapsto \Phi_j^{(11)}(Q)$ for $1 \le j \le 5$.
   - **Order 5 ($p = 5$):** recovers `v53` Theorem 35 (i) ($X^{(5)}(q) = (-\frac{2}{3}(\chi_0 - 2),\, -\frac{2}{3} q\chi_1)^T \mapsto (A(Q),\, B(Q))^T$, hence $\chi_0 - 2 \mapsto -\frac{3}{2} A(Q)$ and $\chi_1 \mapsto -\frac{3}{2} Q B(Q)$).

*Proof.* **(1)** By Lemma P406 (3), $(h^{(p)}, \rho_p)$ satisfies hypotheses (a) and (b) of `v53` Proposition P7 (exponential decay at $i\infty$ holds with $\delta = \frac{\pi}{12p} > 0$). Hence on $\operatorname{Im}\tau < 0$, the unique solution of $G(\tau) = c(\tau)\rho_p G(-1/\tau) + N^{(p)}(\tau)$ is the Eichler integral
$$G^{(p)}(\tau) = k_p \int_{-\tau}^{-\tau + i\infty} h^{(p)}(w)(w + \tau)^{-1/2}\,dw.$$
Substituting $w = -\tau + i y$ ($y > 0$) and integrating term by term (justified by dominated convergence since $\operatorname{Im}(-\tau) > 0$) gives
$$\int_{-\tau}^{-\tau + i\infty} e^{\frac{\pi i n^2 w}{12p}}(w + \tau)^{-1/2}\,dw = e^{-\frac{\pi i n^2 \tau}{12p}} e^{\pi i/4}\int_0^\infty e^{-\frac{\pi n^2 y}{12p}} y^{-1/2}\,dy = e^{-\frac{\pi i n^2 \tau}{12p}}\frac{e^{\pi i/4}\sqrt{12p}}{n}.$$
Multiplying by $k_p \cdot n\,\chi_j^{(p)}(n)$ and summing over $n \ge 1$ yields $G_j^{(p)}(\tau) = \sum_{n=1}^\infty \chi_j^{(p)}(n)\, e^{-\frac{\pi i n^2 \tau}{12p}} = \Psi_j^{(p)}(Q) = Q^{\Delta(p, j)}\Phi_j^{(p)}(Q)$.

**(2)** Immediate from (1) by factoring out $q^{-\Delta(p, j)} = Q^{\Delta(p, j)}$ on both sides: $X_j^{(p)}(q) \mapsto \Phi_j^{(p)}(Q)$ for every $1 \le j \le \ell_p$. For $p = 7$, $X^{(7)}(q) = (-\mathcal{F}_0(q), -\mathcal{F}_1(q), -q\mathcal{F}_2(q))^T$ yields $\mathcal{F}_0 \mapsto -\Phi_1^{(7)}(Q)$, $\mathcal{F}_1 \mapsto -\Phi_2^{(7)}(Q)$, and $q\mathcal{F}_2 \mapsto -\Phi_3^{(7)}(Q) \iff \mathcal{F}_2 \mapsto -Q\Phi_3^{(7)}(Q)$. For $p = 11$, $V^{(11)}(\tau) = (M_{11, 5}, M_{11, 1}, M_{11, 4}, M_{11, 2}, M_{11, 3})^T$ directly by definition `(52)`. $\square$

*Remark (comparison with Costin–Dunne–Saraeb Theorem 3.28).* Costin–Dunne–Saraeb Theorem 3.28 (2)–(4) writes $(\Phi_1^{(5)}, Q\Phi_2^{(5)})$, $(\Phi_1^{(7)}, Q\Phi_2^{(7)}, Q\Phi_3^{(7)})$, and $(\Phi_1^{(11)}, \Phi_2^{(11)}, Q\Phi_3^{(11)}, Q\Phi_4^{(11)}, Q^2\Phi_5^{(11)})$ (at argument $Q^{-1}$, their $Q$ being our $q$); as noted at the top of `docs/addendum-v53.md` for order 5, those integer powers of $Q$ reflect the trivial normalization shift of `ord_0 X^{(p)}` (their Remark 2.14 and Note 3.27). In the exact weight-$\frac{1}{2}$ vector $V^{(p)}(\tau) = (q^{-\Delta(p, j)} X_j^{(p)}(q))_{j=1}^{\ell_p}$ with $\Delta(p, j) = \frac{(6j - p)^2}{24p}$, there are no extra shifts: $V_j^{(p)}(\tau) \mapsto Q^{\Delta(p, j)}\Phi_j^{(p)}(Q)$ uniformly for every prime $p \ge 5$.

---

## 2. Self-contained $q$-reversal Bailey-pair proofs of $\mathcal{F}_0(1/q), \mathcal{F}_1(1/q), \mathcal{F}_2(1/q)$

**Lemma P407 (proved, given `v286` Lemma P404 (1)).** For every integer $N \ge 0$, define
$$D(N) := \sum_{k \in \mathbb{Z}} \left(q^{6k^2 + k}\begin{bmatrix} 2N \\ N + 3k \end{bmatrix}_q - q^{6k^2 + 5k + 1}\begin{bmatrix} 2N \\ N + 3k + 1 \end{bmatrix}_q\right),$$
$$C_0(N) := \sum_{k \in \mathbb{Z}} \left(q^{6k^2 - 2k}\begin{bmatrix} 2N \\ N + 3k \end{bmatrix}_q - q^{6k^2 + 2k}\begin{bmatrix} 2N \\ N + 3k + 1 \end{bmatrix}_q\right),$$
$$C_1(N) := \sum_{k \in \mathbb{Z}} \left(q^{6k^2 + k}\begin{bmatrix} 2N + 1 \\ N + 3k + 1 \end{bmatrix}_q - q^{6k^2 + 5k + 1}\begin{bmatrix} 2N + 1 \\ N + 3k + 2 \end{bmatrix}_q\right),$$
$$C_2(N) := \sum_{k \in \mathbb{Z}} q^{6k^2 + 4k}\left(\begin{bmatrix} 2N + 1 \\ N + 3k + 1 \end{bmatrix}_q - \begin{bmatrix} 2N + 1 \\ N + 3k + 2 \end{bmatrix}_q\right).$$
Then for all $N \ge 0$:
$$D(N) = 1, \qquad C_1(N) = 1, \qquad C_2(N) = q^N, \qquad C_0(N) = q^N.$$

*Proof.* Recall the elementary $q$-reversal law $\binom{M}{r}_{q^{-1}} = q^{-r(M - r)}\binom{M}{r}_q$.
1. **($D(N) = 1$):** Replace $q$ by $q^{-1}$ in $A(N) = q^{N^2}$ (`v286` Lemma P404 (1)) and multiply by $q^{N^2}$. Since $(N + 3k)(N - 3k) = N^2 - 9k^2$ and $(N + 3k + 1)(N - 3k - 1) = N^2 - 9k^2 - 6k - 1$, the exponents become $-(3k^2 - k) + 9k^2 = 6k^2 + k$ and $-(3k^2 + k) + 9k^2 + 6k + 1 = 6k^2 + 5k + 1$, giving $D(N) = q^{N^2} A(N; q^{-1}) = 1$.
2. **($C_1(N) = 1$):** Replace $q$ by $q^{-1}$ in $B(N) = q^{N^2 + N}$ (`v286` Lemma P404 (1)) and multiply by $q^{N^2 + N}$. Since $(N + 3k + 1)(N - 3k) = N^2 + N - 9k^2 - 3k$ and $(N + 3k + 2)(N - 3k - 1) = N^2 + N - 9k^2 - 9k - 2$, we get
   $$1 = q^{N^2 + N} B(N; q^{-1}) = \sum_{k \in \mathbb{Z}} \left(q^{6k^2 + k}\begin{bmatrix} 2N + 1 \\ N + 3k + 1 \end{bmatrix}_q - q^{6k^2 + 7k + 2}\begin{bmatrix} 2N + 1 \\ N + 3k + 2 \end{bmatrix}_q\right).$$
   In the second sum, use $\binom{2N+1}{N + 3k + 2}_q = \binom{2N+1}{N - 3k - 1}_q$ and substitute $k = -m - 1$: then $N - 3k - 1 = N + 3m + 2$ and $6k^2 + 7k + 2 = 6m^2 + 5m + 1$, giving $C_1(N) = 1$.
3. **($C_2(N) = q^N D(N) = q^N$):** Apply $\binom{2N+1}{N+3k+1}_q = q^{N - 3k}\binom{2N}{N + 3k}_q + \binom{2N}{N + 3k + 1}_q$ and $\binom{2N+1}{N+3k+2}_q = \binom{2N}{N + 3k + 1}_q + q^{N + 3k + 2}\binom{2N}{N + 3k + 2}_q$ to $C_2(N)$. The $\binom{2N}{N + 3k + 1}_q$ terms cancel identically, leaving
   $$C_2(N) = q^N \sum_{k \in \mathbb{Z}} \left(q^{6k^2 + k}\begin{bmatrix} 2N \\ N + 3k \end{bmatrix}_q - q^{6k^2 + 7k + 2}\begin{bmatrix} 2N \\ N + 3k + 2 \end{bmatrix}_q\right).$$
   In the second sum, use $\binom{2N}{N + 3k + 2}_q = \binom{2N}{N - 3k - 2}_q$ and substitute $k = -m - 1$: then $N - 3k - 2 = N + 3m + 1$ and $6k^2 + 7k + 2 = 6m^2 + 5m + 1$, giving $C_2(N) = q^N D(N) = q^N$.
4. **($C_0(N) = q^N$):** Clearly $C_0(0) = 1 = q^0$. For $N \ge 1$, use $\binom{2N}{N + 3k + 1}_q = \binom{2N}{N - 3k - 1}_q$ and $k = -m$ in the second sum of $C_0(N)$:
   $$C_0(N) = \sum_{k \in \mathbb{Z}} q^{6k^2 - 2k}\left(\begin{bmatrix} 2N \\ N + 3k \end{bmatrix}_q - \begin{bmatrix} 2N \\ N + 3k - 1 \end{bmatrix}_q\right).$$
   Apply $\binom{2N}{N + 3k}_q = q^{N + 3k}\binom{2N - 1}{N + 3k}_q + \binom{2N - 1}{N + 3k - 1}_q$ and $\binom{2N}{N + 3k - 1}_q = q^{N + 1 - 3k}\binom{2N - 1}{N + 3k - 2}_q + \binom{2N - 1}{N + 3k - 1}_q$. The $\binom{2N - 1}{N + 3k - 1}_q$ terms cancel identically, leaving (with $M := N - 1$, $2N - 1 = 2M + 1$)
   $$C_0(N) = q^N \sum_{k \in \mathbb{Z}} \left(q^{6k^2 + k}\begin{bmatrix} 2M + 1 \\ M + 3k + 1 \end{bmatrix}_q - q^{6k^2 - 5k + 1}\begin{bmatrix} 2M + 1 \\ M + 3k - 1 \end{bmatrix}_q\right).$$
   In the second sum, use $\binom{2M+1}{M + 3k - 1}_q = \binom{2M+1}{M - 3k + 2}_q$ and substitute $k = -m$: then $M - 3k + 2 = M + 3m + 2$ and $6k^2 - 5k + 1 = 6m^2 + 5m + 1$, giving $C_0(N) = q^N C_1(N - 1) = q^N$. $\square$

---

**Theorem 334 (proved, given Lemma P407 and `v286` Lemma P404 (2)).** For all $|q| < 1$: *[Check instance, 27 Dec 2026, after L19: this is Hikami (2005), Proposition 9 (with his 𝓕₂*(q) = q⁻¹𝓕₂(1/q)); the proof below is independent of his.]*
$$\mathcal{F}_0(1/q) = -\Phi_1^{(7)}(q), \qquad \mathcal{F}_1(1/q) = -\Phi_2^{(7)}(q), \qquad \mathcal{F}_2(1/q) = -q\,\Phi_3^{(7)}(q).$$

*Proof.* **($\mathcal{F}_0$)** Using $(q^{-n-1}; q^{-1})_n = (-1)^n q^{-n^2 - \binom{n+1}{2}} (q^{n+1}; q)_n$ gives
$$\mathcal{F}_0(1/q) = \sum_{n=0}^\infty \frac{q^{-n^2}}{(q^{-n-1}; q^{-1})_n} = \sum_{n=0}^\infty (-1)^n q^{\binom{n+1}{2}} \frac{(q; q)_n}{(q; q)_{2n}} = \sum_{n=0}^\infty (-1)^n q^{\binom{n}{2}} (q; q)_n \cdot \frac{q^n}{(q; q)_{2n}}.$$
Dividing $C_0(N) = q^N$ (Lemma P407) by $(q; q)_{2N}$ and grouping pairs $\{N - r, N + r\}$ yields a Bailey pair relative to $a = 1$ with $\beta_N = \frac{q^N}{(q; q)_{2N}}$ and
$$\alpha_0^{(0)} = 1, \qquad \alpha_{3j}^{(0)} = q^{6j^2 - 2j} + q^{6j^2 + 2j} \;\; (j \ge 1), \qquad \alpha_{3j+1}^{(0)} = -q^{6j^2 + 2j} \;\; (j \ge 0), \qquad \alpha_{3j-1}^{(0)} = -q^{6j^2 - 2j} \;\; (j \ge 1).$$
Applying `v286` Lemma P404 (2) ($a = 1$) gives $\mathcal{F}_0(1/q) = \sum_{r=1}^\infty (-1)^r q^{\binom{r}{2}}(1 - q^r)\alpha_r^{(0)}$. Splitting $1 - q^r$ across $r = 3j, 3j + 1, 3j - 1$, two pairs cancel identically via $\binom{r-1}{2} + (r - 1) = \binom{r}{2}$: for every $j \ge 1$, the $+1$ part of $q^{6j^2 - 2j}$ at $r = 3j$ cancels the $-q^r$ part at $r = 3j - 1$, and the $-q^r$ part of $q^{6j^2 + 2j}$ at $r = 3j$ cancels the $+1$ part at $r = 3j + 1$. The surviving terms are $r = 1$ ($j = 0$, $+1$ part: $+1 = -\chi_1^{(7)}(1)\, q^0$) together with four infinite families:
$$\begin{aligned}
r &= 3j + 1 \; (j \ge 0, \text{ term } -q^r): & -(-1)^j q^{\binom{3j+2}{2} + 6j^2 + 2j} &= -(-1)^j q^{\frac{(42j+13)^2 - 1}{168}} = -\chi_1^{(7)}(42j + 13)\, q^{\frac{(42j+13)^2 - 1}{168}}, \\
r &= 3j - 1 \; (j \ge 1, \text{ term } +1): & +(-1)^j q^{\binom{3j-1}{2} + 6j^2 - 2j} &= +(-1)^j q^{\frac{(42j-13)^2 - 1}{168}} = -\chi_1^{(7)}(42j - 13)\, q^{\frac{(42j-13)^2 - 1}{168}}, \\
r &= 3j \; (j \ge 1, \text{ term } +1 \text{ of } q^{6j^2+2j}): & +(-1)^j q^{\binom{3j}{2} + 6j^2 + 2j} &= +(-1)^j q^{\frac{(42j+1)^2 - 1}{168}} = -\chi_1^{(7)}(42j + 1)\, q^{\frac{(42j+1)^2 - 1}{168}}, \\
r &= 3j \; (j \ge 1, \text{ term } -q^r \text{ of } q^{6j^2-2j}): & -(-1)^j q^{\binom{3j+1}{2} + 6j^2 - 2j} &= -(-1)^j q^{\frac{(42j-1)^2 - 1}{168}} = -\chi_1^{(7)}(42j - 1)\, q^{\frac{(42j-1)^2 - 1}{168}}.
\end{aligned}$$
Including $r = 1$ (the $j = 0$ term of the third family, since $\chi_1^{(7)}(1) = -1$), these cover every $m \ge 1$ with $\chi_1^{(7)}(m) \ne 0$ exactly once with sign $-\chi_1^{(7)}(m)$, proving $\mathcal{F}_0(1/q) = -\Phi_1^{(7)}(q)$.

**($\mathcal{F}_1$)** Using $(q^{-n}; q^{-1})_n = (-1)^n q^{-n^2 - \binom{n}{2}} (q^n; q)_n$ and shifting $n = m + 1$ ($m \ge 0$) gives
$$\mathcal{F}_1(1/q) = \sum_{n=1}^\infty \frac{(-1)^n q^{\binom{n}{2}}}{(q^n; q)_n} = -\sum_{m=0}^\infty (-1)^m q^{\binom{m+1}{2}} (q; q)_m \cdot \frac{1}{(q; q)_{2m+1}}.$$
Multiplying $C_1(N)/(q; q)_{2N+1} = 1/(q; q)_{2N+1}$ (Lemma P407) by $1 - q$ and grouping $\{N - r, N + r + 1\}$ yields a Bailey pair relative to $a = q$ with $\beta_N = \frac{1 - q}{(q; q)_{2N+1}}$ and (for $m \ge 0$)
$$\alpha_{3m}^{(1)} = q^{6m^2 + m}, \qquad \alpha_{3m+1}^{(1)} = -q^{6m^2 + 5m + 1} - q^{6m^2 + 7m + 2}, \qquad \alpha_{3m+2}^{(1)} = q^{6m^2 + 11m + 5}.$$
Applying `v286` Lemma P404 (2) ($a = q$) cancels $1 - q$, giving $\mathcal{F}_1(1/q) = -\sum_{r=0}^\infty (-1)^r q^{\binom{r+1}{2}}\alpha_r^{(1)}$. The four families are (for $m \ge 0$):
$$\begin{aligned}
r &= 3m: & (-1)^m q^{\binom{3m+1}{2} + 6m^2 + m} &= \chi_2^{(7)}(42m + 5)\, q^{\frac{(42m+5)^2 - 25}{168}}, \\
r &= 3m + 1 \; (\text{first term}): & (-1)^m q^{\binom{3m+2}{2} + 6m^2 + 5m + 1} &= \chi_2^{(7)}(42m + 19)\, q^{\frac{(42m+19)^2 - 25}{168}}, \\
r &= 3m + 1 \; (\text{second term}): & (-1)^m q^{\binom{3m+2}{2} + 6m^2 + 7m + 2} &= \chi_2^{(7)}(42m + 23)\, q^{\frac{(42m+23)^2 - 25}{168}}, \\
r &= 3m + 2: & (-1)^m q^{\binom{3m+3}{2} + 6m^2 + 11m + 5} &= \chi_2^{(7)}(42m + 37)\, q^{\frac{(42m+37)^2 - 25}{168}},
\end{aligned}$$
covering every $m \ge 1$ with $\chi_2^{(7)}(m) \ne 0$ exactly once, so $\mathcal{F}_1(1/q) = -\Phi_2^{(7)}(q)$.

**($\mathcal{F}_2$)** Using $(q^{-n-1}; q^{-1})_{n+1} = (-1)^{n+1} q^{-n(n+1) - \binom{n+2}{2}} (q^{n+1}; q)_{n+1}$ gives
$$\mathcal{F}_2(1/q) = \sum_{n=0}^\infty \frac{q^{-n^2 - n}}{(q^{-n-1}; q^{-1})_{n+1}} = -q\sum_{n=0}^\infty (-1)^n q^{\binom{n+1}{2}} (q; q)_n \cdot \frac{q^n}{(q; q)_{2n+1}}.$$
Multiplying $C_2(N)/(q; q)_{2N+1} = q^N/(q; q)_{2N+1}$ (Lemma P407) by $1 - q$ and grouping $\{N - r, N + r + 1\}$ yields a Bailey pair relative to $a = q$ with $\beta_N = \frac{(1 - q)q^N}{(q; q)_{2N+1}}$ and (for $m \ge 0$)
$$\alpha_{3m}^{(2)} = q^{6m^2 + 4m}, \qquad \alpha_{3m+1}^{(2)} = -q^{6m^2 + 4m} - q^{6m^2 + 8m + 2}, \qquad \alpha_{3m+2}^{(2)} = q^{6m^2 + 8m + 2}.$$
Applying `v286` Lemma P404 (2) ($a = q$) gives $\mathcal{F}_2(1/q) = -q\sum_{r=0}^\infty (-1)^r q^{\binom{r+1}{2}}\alpha_r^{(2)}$. The four families are (for $m \ge 0$):
$$\begin{aligned}
r &= 3m: & (-1)^m q^{\binom{3m+1}{2} + 6m^2 + 4m} &= \chi_3^{(7)}(42m + 11)\, q^{\frac{(42m+11)^2 - 121}{168}}, \\
r &= 3m + 1 \; (\text{first term}): & (-1)^m q^{\binom{3m+2}{2} + 6m^2 + 4m} &= \chi_3^{(7)}(42m + 17)\, q^{\frac{(42m+17)^2 - 121}{168}}, \\
r &= 3m + 1 \; (\text{second term}): & (-1)^m q^{\binom{3m+2}{2} + 6m^2 + 8m + 2} &= \chi_3^{(7)}(42m + 25)\, q^{\frac{(42m+25)^2 - 121}{168}}, \\
r &= 3m + 2: & (-1)^m q^{\binom{3m+3}{2} + 6m^2 + 8m + 2} &= \chi_3^{(7)}(42m + 31)\, q^{\frac{(42m+31)^2 - 121}{168}},
\end{aligned}$$
covering every $m \ge 1$ with $\chi_3^{(7)}(m) \ne 0$ exactly once, so $\mathcal{F}_2(1/q) = -q\,\Phi_3^{(7)}(q)$. $\square$

---

**Corollary 156 (proved, given Theorems 333 and 334).** For $\operatorname{Im}\tau < 0$ ($|q| > 1$, $Q = 1/q$), Ramanujan's defining $q$-series for $\mathcal{F}_0(q), \mathcal{F}_1(q), \mathcal{F}_2(q)$ converge absolutely and satisfy *[Check instance, 27 Dec 2026, after L19: Hikami (2005), (5.10), (5.12) and §8, already relates the 1/q-vector to the Eichler integral in the lower half-plane, without the normalisation comparison; see the note in §0 item 3.]*
$$\bigl(-q^{-\frac{1}{168}}\mathcal{F}_0(q),\; -q^{-\frac{25}{168}}\mathcal{F}_1(q),\; -q^{-\frac{121}{168}}\cdot q\mathcal{F}_2(q)\bigr)^T = G^{(7)}(\tau),$$
the unique continued-law solution of Theorem 333 (2) below the real axis.

*Proof.* Combine Theorem 333 (2) with Theorem 334 at $q \mapsto 1/Q$. $\square$

*Comparison across orders 3, 5, 7, 11:*

| Order | Defining $q$-series on $|q| > 1$ ($Q = 1/q$) | Continued S-law (`v53` Prop. P7) | Match? |
|---|---|---|---|
| 3 ($f, \omega$) | $2\psi(Q) - S(Q)$ and $-Q W(Q) + S_\omega(Q)$ (`v54`, `v286`) | $2\psi(Q)$ and $-Q W(Q)$ (`v54` Thm. 36) | Needs alternate series $f^\star, \omega^\star$ (`v54`, `v286` Thm. 331) |
| 5 ($\chi_0, \chi_1$) | $2 - A(Q)$ and $-Q B(Q)$ (`v54`, `v286` Thm. 330) | $2 - \frac{3}{2} A(Q)$ and $-\frac{3}{2} Q B(Q)$ (`v53` Thm. 35) | Factor $2/3$; needs $\chi_0^\star, \chi_1^\star$ (`v286` Thm. 332) |
| 7 ($\mathcal{F}_0, \mathcal{F}_1, \mathcal{F}_2$) | $-\Phi_1^{(7)}(Q),\; -\Phi_2^{(7)}(Q),\; -Q\Phi_3^{(7)}(Q)$ (Thm. 334) | $-\Phi_1^{(7)}(Q),\; -\Phi_2^{(7)}(Q),\; -Q\Phi_3^{(7)}(Q)$ (Thm. 333) | **Exact match, factor 1 in all 3 components** (Cor. 156) |
| 11 ($X^{(11)}$ / Zagier $M_{11}$) | Indefinite theta series (`(51)`), no known convergent $q$-series on $|q| > 1$ | $\Phi_1^{(11)}(Q), \dots, \Phi_5^{(11)}(Q)$ (Thm. 333) | Continued law only |

---

## 3. Verification (`psi_star/v287/verify_orders7_11.py`, `psi_star/v287/run_log.txt`)

All 4 check groups pass in `71.83 s` (`python -u psi_star/v287/verify_orders7_11.py`):

| Check | Scope | Result |
|---|---|---|
| 1 | Lemma P406: exact character identity ($p \in \{5, 7, 11, 13, 17, 19\}$, all $1 \le m < 12p$); $(M^{(p)})^2 = I$ & sine-sum identity ($p \le 17$); direct theta law $h^{(p)}(-1/z) = (-iz)^{3/2} M^{(p)} h^{(p)}(z)$ at two $z \in \mathbb{H}$ ($p \in \{5, 7, 11, 13\}$) | Exact; err $\le 5.88 \times 10^{-35}$ (matrix/sine), $\le 2.14 \times 10^{-35}$ (theta) |
| 2 | Theorem 333: Order 7 S-law above axis (3 $\tau \in \mathbb{H}$) & `v53` Prop. P7 below axis (3 $\tau$ with $\operatorname{Im}\tau < 0$, incl. $\operatorname{Re}\tau < 0$); Order 11 Zagier $M_{11}$ vs CDS Table 1, S-law above axis (3 $\tau$), & Prop. P7 below axis (3 $\tau$) | Order 7: $\le 1.55 \times 10^{-33}$ (above), $\le 3.86 \times 10^{-33}$ (below); Order 11: Table 1 exact, $\le 2.70 \times 10^{-33}$ (above), $\le 1.74 \times 10^{-32}$ (below) |
| 3 | Lemma P407: exact symbolic proof in $\mathbb{Z}[q]$ of $D(N) = 1$, $C_1(N) = 1$, $C_2(N) = q^N$, $C_0(N) = q^N$ for $N = 0 \dots 10$ | Exact (`0` diff) |
| 4 | Theorem 334 & Corollary 156: exact integer power series to $q^{150}$ for $\mathcal{F}_0(1/q) = -\Phi_1^{(7)}(q)$, $\mathcal{F}_1(1/q) = -\Phi_2^{(7)}(q)$, $\mathcal{F}_2(1/q) = -q\Phi_3^{(7)}(q)$ & Bailey $r$-sums; direct complex evaluation of Ramanujan's defining series on $|q| > 1$ ($\tau = 0.25 - 0.65i, -0.3 - 0.75i$) against $G^{(7)}(\tau)$ | Exact to $q^{150}$; direct complex err $\le 3.46 \times 10^{-36}$ |

---

## 4. Status of `v54` §4 and `v38` §7

- **`v54` §4 item 3 / `v38` §7 item 5** (orders 7 and 11 outside the unit disc): **resolved** (Lemma P406, Theorems 333–334, Lemma P407, Corollary 156). Together with `docs/addendum-v286.md`, items 1–4 of `docs/addendum-v54.md` §4 are now completely closed.
- **Note on literature:** The uniqueness of the crossing to $\Phi^{(7)}, \Phi^{(11)}$ is Theorem 3.28 of Costin–Dunne–Saraeb (`arXiv:2609.40276`); here it is proved uniformly for all primes $p \ge 5$ inside the project's `v53` Proposition P7 framework via the 7-line sine-sum proof of Lemma P406, and complemented at order 7 by the self-contained $q$-reversal Bailey-pair proofs of $\mathcal{F}_0(1/q), \mathcal{F}_1(1/q), \mathcal{F}_2(1/q)$ (Lemma P407, Theorem 334, Corollary 156).
