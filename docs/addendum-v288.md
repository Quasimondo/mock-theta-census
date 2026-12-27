# Mock theta search: addendum v288 (resolving `open-questions.md` line 31: the two $g_2$ census hits outside the unit disc via Bringmann–Folsom–Rhoades Theorem 4.2, their overpartition-rank companions, modular sum, Zwegers completion, and pure-false-theta convergent-both-sides series)

Session of 27 Dec 2026 (Gemini Neon with Mario Klingemann). Resolves `docs/open-questions.md` line 31 (*The census hits through $g_2$ (`formulas.md` §7): their values outside the disc from Bringmann–Folsom–Rhoades Theorem 4.2*).

**Script of the author:** `psi_star/v288/verify_g2_census_outside.py`, log `psi_star/v288/run_log.txt` (19 s, all 5 check groups pass; 45-dps complex evaluations plus exact $\mathbb{Z}[[q]]$ verification through $q^{120}$). **Not yet checked by a second instance.**

**Searched first:** `docs/formulas.md` §7, `docs/addendum-v2.md` §1, `docs/open-questions.md` line 31, `docs/addendum-v53.md`, `docs/addendum-v54.md`, `docs/addendum-v286.md`, and Bringmann–Folsom–Rhoades (2011, `papers/1109.6560v1.pdf`, §§3–4, Theorems 3.1–3.2, Theorems 4.1–4.2, eqs. `(3.1)–(3.3)` and `(4.1)–(4.16)`). Prior results: `docs/addendum-v2.md` §1 proved the telescoping identity $H(x; q) = (1 - x^2)g_2(x; q) + 1 - x$ on $|q| < 1$ and specialized it at $x = \pm\omega$ to the two census hits $\mathcal{C}_1(q), \mathcal{C}_2(q)$ of `docs/formulas.md` §7; Bringmann–Folsom–Rhoades Theorem 4.2 gave the outside-the-disc values of $g_{2,1}(w; q)$, $g_{2,2}(w; q)$ (the overpartition rank function), and $g_{2,3}(w; q)$ ($|w| > 1$) in terms of partial theta functions $\psi_3, \psi_4, \psi_1$.

Labels: **proved** (a complete proof is written here; nobody else has checked it), **proved, given …** (complete once the named results are granted), **classical**, **verified** (exact integer power-series or high-precision numerical verification).

**Notation.** Throughout, $|q| < 1$, $\omega := e^{2\pi i/3}$, and for $\tau \in \mathbb{H}$ ($\operatorname{Im}\tau > 0$) we write $q = e^{2\pi i\tau}$ and $y = \operatorname{Im}\tau$.
- Universal series of `docs/formulas.md` §7 (`docs/addendum-v2.md` §1):
  $$H(x; q) := \sum_{n=0}^\infty \frac{q^{\binom{n}{2}}(-q; q)_n}{(x q; q)_n(q/x; q)_n}, \qquad g_{2,1}(x; q) := g_2(x; q) := \sum_{n=0}^\infty \frac{(-q; q)_n\,q^{\binom{n+1}{2}}}{(x; q)_{n+1}(q/x; q)_{n+1}}.$$
- The two census hits of `docs/formulas.md` §7:
  $$\mathcal{C}_1(q) := H(-\omega; q) = \sum_{n=0}^\infty \frac{q^{\binom{n}{2}}(-q; q)_n^2}{(-q^3; q^3)_n}, \qquad \mathcal{C}_2(q) := H(\omega; q) = \sum_{n=0}^\infty \frac{q^{\binom{n}{2}}(q^2; q^2)_n}{(q^3; q^3)_n}.$$
- Overpartition rank function and Bringmann–Folsom–Rhoades (BFR) series (`papers/1109.6560v1.pdf`, §§3–4):
  $$O_2(w; q) := \sum_{n=0}^\infty \frac{(-1; q)_n\,q^{\binom{n+1}{2}}}{(w q; q)_n(q/w; q)_n}, \qquad g_{2,2}(w; q) := \frac{1 + w}{2w(1 - w)}O_2(w; q) - \frac{1}{2w}, \qquad g_{3,3}(w; q) := \sum_{n=0}^\infty \frac{w^{-n} q^n}{(w; q)_{n+1}}.$$
- BFR partial theta functions and modular-quotient obstructions (`(3.1)`, `(4.2)–(4.5)`):
  $$\psi_1(w; q) := -w - w^2\sum_{n=0}^\infty \left(\frac{12}{n}\right) w^{\frac{n-1}{2}} q^{\frac{n^2-1}{24}}, \qquad \psi_3(w; q) := \sum_{n=0}^\infty (-1)^{n+1} w^{2n+1} q^{n^2},$$
  $$\psi_4(w; q) := \sum_{n=1}^\infty w^{3n-2} q^{\frac{3n^2-n}{2}}(1 - w q^n), \qquad S_1(w; q) := \frac{(-q; q)_\infty}{(-w^{-1}, -w q; q)_\infty}\bigl(w^{-1}\psi_1(w; q) + 1\bigr), \qquad S_4(w; q) := \frac{(-q; q)_\infty}{(w q, w^{-1}; q)_\infty}\psi_4(w; q).$$
- Integer false-theta series for the two census hits: with the odd $6$-periodic character $\chi_6(n) := (-1)^n \left(\frac{n}{3}\right)$ and the odd $3$-periodic character $\chi_3(n) := \left(\frac{n}{3}\right)$,
  $$F(q) := \sum_{n=1}^\infty (-1)^n \left(\frac{n}{3}\right) q^{n^2}, \qquad \Psi_3(q) := \sum_{\substack{m \ge 1 \\ \gcd(m,6)=1}} \left(\frac{-3}{m}\right) q^{\frac{m^2-1}{24}} = 1 - \sum_{n=1}^\infty q^{\frac{3n^2-n}{2}}(1 - q^n),$$
  $$\Psi_4(q) := \sum_{\substack{m \ge 1 \\ \gcd(m,6)=1}} \left(\frac{-4}{m}\right) q^{\frac{m^2-1}{24}} = 1 - \sum_{n=1}^\infty (-1)^n q^{\frac{3n^2-n}{2}}(1 - q^n).$$

---

## 0. Summary

1. **Telescoping boundary correction outside the disc and the overpartition-rank companion $H^{(2)}$ (Lemma P408; proved; §1).**
   Replacing $q \mapsto 1/q$ in `docs/addendum-v2.md` §1 does **not** preserve the telescoping identity $H(x; q) = (1 - x^2)g_{2,1}(x; q) + 1 - x$: the boundary term $U_n(x; 1/q) = (q^n - x)\frac{(-q; q)_n}{(x q, q/x; q)_n}$ no longer vanishes as $n \to \infty$, contributing an exact infinite product:
   $$H(x; 1/q) = (1 - x^2)\,g_{2,1}(x; 1/q) + (1 - x) + x\,\frac{(-q; q)_\infty}{(x q; q)_\infty (q/x; q)_\infty}.$$
   Meanwhile, the overpartition-rank companion $H^{(2)}(x; q) := \frac{(1+x)^2}{2x} O_2(x; q) - \frac{(1-x)^2}{2x} = (1 - x^2)g_{2,2}(x; q) + 1 - x$ equals $H(x; q)$ identically on $|q| < 1$ (BFR Theorem 4.1), converges absolutely on $|q| > 1$ as well, and differs from $H(x; 1/q)$ by a **single elementary infinite product** via a 3-line telescoping identity:
   $$H^{(2)}(x; 1/q) - H(x; 1/q) = \frac{(-q; q)_\infty}{(x q; q)_\infty (q/x; q)_\infty}, \qquad g_{2,2}(x; 1/q) - g_{2,1}(x; 1/q) = \frac{(-q; q)_\infty}{(x; q)_\infty (q/x; q)_\infty}.$$
2. **Closed integer-series formulas for $\mathcal{C}_1(1/q)$ and $\mathcal{C}_2(1/q)$ outside the disc (Theorem 335; proved, given BFR Theorem 4.2 `(4.6)`; §1).**
   Combining Lemma P408 with BFR Theorem 4.2 `(4.6)` evaluates $H(x; 1/q)$ for general $x \notin \{0, q^{\mathbb{Z}}\}$, and taking real parts at $x = -\omega$ and $x = \omega$ yields exact integer-coefficient closed forms for both census hits (verified exact in $\mathbb{Z}[[q]]$ through $q^{120}$):
   $$\mathcal{C}_1(1/q) = \sum_{n=0}^\infty \frac{q^n (-q; q)_n^2}{(-q^3; q^3)_n} = \frac{1}{2} + \frac{3}{2} F(q) + \frac{1}{2}\frac{(-q; q)_\infty^2}{(-q^3; q^3)_\infty}\bigl(3\Psi_4(q) - 2\bigr),$$
   $$\mathcal{C}_2(1/q) = \sum_{n=0}^\infty \frac{q^n (q^2; q^2)_n}{(q^3; q^3)_n} = \frac{3}{2} - \frac{3}{2} F(q) - \frac{1}{2}\frac{(q^2; q^2)_\infty}{(q^3; q^3)_\infty}\bigl(2 - \Psi_3(q)\bigr).$$
   Their overpartition-rank companions $\mathcal{C}_1^{(2)}(q) = 2 + 3\sum_{n \ge 1}\frac{q^{\binom{n+1}{2}}(-q;q)_{n-1}(-q;q)_n}{(-q^3;q^3)_n}$ and $\mathcal{C}_2^{(2)}(q) = 2 + \sum_{n \ge 1}\frac{q^{\binom{n+1}{2}}(q^2;q^2)_{n-1}(1-q^n)}{(q^3;q^3)_n}$ agree with $\mathcal{C}_1, \mathcal{C}_2$ inside $|q| < 1$ and shift outside by $+\frac{(-q;q)_\infty^2}{(-q^3;q^3)_\infty}$ and $+\frac{(q^2;q^2)_\infty}{(q^3;q^3)_\infty}$. Equating $\operatorname{Im} H(\pm\omega; 1/q) = 0$ on $q \in (0, 1)$ recovers Ramanujan's cubic theta identity $\frac{3\vartheta_4(q^9) - \vartheta_4(q)}{2} = \frac{(q^2; q^2)_\infty}{(q^3; q^3)_\infty}\sum_{n\in\mathbb{Z}} q^{(3n^2-n)/2} = \frac{(-q; q)_\infty^2}{(-q^3; q^3)_\infty}(q; q)_\infty$.
3. **Appell–Lerch decomposition, modular sum $\mathcal{C}_1 + \mathcal{C}_2$, and exact Zwegers shadow of $\mathcal{C}_1 - \mathcal{C}_2$ (Lemma P409; proved; §2).**
   A 5-line Laurent-uniqueness proof gives McIntosh's Appell–Lerch representation $g_2(x; q) = \frac{(-q; q)_\infty}{(q; q)_\infty}\sum_{n\in\mathbb{Z}} \frac{(-1)^n q^{n^2+n}}{1 - x q^n}$ and splits $H(x; q) \pm H(-x; q)$ into:
   - a **pure modular eta quotient** for the sum,
     $$H(x; q) + H(-x; q) = 2 + 2\,\frac{(-q; q)_\infty}{(q; q)_\infty}\frac{(q^2; q^2)_\infty^2}{(x^2 q^2, q^2/x^2; q^2)_\infty}, \qquad \mathcal{C}_1(q) + \mathcal{C}_2(q) = 2 + 2\,\frac{(-q; q)_\infty (q^2; q^2)_\infty^3}{(q; q)_\infty (q^6; q^6)_\infty},$$
     matching the exact cancellation of $\pm\frac{3}{2} F(q)$ in $\mathcal{C}_1(1/q) + \mathcal{C}_2(1/q)$; and
   - a **pure Zwegers $\mu$-difference** for $\mathcal{C}_1 - \mathcal{C}_2$,
     $$\mathcal{C}_1(q) - \mathcal{C}_2(q) = 2i\,q^{-1/4}\Bigl(\mu\!\left(\tfrac{2}{3}, \tau; 2\tau\right) - \mu\!\left(\tfrac{1}{3}, \tau; 2\tau\right)\Bigr),$$
     whose harmonic Maass completion $\widehat{D}(\tau) = (\mathcal{C}_1(q) - \mathcal{C}_2(q)) + \mathcal{R}_D(\tau)$ has non-holomorphic part
     $$\mathcal{R}_D(\tau) = 1 - 3\sum_{n=1}^\infty (-1)^n \left(\frac{n}{3}\right)\operatorname{erfc}\!\bigl(2n\sqrt{\pi y}\bigr)\, e^{-2\pi i n^2 \tau} = 1 - 3\sqrt{2}\int_{-\bar\tau}^{i\infty} \frac{g(z)}{\sqrt{-i(z + \tau)}}\,(-i\,dz),$$
     with unary weight-$\frac{3}{2}$ cusp-form shadow $g(\tau) = \sum_{n=1}^\infty (-1)^n \left(\frac{n}{3}\right) n\, q^{n^2}$. Hence $\mathcal{C}_1(q) - \frac{1}{2}$ and $\mathcal{C}_2(q) - \frac{3}{2}$ are weight-$\frac{1}{2}$ mock modular forms with opposite shadows $\pm\frac{1}{2} g$, and their canonical lower-half-plane false-theta partners are **identically** the pure false-theta parts of Theorem 335: $\mathcal{C}_1^{\mathrm{cont}}(Q) = \frac{1}{2} + \frac{3}{2} F(Q)$ and $\mathcal{C}_2^{\mathrm{cont}}(Q) = \frac{3}{2} - \frac{3}{2} F(Q)$ (including the exact constants $\frac{1}{2}$ and $\frac{3}{2}$).
4. **Pure-false-theta convergent-both-sides series $H^\star, \mathcal{C}_1^\star, \mathcal{C}_2^\star$ and radial matching across $|q| = 1$ (Theorem 336 and Corollary 157; proved, given BFR Theorems 3.2, 4.1, 4.2 and Zwegers Theorem 1.11; §3).**
   Because $H^{(2)}(x; q) - H(x; q)$ vanishes inside $|q| < 1$ and equals the exact product factor $\frac{(-q;q)_\infty}{(xq, q/x; q)_\infty}$ outside, multiplying it by $-x^{-1} + x^{-2}(1 + x) g_{3,3}(-x^{-1}; q)$ (which converges on both $|q| < 1$ and $|q| > 1$ for every $|x| = 1, x \ne \pm 1$) kills the entire $S_4$-obstruction:
   $$H^\star(x; q) := H(x; q) + \bigl(H^{(2)}(x; q) - H(x; q)\bigr)\left(-x^{-1} + \frac{1 + x}{x^2}\,g_{3,3}(-x^{-1}; q)\right)$$
   equals $H(x; q)$ on $|q| < 1$ and equals $(1 - x^{-1}) + (1 - x^{-2})\psi_3(x; q)$ on $|q| > 1$. Symmetrizing at $x = \pm\omega$ produces real convergent-both-sides series $\mathcal{C}_1^\star(q), \mathcal{C}_2^\star(q)$ matching $\mathcal{C}_1, \mathcal{C}_2$ inside and $\mathcal{C}_1^{\mathrm{cont}}, \mathcal{C}_2^{\mathrm{cont}}$ outside. Finally, Corollary 157 proves exact radial limits and all-orders Bernoulli asymptotic matching across $|q| = 1$ at $q \to 1$ ($\mathcal{C}_2 \to 3$, $S_4$-obstruction $O(e^{-\pi^2/(36t)})$) and at $q \to -1$ ($\mathcal{C}_1, \mathcal{C}_2 \to 1$, obstructions $O(e^{-5\pi^2/(72t)})$ and $O(e^{-\pi^2/(9t)})$), contrasted with the $q \to 1$ divergence of $\mathcal{C}_1$: $\mathcal{C}_1(e^{-t}) \sim \sqrt{\frac{3\pi}{t}}\,e^{\pi^2/(36t)}$ inside, $\mathcal{C}_1(e^{+t}) \sim \frac{1}{2\sqrt{2}}\,e^{5\pi^2/(36t)}$ outside (5× faster exponent), $\mathcal{C}_1^{(2)}(e^{+t}) \sim \frac{3}{2\sqrt{2}}\,e^{5\pi^2/(36t)}$, and $\mathcal{C}_1^\star(e^{+t}) \to -1$.

---

## 1. Telescoping outside the disc and exact formulas for $\mathcal{C}_1(1/q), \mathcal{C}_2(1/q)$

**Lemma P408 (proved).** *Let $|q| < 1$ and $x \in \mathbb{C} \setminus \{0, q^{\mathbb{Z}}\}$. Define the companion series*
$$H^{(2)}(x; q) := \frac{(1 + x)^2}{2x}\,O_2(x; q) - \frac{(1 - x)^2}{2x} = (1 - x^2)\,g_{2,2}(x; q) + 1 - x.$$
1. *Inside the unit disc ($|q| < 1$), $H^{(2)}(x; q) = H(x; q)$ (given BFR Theorem 4.1, $g_{2,1} = g_{2,2}$).*
2. *Under $q \mapsto 1/q$, the defining $q$-hypergeometric series of $H(x; 1/q)$, $H^{(2)}(x; 1/q)$, and $g_{2,1}(x; 1/q)$ all converge absolutely for $|q| < 1$:*
   $$H(x; 1/q) = \sum_{n=0}^\infty \frac{q^n (-q; q)_n}{(x q; q)_n(q/x; q)_n}, \qquad H^{(2)}(x; 1/q) = \frac{(1 + x)^2}{2x}\sum_{n=0}^\infty \frac{q^n (-1; q)_n}{(x q; q)_n(q/x; q)_n} - \frac{(1 - x)^2}{2x},$$
   $$g_{2,1}(x; 1/q) = \sum_{n=0}^\infty \frac{q^{n+1}(-q; q)_n}{(x^{-1}; q)_{n+1}(x q; q)_{n+1}},$$
   *and they satisfy the exact telescoping identities*
   $$H(x; 1/q) = (1 - x^2)\,g_{2,1}(x; 1/q) + (1 - x) + x\,\frac{(-q; q)_\infty}{(x q; q)_\infty (q/x; q)_\infty},$$
   $$H^{(2)}(x; 1/q) - H(x; 1/q) = \frac{(-q; q)_\infty}{(x q; q)_\infty (q/x; q)_\infty}, \qquad g_{2,2}(x; 1/q) - g_{2,1}(x; 1/q) = \frac{(-q; q)_\infty}{(x; q)_\infty (q/x; q)_\infty}.$$

*Proof.* **(1)** Substituting $g_{2,2}(x; q) = \frac{1+x}{2x(1-x)}O_2(x; q) - \frac{1}{2x}$ into $(1 - x^2)g_{2,2}(x; q) + 1 - x$ gives
$$\frac{(1 - x^2)(1 + x)}{2x(1 - x)}O_2(x; q) - \frac{1 - x^2}{2x} + (1 - x) = \frac{(1 + x)^2}{2x}O_2(x; q) - \frac{(1 - x)^2}{2x} = H^{(2)}(x; q).$$
By `docs/addendum-v2.md` §1 and BFR Theorem 4.1 (`g_{2,1} = g_{2,2}`), $H^{(2)}(x; q) = H(x; q)$ for $|q| < 1$.

**(2)** Apply the reversal identity $(a; q^{-1})_n = (-a)^n q^{-\binom{n}{2}}(a^{-1}; q)_n$:
- $(-q^{-1}; q^{-1})_n = q^{-\binom{n+1}{2}}(-q; q)_n$,
- $(-1; q^{-1})_n = q^{-\binom{n}{2}}(-1; q)_n$,
- $(x q^{-1}; q^{-1})_n (x^{-1} q^{-1}; q^{-1})_n = q^{-n(n+1)}(x^{-1} q; q)_n(x q; q)_n$,
- $(x; q^{-1})_{n+1}(x^{-1} q^{-1}; q^{-1})_{n+1} = q^{-(n+1)^2}(x^{-1}; q)_{n+1}(x q; q)_{n+1}$.

In $H(x; 1/q)$, the power of $q$ is $-\binom{n}{2} - \binom{n+1}{2} + n(n+1) = +n$; in $O_2(x; 1/q)$, it is $-\binom{n+1}{2} - \binom{n}{2} + n(n+1) = +n$; in $g_{2,1}(x; 1/q)$, it is $-\binom{n+1}{2} - \binom{n+1}{2} + (n+1)^2 = +(n+1)$. Since the Pochhammer ratios tend to finite nonzero limits as $n \to \infty$, all three series converge absolutely for $|q| < 1$.

For the first telescoping identity, write $h_n := \frac{q^n (-q; q)_n}{(x q, q/x; q)_n}$ and $t_n := \frac{q^{n+1}(-q; q)_n}{(x^{-1}, x q; q)_{n+1}}$, and set $U_n := (1 - x q^{-n}) h_n = (q^n - x)\frac{(-q; q)_n}{(x q, q/x; q)_n}$ (the exact $q \mapsto 1/q$ image of `v2` §1). Since `v2` §1's termwise identity $U_n - U_{n+1} = h_n - (1 - x^2) t_n$ is a rational identity in $q$ and $x$, it holds termwise at $q \mapsto 1/q$ as well. Summing $n = 0, \dots, N - 1$ gives
$$\sum_{n=0}^{N-1} h_n - (1 - x^2)\sum_{n=0}^{N-1} t_n = U_0 - U_N = (1 - x) - (q^N - x)\frac{(-q; q)_N}{(x q; q)_N(q/x; q)_N}.$$
Letting $N \to \infty$ gives $U_N \to -x\,\frac{(-q; q)_\infty}{(x q, q/x; q)_\infty}$, proving the first identity.

For the second telescoping identity, let $a_n := \frac{(-q; q)_n}{(x q, q/x; q)_n}$ ($a_0 = 1$, $a_n \to \frac{(-q; q)_\infty}{(x q, q/x; q)_\infty}$). For every $n \ge 1$,
$$\begin{aligned}
a_n - a_{n-1} &= \frac{(-q; q)_{n-1}}{(x q; q)_n(q/x; q)_n}\Bigl((1 + q^n) - (1 - x q^n)(1 - q^n/x)\Bigr) \\
&= \frac{(-q; q)_{n-1}}{(x q; q)_n(q/x; q)_n}\Bigl((x + 2 + x^{-1}) q^n - q^n(1 + q^n)\Bigr) \\
&= \frac{(1 + x)^2}{2x}\frac{q^n (-1; q)_n}{(x q; q)_n(q/x; q)_n} - \frac{q^n (-q; q)_n}{(x q; q)_n(q/x; q)_n},
\end{aligned}$$
where we used $(-1; q)_n = 2(-q; q)_{n-1}$ for $n \ge 1$. Summing over $n \ge 1$ yields
$$\frac{(-q; q)_\infty}{(x q; q)_\infty(q/x; q)_\infty} - 1 = \frac{(1 + x)^2}{2x}\bigl(O_2(x; 1/q) - 1\bigr) - \bigl(H(x; 1/q) - 1\bigr) = H^{(2)}(x; 1/q) - H(x; 1/q) - 1,$$
since $1 - \frac{(1+x)^2}{2x} = -\frac{(1-x)^2}{2x} - 1$. Cancelling $-1$ gives $H^{(2)}(x; 1/q) - H(x; 1/q) = \frac{(-q; q)_\infty}{(x q, q/x; q)_\infty}$. Finally, substituting $H^{(2)}(x; 1/q) = (1 - x^2)g_{2,2}(x; 1/q) + 1 - x$ and the first identity for $H(x; 1/q)$ yields
$$(1 - x^2)\bigl(g_{2,2}(x; 1/q) - g_{2,1}(x; 1/q)\bigr) = (1 + x)\frac{(-q; q)_\infty}{(x q, q/x; q)_\infty},$$
and dividing by $1 + x$ (with $1 - x$ absorbed into $(x; q)_\infty = (1 - x)(x q; q)_\infty$) proves $g_{2,2}(x; 1/q) - g_{2,1}(x; 1/q) = \frac{(-q; q)_\infty}{(x, q/x; q)_\infty}$. $\square$

*Remark.* The last identity of Lemma P408 sharpens the Remark after Theorem 4.2 in BFR (`papers/1109.6560v1.pdf`, p. 9): although $g_{2,1}(w; 1/q)$ and $g_{2,2}(w; 1/q)$ each contain a different half of the Jacobi theta function $\sum_{n \in \mathbb{Z}} (-1)^{n+1} w^{2n-1} q^{n^2}$ together with the partial-theta quotients $S_4(w; q)$ and $S_1(-w^{-1}; q)$, the full Jacobi theta function and the partial-theta difference $S_1(-w^{-1}; q) - S_4(w; q)$ combine to leave only the single infinite product $\frac{(-q; q)_\infty}{(w, q/w; q)_\infty}$.

---

**Theorem 335 (proved, given BFR Theorem 4.2 `(4.6)`).** *Let $|q| < 1$.*
1. *For every $x \in \mathbb{C} \setminus \{0, q^{\mathbb{Z}}\}$,*
   $$H(x; 1/q) = (1 - x^{-1}) + (1 - x^{-2})\,\psi_3(x; q) + \frac{(-q; q)_\infty}{(x q; q)_\infty (q/x; q)_\infty}\Bigl(x - x(1 + x)\,\psi_4(x; q)\Bigr).$$
2. *For the two census hits $\mathcal{C}_1(q) = H(-\omega; q)$ and $\mathcal{C}_2(q) = H(\omega; q)$:*
   $$\mathcal{C}_1(1/q) = \sum_{n=0}^\infty \frac{q^n (-q; q)_n^2}{(-q^3; q^3)_n} = \frac{1}{2} + \frac{3}{2} F(q) + \frac{1}{2}\frac{(-q; q)_\infty^2}{(-q^3; q^3)_\infty}\bigl(3\Psi_4(q) - 2\bigr),$$
   $$\mathcal{C}_2(1/q) = \sum_{n=0}^\infty \frac{q^n (q^2; q^2)_n}{(q^3; q^3)_n} = \frac{3}{2} - \frac{3}{2} F(q) - \frac{1}{2}\frac{(q^2; q^2)_\infty}{(q^3; q^3)_\infty}\bigl(2 - \Psi_3(q)\bigr).$$
   *Moreover, their overpartition-rank companions*
   $$\mathcal{C}_1^{(2)}(q) := 2 + 3\sum_{n=1}^\infty \frac{q^{\binom{n+1}{2}}(-q; q)_{n-1}(-q; q)_n}{(-q^3; q^3)_n}, \qquad \mathcal{C}_2^{(2)}(q) := 2 + \sum_{n=1}^\infty \frac{q^{\binom{n+1}{2}}(q^2; q^2)_{n-1}(1 - q^n)}{(q^3; q^3)_n}$$
   *equal $\mathcal{C}_1(q), \mathcal{C}_2(q)$ identically on $|q| < 1$, and outside the disc satisfy*
   $$\mathcal{C}_1^{(2)}(1/q) = \mathcal{C}_1(1/q) + \frac{(-q; q)_\infty^2}{(-q^3; q^3)_\infty}, \qquad \mathcal{C}_2^{(2)}(1/q) = \mathcal{C}_2(1/q) + \frac{(q^2; q^2)_\infty}{(q^3; q^3)_\infty}.$$
3. *Taking imaginary parts of $H(\pm\omega; 1/q) \in \mathbb{R}$ for $q \in (0, 1)$ recovers Ramanujan's cubic theta identity:*
   $$\frac{3\vartheta_4(q^9) - \vartheta_4(q)}{2} = \frac{(q^2; q^2)_\infty}{(q^3; q^3)_\infty}\sum_{n \in \mathbb{Z}} q^{\frac{3n^2 - n}{2}} = \frac{(-q; q)_\infty^2}{(-q^3; q^3)_\infty}(q; q)_\infty = (q^2; q^2)_\infty (-q; q^3)_\infty (-q^2; q^3)_\infty.$$

*Proof.* **(1)** By BFR Theorem 4.2 `(4.6)`, $g_{2,1}(x; 1/q) = -x^{-2}\psi_3(x; q) - x^{-1} + S_4(x; q)$. Inserting this into Lemma P408 (2) and simplifying
$$(1 - x^2)(-x^{-2}\psi_3(x; q) - x^{-1}) + (1 - x) = (1 - x^{-2})\psi_3(x; q) + (1 - x^{-1})$$
together with
$$(1 - x^2)\,S_4(x; q) = \frac{1 - x^2}{1 - x^{-1}}\frac{(-q; q)_\infty}{(x q, q/x; q)_\infty}\psi_4(x; q) = -x(1 + x)\frac{(-q; q)_\infty}{(x q, q/x; q)_\infty}\psi_4(x; q)$$
yields (1) immediately.

**(2)** Since $H(x; 1/q)$ is invariant under $x \leftrightarrow x^{-1}$ and real for $q \in (0, 1)$ at $x = \pm\omega$, we evaluate (1) at $x = \omega$ and $x = -\omega$ and take real parts for $q \in (0, 1)$ (extending to $|q| < 1$ by analytic continuation).

- *Case $x = \omega$ ($\mathcal{C}_2$):* Here $(\omega q; q)_n(\omega^2 q; q)_n = \frac{(q^3; q^3)_n}{(q; q)_n}$, so $\frac{(-q; q)_\infty}{(\omega q, \omega^2 q; q)_\infty} = \frac{(q^2; q^2)_\infty}{(q^3; q^3)_\infty}$. We have $\operatorname{Re}(1 - \omega^{-1}) = \frac{3}{2}$, $\operatorname{Im}(1 - \omega^{-1}) = \frac{\sqrt{3}}{2}$. For the $\psi_3$-term,
  $$(1 - \omega^{-2})(-1)^{n+1}\omega^{2n+1} = (-1)^{n+1}(\omega^{2n+1} - \omega^{2n+2}) = \begin{cases} i\sqrt{3}\,(-1)^{n+1} & (n \equiv 0 \pmod 3), \\ (\frac{3}{2} - i\frac{\sqrt{3}}{2})(-1)^{n+1} & (n \equiv 1 \pmod 3), \\ (-\frac{3}{2} - i\frac{\sqrt{3}}{2})(-1)^{n+1} & (n \equiv 2 \pmod 3), \end{cases}$$
  so $\operatorname{Re}\bigl[(1 - \omega^{-2})\psi_3(\omega; q)\bigr] = -\frac{3}{2}\sum_{n=1}^\infty (-1)^n \left(\frac{n}{3}\right) q^{n^2} = -\frac{3}{2} F(q)$. For the $\psi_4$-term, $\omega(1 + \omega) = -1$ and $\omega^{3n-2} = \omega$, so
  $$\omega - \omega(1 + \omega)\psi_4(\omega; q) = \omega + \sum_{n=1}^\infty q^{\frac{3n^2-n}{2}}(\omega - \omega^2 q^n),$$
  whose real part is $-\frac{1}{2} - \frac{1}{2}\sum_{n=1}^\infty q^{\frac{3n^2-n}{2}}(1 - q^n) = -\frac{1}{2}(2 - \Psi_3(q))$. Here the identity $1 - \sum_{n=1}^\infty q^{\frac{3n^2-n}{2}}(1 - q^n) = \sum_{\gcd(m,6)=1, m \ge 1} \left(\frac{-3}{m}\right) q^{\frac{m^2-1}{24}}$ holds term-by-term since $m = 6n - 1$ gives $\frac{m^2-1}{24} = \frac{3n^2-n}{2}$ with $\left(\frac{-3}{6n-1}\right) = -1$, while $m = 6n + 1$ gives $\frac{m^2-1}{24} = \frac{3n^2+n}{2}$ with $\left(\frac{-3}{6n+1}\right) = +1$ (and $m = 1$ gives $+1$). Combining these terms proves the formula for $\mathcal{C}_2(1/q)$.

- *Case $x = -\omega$ ($\mathcal{C}_1$):* Here $(-\omega q; q)_n(-\omega^2 q; q)_n = \frac{(-q^3; q^3)_n}{(-q; q)_n}$, so $\frac{(-q; q)_\infty}{(-\omega q, -\omega^2 q; q)_\infty} = \frac{(-q; q)_\infty^2}{(-q^3; q^3)_\infty}$. We have $\operatorname{Re}(1 + \omega^{-1}) = \frac{1}{2}$, $\operatorname{Im}(1 + \omega^{-1}) = -\frac{\sqrt{3}}{2}$. For the $\psi_3$-term, replacing $x$ by $-x$ flips the sign of $\psi_3(x; q)$ while leaving $1 - x^{-2}$ unchanged, so
  $$(1 - (-\omega)^{-2})\psi_3(-\omega; q) = -(1 - \omega^{-2})\psi_3(\omega; q),$$
  giving real part $+\frac{3}{2} F(q)$. For the $\psi_4$-term, $(-\omega)(1 - \omega) = \omega^2 - \omega = -i\sqrt{3}$ and $(-\omega)^{3n-2} = (-1)^n \omega$, so
  $$-\omega - (-\omega)(1 - \omega)\psi_4(-\omega; q) = -\omega + i\sqrt{3}\sum_{n=1}^\infty (-1)^n q^{\frac{3n^2-n}{2}}(\omega + \omega^2 q^n).$$
  Using $i\sqrt{3}\,\omega = -\frac{3}{2} - i\frac{\sqrt{3}}{2}$ and $i\sqrt{3}\,\omega^2 = +\frac{3}{2} - i\frac{\sqrt{3}}{2}$, the real part is
  $$\frac{1}{2} - \frac{3}{2}\sum_{n=1}^\infty (-1)^n q^{\frac{3n^2-n}{2}}(1 - q^n) = \frac{1}{2}\bigl(3\Psi_4(q) - 2\bigr),$$
  where $1 - \sum_{n=1}^\infty (-1)^n q^{\frac{3n^2-n}{2}}(1 - q^n) = \sum_{\gcd(m,6)=1, m \ge 1} \left(\frac{-4}{m}\right) q^{\frac{m^2-1}{24}}$ holds term-by-term because $\left(\frac{-4}{6n-1}\right) = (-1)^{n-1} = -(-1)^n$ and $\left(\frac{-4}{6n+1}\right) = (-1)^n$ for all $n \ge 1$ (and $m = 1$ gives $+1$). Combining these terms proves the formula for $\mathcal{C}_1(1/q)$.

- *Companions $\mathcal{C}_1^{(2)}, \mathcal{C}_2^{(2)}$:* In $H^{(2)}(x; q) = \frac{x + 2 + x^{-1}}{2} O_2(x; q) - \frac{x - 2 + x^{-1}}{2}$, at $x = -\omega$ we have $x + x^{-1} = 1$, giving $\frac{3}{2} O_2(-\omega; q) + \frac{1}{2} = 2 + 3\sum_{n \ge 1} \frac{q^{\binom{n+1}{2}}(-q;q)_{n-1}(-q;q)_n}{(-q^3;q^3)_n} = \mathcal{C}_1^{(2)}(q)$; at $x = \omega$ we have $x + x^{-1} = -1$, giving $\frac{1}{2} O_2(\omega; q) + \frac{3}{2} = 2 + \sum_{n \ge 1}\frac{q^{\binom{n+1}{2}}(q^2;q^2)_{n-1}(1-q^n)}{(q^3;q^3)_n} = \mathcal{C}_2^{(2)}(q)$. Their identities inside and outside the disc follow directly from Lemma P408.

**(3)** Taking the imaginary part of (1) at $x = \omega$ for $q \in (0, 1)$ gives
$$0 = \frac{\sqrt{3}}{2}\left(1 + \sum_{n=0}^\infty (-1)^{n+1}\bigl(3\,\mathbf{1}_{3 \mid n} - 1\bigr) q^{n^2}\right) + \frac{\sqrt{3}}{2}\frac{(q^2; q^2)_\infty}{(q^3; q^3)_\infty}\left(1 + \sum_{n=1}^\infty q^{\frac{3n^2-n}{2}}(1 + q^n)\right).$$
The first parenthesis equals $\frac{1}{2}(\vartheta_4(q) - 3\vartheta_4(q^9))$ (since at $n = 0$ it is $1 - 2 = -1$, and for $n \ge 1$ it contributes $(-1)^n q^{n^2} - 3\mathbf{1}_{3 \mid n}(-1)^n q^{n^2}$), while the second sum is $\sum_{n \in \mathbb{Z}} q^{\frac{3n^2-n}{2}}$. At $x = -\omega$, the imaginary part is the negative of the same theta term plus $\frac{\sqrt{3}}{2}\frac{(-q; q)_\infty^2}{(-q^3; q^3)_\infty}\sum_{n \in \mathbb{Z}} (-1)^n q^{\frac{3n^2-n}{2}}$, and by Euler's pentagonal number theorem $\sum_{n \in \mathbb{Z}} (-1)^n q^{\frac{3n^2-n}{2}} = (q; q)_\infty$; both products simplify identically to $(q^2; q^2)_\infty(-q; q^3)_\infty(-q^2; q^3)_\infty$. $\square$

---

## 2. Appell–Lerch decomposition, modular sum, and exact Zwegers completion

**Lemma P409 (proved).** *Let $|q| < 1$ ($q = e^{2\pi i\tau}$, $\tau \in \mathbb{H}$, $y = \operatorname{Im}\tau$) and $x \in \mathbb{C} \setminus \{0, q^{\mathbb{Z}}\}$.*
1. *(McIntosh's Appell–Lerch representation of $g_2$):*
   $$g_2(x; q) = \frac{(-q; q)_\infty}{(q; q)_\infty}\sum_{n \in \mathbb{Z}} \frac{(-1)^n q^{n^2 + n}}{1 - x q^n}.$$
2. *(Modular sum $H(x; q) + H(-x; q)$): For $x \notin \{0, \pm q^{\mathbb{Z}}\}$,*
   $$H(x; q) + H(-x; q) = 2 + 2\,\frac{(-q; q)_\infty}{(q; q)_\infty}\frac{(q^2; q^2)_\infty^2}{(x^2 q^2; q^2)_\infty(q^2/x^2; q^2)_\infty},$$
   *and in particular, at $x = \omega$,*
   $$\mathcal{C}_1(q) + \mathcal{C}_2(q) = 2 + 2\,\frac{(-q; q)_\infty}{(q; q)_\infty}\frac{(q^2; q^2)_\infty^3}{(q^6; q^6)_\infty}.$$
3. *(Zwegers $\mu$-representation and harmonic Maass completion of $\mathcal{C}_1 - \mathcal{C}_2$): With Zwegers' Appell–Lerch function $\mu(u, v; \tau) = \frac{e^{\pi i u}}{\vartheta(v; \tau)}\sum_{n\in\mathbb{Z}}\frac{(-1)^n q^{n(n+1)/2} e^{2\pi i n v}}{1 - e^{2\pi i u} q^n}$ and $\widehat{\mu}(u, v; \tau) = \mu(u, v; \tau) + \frac{i}{2} R(u - v; \tau)$,*
   $$\mathcal{C}_1(q) - \mathcal{C}_2(q) = 2i\,q^{-1/4}\Bigl(\mu\!\left(\tfrac{2}{3}, \tau; 2\tau\right) - \mu\!\left(\tfrac{1}{3}, \tau; 2\tau\right)\Bigr),$$
   *and its Zwegers completion $\widehat{D}(\tau) := (\mathcal{C}_1(q) - \mathcal{C}_2(q)) + \mathcal{R}_D(\tau) = 2i\,q^{-1/4}\bigl(\widehat{\mu}(\tfrac{2}{3}, \tau; 2\tau) - \widehat{\mu}(\tfrac{1}{3}, \tau; 2\tau)\bigr)$ has non-holomorphic part*
   $$\mathcal{R}_D(\tau) = 1 - 3\sum_{n=1}^\infty (-1)^n \left(\frac{n}{3}\right)\operatorname{erfc}\!\bigl(2n\sqrt{\pi y}\bigr)\, e^{-2\pi i n^2 \tau} = 1 - 3\sqrt{2}\int_{-\bar\tau}^{i\infty} \frac{g(z)}{\sqrt{-i(z + \tau)}}\,(-i\,dz),$$
   *where $g(z) := \sum_{n=1}^\infty (-1)^n \left(\frac{n}{3}\right) n\, e^{2\pi i n^2 z}$ is a weight-$\frac{3}{2}$ unary theta cusp form. Consequently, $\mathcal{C}_1(q) - \frac{1}{2}$ and $\mathcal{C}_2(q) - \frac{3}{2}$ are weight-$\frac{1}{2}$ mock modular forms with opposite shadows $+\frac{1}{2} g$ and $-\frac{1}{2} g$, and their canonical lower-half-plane false-theta partners (obtained from $\widehat{\mathcal{C}_1}(\tau) = (\mathcal{C}_1(q) - 1) + \frac{1}{2}\mathcal{R}_D(\tau)$ and $\widehat{\mathcal{C}_2}(\tau) = (\mathcal{C}_2(q) - 1) - \frac{1}{2}\mathcal{R}_D(\tau)$ by replacing $\operatorname{erfc} \to 1$ with reversed sign) are*
   $$\mathcal{C}_1^{\mathrm{cont}}(Q) := 1 - \frac{1}{2}\mathcal{R}_D^{\mathrm{hol}}(Q) = \frac{1}{2} + \frac{3}{2} F(Q), \qquad \mathcal{C}_2^{\mathrm{cont}}(Q) := 1 + \frac{1}{2}\mathcal{R}_D^{\mathrm{hol}}(Q) = \frac{3}{2} - \frac{3}{2} F(Q).$$

*Proof.* **(1)** Denote the right-hand side by $A(x)$. Both $g_2(x; q)$ and $A(x)$ are meromorphic on $\mathbb{C}^\times$ with at most simple poles at $x \in q^{\mathbb{Z}}$. From `docs/addendum-v2.md` §1, $H(x; q) = (1 - x^2)g_2(x; q) + 1 - x$ is manifestly symmetric under $x \leftrightarrow x^{-1}$, so $(1 - x^{-2})g_2(x^{-1}; q) + 1 - x^{-1} = (1 - x^2)g_2(x; q) + 1 - x$, giving $g_2(x^{-1}; q) = -x^2 g_2(x; q) - x$. Since $g_2(q/w; q) = g_2(w; q)$ directly from its series definition, setting $w = x^{-1}$ yields
$$g_2(q x; q) + x^2 g_2(x; q) = -x.$$
On the other hand, shifting $n \mapsto n - 1$ in $A(q x)$ gives
$$A(q x) + x^2 A(x) = \frac{(-q; q)_\infty}{(q; q)_\infty}\sum_{n \in \mathbb{Z}} \frac{(-1)^n q^{n^2 - n}(x^2 q^{2n} - 1)}{1 - x q^n} = -\frac{(-q; q)_\infty}{(q; q)_\infty}\sum_{n \in \mathbb{Z}} (-1)^n q^{n^2 - n}(1 + x q^n).$$
The first sum vanishes identically (under $n \mapsto 1 - n$, the term negates), and the second is $x\sum_{n\in\mathbb{Z}} (-1)^n q^{n^2} = x\,\vartheta_4(q) = x\frac{(q; q)_\infty}{(-q; q)_\infty}$ by Jacobi's triple product; thus $A(q x) + x^2 A(x) = -x$ as well.

At $x = 1$, $\lim_{x \to 1}(1 - x) A(x) = \frac{(-q; q)_\infty}{(q; q)_\infty}$, while by Lemma P408 (1) $\lim_{x \to 1}(1 - x) g_2(x; q) = O_2(1; q) = \sum_{n=0}^\infty \frac{(-1; q)_n q^{\binom{n+1}{2}}}{(q; q)_n^2}$. Setting $a = -1, c = q$ and letting $b \to \infty$ in the $q$-Gauss summation $\sum_{n \ge 0} \frac{(a, b; q)_n}{(q, c; q)_n}(c/(ab))^n = \frac{(c/a, c/b; q)_\infty}{(c, c/(ab); q)_\infty}$ yields $O_2(1; q) = \frac{(-q; q)_\infty}{(q; q)_\infty}$. Hence $h(x) := g_2(x; q) - A(x)$ is holomorphic at $x = 1$ and satisfies $h(q x) = -x^2 h(x)$; by induction on $m \in \mathbb{Z}$, $h$ has no poles anywhere on $\mathbb{C}^\times$. Expanding $h(x) = \sum_{k \in \mathbb{Z}} c_k x^k$ gives $c_k q^k = -c_{k-2}$, so $|c_{2m}| = |c_0| |q|^{-m(m+1)}$ and $|c_{2m+1}| = |c_1| |q|^{-m(m+2)}$; convergence on $\mathbb{C}^\times$ forces $c_k = 0$ for all $k$, so $h \equiv 0$.

**(2)** Using $\frac{1}{1 - x q^n} = \frac{1 + x q^n}{1 - x^2 q^{2n}}$ in (1) splits $g_2(x; q)$ into its even and odd parts in $x$:
$$g_2(x; q) + g_2(-x; q) = 2\,\frac{(-q; q)_\infty}{(q; q)_\infty}\sum_{n \in \mathbb{Z}} \frac{(-1)^n (q^2)^{n(n+1)/2}}{1 - x^2 (q^2)^n}.$$
We evaluate $K(z; Q) := \sum_{n \in \mathbb{Z}} \frac{(-1)^n Q^{n(n+1)/2}}{1 - z Q^n}$ ($|Q| < 1$, $z \notin Q^{\mathbb{Z}}$) by the same Laurent-uniqueness argument: shifting $n \mapsto n - 1$ gives $K(Q z; Q) + z K(z; Q) = -\sum_{n \in \mathbb{Z}} (-1)^n Q^{n(n-1)/2} = 0$, while $P(z; Q) := \frac{(Q; Q)_\infty^2}{(z; Q)_\infty(Q/z; Q)_\infty}$ also satisfies $P(Q z; Q) = -z P(z; Q)$ and has the same simple pole at $z = 1$ with $\lim_{z \to 1}(1 - z) P(z; Q) = 1 = \lim_{z \to 1}(1 - z) K(z; Q)$. Their difference $r(z) = K(z; Q) - P(z; Q)$ is therefore holomorphic on $\mathbb{C}^\times$ with $r(Q z) = -z r(z)$, whose Laurent coefficients obey $|c_k| = |c_0| |Q|^{-k(k+1)/2}$, forcing $r \equiv 0$. Substituting $K(x^2; q^2) = \frac{(q^2; q^2)_\infty^2}{(1 - x^2)(x^2 q^2, q^2/x^2; q^2)_\infty}$ into $H(x; q) + H(-x; q) = 2 + (1 - x^2)(g_2(x; q) + g_2(-x; q))$ proves (2); setting $x = \omega$ gives $(x^2 q^2, q^2/x^2; q^2)_\infty = (\omega^2 q^2, \omega q^2; q^2)_\infty = \frac{(q^6; q^6)_\infty}{(q^2; q^2)_\infty}$.

**(3)** Taking the odd part of (1) gives
$$H(-x; q) - H(x; q) = 2x - 2x(1 - x^2)\frac{(-q; q)_\infty}{(q; q)_\infty}\sum_{n \in \mathbb{Z}} \frac{(-1)^n q^{n^2 + 2n}}{1 - x^2 q^{2n}}.$$
In Zwegers' theta function $\vartheta(v; \tau_2) = \sum_{m \in \mathbb{Z}} e^{\pi i (m + \frac{1}{2})^2 \tau_2 + 2\pi i (m + \frac{1}{2})(v + \frac{1}{2})}$, setting $\tau_2 = 2\tau$ and $v = \tau$ gives
$$\vartheta(\tau; 2\tau) = \sum_{m \in \mathbb{Z}} i(-1)^m q^{(m+\frac{1}{2})^2 + (m+\frac{1}{2})} = i q^{-1/4}\sum_{k \in \mathbb{Z}} (-1)^{k-1} q^{k^2} = -i q^{-1/4}\vartheta_4(q) = -i q^{-1/4}\frac{(q; q)_\infty}{(-q; q)_\infty}.$$
Hence for $e^{2\pi i u} = x^2$, $\frac{(-q; q)_\infty}{(q; q)_\infty}\sum_{n \in \mathbb{Z}} \frac{(-1)^n q^{n^2+2n}}{1 - x^2 q^{2n}} = -i q^{-1/4} e^{-\pi i u}\mu(u, \tau; 2\tau)$. Specializing at $x = \omega$ ($u = \frac{2}{3}$, $e^{\pi i u} = \omega$) and at $x = \omega^2$ ($u = \frac{1}{3}$, $e^{\pi i u} = -\omega^2$), and noting $\mathcal{C}_1 - \mathcal{C}_2 = H(-\omega; q) - H(\omega; q) = H(-\omega^2; q) - H(\omega^2; q)$, yields the two identities
$$\mathcal{C}_1(q) - \mathcal{C}_2(q) = 2\omega + 2i(1 - \omega^2) q^{-1/4}\mu\!\left(\tfrac{2}{3}, \tau; 2\tau\right), \qquad \mathcal{C}_1(q) - \mathcal{C}_2(q) = 2\omega^2 - 2i(1 - \omega) q^{-1/4}\mu\!\left(\tfrac{1}{3}, \tau; 2\tau\right).$$
Multiplying the first equation by $\omega$ and subtracting the second eliminates the constants $2\omega^2 - 2\omega^2 = 0$:
$$(\omega - 1)\bigl(\mathcal{C}_1(q) - \mathcal{C}_2(q)\bigr) = 2i q^{-1/4}\Bigl(\omega(1 - \omega^2)\mu\!\left(\tfrac{2}{3}, \tau; 2\tau\right) + (1 - \omega)\mu\!\left(\tfrac{1}{3}, \tau; 2\tau\right)\Bigr) = (\omega - 1)\cdot 2i q^{-1/4}\Bigl(\mu\!\left(\tfrac{2}{3}, \tau; 2\tau\right) - \mu\!\left(\tfrac{1}{3}, \tau; 2\tau\right)\Bigr).$$
Dividing by $\omega - 1$ gives the $\mu$-representation.

For the completion, $2i q^{-1/4}\cdot\frac{i}{2}(R(\frac{2}{3} - \tau; 2\tau) - R(\frac{1}{3} - \tau; 2\tau)) = -q^{-1/4}(R(\frac{2}{3} - \tau; 2\tau) - R(\frac{1}{3} - \tau; 2\tau))$. In Zwegers' definition
$$R(z; 2\tau) = \sum_{\nu \in \mathbb{Z} + \frac{1}{2}} \Bigl(\operatorname{sgn}(\nu) - \operatorname{erf}\bigl((\nu + a)\sqrt{4\pi y}\bigr)\Bigr)(-1)^{\nu - \frac{1}{2}} e^{-2\pi i \nu^2 \tau - 2\pi i \nu z}, \qquad a = \frac{\operatorname{Im} z}{2y},$$
both $z = \frac{2}{3} - \tau$ and $z = \frac{1}{3} - \tau$ have $a = -\frac{1}{2}$. Setting $\nu = n + \frac{1}{2}$ ($n \in \mathbb{Z}$) gives $\nu + a = n$ and $-2\pi i(\nu^2 - \nu)\tau = -2\pi i(n^2 - \frac{1}{4})\tau$, so $q^{-1/4}$ cancels identically, leaving $e^{-2\pi i n^2 \tau}$. With $c_n := (-1)^n(e^{-4\pi i(n+\frac{1}{2})/3} - e^{-2\pi i(n+\frac{1}{2})/3})$:
- at $n = 0$ ($\nu = \frac{1}{2} > 0$, $\operatorname{erf}(0) = 0$): $c_0 = e^{-2\pi i/3} - e^{-\pi i/3} = (-\frac{1}{2} - i\frac{\sqrt{3}}{2}) - (\frac{1}{2} - i\frac{\sqrt{3}}{2}) = -1$, contributing $-c_0 = +1$;
- for $n \ge 1$, pairing $+n$ ($\operatorname{sgn}(n + \frac{1}{2}) - \operatorname{erf}(2n\sqrt{\pi y}) = \operatorname{erfc}(2n\sqrt{\pi y})$) and $-n$ ($\operatorname{sgn}(-n + \frac{1}{2}) - \operatorname{erf}(-2n\sqrt{\pi y}) = -\operatorname{erfc}(2n\sqrt{\pi y})$) yields coefficient $-(c_n - c_{-n})\operatorname{erfc}(2n\sqrt{\pi y})$. Direct evaluation for $n = 1, 2, 3$ gives $c_1 - c_{-1} = -2 - 1 = -3$, $c_2 - c_{-2} = -1 - 2 = -3$, $c_3 - c_{-3} = 1 - 1 = 0$, and since $c_{n+3} = -c_n$ we have $c_n - c_{-n} = 3(-1)^n\left(\frac{n}{3}\right)$ for every $n \ge 1$.

Thus $\mathcal{R}_D(\tau) = 1 - 3\sum_{n=1}^\infty (-1)^n\left(\frac{n}{3}\right)\operatorname{erfc}(2n\sqrt{\pi y})\,e^{-2\pi i n^2 \tau}$. Substituting $z = -\bar\tau + i s$ ($s \in (0, \infty)$, $-i\,dz = ds$, $-i(z + \tau) = 2y + s$) in the Eichler integral gives, for each $n \ge 1$,
$$\int_0^\infty n\,e^{2\pi i n^2(-\bar\tau + i s)}\frac{ds}{\sqrt{2y + s}} = n\,e^{-2\pi i n^2 \tau - 4\pi n^2 y}\cdot \frac{e^{4\pi n^2 y}}{n\sqrt{2}}\operatorname{erfc}(2n\sqrt{\pi y}) = \frac{1}{\sqrt{2}}\operatorname{erfc}(2n\sqrt{\pi y})\,e^{-2\pi i n^2 \tau},$$
proving $\mathcal{R}_D(\tau) - 1 = -3\sqrt{2}\int_{-\bar\tau}^{i\infty} \frac{g(z)}{\sqrt{-i(z + \tau)}}(-i\,dz)$. The statements for $\widehat{\mathcal{C}_1}, \widehat{\mathcal{C}_2}$ follow immediately by adding and subtracting (2) and (3). $\square$

---

## 3. Pure-false-theta convergent-both-sides series and radial matching

**Theorem 336 (proved, given BFR Theorem 3.2 `(3.3)`, Theorem 4.1, and Theorem 4.2 `(4.6)`).**
1. *For every $x \in \mathbb{C}$ with $|x| = 1$ and $x \ne \pm 1$, define*
   $$H^\star(x; q) := H(x; q) + \bigl(H^{(2)}(x; q) - H(x; q)\bigr)\left(-x^{-1} + \frac{1 + x}{x^2}\,g_{3,3}(-x^{-1}; q)\right).$$
   *Then every series in $H^\star(x; q)$ converges absolutely on both $\{|q| < 1\}$ and $\{|q| > 1\}$, and*
   $$H^\star(x; q) = H(x; q) \quad (|q| < 1), \qquad H^\star(x; 1/q) = (1 - x^{-1}) + (1 - x^{-2})\,\psi_3(x; q) \quad (|q| < 1).$$
2. *Symmetrizing over $\{x, x^{-1}\}$ at $x = -\omega$ and $x = \omega$ gives real-coefficient convergent-both-sides series*
   $$\mathcal{C}_1^\star(q) := \mathcal{C}_1(q) + \bigl(\mathcal{C}_1^{(2)}(q) - \mathcal{C}_1(q)\bigr)\left(-\frac{1}{2} + \frac{i\sqrt{3}}{2}\bigl(g_{3,3}(\omega^2; q) - g_{3,3}(\omega; q)\bigr)\right),$$
   $$\mathcal{C}_2^\star(q) := \mathcal{C}_2(q) + \bigl(\mathcal{C}_2^{(2)}(q) - \mathcal{C}_2(q)\bigr)\left(\frac{1}{2} - \frac{1}{2}\bigl(g_{3,3}(-\omega^2; q) + g_{3,3}(-\omega; q)\bigr)\right),$$
   *which satisfy $\mathcal{C}_j^\star(q) = \mathcal{C}_j(q)$ identically for $|q| < 1$, and outside the unit disc equal the exact canonical false-theta continuations of Lemma P409 (3):*
   $$\mathcal{C}_1^\star(1/q) = \frac{1}{2} + \frac{3}{2} F(q) = \mathcal{C}_1^{\mathrm{cont}}(q), \qquad \mathcal{C}_2^\star(1/q) = \frac{3}{2} - \frac{3}{2} F(q) = \mathcal{C}_2^{\mathrm{cont}}(q) \qquad (|q| < 1).$$

*Proof.* **(1)** Fix $|x| = 1$, $x \ne \pm 1$, so $w := -x^{-1}$ satisfies $|w| = 1$ and $w \ne \pm 1$. Inside $|q| < 1$, we have $|w| = 1 > |q|$, so $g_{3,3}(w; q) = \sum_{n \ge 0} \frac{w^{-n} q^n}{(w; q)_{n+1}}$ converges absolutely; since $H^{(2)}(x; q) - H(x; q) = 0$ by Lemma P408 (1), $H^\star(x; q) = H(x; q)$. Outside $|q| > 1$ (evaluating at $1/q$ with $|q| < 1$), $g_{3,3}(w; 1/q) = \sum_{n \ge 0} \frac{(-1)^{n+1} w^{-2n-1} q^{\binom{n}{2}}}{(w^{-1}; q)_{n+1}}$ converges super-exponentially and equals $\psi_1(w^{-1}; q) = \psi_1(-x; q)$ by BFR Theorem 3.2 `(3.3)` (or `docs/addendum-v286.md` Lemma P405 (1)). By the Remark after BFR Theorem 4.2, $\psi_4(x; q) = x^{-1} - x^{-2} + x^{-3}\psi_1(-x; q)$ (verified directly term-by-term: $x^{-3}\psi_1(-x; q) = x^{-2} - x^{-1}\sum_{n \ge 1}\left(\frac{12}{n}\right)(-x)^{\frac{n-1}{2}} q^{\frac{n^2-1}{24}}$, where $n = 1$ cancels $x^{-1}$ and $n = 6k \mp 1$ gives $x^{3k-2} q^{(3k^2-k)/2}(1 - x q^k)$). Hence
$$-x^{-1} + \frac{1 + x}{x^2}\,\psi_1(-x; q) = -x + x(1 + x)\bigl(x^{-1} - x^{-2} + x^{-3}\psi_1(-x; q)\bigr) = -x + x(1 + x)\,\psi_4(x; q).$$
Multiplying by $H^{(2)}(x; 1/q) - H(x; 1/q) = \frac{(-q; q)_\infty}{(x q, q/x; q)_\infty}$ (Lemma P408 (2)) cancels the entire product term in Theorem 335 (1), leaving $H^\star(x; 1/q) = (1 - x^{-1}) + (1 - x^{-2})\psi_3(x; q)$.

**(2)** Since $H(x; q)$ and $H^{(2)}(x; q)$ are symmetric under $x \leftrightarrow x^{-1}$, averaging $H^\star(x; q)$ over $\{x, x^{-1}\}$ leaves the first factor invariant and replaces the second factor by its average over $\{x, x^{-1}\}$. At $x = -\omega$, $-x^{-1} = \omega^2$ and $(1 + x)/x^2 = (1 - \omega)/\omega^2 = i\sqrt{3}$, giving average $-\frac{1}{2} + \frac{i\sqrt{3}}{2}(g_{3,3}(\omega^2; q) - g_{3,3}(\omega; q))$; at $x = \omega$, $-x^{-1} = -\omega^2$ and $(1 + x)/x^2 = -1$, giving average $\frac{1}{2} - \frac{1}{2}(g_{3,3}(-\omega^2; q) + g_{3,3}(-\omega; q))$. Taking the average of $(1 - x^{-1}) + (1 - x^{-2})\psi_3(x; q)$ over $\{x, x^{-1}\}$ is its real part on $q \in (0, 1)$, computed in the proof of Theorem 335 (2) as $\frac{1}{2} + \frac{3}{2} F(q)$ for $x = -\omega$ and $\frac{3}{2} - \frac{3}{2} F(q)$ for $x = \omega$. $\square$

---

**Corollary 157 (proved, given Lemma P409, Theorems 335–336, and Zwegers Theorem 1.11).** *Let $t > 0$, $q = e^{-t} \to 1^-$.*
1. *(Radial limits and all-orders asymptotic matching at $q \to 1$ for $\mathcal{C}_2$):* Both $\mathcal{C}_2(e^{-t})$ and $\mathcal{C}_2(e^{+t})$ converge to $3$ as $t \to 0^+$. Outside the disc, the $S_4$-obstruction in $\mathcal{C}_2(e^{+t})$ and the companion shift $\mathcal{C}_2^{(2)}(e^{+t}) - \mathcal{C}_2(e^{+t}) = \frac{(q^2; q^2)_\infty}{(q^3; q^3)_\infty}$ are $O(e^{-\pi^2/(36t)})$; inside the disc, $\widehat{\mathcal{C}_2}(i t/(2\pi)) = O(t^{-1/2} e^{-\pi^2/(36t)})$. Consequently, to all orders in $t$,
   $$\mathcal{C}_2(e^{-t}) \sim \frac{3}{2} - \frac{3}{2}\sum_{k=0}^\infty L(-2k, \chi_6)\,\frac{t^k}{k!}, \qquad \mathcal{C}_2(e^{+t}) \sim \mathcal{C}_2^{(2)}(e^{+t}) \sim \mathcal{C}_2^\star(e^{+t}) \sim \frac{3}{2} - \frac{3}{2}\sum_{k=0}^\infty (-1)^k L(-2k, \chi_6)\,\frac{t^k}{k!},$$
   with $L(0, \chi_6) = -1, L(-2, \chi_6) = 2, L(-4, \chi_6) = -22, L(-6, \chi_6) = 602, \dots$, matching term-by-term under $t \mapsto -t$.
2. *(Radial limits and all-orders asymptotic matching at $q \to -1$ for both $\mathcal{C}_1$ and $\mathcal{C}_2$):* As $t \to 0^+$, $\mathcal{C}_1(-e^{\mp t}) \to 1$ and $\mathcal{C}_2(-e^{\mp t}) \to 1$. The outside obstructions are $O(e^{-5\pi^2/(72t)})$ (for $\mathcal{C}_1$) and $O(e^{-\pi^2/(9t)})$ (for $\mathcal{C}_2$), while $\widehat{\mathcal{C}_1}(\frac{1}{2} + i\frac{t}{2\pi})$ and $\widehat{\mathcal{C}_2}(\frac{1}{2} + i\frac{t}{2\pi})$ are $O(t^{-1/2} e^{-\pi^2/(9t)})$. Hence to all orders in $t$,
   $$\mathcal{C}_1(-e^{-t}) \sim \frac{1}{2} + \frac{3}{2}\sum_{k=0}^\infty L(-2k, \chi_3)\,\frac{t^k}{k!}, \qquad \mathcal{C}_1(-e^{+t}) \sim \mathcal{C}_1^{(2)}(-e^{+t}) \sim \mathcal{C}_1^\star(-e^{+t}) \sim \frac{1}{2} + \frac{3}{2}\sum_{k=0}^\infty (-1)^k L(-2k, \chi_3)\,\frac{t^k}{k!},$$
   and $\mathcal{C}_2(-e^{\mp t}) \sim 2 - \mathcal{C}_1(-e^{\mp t})$, with $L(0, \chi_3) = \frac{1}{3}, L(-2, \chi_3) = -\frac{2}{9}, L(-4, \chi_3) = \frac{2}{3}, L(-6, \chi_3) = -\frac{14}{3}, \dots$.
3. *(Contrasting exponential growth of $\mathcal{C}_1$ at $q \to 1$):* As $t \to 0^+$,
   $$\mathcal{C}_1(e^{-t}) = \sqrt{\frac{3\pi}{t}}\,e^{\frac{\pi^2}{36t}}\bigl(1 + O(t^{1/2} e^{-\frac{\pi^2}{36t}})\bigr), \qquad \mathcal{C}_1(e^{+t}) = \frac{1}{2\sqrt{2}}\,e^{\frac{5\pi^2}{36t}}\bigl(1 + O(t)\bigr),$$
   $$\mathcal{C}_1^{(2)}(e^{+t}) = \frac{3}{2\sqrt{2}}\,e^{\frac{5\pi^2}{36t}}\bigl(1 + O(t)\bigr), \qquad \mathcal{C}_1^\star(e^{+t}) = \mathcal{C}_1^{\mathrm{cont}}(e^{-t}) \longrightarrow -1.$$

*Proof.* **(1)** For every $q \in (0, 1)$ and $k \ge 1$, $0 < \frac{1 - q^{2k}}{1 - q^{3k}} = \frac{1 + q^k}{1 + q^k + q^{2k}} < \frac{2}{3}$ (since $(1 - q^k)(1 + 2q^k) > 0$), so both $\mathcal{C}_2(q)$ and $\mathcal{C}_2(1/q)$ are dominated termwise by $\sum_{n \ge 0} (2/3)^n = 3$ and tend to $3$ as $q \to 1^-$. From Dedekind's $\eta$-transformation, $\frac{(q^2; q^2)_\infty}{(q^3; q^3)_\infty} \sim \sqrt{\frac{3}{2}}\,e^{-\frac{\pi^2}{36t}}$ as $t \to 0^+$, while $\Psi_3(e^{-t}) \to L(0, \chi_{-3,6}) = \frac{2}{3}$ is $O(1)$; hence $\mathcal{C}_2(e^{+t}) - \mathcal{C}_2^\star(e^{+t}) = O(e^{-\pi^2/(36t)})$ and $\mathcal{C}_2^{(2)}(e^{+t}) - \mathcal{C}_2(e^{+t}) = O(e^{-\pi^2/(36t)})$. For the pure false theta $\mathcal{C}_2^\star(e^{+t}) = \frac{3}{2} - \frac{3}{2}\sum_{n \ge 1} \chi_6(n) e^{-n^2 t}$, standard Euler–Maclaurin / Mellin asymptotics gives $\sum_{n \ge 1} \chi_6(n) e^{-n^2 t} \sim \sum_{k \ge 0} (-1)^k L(-2k, \chi_6)\frac{t^k}{k!}$.

Inside the disc, put $\tau = i y$ ($t = 2\pi y$) and $\tau' = -\frac{1}{2\tau} = \frac{i}{2y}$, $q' = e^{2\pi i \tau'} = e^{-2\pi^2/t}$. By Zwegers Theorem 1.11 (2),
$$q^{-1/4}\widehat{\mu}(u, \tau; 2\tau) = -\frac{e^{-\pi i u}}{\sqrt{2y}}\,q'^{-u^2/2}\,\widehat{\mu}(-u\tau', \tfrac{1}{2}; \tau').$$
Expanding $\mu(-u\tau', \frac{1}{2}; \tau')$ and $R(-u\tau' - \frac{1}{2}; \tau')$ in $q'$ for $u \in \{\frac{1}{3}, \frac{2}{3}\}$: the leading $n = 0$ term in $\mu$ has exponent $-\frac{u^2}{2} - \frac{u}{2} - \frac{1}{8} + u = -\frac{1}{2}(u - \frac{1}{2})^2 = -\frac{1}{72}$ (so $q'^{-1/72} = e^{+\pi^2/(36t)}$), matching the modular eta quotient $\frac{(-q)_\infty(q^2)_\infty^3}{(q)_\infty(q^6)_\infty} \sim \frac{1}{2}\sqrt{\frac{3\pi}{t}}\,e^{+\pi^2/(36t)}$ in $\mathcal{C}_1 + \mathcal{C}_2 - 2$; the next holomorphic term has exponent $\ge +\frac{1}{72}$ and the leading non-holomorphic term in $R$ has decay $q'^{+1/72} = e^{-\pi^2/(36t)}$. Since $\mathcal{C}_2(e^{-t}) = O(1)$ and $\mathcal{R}_D(iy) = O(1)$, the $q'^{-1/72}$ coefficient of $\widehat{\mathcal{C}_2}(iy)$ vanishes identically, leaving $\widehat{\mathcal{C}_2}(iy) = O(t^{-1/2} e^{-\pi^2/(36t)})$.

Now write $\mathcal{C}_2(e^{-t}) = \frac{3}{2} + \frac{1}{2}(\mathcal{R}_D(iy) - 1) + O(t^{-1/2} e^{-\pi^2/(36t)})$ and use the Eichler integral of Lemma P409 (3):
$$\mathcal{R}_D(iy) - 1 = -3\sqrt{2}\int_y^\infty \frac{g(is)}{\sqrt{s + y}}\,ds.$$
Because $g(z) = \sum_{n \ge 1} \chi_6(n) n\, e^{2\pi i n^2 z}$ is a weight-$\frac{3}{2}$ cusp form (linear combination of level-$12$ and level-$48$ unary theta cusp forms), $g(is) = O(s^{-3/2} e^{-c/s})$ as $s \to 0^+$ and $O(e^{-2\pi s})$ as $s \to \infty$. Hence $\int_0^y g(is)(s + y)^{-1/2}\,ds = O(e^{-c/y})$, and expanding $(s + y)^{-1/2} = \sum_{k < K} \binom{-1/2}{k} y^k s^{-k-1/2} + O(y^K s^{-K-1/2})$ in $\int_0^\infty$ gives, via analytic continuation of the Mellin integral $\int_0^\infty g(is) s^{\alpha - 1}\,ds = (2\pi)^{-\alpha}\Gamma(\alpha) L(2\alpha - 1, \chi_6)$ to $\alpha = \frac{1}{2} - k$ (justified by $k$-fold integration by parts since $g(is)$ vanishes to infinite order at $0$ and $\infty$) and Euler's reflection formula $\Gamma(\frac{1}{2} + k)\Gamma(\frac{1}{2} - k) = (-1)^k\pi$:
$$\mathcal{R}_D(iy) - 1 \sim -3\sqrt{2}\sum_{k=0}^\infty \frac{(-1)^k\Gamma(k + \frac{1}{2})}{k!\,\sqrt{\pi}}\,\frac{\Gamma(\frac{1}{2} - k)}{\sqrt{2\pi}}\,L(-2k, \chi_6)\,(2\pi y)^k = -3\sum_{k=0}^\infty L(-2k, \chi_6)\,\frac{t^k}{k!}.$$
Inserting this into $\mathcal{C}_2(e^{-t}) = \frac{3}{2} + \frac{1}{2}(\mathcal{R}_D(iy) - 1) + O(t^{-1/2} e^{-\pi^2/(36t)})$ proves (1).

**(2)** At $q = -e^{-t}$, the modular eta quotient in $\mathcal{C}_1 + \mathcal{C}_2 - 2$ equals $2\frac{(e^{-2t}; e^{-2t})_\infty^3}{\vartheta_3(e^{-t})(e^{-6t}; e^{-6t})_\infty} = O(t^{-1/2} e^{-2\pi^2/(9t)})$; the outside product prefactors satisfy $\frac{(e^{-t}; -e^{-t})_\infty^2}{(e^{-3t}; -e^{-3t})_\infty} = O(e^{-5\pi^2/(72t)})$ (since $(e^{-t}; -e^{-t})_\infty = (e^{-t}; e^{-2t})_\infty (-e^{-2t}; e^{-2t})_\infty \sim e^{-\pi^2/(24t)}$) and $\frac{(e^{-2t}; e^{-2t})_\infty}{(-e^{-3t}; -e^{-3t})_\infty} = O(e^{-\pi^2/(9t)})$. Since every $n \ge 1$ term of $\mathcal{C}_1(-e^{\mp t})$ vanishes at $q = -1$, $\mathcal{C}_1(-e^{\mp t}) \to 1$, hence $\mathcal{C}_2(-e^{\mp t}) \to 1$ as well. For $\tau = \frac{1}{2} + i y$, replacing $g(is)$ by $g(\frac{1}{2} + is) = -\sum_{n \ge 1} \chi_3(n) n\, e^{-2\pi n^2 s}$ in the identical Eichler-integral expansion yields $\mathcal{R}_D(\frac{1}{2} + iy) - 1 \sim +3\sum_{k=0}^\infty L(-2k, \chi_3)\frac{t^k}{k!}$, while $\widehat{\mathcal{C}_1}(\frac{1}{2} + iy), \widehat{\mathcal{C}_2}(\frac{1}{2} + iy) = O(t^{-1/2} e^{-\pi^2/(9t)})$ by Zwegers' transformation at the cusp $\frac{1}{2}$ (note $\tau_2 = 1 + 2iy$ transforms under $T^{-1}S$ with $q' = e^{-2\pi^2/t}$ and $(2\tau - 1)^{-1} = \frac{1}{2iy}$). This proves (2).

**(3)** From Lemma P409 (2) and (1) above, $\mathcal{C}_1(e^{-t}) = 2 + 2\frac{(-q)_\infty(q^2)_\infty^3}{(q)_\infty(q^6)_\infty} - \mathcal{C}_2(e^{-t})$. Applying Dedekind's $\eta$-transformation, $\frac{(-q)_\infty}{(q)_\infty} = \frac{1}{\vartheta_4(e^{-t})} \sim \frac{1}{2}\sqrt{\frac{t}{\pi}}\,e^{\frac{\pi^2}{4t}}$ and $\frac{(q^2)_\infty^3}{(q^6)_\infty} \sim \sqrt{3}\,\frac{\pi}{t}\,e^{-\frac{2\pi^2}{9t}}$, whose product times $2$ is $\sqrt{\frac{3\pi}{t}}\,e^{\frac{\pi^2}{36t}}$ (with relative error $O(t^{1/2} e^{-\pi^2/(36t)})$ from the $O(1)$ remainder $2 - \mathcal{C}_2(e^{-t})$). Outside the disc, Theorem 335 (2) gives $\mathcal{C}_1(e^{+t}) = \frac{1}{2} + \frac{3}{2} F(e^{-t}) + \frac{1}{2}\frac{(-q)_\infty^2}{(-q^3)_\infty}(3\Psi_4(e^{-t}) - 2)$. Here $(-q; q)_\infty = \frac{(q^2; q^2)_\infty}{(q; q)_\infty} \sim \frac{1}{\sqrt{2}}\,e^{\frac{\pi^2}{12t}}(1 + O(t))$, so $\frac{(-q)_\infty^2}{(-q^3)_\infty} \sim \frac{1}{\sqrt{2}}\,e^{\frac{5\pi^2}{36t}}(1 + O(t))$, while $\Psi_4(e^{-t}) = L(0, \chi_{-4,6}) + O(t) = 1 + O(t)$, giving $3\Psi_4(e^{-t}) - 2 = 1 + O(t)$ and $\mathcal{C}_1(e^{+t}) = \frac{1}{2\sqrt{2}}\,e^{\frac{5\pi^2}{36t}}(1 + O(t))$. Adding $+\frac{(-q)_\infty^2}{(-q^3)_\infty}$ multiplies the leading constant by $3$ for $\mathcal{C}_1^{(2)}(e^{+t})$, while $\mathcal{C}_1^\star(e^{+t}) = \frac{1}{2} + \frac{3}{2} F(e^{-t}) \to \frac{1}{2} + \frac{3}{2} L(0, \chi_6) = -1$. $\square$

---

## 4. Verification summary

All results are verified by `psi_star/v288/verify_g2_census_outside.py` (`psi_star/v288/run_log.txt`, 19 s, 45 dps + exact $\mathbb{Z}[[q]]$ through $q^{120}$):
- **Check 1 (Lemma P408 and BFR Theorem 4.2):** All nine identities (inside $H = H^{(2)}$, telescoping boundary correction for $H(x; 1/q)$, exact product shifts $H^{(2)} - H$ and $g_{2,2} - g_{2,1}$, BFR `(4.6)`, `(4.7)`, remark on $\psi_4$, and Theorem 335 (1)) hold at two generic complex pairs $(x, q)$ and at $x = \pm\omega$ with max error `2.050e-45`.
- **Check 2 (Theorem 335):** All identities for $\mathcal{C}_1(1/q)$, $\mathcal{C}_2(1/q)$, $\mathcal{C}_1^{(2)}$, $\mathcal{C}_2^{(2)}$, the character vs. pentagonal-tail forms of $\Psi_3, \Psi_4$, and the cubic theta identity of part (3) hold **identically in $\mathbb{Z}[[q]]$ through $q^{120}$**.
- **Check 3 (Lemma P409):** $\mathcal{C}_1(q) + \mathcal{C}_2(q) = 2 + 2\frac{(-q;q)_\infty(q^2;q^2)_\infty^3}{(q;q)_\infty(q^6;q^6)_\infty}$ holds **identically in $\mathbb{Z}[[q]]$ through $q^{120}$**; McIntosh's Appell–Lerch identity holds to `9.909e-46`, $H(x) + H(-x)$ to `4.294e-45`, $\mathcal{C}_1 - \mathcal{C}_2 = 2i q^{-1/4}(\mu(\frac{2}{3}, \tau; 2\tau) - \mu(\frac{1}{3}, \tau; 2\tau))$ to `3.019e-46`, $\mathcal{R}_D$ vs. $-q^{-1/4}(R(\frac{2}{3}-\tau; 2\tau) - R(\frac{1}{3}-\tau; 2\tau))$ to `2.463e-46`, and the Eichler integral representation of $\mathcal{R}_D - 1$ to `4.685e-47`.
- **Check 4 (Theorem 336):** $H^\star(x; q)$ matches $H(x; q)$ inside and $(1 - x^{-1}) + (1 - x^{-2})\psi_3(x; q)$ outside at generic $|x| = 1$ and $x = \pm\omega$ to $\le 2.193 \times 10^{-45}$; $\mathcal{C}_1^\star$ and $\mathcal{C}_2^\star$ match $\mathcal{C}_j$ inside and $\mathcal{C}_j^{\mathrm{cont}}$ outside to `1.891e-45` and `3.531e-46`.
- **Check 5 (Corollary 157):** At $t = 0.005$, the 6-term Bernoulli asymptotic expansions agree to `8.85e-09` ($\mathcal{C}_2(e^{-t})$), `1.13e-08` ($\mathcal{C}_2(e^{+t})$), and `1.17e-12` / `1.24e-12` ($\mathcal{C}_1(-e^{\mp t}), \mathcal{C}_2(-e^{\mp t})$); at $t = 0.02$, the ratios $\mathcal{C}_1(e^{-t})/(\sqrt{3\pi/t}\,e^{\pi^2/(36t)}) = 0.99999995$, $\mathcal{C}_1(e^{+t})/(\frac{1}{2\sqrt{2}}e^{5\pi^2/(36t)}) = 1.0144$, and $\mathcal{C}_1^{(2)}(e^{+t})/(\frac{3}{2\sqrt{2}}e^{5\pi^2/(36t)}) = 1.0042$; at $y = 0.015$, $-t\log|\widehat{\mathcal{C}_2}(iy)| = 0.2662 \to \frac{\pi^2}{36} = 0.2742$ and $-t\log|\widehat{\mathcal{C}_{1,2}}(\frac{1}{2} + iy)| = 1.1491 \to \frac{\pi^2}{9} = 1.0966$.

---

## 5. Open items and scope notes

- **Independent check:** None of the proofs here has yet been checked by a second instance. Points worth independent verification: (i) the $q \mapsto 1/q$ boundary term in Lemma P408 (2) and the exact product difference $H^{(2)} - H$; (ii) the signs and constants of $\mathcal{C}_1(1/q), \mathcal{C}_2(1/q)$ in Theorem 335 (2) against direct summation of the defining series at $|q| > 1$; (iii) the Zwegers completion $\mathcal{R}_D(\tau)$ and the cusp-$\frac{1}{2}$ decay bound in Corollary 157 (2); (iv) checking whether the modular sum $\mathcal{C}_1(q) + \mathcal{C}_2(q) = 2 + 2\frac{(-q;q)_\infty(q^2;q^2)_\infty^3}{(q;q)_\infty(q^6;q^6)_\infty}$ or the exact difference $g_{2,2}(w; 1/q) - g_{2,1}(w; 1/q) = \frac{(-q;q)_\infty}{(w, q/w; q)_\infty}$ is printed in Gordon–McIntosh (2012) or Bringmann–Folsom–Rhoades follow-ups.
- **Closure of `open-questions.md` line 31:** This addendum settles the outside-the-disc values of both $g_2$ census hits from Bringmann–Folsom–Rhoades Theorem 4.2, together with their modular/mock-modular decomposition and pure-false-theta convergent-both-sides realizations.
