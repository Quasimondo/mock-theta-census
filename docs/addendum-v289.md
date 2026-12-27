# Mock theta search: addendum v289 (resolving `v277` §5 items 3 and 4: Cohen's $\sigma$ at $e(-h/N)$ for all $N$ — even and odd — and all coprime $h \ge 1$ to all orders, directly from Cohen's Maass form via the Fricke involution law)

Session of 27 Dec 2026 (Gemini Neon with Mario Klingemann). Resolves items 3 and 4 of `docs/addendum-v277.md` §5: derives the Fricke involution law $f(-1/(2z)) + \sqrt{2}\,z\,f(-z) = H_{W_2}(z)$ directly from Cohen's Maass form $u(z)$ (explaining the shape noticed in `v277` §4 Remark 2), and applies it to prove the all-orders asymptotic expansion of Cohen's $\sigma(e(-h/N))$ for **every** integer $N \ge 1$ (even and odd) and **every** coprime $h \ge 1$, together with exact Artin $L$-values, explicit Gevrey-1 remainder bounds, and non-vanishing of the leading coefficients.

**Script of the author:** `psi_star/v289/verify_cohen_sigma_all_roots.py`, log `psi_star/v289/run_log.txt`. **Not yet checked by a second instance.**

**Searched first:** `docs/addendum-v277.md` (especially §4 Remarks 2 and 5, §5 items 3 and 4), Zagier (*Quantum Modular Forms*, `papers/Clay_cmip011_QuantaOfMaths.pdf`, Example 1, pp. 661–665, eqs. `(4)–(14)`), Cohen (1988, `papers/Cohen_InventMath91_1988.pdf`), and Li–Ngo–Rhoades (`papers/1311.3043v1.pdf`, §1). Prior results: `docs/addendum-v277.md` (Theorem 309, Corollary 144; checked and formalised in Lean) proved $\sigma(e(-1/N)) = -\sqrt{2}\,N\,e(-N/48 + 1/(24N)) + \widehat{\sigma}_J(2\pi i/N) + O_J(N^{-J})$ for even $N$ by splitting Cohen's terminating sum at $M = N/2$ and using `v193` Corollary 54 (b), leaving odd $N$, general $e(-h/N)$ ($h > 1$), and a derivation from Cohen's Maass form open; Zagier (2010, Example 1, Proposition `(11)`) proved the $\Gamma_0(2)$ quantum modularity of $f(x) = e(x/24)\sigma(e(x))$ via the Lewis–Zagier Green's-form integral `(13)`.

Labels: **proved** (a complete proof is written here; nobody else has checked it), **proved, given …** (complete once the named results are granted), **classical**, **verified** (exact rational or high-precision numerical verification).

**Notation.** As in `docs/addendum-v277.md` and Zagier (2010, Example 1): $e(x) := e^{2\pi i x}$, $(x; q)_n := \prod_{k=0}^{n-1}(1 - x q^k)$.
- Cohen's two $q$-series (`Zagier (6)`, `(8)`): for $|q| < 1$,
  $$\sigma(q) := \sum_{n=0}^\infty \frac{q^{n(n+1)/2}}{(-q; q)_n} = 1 + \sum_{n=0}^\infty (-1)^n q^{n+1}(q; q)_n, \qquad \sigma^*(q) := 2\sum_{n=1}^\infty \frac{(-1)^n q^{n^2}}{(q; q^2)_n} = -2\sum_{n=0}^\infty q^{n+1}(q^2; q^2)_n.$$
  At any root of unity $\zeta$ of order $q \ge 1$, the right-hand sums terminate and satisfy $\sigma(\zeta) = 2\sum_{n=0}^{q-1}(-1)^n (\zeta; \zeta)_n = -\sigma^*(\zeta^{-1})$ (`Zagier (9)`).
- Fourier coefficients $T(n)$ ($n \in 24\mathbb{Z} + 1$) and Cohen's Maass form (`Cohen 1988`; `Zagier (6)–(7)`):
  $$q\,\sigma(q^{24}) = \sum_{\substack{n > 0 \\ n \equiv 1 \pmod{24}}} T(n)\,q^n, \qquad q^{-1}\sigma^*(q^{24}) = \sum_{\substack{n < 0 \\ n \equiv 1 \pmod{24}}} T(n)\,q^{|n|},$$
  $$u(\tau) := \sqrt{y}\sum_{n \in 24\mathbb{Z} + 1} T(n)\,K_0\!\left(\frac{\pi|n|y}{12}\right) e^{\frac{\pi i n x}{12}} \qquad (\tau = x + i y \in \mathbb{H}),$$
  which is a Maass cusp form of eigenvalue $\frac{1}{4}$ ($\Delta u = -y^2(u_{xx} + u_{yy}) = \frac{1}{4} u$) satisfying $u(\tau + 1) = e(1/24)\,u(\tau)$, $u(-\bar\tau) = \overline{u(\tau)}$, and the Fricke symmetry $u(-1/(2\tau)) = \overline{u(\tau)}$.
- The piecewise holomorphic function $f : \mathbb{H} \cup \mathbb{H}_- \cup \mathbb{Q} \to \mathbb{C}$ (`Zagier (10)`, `(12)`):
  $$f(z) := \begin{cases} q^{1/24}\sigma(q) = \sum_{n > 0} T(n)\,e^{\frac{\pi i n z}{12}} & (z \in \mathbb{H}), \\ -q^{1/24}\sigma^*(q^{-1}) = -\sum_{n < 0} T(n)\,e^{\frac{\pi i n z}{12}} & (z \in \mathbb{H}_-), \\ e(x/24)\,\sigma(e(x)) & (z = x \in \mathbb{Q}), \end{cases} \qquad (q = e(z)).$$
- Formal power series at $q = 1$:
  $$\widehat{\sigma}(t) := 2\sum_{n=0}^\infty (-1)^n (e^{-t}; e^{-t})_n = \sum_{m=0}^\infty s_m t^m = 2 - 2t + 5t^2 - \frac{55}{3}t^3 + \frac{1073}{12}t^4 - \frac{32671}{60}t^5 + \cdots \in \mathbb{Q}[[t]],$$
  $$\widehat{f}(t) := e^{-t/24}\widehat{\sigma}(t) = \sum_{m=0}^\infty \widehat{f}_m t^m = 2 - \frac{25}{12}t + \frac{2929}{576}t^2 - \frac{769033}{41472}t^3 + \cdots \in \mathbb{Q}[[t]],$$
  with truncations $\widehat{\sigma}_J(t) := \sum_{m < J} s_m t^m$ and $\widehat{f}_J(t) := \sum_{m < J} \widehat{f}_m t^m$.
- Signed and unsigned Dirichlet series of Cohen's Maass form:
  $$L_{\mathrm{even}}(s) := \sum_{n \in 24\mathbb{Z} + 1} \frac{T(n)}{|n|^s}, \qquad L_{\mathrm{odd}}(s) := \sum_{n \in 24\mathbb{Z} + 1} \frac{\operatorname{sgn}(n)\,T(n)}{|n|^s}, \qquad L_{|T|}(s) := \sum_{n \in 24\mathbb{Z} + 1} \frac{|T(n)|}{|n|^s}.$$

---

## 0. Summary

1. **Exact Fricke involution law directly from Cohen's Maass form (Lemma P410; proved, given Cohen 1988 and radial limits of $f$ at $\mathbb{Q}$; §1).**
   A 5-line Hankel-loop proof pins down the exact normalization $-\frac{2}{\pi}$ and $+\frac{2}{\pi}$ of the Lewis–Zagier Green's-form integral (`Zagier (13)`), and applying the Fricke involution $W_2(\tau) = -\frac{1}{2\tau}$ together with $u(W_2\tau) = \overline{u(\tau)} = u(-\bar\tau)$ yields the exact identity
   $$f\!\left(-\frac{1}{2z}\right) + \sqrt{2}\,z\,f(-z) = H_{W_2}(z) := \frac{\sqrt{2}\,z}{\pi}\int_0^\infty \left(\frac{\sqrt{t}}{\sqrt{z^2 + t^2}}\,\frac{u_x(i t)}{i} - i\,\frac{z\sqrt{t}}{(z^2 + t^2)^{3/2}}\,u(i t)\right) dt$$
   for all $z \in \mathbb{H} \cup \mathbb{H}_-$ with $\operatorname{Re} z > 0$, and on taking the vertical limit $z \to x \in \mathbb{Q}_{>0}$ (with $f(-x) = \overline{f(x)}$),
   $$f\!\left(-\frac{1}{2x}\right) + \sqrt{2}\,x\,\overline{f(x)} = H_{W_2}(x) \qquad \text{for every } x \in \mathbb{Q}_{>0}.$$
   This answers `v277` §5 item 4 directly: the shape $f(-1/N) = -(N/\sqrt{2})\,\overline{f(N/2)} + \widehat{f}(2\pi i/N) + O(N^{-J})$ is literally the specialization $x = N/2$ of this exact Fricke identity.
2. **All-orders asymptotic expansion, explicit Gevrey-1 remainder bound, and critical Artin $L$-values (Lemma P411; proved, given Lemma P410; §2).**
   Deforming the integration ray $w = i t$ to $\Gamma_{2\pi/3} = \{s e^{2\pi i/3} : s > 0\}$ extends $H_{W_2}(z)$ holomorphically across $i\mathbb{R}_{>0}$ to $-\frac{\pi}{2} < \arg z < \frac{2\pi}{3}$; evaluating the Fricke law at $z = \frac{\pi i}{t}$ ($t > 0$ real, where $f(-z) = O(e^{-23\pi^2/(12t)})$ and $e^{-t/24}\sigma(e^{-t}) \sim \widehat{f}(t)$ by a 1-line real-$t$ bound) identifies every moment of $H_{W_2}(z)$ with $\widehat{f}_m(\pi i)^m$. Consequently:
   - for **every** $x > 0$ and **every** $K \ge 1$, the non-asymptotic Gevrey-1 bound holds:
     $$\left|H_{W_2}(x) - \widehat{f}_{2K}\!\left(\frac{\pi i}{x}\right)\right| \le \sqrt{2}\,(2K)!\left(\frac{12}{\pi x}\right)^{2K}\frac{12}{\pi^2}\left(L_{|T|}(2K+1) + \frac{12(2K+1)}{\pi x}\,L_{|T|}(2K+2)\right),$$
     whose leading factor matches the first neglected term up to $L_{|T|}(2K+1) = 1 + O(23^{-2K-1})$;
   - the critical $L$-values of Cohen's Maass form are given in closed form by the rational coefficients $\widehat{f}_m$:
     $$L_{\mathrm{odd}}(2k + 1) = \frac{\pi^{4k+2}}{\sqrt{2}\cdot 12^{2k+1}\,(2k)!}\,\widehat{f}_{2k}, \qquad L_{\mathrm{even}}(2k + 2) = -\frac{\pi^{4k+4}}{\sqrt{2}\cdot 12^{2k+2}\,(2k+1)!}\,\widehat{f}_{2k+1} \qquad (k \ge 0),$$
     yielding the exact large-order law $\widehat{f}_m = (-1)^m\sqrt{2}\,m!\left(\frac{12}{\pi^2}\right)^{m+1}\bigl(1 + O(23^{-m})\bigr)$.
3. **Cohen's $\sigma$ at $e(-h/N)$ for ALL $N$ (even and odd) and ALL coprime $h \ge 1$ (Theorem 337; proved, given Lemmas P410–P411; §3).**
   Setting $x = \frac{N}{2h}$ in Lemmas P410–P411 proves that for **every** $N \ge 1$ (even or odd), **every** $h \ge 1$ with $\gcd(h, N) = 1$, and **every** $J \ge 0$ (writing $N = 2h q + r$, $0 \le r < 2h$),
   $$\sigma\!\left(e\!\left(-\frac{h}{N}\right)\right) = -\frac{N}{h\sqrt{2}}\,\overline{f\!\left(\frac{r}{2h}\right)}\,e\!\left(-\frac{N - r}{48h} + \frac{h}{24N}\right) + \widehat{\sigma}_J\!\left(\frac{2\pi i h}{N}\right) + O_J\!\left(\left(\frac{h}{N}\right)^J\right)$$
   with an explicit constant depending only on $J$. In particular, for $h = 1$ and **every** $N \ge 1$ (unifying even $N$ of `v277` Theorem 309 with odd $N$, where $f(\frac{1}{2}) = -2\,e(\frac{1}{48})$ flips the sign):
   $$\sigma\!\left(e\!\left(-\frac{1}{N}\right)\right) = (-1)^{N+1}\sqrt{2}\,N\,e\!\left(-\frac{N}{48} + \frac{1}{24N}\right) + \widehat{\sigma}_J\!\left(\frac{2\pi i}{N}\right) + O_J(N^{-J}).$$
4. **Non-vanishing of the leading constant and general-$h$ `v187` sum (Corollary 158; proved, given Theorem 337; §3).**
   Whenever the reduced denominator $d = \frac{2h}{\gcd(r, 2h)}$ is a prime power $p^a$, $\frac{1}{2}\sigma(\zeta) \equiv 1 \pmod{1 - \zeta}$ in $\mathbb{Z}[\zeta]$ forces $f(r/(2h)) \ne 0$ unconditionally (covering all $h = 1, 2, 4, 8, \dots$ and all $h = p^a$ at even $N$); direct evaluation further verifies $\min_{1 \le q \le 100, \gcd(p, q)=1}|\sigma(e(p/q))| = 2$, so the $O(N)$ main term is nonzero for every $1 \le h \le 50$. At every primitive root $\zeta = e(-h/N)$ of even order $N = 2M$, Cohen's Remark 4.6 immediately extends `v277` Corollary 144 (a) for $\sum_{i < M}(-\zeta; \zeta)_i = -\frac{1}{2}\sigma(\zeta)$ to all coprime $h \ge 1$.

---

## 1. The exact Fricke involution law from Cohen's Maass form

Let $[u, v] := u_\tau v\,d\tau + u v_{\bar\tau}\,d\bar\tau$ be the Lewis–Zagier Green's 1-form on $\mathbb{H}$. For any two smooth functions $u, v$ on $\mathbb{H}$,
$$d[u, v] = \bigl(u v_{\tau\bar\tau} - u_{\tau\bar\tau} v\bigr)\,d\tau \wedge d\bar\tau = \frac{1}{4y^2}\bigl(v\Delta u - u\Delta v\bigr)\,d\tau \wedge d\bar\tau,$$
so $[u, v]$ is closed whenever $(\Delta - \lambda)u = (\Delta - \lambda)v = 0$. For $z \in \mathbb{H} \cup \mathbb{H}_-$, define $r_z(\tau) := \left(\frac{\operatorname{Im}\tau}{(\tau - z)(\bar\tau - z)}\right)^{1/2}$, choosing the continuous branch on $\mathbb{H} \setminus (\{z + i t : t \le 0\} \cup \{\bar z + i t : t \le 0\})$ that is positive on the vertical ray above $z$ (if $z \in \mathbb{H}$) or above $\bar z$ (if $z \in \mathbb{H}_-$). Since $r_x(\tau) = (\operatorname{Im}(-\frac{1}{\tau - x}))^{1/2}$ is the $s = \frac{1}{2}$ Poisson kernel for $x \in \mathbb{R}$, $(\Delta - \frac{1}{4}) r_z = 0$ holds for all $z \in \mathbb{C} \setminus \{\tau, \bar\tau\}$ by analyticity in $z$.

**Lemma P410 (proved, given Cohen 1988 and radial limits of $f$ at $\mathbb{Q}$).**
1. *(Normalized Lewis–Zagier Green's-form integral):* For every $z \in \mathbb{H}$ and $z' \in \mathbb{H}_-$,
   $$f(z) = -\frac{2}{\pi}\int_z^{i\infty} [u(\tau), r_z(\tau)], \qquad f(z') = +\frac{2}{\pi}\int_{\overline{z'}}^{i\infty} [r_{z'}(\tau), u(\tau)],$$
   where the integrals are taken along any paths in $\mathbb{H}$ to $i\infty$ not crossing the branch cuts.
2. *(Exact Fricke involution identity):* For every $z \in \mathbb{H} \cup \mathbb{H}_-$ with $\operatorname{Re} z > 0$,
   $$f\!\left(-\frac{1}{2z}\right) + \sqrt{2}\,z\,f(-z) = H_{W_2}(z) := \frac{\sqrt{2}\,z}{\pi}\int_0^\infty \left(\frac{\sqrt{t}}{\sqrt{z^2 + t^2}}\,\frac{u_x(i t)}{i} - i\,\frac{z\sqrt{t}}{(z^2 + t^2)^{3/2}}\,u(i t)\right) dt,$$
   where $\sqrt{z^2 + t^2}$ denotes the principal branch ($\operatorname{Re}\sqrt{z^2 + t^2} > 0$).
3. *(Extension to $\mathbb{Q}_{>0}$):* For every positive rational $x \in \mathbb{Q}_{>0}$,
   $$f\!\left(-\frac{1}{2x}\right) + \sqrt{2}\,x\,\overline{f(x)} = H_{W_2}(x).$$

*Proof.* **(1)** Fix $\alpha > 0$, $\varepsilon \in \{+1, -1\}$, and a single Fourier–Bessel mode $u_{\alpha,\varepsilon}(x + i y) := \sqrt{y}\,K_0(\alpha y) e^{i\varepsilon\alpha x}$ (which satisfies $(\Delta - \frac{1}{4}) u_{\alpha,\varepsilon} = 0$). For $z \in \mathbb{H}$, write $r_z(\tau) = (\tau - z)^{-1/2} \left(\frac{\tau - \bar\tau}{2i(\bar\tau - z)}\right)^{1/2}$; near $\tau = z$, the factor $(\tau - z)^{-1/2}$ is holomorphic in $\tau$, so both $r_z(\tau)$ and $(r_z)_{\bar\tau}(\tau)$ are $O(|\tau - z|^{-1/2})$ (integrable at $z$). Because going once counterclockwise around $\tau = z$ negates $r_z(\tau)$, collapsing a keyhole contour $\gamma_0$ from $i\infty$ around $z$ and back to $i\infty$ gives
$$g_{\alpha,\varepsilon}(z) := -\frac{2}{\pi}\int_z^{i\infty} [u_{\alpha,\varepsilon}(\tau), r_z(\tau)] = -\frac{1}{\pi}\int_{\gamma_0} [u_{\alpha,\varepsilon}(\tau), r_z(\tau)],$$
since the small circle of radius $\rho$ around $z$ contributes $O(\rho^{1/2}) \to 0$. Keeping $\gamma_0$ fixed for $z$ in a small disc inside $\gamma_0$, the integrand is holomorphic in $z$ uniformly on $\gamma_0$ (as $\partial_{\bar z} r_z = 0$), so $g_{\alpha,\varepsilon}$ is holomorphic on $\mathbb{H}$. By translation in $x$, $g_{\alpha,\varepsilon}(z + t) = e^{i\varepsilon\alpha t} g_{\alpha,\varepsilon}(z)$ for all $t \in \mathbb{R}$, hence $g_{\alpha,\varepsilon}(z) = C_{\alpha,\varepsilon} e^{i\varepsilon\alpha z}$ for some constant $C_{\alpha,\varepsilon}$. Along $\tau = i y$ ($y > y_0 > 0$), $r_{i y_0}(i y) = \sqrt{\frac{y}{y^2 - y_0^2}}$ and $\partial_{\bar\tau}\log r_{i y_0}(i y) = \frac{i(y_0 - y)}{4 y(y + y_0)}$, so
$$g_{\alpha,\varepsilon}(i y_0) = -\frac{2}{\pi}\int_{y_0}^\infty \left[-\frac{1}{2}\bigl(\varepsilon\alpha u_{\alpha,\varepsilon}(iy) - u_{\alpha,\varepsilon}'(iy)\bigr) + \frac{y_0 - y}{4 y(y + y_0)}\,u_{\alpha,\varepsilon}(iy)\right]\sqrt{\frac{y}{y^2 - y_0^2}}\,dy.$$
As $y_0 \to +\infty$, $u_{\alpha,\varepsilon}(i y) = \sqrt{\frac{\pi}{2\alpha}}\,e^{-\alpha y}(1 + O(y^{-1}))$ and $u_{\alpha,\varepsilon}'(i y) = -\alpha u_{\alpha,\varepsilon}(i y)(1 + O(y^{-1}))$. Thus $g_{\alpha,\varepsilon}(i y_0) = O(e^{-\alpha y_0})$: for $\varepsilon = -1$, $|e^{-i\alpha(i y_0)}| = e^{+\alpha y_0} \to \infty$ forces $C_{\alpha,-1} = 0$; for $\varepsilon = +1$, substituting $y = y_0 + s$ gives
$$g_{\alpha,+1}(i y_0) \sim \frac{2}{\pi}\int_0^\infty \alpha\sqrt{\frac{\pi}{2\alpha}}\,e^{-\alpha(y_0 + s)}\frac{ds}{\sqrt{2s}} = \frac{\sqrt{\alpha}}{\sqrt{\pi}}\,e^{-\alpha y_0}\int_0^\infty \frac{e^{-\alpha s}}{\sqrt{s}}\,ds = e^{-\alpha y_0},$$
so $C_{\alpha,+1} = 1$. Summing over $n \in 24\mathbb{Z} + 1$ with $\alpha = \frac{\pi|n|}{12}$ (justified by exponential decay of $K_0(\alpha y)$ and $|T(n)| \le d(|n|)$) proves the first formula of (1). The lower-half-plane formula follows identically: for $z' \in \mathbb{H}_-$, $r_{z'}(\tau)$ has its square-root branch point in $\bar\tau$ at $\tau = \overline{z'}$, so $[r_{z'}, u_{\alpha,\varepsilon}]$ is integrable at $\overline{z'}$, holomorphic in $z'$, and on $\tau = i y$ ($y > y_0$, $z' = -i y_0$) gives $+\frac{2}{\pi}\int_{i y_0}^{i\infty} [r_{-i y_0}, u_{\alpha,\varepsilon}] = -\mathbf{1}_{\varepsilon = -1}\,e^{-\alpha y_0}$, summing to $-\sum_{n < 0} T(n) e^{\frac{\pi i n z'}{12}} = f(z')$.

**(2)** Let $z \in \mathbb{H}$ with $\operatorname{Re} z > 0$, so $W_2(z) = -\frac{1}{2z} \in \mathbb{H}$ and $-z \in \mathbb{H}_-$. Under $W_2(\tau) = -\frac{1}{2\tau}$, direct algebra gives
$$\frac{\operatorname{Im}(W_2\tau)}{(W_2\tau - W_2 z)(\overline{W_2\tau} - W_2 z)} = 2 z^2\,\frac{\operatorname{Im}\tau}{(\tau - z)(\bar\tau - z)}.$$
Taking square roots and comparing branches at $z = x_0 + i\varepsilon$ ($x_0 > 0, \varepsilon \to 0^+$) and $\tau = i t$ ($t > 0$), where both $r_{W_2 z}(W_2\tau) \to \sqrt{\frac{1/(2t)}{1/(4t^2) + 1/(4x_0^2)}} > 0$ and $\sqrt{2}\,z\,r_z(\tau) \to \sqrt{2}\,x_0\sqrt{\frac{t}{t^2 + x_0^2}} > 0$, yields $r_{W_2 z}(W_2\tau) = +\sqrt{2}\,z\,r_z(\tau)$ on $\operatorname{Re} z > 0$. By Cohen (1988) (`Zagier (7)`), $u(W_2\tau) = \overline{u(\tau)} = u(-\bar\tau)$ (the second equality since $T(n) \in \mathbb{R}$). Substituting $\tau' = W_2(\tau)$ into (1) for $f(W_2 z)$ (mapping $z \mapsto W_2 z$ and $0 \mapsto i\infty$) gives
$$f\!\left(-\frac{1}{2z}\right) = -\frac{2\sqrt{2}\,z}{\pi}\int_z^0 [u(-\bar\tau), r_z(\tau)].$$
Now make the orientation-reversing change of variable $w = -\bar\tau$ (so $\tau = -\bar w$, $d\tau = -d\bar w$, $d\bar\tau = -dw$, $\partial_\tau = -\partial_{\bar w}$, $\partial_{\bar\tau} = -\partial_w$, and $r_z(-\bar w) = r_{-z}(w)$). Then
$$[u(-\bar\tau), r_z(\tau)] = u_{\bar w}(w)\,r_{-z}(w)\,d\bar w + u(w)\,(r_{-z})_w(w)\,dw = [r_{-z}(w), u(w)],$$
and the path runs from $-\bar z$ (which has $\operatorname{Re}(-\bar z) = -\operatorname{Re} z < 0$) to $0$. Splitting $\int_{-\bar z}^0 = \int_{-\bar z}^{i\infty} - \int_0^{i\infty}$ along the positive imaginary axis $w = i t$ (passing strictly to the right of $-\bar z$) gives
$$f\!\left(-\frac{1}{2z}\right) = -\sqrt{2}\,z\left(\frac{2}{\pi}\int_{\overline{-z}}^{i\infty} [r_{-z}(w), u(w)]\right) + \frac{2\sqrt{2}\,z}{\pi}\int_0^{i\infty} [r_{-z}(w), u(w)] = -\sqrt{2}\,z\,f(-z) + \frac{2\sqrt{2}\,z}{\pi}\int_0^{i\infty} [r_{-z}(w), u(w)],$$
using (1) at $z' = -z \in \mathbb{H}_-$. On the imaginary axis $w = i t$ ($t > 0$, $dw = i\,dt$, $d\bar w = -i\,dt$), for any smooth $v, u$ we have
$$[v, u]\big|_{w = i t} = \frac{i}{2}(v_x u - v u_x)\,dt + \frac{1}{2}\frac{d}{dt}(v u)\,dt.$$
For $v(x + i t) = r_{-z}(x + i t) = \sqrt{t}\,((x + z)^2 + t^2)^{-1/2}$, we have $v(i t) = \frac{\sqrt{t}}{\sqrt{z^2 + t^2}}$ and $v_x(i t) = -\frac{z\sqrt{t}}{(z^2 + t^2)^{3/2}}$. Moreover, $u(i t) = O(e^{-\pi t/12})$ as $t \to \infty$ and $u(i t) = u(i/(2t)) = O(e^{-\pi/(24t)})$ as $t \to 0^+$, so the total derivative $\frac{1}{2}\frac{d}{dt}(v u)\,dt$ integrates to $0$. Thus
$$\frac{2\sqrt{2}\,z}{\pi}\int_0^{i\infty} [r_{-z}(w), u(w)] = \frac{\sqrt{2}\,z}{\pi}\int_0^\infty \left(\frac{\sqrt{t}}{\sqrt{z^2 + t^2}}\,\frac{u_x(i t)}{i} - i\,\frac{z\sqrt{t}}{(z^2 + t^2)^{3/2}}\,u(i t)\right) dt = H_{W_2}(z),$$
proving (2) for $z \in \mathbb{H}$ with $\operatorname{Re} z > 0$. For $z \in \mathbb{H}_-$ with $\operatorname{Re} z > 0$, $-z \in \mathbb{H}$ and $-\frac{1}{2z} \in \mathbb{H}_-$; running the identical change of variable $\tau' = W_2(\tau)$ followed by $w = -\bar\tau$ on the lower-half-plane formula $f(-\frac{1}{2z}) = +\frac{2}{\pi}\int_{\overline{-1/(2z)}}^{i\infty} [r_{-1/(2z)}(\tau'), u(\tau')]$ yields the exact same identity $f(-1/(2z)) + \sqrt{2}\,z\,f(-z) = H_{W_2}(z)$.

**(3)** Fix $x \in \mathbb{Q}_{>0}$ and take $z = x + i\varepsilon \in \mathbb{H}$ with $\varepsilon \to 0^+$. Then $H_{W_2}(x + i\varepsilon) \to H_{W_2}(x)$ by continuity of the integral on $\operatorname{Re} z > 0$, $-z = -x - i\varepsilon \to -x$ vertically from $\mathbb{H}_-$, and $-\frac{1}{2z} = -\frac{1}{2x} + i\frac{\varepsilon}{2x^2} + O(\varepsilon^2) \to -\frac{1}{2x}$ non-tangentially (in fact vertically to first order) from $\mathbb{H}$. By the radial-limit theorem for $\sigma$ and $\sigma^*$ at every root of unity (`docs/addendum-v251.md` Lemma P341; `Zagier 2010`, Example 1, p. 664), $f(-1/(2z)) \to f(-1/(2x))$ and $f(-z) \to f(-x) = \overline{f(x)}$, proving (3). $\square$

---

## 2. Asymptotic expansion of $H_{W_2}(z)$, explicit Gevrey-1 bounds, and critical Artin $L$-values

**Lemma P411 (proved, given Lemma P410).**
1. *(Analytic continuation and moment expansion):* $H_{W_2}(z)$ extends holomorphically across $i\mathbb{R}_{>0}$ to the sector $-\frac{\pi}{2} < \arg z < \frac{2\pi}{3}$ (indeed to $\mathbb{C} \setminus (-\infty, 0]$), and on every closed subsector $|\arg z| \le \frac{\pi}{2} - \delta$ (in particular on $z = x > 0$) has the asymptotic expansion
   $$H_{W_2}(z) \sim \sum_{m=0}^\infty \widehat{f}_m\left(\frac{\pi i}{z}\right)^m = \widehat{f}\!\left(\frac{\pi i}{z}\right) \qquad (|z| \to \infty).$$
2. *(Explicit non-asymptotic Gevrey-1 remainder bound):* For every real $x > 0$ and every integer $K \ge 1$,
   $$\left|H_{W_2}(x) - \widehat{f}_{2K}\!\left(\frac{\pi i}{x}\right)\right| \le \sqrt{2}\,(2K)!\left(\frac{12}{\pi x}\right)^{2K}\frac{12}{\pi^2}\left(L_{|T|}(2K+1) + \frac{12(2K+1)}{\pi x}\,L_{|T|}(2K+2)\right),$$
   and similarly for odd truncation $J = 2K + 1$ with the first term replaced by $\frac{12}{\pi x}$ times $K+1$.
3. *(Exact critical Artin $L$-values and large-order asymptotics of $\widehat{f}_m$):* For every integer $k \ge 0$,
   $$L_{\mathrm{odd}}(2k + 1) = \frac{\pi^{4k+2}}{\sqrt{2}\cdot 12^{2k+1}\,(2k)!}\,\widehat{f}_{2k}, \qquad L_{\mathrm{even}}(2k + 2) = -\frac{\pi^{4k+4}}{\sqrt{2}\cdot 12^{2k+2}\,(2k+1)!}\,\widehat{f}_{2k+1},$$
   (where $L_{\mathrm{odd}}(1) = \frac{\pi^2}{6\sqrt{2}}$ is understood via analytic continuation of $L_{\mathrm{odd}}(s)$ at $s = 1$, and all series for $2k+1 \ge 3$ and $2k+2 \ge 2$ converge absolutely). In particular,
   $$\widehat{f}_m = (-1)^m\sqrt{2}\,m!\left(\frac{12}{\pi^2}\right)^{m+1}\bigl(1 + O(23^{-m})\bigr) \qquad (m \to \infty).$$

*Proof.* **(1)–(2)** For any $x > 0$ and $K \ge 1$, Taylor's theorem with remainder for $(1 + w)^{-1/2}$ and $(1 + w)^{-3/2}$ at $w = t^2/x^2 > 0$ gives
$$\frac{x}{\sqrt{x^2 + t^2}} = \sum_{k=0}^{K-1} \binom{-1/2}{k}\frac{t^{2k}}{x^{2k}} + R_K^{(1)}(t, x), \qquad \frac{x^2}{(x^2 + t^2)^{3/2}} = \frac{1}{x}\sum_{k=0}^{K-1} \binom{-3/2}{k}\frac{t^{2k}}{x^{2k}} + \frac{1}{x} R_K^{(3)}(t, x),$$
with $|R_K^{(1)}(t, x)| \le \left|\binom{-1/2}{K}\right|(t/x)^{2K}$ and $|R_K^{(3)}(t, x)| \le \left|\binom{-3/2}{K}\right|(t/x)^{2K}$ for all $t > 0$ (alternating series in $w > 0$). Inserting this into $H_{W_2}(x)$ yields
$$H_{W_2}(x) = \sum_{k=0}^{K-1}\left(A_{2k}\,x^{-2k} + i\,A_{2k+1}\,x^{-(2k+1)}\right) + E_K(x),$$
where
$$A_{2k} := \frac{\sqrt{2}}{\pi}\binom{-1/2}{k}\int_0^\infty t^{2k + \frac{1}{2}}\,\frac{u_x(i t)}{i}\,dt, \qquad A_{2k+1} := -\frac{\sqrt{2}}{\pi}\binom{-3/2}{k}\int_0^\infty t^{2k + \frac{1}{2}}\,u(i t)\,dt,$$
and
$$|E_K(x)| \le \frac{\sqrt{2}}{\pi}\left|\binom{-1/2}{K}\right| x^{-2K}\int_0^\infty t^{2K + \frac{1}{2}}\left|\frac{u_x(i t)}{i}\right| dt + \frac{\sqrt{2}}{\pi}\left|\binom{-3/2}{K}\right| x^{-(2K+1)}\int_0^\infty t^{2K + \frac{1}{2}}|u(i t)|\,dt.$$
To evaluate the upper-bound integrals (and the Mellin integrals $A_m$), insert $|u(i t)| \le \sqrt{t}\sum_n |T(n)| K_0(\frac{\pi|n|t}{12})$ and $|\frac{u_x(it)}{i}| \le \frac{\pi}{12}\sqrt{t}\sum_n |n|\,|T(n)| K_0(\frac{\pi|n|t}{12})$ and use the classical Bessel Mellin transform $\int_0^\infty t^{s - 1} K_0(a t)\,dt = 2^{s - 2} a^{-s} \Gamma(s/2)^2$ ($\operatorname{Re} s > 0$) with $s = 2K + 2$:
$$\int_0^\infty t^{2K + 1} K_0\!\left(\frac{\pi|n|t}{12}\right) dt = 2^{2K}\left(\frac{12}{\pi|n|}\right)^{2K+2} (K!)^2.$$
Since $\left|\binom{-1/2}{K}\right| = \frac{(2K)!}{4^K (K!)^2}$ and $\left|\binom{-3/2}{K}\right| = \frac{(2K+1)!}{4^K (K!)^2}$, the factors $4^K (K!)^2$ cancel identically, yielding
$$|E_K(x)| \le \sqrt{2}\,(2K)!\left(\frac{12}{\pi x}\right)^{2K}\frac{12}{\pi^2} L_{|T|}(2K+1) + \sqrt{2}\,(2K+1)!\left(\frac{12}{\pi x}\right)^{2K+1}\frac{12}{\pi^2} L_{|T|}(2K+2),$$
which is the bound in (2) once we show $A_{2k} = (-1)^k\pi^{2k}\widehat{f}_{2k}$ and $A_{2k+1} = (-1)^k\pi^{2k+1}\widehat{f}_{2k+1}$.

To identify $A_m$, deform the integration ray $w = i t$ in $H_{W_2}(z) = \frac{2\sqrt{2}\,z}{\pi}\int_0^{i\infty} [r_{-z}(w), u(w)]$ to the ray $\Gamma_{2\pi/3} := \{s e^{2\pi i/3} : s > 0\} \subset \mathbb{H}$. On the closed sector $\frac{\pi}{2} \le \arg w \le \frac{2\pi}{3}$, we have $\operatorname{Im} w \ge \frac{\sqrt{3}}{2}|w|$ and $\operatorname{Im}(W_2(w)) \ge \frac{\sqrt{3}}{4|w|}$, so $u(w)$ and $\nabla u(w)$ decay exponentially at both $|w| \to \infty$ and $|w| \to 0$ (using $u(w) = \overline{u(W_2(w))}$). Since $[r_{-z}(w), u(w)]$ is closed on $\mathbb{H} \setminus \{-z, -\bar z\}$, Cauchy's/Stokes' theorem gives $H_{W_2}(z) = \frac{2\sqrt{2}\,z}{\pi}\int_{\Gamma_{2\pi/3}} [r_{-z}(w), u(w)]$ for $\operatorname{Re} z > 0$, and the right-hand integral defines a holomorphic continuation of $H_{W_2}(z)$ to the open sector $-\frac{\pi}{2} < \arg z < \frac{2\pi}{3}$ (containing the positive imaginary axis $i\mathbb{R}_{>0}$ strictly in its interior) with the same asymptotic expansion $\sum_{k \ge 0}(A_{2k} z^{-2k} + i A_{2k+1} z^{-(2k+1)})$ on every closed subsector $-\frac{\pi}{2} + \delta \le \arg z \le \frac{2\pi}{3} - \delta$ (since $|w + z|$ and $|\bar w + z|$ stay bounded below by $c_\delta(|z| + |w|)$).

Now specialize Lemma P410 (2) to $z = \frac{\pi i}{t} \in \mathbb{H}$ with real $t \to 0^+$ (so $-\frac{1}{2z} = \frac{i t}{2\pi} \in \mathbb{H}$ and $-z = -\frac{\pi i}{t} \in \mathbb{H}_-$):
$$e^{-t/24}\sigma(e^{-t}) + i\sqrt{2}\,\frac{\pi}{t}\,f\!\left(-\frac{\pi i}{t}\right) = H_{W_2}\!\left(\frac{\pi i}{t}\right).$$
The second term on the left is $O(t^{-1} e^{-23\pi^2/(12t)})$ (since the smallest negative index in $f(-z)$ is $n = -23$). For the first term, Andrews's identity `Zagier (8)` gives $\sigma(e^{-t}) = 1 + \sum_{n=0}^\infty (-1)^n e^{-(n+1)t}(e^{-t}; e^{-t})_n$. Since $0 < 1 - e^{-kt} < \min(1, k t)$ for all $k \ge 1$ and $t > 0$, every $n \ge J + 1$ satisfies $0 < (e^{-t}; e^{-t})_n \le (e^{-t}; e^{-t})_{J+1} \le (J + 1)!\,t^{J+1}$, so the tail is bounded by $\frac{(J+1)!\,t^{J+1}}{1 - e^{-t}} = O_J(t^J)$, while telescoping $(e^{-t}; e^{-t})_n - (e^{-t}; e^{-t})_{n+1} = e^{-(n+1)t}(e^{-t}; e^{-t})_n$ gives $1 + \sum_{n=0}^J (-1)^n e^{-(n+1)t}(e^{-t}; e^{-t})_n = 2\sum_{n=0}^J (-1)^n (e^{-t}; e^{-t})_n - (-1)^J (e^{-t}; e^{-t})_{J+1} = \widehat{\sigma}_J(t) + O_J(t^J)$. Multiplying by $e^{-t/24}$ gives $e^{-t/24}\sigma(e^{-t}) = \widehat{f}_J(t) + O_J(t^J)$. On the other hand, $H_{W_2}(\pi i/t) \sim \sum_{k \ge 0}\bigl(A_{2k} (-1)^k \pi^{-2k} t^{2k} + A_{2k+1} (-1)^k \pi^{-(2k+1)} t^{2k+1}\bigr)$. By uniqueness of asymptotic expansions as $t \to 0^+$,
$$A_{2k} = (-1)^k \pi^{2k}\widehat{f}_{2k}, \qquad A_{2k+1} = (-1)^k \pi^{2k+1}\widehat{f}_{2k+1} \qquad (k \ge 0),$$
so $A_{2k} z^{-2k} + i A_{2k+1} z^{-(2k+1)} = \widehat{f}_{2k}(\pi i/z)^{2k} + \widehat{f}_{2k+1}(\pi i/z)^{2k+1}$, completing the proof of (1) and (2).

**(3)** For $\operatorname{Re} s > 1$, the termwise $K_0$-Mellin transform gives
$$\int_0^\infty t^{s - \frac{1}{2}}\,\frac{u_x(i t)}{i}\,dt = \frac{\pi}{12}\cdot 2^{s-1}\left(\frac{12}{\pi}\right)^{s+1}\Gamma\!\left(\frac{s+1}{2}\right)^2 L_{\mathrm{odd}}(s), \qquad \int_0^\infty t^{s - \frac{3}{2}}\,u(i t)\,dt = 2^{s-2}\left(\frac{12}{\pi}\right)^s \Gamma\!\left(\frac{s}{2}\right)^2 L_{\mathrm{even}}(s),$$
and because $u(it), u_x(it)$ decay exponentially at both $0$ and $\infty$, both integrals are entire in $s \in \mathbb{C}$, providing the analytic continuation of $L_{\mathrm{odd}}(s)$ to $s = 1$. Evaluating at $s = 2k + 1$ and $s = 2k + 2$, inserting into $A_{2k} = (-1)^k \pi^{2k}\widehat{f}_{2k}$ and $A_{2k+1} = (-1)^k \pi^{2k+1}\widehat{f}_{2k+1}$, and cancelling $(-1)^k 4^k (k!)^2$ proves both $L$-value identities of (3). Finally, since $T(1) = 1$, $T(n) = 0$ for $1 < |n| < 23$, and $|T(n)| \le d(|n|) = O(|n|^\varepsilon)$, we have $L_{\mathrm{odd}}(2k + 1) = 1 + O(23^{-2k-1})$ and $L_{\mathrm{even}}(2k + 2) = 1 + O(23^{-2k-2})$, giving $\widehat{f}_m = (-1)^m\sqrt{2}\,m!(12/\pi^2)^{m+1}(1 + O(23^{-m}))$. $\square$

---

## 3. Cohen's $\sigma$ at $e(-h/N)$ for all $N$ and all coprime $h \ge 1$

**Theorem 337 (proved, given Lemmas P410 and P411).** *Let $N \ge 1$ and $h \ge 1$ be coprime integers, and write $N = 2h q + r$ with $q \in \mathbb{Z}_{\ge 0}$ and $0 \le r < 2h$.*
1. *For every integer $J \ge 0$, there is an explicit constant $C_J$ (independent of $h$ and $N$) such that*
   $$\left|f\!\left(-\frac{h}{N}\right) + \frac{N}{h\sqrt{2}}\,\overline{f\!\left(\frac{N}{2h}\right)} - \widehat{f}_J\!\left(\frac{2\pi i h}{N}\right)\right| \le C_J\left(\frac{h}{N}\right)^J,$$
   *and equivalently,*
   $$\sigma\!\left(e\!\left(-\frac{h}{N}\right)\right) = -\frac{N}{h\sqrt{2}}\,\overline{f\!\left(\frac{r}{2h}\right)}\,e\!\left(-\frac{N - r}{48h} + \frac{h}{24N}\right) + \widehat{\sigma}_J\!\left(\frac{2\pi i h}{N}\right) + O_J\!\left(\left(\frac{h}{N}\right)^J\right).$$
2. *(Unified $h = 1$ theorem for all $N \ge 1$, both even and odd):* For every $N \ge 1$ and every $J \ge 0$,
   $$\sigma\!\left(e\!\left(-\frac{1}{N}\right)\right) = (-1)^{N+1}\sqrt{2}\,N\,e\!\left(-\frac{N}{48} + \frac{1}{24N}\right) + \widehat{\sigma}_J\!\left(\frac{2\pi i}{N}\right) + O_J(N^{-J}).$$
   *For even $N$ this recovers `v277` Theorem 309; for odd $N$ the leading term has the exact opposite sign $+\sqrt{2}\,N\,e(-N/48 + 1/(24N))$.*
3. *(Explicit examples for small $h$):*
   - *$h = 2$, $N$ odd:* $r \in \{1, 3\}$, $\sigma(\pm i) = \mp 2i - 4$, so $|\overline{f(r/4)}| = 2\sqrt{5}$ and $|\sigma(e(-2/N))| = \sqrt{\frac{5}{2}}\,N + O(1)$.
   - *$h = 3$, $\gcd(N, 3) = 1$:* for even $N$ ($r \in \{2, 4\}$), $\sigma(e(\pm 1/3)) = 6 + 2 e(\pm 1/3) = 5 \pm i\sqrt{3}$ has modulus $2\sqrt{7}$, giving $|\sigma(e(-3/N))| = \frac{\sqrt{14}}{3}\,N + O(1)$; for odd $N$ ($r \in \{1, 5\}$), $\sigma(e(\pm 1/6)) = -5 \mp 3i\sqrt{3}$ has modulus $2\sqrt{13}$, giving $|\sigma(e(-3/N))| = \frac{\sqrt{26}}{3}\,N + O(1)$.

*Proof.* **(1)** Set $x := \frac{N}{2h} \in \mathbb{Q}_{>0}$ in Lemma P410 (3) and Lemma P411 (2). Then $-\frac{1}{2x} = -\frac{h}{N}$ and $\frac{\pi i}{x} = \frac{2\pi i h}{N}$, so
$$f\!\left(-\frac{h}{N}\right) + \frac{N}{h\sqrt{2}}\,\overline{f\!\left(\frac{N}{2h}\right)} = H_{W_2}\!\left(\frac{N}{2h}\right) = \widehat{f}_J\!\left(\frac{2\pi i h}{N}\right) + O_J\!\left(\left(\frac{h}{N}\right)^J\right),$$
with an explicit constant $C_J$ read directly from Lemma P411 (2) (for $J = 2K$, $C_{2K} = \sqrt{2}(2K)!\left(\frac{24}{\pi}\right)^{2K}\frac{12}{\pi^2}\bigl(L_{|T|}(2K+1) + \frac{24(2K+1)}{\pi} L_{|T|}(2K+2)\bigr)$ for $N \ge h$). Since $f(x + 1) = e(1/24)\,f(x)$, writing $\frac{N}{2h} = q + \frac{r}{2h}$ gives $f(\frac{N}{2h}) = e(q/24)\,f(\frac{r}{2h}) = e(\frac{N - r}{48h})\,f(\frac{r}{2h})$. Multiplying the $f$-identity by $e(\frac{h}{24N}) = e^{\tau/24}$ (where $\tau = \frac{2\pi i h}{N}$) turns $f(-h/N)$ into $\sigma(e(-h/N))$ and $e^{\tau/24}\widehat{f}_J(\tau)$ into $\widehat{\sigma}_J(\tau) + O_J(\tau^J)$, proving (1).

**(2)** Take $h = 1$. If $N$ is even, $r = 0$ and $f(0) = \sigma(1) = 2$, so $-\frac{N}{\sqrt{2}}\overline{f(0)}\,e(-\frac{N}{48} + \frac{1}{24N}) = -\sqrt{2}\,N\,e(-\frac{N}{48} + \frac{1}{24N})$. If $N$ is odd, $r = 1$ and $f(\frac{1}{2}) = e(\frac{1}{48})\sigma(-1) = -2\,e(\frac{1}{48})$ (since $\sigma(-1) = 2(1 - (1 + 1)) = -2$), so $-\frac{N}{\sqrt{2}}\overline{f(\frac{1}{2})}\,e(-\frac{N - 1}{48} + \frac{1}{24N}) = +\sqrt{2}\,N\,e(-\frac{N}{48} + \frac{1}{24N})$. Combining both parities gives $(-1)^{N+1}\sqrt{2}\,N\,e(-\frac{N}{48} + \frac{1}{24N})$. $\square$

---

**Corollary 158 (proved, given Theorem 337).**
1. *(Non-vanishing of the leading $O(N)$ coefficient):* For every primitive $d$-th root of unity $\zeta$ whose order $d = p^a$ is a prime power ($p$ prime, $a \ge 0$), $\sigma(\zeta) \ne 0$ (and hence the leading $O(N)$ coefficient $-\frac{1}{h\sqrt{2}}\overline{f(r/(2h))}$ of Theorem 337 (1) is nonzero whenever $d = \frac{2h}{\gcd(r, 2h)}$ is a prime power — in particular for all $h = 2^m$ and all $h = p^m$ at even $N$). By direct exact evaluation, $\min_{1 \le q \le 100,\, \gcd(p, q) = 1} |\sigma(e(p/q))| = 2$, so the leading coefficient is strictly nonzero for every $1 \le h \le 50$ and every coprime $N$.
2. *(General-$h$ extension of `v277` Corollary 144 (a) for the `v187` sum):* For every even $N = 2M \ge 2$, every odd $h \ge 1$ with $\gcd(h, N) = 1$ ($N = 2h q + r$), and every $J \ge 0$, at $\zeta = e(-h/N)$,
   $$\sum_{i=0}^{M-1} (-\zeta; \zeta)_i = -\frac{1}{2}\sigma(\zeta) = \frac{N}{2h\sqrt{2}}\,\overline{f\!\left(\frac{r}{2h}\right)}\,e\!\left(-\frac{N - r}{48h} + \frac{h}{24N}\right) - \frac{1}{2}\widehat{\sigma}_J\!\left(\frac{2\pi i h}{N}\right) + O_J\!\left(\left(\frac{h}{N}\right)^J\right).$$

*Proof.* **(1)** For $d = 1$, $\sigma(1) = 2 \ne 0$. For $d = p^a$ ($a \ge 1$), the ideal $\mathfrak{p} := (1 - \zeta)\mathbb{Z}[\zeta]$ is the unique prime ideal above $p$ in $\mathbb{Z}[\zeta]$ (norm $p$, hence proper). In $\frac{1}{2}\sigma(\zeta) = 1 + \sum_{n=1}^{d-1}(-1)^n (\zeta; \zeta)_n$, every $n \ge 1$ term contains the factor $(1 - \zeta) \in \mathfrak{p}$, so $\frac{1}{2}\sigma(\zeta) \equiv 1 \pmod{\mathfrak{p}}$ and therefore $\sigma(\zeta) \ne 0$. **(2)** Follows immediately from Cohen's Remark 4.6 (`v277` Lemma P378 (e), which holds for every primitive root $\zeta$ of even order $2M$, not only $h = 1$) combined with Theorem 337 (1). $\square$

---

## 4. Verification summary

All results are verified by `psi_star/v289/verify_cohen_sigma_all_roots.py` (`psi_star/v289/run_log.txt`, 37 s, 40–180 dps):
- **Check 1 (Lemma P410):** Single-mode Green's-form integrals in $\mathbb{H}$ and $\mathbb{H}_-$ match $\mathbf{1}_{\varepsilon=+1}e^{-\alpha y_0}$ and $-\mathbf{1}_{\varepsilon=-1}e^{-\alpha y_0}$ to `1.15e-41` / `1.91e-43`; Fricke symmetry of $u(i t), u_x(i t)$ holds to `9.18e-41`; the exact Fricke identity $f(-1/(2z)) + \sqrt{2}\,z\,f(-z) = H_{W_2}(z)$ holds to `6.292e-31` at $z = 0.4 + 0.7i$, `8.533e-41` at $z = 1.1 + 0.6i$, and $\le 6.942 \times 10^{-37}$ across 10 positive rationals $x = p/q$ (covering even $N$, odd $N$, and $h \in \{1, 2, 3, 5, 7\}$).
- **Check 2 (Lemma P411):** Moments $A_{2k} = (-1)^k\pi^{2k}\widehat{f}_{2k}$ and $A_{2k+1} = (-1)^k\pi^{2k+1}\widehat{f}_{2k+1}$ hold for $k = 0 \dots 4$ with relative errors `4.59e-41` ($k = 0$) to `6.92e-32` ($k = 4$); direct Artin $L$-values match to `9.27e-32` at $L_{\mathrm{even}}(8)$; large-order ratio at $m = 16$ gives $\widehat{f}_{16}/(\sqrt{2}\cdot 16!(12/\pi^2)^{17}) - 1 = 1.590 \times 10^{-23}$ (vs. $2/23^{17} = 1.418 \times 10^{-23}$); the explicit Gevrey-1 bound $B_K(x)$ strictly dominates $|H_{W_2}(x) - \widehat{f}_{2K}(\pi i/x)|$ at $x = 10, 50$ for $K = 1, 2, 3$ (ratio `0.783` at $x = 50, K = 1$).
- **Check 3 (Theorem 337):** At 180 dps across 12 cases ($h = 1$ at odd $N = 501, 1001$ and even $N = 500, 1000$; $h \in \{2, 3, 5, 7\}$ at both parities up to $N = 1003$) and $J = 0 \dots 5$, $|\text{rem}_J / \text{next\_term}| \in [0.895, 0.99992]$ (approaching $1$ monotonically with $N/h$); the unified odd-$N$ formula at $N = 1001$, $J = 6$ gives $|\text{err}| = 2.428 \times 10^{-10}$, $|\text{err}|/\text{next\_term} = 0.998172$.
- **Check 4 (Corollary 158):** $\min_{1 \le q \le 100, \gcd(p, q)=1}|\sigma(e(p/q))| = 2.000000$ (attained at $(1, 1)$); at $e(-3/400)$ and $e(-5/402)$, Cohen's Remark 4.6 holds to `4.30e-114` and the $J = 5$ asymptotic remainder ratio for $\sum_{i < M}(-\zeta; \zeta)_i$ is `0.934` and `0.854`.

---

## 5. Open items and scope notes

- **Independent check:** None of the proofs here has yet been checked by a second instance. Points worth checking: (i) the Hankel-loop holomorphy and branch-sign calculation in Lemma P410 (1)–(2); (ii) the ray deformation to $\Gamma_{2\pi/3}$ and the $L$-value identifications in Lemma P411; (iii) Theorem 337 at odd $N$ and $h > 1$ directly from Cohen's terminating sum; (iv) whether $\sigma(\zeta) \ne 0$ holds for **every** root of unity $\zeta$ (not only prime-power orders and $q \le 100$).
- **Closure of `v277` §5 items 3 and 4:** Both open items of `docs/addendum-v277.md` §5 (odd $N$ and general $e(-h/N)$ with $h > 1$, and the derivation from the transformation law of Cohen's Maass form) are resolved unconditionally given Cohen (1988) and Zagier's (2010) radial limits at $\mathbb{Q}$.
- **Literature note:** Zagier (2010, *Quantum Modular Forms*, Example 1) states the $\Gamma_0(2)$ transformation `(11)` and proves it via `(13)`, using $u(-1/(2z)) = \overline{u(z)}$ inside Cohen's proof of $\Gamma_0(2)$-modularity, but does not print the Fricke involution identity $f(-1/(2x)) + \sqrt{2}\,x\,\overline{f(x)} = H_{W_2}(x)$ or the resulting general-$e(-h/N)$ asymptotics for $\sigma$.
