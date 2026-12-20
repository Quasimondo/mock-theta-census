# addendum v248 (all-orders Laplace asymptotics of the state integrals, explicit second term $-2\pi i \bar{s}_1 / X$ in the forward law at even and odd roots of unity, and general-$z$ volume-rule corrections)

Antigravity / Gemini Neon with Mario Klingemann, 20 Dec 2026.

**Independent check** (Claude Opus, 20 Dec 2026, `psi_star/v248/check_v248.py`, output in `run_log_check_v248.txt`; 7 checks, all passed; own code, nothing from `proof_forward_second_term.py`, mpmath only). The coefficients were computed by my own formal Laplace expansion: the Taylor series of u(w) = e^w/(1 + e^w) at w_* by series division of We^s/(1 + We^s) (not from the Eulerian polynomials), V^{(j)} = −u^{(j−2)} and Li_{2−2j}(−e^w) = −u^{(2j−2)}(w), the integrand as a polynomial in (√t, u) averaged over u ~ N(0, 1). Read: **Lemma P337** (the tail bound, the local segment, the three truncations, the Gaussian moments and the branch of the square root, the collection of c₁ from q = 0, 2, 4, 6), **Theorem 271** (Step 1 from Lemma S of v16; Step 2; Step 3, the identity 𝓑₁ = conj 𝓑₂ at real x from the inversion relation and |Φ_b| = 1 on ℝ, and the conjugation of the expansion), **Theorem 272** (the factors e^{5t/24}, e^{−t/24}; the comparison of the three terms at roots of unity) and **Corollary 112**. The contour deformations and condition (L1), which the proofs take from v19, v22 and v26, were not reread. Numerically: **Lemma P337** and **Theorem 271** (2): the closed forms of c₁^{int}(W; r) (r = 0, 1, and the general-r form of Step 2) and of s₁(W) at 8 random W, to 10⁻³⁵; **Theorem 271** (3): β₀…β₃, s̄₀…s̄₃ and s̄^{(0)}₀…s̄^{(0)}₃ as printed, and the four-fold symmetry e^{−t/3}Σc_k(W₀; 1)t^k/W₀ = e^{−t/24}β̄(−t) to t⁹; **Theorem 272** (2) against the exact finite sums ψ₁\*(e^{2πi/X}), ψ₀\*(e^{2πi/X}) (n < X/2 for even X, one period over 3 for odd X) at X = 400, 800, 1600 and 401, 801, 1601: with 8 terms the residual times X⁸ is 6.8·10⁶ … 7.2·10⁶ in all twelve cases, and at X = 1600 the 7-term residual is the s̄₇, s̄₈, s̄₉ terms to 0.1%; **Corollary 112** against F(z; e^{2πi/X}) at a = 1/4, 1/3, 5/6 (X = 400 … 1600) and a = 1/20 (X = 1600 … 6400; the volume is small there and the asymptotic regime starts late): with 6 terms the residual times X⁶ settles. Not tested: Theorem 272 (1) inside the sector, and the decaying integrals of Theorem 271 (1) apart from what enters (2) and Corollary 112.

Scripts and output: `psi_star/v248/proof_forward_second_term.py`, `psi_star/v248/run_log.txt`.

**Summary.** Upgrading `v19` Lemma L (Laplace's method on piecewise-linear contours) from $O(|t|)$ to all orders $O(|t|^N)$ with a $t$-dependent holomorphic amplitude (Lemma P337) and feeding in `v16` Lemma S (the all-orders Bernoulli–polylogarithm expansion of $-\log\Phi_b$) upgrades the state-integral asymptotics of `v19`, `v20`, `v21`, `v22`, and `v23` to complete all-orders asymptotic expansions with explicit closed-form rational coefficients:

1. **All-orders state integrals and exact first correction for every $z = e^{2\pi i a}$ (Theorem 271):** For every $0 < a < 1$, both the decaying integral $I(a/b)$ (`v19` Theorem 7 / `v26` Theorem 7′, $0 \le \arg x \le 60^\circ$) and the growing integral $I((a - 1)/b)$ (`v22` Theorem 13, $0 \le \arg x \le \varepsilon(a)$), as well as the $e^w$-integrals $I(b \pm 1/(2b))$ at $a = 1/2$ (`v19` Theorem 6), admit full uniform asymptotic expansions $\sum_{k=0}^{N-1} c_k^{\mathrm{int}}(W; r)\,t^k + O(|t|^N)$ for every $N \ge 1$, where each $c_k^{\mathrm{int}}(W; r) \in \mathbb{Q}(W)$ is explicitly computed from the Eulerian-polynomial recurrence $P_0(u) = u$, $P_{m+1}(u) = u(1 - u)P_m'(u)$ at $u_0 = W/(1 + W)$ ($W^2 + W = 1/z$). At order $1$,
   $$c_1^{\mathrm{int}}(W; 0) = \frac{W(4W^2 + 5W - 1)}{12\,(2W + 1)^3}, \qquad c_1^{\mathrm{int}}(W; 1) = \frac{(4W + 3)(7W^2 + 5W + 2)}{12\,(2W + 1)^3}.$$
   At $z = -1$ ($W_0 = e^{2\pi i/3}$), the exact real-axis identity $\mathcal{B}_1(x) = \overline{\mathcal{B}_2(x)}$ (from `v12` §4.1–§4.2 and `v23` Lemma U) yields a four-fold all-orders symmetry expressing all four bilinear combinations $\mathcal{B}_1, \mathcal{B}_2, \mathcal{B}_3, \mathcal{B}_4$ of `v19` Theorem 6 in terms of a single series $\beta(t) = \sum_{k=0}^\infty \beta_k\,t^k \in \mathbb{Q}(i\sqrt{3})[[t]]$ ($\beta_0 = 1$, $\beta_1 = \frac{1}{24} + \frac{i\sqrt{3}}{54}$, $\beta_2 = -\frac{565}{31104} + \frac{25 i\sqrt{3}}{1296}$, $\dots$), closing `v19` §8 open item 3.
2. **All-orders forward law and explicit second term $-2\pi i \bar{s}_1 / X$ at even and odd roots of unity (Theorem 272):** Upgrades `v19` Theorem 8 (inside the sector $0 < \arg x \le 10^\circ$), `v20` Theorem 10 (even $X$), and `v21` Theorem 12 (odd $X$) to every order $O(t^N)$ / $O(X^{-N})$, with growing-sector series $\bar{s}(t) = e^{5t/24}\beta(t)$ (for $\psi_1^*, f_1^*$) and $\bar{s}^{(0)}(t) = e^{-t/24}\overline{\beta}(-t)$ (for $\psi_0^*, f_0^*$). In particular, for both even and odd $X$, the $O(1/X)$ correction is
   $$-2\pi i\,\bar{s}_1\,\frac{1}{X} = \left(\frac{\pi\sqrt{3}}{27} - \frac{\pi i}{2}\right)\frac{1}{X}\quad(\psi_1^*), \qquad -2\pi i\,\bar{s}_1^{(0)}\,\frac{1}{X} = \left(\frac{\pi\sqrt{3}}{27} + \frac{\pi i}{6}\right)\frac{1}{X}\quad(\psi_0^*),$$
   closing the open marker on `v21` Theorem 12 (`docs/open-markers.md`) as well as `v20` §5 item 3 and `v21` §5 item 3.
3. **All-orders general-$z$ volume rule at even roots of unity (Corollary 112):** Upgrades `v23` Theorem 15 to every order $O(X^{-N})$ for every $z = e^{2\pi i a}$ ($0 < a < 1$), with explicit $O(1/X)$ correction
   $$-2\pi i\,s_1(W)\,\frac{1}{X} = -2\pi i\,\frac{(W + 1)(20 W^2 + 9 W + 2)}{12\,(2W + 1)^3}\,\frac{1}{X},$$
   matching all values extrapolated numerically in `v23` (`a = 1/4, 1/3, 5/6, 1/20`) and verified to $O(X^{-4})$.

---

## 1. All-orders Laplace's method with $t$-dependent amplitude

Notation of `v19` §1–§2 and `v26` §2: $x \to 0$ with $0 \le \arg x \le \varepsilon_0 < \pi/2$, $t = -2\pi i x$, $\tau = \tan(\arg x)$, $H_\tau(w) := -\operatorname{Im} V(w) + \tau\operatorname{Re} V(w)$, so $|e^{V(w)/t}| = \exp(\cos(\arg x)\,H_\tau(w)/|t|)$.

**Lemma P337 (proved, upgrading `v19` Lemma L and `v26` §2).** Let $\Gamma$ be a contour consisting of finitely many segments, rays, or lines in $\mathbb{C}$, let $w_*$ be an interior point of a straight piece of $\Gamma$ with unit direction $d \in \mathbb{C}$ ($|d| = 1$), let $V$ be holomorphic on $|w - w_*| \le r_1$ with $V'(w_*) = 0$ and $V''(w_*) \neq 0$, and fix an integer $N \ge 1$. Suppose that for all $0 \le \arg x \le \varepsilon_0$ and $0 < |t| \le t_1$:
- **(L1)** $H_\tau(w) - H_\tau(w_*) \le -c\min(|w - w_*|^2, |w - w_*|)$ on $\Gamma$ (with $c > 0$ uniform in $\tau$);
- **(L2$_N$)** $|E(w; t)| \le C e^{C|w|}\,|e^{V(w)/t}|$ on $\Gamma$ (with $|t| \le t_1 \le \frac{c\cos\varepsilon_0}{2C}$ if $C > 0$), and on $|w - w_*| \le r_1$,
  $$E(w; t) = e^{V(w)/t}\left(\sum_{m=0}^{N-1} a_m(w)\,t^m + R_N(w; t)\right),$$
  where each $a_m$ is holomorphic on $|w - w_*| \le r_1$ (independent of $t$) and $|R_N(w; t)| \le C_N |t|^N$ uniformly on $|w - w_*| \le r_1$ and $0 \le \arg x \le \varepsilon_0$, $0 < |t| \le t_1$.

Then uniformly for $0 \le \arg x \le \varepsilon_0$ as $|t| \to 0$,
$$\int_\Gamma E(w; t)\,dw = \left(\frac{2\pi t}{-V''(w_*)}\right)^{1/2} e^{V(w_*)/t}\left(\sum_{k=0}^{N-1} c_k\,t^k + O(|t|^N)\right),$$
where the square root is the branch whose quotient by $d$ has positive real part, and each coefficient $c_k$ is independent of $d$ and $\arg x$, given explicitly by the formal Gaussian expectation
$$c_k = [t^k]\,\mathbb{E}_{u \sim \mathcal{N}(0, 1)}\!\left[\left(\sum_{m=0}^{N-1} a_m\!\left(w_* + \alpha\sqrt{t}\,u\right) t^m\right)\exp\!\left(\sum_{j=3}^{2N+1} \frac{V^{(j)}(w_*)}{j!}\,\alpha^j\,t^{j/2 - 1}\,u^j\right)\right],$$
where $\alpha^2 := (-V''(w_*))^{-1}$ and $\mathbb{E}[u^{2q}] = (2q - 1)!!$, $\mathbb{E}[u^{2q+1}] = 0$. In particular, when $a_0(w_*) \neq 0$,
$$c_0 = a_0(w_*), \qquad \frac{c_1}{a_0(w_*)} = \frac{a_1(w_*)}{a_0(w_*)} + \frac{1}{-V''(w_*)}\left(\frac{a_0''(w_*)}{2\,a_0(w_*)} - \frac{V'''(w_*)\,a_0'(w_*)}{2\,V''(w_*)\,a_0(w_*)} - \frac{V^{(4)}(w_*)}{8\,V''(w_*)} + \frac{5\,(V'''(w_*))^2}{24\,(V''(w_*))^2}\right).$$

*Proof.* Take $|t|$ small enough that $|t|^{1/3} \le r_1$ and the disc $|w - w_*| \le |t|^{1/3}$ meets $\Gamma$ only in the straight segment $w = w_* + s\,d$, $s \in [-|t|^{1/3}, |t|^{1/3}]$.

**Tail ($|w - w_*| \ge |t|^{1/3}$).** By (L1) and (L2$_N$), on $\Gamma \cap \{|w - w_*| \ge |t|^{1/3}\}$:
- for $|t|^{1/3} \le |w - w_*| \le 1$, $|E(w; t)| \le C e^{C(|w_*| + 1)} \exp\!\left(\frac{\cos\varepsilon\,H_\tau(w_*) - c\cos\varepsilon_0\,|t|^{2/3}}{|t|}\right)$, and the finite number of linear pieces have bounded total length in $|w - w_*| \le 1$;
- for $|w - w_*| > 1$, since $|t| \le \frac{c\cos\varepsilon_0}{2C}$, we have $C|w - w_*| - \frac{c\cos\varepsilon_0}{|t|}|w - w_*| \le -\frac{c\cos\varepsilon_0}{2|t|}|w - w_*|$.

Hence the tail integral is $O\!\left(e^{-c'|t|^{-1/3}}\right)|e^{V(w_*)/t}| = O(|t|^{N + 1/2})\,|e^{V(w_*)/t}|$ uniformly.

**Local segment ($w = w_* + s\,d$, $|s| \le |t|^{1/3}$).** Set $\lambda := -V''(w_*)\,d^2/t$. Since $V(w_* + s d) - V(w_*) = \frac{1}{2}V''(w_*)d^2 s^2 + O(|s|^3)$ and $\operatorname{Re}((V(w_* + s d) - V(w_*))/t) \le -\frac{c\cos\varepsilon_0}{|t|}s^2$ for small real $s$ by (L1), letting $s \to 0$ gives
$$\operatorname{Re}\lambda \ge \frac{2c\cos\varepsilon_0}{|t|} =: \frac{c_1}{|t|} > 0.$$
Write $(V(w_* + s d) - V(w_*))/t = -\frac{1}{2}\lambda s^2 + g(s)/t$, where $g(s) := \sum_{j=3}^\infty \frac{V^{(j)}(w_*) d^j}{j!} s^j$. On $|s| \le |t|^{1/3}$, $|g(s)/t| \le M_3 |s|^3/|t| \le M_3$ is uniformly bounded, so $|e^{g(s)/t}| \le e^{M_3}$. Let $g_{2N+1}(s) := \sum_{j=3}^{2N+1} \frac{V^{(j)}(w_*) d^j}{j!} s^j$. Then on $|s| \le |t|^{1/3}$:
1. $g(s) - g_{2N+1}(s) = O(|s|^{2N+2})$, so $\left|e^{g(s)/t} - e^{g_{2N+1}(s)/t}\right| = O(|s|^{2N+2}/|t|)$;
2. truncating the exponential series at order $2N$ gives $\left|e^{g_{2N+1}(s)/t} - \sum_{p=0}^{2N-1} \frac{(g_{2N+1}(s)/t)^p}{p!}\right| = O(|s|^{6N}/|t|^{2N})$;
3. in (L2$_N$), the remainder satisfies $|R_N(w_* + s d; t)\,e^{g(s)/t}| = O(|t|^N)$, and for each $0 \le m \le N - 1$, expanding $a_m(w_* + s d) = \sum_{\ell=0}^{2(N-m)-1} \frac{a_m^{(\ell)}(w_*) d^\ell}{\ell!} s^\ell + O(|s|^{2(N-m)})$ gives remainder $O(|t|^m |s|^{2(N-m)})$.

Since $\int_{-\infty}^\infty |s|^q e^{-\frac{c_1}{2|t|} s^2}\,ds = O(|t|^{(q+1)/2})$ for every $q \ge 0$, every error term above (including $|s|^{2N+2}/|t|$, $|s|^{6N}/|t|^{2N}$, $|t|^N$, $|t|^m |s|^{2(N-m)}$, and any monomial $t^p s^q$ with $p + q/2 \ge N$ in the product of the truncated polynomials) integrates over $[-|t|^{1/3}, |t|^{1/3}]$ against $e^{-\frac{1}{2}\lambda s^2}\,ds$ to $O(|t|^{N + 1/2})$. Extending each surviving monomial integral $\int_{-|t|^{1/3}}^{|t|^{1/3}} s^q e^{-\frac{1}{2}\lambda s^2}\,ds$ to $\mathbb{R}$ adds only $O(e^{-\frac{c_1}{4}|t|^{-1/3}})$. Because $\operatorname{Re}\lambda > 0$,
$$d\int_{-\infty}^\infty s^q e^{-\frac{1}{2}\lambda s^2}\,ds = \begin{cases} 0 & q\text{ odd}, \\ (q - 1)!!\,d\sqrt{\frac{2\pi}{\lambda}}\,\lambda^{-q/2} & q\text{ even}, \end{cases}$$
where $\sqrt{\lambda}$ is the principal square root ($\operatorname{Re}\sqrt{\lambda} > 0$). Thus $d\sqrt{2\pi/\lambda} = \sqrt{2\pi t / (-V''(w_*))}$ has positive real part upon division by $d$, and for every even $q = 2r$, $d^q \lambda^{-q/2} = t^r (-V''(w_*))^{-r} = \alpha^{2r} t^r$, independent of $d$ and $\arg x$. Collecting $q = 0, 2, 4, 6$ at $k = 1$ gives the stated formula for $c_1$:
$$c_1 = a_1(w_*) + \frac{a_0''(w_*)}{2}\alpha^2 + \frac{a_0'(w_*) V'''(w_*)}{6}\cdot 3\alpha^4 + \frac{a_0(w_*) V^{(4)}(w_*)}{24}\cdot 3\alpha^4 + \frac{a_0(w_*)(V'''(w_*))^2}{72}\cdot 15\alpha^6,$$
which simplifies (with $\alpha^2 = -1/V''(w_*)$) to the formula above. $\square$

---

## 2. All-orders asymptotics of the state integrals and four-fold symmetry of $\mathcal{B}_1, \dots, \mathcal{B}_4$

Recall from `v19` §1 and `v22` §1 that for $u = r b + a'/b$ ($r \in \{0, 1\}$, $a' \in (0, 1)$ decaying or $a' \in (-1, 0)$ growing),
$$I\!\left(rb + \frac{a'}{b}\right) = \frac{1}{2\pi b}\int \frac{e^{r w}\,e^{Q(w)/t}}{\Phi_b(w/(2\pi b))}\,dw, \qquad Q(w) = -\frac{w^2}{2} - 2\pi i a' w, \qquad V(w) = Q(w) + \operatorname{Li}_2(-e^w),$$
with saddle $w_* = \operatorname{Log} W$ ($W^2 + W = e^{-2\pi i a'} = 1/z$, $|\operatorname{Im} w_*| < \pi$) and $V''(w_*) = -\frac{1 + 2W}{1 + W}$.

Define the Eulerian-type polynomials $P_m(u) \in \mathbb{Z}[u]$ inductively by $P_0(u) := u$ and $P_{m+1}(u) := u(1 - u) P_m'(u)$ ($m \ge 0$). Setting $u := \frac{e^w}{1 + e^w}$ gives $\frac{du}{dw} = u(1 - u)$, so $V''(w) = -(1 + u)$, $V^{(k)}(w) = -P_{k-2}(u)$ for all $k \ge 3$, and $\operatorname{Li}_{2 - 2j}(-e^w) = -P_{2j - 2}(u)$ for all $j \ge 1$ (since $\operatorname{Li}_0(-e^w) = -u$ and $\frac{d}{dw}\operatorname{Li}_m(-e^w) = \operatorname{Li}_{m-1}(-e^w)$).

**Theorem 271 (proved, given `v16` Lemma S, `v19` Lemma B and §§4–5, `v22` §§2–3, `v26` §§2–3, `v12` §4, `v23` Lemma U, and Lemma P337).**
1. *(All-orders state integrals for general $z$.)* Fix $0 < a < 1$, $z = e^{2\pi i a}$, and $N \ge 1$. Uniformly as $|x| \to 0$:
   - *(Decaying, $0 \le \arg x \le 60^\circ$, upgrading `v19` Theorem 7 and `v26` Theorem 7′):* with $W_1$ the root of $W^2 + W = 1/z$ in $\operatorname{Im} W < 0$, $w_1 = \operatorname{Log} W_1$,
     $$I\!\left(\frac{a}{b}\right) = \frac{1}{2\pi b}\left(\frac{2\pi t(1 + W_1)}{1 + 2W_1}\right)^{1/2} e^{V(w_1)/t}\left(\sum_{k=0}^{N-1} c_k^{\mathrm{int}}(W_1; 0)\,t^k + O(|t|^N)\right);$$
   - *(Growing, $0 \le \arg x \le \varepsilon(a)$, upgrading `v22` Theorem 13):* with $W_0$ the root of $W^2 + W = 1/z$ in $\operatorname{Im} W > 0$, $w_0 = \operatorname{Log} W_0$,
     $$I\!\left(\frac{a - 1}{b}\right) = \frac{1}{2\pi b}\left(\frac{2\pi t(1 + W_0)}{1 + 2W_0}\right)^{1/2} e^{V(w_0)/t}\left(\sum_{k=0}^{N-1} c_k^{\mathrm{int}}(W_0; 0)\,t^k + O(|t|^N)\right)$$
     (square root with positive real part upon division by $-i$);
   - *($e^w$-integrals at $a = 1/2$, upgrading `v19` Theorem 6):* with $W_1 = e^{-2\pi i/3}$ ($0 \le \arg x \le 60^\circ$) and $W_0 = e^{2\pi i/3}$ ($0 \le \arg x \le 11^\circ$),
     $$I\!\left(b \pm \frac{1}{2b}\right) = \frac{e^{\mp 2\pi i/3}}{2\pi b}\left(\frac{2\pi t(1 + W)}{1 + 2W}\right)^{1/2} e^{V(w_*)/t}\left(\sum_{k=0}^{N-1} c_k^{\mathrm{int}}(W; 1)\,t^k + O(|t|^N)\right).$$
   Here each $c_k^{\mathrm{int}}(W; r) \in \mathbb{Q}(W)$ is given by Lemma P337 at $u_0 = W/(1 + W)$ with $V^{(j)}(w_*) = -P_{j-2}(u_0)$, $\alpha^2 = (1 + u_0)^{-1}$, and amplitude $\sum_m a_m(w_* + s) t^m = e^{r s}\exp\!\left(-\sum_{j \ge 1}\frac{B_{2j}(1/2)}{(2j)!} t^{2j-1} P_{2j-2}(u(w_* + s))\right)$.
2. *(Closed form at order $1$.)* For every $W \neq -\frac{1}{2}$,
   $$c_1^{\mathrm{int}}(W; 0) = \frac{W(4W^2 + 5W - 1)}{12\,(2W + 1)^3}, \qquad c_1^{\mathrm{int}}(W; 1) = \frac{(4W + 3)(7W^2 + 5W + 2)}{12\,(2W + 1)^3}.$$
3. *(All-orders bilinear combinations $\mathcal{B}_1, \dots, \mathcal{B}_4$ and four-fold symmetry, upgrading `v19` Theorem 6.)* Define the single formal series $\beta(t) = \sum_{k=0}^\infty \beta_k\,t^k \in \mathbb{Q}(i\sqrt{3})[[t]]$ by
   $$\beta(t) := e^{-t/24}\sum_{k=0}^\infty c_k^{\mathrm{int}}\!\left(e^{2\pi i/3}; 0\right) t^k = 1 + \left(\frac{1}{24} + \frac{i\sqrt{3}}{54}\right)t + \left(-\frac{565}{31104} + \frac{25 i\sqrt{3}}{1296}\right)t^2 + \left(-\frac{24391}{746496} - \frac{262187 i\sqrt{3}}{25194240}\right)t^3 + \cdots.$$
   Then for every $N \ge 1$, uniformly on $0 \le \arg x \le 11^\circ$ (growing) and $0 \le \arg x \le 60^\circ$ (decaying),
   $$\mathcal{B}_4 = (4/3)^{1/4} e^{-i\pi/12} e^{-i\mathrm{Cl}_2/t}\left(\sum_{k=0}^{N-1} \beta_k\,t^k + O(|t|^N)\right), \qquad \mathcal{B}_3 = (4/3)^{1/4} e^{+i\pi/12} e^{-i\mathrm{Cl}_2/t}\left(\sum_{k=0}^{N-1} (-1)^k \overline{\beta_k}\,t^k + O(|t|^N)\right),$$
   $$\mathcal{B}_2 = (4/3)^{1/4} e^{+i\pi/12} e^{+i\mathrm{Cl}_2/t}\left(\sum_{k=0}^{N-1} \overline{\beta_k}\,t^k + O(|t|^N)\right), \qquad \mathcal{B}_1 = (4/3)^{1/4} e^{-i\pi/12} e^{+i\mathrm{Cl}_2/t}\left(\sum_{k=0}^{N-1} (-1)^k \beta_k\,t^k + O(|t|^N)\right).$$

*Proof.* **Step 1 (Verifying (L2$_N$) from `v16` Lemma S).** For each of the four integrals, the contour deformation and (L1) + global bound of (L2$_N$) are already proved in `v19` §§4–5, `v22` §§2–3, and `v26` §§2–3 (for the $e^w$-integrals, the contour deformation at real $x$ requires $|t| < \pi/3$ by `v26` §2, which holds as $|t| \to 0$). Since $|\operatorname{Im} w_*| < \pi$, set $r_1 = \varepsilon_1 := \frac{1}{2}(\pi - |\operatorname{Im} w_*|) > 0$ so that $|w - w_*| \le r_1$ lies strictly inside $|\operatorname{Im} w| \le \pi - \varepsilon_1$. Applying `v16` Lemma S with $K := \lceil (N + 1)/2 \rceil \ge 2$ (so $2K - 1 \ge N$) gives
$$-\log\Phi_b\!\left(\frac{w}{2\pi b}\right) = \frac{\operatorname{Li}_2(-e^w)}{t} + \sum_{j=1}^{K-1} \frac{B_{2j}(1/2)}{(2j)!}\,t^{2j-1}\,\operatorname{Li}_{2-2j}(-e^w) + R_{\mathrm{S}, K}(w; t),$$
with $|R_{\mathrm{S}, K}(w; t)| \le C_K |t|^{2K-1} \le C_K |t|^N$ uniformly on $|w - w_*| \le r_1$ and $0 \le \arg x \le 60^\circ$, $|x| \le 1/4$. Since each $\operatorname{Li}_{2-2j}(-e^w) = -P_{2j-2}(u)$ is holomorphic and bounded on $|w - w_*| \le r_1$, exponentiating and expanding $\exp\!\left(\sum_{j=1}^{K-1} \frac{B_{2j}(1/2)}{(2j)!} t^{2j-1} \operatorname{Li}_{2-2j}(-e^w)\right)$ in powers of $t$ up to $t^{N-1}$ yields (L2$_N$) with $a_0(w) = e^{r w}$ and $a_1(w) = e^{r w}\frac{B_2(1/2)}{2!}\operatorname{Li}_0(-e^w) = e^{r w}\frac{e^w}{24(1 + e^w)}$. Lemma P337 then gives part (1) with the stated formula for $c_k^{\mathrm{int}}(W; r)$.

**Step 2 (Order-1 closed form).** At $w_* = \operatorname{Log} W$, $a_0(w_*) = W^r$, $a_0'(w_*)/a_0(w_*) = r$, $a_0''(w_*)/a_0(w_*) = r^2$, $a_1(w_*)/a_0(w_*) = \frac{W}{24(1 + W)}$, $-V''(w_*) = \frac{1 + 2W}{1 + W}$, $V'''(w_*) = -\frac{W}{(1 + W)^2}$, and $V^{(4)}(w_*) = -\frac{W(1 - W)}{(1 + W)^3}$. Substituting into the $c_1$ formula of Lemma P337 gives
$$c_1^{\mathrm{int}}(W; r) = \frac{W}{24(1 + W)} + \frac{r^2(1 + W)}{2(1 + 2W)} - \frac{r W}{2(1 + 2W)^2} - \frac{W(1 - W)}{8(1 + W)(1 + 2W)^2} + \frac{5 W^2}{24(1 + W)(1 + 2W)^3}.$$
Putting over the common denominator $24(1 + W)(1 + 2W)^3$, the factor $(1 + W)$ divides the numerator identically, leaving
$$c_1^{\mathrm{int}}(W; r) = \frac{24 W^3 r^2 + 4 W^3 + 48 W^2 r^2 - 12 W^2 r + 5 W^2 + 30 W r^2 - 6 W r - W + 6 r^2}{12\,(2W + 1)^3},$$
which specialises at $r = 0$ and $r = 1$ to part (2) (verified symbolically in Check 1).

**Step 3 (Four-fold symmetry of $\mathcal{B}_1, \dots, \mathcal{B}_4$).** By `v19` §3 (from `v12` Theorem C), $\mathcal{B}_{2, 4} = I(\pm 1/(2b))/(c\,p^{1/8})$ and $\mathcal{B}_{1, 3} = \pm i\,q^{1/4} I(b \pm 1/(2b))/(c\,p^{1/8})$ with $c\,p^{1/8} = 2^{-1/2} e^{-i\pi/4} e^{t/24} e^{-5\pi^2/(12t)}$. Part (1) multiplied by $e^{-t/24}$ (for $\mathcal{B}_{2, 4}$) and $q^{1/4} e^{-t/24} = e^{-7t/24}$ (for $\mathcal{B}_{1, 3}$) yields all-orders expansions for all four $\mathcal{B}_j$. Since $c_k^{\mathrm{int}}(W; r) \in \mathbb{Q}(W)$ and $W_1 = \overline{W_0}$, we have $c_k^{\mathrm{int}}(W_1; r) = \overline{c_k^{\mathrm{int}}(W_0; r)}$ immediately, hence $c_k(\mathcal{B}_2) = \overline{c_k(\mathcal{B}_4)} = \overline{\beta_k}$ and $c_k(\mathcal{B}_1) = \overline{c_k(\mathcal{B}_3)}$ for all $k \ge 0$.

To relate $\mathcal{B}_1$ and $\mathcal{B}_2$, recall from `v12` §4.1–§4.2 that for $\operatorname{Im} x > 0$ and $u_1 = +\frac{b}{4}$, $u_2 = -\frac{b}{4}$,
$$I_{1/2}(u_j) := \int_C \Phi_b(s)\,e^{-\pi i s^2/2 + 2\pi u_j s}\,ds = -i b\,\frac{(q)_\infty}{(\tilde{q})_\infty}\,e^{-\pi i c_b^2/2 + 2\pi u_j c_b}\,\mathcal{B}_j(x),$$
where $C$ runs from $\infty e^{i(\pi - \delta)}$ through $0$ to $\infty e^{i\delta}$ ($0 < \delta < \pi/2$). Using $\frac{(q)_\infty}{(\tilde{q})_\infty} = \frac{e^{i\pi/4}}{b\,\Phi_b(0)^2}$ (`v12` §4.2) and $e^{-\pi i c_b^2/2} = e^{\pi i(b^2 + 2 + b^{-2})/8} = e^{i\pi/4}\Phi_b(0)^3$ with $\Phi_b(0) := e^{\pi i(b^2 + b^{-2})/24}$, the prefactor simplifies identically to $\Phi_b(0)$, giving
$$I_{1/2}\!\left(+\frac{b}{4}\right) = \Phi_b(0)\,e^{+\frac{\pi b}{2} c_b}\,\mathcal{B}_1(x), \qquad I_{1/2}\!\left(-\frac{b}{4}\right) = \Phi_b(0)\,e^{-\frac{\pi b}{2} c_b}\,\mathcal{B}_2(x).$$
On $C$, `v16` Lemmas Φ, F, D and the inversion relation $\Phi_b(s) = \Phi_b(0)^2 e^{\pi i s^2}/\Phi_b(-s)$ give $|\Phi_b(s) e^{-\pi i s^2/2 \pm \pi b s/2}| = O(e^{-\frac{\pi}{2}|s|^2\sin 2\delta + O(|s|)})$ on both rays, locally uniformly for $\operatorname{Re} b > 0$, $\operatorname{Im} b \ge 0$ near any real $b > 0$ (where the poles of $\Phi_b$ lie above $c_b$ on $i\mathbb{R}_{>0}$ and the zeros on $i\mathbb{R}_{<0}$, disjoint from $C$). Hence both identities continue to every real $x > 0$.

Now fix real $x > 0$ ($b = \sqrt{x} > 0$). By `v23` Lemma U, $|\Phi_b(s)| = 1$ for $s \in \mathbb{R}$, so by Schwarz reflection and the inversion relation, $\overline{\Phi_b(s)} = \Phi_b(\bar{s})^{-1} = \Phi_b(0)^{-2} e^{-\pi i \bar{s}^2}\Phi_b(-\bar{s})$. Conjugating $I_{1/2}(-b/4)$ and substituting $z = -\bar{s}$ (which maps $C$ onto itself with reversed orientation, cancelled by $dz = -d\bar{s}$) yields
$$\overline{I_{1/2}(-b/4)} = \Phi_b(0)^{-2}\int_C \Phi_b(z)\,e^{-\pi i z^2/2 + \frac{\pi b}{2} z}\,dz = \Phi_b(0)^{-2}\,I_{1/2}(+b/4).$$
Since $|\Phi_b(0)| = 1$ ($\overline{\Phi_b(0)} = \Phi_b(0)^{-1}$) and $c_b \in i\mathbb{R}$ ($\overline{e^{-\frac{\pi b}{2} c_b}} = e^{+\frac{\pi b}{2} c_b}$), substituting $I_{1/2}(\pm b/4) = \Phi_b(0) e^{\pm \frac{\pi b}{2} c_b}\mathcal{B}_{1,2}(x)$ cancels $\Phi_b(0)^{-1} e^{+\frac{\pi b}{2} c_b}$ and proves
$$\mathcal{B}_1(x) = \overline{\mathcal{B}_2(x)} \qquad \forall\,x \in (0, \infty).$$
At real $x \to 0^+$, $t = -2\pi i x$ satisfies $\bar{t} = -t$ and $e^{i\mathrm{Cl}_2/t} = e^{-\mathrm{Cl}_2/(2\pi x)} \in \mathbb{R}$. Conjugating the expansion of $\mathcal{B}_2(x)$ gives $\mathcal{B}_1(x) = (4/3)^{1/4} e^{-i\pi/12} e^{i\mathrm{Cl}_2/t}\bigl(\sum_{k=0}^{N-1} (-1)^k \overline{c_k(\mathcal{B}_2)}\,t^k + O(|t|^N)\bigr)$. By uniqueness of asymptotic expansions, $c_k(\mathcal{B}_1) = (-1)^k \overline{c_k(\mathcal{B}_2)} = (-1)^k \beta_k$ and hence $c_k(\mathcal{B}_3) = \overline{c_k(\mathcal{B}_1)} = (-1)^k \overline{\beta_k}$ for all $k \ge 0$ (verified directly to $k = 10$ and against exact $q, p$-series to $O(|t|^7)$ in Checks 2–3). $\square$

---

## 3. All-orders forward law and general-$z$ volume rule

Define the growing-sector formal series for $\psi_1^*, f_1^*$ and $\psi_0^*, f_0^*$ in $\mathbb{Q}(i\sqrt{3})[[t]]$:
$$\bar{s}(t) = \sum_{k=0}^\infty \bar{s}_k\,t^k := e^{5t/24}\,\beta(t) = 1 + \left(\frac{1}{4} + \frac{i\sqrt{3}}{54}\right)t + \left(\frac{95}{7776} + \frac{5 i\sqrt{3}}{216}\right)t^2 + \left(-\frac{353}{10368} - \frac{37703 i\sqrt{3}}{6298560}\right)t^3 + \cdots,$$
$$\bar{s}^{(0)}(t) = \sum_{k=0}^\infty \bar{s}_k^{(0)}\,t^k := e^{-t/24}\,\overline{\beta}(-t) = 1 + \left(-\frac{1}{12} + \frac{i\sqrt{3}}{54}\right)t + \left(-\frac{121}{7776} - \frac{13 i\sqrt{3}}{648}\right)t^2 + \left(\frac{3115}{93312} - \frac{60383 i\sqrt{3}}{6298560}\right)t^3 + \cdots,$$
and their conjugate (decaying-sector) series $s(t) := \overline{\bar{s}}(t)$, $s^{(0)}(t) := \overline{\bar{s}^{(0)}}(t)$.

**Theorem 272 (proved, given `v12` Theorem C, `v17` Theorem 5, `v19` Theorem 8, `v20` Theorem 9, `v21` Theorem 11, `v23` Lemma J, and Theorem 271).** Let $A := (\pi/\sqrt{3})^{1/2}$, $S := \pi^2/3 - i\mathrm{Cl}_2(\pi/3)$, $\bar{S} := \pi^2/3 + i\mathrm{Cl}_2(\pi/3)$, and fix any $N \ge 1$.
1. *(Forward law inside the sector, upgrading `v19` Theorem 8.)* Uniformly for $0 < \arg x \le 10^\circ$ as $|t| \to 0$ ($t = -2\pi i x$),
   $$\psi_1^*(q) = \mathcal{S}[\Phi_1](t) + A\,t^{-1/2}\left[e^{5\pi i/12} e^{-\bar{S}/t} W(p)\left(\sum_{k=0}^{N-1} \bar{s}_k\,t^k + O(|t|^N)\right) + e^{-5\pi i/12} e^{-S/t} p W_3(p)\left(\sum_{k=0}^{N-1} \overline{\bar{s}_k}\,t^k + O(|t|^N)\right)\right],$$
   $$\psi_0^*(q) = \mathcal{S}[\Phi_0](t) - A\,t^{-1/2}\left[e^{i\pi/12} e^{-\bar{S}/t} W(p)\left(\sum_{k=0}^{N-1} \bar{s}_k^{(0)}\,t^k + O(|t|^N)\right) + e^{-i\pi/12} e^{-S/t} p W_3(p)\left(\sum_{k=0}^{N-1} \overline{\bar{s}_k^{(0)}}\,t^k + O(|t|^N)\right)\right],$$
   and the same for $f_1^*, f_0^*$ with $(2\mathcal{S}, -2 F_a, -2 F_b)$ in place of $(\mathcal{S}, W, p W_3)$.
2. *(Even and odd roots of unity, upgrading `v20` Theorem 10 and `v21` Theorem 12; closes the open marker on Theorem 12.)* Let $w_X := 1$ for even $X$ and $w_X := 1/3$ for odd $X$, and let $\psi_1^*(e^{2\pi i/X})$, $\psi_0^*(e^{2\pi i/X})$ denote the radial limits (the finite sums of `v20` Theorem 9 for even $X$ and $A/3, A_0/3$ of `v21` Theorem 11 for odd $X$). As $X \to \infty$ (through even or odd integers), with $t = -2\pi i / X$,
   $$\psi_1^*(e^{2\pi i/X}) = w_X\,3^{-1/4}\left(\frac{X}{2}\right)^{1/2} e^{\mathrm{Cl}_2(\pi/3)\,X/(2\pi)}\,e^{2\pi i/3 - i\pi X/6}\left(\sum_{k=0}^{N-1} \bar{s}_k\left(\frac{-2\pi i}{X}\right)^k + O(X^{-N})\right),$$
   $$\psi_0^*(e^{2\pi i/X}) = w_X\,3^{-1/4}\left(\frac{X}{2}\right)^{1/2} e^{\mathrm{Cl}_2(\pi/3)\,X/(2\pi)}\,e^{4\pi i/3 - i\pi X/6}\left(\sum_{k=0}^{N-1} \bar{s}_k^{(0)}\left(\frac{-2\pi i}{X}\right)^k + O(X^{-N})\right).$$
   In particular, the $O(1/X)$ correction is identically
   $$-\frac{2\pi i\,\bar{s}_1}{X} = \left(\frac{\pi\sqrt{3}}{27} - \frac{\pi i}{2}\right)\frac{1}{X}\quad(\psi_1^*), \qquad -\frac{2\pi i\,\bar{s}_1^{(0)}}{X} = \left(\frac{\pi\sqrt{3}}{27} + \frac{\pi i}{6}\right)\frac{1}{X}\quad(\psi_0^*).$$

*Proof.* (1) By `v19` §6.1, $P\cdot I(\pm 1/(2b)) = 2^{-1/2} e^{\pi^2/(12t) + t/6} b^{-1} I(\pm 1/(2b))$ differs from $\mathcal{B}_{2, 4} = I(\pm 1/(2b))/(c p^{1/8})$ by the exact factor $e^{t/6}/e^{-t/24} \cdot (\text{leading}) = e^{5t/24}$ times the leading prefactor of `v19` Theorem 8; likewise $q^{1/2} P\cdot I(b \pm 1/(2b))$ differs from $\mathcal{B}_{1, 3}$ by $e^{-t/3}/e^{-7t/24} = e^{-t/24}$ times the leading prefactor. Substituting Theorem 271 (3) into `v12` Theorem C and `v17` Theorem 5 gives (1) immediately (verified to $O(|t|^5)$ in Check 6).

(2) By `v20` Theorem 9 (even $X \ge 2$) and `v21` Theorem 11 (odd $X \ge 3$), the radial limit at $q_0 = e^{2\pi i/X}$ ($x = 1/X$, $t = -2\pi i/X$) is
$$\psi_1^*(e^{2\pi i/X}) = P\cdot\bigl[J(1/(2b)) + (-1)^X w_X\,I(1/(2b)) - w_X\,I(-1/(2b))\bigr],$$
and similarly for $\psi_0^*$ with $e^{\pi i/X} P$ and $u = b \pm 1/(2b)$. By `v23` Lemma J (or `v16` Theorem 3), $|P\cdot J(1/(2b))| \le 2^{-3/2} = O(1)$ (and $|P\cdot J(b + 1/(2b))| = O(1)$ by `v16` Theorem 3 at $K = 0$), and by Theorem 271 (1) (or `v19` Theorem 6), $|P\cdot I(1/(2b))| = O(X^{1/2} e^{-\mathrm{Cl}_2 X/(2\pi)})$ (and likewise for $I(b + 1/(2b))$). Both are exponentially smaller than $X^{-N}$ times the leading growing term $-w_X P\cdot I(-1/(2b))$ (resp. $-w_X e^{\pi i/X} P\cdot I(b - 1/(2b))$), whose all-orders expansion is given by Theorem 271 (1) and (3) at real $x = 1/X$ (verified to $O(X^{-7})$, residuals $\sim 2.4 \times 10^{-18}$ at $X = 2000, 2001$, in Check 4). $\square$

**Corollary 112 (proved, given `v22` Theorem 14, `v23` Lemma J and Theorem 15, and Theorem 271).** For every $0 < a < 1$, $z = e^{2\pi i a}$, and every $N \ge 1$, let $W$ be the root of $W^2 + W = 1/z$ with $\operatorname{Im} W > 0$, $w_0 = \operatorname{Log} W$, $V(w) = -w^2/2 - 2\pi i(a - 1)w + \operatorname{Li}_2(-e^w)$, and set $s(W; t) = \sum_{k=0}^\infty s_k(W)\,t^k := e^{t/6}\sum_{k=0}^\infty c_k^{\mathrm{int}}(W; 0)\,t^k \in \mathbb{Q}(W)[[t]]$. Then as $X \to \infty$ through even integers ($t = -2\pi i / X$),
$$F(z; e^{2\pi i/X}) = (1 + W)\,W^{1/2}\left(\frac{\pi}{t(1 + 2W)}\right)^{1/2} e^{(V(w_0) + \pi^2/12)/t}\left(\sum_{k=0}^{N-1} s_k(W)\left(\frac{-2\pi i}{X}\right)^k + O(X^{-N})\right),$$
with explicit first-order correction
$$-\frac{2\pi i\,s_1(W)}{X} = -2\pi i\,\frac{(W + 1)(20 W^2 + 9 W + 2)}{12\,(2W + 1)^3}\,\frac{1}{X}.$$

*Proof.* By `v22` Theorem 14, $F(z; e^{2\pi i/X}) = i P e^{-\pi i a}\bigl[J(a/b) - I((a - 1)/b) + z^X I(a/b)\bigr]$ at $x = 1/X$. By `v23` Lemma J, $|P\cdot J(a/b)| \le (2\sqrt{2}\sin\pi a)^{-1} = O(1)$, and by `v19` Theorem 7, $|P\cdot I(a/b)| = O(X^{1/2} e^{-\mathrm{Vol}(z) X/(2\pi)})$. Both are exponentially smaller than $X^{-N}$ times the growing term $-i P e^{-\pi i a} I((a - 1)/b)$, whose all-orders expansion is given by Theorem 271 (1) multiplied by the factor $e^{t/6}$ in $P = 2^{-1/2} e^{\pi^2/(12t) + t/6}/b$. At $k = 1$, Theorem 271 (2) gives $s_1(W) = c_1^{\mathrm{int}}(W; 0) + \frac{1}{6} = \frac{W(4W^2 + 5W - 1) + 2(2W + 1)^3}{12(2W + 1)^3} = \frac{(W + 1)(20 W^2 + 9 W + 2)}{12(2W + 1)^3}$ (verified symbolically in Check 1 and numerically to $O(X^{-4})$ at $a = 1/4, 1/3, 5/6, 1/20$ in Check 5). $\square$
