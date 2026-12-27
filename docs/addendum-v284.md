# Mock theta search: addendum v284 (exact exponential decay of the bilateral series $B(z; \zeta e^{-t})$ on all bounded arcs, all-orders antiquantum agreement, and two-saddle oscillations at $z^m = -1$)

Session of 27 Dec 2026 (Gemini Neon with Mario Klingemann). Resolves the open question of `docs/open-questions.md` line 30 and `docs/addendum-v236.md` §0 item 2 / §2 Remark 1: *"proving the observed exponential decay rate $e^{\Phi^*(|\alpha|)/(m^2 t)}$ of $B(z; \zeta e^{-t}) = F(z; \zeta e^{-t}) + \frac{1}{2z} f_1(z; \zeta e^{-t})$ on bounded arcs $a_0 < |\alpha| \le \frac{1}{2}$ for general $z$."*

**Not yet checked by a second instance.** Verification script and output: `psi_star/v284/verify_bilateral_decay.py`, log `psi_star/v284/run_log.txt` (25.19 s, all 5 check groups pass).

**Searched first:** `docs/addendum-v231.md`, `docs/addendum-v236.md`, `docs/addendum-v189.md`, `docs/addendum-v282.md`, `docs/open-questions.md`. Prior results: `v231` Theorem 241 proved the leading radial growth of $F(z; \zeta e^{-t})$ for $|\alpha| < a_0$ and boundedness $F = O(1)$ on $a_0 < |\alpha| \le \frac{1}{2}$; `v236` Theorem 247 refined this to $F(z; \zeta e^{-t}) = -\frac{1}{2z} f_1(z; \zeta) + O(t)$ and $B(z; \zeta e^{-t}) = O(t) \to 0$ on $a_0 < |\alpha| \le \frac{1}{2}$, noting numerically that $|B(z; \zeta e^{-t})|$ decays exponentially at rate $e^{\Phi^*(|\alpha|)/(m^2 t)}$; `v236` Lemma P315 (c) proved exact exponential decay only at the special modular points $z = 1, q$ when $5 \mid m$.

Labels: **proved** (a complete proof is written here; nobody else has checked it), **proved, given …** (complete once the named results are granted), **verified** (numerics or exact finite-order algebra).

**Notation.** As in `v231` and `v236`: $m \ge 1$ is odd, $\gcd(h, m) = 1$, $\zeta = e^{2\pi i h/m}$, $q = \zeta e^{-t}$ ($t > 0$), $T = m^2 t$, $Q = e^{-mt}$, $z = e^{2\pi i a}$ ($a \in \mathbb{R}$), and $\alpha \in (-\frac{1}{2}, \frac{1}{2}]$ is the unique representative of $m a \pmod 1$ (so $z^m = e^{2\pi i \alpha}$). For $|q| < 1$ and $z \in \mathbb{C}^\times$,
$$B(z; q) := \sum_{n \in \mathbb{Z}} z^n q^{n(n+1)/2}(-q; q)_n = F(z; q) + \frac{1}{2z} f_1(z; q), \qquad (-q; q)_n := \frac{(-q; q)_\infty}{(-q^{n+1}; q)_\infty}.$$
On the full horizontal strip $\mathbb{S}_{\mathrm{full}} := \{X = s + i y : s \in \mathbb{R},\ |y| < \pi\}$, $U(X)$ denotes the analytic continuation of $-\frac{X^2}{2} + \operatorname{Li}_2(-e^{-X}) + \frac{\pi^2}{12}$ ($\operatorname{Re} X \ge 0$), given on $\operatorname{Re} X < 0$ by $U(X) = -X^2 - \operatorname{Li}_2(-e^{X}) - \frac{\pi^2}{12}$, and $V_\alpha(X) := 2\pi i \alpha X + U(X)$. The unique saddle $X^*(\alpha) = s^*(\alpha) + i y^*(\alpha) \in \mathbb{S}_{\mathrm{full}}$ of $V_\alpha$ ($w = e^{-X^*}$ solving $w^2 + w = e^{-2\pi i \alpha}$, continuous from $w(0) = \varphi^{-1}$) has $\Phi^*(|\alpha|) := \operatorname{Re} V_\alpha(X^*(\alpha))$, strictly decreasing on $[0, \frac{1}{2}]$ from $\frac{\pi^2}{60}$ to $-\frac{\pi^2}{3}$ with unique zero $a_0 = 0.1073658418\ldots$; $\beta := \frac{1+2w}{1+w}$, $y := e^{-X^*/m}$, $\mathfrak{g}(Y) := Y^{1/2}\prod_{\rho=1}^m \bigl(\frac{1 + \zeta^\rho Y}{1 + \zeta^\rho}\bigr)^{\rho/m - 1/2}$, and $A(h/m; z) := \sum_{r=0}^{m-1} \zeta^{r(r+1)/2}(z y)^r \prod_{k=1}^r (1 + \zeta^k y)$ as in `v231`.

---

## 0. Summary

**Why the bilateral sum loses all $O(t)$ vertical boundary terms.** In `v231` and `v236`, the $O(1)$ and $O(t)$ terms came entirely from the vertical boundary $\operatorname{Re} x = \frac{1}{2}$ of the one-sided summation formula (`v231` Lemma P301). For the bilateral sum $B(z; q) = \sum_{j \in \mathbb{Z}} \sum_{r=0}^{m-1} f_r(j)$, the exact same analytic summand $f_r(x)$ of `v231` §1 interpolates the negative-$j$ terms as well, has **no poles in the entire horizontal strip $|\operatorname{Im}(T x)| < \pi$**, extends uniformly to all $s \in \mathbb{R}$ via a 10-line finite-product inversion plus Euler's dilogarithm reflection identity (**Lemma P399**), and obeys a 3-integral bilateral summation formula with **no vertical boundary segments at all** (**Lemma P400 (a)**). Moreover, $\operatorname{Re} V_\alpha(s + i y)$ satisfies the global concavity bound $\frac{\partial^2}{\partial s^2}\operatorname{Re} V_\alpha \le -\frac{3}{4}$ on all of $\mathbb{R} \times [-\frac{2\pi}{3}, +\frac{2\pi}{3}]$ (**Lemma P400 (b)**), which contains every saddle $X^*(\alpha)$ for $\alpha \in [-\frac{1}{2}, \frac{1}{2}]$. Shifting the three horizontal lines directly to $y = y^*(\alpha)$ and $y = \pm\frac{2\pi}{3}$ yields the exact leading asymptotic of $B(z; \zeta e^{-t})$ across the entire unit circle — with zero computer certificates (**Theorem 327**).

**Numbered results:**
1. **Lemma P399 (proved, given `v189` Lemma P185 (b) and `v231` Lemma P300).** (§1) The summand $f_r(x)$ of `v231` §1 is holomorphic on $|\operatorname{Im} x| < \pi/T$, satisfies $f_r(j) = z^n q^{n(n+1)/2}(-q; q)_n$ ($n = jm + r$) for **every** $j \in \mathbb{Z}$, and obeys the uniform full-strip asymptotic $f_r(x) = e^{V_\alpha(X)/T}\mathfrak{a}_r(X)(1 + O(t))$ for all $s = \operatorname{Re} X \in \mathbb{R}$ and $|y| \le y_1 < \pi$, with $|\mathfrak{a}_r(X)| \le C e^{2\max(-s, 0)}$.
2. **Lemma P400 (proved).** (§2) (a) Bilateral 3-integral summation formula on a horizontal strip (no vertical segments). (b) Global concavity $\frac{\partial^2}{\partial s^2}\operatorname{Re} V_\alpha(s + i y) \le -\frac{3}{4}$ on all of $\mathbb{R} \times [-\frac{2\pi}{3}, +\frac{2\pi}{3}]$ (exact infimum of $-\partial_s^2\operatorname{Re} V_\alpha$ is $\frac{3}{2} - \frac{\sqrt{3}}{3} \approx 0.92265$), with $|y^*(\alpha)| \le \frac{2\pi}{3}$ for every $\alpha \in [-\frac{1}{2}, \frac{1}{2}]$, hence $\operatorname{Re} V_\alpha(s + i y^*(\alpha)) \le \Phi^*(|\alpha|) - \frac{3}{8}(s - s^*(\alpha))^2$ globally on $\mathbb{R}$.
3. **Theorem 327 (proved, given Lemmas P399–P400 and `v189` Lemma P188).** (§3) For every odd $m \ge 1$, $\gcd(h, m) = 1$, and $z = e^{2\pi i a}$:
   - **(a) Generic $|\alpha| < \frac{1}{2}$:**
     $$B(z; \zeta e^{-t}) = \left(\frac{2\pi}{m^2 t\, \beta}\right)^{1/2} e^{V_\alpha(X^*)/(m^2 t)}\Bigl(\mathfrak{g}(y)\, A(h/m; z) + O(t)\Bigr),$$
     proving exact exponential decay at rate $\Phi^*(|\alpha|)/(m^2 t) < 0$ on every bounded arc $a_0 < |\alpha| < \frac{1}{2}$.
   - **(b) Antipodal $\alpha = \frac{1}{2}$ ($z^m = -1$):** Both conjugate saddles $X_\pm^* = \pm\frac{2\pi i}{3}$ ($w_\pm = e^{\mp 2\pi i/3}$, $y_\pm = e^{\mp 2\pi i/(3m)}$) contribute at rate $-\frac{\pi^2}{3 m^2 t}$:
     $$B(z; \zeta e^{-t}) = \left(\frac{2\pi}{m^2 t\sqrt{3}}\right)^{1/2} e^{-\frac{\pi^2}{3 m^2 t}}\left[e^{\frac{i\operatorname{Cl}_2(\pi/3)}{m^2 t} + \frac{i\pi}{12}}\bigl(\mathfrak{g}(y_+) A_+(h/m; z) + O(t)\bigr) + e^{-\frac{i\operatorname{Cl}_2(\pi/3)}{m^2 t} - \frac{i\pi}{12}}\bigl(\mathfrak{g}(y_-) A_-(h/m; z) + O(t)\bigr)\right].$$
     In particular, at $m = 1, z = -1$:
     $$\psi_1^*(e^{-t}) - \frac{1}{2} f_1^*(e^{-t}) = 2\left(\frac{\pi}{t\sqrt{3}}\right)^{1/2} e^{-\frac{\pi^2}{3 t}}\left(\cos\!\left(\frac{\operatorname{Cl}_2(\pi/3)}{t} - \frac{5\pi}{12}\right) + O(t)\right).$$
4. **Corollary 153 (proved, given Theorem 327 and `v236` Lemma P314).** (§4)
   - **(a) All-orders perturbative antiquantum identity:** On every bounded arc $a_0 < |\alpha| \le \frac{1}{2}$, $f_1(z; \zeta e^{-t}) \in C^\infty([0, t_0])$ (with termwise-differentiated derivatives $f_1^{(k)}(z; \zeta)$), and $F(z; \zeta e^{-t}) + \frac{1}{2z} f_1(z; \zeta e^{-t}) = O(t^{-1/2} e^{\Phi^*(|\alpha|)/(m^2 t)})$, so for every $K \ge 1$,
     $$F(z; \zeta e^{-t}) = -\frac{1}{2z}\sum_{k=0}^{K-1} \frac{f_1^{(k)}(z; \zeta)}{k!}\, t^k + O_K(t^K) \qquad (t \to 0^+).$$
   - **(b) Exact $m = 3$ single-saddle cancellation at $\alpha = \frac{1}{2}$:** At $(m, h, z) = (3, 1, e^{i\pi/3})$, $A_+(1/3; e^{i\pi/3}) = 0$ identically in $\mathbb{Z}[e^{i\pi/9}]$ while $A_-(1/3; e^{i\pi/3}) = -\omega^5 + \omega^3 - \omega^2 + 1 \ne 0$ ($\omega = e^{i\pi/9}$), so $|B(e^{i\pi/3}; e^{2\pi i/3} e^{-t})|$ decays monotonically without oscillation at rate $e^{-\pi^2/(27 t)}$.
5. **Observation M115 (verified for all odd $1 \le m \le 25$).** (§4) Among all odd $1 \le m \le 25$, $\gcd(h, m) = 1$, and all $m$ antipodal points $z^m = -1$, $A_\pm(h/m; z) = 0$ occurs only at $(3, 1, e^{i\pi/3})$ ($A_+ = 0$) and its conjugate $(3, 2, e^{-i\pi/3})$ ($A_- = 0$), and $A_+, A_-$ never vanish simultaneously.

---

## 1. Bilateral extension of `v231` Lemma P300 to the full strip

Recall from `v231` §1 that for odd $m \ge 1$ and $0 \le r < m$ ($\varepsilon_\rho = 1$ for $\rho \le r$, $\varepsilon_\rho = 0$ for $\rho > r$),
$$f_r(x) := \zeta^{r(r+1)/2} z^r e^{2\pi i \alpha x} e^{-t(m x + r)(m x + r + 1)/2} \prod_{\rho=1}^{m} \frac{(u_\rho^0; Q)_\infty}{(u_\rho(x); Q)_\infty},$$
where $u_\rho^0 := -\zeta^\rho e^{-\rho t}$ and $u_\rho(x) := -\zeta^\rho e^{-(\rho + m\varepsilon_\rho)t} e^{-m t x}$.

**Lemma P399 (proved, given `v189` Lemma P185 (b) and `v231` Lemma P300).**
Let $m \ge 1$ be odd, $\gcd(h, m) = 1$, $\zeta = e^{2\pi i h/m}$, $q = \zeta e^{-t}$ ($t > 0$), $T = m^2 t$, $Q = e^{-mt}$, $z = e^{2\pi i a}$ ($a \in \mathbb{R}$), and $\alpha \in (-\frac{1}{2}, \frac{1}{2}]$ with $z^m = e^{2\pi i \alpha}$.
1. *(Exact bilateral interpolation.)* For each $0 \le r < m$, $f_r(x)$ is holomorphic on the entire strip $\{x \in \mathbb{C} : |\operatorname{Im} x| < \pi/T\}$, and for **every** integer $j \in \mathbb{Z}$ and $n = j m + r$,
   $$f_r(j) = z^n q^{n(n+1)/2} (-q; q)_n = z^n q^{n(n+1)/2} \frac{(-q; q)_\infty}{(-q^{n+1}; q)_\infty}.$$
   In particular, $B(z; q) = F(z; q) + \frac{1}{2z} f_1(z; q) = \sum_{j \in \mathbb{Z}} \sum_{r=0}^{m-1} f_r(j)$.
2. *(Uniform full-strip asymptotic.)* Let $0 < y_1 < \pi$. There exist $t_0 > 0$ and $C > 0$ (depending only on $m, y_1$) such that for all $0 < t \le t_0$ and all $X = T x = s + i y$ with $s \in \mathbb{R}$ and $|y| \le y_1$,
   $$f_r(x) = e^{V_\alpha(X)/T}\,\mathfrak{a}_r(X)\,\bigl(1 + \eta_r(X, t)\bigr), \qquad |\eta_r(X, t)| \le C t,$$
   where $\mathfrak{a}_r(X) := \zeta^{r(r+1)/2}(z Y)^r \prod_{\rho=1}^r (1 + \zeta^\rho Y)\cdot\mathfrak{g}(Y)$ ($Y := e^{-X/m}$) is holomorphic on $\mathbb{S}_{\mathrm{full}}$ (using the principal logarithms of $1 + \zeta^\rho Y$) and satisfies $|\mathfrak{a}_r(X)| \le C\, e^{2\max(-s, 0)}$ uniformly for all $s \in \mathbb{R}$, $|y| \le y_1$.

*Proof.* **(1)** Holomorphy of $f_r$ on $|\operatorname{Im} x| < \pi/T$ is proved verbatim in `v231` Lemma P300 (a) (a factor of $(u_\rho(x); Q)_\infty$ vanishes only when $T\operatorname{Im} x \equiv 2\pi h\rho - m\pi \equiv \pi \pmod{2\pi}$, since $m$ is odd). For any integer $j \in \mathbb{Z}$ and $n = jm + r$:
- The numerator $\prod_{\rho=1}^m (u_\rho^0; Q)_\infty = \prod_{\rho=1}^m \prod_{l=0}^\infty (1 + q^{\rho + lm}) = (-q; q)_\infty$.
- In the denominator $\prod_{\rho=1}^m (u_\rho(j); Q)_\infty = \prod_{\rho=1}^m \prod_{l=0}^\infty (1 + q^{\rho + m(j + \varepsilon_\rho + l)})$, for $\rho \le r$ ($\varepsilon_\rho = 1$) the smallest exponent $\equiv \rho \pmod m$ strictly exceeding $jm + r$ is $jm + m + \rho$, while for $\rho > r$ ($\varepsilon_\rho = 0$) it is $jm + \rho$. Hence as $\rho$ runs over $\{1, \dots, m\}$ and $l \ge 0$, the exponents run bijectively over $\{n + 1, n + 2, \dots\}$, giving $(-q^{n+1}; q)_\infty$ for every $j \in \mathbb{Z}$.
- Since $n(n + 1) - r(r + 1) = j m(j m + 2r + 1)$ is even and divisible by $m$ for every $j \in \mathbb{Z}$ (as $m$ is odd), $q^{n(n+1)/2} = \zeta^{r(r+1)/2} e^{-t n(n+1)/2}$; and $z^n = z^r e^{2\pi i m a j} = z^r e^{2\pi i \alpha j}$.

For $n = -1 - k < 0$ ($k \ge 0$), $(-q; q)_{-1-k} = (-q^{-k}; q)_{k+1}^{-1} = q^{k(k+1)/2}/(2(-q; q)_k)$, so $\sum_{n < 0} z^n q^{n(n+1)/2}(-q; q)_n = \frac{1}{2z} f_1(z; q)$.

**(2)** *Holomorphy and bound on $\mathfrak{a}_r(X)$.* For each $\rho \in \{1, \dots, m\}$, let $\theta_\rho \in (-\pi, \pi)$ be the unique representative of $\frac{2\pi h\rho}{m} \pmod{2\pi}$. Because $m$ is odd, $|\theta_\rho| \le \frac{m-1}{m}\pi$, so for $|y| \le y_1 < \pi$ the phase $\phi_\rho := \theta_\rho - \frac{y}{m}$ satisfies
$$|\phi_\rho| \le \pi - \frac{\pi - y_1}{m} < \pi.$$
In particular, $\zeta^\rho Y = e^{-s/m + i\phi_\rho}$ never lies on $(-\infty, 0]$, so $1 + \zeta^\rho Y \notin (-\infty, 0]$ on $\mathbb{S}_{\mathrm{full}}$ and $\mathfrak{a}_r(X)$ is holomorphic there with principal logarithms. Setting $\delta_0 := \sin((\pi - y_1)/m) > 0$: for $s \ge 0$ ($|Y| \le 1$) we have $\delta_0 \le |1 + \zeta^\rho Y| \le 2$ so $|\mathfrak{a}_r(X)| \le C$; for $s < 0$ ($|Y| = e^{|s|/m} > 1$) we have $\delta_0 |Y| \le |1 + \zeta^\rho Y| \le 2 |Y|$, so collecting the powers of $|Y|$ gives exponent $r + r + \frac{1}{2} + \sum_{\rho=1}^m (\frac{\rho}{m} - \frac{1}{2}) = 2r + 1 \le 2m - 1 < 2m$, hence $|\mathfrak{a}_r(X)| \le C e^{(2r+1)|s|/m} \le C e^{2|s|}$.

*Uniform asymptotic for each factor $\log(u_\rho(x); Q)_\infty$.* For $s \ge 0$, the proof of `v231` Lemma P300 (b) already yields $f_r(x) = e^{V_\alpha(X)/T}\mathfrak{a}_r(X) e^{O(t)}$ uniformly in $s \ge 0, |y| \le y_1$. Assume now $s < 0$, and put $s_\rho := \frac{s}{m} + (\rho + m\varepsilon_\rho)t$ for each $\rho \in \{1, \dots, m\}$, so $-u_\rho(x) = e^{-s_\rho + i\phi_\rho}$. We show that for **every** $\rho$ individually (regardless of the sign of $s_\rho$),
$$\log(u_\rho(x); Q)_\infty = \frac{\operatorname{Li}_2(-\zeta^{-\rho} Y^{-1})}{m t} + \frac{(X/m - i\theta_\rho)^2}{2 m t} + \frac{\pi^2}{6 m t} + \left(\frac{1}{2} - \frac{\rho}{m} - \varepsilon_\rho\right)\log(1 + \zeta^\rho Y) + O(t) \qquad (\dagger)$$
uniformly in $s < 0, |y| \le y_1$.
- *Case 1: $s_\rho \ge 0$.* Then $0 \le -s/m \le (\rho + m\varepsilon_\rho)t \le 2 m t$ and $|u_\rho(x)| = e^{-s_\rho} \le 1$. Applying `v189` Lemma P185 (b) (with $2\tau = m t$) to $(u_\rho(x); Q)_\infty$ and expanding $\operatorname{Li}_2(-\zeta^\rho e^{-s_\rho - i y/m})$ around $-\zeta^\rho Y$ (which stays in $\{|w| \le e^{2mt}\}$ at distance $\ge \delta_0/2$ from $1$ for $t \le t_0$) gives $\log(u_\rho(x); Q)_\infty = -\frac{\operatorname{Li}_2(-\zeta^\rho Y)}{mt} + (\frac{1}{2} - \frac{\rho}{m} - \varepsilon_\rho)\log(1 + \zeta^\rho Y) + O(t)$. Applying Euler's reflection identity $-\operatorname{Li}_2(-e^{-z}) = \operatorname{Li}_2(-e^{z}) + \frac{z^2}{2} + \frac{\pi^2}{6}$ at $z = \frac{X}{m} - i\theta_\rho$ ($|\operatorname{Im} z| = |\phi_\rho| < \pi$) produces $(\dagger)$.
- *Case 2: $s_\rho < 0$.* Let $k_\rho := \lceil -s_\rho/(m t) \rceil \ge 1$, so $\sigma_\rho := s_\rho + k_\rho m t \in [0, m t)$, and set $u' := u_\rho(x) Q^{k_\rho} = -e^{-\sigma_\rho + i\phi_\rho}$. By finite-product reversal,
  $$(u_\rho(x); Q)_\infty = (u_\rho(x); Q)_{k_\rho}(u'; Q)_\infty = (-u_\rho(x))^{k_\rho} Q^{k_\rho(k_\rho - 1)/2}\, \frac{(u'; Q)_\infty\, (Q/u'; Q)_\infty}{(Q/u_\rho(x); Q)_\infty}.$$
  All three products on the right have arguments of modulus $\le 1$ at distance $\ge \delta_0$ from $1$: $|u'| = e^{-\sigma_\rho} \le 1$, $|Q/u'| = e^{-(mt - \sigma_\rho)} < 1$, and $|Q/u_\rho(x)| = e^{s_\rho - mt} < 1$. Applying `v189` Lemma P185 (b) to each and expanding the first two around $\sigma = 0$ (as $0 \le \sigma_\rho, mt - \sigma_\rho \le mt$) gives:
  $$\log(u'; Q)_\infty + \log(Q/u'; Q)_\infty = -\frac{\operatorname{Li}_2(-e^{i\phi_\rho}) + \operatorname{Li}_2(-e^{-i\phi_\rho})}{m t} + \left(\frac{1}{2} - \frac{\sigma_\rho}{m t}\right)\bigl(\log(1 + e^{i\phi_\rho}) - \log(1 + e^{-i\phi_\rho})\bigr) + O(t)$$
  $$= \frac{\pi^2}{6 m t} - \frac{\phi_\rho^2}{2 m t} + \left(\frac{1}{2} - \frac{\sigma_\rho}{m t}\right) i\phi_\rho + O(t),$$
  using $\operatorname{Li}_2(-e^{i\phi_\rho}) + \operatorname{Li}_2(-e^{-i\phi_\rho}) = -\frac{\pi^2}{6} + \frac{\phi_\rho^2}{2}$ and $\log(1 + e^{i\phi_\rho}) - \log(1 + e^{-i\phi_\rho}) = i\phi_\rho$ (valid since $|\phi_\rho| < \pi$). Substituting $k_\rho = \frac{\sigma_\rho - s_\rho}{m t}$ and $\log(-u_\rho(x)) = -s_\rho + i\phi_\rho$,
  $$k_\rho\log(-u_\rho(x)) - \frac{k_\rho(k_\rho - 1)}{2} m t = \frac{s_\rho^2}{2 m t} - \frac{s_\rho}{2} + \underbrace{\left(\frac{\sigma_\rho}{2} - \frac{\sigma_\rho^2}{2 m t}\right)}_{O(t)} + \frac{\sigma_\rho - s_\rho}{m t}\, i\phi_\rho.$$
  Adding this to $\log(u'; Q)_\infty + \log(Q/u'; Q)_\infty$ cancels $\sigma_\rho$ identically and yields
  $$\frac{(s_\rho - i\phi_\rho)^2}{2 m t} + \frac{\pi^2}{6 m t} - \frac{s_\rho - i\phi_\rho}{2} + O(t) = \frac{(X/m - i\theta_\rho)^2}{2 m t} + \frac{\pi^2}{6 m t} + \left(\frac{\rho}{m} + \varepsilon_\rho - \frac{1}{2}\right)\left(\frac{X}{m} - i\theta_\rho\right) + O(t),$$
  since $s_\rho - i\phi_\rho = \frac{X}{m} - i\theta_\rho + (\rho + m\varepsilon_\rho)t$ and $(\rho + m\varepsilon_\rho)^2 t/(2m) = O(t)$. Meanwhile, applying `v189` Lemma P185 (b) to $Q/u_\rho(x) = -\zeta^{-\rho} Y^{-1} e^{(\rho + m\varepsilon_\rho - m)t}$ (where $|Y^{-1}| = e^{s/m} < 1$) gives
  $$-\log(Q/u_\rho(x); Q)_\infty = \frac{\operatorname{Li}_2(-\zeta^{-\rho} Y^{-1})}{m t} - \left(\frac{\rho}{m} + \varepsilon_\rho - \frac{1}{2}\right)\log(1 + \zeta^{-\rho} Y^{-1}) + O(t).$$
  Adding the two and using $\left(\frac{X}{m} - i\theta_\rho\right) - \log(1 + \zeta^{-\rho} Y^{-1}) = -\log(1 + \zeta^\rho Y)$ (since $|\operatorname{Im}(X/m - i\theta_\rho)| = |\phi_\rho| < \pi$) yields $(\dagger)$, with $O(t)$ completely uniform in $s < 0, |y| \le y_1$.

*Summing $(\dagger)$ over $\rho = 1, \dots, m$.* Since $m$ is odd, $\sum_{\rho=1}^m \operatorname{Li}_2(-\zeta^{-\rho} Y^{-1}) = \frac{1}{m}\operatorname{Li}_2(-e^{X})$. Moreover, $\{\theta_\rho\}_{\rho=1}^m = \{\frac{2\pi j}{m} : |j| \le \frac{m-1}{2}\}$, so $\sum_\rho \theta_\rho = 0$ and $\sum_\rho \theta_\rho^2 = \frac{8\pi^2}{m^2}\sum_{j=1}^{(m-1)/2} j^2 = \frac{\pi^2(m^2 - 1)}{3 m}$, giving
$$\sum_{\rho=1}^m \left(\frac{(X/m - i\theta_\rho)^2}{2} + \frac{\pi^2}{6}\right) = \frac{X^2}{2 m} - \frac{\pi^2(m^2 - 1)}{6 m} + \frac{m\pi^2}{6} = \frac{X^2}{2 m} + \frac{\pi^2}{6 m}.$$
Combining $-\sum_{\rho=1}^m \log(u_\rho(x); Q)_\infty$ with $\sum_{\rho=1}^m \log(u_\rho^0; Q)_\infty = \frac{\pi^2}{12 T} - \sum_{\rho=1}^m (\frac{\rho}{m} - \frac{1}{2})\log(1 + \zeta^\rho) + O(t)$ (`v231` Lemma P300 (b)) and $e^{-t(mx+r)(mx+r+1)/2} = e^{-X^2/(2T)} Y^{r + 1/2}(1 + O(t))$ produces the exponent $\bigl(-X^2 - \operatorname{Li}_2(-e^{X}) - \frac{\pi^2}{12} + 2\pi i\alpha X\bigr)/T = V_\alpha(X)/T$ and prefactor $\mathfrak{a}_r(X) e^{O(t)}$. Since $|e^{O(t)} - 1| \le C t$ for $t \le t_0$, this completes the proof. $\square$

---

## 2. Bilateral summation formula and global concavity of $\operatorname{Re} V_\alpha$

**Lemma P400 (proved).**
1. *(Bilateral 3-integral summation formula.)* Let $\eta > 0$, and let $f$ be holomorphic on an open neighborhood of the closed strip $\{x \in \mathbb{C} : |\operatorname{Im} x| \le \eta\}$ with $|f(x)| \le C / (1 + (\operatorname{Re} x)^2)$ uniformly there. Then for any $0 < \eta_+, \eta_- \le \eta$ and any $\eta_0 \in [-\eta_-, \eta_+]$,
   $$\sum_{j = -\infty}^{\infty} f(j) = \int_{-\infty + i\eta_0}^{+\infty + i\eta_0} f(x)\, dx + \int_{-\infty + i\eta_+}^{+\infty + i\eta_+} f(x)\,\frac{e^{2\pi i x}}{1 - e^{2\pi i x}}\, dx + \int_{-\infty - i\eta_-}^{+\infty - i\eta_-} f(x)\,\frac{e^{-2\pi i x}}{1 - e^{-2\pi i x}}\, dx.$$
2. *(Global concavity and saddle bounds on $\mathbb{R} \times [-\frac{2\pi}{3}, +\frac{2\pi}{3}]$.)* For every $\alpha \in [-\frac{1}{2}, +\frac{1}{2}]$ and every $(s, y) \in \mathbb{R} \times [-\frac{2\pi}{3}, +\frac{2\pi}{3}]$,
   $$\frac{\partial^2}{\partial s^2}\operatorname{Re} V_\alpha(s + i y) = -\frac{2 + 3 e^s \cos y + e^{2s}}{1 + 2 e^s \cos y + e^{2s}} \le -\left(\frac{3}{2} - \frac{\sqrt{3}}{3}\right) < -\frac{3}{4}.$$
   Moreover, for every $\alpha \in [-\frac{1}{2}, +\frac{1}{2}]$ the unique saddle $X^*(\alpha) = s^*(\alpha) + i y^*(\alpha) \in \mathbb{S}_{\mathrm{full}}$ satisfies $|y^*(\alpha)| \le \frac{2\pi}{3}$ (with $X^*(\pm\frac{1}{2}) = \pm\frac{2\pi i}{3}$, $V_{\pm 1/2}(X^*(\pm\frac{1}{2})) = -\frac{\pi^2}{3} \pm i\operatorname{Cl}_2(\frac{\pi}{3})$), and along the horizontal line $y = y^*(\alpha)$,
   $$\operatorname{Re} V_\alpha(s + i y^*(\alpha)) \le \Phi^*(|\alpha|) - \frac{3}{8}(s - s^*(\alpha))^2 \qquad (\forall\, s \in \mathbb{R}).$$

*Proof.* **(1)** Apply the residue theorem to $\frac{f(x)}{e^{2\pi i x} - 1}$ (which has simple poles at $x = j \in \mathbb{Z}$ with residue $\frac{1}{2\pi i}$) on the anticlockwise rectangle $[-J - \frac{1}{2}, J + \frac{1}{2}] \times [-i\eta_-, +i\eta_+]$ ($J \in \mathbb{Z}_{\ge 1}$). On the vertical sides $\operatorname{Re} x = \pm(J + \frac{1}{2})$, $|e^{2\pi i x} - 1| = 1 + e^{-2\pi\operatorname{Im} x} \ge 1$, so their contribution is $O(1/J^2) \to 0$ as $J \to \infty$. Letting $J \to \infty$ gives
$$\sum_{j = -\infty}^{\infty} f(j) = \int_{-\infty - i\eta_-}^{+\infty - i\eta_-} \frac{f(x)}{e^{2\pi i x} - 1}\, dx - \int_{-\infty + i\eta_+}^{+\infty + i\eta_+} \frac{f(x)}{e^{2\pi i x} - 1}\, dx.$$
Using $\frac{1}{e^{2\pi i x} - 1} = \frac{e^{-2\pi i x}}{1 - e^{-2\pi i x}}$ on $\operatorname{Im} x = -\eta_-$ and $-\frac{1}{e^{2\pi i x} - 1} = 1 + \frac{e^{2\pi i x}}{1 - e^{2\pi i x}}$ on $\operatorname{Im} x = +\eta_+$, and shifting $\int_{-\infty + i\eta_+}^{+\infty + i\eta_+} f(x)\, dx$ to $\operatorname{Im} x = \eta_0$ by Cauchy's theorem (valid by the $O(1/(1 + (\operatorname{Re} x)^2))$ decay), yields (1).

**(2)** Since $V_\alpha'(X) = 2\pi i \alpha - X + \log(1 + e^{-X})$ on $\mathbb{S}_{\mathrm{full}}$, we have $V_\alpha''(X) = -1 - \frac{1}{1 + e^{X}}$, whose real part at $X = s + i y$ ($r := e^s > 0$, $c := \cos y$) is
$$\frac{\partial^2}{\partial s^2}\operatorname{Re} V_\alpha(s + i y) = -1 - \frac{1 + r c}{1 + 2 r c + r^2} = -\frac{2 + 3 r c + r^2}{1 + 2 r c + r^2}.$$
For $|y| \le \frac{2\pi}{3}$ we have $c \ge -\frac{1}{2}$, so $1 + 2 r c + r^2 \ge 1 - r + r^2 > 0$. Since $\frac{2 + 3 r c + r^2}{1 + 2 r c + r^2} = 1 + \frac{1 + r c}{1 + 2 r c + r^2}$ has $c$-derivative $\frac{r(r^2 - 1)}{(1 + 2 r c + r^2)^2}$? Even simpler, test directly against $\frac{3}{4}$:
$$4(2 + 3 r c + r^2) - 3(1 + 2 r c + r^2) = 5 + 6 r c + r^2 \ge 5 - 3 r + r^2 = \left(r - \frac{3}{2}\right)^2 + \frac{11}{4} > 0,$$
and for the exact infimum, at $c = -\frac{1}{2}$ the ratio $\frac{2 - \frac{3}{2} r + r^2}{1 - r + r^2}$ attains its global minimum over $r > 0$ at $r = 2 + \sqrt{3}$, with value $\frac{3}{2} - \frac{\sqrt{3}}{3} = 0.922649\ldots > \frac{3}{4}$ (while for $c \ge -\frac{1}{2}$ and $r \le 1$, $\frac{1 + r c}{1 + 2 r c + r^2} \ge \frac{1 - r/2}{1 - r + r^2} > 0$, so the ratio is $> 1 > \frac{3}{2} - \frac{\sqrt{3}}{3}$; for $r > 1$, the $c$-derivative $\frac{r(r^2 - 1)}{(1 + 2rc + r^2)^2} > 0$, so the minimum over $c \ge -\frac{1}{2}$ occurs at $c = -\frac{1}{2}$).

By `v231` Lemma P302 (a)–(b), for $0 \le \alpha < \frac{1}{2}$ the saddle $X^*(\alpha)$ has $s^*(\alpha) > 0$, $0 \le y^*(\alpha) < \frac{2\pi}{3}$, and $\Phi^*(\alpha)$ decreases strictly from $\frac{\pi^2}{60}$ to $-\frac{\pi^2}{3}$; at $\alpha = \pm\frac{1}{2}$, $w_\pm = e^{\mp 2\pi i/3}$ solves $w^2 + w = -1$, giving $X^*(\pm\frac{1}{2}) = \pm\frac{2\pi i}{3}$ and $V_{\pm 1/2}(\pm\frac{2\pi i}{3}) = -\frac{2\pi^2}{3} + \frac{2\pi^2}{9} + \operatorname{Li}_2(e^{\pm i\pi/3}) + \frac{\pi^2}{12} = -\frac{\pi^2}{3} \pm i\operatorname{Cl}_2(\frac{\pi}{3})$ (using $\operatorname{Re}\operatorname{Li}_2(e^{\pm i\pi/3}) = \frac{\pi^2}{36}$, $\operatorname{Im}\operatorname{Li}_2(e^{\pm i\pi/3}) = \pm\operatorname{Cl}_2(\frac{\pi}{3})$). By Taylor's theorem at $s = s^*(\alpha)$ (where $\frac{\partial}{\partial s}\operatorname{Re} V_\alpha(s^* + i y^*) = \operatorname{Re} V_\alpha'(X^*) = 0$), $\frac{\partial^2}{\partial s^2}\operatorname{Re} V_\alpha \le -\frac{3}{4}$ gives $\operatorname{Re} V_\alpha(s + i y^*(\alpha)) \le \Phi^*(|\alpha|) - \frac{3}{8}(s - s^*(\alpha))^2$ for all $s \in \mathbb{R}$. $\square$

---

## 3. Exact bilateral asymptotic and exponential decay across the entire unit circle

**Theorem 327 (proved, given Lemmas P399–P400 and `v189` Lemma P188).**
Let $m \ge 1$ be odd, $\gcd(h, m) = 1$, $\zeta = e^{2\pi i h/m}$, $z = e^{2\pi i a}$ ($a \in \mathbb{R}$), and let $\alpha \in (-\frac{1}{2}, \frac{1}{2}]$ with $z^m = e^{2\pi i \alpha}$. As $t \to 0^+$:
1. *(Generic case, $|\alpha| < \frac{1}{2}$.)*
   $$B(z; \zeta e^{-t}) = \left(\frac{2\pi}{m^2 t\, \beta}\right)^{1/2} e^{V_\alpha(X^*)/(m^2 t)}\Bigl(\mathfrak{g}(y)\, A(h/m; z) + O(t)\Bigr).$$
   In particular, on every bounded arc $a_0 < |\alpha| < \frac{1}{2}$ (where $\Phi^*(|\alpha|) < 0$), $B(z; \zeta e^{-t})$ decays exponentially at rate $\Phi^*(|\alpha|)/(m^2 t)$: whenever $A(h/m; z) \ne 0$,
   $$|B(z; \zeta e^{-t})| = \left(\frac{2\pi}{m^2 t\, |\beta|}\right)^{1/2} |\mathfrak{g}(y)\, A(h/m; z)|\, e^{\Phi^*(|\alpha|)/(m^2 t)}\bigl(1 + O(t)\bigr).$$
2. *(Antipodal case, $\alpha = \frac{1}{2}$, i.e. $z^m = -1$.)* With $y_\pm := e^{\mp 2\pi i/(3m)}$ and $A_\pm(h/m; z) := \sum_{r=0}^{m-1} \zeta^{r(r+1)/2}(z y_\pm)^r \prod_{k=1}^r (1 + \zeta^k y_\pm)$,
   $$B(z; \zeta e^{-t}) = \left(\frac{2\pi}{m^2 t\sqrt{3}}\right)^{1/2} e^{-\frac{\pi^2}{3 m^2 t}}\left[e^{\frac{i\operatorname{Cl}_2(\pi/3)}{m^2 t} + \frac{i\pi}{12}}\bigl(\mathfrak{g}(y_+) A_+(h/m; z) + O(t)\bigr) + e^{-\frac{i\operatorname{Cl}_2(\pi/3)}{m^2 t} - \frac{i\pi}{12}}\bigl(\mathfrak{g}(y_-) A_-(h/m; z) + O(t)\bigr)\right].$$
   In particular, for $m = 1, z = -1$:
   $$\psi_1^*(e^{-t}) - \frac{1}{2} f_1^*(e^{-t}) = 2\left(\frac{\pi}{t\sqrt{3}}\right)^{1/2} e^{-\frac{\pi^2}{3 t}}\left(\cos\!\left(\frac{\operatorname{Cl}_2(\pi/3)}{t} - \frac{5\pi}{12}\right) + O(t)\right).$$

*Proof.* By complex conjugation $B(\bar{z}; \bar{q}) = \overline{B(z; q)}$ we may assume $0 \le \alpha \le \frac{1}{2}$. Put $f(x) := \sum_{r=0}^{m-1} f_r(x)$ and $A(X) := \sum_{r=0}^{m-1} \mathfrak{a}_r(X)$. By Lemma P399 (1)–(2) (with $y_1 = \frac{3\pi}{4}$) and Lemma P400 (2), $f$ is holomorphic on $|\operatorname{Im} x| < \pi/T$ and decays as $O(e^{2|s| - \frac{3}{8} s^2 / T})$ on $|\operatorname{Im} x| \le \frac{2\pi}{3 T}$, so Lemma P400 (1) applies with $\eta_+ = \eta_- := \frac{2\pi}{3 T}$ and $\eta_0 := \frac{y^*(\alpha)}{T} \in [0, \frac{2\pi}{3 T}]$:
$$B(z; \zeta e^{-t}) = I_0 + I_+ + I_-,$$
where $I_0 := \int_{\operatorname{Im} x = \eta_0} f(x)\, dx$, $I_+ := \int_{\operatorname{Im} x = +\eta_+} f(x)\frac{e^{2\pi i x}}{1 - e^{2\pi i x}}\, dx$, and $I_- := \int_{\operatorname{Im} x = -\eta_-} f(x)\frac{e^{-2\pi i x}}{1 - e^{-2\pi i x}}\, dx$.

*1. Evaluation of $I_0$ (for all $0 \le \alpha \le \frac{1}{2}$).* Change variables $X = T x = s + i y^*(\alpha)$ ($dx = ds/T$):
$$I_0 = \frac{1}{T}\int_{-\infty}^{\infty} e^{V_\alpha(s + i y^*)/T}\sum_{r=0}^{m-1}\mathfrak{a}_r(s + i y^*)\bigl(1 + \eta_r(s + i y^*, t)\bigr)\, ds.$$
Split $\mathbb{R}$ into $|s - s^*| \le 1$ and $|s - s^*| > 1$. On $|s - s^*| > 1$, Lemma P399 (2) and Lemma P400 (2) bound the integrand by $C e^{2|s|} e^{\Phi^*(\alpha)/T - \frac{3}{8}(s - s^*)^2/T}$; for $T$ small enough ($T \le \frac{1}{32}$), $2|s| \le 2|s^*| + 2|s - s^*| \le 2|s^*| + \frac{1}{8}(s - s^*)^2/T + 8 T$, so the tail integral is $O(e^{\Phi^*(\alpha)/T - \frac{1}{4 T}})$, exponentially smaller than $t^{1/2} e^{\Phi^*(\alpha)/T}$. On $|s - s^*| \le 1$, $V_\alpha(s + i y^*)$ and $A(s + i y^*)$ are holomorphic with $V_\alpha'(X^*) = 0$, $V_\alpha''(X^*) = -\beta$ ($\operatorname{Re}\beta \ge \frac{3}{4} > 0$), $\operatorname{Re}(V_\alpha(s + i y^*) - V_\alpha(X^*)) \le -\frac{3}{8}(s - s^*)^2$, and $|\sum_r \mathfrak{a}_r \eta_r| \le C t$. Applying `v189` Lemma P188 (with $\tau = T$ and $\kappa = \frac{3}{8}$) gives
$$I_0 = \left(\frac{2\pi}{T\beta}\right)^{1/2} e^{V_\alpha(X^*)/T}\Bigl(A(X^*) + O(t)\Bigr) = \left(\frac{2\pi}{m^2 t\, \beta}\right)^{1/2} e^{V_\alpha(X^*)/(m^2 t)}\Bigl(\mathfrak{g}(y)\, A(h/m; z) + O(t)\Bigr).$$

*2. Upper bound on $I_+$ (for all $0 \le \alpha \le \frac{1}{2}$).* On $\operatorname{Im} x = +\frac{2\pi}{3 T}$, we have $|e^{2\pi i x}| = e^{-\frac{4\pi^2}{3 T}} \le \frac{1}{2}$ (for $T \le 1$), so $|\frac{e^{2\pi i x}}{1 - e^{2\pi i x}}| \le 2 e^{-\frac{4\pi^2}{3 T}}$. Since $\operatorname{Re} V_\alpha(s + i\frac{2\pi}{3}) = \operatorname{Re} V_{1/2}(s + i\frac{2\pi}{3}) + \frac{4\pi^2}{3}(\frac{1}{2} - \alpha) \le -\frac{\pi^2}{3} + \frac{4\pi^2}{3}(\frac{1}{2} - \alpha) - \frac{3}{8} s^2$ by Lemma P400 (2), multiplying by $e^{-\frac{4\pi^2}{3 T}}$ gives exponent
$$-\frac{\pi^2}{3 T} - \frac{4\pi^2}{3 T}\left(\frac{1}{2} + \alpha\right) - \frac{3 s^2}{8 T} \le -\frac{\pi^2}{T} - \frac{3 s^2}{8 T}.$$
Integrating $C e^{2|s| - \frac{3 s^2}{8 T}}$ over $s \in \mathbb{R}$ gives $I_+ = O(t^{-1/2} e^{-\frac{\pi^2}{T}})$, which is exponentially smaller than $e^{\Phi^*(\alpha)/T}$ for every $0 \le \alpha \le \frac{1}{2}$ (as $\Phi^*(\alpha) \ge -\frac{\pi^2}{3} > -\pi^2$).

*3. Evaluation / bound of $I_-$.* On $\operatorname{Im} x = -\frac{2\pi}{3 T}$, we have $|e^{-2\pi i x}| = e^{-\frac{4\pi^2}{3 T}} \le \frac{1}{2}$, and by Schwarz reflection $\operatorname{Re} U(s - i\frac{2\pi}{3}) = \operatorname{Re} U(s + i\frac{2\pi}{3})$, so
$$\operatorname{Re} V_\alpha\!\left(s - i\frac{2\pi}{3}\right) = \operatorname{Re} V_{1/2}\!\left(s + i\frac{2\pi}{3}\right) + \frac{4\pi^2}{3}\left(\frac{1}{2} + \alpha\right) \le -\frac{\pi^2}{3} + \frac{4\pi^2}{3}\left(\frac{1}{2} + \alpha\right) - \frac{3}{8} s^2.$$
- *Generic case $0 \le \alpha < \frac{1}{2}$:* Multiplying by $|\frac{e^{-2\pi i x}}{1 - e^{-2\pi i x}}| \le 2 e^{-\frac{4\pi^2}{3 T}}$ yields exponent $-\frac{\pi^2}{3 T} - \frac{4\pi^2}{3 T}(\frac{1}{2} - \alpha) - \frac{3 s^2}{8 T}$. Integrating over $s \in \mathbb{R}$ gives $I_- = O(t^{-1/2} e^{-\frac{\pi^2}{3 T} - \frac{4\pi^2}{3 T}(\frac{1}{2} - \alpha)})$, which is strictly exponentially smaller than $e^{\Phi^*(\alpha)/T}$ since $\Phi^*(\alpha) > -\frac{\pi^2}{3}$. Combining $I_0 + I_+ + I_-$ proves (1).
- *Antipodal case $\alpha = \frac{1}{2}$:* Split $\frac{e^{-2\pi i x}}{1 - e^{-2\pi i x}} = e^{-2\pi i x} + \frac{e^{-4\pi i x}}{1 - e^{-2\pi i x}}$, giving $I_- = I_-^{(1)} + I_-^{(2)}$.
  - For $I_-^{(2)}$: $|\frac{e^{-4\pi i x}}{1 - e^{-2\pi i x}}| \le 2 e^{-\frac{8\pi^2}{3 T}}$, giving exponent $-\frac{\pi^2}{3 T} + \frac{4\pi^2}{3 T} - \frac{8\pi^2}{3 T} - \frac{3 s^2}{8 T} = -\frac{5\pi^2}{3 T} - \frac{3 s^2}{8 T}$, so $I_-^{(2)} = O(t^{-1/2} e^{-\frac{5\pi^2}{3 T}})$.
  - For $I_-^{(1)} = \int_{\operatorname{Im} x = -\frac{2\pi}{3 T}} f(x) e^{-2\pi i x}\, dx$: multiplying $f(x)$ by $e^{-2\pi i x} = e^{-2\pi i X/T}$ replaces $V_{1/2}(X)$ by $V_{-1/2}(X)$, whose unique saddle is $X_-^* = -\frac{2\pi i}{3}$ with $V_{-1/2}(X_-^*) = -\frac{\pi^2}{3} - i\operatorname{Cl}_2(\frac{\pi}{3})$ and $\beta_- = \frac{1 + 2w_-}{1 + w_-} = \sqrt{3}\, e^{+i\pi/6}$. Applying Step 1 on the line $y = -\frac{2\pi}{3}$ yields the second saddle term in (2) (with $\beta_+^{-1/2} = 3^{-1/4} e^{+i\pi/12}$ and $\beta_-^{-1/2} = 3^{-1/4} e^{-i\pi/12}$).
  - At $m = 1, z = -1$: $A_\pm = 1$, $y_+ = e^{-2\pi i/3}$, $1 + y_+ = e^{-i\pi/3}$, $\mathfrak{g}(y_+) = e^{-i\pi/3}\cdot e^{-i\pi/6}/\sqrt{2} = \frac{1}{\sqrt{2}} e^{-i\pi/2}$, so $e^{+i\pi/12}\mathfrak{g}(y_+) = \frac{1}{\sqrt{2}} e^{-5\pi i/12}$; adding the complex conjugate gives $2(\frac{\pi}{t\sqrt{3}})^{1/2} e^{-\frac{\pi^2}{3 t}}(\cos(\frac{\operatorname{Cl}_2(\pi/3)}{t} - \frac{5\pi}{12}) + O(t))$. $\square$

---

## 4. All-orders antiquantum agreement and the $m = 3$ single-saddle cancellation

**Corollary 153 (proved, given Theorem 327 and `v236` Lemma P314).**
Let $m \ge 1$ be odd, $\gcd(h, m) = 1$, $\zeta = e^{2\pi i h/m}$, and $z = e^{2\pi i a}$ with $a_0 < |\alpha| \le \frac{1}{2}$.
1. *(All-orders perturbative antiquantum identity.)* There exists $t_0 > 0$ such that $f_1(z; \zeta e^{-t}) \in C^\infty([0, t_0])$, with every derivative $f_1^{(k)}(z; \zeta) = \frac{d^k}{dt^k}\big|_{t=0^+} f_1(z; \zeta e^{-t})$ given by differentiating $\sum_{n=0}^\infty z^{-n} q^{n^2+n}/(-q; q)_n$ term by term (absolutely convergent). Moreover, $F(z; \zeta e^{-t}) + \frac{1}{2z} f_1(z; \zeta e^{-t}) = O(t^{-1/2} e^{\Phi^*(|\alpha|)/(m^2 t)})$ ($\Phi^*(|\alpha|) < 0$), and hence for every integer $K \ge 1$,
   $$F(z; \zeta e^{-t}) = -\frac{1}{2z}\sum_{k=0}^{K-1} \frac{f_1^{(k)}(z; \zeta)}{k!}\, t^k + O_K(t^K) \qquad (t \to 0^+).$$
2. *(Exact $m = 3$ single-saddle cancellation at $\alpha = \frac{1}{2}$.)* At $(m, h, z) = (3, 1, e^{i\pi/3})$ (where $\zeta = e^{2\pi i/3}$ and $z^3 = -1$), $A_+(1/3; e^{i\pi/3}) = 0$ identically while $A_-(1/3; e^{i\pi/3}) = -\omega^5 + \omega^3 - \omega^2 + 1 \ne 0$ ($\omega := e^{i\pi/9}$). Consequently,
   $$|B(e^{i\pi/3}; e^{2\pi i/3} e^{-t})| = \left(\frac{2\pi}{9 t\sqrt{3}}\right)^{1/2} |\mathfrak{g}(e^{2\pi i/9}) A_-(1/3; e^{i\pi/3})|\, e^{-\frac{\pi^2}{27 t}}\bigl(1 + O(t)\bigr)$$
   decays monotonically without oscillation (and symmetrically for its conjugate $(3, 2, e^{-i\pi/3})$ where $A_- = 0, A_+ \ne 0$).

*Proof.* **(1)** Write $f_1(z; \zeta e^{-t}) = \sum_{n=0}^\infty u_n(t)$ with $u_n(t) = z^{-n} \zeta^{n^2+n} e^{-(n^2+n)t}/(-\zeta e^{-t}; \zeta e^{-t})_n$. By the proof of `v236` Lemma P314 (b), there exist $t_0 > 0$ and $C_2 > 0$ such that $|u_n(t)| \le C_2 \theta^{n/m}$ uniformly on $t \in [0, t_0]$ with $\theta = \frac{16}{21} < 1$, and $\delta_m := \min_{0 \le s \le 1, 1 \le k \le m} |1 + \zeta^k s| > 0$. Setting $L_n(t) := \frac{u_n'(t)}{u_n(t)} = -(n^2 + n) + \sum_{k=1}^n \frac{k \zeta^k e^{-kt}}{1 + \zeta^k e^{-kt}}$, each $j$-th derivative ($j \ge 0$) of $\frac{\zeta^k e^{-kt}}{1 + \zeta^k e^{-kt}}$ is bounded on $[0, t_0]$ by $C_j k^j \delta_m^{-(j+1)}$, so $|L_n^{(j)}(t)| \le C'_j (n + 1)^{j+2}$. By induction on $k \ge 0$ via $u_n^{(k+1)} = (u_n L_n)^{(k)} = \sum_{j=0}^k \binom{k}{j} u_n^{(k-j)} L_n^{(j)}$, we obtain $|u_n^{(k)}(t)| \le C''_k (n + 1)^{3k} |u_n(t)| \le C'''_k (n + 1)^{3k} \theta^{n/m}$ uniformly on $[0, t_0]$. Since $\sum_{n=0}^\infty (n + 1)^{3k} \theta^{n/m} < \infty$, $\sum_{n=0}^\infty u_n^{(k)}(t)$ converges uniformly on $[0, t_0]$ for every $k \ge 0$, proving $f_1(z; \zeta e^{-t}) \in C^\infty([0, t_0])$ with termwise derivatives. By Theorem 327, $F(z; \zeta e^{-t}) + \frac{1}{2z} f_1(z; \zeta e^{-t}) = B(z; \zeta e^{-t}) = O(t^{-1/2} e^{\Phi^*(|\alpha|)/(m^2 t)})$, which is $O_K(t^K)$ for every $K \ge 1$ because $\Phi^*(|\alpha|) < 0$.

**(2)** Set $\omega := e^{i\pi/9}$, whose minimal polynomial over $\mathbb{Q}$ is $\Phi_{18}(\omega) = \omega^6 - \omega^3 + 1 = 0$ (so $\omega^9 = -1$, $\omega^7 = \omega^4 - \omega$). At $m = 3, h = 1, z = e^{i\pi/3}$, we have $\zeta = \omega^6$, $z = \omega^3$, $y_+ = e^{-2\pi i/9} = \omega^{-2}$, hence $z y_+ = \omega$, $\zeta y_+ = \omega^4$, $\zeta^2 y_+ = \omega^{10} = -\omega$. The three terms of $A_+(1/3; e^{i\pi/3})$ are:
- $r = 0$: $1$,
- $r = 1$: $\omega^6 \cdot \omega(1 + \omega^4) = \omega^7 + \omega^{11} = (\omega^4 - \omega) - \omega^2$,
- $r = 2$: $\omega^{18} \cdot \omega^2(1 + \omega^4)(1 - \omega) = \omega^2 - \omega^3 + \omega^6 - \omega^7 = \omega^2 - 1 - (\omega^4 - \omega) = -\omega^4 + \omega^2 + \omega - 1$.

Summing gives $A_+(1/3; e^{i\pi/3}) = 0$. For $y_- = \omega^2$, reducing $A_-(1/3; e^{i\pi/3}) = 1 + \omega^{11}(1 + \omega^8) + \omega^{10}(1 + \omega^8)(1 + \omega^{14})$ modulo $\Phi_{18}(\omega)$ gives $-\omega^5 + \omega^3 - \omega^2 + 1 \ne 0$ (degree $5 < \deg\Phi_{18} = 6$; $|A_-| = 1.1848\ldots$). Substituting $A_+ = 0$ into Theorem 327 (2) gives the monotonic exponential decay. $\square$

**Observation M115 (verified for all odd $1 \le m \le 25$).**
Among all odd $1 \le m \le 25$, all $\gcd(h, m) = 1$, and all $m$ antipodal points $z = e^{2\pi i(2j+1)/(2m)}$ ($z^m = -1$, $\alpha = \frac{1}{2}$), $A_\pm(h/m; z) = 0$ occurs only at $(m, h, z) = (3, 1, e^{i\pi/3})$ ($A_+ = 0$) and $(3, 2, e^{-i\pi/3})$ ($A_- = 0$), and $A_+, A_-$ never vanish simultaneously.

---

## 5. Numerical and symbolic verification (`psi_star/v284/run_log.txt`)

All five check groups in `psi_star/v284/verify_bilateral_decay.py` pass in 25.19 s (`sympy` + `mpmath` at 30–120 dps):

| Check | Content | Result |
|---|---|---|
| 1 | Bilateral interpolation $f_r(j)$ for $j \in [-4, 2]$, $m \in \{1, 3, 5\}$; full-strip asymptotic on $s \in \{-1.2, -0.02, 0, +0.6\}$; exact angle-square identity $\sum \theta_\rho^2 = \frac{\pi^2(m^2-1)}{3m}$ | max err `1.274e-40` / exact $O(t)$ |
| 2 | Bilateral 3-integral identity at $m = 3, h = 1, a = 0.1, t = 0.12$; exact concavity identity and infimum $\frac{3}{2} - \frac{\sqrt{3}}{3} = 0.92264973 > \frac{3}{4}$ | diff `4.1217e-33` / exact |
| 3 | Theorem 327 (a) across growing ($a = 0.05$), threshold ($a = a_0$), and bounded arcs ($m = 1, 3, 5, 7$, down to $\|B\| = 1.1865 \times 10^{-33}$) | relative error halves with $t$ |
| 4 | Theorem 327 (b) at $\alpha = \frac{1}{2}$: $m = 1, z = -1$ closed form ($\cos(\operatorname{Cl}_2/t - 5\pi/12)$, down to $\|B\| = 1.1491 \times 10^{-94}$), and $m = 3, 5$ two-saddle formula | $\|B/\text{pref} - \cos\|/t \le 0.253$; $\|B - \text{pred}\|/(\text{scale}\cdot t) \le 1.24$ |
| 5 | Exact cyclotomic proof of $A_+(1/3; e^{i\pi/3}) = 0, A_- \ne 0$; monotonic single-saddle decay at $(3, 1, e^{i\pi/3})$ (rel. err `0.01892 → 0.008563`); all-orders perturbative check ($k = 0 \dots 4$) at $m = 3, a = 0.12$ (ratio `1.0974 → 1.0466`); Observation M115 scan ($m \le 25$) | exact / all pass |

---

## 6. Open / follow-up

1. **Check by a second instance** of Lemmas P399–P400, Theorem 327, Corollary 153, and Observation M115.
2. **Proving Observation M115 for all odd $m \ge 1$:** showing that $(3, 1, e^{i\pi/3})$ and $(3, 2, e^{-i\pi/3})$ are the only zeros of $A_\pm(h/m; z)$ at $z^m = -1$ (and in particular that $A_+, A_-$ never vanish simultaneously, so Theorem 327 (b) always gives a non-trivial leading term at $z^m = -1$).
3. **Subleading exponential rate when $A(h/m; z) = 0$ at $\alpha \ne 0$:** on $0 < |\alpha| < \frac{1}{2}$, whether $A(h/m; z)$ ever vanishes for any odd $m$ (for $\alpha = 0$ this is Observation M97 / `v246`).
