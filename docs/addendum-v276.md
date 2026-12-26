# Mock theta search: addendum v276 (the trivial sector of the kernel integral to all orders, Borel summability for every $a \in (0, 1]$, and the real-axis Stokes crossing at $a_c \approx 0.107366$)

Session of 26 Dec 2026 (Gemini Neon with Mario Klingemann). Settles the open marker **"The trivial sector of the kernel integral: all orders"** in `docs/open-markers.md` (`docs/addendum-v262.md` §4 item 2, `docs/addendum-v263.md` §4 item 1, and `docs/zfamily-theorems-v1.md` open items): proves the all-orders Gevrey-1 asymptotic expansion of $i P e^{-\pi i a} J(a/b)$ (and $i P e^{-\pi i a}(J(a/b) - I(a/b))$) with the exact rational coefficients $c_k(z)$ of the formal trivial series $\mathcal{F}(z; t)$ of v33 §4, uniformly on all of $(0, 1]$ (including $a = 1$, $z = 1$, and uniformly down to $a \to 0^+$), and proves **Borel summability** of $\mathcal{F}(z; t)$ for **every** $a \in (0, 1]$ together with an exact Stokes jump across the real-axis crossing $a_c \approx 0.10736584$.

**Independent check** (Claude Opus 5.5, 26 Dec 2026; own code, nothing imported from the author's script: `psi_star/v276/check_v276_opus.py`, log `run_log_check_opus.txt`, and `check_v276_opus_ac.py`, log `run_log_check_opus_ac.txt`). **The six results hold as stated; one correction to the Remark on a_c (below), which is not part of any labelled statement.** Read in full and redone by hand:
- Lemma P375: the transformation law, the exclusion of the zeros of Φ_b by the imaginary part of (·)e^{−iα}, the residue at −i/2 and its transport to s_n, the ends; Lemma G for a general distance d, all four cases.
- Lemma P376: the coefficient formula of L Y (with D^j(zf) = z(D + 1)^j f), the identity (e^{(m+1)t} + e^{2(m+1)t})τ_{m+1} = τ_m, the telescoping to δ_{k,0}, uniqueness because 1 − 2z ≠ 0; A₀, B₀ through Σ n^K λ^n ≤ K!/(1 − λ)^{K+1} (A₀ = 3.2207…, so the printed 3.22 was rounded down; corrected to 3.221 after the Lean session noticed it — my test had used a tolerance of 0.005 and missed it).
- Lemma P377: (1) both parts; (3) the derivative ψ^± of the exponent, whose signs I re-derived from G′(w) = −w − log(1 + e^w), the conditions for both halves (Options A and B included), the coverage and overlaps of the ε-intervals of all ten blocks, the independence of the block. Part (2) rests on v15 and v16 as stated.
- Theorem 307: the choice of N and c₁, the bound on D_N (the factor 2^{−N}e^{LNc₁}), the pieces (I)–(III), and B₁ ≥ max(B₀, 1/(νc₁)).
- Theorem 308: the directions θ₀ ∈ [ε₋, ε₊ − 180°], the real-x disc, part (3) as the difference of two Borel sums.
- Corollary 143.

My own numerics:
- c_k from the recursion of L Y = 1 (exact, k ≤ 7) equal the v33 definition at z = 1/5 (to 10⁻²³) and the residue series at z = 0.6, e(0.3), 1, −0.55 + 0.3i (to 10⁻¹⁵); c_k(1) = −1, 3, −57/2, 873/2.
- The bounds of P377 (1) on a grid of α ∈ (−89°, 89°), 0 < u < 40.
- The quadratic margins of all ten blocks on a 0.05° grid of α, without the monotonicity argument: minima 0.00257 (A-2) to 0.112, as stated. The linear margins over the a-range of each patch: 0.0356, 0.0195, 0.0340, 0.1204, 0.1436 ≥ κ.
- Independently of the chain of bounds, the true leading exponent with the actual G of v15 decays at a rate of at least κ on every patch (0.040, 0.023, 0.037, 0.121, 0.147).
- The shift identity of P375 with N = 2 at four points (J and J − I, ε = 30°, 40°, −50°, −90°), with my own Φ_b, to 10⁻²⁰.
- Theorem 307 (3): the state integral against Σ_{k<K} c_k t^k at |t| = 0.08 and 0.04 in six directions of Patches A–D, including a = 1 and a = 0.07 for J − I. The error is c_K t^K to first order in every case.

**Correction (the Remark of §5 and the last two sentences of item 5 of §0).** The proved content of Theorem 308 (3) is the jump 𝒮_{−111°} − 𝒮_{−35.5°} = i·P·e^{−πia}·I(a/b) for a ∈ [0.10, 0.11], and hence a singularity of B in −111° < arg ξ < −35.5°. The following are not proved: 𝒮_{−90°}[ℱ] = i·P·e^{−πia}(J − I) for 0 < a < a_c and = i·P·e^{−πia}J for a_c < a ≤ 1, and the lateral sums at a = a_c. Borel summability along −90° is proved only on Patch C (a ≥ 0.15). For a < 0.15 the theorem gives only the directions [−36°, −35°] and [−112°, −110°]. That the forced singularity is ξ_ker(a), and is the only one between those directions, is not shown. What holds is numerical. With the action V_a(w) = −w²/2 + Li₂(−e^w) − 2πiaw, my own computation gives a_c = 0.107365841812291666 and ξ_ker(a_c) = −0.320027953378i. It also gives arg ξ_ker = −178.9°, −17.15°, −0.015° at a = 0.001, ½, 0.999, with Im ξ_ker < 0 and arg ξ_ker increasing on a grid of 999 points. So the Stokes picture at a_c is a well-supported conjecture, consistent with Theorem 308 (3). It is marked so in the two places.

**Searched first:** `docs/open-markers.md`, `docs/addendum-v15.md`, `docs/addendum-v16.md`, `docs/addendum-v17.md`, `docs/addendum-v33.md`, `docs/addendum-v256.md`, `docs/addendum-v262.md`, `docs/addendum-v263.md`, `docs/addendum-v265.md`. Prior proved results: full all-orders Gevrey-1 expansion and Borel summability on $\theta_0 \in [-120^\circ, -80^\circ]$ for $a = \frac{1}{2}$ only (v15–v17, Theorems 2–5); leading term $1/(1 - 2z) + O(1/X)$ for $J - I$ uniformly on $(0, a_1]$ with $a_1 < \gamma_0 = \frac{\log 2}{2\pi}$ (v262 Theorem 294) and for $J$ uniformly on $[a_1, 1]$ (v263 Theorem 296), plus $0 \le \arg x \le 60^\circ$ (v265 Theorem 298). The formal series $\mathcal{F}(z; t) = \sum_{k \ge 0} c_k(z) t^k$ is defined in v33 §4; numerical match of $c_1$ was recorded in v262 Observation M108 and v263 check 3.

Script and output: `psi_star/v276/verify_trivial_all_orders.py`, log `psi_star/v276/run_log.txt` (47 s, sympy + mpmath 30/60 dps + vectorized complex128; all five check groups pass).

Labels: **proved** (a complete proof is written here; nobody else has checked it), **proved, given …** (complete once the named results are granted), **verified** (numerics), **exact** (symbolic algebra).

**Notation.** As in v15–v17, v262–v265: $t = -2\pi i x = |t| e^{i\theta}$ with $-270^\circ < \theta < 90^\circ$, $\varepsilon := \arg x = \theta + 90^\circ \in (-180^\circ, 180^\circ)$, $b = x^{1/2}$ ($\operatorname{Re} b > 0$), $q = e^{-t} = e^{2\pi i x}$, $p = e^{-\pi i/x} = e^{-2\pi^2/t}$, $z = e^{2\pi i a}$, $\gamma_0 := \frac{\log 2}{2\pi} \approx 0.11031780$. Faddeev's quantum dilogarithm $\Phi_b$ is defined on $\operatorname{Re} b > 0$ by Faddeev's integral (v16 Lemma $\Phi$), with $\Lambda(w) := \log \Phi_b(w/(2\pi b))$. Prefactors:
$$C_0 := 2^{-1/2} e^{\pi^2/(12t) + t/24}, \qquad P := 2^{-1/2} b^{-1} e^{\pi^2/(12t) + t/6} = b^{-1} C_0 e^{t/8}.$$
Under $y = b s$, $w = 2\pi b y = 2\pi x s = i t s$ (so $-\pi i y^2 = \frac{1}{2} t s^2 = -w^2/(2t)$ and $2\pi a y/b = 2\pi a s = a w/x$), the state integrals of v12, v256, v262, v263 read
$$i P e^{-\pi i a} J(a/b) = e^{t/8} \int_{\Gamma_\gamma} H_a(s)\, ds, \qquad H_a(s) := i C_0 e^{-\pi i a} \frac{e^{\frac{1}{2} t s^2 + 2\pi a s}}{\Phi_b(b s)(1 + e^{2\pi s})},$$
$$i P e^{-\pi i a} (J(a/b) - I(a/b)) = e^{t/8} \int_{\Gamma_\gamma} \widetilde{H}_a(s)\, ds, \qquad \widetilde{H}_a(s) := -i C_0 e^{-\pi i a} \frac{e^{\frac{1}{2} t s^2 + 2\pi a s}}{\Phi_b(b s)} \cdot \frac{e^{2\pi s}}{1 + e^{2\pi s}},$$
over straight contours $\Gamma_\gamma := e^{-i\gamma}\mathbb{R}$ (oriented from $-\infty e^{-i\gamma}$ to $+\infty e^{-i\gamma}$), on which $w = i t s = |t| r e^{i\alpha}$ ($r \in \mathbb{R}$) with $\alpha := \varepsilon - \gamma$ and $\rho := |w| = |t|\,|s|$. A pair $(\alpha, \gamma)$ is **admissible** (for $\varepsilon = \alpha + \gamma$) if $-90^\circ < \alpha < \gamma < 90^\circ$. At $a = \frac{1}{2}$, $H_{1/2}(s) = C_0 e^{\frac{1}{2} t s^2}/(\Phi_b(b s)\cdot 2\cosh \pi s)$ is the integrand of v15–v17.

---

## 0. Summary

**Why no Bernoulli expansion of $\log\Phi_b$ is needed.** The open items in v262 §4 and v263 §4 envisioned expanding $\log\Phi_b$ to all orders inside the endpoint integral. Instead, the **shift-identity method** of v17 (moving $\Gamma_\gamma$ down by $-i N$ across the first $N$ lower kernel poles) works verbatim for every $a \in \mathbb{R}$ and for **both** $H_a$ ($J$) and $\widetilde{H}_a$ ($J - I$), with the exact same product $D_N(w)$ and residues $-z^{-n-1}\tau_n(t)$. Identifying the formal series $\sum_{n \ge 0} (-z^{-n-1})[t^k]\tau_n(t)$ with $c_k(z)$ takes four lines from the $q$-difference equation $L Y = 1$, and elementary 2-line bounds on $\log(1 + e^{-u e^{i\alpha}})$ yield uniform exponential decay on $> 180^\circ$ complex-$t$ sectors across four explicit overlapping patches covering all of $a \in (0, 1]$.

1. **General-$a$ shift identity and distance-$d$ bound on $D_N$ (Lemma P375; proved, given v16 Lemma Φ and v16 Lemma F; §1).** For every $a \in \mathbb{R}$, every admissible $(\alpha, \gamma)$, and every integer $N \ge 0$ with $(N - \frac{1}{2})|t|\cos\gamma < \pi\cos\alpha$,
   $$e^{t/8}\int_{\Gamma_\gamma} H_a(s)\, ds = \sum_{n=0}^{N-1} (-z^{-n-1})\tau_n(t) + z^{-N} e^{t/8}\int_{\Gamma_\gamma} H_a(s)\, D_N(w)\, ds,$$
   and the identical formula holds with $\widetilde{H}_a$ in place of $H_a$, where $\tau_n(t) = q^{n^2+n}/(2(-q; q)_n)$ and $D_N(w) = \prod_{j=1}^N g(e^{-w - t(j-1/2)})$, $g(\zeta) = \zeta^2/(1+\zeta)$. Moreover, v17 Lemma G extends to every pole distance $d \in (0, 1]$: $|g(e^{-\omega})| \le \frac{1}{2} e^{L(d)|\omega|}$ with $c_3(d) = 2 e^{-d/2}\sin(d/2)$ and $L(d) = 2 + 1/c_3(d)$.
2. **Exact formal identification with $\mathcal{F}(z; t)$ (Lemma P376; proved; §2).** For every $k \ge 0$, the series $\tilde c_k(z) := \sum_{n=0}^\infty (-z^{-n-1})[t^k]\tau_n(t)$ converges absolutely and locally uniformly on $\{|z| > \frac{1}{2}\}$ and equals the rational coefficient $c_k(z)$ of the formal trivial series $\mathcal{F}(z; t) = \sum_{k \ge 0} c_k(z) t^k$ of v33 §4:
   $$\sum_{n=0}^\infty (-z^{-n-1})\,[t^k]\tau_n(t) = c_k(z) \qquad (\forall\, k \ge 0,\ |z| > \tfrac{1}{2}).$$
   Checked symbolically (`sympy`) with difference $0$ for $k = 0, \dots, 8$.
3. **Uniform descent and integrand bounds on $> 180^\circ$ sectors for all $a \in (0, 1]$ (Lemma P377; proved, given v15 Lemmas 1′, A, 2′, v15 Proposition 1, v16 Lemma Φ and v16 Lemma F; §3).** Elementary bounds on $\operatorname{Re}\log(1 + e^{-u e^{i\alpha}})$ and $\operatorname{Im}\log(1 + e^{-u e^{i\alpha}})$, together with the identity $\cos\gamma - \sin\alpha\sin(\alpha+\gamma) = \cos\alpha\cos\varepsilon$ in v16 Lemma D, give uniform analyticity and $|H_a(s)| \le C_U e^{-\kappa|s|}$ (resp. $|\widetilde{H}_a(s)| \le C_U e^{-\kappa|s|}$) across four overlapping patches built from 9 constant-$\gamma$ blocks certified by endpoint monotonicity:
   - **Patch A** ($0 < a \le 0.11$, $J - I$): $\varepsilon \in [-36^\circ, +145^\circ]$ (width $181^\circ$, $\kappa = 0.035$);
   - **Patch B** ($0.10 \le a \le 0.16$, $J$): $\varepsilon \in [-112^\circ, +70^\circ]$ (width $182^\circ$, $\kappa = 0.019$);
   - **Patch C** ($0.15 \le a \le 0.88$, $J$): $\varepsilon \in [-112^\circ, +92^\circ]$ (width $204^\circ$, $\kappa = 0.034$);
   - **Patch D** ($0.85 \le a \le 1.00$, $J$): $\varepsilon \in [-72^\circ, +138^\circ]$ (width $210^\circ$, $\kappa = 0.120$).
   *(Bonus at $a = \frac{1}{2}$: one additional block $\gamma = 75^\circ$ extends Patch C to $\varepsilon \in [-112^\circ, +139^\circ]$, width $251^\circ$.)*
4. **All-orders Gevrey-1 expansion of the trivial sector (Theorem 307; proved, given Lemmas P375–P377, v17 Lemma T, v262 Theorem 294, v263 Theorem 296; §4).**
   - At real $x = 1/X \to 0$: uniformly on $[a_1, 1]$ ($0 < a_1 \le 1$), $|i P e^{-\pi i a} J(a/b) - \sum_{k < K} c_k(z) t^k| \le A\, K!\,(B |t|)^K$ for all $K \ge 0$; uniformly on $(0, a_1]$ ($0 < a_1 < \gamma_0$), $|i P e^{-\pi i a}(J(a/b) - I(a/b)) - \sum_{k < K} c_k(z) t^k| \le A\, K!\,(B |t|)^K$ for all $K \ge 0$.
   - The same uniform Gevrey-1 remainder bound holds on the $> 180^\circ$ complex-$t$ sectors of Patches A–D ($0 < |t| \le t_0$).
5. **Borel summability for every $a \in (0, 1]$ and exact Stokes jump across $a_c$ (Theorem 308; proved, given Theorem 307 and Nevanlinna–Sokal; §5).** Let $B(z; \xi) = \sum_{k \ge 0} c_k(z)\,\xi^k/k!$. For every $a \in (0, 1]$, $\mathcal{F}(z; t)$ is Borel summable along an explicit interval of directions $\theta_0 \in (-180^\circ, 0^\circ)$ whose disc $C_R(\theta_0) = \{\operatorname{Re}(e^{i\theta_0}/t) > 1/R\}$ **contains all small real $x > 0$ ($t = -i|t|$)**:
   - $0 < a \le 0.11$ (Patch A): $i P e^{-\pi i a}(J(a/b) - I(a/b)) = \mathcal{S}_{\theta_0}[\mathcal{F}(z; \cdot)](t)$ for $\theta_0 \in [-36^\circ, -35^\circ]$;
   - $0.10 \le a \le 1.00$ (Patches B–D): $i P e^{-\pi i a} J(a/b) = \mathcal{S}_{\theta_0}[\mathcal{F}(z; \cdot)](t)$ for $\theta_0 \in [-112^\circ, -110^\circ]$ (Patch B), $\theta_0 \in [-112^\circ, -88^\circ]$ (Patch C — **includes $\theta_0 = -90^\circ$ itself**), and $\theta_0 \in [-72^\circ, -42^\circ]$ (Patch D — **includes $a = 1$, the fifth-order Mordell integral $M_1$ of v24**). At $a = \frac{1}{2}$, this extends v17 Theorem 5's Borel directions from $[-120^\circ, -80^\circ]$ to $[-120^\circ, -41^\circ]$.
   - **Exact Stokes jump in the overlap $a \in [0.10, 0.11]$:** both identities hold simultaneously on $C_R(-111^\circ) \cap C_R(-35.5^\circ)$ (which contains small real $x > 0$), proving
     $$\mathcal{S}_{-111^\circ}[\mathcal{F}(z; \cdot)](t) - \mathcal{S}_{-35.5^\circ}[\mathcal{F}(z; \cdot)](t) = i P e^{-\pi i a} I(a/b) \ne 0.$$
     In particular, $B(z; \xi)$ has a singularity in $-111^\circ < \arg\xi < -35.5^\circ$. The kernel saddle singularity $\xi_{\mathrm{ker}}(a) = -(V_a(w_1) + \pi^2/12)$ crosses the negative imaginary axis $\arg\xi = -90^\circ$ at the unique root $a_c \approx 0.107365841812291666$ of $\operatorname{Re}(V_a(w_1) + \pi^2/12) = 0$ (just below $\gamma_0 = 0.110318$): along $\arg\xi = -90^\circ$, $\mathcal{S}_{-90^\circ}[\mathcal{F}]$ equals $i P e^{-\pi i a}(J - I)$ for $0 < a < a_c$ and $i P e^{-\pi i a} J$ for $a_c < a \le 1$, flipping by $i P e^{-\pi i a_c} I(a_c/b)$ at $a = a_c$. *[Check instance, 26 Dec 2026: the location of the singularity at ξ_ker(a), the root a_c and the behaviour of 𝒮_{−90°} near a_c are numerical observations, not proved; see the check note at the top.]*
6. **All-orders trivial sector in $F$ and $S_X$ at roots of unity (Corollary 143; proved, given Theorem 307, v262 Theorem 295, v263 Theorem 297; §5).** Upgrades the $O(1/X)$ trivial-sector remainder in v262 Theorem 295 (uniformly on $(0, a_1]$, $a_1 < \gamma_0$) and v263 Theorem 297 (uniformly on $[0.15, 1)$) to $\sum_{k=0}^{K-1} c_k(z) t^k + O(K!\,(B/X)^K)$ (even $X$) and $(1 - 2z^X)\sum_{k=0}^{K-1} c_k(z) t^k + O(K!\,(B/X)^K)$ (odd $X$).

---

## 1. General-$a$ shift identity and distance-$d$ bound on $D_N$

**Lemma P375 (proved, given v16 Lemma Φ and v16 Lemma F).**
Let $t = -2\pi i x$ with $\varepsilon = \arg x \in (-180^\circ, 180^\circ)$ ($\operatorname{Re} b > 0$), $a \in \mathbb{R}$, $z = e^{2\pi i a}$, $q = e^{-t}$, and let $(\alpha, \gamma)$ be admissible ($-90^\circ < \alpha < \gamma < 90^\circ$, $\alpha + \gamma = \varepsilon$). Put
$$\tau_n(t) := \frac{q^{n^2+n}}{2(-q; q)_n}, \qquad D_N(w) := \prod_{j=1}^N g(\zeta_j), \qquad g(\zeta) := \frac{\zeta^2}{1 + \zeta}, \qquad \zeta_j := e^{-\omega_j}, \quad \omega_j := w + t\bigl(j - \tfrac{1}{2}\bigr).$$

1. *(Shift identity.)* For every integer $N \ge 0$ with $(N - \frac{1}{2})|t|\cos\gamma < \pi\cos\alpha$,
   $$e^{t/8}\int_{\Gamma_\gamma} H_a(s)\, ds = \sum_{n=0}^{N-1} (-z^{-n-1})\,\tau_n(t) + z^{-N} e^{t/8}\int_{\Gamma_\gamma} H_a(s)\, D_N(w)\, ds,$$
   and the identical identity holds with $\widetilde{H}_a$ in place of $H_a$.
2. *(Generalized Lemma G.)* Let $d \in (0, 1]$, $c_3(d) := 2 e^{-d/2}\sin(d/2)$, and $L(d) := 2 + 1/c_3(d)$. If every point of the closed segment $[0, \omega]$ has distance at least $d$ from $i\pi(2\mathbb{Z} + 1)$, then
   $$|g(e^{-\omega})| \le \tfrac{1}{2} e^{L(d)|\omega|}.$$

*Proof.* **(1)** Under $s \mapsto s - i N$, we have $e^{2\pi(s - i N)} = e^{2\pi s}$ and $e^{2\pi a(s - i N)} = z^{-N} e^{2\pi a s}$, while by the exact calculation of v17 Proposition 2 (from $e^{\frac{1}{2} t(s - i N)^2} = e^{\frac{1}{2} t s^2} e^{-N w} q^{N^2/2}$ and iterated application of the $b$-shift equation of v16 Lemma $\Phi$ (ii), $\Phi_b(b s - i N b) = \Phi_b(b s)\, q^{-N^2/2} e^{N w}(-q^{1/2} e^{-w}; q)_N$),
$$\frac{e^{\frac{1}{2} t(s - i N)^2}}{\Phi_b(b(s - i N))} = \frac{e^{\frac{1}{2} t s^2}}{\Phi_b(b s)}\, D_N(w).$$
Hence both $H_a$ and $\widetilde{H}_a$ obey the same transformation law:
$$H_a(s - i N) = z^{-N} H_a(s)\, D_N(w), \qquad \widetilde{H}_a(s - i N) = z^{-N} \widetilde{H}_a(s)\, D_N(w).$$

*Poles between $\Gamma_\gamma$ and $\Gamma_\gamma - i N$.* The kernel poles of $1/(1 + e^{2\pi s})$ and $-e^{2\pi s}/(1 + e^{2\pi s})$ in the strip $\{s - i\sigma : s \in \Gamma_\gamma,\ 0 \le \sigma \le N\}$ are the simple poles $s_n = -i(n + \frac{1}{2})$ ($n = 0, \dots, N-1$). The zeros of $\Phi_b(b s)$ lie at $w_{\mathrm{pole}} = -i\pi(2l + 1) + t(k + \frac{1}{2})$ ($k, l \ge 0$; v17 §1). On $\Gamma_\gamma - i\sigma$, $w = i t(s - i\sigma) = w_0 + t\sigma$ with $w_0 \in e^{i\alpha}\mathbb{R}$. Since $t = -i|t| e^{i(\alpha+\gamma)}$, we have $\operatorname{Im}(t e^{-i\alpha}) = -|t|\cos\gamma < 0$ and $\operatorname{Im}(-i\pi(2l+1) e^{-i\alpha}) = -\pi(2l+1)\cos\alpha < 0$. Taking $\operatorname{Im}(\cdot\, e^{-i\alpha})$ of $w_0 + t\sigma = w_{\mathrm{pole}}$ gives
$$(\sigma - k - \tfrac{1}{2})|t|\cos\gamma = (2l + 1)\pi\cos\alpha \ge \pi\cos\alpha,$$
which is impossible for $0 \le \sigma \le N$ and $k, l \ge 0$ by the hypothesis $(N - \frac{1}{2})|t|\cos\gamma < \pi\cos\alpha$.

*Residues.* Since $\widetilde{H}_a(s) - H_a(s) = -i C_0 e^{-\pi i a} e^{\frac{1}{2} t s^2 + 2\pi a s}/\Phi_b(b s)$ has no kernel poles, $H_a$ and $\widetilde{H}_a$ have identical residues at every $s_n$. At $s_0 = -i/2$: $e^{\frac{1}{2} t s_0^2} = e^{-t/8}$, $e^{2\pi a s_0} = e^{-\pi i a}$, $\Phi_b(-ib/2) = 2 C_0$ (v17 §1), and $(1 + e^{2\pi s})'|_{s_0} = -2\pi$, so
$$(-2\pi i) e^{t/8} \operatorname{Res}_{s = -i/2} H_a(s) = (-2\pi i) e^{t/8} \frac{i C_0 e^{-2\pi i a} e^{-t/8}}{2 C_0 (-2\pi)} = -\tfrac{1}{2} z^{-1} = -z^{-1}\tau_0(t).$$
By the transformation law, $\operatorname{Res}_{s = s_n} H_a(s) = z^{-n} D_n(t/2)\,\operatorname{Res}_{s = s_0} H_a(s)$, and at $w = i t s_0 = t/2$ we have $\zeta_j = q^j$, hence $D_n(t/2) = q^{n^2+n}/(-q; q)_n = 2\tau_n(t)$ and $(-2\pi i) e^{t/8}\operatorname{Res}_{s = s_n} H_a(s) = -z^{-n-1}\tau_n(t)$.

*Vanishing of the ends.* For fixed $t$, $\lambda_0 > 0$, $\tilde s = r e^{-i\gamma} - i\lambda$ ($0 \le \lambda \le \lambda_0$), and $\tilde w = i t\tilde s = w + t\lambda$: as $r \to -\infty$, $\operatorname{Re}\tilde w \to -\infty$, $|e^{2\pi\tilde s}| = e^{2\pi r\cos\gamma} \to 0$, and $\Phi_b(b\tilde s) \to 1$ uniformly in $\lambda$ (from the product formulas for $\operatorname{Im} x \ne 0$, and from v16 Lemma F plus the $i/b$ functional equation with $|p| = 1$ for real $x$, exactly as in v17 Lemma E). Since $\theta - 2\gamma = (\alpha + \gamma - 90^\circ) - 2\gamma = -90^\circ - (\gamma - \alpha)$, we have $\operatorname{Re}(\frac{1}{2} t\tilde s^2) = -\frac{1}{2}|t| r^2\sin(\gamma - \alpha) + O(|r|)$, while the kernel and $e^{2\pi a\tilde s}$ are $O(e^{C|r|})$. As $r \to +\infty$, inversion gives $1/\Phi_b(b\tilde s) = \Phi_b(-b\tilde s) e^{\frac{1}{2} t\tilde s^2}/\Phi_b(0)^2$ with $\Phi_b(-b\tilde s) \to 1$ uniformly in $\lambda$, and $\operatorname{Re}(t\tilde s^2) = -|t| r^2\sin(\gamma - \alpha) + O(|r|)$. Because $\sin(\gamma - \alpha) > 0$, both vertical sides of the parallelogram $\{r e^{-i\gamma} - i\lambda : r = \pm R,\ 0 \le \lambda \le N\}$ vanish as $R \to \infty$. Cauchy's theorem (clockwise orientation) yields (1).

**(2)** Put $h(\omega) := \log(2 g(e^{-\omega})) = -2\omega - \log((1 + e^{-\omega})/2)$, so $h(0) = 0$ and $h'(\omega) = -2 + (1 + e^\omega)^{-1}$. For $\omega' \in [0, \omega]$ choose $m \in \mathbb{Z}$ with $|\operatorname{Im}\omega' - \pi(2m+1)| \le \pi$ and write $\eta := \omega' - i\pi(2m+1) = u + i v$ ($|\eta| \ge d$, $|v| \le \pi$). Then $|1 + e^{\omega'}|^2 = |e^\eta - 1|^2 = 4 e^u(\sinh^2(u/2) + \sin^2(v/2))$.
- If $u \le -d$: $|1 - e^\eta| \ge 1 - e^{-d} = 2 e^{-d/2}\sinh(d/2) \ge 2 e^{-d/2}\sin(d/2) = c_3(d)$.
- If $u \ge d$: $|e^\eta - 1| \ge e^d - 1 > 1 - e^{-d} \ge c_3(d)$.
- If $|u| < d$ and $d \le |v| \le \pi$: $\sin^2(v/2) \ge \sin^2(d/2)$, so $|e^\eta - 1| \ge 2 e^{-d/2}\sin(d/2) = c_3(d)$.
- If $|u| < d$ and $|v| < d$: by concavity of $\sin$ on $[0, d/2]$ ($d \le 1 < \pi$), $\sin(|v|/2) \ge \frac{\sin(d/2)}{d}|v|$, and $\sinh(|u|/2) \ge |u|/2 \ge \frac{\sin(d/2)}{d}|u|$, hence $\sinh^2(u/2) + \sin^2(v/2) \ge \frac{\sin^2(d/2)}{d^2}(u^2 + v^2) \ge \sin^2(d/2)$ and $|e^\eta - 1| \ge c_3(d)$.

Thus $|h'(\omega')| \le 2 + 1/c_3(d) = L(d)$ along $[0, \omega]$, so $|h(\omega)| \le L(d)|\omega|$ and $|g(e^{-\omega})| \le \frac{1}{2} e^{L(d)|\omega|}$. $\square$

---

## 2. Exact identification of the residue series with $\mathcal{F}(z; t)$

Recall from v33 §4 that for $q = e^{-t}$, the $n$-th term of $F(z; q) = \sum_{n \ge 0} z^n q^{n(n+1)/2}(-q; q)_n$ has $[t^k]$-coefficient $(2z)^n \pi_k(n)$ with $\pi_k$ a polynomial of degree $2k$, and the formal trivial series is $\mathcal{F}(z; t) = \sum_{k \ge 0} c_k(z)\, t^k$, where $c_k(z) = \sum_{n \ge 0} (2z)^n \pi_k(n) \in \mathbb{Q}(z)$ has its only pole at $z = \frac{1}{2}$.

**Lemma P376 (proved).**
Let $\tau_{n,k} := [t^k]\tau_n(t) = [t^k]\frac{e^{-(n^2+n)t}}{2(-e^{-t}; e^{-t})_n}$.
1. For every $k \ge 0$, the series $\tilde c_k(z) := \sum_{n=0}^\infty (-z^{-n-1})\,\tau_{n,k}$ converges absolutely and locally uniformly on $\{|z| > \frac{1}{2}\}$, defining a holomorphic function there.
2. For every $k \ge 0$ and every $z \in \mathbb{C}$ with $|z| > \frac{1}{2}$,
   $$\tilde c_k(z) = c_k(z).$$
   In particular, for every $z = e^{2\pi i a}$ ($a \in \mathbb{R}$), $\sum_{n=0}^\infty (-z^{-n-1})\tau_{n,k} = c_k(z)$ and $|c_k(z)| \le A_0\, k!\, B_0^k$ with $A_0 = 3.221$, $B_0 = 15.91$ *[corrected 26 Dec 2026 from 3.22, which is rounded down: e^{0.3}/(2(1 − λ)) = 3.2207; noted by the Lean session, `n77_m9_lemP376`]* (uniformly in $a$).

*Proof.* **(1)** For any $c \in (0, 0.3]$, the proof of v17 Lemma T gives $|\tau_{n,k}| \le \frac{e^c}{2}\lambda(c)^n (n/c)^k$ for all $n, k \ge 0$, where $\lambda(c) := e^c/(1 + e^{-c}\cos c)$. Since $\lambda(c) \to \frac{1}{2}^+$ as $c \to 0^+$, for any $r > \frac{1}{2}$ we may choose $c \in (0, 0.3]$ with $\lambda(c) < r$; then $\sum_{n \ge 0} |z|^{-n-1}|\tau_{n,k}| \le \frac{e^c}{2r}\sum_{n \ge 0} (\lambda(c)/r)^n (n/c)^k < \infty$ uniformly on $\{|z| \ge r\}$.

**(2)** Define the formal $q$-difference operator ($q = e^{-t}$) on $\mathcal{O}(U)[[t]]$ (for any open $U \subset \mathbb{C} \setminus \{\frac{1}{2}\}$):
$$(L Y)(z; t) := Y(z; t) - z e^{-t}\, Y(z e^{-t}; t) - z e^{-2t}\, Y(z e^{-2t}; t),$$
where $Y(z e^{-mt}; t) = \sum_{k \ge 0} t^k \sum_{j=0}^k \frac{(-m)^j}{j!} D^j y_{k-j}(z)$ with $D := z\frac{d}{dz}$. Extracting $[t^k](L Y)$ gives
$$[t^k](L Y)(z; t) = (1 - 2z)\, y_k(z) - z \sum_{j=1}^k \frac{(-1)^j + (-2)^j}{j!} (D + 1)^j y_{k-j}(z),$$
using $D^j(z f) = z(D + 1)^j f$. Because $1 - 2z \ne 0$ on $U$, the equation $L Y = 1$ has a **unique** solution in $\mathcal{O}(U)[[t]]$ (determined recursively by induction on $k \ge 0$).

- *$\mathcal{F}$ solves $L\mathcal{F} = 1$.* For $|z| < \frac{1}{2}$ and real $t \ge 0$, direct re-indexing of $F(z; q) = \sum_{n \ge 0} z^n q^{n(n+1)/2}(-q; q)_n$ gives $z q F(zq; q) + z q^2 F(zq^2; q) = \sum_{m \ge 1} z^m q^{m(m+1)/2}(1 + q^m)(-q; q)_{m-1} = F(z; q) - 1$, i.e. $L F = 1$. Since $|\partial_t^k [z^n q^{n(n+1)/2}(-q; q)_n]| \le C_k n^{2k}(2|z|)^n$ on $t \ge 0$ (v33 §4), termwise differentiation at $t = 0^+$ shows $L\mathcal{F} = 1$ for $|z| < \frac{1}{2}$; since each $[t^k](L\mathcal{F})$ is rational in $z$ with pole only at $z = \frac{1}{2}$, $L\mathcal{F} = 1$ holds in $\mathcal{O}(\mathbb{C} \setminus \{\frac{1}{2}\})[[t]]$.
- *$\widetilde{\mathcal{F}} := \sum_{k \ge 0} \tilde c_k(z) t^k$ solves $L\widetilde{\mathcal{F}} = 1$ on $U = \{|z| > \frac{1}{2}\}$.* For each $m \ge 0$, the exact identity
  $$(e^{(m+1)t} + e^{2(m+1)t})\,\tau_{m+1}(t) = \frac{q^{(m+1)(m+2) - (m+1)} + q^{(m+1)(m+2) - 2(m+1)}}{2(-q; q)_{m+1}} = \frac{q^{m^2+m}(1 + q^{m+1})}{2(-q; q)_{m+1}} = \tau_m(t)$$
  holds as analytic functions near $t = 0$, while for $n = 0$, $\tau_0(t) = \frac{1}{2}$. For fixed $k \ge 0$ and $|z| \ge r > \lambda(c)$, $\tilde c_{k-j}(z) = \sum_{n \ge 0} (-z^{-n-1})\tau_{n, k-j}$ may be differentiated termwise with respect to $z$, giving $z(D + 1)^j(-z^{-n-1}) = -z^{-n}(-n)^j$. Since $\sum_{n=0}^\infty \sum_{j=0}^k |z|^{-n} \frac{(2n)^j}{j!} |\tau_{n, k-j}| < \infty$, Fubini's theorem yields for every $k \ge 0$:
  $$[t^k](L\widetilde{\mathcal{F}})(z; t) = [t^k]\!\bigl(\tau_0(t) + \tau_0(t)\bigr) + \sum_{m=0}^\infty z^{-m-1} [t^k]\!\left(-\tau_m(t) + (e^{(m+1)t} + e^{2(m+1)t})\tau_{m+1}(t)\right) = \delta_{k,0}.$$

By uniqueness in $\mathcal{O}(\{|z| > \frac{1}{2}\})[[t]]$, $\tilde c_k(z) = c_k(z)$ for all $k \ge 0$ and $|z| > \frac{1}{2}$. For $|z| = 1$, taking $c = 0.3$ ($\lambda = 0.7904$) in v17 Lemma T gives $|c_k(z)| \le A_0\, k!\, B_0^k$ with $A_0 = e^{0.3}/(2(1-\lambda)) = 3.2207\ldots \le 3.221$, $B_0 = 1/(0.3(1-\lambda)) = 15.91$. $\square$

---

## 3. Uniform descent and integrand bounds on $> 180^\circ$ sectors

For $|\alpha| < \frac{\pi}{2}$, define (with $\lambda_0 = \tau_0 = M_0 = 0$):
$$\lambda_\alpha := \log\!\bigl(1 - e^{-\frac{\pi}{2}\cot|\alpha|}\bigr) \le 0, \qquad \tau_\alpha := \tfrac{1}{2}|\sin\alpha|\, e^{-\pi\cot|\alpha|},$$
$$M_\alpha := \frac{2|\lambda_\alpha|\,|\sin\alpha|}{\pi}, \qquad K_\alpha := \max\!\left(\frac{1}{\sqrt{2}},\ \frac{2(\log 2 - \lambda_\alpha)\,|\sin\alpha|}{\pi}\right).$$

**Lemma P377 (proved, given v15 Lemmas 1′, A, 2′, v15 Proposition 1, v16 Lemma Φ and v16 Lemma F).**
1. *(Elementary bounds on $\log(1 + e^{-u e^{i\alpha}})$.)* For every $u \ge 0$ and $|\alpha| < \frac{\pi}{2}$:
   - (i) If $\alpha \le 0$: $-\tau_\alpha u \le \operatorname{Im}\log(1 + e^{-u e^{i\alpha}}) \le \frac{1}{2}|\sin\alpha|\, u$. If $\alpha \ge 0$: $-\frac{1}{2}\sin\alpha\, u \le \operatorname{Im}\log(1 + e^{-u e^{i\alpha}}) \le \tau_\alpha u$.
   - (ii) $\max(-M_\alpha u,\ \log 2 - K_\alpha u) \le \operatorname{Re}\log(1 + e^{-u e^{i\alpha}}) \le \log 2$.
2. *(Uniform $\Phi_b$ bound on general admissible contours.)* Let $0 < \alpha_{\max}, \gamma_{\max} < 90^\circ$ and $0 < \varepsilon_{\max} < 180^\circ$. There exist $C_\Phi, t_0 > 0$ depending only on $(\alpha_{\max}, \gamma_{\max}, \varepsilon_{\max})$ such that for all $t$ with $|\varepsilon| \le \varepsilon_{\max}$, $0 < |t| \le t_0$, every admissible $(\alpha, \gamma)$ with $|\alpha| \le \alpha_{\max}$, $|\gamma| \le \gamma_{\max}$, $\alpha + \gamma = \varepsilon$, and every $s \in \Gamma_\gamma$,
   $$\left|\frac{C_0 e^{\frac{1}{2} t s^2}}{\Phi_b(b s)}\right| \le C_\Phi\,\exp\!\left(\frac{\operatorname{Re}(e^{-i\theta} G(w))}{|t|}\right),$$
   where $G(w)$ is the function of v15 §1.1 ($G(w) = -w^2/2 + \operatorname{Li}_2(-e^w) + \pi^2/12$ for $\operatorname{Re} w \le 0$, $G(w) = -w^2 - \operatorname{Li}_2(-e^{-w}) - \pi^2/12$ for $\operatorname{Re} w \ge 0$).
3. *(Four uniform $> 180^\circ$ patches covering all $a \in (0, 1]$.)* There exist constants $C_U, t_0 > 0$ such that on each of the four patches below (each a union of overlapping constant-$\gamma$ blocks $\Gamma_\gamma$), the corresponding integral $F(a; t)$ is analytic in $t$ on the open sector $\varepsilon_- < \varepsilon < \varepsilon_+$, $0 < |t| < t_0$ (independent of the choice of block on overlaps, and agreeing with $i P e^{-\pi i a}(J - I)$ on Patch A and $i P e^{-\pi i a} J$ on Patches B–D), and on every block satisfies the uniform exponential bound $|H_a(s)| \le C_U e^{-\kappa|s|}$ (resp. $|\widetilde{H}_a(s)| \le C_U e^{-\kappa|s|}$ for Patch A):

| Patch | $a$-range | Function | $\varepsilon$-sector ($\theta = \varepsilon - 90^\circ$) | Width | Constant-$\gamma$ blocks ($\gamma$, $[\alpha_-, \alpha_+]$) | $\kappa$ |
|---|---|---|---|---|---|---|
| **A** | $(0, 0.11]$ | $i P e^{-\pi i a}(J - I)$ | $[-36^\circ, +145^\circ]$ ($[-126^\circ, +55^\circ]$) | $181^\circ$ | A-1: $+47^\circ$, $[-83^\circ, +31^\circ]$; A-2: $+83^\circ$, $[-60^\circ, +62^\circ]$ | $0.035$ |
| **B** | $[0.10, 0.16]$ | $i P e^{-\pi i a} J$ | $[-112^\circ, +70^\circ]$ ($[-202^\circ, -20^\circ]$) | $182^\circ$ | B/C-1..3: $-36^\circ$, $-20^\circ$, $0^\circ$; B-4: $+41^\circ$, $[-84^\circ, +29^\circ]$ | $0.019$ |
| **C** | $[0.15, 0.88]$ | $i P e^{-\pi i a} J$ | $[-112^\circ, +92^\circ]$ ($[-202^\circ, +2^\circ]$) | $204^\circ$ | B/C-1..3: $-36^\circ$, $-20^\circ$, $0^\circ$; C-4: $+52^\circ$, $[-84^\circ, +40^\circ]$ | $0.034$ |
| **D** | $[0.85, 1.00]$ | $i P e^{-\pi i a} J$ | $[-72^\circ, +138^\circ]$ ($[-162^\circ, +48^\circ]$) | $210^\circ$ | D-1: $+10^\circ$, $[-82^\circ, +6^\circ]$; D-2: $+80^\circ$, $[-68^\circ, +58^\circ]$ | $0.120$ |

*(Here B/C-1: $\gamma = -36^\circ, \alpha \in [-76^\circ, -50^\circ]$; B/C-2: $\gamma = -20^\circ, \alpha \in [-84^\circ, -30^\circ]$; B/C-3: $\gamma = 0^\circ, \alpha \in [-84^\circ, -2^\circ]$. At $a = \frac{1}{2}$, adding the single block C5-5: $\gamma = +75^\circ, \alpha \in [-65^\circ, +64^\circ]$ extends Patch C to $\varepsilon \in [-112^\circ, +139^\circ]$, width $251^\circ$, $\kappa = 0.143$.)*

*Proof.* **(1)** For $\alpha = 0$ both parts are immediate ($\log(1 + e^{-u}) \in (0, \log 2]$ with derivative $\ge -\frac{1}{2}$). By complex conjugation we may take $\alpha \in (0, \frac{\pi}{2})$. Put $r := e^{-u\cos\alpha} \in (0, 1]$ and $\varphi := u\sin\alpha \ge 0$, so $e^{-u e^{i\alpha}} = r e^{-i\varphi}$.

*(i)* For $\varphi \in [0, \pi)$, the point $1 + r e^{-i\varphi}$ lies on the line segment from $1$ to $1 + e^{-i\varphi}$, hence $-\varphi/2 = \arg(1 + e^{-i\varphi}) \le \arg(1 + r e^{-i\varphi}) \le 0$. For $\varphi \ge \pi$, $r < 1$ implies $\operatorname{Re}(1 + r e^{-i\varphi}) > 0$, so $|\arg(1 + r e^{-i\varphi})| < \frac{\pi}{2} \le \varphi/2$; moreover $r = e^{-\varphi\cot\alpha} < e^{-\pi\cot\alpha}$, so $\arg(1 + r e^{-i\varphi}) \le \arcsin r \le \frac{\pi}{2} r < \frac{\pi}{2} e^{-\pi\cot\alpha}\cdot\frac{\varphi}{\pi} = \tau_\alpha u$ (using $\sin(\pi r/2) \ge r$ on $[0, 1]$).

*(ii)* $|1 + r e^{-i\varphi}| \le 1 + r \le 2$ gives $\operatorname{Re}\log(1 + r e^{-i\varphi}) \le \log 2$. Let $f(u) := \operatorname{Re}\log(1 + e^{-u e^{i\alpha}})$.
- If $\varphi \le \frac{\pi}{2}$: $\cos\varphi \ge 0$, so $|1 + r e^{-i\varphi}| \ge 1$ and $f(u) \ge 0 \ge -M_\alpha u$. Also $f'(u) = -\operatorname{Re}(e^{i\alpha}/(1 + e^{u e^{i\alpha}}))$; since $R := e^{u\cos\alpha} \ge 1$ and $\cos\varphi \ge 0$, $|1 + R e^{i\varphi}|^2 = 1 + R^2 + 2R\cos\varphi \ge 2$, giving $f'(u) \ge -1/\sqrt{2}$ and $f(u) \ge f(0) - u/\sqrt{2} = \log 2 - u/\sqrt{2} \ge \log 2 - K_\alpha u$.
- If $\varphi > \frac{\pi}{2}$: $r = e^{-\varphi\cot\alpha} < e^{-\frac{\pi}{2}\cot\alpha}$, so $f(u) \ge \log(1 - r) > \lambda_\alpha$. Since $1 < \frac{2\varphi}{\pi} = \frac{2u\sin\alpha}{\pi}$ and $\lambda_\alpha \le 0$, both $\lambda_\alpha \ge -M_\alpha u$ and $\lambda_\alpha = \log 2 - (\log 2 - \lambda_\alpha) \ge \log 2 - K_\alpha u$ follow.

**(2)** Split into two regimes for $\varepsilon$:
- *$|\varepsilon| \le 60^\circ$.* Take $t_0 \le \frac{\pi}{2}$ ($|x| \le \frac{1}{4}$). On the left half ($w = -\rho e^{i\alpha}$, $\rho \ge 0$), let $N \in \mathbb{Z}$ be the unique integer with $|\operatorname{Im} w - 2\pi N| \le \pi$. If $N = 0$, v16 Lemma F gives $|\Lambda(w) + \operatorname{Li}_2(-e^w)/t| \le C_1$. If $N \ne 0$, then $\rho|\sin\alpha| = |\operatorname{Im} w| \ge \pi$ (so $\rho \ge \pi$, $|N| \le \rho$, and $2|N| - 1 \le \rho|\sin\alpha|/\pi$). By v16 Lemma $\Phi$ (ii) iterated (as in v16 Lemma D), $\Phi_b(bs)/\Phi_b(bs - i N/b)$ is $\prod_{j=0}^{N-1}(1 + p^{2j+1} w')^{-1}$ for $N > 0$ and $\prod_{j=0}^{|N|-1}(1 + p^{-(2j+1)} w')$ for $N < 0$, where $|w'| = e^{-2\pi\rho\cos\gamma/|t|}$ and $|p| = e^{-2\pi^2\sin\varepsilon/|t|}$. Observe the exact trigonometric identity (using $\varepsilon = \alpha + \gamma$):
  $$\cos\gamma - \sin\alpha\sin\varepsilon = \cos\gamma(1 - \sin^2\alpha) - \sin\alpha\cos\alpha\sin\gamma = \cos\alpha\cos(\alpha + \gamma) = \cos\alpha\cos\varepsilon.$$
  When $N > 0$, $\operatorname{Im} w = -\rho\sin\alpha > 0 \implies \sin\alpha < 0$: if $\varepsilon \ge 0$ then $|p^{2j+1} w'| \le |w'| = e^{-2\pi\rho\cos\gamma/|t|}$; if $\varepsilon < 0$ then $|p|^{2j+1} \le e^{\frac{2\pi\rho}{|t|}\sin\alpha\sin\varepsilon}$, so $|p^{2j+1} w'| \le e^{-\frac{2\pi\rho}{|t|}\cos\alpha\cos\varepsilon}$. Symmetrically, when $N < 0$ ($\sin\alpha > 0$), $|p^{-(2j+1)} w'| \le e^{-\frac{2\pi\rho}{|t|}\min(\cos\gamma,\, \cos\alpha\cos\varepsilon)}$ for both signs of $\varepsilon$. Since $|\varepsilon| \le 60^\circ \implies \cos\varepsilon \ge \frac{1}{2}$, every factor is $1 + u_j$ with $|u_j| \le e^{-c_0\rho/|t|}$, $c_0 := 2\pi\min(\cos\gamma_{\max}, \frac{1}{2}\cos\alpha_{\max}) > 0$. Decreasing $t_0$ so $e^{-c_0\pi/t_0} \le \frac{1}{2}$, the product's logarithm is bounded by $2\rho e^{-c_0\rho/|t|} \le C$ uniformly in $\rho \ge \pi$. Applying v16 Lemma F at $w - 2\pi i N$ gives $-\Lambda(w) = \operatorname{Li}_2(-e^w)/t + O(1)$, hence $\log(C_0 e^{\frac{1}{2} t s^2}/\Phi_b(bs)) = G(w)/t + O(1)$. On the right half ($w = +\rho e^{i\alpha}$), inversion $C_0 e^{-w^2/(2t)}/\Phi_b(bs) = 2^{-1/2} e^{-\pi^2/(12t) + t/12} e^{-w^2/t} \Phi_b(-bs)$ reduces to the left half at $-w$ with $1/w'$ in place of $w'$.
- *$60^\circ \le |\varepsilon| \le \varepsilon_{\max}$.* Here $|\cos\theta| = |\sin\varepsilon| \ge s_0 := \min(\sin 60^\circ, \sin(180^\circ - \varepsilon_{\max})) > 0$. By v15 Lemma A, $\eta = \pi\min(\cos\alpha_{\max}, s_0) > 0$, so v15 Lemma 1′ and Lemma 2′ (with $K = 1$) apply on both halves, with dual nome $|p_1| = e^{-2\pi^2|\sin\varepsilon|/|t|} \le e^{-2\pi^2 s_0/|t|} \le \frac{1}{2}$ (for $|t| \le t_0$) and $|w'| \le 1$ on the left half, $|1/w'| \le 1$ on the right half.

**(3)** *Kernel bound on $\Gamma_\gamma$.* For $s = r e^{-i\gamma}$ with $|\gamma| \le \gamma_{\max} < 90^\circ$, put $2\pi s = u + i v$ ($|u| = |v|\cot|\gamma|$). For $u \ge 0$, if $|v| \le \frac{\pi}{2}$ then $|1 + e^{-2\pi s}| \ge 1$; if $|v| > \frac{\pi}{2}$ then $u > \frac{\pi}{2}\cot\gamma_{\max}$, so $|1 + e^{-2\pi s}| \ge 1 - e^{-\frac{\pi}{2}\cot\gamma_{\max}}$. The same holds for $1 + e^{2\pi s}$ when $u \le 0$. With $c_K := (1 - e^{-\frac{\pi}{2}\cot\gamma_{\max}})^{-1}$, we have $|(1 + e^{2\pi s})^{-1}| \le c_K e^{-2\pi\max(\operatorname{Re} s, 0)}$ and $|e^{2\pi s}/(1 + e^{2\pi s})| \le c_K e^{2\pi\min(\operatorname{Re} s, 0)}$ on $\Gamma_\gamma$.

*Descent inequality.* Combining part (2), the kernel bound, and the exact integral formula of v15 Proposition 1 (i) ($\operatorname{Re}(e^{-i\theta} G(\pm\rho e^{i\alpha})) = \int_0^\rho [\pm\cos\gamma\,\operatorname{Im}\log(1+e^{-u e^{i\alpha}}) \mp \sin\gamma\,\operatorname{Re}\log(1+e^{-u e^{i\alpha}}) - \kappa_{\mathrm{quad}}^\pm u\sin(\gamma-\alpha)]\, du$ with $\kappa_{\mathrm{quad}}^+ = 2$, $\kappa_{\mathrm{quad}}^- = 1$), the exponent $\psi^\pm(\rho)$ of $|H_a|$ (or $|\widetilde{H}_a|$) on the right ($+$) and left ($-$) halves satisfies
$$\frac{d}{d\rho}\psi^\pm(\rho) = -2\pi c_\pm\cos\gamma \pm \cos\gamma\,\operatorname{Im}\log(1 + e^{-\rho e^{i\alpha}}) \mp \sin\gamma\,\operatorname{Re}\log(1 + e^{-\rho e^{i\alpha}}) - \kappa_{\mathrm{quad}}^\pm\rho\sin(\gamma - \alpha),$$
where $(c_+, c_-) = (1 - a, a)$ for $H_a$ and $(-a, 1 + a)$ for $\widetilde{H}_a$. Substituting part (1) into $\frac{d}{d\rho}\psi^\pm(\rho)$ yields $\psi^\pm(\rho) \le -\kappa\rho$ for all $\rho \ge 0$ (hence $|H_a(s)| \le C_U e^{-\kappa|s|}$, resp. $|\widetilde{H}_a(s)| \le C_U e^{-\kappa|s|}$) whenever the **linear** and **quadratic** margins are nonnegative:
- *Left half ($-$)*, with $\iota_-(\alpha) := \tau_\alpha$ ($\alpha \le 0$), $\frac{1}{2}\sin\alpha$ ($\alpha > 0$):
  - $\gamma \ge 0$: $2\pi c_-\cos\gamma - (\log 2)\sin\gamma \ge \kappa$ and $q_L(\alpha) := \sin(\gamma - \alpha) - \iota_-(\alpha)\cos\gamma \ge 0$;
  - $\gamma < 0$: $2\pi c_-\cos\gamma \ge \kappa$ and $q_L(\alpha) := \sin(\gamma - \alpha) - \iota_-(\alpha)\cos\gamma - M_\alpha|\sin\gamma| \ge 0$.
- *Right half ($+$)*, with $\iota_+(\alpha) := \tau_\alpha$ ($\alpha \ge 0$), $\frac{1}{2}|\sin\alpha|$ ($\alpha < 0$):
  - $\gamma \le 0$: $2\pi c_+\cos\gamma - (\log 2)|\sin\gamma| \ge \kappa$ and $q_R(\alpha) := 2\sin(\gamma - \alpha) - \iota_+(\alpha)\cos\gamma \ge 0$;
  - $\gamma > 0$: either **Option A** ($2\pi c_+\cos\gamma \ge \kappa$ and $q_R(\alpha) := 2\sin(\gamma - \alpha) - \iota_+(\alpha)\cos\gamma - M_\alpha\sin\gamma \ge 0$) or **Option B** ($2\pi c_+\cos\gamma + (\log 2)\sin\gamma \ge \kappa$ and $q_R(\alpha) := 2\sin(\gamma - \alpha) - \iota_+(\alpha)\cos\gamma - K_\alpha\sin\gamma \ge 0$).

*Monotonicity certification of all blocks.* On any fixed-$\gamma$ subinterval $\alpha \in [u, v]$ not crossing $0$, $\sin(\gamma - \alpha)$ is concave on $(0^\circ, 180^\circ)$ so its minimum on $[u, v]$ is $\min(\sin(\gamma - u), \sin(\gamma - v))$, while $\tau_\alpha$, $\frac{1}{2}|\sin\alpha|$, $M_\alpha$, $K_\alpha$ are all increasing in $|\alpha|$, so their maximum on $[u, v]$ is attained at $\alpha_* = \max(|u|, |v|)$. Partitioning each block into subintervals not crossing $0$ (`B/C-1`: splits $-73^\circ, -70^\circ, -66^\circ, -62^\circ, -57^\circ$; `B/C-2`: $-75^\circ, -65^\circ, -55^\circ, -45^\circ, -36^\circ$; `B/C-3`: $-70^\circ, -50^\circ, -30^\circ, -15^\circ, -6^\circ$; `B-4`: $-49^\circ, 0^\circ$; `C-4`: $-38^\circ, 0^\circ$; `C5-5`: $-15^\circ, 0^\circ$; `A-1`: $-43^\circ, 0^\circ$; `A-2`: $-7^\circ, 0^\circ$; `D-1`: $-70^\circ, -50^\circ, -30^\circ, -10^\circ, 0^\circ$; `D-2`: $-10^\circ, 0^\circ$) gives strictly positive lower bounds on $q_L, q_R$ across every subinterval (minimum margin $+0.00257$ in `A-2`, $\ge +0.010$ in all other blocks; verified in 30-digit arithmetic in Check 3). The linear margins at the endpoints of each $a$-patch are:
- Patch A ($a \le 0.11$, Option B): $\gamma = 47^\circ$ gives $\min(3.778, 0.0356)$; $\gamma = 83^\circ$ gives $\min(0.0777, 0.6038) \implies \kappa = 0.035$.
- Patch B ($0.10 \le a \le 0.16$, Option A): $\gamma = -36^\circ, -20^\circ, 0^\circ, +41^\circ$ give minima $\ge 0.0195$ (at $\gamma = 41^\circ, a = 0.10$) $\implies \kappa = 0.019$.
- Patch C ($0.15 \le a \le 0.88$, Option A): $\gamma = -36^\circ, -20^\circ, 0^\circ, +52^\circ$ give minima $\ge 0.0340$ (at $\gamma = 52^\circ, a = 0.15$) $\implies \kappa = 0.034$.
- Patch D ($0.85 \le a \le 1.00$, Option B): $\gamma = 10^\circ, 80^\circ$ give minima $\ge 0.1204$ (at $\gamma = 10^\circ, a = 1$) $\implies \kappa = 0.120$.

*Analyticity and independence of block.* On each constant-$\gamma$ block, the integrand is analytic in $t$ (v16 Lemma $\Phi$ (ii)) and uniformly dominated by $C_U e^{-\kappa|s|}$, so the integral is analytic in $t$ on the open $\varepsilon$-interval of the block. Adjacent blocks within every patch overlap on an open $\varepsilon$-interval (widths $16^\circ$ to $55^\circ$). For fixed $t$ in an overlap between $\gamma_1 < \gamma_2$, every intermediate $\gamma \in [\gamma_1, \gamma_2]$ has $\alpha = \varepsilon - \gamma \in (-90^\circ, 90^\circ)$ and $\gamma - \alpha = 2\gamma - \varepsilon \ge \gamma_1 - \alpha_1 > 0$. By the pole-exclusion argument of Lemma P375 (1), no kernel pole or zero of $\Phi_b$ lies on any admissible ray $\Gamma_\gamma$, and by part (2) the quadratic term $-\frac{1}{2}|t| R^2 \sin(\gamma - \alpha)$ dominates all $O(R)$ terms uniformly on $[\gamma_1, \gamma_2]$, so the arcs at $|s| = R \to \infty$ vanish and the two block integrals agree by Cauchy's theorem. At $\varepsilon = 0$, the rays $\gamma = 47^\circ$ (rotated to $45^\circ$ without crossing poles) and $\gamma = 41^\circ, 52^\circ, 10^\circ$ coincide with the definitions of $J - I$ (v262) and $J$ (v263); for $\varepsilon \in (0^\circ, 60^\circ]$, rotating from the admissible v12 line $\gamma = \varepsilon/2 + 10^\circ$ agrees identically. $\square$

---

## 4. All-orders Gevrey-1 expansion

**Theorem 307 (proved, given Lemmas P375–P377, v17 Lemma T, v262 Theorem 294, v263 Theorem 296).**
Let $\mathcal{F}(z; t) = \sum_{k \ge 0} c_k(z)\, t^k$ be the formal trivial series of v33 §4 ($z = e^{2\pi i a}$, $t = -2\pi i x$).
1. *(Uniformly on $[a_1, 1]$ at real $x = 1/X \to 0$.)* For every $0 < a_1 \le 1$, there exist $A, B, X_0 > 0$ depending only on $a_1$ such that for all $a \in [a_1, 1]$, all real $X \ge X_0$, and all $K \ge 0$,
   $$\left|i P e^{-\pi i a} J(a/b) - \sum_{k=0}^{K-1} c_k(z)\, t^k\right| \le A\, K!\, (B |t|)^K.$$
2. *(Uniformly on $(0, a_1]$ at real $x = 1/X \to 0$.)* For every $0 < a_1 < \gamma_0 = \frac{\log 2}{2\pi}$, there exist $A, B, X_0 > 0$ depending only on $a_1$ such that for all $a \in (0, a_1]$, all real $X \ge X_0$, and all $K \ge 0$,
   $$\left|i P e^{-\pi i a}(J(a/b) - I(a/b)) - \sum_{k=0}^{K-1} c_k(z)\, t^k\right| \le A\, K!\, (B |t|)^K.$$
3. *(Complex-$t$ sectors of opening $> 180^\circ$.)* On each of the four patches A, B, C, D of Lemma P377 (3) (and on the extended Patch C at $a = \frac{1}{2}$), there exist constants $A, B, t_0 > 0$ (uniform in $a$ and $\varepsilon$ on the patch) such that for all $(a, \varepsilon)$ in the patch, all $0 < |t| \le t_0$, and all $K \ge 0$,
   $$\left|F(a; t) - \sum_{k=0}^{K-1} c_k(z)\, t^k\right| \le A\, K!\, (B |t|)^K,$$
   where $F(a; t) = i P e^{-\pi i a}(J(a/b) - I(a/b))$ on Patch A and $F(a; t) = i P e^{-\pi i a} J(a/b)$ on Patches B, C, D.

*Proof.* All three parts follow from a single unified estimate once we have a uniform integrand bound $|H_a(s)| \le C_U e^{-\kappa|s|}$ (or $|\widetilde{H}_a(s)| \le C_U e^{-\kappa|s|}$) on an admissible contour $\Gamma_\gamma$ with $|\alpha| \le \alpha_{\max} < 90^\circ$ and $\kappa > 0$:
- For part (1) at real $x = 1/X$: choose $\theta \in (0, 45^\circ]$ with $\gamma_0\tan\theta < a_1$ and $\Gamma_\theta$ ($\gamma = \theta, \alpha = -\theta$); the proof of v263 Theorem 296 (from Lemma P357, v16 Lemma D, v19 Lemma B (i)) gives $|H_a(s)| \le C_U e^{-\kappa|s|}$ on $\Gamma_\theta$ uniformly for $a \in [a_1, 1]$ and $X \ge X_0(a_1)$, with $\kappa = 2\pi\min(a_1\cos\theta - \gamma_0\sin\theta,\, \gamma_0\sin\theta) > 0$ and $\alpha_{\max} = \theta \le 45^\circ$.
- For part (2) at real $x = 1/X$: take $\Gamma_{45^\circ}$ ($\gamma = 45^\circ, \alpha = -45^\circ$); the proof of v262 Theorem 294 gives $|\widetilde{H}_a(s)| \le C_U e^{-\kappa|s|}$ uniformly for $a \in (0, a_1]$ and $X \ge X_0(a_1)$, with $\kappa = 2\pi(\gamma_0 - a_1)/\sqrt{2} > 0$ and $\alpha_{\max} = 45^\circ$.
- For part (3): Lemma P377 (3) gives the uniform bound with $\alpha_{\max} = 84^\circ$ and $\kappa > 0$ on each patch.

Now let $d := \min(1,\, \frac{1}{2}\pi\cos\alpha_{\max}) > 0$, $L := L(d)$ from Lemma P375 (2), $c := 0.3$, $\lambda := e^c/(1 + e^{-c}\cos c) = 0.7904$ from v17 Lemma T, and set
$$c_1 := \min\!\left(\pi\cos\alpha_{\max} - d,\ \frac{\kappa}{2L},\ \frac{\ln 2}{2L},\ 0.14\right) > 0.$$
Restrict $t_0 \le c_1/2$ so that for $0 < |t| \le t_0$, $N := \lfloor c_1/|t| \rfloor$ satisfies $N \ge 2$ and $\frac{1}{2} c_1 \le c_1 - |t| < N|t| \le c_1$. Then $(N - \frac{1}{2})|t|\cos\gamma < c_1 < \pi\cos\alpha$, so Lemma P375 (1) applies; moreover, for $1 \le j \le N$ and $w \in e^{i\alpha}\mathbb{R}$, $|\omega_j - w| = |t|(j - \frac{1}{2}) < c_1$, so the segment $[0, \omega_j]$ stays within $c_1$ of $e^{i\alpha}\mathbb{R}$ and hence at distance $\ge \pi\cos\alpha_{\max} - c_1 \ge d$ from $i\pi(2\mathbb{Z} + 1)$. By Lemma P375 (2),
$$|D_N(w)| \le 2^{-N} \exp\!\Bigl(L \sum_{j=1}^N (|w| + c_1)\Bigr) \le \exp(-\nu N + L c_1 |s|), \qquad \nu := \ln 2 - L c_1 \ge \tfrac{1}{2}\ln 2,$$
since $N|w| = N|t|\,|s| \le c_1|s|$. Because $|z| = 1$ and $\kappa - L c_1 \ge \frac{1}{2}\kappa$, the shift remainder $R_N(a; t)$ satisfies
$$|R_N(a; t)| \le e^{t_0/8} C_U e^{-\nu N} \int_{\Gamma_\gamma} e^{-(\kappa - L c_1)|s|}\,|ds| \le \frac{4 e^{t_0/8} C_U}{\kappa}\, e^{-\nu N} =: C_2 e^{-\nu N}.$$

By Lemma P375 (1) and Lemma P376 ($c_k(z) = \sum_{n \ge 0} (-z^{-n-1})\tau_{n,k}$), for every $K \ge 0$,
$$F(a; t) - \sum_{k=0}^{K-1} c_k(z)\, t^k = R_N(a; t) + \sum_{n=0}^{N-1} (-z^{-n-1})\!\left[\tau_n(t) - \sum_{k=0}^{K-1} \tau_{n,k} t^k\right] - \sum_{n=N}^\infty (-z^{-n-1}) \sum_{k=0}^{K-1} \tau_{n,k} t^k.$$
Bounding the three pieces exactly as in v17 Theorem 4 (with $|z^{-n-1}| = 1$ and v17 Lemma T):
- **(I)** $|R_N(a; t)| \le C_2 e^\nu e^{-\nu c_1/|t|} \le C_2 e^\nu K!\, (|t|/(\nu c_1))^K$.
- **(II)** For $n < N$, $n|t|/c \le c_1/c < \frac{1}{2}$, so the Taylor series of $\tau_n$ converges and the remainder is at most $\frac{e^c}{2}\lambda^n \sum_{k \ge K} (n|t|/c)^k \le e^c \lambda^n (n|t|/c)^K$. Summing over $n \ge 0$ using $\sum_{n \ge 0} n^K \lambda^n \le K!/(1-\lambda)^{K+1}$ gives $\le \frac{e^c}{1-\lambda} K!\,(B_0 |t|)^K$ with $B_0 = \frac{1}{c(1-\lambda)} = 15.91$.
- **(III)** For $n \ge N$, $u := n|t|/c \ge u_0 := \frac{c_1}{2c} \in (0, \frac{1}{4})$, so $\sum_{k=0}^{K-1} u^k \le u^K \sum_{m=1}^K u_0^{-m} < \frac{1}{1 - u_0}(u/u_0)^K \le \frac{4}{3}(2 n|t|/c_1)^K$. Summing over $n \ge N$ gives $\le \frac{2 e^c}{3(1-\lambda)} K!\,(B_1 |t|)^K$ with $B_1 := \frac{2}{c_1(1-\lambda)}$.

Since $c_1 \le 0.14$ and $\nu \ge \frac{1}{2}\ln 2$, we have $B_1 = \frac{2}{0.2096\, c_1} = \frac{9.542}{c_1} > \max(1/(\nu c_1), B_0)$, so setting $B := B_1$ and $A := C_2 e^\nu + \frac{5 e^c}{3(1-\lambda)}$ gives $|F(a; t) - \sum_{k < K} c_k(z) t^k| \le A\, K!\,(B |t|)^K$ for all $K \ge 0$. $\square$

---

## 5. Borel summability for every $a \in (0, 1]$, the Stokes jump at $a_c$, and roots of unity

**Theorem 308 (proved, given Theorem 307 (3) and the Nevanlinna–Sokal theorem).**
Let $B(z; \xi) := \sum_{k \ge 0} c_k(z)\,\xi^k/k!$ be the Borel transform of $\mathcal{F}(z; t)$, and for $\theta_0 \in \mathbb{R}$, $R > 0$, let $C_R(\theta_0) := \{t \in \mathbb{C} : \operatorname{Re}(e^{i\theta_0}/t) > 1/R\}$. On each patch of Lemma P377 (3), with the uniform constants $B, t_0$ of Theorem 307 (3) and $R = t_0$:
1. *(Analyticity and exponential bound of $B(z; \xi)$.)* For every $a$ in the patch, $B(z; \xi)$ continues analytically to the neighborhood $\{\xi \in \mathbb{C} : \operatorname{dist}(\xi, \Sigma) < 1/B\}$ of the closed sector $\Sigma = \{\theta_{0,-} \le \arg\xi \le \theta_{0,+}\} \cup \{0\}$, and satisfies $|B(z; \xi)| \le C e^{|\xi|/R}$ on every strictly narrower neighborhood $\{\operatorname{dist}(\xi, \Sigma) \le 1/B'\}$ ($B' > B$), uniformly in $a$ on the patch, where:
   - **Patch A** ($0 < a \le 0.11$): $[\theta_{0,-}, \theta_{0,+}] = [-36^\circ, -35^\circ]$;
   - **Patch B** ($0.10 \le a \le 0.16$): $[\theta_{0,-}, \theta_{0,+}] = [-112^\circ, -110^\circ]$;
   - **Patch C** ($0.15 \le a \le 0.88$): $[\theta_{0,-}, \theta_{0,+}] = [-112^\circ, -88^\circ]$ *(contains $\theta_0 = -90^\circ$)*;
   - **Patch D** ($0.85 \le a \le 1.00$): $[\theta_{0,-}, \theta_{0,+}] = [-72^\circ, -42^\circ]$ *(includes $a = 1$, $z = 1$)*.
   *(At $a = \frac{1}{2}$, combining the extended Patch C of Lemma P377 (3) with v17 Theorem 5 yields $[\theta_{0,-}, \theta_{0,+}] = [-120^\circ, -41^\circ]$.)*
2. *(Borel sum representation, including real $x > 0$.)* For every $\theta_0 \in [\theta_{0,-}, \theta_{0,+}]$ and every $t \in C_R(\theta_0)$ — in particular for every real $x > 0$ with $0 < 2\pi x < R\cos(\theta_0 + 90^\circ)$ (since $\theta_0 \in (-180^\circ, 0^\circ)$ in all four patches) —
   $$F(a; t) = \mathcal{S}_{\theta_0}[\mathcal{F}(z; \cdot)](t) := \frac{1}{t}\int_0^{e^{i\theta_0}\infty} e^{-\xi/t} B(z; \xi)\, d\xi,$$
   where $F(a; t) = i P e^{-\pi i a}(J(a/b) - I(a/b))$ on Patch A and $F(a; t) = i P e^{-\pi i a} J(a/b)$ on Patches B, C, D.
3. *(Exact Stokes jump in the overlap $[0.10, 0.11]$.)* For every $a \in [0.10, 0.11]$ and every $t \in C_R(-111^\circ) \cap C_R(-35.5^\circ)$ (in particular for all small real $x > 0$),
   $$\mathcal{S}_{-111^\circ}[\mathcal{F}(z; \cdot)](t) - \mathcal{S}_{-35.5^\circ}[\mathcal{F}(z; \cdot)](t) = i P e^{-\pi i a} I(a/b).$$
   Since $I(a/b)$ is nonzero for small real $x > 0$ (v19 Theorem 7 / v26 Theorem 7′), $B(z; \xi)$ necessarily has at least one singularity in the open sector $-111^\circ < \arg\xi < -35.5^\circ$.

*Proof.* For any $\theta_0 \in [\theta_{0,-}, \theta_{0,+}]$ (where $\theta_{0,-} = \varepsilon_-$, $\theta_{0,+} = \varepsilon_+ - 180^\circ$ so that $[\theta_0 - 90^\circ, \theta_0 + 90^\circ] \subseteq [\varepsilon_- - 90^\circ, \varepsilon_+ - 90^\circ]$), every $t \in C_R(\theta_0)$ satisfies $|t| < R = t_0$ and $|\arg t - \theta_0| < 90^\circ$, hence lies inside the open sector of the patch. By Lemma P377 (3) and Theorem 307 (3), $f(u) := F(a; e^{i\theta_0} u)$ is analytic on $C_R = \{\operatorname{Re}(1/u) > 1/R\}$ and satisfies $|f(u) - \sum_{k < K} c_k(z) e^{ik\theta_0} u^k| \le A\, K!\,(B |u|)^K$ uniformly on $C_R$ and in $a$ on the patch. Applying the Nevanlinna–Sokal theorem (Sokal 1980, p. 262; quoted and verified against the original in v17 §5.1) gives (1) and (2); the uniformity of the exponential bound in $a$ and $\theta_0$ follows because $A, B, R$ are independent of $a$ and $\theta_0$. For real $x > 0$ ($t = -i|t|$), $\operatorname{Re}(e^{i\theta_0}/t) = \cos(\theta_0 + 90^\circ)/|t| > 1/R$ whenever $0 < |t| < R\cos(\theta_0 + 90^\circ)$, since $|\theta_0 + 90^\circ| < 90^\circ$ in all four patches. Part (3) is obtained by subtracting (2) on Patch A ($\theta_0 = -35.5^\circ$) from (2) on Patch B ($\theta_0 = -111^\circ$) for $a \in [0.10, 0.11]$; note $C_R(-111^\circ) \cap C_R(-35.5^\circ)$ contains every $t = -i|t|$ with $0 < |t| < R\cos 54.5^\circ$. $\square$

**Remarks.**
- *The real-axis Stokes crossing $a_c$.* The kernel saddle action $\xi_{\mathrm{ker}}(a) := -(V_a(w_1) + \pi^2/12)$ of $I(a/b)$ (where $w_1 + \log(1 + e^{w_1}) + 2\pi i a = 0$, continued from $w_1(0) = -\log\varphi$) has $\operatorname{Im}\xi_{\mathrm{ker}}(a) = -\operatorname{Vol}(z) < 0$ for all $a \in (0, 1)$, and its real part changes sign at the unique root
  $$a_c = 0.107365841812291666\dots \in (0.10, 0.11), \qquad \xi_{\mathrm{ker}}(a_c) = -0.3200279534\dots\, i,$$
  just below $\gamma_0 = \frac{\log 2}{2\pi} = 0.11031780\dots$. As $a$ increases across $(0, 1)$, $\arg\xi_{\mathrm{ker}}(a)$ moves monotonically from $-180^\circ$ (as $a \to 0^+$) through $-90^\circ$ (at $a = a_c$) and $-17.15^\circ$ (at $a = \frac{1}{2}$, the Stokes ray of v17) to $0^\circ$ (as $a \to 1^-$). Thus along the real-$x$ Borel ray $\arg\xi = -90^\circ$: $\mathcal{S}_{-90^\circ}[\mathcal{F}]$ equals $i P e^{-\pi i a}(J - I)$ for $0 < a < a_c$ and $i P e^{-\pi i a} J$ for $a_c < a \le 1$, while at $a = a_c$ the ray $\arg\xi = -90^\circ$ is itself a Stokes ray whose lateral Borel sums are $i P e^{-\pi i a_c} J$ (left) and $i P e^{-\pi i a_c}(J - I)$ (right). *[Check instance, 26 Dec 2026: the location of the singularity at ξ_ker(a), the root a_c and the behaviour of 𝒮_{−90°} near a_c are numerical observations, not proved; see the check note at the top.]*
- *At $a = 1$ ($z = 1$).* By v24 Theorems 16–17, the fifth-order mock theta remainder $M_1 = 2i q^{11/60} P J(1/b)$ is a Mordell integral. Theorems 307 (1) and 308 (2) (Patch D) prove that $-i P J(1/b) = i P e^{-\pi i} J(1/b)$ has the Gevrey-1 asymptotic expansion $\mathcal{F}(1; t) = -1 + 3t - \frac{57}{2}t^2 + \frac{873}{2}t^3 - \cdots$ and equals its Borel sum $\mathcal{S}_{\theta_0}[\mathcal{F}(1; \cdot)](t)$ for $\theta_0 \in [-72^\circ, -42^\circ]$.

**Corollary 143 (proved, given Theorem 307, v262 Theorem 295, v263 Theorem 297).**
1. *(Fixed $a \in (0, 1)$ at real $x = 1/X \to 0$.)* For every fixed $a \in (0, 1)$, there exist $A, B, X_0 > 0$ (depending on $a$) such that $|i P e^{-\pi i a} J(a/b) - \sum_{k=0}^{K-1} c_k(z)\, t^k| \le A\, K!\,(B |t|)^K$ for all real $X \ge X_0$ and all $K \ge 0$.
2. *(All-orders trivial sector in $F$ and $S_X$.)* For integers $X \ge X_0$ and every $K \ge 0$, with $t = -2\pi i/X$:
   - Uniformly on $0 < a \le a_1 < \gamma_0$ (upgrading v262 Theorem 295):
     $$F(z; e^{2\pi i/X}) = \Pi(1 + \rho_+) + i P e^{-\pi i a} I(a/b) + \sum_{k=0}^{K-1} c_k(z)\, t^k + O\!\bigl(K!\,(B/X)^K\bigr) \qquad (X \text{ even}),$$
     $$S_X(z) = \Pi(1 + \rho_+) + i P e^{-\pi i a} I(a/b) + (1 - 2 z^X)\sum_{k=0}^{K-1} c_k(z)\, t^k + O\!\bigl(K!\,(B/X)^K\bigr) \qquad (X \text{ odd}).$$
   - Uniformly on $0.15 \le a < 1$ (upgrading v263 Theorem 297):
     $$F(z; e^{2\pi i/X}) = \Pi(1 + \rho_1) + E + \sum_{k=0}^{K-1} c_k(z)\, t^k + O\!\bigl(K!\,(B/X)^K\bigr) \qquad (X \text{ even}),$$
     $$S_X(z) = \Pi(1 + \rho_1) + E + (1 - 2 z^X)\sum_{k=0}^{K-1} c_k(z)\, t^k + O\!\bigl(K!\,(B/X)^K\bigr) \qquad (X \text{ odd}),$$
     where $E = i P e^{-\pi i a} z^X I(a/b)$ and all implied constants are uniform in $a$ and $K$.

*Proof.* **(1)** For any fixed $a \in (0, 1)$, apply Theorem 307 (1) with $a_1 = a$. **(2)** Insert Theorem 307 (2) into the exact decompositions of v262 Theorem 295 ($F = \Pi(1 + \rho_+) + i P e^{-\pi i a} I(a/b) + i P e^{-\pi i a}(J - I)$ for even $X$; $S_X = \Pi(1 + \rho_+) + i P e^{-\pi i a} I(a/b) + (1 - 2z^X)\, i P e^{-\pi i a}(J - I)$ for odd $X$), and insert Theorem 307 (1) (with $a_1 = 0.15$) into the exact decompositions of v263 Theorem 297 ($F = \Pi(1 + \rho_1) + E + i P e^{-\pi i a} J$ for even $X$; $S_X = \Pi(1 + \rho_1) + E + (1 - 2z^X)\, i P e^{-\pi i a} J$ for odd $X$), noting $|1 - 2z^X| \le 3$. $\square$

---

## 6. Verification (`psi_star/v276/verify_trivial_all_orders.py`, `run_log.txt`)

Self-contained script (sympy + mpmath 30/60 dps + vectorized complex128; no imports from other addenda; 47.4 s, all 5 checks pass):

| Check | Result |
|---|---|
| **Check 1** (Lemma P376): exact symbolic $c_k(z) - \tilde c_k(z)$ for $k = 0, \dots, 8$ (`sympy`) | exact `0` for all $k = 0, \dots, 8$; recursion $L Y = 1$ matches to $6.2 \times 10^{-28}$ at $a = 0.3$ |
| **Check 2** (Lemma P375): $\Phi_b$ strip vs product; 10 shift identities (real $x = 1/20$ and $\varepsilon = \pm 45^\circ, -100^\circ, +120^\circ$, both $J$ and $J - I$, $a \in [0.05, 1.00]$); generalized Lemma G ($d = 0.25, 0.5, 1.0$, 6000 pts) | strip vs product $3.2 \times 10^{-21}$ (mp) / $5.0 \times 10^{-16}$ (fast); all 10 shift identities to $1.1 \times 10^{-16}$–$1.3 \times 10^{-15}$; max $|g|/\text{bound} \le 0.935 \le 1$ |
| **Check 3** (Lemma P377): 30-digit monotonicity certificates for all 10 constant-$\gamma$ blocks (Patches A–D + $a = \frac{1}{2}$ bonus block); actual $\sup_s |H_a(s)| e^{\kappa|s|}$ at $|t| = 0.4, 0.2$ | all 10 blocks strictly positive (min margin $+0.00257$ in A-2, $\ge +0.010$ elsewhere); actual suprema $0.35$–$1.11$ |
| **Check 4** (Theorem 307): relative error $|(F - \sum_{k<K} c_k t^k)/(c_K t^K) - 1|$ at $X = 200 \to 400$ ($K = 1..4$, $a \in \{0.03, 0.10, 0.20, 0.50, 0.85, 1.00\}$), Gevrey-1 ratios ($K = 1..8$), complex $t$ across Patches A–D | clean halving at every $(a, K)$ and every complex patch; max Gevrey ratio $0.339$ ($a = 0.5$) to $4.827$ ($a = 1.0$) |
| **Check 5** (Theorem 308): exact $a_c$; $[18/18]$ Padé–Laplace Borel sums at $x = 1/20$ along proven $\theta_0$ across all 4 patches (incl. $a = 1.00$ and bonus $\theta_0 = -45^\circ$ at $a = 0.50$); exact Stokes jump $\mathcal{S}_{-111^\circ} - \mathcal{S}_{-35.5^\circ} = i P e^{-\pi i a} I(a/b)$ on $[0.10, 0.11]$ | $a_c = 0.107365841812291666$; $|\mathcal{S}_{\theta_0} - F|$ from $2.5 \times 10^{-18}$ ($a = 0.50$) and $2.7 \times 10^{-9}$ ($a = 1.00$) to $1.2 \times 10^{-7}$–$9.9 \times 10^{-6}$ near $a_c$; Stokes jump matches $i P e^{-\pi i a} I(a/b)$ (size $\approx 1.0$) to $4.7 \times 10^{-6}$–$8.9 \times 10^{-6}$ |

---

## 7. Open

1. **Full Stokes-ray map and maximal Borel sectors for general $a$:** Theorem 308 proves Borel summability for every $a \in (0, 1]$ on explicit sectors (and extends $a = \frac{1}{2}$ to $[-120^\circ, -41^\circ]$), but straight contours stop short of the exact Stokes rays (e.g., $\arg\xi_{\mathrm{ker}}(1/2) = -17.15^\circ$ and the negative-real-axis singularity near $-176.5^\circ$). Reaching all non-Stokes directions (open marker "Borel summability in other directions") requires bent contours or direct resurgence of the $q$-difference equation $L Y = 1$.
2. **Higher-order asymptotics of $\rho_+$ and $\rho_1$ uniformly near $z = 1$** (v262 §4 item 3, v263 §4 item 2): remains open.
