# Mock theta search: addendum v285 (complete asymptotic theory of the mirror odd–even series $G(-1; q) = \mathcal{O}(1/q) = v_5(q)$: all-orders Galois-conjugate expansion at $q = 1$, sharp circle-method theorem with fourth-root term, and exact sign-change law)

Session of 27 Dec 2026 (Gemini Neon with Mario Klingemann). Resolves **Observation M90 (a) and (b)** of `docs/addendum-v224.md` (listed in `docs/open-questions.md` line 21) and settles the open sign-pattern question of Kalita–Kundu–Storzer–Wang (`arXiv:2607.01210` §7) for Ramanujan's lost-notebook series $v_5(q) = G(-1; q) = \mathcal{O}(1/q) = \sum_{m \ge 0} (-1)^m q^{m(m+1)/2}/(q^2; q^2)_m = \sum_{n \ge 0} g(n) q^n$.

**Independent check** (Claude Opus 5.5, 27 Dec 2026; own code `psi_star/v285/check_v285_opus.py`, log `run_log_check_opus.txt`, 45 s, 13 checks, all pass; nothing imported from `verify_mirror_oddeven.py`; α_j, β_j from my own recipe in `psi_star/v214/check_v214.py`). **No gap found.** Read in full: the completing-the-square argument and the three ranges of Lemma P401 (1); the saddle values (Landen) and the five pieces of Lemma P401 (2); the zero-free bound and the wedge rotation of Lemma P402; the identification a_j(−φ) = σ(α_j) in Theorem 328 (both expansions use the same rational functions of w, with prefactor (1 − w)^{−1/4}B(w)^{−1/2}); the sign flips of Lemma P403; the exponent budget of Theorem 329; and the amplitude 2^{1/4}, the computation of κ_g and the density and same-sign arguments of Corollary 154. Recomputed:
- Lemma P401 (1): the supremum over s is taken exactly, (|Φ| + Re Φ)/2, and the true maximum over u is 0.0383 at u = 1.488, below the paper bound 0.05298. Lemma P401 (2) on grids for |σ| ≤ 1.
- Lemma P402 (1) at three points of R: error O(|τ|⁵) with five terms.
- Theorem 328 (1): G(−1; e^{−τ}) against (2/√5)^{1/2}e^{−π²/(20τ)}Σ_{j<6}α_j(−τ)^j at σ = 0, ±1, ½. The relative errors fall like |τ|⁶ (e.g. 4·10⁻¹¹ → 6·10⁻¹³). With +τ instead of −τ the error is 2·10⁻³, so the Galois sign is confirmed. Theorem 328 (2): t·log|G(−1; e^{−τ})| < 0.053 up to σ = 14.9.
- Lemma P403: at q = ie^{−τ} the leading terms −e^{iV/(8τ)}·ia₊ (σ > 0) and e^{−iV/(8τ)}a₋ (σ < 0), with O(τ) errors. At orders 3 and 6, t·log|G| stays below 0.006 and V/36; at order 3 it tends to −π²/180, i.e. decay.
- Theorem 329 with exact g(n) to n = 10⁴ at 16 new n (900–8103): the remainder in units n^{−5/4}e^{√(Vn)/2} stays at 0.07. With the unflipped fourth-root term of 𝒪 it would be 6–33. Corollary 154 (1): the bound 0.40042(1 + 3/√n) holds (largest 0.39927). Corollary 154 (2): the two-term formula holds with error ·n ≤ 0.117 on 1000 ≤ n < 10⁴. Observation M116: the 29 same-sign pairs, the 7 shifted m, and g(66), g(67), g(68) = 3, 0, −5 reproduce exactly.

Verification script and output: `psi_star/v285/verify_mirror_oddeven.py`, log `psi_star/v285/run_log.txt` (15.47 s, all 5 check groups pass).

**Searched first:** `docs/addendum-v224.md`, `docs/addendum-v189.md`, `docs/addendum-v190.md`, `docs/addendum-v213.md`, `docs/addendum-v215.md`, `docs/addendum-v216.md`, `docs/addendum-v217.md`, `docs/addendum-v232.md`, `docs/open-questions.md`. Prior results: `v224` Lemma P284 proved $\mathcal{O}(1/q) = G(-1; q)$, $g(n) = E(n) - O(n)$ (odd–even partitions weighted by part-count parity), and $G(-1; -q) = \frac{1}{2}(1 - i) G(i; q) + \frac{1}{2}(1 + i) G(-i; q)$; `v224` Observation M90 observed numerically that $G(-1; e^{-\varepsilon}) \sim (2/\sqrt{5})^{1/2} e^{-\pi^2/(20\varepsilon)}\sum \alpha_j(-\varepsilon)^j$ as $\varepsilon \to 0^+$ and $g(n) = (-1)^n \widetilde{W}_J(n) + O(e^{\sqrt{Vn}/2})$, leaving proofs of both open (missing: the expansion and bound for $G(-1; e^{-\tau})$ near $q = 1$, and the circle-method assembly).

Labels: **proved** (a complete proof is written here; nobody else has checked it), **proved, given …** (complete once the named results are granted), **verified** (numerics or exact integer/algebraic computation).

**Notation.** As in `v189`, `v215`–`v217`, `v224`, and `v232`:
$$G(s; q) := \sum_{m=0}^\infty \frac{s^m q^{m(m+1)/2}}{(q^2; q^2)_m}, \qquad \mathcal{O}(q) = G(1; q) = \sum_{n=0}^\infty OE(n) q^n, \qquad G(-1; q) = \sum_{n=0}^\infty g(n) q^n.$$
For $\operatorname{Re}\tau > 0$ ($\tau = t(1 + i\sigma)$, $t > 0$, $Q = e^{-2\tau}$), $g_c(\tau) := G(c; e^{-\tau})$ ($|c| = 1$), $\Phi_c(u) := -\frac{u^2}{2} + \frac{1}{2}\operatorname{Li}_2(c e^{iu})$; in particular $G(-1; e^{-\tau}) = g_{-1}(\tau)$ and $\Phi_{-1}(u) = -\frac{u^2}{2} + \frac{1}{2}\operatorname{Li}_2(-e^{iu})$. Constants: $\varphi = \frac{1+\sqrt{5}}{2}$, $L = \log\varphi$, $A_0 = \frac{\pi^2}{20}$, $V = \operatorname{Cl}_2(\frac{\pi}{3}) = 1.0149416064\ldots$, $A_1 = \frac{iV}{2}$, $\lambda = \sqrt{15}$, $\Lambda = \sqrt{224}$, $a_\pm = (3(2 \pm \sqrt{3}))^{-1/4}$, $K_4 = \frac{V^{1/4}}{2^{3/4}\sqrt{\pi}}$, $C_0 = (\frac{V}{6\pi^2})^{1/4}$. As in `v213` and `v232`: $\alpha_j, \beta_j$ are the coefficients at $q = 1, -1$; $B_j(A, n) := (A/n)^{(j+1)/2} I_{j+1}(2\sqrt{An})$; $\widetilde{W}_J(n) := \operatorname{Re}\bigl[(1 - i)(2/\sqrt{3})^{1/2}\sum_{j=0}^{J-1} \beta_j B_j(A_1, n)\bigr]$; $G_c(\tau)$ (`v215`) and $G_c^\xi(\tau)$ (`v216`) are the fourth- and third/sixth-root character integrals.

---

## 0. Summary

**Why $G(-1; q)$ yields to a completely certificate-free pure-paper proof.**
1. By `v189` Lemma P184 with $c = -1$, $G(-1; e^{-\tau}) = (2\pi\tau)^{-1/2}\int_{\mathbb{R}} e^{-u^2/(2\tau)}/(-e^{-\tau/2+iu}; e^{-2\tau})_\infty\, du$.
   - On the **real axis** $u \in \mathbb{R}$, $\operatorname{Re}\Phi_{-1}(u) = -\frac{\pi^2}{24} - \frac{3}{8} u^2 < 0$ ($|u| \le \pi$) and $|\operatorname{Im}\Phi_{-1}(u)| \le \frac{1}{2}\min(|u|\log 2, V)$, so **three lines of calculus** give $\sup_{(u, s)\in\mathbb{R}^2}\frac{\operatorname{Re}\Phi_{-1}(u) + s\operatorname{Im}\Phi_{-1}(u)}{1 + s^2} < 0.053 < \frac{\pi^2}{180} < \frac{V}{16}$ (**Lemma P401 (a)**). This immediately yields $|G(-1; e^{-\tau})| \le C t^{-C} e^{0.053/t}$ on the **entire** wide sector $|\sigma| \le \Lambda = \sqrt{224}$ — cleanly below the circle-method budget $e^{V/(16t)}$ with zero contour bending!
   - To obtain the **exact all-orders expansion at $q = 1$** (`v224` Observation M90 (a)), notice that the poles of $1/(-e^{-\tau/2+iu}; e^{-2\tau})_\infty$ lie strictly outside the rectangle $R = [-\frac{\pi}{2}, \frac{\pi}{2}] \times [-L, 0]$ for all $|\sigma| \le 1$, and $u = -iL$ ($-e^{iu} = -\varphi \in (-\infty, 0)$, off the branch cut of $\operatorname{Li}_2$!) is an exact saddle with $\Phi_{-1}(-iL) = -\frac{\pi^2}{20}$ and $\Phi_{-1}''(-iL) = -\frac{\sqrt{5}}{2\varphi} < 0$. Deforming $\mathbb{R}$ to the 5-piece rectangular U-contour $\Gamma$ (**Lemma P401 (b)**) and applying shifted 1D Euler–Maclaurin (**Lemma P402**) shows that the formal Laplace expansion of $g_{-1}(\tau)$ at $w_0' = -\varphi$ is built from the **exact same rational functions** $a_j(w) \in \mathbb{Q}(w)$ as $g_1(\tau) = \mathcal{O}(e^{-\tau})$ at $w_0 = \varphi^{-1}$. The Galois automorphism $\sigma: \sqrt{5} \mapsto -\sqrt{5}$ sends $\varphi^{-1} \mapsto -\varphi$, so $a_j(-\varphi) = \sigma(\alpha_j) = (-1)^j \alpha_j$ by `v213` Corollary 76 (**Theorem 328**).
2. On the **rest of the circle** $|q| = e^{-t}$ (**Lemma P403**):
   - Near $q = \pm i$, flipping the odd-$m$ part of `v215` Lemma P256 (b) gives $G(-1; i e^{-\tau}) = \frac{1}{2}[-z G_z + G_{z^3} + z G_{-z} + G_{-z^3}]$, flipping $d_j^+ \mapsto -d_j^+$ while keeping $d_j^-$ unchanged.
   - Near order 6, multiplying by $(-1)^m$ merely swaps $\frac{1}{2}(1 \pm i)$ in `v216` Lemma P261 (b), giving $O(t^{-C} e^{V/(36t)})$.
   - Near order 3, $G(-1; \omega e^{-\tau}) = \sum_{k=0}^2 a_k G^{\omega^2}_{-\omega^k}(\tau)$ has potential $\frac{1}{9}\Phi_{-1}(3u)$, so Lemma P401 (a) immediately gives $|G(-1; \omega e^{-\tau})| \le C t^{-C} e^{0.006/t}$ (exponentially smaller than $\mathcal{O}$ at order 3, eliminating the period-3 contamination seen in `v232`!).
3. Assembling the circle $|q| = e^{-t}$ ($t = \sqrt{V/(16n)}$) exactly as in `v232` Theorem 243 proves the **sharp asymptotic of $g(n)$** (**Theorem 329**) and, as immediate consequences (**Corollary 154**), the exact `limsup` $\frac{V^{1/4}}{\sqrt{2\pi}}$, the two-term asymptotic with exact shift $\Delta_g = \frac{17\sqrt{3}}{216} - \frac{3}{8V} = -0.233161\ldots$, and the almost-alternating sign pattern with infinitely many same-sign pairs (settling `arXiv:2607.01210` §7).

**Numbered results:**
1. **Lemma P401 (proved).** (§1) Global real-axis bound $< 0.053$ for $\Phi_{-1}$ on $\mathbb{R}^2$ and closed-form bounds on all 5 pieces of the U-contour $\Gamma$ for $|\sigma| \le 1$.
2. **Lemma P402 (proved).** (§2) Uniform all-orders shifted Euler–Maclaurin expansion of $-\log(-e^{-\tau/2+iu}; e^{-2\tau})_\infty$ on $R = [-\frac{\pi}{2}, \frac{\pi}{2}] \times [-L, 0]$ (and of $-\log(e^{-\tau/2+iu}; e^{-2\tau})_\infty$ near $+iL$) for $|\sigma| \le 1$.
3. **Theorem 328 (proved, given Lemmas P401–P402, `v189` Lemmas P184–P185, `v190` Lemmas P190, P192, `v213` Theorem 226, Corollary 76, and `v217` Lemma P267).** (§2) All-orders Galois-conjugate expansion $G(-1; e^{-\tau}) = (\frac{2}{\sqrt{5}})^{1/2} e^{-\pi^2/(20\tau)}(\sum_{j<J} \alpha_j(-\tau)^j + O_J(|\tau|^J))$ on $|\sigma| \le 1$ (proving `v224` Observation M90 (a)), plus the wide-sector bound $|G(-1; e^{-\tau})| \le C_\Lambda t^{-C} e^{0.053/t}$ on $|\sigma| \le \Lambda$.
4. **Lemma P403 (proved, given Lemma P401, `v189` Lemmas P184–P186, `v215` Lemmas P256, P259, `v216` Lemmas P260–P261, P263, and `v217` Lemmas P265–P267).** (§3) Exact bounds and expansions for $G(-1; q)$ near $q = \pm i$, at orders $3$ and $6$, and on the rest of the circle $|q| = e^{-t}$.
5. **Theorem 329 (proved, given Theorem 328, Lemma P403, `v224` Lemma P284 (c), `v212` Lemma P250, `v217` Lemma P267, `v218` Lemma P271, and `v232` Theorem 243).** (§4) With $J = J(n) = \lfloor\sqrt{n}/2\rfloor$, $g(n) = (-1)^n \widetilde{W}_J(n) + \widetilde{F}_4(n) + O(n^{-5/4} e^{(\sqrt{V}/2)\sqrt{n}})$, proving `v224` Observation M90 (b) with the sharp fourth-root term.
6. **Corollary 154 (proved, given Theorem 329 and `v213` Theorem 226).** (§4) Exact `limsup` $= V^{1/4}/\sqrt{2\pi}$, exact two-term asymptotic with shift $\Delta_g = \frac{17\sqrt{3}}{216} - \frac{3}{8V} = -0.233161\ldots$, and unconditional proof of almost-alternating signs and infinitely many same-sign pairs for $v_5(q) = G(-1; q)$.
7. **Observation M116 (verified for $n < 10\,000$).** (§4) All $29$ same-sign pairs $g(n) g(n+1) > 0$ on $70 \le n < 10\,000$ are literally $\lfloor s_m + \Delta_g \rfloor$ ($m = 4, \dots, 32$), including all $7$ shifted cases where $\lfloor s_m + \Delta_g \rfloor \ne \lfloor s_m \rfloor$ (while at $m = 3$, $g(67) = 0$).

---

## 1. Global real-axis bound and U-contour geometry for $\Phi_{-1}$

Recall $\Phi_{-1}(u) = -\frac{u^2}{2} + \frac{1}{2}\operatorname{Li}_2(-e^{iu})$, which is holomorphic on $\mathbb{C} \setminus \{u : \operatorname{Re} u \in (2\mathbb{Z} + 1)\pi,\ \operatorname{Im} u \le 0\}$ and satisfies $\Phi_{-1}(-\bar{u}) = \overline{\Phi_{-1}(u)}$ and $\Phi_{-1}'(u) = -u - \frac{i}{2}\log(1 + e^{iu})$. Let $R := [-\frac{\pi}{2}, \frac{\pi}{2}] \times [-L, 0]$, and let $\Gamma$ be the 5-piece contour obtained from $\mathbb{R}$ by replacing $[-\frac{\pi}{2}, \frac{\pi}{2}]$ with the lower three sides of $R$:
$$\Gamma = (-\infty, -\tfrac{\pi}{2}] \cup [-\tfrac{\pi}{2}, -\tfrac{\pi}{2} - iL] \cup [-\tfrac{\pi}{2} - iL, \tfrac{\pi}{2} - iL] \cup [\tfrac{\pi}{2} - iL, \tfrac{\pi}{2}] \cup [\tfrac{\pi}{2}, +\infty).$$

**Lemma P401 (proved).**
1. *(Global real-axis bound.)* For all real $u \in \mathbb{R}$ and all real $s \in \mathbb{R}$,
   $$\frac{\operatorname{Re}\Phi_{-1}(u) + s\operatorname{Im}\Phi_{-1}(u)}{1 + s^2} \le \frac{V^2}{16\bigl(\frac{\pi^2}{24} + \frac{3 V^2}{8(\log 2)^2}\bigr)} < 0.053 < \frac{\pi^2}{180}.$$
   Moreover, for any $\Lambda > 0$, all $|u| \ge 2\pi + 2\Lambda$, and all $|s| \le \Lambda$: $\operatorname{Re}\Phi_{-1}(u) + s\operatorname{Im}\Phi_{-1}(u) \le -\frac{u^2}{4}$.
2. *(Saddle and U-contour bounds for $|\sigma| \le 1$.)* At $u_* := -iL$,
   $$\Phi_{-1}(-iL) = -A_0 = -\frac{\pi^2}{20}, \qquad \Phi_{-1}'(-iL) = 0, \qquad \Phi_{-1}''(-iL) = -\frac{\sqrt{5}}{2\varphi} < 0.$$
   For all $|\sigma| \le 1$:
   - *(Bottom segment $u = v - iL$, $|v| \le \frac{\pi}{2}$):* $\operatorname{Re}\Phi_{-1}(v - iL) + \sigma\operatorname{Im}\Phi_{-1}(v - iL) \le -A_0 - \frac{1}{5} v^2$.
   - *(Vertical segments $u = \pm\frac{\pi}{2} - iy$, $0 \le y \le L$):* $\operatorname{Re}\Phi_{-1}(\pm\frac{\pi}{2} - iy) + \sigma\operatorname{Im}\Phi_{-1}(\pm\frac{\pi}{2} - iy) \le -A_0 - \frac{1}{4}$.
   - *(Real tails $u = \pm v$, $v \ge \frac{\pi}{2}$):* $\operatorname{Re}\Phi_{-1}(\pm v) + \sigma\operatorname{Im}\Phi_{-1}(\pm v) \le -A_0 - \frac{1}{4}$ for $\frac{\pi}{2} \le v \le \pi$, and $\le -A_0 - \frac{v^2}{4}$ for $v \ge \pi$.

*Proof.* **(1)** For $|u| \le \pi$, set $x = u + \pi \in [0, 2\pi]$ so $-e^{iu} = e^{ix}$. By the classical Fourier series $\operatorname{Re}\operatorname{Li}_2(e^{ix}) = \frac{\pi^2}{6} - \frac{x(2\pi - x)}{4} = -\frac{\pi^2}{12} + \frac{u^2}{4}$ and $\operatorname{Im}\operatorname{Li}_2(e^{ix}) = \operatorname{Cl}_2(x)$, we have
$$\operatorname{Re}\Phi_{-1}(u) = -\frac{\pi^2}{24} - \frac{3}{8} u^2 < 0, \qquad \operatorname{Im}\Phi_{-1}(u) = \frac{1}{2}\operatorname{Cl}_2(u + \pi) = -\frac{1}{2}\operatorname{Cl}_2(\pi - u).$$
For $0 \le x \le \pi$, $\operatorname{Cl}_2(\pi - x) = \int_0^x \log(2\cos\frac{\theta}{2})\, d\theta$ satisfies $0 \le \operatorname{Cl}_2(\pi - x) \le \min(x\log 2, V)$ (since $2\cos\frac{\theta}{2} \le 2$ and $\max|\operatorname{Cl}_2| = V$). By oddness, $|\operatorname{Im}\Phi_{-1}(u)| \le \frac{1}{2}\min(|u|\log 2, V)$ for all $|u| \le \pi$, and $|\operatorname{Im}\Phi_{-1}(u)| \le \frac{V}{2}$ for all $u \in \mathbb{R}$. For $|u| > \pi$, $\operatorname{Re}\operatorname{Li}_2(-e^{iu}) \le \frac{\pi^2}{6}$ gives $\operatorname{Re}\Phi_{-1}(u) \le -\frac{u^2}{2} + \frac{\pi^2}{12} < -\frac{5\pi^2}{12}$.

Now for any $A > 0$ and $B \ge 0$, completing the square gives
$$\sup_{s \in \mathbb{R}} \frac{-A + s B}{1 + s^2} = \frac{\sqrt{A^2 + B^2} - A}{2} = \frac{B^2}{2(A + \sqrt{A^2 + B^2})} \le \frac{B^2}{4 A}.$$
Applying this with $A = |\operatorname{Re}\Phi_{-1}(u)|$ and $B = |\operatorname{Im}\Phi_{-1}(u)|$:
- For $|u| \le V/\log 2$: $\frac{B^2}{4A} \le \frac{u^2(\log 2)^2}{16(\pi^2/24 + 3u^2/8)}$, which is strictly increasing in $u^2$ and attains its maximum at $|u| = V/\log 2$.
- For $V/\log 2 \le |u| \le \pi$: $\frac{B^2}{4A} \le \frac{V^2}{16(\pi^2/24 + 3u^2/8)}$, strictly decreasing in $u^2$, maximized at $|u| = V/\log 2$.
- For $|u| > \pi$: $\frac{B^2}{4A} \le \frac{V^2}{16(u^2/2 - \pi^2/12)} \le \frac{V^2}{16\cdot 5\pi^2/12}$, strictly smaller since $\frac{5\pi^2}{12} = \frac{\pi^2}{24} + \frac{3\pi^2}{8} > \frac{\pi^2}{24} + \frac{3 V^2}{8(\log 2)^2}$.

Evaluating at $|u| = V/\log 2$ gives $\frac{V^2}{16(\pi^2/24 + 3V^2/(8(\log 2)^2))} = 0.05298\ldots < 0.053 < \frac{\pi^2}{180} = 0.05483\ldots$. For $|u| \ge 2\pi + 2\Lambda$ and $|s| \le \Lambda$, $\operatorname{Re}\Phi_{-1}(u) + s\operatorname{Im}\Phi_{-1}(u) \le -\frac{u^2}{2} + \frac{\pi^2}{12} + \frac{\Lambda V}{2} \le -\frac{u^2}{4}$ because $\frac{u^2}{4} \ge (\pi + \Lambda)^2 > \frac{\pi^2}{12} + \frac{\Lambda V}{2}$.

**(2)** At $u_* = -iL$, $-e^{iu_*} = -\varphi \in (-\infty, 0)$. By Euler's reflection identity $\operatorname{Li}_2(-\varphi) + \operatorname{Li}_2(-\varphi^{-1}) = -\frac{\pi^2}{6} - \frac{1}{2} L^2$ and Landen's identity $\operatorname{Li}_2(-\varphi^{-1}) = -\frac{\pi^2}{15} + \frac{1}{2} L^2$ (classical), $\operatorname{Li}_2(-\varphi) = -\frac{\pi^2}{10} - L^2$, hence $\Phi_{-1}(-iL) = \frac{L^2}{2} + \frac{1}{2}(-\frac{\pi^2}{10} - L^2) = -\frac{\pi^2}{20} = -A_0$. Since $1 + \varphi = \varphi^2$, $\Phi_{-1}'(-iL) = iL - \frac{i}{2}\log(\varphi^2) = 0$ and $\Phi_{-1}''(-iL) = -1 + \frac{\varphi}{2(1 + \varphi)} = -\frac{2 + \varphi}{2\varphi^2} = -\frac{\sqrt{5}}{2\varphi}$.

- *Bottom segment ($u = v - iL$, $|v| \le \frac{\pi}{2}$):* $\Phi_{-1}''(v - iL) = -1 + \frac{\varphi e^{iv}}{2(1 + \varphi e^{iv})}$, so
  $$-\frac{d^2}{dv^2}\operatorname{Re}\Phi_{-1}(v - iL) = 1 - \frac{\varphi^2 + \varphi\cos v}{2(1 + \varphi^2 + 2\varphi\cos v)} = \frac{3}{4} - \frac{\varphi}{4(1 + \varphi^2 + 2\varphi\cos v)}.$$
  Since $\cos v \ge 0$ on $|v| \le \frac{\pi}{2}$, the right-hand side is at least $\frac{3}{4} - \frac{\varphi}{4(1 + \varphi^2)} = \frac{3}{4} - \frac{1}{4\sqrt{5}} = 0.63819\ldots > \frac{3}{5}$. Integrating twice from $v = 0$ (where $\operatorname{Re}\Phi_{-1} = -A_0$ and $\partial_v\operatorname{Re}\Phi_{-1} = 0$) gives $\operatorname{Re}\Phi_{-1}(v - iL) \le -A_0 - \frac{3}{10} v^2$. For the imaginary part, $\frac{d}{dv}\operatorname{Im}\Phi_{-1}(v - iL) = L - \frac{1}{2}\log|1 + \varphi e^{iv}| = -\frac{1}{4}\log\!\bigl(1 - 2\varphi^{-3}(1 - \cos v)\bigr)$ (using $(1+\varphi)^2 = \varphi^4$). On $|v| \le \frac{\pi}{2}$, $0 \le 2\varphi^{-3}(1 - \cos v) \le 2\varphi^{-3} = 0.47214 < \frac{1}{2}$, and $-\log(1 - x) \le 2x$ on $[0, \frac{1}{2}]$, so $0 \le \frac{d}{dv}\operatorname{Im}\Phi_{-1}(v - iL) \le \varphi^{-3}(1 - \cos v) \le \frac{\varphi^{-3}}{2} v^2$. Integrating from $0$ to $v$ gives $|\operatorname{Im}\Phi_{-1}(v - iL)| \le \frac{\varphi^{-3}}{6} |v|^3 \le \frac{\pi\varphi^{-3}}{12} v^2 < 0.062 v^2$. Hence for $|\sigma| \le 1$, $\operatorname{Re}\Phi_{-1} + \sigma\operatorname{Im}\Phi_{-1} \le -A_0 - (0.30 - 0.062) v^2 < -A_0 - \frac{1}{5} v^2$.
- *Vertical segments ($u = \pm\frac{\pi}{2} - iy$, $0 \le y \le L$):* By symmetry $\Phi_{-1}(-\bar{u}) = \overline{\Phi_{-1}(u)}$ take $+\frac{\pi}{2} - iy$, where $-e^{iu} = -i e^y$ is purely imaginary. Using $\operatorname{Re}\operatorname{Li}_2(-i r) = \frac{1}{4}\operatorname{Li}_2(-r^2)$ and $\operatorname{Im}\operatorname{Li}_2(-i r) = -\operatorname{Ti}_2(r) = -\int_0^r \frac{\arctan\xi}{\xi}\, d\xi$ ($r = e^y \ge 1$):
  $$\operatorname{Re}\Phi_{-1}\!\left(\frac{\pi}{2} - iy\right) = -\frac{\pi^2}{8} + \frac{y^2}{2} + \frac{1}{8}\operatorname{Li}_2(-e^{2y}) \le -\frac{\pi^2}{8} + \frac{L^2}{2} + \frac{1}{8}\operatorname{Li}_2(-1) = -\frac{13\pi^2}{96} + \frac{L^2}{2} = -1.2207\ldots,$$
  since $\operatorname{Li}_2(-e^{2y})$ is decreasing in $y \ge 0$ with $\operatorname{Li}_2(-1) = -\frac{\pi^2}{12}$. Meanwhile $\operatorname{Im}\Phi_{-1}(\frac{\pi}{2} - iy) = \frac{\pi}{2} y - \frac{1}{2}\operatorname{Ti}_2(e^y)$ has derivative $\frac{\pi}{2} - \frac{1}{2}\arctan(e^y) > 0$, so it increases monotonically from $-\frac{1}{2}\operatorname{Ti}_2(1) = -\frac{1}{2} G = -0.45798\ldots$ (at $y = 0$, $G$ Catalan's constant) to $\frac{\pi}{2} L - \frac{1}{2}\operatorname{Ti}_2(\varphi) = 0.0783\ldots$ (at $y = L$). Thus $|\operatorname{Im}\Phi_{-1}(\pm\frac{\pi}{2} - iy)| \le \frac{1}{2} G < 0.458$, and for $|\sigma| \le 1$, $\operatorname{Re}\Phi_{-1} + \sigma\operatorname{Im}\Phi_{-1} \le -1.2207 + 0.4580 = -0.7627 < -A_0 - \frac{1}{4}$ ($-A_0 = -0.4935$).
- *Real tails ($u = \pm v$, $v \ge \frac{\pi}{2}$):* For $\frac{\pi}{2} \le v \le \pi$, $\operatorname{Re}\Phi_{-1}(\pm v) \le -\frac{\pi^2}{24} - \frac{3\pi^2}{32} = -\frac{13\pi^2}{96} = -1.3365$ and $|\operatorname{Im}\Phi_{-1}| \le \frac{V}{2} = 0.5075$, giving $\operatorname{Re}\Phi_{-1} + \sigma\operatorname{Im}\Phi_{-1} \le -0.8290 < -A_0 - \frac{1}{4}$. For $v \ge \pi$, $\operatorname{Re}\Phi_{-1}(\pm v) + \sigma\operatorname{Im}\Phi_{-1}(\pm v) \le -\frac{v^2}{2} + \frac{\pi^2}{12} + \frac{V}{2} = -\frac{v^2}{4} - (\frac{v^2}{4} - 1.330) \le -\frac{v^2}{4} - 1.13 < -A_0 - \frac{v^2}{4}$. $\square$

---

## 2. Shifted Euler–Maclaurin and the all-orders expansion at $q = 1$

Let $\operatorname{Li}_1(z) := -\log(1 - z)$ and $\operatorname{Li}_{-m}(z) := (z\frac{d}{dz})^m \frac{z}{1 - z} \in \mathbb{Q}(z)$ ($m \ge 0$).

**Lemma P402 (proved).**
Let $\tau = t(1 + i\sigma)$ with $t > 0$ and $|\sigma| \le 1$, and $Q = e^{-2\tau}$.
1. For every $u \in R = [-\frac{\pi}{2}, \frac{\pi}{2}] \times [-L, 0]$, every $|\sigma| \le 1$, and every real $s \ge 0$,
   $$\bigl|1 + e^{iu - s(1+i\sigma)}\bigr| \ge 1 - e^{-1/5} > \frac{1}{6}.$$
   In particular, $(-e^{-\tau/2 + iu}; Q)_\infty$ has no zeros on $R$, and for every integer $M \ge 1$ there exists $C_M > 0$ (independent of $u, \tau$) such that for all $u \in R$, $|\sigma| \le 1$, and $t > 0$,
   $$-\log\bigl(-e^{-\tau/2 + iu}; Q\bigr)_\infty = \frac{1}{2\tau}\operatorname{Li}_2(-e^{iu}) - \sum_{r=0}^{M-1} \frac{(-1)^r B_{r+1}(\frac{1}{4})}{(r+1)!} (2\tau)^r \operatorname{Li}_{1-r}(-e^{iu}) + \mathcal{R}_M^-(u, \tau), \qquad |\mathcal{R}_M^-(u, \tau)| \le C_M |\tau|^M.$$
2. Similarly, for every $u = v + iL$ with $|v| \le \frac{\pi}{2}$, every $|\sigma| \le 1$, and every $s \ge 0$, $|1 - e^{iu - s(1+i\sigma)}| \ge 1 - \varphi^{-1} = \varphi^{-2} > \frac{1}{3}$, and
   $$-\log\bigl(e^{-\tau/2 + iu}; Q\bigr)_\infty = \frac{1}{2\tau}\operatorname{Li}_2(e^{iu}) - \sum_{r=0}^{M-1} \frac{(-1)^r B_{r+1}(\frac{1}{4})}{(r+1)!} (2\tau)^r \operatorname{Li}_{1-r}(e^{iu}) + \mathcal{R}_M^+(u, \tau), \qquad |\mathcal{R}_M^+(u, \tau)| \le C_M |\tau|^M.$$

*Proof.* **(1)** Write $u = x - iy$ ($|x| \le \frac{\pi}{2}$, $0 \le y \le L$) and $w(s) := e^{iu - s(1+i\sigma)} = e^{y-s} e^{i(x - s\sigma)}$.
- If $0 \le s \le L + \frac{1}{5}$: $|\arg w(s)| = |x - s\sigma| \le \frac{\pi}{2} + L + \frac{1}{5} = 2.2520 < \frac{3\pi}{4}$, so $|1 + w(s)| \ge \sin\frac{3\pi}{4} = \frac{1}{\sqrt{2}} > 0.7$.
- If $s > L + \frac{1}{5}$: $|w(s)| = e^{y-s} \le e^{-1/5}$, so $|1 + w(s)| \ge 1 - e^{-1/5} = 0.18127 > \frac{1}{6}$.

Hence for every $u \in R$ and $|\sigma| \le 1$, the function $g(s) := -\log(1 + w(s))$ (principal branch, vanishing as $s \to \infty$) is $C^\infty$ on $[0, \infty)$, with $g^{(r)}(s) = (-1)^r (1 + i\sigma)^r \operatorname{Li}_{1-r}(-w(s))$ ($r \ge 0$). For $r \ge 1$, $\operatorname{Li}_{1-r}(-w)$ is a polynomial of degree $r$ in $\frac{w}{1+w}$ with zero constant term; since $|1 + w(s)| \ge \frac{1}{6}$ and $|w(s)| \le \varphi e^{-s}$, we have $|g^{(r)}(s)| \le C'_r e^{-s}$ uniformly on $u \in R$, $|\sigma| \le 1$, $s \ge 0$.

Apply the shifted Euler–Maclaurin formula with step $h = 2t$ and shift $\frac{1}{4}$ to $-\log(-e^{-\tau/2+iu}; Q)_\infty = \sum_{k=0}^\infty g((k + \frac{1}{4}) h)$:
$$\sum_{k=0}^\infty g\bigl((k + \tfrac{1}{4}) h\bigr) = \frac{1}{h}\int_0^\infty g(s)\, ds - \sum_{r=0}^{M-1} \frac{B_{r+1}(\frac{1}{4})}{(r+1)!} h^r g^{(r)}(0) + (-1)^{M+1}\frac{h^M}{M!}\int_0^\infty \widetilde{B}_M\!\left(\frac{s}{h} - \frac{1}{4}\right) g^{(M)}(s)\, ds,$$
where $\widetilde{B}_M(x) = B_M(x - \lfloor x\rfloor)$ is bounded. Here $h^r g^{(r)}(0) = (-1)^r (2\tau)^r \operatorname{Li}_{1-r}(-e^{iu})$, and the remainder is bounded by $C_M t^M \le C_M |\tau|^M$. Finally, on the closed wedge $\{\zeta = s(1 + i\sigma') : s \ge 0,\ \sigma' \text{ between } 0 \text{ and } \sigma\}$ we still have $|\sigma'| \le 1$, so $|1 + e^{iu - \zeta}| \ge \frac{1}{6}$ everywhere on the wedge and $-\log(1 + e^{iu - \zeta}) = O(e^{-\operatorname{Re}\zeta})$. By Cauchy's theorem,
$$\frac{1}{h}\int_0^\infty g(s)\, ds = \frac{1}{2\tau}\int_0^\infty -\log\bigl(1 + e^{iu - \zeta}\bigr)\, d\zeta = \frac{1}{2\tau}\operatorname{Li}_2(-e^{iu})$$
(the last equality holds for $|e^{iu}| < 1$ by termwise integration of $-\log(1 - z e^{-\zeta}) = \sum_{m \ge 1} z^m e^{-m\zeta}/m$, and extends to all $z = -e^{iu}$ with $u \in R$ by analytic continuation in $\mathbb{C} \setminus [1, \infty)$).

**(2)** For $u = v + iL$, $|e^{iu - s(1+i\sigma)}| = \varphi^{-1} e^{-s} \le \varphi^{-1} < 1$, so $|1 - e^{iu - s(1+i\sigma)}| \ge 1 - \varphi^{-1} = \varphi^{-2} > \frac{1}{3}$, and the exact same Euler–Maclaurin proof applies to $g_+(s) = -\log(1 - e^{iu - s(1+i\sigma)})$. $\square$

**Theorem 328 (proved, given Lemmas P401–P402, `v189` Lemmas P184–P185, `v190` Lemmas P190, P192, `v213` Theorem 226, Corollary 76, and `v217` Lemma P267).**
1. *(All-orders Galois-conjugate expansion at $q = 1$, proving `v224` Observation M90 (a).)* For every integer $J \ge 1$, there exist $t_0, C_J > 0$ such that for all $\tau = t(1 + i\sigma)$ with $0 < t \le t_0$ and $|\sigma| \le 1$,
   $$G(-1; e^{-\tau}) = \left(\frac{2}{\sqrt{5}}\right)^{1/2} e^{-\frac{\pi^2}{20\tau}}\left(\sum_{j=0}^{J-1} \alpha_j (-\tau)^j + \varepsilon_J(\tau)\right), \qquad |\varepsilon_J(\tau)| \le C_J |\tau|^J.$$
2. *(Uniform wide-sector bound at $q = 1$.)* For every fixed $\Lambda > 0$, there exist $t_0, C > 0$ (depending on $\Lambda$) such that for all $\tau = t(1 + i\sigma)$ with $0 < t \le t_0$ and $|\sigma| \le \Lambda$,
   $$\bigl|G(-1; e^{-\tau})\bigr| \le C t^{-C} e^{0.053/t}.$$

*Proof.* **(2)** By `v189` Lemma P184 with $c = -1$, `v217` Lemma P267 (a) (extending `v189` Lemma P185 (b) to $|\sigma| \le \Lambda$), and the exact estimate `(★)` of `v189` Lemma P189:
$$|G(-1; e^{-\tau})| = |g_{-1}(\tau)| \le C t^{-C} \int_{\mathbb{R}} \exp\!\left(\frac{\operatorname{Re}\Phi_{-1}(u') + \sigma\operatorname{Im}\Phi_{-1}(u')}{t(1 + \sigma^2)} + \Lambda |u'|\right) du'.$$
By Lemma P401 (1), the exponent is at most $0.053/t + \Lambda(2\pi + 2\Lambda)$ for $|u'| \le 2\pi + 2\Lambda$ and at most $-\frac{u'^2}{4 t(1 + \Lambda^2)} + \Lambda|u'|$ for $|u'| \ge 2\pi + 2\Lambda$, yielding $|G(-1; e^{-\tau})| \le C t^{-C} e^{0.053/t}$.

**(1)** Start from `v189` Lemma P184 with $c = -1$: $g_{-1}(\tau) = (2\pi\tau)^{-1/2}\int_{\mathbb{R}} e^{-u^2/(2\tau)}/(-e^{-\tau/2+iu}; Q)_\infty\, du$. By Lemma P402 (1), the integrand is holomorphic on the closed rectangle $R = [-\frac{\pi}{2}, \frac{\pi}{2}] \times [-L, 0]$ for all $|\sigma| \le 1$, so by Cauchy's theorem we deform $\mathbb{R}$ to the 5-piece U-contour $\Gamma$:
- *Real tails ($|u| \ge \frac{\pi}{2}$):* As in `(★)` of `v189` Lemma P189 (using Lemma P185 (b) on $|e^{-\tau/2+iu}| = e^{-t/2}$), the integrand has modulus $\le C t^{-C}\exp(\operatorname{Re}(\Phi_{-1}(u')/\tau) + |u'|)$ with $u' = u - t\sigma/2$. By Lemma P401 (2), for $t$ small enough that $|u'| \ge \frac{\pi}{2} - \frac{t}{2}$ gives $\operatorname{Re}((\Phi_{-1}(u') + A_0)/\tau) \le -\frac{1}{10 t}$ on $\frac{\pi}{2} - \frac{t}{2} \le |u'| \le \pi$ and $\le -\frac{u'^2}{8 t}$ for $|u'| \ge \pi$, the tails contribute $O(t^{-C} e^{-A_0\operatorname{Re}(1/\tau) - 1/(10 t)}) = O_J(|\tau|^J |e^{-A_0/\tau}|)$.
- *Vertical segments ($u = \pm\frac{\pi}{2} - iy$, $0 \le y \le L$):* By Lemma P402 (1) with $M = 1$, $|1/(-e^{-\tau/2+iu}; Q)_\infty| \le C \exp(\operatorname{Re}(\frac{1}{2\tau}\operatorname{Li}_2(-e^{iu})))$, so by Lemma P401 (2) the integrand has modulus $\le C\exp(-A_0\operatorname{Re}(1/\tau) - \frac{1}{8 t})$, contributing $O(t^{-1/2} e^{-A_0\operatorname{Re}(1/\tau) - 1/(8 t)}) = O_J(|\tau|^J |e^{-A_0/\tau}|)$.
- *Bottom segment ($u = v - iL$, $|v| \le \frac{\pi}{2}$):* By Lemma P402 (1) with $M = J$, the integrand is $e^{\Phi_{-1}(v - iL)/\tau} A_J^-(v, \tau)$, where
  $$A_J^-(v, \tau) = (1 + \varphi e^{iv})^{-1/4} \exp\!\left(-\sum_{r=1}^{J-1} \frac{(-1)^r B_{r+1}(\frac{1}{4})}{(r+1)!}(2\tau)^r \operatorname{Li}_{1-r}(-\varphi e^{iv}) + \mathcal{R}_J^-(v - iL, \tau)\right),$$
  with $|\mathcal{R}_J^-| \le C_J |\tau|^J$ (using $-B_1(\frac{1}{4}) = +\frac{1}{4}$ and $\operatorname{Li}_1(-\varphi e^{iv}) = -\log(1 + \varphi e^{iv})$). By Lemma P401 (2), $\operatorname{Re}((\Phi_{-1}(v - iL) + A_0)/\tau) \le -\frac{v^2}{10 t}$ on $|v| \le \frac{\pi}{2}$. Applying `v190` Lemma P190 (Laplace's method to order $J$) with $\Psi(v) = \Phi_{-1}(v - iL) + A_0$ and $\beta_- = -\Phi_{-1}''(-iL) = \frac{\sqrt{5}}{2\varphi}$ gives
  $$g_{-1}(\tau) = \frac{(1 + \varphi)^{-1/4}}{\beta_-^{1/2}} e^{-A_0/\tau}\left(\sum_{j=0}^{J-1} a_j(-\varphi)\,\tau^j + O_J(|\tau|^J)\right).$$
  Here $(1 + \varphi)^{-1/4}\beta_-^{-1/2} = \varphi^{-1/2}(2\varphi/\sqrt{5})^{1/2} = (2/\sqrt{5})^{1/2}$, and each $a_j(w)$ is the exact rational function in $\mathbb{Q}(w)$ produced by the Gaussian moment expansion of
  $$\exp\!\left(\frac{1}{\tau}\sum_{m \ge 3} \frac{(iv)^m}{2\cdot m!}\operatorname{Li}_{2-m}(w) - \sum_{r \ge 0,\ m \ge 0,\ (r,m)\ne(0,0)} \frac{(-1)^r B_{r+1}(\frac{1}{4})}{(r+1)!}(2\tau)^r \frac{(iv)^m}{m!}\operatorname{Li}_{1-r-m}(w)\right)$$
  against the Gaussian $e^{-B(w) v^2/(2\tau)}$, where $B(w) = 1 + \frac{w}{2(1 - w)} = \frac{2 - w}{2(1 - w)} \in \mathbb{Q}(w)$ (only even powers of $v$ survive, so every $i^{2k} = (-1)^k$ is rational and $a_j(w) \in \mathbb{Q}(w)$ has denominators dividing powers of $(1 - w)(2 - w)$).

Now apply the exact same Lemma P402 (2) and `v190` Lemma P190 to $g_1(\tau) = \mathcal{O}(e^{-\tau})$ along $u = v + iL$ (as in `v190` Lemma P192 (b)): the leading prefactor is $(1 - \varphi^{-1})^{-1/4} B(\varphi^{-1})^{-1/2} = \varphi^{1/2}(2/(\sqrt{5}\varphi))^{1/2} = (2/\sqrt{5})^{1/2}$, and the $\tau^j$ coefficient is $a_j(\varphi^{-1})$ for the **identical** rational function $a_j(w) \in \mathbb{Q}(w)$. By uniqueness of asymptotic expansions and `v213` Theorem 226, $a_j(\varphi^{-1}) = \alpha_j$. Applying the Galois automorphism $\sigma: \sqrt{5} \mapsto -\sqrt{5}$ of $\mathbb{Q}(\sqrt{5})/\mathbb{Q}$, which maps $\varphi^{-1} = \frac{-1+\sqrt{5}}{2}$ to $-\varphi = \frac{-1-\sqrt{5}}{2}$, gives $a_j(-\varphi) = \sigma(a_j(\varphi^{-1})) = \sigma(\alpha_j)$. Finally, by `v213` Corollary 76, $\alpha_j \in \mathbb{Q}$ for even $j$ and $\alpha_j \in \sqrt{5}\,\mathbb{Q}$ for odd $j$, so $\sigma(\alpha_j) = (-1)^j \alpha_j$. $\square$

---

## 3. $G(-1; q)$ at $q = \pm i$, at orders $3$ and $6$, and on the rest of the circle

**Lemma P403 (proved, given Lemma P401, `v189` Lemmas P184–P186, `v215` Lemmas P256, P259, `v216` Lemmas P260–P261, P263, and `v217` Lemmas P265–P267).**
Let $z = e^{i\pi/4}$, $\omega = e^{2\pi i/3}$, $\zeta_6 = e^{i\pi/3} = -\omega^2$, and let $d_j^\pm$ ($d_0^+ = i a_+$, $d_0^- = a_-$) be the fourth-root coefficients of `v215` Theorem 227. There exist $t_0, C > 0$ such that for $0 < t \le t_0$:
1. *(Near $q = \pm i$.)* For $\operatorname{Re}\tau > 0$:
   $$G(-1; i e^{-\tau}) = \frac{1}{2}\Bigl[-z\, G_z(\tau) + G_{z^3}(\tau) + z\, G_{-z}(\tau) + G_{-z^3}(\tau)\Bigr], \qquad G(-1; -i e^{-\tau}) = \overline{G(-1; i e^{-\bar{\tau}})}.$$
   Hence for every $J \ge 1$ and $0 \le \sigma \le \lambda$,
   $$G(-1; i e^{-\tau}) = -e^{iV/(8\tau)}\left(\sum_{j=0}^{J-1} d_j^+ \tau^j + O_J(|\tau|^J)\right) + O\bigl(t^{-C} e^{0.00875/t}\bigr),$$
   and for $-\lambda \le \sigma \le 0$,
   $$G(-1; i e^{-\tau}) = +e^{-iV/(8\tau)}\left(\sum_{j=0}^{J-1} d_j^- \tau^j + O_J(|\tau|^J)\right) + O\bigl(t^{-C} e^{0.00875/t}\bigr).$$
2. *(Near orders $3$ and $6$.)* With $a_k, a'_k$ from `v216` Lemma P261:
   $$G(-1; \zeta_6 e^{-\tau}) = \frac{1}{2}(1 + i)\sum_{k=0}^2 a'_k\, G^\omega_{-i\omega^k}(\tau) + \frac{1}{2}(1 - i)\sum_{k=0}^2 a'_k\, G^\omega_{i\omega^k}(\tau), \qquad G(-1; \omega e^{-\tau}) = \sum_{k=0}^2 a_k\, G^{\omega^2}_{-\omega^k}(\tau),$$
   and for all $|\sigma| \le \lambda$, $|G(-1; \zeta_6 e^{-\tau})| \le C t^{-C} e^{V/(36 t)}$ and $|G(-1; \omega e^{-\tau})| \le C t^{-C} e^{0.006/t}$ (and the same at $\bar{\zeta}_6, \bar{\omega}$ by conjugation).
3. *(Rest of the circle.)* For $q = e^{-t + i\theta}$ with $\theta$ at distance at least $\Lambda t$ from $0$ and $\pi$, and at least $\lambda t$ from $\pm\frac{\pi}{2}$ (modulo $2\pi$):
   $$\bigl|G(-1; q)\bigr| \le \exp\!\left(\frac{\pi^2}{180 t} + C t^{-1/2}\log\frac{1}{t}\right).$$

*Proof.* **(1)** By `v215` Lemma P256 (a), $i^{m(m+1)/2} = \frac{1}{2}(z^{3m} + (-z^3)^m) + \frac{1}{2} z (z^m - (-z)^m)$, where the first sum is supported on even $m$ and the second on odd $m$. Multiplying by $(-1)^m$ negates the odd-$m$ part and leaves the even-$m$ part unchanged, giving the exact identity for $G(-1; i e^{-\tau})$. Since $G(-1; q)$ has real coefficients, $G(-1; -i e^{-\tau}) = \overline{G(-1; i e^{-\bar{\tau}})}$. Comparing with `v215` Lemma P256 (b) ($\mathcal{O}(i e^{-\tau}) = \frac{1}{2}[z G_z + G_{z^3} - z G_{-z} + G_{-z^3}]$) and applying `v215` Lemma P259 together with `v217` Theorem 230 (b) (which replaces $e^{V/(32t)}$ by $e^{0.035/(4t)} = e^{0.00875/t}$ via Lemma P266): for $0 \le \sigma \le \lambda$, the dominant pair $\pm z$ carries the negated sign (hence $-e^{iV/(8\tau)}\sum d_j^+ \tau^j$) while $G_{\pm z^3}$ are $O(t^{-C} e^{0.00875/t})$; for $-\lambda \le \sigma \le 0$, the dominant pair $\pm z^3$ is unchanged (hence $+e^{-iV/(8\tau)}\sum d_j^- \tau^j$) while $G_{\pm z}$ are $O(t^{-C} e^{0.00875/t})$.

**(2)** At $\zeta_6 = e^{i\pi/3}$, multiplying `v216` Lemma P261 (b) by $(-1)^m$ replaces $(\pm i)^m$ by $(\mp i)^m$, swapping $\frac{1}{2}(1 - i)$ and $\frac{1}{2}(1 + i)$; the exact same bound of `v216` Lemma P263 and Corollary 80 gives $|G(-1; \zeta_6 e^{-\tau})| \le C t^{-C} e^{V/(36 t)}$ on $|\sigma| \le \lambda$. At $\omega = e^{2\pi i/3}$, multiplying `v216` Lemma P261 (a) by $(-1)^m$ replaces $\omega^k$ by $-\omega^k$, giving $G(-1; \omega e^{-\tau}) = \sum_{k=0}^2 a_k G^{\omega^2}_{-\omega^k}(\tau)$. By `v216` Lemma P261 (c),
$$G^{\omega^2}_{-\omega^k}(\tau) = (2\pi\tau)^{-1/2} \int_{\mathbb{R}} \frac{e^{-u^2/(2\tau)}}{(-\omega^k e^{-\tau/2+iu}; \omega^2 Q)_\infty}\, du.$$
Apply `v216` Lemma P260 (b) with $N' = 3$, $\xi = \omega^2$, $w = -\omega^k e^{-\tau/2+iu}$, and $z_r = w \omega^{2r} Q^r = e^{-t/2 - 2rt}(-\omega^{k+2r}) e^{i(u - (2r + 1/2)t\sigma)}$ ($r = 0, 1, 2$): $|1 - z_r|^{-1/2} \le C t^{-1/2}$, $|R(z_r, 3\tau)| \le C$, and with $u' := u - \frac{t\sigma}{2}$ we have $|z_r - (-\omega^{k+2r} e^{iu'})| \le C t$ so $|\operatorname{Li}_2(z_r) - \operatorname{Li}_2(-\omega^{k+2r} e^{iu'})| \le \sum_{m \ge 1} \min(2, C m t)/m^2 \le C t(1 + \log(1/t))$. Using $\sum_{r=0}^2 \operatorname{Li}_2(-\omega^{k+2r} e^{iu'}) = \frac{1}{3}\operatorname{Li}_2((-e^{iu'})^3) = \frac{1}{3}\operatorname{Li}_2(-e^{3iu'})$ (since $(-\omega^k)^3 = -1$), we get the `(★)`-type bound
$$\bigl|G^{\omega^2}_{-\omega^k}(\tau)\bigr| \le C t^{-C} \int_{\mathbb{R}} \exp\!\left(\operatorname{Re}\!\left(\frac{\Phi_{-1}(3u')}{9\tau}\right) + \lambda |u'|\right) du'.$$
By Lemma P401 (1) applied at $3u'$, $\operatorname{Re}(\Phi_{-1}(3u')/(9\tau)) \le \frac{0.053}{9 t} < \frac{0.0059}{t}$ for all $u' \in \mathbb{R}$, and $\le -\frac{u'^2}{4 t(1 + \lambda^2)}$ for $|3u'| \ge 2\pi + 2\lambda$. Integrating gives $|G(-1; \omega e^{-\tau})| \le C t^{-C} e^{0.006/t}$.

**(3)** By `v189` Lemma P184 with $c = -1$ and Lemma P185 (a) (which depends only on $|c| = 1$), $|G(-1; e^{-t+i\theta})| \le 2 t^{-1/2} e^{S(t, 2\theta)}$ for every $\theta \in \mathbb{R}$. Repeating the 4-case Dirichlet approximation of `v217` Theorem 230 (a) (using `v217` Lemma P265 for $k = 1, 2, \ge 4$ and $k = 3$ outside $|\theta - \pi h/3| \le \lambda t$, and part (2) inside $|\theta - \pi h/3| \le \lambda t$, since $\max(\frac{V}{36}, 0.006) = 0.0282 < \frac{\pi^2}{180} = 0.0548$) gives (3). $\square$

---

## 4. Sharp circle-method theorem and exact sign-change law for $g(n)$

**Theorem 329 (proved, given Theorem 328, Lemma P403, `v224` Lemma P284 (c), `v212` Lemma P250, `v217` Lemma P267, `v218` Lemma P271, and `v232` Theorem 243).**
With $J = J(n) := \lfloor\sqrt{n}/2\rfloor$, as $n \to \infty$:
$$g(n) = (-1)^n \widetilde{W}_J(n) + \widetilde{F}_4(n) + O\bigl(n^{-5/4} e^{(\sqrt{V}/2)\sqrt{n}}\bigr),$$
where $\widetilde{W}_J(n) = \operatorname{Re}\bigl[(1 - i)(2/\sqrt{3})^{1/2}\sum_{j=0}^{J-1} \beta_j B_j(A_1, n)\bigr]$ and
$$\widetilde{F}_4(n) := 2\operatorname{Re}\bigl\{i^{-n}\bigl[-i a_+ B_0(iV/8, n) + a_- B_0(-iV/8, n)\bigr]\bigr\} = K_4 n^{-3/4} e^w\Bigl[a_+\cos\!\left(w - \frac{3\pi}{8} - \frac{\pi n}{2}\right) + a_-\cos\!\left(w + \frac{\pi}{8} + \frac{\pi n}{2}\right)\Bigr]\bigl(1 + O(n^{-1/2})\bigr),$$
with $w = \frac{\sqrt{Vn}}{2}$ and $K_4 = \frac{V^{1/4}}{2^{3/4}\sqrt{\pi}}$.

*Proof.* Set $t = \sqrt{V/(16n)}$ so $nt = \frac{V}{16 t} = \frac{\sqrt{Vn}}{4}$ and $e^{V/(8t)} = e^{\sqrt{Vn}/2}$. By Cauchy's formula on $|q| = e^{-t}$, $g(n) = \frac{1}{2\pi}\int_{-\pi}^\pi G(-1; e^{-t+i\theta}) e^{n(t - i\theta)}\, d\theta$. Split the circle into the same five pieces as in `v232` Theorem 243 (recording exponents $x$ in $e^{x/t}$, compared against $\frac{V}{8} = 0.12687$):
- *The rest of the circle:* By Lemma P403 (3), $x = \frac{V}{16} + \frac{\pi^2}{180} + o(1) = 0.11827 < \frac{V}{8}$.
- *The sector at $q = 1$ ($|\sigma| \le \Lambda$):* By Theorem 328 (2), $|G(-1; e^{-\tau})| \le C t^{-C} e^{0.053/t}$, giving $x = \frac{V}{16} + 0.053 = 0.11643 < \frac{V}{8}$. (No $M_J(n)$ term enters at all.)
- *The sector at $q = -1$ ($|\sigma| \le \Lambda$):* By `v224` Lemma P284 (c), $G(-1; -e^{-\tau}) = \frac{1}{2}(1 - i) g_i(\tau) + \frac{1}{2}(1 + i) g_{-i}(\tau)$, with $g_{-i}(\tau) = \overline{g_i(\bar{\tau})}$. The contribution is $(-1)^n \cdot 2\operatorname{Re}\widetilde{\mathfrak{J}}$, where $\widetilde{\mathfrak{J}} = \frac{1}{2\pi i}\int_{|\sigma| \le \Lambda} \frac{1}{2}(1 - i) g_i(\tau) e^{n\tau}\, d\tau$. Every bound on $g_i(\tau)$ and contour completion from `v232` Theorem 243 (`v217` Lemma P267 (b), `v218` Lemma P271, `v212` Lemma P250) applies verbatim with $(1 + i)$ replaced by $(1 - i)$, yielding $(-1)^n \widetilde{W}_J(n) + O(t^{-C} e^{0.12589/t})$ ($0.12589 < \frac{V}{8}$).
- *The sectors at $q = \pm i$ ($|\sigma| \le \lambda$):* By Lemma P403 (1), $G(-1; i e^{-\tau})$ satisfies the exact same expansions as $\mathcal{O}(i e^{-\tau})$ in `v232` Theorem 243 with $d_0^+ = +i a_+$ replaced by $-i a_+$ and $d_0^- = a_-$ unchanged. Repeating the contour completion of `v232` Theorem 243 verbatim (and adding the conjugate sector at $-i$) gives $\widetilde{F}_4(n) + O(n^{-5/4} e^{(\sqrt{V}/2)\sqrt{n}})$.

Since all discarded exponents are at most $0.12589 < \frac{V}{8} = 0.12687$, they are $O(e^{(\sqrt{V}/2 - 0.003)\sqrt{n}})$, proving the theorem. The leading form of $\widetilde{F}_4(n)$ follows from $B_0(\pm iV/8, n) = 2^{1/4} w^{1/2} e^{(1\pm i)w \pm i\pi/8}/(2n\sqrt{2\pi})\cdot(1 + O(n^{-1/2}))$ (as in `v232` Corollary 97 (a)), noting $-i e^{i(w + \pi/8)} = e^{i(w - 3\pi/8)}$. $\square$

**Corollary 154 (proved, given Theorem 329 and `v213` Theorem 226).**
1. *(Sharp error against $\widetilde{W}_{J(n)}$.)* $g(n) = (-1)^n \widetilde{W}_{J(n)}(n) + O(n^{-3/4} e^{(\sqrt{V}/2)\sqrt{n}})$, and
   $$\limsup_{n \to \infty} \bigl|g(n) - (-1)^n \widetilde{W}_{J(n)}(n)\bigr|\, n^{3/4} e^{-(\sqrt{V}/2)\sqrt{n}} = \frac{V^{1/4}}{\sqrt{2\pi}} = 0.40042\ldots.$$
2. *(Two-term asymptotic and almost-alternating sign pattern of $v_5(q) = G(-1; q)$.)* Set $\kappa_g := \frac{17\sqrt{3V}}{432} - \frac{3}{16\sqrt{V}} = -0.117448\ldots$ and $\Delta_g := \frac{2\kappa_g}{\sqrt{V}} = \frac{17\sqrt{3}}{216} - \frac{3}{8V} = -0.233161\ldots$. As $n \to \infty$,
   $$g(n) = (-1)^n C_0\, n^{-3/4} e^{\sqrt{Vn}}\left[\left(1 + \frac{\kappa_g}{\sqrt{n}}\right)\sin\!\left(\sqrt{Vn} + \frac{3\pi}{8}\right) - \frac{\kappa_g}{\sqrt{n}}\cos\!\left(\sqrt{Vn} + \frac{3\pi}{8}\right) + O\!\left(\frac{1}{n}\right)\right],$$
   where the bracket equals $(1 + \frac{\kappa_g}{\sqrt{n}})\sin(\sqrt{Vn} + \frac{3\pi}{8} - \frac{\kappa_g}{\sqrt{n}}) + O(\frac{1}{n})$. Consequently:
   - $g(n) g(n+1) < 0$ holds on a set of natural density $1$ (almost alternating signs),
   - all sign changes of $(-1)^n g(n)$ occur at $s_m + \Delta_g + O(m^{-1})$, where $s_m := \frac{\pi^2(m - 3/8)^2}{V}$, and
   - there are infinitely many $n$ with $g(n) g(n+1) > 0$ (in fact, among every three consecutive integers $m, m+1, m+2$, at least one satisfies $\operatorname{dist}(s_m + \Delta_g, \mathbb{Z}) > 0.11$, and for all sufficiently large such $m$, $n = \lfloor s_m + \Delta_g \rfloor$ satisfies $g(n) g(n+1) > 0$).

*Proof.* **(1)** Putting $\theta = w + \frac{\pi}{8}$, the trigonometric bracket of $\widetilde{F}_4(n)$ in Theorem 329 is $\pm(a_-\cos\theta + a_+\sin\theta)$ for even $n$ and $\mp(a_+\cos\theta + a_-\sin\theta)$ for odd $n$. In both cases its amplitude is $(a_+^2 + a_-^2)^{1/2} = 2^{1/4}$, and since $w(n + 4) - w(n) \to 0$ while $w(n) \to \infty$, the bracket comes arbitrarily close to $2^{1/4}$, giving `limsup` $= K_4 \cdot 2^{1/4} = V^{1/4}/\sqrt{2\pi}$.

**(2)** From Theorem 329, keeping $j = 0, 1$ in $\widetilde{W}_J(n)$ (with $\beta_0 = 1$, $\beta_1 = -\frac{17\sqrt{3}}{216} i$ from `v213` Theorem 226, and the remaining terms $j \ge 2$ bounded by $O(n^{-7/4} e^{\sqrt{Vn}})$ using $|I_\nu(\xi)| \le C|\xi|^{-1/2} e^{\operatorname{Re}\xi}$ and $|\beta_j| \le C j! R^{-j}$), set $\xi = 2\sqrt{A_1 n} = (1 + i)\sqrt{Vn}$. Using $I_1(\xi) = (2\pi\xi)^{-1/2} e^\xi(1 - \frac{3}{8\xi} + O(\xi^{-2}))$ and $I_2(\xi) = (2\pi\xi)^{-1/2} e^\xi(1 + O(\xi^{-1}))$, we have
$$B_0(A_1, n) + \beta_1 B_1(A_1, n) = \left(\frac{A_1}{n}\right)^{1/2}\frac{e^\xi}{\sqrt{2\pi\xi}}\left(1 - \frac{3}{8(1 + i)\sqrt{Vn}} + \beta_1\sqrt{\frac{A_1}{n}} + O\!\left(\frac{1}{n}\right)\right).$$
Since $\frac{1}{1+i} = \frac{1-i}{2}$ and $\beta_1\sqrt{A_1} = \frac{17\sqrt{3V}}{432}(1 - i)$, the bracket equals $1 + \frac{\kappa_g}{\sqrt{n}}(1 - i) + O(n^{-1})$. Also $(1 - i)(2/\sqrt{3})^{1/2} (A_1/n)^{1/2} (2\pi\xi)^{-1/2} = C_0 n^{-3/4} e^{-i\pi/8} = C_0 n^{-3/4} e^{i(3\pi/8 - \pi/2)}$. Taking the real part of $e^{i(\sqrt{Vn} + 3\pi/8 - \pi/2)}(1 + \frac{\kappa_g}{\sqrt{n}}(1 - i))$ yields the displayed two-term formula.

Setting $\psi(n) := \sqrt{Vn} + \frac{3\pi}{8} - \frac{\kappa_g}{\sqrt{n}}$, the zeros of $\psi(x) = m\pi$ lie at $x_m = s_m + \Delta_g + O(m^{-1})$. For $n$ at distance $> 1$ from $\{x_m\}$, $|\sin\psi(n)| \gg n^{-1/2}$ while the error is $O(n^{-1})$, so $\operatorname{sgn}((-1)^n g(n)) = \operatorname{sgn}(\sin\psi(n))$ and $g(n) g(n+1) < 0$ outside the $O(N^{1/2})$ integers within distance $2$ of $\{x_m \le N\}$, proving natural density $1$. Finally, for the second difference of $s_m + \Delta_g$:
$$(s_{m+2} + \Delta_g) - 2(s_{m+1} + \Delta_g) + (s_m + \Delta_g) = \frac{2\pi^2}{V} = 19.44861\ldots, \qquad \operatorname{dist}\!\left(\frac{2\pi^2}{V}, \mathbb{Z}\right) = 0.44861\ldots > 0.44.$$
By the triangle inequality, among every three consecutive integers $m, m+1, m+2$, at least one satisfies $\operatorname{dist}(s_m + \Delta_g, \mathbb{Z}) > 0.11$. For all sufficiently large such $m$, putting $n = \lfloor s_m + \Delta_g \rfloor$, both $n$ and $n + 1$ lie at distance $> 0.10$ on opposite sides of $x_m$, so $\sin\psi(n)$ and $\sin\psi(n+1)$ have opposite signs with modulus $\ge c n^{-1/2} \gg O(n^{-1})$, whence $(-1)^n g(n)$ and $(-1)^{n+1} g(n+1)$ have opposite signs, i.e., $g(n) g(n+1) > 0$. $\square$

**Observation M116 (verified for $n < 10\,000$).**
For $70 \le n < 10\,000$, there are exactly $29$ integers $n$ with $g(n) g(n+1) > 0$, and they are literally $\lfloor s_m + \Delta_g \rfloor$ for $m = 4, \dots, 32$ — matching all $7$ shifted cases ($m \in \{5, 12, 14, 16, 20, 28, 29\}$) where $\lfloor s_m + \Delta_g \rfloor \ne \lfloor s_m \rfloor$. At $m = 3$, $s_3 + \Delta_g = 66.773\ldots$, and the exact integer $g(67) = 0$ separates $g(66) = 3$ and $g(68) = -5$.

---

## 5. Numerical and symbolic verification (`psi_star/v285/run_log.txt`)

All five check groups in `psi_star/v285/verify_mirror_oddeven.py` pass in 15.47 s (`sympy` + exact $\mathbb{Q}(\sqrt{5})$ arithmetic + `mpmath` at 40–80 dps):

| Check | Content | Result |
|---|---|---|
| 1 | Lemma P401: global real-axis max on $\mathbb{R}^2$ vs $0.053$; U-contour bounds on all 5 pieces for $\|\sigma\| \le 1$ | max `0.0383004 < 0.0529783 < 0.053`; vert/tail $\le -0.38505 < -0.25$ |
| 2 | Lemma P402 & Theorem 328 (1): shifted Euler–Maclaurin on $R$ (`M=6, sigma=0.8`); exact $\mathbb{Q}(\sqrt{5})$ proof of $a_j(-\varphi) = (-1)^j \alpha_j$ for $j = 0 \dots 10$; complex-sector test of $G(-1; e^{-\tau})$ at $\sigma \in \{0, 0.5, 1.0\}$ (`J=6`) | EM ratio `1.0001`; exact $j \le 10$; ratios `1.066 → 1.031` |
| 3 | Lemma P403: exact fourth-root decomposition and asymptotics at $q = i e^{-\tau}$ ($\sigma = 0, \pm 0.8$); order-3 decay at $q = \omega e^{-t}$ ($t\log\|G\| = -0.0421, -0.0488 \to -\pi^2/180$); exact character identities at orders 4, 3, 6 | exact / $O(\|\tau\|)$ verified |
| 4 | Theorem 329: exact $g(n)$ vs $(-1)^n \widetilde{W}_J(n) + \widetilde{F}_4(n)$ across $n \in \{400..403, 1600..1603, 3600..3601, 6400..6403\}$ | max `0.28403` (down to `0.0280, 0.0089, -0.0276, -0.0094` at $n = 6400..6403$) |
| 5 | Corollary 154 & Observation M116: two-term asymptotic check ($n \in [1000..9999]$), exact $\Delta_g = -0.23316057$, $\operatorname{dist}(2\pi^2/V, \mathbb{Z}) = 0.448615$, and all $29$ same-sign pairs on $70 \le n < 10\,000$ | max err $\cdot n = 0.11558 < 0.2$; exact 29/29 pairs (7/7 shifted); $g(67) = 0$ |

---

## 6. Open / follow-up

1. ~~**Check by a second instance**~~ (done 27 Dec 2026 by Claude Opus 5.5; see the note at the top) of Lemmas P401–P403, Theorems 328–329, Corollary 154, and Observation M116.
2. **Borel / optimal truncation at $q = 1$:** Extending Theorem 328 (1) to an exact Laplace representation with cut series in $|\sigma| \le \Lambda$ (analogous to `v232` Lemma P304–P305, though not needed for Theorem 329 since the real-axis bound $0.053 < \frac{\pi^2}{180}$ already beats $\frac{V}{16}$).
3. **Subleading sixth-root / fourth-root terms in $g(n)$:** Because the third-root contribution to $g(n)$ decays exponentially ($e^{-\pi^2/(180 t)}$), cutting the fourth-root series at $q = \pm i$ (as `v219` did for $\theta_4\mathcal{O}$) directly exposes the $q = \pm e^{\pm i\pi/3}$ sixth-root layer of size $e^{\sqrt{Vn}/3}$.
