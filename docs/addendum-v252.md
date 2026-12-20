# addendum v252 (Uniform volume rule as $z \to 1$ and explicit linear-in-volume sector bound $\varepsilon(a) \ge c \cdot \operatorname{Vol}(a)$ for Theorem 13 (b))

Antigravity / Gemini Neon with Mario Klingemann, 20 Dec 2026.

**Independent check** (Claude Opus, 20 Dec 2026, `psi_star/v252/check_v252.py`, own code from the text and from the definitions of v16 §1, v22 §2–3 and v27; nothing from `proof_volume_uniform.py`; numpy/scipy, mpmath, python-flint ball arithmetic for F; 80 seconds; 14 checks, all pass after the corrections below). Read line by line: **Lemma P342** (all four parts; the derivative formulas, the end values via Euler's and Landen's identities, the case split in (1d), the contour shift and the functional equation in (2)); **Lemma P343** (the residues, the Bernoulli expansion of θ/sin θ, the bounds on the shifted line, the functional equation for π < |Im u| ≤ 3π); **Theorem 279** Step 1 (the formula for H'', the harmonic bound 1.1321, the four cases) and the saddle value and branch in Case A; Steps 2–3 were read (the numbers of Step 3: Vol(0.15) = 0.4409, π − η₀(0.15) = 0.2632, the curvature 0.167 ≥ 0.097, are right) and tested numerically, see the second part below; **Theorem 280** piece by piece (every constant and the three regions of a in Part (3)). Tested: Lemma P342 (1) on 40401 values of a, the constants −19π²/15, −5π²/12, −π²/15 to 40 digits, min Im W/Vol = 0.853, the distance ln φ attained; (2) through its exponent identities. Lemma P343 (1) against Λ(u) by quadrature of the integral of v16 §1 (along Im σ = ½), X = 8 … 256, Re u = −0.25, −0.6, −1.5, Im u on and across ±π: E_K/|t|^{2K−1} is constant in X for K = 1, 2, 3 (the next term of the series); (2) through the inversion relation. **Theorem 279** (1) against the exact finite sum F(z; e^{2πi/X}) in ball arithmetic (the terms reach about e^{X/4} and cancel): sup over a ∈ [10⁻⁴, 1 − 10⁻⁴] of X·(|F/Π − 1| − T_J − 2T_dec·[a > 0.15])₊ is 1.63–1.68 for X = 32 … 8192, not growing, and 1.23 on (0, 0.15] without T_dec; (3) X(F/Π − 1) → K(a) (Richardson, error 3·10⁻⁷) and K(0⁺) = K(1⁻) = −11πi/30. Step 1: the four saddles are critical, η_c + π ≥ 0.178, and the (L1) margins are 1.30, 1.16, 0.65, 0.66 (stated ¾, ¾, 0.30, 0.35). **Theorem 280** on 2001 values of a from 10⁻⁵: every c_j and M_j as stated (actual 0.238, 0.238, 0.315, 0.118, 0.118 and 3.14, 3.11, 2.28, 3.56, 3.56), and the margin at τ = Vol/1800 is −0.118 ≤ −1/72. **Corrected in place:** (i) Theorem 279 (3) said |K(a)| ≤ 1.584, which is |K(½)|; the maximum is 1.6327 at a ≈ 0.441, so the bound now reads |K(a)| ≤ 1.633. (ii) In Step 1, Case B, the bound H′ > 1.06 on the left part does not give the constant ¾ claimed for H(s) − H(0) ≤ −c min(s², |s|) (at |s| = 1 it gives about 0.69); it gives ½, which is now stated (any positive constant suffices, and Step 2 uses 0.30). My slips: the finite sum F in double precision lost everything to cancellation for small a and large X (it gave log|F| ≈ 52 instead of 3 at X = 512), and my first ball-arithmetic precision was too low for X = 8192; with 0.6X + 300 bits the balls are tight. *Second part* (`psi_star/v252/check_v252_part2.py`, own Faddeev function: the integral of v16 §1 for |Re w| small, the residue sum of Lemma P343 and the inversion relation otherwise, the functional equation for Im w; the methods agree to 4·10⁻¹⁰; 6 checks, 70 seconds): v22 Theorem 14 is reproduced from the three integrals against the exact sum (X = 8 … 64, seven a, 3·10⁻⁹), each integral taken on the −45° line through its saddle as in Step 1; **Lemma P342 (2)** holds by quadrature to 5·10⁻⁹ (X = 8 … 64, a = 0.02, 0.07, 0.12; for larger a the −45° line of I((a+1)/b) would cross poles, and on L the integral is lost to cancellation). **Theorem 279 (2)** for X = 16 … 256 and a from 0.005 to 0.99: X|ρ₂| ≤ 0.21 for all a (modulus form), X|ρ₊| ≤ 1.23 on (0, 0.15], X|ρ₁| ≤ 3.1 on [0.15, 1) (largest at a = 0.15, X = 16, where T_dec is not yet small), and ρ₁ from I((a−1)/b) directly agrees with F − E_J − E_dec (a ≥ 0.3); for small a, |ρ₁|/T_dec ≈ 1, and at X(a) = 2⌊π ln 2/Vol(a)⌋ the values X|ρ₁| = 28.1, 58.8, 115.8 (a = 0.02, 0.01, 0.005) exceed 1.3/Vol(a) = 21.5, 43.0, 86.0, as claimed. **Step 2**: on the four −45° lines (X = 64, 256, 1024) log(|e^{Q/t}/Φ_b|/|e^{V_eff/t}|) − 0.08|s| ≤ 0.001 on the left half and ≤ 0.005 on the right half, and |β| ≤ 0.15|t| for |s| ≤ 0.2. A slip of my own there: my first quadrature of Φ_b overflowed (the factors e^{−iwσ} and 1/sinh separately), and the −45° line through w₀ is no good contour for I((a−1)/b) at small a (it passes the second saddle w₁ + 2πi obliquely, terms e^{67} cancel), so there ρ₁ is taken from F − E_J − E_dec.

Scripts and output: `psi_star/v252/proof_volume_uniform.py`, `psi_star/v252/run_log.txt`.

**Summary.** Closes the two open markers on the $z$-family volume rule (`docs/open-markers.md`, `docs/open-questions.md` "The volume rule" items (1)–(2), and `v27` §1–§2):

1. **Saddle geometry and exact even-$X$ shift identity (Lemma P342):**
   - For $0 < a < 1$ and the growing saddle $w_0(a) = r_0(a) + i\eta_0(a) = \operatorname{Log} W(a)$ ($W^2 + W = e^{-2\pi i a}$, $\operatorname{Im} W > 0$) and decaying saddle $w_1(a) = \operatorname{Log} W_1(a)$ ($W_1 = -1 - W = \overline{W(1 - a)}$): $r_0'(a) = -2\pi\operatorname{Im} W/|1 + 2W|^2 < 0$, $\eta_0'(a) < 0$, $\operatorname{Vol}'(a) = 2\pi r_0(a)$ (so $\operatorname{Vol}$ is strictly concave on $[0, 1]$ with $2\operatorname{Cl}_2(\pi/3)\min(a, 1 - a) \le \operatorname{Vol}(a) \le 2\pi\ln\phi\,\min(a, 1 - a)$), $\operatorname{Im} W \ge 0.59\,\operatorname{Vol}(a)$, $\operatorname{Re} V(w_0(a))$ increases strictly from $-19\pi^2/15$ to $-\pi^2/15$, and $\operatorname{dist}(w_0(a), C_2') \ge \ln\phi$.
   - Shifting the integration line $L$ of $I((a - 1)/b)$ upward by $+2\pi i$ crosses no pole of $1/\Phi_b$ and yields the exact even-$X$ shift identity
     $$I((a - 1)/b) - z^X I(a/b) = z^X I((a + 1)/b), \qquad F(z; e^{2\pi i/X}) = i P e^{-\pi i a}\bigl[ J(a/b) - z^X I((a + 1)/b) \bigr]$$
     for every even integer $X \ge 2$ and every $a \in (0, 1)$.
2. **Uniform left- and right-half-plane expansion of $\Lambda(w)$ across $\operatorname{Im} w = \pm\pi$ (Lemma P343):**
   - For real $x = 1/X$ ($X \ge 2$, $t = -2\pi i x$), shifting the $\sigma$-contour of Faddeev's integral $\Lambda(u)$ from $\mathbb{R} + i0$ to $\mathbb{R} + i(\lfloor X/2 \rfloor + \tfrac12)$ yields the full Bernoulli–polylogarithm expansion
     $$-\Lambda(u) = \sum_{j=0}^{K-1} \frac{B_{2j}(\tfrac12)}{(2j)!}\,t^{2j-1}\,\operatorname{Li}_{2-2j}(-e^u) + E_K(u; x), \qquad |E_K(u; x)| \le C_{K,\delta}\,|t|^{2K-1},$$
     uniformly for all $\operatorname{Re} u \le -\delta$ and $|\operatorname{Im} u| \le 3\pi$ (and symmetrically by inversion for $\operatorname{Re} w \ge \delta$, $|\operatorname{Im} w| \le 3\pi$), **with no restriction avoiding the strip edges $\operatorname{Im} w = \pm \pi$**.
3. **Uniform volume rule as $z \to 1$ (Theorem 279; closes open marker #1 on `Theorem 15′`):**
   - Rotating the contour to the straight $-45^\circ$ steepest-descent line $L_{45}(w_*)$ through $w_*$ eliminates both the horizontal/vertical curvature degeneracy as $a \to 0, 1$ and the strip-edge obstacle: on $L_{45}(w_*)$, $H''(s) = \operatorname{Re} V_{\mathrm{eff}}''(w)$ is strictly negative ($< -\frac32$ everywhere in $\operatorname{Re} w > 0$, $\le -0.456$ globally for $I((a - 1)/b)$ on $[0.85, 1)$ and $\le -0.71$ globally for $I(a/b)$ on $(0, 0.15]$), and $H'(s) > 0.87 + \sqrt{2}|r|$ on the left half for $I((a + 1)/b)$ on $(0, 0.15]$ and $I(a/b)$ on $[0.85, 1)$.
   - Together with `Lemma P342`, `Lemma P343`, and the compact middle interval $[0.15, 0.85]$, this proves the uniform volume rule of `v27` §1 with **absolute constants $C, C' > 0$ independent of $a \in (0, 1)$ and even $X \ge 2$**:
     $$\left|\frac{F(e^{2\pi i a}; e^{2\pi i/X})}{\Pi(a, X)} - 1\right| \le \frac{C}{X} + T_J + C'\,T_{\mathrm{dec}} \qquad (\text{and } \le \frac{C}{X} + T_J \text{ with no } T_{\mathrm{dec}} \text{ on } a \in (0, 0.15]).$$
   - It also resolves the exact behaviour of the individual state integrals: $|\rho_2| \le C/X$ (for $I(a/b)$) is uniform on all of $(0, 1)$, whereas for $I((a - 1)/b)$ alone, $|\rho_1| \le C/X$ is uniform on $[a_0, 1)$ for every $a_0 > 0$ but $\sup_{X \text{ even}} X|\rho_1(a, X)| = \Theta(1/\operatorname{Vol}(a)) \to \infty$ as $a \to 0^+$ because $I((a - 1)/b)$ carries the second saddle $w_1 + 2\pi i$ (equal to $+z^X I(a/b)$), which cancels identically in $F(z; e^{2\pi i/X})$.
4. **Explicit linear-in-volume sector lower bound for Theorem 13 (b) (Theorem 280; closes open marker #2 on `Theorem 13`):**
   - On the tilted contour $C' = C_1' \cup C_2' \cup C_3 \cup C_4 \cup C_5$ of `v22` §3 with $\tan\varphi_1 = \operatorname{Vol}(a)/(4\pi^2)$, elementary piece-by-piece estimates prove $D(w) := \operatorname{Im} V(w) - \operatorname{Im} V(w_0) \ge c_j(a)\min(d^2, d)$ with $c(a) \ge \frac{1}{36}\operatorname{Vol}(a)$ and $R(w) := \operatorname{Re} V(w) - \operatorname{Re} V(w_0) \le M_j\min(d^2, d)$ with $M_1 \le 11$, $M_2 \le 48$, $M_3, M_4, M_5 \le 29$ ($M_4 \le 2.4$ on $[1/2, 1)$ and $\le 9$ on $(0, 1/4]$), using the monotonicity of $\operatorname{Re} V$ on $C_3$ and $C_5$.
   - Hence `v22` Theorem 13 (b) holds uniformly for $0 \le \arg x \le \varepsilon(a)$ with the explicit lower bound
     $$\varepsilon(a) := \arctan\!\left(\frac{\operatorname{Vol}(a)}{1800}\right) \ge \frac{\operatorname{Vol}(a)}{1801} \qquad \forall\, a \in (0, 1).$$

---

## 1. Saddle geometry and the exact even-$X$ shift identity

Notation as in `v19`, `v22`, `v23`, and `v27`: $0 < a < 1$, $z = e^{2\pi i a}$, $\phi = \frac{1 + \sqrt{5}}{2}$, $\ln\phi \approx 0.481212$, $W = W(a)$ is the root of $W^2 + W = e^{-2\pi i a}$ with $\operatorname{Im} W > 0$, $w_0(a) = r_0(a) + i\eta_0(a) = \operatorname{Log} W(a)$ ($0 < \eta_0 < \pi$), and $W_1(a) = -1 - W(a)$ is the root with $\operatorname{Im} W_1 < 0$, $w_1(a) = r_1(a) + i\eta_1(a) = \operatorname{Log} W_1(a)$ ($-\pi < \eta_1 < 0$). For real $x = 1/X$ ($X \ge 2$), $b = X^{-1/2}$, $t = -2\pi i x$, $w = 2\pi b y = i t s$, and for $\alpha \in \mathbb{R}$,
$$Q_\alpha(w) := -\frac{w^2}{2} - 2\pi i \alpha w, \qquad V_\alpha(w) := Q_\alpha(w) + \operatorname{Li}_2(-e^w), \qquad I(\alpha/b) = \frac{1}{2\pi b}\int_L \frac{e^{Q_\alpha(w)/t}}{\Phi_b(w/(2\pi b))}\,dw,$$
where $L = e^{-i\delta}\mathbb{R}$ ($\delta = 10^\circ$). We abbreviate $V(w) := V_{a-1}(w)$, $\eta^* := 2\pi(1 - a) \in (0, 2\pi)$, and $\operatorname{Vol}(a) := -\operatorname{Im} V(w_0(a)) > 0$.

**Lemma P342 (proved).**
1. *(Saddle properties.)* For every $a \in (0, 1)$:
   - (a) $W(1 - a) = -1 - \overline{W(a)} = \overline{W_1(a)}$, so $r_0(1 - a) = -r_0(a)$, $w_1(a) = \overline{w_0(1 - a)}$, $r_1(a) = -r_0(a)$, $\eta_1(a) = -\eta_0(1 - a)$, and $\operatorname{Vol}(1 - a) = \operatorname{Vol}(a)$.
   - (b) $\sqrt{3} \le |1 + 2W(a)| \le \sqrt{5}$, and
     $$r_0'(a) = -\frac{2\pi\operatorname{Im} W}{|1 + 2W|^2} < 0, \qquad \eta_0'(a) = -2\pi\,\frac{\tfrac32|W|^{-2} + \tfrac12|W|^2 - \tfrac12}{|1 + 2W|^2} < 0.$$
     In particular $r_0$ decreases strictly from $+\ln\phi$ to $-\ln\phi$ (with $r_0(\tfrac12) = 0$) and $\eta_0$ decreases strictly from $\pi$ to $0$ (with $\eta_0(\tfrac12) = 2\pi/3$).
   - (c) $\frac{d}{da} V(w_0(a)) = 2\pi\eta_0(a) - 2\pi i r_0(a)$, so $\operatorname{Vol}'(a) = 2\pi r_0(a)$ and $\operatorname{Vol}''(a) = 2\pi r_0'(a) < 0$. Hence $\operatorname{Vol}$ is strictly concave on $[0, 1]$ and satisfies
     $$2\operatorname{Cl}_2(\pi/3)\,\min(a, 1 - a) \le \operatorname{Vol}(a) \le 2\pi\ln\phi\,\min(a, 1 - a),$$
     while $\operatorname{Re} V(w_0(a))$ increases strictly from $-\frac{19\pi^2}{15}$ (at $a \to 0^+$) to $-\frac{\pi^2}{15}$ (at $a \to 1^-$), with $\operatorname{Re} V(w_0(\tfrac12)) = -\frac{5\pi^2}{12}$ and $\operatorname{Re} V(w_0(\tfrac14)) \ge -\frac{14\pi^2}{15}$.
   - (d) $\operatorname{Im} W(a) \ge 0.59\,\operatorname{Vol}(a)$ for all $a \in (0, 1)$, and $\operatorname{dist}\!\bigl(w_0(a), \{\operatorname{Re} w \le 0,\, \operatorname{Im} w \ge \pi\}\bigr) \ge \ln\phi$.
2. *(Exact even-$X$ shift identity.)* For every even integer $X \ge 2$ and every $a \in (0, 1)$,
   $$I((a - 1)/b) - z^X I(a/b) = z^X I((a + 1)/b),$$
   and hence by `v22` Theorem 14 (and `v25` Theorem 18 (c) for $X = 2$),
   $$F(z; e^{2\pi i/X}) = i P e^{-\pi i a}\bigl[ J(a/b) - z^X I((a + 1)/b) \bigr].$$

*Proof.*
**(1a)** If $W^2 + W = e^{-2\pi i a}$ with $\operatorname{Im} W > 0$, then $(-1 - \overline{W})^2 + (-1 - \overline{W}) = \overline{W}^2 + \overline{W} = e^{2\pi i a} = e^{-2\pi i(1 - a)}$ and $\operatorname{Im}(-1 - \overline{W}) = \operatorname{Im} W > 0$, so $W(1 - a) = -1 - \overline{W(a)} = \overline{W_1(a)}$. Since $|W||1 + W| = 1$, $|W(1 - a)| = |1 + W(a)| = |W(a)|^{-1}$, giving $r_0(1 - a) = -r_0(a)$. Finally $\operatorname{Vol}(1 - a) = |D(-W(1 - a))| = |D(1 + \overline{W(a)})| = |-D(-\overline{W(a)})| = |D(-W(a))| = \operatorname{Vol}(a)$.

**(1b)** $(1 + 2W)^2 = 1 + 4e^{-2\pi i a}$ has modulus $\sqrt{17 + 8\cos(2\pi a)} \in [3, 5]$, so $\sqrt{3} \le |1 + 2W| \le \sqrt{5}$. Differentiating $W^2 + W = e^{-2\pi i a}$ gives $W'/W = -2\pi i(1 + W)/(1 + 2W)$. Multiplying numerator and denominator by $1 + 2\overline{W}$ yields
$$r_0'(a) = \operatorname{Re}\frac{W'}{W} = 2\pi\operatorname{Im}\frac{(1 + W)(1 + 2\overline{W})}{|1 + 2W|^2} = -\frac{2\pi\operatorname{Im} W}{|1 + 2W|^2} < 0,$$
$$\eta_0'(a) = \operatorname{Im}\frac{W'}{W} = -2\pi\frac{1 + 3\operatorname{Re} W + 2|W|^2}{|1 + 2W|^2}.$$
Using $1 + 2\operatorname{Re} W + |W|^2 = |1 + W|^2 = |W|^{-2}$, the numerator equals $\frac32|W|^{-2} + \frac12|W|^2 - \frac12 \ge \sqrt{3} - \frac12 > 0$ by AM–GM, so $\eta_0'(a) < 0$. As $a \to 0^+$, $W^2 + W = 1 - 2\pi i a + O(a^2)$ with $\operatorname{Im} W > 0$ selects $W = -\phi + \frac{2\pi i a}{\sqrt{5}} + O(a^2)$, so $w_0(0^+) = \ln\phi + i\pi$; by (1a), $w_0(1^-) = -\ln\phi + 0i$.

**(1c)** Since $V'(w_0(a)) = 0$, $\frac{d}{da} V(w_0(a)) = \frac{\partial V}{\partial a}(w_0) = -2\pi i w_0(a) = 2\pi\eta_0(a) - 2\pi i r_0(a)$. Taking imaginary parts gives $\operatorname{Vol}'(a) = 2\pi r_0(a)$ and $\operatorname{Vol}''(a) = 2\pi r_0'(a) < 0$. Concavity on $[0, 1]$ with $\operatorname{Vol}(0) = \operatorname{Vol}(1) = 0$, $\operatorname{Vol}(\tfrac12) = \operatorname{Cl}_2(\pi/3)$, and $\operatorname{Vol}'(0^+) = 2\pi\ln\phi$ immediately gives the two-sided bound. Taking real parts gives $\frac{d}{da}\operatorname{Re} V(w_0(a)) = 2\pi\eta_0(a) > 0$. At $a \to 0^+$, using $\operatorname{Re}\operatorname{Li}_2(\phi) = \frac{\pi^2}{3} - \frac12\ln^2\phi - \operatorname{Li}_2(\phi^{-1})$ and Euler's identity $\operatorname{Li}_2(\phi^{-1}) = \frac{\pi^2}{10} - \ln^2\phi$, we get
$$\operatorname{Re} V(w_0(0^+)) = -\frac12\ln^2\phi - \frac{3\pi^2}{2} + \left(\frac{7\pi^2}{30} + \frac12\ln^2\phi\right) = -\frac{19\pi^2}{15}.$$
At $a \to 1^-$, Landen's identity $\operatorname{Li}_2(-\phi^{-1}) = -\frac{\pi^2}{15} + \frac12\ln^2\phi$ gives $\operatorname{Re} V(w_0(1^-)) = -\frac12\ln^2\phi + \operatorname{Li}_2(-\phi^{-1}) = -\frac{\pi^2}{15}$. Since $\eta_0(t) > \eta_0(\tfrac12) = \frac{2\pi}{3}$ on $(0, \tfrac14)$, $\operatorname{Re} V(w_0(\tfrac14)) \ge -\frac{19\pi^2}{15} + 2\pi \cdot \frac14 \cdot \frac{2\pi}{3} = -\frac{14\pi^2}{15}$.

**(1d)** Taking imaginary parts of $W^2 + W = e^{-2\pi i a}$ gives $(1 + 2\operatorname{Re} W)\operatorname{Im} W = -\sin(2\pi a)$. For $a \in (0, \tfrac14] \cup [\tfrac34, 1)$, $|\sin(2\pi a)| \ge 4\min(a, 1 - a)$ and $|1 + 2\operatorname{Re} W| \le |1 + 2W| \le \sqrt{5}$, so $\operatorname{Im} W \ge \frac{4}{\sqrt{5}}\min(a, 1 - a) \ge \frac{2}{\pi\sqrt{5}\ln\phi}\operatorname{Vol}(a) > 0.591\,\operatorname{Vol}(a)$. For $a \in [\tfrac14, \tfrac34]$, put $u = -\cos(2\pi a) \in [0, 1]$; from $(W + \tfrac12)^2 = \frac14 + e^{-2\pi i a}$ we have $2(\operatorname{Im} W)^2 = \sqrt{\frac{17}{16} - \frac{u}{2}} - \frac14 + u =: f(u)$. Since $f'(u) = 1 - \frac{1}{4\sqrt{17/16 - u/2}} \ge 1 - \frac13 > 0$, $2(\operatorname{Im} W)^2 \ge f(0) = \frac{\sqrt{17} - 1}{4} > 0.78$, so $\operatorname{Im} W > 0.624 > 0.614\,\operatorname{Cl}_2(\pi/3) \ge 0.59\,\operatorname{Vol}(a)$. For the distance to $Q := \{\operatorname{Re} w \le 0,\, \operatorname{Im} w \ge \pi\}$: if $a \ge \tfrac12$ then $\eta_0 \le \frac{2\pi}{3}$, so $\operatorname{dist}(w_0, Q) \ge \pi/3 > \ln\phi$; if $a \le \tfrac12$ then $r_0 \ge 0$ and $\eta_0 < \pi$, so $\operatorname{dist}(w_0, Q) = |w_0 - i\pi|$. Since $|1 + W| = |W|^{-1} \ge \phi^{-1}$ and $|e^{w_0 - i\pi} - 1| = |-W - 1| = |1 + W|$, we have $e^{|w_0 - i\pi|} - 1 \ge |e^{w_0 - i\pi} - 1| \ge \phi^{-1}$, hence $|w_0 - i\pi| \ge \ln(1 + \phi^{-1}) = \ln\phi$.

**(2)** For every $\alpha \in \mathbb{R}$, on $L = e^{-i\delta}\mathbb{R}$ ($\delta = 10^\circ$) the Gaussian exponent is $\operatorname{Re}(-w^2/(2t)) = -\frac{r^2}{2|t|}\sin 20^\circ$ as $r \to -\infty$ and (by inversion) $\operatorname{Re}(-w^2/t) = -\frac{r^2}{|t|}\sin 20^\circ$ as $r \to +\infty$, while the linear term $e^{-2\pi i\alpha w/t}$ and $1/\Phi_b$ (`v16` Lemmas D, F) grow at most like $e^{O(|r|/|t|)}$; hence $I(\alpha/b)$ converges absolutely. By `v16` §1 and `v19` §4, at real $x = 1/X$ the zeros of $\Phi_b$ (poles of $1/\Phi_b$) lie at $w = -i\pi(2l + 1 + (2k + 1)/X)$ ($k, l \ge 0$), all on the negative imaginary axis below $-i\pi$. Thus $1/\Phi_b(w/(2\pi b))$ is holomorphic in the strip between $L$ and $L + 2\pi i$, and on the vertical end-caps $w = \pm R e^{-i\delta} + i\eta$ ($\eta \in [0, 2\pi]$) the same Gaussian factor $e^{-c R^2/|t|}$ sends the contribution to $0$ as $R \to \infty$. Therefore
$$I((a - 1)/b) = \frac{1}{2\pi b}\int_L \frac{e^{Q_{a-1}(w + 2\pi i)/t}}{\Phi_b(w/(2\pi b) + i/b)}\,dw.$$
Algebraically, $Q_{a-1}(w + 2\pi i) = -\frac{w^2}{2} - 2\pi i a w + 2\pi^2(2a - 1) = Q_a(w) + 2\pi^2(2a - 1)$. Since $t = -2\pi i/X$ and $X$ is even, $e^{2\pi^2(2a - 1)/t} = e^{2\pi i a X - i\pi X} = +z^X$ and $p = e^{-i\pi X} = +1$. By the functional equation (`v16` §1), $1/\Phi_b(y + i/b) = (1 + p^{-1} e^{w/x})/\Phi_b(y) = (1 + e^{w/x})/\Phi_b(y)$. Since $e^{w/x} = e^{-2\pi i w/t}$ shifts $Q_a(w)$ to $Q_{a+1}(w)$,
$$\frac{e^{Q_{a-1}(w + 2\pi i)/t}}{\Phi_b(y + i/b)} - z^X \frac{e^{Q_a(w)/t}}{\Phi_b(y)} = z^X e^{w/x}\frac{e^{Q_a(w)/t}}{\Phi_b(y)} = z^X \frac{e^{Q_{a+1}(w)/t}}{\Phi_b(y)}.$$
Integrating over $L$ gives $I((a - 1)/b) - z^X I(a/b) = z^X I((a + 1)/b)$. $\square$

---

## 2. Uniform left- and right-half-plane expansion of $\Lambda(w)$ across $\operatorname{Im} w = \pm \pi$

`v16` Lemma S expands $-\Lambda(w)$ along the real $\sigma$-axis and therefore requires $|\operatorname{Im} w| \le \pi - \varepsilon_1$. When $\operatorname{Re} w$ is bounded away from $0$, shifting the $\sigma$-contour into the upper half-plane removes the strip-edge restriction completely.

**Lemma P343 (proved).** Let $\delta > 0$ and $K \ge 1$. There exists a constant $C_{K,\delta} > 0$, depending only on $K$ and $\delta$, such that for every real $x = 1/X$ ($X \ge 2$, $t = -2\pi i x$):
1. For every $u \in \mathbb{C}$ with $\operatorname{Re} u \le -\delta$ and $|\operatorname{Im} u| \le 3\pi$,
   $$-\Lambda(u) = \sum_{j=0}^{K-1} \frac{B_{2j}(\tfrac12)}{(2j)!}\,t^{2j-1}\,\operatorname{Li}_{2-2j}(-e^u) + E_K(u; x), \qquad |E_K(u; x)| \le C_{K,\delta}\,|t|^{2K-1},$$
   where $\operatorname{Li}_{2-2j}(-e^u) = \sum_{n=1}^\infty (-e^u)^n / n^{2-2j}$ is holomorphic and $2\pi i$-periodic on $\operatorname{Re} u < 0$.
2. For every $w \in \mathbb{C}$ with $\operatorname{Re} w \ge \delta$ and $|\operatorname{Im} w| \le 3\pi$,
   $$-\Lambda(w) = \frac{t}{24} - \frac{\pi^2}{6t} - \frac{w^2}{2t} - \sum_{j=0}^{K-1} \frac{B_{2j}(\tfrac12)}{(2j)!}\,t^{2j-1}\,\operatorname{Li}_{2-2j}(-e^{-w}) - E_K(-w; x).$$

*Proof.*
**(1)** First assume $|\operatorname{Im} u| \le \pi$ and $\operatorname{Re} u \le -\delta$. By `v16` §1, since $|\operatorname{Im} u| \le \pi < \pi(1 + x)$,
$$\Lambda(u) = \int_{\mathbb{R} + i0} \frac{e^{-iu\sigma}}{4\sigma\sinh(\pi\sigma)\sinh(\pi x\sigma)}\,d\sigma.$$
Set $M := \lfloor X/2 \rfloor \ge 1$. Then $M + \tfrac12 \le \frac{X + 1}{2} < X$ for all $X \ge 2$, so in the horizontal strip $0 < \operatorname{Im}\sigma < M + \tfrac12$ the factor $1/\sinh(\pi x\sigma)$ has no poles (its first upper pole is at $\sigma = i X$) and $1/\sinh(\pi\sigma)$ has simple poles only at $\sigma = i n$ ($1 \le n \le M$). On vertical segments $\sigma = \pm R + i\eta$ ($\eta \in [0, M + \tfrac12]$), $|e^{-iu\sigma}| \le e^{\pi R}$ while $|\sinh(\pi\sigma)\sinh(\pi x\sigma)| \ge c\,e^{\pi(1 + x)R}$, so the end-caps vanish as $R \to \infty$. Shifting the contour upward to $\mathbb{R} + i(M + \tfrac12)$ encloses $\sigma = i, \dots, iM$ counterclockwise:
$$\Lambda(u) = 2\pi i \sum_{n=1}^{M} \operatorname{Res}_{\sigma = i n} \frac{e^{-iu\sigma}}{4\sigma\sinh(\pi\sigma)\sinh(\pi x\sigma)} + \int_{\mathbb{R} + i(M + 1/2)} \frac{e^{-iu\sigma}}{4\sigma\sinh(\pi\sigma)\sinh(\pi x\sigma)}\,d\sigma.$$

*Shifted integral.* Write $\sigma = \tau + i(M + \tfrac12)$. We have $|e^{-iu\sigma}| = e^{\tau\operatorname{Im} u + (M + 1/2)\operatorname{Re} u} \le e^{\pi|\tau|} e^{-\delta(M + 1/2)}$, $|\sinh(\pi\sigma)| = \cosh(\pi\tau) \ge \frac12 e^{\pi|\tau|}$, and $|\sigma| \ge M + \tfrac12 \ge \tfrac32$. For $\sinh(\pi x\sigma)$, observe that $\pi x(M + \tfrac12) \in [\frac{\pi}{2}, \frac{3\pi}{4}]$ for all $X \ge 2$ (for even $X = 2m$, $\frac{\pi}{2} + \frac{\pi}{4m} \le \frac{3\pi}{4}$; for odd $X = 2m + 1$, $\frac{\pi}{2}$), so $\sin(\pi x(M + \tfrac12)) \ge 1/\sqrt{2}$ and hence $|\sinh(\pi x\sigma)| = \sqrt{\sinh^2(\pi x\tau) + \sin^2(\pi x(M + \tfrac12))} \ge 1/\sqrt{2}$ for $|\tau| \le X$ and $\ge \sinh(\pi x|\tau|) \ge \frac13 e^{\pi x|\tau|}$ for $|\tau| \ge X$. Thus
$$\left|\int_{\mathbb{R} + i(M + 1/2)}\right| \le \frac{e^{-\delta(M + 1/2)}}{2}\left(\int_{-X}^{X} \frac{\sqrt{2}\,d\tau}{3/2} + 2\int_X^\infty \frac{3 e^{-\pi x\tau}\,d\tau}{3/2}\right) \le 3 X\,e^{-\delta X/2} = O_{K,\delta}(|t|^{2K-1}).$$

*Residue sum.* At $\sigma = i n$, $\sinh(\pi\sigma) \sim \pi(-1)^n(\sigma - i n)$ and $\sinh(i\pi n x) = i\sin(\pi n x)$, so
$$-2\pi i\operatorname{Res}_{\sigma = i n} = -\frac{i(-1)^{n-1} e^{nu}}{2 n \sin(\pi n x)} = \frac{(-e^u)^n}{n^2 t}\,\frac{\pi n x}{\sin(\pi n x)}.$$
Since $\theta/\sin\theta = (i\theta)/\sinh(i\theta) = \sum_{j=0}^\infty \frac{B_{2j}(1/2)}{(2j)!}(2i\theta)^{2j}$ is holomorphic on $|\theta| < \pi$, there exists $A_K > 0$ depending only on $K$ such that on the compact interval $(0, \pi/2]$ (which contains $\theta = \pi n x$ for every $1 \le n \le M = \lfloor X/2 \rfloor$),
$$\frac{\theta}{\sin\theta} = \sum_{j=0}^{K-1} \frac{B_{2j}(\tfrac12)}{(2j)!}(2i\theta)^{2j} + R_K(\theta), \qquad |R_K(\theta)| \le A_K\,\theta^{2K}.$$
Substituting $\theta = \pi n x$ (so $2i\theta = -n t$, $(2i\theta)^{2j} = n^{2j} t^{2j}$) gives
$$-2\pi i\sum_{n=1}^{M} \operatorname{Res}_{\sigma = i n} = \sum_{j=0}^{K-1} \frac{B_{2j}(\tfrac12)}{(2j)!}\,t^{2j-1}\sum_{n=1}^{M} \frac{(-e^u)^n}{n^{2-2j}} + \frac{1}{t}\sum_{n=1}^{M} \frac{(-e^u)^n}{n^2}\,R_K(\pi n x).$$
For each $0 \le j \le K - 1$, the tail $\sum_{n > M} |(-e^u)^n| n^{2j-2} \le \sum_{n > M} n^{2j-2} e^{-\delta n} = O_{K,\delta}(e^{-\delta X/4}) = O_{K,\delta}(|t|^{2K})$. The remainder sum is bounded by
$$\frac{A_K}{|t|}\sum_{n=1}^{M} \frac{e^{-\delta n}}{n^2}\left(\frac{n|t|}{2}\right)^{2K} \le \frac{A_K}{2^{2K}}\left(\sum_{n=1}^{\infty} n^{2K-2} e^{-\delta n}\right)|t|^{2K-1} = O_{K,\delta}(|t|^{2K-1}).$$
This proves (1) for $|\operatorname{Im} u| \le \pi$.

Finally, for $\pi < |\operatorname{Im} u| \le 3\pi$ with $\operatorname{Re} u \le -\delta$, apply the functional equation (`v16` §1) once: $\Lambda(u) = \Lambda(u \mp 2\pi i) \mp \log(1 + p^{\pm 1} e^{u/x})$, where $|\operatorname{Im}(u \mp 2\pi i)| \le \pi$ and $|p^{\pm 1} e^{u/x}| = e^{\operatorname{Re}(u) X} \le e^{-\delta X} \le e^{-2\delta} < 1$ for all $X \ge 2$. Hence $|\log(1 + p^{\pm 1} e^{u/x})| \le \frac{e^{-\delta X}}{1 - e^{-2\delta}} = O_{K,\delta}(|t|^{2K-1})$, while $\operatorname{Li}_{2-2j}(-e^{u \mp 2\pi i}) = \operatorname{Li}_{2-2j}(-e^u)$ is $2\pi i$-periodic.

**(2)** Immediate from (1) at $u = -w$ and the inversion relation $-\Lambda(w) = \Lambda(-w) + \frac{t}{24} - \frac{\pi^2}{6t} - \frac{w^2}{2t}$ (`v16` §1). $\square$

---

## 3. Uniform volume rule as $z \to 1$ (closes open marker #1 on `Theorem 15′`)

Recall `v27` Theorem 15′: for even $X \ge 2$, $0 < a < 1$, $z = e^{2\pi i a}$, $\kappa = X\operatorname{Vol}(a)/(2\pi)$, and $\Pi = (1 + W)W^{1/2}(\pi/(t(1 + 2W)))^{1/2} e^{(V(w_0) + \pi^2/12)/t}$,
$$F(z; e^{2\pi i/X}) = \Pi\cdot(1 + \rho_1) + E_J + E_{\mathrm{dec}},$$
where $\Pi\cdot(1 + \rho_1) = -i P e^{-\pi i a} I((a - 1)/b)$, $|E_J|/|\Pi| \le T_J := e^{-\kappa}|(1 + 2W)/(1 + W)|^{1/2}/(2 X^{1/2}\sin\pi a)$, and $|E_{\mathrm{dec}}|/|\Pi| = T_{\mathrm{dec}}\cdot|1 + \rho_2|$ with $T_{\mathrm{dec}} := |W| e^{-2\kappa}$.

**Theorem 279 (proved, given `v22` Theorem 14, `v23` Lemma J, `v25` Theorem 18 (c), `v16` Lemma F, and `v19` Lemma B).**
1. *(Uniform volume rule.)* There exist absolute constants $C, C' > 0$, independent of $a \in (0, 1)$ and even $X \ge 2$, such that
   $$\left|\frac{F(e^{2\pi i a}; e^{2\pi i/X})}{\Pi(a, X)} - 1\right| \le \frac{C}{X} + T_J + C'\,T_{\mathrm{dec}} \qquad \forall\, a \in (0, 1),\ \forall\,\text{even } X \ge 2,$$
   and moreover on $a \in (0, 0.15]$ the $T_{\mathrm{dec}}$ term drops out completely:
   $$\left|\frac{F(e^{2\pi i a}; e^{2\pi i/X})}{\Pi(a, X)} - 1\right| \le \frac{C}{X} + T_J \qquad \forall\, a \in (0, 0.15],\ \forall\,\text{even } X \ge 2.$$
2. *(Uniformity and divergence of the individual state integrals.)* With absolute $C_0 > 0$:
   - $|\rho_2(a, X)| \le C_0/X$ holds **uniformly** for all $a \in (0, 1)$ and all even $X \ge 2$;
   - $|\rho_1(a, X)| \le C_0/X$ holds **uniformly** on $a \in [0.15, 1)$ (in fact on $[a_0, 1)$ for every $a_0 > 0$), while on $(0, 0.15]$ it satisfies $|\rho_1(a, X)| \le C_0/X + (1 + C_0/X) T_{\mathrm{dec}}$ and genuinely fails to be $O(1/X)$ uniformly as $a \to 0^+$: $\sup_{X \text{ even}} X|\rho_1(a, X)| = \Theta(1/\operatorname{Vol}(a)) \to \infty$ as $a \to 0^+$.
3. *(Exact leading $O(1/X)$ constant.)* By `v248` Corollary 112, for every $a \in (0, 1)$,
   $$K(a) := \lim_{X \to \infty} X\left(\frac{F(e^{2\pi i a}; e^{2\pi i/X})}{\Pi(a, X)} - 1\right) = -\frac{\pi i(W + 1)(20W^2 + 9W + 2)}{6(2W + 1)^3}$$
   extends continuously to $[0, 1]$ with $K(0^+) = K(1^-) = -\frac{11\pi i}{30} \approx -1.1519 i$ and $|K(a)| \le 1.633$ (maximum $1.6327$ at $a \approx 0.441$; $|K(\tfrac12)| = 1.5837$).

*Proof.*
First note that for any fixed finite threshold $X_0$, all even $2 \le X < X_0$ are trivial: $|F(z; e^{2\pi i/X})| \le \sum_{n < X/2} 2^n < 2^{X_0/2}$ and $|\Pi(a, X)| = (X/2)^{1/2}|(1 + W)/(1 + 2W)|^{1/2} e^\kappa \ge (\phi^{-1}/\sqrt{5})^{1/2} > 0.52$ uniformly on $(0, 1)$, so $|F/\Pi - 1| \le C(X_0)/X$ for all $2 \le X < X_0$ and all $a \in (0, 1)$. Likewise $|I(\alpha/b)|$ is continuous and bounded on compact sets of $(a, X)$ for $2 \le X < X_0$. It therefore suffices to prove the uniform $O(1/X)$ bounds for all even $X \ge X_0$ (with $X_0$ independent of $a$) separately on the three intervals $(0, 0.15]$, $[0.15, 0.85]$, and $[0.85, 1)$.

**Step 1: Analytic steepest-descent geometry on the $-45^\circ$ line $L_{45}(w_*)$.**
For a point $w_* = r_* + i\eta_*$ and $\alpha \in \mathbb{R}$, let $L_{45}(w_*) := \{w(s) = w_* + s d : s \in \mathbb{R}\}$ with $d = e^{-i\pi/4} = (1 - i)/\sqrt{2}$. Along $L_{45}(w_*)$, $\operatorname{Re} w + \operatorname{Im} w = r_* + \eta_* =: \eta_c$ is constant, and $L_{45}(w_*)$ crosses the imaginary axis $\operatorname{Re} w = 0$ at $s_c = -\sqrt{2}\,r_*$ with imaginary part $\eta_c$. Define the effective potential
$$V_{\mathrm{eff}}(w; \alpha) := \begin{cases} V_L(w; \alpha) := -\frac{w^2}{2} - 2\pi i\alpha w + \operatorname{Li}_2(-e^w), & \operatorname{Re} w \le 0, \\ V_R(w; \alpha) := -w^2 - 2\pi i\alpha w - \operatorname{Li}_2(-e^{-w}) - \frac{\pi^2}{6}, & \operatorname{Re} w > 0, \end{cases}$$
where $\operatorname{Li}_2(-e^{\pm w})$ is $2\pi i$-periodic in its respective half-plane. By the dilogarithm inversion identity $\operatorname{Li}_2(-e^w) + \operatorname{Li}_2(-e^{-w}) = -\frac{\pi^2}{6} - \frac{w^2}{2}$ in $|\operatorname{Im} w| \le \pi$, $V_{\mathrm{eff}}$ is continuous (indeed analytic) across $\operatorname{Re} w = 0$ whenever $|\eta_c| < \pi$. Set $H(s) := -\operatorname{Im} V_{\mathrm{eff}}(w(s); \alpha)$. Since $d^2 = -i$, we have the exact second-derivative identity
$$H''(s) = -\operatorname{Im}\bigl(-i\,V_{\mathrm{eff}}''(w(s))\bigr) = \operatorname{Re} V_{\mathrm{eff}}''(w(s)) = \begin{cases} -\frac{3}{2} + \frac{1 - e^{2\operatorname{Re} w}}{2|1 + e^w|^2}, & \operatorname{Re} w < 0, \\[4pt] -\frac{3}{2} - \frac{1 - e^{-2\operatorname{Re} w}}{2|1 + e^{-w}|^2}, & \operatorname{Re} w > 0. \end{cases}$$
In particular, **$H''(s) < -\frac{3}{2}$ at every point of $L_{45}(w_*)$ in the right half-plane $\operatorname{Re} w > 0$**. In the left half-plane $\operatorname{Re} w < 0$, writing $u = e^w$:
- if $\operatorname{Re} u > 0$ (i.e. $\cos(\operatorname{Im} w) > 0$), then $1 + 3\operatorname{Re} u + 2|u|^2 > 1 + 2\operatorname{Re} u + |u|^2$, so $H''(s) = -\operatorname{Re}\frac{1 + 2u}{1 + u} < -1$;
- if $|u| \le \rho < 1$, then $H''(s) = -1 - \operatorname{Re}\frac{u}{1 + u} \le -1 + \frac{\rho}{1 - \rho}$;
- and the first derivative in $\operatorname{Re} w \le 0$ satisfies, using $\eta = \eta_c - r$,
  $$\sqrt{2}\,H'(s) = \operatorname{Re} V_L'(w) - \operatorname{Im} V_L'(w) = -2r + (\eta_c + 2\pi\alpha) - \bigl(\ln|1 + e^w| - \arg(1 + e^w)\bigr).$$
  The harmonic function $\operatorname{Re}\bigl((1 + i)\operatorname{Log}(1 + u)\bigr) = \ln|1 + u| - \arg(1 + u)$ on $|u| \le 1$ attains its boundary maximum at $u = e^{-i\pi/2}$, where $\ln(2\cos\frac{\pi}{4}) + \frac{\pi}{4} = \frac12\ln 2 + \frac{\pi}{4} < 1.1321$. Hence for all $\operatorname{Re} w \le 0$,
  $$\sqrt{2}\,H'(s) \ge 2|r| + \eta_c + 2\pi\alpha - 1.1321.$$

We now verify the uniform `(L1)` margin $H(s) - H(0) \le -c_0\min(s^2, |s|)$ and pole clearance $\eta_c > -\pi + 0.17$ for the four boundary-regime integrals:

- **Case A: $I((a + 1)/b)$ on $a \in (0, 0.15]$, $\alpha = a + 1$, $w_* = w_0(a) - 2\pi i$.**
  By Lemma P342 (1b), $r_* = r_0(a) \in [r_0(0.15), \ln\phi) = [0.4409, 0.4813)$ and $\eta_* = \eta_0(a) - 2\pi \in [-3.4048, -\pi)$, so $\eta_c = r_* + \eta_* \ge -2.9639 > -\pi + 0.177$ (uniformly above all poles of $1/\Phi_b$). Since $r_* > 0$, $s_c = -\sqrt{2} r_* < 0$: on $[s_c, \infty)$ we have $\operatorname{Re} w \ge 0$ and $H''(s) < -\frac32$, giving $H(s) - H(0) \le -\frac34 s^2$ on $[s_c, \infty)$ (with $H'(0) = 0$ because $V_R'(w_*) = -2(w_0 - 2\pi i) - 2\pi i(a + 1) - \operatorname{Log}(1 + e^{-w_0}) = V_{a-1}'(w_0) = 0$). On $(-\infty, s_c]$ ($\operatorname{Re} w \le 0$), $\eta_c + 2\pi(a + 1) \ge -2.9639 + 2\pi > 3.319$, so $\sqrt{2}\,H'(s) \ge 2|r| + 2.18 > 2.18$, i.e. $H'(s) > 1.54$. Hence $H(s) - H(0) \le -\frac34\min(s^2, |s|)$ on all of $\mathbb{R}$.

- **Case B: $I(a/b)$ on $a \in [0.85, 1)$, $\alpha = a$, $w_* = w_1(a) = \overline{w_0(1 - a)}$.**
  By Lemma P342 (1a)–(1b), $r_* = r_0(1 - a) \in [0.4409, \ln\phi)$ and $\eta_* = -\eta_0(1 - a) \in (-\pi, -2.878]$, so $\eta_c = r_* + \eta_* \ge -\pi + 0.4409 > -2.701$. On $[s_c, \infty)$ ($\operatorname{Re} w \ge 0$), $H''(s) < -\frac32$ with $V_R'(w_1) = V_a'(w_1) = 0$. On $(-\infty, s_c]$, $\eta_c + 2\pi a \ge -2.701 + 1.7\pi > 2.639$, so $\sqrt{2}\,H'(s) \ge 2|r| + 1.50$, i.e. $H'(s) > 1.06$. Hence, since $|s_c| = \sqrt{2}\,r_* \ge 0.62$ and $H(s_c) - H(0) \le -\frac34 s_c^2$, $H(s) - H(0) \le -\frac12\min(s^2, |s|)$ on all of $\mathbb{R}$ (the constant $\frac34$ of Case A is not reached by this argument here: at $|s| = 1$ it gives about $0.69$).

- **Case C: $I((a - 1)/b)$ on $a \in [0.85, 1)$, $\alpha = a - 1$, $w_* = w_0(a)$.**
  Here $r_* = r_0(a) \in (-\ln\phi, -0.4409]$ and $\eta_* = \eta_0(a) \in (0, 0.680]$, so $\eta_c \in (-0.482, 0.240) \subset (-\pi, \pi)$. On $s > s_c = \sqrt{2}|r_*|$ ($\operatorname{Re} w > 0$), $H''(s) < -\frac32$. On $0 \le s \le s_c$, $\operatorname{Im} w = \eta_* - s/\sqrt{2} \in [-0.482, 0.680] \subset (-\frac{\pi}{2}, \frac{\pi}{2})$, so $\cos(\operatorname{Im} w) > 0$ and $H''(s) < -1$. On $s < 0$, $\operatorname{Re} w = r_* - |s|/\sqrt{2} \le -0.4409 - |s|/\sqrt{2}$ and $\operatorname{Im} w = \eta_* + |s|/\sqrt{2}$: for $|s| \le 1.2$, $\operatorname{Im} w \le 0.680 + 0.85 = 1.53 < \frac{\pi}{2}$, giving $H''(s) < -1$; for $|s| \ge 1.2$, $\operatorname{Re} w \le -0.4409 - 0.848 = -1.289$, so $|e^w| \le e^{-1.289} < 0.276$ and $H''(s) \le -1 + \frac{0.276}{0.724} < -0.61$. Thus $H''(s) \le -0.61$ everywhere on $\mathbb{R}$, giving $H(s) - H(0) \le -0.30\,s^2$.

- **Case D: $I(a/b)$ on $a \in (0, 0.15]$, $\alpha = a$, $w_* = w_1(a) = \overline{w_0(1 - a)}$.**
  Here $r_* \in (-\ln\phi, -0.4409]$ and $\eta_* \in [-0.680, 0)$, so $\eta_c \in [-1.162, -0.481) \subset (-\pi, \pi)$. On $s > s_c$, $H''(s) < -\frac32$. On $0 \le s \le s_c$, $\operatorname{Im} w \in [-1.162, 0) \subset (-\frac{\pi}{2}, 0)$, so $H''(s) < -1$. On $s < 0$, for $|s| \le 1.5$ we have $\operatorname{Im} w \in [-0.680, 1.061] \subset (-\frac{\pi}{2}, \frac{\pi}{2})$ so $H''(s) < -1$; for $|s| \ge 1.5$, $\operatorname{Re} w \le -1.5$, so $|e^w| \le e^{-1.5} < 0.224$ and $H''(s) \le -1 + \frac{0.224}{0.776} < -0.71$. Thus $H''(s) \le -0.71$ everywhere on $\mathbb{R}$, giving $H(s) - H(0) \le -0.35\,s^2$.

**Step 2: Moving $L$ to $L_{45}(w_*)$, global `(L2)`, and uniform Laplace expansion.**
In all four cases A–D, both $L$ (crossing $\operatorname{Re} w = 0$ at $0$) and $L_{45}(w_*)$ (crossing at $\eta_c > -\pi + 0.17$) pass strictly above the pole ray $-i[\pi, \infty)$ of $1/\Phi_b$. In the two infinite wedges between $-10^\circ$ and $-45^\circ$, $\operatorname{Re}(-w^2/(2t)) \le -\frac{\rho^2}{2|t|}\sin 20^\circ$ on the left and $\operatorname{Re}(-w^2/t) \le -\frac{\rho^2}{|t|}\sin 20^\circ$ on the right, so the contour shifts from $L$ to $L_{45}(w_*)$ with zero poles crossed.

For `(L2)` on $L_{45}(w_*)$:
- On $\operatorname{Re} w \le 0$: at real $x$, $|p| = 1$ and $|e^{w/x}| = e^{\operatorname{Re}(w) X} \le 1$, so `v16` Lemma F and the functional equation (`v19` Lemma B (iii)) give $|e^{Q_\alpha(w)/t}/\Phi_b(y)| \le C_F \cdot 2^{1 + |\operatorname{Im} w|/(2\pi)} |e^{V_L(w; \alpha)/t}| \le C_1 e^{0.08|s|} |e^{V_{\mathrm{eff}}(w; \alpha)/t}|$.
- On $\operatorname{Re} w > 0$: since $\eta_c < 0.25 < \pi$ in all four cases, $\operatorname{Im} w = \eta_c - \operatorname{Re} w < \pi$ on the entire right half of $L_{45}(w_*)$. By inversion, $1/\Phi_b(y) = e^{t/24 - \pi^2/(6t) - w^2/(2t)}\Phi_b(-y)$, and with $N \ge 0$ minimal so that $|\operatorname{Im}(-w) - 2\pi N| \le \pi$, $\Phi_b(-y) = \Phi_b(-y - i N/b)/\prod_{j=0}^{N-1}(1 + p^{2j+1} e^{-w/x})$. When $N \ge 1$, $\operatorname{Im} w \le -(2N - 1)\pi$, so $\operatorname{Re} w = \eta_c - \operatorname{Im} w \ge (\eta_c + \pi) + 2\pi(N - 1) \ge 0.177 + 2\pi(N - 1)$. Hence for all $X \ge 2$, the product denominator is bounded below by $(1 - e^{-0.354})(1 - e^{-12})^{N - 1} \ge 0.29$, so `v16` Lemma F gives $|e^{Q_\alpha(w)/t}/\Phi_b(y)| \le 4 C_F |e^{V_R(w; \alpha)/t}|$ globally on $\operatorname{Re} w > 0$.
- In the local disc $|s| \le r_1 := 0.2$: since $|r_*| \ge 0.4409$ in all four cases, every point in $|w - w_*| \le 0.2$ satisfies $|\operatorname{Re} w| \ge 0.24 > 0.2 =: \delta$ (staying strictly in the same half-plane as $w_*$) and $|\operatorname{Im} w| < 3\pi$. By **Lemma P343** with $K = 2$ and $\delta = 0.2$ (noting that $|\operatorname{Li}_0(-e^{\pm w})| \le e^{-0.2}/(1 - e^{-0.2})$ is uniformly bounded and $e^{t/24} = 1 + O(|t|)$), we obtain uniformly in $a$ and $|s| \le 0.2$:
  $$\frac{e^{Q_\alpha(w)/t}}{\Phi_b(y)} = e^{V_{\mathrm{eff}}(w; \alpha)/t}\cdot\bigl(1 + \beta_a(s; t)\bigr), \qquad |\beta_a(s; t)| \le C_2\,|t|.$$
- Moreover, all derivatives $V_{\mathrm{eff}}^{(k)}(w; \alpha)$ ($2 \le k \le 4$) are uniformly bounded on $|w - w_*| \le 0.2$, and $|V_{\mathrm{eff}}''(w_*)| = |1 + 2W|/|1 + W| \in [\sqrt{3}/\phi, \sqrt{5}\phi]$ uniformly.

Splitting $\int_{\mathbb{R}} = \int_{|s| \le |t|^{1/3}} + \int_{|s| > |t|^{1/3}}$ for $|t| \le t_1 := \min(0.2^3, \frac{0.30}{2\cdot 0.08}) = 0.008$ (i.e. $X \ge X_0 := 786$) as in `v19` Lemma L (`v26` §2), every constant in the tail bound $O(e^{-c_0/(2|t|^{1/3})})$ and in the cubic/quartic Gaussian-moment expansion depends only on the $a$-independent constants $(c_0, r_1, \delta, C_1, C_2, B_3, B_4, b_2)$.

In **Case A** ($a \in (0, 0.15]$), check the saddle value and branch: by dilogarithm inversion at $w_0$ ($|\operatorname{Im} w_0| < \pi$),
$$V_R(w_0 - 2\pi i; a + 1) = -(w_0 - 2\pi i)^2 - 2\pi i(a + 1)(w_0 - 2\pi i) + \operatorname{Li}_2(-e^{w_0}) + \frac{w_0^2}{2} = V_{a-1}(w_0) - 4\pi^2 a,$$
so $z^X e^{V_R(w_0 - 2\pi i; a + 1)/t} = z^X e^{-2\pi i a X} e^{V_{a-1}(w_0)/t} = e^{V_{a-1}(w_0)/t}$, and $V_R''(w_0 - 2\pi i) = -\frac{2 + e^{-w_0}}{1 + e^{-w_0}} = -\frac{1 + 2W}{1 + W} = V_{a-1}''(w_0)$. Since $\arg(2\pi t/(-V''(w_0))) \in (-\pi, -\frac{\pi}{2})$, its half-angle lies in $(-\frac{\pi}{2}, -\frac{\pi}{4})$, whose difference from both $\arg(e^{-i\pi/4}) = -\frac{\pi}{4}$ and $\arg(-i) = -\frac{\pi}{2}$ lies in $(-\frac{\pi}{4}, \frac{\pi}{4})$. Thus the leading term of $-i P e^{-\pi i a} z^X I((a + 1)/b)$ is identically $\Pi(a, X)$, giving
$$-i P e^{-\pi i a} z^X I((a + 1)/b) = \Pi(a, X)\bigl(1 + \rho_+(a, X)\bigr), \qquad |\rho_+(a, X)| \le \frac{C_A}{X}$$
uniformly for all $a \in (0, 0.15]$ and all even $X \ge 2$. Together with Lemma P342 (2) and `v23` Lemma J (`v27` §3 for all even $X \ge 2$), this proves $|F/\Pi - 1| \le C_A/X + T_J$ on $(0, 0.15]$.

Similarly, **Cases B, C, D** yield uniform bounds $|\rho_2(a, X)| \le C_D/X$ on $(0, 0.15]$, $|\rho_1(a, X)| \le C_C/X$ on $[0.85, 1)$, and $|\rho_2(a, X)| \le C_B/X$ on $[0.85, 1)$ for all even $X \ge 2$.

**Step 3: Compact middle interval $a \in [0.15, 0.85]$.**
On $[0.15, 0.85]$, $\operatorname{Vol}(a) \ge \operatorname{Vol}(0.15) > 0.43$ and $\min(\eta_0, \pi - \eta_0) = \min(|\eta_1|, \pi - |\eta_1|) \ge \pi - \eta_0(0.15) > 0.263$. For $I((a - 1)/b)$ on the `v22` §2 contour $C$, Theorem 280 below gives the uniform `(L1)` margin $c(a) \ge \frac{1}{36}\operatorname{Vol}(0.15) > 0.012$, and `v19` Lemma B (i)–(ii) applies with $\varepsilon_1 = 0.13$ on $|w - w_0| \le 0.13$ (and global constant $C = 2 C_F$, no $e^{C|w|}$ factor). For $I(a/b)$ on the `v19` §4 horizontal line $\operatorname{Im} w = \eta_1(a)$, the curvature at $w_1$ is $\frac{|\operatorname{Im} W_1|}{|1 + W_1|^2} \ge \frac{0.59\operatorname{Vol}(0.15)}{\phi^2} > 0.097$ and the asymptotic slopes $|\arg(1 + W_1)|, |\arg(1 + W_1) - \arg W_1|$ are strictly positive and continuous on the compact interval $[0.15, 0.85]$, so `(L1)` and `v19` Lemma B (i)–(ii) ($\varepsilon_1 = 0.13$) hold uniformly. Uniform Laplace's method gives $|\rho_1(a, X)| \le C_M/X$ and $|\rho_2(a, X)| \le C_M'/X$ uniformly on $[0.15, 0.85]$.

Combining the three intervals proves (1) and the uniform parts of (2). For the divergence of $X|\rho_1(a, X)|$ as $a \to 0^+$: by Lemma P342 (2),
$$\Pi\cdot(1 + \rho_1) = -i P e^{-\pi i a} I((a - 1)/b) = -i P e^{-\pi i a} z^X I((a + 1)/b) - E_{\mathrm{dec}} = \Pi(1 + \rho_+) - E_{\mathrm{dec}},$$
so $|\rho_1(a, X)| \le C_A/X + (1 + C_D/X) T_{\mathrm{dec}}$ and $|\rho_1(a, X)| \ge (1 - C_D/X) T_{\mathrm{dec}} - C_A/X$. For small $a > 0$, choosing the even integer $X(a) := 2\lfloor \frac{\pi\ln 2}{\operatorname{Vol}(a)} \rfloor \sim \frac{2\pi\ln 2}{\operatorname{Vol}(a)}$ gives $\kappa = \ln 2 + O(\operatorname{Vol}(a))$, $T_{\mathrm{dec}} = |W| e^{-2\kappa} \to \phi/4 > 0.40$, hence $|\rho_1(a, X(a))| \ge 0.3$ and $X(a)|\rho_1(a, X(a))| \ge \frac{1.3}{\operatorname{Vol}(a)} \to \infty$ as $a \to 0^+$. Part (3) is `v248` Corollary 112 evaluated at $W(0^+) = -\phi$ and $W(1^-) = \phi^{-1}$ (where $2W + 1 = \mp\sqrt{5}$ and $s_1(-\phi) = s_1(\phi^{-1}) = \frac{11}{60}$). $\square$

---

## 4. Explicit linear-in-volume sector bound for Theorem 13 (b) (closes open marker #2 on `Theorem 13`)

Recall the tilted contour $C' = C_1' \cup C_2' \cup C_3 \cup C_4 \cup C_5$ of `v22` §3 for $I((a - 1)/b)$, with tilt $\varphi_1 \in (0, \pi/2)$ and $P = -\pi\tan\varphi_1 + 2\pi i$:
- $C_1'$: $w = r + 2\pi i$, $r \in (-\infty, -\pi\tan\varphi_1]$;
- $C_2'$: segment from $P$ to $i\pi$;
- $C_3$: $w = r + i\pi$, $r$ between $0$ and $r_0$;
- $C_4$: $w = r_0 + i\eta$, $\eta \in [0, \pi]$ (passing downward through $w_0 = r_0 + i\eta_0$);
- $C_5$: $w = r$, $r \in [r_0, \infty)$.

Set $D(w) := \operatorname{Im} V(w) - \operatorname{Im} V(w_0) = \operatorname{Im} V(w) + \operatorname{Vol}(a)$ and $R(w) := \operatorname{Re} V(w) - \operatorname{Re} V(w_0)$, so that $H_\tau(w) - H_\tau(w_0) = -D(w) + \tau R(w)$ with $\tau = \tan(\arg x)$.

**Theorem 280 (proved).** Let $0 < a < 1$, choose the tilt $\varphi_1 = \varphi_1(a) \in (0, \pi/2)$ by $\tan\varphi_1 := \frac{\operatorname{Vol}(a)}{4\pi^2}$, and write $d := |w - w_0(a)|$. Then on $C' = C_1' \cup C_2' \cup C_3 \cup C_4 \cup C_5$:
1. *(Linear-in-volume lower bound for $D$.)* For every $w \in C'$,
   $$D(w) \ge c_j(a)\,\min(d^2, d) \quad \text{on piece } j,$$
   with $c_1(a) = 0.147\,\operatorname{Vol}(a)$, $c_2(a) = 0.097\,\operatorname{Vol}(a)$, and $c_3(a) = c_4(a) = c_5(a) = \frac{1}{36}\operatorname{Vol}(a)$ (in particular $c(a) \ge \frac{1}{36}\operatorname{Vol}(a)$ globally on $C'$).
2. *(Uniform upper bound for $R$.)* For every $w \in C'$,
   $$R(w) \le M_j\,\min(d^2, d) \quad \text{on piece } j,$$
   with $M_1 = 11$, $M_2 = 48$, and $M_3 = M_4 = M_5 = 29$ (refined on $C_4$ to $M_4 = 2.4$ for $a \ge \tfrac12$ and $M_4 = 9$ for $a \le \tfrac14$).
3. *(Explicit sector of Theorem 13 (b).)* For every $0 < a < 1$, `v22` Theorem 13 (b) holds uniformly for $0 \le \arg x \le \varepsilon(a)$ with the explicit lower bound
   $$\varepsilon(a) := \arctan\!\left(\frac{\operatorname{Vol}(a)}{1800}\right) \ge \frac{\operatorname{Vol}(a)}{1801}.$$

*Proof.*
Throughout, note from Lemma P342 (1c)–(1d) that $\operatorname{Im} W \ge 0.59\,\operatorname{Vol}(a)$ and $2\pi\min(a, 1 - a) \ge \frac{\operatorname{Vol}(a)}{\ln\phi} > 2.078\,\operatorname{Vol}(a) > 2\,\operatorname{Vol}(a)$, while $\tan\varphi_1 = \frac{\operatorname{Vol}(a)}{4\pi^2} \le \frac{\operatorname{Cl}_2(\pi/3)}{4\pi^2} < 0.0258$ so $\pi\tan\varphi_1 < 0.082$.

**Part (1): Piece-by-piece lower bounds for $D(w)$.**

- *$C_4$ ($w = r_0 + i\eta$, $\eta \in [0, \pi]$):* Set $g(\eta) := D(r_0 + i\eta)$. Then $g(\eta_0) = g'(\eta_0) = 0$ and
  $$g''(t) = -\operatorname{Im} V''(r_0 + it) = \frac{e^{r_0}\sin t}{|1 + e^{r_0 + it}|^2} \ge \frac{e^{r_0}}{(1 + e^{r_0})^2}\,\sin t \qquad (0 < t < \pi).$$
  By concavity of $\sin$ on $[0, \pi]$, for every $\lambda \in [0, 1]$ we have $\sin((1 - \lambda)\eta_0 + \lambda\eta) \ge (1 - \lambda)\sin\eta_0 + \lambda\sin\eta \ge (1 - \lambda)\sin\eta_0$. Integrating twice from $\eta_0$ and using $e^{r_0}\sin\eta_0 = \operatorname{Im} W$ and $1 + e^{r_0} \le 1 + \phi = \phi^2$:
  $$g(\eta) = (\eta - \eta_0)^2 \int_0^1 (1 - \lambda)\,g''\bigl((1 - \lambda)\eta_0 + \lambda\eta\bigr)\,d\lambda \ge \frac{\operatorname{Im} W}{3(1 + e^{r_0})^2}\,(\eta - \eta_0)^2 \ge \frac{0.59\,\operatorname{Vol}(a)}{3\phi^4}\,(\eta - \eta_0)^2.$$
  Since $3\phi^4 < 20.57$ and $0.59/20.57 > 0.0286 > \frac{1}{36}$, and $(\eta - \eta_0)^2 \ge \min(d^2, d)$, we obtain $g(\eta) \ge \frac{1}{36}\operatorname{Vol}(a)\,(\eta - \eta_0)^2 \ge \frac{1}{36}\operatorname{Vol}(a)\min(d^2, d)$.

- *$C_3$ ($w = r + i\pi$, $r$ between $0$ and $r_0$):*
  - If $a \in (0, \tfrac12)$ ($r_0 > 0$, $r \in [0, r_0]$): by `v22` §2, $D(r + i\pi) = \operatorname{Vol}(a) - 2\pi a r = g(\pi) + 2\pi a(r_0 - r)$. Since $0 \le r_0 - r \le r_0 < \ln\phi < \tfrac12$, we have $r_0 - r \ge 2(r_0 - r)^2$. Together with $g(\pi) \ge \frac{1}{36}\operatorname{Vol}(a)(\pi - \eta_0)^2$ and $4\pi a > 4\,\operatorname{Vol}(a) > \frac{1}{36}\operatorname{Vol}(a)$,
    $$D(r + i\pi) \ge \frac{1}{36}\operatorname{Vol}(a)\bigl((\pi - \eta_0)^2 + (r_0 - r)^2\bigr) = \frac{1}{36}\operatorname{Vol}(a)\,d^2 \ge \frac{1}{36}\operatorname{Vol}(a)\min(d^2, d).$$
  - If $a \in [\tfrac12, 1)$ ($r_0 \le 0$, $r \in [r_0, 0]$): by `v22` §2, $\operatorname{Im} V(r + i\pi) = \pi(2a - 1)|r| \ge 0$, so $D(r + i\pi) \ge \operatorname{Vol}(a)$. Since $d \le \sqrt{(\ln\phi)^2 + \pi^2} < 3.2$, $D(r + i\pi) \ge \frac{1}{3.2}\operatorname{Vol}(a)\min(d^2, d) > \frac{1}{36}\operatorname{Vol}(a)\min(d^2, d)$.

- *$C_5$ ($w = r$, $r \in [r_0, \infty)$):* By `v22` §2, $D(r) = g(0) + 2\pi(1 - a) u$ where $u = r - r_0 \ge 0$, and $d^2 = u^2 + \eta_0^2$.
  - If $u \le 1$: $u \ge u^2$, $g(0) \ge \frac{1}{36}\operatorname{Vol}(a)\eta_0^2$, and $2\pi(1 - a) > 2\,\operatorname{Vol}(a) > \frac{1}{36}\operatorname{Vol}(a)$, so $D(r) \ge \frac{1}{36}\operatorname{Vol}(a)\,d^2 \ge \frac{1}{36}\operatorname{Vol}(a)\min(d^2, d)$.
  - If $u \ge 1$: $d = \sqrt{u^2 + \eta_0^2} \le u + \pi \le (1 + \pi) u$, so $D(r) \ge 2\pi(1 - a) u \ge \frac{2}{1 + \pi}\operatorname{Vol}(a)\,d > 0.48\,\operatorname{Vol}(a)\min(d^2, d) > \frac{1}{36}\operatorname{Vol}(a)\min(d^2, d)$.

- *$C_2'$ (segment from $P$ to $i\pi$):* By `v22` §3, $\operatorname{Im} V(w) \ge -\frac{3\pi^2}{2}\tan\varphi_1 = -\frac38\operatorname{Vol}(a)$, so $D(w) \ge \frac58\operatorname{Vol}(a)$. On $C_2'$, $d \le \sqrt{(\ln\phi + 0.082)^2 + (2\pi)^2} < 6.4$, so $D(w) \ge \frac{5}{51.2}\operatorname{Vol}(a)\min(d^2, d) > 0.097\,\operatorname{Vol}(a)\min(d^2, d)$.

- *$C_1'$ ($w = r + 2\pi i$, $r \le -\pi\tan\varphi_1$):* By `v22` §3, $D(w) = \operatorname{Vol}(a) + 2\pi a|r| \ge \operatorname{Vol}(a)(1 + 2|r|)$, while $d \le |r| + \ln\phi + 2\pi < |r| + 6.8$. Hence $D(w) \ge \frac{1}{6.8}\operatorname{Vol}(a)\,d > 0.147\,\operatorname{Vol}(a)\min(d^2, d)$.

**Part (2): Piece-by-piece upper bounds for $R(w)$.**

- *$C_4$ ($w = r_0 + i\eta$, $\eta \in [0, \pi]$):* Set $h(\eta) := R(r_0 + i\eta)$. Then $h(\eta_0) = h'(\eta_0) = 0$,
  $$h'(\eta) = \eta - \eta^* + \arg(1 + e^{r_0 + i\eta}), \qquad h''(\eta) = -\operatorname{Re} V''(r_0 + i\eta) = \frac32 + \frac{e^{2r_0} - 1}{2|1 + e^{r_0 + i\eta}|^2}.$$
  - For $a \in [\tfrac12, 1)$ ($r_0 \le 0$): $e^{2r_0} - 1 \le 0$, so $h''(\eta) \le \frac32$ on $[0, \pi]$; integrating twice gives $h(\eta) \le \frac34 d^2 \le \frac{3\pi}{4}\min(d^2, d) < 2.4\min(d^2, d)$ (using $d \le \pi$).
  - For $a \in (0, \tfrac14]$: by Lemma P342 (1b), $r_0(a) \ge r_0(\tfrac14) > 0.366$, so $|1 + e^{r_0 + i\eta}| \ge e^{r_0} - 1 > 0.44$ and $h''(\eta) \le \frac32 + \frac{\phi^2 - 1}{2(0.44)^2} < 5.7$, giving $h(\eta) \le 2.85\,d^2 \le 2.85\pi\min(d^2, d) < 9\min(d^2, d)$.
  - For $a \in [\tfrac14, \tfrac12)$: by Lemma P342 (1b), $\eta_0(a) \le \eta_0(\tfrac14) < 2.70 < \pi - 0.44$. If $d = |\eta - \eta_0| \le 0.22$, then $\eta \in [\eta_0 - 0.22, \pi - 0.22]$ (with $\eta_0 \ge 2\pi/3 > 2$), so $|1 + e^{r_0 + i\eta}| \ge e^{r_0}\sin\eta \ge \sin(0.22) > 0.218$, giving $h''(\eta) \le \frac32 + \frac{\phi}{2(0.218)^2} < 18.6$ and $h(\eta) \le 9.3\,d^2 = 9.3\min(d^2, d)$. If $d > 0.22$, note that $\eta \in [0, \pi]$, $\eta^* \in (\pi, 2\pi)$, and $\arg(1 + e^{r_0 + i\eta}) \in [0, \pi]$, so $|h'(\eta)| < 2\pi$, hence $h(\eta) \le 2\pi d \le \frac{2\pi}{0.22}\min(d^2, d) < 29\min(d^2, d)$.
  Thus $R(w) \le 29\min(d^2, d)$ on $C_4$ for all $a \in (0, 1)$.

- *$C_5$ ($w = r$, $r \in [r_0, \infty)$):* We have $\frac{d}{dr}\operatorname{Re} V(r) = -r - \ln(1 + e^r)$, which vanishes at $r = -\ln\phi$ and has derivative $-1 - \frac{e^r}{1 + e^r} < 0$. Since $r \ge r_0 > -\ln\phi$, $\operatorname{Re} V(r)$ is **strictly decreasing** on $[r_0, \infty)$. Since $|r - w_0| \ge |r_0 - w_0| = \eta_0$ and $t \mapsto \min(t^2, t)$ is increasing,
  $$R(r) \le R(r_0) \le 29\min(\eta_0^2, \eta_0) \le 29\min(d^2, d).$$

- *$C_3$ ($w = r + i\pi$, $r$ between $0$ and $r_0$):*
  - If $a \in (0, \tfrac12)$ ($r \in [0, r_0]$): $\operatorname{Re} V(r + i\pi) = -r^2 + \frac{5\pi^2}{6} - \pi\eta^* - \operatorname{Li}_2(e^{-r})$ has derivative $-2r - \ln(1 - e^{-r})$, which vanishes at $r = \ln\phi$ ($1 - \phi^{-1} = \phi^{-2}$) and has derivative $-2 - \frac{e^{-r}}{1 - e^{-r}} < 0$. Hence $\operatorname{Re} V(r + i\pi)$ is **strictly increasing** on $[0, r_0]$, so
    $$R(r + i\pi) \le R(r_0 + i\pi) \le 29\min((\pi - \eta_0)^2, \pi - \eta_0) \le 29\min(d^2, d).$$
  - If $a \in [\tfrac12, 1)$ ($r \in [r_0, 0]$): $d \ge \pi - \eta_0 \ge \pi/3 > 1$, so $\min(d^2, d) = d > 1$. Meanwhile $\operatorname{Re} V(r + i\pi) = -\frac{r^2}{2} + \frac{\pi^2}{2} - \pi\eta^* + \operatorname{Li}_2(e^r) \le \frac{2\pi^2}{3}$ and $\operatorname{Re} V(w_0(a)) \ge \operatorname{Re} V(w_0(\tfrac12)) = -\frac{5\pi^2}{12}$, so $R(w) \le \frac{13\pi^2}{12} < 11 < 29\min(d^2, d)$.

- *$C_1'$ ($w = r + 2\pi i$, $r \le -\pi\tan\varphi_1$):* Here $d \ge 2\pi - \eta_0 > \pi > 1$, so $\min(d^2, d) = d > \pi$. Since $\operatorname{Li}_2(-e^r) < 0$, $\operatorname{Re} V(r + 2\pi i) = -\frac{r^2}{2} + 2\pi^2 - 2\pi\eta^* + \operatorname{Li}_2(-e^r) \le 2\pi^2$, and by Lemma P342 (1c), $R(w) \le 2\pi^2 + \frac{19\pi^2}{15} = \frac{49\pi^2}{15} < \frac{49\pi}{15} d < 11\min(d^2, d)$.

- *$C_2'$ (segment from $P$ to $i\pi$, $\operatorname{Re} w \le 0$, $\eta \in [\pi, 2\pi]$):* Here $\operatorname{Re} V(w) \le \frac{\eta^2}{2} - \eta^*\eta + \frac{\pi^2}{6}$.
  - If $a \in [\tfrac12, 1)$: $d \ge \pi/3 > 1$, $\operatorname{Re} V(w) \le \frac{13\pi^2}{6}$, $\operatorname{Re} V(w_0) \ge -\frac{5\pi^2}{12}$, so $R(w)/\min(d^2, d) \le \frac{31\pi^2/12}{\pi/3} = \frac{31\pi}{4} < 25 < 48$.
  - If $a \in (0, \tfrac14]$: $\eta^* \ge \frac{3\pi}{2}$ gives $\frac{\eta^2}{2} - \eta^*\eta \le -\pi^2$ on $[\pi, 2\pi]$, so $\operatorname{Re} V(w) \le -\frac{5\pi^2}{6}$ and $R(w) \le -\frac{5\pi^2}{6} + \frac{19\pi^2}{15} = \frac{13\pi^2}{30} < 4.28$. By Lemma P342 (1d), $d \ge \ln\phi$, so $\min(d^2, d) \ge (\ln\phi)^2 > 0.231$, giving $R(w)/\min(d^2, d) < 19 < 48$.
  - If $a \in [\tfrac14, \tfrac12]$: $\eta^* \ge \pi$ gives $\frac{\eta^2}{2} - \eta^*\eta \le 0$ on $[\pi, 2\pi]$, so $\operatorname{Re} V(w) \le \frac{\pi^2}{6}$. By Lemma P342 (1c), $\operatorname{Re} V(w_0(a)) \ge \operatorname{Re} V(w_0(\tfrac14)) \ge -\frac{14\pi^2}{15}$, so $R(w) \le \frac{11\pi^2}{10} < 10.86$. Since $\min(d^2, d) \ge (\ln\phi)^2 > 0.231$, $R(w)/\min(d^2, d) < 47.1 < 48$.

**Part (3): Sector lower bound.**
Compute $\frac{c_j(a)}{2 M_j}$ piece by piece:
- $C_1'$: $\frac{0.147}{22}\operatorname{Vol}(a) > \frac{\operatorname{Vol}(a)}{150}$;
- $C_2'$: $\frac{0.097}{96}\operatorname{Vol}(a) > \frac{\operatorname{Vol}(a)}{990}$;
- $C_3, C_4, C_5$: for $a \in [\tfrac12, 1)$, $\frac{1/36}{4.8}\operatorname{Vol}(a) > \frac{\operatorname{Vol}(a)}{173}$; for $a \in (0, \tfrac14]$, $\frac{1/36}{18}\operatorname{Vol}(a) = \frac{\operatorname{Vol}(a)}{648}$; and for $a \in [\tfrac14, \tfrac12)$, since $\operatorname{Im} W > 0.624$ (proof of Lemma P342 (1d)), $|W| \le |W(\tfrac14)| < 1.44$, and $\operatorname{Vol}(a) \le 1.015$, the $C_4$ bound tightens to $c_4(a) \ge \frac{0.624}{3(2.44)^2} > 0.0349 > 0.034\,\operatorname{Vol}(a)$ (which is inherited by $C_3$ and $C_5$), giving $\frac{0.034}{58}\operatorname{Vol}(a) > \frac{\operatorname{Vol}(a)}{1710}$.

Therefore, for every $a \in (0, 1)$ and every $0 \le \tau = \tan(\arg x) \le \frac{\operatorname{Vol}(a)}{1800}$ (note $\frac{\operatorname{Vol}(a)}{1800} < \frac{\operatorname{Vol}(a)}{4\pi^2} = \tan\varphi_1$), every piece of $C'$ satisfies
$$H_\tau(w) - H_\tau(w_0) = -D(w) + \tau R(w) \le -\frac{1}{2} c_j(a)\min(d^2, d) \le -\frac{1}{72}\operatorname{Vol}(a)\min(d^2, d).$$
Since $\arg x \le \varphi_1$, `(L2)` holds on $C'$ by `v22` §3, and `v19` Lemma L (completed in `v26` §2) gives `v22` Theorem 13 (b) uniformly for $0 \le \arg x \le \varepsilon(a) := \arctan(\operatorname{Vol}(a)/1800)$. Since $\operatorname{Vol}(a)/1800 < 6 \times 10^{-4}$ and $\arctan u \ge u/(1 + u^2/3)$, we have $\varepsilon(a) \ge \operatorname{Vol}(a)/1801$. $\square$

*Remark.* The constant $1/1801$ ($\approx 0.032^\circ$ per unit volume) is completely elementary and sacrifices slack mainly in $M_2 \le 48$ and $M_4 \le 29$; numerically on $C'$ the actual maxima are $M_2 \le 3.11$ and $M_4 \le 3.56$ (`psi_star/v252/run_log.txt`), and optimising over $\varphi_1$ gives the stress-test curve $\varepsilon(a)/\operatorname{Vol}(a) \in [7^\circ, 28^\circ]$ (`v27` §2).

---

## 5. Verification (`psi_star/v252/proof_volume_uniform.py`, `run_log.txt`)

All 6 independent checks pass:

| Check | Scope | Result |
|---|---|---|
| 1 (`Lemma P342`) | 1,000 values $a \in [10^{-6}, 1 - 10^{-6}]$; exact integrand shift identity ($X \in \{4, 8, 16, 32\}$); $F - E_J = -i P e^{-\pi i a} z^X I((a + 1)/b)$ ($X \in \{8, 16, 32\}$) | symmetry err $7.4 \times 10^{-16}$, $\min\operatorname{Im} W/\operatorname{Vol} = 0.8533$, $\min\operatorname{dist}(w_0, C_2') = 0.481212$; integrand err $1.8 \times 10^{-14}$; integral rel err $4.0 \times 10^{-9}$ |
| 2 (`Lemma P343`) | 24-digit `mpmath` Faddeev quadrature at $\operatorname{Re} u \in \{-0.25, -0.45\}$, $\operatorname{Im} u \in \{0, \pi - 10^{-3}, \pi, \pi + 0.15, -\pi - 0.3\}$, $X \in \{16, 32, 64\}$, $K = 1, 2, 3$ | max $|E_K|/|t|^{2K-1} = 0.175, 0.345, 1.726$; at $X = 64$, $|E_K/\text{next term} - 1| \le 0.011, 0.057, 0.162$ right on and across $\operatorname{Im} u = \pm\pi$ |
| 3 (`Theorem 279` L1) | Analytic $H''(s)$, $H'(s)$, and crossing heights $\eta_c$ on $L_{45}(w_*)$ across all four regimes A–D | $\eta_c + \pi \ge 0.1777$ (A), $0.4812$ (B); $H'' \le -1.503$ (A), $-0.9585$ (D), $-0.9140$ (C), $-1.5009$ (B); $H' - \sqrt{2}|r| \ge 2.149$ (A), $1.461$ (B) |
| 4 (`Theorem 279` bounds) | Uniform $X|\rho_+|$, $X|\rho_1|$ ($a \ge 0.85$), $X|\rho_2|$ ($a \in [10^{-4}, 1 - 10^{-4}]$); blowup of $X|\rho_1|$ at $\kappa \approx 0.68$; global bound across 36 pairs $(a, X)$ ($a \in [10^{-4}, 1 - 10^{-4}]$, $X \in [2, 800]$) | $\max X|\rho_+| = 1.2224$, $\max X|\rho_1|(a \ge 0.85) = 1.1597$, $\max X|\rho_2| = 0.1514$; blowup $X|\rho_1| = 6.7, 11.9, 26.5$ ($|\rho_1|/T_{\mathrm{dec}} \approx 1.0$); global ratio $\le 0.8887$, and on $(0, 0.15]$ without $T_{\mathrm{dec}}$: $\le 0.6665$ |
| 5 (`Theorem 280` pieces) | All piece-by-piece $c_j/\operatorname{Vol}$, $M_j$, and monotonicity of $\operatorname{Re} V$ on $C_3, C_5$ across 23 values $a \in [10^{-5}, 1 - 10^{-5}]$ | $\min c_j/\operatorname{Vol} = 0.238, 0.238, 0.315, 0.118, 0.118$; $\max M_j = 3.14, 3.11, 2.28, 3.56, 3.56$ |
| 6 (`Theorem 280` L1) | Direct `(L1)` check on all five pieces of $C'$ at $\tau = \operatorname{Vol}(a)/1800$ | $\sup (H_\tau - H_\tau(w_0))/(\operatorname{Vol}\cdot\min(d^2, d)) = -0.11794 \le -1/72$ |
