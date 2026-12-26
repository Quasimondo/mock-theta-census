# Mock theta search: addendum v279 (the $z$-family at an angle inside the disc, completed for all $0 < a \le 1$ and all $0 \le \arg x < 90^\circ$: pure-paper contours for $a \le 0.14$ and $60^\circ \le \arg x < 90^\circ$, uniform exponential decay of $K$ up to $z = 1$, and the full three-term and growth laws of $F(z; e^{2\pi i x})$)

Session of 26 Dec 2026 (Gemini Neon with Mario Klingemann). Closes the open marker **"The z-family at an angle inside the disc"** in `docs/open-markers.md` (`docs/addendum-v264.md`, `v265` §5, `v269` §4, `v270` §4, `docs/zfamily-theorems-v1.md`), settling all three remaining regimes simultaneously by **purely analytic, certificate-free paper proofs**:

1. **$60^\circ < \arg x < 90^\circ$**: extends `v16` Lemmas S and F, `v19` Lemma B, `v265` Lemma P359, `v266` Lemma P361 (i), and `v26` Theorem 7′ to every $0 \le \arg x \le \varepsilon_{\max} < 90^\circ$ (`Lemma P382`, `Theorem 313 (1)`).
2. **Uniform law of $F$ up to $z = 1$ at angles below $40^\circ$** (`v270` §4 item 1) **and negligibility of $p T K$ everywhere** (`v265` §5 item 3): moving the decaying integral $K = i P e^{-\pi i a} I(a/b)$ to the lower strip boundary $w = r - i\pi$ yields a 5-line uniform exponential decay bound on all of $a \in [\frac{1}{2}, 1]$ and $0 < \varepsilon \le \varepsilon_{\max} < 90^\circ$, while $\frac{d}{da}\operatorname{Re}(V_a(w_1) + \frac{\pi^2}{12}) = 2\pi\operatorname{Im} w_1 < 0$ proves $p T K = O(e^{-c\sin\varepsilon/|x|})$ everywhere (`Theorem 313 (2)–(3)`).
3. **$0 < a < 0.05$ and $60^\circ \le \arg x < 90^\circ$ for the growing integral $G$**: a pure-paper five-piece contour $C_{a,\varepsilon}$ (angle $\theta = 150^\circ$ through $w_0$, top edge $\operatorname{Im} w = \pi^-$, ray of zeros $i\pi + i u e^{i\varepsilon}$, left ray $\operatorname{Im} w = 2\pi$, real axis) covers **all** $(a, \varepsilon) \in (0, 0.14] \times [0^\circ, 90^\circ)$ (`Lemma P383`), and the **single horizontal line** $w = r + i\operatorname{Im} w_0(a)$ (strictly inside $|\operatorname{Im} w| < \pi$) covers **all** $(a, \varepsilon) \in [0.14, 1] \times [60^\circ, 90^\circ)$ via four elementary polynomial identities (`Lemma P384`), completing $G = T_{\mathrm{grow}}(1 + O(|x|))$ on all of $(0, 1] \times [0^\circ, 90^\circ)$ (`Theorem 314`).
4. **All-orders trivial sector and full law of $F(z; q)$**: extending `v276` block `A-2` ($\gamma = 83^\circ$) to $a \in (0, 0.16]$ (`Lemma P385`, `Theorem 315`) combines with Theorems 313–314 to prove the full asymptotic law of $F(z; e^{2\pi i x})$ with all-orders Gevrey-1 trivial sector on every $[a_0, 1] \times [\varepsilon_0, \varepsilon_{\max}]$ (including uniformly up to $z = 1$ at every angle $0 < \varepsilon_0 \le \arg x \le \varepsilon_{\max} < 90^\circ$), and the exact growth law $\lim_{|x|\to 0} 2\pi|x|\log|F(e^{2\pi i a}; e^{2\pi i x})| = \max(r_g(a,\varepsilon), r_k(a,\varepsilon), 0)$ at **every** point $(a, \varepsilon) \in (0, 1] \times (0^\circ, 90^\circ)$ without exceptional curves (`Corollary 147`).

**Independent check** (Claude Opus 5.5, 26 Dec 2026; own code, nothing imported from the author's script: `psi_star/v279/check_v279_opus.py`, log `run_log_check_opus.txt`). **All results hold as stated. There are three small corrections inside proofs, none of which changes a statement; they are marked in place.** Read in full and redone by hand:
- Lemma P382: the pole distance π(cos ε − ½|x|), the two ranges of τ in (2), |e^{−iwσ}|/|sinh πσ| ≤ 2e^{Re w/2} on Im σ = ½ for |Im w| ≤ π.
- Theorem 313:
  - (1): the windows, and the absence of poles in the swept sectors, all of which have arg w < −(90° − ε).
  - (2): the lower-edge formulas from both sides of the cut, Im Li₂(e^r + i0) = πr, and the Gaussian integral.
  - (3): the envelope derivative, Rogers' and Landen's values giving π²/60 and −71π²/60, the disjointness, and |pT| = e^{−2π(1−a)sin ε/|x|}.
- Lemma P383: all five pieces:
  - the expansions on C₂, C₃ and C₅, the derivative on C₁, the values Re D(iπ) = −π²/15 at a = 0 and its a-derivative 2π(π − η₀);
  - the Möbius disc on the lower half of C₄;
  - the monotonicity of r₀ and η₀;
  - the branch of Li₂ along the pieces above the strip, and that the contour avoids the factor (1 + |pe^{w/x}|).
- Lemma P384: the derivative f_ε and its numerator h_ε, the Cassini identity, the envelope derivative and the reduction to λ₁ < λ_*.
- Theorem 314, Lemma P385, Theorem 315, Corollary 147: which v276 block covers which region (block A-1 fails its right margin for a > 0.11, which is why (0.11, 0.16] needs ε ≥ 23°).

**Corrections (in proofs only).**
- (i) Lemma P383, piece C₄: β = −Im((1 + 2ζ)/(1 + ζ)) = −Im ζ/|1 + ζ|² is ≤ 0, not e^u sin v/|1 + ζ|² ≥ 0. With |β|/α ≤ 0.55 as proved, Im(d²V″) = (√3α + β)/2 ≥ (α/2)(√3 − 0.55) > 0.88 and Re(d²V″) = (−α + √3β)/2 ≤ −α/2 < −0.75. So Im D ≥ 0.44s² (in place of 0.64s²) and Re D ≤ −0.37s². The bounds used later (0.017(cos ε + sin ε)s², and the same constants on C₃) still hold.
- (ii) Lemma P384, step 2: the parenthetical claim that 3u − v/√3 ≥ 0 whenever x ≤ 1 is false (at a = ½, 3u − v/√3 = −2). It is not used: for x ≤ 1, Δ < 0 wherever 3u − v/√3 < 0. The set {Δ ≥ 0, 3u − v/√3 < 0} is the interval (0, a_conv], with a_conv ∈ [0.314, 0.315] and x > 1 there, as the proof needs.
- (iii) Lemma P384, uniformity: "numerically c₀ ≥ 0.24" should be c₀ = 0.2388 (the minimum at a = 0.14, ε = 60°, s = −1.858). Only c₀ > 0 is used.

My own numerics:
- r₀ and η₀ are decreasing; the constants at a = 0.14; π²/60, −71π²/60, a_c = 0.10736584181; −9.4094 for Theorem 313 (3) (ii).
- Theorem 313 (2) is consistent with the true rate of K on [½, 1).
- Lemma P383: Im(e^{−iε}D)/min(d², d) > 0 at about 150 points on the five pieces for each of 7 values of a ∈ [0.002, 0.14] and 9 angles up to 89.5° (minimum 0.0019, at a = 0.002 on C₁). β ≤ 0 on C₄.
- Lemma P384: the three exact identities (sympy). p₁ and the second polynomial have no real roots on [1.85, φ²] and (1, 1.85]. f₆₀(λ₁(0.14)) = −0.0119633. The line margin is ≥ 0.2388 on a ∈ [0.14, 1] at 60°, 75° and 90°.
- Corollary 147 end to end: F(z; q) from its q-series against T_grow + Σ_{k<4} c_k t^k, or T_ker, at five points not covered before: z = 1 at 80° and at 20° (below the 40° of v270); a = 0.97 at 70°; a = 0.9 at 62°; a = 0.03 at 80°, where T_ker dominates. In every case the relative deviation halves with |x| (0.0058 → 0.0029; 0.00052 → 0.00026 at a = 0.03).

**Searched first:** `docs/open-markers.md`, `docs/addendum-v16.md`, `docs/addendum-v19.md`, `docs/addendum-v265.md`–`v270.md`, `docs/addendum-v276.md`. Prior proved results: `v265` Theorem 298 & Corollaries 132–133 ($0 \le \arg x \le 60^\circ$ for $J$ and $J - I$ to $O(|x|)$); `v267`–`v270` Theorems 299–302 & Corollaries 134–137 ($G = T_{\mathrm{grow}}(1 + O(|x|))$ for $0.05 \le a \le 1$, $0 \le \arg x \le 60^\circ$; $F$ near $z = 1$ only for $40^\circ \le \arg x \le 60^\circ$); `v276` Lemma P377 & Theorem 307 (all-orders Gevrey-1 trivial sector on Patches A–D).

Script and output: `psi_star/v279/verify_angle_full.py`, log `psi_star/v279/run_log.txt` (10.5 s, sympy + numpy + mpmath 30 dps; all 5 checks pass).

Labels: **proved** (a complete proof is written here; nobody else has checked it), **proved, given …** (complete once the named results are granted), **verified** (numerics), **exact** (symbolic algebra).

**Notation.** As in v264–v270 and v276: $x = |x| e^{i\varepsilon}$ with $\varepsilon = \arg x \in [0^\circ, 90^\circ)$, $t = -2\pi i x = |t| e^{i(\varepsilon - \pi/2)}$, $b = x^{1/2}$ ($\operatorname{Re} b > 0$), $q = e^{2\pi i x} = e^{-t}$, $p = e^{-\pi i/x}$, $z = e^{2\pi i a}$, $T = e^{\pi i(2a - 1)/x}$, $P = 2^{-1/2} b^{-1} e^{\pi^2/(12t) + t/6}$, $\Lambda(w) = \log\Phi_b(w/(2\pi b))$, $\varphi = \frac{1 + \sqrt{5}}{2}$. State integrals:
$$G := -i P e^{-\pi i a} I((a - 1)/b), \qquad K := i P e^{-\pi i a} I(a/b),$$
with $I(a'/b) = (2\pi b)^{-1} \int_L e^{Q_{a'}(w)/t}/\Phi_b(w/(2\pi b))\, dw$, $Q_{a'}(w) = -\frac{1}{2} w^2 - 2\pi i a' w$, $V_{a'}(w) = Q_{a'}(w) + \operatorname{Li}_2(-e^w)$. We write $V(w) := V_{a - 1}(w) = -\frac{1}{2} w^2 + 2\pi i(1 - a) w + \operatorname{Li}_2(-e^w)$ for the growing potential and $V_a(w)$ for the decaying/kernel potential; $W_0(a)$ is the root of $W^2 + W = e^{-2\pi i a}$ with $\operatorname{Im} W_0 > 0$ on $(0, 1)$, continued analytically to $W_0(0) = -\varphi$ and $W_0(1) = \varphi^{-1}$, with $w_0(a) = \log W_0(a) = r_0(a) + i\eta_0(a)$; $W_1(a)$ is the conjugate-side root with $\operatorname{Im} W_1 < 0$ on $(0, 1)$, continued to $W_1(0) = \varphi^{-1}$ and $W_1(1) = -\varphi$, with $w_1(a) = \log W_1(a)$. Also $D(w) := V(w) - V(w_0)$, $E_\varepsilon(w) := \operatorname{Re}(i e^{-i\varepsilon} D(w)) = -\operatorname{Im}(e^{-i\varepsilon} D(w)) = -\cos\varepsilon\operatorname{Im} D + \sin\varepsilon\operatorname{Re} D$, and
$$T_{\mathrm{grow}} := (1 + W_0) W_0^{1/2}\!\left(\frac{\pi}{t(1 + 2 W_0)}\right)^{1/2} e^{(V(w_0) + \pi^2/12)/t},$$
$$T_{\mathrm{ker}} := i P e^{-\pi i a}(2\pi b)^{-1}\!\left(2\pi t\,\frac{1 + W_1}{1 + 2 W_1}\right)^{1/2} e^{V_a(w_1)/t},$$
with growth exponents $r_g(a, \varepsilon) := \cos\varepsilon\,\operatorname{Vol}(z) + \sin\varepsilon\,\operatorname{Re}(V(w_0) + \frac{\pi^2}{12})$ and $r_k(a, \varepsilon) := -\cos\varepsilon\,\operatorname{Vol}(z) + \sin\varepsilon\,\operatorname{Re}(V_a(w_1) + \frac{\pi^2}{12})$, where $\operatorname{Vol}(z) = -\operatorname{Im} V(w_0) = \operatorname{Im} V_a(w_1) > 0$ on $(0, 1)$ (and $0$ at $a \in \{0, 1\}$).

---

## 0. Summary

1. **Faddeev $\Phi_b$ bounds for all $0 \le \arg x < 90^\circ$ (Lemma P382; proved, given v16 Lemma Φ; §1).** `v16` Lemmas S and F, `v19` Lemma B (i)–(iii), `v266` Lemma P361 (i), and `v265` Lemma P359 extend verbatim from $|\arg x| \le 60^\circ$ to $|\arg x| \le \varepsilon_{\max}$ for every $\varepsilon_{\max} \in (0^\circ, 90^\circ)$ and $0 < |x| \le \frac{1}{2}\cos\varepsilon_{\max}$.
2. **Decaying integral $K$ on $0 \le \arg x < 90^\circ$, uniform exponential decay up to $z = 1$, and $p T K$ negligible everywhere (Theorem 313; proved, given Lemma P382, v19 §4, v26 Lemma V; §2).**
   - *(1)* $K = T_{\mathrm{ker}}(1 + O(|x|))$ uniformly on compact subsets of $a \in (0, 1)$ and $0 \le \arg x \le \varepsilon_{\max} < 90^\circ$.
   - *(2)* Moving the contour to the lower strip edge $w = r - i\pi$ (pole-free for $0 < \varepsilon < 90^\circ$) gives the uniform exponential bound
     $$|K| = |i P e^{-\pi i a} I(a/b)| \le \frac{C(\varepsilon_{\max})}{\sqrt{|x|\sin\varepsilon}}\,\exp\!\left(-\frac{(2a - \frac{11}{12})\pi\sin\varepsilon}{2|x|}\right) \qquad \bigl(a \in [\tfrac{1}{2}, 1],\ 0 < \varepsilon \le \varepsilon_{\max}\bigr),$$
     closing `v270` §4 item 1.
   - *(3)* $\frac{d}{da}\operatorname{Re}(V_a(w_1) + \frac{\pi^2}{12}) = 2\pi\operatorname{Im} w_1 < 0$ on $(0, 1)$, so $\operatorname{Re}(V_a(w_1) + \frac{\pi^2}{12})$ decreases strictly from $+\frac{\pi^2}{60}$ ($a \to 0^+$) through $0$ at the unique root $a_c \approx 0.10736584$ to $-\frac{71\pi^2}{60}$ ($a \to 1^-$). Hence $r_k(a, \varepsilon) < 0$ on $[a_c, 1) \times [0^\circ, 90^\circ]$, $\{r_g \ge 0\} \cap \{r_k \ge 0\} = \emptyset$ on $(0, 1] \times (0^\circ, 90^\circ)$, $\operatorname{Re}(V_a(w_1) + \frac{\pi^2}{12}) < 4\pi^2(1 - a) + \cot\varepsilon\,\operatorname{Vol}(z)$ everywhere (`v265` §5 item 3), and $p T K = O(e^{-c\sin\varepsilon/|x|})$ uniformly on every $[a_0, 1] \times [\varepsilon_0, \varepsilon_{\max}]$.
3. **Pure-paper five-piece contour for $0 < a \le 0.14$ and all $0 \le \varepsilon < 90^\circ$ (Lemma P383; proved; §3).** With fixed slope $\theta = 150^\circ$ ($d = e^{i\cdot 150^\circ}$) through $w_0(a)$, top edge $r + i\pi^-$ ($0 \le r \le r_{\mathrm{top}}$), ray of zeros $i\pi + i u e^{i\varepsilon}$ ($0 \le u \le \pi/\cos\varepsilon$), left ray $r + 2\pi i$, and positive real axis, $\operatorname{Im}(e^{-i\varepsilon} D(w)) \ge c(a)\min(|w - w_0|^2, |w - w_0|)$ holds across all five pieces for **every** $a \in (0, 0.14]$ and **every** $\varepsilon \in [0^\circ, 90^\circ)$, with $c(a)$ uniform on $[a_0, 0.14]$ for every $a_0 > 0$.
4. **Pure-paper horizontal-line contour for $0.14 \le a \le 1$ and $60^\circ \le \varepsilon < 90^\circ$ (Lemma P384; proved; §4).** On the single horizontal line $w = r + i\eta_0(a)$ (strictly inside $|\operatorname{Im} w| < \pi$), the derivative $f_\varepsilon(r) = \frac{d}{dr}\operatorname{Im}(e^{-i\varepsilon} D(r + i\eta_0))$ has a unique sign change at $r = r_0$ for all $a \in [0.14, 1]$ and $\varepsilon \in \{60^\circ, 90^\circ\}$ (proved by four exact polynomial inequalities plus the single-point value $f_{60^\circ}(\lambda_1(0.14)) = -0.0119633 < 0$). By `v269` Lemma P364 (a), $\operatorname{Im}(e^{-i\varepsilon} D) \ge c_0\min(|w - w_0|^2, |w - w_0|)$ uniformly on $[0.14, 1] \times [60^\circ, 90^\circ]$.
5. **Growing integral $G = T_{\mathrm{grow}}(1 + O(|x|))$ on all of $(0, 1] \times [0^\circ, 90^\circ)$ (Theorem 314; proved, given Lemmas P382–P384, v19 Lemma L, v22 Theorem 13 (a), v267–v270 Theorems 299–302; §5).** For every $0 < a_0 < 1$ and every $0 < \varepsilon_{\max} < 90^\circ$, $|G/T_{\mathrm{grow}} - 1| \le C|x|$ uniformly on $[a_0, 1] \times [0^\circ, \varepsilon_{\max}]$ (including $z = 1$).
6. **All-orders trivial sector on all of $(0, 1] \times [0^\circ, 90^\circ]$ and complete law of $F(z; e^{2\pi i x})$ inside the disc (Lemma P385, Theorem 315, Corollary 147; proved, given Theorems 313–314, v264 Lemma P358, v276 Lemma P377 & Theorem 307; §6).**
   - Uniformly on $[a_0, 0.16] \times [\varepsilon_0, \varepsilon_{\max}]$ (for any $0 < a_0 \le 0.16$, $0 < \varepsilon_0 < \varepsilon_{\max} < 90^\circ$) and all $K \ge 0$:
     $$F(z; e^{2\pi i x}) = T_{\mathrm{grow}}\bigl(1 + O(|x|)\bigr) + T_{\mathrm{ker}}\bigl(1 + O(|x|)\bigr) + \sum_{k=0}^{K-1} c_k(z)\, t^k + O\bigl(K!\,(B|t|)^K\bigr).$$
   - Uniformly on $[a_1, 1] \times [\varepsilon_0, \varepsilon_{\max}]$ for **every** $a_1 > a_c \approx 0.107366$ (in particular uniformly up to $z = 1$ at **every** angle $\varepsilon \in [\varepsilon_0, \varepsilon_{\max}]$!) and all $K \ge 0$:
     $$F(z; e^{2\pi i x}) = T_{\mathrm{grow}}\bigl(1 + O(|x|)\bigr) + \sum_{k=0}^{K-1} c_k(z)\, t^k + O\bigl(K!\,(B|t|)^K\bigr).$$
   - For **every** $a \in (0, 1]$ and **every** $\varepsilon \in (0^\circ, 90^\circ)$ (no exceptional curves):
     $$\lim_{|x|\to 0} 2\pi|x|\,\log\bigl|F(e^{2\pi i a}; e^{2\pi i x})\bigr| = \max\bigl(r_g(a, \varepsilon),\ r_k(a, \varepsilon),\ 0\bigr).$$

---

## 1. Faddeev $\Phi_b$ bounds for all $0 \le \arg x < 90^\circ$

**Lemma P382 (proved, given v16 Lemma Φ).**
Fix $\varepsilon_{\max} \in (0^\circ, 90^\circ)$ and set $x_{\max} := \frac{1}{2}\cos\varepsilon_{\max}$. All implied constants below depend only on $\varepsilon_{\max}$ (and the stated auxiliary parameters $K, \varepsilon_1, \delta$), and are uniform in $|\arg x| \le \varepsilon_{\max}$ and $0 < |x| \le x_{\max}$:
1. *(Extension of v16 Lemma S.)* For every integer $K \ge 2$, every $0 < \varepsilon_1 < \pi$, every $|\operatorname{Im} w| \le \pi - \varepsilon_1$, and every $\operatorname{Re} w \in \mathbb{R}$,
   $$-\Lambda(w) = \sum_{j=0}^{K-1} \frac{B_{2j}(\frac{1}{2})}{(2j)!}\, t^{2j-1}\,\operatorname{Li}_{2-2j}(-e^w) + O(|t|^{2K-1}).$$
2. *(Extension of v16 Lemma F.)* For every $\operatorname{Re} w \le 0$ and $|\operatorname{Im} w| \le \pi$,
   $$\left|\Lambda(w) + \frac{\operatorname{Li}_2(-e^w)}{t}\right| \le C_1(\varepsilon_{\max})\, e^{\operatorname{Re} w / 2}.$$
3. *(Extensions of v19 Lemma B, v266 Lemma P361 (i), and v265 Lemma P359.)* For $0 \le \arg x \le \varepsilon_{\max}$ and $0 < |x| \le x_{\max}$:
   - (i) On the closed strip $|\operatorname{Im} w| \le \pi$, $1/|\Phi_b(w/(2\pi b))| \le C\,|\exp(\operatorname{Li}_2(-e^w)/t)|$.
   - (ii) On $|\operatorname{Im} w| \le \pi - \varepsilon_1$, $1/\Phi_b(w/(2\pi b)) = \exp(\operatorname{Li}_2(-e^w)/t)\cdot(1 + O(|t|))$.
   - (iii) Above the strip, for $\pi \le \operatorname{Im} w \le 3\pi$, $1/|\Phi_b(w/(2\pi b))| \le C\,(1 + |p e^{w/x}|)\,|\exp(\operatorname{Li}_2(-e^w)/t)|$ with periodic $\operatorname{Li}_2(-e^w)$ and $|p e^{w/x}| = \exp(\operatorname{Re}(e^{-i\varepsilon}(w - i\pi))/|x|)$.
   - (iv) For $0 < \delta \le \min(5^\circ, \frac{1}{2}(90^\circ - \varepsilon_{\max}))$, let $S_\delta := \{w \ne 0 : -(90^\circ - \varepsilon - \delta) \le \arg w \le \varepsilon/2\}$ together with $-S_\delta$. Then $|f(w)| \le C_\delta |2\pi b|^{-1} |e^{a w/x}|\,|e^{G_0(w)/t}|$ on $S_\delta$ for all real $a$, where $f(w) = (2\pi b)^{-1} e^{-w^2/(2t) + a w/x - \Lambda(w)}$ and $G_0$ is the piecewise potential of v265 §0.

*Proof.* The restriction $|\arg x| \le 60^\circ$ in v16 Lemmas S and F entered only through the lower bound $\cos\varepsilon \ge \frac{1}{2}$ and the pole height $\operatorname{Im}(i/x) \ge 2$ for $|x| \le \frac{1}{4}$.
**(1)** On the rays $\arg u = \varepsilon$ and $\arg u = \varepsilon + \pi$ ($u = \pi x \sigma$, $\sigma \in \mathbb{R}$), $|\operatorname{Re} u| = |u|\cos\varepsilon \ge |u|\cos\varepsilon_{\max}$. Hence for $|u| \ge 1$, $|1/\sinh u| \le 1/\sinh(\cos\varepsilon_{\max})$, so $|r_K(u)| \le C_{K,\varepsilon_{\max}} |u|^{2K-1}$ for all $u$ on those rays. The rest of the proof of v16 Lemma S is unchanged.
**(2)** In v16 Lemma F, we shift $\sigma$ from $\mathbb{R} + i0$ to $\operatorname{Im}\sigma = \frac{1}{2}$. The poles of $r_1(\pi x\sigma) = \frac{1}{\sinh(\pi x\sigma)} - \frac{1}{\pi x\sigma}$ lie at $\sigma = i n/x$ ($n \in \mathbb{Z} \setminus \{0\}$), where $|\operatorname{Im}(i n/x)| = |n|\frac{\cos\varepsilon}{|x|} \ge \frac{\cos\varepsilon_{\max}}{x_{\max}} = 2 > \frac{1}{2}$, so no pole is crossed. On $\sigma = \tau + \frac{i}{2}$ ($\tau \in \mathbb{R}$), $u = \pi x\sigma$ satisfies for every $n \in \mathbb{Z} \setminus \{0\}$:
$$|u - i\pi n| = \pi|x|\,|\sigma - i n/x| \ge \pi|x|\!\left(\frac{\cos\varepsilon}{|x|} - \frac{1}{2}\right) = \pi\!\left(\cos\varepsilon - \tfrac{1}{2}|x|\right) \ge \frac{3\pi}{4}\cos\varepsilon_{\max} > 0.$$
Thus $u$ stays uniformly bounded away from all poles of $r_1$. For $|\tau| \le \tan\varepsilon_{\max}$ we have $|u| \le \pi x_{\max}\sqrt{\tan^2\varepsilon_{\max} + \frac{1}{4}} < \frac{\pi}{2}\sqrt{1 + \frac{1}{4}} < 2$, so $|r_1(u)| \le C(\varepsilon_{\max})|u| \le C'(\varepsilon_{\max})\min(|u|, 1/|u|)$. For $|\tau| \ge \tan\varepsilon_{\max}$, $|\operatorname{Re} u| = \pi|x|\,|\tau\cos\varepsilon - \frac{1}{2}\sin\varepsilon| \ge \frac{1}{2}\pi|x|\cos\varepsilon_{\max}\,|\tau| \ge c(\varepsilon_{\max})|u|$ (with $c(\varepsilon_{\max}) = \frac{1}{2}\cos\varepsilon_{\max}/\sqrt{1 + \frac{1}{4}\cot^2\varepsilon_{\max}} > 0$ for $\varepsilon_{\max} \ge 45^\circ$, and directly $|\tau| \ge 1 \implies \ge \frac{1}{4}|u|$ for $\varepsilon_{\max} < 45^\circ$), so $|r_1(u)| \le C''(\varepsilon_{\max})\min(|u|, 1/|u|)$ on the entire line $\operatorname{Im}\sigma = \frac{1}{2}$. Hence $|r_1(\pi x\sigma)/\sigma| \le C'''(\varepsilon_{\max})\min(|x|, 1/(|x|\,|\sigma|^2))$, whose integral over $\tau \in \mathbb{R}$ is at most $C'''(\varepsilon_{\max})\bigl(2\int_0^{1/|x|} |x|\,d\tau + 2\int_{1/|x|}^\infty \frac{d\tau}{|x|\tau^2}\bigr) = 4 C'''(\varepsilon_{\max})$, independent of $x$. Together with $|e^{-i w\sigma}|/|\sinh\pi\sigma| \le 2 e^{\operatorname{Re} w/2}$, this proves (2).
**(3)** (i) follows from (2) and the inversion relation of v16 Lemma $\Phi$ (ii) exactly as in v19 Lemma B (i); (ii) is (1) with $K = 2$; (iii) is one step of the $i/b$-shift equation plus (i) exactly as in v266 Lemma P361 (i). For (iv), repeat the proof of v265 Lemma P359 word for word: on the left half $w = -\rho e^{i\psi}$ with $-(90^\circ - \varepsilon - \delta) \le \psi \le \varepsilon/2$, if $\psi \le 0$ then $\cos(\psi - \varepsilon) \ge \sin\delta > 0$, while if $\psi > 0$ then $\cos\psi\cos\varepsilon \ge \cos(\varepsilon_{\max}/2)\cos\varepsilon_{\max} > 0$; the right half follows by inversion. $\square$

---

## 2. The decaying integral $K$ on $0 \le \arg x < 90^\circ$, uniform exponential decay up to $z = 1$, and $p T K$

**Theorem 313 (proved, given Lemma P382, v19 §4, v19 Lemma L, and v26 Lemma V).**
Fix $\varepsilon_{\max} \in (0^\circ, 90^\circ)$ and let $x_{\max} = \frac{1}{2}\cos\varepsilon_{\max}$.
1. *(Saddle formula up to $90^\circ$.)* On every compact subset $[a_0, a_2] \subset (0, 1)$, there exist $C, x_0 > 0$ (depending only on $a_0, a_2, \varepsilon_{\max}$) such that for all $a \in [a_0, a_2]$, all $0 \le \arg x \le \varepsilon_{\max}$, and all $0 < |x| \le x_0$,
   $$K = i P e^{-\pi i a} I(a/b) = T_{\mathrm{ker}}\cdot\bigl(1 + O(|x|)\bigr).$$
2. *(Uniform exponential decay up to $z = 1$.)* There exists $C = C(\varepsilon_{\max}) > 0$ such that for all $a \in [\frac{1}{2}, 1]$, all $0 < \varepsilon \le \varepsilon_{\max}$, and all $0 < |x| \le x_{\max}$,
   $$|K| = |i P e^{-\pi i a} I(a/b)| \le \frac{C(\varepsilon_{\max})}{\sqrt{|x|\sin\varepsilon}}\,\exp\!\left(-\frac{(2a - \frac{11}{12})\pi\sin\varepsilon}{2|x|}\right).$$
3. *(Strict monotonicity of $\operatorname{Re}(V_a(w_1) + \frac{\pi^2}{12})$, disjointness of growth regions, and exponential smallness of $p T K$.)*
   - (i) On $a \in (0, 1)$, $\frac{d}{da}\operatorname{Re}(V_a(w_1(a)) + \frac{\pi^2}{12}) = 2\pi\operatorname{Im} w_1(a) < 0$, so $\operatorname{Re}(V_a(w_1) + \frac{\pi^2}{12})$ decreases strictly from $+\frac{\pi^2}{60}$ ($a \to 0^+$) through $0$ at the unique root $a_c = 0.1073658418\dots$ to $-\frac{71\pi^2}{60}$ ($a \to 1^-$). Symmetrically, $\frac{d}{da}\operatorname{Re}(V(w_0(a)) + \frac{\pi^2}{12}) = 2\pi\operatorname{Im} w_0(a) > 0$ increases strictly from $-\frac{71\pi^2}{60}$ to $+\frac{\pi^2}{60}$.
   - (ii) Consequently $r_k(a, \varepsilon) < 0$ for all $(a, \varepsilon) \in [a_c, 1) \times [0^\circ, 90^\circ]$, and the two saddle-growth regions are strictly disjoint: $\{r_g \ge 0\} \cap \{r_k \ge 0\} = \emptyset$ on $(0, 1] \times (0^\circ, 90^\circ)$.
   - (iii) For every $(a, \varepsilon) \in (0, 1) \times (0^\circ, 90^\circ)$, $\operatorname{Re}(V_a(w_1) + \frac{\pi^2}{12}) < 4\pi^2(1 - a) + \cot\varepsilon\,\operatorname{Vol}(z)$ (settling v265 §5 item 3). In particular, for every $0 < a_0 < 1$ and $0 < \varepsilon_0 < \varepsilon_{\max} < 90^\circ$, there exist $C, c > 0$ such that $|p T K| \le C e^{-c\sin\varepsilon/|x|}$ uniformly on $[a_0, 1] \times [\varepsilon_0, \varepsilon_{\max}]$.

*Proof.* **(1)** Repeat v19 §4 and v26 §3 (Lemma V) on the horizontal contour $w = r + i\eta_1$ ($\eta_1 = \operatorname{Im} w_1 \in (-\pi, 0)$), replacing v19 Lemma B by Lemma P382 (3) (i)–(ii). Since v26 Lemma V gives $\operatorname{Re} V_a(r + i\eta_1) \le \operatorname{Re} V_a(w_1)$ for all $r \in \mathbb{R}$, we have $H_\tau(r + i\eta_1) - H_\tau(w_1) \le -c(a)\min((r - r_1)^2, |r - r_1|)$ for all $\tau = \tan\varepsilon \ge 0$, hence $\operatorname{Re}((V_a(w) - V_a(w_1))/t) \le -c(a)\cos\varepsilon_{\max}\min(d^2, d)/|t|$ uniformly on $[a_0, a_2] \times [0^\circ, \varepsilon_{\max}]$. For the contour move from $L = e^{i(\varepsilon/2 - 10^\circ)}\mathbb{R}$ to $w = r + i\eta_1$ ($\varepsilon > 0$; $\varepsilon = 0$ is v19 §4): the angle $\psi_L := \varepsilon/2 - 10^\circ \in [-10^\circ, 35^\circ]$ satisfies $\psi_L \in [-(90^\circ - \varepsilon - \delta), \varepsilon/2]$ (for $\varepsilon \ge 20^\circ$, $\psi_L \ge 0$; for $\varepsilon < 20^\circ$, $-(90^\circ - \varepsilon - \delta) \le -65^\circ < -10^\circ$), so the swept sectors between $\psi = 0$ and $\psi = \psi_L$ lie inside $S_\delta$ of Lemma P382 (3) (iv) and contain no poles of $1/\Phi_b$ (all poles have $\operatorname{Im} w < -\pi$ and $\arg w \in [-90^\circ, -(90^\circ - \varepsilon))$). On the arcs $w = \pm R e^{i\psi}$ between $0$ and $\psi_L$, $\varepsilon - 2\psi$ lies monotonically between $20^\circ$ and $\varepsilon$, so $\sin(\varepsilon - 2\psi) \ge \min(\sin\varepsilon, \sin 20^\circ) > 0$; thus the Gaussian factor in Lemma P382 (3) (iv) sends both arcs to $0$ as $R \to \infty$. Applying v19 Lemma L yields (1).

**(2)** Fix $a \in [\frac{1}{2}, 1]$ and $0 < \varepsilon \le \varepsilon_{\max}$. Because $\operatorname{Im} t = -2\pi|x|\cos\varepsilon < 0$, every pole $w = -i\pi(2l + 1) + t(k + \frac{1}{2})$ ($k, l \ge 0$) of $1/\Phi_b$ satisfies $\operatorname{Im} w \le -\pi - \pi|x|\cos\varepsilon < -\pi$. Hence the horizontal line $\Gamma_{-\pi} := \{r - i\pi : r \in \mathbb{R}\}$ lies strictly above all poles of $1/\Phi_b$, and the exact same arc estimate from Lemma P382 (3) (iv) (since $\arg(\pm R - i\pi) \to 0^-, \pi^+$ as $R \to \infty$) moves $L$ to $\Gamma_{-\pi}$ without crossing any pole.

We evaluate $V_a(r - i\pi^+) + \frac{\pi^2}{12}$ (approached from the strip $|\operatorname{Im} w| \le \pi$, where Lemma P382 (3) (i) holds):
$$Q_a(r - i\pi) = -\frac{(r - i\pi)^2}{2} - 2\pi i a(r - i\pi) = \left(-\frac{r^2}{2} + \frac{\pi^2}{2} - 2\pi^2 a\right) + i\pi(1 - 2a) r,$$
and $-e^{r - i(\pi - 0^+)} = e^r e^{+i 0^+}$.
- *Left half ($r \le 0$):* $\operatorname{Li}_2(e^r) \in (0, \frac{\pi^2}{6}]$ is real, so
  $$\operatorname{Im} V_a(r - i\pi^+) = \pi(1 - 2a) r \ge 0 \qquad (a \ge \tfrac{1}{2},\ r \le 0),$$
  $$\operatorname{Re}\!\left(V_a(r - i\pi^+) + \frac{\pi^2}{12}\right) = -\frac{r^2}{2} + \operatorname{Li}_2(e^r) + \left(\frac{7}{12} - 2a\right)\pi^2 \le -\frac{r^2}{2} + \left(\frac{3}{4} - 2a\right)\pi^2.$$
- *Right half ($r \ge 0$):* By Euler's inversion identity $\operatorname{Li}_2(e^r + i 0^+) = -\operatorname{Li}_2(e^{-r}) + \frac{\pi^2}{3} - \frac{r^2}{2} + i\pi r$ (since $-\frac{1}{2}(\log(-e^r - i0^+))^2 = -\frac{1}{2}(r - i\pi)^2 = -\frac{r^2}{2} + \frac{\pi^2}{2} + i\pi r$),
  $$\operatorname{Im} V_a(r - i\pi^+) = \pi(1 - 2a) r + \pi r = 2\pi(1 - a) r \ge 0 \qquad (a \le 1,\ r \ge 0),$$
  $$\operatorname{Re}\!\left(V_a(r - i\pi^+) + \frac{\pi^2}{12}\right) = -r^2 - \operatorname{Li}_2(e^{-r}) + \left(\frac{11}{12} - 2a\right)\pi^2 \le -\frac{r^2}{2} + \left(\frac{11}{12} - 2a\right)\pi^2.$$

Since $\frac{3}{4} < \frac{11}{12}$, both halves satisfy $\operatorname{Im} V_a(r - i\pi^+) \ge 0$ and $\operatorname{Re}(V_a(r - i\pi^+) + \frac{\pi^2}{12}) \le -\frac{r^2}{2} - (2a - \frac{11}{12})\pi^2$ for **all** $r \in \mathbb{R}$ and **all** $a \in [\frac{1}{2}, 1]$. By Lemma P382 (3) (i) and $|P/(2\pi b)| = \frac{|e^{t/6}|}{2\sqrt{2}\,\pi |x|} |e^{\pi^2/(12t)}| \le C'|x|^{-1}|e^{\pi^2/(12t)}|$,
$$|K| \le \frac{C''(\varepsilon_{\max})}{|x|} \int_{-\infty}^\infty \exp\!\left(\frac{-\cos\varepsilon\operatorname{Im} V_a + \sin\varepsilon\operatorname{Re}(V_a + \frac{\pi^2}{12})}{2\pi|x|}\right) dr$$
$$\le \frac{C''(\varepsilon_{\max})}{|x|}\exp\!\left(-\frac{(2a - \frac{11}{12})\pi\sin\varepsilon}{2|x|}\right)\int_{-\infty}^\infty e^{-\frac{r^2\sin\varepsilon}{4\pi|x|}}\, dr = \frac{2\pi C''(\varepsilon_{\max})}{\sqrt{|x|\sin\varepsilon}}\exp\!\left(-\frac{(2a - \frac{11}{12})\pi\sin\varepsilon}{2|x|}\right).$$

**(3)** *(i)* Since $V_a'(w_1(a)) = 0$ and $\partial_a V_a(w) = -2\pi i w$, the chain rule gives $\frac{d}{da}(V_a(w_1(a)) + \frac{\pi^2}{12}) = -2\pi i w_1(a)$, whose real part is $2\pi\operatorname{Im} w_1(a) < 0$ on $(0, 1)$. At $a \to 0^+$, $W_1 \to \varphi^{-1}$, $w_1 \to -\log\varphi$, and by Rogers' dilogarithm identity $\operatorname{Li}_2(-\varphi^{-1}) = -\frac{\pi^2}{15} + \frac{1}{2}(\log\varphi)^2$, so $V_0(w_1) + \frac{\pi^2}{12} = -\frac{1}{2}(\log\varphi)^2 + (-\frac{\pi^2}{15} + \frac{1}{2}(\log\varphi)^2) + \frac{\pi^2}{12} = +\frac{\pi^2}{60}$. At $a \to 1^-$, $w_1 \to \log\varphi - i\pi^+$, where the formula of part (2) with $\operatorname{Li}_2(\varphi^{-1}) = \frac{\pi^2}{10} - (\log\varphi)^2$ gives $\operatorname{Re}(V_1(\log\varphi - i\pi^+) + \frac{\pi^2}{12}) = -(\log\varphi)^2 - (\frac{\pi^2}{10} - (\log\varphi)^2) - \frac{13}{12}\pi^2 = -\frac{71\pi^2}{60}$. The growing saddle satisfies $W_0(a) = \overline{W_1(1 - a)}$ and $\partial_a V(w) = -2\pi i w$, giving $\frac{d}{da}\operatorname{Re}(V(w_0(a)) + \frac{\pi^2}{12}) = 2\pi\operatorname{Im} w_0(a) > 0$, increasing strictly from $-\frac{71\pi^2}{60}$ ($a \to 0^+$) to $+\frac{\pi^2}{60}$ ($a \to 1^-$).

*(ii)* For $a \ge a_c$, $\operatorname{Re}(V_a(w_1) + \frac{\pi^2}{12}) \le 0$ and $\operatorname{Vol}(z) > 0$ (on $(0, 1)$), so $r_k(a, \varepsilon) < 0$ for all $\varepsilon \in [0^\circ, 90^\circ]$ (except at $a = a_c, \varepsilon = 90^\circ$ where $r_k = 0$; on $[a_c, 1) \times [0^\circ, 90^\circ)$, $r_k < 0$ strictly). If $r_k(a, \varepsilon) \ge 0$ for some $(a, \varepsilon) \in (0, 1) \times (0^\circ, 90^\circ)$, then $a < a_c < 0.11$ and $\cot\varepsilon\,\operatorname{Vol}(z) \le \operatorname{Re}(V_a(w_1) + \frac{\pi^2}{12}) < \frac{\pi^2}{60}$, whence
$$r_g(a, \varepsilon) = \sin\varepsilon\Bigl(\cot\varepsilon\,\operatorname{Vol}(z) + \operatorname{Re}\bigl(V(w_0(a)) + \tfrac{\pi^2}{12}\bigr)\Bigr) < \sin\varepsilon\Bigl(\tfrac{\pi^2}{60} + \operatorname{Re}\bigl(V(w_0(0.11)) + \tfrac{\pi^2}{12}\bigr)\Bigr) < -9.4\sin\varepsilon < 0.$$
At $a = 1$, $r_k(1, \varepsilon) = -\frac{71\pi^2}{60}\sin\varepsilon < 0$. Hence $\{r_g \ge 0\} \cap \{r_k \ge 0\} = \emptyset$.

*(iii)* If $a \ge a_c$, then $\operatorname{Re}(V_a(w_1) + \frac{\pi^2}{12}) \le 0 < 4\pi^2(1 - a) + \cot\varepsilon\,\operatorname{Vol}(z)$; if $0 < a < a_c < 0.11$, then $\operatorname{Re}(V_a(w_1) + \frac{\pi^2}{12}) < \frac{\pi^2}{60} < 4\pi^2(1 - 0.11) < 4\pi^2(1 - a)$. Combining part (1) on $[a_0, \frac{1}{2}]$ (where $|p T| = e^{-2\pi(1-a)\sin\varepsilon/|x|}$ adds $-4\pi^2(1-a)\sin\varepsilon$ to $r_k(a, \varepsilon)$) with part (2) on $[\frac{1}{2}, 1]$ (where $|p T| \le 1$ and $|K| \le C(|x|\sin\varepsilon)^{-1/2} e^{-\frac{\pi}{24}\sin\varepsilon/|x|}$) yields $|p T K| \le C e^{-c\sin\varepsilon/|x|}$ uniformly on $[a_0, 1] \times [\varepsilon_0, \varepsilon_{\max}]$. $\square$

---

## 3. Pure-paper five-piece contour for $0 < a \le 0.14$ and all $0 \le \varepsilon < 90^\circ$

Fix $\theta := 150^\circ$, $d := e^{i\cdot 150^\circ} = -\frac{\sqrt{3}}{2} + \frac{i}{2}$, so $d^2 = e^{-i\cdot 60^\circ} = \frac{1}{2} - i\frac{\sqrt{3}}{2}$. For each $a \in (0, 0.14]$ and $\varepsilon \in [0^\circ, 90^\circ)$, let $s_{\mathrm{top}} := 2(\pi - \eta_0(a)) > 0$, $s_{\mathrm{bot}} := -2\eta_0(a) < 0$, $w_{\mathrm{top}} := w_0(a) + s_{\mathrm{top}} d = r_{\mathrm{top}} + i\pi$ (with $r_{\mathrm{top}} = r_0(a) - \sqrt{3}(\pi - \eta_0(a))$), $w_{\mathrm{bot}} := w_0(a) + s_{\mathrm{bot}} d = r_{\mathrm{bot}} > 0$ (with $r_{\mathrm{bot}} = r_0(a) + \sqrt{3}\,\eta_0(a)$), $r_U := -\pi\tan\varepsilon \le 0$, and $U := r_U + 2\pi i = i\pi + (\pi/\cos\varepsilon)\, i e^{i\varepsilon}$.

Define the five-piece contour $C_{a, \varepsilon}$ from left to right:
- **$C_1$ (left horizontal ray):** $w = r + 2\pi i$, $r$ from $-\infty$ to $r_U$;
- **$C_2$ (ray of zeros):** $w = i\pi + u\cdot i e^{i\varepsilon}$, $u$ from $\pi/\cos\varepsilon$ down to $0$;
- **$C_3$ (top strip edge):** $w = r + i\pi^-$, $r$ from $0$ to $r_{\mathrm{top}}$;
- **$C_4$ (saddle line):** $w = w_0(a) + s d$, $s$ from $s_{\mathrm{top}}$ down to $s_{\mathrm{bot}}$;
- **$C_5$ (positive real axis):** $w = r$, $r$ from $r_{\mathrm{bot}}$ to $+\infty$.

**Lemma P383 (proved).**
For every $a \in (0, 0.14]$ and every $\varepsilon \in [0^\circ, 90^\circ)$:
1. $r_{\mathrm{top}} > 0.02 > 0$, $r_{\mathrm{bot}} > 5.4$, and $C_{a,\varepsilon}$ lies in $\{0 \le \operatorname{Im} w \le 2\pi\}$; every point of $C_{a,\varepsilon}$ with $\operatorname{Im} w \ge \pi$ satisfies $\operatorname{Re}(e^{-i\varepsilon}(w - i\pi)) \le 0$ (strictly on $C_1 \setminus \{U\}$, equality on $C_2$, and $w \in C_3$ lies on $\operatorname{Im} w = \pi^-$ in the closed strip).
2. For every $a_0 \in (0, 0.14]$, there exists a constant $c(a_0) > 0$ (independent of $\varepsilon \in [0^\circ, 90^\circ)$ and $a \in [a_0, 0.14]$) such that for all $a \in [a_0, 0.14]$, all $\varepsilon \in [0^\circ, 90^\circ)$, and all $w \in C_{a,\varepsilon}$,
   $$\operatorname{Im}\bigl(e^{-i\varepsilon} D(w)\bigr) \ge c(a_0)\,\min\bigl(|w - w_0|^2,\ |w - w_0|\bigr).$$

*Proof.* First observe that both $r_0(a) = \operatorname{Re} w_0(a)$ and $\eta_0(a) = \operatorname{Im} w_0(a)$ are **strictly decreasing** on $(0, 1)$. Indeed, differentiating $W_0(1 + W_0) = e^{-2\pi i a}$ gives $w_0'(a) = -2\pi i\frac{1 + W_0}{1 + 2 W_0}$. With $R := |W_0|$ and $2\operatorname{Re} W_0 = R^{-2} - 1 - R^2$ (from $|W_0(1 + W_0)| = 1$),
$$\operatorname{Re}\frac{1 + W_0}{1 + 2 W_0} = \frac{1 + 3\operatorname{Re} W_0 + 2 R^2}{|1 + 2 W_0|^2} = \frac{3 R^{-2} + R^2 - 1}{2|1 + 2 W_0|^2} > 0, \qquad \operatorname{Im}\frac{1 + W_0}{1 + 2 W_0} = -\frac{\operatorname{Im} W_0}{|1 + 2 W_0|^2} < 0$$
(using $3 R^{-2} + R^2 \ge 2\sqrt{3} > 1$). Hence $r_0'(a) = 2\pi\operatorname{Im}\frac{1 + W_0}{1 + 2 W_0} < 0$ and $\eta_0'(a) = -2\pi\operatorname{Re}\frac{1 + W_0}{1 + 2 W_0} < 0$.

At $a = 0.14$, direct evaluation gives $r_0(0.14) = 0.446162\dots > 0.446$ and $\pi - \eta_0(0.14) = 0.245272\dots < 0.246$. Hence for all $a \in (0, 0.14]$:
$$r_0(a) \in (0.446, \log\varphi), \qquad \pi - \eta_0(a) \in (0, 0.246), \qquad r_{\mathrm{top}} = r_0 - \sqrt{3}(\pi - \eta_0) > 0.020, \qquad r_{\mathrm{bot}} > 5.4,$$
establishing (1) (on $C_2$, $\operatorname{Re}(e^{-i\varepsilon}(w - i\pi)) = \operatorname{Re}(i u) = 0$; on $C_1$, $\operatorname{Re}(e^{-i\varepsilon}(r + i\pi)) = \cos\varepsilon\,(r + \pi\tan\varepsilon) \le 0$).

We now bound $\operatorname{Im}(e^{-i\varepsilon} D) = \cos\varepsilon\operatorname{Im} D - \sin\varepsilon\operatorname{Re} D$ piece by piece.

- **Piece $C_4$ (the entire line $w = w_0 + s d$, $s \in [s_{\mathrm{bot}}, s_{\mathrm{top}}]$).** Every $w = u + i v \in C_4$ has $u \ge r_{\mathrm{top}} > 0$ and $v \in [0, \pi]$. Write $\zeta := e^w$ ($|\zeta| = e^u > 1$, $\operatorname{Im}\zeta = e^u\sin v \ge 0$) and $-V''(w) = \frac{1 + 2\zeta}{1 + \zeta} = \alpha - i\beta$:
  $$\alpha = \operatorname{Re}\frac{1 + 2\zeta}{1 + \zeta} = \frac{3}{2} + \frac{e^{2u} - 1}{2|1 + \zeta|^2} > \frac{3}{2}, \qquad \beta = -\operatorname{Im}\frac{1 + 2\zeta}{1 + \zeta} = \frac{e^u\sin v}{|1 + \zeta|^2} \ge 0.$$
  Multiplying $V''(w) = -\alpha + i\beta$ by $d^2 = \frac{1}{2} - i\frac{\sqrt{3}}{2}$ gives
  $$\operatorname{Im}\bigl(d^2 V''(w)\bigr) = \frac{\sqrt{3}}{2}\alpha + \frac{1}{2}\beta > \frac{3\sqrt{3}}{4} > 1.29, \qquad \operatorname{Re}\bigl(d^2 V''(w)\bigr) = -\frac{1}{2}\alpha + \frac{\sqrt{3}}{2}\beta = -\frac{\alpha}{2}\!\left(1 - \sqrt{3}\,\frac{\beta}{\alpha}\right).$$
  *[Check instance, 26 Dec 2026: β as defined here is ≤ 0, not ≥ 0, since Im ζ ≥ 0; the argument goes through with |β|, giving Im D ≥ 0.44s² and Re D ≤ −0.37s². See the check note, correction (i).]* We bound $\beta/\alpha$ separately on the upper and lower segments of $C_4$:
  - *For $s \in [0, s_{\mathrm{top}}]$:* Parameterize $s = t s_{\mathrm{top}}$ ($t \in [0, 1]$). Dropping $\frac{3}{2}|1 + \zeta|^2 \ge 0$ in $\alpha$ gives
    $$\frac{\beta}{\alpha} < \frac{2 e^u\sin v}{e^{2u} - 1} = \frac{\sin v}{\sinh u} \le \frac{\pi - v}{u} = \frac{(1 - t)(\pi - \eta_0)}{(1 - t) r_0 + t r_{\mathrm{top}}} \le \frac{\pi - \eta_0(a)}{r_0(a)} \le \frac{\pi - \eta_0(0.14)}{r_0(0.14)} = 0.54974 < 0.55.$$
  - *For $s \in [s_{\mathrm{bot}}, 0]$:* Here $u \ge r_0(a) \ge r_0(0.14)$, so $|\zeta| \ge R_0 := e^{r_0(0.14)} = 1.5623$. The Möbius map $\zeta \mapsto \frac{1 + 2\zeta}{1 + \zeta}$ maps $\{|\zeta| \ge R_0\}$ onto the disc with real diameter $[\frac{2R_0 + 1}{R_0 + 1}, \frac{2R_0 - 1}{R_0 - 1}]$ (center $2 + \frac{1}{R_0^2 - 1}$, radius $\frac{R_0}{R_0^2 - 1}$), so $\sin\arg(\alpha + i\beta) \le \frac{R_0}{2 R_0^2 - 1}$, giving $\frac{\beta}{\alpha} \le \frac{R_0}{\sqrt{(2 R_0^2 - 1)^2 - R_0^2}} = 0.4397 < 0.55$.

  Hence on **all** of $C_4$, $\operatorname{Re}(d^2 V''(w)) \le -\frac{3}{4}(1 - 0.55\sqrt{3}) < -0.035$. By $D(w_0 + s d) = \int_0^s (s - \sigma) d^2 V''(w_0 + \sigma d)\, d\sigma$, we obtain uniformly for all $a \in (0, 0.14]$ and $w = w_0 + s d \in C_4$:
  $$\operatorname{Im} D(w) \ge 0.64\, s^2, \qquad \operatorname{Re} D(w) \le -0.017\, s^2,$$
  whence $\operatorname{Im}(e^{-i\varepsilon} D(w)) \ge 0.017(\cos\varepsilon + \sin\varepsilon) s^2 \ge 0.017\min(|w - w_0|^2, |w - w_0|)$.

- **Piece $C_3$ (top strip edge $w = r + i\pi^-$, $r \in [0, r_{\mathrm{top}}]$).** From Euler's inversion $\operatorname{Li}_2(e^r - i 0^+) = -\operatorname{Li}_2(e^{-r}) + \frac{\pi^2}{3} - \frac{r^2}{2} - i\pi r$ ($r > 0$),
  $$\operatorname{Im} V(r + i\pi^-) = -2\pi a r, \qquad \operatorname{Re} V(r + i\pi^-) = -r^2 - \operatorname{Li}_2(e^{-r}) + \left(2a - \frac{7}{6}\right)\pi^2.$$
  Thus $\operatorname{Im} V(r + i\pi^-)$ decreases strictly in $r$, while $\frac{d}{dr}\operatorname{Re} V(r + i\pi^-) = -r - \log(e^r - 1) > 0$ on $(0, \log\varphi) \supset (0, r_{\mathrm{top}}]$. Consequently, for every $r \in [0, r_{\mathrm{top}}]$,
  $$\operatorname{Im} D(r + i\pi^-) \ge \operatorname{Im} D(w_{\mathrm{top}}) \ge 0.64\, s_{\mathrm{top}}^2, \qquad \operatorname{Re} D(r + i\pi^-) \le \operatorname{Re} D(w_{\mathrm{top}}) \le -0.017\, s_{\mathrm{top}}^2.$$
  Since $|w - w_0| \le |i\pi - w_0| < 1$ on $C_3$, $\operatorname{Im}(e^{-i\varepsilon} D(w)) \ge 0.017\, s_{\mathrm{top}}^2\,\min(|w - w_0|^2, |w - w_0|)$, and $s_{\mathrm{top}} = 2(\pi - \eta_0(a)) \ge 2(\pi - \eta_0(a_0)) > 0$ on $[a_0, 0.14]$.

- **Piece $C_2$ (ray of zeros $w = i\pi + i u e^{i\varepsilon}$, $u \in [0, \pi/\cos\varepsilon]$).** Direct expansion of $Q(w) = -\frac{1}{2} w^2 + 2\pi i(1 - a) w$ gives
  $$Q(i\pi + i u e^{i\varepsilon}) - Q(i\pi) = \tfrac{1}{2} u^2 e^{2i\varepsilon} - \pi(1 - 2a) u e^{i\varepsilon},$$
  so multiplying by $e^{-i\varepsilon}$ annihilates the linear term from the imaginary part:
  $$\operatorname{Im}\Bigl(e^{-i\varepsilon}\bigl(Q(w) - Q(i\pi)\bigr)\Bigr) = \tfrac{1}{2} u^2\sin\varepsilon.$$
  For the dilogarithm term, $-e^w = r e^{i\theta_u}$ with $r = e^{-u\sin\varepsilon} \in (0, 1]$ and $\theta_u = u\cos\varepsilon \in [0, \pi]$. On this region $\operatorname{Im}\operatorname{Li}_2(r e^{i\theta_u}) \ge 0$ (vanishes at $\theta_u = 0, \pi$; derivative $-\log|1 - r e^{i\theta_u}|$ changes sign once from $+$ to $-$ at $\cos\theta_u = r/2$; v19 §5) and $\operatorname{Re}\operatorname{Li}_2(r e^{i\theta_u}) \le \operatorname{Li}_2(1) = \frac{\pi^2}{6}$. Hence
  $$\operatorname{Im}\Bigl(e^{-i\varepsilon}\bigl(\operatorname{Li}_2(-e^w) - \operatorname{Li}_2(1)\bigr)\Bigr) = \cos\varepsilon\,\operatorname{Im}\operatorname{Li}_2(-e^w) + \sin\varepsilon\,\bigl(\tfrac{\pi^2}{6} - \operatorname{Re}\operatorname{Li}_2(-e^w)\bigr) \ge 0.$$
  At the endpoint $w = i\pi$: $\operatorname{Im} D(i\pi) = \operatorname{Vol}(z) > 0$, while $\operatorname{Re} D(i\pi)|_{a = 0} = -\frac{4\pi^2}{3} - (-\frac{19\pi^2}{15}) = -\frac{\pi^2}{15}$ and $\frac{d}{da}\operatorname{Re} D(i\pi) = 2\pi^2 - 2\pi\eta_0(a) \in (0, 2\pi \cdot 0.246)$ on $[0, 0.14]$, giving $\operatorname{Re} D(i\pi) \le -\frac{\pi^2}{15} + 0.14 \cdot 2\pi(0.246) < -0.44$. Therefore, for all $u \in [0, \pi/\cos\varepsilon]$,
  $$\operatorname{Im}\bigl(e^{-i\varepsilon} D(w)\bigr) \ge \cos\varepsilon\,\operatorname{Vol}(z) + \bigl(0.44 + \tfrac{1}{2} u^2\bigr)\sin\varepsilon.$$
  Since $|w - w_0| \le |i\pi - w_0| + u \le 1 + u$: for $\varepsilon \le 60^\circ$, $1 + u \le 1 + 2\pi < 7.3$, so the quotient by $|w - w_0|$ is at least $\min(\operatorname{Vol}(z), 0.44)/7.3$; for $\varepsilon \ge 60^\circ$, $(0.44 + \frac{1}{2} u^2)/(1 + u) \ge \sqrt{1.88} - 1 > 0.37$, so the quotient is at least $0.37\sin 60^\circ > 0.32$. Both are uniformly bounded below on $[a_0, 0.14]$.

- **Piece $C_1$ (left horizontal ray $w = r + 2\pi i$, $r \le r_U = -\pi\tan\varepsilon$).** At $U = r_U + 2\pi i$ ($u = \pi/\cos\varepsilon$ on $C_2$), the $C_2$ bound gives
  $$\operatorname{Im}\bigl(e^{-i\varepsilon} D(U)\bigr) \ge \cos\varepsilon\,\operatorname{Vol}(z) + \left(0.44 + \frac{\pi^2}{2\cos^2\varepsilon}\right)\sin\varepsilon \ge \cos\varepsilon\,\operatorname{Vol}(z) + 5.37\sin\varepsilon.$$
  Going left along $w = r + 2\pi i$ ($e^w = e^r > 0$, $\arg(1 + e^r) = 0$),
  $$-\frac{d}{dr}\operatorname{Im}\bigl(e^{-i\varepsilon} D(r + 2\pi i)\bigr) = 2\pi a\cos\varepsilon + \sin\varepsilon\,\bigl(-r - \log(1 + e^r)\bigr).$$
  The function $-r - \log(1 + e^r)$ is strictly positive for $r < -\log\varphi$ (and $\ge 1 - \log(1 + e^{-1}) > 0.68$ for $r \le -1$), while on $[-\log\varphi, r_U]$ (nonempty only when $r_U > -\log\varphi$) its integral is at least $-(\log\varphi)(\log 2) > -0.34$. Thus $\operatorname{Im}(e^{-i\varepsilon} D(r + 2\pi i)) \ge \cos\varepsilon\,\operatorname{Vol}(z) + 5.03\sin\varepsilon$ on $[\min(r_U, -1), r_U]$ (where $|w - w_0| \le 4.5$) and grows at linear rate $\ge 2\pi a\cos\varepsilon + 0.68\sin\varepsilon$ for $r \le \min(r_U, -1)$, yielding a uniform positive lower bound on $\operatorname{Im}(e^{-i\varepsilon} D)/|w - w_0|$ on $[a_0, 0.14]$.

- **Piece $C_5$ (positive real axis $w = r \ge r_{\mathrm{bot}} > 5.4$).** Here $\operatorname{Im} V'(r) = 2\pi(1 - a) \ge 2\pi(0.86) > 5.4$ and $-\operatorname{Re} V'(r) = r + \log(1 + e^r) > 2r > 10$, while at $r_{\mathrm{bot}}$ we have $\operatorname{Im}(e^{-i\varepsilon} D(r_{\mathrm{bot}})) \ge 0.017\, s_{\mathrm{bot}}^2 > 0.5$. Thus $\operatorname{Im}(e^{-i\varepsilon} D(r))$ grows at rate $\ge 5.4$ along $C_5$.

Taking the minimum over the five pieces completes the proof. $\square$

---

## 4. Pure-paper horizontal-line contour for $0.14 \le a \le 1$ and $60^\circ \le \varepsilon < 90^\circ$

For $a \in [0.14, 1]$, let $H_a := \{r + i\eta_0(a) : r \in \mathbb{R}\}$ be the single horizontal line through the growing saddle $w_0(a) = r_0(a) + i\eta_0(a)$ (at $a = 1$, $\eta_0(1) = 0$ and $H_1 = \mathbb{R}$). Since $\eta_0(a) \in [0, \eta_0(0.14)]$ with $\pi - \eta_0(0.14) > 0.245$, the entire line $H_a$ lies strictly inside the strip $|\operatorname{Im} w| \le \pi - 0.245$.

**Lemma P384 (proved).**
There exists an absolute constant $c_0 > 0$ such that for every $a \in [0.14, 1]$, every $\varepsilon \in [60^\circ, 90^\circ]$, and every $w = r + i\eta_0(a) \in H_a$,
$$\operatorname{Im}\bigl(e^{-i\varepsilon} D(w)\bigr) \ge c_0\,\min\bigl(|w - w_0|^2,\ |w - w_0|\bigr).$$

*Proof.* By the window lemma (`v269` Lemma P364 (a)) applied to $[60^\circ, 90^\circ]$, it suffices to prove the inequality at the two endpoints $\varepsilon = 90^\circ$ and $\varepsilon = 60^\circ$. Put $\lambda := e^{r - r_0} > 0$, $W_0 = u + i v$ ($u \in \mathbb{R}$, $v \ge 0$), $x := |W_0|^2 = R^2 \in [\varphi^{-2}, \varphi^2]$, and $Z(\lambda) := \frac{\lambda(1 + \lambda W_0)}{1 + W_0}$ (so $Z(1) = 1$). Since $|W_0(1 + W_0)| = 1$ gives $2u = x^{-1} - 1 - x$ and $v^2 = x - u^2 = -\frac{(x^2 - 3x + 1)(x^2 + x + 1)}{4x^2}$, direct differentiation along $H_a$ yields
$$f_\varepsilon(r) := \frac{d}{dr}\operatorname{Im}\bigl(e^{-i\varepsilon} D(r + i\eta_0)\bigr) = \sin\varepsilon\,\log|Z(\lambda)| + \cos\varepsilon\,\bigl(\arg(1 + W_0) - \arg(1 + \lambda W_0)\bigr),$$
with $f_\varepsilon(r_0) = 0$ and derivative
$$|1 + \lambda W_0|^2\, f_\varepsilon'(r) = \sin\varepsilon\,\bigl(2x\lambda^2 + (3u - v\cot\varepsilon)\lambda + 1\bigr) =: \sin\varepsilon\cdot h_\varepsilon(\lambda).$$

- **Endpoint $\varepsilon = 90^\circ$.** Here $f_{90^\circ}(r) = \log|Z(\lambda)|$. Expanding $|Z(\lambda)|^2 = \lambda^2 x(1 + 2\lambda u + \lambda^2 x)$ with $2u = x^{-1} - 1 - x$ gives the exact Cassini identity
  $$|Z(\lambda)|^2 = \lambda^2\bigl(\lambda + (1 - \lambda) x(1 - \lambda x)\bigr).$$
  For $\lambda \in (0, 1)$, maximizing $x(1 - \lambda x) \le \frac{1}{4\lambda}$ gives $|Z(\lambda)|^2 \le \frac{\lambda(4\lambda^2 - \lambda + 1)}{4} = 1 - \frac{(1 - \lambda)(4\lambda^2 + 3\lambda + 4)}{4} < 1$, so $f_{90^\circ}(r) < 0$ on $(-\infty, r_0)$. For $\lambda > 1$, $h_{90^\circ}(1) = 2x + 3u + 1 = \frac{x^2 - x + 3}{2x} > 0$ and $h_{90^\circ}'(1) = 4x + 3u = \frac{5x^2 - 3x + 3}{2x} > 0$, so $h_{90^\circ}(\lambda) > 0$ on $[1, \infty)$ and $f_{90^\circ}(r) > 0$ on $(r_0, \infty)$. (This also gives an elementary proof of v26 Lemma V.)

- **Endpoint $\varepsilon = 60^\circ$.** Put $h(\lambda) := h_{60^\circ}(\lambda) = 2x\lambda^2 + (3u - \frac{v}{\sqrt{3}})\lambda + 1$.
  1. *No roots $\ge 1$:* We have $h(1) = \frac{x^2 - x + 3}{2x} - \frac{v}{\sqrt{3}}$ and $h'(1) = \frac{5x^2 - 3x + 3}{2x} - \frac{v}{\sqrt{3}}$. Both are strictly positive for all $x \in [\varphi^{-2}, \varphi^2]$ by the exact sum-of-squares identities
     $$3(x^2 - x + 3)^2 - 4x^2 v^2 = 4(x^2 - x + 1)^2 + 8(x - \tfrac{3}{4})^2 + \tfrac{39}{2} > 0,$$
     $$3(5x^2 - 3x + 3)^2 - 4x^2 v^2 = 4(4x^2 - 3x + 2)^2 + 12(x^2 + \tfrac{1}{6} x)^2 + \tfrac{47}{3}(x - \tfrac{12}{47})^2 + \tfrac{516}{47} > 0.$$
     Since $h$ is convex, $h(\lambda) > 0$ for all $\lambda \ge 1$; thus $f_{60^\circ}(r) > 0$ for all $r > r_0$.
  2. *Negativity on $(0, 1)$:* If the discriminant $\Delta(a) := (3u - \frac{v}{\sqrt{3}})^2 - 8x < 0$ or $3u - \frac{v}{\sqrt{3}} \ge 0$, then $h(\lambda) > 0$ for all $\lambda > 0$, so $f_{60^\circ}(r) < 0$ on $(-\infty, r_0)$ immediately. *[Check instance: the first claim of this parenthesis is false (at a = ½ the coefficient is −2) and is not used; see correction (ii).]* (In fact $3u - \frac{v}{\sqrt{3}} \ge 0$ whenever $x \le 1$, i.e. $a \ge \frac{1}{2}$, because $h(\lambda) > 0$ on $[1, \infty)$ and $u \ge -\frac{1}{2}$; more directly $\Delta(a) \ge 0$ with $3u - \frac{v}{\sqrt{3}} < 0$ forces $a \in (0, a_{\mathrm{conv}}]$ with $a_{\mathrm{conv}} \approx 0.314$ and $x > 1$.) Whenever $\Delta(a) \ge 0$ and $3u - \frac{v}{\sqrt{3}} < 0$, $h(\lambda)$ has two positive roots $0 < \lambda_1(a) \le \lambda_2(a) < 1$ with $\lambda_1\lambda_2 = \frac{1}{2x}$ (hence $\lambda_1 \le \frac{1}{\sqrt{2x}}$), so $f_{60^\circ}$ attains its unique maximum on $(0, 1)$ at $\lambda = \lambda_1(a)$.
  3. *Strict monotonicity of $f_{60^\circ}(\lambda_1(a))$:* By the envelope theorem ($\partial_\lambda f_{60^\circ}|_{\lambda_1} = 0$) and $W_0'(a) = -\frac{2\pi i W_0(1 + W_0)}{1 + 2 W_0}$,
     $$\frac{d}{da} f_{60^\circ}(\lambda_1(a)) = -\operatorname{Im}\!\left(e^{-i\cdot 60^\circ}\,\frac{2\pi i(1 - \lambda_1) W_0}{(1 + \lambda_1 W_0)(1 + 2 W_0)}\right) = -2\pi(1 - \lambda_1)\,\frac{\operatorname{Re}\bigl(e^{i\cdot 60^\circ} Q\bigr)}{|Q|^2},$$
     where $Q := (1 + \lambda_1 W_0)(2 + W_0^{-1})$. At $\lambda_1$, $f_{60^\circ}'(r) = 0$ states $\operatorname{Im}\bigl(e^{-i\cdot 60^\circ}\frac{1 + 2\lambda_1 W_0}{1 + \lambda_1 W_0}\bigr) = 0$, so $\frac{1 + 2\lambda_1 W_0}{1 + \lambda_1 W_0} = \kappa e^{i\cdot 60^\circ}$ for a real scalar $\kappa$. Since $\operatorname{Im}\frac{1 + 2\lambda_1 W_0}{1 + \lambda_1 W_0} = \frac{\lambda_1 v}{|1 + \lambda_1 W_0|^2} > 0$ and $\operatorname{Im}(e^{i\cdot 60^\circ}) = \frac{\sqrt{3}}{2} > 0$, we have $\kappa > 0$. Substituting $e^{i\cdot 60^\circ}(1 + \lambda_1 W_0) = \kappa^{-1}(1 + 2\lambda_1 W_0)$ yields
     $$\kappa\,\operatorname{Re}\bigl(e^{i\cdot 60^\circ} Q\bigr) = \operatorname{Re}\bigl((1 + 2\lambda_1 W_0)(2 + W_0^{-1})\bigr) = 2 + 2\lambda_1 + 4\lambda_1 u + \frac{u}{x} = \frac{2(x^2 - 1)}{x}\bigl(\lambda_*(x) - \lambda_1\bigr),$$
     where $\lambda_*(x) := \frac{3x^2 - x + 1}{4x(x^2 - 1)} > 0$ (for $x > 1$). We verify $\lambda_1 < \lambda_*(x)$ for all $x \in (1, \varphi^2)$ with $\Delta \ge 0$ in two overlapping intervals:
     - *For $1 < x \le \frac{37}{20} = 1.85$:* Setting $x = \frac{1 + \frac{37}{20}\tau}{1 + \tau}$ ($\tau \ge 0$), the numerator of $(3x^2 - x + 1)^2 - 8x(x^2 - 1)^2$ has all six coefficients in $\tau$ strictly positive ($9, 70.5, 199.9475, 245.96225, 112.8998\dots, 1.8354\dots$), hence $\lambda_1 \le \frac{1}{\sqrt{2x}} < \lambda_*(x)$.
     - *For $x \ge \frac{37}{20} = 1.85$:* Using the exact algebraic identity $2x\lambda_*^2 + 3u\lambda_* + 1 = \frac{x^2 - x + 3}{2(x^2 - 1)^2}\, v^2$, we have $h(\lambda_*) < 0 \iff 2\sqrt{3}\, x(x^2 - x + 3) v < (x^2 - 1)(3x^2 - x + 1) \iff p_1(x) > 0$, where $p_1(x) := (x^2 - 1)^2(3x^2 - x + 1)^2 - 3(x^2 - x + 3)^2\cdot 4x^2 v^2$. Expanding $p_1(\frac{37}{20} + t)$ gives a degree-8 polynomial in $t$ with all nine coefficients strictly positive ($76.8795\dots, 2125.41\dots, \dots, 12$), so $p_1(x) > 0$ and $h(\lambda_*) < 0$ for all $x \ge 1.85$. Because $h(0) = 1 > 0$ and $h$ is convex, $h(\lambda_*) < 0$ forces $\lambda_1 < \lambda_*(x) < \lambda_2$.

     Therefore $\frac{d}{da} f_{60^\circ}(\lambda_1(a)) < 0$ on the entire interval where $\Delta(a) \ge 0$, so for every $a \in [0.14, 1]$ with $\Delta(a) \ge 0$,
     $$f_{60^\circ}(\lambda_1(a)) \le f_{60^\circ}(\lambda_1(0.14)) = -0.0119633\dots < 0.$$
     Hence $f_{60^\circ}(r) < 0$ on $(-\infty, r_0)$ and $f_{60^\circ}(r) > 0$ on $(r_0, \infty)$ for **all** $a \in [0.14, 1]$.

- **Uniformity on $[0.14, 1]$.** For both $\varepsilon \in \{60^\circ, 90^\circ\}$ and every $a \in [0.14, 1]$, the continuous function $\Phi_\varepsilon(a, s) := \operatorname{Im}(e^{-i\varepsilon} D(w_0(a) + s))/\min(s^2, |s|)$ ($s \ne 0$) is strictly positive for all $s \ne 0$, has strictly positive limit $\frac{1}{2} f_\varepsilon'(r_0) = \frac{\sin\varepsilon}{2|1 + W_0|^2} h_\varepsilon(1) > 0$ as $s \to 0$, and tends to $+\infty$ (like $\frac{1}{2}\sin\varepsilon\,|s|$) as $|s| \to \infty$ uniformly in $a \in [0.14, 1]$. By compactness of $[0.14, 1]$, $c_0 := \inf_{[0.14, 1] \times \mathbb{R}} \min(\Phi_{60^\circ}, \Phi_{90^\circ}) > 0$ (numerically $c_0 \ge 0.24$) *[check instance: c₀ = 0.2388, at a = 0.14, ε = 60°]*. Lemma P364 (a) extends the bound to all $\varepsilon \in [60^\circ, 90^\circ]$. $\square$

---

## 5. The growing integral $G$ for all $0 < a \le 1$ and all $0 \le \arg x < 90^\circ$

**Theorem 314 (proved, given Lemmas P382–P384, v19 Lemma L, v22 Theorem 13 (a), and v267–v270 Theorems 299–302).**
For every $a_0 \in (0, 1)$ and every $\varepsilon_{\max} \in (0^\circ, 90^\circ)$, there exist $C, x_0 > 0$ (depending only on $a_0, \varepsilon_{\max}$) such that for all $a \in [a_0, 1]$, all $0 \le \arg x \le \varepsilon_{\max}$, and all $0 < |x| \le x_0$,
$$\left|\frac{G}{T_{\mathrm{grow}}} - 1\right| \le C\,|x|,$$
where $G = -i P e^{-\pi i a} I((a - 1)/b)$ (at $a = 1$, $G = i P I(0)$ and $W_0(1) = \varphi^{-1}$).

*Proof.* Partition $[a_0, 1] \times [0^\circ, \varepsilon_{\max}]$ into three overlapping pieces:
1. *$a \in [a_0, 0.14]$ and $\varepsilon \in [0^\circ, \varepsilon_{\max}]$:* Apply v19 Lemma L on the five-piece contour $C_{a,\varepsilon}$ of Lemma P383. Condition (L1) holds uniformly by Lemma P383 (2) (giving $H_\tau - H_\tau(w_0) \le -c(a_0)\min(d^2, d)$). For (L2): on $C_3, C_4, C_5$ ($|\operatorname{Im} w| \le \pi$), Lemma P382 (3) (i) bounds $1/|\Phi_b|$; near $w_0$, $\pi - \eta_0(a) \ge \pi - \eta_0(a_0) > 0$ uniformly on $[a_0, 0.14]$, so Lemma P382 (3) (ii) gives $1/\Phi_b = e^{\operatorname{Li}_2(-e^w)/t}(1 + O(|t|))$ on $|w - w_0| \le \frac{1}{2}(\pi - \eta_0(a_0))$; on $C_1, C_2$ ($\pi \le \operatorname{Im} w \le 2\pi$ and $\operatorname{Re}(e^{-i\varepsilon}(w - i\pi)) \le 0$), Lemma P382 (3) (iii) gives $1/|\Phi_b| \le 2 C |e^{\operatorname{Li}_2(-e^w)/t}|$. Moving the contour from $L$ to $C_{a,\varepsilon}$ crosses no poles of $1/\Phi_b$ (all lie in $\operatorname{Im} w < -\pi$ while $C_{a,\varepsilon} \subset \{\operatorname{Im} w \ge 0\}$), and the arcs vanish by Lemma P382 (3) (iv) for $\varepsilon > 0$ (and v22 §2 for $\varepsilon = 0$). The sign of the square root matches $T_{\mathrm{grow}}$ at $\varepsilon = 0$ (since $-d = e^{-i\cdot 30^\circ}$ and the direction $-i$ of v22 Theorem 13 (a) differ by $60^\circ < 90^\circ$, both admissible) and is carried to all $\varepsilon \in [0^\circ, \varepsilon_{\max}]$ by continuity.
2. *$a \in [0.14, 1]$ and $\varepsilon \in [0^\circ, 60^\circ]$:* Already proved by v267–v270 Theorems 299–302.
3. *$a \in [0.14, 1]$ and $\varepsilon \in [60^\circ, \varepsilon_{\max}]$:* Apply v19 Lemma L on the single horizontal line $H_a$ of Lemma P384. Condition (L1) holds uniformly with constant $c_0$ by Lemma P384; (L2) holds uniformly on $[0.14, 1]$ by Lemma P382 (3) (i)–(ii) (since $H_a$ stays inside $|\operatorname{Im} w| \le \pi - 0.245$); the contour move from $L$ to $H_a$ crosses no poles and vanishes on the arcs by Lemma P382 (3) (iv) exactly as in Theorem 313 (1). The sign of the square root agrees with $+T_{\mathrm{grow}}$ at $\varepsilon = 60^\circ$ by part (2) and extends to all $\varepsilon \in [60^\circ, \varepsilon_{\max}]$ by continuity in $\varepsilon$. $\square$

---

## 6. All-orders trivial sector on $(0, 1] \times [0^\circ, 90^\circ]$ and complete law of $F(z; q)$ inside the disc

**Lemma P385 (proved, given v276 Lemma P377).**
The constant-$\gamma$ block `A-2` of v276 Lemma P377 (3) ($\gamma = +83^\circ$, $\alpha \in [-60^\circ, +62^\circ]$, $\varepsilon = \alpha + \gamma \in [23^\circ, 145^\circ]$) yields the uniform exponential bound $|\widetilde{H}_a(s)| \le C_U e^{-\kappa|s|}$ ($\kappa = 0.077$) on the **enlarged** parameter range $a \in (0, 0.16]$, $\varepsilon \in [23^\circ, 145^\circ]$, $0 < |t| \le t_0$.

*Proof.* In v276 Lemma P377 (3), the quadratic margins $q_L(\alpha), q_R(\alpha)$ depend only on $(\gamma, \alpha)$ and not on $a$, so they remain strictly positive on $\alpha \in [-60^\circ, +62^\circ]$. For the linear margins of $\widetilde{H}_a$ ($c_- = 1 + a$, $c_+ = -a$, Option B) at $\gamma = 83^\circ$ and $a \in (0, 0.16]$:
- Left half: $2\pi(1 + a)\cos 83^\circ - (\log 2)\sin 83^\circ \ge 2\pi\cos 83^\circ - (\log 2)\sin 83^\circ = 0.07775 > 0.077$;
- Right half: $-2\pi a\cos 83^\circ + (\log 2)\sin 83^\circ \ge -2\pi(0.16)\cos 83^\circ + (\log 2)\sin 83^\circ = 0.56546 > 0.077$.
Hence v276 Lemma P377 (3) gives $|\widetilde{H}_a(s)| \le C_U e^{-0.077|s|}$ uniformly on $(0, 0.16] \times [23^\circ, 145^\circ]$. $\square$

**Theorem 315 (proved, given Lemma P385 and v276 Theorem 307).**
There exist $A, B, t_0 > 0$ such that for all $0 < |t| \le t_0$ and all $K \ge 0$:
1. Uniformly on $(a, \varepsilon) \in \bigl((0, 0.11] \times [0^\circ, 90^\circ]\bigr) \cup \bigl((0, 0.16] \times [23^\circ, 90^\circ]\bigr)$,
   $$\left|i P e^{-\pi i a}\bigl(J(a/b) - I(a/b)\bigr) - \sum_{k=0}^{K-1} c_k(z)\, t^k\right| \le A\, K!\,(B|t|)^K.$$
2. Uniformly on $(a, \varepsilon) \in \bigl([0.10, 0.16] \times [0^\circ, 70^\circ]\bigr) \cup \bigl([0.15, 1] \times [0^\circ, 90^\circ]\bigr)$,
   $$\left|i P e^{-\pi i a} J(a/b) - \sum_{k=0}^{K-1} c_k(z)\, t^k\right| \le A\, K!\,(B|t|)^K.$$
Together, (1) and (2) cover the **entire** closed rectangle $(0, 1] \times [0^\circ, 90^\circ]$.

*Proof.* Every region except $(0, 0.16] \times [23^\circ, 90^\circ]$ is already contained in Patches A–D of v276 Theorem 307 (3); the remaining region follows verbatim from the proof of v276 Theorem 307 using the uniform bound of Lemma P385. $\square$

**Corollary 147 (proved, given Theorems 313–315 and v264 Lemma P358).**
*(Complete law of $F(z; e^{2\pi i x})$ inside the disc.)* Fix any $a_0 \in (0, 1)$, any $a_1 \in (a_c, 1]$ (where $a_c \approx 0.10736584$), and any $0 < \varepsilon_0 < \varepsilon_{\max} < 90^\circ$. There exist $B, x_0 > 0$ such that for $0 < |x| \le x_0$ and every $K \ge 0$:
1. *(Three-term law on $[a_0, 0.16] \times [\varepsilon_0, \varepsilon_{\max}]$.)* Uniformly for $a \in [a_0, 0.16]$ and $\varepsilon \in [\varepsilon_0, \varepsilon_{\max}]$,
   $$F(z; e^{2\pi i x}) = T_{\mathrm{grow}}\bigl(1 + O(|x|)\bigr) + T_{\mathrm{ker}}\bigl(1 + O(|x|)\bigr) + \sum_{k=0}^{K-1} c_k(z)\, t^k + O\bigl(K!\,(B|t|)^K\bigr)$$
   *(where $T_{\mathrm{ker}}$ is optional on $[a_1, 0.16]$, since it is exponentially small there).*
2. *(Uniform law up to $z = 1$ at every angle.)* Uniformly for $a \in [a_1, 1]$ and $\varepsilon \in [\varepsilon_0, \varepsilon_{\max}]$ (including $a = 1$, $z = 1$, and angles $\varepsilon < 40^\circ$ left open in v270 Corollary 137),
   $$F(z; e^{2\pi i x}) = T_{\mathrm{grow}}\bigl(1 + O(|x|)\bigr) + \sum_{k=0}^{K-1} c_k(z)\, t^k + O\bigl(K!\,(B|t|)^K\bigr).$$
3. *(Exact growth law everywhere in the open sector.)* For **every** $a \in (0, 1]$ and **every** $\varepsilon \in (0^\circ, 90^\circ)$, as $x = |x| e^{i\varepsilon} \to 0$,
   $$\lim_{|x|\to 0} 2\pi|x|\,\log\bigl|F(e^{2\pi i a}; e^{2\pi i x})\bigr| = \max\bigl(r_g(a, \varepsilon),\ r_k(a, \varepsilon),\ 0\bigr)$$
   *(with $r_k(1, \varepsilon) := -\frac{71\pi^2}{60}\sin\varepsilon < 0$, $r_g(1, \varepsilon) = \frac{\pi^2}{60}\sin\varepsilon > 0$)*.

*Proof.* By the strip form of Theorem Z and v264 Lemma P358 (which holds verbatim for all $a \in (0, 1]$ and all $\varepsilon \in (0^\circ, 90^\circ)$, with $|\delta_1|, |\delta_2| \le 2 e^{-\pi\sin\varepsilon/|x|}$),
$$F(z; q) = G(1 + \delta_1) + i P e^{-\pi i a} J(a/b) + p T K(1 + \delta_2) = G(1 + \delta_1) + K(1 + p T(1 + \delta_2)) + i P e^{-\pi i a}(J(a/b) - I(a/b)).$$
Insert Theorem 314 ($G = T_{\mathrm{grow}}(1 + O(|x|))$) and Theorem 313 (3) (iii) ($|p T K| \le C e^{-c\sin\varepsilon/|x|}$, which is $O(K!(B|t|)^K)$ for every $K$ after enlarging $B$ if needed):
- **(1)** On $[a_0, 0.11] \times [\varepsilon_0, \varepsilon_{\max}]$ and $[0.10, 0.16] \times [\max(\varepsilon_0, 23^\circ), \varepsilon_{\max}]$, use the second form of $F$, Theorem 315 (1), and Theorem 313 (1) ($K = T_{\mathrm{ker}}(1 + O(|x|))$). On $[0.11, 0.16] \times [\varepsilon_0, \min(23^\circ, \varepsilon_{\max})]$, use the first form of $F$ with Theorem 315 (2); since $r_k(a, \varepsilon) < -c_1 < 0$ uniformly on $[0.11, 0.16] \times [0^\circ, 90^\circ]$ by Theorem 313 (3) (ii), adding $T_{\mathrm{ker}}(1 + O(|x|)) = O(e^{-c_1/(2\pi|x|)})$ leaves the remainder unchanged.
- **(2)** Choose $a_2 := \min(a_1, 0.15) > a_c$. On $[0.15, 1] \times [\varepsilon_0, \varepsilon_{\max}]$, use the first form of $F$ with Theorem 315 (2) and Theorem 313 (3) (iii) ($p T K = O(e^{-c\sin\varepsilon/|x|})$). On $[a_1, 0.15] \times [\varepsilon_0, \varepsilon_{\max}]$ (if $a_1 < 0.15$), part (1) gives $F = T_{\mathrm{grow}}(1 + O(|x|)) + T_{\mathrm{ker}}(1 + O(|x|)) + \sum_{k < K} c_k t^k + O(K!(B|t|)^K)$ where $T_{\mathrm{ker}} = O(e^{-c_1/(2\pi|x|)})$ uniformly on $[a_1, 0.15] \times [0^\circ, 90^\circ]$ by Theorem 313 (3) (ii).
- **(3)** Fix $(a, \varepsilon) \in (0, 1] \times (0^\circ, 90^\circ)$. By Theorem 313 (3) (ii), at most one of $r_g(a, \varepsilon)$ and $r_k(a, \varepsilon)$ can be $\ge 0$.
  - If $r_g(a, \varepsilon) \ge 0$, then $r_k(a, \varepsilon) < 0$, so $T_{\mathrm{ker}} = o(1)$ while $|T_{\mathrm{grow}}| \asymp |x|^{-1/2} e^{r_g/(2\pi|x|)} \gg 1 = |1/(1 - 2z)|$, whence $|F| = |T_{\mathrm{grow}}|(1 + o(1))$ and $2\pi|x|\log|F| \to r_g(a, \varepsilon)$.
  - If $r_k(a, \varepsilon) \ge 0$, then $a < a_c$ and $r_g(a, \varepsilon) < 0$, so $T_{\mathrm{grow}} = o(1)$ while $|T_{\mathrm{ker}}| \asymp |x|^{-1/2} e^{r_k/(2\pi|x|)} \gg 1$, whence $|F| = |T_{\mathrm{ker}}|(1 + o(1))$ and $2\pi|x|\log|F| \to r_k(a, \varepsilon)$.
  - If $r_g(a, \varepsilon) < 0$ and $r_k(a, \varepsilon) < 0$, then $T_{\mathrm{grow}}, T_{\mathrm{ker}} = o(1)$ and $F(z; e^{2\pi i x}) \to 1/(1 - 2z) \ne 0$, whence $2\pi|x|\log|F| \to 0$. $\square$

---

## 7. Verification (`psi_star/v279/verify_angle_full.py`, `run_log.txt`)

Self-contained script (sympy + numpy + mpmath 30 dps; no imports from other addenda; 10.5 s, all 5 checks pass):

| Check | Result |
|---|---|
| **Check 1** (Lemma P382): $\Phi_b$ strip integral vs product formula at $\varepsilon = 70^\circ, 80^\circ, 85^\circ$; Lemma F and Lemma S ($K = 2$) at $|x| = 1/40, 1/80, 1/160$ | strip vs product max rel err $4.33 \times 10^{-30}$; Lemma F $C_1 \le 0.538$ ($\to 0.347$); Lemma S rem$/|t|^3 = 0.00051$ |
| **Check 2** (Theorem 313): $K = T_{\mathrm{ker}}(1 + O(|x|))$ at $(a, \varepsilon) \in \{(0.03, 75^\circ), (0.08, 85^\circ), (0.30, 80^\circ), (0.70, 85^\circ)\}$; lower-edge bounds on $[\frac{1}{2}, 1] \times [-15, 15]$; quadrature at $a = 1$ vs v24 Prop M at $\varepsilon = 10^\circ, 25^\circ, 80^\circ$; endpoints $\frac{\pi^2}{60}, -\frac{71\pi^2}{60}$ and disjointness $\{r_g \ge 0\} \cap \{r_k \ge 0\} = \emptyset$ | halving ratios $1.965$–$2.046$; lower-edge inequalities exact; $a = 1$ quad vs Prop M $5.2 \times 10^{-15}$–$3.1 \times 10^{-14}$; $|K|/\text{bound} \le 0.052$; endpoint errors $\le 1.8 \times 10^{-15}$; overlap count `0` |
| **Check 3** (Lemma P383 & Theorem 314 (1)): exact 30-digit constants at $a = 0.14$; sampling all 5 pieces of $C_{a,\varepsilon}$ across $a \in \{10^{-4}, 0.005, 0.02, 0.05, 0.10, 0.14\}$ and $\varepsilon \in [0^\circ, 85^\circ]$; direct integration along $C_{a,\varepsilon}$ for $G/T_{\mathrm{grow}}$ at 5 points ($|x| = 1/40, 1/80$) | $r_{\mathrm{top}} = 0.02134$, $\text{rat}_{\mathrm{top}} = 0.5497 < 1/\sqrt{3}$, $\text{rat}_{\mathrm{bot}} = 0.4397 < 1/\sqrt{3}$; all 5 pieces strictly positive at every $(a, \varepsilon)$; halving ratios $2.000$–$2.026$ |
| **Check 4** (Lemma P384 & Theorem 314 (2)): exact `sympy` verification of $p_1(\frac{37}{20} + t)$ (9 positive coeffs), $p_2$ Bernstein on $[1, \frac{37}{20}]$ (6 positive coeffs), SOS identities for $p_3, p_4$, and Cassini identity; $f_{60^\circ}(\lambda_1(0.14)) = -0.0119633 < 0$; horizontal-line scan on $[0.14, 1]$; quadrature for $G/T_{\mathrm{grow}}$ at 6 high-angle points ($65^\circ$–$85^\circ$, incl. $a = 1.00$) | all symbolic differences exact `0`; min horizontal-line margins $+0.2401$ ($60^\circ$) and $+0.6345$ ($90^\circ$); halving ratios $2.008$–$2.038$ |
| **Check 5** (Lemma P385 & Corollary 147): block A-2 linear margins on $(0, 0.16]$; direct $q$-series $F(z; q)$ at 14 previously open points ($a \in [0.01, 0.03]$ at $15^\circ$–$85^\circ$; $a \in [0.96, 1.00]$ at $15^\circ$–$30^\circ$; $a \in [0.12, 1.00]$ at $75^\circ$–$85^\circ$) plus $|x| = 1/400$ two-term check at $(0.12, 75^\circ)$ | margins $+0.07775, +0.56546$; all 14 points have $|F - \text{law}|/(|x|\cdot\text{scale}) \in [0.308, 3.104]$ and $K = 3$ rel error down to $5.0 \times 10^{-6}$; at $(0.12, 75^\circ, 1/400)$, $|T_{\mathrm{ker}}| = 2.74 \times 10^{-3}$ |

---

## 8. Open / What remains outside the marker

1. **Closing the marker:** The open marker **"The z-family at an angle inside the disc"** (`docs/open-markers.md`) is now completely closed for every $0 < a \le 1$ and every $0 < \arg x < 90^\circ$ (with the real axis $\arg x = 0^\circ$ settled in v22–v23, v252, v256, v262–v263, v276, and the radial limit $\arg x = 90^\circ$ settled in v231, v236).
2. **Simultaneous boundary limits** ($\arg x \to 0^+$ jointly with $a \to 0^+$ or $a \to 1^-$, or $\arg x \to 90^\circ$ jointly with $|x| \to 0$): as noted in v270 §4, these are genuine crossover layers (the dual series $\mathcal{W}(T; p)$ cease to be $1 + O(e^{-c/|x|})$ as $\arg x \to 0^+$, and at $a \to 0^+$ the growing saddle hits the strip edge $\operatorname{Im} w = \pi$ while at $a \to 1^-$ the decaying saddle hits $\operatorname{Im} w = -\pi$).
