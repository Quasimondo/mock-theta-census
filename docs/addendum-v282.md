# Mock theta search: addendum v282 (Wheeler's full-lattice partner of $f_0$, unary-theta closed forms for $f_0 + 2\psi_0$ and $f_1 + 2\psi_1$, and non-modularity of the bilateral $z$-family $\mathcal{B}(z; q)$)

Session of 26 Dec 2026 (Gemini Neon with Mario Klingemann). Completely resolves the open question on line 34 of `docs/open-questions.md` (noted 25 Dec 2026 by Claude Opus 5.5; also recorded in `docs/errata.md` item 22 and `docs/library.md` §1 Wheeler thesis row):

1. **Correction of a mislabel and full literature attribution (§0):** Wheeler's thesis (Bonn 2023, p. 290, eq. (7.107), inspected from the page image) writes $f(q) = \sum_{k \in \mathbb{Z}} q^{k^2}/(-q; q)_k$ without subscript $0$, which led `open-questions.md` / `errata.md` to call it the full-lattice partner of the third-order $f(q) = \sum q^{k^2}/(-q; q)_k^2$. With $(-q; q)_k$ to the **first** power, its positive half is Ramanujan's **fifth-order** mock theta function $f_0(q)$ and its negative half is $2\psi_0(q)$, so (7.107) is literally $B_0(1; q) = f_0(q) + 2\psi_0(q)$. Its modularity and two-term Rogers–Ramanujan closed forms — together with the partner $B_0(q; q) = f_1(q) + 2\psi_1(q)$ — are classical, proved by **G. N. Watson (1937)** (*The mock theta functions (2)*, Proc. London Math. Soc. (2) 42, pp. 300–301, inspected from page images) and reused in equivalent $\vartheta_4$-form by **Bajpai–Kimport–Liang–Ma–Ricci (2015)** (Proc. AMS 143, 479–492, `arXiv:2202.12141`, Lemma 2.1 & §2.3, Wheeler's ref. `[16]`). Neither paper prints Opus's single **unary-theta closed form** (nor its $z = q$ partner). Moreover, Watson (1937, §8–9, p. 299) already introduced the exact two-variable Lerch series $\Psi_0(x, q), \Psi_1(x, q)$ (our $U_0(z; q), U_1(z; q)$) and remarked: *"It seems likely that, when $x$ is unrestricted, they are not reducible in any way."*
2. **Universal bilateral master decomposition, homogeneous $q$-difference equations, and self-contained Bailey-pair evaluation (`Lemma P392`, `Theorem 323`; proved, given `v281` Lemma P388, Bailey's lemma, and Watson's quintuple product; §1):** For all $z \in \mathbb{C}^*$ and $|q| < 1$,
   $$B_0(z; q) := \sum_{k \in \mathbb{Z}} \frac{z^k q^{k^2}}{(-q; q)_k} = f(z; q) + \frac{2q}{z}\, F\!\left(\frac{q}{z}; q\right) = \frac{1}{(-q; q)_\infty}\Bigl[\Theta_0(z; q)\, U_0(z; q) + \Theta_1(z; q)\, U_1(z; q)\Bigr],$$
   and $\mathcal{B}(z; q) := \sum_{n \in \mathbb{Z}} z^n q^{n(n+1)/2}(-q; q)_n = \frac{1}{2z} B_0(q/z; q) = F(z; q) + \frac{1}{2z} f(q/z; q)$, satisfying the exact homogeneous equations $B_0(z) + B_0(q z) - q z B_0(q^2 z) = 0$ and $\mathcal{B}(z) - q z \mathcal{B}(q z) - q^2 z \mathcal{B}(q^2 z) = 0$. All four $U$-series at $z \in \{1, q\}$ follow directly from `v281` Lemma P388 (1) and (3) via Bailey's lemma ($\rho_1, \rho_2 \to \infty$) and Watson's quintuple product, giving a self-contained proof of both Watson (1937) identities and showing that $B_0(q^m; q), \mathcal{B}(q^m; q)$ are explicit $\mathbb{Z}[q^{\pm 1}]$-linear combinations of $B_0(1; q)$ and $B_0(q; q)$ for every $m \in \mathbb{Z}$. At $z = -1, -q$, one theta factor vanishes, yielding single-sum formulas for $f_0^* - 2\psi_0^*$ and $f_1^* - 2\psi_1^*$.
3. **Unconditional proof of both unary-theta closed forms (`Lemma P393`, `Theorem 324`; proved, given Theorem 323, Petersson's $\eta$-multiplier, Shimura/Schoeneberg unary theta transformation, Robins/Siegel cusp valuation, and Sturm's valence bound; §2):** On $\Gamma := \Gamma_1(20) \cap \Gamma_0(160)$ ($[\mathrm{PSL}_2(\mathbb{Z}) : \overline{\Gamma}] = 1152$, cusp width $1$ at $\infty$), all summands of $\frac{\eta(\tau)^3}{\eta(2\tau)} q^{-1/60} B_0(1; q)$ and $R_1(\tau) = \sum_{n \in \mathbb{Z}} (10n+1) q^{(10n+1)^2/40}$ (resp. $\frac{\eta(\tau)^3}{\eta(2\tau)} q^{11/60} B_0(q; q)$ and $R_3(\tau) = \sum_{n \in \mathbb{Z}} (10n+3) q^{(10n+3)^2/40}$) are holomorphic on $\mathbb{H}$, vanish at every cusp with invariant order $\ge \frac{1}{40}$, and share the identical weight-$\frac{3}{2}$ multiplier $\nu_s(\gamma) = \bigl(\frac{40 c}{d}\bigr) e^{2\pi i s^2 b d / 40}$ ($s \in \{1, 3\}$). Raising the differences to the 40th power gives holomorphic weight-$60$ forms on $\pm\Gamma$ with trivial multiplier and Sturm bound $\frac{3/2}{12}\cdot 1152 = 144$. Exact integer $q$-series agreement to $q^{180}$ proves unconditionally:
   $$\sum_{k \in \mathbb{Z}} \frac{q^{k^2}}{(-q; q)_k} = f_0(q) + 2\psi_0(q) = \frac{(q^2; q^2)_\infty}{(q; q)_\infty^3}\sum_{n \in \mathbb{Z}} (10n + 1)\, q^{\frac{n(5n+1)}{2}},$$
   $$\sum_{k \in \mathbb{Z}} \frac{q^{k^2 + k}}{(-q; q)_k} = f_1(q) + 2\psi_1(q) = \frac{(q^2; q^2)_\infty}{(q; q)_\infty^3}\sum_{n \in \mathbb{Z}} (10n + 3)\, q^{\frac{n(5n+3)}{2}},$$
   together with both Bajpai bridge identities between the $\vartheta_3$ and $\vartheta_4$ forms.
4. **Uniform polynomial bound on $f(w; q)$, hyperbolic volume growth of $\mathcal{B}(e^{2\pi i a}; q)$, and complete negative answer to Part (3) (`Lemma P394`, `Theorem 325`, `Corollaries 150–151`; proved, given `v279` Lemma P383, Theorem 315, Corollary 147; §3):** A 15-line certificate-free pure-paper argument using total variation and Euler's integral $\int_{-\pi/2}^{\pi/2}(-\log|\sin\theta|)\,d\theta = \pi\log 2$ proves $|f(w; e^{2\pi i x})| \le e^{V(\varepsilon)}(1 + \frac{\sqrt{5}}{2\sqrt{|x|\sin\varepsilon}})$ for all $|w| \le 1$ and $\varepsilon \in [10^\circ, 90^\circ]$ (and $[90^\circ, 170^\circ]$ by conjugation). Combining with `v279` Corollary 147 gives the exact ray growth law of $\mathcal{B}(e^{2\pi i a}; e^{2\pi i x})$ on $[10^\circ, 90^\circ) \cup (90^\circ, 170^\circ]$. By concavity of $a \mapsto r_g(a, \varepsilon)$ on $[\frac{1}{2}, 1]$, for **every** $a \in (0, 1)$, on an entire $7^\circ$-wide sector ($[10^\circ, 17^\circ]$ if $a \ge \frac{1}{2}$, $[163^\circ, 170^\circ]$ if $a \le \frac{1}{2}$),
   $$\lim_{|x|\to 0} \frac{2\pi|x|}{\sin\varepsilon}\log\bigl|\mathcal{B}(e^{2\pi i a}; e^{2\pi i x})\bigr| = \operatorname{Vol}(e^{2\pi i a})\cot\varepsilon + \operatorname{Re}\!\left(V(w_0(a_*)) + \tfrac{\pi^2}{12}\right)$$
   is **strictly monotone** in $\varepsilon$ (since $\operatorname{Vol}(e^{2\pi i a}) > 0$), whereas every weakly holomorphic modular form and every specialization $\zeta = a \in \mathbb{R}$ of a weak Jacobi form has a **constant** limit independent of $\varepsilon$. Thus **$\mathcal{B}(e^{2\pi i a}; q)$ is non-modular for every $a \in (0, 1)$** (in particular at $z = -1$, where $\mathcal{B}(-1; q) = \psi_1^*(q) - \frac{1}{2} f_1^*(q)$ grows at rate $v_3\cos\varepsilon - \frac{\pi^2}{3}\sin\varepsilon$), and **neither $\mathcal{B}(z; q)$ nor $B_0(z; q)$ is a weak Jacobi form in $z$**, proving Watson's 1937 remark (p. 299) across the unit circle. Even so, the terminating radial limit at every even root of unity $\zeta_{2k}$ extends verbatim to all $|z| \ge 1$ (`Corollary 151`).

**Independent check** (Claude Opus 5.5, 27 Dec 2026; own code `psi_star/v282/check_v282_opus.py`, log `run_log_check_opus.txt`, 1 min, 19 checks, all pass; nothing imported from `verify_bilateral_zfamily.py`). **No gap; one sign slip in the notation corrected (ψ₀* = +qF(−q; q)).** Read in full, including the multiplier computation of Lemma P393 (2), the valence argument, the total-variation argument of Lemma P394, and the proofs of Theorem 325 and Corollaries 150–151 (Corollary 151 in its corrected form with |z| ≥ 1). Recomputed:
- §1, exact to q²⁶⁰: Lemma P392 (1) at z = 1, q from the bilateral definition; Watson's two-term forms; the four U-evaluations of Theorem 323 (1); Pairs C and D for n ≤ 10; the lattice recursion of Theorem 323 (3) for −4 ≤ m ≤ 6 with my own P_m, Q_m. Lemma P392 (1)–(3) at three random (z, q), including small and large |z|, to 10⁻³⁰.
- §2: the six η/Θ rewritings, exactly with their q-offsets. The two unary-theta closed forms and both bridge identities, exact to q²⁶⁰; this goes beyond the Sturm bound 144, and so is a second independent completion of the proof given Lemma P393. All 54 cusp orders of the table, measured as slopes of log|(cτ + d)^{−3/2}f(γτ)| at Im τ = 10, 20 (largest deviation 0.001). The minimum over all 133 cusps with c ≤ 20, plus five with c = 40, 160, is 1/40. The multiplier ν_s(γ) = (40c/d)e^{2πis²bd/40} on six matrices of Γ (c up to 480) for W, T and R_s, to 10⁻¹¹.
- §3: Lemma P394. The total variation of φ is at most V(ε), and g₂ ≤ (9/10)u² sin ε, both on grids over [10°, 89°]. The bound itself at 90 points, with ratio at most 0.137. Theorem 325: r_g(½, 17°) = 0.008729, r_g(1, 10°) = 0.028564, the critical angle 17.1453°, and concavity in a. 𝓑 = T_grow(1 + O(|x|)) on four rays (a = 0.5, 0.7, 0.9 on the right; a = 0.25 at 168°), with errors halving from |x| = 0.02 to 0.005. Corollary 151's radial limits at ζ = e(1/4), e(1/6), e(3/8) and −1, and the divergence at ζ = −1, z = i/10.
- Not checked: the literature statements of §0 (what Watson, Bajpai et al. and Wheeler print). The claim that the unary-theta forms are not in the literature went to reading request L18 in `docs/literature-requests.md`; answered in part on 27 Dec (not found in the sources read, LN II/V and Gordon–McIntosh unread), and §0 now says so.

**Searched first:** `docs/open-questions.md` (line 34), `docs/errata.md` (item 22), `docs/library.md` (§1), `docs/addendum-v279.md`, `docs/addendum-v281.md`, and rendered page images of `papers/Wheeler_thesis_Bonn_2023.pdf` (p. 290, PDF p. 296), `papers/The Mock Theta Functions (2) (Watson, G. N) ...pdf` (pp. 283, 291, 299–301), `papers/2202.12141v1.pdf` (pp. 2–3, 7), and `papers/Ramanujans Lost Notebook Part I...pdf` (p. 19).

Script and output: `psi_star/v282/verify_bilateral_zfamily.py`, log `psi_star/v282/run_log.txt` (5.47 s, sympy + mpmath 30 dps; all 5 checks pass).

Labels: **proved** (a complete proof is written here; nobody else has checked it), **proved, given …** (complete once the named results are granted), **verified** (numerics), **exact** (symbolic/integer arithmetic).

**Notation.** For $|q| < 1$ and $z \in \mathbb{C}^*$, $(a; q)_n = (a; q)_\infty/(a q^n; q)_\infty$ for all $n \in \mathbb{Z}$, so $(-q; q)_{-m} = q^{m(m-1)/2}/(2(-q; q)_{m-1})$ for $m \ge 1$. Write
$$f(z; q) := \sum_{k=0}^\infty \frac{z^k q^{k^2}}{(-q; q)_k}, \qquad F(z; q) := \sum_{n=0}^\infty z^n q^{\frac{n(n+1)}{2}}(-q; q)_n,$$
$$B_0(z; q) := \sum_{k \in \mathbb{Z}} \frac{z^k q^{k^2}}{(-q; q)_k}, \qquad \mathcal{B}(z; q) := \sum_{n \in \mathbb{Z}} z^n q^{\frac{n(n+1)}{2}}(-q; q)_n.$$
At $z = 1, q$: $f(1; q) = f_0(q)$, $f(q; q) = f_1(q)$, $F(1; q) = \psi_1(q)$, $q F(q; q) = \psi_0(q)$; at $z = -1, -q$: $f(-1; q) = f_0^*(q)$, $f(-q; q) = f_1^*(q)$, $F(-1; q) = \psi_1^*(q)$, $q F(-q; q) = \psi_0^*(q)$ (matching `v30` and `v279`). *[Check instance, 27 Dec 2026: this read $-qF(-q; q) = \psi_0^*(q)$; with $\psi_0^*(q) = \sum_{n \ge 0}(-1)^n q^{(n+1)(n+2)/2}(-q; q)_n$ (`docs/formulas.md`) the sign is $+$, which is also what makes $B_0(-1; q) = f_0^*(q) - 2\psi_0^*(q)$ in Lemma P392 (3) correct.]* Standard theta and Rogers–Ramanujan functions: $\vartheta_3(0, q) = \sum_{n \in \mathbb{Z}} q^{n^2} = \frac{(q^2; q^2)_\infty^5}{(q; q)_\infty^2 (q^4; q^4)_\infty^2}$, $\vartheta_4(0, q) = \sum_{n \in \mathbb{Z}} (-1)^n q^{n^2} = \frac{(q; q)_\infty^2}{(q^2; q^2)_\infty}$, $\psi(q) = \sum_{n \ge 0} q^{n(n+1)/2} = \frac{(q^2; q^2)_\infty^2}{(q; q)_\infty}$, $G(q) = (q, q^4; q^5)_\infty^{-1}$, $H(q) = (q^2, q^3; q^5)_\infty^{-1}$. Asymptotic notation ($x = |x| e^{i\varepsilon}$, $q = e^{2\pi i x}$, $W_0(a), w_0(a), V(w), \operatorname{Vol}(z), r_g(a, \varepsilon), r_k(a, \varepsilon), T_{\mathrm{grow}}, T_{\mathrm{ker}}$) is identical to `v279`.

---

## 0. Literature attribution and correction of the mislabel

Inspection of the page image of Wheeler's thesis (Bonn 2023, §7.10, p. 290, PDF p. 296) shows that eq. (7.107) prints
$$f(q) = \sum_{k \in \mathbb{Z}} \frac{q^{k^2}}{(-q; q)_k},$$
using the symbol "$f(q)$" without subscript $0$ for the bilateral completion of the **fifth-order** mock theta function $f_0(q)$ (NOT Ramanujan's third-order $f(q) = \sum_{k \ge 0} q^{k^2}/(-q; q)_k^2$, whose bilateral series is non-modular — see Bajpai et al., p. 12). In the same paragraph Wheeler cites `[25]` (Berndt–Chan 2007, sixth-order) and `[16]` (Bajpai–Kimport–Liang–Ma–Ricci, *Bilateral series and Ramanujan's radial limits*, Proc. AMS 143 (2015), 479–492; `arXiv:2202.12141`).

Checking the original page images resolves Part (2) of `open-questions.md` line 34 completely:
- **G. N. Watson (1937)**, *The mock theta functions (2)*, Proc. LMS (2) 42, pp. 274–304: on pp. 300–301, Watson proves both modular two-term closed forms $f_0(q) + 2\psi_0(q) = \vartheta_3(0, q) G(-q) + 2q\psi(q^2) H(q^4)$ and $f_1(q) + 2\psi_1(q) = \vartheta_3(0, q) H(-q) + 2\psi(q^2) G(q^4)$ (using his notation $q^{3/4}\vartheta_2(0, q) = 2q\psi(q^2)$). Moreover, in §8–9 (pp. 299–302), Watson expresses these bilateral series in terms of Lerch's two-variable functions $\Psi_0(x, q) = \sum_{n \ge 0} q^{2n^2} x^{4n}/(q^2; q^2)_{2n}$ and $\Psi_1(x, q) = \sum_{n \ge 0} q^{2n(n+1)+1/2} x^{4n+2}/(q^2; q^2)_{2n+1}$ (which coincide with our $U_0(z; q), U_1(z; q)$ under $(q^2, x^4) \mapsto (q, z^{-1})$), evaluates them at $x = q^{r/2}$ ($r \in \mathbb{Z}$), and remarks (p. 299): *"It seems likely that, when $x$ is unrestricted, they are not reducible in any way."*
- **Bajpai–Kimport–Liang–Ma–Ricci (2015 / `arXiv:2202.12141`)**: Lemma 2.1 and §2.3 (p. 7) give the equivalent $\vartheta_4$-forms $B(f_0; q) = f_0(q) + 2\psi_0(q) = \vartheta_4(0, q) G(q) + 4q\psi(q^2) H(q^4)$ and $B(f_1; q) = f_1(q) + 2\psi_1(q) = -\vartheta_4(0, q) H(q) + 4\psi(q^2) G(q^4)$ (writing $K$ for $\psi$), deduce modularity of weight $\frac{1}{2}$ on $\Gamma_1(20)$, and derive Theorem 1.1(a) for radial limits at even roots of unity.
- **Unary-theta closed forms:** Neither Watson (1937), nor Bajpai et al. (2015), nor Wheeler (2023) records the single unary-theta closed forms $\frac{(q^2; q^2)_\infty}{(q; q)_\infty^3} \sum_{n \in \mathbb{Z}} (10n + s) q^{n(5n+s)/2}$ ($s \in \{1, 3\}$); compare Ramanujan's Lost Notebook Part I, §1.3, eqs. (1.3.1)–(1.3.2), which give the alternating-sign cousins $\sum (-1)^n (10n+s) q^{n(5n+s)/2}$ in terms of the Rogers–Ramanujan continued fraction $R(q)$. *[Check instance, 27 Dec 2026, after reading request L18 (answered in part by the local research session): nothing printed was found in Watson, Bajpai et al., Wheeler, Andrews–Garvan VI or Hickerson; Andrews–Berndt LN Parts II and V and the Gordon–McIntosh survey could not be read, so the novelty is "not found in the sources read" rather than unqualified. In LN I, Entry 1.3.1, (1.3.1) is the $s = 3$ sum and (1.3.2) the $s = 1$ sum; they are not ours under $q \mapsto -q$.]*

---

## 1. Universal bilateral master decomposition and Bailey-pair evaluation

**Lemma P392 (proved).**
For all $z \in \mathbb{C}^*$ and $|q| < 1$:
1. *(Half-lattice splitting and duality.)* Both bilateral series converge absolutely, and
   $$B_0(z; q) = f(z; q) + \frac{2q}{z}\, F\!\left(\frac{q}{z}; q\right), \qquad \mathcal{B}(z; q) = \frac{1}{2z}\, B_0\!\left(\frac{q}{z}; q\right) = F(z; q) + \frac{1}{2z}\, f\!\left(\frac{q}{z}; q\right).$$
2. *(Exact homogeneous $q$-difference equations.)*
   $$B_0(z; q) + B_0(q z; q) - q z\, B_0(q^2 z; q) = 0, \qquad \mathcal{B}(z; q) - q z\,\mathcal{B}(q z; q) - q^2 z\,\mathcal{B}(q^2 z; q) = 0,$$
   whereas the half-lattice sum satisfies the inhomogeneous equation $f(z; q) + f(q z; q) - q z\, f(q^2 z; q) = 2$ (Wheeler's (7.104) at $z = q^m$).
3. *(Universal theta–$U$ decomposition.)* Defining $\Theta_0(z; q) := \sum_{j \in \mathbb{Z}} z^j q^{j^2}$, $\Theta_1(z; q) := \sum_{j \in \mathbb{Z}} z^j q^{j^2+j}$, and
   $$U_0(z; q) := \sum_{r=0}^\infty \frac{z^{-r} q^{r^2 + r}}{(q; q)_{2r}}, \qquad U_1(z; q) := \sum_{r=0}^\infty \frac{z^{-r} q^{r^2 + 2r + 1}}{(q; q)_{2r+1}},$$
   one has identically
   $$B_0(z; q) = \frac{1}{(-q; q)_\infty}\Bigl[\Theta_0(z; q)\, U_0(z; q) + \Theta_1(z; q)\, U_1(z; q)\Bigr].$$
   In particular, at $z = -1$ ($\Theta_1(-1; q) = 0$) and $z = -q$ ($\Theta_0(-q; q) = 0$):
   $$B_0(-1; q) = f_0^*(q) - 2\psi_0^*(q) = \frac{(q; q)_\infty}{(-q; q)_\infty^2}\sum_{r=0}^\infty \frac{(-1)^r q^{r^2+r}}{(q; q)_{2r}},$$
   $$B_0(-q; q) = f_1^*(q) - 2\psi_1^*(q) = -\frac{(q; q)_\infty}{(-q; q)_\infty^2}\sum_{r=0}^\infty \frac{(-1)^r q^{r^2+r}}{(q; q)_{2r+1}}.$$

*Proof.* **(1)** For $k = -m$ ($m \ge 1$), $(-q; q)_{-m} = \prod_{j=1}^m (1 + q^{1-j})^{-1} = q^{m(m-1)/2}/(2(-q; q)_{m-1})$, so the $k \le -1$ terms of $B_0(z; q)$ equal
$$\sum_{m=1}^\infty z^{-m} q^{m^2} \frac{2(-q; q)_{m-1}}{q^{m(m-1)/2}} = \frac{2q}{z}\sum_{n=0}^\infty \left(\frac{q}{z}\right)^n q^{\frac{n(n+1)}{2}}(-q; q)_n = \frac{2q}{z}\, F\!\left(\frac{q}{z}; q\right)$$
(setting $n = m - 1$). Replacing $z \mapsto q/z$ and dividing by $2z$ gives $\frac{1}{2z} B_0(q/z; q) = F(z; q) + \frac{1}{2z} f(q/z; q)$, whose second term is the $n \le -1$ sum of $\mathcal{B}(z; q)$ (setting $k = -n - 1 \ge 0$, $(-q; q)_{-k-1} = q^{k(k+1)/2}/(2(-q; q)_k)$, giving $z^{-k-1} q^{(k+1)k/2} \cdot q^{k(k+1)/2}/(2(-q; q)_k) = \frac{1}{2z}(q/z)^k q^{k^2}/(-q; q)_k$). Absolute convergence for all $z \in \mathbb{C}^*$ and $|q| < 1$ is immediate from the quadratic exponents $k^2$ and $n(n+1)/2$.

**(2)** Since $(1 + q^k)/(-q; q)_k = 1/(-q; q)_{k-1}$ for **every** $k \in \mathbb{Z}$ (directly from $(-q; q)_k = (-q; q)_\infty/(-q^{k+1}; q)_\infty$),
$$B_0(z; q) + B_0(q z; q) = \sum_{k \in \mathbb{Z}} \frac{z^k q^{k^2}(1 + q^k)}{(-q; q)_k} = \sum_{k \in \mathbb{Z}} \frac{z^k q^{k^2}}{(-q; q)_{k-1}} = \sum_{j \in \mathbb{Z}} \frac{z^{j+1} q^{(j+1)^2}}{(-q; q)_j} = q z\, B_0(q^2 z; q).$$
For $f(z; q)$, the sum begins at $k = 0$, leaving the boundary term $k = 0$ equal to $1 + 1 = 2$, while $k \ge 1$ shifts to $j = k - 1 \ge 0$ to yield $q z f(q^2 z; q)$. For $\mathcal{B}(z; q)$,
$$q z\,\mathcal{B}(q z; q) + q^2 z\,\mathcal{B}(q^2 z; q) = \sum_{n \in \mathbb{Z}} z^{n+1} q^{\frac{n(n+1)}{2} + n + 1}(1 + q^{n+1})(-q; q)_n = \sum_{n \in \mathbb{Z}} z^{n+1} q^{\frac{(n+1)(n+2)}{2}}(-q; q)_{n+1} = \mathcal{B}(z; q).$$

**(3)** For every $k \in \mathbb{Z}$, $\frac{1}{(-q; q)_k} = \frac{(-q^{k+1}; q)_\infty}{(-q; q)_\infty}$. Expanding $(-q^{k+1}; q)_\infty = \sum_{m=0}^\infty \frac{q^{m(m-1)/2}}{(q; q)_m} q^{(k+1)m}$ by Euler's identity (**classical**, absolutely convergent for all $k \in \mathbb{Z}$ since $|q| < 1$) and interchanging the absolutely convergent double sum gives
$$(-q; q)_\infty B_0(z; q) = \sum_{m=0}^\infty \frac{q^{\frac{m(m+1)}{2}}}{(q; q)_m} \sum_{k \in \mathbb{Z}} z^k q^{k^2 + m k}.$$
Split $m$ by parity:
- $m = 2r$ ($r \ge 0$): put $k = j - r$. Then $k^2 + 2rk = j^2 - r^2$ and $\frac{2r(2r+1)}{2} - r^2 = r^2 + r$, yielding $z^{-r} q^{r^2+r}/(q; q)_{2r}$ times $\sum_{j \in \mathbb{Z}} z^j q^{j^2} = \Theta_0(z; q)$.
- $m = 2r + 1$ ($r \ge 0$): put $k = j - r$. Then $k^2 + (2r+1)k = j^2 + j - r^2 - r$ and $\frac{(2r+1)(2r+2)}{2} - r^2 - r = r^2 + 2r + 1$, yielding $z^{-r} q^{r^2+2r+1}/(q; q)_{2r+1}$ times $\sum_{j \in \mathbb{Z}} z^j q^{j^2+j} = \Theta_1(z; q)$.

At $z = -1$: $\Theta_1(-1; q) = \sum_{j \in \mathbb{Z}} (-1)^j q^{j^2+j} = 0$ (pairing $j \leftrightarrow -j - 1$), while $\Theta_0(-1; q) = \vartheta_4(0, q) = (q; q)_\infty / (-q; q)_\infty$. At $z = -q$: $\Theta_0(-q; q) = \sum_{j \in \mathbb{Z}} (-1)^j q^{j^2+j} = 0$, while $\Theta_1(-q; q) = \sum_{j \in \mathbb{Z}} (-1)^j q^{j^2+2j} = -q^{-1}\sum_{m \in \mathbb{Z}} (-1)^m q^{m^2} = -q^{-1}(q; q)_\infty / (-q; q)_\infty$; multiplying by $U_1(-q; q) = \sum_{r \ge 0} (-1)^r q^{r^2+r+1}/(q; q)_{2r+1}$ cancels $q^{-1}$ and gives the stated formula. $\square$

---

**Theorem 323 (proved, given `v281` Lemma P388, Bailey's lemma, and Watson's quintuple product identity).**
1. *(Evaluation of $U_0, U_1$ at $z \in \{1, q\}$.)* For $|q| < 1$:
   $$U_0(1; q) = (-q; q)_\infty G(-q), \qquad U_1(1; q) = (-q; q)_\infty \cdot q H(q^4),$$
   $$U_0(q; q) = (-q; q)_\infty G(q^4), \qquad U_1(q; q) = (-q; q)_\infty \cdot q H(-q).$$
2. *(Self-contained proof of Watson's 1937 two-term identities.)*
   $$B_0(1; q) = f_0(q) + 2\psi_0(q) = \vartheta_3(0, q)\, G(-q) + 2q\,\psi(q^2)\, H(q^4),$$
   $$B_0(q; q) = f_1(q) + 2\psi_1(q) = \vartheta_3(0, q)\, H(-q) + 2\,\psi(q^2)\, G(q^4).$$
3. *(Discrete lattice $z = q^m$.)* For every $m \in \mathbb{Z}$, $B_0(q^m; q) = P_m(q) B_0(1; q) + Q_m(q) B_0(q; q)$ (and $\mathcal{B}(q^m; q) = \frac{1}{2} q^{-m} B_0(q^{1-m}; q)$), where $P_m, Q_m \in \mathbb{Z}[q^{\pm 1}]$ are uniquely determined by $(P_0, P_1) = (1, 0)$, $(Q_0, Q_1) = (0, 1)$, and $X_{m+2} = q^{-m-1}(X_m + X_{m+1})$. In particular, every $B_0(q^m; q)$ and $\mathcal{B}(q^m; q)$ is a $\mathbb{Z}[q^{\pm 1}]$-linear combination of the two weight-$\frac{1}{2}$ modular forms $B_0(1; q)$ and $B_0(q; q)$.

*Proof.* **(1)** Apply the limiting case $\rho_1, \rho_2 \to \infty$ of Bailey's lemma (**classical**): if $(\alpha_n, \beta_n)$ is a Bailey pair relative to $a$, then $\sum_{n \ge 0} a^n q^{n^2} \beta_n = \frac{1}{(a q; q)_\infty}\sum_{n \ge 0} a^n q^{n^2} \alpha_n$.
- **$U_0(1; q)$:** Apply to Pair A of `v281` Lemma P388 (3) ($a = q$, $\beta_n = 1/(q; q)_{2n}$):
  $$U_0(1; q) = \sum_{n=0}^\infty \frac{q^{n^2+n}}{(q; q)_{2n}} = \frac{1}{(q; q)_\infty}\sum_{k=0}^\infty\Bigl[q^{15k^2+2k}(1 - q^{6k+1}) - q^{15k^2+22k+8}(1 - q^{6k+5})\Bigr] = \frac{1}{(q; q)_\infty}\sum_{k \in \mathbb{Z}}\bigl(q^{15k^2+2k} - q^{15k^2+8k+1}\bigr)$$
  (combining $k \ge 0$ and $-k - 1 \le -1$). By Watson's quintuple product identity (**classical**), $\sum_{k \in \mathbb{Z}}(w^{-3k} - w^{3k+1}) Q^{k(3k+1)/2} = (Q; Q)_\infty(w, Q/w; Q)_\infty(Q w^{-2}, Q w^2; Q^2)_\infty$, specialized at $Q = q^{10}, w = q$, this equals
  $$\frac{(q^{10}; q^{10})_\infty (q, q^9; q^{10})_\infty (q^8, q^{12}; q^{20})_\infty}{(q; q)_\infty} = \frac{(q^2; q^2)_\infty}{(q; q)_\infty} \cdot \frac{(q^{10}; q^{10})_\infty (q, q^9; q^{10})_\infty (q^8, q^{12}; q^{20})_\infty}{(q^2; q^2)_\infty}.$$
  Grouping residue classes modulo $20$ in $(q^2; q^2)_\infty = (q^{10}; q^{10})_\infty (q^4, q^6; q^{10})_\infty (q^8, q^{12}; q^{20})_\infty (q^2, q^{18}; q^{20})_\infty$ and using $(q^2, q^{18}; q^{20})_\infty / (q, q^9; q^{10})_\infty = (-q, -q^9; q^{10})_\infty$ gives
  $$\frac{(q^{10}; q^{10})_\infty (q, q^9; q^{10})_\infty (q^8, q^{12}; q^{20})_\infty}{(q^2; q^2)_\infty} = \frac{1}{(-q, q^4, q^6, -q^9; q^{10})_\infty} = G(-q).$$
  Since $(q^2; q^2)_\infty/(q; q)_\infty = (-q; q)_\infty$, this yields $U_0(1; q) = (-q; q)_\infty G(-q)$.
- **$U_1(1; q)$:** Apply to Pair B of `v281` Lemma P388 (3) ($a = q^2$, $\beta_n = (1 - q)/(q; q)_{2n+1}$), multiply by $q/(1 - q)$, and absorb $(1 - q)(1 - q^2)(q^3; q)_\infty = (q; q)_\infty$:
  $$U_1(1; q) = \sum_{n=0}^\infty \frac{q^{n^2+2n+1}}{(q; q)_{2n+1}} = \frac{1}{(q; q)_\infty}\sum_{k \in \mathbb{Z}}\bigl(q^{15k^2+7k+1} - q^{15k^2+13k+3}\bigr).$$
  Substituting $k \mapsto -k$ in the first term and $k \mapsto -k - 1$ in the second rewrites the numerator as
  $$q\sum_{k \in \mathbb{Z}}\bigl(q^{15k^2 - 7k} - q^{15k^2 + 17k + 4}\bigr) = q\sum_{k \in \mathbb{Z}} \bigl(w^{-3k} - w^{3k+1}\bigr) Q^{\frac{k(3k+1)}{2}} \qquad (Q = q^{10},\ w = q^4).$$
  By Watson's quintuple product identity, this equals
  $$q(q^{10}; q^{10})_\infty (q^4, q^6; q^{10})_\infty (q^2, q^{18}; q^{20})_\infty = q\,\frac{(q^2; q^2)_\infty}{(q^8, q^{12}; q^{20})_\infty} = q\,(q^2; q^2)_\infty H(q^4),$$
  and dividing by $(q; q)_\infty$ yields $U_1(1; q) = (-q; q)_\infty \cdot q H(q^4)$.
- **$U_0(q; q)$ and $U_1(q; q)$:** From `v281` Lemma P388 (1), $A(N) = \sum_{j \in \mathbb{Z}} (-1)^j q^{j(3j-1)/2} \begin{bmatrix} N \\ \lfloor (N - 3j)/2 \rfloor \end{bmatrix}_q = 1$ for every $N \ge 0$.
  - Putting $N = 2n$ and dividing by $(q; q)_{2n}$ yields a Bailey pair (Pair C) relative to $a = 1$ with $\beta_n = 1/(q; q)_{2n}$, $\alpha_0 = 1$, $\alpha_{3k} = q^{6k^2-k} + q^{6k^2+k}$ ($k \ge 1$), $\alpha_{3k+1} = -q^{6k^2+5k+1}$, $\alpha_{3k+2} = -q^{6k^2+7k+2}$ ($k \ge 0$). Bailey's lemma ($\rho_1, \rho_2 \to \infty$) gives
    $$U_0(q; q) = \sum_{n=0}^\infty \frac{q^{n^2}}{(q; q)_{2n}} = \frac{1}{(q; q)_\infty}\sum_{k \in \mathbb{Z}}\bigl(q^{15k^2 + k} - q^{15k^2 + 11k + 2}\bigr).$$
    Replacing $k \mapsto -k$ in the first term and $k \mapsto k$ in the second matches $\sum_{k \in \mathbb{Z}} Q^{k(3k+1)/2}(z^{-3k} - z^{3k+1})$ at $Q = q^{10}, z = q^2$ (since $15k^2 + 5k - 6k = 15k^2 - k$ and $15k^2 + 5k + 6k + 2 = 15k^2 + 11k + 2$!), giving
    $$\frac{(q^{10}; q^{10})_\infty (q^2, q^8; q^{10})_\infty (q^6, q^{14}; q^{20})_\infty}{(q; q)_\infty} = \frac{(q^2; q^2)_\infty}{(q; q)_\infty (q^4, q^{16}; q^{20})_\infty} = (-q; q)_\infty G(q^4).$$
  - Putting $N = 2n + 1$ in `v281` Lemma P388 (1) (replacing $j \mapsto -j$ and using $\begin{bmatrix} 2n+1 \\ k \end{bmatrix}_q = \begin{bmatrix} 2n+1 \\ 2n+1-k \end{bmatrix}_q$) and dividing by $(q; q)_{2n+1}/(1 - q)$ yields a Bailey pair (Pair D) relative to $a = q$ with $\beta_n = (1 - q)/(q; q)_{2n+1}$, $\alpha_0 = 1$, $\alpha_{3k} = q^{6k^2+k}$ ($k \ge 1$), $\alpha_{3k+1} = -q^{6k^2+5k+1}(1 + q^{2k+1})$, $\alpha_{3k+2} = q^{6k^2+11k+5}$ ($k \ge 0$). Bailey's lemma ($\rho_1, \rho_2 \to \infty$), multiplied by $q/(1 - q)$, gives
    $$U_1(q; q) = \sum_{n=0}^\infty \frac{q^{n^2+n+1}}{(q; q)_{2n+1}} = \frac{1}{(q; q)_\infty}\sum_{k \in \mathbb{Z}}\bigl(q^{15k^2 + 4k + 1} - q^{15k^2 + 14k + 4}\bigr).$$
    Replacing $k \mapsto -k$ in the first term gives $q\sum_{k \in \mathbb{Z}} (q^{15k^2 - 4k} - q^{15k^2 + 14k + 3}) = q\sum_{k \in \mathbb{Z}} Q^{k(3k+1)/2}(z^{-3k} - z^{3k+1})$ at $Q = q^{10}, z = q^3$! Watson's quintuple product yields
    $$\frac{q(q^{10}; q^{10})_\infty (q^3, q^7; q^{10})_\infty (q^4, q^{16}; q^{20})_\infty}{(q; q)_\infty} = \frac{q(q^2; q^2)_\infty}{(q; q)_\infty (q^2, -q^3, -q^7, q^8; q^{10})_\infty} = (-q; q)_\infty \cdot q H(-q).$$

**(2)** Substituting (1) into Lemma P392 (3) cancels $(-q; q)_\infty$ term by term. At $z = 1$, $\Theta_0(1; q) = \vartheta_3(0, q)$ and $\Theta_1(1; q) = 2\psi(q^2)$, yielding $B_0(1; q) = \vartheta_3(0, q) G(-q) + 2q\psi(q^2) H(q^4)$. At $z = q$, $\Theta_0(q; q) = 2\psi(q^2)$ and $\Theta_1(q; q) = \sum_{j \in \mathbb{Z}} q^{j^2+2j} = q^{-1}\vartheta_3(0, q)$, yielding $B_0(q; q) = 2\psi(q^2) G(q^4) + \vartheta_3(0, q) H(-q)$.

**(3)** Immediate by induction in both directions $m \ge 0$ and $m < 0$ from Lemma P392 (2): $B_0(q^{m+2}; q) = q^{-m-1}(B_0(q^m; q) + B_0(q^{m+1}; q))$ and $B_0(q^m; q) = q^{m+1} B_0(q^{m+2}; q) - B_0(q^{m+1}; q)$. (Note that for $m \notin \{0, 1\}$, $B_0(q^m; q)$ is a linear combination of two weight-$\frac{1}{2}$ modular forms with distinct fractional $q$-shifts $q^{1/60}$ and $q^{-11/60}$.) $\square$

---

## 2. Unconditional proof of both unary-theta closed forms

Set $\Gamma := \Gamma_1(20) \cap \Gamma_0(160) = \left\{\begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z}) : a \equiv d \equiv 1 \pmod{20},\ 160 \mid c\right\}$. Since $-I \notin \Gamma$, $[\mathrm{SL}_2(\mathbb{Z}) : \Gamma_0(160)] = 160(1 + \frac{1}{2})(1 + \frac{1}{5}) = 288$, and $\Gamma_0(160) \to (\mathbb{Z}/20\mathbb{Z})^\times$ ($d \mapsto d \bmod 20$) is surjective with kernel $\Gamma$ of index $\varphi(20) = 8$, we have $[\mathrm{SL}_2(\mathbb{Z}) : \Gamma] = 2304$ and $[\mathrm{PSL}_2(\mathbb{Z}) : \overline{\Gamma}] = 1152$. The cusp $\infty$ has width $1$ in $\Gamma$ since $T = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} \in \Gamma$.

Recall Robins' generalized Dedekind $\eta$-function $\eta_{\delta, r}(\tau) := q^{\frac{\delta}{2} P_2(r/\delta)} (q^r, q^{\delta - r}; q^\delta)_\infty$ ($0 < r < \delta$, $P_2(t) = \{t\}^2 - \{t\} + \frac{1}{6}$), and the classical 1D theta functions
$$\Theta_{5, r}(\tau) := \sum_{n \in \mathbb{Z}} (-1)^n q^{\frac{(10n + 5 - 2r)^2}{40}} = \eta(5\tau)\,\eta_{5, r}(\tau) \quad (r \in \{1, 2\}),$$
$$\Theta_{10, r}(\tau) := \sum_{n \in \mathbb{Z}} (-1)^n q^{\frac{(5n + (5 - r)/2)^2}{5}} = \eta(10\tau)\,\eta_{10, r}(\tau) \quad (r \in \{1, 3\}),$$
$$R_s(\tau) := \sum_{n \in \mathbb{Z}} (10n + s)\, q^{\frac{(10n + s)^2}{40}} \quad (s \in \{1, 3\}),$$
where the identities $\Theta_{\delta, r} = \eta(\delta\tau)\eta_{\delta, r}$ hold directly by Jacobi's triple product (and show in particular that $\Theta_{5, r}(\tau)$ and $\Theta_{10, r}(\tau)$ never vanish on $\mathbb{H}$).

**Lemma P393 (proved, given Petersson's $\eta$-multiplier, Shimura 1973 Prop. 2.1 / Schoeneberg 1939 Thm. 2, and Robins 1994 Thm. 4).**
On $\mathbb{H}$ ($q = e^{2\pi i \tau}$), define the Watson and Bajpai summands (normalized by $\frac{\eta(\tau)^3}{\eta(2\tau)} q^{-1/60}$ for $s = 1$ and $\frac{\eta(\tau)^3}{\eta(2\tau)} q^{11/60}$ for $s = 3$):
$$W_{1,1}(\tau) := \frac{\eta(\tau)^3}{\eta(2\tau)} q^{-\frac{1}{60}} \vartheta_3(0, q) G(-q) = E_3(\tau)\,\Theta_{10, 1}(\tau)\,\Theta_{5, 2}(4\tau), \qquad W_{1,2}(\tau) := 2\frac{\eta(\tau)^3}{\eta(2\tau)} q^{\frac{59}{60}}\psi(q^2) H(q^4) = 2\frac{E_2(\tau)}{\Theta_{5, 2}(4\tau)},$$
$$W_{3,1}(\tau) := \frac{\eta(\tau)^3}{\eta(2\tau)} q^{\frac{11}{60}} \vartheta_3(0, q) H(-q) = E_3(\tau)\,\Theta_{10, 3}(\tau)\,\Theta_{5, 1}(4\tau), \qquad W_{3,2}(\tau) := 2\frac{\eta(\tau)^3}{\eta(2\tau)} q^{\frac{11}{60}}\psi(q^2) G(q^4) = 2\frac{E_2(\tau)}{\Theta_{5, 1}(4\tau)},$$
$$T_{1,1}(\tau) := \frac{\eta(\tau)^3}{\eta(2\tau)} q^{-\frac{1}{60}}\vartheta_4(0, q) G(q) = \frac{E_1(\tau)}{\Theta_{5, 1}(\tau)}, \qquad T_{3,1}(\tau) := -\frac{\eta(\tau)^3}{\eta(2\tau)} q^{\frac{11}{60}}\vartheta_4(0, q) H(q) = -\frac{E_1(\tau)}{\Theta_{5, 2}(\tau)},$$
where $E_1(\tau) := \frac{\eta(\tau)^5 \eta(5\tau)}{\eta(2\tau)^2}$, $E_2(\tau) := \frac{\eta(\tau)^3 \eta(4\tau)^2 \eta(20\tau)}{\eta(2\tau)^2}$, $E_3(\tau) := \frac{\eta(\tau) \eta(2\tau)^3}{\eta(4\tau)^2 \eta(20\tau)}$.
1. *(Holomorphicity on $\mathbb{H}$ and at all cusps.)* Every one of $W_{1,1}, W_{1,2}, T_{1,1}, R_1$ and $W_{3,1}, W_{3,2}, T_{3,1}, R_3$ is holomorphic on $\mathbb{H}$ and vanishes at every cusp $a/c \in \mathbb{Q} \cup \{\infty\}$ with invariant order $v_{a/c} \ge +\frac{1}{40} > 0$.
2. *(Identical weight-$\frac{3}{2}$ multiplier system on $\Gamma$.)* Every function in $\{W_{1,1}, W_{1,2}, T_{1,1}, R_1\}$ (for $s = 1$) and in $\{W_{3,1}, W_{3,2}, T_{3,1}, R_3\}$ (for $s = 3$) satisfies $f(\gamma\tau) = \nu_s(\gamma)(c\tau + d)^{3/2} f(\tau)$ for all $\gamma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \Gamma$, where
   $$\nu_s(\gamma) = \left(\frac{40 c}{d}\right) e^{2\pi i \frac{s^2 b d}{40}} \quad (c > 0,\ d > 0), \qquad \nu_s(T^b) = e^{2\pi i \frac{s^2 b}{40}},$$
   and $\nu_s(\gamma)^{40} = 1$ for every $\gamma \in \Gamma$.

*Proof.* First verify the algebraic $\eta/\Theta$ rewritings: $q^{-1/60} G(q) = \eta_{5,1}(\tau)^{-1} = \eta(5\tau)/\Theta_{5,1}(\tau)$, $q^{11/60} H(q) = \eta_{5,2}(\tau)^{-1} = \eta(5\tau)/\Theta_{5,2}(\tau)$, $q^{11/15} H(q^4) = \eta(20\tau)/\Theta_{5,2}(4\tau)$, $q^{-1/15} G(q^4) = \eta(20\tau)/\Theta_{5,1}(4\tau)$, and from the quintuple products of Theorem 323 (1),
$$q^{-\frac{1}{60}} G(-q) = \frac{\eta(10\tau)\eta_{10, 1}(\tau)\eta_{5, 2}(4\tau)}{\eta(2\tau)} = \frac{\Theta_{10, 1}(\tau)\Theta_{5, 2}(4\tau)}{\eta(2\tau)\eta(20\tau)}, \qquad q^{\frac{11}{60}} H(-q) = \frac{\Theta_{10, 3}(\tau)\Theta_{5, 1}(4\tau)}{\eta(2\tau)\eta(20\tau)}.$$
Substituting $\vartheta_3(0, q) = \eta(2\tau)^5/(\eta(\tau)^2\eta(4\tau)^2)$, $\vartheta_4(0, q) = \eta(\tau)^2/\eta(2\tau)$, and $q^{1/4}\psi(q^2) = \eta(4\tau)^2/\eta(2\tau)$ gives all six expressions immediately (note $\frac{1}{24} - \frac{1}{60} = \frac{1}{40}$, $\frac{1}{24} + \frac{11}{60} = \frac{9}{40}$, and $1 - \frac{1}{60} - \frac{1}{4} - \frac{11}{15} = 0$, $\frac{11}{60} - \frac{1}{4} + \frac{1}{15} = 0$).

**(1)** Holomorphicity on $\mathbb{H}$ holds because $\eta$ and $\Theta_{5, r}$ never vanish on $\mathbb{H}$. For $R_1, R_3$, every unary weight-$\frac{3}{2}$ theta function $\sum_{n \equiv h \pmod{A}} n q^{n^2/(2A)}$ is a cusp form (strictly positive invariant order at every cusp by Poisson summation). For $W_{j, \ell}$ and $T_{j, 1}$, the invariant cusp order at $a/c \in \mathbb{Q}$ ($\gcd(a, c) = 1$, $c \ge 1$) is given by $v_{a/c}(\eta(m\tau)) = \frac{\gcd(m, c)^2}{24 m}$ and Robins (1994, Theorem 4) / Siegel function valuation
$$v_{a/c}\bigl(\eta_{\delta, r}(m\tau)\bigr) = \frac{\gcd(m\delta, c)^2}{2 m \delta}\, P_2\!\left(\frac{r m a}{\gcd(m\delta, c)}\right),$$
which depends only on $g := \gcd(20, c) \in \{1, 2, 4, 5, 10, 20\}$ and $a \bmod g$. Evaluating all nine equivalence classes of $(a, g)$ gives:

| $a/c$ | $W_{1,1}$ | $W_{1,2}$ | $T_{1,1}$ | $W_{3,1}$ | $W_{3,2}$ | $T_{3,1}$ |
|---:|---:|---:|---:|---:|---:|---:|
| $1/1$ | $1/10$ | $1/10$ | $3/20$ | $1/10$ | $1/10$ | $3/20$ |
| $1/2$ | $9/40$ | $1/40$ | $1/40$ | $9/40$ | $1/40$ | $1/40$ |
| $1/4$ | $1/40$ | $9/40$ | $1/40$ | $1/40$ | $9/40$ | $1/40$ |
| $1/5$ | $3/20$ | $3/20$ | $3/20$ | $1/10$ | $1/10$ | $7/20$ |
| $2/5$ | $1/10$ | $1/10$ | $7/20$ | $3/20$ | $3/20$ | $3/20$ |
| $1/10$ | $41/40$ | $1/40$ | $1/40$ | $9/40$ | $9/40$ | $9/40$ |
| $3/10$ | $9/40$ | $9/40$ | $9/40$ | $41/40$ | $1/40$ | $1/40$ |
| $1/20$ | $1/40$ | $41/40$ | $1/40$ | $9/40$ | $9/40$ | $9/40$ |
| $3/20$ | $9/40$ | $9/40$ | $9/40$ | $1/40$ | $41/40$ | $1/40$ |

Every entry is $\ge +\frac{1}{40} > 0$.

**(2)** The set $\{\gamma \in \Gamma : c > 0, d > 0\} \cup \{T^{\pm 1}\}$ generates $\Gamma$: for any $\gamma \in \Gamma$ with $c \ne 0$, replacing $\gamma$ by $\gamma^{-1}$ if $c < 0$ ensures $c > 0$, and then $\gamma T^k$ has $d + k c > 0$ for large $k > 0$. Under $T^b$: since $(10n + s)^2 \equiv s^2 \pmod{40}$ for all $n \in \mathbb{Z}$, every $s = 1$ function multiplies by $e^{2\pi i b/40}$ and every $s = 3$ function by $e^{2\pi i \cdot 9 b/40}$.

Now take any $\gamma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \Gamma$ with $c = 160 k > 0$ and $d > 0$ ($a \equiv d \equiv 1 \pmod{20}$, so $d \equiv 1 \pmod{4}$, $\varepsilon_d = 1$, $\left(\frac{-1}{d}\right) = \left(\frac{5}{d}\right) = 1$, and $a d \equiv 1 \pmod{40}$ together with $a \equiv d \equiv 1 \pmod{20}$ implies $a \equiv d \pmod{40}$, hence $a b \equiv b d \pmod{40}$).

- **$\eta$-quotients $E_1, E_2, E_3$:** By Petersson's exact $\eta$-multiplier (**classical**), for $c_m := c/m > 0$ and $d > 0$ odd,
  $$\varepsilon_\eta\!\begin{pmatrix} a & m b \\ c_m & d \end{pmatrix} = \left(\frac{c_m}{d}\right)\exp\!\left(\frac{\pi i}{12}\Bigl[(a + d)c_m - m b d(c_m^2 - 1) + 3(d - 1 - c_m d)\Bigr]\right).$$
  Because $160 \mid c$, every $c_m$ ($m \in \{1, 2, 4, 5, 20\}$) is divisible by $8$. For each $E_j = \prod_m \eta(m\tau)^{e_m}$:
  - $E_1$ ($\sum e_m = 4$, $\sum e_m/m = \frac{21}{5}$, $\sum m e_m = 6$): the Jacobi product is $\left(\frac{5}{d}\right) = 1$; $(a+d)c\cdot\frac{21}{5} = 672 k(a+d) \equiv 0$, $-b d c^2\cdot\frac{21}{5} \equiv 0$, $12(d-1) \equiv 0$, and $-3 c d\cdot\frac{21}{5} = -2016 k d \equiv 0 \pmod{24}$, leaving $\exp(\frac{\pi i}{12}\cdot 6 b d) = e^{2\pi i \frac{10 b d}{40}}$.
  - $E_2$ ($\sum e_m = 4$, $\sum e_m/m = \frac{51}{20}$, $\sum m e_m = 27$): the Jacobi product is $\left(\frac{20}{d}\right) = 1$; $(a+d)c\cdot\frac{51}{20} = 408 k(a+d) \equiv 0$, $-b d c^2\cdot\frac{51}{20} \equiv 0$, $12(d-1) \equiv 0$, and $-3 c d\cdot\frac{51}{20} = -1224 k d \equiv 0 \pmod{24}$, leaving $\exp(\frac{\pi i}{12}\cdot 27 b d) = e^{2\pi i \frac{5 b d}{40}}$.
  - $E_3$ ($\sum e_m = 1$, $\sum e_m/m = \frac{39}{20}$, $\sum m e_m = -21$): the Jacobi product is $\left(\frac{c}{d}\right)\left(\frac{c/2}{d}\right)\left(\frac{c/20}{d}\right) = \left(\frac{40 c}{d}\right)$; $(a+d)c\cdot\frac{39}{20} = 312 k(a+d) \equiv 0$, $-b d c^2\cdot\frac{39}{20} \equiv 0$, $-3 c d\cdot\frac{39}{20} = -936 k d \equiv 0 \pmod{24}$, while $3(d-1)$ contributes $e^{\frac{\pi i}{4}(d-1)} = (-1)^{(d-1)/4} = \left(\frac{2}{d}\right)$ and $-21 \equiv 3 \pmod{24}$ contributes $e^{2\pi i \frac{5 b d}{40}}$, giving $\varepsilon(E_3; \gamma) = \left(\frac{40 c}{d}\right)\left(\frac{2}{d}\right) e^{2\pi i \frac{5 b d}{40}}$.

- **1D theta series $\Theta_{5, r}(\tau)$, $\Theta_{5, r}(4\tau)$, $\Theta_{10, r}(\tau)$, $R_s(\tau)$:** Write $\vartheta_{A, h}^{(\nu)}(\tau) := \sum_{n \equiv h \pmod{A}} n^\nu q^{n^2/(2A)}$ ($\nu \in \{0, 1\}$). By Shimura (1973, Prop. 2.1) / Schoeneberg (1939, Thm. 2), for $2 A \mid c'$ and $a' \equiv d' \equiv 1 \pmod{A}$ ($c' > 0, d' > 0$ odd, $d' \equiv 1 \pmod 4$ so $\varepsilon_{d'} = 1$):
  $$\vartheta_{A, h}^{(\nu)}\!\left(\frac{a'\tau + b'}{c'\tau + d'}\right) = \left(\frac{2 A c'}{d'}\right) e^{2\pi i \frac{h^2 b' d'}{2 A}} (c'\tau + d')^{\nu + \frac{1}{2}}\, \vartheta_{A, h}^{(\nu)}(\tau).$$
  Applying this to our six theta series (using $40 \mid c$, $40 \mid (c/4)$, and $20 \mid (c/4)$ on $\Gamma$):
  - $R_s(\tau) = \vartheta_{20, s}^{(1)}(\tau) + \vartheta_{20, s+10}^{(1)}(\tau)$ ($s \in \{1, 3\}$, noting $(s+10)^2 \equiv s^2 \pmod{40}$): multiplier $\left(\frac{40 c}{d}\right) e^{2\pi i \frac{s^2 b d}{40}}$.
  - $\Theta_{5, r}(\tau) = \vartheta_{20, 5-2r}^{(0)}(\tau) - \vartheta_{20, 15-2r}^{(0)}(\tau)$ ($r \in \{1, 2\}$, $5 - 2r \in \{3, 1\}$): multiplier $\left(\frac{40 c}{d}\right) e^{2\pi i \frac{(5-2r)^2 b d}{40}}$.
  - $\Theta_{5, r}(4\tau)$ (acting via $\gamma_4 = \begin{pmatrix} a & 4b \\ c/4 & d \end{pmatrix}$): since $\left(\frac{40(c/4)}{d}\right) = \left(\frac{40 c}{d}\right)$, multiplier $\left(\frac{40 c}{d}\right) e^{2\pi i \frac{4(5-2r)^2 b d}{40}}$.
  - $\Theta_{10, r}(\tau) = \vartheta_{10, (5-r)/2}^{(0)}(4\tau) - \vartheta_{10, (15-r)/2}^{(0)}(4\tau)$ ($r \in \{1, 3\}$, $h = (5-r)/2 \in \{2, 1\}$, noting $(h+5)^2 \cdot 4 \equiv 4 h^2 \pmod{20}$): acting via $\gamma_4$ gives $\left(\frac{20(c/4)}{d}\right) e^{2\pi i \frac{4 h^2 b d}{20}} = \left(\frac{5 c}{d}\right) e^{2\pi i \frac{8 h^2 b d}{40}} = \left(\frac{40 c}{d}\right)\left(\frac{2}{d}\right) e^{2\pi i \frac{8 h^2 b d}{40}}$.

- **Combining all factors modulo $40$:**
  - $W_{1,1} = E_3\,\Theta_{10,1}(\tau)\,\Theta_{5,2}(4\tau)$: $\left(\frac{2}{d}\right)^2 = 1$, $\left(\frac{40c}{d}\right)^3 = \left(\frac{40c}{d}\right)$, phase $(5 + 32 + 4) b d = 41 b d \equiv 1\cdot b d \pmod{40}$.
  - $W_{1,2} = 2 E_2 / \Theta_{5,2}(4\tau)$: $\left(\frac{40c}{d}\right)^{-1} = \left(\frac{40c}{d}\right)$, phase $(5 - 4) b d = 1\cdot b d \pmod{40}$.
  - $T_{1,1} = E_1 / \Theta_{5,1}(\tau)$: phase $(10 - 9) b d = 1\cdot b d \pmod{40}$.
  - $W_{3,1} = E_3\,\Theta_{10,3}(\tau)\,\Theta_{5,1}(4\tau)$: phase $(5 + 8 + 36) b d = 49 b d \equiv 9\cdot b d \pmod{40}$.
  - $W_{3,2} = 2 E_2 / \Theta_{5,1}(4\tau)$: phase $(5 - 36) b d = -31 b d \equiv 9\cdot b d \pmod{40}$.
  - $T_{3,1} = -E_1 / \Theta_{5,2}(\tau)$: phase $(10 - 1) b d = 9\cdot b d \pmod{40}$.

Thus all four $s = 1$ functions share $\nu_1(\gamma)$ and all four $s = 3$ functions share $\nu_3(\gamma)$, and $\nu_s(\gamma)^{40} = (\pm 1)^{40} e^{2\pi i s^2 b d} = 1$ on every generator, hence on all of $\Gamma$. $\square$

---

**Theorem 324 (proved, given Theorem 323, Lemma P393, and Sturm's valence formula; exact integer $q$-series verified to $q^{180}$).**
For all $|q| < 1$ and as formal power series in $q$,
$$\sum_{k \in \mathbb{Z}} \frac{q^{k^2}}{(-q; q)_k} = f_0(q) + 2\psi_0(q) = \frac{(q^2; q^2)_\infty}{(q; q)_\infty^3} \sum_{n \in \mathbb{Z}} (10n + 1)\, q^{\frac{n(5n+1)}{2}},$$
$$\sum_{k \in \mathbb{Z}} \frac{q^{k^2 + k}}{(-q; q)_k} = f_1(q) + 2\psi_1(q) = \frac{(q^2; q^2)_\infty}{(q; q)_\infty^3} \sum_{n \in \mathbb{Z}} (10n + 3)\, q^{\frac{n(5n+3)}{2}}.$$
Moreover, the two Bajpai bridge identities hold unconditionally:
$$\vartheta_3(0, q)\, G(-q) - \vartheta_4(0, q)\, G(q) = 2q\,\psi(q^2)\, H(q^4), \qquad \vartheta_3(0, q)\, H(-q) + \vartheta_4(0, q)\, H(q) = 2\,\psi(q^2)\, G(q^4).$$

*Proof.* By Theorem 323 (2), multiplying $B_0(1; q) - \frac{(q^2; q^2)_\infty}{(q; q)_\infty^3}\sum (10n+1) q^{n(5n+1)/2}$ by $\frac{\eta(\tau)^3}{\eta(2\tau)} q^{-1/60}$ gives $h_1(\tau) := W_{1,1}(\tau) + W_{1,2}(\tau) - R_1(\tau)$. Similarly define $h_3 := W_{3,1} + W_{3,2} - R_3$, $h_1^{\mathrm{br}} := W_{1,1} - T_{1,1} - W_{1,2}$, and $h_3^{\mathrm{br}} := W_{3,1} - T_{3,1} - W_{3,2}$.

By Lemma P393, each $h \in \{h_1, h_3, h_1^{\mathrm{br}}, h_3^{\mathrm{br}}\}$ is a holomorphic weight-$\frac{3}{2}$ cusp form on $\Gamma$ with multiplier $\nu_s$ satisfying $\nu_s(\gamma)^{40} = 1$. Hence $H(\tau) := h(\tau)^{40}$ is a holomorphic modular form of even weight $K = 60$ on $\pm\Gamma \subset \mathrm{SL}_2(\mathbb{Z})$ with **trivial** multiplier (since $(-1)^{60} = +1$). By the valence formula for $M_{60}(\pm\Gamma)$ (Sturm 1987, Thm. 1), if $H \not\equiv 0$ then its invariant vanishing order at $\infty$ (cusp width $1$) satisfies
$$\operatorname{ord}_\infty(H) \le \frac{60}{12}[\mathrm{PSL}_2(\mathbb{Z}) : \overline{\Gamma}] = 5 \cdot 1152 = 5760, \qquad \text{so} \qquad \operatorname{ord}_\infty(h) = \frac{1}{40}\operatorname{ord}_\infty(H) \le 144.$$
Exact integer power-series arithmetic (`psi_star/v282/verify_bilateral_zfamily.py`, Check 3) confirms that all four functions have vanishing $q$-coefficients through $q^{180}$ (i.e. $\operatorname{ord}_\infty(h) > 180 > 144$). Therefore $h_1 = h_3 = h_1^{\mathrm{br}} = h_3^{\mathrm{br}} \equiv 0$ identically on $\mathbb{H}$. Dividing by the non-vanishing prefactors $\frac{\eta(\tau)^3}{\eta(2\tau)} q^{-1/60}$ and $\frac{\eta(\tau)^3}{\eta(2\tau)} q^{11/60}$ completes the proof. $\square$

---

## 3. Uniform bound on $f(w; q)$, hyperbolic volume growth of $\mathcal{B}(z; q)$, and non-modularity

**Lemma P394 (proved — pure paper, certificate-free).**
For every $\varepsilon \in [10^\circ, 90^\circ]$, every $x = |x| e^{i\varepsilon}$ ($|x| > 0$), and every $w \in \mathbb{C}$ with $|w| \le 1$,
$$\bigl|f(w; e^{2\pi i x})\bigr| \le e^{V(\varepsilon)}\!\left(1 + \frac{\sqrt{5}}{2\sqrt{|x|\sin\varepsilon}}\right), \qquad V(\varepsilon) := \frac{1}{\sin\varepsilon}\!\left(1 + \frac{e^{-\pi\tan\varepsilon}}{1 - e^{-\frac{\pi}{2}\tan\varepsilon}}\right)$$
(with $V(90^\circ) := 1$). By conjugation $\overline{f(w; e^{2\pi i x})} = f(\bar{w}; e^{2\pi i(-\bar{x})})$, the same bound holds on $\varepsilon \in [90^\circ, 170^\circ]$ with $V(180^\circ - \varepsilon)$ in place of $V(\varepsilon)$.

*Proof.* Set $s := \sin\varepsilon > 0$, $c := \cos\varepsilon \ge 0$, $\delta := 2\pi|x| > 0$, $u_k := \delta k$, and $\phi(v) := -\log|1 + e^{(-s + i c) v}|$ ($v \ge 0$), so $-\log|(-q; q)_k| = \sum_{j=1}^k \phi(j\delta)$.

If $\varepsilon = 90^\circ$, then $q = e^{-\delta} \in (0, 1)$, $(-q; q)_k \ge 1$, and $|f(w; q)| \le \sum_{k=0}^\infty e^{-\delta k^2} \le 1 + \frac{1}{2}\sqrt{\pi/\delta} = 1 + \frac{1}{2\sqrt{2|x|}} < e(1 + \frac{\sqrt{5}}{2\sqrt{|x|}})$.

Now assume $\varepsilon \in [10^\circ, 90^\circ)$, so $c > 0$ and $t := \tan\varepsilon \ge \tan 10^\circ$.
1. *Total variation of $\phi$:* For $v \ge 0$, $|\phi'(v)| = \left|\operatorname{Re}\frac{(-s + i c) e^{(-s + i c) v}}{1 + e^{(-s + i c) v}}\right| \le \frac{e^{-s v}}{|1 + e^{(-s + i c) v}|}$. On $[0, \frac{\pi}{2c}]$, $\cos(c v) \ge 0$ implies $|1 + e^{(-s+ic)v}| \ge 1$; on $[\frac{\pi}{2c}, \infty)$, $|1 + e^{(-s+ic)v}| \ge 1 - e^{-s v} \ge 1 - e^{-\frac{\pi}{2} t}$. Hence
   $$\int_0^\infty |\phi'(v)|\,dv \le \int_0^{\pi/(2c)} e^{-s v}\,dv + \frac{1}{1 - e^{-\frac{\pi}{2} t}}\int_{\pi/(2c)}^\infty e^{-s v}\,dv = \frac{1 - e^{-\frac{\pi}{2} t}}{s} + \frac{e^{-\frac{\pi}{2} t}}{s(1 - e^{-\frac{\pi}{2} t})} = V(\varepsilon).$$
   Since $|\delta\phi(j\delta) - \int_{(j-1)\delta}^{j\delta} \phi(v)\,dv| \le \delta\int_{(j-1)\delta}^{j\delta}|\phi'(v)|\,dv$ on each step, summing over $1 \le j \le k$ gives
   $$\sum_{j=1}^k \phi(j\delta) \le \frac{1}{\delta}\, g_2(u_k; \varepsilon) + V(\varepsilon), \qquad g_2(u; \varepsilon) := \int_0^u \phi(v)\,dv.$$
2. *Proof that $g_2(u; \varepsilon) \le \frac{9}{10} u^2 s$ for all $u \ge 0$:* Put $r_0 := e^{-\frac{\pi}{2} t}$.
   - On $[0, \frac{\pi}{2c}]$: $\cos(c v) \ge 0 \implies \phi(v) \le 0$, so $g_2(u; \varepsilon) \le 0 \le \frac{9}{10} u^2 s$. Moreover, since $r \mapsto 1 + 2 r\cos\theta + r^2$ increases for $r > 0, \cos\theta \ge 0$ and $e^{-v s} \ge r_0$ on $[0, \frac{\pi}{2c}]$,
     $$g_2\!\left(\frac{\pi}{2c}; \varepsilon\right) \le -\frac{1}{c}\int_0^{\pi/2} \log|1 + r_0 e^{i\theta}|\,d\theta = -\frac{\mathrm{Ti}_2(r_0)}{c} \le -\frac{r_0 - \frac{1}{9} r_0^3}{c},$$
     using termwise integration of $\log|1 + r_0 e^{i\theta}| = \operatorname{Re}\sum_{n \ge 1}\frac{(-1)^{n-1}}{n} r_0^n e^{i n\theta}$ to obtain the alternating series $\mathrm{Ti}_2(r_0) = \sum_{j \ge 0} \frac{(-1)^j r_0^{2j+1}}{(2j+1)^2} \ge r_0 - \frac{1}{9} r_0^3$.
   - On every positive half-period $P_m = [(2m - \frac{1}{2})\frac{\pi}{c}, (2m + \frac{1}{2})\frac{\pi}{c}]$ ($m \ge 1$), $\phi(v) \le 0$.
   - On every negative half-period $I_m = [(2m + \frac{1}{2})\frac{\pi}{c}, (2m + \frac{3}{2})\frac{\pi}{c}]$ ($m \ge 0$), write $c v = (2m + 1)\pi + \theta$ ($\theta \in [-\frac{\pi}{2}, \frac{\pi}{2}]$) and $r = e^{-v s} > 0$. By the algebraic identity
     $$|1 - r e^{i\theta}|^2 = (\cos\theta - r)^2 + \sin^2\theta \ge \sin^2\theta,$$
     we have $\phi(v) = -\log|1 - r e^{i\theta}| \le -\log|\sin\theta|$ pointwise. By symmetry and Euler's integral $\int_0^{\pi/2}(-\log\sin\theta)\,d\theta = \frac{\pi}{2}\log 2$, each half of $I_m$ contributes at most $\frac{\pi\log 2}{2c}$ and the whole interval $I_m$ contributes at most $\frac{\pi\log 2}{c}$.
   - Now check $c\bigl(g_2(u; \varepsilon) - \frac{9}{10} u^2 s\bigr) \le 0$ on every remaining interval:
     - On $I_0^- = [\frac{\pi}{2c}, \frac{\pi}{c}]$ ($u \ge \frac{\pi}{2c}$): bounded by $h_1(t) := -(r_0 - \frac{1}{9} r_0^3) + \frac{1}{2}\pi\log 2 - \frac{9\pi^2}{40} t$. Since $\frac{d}{dt}[-(r_0 - \frac{1}{9} r_0^3)] = \frac{\pi}{2} r_0(1 - \frac{1}{3} r_0^2) \le \frac{\pi}{3} < 1.05 < 2.22 < \frac{9\pi^2}{40}$, $h_1'(t) < 0$ for all $t > 0$, and $h_1(\tan 10^\circ) = -0.01244\dots < 0$.
     - On $I_0^+ = [\frac{\pi}{c}, \frac{3\pi}{2c}]$ ($u \ge \frac{\pi}{c}$): bounded by $h_2(t) := -(r_0 - \frac{1}{9} r_0^3) + \pi\log 2 - \frac{9\pi^2}{10} t$, with $h_2'(t) \le \frac{\pi}{3} - \frac{9\pi^2}{10} < 0$ and $h_2(\tan 10^\circ) = -0.09833\dots < 0$.
     - On $I_m$ ($m \ge 1$, $u \ge (2m + \frac{1}{2})\frac{\pi}{c}$): bounded by $(m + 1)\pi\log 2 - \frac{9}{10}(2m + \frac{1}{2})^2\pi^2 t$. Since $8(2m + \frac{1}{2})^2 - 25(m + 1) = (m - 1)(32 m + 23) \ge 0$ for all $m \ge 1$, this is at most $(m + 1)\bigl(\pi\log 2 - \frac{45\pi^2}{16}\tan 10^\circ\bigr) < -2.71(m + 1) < 0$.
     - On $P_m$ ($m \ge 1$): $g_2(u; \varepsilon) - \frac{9}{10} u^2 s$ is strictly decreasing from its negative value at the right endpoint of $I_{m-1}$.
3. *Summing over $k \ge 0$:* Since $|w| \le 1$, $|q|^{k^2} = e^{-u_k^2 s/\delta}$, and $g_2(u_k; \varepsilon) - u_k^2 s \le -\frac{1}{10} u_k^2 s = -\frac{1}{10}\delta^2 s k^2$,
   $$|f(w; e^{2\pi i x})| \le e^{V(\varepsilon)} \sum_{k=0}^\infty e^{-\frac{\pi}{5}|x|\sin\varepsilon\cdot k^2} \le e^{V(\varepsilon)}\!\left(1 + \int_0^\infty e^{-\frac{\pi}{5}|x|\sin\varepsilon\cdot u^2}\,du\right) = e^{V(\varepsilon)}\!\left(1 + \frac{\sqrt{5}}{2\sqrt{|x|\sin\varepsilon}}\right). \qquad \square$$

---

**Theorem 325 (proved, given Lemma P392, Lemma P394, and `v279` Lemma P383, Theorem 315, and Corollary 147).**
1. *(Ray asymptotics and growth law of $\mathcal{B}(e^{2\pi i a}; e^{2\pi i x})$.)* Fix $a \in (0, 1)$ and $\varepsilon \in [10^\circ, 90^\circ)$, and let $x = |x| e^{i\varepsilon} \to 0$.
   - If $r_g(a, \varepsilon) > 0$, then $\mathcal{B}(e^{2\pi i a}; e^{2\pi i x}) = T_{\mathrm{grow}}(a, x)\bigl(1 + O(|x|)\bigr)$ and
     $$\lim_{|x|\to 0} 2\pi|x|\,\log\bigl|\mathcal{B}(e^{2\pi i a}; e^{2\pi i x})\bigr| = r_g(a, \varepsilon) = \operatorname{Vol}(e^{2\pi i a})\cos\varepsilon + \operatorname{Re}\!\left(V(w_0(a)) + \tfrac{\pi^2}{12}\right)\sin\varepsilon > 0.$$
   - If $r_k(a, \varepsilon) > 0$, then $\mathcal{B}(e^{2\pi i a}; e^{2\pi i x}) = T_{\mathrm{ker}}(a, x)\bigl(1 + O(|x|)\bigr)$ and the limit equals $r_k(a, \varepsilon) > 0$.
   - If $\max(r_g(a, \varepsilon), r_k(a, \varepsilon)) \le 0$, then $\limsup_{|x|\to 0} 2\pi|x|\,\log|\mathcal{B}(e^{2\pi i a}; e^{2\pi i x})| \le 0$.
   On the conjugate ray $\arg x = 180^\circ - \varepsilon$ ($\varepsilon \in [10^\circ, 90^\circ)$), the identical statements hold with $a$ replaced by $1 - a$.
2. *(Uniform positive volume-driven growth on a $7^\circ$ sector for every $a \in (0, 1)$.)* For every $a \in [\frac{1}{2}, 1)$ and every $\varepsilon \in [10^\circ, 17^\circ]$,
   $$r_g(a, \varepsilon) \ge \min\!\left(v_3\cos\varepsilon - \frac{\pi^2}{3}\sin\varepsilon,\ \frac{\pi^2}{60}\sin\varepsilon\right) > 0,$$
   where $v_3 = \operatorname{Cl}_2(\frac{\pi}{3}) = 1.0149416\dots$ is Gieseking's constant. Symmetrically, for every $a \in (0, \frac{1}{2}]$ and every $\varepsilon \in [10^\circ, 17^\circ]$, $r_g(1 - a, \varepsilon) > 0$ on the left ray $\arg x = 180^\circ - \varepsilon$.

*Proof.* **(1)** By Lemma P392 (1), $\mathcal{B}(z; q) = F(z; q) + \frac{1}{2z} f(q/z; q)$. For $z = e^{2\pi i a}$ and $q = e^{2\pi i x}$ ($|q| < 1$), $w := q/z$ satisfies $|w| = |q| < 1$, so Lemma P394 gives $|\frac{1}{2z} f(q/z; q)| = O_\varepsilon(|x|^{-1/2})$. By `v279` Theorem 315 and Corollary 147, if $r_g(a, \varepsilon) > 0$ (resp. $r_k(a, \varepsilon) > 0$) then $F(z; q) = T_{\mathrm{grow}}(a, x)(1 + O(|x|))$ (resp. $T_{\mathrm{ker}}(a, x)(1 + O(|x|))$), whose magnitude grows exponentially as $|x|^{-1/2} e^{r_g/(2\pi|x|)}$ (resp. $|x|^{-1/2} e^{r_k/(2\pi|x|)}$), swamping the $O_\varepsilon(|x|^{-1/2})$ remainder by an exponentially small factor; if $\max(r_g, r_k) \le 0$ then both $F$ and $f$ are $O_\varepsilon(|x|^{-1/2})$. The conjugate ray follows from $\mathcal{B}(e^{2\pi i a}; e^{2\pi i(-\bar{x})}) = \overline{\mathcal{B}(e^{2\pi i(1-a)}; e^{2\pi i x})}$.

**(2)** Recall from `v279` Lemma P383 that $r_0(a) = \operatorname{Re} w_0(a)$ and $\eta_0(a) = \operatorname{Im} w_0(a)$ are strictly decreasing on $(0, 1)$. Since $\frac{d}{da} V(w_0(a)) = -2\pi i w_0(a) = 2\pi\eta_0(a) - 2\pi i r_0(a)$, we have
$$\frac{\partial}{\partial a} r_g(a, \varepsilon) = 2\pi\bigl(r_0(a)\cos\varepsilon + \eta_0(a)\sin\varepsilon\bigr), \qquad \frac{\partial^2}{\partial a^2} r_g(a, \varepsilon) = 2\pi\bigl(r_0'(a)\cos\varepsilon + \eta_0'(a)\sin\varepsilon\bigr) < 0$$
for all $a \in (0, 1)$ and $\varepsilon \in (0^\circ, 90^\circ)$. Hence $a \mapsto r_g(a, \varepsilon)$ is strictly concave on $[\frac{1}{2}, 1]$, so its minimum on $[\frac{1}{2}, 1]$ is attained at one of the endpoints:
- At $a = \frac{1}{2}$: $W_0(\frac{1}{2}) = e^{2\pi i/3}$, $w_0(\frac{1}{2}) = \frac{2\pi i}{3}$, $\operatorname{Vol}(-1) = v_3$, and $\operatorname{Re}(V(\frac{2\pi i}{3}) + \frac{\pi^2}{12}) = \frac{2\pi^2}{9} - \frac{2\pi^2}{3} + \frac{\pi^2}{36} + \frac{\pi^2}{12} = -\frac{\pi^2}{3}$, so $r_g(\frac{1}{2}, \varepsilon) = v_3\cos\varepsilon - \frac{\pi^2}{3}\sin\varepsilon > 0$ for all $\varepsilon < \arctan(3 v_3/\pi^2) = 17.1453^\circ$ (at $17^\circ$: $+0.00873 > 0$).
- At $a = 1$: $\operatorname{Vol}(1) = 0$ and $\operatorname{Re}(V(w_0(1)) + \frac{\pi^2}{12}) = \frac{\pi^2}{60}$ (`v279` Theorem 313 (3) (i)), so $r_g(1, \varepsilon) = \frac{\pi^2}{60}\sin\varepsilon > 0$ for all $\varepsilon \in (0^\circ, 90^\circ]$. $\square$

---

**Corollary 150 (proved, given Theorem 325 — settling Part (3) of `open-questions.md` line 34 and Watson 1937 p. 299 on $S^1 \setminus \{1\}$).**
1. For **every** $a \in (0, 1)$, the function $\tau \mapsto \mathcal{B}(e^{2\pi i a}; e^{2\pi i \tau})$ is **not** a weakly holomorphic modular form (of any weight $k \in \frac{1}{2}\mathbb{Z}$, on any finite-index subgroup $\Gamma' \subset \mathrm{SL}_2(\mathbb{Z})$, with any unitary multiplier or fractional $q$-shift $q^\alpha$).
2. More generally, for **every** $a \in (0, 1)$, $\tau \mapsto \mathcal{B}(e^{2\pi i a}; e^{2\pi i \tau})$ is **not** the specialization $\zeta = a$ (up to any $q^\alpha$) of any weak Jacobi form $\phi(\tau, \zeta)$ (of any weight $k \in \frac{1}{2}\mathbb{Z}$ and index $m \in \frac{1}{2}\mathbb{Z}_{\ge 0}$, on any finite-index subgroup $\Gamma' \subset \mathrm{SL}_2(\mathbb{Z})$). In particular, **neither $\mathcal{B}(e^{2\pi i \zeta}; e^{2\pi i \tau})$ nor $B_0(e^{2\pi i \zeta}; e^{2\pi i \tau})$ is a weak Jacobi form in $(\tau, \zeta)$**.
3. At $z = -1$ ($a = \frac{1}{2}$), the alternating bilateral series $\mathcal{B}(-1; q) = \psi_1^*(q) - \frac{1}{2} f_1^*(q)$ is non-modular, with exact ray growth rate $v_3\cos\varepsilon - \frac{\pi^2}{3}\sin\varepsilon > 0$ on $\varepsilon \in [10^\circ, 17^\circ]$.

*Proof.* **(1)–(2)** Suppose $\mathcal{B}(e^{2\pi i a}; e^{2\pi i \tau}) = e^{2\pi i \alpha \tau} \phi(\tau, a)$ for a weak Jacobi form $\phi(\tau, \zeta)$ of weight $k$, index $m \in \frac{1}{2}\mathbb{Z}_{\ge 0}$, on a finite-index subgroup $\Gamma' \subset \mathrm{SL}_2(\mathbb{Z})$ (taking $m = 0$ covers weakly holomorphic modular forms). Under the $S$-transformation $\tau \mapsto -1/\tau$, $\phi(\tau, \zeta) = \tau^{-k} e^{-2\pi i m \zeta^2/\tau} \phi_S(-1/\tau, \zeta/\tau)$, where $\phi_S(\tilde{\tau}, \tilde{\zeta}) = \sum_{n \ge n_0} \sum_{r \in \mathbb{Z}} c(n, r) e^{2\pi i(n\tilde{\tau} + r\tilde{\zeta})}$ ($n \in \frac{1}{N}\mathbb{Z}$, $N$ the cusp width of $0$ in $\Gamma'$) satisfies the weak Jacobi support condition $4 m n - r^2 \ge -D_0$ (or $r = 0$ if $m = 0$). Evaluating at $\zeta = a \in \mathbb{R}$,
$$\phi(\tau, a) = \tau^{-k} \sum_{n, r} c(n, r)\, e^{\frac{2\pi i}{\tau}\lambda(n, r)}, \qquad \lambda(n, r) := r a - n - m a^2 \in \mathbb{R}.$$
Since $4 m n - r^2 \ge -D_0$ implies $r = O(\sqrt{n})$, we have $\lambda(n, r) \to -\infty$ as $n \to \infty$, so for every $L \in \mathbb{R}$ only finitely many $(n, r)$ have $c(n, r) \ne 0$ and $\lambda(n, r) \ge L$. Grouping terms with equal $\lambda$ yields a unique maximal exponent $\lambda_{\max} \in \mathbb{R}$ with nonzero grouped coefficient $A_{\lambda_{\max}} \ne 0$ (since $\mathcal{B}(e^{2\pi i a}; q) \not\equiv 0$) and a strictly positive gap $\delta := \lambda_{\max} - \sup\{\lambda < \lambda_{\max} : A_\lambda \ne 0\} > 0$. Because $\operatorname{Re}(2\pi i \lambda / \tau) = \frac{2\pi \lambda \sin\varepsilon}{|x|}$ for $\tau = |x| e^{i\varepsilon}$ and $\lambda \in \mathbb{R}$, we obtain along **every** ray $\varepsilon \in (0^\circ, 180^\circ)$:
$$\phi(|x| e^{i\varepsilon}, a) = A_{\lambda_{\max}} \tau^{-k} e^{\frac{2\pi i \lambda_{\max}}{\tau}}\bigl(1 + O(e^{-2\pi\delta\sin\varepsilon/|x|})\bigr) \implies \lim_{|x|\to 0} \frac{2\pi|x|}{\sin\varepsilon}\log\bigl|e^{2\pi i\alpha\tau}\phi(|x| e^{i\varepsilon}, a)\bigr| = 4\pi^2 \lambda_{\max},$$
which is **constant in $\varepsilon$**. By Theorem 325, however, on the $7^\circ$-wide interval $[10^\circ, 17^\circ]$ (if $a \ge \frac{1}{2}$) or $[163^\circ, 170^\circ]$ (if $a \le \frac{1}{2}$, replacing $\varepsilon$ by $180^\circ - \varepsilon$), the same limit for $\mathcal{B}(e^{2\pi i a}; e^{2\pi i x})$ equals $\operatorname{Vol}(e^{2\pi i a})\cot\varepsilon + \operatorname{Re}(V(w_0(a_*)) + \frac{\pi^2}{12})$, which is **strictly decreasing** in $\varepsilon$ since $\operatorname{Vol}(e^{2\pi i a}) > 0$ for all $a \in (0, 1)$, a contradiction.

Finally, if $B_0(e^{2\pi i \zeta}; e^{2\pi i \tau})$ were a weak Jacobi form of weight $k$ and index $m$, then by Lemma P392 (1) and the elliptic transformation $\phi(\tau, \tau - \zeta) = e^{-2\pi i m(\tau - 2\zeta)} \phi(\tau, -\zeta)$, the function $\mathcal{B}(e^{2\pi i \zeta}; e^{2\pi i \tau}) = \frac{1}{2} e^{-2\pi i \zeta} B_0(e^{2\pi i(\tau - \zeta)}; e^{2\pi i \tau})$ would satisfy the same constant-slope law at every $\zeta = a \in (0, 1)$, contradicting (2).

**(3)** Specialization of Theorem 325 (1)–(2) and (1) to $a = \frac{1}{2}$, where $\mathcal{B}(-1; q) = F(-1; q) - \frac{1}{2} f(-q; q) = \psi_1^*(q) - \frac{1}{2} f_1^*(q)$. $\square$

---

**Corollary 151 (proved, given Lemma P392 and `v231` Theorem 242 — radial limits at even roots of unity).** *(Corrected 27 Dec 2026 after the Lean session found an explicit counterexample at $\zeta = -1, z = i/10$ in `lean/MockTheta/N77U6C151.lean`: the original statement omitted the condition $|z| \ge 1$.)*
For every primitive even-order root of unity $\zeta$ of order $2k$ ($k \ge 1$) and every $z \in \mathbb{C}$ with $|z| \ge 1$ (and at $\zeta = -1$ for every $|z| > \frac{1}{2}$), as $q \to \zeta$ radially inside the unit disc,
$$\lim_{q \to \zeta} \bigl(f(z; q) - B_0(z; q)\bigr) = -\frac{2\zeta}{z}\sum_{n=0}^{k-1} \left(\frac{\zeta}{z}\right)^n \zeta^{\frac{n(n+1)}{2}} (-\zeta; \zeta)_n.$$

*Proof.* By Lemma P392 (1), $f(z; q) - B_0(z; q) = -\frac{2q}{z} F(q/z; q)$. For $|z| \ge 1$ (so $|1/z| \le 1$) and $q = r\zeta$ ($0 < r < 1$), each $n$-th term has modulus bounded uniformly by $r^{n(n+1)/2} |(-r\zeta; r\zeta)_n|$ and vanishes termwise for $n \ge k$ since $1 + \zeta^k = 0$; dominated convergence (as in `v231` Theorem 242, which covers all $|w| \le 1$) sends the tail $n \ge k$ to $0$, leaving the finite sum $0 \le n \le k - 1$. At $\zeta = -1$ ($k = 1$), pairing consecutive factors $r^j(1 - r^j)\cdot r^{j+1}(1 + r^{j+1}) \le \frac{1}{4}$ bounds the $n$-th term by $(2|z|)^{-n}$ (proved in `lean/MockTheta/N77U6C151.lean`), extending the limit to all $|z| > \frac{1}{2}$, whereas at $z = i/10$ the even-index terms are positive reals and $F(q/z; q)$ is unbounded as $r \to 1^-$. $\square$

*Remark.* Corollary 151 generalizes Bajpai et al. (2015, Thm. 1.1(a)) verbatim from $z \in \{1, q\}$ to all $|z| \ge 1$ (in particular all $z \in S^1$), while Theorem 325 & Corollary 150 reveal the sharp dichotomy: the bilateral partner $B_0(z; q)$ is modular on the discrete lattice $z \in q^{\mathbb{Z}}$ (Theorem 323) and loses modularity completely on $S^1 \setminus \{1\}$.

---

## 4. Verification summary

`psi_star/v282/verify_bilateral_zfamily.py` (captured in `psi_star/v282/run_log.txt`, 5.47 s, all 5 checks pass):
- **Check 1 (Lemma P392):** Splitting, duality, all three $q$-difference equations, master theta–$U$ identity (numerically to $2 \cdot 10^{-31}$ and symbolically in $z$ mod $q^{13}$ with residual `0`), and both $z = -1, -q$ single sums to $6 \cdot 10^{-31}$.
- **Check 2 (Theorem 323):** Pairs C and D verified symbolically for $n = 0 \dots 6$; all four $U$-identities and both Watson two-term formulas to $4 \cdot 10^{-31}$; lattice recurrence $B_0(q^m; q)$ for $-3 \le m \le 4$ to relative error $5.4 \cdot 10^{-31}$.
- **Check 3 (Lemma P393 & Theorem 324):** Exact index $[\mathrm{PSL}_2(\mathbb{Z}) : \overline{\Gamma}] = 1152$, Sturm bound $144$, cusp valuation table ($\min = 1/40$ across all 9 cusp classes), multiplier formulas across 13 matrices in $\Gamma$ (max error $1.48 \cdot 10^{-24}$), and exact integer $q$-series equality to $q^{180}$ for $W_{1,1} + W_{1,2} = R_1$, $W_{3,1} + W_{3,2} = R_3$, and both Bajpai bridge identities.
- **Check 4 (Lemma P394):** Euler's integral $\pi\log 2 = 2.17758609$, endpoint inequalities $h_1(\tan 10^\circ) = -0.01244 < 0$, $h_2(\tan 10^\circ) = -0.09833 < 0$, $m \ge 1$ coefficient $-2.71694 < 0$, and direct evaluation of $|f(w; e^{2\pi i x})|/\text{bound} \le 0.0643$ across 20 $(\varepsilon, w)$ pairs.
- **Check 5 (Theorem 325 & Corollaries 150–151):** Critical angle $17.1453^\circ$, endpoint bounds $r_g(\frac{1}{2}, 17^\circ) = +0.008729 > 0$ and $r_g(1, 10^\circ) = +0.028564 > 0$, direct $q$-series test of $\mathcal{B}(e^{2\pi i a}; e^{2\pi i x})/T_{\mathrm{grow}}$ at $a \in \{0.5, 0.7, 0.9\}$ (right rays) and $a = 0.25$ (left ray $168^\circ$, relative error $\le 0.013$), and radial limits at $\zeta_4, \zeta_6$ ($z = e^{2\pi i \cdot 0.37}$).
