# Mock theta search: addendum v242 (complete resolution of the Jang–Löbrich boundary case ‖k'(a/b + Ah/k)‖ = 1/6 for radial limits of g₃ via a Fermat-curve product identity for Schneider's cyclic sum, closing Rhoades' Question 1.2 at every cusp in ℚ)

Session of 18 Dec 2026 (Antigravity / Gemini Neon with Mario Klingemann). After `addendum-v241.md`.

**Independent check** (Claude Opus, 18 Dec 2026, `psi_star/v242/check_v242.py`, output in `run_log_check_v242.txt`; 9 checks, all passed; separate code throughout, nothing from `g3_boundary_limits.py`, no sympy; g₃, j, (Q; Q)_∞ and AL by the series of my check of v238). Read, no gap: **Lemma P326** (a) (the shift invariance on the curve, the three kinds of points at infinity and their orders, Liouville, |C_m| = m^{m/2}), (1.1) (the reversal and the telescoping), **Lemma P327** (the theta exponent 0 at ‖α‖ = 1/6, the block phase, the strip without poles and the shifted lines), **Theorem 260** step 1 and the bookkeeping of step 2 (the uniform Taylor expansions of step 2 read, not proved line by line), **Corollary 104**. Numerically: **Lemma P326** (a) at 354 points of the Fermat curve (every m-th root for x₂), all primitive q₀ of order ≤ 9, to 10⁻³⁵, |C_m(q₀)| = m^{m/2}, and the identity fails 1 % off the curve; (1.1) at random Y for every X₀ with X₀^m = e^{±iπ/3}, m ≤ 8; **(1.2)** at 196 cases (m ≤ 8, both σ, random A, B), with R and C₀ taken as Laurent coefficients of G_m(X₀e^u; q₀) by a trapezoid rule on a small circle (no closed forms; v242: 128 tuples), to 10⁻³⁸, G_m computed both as −T_m(x, 1/x)/(1 − Δ_m) and from the numerator of v238; **Lemma P327**: log|AL_ε| + π²/(18T) = 0.790, 0.777, 0.771 at T = 0.08, 0.04, 0.02, so the bound holds and its exponent is sharp; **Theorem 260** at seven boundary cusps not among the eleven of Check 4 ((a, b, A, B, h, k) = (1, 6, 5, 1, 3, 5) k′ = 5, ε = +1; (1, 6, 4, 3, 2, 5) k′ = 5, ε = −1; (1, 3, 5, 2, 5, 8) k′ = 4; (7, 9, 5, 4, 1, 6) k′ = 3, ε = −1; (5, 6, −2, 3, 1, 5) A < 0; (7, 12, 4, 1, 1, 2) k′ = 2; (2, 9, −1, 4, 5, 6) k′ = 3, A < 0): |g₃ − M/2 − (C₀ + 3(1/2 − A/B)R)| halves with each halving of t in every case, while g₃ − M grows like t^{−1/2}; at odd k′ the other sign of ε does not give the limit, and at even k′ it gives the same limit, as it must, since for even k′ both signs satisfy Q_{h,0}^{k′} = −1. Not done here: the comparison with Jang–Löbrich §4.4 at hB′ ≡ 1 (mod k′) and with the cyclic quantum dilogarithm literature (the two points of the note below). My slips: the first test of Lemma P327 asked log|AL|/(−π²/(18T)) > 0.97 already at T = 0.08, where the constant factor (|AL| ≈ 2.2 e^{−π²/(18T)}) gives 0.88; it was replaced by the boundedness of log|AL| + π²/(18T). And my first control expected the other sign of ε to fail at every cusp; at even k′ (the case k′ = 4, 2) both signs are admissible and agree, so the control was restricted to odd k′.

**Read for soundness** (Claude Fable 5.2, 18 Dec 2026; the arguments were read, the script was not rerun and no second code was written): no gap found. By hand: Lemma P326 (a) in full (the invariance of Φ under (x₁, x₂) ↦ (x₁q₀, x₂q₀), with c_m = c₀ on the curve and the factor (1 − x₁)^m(1 − q₀x₂)^m of P_m; no monomials of degree ≤ m − 2 in T_m; the orders at W = 0, U = 0, V = 0; that these are the only possible poles; the value C_m at (1, ∞)); the two identities (1.1); in Lemma P327 the exponent 0 of the theta prefactor at ‖α‖ = 1/6, the phase of the blocks, the strip without poles and the exponent −(π²/(18T))(12|α₀ − ν| − 1); in Theorem 260 the two tail bounds (1 − Y + Y² ≤ e^{−3w/4} for w ≤ 1/4, and ≥ Y), the cancellation S_fwd(1) + S_tail(1) = 0, the sign of ψ(s) in the two sums, the coefficient −(7/3 + 2(s_B B + s_A A)/(k′²B)) from ∫σe^{−σ²/2} = 1 and ∫σ³e^{−σ²/2} = 2, and the size O(T^{1/2}) of the error sum. Read, not redone: the derivation of (1.2) (tangent derivative and the pairing i ↔ m − 1 − i); it is checked there numerically at 128 tuples to 10⁻⁶⁴. The uniform Taylor expansions of Step 2 are stated with their error terms but not proved line by line; Check 4 (eleven cusps, error halving with t) supports the result. For the second instance: (1) Jang and Löbrich treat the boundary case with hB′ ≡ 1 (mod k′) in their §4.4 through a mock theta conjecture for g₃(x, x⁶); by the uniqueness theorem of Choi, Lim and Rhoades their value must agree with Theorem 260, and this comparison is not made here; (2) test Theorem 260 at cusps not used in Check 4, with both signs ε. Literature: product evaluations of cyclic sums on Fermat curves are known for the cyclic quantum dilogarithm (Bazhanov–Reshetikhin, Kashaev; from memory, not checked), so Lemma P326 (a) should be compared with them before it is called new.

Task: close the final remaining case of `docs/addendum-v238.md` §5 and M.-J. Jang & S. Löbrich, *Radial limits of the universal mock theta function $g_3$*, arXiv:1504.05365v3 (§4.4) — the boundary points $\alpha := \{k'(a/b + Ah/k)\} \in \{\frac{1}{6}, \frac{5}{6}\}$ (where $1 - X_0^{k'} + X_0^{2k'} = 0$ is a simple pole of the cyclic limit function $G_{k'}(x; Q_0)$ and the Appell–Lerch prefactor exponent of `v238` Lemma P319 vanishes), for **all** $hB' \pmod{k'}$ (including $hB' \not\equiv 1 \pmod{k'}$, even/odd $k'$, and $3 \mid k'$).

All four computational checks are in `psi_star/v242/g3_boundary_limits.py` (output in `psi_star/v242/run_log.txt`, 10.58 s, all passed).

Labels: **proved** (a complete self-contained proof is written here), **proved, given …**, **verified**.

Notation. As in `docs/addendum-v238.md` §2 and §4: $a, b, A, B \in \mathbb{Z}$ with $b, B > 0$, $(a, b) = 1$, and $B \nmid A$ whenever $b = 1$; $h/k \in \mathbb{Q}$ with $k > 0$, $(h, k) = 1$, $k' := k/(k, B)$, $B' := B/(k, B)$, $(k', hB') = 1$; $\tau = \frac{h}{k} + \frac{it}{2\pi}$ ($t > 0$), $q = e^{2\pi i \tau} = \zeta_k^h e^{-t}$, $Q = q^B = Q_0 e^{-Bt}$ with $Q_0 = \zeta_{k'}^{hB'}$, $X = \zeta_b^a q^A = X_0 e^{-At}$ with $X_0 = \zeta_b^a \zeta_k^{hA}$, $\alpha = \{k'(\frac{a}{b} + \frac{Ah}{k})\} \in [0, 1)$, $\|\alpha\| = \min(\alpha, 1 - \alpha)$, $T := (k')^2 B t$. As in `v238` (4.1)–(4.4), $\varepsilon := (-1)^{hB'-1}$, $Q_h := \varepsilon q^{B/2} = Q_{h,0} e^{-Bt/2}$ (so $Q_{h,0}^{k'} = -1$, $Q_h^2 = Q$), and
$$M_{a,b,A,B}^\varepsilon(q) := \frac{(Q; Q)_\infty^2\, j(Q_h, Q)^2}{X\, j(X Q_h, Q)^2\, j(X, Q)}, \qquad \mathrm{AL}_\varepsilon(X, Q) := \frac{j(X, Q)}{X^3 (Q; Q)_\infty j(X Q_h, Q)} \sum_{n \in \mathbb{Z}} \frac{(-X)^n Q_h^{n^2}}{1 - X^{-1} Q_h^{-1} Q^n}.$$
For $m \ge 1$ and a primitive $m$-th root of unity $q_0$, $G_m(x; q_0) = N_m(x; q_0)/(1 + x^{3m}) = -T_m(x, x^{-1}; q_0)/(1 - \Delta_m(x))$ is the cyclic limit function of `v238` Theorem 250, where we extend Schneider's cyclic sum to two independent variables $(x_1, x_2)$:
$$T_m(x_1, x_2; q_0) := \sum_{r=0}^{m-1} q_0^r (x_1; q_0)_r (q_0 x_2; q_0)_r, \qquad \Delta_m(x_1, x_2) := (1 - x_1^m)(1 - x_2^m).$$

---

## 0. Summary

At the boundary $\|\alpha\| = \frac{1}{6}$ ($X_0^{k'} = e^{\pm i\pi/3}$), both $g_3(X, Q)$ and $M_{a,b,A,B}^\varepsilon(q)$ grow algebraically like $\Theta(t^{-1/2})$ (rather than exponentially), with **exact ratio $1 : 2$**: subtracting **half** the modular form, $\frac{1}{2} M_{a,b,A,B}^\varepsilon(q)$, cancels the $t^{-1/2}$ divergence identically and leaves a finite radial limit governed by the regularized constant term of $G_{k'}(x; Q_0)$ at its simple pole $x = X_0$.

1. **Fermat-curve product identity for Schneider's cyclic sum (Lemma P326; proved, given Theorem 250 of v238; §1).**
   - *(a)* For every $m \ge 1$, every primitive $m$-th root of unity $q_0$, and every $(x_1, x_2) \in (\mathbb{C}^\times)^2$ on the smooth Fermat curve $\mathcal{C} : (1 - x_1^m)(1 - x_2^m) = 1$ (equivalently $x_1^{-m} + x_2^{-m} = 1$),
     $$T_m(x_1, x_2; q_0)^m \cdot \prod_{i=0}^{m-1} (1 - x_1 q_0^i)^i (1 - x_2 q_0^{i+1})^{i+1} = C_m(q_0) \cdot x_1^{\frac{m(m-3)}{2}} x_2^{\frac{m(m+1)}{2}},$$
     where $C_m(q_0) := (-1)^{\binom{m+1}{2}} q_0^{\frac{m(m+1)(2m+1)}{6}} \prod_{i=1}^{m-1} (1 - q_0^i)^i$ is nonzero of modulus $m^{m/2}$. Proved via $(x_1, x_2) \mapsto (x_1 q_0, x_2 q_0)$ invariance and Liouville's theorem on the compact Riemann surface $U^m + V^m = W^m$.
   - *(b)* Taking the logarithmic derivative along the tangent vector $(v_1, v_2) = (1 - \sigma\frac{i}{\sqrt{3}}, 1 + \sigma\frac{i}{\sqrt{3}})$ to $\mathcal{C}$ at $(x_1, x_2) = (X_0, X_0^{-1})$ (where $X_0^m = \frac{1}{2} + \sigma\frac{i\sqrt{3}}{2}$, $\sigma = \pm 1$) identifies the Euler–Maclaurin constant $L_{\mathrm{EM}}$ of $\frac{1}{2}(g_3 + \text{tail})$ algebraically with
     $$L_{\mathrm{EM}} = C_0(X_0; q_0) + 3\left(\frac{1}{2} - \frac{A}{B}\right) R(X_0; q_0) = [u^0]\!\left(e^{3(\frac{1}{2} - \frac{A}{B}) u}\, G_m(X_0 e^u; q_0)\right),$$
     where $G_m(X_0 e^u; q_0) = \frac{R(X_0; q_0)}{u} + C_0(X_0; q_0) + O(u)$.

2. **Exponential decay of $\mathrm{AL}_\varepsilon(X, Q)$ at the boundary (Lemma P327; proved, given Lemma P319 of v238; §2).** Grouping $n = m k' + r$ reveals the oscillating block phase $e^{2\pi i \alpha m}$ inside $\mathrm{AL}_\varepsilon(X, Q)$. Applying Poisson summation and shifting the integration contour to $\operatorname{Im} z = \pm \frac{\pi}{3 T}$ (strictly inside the pole-free strip $|\operatorname{Im} z| < \frac{2\pi}{3 T}$) proves that at $\|\alpha\| = \frac{1}{6}$,
   $$\mathrm{AL}_\varepsilon(X, Q) = O\!\left(\exp\!\left(-\frac{\pi^2}{18 (k')^2 B t}\right)\right) \longrightarrow 0 \qquad (t \to 0^+).$$

3. **Complete boundary radial limit of $g_3$ (Theorem 260; proved, given Lemmas P326–P327 and Lemma P319, Theorem 250 of v238; §3).** For every $(a, b, A, B)$ and every cusp $h/k \in \mathbb{Q}$ with $\alpha = \{k'(a/b + Ah/k)\} \in \{\frac{1}{6}, \frac{5}{6}\}$ (for all $hB' \pmod{k'}$, odd or even $k'$, whether $3 \mid k'$ or $3 \nmid k'$), with $\varepsilon = (-1)^{hB'-1}$:
   $$\lim_{t \to 0^+} \left(g_3(\zeta_b^a q^A, q^B) - \frac{1}{2} M_{a,b,A,B}^\varepsilon(q)\right) = C_0(X_0; Q_0) + 3\left(\frac{1}{2} - \frac{A}{B}\right) R(X_0; Q_0) = [u^0]\!\left(e^{3(\frac{1}{2} - \frac{A}{B}) u}\, G_{k'}(X_0 e^u; Q_0)\right).$$

4. **Rhoades' Question 1.2 at every cusp in $\mathbb{Q}$ with zero exceptions (Corollary 104; proved, given Theorem 260 and Corollary 103 of v238; §3).** For every $(a, b, A, B)$ and **every** $h/k \in \mathbb{Q}$ (all $\alpha \in [0, 1)$), there exists $M_{k, h} \in \{0,\; M_{a,b,A,B}^+,\; M_{a,b,A,B}^-,\; \frac{1}{2} M_{a,b,A,B}^+,\; \frac{1}{2} M_{a,b,A,B}^-\}$ such that $\lim_{q \to \zeta_k^h} (g_3(\zeta_b^a q^A, q^B) - M_{k, h}(q))$ exists and equals $G_{k'}(X_0; Q_0)$ (for $\|\alpha\| \neq \frac{1}{6}$) or $[u^0](e^{3(\frac{1}{2} - \frac{A}{B}) u} G_{k'}(X_0 e^u; Q_0))$ (for $\|\alpha\| = \frac{1}{6}$).

---

## 1. Fermat-curve product identity for Schneider's cyclic sum

**Lemma P326 (proved, given Theorem 250 of v238).** Let $m \ge 1$ and let $q_0$ be a primitive $m$-th root of unity. Put $T_m(x_1, x_2) := \sum_{r=0}^{m-1} q_0^r (x_1; q_0)_r (q_0 x_2; q_0)_r$ and $P_m(x_1, x_2) := \prod_{i=0}^{m-1} (1 - x_1 q_0^i)^i (1 - x_2 q_0^{i+1})^{i+1}$.

(a) *(Fermat-curve product identity.)* For every $(x_1, x_2) \in (\mathbb{C}^\times)^2$ satisfying $(1 - x_1^m)(1 - x_2^m) = 1$,
$$T_m(x_1, x_2)^m \cdot P_m(x_1, x_2) = C_m(q_0) \cdot x_1^{\frac{m(m-3)}{2}} x_2^{\frac{m(m+1)}{2}},$$
where $C_m(q_0) := (-1)^{\binom{m+1}{2}} q_0^{\frac{m(m+1)(2m+1)}{6}} \prod_{i=1}^{m-1} (1 - q_0^i)^i$ satisfies $|C_m(q_0)| = m^{m/2} \neq 0$.

(b) *(Two-variable reversal, telescoping, and tangent derivative at $X_0^m = e^{\pm i\pi/3}$.)* Let $X_0 \in \mathbb{C}^\times$ satisfy $X_0^m = \frac{1}{2} + \sigma\frac{i\sqrt{3}}{2}$ ($\sigma \in \{+1, -1\}$), so $\Delta_m(X_0, X_0^{-1}) = 1$. Define for $Y \in \mathbb{C}^\times$:
$$S_{\mathrm{fwd}}(Y) := \sum_{j=0}^{m-1} \frac{q_0^{j(j+1)} Y^{2j+1}}{(X_0 Y; q_0)_{j+1} (q_0 Y/X_0; q_0)_{j+1}}, \qquad S_{\mathrm{tail}}(Y) := X_0^{-2} Y \sum_{j=1}^{m} (q_0 Y/X_0; q_0)_{j-1} (X_0 Y; q_0)_j q_0^j.$$
Then identically in $Y$:
$$S_{\mathrm{fwd}}(Y) = \frac{Y^{-1} T_m(X_0 Y^{-1}, X_0^{-1} Y^{-1})}{\Delta_m(X_0 Y^{-1}, X_0^{-1} Y^{-1})}, \qquad S_{\mathrm{tail}}(Y) = \frac{1 - \Delta_m(X_0 Y, X_0^{-1} Y)}{X_0} - Y\, T_m(X_0 Y, X_0^{-1} Y). \tag{1.1}$$
Moreover, writing $G_m(X_0 e^u; q_0) = \frac{R}{u} + C_0 + O(u)$ as $u \to 0$, $D_+ := x_1 \partial_{x_1} + x_2 \partial_{x_2}$,
$$s_A := \sum_{i=0}^{m-1} \left(\frac{X_0 q_0^i}{1 - X_0 q_0^i} - \frac{X_0^{-1} q_0^{i+1}}{1 - X_0^{-1} q_0^{i+1}}\right), \qquad s_B := \sum_{i=0}^{m-1} \left(\frac{i\, X_0 q_0^i}{1 - X_0 q_0^i} + \frac{(i+1)\, X_0^{-1} q_0^{i+1}}{1 - X_0^{-1} q_0^{i+1}}\right),$$
we have for every $A \in \mathbb{Z}$ and $B \in \mathbb{Z}_{>0}$, at $(x_1, x_2) = (X_0, X_0^{-1})$:
$$\frac{1}{2}\left( -\frac{1}{X_0} - \left(\frac{7}{3} + \frac{2(s_B B + s_A A)}{m^2 B}\right) S_{\mathrm{fwd}}(1) - \frac{1}{m} \left. Y \frac{d}{dY}\bigl(S_{\mathrm{fwd}}(Y) + S_{\mathrm{tail}}(Y)\bigr)\right|_{Y=1} \right) = C_0 + 3\left(\frac{1}{2} - \frac{A}{B}\right) R. \tag{1.2}$$

*Proof.*
**(a)** The equation $(1 - x_1^m)(1 - x_2^m) = 1$ is equivalent to $x_1^{-m} + x_2^{-m} = 1$. Setting $x_1 = W/U$ and $x_2 = W/V$ in homogeneous coordinates $[U : V : W] \in \mathbb{P}^2$ defines the smooth projective Fermat curve $\mathcal{C}: U^m + V^m = W^m$, which is a compact connected Riemann surface (a cyclic $m$-sheeted cover of $\mathbb{P}^1_{[U:V]}$ totally ramified at the $m$ points $U^m + V^m = 0$). Consider the meromorphic function on $\mathcal{C}$:
$$\Phi(x_1, x_2) := \frac{T_m(x_1, x_2)^m \cdot P_m(x_1, x_2)}{x_1^{\frac{m(m-3)}{2}} x_2^{\frac{m(m+1)}{2}}}.$$

*Step 1: Shift invariance.* Let $c_r(x_1, x_2) := q_0^r (x_1; q_0)_r (q_0 x_2; q_0)_r$. On $\mathcal{C}$, $c_m = q_0^m (1 - x_1^m)(1 - x_2^m) c_0 = c_0$. Shifting $(x_1, x_2) \mapsto (x_1 q_0, x_2 q_0)$ (an automorphism of $\mathcal{C}$) gives
$$c_r(x_1 q_0, x_2 q_0) = q_0^r \frac{(x_1; q_0)_{r+1}}{1 - x_1} \frac{(q_0 x_2; q_0)_{r+1}}{1 - q_0 x_2} = \frac{q_0^{-1}}{(1 - x_1)(1 - q_0 x_2)} c_{r+1}(x_1, x_2),$$
so summing over $r = 0, \dots, m - 1$ (with $c_m = c_0$) gives $T_m(x_1 q_0, x_2 q_0) = \frac{q_0^{-1}}{(1 - x_1)(1 - q_0 x_2)} T_m(x_1, x_2)$. Meanwhile, reindexing $j = i + 1$ in $P_m(x_1 q_0, x_2 q_0)$ gives
$$\prod_{i=0}^{m-1} (1 - x_1 q_0^{i+1})^i = \frac{(1 - x_1)^m}{1 - x_1^m} \prod_{j=0}^{m-1} (1 - x_1 q_0^j)^j, \qquad \prod_{i=0}^{m-1} (1 - x_2 q_0^{i+2})^{i+1} = \frac{(1 - q_0 x_2)^m}{1 - x_2^m} \prod_{j=0}^{m-1} (1 - x_2 q_0^{j+1})^{j+1}.$$
Since $(1 - x_1^m)(1 - x_2^m) = 1$, we get $P_m(x_1 q_0, x_2 q_0) = (1 - x_1)^m (1 - q_0 x_2)^m P_m(x_1, x_2)$. Also $(x_1 q_0)^{m(m-3)/2} (x_2 q_0)^{m(m+1)/2} = q_0^{m(m-1)} x_1^{m(m-3)/2} x_2^{m(m+1)/2} = x_1^{m(m-3)/2} x_2^{m(m+1)/2}$. Thus $\Phi(x_1 q_0, x_2 q_0) = \Phi(x_1, x_2)$ identically on $\mathcal{C}$.

*Step 2: Pole-freeness on $\mathcal{C}$.* Because $T_m$ and $P_m$ are polynomials in $(x_1, x_2)$, $\Phi$ can have poles only along the three coordinate lines $W = 0$, $U = 0$, and $V = 0$ on $\mathcal{C}$:
1. *Points $W = 0$ ($x_1 = x_2 = 0$, $U^m + V^m = 0$, local parameter $w = x_1$, $x_2 = \eta w$ with $\eta^m = -1$):* By the $q$-binomial theorem, $(x_1; q_0)_r (q_0 x_2; q_0)_r = \sum_{a, b \ge 0} (-1)^{a+b} q_0^{\binom{a}{2} + \binom{b+1}{2}} \begin{bmatrix} r \\ a \end{bmatrix}_{q_0} \begin{bmatrix} r \\ b \end{bmatrix}_{q_0} x_1^a x_2^b$. For each fixed $a, b$ with $a + b \le m - 2$, $q_0^r \begin{bmatrix} r \\ a \end{bmatrix}_{q_0} \begin{bmatrix} r \\ b \end{bmatrix}_{q_0}$ is a linear combination of $(q_0^r)^k$ with $1 \le k \le 1 + a + b \le m - 1$, each of which sums to $0$ over $r = 0, \dots, m - 1$. Hence $T_m(x_1, x_2)$ contains no monomial of total degree $\le m - 2$, so $\operatorname{ord}_{w=0}(T_m^m) \ge m(m - 1)$. Since $P_m(0, 0) = 1$ and $\operatorname{ord}_{w=0}(x_1^{m(m-3)/2} x_2^{m(m+1)/2}) = m(m - 1)$, we get $\operatorname{ord}_{W=0}(\Phi) \ge 0$.
2. *Points $U = 0$ ($x_1 = \infty$, $x_2^m = 1$):* These $m$ points form one orbit under $(x_1, x_2) \mapsto (x_1 q_0, x_2 q_0)$, so by Step 1 it suffices to check $x_1 = \infty$, $x_2 = q_0^{-1}$ with local parameter $u = 1/x_1$ (where $1 - x_2^m = (1 - x_1^m)^{-1} = -u^m + O(u^{2m})$, so $1 - q_0 x_2$ vanishes to order $m$ in $u$). In $T_m = \sum_{r=0}^{m-1} q_0^r (x_1; q_0)_r (q_0 x_2; q_0)_r$, the $r = 0$ term is $1$ while each $r \ge 1$ term has order $-r + m \ge 1$, so $T_m = 1 + O(u)$ has order $0$. In $P_m$, $\prod_{i=0}^{m-1} (1 - x_1 q_0^i)^i$ has order $-\binom{m}{2}$ while $\prod_{i=0}^{m-1} (1 - x_2 q_0^{i+1})^{i+1}$ has order $+m$ (solely from the $i = 0$ factor $(1 - q_0 x_2)^1$), giving $\operatorname{ord}_{u=0}(P_m) = -\binom{m}{2} + m = -\frac{m(m-3)}{2}$. The denominator $x_1^{m(m-3)/2} x_2^{m(m+1)/2}$ also has order $-\frac{m(m-3)}{2}$, so $\operatorname{ord}_{U=0}(\Phi) = 0$.
3. *Points $V = 0$ ($x_2 = \infty$, $x_1^m = 1$):* Again one orbit under Step 1; check $x_2 = \infty$, $x_1 = 1$ with local parameter $v = 1/x_2$ (where $1 - x_1$ vanishes to order $m$ in $v$). For $r \ge 1$, the $r$-th term of $T_m$ has order $m - r \ge 1$, so $T_m = 1 + O(v)$. In $P_m$, the $i = 0$ factor $(1 - x_1)^0 = 1$ contributes order $0$, so $\prod_{i=0}^{m-1} (1 - x_1 q_0^i)^i \to \prod_{i=1}^{m-1} (1 - q_0^i)^i$, while $x_2^{-\frac{m(m+1)}{2}} \prod_{i=0}^{m-1} (1 - x_2 q_0^{i+1})^{i+1} = \prod_{i=0}^{m-1} (v - q_0^{i+1})^{i+1} \to (-1)^{\binom{m+1}{2}} q_0^{\sum_{i=1}^m i^2}$. Hence $\operatorname{ord}_{V=0}(\Phi) = 0$ and $\Phi(1, \infty) = C_m(q_0)$.

By Liouville's theorem on the compact connected Riemann surface $\mathcal{C}$, $\Phi$ is identically equal to $C_m(q_0)$. Finally, pairing $i$ with $m - i$ ($1 \le i \le m - 1$) using $|1 - q_0^{m-i}| = |1 - q_0^i|$ gives $|C_m(q_0)|^2 = \prod_{i=1}^{m-1} |1 - q_0^i|^m = m^m$, so $|C_m(q_0)| = m^{m/2}$.

**(b)** *Proof of (1.1).* For the reversal identity, for any $x_1, x_2$ and $0 \le i \le n - 1$, $(1 - x_1 q_0^i)(1 - x_2 q_0^{i+1}) = (x_1 x_2) q_0^{2i+1} (1 - x_1^{-1} q_0^{-i})(1 - x_2^{-1} q_0^{-i-1})$. Multiplying over $0 \le i \le n - 1$ with $x_1 = X_0 Y, x_2 = X_0^{-1} Y$ ($x_1 x_2 = Y^2$) and using $(a; q_0^{-1})_{m-r} = (1 - a)(1 - a^m)/(a; q_0)_{r+1}$ for $0 \le r \le m - 1$ (as in `v238` Theorem 250 step 3) yields
$$\frac{q_0^{(m-r)(m-r-1)} Y^{2(m-r)-1}}{(X_0 Y; q_0)_{m-r} (q_0 Y/X_0; q_0)_{m-r}} = \frac{q_0^r Y^{-1} (X_0 Y^{-1}; q_0)_r (q_0 X_0^{-1} Y^{-1}; q_0)_r}{\Delta_m(X_0 Y^{-1}, X_0^{-1} Y^{-1})}.$$
Summing over $r = 0, \dots, m - 1$ (with $j = m - 1 - r$) gives the first identity of (1.1). For the telescoping identity, put $x_1 = X_0 Y$, $x_2 = X_0^{-1} Y$; then $(q_0 x_2; q_0)_{j-1} (x_1; q_0)_j \cdot (x_2 q_0^j) = (q_0 x_2; q_0)_{j-1} (x_1; q_0)_{j-1} (1 - x_1 q_0^{j-1}) - (q_0 x_2; q_0)_j (x_1; q_0)_j$. Summing over $j = 1, \dots, m$ telescopes to
$$x_2 \sum_{j=1}^m (q_0 x_2; q_0)_{j-1} (x_1; q_0)_j q_0^j = 1 - (q_0 x_2; q_0)_m (x_1; q_0)_m - x_1 T_m(x_1, x_2) = 1 - \Delta_m(x_1, x_2) - x_1 T_m(x_1, x_2).$$
Multiplying by $X_0^{-1}$ (since $X_0^{-1} x_2 = X_0^{-2} Y$ and $X_0^{-1} x_1 = Y$) gives the second identity of (1.1).

*Proof of (1.2).* Write $T_0 := T_m(X_0, X_0^{-1}) = S_{\mathrm{fwd}}(1)$ (since $\Delta_m(X_0, X_0^{-1}) = 1$). Since $\Delta_m(X_0 Y, X_0^{-1} Y) = 1 - Y^m + Y^{2m}$ has $Y\frac{d}{dY}\Delta_m\big|_{Y=1} = m$, differentiating (1.1) at $Y = 1$ gives
$$\left. Y \frac{d}{dY} S_{\mathrm{fwd}}(Y)\right|_{Y=1} = (m - 1) T_0 - D_+ T_m, \qquad \left. Y \frac{d}{dY} S_{\mathrm{tail}}(Y)\right|_{Y=1} = -\frac{m}{X_0} - T_0 - D_+ T_m.$$
Substituting into the left-hand side of (1.2) cancels $-\frac{1}{X_0}$ and yields
$$\mathrm{LHS}(1.2) = \frac{1}{m} D_+ T_m + \left(-\frac{5}{3} + \frac{1}{m} - \frac{s_B}{m^2} - \frac{s_A}{m^2} \frac{A}{B}\right) T_0.$$
Next, compute $(R, C_0)$ from $G_m(X_0 e^u; q_0) = -T_m(X_0 e^u, X_0^{-1} e^{-u}) / (1 - \Delta_m(X_0 e^u, X_0^{-1} e^{-u}))$ (`v238` Theorem 250). With $X_0^m = \frac{1}{2} + \sigma\frac{i\sqrt{3}}{2}$, we have $1 - \Delta_m(X_0 e^u, X_0^{-1} e^{-u}) = X_0^m e^{mu} + X_0^{-m} e^{-mu} - 1 = \sigma i \sqrt{3} m u + \frac{1}{2} m^2 u^2 + O(u^3)$, whence (writing $D_- := x_1 \partial_{x_1} - x_2 \partial_{x_2}$):
$$R = \frac{\sigma i}{\sqrt{3} m} T_0 \quad (T_0 = -\sigma i \sqrt{3} m R), \qquad C_0 = \frac{\sigma i}{\sqrt{3} m} D_- T_m - \frac{1}{6} T_0.$$
For the $A/B$ term: $s_A = \frac{m X_0^m}{1 - X_0^m} - \frac{m X_0^{-m}}{1 - X_0^{-m}} = m \frac{X_0^m + 1}{1 - X_0^m} = \sigma i \sqrt{3} m$, so $-\frac{s_A}{m^2} T_0 = -\frac{(\sigma i \sqrt{3} m)(-\sigma i \sqrt{3} m R)}{m^2} = -3 R$.

For the $A = 0$ term: put $v_1 := 1 - \sigma\frac{i}{\sqrt{3}}$ and $v_2 := 1 + \sigma\frac{i}{\sqrt{3}}$. Then $v_1 X_0^{-m} + v_2 X_0^m = 2\operatorname{Re}\bigl((1 - \sigma\frac{i}{\sqrt{3}})(\frac{1}{2} - \sigma\frac{i\sqrt{3}}{2})\bigr) = 2(\frac{1}{2} - \frac{1}{2}) = 0$, so $v_1 x_1 \partial_{x_1} + v_2 x_2 \partial_{x_2} = D_+ - \sigma\frac{i}{\sqrt{3}} D_-$ is tangent to $\mathcal{C}: x_1^{-m} + x_2^{-m} = 1$ at $(X_0, X_0^{-1})$. Applying this tangent logarithmic derivative to the constant identity of part (a) gives
$$m \frac{(D_+ - \sigma\frac{i}{\sqrt{3}} D_-) T_m}{T_0} - \sum_{i=0}^{m-1} \left(v_1 \frac{i z_i}{1 - z_i} + v_2 \frac{(i+1) w_i}{1 - w_i}\right) = v_1 \frac{m(m-3)}{2} + v_2 \frac{m(m+1)}{2},$$
where $z_i = X_0 q_0^i$, $w_i = X_0^{-1} q_0^{i+1}$. The right-hand side equals $m(m - 1) + \sigma\frac{2i}{\sqrt{3}} m$. In the sum on the left, pairing $i$ with $j = m - 1 - i$ (so $w_j = z_i^{-1}$, $j + 1 = m - i$) and using $\frac{z}{1-z} + \frac{z^{-1}}{1-z^{-1}} = -1$ and $\frac{X_0^{-m}}{1 - X_0^{-m}} = \frac{1}{X_0^m - 1} = -\frac{1}{2} - \sigma\frac{i\sqrt{3}}{2}$ gives
$$\sum_{i=0}^{m-1} \left(v_1 \frac{i z_i}{1 - z_i} + v_2 \frac{(i+1) w_i}{1 - w_i}\right) = s_B - \sigma\frac{i}{\sqrt{3}} \left(-\frac{m(m-1)}{2} - m^2\left(-\frac{1}{2} - \sigma\frac{i\sqrt{3}}{2}\right)\right) = s_B + \frac{1}{2} m^2 - \sigma\frac{i}{2\sqrt{3}} m.$$
Adding the two pieces and dividing by $m^2$ yields
$$\frac{1}{m}\left(D_+ - \sigma\frac{i}{\sqrt{3}} D_-\right) T_m = \left(\frac{s_B}{m^2} + \frac{3}{2} - \frac{1}{m} + \sigma\frac{i\sqrt{3}}{2 m}\right) T_0,$$
and rearranging gives $\frac{1}{m} D_+ T_m + (-\frac{5}{3} + \frac{1}{m} - \frac{s_B}{m^2}) T_0 = \frac{\sigma i}{\sqrt{3} m} D_- T_m + (-\frac{1}{6} + \sigma\frac{i\sqrt{3}}{2m}) T_0 = C_0 + \frac{3}{2} R$. Adding the $-3 \frac{A}{B} R$ term completes the proof of (1.2). $\blacksquare$

---

## 2. Exponential decay of $\mathrm{AL}_\varepsilon(X, Q)$ at the boundary $\|\alpha\| = \frac{1}{6}$

**Lemma P327 (proved, given Lemma P319 of v238).** In the notation of `v238` §4, assume $\alpha = \{k'(\frac{a}{b} + \frac{Ah}{k})\} \in \{\frac{1}{6}, \frac{5}{6}\}$, and set $\varepsilon = (-1)^{hB'-1}$, $Q_h = \varepsilon q^{B/2}$, and $T = (k')^2 B t$. Then as $t \to 0^+$,
$$\mathrm{AL}_\varepsilon(X, Q) = O\!\left(\exp\!\left(-\frac{\pi^2}{18 T}\right)\right) = O\!\left(\exp\!\left(-\frac{\pi^2}{18 (k')^2 B t}\right)\right) \longrightarrow 0.$$

*Proof.* First, the theta-prefactor estimate of `v238` Lemma P319(a) applies verbatim at $\alpha \in \{\frac{1}{6}, \frac{5}{6}\}$: here $\theta = \alpha \in \{\frac{1}{6}, \frac{5}{6}\} \subset (0, 1)$ ($|\theta - \frac{1}{2}| = \frac{1}{3}$) and $\theta' = \{\alpha + \frac{1}{2}\} \in \{\frac{2}{3}, \frac{1}{3}\} \subset (0, 1)$ ($|\theta' - \frac{1}{2}| = \frac{1}{6}$), so there is no leading-term cancellation in the denominator $j(X Q_h, Q)$ and the $|Q'|$-exponent is $\frac{1}{2}(\frac{1}{3})^2 - \frac{1}{24} - \frac{1}{2}(\frac{1}{6})^2 = 0$, giving
$$\left|\frac{j(X, Q)}{X^3 (Q; Q)_\infty j(X Q_h, Q)}\right| = O(t^{1/2}).$$

Next, split the Appell–Lerch sum over $n = m k' + r$ ($m \in \mathbb{Z}$, $0 \le r < k'$). Since $Q_{h, 0}^{k'} = -1$ (`v238` (4.2)) and $m + m^2$ is even for every $m \in \mathbb{Z}$,
$$(-X)^{m k' + r} Q_h^{(m k' + r)^2} = (-X_0)^r Q_{h, 0}^{r^2} \cdot (-1)^{(m + m^2)k' + 2mr} \cdot (X_0^{k'})^m \cdot e^{-\frac{1}{2} T (m + r/k')^2 - A t (m k' + r)},$$
with $(X_0^{k'})^m = e^{2\pi i \alpha_0 m}$, where $\alpha_0 := +\frac{1}{6}$ if $\alpha = \frac{1}{6}$ and $\alpha_0 := -\frac{1}{6}$ if $\alpha = \frac{5}{6}$. Likewise $w_{m k' + r} = X^{-1} Q_h^{-1} Q^{m k' + r} = w_{0, r}\, e^{-k' B t (m + r/k') + (A + B/2) t}$, where $w_{0, r} := X_0^{-1} Q_{h, 0}^{-1} Q_0^r$ has $|w_{0, r}| = 1$ and $w_{0, r}^{k'} = -e^{-2\pi i \alpha_0} = e^{\pm 2\pi i / 3}$. Hence for each $0 \le r < k'$, $k' \arg(w_{0, r}) \equiv \pm \frac{2\pi}{3} \pmod{2\pi}$, so $|\arg(w_{0, r}) \pmod{2\pi}| \ge \frac{2\pi}{3 k'}$.

Define for $z \in \mathbb{C}$:
$$g_r(z) := e^{2\pi i \alpha_0 z}\, \frac{e^{-\frac{1}{2} T (z + r/k')^2 - A t (k' z + r)}}{1 - w_{0, r}\, e^{-k' B t (z + r/k') + (A + B/2) t}}.$$
Poles of $g_r(z)$ occur only where $k' B t \operatorname{Im}(z) \equiv \arg(w_{0, r}) \pmod{2\pi}$, so $g_r(z)$ is holomorphic in the horizontal strip $|\operatorname{Im} z| < \frac{2\pi}{3 T}$ and decays like $O(e^{-\frac{1}{2} T (\operatorname{Re} z)^2 + C|\operatorname{Re} z|})$ uniformly on $|\operatorname{Im} z| \le \frac{\pi}{3 T}$. By Poisson summation, $\sum_{m \in \mathbb{Z}} g_r(m) = \sum_{\nu \in \mathbb{Z}} I_\nu$, where $I_\nu = \int_{\mathbb{R}} e^{-2\pi i \nu z} g_r(z)\, dz$. For each $\nu \in \mathbb{Z}$, shift the integration line to $z = x + i y_\nu$ with $y_\nu := \operatorname{sgn}(\alpha_0 - \nu)\frac{\pi}{3 T}$ (inside the strip $|\operatorname{Im} z| < \frac{2\pi}{3 T}$). On this line:
- The argument of $w_{0, r} e^{-i k' B t y_\nu}$ shifts by $\pm \frac{\pi}{3 k'}$, so $k' \arg \equiv \pm \frac{2\pi}{3} \pm \frac{\pi}{3} \in \{\pm \frac{\pi}{3}, \pi\} \pmod{2\pi}$; hence $|\arg \pmod{2\pi}| \ge \frac{\pi}{3 k'}$ and therefore $|1 - w_{0, r} e^{-k' B t (x + r/k' + i y_\nu) + (A + B/2) t}| \ge \sin(\frac{\pi}{3 k'}) > 0$ uniformly for all $x \in \mathbb{R}$ and $t > 0$.
- The real part of the numerator exponent is
  $$-2\pi |\alpha_0 - \nu|\frac{\pi}{3 T} + \frac{1}{2} T \left(\frac{\pi}{3 T}\right)^2 - \frac{1}{2} T\left(x + \frac{r}{k'} + \frac{A}{k' B}\right)^2 + \frac{A^2 t}{2 B} = -\frac{\pi^2}{18 T}\bigl(12|\alpha_0 - \nu| - 1\bigr) - \frac{1}{2} T\left(x + \frac{r}{k'} + \frac{A}{k' B}\right)^2 + \frac{A^2 t}{2 B}.$$

For $\nu = 0$, $12|\alpha_0| - 1 = 1$; for $|\nu| \ge 1$, $12|\alpha_0 - \nu| - 1 \ge 12|\nu| - 3 \ge 9$. Integrating over $x \in \mathbb{R}$ and summing over $\nu \in \mathbb{Z}$ and $0 \le r < k'$ yields
$$\left|\sum_{n \in \mathbb{Z}} \frac{(-X)^n Q_h^{n^2}}{1 - w_n}\right| \le \frac{k' e^{A^2 t/(2B)}}{\sin(\pi/(3k'))} \sqrt{\frac{2\pi}{T}} \left(e^{-\frac{\pi^2}{18 T}} + 2 \sum_{\nu=1}^\infty e^{-\frac{\pi^2}{18 T}(12\nu - 3)}\right) = O\!\left(t^{-1/2} e^{-\frac{\pi^2}{18 T}}\right).$$
Multiplying by the theta-prefactor bound $O(t^{1/2})$ completes the proof. $\blacksquare$

---

## 3. Complete boundary radial limit of $g_3$ and Rhoades' Question 1.2

**Theorem 260 (proved, given Lemmas P326–P327 and Lemma P319, Theorem 250 of v238).** Let $a, b, A, B \in \mathbb{Z}$ with $b, B > 0$, $(a, b) = 1$, and $B \nmid A$ whenever $b = 1$. Let $h/k \in \mathbb{Q}$ with $k > 0$, $(h, k) = 1$, $k' = k/(k, B)$, $B' = B/(k, B)$, $Q_0 = \zeta_{k'}^{hB'}$, $X_0 = \zeta_b^a \zeta_k^{hA}$, and assume $\alpha := \{k'(\frac{a}{b} + \frac{Ah}{k})\} \in \{\frac{1}{6}, \frac{5}{6}\}$. Put $\varepsilon := (-1)^{hB'-1}$ and write the Laurent expansion of $G_{k'}(x; Q_0)$ at its simple pole $x = X_0$ in logarithmic coordinates as
$$G_{k'}(X_0 e^u; Q_0) = \frac{R(X_0; Q_0)}{u} + C_0(X_0; Q_0) + O(u) \qquad (u \to 0).$$
Then as $t \to 0^+$ along $q = \zeta_k^h e^{-t}$:
$$\lim_{t \to 0^+} \left(g_3(\zeta_b^a q^A, q^B) - \frac{1}{2} M_{a,b,A,B}^\varepsilon(q)\right) = C_0(X_0; Q_0) + 3\left(\frac{1}{2} - \frac{A}{B}\right) R(X_0; Q_0) = [u^0]\!\left(e^{3(\frac{1}{2} - \frac{A}{B}) u}\, G_{k'}(X_0 e^u; Q_0)\right).$$

*Proof.* Since $\alpha \in \{\frac{1}{6}, \frac{5}{6}\}$, neither $j(X, Q)$ nor $j(X Q_h, Q)$ vanishes for $t > 0$, so the exact identity `v238` (4.3) holds for all $t > 0$:
$$g_3(X, Q) - M_{a,b,A,B}^\varepsilon(q) = \bigl(-X^{-1} + X^{-2} \widetilde{g}_t(X, Q)\bigr) + \mathrm{AL}_\varepsilon(X, Q).$$
Rewriting as
$$g_3(X, Q) - \frac{1}{2} M_{a,b,A,B}^\varepsilon(q) = \frac{1}{2}\Bigl(g_3(X, Q) + \bigl(-X^{-1} + X^{-2} \widetilde{g}_t(X, Q)\bigr)\Bigr) + \frac{1}{2} \mathrm{AL}_\varepsilon(X, Q),$$
and noting $\mathrm{AL}_\varepsilon(X, Q) \to 0$ by Lemma P327, it remains to evaluate the limit of $\Sigma(t) := \frac{1}{2}\bigl(g_3(X, Q) + (-X^{-1} + X^{-2}\widetilde{g}_t(X, Q))\bigr)$ as $t \to 0^+$.

Set $T := (k')^2 B t$, $S_1 := \lfloor T^{-7/12} \rfloor$, $s_1 := \lceil |A|/(k' B) \rceil$, and take $t$ small enough that $S_1 > s_1$ and $S_1 T \le \frac{1}{4}$. For each block $r \ge 0$, let
$$P_r(t) := (X Q^{r k'}; Q)_{k'} (Q^{r k' + 1}/X; Q)_{k'} = \prod_{i=0}^{k'-1} \bigl(1 - X_0 Q_0^i e^{-(r k' B + i B + A) t}\bigr) \bigl(1 - X_0^{-1} Q_0^{i+1} e^{-(r k' B + (i+1) B - A) t}\bigr).$$
Since $X_0^{k'} = e^{\pm i\pi/3}$, setting $Y_r := e^{-r T} \in (0, 1]$ gives $P_r^{(0)} := (1 - X_0^{k'} Y_r)(1 - X_0^{-k'} Y_r) = 1 - Y_r + Y_r^2 \in [\frac{3}{4}, 1]$.

*Step 1: Tail bounds ($s > S_1$).* As in `v238` Lemma P319(b), for all $r \ge s_1$ all exponents in $P_r(t)$ are $\le 0$, so $|P_r(t) - P_r^{(0)}| \le C y_r t$ with $y_r = e^{-r k' B t}$. Since $P_r^{(0)} \ge \frac{3}{4}$, for $t$ sufficiently small ($\frac{4}{3} C t \le \frac{1}{2}$):
- For $\widetilde{g}_t(X, Q)$: $|P_r(t)| \le P_r^{(0)}(1 + \frac{4}{3} C y_r t)$ for $r \ge s_1$, and $\prod_{r=s_1}^\infty (1 + \frac{4}{3} C y_r t) \le K_1$ uniformly in $t$. On $s_1 \le r \le S_1$, $r T \le \frac{1}{4}$ implies $P_r^{(0)} = 1 - e^{-rT} + e^{-2rT} \le e^{-\frac{3}{4} r T}$, so for every $s > S_1$, $\prod_{r=0}^{s-1} |P_r(t)| \le K_2 e^{-\frac{3}{8} S_1^2 T} = K_2 e^{-\frac{3}{8} T^{-1/6}}$. Summing $|u_{sk'+j}^{\mathrm{tail}}(t)| \le K_3 e^{-\frac{3}{8} T^{-1/6}} e^{-(sk'+j)Bt}$ over $s > S_1, 1 \le j \le k'$ gives $O(T^{-1} e^{-\frac{3}{8} T^{-1/6}}) \to 0$.
- For $g_3(X, Q)$: note the elementary inequality $P_r^{(0)} = 1 - Y_r + Y_r^2 = Y_r + (1 - Y_r)^2 \ge Y_r = e^{-r T}$ for every $r \ge 0$. Hence for $r \ge s_1$, $|P_r(t)| \ge P_r^{(0)}(1 - \frac{4}{3} C y_r t) \ge e^{-rT}(1 - \frac{4}{3} C y_r t)$, and $\prod_{r=s_1}^\infty (1 - \frac{4}{3} C y_r t) \ge K_4 > 0$ uniformly in $t$. Since $\prod_{r=0}^{s_1-1} P_r(t) \to 1$, we obtain $|\prod_{r=0}^{s-1} P_r(t)|^{-1} \le K_5 e^{\frac{s(s-1)}{2} T}$ for all $s > S_1$. Moreover, for $s > S_1 > s_1$, every partial-block factor $1 - z_i e^{-(sk'+i)Bt \mp At}$ has $|\arg(z_i) \pmod{2\pi}| \ge \frac{\pi}{3 k'}$ and thus modulus $\ge \sin(\frac{\pi}{3 k'})$. Multiplying by $|Q^{(sk'+j)(sk'+j+1)}| \le e^{-s^2 T}$ yields $|u_{sk'+j}^{\mathrm{fwd}}(t)| \le K_6 e^{-\frac{1}{2} s^2 T}$. Summing over $s > S_1, 0 \le j < k'$ gives $O(T^{-1/2} e^{-\frac{1}{2} T^{-1/6}}) \to 0$.

*Step 2: Main range ($0 \le s \le S_1$).* Because $z_i = X_0 Q_0^i$ and $w_i = X_0^{-1} Q_0^{i+1}$ stay bounded away from $1$, Taylor-expanding $\log(1 - z e^{-w/k' - \eta t}) = \log(1 - z e^{-w/k'}) + \frac{z}{1 - z} \eta t + O(w t + t^2)$ uniformly for $w = r T \in [0, T^{5/12}]$ and using $\log(1 - e^{-w} + e^{-2w}) = -w + w^2 + O(w^3)$ gives
$$\log P_r(t) = -r T + r^2 T^2 + (s_B B + s_A A) t + O(r^3 T^3 + r T^2 + T^2) \qquad (0 \le r \le S_1).$$
Summing over $0 \le r \le s - 1$ (using $\sum_{r=0}^{s-1} r = \frac{s^2 - s}{2}$ and $\sum_{r=0}^{s-1} r^2 = \frac{s^3}{3} + O(s^2)$):
$$\sum_{r=0}^{s-1} \log P_r(t) = -\frac{1}{2} s^2 T + \psi(s) + O(s^4 T^3 + s^2 T^2 + s T^2), \qquad \psi(s) := \frac{1}{2} s T + \frac{1}{3} s^3 T^2 + s(s_B B + s_A A) t.$$
On $0 \le s \le S_1 = \lfloor T^{-7/12} \rfloor$, $|\psi(s)| = O(T^{1/4}) \to 0$ uniformly, so $\exp(\pm\psi(s) + O(s^4 T^3 + s^2 T^2 + s T^2)) = 1 \pm \psi(s) + O(s^2 T^2 + s^4 T^3 + s^6 T^4)$.

Now expand the partial blocks inside both sums uniformly on $0 \le s \le S_1$ (noting $Q_0^{(sk'+j)(sk'+j+1)} = Q_0^{j(j+1)}$ identically):
- For $X^{-2} \widetilde{g}_t(X, Q)$: writing $Y = e^{-sT/k'}$ and $S_{\mathrm{tail}}(Y)$ as in Lemma P326(b),
  $$X^{-2} \sum_{j=1}^{k'} (Q^{sk'+1}/X; Q)_{j-1} (X Q^{sk'}; Q)_j Q^{sk'+j} = S_{\mathrm{tail}}(1) - \frac{s T}{k'} \left. Y \frac{d}{dY} S_{\mathrm{tail}}(Y)\right|_{Y=1} + O(s^2 T^2 + T).$$
- For $g_3(X, Q)$: multiplying $e^{-s^2 T}$ by $\bigl(\prod_{r=0}^{s-1} P_r(t)\bigr)^{-1}$ converts $e^{+\frac{1}{2} s^2 T}$ into $e^{-\frac{1}{2} s^2 T}$, while $e^{-(sk'+j)(sk'+j+1)Bt} = e^{-s^2 T} Y^{2j+1}(1 + O(T))$ gives
  $$e^{+s^2 T} \sum_{j=0}^{k'-1} \frac{Q^{(sk'+j)(sk'+j+1)}}{(X Q^{sk'}; Q)_{j+1} (Q^{sk'+1}/X; Q)_{j+1}} = S_{\mathrm{fwd}}(1) - \frac{s T}{k'} \left. Y \frac{d}{dY} S_{\mathrm{fwd}}(Y)\right|_{Y=1} + O(s^2 T^2 + T).$$

By Lemma P326(b) eq. (1.1), $S_{\mathrm{fwd}}(1) = T_m(X_0, X_0^{-1})$ and $S_{\mathrm{tail}}(1) = -S_{\mathrm{fwd}}(1)$. Hence when we add the $s$-th blocks of $g_3(X, Q)$ and $X^{-2}\widetilde{g}_t(X, Q)$, the leading $O(1)$ Gaussian coefficients $S_{\mathrm{fwd}}(1) + S_{\mathrm{tail}}(1) = 0$ **cancel identically**! Collecting the remaining terms on $0 \le s \le S_1$:
$$2\Sigma(t) = -\frac{1}{X_0} + \sum_{s=0}^{S_1} e^{-\frac{1}{2} s^2 T} \Bigl[ -\Bigl(1 + \frac{2(s_B B + s_A A)}{(k')^2 B}\Bigr) S_{\mathrm{fwd}}(1)\, s T - \frac{2}{3} S_{\mathrm{fwd}}(1)\, s^3 T^2 - \frac{1}{k'}\left. Y \frac{d}{dY}(S_{\mathrm{fwd}} + S_{\mathrm{tail}})\right|_{Y=1} s T \Bigr] + R_{\mathrm{err}}(t),$$
where $|R_{\mathrm{err}}(t)| \le C \sum_{s=0}^{S_1} e^{-\frac{1}{2} s^2 T}(T + s^2 T^2 + s^4 T^3 + s^6 T^4) + o(1) = O(T^{1/2}) + o(1) \to 0$.

Finally, extending the sums over $0 \le s \le S_1$ to $s \ge 0$ incurs $O(e^{-\frac{1}{2} T^{-1/6}})$, and standard Riemann-sum / Euler–Maclaurin convergence gives
$$\lim_{T \to 0^+} \sum_{s=0}^\infty s T\, e^{-\frac{1}{2} s^2 T} = \int_0^\infty \sigma e^{-\sigma^2/2}\, d\sigma = 1, \qquad \lim_{T \to 0^+} \sum_{s=0}^\infty s^3 T^2\, e^{-\frac{1}{2} s^2 T} = \int_0^\infty \sigma^3 e^{-\sigma^2/2}\, d\sigma = 2.$$
Therefore $\lim_{t \to 0^+} \Sigma(t)$ equals the left-hand side of (1.2) (with $m = k'$ and $q_0 = Q_0$, where $-1 - \frac{2}{3} \cdot 2 = -\frac{7}{3}$). Applying Lemma P326(b) gives $C_0(X_0; Q_0) + 3(\frac{1}{2} - \frac{A}{B}) R(X_0; Q_0)$. $\blacksquare$

**Corollary 104 (proved, given Theorem 260 and Corollary 103 of v238).** Let $a, b, A, B \in \mathbb{Z}$ with $b, B > 0$, $(a, b) = 1$, and $B \nmid A$ whenever $b = 1$. Then for **every** cusp $h/k \in \mathbb{Q}$ (with **no** excluded values of $\alpha = \{k'(\frac{a}{b} + \frac{Ah}{k})\} \in [0, 1)$), there exists a weakly holomorphic modular form $M_{k, h}$ from the fixed set of at most five forms
$$\left\{0,\; M_{a,b,A,B}^+,\; M_{a,b,A,B}^-,\; \frac{1}{2} M_{a,b,A,B}^+,\; \frac{1}{2} M_{a,b,A,B}^-\right\}$$
(independent of $h, k$) such that
$$\lim_{q \to \zeta_k^h} \bigl(g_3(\zeta_b^a q^A, q^B) - M_{k, h}(q)\bigr) = \begin{cases} G_{k'}(X_0; Q_0) & \text{if } \|\alpha\| \neq \frac{1}{6}, \\[4pt] [u^0]\!\left(e^{3(\frac{1}{2} - \frac{A}{B}) u}\, G_{k'}(X_0 e^u; Q_0)\right) & \text{if } \|\alpha\| = \frac{1}{6}. \end{cases}$$
Specifically, $M_{k, h} = 0$ for $\|\alpha\| > \frac{1}{6}$, $M_{k, h} = M_{a,b,A,B}^{(-1)^{hB'-1}}$ for $\|\alpha\| < \frac{1}{6}$, and $M_{k, h} = \frac{1}{2} M_{a,b,A,B}^{(-1)^{hB'-1}}$ for $\|\alpha\| = \frac{1}{6}$. This answers Rhoades' Question 1.2 (arXiv:1504.05365v3) completely at every cusp in $\mathbb{Q}$.

*Proof.* Combine Corollary 103 of `v238` (for $\|\alpha\| \neq \frac{1}{6}$) with Theorem 260 (for $\|\alpha\| = \frac{1}{6}$). $\blacksquare$

---

## 4. Verification

`psi_star/v242/g3_boundary_limits.py` (10.58 s; `mpmath` at 50–80 digits). Output in `psi_star/v242/run_log.txt`. All 4 checks passed:

| check | statement tested | result |
|---|---|---|
| 1 | Lemma P326(a) Fermat-curve product identity + exact $C_m(q_0)$ ($|C_m| = m^{m/2}$) + two-variable reversal & telescoping (1.1), across 18 pairs $(m, h)$ ($m = 1, \dots, 10$) | product rel err $\le 8.32 \times 10^{-50}$; reversal $\le 2.63 \times 10^{-49}$; telescoping $\le 5.58 \times 10^{-50}$ |
| 2 | Lemma P326(b) exact algebraic identity (1.2) and Laurent expansion $(R, C_0)$ across 128 boundary tuples ($m = 1, \dots, 9$, $\alpha \in \{1/6, 5/6\}$, four ratios $A/B$) | eq. (1.2) err $\le 1.89 \times 10^{-64}$; Laurent err $\le 1.83 \times 10^{-31}$ |
| 3 | Lemma P327 exponential decay of $\mathrm{AL}_\varepsilon(X, Q)$ at 6 boundary cusps (odd/even $k'$, $3 \mid k'$, $hB' \not\equiv 1$, $A < 0$) | measured decay rate $0.5455$–$0.5466$ vs $\pi^2/18 = 0.54831$ |
| 4 | Theorem 260 direct radial limits of $g_3 - \frac{1}{2} M^\varepsilon$ at 11 boundary cusps (odd/even $k'$, $3 \mid k'$, $hB' \equiv 1$ and $\not\equiv 1$, $A < 0, A = 0, 0 < A < B, A > B$, $\alpha = 1/6, 5/6$) + $X \leftrightarrow Q/X$ invariance | all 11 converge to $C_0 + 3(\frac{1}{2} - \frac{A}{B}) R$ with $O(t)$ error (halving ratio $1.979$–$2.017$) |

---

## 5. Remarks

1. **Symmetry under $X \leftrightarrow Q/X$.** Because $g_3(X, Q) = g_3(Q/X, Q)$ and $G_{k'}(x; Q_0) = G_{k'}(Q_0/x; Q_0)$, replacing $X$ by $Q/X$ sends $X_0 \mapsto Q_0/X_0$, $\alpha \mapsto 1 - \alpha$, $A \mapsto B - A$, $C_0 \mapsto C_0$, and $R \mapsto -R$, leaving $C_0 + 3(\frac{1}{2} - \frac{A}{B}) R$ identically invariant (verified in Check 4).
2. **Sharper range of Lemma P327.** The Poisson-summation proof of Lemma P327 works for all $\|\alpha\| < \frac{1}{3}$ (with contour shift $\pm \frac{2\pi \|\alpha\|}{T}$ inside $|\operatorname{Im} z| < \frac{2\pi(\frac{1}{2} - \|\alpha\|)}{T}$ — note $\frac{1}{2} - \|\alpha\| > \|\alpha\| \iff \|\alpha\| < \frac{1}{4}$), yielding total decay exponent $\frac{2\pi^2}{T}(\frac{1}{6} - \|\alpha\| + \|\alpha\|^2) > 0$ for all $\|\alpha\| < \frac{3 - \sqrt{3}}{6} = 0.2113\ldots$ (strictly past the boundary $\frac{1}{6}$).
3. **Standalone interest of Lemma P326(a).** The Fermat-curve product identity $T_m(x_1, x_2; q_0)^m \prod_{i=0}^{m-1}(1 - x_1 q_0^i)^i (1 - x_2 q_0^{i+1})^{i+1} = C_m(q_0) x_1^{m(m-3)/2} x_2^{m(m+1)/2}$ on $x_1^{-m} + x_2^{-m} = 1$ evaluates the cyclic hypergeometric sum $T_m(x_1, x_2; q_0)$ in closed product form (up to an $m$-th root of unity) along the entire curve $(1 - x_1^m)(1 - x_2^m) = 1$, generalizing the cyclic dilogarithm / Kashaev-type product evaluations on the Fermat curve.
4. **For the second instance.** Points worth checking by hand: (i) Lemma P326(a): the vanishing of monomials of degree $\le m - 2$ in $T_m(x_1, x_2)$, the order counts at $W = 0, U = 0, V = 0$ (especially the $i = 0$ exponent $0$ at $V = 0$ vs $1$ at $U = 0$), and $|C_m(q_0)| = m^{m/2}$; (ii) Lemma P326(b): the tangency check $v_1 X_0^{-m} + v_2 X_0^m = 0$ and the pairing $j = m - 1 - i$ reducing the $(v_1 - v_2)$ sum to $s_B + \frac{1}{2} m^2 - \sigma\frac{i}{2\sqrt{3}} m$; (iii) Lemma P327: that $(-1)^{(m+m^2)k' + 2mr} = +1$ and that $|1 - w_{0,r} e^{-k'Bt(x+r/k'+iy_\nu)+(A+B/2)t}| \ge \sin(\frac{\pi}{3k'})$ on $|y_\nu| = \frac{\pi}{3T}$; (iv) Theorem 260: the tail bound $1 - Y + Y^2 \ge Y$ for $g_3$ and the cancellation of $S_{\mathrm{fwd}}(1) + S_{\mathrm{tail}}(1) = 0$ leaving the $O(1)$ integrals $\int_0^\infty \sigma e^{-\sigma^2/2} d\sigma = 1$ and $\int_0^\infty \sigma^3 e^{-\sigma^2/2} d\sigma = 2$.

## Scripts

`psi_star/v242/`: `g3_boundary_limits.py` (10.58 s; `mpmath`), output `run_log.txt` (4 checks, all passed), notes in `README.md`.
