# Mock theta search: addendum v244 (proof of Observation M98 of v235: unconditional mod-4 Hurwitz class number and BLR Maass-form congruences for ψ₀, ψ₁, f₀, f₁ via elementary Bailey pairs and holomorphic projection of θ₄(15τ)ℋ̂(τ))

Session of 20 Dec 2026 (Antigravity / Gemini Neon with Mario Klingemann). After `addendum-v243.md`. Task: prove Observation M98 of `docs/addendum-v235.md`, making Theorem 246 and Corollary 100 unconditional.

**Independent check** (Claude Opus, 20 Dec 2026, `psi_star/v244/check_v244.py`, output in `run_log_check_v244.txt`; 14 checks, all passed; separate code throughout, nothing from `proof_m98.py`, no sympy; Hurwitz class numbers from my own form count `hurwitz12.c`). Read line by line, no gap: **Lemma P329** (Bailey inversion at a = q and a = 1, the recurrence (†), both coupled recurrences and the induction, the four specialisations of Bailey's lemma and the cone conditions), **Lemma P330** (step 1: the weights and multipliers; step 2: the coefficient formula of the holomorphic projection at weight 2 and the absence of an E₂ part; step 3: the integral, the orbits and the geometric sums; step 4: the three projections, the levels of the twists, the valence count 960), **Lemma P331** (each case of d₀, genus theory, the local factor at 2, the splitting of the sum) and **Theorem 263** (the bijection, the two signs, σ₁ − σ₂ ≡ 1 − σ₁σ₂, θ₄² ≡ 1). The results from the literature that the labels name (Zagier's completion, Shimura's laws, regularised holomorphic projection, the valence formula) were not reproved. Numerically: **Lemma P329** (a): S_r = R_r⁽¹⁾ and T_r = R_r⁽⁰⁾ as exact polynomials for r ≤ 40, and both Bailey-pair sums to q⁴⁰⁰ for n ≤ 25; (b): the four Hecke–Rogers identities to q³⁰⁰⁰, with the cone sums enumerated directly over (r, s) (v244: q¹⁰⁰⁰); **Lemma P330**: the identity exactly for all 20,000 values D ≡ 3 (mod 4), (D/5) = +1, D ≤ 200,000 (v244: 200 values, D ≤ 2000); for comparison it fails at 1393 of the 2000 values D ≡ 3 (mod 4) with (D/5) = −1, D ≤ 20,000, so the projection to (D/5) = +1 in step 4 is needed and F₁₅ itself is not zero; step 3: each orbit sum over 51 points equals (−1)^{y₀}(3y₀ − x₀), and the full lattice sum folds to 𝓕(D), to 10⁻²⁰; step 1: G = θ₄(15τ)Ĥ(τ), with my own Ĥ from the incomplete gamma function, satisfies G(γτ) = χ₆₀(d)(cτ + d)²G(τ) at six γ ∈ Γ₀(240) with c up to 960, including d = 37 where χ₆₀(d) = −1, to 10⁻¹⁵; **Lemma P331**: H(D − 15y²) even for all 256,592 pairs, D ≤ 200,000 (v244: D ≤ 6000), and Hurwitz's formula as written in the proof against the form count for all N ≤ 20,000; **Theorem 263**: (M0), (M1), (M0′), (M1′) for every n ≤ 3000 (D up to 180,011; v244: n ≤ 1000), with the q-series from their definitions and A₀, B₁ by enumerating 𝓕(D); **Corollary 106** (1): the parity classification for n ≤ 3000. My slip: my first enumeration of 𝓕(D) started its loop above the range √(D/15) < y < √(D/6) and returned no points, so the right side of P330 was 0 everywhere and the comparison failed at every D (and the test of step 3 passed vacuously); found from the failures, fixed, and guarded by three known values (𝓕(11), 𝓕(59), 𝓕(119)).

All seven verification checks are in `psi_star/v244/proof_m98.py` (output in `psi_star/v244/run_log.txt`, 12.65 s, all passed with 0 mismatches).

Labels: **proved** (a complete self-contained proof is written here), **proved, given …**, **verified**.

Notation. As in `docs/addendum-v235.md`:
- $\psi_0(q) = \sum_{n \ge 0} q^{(n+1)(n+2)/2}(-q; q)_n$, $\psi_1(q) = \sum_{n \ge 0} q^{n(n+1)/2}(-q; q)_n$, $f_0(q) = \sum_{n \ge 0} q^{n^2}/(-q; q)_n$, $f_1(q) = \sum_{n \ge 0} q^{n^2+n}/(-q; q)_n$.
- $F_1(1, 1; q) = \sum_{n \ge 0} (-1)^n q^{n(n+1)/2}(q; q)_n$, $F_3(1, 1; q) = \sum_{n \ge 1} (-1)^n q^{n(n+1)/2}(q; q)_{n-1}$.
- $\theta_3(\tau) = \sum_{n \in \mathbb{Z}} q^{n^2}$, $\theta_4(\tau) = \theta_4(0, q) = \sum_{n \in \mathbb{Z}} (-1)^n q^{n^2} = (q; q)_\infty / (-q; q)_\infty$ ($q = e^{2\pi i \tau}$).
- $H(D)$ is the Hurwitz class number of discriminant $-D$ ($H(0) = -1/12$, $H(3) = 1/3$, $H(4) = 1/2$, $H(D) = 0$ for $D < 0$ or $D \equiv 1, 2 \pmod 4$), and $\mathcal{H}(\tau) = \sum_{n \ge 0} H(n) q^n$.
- On the fundamental domain $\mathcal{F}(D) := \{(x, y) \in \mathbb{Z}^2 : 15y^2 - x^2 = D,\; y > 0,\; 0 < x < 3y\}$ of $\mathbb{Z}[\sqrt{15}]$ modulo $\pm\varepsilon^{\mathbb{Z}}$ ($\varepsilon = 4 + \sqrt{15}$):
  - for $D \equiv 59 \pmod{60}$: $A_0(D)$ counts $x \equiv \pm 1, \pm 4 \pmod{30}$, $B_0(D)$ counts $x \equiv \pm 11, \pm 14 \pmod{30}$, $R_0(D) = A_0(D) + B_0(D)$;
  - for $D \equiv 11 \pmod{60}$: $A_1(D)$ counts $x \equiv \pm 2, \pm 7 \pmod{30}$, $B_1(D)$ counts $x \equiv \pm 8, \pm 13 \pmod{30}$, $R_1(D) = A_1(D) + B_1(D)$.
- $\chi_{60}(d) := \left(\frac{60}{d}\right)$ denotes the primitive even quadratic Dirichlet character of conductor $60$ (equal to the Jacobi symbol $\left(\frac{15}{d}\right)$ for odd $d > 0$).

---

## 0. Summary

We prove **Observation M98 of `docs/addendum-v235.md`** in full — both the modular half and the mock half simultaneously — by multiplying both sides by $\theta_4(0, q)$ and matching their exact indefinite Hecke–Rogers double sums over the **same** fundamental domain $\mathcal{F}(D)$ of $15y^2 - x^2 = D$:

1. **Elementary Bailey pairs and exact Hecke–Rogers identities for $\theta_4\psi_0, \theta_4\psi_1, -F_3(1, 1), F_1(1, 1)$ (Lemma P329; proved, given Bailey's lemma and Bailey inversion; §1).** Using a six-line coupled polynomial induction, we prove from scratch the two Bailey pairs $(\alpha^{(1)}_r, 1)$ relative to $a = q$ and $(\alpha^{(0)}_r, \mathbf{1}_{n \ge 1})$ relative to $a = 1$. Specializing Bailey's lemma at $\rho_2 \to \infty$ with $\rho_1 = -q, -1$ yields the exact identities in $\mathbb{Z}[[q]]$
   $$\theta_4(0, q)\psi_0(q) = \sum_{3|10r+1| > 5|6s+1|} \operatorname{sgn}(10r + 1)(-1)^s q^{(5r^2 + r - 3s^2 - s)/2},$$
   $$\theta_4(0, q)\psi_1(q) = \sum_{3|10r+3| > 5|6s+1|} \operatorname{sgn}(10r + 3)(-1)^s q^{(5r^2 + 3r - 3s^2 - s)/2}.$$
   Specializing the **same** two Bailey pairs at $\rho_1 = q$ and $\rho_1 \to 1$ simultaneously gives a self-contained proof of $-F_3(1, 1; q) = \mathcal{N}^+_{(1, 1)}(q)$ and $F_1(1, 1; q) = \mathcal{N}^+_{(3, 1)}(q)$, removing the dependence of `v235` Lemma P312 (a) on Corollary 9 of `v105`.

2. **Exact Hurwitz–Hecke–Rogers class number relation (Lemma P330; proved, given Zagier's completion of $\mathcal{H}$, Shimura's theta/twist laws, regularized holomorphic projection at weight $2$, and the valence formula on $X_0(1200)$; §2).** For every positive integer $D \equiv 3 \pmod 4$ with $\left(\frac{D}{5}\right) = +1$ (in particular all $D = 60n - 1$, $n \ge 1$, and $D = 60n + 11$, $n \ge 0$),
   $$\sum_{y \in \mathbb{Z}} (-1)^y H(D - 15y^2) = \sum_{\substack{15y^2 - x^2 = D \\ y > 0,\; 0 < x < 3y}} (-1)^{y-1}(3y - x) \qquad \text{(exact in }\mathbb{Q}\text{)}.$$
   The proof evaluates the regularized holomorphic projection $F_{15} = \pi_{\mathrm{hol}}(\theta_4(15\tau)\widehat{\mathcal{H}}(\tau)) \in M_2(\Gamma_0(240), \chi_{60})$ explicitly on $\mathcal{F}(D)$ (using $\frac{\varepsilon - 1}{\varepsilon + 1} = \frac{\sqrt{15}}{5}$ so every $\sqrt{15}$ cancels), projects to $h(\tau) = \sum_{D \equiv 3(4),\, (D/5)=+1} c_D(F_{15}) q^D \in M_2(\Gamma_0(1200), \chi_{60})$, and applies the valence formula on $X_0(1200)$ to $h^2 \in M_4(\Gamma_0(1200))$ (Sturm bound $D \le 480$, verified exactly in $\mathbb{Q}$ up to $D \le 2000$).

3. **Odd-$y$ parity vanishing (Lemma P331; proved, given Hurwitz's formula and Gauss's genus theory; §3).** For every $D \equiv 11, 59 \pmod{60}$ and every odd $y \in \mathbb{Z}$ with $15y^2 < D$, $H(D - 15y^2) \in 2\mathbb{Z}$. Hence
   $$\sum_{y \in \mathbb{Z}} (-1)^y H(D - 15y^2) \equiv \sum_{k \in \mathbb{Z}} (-1)^k H(D - 60k^2) \pmod 4,$$
   identifying the left-hand side of Lemma P330 modulo $4$ with the $n$-th coefficient of $\theta_4(0, q)\sum H(D_n)q^n$.

4. **Master mod-4 congruences and unconditional classification (Theorem 263, Corollary 106; proved, given Lemmas P329–P331 and `v235` Lemmas P311 (a), P312, P313; §4).** Under the bijection $(x, y) \leftrightarrow (X, Y) = (\varepsilon_X(5y - x), \varepsilon_Y(3y - x))$ of `v235` Lemma P312 (a), the Lemma P329 sign and Lemma P330 weight satisfy the pointwise identity
   $$(-1)^s \varepsilon_X - (-1)^{y-1}(3y - x) \equiv 1 - (-1)^{(\alpha+1)/2}(-1)^{r+s} \pmod 4$$
   at every lattice point $(x, y) \in \mathcal{F}(D)$. Summing over $\mathcal{F}(D)$ and multiplying by $\theta_4(0, q)$ (using $\theta_4^2 \equiv 1 \pmod 4$ and $2\theta_4 \equiv 2 \pmod 4$) proves Observation M98 (**Theorem 263**). Consequently, **Theorem 246** and **Corollary 100** of `docs/addendum-v235.md` hold unconditionally (**Corollary 106**).

---

## 1. Elementary Bailey pairs and exact Hecke–Rogers identities

**Lemma P329 (proved, given Bailey's lemma and Bailey inversion).**

(a) *(Two elementary Bailey pairs.)* Define sequences $(\alpha^{(1)}_r)_{r \ge 0}$ and $(\alpha^{(0)}_r)_{r \ge 0}$ by
$$\alpha^{(1)}_r := q^{2r^2 + r} \frac{1 - q^{2r+1}}{1 - q} \sum_{s = -r}^{r} (-1)^s q^{-s(3s+1)/2} \qquad (r \ge 0),$$
$$\alpha^{(0)}_0 := 0, \qquad \alpha^{(0)}_r := q^{2r^2 - r}(q^{2r} - 1) \sum_{s = -r}^{r-1} (-1)^s q^{-s(3s+1)/2} \qquad (r \ge 1).$$
Then $(\alpha^{(1)}_r, 1)$ is a Bailey pair relative to $a = q$, and $(\alpha^{(0)}_r, \mathbf{1}_{n \ge 1})$ is a Bailey pair relative to $a = 1$; that is, for all $n \ge 0$,
$$\sum_{r=0}^n \frac{\alpha^{(1)}_r}{(q; q)_{n-r}(q^2; q)_{n+r}} = 1, \qquad \sum_{r=0}^n \frac{\alpha^{(0)}_r}{(q; q)_{n-r}(q; q)_{n+r}} = \begin{cases} 0 & (n = 0), \\ 1 & (n \ge 1). \end{cases}$$

(b) *(Exact Hecke–Rogers identities in $\mathbb{Z}[[q]]$.)* As formal power series in $\mathbb{Z}[[q]]$ (and absolutely convergent for $|q| < 1$),
$$\theta_4(0, q)\psi_0(q) = \sum_{3|10r+1| > 5|6s+1|} \operatorname{sgn}(10r + 1)(-1)^s q^{(5r^2 + r - 3s^2 - s)/2},$$
$$\theta_4(0, q)\psi_1(q) = \sum_{3|10r+3| > 5|6s+1|} \operatorname{sgn}(10r + 3)(-1)^s q^{(5r^2 + 3r - 3s^2 - s)/2},$$
and simultaneously (recovering `v235` Lemma P312 (a) without Corollary 9 of `v105`),
$$-F_3(1, 1; q) = \sum_{3|10r+1| > 5|6s+1|} (-1)^{r+s} q^{(5r^2 + r - 3s^2 - s)/2},$$
$$F_1(1, 1; q) = \sum_{3|10r+3| > 5|6s+1|} (-1)^{r+s} q^{(5r^2 + 3r - 3s^2 - s)/2}.$$

*Proof.* (a) By Bailey inversion (Andrews, *Pacific J. Math.* 114 (1984), (2.2)), a sequence $(\alpha_r)_{r \ge 0}$ forms a Bailey pair with $(\beta_n)_{n \ge 0}$ relative to $a$ if and only if $\alpha_0 = \beta_0$ and, for all $r \ge 1$,
$$\alpha_r = (1 - a q^{2r}) \sum_{j=0}^r \frac{(aq; q)_{r+j-1}}{(q; q)_{r-j}} (-1)^{r-j} q^{\binom{r-j}{2}} \beta_j.$$
For $a = q$ and $\beta_j = 1$ ($j \ge 0$), $(q^2; q)_{r+j-1} = (q; q)_{r+j}/(1 - q)$, so $\alpha_0 = 1 = \alpha^{(1)}_0$ and for $r \ge 1$ we have $\alpha_r = \frac{1 - q^{2r+1}}{1 - q} S_r(q)$, where (setting $k = r - j$)
$$S_r(q) := \sum_{k=0}^r (-1)^k q^{\binom{k}{2}} \frac{(q; q)_{2r - k}}{(q; q)_k} \qquad (r \ge 0).$$
For $a = 1$ and $\beta_0 = 0$, $\beta_j = 1$ ($j \ge 1$), we have $\alpha_0 = 0 = \alpha^{(0)}_0$ and for $r \ge 1$ we have $\alpha_r = (1 - q^{2r}) T_r(q)$, where (setting $k = r - j$)
$$T_r(q) := \sum_{k=0}^{r-1} (-1)^k q^{\binom{k}{2}} \frac{(q; q)_{2r - 1 - k}}{(q; q)_k} \qquad (r \ge 1).$$
It therefore suffices to prove that for all $r \ge 0$ (resp. $r \ge 1$),
$$S_r(q) = R_r^{(1)}(q) := q^{2r^2 + r} \sum_{s = -r}^{r} (-1)^s q^{-s(3s+1)/2}, \qquad T_r(q) = R_r^{(0)}(q) := -q^{2r^2 - r} \sum_{s = -r}^{r-1} (-1)^s q^{-s(3s+1)/2}.$$

For any integers $N \ge 0$ and $0 \le M \le N$, define $W(N, M) := \sum_{k=0}^M (-1)^k q^{\binom{k}{2}} \frac{(q; q)_{N - k}}{(q; q)_k}$, so that $S_r = W(2r, r)$ and $T_r = W(2r - 1, r - 1)$. Whenever $N \ge 2$ and $1 \le M \le N - 1$, splitting $(q; q)_{N - k} = (1 - q^{N - k})(q; q)_{N - 1 - k}$ and using the identity $(1 - q^{N - k}) + q^N = 1 - q^{N - k}(1 - q^k)$ gives
$$W(N, M) + q^N W(N - 1, M) = \sum_{k=0}^M (-1)^k q^{\binom{k}{2}} \frac{(q; q)_{N - 1 - k}}{(q; q)_k}\bigl(1 - q^{N - k}(1 - q^k)\bigr).$$
In the second term the $k = 0$ summand vanishes; substituting $m = k - 1$ ($0 \le m \le M - 1$) and noting $\binom{m+1}{2} + N - (m + 1) = \binom{m}{2} + N - 1$, we obtain
$$(\dagger) \qquad W(N, M) + q^N W(N - 1, M) = W(N - 1, M) + q^{N - 1} W(N - 2, M - 1).$$
Applying $(\dagger)$ at $(N, M) = (2r - 1, r - 1)$ ($r \ge 2$) gives
$$T_r + q^{2r - 1} S_{r - 1} = S_{r - 1} + q^{2r - 2} T_{r - 1}.$$
Applying $(\dagger)$ at $(N, M) = (2r, r - 1)$ ($r \ge 1$) and using $W(2r, r - 1) = S_r - (-1)^r q^{\binom{r}{2}}$ and $W(2r - 2, r - 2) = S_{r - 1} - (-1)^{r - 1} q^{\binom{r - 1}{2}}$ (with $-q^{2r - 1}(-1)^{r - 1}q^{\binom{r - 1}{2}} = (-1)^r q^{\binom{r + 1}{2}}$) gives
$$S_r + q^{2r} T_r = (-1)^r q^{\binom{r}{2}} + (T_r + q^{2r - 1} S_{r - 1}) + (-1)^r q^{\binom{r + 1}{2}}.$$
At $r = 1$, $S_0 = 1$, $T_1 = 1 - q$, $S_1 = -1 + (1 - q)(1 - q^2) = q^3 - q^2 - q$, so $T_1 + q S_0 = 1 = -(-1)^1 q^{\binom{1}{2}}$ and $S_1 + q^2 T_1 = -q = (-1)^1 q^{\binom{2}{2}}$. By immediate induction on $r \ge 1$, both coupled recurrences hold for all $r \ge 1$:
$$T_r + q^{2r - 1} S_{r - 1} = -(-1)^r q^{\binom{r}{2}}, \qquad S_r + q^{2r} T_r = (-1)^r q^{\binom{r + 1}{2}}.$$
Now $S_0 = 1 = R_0^{(1)}$, and if $S_{r - 1} = R_{r - 1}^{(1)}$ then (using $(2r - 1) + 2(r - 1)^2 + (r - 1) = 2r^2 - r$, $2r^2 - r - (-r)(-3r + 1)/2 = \binom{r}{2}$, and $2r^2 + r - r(3r + 1)/2 = \binom{r + 1}{2}$) the two recurrences yield $T_r = -q^{2r - 1} R_{r - 1}^{(1)} - (-1)^r q^{\binom{r}{2}} = R_r^{(0)}$ and $S_r = -q^{2r} R_r^{(0)} + (-1)^r q^{\binom{r + 1}{2}} = R_r^{(1)}$. This proves (a).

(b) In Bailey's lemma (Andrews 1984, Theorem 1) with $\rho_2 \to \infty$ (using $\lim_{\rho_2 \to \infty} (\rho_2; q)_n (-\rho_2)^{-n} = q^{\binom{n}{2}}$), any Bailey pair $(\alpha_r, \beta_n)$ relative to $a$ satisfies
$$\sum_{n=0}^\infty (\rho_1; q)_n (-1)^n q^{\binom{n}{2}} \left(\frac{aq}{\rho_1}\right)^n \beta_n = \frac{(aq/\rho_1; q)_\infty}{(aq; q)_\infty} \sum_{r=0}^\infty \frac{(\rho_1; q)_r}{(aq/\rho_1; q)_r} (-1)^r q^{\binom{r}{2}} \left(\frac{aq}{\rho_1}\right)^r \alpha_r.$$
1. *Pair $(\alpha^{(1)}_r, 1)$, $a = q$, $\rho_1 = -q$:* Here $aq/\rho_1 = -q$, the left-hand side is $\sum_{n \ge 0} (-q; q)_n q^{n(n+1)/2} = \psi_1(q)$, the prefactor is $(-q; q)_\infty/(q^2; q)_\infty = (1 - q)/\theta_4(0, q)$, and the ratio $(-q; q)_r/(-q; q)_r = 1$. Multiplying by $\theta_4(0, q)$ gives
   $$\theta_4(0, q)\psi_1(q) = \sum_{r=0}^\infty q^{(5r^2 + 3r)/2}(1 - q^{2r + 1}) \sum_{s = -r}^{r} (-1)^s q^{-s(3s+1)/2}.$$
   The $+1$ terms correspond to $r' = r \ge 0$ ($10r' + 3 > 0$) and the $-q^{2r + 1}$ terms to $r' = -(r + 1) \le -1$ ($10r' + 3 < 0$, with $(5r'^2 + 3r')/2 = (5r^2 + 7r + 2)/2$). In both cases the inequality $3|10r' + 3| > 5|6s + 1|$ is equivalent to $-r \le s \le r$, giving the stated cone sum for $\theta_4(0, q)\psi_1(q)$.
2. *Pair $(\alpha^{(1)}_r, 1)$, $a = q$, $\rho_1 = q$:* Here $aq/\rho_1 = q$, the left-hand side is $F_1(1, 1; q)$, the prefactor is $(q; q)_\infty/(q^2; q)_\infty = 1 - q$, and the ratio is $1$, yielding
   $$F_1(1, 1; q) = \sum_{r=0}^\infty (-1)^r q^{(5r^2 + 3r)/2}(1 - q^{2r + 1}) \sum_{s = -r}^{r} (-1)^s q^{-s(3s+1)/2}.$$
   Since $-(-1)^r = (-1)^{-(r+1)}$, both $r' = r$ and $r' = -(r+1)$ carry the sign $(-1)^{r' + s}$, giving $F_1(1, 1; q) = \mathcal{N}^+_{(3, 1)}(q)$.
3. *Pair $(\alpha^{(0)}_r, \mathbf{1}_{n \ge 1})$, $a = 1$, $\rho_1 = -1$:* Here $aq/\rho_1 = -q$, $(-1; q)_n = 2(-q; q)_{n - 1}$ for $n \ge 1$, the left-hand side is $2\sum_{n \ge 1} (-q; q)_{n-1} q^{n(n+1)/2} = 2\psi_0(q)$, the prefactor is $(-q; q)_\infty/(q; q)_\infty = 1/\theta_4(0, q)$, and $(-1; q)_r/(-q; q)_r = 2/(1 + q^r)$ for $r \ge 1$. Dividing by $2$ and multiplying by $\theta_4(0, q)$ gives
   $$\theta_4(0, q)\psi_0(q) = \sum_{r=1}^\infty q^{(5r^2 - r)/2}(q^r - 1) \sum_{s = -r}^{r - 1} (-1)^s q^{-s(3s+1)/2}.$$
   The $+q^r$ terms correspond to $r' = r \ge 1$ ($10r' + 1 > 0$) and the $-1$ terms to $r' = -r \le -1$ ($10r' + 1 < 0$). Since $3|10r' + 1| > 5|6s + 1|$ has no solution at $r' = 0$ and is equivalent to $-r \le s \le r - 1$ for both $r' = \pm r$ ($r \ge 1$), this gives the stated cone sum for $\theta_4(0, q)\psi_0(q)$.
4. *Pair $(\alpha^{(0)}_r, \mathbf{1}_{n \ge 1})$, $a = 1$, $\rho_1 \to 1$:* Dividing both sides of Bailey's lemma by $1 - \rho_1$ (valid since $\alpha^{(0)}_0 = \beta_0 = 0$) and letting $\rho_1 \to 1$ gives $\lim_{\rho_1 \to 1} (\rho_1; q)_n/(1 - \rho_1) = (q; q)_{n - 1}$, prefactor $1$, and $\lim_{\rho_1 \to 1} (\rho_1; q)_r/((1 - \rho_1)(q/\rho_1; q)_r) = 1/(1 - q^r)$. Thus
   $$F_3(1, 1; q) = -\sum_{r=1}^\infty (-1)^r q^{(5r^2 - r)/2}(1 + q^r) \sum_{s = -r}^{r - 1} (-1)^s q^{-s(3s+1)/2} = -\mathcal{N}^+_{(1, 1)}(q). \qquad \square$$

---

## 2. Exact Hurwitz–Hecke–Rogers class number relation via holomorphic projection

**Lemma P330 (proved, given Zagier's completion of $\mathcal{H}$, Shimura's theta and twist laws, regularized holomorphic projection at weight $2$, and the valence formula on $X_0(1200)$).** For every positive integer $D \equiv 3 \pmod 4$ with $\left(\frac{D}{5}\right) = +1$ (in particular, for all $D = 60n - 1$ with $n \ge 1$ and all $D = 60n + 11$ with $n \ge 0$),
$$\sum_{y \in \mathbb{Z}} (-1)^y H(D - 15y^2) = \sum_{\substack{15y^2 - x^2 = D \\ y > 0,\; 0 < x < 3y}} (-1)^{y - 1}(3y - x).$$

*Proof.* **Step 1 (Modular transformation and cusp growth of $\theta_4(15\tau)\widehat{\mathcal{H}}(\tau)$).** By Zagier (*C. R. Acad. Sci. Paris* 281 (1975); Hirzebruch–Zagier, *Invent. Math.* 36 (1976), Ch. 2, Theorem 2), the non-holomorphic completion
$$\widehat{\mathcal{H}}(\tau) := \mathcal{H}(\tau) + \frac{1}{16\pi\sqrt{v}} \sum_{x \in \mathbb{Z}} \beta(4\pi x^2 v) q^{-x^2}, \qquad \beta(t) := \int_1^\infty w^{-3/2} e^{-tw}\,dw, \qquad \tau = u + iv \in \mathbb{H},$$
transforms on $\Gamma_0(4)$ as a weight-$3/2$ modular form with the same multiplier as $\theta_3(\tau)^3$, namely $\widehat{\mathcal{H}}(\gamma\tau) = \left(\frac{c}{d}\right)\varepsilon_d^{-3}(c\tau + d)^{3/2}\widehat{\mathcal{H}}(\tau)$ for $\gamma = \begin{pmatrix}a & b \\ c & d\end{pmatrix} \in \Gamma_0(4)$, and has asymptotic expansion $a_\kappa + b_\kappa v^{-1/2} + O(e^{-\delta v})$ as $v \to \infty$ at every cusp $\kappa$ of $\Gamma_0(4)$ (no principal part and no $v^{-1}$ term).

Write $\theta_4(15\tau) = 2\theta_3(60\tau) - \theta_3(15\tau)$. By Shimura (*Ann. of Math.* 97 (1973), Prop. 2.1), $\theta_3(M\gamma\tau) = \left(\frac{Mc}{d}\right)\varepsilon_d^{-1}(c\tau + d)^{1/2}\theta_3(M\tau)$ for $\gamma \in \Gamma_0(4M)$. Since $\left(\frac{60}{d}\right) = \left(\frac{4}{d}\right)\left(\frac{15}{d}\right) = \left(\frac{15}{d}\right)$ for odd $d > 0$ and $\chi_{60}(-1) = +1$, both $\theta_3(15\tau)$ and $\theta_3(60\tau)$ transform on $\Gamma_0(240)$ with multiplier $\chi_{60}(d)\left(\frac{c}{d}\right)\varepsilon_d^{-1}(c\tau + d)^{1/2}$. Multiplying by $\widehat{\mathcal{H}}(\tau)$ (using $\left(\frac{c}{d}\right)^2 = 1$ and $\varepsilon_d^{-4} = 1$), the product
$$G(\tau) := \theta_4(15\tau)\widehat{\mathcal{H}}(\tau) = \theta_4(15\tau)\mathcal{H}(\tau) + R(\tau)$$
transforms as a weight-$2$ modular form on $\Gamma_0(240)$ with Nebentypus $\chi_{60}$:
$$G(\gamma\tau) = \chi_{60}(d)(c\tau + d)^2 G(\tau) \qquad \forall\,\gamma = \begin{pmatrix}a & b \\ c & d\end{pmatrix} \in \Gamma_0(240).$$
Since $\theta_4(15\tau)$ is holomorphic at every cusp, $G|_2\gamma_\kappa(\tau) = A_\kappa + B_\kappa v^{-1/2} + O(e^{-\delta v})$ as $v \to \infty$ at every cusp $\kappa$ of $\Gamma_0(240)$.

**Step 2 (Regularized holomorphic projection).** By regularized holomorphic projection at weight $k = 2$ (Imamoglu–Raum–Richter, *Res. Math. Sci.* 1 (2014), Prop. 3.2; Mertens, *Res. Math. Sci.* 1 (2014), Lemma 3.3 and Theorem 3.4; Bringmann–Folsom–Ono–Rolen, *Harmonic Maass Forms and Mock Modular Forms*, Theorem 10.3), the regularized holomorphic projection $F_{15} := \pi_{\mathrm{hol}}(G)$ is a holomorphic modular form in $M_2(\Gamma_0(240), \chi_{60})$: no quasimodular $E_2$-component can occur, both because $G$ has no $v^{-1}$ term at any cusp and independently because any almost-holomorphic weight-$2$ form $f_0(\tau) + c/v$ on $\Gamma_0(240)$ with character $\chi_{60}$ satisfies $c = \chi_{60}(d) c$ for all $\gamma \in \Gamma_0(240)$, forcing $c = 0$ since $\chi_{60}(13) = -1$.

For every $D > 0$, writing $R(\tau) = \sum_{D \in \mathbb{Z}} a_D(v) e^{2\pi i D u}$ with
$$a_D(v) = \frac{1}{16\pi\sqrt{v}} \sum_{\substack{y, x \in \mathbb{Z} \\ 15y^2 - x^2 = D}} (-1)^y \beta(4\pi x^2 v) e^{-2\pi D v},$$
the $D$-th Fourier coefficient of $F_{15} = \theta_4(15\tau)\mathcal{H}(\tau) + \pi_{\mathrm{hol}}(R)$ is $c_D(F_{15}) = \sum_{y \in \mathbb{Z}} (-1)^y H(D - 15y^2) + c_D(\pi_{\mathrm{hol}}(R))$, where
$$c_D(\pi_{\mathrm{hol}}(R)) = 4\pi D \int_0^\infty a_D(v) e^{-2\pi D v}\,dv = \frac{D}{4} \sum_{\substack{y, x \in \mathbb{Z} \\ 15y^2 - x^2 = D}} (-1)^y \int_0^\infty v^{-1/2} \beta(4\pi x^2 v) e^{-4\pi D v}\,dv.$$

**Step 3 (Exact evaluation of $c_D(\pi_{\mathrm{hol}}(R))$ for $D \equiv 3 \pmod 4$, $5 \nmid D$).** Since $5 \nmid D$, every solution to $15y^2 - x^2 = D$ has $x \ne 0$ and $y \ne 0$. By Tonelli's theorem,
$$\int_0^\infty v^{-1/2} \beta(4\pi x^2 v) e^{-4\pi D v}\,dv = \int_1^\infty w^{-3/2} \left(\int_0^\infty v^{-1/2} e^{-4\pi(x^2 w + D)v}\,dv\right) dw = \frac{1}{2} \int_1^\infty \frac{w^{-3/2}}{\sqrt{x^2 w + D}}\,dw.$$
Substituting $w = t^{-2}$ ($t \in (0, 1)$, $w^{-3/2}\,dw = -2\,dt$) yields
$$\frac{1}{2} \int_1^\infty \frac{w^{-3/2}}{\sqrt{x^2 w + D}}\,dw = \int_0^1 \frac{t\,dt}{\sqrt{x^2 + D t^2}} = \frac{\sqrt{x^2 + D} - |x|}{D} = \frac{\sqrt{15}|y| - |x|}{D}.$$
Hence
$$c_D(\pi_{\mathrm{hol}}(R)) = \frac{1}{4} \sum_{\substack{y, x \in \mathbb{Z} \\ 15y^2 - x^2 = D}} (-1)^y \bigl(\sqrt{15}|y| - |x|\bigr).$$
Replacing $y \mapsto -y$ gives a factor of $2$, restricting to $y > 0$. On $\{(x, y) \in \mathbb{Z}^2 : y > 0,\; 15y^2 - x^2 = D\}$, the unit $\varepsilon = 4 + \sqrt{15}$ acts freely via $x + y\sqrt{15} \mapsto \varepsilon(x + y\sqrt{15})$ with fundamental domain $-3y < x < 3y$ (`v235` Lemma P312 (b); $x = 0$ is excluded by $5 \nmid D$, and $x = \pm 3y$ is excluded since $6y^2$ is even). Reflection $(x, y) \mapsto (-x, y)$ pairs each orbit with $0 < x_0 < 3y_0$ to a distinct orbit with $-3y_0 < -x_0 < 0$ and identical sum, giving a second factor of $2$ that cancels $\frac{1}{4}$.

Fix a single orbit $\alpha_n = x_n + y_n\sqrt{15} = \varepsilon^n \alpha_0$ ($n \in \mathbb{Z}$) with $(x_0, y_0) \in \mathcal{F}(D)$. Since $0 < x_0 < 3y_0 < \sqrt{15}y_0$, we have $\alpha_0 > 0 > \bar{\alpha}_0$, so $\alpha_n = \varepsilon^n\alpha_0 > 0 > \varepsilon^{-n}\bar{\alpha}_0 = \bar{\alpha}_n$ and thus $y_n > 0$ for all $n \in \mathbb{Z}$. For $n \ge 0$, clearly $x_n > 0$, so $\sqrt{15}y_n - |x_n| = -\bar{\alpha}_n = \varepsilon^{-n}(\sqrt{15}y_0 - x_0)$. For $n = -m \le -1$ ($m \ge 1$), since
$$\frac{\alpha_0}{-\bar{\alpha}_0} = \frac{\sqrt{15} + x_0/y_0}{\sqrt{15} - x_0/y_0} < \frac{\sqrt{15} + 3}{\sqrt{15} - 3} = 4 + \sqrt{15} = \varepsilon < \varepsilon^{2m},$$
we have $2x_{-m} = \varepsilon^{-m}\alpha_0 + \varepsilon^m\bar{\alpha}_0 < 0$, so $x_{-m} < 0$ and $\sqrt{15}y_{-m} - |x_{-m}| = \alpha_{-m} = \varepsilon^{-m}(\sqrt{15}y_0 + x_0)$. Moreover, since $15y_n^2 - x_n^2 = D \equiv 3 \pmod 4$, $x_n$ and $y_n$ have opposite parities, so $y_{n+1} = 4y_n + x_n \equiv y_n + 1 \pmod 2$ and $(-1)^{y_n} = (-1)^{y_0 + n}$ for all $n \in \mathbb{Z}$. Summing the two absolutely convergent geometric series ($\varepsilon > 7$) gives
$$\sum_{n=0}^\infty (-1)^{y_0 + n}\varepsilon^{-n}(\sqrt{15}y_0 - x_0) + \sum_{m=1}^\infty (-1)^{y_0 - m}\varepsilon^{-m}(\sqrt{15}y_0 + x_0) = (-1)^{y_0}\left[\sqrt{15}y_0\frac{1 - \varepsilon^{-1}}{1 + \varepsilon^{-1}} - x_0\right].$$
Since $\frac{1 - \varepsilon^{-1}}{1 + \varepsilon^{-1}} = \frac{\varepsilon - 1}{\varepsilon + 1} = \frac{3 + \sqrt{15}}{5 + \sqrt{15}} = \frac{(3 + \sqrt{15})(5 - \sqrt{15})}{10} = \frac{\sqrt{15}}{5}$, we have $\sqrt{15}y_0 \cdot \frac{\sqrt{15}}{5} = 3y_0$, so the orbit sum equals $(-1)^{y_0}(3y_0 - x_0)$. Summing over $(x_0, y_0) \in \mathcal{F}(D)$ yields
$$c_D(F_{15}) = \sum_{y \in \mathbb{Z}} (-1)^y H(D - 15y^2) - \sum_{(x, y) \in \mathcal{F}(D)} (-1)^{y - 1}(3y - x).$$

**Step 4 (Projection to $\Gamma_0(1200)$ and finite valence-formula check).** We project $F_{15} \in M_2(\Gamma_0(240), \chi_{60})$ onto the exponents $D \equiv 3 \pmod 4$ with $\left(\frac{D}{5}\right) = +1$:
- First, $F_{15,\mathrm{odd}}(\tau) := \frac{1}{2}\bigl(F_{15}(\tau) - F_{15}(\tau + \tfrac{1}{2})\bigr)$ lies in $M_2(\Gamma_0(240), \chi_{60})$: conjugating $\gamma = \begin{pmatrix}a & b \\ c & d\end{pmatrix} \in \Gamma_0(240)$ by $\begin{pmatrix}1 & 1/2 \\ 0 & 1\end{pmatrix}$ gives $\begin{pmatrix}a + c/2 & b + (d-a)/2 - c/4 \\ c & d - c/2\end{pmatrix} \in \Gamma_0(240)$ (as $4 \mid c$ and $a, d$ are odd) with $60 \mid (c/2)$, so $\chi_{60}(d - c/2) = \chi_{60}(d)$.
- Second, twisting by the primitive character $\chi_{-4}$ of conductor $m = 4$ gives $F_{15} \otimes \chi_{-4} \in M_2(\Gamma_0(N_1), \chi_{60}\chi_{-4}^2)$ with $N_1 = \operatorname{lcm}(240, 4^2, 4 \cdot 60) = 240$ (Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Prop. 3.64; Miyake, Lemma 4.3.10). Hence $g := \frac{1}{2}(F_{15,\mathrm{odd}} - F_{15} \otimes \chi_{-4}) = \sum_{D \equiv 3(4)} c_D(F_{15}) q^D \in M_2(\Gamma_0(240), \chi_{60})$.
- Third, since $5 \mid 240$, the Hecke operator $U_5$ maps $M_2(\Gamma_0(240), \chi_{60})$ into itself and $V_5 : f(\tau) \mapsto f(5\tau)$ maps it to $M_2(\Gamma_0(1200), \chi_{60})$, while twisting $g$ by the primitive character $\chi_5 = (\cdot/5)$ of conductor $5$ gives $g \otimes \chi_5 \in M_2(\Gamma_0(N_2), \chi_{60})$ with $N_2 = \operatorname{lcm}(240, 5^2, 5 \cdot 60) = 1200$.
Therefore
$$h(\tau) := \frac{1}{2}\Bigl(g(\tau) - (V_5 U_5 g)(\tau) + (g \otimes \chi_5)(\tau)\Bigr) = \sum_{\substack{D \equiv 3 \pmod 4 \\ (D/5) = +1}} c_D(F_{15})\,q^D \in M_2(\Gamma_0(1200), \chi_{60}).$$
Its square $h(\tau)^2$ lies in $M_4(\Gamma_0(1200))$ (trivial character, since $\chi_{60}^2 = 1$). Because $-I \in \Gamma_0(1200)$, the index of $\Gamma_0(1200)$ in $\operatorname{SL}_2(\mathbb{Z})$ is
$$[\operatorname{SL}_2(\mathbb{Z}) : \Gamma_0(1200)] = 1200 \prod_{p \in \{2, 3, 5\}} \left(1 + \frac{1}{p}\right) = 1200 \cdot \frac{3}{2} \cdot \frac{4}{3} \cdot \frac{6}{5} = 2880.$$
By the valence formula on $X_0(1200)$, any nonzero form in $M_4(\Gamma_0(1200))$ has total order of vanishing $\frac{4}{12} \cdot 2880 = 960$, so if $c_D(h) = 0$ for all $D \le 480$ then $\operatorname{ord}_\infty(h^2) \ge 962 > 960$, forcing $h^2 \equiv 0$ and hence $h \equiv 0$.

Exact rational computation in `psi_star/v244/proof_m98.py` (Check 3) verifies $c_D(h) = 0$ for all $D \le 2000$ with $D \equiv 3 \pmod 4$ and $(D/5) = +1$ (all $200$ values, over $4\times$ the bound $480$, $0$ mismatches). Thus $h \equiv 0$, proving the identity for all $D \equiv 3 \pmod 4$ with $(D/5) = +1$. $\square$

---

## 3. Parity of $H(D - 15y^2)$ for odd $y$

**Lemma P331 (proved, given Hurwitz's class number formula and Gauss's genus theory).** Let $D > 0$ satisfy $D \equiv 11$ or $59 \pmod{60}$. Then for every odd integer $y$ with $15y^2 < D$, $H(D - 15y^2)$ is an even integer. Consequently,
$$\sum_{y \in \mathbb{Z}} (-1)^y H(D - 15y^2) \equiv \sum_{k \in \mathbb{Z}} (-1)^k H(D - 60k^2) \pmod 4.$$

*Proof.* Set $N := D - 15y^2 > 0$. Since $D \equiv 3 \pmod 4$ and $y$ is odd, $N \equiv 3 - 3 = 0 \pmod 4$. Write $N = d_0 f^2$ where $-d_0 < 0$ is a fundamental imaginary quadratic discriminant and $f \ge 1$. By Hurwitz's class number formula,
$$H(d_0 f^2) = \frac{h(-d_0)}{w(-d_0)/2} \prod_{q^a \parallel f} F_{d_0}(q^a), \qquad F_{d_0}(q^a) = 1 + \sum_{k=1}^a q^{k-1}\!\left(q - \left(\frac{-d_0}{q}\right)\right),$$
where $w(-3) = 6$, $w(-4) = 4$, and $w(-d_0) = 2$ for $d_0 > 4$. We check all possibilities for $d_0$:
- $d_0 = 3$: impossible, since $3 \mid N$ implies $3 \mid D$, contradicting $D \equiv 2 \pmod 3$.
- $d_0 = 4$: impossible, since $D - 15y^2 = 4f^2$ gives $f^2 \equiv D \equiv 2 \pmod 3$.
- $d_0 = 8$: impossible, since $D - 15y^2 = 8f^2$ gives $3f^2 \equiv D \equiv \pm 1 \pmod 5$, i.e. $f^2 \equiv \pm 2 \pmod 5$.
- $d_0 > 8$ even: then $4 \mid d_0$ and $d_0$ has at least one odd prime factor (so $\omega(d_0) \ge 2$). By Gauss's genus theory, $2^{\omega(d_0) - 1} \mid h(-d_0)$, so $2 \mid h(-d_0)$, and since $w(-d_0) = 2$ and every $F_{d_0}(q^a) \in \mathbb{Z}$, $H(N) \in 2\mathbb{Z}$.
- $d_0 > 3$ odd: then $d_0 \equiv 3 \pmod 4$ and $w(-d_0) = 2$. Since $4 \mid d_0 f^2$, we have $2 \mid f$, so $2^a \parallel f$ with $a \ge 1$. Because $\left(\frac{-d_0}{2}\right) \in \{\pm 1\}$ is odd, the $k = 1$ term of $F_{d_0}(2^a)$ is $2 - \left(\frac{-d_0}{2}\right) \equiv 1 \pmod 2$ while all $k \ge 2$ terms are even; hence $F_{d_0}(2^a) \equiv 1 + 1 \equiv 0 \pmod 2$, and again $H(N) \in 2\mathbb{Z}$.

Since $D - 15y^2 \ne 0$ (as $15 \nmid D$), splitting $\sum_{y \in \mathbb{Z}} (-1)^y H(D - 15y^2)$ into $y = 0$, pairs $\pm y$ with $y > 0$ odd, and pairs $\pm 2k$ with $k \ge 1$ gives
$$\sum_{y \in \mathbb{Z}} (-1)^y H(D - 15y^2) = H(D) - 2 \sum_{\substack{y > 0 \text{ odd} \\ 15y^2 < D}} H(D - 15y^2) + 2 \sum_{\substack{k \ge 1 \\ 60k^2 < D}} H(D - 60k^2).$$
The odd-$y$ sum is divisible by $4$ by the above, and in the even-$y$ sum $+2 \equiv 2(-1)^k \pmod 4$ for every $k \ge 1$, giving $H(D) + 2\sum_{k \ge 1} (-1)^k H(D - 60k^2) = \sum_{k \in \mathbb{Z}} (-1)^k H(D - 60k^2) \pmod 4$. $\square$

---

## 4. Proof of Observation M98 and unconditional classification

**Theorem 263 (proved, given Lemmas P329, P330, P331 and `v235` Lemma P312).** *(Proves Observation M98 of `docs/addendum-v235.md`.)* For all integers $n \ge 1$ (resp. $n \ge 0$),
$$(\mathrm{M0}) \qquad c(\psi_0; n) \equiv H(60n - 1) + 2 A_0(60n - 1) \pmod 4,$$
$$(\mathrm{M1}) \qquad c(\psi_1; n) \equiv H(60n + 11) + 2 B_1(60n + 11) \pmod 4.$$
Equivalently,
$$(\mathrm{M0'}) \qquad c(\psi_0; n) + c(F_3(1, 1); n) \equiv H(60n - 1) + R_0(60n - 1) \pmod 4,$$
$$(\mathrm{M1'}) \qquad c(\psi_1; n) + c(F_1(1, 1); n) \equiv H(60n + 11) + R_1(60n + 11) \pmod 4.$$

*Proof.* Set $\alpha = 1$, $D_n = 60n - 1$ ($n \ge 1$), $\psi = \psi_0$, or $\alpha = 3$, $D_n = 60n + 11$ ($n \ge 0$), $\psi = \psi_1$. Under the bijection of `v235` Lemma P312 (a), each lattice point $(x, y) \in \mathcal{F}(D_n)$ corresponds uniquely to $(X, Y) = (\varepsilon_X \tilde{X}, \varepsilon_Y \tilde{Y})$ with $\tilde{X} = 5y - x > 0$, $\tilde{Y} = 3y - x > 0$, $\varepsilon_X, \varepsilon_Y \in \{\pm 1\}$, $X = 10r + \alpha$, $Y = 6s + 1$, $3|X| > 5|Y|$, and $(5r^2 + \alpha r - 3s^2 - s)/2 = n$.

By Lemma P329 (b), the coefficient of $q^n$ in $\theta_4(0, q)\psi(q)$ is
$$[q^n]\bigl(\theta_4(0, q)\psi(q)\bigr) = \sum_{(x, y) \in \mathcal{F}(D_n)} (-1)^s \varepsilon_X.$$
By Lemmas P330 and P331, the coefficient of $q^n$ in $\theta_4(0, q) \sum_m H(D_m) q^m$ satisfies
$$[q^n]\!\left(\theta_4(0, q) \sum_m H(D_m) q^m\right) = \sum_{k \in \mathbb{Z}} (-1)^k H(D_n - 60k^2) \equiv \sum_{(x, y) \in \mathcal{F}(D_n)} (-1)^{y - 1}(3y - x) \pmod 4.$$

We compare the two summands modulo $4$ at each $(x, y) \in \mathcal{F}(D_n)$. Since $15y^2 - x^2 = D_n \equiv 3 \pmod 4$, $x$ and $y$ have opposite parities, so $\tilde{Y} = 3y - x$ is odd and $(-1)^{y - 1} = (-1)^x$. Every odd integer $u$ satisfies $u \equiv \left(\frac{-4}{u}\right) \pmod 4$, and $\left(\frac{-4}{-u}\right) = -\left(\frac{-4}{u}\right)$. From $Y = 6s + 1 \equiv 2s + 1 \pmod 4$ we have $(-1)^s = \left(\frac{-4}{Y}\right) = \varepsilon_Y \left(\frac{-4}{\tilde{Y}}\right)$. Thus the two signs $\sigma_1 := (-1)^s \varepsilon_X = \varepsilon_X \varepsilon_Y \left(\frac{-4}{\tilde{Y}}\right)$ and $\sigma_2 := (-1)^{y - 1} \left(\frac{-4}{\tilde{Y}}\right) \equiv (-1)^{y - 1}(3y - x) \pmod 4$ lie in $\{\pm 1\}$ and have product
$$\sigma_1 \sigma_2 = \varepsilon_X \varepsilon_Y (-1)^{y - 1} = \varepsilon_X \varepsilon_Y (-1)^x.$$
As shown in the proof of `v235` Lemma P312 (a), $2(r + s) \equiv X + Y - (\alpha + 1) \pmod 4$, where $X + Y = \varepsilon_X(8y - 2x) \equiv 2x \pmod 4$ if $\varepsilon_X = \varepsilon_Y$ and $X + Y = \varepsilon_X(2y) \equiv 2(x + 1) \pmod 4$ if $\varepsilon_X = -\varepsilon_Y$; in both cases $(-1)^{r + s} = (-1)^{(\alpha + 1)/2} \varepsilon_X \varepsilon_Y (-1)^x$, hence
$$\sigma_1 \sigma_2 = (-1)^{(\alpha + 1)/2}(-1)^{r + s}.$$
For any $\sigma_1, \sigma_2 \in \{\pm 1\}$ we have $\sigma_1 - \sigma_2 \equiv 1 - \sigma_1 \sigma_2 \pmod 4$ (both sides are $0 \pmod 4$ if $\sigma_1 = \sigma_2$, and $2 \pmod 4$ if $\sigma_1 = -\sigma_2$). Summing over $(x, y) \in \mathcal{F}(D_n)$ therefore gives
$$[q^n]\bigl(\theta_4(0, q)\psi(q)\bigr) - [q^n]\!\left(\theta_4(0, q)\sum_m H(D_m) q^m\right) \equiv \sum_{(x, y) \in \mathcal{F}(D_n)} \bigl(1 - (-1)^{(\alpha + 1)/2}(-1)^{r + s}\bigr) \pmod 4.$$
- For $\alpha = 1$ ($\psi_0$, $D_n = 60n - 1$): $(-1)^{(\alpha + 1)/2} = -1$, so the right-hand side equals $R_0(D_n) + c(\mathcal{N}^+_{(1, 1)}; n) = R_0(D_n) - c(F_3(1, 1); n) = 2 A_0(D_n)$ by Lemma P329 (b) and `v235` Lemma P312 (a)–(b).
- For $\alpha = 3$ ($\psi_1$, $D_n = 60n + 11$): $(-1)^{(\alpha + 1)/2} = +1$, so the right-hand side equals $R_1(D_n) - c(\mathcal{N}^+_{(3, 1)}; n) = R_1(D_n) - c(F_1(1, 1); n) = 2 B_1(D_n)$ by Lemma P329 (b) and `v235` Lemma P312 (a)–(b).

Hence, as congruences of power series in $\mathbb{Z}[[q]]$,
$$\theta_4(0, q)\psi_0(q) \equiv \theta_4(0, q) \sum_{n \ge 1} H(60n - 1) q^n + 2 \sum_{n \ge 1} A_0(60n - 1) q^n \pmod 4,$$
$$\theta_4(0, q)\psi_1(q) \equiv \theta_4(0, q) \sum_{n \ge 0} H(60n + 11) q^n + 2 \sum_{n \ge 0} B_1(60n + 11) q^n \pmod 4.$$
Finally, since $\theta_4(0, q) = 1 + 2\sum_{k \ge 1} (-1)^k q^{k^2}$ satisfies $\theta_4(0, q)^2 \equiv 1 \pmod 4$ and $2\theta_4(0, q) \equiv 2 \pmod 4$, multiplying both congruences by $\theta_4(0, q)$ yields (M0) and (M1). The equivalent forms (M0′) and (M1′) follow immediately from $2A_0 = R_0 - c(F_3(1, 1))$ and $2B_1 = R_1 - c(F_1(1, 1))$. $\square$

**Corollary 106 (proved, given Theorem 263 and `v235` Lemmas P311 (a), P312, P313).** Theorem 246 and Corollary 100 of `docs/addendum-v235.md` hold unconditionally (without the numerical Observation M98, and without Corollary 9 of `v105`). In particular, for $c(n) = c(\psi_0; n)$ ($n \ge 1$; also $c(f_0; n)$ for odd $n$) with $D = 60n - 1 = D_0 f^2$, or $c(n) = c(\psi_1; n)$ ($n \ge 0$; also $c(f_1; n)$ for even $n$) with $D = 60n + 11 = D_0 f^2$ ($D_0$ squarefree):
1. $c(n)$ is odd if and only if $D_0 = p$ is prime and $v_p(D) \equiv 1 \pmod 4$;
2. whenever $c(n)$ is even, $c(n) \equiv 2 \pmod 4$ if and only if $D_0 = pq$ (two distinct primes) with $v_p(D) \equiv v_q(D) \equiv 1 \pmod 4$ and either ($p, q \equiv \pm 7, \pm 17 \pmod{60}$ with $(p/q) = +1$) or ($p, q \not\equiv \pm 7, \pm 17 \pmod{60}$ with $(p/q) = -1$), and $c(n) \equiv 0 \pmod 4$ in every other even case.

*Proof.* Substitute Theorem 263 in place of Observation M98 in the proof of Theorem 246 (`v235` §5), and Lemma P329 (b) in place of Corollary 9 of `v105` in the proof of `v235` Lemma P312 (a). $\square$

---

## 5. Numerics

`psi_star/v244/proof_m98.py` (12.65 s; `sympy`, `mpmath`). Output in `psi_star/v244/run_log.txt`. All 7 checks passed with 0 mismatches:

| check | statement tested | range | result |
|---|---|---|---|
| 1 | Lemma P329 (a): symbolic recurrences $S_r = R_r^{(1)}$, $T_r = R_r^{(0)}$; direct Bailey pair sums | $r \le 12$; $n \le 10$ to $q^{150}$ | 0 mismatches |
| 2 | Lemma P329 (b): exact Hecke–Rogers identities for $\theta_4\psi_0, \theta_4\psi_1, -F_3(1,1), F_1(1,1)$ | $q^{1000}$ | 0 mismatches |
| 3 | Lemma P330: exact rational identity for $D \equiv 3 \pmod 4$, $(D/5) = +1$ (Sturm bound $B = 480$) | $D \le 2000$ ($200$ values) | 0 mismatches |
| 4 | Lemma P330: numerical modularity of $\widehat{\mathcal{H}}$ ($\Gamma_0(4)$), $F_{15}$ ($\Gamma_0(240)$, all 16 $d \bmod 60$), test projection ($\Gamma_0(1200)$) | 5 + 16 + 7 matrices | max err $6.4 \cdot 10^{-12}$, $1.6 \cdot 10^{-19}$, $2.2 \cdot 10^{-8}$ |
| 5 | Lemma P331: $H(D - 15y^2) \in 2\mathbb{Z}$ for $D \equiv 11, 59 \pmod{60}$, $y$ odd | $D \le 6000$ ($1330$ pairs) | 0 exceptions |
| 6 | Theorem 263: pointwise sign identity and $A_0, B_1$ indicators on $\mathcal{F}(D)$ | $D \le 60\,000$ ($2133$ points) | 0 mismatches |
| 7 | Theorem 263: direct end-to-end verification of (M0) and (M1) | $n \le 1000$ ($2001$ values) | 0 mismatches |

**What did not work (during exploration, before finding the $\theta_4(15\tau)\widehat{\mathcal{H}}(\tau)$ route):**
- Splitting into modular ($D \equiv 3 \pmod 8$) and mock ($D \equiv 7 \pmod 8$) halves separately: yields clean weight-$3/2$ and weight-$1/2$ mod-4 generating functions for $H(D)$ ($\sum H(24k+11)q^k \equiv (q;q)_\infty^2 \psi(q^3) \pmod 4$ and $\sum H(8m-1)q^m \equiv -A(-q) \pmod 4$), and $S_1 + i S_0$ is an exact weight-$3/2$ Hecke eigenform with $a_p \equiv (p+1)\chi_0(p) \pmod 4$, but separating $24k^2$ / $8k^2$ from $120k^2$ obscures the shared $\mathbb{Z}[\sqrt{15}]$ fundamental domain.
- Linear combinations of generalized Dirichlet $L$-values $L(0, \psi\chi_{-D})$ over all 16 even characters $\psi$ modulo $120$: $2A_0(D)$ does not lie in their $\mathbb{Z}/4\mathbb{Z}$-span on the first 20 squarefree $D \equiv 59 \pmod{120}$.
- Multiplying $\sum H(120m - 1)q^m$ by $\theta_4(120\tau)$ rather than $\theta_4(15\tau)$: leaves a nonzero weight-$2$ cusp form whose mod-4 reduction still mixes $5a^2 - 6b^2$ and $15y^2 - x^2$. Working directly at level $15$ with $\theta_4(15\tau)\widehat{\mathcal{H}}(\tau)$ unifies both halves immediately and makes the projected weight-$2$ form vanish identically.
