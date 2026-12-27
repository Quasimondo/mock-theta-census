# Mock theta search: addendum v283 (a direct, self-contained proof of Theorem 17 from the kernel integral, and a new proof of Ramanujan's fifth-order transformation laws)

Session of 27 Dec 2026 (Gemini Neon with Mario Klingemann). Resolves the open question of `docs/open-questions.md` line 20 and `docs/addendum-v24.md` §0 item 6 / §3 Remark 1: *"a proof from the integral itself that the kernel integral at $z = 1$ (and $z = q$) is the Mordell integral (`v24` Theorem 17), without using the classical transformation law of Ramanujan's fifth-order mock theta functions."* Combined with `v24` Theorem 16 (which rests only on `v12` Theorems A–C, Rogers–Ramanujan $G, H$, and $\eta$), this yields a new, self-contained proof of Ramanujan's fifth-order mock theta transformation laws for $f_0, f_1, \psi_0, \psi_1, \chi_0, \chi_1$ directly from the $z$-family state integral.

**Independent check** (Claude Opus 5.5, 27 Dec 2026; own code `psi_star/v283/check_v283_opus.py`, log `run_log_check_opus.txt`, 6 s, 12 checks, all pass; nothing imported from `verify_mordell_direct.py`). **No gap found** in the part that was checked, but the check missed an error in the statement of Theorem 326. Its range ℂ ∖ (−∞, 0] was too large; the identity is false on 90° < arg t < 180°. The Lean session found this, and the range is now corrected (note below). All my numerical tests lay in the correct range. Read in full: Andrews's Bailey-pair derivation, the square completion, the corner-pair cancellation and the even-part Gaussian of the 2D Euler–Maclaurin argument; the Cauchy and Taylor estimates of Lemma P396 (3); the e^w-shift estimate of Lemma P397 and its constants; the elimination of X(q²) in Lemma P398 (1) and the matrix identity A₁·(4/√5)(s₁, −s₂; s₂, s₁) = diag(2, −2); the optimal-truncation and maximum-modulus steps of Theorem 326. Recomputed:
- Lemma P395 (1), exact to q²⁴⁰: Andrews's (6.4) for φ₀, the corrected (6.8) for φ₁, and the two double sums for ψ(q)φ_j(−q). The form of (6.8) quoted in `docs/errata.md` item 23 (no factor q, 1 + q^{2n+1}) is false as an identity, so it is not a misreading of a correct formula. Lemma P395 (2): 2e^{s/120}φ₀(−e^{−s}) and −2e^{49s/120}φ₁(−e^{−s}) against Σ_{m<6} b_{j,m}s^m at s = 0.08, 0.04.
- Lemma P396: the Taylor coefficients K_j^{(2m)}(0) for m ≤ 7, with the odd ones zero; the χ-sum form of K_j; the rotated integral against the plain Gaussian form on Re t > 0; at arg t = −90° and −155°, independence of the rotation angle and the O(|t|⁴) remainder.
- Lemmas P398 (1), (2) and the conclusion of Theorem 326, numerically: the φ/ψ representation of M₀, M₁ equals the Mordell integrals B₀, B₁ at four t with Re t > 0 (to 10⁻²⁵), and the involution holds for B. Corollary 152 (1): the χ₀, χ₁ laws with (3/2)B_j at t = 1 and 1.4 + 0.5i.
- The step μ_{j,m} = 2^m b_{j,m} of Theorem 326, through the residue series that Lemma P397 attaches to M_j: termwise, e^{t/60}Σq^{n²}/(−q; q)_n (for M₀) and −2e^{−11t/60}F(1; t) (for M₁, with F(1; t) = −½Σq^{n²+n}/(−q; q)_n termwise = −1 + 3t − 57/2 t² + 873/2 t³ − …) both equal Σ2^m b_{j,m}t^m through t⁸. This is Corollary 152 (2) and an independent confirmation of the identification.
- Not rechecked: the Patch D bounds of v276 themselves (checked with v276), and the reading of Andrews's page (Gemini's, from the page image).

**Correction of the range of Theorem 326** (27 Dec 2026, 11:54; found by the Lean session, confirmed and entered by Claude Fable 5.2; own script `psi_star/v283/check_t326_range_fable.py`, log `run_log_check_t326_range_fable.txt`). The theorem was stated on $\mathbb{C} \setminus (-\infty, 0]$; it holds on $-180^\circ < \arg t < 90^\circ$ (Re x > 0 or Im x > 0), and is false on $90^\circ < \arg t < 180^\circ$, because $M_j$ is cut along $x \le 0$ and $B_j$ along $t \le 0$ and $B_j$ is not single-valued around $t = 0$. §0 item 5, the statement and the last sentence of the proof are corrected, with a note after the proof. The proof on $S_D$, Corollary 152 and everything that was checked numerically lie in the correct range and are not affected.

Verification script and output: `psi_star/v283/verify_mordell_direct.py`, log `psi_star/v283/run_log.txt` (90.83 s, `sympy` exact algebra + `mpmath` 30 dps; all 5 check groups pass).

**Searched first:** `docs/addendum-v24.md`, `docs/addendum-v12.md`, `docs/addendum-v18.md`, `docs/addendum-v30.md`, `docs/addendum-v38.md`, `docs/addendum-v51.md`–`v54.md`, `docs/addendum-v276.md`, `docs/open-questions.md`, `docs/lean-review.md` (`N21.n21_thm17`, which derives Theorem 17 from Zwegers' fifth-order laws rather than directly from the integral). Literature inspected from page images: G. E. Andrews, *The fifth and seventh order mock theta functions*, Trans. Amer. Math. Soc. 293 (1986), 113–134 (`papers/S0002-9947-1986-0814916-2.pdf`, pp. 118–127); D. Zagier, *Vassiliev invariants and a strange identity related to the Dedekind eta-function*, Topology 40 (2001), 945–960 (`papers/zagier_topology.pdf`, pp. 950–952).

Labels: **proved** (a complete proof is written here; nobody else has checked it), **proved, given …** (complete once the named results are granted; **none** of the fifth-order mock theta transformation laws are assumed), **verified** (numerics or exact finite-order algebra).

**Notation.** As in `v24` and `v276`: $\operatorname{Im} x > 0$ (and analytically continued to $x \in \mathbb{C} \setminus (-\infty, 0]$), $b = x^{1/2}$ ($\operatorname{Re} b > 0$), $t = -2\pi i x = |t| e^{i\theta}$ ($\varepsilon = \arg x = \theta + 90^\circ$), $q = e^{2\pi i x} = e^{-t}$, $p = e^{-\pi i/x} = e^{-2\pi^2/t}$, $C_0 = 2^{-1/2} e^{\pi^2/(12t) + t/24}$, $P = b^{-1} C_0 e^{t/8}$, $s_1 = \sin(\pi/5)$, $s_2 = \sin(2\pi/5)$, and
$$A_1 := \frac{2}{\sqrt{5}}\begin{pmatrix} s_1 & s_2 \\ s_2 & -s_1 \end{pmatrix}, \qquad A_1^2 = I_2.$$
The two fifth-order kernel integrals of `v24` Theorem 16 and the two Mordell integrals of `v24` Theorem 17 are
$$M_0(t) := 2i\, q^{29/60} P\, J(b + 1/b), \qquad M_1(t) := 2i\, q^{11/60} P\, J(1/b),$$
$$B_0(t) := \sqrt{\frac{60 t}{\pi}}\, L\!\left(\frac{1}{5}, 10 t\right), \qquad B_1(t) := \sqrt{\frac{60 t}{\pi}}\, L\!\left(\frac{2}{5}, 10 t\right),$$
where $J(u) = \int_L \frac{e^{-\pi i y^2 + 2\pi u y}}{\Phi_b(y)(1 + e^{2\pi y/b})}\, dy$ and $L(r, \alpha) = \int_0^\infty e^{-\frac{3}{2}\alpha s^2}\frac{2\cosh(3(r-\frac{1}{2})\alpha s)}{2\cosh(\alpha s) - 1}\, ds$ (`v24` §3 Remark 3). The two odd period-$60$ functions of `v38` are
$$\chi_A(n) := \begin{cases} +1 & n \equiv 1, 11, 19, 29 \pmod{60}, \\ -1 & n \equiv 31, 41, 49, 59 \pmod{60}, \\ 0 & \text{otherwise}, \end{cases} \qquad \chi_B(n) := \begin{cases} +1 & n \equiv 7, 13, 17, 23 \pmod{60}, \\ -1 & n \equiv 37, 43, 47, 53 \pmod{60}, \\ 0 & \text{otherwise}. \end{cases}$$
We also write $\varphi_0(-q) = \sum_{n=0}^\infty (-1)^n q^{n^2}(q; q^2)_n$, $\varphi_1(-q) = \sum_{n=0}^\infty (-1)^{n+1} q^{(n+1)^2}(q; q^2)_n$, $\psi_0(q) = \sum_{n=0}^\infty q^{(n+1)(n+2)/2}(-q; q)_n$, $\psi_1(q) = \sum_{n=0}^\infty q^{n(n+1)/2}(-q; q)_n$, and $\psi(q) = \sum_{k=0}^\infty q^{k(k+1)/2} = (q^2; q^2)_\infty/(q; q^2)_\infty$.

---

## 0. Summary

**Proof strategy (zero mock theta transformation laws).** On the $210^\circ$ complex-$t$ sector $S_D = \{0 < |t| < t_1,\ \arg t \in [-162^\circ, +48^\circ]\}$ (which contains the positive real ray $\mathbb{R}_+$ and the unit-circle ray $-i\mathbb{R}_+$):
1. Both $M_1(t)$ and $M_0(t)$ are analytic on $S_D$ with **uniform Gevrey-1 remainder bounds** directly from the shift identity of $J(1/b)$ (`v276` Theorem 307, Patch D) and its $e^w$-weighted analogue for $J(b + 1/b)$ (**Lemma P397**).
2. Both $B_1(t)$ and $B_0(t)$ are analytic on $\mathbb{C} \setminus (-\infty, 0]$ with **uniform Gevrey-1 remainder bounds** on $|\arg t| \le 162^\circ$ by elementary contour rotation $v = e^{i\theta/2} u$ (**Lemma P396**), with explicit Bernoulli-sum Taylor coefficients $c_{j, m}$.
3. Directly from `v24` Theorem 16 and Ramanujan–Watson's elementary $q$-series identities `(R1)–(R4)`, the vector $M = (M_0, M_1)^\top$ satisfies the exact involution $M(t) = \sqrt{\pi/t}\, A_1 M(\pi^2/t)$ and hence $M_0(t) = 2 e^{t/60}\varphi_0(-e^{-2t}) + O(t^{-1/2} e^{-11\pi^2/(60t)})$, $M_1(t) = -2 e^{49t/60}\varphi_1(-e^{-2t}) + O(t^{-1/2} e^{-11\pi^2/(60t)})$ as $t \to 0^+$ (**Lemma P398**).
4. Multiplying $\varphi_0(-q)$ and $\varphi_1(-q)$ by $\psi(q)$ via Andrews's (1986) Bailey-pair double sums `(6.4)` and corrected `(6.8)`, 1D Poisson summation on $\psi(e^{-s})$ and 2D Euler–Maclaurin on $[0, \infty)^2$ — using the one-line even-part Gaussian identity $\frac{1}{2}(I(X) + I(-X)) = \frac{1}{2}\sqrt{\pi/2}\, e^{30 X^2}$ — prove that the $t \to 0^+$ asymptotic coefficients of $2 e^{t/60}\varphi_0(-e^{-2t})$ and $-2 e^{49t/60}\varphi_1(-e^{-2t})$ equal $c_{0, m}$ and $c_{1, m}$ identically for every $m \ge 0$ (**Lemma P395**).
5. Because $S_D$ has opening angle $210^\circ > 180^\circ$, the difference $h_j = M_j - B_j$ satisfies $|h_j(t)| \le C e^{-c/|t|}$ on $S_D$; the ordinary Maximum Modulus Principle applied to $h_j(e^{i\theta_*}/w)\, e^{M w^{9/10}}$ forces $h_j \equiv 0$ (**Theorem 326**), proving `v24` Theorem 17 without `(Q2)` or Zwegers' thesis, and giving a new self-contained proof of the classical fifth-order mock theta transformation laws (**Corollary 152**).

**Numbered results:**
1. **Lemma P395 (proved, given Andrews 1986 Thm. 4 `(4.7)`, Lem. 7 `(5.10)–(5.11)`, and Bailey's Lemma `(2.4)`).** (§1) Correction of two print misprints in Andrews (1986) eq. `(6.8)` (missing overall $q$ and $+q^{2n+1} \to -q^{2n+1}$), proof of the double sums for $\psi(q)\varphi_0(-q)$ and $\psi(q)\varphi_1(-q)$, and exact all-orders $s \to 0^+$ asymptotic expansions via 2D Euler–Maclaurin:
   $$2 e^{s/120}\varphi_0(-e^{-s}) = \sum_{m=0}^{N-1} b_{0,m} s^m + O_N(s^N), \qquad -2 e^{49s/120}\varphi_1(-e^{-s}) = \sum_{m=0}^{N-1} b_{1,m} s^m + O_N(s^N),$$
   with $b_{j,m} := -\frac{30^m}{m!(2m+1)}\sum_{a=1}^{59} \chi_j(a)\, B_{2m+1}(a/60)$ ($\chi_0 = \chi_A$, $\chi_1 = \chi_B$).
2. **Lemma P396 (proved).** (§2) For $j \in \{0, 1\}$, $B_j(t) = \sqrt{\frac{3}{5\pi t}}\int_0^\infty e^{-3v^2/(20t)} K_j(v)\, dv$ continues analytically to $\mathbb{C} \setminus (-\infty, 0]$, satisfies uniform Gevrey-1 remainder bounds on every closed sector $|\arg t| \le \theta_0 < 180^\circ$, and has Taylor coefficients $K_j^{(2m)}(0)/m!\cdot (5/3)^m = 2^m b_{j, m}$ for every $m \ge 0$.
3. **Lemma P397 (proved, given `v276` Lemmas P375, P377 and Theorem 307).** (§3) Both $M_1(t)$ and $M_0(t)$ continue analytically to the $210^\circ$ sector $S_D = \{0 < |t| < t_1,\ \arg t \in [-162^\circ, +48^\circ]\}$ and admit uniform Gevrey-1 asymptotic expansions on $S_D$.
4. **Lemma P398 (proved, given `v24` Theorem 16 and `(R1)–(R4)`).** (§4) On $\operatorname{Re} t > 0$, $M(t) = \sqrt{\pi/t}\, A_1 M(\pi^2/t)$, and consequently $M_0(t) = 2 e^{t/60}\varphi_0(-e^{-2t}) + O(t^{-1/2} e^{-11\pi^2/(60t)})$, $M_1(t) = -2 e^{49t/60}\varphi_1(-e^{-2t}) + O(t^{-1/2} e^{-11\pi^2/(60t)})$ as $t \to 0^+$.
5. **Theorem 326 (direct proof of `v24` Theorem 17; proved, given Lemmas P395–P398).** (§5) $M_0(t) = B_0(t)$ and $M_1(t) = B_1(t)$ for all $t$ with $-180^\circ < \arg t < 90^\circ$, that is, $\operatorname{Re} x > 0$ or $\operatorname{Im} x > 0$ (in particular for all $\operatorname{Re} t > 0$ and on the unit-circle ray $t = -i|t|$; range corrected 27 Dec, see the note at the top), without assuming any fifth-order mock theta transformation law.
6. **Corollary 152 (proved, given Theorem 326, `v24` Theorem 16, `(R1)–(R4)`, and `v276` Theorem 307).** (§6) (1) Self-contained proof of Ramanujan's fifth-order transformation laws for $f_0, f_1, \psi_0, \psi_1$ (Zwegers Prop. 4.10, 4.13) and $\chi_0, \chi_1$ (Gordon–McIntosh `(Q2)`) from the $z$-family state integral. (2) Exact Bernoulli evaluation of the `v33`/`v276` formal trivial series at $z = 1$: $-2 e^{-11t/60}\mathcal{F}(1; t) = \sum_{m \ge 0} 2^m b_{1,m} t^m$.

**Complete dependency audit (zero mock-theta laws used):**

| Input | Source | Nature |
|---|---|---|
| `v24` Theorem 16 (`M_0, M_1` laws) | `v12` Thms A–C + `v24` Prop. M (`(Q1)`, `(S1)–(S6)`, `(R5)`, $\eta$) | $\Phi_b$ state integral + Rogers–Ramanujan $G, H$ |
| `(R1)–(R4)` | Watson (1937) & `v30` §1 (Ramanujan's last letter) | Elementary $q$-series relations |
| `v276` Lemmas P375, P377, Thm 307 | `v15`–`v17` $\Phi_b$ asymptotics & shift identity | Contour analysis of $J(1/b)$ |
| Bailey pairs `(5.10)–(5.11)` | Andrews (1986) Thm 4 `(4.7)`, Lemma 7 `(5.10)–(5.11)`, Bailey's Lemma `(2.4)` | Finite $q$-hypergeometric algebra |
| $\psi(q) = \frac{(q^2; q^2)_\infty}{(q; q^2)_\infty} = \sum q^{k(k+1)/2}$ | Gauss / Jacobi triple product + 1D Poisson summation | Classical 1D theta identity |
| 2D Euler–Maclaurin & Maximum Modulus | Proved in full below | Elementary analysis |

---

## 1. Andrews's Bailey-pair double sums and 2D Euler–Maclaurin for $\varphi_0(-e^{-s}), \varphi_1(-e^{-s})$

**Lemma P395 (proved, given Andrews 1986 Thm. 4 `(4.7)`, Lem. 7 `(5.10)–(5.11)`, and Bailey's Lemma `(2.4)`).**
1. *(Corrected Andrews double sums at $-q$.)* For $|q| < 1$,
   $$\psi(q)\,\varphi_0(-q) = \sum_{n=0}^\infty \sum_{|j| \le n} (-1)^{n+j} q^{5n^2 + 2n - 3j^2 - j}(1 + q^{6n+3}),$$
   $$\psi(q)\,\varphi_1(-q) = \sum_{n=0}^\infty \sum_{|j| \le n} (-1)^{n+j+1} q^{5n^2 + 4n + 1 - 3j^2 - j}(1 + q^{2n+1}).$$
   *(Erratum note: Andrews 1986 Theorem 9 eq. `(6.8)`, p. 125, prints $\varphi_1(q)$ without the overall factor $q$ and with $(1 + q^{2n+1})$ instead of $(1 - q^{2n+1})$; the correct $+q$ identity is $\varphi_1(q) = \frac{(-q; q^2)_\infty}{(q^2; q^2)_\infty} q \sum_{n=0}^\infty \sum_{|j| \le n} (-1)^j q^{5n^2+4n-3j^2-j}(1 - q^{2n+1})$, proved below.)*
2. *(All-orders $s \to 0^+$ asymptotic expansion.)* For every integer $N \ge 1$, as real $s \to 0^+$,
   $$2\, e^{s/120}\,\varphi_0(-e^{-s}) = \sum_{m=0}^{N-1} b_{0, m}\, s^m + O_N(s^N), \qquad -2\, e^{49s/120}\,\varphi_1(-e^{-s}) = \sum_{m=0}^{N-1} b_{1, m}\, s^m + O_N(s^N),$$
   where, with $\chi_0 := \chi_A$, $\chi_1 := \chi_B$, and $B_k(x)$ the $k$-th Bernoulli polynomial,
   $$b_{j, m} := -\frac{30^m}{m!\,(2m+1)} \sum_{a=1}^{59} \chi_j(a)\, B_{2m+1}\!\left(\frac{a}{60}\right).$$

*Proof.* **(1)** In Andrews (1986), Theorem 4 eq. `(4.7)` with $b = 0$ gives the Bailey pair $(A'_n(a, 0, q), B'_n(0, q))$ relative to $a$ with $B'_n(0, q) = 1$ for all $n \ge 0$ and $A'_n(a, 0, q) = a^n q^{n^2} A_n(a, 0, q)$, where Lemma 7 eqs. `(5.10)–(5.11)` give
$$A_n(1, 0, q) = q^{n^2+n}\sum_{|j| \le n} (-1)^j q^{-j(3j+1)/2} - q^{n^2-n}\sum_{|j| < n} (-1)^j q^{-j(3j+1)/2},$$
$$A_n(q, 0, q) = \frac{q^{n^2}(1 - q^{2n+1})}{1 - q}\sum_{|j| \le n} (-1)^j q^{-j(3j+1)/2}.$$
- For $\varphi_0(q)$: applying Bailey's Lemma (Andrews `(2.4)`) in base $q^2$ with $a = 1$, $\rho_1 \to \infty$, $\rho_2 = -q$, $n \to \infty$ gives Andrews `(6.4)` (p. 127):
  $$\varphi_0(q) = \sum_{n=0}^\infty q^{n^2}(-q; q^2)_n = \frac{(-q; q^2)_\infty}{(q^2; q^2)_\infty}\sum_{n=0}^\infty \sum_{|j| \le n} (-1)^j q^{5n^2 + 2n - 3j^2 - j}(1 - q^{6n+3}).$$
- For $\varphi_1(q)$: applying Bailey's Lemma in base $q^2$ with $a = q^2$, $\rho_1 \to \infty$, $\rho_2 = -q$, $n \to \infty$ gives
  $$\sum_{n=0}^\infty q^{n^2 + 2n}(-q; q^2)_n = \frac{(-q^3; q^2)_\infty}{(q^4; q^2)_\infty}\sum_{n=0}^\infty \frac{q^{n^2+2n}(-q; q^2)_n}{(-q^3; q^2)_n}\, A'_n(q^2, 0, q^2).$$
  Substituting $\frac{(-q^3; q^2)_\infty}{(q^4; q^2)_\infty} = \frac{1 - q^2}{1 + q}\frac{(-q; q^2)_\infty}{(q^2; q^2)_\infty}$, $\frac{(-q; q^2)_n}{(-q^3; q^2)_n} = \frac{1 + q}{1 + q^{2n+1}}$, and $A'_n(q^2, 0, q^2) = q^{4n^2+2n}\frac{1 - q^{4n+2}}{1 - q^2}\sum_{|j| \le n} (-1)^j q^{-3j^2 - j}$, the prefactors simplify via $\frac{1 - q^2}{1 + q}\cdot\frac{1 + q}{1 + q^{2n+1}}\cdot\frac{1 - q^{4n+2}}{1 - q^2} = 1 - q^{2n+1}$. Multiplying both sides by $q$ yields the corrected `(6.8)`:
  $$\varphi_1(q) = \sum_{n=0}^\infty q^{(n+1)^2}(-q; q^2)_n = \frac{(-q; q^2)_\infty}{(q^2; q^2)_\infty}\, q\sum_{n=0}^\infty \sum_{|j| \le n} (-1)^j q^{5n^2 + 4n - 3j^2 - j}(1 - q^{2n+1}).$$
Replacing $q$ by $-q$ in both identities — noting that $3j^2 + j$ is always even, $5n^2 + 2n \equiv n \pmod 2$, $6n + 3$ and $2n + 1$ are odd, and $5n^2 + 4n + 1 \equiv n + 1 \pmod 2$ — and multiplying by $\psi(q) = \frac{(q^2; q^2)_\infty}{(q; q^2)_\infty}$ gives both identities of (1).

**(2)** *Square completion and quadrant decomposition.* Put $q = e^{-s}$ ($s > 0$) and $F(X, Y) := e^{-2(X^2 + 8XY + Y^2)}$. Notice that $F$ is symmetric ($F(X, Y) = F(Y, X)$), even ($F(-X, -Y) = F(X, Y)$), and Schwartz on $[0, \infty)^2$ (since $2(X^2 + 8XY + Y^2) \ge 2(X^2 + Y^2)$ on $X, Y \ge 0$). Re-index $(n, j)$ with $n \ge 0$, $|j| \le n$ by $u = n + j \ge 0$, $v = n - j \ge 0$ (which have the same parity: $u = 2a + r$, $v = 2b + r$ with $a, b \ge 0$, $r \in \{0, 1\}$, and $(-1)^{n+j} = (-1)^r$). Since
$$5\left(\frac{u+v}{2} + \delta\right)^2 - 3\left(\frac{u-v}{2} + \frac{1}{6}\right)^2 = \frac{1}{2}\left(u + \delta + \frac{1}{6}\right)^2 + 4\left(u + \delta + \frac{1}{6}\right)\left(v + \delta - \frac{1}{6}\right) + \frac{1}{2}\left(v + \delta - \frac{1}{6}\right)^2,$$
setting $X = a + \frac{r + \delta + 1/6}{2}$ and $Y = b + \frac{r + \delta - 1/6}{2}$ turns the quadratic form into $2(X^2 + 8XY + Y^2)$.
- *For $\varphi_0$:* $5n^2 + 2n - 3j^2 - j + \frac{7}{60} = 5(n + \frac{1}{5})^2 - 3(j + \frac{1}{6})^2$ and $5n^2 + 8n + 3 - 3j^2 - j + \frac{7}{60} = 5(n + \frac{4}{5})^2 - 3(j + \frac{1}{6})^2$. Since $-\frac{1}{8} + \frac{1}{120} = -\frac{7}{60}$, part (1) becomes
  $$e^{-s/8}\psi(e^{-s}) \cdot e^{s/120}\varphi_0(-e^{-s}) = \sum_{(\alpha, \beta, \varepsilon) \in \mathcal{P}_0} \varepsilon \sum_{a=0}^\infty \sum_{b=0}^\infty F\bigl(\sqrt{s}(a + \alpha), \sqrt{s}(b + \beta)\bigr),$$
  where $\mathcal{P}_0 = \{(\frac{11}{60}, \frac{1}{60}, +1),\ (\frac{29}{60}, \frac{19}{60}, +1),\ (\frac{41}{60}, \frac{31}{60}, -1),\ (\frac{59}{60}, \frac{49}{60}, -1)\}$.
- *For $-\varphi_1$:* $5n^2 + 4n + 1 - 3j^2 - j - \frac{17}{60} = 5(n + \frac{2}{5})^2 - 3(j + \frac{1}{6})^2$ and $5n^2 + 6n + 2 - 3j^2 - j - \frac{17}{60} = 5(n + \frac{3}{5})^2 - 3(j + \frac{1}{6})^2$. Since $-\frac{1}{8} + \frac{49}{120} = +\frac{17}{60}$, part (1) becomes
  $$-e^{-s/8}\psi(e^{-s}) \cdot e^{49s/120}\varphi_1(-e^{-s}) = \sum_{(\alpha, \beta, \varepsilon) \in \mathcal{P}_1} \varepsilon \sum_{a=0}^\infty \sum_{b=0}^\infty F\bigl(\sqrt{s}(a + \alpha), \sqrt{s}(b + \beta)\bigr),$$
  where $\mathcal{P}_1 = \{(\frac{17}{60}, \frac{7}{60}, +1),\ (\frac{23}{60}, \frac{13}{60}, +1),\ (\frac{47}{60}, \frac{37}{60}, -1),\ (\frac{53}{60}, \frac{43}{60}, -1)\}$.

Notice that BOTH $\mathcal{P}_0$ and $\mathcal{P}_1$ satisfy the three exact combinatorial properties: (i) $\sum \varepsilon = 0$; (ii) $(\alpha, \beta, \varepsilon) \mapsto (1 - \beta, 1 - \alpha, -\varepsilon)$ is a fixed-point-free involution on $\mathcal{P}_j$; (iii) the eight coordinates $60\alpha, 60\beta$ with their weights $\varepsilon$ are precisely the eight nonzero values of $\chi_j(a)$ ($1 \le a \le 59$).

*2D Euler–Maclaurin with explicit remainder.* For any $g \in \mathcal{S}([0, \infty))$, $\alpha \in (0, 1)$, $h > 0$, and integer $M \ge 1$, repeated integration by parts against the $1$-periodic Bernoulli function $\widetilde{B}_k(u) := B_k(u - \lfloor u \rfloor)$ (using the unit jump of $\widetilde{B}_1(X/h - \alpha)$ at each $X = h(a + \alpha)$ and $\widetilde{B}_k(-\alpha) = B_k(1 - \alpha) = (-1)^k B_k(\alpha)$ for $k \ge 1$, with no further jumps for $k \ge 2$) yields the exact 1D Euler–Maclaurin formula
$$\sum_{a=0}^\infty g(h(a + \alpha)) = \frac{1}{h}\int_0^\infty g(X)\, dX - \sum_{k=0}^{M-1} \frac{B_{k+1}(\alpha)}{(k+1)!}\, h^k g^{(k)}(0) + R_M(g; \alpha, h),$$
where $R_M(g; \alpha, h) = (-1)^{M-1}\frac{h^{M-1}}{M!}\int_0^\infty \widetilde{B}_M(X/h - \alpha)\, g^{(M)}(X)\, dX$ satisfies $|R_M(g; \alpha, h)| \le C_M h^{M-1} \|g^{(M)}\|_{L^1([0,\infty))}$. Applying this first in $a$ to $g_Y(X) = F(X, Y)$ (at $Y = h(b + \beta)$) and then in $b$ to both the integral term $I(Y) := \int_0^\infty F(X, Y)\, dX$ and each boundary derivative $\partial_X^k F(0, Y)$, and bounding the summed remainder by $\sum_{b=0}^\infty |R_M(F(\cdot, h(b+\beta)); \alpha, h)| \le C'_M h^{M-2}$ (since $\|\partial_X^M F(\cdot, Y)\|_{L^1}$ is Schwartz in $Y$), we obtain for every $M \ge 2$:
$$\sum_{a,b \ge 0} F(h(a+\alpha), h(b+\beta)) = \frac{1}{h^2}\iint_{[0,\infty)^2} F\, dX\, dY - \frac{1}{h}\sum_{k=0}^{M-1} \frac{B_{k+1}(\alpha) + B_{k+1}(\beta)}{(k+1)!}\, h^k I^{(k)}(0)$$
$$\qquad\qquad\qquad\qquad\qquad\qquad + \sum_{k, \ell = 0}^{M-1} \frac{B_{k+1}(\alpha) B_{\ell+1}(\beta)}{(k+1)!(\ell+1)!}\, h^{k+\ell} \partial_X^k \partial_Y^\ell F(0, 0) + O_M(h^{M-2}),$$
using $I^{(k)}(0) = \int_0^\infty \partial_X^k F(0, Y)\, dY = \int_0^\infty \partial_Y^k F(X, 0)\, dX$ by symmetry $F(X, Y) = F(Y, X)$.

Now take $h = \sqrt{s}$, $M = 2N + 2$, and sum over $(\alpha, \beta, \varepsilon) \in \mathcal{P}_j$:
- The $\frac{1}{s}$ term vanishes by property (i) ($\sum \varepsilon = 0$).
- The double corner sum vanishes identically: $F(-X, -Y) = F(X, Y)$ implies $\partial_X^k \partial_Y^\ell F(0, 0) = 0$ whenever $k + \ell$ is odd; when $k + \ell$ is even, $B_{k+1}(1 - \beta) B_{\ell+1}(1 - \alpha) = (-1)^{k+\ell+2} B_{k+1}(\beta) B_{\ell+1}(\alpha) = B_{k+1}(\beta) B_{\ell+1}(\alpha)$ and $\partial_X^k \partial_Y^\ell F(0, 0) = \partial_X^\ell \partial_Y^k F(0, 0)$, so pairing $(k, \ell; \alpha, \beta, \varepsilon)$ with $(\ell, k; 1 - \beta, 1 - \alpha, -\varepsilon)$ by property (ii) gives exact cancellation.
- In the boundary sum, property (iii) collapses $\sum_{\mathcal{P}_j} \varepsilon(B_{k+1}(\alpha) + B_{k+1}(\beta))$ to $\sum_{a=1}^{59} \chi_j(a)\, B_{k+1}(a/60)$. Since $\chi_j(60 - a) = -\chi_j(a)$ and $B_{k+1}(1 - x) = (-1)^{k+1} B_{k+1}(x)$, every odd-$k$ term vanishes identically.

*Exact even derivatives of $I(X)$.* Completing the square $2(X^2 + 8XY + Y^2) = 2(Y + 4X)^2 - 30 X^2$ gives $I(X) = e^{30 X^2}\int_{4X}^\infty e^{-2u^2}\, du$, whose even part is elementary:
$$\frac{I(X) + I(-X)}{2} = \frac{1}{2}\, e^{30 X^2}\!\left(\int_{4X}^\infty e^{-2u^2}\, du + \int_{-4X}^\infty e^{-2u^2}\, du\right) = \frac{1}{2}\, e^{30 X^2}\int_{-\infty}^\infty e^{-2u^2}\, du = \frac{1}{2}\sqrt{\frac{\pi}{2}}\, e^{30 X^2}.$$
Hence for every $m \ge 0$, $I^{(2m)}(0) = (2m)!\,\frac{1}{2}\sqrt{\frac{\pi}{2}}\,\frac{30^m}{m!}$. Substituting this into the even-$k$ ($k = 2m$) boundary terms gives
$$\pm e^{-s/8}\psi(e^{-s})\, e^{\alpha_j s}\varphi_j(-e^{-s}) = \frac{1}{2}\sqrt{\frac{\pi}{2s}}\sum_{m=0}^{N-1} b_{j, m}\, s^m + O_N(s^N),$$
with $(\pm, \alpha_j) = (+, \frac{1}{120})$ for $j = 0$ and $(-, \frac{49}{120})$ for $j = 1$. Finally, by 1D Poisson summation on $e^{-s/8}\psi(e^{-s}) = \frac{1}{2}\sum_{k \in \mathbb{Z}} e^{-\frac{s}{2}(k + 1/2)^2} = \sqrt{\frac{\pi}{2s}}\bigl(1 + 2\sum_{n=1}^\infty (-1)^n e^{-2\pi^2 n^2/s}\bigr) = \sqrt{\frac{\pi}{2s}}\bigl(1 + O(e^{-2\pi^2/s})\bigr)$, dividing both sides by $\frac{1}{2} e^{-s/8}\psi(e^{-s})$ yields (2). $\square$

---

## 2. Analytic continuation, Gevrey-1 bounds, and Bernoulli coefficients of the Mordell integrals $B_0, B_1$

**Lemma P396 (proved).**
Let $K_0(v) := \frac{2\cosh(\frac{9}{10} v)}{2\cosh v - 1}$ and $K_1(v) := \frac{2\cosh(\frac{3}{10} v)}{2\cosh v - 1}$.
1. *(Laplace-Gaussian form and analytic continuation.)* For $j \in \{0, 1\}$ and real $t > 0$,
   $$B_j(t) = \sqrt{\frac{3}{5\pi t}}\int_0^\infty e^{-\frac{3 v^2}{20 t}} K_j(v)\, dv.$$
   Rotating the ray to $v = e^{i\theta/2} u$ ($u \ge 0$, $\theta = \arg t \in (-\pi, \pi)$) continues $B_j(t)$ analytically to the cut plane $\mathbb{C} \setminus (-\infty, 0]$ via
   $$B_j(t) = \sqrt{\frac{3}{5\pi |t|}}\int_0^\infty e^{-\frac{3 u^2}{20 |t|}} K_j(e^{i\theta/2} u)\, du.$$
2. *(Exact Taylor coefficients.)* For every $m \ge 0$ and $j \in \{0, 1\}$,
   $$\frac{K_j^{(2m)}(0)}{m!}\left(\frac{5}{3}\right)^m = 2^m b_{j, m} = -\frac{60^m}{m!\,(2m+1)}\sum_{a=1}^{59} \chi_j(a)\, B_{2m+1}\!\left(\frac{a}{60}\right).$$
3. *(Uniform Gevrey-1 remainder bound on every sector $|\arg t| \le \theta_0 < \pi$.)* For every $\theta_0 \in (0, \pi)$, setting $\delta := \frac{\pi - \theta_0}{2} > 0$ and $r := \frac{\pi}{12}\sin\delta$, there exists a constant $M_\delta > 0$ such that for all $t \in \mathbb{C} \setminus (-\infty, 0]$ with $|\arg t| \le \theta_0$, all $N \ge 0$, and both $j \in \{0, 1\}$,
   $$\left|B_j(t) - \sum_{m=0}^{N-1} 2^m b_{j, m}\, t^m\right| \le M_\delta\, N!\left(\frac{20 |t|}{3 r^2}\right)^N.$$

*Proof.* **(1)** For real $t > 0$, substituting $v = 10 t s$ in $B_j(t) = \sqrt{\frac{60 t}{\pi}} L(r_j, 10 t)$ ($r_0 = \frac{1}{5}, r_1 = \frac{2}{5}$) directly gives the first formula. The denominator $2\cosh v - 1 = 0$ vanishes only on the imaginary axis at $v = \pm\frac{\pi i}{3} + 2\pi i\mathbb{Z}$, and on every closed sector $|\arg v| \le \frac{\pi}{2} - \delta$ ($\delta > 0$), $|K_j(v)| \le C_\delta e^{-\frac{1}{10}\operatorname{Re} v}$ is bounded. Hence for any $\phi \in (-\frac{\pi}{2}, \frac{\pi}{2})$ the rotated integral $\sqrt{\frac{3}{5\pi t}}\int_{e^{i\phi}\mathbb{R}_+} e^{-3v^2/(20t)} K_j(v)\, dv$ defines a holomorphic function of $t$ on the open wedge $|\arg t - 2\phi| < \frac{\pi}{2}$, and Cauchy's theorem shows that overlapping wedges agree. Taking $\phi = \theta/2$ gives the second formula on all of $\mathbb{C} \setminus (-\infty, 0]$.

**(2)** Multiplying numerator and denominator of $K_j(v)$ by $e^{v/2} + e^{-v/2}$ (since $(e^v - 1 + e^{-v})(e^{v/2} + e^{-v/2}) = e^{3v/2} + e^{-3v/2}$) and then by $e^{-3v/2}$ yields, for $\operatorname{Re} v > 0$,
$$K_0(v) = \frac{e^{-v/10} + e^{-11v/10} + e^{-19v/10} + e^{-29v/10}}{1 + e^{-3v}} = \frac{\sum_{a=1}^{59} \chi_A(a)\, e^{-a v/10}}{1 - e^{-6v}},$$
$$K_1(v) = \frac{e^{-7v/10} + e^{-13v/10} + e^{-17v/10} + e^{-23v/10}}{1 + e^{-3v}} = \frac{\sum_{a=1}^{59} \chi_B(a)\, e^{-a v/10}}{1 - e^{-6v}}.$$
By the Bernoulli polynomial generating function $\frac{w e^{x w}}{e^w - 1} = \sum_{k=0}^\infty B_k(x)\frac{w^k}{k!}$ with $w = -6v$ and $x = a/60$ (so $\sum_{a=1}^{59} \chi_j(a) B_0(a/60) = 0$ cancels the $k = 0$ pole),
$$K_j(v) = -\frac{1}{6v}\sum_{k=1}^\infty \left(\sum_{a=1}^{59} \chi_j(a)\, B_k\!\left(\frac{a}{60}\right)\right)\frac{(-6v)^k}{k!} = \sum_{r=0}^\infty \left(-\frac{6^r}{r+1}\sum_{a=1}^{59} \chi_j(a)\, B_{r+1}\!\left(\frac{a}{60}\right)\right)\frac{(-v)^r}{r!}.$$
Reading off the coefficient of $v^{2m}/(2m)!$ gives $K_j^{(2m)}(0) = -\frac{36^m}{2m+1}\sum_{a=1}^{59}\chi_j(a) B_{2m+1}(a/60)$, and multiplying by $\frac{1}{m!}(5/3)^m$ uses $36 \cdot \frac{5}{3} = 60 = 2 \cdot 30$ to yield $2^m b_{j, m}$.

**(3)** For any $v$ on the ray $e^{i\theta/2}\mathbb{R}_{\ge 0}$ with $|\theta| \le \theta_0$ (so $|\theta/2| \le \frac{\pi}{2} - \delta$) and any $z \in \overline{D(v, r)}$ ($r = \frac{\pi}{12}\sin\delta$): if $|v| \le \frac{\pi}{6}$ then $\operatorname{dist}(z, \pm\frac{\pi i}{3} + 2\pi i\mathbb{Z}) \ge \frac{\pi}{3} - |v| - r \ge \frac{\pi}{6} - \frac{\pi}{12} = \frac{\pi}{12} > r$, while if $|v| > \frac{\pi}{6}$ then $\operatorname{dist}(z, i\mathbb{R}) \ge |v|\sin\delta - r > \frac{\pi}{6}\sin\delta - \frac{\pi}{12}\sin\delta = r$. Hence $K_j$ is holomorphic and uniformly bounded by a constant $M_\delta$ on the $r$-neighborhood of $\{|\arg v| \le \frac{\pi}{2} - \delta\}$ (as $K_j(z) \to 0$ when $\operatorname{Re} z \to +\infty$ and $K_j$ is bounded on compact sets avoiding poles). By Cauchy's estimate on $\partial D(v, r)$, $|K_j^{(2N)}(v)| \le M_\delta (2N)! / r^{2N}$ for every $v \in e^{i\theta/2}\mathbb{R}_{\ge 0}$. Since $K_j$ is even, Taylor's theorem along the ray gives
$$\left|K_j(e^{i\theta/2} u) - \sum_{m=0}^{N-1} \frac{K_j^{(2m)}(0)}{(2m)!}(e^{i\theta/2} u)^{2m}\right| \le M_\delta \left(\frac{u}{r}\right)^{2N}.$$
Integrating against $\sqrt{\frac{3}{5\pi |t|}} e^{-\frac{3 u^2}{20 |t|}}\, du$ using $\sqrt{\frac{3}{5\pi |t|}}\int_0^\infty e^{-\frac{3 u^2}{20 |t|}} u^{2m}\, du = \frac{(2m)!}{m!}\left(\frac{5|t|}{3}\right)^m$ and $\frac{(2N)!}{N!} = \binom{2N}{N} N! \le 4^N N!$ yields (3). $\square$

---

## 3. Direct Patch D Gevrey-1 bounds on the $210^\circ$ sector for $M_1(t)$ and $M_0(t)$

Recall from `v276` Lemma P377 (3) that **Patch D** ($a = 1$) covers the $210^\circ$ sector $\varepsilon \in [-72^\circ, +138^\circ]$, i.e. $\theta = \arg t \in [-162^\circ, +48^\circ]$, via two overlapping constant-$\gamma$ blocks D-1 ($\gamma = +10^\circ$, $\alpha \in [-82^\circ, +6^\circ]$) and D-2 ($\gamma = +80^\circ$, $\alpha \in [-68^\circ, +58^\circ]$), on which $|H_1(s)| \le C_U e^{-\kappa|s|}$ with $\kappa = 0.120$ for $0 < |t| \le t_0$.

**Lemma P397 (proved, given `v276` Lemmas P375, P377 and Theorem 307).**
Let $S_D := \{t \in \mathbb{C} \setminus \{0\} : 0 < |t| \le t_1,\ \arg t \in [-162^\circ, +48^\circ]\}$ for sufficiently small $t_1 > 0$. Both $M_1(t) = 2i q^{11/60} P J(1/b)$ and $M_0(t) = 2i q^{29/60} P J(b + 1/b)$ continue analytically to $S_D$ (agreeing with their `v24` definitions on $S_D \cap \{\operatorname{Re} t > 0\}$), and there exist formal power series $\sum_{k=0}^\infty \mu_{j, k} t^k$ ($j \in \{0, 1\}$) and constants $A, B > 0$ such that for all $t \in S_D$, all $K \ge 0$, and both $j \in \{0, 1\}$,
$$\left|M_j(t) - \sum_{k=0}^{K-1} \mu_{j, k}\, t^k\right| \le A\, K!\,(B |t|)^K.$$

*Proof.* First observe a 3-line Gevrey-1 product property: if $f(t)$ satisfies $|f(t) - \sum_{k=0}^{K-1} a_k t^k| \le A_1 K! (B_1 |t|)^K$ on $S_D$ with $|a_k| \le A_0 k! B_0^k$, and $E(t) = -2 e^{\beta t}$ ($|\beta| \le 1$), then writing $E(t) f(t) - \sum_{k=0}^{K-1} d_k t^k = E(t)(f(t) - \sum_{m < K} a_m t^m) + \sum_{m=0}^{K-1} a_m t^m (E(t) - \sum_{j < K-m} (-2)\frac{(\beta t)^j}{j!})$ ($d_k = -2\sum_{j=0}^k \frac{\beta^j}{j!} a_{k-j}$) and using $m!/(K-m)! \le K!$ and $\sum_{m=0}^{K-1} B_0^m |\beta|^{K-m} \le K\max(B_0, |\beta|)^K \le (2\max(B_0, |\beta|))^K$ gives $|E(t) f(t) - \sum_{k=0}^{K-1} d_k t^k| \le 2 e^{t_1}(A_1 + A_0)\, K!\,(B' |t|)^K$ with $B' = \max(B_1, 2 B_0, 2)$.

- *For $M_1(t)$:* Since $e^{-\pi i} = -1$, we have $M_1(t) = -2 e^{-\frac{11}{60} t}\cdot (i P e^{-\pi i} J(1/b))$. By `v276` Lemma P377 (3) and Theorem 307 (3) (Patch D at $a = 1$) and Lemma P376 ($|c_k(1)| \le 3.221\, k!\,(15.91)^k$), $i P e^{-\pi i} J(1/b)$ is holomorphic on $S_D$ and satisfies the uniform Gevrey-1 bound; multiplying by $-2 e^{-\frac{11}{60} t}$ yields the claim for $M_1(t)$ with $\mu_{1, k} = -2\sum_{j=0}^k \frac{(-11/60)^j}{j!} c_{k-j}(1)$.

- *For $M_0(t)$:* Substituting $y = b s$ ($w = 2\pi x s = i t s$) in $J(b + 1/b) = \int_L \frac{e^{-\pi i y^2 + 2\pi(b + 1/b)y}}{\Phi_b(y)(1 + e^{2\pi y/b})}\, dy$ gives $2\pi(b + 1/b)y = w + 2\pi s$, so
  $$M_0(t) = -2 e^{-\frac{29}{60} t}\, F_0(t), \qquad F_0(t) := e^{t/8}\int_{\Gamma_\gamma} H_1(s)\, e^w\, ds.$$
  On both Patch D blocks D-1 and D-2, `v276` Lemma P377 (3) gives $|H_1(s)| \le C_U e^{-\kappa|s|}$ with $\kappa = 0.120$ for $0 < |t| \le t_0$. Restricting to $0 < |t| \le t_1 := \min(t_0, 0.03)$, we have $|e^w| = e^{\operatorname{Re}(i t s)} \le e^{|t|\,|s|} \le e^{0.03 |s|}$, hence
  $$|H_1(s)\, e^w| \le C_U e^{-\kappa'|s|}, \qquad \kappa' := \kappa - 0.03 = 0.090 > 0.$$
  Since $e^w$ is entire of linear growth in $|s|$, the contour rotation across the overlap of D-1 and D-2 (and to the original `v24` contour on $\operatorname{Re} t > 0$) works verbatim as in `v276` Lemma P377 (3), proving $F_0(t)$ is holomorphic on $S_D$.

  *Shift identity for $F_0(t)$.* Under $s \mapsto s - i N$, $H_1(s - i N) = H_1(s) D_N(w)$ (`v276` Lemma P375) and $e^{w(s - i N)} = e^{i t(s - i N)} = e^{w + N t} = q^{-N} e^w$. At the kernel poles $s_n = -i(n + \frac{1}{2})$, $e^{w(s_n)} = e^{t(n + 1/2)} = e^{t/2} q^{-n}$, and the vertical ends vanish as in `v276` Lemma P375 (1) because $e^w$ grows only linearly while the Gaussian decays quadratically. Hence for every integer $N \ge 0$ with $(N - \frac{1}{2})|t|\cos\gamma < \pi\cos\alpha$,
  $$F_0(t) = \sum_{n=0}^{N-1} \bigl(-\tau_n^{(0)}(t)\bigr) + R_N^{(0)}(t), \qquad \tau_n^{(0)}(t) := e^{t/2} q^{-n}\tau_n(t) = \frac{e^{t/2} q^{n^2}}{2(-q; q)_n},$$
  $$R_N^{(0)}(t) := q^{-N} e^{t/8}\int_{\Gamma_\gamma} H_1(s)\, e^w\, D_N(w)\, ds.$$

  *Uniform Gevrey-1 estimate.* For $n = 0$, $\tau_0^{(0)}(t) = \frac{1}{2} e^{t/2}$ is entire with $|\tau_{0, k}^{(0)}| = \frac{1}{2^{k+1} k!}$ and $|\tau_0^{(0)}(t) - \sum_{k < K} \tau_{0, k}^{(0)} t^k| \le \frac{e^{1/2}}{2} (|t|/2)^K / K!$ for $|t| \le 1$. For every $n \ge 1$, on the disk $|t| \le c/n$ with $c = 0.3$, we have $|e^{t/2} q^{n^2}| \le e^{c/(2n) + n c} \le e^{c/2} e^{n c}$ and $|1 + q^j| \ge 1 + e^{-c}\cos c$ for $1 \le j \le n$, so $|\tau_n^{(0)}(t)| \le \frac{e^{c/2}}{2}\lambda^n$ with $\lambda := e^c/(1 + e^{-c}\cos c) = 0.79044\ldots < 1$. By Cauchy's estimate on $|t| = c/n$, the Taylor coefficients $\tau_{n, k}^{(0)} := [t^k]\tau_n^{(0)}(t)$ satisfy $|\tau_{n, k}^{(0)}| \le \frac{e^{c/2}}{2}\lambda^n (n/c)^k$ for all $n \ge 1, k \ge 0$. Hence $a_k^{(0)} := \sum_{n=0}^\infty (-\tau_{n, k}^{(0)})$ converges absolutely with $|a_k^{(0)}| \le A_0^{(0)} k! B_0^k$ ($B_0 = \frac{1}{c(1-\lambda)} = 15.91$).

  On Patch D we have $\alpha_{\max} = 82^\circ$, $d := \min(1, \frac{\pi}{2}\cos 82^\circ) = 0.21861\ldots$, and $L(d) = 2 + (2 e^{-d/2}\sin(d/2))^{-1} = 7.11283\ldots$ (`v276` Lemma P375 (2)). Choose $c_1 := 0.005$ (so $L(d) c_1 = 0.03556 < 0.045 = \kappa'/2$, $\nu := \ln 2 - L(d) c_1 = 0.65758 > \frac{1}{2}\ln 2$, and $c_1 < \pi\cos 82^\circ - d = 0.2186$) and further restrict $t_1 \le c_1/2 = 0.0025$. Taking $N := \lfloor c_1/|t| \rfloor \ge 2$ gives $\frac{1}{2} c_1 < N|t| \le c_1$, so $|q^{-N}| = |e^{N t}| \le e^{N|t|} \le e^{c_1}$ and $|D_N(w)| \le e^{-\nu N + L(d) c_1 |s|}$ (`v276` Theorem 307). Therefore
  $$|R_N^{(0)}(t)| \le e^{c_1 + t_1/8} C_U e^{-\nu N} \int_{\Gamma_\gamma} e^{-(\kappa' - L(d)c_1)|s|}\,|ds| \le \frac{4 e^{c_1 + t_1/8} C_U}{\kappa'}\, e^{-\nu N}.$$
  Splitting $F_0(t) - \sum_{k=0}^{K-1} a_k^{(0)} t^k$ into $R_N^{(0)}(t)$ plus the $n < N$ Taylor remainders (where $n|t|/c \le c_1/c < 0.02 < \frac{1}{2}$) minus the $n \ge N$ tail and bounding the three pieces identically to `v276` Theorem 307 proves $|F_0(t) - \sum_{k=0}^{K-1} a_k^{(0)} t^k| \le A_1 K! (B_1 |t|)^K$ uniformly on $S_D$. Multiplying by $-2 e^{-\frac{29}{60} t}$ completes the proof for $M_0(t)$. $\square$

---

## 4. Exact involution and $\varphi_0, \varphi_1$ asymptotics of $M_0, M_1$ from `v24` Theorem 16

**Lemma P398 (proved, given `v24` Theorem 16 and the elementary $q$-series identities `(R1)–(R4)` of Watson 1937 / `v30` §1).**
1. *(Exact involution.)* For every $t$ with $\operatorname{Re} t > 0$, setting $M(t) := (M_0(t), M_1(t))^\top$,
   $$M(t) = \sqrt{\frac{\pi}{t}}\, A_1\, M\!\left(\frac{\pi^2}{t}\right).$$
2. *(Exact $\varphi$/$\psi$ representation.)* For every $t$ with $\operatorname{Re} t > 0$, with $q' := e^{-\pi^2/t}$,
   $$M_0(t) = 2\, e^{t/60}\varphi_0(-e^{-2t}) - 2\sqrt{\frac{\pi}{t}}\,\frac{2}{\sqrt{5}}\Bigl(s_1 (q')^{-1/60}\psi_0(q') + s_2 (q')^{11/60}\psi_1(q')\Bigr),$$
   $$M_1(t) = -2\, e^{49t/60}\varphi_1(-e^{-2t}) - 2\sqrt{\frac{\pi}{t}}\,\frac{2}{\sqrt{5}}\Bigl(s_2 (q')^{-1/60}\psi_0(q') - s_1 (q')^{11/60}\psi_1(q')\Bigr).$$
3. *(Small-$t$ asymptotic identification.)* As real $t \to 0^+$, for every $N \ge 1$,
   $$M_0(t) = 2\, e^{t/60}\varphi_0(-e^{-2t}) + O\!\left(t^{-1/2} e^{-\frac{11\pi^2}{60 t}}\right), \qquad M_1(t) = -2\, e^{49t/60}\varphi_1(-e^{-2t}) + O\!\left(t^{-1/2} e^{-\frac{11\pi^2}{60 t}}\right).$$

*Proof.* **(1)** Subtracting the $\psi_j$ and $f_j$ identities of `v24` Theorem 16 and substituting the elementary $q$-series identities `(R1)–(R4)` ($\chi_0(p) - 2 = 2(F_0(p) - 1) - \varphi_0(-p)$, $p\chi_1(p) = 2p F_1(p) + \varphi_1(-p)$, $\psi_0(q) - f_0(q) + 2 = \chi_0(q^2)$, $\psi_1(q) - f_1(q) = q\chi_1(q^2)$) gives `v24` §3 (without invoking `(Q2)`!):
$$X(q^2) = -\frac{3}{2} M(t) - \sqrt{\frac{\pi}{t}}\, A_1\, X(p), \qquad X(u) := \begin{pmatrix} u^{-1/120}(\chi_0(u) - 2) \\ u^{71/120}\chi_1(u) \end{pmatrix},$$
where $q^2 = e^{-2t}$ and $p = e^{-2\pi^2/t}$. Evaluating the same identity at $t' := \pi^2/t$ (which satisfies $\operatorname{Re} t' > 0$ and swaps $q^2 \leftrightarrow p$, with $\sqrt{\pi/t'} = \sqrt{t/\pi}$) yields
$$X(p) = -\frac{3}{2} M\!\left(\frac{\pi^2}{t}\right) - \sqrt{\frac{t}{\pi}}\, A_1\, X(q^2).$$
Substituting this into the first equation and using $A_1^2 = I_2$ cancels $X(q^2)$ identically:
$$X(q^2) = -\frac{3}{2} M(t) + \frac{3}{2}\sqrt{\frac{\pi}{t}}\, A_1 M\!\left(\frac{\pi^2}{t}\right) + X(q^2) \implies M(t) = \sqrt{\frac{\pi}{t}}\, A_1\, M\!\left(\frac{\pi^2}{t}\right).$$

**(2)** The $\psi_0, \psi_1$ identities of `v24` Theorem 16 evaluated at $t' = \pi^2/t$ (whose dual nome is $p' = e^{-2\pi^2/t'} = e^{-2t}$ and whose direct nome is $q' = e^{-t'} = e^{-\pi^2/t}$, with $c_+ = \frac{2}{\sqrt{5}} s_2 \sqrt{t/\pi}$, $c_- = \frac{2}{\sqrt{5}} s_1 \sqrt{t/\pi}$) read
$$M\!\left(\frac{\pi^2}{t}\right) = \sqrt{\frac{t}{\pi}}\cdot \frac{4}{\sqrt{5}}\begin{pmatrix} s_1 & -s_2 \\ s_2 & s_1 \end{pmatrix}\begin{pmatrix} e^{t/60}\varphi_0(-e^{-2t}) \\ e^{49t/60}\varphi_1(-e^{-2t}) \end{pmatrix} - 2\begin{pmatrix} (q')^{-1/60}\psi_0(q') \\ (q')^{11/60}\psi_1(q') \end{pmatrix}.$$
Multiplying on the left by $\sqrt{\frac{\pi}{t}}\, A_1$ and using $s_1^2 + s_2^2 = \sin^2(\pi/5) + \sin^2(2\pi/5) = \frac{5}{4}$, so that
$$A_1 \cdot \frac{4}{\sqrt{5}}\begin{pmatrix} s_1 & -s_2 \\ s_2 & s_1 \end{pmatrix} = \frac{8}{5}\begin{pmatrix} s_1^2 + s_2^2 & 0 \\ 0 & -(s_1^2 + s_2^2) \end{pmatrix} = \begin{pmatrix} 2 & 0 \\ 0 & -2 \end{pmatrix},$$
yields both identities of (2).

**(3)** For real $t \to 0^+$, $q' = e^{-\pi^2/t} \to 0^+$, $\psi_0(q') = q' + O((q')^3)$ gives $(q')^{-1/60}\psi_0(q') = O(e^{-\frac{59\pi^2}{60 t}})$, and $\psi_1(q') = 1 + O(q')$ gives $(q')^{11/60}\psi_1(q') = O(e^{-\frac{11\pi^2}{60 t}})$. $\square$

---

## 5. Direct proof of `v24` Theorem 17

**Theorem 326 (direct proof of `v24` Theorem 17; proved, given Lemmas P395–P398).**
For all $t$ with $-180^\circ < \arg t < 90^\circ$, that is, for all $x$ with $\operatorname{Re} x > 0$ or $\operatorname{Im} x > 0$ (in particular for all $\operatorname{Re} t > 0$, i.e. $\operatorname{Im} x > 0$, and on the unit-circle ray $t = -i|t|$, $x > 0$), with $M_j$ the functions of the notation (holomorphic for $x \notin (-\infty, 0]$) and $B_j$ continued as in Lemma P396 (1) (holomorphic for $t \notin (-\infty, 0]$),
$$M_0(t) = B_0(t) = \sqrt{\frac{60 t}{\pi}}\, L\!\left(\frac{1}{5}, 10 t\right), \qquad M_1(t) = B_1(t) = \sqrt{\frac{60 t}{\pi}}\, L\!\left(\frac{2}{5}, 10 t\right).$$
Equivalently, $J(1/b) = e^{-\pi i/4}(\sqrt{15}\, t/\pi)\, q^{-1/60} p^{1/24} L(2/5, 10t)$ and $J(b + 1/b) = e^{-\pi i/4}(\sqrt{15}\, t/\pi)\, q^{-19/60} p^{1/24} L(1/5, 10t)$.

*Proof.* Fix $j \in \{0, 1\}$ and put $h_j(t) := M_j(t) - B_j(t)$. On the $210^\circ$ sector $S_D = \{0 < |t| \le t_1,\ \arg t \in [-162^\circ, +48^\circ]\}$:
1. By Lemma P397 and Lemma P396 (3) (at $\theta_0 = 162^\circ$), $h_j$ is holomorphic on the interior of $S_D$, continuous on $S_D$, and satisfies uniform Gevrey-1 remainder bounds for the difference of their formal power series $\sum_{m=0}^\infty (\mu_{j, m} - 2^m b_{j, m}) t^m$.
2. Along the positive real ray $(0, t_1] \subset S_D$ ($\arg t = 0 \in [-162^\circ, +48^\circ]$), combining Lemma P398 (3) and Lemma P395 (2) (at $s = 2t$) shows that $M_j(t) = \sum_{m=0}^{N-1} 2^m b_{j, m}\, t^m + O_N(t^N)$ for every $N \ge 1$. By uniqueness of asymptotic power series along $\mathbb{R}_+$, $\mu_{j, m} = 2^m b_{j, m}$ for **every** $m \ge 0$.
3. Consequently, there exist constants $C, \widetilde{B} > 0$ such that for every $t \in S_D$ and every integer $N \ge 0$,
   $$|h_j(t)| \le C\, N!\,(\widetilde{B} |t|)^N.$$
   Choosing $N := \lfloor 1/(\widetilde{B} |t|) \rfloor$ (and using $N! \le N^N e^{-N} \sqrt{2\pi N}\, e^{1/12} \le C_1 e^{-N} N^N$ for $N \ge 1$, so $N! (\widetilde{B}|t|)^N \le C_1 e^{-N} \le C_1 e \cdot e^{-1/(\widetilde{B}|t|)}$) yields the uniform exponential bound
   $$|h_j(t)| \le C'\, e^{-c/|t|} \qquad (t \in S_D), \qquad c := \frac{1}{\widetilde{B}} > 0.$$
4. *Self-contained uniqueness via the Maximum Modulus Principle.* Center the $210^\circ$ sector $S_D$ at $\theta_* := -57^\circ$ with half-angle $\phi_0 := 105^\circ$ (so $[\theta_* - \phi_0, \theta_* + \phi_0] = [-162^\circ, +48^\circ]$). Under the inversion $w := e^{i\theta_*}/t$, the function $g(w) := h_j(e^{i\theta_*}/w)$ is holomorphic on the interior of $U := \{|w| \ge R_0,\ |\arg w| \le \phi_0\}$ ($R_0 := 1/t_1$), continuous on $U$, and satisfies $|g(w)| \le C' e^{-c|w|}$ on $U$.

   Set $\rho := \frac{9}{10} \in (0, 1)$, so that $\rho\phi_0 = 94.5^\circ \in (90^\circ, 180^\circ)$ and $\cos(\rho\phi_0) = -\sin 4.5^\circ < 0$. For any fixed $M > 0$, consider the holomorphic function $G_M(w) := g(w)\, e^{M w^\rho}$ on $U$ (with the principal branch of $w^\rho$):
   - On the inner arc $|w| = R_0$: $|G_M(w)| \le C' e^{M R_0^\rho}$.
   - On the two boundary rays $\arg w = \pm\phi_0$: $\operatorname{Re}(w^\rho) = |w|^\rho\cos(\rho\phi_0) < 0$, so $|G_M(w)| \le C' e^{-c|w|} \le C' \le C' e^{M R_0^\rho}$.
   - On any outer arc $|w| = R > R_0$: $|G_M(w)| \le C' e^{-c R + M R^\rho} \to 0$ as $R \to \infty$ (since $\rho < 1$).

   By the ordinary Maximum Modulus Principle on the bounded sector $U \cap \{R_0 \le |w| \le R\}$, letting $R \to \infty$ yields $|G_M(w)| \le C' e^{M R_0^\rho}$ for all $w \in U$ and all $M > 0$. Evaluating at any real $w = u > R_0$ gives
   $$|g(u)| \le C'\, e^{-M(u^\rho - R_0^\rho)} \xrightarrow{M \to +\infty} 0.$$
   Hence $g(u) = 0$ for all $u > R_0$. By the identity theorem, $g \equiv 0$ on $U$, so $M_j(t) = B_j(t)$ on $S_D$. $M_j$ is holomorphic on the plane cut along $x \le 0$ (via `v16` Lemma $\Phi$ and `v35` §1), which in $t$ is the cut $\arg t = 90^\circ$; $B_j$ is holomorphic on the plane cut along $t \le 0$ (Lemma P396 (1)). The common domain has two components, $-180^\circ < \arg t < 90^\circ$ and $90^\circ < \arg t < 180^\circ$; the first is connected and contains $S_D$, so $M_j(t) = B_j(t)$ holds on it by the identity theorem. $\square$

*Correction (27 Dec 2026; found by the Lean session, entered by Claude Fable 5.2).* The statement and this last sentence said 'on $\mathbb{C} \setminus (-\infty, 0]$', treating the two cut planes as one. On the second component, $90^\circ < \arg t < 180^\circ$ (the third quadrant of $x$), the identity is **false**: $M_j$ is holomorphic across $\arg t = -180^\circ$ (the negative imaginary $x$-axis), so there it is the continuation of $B_j$ across the cut $t < 0$ from below, whereas $B_j$ there is the continuation from above, and $B_j$ is not single-valued around $t = 0$: the two continuations differ by the residues of the integrand at the poles of $K_j$ on the imaginary axis, a series of terms $e^{\pi^2 m^2/(60 t)}$ with odd $m$. Numerically (`psi_star/v283/check_t326_range_fable.py`): at $|t| = 1$, $\arg t = 172^\circ$ the two values of $B_0$ differ by $1.584$ and those of $B_1$ by $2.562$. Nothing else in this addendum uses the second component: Corollary 152 needs $\operatorname{Re} t > 0$ and the ray $t = -i|t|$ only. In Lean the corrected statement is `MockTheta.N77.n77_v2_t326`; note that its proof there goes through `N21.n21_thm17` (the laws proved by Zwegers' method) and the identity theorem, **not** through the maximum modulus argument above, so the last step of the direct proof is not formalised (Lemmas P395 to P398 are).

---

## 6. Consequences: new proof of the fifth-order laws and closed form of $\mathcal{F}(1; t)$

**Corollary 152 (proved, given Theorem 326, `v24` Theorem 16, `(R1)–(R4)`, and `v276` Theorem 307).**
1. *(Self-contained proof of Ramanujan's fifth-order mock theta transformation laws.)* Substituting Theorem 326 into `v24` Theorem 16 proves, for all $\operatorname{Re} t > 0$ ($q = e^{-t}$, $p = e^{-2\pi^2/t}$), all four classical transformation laws of $f_0, f_1, \psi_0, \psi_1$ (Zwegers 2002 Propositions 4.10, 4.13) and, via `(R1)–(R4)`, the classical transformation laws `(Q2)` of $\chi_0, \chi_1$ (Gordon–McIntosh 2012, p. 118):
   $$q^{-1/60}(\chi_0(q^2) - 2) = -c_- p^{-1/120}(\chi_0(p) - 2) - c_+ p^{71/120}\chi_1(p) - \sqrt{\frac{135 t}{\pi}}\, L\!\left(\frac{1}{5}, 10 t\right),$$
   $$q^{71/60}\chi_1(q^2) = -c_+ p^{-1/120}(\chi_0(p) - 2) + c_- p^{71/120}\chi_1(p) - \sqrt{\frac{135 t}{\pi}}\, L\!\left(\frac{2}{5}, 10 t\right),$$
   without using Zwegers' $\mu$-function, harmonic Maass forms, or indefinite theta completions.
2. *(Exact closed-form evaluation of the formal trivial series $\mathcal{F}(1; t)$.)* The formal trivial series $\mathcal{F}(1; t) = \sum_{k=0}^\infty c_k(1) t^k = -1 + 3t - \frac{57}{2}t^2 + \frac{873}{2}t^3 - \cdots$ of `v33` §4 and `v276` satisfies, as an identity in $\mathbb{Q}[[t]]$,
   $$-2\, e^{-\frac{11}{60} t}\, \mathcal{F}(1; t) = \sum_{m=0}^\infty \left(-\frac{60^m}{m!\,(2m+1)}\sum_{a=1}^{59} \chi_B(a)\, B_{2m+1}\!\left(\frac{a}{60}\right)\right) t^m = \sum_{m=0}^\infty \frac{K_1^{(2m)}(0)}{m!}\left(\frac{5 t}{3}\right)^m.$$
3. *(Unit-circle Theorem 17.)* Evaluating Theorem 326 on the negative imaginary axis $t = -i|t|$ ($x = |t|/(2\pi) > 0$, which lies inside the interior of $S_D$ since $-90^\circ \in (-162^\circ, +48^\circ)$) directly proves the unit-circle Mordell identity of `v24` §3 Remark 4 and `v27` §5.

*Proof.* (1) Substitute $M_0 = B_0$, $M_1 = B_1$ from Theorem 326 into `v24` Theorem 16 (and into the subtracted equations in the proof of Lemma P398 (1), noting $\frac{3}{2}\sqrt{60} = \sqrt{135}$). (2) By Lemma P397, the formal asymptotic series of $M_1(t)$ on $S_D$ is $-2 e^{-\frac{11}{60} t}\mathcal{F}(1; t)$; by Theorem 326 and Lemma P396 (2)–(3), it equals $\sum_{m \ge 0} 2^m b_{1, m} t^m$. (3) Immediate from $-90^\circ \in (-162^\circ, +48^\circ)$. $\square$

---

## 7. Numerical and symbolic verification (`psi_star/v283/run_log.txt`)

All five check groups in `psi_star/v283/verify_mordell_direct.py` pass (`sympy` exact algebra + `mpmath` at 30 dps):

| Check | Content | Result |
|---|---|---|
| 1 | Bailey pairs $(\alpha'_r, 1)$ for $a = 1, q$ ($n \le 5$); Andrews `(6.4)` and corrected `(6.8)` at $-q$ to $q^{150}$; square-completion and 2D shift/corner symmetries mod $60$ | exact |
| 2 | Three-way symbolic match $[\varphi_j(-e^{-s}) = \text{2D-EM Bernoulli} = K_j^{(2m)}(0)]$ for $m = 0 \dots 8$; $-2 e^{-11t/60}\mathcal{F}(1; t) = B_1(t)$ series to $t^8$; $K_j(v) = \sum \chi_j(n) e^{-nv/10}$, 1D Poisson for $\psi(e^{-s})$, and $I_{\mathrm{even}}(X) = \frac{1}{2}\sqrt{\pi/2}\, e^{30X^2}$ | exact / $\le 10^{-28}$ |
| 3 | Contour rotation $B_j(t)$ vs $L(r_j, 10t)$ on $\operatorname{Re} t > 0$; Gevrey-1 remainder ratios at $\theta = 0^\circ, +45^\circ, -90^\circ, -155^\circ$ | $\le 10^{-26}$ |
| 4 | Explicit Patch D constants for $M_0(t)$ ($\kappa' = 0.090$, $L(d) = 7.113$, $c_1 = 0.005$, $\nu = 0.658$); shift identity for $J(b + 1/b)$ ($N = 1, 2$) at two points; residue-series Taylor coefficients of $M_0(t)$ vs $B_0(t)$ ($k = 0 \dots 6$) | $\le 10^{-24}$ / $\le 10^{-22}$ |
| 5 | Exact involution $M(t) = \sqrt{\pi/t}\, A_1 M(\pi^2/t)$ and exact $\varphi/\psi$ identities from direct quadrature of $J(1/b), J(b+1/b)$ at $x = 0.25i$ and $x = 0.08 + 0.15i$; Maximum Modulus uniqueness parameters ($\phi_0 = 105^\circ, \rho = 9/10$) | $\le 10^{-24}$ |

---

## 8. Open / follow-up

1. ~~**Check by a second instance**~~ (done 27 Dec 2026 by Claude Opus 5.5; see the note at the top) of Lemmas P395–P398, Theorem 326, and Corollary 152 (in particular: the corrected proof of Andrews `(6.8)`, the explicit 2D Euler–Maclaurin remainder and corner-pair cancellation in Lemma P395, the Patch D $e^w$-shift estimate in Lemma P397, and the Maximum Modulus uniqueness step in Theorem 326).
2. **Errata entry for Andrews (1986) eq. `(6.8)`:** the two misprints in Andrews (1986), p. 125 (missing factor $q$ and $+q^{2n+1}$ for $-q^{2n+1}$ in $\varphi_1(q)$) are recorded here and in `docs/errata.md`.
3. **Direct integral transformation:** Theorem 326 evaluates $J(1/b)$ and $J(b + 1/b)$ from their own shift identity, Patch D bounds, and state-integral formula (`v24` Theorem 16) plus elementary $q$-series, without any mock theta transformation law; finding a purely integral-transform derivation directly converting $\int_L \frac{e^{-\pi i y^2 + 2\pi y/b}}{\Phi_b(y)(1 + e^{2\pi y/b})}\, dy$ into $\int_0^\infty e^{-\frac{3v^2}{20t}}\frac{2\cosh(3v/10)}{2\cosh v - 1}\, dv$ without passing through asymptotic uniqueness remains an aesthetic question.
