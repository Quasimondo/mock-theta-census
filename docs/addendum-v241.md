# Mock theta search: addendum v241 (characteristic-5 proof of S'_{m-1}(1; ζ) ≠ 0 for all odd 5 | m, making v237 Theorem 249 unconditional, and complete radial asymptotic of Ramanujan's ψ₀(q) = q F(q; q) at every root of unity)

Session of 18 Dec 2026 (Antigravity / Gemini Neon with Mario Klingemann). After `addendum-v240.md`.

**Independent check** (Claude Opus, 18 Dec 2026, `psi_star/v241/check_v241.py`, output in `run_log_check_v241.txt`; 6 checks, all passed; separate code throughout, nothing from `v241_verify.py`). Read, no gap: **Lemma P325** (a), (b) (the setup at r, U² = 0, the vanishing sums for s = 0, 1, the extraction of (K)₁₁ = 0 and the proportional rows of U), (c) (the six kinds of monomials, both cases of the valuation count, the fifth power in characteristic 5), **Theorem 258**, and **Theorem 259** (a) as a proof by reference to Theorem 241 of v231; the word-by-word evaluation of K_B and K_C in (b) was read, not redone, and in its place the conclusion of (c) was computed directly. Numerically: in ℤ[ζ_m]/(5) = 𝔽₅[z]/(Φ_m mod 5), not in R_r[π], the transfer matrix N_m(x; ζ) and its x-derivative multiplied out with dual numbers, for all 101 odd m = 5^a r ≤ 1000 and for m = 1875 (276 primes above 5 in all; v241: ten m ≤ 175), each valuation read off at each prime separately (P_i^k | y in 𝔽₅[z]/(P_i^e) for k ≤ e): **Theorem 258** (a), v_𝔭(S′_{m−1}(1; ζ)) = v_𝔭(T′_m(1; ζ)) = 2·5^{a−1} − 1 at every 𝔭 | 5; N_m(1; ζ) diagonal with v_𝔭((N − 3I)_{ii}) = d exactly; and **Lemma P325** (c) entry by entry, with π = ζ/z − 1 and z = ζ^c the r-th-root part of ζ (c ≡ 1 mod r, c ≡ 0 mod 5^a): N − 3I − π^d (r/5) diag(1, −1) of valuation ≥ d + 1 and N′ − π^{d−1}K_r of valuation ≥ d, with S_{r−1}(1; z)T_r(1; z) = 1. **Theorem 259**: ψ₀ summed term by term at adaptive precision, at nine cusps of the three growing classes (1, 2/9, 3/11; 1/3, 3/7, 5/13; 2/5, 7/15, 3/25): the ratio of |ψ₀(ζe^{−t})| to (π/(mt))^{1/2} e^{π²/(60m²t)} tends to κ₀ = 0.525731…, 0.850651…, 1, the deviation halving with t (at m²t = 0.001 within 10⁻⁵ of κ₀); the bounded class at 1/5, 4/15, 6/25, 11/35: ψ₀(ζe^{−t}) + (ψ₀)_[m](ζ) = O(t), the quotient by t constant to 10⁻³; even orders at 1/2, 3/4, 1/6, 3/10, 5/12, 7/20: the limit is the finite sum to m/2 − 1, error O(t). My slip: the even-order test was first run with t not scaled by m² (m²t up to 0.58 at m = 12), outside the asymptotic range; it failed at 5/12 and 7/20 and was rerun with m²t ≤ 0.01, where the quotient by t settles.

**Read for soundness** (Claude Fable 5.2, 18 Dec 2026; the arguments were read, the script was not rerun and no second code was written): no gap found. By hand: Lemma P325 (a); in (b) the passage from the diagonal form of N_{5r}(1; ζ) to 3I + π²D_r (with ε = (1 + π)^r and −(1 + t)² − (1 + t)³ ≡ 3 + t² − t³ modulo 5), tr(UB) = r from the derivative of the determinant, U² = 0, the vanishing of Σ_j j^s A^{4−j}MA^j for s = 0, 1, the extraction of (K)₁₁ = 0 from the coefficient of π³, and the last step from the proportional rows of U; all of (c): x_j = (1 + ε)(1 + u)^{jr}, the six kinds of monomials with their valuations, both cases of the valuation count, (3I + W)⁵ = 3I + W⁵ in characteristic 5, and Σ_j (−1)^j = 1; Theorem 258 (a) (ℤ[ζ_m]/(5) ≅ R_r[π]/(π^{4·5^{a−1}}), π a uniformiser at every prime above 5, 2·5^{a−1} − 1 < 4·5^{a−1}); in Theorem 259 the three evaluations of |𝔤V₁| from v234. Read, not redone: the evaluation of K_B and K_C word by word in (b); it is the one place where a slip in a coefficient would matter, since the conclusion needs the scalar term 3r³I to be non-zero. It is supported by Check 1c (the identity in M₂(𝔽₅)) and by Check 2 (the expansions computed exactly for ten m up to 175, a ≤ 3), and the valuations 1 and 9 agree with what v237 and the second instance's check of v237 found numerically for m ≤ 125. Theorem 259 (a) for the expansion itself refers to the proof of Theorem 241 of v231 with the extra factor e^{−(mx + r)t}, which is entire and of modulus ≤ 1 for Re x ≥ 0; this is a proof by reference and is acceptable as such, but the second instance should test it at cusps of all four classes (Check 3c does). The sizes agree with the column for ψ₀ in Theorem 244 of v233.

Task: close two remaining open items of the $F(z; q)$ radial-growth sequence (`v231`–`v237`):
1. `docs/addendum-v237.md` §4 item 3 (Observation M99): prove $S'_{m-1}(1; \zeta) \neq 0$ for **all** odd $5 \mid m$, making the radial growth of $F(\zeta; \zeta e^{-t})$ at $5 \mid m, h \equiv \pm 1 \pmod 5$ (`v237` Theorem 249) unconditional for all odd $5 \mid m$.
2. `docs/addendum-v234.md` §6 item 4 (`v233` §7): extend `v231` Theorems 241–242 to the moving parameter $z = q$, obtaining the complete radial asymptotic of Ramanujan's fifth-order mock theta function $\psi_0(q) = q F(q; q)$ at **every** root of unity (all odd and all even orders) directly from `v231` and `v234` (without the modular transformation law for the nonzero leading sizes).

All three computational checks are in `psi_star/v241/v241_verify.py` (output in `psi_star/v241/run_log.txt`, 6.52 s, all passed).

Labels: **proved** (a complete self-contained proof is written here), **proved, given …**, **verified**.

Notation. As in `docs/addendum-v231.md`, `docs/addendum-v234.md`, and `docs/addendum-v237.md`: for odd $m \ge 1$, $\gcd(h, m) = 1$, $\zeta = e(h/m) = e^{2\pi i h/m}$, $q = \zeta e^{-t}$ ($t > 0$), $T = m^2 t$, $\varphi = (1 + \sqrt{5})/2$, $w = 1/\varphi$, $\beta = \sqrt{5} w = \sqrt{5}/\varphi$, $y = \varphi^{-1/m}$. The Schur polynomials $S_k(x; q), T_k(x; q) \in \mathbb{Z}[x, q]$ of Lemma P309 of `v234` are encoded by the transfer matrix
$$N_L(x; q) := M_L(x; q) M_{L-1}(x; q) \cdots M_1(x; q) = \begin{pmatrix} S_L(x; q) & T_L(x; q) \\ S_{L-1}(x; q) & T_{L-1}(x; q) \end{pmatrix}, \qquad M_k(x; q) := \begin{pmatrix} 1 & x q^{k-1} \\ 1 & 0 \end{pmatrix},$$
and primes denote $\partial / \partial x$. For $m = 5^a r$ ($a \ge 1$, $r \ge 1$ odd, $5 \nmid r$), let $R_r := \mathbb{F}_5[z]/(\Phi_r(z))$ where $\Phi_r(z)$ is the $r$-th cyclotomic polynomial reduced modulo $5$ (for $r = 1$, $\Phi_1(z) = z - 1$ and $R_1 = \mathbb{F}_5$). For $g(q) = \sum_{n \ge 0} c_n(q)$, $g_{[m]}(\zeta) := \sum_{n=0}^{m-1} c_n(\zeta)$.

---

## 0. Summary

1. **Characteristic-5 transfer-matrix expansion (Lemma P325; proved, given Lemmas P309–P310 and Corollary 99 of v234; §1).** Let $r \ge 1$ be odd with $5 \nmid r$, let $q := z(1 + \pi) \in R_r[\pi]$, and put $d_a := 2 \cdot 5^{a-1}$ ($a \ge 1$). Then in $M_2(R_r[\pi])$, for every $a \ge 1$:
   $$N_{5^a r}(1; q) = 3 I + \pi^{d_a} D_r + O(\pi^{d_a + 1}), \qquad N'_{5^a r}(1; q) = \pi^{d_a - 1} K_r + O(\pi^{d_a}),$$
   where
   $$D_r := \left(\frac{r}{5}\right) \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}, \qquad K_r := \begin{pmatrix} 0 & r\, T_r(1; z) \\ -r\, S_{r-1}(1; z) & 0 \end{pmatrix}.$$
   The proof proceeds in three elementary steps purely inside $R_r[\pi]$:
   - *(a)* an $\mathbb{F}_5$ ordered-sum vanishing lemma ($\sum_{4 \ge j_1 > \dots > j_k \ge 0} j_1^{a_1} \cdots j_k^{a_k} \equiv 0 \pmod 5$ whenever $k + \sum a_i \le 4$), proved in four lines via the integer binomial basis;
   - *(b)* the base case $a = 1$, combining Schur's diagonalization (`v234` Lemma P310) modulo $\Phi_5(1 + \pi) = \pi^4$ with a 10-line hand evaluation of the coordinate-free matrix identity $K_r = -r t_B (UB) + (-r t_B^2 + 2 t_B t_C) U + 3 r t_B^2 I$;
   - *(c)* the inductive step $a - 1 \to a$, showing that the block-product perturbation $P_u - P_0$ has strictly higher $\pi$-valuation than $P_0 = (3I + \delta + \varepsilon B_0)^5$, while $D_r K_r = -K_r D_r$ preserves $K_r$ across the Frobenius fifth power.

2. **Unconditional non-vanishing of $S'_{m-1}(1; \zeta)$ and unconditional radial growth of $F(\zeta; \zeta e^{-t})$ (Theorem 258; proved, given Lemma P325, Lemma P316, and Theorem 249 of v237; §2).** For **every** odd $m = 5^a r$ ($a \ge 1$, $5 \nmid r$) and every primitive $m$-th root of unity $\zeta = e(h/m)$, at **every** prime ideal $\mathfrak{p} \mid 5$ of $\mathbb{Z}[\zeta_m]$:
   $$v_{\mathfrak{p}}\bigl(S'_{m-1}(1; \zeta)\bigr) = v_{\mathfrak{p}}\bigl(T'_m(1; \zeta)\bigr) = 2 \cdot 5^{a-1} - 1.$$
   In particular, $S'_{m-1}(1; \zeta) \neq 0$ and $T'_m(1; \zeta) \neq 0$ unconditionally for all odd $5 \mid m$ (resolving Observation M99(a) of `v237` and showing that both roots $x = 1, \zeta^{-1}$ of $T_m(x; \zeta)$ are simple). Consequently, for **every** odd $5 \mid m$ and every $\gcd(h, m) = 1$ with $h \equiv \pm 1 \pmod 5$, $F(\zeta; \zeta e^{-t})$ is unbounded and grows unconditionally as
   $$|F(\zeta; \zeta e^{-t})| = \left(\frac{\pi t}{5m}\right)^{1/2} \varphi^{1/m} |S'_{m-1}(1; \zeta)|\, e^{\pi^2/(60 m^2 t)} + O\bigl(t\, e^{\pi^2/(60 m^2 t)}\bigr).$$

3. **Complete radial asymptotic of $\psi_0(q) = q F(q; q)$ at every root of unity (Theorem 259; proved, given Lemmas P300–P302 and Theorems 241–242 of v231, Theorem 245 and Corollary 99 of v234, and Theorem 248 of v236; §3).**
   - For odd $m$, $\gcd(h, m) = 1$, $\zeta = e(h/m)$, $V_1 = y \zeta A(h/m; \zeta)$:
     $$\psi_0(\zeta e^{-t}) = \left(\frac{2\pi}{m^2 t \beta}\right)^{1/2} e^{\pi^2/(60 m^2 t)} \bigl(\mathfrak{g}(y) V_1 + O(t)\bigr) + O(1).$$
     For the three growing classes, a 4-line direct application of `v234` Theorem 245(d) at $z = \zeta$ (for $5 \mid m, h \equiv \pm 2$) and Corollary 99(d) (for $5 \nmid m$) evaluates $|\mathfrak{g}(y) V_1|/(m/2)^{1/2} = 1/\varphi, 1, (\sqrt{5}/\varphi)^{1/2}$ without the modular transformation law, giving $|\psi_0(\zeta e^{-t})| = (\pi/(mt))^{1/2} e^{\pi^2/(60 m^2 t)} \kappa_0 (1 + O(t))$ with $\kappa_0 = (\varphi/\sqrt{5})^{1/2}/\varphi$ ($m \equiv \pm 1$), $(\varphi/\sqrt{5})^{1/2}$ ($m \equiv \pm 2$), $1$ ($5 \mid m, h \equiv \pm 2$). For $5 \mid m, h \equiv \pm 1$, $\psi_0(\zeta e^{-t}) = -\frac{1}{2} f_0(\zeta) + O(t) = -(\psi_0)_{[m]}(\zeta) + O(t)$ (`v236` Theorem 248).
   - For even $m$, $\gcd(h, m) = 1$, $\zeta = e(h/m)$:
     $$\psi_0(\zeta e^{-t}) = \sum_{n=0}^{m/2 - 1} \zeta^{(n+1)(n+2)/2} (-\zeta; \zeta)_n + O(t) = \psi_0(\zeta) + O(t).$$

---

## 1. Characteristic-5 transfer-matrix expansion

**Lemma P325 (proved, given Lemmas P309–P310 and Corollary 99 of v234).**

(a) *(Ordered-sum vanishing in $\mathbb{F}_5$.)* For any integers $k \ge 1$ and $a_1, \dots, a_k \ge 0$ with $k + a_1 + \dots + a_k \le 4$,
$$\sum_{4 \ge j_1 > j_2 > \dots > j_k \ge 0} j_1^{a_1} j_2^{a_2} \cdots j_k^{a_k} \equiv 0 \pmod 5$$
(with the convention $0^0 = 1$).

(b) *(Base case $a = 1$.)* Let $r \ge 1$ be odd with $5 \nmid r$, let $R_r = \mathbb{F}_5[z]/(\Phi_r(z))$, and let $q := z(1 + \pi) \in R_r[\pi]$. Then in $M_2(R_r[\pi])$:
$$N_{5r}(1; q) = 3 I + \pi^2 D_r + O(\pi^3), \qquad N'_{5r}(1; q) = \pi K_r + O(\pi^2),$$
where $D_r := \left(\frac{r}{5}\right) \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$ and $K_r := \begin{pmatrix} 0 & r\, T_r(1; z) \\ -r\, S_{r-1}(1; z) & 0 \end{pmatrix}$.

(c) *(All powers $5^a r$, $a \ge 1$.)* With the same notation and $d_a := 2 \cdot 5^{a-1}$, for every integer $a \ge 1$ in $M_2(R_r[\pi])$:
$$N_{5^a r}(1; q) = 3 I + \pi^{d_a} D_r + O(\pi^{d_a + 1}), \qquad N'_{5^a r}(1; q) = \pi^{d_a - 1} K_r + O(\pi^{d_a}).$$

*Proof.* Throughout, note the exact block-product identity in $M_2(\mathbb{Z}[x, q])$: since $M_{jL + k}(x; q) = M_k(x q^{jL}; q)$,
$$N_{s L}(x; q) = \prod_{j=s-1}^{0} N_L(x q^{jL}; q) \qquad (L, s \ge 1),$$
with the product ordered left-to-right from $j = s - 1$ down to $j = 0$.

**(a)** For $n \in \mathbb{Z}_{\ge 0}$, define $F_0(n) := 1$ and recursively $F_m(n) := \sum_{j=0}^{n-1} j^{a_{k+1-m}} F_{m-1}(j)$ ($1 \le m \le k$), so $F_k(n) = \sum_{n > j_1 > \dots > j_k \ge 0} j_1^{a_1} \cdots j_k^{a_k}$. Let $D_m := m + \sum_{i=k+1-m}^k a_i$ ($D_0 = 0$, $D_k = k + \sum a_i \le 4$). By induction on $m$: $F_0(n) = \binom{n}{0}$; if $F_{m-1}(j)$ is a $\mathbb{Z}$-linear combination of $\binom{j}{s}$ ($0 \le s \le D_{m-1}$), then $j^{a_{k+1-m}} F_{m-1}(j)$ is an integer-valued polynomial of degree $\le D_m - 1$, hence a $\mathbb{Z}$-linear combination of $\binom{j}{s}$ ($0 \le s \le D_m - 1$) by Newton's forward-difference basis. Summing $j = 0, \dots, n - 1$ via $\sum_{j=0}^{n-1} \binom{j}{s} = \binom{n}{s+1}$ writes $F_m(n) = \sum_{t=1}^{D_m} c_t \binom{n}{t}$ with $c_t \in \mathbb{Z}$. Setting $m = k$ and $n = 5$, every binomial coefficient $\binom{5}{t}$ with $1 \le t \le D_k \le 4$ is divisible by $5$, so $5 \mid F_k(5)$.

**(b)** *Setup at $r$.* Since $\mathbb{Z}[\zeta_r] \cong \mathbb{Z}[z]/(\Phi_r(z))$ is an integral domain, the identities of Lemmas P309(d) and P310 of `v234` hold in $\mathbb{Z}[z]/(\Phi_r(z))$ and hence modulo $5$ in $R_r$: for $A := N_r(1; z) \in M_2(R_r)$, we have $\operatorname{tr} A = 1$, $\det A = -1$, $S_r(1; z) = 1$ ($r \equiv \pm 1 \pmod 5$) or $0$ ($r \equiv \pm 2 \pmod 5$), $T_{r-1}(1; z) = 1 - S_r(1; z)$ (so $S_r T_{r-1} = 0$), and $b := T_r(1; z) = \pm z^k \in R_r^\times$. From $\det A = -S_{r-1}(1; z) T_r(1; z) = -1$ we obtain $bc = 1$ where $c := S_{r-1}(1; z) \in R_r^\times$. (This also holds at $r = 1$, where $z = 1$, $S_1 = 1$, $T_1 = 1$, $S_0 = 1$, $T_0 = 0$.) Put $U := A - 3I = \begin{pmatrix} a & b \\ c & -a \end{pmatrix} \in M_2(R_r)$, where $a = S_r(1; z) - 3 \in \mathbb{F}_5$ equals $3$ if $r \equiv \pm 1 \pmod 5$ and $2$ if $r \equiv \pm 2 \pmod 5$; in both cases $a = 3 r^2 = 3\left(\frac{r}{5}\right)$ in $\mathbb{F}_5$ and $a^2 = -1$. Hence $\operatorname{tr} U = 0$ and $\det U = -a^2 - bc = 1 - 1 = 0$, so $U^2 = 0$ by Cayley–Hamilton.

*Proof of $N_{5r}(1; q) = 3I + \pi^2 D_r + O(\pi^3)$.* In $\mathbb{F}_5[\pi]$, $\Phi_5(1 + \pi) = \sum_{j=0}^4 (1 + \pi)^j = \pi^4$. Because $5 \nmid r$, the ring $R_r[\pi]/(\pi^4) \cong \mathbb{Z}[\zeta_{5r}]/(5)$ has $q = z(1 + \pi)$ as a primitive $5r$-th root of unity. By Lemma P310 and Corollary 99(c) of `v234`, in $\mathbb{Z}[\zeta_{5r}]$ the matrix $N_{5r}(1; \zeta)$ is diagonal:
$$N_{5r}(1; \zeta) = \operatorname{diag}\bigl(-(\varepsilon^2 + \varepsilon^3),\; 1 + \varepsilon^2 + \varepsilon^3\bigr), \qquad \varepsilon := \zeta^r.$$
In $R_r[\pi]/(\pi^4)$ we have $\varepsilon = z^r(1 + \pi)^r = (1 + \pi)^r = 1 + t$ with $t = r\pi + O(\pi^2)$. In $\mathbb{F}_5[t]$,
$$-(1 + t)^2 - (1 + t)^3 = -2 - 5t - 4t^2 - t^3 \equiv 3 + t^2 - t^3 \pmod 5,$$
so $S_{5r}(1; q) \equiv 3 + r^2 \pi^2 \pmod{\pi^3}$, $T_{5r-1}(1; q) = 1 - S_{5r}(1; q) \equiv 3 - r^2 \pi^2 \pmod{\pi^3}$, and $T_{5r}(1; q) \equiv S_{5r-1}(1; q) \equiv 0 \pmod{\pi^4}$. Since $\pi^3 \mid \pi^4$, this lifts directly to $R_r[\pi]$: $N_{5r}(1; q) = 3I + \pi^2 D_r + O(\pi^3)$ (as $r^2 \equiv \left(\frac{r}{5}\right) \pmod 5$).

*Proof of $N'_{5r}(1; q) = \pi K_r + O(\pi^2)$.* Work in $M_2\bigl(R_r[\pi, \varepsilon]/(\pi^2, \varepsilon^2)\bigr)$. Since $q^r = (1 + \pi)^r \equiv 1 + r\pi \pmod{\pi^2}$, the block-product identity gives $N_{5r}(1 + \varepsilon; q) = \prod_{j=4}^0 N_r\bigl(1 + \Delta_j;\; z(1 + \pi)\bigr)$ with $\Delta_j \equiv \varepsilon + jr\pi + jr\varepsilon\pi \pmod{(\pi^2, \varepsilon^2)}$ and $\Delta_j^2 \equiv 2jr\varepsilon\pi \pmod{(\pi^2, \varepsilon^2)}$. Expanding the polynomial $N_r(1 + \Delta; z(1 + \pi))$ around $(\Delta, \pi) = (0, 0)$ gives
$$N_r\bigl(1 + \Delta_j;\; z(1 + \pi)\bigr) \equiv A + \varepsilon B + \pi(jr B + C) + \varepsilon\pi(jr E + D) \pmod{(\pi^2, \varepsilon^2)},$$
where $B := N'_r(1; z)$, $C := [\pi^1] N_r(1; z(1 + \pi))$, and $E, D \in M_2(R_r)$ are independent of $j$.

From Lemma P309(d) of `v234`, $\operatorname{tr} N_r(x; z) = 1$ and $\det N_r(x; z) = -x^r$ identically in $x$. Differentiating at $x = 1$ gives $\operatorname{tr} B = 0$ and $-r = \operatorname{tr}(\operatorname{adj}(A) B) = \operatorname{tr}((I - A) B) = \operatorname{tr}((-2I - U) B) = -\operatorname{tr}(UB)$, so $t_B := \operatorname{tr}(UB) = r$. Set $t_C := \operatorname{tr}(UC)$. By the polarized $2 \times 2$ Cayley–Hamilton identity with $\operatorname{tr} U = 0, U^2 = 0$, for every $X \in M_2(R_r)$ we have $UX + XU = (\operatorname{tr} X) U + \operatorname{tr}(UX) I$ and $UXU = \operatorname{tr}(UX) U$; in particular $UB + BU = t_B I$, $UBU = t_B U$, and $UCU = t_C U$.

Since $A = 3I + U$ and $U^2 = 0$, we have $A^k = 3^k I + k 3^{k-1} U$, so for any $M \in M_2(R_r)$,
$$A^{4-j} M A^j = M + 2(4-j) UM + 2j MU + 4j(4-j) UMU \in \mathbb{F}_5[j] \cdot M_2(R_r)$$
has degree at most $2$ in $j$. Because $\sum_{j=0}^4 j^s \equiv 0 \pmod 5$ for $0 \le s \le 3$, both $\sum_{j=0}^4 A^{4-j} M A^j = 0$ and $\sum_{j=0}^4 j A^{4-j} M A^j = 0$. Consequently:
- $[\varepsilon^1 \pi^0] N_{5r}(1 + \varepsilon; q) = \sum_{j=0}^4 A^{4-j} B A^j = 0$, so $N'_{5r}(1; q) = O(\pi)$;
- the linear terms $\varepsilon\pi(jr E + D)$ contribute $0$ to $[\varepsilon^1 \pi^1] N_{5r}(1 + \varepsilon; q)$.

Thus $K_{\mathrm{obs}} := [\varepsilon^1 \pi^1] N_{5r}(1 + \varepsilon; q)$ equals $K_C + K_B$, where
$$K_C := \sum_{4 \ge j_1 > j_2 \ge 0} \bigl(A^{4-j_1} B A^{j_1-j_2-1} C A^{j_2} + A^{4-j_1} C A^{j_1-j_2-1} B A^{j_2}\bigr), \quad K_B := r \sum_{4 \ge j_1 > j_2 \ge 0} (j_1 + j_2) A^{4-j_1} B A^{j_1-j_2-1} B A^{j_2}.$$
Expand $A = 3I + U$ in the $3$ slots other than $j_1, j_2$, and group by the number $k \in \{0, 1, 2, 3\}$ of $U$'s chosen:
- *Evaluation of $K_C$:* Because $K_C$ has no factor of $j_1, j_2$, every word of length $m = 2 + k$ in $\{B, C, U\}$ receives the binomial count $\binom{5}{2+k} \equiv 0 \pmod 5$ for $k = 0, 1, 2$. Only $k = 3$ ($m = 5$) survives. Since $U^2 = 0$, no two $U$'s can be adjacent, leaving only $U B U C U + U C U B U = 2 t_B t_C U$.
- *Evaluation of $K_B$:* Every word with $k$ copies of $U$ and two $B$'s at positions $p < q$ among $4 \ge i_1 > \dots > i_{k+2} \ge 0$ carries $r \cdot 3^{3-k} \sum (i_p + i_q)$. For $k = 0, 1$ we have $(k+2) + 1 \le 4$, so these vanish mod $5$ by part (a).
  - For $k = 3$ ($m = 5$, $(i_1, \dots, i_5) = (4, 3, 2, 1, 0)$): only $U B U B U$ has no adjacent $U$'s; its $B$'s sit at $i_2 = 3, i_4 = 1$, with $3 + 1 = 4 \equiv -1 \pmod 5$, giving $-r U B U B U = -r t_B^2 U$.
  - For $k = 2$ ($m = 4$, scalar $3^{3-2} = 3$): summing each coordinate over the five 4-subsets of $\{4, 3, 2, 1, 0\}$ gives $\sum i_p \equiv 4, 3, 2, 1 \equiv -p \pmod 5$ for $p = 1, 2, 3, 4$, so the weight is $3r \cdot (-(p + q)) \equiv 2r(p + q) \pmod 5$. The three words with non-adjacent $U$'s are: $UBUB$ ($(p, q) = (2, 4)$, $p + q \equiv 1$, term $2r t_B (UB)$), $BUBU$ ($(p, q) = (1, 3)$, $p + q \equiv -1$, term $-2r t_B (BU)$), and $UBBU$ ($(p, q) = (2, 3)$, $p + q \equiv 0$, term $0$). Using $BU = t_B I - UB$ gives $2r t_B (UB) - 2r t_B (t_B I - UB) \equiv -r t_B (UB) + 3 r t_B^2 I \pmod 5$.

Adding the pieces yields the coordinate-free identity
$$K_{\mathrm{obs}} = -r t_B (UB) + (-r t_B^2 + 2 t_B t_C) U + 3 r t_B^2 I = U\bigl(-r t_B B + (-r t_B^2 + 2 t_B t_C) I\bigr) + 3 r^3 I.$$
Next, differentiate the identities $S_{5r}(x; \zeta) + T_{5r-1}(x; \zeta) = 1$ and $S_{5r}(x; \zeta) T_{5r-1}(x; \zeta) - S_{5r-1}(x; \zeta) T_{5r}(x; \zeta) = -x^{5r}$ (`v234` Lemma P309(d)) at $x = 1$ in $\mathbb{Z}[\zeta_{5r}]$, where $S_{5r-1}(1; \zeta) = T_{5r}(1; \zeta) = 0$:
$$S'_{5r}(1; \zeta) + T'_{5r-1}(1; \zeta) = 0, \qquad \bigl(T_{5r-1}(1; \zeta) - S_{5r}(1; \zeta)\bigr) S'_{5r}(1; \zeta) = -5r.$$
Reducing modulo $5$ into $R_r[\pi]/(\pi^4)$ — where we already proved $T_{5r-1}(1; q) - S_{5r}(1; q) \equiv -2 r^2 \pi^2 \pmod{\pi^3}$ and $S'_{5r}(1; q) \equiv \pi (K_{\mathrm{obs}})_{1, 1} \pmod{\pi^2}$ — gives
$$-2 r^2 (K_{\mathrm{obs}})_{1, 1} \pi^3 \equiv 0 \pmod{\pi^4}.$$
Since $-2 r^2 \in \mathbb{F}_5^\times$, we obtain $(K_{\mathrm{obs}})_{1, 1} = 0$, and hence $(K_{\mathrm{obs}})_{2, 2} = -(K_{\mathrm{obs}})_{1, 1} = 0$.

Finally, since $bc = 1$ and $a^2 = -1$, row $1$ of $U = \begin{pmatrix} a & b \\ c & -a \end{pmatrix}$ equals $ab$ times row $2$ of $U$: $(a, b) = ab(c, -a)$. Hence row $1$ of $K_{\mathrm{obs}} - 3 r^3 I = U(\cdots)$ equals $ab$ times its row $2$. Reading both columns with $(K_{\mathrm{obs}})_{1, 1} = (K_{\mathrm{obs}})_{2, 2} = 0$, $a = 3 r^2$, $a^{-1} = -a = -3 r^2$, and $r^5 \equiv r \pmod 5$:
$$(K_{\mathrm{obs}})_{2, 1} = \frac{-3 r^3}{ab} = -3 r^3 a^{-1} c = 9 r^5 c \equiv -r c = -r S_{r-1}(1; z),$$
$$(K_{\mathrm{obs}})_{1, 2} = ab(-3 r^3) = -9 r^5 b \equiv r b = r T_r(1; z).$$
Thus $K_{\mathrm{obs}} = K_r$, proving (b).

**(c)** We induct on $a \ge 1$; the base case $a = 1$ is (b). Let $a \ge 2$, $m' := 5^{a-1} r$, $m = 5m' = 5^a r$, $d := d_{a-1} = 2 \cdot 5^{a-2} \ge 2$ (so $5d = d_a$), and $u := \pi^{5^{a-1}} = \pi^{\frac{5}{2} d}$ (note $d$ is even, so $\frac{5}{2} d = 5^{a-1} \in \mathbb{Z}$). By the induction hypothesis in $M_2(R_r[\pi])$,
$$N_{m'}(1; q) = 3 I + \delta, \qquad N'_{m'}(1; q) = B_0, \qquad \delta = \pi^d D_r + O(\pi^{d+1}), \quad B_0 = \pi^{d-1} K_r + O(\pi^d).$$
Since $z^r = 1$ in $R_r$ and we work in characteristic $5$, $q^{m'} = (1 + \pi)^{5^{a-1} r} = (1 + u)^r$. By the block-product identity in $M_2(R_r[\pi, \varepsilon]/(\varepsilon^2))$,
$$N_{5m'}(1 + \varepsilon; q) = \prod_{j=4}^{0} N_{m'}\bigl((1 + \varepsilon)(1 + u)^{jr};\; q\bigr).$$
Because $N_{m'}(x; q) \in M_2(\mathbb{Z}[x, q])$ is a polynomial in $x$, setting $x = 1 + \Delta$ and reducing modulo $5$ yields $N_{m'}(1 + \Delta; q) = \sum_{n \ge 0} C_n \Delta^n$ with $C_n \in M_2(R_r[\pi])$, $C_0 = 3I + \delta$, and $C_1 = B_0$. Work modulo $(\varepsilon^2, u^3)$; note that $v_\pi(u^3) = \frac{15}{2} d = 5d + \frac{5}{2} d \ge 5d + 5 > 5d$. With $\alpha_j := (1 + u)^{jr} - 1 \equiv jr u + \binom{jr}{2} u^2 \pmod{u^3}$ (valid in $\mathbb{F}_5$, as $2 < 5$) and $\Delta_j = \alpha_j + \varepsilon(1 + \alpha_j)$, we have $\Delta_j^n \equiv 0 \pmod{(\varepsilon^2, u^3)}$ for all $n \ge 4$, and therefore
$$N_{m'}\bigl(1 + \Delta_j;\; q\bigr) \equiv 3I + \underbrace{\delta + \varepsilon B_0}_{W} + \underbrace{u(j M_1 + j \varepsilon N_1) + u^2\bigl(P_2(j) + \varepsilon Q_2(j)\bigr)}_{Y_j} \pmod{(\varepsilon^2, u^3)},$$
where $M_1 = r B_0$ has $v_\pi(u M_1) \ge \frac{5}{2} d + (d - 1) = \frac{7}{2} d - 1$; $N_1 = r(B_0 + 2 C_2)$ has $v_\pi(u N_1) \ge \frac{5}{2} d$; and $P_2(j) = \binom{jr}{2} B_0 + (jr)^2 C_2$, $Q_2(j) = \binom{jr}{2} B_0 + \bigl(2\binom{jr}{2} + 2(jr)^2\bigr) C_2 + 3(jr)^2 C_3$ are polynomials in $j$ of degree $\le 2$ with zero constant term and $v_\pi(u^2 P_2), v_\pi(u^2 Q_2) \ge 5d$.

Set $P_u := \prod_{j=4}^0 (3I + W + Y_j)$ and $P_0 := (3I + W)^5$ in $M_2(R_r[\pi, \varepsilon]/(\varepsilon^2))$. Expand the difference $P_u - P_0$ by choosing $k \in \{1, \dots, 5\}$ slots $4 \ge j_1 > \dots > j_k \ge 0$ (putting $3I$ in the remaining $5 - k$ slots) and assigning to each chosen slot one of the six elementary monomials:
1. $\delta$ ($\varepsilon$-deg $0$, $j$-deg $0$, $v_\pi \ge d$),
2. $\varepsilon B_0$ ($\varepsilon$-deg $1$, $j$-deg $0$, $v_\pi \ge d - 1$),
3. $u j M_1$ ($\varepsilon$-deg $0$, $j$-deg $1$, $v_\pi \ge \frac{7}{2} d - 1$),
4. $u j \varepsilon N_1$ ($\varepsilon$-deg $1$, $j$-deg $1$, $v_\pi \ge \frac{5}{2} d$),
5. $u^2 j^a P_{2, a}$ ($a \in \{1, 2\}$, $\varepsilon$-deg $0$, $j$-deg $a$, $v_\pi \ge 5d$),
6. $u^2 j^a \varepsilon Q_{2, a}$ ($a \in \{1, 2\}$, $\varepsilon$-deg $1$, $j$-deg $a$, $v_\pi \ge 5d$).

Let $n_1, \dots, n_6$ be the counts of slots of types 1–6 (so $k = \sum_{i=1}^6 n_i$, $n_2 + n_4 + n_6 \le 1$ modulo $\varepsilon^2$, and $n_3 + n_4 + n_5 + n_6 \ge 1$ in $P_u - P_0$). By part (a), every term with $k + \sum_{i=1}^k a_i \le 4$ sums to $0$ in $\mathbb{F}_5$, so every surviving term satisfies $k + \sum a_i \ge 5$. Its $\pi$-valuation $V$ satisfies:
- *Case 1 ($n_5 + n_6 \ge 1$):* If $n_2 + n_4 + n_6 = 1$ (coefficient of $\varepsilon^1$), then $V \ge 5d > 5d - 1$. If $n_2 = n_4 = n_6 = 0$ (coefficient of $\varepsilon^0$), then $k = 1$ would give $k + a \le 3 \le 4$ (vanishing by (a)), so $k \ge 2$ and there is at least one additional factor of valuation $\ge d$, giving $V \ge 5d + d = 6d > 5d$.
- *Case 2 ($n_5 = n_6 = 0$, so $n_3 + n_4 \ge 1$):* Here $k + \sum a_i = n_1 + n_2 + 2 n_3 + 2 n_4 \ge 5$, so
  $$V \ge d(n_1 + n_2 + 2 n_3 + 2 n_4) - n_2 + \left(\frac{3}{2} d - 1\right) n_3 + \frac{1}{2} d\, n_4 \ge 5d - n_2 + \left(\frac{3}{2} d - 1\right) n_3 + \frac{1}{2} d\, n_4.$$
  Since $d \ge 2$, we have $\frac{3}{2} d - 1 \ge 2$ and $\frac{1}{2} d \ge 1$:
  - for $[\varepsilon^0]$ ($n_2 = n_4 = 0, n_3 \ge 1$): $V \ge 5d + 2 > 5d$;
  - for $[\varepsilon^1]$ ($n_2 + n_4 = 1$): if $n_4 = 1, n_2 = 0$ then $V \ge 5d + 1 > 5d - 1$; if $n_2 = 1, n_4 = 0$ then $n_3 \ge 1$ and $V \ge 5d - 1 + 2 = 5d + 1 > 5d - 1$.

Hence $[\varepsilon^0](P_u - P_0) = O(\pi^{5d+1})$ and $[\varepsilon^1](P_u - P_0) = O(\pi^{5d})$. Finally, since $3I$ is scalar and we are in characteristic $5$,
$$P_0 = (3I + \delta + \varepsilon B_0)^5 \equiv 3^5 I + (\delta + \varepsilon B_0)^5 \equiv 3I + \delta^5 + \varepsilon \sum_{j=0}^{4} \delta^{4-j} B_0 \delta^j \pmod{\varepsilon^2}.$$
Using $D_r^2 = I$ and $D_r K_r = -K_r D_r$ (as $D_r$ is traceless diagonal and $K_r$ is strictly off-diagonal):
$$\delta^5 = \pi^{5d} D_r^5 + O(\pi^{5d+1}) = \pi^{5d} D_r + O(\pi^{5d+1}),$$
$$\sum_{j=0}^{4} \delta^{4-j} B_0 \delta^j = \pi^{5d-1} \sum_{j=0}^{4} (-1)^j D_r^4 K_r + O(\pi^{5d}) = \pi^{5d-1} (1 - 1 + 1 - 1 + 1) K_r + O(\pi^{5d}) = \pi^{5d-1} K_r + O(\pi^{5d}).$$
This completes the induction. $\blacksquare$

---

## 2. Unconditional non-vanishing of $S'_{m-1}(1; \zeta)$ and radial growth of $F(\zeta; \zeta e^{-t})$

**Theorem 258 (proved, given Lemma P325, Lemma P316, and Theorem 249 of v237).** Let $m = 5^a r$ with $a \ge 1$, $r \ge 1$ odd, $5 \nmid r$, and let $\zeta = e(h/m)$ be any primitive $m$-th root of unity ($\gcd(h, m) = 1$).

(a) For every prime ideal $\mathfrak{p}$ of $\mathbb{Z}[\zeta_m]$ lying above $5$,
$$v_{\mathfrak{p}}\bigl(S'_{m-1}(1; \zeta)\bigr) = v_{\mathfrak{p}}\bigl(T'_m(1; \zeta)\bigr) = 2 \cdot 5^{a-1} - 1.$$
In particular, $S'_{m-1}(1; \zeta) \neq 0$ and $T'_m(1; \zeta) \neq 0$, and both roots $x = 1$ and $x = \zeta^{-1}$ of $T_m(x; \zeta)$ are simple roots.

(b) For every odd $5 \mid m$ and every $\gcd(h, m) = 1$ with $h \equiv \pm 1 \pmod 5$, $F(\zeta; \zeta e^{-t})$ is unbounded as $t \to 0^+$ and satisfies unconditionally
$$|F(\zeta; \zeta e^{-t})| = \left(\frac{\pi t}{5m}\right)^{1/2} \varphi^{1/m} |S'_{m-1}(1; \zeta)|\, e^{\pi^2/(60 m^2 t)} + O\bigl(t\, e^{\pi^2/(60 m^2 t)}\bigr), \qquad S'_{m-1}(1; \zeta) \neq 0.$$

*Proof.* (a) Since $\gcd(5^a, r) = 1$, we can write $\zeta = z \cdot (1 + \pi)$ in $\mathbb{Z}[\zeta_m]$ where $z$ is a primitive $r$-th root of unity and $1 + \pi$ is a primitive $5^a$-th root of unity. Over $\mathbb{F}_5$, $\Phi_{5^a}(1 + \pi) = \Phi_5((1 + \pi)^{5^{a-1}}) = \Phi_5(1 + \pi^{5^{a-1}}) = \pi^{4 \cdot 5^{a-1}}$, while $\Phi_r(z) \bmod 5$ is separable because $5 \nmid r$. Writing $\Phi_r(z) \equiv \prod_{i=1}^g P_i(z) \pmod 5$ into distinct monic irreducibles in $\mathbb{F}_5[z]$, we have
$$\mathbb{Z}[\zeta_m]/(5) \cong R_r[\pi]/(\pi^{4 \cdot 5^{a-1}}) \cong \prod_{i=1}^g \bigl(\mathbb{F}_5[z]/(P_i(z))\bigr)[\pi]/(\pi^{4 \cdot 5^{a-1}}),$$
where the factors correspond bijectively to the prime ideals $\mathfrak{p} \mid 5$ of $\mathbb{Z}[\zeta_m]$, each with ramification index $e(\mathfrak{p} \mid 5) = 4 \cdot 5^{a-1}$ and uniformizer $\pi$.

By Lemma P325(c), the images of $S'_{m-1}(1; \zeta)$ and $T'_m(1; \zeta)$ in $R_r[\pi]/(\pi^{4 \cdot 5^{a-1}})$ satisfy
$$S'_{m-1}(1; \zeta) \equiv -r S_{r-1}(1; z)\, \pi^{2 \cdot 5^{a-1} - 1} \pmod{\pi^{2 \cdot 5^{a-1}}}, \qquad T'_m(1; \zeta) \equiv r T_r(1; z)\, \pi^{2 \cdot 5^{a-1} - 1} \pmod{\pi^{2 \cdot 5^{a-1}}}.$$
Because $2 \cdot 5^{a-1} - 1 < 4 \cdot 5^{a-1}$ and both $-r S_{r-1}(1; z)$ and $r T_r(1; z)$ are units in $R_r$ (since $5 \nmid r$ and $S_{r-1}(1; z) T_r(1; z) = 1$), their images modulo every $P_i(z)$ are nonzero. Therefore $v_{\mathfrak{p}}(S'_{m-1}(1; \zeta)) = v_{\mathfrak{p}}(T'_m(1; \zeta)) = 2 \cdot 5^{a-1} - 1 < \infty$ at every $\mathfrak{p} \mid 5$, forcing $S'_{m-1}(1; \zeta) \neq 0$ and $T'_m(1; \zeta) \neq 0$. By Lemma P309(a) of `v234`, $T_m(x; \zeta) = x S_{m-1}(x\zeta; \zeta)$ and $S_{m-1}(1; \zeta) = 0$ (Corollary 99(c) of `v234`), so $T'_m(\zeta^{-1}; \zeta) = S'_{m-1}(1; \zeta) \neq 0$; hence both $x = 1$ and $x = \zeta^{-1}$ are simple roots of $T_m(x; \zeta)$.

(b) Immediate from (a) and Theorem 249 of `v237`. $\blacksquare$

---

## 3. Complete radial asymptotic of $\psi_0(q) = q F(q; q)$ at every root of unity

**Theorem 259 (proved, given Lemmas P300–P302 and Theorems 241–242 of v231, Theorem 245 and Corollary 99 of v234, and Theorem 248 of v236).** Let $m \ge 1$, $\gcd(h, m) = 1$, $\zeta = e(h/m)$, $q = \zeta e^{-t}$ ($t > 0$).

(a) *(Odd order $m$.)* With $w = 1/\varphi$, $y = \varphi^{-1/m}$, $\beta = \sqrt{5} w$, $A(h/m; z)$ and $\mathfrak{g}(y)$ as in Theorem 241 of `v231`, and $V_1 = y \zeta A(h/m; \zeta)$ as in Lemma P308(c) of `v234`:
$$\psi_0(\zeta e^{-t}) = \left(\frac{2\pi}{m^2 t \beta}\right)^{1/2} e^{\pi^2/(60 m^2 t)} \bigl(\mathfrak{g}(y) V_1 + O(t)\bigr) + O(1) \qquad (t \to 0^+).$$
Furthermore, without using the modular transformation law of $\psi_0, \psi_1$, the amplitude modulus $|\mathfrak{g}(y) V_1|$ and leading radial size of $\psi_0$ are given in all four classes modulo $5$ by:

| class of $(m, h)$ | $\|\mathfrak{g}(y) V_1\| / (m/2)^{1/2}$ | radial behavior of $\psi_0(\zeta e^{-t})$ as $t \to 0^+$ |
|---|---|---|
| $m \equiv \pm 1 \pmod 5$ | $1/\varphi = 0.61803\ldots$ | $|\psi_0| = (\pi/(mt))^{1/2} e^{\pi^2/(60 m^2 t)} \cdot ((\varphi/\sqrt{5})^{1/2}/\varphi)(1 + O(t))$ |
| $m \equiv \pm 2 \pmod 5$ | $1$ | $|\psi_0| = (\pi/(mt))^{1/2} e^{\pi^2/(60 m^2 t)} \cdot (\varphi/\sqrt{5})^{1/2}(1 + O(t))$ |
| $5 \mid m,\; h \equiv \pm 2 \pmod 5$ | $(\sqrt{5}/\varphi)^{1/2} = 1.17557\ldots$ | $|\psi_0| = (\pi/(mt))^{1/2} e^{\pi^2/(60 m^2 t)} \cdot 1 \cdot (1 + O(t))$ |
| $5 \mid m,\; h \equiv \pm 1 \pmod 5$ | $0$ | $\psi_0(\zeta e^{-t}) = -\frac{1}{2} f_0(\zeta) + O(t) = -(\psi_0)_{[m]}(\zeta) + O(t)$ |

(The fourth row uses Theorem 248(a) of `v236` for the exact radial limit.)

(b) *(Even order $m$.)* There exist $t_0 > 0$ and $C > 0$ depending only on $m$ such that for $0 < t \le t_0$,
$$\left|\psi_0(\zeta e^{-t}) - \sum_{n=0}^{m/2 - 1} \zeta^{(n+1)(n+2)/2} (-\zeta; \zeta)_n\right| \le C t,$$
so $\lim_{t \to 0^+} \psi_0(\zeta e^{-t}) = \psi_0(\zeta)$ with error $O(t)$.

*Proof.* (a) Write $\psi_0(q) = q F(q; q) = q \sum_{n=0}^{m-1} q^n q^{n(n+1)/2} (-q; q)_n + q \sum_{r=0}^{m-1} \sum_{j \ge 1} e^{-(jm+r)t} f_r(j)$, where $f_r(x)$ is the analytic block function of Lemma P300 of `v231` at $z = \zeta$ (so $\alpha = 0$, $T = m^2 t$, $X = Tx$, $Y = e^{-X/m}$). Define
$$h_r(x) := e^{-(mx + r)t} f_r(x) = Y e^{-rt} f_r(x), \qquad h(x) := \sum_{r=0}^{m-1} h_r(x).$$
On $\{\operatorname{Re} x \ge 0,\; |\operatorname{Im} x| \le 2\pi/(3T)\}$, $e^{-(mx+r)t}$ is analytic with modulus $e^{-(m \operatorname{Re} x + r)t} \le 1$, so $|h(x)| \le \sum_{r=0}^{m-1} |f_r(x)| \le C e^{\Phi(X)/T}$. Moreover, since $e^{-rt} = 1 + O(t)$ uniformly for $0 \le r < m$ and $|Y| \le 1$, Lemma P300(b) of `v231` yields
$$h_r(x) = e^{V_0(X)/T} \bigl(Y \mathfrak{a}_r(X) + \tilde{\varepsilon}_r(X, t)\bigr), \qquad |\tilde{\varepsilon}_r(X, t)| \le C' t.$$
Applying Lemma P301 of `v231` with $\eta_0 = 0$ (as $\alpha = 0 \implies y^* = 0$) and $\eta_+ = \eta_- = y_0 / T$ ($y_0 = 1/10$), every contour estimate and the application of Lemma P188 of `v189` in the proof of Theorem 241 of `v231` (§4) carry over verbatim to $h(x)$ with $\sum_{r=0}^{m-1} Y \mathfrak{a}_r(X^*) = y \mathfrak{g}(y) A(h/m; \zeta)$, giving
$$F(q; q) = \left(\frac{2\pi}{m^2 t \beta}\right)^{1/2} e^{\pi^2/(60 m^2 t)} \bigl(y \mathfrak{g}(y) A(h/m; \zeta) + O(t)\bigr) + O(1).$$
Multiplying by $q = \zeta e^{-t} = \zeta(1 + O(t))$ yields the asymptotic formula with $V_1 = y \zeta A(h/m; \zeta)$.

Now evaluate $|\mathfrak{g}(y) V_1|$ in the four classes modulo $5$ using `v234`:
- For $5 \nmid m$: by Corollary 99(b), (d) of `v234`, $|\mathfrak{g}(y) V_0| = (m/2)^{1/2} \cdot (1 \text{ or } 1/\varphi)$ and $|V_1/V_0| = 1/\varphi$ ($m \equiv \pm 1$) or $\varphi$ ($m \equiv \pm 2$), giving $|\mathfrak{g}(y) V_1|/(m/2)^{1/2} = 1/\varphi$ ($m \equiv \pm 1$) and $1$ ($m \equiv \pm 2$).
- For $5 \mid m, h \equiv \pm 1 \pmod 5$: $V_1 = 0$ by Corollary 99(c) of `v234`, and Theorem 248(a) of `v236` gives $\psi_0(\zeta e^{-t}) = -\frac{1}{2} f_0(\zeta) + O(t) = -(\psi_0)_{[m]}(\zeta) + O(t)$.
- For $5 \mid m, h \equiv \pm 2 \pmod 5$: apply Theorem 245(d) of `v234` at $z = \zeta$ ($x = \zeta^{-1}$) with $w = 1/\varphi$, $y = \varphi^{-1/m}$:
  $$W_1 \cdot \widetilde{W}_0(\zeta^{-1}, z = \zeta) = \frac{m(w + S_m(\zeta^{-1}; \zeta))}{(1 + w) \zeta y (1 + y)},$$
  where $W_j = A(h/m; \zeta^j)$. Because $y$ is real, $\widetilde{W}_0(\zeta^{-1}, z = \zeta) = \sum_{r=0}^{m-1} \overline{c_r(1)} \zeta^r = \overline{W_{-1}}$. By Lemma P308(b) of `v234` at $z = 1, j = -1$, $W_{-1} = y W_0 + y^2 \zeta W_1 = y^2 \zeta W_1$ (since $W_0 = A(h/m; 1) = 0$ by Corollary 99(c) of `v234`), so $\widetilde{W}_0(\zeta^{-1}, z = \zeta) = y^2 \zeta^{-1} \overline{W_1}$. Meanwhile, by Lemma P310 and Corollary 99(c) of `v234`, $N(1; \zeta) = \operatorname{diag}(-1/\varphi, \varphi)$, and the shift $M_k(\zeta^{-1}) = M_{k-1}(1)$ (as in `v237` Lemma P316(a)) yields
  $$N(\zeta^{-1}; \zeta) = M_m(1)^{-1} \operatorname{diag}(-1/\varphi, \varphi) M_m(1) = \begin{pmatrix} 0 & 1 \\ \zeta & -\zeta \end{pmatrix} \begin{pmatrix} -1/\varphi & 0 \\ 0 & \varphi \end{pmatrix} \begin{pmatrix} 1 & \zeta^{-1} \\ 1 & 0 \end{pmatrix} = \begin{pmatrix} \varphi & 0 \\ -\zeta\sqrt{5} & -1/\varphi \end{pmatrix},$$
  so $S_m(\zeta^{-1}; \zeta) = \varphi$. Canceling $\zeta^{-1}$ from both sides and using $1/(1 + w) = w$, $w(w + \varphi) = \sqrt{5} w$:
  $$|V_1|^2 = y^2 |W_1|^2 = \frac{m \sqrt{5} w}{y(1 + y)}.$$
  Multiplying by $|\mathfrak{g}(y)|^2 = y(1 + y)/2$ (Corollary 99(b) of `v234`) gives $|\mathfrak{g}(y) V_1| = (m/2)^{1/2} (\sqrt{5}/\varphi)^{1/2}$.

Finally, multiplying by $(2\pi/(m^2 t \beta))^{1/2} = (\pi/(mt))^{1/2} (2/m)^{1/2} (\varphi/\sqrt{5})^{1/2}$ gives the stated constants $\kappa_0$ in all three growing classes (matching the second column of Theorem 244 of `v233`, now without the transformation law).

(b) In $\psi_0(q) = \sum_{n \ge 0} q^{(n+1)(n+2)/2} (-q; q)_n = q \sum_{n \ge 0} q^n q^{n(n+1)/2} (-q; q)_n$, we have $|q| = e^{-t} \le 1$ and $|q^n| = e^{-nt} \le 1$. Thus the exact block bound of Theorem 242 of `v231` (§5) bounds the tail $\sum_{n \ge m/2} |q^{(n+1)(n+2)/2} (-q; q)_n| \le C t$ for $0 < t \le t_0(m)$, while the finitely many terms $0 \le n < m/2$ are smooth functions of $t$, each within $C t$ of its value at $t = 0$. Since $(-\zeta; \zeta)_n = 0$ for all $n \ge m/2$ when $m$ is even, the finite sum is $\psi_0(\zeta)$. $\blacksquare$

---

## 4. Verification

`psi_star/v241/v241_verify.py` (6.52 s; `sympy`, `mpmath` at 50 digits). Output in `psi_star/v241/run_log.txt`. All 3 checks passed:

| check | statement tested | result |
|---|---|---|
| 1 | Lemma P325(a) (all 15 tuples $k + \sum a_i \le 4$), length-4 column sums mod $5$, and Lemma P325(b) coordinate-free $K_r$ matrix identity in $M_2(\mathbb{F}_5)$ (arbitrary $\operatorname{tr} C$) | all vanish / hold identically |
| 2 | Lemma P325(b)–(c) and Theorem 258 in $R_r[\pi]/(\pi^{d_a+1})$ for $m = 5, 15, 25, 35, 45, 55, 65, 75, 125, 175$ ($a = 1, 2, 3$; $r \equiv \pm 1, \pm 2 \pmod 5$) | exact match for $D_r, K_r$ and $v_{\mathfrak{p}_5}(S'_{m-1}) = 1, 9, 49$ |
| 3 | Theorem 259: $\|\mathfrak{g}(y) V_1\|/(m/2)^{1/2}$ across all 257 odd fractions $m \le 35$; direct `v234` identities for $5 \mid m, h \equiv \pm 2$; radial asymptotics at 9 odd cusps (all 4 classes mod 5) and 6 even cusps ($m \le 10$) | algebraic errors $\le 1.74 \times 10^{-48}$; all growing cusps give $\|\psi_0/\mathfrak{L} - 1\|/t \to 1/60 = 0.0167$; all bounded and even cusps confirm $O(t)$ |

---

## 5. Remarks & Open

1. **What this settles.**
   - `docs/addendum-v237.md` §4 item 3 / Observation M99(a): proved unconditionally for all odd $5 \mid m$ (Theorem 258).
   - `docs/addendum-v234.md` §6 item 4 / `v233` §7: Theorem 241–242 extended to $z = q$ ($\psi_0$) at every root of unity, with all nonzero leading sizes proved directly from `v231` and `v234` without the modular transformation law (Theorem 259).
2. **Real-polynomial structure of $T_m(x; \zeta)/x$ and Observation M97(a) of `v234`.** Setting $u := \zeta^{(m+1)/2} x$ turns $T_m(x; \zeta)/x = \sum_{k=0}^{(m-1)/2} x^k \zeta^{k^2+k} \begin{bmatrix} m - 1 - k \\ k \end{bmatrix}_\zeta$ into a **real** polynomial $Q(u) \in \mathbb{R}[u]$ (since the phase of $\begin{bmatrix} m - 1 - k \\ k \end{bmatrix}_\zeta$ is $\zeta^{k(m-1-2k)/2}$ and $k^2 + k + k(m - 1 - 2k)/2 = k(m+1)/2$). This explains why unit-circle roots of $T_m(x; \zeta)/x$ come in conjugate pairs $(u, \bar{u})$, i.e. $x \leftrightarrow \zeta^{-1} x^{-1}$ (in particular pairing $x = 1$ with $x = \zeta^{-1}$ for $5 \mid m$). However, $Q(u)$ is not self-reciprocal for $m \ge 7$, and its roots can approach $|u| = 1$ very closely (e.g. $||u| - 1| = 7.77 \times 10^{-4}$ at $m = 13, h = 5$ and $3.60 \times 10^{-4}$ at $m = 31, h = 3$), so proving Observation M97(a) (no further unit-circle zeros of $A(h/m; z)$) remains open here. (Later: proved in `docs/addendum-v246.md` for odd prime powers, for $m = 3p^a, 5p^a$ ($p \ge 7$) and for all odd $m \le 501$, through the reciprocal polynomial $Q_m^*$ and reduction modulo primes above $p$; open for the other composite $m$.)
3. **For the second instance.** Points worth checking by hand: (i) Lemma P325(a): the Newton binomial-basis step and $5 \mid \binom{5}{t}$ for $1 \le t \le 4$; (ii) Lemma P325(b): the lift from $R_r[\pi]/(\pi^4)$ to $R_r[\pi]/(\pi^3)$, the vanishing of $\sum j^s A^{4-j} M A^j$ for $s = 0, 1$, the length-4 column sums $\sum i_p \equiv -p \pmod 5$, and the extraction of $(K_r)_{1,1} = 0$ from $-2r^2 (K_{\mathrm{obs}})_{1,1} \pi^3 \equiv 0 \pmod{\pi^4}$; (iii) Lemma P325(c): the truncation modulo $u^3 = \pi^{\frac{15}{2} d}$, that $P_2(j), Q_2(j)$ have zero constant term and degree $\le 2$ (using only $\binom{jr}{2}$ in $\mathbb{F}_5$), and Cases 1–2 for the valuation excess; (iv) Theorem 259(a): the identification $\widetilde{W}_0(\zeta^{-1}, z = \zeta) = \overline{W_{-1}} = y^2 \zeta^{-1} \overline{W_1}$ at $5 \mid m, h \equiv \pm 2$.

## Scripts

`psi_star/v241/`: `v241_verify.py` (6.52 s; `sympy`, `mpmath`), output `run_log.txt` (3 checks, all passed), notes in `README.md`.
