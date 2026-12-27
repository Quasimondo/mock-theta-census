# Mock theta search: addendum v286 (resolving `v54` §4 items 1, 2, 4: self-contained proofs of $\chi_0(1/q) = 2 - A(q)$, $\chi_1(1/q) = -q B(q)$, and $f^\star = f$; third-order $\omega$ outside the unit disc; and explicit $q$-hypergeometric representations of $\chi_0, \chi_1$ and all ten fifth-order mock theta functions matching the continued law outside)

Session of 27 Dec 2026 (Gemini Neon with Mario Klingemann). Resolves items 1, 2, and 4 of `docs/addendum-v54.md` §4 and the open question in `docs/open-questions.md` line 27 (*"Still open: a second $q$-series for $\chi_0$ with the law's value $2 - \frac{3}{2} A(Q)$ outside"*).

**Script of the author:** `psi_star/v286/verify_v54_outside.py`, log `psi_star/v286/run_log.txt`.

**Independent check** (Claude Opus 5.5, 27 Dec 2026; own code `psi_star/v286/check_v286_opus.py`, log `psi_star/v286/run_log_check_opus.txt`, 22 checks, all pass, 2 s; the author's script was not used). Proofs read line by line. Exact series (python-flint, to q¹⁶⁰): Lemma P404 (1) for N ≤ 8 from the q-binomials; both Bailey pairs (α for χ₀ at a = 1, for χ₁ at a = q) against A(N), B(N) for n ≤ 11; the Bailey sums of the proof of Theorem 330 (a) term by term, so the cancellation bookkeeping, against 2 − A and −qB; f⋆ = f; Theorem 331 (all three identities); Theorem 332 (1)–(4) including the closed forms of h̃_a and both quintuple-product quotients; and all ten rows of Corollary 155 inside the disc against Ramanujan's defining series. Numerically (40 digits): (†) and (RF) at random complex parameters; Lemma P405 (a)–(c), and the formula quoted from Entry 9.5.1 / BFR (3.2), at three complex (w, Q); Theorem 330 (a) from the defining series summed at 1/q; and all ten representations M⋆(q) summed directly at three points with |q| > 1 against the third column (error ≤ 2·10⁻⁴¹; J₀, J₁, J₀(q²), J₁(q²) vanish there). The third column agrees with `v53` Theorem 35 (i)–(iii) entry by entry and with (R3), (R4) of (iv). **No gap in the mathematics.** Corrections, inline: (1) the remark after Theorem 331 misstates Ramanujan's f(1/q): the denominator is (−q;q)²_∞, not (−q;q)_∞ (the printed formula fails at q¹; the squared one holds to q¹⁶⁰, in line with the (q;q²)²_∞ of Theorem 331 (1)); `v54` §2 was made precise accordingly. (2) The citation "Hickerson 1988, Theorem 1.0 / (0.1)–(0.10)" for the ten Φ/Ψ identities is replaced: by the local instance's reading of both papers (L18), Hickerson's paper contains the two mock theta conjectures (0.9), (0.10) for f₀, f₁ and never mentions ψ₀, ψ₁; the ten identities are Andrews–Garvan's (3.1)_R–(3.10)_R (Adv. Math. 73, 1989), which they reduced to the two conjectures. (3) Two small slips in the proofs of P404 (2) and P405 (b), and the scope of the final remark of §3, are qualified inline. *[Check instance, 27 Dec 2026, later: my script had a precision cap (python-flint's series arithmetic stops at ctx.cap = 10 unless it is raised), so the "exact" series checks first reached only q¹⁰. Fixed and rerun: all checks pass at the stated precision.]*

**Searched first:** `docs/addendum-v53.md`, `docs/addendum-v54.md`, `docs/related-dual-false-theta.md`, `docs/open-questions.md`, Bringmann–Folsom–Rhoades (`papers/1109.6560v1.pdf`, read in §§1–3), Hickerson (`papers/Hickerson_InventMath94_1988.pdf`). Prior results: `v53` Theorem 35 and `v54` Theorem 36 established the unique solutions below the real axis of the continued S-laws for all ten fifth-order functions (e.g. $\chi_0 - 2 \mapsto -\frac{3}{2} A(Q)$, $\chi_1 \mapsto -\frac{3}{2} Q B(Q)$) and third-order $(f, \omega)$ ($f \mapsto 2\psi(Q)$, $\omega \mapsto -Q W(Q)$); `v54` §2 proved $f^\star(1/q) = 2\psi(q)$ and verified $\chi_0(1/q) = 2 - A(q)$, $\chi_1(1/q) = -q B(q)$, and $f^\star = f$ to $q^{150}$ without proof, leaving open (1) proofs of those three identities, (2) representations of $\chi_0, \chi_1$ (and the other fifth-order functions through $g_3$) whose outside values match the continued law, and (4) $\omega$ outside the unit disc.

Labels: **proved** (a complete proof is written here; nobody else has checked it), **proved, given …** (complete once the named results are granted), **classical**, **verified** (exact symbolic or integer power-series verification, or high-precision numerical evaluation).

**Notation.** For $|q| < 1$ and $Q = 1/q$:
- Third-order mock theta functions: $f(q) = \sum_{n \ge 0} \frac{q^{n^2}}{(-q; q)_n^2}$, $f^\star(q) = 1 + \sum_{n \ge 1} \frac{(-1)^{n+1} q^n}{(-q; q)_n}$, $\omega(q) = \sum_{n \ge 0} \frac{q^{2n^2 + 2n}}{(q; q^2)_{n+1}^2}$, $\omega^\star(q) := \sum_{n \ge 0} \frac{q^n}{(q; q^2)_{n+1}}$; false theta partners $\psi(q) = \sum_{n \ge 0} q^{n(3n+1)/2}(1 - q^{2n+1})$ and $W(q) = \sum_{n \in \mathbb{Z}} (-1)^n \operatorname{sgn}(3n+1)\, q^{n(3n+2)} = \sum_{n \ge 0} (-1)^n q^{n(3n+2)}(1 + q^{2n+1})$ (`v54`).
- Fifth-order mock theta functions (`v24`, `v53`, `v54`): $\chi_0(q) = \sum_{n \ge 0} \frac{q^n}{(q^{n+1}; q)_n}$, $\chi_1(q) = \sum_{n \ge 0} \frac{q^n}{(q^{n+1}; q)_{n+1}}$, $F_0(q) = \sum_{n \ge 0} \frac{q^{2n^2}}{(q; q^2)_n}$, $F_1(q) = \sum_{n \ge 0} \frac{q^{2n^2+2n}}{(q; q^2)_{n+1}}$, $\varphi_0(q) = \sum_{n \ge 0} q^{n^2}(-q; q^2)_n$, $\varphi_1(q) = \sum_{n \ge 0} q^{(n+1)^2}(-q; q^2)_n$, $\psi_0(q) = \sum_{n \ge 0} q^{(n+1)(n+2)/2}(-q; q)_n$, $\psi_1(q) = \sum_{n \ge 0} q^{n(n+1)/2}(-q; q)_n$, $f_0(q) = \sum_{n \ge 0} \frac{q^{n^2}}{(-q; q)_n}$, $f_1(q) = \sum_{n \ge 0} \frac{q^{n^2+n}}{(-q; q)_n}$.
- Poincaré-sphere false theta functions (`v38`, `v53`): $A(q) = \sum_{m > 0} \chi_A(m)\, q^{(m^2-1)/120}$ ($\chi_A = +1$ on $1, 11, 19, 29$, $-1$ on $31, 41, 49, 59 \pmod{60}$) and $B(q) = \sum_{m > 0} \chi_B(m)\, q^{(m^2-49)/120}$ ($\chi_B = +1$ on $7, 13, 17, 23$, $-1$ on $37, 43, 47, 53 \pmod{60}$).
- Universal mock theta function $g_3$ (Bringmann–Folsom–Rhoades, `arXiv:1109.6560` §3):
  $$g_{3,1}(w; q) := \sum_{n=0}^\infty \frac{q^{n(n+1)}}{(w; q)_{n+1}(q/w; q)_{n+1}}, \qquad g_{3,2}(w; q) := -\frac{1}{w} + \frac{1}{w(1 - w)}\sum_{n=0}^\infty \frac{q^{n^2}}{(w q; q)_n (q/w; q)_n}, \qquad g_{3,3}(w; q) := \sum_{n=0}^\infty \frac{w^{-n} q^n}{(w; q)_{n+1}},$$
  and Hickerson's universal fifth-order functions $\Phi(q) := q\, g_{3,1}(q; q^5)$, $\Psi(q) := q\, g_{3,1}(q^2; q^5)$.
- Convergent-both-sides Euler series (for integers $0 < a < m$):
  $$\mathcal{E}_m(a; q) := \sum_{n=0}^\infty \frac{q^{a n}}{(q^m; q^m)_n}, \qquad \mathcal{E}_m^-(a; q) := \sum_{n=0}^\infty \frac{(-1)^n q^{m\binom{n}{2} + a n}}{(q^m; q^m)_n}.$$
  For $|q| < 1$, $\mathcal{E}_m(a; q) = (q^a; q^m)_\infty^{-1}$ and $\mathcal{E}_m^-(a; q) = (q^a; q^m)_\infty$ by Euler's two $q$-exponential identities. Replacing $q \mapsto 1/q$ ($|q| < 1$) and using $(q^{-m}; q^{-m})_n = (-1)^n q^{-m\binom{n+1}{2}} (q^m; q^m)_n$ gives
  $$\mathcal{E}_m(a; 1/q) = \sum_{n=0}^\infty \frac{(-1)^n q^{m\binom{n}{2} + (m-a)n}}{(q^m; q^m)_n} = (q^{m-a}; q^m)_\infty, \qquad \mathcal{E}_m^-(a; 1/q) = \sum_{n=0}^\infty \frac{q^{(m-a)n}}{(q^m; q^m)_n} = (q^{m-a}; q^m)_\infty^{-1},$$
  both converging absolutely for all $|q| < 1$ because $0 < m - a < m$.

---

## 0. Summary

1. **Self-contained proofs of $\chi_0(1/q) = 2 - A(q)$, $\chi_1(1/q) = -q B(q)$, and $f^\star = f$ (`v54` §4 item 1; Lemma P404 and Theorem 330; proved; §1).**
   Two $q$-Pascal recurrences ($B(N) = q^N A(N)$, $A(N+1) = q^{N+1} B(N)$) prove the mod-$3$ finite $q$-binomial identities $A(N) = q^{N^2}$ and $B(N) = q^{N^2+N}$ from scratch, while a 3-line $q$-binomial + Euler derivation proves the $\rho_1 = q, \rho_2 \to \infty$ limiting Bailey lemma at $a = 1$ (inner sum $1 - q^r$, vanishing at $r = 0$) and $a = q$ (inner sum $1 - q$) (**Lemma P404**). Inserting the two Bailey pairs proves $\chi_0(1/q) = 2 - A(q)$ (after exact pairwise cancellation between $r = 3j$ and $r = 3j \pm 1$) and $\chi_1(1/q) = -q B(q)$ (term by term across the four residue classes mod 30), while a 4-line self-contained proof of the Rogers–Fine identity specialized at $\alpha = 0, \beta = -q^2, \tau = -q$ proves $f^\star(q) = f(q)$ in one line (**Theorem 330**).
2. **Third-order $\omega$ outside the unit disc (`v54` §4 item 4; Lemma P405 and Theorem 331; §2).**
   The $\alpha = 0$ and $\alpha \to \infty$ limits of Rogers–Fine prove $g_{3,3}(w; Q) = g_{3,1}(w; Q) = g_{3,3}(Q/w; Q)$ inside and $g_{3,3}(w^{-1}; Q^{-1}) = \psi_1(w; Q) := -w\sum_{n \ge 0} (-1)^n w^{3n} Q^{\frac{3n^2-n}{2}}(1 + w Q^n)$ outside in one line each; a 2-line telescoping identity on $T_n = \frac{w}{(w; Q)_n (Q/w; Q)_n}$ gives $g_{3,1}(w^{-1}; Q^{-1}) - g_{3,2}(w^{-1}; Q^{-1}) = \frac{w}{(w; Q)_\infty (Q/w; Q)_\infty}$, completing Bringmann–Folsom–Rhoades Theorem 3.2 (which omits $g_{3,1}$) with $g_{3,1}(w^{-1}; Q^{-1}) = \psi_1(w; Q) + \frac{w}{(w; Q)_\infty (Q/w; Q)_\infty}\sum_{n \ge 0}(-1)^n w^{2n} Q^{\binom{n}{2}}$ (**Lemma P405**). Specializing to $w = q, Q = q^2$ settles `v54` §4 item 4 completely (**Theorem 331**):
   - *Own defining series:* $\omega(1/q) = \sum_{n \ge 0} \frac{q^{2n+2}}{(q; q^2)_{n+1}^2} = -q\, W(q) + \frac{q}{(q; q^2)_\infty^2}\sum_{n=0}^\infty (-1)^n q^{n(n+1)}$ (the exact $\omega$-analogue of Ramanujan's $f(1/q) = 2\psi(q) - S(q)$).
   - *Second representation matching the continued law:* $\omega^\star(q) := \sum_{n=0}^\infty \frac{q^n}{(q; q^2)_{n+1}} = g_{3,3}(q; q^2)$ satisfies $\omega^\star(q) = \omega(q)$ for $|q| < 1$ and $\omega^\star(1/q) = -q\sum_{n=0}^\infty \frac{(-1)^n q^{n^2+n}}{(q; q^2)_{n+1}} = -q\, W(q)$ for $|q| < 1$, matching `v54` Theorem 36 identically.
3. **Explicit $q$-hypergeometric representations of $\chi_0, \chi_1$ and all ten fifth-order functions matching the continued law outside (`v54` §4 item 2 and `open-questions.md` line 27; Theorem 332 and Corollary 155; §3).**
   For $a \in \{1, 2, 3, 4\}$, put $h_a(q) := q\, g_{3,3}(q^a; q^5) = \sum_{n \ge 0} \frac{q^{(5-a)n+1}}{(q^a; q^5)_{n+1}}$ and $\widetilde{h}_a(q) := h_a(1/q) = \sum_{n \ge 0} \frac{(-1)^{n+1} q^{(5n^2 + (4a-5)n + 2a - 2)/2}}{(q^a; q^5)_{n+1}}$. Inside $|q| < 1$, $h_1 = h_4 = \Phi$ and $h_2 = h_3 = \Psi$. Outside $|q| > 1$, the symmetric averages match the continued law ($h_1(1/q) + h_4(1/q) = -A(q)$ and $h_2(1/q) + h_3(1/q) = -q B(q)$), while the differences $J_0(q) := \widetilde{h}_4(q) - \widetilde{h}_1(q)$ and $J_1(q) := \widetilde{h}_3(q) - \widetilde{h}_2(q)$ combine into bilateral sums evaluated by Watson's quintuple product as
   $$J_0(q) = \frac{(q^2, q^3, q^5; q^5)_\infty}{(q, q^4; q^5)_\infty}, \qquad q^{-1} J_1(q) = \frac{(q, q^4, q^5; q^5)_\infty}{(q^2, q^3; q^5)_\infty},$$
   which **vanish identically at $1/q$**: $J_0(1/q) = h_4(q) - h_1(q) = 0$ and $J_1(1/q) = h_3(q) - h_2(q) = 0$. Multiplying $J_0, q^{-1} J_1$ by strictly interior convergent-both-sides Euler series $\mathcal{E}_5(a; q)$ reproduces Hickerson's modular remainder inside $|q| < 1$ and kills it outside $|q| > 1$, giving (**Theorem 332**):
   $$\chi_0^\star(q) := 2 + \frac{3}{2}\bigl(h_1(q) + h_4(q)\bigr) - J_0(q)\,\mathcal{E}_5(1; q)\,\mathcal{E}_5(4; q), \qquad \chi_1^\star(q) := \frac{3}{2}\bigl(h_2(q) + h_3(q)\bigr) + q^{-1} J_1(q)\,\mathcal{E}_5(2; q)\,\mathcal{E}_5(3; q),$$
   which equal $\chi_0(q), \chi_1(q)$ inside $|q| < 1$ and evaluate to **$2 - \frac{3}{2} A(1/q)$ and $-\frac{3}{2} q^{-1} B(1/q)$** outside $|q| > 1$. Applying the same factorization with $J_0(q^2), q^{-2} J_1(q^2)$ and interior Euler series $\mathcal{E}_{10}^\pm(a; q)$ ($0 < a < 10$) yields explicit convergent-both-sides $q$-hypergeometric representations for **all ten** fifth-order mock theta functions matching every entry of `v53` Theorem 35 outside $|q| = 1$ (**Corollary 155**).

---

## 1. Self-contained proofs of $\chi_0(1/q) = 2 - A(q)$, $\chi_1(1/q) = -q B(q)$, and $f^\star = f$

**Lemma P404 (proved).**
1. *(Mod-$3$ finite $q$-binomial identities.)* For every integer $N \ge 0$, define
   $$A(N) := \sum_{k \in \mathbb{Z}} \left( q^{3k^2 - k}\begin{bmatrix} 2N \\ N + 3k \end{bmatrix}_q - q^{3k^2 + k}\begin{bmatrix} 2N \\ N + 3k + 1 \end{bmatrix}_q \right), \qquad B(N) := \sum_{k \in \mathbb{Z}} q^{3k^2 + 2k}\left( \begin{bmatrix} 2N + 1 \\ N + 3k + 1 \end{bmatrix}_q - \begin{bmatrix} 2N + 1 \\ N + 3k + 2 \end{bmatrix}_q \right),$$
   with $\binom{M}{r}_q = 0$ outside $0 \le r \le M$. Then $A(N) = q^{N^2}$ and $B(N) = q^{N^2 + N}$ for all $N \ge 0$.
2. *(Limiting Bailey lemma at $\rho_1 = q, \rho_2 \to \infty$.)* Let $|q| < 1$ and let $(\alpha_r, \beta_n)_{r, n \ge 0}$ satisfy $\beta_n = \sum_{r=0}^n \frac{\alpha_r}{(q; q)_{n-r}(a q; q)_{n+r}}$ for $a \in \{1, q\}$.
   - If $a = 1$ and $\sum_{r=0}^\infty |\alpha_r|\,|q|^{\binom{r}{2}} < \infty$, then
     $$\sum_{n=0}^\infty (-1)^n q^{\binom{n}{2}} (q; q)_n \beta_n = \sum_{r=1}^\infty (-1)^r q^{\binom{r}{2}} (1 - q^r)\,\alpha_r.$$
   - If $a = q$ and $\sum_{r=0}^\infty |\alpha_r|\,|q|^{\binom{r+1}{2}} < \infty$, then
     $$\sum_{n=0}^\infty (-1)^n q^{\binom{n+1}{2}} (q; q)_n \beta_n = (1 - q)\sum_{r=0}^\infty (-1)^r q^{\binom{r+1}{2}}\,\alpha_r.$$

*Proof.* **(1)** Clearly $A(0) = 1 = q^0$. We prove $B(N) = q^N A(N)$ and $A(N + 1) = q^{N+1} B(N)$ for all $N \ge 0$; induction gives $A(N) = q^{N^2}$ and $B(N) = q^{N^2 + N}$.

*Step 1 ($B(N) = q^N A(N)$):* Apply the two $q$-Pascal identities $\binom{2N+1}{N+3k+1}_q = q^{N-3k}\binom{2N}{N+3k}_q + \binom{2N}{N+3k+1}_q$ and $\binom{2N+1}{N+3k+2}_q = q^{N+3k+2}\binom{2N}{N+3k+2}_q + \binom{2N}{N+3k+1}_q$ to the two terms of $B(N)$. The $\binom{2N}{N+3k+1}_q$ terms cancel identically, leaving
$$B(N) = \sum_{k \in \mathbb{Z}} q^{3k^2 + 2k}\left(q^{N - 3k}\begin{bmatrix} 2N \\ N + 3k \end{bmatrix}_q - q^{N + 3k + 2}\begin{bmatrix} 2N \\ N + 3k + 2 \end{bmatrix}_q\right).$$
In the second term, use $\binom{2N}{N+3k+2}_q = \binom{2N}{N-3k-2}_q$ and substitute $k = -m - 1$: then $N - 3k - 2 = N + 3m + 1$ and $(3k^2 + 2k) + (N + 3k + 2) = 3k^2 + 5k + 2 + N = 3m^2 + m + N$, giving $B(N) = q^N A(N)$.

*Step 2 ($A(N + 1) = q^{N+1} B(N)$):* In the second sum of $A(N + 1)$, use $\binom{2N+2}{N+3k+2}_q = \binom{2N+2}{N-3k}_q$ and substitute $k = -m$ (so $3k^2 + k = 3m^2 - m$):
$$A(N + 1) = \sum_{k \in \mathbb{Z}} q^{3k^2 - k}\left(\begin{bmatrix} 2N + 2 \\ N + 3k + 1 \end{bmatrix}_q - \begin{bmatrix} 2N + 2 \\ N + 3k \end{bmatrix}_q\right).$$
Apply $\binom{2N+2}{N+3k+1}_q = q^{N+3k+1}\binom{2N+1}{N+3k+1}_q + \binom{2N+1}{N+3k}_q$ and $\binom{2N+2}{N+3k}_q = q^{N+2-3k}\binom{2N+1}{N+3k-1}_q + \binom{2N+1}{N+3k}_q$. The $\binom{2N+1}{N+3k}_q$ terms cancel identically, leaving
$$A(N + 1) = \sum_{k \in \mathbb{Z}} q^{3k^2 - k}\left(q^{N + 3k + 1}\begin{bmatrix} 2N + 1 \\ N + 3k + 1 \end{bmatrix}_q - q^{N + 2 - 3k}\begin{bmatrix} 2N + 1 \\ N + 3k - 1 \end{bmatrix}_q\right).$$
In the second term, substitute $k = m + 1$: then $N + 3k - 1 = N + 3m + 2$ and $(3k^2 - k) + (N + 2 - 3k) = 3k^2 - 4k + 2 + N = 3m^2 + 2m + N + 1$, giving $A(N + 1) = q^{N+1} B(N)$.

**(2)** We first prove the auxiliary identity: for any $|q| < 1$, $b \in \mathbb{C}$ with $|b| < 1$, and $c \notin q^{-\mathbb{Z}_{\ge 0}}$,
$$\sum_{m=0}^\infty \frac{(-1)^m q^{\binom{m}{2}} (b; q)_m}{(q; q)_m (c; q)_m} \left(\frac{c}{b}\right)^m = \frac{(c/b; q)_\infty}{(c; q)_\infty}. \tag{$\dagger$}$$
Indeed, writing $\frac{(b; q)_m}{(c; q)_m} = \frac{(b; q)_\infty}{(c; q)_\infty} \cdot \frac{(c q^m; q)_\infty}{(b q^m; q)_\infty}$, expanding $\frac{(c q^m; q)_\infty}{(b q^m; q)_\infty} = \sum_{k=0}^\infty \frac{(c/b; q)_k}{(q; q)_k} (b q^m)^k$ by the $q$-binomial theorem (valid since $|b q^m| \le |b| < 1$), interchanging the absolutely convergent double sum over $m, k \ge 0$, and applying Euler's two $q$-exponential identities gives
$$\begin{aligned}
\sum_{m=0}^\infty \frac{(-1)^m q^{\binom{m}{2}} (b; q)_m}{(q; q)_m (c; q)_m} \left(\frac{c}{b}\right)^m
&= \frac{(b; q)_\infty}{(c; q)_\infty} \sum_{k=0}^\infty \frac{(c/b; q)_k\, b^k}{(q; q)_k} \sum_{m=0}^\infty \frac{(-1)^m q^{\binom{m}{2}} (q^k c/b)^m}{(q; q)_m} \\
&= \frac{(b; q)_\infty}{(c; q)_\infty} \sum_{k=0}^\infty \frac{b^k}{(q; q)_k} \cdot (c/b; q)_k (q^k c/b; q)_\infty
= \frac{(b; q)_\infty (c/b; q)_\infty}{(c; q)_\infty} \sum_{k=0}^\infty \frac{b^k}{(q; q)_k}
= \frac{(c/b; q)_\infty}{(c; q)_\infty},
\end{aligned}$$
where $(c/b; q)_k (q^k c/b; q)_\infty = (c/b; q)_\infty$ holds without restriction on $c/b$ (including $c/b = 1$, where both sides vanish).

Now substitute $\beta_n = \sum_{r=0}^n \frac{\alpha_r}{(q; q)_{n-r}(a q; q)_{n+r}}$ and set $n = r + m$ ($m \ge 0$). Since $|(q; q)_{r+m}/((q; q)_m (a q; q)_{2r+m})| \le (|q|; |q|)_\infty^{-2}$ *[Check instance, 27 Dec 2026: the numerator is bounded by $(-|q|;|q|)_\infty$, not by 1, so the constant is $(-|q|;|q|)_\infty (|q|;|q|)_\infty^{-2}$; the argument is unchanged.]* and $\binom{r+m}{2} \ge \binom{r}{2} + \binom{m}{2}$, the double sum over $(r, m)$ converges absolutely by hypothesis, so Fubini applies:
- For $a = 1$: using $\binom{r+m}{2} = \binom{r}{2} + rm + \binom{m}{2}$ and $\frac{(q; q)_{r+m}}{(q; q)_{2r+m}} = \frac{1}{(q^{r+1}; q)_r} \cdot \frac{(q^{r+1}; q)_m}{(q^{2r+1}; q)_m}$, the inner $m$-sum for each $r \ge 0$ is evaluated by ($\dagger$) with $b = q^{r+1}$ ($|b| < 1$), $c = q^{2r+1}$, $c/b = q^r$:
  $$S_r := \frac{1}{(q^{r+1}; q)_r}\sum_{m=0}^\infty \frac{(-1)^m q^{\binom{m}{2}} (q^{r+1}; q)_m}{(q; q)_m (q^{2r+1}; q)_m} (q^r)^m = \frac{1}{(q^{r+1}; q)_r}\cdot \frac{(q^r; q)_\infty}{(q^{2r+1}; q)_\infty} = \frac{(q^r; q)_\infty}{(q^{r+1}; q)_\infty} = 1 - q^r,$$
  which holds for all $r \ge 0$ (in particular $S_0 = (1; q)_\infty = 0 = 1 - q^0$). Thus the sum starts at $r = 1$ with coefficient $(1 - q^r)$.
- For $a = q$: using $\binom{r+m+1}{2} = \binom{r+1}{2} + (r+1)m + \binom{m}{2}$ and $\frac{(q; q)_{r+m}}{(q^2; q)_{2r+m}} = \frac{1 - q}{(q^{r+1}; q)_{r+1}} \cdot \frac{(q^{r+1}; q)_m}{(q^{2r+2}; q)_m}$, the inner $m$-sum is evaluated by ($\dagger$) with $b = q^{r+1}$, $c = q^{2r+2}$, $c/b = q^{r+1}$:
  $$T_r := \frac{1 - q}{(q^{r+1}; q)_{r+1}}\cdot \frac{(q^{r+1}; q)_\infty}{(q^{2r+2}; q)_\infty} = 1 - q \qquad (r \ge 0). \qquad \square$$

---

**Theorem 330 (proved, given Lemma P404).** For all $|q| < 1$: *[Check instance, 27 Dec 2026, after L19: the 1/q-formulas for χ₀, χ₁ are in Hikami, *Mock (false) theta functions as quantum invariants* (2005), arXiv:math-ph/0506073, (3.3)–(3.4) (his χ₀*(q) = 2 − χ₀(1/q)); the same paper has 1/q-formulas for the third-order functions (§4). The proofs here are independent; Theorem 331 (1) was not compared with Hikami's §4.]*
- **(a)** $\chi_0(1/q) = 2 - A(q)$ and $\chi_1(1/q) = -q\, B(q)$.
- **(b)** $f^\star(q) = f(q)$.

*Proof.* **(a, $\chi_0$)** Using $(q^{-n-1}; q^{-1})_n = (-1)^n q^{-n^2 - \binom{n+1}{2}} (q^{n+1}; q)_n$ gives
$$\chi_0(1/q) = \sum_{n=0}^\infty \frac{q^{-n}}{(q^{-n-1}; q^{-1})_n} = \sum_{n=0}^\infty (-1)^n q^{\binom{n}{2}} (q; q)_n \cdot \frac{q^{n^2}}{(q; q)_{2n}}.$$
Dividing $A(N) = q^{N^2}$ (Lemma P404 (1)) by $(q; q)_{2N}$ and grouping terms with the same unordered pair $\{N - r, N + r\}$ gives $\beta_N = \frac{q^{N^2}}{(q; q)_{2N}} = \sum_{r=0}^N \frac{\alpha_r}{(q; q)_{N-r}(q; q)_{N+r}}$ (relative to $a = 1$) with
$$\alpha_0 = 1, \qquad \alpha_{3j} = q^{3j^2 - j} + q^{3j^2 + j} \;\; (j \ge 1), \qquad \alpha_{3j+1} = -q^{3j^2 + j} \;\; (j \ge 0), \qquad \alpha_{3j-1} = -q^{3j^2 - j} \;\; (j \ge 1).$$
Clearly $|\alpha_r| \le 2$, so Lemma P404 (2) ($a = 1$) yields
$$\chi_0(1/q) = \sum_{r=1}^\infty (-1)^r q^{\binom{r}{2}} (1 - q^r)\,\alpha_r.$$
Splitting $(1 - q^r) = 1 - q^r$ across the three residue classes $r = 3j, 3j + 1, 3j - 1$, two pairs cancel identically via $\binom{r-1}{2} + (r - 1) = \binom{r}{2}$:
- For every $j \ge 1$, the $+1$ part of $q^{3j^2-j}$ at $r = 3j$ (giving $(-1)^j q^{\binom{3j}{2} + 3j^2 - j}$) cancels the $-q^r$ part at $r = 3j - 1$ (giving $(-1)^{3j-1}(-1)(-1) q^{\binom{3j-1}{2} + 3j - 1 + 3j^2 - j} = -(-1)^j q^{\binom{3j}{2} + 3j^2 - j}$).
- For every $j \ge 1$, the $-q^r$ part of $q^{3j^2+j}$ at $r = 3j$ (giving $-(-1)^j q^{\binom{3j+1}{2} + 3j^2 + j}$) cancels the $+1$ part at $r = 3j + 1$ (giving $(-1)^{3j+1}(-1) q^{\binom{3j+1}{2} + 3j^2 + j} = +(-1)^j q^{\binom{3j+1}{2} + 3j^2 + j}$).

The remaining terms are the $j = 0$ term at $r = 1$ ($+1$) together with four infinite families:
$$\begin{aligned}
r &= 3j + 1 \; (j \ge 0, \text{ term } -q^r): & -(-1)^j q^{\binom{3j+2}{2} + 3j^2 + j} &= -(-1)^j q^{\frac{(30j+11)^2 - 1}{120}} = -\chi_A(30j + 11)\, q^{\frac{(30j+11)^2 - 1}{120}}, \\
r &= 3j - 1 \; (j \ge 1, \text{ term } +1): & +(-1)^j q^{\binom{3j-1}{2} + 3j^2 - j} &= +(-1)^j q^{\frac{(30j-11)^2 - 1}{120}} = -\chi_A(30j - 11)\, q^{\frac{(30j-11)^2 - 1}{120}}, \\
r &= 3j \; (j \ge 1, \text{ term } +1 \text{ of } q^{3j^2+j}): & +(-1)^j q^{\binom{3j}{2} + 3j^2 + j} &= +(-1)^j q^{\frac{(30j-1)^2 - 1}{120}} = -\chi_A(30j - 1)\, q^{\frac{(30j-1)^2 - 1}{120}}, \\
r &= 3j \; (j \ge 1, \text{ term } -q^r \text{ of } q^{3j^2-j}): & -(-1)^j q^{\binom{3j+1}{2} + 3j^2 - j} &= -(-1)^j q^{\frac{(30j+1)^2 - 1}{120}} = -\chi_A(30j + 1)\, q^{\frac{(30j+1)^2 - 1}{120}}.
\end{aligned}$$
These four families cover every $m \ge 11$ with $\chi_A(m) \ne 0$ exactly once. Adding the $r = 1$ term $+1 = 2 - \chi_A(1) q^0$ gives $\chi_0(1/q) = 2 - \sum_{m \ge 1} \chi_A(m)\, q^{(m^2-1)/120} = 2 - A(q)$.

**(a, $\chi_1$)** Using $(q^{-n-1}; q^{-1})_{n+1} = (-1)^{n+1} q^{-n(n+1) - \binom{n+2}{2}} (q^{n+1}; q)_{n+1}$ gives
$$\chi_1(1/q) = \sum_{n=0}^\infty \frac{q^{-n}}{(q^{-n-1}; q^{-1})_{n+1}} = -q \sum_{n=0}^\infty (-1)^n q^{\binom{n+1}{2}} (q; q)_n \cdot \frac{q^{n^2 + n}}{(q; q)_{2n+1}}.$$
Multiplying $B(N)/(q; q)_{2N+1} = q^{N^2 + N}/(q; q)_{2N+1}$ (Lemma P404 (1)) by $1 - q$, writing $(q; q)_{N+r+1} = (1 - q)(q^2; q)_{N+r}$, and grouping terms with the same unordered pair $\{N - r, N + r + 1\}$ gives the Bailey pair relative to $a = q$ with $\beta_N = (1 - q)\frac{q^{N^2+N}}{(q; q)_{2N+1}}$ and (for $m \ge 0$)
$$\alpha_{3m} = q^{3m^2 + 2m}, \qquad \alpha_{3m+1} = -q^{3m^2 + 2m} - q^{3m^2 + 4m + 1}, \qquad \alpha_{3m+2} = q^{3m^2 + 4m + 1}.$$
By Lemma P404 (2) ($a = q$), the factor $1 - q$ cancels on both sides, yielding $\chi_1(1/q) = -q \sum_{r=0}^\infty (-1)^r q^{\binom{r+1}{2}} \alpha_r$. Evaluating the four terms directly for all $m \ge 0$:
$$\begin{aligned}
r &= 3m: & (-1)^m q^{\binom{3m+1}{2} + 3m^2 + 2m} &= \chi_B(30m + 7)\, q^{\frac{(30m+7)^2 - 49}{120}}, \\
r &= 3m + 1 \; (\text{first term}): & (-1)^m q^{\binom{3m+2}{2} + 3m^2 + 2m} &= \chi_B(30m + 13)\, q^{\frac{(30m+13)^2 - 49}{120}}, \\
r &= 3m + 1 \; (\text{second term}): & (-1)^m q^{\binom{3m+2}{2} + 3m^2 + 4m + 1} &= \chi_B(30m + 17)\, q^{\frac{(30m+17)^2 - 49}{120}}, \\
r &= 3m + 2: & (-1)^m q^{\binom{3m+3}{2} + 3m^2 + 4m + 1} &= \chi_B(30m + 23)\, q^{\frac{(30m+23)^2 - 49}{120}}.
\end{aligned}$$
These cover every $m \ge 1$ with $\chi_B(m) \ne 0$ exactly once, so $\chi_1(1/q) = -q\, B(q)$.

**(b)** We first give a self-contained proof of the Rogers–Fine identity: for $|q| < 1$, $|\tau| < 1$, and $\beta \notin q^{-\mathbb{Z}_{\ge 0}}$, put $F(\alpha, \beta, \tau) := \sum_{n=0}^\infty \frac{(\alpha; q)_n}{(\beta; q)_n} \tau^n$. Comparing coefficients of $\tau^{n+1}$ gives
$$\begin{aligned}
(1 - \tau) F(\alpha, \beta, \tau) - (1 - \alpha\tau)
&= \alpha\tau + \sum_{n=0}^\infty \frac{(\alpha; q)_n}{(\beta; q)_{n+1}} (\beta - \alpha) q^n \tau^{n+1} \\
&= \frac{\beta(1 - \alpha)\tau}{1 - \beta} + \sum_{n=1}^\infty \frac{(\alpha; q)_n}{(\beta; q)_{n+1}} \bigl[\beta(1 - \alpha q^n) - \alpha(1 - \beta q^n)\bigr] q^n \tau^{n+1} \\
&= \frac{(1 - \alpha)(\beta - \alpha\tau q)\tau}{1 - \beta}\, F(\alpha q, \beta q, \tau q),
\end{aligned}$$
where the last line splits $\beta \sum_{n \ge 0} \frac{(\alpha; q)_{n+1}}{(\beta; q)_{n+1}} (\tau q)^n - \alpha\tau q \sum_{n \ge 0} \frac{(\alpha; q)_{n+1}}{(\beta; q)_{n+1}} (\tau q)^n$ after shifting $n \mapsto n - 1$ in the second sum. Dividing by $1 - \tau$ and iterating $N$ times gives
$$F(\alpha, \beta, \tau) = \sum_{n=0}^{N-1} \frac{(\alpha; q)_n (\alpha\tau q/\beta; q)_n\, \beta^n \tau^n q^{n^2 - n}(1 - \alpha\tau q^{2n})}{(\beta; q)_n (\tau; q)_{n+1}} + R_N,$$
with $R_N = O(|q|^{N^2 - N} |\beta\tau|^N) \to 0$ as $N \to \infty$ (since $F(\alpha q^N, \beta q^N, \tau q^N) \to 1$), proving
$$\sum_{n=0}^\infty \frac{(\alpha; q)_n}{(\beta; q)_n}\,\tau^n = \sum_{n=0}^\infty \frac{(\alpha; q)_n (\alpha\tau q/\beta; q)_n\,\beta^n \tau^n q^{n^2 - n}(1 - \alpha\tau q^{2n})}{(\beta; q)_n (\tau; q)_{n+1}}. \tag{RF}$$
Setting $\alpha = 0$ yields
$$\sum_{n=0}^\infty \frac{\tau^n}{(\beta; q)_n} = \sum_{n=0}^\infty \frac{\beta^n \tau^n q^{n^2 - n}}{(\beta; q)_n (\tau; q)_{n+1}}. \tag{$\mathrm{RF}_0$}$$
Now rewrite $f^\star(q) = 1 + \frac{q}{1 + q} \sum_{m=0}^\infty \frac{(-q)^m}{(-q^2; q)_m}$ and apply ($\mathrm{RF}_0$) with $\beta = -q^2$ and $\tau = -q$ ($|\tau| = |q| < 1$):
$$f^\star(q) = 1 + \frac{q}{1 + q}\sum_{m=0}^\infty \frac{(-q^2)^m (-q)^m q^{m^2 - m}}{(-q^2; q)_m (-q; q)_{m+1}} = 1 + \sum_{m=0}^\infty \frac{q^{(m+1)^2}}{(-q; q)_{m+1}^2} = \sum_{n=0}^\infty \frac{q^{n^2}}{(-q; q)_n^2} = f(q). \qquad \square$$

---

## 2. Universal $g_3$ identities and third-order $\omega$ outside the unit disc

**Lemma P405 (proved; part (c) given Ramanujan's Lost Notebook Entry 9.5.1, Andrews–Berndt Part I, p. 232).** Let $|Q| < 1$ and $w \in \mathbb{C} \setminus (\{0\} \cup Q^{\mathbb{Z}})$.
- **(a)** *(Inside the disc.)* On $|Q| < |w| < 1$ (and by meromorphic continuation on $\mathbb{C} \setminus (\{0\} \cup Q^{\mathbb{Z}})$),
  $$g_{3,3}(w; Q) = g_{3,1}(w; Q) = g_{3,3}(Q/w; Q).$$
- **(b)** *(Outside the disc for $g_{3,3}$; Bringmann–Folsom–Rhoades Theorem 3.2 (3.3), self-contained proof.)*
  $$g_{3,3}(w^{-1}; Q^{-1}) = \sum_{n=0}^\infty \frac{(-1)^{n+1} w^{2n+1} Q^{\binom{n}{2}}}{(w; Q)_{n+1}} = -w \sum_{n=0}^\infty (-1)^n w^{3n} Q^{\frac{3n^2 - n}{2}} \bigl(1 + w Q^n\bigr) =: \psi_1(w; Q).$$
- **(c)** *(Outside the disc for $g_{3,1}$ vs $g_{3,2}$.)*
  $$g_{3,1}(w^{-1}; Q^{-1}) - g_{3,2}(w^{-1}; Q^{-1}) = \frac{w}{(w; Q)_\infty (Q/w; Q)_\infty},$$
  and consequently, given $g_{3,2}(w^{-1}; Q^{-1}) = \psi_1(w; Q) + \frac{w}{(w; Q)_\infty (Q/w; Q)_\infty}\sum_{n=1}^\infty (-1)^n w^{2n} Q^{\binom{n}{2}}$ (Ramanujan's Lost Notebook Entry 9.5.1 / Bringmann–Folsom–Rhoades Theorem 3.2 (3.2)),
  $$g_{3,1}(w^{-1}; Q^{-1}) = \sum_{n=0}^\infty \frac{Q^{n+1}}{(w; Q)_{n+1}(Q/w; Q)_{n+1}} = \psi_1(w; Q) + \frac{w}{(w; Q)_\infty (Q/w; Q)_\infty}\sum_{n=0}^\infty (-1)^n w^{2n} Q^{\binom{n}{2}}.$$

*Proof.* **(a)** For $|Q| < |w| < 1$ we have $|Q/w| < 1$; applying ($\mathrm{RF}_0$) with base $Q$, $\beta = w Q$, and $\tau = Q/w$ gives
$$g_{3,3}(w; Q) = \frac{1}{1 - w}\sum_{n=0}^\infty \frac{(Q/w)^n}{(w Q; Q)_n} = \frac{1}{1 - w}\sum_{n=0}^\infty \frac{(w Q)^n (Q/w)^n Q^{n^2 - n}}{(w Q; Q)_n (Q/w; Q)_{n+1}} = \sum_{n=0}^\infty \frac{Q^{n^2 + n}}{(w; Q)_{n+1}(Q/w; Q)_{n+1}} = g_{3,1}(w; Q).$$
Since $g_{3,1}(w; Q)$ is manifestly invariant under $w \leftrightarrow Q/w$, it follows that $g_{3,3}(w; Q) = g_{3,3}(Q/w; Q)$.

**(b)** Using $(w^{-1}; Q^{-1})_{n+1} = (-1)^{n+1} w^{-(n+1)} Q^{-\binom{n+1}{2}} (w; Q)_{n+1}$ gives
$$g_{3,3}(w^{-1}; Q^{-1}) = \sum_{n=0}^\infty \frac{w^n Q^{-n}}{(w^{-1}; Q^{-1})_{n+1}} = \frac{-w}{1 - w} \sum_{n=0}^\infty \frac{(-1)^n w^{2n} Q^{\binom{n}{2}}}{(w Q; Q)_n}.$$
In (RF) with base $Q$, set $\tau = c/\alpha$ with $c \in \mathbb{C}$ fixed and let $\alpha \to \infty$: choosing $K$ with $|c|\,|Q|^K < \frac{1}{4}$, for $|\alpha| > 4|c|$ we have $|\tau - c Q^k| < \frac{1}{2}$ for all $k \ge K$, so $|(\alpha; Q)_n \tau^n| \le C \cdot 2^{-n}$ uniformly in $\alpha$, and dominated convergence passes $\alpha \to \infty$ termwise *[Check instance, 27 Dec 2026: the same bound dominates the right side of (RF), whose $n$-th term carries the extra factor $Q^{n^2-n}$ and $\alpha\tau = c$ fixed.]* to yield
$$\sum_{n=0}^\infty \frac{(-1)^n c^n Q^{\binom{n}{2}}}{(\beta; Q)_n} = \sum_{n=0}^\infty \frac{(-1)^n (c\beta)^n Q^{\frac{3n^2 - 3n}{2}} (c Q/\beta; Q)_n (1 - c Q^{2n})}{(\beta; Q)_n}. \tag{$\mathrm{RF}_\infty$}$$
Setting $\beta = w Q$ and $c = w^2$ gives $c Q/\beta = w$, $c\beta = w^3 Q$, $\frac{(w; Q)_n}{(w Q; Q)_n} = \frac{1 - w}{1 - w Q^n}$, and $\frac{1 - w^2 Q^{2n}}{1 - w Q^n} = 1 + w Q^n$, hence
$$\sum_{n=0}^\infty \frac{(-1)^n w^{2n} Q^{\binom{n}{2}}}{(w Q; Q)_n} = (1 - w)\sum_{n=0}^\infty (-1)^n w^{3n} Q^{\frac{3n^2 - n}{2}} (1 + w Q^n).$$
Multiplying by $\frac{-w}{1 - w}$ yields $g_{3,3}(w^{-1}; Q^{-1}) = \psi_1(w; Q)$.

**(c)** Termwise inversion of $(a; Q^{-1})_m = (-1)^m a^m Q^{-\binom{m}{2}} (a^{-1}; Q)_m$ gives
$$g_{3,1}(w^{-1}; Q^{-1}) = \sum_{n=0}^\infty \frac{Q^{n+1}}{(w; Q)_{n+1}(Q/w; Q)_{n+1}}, \qquad g_{3,2}(w^{-1}; Q^{-1}) = -w - \frac{w^2}{1 - w}\sum_{n=0}^\infty \frac{Q^n}{(w Q; Q)_n (Q/w; Q)_n}.$$
Define $T_n := \frac{w}{(w; Q)_n (Q/w; Q)_n}$ ($T_0 = w$, $\lim_{n \to \infty} T_n = \frac{w}{(w; Q)_\infty (Q/w; Q)_\infty}$). Then
$$\begin{aligned}
T_{n+1} - T_n &= \frac{w\bigl[1 - (1 - w Q^n)(1 - Q^{n+1}/w)\bigr]}{(w; Q)_{n+1}(Q/w; Q)_{n+1}}
= \frac{w^2 Q^n (1 - Q^{n+1}/w) + Q^{n+1}}{(w; Q)_{n+1}(Q/w; Q)_{n+1}} \\
&= \frac{w^2}{1 - w} \cdot \frac{Q^n}{(w Q; Q)_n (Q/w; Q)_n} + \frac{Q^{n+1}}{(w; Q)_{n+1}(Q/w; Q)_{n+1}}.
\end{aligned}$$
Summing over $n \ge 0$ gives $g_{3,1}(w^{-1}; Q^{-1}) - g_{3,2}(w^{-1}; Q^{-1}) = T_0 + \sum_{n=0}^\infty (T_{n+1} - T_n) = \lim_{n \to \infty} T_n = \frac{w}{(w; Q)_\infty (Q/w; Q)_\infty}$. Adding this $n = 0$ term to Bringmann–Folsom–Rhoades Theorem 3.2 (3.2) completes the sum to $\sum_{n=0}^\infty (-1)^n w^{2n} Q^{\binom{n}{2}}$. $\square$

---

**Theorem 331 (proved, given Lemma P405).** Let $\omega(q) = \sum_{n=0}^\infty \frac{q^{2n^2 + 2n}}{(q; q^2)_{n+1}^2}$ and $\omega^\star(q) := \sum_{n=0}^\infty \frac{q^n}{(q; q^2)_{n+1}}$. For all $|q| < 1$:
1. *(Own defining series of $\omega$ outside the disc.)*
   $$\omega(1/q) = \sum_{n=0}^\infty \frac{q^{2n+2}}{(q; q^2)_{n+1}^2} = -q\, W(q) + \frac{q}{(q; q^2)_\infty^2}\sum_{n=0}^\infty (-1)^n q^{n(n+1)}.$$
2. *(Second representation matching `v54` Theorem 36.)* $\omega^\star(q) = \omega(q)$ inside $|q| < 1$, its defining series converges absolutely for $|q| > 1$ as well, and
   $$\omega^\star(1/q) = -q\sum_{n=0}^\infty \frac{(-1)^n q^{n^2 + n}}{(q; q^2)_{n+1}} = -q\, W(q),$$
   matching the continued-law value $\omega^\circ = -Q\, W(Q)$ of `v54` Theorem 36 identically.

*Proof.* Set $w = q$ and $Q = q^2$ in Lemma P405 (so $Q/w = q$ and $|Q| < |w| < 1$). Then $g_{3,1}(q; q^2) = \omega(q)$ and $g_{3,3}(q; q^2) = \omega^\star(q)$, so Lemma P405 (a) gives $\omega^\star(q) = \omega(q)$ for $|q| < 1$. At $q \mapsto 1/q$,
$$\psi_1(q; q^2) = -q \sum_{n=0}^\infty (-1)^n q^{3n + 3n^2 - n}(1 + q^{2n+1}) = -q \sum_{n=0}^\infty (-1)^n q^{n(3n+2)}(1 + q^{2n+1}) = -q\, W(q).$$
Lemma P405 (b) gives $\omega^\star(1/q) = g_{3,3}(q^{-1}; q^{-2}) = -q\, W(q)$, and Lemma P405 (c) gives $\omega(1/q) = g_{3,1}(q^{-1}; q^{-2}) = -q\, W(q) + \frac{q}{(q; q^2)_\infty^2} \sum_{n=0}^\infty (-1)^n q^{2n + n(n-1)}$. $\square$

*Remark.* Theorem 331 (2) is the exact $\omega$-companion to `v54` §2's $f^\star$, and (1) is the exact $\omega$-companion to Ramanujan's $f(1/q) = 2\psi(q) - \frac{1}{(-q; q)_\infty^2}\sum_{n=0}^\infty (-1)^n q^{\binom{n+1}{2}}$ (Bringmann–Folsom–Rhoades Theorem 1.1). *[Check instance, 27 Dec 2026: the denominator is $(-q;q)_\infty^2$; the text had $(-q;q)_\infty$, which fails at $q^1$. The squared form holds to $q^{160}$ (`check_v286_opus.py`) and matches the $(q;q^2)_\infty^2$ of (1).]*

---

## 3. Explicit $q$-hypergeometric representations for $\chi_0, \chi_1$ and all ten fifth-order functions matching `v53` Theorem 35

For $a \in \{1, 2, 3, 4\}$, define
$$h_a(q) := q\, g_{3,3}(q^a; q^5) = \sum_{n=0}^\infty \frac{q^{(5-a)n + 1}}{(q^a; q^5)_{n+1}}, \qquad \widetilde{h}_a(q) := h_a(1/q) = \sum_{n=0}^\infty \frac{(-1)^{n+1} q^{\frac{5n^2 + (4a - 5)n + 2a - 2}{2}}}{(q^a; q^5)_{n+1}},$$
and set
$$J_0(q) := \widetilde{h}_4(q) - \widetilde{h}_1(q), \qquad J_1(q) := \widetilde{h}_3(q) - \widetilde{h}_2(q).$$
Note that every $h_a(q)$ and $\widetilde{h}_a(q)$ converges absolutely on **both** $|q| < 1$ and $|q| > 1$ (since $0 < a < 5$ and $0 < 5 - a < 5$): inside $|q| < 1$, the $n$-th term of $h_a(q)$ decays like $O(|q|^{(5-a)n})$ and that of $\widetilde{h}_a(q)$ like $O(|q|^{5n^2/2})$; outside $|q| > 1$ (putting $Q = 1/q$, $|Q| < 1$), $h_a(q) = \widetilde{h}_a(Q)$ and $\widetilde{h}_a(q) = h_a(Q)$, with the roles swapped.

**Theorem 332 (proved, given Lemma P405 and Andrews–Garvan 1989 with Hickerson 1988).**
1. *(Inside $|q| < 1$.)* $h_1(q) = h_4(q) = \Phi(q)$ and $h_2(q) = h_3(q) = \Psi(q)$.
2. *(Outside $|q| > 1$: sums give $-A$ and $-q B$.)* For $|q| < 1$,
   $$\widetilde{h}_1(q) + \widetilde{h}_4(q) = -A(q), \qquad \widetilde{h}_2(q) + \widetilde{h}_3(q) = -q\, B(q).$$
3. *(Differences give modular quotients inside and zero outside.)* For $|q| < 1$,
   $$J_0(q) = \frac{(q^2, q^3, q^5; q^5)_\infty}{(q, q^4; q^5)_\infty}, \qquad q^{-1} J_1(q) = \frac{(q, q^4, q^5; q^5)_\infty}{(q^2, q^3; q^5)_\infty},$$
   whereas for $|q| > 1$ (equivalently at $q \mapsto 1/q$ with $|q| < 1$),
   $$J_0(1/q) = h_4(q) - h_1(q) = 0, \qquad J_1(1/q) = h_3(q) - h_2(q) = 0.$$
4. *(Second representations $\chi_0^\star, \chi_1^\star$ matching `v53` Theorem 35 outside.)* Define
   $$\chi_0^\star(q) := 2 + \frac{3}{2}\bigl(h_1(q) + h_4(q)\bigr) - J_0(q)\,\mathcal{E}_5(1; q)\,\mathcal{E}_5(4; q), \qquad \chi_1^\star(q) := \frac{3}{2}\bigl(h_2(q) + h_3(q)\bigr) + q^{-1} J_1(q)\,\mathcal{E}_5(2; q)\,\mathcal{E}_5(3; q).$$
   Every constituent $q$-series converges absolutely on both $|q| < 1$ and $|q| > 1$. Inside $|q| < 1$, $\chi_0^\star(q) = \chi_0(q)$ and $\chi_1^\star(q) = \chi_1(q)$. Outside $|q| > 1$ (writing $Q = 1/q$, $|Q| < 1$),
   $$\chi_0^\star(q) = 2 - \frac{3}{2} A(Q), \qquad \chi_1^\star(q) = -\frac{3}{2} Q\, B(Q),$$
   matching the unique continued-law solution of `v53` Theorem 35 (i) identically.

*Proof.* **(1)** Apply Lemma P405 (a) with $Q = q^5$ and $w = q$ (so $Q/w = q^4$) resp. $w = q^2$ (so $Q/w = q^3$), and multiply by $q$: $h_1(q) = q\, g_{3,1}(q; q^5) = \Phi(q) = h_4(q)$ and $h_2(q) = q\, g_{3,1}(q^2; q^5) = \Psi(q) = h_3(q)$.

**(2)** Apply Lemma P405 (b) with $Q = q^5$ and $w = q^a$ ($a \in \{1, 2, 3, 4\}$) to $\widetilde{h}_a(q) = q^{-1} g_{3,3}(q^{-a}; q^{-5}) = q^{-1} \psi_1(q^a; q^5)$:
$$\widetilde{h}_a(q) = -q^{a-1}\sum_{n=0}^\infty (-1)^n q^{\frac{15 n^2 + (6a - 5)n}{2}} \bigl(1 + q^{5n + a}\bigr).$$
Evaluating the exponents explicitly for $a = 1, 4$ and $a = 2, 3$:
$$\begin{aligned}
\widetilde{h}_1(q) &= -\sum_{n=0}^\infty (-1)^n \left(q^{\frac{(30n+1)^2 - 1}{120}} + q^{\frac{(30n+11)^2 - 1}{120}}\right), &
\widetilde{h}_4(q) &= -\sum_{n=0}^\infty (-1)^n \left(q^{\frac{(30n+19)^2 - 1}{120}} + q^{\frac{(30n+29)^2 - 1}{120}}\right), \\
\widetilde{h}_2(q) &= -q\sum_{n=0}^\infty (-1)^n \left(q^{\frac{(30n+7)^2 - 49}{120}} + q^{\frac{(30n+17)^2 - 49}{120}}\right), &
\widetilde{h}_3(q) &= -q\sum_{n=0}^\infty (-1)^n \left(q^{\frac{(30n+13)^2 - 49}{120}} + q^{\frac{(30n+23)^2 - 49}{120}}\right).
\end{aligned}$$
Adding $\widetilde{h}_1 + \widetilde{h}_4$ covers all $m > 0$ with $\chi_A(m) \ne 0$ with sign $-\chi_A(m)$, giving $-A(q)$; adding $\widetilde{h}_2 + \widetilde{h}_3$ covers all $m > 0$ with $\chi_B(m) \ne 0$ with sign $-\chi_B(m)$, giving $-q\, B(q)$.

**(3)** In $J_0(q) = \widetilde{h}_4(q) - \widetilde{h}_1(q)$, substitute $n = -k - 1$ ($k \le -1$) in $\widetilde{h}_4$: since $30(-k-1) + 19 = -(30k + 11)$, $30(-k-1) + 29 = -(30k + 1)$, and $-(-1)^{-k-1} = +(-1)^k$, the $n \ge 0$ terms of $\widetilde{h}_4$ supply the exact $k \le -1$ half of the $-\widetilde{h}_1$ sum, combining into the bilateral series
$$J_0(q) = \sum_{n \in \mathbb{Z}} (-1)^n \left(q^{\frac{15n^2 + n}{2}} + q^{\frac{15n^2 + 11n + 2}{2}}\right) = \sum_{n \in \mathbb{Z}} (-1)^n \left(q^{\frac{15n^2 + n}{2}} + q^{\frac{15n^2 - 11n + 2}{2}}\right) = \sum_{n \in \mathbb{Z}} Q^{\frac{3n^2 - n}{2}}\bigl(z^{3n} - z^{-3n + 1}\bigr)\Big|_{Q = q^5,\; z = -q},$$
where we replaced $n \mapsto -n$ in the second sum. By Watson's quintuple product identity (classical; e.g. Carlitz–Subbarao 1972),
$$\sum_{n \in \mathbb{Z}} Q^{\frac{3n^2 - n}{2}}\bigl(z^{3n} - z^{-3n + 1}\bigr) = (Q; Q)_\infty (z; Q)_\infty (Q/z; Q)_\infty (Q z^2; Q^2)_\infty (Q/z^2; Q^2)_\infty.$$
At $Q = q^5, z = -q$, using $(-q, -q^4; q^5)_\infty = (q^2, q^8; q^{10})_\infty / (q, q^4; q^5)_\infty$ and $(q^2, q^3, q^7, q^8; q^{10})_\infty = (q^2, q^3; q^5)_\infty$ yields
$$J_0(q) = (q^5; q^5)_\infty \frac{(q^2, q^8; q^{10})_\infty}{(q, q^4; q^5)_\infty}(q^3, q^7; q^{10})_\infty = \frac{(q^2, q^3, q^5; q^5)_\infty}{(q, q^4; q^5)_\infty}.$$
Identically, substituting $n = -k - 1$ in $\widetilde{h}_3$ inside $q^{-1} J_1(q) = q^{-1}(\widetilde{h}_3(q) - \widetilde{h}_2(q))$ and then $n \mapsto -n$ in the second sum gives
$$q^{-1} J_1(q) = \sum_{n \in \mathbb{Z}} (-1)^n \left(q^{\frac{15n^2 + 7n}{2}} + q^{\frac{15n^2 - 17n + 4}{2}}\right) = \sum_{n \in \mathbb{Z}} Q^{\frac{3n^2 - n}{2}}\bigl(z^{3n} - z^{-3n + 1}\bigr)\Big|_{Q = q^5,\; z = -q^2},$$
which by Watson's quintuple product equals
$$q^{-1} J_1(q) = (q^5; q^5)_\infty \frac{(q^4, q^6; q^{10})_\infty}{(q^2, q^3; q^5)_\infty}(q, q^9; q^{10})_\infty = \frac{(q, q^4, q^5; q^5)_\infty}{(q^2, q^3; q^5)_\infty}.$$
At $q \mapsto 1/q$ ($|q| < 1$), $J_0(1/q) = h_4(q) - h_1(q) = 0$ and $J_1(1/q) = h_3(q) - h_2(q) = 0$ by part (1).

**(4)** Inside $|q| < 1$, part (1), part (3), and $\mathcal{E}_5(a; q) = (q^a; q^5)_\infty^{-1}$ give
$$\chi_0^\star(q) = 2 + 3\Phi(q) - \frac{(q^2, q^3, q^5; q^5)_\infty}{(q, q^4; q^5)_\infty^2}, \qquad \chi_1^\star(q) = 3\Psi(q) + \frac{(q, q^4, q^5; q^5)_\infty}{(q^2, q^3; q^5)_\infty^2},$$
which equal $\chi_0(q)$ and $\chi_1(q)$ by Hickerson's proof of the mock theta conjectures (Hickerson 1988, *Invent. Math.* 94, Theorem 1.0 / (0.1)–(0.10)). *[Check instance, 27 Dec 2026: the identities for χ₀, χ₁ in terms of Φ, Ψ are among Andrews–Garvan's ten identities (3.1)_R–(3.10)_R (*Ramanujan's "Lost" Notebook VI*, Adv. Math. 73 (1989)), which they reduced to the two mock theta conjectures; Hickerson proved those two, his (0.9), (0.10) (L18 reading; Hickerson's paper does not list the ten). Both identities hold here to q¹⁶⁰.]* Outside $|q| > 1$ (with $Q = 1/q$, $|Q| < 1$), every factor $\mathcal{E}_5(a; q) = (Q^{5-a}; Q^5)_\infty$ is finite and $J_0(q) = J_1(q) = 0$ by part (3), so the modular terms vanish identically and part (2) gives $\chi_0^\star(q) = 2 + \frac{3}{2}(\widetilde{h}_1(Q) + \widetilde{h}_4(Q)) = 2 - \frac{3}{2} A(Q)$ and $\chi_1^\star(q) = \frac{3}{2}(\widetilde{h}_2(Q) + \widetilde{h}_3(Q)) = -\frac{3}{2} Q\, B(Q)$. $\square$

---

**Corollary 155 (proved, given Theorem 332 and Andrews–Garvan 1989 with Hickerson 1988).** Put $H_0(q) := \frac{1}{2}(h_1(q) + h_4(q))$ and $H_1(q) := \frac{1}{2}(h_2(q) + h_3(q))$. For every one of Ramanujan's ten fifth-order mock theta functions $M$, the $q$-hypergeometric expression $M^\star(q)$ in the table below uses only $h_1, h_2, h_3, h_4$, $\widetilde{h}_1, \widetilde{h}_2, \widetilde{h}_3, \widetilde{h}_4$, and strictly interior Euler series $\mathcal{E}_m(a; q), \mathcal{E}_m^-(a; q)$ ($0 < a < m \in \{5, 10\}$); every constituent series converges absolutely on both $|q| < 1$ and $|q| > 1$; inside $|q| < 1$, $M^\star(q) = M(q)$ identically; and outside $|q| > 1$ ($Q = 1/q$, $|Q| < 1$), $M^\star(q)$ equals the continued-law value of `v53` Theorem 35 identically:

| Function $M(q)$ | Convergent-both-sides representation $M^\star(q)$ | Value on $|q| > 1$ ($Q = 1/q$) |
|---|---|---|
| $\chi_0(q)$ | $2 + 3 H_0(q) - J_0(q)\,\mathcal{E}_5(1; q)\,\mathcal{E}_5(4; q)$ | $2 - \frac{3}{2} A(Q)$ |
| $\chi_1(q)$ | $3 H_1(q) + q^{-1} J_1(q)\,\mathcal{E}_5(2; q)\,\mathcal{E}_5(3; q)$ | $-\frac{3}{2} Q\, B(Q)$ |
| $F_0(q)$ | $1 + H_0(q) - q^{-1} J_1(q^2)\,\mathcal{E}_{10}(2; q)\,\mathcal{E}_{10}(5; q)\,\mathcal{E}_{10}(8; q)$ | $1 - \frac{1}{2} A(Q)$ |
| $F_1(q)$ | $H_1(q) + J_0(q^2)\,\mathcal{E}_{10}(4; q)\,\mathcal{E}_{10}(5; q)\,\mathcal{E}_{10}(6; q)$ | $-\frac{1}{2} Q\, B(Q)$ |
| $\varphi_0(-q)$ | $-H_0(q) + J_0(q^2)\,\mathcal{E}_{10}^-(5; q)\,\mathcal{E}_{10}(2; q)\,\mathcal{E}_{10}(3; q)\,\mathcal{E}_{10}(7; q)\,\mathcal{E}_{10}(8; q)$ | $+\frac{1}{2} A(Q)$ |
| $\varphi_1(-q)$ | $q H_1(q) - q^{-1} J_1(q^2)\,\mathcal{E}_{10}^-(5; q)\,\mathcal{E}_{10}(1; q)\,\mathcal{E}_{10}(4; q)\,\mathcal{E}_{10}(6; q)\,\mathcal{E}_{10}(9; q)$ | $-\frac{1}{2} B(Q)$ |
| $\psi_0(q)$ | $H_0(q^2) + q J_0(q^2)\,\mathcal{E}_{10}^-(1; q)\,\mathcal{E}_{10}^-(9; q)\,\mathcal{E}_{10}(3; q)\,\mathcal{E}_{10}(4; q)\,\mathcal{E}_{10}(6; q)\,\mathcal{E}_{10}(7; q)$ | $-\frac{1}{2} A(Q^2)$ |
| $\psi_1(q)$ | $q H_1(q^2) + q^{-2} J_1(q^2)\,\mathcal{E}_{10}^-(3; q)\,\mathcal{E}_{10}^-(7; q)\,\mathcal{E}_{10}(1; q)\,\mathcal{E}_{10}(2; q)\,\mathcal{E}_{10}(8; q)\,\mathcal{E}_{10}(9; q)$ | $-\frac{1}{2} Q\, B(Q^2)$ |
| $f_0(q)$ | $-2 H_0(q^2) + q^{-2} J_1(q^2)\,\mathcal{E}_{10}^-(5; q)^2\,\mathcal{E}_{10}(1; q)\,\mathcal{E}_{10}(2; q)\,\mathcal{E}_{10}(8; q)\,\mathcal{E}_{10}(9; q)$ | $+A(Q^2)$ |
| $f_1(q)$ | $-2 q H_1(q^2) + J_0(q^2)\,\mathcal{E}_{10}^-(5; q)^2\,\mathcal{E}_{10}(3; q)\,\mathcal{E}_{10}(4; q)\,\mathcal{E}_{10}(6; q)\,\mathcal{E}_{10}(7; q)$ | $+Q\, B(Q^2)$ |

*Proof.* Inside $|q| < 1$, Theorem 332 (1) gives $H_0(q) = \Phi(q)$ and $H_1(q) = \Psi(q)$, while Theorem 332 (3) at $q$ and $q^2$ gives
$$J_0(q^2) = \frac{(q^4, q^6, q^{10}; q^{10})_\infty}{(q^2, q^8; q^{10})_\infty}, \qquad q^{-2} J_1(q^2) = \frac{(q^2, q^8, q^{10}; q^{10})_\infty}{(q^4, q^6; q^{10})_\infty}.$$
Multiplying by $\mathcal{E}_m(a; q) = (q^a; q^m)_\infty^{-1}$ and $\mathcal{E}_m^-(a; q) = (q^a; q^m)_\infty$ reproduces the ten modular-product remainders identically (Andrews–Garvan (3.1)_R–(3.10)_R; see the note in Theorem 332 (4)):
$$\begin{aligned}
F_0(q) - 1 &= \Phi(q) - q\frac{(q^{10}; q^{10})_\infty}{(q^4, q^5, q^6; q^{10})_\infty}, &
F_1(q) &= \Psi(q) + \frac{(q^{10}; q^{10})_\infty}{(q^2, q^5, q^8; q^{10})_\infty}, \\
\varphi_0(-q) &= -\Phi(q) + \frac{(q^4, q^5, q^6, q^{10}; q^{10})_\infty}{(q^2, q^2, q^3, q^7, q^8, q^8; q^{10})_\infty}, &
q^{-1}\varphi_1(-q) &= \Psi(q) - \frac{(q^2, q^5, q^8, q^{10}; q^{10})_\infty}{(q, q^4, q^4, q^6, q^6, q^9; q^{10})_\infty}, \\
\psi_0(q) &= \Phi(q^2) + q\frac{(q, q^9, q^{10}; q^{10})_\infty}{(q^2, q^3, q^7, q^8; q^{10})_\infty}, &
\psi_1(q) &= q\Psi(q^2) + \frac{(q^3, q^7, q^{10}; q^{10})_\infty}{(q, q^4, q^6, q^9; q^{10})_\infty}, \\
f_0(q) &= -2\Phi(q^2) + \frac{(q^5, q^5, q^{10}; q^{10})_\infty}{(q, q^4, q^6, q^9; q^{10})_\infty}, &
f_1(q) &= -2q\Psi(q^2) + \frac{(q^5, q^5, q^{10}; q^{10})_\infty}{(q^2, q^3, q^7, q^8; q^{10})_\infty},
\end{aligned}$$
so $M^\star(q) = M(q)$ on $|q| < 1$ by Andrews–Garvan's ten identities, proved through Hickerson (1988). *[Check instance, 27 Dec 2026: all ten rows match Ramanujan's defining series to q¹⁶⁰.]* Outside $|q| > 1$ ($Q = 1/q$, $|Q| < 1$), every Euler factor has $0 < a < m$ and therefore converges absolutely to $(Q^{m-a}; Q^m)_\infty^{\pm 1}$, while $J_0(q) = J_1(q) = J_0(q^2) = J_1(q^2) = 0$ by Theorem 332 (3). Thus every modular remainder vanishes identically on $|q| > 1$, and Theorem 332 (2) gives $H_0(q) = -\frac{1}{2} A(Q)$, $H_1(q) = -\frac{1}{2} Q B(Q)$, $H_0(q^2) = -\frac{1}{2} A(Q^2)$, and $q H_1(q^2) = Q^{-1}(-\frac{1}{2} Q^2 B(Q^2)) = -\frac{1}{2} Q B(Q^2)$ (and $q H_1(q) = Q^{-1}(-\frac{1}{2} Q B(Q)) = -\frac{1}{2} B(Q)$ for $\varphi_1(-q)$), yielding the third column verbatim. $\square$

*Remark (comparison with `v54` §0 item 4).* Why does $\chi_0(1/q) = 2 - A(q)$ differ from $\chi_0^\star(1/q) = 2 - \frac{3}{2} A(q)$? Inside $|q| < 1$, the defining series $\chi_0(q)$ is a *single* $q$-hypergeometric series, whereas Hickerson's modular remainder $R_{\chi_0}(q) = J_0(q)\,\mathcal{E}_5(1; q)\,\mathcal{E}_5(4; q)$ splits into a difference of two $g_{3,3}$ series at $1/q$ multiplied by Euler series. Any identity $M(q) = M^\star(q)$ inside $|q| < 1$ can be modified by adding any expression vanishing on $|q| < 1$ (such as $\lambda (h_4(q) - h_1(q))$) — indeed, $\chi_0^\star(q) + \lambda(h_4(q) - h_1(q))$ still equals $\chi_0(q)$ inside $|q| < 1$, while outside $|q| > 1$ it shifts by $\lambda J_0(Q)$, which is a **modular** (non-false-theta) quotient unless $\lambda = 0$. The symmetric average $H_0 = \frac{1}{2}(h_1 + h_4)$ is therefore the *unique* linear combination of $h_1, h_4$ whose outside value is pure false theta ($-\frac{1}{2} A(Q)$, zero modular contamination), explaining canonically why the continued S-law of `v53` Theorem 35 selects $\lambda = 0$. *[Check instance, 27 Dec 2026: a heuristic, not an explanation: the representations are built to reach the law's value, and the uniqueness holds only within the span of $h_1, h_4$. Other expressions that vanish inside the disc, e.g. $(h_4 - h_1)\,\mathcal{E}_5(1;q)\mathcal{E}_5(4;q)$, shift the outside value by other modular products. The law's value itself is fixed by the uniqueness in `v53` Theorem 35 (i), given (Q2).]*

---

## 4. Verification (`psi_star/v286/verify_v54_outside.py`, `psi_star/v286/run_log.txt`)

All 4 check groups pass in `45.89 s` (`python -u psi_star/v286/verify_v54_outside.py`):

| Check | Scope | Result |
|---|---|---|
| 1 | Lemma P404 (1) symbolic in $\mathbb{Z}[q]$ ($N \le 10$); Lemma P404 (2) $S_r = 1 - q^r, T_r = 1 - q$ ($r \le 5$, to $q^{60}$); Theorem 330 $\chi_0(1/q) = 2 - A(q)$, $\chi_1(1/q) = -q B(q)$, $f^\star = f$ | Exact (`0` diff to $q^{150}$) |
| 2 | Lemma P405 at 2 generic complex $(w, Q)$ (45 dps); Theorem 331 $\omega^\star = \omega$, $\omega^\star(1/q) = -q W(q)$, and $(q; q^2)_\infty^2(\omega(1/q) + q W(q)) = \sum (-1)^n q^{n^2+n+1}$ (to $q^{150}$ & at $q = 0.31 + 0.22i, 1/q$) | Exact to $q^{150}$; numerical err $\le 1.07 \times 10^{-45}$ (inside), $\le 7.43 \times 10^{-46}$ (outside) |
| 3 | Theorem 332 $h_a, \widetilde{h}_a$, quintuple product $J_0, q^{-1} J_1$, and $\chi_0^\star, \chi_1^\star$ (to $q^{119}$ & direct 45-dps sum at $q = 0.33 + 0.21i, 1/q$) | Exact to $q^{119}$; inside err $2.51 \times 10^{-45}$, outside err $3.73 \times 10^{-45}$ |
| 4 | Corollary 155: all 10 fifth-order representations $M^\star(q)$ vs defining Ramanujan series (exact to $q^{99}$ & at $q = 0.31 - 0.19i$) and vs every entry of `v53` Theorem 35 at $1/q$ | Exact to $q^{99}$; inside err $\le 9.76 \times 10^{-41}$, outside err $\le 9.55 \times 10^{-46}$ |

---

## 5. Status of `v54` §4 open items

- **`v54` §4 item 1** (proofs of $\chi_0(1/q) = 2 - A(q)$, $\chi_1(1/q) = -q B(q)$, $f^\star = f$): **resolved** (Lemma P404 and Theorem 330, self-contained).
- **`v54` §4 item 2 & `open-questions.md` line 27** (representations of $\chi_0, \chi_1$ and the other fifth-order functions through $g_3$ matching the continued law outside): **resolved** (Theorem 332 and Corollary 155, all ten fifth-order functions).
- **`v54` §4 item 4** ($\omega$ outside the unit disc): **resolved** (Lemma P405 and Theorem 331, both $\omega(1/q)$ and $\omega^\star(q) = g_{3,3}(q; q^2)$).
- **Still open in `v54` §4:** item 3 (orders 7 and 11 via Proposition P7) and the parts of item 5 not already settled by `v55`–`v67` and `v283`.
