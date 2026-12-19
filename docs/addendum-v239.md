# Mock theta search: addendum v239 (cyclotomic content of q-Padé approximants for G_a(z; Q): irrationality exponents of Cohen's σ*(1/b), Euler's (1/b; 1/b)_∞, and the ℚ(√2) Maass companions W₂(1/b) and L(1/b))

Session of 18 Dec 2026 (Antigravity / Gemini Neon with Mario Klingemann). After `addendum-v238.md`.

**Independent check** (Claude Opus, 18 Dec 2026, `psi_star/v239/check_v239.py`, output in `run_log_check_v239.txt`; 24 checks, all passed; separate code throughout, nothing from `cyclotomic_irrationality.py`, no sympy; exact integer polynomials with python-flint, exact rationals, mpmath for the sizes). Read line by line, no gap: **Lemma P320** (the q-difference equation; the reversal identities and the exponent sum j; the balanced ₃φ₂ and the q-Pfaff–Saalschütz evaluation; both ranges of m), **Lemma P321** (a) (the truncation in the localisation, the two congruences, Gauss's lemma), (b), (c), §3 (degrees, valuations, the positivity of the remainder, the jump sums of **Theorems 252** and **253**), **Lemma P322** (b) and **Theorem 254** steps 1–5. **Lemma P322** (a) (the degree cancellation) was read and its conclusion tested by the exact degrees, not redone line by line. Numerically: **Lemma P320** (a), (b) as 452 exact coefficient identities at four rational points (Q, a), M ≤ 6, coefficients up to 2M + 6 (v239: symbolically for M ≤ 3); the iteration (2.1) with my own recursion (my own signs), against ξ computed from the original series and products (Euler's product, Cohen's σ*, W₂ and L from their v206 definitions), at b = 2, 3 (and 10 for Euler's product); **Lemma P321** (a) and **Lemma P322** (b): every Φ_d^{N_d} and Φ_{2p}^{n₀(p)} divides B and A, for M up to 30 (Euler), 24 (σ*), 16 (W₂, L) (v239: M ≤ 10); gcd(B, A) = g_M exactly for Euler's product and σ* at every M tested, and for W₂ and L the gcd exceeds g_M⁽⁰⁾g_M⁽¹⁾ by cyclotomic factors only (of degrees 8, 26, 30, 48 and 4, 12, 20, 28 at M = 4, 8, 12, 16), in line with the sharper window of v240; the sizes: log_b|B(1/b)| and log_b|W_k R_M(z_k)| + E are constant in M to two decimals, so |W_k R_M(z_k)| = Θ(b^{−E}) as stated; the observed exponents 1 + log|q_M|/(−log|𝓛_M|) agree with those predicted from D, E and log_b g_M(b) at the same M (Euler's product at M = 30: 2.2474, 2.2487, 2.2493 at b = 2, 3, 10, still rising toward 2.2828; the distance is the O(log M/M) term); deg g_M/M² at M = 20000 by direct summation agrees with 9/8 − 15/(4π²), 9/4 − 811/(50π²), 4/3 − 80/(9π²) and 1 − 6/π² to 10⁻⁴, and the closed forms of the three exponents follow from them. A misprint: Observation M100 (c) prints 54π²/(21π² − 126) = 6.5585134045…; the value is 6.5585471059… (as v240 prints it). My slips: my first test asked that the observed exponents not fall below the limit, which is the wrong direction at finite M; it was replaced by the comparison with the predicted exponent at the same M, with tolerance 0.5/M (a first tolerance of 0.01 was too tight at M = 4); and a tolerance of 10⁻⁵ on D/M² at M = 10⁶ was too tight for the O(M) term (rerun at M = 10⁸). The literature status of Theorem 253 is as in the note below; this check does not change it.

**Read for soundness** (Claude Fable 5.2, 18 Dec 2026; the arguments were read, the script was not rerun and no second code was written): no gap found. By hand: Lemma P320 (a); the recursions for W, U, V in §2 from it, for a = 0 and a = −q^s; Lemma P321 (a) (the truncation, the three congruences, Gauss's lemma), (b), (c); the degrees D and valuations E of §3 and their difference (δk + 1)(M + 1); the positivity of every term of the remainder, which gives 𝓛_M ≠ 0 and its exact size; the three jump sums, redone from the definitions: 9/8 − 15/(4π²), 9/4 − 811/(50π²), and for Theorem 254 4/3 − 80/(9π²) and 1 − 6/π²; in Lemma P322 the recurrence of step 4, the degree count that ends in −t(s − 2), the degrees of e_j, and all of (b) (which factors 1 + q^N and 1 − q^{2k} contain Φ_{2p}); the identification of L(q); E_s − D_s = 2M + 4 − s, so that μ ≤ 6/C_tot. Read, not redone: the q-Pfaff–Saalschütz step of Lemma P320 (b) (checked there symbolically for M ≤ 3 only, and by the exact polynomials of Checks 3, 4 for M ≤ 10); steps 2 and 3 of Lemma P322 (a); Heine's transformation for W₂. Literature, from one web search and two pages seen through a summarising reader on 18 Dec 2026, so to be confirmed by reading: (1) for Euler's product the bound to beat is 7/3: Bundschuh's exponent for the q-exponential function at rational points, made explicit by L. Leinonen, M. Leinonen and T. Matala-aho, *On approximation measures of q-exponential function*, arXiv:1412.4115, whose abstract gives 7/3 and, for approximations restricted to rationals of a special shape, 2 + 1/(3 + 2√3) = 2.1547…; a survey of Bundschuh mentions 13/6 for the product with the other sign, ∏(1 + q^{−j}); and a paper of 2023 in the Ramanujan Journal (doi:10.1007/s11139-023-00776-4) treats restricted approximations of Euler's product. Theorem 253 has 2.2828 < 7/3, without restriction; if no sharper unrestricted bound exists, this improves a bound of 1970 (Bundschuh, Invent. Math. 9, as cited by Matala-aho and Väänänen, who confirm 7/3 as the known exponent in 2000), which is the reason to have it checked with particular care. (2) J. Koizumi and A. Yokoi, *Apéry-type approximations and irrationality measures for certain q-series*, arXiv:2608.26918 (28 Aug 2026), prove μ(ψ(1/x)) ≤ 18/7 for ψ(q) = Σ q^{n(n+1)/2} (Bundschuh 1974: (3 + √5)/2) and two further bounds; they do not treat σ, σ\*, Euler's product, W₂ or L. (1a) Added after reading arXiv:1412.4115 in full, 18 Dec 2026: its Theorem 1 is the exponent 7/3 for E_q(t) = ∏ 1/(1 − q^k t) with explicit constants, and the text calls 7/3 for ∏(1 − d^{−k}) "a record holding result proved already by Bundschuh" (Invent. Math. 9, 1969/1970); the 2.1547… is only for approximations d^s/N with a power of d as numerator and is not an irrationality exponent. So in December 2014 the record was 7/3, and Theorem 253 is below it; and L. Leinonen and M. Leinonen (Ramanujan J. 63 (2024) 1–12, accepted in July 2023; read in full on 18 Dec 2026) write of Bundschuh's 7/3 for Euler's product: "This is still the best known upper bound". So 7/3 stood in 2023; only the time since then is unchecked. (1b) How close the preprint named at the head is: going by the notes on it in `docs/library.md` (it was not read for this note), its Theorem 1.1 for σ(1/b) uses the same series Σ (q; q)_n zⁿ at z = −q, the same k = 3M/2 and the same divisibility lemma, with the constant (41/8)/(3/2 + C\*); Theorem 253 is the same argument at z = +q, where all cyclotomic indices contribute. So Theorem 253 is new against the published literature and a close variant of that preprint; the preprint and its reference [7] (hexagon:2612.01210, on theta values) were then looked at through a page reader and the Hexagon API: neither has Euler's product or the point z = +q (details in `docs/library.md`). (2a) Added after reading Matala-aho and Väänänen (Ramanujan J. 4 (2000) 13–28) in full, 18 Dec 2026: the Padé approximants of Lemma P320 and the iteration of §2 are theirs (Lemma 1 and §4), and their Theorem 1 already gives 2 + √2 for σ\*(1/b) and σ(1/b) (case 5) and 7/3 for Euler's product (case 3); the note on novelty at the head was corrected in place. What this addendum adds to their method is the division by the common cyclotomic factor, and the cases W₂, L. (3) Credit: products of cyclotomic polynomials as the arithmetic gain in q-approximations are older than the preprint named above (Koizumi–Yokoi use them; from memory, so do Zudilin and Matala-aho, Väänänen and Zudilin for q-logarithms and q-zeta values); what that preprint and this addendum add is where the common factors sit for these Padé families.

Motivation and credit. Prompted by reading S. Krisman, *Cyclotomic content of q-Padé approximants and the irrationality exponents of Ramanujan's σ(1/b) and of the mock theta value f(1/b)* (`hexagon:2612.01216v1`, logged in `docs/library.md`), we probed our project's $q$-series for cyclotomic content in accelerated $q$-Padé and Hermite–Padé approximants. Krisman's method — dividing accelerated explicit $q$-Padé approximants by large common products of cyclotomic polynomials $\Phi_d(q)$ — extends uniformly to the one-parameter first-order Heine family

    G_a(z; Q) := Σ_{n ≥ 0} ((Q; Q)_n / (a; Q)_n) z^n,

which specializes to four series tied to our census and Maass-form work (`v101`, `v206`):

1. **Cohen's $\sigma^*(1/b)$** (`v101`, `v206`): $\sigma^*(q) = 2 \sum_{n \ge 1} \frac{(-1)^n q^{n^2}}{(q; q^2)_n} = -2q \, G_0(q; q^2)$.
2. **Euler's infinite product $(1/b; 1/b)_\infty$**: $(q; q)_\infty = 1 - q \, G_0(q; q)$.
3. **Corson–Favero–Liesinger–Zubairy's $W_2(1/b)$** (`v206`, $\mathbb{Q}(\sqrt{2})$ Maass-form companion): $W_2(q) = \sum_{n \ge 1} \frac{(-1; q^2)_n (-q)^n}{(q; q^2)_n} = \frac{-2q}{1+q} \, G_{-q^3}(q; q^2)$.
4. **Li–Ngo–Rhoades's $L(1/b)$** (`v206`, $\mathbb{Q}(\sqrt{2})$ Maass-form companion): $L(q) = \sum_{n \ge 1} \frac{(q^2; q^2)_{n-1} q^n}{(-q^2; q^2)_n} = \frac{q}{1+q^2} \, G_{-q^4}(q; q^2)$.

By contrast, a systematic probe of our core second-order families ($F(z; q)$, BLR $\mathfrak{F}(z, q; q)$, fifth-order $f_0(z; q)$, and $\mathcal{O}(z; q)$) via Type I Hermite–Padé approximants finds **zero cyclotomic content** (Observation M100).

**Literature note on novelty.** The cyclotomic-content mechanism (post-acceleration divisibility modulo $\Phi_d^N$, and pre-acceleration window products) is due to S. Krisman (`hexagon:2612.01216v1`), who proved $\mu(\sigma(1/b)) \le 2.842035\ldots$ and $\mu(f(1/b)) \le 3$ (the latter using a $3\times 2$ window mechanism). What is new here is:
- **not new** (corrected on 18 Dec 2026 after reading T. Matala-aho and K. Väänänen, *On Diophantine approximations of mock theta functions of third order*, Ramanujan J. 4 (2000), 13–28, in full): the diagonal Padé approximants of Lemma P320 and their remainder are Lemma 1 of that paper (from Matala-aho's thesis of 1991) for the general series $F(a, b, c, d; q; z) = \sum (b, a)_n z^n / (d, c)_n$, of which $G_a(z; Q)$ is the case $F(Q, 1, a, 1; Q; z)$ (our $e_j$ is theirs times $(a; Q)_M$); and the iteration of the $q$-difference equation in §2 is their "improved approximations" (§4 there, after P. Borwein). Their Theorem 1 gives, without any division by cyclotomic factors, the exponent $2 + \sqrt{2} = 3.4142\ldots$ for every value of $\sum (a; q)_n z^n$ under mild conditions (their case 5), which contains $G_0(z; Q)$ and so $\sigma^*(1/b)$ and Ramanujan's $\sigma(1/b)$; and $7/3$ for the $q$-exponential function (their case 3, due to Bundschuh, Invent. Math. 9 (1970)), which contains Euler's product. $G_a$ with $a = -q^s$ ($W_2$, $L$) is not among their five cases. What remains ours in Lemma P320 is the proof by $q$-Pfaff–Saalschütz, and the degree-cancellation for $a = -q^s$ (Lemma P322);
- the **double disjoint cyclotomic content** $g_M^{(0)} \cdot g_M^{(1)}$ for $W_2(1/b)$ and $L(1/b)$ (Theorem 254), where unreduced $q$-Padé approximants have $\beta = 0$ and **cannot even prove irrationality**, while combining the pre-acceleration window divisor $g_M^{(0)}$ (even cyclotomic indices) with the post-acceleration congruence divisor $g_M^{(1)}$ (odd cyclotomic indices) rescues both irrationality and an explicit irrationality exponent $\frac{54\pi^2}{21\pi^2 - 134} = 7.2747\ldots$;
- the explicit closed-form rational-in-$\pi^2$ bound $\mu(\sigma^*(1/b)) \le \frac{1025\pi^2}{525\pi^2 - 1622} = 2.842035\ldots$ (Theorem 252, matching Krisman's numerical bound for $\sigma(1/b)$ while simplifying the constant completely out of trigamma functions);
- the self-contained specialization $\mu((1/b; 1/b)_\infty) \le \frac{41\pi^2}{21\pi^2 - 30} = 2.282804\ldots$ (Theorem 253). *Caveat:* irrationality of $(1/b; 1/b)_\infty$ is classical (P. Borwein, 1992), and prior irrationality-measure bounds for $(1/b; 1/b)_\infty$ — including Bundschuh–Väänänen and Krisman's cited preprint `[7]` (which we have not read) — must be checked before claiming novelty on Theorem 253. For $\sigma^*(1/b)$ the earlier exponent is $2 + \sqrt{2}$ (case 5 of Matala-aho–Väänänen, as above; the function is not named there), so Theorem 252 improves it to $2.8420\ldots$; for Euler's product Theorem 253 has $2.2828\ldots$ against $7/3$. For Euler's product the comparison is with the state of July 2023 (Leinonen–Leinonen, Ramanujan J. 63 (2024): $7/3$ "is still the best known upper bound"); for $\sigma^*$ with the state of 2000, later work has not been searched. We have not found prior results for $W_2(1/b)$ or $L(1/b)$.

All five verification checks are in `psi_star/v239/cyclotomic_irrationality.py` (output in `psi_star/v239/run_log.txt`, 9.81 s, all passed).

Labels: **proved** (a complete self-contained proof is written here), **classical**, **verified**.

Notation. For $|Q| < 1$ and $n \ge 0$, $(x; Q)_n := \prod_{i=0}^{n-1}(1 - x Q^i)$, $\begin{bmatrix}n \\ j\end{bmatrix}_Q := \frac{(Q; Q)_n}{(Q; Q)_j (Q; Q)_{n-j}}$, and $\Phi_d(q) \in \mathbb{Z}[q]$ is the $d$-th cyclotomic polynomial of degree $\varphi(d)$. For a real number $\xi \notin \mathbb{Q}$, its irrationality exponent is
$$\mu(\xi) := \sup\bigl\{\mu \in \mathbb{R} : |\xi - p/q| < q^{-\mu} \text{ has infinitely many solutions } (p, q) \in \mathbb{Z} \times \mathbb{Z}_{>0}\bigr\} \ge 2.$$
Note that if $\xi' = r_1 + r_2 \xi$ with $r_1, r_2 \in \mathbb{Q}$, $r_2 \neq 0$, then $\mu(\xi') = \mu(\xi)$.

---

## 0. Summary

1. **Master diagonal Padé family for $G_a(z; Q)$ (Lemma P320; proved; §1).** The series $G_a(z; Q) = \sum_{n \ge 0} \frac{(Q; Q)_n}{(a; Q)_n} z^n$ satisfies $(1 - z) G_a(z; Q) = (1 - a/Q) + (a/Q - Qz) G_a(Qz; Q)$ and admits explicit degree-$(M, M)$ Padé polynomials $Q_M(z), P_M(z) \in \mathbb{Z}[a, Q][z]$ with closed-form remainder $Q_M(z) G_a(z; Q) - P_M(z) = \sum_{m \ge 2M+1} r_m^{\mathrm{full}} z^m$ proved directly from the balanced ${}_3\phi_2$ $q$-Pfaff–Saalschütz identity.

2. **Unified post-acceleration cyclotomic divisibility & irrationality-measure framework (Lemma P321; proved; §2).** For $Q = q^\delta$ ($\delta \in \{1, 2\}$), $z_i = q^{\delta i + 1}$, and $a \in \{0\} \cup \{-q^s : s \ge 3\}$, iterating the $q$-difference equation $k$ times produces integer polynomials $B_{M, k}(q), A_{M, k}(q) \in \mathbb{Z}[q]$ with $B_{M, k} G_a(q; Q) - A_{M, k} = W_k R_M(z_k)$. By a finite-truncation congruence in the localization $\mathbb{Q}[q]_{(\Phi_d)}$ and Gauss's lemma, $\Phi_d(q)^{N_d}$ divides both $B_{M, k}(q)$ and $A_{M, k}(q)$ in $\mathbb{Z}[q]$ for every $d \ge 1$ (when $\delta = 1, a = 0$) or every odd $d \ge 1$ (when $\delta = 2$), where $N_d = \min(\lfloor(M+1)/d\rfloor + \lfloor M/d\rfloor, \nu_d(k))$. Together with the standard irrationality-exponent criterion (proved in full in §2) and the Möbius estimate $\log_b |\Phi_d(b)| = \varphi(d) + O_b(1)$, every common cyclotomic divisor $g_M(q)$ directly lowers $\mu(\xi)$.

3. **Sharp exponents for $\sigma^*(1/b)$ and $(1/b; 1/b)_\infty$ (Theorems 252–253; proved; §3).** Specializing $a = 0$ at $k = \lfloor 3M/2 \rfloor$ gives exact closed-form rational-in-$\pi^2$ bounds for every integer $b \ge 2$:
   - **Theorem 252:** $\mu\bigl(\sigma^*(1/b)\bigr) \le \frac{1025\pi^2}{525\pi^2 - 1622} = 2.8420351911735514\ldots$ (from odd-$d$ cyclotomic content, exact $\gcd(B, A) = g_M$ verified for $M \le 10$).
   - **Theorem 253:** $\mu\bigl((1/b; 1/b)_\infty\bigr) \le \frac{41\pi^2}{21\pi^2 - 30} = 2.2828044509431810\ldots$ (from all-$d$ cyclotomic content, exact $\gcd(B, A) = g_M$ verified for $M \le 10$).

4. **Degree cancellation, double disjoint cyclotomic content, and the $\mathbb{Q}(\sqrt{2})$ Maass companions $W_2(1/b)$ and $L(1/b)$ (Lemma P322, Theorem 254; proved; §4).** For $a = -q^s$ ($s \in \{3, 4\}$) and $Q = q^2$ at $k = M$:
   - A naive termwise degree estimate on $p_m$ fails by $M^2$; Lemma P322 proves the sharp bound $\deg_q(p_m) \le 4M^2 + 2(s-1)M - m(m + s - 1)$ via the $q$-binomial expansion in $a$, a palindromic functional equation $S_{M, m}(r)\big|_{Q \mapsto Q^{-1}} = (-1)^m Q^{-\binom{m+1}{2}} S_{M, m}(2M - m - r)$, and downward induction from $m = M$, yielding $\deg_q(B_{M, M}), \deg_q(A_{M, M}) \le D_s(M) := 6M^2 + (s+2)M + (s-3)$.
   - Since $v_q(W_M R_M(z_M)) = 6M^2 + (s+4)M + 1$, the unreduced Padé remainder exponent equals $D_s(M) + O(M)$, so $\beta_{\mathrm{unred}} = 0$ (unreduced Padé cannot even prove irrationality).
   - However, $B_{M, M}$ and $A_{M, M}$ share **two coprime cyclotomic divisors**: a pre-acceleration window divisor $g_M^{(0)}$ supported on even indices ($2r$ with $r$ odd for $W_2$; $2e$ with $e$ even for $L$) with $\deg(g_M^{(0)}) \sim (\frac{4}{3} - \frac{80}{9\pi^2}) M^2$, and the post-acceleration odd-$d$ congruence divisor $g_M^{(1)}$ from Lemma P321 with $\deg(g_M^{(1)}) \sim (1 - \frac{6}{\pi^2}) M^2$. Their product saves $C_{\mathrm{tot}} = \frac{7}{3} - \frac{134}{9\pi^2} = 0.824773\ldots$, proving both irrationality and
     $$\mu\bigl(W_2(1/b)\bigr) \le \frac{54\pi^2}{21\pi^2 - 134} = 7.2747246211910455\ldots, \qquad \mu\bigl(L(1/b)\bigr) \le \frac{54\pi^2}{21\pi^2 - 134} = 7.2747246211910455\ldots$$

5. **Negative probe on core second-order families and sharper observed window bound (Observation M100; verified; §5).** First-order Heine search (16 series, 48 candidates) finds no additional hits among $\psi_1, \psi_0, \psi_1^*, \psi_0^*, F_1(1,1), F_3(1,1), f_0, f_1, f_0^*, \mathcal{O}(\pm q), R_G, R_0$. Second-order Type I Hermite–Padé approximants ($P_0 + P_1 Y(z) + P_2 Y(qz) = O(z^{3M+2})$) yield zero cyclotomic content (`cyc = 0`) for $F(z; q)$ ($z = \pm 1$), BLR $\mathfrak{F}(z, q; q)$, $f_0(z; q)$, and $\mathcal{O}(z; q)$. Separately, for $W_2$ and $L$, every $M \le 35$ satisfies the stronger window bound $v_{\Phi_{2p}} \ge \max(\lfloor M/p\rfloor, \lfloor 2M/p\rfloor - 1)$ (0 failures), which if proved would sharpen $7.2747\ldots$ to $\frac{54\pi^2}{21\pi^2 - 126} = 6.5585\ldots$.

---

## 1. Master diagonal Padé approximants for $G_a(z; Q)$

**Lemma P320 (proved).** Let $G_a(z; Q) := \sum_{n \ge 0} \frac{(Q; Q)_n}{(a; Q)_n} z^n$ as a formal power series in $z$ over $\mathbb{Q}(a, Q)$.

(a) *(First-order $q$-difference equation.)* $G_a(z; Q)$ satisfies
$$(1 - z) G_a(z; Q) = \left(1 - \frac{a}{Q}\right) + \left(\frac{a}{Q} - Qz\right) G_a(Qz; Q).$$

(b) *(Closed-form diagonal Padé approximants.)* For every integer $M \ge 1$, define $Q_M(z) := \sum_{j=0}^M e_j z^j$ and $P_M(z) := \sum_{m=0}^M p_m z^m$ in $\mathbb{Z}[a, Q][z]$ by
$$e_j := (-1)^j \begin{bmatrix}M \\ j\end{bmatrix}_Q Q^{\binom{j}{2}} (Q^{M+2-j}; Q)_j (a; Q)_{2M - j} \qquad (0 \le j \le M),$$
$$p_m := \sum_{j=0}^m (-1)^j \begin{bmatrix}M \\ j\end{bmatrix}_Q Q^{\binom{j}{2}} (Q^{M+2-j}; Q)_j (Q; Q)_{m-j} (a Q^{m-j}; Q)_{2M - m} \qquad (0 \le m \le M).$$
Then $Q_M(z) G_a(z; Q) - P_M(z) = \sum_{m \ge 2M+1} r_m^{\mathrm{full}} z^m$, where for every $m \ge 2M + 1$,
$$r_m^{\mathrm{full}} = Q^{M(M+1)-1}(Q - a) \, \frac{(Q; Q)_{m-M} (Q; Q)_{m-M-1}}{(Q; Q)_{m-2M-1}} \cdot \frac{(a; Q)_{M-1}}{(a Q^M; Q)_{m-M}},$$
and $r_m^{\mathrm{full}} = 0$ for all $M + 1 \le m \le 2M$.

*Proof.*
(a) Write $c_n := (Q; Q)_n / (a; Q)_n$ ($c_0 = 1$). At $z^0$ the equation reads $1 = (1 - a/Q) + a/Q$. For $n \ge 1$, the coefficient of $z^n$ on the left is $c_n - c_{n-1}$, and on the right is $(a/Q) Q^n c_n - Q \cdot Q^{n-1} c_{n-1} = a Q^{n-1} c_n - Q^n c_{n-1}$. Their difference is $(1 - a Q^{n-1}) c_n - (1 - Q^n) c_{n-1} = 0$, since $c_n / c_{n-1} = (1 - Q^n) / (1 - a Q^{n-1})$.

(b) For $0 \le m \le M$, the coefficient of $z^m$ in $Q_M(z) G_a(z; Q)$ is $\sum_{j=0}^m e_j c_{m-j} = p_m$ because $(a; Q)_{2M - j} / (a; Q)_{m - j} = (a Q^{m-j}; Q)_{2M - m}$ (as $2M - j \ge m - j$). Hence $[z^m](Q_M(z) G_a(z; Q) - P_M(z)) = 0$ for $0 \le m \le M$.

For any $m \ge M + 1$, let $r_m^{\mathrm{full}} := [z^m](Q_M(z) G_a(z; Q)) = \sum_{j=0}^M e_j c_{m-j}$. Using the reversal identities
$$\begin{bmatrix}M \\ j\end{bmatrix}_Q = (-1)^j Q^{Mj - \binom{j}{2}} \frac{(Q^{-M}; Q)_j}{(Q; Q)_j}, \qquad (Q^{M+2-j}; Q)_j = (-1)^j Q^{(M+2)j - \binom{j+1}{2}} (Q^{-M-1}; Q)_j,$$
$$\frac{(Q; Q)_{m-j}}{(Q; Q)_m} = \frac{(-1)^j Q^{-mj + \binom{j}{2}}}{(Q^{-m}; Q)_j}, \qquad \frac{(a; Q)_{2M - j}}{(a; Q)_{2M}} = \frac{(-a)^{-j} Q^{-2Mj + \binom{j+1}{2}}}{(Q^{1-2M}/a; Q)_j}, \qquad \frac{(a; Q)_m}{(a; Q)_{m-j}} = (-a)^j Q^{mj - \binom{j+1}{2}} (Q^{1-m}/a; Q)_j,$$
the signs and powers of $a$ cancel identically, and the total power of $Q$ in the $j$-th ratio is
$$\binom{j}{2} + \left(Mj - \binom{j}{2}\right) + \left((M+2)j - \binom{j+1}{2}\right) + \left(-mj + \binom{j}{2}\right) + \left(-2Mj + \binom{j+1}{2}\right) + \left(mj - \binom{j+1}{2}\right) = j$$
(using $\binom{j}{2} - \binom{j+1}{2} = -j$). Thus, setting $T_0 := (a; Q)_{2M} \frac{(Q; Q)_m}{(a; Q)_m}$, we obtain a balanced terminating ${}_3\phi_2$:
$$r_m^{\mathrm{full}} = T_0 \sum_{j=0}^M \frac{(Q^{-M}; Q)_j (Q^{-M-1}; Q)_j (Q^{1-m}/a; Q)_j}{(Q; Q)_j (Q^{-m}; Q)_j (Q^{1-2M}/a; Q)_j} Q^j = T_0 \, {}_3\phi_2\left[\begin{matrix} Q^{-M-1}, \; Q^{1-m}/a, \; Q^{-M} \\ Q^{-m}, \; Q^{1-2M}/a \end{matrix}; Q, \; Q\right].$$
Set $A = Q^{-M-1}$, $B = Q^{1-m}/a$, $C = Q^{-m}$; then $AB Q^{1-M} / C = Q^{1-2M}/a$, so the sum is balanced. By the classical $q$-Pfaff–Saalschütz formula (Gasper–Rahman, *Basic Hypergeometric Series*, eq. (II.12)):
$$r_m^{\mathrm{full}} = T_0 \, \frac{(C/A; Q)_M (C/B; Q)_M}{(C; Q)_M (C/(AB); Q)_M} = (a; Q)_{2M} \frac{(Q; Q)_m}{(a; Q)_m} \cdot \frac{(Q^{M+1-m}; Q)_M (a Q^{-1}; Q)_M}{(Q^{-m}; Q)_M (a Q^M; Q)_M}.$$
- If $M + 1 \le m \le 2M$, then $1 - M \le M + 1 - m \le 0$, so $(Q^{M+1-m}; Q)_M$ contains the factor $(1 - Q^0) = 0$, while the denominator $(Q^{-m}; Q)_M$ has no zero factor (as $m > M$). Hence $r_m^{\mathrm{full}} = 0$ for $M + 1 \le m \le 2M$.
- If $m \ge 2M + 1$, write $(Q^{M+1-m}; Q)_M = (-1)^M Q^{(M+1-m)M + \binom{M}{2}} \frac{(Q; Q)_{m-M-1}}{(Q; Q)_{m-2M-1}}$ and $(Q^{-m}; Q)_M = (-1)^M Q^{-mM + \binom{M}{2}} \frac{(Q; Q)_m}{(Q; Q)_{m-M}}$; the $(-1)^M$, $Q^{-mM + \binom{M}{2}}$, and $(Q; Q)_m$ cancel, leaving $Q^{M(M+1)}$. Meanwhile $(a Q^{-1}; Q)_M = (1 - a Q^{-1})(a; Q)_{M-1} = Q^{-1}(Q - a)(a; Q)_{M-1}$, and $\frac{(a; Q)_{2M}}{(a; Q)_m (a Q^M; Q)_M} = \frac{(a; Q)_M}{(a; Q)_m} = \frac{1}{(a Q^M; Q)_{m-M}}$ (since $(a; Q)_{2M} = (a; Q)_M (a Q^M; Q)_M$ and $m > M$). Multiplying yields the stated formula. $\square$

---

## 2. Unified post-acceleration cyclotomic divisibility and irrationality-measure framework

Let $\delta \in \{1, 2\}$, $Q = q^\delta$, $z_i := q^{\delta i + 1}$ ($i \ge 0$), and $a \in \{0\} \cup \{-q^s : s \ge 3\}$. Define polynomials $W_k, U_k, V_k \in \mathbb{Z}[q]$ recursively by $W_0 = 1$, $U_0 = 0$, $V_0 = 1$, and for $i = 0, 1, \dots, k - 1$:
- when $a = 0$:
  $$W_{i+1} = q^{\delta(i+1)+1} W_i, \qquad U_{i+1} = W_i - (1 - q^{\delta i + 1}) U_i, \qquad V_{i+1} = -(1 - q^{\delta i + 1}) V_i;$$
- when $a = -q^s$ ($s \ge 3$, $\delta = 2$):
  $$W_{i+1} = (-q^{s-2} - q^{2i+3}) W_i, \qquad U_{i+1} = -(1 + q^{s-2}) W_i + (1 - q^{2i+1}) U_i, \qquad V_{i+1} = (1 - q^{2i+1}) V_i.$$

In both cases, iterating Lemma P320(a) from $z_0 = q$ to $z_k = q^{\delta k + 1}$ yields the identity of formal power series
$$W_k(q) G_a(z_k; Q) = U_k(q) + V_k(q) G_a(q; Q),$$
with $V_k(q) = (\pm 1)^k \prod_{i=0}^{k-1}(1 - q^{\delta i + 1})$. Setting
$$B_{M, k}(q) := Q_M(z_k) V_k(q) \in \mathbb{Z}[q], \qquad A_{M, k}(q) := W_k(q) P_M(z_k) - Q_M(z_k) U_k(q) \in \mathbb{Z}[q],$$
and $R_M(z) := Q_M(z) G_a(z; Q) - P_M(z) = \sum_{m \ge 2M+1} r_m^{\mathrm{full}} z^m$, we obtain
$$B_{M, k}(q) G_a(q; Q) - A_{M, k}(q) = W_k(q) R_M(z_k). \tag{2.1}$$

**Lemma P321 (proved, given Lemma P320).**

(a) *(Post-acceleration cyclotomic divisibility.)* Let $M, k \ge 1$ and let $d \ge 1$ be any integer if $(\delta, a) = (1, 0)$, or any **odd** integer if $\delta = 2$ and $a \in \{0\} \cup \{-q^s : s \ge 3\}$. Set
$$\nu_d(k) := \#\{0 \le i \le k - 1 : d \mid (\delta i + 1)\} = \begin{cases} \lfloor k / d \rfloor & (\delta = 1), \\ \lfloor k / d + \tfrac{1}{2} \rfloor & (\delta = 2, \; d \text{ odd}), \end{cases}$$
and $N_d := \min\bigl(\lfloor(M+1)/d\rfloor + \lfloor M/d\rfloor, \; \nu_d(k)\bigr)$. Then $\Phi_d(q)^{N_d}$ divides both $B_{M, k}(q)$ and $A_{M, k}(q)$ in $\mathbb{Z}[q]$.

(b) *(Cyclotomic evaluation asymptotic.)* For any integer $b \ge 2$ and any product $g(q) = \prod_{d \ge 1} \Phi_d(q)^{n_d}$ with $n_d \ge 0$ finitely supported,
$$\bigl|\log_b |g(b)| - \deg(g)\bigr| \le C_b \sum_{d \ge 1} n_d, \qquad C_b := \sum_{m=1}^\infty \bigl|\log_b(1 - b^{-m})\bigr| < \infty.$$

(c) *(Irrationality-exponent criterion.)* Let $\xi \in \mathbb{R}$, let $(a_M)_{M \ge 1}$ be a sequence of positive reals with $a_M \to \infty$ and $a_M / a_{M-1} \to 1$, and let $(p_M, q_M) \in \mathbb{Z}^2$ satisfy $\mathcal{L}_M := q_M \xi - p_M \neq 0$ for all large $M$,
$$\limsup_{M \to \infty} \frac{\log \max(1, |q_M|)}{a_M} \le \alpha, \qquad \lim_{M \to \infty} \frac{-\log |\mathcal{L}_M|}{a_M} = \beta > 0,$$
with $\alpha \ge 0$. Then $\xi \notin \mathbb{Q}$ and $\mu(\xi) \le 1 + \alpha / \beta$.

*Proof.*
(a) If $N_d = 0$ there is nothing to prove; assume $N_d \ge 1$.
First, since $\Phi_d(q) \mid (1 - q^n)$ whenever $d \mid n$, the product $V_k(q) = (\pm 1)^k \prod_{i=0}^{k-1}(1 - q^{\delta i + 1})$ is divisible by $\Phi_d(q)^{\nu_d(k)}$ in $\mathbb{Z}[q]$. Since $\nu_d(k) \ge N_d$, $\Phi_d(q)^{N_d} \mid V_k(q)$ and hence $\Phi_d(q)^{N_d} \mid B_{M, k}(q) = Q_M(z_k) V_k(q)$. (For $\delta = 2$ and $d$ odd, the odd multiples of $d$ in $\{1, 3, \dots, 2k - 1\}$ are $(2r + 1)d \le 2k - 1 \iff r \le k/d - 1/2$, whose count is $\lfloor k/d - 1/2 \rfloor + 1 = \lfloor k/d + 1/2 \rfloor$.)

Second, work in the localization $\mathcal{O}_d := \mathbb{Q}[q]_{(\Phi_d)}$ of rational functions whose denominator is coprime to $\Phi_d(q)$ in $\mathbb{Q}[q]$. For every $m \ge 1$, if $a = -q^s$ and $d$ is odd, then every root $\zeta$ of $\Phi_d(q)$ has odd order $d$, so $\zeta^m \neq -1$ and $\gcd(\Phi_d(q), 1 + q^m) = 1$ in $\mathbb{Q}[q]$; hence every factor $(1 - a Q^i)$ is a unit in $\mathcal{O}_d$. For $a = 0$, $(a; Q)_n = 1$ is trivially a unit. Choose $L := \max(2M + 1, d N_d + M)$ and define the finite truncation $G_a^{(L)}(z; Q) := \sum_{n=0}^{L-1} c_n z^n \in \mathcal{O}_d[z]$, where $c_n = (Q; Q)_n / (a; Q)_n \in \mathcal{O}_d$.
- For every $n \ge d N_d$, $(Q; Q)_n = \prod_{j=1}^n (1 - q^{\delta j})$ contains at least $\lfloor n / d \rfloor \ge N_d$ factors with $d \mid j$ (hence $d \mid \delta j$), so $c_n \equiv 0 \pmod{\Phi_d^{N_d}}$ in $\mathcal{O}_d$.
- By Lemma P320(a), for each $0 \le i \le k - 1$,
  $$(1 - z_i) G_a^{(L)}(z_i; Q) - (1 - a/Q) - (a/Q - Q z_i) G_a^{(L)}(z_{i+1}; Q) = -(1 - a Q^{L-1}) c_L z_i^L \equiv 0 \pmod{\Phi_d^{N_d}}$$
  in $\mathcal{O}_d$ (since $L \ge d N_d$). By induction on $k$,
  $$W_k G_a^{(L)}(z_k; Q) - U_k - V_k G_a^{(L)}(q; Q) \equiv 0 \pmod{\Phi_d^{N_d}} \quad \text{in } \mathcal{O}_d. \tag{2.2}$$
- Expanding $Q_M(z_k) G_a^{(L)}(z_k; Q) - P_M(z_k)$ gives
  $$Q_M(z_k) G_a^{(L)}(z_k; Q) - P_M(z_k) = \sum_{m=2M+1}^{L-1} r_m^{\mathrm{full}} z_k^m + \sum_{m=L}^{L+M-1} \Bigl(\sum_{j=m-L+1}^M e_j c_{m-j}\Bigr) z_k^m.$$
  In the second sum, $m - j \ge L - M \ge d N_d$, so every $c_{m-j} \equiv 0 \pmod{\Phi_d^{N_d}}$. In the first sum ($m \ge 2M + 1$), Lemma P320(b) gives
  $$\frac{(Q; Q)_{m-M}(Q; Q)_{m-M-1}}{(Q; Q)_{m-2M-1}} = (Q; Q)_{m-M} \cdot (Q^{m-2M}; Q)_M = \prod_{j=1}^{m-M} (1 - q^{\delta j}) \cdot \prod_{j=m-2M}^{m-M-1} (1 - q^{\delta j}).$$
  Since $m - M \ge M + 1$, the first product contains at least $\lfloor(M+1)/d\rfloor$ indices divisible by $d$; the second product runs over $M$ consecutive positive integers and therefore contains at least $\lfloor M / d \rfloor$ indices divisible by $d$. Thus the numerator of $r_m^{\mathrm{full}}$ is divisible by $\Phi_d^{\lfloor(M+1)/d\rfloor + \lfloor M/d\rfloor}$, hence by $\Phi_d^{N_d}$, while the denominator $(a Q^M; Q)_{m-M}$ is a unit in $\mathcal{O}_d$. Therefore $r_m^{\mathrm{full}} \equiv 0 \pmod{\Phi_d^{N_d}}$ in $\mathcal{O}_d$ for every $m \ge 2M + 1$, and
  $$Q_M(z_k) G_a^{(L)}(z_k; Q) - P_M(z_k) \equiv 0 \pmod{\Phi_d^{N_d}} \quad \text{in } \mathcal{O}_d. \tag{2.3}$$
- Multiplying (2.3) by $W_k$, subtracting $Q_M(z_k)$ times (2.2), and using $V_k \equiv 0 \pmod{\Phi_d^{N_d}}$ gives
  $$A_{M, k} = W_k P_M(z_k) - Q_M(z_k) U_k \equiv Q_M(z_k) V_k G_a^{(L)}(q; Q) \equiv 0 \pmod{\Phi_d^{N_d}} \quad \text{in } \mathcal{O}_d.$$

Thus $\Phi_d(q)^{N_d}$ divides $A_{M, k}(q)$ in $\mathbb{Q}[q]$. Since $A_{M, k}(q) \in \mathbb{Z}[q]$ and $\Phi_d(q)^{N_d} \in \mathbb{Z}[q]$ is monic, Gauss's lemma gives $\Phi_d(q)^{N_d} \mid A_{M, k}(q)$ in $\mathbb{Z}[q]$.

(b) By Möbius inversion, $\Phi_d(b) = \prod_{m \mid d} (b^m - 1)^{\mu(d/m)} = b^{\varphi(d)} \prod_{m \mid d} (1 - b^{-m})^{\mu(d/m)} > 0$. Taking $\log_b$ gives
$$\bigl|\log_b \Phi_d(b) - \varphi(d)\bigr| \le \sum_{m \mid d} |\log_b(1 - b^{-m})| \le \sum_{m=1}^\infty |\log_b(1 - b^{-m})| = C_b,$$
and summing over $d$ with weights $n_d$ proves (b).

(c) If $\xi = u/v \in \mathbb{Q}$ ($v > 0$), then $0 < |\mathcal{L}_M| = |q_M u - p_M v|/v \ge 1/v$, contradicting $\mathcal{L}_M \to 0$; thus $\xi \notin \mathbb{Q}$. Fix any $\varepsilon \in (0, \beta/2)$. Choose $M_0$ so that for all $M \ge M_0$:
$$e^{-(\beta + \varepsilon) a_M} \le |\mathcal{L}_M| \le e^{-(\beta - \varepsilon) a_M}, \qquad \max(1, |q_M|) \le e^{(\alpha + \varepsilon) a_M}, \qquad a_M \le (1 + \varepsilon) a_{M-1}.$$
For any rational $p/q$ with $q > \frac{1}{2} |\mathcal{L}_{M_0}|^{-1}$, let $M > M_0$ be the smallest index with $q |\mathcal{L}_M| < 1/2$. By minimality, $q |\mathcal{L}_{M-1}| \ge 1/2$, whence $e^{(\beta - \varepsilon) a_{M-1}} \le |\mathcal{L}_{M-1}|^{-1} \le 2q$ and
$$a_M \le (1 + \varepsilon) a_{M-1} \le \frac{1 + \varepsilon}{\beta - \varepsilon} \log(2q).$$
- *Case 1: $q p_M - p q_M \neq 0$.* Then $1 \le |q p_M - p q_M| = |q(p_M - q_M \xi) + q_M(q \xi - p)| \le q |\mathcal{L}_M| + |q_M| |q \xi - p| < \frac{1}{2} + q |q_M| |\xi - p/q|$, so
  $$\left|\xi - \frac{p}{q}\right| > \frac{1}{2q |q_M|} \ge \frac{1}{2q} e^{-(\alpha + \varepsilon) a_M} \ge \frac{1}{2q} (2q)^{-\frac{(\alpha + \varepsilon)(1 + \varepsilon)}{\beta - \varepsilon}}.$$
- *Case 2: $q p_M - p q_M = 0$.* Since $\mathcal{L}_M \neq 0$ and $q > 0$, we have $q_M \neq 0$ (else $p_M = 0$ and $\mathcal{L}_M = 0$). Hence $p/q = p_M/q_M$ and
  $$\left|\xi - \frac{p}{q}\right| = \frac{|\mathcal{L}_M|}{|q_M|} \ge \frac{e^{-(\beta + \varepsilon) a_M}}{e^{(\alpha + \varepsilon) a_M}} = e^{-(\alpha + \beta + 2\varepsilon) a_M} \ge (2q)^{-\frac{(\alpha + \beta + 2\varepsilon)(1 + \varepsilon)}{\beta - \varepsilon}}.$$

In both cases the exponent of $q^{-1}$ approaches $1 + \alpha/\beta = (\alpha + \beta)/\beta$ as $\varepsilon \to 0^+$, so $\mu(\xi) \le 1 + \alpha/\beta$. $\square$

---

## 3. Irrationality exponents of Cohen's $\sigma^*(1/b)$ and Euler's $(1/b; 1/b)_\infty$

For $a = 0$ and $Q = q^\delta$ ($\delta \in \{1, 2\}$), we record the exact degrees and remainder valuations for any $M, k \ge 1$.
- From Lemma P320(b) at $a = 0$: $\deg_Q(e_j) = j(M - j) + \binom{j}{2} + j(M + 2 - j) + \binom{j}{2} = j(2M + 1 - j)$, so $\deg_q(e_j) = \delta j(2M + 1 - j)$ and $\deg_q(e_j z_k^j) = \delta j(2M + 1 - j) + (\delta k + 1)j$ is strictly increasing on $0 \le j \le M$ (since $2M + 1 - 2j + k \ge k + 1 > 0$), maximized at $j = M$:
  $$\deg_q Q_M(z_k) = \delta M(M + 1) + (\delta k + 1) M.$$
- In $p_m = \sum_{j=0}^m e_j (Q; Q)_{m-j}$, each summand has $Q$-degree $j(2M + 1 - j) + \binom{m-j+1}{2} \le m(2M + 1 - m)$ (attained at $j = m$, since moving $j \to j - 1$ changes the $Q$-degree by $-(2M + 2 - 2j) + (m - j + 1) = -(2M + 1 - m - j) < 0$ for $j \le m \le M$). Hence $\deg_q(p_m z_k^m) \le \delta m(2M + 1 - m) + (\delta k + 1) m$, maximized at $m = M$: $\deg_q P_M(z_k) \le \delta M(M + 1) + (\delta k + 1) M$.
- From the $a = 0$ recursion for $W_k, U_k, V_k$:
  $$\deg_q V_k = \sum_{i=0}^{k-1} (\delta i + 1) = \delta \binom{k}{2} + k, \qquad W_k(q) = q^{\sum_{i=0}^{k-1}(\delta(i+1) + 1)} = q^{\delta \binom{k+1}{2} + k},$$
  and by induction $\deg_q U_i \le \delta \binom{i}{2} + i$ (base $U_0 = 0$; step: $\deg_q W_i = \delta \binom{i+1}{2} + i \le \delta \binom{i+1}{2} + (i+1)$ and $\deg_q((1 - q^{\delta i + 1}) U_i) \le \delta i + 1 + \delta \binom{i}{2} + i = \delta \binom{i+1}{2} + i + 1$).
- Therefore BOTH $B_{M, k} = Q_M(z_k) V_k$ and $A_{M, k} = W_k P_M(z_k) - Q_M(z_k) U_k$ satisfy
  $$\deg_q B_{M, k}, \; \deg_q A_{M, k} \le D_\delta(M, k) := \delta M(M + 1) + (\delta k + 1) M + \delta \binom{k+1}{2} + k. \tag{3.1}$$
  Specifically:
  - for $\delta = 1$: $D_1(M, k) = M(M + k + 2) + \frac{k(k + 3)}{2}$;
  - for $\delta = 2$: $D_2(M, k) = 2M^2 + 2Mk + k^2 + 3M + 2k$.
- From Lemma P320(b) at $a = 0$, every term $r_m^{\mathrm{full}} z_k^m$ ($m \ge 2M + 1$) of $R_M(z_k)$ is **strictly positive** for $0 < q < 1$:
  $$r_m^{\mathrm{full}} z_k^m = Q^{M(M+1)} \frac{(Q; Q)_{m-M}(Q; Q)_{m-M-1}}{(Q; Q)_{m-2M-1}} q^{(\delta k + 1) m} > 0,$$
  with consecutive term ratio $\frac{(1 - Q^{m-M+1})(1 - Q^{m-M})}{1 - Q^{m-2M}} q^{\delta k + 1} \le \frac{q^{\delta k + 1}}{1 - q^\delta} \le \frac{1}{2}$ for all $q = 1/b \le 1/2$ and $k \ge 1$. Hence $R_M(z_k)$ lies between $1$ and $2$ times its leading ($m = 2M + 1$) term, so at $q = 1/b$:
  $$|W_k(1/b) R_M(z_k)| = \Theta_{b, \delta}\bigl(b^{-E_\delta(M, k)}\bigr), \qquad E_\delta(M, k) := \delta M(M + 1) + (\delta k + 1)(2M + 1) + \delta \binom{k+1}{2} + k. \tag{3.2}$$
  Notice $E_\delta(M, k) - D_\delta(M, k) = (\delta k + 1)(M + 1)$.
- Finally, for $q = 1/b \in (0, 1/2]$, $|V_k(1/b)| \le 1$ and $|e_j| \le (Q; Q)_\infty^{-2}$ for every $0 \le j \le M$, so $|B_{M, k}(1/b)| \le (M + 1)(Q; Q)_\infty^{-2} = O_b(M)$.

To compute the cyclotomic degree asymptotics uniformly, recall the classical totient sum estimates $\sum_{d \le x} \varphi(d) = \frac{3}{\pi^2} x^2 + O(x \log x)$ and $\sum_{d \le x,\, d \text{ odd}} \varphi(d) = \frac{2}{\pi^2} x^2 + O(x \log x)$ (and hence $\sum_{d \le x,\, d \text{ even}} \varphi(d) = \frac{1}{\pi^2} x^2 + O(x \log x)$). If $S_w(x) := \sum_{d \le x} w(d) = c x^2 + O(x \log x)$ with $w(d) \ge 0$, and $f : (0, \infty) \to \mathbb{Z}_{\ge 0}$ is a right-continuous step function vanishing on $(0, 1)$ with positive jumps $+j_r$ at points $0 < x_1 < x_2 < \dots$ satisfying $\sum_{r \ge 1} j_r / x_r < \infty$, then expressing $f(M/d) = \sum_{x_r \le M/d} j_r$ and swapping sums gives
$$\sum_{d \ge 1} w(d) f(M/d) = \sum_{r \ge 1} j_r \, S_w(M / x_r) = c M^2 \sum_{r \ge 1} \frac{j_r}{x_r^2} + O(M \log M). \tag{3.3}$$
(For $\lfloor (M+1)/d \rfloor + \lfloor M/d \rfloor$ versus $2\lfloor M/d \rfloor$, the difference is $\mathbf{1}_{d \mid (M+1)}$, which contributes at most $\sum_{d \mid (M+1)} \varphi(d) = M + 1 = O(M)$.)

---

**Theorem 252 (proved, given Lemmas P320, P321).** For every integer $b \ge 2$, Cohen's $q$-series value $\sigma^*(1/b) = 2 \sum_{n \ge 1} \frac{(-1)^n b^{-n^2}}{(1/b; 1/b^2)_n}$ is irrational and satisfies
$$\mu\bigl(\sigma^*(1/b)\bigr) \le \frac{1025\pi^2}{525\pi^2 - 1622} = 2.8420351911735514\ldots$$

*Proof.*
First, we verify $\sigma^*(q) = -2q \, G_0(q; q^2)$ for $|q| < 1$. Consider $F(z) := 2 \sum_{n \ge 1} \frac{(-1)^n z^n q^{n(n-1)}}{(z; q^2)_n}$. Splitting $(z; q^2)_n^{-1} = (1 - z)^{-1} (z q^2; q^2)_{n-1}^{-1}$ and shifting $n = m + 1$ ($m \ge 1$, using $(m + 1)m = 2m + m(m - 1)$) gives
$$(1 - z) F(z) = -2z + 2 \sum_{m \ge 1} \frac{(-1)^{m+1} z^{m+1} q^{2m + m(m-1)}}{(z q^2; q^2)_m} = -2z - z F(z q^2).$$
On the other hand, multiplying Lemma P320(a) at $a = 0, Q = q^2$ — namely $(1 - z) G_0(z; q^2) = 1 - q^2 z G_0(z q^2; q^2)$ — by $-2z$ gives $(1 - z)(-2z G_0(z; q^2)) = -2z - z(-2(z q^2) G_0(z q^2; q^2))$. Since both formal power series in $z$ vanish at $z = 0$ and the recursion determines every coefficient $[z^n]$ uniquely, $F(z) = -2z G_0(z; q^2)$ for all $|z|, |q| < 1$. Setting $z = q$ yields $\sigma^*(q) = F(q) = -2q G_0(q; q^2)$.

Hence $\mu(\sigma^*(1/b)) = \mu(\xi)$ where $\xi := G_0(1/b; 1/b^2)$. Apply Lemma P321(a) with $\delta = 2$, $a = 0$, and $k := \lfloor 3M/2 \rfloor$ ($M \ge 2$). Let
$$g_M(q) := \prod_{\substack{1 \le d \le 2M + 1 \\ d \text{ odd}}} \Phi_d(q)^{N_d}, \qquad N_d := \min\left(\left\lfloor\frac{M+1}{d}\right\rfloor + \left\lfloor\frac{M}{d}\right\rfloor, \; \left\lfloor\frac{k}{d} + \frac{1}{2}\right\rfloor\right).$$
By Lemma P321(a), $g_M(q)$ divides both $B_{M, k}(q)$ and $A_{M, k}(q)$ in $\mathbb{Z}[q]$. Since every $\Phi_d$ ($d \ge 2$) is palindromic ($q^{\varphi(d)} \Phi_d(1/q) = \Phi_d(q)$) and $q \Phi_1(1/q) = -\Phi_1(q)$, setting $D := D_2(M, k)$ from (3.1), the integer polynomials $q^D B_{M, k}(1/q)$ and $q^D A_{M, k}(1/q)$ are both divisible by $g_M(q)$ in $\mathbb{Z}[q]$. Evaluating at $q = b$, the positive integer $g_M(b)$ divides both $b^D B_{M, k}(1/b)$ and $b^D A_{M, k}(1/b)$. Define the reduced integers
$$q_M := \frac{b^D B_{M, k}(1/b)}{g_M(b)} \in \mathbb{Z}, \qquad p_M := \frac{b^D A_{M, k}(1/b)}{g_M(b)} \in \mathbb{Z}.$$
By (2.1) and (3.2), $\mathcal{L}_M := q_M \xi - p_M = \frac{b^D W_k(1/b) R_M(z_k)}{g_M(b)} \neq 0$, with
$$|\mathcal{L}_M| = \Theta_b\bigl(b^{D - E_2(M, k)} / g_M(b)\bigr), \qquad |q_M| \le O_b(M) \cdot b^D / g_M(b).$$
Now evaluate $\deg(g_M)$ via (3.3). With $k = \lfloor 3M/2 \rfloor$, we have $\frac{3M - 1}{2} \le k \le \frac{3M}{2}$, so replacing $k$ by $\frac{3M}{2}$ shifts each jump threshold $M / x_r$ by at most $O(1/x_r)$ and changes $S_{\mathrm{odd}}(M/x_r)$ by $O(M/x_r)$, whose sum over $r \ge 1$ is $O(M \log M)$. Thus $\deg(g_M) = \sum_{d \text{ odd}} \varphi(d) f(M/d) + O(M \log M)$, where $f(x) := \min(2\lfloor x \rfloor, \lfloor \frac{3}{2} x + \frac{1}{2}\rfloor)$.
- On $(0, 1)$, $f(x) = 0$.
- On $[1, 2)$, $2\lfloor x \rfloor = 2 \le \lfloor \frac{3}{2} x + \frac{1}{2}\rfloor$, so $f(x) = 2$ (jump $+2$ at $x = 1$).
- On $[2, \frac{7}{3})$, $2\lfloor x \rfloor = 4$ and $\lfloor \frac{3}{2} x + \frac{1}{2}\rfloor = 3$, so $f(x) = 3$ (jump $+1$ at $x = 2$).
- For every $x \ge \frac{7}{3}$, write $n = \lfloor x \rfloor \ge 2$: if $n = 2$ and $x \in [\frac{7}{3}, 3)$ then $\frac{3}{2}x + \frac{1}{2} \in [4, 5)$, so $\lfloor \frac{3}{2}x + \frac{1}{2}\rfloor = 4 = 2\lfloor x \rfloor$; if $n \ge 3$ then $\frac{3}{2} x + \frac{1}{2} < \frac{3}{2}(n + 1) + \frac{1}{2} = \frac{3}{2} n + 2 \le 2n + \frac{1}{2}$, so $\lfloor \frac{3}{2} x + \frac{1}{2}\rfloor \le 2n = 2\lfloor x \rfloor$. Thus $f(x) = \lfloor \frac{3}{2} x + \frac{1}{2}\rfloor$ for all $x \ge \frac{7}{3}$, which jumps by $+1$ at $x = \frac{2m - 1}{3}$ for every integer $m \ge 4$ (starting at $x = \frac{7}{3}, 3, \frac{11}{3}, \dots$).

Applying (3.3) with $c = 2/\pi^2$ and $\sum_{m \ge 1} \frac{1}{(2m-1)^2} = \frac{\pi^2}{8}$ yields
$$\frac{\deg(g_M)}{M^2} = \frac{2}{\pi^2}\left(\frac{2}{1^2} + \frac{1}{2^2} + \sum_{m=4}^\infty \frac{9}{(2m - 1)^2}\right) + O\left(\frac{\log M}{M}\right) = \frac{2}{\pi^2}\left(\frac{9}{4} + 9\left(\frac{\pi^2}{8} - 1 - \frac{1}{9} - \frac{1}{25}\right)\right) + o(1) = \frac{9}{4} - \frac{811}{50\pi^2} + o(1).$$
Since $\sum_{d \le 2M+1} N_d \le \sum_{d \le 2M+1} \frac{2M+1}{d} = O(M \log M)$, Lemma P321(b) gives $\log_b g_M(b) = C_{\sigma^*} M^2 + O_b(M \log M)$ with $C_{\sigma^*} := \frac{9}{4} - \frac{811}{50\pi^2} = 0.60657040\ldots$. Meanwhile, at $k = \lfloor 3M/2 \rfloor$,
$$D_2(M, k) = \frac{29}{4} M^2 + O(M), \qquad E_2(M, k) = \frac{41}{4} M^2 + O(M), \qquad E_2(M, k) - D_2(M, k) = 3 M^2 + O(M).$$
Applying Lemma P321(c) with $a_M = M^2 \log b$, $\alpha = \frac{29}{4} - C_{\sigma^*}$, and $\beta = 3 + C_{\sigma^*} > 0$ gives $\sigma^*(1/b) \notin \mathbb{Q}$ and
$$\mu\bigl(\sigma^*(1/b)\bigr) \le 1 + \frac{\alpha}{\beta} = \frac{41/4}{3 + \frac{9}{4} - \frac{811}{50\pi^2}} = \frac{1025\pi^2}{525\pi^2 - 1622} = 2.8420351911735514\ldots \qquad \square$$

---

**Theorem 253 (proved, given Lemmas P320, P321).** For every integer $b \ge 2$, Euler's infinite product $(1/b; 1/b)_\infty = \prod_{n \ge 1} (1 - b^{-n})$ is irrational and satisfies
$$\mu\bigl((1/b; 1/b)_\infty\bigr) \le \frac{41\pi^2}{21\pi^2 - 30} = 2.2828044509431810\ldots$$

*Proof.*
From $(q; q)_\infty = 1 - \sum_{n \ge 1} (q; q)_{n-1} q^n = 1 - q \sum_{m \ge 0} (q; q)_m q^m = 1 - q G_0(q; q)$ (telescoping $(q; q)_{n-1} - (q; q)_n = (q; q)_{n-1} q^n$), we have $\mu((1/b; 1/b)_\infty) = \mu(\xi)$ where $\xi := G_0(1/b; 1/b)$. Apply Lemma P321(a) with $\delta = 1$, $a = 0$, and $k := \lfloor 3M/2 \rfloor$. Set
$$g_M(q) := \prod_{1 \le d \le 2M + 1} \Phi_d(q)^{N_d}, \qquad N_d := \min\left(\left\lfloor\frac{M+1}{d}\right\rfloor + \left\lfloor\frac{M}{d}\right\rfloor, \; \left\lfloor\frac{k}{d}\right\rfloor\right).$$
By Lemma P321(a), $g_M(q)$ divides both $B_{M, k}(q)$ and $A_{M, k}(q)$ in $\mathbb{Z}[q]$. Defining $D := D_1(M, k)$, $q_M := b^D B_{M, k}(1/b)/g_M(b) \in \mathbb{Z}$, and $p_M := b^D A_{M, k}(1/b)/g_M(b) \in \mathbb{Z}$ as in Theorem 252, we compute $\deg(g_M)$ via (3.3) with $w(d) = \varphi(d)$ ($c = 3/\pi^2$) and $f(x) := \min(2\lfloor x \rfloor, \lfloor \frac{3}{2} x \rfloor)$:
- On $(0, 1)$, $f(x) = 0$.
- For $x \in [1, 2)$, $2\lfloor x \rfloor = 2 \ge \lfloor \frac{3}{2} x \rfloor$, and for $x \ge 2$ with $n = \lfloor x \rfloor \ge 2$, $\frac{3}{2} x < \frac{3}{2}(n + 1) \le 2n + \frac{1}{2}$, so $\lfloor \frac{3}{2} x \rfloor \le 2n = 2\lfloor x \rfloor$. Thus $f(x) = \lfloor \frac{3}{2} x \rfloor$ for **all** $x \ge 1$!
- Its jumps are $+1$ at $x = 1$ (since $f(1) = 1$) and $+1$ at $x = \frac{2m}{3}$ for every integer $m \ge 2$ (starting at $\frac{4}{3}, 2, \frac{8}{3}, \dots$).

Applying (3.3) with $c = 3/\pi^2$ and $\sum_{m \ge 1} m^{-2} = \frac{\pi^2}{6}$ yields
$$\frac{\deg(g_M)}{M^2} = \frac{3}{\pi^2}\left(1 + \sum_{m=2}^\infty \frac{9}{4m^2}\right) + o(1) = \frac{3}{\pi^2}\left(1 + \frac{9}{4}\left(\frac{\pi^2}{6} - 1\right)\right) + o(1) = \frac{9}{8} - \frac{15}{4\pi^2} + o(1).$$
By Lemma P321(b), $\log_b g_M(b) = C_{\mathrm{Eul}} M^2 + O_b(M \log M)$ with $C_{\mathrm{Eul}} := \frac{9}{8} - \frac{15}{4\pi^2} = 0.74504556\ldots$. At $k = \lfloor 3M/2 \rfloor$, (3.1)–(3.2) give
$$D_1(M, k) = \frac{29}{8} M^2 + O(M), \qquad E_1(M, k) = \frac{41}{8} M^2 + O(M), \qquad E_1(M, k) - D_1(M, k) = \frac{3}{2} M^2 + O(M).$$
Applying Lemma P321(c) with $a_M = M^2 \log b$, $\alpha = \frac{29}{8} - C_{\mathrm{Eul}}$, and $\beta = \frac{3}{2} + C_{\mathrm{Eul}} > 0$ gives $(1/b; 1/b)_\infty \notin \mathbb{Q}$ and
$$\mu\bigl((1/b; 1/b)_\infty\bigr) \le \frac{41/8}{\frac{3}{2} + \frac{9}{8} - \frac{15}{4\pi^2}} = \frac{41\pi^2}{21\pi^2 - 30} = 2.2828044509431810\ldots \qquad \square$$

---

## 4. Degree cancellation, double cyclotomic content, and the $\mathbb{Q}(\sqrt{2})$ Maass companions $W_2(1/b)$ and $L(1/b)$

We now turn to $a = -q^s$ ($s \in \{3, 4\}$) and $Q = q^2$ at $k = M$ ($z_M = q^{2M+1}$). Here a naive termwise degree bound on $p_m$ overshoots by $M^2$ (giving $7M^2$ instead of $6M^2$, which would destroy positivity of $\beta$). Lemma P322 establishes both the sharp degree cancellation in $p_m$ and the pre-acceleration cyclotomic window divisor $g_M^{(0)}$.

**Lemma P322 (proved, given Lemma P320).** Let $Q = q^2$, $a = -q^s$ with $s \in \{3, 4\}$, and $M \ge 1$.

(a) *(Sharp degree bound on $p_m$, $B_{M, M}$, and $A_{M, M}$.)* For every $0 \le m \le M$, the Padé numerator coefficient $p_m$ of Lemma P320(b) satisfies
$$\deg_q(p_m) \le 4M^2 + 2(s - 1) M - m(m + s - 1).$$
Consequently, at $k = M$ ($z_M = q^{2M+1}$), both $B_{M, M}(q)$ and $A_{M, M}(q)$ satisfy
$$\deg_q B_{M, M}, \; \deg_q A_{M, M} \le D_s(M) := 6M^2 + (s + 2) M + (s - 3).$$

(b) *(Pre-acceleration window divisor $g_M^{(0)}$.)* Define
$$g_M^{(0)}(q) := \begin{cases} \displaystyle\prod_{\substack{1 \le r \le M \\ r \text{ odd}}} \Phi_{2r}(q)^{n_0(r)} & (s = 3), \\[10pt] \displaystyle\prod_{\substack{2 \le e \le M \\ e \text{ even}}} \Phi_{2e}(q)^{n_0(e)} & (s = 4), \end{cases} \qquad n_0(p) := \max\left(\left\lfloor\frac{M}{p}\right\rfloor, \; \left\lfloor\frac{2M}{p}\right\rfloor - 2\right).$$
Then $g_M^{(0)}(q)$ divides every coefficient $e_j$ ($0 \le j \le M$) and $p_m$ ($0 \le m \le M$) in $\mathbb{Z}[q]$, and hence divides both $B_{M, M}(q)$ and $A_{M, M}(q)$ in $\mathbb{Z}[q]$. Moreover, $g_M^{(0)}(q)$ is coprime in $\mathbb{Z}[q]$ to the odd-index divisor $g_M^{(1)}(q) := \prod_{d \text{ odd}} \Phi_d(q)^{N_d}$ of Lemma P321(a).

*Proof.*
(a) Expanding $(a Q^{m-j}; Q)_{2M - m} = \sum_{r=0}^{2M - m} (-1)^r \begin{bmatrix}2M - m \\ r\end{bmatrix}_Q Q^{\binom{r}{2} + r(m-j)} a^r$ by the $q$-binomial theorem in the formula for $p_m$ gives
$$p_m = \sum_{r=0}^{2M - m} (-1)^r \begin{bmatrix}2M - m \\ r\end{bmatrix}_Q Q^{\binom{r}{2} + rm} a^r \cdot S_{M, m}(r), \tag{4.1}$$
where for all $0 \le m \le M$ and $r \in \mathbb{Z}$,
$$S_{M, m}(r) := \sum_{j=0}^m (-1)^j \begin{bmatrix}M \\ j\end{bmatrix}_Q Q^{\binom{j}{2} - rj} (Q^{M+2-j}; Q)_j (Q; Q)_{m-j} \in \mathbb{Z}[Q, Q^{-1}].$$
We claim that for all $0 \le m \le M$ and all $0 \le t \le 2M - m$ (writing $r = 2M - m - t$),
$$\deg_Q S_{M, m}(2M - m - t) \le t m + \frac{t(t + 1)}{2}. \tag{4.2}$$
We prove (4.2) in four steps:
1. *Palindromic functional equation.* Replacing $Q \mapsto Q^{-1}$ in each summand of $S_{M, m}(r)$ uses $\begin{bmatrix}M \\ j\end{bmatrix}_{Q^{-1}} = Q^{-j(M-j)} \begin{bmatrix}M \\ j\end{bmatrix}_Q$, $(Q^{-(M+2-j)}; Q^{-1})_j = (-1)^j Q^{-j(M+2-j) - \binom{j}{2}} (Q^{M+2-j}; Q)_j$, and $(Q^{-1}; Q^{-1})_{m-j} = (-1)^{m-j} Q^{-\binom{m-j+1}{2}} (Q; Q)_{m-j}$. Since $\binom{m-j+1}{2} = \binom{m+1}{2} - mj + \binom{j}{2}$ and $j^2 - \binom{j}{2} = \binom{j}{2} + j$, the exponent of $Q$ becomes
   $$-\Bigl[j(M-j) + \binom{j}{2} - rj + j(M+2-j) + \binom{j}{2} + \binom{m-j+1}{2}\Bigr] = -\binom{m+1}{2} + \binom{j}{2} - (2M - m - r)j,$$
   and the sign is $(-1)^j \cdot (-1)^j \cdot (-1)^{m-j} = (-1)^m (-1)^j$. Hence
   $$S_{M, m}(r)\Big|_{Q \mapsto Q^{-1}} = (-1)^m Q^{-\binom{m+1}{2}} S_{M, m}(2M - m - r). \tag{4.3}$$
2. *Base case $t = 0$ ($r = 2M - m$, all $0 \le m \le M$).* By (4.3), $\deg_Q S_{M, m}(2M - m) = \binom{m+1}{2} - v_Q(S_{M, m}(0))$, so $\deg_Q S_{M, m}(2M - m) \le 0$ is equivalent to $v_Q(S_{M, m}(0)) \ge \binom{m+1}{2}$. Notice $S_{M, m}(0) = [z^m](Q_M(z; 0, Q) G_0(z; Q))$. Expanding $(Q^{M+2-j}; Q)_j = \sum_{k=0}^j (-1)^k \begin{bmatrix}j \\ k\end{bmatrix}_Q Q^{\binom{k}{2} + k(M+2-j)}$ in $Q_M(z; 0, Q)$ and setting $\ell = j - k$ (using $\binom{k+\ell}{2} - k(k+\ell) = \binom{\ell}{2} - \binom{k+1}{2}$) gives
   $$Q_M(z; 0, Q) = \sum_{k=0}^M \begin{bmatrix}M \\ k\end{bmatrix}_Q Q^{k(M+1)} z^k (z; Q)_{M - k}.$$
   Writing $(z; Q)_{M-k} = \frac{(z; Q)_\infty}{(Q^{M-k} z; Q)_\infty} = (z; Q)_\infty \sum_{n \ge 0} \frac{Q^{n(M-k)}}{(Q; Q)_n} z^n$ (Euler's identity) and $H(z) := (z; Q)_\infty G_0(z; Q) = \sum_{i \ge 0} h_i z^i \in \mathbb{Z}[[Q]][[z]]$, multiplying Lemma P320(a) ($a = 0$) by $(Qz; Q)_\infty$ yields $H(z) = (Qz; Q)_\infty - Qz H(Qz)$. Comparing $[z^i]$ gives $h_0 = 1$ and $h_i = (-1)^i \frac{Q^{\binom{i+1}{2}}}{(Q; Q)_i} - Q^i h_{i-1}$ ($i \ge 1$), so $v_Q(h_i) \ge \binom{i+1}{2}$ by induction on $i$. Extracting $[z^m](Q_M(z; 0, Q) G_0(z; Q))$ sums over triples $(k, n, i) \in \mathbb{Z}_{\ge 0}^3$ with $k + n + i = m$, and each summand has $Q$-adic valuation at least
   $$k(M + 1) + n(M - k) + \binom{i+1}{2} \ge k(m + 1) + n(m - k) + \binom{i+1}{2} = \binom{m+1}{2} + \binom{k+1}{2} + \binom{n}{2} \ge \binom{m+1}{2}$$
   (since $\binom{m+1}{2} - \binom{i+1}{2} = (k+n)m - \binom{k+n}{2}$ and $\binom{k+n}{2} - kn = \binom{k}{2} + \binom{n}{2}$). Hence $v_Q(S_{M, m}(0)) \ge \binom{m+1}{2}$ and $\deg_Q S_{M, m}(2M - m) \le 0$.
3. *Base case $m = M$ ($0 \le t \le M$, so $0 \le r \le M$).* For $0 \le r \le M$, $\frac{x^{M-r}}{(x; Q)_{M+1}}$ is a strictly proper rational function of $x$ with simple poles at $x = Q^{-u}$ ($0 \le u \le M$). Its partial fraction decomposition is
   $$\frac{x^{M-r}}{(x; Q)_{M+1}} = \frac{1}{(Q; Q)_M} \sum_{u=0}^M (-1)^u \begin{bmatrix}M \\ u\end{bmatrix}_Q \frac{Q^{\binom{u+1}{2} - u(M-r)}}{1 - x Q^u}.$$
   Evaluating at $x = Q$, substituting $j = M - u$ (using $\binom{M-j+1}{2} - (M-j)(M-r) = \binom{M+1}{2} - M(M-r) + \binom{j}{2} - rj$), and noting $(Q^{M+2-j}; Q)_j (Q; Q)_{M-j} = \frac{(Q; Q)_{M+1}}{1 - Q^{M+1-j}}$ gives
   $$S_{M, M}(r) = (-1)^M Q^{\binom{M+1}{2} - r(M+1)} (Q; Q)_M.$$
   With $r = M - t$, $\deg_Q S_{M, M}(M - t) = 2\binom{M+1}{2} - (M - t)(M + 1) = t(M + 1) \le tM + \frac{t(t+1)}{2}$ for all $t \ge 0$.
4. *Recurrence and downward induction.* For $0 \le m \le M - 1$, splitting $(Q; Q)_{m+1-j} = (1 - Q^{m+1-j})(Q; Q)_{m-j}$ in the definition of $S_{M, m+1}(r)$ gives
   $$S_{M, m}(r) = Q^{m+1} S_{M, m}(r + 1) + S_{M, m+1}(r) - T_{M, m+1}(r),$$
   where $T_{M, m+1}(r) := (-1)^{m+1} \begin{bmatrix}M \\ m+1\end{bmatrix}_Q Q^{\binom{m+1}{2} - r(m+1)} (Q^{M+1-m}; Q)_{m+1}$ has exact $Q$-degree
   $$\deg_Q T_{M, m+1}(r) = (m + 1)(M - m - 1) + \binom{m+1}{2} - r(m + 1) + (m + 1)(M + 1 - m) + \binom{m+1}{2} = (m + 1)(2M - m - r) = (m + 1) t.$$
   For $0 \le m \le M - 1$ and $t \ge 1$, assuming (4.2) for $(m, t - 1)$ and $(m + 1, t - 1)$ by induction on $(M - m) + t$:
   - $\deg_Q(Q^{m+1} S_{M, m}(r + 1)) \le (m + 1) + (t - 1) m + \frac{(t - 1)t}{2} = t m + \frac{t(t + 1)}{2} - (t - 1) \le t m + \frac{t(t + 1)}{2}$,
   - $\deg_Q S_{M, m+1}(r) \le (t - 1)(m + 1) + \frac{(t - 1)t}{2} = t m + \frac{t(t + 1)}{2} - (m + 1) < t m + \frac{t(t + 1)}{2}$,
   - $\deg_Q T_{M, m+1}(r) = (m + 1) t = t m + t \le t m + \frac{t(t + 1)}{2}$.
   This proves (4.2).

Now substitute $Q = q^2$ and $a = -q^s$ into (4.1). Writing $r = 2M - m - t$ ($0 \le t \le 2M - m$), the $r$-th summand has $q$-degree
$$sr + 2\left[r(2M - m - r) + \binom{r}{2} + rm + \deg_Q S_{M, m}(r)\right] = (4M + s - 1) r - r^2 + 2\deg_Q S_{M, m}(2M - m - t).$$
Using $(4M + s - 1)(2M - m - t) - (2M - m - t)^2 = \bigl[4M^2 + 2(s - 1)M - m(m + s - 1)\bigr] - t(2m + s - 1 + t)$ together with (4.2), this is at most
$$\bigl[4M^2 + 2(s - 1)M - m(m + s - 1)\bigr] - t(s - 2) \le 4M^2 + 2(s - 1)M - m(m + s - 1)$$
since $s \ge 3$ and $t \ge 0$. This proves the stated bound on $\deg_q(p_m)$.

Now deduce $\deg_q B_{M, M}, \deg_q A_{M, M} \le D_s(M)$ for $k = M$ ($z_M = q^{2M+1}$) and $s \in \{3, 4\}$:
- $\deg_q(e_j) = 2j(2M + 1 - j) + (2M - j)(2M - j + s - 1) = 4M^2 + 2(s - 1)M + (3 - s)j - j^2$, so $\deg_q(e_j z_M^j) = 4M^2 + 2(s - 1)M + (2M + 4 - s)j - j^2$, increasing on $0 \le j \le M$ (derivative $2M + 4 - s - 2j \ge 4 - s \ge 0$), hence $\deg_q Q_M(z_M) \le 5M^2 + (s + 2)M$.
- $\deg_q(p_m z_M^m) \le 4M^2 + 2(s - 1)M + (2M + 2 - s)m - m^2$. For $s = 3$, $(2M - 1)m - m^2 \le M^2 - M$, giving $\deg_q P_M(z_M) \le 5M^2 + 3M$. For $s = 4$, $(2M - 2)m - m^2 \le (M - 1)^2 = M^2 - 2M + 1$, giving $\deg_q P_M(z_M) \le 5M^2 + 4M + 1$. Together: $\deg_q P_M(z_M) \le 5M^2 + sM + (s - 3)$.
- From the recursion in §2: $\deg_q V_M = \sum_{i=0}^{M-1}(2i + 1) = M^2$, $\deg_q W_M = \sum_{i=0}^{M-1}(2i + 3) = M^2 + 2M$ (since $2i + 3 \ge 3 > s - 2$), and by induction $\deg_q U_i \le i^2 + s - 3$ (base $U_0 = 0, U_1 = -(1 + q^{s-2})$; step: $\deg_q((1 + q^{s-2})W_i) = i^2 + 2i + s - 2 = (i+1)^2 + s - 3$ and $\deg_q((1 - q^{2i+1})U_i) \le (i+1)^2 + s - 3$).
- Therefore $\deg_q(Q_M(z_M) V_M) \le 6M^2 + (s + 2)M \le D_s(M)$, $\deg_q(Q_M(z_M) U_M) \le 6M^2 + (s + 2)M + (s - 3) = D_s(M)$, and $\deg_q(W_M P_M(z_M)) \le 6M^2 + (s + 2)M + (s - 3) = D_s(M)$.

(b) Let $p$ denote $r$ (odd) when $s = 3$, or $e$ (even) when $s = 4$. Recall $1 + q^N = \prod_{d \mid 2N,\, d \nmid N} \Phi_d(q)$ and $1 - q^{2k} = \prod_{d \mid 2k} \Phi_d(q)$.
- For $s = 3$ and $p = r$ odd: $\Phi_{2r} \mid (1 + q^{3 + 2i}) \iff r \mid (3 + 2i)$ (since $3 + 2i$ is always odd), a single congruence class mod $r$ (as $\gcd(2, r) = 1$); and $\Phi_{2r} \mid (1 - q^{2k}) \iff r \mid k$.
- For $s = 4$ and $p = e$ even: $\Phi_{2e} \mid (1 + q^{4 + 2i}) \iff e \mid (4 + 2i)$ and $2e \nmid (4 + 2i) \iff i + 2 \equiv e/2 \pmod{e}$, again a single congruence class mod $e$; and $\Phi_{2e} \mid (1 - q^{2k}) \iff e \mid k$.

Thus in both cases, any block of $L$ consecutive integers $i$ in $\prod (1 + q^{s + 2i})$ or consecutive integers $k$ in $\prod (1 - q^{2k})$ contributes at least $\lfloor L / p \rfloor$ factors of $\Phi_{2p}(q)$.
- In $e_j$ ($0 \le j \le M$): the factors $(q^{2(M+2-j)}; q^2)_j$ and $(-q^s; q^2)_{2M - j}$ contribute at least $\lfloor j/p \rfloor + \lfloor (2M - j)/p \rfloor \ge \lfloor 2M/p \rfloor - 1 \ge \lfloor 2M/p \rfloor - 2$, and the second factor alone contributes at least $\lfloor (2M - j)/p \rfloor \ge \lfloor M/p \rfloor$.
- In the $j$-th summand of $p_m$ ($0 \le j \le m \le M$): the three factors $(q^{2(M+2-j)}; q^2)_j$, $(q^2; q^2)_{m-j}$, and $(-q^{s + 2(m-j)}; q^2)_{2M - m}$ contribute at least
  $$\left\lfloor\frac{j}{p}\right\rfloor + \left\lfloor\frac{m - j}{p}\right\rfloor + \left\lfloor\frac{2M - m}{p}\right\rfloor \ge \left\lfloor\frac{2M}{p}\right\rfloor - 2$$
  (using $\lfloor x \rfloor + \lfloor y \rfloor + \lfloor z \rfloor \ge \lfloor x + y + z \rfloor - 2$), and the third factor alone contributes at least $\lfloor (2M - m)/p \rfloor \ge \lfloor M/p \rfloor$.

Hence $\Phi_{2p}^{n_0(p)}$ divides every $e_j$ and every $p_m$ in $\mathbb{Z}[q]$, so $g_M^{(0)}(q)$ divides $Q_M(z_M)$ and $P_M(z_M)$, and therefore divides both $B_{M, M} = Q_M(z_M) V_M$ and $A_{M, M} = W_M P_M(z_M) - Q_M(z_M) U_M$ in $\mathbb{Z}[q]$. Finally, every cyclotomic factor $\Phi_{2p}$ of $g_M^{(0)}$ has even index $2p$, whereas every factor $\Phi_d$ of $g_M^{(1)}$ has odd index $d$; since distinct cyclotomic polynomials are irreducible in $\mathbb{Q}[q]$ and monic in $\mathbb{Z}[q]$, $\gcd(g_M^{(0)}, g_M^{(1)}) = 1$ in $\mathbb{Z}[q]$. $\square$

---

**Theorem 254 (proved, given Lemmas P320, P321, P322).** For every integer $b \ge 2$, the $\mathbb{Q}(\sqrt{2})$ Maass-form companion values
$$W_2(1/b) = \sum_{n \ge 1} \frac{(-1; 1/b^2)_n (-1/b)^n}{(1/b; 1/b^2)_n}, \qquad L(1/b) = \sum_{n \ge 1} \frac{(1/b^2; 1/b^2)_{n-1} (1/b)^n}{(-1/b^2; 1/b^2)_n}$$
(`v206`) are both irrational and satisfy
$$\mu\bigl(W_2(1/b)\bigr) \le \frac{54\pi^2}{21\pi^2 - 134} = 7.2747246211910455\ldots, \qquad \mu\bigl(L(1/b)\bigr) \le \frac{54\pi^2}{21\pi^2 - 134} = 7.2747246211910455\ldots$$

*Proof.*
*Step 1 (Series identifications with $G_{-q^s}(q; q^2)$).*
- For $L(q)$ ($s = 4$): shifting $n = m + 1$ ($m \ge 0$) directly gives
  $$L(q) = \sum_{m \ge 0} \frac{(q^2; q^2)_m q^{m+1}}{(1 + q^2)(-q^4; q^2)_m} = \frac{q}{1 + q^2} G_{-q^4}(q; q^2).$$
- For $W_2(q)$ ($s = 3$): shifting $n = m + 1$ ($m \ge 0$) gives
  $$W_2(q) = \frac{-2q}{1 - q} \sum_{m \ge 0} \frac{(-q^2; q^2)_m (-q)^m}{(q^3; q^2)_m} = \frac{-2q}{1 - q} \, {}_2\phi_1\left[\begin{matrix} -q^2, \; q^2 \\ q^3 \end{matrix}; q^2, \; -q\right].$$
  Applying Heine's second transformation (Gasper–Rahman, eq. (III.2)),
  $${}_2\phi_1\left[\begin{matrix} A, \; B \\ C \end{matrix}; Q, \; Z\right] = \frac{(C/B, BZ; Q)_\infty}{(C, Z; Q)_\infty} \, {}_2\phi_1\left[\begin{matrix} ABZ/C, \; B \\ BZ \end{matrix}; Q, \; \frac{C}{B}\right],$$
  with $Q = q^2$, $A = -q^2$, $B = q^2$, $C = q^3$, $Z = -q$ (so $C/B = q$, $BZ = -q^3$, $ABZ/C = q^2$) yields
  $$W_2(q) = \frac{-2q}{1 - q} \cdot \frac{(q, -q^3; q^2)_\infty}{(q^3, -q; q^2)_\infty} \, {}_2\phi_1\left[\begin{matrix} q^2, \; q^2 \\ -q^3 \end{matrix}; q^2, \; q\right] = \frac{-2q}{1 - q} \cdot \frac{1 - q}{1 + q} \sum_{n \ge 0} \frac{(q^2; q^2)_n}{(-q^3; q^2)_n} q^n = \frac{-2q}{1 + q} G_{-q^3}(q; q^2).$$

Thus for every integer $b \ge 2$, $\mu(W_2(1/b)) = \mu(G_{-b^{-3}}(b^{-1}; b^{-2}))$ and $\mu(L(1/b)) = \mu(G_{-b^{-4}}(b^{-1}; b^{-2}))$.

*Step 2 (Reduced integer linear forms via double disjoint cyclotomic content).*
Fix $s \in \{3, 4\}$, $Q = q^2$, $a = -q^s$, $k = M$ ($z_M = q^{2M+1}$), and $\xi := G_{-b^{-s}}(b^{-1}; b^{-2})$. By Lemma P321(a) and Lemma P322(b), the coprime divisors $g_M^{(0)}(q)$ and $g_M^{(1)}(q)$ both divide $B_{M, M}(q)$ and $A_{M, M}(q)$ in $\mathbb{Z}[q]$, so their product $g_M(q) := g_M^{(0)}(q) g_M^{(1)}(q)$ divides both $B_{M, M}(q)$ and $A_{M, M}(q)$ in $\mathbb{Z}[q]$. By Lemma P322(a), $\deg_q B_{M, M}, \deg_q A_{M, M} \le D_s(M) = 6M^2 + (s + 2)M + (s - 3)$. Evaluating the reciprocal polynomials $q^{D_s(M)} B_{M, M}(1/q)$ and $q^{D_s(M)} A_{M, M}(1/q)$ at $q = b$, the positive integer $g_M(b)$ divides both $b^{D_s(M)} B_{M, M}(1/b)$ and $b^{D_s(M)} A_{M, M}(1/b)$, giving reduced integers
$$q_M := \frac{b^{D_s(M)} B_{M, M}(1/b)}{g_M(b)} \in \mathbb{Z}, \qquad p_M := \frac{b^{D_s(M)} A_{M, M}(1/b)}{g_M(b)} \in \mathbb{Z}, \qquad \mathcal{L}_M := q_M \xi - p_M = \frac{b^{D_s(M)} W_M(1/b) R_M(z_M)}{g_M(b)}.$$

*Step 3 (Size estimates for $|q_M|$ and $|\mathcal{L}_M|$).*
At $q = 1/b \in (0, 1/2]$ and $Q = q^2$:
- $|V_M(1/b)| \le 1$, and each coefficient of $Q_M(z_M)$ satisfies $|e_j| \le (Q; Q)_\infty^{-2} (-q^s; q^2)_\infty$, so $|B_{M, M}(1/b)| = O_b(M)$ and hence
  $$|q_M| \le O_b(M) \cdot b^{D_s(M)} / g_M(b).$$
- For $W_M(q) = (-1)^M q^{(s-2)M} \prod_{i=0}^{M-1}(1 + q^{2i + 5 - s})$, we have $1 \le \prod_{i=0}^{M-1}(1 + q^{2i + 5 - s}) \le (-q; q^2)_\infty$, so $|W_M(1/b)| = \Theta_b(b^{-(s-2)M})$.
- In $R_M(z_M) = \sum_{m \ge 2M+1} r_m^{\mathrm{full}} z_M^m$, by Lemma P320(b) with $Q = q^2$, $a = -q^s < 0$, every term is **strictly positive** for $0 < q < 1$:
  $$r_m^{\mathrm{full}} z_M^m = q^{2M(M+1)-2} (q^2 + q^s) \frac{(q^2; q^2)_{m-M} (q^2; q^2)_{m-M-1}}{(q^2; q^2)_{m-2M-1}} \frac{(-q^s; q^2)_{M-1}}{(-q^{s+2M}; q^2)_{m-M}} q^{(2M+1)m} > 0,$$
  with consecutive term ratio $\frac{(1 - q^{2(m-M+1)})(1 - q^{2(m-M)})}{(1 - q^{2(m-2M)})(1 + q^{s + 2m})} q^{2M+1} \le \frac{q^{2M+1}}{1 - q^2} \le \frac{4}{3} \cdot 2^{-3} = \frac{1}{6}$ for all $M \ge 1, b \ge 2$. Therefore $R_M(z_M)$ lies between $1$ and $\frac{6}{5}$ times its $m = 2M + 1$ term, which has exact valuation $2M(M+1) + (2M+1)^2 = 6M^2 + 6M + 1$ and positive factor bounded above and below by positive constants depending only on $b, s$. Multiplying by $|W_M(1/b)| = \Theta_b(b^{-(s-2)M})$ yields $\mathcal{L}_M \neq 0$ and
  $$|W_M(1/b) R_M(z_M)| = \Theta_{b, s}\bigl(b^{-E_s(M)}\bigr), \qquad E_s(M) := 6M^2 + (s + 4) M + 1.$$
  Notice $E_s(M) - D_s(M) = 2M + 4 - s = O(M)$!

*Step 4 (Asymptotic degree of $g_M = g_M^{(0)} g_M^{(1)}$).*
- *Window divisor $g_M^{(0)}$:* For $s = 3$, the weight is $w(r) = \varphi(2r) = \varphi(r)$ supported on odd $r$, so $S_w(x) = \sum_{r \le x,\, r \text{ odd}} \varphi(r) = \frac{2}{\pi^2} x^2 + O(x \log x)$. For $s = 4$, the weight is $w(e) = \varphi(2e) = 2\varphi(e)$ supported on even $e$, so $S_w(x) = 2 \sum_{e \le x,\, e \text{ even}} \varphi(e) = 2 \cdot \frac{1}{\pi^2} x^2 + O(x \log x) = \frac{2}{\pi^2} x^2 + O(x \log x)$ — **identical leading coefficient $c = 2/\pi^2$!**
  Let $f_0(x) := \max(\lfloor x \rfloor, \lfloor 2x \rfloor - 2)$ for $x > 0$:
  - On $(0, 1)$, $f_0(x) = 0$.
  - On $[1, 2)$, $\lfloor x \rfloor = 1 \ge \lfloor 2x \rfloor - 2 \in \{0, 1\}$, so $f_0(x) = 1$ (jump $+1$ at $x = 1$).
  - For all $x \ge 2$, write $n = \lfloor x \rfloor \ge 2$: $\lfloor 2x \rfloor - 2 = 2n + \lfloor 2\{x\}\rfloor - 2 \ge n$ always, so $f_0(x) = \lfloor 2x \rfloor - 2$, which jumps by $+1$ at $x = m/2$ for every integer $m \ge 4$ (starting at $x = 2, \frac{5}{2}, 3, \dots$).
  By (3.3) with $c = 2/\pi^2$:
  $$\frac{\deg(g_M^{(0)})}{M^2} = \frac{2}{\pi^2}\left(1 + \sum_{m=4}^\infty \frac{4}{m^2}\right) + o(1) = \frac{2}{\pi^2}\left(1 + 4\left(\frac{\pi^2}{6} - 1 - \frac{1}{4} - \frac{1}{9}\right)\right) + o(1) = \frac{4}{3} - \frac{80}{9\pi^2} + o(1).$$
- *Odd-index congruence divisor $g_M^{(1)}$:* Here $k = M$, $c = 2/\pi^2$, and $f_1(x) := \min(2\lfloor x \rfloor, \lfloor x + \frac{1}{2}\rfloor)$. On $(0, 1)$, $f_1(x) = 0$; for all $x \ge 1$, $\lfloor x + \frac{1}{2}\rfloor \le \lfloor x \rfloor + 1 \le 2\lfloor x \rfloor$, so $f_1(x) = \lfloor x + \frac{1}{2}\rfloor$, with jumps $+1$ at $x = 1$ and $+1$ at $x = \frac{2m - 1}{2}$ for every integer $m \ge 2$ ($\frac{3}{2}, \frac{5}{2}, \dots$). By (3.3):
  $$\frac{\deg(g_M^{(1)})}{M^2} = \frac{2}{\pi^2}\left(1 + \sum_{m=2}^\infty \frac{4}{(2m - 1)^2}\right) + o(1) = \frac{2}{\pi^2}\left(1 + 4\left(\frac{\pi^2}{8} - 1\right)\right) + o(1) = 1 - \frac{6}{\pi^2} + o(1).$$
- *Combined saving:* Summing the two coprime divisors and applying Lemma P321(b) (since the sum of multiplicities is $O(M \log M)$) yields
  $$\log_b g_M(b) = C_{\mathrm{tot}} M^2 + O_b(M \log M), \qquad C_{\mathrm{tot}} := \left(\frac{4}{3} - \frac{80}{9\pi^2}\right) + \left(1 - \frac{6}{\pi^2}\right) = \frac{7}{3} - \frac{134}{9\pi^2} = 0.82477348\ldots > 0.$$

*Step 5 (Conclusion).*
Applying Lemma P321(c) with $a_M = M^2 \log b$, $\alpha = 6 - C_{\mathrm{tot}}$, and $\beta = C_{\mathrm{tot}} > 0$ (since $E_s(M) - D_s(M) = O(M)$) proves that $\xi \notin \mathbb{Q}$ and
$$\mu(\xi) \le 1 + \frac{6 - C_{\mathrm{tot}}}{C_{\mathrm{tot}}} = \frac{6}{C_{\mathrm{tot}}} = \frac{6}{\frac{7}{3} - \frac{134}{9\pi^2}} = \frac{54\pi^2}{21\pi^2 - 134} = 7.2747246211910455\ldots \qquad \square$$

*Remark.* At $k = \kappa M$ with $\kappa \neq 1$, one has $E_s(M) - D_s(M) = -(\kappa - 1)^2 M^2 + O(M)$ for $\kappa > 1$ and $-2(\kappa - 1)^2 M^2 + O(M)$ for $\kappa < 1$, so $\kappa = 1$ is the unique point where $E_s - D_s$ achieves its maximum $0$. Tuning $\kappa$ slightly below $1$ (around $\kappa \approx 0.95$) trades a small quadratic loss $-2(\kappa - 1)^2$ for a slightly larger $g_M^{(1)}$ slope, lowering $7.2747\ldots$ marginally to $\approx 7.215$ at the cost of a substantially messier constant; we keep $\kappa = 1$ for its clean closed form.

---

## 5. Negative probe on core second-order families and sharper observed window bound

**Observation M100 (verified).**

(a) *(First-order Heine search on census series.)* Testing $16$ $q$-series from our census and mock-theta work ($\psi_1, \psi_0, \psi_1^*, \psi_0^*, F_1(1, 1), F_3(1, 1), f_0, f_1, f_0^*, \mathcal{O}(q), \mathcal{O}(-q), R_G, R_0$, plus $\sigma, \sigma^*$) against first-order inhomogeneous $q$-difference equations $(a_0 + a_1 q^j) Y(z) + (b_0 + b_1 q^j) Y(qz) = c_0 + c_1 q^j$ across $48$ candidate normalizations yielded **zero** first-order hits outside the known Heine series ($\sigma, \sigma^*$ and the $W_2, L$ companions above).

(b) *(Second-order Type I Hermite–Padé probe.)* For five core second-order families in our census — our $z$-family $F(z; q) = \sum_{n \ge 0} z^n q^{n(n+1)/2}(-q; q)_n$ at $z = 1$ ($\psi_1$) and $z = -1$ ($\psi_1^*$), the BLR $y = q$ series $\mathfrak{F}(z, q; q) = \sum_{n \ge 0} z^n q^{n(n+1)/2}(q; q)_n$, the fifth-order mock theta family $f_0(z; q) = \sum_{n \ge 0} z^n q^{n^2}/(-q; q)_n$, and the Rogers–Fine / $\mathcal{O}$ family $\mathcal{O}(z; q) = \sum_{n \ge 0} z^n q^{n(n+1)}/(q; q^2)_{n+1}$ — we computed exact Type I Hermite–Padé approximants $P_0(z) + P_1(z) Y(z) + P_2(z) Y(qz) = O(z^{3M+2})$ over $\mathbb{Q}(q)$ for $M = 2, 3, 4$, cleared denominators to primitive integer polynomials in $\mathbb{Z}[q]$ after $k$-step acceleration ($k \in \{0, M, 2M\}$), and factored $\gcd(P_0, P_1, P_2)$ against $\Phi_d(q)$ ($d \le 40$). In **every** case tested, the cyclotomic content was **identically zero** (`deg(cyc) = 0`), in stark contrast to the quadratic growth $c M^2$ observed for $G_a(z; Q)$ and Krisman's $f(q)$. The apparent obstruction is structural: in the second-order $q$-difference recursion, the $3\times 3$ acceleration matrix does not produce a scalar factor $V_k(q) = \prod (1 - z_i)$ annihilating both inhomogeneous and homogeneous coefficients simultaneously modulo $\Phi_d^{N_d}$.

(c) *(Sharper observed window multiplicity for $W_2$ and $L$.)* In Lemma P322(b), our proved window multiplicity is $n_0(p) = \max(\lfloor M/p\rfloor, \lfloor 2M/p\rfloor - 2)$, coming from applying $\lfloor x \rfloor + \lfloor y \rfloor + \lfloor z \rfloor \ge \lfloor x + y + z \rfloor - 2$ to the three Pochhammer blocks of $p_m$. Direct verification of all $M \le 35$ and all odd $r \le M$ (for $W_2$) and even $e \le M$ (for $L$) shows **zero failures** of the stronger bound
$$v_{\Phi_{2p}}(e_j), \; v_{\Phi_{2p}}(p_m) \ge \max\left(\left\lfloor\frac{M}{p}\right\rfloor, \; \left\lfloor\frac{2M}{p}\right\rfloor - 1\right).$$
(In $W_2$ and $L$, the three blocks in $p_m$ are not independent: the start of $(-q^{s+2(m-j)}; q^2)_{2M-m}$ shifts rigidly with the end of $(q^2; q^2)_{m-j}$, preventing all three remainders from simultaneously triggering a $-2$ loss.) If proved for all $M$, the jump series for $f_0^{\mathrm{sharp}}(x) = \max(\lfloor x \rfloor, \lfloor 2x \rfloor - 1)$ would start at $m = 3$ ($x = \frac{3}{2}$) instead of $m = 4$ ($x = 2$), increasing $C_{g_0}$ by $\frac{2}{\pi^2} \cdot \frac{4}{9} = \frac{8}{9\pi^2}$ and sharpening Theorem 254 from $\frac{54\pi^2}{21\pi^2 - 134} = 7.2747\ldots$ to
$$\frac{54\pi^2}{21\pi^2 - 126} = 6.5585134045\ldots$$
(In Check 4 of `cyclotomic_irrationality.py`, $\deg(\gcd(B, A))$ already exceeds $\deg(g_M^{(0)} g_M^{(1)})$ by $26$ at $M = 10$ for $W_2$ and $12$ at $M = 10$ for $L$, matching this extra window content plus small sporadic factors.)

---

## 6. Verification summary

`psi_star/v239/cyclotomic_irrationality.py` (run log in `psi_star/v239/run_log.txt`, 9.81 s, all 5 checks passed):
1. **Check 1 (Lemmas P320 & P322 symbolic):** Symbolic `sympy` verification over $\mathbb{Q}(a, Q)$ of the $q$-difference equation, exact Padé vanishing for $M + 1 \le m \le 2M$, and closed-form remainder $r_m^{\mathrm{full}}$ for $M = 1, 2, 3$; plus symbolic verification of the $Q_M(z; 0, Q)$ expansion, the closed form for $S_{M, M}(r)$, and the palindromic identity (4.3) for $M = 2, 3$.
2. **Check 2 (Series specializations):** 400-digit `mpmath` verification at $b = 2, 3$ to $< 10^{-220}$ of $(1/b; 1/b)_\infty = 1 - q G_0(q; q)$, $\sigma^*(1/b) = -2q G_0(q; q^2)$, $W_2(1/b) = \frac{-2q}{1+q} G_{-q^3}(q; q^2)$, and $L(1/b) = \frac{q}{1+q^2} G_{-q^4}(q; q^2)$.
3. **Check 3 (Theorems 252 & 253):** Exact `python-flint` polynomial construction at $M = 4, 6, 8, 10$ ($k = \lfloor 3M/2 \rfloor$, $b = 2$). Verified $\deg B, \deg A \le D_\delta(M, k)$, **exact equality** $\gcd(B, A) = \pm g_M$ in $\mathbb{Z}[q]$, exact integer divisibility by $g_M(b)$, non-proportionality $\Delta_M \neq 0$, and observed exponents approaching the proved rational-in-$\pi^2$ bounds ($2.757 \to 2.842035\ldots$ for $\sigma^*$; $2.171 \to 2.282804\ldots$ for Euler).
4. **Check 4 (Theorem 254):** Exact `python-flint` polynomial construction for $W_2(1/2)$ and $L(1/2)$ at $M = 4, 6, 8, 10$ ($k = M$). Verified $\deg_q(p_m) \le 4M^2 + 2(s - 1)M - m(m + s - 1)$, $\deg B, \deg A \le D_s(M)$, $\gcd(g_M^{(0)}, g_M^{(1)}) = 1$, exact divisibility of $B$ and $A$ by $g_M^{(0)} g_M^{(1)}$ in $\mathbb{Z}[q]$ and at $q = 2$, non-proportionality, and observed exponents $\mu_{\mathrm{obs}} \in [4.47, 6.04]$ below the proved bound $7.27472462\ldots$.
5. **Check 5 (Planted rational negative control):** Replacing $\sigma^*(1/2)$ by its 8-term rational truncation gives $\log_2 |q_{10} \xi_{\mathrm{rat}} - p_{10}| = +638.74 > 0$ at $M = 10, k = 15$, failing the decay hypothesis cleanly.
