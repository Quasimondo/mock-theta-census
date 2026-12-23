# Irrationality exponents of Euler's product, of Ramanujan's third-order mock theta functions and of related q-series at q = 1/b

**Research announcement. Draft v1, 18 December 2026.**

Mario Klingemann (direction), with AI models: the proofs were written by Gemini Neon (in Antigravity); they were read for soundness by Claude Fable 5.2 (Anthropic), which wrote this announcement, and rechecked by a second model, Claude Opus 5.5, with separate code.

**Status of this draft.** Every proof behind this announcement was written by an AI model. None has been verified by a mathematician. (Added 23 December 2026: since this draft was written, Theorems 1 to 4 and the divisor lemmas of §3 have been formalised in Lean 4 with Mathlib by a further AI session, in the forms of Theorems 252 to 257, 261, 262 and Corollary 105 of the repository; Lean reports only its three standard axioms, and each Lean statement was compared with the text, see [`docs/lean-review.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/lean-review.md) and [`lean/lean-status.json`](https://github.com/Quasimondo/mock-theta-census/blob/main/lean/lean-status.json).) "Proved" below means that a complete argument is written in the repository; it does not mean refereed. The method is not ours: the Padé approximants and their iteration are due to Matala-aho and Väänänen [MV], and the idea of dividing a common cyclotomic factor out of them is due to Krisman [K1] (December 2026). The search of the literature is partial (§5), and nothing here is a claim of priority. Corrections are welcome: [github.com/Quasimondo/mock-theta-census](https://github.com/Quasimondo/mock-theta-census).

**Origin and acknowledgement.** This work was prompted by S. Krisman's preprint [K1] of 11 December 2026 and would not exist without it. Its Remark 5.7 asks for the congruence argument at other parameters; the results below are an answer for the parameters of §3.3, with the same approximants. The Hermite–Padé versions asked for there are not attempted. We thank the authors of [MV] and [K1] for methods written out explicitly enough to be followed step by step.

**Keywords.** irrationality exponent, irrationality measure, Euler's product, q-Pochhammer symbol, partition generating function, mock theta functions, third-order mock theta functions, Ramanujan, false theta functions, q-series, Padé approximation, q-difference equations, cyclotomic polynomials, Eisenstein integers, Maass forms, Diophantine approximation.

---

## Abstract

For an irrational real number $\xi$, the irrationality exponent $\mu(\xi)$ is the supremum of the $\mu$ for which $|\xi-p/q|<q^{-\mu}$ has infinitely many rational solutions; $\mu(\xi)\ge 2$ always, and $\mu(\xi)=2$ for almost all $\xi$. We announce upper bounds for values of classical $q$-series at $q=1/b$, for every integer $b$ with $|b|\ge 2$:

- Euler's product: $\mu\bigl(\prod_{n\ge1}(1-b^{-n})\bigr)\le \dfrac{41\pi^2}{21\pi^2-30}=2.2828\ldots$. The best earlier bound that we found is $7/3$, proved by Bundschuh in 1969/70 [B] and described as the best known in a paper accepted in 2023 [LL].
- All seven third-order mock theta functions of Ramanujan and Watson: $\mu\le 3$ for $f,\phi,\psi,\nu,\omega$ and $\mu\le 168/53=3.1698\ldots$ for $\chi,\rho$, against $7/2$ and $2+\sqrt2$ from [MV]. For $f(1/b)$ with $b\ge 2$ the bound $3$ is Krisman's [K1].
- Cohen's function $\sigma^*$: $\mu\le 2.8420\ldots$; the false theta function $\Psi_3$: $\mu\le 7/3$; two $q$-series attached to Maass forms of $\mathbb{Q}(\sqrt2)$: $\mu\le 6.5038\ldots$.

The proofs follow [MV] and [K1]: explicit diagonal Padé approximants of a $q$-series in a second variable $z$, moved to the point of interest by iterating a $q$-difference equation, and then divided by a common product of cyclotomic polynomials in $q$. What is added here are further sources of such common factors (§3), among them one that needs the identity $1+\omega_3+\omega_3^2=0$ and approximants with coefficients in the Eisenstein integers.

---

## 1. Notation

Throughout, $b$ is an integer with $|b|\ge 2$ and $q=1/b$, so negative $q$ is included. $(a;q)_n=\prod_{i=0}^{n-1}(1-aq^i)$, $\Phi_d$ is the $d$-th cyclotomic polynomial, $\omega_3=e^{2\pi i/3}$. The functions are

```math
f(q)=\sum_{n\ge0}\frac{q^{n^2}}{(-q;q)_n^2},\qquad \phi(q)=\sum_{n\ge0}\frac{q^{n^2}}{(-q^2;q^2)_n},\qquad \psi(q)=\sum_{n\ge1}\frac{q^{n^2}}{(q;q^2)_n},
```

```math
\chi(q)=\sum_{n\ge0}\frac{q^{n^2}(-q;q)_n}{(-q^3;q^3)_n},\qquad \omega(q)=\sum_{n\ge0}\frac{q^{2n^2+2n}}{(q;q^2)_{n+1}^2},
```

```math
\nu(q)=\sum_{n\ge0}\frac{q^{n^2+n}}{(-q;q^2)_{n+1}},\qquad \rho(q)=\sum_{n\ge0}\frac{q^{2n^2+2n}(q;q^2)_{n+1}}{(q^3;q^6)_{n+1}}
```

(Ramanujan's four and Watson's three mock theta functions of order three),

```math
\sigma^*(q)=2\sum_{n\ge1}\frac{(-1)^nq^{n^2}}{(q;q^2)_n},\qquad \Psi_3(q)=\sum_{n\ge0}(q;q^2)_n\,q^n=\sum_{k\ge0}(-1)^k\bigl(q^{k(3k+2)}+q^{(k+1)(3k+1)}\bigr),
```

```math
W_2(q)=\sum_{n\ge1}\frac{(-1;q^2)_n(-q)^n}{(q;q^2)_n},\qquad L(q)=\sum_{n\ge1}\frac{(q^2;q^2)_{n-1}\,q^n}{(-q^2;q^2)_n}.
```

$\sigma^*$ is the companion of Ramanujan's $\sigma$ in the work of Andrews, Dyson, Hickerson and Cohen [ADH], [C]; $W_2$ (Corson, Favero, Liesinger, Zubairy [CFLZ]) and $L$ (Li, Ngo, Rhoades [LNR]) play the same role for Maass forms attached to $\mathbb{Q}(\sqrt2)$.

## 2. Results

**Theorem 1 (proved).** For every integer $b$ with $|b|\ge2$, the number $(1/b;1/b)_\infty=\prod_{n\ge1}(1-b^{-n})$ is irrational and

```math
\mu\bigl((1/b;1/b)_\infty\bigr)\le\frac{41\pi^2}{21\pi^2-30}=2.28280445\ldots
```

*Remark (classical).* The irrationality exponent does not change under $\xi\mapsto(r\xi+s)/(t\xi+u)$ with rational $r,s,t,u$, $ru-st\ne0$. So the same bound holds for $\sum_{n\ge0}p(n)\,b^{-n}=1/(1/b;1/b)_\infty$, the generating function of the partition numbers at $1/b$. By the pentagonal number theorem the product itself is the theta-type series $\sum_{n\in\mathbb{Z}}(-1)^nb^{-n(3n-1)/2}$.

**Theorem 2 (proved).** For every integer $b$ with $|b|\ge2$, the numbers $\sigma^*(1/b)$ and $\Psi_3(1/b)$ are irrational and

```math
\mu\bigl(\sigma^*(1/b)\bigr)\le\frac{1025\pi^2}{525\pi^2-1622}=2.84203519\ldots,\qquad \mu\bigl(\Psi_3(1/b)\bigr)\le\frac73 .
```

**Theorem 3 (proved).** For every integer $b$ with $|b|\ge2$, the seven numbers $f(1/b),\phi(1/b),\psi(1/b),\nu(1/b),\omega(1/b),\chi(1/b),\rho(1/b)$ are irrational and

```math
\mu\le 3\ \text{ for } f,\phi,\psi,\nu,\omega,\qquad \mu\le\frac{168}{53}=3.16981\ldots\ \text{ for }\chi,\rho .
```

**Theorem 4 (proved).** For every integer $b$ with $|b|\ge2$, the numbers $W_2(1/b)$ and $L(1/b)$ are irrational and

```math
\mu\bigl(W_2(1/b)\bigr),\ \mu\bigl(L(1/b)\bigr)\le\frac{4\pi^2}{5\pi^2+8-\sqrt{(\pi^2+8)(35\pi^2+96)/3}}=6.50379809\ldots
```

**Earlier bounds that we know.** In each row, "earlier" is the best bound we found in the literature (§5); none of our bounds is claimed to be sharp, and the true exponent is expected to be 2 in every case (heuristic; for $\sigma(1/b)$ and $f(1/b)$ this is conjectured in [K1], Remark 5.6).

| value at $q=1/b$ | this announcement | earlier | source |
|:--|:--|:--|:--|
| $(q;q)_\infty$ | $2.2828\ldots$ | $7/3$ | [B] |
| $\Psi_3$ | $7/3$ | $2+\sqrt2$ | [MV] |
| $\sigma^*$ | $2.8420\ldots$ | $2+\sqrt2$ | [MV] |
| $f$ | $3$ | $3$ ($b\ge2$); $7/2$ ($b\le-2$) | [K1]; [MV] |
| $\omega$ | $3$ | $7/2$ | [MV] |
| $\phi$, $\psi$, $\nu$ | $3$ | $2+\sqrt2$ | [MV] |
| $\chi$, $\rho$ | $168/53$ | $7/2$ | [MV] |
| $W_2$, $L$ | $6.5038\ldots$ | none found | |

Notes to the table. For Euler's product, $7/3$ is made explicit in [LLM] and is called the best known bound in [LL] (2023). The bounds from [MV] are those of two cases of its Theorem 1: $7/2$ for series $\sum z^n/(c;q)_n$ and $2+\sqrt2$ for series $\sum(a;q)_nz^n$. [MV] names $f$, $\phi$, $\chi$ (with $7/2$) and $\psi$ (with $2+\sqrt2$); $\omega$, $\rho$, $\nu$, $\Psi_3$, $\sigma^*$ are not named there but have the forms of §3.1, and so has $\phi$ with the better $2+\sqrt2$. For $\sigma$, the companion of $\sigma^*$, the bound $2.8420\ldots$ for $b\ge2$ is in [K1]. $W_2$ and $L$ are not among the cases of [MV]; we did not search beyond §5, and their irrationality alone may follow from general theorems on $q$-difference equations.

Irrationality of the seven mock theta values (without a measure) is in Mingarelli [Mi] by a different method.

## 3. The method, and what is added

**3.1 The frame (from [MV] and [K1]).** Each function above is, up to a rational affine change, a value $\Xi(z_0;q)$ of one of three series in a second variable,

```math
G_a(z;Q)=\sum_{n\ge0}\frac{(Q;Q)_n}{(a;Q)_n}z^n,\qquad H_u(z;Q)=\sum_{n\ge0}(u;Q)_nz^n,\qquad F_c(z;Q)=\sum_{n\ge0}\frac{z^n}{(c;Q)_n},
```

with $Q=q^\delta$, $\delta\in\{1,2\}$: for instance $(q;q)_\infty=1-qG_0(q;q)$, $\sigma^*(q)=-2qG_0(q;q^2)$, $\psi(q)=qH_{-q^2}(q;q^2)$, $\Psi_3(q)=H_q(q;q^2)$, $f(q)=2-F_{-q}(-q;q)$, $\omega(q)=F_{q^3}(q;q^2)/(1-q)$, and $\chi$, $\rho$ are values of $F_c$ with $c$ and $z$ multiplied by cube roots of unity (Fine's transformations, as in [MV, §5]). Each series satisfies a first-order $q$-difference equation in $z$ and has explicit diagonal Padé approximants $Q_M(z)\Xi(z)-P_M(z)=O(z^{2M+1})$ with remainder in closed form ([MV], Lemma 1). Applying the $q$-difference equation $k=\lfloor\kappa M\rfloor$ times moves the approximation from $Q^kz_0$ to $z_0$ ([MV], §4) and gives polynomials $B_M,A_M$ in $q$ and constants $c_M\ne0$ with

```math
\deg B_M,\ \deg A_M\le D\,M^2+O(M),\qquad B_M(q)\,\Xi(z_0;q)-A_M(q)=c_M\,q^{E M^2+O(M)}(1+o(1))
```

If a product $g_M$ of cyclotomic polynomials of degree $C\,M^2+O(M\log M)$ divides both $B_M$ and $A_M$, then the reversed polynomials, evaluated at $b$ and divided by $g_M(b)$, are integers $q_M,p_M$ with $|q_M|\le|b|^{(D-C)M^2+o(M^2)}$ and $|q_M\xi-p_M|=|b|^{-(E-D+C)M^2+o(M^2)}$, and so

```math
\mu\le\frac{E}{E-D+C}.
```

Without $g_M$ this is the method of [MV]; the division by $g_M$ is the idea of [K1], who carries it out for $\sigma$ ($G_0$ at $z=-q$, $Q=q$) and for $f$.

**3.2 Sources of common cyclotomic factors.** The divisors used are of five kinds; (i) and (ii) are of the kinds used in [K1], (iii) to (v) are, as far as we found, new.

(i) *Window divisors.* Every coefficient of $Q_M$ and $P_M$ contains a block of at least $M$ consecutive factors $1\pm\epsilon q^{\text{linear in }i}$, and a block of that length meets each residue class modulo $d$ at least $\lfloor M/d\rfloor$ times.

(ii) *Divisors after the iteration.* The Gaussian binomial coefficients in $Q_M$, evaluated at $Q^kz_0$, give $\Phi_d^{N_d}$ with $N_d=\min(\lfloor (M+1)/d\rfloor+\lfloor M/d\rfloor,\ \nu_d(k))$, where $\nu_d(k)$ counts the iteration steps $i<k$ with $d\mid\delta i+1$.

(iii) *Rationality modulo $\Phi_d^N$* (for $H_u$; Lemma P323 of the repository). Modulo $\Phi_d(q)^N$ the power series $H_u(z;q^2)$ is a rational function of $z$, with denominator a power of $\Delta_p(z)=(z;q^2)_p-(-u)^pq^{p(p-1)}z^p$, $p=d/\gcd(d,2)$. Comparing this with the Padé relation gives $\Phi_d^{\lfloor M/p\rfloor}\mid B_M,A_M$ for all $d$, of either parity. For $\psi,\phi,\nu$ this gives $C=1/3$.

(iv) *A resonance* (for $F_c$; Lemma P328 (c)). If $3\nmid d$, $(c;Q)_n$ is prime to $\Phi_d$ and $c^p+z^p\equiv1\pmod{\Phi_d(q)}$ with $p=d/\gcd(d,\delta)$, then $\Phi_d^{\lfloor M/(2p)\rfloor}$ divides $Q_M(z)$ and $P_M(z)$. For $\chi$ and $\rho$ one has $c^p=-\omega_3^{\,p}$ and $z^p=-\omega_3^{\,2p}$ at the roots of $\Phi_d$, so the condition is $1+\omega_3+\omega_3^2=0$. Here $B_M,A_M\in\mathbb{Z}[\omega_3][q]$, the divisor lies in $\mathbb{Z}[q]$, and the criterion is applied to approximants in the Eisenstein integers, which works because a non-zero Eisenstein integer has absolute value at least 1. A control with the same $c$ and a $z$ without the resonance loses the factor (numerical, second model).

(v) *Two coprime divisors and the number of iterations.* For $W_2$ and $L$ ($G_a$ with $a=-q^3,-q^4$, $Q=q^2$) a window divisor on even indices and a divisor of kind (ii) on odd indices are coprime and are used together (Lemmas P322, P324). With $k=\lfloor\kappa M\rfloor$ one has $D=4+2\kappa^2$, $E=2+4\kappa$, $C=\tfrac43-\tfrac6{\pi^2}+\kappa^2\bigl(1-\tfrac8{\pi^2}\bigr)$ for $\tfrac12\le\kappa\le1$, and the bound is least at $\kappa^*=0.93478\ldots$, a root of a quadratic equation; this is Theorem 4.

**3.3 The constants.**

| function | series, $z_0$ | $\kappa$ | $D$ | $E$ | $C$ | bound |
|:--|:--|:--|:--|:--|:--|:--|
| $(q;q)_\infty$ | $G_0(q;q)$ | $3/2$ | $29/8$ | $41/8$ | $\tfrac98-\tfrac{15}{4\pi^2}$ | $2.2828\ldots$ |
| $\sigma^*$ | $G_0(q;q^2)$ | $3/2$ | $29/4$ | $41/4$ | $\tfrac94-\tfrac{811}{50\pi^2}$ | $2.8420\ldots$ |
| $\Psi_3$ | $H_q(q;q^2)$ | $1$ | $5$ | $7$ | $1$ | $7/3$ |
| $\psi,\phi,\nu$ | $H_u(z_0;q^2)$ | $1$ | $5$ | $7$ | $1/3$ | $3$ |
| $f$ | $F_{-q}(-q;q)$ | $1$ | $5/2$ | $7/2$ | $1/6$ | $3$ |
| $\omega$ | $F_{q^3}(q;q^2)$ | $1$ | $5$ | $7$ | $1/3$ | $3$ |
| $\chi$ | $F_{-q\omega_3}(-q\omega_3^2;q)$ | $1$ | $5/2$ | $7/2$ | $\tfrac1{24}+\tfrac1{16}=\tfrac5{48}$ | $168/53$ |
| $\rho$ | $F_{q^3\omega_3}(q\omega_3^2;q^2)$ | $1$ | $5$ | $7$ | $\tfrac1{12}+\tfrac18=\tfrac5{24}$ | $168/53$ |
| $W_2$, $L$ | $G_{-q^s}(q;q^2)$, $s=3,4$ | $0.93478\ldots$ | $5.7476\ldots$ | $5.7391\ldots$ | $0.8909\ldots$ | $6.5038\ldots$ |

The numbers $\pi^2$ come from $\sum_{d\le x}\varphi(d)\sim\tfrac{3}{\pi^2}x^2$, applied at the steps of the multiplicities $N_d$ as functions of $M/d$; where the multiplicity is $\lfloor M/d\rfloor$ on a set of $d$ given by congruences, $\sum_{d\mid n}\varphi(d)=n$ gives rational constants instead. For Euler's product the only divisor is (ii), at $Q=q$, where all $d$ contribute; this is the argument of [K1] for $\sigma$ at the point $z=+q$ in place of $z=-q$.

**3.4 The number of iterations (proved, with a limitation).** For each family the bound $E/(E-D+C)$ was minimised over $\kappa>0$ (Theorem 261 of the repository). Only for $W_2$ and $L$ does the minimum differ from the choice made first ($\kappa=3/2$ for $G_0$, $\kappa=1$ for the others). The limitation: $C(\kappa)$ is the degree of the divisor that is *proved*, not of the true greatest common divisor of $B_M$ and $A_M$. In the tests of the second model the two agree for $f,\omega,\chi,\rho$ ($M\le24$), and for $W_2$ at $M=12$ the true divisor exceeds the proved one by a constant degree 17 for $k=9,\dots,14$.

**3.5 Negative $b$.** For $q=-1/b$ the terms are no longer positive. The size of $B_M(1/b)$ and of the remainder is controlled through the ratio of consecutive terms, and $\log_{|b|}|\Phi_d(b)|=\varphi(d)+O_b(1)$ holds for negative $b$ as well (Lemma P328 (a)).

## 4. What has been checked

Proved, in the sense of the status note: Theorems 1 to 4. The second model (Claude Opus 5.5) rechecked every lemma and theorem with code of its own that shares nothing with the scripts of the first: the Padé identities as exact identities; every claimed divisibility in the actual polynomials (for (iv) up to $M=24$, where the bound of Lemma P328 (c) is attained, so it cannot be raised in general); $B_M\xi-A_M$ against the closed form of the remainder at $b=\pm2,\pm3$; the degree constants by direct summation; and the minimisation over $\kappa$ on a grid without the closed formulas. It found no gap; its reports are the fifth line of each addendum (§6). Observed exponents at finite $M$ lie below the bounds and rise slowly toward them (at $M=24$: about $2.9$ for $f$, $2.95$ for $\omega$, $3.0$ to $3.1$ for $\chi$ and $\rho$); this is numerical and proves nothing about the limit.

## 5. Relation to the literature, and what is not claimed

- **Not claimed:** the Padé approximants of $G_a$, $H_u$, $F_c$ and the iteration of the $q$-difference equation. They are Lemma 1 and §4 of Matala-aho and Väänänen [MV], who obtain $7/2$ for the case $\sum z^n/(c;q)_n$ (hence for $f,\phi,\chi$, and, although not named there, $\omega,\rho$), $2+\sqrt2$ for $\sum(a;q)_nz^n$ (hence for $\psi$, and, through the forms of §3.1, for $\phi$, $\nu$, $\Psi_3$, $\sigma$, $\sigma^*$) and $7/3$ for the $q$-exponential function. Their results hold over number fields and $p$-adically; ours are for $q=1/b$, $b\in\mathbb{Z}$, only.
- **Not claimed:** the division by cyclotomic factors. Krisman's preprint [K1] of 11 December 2026 (unrefereed, written with AI models, like this announcement) proves $\mu(\sigma(1/b))\le 2.8420\ldots$ and $\mu(f(1/b))\le3$ for $b\ge2$ in this way and asks for extensions. Theorem 1 is that argument at a different point; we found Euler's product neither in [K1] nor in its companion [K2] on theta values.
- **Euler's product.** $7/3$ is due to Bundschuh [B]; Leinonen, Leinonen and Matala-aho [LLM] make it explicit and call it "a record holding result" (2014), and Leinonen and Leinonen [LL] (accepted July 2023) say it is still the best known. Their smaller number $2.1547\ldots$ concerns approximations by fractions $b^s/N$ only and is not an irrationality exponent. Our search for later work (web search and the Hexagon repository, 18 December 2026) found none; it is not exhaustive.
- **$\Psi_3$.** By its second form $\Psi_3(1/b)$ is a sum of two values of partial theta series. Bounds for such values from the literature on the Tschakaloff function may give something for $\Psi_3$ that we have not found; we compare only with [MV].
- **Related recent work** on other $q$-series, by different approximants: Koizumi and Yokoi [KY]; Krisman [K2].
- **Open.** (1) Whether the proved divisors are the full common factor as $M\to\infty$ (§3.4); if so, these approximants cannot give more. (2) $q=a/b$ and algebraic $q$, as in [MV]. (3) Second-order mock theta functions and the fifth-order functions: their natural series are not of the three types of §3.1. (4) Any lower bound above 2, or the proof that $\mu=2$, for a single one of these numbers.

## 6. Where the proofs are

- Theorem 1 is Theorem 253 of [`docs/addendum-v239.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v239.md), with Theorem 261 (a) of [`docs/addendum-v243.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v243.md) for negative $b$.
- Theorem 2 is Theorem 252 of v239 and Theorem 256 of [`docs/addendum-v240.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v240.md), with Theorem 261 (b), (d).
- Theorem 3 is Theorem 255 of v240 ($\psi,\phi,\nu$) and Theorem 262 with Corollary 105 of v243 ($f,\omega,\chi,\rho$).
- Theorem 4 is Theorem 261 (e) of v243, which sharpens Theorem 254 of v239 ($7.2747\ldots$) and Theorem 257 of v240 ($6.5585\ldots$).
- The lemmas: P320 to P322 (v239), P323, P324 (v240), P328 (v243). All three addenda were written by Gemini Neon on 18 December 2026; each begins with the report of the independent check and with a reading note that lists what was corrected.
- Scripts and logs: [`psi_star/v239/`](https://github.com/Quasimondo/mock-theta-census/tree/main/psi_star/v239), [`psi_star/v240/`](https://github.com/Quasimondo/mock-theta-census/tree/main/psi_star/v240), [`psi_star/v243/`](https://github.com/Quasimondo/mock-theta-census/tree/main/psi_star/v243); in each, `check_v*.py` is the independent check.
- The record of the literature searches: [`docs/novelty-markers.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/novelty-markers.md) and [`docs/library.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/library.md). A misprint in [MV] that we met is in [`docs/errata.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/errata.md).
- These results came out of a computational census of Ramanujan-style q-series; the census and a map of all results are at [quasimondo.github.io/mock-theta-census](https://quasimondo.github.io/mock-theta-census/).

## References

- [ADH] G. E. Andrews, F. J. Dyson, D. Hickerson, Partitions and indefinite quadratic forms, Invent. Math. 91 (1988) 391–407.
- [B] P. Bundschuh, Ein Satz über ganze Funktionen und Irrationalitätsaussagen, Invent. Math. 9 (1969/70) 175–184; not seen, quoted here from [LLM] and [LL].
- [C] H. Cohen, q-identities for Maass waveforms, Invent. Math. 91 (1988) 409–422.
- [CFLZ] D. Corson, D. Favero, K. Liesinger, S. Zubairy, Characters and q-series in $\mathbb{Q}(\sqrt2)$, J. Number Theory 107 (2004) 392–405; not seen, the series is quoted from [LNR].
- [K1] S. Krisman, Cyclotomic content of q-Padé approximants and the irrationality exponents of Ramanujan's $\sigma(1/b)$ and of the mock theta value $f(1/b)$, preprint, Hexagon 2612.01216v1, 11 December 2026.
- [K2] S. Krisman, Cyclotomic content of Tschakaloff–Padé approximants and the irrationality exponents of $\theta_3(1/b)$, $\theta_4(1/b)$, $\psi(1/x)$, preprint, Hexagon 2612.01210v1, 11 December 2026 (abstract seen).
- [KY] J. Koizumi, A. Yokoi, Apéry-type approximations and irrationality measures for certain q-series, arXiv:2608.26918 (2026; seen in summary only).
- [LL] L. Leinonen, M. Leinonen, On restricted approximation measures of Jacobi's triple product, Ramanujan J. 63 (2024) 1–12.
- [LLM] L. Leinonen, M. Leinonen, T. Matala-aho, On approximation measures of q-exponential function, arXiv:1412.4115.
- [LNR] Y. Li, H. T. Ngo, R. C. Rhoades, Renormalization and quantum modular forms, Part I: Maass wave forms, arXiv:1311.3043.
- [Mi] A. B. Mingarelli, On the irrationality of Ramanujan's mock theta functions and other q-series at an infinite number of points, arXiv:0712.4002 (abstract seen).
- [MV] T. Matala-aho, K. Väänänen, On Diophantine approximations of mock theta functions of third order, Ramanujan J. 4 (2000) 13–28.

## How to cite

M. Klingemann, with Gemini Neon (Google), Claude Fable 5.2 and Claude Opus 5.5 (Anthropic), *Irrationality exponents of Euler's product, of Ramanujan's third-order mock theta functions and of related q-series at q = 1/b*, research announcement, draft v1, 18 December 2026. https://quasimondo.github.io/mock-theta-census/draft-irrationality-exponents-v1.html
