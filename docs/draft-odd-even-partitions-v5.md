# A parity term in the number of odd-even partitions, governed by the volume of the ideal tetrahedron

**Research announcement. Draft v5, 18 December 2026.** (Draft v2 of 6 December stated the results of §2 as conjectures; they are now theorems, and the text is rearranged accordingly. Since v4 a weaker form of Theorem 1 is formalised in Lean 4, see the end of §4; v5 brings that paragraph up to date: both series cut, and the coefficients identified with $\alpha_j,\beta_j$. The formulas and numbers are unchanged.)

Mario Klingemann (direction), with AI models: the mathematics and the text were produced by Claude Fable 5.2 (Anthropic); a second model, Claude Opus 5.5, reread every proof and recomputed the numbers with its own code; its reports are in the repository.

**Status of this draft.** Theorems 1 and 2 have complete written proofs in the repository (the addenda named in §4), several of them computer-assisted (inequalities certified in ball arithmetic). Every addendum named here was rechecked by the second AI model with its own code, the last on 16 December 2026; no gap was found. A weaker form of Theorem 1, with both series cut and an error $O(e^{0.994\sqrt n})$, and the parity term to every fixed order are formalised in Lean 4 and accepted by its kernel (§4, at the end); the sharp form of Theorem 1 and Theorem 2 are not. **No proof has been verified by a mathematician.** Conjecture 3 is open. The search of the literature is partial, and nothing here is a claim of priority. Corrections are welcome: [github.com/Quasimondo/mock-theta-census](https://github.com/Quasimondo/mock-theta-census).

**Keywords.** odd-even partitions, partitions with alternating parity, partition asymptotics, Nahm sums, asymptotics at roots of unity, circle method, Clausen function, volume of the ideal tetrahedron, state integrals, quantum dilogarithm, Ramanujan's lost notebook.

---

## Abstract

Let OE(n) be the number of partitions of n whose parts alternate in parity, with the smallest part odd (Andrews). Jang proved $\mathrm{OE}(n)\sim e^{\pi\sqrt{n/5}}/(2\sqrt5\,n^{3/4})$. We prove a second term: the counts for even and for odd n differ by an oscillating term of size $n^{-3/4}e^{\sqrt{\mathrm{Cl}_2\,n}}$, where $\mathrm{Cl}_2=\mathrm{Cl}_2(\pi/3)=1.0149416\ldots$ is the volume of the regular ideal tetrahedron. It comes from the point $q=-1$ of the generating function, where the exponent of the expansion is purely imaginary. More precisely, OE(n) is a convergent Bessel series $M(n)$, plus $(-1)^n$ times a second Bessel series cut after $\lfloor\sqrt n/2\rfloor$ terms, plus an explicit term of the fourth roots of unity of size $n^{-3/4}e^{(\sqrt{\mathrm{Cl}_2}/2)\sqrt n}$, up to $O(n^{-5/4}e^{(\sqrt{\mathrm{Cl}_2}/2)\sqrt n})$; at n = 6000 the parity term matches what is left of the exact count to 16 digits. The existence of the parity term, with its leading form and every fixed number of its terms, is also formalised in the proof assistant Lean 4. A second theorem says that the theta-weighted sums $\sum_j(-1)^j\,\mathrm{OE}(n-j^2)$ have this oscillation as their leading term, with what is left identified down to the sixth roots of unity. A conjecture extends the formula to a sum over all roots of unity, with dual terms; it reproduces OE(40 000), a number of 118 digits, to a relative error of $6\cdot10^{-116}$, and is an approximation, not an exact formula.

In one line:

```math
\sum_{j\in\mathbb{Z}}(-1)^j\,\mathrm{OE}(n-j^2)\;=\;(-1)^n\,3^{-1/4}\,n^{-1/2}\,e^{\sqrt{\mathrm{Cl}_2\,n}}\Big[\cos\!\big(\sqrt{\mathrm{Cl}_2\,n}+\tfrac{\pi}{4}\big)+O\big(n^{-1/2}\big)\Big].
```

## 1. Setting

The generating function of OE(n) is

```math
\mathcal{O}(q)=\sum_{n\ge 0}\mathrm{OE}(n)\,q^n=\sum_{m\ge 0}\frac{q^{m(m+1)/2}}{(q^2;q^2)_m},
```

a Nahm sum ($A=\tfrac12$, $B=\tfrac14$ in the nome $q^2$) that is not modular (Zagier's list [Z]). Jang [J] proved

```math
\mathrm{OE}(n)\sim\frac{e^{\pi\sqrt{n/5}}}{2\sqrt5\,n^{3/4}}
```

by a Tauberian argument, and remarks that the circle method is hard here for lack of bounds at the other roots of unity.

## 2. The parity term

Let $A_0=\pi^2/20$ and $A_1=i\,\mathrm{Cl}_2/2$, let $I_\nu$ be the modified Bessel function, and

```math
B_j(A,n)=\Big(\frac{A}{n}\Big)^{(j+1)/2}I_{j+1}\big(2\sqrt{An}\big),\qquad a_\pm=\big(3(2\pm\sqrt3)\big)^{-1/4}.
```

The two series are

```math
\begin{aligned}
M(n)&=\sqrt{2/\sqrt5}\;\sum_{j\ge 0}\alpha_j\,B_j(A_0,n),\\
W_J(n)&=\operatorname{Re}\Big\{(1+i)\sqrt{2/\sqrt3}\;\sum_{0\le j<J}\beta_j\,B_j(A_1,n)\Big\},
\end{aligned}
```

with coefficients in $\mathbb{Q}(\sqrt5)$ and in $\mathbb{Q}(\sqrt{-3})$:

```math
\begin{aligned}
\alpha&=1,\ -\frac{\sqrt5}{40},\ \frac{69}{3200},\ -\frac{1669\sqrt5}{384000},\ \frac{155187}{20480000},\ \dots\\
\beta&=1,\ -\frac{17\sqrt3}{216}\,i,\ -\frac{4321}{31104},\ \frac{16874869\sqrt3}{100776960}\,i,\ \frac{25218124997}{29023764480},\ \dots
\end{aligned}
```

All coefficients are computable exactly (they are the coefficients of the expansions of $\mathcal O$ at $q=1$ and $q=-1$, see §5); $\alpha_j$ is rational for even $j$ and a rational multiple of $\sqrt5$ for odd $j$, and the same holds for $\beta_j$ with $\sqrt{-3}$. They grow factorially: $|\alpha_j|\le K\,j!\,1.95^{-j}$ and $|\beta_j|\le K\,j!\,0.385^{-j}$ are proved (numerically the rates are $2\pi^2/5$ and $\mathrm{Cl}_2$). So the series $M(n)$ converges for every $n$; for the full series $W(n)=\lim_J W_J(n)$ convergence would need a rate above $\mathrm{Cl}_2/2$ and is not proved, which is why the theorem has $W$ cut.

**Theorem 1 (the counts).** Let $J=\lfloor\sqrt n/2\rfloor$. As $n\to\infty$,

```math
\mathrm{OE}(n)=M(n)+(-1)^n\,W_J(n)+F_4(n)+O\big(n^{-5/4}e^{(\sqrt{\mathrm{Cl}_2}/2)\sqrt n}\big),
```

where $F_4$ is the contribution of the fourth roots of unity,

```math
\begin{aligned}
F_4(n)&=2\operatorname{Re}\Big\{i^{-n}\big[\,i\,a_+B_0(i\,\mathrm{Cl}_2/8,n)+a_-B_0(-i\,\mathrm{Cl}_2/8,n)\big]\Big\}\\
&=\frac{\mathrm{Cl}_2^{1/4}}{2^{3/4}\sqrt\pi}\;n^{-3/4}e^{w}\Big[a_+\cos\!\big(w+\tfrac{5\pi}{8}-\tfrac{\pi n}{2}\big)+a_-\cos\!\big(w+\tfrac{\pi}{8}+\tfrac{\pi n}{2}\big)\Big]\big(1+O(n^{-1/2})\big),
\end{aligned}
```

with $w=\tfrac12\sqrt{\mathrm{Cl}_2\,n}$.

Consequently $\mathrm{OE}(n)=M(n)+(-1)^nW_J(n)+O(n^{-3/4}e^{(\sqrt{\mathrm{Cl}_2}/2)\sqrt n})$, and the exponent cannot be lowered:

```math
\limsup_{n\to\infty}\big|\mathrm{OE}(n)-M(n)-(-1)^nW_J(n)\big|\,n^{3/4}e^{-(\sqrt{\mathrm{Cl}_2}/2)\sqrt n}=\frac{\mathrm{Cl}_2^{1/4}}{\sqrt{2\pi}}=0.4004.
```

The sizes are $e^{1.4050\sqrt n}$ for $M$, $e^{1.0075\sqrt n}$ for $W_J$ and $e^{0.5037\sqrt n}$ for $F_4$. In leading order $M(n)$ is Jang's theorem, and

```math
W_J(n)\sim\Big(\frac{\mathrm{Cl}_2}{6\pi^2}\Big)^{1/4}n^{-3/4}\,e^{\sqrt{\mathrm{Cl}_2\,n}}\cos\!\big(\sqrt{\mathrm{Cl}_2\,n}+\tfrac{3\pi}{8}\big).
```

So the counts for even and odd n differ by an oscillating term of exponential size $e^{1.0075\sqrt n}$, below the main term but far above everything else. Every fixed number of terms of $W$ is an asymptotic expansion of $(-1)^n(\mathrm{OE}(n)-M(n))$.

**Theorem 2 (the theta-weighted sums; no main term to subtract).** Let $c(n)=\sum_{j\in\mathbb{Z}}(-1)^j\,\mathrm{OE}(n-j^2)$, the coefficients of $\theta_4(q)\,\mathcal{O}(q)$, and let $p(n)$ be the coefficients of

```math
P(q)=\sum_{m\ge 1}(-1)^{m-1}\frac{q^{2m^2}}{(-q;q^2)_{2m}}
```

(in [A], $-p(n)$ is a signed count of a class of partitions). Let $C_J(n)$ be the first $J$ terms of

```math
\begin{aligned}
C(n)&=(-1)^n\sqrt\pi\,\operatorname{Re}\Big\{(1+i)\sqrt{2/\sqrt3}\;\sum_{k\ge 0}\beta_k\Big(\frac{A_1}{n}\Big)^{(2k+1)/4}I_{k+1/2}\big(2\sqrt{A_1n}\big)\Big\}\\
&\sim(-1)^n\,3^{-1/4}\,n^{-1/2}\,e^{\sqrt{\mathrm{Cl}_2\,n}}\cos\!\big(\sqrt{\mathrm{Cl}_2\,n}+\tfrac{\pi}{4}\big),
\end{aligned}
```

and let $V_1(n)$ be the coefficients of $v_1(q)=\sum_m q^{m(m+1)/2}/(-q^2;q^2)_m$, whose main term (of size $e^{(\sqrt{\mathrm{Cl}_2}/2)\sqrt n}$) is Theorem 1.3 of [FMRS]. With $J=\lfloor\sqrt n/2\rfloor$ and $x=\sqrt{\mathrm{Cl}_2\,n}/3$:

```math
\begin{aligned}
-2\,p(n)&=C_J(n)+S_6(n)+O\big(n^{-1}e^{x}\big),\qquad S_6(n)=3^{-7/12}\,n^{-1/2}\,e^{x}\cos\!\big(x+\tfrac{\pi n}{3}+\tfrac{\pi}{4}\big),\\
c(n)&=C_J(n)+(-1)^n\,V_1(n)+S_6(n)+O\big(n^{-1}e^{x}\big).
\end{aligned}
```

$S_6$ is the term of the sixth roots of unity, and $\limsup|{-2p(n)}-C_J(n)|\sqrt n\,e^{-x}=3^{-7/12}$. In particular $\limsup\log|c(n)|/\sqrt n=\sqrt{\mathrm{Cl}_2}$: the square root of the volume of the regular ideal tetrahedron is the exponential growth rate of the integer sequence $c(n)$. The two lines are equivalent by Ramanujan's identity $\theta_4(q)\,\mathcal{O}(q)=v_1(-q)-2P(q)$ ([A], (1.10) and (1.11)). Moreover $(-1)^nV_1(n)$ equals the Bessel series of the expansion at $q=\pm i$, cut after $\lfloor\sqrt n/8\rfloor$ terms, up to $O(e^{0.4999\sqrt n})$; its first term is the main term of [FMRS].

## 3. All roots of unity

Write $e(t)=e^{2\pi it}$, and let $\zeta=e(p/N)$ be a primitive $N$-th root of unity.

**The expansions.** In every direction $|\arg w|<\pi/2$,

```math
\begin{aligned}
N\text{ odd:}\quad&\mathcal{O}(\zeta e^{-w})\sim e^{\pi^2/(20N^2w)}\big(c_0+c_1w+c_2w^2+\dots\big),\\
N\text{ even:}\quad&\mathcal{O}(\zeta e^{-w})\sim e^{2i\,\mathrm{Cl}_2/(N^2w)}\big(c_0^{+}+c_1^{+}w+\dots\big)+e^{-2i\,\mathrm{Cl}_2/(N^2w)}\big(c_0^{-}+c_1^{-}w+\dots\big),
\end{aligned}
```

with coefficients $c_j=c_j(\zeta)$ that our program computes to any order. These expansions are proved, to every order and in sectors, at the orders 1 and 2 (where $c_j=\sqrt{2/\sqrt5}\,\alpha_j$, and $c_j^{+}=\tfrac12(1+i)\sqrt{2/\sqrt3}\,\beta_j$ with $c_j^{-}$ its complex conjugate), 4, 3 and 6; at the other orders they are formal and tested numerically (§6). Examples:

- $\zeta=e(1/3)$: $c_0^2=\tfrac32-\tfrac{\sqrt5}{10}+i\big(\tfrac{\sqrt3}{2}+\tfrac{\sqrt{15}}{10}\big)$, $c_1/c_0=-\tfrac{11\sqrt5}{40}-\tfrac{\sqrt3}{20}\,i$.
- $\zeta=i$: $c_0^{+}=i\,(3(2+\sqrt3))^{-1/4}$, $c_0^{-}=(3(2-\sqrt3))^{-1/4}$. These are twice the constants $\gamma^{\mp}$ of [FMRS, Theorem 1.2 (3)] for $v_1$.
- $\zeta=e(1/6)$: $c_0^{-}=e^{\pi i/4}\,3^{-1/12}$, and $c_0^{+}=0$: that exponential starts one order later, with $c_1^{+}=e^{\pi i/4}\,3^{1/12}$.

**The terms.** Put

```math
Z_N(n)=\sum_{\zeta\text{ of order }N}\zeta^{-n}\sum_{E}\sum_{j\ge 0}c_j(\zeta)\Big(\frac{E}{n}\Big)^{(j+1)/2}I_{j+1}\big(2\sqrt{E\,n}\big),
```

the inner sum over the one or two exponents $E$ of $\zeta$. Then $Z_1=M$ and $Z_2=(-1)^nW$, and $Z_N$ has size $e^{\rho_N\sqrt n}$ with

```math
\rho_N=\frac{\pi}{\sqrt5\,N}\ \ (N\text{ odd}),\qquad\rho_N=\frac{2\sqrt{\mathrm{Cl}_2}}{N}\ \ (N\text{ even}).
```

In decreasing order: N = 1 (1.405), 2 (1.007), 4 (0.504), 3 (0.468), 6 (0.336), 5 (0.281), 8 (0.252), 10 (0.2015), 7 (0.2007), 12 (0.168), 9 (0.156), …

**Dual terms.** These are not all. In directions near the imaginary axis of $w$, the expansion at a root $\zeta$ of even order $N$ is multiplied by a power series in the dual nome,

```math
\mathcal{O}(\bar\zeta\,p_N)=\sum_{T}\mathrm{OE}(T)\,\bar\zeta^{\,T}p_N^{\,T},\qquad p_N=e^{-4\pi^2/(N^2w)}.
```

At $q=-1$ this is $\mathcal{O}(-p)=1-p-2p^3-2p^5+p^6-\dots$ with $p=e^{-\pi^2/w}$. We first saw it in the counts. The recheck measured it directly in the $w$-plane, at N = 2, 4, 6 and 8, through nine coefficients, the first to $6\cdot10^{-17}$. The term $\mathrm{OE}(T)\,\bar\zeta^{\,T}p_N^{\,T}$ contributes

```math
D_{N,T}(n)=\sum_{\zeta\text{ of order }N}\mathrm{OE}(T)\,\bar\zeta^{\,T}\cdot\Big[\text{the sum for }\zeta\text{ in }Z_N(n)\text{ with }E\to E-\frac{4\pi^2T}{N^2}\Big],
```

of size $e^{\rho\sqrt n}$ with $\rho\approx\mathrm{Cl}_2/(\pi N\sqrt T)$: 0.1615 for (N, T) = (2, 1), 0.0933 for (2, 3), 0.0808 for (4, 1). These terms are exponentially small beyond all orders near $\zeta$ on the radius, and still contribute to the coefficients, because their exponents are not real. (Their Bessel series diverge and are truncated at the smallest term; those of the $Z_N$ converge numerically, which is proved for $Z_1=M$.)

**Conjecture 3 (the sum over roots of unity).** For every $\rho>0$ that is not one of the rates,

```math
\mathrm{OE}(n)=\sum_{N:\ \rho_N>\rho}Z_N(n)+\sum_{\substack{N\text{ even},\ T\ge 1\\ \text{rate}>\rho}}D_{N,T}(n)+O\big(e^{\rho\sqrt n}\big).
```

Theorem 1 is this statement for $\rho$ just below $\rho_4$, with $Z_1=M$, $Z_2=(-1)^nW$ cut, and $F_4$ the term $j=0$ of $Z_4$. At $q=-1$ the dual factor $\mathcal O(-p)$ is proved as an asymptotic statement (§4). Everything else in the conjecture is open.

## 4. How the theorems are proved

The proofs are in the addenda of the repository (`docs/addendum-vN.md`); this section says how they go and where each part is.

**The circle method with every sector treated exactly.** $\mathrm{OE}(n)$ is the integral of $\mathcal O(q)q^{-n-1}$ over the circle $|q|=e^{-t}$ with $t=\sqrt{\mathrm{Cl}_2}/(4\sqrt n)$. The circle is cut into sectors at $q=1$, $q=-1$ and $q=\pm i$ and a rest.

1. *An exact integral.* With $q=e^{-\tau}$, $\mathcal O(\pm e^{-\tau})$ is a Gaussian integral of $1/(z;q^2)_\infty$ (the Fourier transform of the Gaussian and Euler's product; v189). The logarithm of the product is $\mathrm{Li}_2(z)/(2\tau)-\tfrac12\log(1-z)$ plus an exact Laplace integral in $1/\tau$ (v210; this formula is known, [GK], [AM]).
2. *Steepest descent.* The integral is moved to the path of steepest descent of the phase through its saddle. At $q=1$ the phase is $\Phi(u)=-u^2/2+\mathrm{Li}_2(e^{iu})/2$ with the saddle at $e^{iu}=1/\varphi$ ($\varphi$ the golden ratio); at $q=-1$ it is the same with $i\,e^{iu}$ in the place of $e^{iu}$, and the saddle is at a sixth root of unity. This turns the function into $e^{A/\tau}$ times a Laplace integral of a function $\mathfrak b$ that is analytic in a disc; the Taylor coefficients of $\mathfrak b$ are, up to Gamma factors, the $\alpha_j$ and $\beta_j$, which gives the factorial bounds and the remainder of the series cut at any number of terms (v210 to v212, v218). At $q=1$ the path is a graph over the real axis (in the half-strip $0<\mathrm{Re}\,u<\pi$ the derivative of $\mathrm{Im}\,\Phi$ in the vertical direction is at most $-\mathrm{Re}\,u$), so it is known for its whole length and no computation is needed (v232). At $q=-1$ the regions are certified by ball arithmetic (v212, v218).
3. *The coefficients.* The coefficients that come out of these proofs are those of the formal recipe of §5, for every $j$, because both are one rational function of the saddle point (v213). The rate 1.95 for the $\alpha_j$ comes from the saddle at the Galois conjugate point $e^{iu}=-\varphi$ on the next sheet, which lies far from the branch points (v230, computer-assisted).
4. *The fourth roots and the rest.* At $q=\pm i$ the expansion is proved to every order (v215): on the radius $\mathcal O(ie^{-t})=a_-e^{-i\mathrm{Cl}_2/(8t)}+i\,a_+e^{i\mathrm{Cl}_2/(8t)}+O(t)$. On the rest of the circle $|\mathcal O(q)|\le e^{\pi^2/(180t)+o(1/t)}$, through an integral of Mordell's type and the expansions at the orders 3 and 6 (v189, v216, v217); this is below the size $e^{\mathrm{Cl}_2/(16t)}$ of the terms at $\pm i$.
5. *Back to the coefficients.* On each sector the cut series is integrated term by term over a closed contour, which gives the Bessel functions; the pieces of the contours outside the sector and all remainders have exponents below $\mathrm{Cl}_2/(8t)$, the size of $F_4$. The margin is small in one place: 0.12589 against 0.12687 (in units of $1/t$), on the outer part of the sector at $q=-1$ (v218, v232).

For Theorem 2 the same is done for $\theta_4\mathcal O$ (v192, v218, v219). The coefficients of $P$ then follow from Ramanujan's identity and a bound of $P$ and $v_1$ by their partial products: the denominators of $P$ are small only near the roots of the orders 2, 6, 10, …, those of $v_1$ only near the orders divisible by 4 (v220). The term $S_6$ needs the Laplace form at $q=-1$ on a larger certified region and two numbers of terms (v221 to v225).

| statement | addenda | certified computations |
|---|---|---|
| Theorem 1 | v232; uses v189, v210 to v218, v230 | v210, v212, v218, v230 |
| Theorem 2: $C_J$, fourth roots | v192, v218, v219, v220 | v218, v220 |
| Theorem 2: $S_6$ | v221 to v225 | v221, v222, v223, v225 |
| coefficients $\alpha_j,\beta_j$, their fields | v213 | none |
| the factorial bounds | v230, v218 | both |
| orders 4, 3, 6; rest of the circle | v215, v216, v217 | none |
| dual factor at $q=-1$ | v227, v228, v229 | all three |

In Theorem 1 the certified computations are the regions at $q=-1$ (v212, v218) and the discs at $q=1$ and at the conjugate saddle (v210, v230).

**What is checked by a proof assistant.** A third AI session (Claude Opus 5.5, separate from the session that rechecks the proofs) formalised a part of this in Lean 4 with Mathlib. The following is proved there without hypotheses, and Lean reports only its three standard axioms; the certified computations are evaluated in the kernel, in ball arithmetic with integer centres. Let $J(n)=\lfloor 0.52\,\sqrt{n/\mathrm{Cl}_2}\rfloor$ and let $M_{J(n)}(n)$ be the series $M$ cut after $J(n)$ terms. For every fixed $K\ge1$,

```math
\mathrm{OE}(n)=M_{J(n)}(n)+(-1)^n\,W_K(n)+O\big(n^{-3/4-K/2}\,e^{\sqrt{\mathrm{Cl}_2\,n}}\big),
```

in particular with the leading term $(\mathrm{Cl}_2/(6\pi^2))^{1/4}n^{-3/4}e^{\sqrt{\mathrm{Cl}_2 n}}\cos(\sqrt{\mathrm{Cl}_2 n}+3\pi/8)$ of §2 and the error $O(n^{-5/4}e^{\sqrt{\mathrm{Cl}_2 n}})$. With both series cut, the second after $J'(n)=\lfloor\sqrt n/4\rfloor$ terms,

```math
\mathrm{OE}(n)=M_{J(n)}(n)+(-1)^n\,W_{J'(n)}(n)+O\big(e^{0.994\sqrt n}\big).
```

These are Corollary 73 of v210 and Theorem 225 of v212, with the chain v189, v190, v210 to v213 behind them, from the definition of $\mathrm{OE}(n)$ to the end ([`lean/MockTheta/Corollary73Final.lean`](https://github.com/Quasimondo/mock-theta-census/blob/main/lean/MockTheta/Corollary73Final.lean), [`lean/MockTheta/Theorem225.lean`](https://github.com/Quasimondo/mock-theta-census/blob/main/lean/MockTheta/Theorem225.lean)). The second display is Theorem 1 with a larger error term: $0.994$ in the place of $\sqrt{\mathrm{Cl}_2}/2=0.5037$, and without $F_4$. The rechecking session compared each Lean statement with the text ([`docs/lean-review.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/lean-review.md)). Three things are to be read with it. $\mathrm{OE}(n)$ is defined there as the coefficient of $\mathcal O(q)$; Andrews' generating function is taken as the definition, the partitions do not occur. The coefficients are the numbers $\alpha_j,\beta_j$ of §2: this identification (Theorem 226 and Corollary 75 of v213) is formalised, and so is the statement that $\alpha_j$ is rational for even $j$ and a rational multiple of $\sqrt5$ for odd $j$, and $\beta_j$ likewise with $\sqrt{-3}$ (Corollary 76); the $\alpha_j,\beta_j$ are taken there in the form of the saddle-point recipe of v213, not as the output of the program that computes the lists of §2. $B_j$ is an integral over a circle; that it is the Bessel function of §2 is not formalised. And some proofs differ from the written ones: for the two certified lemmas a contraction and the mean value theorem in the place of the argument principle, and for the cut of the second series an explicit Morse map in the place of a computer-assisted lemma, which is why the exponent there is $0.994$. Not formalised: the error term of Theorem 1 with the term $F_4$ (v215 to v218, v230, v232; single lemmas of v215 and v216 are, in part), the convergence of $M$, and Theorem 2.

**Two exact identities** (addenda v48 and v49, Propositions K and K′) express $\mathcal{O}(-q)$ and $\mathcal{O}(q)$ by state integrals of Faddeev's quantum dilogarithm times q-series in the dual nome. With $q=e^{-w}$ and $P=e^{-2\pi^2/w}$:

```math
\mathcal{O}(q)=A(P)\,J_0+i\,P^{3/4}B(P)\,J_2,\qquad A(P)=\sum_k\frac{(-1)^kP^{k^2}}{(P;P)_{2k}},\quad B(P)=\sum_k\frac{(-1)^kP^{k(k+2)}}{(P;P)_{2k+1}},
```

where $J_0$, $J_2$ are two values of one state integral. They rest on a statement near $q=1$ and $q=-1$ (addendum v43, Proposition J) and on a factorisation theorem for these integrals (addendum v12). This is the known pattern for state integrals and Nahm sums (Garoufalidis–Kashaev; Garoufalidis–Zagier [GZ]). The proofs of Theorems 1 and 2 do not use them.

**The dual factor at $q=-1$.** Numerically, at $q=1$ the complete expansion, including all exponentially small terms that we can test, is the exact formula with each integral replaced by one saddle; its second term is the Galois conjugate of the first ($\sqrt5\to-\sqrt5$) and does not grow in the counts. At $q=-1$ the analogous identity holds, with the dual series $\mathcal{O}(-p)$ on the leading exponential. This is proved as an asymptotic expansion to all orders (v228): uniformly for $\pi/12\le\arg\tau<\pi/2$ and $|p|\le p_0<1$, $\mathcal{O}(-q)\,e^{-i\,\mathrm{Cl}_2/(2\tau)}=\tfrac12(1+i)\sqrt{2/\sqrt3}\;\mathcal{O}(-p)\sum_{j<J}\beta_j\tau^j+O(|\tau|^J)$; with about $0.35/|\tau|$ terms the error is at most a constant times $e^{-0.362/|\tau|}$ for $\arg\tau\ge 68.2^\circ$ (v229); the half that concerns the smaller exponential is v227. That the combinations are exactly Borel sums is not proved. The mechanism is the one of holomorphic quantum modular forms (Garoufalidis and Zagier): a series in $q$ equals series in the dual nome times state integrals; for integer parameters Fantini and Wheeler [FW] prove that such integrals are the Borel sums of their saddle series. Our integrals have half-integer parameters and are not covered by their statement; a search (14 Dec 2026) did not find the series $\mathcal{O}$ or the factor $\mathcal{O}(-p)$ in that literature.

**History.** The three statements were announced as conjectures on 30 November 2026, from the formal expansions of §5 and the numbers of §6. The proofs were found between 8 and 16 December 2026, in this order: the leading parity term relative to an arc integral (v189), every fixed order (v190, v192), the cut series with the error $e^{0.994\sqrt n}$ (v210 to v212), Theorem 2 (v218 to v225), and Theorem 1 in its sharp form (v230, v232).

## 5. Where the formulas come from

- **$q=1$.** $\mathcal{O}(e^{-\varepsilon})=\sqrt{2/\sqrt5}\;e^{\pi^2/(20\varepsilon)}\sum_j\alpha_j\varepsilon^j$. The saddle of the Nahm sum is $X=(3-\sqrt5)/2$, the root of $X^{1/2}+X=1$.
- **$q=-1$.** For real $\varepsilon$, $\mathcal{O}(-e^{-\varepsilon})=\operatorname{Re}[(1+i)\,G(\varepsilon)]$ with $G(\varepsilon)=\sum_m i^m e^{-\varepsilon m(m+1)/2}/(e^{-2\varepsilon};e^{-2\varepsilon})_m=\sqrt{2/\sqrt3}\;e^{i\,\mathrm{Cl}_2/(2\varepsilon)}\sum_j\beta_j\varepsilon^j$. The twist by $i$ moves the saddle to $X=e^{-\pi i/3}$, a root of $(1-X)^2=-X$, and the exponent becomes purely imaginary. On the radius, $\mathcal{O}$ is bounded at $q=-1$ and oscillates: $\mathcal{O}(-e^{-\varepsilon})\approx 2\cdot3^{-1/4}\cos(\mathrm{Cl}_2/(2\varepsilon)+\pi/4)$.
- **The coefficients** come from the standard formal procedure: Euler–Maclaurin for the q-Pochhammer symbol, the sum over $m$ replaced by an integral, Laplace expansion at the saddle. As a test, the same program returns exactly the known expansions of the two Rogers–Ramanujan functions.
- **From generating function to coefficients:** $\frac{1}{2\pi i}\int\varepsilon^j e^{B/\varepsilon+n\varepsilon}\,d\varepsilon=(B/n)^{(j+1)/2}I_{j+1}(2\sqrt{Bn})$, applied term by term at each point. For Conjecture 3 the same procedure is applied at every root of unity; which saddles are present was decided numerically.

## 6. Evidence

OE(n) was computed exactly (integers) up to n = 40 001. The tables of the two theorems were made before the proofs, with a fixed number of terms; they are kept as they were.

**Theorem 1,** with 15 terms of each series ($M_K$ is the main series truncated after the term $j=K$):

| n | $\mathrm{OE}/M_0-1$ | $\mathrm{OE}/M_1-1$ | $\mathrm{OE}/M_{14}-1$ | $(\mathrm{OE}-M_{14})/((-1)^nW)$ |
|---|---|---|---|---|
| 100 | $5.0\cdot10^{-3}$ | $8.6\cdot10^{-3}$ | $8.5\cdot10^{-3}$ | 1.029 |
| 400 | $-2.3\cdot10^{-3}$ | $-4.3\cdot10^{-4}$ | $-4.6\cdot10^{-4}$ | 1.0000048 |
| 1600 | $-9.5\cdot10^{-4}$ | $6.0\cdot10^{-6}$ | $-1.6\cdot10^{-7}$ | 1.0000000015 |
| 3200 | $-6.8\cdot10^{-4}$ | $3.2\cdot10^{-6}$ | $-1.4\cdot10^{-11}$ | $1+5\cdot10^{-12}$ |
| 6000 | $-5.0\cdot10^{-4}$ | $1.7\cdot10^{-6}$ | $-5.4\cdot10^{-14}$ | $1+5\cdot10^{-17}$ |

Once $M$ is taken with enough terms, the error stops improving exactly at the level of $W$, and what is left is $(-1)^nW(n)$. For small n the effect is visible to the eye: $\mathrm{OE}(n)/M(n)-1$ is $+0.0085$ at n = 100 and $-0.0095$ at n = 101.

The term of the fourth roots, with both series cut after $J=\lfloor\sqrt n/2\rfloor$ terms (unit: $n^{-3/4}e^{(\sqrt{\mathrm{Cl}_2}/2)\sqrt n}$ for the two middle columns, $n^{-5/4}e^{(\sqrt{\mathrm{Cl}_2}/2)\sqrt n}$ for the last):

| n | $\mathrm{OE}-M_J-(-1)^nW_J$ | $F_4$ | difference |
|---|---|---|---|
| 1600 | $-0.2391$ | $-0.2267$ | $-0.50$ |
| 1601 | $-0.4418$ | $-0.3739$ | $-2.72$ |
| 3600 | $0.4191$ | $0.3782$ | $2.45$ |
| 6400 | $-0.3806$ | $-0.3768$ | $-0.30$ |
| 6401 | $-0.2492$ | $-0.2316$ | $-1.41$ |

The last column stays bounded (below 3.6 at 30 values of n up to 8103, with a pattern of period 4) and does not depend on the cut between 20 and 60 terms.

**Theorem 2,** where nothing has to be subtracted:

| n | $c(n)$ | $c(n)/C(n)-1$ | $(c(n)-C(n))/((-1)^nV_1(n))$ | $p(n)/(-C(n)/2)-1$ |
|---|---|---|---|---|
| 400 | $-10487763$ | $1.6\cdot10^{-5}$ | 0.925 | $-1.3\cdot10^{-6}$ |
| 800 | $-34329452283$ | $1.4\cdot10^{-6}$ | 0.9949 | $-7.2\cdot10^{-9}$ |
| 1600 | $-5.858\cdot10^{15}$ | $1.3\cdot10^{-9}$ | 0.99898 | $-1.4\cdot10^{-12}$ |
| 3000 | $1.067\cdot10^{22}$ | $-1.9\cdot10^{-12}$ | 0.999955 | $8.4\cdot10^{-17}$ |
| 6000 | $-7.334\cdot10^{31}$ | $8.9\cdot10^{-18}$ | | |

So after the tetrahedron term, what is left of $c(n)$ is the sequence $V_1(n)$ of [FMRS], and the coefficients of $P$ are given by $-C(n)/2$ alone to 16 digits at n = 3000.

**Conjecture 3,** at n = 40 000 (OE(40 000) has 118 digits). The terms are subtracted in the order of their rates; the table gives $\log_{10}$ of what is left before each term, and of the term:

| term | rate | left before | term | left/term − 1 |
|---|---|---|---|---|
| $Z_1=M$ | 1.4050 | 117.931 | 117.931 | $-1.7\cdot10^{-36}$ |
| $Z_2=(-1)^nW$ | 1.0074 | 82.151 | 82.151 | $-2.6\cdot10^{-43}$ |
| $Z_4$ | 0.5037 | 39.572 | 39.572 | $-2.2\cdot10^{-4}$ |
| $Z_3$ | 0.4683 | 35.918 | 35.918 | $4.3\cdot10^{-12}$ |
| $Z_6$ | 0.3358 | 24.552 | 24.552 | $-1.2\cdot10^{-4}$ |
| $Z_5$ | 0.2810 | 20.636 | 20.635 | $2.1\cdot10^{-3}$ |
| $Z_8$ | 0.2519 | 17.959 | 17.959 | $-1.0\cdot10^{-4}$ |
| $Z_{10}$ | 0.2015 | 13.969 | 13.843 | 0.34 |
| $Z_7$ | 0.2007 | 13.372 | 13.373 | $-3.2\cdot10^{-3}$ |
| $Z_{12}$ | 0.1679 | 10.880 | 10.844 | 0.086 |
| $D_{2,1}$ | 0.1615 | 9.778 | 10.049 | $-0.46$ |
| $Z_9$ | 0.1561 | 9.715 | 9.726 | $-0.023$ |
| … 22 more | ≥ 0.067 | | | |
| after all 34 | | 2.728 | | |

The last column is the relative size of everything that follows; it is small whenever the next rate is well separated ($Z_{10}$ and $Z_7$, and $D_{2,1}$ and $Z_9$, are close pairs). The dual term $D_{2,1}$ was found from this table: without it the remainder stays at $10^{10.05}$.

With all 34 terms of rate ≥ 0.067, what is left of OE(n) is of order 1 for n ≤ 6000 (for example 0.003 at n = 200, 0.21 at n = 1000, 0.18 at n = 6000), and at n = 40 000 it is $5.3\cdot10^2$, a relative error of $6\cdot10^{-116}$. The sum is **not exact by rounding**: the recheck evaluated the same 34 terms at 418 other n ≤ 6001 and found the difference ½ or more at 31 of them (first at n = 24, worst 0.80 at n = 5986). It is an approximation with an error of the size of the omitted terms.

The expansions themselves, truncated at $w^{12}$, agree with the directly summed $\mathcal{O}(\zeta e^{-w})$ on five rays with errors of the size of the first omitted term, for all roots of order N ≤ 12.

## 7. Relation to the literature

- **Andrews [A]** introduced OE(n) and proved four identities of Ramanujan for $\mathcal{O}$. Two of them combine to $\theta_4(q)\,\mathcal{O}(q)=v_1(-q)-2P(q)$. The paper contains no asymptotics.
- **Jang [J]:** the leading term of $M$.
- **Folsom, Males, Rolen and Storzer [FMRS]** (read in full) prove that $v_1$ is bounded at roots of unity of order not divisible by 4 and has two exponentials at roots of order divisible by 4; from this, by Wright's circle method, the main term of $V_1(n)$ with an error term, and Andrews' conjecture on the signs. They remark that $v_1$ is closely related to Jang's $\mathcal{O}$ and that the method should apply to similar series; they do not treat $\mathcal{O}$.
- **How our statements relate to theirs.** Ramanujan's identity splits $\theta_4\,\mathcal{O}$ by the order of the roots of unity: $v_1$ carries the orders divisible by 4 (their theorem), $P$ the point $q=-1$ (our expansion). Theorem 2 says exactly this at the level of coefficients. Our statements do not follow from theirs, because the identity contains $P$, about which their paper says nothing. As a check, our formal expansion reproduces the constants of their Theorem 1.2 (3) to 39 digits.
- **Kalita, Kundu, Storzer and Wang [KKSW]** (found on 12 Dec 2026, after the statements of §2 were written; read in full) prove the leading term of the coefficients of three more of Andrews's series, among them $v_4(q)=\sum(-1)^nq^{2n^2}/(-q;q^2)_{2n}=1-P(q)$: $V_4(n)=(-1)^n(2\cdot3^{1/4})^{-1}n^{-1/2}e^{\sqrt{\mathrm{Cl}_2 n}}\cos(\sqrt{\mathrm{Cl}_2 n}+\pi/4)(1+O(n^{-1/2}))+O(e^{(\sqrt{\mathrm{Cl}_2}/2)\sqrt n}/\sqrt n)$. **So the leading term of our statement for the coefficients of $P$ is their theorem, and with [FMRS] and Ramanujan's identity the leading term of $c(n)$ in Theorem 2 follows from the literature.** Their constants agree with ours and with the exact coefficients. They do not treat $\mathcal O$ or OE(n). Not in their paper: the expansions to every order, the cut series with an error below $e^{(\sqrt{\mathrm{Cl}_2}/2)\sqrt n}$, and the parity term of OE(n) (Theorem 1).
- **Garoufalidis–Kashaev [GK], Aljanabi–Mondal [AM]** (found on 14 Dec 2026, after the proofs were written; both read in full): the Borel transform of the correction series of the infinite product $(z;q)_\infty$ in closed form, and its Laplace transforms as quotients of products in $q$ and in the dual nome (Faddeev's quantum dilogarithm). The exact formulas for the product on which our proofs at $q=\pm1$ rest (addenda v210, v218, v227, v228) are these, in other variables. **Fantini–Wheeler [FW]** (read in full): Borel summability of state integrals with integer parameters; ours have half-integers.
- **Zagier [Z], Garoufalidis–Zagier [GZ]:** asymptotics of Nahm sums at roots of unity. We expect that our expansions at all roots of unity are instances of their theory.
- **A clash of names.** "Partitions with parts separated by parity" (Andrews; Bringmann–Craig–Nazaroglu, arXiv:2403.00635 and arXiv:2409.17818) are a different family, and the function called OE(n) by Punia and Kumar (arXiv:2610.18319) is a different one from the OE(n) of Andrews [A] and Jang [J] used here. These papers were read in full by the second model; there is no overlap.

## 8. Questions

1. Is the tetrahedron term in OE(n) known? (For the coefficients of $P$ its leading term is in [KKSW].) Does the full series $W(n)$ converge, that is, do the $\beta_j$ grow no faster than $j!\,\rho^{-j}$ with some $\rho>\mathrm{Cl}_2/2$?
2. Is there a combinatorial reason for an oscillation in $\sqrt n$ between the counts for even and odd n?
3. Is there an exact formula of Rademacher type? The dual terms show that it cannot consist of the primary terms alone, and their series diverge, so it would need a prescription for summing them. Why is the dual series at a root of even order the function $\mathcal{O}$ itself, at $\bar\zeta\,p_N$?
4. For N odd the numbers $(\sqrt5/2)\,|c_0(\zeta)|^2$ over the roots of order N have integer sum and product for N ≤ 15. Is there a closed formula for $c_0(\zeta)$, as for the cyclic quantum dilogarithm in [GZ]?

## 9. Where to check

- The proofs: the addenda named in §4, in `docs/`; the status of every statement and its dependencies: `docs/status-table-v1.md`. The original note, with more detail on the formal side: [`docs/odd-even-partitions-note-v4.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/odd-even-partitions-note-v4.md); the derivations are addenda v43 to v49.
- Scripts: `psi_star/v45/formal.py` (exact coefficients, no external modules) and `psi_star/v45/t1_test.py` (the first table of Theorem 1) run in a few seconds; `psi_star/v232/sharp.py` (Theorem 1 with the term of the fourth roots, and the exponents of its proof; 80 seconds); `psi_star/v47/c1_theta.py` (Theorem 2); `psi_star/v48/roots.py` and `n1_counts.py` (Conjecture 3; about 20 minutes). Every addendum has its script and the second model's check script in `psi_star/vN/`.
- The second model's reports: `docs/psi-star-stress-test-v4.md`, `-v4b.md`, `-v5.md`.
- The Lean 4 formalisation: `lean/` (the statements of §4 are `corollary73_a_final`, `corollary73_b_final`, `corollary73_c_final`, `theorem225`, `theorem226`, `corollary75` and `corollary76_fields` there); what is formalised, statement by statement: `lean/lean-status.json` and `docs/lean-review.md`.

## References

- [A] G. E. Andrews, Ramanujan's "Lost" Notebook IV: Stacks and alternating parity in partitions, Adv. Math. 53 (1984), 55–74.
- [AM] M. Aljanabi, K. Mondal, Quantum modularity and resurgence of the q-Pochhammer symbol, arXiv:2611.36965 (2026).
- [FW] V. Fantini, C. Wheeler, Summability for state integrals of hyperbolic knots, arXiv:2410.20973 (2024).
- [FMRS] A. Folsom, J. Males, L. Rolen, M. Storzer, Oscillating asymptotics and conjectures of Andrews, arXiv:2305.16654.
- [GK] S. Garoufalidis, R. Kashaev, Resurgence of Faddeev's quantum dilogarithm, IRMA Lect. Math. Theor. Phys. 33 (2021), 257–271; arXiv:2008.12465.
- [GZ] S. Garoufalidis, D. Zagier, Asymptotics of Nahm sums at roots of unity, Ramanujan J. 55 (2021).
- [J] M.-J. Jang, Asymptotic behavior of odd-even partitions, Electron. J. Combin. 24 (2017), P3.62; arXiv:1703.01837.
- [KKSW] J. Kalita, D. Kundu, M. Storzer, X. Wang, On a conjecture of Andrews and almost alternating sign patterns, arXiv:2607.01210 (2026).
- [Z] D. Zagier, The dilogarithm function, in: Frontiers in Number Theory, Physics, and Geometry II, Springer, 2007, 3–65.

## How to cite

M. Klingemann, with Claude Fable 5.2 (Anthropic), *A parity term in the number of odd-even partitions, governed by the volume of the ideal tetrahedron*, research announcement, draft v5, 18 December 2026. https://quasimondo.github.io/mock-theta-census/draft-odd-even-partitions-v5.html
