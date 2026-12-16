# A parity term in the number of odd-even partitions, governed by the volume of the ideal tetrahedron

**Research announcement. Draft v2, 6 December 2026 (status notes updated 10 December 2026 for the proofs in addenda v189, v190, v192).** (The body text follows the note `docs/odd-even-partitions-note-v4.md` of 30 November 2026 in the repository; the statements and numbers are unchanged.)

Mario Klingemann (direction), with AI models: the mathematics and the text were produced by Claude Fable 5.2 (Anthropic); a second model, Claude Opus 5.5, recomputed part of the numbers with its own code and attacked the statements; its reports are in the repository.

**Status of this draft.** Originally announced as three conjectures derived formally without error bounds, agreeing with the exact values of OE(n) for n up to 40 001 to all the digits one can hope for. The identities of §4 are proved, in the sense that complete arguments are written in the repository, and since 8 Dec 2026 the leading parity term of Conjecture 1 relative to the integral over a short arc at $q=1$ is proved (addendum v189 of the repository: a circle-method proof, in which the rest of the circle is bounded through an integral of Mordell's type; addendum v190: the same to every fixed number of terms of the series $W$); since 11 Dec 2026 the arc integral is replaced by the series $M$ cut after $\lfloor 0.5162\sqrt n\rfloor$ terms, up to $O(e^{0.994\sqrt n})$ (addendum v210); and the same holds for the series $W$ cut after $\lfloor\sqrt n/4\rfloor$ terms, so that Conjecture 1 holds with these cuts and the error $O(e^{0.994\sqrt n})$ (addenda v211 and v212; addendum v213 proves that the coefficients in these statements are the $\alpha_j,\beta_j$ of §2 for every $j$; the clause with every $c>\sqrt{\mathrm{Cl}_2}/2$ is proved in addendum v232, see §4); of Conjecture 2 the expansion of $c(n)$ and of $-2p(n)$ to every fixed number of terms is proved (addendum v192), and with the series cut after $\lfloor\sqrt n/2\rfloor$ terms $c(n)$ is known up to the explicit term of the fourth roots of unity and $O(n^{-1}e^{(\sqrt{\mathrm{Cl}_2}/2)\sqrt n})$ (addendum v218), and with both series cut up to $O(e^{0.4999\sqrt n})$ (addendum v219, where the two statements of Conjecture 2 are shown to be equivalent), and Conjecture 2 itself in this cut form (addendum v220, computer-assisted), and the next term, of the sixth roots of unity, is identified (addendum v221) and proved with the error $O(n^{-1}e^{\sqrt{\mathrm{Cl}_2\,n}/3})$ (addendum v225, computer-assisted), while Conjecture 3 remains open. All addenda named here were rechecked by a second AI instance with its own code (14 Dec 2026; no gap found). No proof has been verified by a mathematician. The search of the literature is partial, and nothing here is a claim of priority. Corrections are welcome: [github.com/Quasimondo/mock-theta-census](https://github.com/Quasimondo/mock-theta-census).

**Keywords.** odd-even partitions, partitions with alternating parity, partition asymptotics, Nahm sums, asymptotics at roots of unity, circle method, Clausen function, volume of the ideal tetrahedron, state integrals, quantum dilogarithm, Ramanujan's lost notebook.

---

## Abstract

Let OE(n) be the number of partitions of n whose parts alternate in parity, with the smallest part odd (Andrews). Jang proved $\mathrm{OE}(n)\sim e^{\pi\sqrt{n/5}}/(2\sqrt5\,n^{3/4})$. We conjecture a second term: the counts for even and for odd n differ by an oscillating term of size $n^{-3/4}e^{\sqrt{\mathrm{Cl}_2\,n}}$, where $\mathrm{Cl}_2=\mathrm{Cl}_2(\pi/3)=1.0149416\ldots$ is the volume of the regular ideal tetrahedron. It comes from the point $q=-1$ of the generating function, where the exponent of the expansion is purely imaginary. At n = 6000 the conjectured term matches what is left of the exact count to 16 digits. A second conjecture says that the theta-weighted sums $\sum_j(-1)^j\,\mathrm{OE}(n-j^2)$ have this oscillation as their leading term. A third extends the formula to a sum over all roots of unity, with dual terms; it reproduces OE(40 000), a number of 118 digits, to a relative error of $6\cdot10^{-116}$, and is an approximation, not an exact formula.

In one line:

```math
\sum_{j\in\mathbb{Z}}(-1)^j\,\mathrm{OE}(n-j^2)\;\approx\;(-1)^n\,3^{-1/4}\,n^{-1/2}\,e^{\sqrt{\mathrm{Cl}_2\,n}}\cos\!\big(\sqrt{\mathrm{Cl}_2\,n}+\tfrac{\pi}{4}\big).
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

Let $A_0=\pi^2/20$ and $A_1=i\,\mathrm{Cl}_2/2$, and let $I_\nu$ be the modified Bessel function.

**Conjecture 1 (the counts).** As $n\to\infty$,

```math
\mathrm{OE}(n)=M(n)+(-1)^n\,W(n)+O\big(e^{c\sqrt n}\big)
```

for some $c<\sqrt{\mathrm{Cl}_2}=1.0075$ (by Conjecture 3 below, for every $c>\sqrt{\mathrm{Cl}_2}/2=0.5037$), where $M$ and $W$ are the asymptotic series

```math
\begin{aligned}
M(n)&=\sqrt{2/\sqrt5}\;\sum_{j\ge 0}\alpha_j\Big(\frac{A_0}{n}\Big)^{(j+1)/2}I_{j+1}\big(2\sqrt{A_0n}\big),\\
W(n)&=\operatorname{Re}\Big\{(1+i)\sqrt{2/\sqrt3}\;\sum_{j\ge 0}\beta_j\Big(\frac{A_1}{n}\Big)^{(j+1)/2}I_{j+1}\big(2\sqrt{A_1n}\big)\Big\},
\end{aligned}
```

with coefficients in $\mathbb{Q}(\sqrt5)$ and in $\mathbb{Q}(\sqrt{-3})$:

```math
\begin{aligned}
\alpha&=1,\ -\frac{\sqrt5}{40},\ \frac{69}{3200},\ -\frac{1669\sqrt5}{384000},\ \frac{155187}{20480000},\ \dots\\
\beta&=1,\ -\frac{17\sqrt3}{216}\,i,\ -\frac{4321}{31104},\ \frac{16874869\sqrt3}{100776960}\,i,\ \frac{25218124997}{29023764480},\ \dots
\end{aligned}
```

All coefficients are computable exactly; the two series diverge factorially and are meant in the sense of optimal truncation. In leading order $M(n)$ is Jang's theorem, and

```math
W(n)\sim\Big(\frac{\mathrm{Cl}_2}{6\pi^2}\Big)^{1/4}n^{-3/4}\,e^{\sqrt{\mathrm{Cl}_2\,n}}\cos\!\big(\sqrt{\mathrm{Cl}_2\,n}+\tfrac{3\pi}{8}\big).
```

So the counts for even and odd n differ by an oscillating term of exponential size $e^{1.0075\sqrt n}$, below the main term $e^{1.4050\sqrt n}$ but far above everything else we see.

**Conjecture 2 (the theta-weighted sums; no main term to subtract).** Let $c(n)=\sum_{j\in\mathbb{Z}}(-1)^j\,\mathrm{OE}(n-j^2)$, the coefficients of $\theta_4(q)\,\mathcal{O}(q)$, and let $p(n)$ be the coefficients of

```math
P(q)=\sum_{m\ge 1}(-1)^{m-1}\frac{q^{2m^2}}{(-q;q^2)_{2m}}
```

(in [A], $-p(n)$ is a signed count of a class of partitions). With

```math
\begin{aligned}
C(n)&=(-1)^n\sqrt\pi\,\operatorname{Re}\Big\{(1+i)\sqrt{2/\sqrt3}\;\sum_{k\ge 0}\beta_k\Big(\frac{A_1}{n}\Big)^{(2k+1)/4}I_{k+1/2}\big(2\sqrt{A_1n}\big)\Big\}\\
&\sim(-1)^n\,3^{-1/4}\,n^{-1/2}\,e^{\sqrt{\mathrm{Cl}_2\,n}}\cos\!\big(\sqrt{\mathrm{Cl}_2\,n}+\tfrac{\pi}{4}\big)
\end{aligned}
```

we expect, with some $c'<\sqrt{\mathrm{Cl}_2}/2$,

```math
-2\,p(n)=C(n)+O\big(e^{c'\sqrt n}\big),\qquad c(n)=C(n)+(-1)^n\,V_1(n)+O\big(e^{c'\sqrt n}\big),
```

where $V_1(n)$ are the coefficients of $v_1(q)=\sum_m q^{m(m+1)/2}/(-q^2;q^2)_m$, whose main term (of size $e^{(\sqrt{\mathrm{Cl}_2}/2)\sqrt n}$) is Theorem 1.3 of [FMRS]. The two statements are equivalent by Ramanujan's identity $\theta_4(q)\,\mathcal{O}(q)=v_1(-q)-2P(q)$ ([A], (1.10) and (1.11)).

## 3. All roots of unity

Write $e(t)=e^{2\pi it}$, and let $\zeta=e(p/N)$ be a primitive $N$-th root of unity.

**The expansions.** In every direction $|\arg w|<\pi/2$,

```math
\begin{aligned}
N\text{ odd:}\quad&\mathcal{O}(\zeta e^{-w})\sim e^{\pi^2/(20N^2w)}\big(c_0+c_1w+c_2w^2+\dots\big),\\
N\text{ even:}\quad&\mathcal{O}(\zeta e^{-w})\sim e^{2i\,\mathrm{Cl}_2/(N^2w)}\big(c_0^{+}+c_1^{+}w+\dots\big)+e^{-2i\,\mathrm{Cl}_2/(N^2w)}\big(c_0^{-}+c_1^{-}w+\dots\big),
\end{aligned}
```

with coefficients $c_j=c_j(\zeta)$ that our program computes to any order. Examples:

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
D_{N,T}(n)=\sum_{\zeta\text{ of order }N}\mathrm{OE}(T)\,\bar\zeta^{\,T}\cdot\Big[\text{the sum for }\zeta\text{ in }Z_N(n)\text{ with each }E\text{ replaced by }E-\frac{4\pi^2T}{N^2}\Big],
```

of size $e^{\rho\sqrt n}$ with $\rho\approx\mathrm{Cl}_2/(\pi N\sqrt T)$: 0.1615 for (N, T) = (2, 1), 0.0933 for (2, 3), 0.0808 for (4, 1). These terms are exponentially small beyond all orders near $\zeta$ on the radius, and still contribute to the coefficients, because their exponents are not real. (Their Bessel series diverge and are truncated at the smallest term; those of the $Z_N$ converge.)

**Conjecture 3 (the sum over roots of unity).** For every $\rho>0$ that is not one of the rates,

```math
\mathrm{OE}(n)=\sum_{N:\ \rho_N>\rho}Z_N(n)+\sum_{\substack{N\text{ even},\ T\ge 1\\ \text{rate}>\rho}}D_{N,T}(n)+O\big(e^{\rho\sqrt n}\big).
```

## 4. What is proved

Two exact identities (repository, addenda v48 and v49, Propositions K and K′) express $\mathcal{O}(-q)$ and $\mathcal{O}(q)$ by state integrals of Faddeev's quantum dilogarithm times q-series in the dual nome. With $q=e^{-w}$ and $P=e^{-2\pi^2/w}$:

```math
\mathcal{O}(q)=A(P)\,J_0+i\,P^{3/4}B(P)\,J_2,\qquad A(P)=\sum_k\frac{(-1)^kP^{k^2}}{(P;P)_{2k}},\quad B(P)=\sum_k\frac{(-1)^kP^{k(k+2)}}{(P;P)_{2k+1}},
```

where $J_0$, $J_2$ are two values of one state integral. They rest on a statement near $q=1$ and $q=-1$ (addendum v43, Proposition J) and on a factorisation theorem for these integrals (addendum v12). This is the known pattern for state integrals and Nahm sums (Garoufalidis–Kashaev; Garoufalidis–Zagier [GZ]).

Since 8–9 December 2026, a circle-method proof using an integral of Mordell's type (addenda v189, v190, v192) proves the leading parity term of Conjecture 1 and every fixed number of terms of $W(n)$ relative to the short-arc integral $M^*(n)$ at $q=1$ (with the coefficients of §2), as well as the expansion of $c(n)$ and $-2p(n)$ in Conjecture 2 to every fixed order with no arc integral remaining. Since 11 December 2026 (addendum v210): $M^*(n)=\sqrt{2/\sqrt5}\,\sum_{j<J(n)}\alpha_j\,(A_0/n)^{(j+1)/2}I_{j+1}(2\sqrt{A_0n})+O(e^{0.994\sqrt n})$ with $J(n)=\lfloor 0.5162\sqrt n\rfloor$ by an exact Laplace-integral form of the remainder of the infinite product (known: Garoufalidis–Kashaev [GK], Aljanabi–Mondal [AM], see §7; found here without these papers) and two certified computations. Addenda v211 and v212 prove the same bound at $q=-1$: $\mathrm{OE}(n)=M_{J(n)}(n)+(-1)^nW_{J'(n)}(n)+O(e^{0.994\sqrt n})$ with $J'(n)=\lfloor\sqrt n/4\rfloor$ (and $\sqrt{\mathrm{Cl}_2}=1.0074$); this is Conjecture 1 with both series cut. Addendum v215 proves the expansion of $\mathcal O$ at $q=\pm i$ to every order in a sector: on the radius $\mathcal O(ie^{-t})=(3(2-\sqrt3))^{-1/4}e^{-i\mathrm{Cl}_2/(8t)}+i\,(3(2+\sqrt3))^{-1/4}e^{i\mathrm{Cl}_2/(8t)}+O(t)$; the corresponding terms of $\mathrm{OE}(n)$ are not yet isolated; addendum v216 does the same at the roots of the orders 3 and 6, and addendum v217 bounds $\mathcal O$ and $\theta_4\mathcal O$ on the rest of the circle $|q|=e^{-t}$ by $e^{\pi^2/(180t)+o(1/t)}$, below the size $e^{\mathrm{Cl}_2/(16t)}$ of the terms at $q=\pm i$. Addendum v218 proves, for the coefficients $c(n)$ of $\theta_4\mathcal O$ and $J=\lfloor\sqrt n/2\rfloor$: $c(n)=C_J(n)+F_4(n)+O(n^{-1}e^{(\sqrt{\mathrm{Cl}_2}/2)\sqrt n})$ with $F_4(n)=\frac{e^{w}}{\sqrt{2n}}\,[a_+\cos(w+\tfrac\pi4-\tfrac{\pi n}2)+a_-\cos(w+\tfrac\pi4+\tfrac{\pi n}2)]$, $w=\sqrt{\mathrm{Cl}_2\,n}/2$, $a_\pm=(3(2\pm\sqrt3))^{-1/4}$, the contribution of $q=\pm i$ (computer-assisted). Addendum v219 cuts the series of $q=\pm i$ after $\lfloor\sqrt n/8\rfloor$ terms as well: $c(n)=C_J(n)+C^{(4)}_{J_4}(n)+O(e^{0.4999\sqrt n})$; $(-1)^nF_4(n)$ is the main term of [FMRS] for $V_1(n)$; and the two statements of Conjecture 2 are equivalent to each other. Addendum v220 proves them, with the series cut: $-2p(n)=C_J(n)+O(e^{0.4999\sqrt n})$ and $c(n)=C_J(n)+(-1)^nV_1(n)+O(e^{0.4999\sqrt n})$, where $\sqrt{\mathrm{Cl}_2}/2=0.5037$; the proof bounds $P$ and $v_1$ on the circle by their partial products and uses Ramanujan's identity $\theta_4\mathcal O=v_1(-q)-2P$ (computer-assisted). Addendum v221 finds the next term: numerically $-2p(n)-C_J(n)$ is close to $S_6(n)=3^{-7/12}n^{-1/2}e^{x}\cos(x+\pi n/3+\pi/4)$, $x=\sqrt{\mathrm{Cl}_2\,n}/3$, the term of the sixth roots of unity, and on the circle of the radius $\sqrt{\mathrm{Cl}_2}/(6\sqrt n)$ it is proved that $-2p(n)$ is the integral of $\theta_4\mathcal O$ over a short arc at $q=-1$ plus $S_6(n)+O(n^{-1}e^{x})$; that this arc gives $C_J(n)$ at that level is proved in addendum v225 (a Laplace form of the function at $q=-1$ along the direction of $\tau$ on a certified contour, and the circle method with two numbers of terms), so $-2p(n)=C_J(n)+S_6(n)+O(n^{-1}e^{x})$ (computer-assisted). Addendum v213 proves that the coefficients produced by these proofs are the $\alpha_j,\beta_j$ of §2 for every $j$ (the formal recipe and the recipe of the proofs are one rational function of the saddle point), and that $\alpha_j\in\mathbb Q$ for even $j$, $\alpha_j\in\mathbb Q\sqrt5$ for odd $j$, and the same for $\beta_j$ with $\sqrt{-3}$. Addendum v230 proves $|\alpha_j|\le K\,j!\,1.95^{-j}$ (through the saddle at the Galois conjugate point, where the inverse of the phase can be certified on a large disc), so that the Bessel series $M(n)$ converges for every $n$. Addendum v232 proves the clause of Conjecture 1 with every $c>\sqrt{\mathrm{Cl}_2}/2$ (rechecked by a second instance, 16 Dec 2026): with $J=\lfloor\sqrt n/2\rfloor$, $\mathrm{OE}(n)=M_J(n)+(-1)^nW_J(n)+F_4(n)+O(n^{-5/4}e^{(\sqrt{\mathrm{Cl}_2}/2)\sqrt n})$, where $F_4(n)=2\,\mathrm{Re}\{i^{-n}[\,i\,a_+B_0(i\mathrm{Cl}_2/8,n)+a_-B_0(-i\mathrm{Cl}_2/8,n)]\}$ with $B_0(A,n)=(A/n)^{1/2}I_1(2\sqrt{An})$ and $a_\pm=(3(2\pm\sqrt3))^{-1/4}$ is the term of the fourth roots of unity, of the size $n^{-3/4}e^{(\sqrt{\mathrm{Cl}_2}/2)\sqrt n}$; $\limsup|\mathrm{OE}(n)-M_J(n)-(-1)^nW_J(n)|\,n^{3/4}e^{-(\sqrt{\mathrm{Cl}_2}/2)\sqrt n}=\mathrm{Cl}_2^{1/4}/\sqrt{2\pi}=0.4004$, so $c=\sqrt{\mathrm{Cl}_2}/2$ is attained and cannot be lowered. The step that was missing at $q=1$ is elementary: in the half-strip $0<\mathrm{Re}\,u<\pi$ the zero set of the imaginary part of the phase is a graph over the real axis, so the path of steepest descent is known for its whole length and the Laplace form holds with the full gain in every direction, without a certified computation. Still open: the other roots of unity in Conjecture 3.

Numerically, at $q=1$ the complete expansion, including all exponentially small terms that we can test, is the exact formula with each integral replaced by one saddle. Its second term is the Galois conjugate of the first ($\sqrt5\to-\sqrt5$); it does not grow in the counts. At $q=-1$ the analogous identity holds; there the dual factor looked like $\mathcal{O}(-p)$ on both exponentials, which is now explained (numerically in addendum v226, with proofs in v227 to v229: two combinations of $G(\pm i;q)$ with series in the dual nome equal the Borel sums of the two saddle series, so that above the real axis $\mathcal{O}(-q)=\tfrac12(1+i)\,\mathcal{O}(-p)\,\mathfrak{S}_+ +\tfrac12(1-i)\,A_3(p)\,\mathfrak{S}_-$ with the two series of the exact identity; the leading exponential carries $\mathcal{O}(-p)$ in each half-plane, and the state integrals are single Borel-summed saddles below the real axis. Addendum v227 proves the half that concerns the smaller exponential, to the leading order and uniformly up to the imaginary axis: $o_1(p)G(i;q)+e_1(p)G(-i;q)=\sqrt{2/\sqrt3}\;e^{-i\,\mathrm{Cl}_2/(2\tau)}(1+O(|\tau|))$ for $\pi/12\le\arg\tau<\pi/2$, where $e_1,o_1$ are the parts with even and odd $n$ of the dual series; hence $G(-i;q)$ and $\mathcal{O}(-q)$ are fixed series in $p$ times $G(i;q)$ up to exponentially small terms. Addendum v228 proves the half that concerns the leading exponential, as an asymptotic expansion to all orders: uniformly for $\pi/12\le\arg\tau<\pi/2$ and $|p|\le p_0<1$, $\mathcal{O}(-q)\,e^{-i\,\mathrm{Cl}_2/(2\tau)}=\tfrac12(1+i)\sqrt{2/\sqrt3}\;\mathcal{O}(-p)\sum_{j<J}\beta_j\tau^j+O(|\tau|^J)$. So at $q=-1$ the dual factor $\mathcal{O}(-p)$ is proved; with about $0.35/|\tau|$ terms the error is at most a constant times $e^{-0.362/|\tau|}$ for $\arg\tau\ge 68.2^\circ$ (addendum v229). That the combinations are exactly Borel sums is not proved. The mechanism is the one of holomorphic quantum modular forms (Garoufalidis and Zagier): a series in $q$ equals series in the dual nome times state integrals; for integer parameters Fantini and Wheeler (arXiv:2410.20973) prove that such integrals are the Borel sums of their saddle series. Our integrals have half-integer parameters and are not covered by their statement; a search (14 Dec 2026) did not find the series $\mathcal{O}$ or the factor $\mathcal{O}(-p)$ in that literature. The tool of these proofs, the quotient of the infinite product by a product in the dual nome as a Laplace integral along a ray that may be turned, is known: the quotient is Faddeev's quantum dilogarithm, and the formula is Theorem 1.3 of [GK] (and, for real arguments, Theorem 3.8 of [AM]); what the proofs add is its use on lines of steepest descent, with bounds uniform up to the imaginary axis.)

## 5. Where the conjectures come from

- **$q=1$.** $\mathcal{O}(e^{-\varepsilon})=\sqrt{2/\sqrt5}\;e^{\pi^2/(20\varepsilon)}\sum_j\alpha_j\varepsilon^j$. The saddle of the Nahm sum is $X=(3-\sqrt5)/2$, the root of $X^{1/2}+X=1$.
- **$q=-1$.** For real $\varepsilon$, $\mathcal{O}(-e^{-\varepsilon})=\operatorname{Re}[(1+i)\,G(\varepsilon)]$ with $G(\varepsilon)=\sum_m i^m e^{-\varepsilon m(m+1)/2}/(e^{-2\varepsilon};e^{-2\varepsilon})_m=\sqrt{2/\sqrt3}\;e^{i\,\mathrm{Cl}_2/(2\varepsilon)}\sum_j\beta_j\varepsilon^j$. The twist by $i$ moves the saddle to $X=e^{-\pi i/3}$, a root of $(1-X)^2=-X$, and the exponent becomes purely imaginary. On the radius, $\mathcal{O}$ is bounded at $q=-1$ and oscillates: $\mathcal{O}(-e^{-\varepsilon})\approx 2\cdot3^{-1/4}\cos(\mathrm{Cl}_2/(2\varepsilon)+\pi/4)$.
- **The coefficients** come from the standard formal procedure: Euler–Maclaurin for the q-Pochhammer symbol, the sum over $m$ replaced by an integral, Laplace expansion at the saddle. As a test, the same program returns exactly the known expansions of the two Rogers–Ramanujan functions.
- **From generating function to coefficients:** $\frac{1}{2\pi i}\int\varepsilon^j e^{B/\varepsilon+n\varepsilon}\,d\varepsilon=(B/n)^{(j+1)/2}I_{j+1}(2\sqrt{Bn})$, applied term by term at each point. For Conjecture 3 the same procedure is applied at every root of unity; which saddles are present was decided numerically.

## 6. Evidence

OE(n) was computed exactly (integers) up to n = 40 001.

**Conjecture 1,** with 15 terms of each series ($M_K$ is the main series truncated after the term $j=K$):

| n | $\mathrm{OE}/M_0-1$ | $\mathrm{OE}/M_1-1$ | $\mathrm{OE}/M_{14}-1$ | $(\mathrm{OE}-M_{14})/((-1)^nW)$ |
|---|---|---|---|---|
| 100 | $5.0\cdot10^{-3}$ | $8.6\cdot10^{-3}$ | $8.5\cdot10^{-3}$ | 1.029 |
| 400 | $-2.3\cdot10^{-3}$ | $-4.3\cdot10^{-4}$ | $-4.6\cdot10^{-4}$ | 1.0000048 |
| 1600 | $-9.5\cdot10^{-4}$ | $6.0\cdot10^{-6}$ | $-1.6\cdot10^{-7}$ | 1.0000000015 |
| 3200 | $-6.8\cdot10^{-4}$ | $3.2\cdot10^{-6}$ | $-1.4\cdot10^{-11}$ | $1+5\cdot10^{-12}$ |
| 6000 | $-5.0\cdot10^{-4}$ | $1.7\cdot10^{-6}$ | $-5.4\cdot10^{-14}$ | $1+5\cdot10^{-17}$ |

Once $M$ is taken with enough terms, the error stops improving exactly at the level of $W$, and what is left is $(-1)^nW(n)$. For small n the effect is visible to the eye: $\mathrm{OE}(n)/M(n)-1$ is $+0.0085$ at n = 100 and $-0.0095$ at n = 101.

**Conjecture 2,** where nothing has to be subtracted:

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
- **How our statements relate to theirs.** Ramanujan's identity splits $\theta_4\,\mathcal{O}$ by the order of the roots of unity: $v_1$ carries the orders divisible by 4 (their theorem), $P$ the point $q=-1$ (our expansion). Conjecture 2 says exactly this at the level of coefficients. Our statements do not follow from theirs, because the identity contains $P$, about which their paper says nothing. As a check, our formal expansion reproduces the constants of their Theorem 1.2 (3) to 39 digits.
- **Kalita, Kundu, Storzer and Wang [KKSW]** (found on 12 Dec 2026, after the statements above were written; read in full) prove the leading term of the coefficients of three more of Andrews's series, among them $v_4(q)=\sum(-1)^nq^{2n^2}/(-q;q^2)_{2n}=1-P(q)$: $V_4(n)=(-1)^n(2\cdot3^{1/4})^{-1}n^{-1/2}e^{\sqrt{\mathrm{Cl}_2 n}}\cos(\sqrt{\mathrm{Cl}_2 n}+\pi/4)(1+O(n^{-1/2}))+O(e^{(\sqrt{\mathrm{Cl}_2}/2)\sqrt n}/\sqrt n)$. **So the leading term of our statement for the coefficients of $P$ is their theorem, and with [FMRS] and Ramanujan's identity the leading term of $c(n)$ in Conjecture 2 follows from the literature.** Their constants agree with ours and with the exact coefficients. They do not treat $\mathcal O$ or OE(n). Not in their paper: the expansions to every order, the cut series with an error below $e^{(\sqrt{\mathrm{Cl}_2}/2)\sqrt n}$, and the parity term of OE(n) (Conjecture 1).
- **Garoufalidis–Kashaev [GK], Aljanabi–Mondal [AM]** (found on 14 Dec 2026, after the proofs were written; both read in full): the Borel transform of the correction series of the infinite product $(z;q)_\infty$ in closed form, and its Laplace transforms as quotients of products in $q$ and in the dual nome (Faddeev's quantum dilogarithm). The exact formulas for the product on which our proofs at $q=\pm1$ rest (addenda v210, v218, v227, v228) are these, in other variables. **Fantini–Wheeler [FW]** (read in full): Borel summability of state integrals with integer parameters; ours have half-integers.
- **Zagier [Z], Garoufalidis–Zagier [GZ]:** asymptotics of Nahm sums at roots of unity. We expect that our expansions are instances of their theory, and that a proof of the conjectures is within reach of the method of [FMRS].
- **A clash of names.** "Partitions with parts separated by parity" (Andrews; Bringmann–Craig–Nazaroglu, arXiv:2403.00635 and arXiv:2409.17818) are a different family, and the function called OE(n) by Punia and Kumar (arXiv:2610.18319) is a different one from the OE(n) of Andrews [A] and Jang [J] used here. These papers were read in full by the second model; there is no overlap.

## 8. Questions

1. Is the tetrahedron term in OE(n) known? (For the coefficients of $P$ its leading term is in [KKSW].) Can the method of [FMRS] be run for $\mathcal{O}$ at $q=\pm1$ to prove Conjectures 1 and 2?
2. Is there a combinatorial reason for an oscillation in $\sqrt n$ between the counts for even and odd n?
3. Is there an exact formula of Rademacher type? The dual terms show that it cannot consist of the primary terms alone, and their series diverge, so it would need a prescription for summing them. Why is the dual series at a root of even order the function $\mathcal{O}$ itself, at $\bar\zeta\,p_N$?
4. For N odd the numbers $(\sqrt5/2)\,|c_0(\zeta)|^2$ over the roots of order N have integer sum and product for N ≤ 15. Is there a closed formula for $c_0(\zeta)$, as for the cyclic quantum dilogarithm in [GZ]?

## 9. Where to check

- The full note, with more detail on every point: [`docs/odd-even-partitions-note-v4.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/odd-even-partitions-note-v4.md); the derivations are addenda v43 to v49 in `docs/`.
- Scripts: `psi_star/v45/formal.py` (exact coefficients, no external modules) and `psi_star/v45/t1_test.py` (the tables for Conjecture 1) run in a few seconds; `psi_star/v47/c1_theta.py` (Conjecture 2); `psi_star/v48/roots.py` and `n1_counts.py` (Conjecture 3; about 20 minutes).
- The second model's reports: `docs/psi-star-stress-test-v4.md`, `-v4b.md`, `-v5.md`.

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

M. Klingemann, with Claude Fable 5.2 (Anthropic), *A parity term in the number of odd-even partitions, governed by the volume of the ideal tetrahedron*, research announcement, draft v2, 6 December 2026. https://quasimondo.github.io/mock-theta-census/draft-odd-even-partitions-v2.html
