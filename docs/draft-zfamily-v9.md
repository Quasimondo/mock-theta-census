# A two-variable family containing the fifth-order mock theta functions: an exact state-integral formula, a tetrahedron-volume rule, and the modular group

**Research announcement. Draft v9, 18 December 2026.** (New against v3 of 6 December: §7, the growth along the radius at every root of unity, Theorems 7 to 10, and the finite description of the amplitude at the end of §7. Since v8: Theorem 10, the growth at the zero $z=\zeta$ of the amplitude, and what is formalised in Lean 4. New in v9: that growth is now proved at every root of odd order divisible by 5. Sections 1 to 6 are unchanged.)

Mario Klingemann (direction), with AI models: the proofs were written by Claude Fable 5.2 (Anthropic), and those of Theorem 10 and of the growth at the zero $z=\zeta$ in §7 by Gemini Neon (in Antigravity); the numerical statements were rechecked by a second model, Claude Opus 5.5, with separate code, in several adversarial rounds whose reports are in the repository.

**Status of this draft.** Every proof behind this announcement was written by an AI model. None has been verified by a mathematician. "Proved" below means that a complete argument is written in the repository; it does not mean refereed. Only Theorem 8 and some algebraic steps are formalised in a proof assistant (§9). The search of the literature is partial, and nothing here is a claim of priority. Corrections are welcome: [github.com/Quasimondo/mock-theta-census](https://github.com/Quasimondo/mock-theta-census).

**Keywords.** mock theta functions, fifth-order mock theta functions, Ramanujan, state integrals, Faddeev quantum dilogarithm, Nahm sums, quantum modular forms, holomorphic quantum modular forms, Jacobi variable, Mordell integrals, false theta functions, ideal tetrahedron, Bloch–Wigner dilogarithm, volume conjecture, resurgence, radial limits at roots of unity.

---

## Abstract

The two-variable series

```math
\mathfrak{F}(z,y;q)=\sum_{n\ge 0}z^n\,q^{n(n+1)/2}\,(y;q)_n
```

contains Ramanujan's fifth-order mock theta functions $\psi_1,\psi_0$ ($y=-q$; $z=1,q$) and $\varphi_0,\varphi_1$ ($y=-q^{1/2}$; $z=q^{\mp1/2}$), each up to a power of $q$, and at $z=-1$ a "sign twist" $\psi_1^*$ that is not mock modular. We announce, for the whole family:

1. **An exact formula.** Every member is a state integral of Faddeev's quantum dilogarithm plus state integrals times the same family at the dual point.
2. **A volume rule.** For $|z|=1$, $z\ne1$, the growth of $\mathfrak{F}(z,-q;q)$ at the roots of unity $q=e^{2\pi i/X}$, $X$ even, is $\mathrm{Vol}(z)/2\pi$, where $\mathrm{Vol}(z)$ is the volume of the ideal tetrahedron with shape $W$, $W^2+W=1/z$. At $z=-1$ this is the regular ideal tetrahedron; at $z=1$ the volume is 0.
3. **Every root of unity.** Along the radius to a root of unity of odd order $m$, $\mathfrak{F}(z,-q;q)$ grows like $t^{-1/2}e^{R/(m^2t)}$ exactly when $z^m$ is closer to 1 than $a_0=0.10737$ of a turn (apart from the zeros of an explicit amplitude; at $z=1$ these are the roots with $5\mid m$ and $h\equiv\pm2\pmod 5$), and is bounded otherwise, with a finite sum divided by $1-2z^m$ as its limit; $R$ is the real part of the saddle value of one dilogarithm potential, whose imaginary part is $\pm\mathrm{Vol}(z^m)$. At even order the function tends to the finite sum of the volume rule.
4. **The classical laws as the endpoint.** At $z=1$ and $z=q$ the exact formula becomes the transformation laws of $\psi_1,\psi_0,f_1,f_0$ of Zwegers and Gordon–McIntosh: the state integrals become entries of the S-matrix of the Rogers–Ramanujan functions, and the kernel integral becomes the Mordell integral.
5. **The modular group.** $(1,F(z),F(zq))$ is the first row of a $3\times3$ matrix of q-series that transforms under $\Gamma_0(2)$ with a cocycle of state integrals, holomorphic on a cut plane, with $z$ as a continuous Jacobi variable. With $y$ free, one frame transforms under the generators $S$ and $T$ of $\mathrm{SL}_2(\mathbb{Z})$, with two Jacobi variables.

So one kernel integral interpolates between the Borel sum of a divergent series at $z=-1$ and a Mordell integral at $z=1$, and the state integrals interpolate between carrying a hyperbolic volume and being S-matrix entries.

## 1. The family

For $|q|<1$ put $F(z;q)=\mathfrak{F}(z,-q;q)=\sum_{n\ge0}z^nq^{n(n+1)/2}(-q;q)_n$. Then

```math
\psi_1(q)=F(1;q),\qquad \psi_0(q)=q\,F(q;q),\qquad \psi_1^*(q)=F(-1;q),
```

and with $U(z;r)=\mathfrak{F}(z,-r;r^2)=\sum_n z^nr^{n(n+1)}(-r;r^2)_n$: $\varphi_0(r)=U(1/r;r)$, $\varphi_1(r)=r\,U(r;r)$.

**Notation.** $q=e^{2\pi ix}$ with $\operatorname{Im}x>0$; $b=\sqrt x$, $t=-2\pi ix$, $p=e^{-\pi i/x}$; $z=e^{2\pi ia}$ and $T=e^{\pi i(2a-1)/x}$. Faddeev's quantum dilogarithm [F] and the two integrals are

```math
\begin{aligned}
\Phi_b(y)&=\frac{(-q^{1/2}e^{2\pi by};q)_\infty}{(-p\,e^{2\pi y/b};p^2)_\infty},\\
I(u)&=\int_L\frac{e^{-\pi iy^2+2\pi uy}}{\Phi_b(y)}\,dy,\\
J(u)&=\int_L\frac{e^{-\pi iy^2+2\pi uy}}{\Phi_b(y)\,(1+e^{2\pi y/b})}\,dy,
\end{aligned}
```

along a contour $L$ specified in the repository, and $P=2^{-1/2}e^{\pi^2/(12t)+t/6}/b$. The dual series is the same family at the dual point:

```math
\mathcal{W}(T;p)=\sum_{k\ge0}(-T)^k\,p^{k^2+k}\,(p;p^2)_k=\mathfrak{F}(-T,p;p^2).
```

## 2. The exact formula

**Theorem 1** (proved). For every $a\in\mathbb{C}$ and $\operatorname{Im}x>0$,

```math
\begin{aligned}
F(z;q)=i\,P\,e^{-\pi ia}\Big[\,&J(a/b)-I\big((a-1)/b\big)\,\mathcal{W}(T;p)\\
&+p\,T\,I(a/b)\,\mathcal{W}(p^2T;p)\Big].
\end{aligned}
```

The state integrals $I(u)$ are bilinear in a rank-one Nahm sum with a Jacobi variable, $H(y;q)=\sum_m y^mq^{m^2/4}/(q;q)_m$, at $q$ and at the dual nome. For $0<a<1$ the three terms are a trivial sector ($J$), a growing one and a decaying one.

**Theorem 2** (two variables; proved). Let $y=-q\,e^{2\pi ic_0}$, $a_1=a-c_0$, $\tilde w=e^{2\pi ic_0/x}$ and $T_1=\tilde w\,p\,e^{2\pi ia_1/x}$. For admissible $c_0$ (a condition on the contour; a variant of the formula removes every restriction on $y$),

```math
\begin{aligned}
\mathfrak{F}(z,y;q)=\nu\,\Big[\,&J(a_1/b;\tilde w)-\tilde w\,I\big((a_1-1)/b\big)\,\mathfrak{F}(-T_1,\tilde wp;p^2)\\
&+\tilde w\,p\,T_1\,I(a_1/b)\,\mathfrak{F}(-p^2T_1,\tilde wp;p^2)\Big],
\end{aligned}
```

with an elementary factor $\nu$ and a kernel integral $J(v;w)$ whose kernel is $1/(1+e^{2\pi y/b}/w)$. The dual series are the same function at the dual point. For $c_0=0$ this is Theorem 1.

## 3. The volume rule

For $z=e^{2\pi ia}$, $0<a<1$, let $W$ be the root of

```math
W^2+W=\frac1z
```

with $\operatorname{Im}W>0$, and $\mathrm{Vol}(z)=|D(-W)|$ with the Bloch–Wigner dilogarithm $D$. This is the volume of the ideal tetrahedron with shape $W$; $\mathrm{Vol}(-1)=\mathrm{Cl}_2(\pi/3)=1.0149416\ldots$, and $\mathrm{Vol}(z)\to0$ as $z\to1$.

**Theorem 3** (proved). For even $X$, $x=1/X$ and $q_0=e^{2\pi i/X}$ the series is a finite sum, and with the integrals taken at real $b$

```math
\begin{aligned}
F(z;q_0)&=\sum_{n<X/2}z^n\,q_0^{n(n+1)/2}\,(-q_0;q_0)_n\\
&=i\,P\,e^{-\pi ia}\Big[\,J(a/b)-I\big((a-1)/b\big)+z^X\,I(a/b)\Big].
\end{aligned}
```

Its leading term is explicit, with a relative error $O(1/X)$ for fixed $a$, and

```math
\lim_{X\to\infty,\ X\text{ even}}\ \frac1X\,\log\big|F(z;e^{2\pi i/X})\big|=\frac{\mathrm{Vol}(z)}{2\pi}.
```

The proof is a saddle-point analysis of the growing and of the decaying state integral on explicit contours, with no computer-assisted step, and a bound for the kernel integral that uses $|\Phi_b|=1$ on the real line for real $b$. What happens when the root of unity is fixed and $q$ tends to it along the radius is the subject of §7.

## 4. The classical points

**Theorem 4** (proved, given classical identities and the known transformation law of $\chi_0,\chi_1$). At $z=1$ and $z=q$:

- the state integrals $I(0)$, $I(1/b)$, $I(b)$, $I(b+1/b)$ are powers of $q$ and $p$ times $\tfrac{2}{\sqrt5}\sin\tfrac{\pi}{5}$, $\tfrac{2}{\sqrt5}\sin\tfrac{2\pi}{5}$, the entries of the S-matrix of the Rogers–Ramanujan functions;
- the dual series become $\varphi_0(-p)$, $\varphi_1(-p)$ (and $F_0$, $F_1$ on the other route);
- the kernel integrals are Mordell integrals: $2i\,q^{11/60}P\,J(1/b)=(60t/\pi)^{1/2}L(2/5,10t)$ and $2i\,q^{29/60}P\,J(b+1/b)=(60t/\pi)^{1/2}L(1/5,10t)$, with $L(r,\alpha)$ the Mordell integral of the fifth-order laws;
- Theorem 1 becomes the four transformation laws of $f_1,\psi_1,f_0,\psi_0$ of Zwegers [Zw] and Gordon–McIntosh [GM], term by term.

At the other end, $z=-1$, the kernel integral is the Borel sum of a divergent series, and $\psi_1^*$ is not a modular form, a mock modular form, a false theta function, or a finite sum of products of such (proved, given standard growth bounds).

## 5. The modular group

**Theorem 5** (proved). There is a $3\times3$ matrix $\mathbf{J}(a;x)$ of q-series, with first row $(1,F(z),F(zq))$ and lower rows built from the Nahm sum $H$, such that $\mathbf{J}(a;x+1)=C_T\,\mathbf{J}(a;x)$ and, for $\gamma=\begin{pmatrix}1&0\\2&1\end{pmatrix}$ acting by $(a,x)\mapsto(a/(2x+1),\,x/(2x+1))$,

```math
\mathbf{J}(\gamma(a;x))=\Lambda\cdot\mathbf{J}(a;x)\cdot\Omega_\gamma(a,x),
```

with $\Lambda$ elementary and $\Omega_\gamma$ a matrix of state integrals. $\Omega_\gamma$ continues holomorphically to $x\in\mathbb{C}\setminus(-\infty,-\tfrac12]$, and this is its exact domain. For every $g\in\Gamma_0(2)$ there is a product formula for $\Omega_g$, and on $\Gamma_0(2)$ it is a cocycle. So $(1,F(z),F(zq))$ is the first row of a matrix-valued holomorphic quantum modular form in the sense of Garoufalidis and Zagier [GZ], of weight $\tfrac12$, with a Jacobi variable (not to be confused with the quantum Jacobi forms of Bringmann and Folsom [BF], which are scalar functions on $\mathbb{Q}\times\mathbb{Q}$). The divergent perturbative series of $F$ at $x=0$ transforms by the convergent Taylor series of $\Omega_\gamma$.

**Theorem 6** (two Jacobi variables; proved, the statement on $\varphi_0,\varphi_1$ given the classical inputs of Theorem 4). For $\mathfrak{F}(z,y;q)$ with $z=-e^{2\pi ia_0}$, $y=-q^{1/2}e^{2\pi i\kappa}$ there is one frame $\mathbf{J}$ on which $S$ acts by $(a_0,\kappa,x)\mapsto(a_0/x,\kappa/x,-1/x)$ and $T$ by a constant matrix, with a matrix of state integrals in the law for $S$; for every $g\in\mathrm{SL}_2(\mathbb{Z})$ with lower left entry $C>0$ there is a matrix $\Omega_g$ along a Euclidean word. $\Gamma_0(2)$ is the stabiliser of $y=-q$, and $y=-q^{1/2}$, the fixed point of $S$, is the family of $\varphi_0,\varphi_1$, which transform into themselves with the Rogers–Ramanujan S-matrix. The cocycle property for general $y$ is open.

## 6. Across the real axis

The same kernel integrals continue to $|q|>1$. There the transformation law has one solution, a pair of false theta functions. The reason (proved, given the classical laws): the kernel integrals are the period integral of one theta pair of weight 3/2, which is the shadow of $(\varphi_0,\varphi_1)$ above the axis and whose Eichler integral is the false theta pair below it. So the state integrals realise the correspondence between mock and false theta functions under $q\to1/q$, for all ten fifth-order functions.

## 7. Radial growth at every root of unity

In Theorem 3 the variable $q$ is a root of unity and its order grows. Here the root is fixed and $q$ tends to it along the radius. Let $\zeta=e^{2\pi ih/m}$ with $\gcd(h,m)=1$, let $z=e^{2\pi ia}$ with real $a$, and let $\alpha\in(-\tfrac12,\tfrac12]$ be $ma$ modulo 1, so that $z^m=e^{2\pi i\alpha}$. For $|\alpha|<\tfrac12$ the equation $w^2+w=z^{-m}$ (the shape equation of §3 for $z^m$) has exactly one root $w$ in the open unit disc. Put

```math
V(\alpha)=\mathrm{Li}_2(-w)-\tfrac12\log^2w-2\pi i\alpha\,\log w+\frac{\pi^2}{12},\qquad R(\alpha)=\operatorname{Re}V(\alpha),
```

with principal logarithms. This is the value of the potential $2\pi i\alpha X-X^2/2+\mathrm{Li}_2(-e^{-X})+\pi^2/12$ at its saddle $X=-\log w$. Its imaginary part is the volume of §3: $\operatorname{Im}V(\alpha)=D(-w)$ and $|D(-w)|=\mathrm{Vol}(z^m)$, because $\arg w+\arg(1+w)=-2\pi\alpha$, the other root of the shape equation is $-1-w$, and $D(1+w)=-D(-w)$. The real part $R$ is even, strictly decreasing on $[0,\tfrac12)$ from $R(0)=\pi^2/60$ to $-\pi^2/3$, and has exactly one zero, $a_0=0.1073658\ldots$

**Theorem 7** (odd order; proved). Let $m$ be odd and $|\alpha|<\tfrac12$, and let $y=w^{1/m}$ (principal root). As $t\to0^+$,

```math
F(z;\zeta e^{-t})=\Big(\frac{2\pi\,(1+w)}{m^2t\,(1+2w)}\Big)^{1/2}e^{V(\alpha)/(m^2t)}\,\big(\mathfrak{g}\,A+O(t)\big)+O(1),
```

with

```math
A=\sum_{r=0}^{m-1}\zeta^{r(r+1)/2}\prod_{k=1}^{r}z\,y\,(1+\zeta^ky),\qquad \mathfrak{g}=y^{1/2}\prod_{\rho=1}^{m}\Big(\frac{1+\zeta^\rho y}{1+\zeta^\rho}\Big)^{\rho/m-1/2}.
```

So for $|\alpha|<a_0$ and $A\ne0$: $\log|F(z;\zeta e^{-t})|=R(\alpha)/(m^2t)+\tfrac12\log(1/t)+O(1)$; and for $a_0<|\alpha|\le\tfrac12$ the function stays bounded. For $m=1$ the leading term is $(1+w)\,w^{1/2}\,(\pi/(t(1+2w)))^{1/2}\,e^{V(\alpha)/t}$.

**Theorem 8** (even order; proved). Let $m$ be even. For every $z$ on the unit circle, as $t\to0^+$,

```math
F(z;\zeta e^{-t})=\sum_{n<m/2}z^n\,\zeta^{n(n+1)/2}\,(-\zeta;\zeta)_n+O(t).
```

So at a root of unity of odd order $m$ the function $F(z;\cdot)$ grows along the radius on $m$ arcs of the $z$-circle, of half-width $a_0/m$ around the $m$-th roots of unity, except at the zeros of the amplitude $A$, and is bounded outside their closures. At even order it does not grow for any $z$, and its radial limit is the finite sum of Theorem 3 (there for $h=1$), whose size for large order is given by the volume. One saddle value carries both rules: its imaginary part is the rate of Theorem 3, its real part the rate of Theorem 7.

At $z=1$ the function is $\psi_1$, and the zeros of the amplitude are known. Let $s_j=\sin(j\pi/5)$.

**Theorem 9** ($z=1$; proved, given the classical laws of Theorem 4). Let $m$ be odd and $\zeta=e^{2\pi ih/m}$. As $t\to0^+$,

```math
\psi_1(\zeta e^{-t})=E(t)\,c_{h/m}+O(1),\qquad |E(t)|=\Big(\frac{\pi}{mt}\Big)^{1/2}e^{\pi^2/(60m^2t)}\,(1+O(t)),
```

where $c_{h/m}$ is an entry of the Rogers–Ramanujan representation of the modular group at a matrix with the lower left entry $m$, and

```math
|c_{h/m}|=\begin{cases}\tfrac{2}{\sqrt5}\,s_2=0.8507&m\equiv\pm1\pmod 5,\\[2pt]\tfrac{2}{\sqrt5}\,s_1=0.5257&m\equiv\pm2\pmod 5,\\[2pt]1&5\mid m,\ h\equiv\pm1\pmod 5,\\[2pt]0&5\mid m,\ h\equiv\pm2\pmod 5.\end{cases}
```

So $\psi_1$ is bounded along the radius at a root of unity of odd order exactly when $5\mid m$ and $h\equiv\pm2\pmod 5$. The amplitude of Theorem 7 at $z=1$ satisfies $|\mathfrak{g}\,A|=(m/2)^{1/2}\,|c_{h/m}|/(\tfrac{2}{\sqrt5}s_2)$; in particular $A=0$ exactly at these roots. For $\psi_0(q)=q\,F(q;q)$ the same holds with the first two lines of the table exchanged and the last two exchanged.

The error in Theorem 9 is $O(1)$, not a relative error. The proof chains the law of Theorem 4 under $x\to-1/x$: with the two periods it gives an action of $\Gamma_0(2)$ on the pair $(\psi_1,\psi_0)$ by the Rogers–Ramanujan representation, up to Mordell integrals, which are bounded on the whole upper half-plane; a Euclidean descent carries the cusp $h/m$ to 0.

Where the function is bounded it has a limit, and the limit is a finite sum. Let $F_{[m]}(z;\zeta)=\sum_{n=0}^{m-1}z^n\,\zeta^{n(n+1)/2}\,(-\zeta;\zeta)_n$, the first $m$ terms of the series at $q=\zeta$.

**Theorem 10** (the bounded term; proved). Let $m$ be odd and $0<|\alpha|<\tfrac12$. The term $O(1)$ of Theorem 7 is

```math
\frac{F_{[m]}(z;\zeta)}{1-2z^m}+O(t)\;=\;-\frac{1}{2z}\sum_{n\ge0}\frac{z^{-n}\,\zeta^{n^2+n}}{(-\zeta;\zeta)_n}+O(t).
```

So for $a_0<|\alpha|<\tfrac12$ this is the limit of $F(z;\zeta e^{-t})$, with error $O(t)$; and for $\alpha=\tfrac12$, that is $z^m=-1$, $F(z;\zeta e^{-t})=\tfrac13F_{[m]}(z;\zeta)+O(t)$.

The series on the right converges at the root of unity: from one block of $m$ terms to the next it is multiplied by $1/(2z^m)$. It is the root-of-unity value of the other half of the bilateral series $\sum_{n\in\mathbb{Z}}z^nq^{n(n+1)/2}(-q;q)_n$; so on the arcs where $F$ is bounded the bilateral series tends to 0 along the radius. The constant $\tfrac13$ at $z^m=-1$ is the one found earlier for the sign twist $\psi_1^*$. At $z=1$, where $\alpha=0$ and Theorem 10 does not apply, the same formula holds at the roots where $c_{h/m}=0$: for $5\mid m$ and $h\equiv\pm2\pmod 5$, $\psi_1(\zeta e^{-t})\to-F_{[m]}(1;\zeta)$ (proved, given the classical laws of Theorem 4; this limit is in substance in [BKLMR], see §8).

**The amplitude as a cyclic system** (proved). The amplitude also has a finite description, which gives its size at $z=1$ without asymptotics and without the laws of Theorem 4. Let $c_0=1$, $c_{r+1}=c_r\,zy\,\zeta^{r+1}(1+\zeta^{r+1}y)$; this sequence has period $m$, which is the saddle equation. Let $W_j=\sum_{r \bmod m}c_r\zeta^{jr}$, so that $A=W_0$, and $V_j=(zy)^j\zeta^{j(j+1)/2}W_j$. Then

```math
V_j=V_{j+1}+z^{-1}\zeta^{-(j+1)}\,V_{j+2},\qquad V_{j+m}=\frac{V_j}{1+w}:
```

the recurrence of the Rogers–Ramanujan continued fraction at a root of unity, with a solution that is periodic up to a factor. So $(V_0,V_1)$ is an eigenvector of a $2\times2$ matrix of Schur polynomials $S_k(x)=\sum_i x^i q^{i^2}\binom{k-i}{i}_q$ and $T_k(x)=x\,S_{k-1}(xq)$ at $q=\zeta$, $x=1/z$, with trace 1, determinant $-z^{-m}$ and eigenvalues $1+w$, $-w$. Consequently $A=0$ if and only if $T_m(1/z;\zeta)=0$ and $S_m(1/z;\zeta)=-w$, which for each $h/m$ happens for at most $(m-1)/2$ values of $z$. At $z=1$, where $w=1/\varphi$ with $\varphi$ the golden ratio, Schur's evaluation of his polynomials at roots of unity gives $S_m(1;\zeta)=1,\,0,\,\varphi,\,-1/\varphi$ in the four cases of Theorem 9, and

```math
|A(h/m;1)|^2=\frac{m\,w\,\big(w+S_m(1;\zeta)\big)}{y\,(1+y)},\qquad |\mathfrak{g}\,A|=\Big(\frac m2\Big)^{1/2}\cdot\big(1,\ \varphi^{-1},\ (\sqrt5/\varphi)^{1/2},\ 0\big).
```

For $z\ne1$ the amplitude also vanishes at $z=\zeta$ when $5\mid m$ and $h\equiv\pm1\pmod 5$. Numerically (odd $m\le27$) these are the only zeros of $A$ on the unit circle; this is not proved.

A zero of the amplitude does not by itself make the function bounded. At the zero $z=\zeta$, with $z$ held fixed (proved, given Theorems 7 and 9): for $5\mid m$ and $h\equiv\pm1\pmod 5$,

```math
\big|F(\zeta;\zeta e^{-t})\big|=\Big(\frac{\pi t}{5m}\Big)^{1/2}\varphi^{1/m}\,\big|S_{m-1}'(1;\zeta)\big|\,e^{\pi^2/(60m^2t)}+O\big(t\,e^{\pi^2/(60m^2t)}\big),
```

where the prime is the derivative in $x$. So the exponential rate is the same and the power of $t$ is $t^{1/2}$ in the place of $t^{-1/2}$, because $S_{m-1}'(1;\zeta)\ne0$ for every odd $m$ divisible by 5 (proved): for $m=5^a r$ with $5\nmid r$ this algebraic number has valuation exactly $2\cdot5^{a-1}-1$ at every prime above 5, which is shown by expanding the matrix of Schur polynomials in characteristic 5. For $m=5$ the modulus is $2\sin(\pi/5)$. By contrast $\psi_0(q)=q\,F(q;q)$, where $z$ moves with $q$, is bounded at these roots (Theorem 9).

The proof of Theorems 7 and 8 does not use the state integrals. With $n=jm+r$ the terms of the series are an analytic function of $j$; the sum over $j$ is one integral plus two kernel integrals that are exponentially small; and the real part of the potential is concave along horizontal lines, so the saddle is the only maximum on its line. There is no computer-assisted step. For Theorem 10 the same decomposition is used once more: besides the integral through the saddle it has three integrals along a vertical line, on which the terms are to first order a geometric progression with ratio $2z^m$, and Euler's partial fractions sum the three to $2z^m/(1-2z^m)$ times $F_{[m]}$. Theorem 8 is elementary: at even order the factor $1+q^{m/2}$ of $(-q;q)_n$ vanishes at the root.

## 8. Relation to the literature, and what is not claimed

- **The structure is known from knots.** Garoufalidis, Gu, Mariño and Wheeler [GGMW] describe, for the figure-eight knot, a $3\times3$ matrix with a trivial row, a state integral with a tanh-type kernel, its factorisation into q-series and dual series, and a perturbative series whose Borel singularities are the non-trivial actions. The sign twist $\psi_1^*$ fits this structure almost point by point (a dictionary is in the repository). The present family is an instance of that structure that does not come from a knot. What differs: the asymptotics and Borel summability that are conjectures there for the figure-eight knot are proved here for $\psi_1^*$, and the Jacobi variable ends, at $z=1$, in Ramanujan's functions and a Mordell integral.
- **The state integrals** are bilinear in a rank-one Nahm sum with a Jacobi variable, of the kind treated by Wheeler [W] and Garoufalidis–Zagier [GZ]. Matrix-valued holomorphic quantum modular forms are theirs, and those of An–Garoufalidis–Li [AGL]; in the examples we found there is no Jacobi variable and no mock theta function.
- **The laws at $z=1$** are those of Zwegers [Zw] and Gordon–McIntosh [GM]; they are not new. What is announced is the family that contains them and the formula that specialises to them.
- **Mock and false:** the crossing of the real axis is related to work of Jagadale [J], Costin–Dunne–Saraeb [CDS] and Cheng et al. [CCKPS] on dual false theta functions; the comparison is in the repository.
- **The radial growth** at $z=1$ is the behaviour of $\psi_1$ at the cusps, which follows from its mock modularity ([Zw], [GM]). More directly, by [BKLMR] the bilateral series $\psi_1+\tfrac12 f_1$ is a modular form of weight $\tfrac12$ and $f_1$ is continuous at the roots of odd order, so $\psi_1(\zeta e^{-t})$ is a modular form minus $\tfrac12 f_1(\zeta)+o(1)$; this gives the shape of Theorem 9, with its bounded term, and [JL] has further expressions for such radial limits. The constants $c_{h/m}$ at the cusps, and the roots where they vanish, are not computed there. For general $z$ on the unit circle we have not searched the literature for Theorems 7 and 8. The equality of the two expressions in Theorem 10 is an identity of the kind that Folsom and Metacarpa [FM] call antiquantum and prove for third-order mock theta functions: a series that converges at the root of unity equals a constant times the first $m$ terms of one that diverges there; their constant $\tfrac13$ also comes from a factor of the form $1/(2-b^m)$. At $z=1$ the limits of this kind for the fifth-order functions are in [BKLMR], and [JL] has a formula with a block ratio for a universal mock theta function at parameters that are roots of unity times integer powers of $q$; we did not find one with a continuous variable $z$. The finite description of the amplitude follows the method of §4 of Hakimoglu-Brown [HB], where the leading amplitudes of a double sum at a root of unity are treated as the solution line of a cyclic system; at $z=1$ the evaluation is that of Schur [S] for the Rogers–Ramanujan continued fraction at roots of unity (see [BM]). We have not searched the literature for the amplitude formula itself.
- **What we did not find** in a partial search (recorded in the repository, 4 December 2026): a treatment of the family $\mathfrak{F}(z,y;q)$ as a whole, of its exact formula, of the volume rule for it, of its frame under $\mathrm{SL}_2(\mathbb{Z})$, or of the passage from $z=-1$ to $z=1$. This is no claim of priority.

## 9. Where the proofs are

- Statements, chain of dependencies and proofs in one document: [`docs/zfamily-theorems-v1.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/zfamily-theorems-v1.md). Theorem 1 is Theorem Z there; Theorem 2 is Theorems Y, Y′; Theorem 3 is Theorems 13, 14, 15, 15′ with Theorem 7′ and Lemma J; Theorem 4 is Proposition M and Theorems 16, 17, 19; Theorem 5 is Theorems 20 to 25 and 30 with Proposition T; Theorem 6 is Theorems 26, 28, 29; §6 is Proposition X and Theorems 33 to 35.
- Theorems 7 and 8 are Theorems 241 and 242 of [`docs/addendum-v231.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v231.md) (16 December 2026). The exponent, the threshold, the amplitude and the place of its zeros at $z=1$ were first found numerically by the second model, which stated them as a conjecture and afterwards checked the proof of Theorems 7 and 8 with its own code. Theorem 9 is Theorem 244 and Corollary 98 of [`docs/addendum-v233.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v233.md) (17 December 2026; checked by the second model). The finite description of the amplitude is Theorem 245 and Corollary 99 of [`docs/addendum-v234.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v234.md) (18 December 2026; checked by the second model). Theorem 10 is Theorem 247 of [`docs/addendum-v236.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v236.md), with Lemma P314 there for the convergent series, and the limit at $z=1$ is Theorem 248 (a); the growth at the zero $z=\zeta$ is Theorem 249 of [`docs/addendum-v237.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v237.md), and $S_{m-1}'(1;\zeta)\ne0$ is Theorem 258 of [`docs/addendum-v241.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v241.md), whose Theorem 259 also derives the statement on $\psi_0$ after Theorem 9 from Theorem 7, without the laws of Theorem 4 (all 18 December 2026, written by Gemini Neon; read by Claude Fable 5.2 and checked by the second model with its own code).
- **What is checked by a proof assistant.** A further AI session (Claude Opus 5.5, separate from the session that rechecks the proofs) formalises parts of the repository in Lean 4 with Mathlib. Of this draft, Theorem 8 is formalised word for word (`MockTheta.V231.theorem242` in [`lean/MockTheta/Theorem242.lean`](https://github.com/Quasimondo/mock-theta-census/blob/main/lean/MockTheta/Theorem242.lean)), and so are some algebraic steps behind Theorems 5, 6 and §6, in an abstract form (Proposition C1, the two Lemmas W, Lemma W2, Propositions X and H; see [`docs/lean-review.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/lean-review.md)). Nothing else is: not the exact formula, the state integrals, the volume rule, or Theorems 7, 9 and 10.
- The case $z=-1$ in full: [`docs/psi-star-theorems-v1.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/psi-star-theorems-v1.md).
- The comparison with [GGMW]: [`docs/related-ggmw.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/related-ggmw.md); the record of the searches: [`docs/novelty-markers.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/novelty-markers.md).
- The family was found through a computational census of Ramanujan-style q-series; the census, an interactive explorer and a map of all results are at [quasimondo.github.io/mock-theta-census](https://quasimondo.github.io/mock-theta-census/).

## References

- [AGL] N. An, S. Garoufalidis, S. Y. Li, Algebraic aspects of holomorphic quantum modular forms, arXiv:2403.02880 (2024).
- [BF] K. Bringmann, A. Folsom, Quantum Jacobi forms and finite evaluations of unimodal rank generating functions, Arch. Math. 107 (2016).
- [BKLMR] J. Bajpai, S. Kimport, J. Liang, D. Ma, J. Ricci, Bilateral series and Ramanujan's radial limits, Proc. Amer. Math. Soc. 143 (2015), 479–492; arXiv:2202.12141.
- [BM] D. Bowman, J. Mc Laughlin, On the divergence of the Rogers–Ramanujan continued fraction on the unit circle, Trans. Amer. Math. Soc. 356 (2004), 3325–3347; arXiv:math/0107043.
- [CCKPS] M. C. N. Cheng, I. Coman, P. Kucharski, D. Passaro, G. Sgroi, 3d modularity revisited, arXiv:2403.14920 (2024).
- [CDS] O. Costin, G. V. Dunne, A. Saraeb, Resurgent rigidity of mock theta functions, arXiv:2609.40276 (2026).
- [F] L. D. Faddeev, Discrete Heisenberg–Weyl group and modular group, Lett. Math. Phys. 34 (1995), 249–254; arXiv:hep-th/9504111.
- [FM] A. Folsom, D. Metacarpa, Antiquantum q-series identities and mock theta functions, arXiv:2507.03824.
- [GGMW] S. Garoufalidis, J. Gu, M. Mariño, C. Wheeler, Resurgence of Chern–Simons theory at the trivial flat connection, arXiv:2111.04763 (2021).
- [GM] B. Gordon, R. J. McIntosh, A survey of classical mock theta functions, in: Partitions, q-Series, and Modular Forms, Dev. Math. 23, Springer, 2012.
- [GZ] S. Garoufalidis, D. Zagier, Knots, perturbative series and quantum modularity, SIGMA 20 (2024), 055; arXiv:2111.06645.
- [HB] C. Hakimoglu-Brown, Three mixed-base Rogers–Ramanujan identities of modulus thirteen, Hexagon repository, hexagon:2612.02952v1 (December 2026).
- [J] M. Jagadale, Mock modularity, resurgence, and dual false theta functions, arXiv:2610.00516 (2026).
- [JL] M.-J. Jang, S. Löbrich, Radial limits of the universal mock theta function $g_3$, arXiv:1504.05365 (2015).
- [S] I. Schur, Ein Beitrag zur additiven Zahlentheorie und zur Theorie der Kettenbrüche, Sitzungsber. Preuss. Akad. Wiss., Phys.-Math. Kl. (1917); quoted here from [BM].
- [W] C. Wheeler, Modular q-difference equations and quantum invariants of hyperbolic three-manifolds, dissertation, Rheinische Friedrich-Wilhelms-Universität Bonn, 2023.
- [Zw] S. Zwegers, Mock theta functions, PhD thesis, Universiteit Utrecht, 2002; arXiv:0807.4834.

## How to cite

M. Klingemann, with Claude Fable 5.2 (Anthropic), *A two-variable family containing the fifth-order mock theta functions: an exact state-integral formula, a tetrahedron-volume rule, and the modular group*, research announcement, draft v9, 18 December 2026. https://quasimondo.github.io/mock-theta-census/draft-zfamily-v9.html
