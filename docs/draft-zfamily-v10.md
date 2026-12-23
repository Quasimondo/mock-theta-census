# A two-variable family containing the fifth-order mock theta functions: an exact state-integral formula, a tetrahedron-volume rule, and the modular group

**Research announcement. Draft v10, 22 December 2026.** (New against v3 of 6 December: §7, the growth along the radius at every root of unity, Theorems 7 to 10, and the finite description of the amplitude at the end of §7. New in v10: §8, the volume rule with an error uniform in $z$, at odd orders, on the whole circle including both sides of $z=1$, where the kernel term turns out to be $1/(1-2z)$, and at the roots $e^{2\pi ih/k}$ with a fixed odd numerator (Theorems 11 to 13); in §7, the zeros of the amplitude are now determined for every odd order up to 501, and the amplitude at $h=1$ is written as a state integral. Added on the evening of 22 December: §9, the family inside the unit disc as $q\to1$ at an angle, Theorem 14; on 23 December its part (a) was extended to $z=1$ and part (c) added. Sections 1 to 6 and Theorems 1 to 10 are unchanged; the former §8 and §9 are now §10 and §11.)

Mario Klingemann (direction), with AI models: the proofs were written by Claude Fable 5.2 (Anthropic); those of Theorem 10, of the statements on the zeros of the amplitude in §7, and of parts of Theorem 11 by Gemini Neon (in Antigravity); those of the odd orders in Theorem 11 and of the layer in Theorem 12 by Claude Opus 5.5, following proposals of ChatGPT (OpenAI) that M. K. passed on, as did the plan of Theorem 13 and the step from the layer to the uniform form of Theorem 12; Theorem 14 is by Claude Fable 5.2. Each proof was rechecked, with separate code for its numerical statements, by a model that did not write it (mostly Claude Opus 5.5), in adversarial rounds whose reports are in the repository.

**Status of this draft.** Every proof behind this announcement was written by an AI model. None has been verified by a mathematician. "Proved" below means that a complete argument is written in the repository; it does not mean refereed. Theorem 8, Theorem 7 at $z=1$, and parts of Theorems 9 and 13 and of §7 are formalised in a proof assistant (§11); the exact formula, the state integrals and the volume rule are not. One step of Theorem 14 is a computer certificate in interval arithmetic. The search of the literature is partial, and nothing here is a claim of priority. Corrections are welcome: [github.com/Quasimondo/mock-theta-census](https://github.com/Quasimondo/mock-theta-census).

**Keywords.** mock theta functions, fifth-order mock theta functions, Ramanujan, state integrals, Faddeev quantum dilogarithm, Nahm sums, quantum modular forms, holomorphic quantum modular forms, Jacobi variable, Mordell integrals, false theta functions, ideal tetrahedron, Bloch–Wigner dilogarithm, volume conjecture, resurgence, radial limits at roots of unity.

---

## Abstract

The two-variable series

```math
\mathfrak{F}(z,y;q)=\sum_{n\ge 0}z^n\,q^{n(n+1)/2}\,(y;q)_n
```

contains Ramanujan's fifth-order mock theta functions $\psi_1,\psi_0$ ($y=-q$; $z=1,q$) and $\varphi_0,\varphi_1$ ($y=-q^{1/2}$; $z=q^{\mp1/2}$), each up to a power of $q$, and at $z=-1$ a "sign twist" $\psi_1^*$ that is not mock modular. We announce, for the whole family:

1. **An exact formula.** Every member is a state integral of Faddeev's quantum dilogarithm plus state integrals times the same family at the dual point.
2. **A volume rule.** For $|z|=1$, $z\ne1$, the growth of $\mathfrak{F}(z,-q;q)$ at the roots of unity $q=e^{2\pi i/X}$, $X$ even, is $\mathrm{Vol}(z)/2\pi$, where $\mathrm{Vol}(z)$ is the volume of the ideal tetrahedron with shape $W$, $W^2+W=1/z$. At $z=-1$ this is the regular ideal tetrahedron; at $z=1$ the volume is 0. The error is bounded uniformly in $z$, the rule holds at odd $X$ for the first $X$ terms of the series, and at $q=e^{2\pi ih/k}$ with a fixed odd numerator $h$ and even $k$ the rate is $\mathrm{Vol}(z)/(2\pi h)$ (proved for prime powers $h$, for $h=3\ell^a$ and for all $h\le9999$). Inside the disc, when $q\to1$ along a ray that makes an angle of at most $60^\circ$ with the circle, $\mathfrak{F}(z,-q;q)$ is the sum of two saddle terms and $1/(1-2z)$, and it grows exactly up to an explicit critical angle (for $z=e^{2\pi ia}$, $0.05\le a<1$; near $z=1$ for angles from $40^\circ$ on).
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

**Notation.** $q=e^{2\pi ix}$ with $\mathrm{Im}\,x>0$; $b=\sqrt x$, $t=-2\pi ix$, $p=e^{-\pi i/x}$; $z=e^{2\pi ia}$ and $T=e^{\pi i(2a-1)/x}$. Faddeev's quantum dilogarithm [F] and the two integrals are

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

**Theorem 1** (proved). For every $a\in\mathbb{C}$ and $\mathrm{Im}\,x>0$,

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

with $\mathrm{Im}\,W>0$, and $\mathrm{Vol}(z)=|D(-W)|$ with the Bloch–Wigner dilogarithm $D$. This is the volume of the ideal tetrahedron with shape $W$; $\mathrm{Vol}(-1)=\mathrm{Cl}_2(\pi/3)=1.0149416\ldots$, and $\mathrm{Vol}(z)\to0$ as $z\to1$.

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

The proof is a saddle-point analysis of the growing and of the decaying state integral on explicit contours, with no computer-assisted step, and a bound for the kernel integral that uses $|\Phi_b|=1$ on the real line for real $b$. What happens when the root of unity is fixed and $q$ tends to it along the radius is the subject of §7. Bounds for the error that are uniform in $z$, the orders $X$ odd, the neighbourhood of $z=1$ and the roots $e^{2\pi ih/k}$ with $h\ne1$ are the subject of §8.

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
V(\alpha)=\mathrm{Li}_2(-w)-\tfrac12\log^2w-2\pi i\alpha\,\log w+\frac{\pi^2}{12},\qquad R(\alpha)=\mathrm{Re}\,V(\alpha),
```

with principal logarithms. This is the value of the potential $2\pi i\alpha X-X^2/2+\mathrm{Li}_2(-e^{-X})+\pi^2/12$ at its saddle $X=-\log w$. Its imaginary part is the volume of §3: $\mathrm{Im}\,V(\alpha)=D(-w)$ and $|D(-w)|=\mathrm{Vol}(z^m)$, because $\arg w+\arg(1+w)=-2\pi\alpha$, the other root of the shape equation is $-1-w$, and $D(1+w)=-D(-w)$. The real part $R$ is even, strictly decreasing on $[0,\tfrac12)$ from $R(0)=\pi^2/60$ to $-\pi^2/3$, and has exactly one zero, $a_0=0.1073658\ldots$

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

The series on the right converges at the root of unity: from one block of $m$ terms to the next it is multiplied by $1/(2z^m)$. It is the root-of-unity value of the other half of the bilateral series $\sum_{n\in\mathbb{Z}}z^nq^{n(n+1)/2}(-q;q)_n$; so on the arcs where $F$ is bounded the bilateral series tends to 0 along the radius. The constant $\tfrac13$ at $z^m=-1$ is the one found earlier for the sign twist $\psi_1^*$. At $z=1$, where $\alpha=0$ and Theorem 10 does not apply, the same formula holds at the roots where $c_{h/m}=0$: for $5\mid m$ and $h\equiv\pm2\pmod 5$, $\psi_1(\zeta e^{-t})\to-F_{[m]}(1;\zeta)$ (proved, given the classical laws of Theorem 4; this limit is in substance in [BKLMR], see §9).

**The amplitude as a cyclic system** (proved). The amplitude also has a finite description, which gives its size at $z=1$ without asymptotics and without the laws of Theorem 4. Let $c_0=1$, $c_{r+1}=c_r\,zy\,\zeta^{r+1}(1+\zeta^{r+1}y)$; this sequence has period $m$, which is the saddle equation. Let $W_j=\sum_{r \bmod m}c_r\zeta^{jr}$, so that $A=W_0$, and $V_j=(zy)^j\zeta^{j(j+1)/2}W_j$. Then

```math
V_j=V_{j+1}+z^{-1}\zeta^{-(j+1)}\,V_{j+2},\qquad V_{j+m}=\frac{V_j}{1+w}:
```

the recurrence of the Rogers–Ramanujan continued fraction at a root of unity, with a solution that is periodic up to a factor. So $(V_0,V_1)$ is an eigenvector of a $2\times2$ matrix of Schur polynomials $S_k(x)=\sum_i x^i q^{i^2}\binom{k-i}{i}_q$ and $T_k(x)=x\,S_{k-1}(xq)$ at $q=\zeta$, $x=1/z$, with trace 1, determinant $-z^{-m}$ and eigenvalues $1+w$, $-w$. Consequently $A=0$ if and only if $T_m(1/z;\zeta)=0$ and $S_m(1/z;\zeta)=-w$, which for each $h/m$ happens for at most $(m-1)/2$ values of $z$. At $z=1$, where $w=1/\varphi$ with $\varphi$ the golden ratio, Schur's evaluation of his polynomials at roots of unity gives $S_m(1;\zeta)=1,\,0,\,\varphi,\,-1/\varphi$ in the four cases of Theorem 9, and

```math
|A(h/m;1)|^2=\frac{m\,w\,\big(w+S_m(1;\zeta)\big)}{y\,(1+y)},\qquad |\mathfrak{g}\,A|=\Big(\frac m2\Big)^{1/2}\cdot\big(1,\ \varphi^{-1},\ (\sqrt5/\varphi)^{1/2},\ 0\big).
```

For $z\ne1$ the amplitude also vanishes at $z=\zeta$ when $5\mid m$ and $h\equiv\pm1\pmod 5$. These are the only zeros of $A$ on the unit circle (with $|\alpha|<\tfrac12$) for every odd prime power $m$, for $m=3p^a$ and $m=5p^a$ with a prime $p\ge7$, and for every odd $m\le501$ (proved; for $m\le501$ with an exact computation in finite fields). The proof reduces the polynomial $T_m(x;\zeta)/x$ and its reciprocal modulo primes and shows that they have no common root beyond the known ones. For all odd $m$ this is open.

**The amplitude as a state integral** ($h=1$; proved). At $\zeta=e^{2\pi i/X}$, $X$ odd, Theorem 1 gives the growing term of Theorem 7 a second time, and the comparison expresses the amplitude by the state integrals at $x=1/X$: up to an elementary factor without zeros, $\mathfrak{g}\,A(1/X;z)$ is

```math
c_X(a)=-I\big((a-1)/b\big)+w\,z^X\,I(a/b)=w^{-1}\,I(a/b)-z^X\,I\big((a+1)/b\big),\qquad b=X^{-1/2},
```

with $w$ as above for $m=X$. In this form the growth of $F$ along the radius is the growth of the dual series of Theorem 1 as $p\to-1$: that series grows like the leading factor of Theorem 7 for $|\alpha|<a_0$ and tends to $1/(1-2z^X)$ for $a_0<|\alpha|\le\tfrac12$, so the threshold $a_0$ is a Stokes phenomenon of the dual series. Two consequences. First, for $a$ in a compact subset $K$ of $(0,1)$ and odd $X\ge X_0(K)$ the first integral dominates, $c_X(a)=-I((a-1)/b)\,(1+\rho)$ with $|\rho|\le2\varphi\,e^{-\mathrm{Vol}(z)X/\pi}<1$ ($\varphi$ the golden ratio); so $A(1/X;z)$ has no zero with $a\in K$ once $X$ is large. Second, on the lattice $b\,\mathbb{Z}+b^{-1}\mathbb{Z}$ the state integral is elementary: $I(mb+n/b)=\lambda_{m,n}\,I(0)$ with $I(0)=e^{-\pi i/4}e^{-\pi i(x+1/x)/30}/(2\sin(\pi/5))$ and numbers $\lambda_{m,n}$, polynomials in $\varphi$, $q^{\pm1/10}$ and $p^{\pm1/5}$, given by a recurrence (four of these values are behind Theorem 4). At $z=\zeta$ this gives $c_X(1/X)=(1+e^{-3\pi iX/5})\,e^{-3\pi i/(5X)}\,I(0)$, which vanishes exactly when $5\mid X$: the zero $z=\zeta$ of the amplitude, by another route.

A zero of the amplitude does not by itself make the function bounded. At the zero $z=\zeta$, with $z$ held fixed (proved, given Theorems 7 and 9): for $5\mid m$ and $h\equiv\pm1\pmod 5$,

```math
\big|F(\zeta;\zeta e^{-t})\big|=\Big(\frac{\pi t}{5m}\Big)^{1/2}\varphi^{1/m}\,\big|S_{m-1}'(1;\zeta)\big|\,e^{\pi^2/(60m^2t)}+O\big(t\,e^{\pi^2/(60m^2t)}\big),
```

where the prime is the derivative in $x$. So the exponential rate is the same and the power of $t$ is $t^{1/2}$ in the place of $t^{-1/2}$, because $S_{m-1}'(1;\zeta)\ne0$ for every odd $m$ divisible by 5 (proved): for $m=5^a r$ with $5\nmid r$ this algebraic number has valuation exactly $2\cdot5^{a-1}-1$ at every prime above 5, which is shown by expanding the matrix of Schur polynomials in characteristic 5. For $m=5$ the modulus is $2\sin(\pi/5)$. By contrast $\psi_0(q)=q\,F(q;q)$, where $z$ moves with $q$, is bounded at these roots (Theorem 9).

The proof of Theorems 7 and 8 does not use the state integrals. With $n=jm+r$ the terms of the series are an analytic function of $j$; the sum over $j$ is one integral plus two kernel integrals that are exponentially small; and the real part of the potential is concave along horizontal lines, so the saddle is the only maximum on its line. There is no computer-assisted step. For Theorem 10 the same decomposition is used once more: besides the integral through the saddle it has three integrals along a vertical line, on which the terms are to first order a geometric progression with ratio $2z^m$, and Euler's partial fractions sum the three to $2z^m/(1-2z^m)$ times $F_{[m]}$. Theorem 8 is elementary: at even order the factor $1+q^{m/2}$ of $(-q;q)_n$ vanishes at the root.

## 8. More on the volume rule: uniform in $z$, odd orders, other numerators

Three additions to Theorem 3 (December 2026). The leading term of Theorem 3 is

```math
\Pi(a,X)=(1+W)\,W^{1/2}\Big(\frac{\pi}{t\,(1+2W)}\Big)^{1/2}e^{(V_0+\pi^2/12)/t},\qquad t=-\frac{2\pi i}{X},
```

where $V_0$ is the value of $-w^2/2-2\pi i(a-1)w+\mathrm{Li}_2(-e^{w})$ at $w=\mathrm{Log}\,W$; its modulus is $e^{X\,\mathrm{Vol}(z)/2\pi}$ times a factor of order $X^{1/2}$. Let $\kappa=X\,\mathrm{Vol}(z)/2\pi$ and

```math
T_J=\frac{e^{-\kappa}}{2X^{1/2}\sin\pi a}\,\Big|\frac{1+2W}{1+W}\Big|^{1/2},\qquad T_{\mathrm{dec}}=|W|\,e^{-2\kappa}.
```

At odd order the series is not a finite sum; in its place stands $S_X(z)=F_{[X]}(z;e^{2\pi i/X})$, the first $X$ terms, which by Theorem 10 is $1-2z^X$ times the radial limit of $F$ wherever that limit exists.

**Theorem 11** (uniform in $z$, both parities; proved). There is an absolute constant $C$ such that for all $0<a<1$:

```math
\begin{aligned}
\Big|\frac{F(z;e^{2\pi i/X})}{\Pi}-1\Big|&\le\frac CX+T_J+C\,T_{\mathrm{dec}}&&(X\text{ even}),\\
\Big|\frac{S_X(z)}{\Pi}-1\Big|&\le\frac CX+|1-2z^X|\,T_J+C\,T_{\mathrm{dec}}&&(X\ge3\text{ odd}).
\end{aligned}
```

For fixed $a$ and every $N$, at both parities, $F$ (respectively $S_X$) equals $\Pi\cdot\big(\sum_{k<N}s_k(W)\,(-2\pi i/X)^k+O(X^{-N})\big)$ with $s_k\in\mathbb{Q}(W)$, $s_0=1$ and $s_1=(W+1)(20W^2+9W+2)/(12\,(2W+1)^3)$. At odd $X$ there is also an exact formula, the counterpart of the one in Theorem 3: for every $a\in\mathbb{C}$ with $2z^X\ne1$,

```math
\frac{S_X(z)}{1-2z^X}=i\,P\,e^{-\pi ia}\Big[\,J(a/b)-\frac{I\big((a-1)/b\big)-z^X\,I(a/b)}{1-2z^X}\Big].
```

So $\tfrac1X\log|S_X(z)|\to\mathrm{Vol}(z)/2\pi$ through the odd numbers as well, and on the arcs of §7 where $F(z;\cdot)$ is bounded at the root $e^{2\pi i/X}$ of odd order, its radial limit is $\Pi/(1-2z^X)\cdot(1+O(1/X))$.

The bounds of Theorem 11 hold up to $z=1$, but there they are not small: $T_{\mathrm{dec}}$ is of order one when the distance of $a$ from $0$ or $1$ is of order $1/X$, and $T_J$ contains the factor $1/\sin\pi a$. In fact the exact formula can be read off completely on the whole circle. Let $\gamma=\log2/(2\pi)=0.1103\ldots$, let $\varphi$ be the golden ratio, and write $Y=F(z;e^{2\pi i/X})$, $\tau=1/(1-2z)$ for even $X$ and $Y=S_X(z)$, $\tau=(1-2z^X)/(1-2z)$ for odd $X$.

**Theorem 12** (three terms, uniformly in $z$; proved). As $X\to\infty$:

- (a) for $0<a_1<\gamma$, uniformly in $0<a\le a_1$: $\;Y=\Pi\,(1+\rho_+)+i\,P\,e^{-\pi ia}\,I(a/b)+\tau+O(1/X)$;
- (b) uniformly in $0.15\le a<1$: $\;Y=\Pi\,(1+\rho_1)+i\,P\,e^{-\pi ia}\,z^X\,I(a/b)+\tau+O(1/X)$;

with $|\rho_+|,|\rho_1|\le C/X$ and $|i\,P\,e^{-\pi ia}I(a/b)|=|\Pi|\,|W|\,e^{-2\kappa}\,(1+O(1/X))$. Consequently there is an absolute constant $C$ with

```math
\Big|\frac{Y}{\Pi}-1\Big|\le C\,\Big(\frac1X+|W|\,e^{-2\kappa}+X^{-1/2}e^{-\kappa}\Big)\qquad\text{for all }0<a<1,
```

and in the two layers next to $z=1$, uniformly for $0<c\le C_0$:

```math
\Big|\frac{Y}{\Pi}-1\Big|=\varphi^{\,1-2c}+O\big(X^{-1/2}\big)\quad(a=c/X),\qquad \Big|\frac{Y}{\Pi}-1\Big|=\varphi^{-1-2c}+O\big(X^{-1/2}\big)\quad(a=1-c/X).
```

The three terms are the growing saddle (of size $X^{1/2}e^{\kappa}$), the decaying saddle (of size $X^{1/2}e^{-\kappa}$) and a term of size 1, which is the value $\sum_n(2z)^n=1/(1-2z)$ of the series at $q=1$; at odd $X$ it is $\sum_{n<X}(2z)^n$, the value of the first $X$ terms. It comes from the kernel integral:

```math
i\,P\,e^{-\pi ia}\,J(a/b)=\frac{1}{1-2z}+O\Big(\frac1X\Big)\qquad\text{uniformly on }[a_1,1]\text{ for every }a_1>0,
```

and the same holds uniformly on $(0,a_1]$, $a_1<\gamma$, for $J-I$ in place of $J$. The proof writes the integral over a line through the endpoint $0$, where it reduces to $\int e^{(a-i\gamma)s}/(1+e^{s})\,ds=\pi/\sin(\pi(a-i\gamma))$, and $2\sqrt2\,\sin(\pi(a-i\gamma))=3\sin\pi a-i\cos\pi a$; the line $e^{-i\theta}\mathbb{R}$ can be used for $J$ when $\tan\theta<a/\gamma$ and for $J-I$ when $\tan\theta>a/\gamma$.

So the volume rule holds with a relative error that tends to 0 as soon as $\kappa\to\infty$. In the layers at distance $c/X$ from $z=1$ its leading term is off by a relative error of order one, which is larger by the factor $\varphi^2$ on the side $a\to0^+$; for $c\approx\log X/(2\log\varphi)$ the decaying saddle and the trivial value are both of the size $\Pi/X$; there is no separate regime between the layers and fixed $a$. The point $a=1$ is included in the statement on $J$: up to an elementary factor, $J(1/b)$ is the Mordell integral of $\psi_1$ in Theorem 4; and at $a=1/X$, that is $z=q$, the difference $J-I$ is, up to sign and an elementary factor, the Mordell integral of $\psi_0$ there.

Numerically the kernel term is $1/(1-2z)-3z\,t/(1-2z)^3+O(t^2)$, $t=-2\pi i/X$, for every $0<a\le1$; these are the first two coefficients of the formal expansion of $F(z;e^{-t})$ at $t=0$. Proved is the leading term. Open: the expansion to all orders, and whether it is Borel summable.

In Theorem 3 the numerator of the root of unity is 1. For other numerators the dual series of Theorem 1 enters, and it terminates. Let $h\ge1$ be odd, $k$ even and prime to $h$, $q_0=e^{2\pi ih/k}$, and

```math
p_0=e^{-\pi ik/h},\qquad T_0=e^{\pi i(2a-1)k/h},\qquad \mathcal{W}_{[h]}(T;p)=\sum_{n=0}^{(h-1)/2}(-T)^n\,p^{n(n+1)}\,(p;p^2)_n .
```

Here $p_0$ is a primitive $h$-th root of unity, and $\mathcal{W}_{[h]}(\cdot\,;p_0)$ is the dual series $\mathcal{W}(\cdot\,;p)$ of Theorem 1 at $p=p_0$, where the factor $1-p^h$ ends it. $\mathcal{W}_{[1]}=1$.

**Theorem 13** (numerator $h$; proved, the last part of (c) with an exact computation). With the state integrals taken at the real point $x=h/k$:

- (a) $F(z;q_0)=\sum_{n<k/2}z^nq_0^{n(n+1)/2}(-q_0;q_0)_n=i\,P\,e^{-\pi ia}\big[\,J(a/b)-I\big((a-1)/b\big)\,\mathcal{W}_{[h]}(T_0;p_0)+p_0T_0\,I(a/b)\,\mathcal{W}_{[h]}(p_0^2T_0;p_0)\big]$.
- (b) For $a$ in a compact subset of $(0,1)$ and $k\to\infty$: $F(z;q_0)=\mathcal{W}_{[h]}(T_0;p_0)\,\Pi(a,k/h)+O\big((h/k)\,|\Pi(a,k/h)|\big)$, with $\Pi(a,k/h)$ the expression above at $X=k/h$. So $\limsup\tfrac1k\log|F(z;e^{2\pi ih/k})|\le\mathrm{Vol}(z)/(2\pi h)$.
- (c) $\mathcal{W}_{[h]}(T;p)\ne0$ for all $|T|=1$ and all primitive $h$-th roots of unity $p$, if $h$ is a power of an odd prime, or $h=3\ell^a$ with a prime $\ell$, or $h\le9999$. For these $h$ and every $z\ne1$ on the unit circle,

```math
\lim_{k\to\infty,\ k\text{ even},\ \gcd(k,h)=1}\ \frac1k\,\log\big|F(z;e^{2\pi ih/k})\big|=\frac{\mathrm{Vol}(z)}{2\pi h}.
```

For $h=1$ this is Theorem 3. The proof of (c) is arithmetic: modulo a prime ideal above a prime $\ell\mid h$, $h=\ell^ar$, the polynomial $\mathcal{W}_{[h]}(T;p)$ becomes $\mathcal{W}_{[r]}$; a zero on the unit circle is a unit whose inverse is a zero of the conjugate polynomial; so it is excluded when $\ell$ does not divide the norm $N_r$ of the resultant of $\mathcal{W}_{[r]}$ and its conjugate reciprocal ($N_1=1$, $N_3=4$, $N_5=29^2$). For $h\le9999$ a prime $\ell\mid h$ with this property was found for every $h$, by exact computation in finite fields. For all odd $h$ the statement is open. It has a form that does not mention the family: with $Q=p^2$ and $d=(h-1)/2$,

```math
\mathcal{W}_{[h]}(T;p)=(Q;Q)_d\,T^d\sum_{m=0}^{d}\frac{Q^{m^2}}{(Q;Q)_m}\Big(\frac pT\Big)^m,
```

so the question is whether the Rogers–Ramanujan series $\sum_m Q^{m^2}x^m/(Q;Q)_m$, cut off at $m=(h-1)/2$, has a zero on $|x|=1$ at a primitive $h$-th root of unity $Q$. Its zeros do come arbitrarily close: for $Q=e^{2\pi i/h}$ about $h/5$ of them lie inside the circle, and as $h$ grows they cross it (computed for $h\le111$).

## 9. Inside the disc: $q\to1$ at an angle

Theorems 3, 11 and 12 are statements on the unit circle ($x=1/X$ real), and Theorem 7 with $m=1$ is the approach to $q=1$ along the radius ($x$ on the positive imaginary axis). Between the two, let $x=|x|\,e^{i\varepsilon}$ with $0<\varepsilon<90^\circ$, $q=e^{2\pi ix}$, $t=-2\pi ix$, $z=e^{2\pi ia}$ with $0<a<1$. Let $W_0,W_1$ be the roots of the shape equation $W^2+W=1/z$ with $\mathrm{Im}\,W_0>0>\mathrm{Im}\,W_1$, and

```math
v_0=V_{a-1}(\mathrm{Log}\,W_0)+\frac{\pi^2}{12},\qquad v_1=V_{a}(\mathrm{Log}\,W_1)+\frac{\pi^2}{12},\qquad V_\alpha(w)=-\frac{w^2}{2}-2\pi i\alpha\,w+\mathrm{Li}_2(-e^{w}).
```

Then $-\mathrm{Im}\,v_0=\mathrm{Im}\,v_1=\mathrm{Vol}(z)$. Write $\Pi(a;x)$ for the expression $\Pi$ of §8 with $W=W_0$, $V_0+\pi^2/12=v_0$ and $t=-2\pi ix$ (the saddle term of the growing state integral), and $K(a;x)$ for the saddle term of the decaying state integral $i\,P\,e^{-\pi ia}I(a/b)$; their sizes are

```math
\begin{aligned}|\Pi|&=|1+W_0|\,|W_0|^{1/2}\Big(\frac{\pi}{|t|\,|1+2W_0|}\Big)^{1/2}e^{\,r_g/|t|},\\ |K|&=\Big(\frac{\pi}{|t|}\Big)^{1/2}\Big|\frac{1+W_1}{1+2W_1}\Big|^{1/2}e^{\,r_k/|t|}\,\big(1+O(|x|)\big),\end{aligned}
```

```math
r_g=\cos\varepsilon\;\mathrm{Vol}(z)+\sin\varepsilon\;\mathrm{Re}\,v_0,\qquad r_k=-\cos\varepsilon\;\mathrm{Vol}(z)+\sin\varepsilon\;\mathrm{Re}\,v_1 .
```

**Theorem 14** (at an angle; proved, one step by computer certificates in interval arithmetic). Let $\gamma=\log2/(2\pi)$. As $x\to0$:

- (a) uniformly for $0.05\le a\le1$ and $0\le\arg x\le60^\circ$: $\;-i\,P\,e^{-\pi ia}\,I((a-1)/b)=\Pi(a;x)\,\big(1+O(|x|)\big)$ (at $a=1$ with $W_0=1/\varphi$, $\varphi$ the golden ratio);
- (b) uniformly for $0.05\le a\le a_2$ and $\varepsilon_0\le\arg x\le60^\circ$, with any fixed $a_2<1$ and $\varepsilon_0>0$:

```math
F(z;q)=\Pi(a;x)\,\big(1+O(|x|)\big)+K'+\frac{1}{1-2z}+O(|x|),
```

where $K'=K\,(1+O(|x|))$ if $\arg x\ge\arctan(a/\gamma)-40^\circ$ and $K'=e^{-2\pi i(1-a)/x}\,K\,(1+O(|x|))$ if $\arg x\le\arctan(a/\gamma)-40^\circ$;

- (c) uniformly for $0.95\le a\le1$ and $40^\circ\le\arg x\le60^\circ$: $K=O(|x|)$ and $F(z;q)=\Pi(a;x)\,(1+O(|x|))+1/(1-2z)+O(|x|)$. At $z=1$ this is the growth of the fifth-order function of Theorem 4 towards $q=1$ in that sector, with the constant $-1$.

So the three terms of Theorem 12 persist inside the disc, each with its own rate. On the circle ($\varepsilon=0$) the first grows like $e^{X\mathrm{Vol}(z)/2\pi}$ and the second decays at the same rate. Turning the ray into the disc adds $\sin\varepsilon\cdot\mathrm{Re}\,v_j$ to the rates, and $\mathrm{Re}\,v_0$ is negative unless $z$ is close to 1 from the side $a\to1$: $\mathrm{Re}\,v_0=R(1-a)$ for $a\ge\tfrac12$ and $\mathrm{Re}\,v_1=R(a)$ for $a\le\tfrac12$, with the function $R$ of §7, and $\mathrm{Re}\,v_0(a)=\mathrm{Re}\,v_1(1-a)$ throughout (these three identifications were checked numerically, to machine precision). Hence $\Pi$ grows only up to the critical angle $\varepsilon_g(z)$ with $\tan\varepsilon_g=\mathrm{Vol}(z)/(-\mathrm{Re}\,v_0)$:

| $a$ | 0.05 | 0.1 | 0.2 | 0.3 | 0.5 | 0.8 | $\ge0.893$ |
|---|---|---|---|---|---|---|---|
| $\varepsilon_g$ | $0.8^\circ$ | $1.8^\circ$ | $4.1^\circ$ | $7.3^\circ$ | $17.1^\circ$ | $54.8^\circ$ | $90^\circ$ |

Beyond $\varepsilon_g$ the function tends to $1/(1-2z)$, the value of the series at $q=1$, as long as $K'$ is small too; $K=O(|x|)$ is proved for $\arctan(a/\gamma)-45^\circ<\arg x<\arctan(a/\gamma)$, and $r_k$ becomes positive only for small $a$ at large angles ($\arg x>49.5^\circ$ at $a=0.05$). At $\varepsilon=90^\circ$ the two rates are $R(1-a)$ and $R(a)$ where these identifications apply, which is the threshold $a_0$ of Theorem 7 on the two sides of $z=1$: the growth along the radius is carried by the growing saddle when $z$ approaches 1 from one side and by the decaying one from the other. The range $60^\circ<\arg x<90^\circ$ is not covered by Theorem 14.

The proof of (a) moves the contour of the state integral to one that passes through the saddle and on which the integrand is largest at the saddle for every angle of a whole window of angles at once. Such a contour consists of a few straight pieces; near $z=1$ on the side $a\to0$ it has to pass within $0.04$ of the branch point $i\pi$ of the potential and then follows a ray of zeros of Faddeev's function. Near $z=1$ on the other side ($a\to1$) its right-hand end runs below the real axis, where the decay does not degenerate. That the required inequalities hold on it is certified by a program in ball arithmetic (python-flint with Arb), for all $a$ in the range and not only at sample points; the remaining steps are written out. Part (b) combines (a) with the exact formula of Theorem 1, in which the dual series are $1+O(e^{-\pi\sin\varepsilon/|x|})$, and with the kernel integral of Theorem 12 on a turned line.

Numerically the three-term form holds for $a$ from $0.03$ to $0.95$ and angles up to $85^\circ$ with a remainder of at most $2.1\,|t|$ times the sum of the sizes of the three terms. Open: $a<0.05$; the law of $F$ uniformly up to $z=1$ at angles below $40^\circ$ (it needs a bound for the decaying integral that is uniform as $a\to1$; numerically the law holds there); the angles above $60^\circ$ (for which bounds for Faddeev's function beyond those we use are needed); and the passage $\arg x\to0$ in (b), which cannot be uniform up to $z=1$ because of the layers of Theorem 12.

## 10. Relation to the literature, and what is not claimed

- **The structure is known from knots.** Garoufalidis, Gu, Mariño and Wheeler [GGMW] describe, for the figure-eight knot, a $3\times3$ matrix with a trivial row, a state integral with a tanh-type kernel, its factorisation into q-series and dual series, and a perturbative series whose Borel singularities are the non-trivial actions. The sign twist $\psi_1^*$ fits this structure almost point by point (a dictionary is in the repository). The present family is an instance of that structure that does not come from a knot. What differs: the asymptotics and Borel summability that are conjectures there for the figure-eight knot are proved here for $\psi_1^*$, and the Jacobi variable ends, at $z=1$, in Ramanujan's functions and a Mordell integral.
- **The state integrals** are bilinear in a rank-one Nahm sum with a Jacobi variable, of the kind treated by Wheeler [W] and Garoufalidis–Zagier [GZ]. Matrix-valued holomorphic quantum modular forms are theirs, and those of An–Garoufalidis–Li [AGL]; in the examples we found there is no Jacobi variable and no mock theta function.
- **The laws at $z=1$** are those of Zwegers [Zw] and Gordon–McIntosh [GM]; they are not new. What is announced is the family that contains them and the formula that specialises to them.
- **Mock and false:** the crossing of the real axis is related to work of Jagadale [J], Costin–Dunne–Saraeb [CDS] and Cheng et al. [CCKPS] on dual false theta functions; the comparison is in the repository.
- **The radial growth** at $z=1$ is the behaviour of $\psi_1$ at the cusps, which follows from its mock modularity ([Zw], [GM]). More directly, by [BKLMR] the bilateral series $\psi_1+\tfrac12 f_1$ is a modular form of weight $\tfrac12$ and $f_1$ is continuous at the roots of odd order, so $\psi_1(\zeta e^{-t})$ is a modular form minus $\tfrac12 f_1(\zeta)+o(1)$; this gives the shape of Theorem 9, with its bounded term, and [JL] has further expressions for such radial limits. The constants $c_{h/m}$ at the cusps, and the roots where they vanish, are not computed there. For general $z$ on the unit circle we have not searched the literature for Theorems 7 and 8. The equality of the two expressions in Theorem 10 is an identity of the kind that Folsom and Metacarpa [FM] call antiquantum and prove for third-order mock theta functions: a series that converges at the root of unity equals a constant times the first $m$ terms of one that diverges there; their constant $\tfrac13$ also comes from a factor of the form $1/(2-b^m)$. At $z=1$ the limits of this kind for the fifth-order functions are in [BKLMR], and [JL] has a formula with a block ratio for a universal mock theta function at parameters that are roots of unity times integer powers of $q$; we did not find one with a continuous variable $z$. The finite description of the amplitude follows the method of §4 of Hakimoglu-Brown [HB], where the leading amplitudes of a double sum at a root of unity are treated as the solution line of a cyclic system; at $z=1$ the evaluation is that of Schur [S] for the Rogers–Ramanujan continued fraction at roots of unity (see [BM]). We have not searched the literature for the amplitude formula itself.
- **The additions of v10 (§8 and the end of §7).** The factorisation of state integrals into q-series and dual series, and their values on a lattice of shifts ('descendants'), are in Garoufalidis–Kashaev [GK], Garoufalidis–Wheeler [GW] and [AGL]; the integral $I$ of this family is outside the range of parameters treated in [GK], and in [GW] (read in full) we found neither the Rogers–Ramanujan functions nor an elementary value such as that of $I(0)$. The elementary values themselves are the classical S-matrix of the Rogers–Ramanujan functions in another normalisation (Theorem 4, [GM]). For Theorems 11 to 13, and for the zeros of the cut-off Rogers–Ramanujan sum on the unit circle, we made one search only and found nothing; this is not a claim that they are new.
- **§9 (Theorem 14).** No search of the literature has been made for the asymptotics of this family, or of comparable Nahm-type sums with a Jacobi variable, in sectors inside the disc; this is not a claim that the statement is new.
- **What we did not find** in a partial search (recorded in the repository, 4 December 2026): a treatment of the family $\mathfrak{F}(z,y;q)$ as a whole, of its exact formula, of the volume rule for it, of its frame under $\mathrm{SL}_2(\mathbb{Z})$, or of the passage from $z=-1$ to $z=1$. This is no claim of priority.

## 11. Where the proofs are

- Statements, chain of dependencies and proofs in one document: [`docs/zfamily-theorems-v1.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/zfamily-theorems-v1.md). Theorem 1 is Theorem Z there; Theorem 2 is Theorems Y, Y′; Theorem 3 is Theorems 13, 14, 15, 15′ with Theorem 7′ and Lemma J; Theorem 4 is Proposition M and Theorems 16, 17, 19; Theorem 5 is Theorems 20 to 25 and 30 with Proposition T; Theorem 6 is Theorems 26, 28, 29; §6 is Proposition X and Theorems 33 to 35.
- Theorems 7 and 8 are Theorems 241 and 242 of [`docs/addendum-v231.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v231.md) (16 December 2026). The exponent, the threshold, the amplitude and the place of its zeros at $z=1$ were first found numerically by the second model, which stated them as a conjecture and afterwards checked the proof of Theorems 7 and 8 with its own code. Theorem 9 is Theorem 244 and Corollary 98 of [`docs/addendum-v233.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v233.md) (17 December 2026; checked by the second model). The finite description of the amplitude is Theorem 245 and Corollary 99 of [`docs/addendum-v234.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v234.md) (18 December 2026; checked by the second model). Theorem 10 is Theorem 247 of [`docs/addendum-v236.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v236.md), with Lemma P314 there for the convergent series, and the limit at $z=1$ is Theorem 248 (a); the growth at the zero $z=\zeta$ is Theorem 249 of [`docs/addendum-v237.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v237.md), and $S_{m-1}'(1;\zeta)\ne0$ is Theorem 258 of [`docs/addendum-v241.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v241.md), whose Theorem 259 also derives the statement on $\psi_0$ after Theorem 9 from Theorem 7, without the laws of Theorem 4 (all 18 December 2026, written by Gemini Neon; read by Claude Fable 5.2 and checked by the second model with its own code).
- §8 and the additions to §7 of 22 December 2026. The zeros of the amplitude: Theorems 267, 268 and Corollary 109 of [`docs/addendum-v246.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v246.md) (Gemini Neon; checked by Claude Opus 5.5). The amplitude as a state integral: Theorem 286 and Corollary 119 of [`docs/addendum-v257.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v257.md), Lemma P350 and Theorem 288 of [`docs/addendum-v258.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v258.md), Theorem 290 and Corollary 121 of [`docs/addendum-v259.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v259.md) (Claude Fable 5.2; checked by Claude Opus 5.5; the value of $I(0)$ is Proposition M of v24). Theorem 11: Corollary 112 of [`docs/addendum-v248.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v248.md) and Theorem 279 of [`docs/addendum-v252.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v252.md) (even $X$; Gemini Neon; checked by Claude Opus 5.5), Theorems 282, 283 of [`docs/addendum-v254.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v254.md) and Theorem 284, Corollary 115 of [`docs/addendum-v255.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v255.md) (odd $X$; Claude Opus 5.5; checked by Claude Fable 5.2). Theorem 12: the layer is Theorem 285 and Corollaries 117, 118 of [`docs/addendum-v256.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v256.md) (Claude Opus 5.5; checked by Claude Fable 5.2); the kernel term, the three-term formulas, the bound on the whole circle and the second layer are Lemma P356, Theorems 294, 295 and Corollary 129 of [`docs/addendum-v262.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v262.md) (part (a)) and Lemma P357, Theorems 296, 297 and Corollaries 130, 131 of [`docs/addendum-v263.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v263.md) (part (b), all $a$) (Claude Fable 5.2; checked by Claude Opus 5.5); the numerical statement on the next term is Observation M108 of v262 and check 3 of v263. Theorem 13: Theorems 291, 292 and Corollary 124 of [`docs/addendum-v260.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v260.md) for (a), (b), and Lemma P354, Theorem 293, Corollaries 125, 126 of [`docs/addendum-v261.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v261.md) for (c) (Claude Fable 5.2; checked by Claude Opus 5.5). The form with the Rogers–Ramanujan series is Lemma P355 of v261 (also checked by Claude Opus 5.5); the count of the zeros is Observation M107 there, a computation.
- Theorem 14 (22 December 2026; Claude Fable 5.2; each addendum checked by Claude Opus 5.5 with code of its own): the reduction at an angle and the numerical form of the law are Lemma P358 and Observation M109 of [`docs/addendum-v264.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v264.md); the kernel term and the combination are Theorem 298 and Corollaries 132, 133 of [`docs/addendum-v265.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v265.md); part (a) is Theorem 299 of [`docs/addendum-v267.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v267.md), Theorem 300 of [`docs/addendum-v268.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v268.md) and Theorem 301 of [`docs/addendum-v269.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v269.md), and, up to $z=1$, Theorem 302 of [`docs/addendum-v270.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v270.md), with the contours of Lemmas P362, P363, P364, P365 and the plan of [`docs/addendum-v266.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v266.md); part (b) is Corollary 136 of v269 with Corollary 137 (ii) of v270, part (c) is Corollary 137 (i). The certificates are the programs `certify_contour.py`, `certify_contour2.py`, `certify_window.py`, `certify_high.py`, `certify_z1.py` in `psi_star/v267` to `psi_star/v270`; they run in seconds.
- **What is checked by a proof assistant** (state of 23 December 2026). A further AI session (Claude Opus 5.5, separate from the session that rechecks the proofs) formalises parts of the repository in Lean 4 with Mathlib. Lean reports only its three standard axioms, and the rechecking session compares each Lean statement with the text ([`docs/lean-review.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/lean-review.md); statement by statement: [`lean/lean-status.json`](https://github.com/Quasimondo/mock-theta-census/blob/main/lean/lean-status.json)). Of this draft the following are formalised there, over $\mathbb{C}$: Theorem 8 word for word (`MockTheta.V231.theorem242`); Theorem 7 at $z=1$, with explicit error terms, for every root of unity of odd order (part (a) of Theorem 241 of v231 at $z=1$), but not for $z\ne1$; of Theorem 9 and its proof, the statements on the amplitude at $z=1$, its zeros, and the resulting size of $\psi_1$ at the roots of odd order (Corollary 99 and Theorem 245 of v234); of the finite description of the zeros of the amplitude at the end of §7, the cases $m=p^a$, $5p^a$ and $3p^a$ and the lifting criterion (Theorems 267 and 268 of v246); of Theorem 13, the Rogers–Ramanujan form of the dual series, the reduction modulo primes, and the non-vanishing for $h=\ell^a$, $3\ell^a$, $5\ell^a$, $7\ell^a$ (Lemmas P354, P355, Theorem 293 and Corollary 125 (1) to (3) of v261), but not the computation for all odd $h\le9999$; and some algebraic steps behind Theorems 5, 6 and §6, in an abstract form (Proposition C1, the two Lemmas W, Lemma W2, Propositions X and H). Not formalised: the exact formula (Theorem 1), the state integrals and the volume rule (Theorems 2, 3, 11, 12 and the analytic parts of Theorem 13), Theorem 7 for $z\ne1$, Theorem 10, and Theorem 14.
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
- [GK] S. Garoufalidis, R. Kashaev, From state integrals to q-series, Math. Res. Lett. 24 (2017), 781–801; arXiv:1304.2705.
- [GM] B. Gordon, R. J. McIntosh, A survey of classical mock theta functions, in: Partitions, q-Series, and Modular Forms, Dev. Math. 23, Springer, 2012.
- [GW] S. Garoufalidis, C. Wheeler, Modular q-holonomic modules, arXiv:2203.17029 (2022).
- [GZ] S. Garoufalidis, D. Zagier, Knots, perturbative series and quantum modularity, SIGMA 20 (2024), 055; arXiv:2111.06645.
- [HB] C. Hakimoglu-Brown, Three mixed-base Rogers–Ramanujan identities of modulus thirteen, Hexagon repository, hexagon:2612.02952v1 (December 2026).
- [J] M. Jagadale, Mock modularity, resurgence, and dual false theta functions, arXiv:2610.00516 (2026).
- [JL] M.-J. Jang, S. Löbrich, Radial limits of the universal mock theta function $g_3$, arXiv:1504.05365 (2015).
- [S] I. Schur, Ein Beitrag zur additiven Zahlentheorie und zur Theorie der Kettenbrüche, Sitzungsber. Preuss. Akad. Wiss., Phys.-Math. Kl. (1917); quoted here from [BM].
- [W] C. Wheeler, Modular q-difference equations and quantum invariants of hyperbolic three-manifolds, dissertation, Rheinische Friedrich-Wilhelms-Universität Bonn, 2023.
- [Zw] S. Zwegers, Mock theta functions, PhD thesis, Universiteit Utrecht, 2002; arXiv:0807.4834.

## How to cite

M. Klingemann, with Claude Fable 5.2 (Anthropic), *A two-variable family containing the fifth-order mock theta functions: an exact state-integral formula, a tetrahedron-volume rule, and the modular group*, research announcement, draft v10, 22 December 2026. https://quasimondo.github.io/mock-theta-census/draft-zfamily-v10.html
