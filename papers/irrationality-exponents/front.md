\section{Introduction}

For an irrational real number $\xi$, the irrationality exponent $\mu(\xi)$ is the supremum of the real numbers $\mu$ for which $|\xi-p/q|<q^{-\mu}$ has infinitely many solutions in integers $p,q$ with $q\ge1$. One has $\mu(\xi)\ge2$ always, and $\mu(\xi)=2$ for almost all $\xi$. This paper gives upper bounds for $\mu$ at values of some classical $q$-series at $q=1/b$, where $b$ is an integer with $|b|\ge2$; so $q$ may be negative.

**Notation.** $(a;q)_n=\prod_{i=0}^{n-1}(1-aq^i)$, $(a;q)_\infty=\prod_{i\ge0}(1-aq^i)$, $\Phi_d$ is the $d$-th cyclotomic polynomial, $\varphi$ is Euler's totient function and $\omega_3=e^{2\pi i/3}$. The third-order mock theta functions of Ramanujan and Watson \cite{Wa} are

$$f(q)=\sum_{n\ge0}\frac{q^{n^2}}{(-q;q)_n^2},\qquad \phi(q)=\sum_{n\ge0}\frac{q^{n^2}}{(-q^2;q^2)_n},\qquad \psi(q)=\sum_{n\ge1}\frac{q^{n^2}}{(q;q^2)_n},$$

$$\chi(q)=\sum_{n\ge0}\frac{q^{n^2}(-q;q)_n}{(-q^3;q^3)_n},\qquad \omega(q)=\sum_{n\ge0}\frac{q^{2n^2+2n}}{(q;q^2)_{n+1}^2},$$

$$\nu(q)=\sum_{n\ge0}\frac{q^{n^2+n}}{(-q;q^2)_{n+1}},\qquad \rho(q)=\sum_{n\ge0}\frac{q^{2n^2+2n}(q;q^2)_{n+1}}{(q^3;q^6)_{n+1}}.$$

We also consider

$$\sigma^*(q)=2\sum_{n\ge1}\frac{(-1)^nq^{n^2}}{(q;q^2)_n},\qquad \Psi_3(q)=\sum_{n\ge0}(q;q^2)_n\,q^n=\sum_{k\ge0}(-1)^k\bigl(q^{k(3k+2)}+q^{(k+1)(3k+1)}\bigr),$$

$$W_2(q)=\sum_{n\ge1}\frac{(-1;q^2)_n(-q)^n}{(q;q^2)_n},\qquad L(q)=\sum_{n\ge1}\frac{(q^2;q^2)_{n-1}\,q^n}{(-q^2;q^2)_n}.$$

Here $\sigma^*$ is the companion of Ramanujan's function $\sigma$ in the work of Andrews, Dyson and Hickerson \cite{ADH} and Cohen \cite{Co}, $\Psi_3$ is a false theta function, and $W_2$ (Corson, Favero, Liesinger and Zubairy \cite{CFLZ}) and $L$ (Li, Ngo and Rhoades \cite{LNR}) are $q$-series attached to Maass forms of $\mathbb{Q}(\sqrt2)$.

\subsection{Results}

**Theorem 1.1.** For every integer $b$ with $|b|\ge2$, Euler's product $(1/b;1/b)_\infty=\prod_{n\ge1}(1-b^{-n})$ is irrational and
$$\mu\bigl((1/b;1/b)_\infty\bigr)\le\frac{41\pi^2}{21\pi^2-30}=2.28280445\ldots$$

The irrationality exponent is unchanged under $\xi\mapsto(r\xi+s)/(t\xi+u)$ with rational $r,s,t,u$, $ru-st\ne0$. So the bound of Theorem 1.1 also holds for $\sum_{n\ge0}p(n)\,b^{-n}=1/(1/b;1/b)_\infty$, the generating function of the partition numbers at $1/b$. The best earlier bound that we found is $7/3$, due to Bundschuh \cite{Bu}; see Section 1.3.

**Theorem 1.2.** For every integer $b$ with $|b|\ge2$, the numbers $\sigma^*(1/b)$ and $\Psi_3(1/b)$ are irrational and
$$\mu\bigl(\sigma^*(1/b)\bigr)\le\frac{1025\pi^2}{525\pi^2-1622}=2.84203519\ldots,\qquad \mu\bigl(\Psi_3(1/b)\bigr)\le\frac73 .$$

**Theorem 1.3.** For every integer $b$ with $|b|\ge2$, the seven numbers $f(1/b)$, $\phi(1/b)$, $\psi(1/b)$, $\nu(1/b)$, $\omega(1/b)$, $\chi(1/b)$, $\rho(1/b)$ are irrational, and
$$\mu\le 3\ \text{ for } f,\phi,\psi,\nu,\omega,\qquad \mu\le\frac{168}{53}=3.16981\ldots\ \text{ for }\chi,\rho .$$

**Theorem 1.4.** For every integer $b$ with $|b|\ge2$, the numbers $W_2(1/b)$ and $L(1/b)$ are irrational and
$$\mu\bigl(W_2(1/b)\bigr),\ \mu\bigl(L(1/b)\bigr)\le\frac{4\pi^2}{5\pi^2+8-\sqrt{(\pi^2+8)(35\pi^2+96)/3}}=6.50379809\ldots$$

None of these bounds is claimed to be sharp; one expects $\mu=2$ in every case, as conjectured for $\sigma(1/b)$ and $f(1/b)$ in \cite[Remark 5.6]{K1}.

\subsection{The method}

The proofs follow Matala-aho and Väänänen \cite{MV} and Krisman \cite{K1}. Each function above is, up to a rational affine change, a value of one of three series in a second variable,
$$G_a(z;Q)=\sum_{n\ge0}\frac{(Q;Q)_n}{(a;Q)_n}z^n,\qquad H_u(z;Q)=\sum_{n\ge0}(u;Q)_nz^n,\qquad F_c(z;Q)=\sum_{n\ge0}\frac{z^n}{(c;Q)_n},$$
with $Q=q$ or $Q=q^2$. Each such series $\Xi(z)$ satisfies a first-order $q$-difference equation in $z$ and has explicit diagonal Padé approximants $Q_M(z)\Xi(z)-P_M(z)=O(z^{2M+1})$ with remainder in closed form \cite[Lemma 1]{MV}. Applying the $q$-difference equation $k=\lfloor\kappa M\rfloor$ times moves the approximation to the point of interest \cite[\S4]{MV} and gives polynomials $B_M,A_M$ in $q$ of degree at most $DM^2+O(M)$ with $B_M\Xi-A_M$ of exact order $q^{EM^2+O(M)}$. If a product $g_M$ of cyclotomic polynomials of degree $CM^2+O(M\log M)$ divides both $B_M$ and $A_M$, then dividing it out gives
$$\mu\le\frac{E}{E-D+C}.$$
Without $g_M$ this is the method of \cite{MV}; the division by $g_M$ is the idea of \cite{K1}, where it is carried out for $\sigma(1/b)$ and $f(1/b)$, $b\ge2$. Theorem 1.1 is the argument of \cite{K1} for $\sigma$ at the point $z=+q$ in place of $z=-q$. What is added here are further sources of common cyclotomic factors:

- for $H_u$: modulo $\Phi_d(q)^N$ the series $H_u(z;q^2)$ is a rational function of $z$, which gives $\Phi_d^{\lfloor M/p\rfloor}\mid B_M,A_M$ with $p=d/\gcd(d,2)$, for $d$ of either parity (Lemma 4.1);
- for $F_c$: if $c^p+z^p\equiv1\pmod{\Phi_d}$, then $\Phi_d^{\lfloor M/(2p)\rfloor}$ divides the Padé polynomials (Lemma 5.1(c)); for $\chi$ and $\rho$ this condition is $1+\omega_3+\omega_3^2=0$, and the approximants have coefficients in $\mathbb{Z}[\omega_3]$;
- for $W_2$ and $L$: two coprime divisors, one on even and one on odd indices (Lemmas 3.1 and 4.4), and a number of iterations $k\approx0.93478\,M$ that is not the obvious one (Theorem 5.2(e)).

The constants are collected in Table 1.

\begin{table}[h]
\small
\begin{tabular}{llccccl}
\toprule
function & series & $\kappa$ & $D$ & $E$ & $C$ & bound \\
\midrule
$(q;q)_\infty$ & $G_0(q;q)$ & $3/2$ & $29/8$ & $41/8$ & $\tfrac98-\tfrac{15}{4\pi^2}$ & $2.2828\ldots$ \\
$\sigma^*$ & $G_0(q;q^2)$ & $3/2$ & $29/4$ & $41/4$ & $\tfrac94-\tfrac{811}{50\pi^2}$ & $2.8420\ldots$ \\
$\Psi_3$ & $H_q(q;q^2)$ & $1$ & $5$ & $7$ & $1$ & $7/3$ \\
$\psi,\phi,\nu$ & $H_u(z_0;q^2)$ & $1$ & $5$ & $7$ & $1/3$ & $3$ \\
$f$ & $F_{-q}(-q;q)$ & $1$ & $5/2$ & $7/2$ & $1/6$ & $3$ \\
$\omega$ & $F_{q^3}(q;q^2)$ & $1$ & $5$ & $7$ & $1/3$ & $3$ \\
$\chi$ & $F_{-q\omega_3}(-q\omega_3^2;q)$ & $1$ & $5/2$ & $7/2$ & $5/48$ & $168/53$ \\
$\rho$ & $F_{q^3\omega_3}(q\omega_3^2;q^2)$ & $1$ & $5$ & $7$ & $5/24$ & $168/53$ \\
$W_2$, $L$ & $G_{-q^s}(q;q^2)$, $s=3,4$ & $0.9348\ldots$ & $5.7476\ldots$ & $5.7391\ldots$ & $0.8909\ldots$ & $6.5038\ldots$ \\
\bottomrule
\end{tabular}
\caption{The number of iterations $k=\kappa M$, the degree $DM^2$, the order $EM^2$ of the remainder and the degree $CM^2$ of the common cyclotomic divisor.}
\end{table}

\subsection{Earlier results}

For Euler's product, Bundschuh \cite{Bu} proved $\mu\le7/3$, and this more generally for the products $\prod_{n\ge1}(1-tb^{-n})$ with rational $t$ (as quoted in \cite{LL}), while Theorem 1.1 concerns $t=1$ only; Leinonen, Leinonen and Matala-aho \cite{LLM} made this explicit, and Leinonen and Leinonen \cite{LL} describe it as still the best known bound. The smaller number $2.1547\ldots$ of \cite{LLM} concerns approximation by fractions of the special form $b^s/N$ and is not an irrationality exponent.

Matala-aho and Väänänen \cite[Theorem 1]{MV} obtain, among other cases, $\mu\le7/2$ for values of $\sum z^n/(c;q)_n$ and $\mu\le2+\sqrt2$ for values of $\sum(a;q)_nz^n$, over number fields and also $p$-adically. They state $7/2$ for $f$, $\phi$, $\chi$ and $2+\sqrt2$ for $\psi$. Through the representations used below, the first case also contains $\omega$ and $\rho$, and the second contains $\phi$, $\nu$, $\Psi_3$, $\sigma$ and $\sigma^*$. Krisman \cite{K1} proves $\mu(\sigma(1/b))\le2.8420\ldots$ and $\mu(f(1/b))\le3$ for $b\ge2$; so for $f(1/b)$ with $b\ge2$ the bound of Theorem 1.3 is his. Irrationality of the seven mock theta values, without a measure, is due to Mingarelli \cite{Mi} by a different method. For $W_2$ and $L$ we found no earlier bound; these two series are not among the cases of \cite{MV}. Related recent results for other $q$-series, with different approximants, are in \cite{KY} and \cite{K2}; the function $\psi$ there is Ramanujan's theta function $\sum_{n\ge0}q^{n(n+1)/2}$, not the mock theta function $\psi$ of Theorem 1.3.

Our search of the literature after \cite{LL} was limited to web searches and the Hexagon repository; we found no later bound for Euler's product. For $\Psi_3$ there is the literature on the Tschakaloff function $T_Q(z)=\sum_{n\ge0}z^nQ^{-n(n-1)/2}$: by its second form, $\Psi_3(1/b)=T_Q(-b^{-5})+b^{-1}\,T_Q(-b^{-7})$ with $Q=b^6$. For a single value $T_Q(z)$ with an integer $Q$ and a rational $z\ne0$, the theorem of Bundschuh \cite{Bu2}, in the form given by Zudilin \cite{Zu}, yields $\mu\le(3+\sqrt5)/2=2.618\ldots$, and for theta values this is improved to $(17+\sqrt{145})/12=2.420\ldots$ in \cite{K2}. Both numbers are larger than $7/3$, and both concern single values, while $\Psi_3(1/b)$ combines the values at two points whose quotient $b^{-2}$ is not a power of $Q$; Linear independence measures for values of $T_Q$ at several points go back to Bundschuh and Shiokawa \cite{BS}, which we have not seen. A measure for $1,T_Q(z_1),T_Q(z_2)$ with exponent $\omega$ gives $\mu\le\omega+1$ for such a combination, but also for each of the two single values; as $(3+\sqrt5)/2$ remained the best exponent known for single values until \cite{K2}, no measure of this kind that we know of gives less than $(3+\sqrt5)/2$ for $\Psi_3(1/b)$. The same applies to Euler's product, which is $T_{b^3}(-b^{-1})+T_{b^3}(-b^{-2})-1$.

\subsection{Organisation and status of the claims}

Sections 2 to 5 contain complete proofs. Theorem 1.1 is Theorem 2.4 for $b\ge2$ and Theorem 5.2(a) in general. Theorem 1.2 is Theorems 2.3 and 4.3 with Theorem 5.2(b), (d). Theorem 1.3 is Theorem 4.2 for $\psi,\phi,\nu$ (it covers both signs of $b$) and Theorem 5.3 for $f,\omega,\chi,\rho$. Theorem 1.4 is Theorem 5.2(e); Propositions 3.2 and 4.5 are two weaker bounds on the way to it, kept because the proof of Theorem 5.2(e) uses their steps. Statements about computations are marked as such; they are collected in Section 6 and are not used in the proofs. Section 7 contains remarks and open questions.

**Acknowledgement.** This work was prompted by the preprint \cite{K1}, whose Remark 5.7 asks for the congruence argument at other parameters.

