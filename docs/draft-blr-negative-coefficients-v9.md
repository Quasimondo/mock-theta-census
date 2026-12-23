# Negative coefficients of the q-hypergeometric Maass forms of Bringmann, Lovejoy and Rolen

**Research announcement. Draft v9, 18 December 2026.** (Against v8 of 10 December: §7 says what is formalised in Lean 4. The statements are unchanged.)

Mario Klingemann (direction), with AI models: the proofs were written mainly by Claude Fable 5.2 (Anthropic), with contributions from other models that are named in the repository; they were checked numerically by a second model, Claude Opus 5.5, with its own code, and read in part by a third (ChatGPT).

**Status of this draft.** Every proof behind this announcement was written by an AI model. None has been verified by a mathematician. "Proved" below means that a complete argument is written in the repository; it does not mean refereed. The algebraic part of Theorems A to E is also formalised in Lean 4, as identities of formal series, with the provisos of §7. The search of the literature is partial, and nothing here is a claim of priority. Corrections are welcome: [github.com/Quasimondo/mock-theta-census](https://github.com/Quasimondo/mock-theta-census).

**Keywords.** q-hypergeometric series, Maass forms, mock theta functions, quantum modular forms, Bailey pairs, indefinite theta series, Hecke-type double sums, q-Hermite polynomials, Virasoro minimal models, finitized characters, lattice values, q-series at 1/q, Cohen's Maass form, the functions $\sigma$ and $\sigma^*$ of Ramanujan.

**Mathematics Subject Classification (2020).** Primary 11F37; secondary 33D15, 11F27, 11P84.

---

## Abstract

K. Bringmann, J. Lovejoy and L. Rolen [BLR] (below: the paper) attach Maass forms of eigenvalue 1/4 to four families of q-hypergeometric series. For the first two, $F_1(k,\ell;q)$ and $F_3(k,\ell;q)$, the forms lie in a vector with $k(k+1)$ components, and the series give the positive coefficients of $2k$ of them. The other two, $F_2(k,\ell;q)$ and $F_4(k,\ell;q)$, generalise the functions $\sigma$ and $\sigma^*$ of Andrews, Dyson, Hickerson and Cohen. The paper asks for q-hypergeometric interpretations of the negative coefficients, related to the series by $q\to1/q$ as $\sigma$ and $\sigma^*$ are, and of the coefficients of the other components.

**Main result (Theorems C and D).** For every $k\ge1$ the negative coefficients of every component of the first vector are obtained from the series of its positive coefficients by one algebraic operation, "the rule": read the series at $q=1/Q$, and replace the divergent sums over the last index by the values of a linear functional. This functional is determined by two power series and a three-term relation, and the two power series are the same for every $k$: they are, up to sign and a power of $Q$, the series of negative coefficients of the two forms of $k=1$. The result is the series of negative coefficients up to an explicit Laurent polynomial, the same as on the positive side, read at $1/Q$. So the case $k=1$ contains the data from which the negative coefficients of all $2k(k+1)$ series of every $k$ are obtained (Theorem C). The same holds for $F_2$ and $F_4$ with two other power series, which are $\sigma^*(Q^2)$ and $\sigma(-Q)$ (Theorem D, new in this version).

Three results go with it.

- **Theorem A.** Every one of the $k(k+1)$ components has two q-hypergeometric series, $A_\alpha$ and $B_\alpha$, for its positive coefficients. They are the series $F_3$ and $F_1$ with one more Laurent polynomial in $q^n$ in the summand.
- **Theorem B.** For $k=1$ the negative coefficients of the two forms of $F_1$, $F_3$ are explicit q-hypergeometric double sums. These are the two power series of the rule. There is now a second proof, which uses power series only.
- **Theorem E.** For $F_2$, $F_4$ and $k\ge2$ there are $k(k-1)$ more Maass forms of the same kind. Each has a series whose rule gives its negative coefficients; at $q$ these series diverge.

The rule is a definition, not a statement about analytic continuation. The proofs of Theorems C and D use no identity of Rogers–Ramanujan or Andrews–Gordon type, and no Bailey pair on the negative side. They run through finitized characters of the minimal models $M(k,k+1)$, the orthogonality of the continuous q-Hermite polynomials, and a folding of a double sum onto a cone.

## 1. Setting

Let $k\ge 1$, $1\le \ell\le k$, and put $p=2k+3$, $p'=2k+1$, $\beta=2k-2\ell+1$. Write $(x)_n=(x;q)_n$ and $\genfrac{[}{]}{0pt}{}{A}{B}$ for the Gaussian binomial coefficient. With $\chi_r=1$ for $r<\ell$ and $\chi_r=0$ otherwise, the polynomials of (1.1) of the paper are, for $b\in\lbrace 0,1\rbrace$,

```math
\begin{aligned}
H_n(k,\ell;b;q)&=\sum_{n=n_k\ge n_{k-1}\ge\dots\ge n_1\ge 0}\ \prod_{i=1}^{k-1} q^{n_i^2+(1-b)n_i}\genfrac{[}{]}{0pt}{}{n_{i+1}-n_i+c_i}{n_{i+1}-n_i},\\
c_i&=\sum_{r\le i}(2n_r+\chi_r)-b\,i,
\end{aligned}
```

and the series of the paper are

```math
\begin{aligned}
F_1(k,\ell;q)&=\sum_{n\ge 0}(-1)^n q^{n(n+1)/2}\,(q)_n\,H_n(k,\ell;0;q),\\
F_3(k,\ell;q)&=\sum_{n\ge 1}(-1)^n q^{n(n+1)/2}\,(q)_{n-1}\,H_n(k,\ell;1;q).
\end{aligned}
```

**Components and cone sums.** A component is a pair $(\alpha,\beta)$ of odd integers with $1\le\alpha\le 2k+1$ and $1\le\beta\le 2k-1$. With $X=2pn+\alpha$, $Y=2p'\nu+\beta$ ($n,\nu\in\mathbb{Z}$) and $c=\alpha^2/(8p)-\beta^2/(8p')$ put

```math
\begin{aligned}
\mathcal{N}^{+}_{(\alpha,\beta)}(q)&=\sum_{p'|X|>p|Y|}(-1)^{n+\nu}\,q^{X^2/(8p)-Y^2/(8p')-c},\\
\mathcal{N}^{-}_{(\alpha,\beta)}(Q)&=\sum_{|X|\le|Y|}w\,(-1)^{n+\nu}\,Q^{Y^2/(8p')-X^2/(8p)+c}\qquad(w=\tfrac12\text{ on }|X|=|Y|,\text{ else }1).
\end{aligned}
```

By a theorem of Zwegers [Z] and the criterion of the paper, $q^{c}\mathcal{N}^{+}$ and $Q^{-c}\mathcal{N}^{-}$ are the series of positive and of negative coefficients of one Maass form $u_{\alpha,\beta}$ of eigenvalue 1/4, and the vector of the $u_{\alpha,\beta}$ transforms under $\tau\to-1/\tau$ by an explicit matrix of cosines. The forms of the paper are $\alpha=2k+1$, where $\mathcal{N}^{+}=F_1(k,\ell;q)$, and $\alpha=1$, where $\mathcal{N}^{+}=-F_3(k,\ell;q)$.

Sections 2 to 4 are about this first family. The series $F_2$, $F_4$ of the paper are the subject of §5.

## 2. Two series for every component

For $j\ge 0$ and $m\ge 1$ define the Laurent polynomials

```math
\begin{aligned}
\varphi_1(x)&=x,\qquad \varphi_{2j+3}(x)=x+\sum_{r=0}^{j}q^{-(r+1)(j-r)}\genfrac{[}{]}{0pt}{}{j+r+2}{2r+2}\,x^{-r}(x)_{r+1},\\
\psi_m(x)&=\sum_{r=0}^{m-1}q^{-r(m-1-r)}\genfrac{[}{]}{0pt}{}{m+r}{2r+1}\,x^{-r}(qx)_r,
\end{aligned}
```

and for odd $1\le\alpha\le 2k+1$, with $m=(p-\alpha)/2$,

```math
\begin{aligned}
A_\alpha(k,\ell;q)&=\sum_{n\ge 1}(-1)^n q^{n(n-1)/2}\,(q)_{n-1}\,\varphi_\alpha(q^n)\,H_n(k,\ell;1;q),\\
B_\alpha(k,\ell;q)&=\sum_{n\ge 0}(-1)^n q^{n(n+1)/2}\,(q)_n\,\psi_m(q^n)\,H_n(k,\ell;0;q).
\end{aligned}
```

So $A_1=F_3$ and $B_{2k+1}=F_1$ (the first polynomials are $\varphi_3=1$, $\psi_1=1$, $\psi_2=1+x^{-1}$).

**Theorem A** (proved, given Lemma 3.1 of the paper and Bailey's lemma). For $|q|<1$ and every component $(\alpha,\beta)$, with $d=(\alpha-\beta)/2$ and $e=(\beta-\alpha)/2$ (empty sums are 0):

```math
A_\alpha=-\mathcal{N}^{+}_{(\alpha,\beta)}-\sum_{i=1}^{d-1}q^{-i(d-i)},\qquad B_\alpha=+\mathcal{N}^{+}_{(\alpha,\beta)}+\sum_{i=0}^{e}q^{-i(e-i)}.
```

The proof uses the Bailey pairs of the paper; the polynomials $\varphi_\alpha$, $\psi_m$ are what the specialisation of Bailey's lemma at a zero of the infinite product leaves over.

## 3. The rule

The series $A_\alpha$, $B_\alpha$ do not converge for $|q|>1$. Formally, the sums $s_j=\sum_{n\ge 0}Q^{jn}\,Q^{-n(n+1)}(Q)_n$ satisfy a three-term relation: with $(Q)_n=(Q)_{n-1}(1-Q^n)$ for $n\ge1$ and the shift $n\to n+1$,

```math
s_j=1+\sum_{n\ge1}Q^{jn-n(n+1)}(Q)_{n-1}-\sum_{n\ge1}Q^{(j+1)n-n(n+1)}(Q)_{n-1}=1+Q^{j-2}s_{j-2}-Q^{j-1}s_{j-1}.
```

**Two double sums.** Put

```math
\begin{aligned}
u_0&=\frac12\sum_{i,j\ge 0}\frac{(Q)_{i+j}^2}{(Q)_i\,(Q)_j}\,Q^{i+j+1},\\
u_{-1}&=-\frac{Q}{2}\Big(1-\sum_{\substack{i,j\ge 0\\ i+j\ge 1}}\frac{(Q)_{i+j-1}\,(Q)_{i+j}}{(Q)_i\,(Q)_j}\,Q^{i+j}\Big),
\end{aligned}
```

two power series in $Q$ with half-integral coefficients ($u_0=\tfrac12 Q+Q^2+\tfrac12 Q^3+\dots$), and let $u_j\in\mathbb{Q}[[Q]]$ for all $j\in\mathbb{Z}$ be given by the three-term relation of the formal sums:

```math
u_j=1-Q^{j-1}u_{j-1}+Q^{j-2}u_{j-2}.
```

In the repository the $u_j$ are called the lattice values of $k=1$: they first appeared there as the values of one function $\mathcal{G}(z;q)$ at the points $z=-q^j$ of a lattice.

**Theorem B** ($k=1$; proved). The series of negative coefficients of the two forms of $k=1$ are these double sums:

```math
\mathcal{N}^{-}_{(3,1)}(Q)=-u_0,\qquad \mathcal{N}^{-}_{(1,1)}(Q)=-Q^{-1}u_{-1}.
```

So for $k=1$ the negative coefficients are q-hypergeometric double sums.

*Two proofs.* The first proof in the repository goes through the transformation law of the two Maass forms and their period functions. The second (9 December 2026) uses power series only: the moments of step 2 of §4 and the lattice values satisfy the same three-term relation, so their difference has two free constants; the size of both sequences far along the lattice gives one linear condition, and a vanishing sum gives a second one: $\sum_{\kappa\ge0}u_{-\kappa}/(Q)_\kappa=0$ by a direct computation, and the same sum of the moments vanishes by Kronecker's formula in the form $\Theta(z)E(z)^2=(z^{-1}-z)\,(L(sz)-L(s/z))/(s\,(Q)_\infty)$ (notation of §4). With it, the identities between the rule and the cone sums in Theorems B, C and D are proved by formal power series alone; analysis enters only where the cone sums are identified with the coefficients of Maass forms.

Two more forms from the repository: $u_0=\tfrac12\,(Q)_\infty\sum_{a,b\ge 1}Q^{ab}/(Q)_{a+b-1}$, and for every $\kappa\ge 0$

```math
\begin{aligned}
2\,u_{-\kappa}&=Q^{\kappa}\sum_{l\ge 0}(Q)_l\,Q^{l+1}\,H_{\kappa+l}(1)-\pi_\kappa,\\
H_m(1)&=\sum_{i+j=m}\frac{(Q)_m}{(Q)_i\,(Q)_j},
\end{aligned}
```

with polynomials $\pi_\kappa$ in $Q$ given by $\pi_0=0$, $\pi_1=Q$ and $\pi_{\kappa+2}=Q^{\kappa+2}\pi_\kappa+Q\,\pi_{\kappa+1}+Q^{\kappa+2}\big(1+\sum_m\genfrac{[}{]}{0pt}{}{\kappa}{m}Q^m\big)$.

**The rule.** At $q=1/Q$ the summand of $B_\alpha$ is $Q^{-n(n+1)}(Q)_n\,R(Q^n)$ and that of $A_\alpha$ is $Q^{-n^2}(Q)_{n-1}\,R(Q^n)$, with a Laurent polynomial $R(x)$ whose coefficients depend on the other indices $n_1,\dots,n_{k-1}$. Let $\Lambda$ and $\Lambda'$ be the linear functionals on Laurent polynomials in $x$ with

```math
\Lambda[x^j]=u_j,\qquad \Lambda'[x^j]=Q^{j-1}u_{j-1}\qquad(j\in\mathbb{Z}).
```

For a series $S$ among the $A_\alpha$, $B_\alpha$, $\mathrm{rule}(S)$ is the sum over $n_1,\dots,n_{k-1}$ of $\Lambda[R]$ (for $B_\alpha$) or $\Lambda'[R]$ (for $A_\alpha$): the divergent sum over $n$ is replaced by the value of the functional. It is a summable family of power series in $Q$ (proved for every $k$).

**What the rule is, and what it is not.** Three things are to be kept apart: the series $S$, which converges for $|q|<1$; its summand at $q=1/Q$, which does not give a convergent series; and $\mathrm{rule}(S)$, which is an algebraic operation defined here. Nothing is claimed about an analytic continuation of $S$ across the unit circle. Theorem C says that this operation, applied to the series of positive coefficients, gives the series of negative coefficients.

The functional is not chosen freely. The identity $(Q)_n=(Q)_{n-1}(1-Q^n)$ of the summands is the three-term relation above, and $\Lambda'$ is $\Lambda$ after the shift $n\to n+1$. A functional that respects this identity is determined by its values on two monomials, so the only input of the rule is two power series, $u_0$ and $u_{-1}$, and Theorem B fixes them by the case $k=1$. Moreover the $u_{-\kappa}$ are the moments of a convergent series against the q-Hermite polynomials (step 2 of §4), and this is how the functional meets the sums over the other indices.

**Theorem C** (proved; the chain of dependencies is in §0.3 of the document named in §7). For every $k\ge 1$, every $\ell$ and every odd $1\le\alpha\le 2k+1$, with $d$, $e$ as in Theorem A:

```math
\begin{aligned}
\mathrm{rule}(A_\alpha(k,\ell))&=+\mathcal{N}^{-}_{(\alpha,\beta)}(Q)-\sum_{i=1}^{d-1}Q^{i(d-i)},\\
\mathrm{rule}(B_\alpha(k,\ell))&=-\mathcal{N}^{-}_{(\alpha,\beta)}(Q)+\sum_{i=0}^{e}Q^{i(e-i)}.
\end{aligned}
```

In particular $\mathrm{rule}(F_1(k,\ell))=-\mathcal{N}^{-}_{(2k+1,\beta)}$ and $\mathrm{rule}(F_3(k,\ell))=+\mathcal{N}^{-}_{(1,\beta)}$: for the forms of the paper, the series of positive coefficients, read at $1/q$ through the rule, is minus the series of negative coefficients.

So the pair (series, rule of the series) is $(\mp\mathcal{N}^{+},\pm\mathcal{N}^{-})$, up to one Laurent polynomial read at $q$ and at $1/q$. The input is the two double sums of $k=1$; the theorem says that these two suffice for all $2k(k+1)$ series of every $k$. For $k=1$ itself the statement is Theorem B and the three-term relation.

**Numerical evidence (independent of the proof).** Before the proof was found, the statement was a conjecture, verified as an identity of exact power series for all 38 components with $k=2,3,4$ and both series each: 76 identities, to $Q^{300}$ for $k=2,3$ and to $Q^{100}$ for $k=4$.

## 4. Outline of the proof of Theorem C

Notation: $s=Q^{1/2}$; $H_\kappa(z)=\sum_m\genfrac{[}{]}{0pt}{}{\kappa}{m}z^{\kappa-2m}$ the continuous q-Hermite polynomials; $\mathrm{CT}$ the constant term in $z$; and

```math
\begin{aligned}
\Theta(z)&=(Q)_\infty(z^2;Q)_\infty(z^{-2};Q)_\infty,\\
E(z)&=\frac{1}{(sz;Q)_\infty(s/z;Q)_\infty},\qquad L(x)=\sum_{a,b\ge 0}Q^{ab}x^{a+b+1}.
\end{aligned}
```

1. **Collapse.** The multiple sum of the rule is a sum over paths in a strip of $k$ heights. Cut at one vertex, it becomes the characters of the minimal model $M(k+1,2k+1)$ times single sums over the lattice values $u_{-\kappa}$, weighted by finitized characters of $M(k,k+1)$ at $1/Q$.
2. **The lattice values are moments.** For every $\kappa\ge 0$, $u_{-\kappa}=-\tfrac12\,Q^{\kappa/2}\,\mathrm{CT}\big[\Theta(z)E(z)H_\kappa(z)L(sz)\big]$. So the generating function of the lattice values against the q-Hermite polynomials is $-\tfrac12\,E(z)\,(L(sz)+L(s/z))$.
3. **Orthogonality.** Paired with $\Theta$, the finitized characters sum to the numerator of a Weyl–Kac character of level $k-1$, by the orthogonality of the q-Hermite polynomials. The single sums become double sums over $a,b\ge 0$ with theta coefficients.
4. **A product of two theta series.** The sum over the characters of $M(k+1,2k+1)$ is the product of two theta series in other coordinates (Jacobi triple product). What is left as coefficients are signed powers of $Q$.
5. **Folding.** The summand depends on $a,b$ only through $ab$ and $a+b$, so the quadrant $a,b\ge 0$ folds along $a=b$ onto the cone $|X|\le|Y|$: there $|Y|-|X|=2(a-b)$, the points with $a>b$ are counted twice and the diagonal once. This is the weight $\tfrac12$ on the edge $|X|=|Y|$ of the cone. It gives the theorem for $F_1$, $A_3$ and $F_3$, which have no correction polynomial.
6. **The other components.** At $q=1/Q$ the weights $\varphi_\alpha$, $\psi_m$ satisfy recurrences that turn them into Chebyshev polynomials acting on the rows of step 1. The correction polynomials arise in this step.

## 5. The second family: $F_2$ and $F_4$

**The series.** With $H_n$ as in §1,

```math
\begin{aligned}
F_2(k,\ell;q)&=\sum_{n\ge 0}(-1)^n\,(q^2;q^2)_n\,H_n(k,\ell;0;q),\\
F_4(k,\ell;q)&=2\sum_{n\ge 1}(-q)^n\,(q^2;q^2)_{n-1}\,H_n(k,\ell;1;q).
\end{aligned}
```

The first sum is understood as the limit of the averages of two consecutive partial sums. In the second, the display (1.4) of the paper has the factor $(-1)_n(q)_{n-1}$ with the q-Pochhammer symbol $(-1)_n=(-1;q)_n$, which is $2\,(q^2;q^2)_{n-1}$. (Corrected 23 December 2026: earlier versions of this draft said that (1.4) is printed with $(q)_{n-1}$ and has to be changed; that was a misreading on our side.) For $k=1$ these are Ramanujan's two functions, $\sigma(q)=\sum_{n\ge0}q^{n(n+1)/2}/(-q)_n$ and $\sigma^*(q)=2\sum_{n\ge1}(-1)^nq^{n^2}/(q;q^2)_n$: by (1.5) and (1.6) of the paper, $2F_2(1,1;q)=\sigma(q^2)$ and $F_4(1,1;q)=-\sigma^*(-q)$.

**Cone sums.** In this section $p=2k+2$, $p'=2k+1$, and a pair $(\alpha,\beta)$ has $\alpha$ even, $0\le\alpha\le 2k$, and $\beta$ odd, $1\le\beta\le 2k-1$. The sums $\mathcal{N}^{\pm}_{(\alpha,\beta)}$ are defined by the formulas of §1 with these $p$, $p'$. Now $X$ is even and $Y$ is odd, so no lattice point lies on the edge $|X|=|Y|$ and the weight $\tfrac12$ does not occur. By the theorem of Zwegers [Z] and the criterion of the paper, $q^{2c}\,\mathcal{N}^{+}_{(\alpha,\beta)}(q^2)$ and $Q^{-2c}\,\mathcal{N}^{-}_{(\alpha,\beta)}(Q^2)$ are the series of positive and of negative coefficients of one Maass form $u_{\alpha,\beta}$ of eigenvalue 1/4 (the quadratic form is twice that of the cone sums, hence the squares). The forms of the paper are $\alpha=2k$, where $\mathcal{N}^{+}=2F_2(k,\ell;q)$, and $\alpha=0$, where $\mathcal{N}^{+}=-F_4(k,\ell;q)$, each with $\beta=2k-2\ell+1$ (Proposition 3.2 and the proof of Theorem 1.1 of the paper). For $k=1$, $u_{2,1}(\tau)$ is, up to the factor $\tfrac12$, Cohen's form [C] at $4\tau$ (with Cohen's definition quoted from memory; the transformation under $\tau\to-1/(32\tau)$ was checked numerically).

Unlike the vector of §1, these $k(k+1)$ forms are not mapped to combinations of each other by $\tau\to-1/\tau$: numerically (for $k\le3$) the image is a combination of $4pp'$ other functions of Zwegers' type. The group of the $u_{\alpha,\beta}$ is not determined here.

**The lattice values.** At $q=1/Q$ the summand of $F_2$ is $Q^{-n(n+1)}(Q^2;Q^2)_n\,R(Q^n)$ and that of $F_4$ is $-2\,Q^{-n^2}(Q^2;Q^2)_{n-1}\,R(Q^n)$, with Laurent polynomials $R$ as in §3. The formal sums $\sum_{n\ge0}Q^{jn}Q^{-n(n+1)}(Q^2;Q^2)_n$ satisfy, by $(Q^2;Q^2)_n=(Q^2;Q^2)_{n-1}(1-Q^{2n})$ and the shift $n\to n+1$, a relation with two terms. Let $V_j\in\mathbb{Q}[[Q]]$, $j\in\mathbb{Z}$, be given by

```math
V_0=-\tfrac12\,\sigma^*(Q^2),\qquad V_{-1}=-\tfrac12\,Q\,\sigma(-Q),\qquad (1+Q^{j})\,V_j=1+Q^{j-2}\,V_{j-2}.
```

The relation joins lattice points of the same parity, so each of the two starting values governs one parity. Explicitly, for $\kappa\ge1$,

```math
\begin{aligned}
V_{-2\kappa}&=-Q^{2\kappa}\Big((-Q^2;Q^2)_{\kappa-1}\,\sigma^*(Q^2)+\sum_{i=1}^{\kappa}(-Q^{2i};Q^2)_{\kappa-i}\Big),\\
V_{-2\kappa-1}&=-\tfrac12\,Q^{2\kappa+1}\Big((-Q;Q^2)_{\kappa}\,\sigma(-Q)+2\sum_{i=1}^{\kappa}(-Q^{2i+1};Q^2)_{\kappa-i}\Big).
\end{aligned}
```

In the repository the $V_j$ are defined as double sums, $V_j=\tfrac12 Q^{-j}\sum_{N\ge0}(Q^{2N+2};Q^2)_\infty\,\Omega'(2N+j)$ with $\Omega'(K)=\sum_{a=1}^{K}Q^{a(K+1-a)}$ (suitably continued to $K<0$), and the two starting values are a theorem there.

Let $\Lambda_2[x^j]=V_j$ and $\Lambda_2'[x^j]=Q^{j-1}V_{j-1}$. As in §3, $\mathrm{rule}(F_2)$ is the sum over $n_1,\dots,n_{k-1}$ of $\Lambda_2[R]$, and $\mathrm{rule}(F_4)$ is the sum of $-2\Lambda_2'[R]$.

**Theorem D** (proved; the chain of dependencies is listed in §3 of the addendum v200 named in §7). For every $k\ge1$ and $1\le\ell\le k$, with $\beta=2k-2\ell+1$ and the cone sums of $(p,p')=(2k+2,2k+1)$:

```math
\mathrm{rule}(F_2(k,\ell))=-\tfrac12\,\mathcal{N}^{-}_{(2k,\beta)}(Q),\qquad \mathrm{rule}(F_4(k,\ell))=+\mathcal{N}^{-}_{(0,\beta)}(Q).
```

So again the pair (series, rule of the series) is $(\tfrac12\mathcal{N}^{+},-\tfrac12\mathcal{N}^{-})$ and $(-\mathcal{N}^{+},+\mathcal{N}^{-})$: the series of positive coefficients, read at $1/q$ through the rule, is minus the series of negative coefficients. There is no correction polynomial. By the formulas for $V_{-\kappa}$ above, each term of the rule is linear in $\sigma^*(Q^2)$, $\sigma(-Q)$ and 1, with finite q-hypergeometric expressions as coefficients; so for every $k$ the negative coefficients of the forms of $F_2$ and $F_4$ are multiple sums built on Ramanujan's two functions.

For $k=1$ the theorem says $\mathcal{N}^{-}_{(2,1)}(Q)=\sigma^*(Q^2)$ and $\mathcal{N}^{-}_{(0,1)}(Q)=\sigma(-Q)$, that is

```math
\begin{aligned}
\sigma(-Q)&=\sum_{|8n|<|6\nu+1|}(-1)^{\nu+n}\,Q^{\nu(3\nu+1)/2-2n^2},\\
\sigma^*(Q^2)&=\sum_{|8n+2|<|6\nu+1|}(-1)^{\nu+n}\,Q^{\nu(3\nu+1)/2-n(2n+1)}.
\end{aligned}
```

These are formulas of Hecke type for $\sigma$ and $\sigma^*$ with a quadratic form of $\mathbb{Q}(\sqrt3)$ in place of the form of $\mathbb{Q}(\sqrt6)$ in [ADH]. They are not claimed as new: by the second model's triage of the literature, [ADH] and Cohen's identity between three quadratic fields [C] give formulas for $\sigma$ over $\mathbb{Q}(\sqrt3)$; those two papers have not been read for this draft, and the comparison has not been made.

**Outline of the proof of Theorem D.** The six steps of §4 with three changes.

- Step 2 becomes: $V_{-\kappa}=-\tfrac12\,Q^{\kappa/2}\,\mathrm{CT}\big[\Theta(z)E(z)H_\kappa(z)\tilde L(sz)\big]$ for every $\kappa\ge0$, with $\tilde L(x)=\sum_{a,b\ge0}Q^{ab+b(b+1)/2}x^{a+b+1}$. So against the q-Hermite polynomials the two families differ in one series, $L$ or $\tilde L$.
- This formula is proved without the Maass forms: the constant terms satisfy the relation of the $V_j$ (a telescoping argument), which leaves one free constant in each parity; and both sequences have the same size far along the lattice, $-2Q^{-\kappa}V_{-\kappa}=\kappa-2\sum_{n\ge1}Q^{2n}/(1-Q^{2n})+O(Q^{\kappa-1})$. After division by $Q^{\kappa}$ the homogeneous solutions do not tend to 0, so the constants agree. The two formulas for $k=1$ above come out of this argument; they are not an input.
- In step 5 the cone has no points on its edge.

**Numerical evidence (independent of the proof).** Before the proof was found, the statement was verified as an identity of exact power series for $k\le4$ and every $\ell$: 20 identities, to $Q^{300}$, $Q^{200}$, $Q^{90}$, $Q^{60}$ for $k=1,2,3,4$.

**The other forms.** For $r\ge1$ let

```math
\omega_r(x)=\sum_{t=0}^{\lfloor (r-1)/2\rfloor}(-1)^t\,q^{-t^2-2tm-m(m+1)/2}\,(-q;q)_m\,\genfrac{[}{]}{0pt}{}{r-1-t}{t}_{q^2}\,x^{-m},\qquad m=r-1-2t,
```

so $\omega_1=1$, $\omega_2=(1+q)/(qx)$, $\omega_3=(1+q)(1+q^2)/(q^3x^2)-1/q$, and let $T_r(k,\ell)$ be the formal sum $\sum_{n\ge0}(-1)^n(q^2;q^2)_n\,\omega_r(q^n)\,H_n(k,\ell;0;q)$, with $T_1=F_2$. Its summand at $q=1/Q$ has the shape of that of $F_2$, and $\mathrm{rule}(T_r)$ is defined as for $F_2$. Put $\tilde\gamma_m=\sum_{b=0}^{m-1}Q^{b(2m-1-b)/2}$ for $m\ge1$ and $\tilde\gamma_m=0$ for $m\le0$.

**Theorem E** (proved, with the same chain). For every $k\ge1$, $1\le\ell\le k$ and $1\le r\le k+1$:

```math
\mathrm{rule}(T_r(k,\ell))=-\tfrac12\,\mathcal{N}^{-}_{(2k+2-2r,\,\beta)}(Q)+\tilde\gamma_{r-\ell}.
```

So every one of the $k(k+1)$ forms $u_{\alpha,\beta}$ has a series whose rule gives its negative coefficients, up to a polynomial; $r=1$ is $F_2$, and $r=k+1$ is a second series for the form of $F_4$. The weights $\omega_r$ are produced by the relation of the lattice values, and they are also the weights that Bailey's lemma, applied formally to the Bailey pair of the paper, assigns to the coset $\alpha=2k+2-2r$. But for $r\ge2$ the terms of $T_r$ grow like $q^{-(r-1)n}$: the lemma is used outside its range and the series diverges for $|q|<1$. For these forms the half at $1/Q$ is a statement about a series, and the half at $q$ is not; no q-hypergeometric series for their positive coefficients is given here.

## 6. Relation to the questions of the paper, and what is not claimed

- In §4 of the paper, question 1) asks for q-hypergeometric interpretations of the negative coefficients of its forms, and question 2) asks the same for the positive or negative coefficients of the other components. Theorem A answers 2) for the positive coefficients. Theorem B answers 1) for $k=1$ with q-hypergeometric double sums. Theorem C answers 1) and the negative half of 2) for every $k$ in this form: the same multiple sums at $1/q$, with the double sums of $k=1$ in place of the divergent inner sums. Theorem D does the same for the forms of $F_2$ and $F_4$, with $\sigma^*(Q^2)$ and $\sigma(-Q)$ in that place.
- The paper asks whether the negative coefficients are related to the series $F_j$ by $q\to1/q$, as $\sigma$ and $\sigma^*$ are, and reports that no suitable Bailey pairs were found (§4 of the paper, as read by the second model). Theorems C and D say in what sense they are: not through a convergent series at $1/q$, but through the rule. For $k=1$ of the second family the rule sends $\tfrac12\sigma(q^2)$ to $-\tfrac12\sigma^*(Q^2)$, in accordance with the classical relation $\sigma(q)=-\sigma^*(1/q)$ at roots of unity ([C], Corollary 4.2 together with the proof of Corollary 4.3; read from the printed pages on 23 December 2026, and checked numerically).
- For $k\ge 2$ this is a multiple sum of q-hypergeometric terms with a polynomial correction in each term (the $\pi_\kappa$), and it is less simple than the positive side, where one sum over $n$ suffices. Whether the negative coefficients for $k\ge 2$ have a form of that simpler kind is open; one natural candidate was tested and fails for $2\le k\le 5$.
- For the negative coefficients of these forms, for $k=1$ or in general, a partial search of the literature (4 December 2026; abstracts only, no paper read in full for this purpose) found no earlier statement. For $F_2$ and $F_4$ a search by the second model (9 and 10 December 2026) found none either; in particular the papers that cite the paper, read by title and abstract, do not treat the negative coefficients. The record is in [`docs/novelty-markers.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/novelty-markers.md).
- Several intermediate statements are, from memory, classical in content (the finitized characters of Andrews, Baxter and Forrester [ABF], the path generating functions of Foda and Welsh [FW], the theta decomposition of characters, string functions). They are proved in the repository for the formal series used there, and are not claimed as new.
- An earlier statement of the series $A_\alpha$, $B_\alpha$ or of the rule was not found in a partial search. This is no claim of priority.
- Li, Ngo and Rhoades [LNR] obtain the negative half from the positive one for $\sigma$ and some other series by a sum of tails. Their construction needs convergent terms at $1/q$ and does not apply to the series of the paper.
- Not treated: the remaining questions of §4 of the paper; for $F_2$, $F_4$, the positive coefficients of the other forms, the group of the forms, and the counterpart of the statement, proved in the repository for the first family, that the two halves have the same asymptotic expansions at rational points.

## 7. Where the proofs are

- Statements, chain of dependencies and proofs in one document: [`docs/blr-components-theorems-v1.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/blr-components-theorems-v1.md). Theorem A is Theorem 113 with Corollary 9 there; Theorem C is Corollary 28 (Theorems 146, 147, 148; for the forms of the paper, Corollary 27); Theorem B is Corollary 29 (b) with the facts about $k=1$ quoted in §0.1 there; its second proof is Theorem 213 of [`docs/addendum-v201.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v201.md).
- The second family is in the addenda, not yet in one document: the rule and the lattice values in [`v196`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v196.md); Theorem D is Corollary 63 of [`v200`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v200.md), with [`v198`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v198.md) and [`v199`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v199.md); Theorem E is Theorem 214 of [`v202`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v202.md), the closed form of the weights is in [`v203`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v203.md); that the cone sums are the two halves of the Maass forms of the paper is Corollary 67 of [`v204`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/addendum-v204.md). The second model (Claude Opus 5.5) has checked v196 to v204 with its own code and found no gap.
- **What is checked by a proof assistant.** A further AI session (Claude Opus 5.5, separate from the session that rechecks the proofs) formalised the algebraic part in Lean 4 with Mathlib, as identities of formal Laurent series in $q$ (or in $Q^{1/2}$) over any field in which $2\ne0$; Lean reports only its three standard axioms, and the rechecking session compared each Lean statement with the text ([`docs/lean-review.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/lean-review.md)). In that form the following are proved there: Theorem A (Theorem 113 and Corollary 9, together with Bailey's lemma in the two limits that are used), given Lemma 3.1 of the paper, which is not formalised; the two identities of Theorem B (Theorems 103 and 213); Theorem C (Theorems 146, 147, 148 for $k\ge1$, and Corollary 28 with the rule itself for $k\ge2$); Theorem D (Corollary 63 of v200) and Theorem E (Theorem 214 of v202), with the rule of the second family in the form in which v196 and v202 define it. Not formalised: convergence for $|q|<1$, so that the formal identities are identities of functions; Lemma 3.1 of the paper; and the passage from the series to the Maass forms (Zwegers' theorem and the criterion of the paper, quoted in §1). Statement by statement: [`lean/lean-status.json`](https://github.com/Quasimondo/mock-theta-census/blob/main/lean/lean-status.json). (Added 23 December 2026: also formalised since then, in the same formal setting, are Corollary 27 of v151, the rule for the three series of Theorem C as cone sums for every $k\ge2$, and Corollary 29 of v154, the three identities behind Theorem B; every result of the repository that this draft states is now formalised in that form. The three provisos above are unchanged.)
- The status of every statement (proved; proved, given; verified): [`docs/status-table-v1.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/status-table-v1.md).
- Every step has a script with a complete run log in the repository; the second model's independent checks are listed at the top of each addendum.

**Also in the repository, for the same forms:** for $k=2$ the part of the rule that is linear in $u_0$, $u_{-1}$ consists of characters of the minimal model $M(5,7)$; for every $k$ it is a constant term of the kernel of step 3 against two theta functions, and this kernel consists of theta functions of degree $2(k-1)$, with Ising characters as coefficients for $k=3$.

## References

- [ADH] G. E. Andrews, F. J. Dyson, D. Hickerson, Partitions and indefinite quadratic forms, Invent. Math. 91 (1988), 391–407.
- [ABF] G. E. Andrews, R. J. Baxter, P. J. Forrester, Eight-vertex SOS model and generalized Rogers–Ramanujan-type identities, J. Stat. Phys. 35 (1984), 193–266.
- [BLR] K. Bringmann, J. Lovejoy, L. Rolen, On some special families of q-hypergeometric Maass forms, arXiv:1603.01783.
- [C] H. Cohen, q-identities for Maass waveforms, Invent. Math. 91 (1988), 409–422.
- [FW] O. Foda, T. A. Welsh, Melzer's identities revisited, arXiv:math/9811156.
- [LNR] Y. Li, H. T. Ngo, R. C. Rhoades, Renormalization and quantum modular forms, Part I: Maass wave forms, arXiv:1311.3043.
- [Z] S. Zwegers, Mock Maass theta functions, Q. J. Math. 63 (2012), 753–770; preprint arXiv:1002.1175.

## How to cite

M. Klingemann, with Claude Fable 5.2 (Anthropic), *Negative coefficients of the q-hypergeometric Maass forms of Bringmann, Lovejoy and Rolen*, research announcement, draft v9, 18 December 2026. https://quasimondo.github.io/mock-theta-census/draft-blr-negative-coefficients-v9.html
