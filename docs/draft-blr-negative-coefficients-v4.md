# Negative coefficients of the q-hypergeometric Maass forms of Bringmann, Lovejoy and Rolen

**Research announcement. Draft v4, 6 December 2026.** (Since v3 the case k = 1 is a theorem of its own, Theorem B, with the two double sums written out, and the theorem for every k is Theorem C; v4 cites the record of the literature search for k = 1.)

Mario Klingemann (direction), with AI models: the proofs were written mainly by Claude (Anthropic), with contributions from other models that are named in the repository; they were checked numerically by a second model (Claude Opus) with its own code, and read in part by a third (ChatGPT).

**Status of this draft.** Every proof behind this announcement was written by an AI model. None has been verified by a mathematician. "Proved" below means that a complete argument is written in the repository; it does not mean refereed. The search of the literature is partial, and nothing here is a claim of priority. Corrections are welcome: [github.com/Quasimondo/mock-theta-census](https://github.com/Quasimondo/mock-theta-census).

**Keywords.** q-hypergeometric series, Maass forms, mock theta functions, quantum modular forms, Bailey pairs, indefinite theta series, Hecke-type double sums, q-Hermite polynomials, Virasoro minimal models, finitized characters, lattice values, q-series at 1/q.

---

## Abstract

K. Bringmann, J. Lovejoy and L. Rolen (*On some special families of q-hypergeometric Maass forms*, arXiv:1603.01783) attach vector-valued Maass forms of eigenvalue 1/4 to two families of q-hypergeometric series $F_1(k,\ell;q)$ and $F_3(k,\ell;q)$, which give the positive coefficients of $2k$ of the $k(k+1)$ components. They ask for q-hypergeometric interpretations of the negative coefficients, and of the coefficients of the other components.

We announce three results.

1. Every one of the $k(k+1)$ components has two q-hypergeometric series, $A_\alpha$ and $B_\alpha$, for its positive coefficients. They are the series $F_3$ and $F_1$ with one more Laurent polynomial in $q^n$ in the summand.
2. For $k=1$ the negative coefficients of both forms of the paper are q-hypergeometric double sums.
3. For every $k$ the negative coefficients of every component are obtained from the same series read at $q=1/Q$: sum over the last index first, and replace the divergent sums that appear by the two double sums of $k=1$ and the three-term relation between them ("the rule"). This holds for all $2k(k+1)$ series, with the same correction polynomial as on the positive side, read at $1/Q$.

The proof of 3 uses no identity of Rogers–Ramanujan or Andrews–Gordon type. It runs through finitized characters of the minimal models $M(k,k+1)$, the orthogonality of the continuous q-Hermite polynomials, and a folding of a double sum onto a cone.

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

By a theorem of Zwegers and the criterion of the paper, $q^{c}\mathcal{N}^{+}$ and $Q^{-c}\mathcal{N}^{-}$ are the series of positive and of negative coefficients of one Maass form $u_{\alpha,\beta}$ of eigenvalue 1/4, and the vector of the $u_{\alpha,\beta}$ transforms under $\tau\to-1/\tau$ by an explicit matrix of cosines. The forms of the paper are $\alpha=2k+1$, where $\mathcal{N}^{+}=F_1(k,\ell;q)$, and $\alpha=1$, where $\mathcal{N}^{+}=-F_3(k,\ell;q)$.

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

The series $A_\alpha$, $B_\alpha$ do not converge for $|q|>1$. At $q=1/Q$ their summands are $Q^{-n(n+1)}(Q)_n$, respectively $Q^{-n^2}(Q)_{n-1}$, times a Laurent polynomial in $Q^n$. Formally, the sums $s_j=\sum_{n\ge 0}Q^{jn}\,Q^{-n(n+1)}(Q)_n$ satisfy $s_j=1-Q^{j-1}s_{j-1}+Q^{j-2}s_{j-2}$.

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

So for $k=1$ the negative coefficients are q-hypergeometric double sums. Two more forms from the repository: $u_0=\tfrac12\,(Q)_\infty\sum_{a,b\ge 1}Q^{ab}/(Q)_{a+b-1}$, and for every $\kappa\ge 0$

```math
\begin{aligned}
2\,u_{-\kappa}&=Q^{\kappa}\sum_{l\ge 0}(Q)_l\,Q^{l+1}\,H_{\kappa+l}(1)-\pi_\kappa,\\
H_m(1)&=\sum_{i+j=m}\frac{(Q)_m}{(Q)_i\,(Q)_j},
\end{aligned}
```

with polynomials $\pi_\kappa$ in $Q$ given by $\pi_0=0$, $\pi_1=Q$ and $\pi_{\kappa+2}=Q^{\kappa+2}\pi_\kappa+Q\,\pi_{\kappa+1}+Q^{\kappa+2}\big(1+\sum_m\genfrac{[}{]}{0pt}{}{\kappa}{m}Q^m\big)$.

**The rule.** For a series $S$ among the $A_\alpha$, $B_\alpha$, write its summand at $q=1/Q$, sum over $n$ first, and put, for all $j\in\mathbb{Z}$,

```math
\begin{aligned}
\sum_{n\ge 0}Q^{jn}\,Q^{-n(n+1)}(Q)_n&:=u_j,\\
\sum_{n\ge 1}Q^{jn}\,Q^{-n^2}(Q)_{n-1}&:=Q^{j-1}u_{j-1}.
\end{aligned}
```

$\operatorname{rule}(S)$ is the resulting sum over the remaining indices $n_1,\dots,n_{k-1}$. It is a summable family of power series in $Q$ (proved for every $k$).

**Theorem C** (proved; the chain of dependencies is in §0.3 of the document named in §6). For every $k\ge 1$, every $\ell$ and every odd $1\le\alpha\le 2k+1$, with $d$, $e$ as in Theorem A:

```math
\begin{aligned}
\operatorname{rule}(A_\alpha(k,\ell))&=+\mathcal{N}^{-}_{(\alpha,\beta)}(Q)-\sum_{i=1}^{d-1}Q^{i(d-i)},\\
\operatorname{rule}(B_\alpha(k,\ell))&=-\mathcal{N}^{-}_{(\alpha,\beta)}(Q)+\sum_{i=0}^{e}Q^{i(e-i)}.
\end{aligned}
```

In particular $\operatorname{rule}(F_1(k,\ell))=-\mathcal{N}^{-}_{(2k+1,\beta)}$ and $\operatorname{rule}(F_3(k,\ell))=+\mathcal{N}^{-}_{(1,\beta)}$: for the forms of the paper, the series of positive coefficients, read at $1/q$ through the rule, is minus the series of negative coefficients.

So the pair (series, rule of the series) is $(\mp\mathcal{N}^{+},\pm\mathcal{N}^{-})$, up to one Laurent polynomial read at $q$ and at $1/q$. The input is the two double sums of $k=1$; the theorem says that these two suffice for all $2k(k+1)$ series of every $k$. For $k=1$ itself the statement is Theorem B and the three-term relation.

**Before the proof,** the statement was a conjecture verified as an identity of exact power series for all 38 components with $k=2,3,4$ and both series each: 76 identities, to $Q^{300}$ for $k=2,3$ and to $Q^{100}$ for $k=4$.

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
5. **Folding.** The quadrant $a,b\ge 0$ folds along $a=b$ onto the cone $|X|\le|Y|$. This gives the theorem for $F_1$, $A_3$ and $F_3$, which have no correction polynomial.
6. **The other components.** At $q=1/Q$ the weights $\varphi_\alpha$, $\psi_m$ satisfy recurrences that turn them into Chebyshev polynomials acting on the rows of step 1. The correction polynomials arise in this step.

## 5. Relation to the questions of the paper, and what is not claimed

- In §4 of the paper, question 1) asks for q-hypergeometric interpretations of the negative coefficients of its forms, and question 2) asks the same for the positive or negative coefficients of the other components. Theorem A answers 2) for the positive coefficients. Theorem B answers 1) for $k=1$ with q-hypergeometric double sums. Theorem C answers 1) and the negative half of 2) for every $k$ in this form: the same multiple sums at $1/q$, with the double sums of $k=1$ in place of the divergent inner sums.
- For $k\ge 2$ this is a multiple sum of q-hypergeometric terms with a polynomial correction in each term (the $\pi_\kappa$), and it is less simple than the positive side, where one sum over $n$ suffices. Whether the negative coefficients for $k\ge 2$ have a form of that simpler kind is open; one natural candidate was tested and fails for $2\le k\le 5$.
- For the negative coefficients of these forms, for $k=1$ or in general, a partial search of the literature (4 December 2026; abstracts only, no paper read in full for this purpose) found no earlier statement. The record is in [`docs/novelty-markers.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/novelty-markers.md).
- Several intermediate statements are, from memory, classical in content (path generating functions of Foda and Welsh, the theta decomposition of characters, string functions). They are proved in the repository for the formal series used there, and are not claimed as new.
- An earlier statement of the series $A_\alpha$, $B_\alpha$ or of the rule was not found in a partial search. This is no claim of priority.
- The remaining questions of §4 of the paper, and its second family $F_2$, $F_4$, are not treated.

## 6. Where the proofs are

- Statements, chain of dependencies and proofs in one document: [`docs/blr-components-theorems-v1.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/blr-components-theorems-v1.md). Theorem A is Theorem 113 with Corollary 9 there; Theorem C is Corollary 28 (Theorems 146, 147, 148; for the forms of the paper, Corollary 27); Theorem B is Corollary 29 (b) with the facts about $k=1$ quoted in §0.1 there.
- The status of every statement (proved; proved, given; verified): [`docs/status-table-v1.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/status-table-v1.md).
- Every step has a script with a complete run log in the repository; the second model's independent checks are listed at the top of each addendum.

**Also in the repository, for the same forms:** for $k=2$ the part of the rule that is linear in $u_0$, $u_{-1}$ consists of characters of the minimal model $M(5,7)$; for every $k$ it is a constant term of the kernel of step 3 against two theta functions, and this kernel consists of theta functions of degree $2(k-1)$, with Ising characters as coefficients for $k=3$ (the last two statements are of 6 December 2026 and not yet checked by the second model).

## How to cite

M. Klingemann, with Claude (Anthropic), *Negative coefficients of the q-hypergeometric Maass forms of Bringmann, Lovejoy and Rolen*, research announcement, draft v4, 6 December 2026. https://quasimondo.github.io/mock-theta-census/draft-blr-negative-coefficients-v4.html
