\section{Introduction}

**Notation.** $(a;q)_n=\prod_{i=0}^{n-1}(1-aq^i)$, $(a_1,\dots,a_r;q)_n=\prod_i(a_i;q)_n$, $j(x,q)=(x,q/x,q;q)_\infty$, $\zeta_m^h=e^{2\pi ih/m}$, $\{u\}=u-\lfloor u\rfloor$ and $\|u\|=\min(\{u\},1-\{u\})$. The universal mock theta function of odd order of Gordon and McIntosh \cite{GM} is

$$g_3(x,q)=\sum_{n\ge1}\frac{q^{n(n-1)}}{(x;q)_n\,(q/x;q)_n}\qquad(|q|<1).$$

Ramanujan's mock theta functions of odd order are specialisations of $g_3$ up to modular forms, and Ramanujan's observation that a mock theta function has finite limits at roots of unity after subtraction of a suitable modular form becomes, for $g_3$, the following question of Rhoades \cite{Rh}, stated as Question 1.2 in the paper \cite{JL} of Jang and Löbrich: for fixed integers $a,b,A,B$, is there a finite set of weakly holomorphic modular forms such that at every root of unity the function $g_3(\zeta_b^aq^A,q^B)$ minus one of them has a finite radial limit, and what are the limits? By \cite{JL} a positive answer follows from the work of Bringmann and Rolen \cite{BR} on the even-order function $g_2$; what was asked for is a direct answer with explicit forms and limits. Jang and Löbrich gave one in a range of cases (\cite[Theorems 2.2, 2.5, 2.6]{JL}) and left two families of cusps open (\cite[Remark 2.7 and §4.4]{JL}): those where $g_3$ diverges without a pole of a summand and $3\mid k'$, and those with $\alpha\in\{\frac16,\frac56\}$, of which they treat a subfamily; the notation is explained below. They also met an identity between two finite sums at roots of unity which they could not prove, and wrote: "We challenge the interested reader to find a proof for this identity" \cite[Conjecture 2.8]{JL}.

This paper answers the question at every root of unity, and proves that identity in a corrected form. Among the papers that cite \cite{JL} (as listed by Semantic Scholar in December 2026, read by title) we found none that does either. The nearest are two: Folsom and Metacarpa \cite{FM} treat the roots of unity where summands have poles, for $g_3(\zeta_b^a,q)$ (the case $A=0$, $B=1$ of \cite[Theorem 2.2]{JL}): they show that the limit there is a limit in $x$ of the truncated series, and they express it, and the values of $g_3$ where the series converges, by the Kontsevich–Zagier series; this touches Theorem C below and is compared with it after its statement. They consider neither the conjecture nor the cusps left open in \cite{JL}; and Carroll, Corbett, Folsom and Thieu \cite{CCFT} show that families built from $g_2$ are quantum Jacobi forms. The thesis of Löbrich (Cologne, 2017) does not treat $g_3$; the thesis of Jang \cite[Chapter II]{Ja} reproduces \cite{JL}, with the conjecture (Conjecture II.11 there) in the same printed form and the same cases left open.

**The setting.** Let $a,b,A,B$ be integers with $b,B>0$, $(a,b)=1$, and $B\nmid A$ if $b=1$. Let $h/k$ be a reduced fraction, $k'=k/(k,B)$, $B'=B/(k,B)$, and $q=\zeta_k^he^{-t}$ with $t>0$. Put

$$X=\zeta_b^aq^A,\qquad Q=q^B,\qquad X_0=\zeta_b^a\zeta_k^{hA},\qquad Q_0=\zeta_{k'}^{hB'},\qquad \alpha=\Bigl\{k'\Bigl(\frac ab+\frac{Ah}k\Bigr)\Bigr\},$$

so that $Q_0$ is a primitive $k'$-th root of unity and $X_0^{k'}=e^{2\pi i\alpha}$. For $\varepsilon=\pm1$ let

$$M^{\varepsilon}_{a,b,A,B}(q)=\frac{(Q;Q)_\infty^2\;j(\varepsilon q^{B/2},Q)^2}{X\;j(\varepsilon Xq^{B/2},Q)^2\;j(X,Q)},$$

two weakly holomorphic modular forms of weight $\frac12$ that do not depend on $h/k$.

**The limit function.** For $m\ge1$ and a primitive $m$-th root of unity $q$ let

$$G_m(x;q)=\frac1{1+x^{3m}}\sum_{j=1}^m(-1)^jx^{3j-2}q^{-(3j+1)j/2}\,(q^j+x).$$

This is a rational function of $x$ whose only poles in $\mathbb{C}^\times$ are simple poles at the points where $x^m$ is a primitive sixth root of unity; it is described further in Theorem C below. The radial limits are values of it.

**Theorem A** (Theorem 5.2, with \cite[Theorem 2.5]{JL}). *Let $\varepsilon=(-1)^{hB'-1}$. If $\|\alpha\|<\frac16$, then*

$$\lim_{t\to0^+}\Bigl(g_3(\zeta_b^aq^A,q^B)-M^{\varepsilon}_{a,b,A,B}(q)\Bigr)=G_{k'}(X_0;Q_0),$$

*and if $\frac16<\alpha<\frac56$, then $\lim_{t\to0^+}g_3(\zeta_b^aq^A,q^B)=G_{k'}(X_0;Q_0)$.*

The second statement is \cite[Theorem 2.5]{JL} together with Theorem C. The first statement contains the case $\alpha=0$ of \cite[Theorem 2.2]{JL}, is compared with \cite[Theorem 2.6]{JL} in Section 5, and includes the case $3\mid k'$, $\alpha\ne0$, which was open.

**Theorem B** (Theorem 7.2). *If $\|\alpha\|=\frac16$, then $X_0$ is a simple pole of $G_{k'}(x;Q_0)$, and*

$$\lim_{t\to0^+}\Bigl(g_3(\zeta_b^aq^A,q^B)-\tfrac12M^{\varepsilon}_{a,b,A,B}(q)\Bigr)=\bigl[u^0\bigr]\Bigl(e^{3(\frac12-\frac AB)u}\,G_{k'}(X_0e^u;Q_0)\Bigr),$$

*the constant term of the Laurent expansion at $u=0$.*

That $X_0$ is a pole of $G_{k'}(x;Q_0)$ and not a removable point follows from Lemma 6.1 (a): by the proof of (6.2) the residue is a nonzero multiple of $T_{k'}(X_0,X_0^{-1})$, and this sum does not vanish, because the right side of Lemma 6.1 (a) does not ($|C_{k'}|=k'^{k'/2}$).

So at every root of unity one of the five forms $0$, $M^{\pm}$, $\frac12M^{\pm}$ has to be subtracted (Corollary 7.3). In the boundary case both $g_3$ and $M^\varepsilon$ grow like $t^{-1/2}$, in the ratio $1:2$. The proof of Theorem B uses a product formula for the cyclic sum $\sum_{r<m}q_0^r(x_1;q_0)_r(q_0x_2;q_0)_r$ on the Fermat curve $x_1^{-m}+x_2^{-m}=1$ (Lemma 6.1). This formula is not new: it is a limiting case of the star–square relation of Kashaev, Mangazeev and Stroganov for the Bazhanov–Baxter model \cite[(3.4), (C.8)]{KMS}, which rests on Baxter's cyclic summation formula for the chiral Potts model (Remark 8.2). We give a direct proof.

**Relation to \cite[§4.4]{JL}.** In \cite[§4.4]{JL} the subfamily $hB'\equiv1\pmod{k'}$ of the boundary case is treated: it is reduced by the functional equation of $g_3$ to $g_3(x,x^6)$ at $x\to\zeta_{6k'}$, an identity of Gordon and McIntosh for $g_3(x,x^6)$ is used, and it is stated that there $g_3$ itself has a radial limit. We find that this needs a correction: the eta quotient in that identity does not vanish at these cusps but grows like $t^{-1/2}$, so $g_3$ is unbounded. The constant given in \cite[§4.4]{JL} is nevertheless the limit of Theorem B, after the subtraction of $\frac12M^\varepsilon$. See Remark 8.1.

**The limit function and the conjecture.** The finite expressions that occur as radial limits in \cite{JL} and in the work of Schneider \cite{Sch} are all equal to $G_m$, and $G_m$ is characterised by the functional equation of $g_3$.

**Theorem C** (Lemma 2.1, Theorem 3.2). *$G_m(x;q)$ is the unique rational function $f$ of $x$ with $f(xq)+x^3f(x)+x^2+x=0$. It is equal to each of the following three expressions, with $\Delta_m(x)=(1-x^m)(1-x^{-m})$:*

$$-\frac1x+\frac{1}{x^2(1-\Delta_m(x))}\sum_{j=1}^m(q/x;q)_{j-1}(x;q)_j\,q^j,\qquad \frac{1}{1-\Delta_m(x)^{-1}}\sum_{j=1}^m\frac{q^{j(j-1)}}{(x,q/x;q)_j},\qquad \frac{1}{1-x^m-x^{-m}}\sum_{n=0}^{m-1}q^n(x;q)_n(q/x;q)_n.$$

*Its only poles in $\mathbb{C}^\times$ are simple poles at the points where $x^m$ is a primitive sixth root of unity.*

The first expression at $x^m=1$ is the limit in \cite[Theorem 2.2]{JL}, the second is the limit of \cite[Theorem 2.5]{JL}, and the third is the finite formula of Schneider \cite[Theorem 6]{Sch}, who obtains it from the second \cite[(35)--(37)]{Sch}. Folsom and Metacarpa \cite[Proposition 3.1]{FM} give the second expression, for $x$ in an open set, as a truncated Kontsevich–Zagier series; in the present notation this is a fourth expression for the same function,

$$G_m(x;q)=-\frac1x-\frac{x^{-m-2}(1-x)}{1-x^m-x^{-m}}\sum_{n=0}^{m-1}x^{n+1}(x/q;1/q)_n$$

(the two sides were compared numerically for $m\le12$, `anc/v253_fm.py`). With it, the equalities among the three expressions of Theorem C, for general $x$, are consequences of one polynomial identity of Lovejoy for a primitive $m$-th root of unity $q$ \cite[(2.3)]{Lo} (quoted in \cite[(2.11)]{FM2}):

$$\sum_{n=0}^{m-1}(b;q)_nz^n=b^{m-1}\sum_{n=0}^{m-1}(b;q)_n(q/z;q)_n\,(z/b)^nq^{-n^2-n}.$$

After $q\mapsto1/q$, the case $b=x/q$, $z=x$ turns the sum in the fourth expression into the sum in the first; this case is the polynomial identity of Folsom, Ki, Vu and Yang \cite[Theorem 1.2]{FKVY} (see also \cite[(1.18)]{Lo}). The case $b=z=1/x$ turns the sum in the third into the truncated sum in the second \cite[(3.2)]{FM}. So the equalities among these expressions are not new.

The closed formula can be reached from known identities as well. The identity

$$(1-x)\sum_{n\ge0}x^n(xq;q)_n=\sum_{n\ge0}(-1)^nx^{3n}q^{n(3n+1)/2}\,(1-x^2q^{2n+1}),$$

due to Zagier \cite{Za} (we take it from \cite[(3.6), (3.7)]{FKVY}, where the right-hand side is written $\sum_{n\ge1}\left(\frac{12}{n}\right)x^{(n-1)/2}q^{(n^2-1)/24}$), is an identity of power series in $x$ whose coefficients are polynomials in $q$; hence it holds at every root of unity $q$ for $|x|$ small enough that both sides converge, and then, after the summation in blocks, as an identity of rational functions of $x$. At a primitive $m$-th root of unity both sides are geometric in blocks of $m$ terms, with ratios $x^m(1-x^m)$ (as in \cite[Proposition 2.1]{FKVY}) and $-x^{3m}$. This gives the sum in the fourth expression in closed form, and the fourth expression becomes $G_m$. With the identity of \cite{FKVY} the same computation gives the identity of \cite[Conjecture 2.8]{JL} in a few lines. All these steps were checked numerically (`anc/v253_fm.py`). We found this route only after Sections 2 to 4 were written; the proof given there, through the shift equation, does not use these identities. We did not have \cite{Za} at hand and cite it through \cite{FKVY}. We have not found the closed formula for $G_m$, or a proof of the identity of \cite[Conjecture 2.8]{JL}, stated in the literature (in particular not in \cite{FKVY}, \cite{Lo}, \cite{FM} or \cite{FM2}); this statement, and the characterisation of $G_m$ by the shift equation, is what Theorem C adds. The identity of \cite[Conjecture 2.8]{JL} is the equality of $G_{3k}$ with the first expression at $x^{3k}=1$ (Corollary 4.1). As printed in \cite{JL} (and in \cite[Conjecture II.11]{Ja}) it has $q$ where $q^j$ is meant, and in that form it holds for $k=1$ only; with $q^j$ it holds for all $k$.

**Organisation and status.** The sections follow the logical order, which is not the order of the theorems above. Sections 2 to 4 are algebraic: they establish the properties of $G_m$ that the later sections use, and they prove Theorem C and the conjecture. Section 5 proves the first part of Theorem A, starting from an identity in the proof of \cite[Lemma 3.6]{JL}. Sections 6 and 7 prove Theorem B. All proofs are complete in the text, given the results of \cite{JL} that are quoted. Section 8 describes the computations that accompany the proofs, and what was and was not compared with the literature. The passages of \cite{JL} that we quote or discuss (Question 1.2, Theorems 2.2, 2.5, 2.6, Remark 2.7, Conjecture 2.8, Lemma 3.6, equation (7) and §4.4) read the same in the published version and in version 3 on the arXiv; the numbering is the same.
