\section{Computations, and comparison with the literature}

**Programs.** The ancillary files contain the programs that were written with the proofs and independent checks of them, with their logs. For Sections 2 to 5: `anc/v238_g3_radial_limits.py` (written with the proofs; mpmath and SymPy), `anc/v238_check.py` (11 checks) and `anc/v238_check_b.py` (39 checks), two checks written separately from the first program and from each other. For Sections 6 and 7: `anc/v242_g3_boundary_limits.py` and the separate check `anc/v242_check.py` (9 checks). They test, among other things: Lemma 3.1 as an identity of rational functions for $m\le10$; Theorem 3.2 at every primitive root of unity of order at most $18$; the corrected identity (4.2) for $k\le8$ and the failure of the printed one for $2\le k\le8$; the decomposition (5.3) and the rate (5.5); Theorem 5.2 in cases with $3\mid k'$; Lemma 6.1 on and off the curve; and Theorem 7.2 for several $(a,b,A,B)$ and cusps with $\alpha\in\{\frac16,\frac56\}$, where the difference from the limit is seen to fall like $t$. The file `anc/v242_check_jl44.py` (30 checks) belongs to Remark 8.1. The file `anc/v253_factor.py` belongs to Proposition 8.2 and Remark 8.3. The checks need mpmath only, except `v238_check_b.py`, which also uses SymPy.

**Remark 8.1** (the case of \cite[§4.4]{JL}). In \cite[§4.4]{JL} the cusps with $\alpha\in\{\frac16,\frac56\}$ and $hB'\equiv1\pmod{k'}$ are reduced, by the functional equation $g_3(xq,q)=-x^3g_3(x,q)-x^2-x$ and by $g_3(x^{-1},q)=g_3(xq,q)$, to $g_3(x,x^6)$ with $x\to\zeta_{6k'}$; in the notation of the introduction this is $a/b=0$, $A=1$, $B=6$, $h/k=1/(6k')$, where $\varepsilon=+1$, $\alpha=\frac16$ and $A/B=\frac16$. The argument there uses the identity \cite[(7.3)]{GM}

$$g_3(x,x^6)=-\frac1{2x}+\frac x2\,g_3(x^3,x^6)+\frac{(x^2;x^2)_\infty^4}{2x\,(x;x)_\infty^2\,(x^6;x^6)_\infty}$$

and the statement that the last term, written as $(-x;x)_\infty^4(x;x)_\infty(x,x^2,x^3,x^4,x^5;x^6)_\infty$, vanishes for $x=\zeta_{6k'}$. A factor of the product does vanish at that point, but the radial limit is another matter. As a quotient of eta functions, $\eta(2\tau)^4/(\eta(\tau)^2\eta(6\tau))$, this term has weight $\frac12$ and order $0$ at every cusp of denominator $6k'$, so it grows like $t^{-1/2}$ there, and $g_3$ is unbounded; numerically the term grows by the factor $\sqrt2$ when $t$ is halved ($k'=1,2,4,5,7$). The constant stated in \cite[§4.4]{JL} agrees with the right side of Theorem 7.2 to $10^{-58}$ for these $k'$, and $g_3-\frac12M^{+}$ minus that constant is $O(t)$ numerically. So the limit of \cite[§4.4]{JL} is correct as the limit of $g_3-\frac12M^{+}$, not of $g_3$. This remark rests on the order of the eta quotient and on the computation in `anc/v242_check_jl44.py`. The passage is the same in the published version of \cite{JL} and in the arXiv version.

**Proposition 8.2** (factorisation of $T_m$). *Let $q_0$ be a primitive $m$-th root of unity. For complex numbers $a,z$ with $z^m(1-a^m)=1$ put $s(a;z)=\sum_{l=0}^{m-1}(a;q_0)_l\,z^l$. Let $(x_1,x_2)\in(\mathbb{C}^\times)^2$ with $(1-x_1^m)(1-x_2^m)=1$, and let $\gamma$ be any number with $\gamma^m=1/(1-x_1^m)$. Then*

$$T_m(x_1,x_2)=\frac gm\;s(x_1;\gamma)\;s(q_0x_2;q_0/\gamma),\qquad g=\sum_{k=0}^{m-1}u^k\,q_0^{-k(k-1)/2},\qquad u=-\frac{q_0x_2}{x_1\gamma}. \tag{8.1}$$

*Here $u^m=(-1)^{m-1}$, and $g$ is a quadratic Gauss sum with $|g|^2=m$.*

*Proof.* (i) Let $z^m(1-a^m)=1$ and $a\ne0$. Since $(a;q_0)_{l+m}=(1-a^m)(a;q_0)_l$, the sequence $c_l=(a;q_0)_lz^l$ has period $m$, and $c_{l+1}=z(1-aq_0^l)c_l$. Summing over a period gives $s(a;z)=z\,s(a;z)-za\,s(a;q_0z)$, that is

$$s(a;q_0z)=\frac{z-1}{za}\,s(a;z),\qquad s(a;z/q_0)=\frac{za}{z-q_0}\,s(a;z).$$

(ii) For two sequences $A$, $B$ of period $m$ one has $\sum_{l<m}A_lB_l=\frac1m\sum_{k<m}\bigl(\sum_lA_lq_0^{kl}\bigr)\bigl(\sum_lB_lq_0^{-kl}\bigr)$. Take $A_l=(x_1;q_0)_l\gamma^l$ and $B_l=(q_0x_2;q_0)_l(q_0/\gamma)^l$; both have period $m$, because $\gamma^m(1-x_1^m)=1$ and $(q_0/\gamma)^m(1-x_2^m)=(1-x_1^m)(1-x_2^m)=1$, and $A_lB_l=q_0^l(x_1;q_0)_l(q_0x_2;q_0)_l$. Hence

$$T_m(x_1,x_2)=\frac1m\sum_{k=0}^{m-1}s(x_1;q_0^k\gamma)\;s(q_0x_2;q_0^{1-k}/\gamma).$$

(iii) By (i), applied $k$ times in each factor,

$$s(x_1;q_0^k\gamma)=s(x_1;\gamma)\prod_{j=0}^{k-1}\frac{q_0^j\gamma-1}{q_0^j\gamma x_1},\qquad s(q_0x_2;q_0^{1-k}/\gamma)=s(q_0x_2;q_0/\gamma)\prod_{j=0}^{k-1}\frac{q_0x_2}{1-q_0^j\gamma};$$

the denominators do not vanish, since $\gamma^m\ne1$. The product of the two factors with index $j$ is $-q_0x_2/(q_0^j\gamma x_1)=u\,q_0^{-j}$, so the $k$-th term of the sum is $s(x_1;\gamma)\,s(q_0x_2;q_0/\gamma)\,u^kq_0^{-k(k-1)/2}$. This is (8.1).

(iv) On the curve $1-x_2^m=1/(1-x_1^m)$, so $x_2^m(1-x_1^m)=-x_1^m$ and $u^m=(-1)^mx_2^m(1-x_1^m)/x_1^m=(-1)^{m-1}=q_0^{m(m-1)/2}$. Therefore $t_k=u^kq_0^{-k(k-1)/2}$ has period $m$ and modulus $1$, and $|g|^2=\sum_{d}u^dq_0^{-d(d-1)/2}\sum_kq_0^{-dk}=m$. \qed

**Remark 8.3** (Lemma 6.1, the star--square relation, and Baxter's summation formula). Lemma 6.1 (a) and Proposition 8.2 are degenerate cases of relations that are known in the theory of the chiral Potts model and of the Bazhanov--Baxter model. We describe this in the notation of Sergeev, Mangazeev and Stroganov \cite[Section 2 and Appendix]{SMS}, with $\omega=q_0$ and $N=m$. For a point $p=(x,y,z)$ of the Fermat curve $x^N+y^N=z^N$ they define $w(p|a)$ by $w(p|a)/w(p|0)=\prod_{s=1}^a y/(z-x\omega^s)$, so that $1/w(p|a)$ is, up to its normalisation, $(\omega x/z;\omega)_a\,(z/y)^a$, and they consider the sums

$${}_r\Psi_r=\frac1{\sqrt N}\sum_{\sigma\bmod N}\frac{w(p_1|m_1+\sigma)\cdots w(p_r|m_r+\sigma)}{w(p_1'|m_1'+\sigma)\cdots w(p_r'|m_r'+\sigma)}\,\omega^{n\sigma}.$$

A point with $x=0$ contributes only the $\sigma$-th power of a root of unity. So $T_m(x_1,x_2)$ is, up to normalisation, the series ${}_2\Psi_2$ with $n=0$ in which the two points of the numerator have $x=0$ and the two points of the denominator have $x/z=x_1/q_0$ and $x/z=x_2$; and the restriction \cite[(A.20)]{SMS} under which ${}_2\Psi_2$ can be summed becomes the equation $(1-x_1^m)(1-x_2^m)=1$ of the Fermat curve of Lemma 6.1. The summation formula is the "Star--Square" relation \cite[(A.19)]{SMS} (compare the title of \cite{KMS}, which we have not seen): the sum is a product of functions $w$. In the present case these are all at degenerate points and give a monomial, and the normalisations $w(p|0)=y^{(1-N)/2}\prod_{j=1}^{N-1}(1-\omega^{-j}x)^{j/N}$ (for $z=1$) of the two points of the denominator give the product in Lemma 6.1. So Lemma 6.1 (a) is the $m$-th power of the star--square relation in a degenerate case. We have not derived the constant $C_m$ from \cite[(A.19)]{SMS}, where the phases depend on the choice of branches; the proof in Section 6 is direct and determines it.

In \cite{SMS} the star--square relation is obtained from the discrete Parseval identity \cite[(A.11)]{SMS} and the summation formula for ${}_1\Psi_1$ \cite[(A.4)]{SMS}, a cyclic analogue of Ramanujan's ${}_1\psi_1$ summation. The latter is the summation formula that Au-Yang and Perk infer from the work of Baxter \cite{Ba} on the chiral Potts model \cite[(32), (35)]{AP}; forms without the ambiguity of a root of unity are \cite[Theorems 1.1, 1.2]{McP}. Proposition 8.2 is this derivation in the degenerate case, where the last sum is a Gauss sum; it is a case of the transformation \cite[(A.12)]{SMS}. In the notation of \cite[(22)--(24)]{AP}, $T_m(x_1,x_2)={}_3\Phi_2(\omega,x_1,\omega x_2;0,0;\omega)$ and $s(a;z)={}_2\Phi_1(\omega,a;0;z)$. Letting $\beta\to0$ in \cite[(32)]{AP} and taking the $m$-th power one finds, with $D_m=\prod_{j=1}^{m-1}(1-q_0^j)^j$,

$$s(a;z)^m=(-1)^{(m-1)(m+2)/2}\,q_0^{-(m-1)m(m+1)/3}\,D_m\,z^{-m(m-1)/2}\prod_{j=1}^{m-1}\Bigl(\frac{1-q_0^jz}{1-q_0^ja}\Bigr)^{j}. \tag{8.2}$$

Insert (8.2) for both factors of (8.1). Since $\prod_{j=1}^{m-1}(1-q_0^j\gamma)^j(1-q_0^{j+1}/\gamma)^j$ is a monomial in $\gamma$ times $(1-\gamma^m)^{m-1}$, and $1-\gamma^m=-x_1^m\gamma^m$, $1-x_2^m=\gamma^m$, a short computation shows that, given (8.2), Lemma 6.1 (a) is equivalent to

$$g^m=(-1)^{m(m+3)/2}\,q_0^{2(m-1)m(m+1)/3}\,\frac{m^m}{D_m}\,u^{m(m+1)/2}, \tag{8.3}$$

the evaluation of the $m$-th power of a quadratic Gauss sum. Two cautions: we took the limit in \cite[(32)]{AP} formally, and we have not seen \cite{Ba}, \cite{KMS} or the papers of Bazhanov and Baxter. The program `anc/v253_factor.py` tests (8.1), (8.2), (8.3) and Lemma 6.1 (a) to 25 digits for all $m\le12$, every primitive root $q_0$ and random points of the curve.

**Remark 8.4** (symmetry, and the range of Lemma 7.1). Since $g_3(X,Q)=g_3(Q/X,Q)$ and $G_m(x;q)=G_m(q/x;q)$, the replacement of $X$ by $Q/X$ sends $\alpha$ to $1-\alpha$ and $A$ to $B-A$; the right side of Theorem 7.2 is invariant, because the residue of $G_{k'}$ changes sign and its constant term does not. The proof of Lemma 7.1 gives exponential decay of the Appell--Lerch term for all $\|\alpha\|<(3-\sqrt3)/6=0.2113\ldots$, beyond the boundary value $\frac16$.

**Questions.** (1) Does the star--square relation in the degenerate case of Remark 8.3, where it governs the pole of $G_m$, have a meaning for the Bazhanov--Baxter model? (2) The function $G_m(x;q)$ is defined for every root of unity $q$; do the functions $G_m(\,\cdot\,;\zeta)$ form a quantum Jacobi form in the sense of Bringmann and Folsom, and what is its transformation law? (3) Is there an analogue of Theorems B and C for the even-order function $g_2$ in which the limit function is characterised by a shift equation?

\section*{Use of AI tools}

The proofs and the text of this paper were produced with AI systems: Gemini Neon (Google) found and wrote the proofs; Claude Opus 5.5 (Anthropic) checked them with separate programs and made the comparison with \cite[§4.4]{JL} and with the literature on cyclic sums; Claude Fable 5.2 (Anthropic) read the proofs of Sections 6 and 7, compared the paper with its sources and assembled it. The author directed the work. The proofs have not been checked by a human mathematician.

\begin{thebibliography}{99}
\bibitem{AP} H. Au-Yang, J. H. H. Perk, The many faces of the chiral Potts model, Int. J. Mod. Phys. B 11 (1997), 11--26; arXiv:q-alg/9609003.
\bibitem{Ba} R. J. Baxter, Free energy of the solvable chiral Potts model, J. Stat. Phys. 52 (1988), 639--667.
\bibitem{BR} K. Bringmann, L. Rolen, Radial limits of mock theta functions, Res. Math. Sci. 2 (2015), Art. 17; arXiv:1409.3782.
\bibitem{CLR} D. Choi, S. Lim, R. C. Rhoades, Mock modular forms and quantum modular forms, Proc. Amer. Math. Soc. 144 (2016), no. 6, 2337--2349.
\bibitem{GM} B. Gordon, R. J. McIntosh, A survey of classical mock theta functions, in: Partitions, $q$-series, and modular forms, Dev. Math. 23, Springer, New York, 2012, 95--144.
\bibitem{JL} M.-J. Jang, S. Löbrich, Radial limits of the universal mock theta function $g_3$, Proc. Amer. Math. Soc. 145 (2017), no. 3, 925--935; arXiv:1504.05365v3.
\bibitem{KMS} R. M. Kashaev, V. V. Mangazeev, Yu. G. Stroganov, Star-square and tetrahedron equations in the Baxter--Bazhanov model, Int. J. Mod. Phys. A 8 (1993), 1399--1409.
\bibitem{McP} C. McPhail-Snyder, A lift of Baxter's cyclic summation identity with applications to quantum topology, arXiv:2611.16987, 2026.
\bibitem{Rh} R. C. Rhoades, On Ramanujan's definition of mock theta function, Proc. Natl. Acad. Sci. USA 110 (2013), 7592--7594.
\bibitem{Sch} R. Schneider, Jacobi's triple product, mock theta functions, unimodal sequences and the $q$-bracket, Int. J. Number Theory 14 (2018), no. 7, 1961--1981; arXiv:1608.07842v5 (the numbering used here is that of the arXiv version).
\bibitem{SMS} S. M. Sergeev, V. V. Mangazeev, Yu. G. Stroganov, The vertex formulation of the Bazhanov--Baxter model, J. Stat. Phys. 82 (1996), 31; arXiv:hep-th/9504035.
\end{thebibliography}
