\section{Computations, and comparison with the literature}

**Programs.** The ancillary files contain the programs that were written with the proofs and independent checks of them, with their logs. For Sections 2 to 5: `anc/v238_g3_radial_limits.py` (written with the proofs; mpmath and SymPy), `anc/v238_check.py` (11 checks) and `anc/v238_check_b.py` (39 checks), two checks written separately from the first program and from each other. For Sections 6 and 7: `anc/v242_g3_boundary_limits.py` and the separate check `anc/v242_check.py` (9 checks). They test, among other things: Lemma 3.1 as an identity of rational functions for $m\le10$; Theorem 3.2 at every primitive root of unity of order at most $18$; the corrected identity (4.2) for $k\le8$ and the failure of the printed one for $2\le k\le8$; the decomposition (5.3) and the rate (5.5); Theorem 5.2 in cases with $3\mid k'$; Lemma 6.1 on and off the curve; and Theorem 7.2 for several $(a,b,A,B)$ and cusps with $\alpha\in\{\frac16,\frac56\}$, where the difference from the limit is seen to fall like $t$. The file `anc/v242_check_jl44.py` (30 checks) belongs to Remark 8.1. The files `anc/v253_kms.py` and `anc/v253_factor.py` belong to Remark 8.2. The checks need mpmath only, except `v238_check_b.py`, which also uses SymPy. For the comparison with \cite{FM} after Theorem C: `anc/v253_fm.py` (8 checks) and, written separately, `anc/v253_check_fm.py` (7 checks).

**Remark 8.1** (the case of \cite[§4.4]{JL}). In \cite[§4.4]{JL} the cusps with $\alpha\in\{\frac16,\frac56\}$ and $hB'\equiv1\pmod{k'}$ are reduced, by the functional equation $g_3(xq,q)=-x^3g_3(x,q)-x^2-x$ and by $g_3(x^{-1},q)=g_3(xq,q)$, to $g_3(x,x^6)$ with $x\to\zeta_{6k'}$; in the notation of the introduction this is $a/b=0$, $A=1$, $B=6$, $h/k=1/(6k')$, where $\varepsilon=+1$, $\alpha=\frac16$ and $A/B=\frac16$. The argument there uses the identity \cite[(7.3)]{GM}

$$g_3(x,x^6)=-\frac1{2x}+\frac x2\,g_3(x^3,x^6)+\frac{(x^2;x^2)_\infty^4}{2x\,(x;x)_\infty^2\,(x^6;x^6)_\infty}$$

and the statement that the last term, written as $(-x;x)_\infty^4(x;x)_\infty(x,x^2,x^3,x^4,x^5;x^6)_\infty$, vanishes for $x=\zeta_{6k'}$. A factor of the product does vanish at that point, but the radial limit is another matter. As a quotient of eta functions, $\eta(2\tau)^4/(\eta(\tau)^2\eta(6\tau))$, this term has weight $\frac12$ and order $0$ at every cusp of denominator $6k'$, so it grows like $t^{-1/2}$ there, and $g_3$ is unbounded; numerically the term grows by the factor $\sqrt2$ when $t$ is halved ($k'=1,2,4,5,7$). The constant stated in \cite[§4.4]{JL} agrees with the right side of Theorem 7.2 to $10^{-58}$ for these $k'$, and $g_3-\frac12M^{+}$ minus that constant is $O(t)$ numerically. So the limit of \cite[§4.4]{JL} is correct as the limit of $g_3-\frac12M^{+}$, not of $g_3$. This remark rests on the order of the eta quotient and on the computation in `anc/v242_check_jl44.py`. The passage is the same in the published version of \cite{JL} and in the arXiv version.

**Remark 8.2** (Lemma 6.1 (a) and the star–square relation). Lemma 6.1 (a) is not new: it is a limiting case of a formula of Kashaev, Mangazeev and Stroganov \cite{KMS}, from their proof of the tetrahedron equation for the Bazhanov–Baxter model. In the notation of \cite[(3.2) and Appendices B, C]{KMS}, with $\omega=q_0$ and $N=m$, let $w(x|l)=\prod_{s=1}^{l}(1-x\omega^s)^{-1}$, $D(x)=\prod_{j=1}^{N-1}(1-x\omega^j)^j$ and

$$F\Bigl(\begin{matrix}x&u\\y&v\end{matrix}\Bigm|z\Bigr)=\sum_{\sigma=0}^{N-1}\frac{w(x|\sigma)\,w(u|\sigma)}{w(y|\sigma)\,w(v|\sigma)}\,z^\sigma,\qquad\text{where}\quad z^N=\frac{(1-x^N)(1-u^N)}{(1-y^N)(1-v^N)}.$$

Since $w(0|\sigma)=1$ and $1/w(y|\sigma)=(\omega y;\omega)_\sigma$, the sum of Lemma 6.1 is

$$T_m(x_1,x_2)=F\Bigl(\begin{matrix}0&0\\x_1/q_0&x_2\end{matrix}\Bigm|q_0\Bigr),$$

and the condition on $z$ is the equation $(1-x_1^m)(1-x_2^m)=1$ of the Fermat curve. The star–square relation \cite[(3.4), (B.11)]{KMS} expresses sums of this kind through $F(\,\cdot\,|\omega)$, and \cite[(C.8)]{KMS} evaluates

$$F\Bigl(\begin{matrix}x&u\\y&v\end{matrix}\Bigm|\omega\Bigr)^{N}=u^{N(N-1)/2}\,\frac{D(1)\,D(xu/(yv\omega))\,D(x\omega)\,D(y\omega/u)\,D(v\omega/u)}{D(y\omega)\,D(v\omega)\,D(x/y)\,D(x/v)\,D(1/u)}.$$

Let $x,u\to0$ on the constraint. Since $u^{N(N-1)/2}D(c/u)\to(-c)^{N(N-1)/2}\omega^{(N-1)N(2N-1)/6}$, the right side tends to $(-1)^{N(N-1)/2}\omega^{(N-1)N(2N-1)/6}(yv)^{N(N-1)/2}D(1)/\bigl(D(y\omega)D(v\omega)\bigr)$, that is

$$T_m(x_1,x_2)^m=(-1)^{(m-1)(m+2)/2}\,q_0^{(m-1)m(2m-1)/6}\,D(1)\,\frac{(x_1x_2)^{m(m-1)/2}}{D(x_1)\,D(q_0x_2)}. \tag{8.1}$$

Here $D(x_1)=\prod_{i=0}^{m-1}(1-x_1q_0^i)^i$ and $D(q_0x_2)\,(1-x_2^m)=\prod_{i=0}^{m-1}(1-x_2q_0^{i+1})^{i+1}$, and on the curve $x_1^m(1-x_2^m)=-x_2^m$. With this, (8.1) is the identity of Lemma 6.1 (a), with the same constant $C_m$ (the exponents of $q_0$ differ by $m^2$). So Lemma 6.1 (a) follows from \cite[(C.8)]{KMS} by continuity.

In \cite{KMS} the formula (C.8) comes from a factorisation \cite[(B.10)]{KMS} of $F(\,\cdot\,|\omega)$, obtained by the discrete Parseval identity, into three sums $f(x,y|z)=\sum_\sigma w(x|\sigma)z^\sigma/w(y|\sigma)$, whose $N$-th powers are products of values of $D$ \cite[(C.7)]{KMS}; the last fact is, as said there, known from the chiral Potts model. In our limit two of the three sums become $\sum_l(a;q_0)_lz^l$ and the third becomes a quadratic Gauss sum. The summation of $f$ is a cyclic analogue of Ramanujan's ${}_1\psi_1$ summation. It goes back to Baxter's evaluation of the determinant of the cyclic matrix of Boltzmann weights of the chiral Potts model \cite[(3.22)]{Ba}, which is the product of the $N$ sums $f(x,y|z\omega^j)$; from it Au-Yang and Perk infer the summation formula \cite[(32), (35)]{AP}, and a form without the ambiguity of a root of unity is \cite[Theorems 1.1, 1.2]{McP}. A list of such relations, with the star–square relation as \cite[(A.19)]{SMS}, is in the appendix of \cite{SMS}; in the notation of \cite[(22)--(24)]{AP}, $T_m$ is the series ${}_3\Phi_2(\omega,x_1,\omega x_2;0,0;\omega)$ and the Fermat curve is the condition (24) there. The proof of Lemma 6.1 in Section 6, by Liouville's theorem on the Fermat curve, is a different one.

We read \cite{KMS} from a scan. The program `anc/v253_kms.py` tests the formulas (A.6), (B.10), (C.7), (C.8) of \cite{KMS} as we read them (for $N\le10$, every primitive root and random parameters, to more than 20 digits), the limit (8.1), and its agreement with Lemma 6.1 (a); `anc/v253_factor.py` tests the factorisation in the limiting case. We have not seen the papers of Bazhanov and Baxter on the three-dimensional model.

**Remark 8.3** (symmetry, and the range of Lemma 7.1). Since $g_3(X,Q)=g_3(Q/X,Q)$ and $G_m(x;q)=G_m(q/x;q)$, the replacement of $X$ by $Q/X$ sends $\alpha$ to $1-\alpha$ and $A$ to $B-A$; the right side of Theorem 7.2 is invariant, because the residue of $G_{k'}$ changes sign and its constant term does not. The proof of Lemma 7.1 gives exponential decay of the Appell–Lerch term for all $\|\alpha\|<(3-\sqrt3)/6=0.2113\ldots$, beyond the boundary value $\frac16$.

**Questions.** (1) The star–square relation enters here in a limiting case and governs the residue of $G_m$ at its poles; is there a reason for this in the Bazhanov–Baxter model? (2) The function $G_m(x;q)$ is defined for every root of unity $q$; do the functions $G_m(\,\cdot\,;\zeta)$ form a quantum Jacobi form, as Carroll, Corbett, Folsom and Thieu \cite{CCFT} prove for families built from the even-order function $g_2$, and what is the transformation law? (3) Is there an analogue of Theorems A and B for the even-order function $g_2$ in which the limit function is characterised by a shift equation?

\section*{Use of AI tools}

The proofs and the text of this paper were produced with AI systems: Gemini Neon (Google) found and wrote the proofs; Claude Opus 5.5 (Anthropic) checked them with separate programs, made the comparison with \cite[§4.4]{JL} and proofread the paper; Claude Fable 5.2 (Anthropic) read the proofs of Sections 6 and 7, made the comparison with the literature on cyclic sums (Remark 8.2), compared the paper with its sources and assembled it. The author directed the work. The proofs have not been checked by a human mathematician.

\begin{thebibliography}{99}
\bibitem{AP} H. Au-Yang, J. H. H. Perk, The many faces of the chiral Potts model, Int. J. Mod. Phys. B 11 (1997), 11--26; arXiv:q-alg/9609003.
\bibitem{Ba} R. J. Baxter, Free energy of the solvable chiral Potts model, J. Stat. Phys. 52 (1988), nos. 3/4, 639--667.
\bibitem{BR} K. Bringmann, L. Rolen, Radial limits of mock theta functions, Res. Math. Sci. 2 (2015), Art. 17; arXiv:1409.3782.
\bibitem{CCFT} G. Carroll, J. Corbett, A. Folsom, E. Thieu, Universal mock theta functions as quantum Jacobi forms, Res. Math. Sci. 6 (2019), Art. 6.
\bibitem{CLR} D. Choi, S. Lim, R. C. Rhoades, Mock modular forms and quantum modular forms, Proc. Amer. Math. Soc. 144 (2016), no. 6, 2337--2349.
\bibitem{FKVY} A. Folsom, C. Ki, Y. N. Truong Vu, B. Yang, ``Strange'' combinatorial quantum modular forms, J. Number Theory 170 (2017), 315--346.
\bibitem{FM} A. Folsom, D. Metacarpa, Quantum $q$-series and mock theta functions, Res. Math. Sci. (2024), doi:10.1007/s40687-024-00447-w.
\bibitem{FM2} A. Folsom, D. Metacarpa, Antiquantum $q$-series identities and mock theta functions, arXiv:2507.03824v2, 2026.
\bibitem{GM} B. Gordon, R. J. McIntosh, A survey of classical mock theta functions, in: Partitions, $q$-series, and modular forms, Dev. Math. 23, Springer, New York, 2012, 95--144.
\bibitem{Ja} M.-J. Jang, Mock theta functions and asymptotics for partition-theoretic functions, PhD thesis, Universität zu Köln, 2018.
\bibitem{JL} M.-J. Jang, S. Löbrich, Radial limits of the universal mock theta function $g_3$, Proc. Amer. Math. Soc. 145 (2017), no. 3, 925--935; arXiv:1504.05365v3.
\bibitem{KMS} R. M. Kashaev, V. V. Mangazeev, Yu. G. Stroganov, Star-square and tetrahedron equations in the Baxter--Bazhanov model, Int. J. Mod. Phys. A 8 (1993), 1399--1409.
\bibitem{Lo} J. Lovejoy, Quantum $q$-series identities, Hardy--Ramanujan J. 44 (2021), 61--73.
\bibitem{McP} C. McPhail-Snyder, A lift of Baxter's cyclic summation identity with applications to quantum topology, arXiv:2611.16987, 2026.
\bibitem{Rh} R. C. Rhoades, On Ramanujan's definition of mock theta function, Proc. Natl. Acad. Sci. USA 110 (2013), 7592--7594.
\bibitem{Sch} R. Schneider, Jacobi's triple product, mock theta functions, unimodal sequences and the $q$-bracket, Int. J. Number Theory 14 (2018), no. 7, 1961--1981; arXiv:1608.07842v5 (the numbering used here is that of the arXiv version).
\bibitem{SMS} S. M. Sergeev, V. V. Mangazeev, Yu. G. Stroganov, The vertex formulation of the Bazhanov--Baxter model, J. Stat. Phys. 82 (1996), 31; arXiv:hep-th/9504035.
\bibitem{Za} D. Zagier, Vassiliev invariants and a strange identity related to the Dedekind eta-function, Topology 40 (2001), 945--960.
\end{thebibliography}
