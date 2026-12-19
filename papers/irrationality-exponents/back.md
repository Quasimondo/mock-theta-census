\section{Computations}

The ancillary files contain, for each of the three groups of results (Sections 2 and 3; Section 4; Section 5), two programs that share no code: the one written together with the proofs, and a second one written separately for checking.

- `anc/v239_cyclotomic_irrationality.py`, `anc/v239_check.py`: Sections 2 and 3.
- `anc/v240_mock_theta_irrationality.py`, `anc/v240_check.py`: Section 4.
- `anc/v243_opt_and_third_order.py`, `anc/v243_check.py`: Section 5.

The corresponding `.log` files are their outputs. The programs and logs use the labels of the project repository, \url{https://github.com/Quasimondo/mock-theta-census}, where these results were first written down; they correspond to the labels of this paper as follows: Lemmas P320, P321, P322, P323, P324, P328 are Lemmas 2.1, 2.2, 3.1, 4.1, 4.4, 5.1; Theorems 252, 253, 255, 256, 261, 262 are Theorems 2.3, 2.4, 4.2, 4.3, 5.2, 5.3; Theorems 254 and 257 are Propositions 3.2 and 4.5; Corollary 105 is Corollary 5.4. The programs use exact integer polynomial arithmetic (python-flint), exact rational arithmetic and multiprecision floating point (mpmath); the first programs also use sympy. They test: the Padé identities of Lemmas 2.1, 4.1 and 5.1 as exact identities for small $M$; every divisibility claimed in Lemmas 2.2, 3.1, 4.1, 4.4 and 5.1 in the actual polynomials $B_{M,k}$, $A_{M,k}$ (for Lemma 5.1(c) up to $M=24$, where the bound is attained, so it cannot be raised in general, and where a control with the same $c$ but without the resonance condition loses the factor); the identity $B\xi-A=W\!R$ and the sizes of both sides at $b=2,3$, for the functions of Section 5 also at $b=-2,-3$, and for the other families the size of $B\xi-A$ at $b=-2,-3$; the degree constants $C$ of Table 1 by direct summation; and the minimisation over $\kappa$ of Theorem 5.2 on a grid, with the degrees computed by summation and not from the closed formulas.

At finite $M$ the exponents $\log|q_M|/(-\log|q_M\xi-p_M|)+1$ computed from the approximants agree with those predicted from the degrees, the orders and $\log|g_M(b)|$ at the same $M$; they mostly lie below the bounds and rise slowly toward them. At $M=24$ they are about $2.9$ for $f$, $2.95$ for $\omega$, $3.0$ to $3.1$ for $\chi$ and $3.1$ for $\rho$.

\section{Remarks and open questions}

**Remark 7.1 (on the optimal number of iterations).** In Theorem 5.2 the function $C(\kappa)$ is the degree of the cyclotomic divisor that is proved, not of the greatest common divisor of $B_{M,k}$ and $A_{M,k}$. So Theorem 5.2 shows that no other $\kappa$ improves the bound that these proved divisors give; it does not exclude a larger common factor at another $\kappa$. In the computations of Section 6 the proved divisor is the full common divisor in $\mathbb{Z}[q]$ for $f$, $\omega$, $\chi$, $\rho$ ($M=6,12,18,24$), and for Euler's product and $\sigma^*$ (at the values of $M$ tested, up to $30$ and $24$), while for $W_2$ at $M=12$ the full common divisor has degree larger by $17$ for each $k=9,\dots,14$.

**Questions.** (1) Are the divisors of Sections 2 to 5 asymptotically the full common divisors? If so, these approximants cannot give better bounds. (2) Extend the bounds to $q=a/b$ and to algebraic $q$, as in \cite{MV}. (3) The second-order mock theta functions and Ramanujan's fifth-order functions are not values of $G_a$, $H_u$ or $F_c$; find approximants for them. (4) Prove $\mu=2$, or any lower bound above $2$, for one of the numbers of Theorems 1.1 to 1.4. (5) Hermite--Padé versions, as asked in \cite[Remark 5.7]{K1}. (6) Extend Theorem 1.1 to $\prod_{n\ge1}(1-tb^{-n})$ with rational $t\ne1$, where the bound $7/3$ of \cite{Bu} is the best we know; the identity $(q;q)_\infty=1-qG_0(q;q)$ used here is special to $t=1$.

\section*{Use of AI tools}

The proofs and the text of this paper were produced with AI systems (Gemini Neon, Google; Claude Fable 5.2 and Claude Opus 5.5, Anthropic), which also carried out the literature search and the computations of Section 6. The author directed the project and is responsible for the content.

\begin{thebibliography}{99}
\bibitem{ADH} G. E. Andrews, F. J. Dyson, D. Hickerson, Partitions and indefinite quadratic forms, Invent. Math. 91 (1988), 391--407.
\bibitem{Bu} P. Bundschuh, Ein Satz über ganze Funktionen und Irrationalitätsaussagen, Invent. Math. 9 (1969/70), 175--184.
\bibitem{Bu2} P. Bundschuh, Versch\"arfung eines arithmetischen Satzes von Tschakaloff, Portugaliae Math. 33 (1974), 1--17.
\bibitem{BS} P. Bundschuh, I. Shiokawa, A measure for the linear independence of certain numbers, Results Math. 7 (1984), 130--144.
\bibitem{Co} H. Cohen, $q$-identities for Maass waveforms, Invent. Math. 91 (1988), 409--422.
\bibitem{CFLZ} D. Corson, D. Favero, K. Liesinger, S. Zubairy, Characters and $q$-series in $\mathbb{Q}(\sqrt2)$, J. Number Theory 107 (2004), 392--405.
\bibitem{Fi} N. J. Fine, Basic hypergeometric series and applications, Math. Surveys Monogr. 27, Amer. Math. Soc., 1988.
\bibitem{KY} J. Koizumi, A. Yokoi, Apéry-type approximations and irrationality measures for certain $q$-series, arXiv:2608.26918, 2026.
\bibitem{K1} S. Krisman, Cyclotomic content of $q$-Padé approximants and the irrationality exponents of Ramanujan's $\sigma(1/b)$ and of the mock theta value $f(1/b)$, Hexagon 2612.01216, 2026.
\bibitem{K2} S. Krisman, Cyclotomic content of Tschakaloff--Padé approximants and the irrationality exponents of $\theta_3(1/b)$, $\theta_4(1/b)$, $\psi(1/x)$, Hexagon 2612.01210, 2026.
\bibitem{LL} L. Leinonen, M. Leinonen, On restricted approximation measures of Jacobi's triple product, Ramanujan J. 63 (2024), 1--12.
\bibitem{LLM} L. Leinonen, M. Leinonen, T. Matala-aho, On approximation measures of $q$-exponential function, arXiv:1412.4115, 2014.
\bibitem{LNR} Y. Li, H. T. Ngo, R. C. Rhoades, Renormalization and quantum modular forms, Part I: Maass wave forms, arXiv:1311.3043, 2013.
\bibitem{MV} T. Matala-aho, K. Väänänen, On Diophantine approximations of mock theta functions of third order, Ramanujan J. 4 (2000), 13--28.
\bibitem{Mi} A. B. Mingarelli, On the irrationality of Ramanujan's mock theta functions and other $q$-series at an infinite number of points, arXiv:0712.4002, 2007.
\bibitem{Wa} G. N. Watson, The final problem: an account of the mock theta functions, J. London Math. Soc. 11 (1936), 55--80.
\bibitem{Zu} W. Zudilin, An elementary proof of the irrationality of Tschakaloff series, arXiv:math/0506086, 2005.
\end{thebibliography}
