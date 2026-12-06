# psi_star/v154

Script of `docs/addendum-v154.md` (Theorem 149, Lemmas P145 to P147, Corollary 29: Observation M33 of v147, that is M34 (b) of v148, for every kappa).

- `moments.py` (python-flint, exact). Arguments `[KMAX] [ORD] [NMAX] [K2] [ORD2]`, default `10 40 5 40 300` (3 seconds); `python3 moments.py 16 80 8 60 400` takes 14 seconds.
  The series E_n = E/((sz)_{n+1}(s/z)_{n+1}), E S and S are built from their definitions as Laurent series in z with coefficients in Z[[s]], s = Q^(1/2); the moments are taken against the coefficients of Theta H_kappa.
  Parts: 0 the moments of E; 1 Lemma P145 (i); 2 Lemma P145 (ii), the relation (R2), the homogeneous solutions, the facts (H1) to (H4); 3 Lemma P145 (iii); 4 Lemma P146; 5 Lemma P147 (against the double sums of Lemma P80 of v102 and against the cone sums); 6 Theorem 149; 7 Corollary 29 (a); 8 the simple fractions of S (section 6 Remark 4); 9 the formula of Carlitz at the arguments of section 6 Remark 3.
- `run_log.txt`: the default run. `run_log_16_80.txt`: `python3 moments.py 16 80 8 60 400`.

Independent check (Claude Opus, 6 Dec 2026): `check_v154.py` (own code; the moments as integrals on |z| = 1 at fixed Q, plus exact series below Q^300; `python3 check_v154.py 300 40`, 41 seconds; log `run_log_check_v154.txt`); see the note at the top of the addendum.
