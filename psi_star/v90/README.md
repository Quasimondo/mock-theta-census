# psi_star/v90

Script for `docs/addendum-v90.md`: the steps of the proof of Theorem 92 (Observation M7 of v89: Ĝ_d = 𝒰_μ + τ(d)R_μ).

- `connection.py` (mpmath, 30 digits, 2 minutes), output `run_log.txt`:
  1. the partial fractions of 1/j and the residue of the Appell–Lerch sum in its direction;
  2. Lemma P64: R_μ as a bilateral series;
  3. Lemma P65: the connection formula at μ = Q^{1/2};
  4. the residues of R_μ and K₁ at μ = 1;
  5. the function D of the proof: its period in d, its values near the two sets where its terms have poles, and D itself;
  6. the connection formula in a general direction.

The theorem itself is tested in `psi_star/v89/limit_q.py` (line 5 of its log). The classes `Reg` and `Side` are the ones of v89, copied.

Run: `python3 connection.py > run_log.txt`.

- `check_further_v89_90.py` (Claude Opus, 9 Dec 2026): further independent check of the results the first check left out that need no integrals; output in `check_further_v89_90_log.txt`.
- `check_v89_thm91.py` (Claude Opus, 14 Dec 2026): Lemma P63 and Theorem 91 of v89 with the integrals; output in `run_log_check_v89_thm91.txt`. Uses `../v88/check_lib_v88.py`.
