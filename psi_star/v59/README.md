# psi_star/v59: scripts of `docs/addendum-v59.md`

Observations S1, S2 of v57 (the rigid and the free half of the sign-twist law below the axis) reduced to five identities between power series in one variable, which are checked here exactly to order 600; a closed formula for the kernel integrals at the fixed point (Theorem 40); the Mordell integral ∫ e^{−πiτs²}/cosh(πs) ds as the coboundary of a combination of second-order mock theta functions (Lemma P13).

Requirements: Python 3; for part (b) mpmath and `../v57/w1_twist.py` (with `../v56`, `../v55`, `../v39`).

| script | what it does | run time |
|---|---|---|
| `r1_reduce.py [a b] [order]` | (a) exact integer power series to the given order (default 600): the product formulas (P), A₁B₀ + A₀B₁ = 2, and the identities (I1)–(I4) ((I4) to half the order). (b) 22 digits at three τ: Lemma P12 (μ((j + ½)τ) is elementary), Theorem 40 against N of Theorem 38, Lemma P13, and the closed forms n₋ = ½[𝔱(R) − ρ₋𝔱(P)], n₊ = ½[W(R) − ρ₊W(P)]. | (a) 15 s, (b) 9 s |

`run_log.txt` is the complete output of `python3 r1_reduce.py`.

- `check_further_v57_59.py` (Claude Opus, 9 Dec 2026): further check, see the dated line under the check note of the addendums v57, v59, v65, v66; output in `run_log_check_further_v57_59.txt`.
