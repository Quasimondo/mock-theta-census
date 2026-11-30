# psi_star/v63: script of `docs/addendum-v63.md`

Formulas found in a literature search for the open identity (I4′) of v62, checked; the identity (B) of v62 from a published relation; the open identity rewritten with the eighth-order function U₀.

Requirements: Python 3; for part (b) mpmath.

| script | what it does | run time |
|---|---|---|
| `lit_check.py [a b] [order]` | (a) exact integer power series (default order 300): the relation (K5) of Gordon–McIntosh in its corrected form, the even part of B, the theta identities of the proof of Proposition B, (B) and the closed form of Ω₀ (to half the order), U₀ ∓ 2U₁, the dissection of B of Garvan–Nath, a second series for μ, μ at 1/q, (I4″) and (I4′). (b) 30 digits at three q: the Appell–Lerch forms of A, B, μ, U₀, U₁. | (a) 1 min, (b) 5 s |

`run_log.txt` is the complete output of `python3 lit_check.py 300`.
