# v214: the large orders of the coefficients of the odd-even partitions

Addendum: `docs/addendum-v214.md` (Lemma P255, Observation M86).

- `large_orders.py` with `run_log.txt` (order 60): 4 checks, 10 seconds. Needs python-flint and mpmath; imports `../v45/formal.py` (for the comparison to the order 10 and for the Bernoulli numbers).
  - Part A: the recipe (S) of v45/v213 at the two points of the note in exact arithmetic, by the recursion n·E_n = Σ k·P_k·E_{n−k} for e^S = Σ h^{n/2}E_n(x); compared with `formal.coeffs` for j ≤ 10; the parity of Corollary 76 of v213 for j ≤ 60.
  - Part B: Observation M86, the large-order relation of each series with itself; κ = 1/(2π) at q = −1 and 1/π at q = 1.
  - Part C: Lemma P255, the saddles on the sheets −3 ≤ a ≤ 3 and their values.
  - Part D (printed, no check): the same recursion without the Bernoulli terms; the rate is |A| (V/2, resp. π²/20), not V, resp. 2π²/5.

- `state_integral.py` with `state_integral_log.txt`: 4 checks, 45 seconds. Needs numpy (and python-flint, mpmath through `large_orders.py`). The state integrals J₀, J₂ of Proposition J (v43) by the trapezoidal rule in double precision on |w| = 0.2, arg w from 1.0 to −4.3, against their optimally truncated series (addendum §5): agreement to the smallest term where no Stokes ray has been crossed, and the differences ±2i times the partner term beyond the rays.

Run: `python3 large_orders.py 60 > run_log.txt` (`python3 large_orders.py 30` takes 2 seconds). The log ends with "all checks passed: True".
- `check_v214.py` (Claude Opus, 14 Dec 2026): independent check; output in `run_log_check_v214.txt`.
