# Stress test round 24c

Brief: `docs/psi-star-stress-test-brief-v24c.md`. Report: `docs/psi-star-stress-test-v24c.md`.
Everything here is my own code, written from the texts. Nothing comes from `psi_star/v231` … `v246`, their check scripts or `census3/psi1_amp.py`.

Run `./run_all.sh`. It writes `run_log.txt` and takes about 2 minutes. No random numbers are used: the primes and the generators are the first that work.

| script | block |
|---|---|
| `zfam.py` | The objects of v231: the saddle (w, X\*, V_α(X\*), κ₁), the amplitude A(h/m; z) and its derivative along the saddle branch, 𝔤(y), the leading term 𝔏, F(z; q), f₁(z; q) and F_[m]. |
| `p1_growth.py` | v231 Corollary 96 and Theorem 241, v236 Theorem 247 (a), (b), and v231 Theorem 242 (even m), at m = 1, 3, 5, 7, 15, 25 and m = 2 … 12. |
| `p1_special.py` | The points where A = 0 at z = 1; v237 Theorem 249 (F(ζ; ζe^{−t}) at 5 \| m, h ≡ ±1); v241 Theorem 259 (a), with the table of the classes mod 5, and (b). |
| `p2_cert.py` | v246 Corollary 109, rebuilt over F_p with my own primes, for odd m ≤ 1001; the two accidental primes of v246 as a control. |
| `p2_zeros.py` | v234 Observation M97 (a) for odd m ≤ 45 at 50 and 90 digits; v231 Observation M96 (a), (b); v237 Observation M99 (a) with the 5-adic valuation of the norm. |
