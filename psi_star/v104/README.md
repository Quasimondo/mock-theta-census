# psi_star/v104

Scripts of `docs/addendum-v104.md`.

- `collapse.py [order]` — exact power series (python-flint).
  - A, H: Theorem 111 (the rule of v101 for k = 2 as two single sums over the lattice values, with Rogers' series as coefficients) against the cone sums of k = 2.
  - B: the closed form of the Taylor coefficients h_κ of the kernel.
  - C: Theorem 112, the eight pairings as characters of M(5,7).
  - D: Rogers' four series as products (the product is found by trying all sixteen candidates).
  - E: the finite identities (E1), (E2), (O1), (O2).
  - F: Lemma P83 and the two identities (★).
  - G: 𝒜\*, ℬ\* of v103 from Theorem 111 against the theta series of Observation M14.
- `run_log.txt` — complete output of `python3 collapse.py 400`.
- `theta_identities.py [order]` — the eight theta identities of §4, from products and theta series only. `run_log_theta.txt` — output at order 3000.
