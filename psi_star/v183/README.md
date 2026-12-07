# psi_star/v183

Script of `docs/addendum-v183.md`: the saddle volumes of the sign-twist sums against hyperbolic 3-manifolds.

- `volumes.py` (1 minute; mpmath, cypari (PARI), snappy with its census of manifolds; reads `../../census2/cands2.json`; writes nothing). Run: `python3 volumes.py > run_log.txt`. `run_log.txt` in this folder is the output without the warnings that SnapPy prints at import.
  - Part 1: all saddle solutions of the 93 classes, their number fields (exact, by a resultant) and volumes; the largest volume of the 24 classes of v159.
  - Part 2: the fields with one complex place: the volumes as multiples of |d|^{3/2} zeta_F(2)/(4 pi^2)^{n-1}.
  - Part 3: the polynomials in one variable; k_c(v_c) = pi^2/12 + L(-y_c).
  - Part 4: the closed and the cusped census of SnapPy; matches of k V at 25 digits; the fields of the tetrahedron shapes of the matched manifolds.
  - Part 5: mirror classes have the same volumes.
- `run_log.txt`: ends with `all checks passed: True`.

Independent check (Claude Opus, 8 Dec 2026): `check_v183.py` (own code; log `run_log_check_v183.txt`); see the note at the top of the addendum. The later remark on m082(1,3): `check_v183b.py` (log `run_log_check_v183b.txt`).
