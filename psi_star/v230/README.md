# psi_star/v230

Script for `docs/addendum-v230.md`: the conjugate saddle at q = 1 and the bound |α_j| ≤ K·j!·1.95^{−j} (Lemmas P298, P299, Theorem 240, Corollary 95).

    python3 conjugate.py > run_log.txt        # 11 checks; about 25 seconds; python-flint, mpmath; imports psi_star/v214/large_orders.py

- A (the proof of Lemma P299; ball arithmetic, 90 bits): f̃ = −A₀ − Φ⁽⁻¹⁾ at 103 004 points of the boundary of the rectangle G̃ = [π − 2.45, π + 2.45] × [−3.2, 2.2], spacing at most 2·10⁻⁴ (smallest |f̃| 2.01045; with the Lipschitz constant 7.2 this is above 2.0); the winding number 2; the saddle π − i·log φ; π·dist(G̃, 2πℤ) = 2.1727; the constants of the Lipschitz bound.
- B (Lemma P298, Theorem 240 (a); power series in 40 digits): the saddle series from the definitions of Lemma P242 of v210 at a saddle with given y = z/(1 − z): β₁ at y = e^{2πi/3}; the exact α_j (engine of v214) at y = φ for j ≤ 9; the relation T^σ(τ) = e^{−τ/4}T(−τ) between y = −1/φ and y = φ for j ≤ 9.
- C (Theorem 240 (c), numerical): |α_j|·1.95^j/j! for j ≤ 80 from the exact α_j, and the root test.

Below the real axis Li₂(e^{iû}) is continued by the inversion formula (function `li2c`).
- `check_v230.py` (Claude Opus, 15 Dec 2026): independent check; output in `run_log_check_v230.txt`.
