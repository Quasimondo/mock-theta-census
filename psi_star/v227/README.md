# psi_star/v227

Script for `docs/addendum-v227.md`: the recessive combination K₋ = o₁(p)·G(i; q) + e₁(p)·G(−i; q) at q = −1 (Lemmas P288 to P291, Theorem 237, Corollary 92).

    python3 recessive.py > run_log.txt      # 8 checks; about 10 seconds; python-flint, numpy, scipy

`recessive.py`:
- A (the proof of Lemma P290 (b); ball arithmetic): F(φ, λ) = cos φ·(2e^Y + e^{−Y}) − 3cos φ·cos X − sin φ·sin X − 1.2·e^{−|λ|}·(cosh Y − cos X) > 0 on [π/12, π/2] × [−20, 20], Y = λ sin φ, X = 5π/3 + λ cos φ, that is h″ ≥ 0.3·e^{−|λ|} on the line ℒ′; adaptive boxes (3170 evaluated); the constants of the tail.
- B (numerical): the saddle û = 5π/3 (value −iV/2 after the factor p); the two forms of h″ and h ≥ 0.1·min(λ², |λ|); the integral of 𝔑 over ℒ′ against K₋ from the series at 6 points (10⁻¹⁵), with the factor 𝔅_φ along the line; K₋ against (2/√3)^{1/2}e^{−iV/(2τ)}(1 + conj(β₁)τ) at 12 points (a fixed direction, the horocycle |p| = 0.1, |p| up to 0.75); the determinant identity of remark 3 of §7.

K₋ is summed directly in ball arithmetic; the integral over ℒ′ is taken in double precision from the logarithms of the products. β₁ comes from the engine of `psi_star/v214/large_orders.py`.
- `check_v227.py` with `cert_part.py`, `num_part.py` (Claude Opus, 14 Dec 2026): independent check; output in `run_log_check_v227.txt`.
