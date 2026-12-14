# psi_star/v229

Script for `docs/addendum-v229.md`: the Laplace form of K₊ + i·K₋ at q = −1 along the fixed ray of the direction ψ₀ = arctan(5/2), and the remainders with factorials (Lemmas P296, P297, Theorem 239, Corollary 94).

    python3 factorial.py > run_log.txt      # 10 checks; about 2 minutes; python-flint, numpy, scipy, mpmath

`factorial.py`:
- A (the proof of Lemma P296 (b), (c); ball arithmetic): the two solutions P_± of f = v₀ = 0.39·e^{iψ₀} in the rectangle G″ of v225 (interval Newton, radius 10⁻⁴⁰); on the rays P₊ + re^{iψ₀} and P₋ − re^{iψ₀}, for φ = ψ₀ and φ = π/2: g′ ≥ 0.05 on [0, 0.15], g ≥ 0.01·r on [0.15, 6] (g = Re[e^{−iφ}(f − v₀)], f enclosed with the dilogarithm in balls), g′(6) ≥ 0.01; the constants of the tail.
- B (numerical): the lifts followed from the saddle end at P_±; c₀ times the integral of 𝔐 over the contour (Γ₋, the two lifts, Γ₊) against K₊ + i·K₋ from the series at 8 points (10⁻¹¹; |p| up to 0.56); the Laplace form with 𝔟_i by its series to ξ⁸⁰ (from the exact β_j): |ε|·e^{γ₀𝗄} ≈ 2.7·|τ|; the remainders of K₊ against e^{−γ₀𝗄} + J·𝔐_J for all J ≤ 60 (quotient at most 0.072).

K_± are summed directly in ball arithmetic; the contour integral is taken in double precision from the logarithms of the products; the β_j come from the engine of `psi_star/v214/large_orders.py`.
- `check_v229.py` (Claude Opus, 14 Dec 2026): independent check; output in `run_log_check_v229.txt`. With `cert_v229.py`.
