# Stress test round 24b

Brief: `docs/psi-star-stress-test-brief-v24b.md`. Report: `docs/psi-star-stress-test-v24b.md`.
Everything here is my own code. Nothing comes from `psi_star/v189` … `v232` or from their check scripts.
Reused own material:
- the exact series O_ser, P_ser, v1_ser, theta4_times and the cut series pieces of `psi_star/stress23c/p1.py` (loaded by path);
- the β_j of round 4b;
- the α_j of round 5.

Run `./run_all.sh`. It writes `run_log.txt` and takes about 3 minutes. No random numbers are used.

| script | block |
|---|---|
| `recipe.py` | My implementation of two recipes, as formal series in X (weight ½) and τ (weight 1), with the Gaussian average. **(R_{N′})** is the recipe of v216 §4, for any N′, ξ, w₀, ũ₀. **(R₄)** is the recipe of v215 §4 for q = ±i, written differently. |
| `recipe_check.py` | Checks of the recipes. N′ = 1 reproduces α₁, α₂, β₁ and the constants. At w₀ = ±e^{iπ/6}, (R₂) and (R₄) agree. |
| `p1.py` | Priority 1. Block `const`: the constants and closed forms, including Corollaries 77, 78 and 79 and the factors T_k. Block `prec`: 60 against 90 digits. Block `radial`: residuals of 𝒪(ζe^{−t}) against the recipe sums. Block `fit`: independent least-squares fits of the coefficients from 𝒪 alone. Block `offaxis`: σ = ±1 and ±3. |
| `p2_roots.py` | The recipe coefficients against exact coefficients up to n = 32 999: V₁(n) (Corollary 85 (b)), c(n) (Theorem 232) and p(n) (Theorem 234, with C⁽⁶⁾). |
| `p2_oe.py` | OE(n) with the series at 1, −1, ±i, ω and e^{±iπ/3} subtracted, and the period-3 / period-4 question. |
| `p2_circle.py` | Theorem 230 (a) and Corollary 81 on the whole circle, t = 0.05 … 0.005 (python-flint). |
