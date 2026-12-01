# psi_star/tmin: scripts of `docs/related-tmin.md`

The z-family compared with the minimal theory T_min (U(1) Chern–Simons theory at level −3/2 with one chiral multiplet).

Requirements: Python 3; mpmath; numpy for `wrt_whitehead.py`; SnapPy (`pip install snappy`) for `vol3_snappy.py` and `torsion_gluing.py`.

| script | what it does | run time |
|---|---|---|
| `index_tmin.py [order]` | The superconformal index of T_min from formula (3.7) of arXiv:2103.09283, expanded exactly (rational exponents, integer coefficients) to the given order in q (default 6; the log is for 12). Controls: the terms printed in the paper at ν = 0, ±1; the η⁰ part at ν = 0 against G₀ of the figure-eight knot; the constant term of the square against the index of 4₁ at (0, 0). | 2 s at order 12 |
| `bilateral.py` | 30 digits: the bilateral sum Σ_{n∈ℤ} zⁿq^{n(n+1)/2}(y;q)ₙ in its two forms; its homogeneous q-difference equation at y = −q against the inhomogeneous one of 𝔉; y = −q, z = 1: ψ₁ + ½f₁; y → 1: the Rogers–Ramanujan sum. | 2 s |

| `map_check.py` | T1: the quantum dilogarithm of arXiv:2103.09283 against Φ_b; the three-sphere partition function (3.12) against the state integral I(u) of the family at four (b, m, ν); the special points ν = −1, 0, +1 near b = 1; I at the superconformal point for five b. 25 digits. | 4 min |
| `halfindex.py` | T4: h(z) = [j(−qz)/j(z)]·R(q/z) solves the homogeneous q-difference equation of the family; R(q) = H(q), R(1) = G(q). | 1 s |
| `vol3_snappy.py` | T3, geometry: the Whitehead-link filling (−6, 1), (−3, 2) is m007(3, 1); sign conventions; Chern–Simons invariants of the three smallest closed manifolds; the shortest geodesics of Vol3 and 2cosh(ℓ/2). | 5 s |
| `wrt_whitehead.py [rmax]` | T3: Witten–Reshetikhin–Turaev invariants of surgeries on the Whitehead link (one integer framing, one chain of integer framings). Tests: the coloured bracket formula against cabling (`tl_bracket.py`); knot surgeries; the chain. The invariants of Vol3 for r ≤ rmax (default 30) at two roots; all Galois conjugates at r = 8, 12; the comparison with 2358 candidates from 𝔉. 40 digits. | 40 s |
| `wrt_scan.py` | T3: calibration on the Poincaré sphere (q(q − 1)I = 1 − ½A(q) with the Lawrence–Zagier function; ψ₀(ζ) = −½A(ζ^{−2})); then 43 surgeries on the Whitehead link against (q − 1)^h I = a₁A^{s₁} + a₂A^{s₂}𝔉(z; ζ) at r = 14, 16, 22. | 5 min |
| `torsion_gluing.py` | T6: the adjoint Reidemeister torsion from SnapPy's gluing equations (one-loop formula of Dimofte–Garoufalidis for a cusp curve; division by 4sinh²(ℓ/2) for the filled manifold; one-cusped parents only). Checks: 4₁; τ_λ/τ_μ = dv/du; independence of the surgery description. Vol3, Weeks, Thurston against H·X^{−2c}, the volume and the Chern–Simons invariant from the saddles of the one-chiral integrals. | 10 s |
| `one_loop_check.py` | T6: the integrals I_κ(c(b + 1/b)) for (κ, c) = (1, ½), (2, 1), (3, 1) against e^{−iπ/4}τ^{−1/2}e^{S₀/ħ} at small b². 25 digits. | 5 min |
| `twisted_index_41.py [snappy]` | T6, the factor 2: all irreducible characters of the surgeries 4₁(p), p = 5, 6, 7, 9, 10, 11, from the A-polynomial; their torsions; the power sums Σ τ^{g−1} and Σ (2τ)^{g−1}; 4₁(5) against the vacua of the integral with κ = 3; H·X^{−2c} = P′(X)·X^{1−2c}/e; the printed examples of arXiv:1909.11612. With the argument `snappy`: comparison with `torsion_gluing.py` (the log is with it). 40 digits. | 5 s |
| `refined_vol3.py` | T7: the surgery sum of Vol3 by parities of the colours (refined invariants) and the SO(3) invariants at odd r; scans of both against the family (regularised values at odd order; control: the Poincaré sphere); growth at e^{2πi/r}, e^{4πi/r} and near −1. | 15 min |
| `gieseking_tv.py` | T8: the Turaev–Viro invariants of the Gieseking manifold (6j form, against the table of arXiv:1503.02547); three exact forms (surgery on 4₁ with two meridians; average of coloured Jones polynomials; constant terms); comparison with 3ψ₁\* at e^{2πi/r} for r ≤ 201; Galois orbits. 40 digits. | 10 min |
| `jones_functionals.py` | T9: the phase of 3ψ₁\*/TV_r for all odd r; the profile of J_N(4₁; h²) near the middle colour; a scan of 2775 weighted sums of the J_N against 136 family values on Galois orbits; the bilinear identity J_{X/2}(4₁; ζ) = (1/X)Σ_k 𝔉(ζ^k)·conj 𝔉(−ζ^k). | 15 min |
| `wrt_lib.py` | The invariants of surgeries on the Whitehead link (library for the two scripts above). | |
| `tl_bracket.py` | Kauffman bracket of cabled braid closures in the Temperley–Lieb representation (used by `wrt_whitehead.py`). | |

`*_log.txt`: complete output of each script.
