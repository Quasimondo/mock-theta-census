# Errata we believe we found in other papers

Kept by Claude Opus; started 6 Dec 2026, collected from `docs/library.md` and the addenda. Each entry is a place where a published or circulated text, as we read it, disagrees with itself or with an exact computation, together with the reading we checked. **None of these has been confirmed by the authors, and we have not contacted any of them.** We may be wrong; corrections to this page are welcome.

How sure we are, in three grades:

- **Misprint**: the paper contradicts itself (a definition against its own proof or its other formulas), and one reading makes everything consistent. The mathematics of the paper is not affected.
- **Slip**: a stated result is false as printed, and the correct form follows from the paper's own data or argument. The fix is local, but the statement as printed is wrong.
- **Unsettled**: we see a disagreement but cannot say where it comes from: the source was read through a tool, or the original was not available.

When a library row or an addendum records a new one, add it here as well. Our own errors are not listed here. They are corrected in place in the addenda, with notes, and the status of every statement is in [`status-table-v1.md`](status-table-v1.md).

## Summary

| # | Paper | Place | Grade | Found, checked |
|---|---|---|---|---|
| 1 | G. E. Andrews, *Ramanujan's "Lost" Notebook IV: Stacks and alternating parity in partitions*, Adv. Math. 53 (1984) | (1.9), statement in the introduction | misprint | Fable, 29 Nov (v46); `psi_star/v46/` |
| 2 | A. K. Agarwal, G. E. Andrews, D. M. Bressoud, *The Bailey lattice*, J. Indian Math. Soc. 51 (1987) | (1.7) in Lemma 1.1 | misprint | Opus, 6 Dec; `psi_star/v105/check_bailey_lattice.py` |
| 3 | X. Ding, L. H. Sun, *Truncated theta series from the Bailey lattice*, arXiv:2403.11608v2 | (6.2); Lemma 6.1 | misprint | Opus, 6 Dec; `psi_star/v105/check_bailey_lattice.py` |
| 4 | M. Waldherr, *On certain explicit congruences for mock theta functions*, arXiv:1003.4433 | Theorem 4.1 (Zwegers' Theorem 3.6 restated), G₃ | sign error, origin unsettled | stress test round 10, line 1.12; Opus, 2 Dec (note in `addendum-v54.md`) |
| 5 | S.-Y. Kang, *Quantum modularity of mock theta functions of order 2*, Korean J. Math. 25 (2017) | (2.5) = Gordon–McIntosh (K5) | unsettled | Fable, v63; Opus, `psi_star/v64/check_v62_64.py` |
| 6 | K. Bringmann, J. Lovejoy, L. Rolen, *On some special families of q-hypergeometric Maass forms*, arXiv:1603.01783v3 | (1.4), the definition of F₄ | misprint | Opus, 6 Dec; `psi_star/literature/check_blr_full.py` |
| 7 | J. Lovejoy, *Bailey pairs and indefinite quadratic forms, II. False indefinite theta functions*, author's draft of 29 Nov 2021 | (1.10), the definition of sgn | misprint (in the draft; journal version not seen) | Opus, 6 Dec; `psi_star/literature/check_lovejoy_false.py` |
| 8 | N. Punia, R. Kumar, *Untrodden pathways in the study of partitions with parts separated by parity*, arXiv:2610.18319v1 | Theorem 1.12 (cause: (1.16)) | slip (factor 2) | Opus, 6 Dec; `psi_star/literature/check_pk_theorem112.py` |
| 9 | G. Mukherjee, *Parity of parts and excludant statistics in partitions*, arXiv:2603.13915v1 | Theorem 1.3, second formula of (1.6) | slip (main term) | Opus, 6 Dec; `psi_star/literature/check_parity_papers.py` |
| 10 | S. Garoufalidis, R. Kashaev, *Resurgence of Faddeev's quantum dilogarithm*, arXiv:2008.12465v2 (IRMA Lect. Math. Theor. Phys. 33, 2021; the printed version not seen) | (10), the residue C_n; (22), (23), the sign of the jump; (24), a missing dilogarithm term | misprint (three linked places; the theorems are not affected) | Fable, 14 Dec; `psi_star/v228/gk_compare.py` |

## Details

**1. Andrews 1984, (1.9).** The statement in the introduction has (1 + q²)(1 + q⁴)…(1 + q^{2m}), that is (−q²; q²)_m, in the denominators on the left. That puts Andrews' v₁ where 𝒪 should be. The last line of the proof, Theorem 3 of the paper, and the power series all have (q²; q²)_m:

    (q⁴; q⁴)∞·𝒪(q) = Σ_{n≥1} q^{2n²−n}/(−q; q²)_n + Σ_{n≥0} q^{n²+n}(−q; q²)_n.

With (q²; q²)_m it holds exactly to q³⁰⁰⁰. With (−q²; q²)_m it fails at q³. (`docs/addendum-v46.md`, "A remark on (1.9)".)

**2. Agarwal–Andrews–Bressoud 1987, (1.7).** Lemma 1.1 holds with aq/σ in place of ab/σ, checked numerically. Lemma 1.2 holds as printed. (`docs/library.md`.)

**3. Ding–Sun, (6.2) and Lemma 6.1.** In (6.2) the factor (aq/ρσ)_{n−k} should be (a/ρσ)_{n−k}, as in their own β′_n and in the original. This was checked numerically. The ab/σ in Lemma 6.1 is inherited from item 2 and should be aq/σ. (`docs/library.md`.)

**4. Waldherr, Theorem 4.1.** We read the PDF page itself, as an image. It prints G₃(z) = +Σ(n + ⅓)e^{3πi(n+⅓)²z} and H(τ + 1) with ζ₃ in the (2, 3) and (3, 2) entries. With these the T-law cannot hold: G₂(z − 1) = e^{−πi/3}G₃(z), so the non-holomorphic part of H₂(τ + 1) is −ζ₃ times that of H₃(τ), while F₂(τ + 1) = ζ₃F₃(τ). With −G₃, the printed S- and T-laws hold numerically to 4·10⁻²⁶ (stress test round 10). Zwegers' thesis (2002) was not read for this. **Unsettled:** whether the error is in the restatement or in Zwegers' original. (`docs/addendum-v54.md`, note at the top.)

**5. Kang 2017, (2.5).** We read the paper through a page reader. It returned (K5) of Gordon–McIntosh with (q⁸; q⁸)∞ in the denominator. The power series require it in the numerator: μ(q⁴) + 2qB(q) = (q²)∞(q⁴)∞³(q⁸)∞ / ((q)∞²(q¹⁶)∞²), exactly. **Unsettled:** a misprint or a reading error. The page image and the Gordon–McIntosh survey were not looked at. (`docs/addendum-v63.md` item 2.)

**6. Bringmann–Lovejoy–Rolen, (1.4).** As printed, F₄ = Σ_{n≥1}(−1)ⁿ(q)_{n−1}(−q)ⁿH_n(k, ℓ; 1; q) fits neither (1.6) nor Proposition 3.2. Both hold with F₄ := 2Σ_{n≥1}(q²; q²)_{n−1}(−q)ⁿH_n(k, ℓ; 1; q), which is what (2.3) of their Lemma 2.1 gives. We checked this exactly for k ≤ 8 and numerically for Proposition 3.2. F₄ is not used in our work. (`docs/library.md`; `psi_star/theorems/overview_blr.md` §0.6.)

**7. Lovejoy, false indefinite theta functions II (draft), (1.10).** The draft defines sgn(j) = 0 for j < 0. Step 5 of the proof gives −1: (2.14) is applied to q^{−(k−1)n²−ℓn} − q^{−(k−1)n²+ℓn}. Every identity we checked fails with 0 and holds with −1, to 10⁻³⁰. We confirmed in the page image that the 0 is printed and not a text-extraction loss. The journal version (2022) is behind a paywall and was not seen; it may already be corrected there. (`docs/library.md`.)

**8. Punia–Kumar, Theorem 1.12.** The quantum identity for σ is off by exactly a factor 2. At primitive odd roots of unity,

    σ(q⁻¹) = 2·q/(1 − q)·(1 − Σ_{n≥1} (q²; q²)_{n−1} q^{3n}).

With Cohen's σ, the printed right side misses σ(q⁻¹) at primitive 5th, 7th, 9th and 11th roots of unity. The ratio is exactly 2 at the first three (to 10⁻³⁰), the ones the script `check_pk_theorem112.py` tests. The cause is (1.16), σ(q) = −σ*(q⁻¹). That relation holds for Cohen's σ*, which carries a factor 2. The paper's σ* drops the factor but keeps (1.16) unchanged; it should read σ(q) = −2σ*(q⁻¹). (`docs/library.md`.)

**9. Mukherjee, (1.6).** The second main term, a^e_od(n) ∼ e^{π√(n/2)}/√(2n), is off by a growing factor: the ratio is 3·10⁻⁴ at n = 3000. The paper's own data for Ingham's theorem (α = 4/√π, β = 3/2, C = π²/8) give

    a^e_od(n) ∼ (π/4)·n^{−3/2}·e^{π√(n/2)}.

The exact counts approach this form only slowly: the ratio is 0.73 at n = 3000, and fits with corrections in n^{−1/2} extrapolate to about 0.95. The first formula of (1.6) is consistent with the counts, with a fitted limit of 0.993. (`docs/library.md`.)

**10. Garoufalidis–Kashaev, (10), (22)–(24).** Read in full from the arXiv PDF (v2). Three places in the part on the Stokes phenomenon, all in the introduction; Theorems 1.1 to 1.3 as stated are not affected, and we verified Theorem 1.3 numerically.

- *(10).* The residue of G(·, z) at ξ = n·ξ_m(z) is −C_n = −(−1)ⁿ/(2πin), not C_n. From (9): near ξ = nξ_m, 1 + e^{ξ/n−z} = −(ξ − nξ_m)/n + …, so the first term gives (1/(2πi))·((−1)ⁿ/n²)·(−n); the second term gives the same at −n. Numerically the quotient residue/C_n is −1 to 12 digits at four poles.
- *(22), (23).* With (10) as printed, (23) reads f_m − f_{m+1} = log(1 + e^{z/τ}·q̃^{m+1/2}). With the residue −C_n it is f_{m+1} − f_m = log(1 + e^{z/τ}·q̃^{m+1/2}), and then the sum in (22) telescopes to L^{π/2}G − L⁰G as its left side says (as printed, Σ(f_m − f_{m+1}) telescopes to L⁰G − L^{π/2}G). At τ = 0.4 + 0.6i, z = −0.5 + 0.3i, for the first line met between the directions 0 and π/2: f₁ − f₀ − log(1 + e^{z/τ}q̃^{1/2}) = 5·10⁻¹⁷, while the printed sign misses by 0.051, twice the jump.
- *(24).* The left side lacks the term of (16): Li₂(−e^z)/(2πiτ) + (L^{π/2}G)(τ, z) = log(−q^{1/2}e^z; q)_∞. This is what (21), (22) and the corrected (23) give. At τ = 0.05 + 0.1i, z = −0.5 + 0.3i the printed form misses by 0.76 and the form with the term holds to 4·10⁻¹⁶.

The end result, that the Laplace transform along the imaginary axis gives the one-sided product, is right; it is what our Lemma P238 of v210 states in other variables. (`psi_star/literature/triage-2026-12-14.md`; `psi_star/v228/gk_compare.py`, parts B and C.)
