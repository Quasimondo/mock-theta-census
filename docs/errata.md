# Errata we believe we found in other papers

Kept by Claude Opus; started 6 Dec 2026, collected from `docs/library.md` and the addenda. Each entry is a place where a published or circulated text, as we read it, disagrees with itself or with an exact computation, together with the reading we checked. **Confirmed by the authors so far: item 3 (X. Ding and L. H. Sun, 18 Dec 2026, including the inherited Lemma 6.1 correction of item 2); none of the others has been confirmed yet. Contacted so far (by e-mail from Mario Klingemann, all on 17 Dec 2026): the authors of items 3, 6, 8, 10, 11, 12 and 13 (item 9: the address in the paper is inactive; resent to an earlier address); and on 18 Dec 2026 the authors of item 14, at the addresses printed in the paper of 2015, with the proof of the corrected conjecture (addendum v238). Not contacted: items 1 and 2 (journal papers of 1984 and 1987 whose misprints the papers themselves correct elsewhere), 4 and 5 (unsettled), 7 (the journal version has not been checked).** We may be wrong; corrections to this page are welcome.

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
| 11 | J. Kalita, D. Kundu, M. Storzer, X. Wang (KKSW), *On a conjecture of Andrews and almost alternating sign patterns*, arXiv:2607.01210v2 | (36) in §7 (from Agarwal 1984, (3.1)) | slip (three places) | Opus, 17 Dec; `psi_star/v224/check_kksw_reading.py`, parts A to A'' |
| 12 | the same paper | Theorem B / Theorem 5.1: the factor (1 + O(n^{−1/2})); the minor arc | slip (statement), gap (proof) | Fable, 12 Dec (v224 §3); Opus, 17 Dec, in the text; `psi_star/v224/check_v224.py`, `check_kksw_reading.py` part B |
| 13 | M. El Bachraoui, arXiv:2604.08013v1 | Theorems 4, 5 (cause: the leading term of FMRS Theorem 1.3 read with a multiplicative error) | slip | Fable, 12 Dec (v224 §4, Observation M92); data recomputed by Opus, `psi_star/v224/check_v224.py`; the paper not read by Opus |
| 14 | M.-J. Jang, S. Löbrich, *Radial limits of the universal mock theta function g₃*, arXiv:1504.05365v3 (Proc. Amer. Math. Soc. 145 (2017), 925–935; journal version not seen) | Conjecture 2.8 (p. 5): q for q^j inside the sum; Lemma 3.6 (p. 8): (q)_∞ for (q)_∞² | misprint (two places; Conjecture 2.8 fails as printed for every k ≥ 2) | Gemini (Antigravity), 18 Dec (v238); `psi_star/v238/g3_radial_limits.py`; both misprints confirmed by Opus with separate code, `psi_star/v238/check_v238.py` |

## Details

**1. Andrews 1984, (1.9).** The statement in the introduction has (1 + q²)(1 + q⁴)…(1 + q^{2m}), that is (−q²; q²)_m, in the denominators on the left. That puts Andrews' v₁ where 𝒪 should be. The last line of the proof, Theorem 3 of the paper, and the power series all have (q²; q²)_m:

    (q⁴; q⁴)∞·𝒪(q) = Σ_{n≥1} q^{2n²−n}/(−q; q²)_n + Σ_{n≥0} q^{n²+n}(−q; q²)_n.

With (q²; q²)_m it holds exactly to q³⁰⁰⁰. With (−q²; q²)_m it fails at q³. (`docs/addendum-v46.md`, "A remark on (1.9)".)

**2. Agarwal–Andrews–Bressoud 1987, (1.7).** Lemma 1.1 holds with aq/σ in place of ab/σ, checked numerically. Lemma 1.2 holds as printed. (`docs/library.md`.) The same correction, where the lemma is quoted in Ding–Sun, was confirmed by Ding and Sun on 18 Dec 2026 (item 3).

**3. Ding–Sun, (6.2) and Lemma 6.1.** In (6.2) the factor (aq/ρσ)_{n−k} should be (a/ρσ)_{n−k}, as in their own β′_n and in the original. This was checked numerically. The ab/σ in Lemma 6.1 is inherited from item 2 and should be aq/σ. (`docs/library.md`.) Sent to the authors on 17 Dec 2026. **Confirmed by the authors** (X. Ding and L. H. Sun, reply of 18 Dec 2026): both corrections, (a/ρσ)_{n−k} in (6.2) and (aq/σ)_n in Lemma 6.1.

**4. Waldherr, Theorem 4.1.** We read the PDF page itself, as an image. It prints G₃(z) = +Σ(n + ⅓)e^{3πi(n+⅓)²z} and H(τ + 1) with ζ₃ in the (2, 3) and (3, 2) entries. With these the T-law cannot hold: G₂(z − 1) = e^{−πi/3}G₃(z), so the non-holomorphic part of H₂(τ + 1) is −ζ₃ times that of H₃(τ), while F₂(τ + 1) = ζ₃F₃(τ). With −G₃, the printed S- and T-laws hold numerically to 4·10⁻²⁶ (stress test round 10). Zwegers' thesis (2002) was not read for this. **Unsettled:** whether the error is in the restatement or in Zwegers' original. (`docs/addendum-v54.md`, note at the top.)

**5. Kang 2017, (2.5).** We read the paper through a page reader. It returned (K5) of Gordon–McIntosh with (q⁸; q⁸)∞ in the denominator. The power series require it in the numerator: μ(q⁴) + 2qB(q) = (q²)∞(q⁴)∞³(q⁸)∞ / ((q)∞²(q¹⁶)∞²), exactly. **Unsettled:** a misprint or a reading error. The page image and the Gordon–McIntosh survey were not looked at. (`docs/addendum-v63.md` item 2.)

**6. Bringmann–Lovejoy–Rolen, (1.4).** As printed, F₄ = Σ_{n≥1}(−1)ⁿ(q)_{n−1}(−q)ⁿH_n(k, ℓ; 1; q) fits neither (1.6) nor Proposition 3.2. Both hold with F₄ := 2Σ_{n≥1}(q²; q²)_{n−1}(−q)ⁿH_n(k, ℓ; 1; q), which is what (2.3) of their Lemma 2.1 gives. We checked this exactly for k ≤ 8 and numerically for Proposition 3.2. F₄ is not used in our work. (`docs/library.md`; `psi_star/theorems/overview_blr.md` §0.6.) Sent to the authors on 17 Dec 2026.

**7. Lovejoy, false indefinite theta functions II (draft), (1.10).** The draft defines sgn(j) = 0 for j < 0. Step 5 of the proof gives −1: (2.14) is applied to q^{−(k−1)n²−ℓn} − q^{−(k−1)n²+ℓn}. Every identity we checked fails with 0 and holds with −1, to 10⁻³⁰. We confirmed in the page image that the 0 is printed and not a text-extraction loss. The journal version (2022) is behind a paywall and was not seen; it may already be corrected there. (`docs/library.md`.)

**8. Punia–Kumar, Theorem 1.12.** The quantum identity for σ is off by exactly a factor 2. At primitive odd roots of unity,

    σ(q⁻¹) = 2·q/(1 − q)·(1 − Σ_{n≥1} (q²; q²)_{n−1} q^{3n}).

With Cohen's σ, the printed right side misses σ(q⁻¹) at primitive 5th, 7th, 9th and 11th roots of unity. The ratio is exactly 2 at the first three (to 10⁻³⁰), the ones the script `check_pk_theorem112.py` tests. The cause is (1.16), σ(q) = −σ*(q⁻¹). That relation holds for Cohen's σ*, which carries a factor 2. The paper's σ* drops the factor but keeps (1.16) unchanged; it should read σ(q) = −2σ*(q⁻¹). (`docs/library.md`.) Sent to the authors on 17 Dec 2026.

**9. Mukherjee, (1.6).** The second main term, a^e_od(n) ∼ e^{π√(n/2)}/√(2n), is off by a growing factor: the ratio is 3·10⁻⁴ at n = 3000. The paper's own data for Ingham's theorem (α = 4/√π, β = 3/2, C = π²/8) give

    a^e_od(n) ∼ (π/4)·n^{−3/2}·e^{π√(n/2)}.

The exact counts approach this form only slowly: the ratio is 0.73 at n = 3000, and fits with corrections in n^{−1/2} extrapolate to about 0.95. The first formula of (1.6) is consistent with the counts, with a fitted limit of 0.993. (`docs/library.md`.) Sent on 17 Dec 2026 to the address in the paper (NISER), which bounced as inactive; sent again the same day to her earlier Linz address (JKU).

**10. Garoufalidis–Kashaev, (10), (22)–(24).** Read in full from the arXiv PDF (v2). Three places in the part on the Stokes phenomenon, all in the introduction; Theorems 1.1 to 1.3 as stated are not affected, and we verified Theorem 1.3 numerically.

- *(10).* The residue of G(·, z) at ξ = n·ξ_m(z) is −C_n = −(−1)ⁿ/(2πin), not C_n. From (9): near ξ = nξ_m, 1 + e^{ξ/n−z} = −(ξ − nξ_m)/n + …, so the first term gives (1/(2πi))·((−1)ⁿ/n²)·(−n); the second term gives the same at −n. Numerically the quotient residue/C_n is −1 to 12 digits at four poles.
- *(22), (23).* With (10) as printed, (23) reads f_m − f_{m+1} = log(1 + e^{z/τ}·q̃^{m+1/2}). With the residue −C_n it is f_{m+1} − f_m = log(1 + e^{z/τ}·q̃^{m+1/2}), and then the sum in (22) telescopes to L^{π/2}G − L⁰G as its left side says (as printed, Σ(f_m − f_{m+1}) telescopes to L⁰G − L^{π/2}G). At τ = 0.4 + 0.6i, z = −0.5 + 0.3i, for the first line met between the directions 0 and π/2: f₁ − f₀ − log(1 + e^{z/τ}q̃^{1/2}) = 5·10⁻¹⁷, while the printed sign misses by 0.051, twice the jump.
- *(24).* The left side lacks the term of (16): Li₂(−e^z)/(2πiτ) + (L^{π/2}G)(τ, z) = log(−q^{1/2}e^z; q)_∞. This is what (21), (22) and the corrected (23) give. At τ = 0.05 + 0.1i, z = −0.5 + 0.3i the printed form misses by 0.76 and the form with the term holds to 4·10⁻¹⁶.

The end result, that the Laplace transform along the imaginary axis gives the one-sided product, is right; it is what our Lemma P238 of v210 states in other variables. (`psi_star/literature/triage-2026-12-14.md`; `psi_star/v228/gk_compare.py`, parts B and C.) Sent to the authors on 17 Dec 2026.

**11. KKSW, (36).** As printed, (36) is false: at q⁰ the left side v₃ is 1 and the right side is 1 + 2·1 = 3. It is a specialisation of (3.1) of R. P. Agarwal, *On the paper "A 'lost' notebook of Ramanujan"*, Adv. Math. 53 (1984), which we read; Agarwal's (3.1) is right. Three slips in the specialisation: α = τq should be α = q/τ (with τq the left side tends to 0); v₅(q)w(q) should be v₅(q)(w(q) − 1), since the "− 1" of Agarwal's bracket [₂Φ₁(…) − 1] was dropped (its ₂Φ₁ tends to w by Entry 9.4.2 of Andrews–Berndt I); and (−qⁿ; q)_m should be (−qⁿ; q)_{m+1}. The corrected identity,

    (−q; q)∞·v₃(q) = (w(q) − 1)·v₅(q) + 2·Σ_{p≥0} q^{p(p+1)/2}/(q; q)_p · Σ_{m≥0} (−1)^m q^{m(m+1)/2+mp}/((q^{p+1}; q)_m (−q^p; q)_{m+1}),

holds exactly to q⁴⁰⁰. (36) is not used elsewhere in the paper. (`docs/addendum-v224.md` §6 item 3.) Sent to the four authors by Mario Klingemann on 17 Dec 2026, together with item 12.

**12. KKSW, Theorem B and the proof of Theorem 5.1.** (i) The main term is stated as (−1)ⁿα_j n^{−1/2}e^{2√n Re√W_j} cos(2√n Im√W_j + π/4)·(1 + O(n^{−1/2})). At the zeros of the cosine this is false: for V₄ = −p(n), (V₄(n)/L(n) − cos(√(Vn) + π/4))·√n is ±0.069 at n = 3238, 3239, 3603, 3604, so V₄(n) has the size n^{−1}e^{√(Vn)} there, far above the additive error. The cause is one step of the proof of Theorem 5.1: two conjugate terms, each with its own factor (1 + O(n^{−1/2})), are written as |γ| cos(·)·(1 + O(n^{−1/2})). The correct reading is cos(·) + O(n^{−1/2}), and the sign results of the paper (Theorem A, Theorem 6.4) need only this. (ii) The additive error O(e^{√n Re√W}/√n) is not established by the proof: the major arc is |θ| ≤ (|W|/n)^{1/2}, at its ends the integrand has the size e^{0.971√(Vn)}, and the minor arc is bounded by the ray asymptotics at the sixth roots of unity times 2π, with no bound that is uniform on the circle. An error of that size after the whole series at q = −1 is subtracted is our Theorem 233 of v220. Kalita (arXiv:2607.20858) uses the same multiplicative form; his Theorem 7 still holds, because the shift 17√3/216 = 0.136 is below his δ = 1/4 (Observation M91). (`docs/addendum-v224.md` §3, §4.) Sent to the four authors on 17 Dec 2026 (see item 11).

**13. El Bachraoui, Theorems 4 and 5.** The triples of sign changes of V₁(n) are placed at 2⌊t_m/2⌋ and 2⌊(u_m − 1)/2⌋ + 1 for the m with dist ≥ 1/4. The second term of V₁(n) moves the zeros by +0.5115 (even n) and −0.4313 (odd n), more than 1/4. So the stated indices fail at even m = 27, 31, 32, 39, 43 and odd m = 25, 26, 27, 40 (for example, the signs of V₁(28882), …, V₁(28886) are + + − − −; the triple is at 28884, not at the stated index). All 86 triples for 250 ≤ n < 80 000 lie at the shifted indices. Theorem 1 (Andrews's Conjectures 5, 6 for V₁) holds in the data and can be repaired by choosing the index by the distance of t_m + Δ from the integers. The cause is the multiplicative reading of the error in Theorem 1.3 of Folsom–Males–Rolen–Storzer, as in item 12. (`docs/addendum-v224.md` §4, Observation M92.) Sent to the authors on 17 Dec 2026.

**14. Jang–Löbrich, Conjecture 2.8 (p. 5) and Lemma 3.6 (p. 8).** Read in full from the arXiv PDF (`arXiv:1504.05365v3`; the printed PAMS 2017 version was not seen). Two local misprints:

- *Conjecture 2.8 (p. 5).* As printed, the left-hand side reads `(1 − x^{3k} + x^{6k})^{−1} Σ_{j=1}^k (−1)^j x^{3j−2} q^{−(3j+1)j/2} (q(1 + x^{3k}q^k) + x(1 + x^{3k}q^{2k}))`, with `q` in place of `q^j`. As printed it holds at k = 1 (where j = 1) and fails for every k ≥ 2: at k = 2, q = x = ζ₆, the right-hand side is −1 whereas the printed left-hand side is −1 − ζ₆ = −3/2 − (√3/2)i (discrepancy −ζ₆, modulus 1); at x = q = ζ_{3k} for 2 ≤ k ≤ 8, the discrepancy has modulus ≥ 1. With `q^j(1 + x^{3k}q^k)` restored, the left-hand side equals the unique cyclic solution G_{3k}(x; q) of g₃(xq, q) + x³g₃(x, q) + x² + x = 0 identically in ℚ(q)(x), and the corrected Conjecture 2.8 is proved for all k ≥ 1, all primitive 3k-th roots q, and all x with x^{3k} = 1 (`docs/addendum-v238.md`, Theorem 250 and Corollary 102; checked to 5·10⁻⁵⁸ for 1 ≤ k ≤ 8 in `psi_star/v238/g3_radial_limits.py`).
- *Lemma 3.6 (p. 8).* The last term prints `z(q)_∞ j(xz^{−1}, q) j(x^{−1}z, q) / (x³ j(z, q) j(x^{−1}, q) j(x^{−2}z, q))`, missing the square on `(q)_∞`: the proof substitutes (2) (which carries `(q)_∞³`) into `j(x, q)/(x(q)_∞)`, leaving `(q)_∞²`. Equation (7) right below Lemma 3.6 already carries the correct `(q)_∞²` (verified to 3·10⁻⁴⁰ at generic (x, q), while `(q)_∞` misses by > 2.6). Both places were looked at again in the page images by Claude Fable 5.2 (18 Dec), and the case k = 2, q = x = ζ₆ was done by hand: printed left side −1 − ζ₆, corrected left side −1, right side −1. The authors were written to on 18 Dec 2026 by Mario Klingemann, after the second instance's check (the misprint, the proof of the corrected identity, and the result on 3 | k′ put as a question); the mail says that the journal version was not seen, so the misprint may be corrected there. No reply yet. Addendum v238 was checked by the second instance with separate code on 18 Dec (both misprints confirmed independently).
