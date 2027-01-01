# L33 item 3: class numbers (fork report, 1 Jan 2027)

Nothing local: no Cox or Cohen book in `papers/` or `docs/library.md`. Every statement quoted below was read from a page image (`img/`). Checks: `classnum_checks.py`, log `classnum_checks.log` (< 1 min).

## (a) H(D₀f²) = h(−D₀)·Π_{q^a‖f}(1 + Σ_{k=1}^a q^{k−1}(q − (−D₀/q)))

**Best open printed form: N. T. Le, *Relations between higher level Hurwitz class numbers*, arXiv:2604.21157v2 (local `papers/2604.21157.pdf`), §3.1 p. 9 and Proposition 3.3, (3.4), p. 10 (images).**
- p. 9: "Let −n = D_n f_n² where D_n is a fundamental discriminant and let p be a prime number. Local factors …: D_p(n) = σ(f_p) − σ(f_p/p)(D_n/p), where σ(1/p) = 0."
- p. 10, Proposition 3.3: "With the above notation, for all −n = D_n f_n² < 0 where D_n is a fundamental discriminant), we have … In particular, H(n) = H_{1,1}(n) = L(0, χ_{D_n}) Π_{p|f_n} D_p(n). (3.4)"
- Here f_p is the p-part of f (Lemma 3.2, p. 10).
- D_p = σ(q^a) − (−D₀/q)σ(q^{a−1}) = 1 + Σ_{k=1}^a q^{k−1}(q − (−D₀/q)), which is exactly our local factor.
- With L(0, χ_{−D₀}) = 2h(−D₀)/w = h(−D₀) for D₀ > 3 (Dirichlet's class number formula), this is the formula asked for. That last step is classical; no page for it was seen in this fork.

**The original: H. Cohen, *Sums involving the values at negative integers of L-functions of quadratic characters*, Math. Ann. 217 (1975) 271–285, DOI 10.1007/BF01436180, "second displayed formula on p. 273" (per BGKMY). Springer, not obtained.** Seen instead: Bringmann–Guo–Kane–Mertens–Yang, *Hurwitz class number relations and mock modular forms*, arXiv:2608.14371v1 (local), pp. 1–2 (images).
- The definition: H(r, n) := L(1 − r, χ_Δ)Σ_{d|l} μ(d)χ_Δ(d)d^{r−1}σ_{2r−1}(l/d) if (−1)^r n = Δl², n ∈ ℕ.
- Footnote 3: "See the second displayed formula on [3, p. 273] for the first case."
- p. 2: "For r = 1 they recover the classical Hurwitz class number."
- At r = 1 this is L(0, χ_Δ)Σ_{d|l} μ(d)χ_Δ(d)σ₁(l/d), the Möbius form of the same product.

**Not obtained:**
- Cox, *Primes of the form x² + ny²*, Theorem 7.24: book, not local or open.
- Cohen, GTM 138: book, not local or open.
- Cohen 1975 (Springer).

**Check:** H(N) counted as reduced forms, with weights ½ for a = c, b = 0 and ⅓ for a = b = c, against the product, for 26 squarefree D₀ ≡ 3 (mod 4), 7 ≤ D₀ ≤ 231, and f = 1…30: **780/780 agree**.

## (b) p ≡ 1, q ≡ 3 (mod 4): h(−pq) ≡ 0 (mod 4) iff (p/q) = +1, else ≡ 2

**No printed statement of exactly this form was found in an open source.**

**Nearest: V. Y. Wang, *On Hilbert 2-class fields and 2-towers of imaginary quadratic number fields*, arXiv:1508.06552v3 (2015), `dl/`, pp. 4 and 7 (images).**
- p. 4: the 2-rank by Gauss's principal genus theorem, d₂Cl(K) = t − 1 for K imaginary.
- p. 7, Definition 2.4 (Rédei matrix): (−1)^{a_ij} := (p_i*/p_j) for i ≠ j, with the diagonal fixed by the row sums being 0.
- p. 7, **Theorem 2.6**: "(4-rank of narrow class group; cf. Rédei [44]; Rédei–Reichardt criterion [43]). Let K/ℚ be a quadratic number field with t rational primes dividing Δ_K. Then d₄Cl⁺(K) = t − 1 − rank_{F₂} R_K."

**One-line derivation:**
- Δ = −pq = p*·q* with p* = p and q* = −q, so t = 2. The off-diagonal entries are (p/q) and (−q/p) = (q/p) = (p/q).
- So rank R_K = 0 iff (p/q) = 1.
- Cl₂ is cyclic (d₂ = 1), so d₄ = 1 iff 4 | h; otherwise h ≡ 2 (mod 4). Narrow and wide class groups coincide for imaginary K.

**Wang's references:**
- [43] L. Rédei, H. Reichardt, *Die Anzahl der durch vier teilbaren Invarianten der Klassengruppe eines beliebigen quadratischen Zahlkörpers*, J. Reine Angew. Math. 170 (1934) 69–74 (DOI 10.1515/crll.1934.170.69).
- [44] L. Rédei, *Arithmetischer Beweis des Satzes über die Anzahl der durch vier teilbaren Invarianten …*, J. Reine Angew. Math. 171 (1934) 55–60 (DOI 10.1515/crll.1934.171.55).

**Not obtained:**
- Both Crelle papers: de Gruyter returned an empty file, and the GDZ and DigiZeitschriften searches returned nothing usable.
- Pizer, *On the 2-part of the class number of imaginary quadratic number fields*, J. Number Theory 8 (1976) 184–192 (DOI 10.1016/0022-314X(76)90100-1). This is likely an explicit statement; it is in Elsevier's open archive but the download hit a bot wall. Mario could download it.
- Conner–Hurrelbrink (book): not obtained.

**Check:** all primes p ≡ 1 and q ≡ 3 (mod 4) below 200: **504/504 agree**.

## (c) 2^{ω(D₀)−1} | h(−D₀)

**Wang, arXiv:1508.06552v3, p. 4 (image):** "By Gauss' principal genus theorem, the 2-ranks of the narrow and wide class groups are simply d₂Cl⁺(K) = t − 1 and d₂Cl(K) = t − 1 − [Δ_K > 0 and p_i* < 0 for some i]."
- For K imaginary with Δ = −D₀ (D₀ ≡ 3 mod 4, odd), t = ω(D₀), so Cl has 2-rank ω(D₀) − 1, hence 2^{ω(D₀)−1} | h(−D₀).
- Cox, Theorem 6.1 / Proposition 3.11: not obtained (book).

**Check:** all squarefree D₀ ≡ 3 (mod 4) below 3000: **608/608 agree**.

## Summary

- **(a):** cite Le, arXiv:2604.21157, Proposition 3.3 (3.4), p. 10, with the classical L(0, χ) = 2h/w, or Cohen, Math. Ann. 217 (1975) p. 273 (not seen).
- **(b):** cite Rédei–Reichardt 1934 (not seen) via the modern statement Wang, Theorem 2.6, p. 7, plus the two-line derivation above. An explicit printed form (Pizer 1976) was not obtained.
- **(c):** cite genus theory via Wang, p. 4.
- All three statements are numerically confirmed.
