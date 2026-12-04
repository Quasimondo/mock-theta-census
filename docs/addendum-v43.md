# Mock theta search: addendum v43 (the odd-even partition function of Andrews and Jang: an exact formula near q = 1, and its oscillation at q = −1)

Session of 29 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Task: test the laws of this project against a published theorem, M.-J. Jang's asymptotic formula for the odd-even partitions (arXiv:1703.01837; found and uploaded by Mario Klingemann; I read all 12 pages). Result: her theorem on the generating function is the leading term of an exact formula that the project already had (Theorem C of v12), and the same formula gives the behaviour at q = −1, which her paper does not treat: a bounded oscillation with the volume of the ideal tetrahedron as frequency. Scripts and output are in `psi_star/v43/`.

**Independent check** (Claude Opus, 29 Nov 2026, `psi_star/v43/check_v40_43.py`, own code; a spot check). With 𝒪(q) = G(1; q) summed directly at 30 digits:
- Jang's leading term √(2/√5)·e^{π²/(20ε)} at ε = 0.04, 0.02, 0.01. The ratio is 1 − 0.0551·ε, 1 − 0.0555·ε, 1 − 0.0557·ε. Linear extrapolation in ε gives c₁ = 0.055900, against √5/40 = 0.0559017.
- At q = −e^{−ε}, the difference from (2/3^{1/4})·cos(Cl₂(π/3)/(2ε) + π/4) is 0.16·ε, 0.17·ε, 0.20·ε at these ε. That is O(ε), as stated.

Proposition J and the expansion of G(i; e^{−ε}) were read, not recomputed.

Labels: **proved** (a complete argument is written here or in an earlier addendum; nobody else has checked it), **verified** (numerics), **literature** (taken from the cited paper).

Notation. For a fourth root of unity s and |q| < 1:

  G(s; q) = Σ_{m≥0} s^m q^{m(m+1)/2}/(q²;q²)_m,  𝒪(q) = G(1; q).

𝒪 is the generating function of the odd-even partitions (parts alternate in parity, smallest part odd). For real q, 𝒪(−q) = Re[(1 + i)·G(i; q)]. In v39 to v42 these are the Nahm-type sums of the sign twist: B₁(r) = 𝒪(−r), A₁(r) = Re[(1 − i)·G(i; r)]. State integrals as in v12: x in the upper half-plane, b = √x, p = e^{−πi/x}, I(u) = ∫ e^{−πiy² + 2πuy}/Φ_b(y) dy, c = 2^{−1/2}·e^{−πi/4}·e^{−πix/12}·p^{1/12}. Here the nome of the integral is q² = e^{2πix}, so q = e^{πix}; for q = e^{−ε}: x = iε/π and p = e^{−π²/ε}.

---

## 0. Summary

1. **What Jang proves (literature).** With Ingham's Tauberian theorem: 𝒪(e^{−ε}) ~ √(2/√5)·e^{π²/(20ε)} as ε → 0⁺ (her Corollary 3.3), and OE(n) ~ e^{π√(n/5)}/(2√5·n^{3/4}) (her Theorem 1.1). She splits the series by m mod 4; each of the four parts has the same leading term (her Theorem 3.2). The paper says that the circle method is hard here because bounds at the other roots of unity are not available. It quotes Zagier's table for the fact that 𝒪 is not modular.
2. **An exact formula (Proposition J, proved).** For u_k = b/2 + k/(2b):

     e^{πiu_k²/2}·I(u_k)/c = G(iᵏ; q) − i·p^{(3−k)/2}/(1 − p²)·G(−iᵏ; q) + (terms with p^{4−k} and higher).

   So near q = 1 each of 𝒪(q) = G(1; q) and G(±i; q) equals an elementary factor times one state integral, up to a relative error that is exponentially small in 1/ε. This is Theorem C of v12 at these points.
3. **Jang's corollary with its first correction (verified).** 𝒪(e^{−ε}) = √(2/√5)·e^{π²/(20ε)}·(1 − c₁ε + O(ε²)) with c₁ = 0.05590, which agrees with √5/40 = 0.0559017 to 5 digits.
4. **The point q = −1 (verified; new as far as these papers go).** As ε → 0⁺:

     G(i; e^{−ε}) = √(2/√3)·exp(i·Cl₂(π/3)/(2ε))·(1 − κ·i·ε + O(ε²)),  κ = 17√3/216 = 0.136319 (closed form of v45; measured here to four digits),
     𝒪(−e^{−ε}) = (2/3^{1/4})·cos(Cl₂(π/3)/(2ε) + π/4) + O(ε),

   with Cl₂(π/3) = 1.0149416…, the volume of the regular ideal tetrahedron. So 𝒪 stays bounded at q = −1 and oscillates without a limit (Jang's paper speaks of a pole at every root of unity; at −1 the radial behaviour is this bounded oscillation). This is the limit r → 1 of the sign twist (B₁(r) = 𝒪(−r)).
5. **Consequence for the coefficients.** 𝒪_e − 𝒪_o = 𝒪(−q) in Jang's notation, so the even-indexed and odd-indexed OE(n) have the same growth with a bounded generating function for their difference. This is consistent with her Theorem 3.2 and sharpens it at the level of generating functions.

---

## 1. Proposition J

**Proposition J (proved).** Let Im x > 0, q = e^{πix}, k ∈ ℤ, u_k = b/2 + k/(2b). Then

  e^{πiu_k²/2}·I(u_k)/c = Σ_{n≥0} (−1)ⁿ·iⁿ·p^{n²/2 + n − kn/2}/(p²;p²)_n · G((−1)ⁿ·iᵏ; q).

Proof. Theorem C of v12: I(u) = c·e^{−πiu²/2}·D(u) with D(u) = Σ_{j,n≥0} (−1)^{jn+n}·e^{πiu(bj + n/b)}·e^{πixj²/2}·p^{n²/2+n}/((q²;q²)_j·(p²;p²)_n) in the present nome. At u = u_k: e^{πiu_k b} = q^{1/2}·iᵏ and e^{πiu_k/b} = i·p^{−k/2}. The sum over j is G((−1)ⁿ·iᵏ; q). ∎

Remarks.

- **k = 0:** 𝒪(q) = e^{πix/8}·I(b/2)/c + i·p^{3/2}·G(−1; q)/(1 − p²) + O(p⁴). For q = e^{−ε} the prefactor is √2·e^{πi/4}·e^{−5ε/24}·e^{π²/(12ε)}, and the first correction has relative size e^{−3π²/(2ε)}·G(−1)/G(1).
- **k = ±1:** G(±i; q) = e^{πiu²/2}·I((b ± 1/b)/2)/c + O(p) resp. O(p²). These are two of the four state integrals in the matrix M of v39 (the half-lattice points).
- So Jang's four parts 𝒮_j (m ≡ j mod 4) are 𝒮_j = ¼·Σ_k i^{−jk}·G(iᵏ; q), and each G(iᵏ; q) is a state integral up to exponentially small terms. Her statement 𝒮_j ~ 𝒪/4 is the statement that G(±i) and G(−1) are of smaller order than G(1).
- The asymptotic expansion of 𝒪(e^{−ε}) to all orders is the saddle-point expansion of I(b/2). I did not carry out the saddle-point analysis (it is the analysis of v19 at other points); items 3 and 4 of the summary are numerical.

---

## 2. Numerical checks (`psi_star/v43/run_log.txt`)

| check | result |
|---|---|
| Proposition J, k = 0, 1, −1 at ε = 1/2: quadrature against G(iᵏ), relative difference | 2.04·10⁻¹⁴, 2.68·10⁻⁹, 7.16·10⁻¹⁸ |
| the same: predicted first correction term | 2.04·10⁻¹⁴, 2.68·10⁻⁹, 7.16·10⁻¹⁸ |
| Proposition J at ε = 1/4, 1/8 (corrections below working precision except k = 1 at ε = 1/4: 7.2·10⁻¹⁸ both) | ≤ 1.1·10⁻¹⁶ |
| 𝒪(e^{−ε})/(√(2/√5)·e^{π²/(20ε)}) at ε = 1/2, …, 1/256 | 0.97655, …, 0.99978 |
| (1 − that ratio)/ε at ε = 1/64, 1/128, 1/256 (limit by extrapolation 0.05590; √5/40 = 0.0559017) | 0.055567, 0.055734, 0.055818 |
| \|G(i; e^{−ε})\| − √(2/√3) at ε = 1/64, 1/128, 1/256 (decreases like ε²) | −3.4·10⁻⁵, −8.5·10⁻⁶, −2.1·10⁻⁶ |
| [arg G(i; e^{−ε}) − Cl₂(π/3)/(2ε)]/ε at the same ε (limit −17√3/216 = −0.136319, see the correction below) | −0.136253, −0.136302, −0.136315 |
| 𝒪(−e^{−ε}) against (2/3^{1/4})·cos(Cl₂(π/3)/(2ε) + π/4) at ε = 1/64, 1/128, 1/256 | −0.41218 / −0.41530, −1.47865 / −1.47903, 0.47991 / 0.48067 |

The agreement of the measured difference with the predicted correction term in the first two rows is a check of the second term of Proposition J, not only of the first.

---

## 3. Remarks on the wider picture

- **Two cusps, two kinds of behaviour.** At q = 1 the saddle is the real solution X = (3 − √5)/2 of X^{1/2} + X = 1 (Jang's Q), and 𝒪 grows like e^{π²/(20ε)}. At q = −1 the twist by i turns the equation into (1 − X)² = −X with the solutions e^{±πi/3}; the exponent is purely imaginary and the function oscillates. The constants are √(2/√5) and √(2/√3).
- **Relation to Folsom–Males–Rolen–Storzer (arXiv:2305.16654).** According to the summary I have of that paper, the same equation (1 − Q)² = −Q and the same dilogarithm value govern their series v₁(q) = Σ q^{n(n+1)/2}/(−q²;q²)_n, whose coefficients oscillate. Here the oscillation is at the single point q = −1 of a series with positive coefficients.
- **Relation to v18 and v19.** Tetrahedron volumes in the exponents of the state integrals were found there for the ψ\*-family. The present points are the half-lattice points u = (b ± 1/b)/2.
- **What the laws of v39 to v41 add.** Proposition J describes 𝒪 near q = 1 and q = −1 by one state integral each. The law M·D̂_±′ = λ_±·D̂_± of v41 relates the vector (G(±1), G(±q)) at τ and at −1/τ exactly, with all exponentially small terms; Proposition J is its leading part in the limit τ → 0.

---

## 4. Open

1. **Proofs of items 3 and 4 of the summary** by Laplace's method for I(b/2) and I((b ± 1/b)/2), as in v19; the constants c₁ (conjectured to be √5/40 from the digits) and κ in closed form. Both are derived in v45.
2. **The other roots of unity.** Jang's paper says that bounds at the other roots of unity are what is missing for the circle method. Proposition J handles q = ±1; the cocycle of v37 should give 𝒪 near every rational point through state integrals in the same way, and an asymptotic series for OE(n) with error term could follow. Not done.
3. Unchanged: v42 §6 and §8 (Andrews' 1984 paper).

**Correction (v45, 29 Nov; the text corrected in place on 4 Dec 2026).** Two things in the first version of this addendum were wrong. (1) The constant κ of §0 item 4 was given by extrapolation to five digits, and the fifth was wrong. It is 17√3/216 = 0.1363188…, and c₁ is exactly √5/40; both are derived in `docs/addendum-v45.md` together with all higher terms. §0 item 4 and §4 now have the closed form. (2) The third phase value in the table of §2 was wrong in the fifth digit: at ε = 1/256 the 60 digits of working precision were too few. The script uses 140 digits, the log is regenerated and the table has the value of the new log; no other row changed in the digits shown. The earlier wording is in the git history of this file.

**Later remark (v44).** Item 2 is taken up in `docs/addendum-v44.md` for the two points q = ±1: a two-term main term for OE(n) and an oscillating parity term from q = −1, both confirmed against exact values up to n = 6000 (not proved).

---

## 5. Scripts (`psi_star/v43/`)

- `j1_jang.py [a b]`: Proposition J against quadrature; the limits q → 1 and q → −1 (about 30 seconds); uses `../v12/common.py`.
- `run_log.txt`: its output. `README.md`.
