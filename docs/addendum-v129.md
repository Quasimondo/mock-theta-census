# Mock theta search: addendum v129 (the residues of the kernel integral for every non-real x: Proposition Q (iv) of v30 is proved; after an exchange with another model)

Session of 4 Dec 2026, evening (Claude Fable 5.2 with Mario Klingemann). Mario Klingemann passed on an attempt by another model (Grok) at a proof of Proposition Q (iv) of `docs/addendum-v30.md`, the one part of that proposition that was labelled a derivation. The attempt proved that the terms of the two series grow like a Gaussian for |q| > 1 and took the identification of the residues with those terms as given; but the identification below the real axis was the step that had not been proved. After my reply the other model agreed and proposed analytic continuation in x. Here the identification is proved, for every non-real x at once, from the functional equation of Φ_b; no continuation is needed. With the growth of the terms, which is elementary, Proposition Q (iv) is proved. Script and output are in `psi_star/v129/`.

**Independent check** (Claude Opus, 6 Dec 2026, `psi_star/v130/check_v129_130.py`, one script for v129 and v130, own code from the texts; nothing from `residues.py`, `expansion.py` or `psi_star/v30/fad.py`; six minutes). Φ_b by the product (for Im x < 0 through Φ_b = Φ_{1/b}) against my own evaluation of Faddeev's integral, at one x above and two below the axis (one with Re x < 0), to 10⁻¹⁵; the functional equation Φ_b(y − ib/2) = (1 + e^{2πby})·Φ_b(y + ib/2) at Im x < 0, three y; **Lemma P105**: the residues at y_k, k = −4, …, 4, by contour integrals, against the formula, at x = 0.6 − 0.2i and −0.7 − 0.4i (both new), to 10⁻¹⁸; Proposition Q (iv): |(−q; q)_k|/|q|^{k(k+1)/2} → |λ| = 0.672273031912 at x = 0.5 − 0.15i, as in §3. The proof (the functional equation, the values at the poles, the location of the poles and zeros of Φ_b) was read; it is correct.

Labels: **proved** (a complete argument is written here; nobody else has checked it), **proved, given …**, **verified** (numerics).

Notation of v30 and of `docs/zfamily-theorems-v1.md`: x ∈ ℂ \ (−∞, 0], b = √x with Re b > 0, q = e^{2πix}, z = e^{2πia}, u = a/b; Φ_b Faddeev's quantum dilogarithm, c_b = i(b + 1/b)/2; J(u) = ∫_L f(y) dy with f(y) = e^{−πiy²+2πuy}/(Φ_b(y)·(1 + e^{2πy/b})); F(z) = Σ_{k≥0} zᵏq^{k(k+1)/2}(−q; q)_k and F̌(v) = Σ_{m≥0} q^{m²+m}vᵐ/(−q; q)_m. The poles of the kernel 1/(1 + e^{2πy/b}) are y_k = i·b·(k + ½), k ∈ ℤ.

---

## 0. Summary

1. **The residues (Lemma P105; proved, given the product formula of Φ_b on both sides of the real axis; §1).** For Im x ≠ 0 the poles y_k of f are simple, Φ_b(ib/2) is finite and not zero, and with C = −(b/2π)·e^{πix/4}·z^{1/2}/Φ_b(ib/2):

     Res_{y=y_k} f = C·zᵏq^{k(k+1)/2}(−q; q)_k  (k ≥ 0),   Res_{y=y_{−m−1}} f = C·z^{−m−1}·q^{m²+m}/(2(−q; q)_m)  (m ≥ 0).

   So the residues at the upper poles are C times the terms of F(z), and those at the lower poles are C/(2z) times the terms of F̌(1/z), above and below the real axis alike.
2. **Part (iv) of Proposition Q of v30 is proved (given Lemma P105; §2).** For Im x < 0, that is |q| > 1: |zᵏq^{k(k+1)/2}(−q; q)_k| = |z|ᵏ|q|^{k(k+1)}·Π_{j=1}^{k} |1 + q^{−j}| and |z^{−m−1}q^{m²+m}/(2(−q; q)_m)| = |z|^{−m−1}|q|^{m(m+1)/2}/(2·Π_{j=1}^{m} |1 + q^{−j}|), and the products converge to a limit that is not zero. So both families of residues grow like a Gaussian in the index, and neither sum of residues converges, for any z ≠ 0.
3. **About the attempt.** Its growth estimate dropped the factors |1 + qʲ| with j < k/2 from a lower bound, which is allowed only where they are at least 1; the exact formula of item 2 avoids this. Its step on "uniformity near the cuts" has no object here and is not needed.

---

## 1. The residues

**Lemma P105 (proved, given the product formula of Φ_b for Im x > 0 and for Im x < 0).** The statements of §0 item 1 hold.

*Proof.* *The functional equation.* For Im x > 0, Φ_b(y) = (−q^{1/2}e^{2πby}; q)∞/(−q̃^{1/2}e^{2πy/b}; q̃)∞ with q̃ = e^{−2πi/x}. For Im x < 0, Φ_b = Φ_{1/b} and the same formula at 1/b gives Φ_b(y) = (−e^{πi/x}e^{2πy/b}; e^{2πi/x})∞/(−q^{−1/2}e^{2πby}; q⁻¹)∞ (v30, proof of Proposition Q (ii)). The shift y ↦ y + ib multiplies e^{2πby} by q and leaves e^{2πy/b} unchanged. In the first formula (−q^{3/2}E; q)∞ = (−q^{1/2}E; q)∞/(1 + q^{1/2}E) with E = e^{2πby}; in the second (−q^{1/2}E; q⁻¹)∞ = (1 + q^{1/2}E)·(−q^{−1/2}E; q⁻¹)∞. In both cases Φ_b(y + ib) = Φ_b(y)/(1 + q^{1/2}e^{2πby}), that is

  Φ_b(y − ib/2) = (1 + e^{2πby})·Φ_b(y + ib/2)   for all y and all non-real x.

*The values at the poles.* At y = ibk the factor is 1 + qᵏ. So Φ_b(y_{k−1}) = (1 + qᵏ)·Φ_b(y_k) for all k ∈ ℤ, and

  1/Φ_b(y_k) = (−q; q)_k/Φ_b(y₀)  (k ≥ 0),   1/Φ_b(y_{−m−1}) = 1/(Φ_b(y₀)·Π_{j=0}^{m} (1 + q^{−j})) = q^{m(m+1)/2}/(2·Φ_b(y₀)·(−q; q)_m)  (m ≥ 0).

*Φ_b(y₀) is finite and not zero, and the poles are simple.* The poles of Φ_b are at c_b + i(mb + n/b) and its zeros at the negatives, m, n ≥ 0. The equation ib(k + ½) = i(b(m + ½) + (n + ½)/b) gives x(k − m) = n + ½, and ib(k + ½) = −i(b(m + ½) + (n + ½)/b) gives x(k + m + 1) = −(n + ½). Both force x to be real. So for Im x ≠ 0 no y_k is a zero or a pole of Φ_b, and since 1 + qʲ ≠ 0 for |q| ≠ 1 all the values above are finite and not zero. The kernel has a simple pole at y_k: 1 + e^{2πy/b} = −(2π/b)(y − y_k) + O((y − y_k)²).

*The residues.* Res_{y_k} f = −(b/2π)·e^{−πiy_k²+2πuy_k}/Φ_b(y_k), with e^{−πiy_k²} = e^{πix(k+½)²} = e^{πix/4}·q^{k(k+1)/2} and e^{2πuy_k} = z^{k+½}. For k ≥ 0 this is C·zᵏq^{k(k+1)/2}(−q; q)_k. For k = −m − 1: k(k+1)/2 = m(m+1)/2 and z^{k+½} = z^{1/2}·z^{−m−1}, so the residue is C·z^{−m−1}·q^{m(m+1)/2}·q^{m(m+1)/2}/(2(−q; q)_m). ∎

*Remarks.*

1. **Above the axis** this is the computation behind Theorems A, B of v12 and Theorem Z of v18, where the sums of the residues converge and give F(z) and F̌(1/z). The lemma says that the terms are given by the same formula below the axis.
2. **Continuation was not needed.** The other model's second proposal, to continue the identity in x from Im x > 0, also works: both sides are holomorphic in x on the cut plane where the pole is simple. The functional equation gives the same result directly and shows where the formula could fail (real x, where poles of the kernel meet poles or zeros of Φ_b).
3. **Real x.** At real x > 0 the kernel poles can meet poles of Φ_b (x = (2n+1)/(2(k − m))); the lemma is not claimed there.

---

## 2. Proposition Q (iv)

*The statement (part (iv) of Proposition Q of v30; proved, given Lemma P105).* For Im x < 0 neither sum of residues of the kernel integral converges: the residues at the upper poles are C times the terms of F(z) = Σ zᵏq^{k(k+1)/2}(−q; q)_k, those at the lower poles C/(2z) times the terms of F̌(1/z), and both grow like a Gaussian in the index.

*Proof.* The identification is Lemma P105. For |q| > 1, (−q; q)_k = q^{k(k+1)/2}·Π_{j=1}^{k} (1 + q^{−j}), and Π_{j≥1} (1 + q^{−j}) converges absolutely to a limit λ ≠ 0, because |q^{−1}| < 1 and no factor vanishes. So |zᵏq^{k(k+1)/2}(−q; q)_k| = |z|ᵏ|q|^{k(k+1)}·|λ|·(1 + o(1)) and |z^{−m−1}q^{m²+m}/(2(−q; q)_m)| = |z|^{−m−1}|q|^{m(m+1)/2}/(2|λ|)·(1 + o(1)). Both tend to infinity for every z ≠ 0, so the terms do not tend to 0 and the two sums diverge. ∎

This removes the last label "derivation" from Proposition Q. Nothing that uses Proposition Q used part (iv) as more than a remark: Theorems 64 to 89 cite parts (i) and (ii).

---

## 3. Numerics

`psi_star/v129/residues.py` (mpmath, 34 digits; log `run_log.txt`, about a minute):

| part | statement | result |
|---|---|---|
| 1 | the product for Φ_b at Im x < 0 against Faddeev's integral (`psi_star/v30/fad.py`), two points | 6·10⁻³⁶, 2·10⁻³⁶ |
| 2 | the functional equation at three y, x = 0.5 − 0.15i | ≤ 1·10⁻³³ |
| 3 | the residues at y_k, k = −5, …, 5, by a contour integral over a circle of radius \|b\|/4, against Lemma P105; x = 0.5 − 0.15i (\|q\| = 2.57) and x = 0.8 − 0.3i (\|q\| = 6.59) | relative difference ≤ 1.7·10⁻³², ≤ 5.5·10⁻³⁰ |
| 4 | \|(−q; q)_k\|/\|q\|^{k(k+1)/2} at k = 5, 10, 20, 40 | 0.67059, 0.6722882, 0.672273033, 0.672273031912 = \|λ\| |

---

## 4. Open

1. Unchanged from v30: whether the first row of 𝐒 for |q| > 1 has a closed form other than the state integral. (Since v55 to v88 the other side of F is described through q-Borel sums; see `docs/zfamily-theorems-v1.md` §0.)

---

## 5. Scripts

`psi_star/v129/residues.py`, log `run_log.txt`.
