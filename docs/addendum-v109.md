# Mock theta search: addendum v109 (a first step towards the relation (†) of v108: the test proposed there carries no information; the kernel function ω of k = 2 has a modular double, a Faddeev integral that factorises into its even and odd parts at the two nomes)

Session of 3 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Task: try the route to (†) of `addendum-v108.md` through the state integrals, after a note by another model (passed on by Mario Klingemann) that recommends it. Proposed first test: write a component of k = 2 as one integral, the integral of the law of k = 1 with the kernel of k = 2 inserted, and compare with (†). Result: that test is automatically true and decides nothing (§1). What can be said instead: the kernel function fits the framework of the state integrals, in a form that explains the 2 × 2 matrices of Rogers' series (Observation M17, verified to 10⁻³⁰), and on the positive side the polynomials H_n of k = 2 are bilinear in this function (Lemma P89). (†) is not proved, and the route is long (§3).

**Independent check** (Claude Opus, 6 Dec 2026, `psi_star/v111/check_v109_111.py`, one script for v109 to v111, own code from the texts; nothing from `double.py`; 30 seconds). §1 read: the test is empty for the reason given (A_κ, B_κ, ψ^{raw}_κ are linear in a_κ, b_κ, c_κ). Lemma P89 exactly, as power series in q^{1/4}, n ≤ 10, both ℓ, below q⁶⁰ (H_n from its definition with the Gaussian binomials). Observation M17 = Theorem 120 of v110: see the note there.

Labels: **proved**, **verified**, **derivation**.

Notation. ω(Y; q) = Σ_{s≥0} q^{s²/4}Y^s/(q)_s (v104 §2), E and O its even and odd parts in Y; r = q^{1/2}. For Im x > 0: b² = x, q = e(x), q̃ = e(−1/x), c_b = i(b + 1/b)/2, and Faddeev's quantum dilogarithm Φ_b(y) = (−q^{1/2}e^{2πby}; q)∞/(−q̃^{1/2}e^{2πy/b}; q̃)∞.

---

## 0. Summary

1. **The proposed test is empty (§1).** The law of k = 1 at the lattice point −κ is the law at 0 and −1 combined with the polynomials a_κ, b_κ, c_κ. Summed with the weights h_κ it gives back R = 𝒜\*u₀ + ℬ\*u₋₁ + 𝒞\* term by term. The integral that results is correct for a trivial reason and says nothing about the transformation of 𝒞\*.
2. **Observation M17 (verified here to 10⁻³⁰ at three pairs (x, u), the residue computation a derivation; proved, given Theorem 120 of v110, which is this statement).**

     ∫_C Φ_b(y)·e^{−πiy²/2 + 2πiuy} dy = −ib·e^{−πic_b²/2 + 2πiuc_b}·((q)∞/(q̃)∞)·[E·Ẽ + E·Õ + O·Ẽ − O·Õ],

   with E, O at the argument i·q^{1/4}e^{−2πub} and the nome q, and Ẽ, Õ at −i·q̃^{1/4}e^{−2πu/b} and the nome q̃. So ω is one of the two blocks of a state integral, and the two nomes are paired by the matrix ((1, 1), (1, −1)) on (even, odd).
3. **Lemma P89 (proved).** For n ≥ 0: H_n(2, 1; 0; q) = E(r)·E(−q^{n+1}) + O(r)·O(−q^{n+1}) and q^{1/4}·H_n(2, 2; 0; q) = O(1)·E(−q^{n+1}) + E(1)·O(−q^{n+1}). So the series of F₁(2, ℓ; q) is the series of k = 1 with a bilinear expression in ω inserted; Lemma P83 of v104 is the case "n = −1".
4. **Where this leaves (†)** (§3): not proved. The statement would have to come from a two-dimensional integral; the steps are named, none is done.

---

## 1. Why the proposed test is empty

By v93 §2 the law of k = 1 holds at every lattice point: u_{−κ}(Q) = ψ^{raw}_κ + A_κũ₀ + B_κũ₋₁ with coefficients given by state integrals at the argument κx. But u_{−κ} = a_κu₀ + b_κu₋₁ + c_κ with polynomials in Q (v103), and ũ₀, ũ₋₁ are independent of them, so A_κ = a_κA₀ + b_κA₁, B_κ = a_κB₀ + b_κB₁ and ψ^{raw}_κ = a_κψ^{raw}₀ + b_κψ^{raw}₁ + c_κ. Hence Σ_κ h_κψ^{raw}_κ = 𝒜\*ψ^{raw}₀ + ℬ\*ψ^{raw}₁ + 𝒞\* identically. The sum over κ can be carried under the integral sign and gives an integral with the kernel K_ℓ in the integrand; its value is known in advance. What (†) needs is the passage from the nome Q to Q̃ for the sum Σ_κ h_κ(Q)c_κ(Q), and the law of k = 1 does not see c_κ. I proposed this test in the previous reply and withdraw it.

---

## 2. Observation M17 and Lemma P89

**Observation M17.** The statement of §0 item 2; C runs from ∞·e^{i(π−φ)} through 0 to ∞·e^{iφ} (0 < φ < π/2 − arg b; for Re x < 0 the cone of the poles is wider than π/2), below the poles of Φ_b. (Range corrected 3 Dec 2026, after v110; the three test points below satisfy it.)

*Derivation.* Φ_b has simple poles at y = c_b + i(mb + n/b), m, n ≥ 0, with residue −(b/2π)·((q)∞/(q̃)∞)·(−1)ⁿq̃^{n(n+1)/2}/((q)_m(q̃)_n). At such a point e^{−πiy²/2} = e^{−πic_b²/2}·q^{m²/4+m/4}·q̃^{−n²/4−n/4}·i^{m+n}·(−1)^{mn}, and e^{2πiuy} = e^{2πiuc_b}·e^{−2πubm}·e^{−2πun/b}. The sum of the residues is the product of the two series up to the sign (−1)^{mn}, which is −1 exactly for m and n both odd. That the integral equals 2πi times the sum of the residues (the contour can be moved to infinity in the upper sector) is not proved here; it is what the numerical comparison tests. It is proved in v110 (Theorem 120 there), with the estimate that closes the contour.

**Verified** (`double.py`, 30 digits): for (x, u) = (0.9 + 0.5i, 0.2 + 0.1i), (1.3 + 0.8i, −0.15 + 0.25i), (0.6 + 0.4i, 0): the integral, the sum of residues and the closed form agree to 3·10⁻³⁰.

**Lemma P89 (proved).** The two identities of §0 item 3.

*Proof.* H_n(2, ℓ; 0; q) = Σ_{m≥0} q^{m²+m}[n+m+χ; 2m+χ], χ = ℓ − 1 (the terms with m > n vanish). With c = 2m + χ: [n+m+χ; c] = (q^{n−m+1})_c/(q)_c = Σ_{j+s=c} (−1)^j q^{j(j−1)/2+(n−m+1)j}/((q)_j(q)_s). The exponent m² + m + j(j−1)/2 + (1−m)j with m = (s + j − χ)/2 is (s + 1 − χ)²/4 + (j² + 4j − 1)/4. So H_n = q^{−1/4}·Σ_{j,s≥0, j+s≡χ (2)} [q^{(s+1−χ)²/4}/(q)_s]·[q^{j²/4}(−q^{n+1})^j/(q)_j], an absolutely convergent double series. For χ = 1 the first factor is the term of ω(1), for χ = 0 it is q^{1/4} times the term of ω(r). ∎

*Remarks.*

1. With b² = −x for x in the lower half plane the two nomes of M17 are Q and Q̃ of (†). The even and odd parts of ω at special arguments are Rogers' series (v104: z₀₀ = E(1), z₁₀ = E(r), and z₀₁, z₁₁ from O), and the matrix ((1, 1), (1, −1)) is the shape in which their transformation under z ↦ −1/z has to appear. This is consistent with Theorems 116 to 119 and is not a new proof of them.
2. Integrals ∫Φ_b(y)^B e^{−πiAy²}dy are the state integrals attached to Nahm sums; A = ½, B = 1 is the modular Nahm sum Σ q^{n²/4}/(q)ₙ. So the appearance of a factorisation is expected; the point here is the variable u, which carries the argument of the kernel.

---

## 3. Where this leaves (†)

What a proof along this route would need, in order:

1. **The kernel through the double.** Write K_ℓ(·; Q), a bilinear expression in ω at one nome (Lemma P89 and Theorem 111), through the integral of M17 with the dual argument at special values. This needs the transformation of Rogers' series, which is known.
2. **The family of k = 1 off the lattice.** Then R_{2,ℓ} becomes an integral over y of Φ_b(y)e^{−πiy²/2} times the function of k = 1 at the point −Q^{s(y)} with a complex s(y): the family of v86 off the lattice. Above the axis this is the series 𝒢(z; q), with its law for all z (Theorem 100 of v96). Below the axis three solutions exist off the lattice (v86), and which one enters is open. They are built from the kernel function of k = 2: ω is the function H of Theorem 32 of v42, and Hi of v85, v86 is ω(−ζQ^{1/2}; Q) (noted in v110). Tried in v110 with the three solutions of v86: the integral then equals the rule term plus a correction, a sum over the poles of the solution (Theorem 121 of v110), and the correction does not vanish for any of the three.
3. **The double integral.** Insert the law of the family; the result is a two-dimensional state integral, and (†) would be the statement that it can be evaluated in two ways.

None of the three is done here (step 2 was tried in v110, see above). Step 2 below the axis is the unsettled question of v86 §0 item 8 again. My estimate: this is of the size of v85 to v96, not of a session.

---

## 4. Numerics

| script | statement | result |
|---|---|---|
| `psi_star/v109/double.py`, 1, 2 | Observation M17: integral, sum of residues, closed form, at three (x, u) | agree to 3·10⁻³⁰ |
| 3 | Lemma P89, n ≤ 12, as power series in q^{1/4} | equal to q²⁰⁰ |

---

## 5. Open

1. (†).
2. A proof that the contour in M17 can be closed. Done in v110 (Theorem 120).
3. Steps 1 to 3 of §3. Step 2 tried in v110 without success: the correction of Theorem 121 there does not vanish for any of the three solutions of v86.

---

## 6. Scripts

`psi_star/v109/double.py`, `run_log.txt`, `README.md`.
