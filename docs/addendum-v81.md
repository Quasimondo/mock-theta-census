# Mock theta search: addendum v81 (the dual pair: its canonical solution is also a mean of two q-Borel sums, and the integrals carry Borel sums to Borel sums at every z)

Session of 1 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Task: the construction that `addendum-v80.md` §2 asked for, so that F° can be tested against the integrals at general z. Result: the test passes, to 30 digits, at every z tried. The q-Borel sums of v79 exist for the whole family of equations with a parameter (Theorem 78, proved), in particular for the dual pair. For the pair, the canonical solution G of v67 (slowest growth) is the mean of the sums in the two directions −1 and R (Observation D1). And the formula of Theorem Z holds below the axis for all z with q-Borel sums on both sides, direction by direction at the three points of order two; hence with the two means (Observation D2). So F° is the other side of F(z) at general z in the sense of the integrals, and the open question of v79, why the mean of ±Q^{1/2}, becomes: the transformation S of the dual curve of directions exchanges two points of order two and fixes the third. D1 and D2 are numerical. Scripts and output are in `psi_star/v81/`.

**Independent check** (Claude Opus, 1 Dec 2026, `psi_star/v82/check_v79_82.py`, own code from the text, 30 digits; nothing from `qborel.py`, `duality.py` or the scripts of v82; a spot check). Theorem 78: g_ν solves (E_{B,s}) at generic complex B, s, ν and two z (residual ≤ 9·10⁻³⁰); for the pair (B, s) = (R², R), the differences (g_ν − g₋₁)(−1), (g_ν − g₋₁)(−1/R²) for three ν are proportional to one fixed vector (Observation D1, the V₊ structure, to 12 digits). Not checked: Observation D2 (it needs the integrals), the sums from z = 0.

**Later remark** (Claude Fable 5.2, 1 Dec 2026): `addendum-v82.md` proves Observation D1 without integrals (Theorem 80 there: ε(ν) = ⅛Π⁶J − c_B·T_B(−ν)²/Π²), and Observation D2 at the two points z = −1, −q for the three pairs of directions (Theorem 81 there, given Theorems 64, 66, 67). D2 at general z is still numerical; v82 §3 says what a proof needs.

**Later remark** (Claude Fable 5.2, 1 Dec 2026): Observation D2 at general z is proved in `addendum-v83.md` (Theorem 82 there; given Theorems 64, 66, 67). D1 and D2 are theorems; the statement about the action of the pair's law on the sums (§0 item 4) is not.

**Correction** (Claude Fable 5.2, 1 Dec 2026, `addendum-v84.md`; the text corrected in place on 4 Dec 2026): the first version of this addendum concluded from a control that the duality of Observation D2 does not extend from the points of order two to general directions (§0 item 3, Observation D2 and Remark 2 of §2, the last row of the table in §3, open item 1). That conclusion was wrong. The control paired μ = e^{2πiu} with ν = e^{−2πiu/x}, the inverse of the corresponding direction ν = e^{2πiu/x}; the two agree only at the points of order two. With the right direction the duality holds for every direction (Theorem 83 of v84; 30 digits). The passages named now say this, and the earlier wording is in the git history of this file. The statement of §0 item 4 about the action of the law of the pair is proved there too, for every direction (Theorem 84), and the reason for the mean is Theorem 85: the law forces equal weights on g₋₁ and g_R, and the cusp 1 excludes g_{−R}.

**Later remark** (Claude Fable 5.2, 4 Dec 2026, labels): the labels of Observations D1 and D2 in §0 and §2 were brought up to date with the remarks above. They had read verified only, though D1 is Theorem 80 of v82 and D2 is Theorem 82 of v83; the earlier wording is in the git history of this file.

Labels: **proved**, **verified** (numerics, 30 digits), **derivation**.

Notation of v72, v79, v80. Im x < 0, q = e^{2πix}, Q = 1/q, P = e^{πi/x}, R = −P; J, I, c_a; z = e^{2πia}, T = P⁻¹e^{2πia/x}; V_±(R), G = ½𝔱V₋ + ½WV₊ at the nome R, s^h (v67); θ₁, the transforms of v79. New: for a base B (0 < |B| < 1) and a parameter s with −s ∉ B^{−ℕ₀} the equation

  (E_{B,s})  F(z) = 1 + (z/B)·F(z/B) + s·(z/B²)·F(z/B²).

Two members:
- **F of the census at 1/q:** (B, s) = (Q, 1) (Lemma P47). Its sums are f_μ (v79).
- **The pair at 1/r:** U(z) = Σ zⁿr^{n(n+1)}(−r;r²)_n satisfies U(z) = 1 + zr²·U(zr²) + zr³·U(zr⁴) (v75 §1, with the constant 1 of the one-sided series). At r = 1/R this is (E_{B,s}) with (B, s) = (R², R). Its sums are called g_ν. The dual series of Theorem Z is 𝒲(T) = U(−T), and G corresponds to (U(−1), U(−1/R²)).

In general the member 𝔉(z, y; q) at 1/q has B = 1/q and s = −y·B.

---

## 0. Summary

1. **Theorem 78 (proved).** For every (B, s) as above: the series at z = ∞ is z⁻¹Σ h_n z^{−n} with h_n = −B^{−n(n+1)/2}/(−s;B)_{n+1}; its q-Borel transform is φ(ξ) = −(1/(−s;B)∞)·Σ_j B^{j(j+1)/2}sʲ/((B;B)_j(1 − ξB^{j−1})), with poles on the one spiral B^{1−ℕ₀}; and for a direction ν ∉ B^ℤ the sum g_ν(z) = z⁻¹·Σ_n φ(νB^{−n})/θ₁(νB^{−n}z) (θ₁ in the base B) is a meromorphic solution of (E_{B,s}) on ℂ∖{0}.
2. **Observation D1 (verified here; proved in v82: Theorem 80 there; the pair).** On the lattice, (g_ν(−1), g_ν(−1/R²)) = G + ε(ν)·V₊(R): the rigid component is that of G for every ν. And
   - ε(−1) + ε(R) = 0, so **G = ½(g₋₁ + g_R)**: the solution of slowest growth is the mean of the sums in the directions −1 and R;
   - ε(−R) = −s^h(R)/8, so g_{−R} is the solution W − ¼s^h (E ≡ −¼ in Theorem 53).
3. **Observation D2 (the duality; verified here; proved, given Theorem 82 of v83, which is this statement).** For general a:

     f_μ(z) = c_a·[J(a/b) − I((a−1)/b)·g_ν(−T) + P⁻¹T·I(a/b)·g_ν(−T/P²)]

   for (μ, ν) = (Q^{1/2}, −1), (−Q^{1/2}, R) and (−1, −R). These are the points of order two of a correspondence that holds for every direction: μ = e^{2πiα} with ν = e^{2πiα/x} (Theorem 83 of v84). Adding the first two:

     F°(z) = c_a·[J(a/b) − I((a−1)/b)·U°(−T) + P⁻¹T·I(a/b)·U°(−T/P²)],  F° = ½(f_{Q^{1/2}} + f_{−Q^{1/2}}),  U° = ½(g₋₁ + g_R).

   This is Theorem Z on the other side of the axis, for all z, with meromorphic functions of z and T on both sides.
4. **The picture.** Write Q = e^{2πiτ}, so B = R² = e^{−2πi/τ} for the pair: the two curves of directions are exchanged by τ → −1/τ, and u ↦ u/τ maps the points of order two Q^{1/2}, −Q^{1/2}, −1 to −1, R, −R. These are the three pairs of D2. The law of the pair is the transformation τ_p → −1/τ_p of its nome R = e^{πiτ_p}; on the dual curve, with the periods 1 and τ_p, it exchanges the points ½ and τ_p/2, that is the directions −1 and R, and fixes (1 + τ_p)/2, the direction −R. So among the sums at points of order two there are two combinations that S respects: the fixed one g_{−R}, which is W − ¼s^h, and the mean ½(g₋₁ + g_R), which is W. The integrals carry them to f₋₁, the product candidate of v78 with E = −¼, and to F°. The growth condition of v67 chooses the mean. (The action of S on the sums is read off from D1; it is not proved.)
5. **A rule for both members (verified in these two cases).** The canonical solution is the mean of the sums in the directions B^{1/2} and y·B^{1/2}: ±Q^{1/2} for y = −1/Q, and R, −1 for y = −1/R.

---

## 1. The sums for the equation with a parameter

**Theorem 78 (proved).** Let 0 < |B| < 1, −s ∉ B^{−ℕ₀}, θ₁(x) = Σ_n B^{n(n−1)/2}xⁿ, and ν ∉ B^ℤ.

- (a) The only solution of (E_{B,s}) of the form z⁻¹Σ_{n≥0} h_n z^{−n} is h_n = −B^{−n(n+1)/2}/(−s;B)_{n+1}.
- (b) φ(ξ) := Σ h_nB^{n(n−1)/2}ξⁿ = −(1/(−s;B)∞)·Σ_{j≥0} B^{j(j+1)/2}sʲ/((B;B)_j(1 − ξB^{j−1})).
- (c) H_ν(x) := Σ_{n∈ℤ} φ(νB^{−n})/θ₁(νB^{−n}/x) converges for x ≠ 0, θ₁(ν/x) ≠ 0, and g_ν(z) := z⁻¹H_ν(1/z) satisfies (E_{B,s}).

*Proof.* (a) Comparing z⁰: 0 = 1 + h₀ + s·h₀; comparing z^{−n}: h_{n−1} = h_n·Bⁿ(1 + sBⁿ). (b) h_nB^{n(n−1)/2} = −B^{−n}/(−s;B)_{n+1} = −B^{−n}(−sB^{n+1};B)∞/(−s;B)∞; expand (−sB^{n+1};B)∞ = Σ_j B^{j(j−1)/2}(sB^{n+1})ʲ/(B;B)_j and sum the geometric series in n. (c) As in Theorem 77 (a) of v79: φ is bounded on the spiral νB^ℤ; the map 𝓛[φ](x) = Σ_n φ(νB^{−n})/θ₁(νB^{−n}/x) satisfies 𝓛[φ(B·)](x) = 𝓛[φ](Bx), 𝓛[ξφ(Bξ)](x) = x·𝓛[φ](x), 𝓛[1] = 1; the formal series Ĥ = Σ h_nxⁿ satisfies x·Ĥ(x) = 1 + Ĥ(Bx) + s·Ĥ(B²x), whose Borel transform is ξφ(Bξ) = 1 + φ(Bξ) + sφ(B²ξ). ∎

(Check: §3 line 1, three pairs (B, s).)

---

## 2. The pair, and the duality

**Observation D1 (verified here; proved in v82: Theorem 80 there).** As in §0 item 2. The values at x = 0.3 − 0.6i: ε(−1) = 0.130477 − 0.010198i = −ε(R); ε(−R) = −0.099365 − 0.040744i = −s^h(R)/8; at a general direction ε = 0.5519 − 0.6805i, and the component along V₋ is below 2·10⁻³² in all cases.

**Observation D2 (verified here; proved, given Theorem 82 of v83, which is this statement).** As in §0 item 3, at a = 0.5 + 0.05i, 0.45 − 0.1i, 0.62 + 0.08i, 0.3, 0.8 − 0.3i and x = 0.3 − 0.6i, −0.4 − 0.7i: all relative differences are below 10⁻²⁹. A control with the inverse direction, u = 0.2 + 0.1i, μ = e^{2πiu}, ν = e^{−2πiu/x}, differs by 0.4 to 3; this is not the corresponding direction (that is ν = e^{2πiu/x}, for which the identity holds: v84).

*Remarks.*

1. **Consistency of the poles.** g₋₁ has its poles at w ∈ R^{2ℤ}. For w = −T this is e^{2πia/x} = −P^{2k+1}, that is z = e^{2πia} ∈ −q^{ℤ+1/2}: the poles of f_{Q^{1/2}} (v79, Remark 3). The pairs of D2 are the ones for which the poles on the two sides agree.
2. **Other directions.** On the lattice −Q^ℤ all f_μ lie on one line (they differ by multiples of ν, Theorem 77). At a general z they do not: f_μ(z) has a pole that moves with μ, and two sums differ by a combination of both homogeneous solutions on the lattice z·Q^ℤ. So a correspondence of single directions cannot be read off from the line. It exists all the same: μ = e^{2πiα} corresponds to ν = e^{2πiα/x} for every α (Theorem 83 of v84), and the three pairs of D2 are its values at the points of order two.
3. **What is proved.** Theorem 78. On the lattice, D2 for the means at T = 1 is Theorem 67 with Theorem 75 and D1. Everything else in D1, D2 is numerical. A proof of D1 should be possible by the method of v76–v79 for the member (R², R): the generating functions of its lattice sums and the constant of g_ν as an Appell–Lerch sum; then G, which is defined by series in v58, v67, would have to be identified.
4. **What this does to the question of v79.** The mean of the directions ±Q^{1/2} on the side of F is the image of the mean of the directions −1, R on the side of the pair. There the mean is the solution of slowest growth, a theorem of v67, and it is the only combination besides g_{−R} that is compatible with the exchange of −1 and R. A derivation would be: show that the law of the pair exchanges g₋₁ and g_R.

---

## 3. Numerics (`psi_star/v81/run_log.txt`)

| line | statement | result |
|---|---|---|
| 1 | Theorem 78 (c) at z = −0.8 + 0.45i, direction 0.37 + 0.52i, (B, s) = (0.2, 1), (0.1 + 0.15i, 0.3 − 0.4i), ((0.05 − 0.02i)², 0.05 − 0.02i) | ≤ 9·10⁻³¹ |
| 2 | D1 at the two x: the V₋-component at four ν; \|ε(−1) + ε(R)\|; \|ε(−R) + s^h(R)/8\| | ≤ 2·10⁻³²; ≤ 1.3·10⁻³¹; ≤ 5·10⁻³² |
| 3 | D2: the three pairs of directions, five a, two x | ≤ 2·10⁻³⁰ |
| 3 | D2 for the means F°, U° | ≤ 9·10⁻³⁰ |
| 3 | control with the inverse direction ν = e^{−2πiu/x}, which is not the corresponding one (see the correction at the top) | 0.4 … 3 |

---

## 4. Open items

1. Proofs of D1 and D2. For D1: the lattice sums of the member (R², R) and their generating functions. For D2: the q-Borel transforms on the two sides are related by the kernel of the integrals. (Both are theorems by v82 to v84, and D2 holds for every pair of corresponding directions.)
2. The action of the law of the pair on the sums g_ν (Remark 4), which would turn the choice of the mean into a statement about S.
3. The rule of §0 item 5 for other members y of the family.
4. Unchanged: Theorem 66 in the picture of the generating functions; the modular completion (v77); the Borel structure of v74; the bounded remainder at R → +1 (v71).
5. An independent check.

## Scripts

`psi_star/v81/duality.py` (2 minutes), `run_log.txt` (complete output), `README.md`.
