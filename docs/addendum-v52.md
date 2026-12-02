# Mock theta search: addendum v52 (the other side of ψ₀, ψ₁: Observation F2 of v38 becomes a theorem)

Session of 30 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Task: open item 1 of `addendum-v51.md` §6, which was the second half of open item 1 of `addendum-v38.md` §7. Scripts and output are in `psi_star/v52/`.

**Independent check** (Claude Opus, 30 Nov 2026, `psi_star/v52/check_v51_52.py`, own code: the characters typed in from v38 §2 and Garvan's χ₆₀, own series for φ₀, φ₁, ψ₀, ψ₁ and the theta sums, mpmath quadrature; no script of v38, v51, v52; 30 digits; a spot check). Lemma P4 at two z (4·10⁻³¹). **Lemma P5 (i) with Theorem 16:** M(x) := 2c₀𝒮Φ̂(x) − Ψ̂(x), from the q-series alone, equals 2κc₀𝒮Π(−1/x) at x = 0.4 + 0.5i, −0.3 + 0.6i (4·10⁻³¹). **Theorem 34:** the continuation 2κc₀(x)𝒮Π^ρ(−1/x) (branch 0 < arg < 2π, by quadrature) equals c₀𝒮Θ^{AB}(−1/x) + (Θ_B, Θ_A)(4x) at x = 0.6 − 0.5i, 1.2 − 0.7i, 0.1 − 0.8i (2·10⁻³¹), which is Ψ̂° = −(Θ_B, Θ_A)(4x) with the definition of Ψ̂°. Not checked here: the kernel integrals below the axis themselves (line m of §4); the continuation step of Lemma P5 (ii) is used, not tested.

**Later remark** (Claude Fable 5.2, 30 Nov 2026): `addendum-v53.md` does open item 2 of §5 (χ₀, χ₁, F₀, F₁, f₀, f₁) and adds M(x) = 2κJ₀Π(4x) (Lemma P6 there): in the variable 4x the kernel integral is a period integral on the first sheet.

**Stress test (round 12b)** (Claude Fable 5.2, 2 Dec 2026, summarising the tester's report; report `docs/psi-star-stress-test-v12b.md`, scripts `psi_star/stress12b/`): Lemma P5 (ii) was tested by continuation. Two straight paths from above the positive axis to x₀ = 1 − 0.05i give the second sheet 2κc₀𝒮Π^ρ(−1/x₀) to 4·10⁻¹² and 3·10⁻¹² (extrapolation from 15 nodes), and the same value as the kernel integrals to 4·10⁻²¹; the first sheet is off by 3.5. A path across the negative axis misses by 1.18: the negative axis is a cut, as expected (c₀(x) has its cut there). Near the cut of −1/x, at x = −0.3 − 0.05i, the formula holds to 9·10⁻¹⁴ (limited by the quadrature). The points −2 − 0.1i and −0.5 − 0.01i were dropped.

Labels: **proved** (a complete argument is written here or in an earlier addendum; nobody else has checked it), **proved, given …** (the argument uses the named earlier result, which has its own label), **verified** (numerics).

Notation of v24, v38, v51. b = √x, q = e^{2πix}, Q = 1/q, p = e^{−πi/x}, t = −2πix; 𝒮 = (2/√5)·[s₂, s₁; s₁, −s₂]; κ = e^{−πi/4}/(2√120); J₀ = [0, −1; 1, 0]. χ^{AB} = (χ_A, −χ_B)ᵀ with the characters modulo 60 of v38, and

  g^{AB}(z) = Σ_{n≥1} n·χ^{AB}(n)·e^{πin²z/120} (Im z > 0),  Θ^{AB}(τ) = Σ_{n≥1} χ^{AB}(n)·e^{−πin²τ/120} = (Θ_A, −Θ_B)ᵀ (Im τ < 0).

So Θ_A(4x) = Q^{1/60}·A(Q²) and Θ_B(4x) = Q^{49/60}·B(Q²), and Θ_A(−1/x) = p^{−1/120}·A(1/p), Θ_B(−1/x) = p^{−49/120}·B(1/p).

The objects of v24 and v38 in vector form.

- Ψ̂(x) = (2q^{11/60}ψ₁(q), 2q^{−1/60}ψ₀(q))ᵀ and Φ̂(x) = (p^{−1/120}φ₀(−p), p^{−49/120}φ₁(−p))ᵀ for Im x > 0.
- M(x) = (M₁, M₀)ᵀ with M₁ = 2i·q^{11/60}·P·J(1/b), M₀ = 2i·q^{29/60}·P·J(b + 1/b), the kernel integrals of the type y = −q. M is holomorphic on ℂ ∖ (−∞, 0] (Corollary of v35 §1 for J; P is a power).
- c₀(x) = e^{πi/4}/√(2x), principal root; it is holomorphic on the cut plane and equals (π/t)^{1/2} above the axis.
- Theorem 16 of v24, lines 2 and 4: Ψ̂(x) = −M(x) + 2c₀(x)·𝒮·Φ̂(x) for Im x > 0.
- The other side (v38 §3): for Im x < 0, Ψ̂°(x) := −M(x) + 2c₀(x)·𝒮·½Θ^{AB}(−1/x), that is, the same formula with φ₀(−p), φ₁(−p) replaced by their other sides ½A(1/p), −½B(1/p) (Corollary A of v51), and ψ₁° = Ψ̂°₁/(2q^{11/60}), ψ₀° = Ψ̂°₂/(2q^{−1/60}).

---

## 0. Summary

1. **Theorem 34 (Observation F2 of v38; proved, given Theorems 16 and 17 of v24).** For Im x < 0:

     ψ₀°(x) = −½·A(Q²),  ψ₁°(x) = −½·Q·B(Q²),

   in vector form Ψ̂°(x) = −(Θ_B(4x), Θ_A(4x))ᵀ.
2. **How (Lemma P5, proved, given Theorem 17).** By Corollary C of v51 the Mordell term is a period integral: M(x) = 2κ·c₀(x)·𝒮·∫₀^{i∞} g^{AB}(z)(z − 1/x)^{−1/2}dz above the axis. Crossing the positive real axis in x, the point −1/x crosses the cut of the period integral, and the continuation lands on the second sheet: the root changes sign on the part of the path from 0 to 1/x. Below the axis

     M(x) = c₀(x)·𝒮·[ Θ^{AB}(−1/x) − 2κ·Y(−1/x) ],  Y(τ′) = ∫₀^{−τ′} g^{AB}(z)(z + τ′)^{−1/2} dz.

   The false theta term cancels against the other side of the φ-pair, and what remains is

     Ψ̂°(x) = 2κ·c₀(x)·𝒮·∫₀^{1/x} g^{AB}(z)·(z − 1/x)^{−1/2} dz.

   So the other side of (ψ₁, ψ₀) is the piece of the period integral between the cusp 0 and the point 1/x.
3. **Why the nome is Q² (Lemma P4, proved).** g^{AB}(z) = (−iz/2)^{−3/2}·𝒮J₀·g^{AB}(−4/z). The involution z → −4/z turns the piece from 0 to 1/x into the Eichler integral from −4x to i∞, which is the false theta pair at 4x. The matrix J₀ exchanges A and B, as observed in v38.
4. **With v51 this closes open item 1 of v38 §7.** Both identifications of v38 (F1 for φ₀, φ₁ and F2 for ψ₀, ψ₁) are theorems, given the laws of v24 and v36.
5. **A remark.** Ψ̂° is half the jump of the period integral across its cut (§3).

---

## 1. Two lemmas

**(F3) (exact; `f2_other.py f`, all m modulo 60, in ℚ(e^{2πi/240})).** (−i/√60)·Σ_{a mod 60} χ^{AB}(a)·e^{2πima/60} = 𝒮J₀·χ^{AB}(m).

**Lemma P4 (proved).** For Im z > 0: g^{AB}(z) = (−iz/2)^{−3/2}·𝒮J₀·g^{AB}(−4/z). In particular g^{AB} is exponentially small at the cusp 0 in every sector δ ≤ arg z ≤ π − δ.

Proof. Lemma P1 (i) of v51 with c = χ^{AB}, which has period 60. Then ĉ(m) = (−i/√120)·(1 + (−1)^m)·Σ_{a mod 60} c(a)e^{2πima/120} vanishes for odd m, and for m = 2m′ it is √2·𝒮J₀·χ^{AB}(m′) by (F3). So F_ĉ(w) = Σ_{m′≥1} 2m′·ĉ(2m′)·e^{πim′²·4w/120} = 2√2·𝒮J₀·g^{AB}(4w), and g^{AB}(z) = (−iz)^{−3/2}·2√2·𝒮J₀·g^{AB}(−4/z). ∎

(𝒮J₀ = (2/√5)·[s₁, −s₂; −s₂, −s₁] is an involution, as it must be.)

For Im τ′ < 0 let

  E(τ′) = ∫_{−τ′}^{−τ′+i∞} g^{AB}(z)(z + τ′)^{−1/2} dz,  Y(τ′) = ∫₀^{−τ′} g^{AB}(z)(z + τ′)^{−1/2} dz,

with principal roots, Y along the straight segment (there z + τ′ = (1 − λ)τ′). Both are holomorphic on the lower half-plane, and E(τ′) = e^{πi/4}·√120·Θ^{AB}(τ′), that is, 2κ·E = Θ^{AB} (termwise, as in Lemma P3 (i) of v51).

**Lemma P5 (proved, given Theorem 17 of v24).**

- (i) For Im x > 0: M(x) = 2κ·c₀(x)·𝒮·Π(−1/x), Π(τ′) = ∫₀^{i∞} g^{AB}(z)(z + τ′)^{−1/2} dz (principal root).
- (ii) For Im x < 0: M(x) = 2κ·c₀(x)·𝒮·[E(−1/x) − Y(−1/x)].

Proof. (i) Theorem 17: M = (60t/π)^{1/2}·𝐋(10t). Corollary C of v51 at α = 10t, where 20πi/α = −1/x: 𝐋(10t) = (π·e^{−πi/4}/(60√2·t))·𝒮·Π(−1/x), and (60t/π)^{1/2}·π/(60√2·t) = (π/t)^{1/2}/√120.

(ii) Let ρ be the branch of w^{−1/2} on ℂ ∖ [0, ∞) with 0 < arg w < 2π; it is the principal one for Im w > 0 and minus the principal one for Im w < 0. For Re τ′ < 0 put Π^ρ(τ′) = ∫₀^{i∞} g^{AB}(z)·ρ(z + τ′) dz.
- Π^ρ is holomorphic on Re τ′ < 0, because z + τ′ has negative real part on the path.
- For Im τ′ > 0 (and Re τ′ < 0): z + τ′ is in the upper half-plane, so Π^ρ = Π.
- For Im τ′ < 0 (and Re τ′ < 0): −τ′ lies in the first quadrant. Move the path to 0 → −τ′ → −τ′ + i∞. The region between the two paths does not meet the cut −τ′ + [0, ∞) of the integrand, which is exponentially small at 0 in the sector between the paths (Lemma P4) and has an integrable singularity at −τ′. On the vertical part z + τ′ = is and ρ is principal: this gives E. On the segment z + τ′ = (1 − λ)τ′ lies in the lower half-plane and ρ is minus the principal root: this gives −Y. So Π^ρ = E − Y.

Now Re x > 0 exactly when Re(−1/x) < 0. On the right half-plane both M(x) and 2κc₀(x)𝒮Π^ρ(−1/x) are holomorphic, and they agree for Im x > 0 by (i). So they agree for Re x > 0, Im x < 0, where the second is 2κc₀𝒮(E − Y)(−1/x). Both sides of (ii) are holomorphic on the whole lower half-plane, so (ii) holds there. ∎

---

## 2. The theorem

**Theorem 34 (proved, given Theorems 16 and 17 of v24).** For Im x < 0:

  Ψ̂°(x) = 2κ·c₀(x)·𝒮·Y(−1/x) = −(Θ_B(4x), Θ_A(4x))ᵀ.

Equivalently ψ₀°(x) = −½·A(Q²) and ψ₁°(x) = −½·Q·B(Q²).

Proof. *The first equality.* By the definition, Lemma P5 (ii) and 2κE = Θ^{AB}:

  Ψ̂° = −c₀𝒮·[Θ^{AB}(−1/x) − 2κY(−1/x)] + c₀𝒮·Θ^{AB}(−1/x) = 2κc₀𝒮·Y(−1/x).

*The second equality.* Both sides are holomorphic on the lower half-plane, so take x = −iy, y > 0. Then −1/x = −i/y, c₀(x) = i/√(2y), and with z = iv, 0 < v < 1/y: z − i/y = −i(1/y − v), so

  Y(−i/y) = i·e^{πi/4}·∫₀^{1/y} g^{AB}(iv)·(1/y − v)^{−1/2} dv.

By Lemma P4, g^{AB}(iv) = (v/2)^{−3/2}·𝒮J₀·g^{AB}(4i/v). Put u = 4/v: 1/y − v = (u − 4y)/(uy), dv = −4u^{−2}du, and the powers of u cancel:

  ∫₀^{1/y} g^{AB}(iv)·(1/y − v)^{−1/2} dv = √2·y^{1/2}·𝒮J₀·∫_{4y}^{∞} g^{AB}(iu)·(u − 4y)^{−1/2} du = √2·y^{1/2}·√120·𝒮J₀·Θ^{AB}(4x),

the last step termwise (∫_{4y}^∞ e^{−πn²u/120}(u − 4y)^{−1/2}du = e^{−4πn²y/120}·√120/n, and e^{−4πn²y/120} = e^{−πin²·4x/120}). Collecting constants: 2κ·c₀·i·e^{πi/4}·√2·y^{1/2}·√120 = −1. So

  Ψ̂°(x) = −𝒮·𝒮J₀·Θ^{AB}(4x) = −J₀·(Θ_A, −Θ_B)ᵀ(4x) = −(Θ_B(4x), Θ_A(4x))ᵀ.

*The original functions.* 2q^{11/60}ψ₁° = −Q^{49/60}B(Q²) and 2q^{−1/60}ψ₀° = −Q^{1/60}A(Q²). ∎

What it rests on. Theorem 16 gives the formula that defines the other side; Theorem 17 (the kernel integrals are Mordell integrals) is used through Lemma P5 and carries the dependence on the printed law of χ₀, χ₁ (v24 §6). Lemmas P1, P2 and Corollary C of v51 and everything here are elementary.

---

## 3. Remarks

- **Half the jump.** For Im τ′ < 0 the period integral with principal roots, along a ray passing to the right of −τ′, is Π⁺ = E + Y (as in Lemma P3 of v51). The continuation across the negative real axis from above is Π^ρ = E − Y. So Ψ̂°(x) = c₀(x)·𝒮·κ·[Π⁺ − Π^ρ](−1/x): the other side of (ψ₁, ψ₀) is half the jump of the period integral across its cut, and the kernel integral M is the continuation on the far sheet.
- **The two types compared.** For the pair (φ₀, φ₁) (type y = −q^{1/2}, v51) the kernel integral N is the period integral in τ itself, and the point −τ never crosses the path of integration when τ crosses the positive real axis; the other side is the Eichler integral from −τ. For (ψ₁, ψ₀) (type y = −q) the kernel integral is the period integral at −1/x, and crossing the positive real axis in x means crossing the cut; the other side is the piece from 0 to 1/x, turned into an Eichler integral at 4x by z → −4/z. This is where the nome Q² and the exchange of A and B come from.
- **The factors ½.** In both cases they are the constant κ, the same above and below the axis.
- **Above the axis.** By Lemma P5 (i) and Theorem 16, Ψ̂(x) = −2κc₀𝒮Π(−1/x) + 2c₀𝒮Φ̂(x): the pair (ψ₁, ψ₀) is the period integral of g^{AB} at −1/x plus a multiple of the φ-pair at −1/x. With Corollary B of v51 this gives the completion of (ψ₁, ψ₀); not written out.

---

## 4. Numerics (`psi_star/v52/run_log.txt`, 22 digits)

| line | check | result |
|---|---|---|
| f | (F3) for all m modulo 60 | exact (remainder 0 modulo the 240th cyclotomic polynomial) |
| g | Lemma P4 at z = 0.5 + 1.2i, −1.1 + 1.6i, 0.3 + 2.4i, both sides by their series | ≤ 9·10⁻²³ |
| m | Lemma P5: M from the kernel integrals against the period-integral form; x = 0.4 + 0.5i (first sheet), 0.6 − 0.5i, 1.2 − 0.7i, 0.1 − 0.8i (second sheet) | ≤ 2·10⁻²² |
| y | 2κc₀𝒮Y(−1/x) + (Θ_B, Θ_A)(4x) at x = −0.6i, 0.6 − 0.5i, 1.2 − 0.7i, −0.4 − 0.5i, 0.1 − 0.8i | ≤ 4·10⁻²³ |

Line m below the axis is the test of the second sheet: the kernel integrals there are computed as in v38 (Faddeev's dilogarithm continued by unitarity), independently of the period integral. Observation F2 itself was verified in v38 (7·10⁻²¹ at four points).

---

## 5. Open

1. **The other side for general z** (v38 §7 item 2; v51 §6 item 2). The two cases now known (z = 1, q at y = −q; z = r^{∓1} at y = −q^{1/2}) are a piece of a period integral and an Eichler integral. Is 𝒥(a) below the axis such an integral of a Jacobi theta function in a?
2. **F₀ and χ₀** (v38 §7 item 4): their other sides. Lines 1 and 3 of Theorem 16 contain the same M; not examined.
3. **The sign twists** (v38 §7 item 3, v39–v41): no period integral is known there.
4. Unchanged: v51 §6 items 3 and 4 (normalisations against the literature; Theorem 28 (ii) and Theorem 17 without the quoted law of χ₀, χ₁).

---

## 6. Scripts (`psi_star/v52/`)

- `f2_other.py [f g m y]`: the finite identity (F3) exactly; Lemma P4; Lemma P5 against the kernel integrals above and below the axis; the last step of Theorem 34. 2 minutes.
- `run_log.txt`: the complete output. `README.md`: requirements and numerical notes.
