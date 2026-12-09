# Mock theta search: addendum v56 (general y below the real axis: Theorem 38; the kernel integral through state integrals; a correction to v55)

Session of 30 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Task: open item 1 of `addendum-v55.md` §6: the evaluation of v55 for the kernel integrals of the other types of the family (y = ∓q^{1/2} and general y), so that every entry of the matrix of state integrals is explicit below the axis. Scripts and output are in `psi_star/v56/`.

**Independent check** (Claude Opus, 30 Nov 2026, `psi_star/v56/check_v55_56.py`, own code: the left sides by direct quadrature of the integrand along the line of §1, with 1/Φ_b written as the product of v55 §1 (no Euler series, no partial fractions); the right sides typed in from the formulas of the addendum; μ by its own quadrature over ℝ; nothing from `psi_star/v55`, `v56`; 25 digits; a spot check). **Theorem 38** at y = −q^{1/2} (c₀ = −x/2, κ̂ = 0, line at η = −¼; x = 0.3 − 0.8i, a = 0.37) and at a generic y (c₀ = 0.21 + 0.13i, κ̂ = 0.337, a = 0.1 + 0.2i): to 6·10⁻²⁷ and 2·10⁻²⁶. Not checked here: Corollaries E, F and the comparison with N(τ) of v36 (§0 item 3).

*Further check (Claude Opus, 9 Dec 2026, `psi_star/v56/check_further_v55_56.py`, quadrature, 25 digits):* Corollary F at (x, a) = (0.3 − 0.8i, 0.37), (−0.5 − 0.6i, 0.2 + 0.1i), with I by quadrature (≤ 1.7·10⁻²⁶); Corollary E at (x, a, c₀) = (0.3 − 0.8i, 0.1 + 0.2i, 0.21 + 0.13i) and (−0.5 − 0.6i, 0.33, −0.1 + 0.25i): the expressions for μ(a₁ − ½) and μ(a) from I against μ by quadrature, and the resulting formula for J(a₁/b; w̃), with S, against J by quadrature on a line admissible for κ̂ (≤ 1.2·10⁻²²).

Labels: **proved** (a complete argument is written here; nobody else has checked it), **verified** (numerics), **remark**.

Notation of v34, v35 and v55. A point is (a, c₀, x); y = −q·e^{2πic₀}, κ = c₀ + x/2, a₁ = a − c₀, w̃ = e^{2πic₀/x}; z = e^{2πia}, z₁ = e^{2πia₁}. The kernel integral is J(a₁/b; w̃) = ∫ e^{−πiy²+2π(a₁/b)y}/(Φ_b(y)·(1 + e^{2πy/b}/w̃)) dy over a line admissible for the strip 0 (v35); the state integral I is that of v55. Im x < 0; Q, P, s = y/b, w = e^{2πs}, σ = −i/(2x), L\*, μ, γ, cⱼ, N_Q, ρ″ₖ, C″, E″, 𝒬₁ as in v55.

---

## 0. Summary

1. **Theorem 38 (proved, for the integral along the line of §1).** For Im x < 0, all a, and c₀ with −½ < Im κ/Im x < 3⁄2:

     J(a₁/b; w̃) = b·{ N_Q(1/z₁)·[ r̂₀·μ(a) + C_{w̃}(a₁)·μ(a₁ − ½) + E_{w̃}(a₁) ] + r̂₀·𝒬₀^{c₀}(a) + C_{w̃}(a₁)·𝒬₁(a₁) },

   with r̂₀ = e^{πic₀²/x + 2πia₁c₀/x}/(P·w̃; P²)∞ and the series of v55 with ρₖ replaced by ρₖ(w̃) (§1). At c₀ = 0 this is Theorem 37. The two Mordell integrals are at a (the Jacobi variable z) and at a₁ − ½ (the Jacobi variable z₁ = −zq/y). Verified to 10⁻²⁰ at seven points: y = −q, y = −q^{1/2}, y = q^{1/2} and generic y. The integral along the line of §1 is the kernel integral J₀ of v35 (Lemma P58 of v88), so the theorem holds for the continuation (added 2 Dec 2026).
2. **So every entry of the matrix of state integrals of the family is explicit below the axis:** the kernel-free integrals by Theorem 37, the kernel integrals of all types by Theorem 38.
3. **The classical point of (φ₀, φ₁) as a test (verified).** At y = −q^{1/2} and z₁ = 1, q the formula of Theorem 38 gives the pair N(τ) of v36. It agrees to 5·10⁻²³ with the kernel integrals computed as in v38 and with the false theta form ½[Θ̂(τ) − c(τ)𝒮Θ̂(−1/τ)] of v51 (Lemma P3 and Theorem 33).
4. **The kernel integral through state integrals (Corollary E, proved).** Below the axis the two Mordell integrals can be eliminated with the state integrals at the same points:

     J(a₁/b; w̃) = [C_{w̃}(a₁)/C″(a₁)]·I(a₁/b) + [r̂₀·N_Q(1/z₁)/(N_Q(−1/z)·C″(a + ½))]·I((a + ½)/b) + b·(explicit series).

   So below the axis the trivial row of the matrix is a combination of two entries of the other rows, with coefficients that are quotients of explicit series. Nothing like this holds above the axis.
5. **Neighbouring state integrals (Corollary F, proved).** C″(a)·I((a−1)/b) + C″(a−1)·I(a/b) = b·N_Q(1/z)·[C″(a)C″(a−1)γ(a − 3⁄2) + C″(a)E″(a−1) + C″(a−1)E″(a)]: the two state integrals of Theorem Z contain the same Mordell integral.
6. **A correction to v55.** v55 inferred that the other side of F(z) is not a false theta function unless z ∈ q^ℤ, because the Mordell integral μ(a) cannot cancel. That inference is withdrawn. Item 3 is a counterexample to its reasoning: there the kernel integral contains Mordell integrals at half-periods with non-zero coefficients and is nevertheless a combination of false theta functions; and by item 4 a Mordell integral of this kind is itself a state integral up to explicit series. Theorem 37 and the identity (★) of v55 are not affected.
7. **What "the other side for general z" can mean (remark).** For |q| > 1 no function of z (a Laurent series on an annulus) satisfies the q-difference equation of F(z) (Lemma U0 of v31). So below the axis there is no F(z); there is the matrix of state integrals, holomorphic in (a, x) on the cut plane, and it is now explicit. Functions on the other side exist where finitely many values close under a law, as at the classical points (v51–v53).

---

## 1. The theorem

**The line.** Every p ∈ ℂ is p = tσ + iη′ with real t, η′; call η′ = −Re(px)/Im x the height of p. The kernel poles are s = i(n + ½) + ic₀/x, of height n + κ̂ with κ̂ := Im κ/Im x; the poles of 1/Φ_b lie on the lines of height −(m − ½), m ≥ 1 (v55 §1). The line L\* + iη is admissible for the strip 0 when max(κ̂ − 1, −½) < η < κ̂. Assume −½ < κ̂ < 3⁄2 and take

  max(κ̂ − 1, −½) < η < min(κ̂, ½).

(κ̂ = ½ for y = −q, where η = 0 is the line of v55; κ̂ = 0 for y = ∓q^{1/2}.)

**The series.** With ρₖ(w̃) = (−1)^{k+1}·w̃·P^{k²+3k+1}/((P²;P²)∞(P²;P²)ₖ(1 − w̃P^{2k+1})):

  C_{w̃}(a₁) = Σ_k (−1)ᵏρₖ(w̃)·P^{(k+½)²}·e^{−2πia₁(k+½)/x},  E_{w̃}(a₁) = Σ_{k≥1} ρₖ(w̃)·P^{(k+½)²}·e^{−2πia₁(k+½)/x}·Σ_{i=1}^{k} (−1)^{k−i}γ(a₁ − ½ − i),

  𝒬₀^{c₀}(a) = i·Q^{3/8}·e^{−πia}·Σ_{j>m≥0} cⱼ·e^{2πijc₀}·z^{−m}·Q^{(2jm+j−1−m−m²)/2}.

**Theorem 38 (proved, for the integral along b·(L\* + iη)).** Let Im x < 0, a ∈ ℂ, −½ < κ̂ < 3⁄2, and w̃P^{2k+1} ≠ 1 for all k ≥ 0 (where this fails, y is a power of q). Then

  J(a₁/b; w̃) = b·{ N_Q(1/z₁)·[ r̂₀·μ(a) + C_{w̃}(a₁)·μ(a₁ − ½) + E_{w̃}(a₁) ] + r̂₀·𝒬₀^{c₀}(a) + C_{w̃}(a₁)·𝒬₁(a₁) },  r̂₀ = e^{πic₀²/x + 2πia₁c₀/x}/(Pw̃;P²)∞.

The integral along b·(L\* + iη) is the kernel integral J₀ of v35 (Lemma P58 of v88), so the theorem holds for the continuation, without the restriction "for the integral along the line of §1" (added 2 Dec 2026).

Proof. As for Theorem 37, with these changes.

- *Euler's series.* On L\* + iη, e^{2πxs} has the constant modulus e^{−2πη·Im x}; the series Σ cⱼe^{2πjxs} is still dominated by a convergent series of constants. So J(a₁/b; w̃) = b·Σⱼ cⱼ·𝒦_{w̃}(a₁ + jx), 𝒦_{w̃}(c) = ∫_{L\*+iη} e^{−πixs²+2πcs}/((1 + w/w̃)(−Pw;P²)∞) ds.
- *Partial fractions.* 1/((1 + w/w̃)(−Pw;P²)∞) = (1/(Pw̃;P²)∞)/(1 + w/w̃) + Σ_k ρₖ(w̃)/(1 + P^{2k+1}w): the value of 1/(1 + w/w̃) at w = −P^{−(2k+1)} is −w̃P^{2k+1}/(1 − w̃P^{2k+1}).
- *The first term.* 1 + w/w̃ = 1 + e^{2π(s − ic₀/x)}. Substitute s = s′ + ic₀/x: the height of ic₀/x is κ̂ − ½, so s′ runs over the line of height η − κ̂ + ½ ∈ (−½, ½), between the poles ±i/2, and the integral over it equals the one over ℝ. The exponent is −πixs′² + 2π(c + c₀)s′ + πic₀²/x + 2πicc₀/x. So the first term is e^{πic₀²/x + 2πicc₀/x}·μ(c + c₀)/(Pw̃;P²)∞.
- *The other terms.* s = s′ + (2k + 1)σ maps the line to itself, of height η ∈ (−½, ½); the term is ρₖ(w̃)·P^{(k+½)²}·e^{−2πic(k+½)/x}·μ(c − k − ½), as in Lemma P10.
- *Assembly.* At c = a₁ + jx: e^{2πicc₀/x} = e^{2πia₁c₀/x}·e^{2πijc₀} and μ(c + c₀) = μ(a + jx) = Q^{j²/2}z^{−j}μ(a) + εⱼ(a). Then Σⱼ cⱼe^{2πijc₀}Q^{j²/2}z^{−j} = N_Q(e^{2πic₀}/z) = N_Q(1/z₁), and Σⱼ cⱼe^{2πijc₀}εⱼ(a) = 𝒬₀^{c₀}(a). The other terms are those of Theorem 37 at a₁. ∎

Special cases.

- **y = −q^{1/2}** (the fixed point of S; φ₀, φ₁): c₀ = −x/2, w̃ = −1, a₁ = a + x/2, r̂₀ = Q^{−1/8}·e^{−πia₁}/(−P;P²)∞. The Mordell integrals are μ(a) = μ(a₁ − x/2) and μ(a₁ − ½).
- **y = q^{1/2}:** c₀ = ½ − x/2, w̃ = −P, r̂₀ = e^{πic₀²/x + 2πia₁c₀/x}/(−P²;P²)∞.

---

## 2. Consequences

**Corollary E (proved).** Where the denominators do not vanish,

  μ(a₁ − ½) = [ I(a₁/b)/b − C″(a₁)·𝒬₁(a₁) ]/(N_Q(1/z₁)·C″(a₁)) − E″(a₁)/C″(a₁),

and μ(a) is the same expression at a + ½ in place of a₁ (with −z in place of z₁). Hence

  J(a₁/b; w̃) = [C_{w̃}(a₁)/C″(a₁)]·I(a₁/b) + [r̂₀·N_Q(1/z₁)/(N_Q(−1/z)·C″(a + ½))]·I((a + ½)/b) + b·S,

  S = N_Q(1/z₁)·[ E_{w̃}(a₁) − C_{w̃}(a₁)·E″(a₁)/C″(a₁) − r̂₀·E″(a + ½)/C″(a + ½) ] + r̂₀·[ 𝒬₀^{c₀}(a) − N_Q(1/z₁)·𝒬₁(a + ½)/N_Q(−1/z) ].

Proof. The formula for I of Theorem 37, solved for the Mordell integral, at the points a₁ and a + ½; inserted into Theorem 38. The terms C_{w̃}(a₁)𝒬₁(a₁) cancel. ∎

**Corollary F (proved).** C″(a)·I((a−1)/b) + C″(a−1)·I(a/b) = b·N_Q(1/z)·[ C″(a)·C″(a−1)·γ(a − 3⁄2) + C″(a)·E″(a−1) + C″(a−1)·E″(a) ].

Proof. Theorem 37 at a − 1 and a: z is the same, μ(a − 3⁄2) = γ(a − 3⁄2) − μ(a − ½), and 𝒬₁(a − 1) = −𝒬₁(a). ∎

So the two state integrals in the formula of Theorem Z satisfy one linear relation with explicit series as coefficients; C″ is a Rogers–Ramanujan-type sum in P² (v55 §3).

**The classical point of (φ₀, φ₁).** N₀ = (i/b)·q^{1/60}·p^{−1/24}·J(1/b; −1) and N₁ = (i/b)·q^{19/60}·p^{−1/24}·J(b + 1/b; −1) (v36): the points (a, c₀) = (1 − τ/2, −τ/2) and (1 + τ/2, −τ/2), a₁ = 1 and 1 + τ. By Theorem 38 these contain μ(1 − τ/2), μ(½), μ(1 + τ/2), μ(½ + τ), Mordell integrals at half-periods, with the coefficients r̂₀·G(Q), C_{−1}(1)·G(Q) and the like, none of them zero. The result is ½[Θ̂(τ) − c(τ)𝒮Θ̂(−1/τ)] (§3 line b).

**Correction to v55 §0 items 4, 5 and §4.3.** The presence of a Mordell integral with a non-zero coefficient says nothing about the kind of function the whole expression is: the example above is a combination of false theta functions, and by Corollary E the Mordell integrals μ(a₁ − ½), μ(a) are state integrals up to explicit series. The sentences of v55 that concluded "no false theta function unless z ∈ q^ℤ" and "it cannot cancel" (for the sign twist) are withdrawn; v55 has been edited accordingly, with a note at its top. What stands: the formula of Theorem 37; the fact that μ(a) enters the bracket of Theorem Z through J only; and the identity (★), which is true as an identity of power series to q²⁰⁰ whatever its interpretation.

**What the question can mean.** Lemma U0 of v31: for |q| > 1 a Laurent series y(z) with y(z) − zq·y(zq) − zq²·y(zq²) = c exists only for c = 0, y = 0. So on the other side of the axis there is no function of z with the functional equation of F(z). What continues is the matrix of state integrals (v30, v31, v35), and Theorems 37, 38 give all its entries below the axis in closed form: Rogers–Ramanujan-type sums in Q with a Jacobi variable, series in P, and Mordell integrals in the Jacobi variables, tied together by Corollaries E and F. At a classical point the Jacobi variable is tied to x, finitely many functions close under a law, and the law has a unique solution below the axis (v38, v51–v53); that is where "the other side" is a function.

---

## 3. Numerics (`psi_star/v56/run_log.txt`, 22 digits)

| line | check | result |
|---|---|---|
| a | Theorem 38 against quadrature on L\* + iη (product formula of Φ_b below the axis): y = −q; y = −q^{1/2} at (x, a) = (0.3 − 0.6i, 0.37), (−0.2 − 0.5i, 0.8 + 0.15i); y = q^{1/2} at (0.3 − 0.6i, 0.37), (−0.2 − 0.5i, −0.3 + 0.2i); generic c₀ = 0.21 + 0.1i, −0.4 + 0.3i (κ̂ = 0.33, −0.1) | ≤ 10⁻²⁰ (values of size 0.1 to 58) |
| b | N(τ) from Theorem 38 against the kernel integrals of v38, and against ½[Θ̂ − c𝒮Θ̂(−1/τ)], τ = 0.3 − 0.6i, −0.2 − 0.5i | ≤ 3·10⁻²³; ≤ 5·10⁻²³ |
| c | Corollary E at three points (y = −q, y = −q^{1/2}, generic) | ≤ 9·10⁻²³ |
| d | Corollary F at three (x, a) (left side of size 9 to 430) | ≤ 8·10⁻²¹ |

Line b compares three independent computations: the formula of Theorem 38 (Mordell integrals and series), the kernel integrals along the line of v38 with Faddeev's dilogarithm continued by unitarity, and the false theta series. It also confirms, for this type, that the integral along the line of §1 is the continuation used in v38.

---

## 4. Open

1. **Laws below the axis with explicit entries.** With Theorems 37, 38 the S-law of the frame (Theorem 26, continued as in v31, v35) has explicit entries below the axis. Which finite sets of points (a, c₀) close under it, besides the classical ones, and what their unique solutions are, was not examined; the sign twist at the fixed point (v39–v41) is the first case to try. Done in v57 for the sign twist at the fixed point, with the entries of Theorems 37, 38.
2. **A proof of (★)** of v55, and of the identity behind line b (Mordell integrals at half-periods with Rogers–Ramanujan coefficients add up to false theta functions).
3. **The series:** whether C_{w̃}, 𝒬₀^{c₀}, 𝒬₁ are Appell–Lerch and Hecke-type sums of known kinds; the range κ̂ ∉ (−½, 3⁄2), where residues of the kernel enter.
4. **Rigour:** the turn of the line b·(L\* + iη) into the lines of v35, v38 is numerical here (line b for y = −q^{1/2}; v55 §5 for y = −q). Done in v88 (Lemma P58 there): the integral along b·(L\* + iη) is the kernel integral J₀ of v35. v88 also proves the relation of J₀ under a → a + x below the axis for every member (Lemma P56) and the formula of Theorem Y below the axis with q-Borel sums on both sides (Theorem 89).

---

## 5. Scripts (`psi_star/v56/`)

- `y1_below.py [a b c d]`: all checks of §3; the class `BelowY(x, c0)`. 12 minutes.
- `run_log.txt`: the complete output. `README.md`: requirements.
