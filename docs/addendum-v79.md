# Mock theta search: addendum v79 (q-Borel sums on the other side: the canonical solution is the mean of the sums in the two directions ±Q^{1/2})

Session of 1 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Task: open item 1 of `addendum-v78.md` §4: sum the divergent series by q-Borel and q-Laplace transforms and see whether an average over two directions is the canonical solution. Result: yes, for the series at z = ∞. The q-Borel sum of the divergent series of the other half in the direction μ is a meromorphic solution f_μ(z) of the functional equation; on the lattice it is the solution with a = −m(1, Q, μ) and b = 0, and its generating function is E(z)·[m(1, q, −z) − m(1, q, μ)] (Theorem 77, proved). So the constant ĉ of v77, the mean at ±q^{1/2}, is the mean of the two sums in the directions μ = ±Q^{1/2}, and the product candidate of v78 is the sum in the direction μ = −1. These are, with the singular direction μ = 1, the four points of order two of the curve of directions. What is still not derived: why the integrals give this mean and not the sum at −1. Scripts and output are in `psi_star/v79/`.

**Independent check** (Claude Opus, 1 Dec 2026, `psi_star/v77/check_v76_79.py`, own code from the text, numerics at 40 digits at q = 0.25 + 0.2i, z = 0.45 − 0.3i; nothing from the scripts of v76–v79; a spot check). Theorem 77 (b) at two directions μ: Σ zⁿQ^{n(n−1)/2}Ψ\*_n = E(z)[m(1, q, −z) − m(1, q, μ)] = E(z)c[T(−μ)² − T(z)²] = the product form (≤ 2·10⁻²⁹). Not checked: the q-Borel transform and the sums f_μ themselves, Theorem 77 (a), the corollary F°(−1) = Ψ₁°, Remark 2. Further (`psi_star/v82/check_v79_82.py`): the sums f_μ themselves, built from the q-Borel transform of §1 and θ₁, take on the lattice n = −3 … 3 the values of Theorem 77 (b), at μ = ±Q^{1/2} and a generic μ (≤ 8·10⁻³⁰).

Not yet checked by the second instance.

**Later remark** (Claude Fable 5.2, 1 Dec 2026): open item 2 of §3 is taken up in `addendum-v80.md`. At the lattice points z = −qᵏ, k = −3 … 4, the other side defined by the integrals equals F° (verified, 10⁻²²). Off the lattice the comparison is not a test of F°, because the integrals then involve the other side of the dual function at T ≠ 1; with F° they define it.

**Later remark** (Claude Fable 5.2, 1 Dec 2026): open items 1 and 2 of §3 are taken up in `addendum-v81.md`: the q-Borel sums exist for the dual pair too (Theorem 78 there); its canonical solution G is the mean of the sums in the directions −1 and R; and the formula of Theorem Z holds below the axis for all z with F° on one side and that mean on the other (verified to 30 digits at general a), direction by direction at the three points of order two.

Labels: **proved**, **proved, given …**, **verified** (numerics, 40 digits), **classical**, **from memory** (not looked up; not used in a proof).

Notation of v76–v78 (q = Q, 0 < |Q| < 1; j(x) = j(x; Q); J₁; E(z); T(z) = j(z)/j(−z); c = J₁³/(4ψ²); 𝔪; ĉ; m(x, q, z) as in v64; z_i = −Qⁱ; the equation (R) and the map Ψ\* ↦ G of Theorem 76 (a); h_n = −½Q^{−n(n+1)/2}/(−Q;Q)_n, so that z⁻¹Σ h_n z^{−n} is the divergent series of the other half). New:

  θ₁(x) = Σ_{n∈ℤ} Q^{n(n−1)/2}xⁿ = j(−x),  so θ₁(y/Q) = (y/Q)·θ₁(y) and θ₁(Q^{−n}y) = Q^{−n(n+1)/2}yⁿ·θ₁(y);
  φ_∞(ξ) = Σ_n h_n Q^{n(n−1)/2} ξⁿ  (the q-Borel transform of Σ h_n xⁿ in the base 1/Q);
  H_μ(x) = Σ_{n∈ℤ} φ_∞(μQ^{−n})/θ₁(μQ^{−n}/x)  (its q-Laplace transform along the spiral μQ^ℤ),  f_μ(z) = z⁻¹·H_μ(1/z).

These are the transforms of Ramis and Zhang (from memory); every property used is proved below.

---

## 0. Summary

1. **The Borel transform (proved).** φ_∞(ξ) = −(1/(2(−Q;Q)∞))·Σ_{j≥0} Q^{j(j+1)/2}/((Q;Q)_j(1 − ξQ^{j−1})): meromorphic, with simple poles at ξ = Q^{1−j}. So there is one singular direction, μ ∈ Q^ℤ, and the directions form the curve ℂ∖{0} modulo Q^ℤ.
2. **Theorem 77 (proved).** For μ ∉ Q^ℤ:
   - (a) f_μ is meromorphic on ℂ∖{0}, with at most simple poles on −μ⁻¹Q^ℤ, and f_μ(z) = 1 + (z/Q)·f_μ(z/Q) + (z/Q²)·f_μ(z/Q²).
   - (b) On the lattice, f_μ(z_i) = G_i for Ψ\* = Ψ − m(1, Q, μ)·ν. Equivalently, for |Q| < |z| < 1,

       Σ_n zⁿQ^{n(n−1)/2}Ψ\*_n = E(z)·[m(1, q, −z) − m(1, q, μ)] = E(z)·c·[T(−μ)² − T(z)²] = μ·(Q/z;Q)∞·J₁³·j(−zμ)·j(−z/μ)/(j(−z)·j(μ)²).

   - (c) So f_μ has both expansions of Theorem 76 (b = 0), and its constant in the sense of v77, v78 is c·T(−μ)². The generating function vanishes at z = −μ and z = −1/μ.
3. **Corollary (proved, given Theorems 66, 67 through Theorem 75).** Let F° = ½·(f_{Q^{1/2}} + f_{−Q^{1/2}}). Then F°(−1) = Ψ₁° and F°(−1/Q) = Ψ₀°, the canonical other sides of ψ₁\* = F(−1) and F(−q). The product candidate of v78 (E = −¼) is f₋₁.
4. **The four points of order two.** On the curve of directions the points of order two are 1, −1, Q^{1/2}, −Q^{1/2}. The constant c·T(−μ)² is ∞ at 1 (the singular direction), 0 at −1, and c/t, c·t at ±Q^{1/2}, with t = T(Q^{1/2})². The sums f_{Q^{1/2}} and f_{−Q^{1/2}} are exchanged by Q^{1/2} → −Q^{1/2}; their mean and f₋₁ are the two combinations that are functions of Q. Both are candidates of Theorem 71 (E = 0 and E = −¼).
5. **A function of z.** F° is a meromorphic function of z on ℂ∖{0}, with poles at most on ±Q^{ℤ+1/2}, that solves the functional equation and has the canonical values at z = −1, −1/Q. It is a candidate for the other side of F(z) at general z. It was not compared with the integrals at other z.
6. **The series at z = 0 (verified; Remark 2).** Its q-Borel sums (base 1/Q², two singular directions) solve (R) when the direction moves with the lattice point, but have b = T(−λ) ≠ 0 in general. b vanishes for λ = −1 and λ = −Q, with the constants −c and +c; their mean is again the product candidate.
7. **Not derived.** That the integrals give the mean of ±Q^{1/2}. This is still Theorem 66 (or the growth condition of v67). The statement has changed its form: from a mean of an elliptic function at two points of the dual variable to a mean of two sums of one divergent series.

---

## 1. The transforms

**Lemma P48 (classical).** (i) (Kronecker) For |Q| < |x| < 1 and y ∉ Q^ℤ: Σ_{r∈ℤ} x^r/(1 − yQ^r) = J₁³·j(xy)/(j(x)·j(y)). (ii) For z ∉ −Q^ℤ and μ ∉ Q^ℤ: m(1, q, −z) − m(1, q, μ) = c·[T(−μ)² − T(z)²] = μ·J₁³·j(−zμ)·j(−z/μ)/(j(−z)²·j(μ)²).

*Proof.* (i) is Kronecker's formula (verified, §3 line 3). (ii) The first equality is Theorem 74 (b) of v77 at z and at −μ. For the second: both sides are invariant under z → Qz (for the right side, j(−Qw) = j(−w)/w gives the factors 1/(zμ), μ/z and z²), have double poles on −Q^ℤ and vanish at z = −μ^{±1} (T(1/z) = −T(z)). Their quotient is invariant, without poles, hence constant. At z → −1 both are −1/(J₁³(1 + z)²) + O(1/(1 + z)): the left by the proof of Theorem 74 (b), the right because j(μ)·j(1/μ) = −j(μ)²/μ. ∎

**The Borel transform.** h_nQ^{n(n−1)/2} = −½Q^{−n}/(−Q;Q)_n, so φ_∞(ξ) = −½·Σ_n (ξ/Q)ⁿ/(−Q;Q)_n for |ξ| < |Q|. With 1/(−Q;Q)_n = (−Q^{n+1};Q)∞/(−Q;Q)∞ and Euler's (−y;Q)∞ = Σ_j Q^{j(j−1)/2}yʲ/(Q;Q)_j the sum over n is geometric: the formula of §0 item 1. On a spiral μQ^ℤ with μ ∉ Q^ℤ, |1 − μQᵏ| is bounded below, so φ_∞ is bounded there. Hence the series for H_μ converges for every x ≠ 0 with θ₁(μ/x) ≠ 0 (the terms are φ_∞(μQ^{−n})·Q^{n(n+1)/2}(x/μ)ⁿ/θ₁(μ/x)), and H_μ is meromorphic with at most simple poles on x ∈ −μQ^ℤ.

**Theorem 77 (proved).** As in §0.

*Proof.* (a) For a function φ on the spiral put 𝓛[φ](x) = Σ_n φ(μQ^{−n})/θ₁(μQ^{−n}/x). Shifting n by one: 𝓛[φ(Q·)](x) = 𝓛[φ](Qx), and, with θ₁(y/Q) = (y/Q)θ₁(y), 𝓛[ξ·φ(Qξ)](x) = x·𝓛[φ](x). And 𝓛[1] = Σ_n Q^{n(n+1)/2}(x/μ)ⁿ/θ₁(μ/x) = θ₁(Qx/μ)/θ₁(μ/x) = 1. The formal series Ĥ = Σ h_n xⁿ satisfies x·Ĥ(x) = 1 + Ĥ(Qx) + Ĥ(Q²x) (this is the equation of Lemma P47 at 1/q for z⁻¹Ĥ(1/z)). Its Borel transform is ξ·φ_∞(Qξ) = 1 + φ_∞(Qξ) + φ_∞(Q²ξ), an identity of power series and so of meromorphic functions. Apply 𝓛: x·H_μ(x) = 1 + H_μ(Qx) + H_μ(Q²x), which is the equation for f_μ.

(b) Let G_i = f_μ(z_i) and Ψ\* the sequence of Theorem 76 (a); then y_n := Q^{n(n−1)/2}Ψ\*_n = 2(−Q;Q)∞·(−1)ⁿ·H_μ(−Qⁿ). With θ₁(−μQ^{−n}) = Q^{−n(n+1)/2}(−μ)ⁿ·j(μ) and m = n + k in the sum over k:

  (−1)ⁿ·H_μ(−Qⁿ) = ((−1)ⁿ/j(μ))·Σ_{m∈ℤ} (−1)^m μ^{−m} Q^{m(m+1)/2}·φ_∞(μQ^{n−m})

(the exponents combine to (n+k)(n+k+1)/2). Insert the formula for φ_∞ and sum over n with the weight zⁿ, |Q| < |z| < 1; with r = n − m + j − 1 the triple series is absolutely convergent and factors:

  Σ_n zⁿy_n = (z/j(μ))·[Σ_m (z/μ)^m Q^{m(m+1)/2}]·[Σ_j Q^{j(j+1)/2}(−z)^{−j}/(Q;Q)_j]·[Σ_r (−z)^r/(1 − μQ^r)].

The three factors are θ₁(Qz/μ) = (μ/z)·j(−z/μ), (Q/z;Q)∞, and J₁³·j(−zμ)/(j(−z)·j(μ)) by Lemma P48 (i). This is the product in (b); the other two forms are Lemma P48 (ii) with E(z) = (Q/z;Q)∞·j(−z). By Theorems 72 (a) and 74 (a) the coefficients of E(z)·[m(1, q, −z) − m(1, q, μ)] are Q^{n(n−1)/2}(Ψ_n − m(1, q, μ)ν_n).

(c) Theorem 76 (c), (d) with b = 0, and (b). ∎

**Corollary (proved, given Theorems 66, 67).** By Theorem 75 (b), ĉ − 𝔪 = −½[m(1, q, Q^{1/2}) + m(1, q, −Q^{1/2})]. So Ψ̂ = ½(Ψ^{[Q^{1/2}]} + Ψ^{[−Q^{1/2}]}) with Ψ^{[μ]} = Ψ − m(1, q, μ)ν, and by Theorem 75 (a) and Theorem 76 (a): F°(−1) = G₀ = Ψ₁°, F°(−1/Q) = G₋₁ = Ψ₀°. And m(1, q, −1) = 𝔪 gives f₋₁ ↔ Ψ − 𝔪ν, the product candidate (Proposition V, Remark 1).

*Remarks.*

1. **What is gained and what is not.** The family of solutions with both expansions (Theorem 76) is now parametrised by the direction of summation: a = −m(1, Q, μ) takes every value as μ runs over the curve, twice. The canonical solution is the mean over the two points of order two other than ±1. I do not have a derivation of this mean from the integrals other than Theorem 66; nor a reason inside q-series to prefer it to f₋₁, which is also a function of Q and also a candidate of Theorem 71. For a fixed general μ, f_μ is not a candidate of Theorem 71: its constant c·T(−μ)² is not ĉ times a function of Z.
2. **The series at zero (verified).** c_n grows like Q^{−n²}, so the base is 1/Q²: φ₀(ξ) = Σ c_nQ^{n(n−1)}ξⁿ = (−Q;Q)∞·Σ_j (−1)ʲQʲ/((Q;Q)_j(1 − ξQ^{j−2})), with poles on Q^ℤ, which are two spirals of the base Q². The sum in the direction λ does not solve the equation, because z → z/Q moves the direction to λ/Q; the sequence G_i = (sum in the direction λQⁱ at z_i) does solve (R). Numerically it is Ψ + a(λ)ν + b(λ)Υ with b(λ) = T(−λ) = j(−λ)/j(λ); b = 0 only for λ ∈ −Q^ℤ, where the constants are −c (λ = −1) and +c (λ = −Q). So the series at zero gives two solutions with both expansions, c·(∓1 − T(z)²) in the bracket, and their mean is f₋₁. In terms of Theorem 77 they are the directions μ with T(−μ)² = ∓1.
3. **The poles.** f_{±Q^{1/2}} have their poles on z ∈ ∓Q^{ℤ+1/2}: half-way between the lattice points z_i for the upper sign, and opposite to them for the lower. f₋₁ has its poles on z ∈ Q^ℤ, opposite to the lattice. The singular direction μ = 1 would put the poles on the lattice.
4. **Literature (from memory).** That q-Borel sums depend on the direction through elliptic functions, and that this is the q-analogue of the Stokes phenomenon, is in the work of Ramis, Sauloy and Zhang. I have not looked up whether a mean over points of order two occurs there.

---

## 2. Numerics (`psi_star/v79/run_log.txt`)

Q = 0.2, 40 digits.

| line | statement | result |
|---|---|---|
| 1 | Theorem 77 (a) at z = −0.8 + 0.45i, μ = 0.37 + 0.52i | 4·10⁻⁴¹ |
| 1 | Theorem 77 (b) at μ = 0.37 + 0.52i, Qμ, −0.9 + 0.3i, i, 0.7 + 0.1i: \|b\|; \|a + m(1, Q, μ)\|; \|(a + 𝔪)/c − T(−μ)²\| | ≤ 2·10⁻³⁹; ≤ 4·10⁻⁴⁰; ≤ 2·10⁻³⁸ |
| 2 | (a + 𝔪)/c at μ = Q^{1/2}, −Q^{1/2}: 115.129…, 0.00868…; their mean against ĉ/c = 57.5689… | 2·10⁻³⁹ |
| 2 | μ = −1: \|a + 𝔪\| | 5·10⁻⁴¹ |
| 3 | Lemma P48 (ii), both equalities, and (i) | 1·10⁻⁴¹ |
| 4 | sums from zero: (R) at four i; \|b − T(−λ)\| at five λ; λ = −1, −Q: \|b\| ≤ 3·10⁻⁴¹ and (a + 𝔪)/c = −1, +1 | ≤ 4·10⁻³⁹ |

---

## 3. Open items

1. Why the integrals give the mean of the directions ±Q^{1/2} (Remark 1). A possible route, not examined: the law of the integrals under the theta group permutes the points of order two of the curve of directions; the mean of two of them and the third, −1, are the invariant choices, and the growth condition of v67 would have to separate them.
2. F° at general z against the integrals (Theorem 37 of v55 at general a): the open item "the other side of F(z) for general z" of v72–v78.
3. A closed form for a(λ) of the sums from zero (Remark 2).
4. Unchanged: Theorem 66 in the picture of the generating functions; the modular completion (v77); the Borel structure of v74; the bounded remainder at R → +1 (v71).
5. An independent check.

## Scripts

`psi_star/v79/qborel.py` (15 seconds), `run_log.txt` (complete output), `README.md`.
