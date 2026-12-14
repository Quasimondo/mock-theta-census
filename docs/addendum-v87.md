# Mock theta search: addendum v87 (the law of the pair off the lattice: q-Borel sums on both sides in every direction, and the sign of the pairing)

Session of 1 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Task: finding 3 of stress test round 9: Theorem 84 of v84 was tested, and is stated, only at the two lattice points, where the sums cannot tell a direction from its inverse. Result: the law of the pair holds for all z, with the q-Borel sums of the pair on both sides, direction by direction (Theorem 88). This fixes the sign. In the variables of v84 the direction β at the modulus u corresponds to −β/u at −1/u, not to β/u as Theorem 84 is written; in the variable x of Theorem 83 the map is the same as there, α ↦ α/x. With the sign of v84 the law fails off the lattice by 0.3 to 4. The proof follows Theorems 82 and 83 and is shorter, because Theorem 84 supplies the lattice points for all directions at once; it rests on one relation of the kernel integral below the axis that I take as the continuation of a proved identity. Scripts and output are in `psi_star/v87/`.

**Independent check** (Claude Opus, 14 Dec 2026, `psi_star/v87/check_v87.py`, 22 digits; own code from `psi_star/v88/check_lib_v88.py` (integrals by quadrature, q-Borel sums, flat solutions); the formulas typed in from the text in its own notation ν_c, j₀, i₀, i₁, Φ♮, κ♮; nothing from `pair_law.py` or `stress12a`). **Theorem 88** at x = 0.3 − 0.6i, −0.4 − 0.7i, three a and α = 0.2 + 0.1i, −0.33 + 0.27i, 0.71 − 0.05i, ½: relative differences ≤ 1.9·10⁻²²; with the sign of v84 the law fails by 0.28 to 1.75 except at α = ½, where both pairings agree (≤ 8·10⁻²³); at the lattice points a = ½, ½ + x both signs hold (≤ 2·10⁻²²). **Lemma P54**: (a) ≤ 4.4·10⁻¹⁹ (L_R·i₁), the three relations of (b) ≤ 1.7·10⁻²¹. **Lemma P55**: 𝒦♮[n_P]/n_R is the same at three a and equals κ♮ = x·ρ₊·Π_R·J_Q³/(Π_P·J_{P²}³), and κ♮ equals the closed form (−P;P²)∞/(x(−R;Q)∞) of v91, all ≤ 3.3·10⁻²². The Corollary of §0 item 2, U°_R = Φ♮[U°_P] at two general a, and the correspondence of the points of order two μ = −1, R, −R ↦ ν = P, −1, −P: ≤ 1.8·10⁻²². Steps 1 to 4 of the proof of Theorem 88 were read; no gap. No slips of mine.

**Stress test (round 12a)** (Claude Fable 5.2, 2 Dec 2026, summarising the tester's report; report `docs/psi-star-stress-test-v12a.md`, scripts `psi_star/stress12a/`): Theorem 88 holds direction by direction off the lattice, at 45 points (three x, five z, three α), to 1.3·10⁻²⁹. With the pairing of Theorem 84 as first written (ν → 1/ν) it fails at every one of these points: by 0.1 to 9.5 at generic z and α, and by less where it should, down to 1.1·10⁻⁴ at distance 10⁻³ from the lattice point −1/Q. So the correction of the sign made here is confirmed, and the failure of the other sign vanishes exactly at the lattice points. The relation of the kernel integral of §4 item 1 holds at two further x to 2.5·10⁻³⁰.

Labels: **proved**, **proved, given …**, **verified** (numerics, 25 digits).

Notation of v67, v81–v84. Im x < 0; Q = e^{−2πix}, R = Q^{1/2} = e^{−πix}, P = e^{πi/x}, b = √x; z = e^{2πia}, T = e^{πi(2a−1)/x}. In the notation of v67 this is u = −x, R = e^{πiu}, R̃ = P, ρ₊ = −(ix)^{−1/2}(R/P)^{1/6}. The pair at a nome t is the member (B, s) = (t², t) of the equation (E_{B,s}) of v81; its sums in the direction μ are written g^R_μ on this side (base Q) and g^P_ν on the dual side (base P²). Π_t = (−t;t²)∞, J_Q = (Q;Q)∞, J_{P²} = (P²;P²)∞; G(t), V₊(t), ε_t(·) as in v67, v82; S_B as in v84. The integrals J(v; w), I(u) of v34 with w = −1, which is the point c₀ = −x/2, y = −q^{1/2} of the family; a₁ = a + x/2. New:

  j₀(a) = ν_c·J(a₁/b; −1),  i₀(a) = ν_c·I((a₁−1)/b),  i₁(a) = −ν_c·P⁻¹T·I(a₁/b),  ν_c = i·Φ_b(0)/b,  Φ_b(0) = (−P;P²)∞/(−R;R²)∞,

  Φ♮[g](a) = j₀(a) + i₀(a)·g(−T) + i₁(a)·g(−T/P²),  𝒦♮[n](a) = i₀(a)·n(−T) + i₁(a)·n(−T/P²).

This is the right side of Theorem Y of v34 at y = −q^{1/2}, where the factor ν(a) is the constant ν_c and the dual member is the pair again. At a = ½ and a = ½ + x (T = 1) it is the law w = N + M·w′ of the pair (v39 §1, v57).

---

## 0. Summary

1. **Theorem 88 (proved, given Theorems 50, 80 and Lemma P54 (a) for j₀; it is also the case c₀ = −x/2 of Theorem 89 of v88).** For every α ∉ ℤ + xℤ, with μ = e^{2πiα} and ν = e^{2πiα/x}, and all a:

     g^R_μ(e^{2πia}) = ν_c·[J(a₁/b; −1) + I((a₁−1)/b)·g^P_ν(−T) − P⁻¹T·I(a₁/b)·g^P_ν(−T/P²)].

2. **Corollary (the canonical solutions at every z).** With U°_t = ½(g^t_{−1} + g^t_t), the mean of the sums of the pair at the nome t in the directions −1 and t: U°_R(z) = Φ♮[U°_P](a) for all z. At the two lattice points this is the law N = G(R) − M·G(R̃) of Theorem 50; so that law extends to all z, with meromorphic functions on both sides. Conversely, the law of Theorem 50 now follows from Theorem 88 with Theorem 80 (v88 §4). The points of order two correspond as μ = −1, R, −R ↦ ν = P, −1, −P.
3. **The sign.** With u = −x the pairing of Theorem 88 is β ↦ −β/u. Theorem 84 of v84 was written with the opposite sign in its first version (corrected in place on 4 Dec 2026). On the lattice both are true, because ε is even in the direction (round 9, finding 3). Off the lattice only the pairing of Theorem 88 holds: with ν = e^{−2πiα/x} the two sides differ by 0.3 to 4 at the points tested, except at α = ½, where the two directions coincide (§3 line 1).
4. **The steps.**
   - Lemma P54: the relations of j₀, i₀, i₁ under a → a + x and a → a + 1. Hence Φ♮[g] has period 1 in a and solves the equation of the pair at the nome R for every solution g of the equation of the pair at the nome P.
   - Lemma P55: the integrals carry the flat solution of the pair at P to κ♮ times the flat solution at R, κ♮ = x·ρ₊·Π_R·J_Q³/(Π_P·J_{P²}³).
   - Theorem 84 gives the claim at z = −1, −1/Q for every direction. Then the difference D_μ of the two sides is the same for all μ, its poles lie on z ∈ −μ⁻¹Q^ℤ, so it has none, and a solution of the homogeneous equation without poles vanishes.
5. **What is given.** The relation L_R·j₀ = 1 of the kernel integral with w = −1 is proved above the axis (it is Theorem Y′ of v35 at y = −q^{1/2}). Below the axis I use it as the continuation in x, as Proposition Q (i) of v30 does for y = −q; here c₀ = −x/2 moves with x, and I did not write that continuation out. It holds to 10⁻²⁵ (§3 line 2). Everything else in the proof is proved from earlier results. (The continuation is written out in v88, Lemma P56, and proved there for every member; corrected 4 Dec 2026.)

---

## 1. The lemmas

Let L_R·y = y(a) − (z/Q)·y(a + x) − R·(z/Q²)·y(a + 2x). The equation of the pair at the nome R, which is (E_{Q,R}), reads L_R·F = 1 in the variable a.

**Lemma P54 ((a) for i₀, i₁, (b), (c): proved, given Proposition Q (i) of v30; (a) for j₀: proved above the axis here, and below the axis by Lemma P56 of v88).**

- (a) L_R·j₀ = 1 and L_R·i₀ = L_R·i₁ = 0.
- (b) j₀(a + 1) + i₀(a + 1) = j₀(a),  −T·i₀(a + 1) + i₁(a + 1) = i₀(a),  −(T/P)·i₀(a + 1) = i₁(a).
- (c) If g is meromorphic on ℂ∖{0} and solves (E_{P²,P}), then Φ♮[g] has period 1 in a and solves L_R·Φ♮[g] = 1. If n solves (E_{P²,P}) without the 1, then 𝒦♮[n] has period 1 and L_R·𝒦♮[n] = 0.

*Proof.* (a) Proposition Q (i) and Lemma P49 (a) of v83 say that c_a·I((a−1)/b) and c_a·I(a/b), c_a = const·e^{−πia}, satisfy y(a) = (z/Q)y(a + x) + (z/Q²)y(a + 2x) for all a. With c_{a+x} = R·c_a this is I((a−1)/b) = (z/R)·I((a−1+x)/b) + (z/Q)·I((a−1+2x)/b), and the same for I(a/b). Replace a by a₁ = a + x/2, which replaces z by z/R: I((a₁−1)/b) = (z/Q)·I((a₁−1+x)/b) + R·(z/Q²)·I((a₁−1+2x)/b). T does not change under a → a + x. So L_R·i₀ = L_R·i₁ = 0. For j₀: above the axis, Theorem Y′ writes j₀ as 𝔉(z, −q^{1/2}; q) plus a combination of i₀, i₁ with coefficients that do not change under a → a + x, and 𝔉(z) = 1 + zq𝔉(zq) + zq^{3/2}𝔉(zq²) is L_R·𝔉 = 1 (q = 1/Q, q^{1/2} = 1/R). Below the axis: Lemma P56 of `addendum-v88.md`, by a shift of the line of integration by i·b across the kernel pole s₀ (when this addendum was written the relation was only verified there; §0 item 5; corrected 4 Dec 2026).

(b) The integrands of J(v; −1) and J(v + 1/b; −1) differ by the factor e^{2πs/b}, and 1/(1 − e^{2πs/b}) − e^{2πs/b}/(1 − e^{2πs/b}) = 1; the line of Theorem 38 does not depend on a. So J(v; −1) − J(v + 1/b; −1) = I(v), which at v = a₁/b is the first relation. The recursion (B1) of v12, I(u) = P·e^{2πiu/b}·[I(u + 1/b) + P·I(u + 2/b)], at u = (a₁ − 1)/b has P·e^{2πiu/b} = −T (because e^{2πia₁/x} = −e^{2πia/x}); with T(a + 1) = T·P² this is the second relation. The third is the definition.

(c) The equation of g at w = −TP² is g(−TP²) = 1 − T·g(−T) − (T/P)·g(−T/P²). Insert it into Φ♮[g](a + 1) = j₀(a+1) + i₀(a+1)·g(−TP²) + i₁(a+1)·g(−T) and use (b). The values of g do not change under a → a + x, so (a) gives the equation. ∎

**Lemma P55 (proved, given M·V₊(P) = ρ₊·V₊(R) of v67).** Let n_R(z) = ρ_R(1/z)/j(−z; Q) with ρ_R(y) = Σ_j RʲQ^{j²}yʲ/(Q;Q)_j, and n_P(w) the same with (P, P²) in place of (R, Q). Then n_R, n_P solve the equations of the pair at R and P without the 1, and

  𝒦♮[n_P] = κ♮·n_R,  κ♮ = x·ρ₊·Π_R·J_Q³/(Π_P·J_{P²}³).

*Proof.* The proof of Lemma P50 of v83 with the pair on both sides. n_t is the flat solution of Lemma P51 for the member (t², t). 𝒦♮[n_P] solves L_R·y = 0 with period 1 (Lemma P54 (c)), with at most simple poles where T ∈ P^{2ℤ}, that is z ∈ −Q^ℤ. At a₀ = ½ and ½ + x the pair (i₀, i₁)(a₀) is a row of M, and the two values of n_P have their poles with the residue vector V₊(P)/(Π_P·J_{P²}³); with M·V₊(P) = ρ₊·V₊(R), V₊(R) = Π_R·(ν^{(R)}₀, −Q·ν^{(R)}₁) and 1/(1 − T) = −x·z₀/(z − z₀) + O(1), the residues of 𝒦♮[n_P] at z = −1, −1/Q are κ♮ times those of n_R. The difference 𝒦♮[n_P] − κ♮·n_R then has no pole at two consecutive lattice points, hence none (the recurrence of the residues), and is a Laurent series in z solving the homogeneous equation; it vanishes by the last step of the proof of Theorem 88. ∎

(Checks: §3 lines 2, 3; the constant κ♮ agrees to 25 digits.)

---

## 2. The theorem

**Theorem 88 (proved, given Theorems 50, 80 and Lemma P54 (a) for j₀; it is also the case c₀ = −x/2 of Theorem 89 of v88).** As in §0 item 1. Theorem 88 is also the case c₀ = −x/2 of Theorem 89 of v88, whose proof uses no lattice points; by that route Theorem 88 no longer needs Theorems 50, 80, 84.

*Proof.* Let D_μ(a) = g^R_μ(z) − Φ♮[g^P_ν](a) with ν = e^{2πiα/x}.

*1. D_μ is a solution of the homogeneous equation.* By Theorem 78 and Lemma P54 (c), D_μ has period 1 in a and L_R·D_μ = 0. Its poles are at most simple and lie where −μz ∈ Q^ℤ or νT ∈ P^{2ℤ}. The second condition is (2a − 1)/(2x) ≡ −α/x modulo ℤ + (1/x)ℤ, that is a ≡ ½ − α modulo ℤ + xℤ, which is the first. So the poles of D_μ lie on z ∈ −μ⁻¹Q^ℤ.

*2. The lattice points.* At a = ½ and ½ + x, T = 1 and Φ♮[g] is N + M·(g(−1), g(−1/P²)). By Theorem 80 at both nomes, the lattice vectors of the sums are G(R) + ε_R(μ)·V₊(R) and G(P) + ε_P(ν)·V₊(P). By Theorem 50, N + M·G(P) = G(R), and M·V₊(P) = ρ₊·V₊(R). So the vector (D_μ(½), D_μ(½ + x)) is [ε_R(μ) − ρ₊·ε_P(ν)]·V₊(R), and the bracket vanishes by the computation in the proof of Theorem 84 (the Weierstrass function of the direction; it does not see the sign of the direction).

*3. The differences.* Let α′ ≢ ±α and μ′, ν′ accordingly. By Lemma P51 (ii) of v83, whose proof holds for every member (B, s) with (−s;B)∞ in the denominator, g^R_μ − g^R_μ′ = e_R(z)·n_R(z) and g^P_ν − g^P_ν′ = e_P(w)·n_P(w), with e_P invariant under w → P²w. By Lemma P55,

  D_μ − D_μ′ = [e_R(z) − κ♮·e_P(−T)]·n_R(z).

As functions of a, e_R(z) and e_P(−T) are elliptic for ℤ + xℤ with simple poles at a ≡ ½ − α, ½ − α′ and a common zero at a ≡ ½. So κ♮·e_P(−T) = λ·e_R(z) with a constant λ, and D_μ − D_μ′ = (1 − λ)·(g^R_μ − g^R_μ′). At z = −1, −1/Q the left side vanishes by step 2, and the right factor is [ε_R(μ) − ε_R(μ′)]·V₊(R) ≠ 0, because S_Q(μ) ≠ S_Q(μ′) for α ≢ ±α′ (Lemma P52). So λ = 1 and D_μ = D_μ′.

*4. The end.* By step 3, D_μ = D for all μ (two directions with α′ ≡ ±α are connected through a third). By step 1 the poles of D lie in the intersection of the sets −μ⁻¹Q^ℤ, which is empty. So D is holomorphic on z ≠ 0 with period 1 in a: a Laurent series Σ c_n zⁿ with y(z) = (z/Q)·y(z/Q) + R·(z/Q²)·y(z/Q²). Comparing coefficients, c_n = c_{n−1}·Q^{−n}(1 + R·Q^{−n}), and the factor is never 0 for |R| < 1. If some c_n ≠ 0, then c_{n+k} ≠ 0 for all k ≥ 0 and |c_{n+k}| grows like |Q|^{−k²} as k → +∞, so the series diverges for every z. So D = 0. ∎

(Check: §3 line 1.)

*Remarks.*

1. **Comparison with Theorem 82.** There three pairs with disjoint poles were needed, because the lattice points were known for three directions only. Here Theorem 84 gives them for all directions, so one family suffices, and the theorem comes out for all directions at once.
2. **The sign.** Step 1 is where the sign enters: with ν = e^{−2πiα/x} the poles of the two sides do not match, and no identity of this form can hold. Step 2 alone, which is Theorem 84, is blind to it.
3. **What the pairing is.** α ↦ α/x is the isomorphism ℂ/(ℤ + xℤ) → ℂ/(ℤ + (1/x)ℤ) between the curves of directions of the two sides, as in Theorem 83. For the pair the two curves belong to the same family at the moduli u = −x and −1/u = 1/x, and in these variables the map is β ↦ −β/u.
4. **The three statements together.** Theorem 83 (F and its dual pair), Theorem 88 (the pair and itself) and, numerically, M4 of v86 (the member y = q and itself, for means over a direction and its inverse) are the same statement at three points of the family: the formula of Theorem Y continues below the axis with sums in corresponding directions on the two sides.

---

## 3. Numerics (`psi_star/v87/run_log.txt`)

x = 0.3 − 0.6i and −0.4 − 0.7i, 25 digits.

| line | statement | result |
|---|---|---|
| 1 | Theorem 88 at a = 0.37 + 0.1i, 0.6 − 0.05i, 0.45 + 0.2i and α = 0.2 + 0.1i, −0.33 + 0.27i, 0.71 − 0.05i, ½ (relative) | ≤ 3·10⁻²⁵ |
| 1 | the same with ν = e^{−2πiα/x}, α ≠ ½ | 0.28 … 4.2 |
| 1 | at the lattice points a = ½, ½ + x: both signs | ≤ 4·10⁻²⁴ |
| 2 | Lemma P54 (a), (b): six relations at two a | ≤ 3·10⁻²⁵, one value 7·10⁻¹⁹ (I at a + 2x) |
| 3 | Lemma P55 with the stated κ♮; n_R is flat | ≤ 3·10⁻²⁵ |
| 4 | κ♮·e_P(−T) = e_R(z); g_μ − g_μ′ = e_R·n_R | ≤ 2·10⁻²⁵ |
| 5 | Φ♮[G(P)] = G(R) at a = ½, ½ + x with the canonical solutions of v58–v67; the rows of M on V₊(P) | ≤ 2·10⁻²⁵ |

---

## 4. Open items

1. The continuation behind Lemma P54 (a) for j₀ (§0 item 5): a written proof that L_R·j₀ = 1 below the axis. A direct proof is a shift of the line of integration by ib across one pole of the kernel. Done in v88 (Lemma P56 there): the relation below the axis is proved for every member, by this shift of the line across one kernel pole, and a second time by continuation on a connected domain (corrected 4 Dec 2026).
2. The same theorem for a general member y, and for y = q (v86, where it is numerical and holds for means over a direction and its inverse). Done in v88 (Theorem 89 there; Theorem 88 is its case c₀ = −x/2).
3. An independent check, with other code for J(·; −1) and I below the axis.

## Scripts

`psi_star/v87/pair_law.py` (3 minutes), `run_log.txt` (complete output), `README.md`.
