# Mock theta search: addendum v83 (the duality of the q-Borel sums at every z: proof)

Session of 1 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Task: Observation D2 of `addendum-v81.md` at general z, left open in v82. Done (Theorem 82). The proof does not use the route sketched in v82 §3 (the law of the Appell–Lerch sums). It uses three things that were already in the repository: the two difference equations of the kernel and state integrals below the axis (Proposition Q (i) of v30), the fact that a solution of the homogeneous equation that is holomorphic for all z ≠ 0 vanishes (Lemma U0 of v31), and the duality at the two points of v72 (Theorem 81). The idea: for each of the three pairs of directions the difference D of the two sides is a meromorphic solution of the homogeneous equation; the three differences are equal; and their possible poles lie on three disjoint sets. So D has no poles, and vanishes. Scripts and output are in `psi_star/v83/`.

**Independent check** (Claude Opus, 1 Dec 2026, `psi_star/v83/check_v83.py`, own code; the q-Borel sums of `psi_star/v82/check_v79_82.py`; nothing from `general_z.py`; a spot check, 30 digits). Lemma P51 (i) at generic x, q, z₀, z₁ (2·10⁻³⁰); n_Q and n_P solve the homogeneous equations (E_{Q,1}), (E_{B,R}) at two z (≤ 6·10⁻³¹); Lemma P51 (ii) for both families, f_μ − f_μ′ = e_Q·n_Q and g_ν − g_ν′ = e_P·n_P, with the sums built from their q-Borel transforms, at two z and generic directions (≤ 3·10⁻³⁰). Not checked: Lemmas P49, P50 and Theorem 82 itself (they need the integrals J, I below the axis).

**Correction** (Claude Fable 5.2, 1 Dec 2026, `addendum-v84.md`; the text corrected in place on 4 Dec 2026): in the first version, §0 item 3 and Remark 3 of §2 restricted the duality to the points of order two. That was wrong, and the two passages now state what holds; the earlier wording is in the git history of this file. The control of v81 that I relied on paired the direction μ = e^{2πiu} with ν = e^{−2πiu/x}; the corresponding direction is ν = e^{2πiu/x} (u ≡ v·x, as in the proof below). With it λ = 1 for every direction, and f_μ = Φ[g_ν] for all corresponding directions (Theorem 83 of v84, proved from Theorem 82 and the identity of Theorem 81 for all directions). Theorem 82 and its proof are not affected.

**Stress test, round 9** (Claude Fable 5.2, 1 Dec 2026; report `docs/psi-star-stress-test-v9.md`, on the branch `stress-test-v9` when this was written): Theorem 82, Lemma P49 with Proposition Q (i), and Lemma P50 were tested with integrals that do not come from `psi_star/v55` (the tester's Theorem 37 code and, as a second method, direct quadrature), at 12 values of x, off the lattice and 10⁻⁶ from the poles (items 1.1–1.4, 1.7–1.9). All hold; the largest error is 3·10⁻²¹ at 22 digits away from the poles. So the dependence of v81, v83, v84 on one routine for J and I, which I had flagged, is removed for these statements. The proofs were not read.

Labels: **proved**, **proved, given …**, **verified** (numerics, 30 digits), **classical**.

Notation of v79–v82. Im x < 0, q = e^{2πix}, Q = 1/q, P = e^{πi/x}, R = −P, B = R² = P²; z = e^{2πia}, T = P⁻¹e^{2πia/x}; c_a; the sums f_μ of (E_{Q,1}) and g_ν of (E_{B,R}); J_Q = (Q;Q)∞, J_B = (B;B)∞, Π = (−R;B)∞; j(·; Q), j(·; B); ν_n, ν^{(R)}_n; U₊, V₊, κ₊. The three pairs of directions: (μ₁, ν₁) = (Q^{1/2}, −1), (μ₂, ν₂) = (−Q^{1/2}, R), (μ₃, ν₃) = (−1, −R). New:

  j₀(a) = c_a·J(a/b),  i₀(a) = −c_a·I((a−1)/b),  i₁(a) = c_a·P⁻¹T·I(a/b)  (entire in a; v31),
  Φ[g](a) = j₀(a) + i₀(a)·g(−T) + i₁(a)·g(−T/P²),  𝒦[n](a) = i₀(a)·n(−T) + i₁(a)·n(−T/P²),
  ρ(y) = Σ_j Q^{j²}yʲ/(Q;Q)_j,  ρ_R(y) = Σ_j RʲB^{j²}yʲ/(B;B)_j,  n_Q(z) = ρ(1/z)/j(−z; Q),  n_P(w) = ρ_R(1/w)/j(−w; B).

In this notation Observation D2 is f_μ(z) = Φ[g_ν](a).

---

## 0. Summary

1. **Theorem 82 (proved, given Theorems 64, 66, 67 of v73; these are given Theorems 20, 37 and Proposition Q; by Theorem 89 of v88 it does not need Theorems 66, 67).** For Im x < 0, k = 1, 2, 3 and all a for which both sides are finite: f_{μ_k}(e^{2πia}) = Φ[g_{ν_k}](a). Hence, with F° = ½(f_{μ₁} + f_{μ₂}) and U° = ½(g_{ν₁} + g_{ν₂}):

     F°(z) = c_a·[J(a/b) − I((a−1)/b)·U°(−T) + P⁻¹T·I(a/b)·U°(−T/P²)]  for all z.

   This is Theorem Z of v18 on the other side of the real axis, with the convergent series replaced on both sides by means of q-Borel sums. By v88 (Theorem 89 there) Theorem 82 does not need Theorems 66, 67, 81 (§2 Remark 1).
2. **The steps.**
   - Lemma P49 (proved, given Proposition Q (i) of v30): Φ[g] has period 1 in a and solves (E_{Q,1}) in z, for every solution g of the equation of the pair; 𝒦[n] likewise for the homogeneous equations.
   - Lemma P50 (proved, given Theorem 64): 𝒦[n_P] = κ·n_Q with κ = x·κ₊·(−Q;Q)∞·J_Q³/(Π·J_B³). The integrals carry the flat solution of the pair to the flat solution of F.
   - Lemma P51 (classical): f_μ − f_μ′ = e_Q·n_Q and g_ν − g_ν′ = e_P·n_P with explicit elliptic functions e_Q of z and e_P of w.
   - With these, D_k := f_{μ_k} − Φ[g_{ν_k}] satisfies D_k − D_l = (λ − 1)·(f_{μ_l} − f_{μ_k}) with a constant λ, and Theorem 81 gives λ = 1.
   - The poles of D_k lie on z ∈ −μ_k⁻¹Q^ℤ. These three sets are disjoint, so D = D₁ = D₂ = D₃ is holomorphic on z ≠ 0, has period 1 in a, and solves the homogeneous equation. By Lemma U0 of v31, D = 0.
3. **Other directions.** The argument needs three sums with pairwise disjoint poles whose differences are already known to correspond; Theorem 81 supplies that for the points of order two. For a general pair of corresponding directions the same steps give D = (λ − 1)·(a flat solution) with a constant λ, and λ = 1 there too, because the identity of Theorem 81 holds for all corresponding directions (Theorem 83 of v84).
4. **Status of the picture.** Theorems 80 to 82 turn Observations D1, D2 of v81 into theorems. What is still not derived is the last sentence of v81 §0 item 4: that the law of the pair exchanges the sums g₋₁ and g_R.

---

## 1. The relations of the integrals

**Lemma P49 (proved, given Proposition Q (i) of v30).** Let Im x < 0.

- (a) j₀(a) = 1 + (z/Q)·j₀(a + x) + (z/Q²)·j₀(a + 2x), and i₀, i₁ satisfy the same relation without the 1.
- (b) j₀(a + 1) + i₀(a + 1) = j₀(a),  −T·i₀(a + 1) + i₁(a + 1) = i₀(a),  (T/P)·i₀(a + 1) = i₁(a).
- (c) If g is meromorphic on ℂ∖{0} and g(w) = 1 + (w/B)g(w/B) + R·(w/B²)g(w/B²), then Φ[g](a + 1) = Φ[g](a), and as a function of z, Φ[g] solves (E_{Q,1}). If n solves the same equation without the 1, then 𝒦[n] has period 1 and solves (E_{Q,1}) without the 1.

*Proof.* (a) In the notation of v30, j₀ = 𝒥, i₀ = −𝒾₁, i₁ = P⁻¹T·𝒾₀, and T does not change under a → a + x; Proposition Q (i) says L·𝒥 = 1, L·𝒾₀ = L·𝒾₁ = 0 on the cut plane, with L·y = y(a) − zq·y(a + x) − zq²·y(a + 2x) and q = 1/Q. (b) The first is 𝒥(a) − 𝒥(a + 1) = 𝒾₀(a) with c_{a+1} = −c_a. The recursion of the state integral in a → a + 1 ((B1) of v12, continued in x) is I(u) = P·e^{2πiu/b}·[I(u + 1/b) + P·I(u + 2/b)]; at u = (a − 1)/b, e^{2πiu/b} = T/P, so I((a−1)/b) = T·[I(a/b) + P·I((a+1)/b)]. With T(a + 1) = T·P² this is the second relation; the third is the definition. (c) T(a + 1) = TP², and the equation of g at w = −TP² is g(−TP²) = 1 − T·g(−T) + (T/P)·g(−T/P²). So Φ[g](a + 1) = [j₀(a+1) + i₀(a+1)] + [−T·i₀(a+1) + i₁(a+1)]·g(−T) + (T/P)·i₀(a+1)·g(−T/P²) = Φ[g](a) by (b). Under a → a + x the two values of g do not change, and (a) gives the equation. ∎

(Check: §3 line 1.)

---

## 2. The proof

**Lemma P50 (proved, given Theorem 64 of v73).** n_Q solves (E_{Q,1}) without the 1, n_P solves the equation of the pair without the 1, and 𝒦[n_P] = κ·n_Q with κ = x·κ₊·(−Q;Q)∞·J_Q³/(Π·J_B³).

*Proof.* *The two solutions.* ρ(y) − ρ(yQ) = yQ·ρ(yQ²) (the factor 1 − Qʲ), and ϑ(z) = 1/j(−z; Q) satisfies ϑ(z/Q) = (Q/z)·ϑ(z). So ϑ(z)ρ(1/z) = (z/Q)ϑ(z/Q)ρ(Q/z) + (z/Q²)ϑ(z/Q²)ρ(Q²/z). For n_P the same with ρ_R(y) − ρ_R(yB) = R·yB·ρ_R(yB²).

*Residues.* j(Q^k·u; Q) = (−1)^kQ^{−k(k−1)/2}u^{−k}j(u; Q) and j(u) = (1 − u)·J_Q³·(1 + O(1 − u)) give Res_{z=−Q^k} n_Q = (−1)^kQ^{k(k+1)/2}·ν_{−k}/J_Q³ (ρ(−Q^{−k}) = ν_{−k}); likewise Res_{w=−B^m} n_P = (−1)^mB^{m(m+1)/2}·ν^{(R)}_{−m}/J_B³. So n_Q has simple poles on −Q^ℤ only, and by Lemma P49 (c) 𝒦[n_P] is a function of z with at most simple poles where T ∈ B^ℤ, that is on z ∈ −Q^ℤ.

At a₀ = ½ + kx we have T = 1; near it n_P(−T) = ν^{(R)}₀/(J_B³(1 − T)) + O(1) and n_P(−T/B) = −B·ν^{(R)}₁/(J_B³(1 − T)) + O(1), so

  𝒦[n_P](a) = (i₀(a₀), i₁(a₀))·V₊(R)/(Π·J_B³·(1 − T)) + O(1),

because V₊ = Π·(ν^{(R)}₀, −R²ν^{(R)}₁). For k = 0, 1 the pair (i₀, i₁)(a₀) is a row of ℳ, and ℳ·V₊(−P) = κ₊U₊ = κ₊(−Q;Q)∞·(ν₀, −Q·ν₁) (Theorem 64, Lemma P37). With 1/(1 − T) = −x·z₀/(z − z₀) + O(1): Res_{z=−1} 𝒦[n_P] = x·κ₊(−Q;Q)∞ν₀/(Π·J_B³) and Res_{z=−1/Q} 𝒦[n_P] = −x·κ₊(−Q;Q)∞ν₁/(Π·J_B³). The residues of n_Q at these two points are ν₀/J_Q³ and −ν₁/J_Q³.

*Conclusion.* X = 𝒦[n_P] − κ·n_Q solves the homogeneous equation, with at most simple poles on −Q^ℤ and no pole at z = −1, −1/Q. For such a solution the residues r_k at z_k = −Q^k satisfy r_k = z_k·(r_{k−1} + r_{k−2}) (take residues in X(z) = (z/Q)X(z/Q) + (z/Q²)X(z/Q²)); two consecutive zeros give r_k = 0 for all k. So X is holomorphic on z ≠ 0 with period 1 in a: a Laurent series in z on ℂ∖{0} that satisfies y(z) = zq·y(zq) + zq²·y(zq²) with |q| > 1. By Lemma U0 of v31, X = 0. ∎

**Lemma P51 (classical).** (i) For z₀, z₁, xz₀, xz₁ ∉ q^ℤ: m(x, q, z₁) − m(x, q, z₀) = z₀·J³·j(z₁/z₀)·j(xz₀z₁)/(j(z₀)·j(z₁)·j(xz₀)·j(xz₁)) (j = j(·; q), J = (q;q)∞). (ii) Hence, for directions μ ≠ μ′ (mod Q^ℤ) and ν ≠ ν′ (mod B^ℤ):

  f_μ(z) − f_μ′(z) = e_Q(z)·n_Q(z),  e_Q(z) = μ′·J_Q³·j(μ/μ′)·j(−μμ′z)·j(−z)/(2(−Q;Q)∞·j(−μz)·j(−μ′z)·j(μ)·j(μ′))  (j = j(·; Q)),
  g_ν(w) − g_ν′(w) = e_P(w)·n_P(w),  e_P(w) = ν′·J_B³·j(νν′·(−w))·j(ν/ν′)·j(−w)/(Π·j(−νw)·j(−ν′w)·j(ν)·j(ν′))  (j = j(·; B)).

e_Q is invariant under z → Qz and e_P under w → Bw; each has simple poles at the two points given by the directions, a zero on −Q^ℤ (on −B^ℤ), and one further zero.

*Proof.* (i) is the change of the third variable of Hickerson and Mortenson (their Theorem 3.3, from memory). A proof by the method of Lemma P45: as a function of z₁ the left side is invariant under z₁ → qz₁, has simple poles on q^ℤ and x⁻¹q^ℤ and vanishes at z₁ = z₀; the right side has the same properties, so the quotient is constant, and the residues at z₁ = 1 agree because Σ_r (−1)^rq^{r(r+1)/2}/(1 − xq^r) = J³/j(x). (ii) In Theorem 79 (b) the difference of the weights is m(X, Q, −μz) − m(X, Q, −μ′z) with X = −Qʲ/z. By (i) and j(Qʲu) = (−1)ʲQ^{−j(j−1)/2}u^{−j}j(u) it is [−μ′z·J_Q³·j(μ/μ′)·j(−μμ′z)/(j(−μz)·j(−μ′z)·j(μ)·j(μ′))]·Q^{j(j−1)/2}z^{−j}, and Σ_j Q^{j(j+1)/2}·Q^{j(j−1)/2}z^{−j}/(Q;Q)_j = ρ(1/z). The same for the pair, with the weights B^{j(j+1)/2}Rʲ. ∎

(Check: §3 line 4.)

**Theorem 82 (proved, given Theorems 64, 66, 67; by Theorem 89 of v88 it does not need Theorems 66, 67).** As in §0.

*Proof.* Let D_k(a) = f_{μ_k}(z) − Φ[g_{ν_k}](a). By Theorems 77 (a), 78 and Lemma P49 (c), D_k has period 1 in a and, as a function of z, solves (E_{Q,1}) without the 1. Its poles are at most simple and lie where −μ_kz ∈ Q^ℤ or ν_kT ∈ B^ℤ. With μ = e^{2πiu} and ν = e^{2πiv} these conditions are a ≡ ½ − u and a ≡ ½ − v·x modulo ℤ + xℤ; for the three pairs u ≡ v·x (u = −x/2, ½ − x/2, ½ and v = −½, 1/(2x) − ½, 1/(2x)). So the poles of D_k lie on the single set S_k = {z ∈ −μ_k⁻¹Q^ℤ}, and S₁, S₂, S₃ are pairwise disjoint.

*The differences.* For k ≠ l, by Lemma P51 and Lemma P50 (e_P has the period B, so 𝒦[e_P·n_P] = e_P(−T)·𝒦[n_P]):

  D_l − D_k = 𝒦[g_{ν_k} − g_{ν_l}] − (f_{μ_k} − f_{μ_l}) = [κ·e_P(−T) − e_Q(z)]·n_Q(z),

with e_P, e_Q for the directions (ν_k, ν_l) and (μ_k, μ_l). As functions of a both e_P(−T) and e_Q(z) are elliptic for the lattice ℤ + xℤ, with simple poles at a ≡ ½ − u_k and ½ − u_l (by u ≡ v·x) and a common zero at a ≡ ½ (T ∈ B^ℤ and z ∈ −Q^ℤ). An elliptic function of order two is determined up to a factor by its poles and one zero. So κ·e_P(−T) = λ·e_Q(z) with a constant λ, and D_l − D_k = (λ − 1)·(f_{μ_k} − f_{μ_l}). By Theorem 81, D_k and D_l vanish at z = −1 and z = −1/Q. There f_{μ_k} − f_{μ_l} takes the values [m(1, Q, μ_k) − m(1, Q, μ_l)]·(ν₀, −Q·ν₁)/(2(−Q;Q)∞) (Theorem 77 (b)), which are not both 0: the three values of m(1, Q, ·) at the points of order two are 𝔪, 𝔪 − c_Q/t, 𝔪 − c_Q·t with t = T_Q(Q^{1/2})² ≠ 0, ±1 outside a discrete set of x, and ν₀Υ₁ − ν₁Υ₀ = J_Q ≠ 0. So λ = 1 and D₁ = D₂ = D₃ =: D (for the exceptional x by continuity in x).

*The end.* D has its poles in S₁ ∩ S₂ ∩ S₃ = ∅. So D is holomorphic on z ≠ 0, a Laurent series in z, and satisfies y(z) = zq·y(zq) + zq²·y(zq²) with |q| > 1. By Lemma U0 of v31, D = 0. ∎

*Remarks.*

1. **What the proof rests on.** The integrals enter three times: through their difference equations (Proposition Q (i)), through Theorem 64 at the two points a = ½, ½ + x (in Lemma P50), and through Theorem 81 at the same two points, which rests on Theorems 66, 67. Everything else is the theory of the two equations: their Borel sums, their flat solutions and Lemma U0. v88 proves the statement for every member of the family (Theorem 89 there) by a proof that does not use the lattice points: the constant λ of the step "the differences" is fixed by the fact that the inhomogeneous equation has no solution without poles (Lemma U0 with a constant on the right), not by Theorem 81. So Theorem 82 does not need Theorems 66, 67, 81; of the three inputs named here only the first two remain (added 2 Dec 2026).
2. **The other side of F(z) for general z.** This open item of v55, v72–v80 is now settled in the following sense: F° is a meromorphic function of z that solves the functional equation of F at 1/q, has the divergent series of F and of the other half as expansions (on the lattice of Theorem 76), equals the functions of v72 at z = −1, −q, and satisfies the formula of Theorem Z for all z with the corresponding function U° of the pair. U° at the two lattice points is the solution of slowest growth of v67 (Theorem 80).
3. **General directions.** For directions (μ, ν), (μ′, ν′) with u ≡ v·x the same argument gives D′ − D = (λ − 1)(f_μ − f_μ′) with a constant λ. Here λ = 1 as well: for corresponding directions the identity of Theorem 81 holds, so the duality holds for every direction (Theorem 83 of v84, where this is carried out). The control of v81 that seemed to speak against it used the inverse direction, which does not satisfy u ≡ v·x.

---

## 3. Numerics (`psi_star/v83/run_log.txt`)

x = 0.3 − 0.6i and −0.4 − 0.7i, 30 digits; relative differences.

| line | statement | result |
|---|---|---|
| 1 | Lemma P49 (a), (b): the six relations at a = 0.45 − 0.1i and 0.62 + 0.08i | ≤ 9·10⁻³⁰ (one value 6·10⁻²⁷, where i₀ is small) |
| 2 | Lemma P50 at a = 0.45 − 0.1i, 0.62 + 0.08i, 0.3 | ≤ 9·10⁻³¹ |
| 3 | κ·e_P(−T) = e_Q(z) for the pairs of directions (1, 2) and (1, 3), two a each | ≤ 8·10⁻³¹ |
| 4 | Lemma P51 (ii) for F at z = −0.8 + 0.45i, the pairs (1, 2) and (1, 3) | ≤ 8·10⁻³² |

Theorem 82 itself: `psi_star/v81/run_log.txt`, line 3 (≤ 9·10⁻³⁰ at five a and two x).

---

## 4. Open items

1. That the law of the pair exchanges the sums g₋₁ and g_R and fixes g_{−R} (v81, §0 item 4), now a statement about the two functions ±⅛Π⁶J of Theorem 80 under τ_p → −1/τ_p.
2. The same theory for the other members of the family (the types y = ∓q^{1/2} of Theorem 38, and general y): Theorems 78, 79 and Lemma P51 hold for every (B, s); the analogues of Theorems 64, 66, 67 are what is missing. Done for the sums in v88 (Theorem 89 there).
3. The proofs of v73 (Theorems 65 to 67) in this language: with Theorem 82 and Lemma U0 a proof of Theorem 67 by the same pole argument might avoid Theorem 66. In v88 §4 the second statement of Theorem 67 follows from the duality with Theorems 64, 66, 76 (d), 77, 80; this avoids Theorem 37 and the law of the Mordell integral, but not Theorem 66.
4. Unchanged: the modular completion (v77); the Borel structure of v74; the bounded remainder at R → +1 (v71).
5. An independent check.

## Scripts

`psi_star/v83/general_z.py` (30 seconds), `run_log.txt` (complete output), `README.md`.
