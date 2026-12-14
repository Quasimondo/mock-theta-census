# Mock theta search: addendum v88 (every member of the family below the axis: the formula of Theorem Y with q-Borel sums on both sides; the relation of the kernel integral below the axis; the turn of the line)

Session of 2 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Task: the two items left open in `addendum-v87.md` §4, in this order: the statement of Theorems 83 and 88 for a general member y of the family, and a written proof of the relation of the kernel integral below the axis that Theorem 88 took as given. Both are done. The formula of Theorem Y of v34 continues below the axis for every member, with the q-Borel sums of the member on the left and those of its dual member on the right, direction by direction (Theorem 89). The proof is new: it does not use the lattice points at all, so it needs none of the theorems on the canonical solutions. For y = −q it gives Theorems 82 and 83 again without Theorems 66, 67, 81, and for y = −q^{1/2} it gives Theorem 88 without Theorems 50, 80, 84. The relation of the kernel integral is proved as v87 §4 proposed, by a shift of the line across one kernel pole, and a second time by continuation on a connected domain (Lemma P56). A third gap is closed on the way: the integrals along the line of v55, v56 are the continuations of the integrals above the axis (Lemma P58), which v55 and v56 had only verified. Scripts and output are in `psi_star/v88/`.

**Independent check** (Claude Opus, 14 Dec 2026, `psi_star/v88/check_v88.py` with my module `psi_star/v88/check_lib_v88.py`, 22 digits; own code: I and J₀ by direct quadrature on the lines s = iη + tσ, σ = −i/(2x), |t| ≤ 12, with the product for 1/Φ_b; the q-Borel sums of Theorem 78 and the flat solutions from their definitions; nothing from `family.py`, v55, v56 or the stress-test scripts). **Theorem 89** at x = 0.3 − 0.6i, −0.4 − 0.7i, the seven c₀ of §5, two pairs (a, α) each (28 cases): relative differences ≤ 2.3·10⁻²²; the other pairing ν = e^{−2πiα/x} fails by 0.27 to 1.1. The members c₀ = 0, −x/2, ½ − x/2 are among these, so **Corollary 1**, **Corollary 2** and **Corollary 3** hold at these points; how they replace Theorems 50, 67, 81 and 84 was read, not tested. **Lemma P56**: ν_y·(J₀ − J₁) = 1 with J₁ on the line one height higher, the shift relation for J₁ and L_E·j₀ = 1, all ≤ 1.4·10⁻²² (two x, c₀ = 0.13 + 0.1i and ½ − x/2). **Lemma P57**: (a) ≤ 3.5·10⁻²⁰ (L_E·i₁, values of size 1 to 18) and the three relations of (b) ≤ 5.1·10⁻²². **Lemma P58**: I and J₀ along the line turned by 0.15 agree with the line of v55, v56 to all 22 digits; the proof was read. **Lemma P59**: 𝒦_y[n_P]/n_Q is the same at three a, equals the closed form (w̃P;P²)∞/(x(−E;Q)∞) of v91 and κ₀·r(a), all ≤ 2·10⁻²²; κ_y·e_P(−T) = e_Q(z) (λ = 1 of step 2) ≤ 1.8·10⁻²². **Lemma P60** and steps 0 to 4 of the proof of Theorem 89 were read; no gap. My slip: the first quadrature over (−∞, ∞) stalled (the products need very many factors at the far nodes); the range |t| ≤ 12 is enough (|t| ≤ 8 gives the same digits).

**Stress test (round 12a)** (Claude Fable 5.2, 2 Dec 2026, summarising the tester's report; report `docs/psi-star-stress-test-v12a.md`, scripts `psi_star/stress12a/`): nothing violated. Theorem 89 holds at six new members near both ends of its domain (κ̂ = −0.45, −0.48, −0.499; y within 7·10⁻³ of q and of q², and within 7·10⁻⁵ of q), two x, two directions, two a, to 8.9·10⁻³⁰; the wrong pairing fails by 1.1 to 7.8. Its inputs hold at the same members: Theorem 78 of v81 (3·10⁻²⁹), Lemma P51 (ii) of v84 (10⁻³⁰), Lemmas P56 (1.5·10⁻²⁸), P57 (b) (1.4·10⁻²⁹), P59 with the closed form of κ_y of v91 (2.5·10⁻³⁰), P58 at three new x by three routes (1.4·10⁻²⁵). Read line by line without a gap: Lemmas P56 (both proofs), P57, P58, the reduction in P59, Theorem 89 steps 0 and 1 (steps 2 to 4 and Lemma P60 were read in round 11).

Labels: **proved**, **proved, given …**, **verified** (numerics, 25 digits).

Notation of v34, v35, v56 and v81–v87. A point is (a, c₀, x) with Im x < 0; q = e^{2πix}, Q = 1/q, P = e^{πi/x}, b = √x; y = −q·e^{2πic₀}, E = e^{2πic₀}, w̃ = e^{2πic₀/x}, κ = c₀ + x/2, κ̂ = Im κ/Im x, a₁ = a − c₀; z = e^{2πia}, T = e^{πi(2a−1)/x}. The equation (E_{B,s}) of v81 is F(z) = 1 + (z/B)·F(z/B) + s·(z/B²)·F(z/B²), and for −s ∉ B^{−ℕ₀} its q-Borel sum in the direction ν ∉ B^ℤ is the function of Theorem 78. The member y at the base q is (B, s) = (Q, E): for |q| < 1 the series 𝔉(z, y; q) = Σ zⁿq^{n(n+1)/2}(y;q)ₙ solves (E_{Q,E}). Its sums are written f_μ. The dual member of Theorem Y is 𝔉(·, w̃p; p²) with p = 1/P, which is (B, s) = (P², −w̃P); its sums are written g_ν. The flat solutions are n_Q(z) = ρ_E(1/z)/j(−z; Q) and n_P(w) = ρ_{−w̃P}(1/w)/j(−w; P²), with ρ_s(y) = Σ_j sʲB^{j²}yʲ/(B;B)_j at the base B (v83). Σ(x) is the closed sector of Lemma L of v35, J₀(v; w̃) the kernel integral of v35 over a line admissible for the strip 0, and I(u) the state integral. New:

  ν_y(a) = i·Φ_b(iκ/b)·e^{−πia + πic₀²/x − 2πiac₀/x}/(b·e^{πix/4}),  Φ_b(iκ/b) = (Pw̃;P²)∞/(−E;Q)∞  (the factor ν(a) of Theorem Y),

  j₀(a) = ν_y(a)·J₀(a₁/b; w̃),  i₀(a) = −ν_y(a)·w̃·I((a₁−1)/b),  i₁(a) = ν_y(a)·w̃·P⁻¹T·I(a₁/b),

  Φ_y[g](a) = j₀(a) + i₀(a)·g(−T) + i₁(a)·g(−T/P²),  𝒦_y[n](a) = i₀(a)·n(−T) + i₁(a)·n(−T/P²),

  L_E·u = u(a) − (z/Q)·u(a + x) − E·(z/Q²)·u(a + 2x).

In the variable a the equation (E_{Q,E}) is L_E·F = 1. At c₀ = 0 (y = −q, E = w̃ = 1) these are j₀, i₀, i₁, Φ, 𝒦 of v83, with ν_y(a) = c_a; at c₀ = −x/2 (y = −q^{1/2}, E = Q^{1/2}, w̃ = −1) they are those of v87.

---

## 0. Summary

1. **Theorem 89 (proved, given Proposition Q (i) of v30, Proposition M (iii) of v35, and Theorem 64 of v73).** Let Im x < 0, κ̂ > −½, and y ∉ {q, q², q³, …}. For every α ∉ ℤ + xℤ, with μ = e^{2πiα} and ν = e^{2πiα/x}, and all a:

     f_μ(e^{2πia}) = ν_y(a)·[J₀(a₁/b; w̃) − w̃·I((a₁−1)/b)·g_ν(−T) + w̃·P⁻¹T·I(a₁/b)·g_ν(−T/P²)].

   This is the formula of Theorem Y with the two series replaced by q-Borel sums in corresponding directions: the member y at the base q on the left, the member w̃p at the base p² on the right, both of modulus greater than 1. At the points y = qᵏ, k ≥ 1, the sums of the left side are not defined; the poles of ν_y lie there.
2. **The proof uses no lattice points.** Theorems 82 and 88 took the values at z = −1, −1/Q from the theorems on the canonical solutions (Theorems 81 and 84, with Theorems 50, 64, 66, 67, 80 behind them) and extended them to all z. Here the difference of the two sides is shown to be, up to a constant factor 1 − λ, a solution of L_E·u = 1 without poles. There is none (Lemma P60), so λ = 1 and the difference is 0. The inputs are the relations of the three integrals (Lemmas P56, P57) and the image of the flat solution (Lemma P59).
3. **The relation of the kernel integral (Lemma P56; proved, given Proposition M (iii) of v35).** L_E·j₀ = 1 for all x in the cut plane ℂ∖(−∞, 0] and all κ ∉ Σ(x); for Im x < 0 this contains every κ with κ̂ > −½. This is the statement that Theorem 88 took as given (Lemma P54 (a) for j₀), for every member. The proof is the one proposed in v87: shift the line by i·b. It crosses the kernel pole s₀, whose residue is the 1 of the equation, and no pole of 1/Φ_b, below the axis as above it; the shift equation of Φ_b turns the shifted integral into the two shifted terms. A second proof: above the axis the relation is Theorem Y′, and the set of these (a, κ, x) is connected, so it continues.
4. **The turn of the line (Lemma P58; proved).** For Im x < 0 the integrals along the lines b·(L\* + iη) of v55 and v56 are the integrals I and J₀. So Theorems 37 and 38 are formulas for the continuations; the restriction "for the integral along the line of §1" in their statements can be dropped. This closes v55 §6 item 5 and v56 §4 item 4, and it makes the numerics below a test of Theorem 89 itself.
5. **Consequences (§4).**
   - y = −q: Theorems 82 and 83 without Theorems 66, 67, 81. Theorem 81 is the case a = ½, ½ + x. The second statement of Theorem 67, 𝒩 + ℳ·G(−P) = X·U₊ + Y·U₋, follows by reading the proof of Theorem 81 backwards; this route does not use Theorem 37 or the law of the Mordell integral.
   - y = −q^{1/2}: Theorem 88 without Theorems 50, 80, 84. The law N = G(R) − M·G(P) of Theorem 50 follows from it with Theorem 80; this route does not use Theorem 38 or the law of the Mordell integral.
   - y = q^{1/2} and every other member with κ̂ > −½ are covered by the same statement.
6. **Numerics (§5).** Theorem 89 at seven values of c₀ (three generic, y = −q, −q^{1/2}, q^{1/2}, and c₀ = 1) and two x, to 10⁻²⁴; with ν = e^{−2πiα/x} the two sides differ by 0.3 to 18. The lemmas to 10⁻²² or better, except for residuals of one relation where the formula for I loses digits (§5).
7. **Not done.** y = q. It is the limit c₀ → ½, where both sides of Theorem 89 have a pole. In v86 the law of this member holds for the means over a direction and its inverse (M4), not for single directions; the limit of Theorem 89 should explain that. Done in v89 (Theorems 90, 91 there; see §6 item 1). Open items in §6.

---

## 1. The integrals below the axis

**Lemma P56 (the relation of the kernel integral; proved, given Proposition M (iii) of v35).** Let x ∈ ℂ∖(−∞, 0] and κ ∉ Σ(x). Then L_E·j₀ = 1 for all a, as an identity of meromorphic functions of κ. For Im x < 0 the condition holds for every κ with κ̂ > −½.

*Proof.* Let f_v(s) = e^{−πis²+2πvs}/(Φ_b(s)·(1 + e^{2πs/b}/w̃)), and let L be a line admissible for the strip 0 (v35 §1). Then L + i·b is admissible for the strip 1: the height of i·b over an admissible direction is positive, s₁ = s₀ + i·b, and L + i·b lies above L, hence above −c_b. Write J₁(v) for the integral of f_v along L + i·b.

*The pole.* Between L and L + i·b the integrand has the one pole s₀ = iκ/b: the kernel poles are sₙ = s₀ + n·i·b, and all poles of 1/Φ_b lie below L. By Proposition M (iii) of v35 the bounds of Lemma E of v30 hold on these lines for all x in the cut plane, so J₀(v) − J₁(v) = 2πi·Res_{s₀} f_v. The residue of the kernel at s₀ is −b/(2π) (e^{2πs₀/b} = −w̃). For v = a₁/b, with s₀² = −κ²/x and κ = c₀ + x/2: e^{−πis₀²+2πvs₀} = e^{−πic₀²/x + 2πiac₀/x + πia + πix/4}. So 2πi·Res_{s₀} f_v = 1/ν_y(a). (This is Lemma L (iv) of v35 for n = 0.)

*The shift.* J₁(v) = ∫_L f_v(s + i·b) ds. The shift equation Φ_b(y − ib/2) = (1 + e^{2πby})·Φ_b(y + ib/2) gives 1/Φ_b(s + i·b) = (1 + e^{πix}·e^{2πbs})/Φ_b(s); the kernel has the period i·b; and e^{−πi(s+ib)²+2πv(s+ib)} = e^{πix+2πivb}·e^{2πbs}·e^{−πis²+2πvs}. So f_v(s + i·b) = e^{πix+2πivb}·[f_{v+b}(s) + e^{πix}·f_{v+2b}(s)], and

  J₀(v) = 2πi·Res_{s₀} f_v + e^{πix+2πivb}·[J₀(v + b) + e^{πix}·J₀(v + 2b)].

At v = a₁/b: e^{2πivb} = z/E, and e^{πix} = Q^{−1/2}. Multiply by ν_y(a) and use ν_y(a + x) = (Q^{1/2}/E)·ν_y(a): j₀(a) = 1 + (z/Q)·j₀(a + x) + E·(z/Q²)·j₀(a + 2x).

*The half-plane κ̂ > −½.* Let Im x < 0. In the variable s = y/b of v55 a point p has the height −Re(px)/Im x. The map κ ↦ iκ/x sends κ to the kernel pole s₀, of height κ̂, and the apex −(x + 1)/2 of Σ(x) to the pole −c_b/b of 1/Φ_b, of height −½. It sends the generators i·b, −1, −x of the cone to −1/b, −i/x, −i, of heights Re b/Im x < 0, 0 and −1. So every point of Σ(x) has κ̂ ≤ −½. ∎

(Check: §5 line 6, on the lines of v56 at the heights η and η + 1.)

*Remarks.*

1. **This is the proof proposed in v87 §4 item 1.** Nothing changes below the axis: over every admissible direction the heights of i·b and i/b are positive for every x in the cut plane, so all poles of 1/Φ_b stay below the line, and the shift by i·b crosses s₀ only. The relation does not use Theorem Y.
2. **A second proof, by continuation.** Let 𝒟 = {(a, κ, x) : x ∈ ℂ∖(−∞, 0], κ ∉ Σ(x)}. By Proposition M (iii), j₀ is meromorphic on 𝒟, with poles at most at the poles of Φ_b(iκ/b), and so is L_E·j₀, because the conditions on (κ, x) do not involve a. For Im x > 0, Theorem Y′ of v35 with k = 0 is j₀(a) = 𝔉(z, y; q) − i₀(a)·𝔉(−T, w̃p; p²) − i₁(a)·𝔉(−p²T, w̃p; p²) (p = 1/P). The two dual series depend on a through T only, which does not change under a → a + x; L_E·𝔉(z, y; q) = 1 is the equation of the member (𝔉(z) = 1 + zq·𝔉(zq) − zyq·𝔉(zq²), and −yq = E·q²); and L_E·i₀ = L_E·i₁ = 0 (Lemma P57 (a)). So L_E·j₀ = 1 on the open subset Im x > 0 of 𝒟. 𝒟 is connected: every fibre ℂ∖Σ(x) is the complement of a closed convex sector of opening less than π; the sector depends continuously on x; and κ = x/2 lies outside Σ(x) for every x (v35 §1), so every point can be joined to the section κ = x/2 within its fibre. The poles of Φ_b(iκ/b) form an analytic set, which does not disconnect 𝒟. So the relation holds on 𝒟.

**Lemma P57 (the relations of the integrals; proved, given Lemma P56 and Proposition Q (i) of v30).** For x in the cut plane and κ ∉ Σ(x):

- (a) L_E·j₀ = 1 and L_E·i₀ = L_E·i₁ = 0.
- (b) j₀(a + 1) + i₀(a + 1) = j₀(a),  −T·i₀(a + 1) + i₁(a + 1) = i₀(a),  (w̃T/P)·i₀(a + 1) = i₁(a).
- (c) If g is meromorphic on ℂ∖{0} and solves (E_{P²,−w̃P}), then Φ_y[g] has period 1 in a and L_E·Φ_y[g] = 1. If n solves (E_{P²,−w̃P}) without the 1, then 𝒦_y[n] has period 1 and L_E·𝒦_y[n] = 0.

*Proof.* (a) For j₀ this is Lemma P56. For i₀, i₁: by Proposition Q (i), c_a·I((a−1)/b) and c_a·I(a/b) satisfy u(a) = (z/Q)·u(a + x) + (z/Q²)·u(a + 2x) for all a, with c_{a+x} = Q^{1/2}·c_a. So I((a−1)/b) = z·Q^{−1/2}·I((a−1+x)/b) + (z/Q)·I((a−1+2x)/b), and the same for I(a/b). Replace a by a₁, which replaces z by z/E: I((a₁−1)/b) = (z/E)·Q^{−1/2}·I((a₁−1+x)/b) + (z/(EQ))·I((a₁−1+2x)/b). With ν_y(a + x) = (Q^{1/2}/E)·ν_y(a) and T(a + x) = T this is L_E·i₀ = 0 and L_E·i₁ = 0.

(b) ν_y(a + 1) = −ν_y(a)/w̃. *First relation.* It is J₀(v; w̃) + w̃⁻¹·J₀(v + 1/b; w̃) = I(v) at v = a₁/b. The integrand of J₀(v + 1/b; w̃) is that of J₀(v; w̃) times e^{2πs/b}, the line does not depend on v, and 1/(1 + e^{2πs/b}/w̃) + (e^{2πs/b}/w̃)/(1 + e^{2πs/b}/w̃) = 1; a line admissible for the strip 0 lies above all poles of 1/Φ_b, so the integral without the kernel along it is I(v). *Second relation.* The recursion (B1) of v12, I(u) = P·e^{2πiu/b}·[I(u + 1/b) + P·I(u + 2/b)], at u = (a₁ − 1)/b has P·e^{2πiu/b} = T/w̃; so I((a₁−1)/b) = (T/w̃)·[I(a₁/b) + P·I((a₁+1)/b)], which with T(a + 1) = T·P² is the second relation. The third is the definition.

(c) The equation of g at w = −TP² is g(−TP²) = 1 − T·g(−T) + (w̃T/P)·g(−T/P²). Insert it into Φ_y[g](a + 1) = j₀(a+1) + i₀(a+1)·g(−TP²) + i₁(a+1)·g(−T) and use (b). The values of g do not change under a → a + x, so (a) gives the equation. ∎

(Check: §5 line 2.)

**Lemma P58 (the turn of the line; proved).** Let Im x < 0, and L\*, σ, heights as in v55 §1 and v56 §1.

- (i) For η > −½ the integral of e^{−πiy²+2πvy}/Φ_b(y) along b·(L\* + iη) is I(v).
- (ii) For κ̂ > −½ and max(κ̂ − 1, −½) < η < κ̂ the integral of e^{−πiy²+2πvy}/(Φ_b(y)·(1 + e^{2πy/b}/w̃)) along b·(L\* + iη) is J₀(v; w̃).

So Theorem 37 of v55 and Theorem 38 of v56 hold for I and J₀, the continuations from the upper half-plane.

*Proof.* In the variable s = y/b put φ(s) = 1/Φ_b(bs) = (−Q^{1/2}e^{2πxs};Q)∞/(−P·e^{2πs};P²)∞ (v55 §1). Write s = tσ + iη′ with real t, η′ (η′ is the height). φ has its poles at t = 2k + 1, η′ = −(m − ½) (k ≥ 0, m ≥ 1), and the product gives φ(s) = (1 + Q^{1/2}e^{2πxs})·φ(s − i) and φ(s + 2σ) = φ(s)/(1 + e^{2πs}/P). The direction of b·L\* is e^{−iδ\*} with δ\* = π/2 − |arg b|, the end point of the interval of directions of v30 and v35; so the lines of v55, v56 are limits of lines of v35, and the claim is that the integral does not change when the line is turned by a small angle θ₁ > 0 into that interval.

Let p₀ be the point of height η on the line of the kernel poles (in (ii)), or any point of height η (in (i)), and let S be the double sector of the points p₀ + r·e^{iθ}σ, r ∈ ℝ, 0 ≤ θ ≤ θ₁. On S: t − t(p₀) = r·(cos θ + sin θ·Re x/|Im x|), which has the sign of r for small θ₁; the height is η + r·sin θ/(2|Im x|); and |e^{2πxs}| = |e^{2πxp₀}|·e^{πr sin θ}.

*No poles in S.* For r > 0 the heights are ≥ η > −½. For r < 0 only the finitely many columns t = 2k + 1 < t(p₀) matter, and the heights there are ≥ η − C·θ₁ > −½ for small θ₁. The kernel poles lie on the line t = t(p₀), which S meets in p₀ only, and p₀ lies strictly between s₋₁ and s₀.

*The bound for r ≥ 0.* Let k be the integer part of r·sin θ/(2|Im x|) and s′ = s − ik, of height in [η, η + 1). Then φ(s) = φ(s′)·Π_{j<k}(1 + Q^{j+½}e^{2πxs}). On the half-strip of the heights in [η, η + 1] and t ≥ t(p₀), φ is bounded: it is continuous there, and |φ(s + 2σ)| ≤ |φ(s)| once |e^{2πs}/P| ≥ 2, which holds for t large because |e^{2πs}| = e^{2πt·Re σ}. The product is at most Π_{j≥0}(1 + |Q|^{j+½}X) with X = |e^{2πxs}|, which is at most C·X^C·exp((log X)²/(2·log(1/|Q|))) for X ≥ 1. With log(1/|Q|) = 2π|Im x|:

  |φ(s)| ≤ C·exp(π·r²·sin²θ/(4|Im x|) + C·r).

*The bound for r ≤ 0.* |e^{2πxs}| ≤ |e^{2πxp₀}|, so the numerator of φ is bounded; the denominator tends to 1 as t → −∞, and on the remaining compact part φ is continuous. So φ is bounded.

*The Gaussian.* |e^{−πixs²}| = exp(−π·r²·(|Im x|·cos 2θ + Re x·sin 2θ)/(4|x|²) + O(r)) on the ray of angle θ. For small θ₁ this beats the bound for φ, uniformly in 0 ≤ θ ≤ θ₁. The kernel is bounded on S (it is a function of e^{2πs}, with limits 1 and 0 at the two ends, and S stays away from its poles).

So the integrand is bounded on S by a Gaussian in r times e^{C|r|}, and by Cauchy the integrals along the rays θ = 0 and θ = θ₁ agree. The line θ = θ₁ has the direction δ\* − θ₁ ∈ (0, π/2 − |arg b|). In (i), with p₀ = 0, it is a line of Proposition E of v30 (η = 0; the lines L\* + iη with η > −½ give the same integral, by the bound on the half-strip). In (ii) it passes between s₋₁ and s₀, and above −c_b for small θ₁ because η > −½: it is admissible for the strip 0 in the sense of v35. ∎

(Check: §5 line 5, with θ = 0.15.)

---

## 2. The flat solutions; solutions without poles

**Lemma P59 (the image of the flat solution; proved, given Lemma P50 of v83, which is given Theorem 64 of v73).** For Im x < 0, κ̂ > −½ and y ∉ q^ℕ: n_Q solves (E_{Q,E}) without the 1, n_P solves (E_{P²,−w̃P}) without the 1, and

  𝒦_y[n_P] = κ_y·n_Q,  κ_y = κ₀·(Pw̃;P²)∞·(−1;Q)∞/((P;P²)∞·(−E;Q)∞),

with κ₀ the constant κ of Lemma P50 (the case c₀ = 0). v91 gives the closed form κ_y = (w̃P;P²)∞/(x·(−E;Q)∞).

*Proof.* That n_Q, n_P solve the homogeneous equations is the first step of the proof of Lemma P50, with the factor sʲ in ρ_s. Write a superscript 0 for the objects at c₀ = 0 (those of v83), z₁ = z/E and T₁ = T/w̃ = T(a₁). Since ρ_{w̃s}(1/w) = ρ_s(w̃/w):

  n_P(w) = n⁰_P(w/w̃)·j(−w/w̃; P²)/j(−w; P²),  n_Q(z) = n⁰_Q(z₁)·j(−z₁; Q)/j(−z; Q).

c_a is ν_y(a) at c₀ = 0 (c_a = i·P₀·e^{−πia} with P₀ = 2^{−1/2}b⁻¹Q^{1/6}P^{1/24}, and (P;P²)∞ = √2·P^{1/24}Q^{1/24}(−Q;Q)∞). So i₀(a) = [ν_y(a)·w̃/c_{a₁}]·i⁰₀(a₁) and i₁(a) = [ν_y(a)·w̃/c_{a₁}]·w̃·i⁰₁(a₁). With j(u/B; B) = −(u/B)·j(u; B), the quotient j(T₁/P²; P²)/j(T/P²; P²) is w̃⁻¹·j(T₁; P²)/j(T; P²). So

  𝒦_y[n_P](a) = [ν_y(a)·w̃/c_{a₁}]·[j(T₁; P²)/j(T; P²)]·𝒦⁰[n⁰_P](a₁) = κ₀·r(a)·n_Q(z),  r(a) = [ν_y(a)·w̃/c_{a₁}]·h(a₁)/h(a),  h(a) = j(T; P²)/j(−z; Q),

by Lemma P50 at the point a₁. Both theta functions in h have simple zeros exactly at a ∈ ½ + ℤ + xℤ, so h is entire without zeros; h(a + 1) = −T⁻¹·h(a) and h(a + x) = (Q/z)·h(a). The function e^{−πi(a−½)²/x + πia/x − πia} has the same two multipliers, so h is a constant times it (the quotient is entire and doubly periodic), and h(a₁)/h(a) = e^{2πic₀a/x − 2πic₀/x − πic₀²/x + πic₀}. With ν_y(a)/c_{a₁} = [Φ_b(iκ/b)/Φ_b(ix/(2b))]·e^{−πic₀ + πic₀²/x − 2πiac₀/x} all exponentials cancel against w̃ = e^{2πic₀/x}: r = Φ_b(iκ/b)/Φ_b(ix/(2b)), and Φ_b(ix/(2b)) = (P;P²)∞/(−1;Q)∞. ∎

(Check: §5 line 3, both forms of κ_y.)

**Lemma P60 (no solution without poles; proved).** Let 0 < |Q| < 1, −E ∉ Q^ℤ and γ ∈ ℂ. If u is holomorphic on ℂ∖{0} and u(z) − (z/Q)·u(z/Q) − E·(z/Q²)·u(z/Q²) = γ, then γ = 0 and u = 0.

*Proof.* Let u = Σ_{n∈ℤ} cₙzⁿ. Comparing coefficients: cₙ = Q^{−n}(1 + E·Q^{−n})·cₙ₋₁ + γ·δ_{n,0}, and no factor 1 + E·Q^{−n} vanishes. If cₙ ≠ 0 for some n ≥ 0, then cₙ₊ₖ ≠ 0 for all k ≥ 0 and |cₙ₊ₖ/cₙ₊ₖ₋₁| → ∞, so Σ_{n≥0} cₙzⁿ has the radius of convergence 0. So cₙ = 0 for n ≥ 0. If c₋₁ ≠ 0, then c₋ₘ ≠ 0 for all m ≥ 1 and |c₋ₘ₋₁/c₋ₘ| = |Q|^{−m}/|1 + E·Qᵐ| → ∞, so Σ c₋ₘz^{−m} diverges for every z. So u = 0, and then γ = 0. ∎

This is Proposition Q (iii) of v30 and Lemma U0 of v31 for every member. The condition is needed: for −E = Q^N with N ≥ 1, that is y = q^{1−N}, the series 𝔉(z, y; q) is a polynomial in z and solves the equation with γ = 1 for every q. These points have κ̂ = ½ − N ≤ −½. The lemma also holds at E = −1 (v89 §2).

---

## 3. The theorem

**Theorem 89 (proved, given Proposition Q (i) of v30, Proposition M (iii) of v35, and Theorem 64 of v73).** As in §0 item 1.

*Proof.* *0. The conditions.* For κ̂ > −½: w̃P ∈ P^{−2ℕ₀} means c₀ = −½ − k + mx with k ≥ 0 and m = κ̂ − ½ ≥ 0, and then −E = Q^{−m}; and −E = Q^N with N ≥ 1 means κ̂ = ½ − N ≤ −½. So y ∉ q^ℕ, which is −E ∉ Q^{−ℕ₀}, gives −E ∉ Q^ℤ and w̃P ∉ P^{−2ℕ₀}: both families of sums exist (Theorem 78), ν_y(a) is finite and not 0, Lemma P60 applies, and by Lemma P56 the line of the strip 0 exists (κ ∉ Σ(x)).

*1. The difference.* Let D_μ(a) = f_μ(z) − Φ_y[g_ν](a) with ν = e^{2πiα/x}. By Theorem 78 and Lemma P57 (c), D_μ has period 1 in a and L_E·D_μ = 0. j₀, i₀, i₁ are entire in a. The poles of D_μ are at most simple and lie where −μz ∈ Q^ℤ or νT ∈ P^{2ℤ}; both conditions say a ≡ ½ − α modulo ℤ + xℤ. Write S_μ for this set.

*2. Two directions.* Let α′ ≢ α modulo ℤ + xℤ, with μ′, ν′. By Lemma P51 (ii) of v83, whose proof holds for every (B, s), f_μ − f_μ′ = e_Q(z)·n_Q(z) and g_ν − g_ν′ = e_P(w)·n_P(w), where e_P is invariant under w → P²w. By Lemma P59,

  D_μ − D_μ′ = [e_Q(z) − κ_y·e_P(−T)]·n_Q(z).

As functions of a, e_Q(z) and e_P(−T) are elliptic for ℤ + xℤ, with the same divisor: simple poles at a ≡ ½ − α, ½ − α′ and zeros at a ≡ ½, ½ − α − α′. So κ_y·e_P(−T) = λ·e_Q(z) with a constant λ = λ(α, α′), and

  D_μ − D_μ′ = (1 − λ)·(f_μ − f_μ′).

*3. λ does not depend on the directions.* Every f_μ has a pole: otherwise it would be holomorphic on z ≠ 0 with L_E·f_μ = 1, against Lemma P60. Take three directions, pairwise different modulo ℤ + xℤ, and add the relation of step 2 for the pairs (1, 2) and (2, 3) and subtract the one for (1, 3):

  (λ₁₃ − λ₁₂)·f₁ + (λ₁₂ − λ₂₃)·f₂ + (λ₂₃ − λ₁₃)·f₃ = 0.

The pole sets S₁, S₂, S₃ are disjoint and each f_k has a pole on its own set, so all three coefficients vanish. Since λ is symmetric in its two directions, it has one value λ for all pairs.

*4. The end.* By steps 2 and 3, C = D_μ − (1 − λ)·f_μ is the same function for all μ. Its poles lie in S_μ for every μ, so it has none. It has period 1 in a, so it is a holomorphic function of z on ℂ∖{0}, and L_E·C = −(1 − λ). By Lemma P60, λ = 1 and C = 0. So D_μ = 0. ∎

(Check: §5 lines 1, 4.)

*Remarks.*

1. **Why no lattice points are needed.** In v83 and v87 the constant λ was found by evaluating at z = −1, −1/Q, where the canonical solutions were known. Here it comes from the inhomogeneous equation: D_μ solves the homogeneous equation and f_μ the inhomogeneous one, and a combination of the two without poles cannot exist unless it is 0. The same fact, that the equation has no series solution for |q| > 1, was the obstacle in v30 §6.
2. **The value of κ_y is not used.** The proof needs only that 𝒦_y[n_P] is a constant times n_Q. The value of the constant then follows from λ = 1, that is κ_y·e_P(−T) = e_Q(z), an identity of theta functions that can also be proved from Jacobi's transformation (§6 item 4).
3. **The directions.** α ↦ α/x is the isomorphism ℂ/(ℤ + xℤ) → ℂ/(ℤ + (1/x)ℤ) of the curves of directions, as in Theorems 83 and 88. It does not depend on the member. With ν = e^{−2πiα/x} the poles of the two sides do not match.
4. **The same member, different duals.** c₀ and c₀ + 1 give the same y and the same left side, but w̃ changes by P²: the right side is then written with the member (P², −w̃P³). The theorem holds for both; §5 tests y = −q with c₀ = 0 (the pair on the right) and with c₀ = 1.
5. **The range of κ̂.** The proof covers κ̂ > −½. The numerics use the formula of Theorem 38 for J₀, which is stated for −½ < κ̂ < 3⁄2, and cover that range only. For κ̂ ≤ −½ the line of the strip 0 need not exist; Theorem Y′ of v35 then has the tails of the series, with lines for the strips k ≥ 1, and the same proof should give the statement with f_μ minus finitely many terms. Not done.

---

## 4. Consequences

**Corollary 1 (y = −q; proved, given what Theorem 89 is given).** At c₀ = 0, Theorem 89 is Theorem 83 of v84 (and Theorem 82 for the three pairs). This proof uses Proposition Q (i), Theorem 64 (through Lemma P50), Theorem 78 and Lemma P51; it does not use Theorems 37, 66, 67 or 81.

- Theorem 81 of v82 is the case a = ½, ½ + x.
- **The second statement of Theorem 67 (proved, given Theorems 64, 66, 76 (d), 77, 80).** In the proof of Theorem 81 the two sides at a = ½, ½ + x are 𝒩 + ℳ·G(−P) + ε(ν)·κ₊·U₊ (Theorems 80, 64) and (X + ½(Q;Q²)²∞[ĉ − c_Q·T_Q(−μ)²])·U₊ + Y·U₋ (Theorems 77, 76 (d), 66), and for the pair (μ, ν) = (Q^{1/2}, −1) the identity ε(ν)·κ₊ = ½(Q;Q²)²∞[ĉ − c_Q·T_Q(−μ)²] is proved there from Jacobi's identity and the laws of η. With Theorem 89 for the equality of the two sides: 𝒩 + ℳ·G(−P) = X·U₊ + Y·U₋. The proof in v73 used Theorem 37 and the law of the Mordell integral (Theorem 49 of v65); this one uses neither.

**Corollary 2 (y = −q^{1/2}; proved, given what Theorem 89 is given).** At c₀ = −x/2, Theorem 89 is Theorem 88 of v87, now without Theorems 50, 80, 84 and without the relation taken as given there.

- **The law of Theorem 50 (proved, given Theorem 80 and M·V₊(P) = ρ₊·V₊(R) of v67).** At a = ½, ½ + x the two sides of Theorem 88 are G(R) + ε_R(μ)·V₊(R) and N + M·G(P) + ε_P(ν)·ρ₊·V₊(R), and ε_R(μ) = ρ₊·ε_P(ν) by the computation in the proof of Theorem 84 (the Weierstrass function of the direction). So N = G(R) − M·G(P). The proof in v65 used Theorems 37, 38 and the law of the Mordell integral; this one uses none of them.

**Corollary 3 (the third point of order two; proved, given what Theorem 89 is given).** At c₀ = ½ − x/2: y = q^{1/2}, the member (Q, −Q^{1/2}), κ̂ = 0, w̃ = −P, and the dual member is (P², P²), which is y = −1 at the base p². Theorem 89 holds there (§5).

**What the corollaries change.** The dualities of the sums at every z (Theorems 82, 83, 88) no longer rest on the closed forms of the canonical solutions. The dependence now runs the other way: the laws of the canonical solutions on the lattice (Theorems 50, 67) follow from the duality of the sums and the lattice values of the sums (Theorems 77, 80). The closed forms themselves (Theorem 66 for X, the function W of Theorem 50) are still needed to say what the lattice values are.

---

## 5. Numerics (`psi_star/v88/run_log.txt`)

x = 0.3 − 0.6i and −0.4 − 0.7i; c₀ = 0.13 + 0.1i, −0.21 + 0.05i, 0.4 − 0.1i, 0, −x/2, ½ − x/2, 1 (κ̂ between 0 and 0.67); 25 digits. J₀ by the formula of Theorem 38, I by the formula of Theorem 37.

| line | statement | result |
|---|---|---|
| 1 | Theorem 89 at a = 0.37 + 0.1i, 0.6 − 0.05i and α = 0.2 + 0.1i, −0.33 + 0.27i (relative) | ≤ 9·10⁻²⁵ |
| 1 | the same with ν = e^{−2πiα/x} | 0.27 … 18 |
| 2 | Lemma P57 (a), (b): six relations at a = 0.45 − 0.1i, 0.62 + 0.08i (absolute; values of size 0.1 to 7) | ≤ 5·10⁻²², at five of the fourteen points up to 1.3·10⁻¹⁶ |
| 3 | Lemma P59: 𝒦_y[n_P]/n_Q at three a (relative spread); against κ₀·r(a) and against the closed form of κ_y | ≤ 6·10⁻²⁵; ≤ 3·10⁻²⁵ |
| 4 | κ_y·e_P(−T) = e_Q(z) (λ − 1) | ≤ 3·10⁻²⁵ |
| 5 | Lemma P58: J₀ and I by quadrature along the line turned by θ = 0.15 at a = 0.37 + 0.1i, against the formulas of Theorems 38, 37 (relative) | ≤ 2·10⁻²⁵ |
| 6 | Lemma P56, the two steps, by quadrature on the lines of v56 at the heights η and η + 1: ν_y(a)·(J₀ − J₁) = 1; J₁ against e^{πix}(z/E)·[J₀(v + b) + e^{πix}J₀(v + 2b)] (relative) | ≤ 10⁻²⁵; ≤ 10⁻²⁵, at one point 2·10⁻²³ and 1.3·10⁻²² |

Line 2: the larger values are residuals of L_E·i₀ = 0 where the formula of Theorem 37 for I at a + 2x loses digits by cancellation. At the worst point (x = −0.4 − 0.7i, c₀ = ½ − x/2, a = 0.45 − 0.1i) the residual is 1.3·10⁻¹⁶ at 25 digits and 6·10⁻³² at 40 digits (run in the session with the series lengthened; not part of the script).

Line 5 is a new test of Theorems 37 and 38 as well: the quadrature uses the product for 1/Φ_b on a line of v35, the formulas use the Mordell integrals and series of v55, v56.

---

## 6. Open items

1. y = q as the limit c₀ → ½ of Theorem 89 (§0 item 7): the poles of both sides, and why the law of v86 holds for means over a direction and its inverse only. Done in v89 (Theorems 90, 91 there): at y = q the sums have a simple pole in the parameter; expanding Theorem 89 there gives the law of v86 for regularised sums in every direction, with the same pairing of directions.
2. κ̂ ≤ −½: the statement with the tails of the series (Remark 5).
3. An independent check: Theorem 89 with other code for J₀ and I below the axis and other code for the sums; the proofs of Lemma P58 and of steps 2 to 4.
4. Lemma P50 (through Theorem 64) is the one place where the lattice points still enter, for the constant κ₀. A direct proof of 𝒦[n_P] ∝ n_Q from the relations of Lemma P57 would remove it; the value of the constant then follows from λ = 1. Tried in v91 without success: v91 gives a second proof of steps 2 to 4 of Theorem 89 (the difference is elliptic in the direction, and a lemma in two variables reduces the theorem to one residue), but that proof needs the constant as an input, so it does not remove Theorem 64 either; v91 §2 shows that the equation and the poles alone cannot do it.

## Scripts

`psi_star/v88/family.py` (6 minutes), `run_log.txt` (complete output), `README.md`.
