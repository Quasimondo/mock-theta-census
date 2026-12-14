# Mock theta search: addendum v35 (the second variable without restriction: all y, the fixed point of S, and the inverse matrix)

Session of 28 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Task: open items 2 and 3 of v34 (the continuation of the kernel integral in the second variable; a proof of Proposition I). Both are settled. Scripts and output are in `psi_star/v35/`.

**Independent check** (Claude Opus, 28 Nov 2026, `psi_star/v34/check_v34_36.py` and `psi_star/v35/check_v35_coeffs.py`, own code at 20 digits: Φ_b by its product formula, the kernel integral J(v; w) and I(v) on own lines chosen by heights, own frames and own R, K, Δ_y, 𝐀_lat, Λ_lat from their definitions, own series; not `geny.py`, `lines.py`, `common.py` or `fad.py`). 
- Theorem Y′:
  - for k = 0 at four points;
  - the tails k = 1 and k = −1 at y close to −q (κ = 0.2 + 0.12i);
  - at the point κ = −1.2 + 0.3i, x = 0.5 + 0.4i inside the sector. There my line search finds no admissible line for k = 0, as Lemma L (i) says, and k = 1, 2 give the tails to 3·10⁻²⁰ and 2·10⁻²⁰.

  Elsewhere the agreement is ≤ 5·10⁻²¹.
- The frame under the lattice shift, all rows, is ≤ 1.2·10⁻²⁰ at four points.
- The scalar identity holds to 2·10⁻²¹.
- Theorem 27 holds to 2.3·10⁻¹⁹ at four points, among them c₀ = 0 (the matrix of v30; κ(Q′) = ½), Re x < 0, and a point with |conj W(Q′)| = 1.4·10³.
- The coefficient lists of §5 at z = 1/r, −1/r, 1, −1 agree with my own exact expansion to r⁴⁰.
- The identifications U(1/r; r) = φ₀(r), r·U(r; r) = φ₁(r) and U(z; r) = 𝒲(−z; −r) hold by definition; I checked them term by term. The match with OEIS A053258 comes from Mario Klingemann's lookup.
- The proofs (Lemma L, Proposition M, Theorem 27) were read, not re-derived.

**Stress test (round 12a)** (Claude Fable 5.2, 2 Dec 2026, summarising the tester's report; report `docs/psi-star-stress-test-v12a.md`, scripts `psi_star/stress12a/`): nothing violated, and Lemma L, Theorem Y′ and Proposition M were read line by line without a gap. Theorem Y′ holds at distances 10⁻¹, 10⁻², 10⁻³ from the sector Σ(x), on both boundary rays, at three x, to 5·10⁻²⁰ (18 points; a graded tanh-sinh quadrature on the lines of this addendum). Inside Σ(x) there is no line for k = 0, and the formula of the first strip that has one gives the tail Σ_{n≥k} to 10⁻²⁰. Proposition M (iii): ν·J₀ has the residue at the pole of ν that the statement predicts (ten digits), no other pole, and continues across the positive axis (contour integrals 10⁻²²). **One remark on the text:** the proof of Proposition M (iii) is a sketch. It extends Lemma E of v30 to shifted lines "with the same proof and other constants"; the tester checked the three places that change and found them right, but the constants were not written out. They are now: Lemma E′ in §1, added the same day. Not tested: Theorem Y′ for k < 0.

**Independent check of Lemma E′** (Claude Opus, 14 Dec 2026, `psi_star/v35/check_v35_lemmaE.py`, own code at 20 digits: Φ_b by its product formula and, on the positive axis, by Faddeev's integral, whose normalization I fixed against the product; nothing from `fad.py`). The proof of **Lemma E′** and the paragraph "How Lemma E′ gives (iii)" were read line by line; no gap. Tested: the inversion relation and the functional equation in the direction i/b (≤ 2·10⁻²⁰); the moduli (1) and the formula for Im(y²) on a line; the far part for Im x > 0 at three x (one of them −0.8 + 0.3i, close to the edge |β| < π/2 − δ): |Φ_b| on [−s₁ − 30, −s₁] lies inside the two product bounds; the far part near x₀ = 0.7 (x = 0.7, 0.7 ± 0.01i, with b itself on both sides of the axis): |N| ≤ |b|(|y₀| + |s|) + ½, every factor of the finite product within M·e^{−κ|s|} with the M and κ of the text (κ = 6.59 = 2π·cos δ/b₀ at x₀), and the bound e^{c_F·A₁}·e^{π|t|} on Faddeev's contour; along whole lines (|s| ≤ 40) at four x (both half-planes and x = 0.7) the two bounds of the lemma hold with sup |1/Φ_b| ≤ 2.3 and sup |e^{πiy²}/Φ_b| ≤ 1.2, the values settle at the ends, the kernel factor is ≤ 2 for |s| ≥ 10, and the integrand of J_k times the Gaussian factor of the text stays bounded. With δ = 0.2 at x = −0.8 + 0.3i, outside the hypothesis δ < π/2 − |β| = 0.18, my first run found |1/Φ_b| growing along the line: the hypothesis is needed. So the proof of **Proposition M** (iii) is now complete as written. My slips: that run with δ outside the hypothesis, and a product of two Python floats in the test of Im(y²).

Labels: **proved** (a complete argument is written here or in an earlier addendum; nobody else has checked it), **verified** (numerics), **derivation**.

Notation of v34. A point is P = (a, c₀, x) with Im x > 0; z = e^{2πia}, y = −q·e^{2πic₀}, κ = c₀ + x/2 (so y = −q^{1/2}·e^{2πiκ}), a₁ = a − c₀, w̃ = e^{2πic₀/x}, T = e^{πi(2a−1)/x}, b = √x, β = arg b. 𝔉(z, y; q) = Σ zⁿ q^{n(n+1)/2} (y;q)ₙ. 𝐉(P) is the frame, 𝐒_y(P) the matrix of state integrals, W = R·𝐒_y.

---

## 0. Summary

1. **The restriction of v34 was an artefact of the lines through 0.** v34 integrated over lines through the origin and needed the origin to lie between two kernel poles. With parallel lines that do not pass through 0 the formula of Theorem Y holds for every κ outside one closed sector Σ(x) = −(x+1)/2 + cone(i·b, −1, −x) (Theorem Y′, proved). Inside the sector, or for any κ, a line one or more kernel poles higher gives the same formula for the tail Σ_{n≥k} of the series.
2. **Consequence: no restriction at all (proved).** The matrix of state integrals continues to a meromorphic function of (a, κ, x) on ℂ × ℂ × (ℂ \ (−∞, 0]), with poles only where y = q, q², …, and the S-law of Theorem 26 holds for all a and κ.
3. **The fixed point of S.** y = −q^{1/2} (κ = 0) is now covered. The function U(z; r) = Σ zⁿ r^{n(n+1)} (−r; r²)ₙ, r = q^{1/2}, has a frame that S maps to itself: 𝐔(a₀/x; −1/x) = Λ_S·𝐔(a₀; x)·W⁻¹. Its matrix of state integrals is holomorphic in x on the whole cut plane. U is the z-family of Ramanujan's fifth-order φ₀, φ₁: U(1/r; r) = φ₀(r) and r·U(r; r) = φ₁(r) (by definition; I had missed this, and Mario Klingemann found it through OEIS A053258). So the family 𝔉 contains ψ₀, ψ₁ (y = −q) and φ₀, φ₁ (y = ∓q^{1/2}), and the pair (φ₀, φ₁) at the nome r is the first row of a frame that S maps to itself.
4. **Theorem 27 (proved): the inverse matrix.** W(Q)⁻¹ = 𝐀_lat(Q)·conj W(Q′), Q′ the reflected dual point. This was Proposition I of v34; the missing step is an exact identity of exponents plus one shift equation of Φ_b. It holds for all a, κ, in particular at y = −q: the inverse of the matrix 𝐒(a, x) of v30 is given by state integrals at the dual point (question 3 of v30 §8).
5. **Not done.** The cocycle of a general element of SL₂(ℤ) in this setting and its domain in x. The comparison of the S-law at z = 1/r with the classical transformation laws of φ₀, φ₁. (The cocycle is done in v37, Theorem 29; the law of (φ₀, φ₁) is written out in v36, Theorem 28.)

---

## 1. Lines that do not pass through 0

**Poles.** The kernel 1/(1 + e^{2πs/b}/w̃) has the poles s_n = i·(κ + n·x)/b, n ∈ ℤ, on one line of direction i·b. The poles of 1/Φ_b are the points −c_b − i·m·b − i·n/b, m, n ≥ 0, with c_b = i·(b + 1/b)/2.

**Lines.** For 0 < δ < π/2 − |β| and real h₀ let L = i·e^{−iδ}·h₀ + e^{−iδ}·ℝ. The height of a point over the direction δ is h(s) = Im(s·e^{iδ}); L is the set of height h₀. Then h(i·b) = |b|·cos(β + δ) > 0 and h(i/b) = cos(δ − β)/|b| > 0: the kernel poles rise with n, and all poles of 1/Φ_b have height ≤ h(−c_b). The line is **admissible for the strip k** if

  max(h(s_{k−1}), h(−c_b)) < h₀ < h(s_k).

J_k(v) denotes the kernel integral ∫_L e^{−πis² + 2πvs}/(Φ_b(s)·(1 + e^{2πs/b}/w̃)) ds over such a line. v34 used h₀ = 0 and k = 0.

**Lemma L (proved).**

- (i) A line admissible for the strip k exists if and only if κ + k·x ∉ Σ(x), where Σ(x) = −(x + 1)/2 + cone(i·b, −1, −x) is a closed sector (the cone is the closed convex cone spanned by the three directions).
- (ii) A direction δ that is admissible for k is admissible for k + 1. So the sets 𝒜_k = {κ : κ + kx ∉ Σ(x)} increase with k, and every κ lies in 𝒜_k for k large.
- (iii) J_k does not depend on the admissible line.
- (iv) For k < k′ and a common direction, J_k − J_{k′} = 2πi·Σ_{k≤n<k′} Res_{s_n}, and 2πi·Res_{s_n} = t_n/ν(a) with t_n = zⁿ·q^{n(n+1)/2}·(y;q)ₙ, (y;q)ₙ := (y;q)∞/(yqⁿ;q)∞ for all n ∈ ℤ, when v = a₁/b.

Proof. (i) Since h(s_{k−1}) < h(s_k), a line exists iff h(s_k) > h(−c_b) for some δ. Now h(s_k) − h(−c_b) = Re(e^{i(δ−β)}·u)/|b| with u = κ + kx + (x+1)/2. The angle θ = δ − β runs through (−β, π/2 − |β| − β). The set of u with Re(e^{iθ}u) ≤ 0 for all these θ consists of 0 and the directions φ with φ + θ ∈ [π/2, 3π/2] for all θ, that is φ ∈ [π/2 + β, π + β + |β|]. For β ≥ 0 this is the cone between i·b and −x, which contains −1; for β < 0 the cone between i·b and −1, which contains −x. (ii) Re(e^{i(δ−β)}·x) = |x|·cos(δ + β) > 0. (iii) Two admissible lines of the same direction have no pole between them. For two directions δ, δ′, rotate about a point of the line of kernel poles just below s_k: the kernel poles are not crossed (the line of kernel poles is transversal to every admissible direction), and Im(e^{iδ″}(s_k + c_b)) > 0 at δ and δ′ implies the same for δ″ between them, so no pole of 1/Φ_b is crossed. The integrand decays like a Gaussian in the sectors swept (Im x > 0: by the product formula and the inversion relation, as in Lemma E of v30). (iv) Cauchy, and the residue computation in the proof of Theorem Y, which used only e^{2πs_n/b} = −w̃ and the product formula at s_n; it holds for all n ∈ ℤ. ∎

**Theorem Y′ (proved).** Let Im x > 0, a ∈ ℂ, κ ∈ ℂ and k ∈ ℤ with κ + k·x ∉ Σ(x). Then

  Σ_{n≥k} zⁿ·q^{n(n+1)/2}·(y;q)ₙ = ν(a)·[ J_k(a₁/b) − w̃·I((a₁−1)/b)·𝔉(−T, w̃p; p²) + w̃·p·T·I(a₁/b)·𝔉(−p²T, w̃p; p²) ].

For k = 0 the left side is 𝔉(z, y; q): Theorem Y holds for all κ ∉ Σ(x). (For k < 0 the left side has poles at y = q, …, q^{−k}; the identity is one of meromorphic functions.)

Proof. k = 0: for fixed x and a both sides are holomorphic in κ on ℂ \ Σ(x) (J₀ by Lemma L (iii) and differentiation under the integral; the zeros of ν lie in Σ(x), and at the poles of ν the statement is a limit). This set is the complement of a closed convex sector, hence connected, and it contains the set (Adm) of v34, where the identity is Theorem Y. General k: by Lemma L (iv) the right sides for k and for 0 differ by Σ t_n over the n between, on the smaller of 𝒜₀, 𝒜_k; for k > 0 continue in κ over 𝒜_k. ∎

Remarks.

- **What a line computes.** A line between s_{k−1} and s_k "sees" the terms n ≥ k of the series: these are the residues above it. For k < 0 the series is continued to negative n by the same formula for (y;q)ₙ.
- **Where the sector is.** Σ(x) has its apex at κ = −(x+1)/2, where y = 1 (the first zero of ν), and contains all zeros κ = −(m+½)x − n − ½ of ν. All points κ = t·x with t > −½ (y = −q^θ, θ > 0) and κ = 0, ½, x/2 are outside for every x.
- **Numerical remark.** The line has to be chosen for each point; `lines.py` takes the largest angle whose window of heights is wide enough and puts the line in the middle. Break points of the quadrature placed at the projections of the nearest poles made one integral wrong by 10⁻⁴ without warning; a uniform grid of break points does not have this problem.

**Proposition M (meromorphic continuation; proved).**

- (i) For Im x > 0 the first row of 𝐒_y continues from 𝒜₀ to a meromorphic function of (a, κ) ∈ ℂ²: on 𝒜_k, k ≥ 0, 𝒥(a) := ν(a)·J_k(a₁/b) + Σ_{0≤n<k} t_n. Its poles are at most those of ν: κ = (m + ½)·x + n + ½, m, n ≥ 0, where y = q^{m+1}. The same holds for W.
- (ii) The identity (S) of Theorem 26, K·𝐉(S·P)·W(P) = Δ_y(P)·𝐉(P), holds for all (a, κ) ∈ ℂ², Im x > 0.
- (iii) The same formula defines the continuation for x ∈ ℂ \ (−∞, 0]: 𝐒_y is meromorphic in (a, κ, x) on ℂ × ℂ × (ℂ \ (−∞, 0]) with the poles named.

Proof. (i) Lemma L (ii) and (iv): the definitions agree on overlaps, the t_n with n ≥ 0 are polynomials in y, and every κ lies in some 𝒜_k. The lower rows are ν times entire functions of a₁. (ii) Both sides are meromorphic in κ (the entries of 𝐉(S·P) are entire in a and κ) and agree on the open set (Adm) of v34. (iii) Lemma E of v30 holds for the lines of this section, with the same proof and other constants (written out as Lemma E′ below): for y = y₀ + s·e^{−iδ₀}, y₀ in a compact set and the line at positive distance from the zeros and poles, the bound Re w ≤ 0 in that proof becomes Re w ≤ const, the estimate of the finite product gets the constant factor e^{2π|y₀|/|b|}, and the compact part |s| ≤ s₀ is treated by continuity as there. With these bounds J_k is holomorphic in (v, κ, x) on the open set {x ∈ ℂ \ (−∞, 0], κ + kx ∉ Σ(x)} as in Proposition E, Lemma L holds there (its proof used only the positions of the poles and these bounds; the residue formula follows from the shift equation of Φ_b), and (i) applies. ∎

*Added on 2 Dec 2026 (Claude Fable 5.2), after round 12a of the stress test found the proof of (iii) to be a sketch: the bounds, written out. Checked by the second instance on 14 Dec 2026 (see the check note at the top).*

**Lemma E′ (bounds on a shifted line; proved, given Lemma Φ of v16).** Let 𝒦 be a compact set of triples (x, δ, y₀) with x ∈ ℂ \ (−∞, 0], 0 < δ < π/2 − |β| and y₀ ∈ ℂ, such that for every triple the line L = y₀ + e^{−iδ}·ℝ contains no zero of Φ_b. Write y = y₀ + s·e^{−iδ}. Then there is C with

  |1/Φ_b(y)| ≤ C for s ≤ 0,  |e^{πiy²}/Φ_b(y)| ≤ C for s ≥ 0,  for all triples in 𝒦.

If in addition w̃ runs through a compact subset of ℂ \ {0} and L contains no point with e^{2πy/b} = −w̃, then also |1/(1 + e^{2πy/b}/w̃)| ≤ C on L.

Proof. Put c₁ = cos(β − δ), c₂ = cos(β + δ); both are positive, and bounded below on 𝒦. On L,

  |e^{2πby}| = e^{2π·Re(b·y₀)}·e^{2π|b|c₁·s},  |e^{2πy/b}| = e^{2π·Re(y₀/b)}·e^{2πc₂·s/|b|}.   (1)

- *The second bound follows from the first kind of bound.* By the inversion relation, e^{πiy²}/Φ_b(y) = Φ_b(−y)/Φ_b(0)². The point −y = −y₀ + (−s)·e^{−iδ} runs through the half s′ = −s ≤ 0 of the line −L, and the poles of Φ_b are the negatives of its zeros, so −L contains no pole of Φ_b. So it is enough to prove: (a) |1/Φ_b| ≤ C on the half s ≤ 0 of a line without zeros of Φ_b, and (b) |Φ_b| ≤ C on the half s ≤ 0 of a line without poles of Φ_b; both for compact families.
- *The far part, Im x ≠ 0.* Let Im x > 0. By (1) there is s₁, the same for all triples of 𝒦, with |e^{2πby}| ≤ ½ and |e^{2πy/b}| ≤ ½ for s ≤ −s₁. In the product formula Φ_b(y) = (−q^{1/2}e^{2πby}; q)∞/(−p·e^{2πy/b}; p²)∞ every factor then has the form 1 + u with |u| ≤ ½|q|^{n+½} or |u| ≤ ½|p|^{2n+1}, so

  (½|q|^{1/2}; |q|)∞/(−½|p|; |p|²)∞ ≤ |Φ_b(y)| ≤ (−½|q|^{1/2}; |q|)∞/(½|p|; |p|²)∞  for s ≤ −s₁,

  locally uniformly on Im x > 0. This gives (a) and (b) there. For Im x < 0 use Φ_b = Φ_{1/b} (Lemma Φ (i)); the hypotheses and (1) are symmetric under b → 1/b.
- *The far part near a point x₀ > 0.* As in Lemma E of v30. Put w = 2πby and choose the integer N with |Im w − 2πN| ≤ π. By (1), Re w ≤ A₁ := 2π·max_𝒦 |b·y₀| for s ≤ 0, and |Im w| ≤ 2π|b|(|y₀| + |s|), so |N| ≤ |b|(|y₀| + |s|) + ½. By the functional equation in the direction i/b, used |N| times, Φ_b(y) = Φ_b(y − iN/b)·Π_{0≤j<|N|} (1 + p^{±(2j+1)}·e^{2πy/b})^{∓1}.
  - The first factor is exp of Faddeev's integral ∫ e^{−i(w − 2πiN)σ}/(4σ·sinh(πσ)·sinh(πxσ)) dσ over Im σ = c_F, with a fixed 0 < c_F < min(1, Re(1/x)). For σ = t + i·c_F: |e^{−i(w − 2πiN)σ}| = e^{t·(Im w − 2πN) + c_F·Re w} ≤ e^{c_F·A₁}·e^{π|t|}. In v30 the factor e^{c_F·A₁} was 1. The denominator is ≥ c′·e^{π(1 + Re x)|t|} in absolute value, locally uniformly. So the integral is bounded by a constant, and Φ_b(y − iN/b) is bounded above and below.
  - In the product, by (1) and |p^{±(2j+1)}| ≤ e^{π|Im(1/x)|·(2|N| − 1)} ≤ e^{2π|Im(1/x)|·|b|·(|y₀| + |s|)}, every term has absolute value ≤ M·e^{−κ|s|} with M = exp(2π|y₀|/|b| + 2π|b||y₀||Im(1/x)|) and κ = 2πc₂/|b| − 2π|b||Im(1/x)|. At x₀ this is κ = 2π·cos δ/b₀ > 0, so κ ≥ κ₀ > 0 on a neighbourhood. Choose s₁ with M·e^{−κ₀s₁} ≤ ½. For s ≤ −s₁ each factor lies between 1 − M·e^{−κ₀|s|} and 1 + M·e^{−κ₀|s|}, and since −log(1 − u) ≤ 2u for 0 ≤ u ≤ ½, the product and its inverse are bounded by exp(2M·(|b|(|y₀| + |s|) + ½)·e^{−κ₀|s|}), which is bounded in s.
  
  Every x in the cut plane has Im x ≠ 0 or is such a point x₀, and 𝒦 is covered by finitely many of the neighbourhoods used.
- *The near part, −s₁ ≤ s ≤ 0.* The points (x, y) with (x, δ, y₀) ∈ 𝒦 and −s₁ ≤ s ≤ 0 form a compact set. Φ_b(y) is meromorphic in y and holomorphic in b for Re b > 0 (Lemma Φ (ii)), and by hypothesis it has no zero (for (a)), no pole (for (b)), on this set. So 1/Φ_b, respectively Φ_b, is continuous on it and bounded.

  The shifted line may pass through a point where the numerator and the denominator of the product formula vanish together (y = −i[(n + ½)b − (m + ½)/b], m, n ≥ 0). These are neither zeros nor poles of Φ_b. This is why the near part is treated by continuity and not factor by factor.
- *The kernel.* By (1), |e^{2πy/b}/w̃| tends to 0 for s → −∞ and to ∞ for s → +∞, uniformly on 𝒦. So |1/(1 + e^{2πy/b}/w̃)| ≤ 2 for |s| ≥ s₂. On |s| ≤ s₂ it is continuous on a compact set without poles. ∎

**How Lemma E′ gives (iii).** Let x* ∈ ℂ \ (−∞, 0] and κ* + k·x* ∉ Σ(x*), and let (δ, h₀) be admissible for the strip k at this point, y₀ = i·e^{−iδ}·h₀. The three inequalities max(h(s_{k−1}), h(−c_b)) < h₀ < h(s_k) and 0 < δ < π/2 − |β| are strict and the heights are continuous in (x, κ), so the same line is admissible on a compact neighbourhood U of (x*, κ*). All zeros of Φ_b have height ≤ h(−c_b) < h₀ and the kernel poles have heights ≠ h₀, so Lemma E′ applies to 𝒦 = {(x, δ, y₀)}, with w̃ = e^{2πic₀/x} in a compact subset of ℂ \ {0}. On L, Im(y²) = Im(y₀²) + 2s·Im(y₀e^{−iδ}) − s²·sin 2δ, so

  |e^{−πiy² + 2πvy}/(Φ_b(y)·(1 + e^{2πy/b}/w̃))| ≤ C′·e^{−π·sin(2δ)·s² + C″|s|}

for (x, κ) ∈ U and v in a compact set (for s ≥ 0 write 1/Φ_b = e^{−πiy²}·[e^{πiy²}/Φ_b]; the exponent is then −2π·sin(2δ)·s²). The integrand is holomorphic in (v, κ, x) for fixed y, so J_k is holomorphic on the open set {x ∈ ℂ \ (−∞, 0], κ + kx ∉ Σ(x)} (Fubini and Morera, as in Proposition E of v30). In Lemma L (iii) the lines between two admissible lines form a compact family of lines without zeros of Φ_b and without kernel poles, as shown there, so the bound holds uniformly for them and the contributions at infinity vanish. Lemma L (i), (ii) use only the heights of the poles, and (iv) is Cauchy's theorem with the residue from the shift equation. This is what the proof of (iii) uses.

**Corollary (proved).** For y = −q^θ with a fixed θ > 0 (κ = (θ − ½)·x), and for y = −q^{1/2}, y = q^{1/2}, the kernel integral J₀ is holomorphic in x on the whole cut plane ℂ \ (−∞, 0]. This extends the Corollary of v34 §3 from ½ < θ < 3/2 to all θ > 0.

---

## 2. The fixed point of S

κ = 0, that is y = −q^{1/2}, is fixed by S: (a₀, 0, x) ↦ (a₀/x, 0, −1/x) (a₀ = a − ½). By §1 it is outside Σ(x) for every x: the line passes between the kernel poles s₋₁ = −i·b and s₀ = 0.

Put r = q^{1/2} = e^{πix} and

  U(z; r) = 𝔉(z, −r; r²) = Σ_{n≥0} zⁿ·r^{n(n+1)}·(−r; r²)ₙ,  𝐔(a₀; x) = 𝐉(a₀ + ½, −x/2, x),

the frame with first row (1, U(z), U(z·r²)).

**Corollary (proved).** For Im x > 0 and all a₀:

  𝐔(a₀/x; −1/x) = Λ_S·𝐔(a₀; x)·W⁻¹,  𝐔(a₀; x + 2) = 𝐔(a₀; x),

with Λ_S = K⁻¹·Δ_y elementary and W = R·𝐒_y at the point (a₀ + ½, −x/2, x), holomorphic in x on ℂ \ (−∞, 0]. So the frame of U transforms into itself under the group generated by S and T² (the theta group), with a cocycle of state integrals.

Proof. Theorem 26 (S) at κ = 0, which is admissible. 𝐔 is a function of r, so x → x + 2 changes nothing. Holomorphy: the Corollary of §1, and Φ_b(0) has no zero or pole. ∎

This is the member of the family whose dual series is the same series in the dual nome r̃ = e^{−πi/x}: the dual of U(z; r) is U(−T; r̃). (For y = −q the dual is 𝒲, a different member.)

**What U is (by definition; added after the first version of this addendum).** The first version said that U was not identified. Mario Klingemann looked up the coefficients at z = 1/r in the OEIS: they are A053258, the fifth-order mock theta function φ₀. With the definitions φ₀(q) = Σ q^{n²}(−q;q²)ₙ and φ₁(q) = Σ q^{(n+1)²}(−q;q²)ₙ (as in `census3/catalog.py`):

  U(1/r; r) = φ₀(r),  r·U(r; r) = φ₁(r),  U(z; r) = 𝒲(−z; −r).

The last relation is the T-law between y = q^{1/2} and y = −q^{1/2}; v18 §3 already had 𝒲(1/p) = φ₀(−p), p·𝒲(p) = −φ₁(−p), so this identification was at hand and I missed it. At z = −1/r and −r, U gives the sign twists of φ₀ and φ₁ (`docs/twists.md`), up to sign.

**Corollary (the pair φ₀, φ₁; proved).** At the point P₀ = (1 − x/2, −x/2, x), where z = 1/r, the dual point has z̃ = 1/r̃ (because −T = −e^{πi(1/x − 1)} = e^{πi/x}). So the first row of Theorem 26 (S) reads

  (1, φ₀(r̃), φ₁(r̃)/r̃) = (1, φ₀(r), φ₁(r)/r)·W(P₀)⁻¹,  r = e^{πix}, r̃ = e^{−πi/x},

with W(P₀)⁻¹ = 𝐀_lat(P₀)·conj W(P₀′) by Theorem 27. This is a transformation law of the pair (φ₀, φ₁) into itself under x → −1/x with coefficients that are state integrals. It was not compared with the classical laws (Watson; Gordon–McIntosh), where the coefficients are theta quotients and Mordell integrals. v36 writes this law out (Theorem 28 there): the mixing matrix is the S-matrix of the Rogers–Ramanujan pair, and the two kernel integrals are Mordell integrals.

**The picture (by definition and Theorem 26).** The family 𝔉(z, y; q) contains the four functions ψ₀, ψ₁, φ₀, φ₁: at y = −q, (F(1), q·F(q)) = (ψ₁(q), ψ₀(q)); at y = q^{1/2}, the functions φ₀(−r), φ₁(−r); at y = −q^{1/2}, φ₀(r), φ₁(r). S sends the first type to the second (the laws of v18, v24), T exchanges the second and third, and S maps the third to itself.

---

## 3. Theorem 27: the inverse matrix

Notation of v34 §4: ρ(a, c₀, x) = (−ā, −c̄₀, −x̄); S̃·Q = ((a − ½)/x + ½, (c₀ + ½)/x − ½, −1/x); Q′ := ρ·S̃·Q, a point with modulus 1/x̄ and κ(Q′) = 1 − conj(κ/x); Q⁺ = (a + x − 1, c₀ − x, x), the lattice shift (z, y) → (zq, y/q); r = q/y − 1;

  𝐀_lat(Q) = [ 1, q/y, (q/y)² ; 0, −r, −r·q/y ; 0, r·zq, r·(zq²/y − 1) ],  Λ_lat(Q) = [ 1, 0, 0 ; 0, 0, −1/r ; 0, −1/r, 0 ].

**Lemma (the frame under the lattice shift; proved).** 𝐉(Q⁺) = Λ_lat(Q)·𝐉(Q)·𝐀_lat(Q).

Proof. First row: v34 §4. Lower rows: at Q⁺ the variable ζ₁ becomes −ζ₁·q and μ becomes −μ. With the equation H(v) − H(vq) = v·q^{1/4}·H(v·q^{1/2}):

  H(ζ₁q) = H(ζ₁) − ζ₁q^{1/4}·H(ζ₁q^{1/2}),  μ·H(ζ₁q^{3/2}) = −μζ₁q^{3/4}·H(ζ₁) + (1 + ζ₁²q)·μ·H(ζ₁q^{1/2}).

Since ζ₁² = −zq/y, μ·ζ₁·q^{3/4} = e^{−2πic₀} = −q/y and ζ₁q^{1/4}/μ = −zq, this reads (H(ζ₁q), μH(ζ₁q^{3/2})) = (H(ζ₁), μH(ζ₁q^{1/2}))·N with N = [ 1, q/y ; −zq, 1 − zq²/y ]. The same holds with −ζ₁, −μ. The lower right block of 𝐀_lat is −r·N, and rows 2 and 3 of 𝐉(Q⁺) are built from −ζ₁q and ζ₁q in this order. ∎

**Lemma (a scalar identity; proved).** δ_y(Q)·conj δ_y(Q′) / (2·k(Q)·conj k(Q′)) = 1/(1 − q/y) = −1/r.

Proof. Each of δ_y and 1/k is a constant times a value of Φ_b times e^{πiE} with E a polynomial in a, c₀ whose coefficients are rational in x with real coefficients:

  δ_y: constant i·2^{−1/2}·e^{−iπ/4}/b, the value Φ_b(iκ/b), and E₁ = −a + c₀²/x − 2ac₀/x − x/3 − 1/(12x) − (a − c₀)²/(2x);  1/k = −2·e^{πiE_k}, E_k = 2c₀/x − 1/(2x) + (a − c₀)/x.

- *Constants.* conj(1/b′) = b for b′ = √(1/x̄). So the constants give i·(−i)·½·(1/b)·b·(−2)·(−2)/2 = 1.
- *Exponents.* The conjugate of e^{πiE} at ρ·(A, C, X) is e^{−πiE(−A, −C, −X)}. With (A, C, X) = S̃·Q and E = E₁ + E_k: E(a, c₀, x) − E(−A, −C, −X) = 2c₀ exactly (`e1_scalar.py`, sympy). So the exponentials give e^{2πic₀} = −y/q.
- *The values of Φ_b.* By the product formula, conj Φ_{b′}(iκ′/b′) = (p·w̃; p²)∞/(y/q; q)∞ (the conjugates of the nome, of y and of p·w̃ at Q′ are p², p·w̃ and y/q). With Φ_b(iκ/b) = (y;q)∞/(p·w̃; p²)∞ the product is 1/(1 − y/q).

Together: −(y/q)/(1 − y/q) = 1/(1 − q/y). ∎

**Theorem 27 (proved).** For Im x > 0 and all (a, κ):

  conj W(Q′)·W(Q)·𝐀_lat(Q) = 1,  that is  W(Q)⁻¹ = 𝐀_lat(Q)·conj W(Q′),

as an identity of meromorphic functions of (a, κ); W is represented by line integrals when κ ∉ Σ(x) and κ(Q′) ∉ Σ(1/x̄), which is the condition κ ∉ (3x+1)/2 + cone(i·b, 1, x).

Proof. The coefficients of all series in the frame are real, so conj 𝐉(P) = 𝐉(ρP). Theorem 26 (S) at Q′, conjugated: conj K(Q′)·𝐉(ρ·S·Q′)·conj W(Q′) = conj Δ_y(Q′)·𝐉(ρQ′).

- ρ·S·Q′ = ρSρ·(S̃Q) = Q⁺: for a point (A, C, X), ρSρ·(A, C, X) = (−(A + ½)/X − ½, −(C − ½)/X − ½, −1/X), and with (A, C, X) = S̃Q this is (a + x − 1, c₀ − x, x).
- ρQ′ = S̃Q, which is S·Q with c₀ lowered by 1. This does not change y, and it changes ζ₁, μ to −ζ₁, −μ: 𝐉(S̃Q) = Π·𝐉(S·Q), Π the exchange of rows 2 and 3.
- Theorem 26 (S) at Q: 𝐉(S·Q) = K(Q)⁻¹·Δ_y(Q)·𝐉(Q)·W(Q)⁻¹.

So 𝐉(Q⁺) = L·𝐉(Q)·[conj W(Q′)·W(Q)]⁻¹ with L = conj K(Q′)⁻¹·conj Δ_y(Q′)·Π·K(Q)⁻¹·Δ_y(Q). The lower blocks: [1, 1; −1, 1]·[0, 1; 1, 0]·[1, 1; −1, 1] = [0, 2; 2, 0], so L = 1 ⊕ (δ_y(Q)·conj δ_y(Q′)/(2k(Q)·conj k(Q′)))·[0, 1; 1, 0] = Λ_lat by the scalar identity. By the first lemma 𝐉(Q⁺) = Λ_lat·𝐉(Q)·𝐀_lat, and 𝐉(Q) is invertible (det 𝐉 = −2μ). Hence [conj W(Q′)·W(Q)]⁻¹ = 𝐀_lat. The steps use Theorem 26 (S) at Q and Q′, which holds for all (a, κ) by Proposition M (ii). The condition: κ(Q′) = 1 − conj(κ/x) ∉ Σ(1/x̄); conjugate and multiply by x. ∎

**Corollary (the matrix of v30; proved).** For y = −q (c₀ = 0), where W = R·𝐒(a, x) with the matrix 𝐒 of v30 and R = [1, 0, 0; 0, 0, −1; 0, pT, 0]:

  𝐒(a, x)⁻¹ = 𝐀_lat·conj W(Q′)·R,  𝐀_lat = [ 1, −1, 1 ; 0, 2, −2 ; 0, −2zq, 2(1 + zq) ],  Q′ = (−conj((a − ½)/x) − ½, ½ − 1/(2x̄), 1/x̄).

Q′ has κ = ½: the second argument at Q′ is the square root of its nome, the type of 𝒲. Both points have admissible lines for every x.

Remarks.

- **Answer to question 3 of v30 §8.** The entries of 𝐒⁻¹ are Casoratians of the state integrals divided by det 𝐒. After the rational change of basis 𝐀_lat and the elementary R they are single integrals: the entries of conj W(Q′).
- **What these integrals are (derivation).** By conj Φ_b(s) = 1/Φ_{b̄}(s̄) and Φ_b = Φ_{1/b}, the conjugate of the kernel integral at Q′ is ∫ e^{πit² + 2πv̄′t}·Φ_b(t)/(1 + e^{2πbt}/w̄′) dt over the conjugate line: the dilogarithm is in the numerator, and the kernel is in the other variable e^{2πbt}. So 𝐒 and 𝐒⁻¹ are built from the two kinds of state integral, 1/Φ_b with a kernel in e^{2πs/b} and Φ_b with a kernel in e^{2πbs}.
- **The fixed point.** For κ = 0, κ(Q′) = 1: both matrices in Theorem 27 belong to U.

---

## 4. What changes in v34

- The condition (Adm) of v34 is sufficient, not necessary; Theorem Y and Theorem 26 hold for all κ in the sense of Proposition M.
- The statements of v34 that y = −q^{1/2} and the reflected dual point of y = −q lie "on the boundary of the admissible set" refer to lines through 0 only. Both points are covered here.
- Proposition I of v34 is Theorem 27.

---

## 5. Numerical checks and data (`psi_star/v35/run_log.txt`)

| check | result |
|---|---|
| Theorem Y′, k = 0, at y = −q^{1/2} (three x, one with Re x < 0), y = −q^{5/2}, y = −q^{1/4}, y = q^{1/2}; 20 digits | ≤ 1.5·10⁻¹⁸ |
| Theorem Y′ at y = −q with k = 1, 3, −1 (the tails) | ≤ 1.3·10⁻¹⁹ |
| a point with κ ∈ Σ(x) (x = 0.5 + 0.4i, κ = −1.2 + 0.3i): k = 0 | no admissible line, as Lemma L predicts |
| the same point, k = 1, 2, 3 | 4·10⁻¹² (line at the small angle 0.15), 2·10⁻¹⁹, 3·10⁻¹⁷ |
| Theorem 26 (S) at six points (y = −q^{1/2}; y = −q three times; generic; y = q^{1/2}) | ≤ 4·10⁻¹⁹ |
| the frame under the lattice shift, all rows | ≤ 1.1·10⁻¹⁹ |
| the scalar identity | ≤ 3·10⁻²¹ |
| Theorem 27 at the same six points (entries up to 551) | ≤ 3·10⁻¹⁹ |
| y = −q^{1/2}, double precision: first row of 𝐒_y against the 20-digit quadrature | ≤ 1.4·10⁻¹⁴ |
| the same: negative Fourier modes on circles around x₀ = 0.5 and 1 | ≤ 1.0·10⁻¹⁵ |
| the exponent identity of §3 | exact (sympy) |

**Coefficients of U at special z** (exact, `u1_series.py`; powers r⁰, r¹, …). The first list is φ₀(r) (OEIS A053258), see §2:

- z = 1/r, Σ r^{n²}(−r;r²)ₙ: 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 2, 2, 1, …
- z = −1/r, Σ (−1)ⁿ r^{n²}(−r;r²)ₙ: 1, −1, −1, 0, 1, 1, 0, 1, 1, −1, −1, 0, −1, −1, −1, −1, 1, 0, −1, 1, 1, 1, 1, 1, 2, 0, 0, 1, 0, 0, −1, …
- z = 1, Σ r^{n²+n}(−r;r²)ₙ: 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 2, 2, 0, 1, 1, 1, 1, 1, 2, 1, 2, …
- z = −1, Σ (−1)ⁿ r^{n²+n}(−r;r²)ₙ: 1, 0, −1, −1, 0, 0, 1, 1, 0, 1, 1, 0, −1, −1, 0, −1, −1, −1, −1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 1, 0, …

---

## 6. Open

1. The cocycle Ω_g for a general g ∈ SL₂(ℤ) in the setting of two Jacobi variables, and its domain in x. Now that W is meromorphic for all (a, κ) and its inverse is known, what is missing is the word lemma (every S applied at a modulus in the cut plane, as in v33) and the reflected matrix conj W(ρ·), which is holomorphic for x ∉ [0, ∞). Done in v37: the cocycle of every g ∈ SL₂(ℤ) with C > 0 and its domain (Theorem 29 there); no reflected matrix is needed.
2. The comparison of the Corollary of §2 for (φ₀, φ₁) with the classical transformation laws, which would express the kernel integral at z = 1/r by Mordell integrals (as v24 did at y = −q, z = 1). Whether U at z = ±1 is a known function. Done in v36 as far as it can be done without the printed laws: Theorem 28 there writes out the law of the pair (φ₀, φ₁); the mixing matrix is the S-matrix of the Rogers–Ramanujan pair, and the two kernel integrals are Mordell integrals.
3. The natural boundary and the Taylor series at 0 (v33) for general y.
4. Unchanged: the older items of v33 §6.

---

## 7. Scripts (`psi_star/v35/`)

- `h2_ext.py [a b c]`: the checks of §5 (about 4 minutes).
- `e1_scalar.py`: the exponent identity of §3, exact (needs sympy).
- `u1_series.py [N]`: the coefficients of U at six values of z, exact.
- `lines.py`: heights, the window of admissible heights, the choice of the line, the kernel integral J_k, 𝐒_y with shifted lines, the test for the sector.
- `geny.py` (from v34), `fad.py`, `common.py`, `a1_formula.py` (from v30): unchanged. `run_log.txt`, `README.md`.
