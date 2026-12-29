# Mock theta search: addendum v292 (the identity (★) of v55 is proved: Σ q^{2k²+2k}/((q²;q²)ₖ(1 − q^{2k+1})) = ½[H(q²)A(q) + G(q²)B(q)]; the Mordell integral and the double sums are eliminated between the two classical points, and what is left is a modular form of weight ½ on Γ₀(2) that vanishes too often at a cusp)

Session of 29 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v291.md`. Task (Mario, 'Ok try to prove the identity'): the identity (★) of `docs/addendum-v55.md` §4.4, which is (13.1) of the third z-family paper (`papers/zfamily-3-other-side/`, hexagon:2612.11533, Remark 13.4 (b): 'We have no proof of it'). It was known to q¹⁵⁰⁰.

**What came out.** A proof, and with it two identities of the Hecke type on the side of the other nome. The proof uses no q-series manipulation. It uses the formula of the kernel integral below the axis (Theorem 37 of v55) at the two classical points a = 1 and a = 1 + x. Between these two points the Mordell integral μ(½), the Gaussian double sums E and the elementary term cancel **exactly** (Lemma P417), and one relation between products (series in Q)·(series in P) remains. In it, one side is a power series in Q and the other is x^{−1/2}·P^{3/8}·(a power series in P). A function with both properties is a modular form of weight ½ on Γ₀(2); its 16th power has weight 8 and would vanish to the order 6 at the cusp 0, where a form of weight 8 can vanish to the order 2 at most. So it is zero. Its P-form is (★); its Q-form is Corollary 161.

**Status of the pieces.** Lemma P417: proved, given Theorem 37 of v55. Lemma P418: proved, given Lemma P417 and Proposition M of v24 (the four state integrals; Part I, Theorem 2.6 (i)). Theorem 342 and Corollary 161: proved, given Lemmas P417, P418 and Lemma P6 of v53 with its consequence (Part III, Lemma 8.2 (ii), (iii)). Classical inputs, quoted: the transformation of the Rogers–Ramanujan pair and of η under τ ↦ −1/τ, and the valence formula for Γ₀(2). Checked by a second model (note below). Everything was tested numerically and as power series (`psi_star/v292/star_identity.py`, 31 checks, §5).

**Independent check** (Claude Opus 5.5, 29 Dec 2026; own script `psi_star/v292/check_v292_v294_opus.py`, log `psi_star/v292/run_log_check_opus.txt`; one script for v292–v294, 23 checks, all pass; the authors' scripts were not used). *Read:* §§2–4 line by line. In §2 I recomputed from v55 §3 the shift rules C(a + x) = −C(a), C″(a + x) = −C″(a) and E(a + x) = (Q^{1/2}/z)E(a) (γ(c + x) = γ(c)e^{−2πic}Q^{1/2} with e^{−2πi(a−½−i)} = −1/z, times the −1 of the outer sum), together with the four values of 𝒬₀, 𝒬₁ at a = 1, 1 + x. I also redid the cancellation of X and the brackets 𝒜, ℬ: all correct. In §4, the modular step holds. F = f¹⁶ is invariant in weight 8 under T and under ST²S⁻¹ = [[1, 0], [−2, 1]]: the multiplier e^{3πi/4} of g has 16th power 1, and e^{−4πi}(−τ)^{−8} = τ^{−8}. F is holomorphic at ∞ and vanishes to order ≥ 6 at 0 in q₂ = e^{πiτ}. The valence total for weight 8 on Γ₀(2) is 3·8/12 = 2 < 6. *Tested:* Theorem 342, exactly to q³⁰⁰. Lemma P418 and Corollary 161, exactly to Q¹³⁰ with my own cone sums. The rule (M2) by quadrature at three c. The S-transformation of the Rogers–Ramanujan pair. Lemma P417 (b) from Proposition M with ℬ = Q^{3/8}(Q;Q)_∞, which tests the constants of §3. In §4: K_a + K_b computed from Lemma P6 against r₀𝒜 + C(1)ℬ computed from the series; also K_a = r₀𝒜, K_b = C(1)ℬ and the two closed forms with P^{3/8} (det 𝒮 = −1), each separately. This was done at two points x, with errors ≤ 10⁻⁴⁰; the quantities themselves are of size 0.1–0.2, so these are not comparisons 0 = 0. The η identities of §§3, 4 were tested too. **No error found.** *Remark:* now that v294 proves Theorem 342 by q-series, the second form of Ψ in §4 is 0. So Corollary 161 follows from Lemma P417 (a), Lemma P6 and Lemma P418 (or Theorem 343 of v293) without the valence step.

**Labels:** **proved** (complete argument written here, given the named inputs), **verified** (checked by the script).

## 0. Notation

As in v55 and in Part III, Sections 11, 12. Im x < 0, b = √x, Q = e^{−2πix}, P = e^{πi/x} (both of modulus < 1; in Part III the second nome is written 𝖯), with the powers Q^α = e^{−2πixα}, P^α = e^{πiα/x}. The type is y = −q (c₀ = 0). The integrals are I(a/b) and J(a/b); μ(c) = ∫_ℝ e^{−πixs²+2πcs}/(1 + e^{2πs}) ds and γ(c) = (ix)^{−1/2}e^{−πic²/x}.

- **Functions of one nome.** G(Q) = Σ Q^{k²}/(Q;Q)ₖ, H(Q) = Σ Q^{k²+k}/(Q;Q)ₖ (Rogers–Ramanujan); A(q) = Σ χ_A(n)q^{(n²−1)/120}, B(q) = Σ χ_B(n)q^{(n²−49)/120} (the false theta functions of Part III, Section 2.2).
- **The series of Theorem 37 at a = 1** (ζ = e^{−2πia/x} = P^{−2}, e^{−πia/x} = P^{−1}):
  - r₀ = 1/(P;P²)_∞;
  - C(1) = −P^{1/4}·L(P)/(P²;P²)_∞, where **L(q) = Σ_{k≥0} q^{2k²+2k}/((q²;q²)ₖ(1 − q^{2k+1}))** is the left side of (★);
  - C″(1) = P^{−3/4}·G(P²)/(P²;P²)_∞.
- **Four double sums in Q** over the cone j > m ≥ 0, with e(j, m) = (j² + 2jm − m² + j − m − 1)/2 (always a half-integer):

      S₀ = Σ (−1)^{j+m} Q^{e(j,m)}/(Q;Q)ⱼ,  S₁ = Σ (−1)^{j+m} Q^{e(j,m)+m}/(Q;Q)ⱼ,
      T₀ = Σ Q^{e(j,m)}/(Q;Q)ⱼ,            T₁ = Σ Q^{e(j,m)+m}/(Q;Q)ⱼ.

  In the notation of Theorem 37: 𝒬₁(1) = Q^{3/8}S₀, 𝒬₁(1 + x) = Q^{7/8}S₁, 𝒬₀(1) = −iQ^{3/8}T₀, 𝒬₀(1 + x) = −iQ^{7/8}T₁ (at a = 1: z = 1, e^{−πia} = −1; at a = 1 + x: z = 1/Q, e^{−πia} = −Q^{1/2}).
- **Two combinations.**

      ℬ(Q) = Q^{3/8}·[Q^{1/2}H·S₀ + G·H + Q^{1/2}G·S₁],   𝒜(Q) = i·Q^{3/8}·[−Q^{1/2}H·T₀ + G·H + Q^{1/2}G·T₁]

  (G, H at Q). Both brackets are power series in Q with integer exponents ≥ 0.

## 1. The statements

**Theorem 342 (the identity (★) of v55; proved, given Lemmas P417, P418 and Lemma P6 of v53).** For |q| < 1,

    Σ_{k≥0} q^{2k²+2k}/((q²;q²)ₖ(1 − q^{2k+1})) = ½·[H(q²)·A(q) + G(q²)·B(q)].

**Corollary 161 (the companion on the side of Q; proved, given the same).** For |Q| < 1,

    −Q^{1/2}H(Q)·T₀ + G(Q)·H(Q) + Q^{1/2}G(Q)·T₁ = (−Q;Q)_∞·[G(Q)·A(Q²) − Q·H(Q)·B(Q²)].

**Lemma P417 (the elimination between the two classical points; proved, given Theorem 37 of v55).** For Im x < 0:

- (a) Q^{1/2}H(Q)·J(1/b) − G(Q)·J(b + 1/b) = b·[r₀·𝒜(Q) + C(1)·ℬ(Q)];
- (b) Q^{1/2}H(Q)·I(1/b) − G(Q)·I(b + 1/b) = b·C″(1)·ℬ(Q).

No Mordell integral and none of the sums E, E″ of Theorem 37 occur.

**Lemma P418 (the first Hecke-type identity; proved, given Lemma P417 (b) and Proposition M of v24).** ℬ(Q) = Q^{3/8}·(Q;Q)_∞. That is,

    Q^{1/2}H(Q)·S₀ + G(Q)·H(Q) + Q^{1/2}G(Q)·S₁ = (Q;Q)_∞.

## 2. Proof of Lemma P417

Theorem 37 at a: J(a/b)/b = N_Q(1/z)·[r₀μ(a) + C(a)μ(a − ½) + E(a)] + r₀𝒬₀(a) + C(a)𝒬₁(a), and I(a/b)/b = N_Q(1/z)·[C″(a)μ(a − ½) + E″(a)] + C″(a)𝒬₁(a).

**The shift a ↦ a + x.** z becomes z/Q. In C, C″ and in the outer sums of E, E″ the variable a enters through e^{−πia/x} and e^{−2πiak/x} only, so

    C(a + x) = −C(a),  C″(a + x) = −C″(a).

Further γ(c + x) = γ(c)·e^{−2πic}·Q^{1/2}, and at c = a − ½ − i this factor is −Q^{1/2}/z. With the factor e^{−2πi(k+½)} = −1 of the outer sum,

    E(a + x) = (Q^{1/2}/z)·E(a),  E″(a + x) = (Q^{1/2}/z)·E″(a).

For μ, the rule (M2) (Part III, Lemma 11.2 (ii)) gives μ(1 + x) = Q^{1/2}μ(1) − iQ^{3/8} and μ(½ + x) = −Q^{1/2}μ(½) + Q^{3/8}.

**(a).** At a = 1 (z = 1, N_Q = G): J(1/b)/b = G·X + r₀𝒬₀(1) + C(1)𝒬₁(1), with X = r₀μ(1) + C(1)μ(½) + E(1). At a = 1 + x (z = 1/Q, N_Q(Q) = H):

    J(b + 1/b)/b = H·[r₀(Q^{1/2}μ(1) − iQ^{3/8}) − C(1)(−Q^{1/2}μ(½) + Q^{3/8}) + Q^{1/2}E(1)] + r₀𝒬₀(1 + x) − C(1)𝒬₁(1 + x)
                 = Q^{1/2}H·X − (i·r₀ + C(1))·H·Q^{3/8} + r₀𝒬₀(1 + x) − C(1)𝒬₁(1 + x).

So X drops out of Q^{1/2}H·J(1/b) − G·J(b + 1/b), and

    [Q^{1/2}H·J(1/b) − G·J(b + 1/b)]/b = r₀·[Q^{1/2}H𝒬₀(1) + iGHQ^{3/8} − G𝒬₀(1 + x)] + C(1)·[Q^{1/2}H𝒬₁(1) + GHQ^{3/8} + G𝒬₁(1 + x)] = r₀𝒜 + C(1)ℬ.

**(b).** The same with X″ = C″(1)μ(½) + E″(1): I(1/b)/b = G·X″ + C″(1)𝒬₁(1) and I(b + 1/b)/b = Q^{1/2}H·X″ − C″(1)HQ^{3/8} − C″(1)𝒬₁(1 + x). ∎

*Remark.* The mechanism: the two classical points differ by the period x, under which the part of the formula that carries the Mordell integral is multiplied by Q^{1/2} up to elementary terms, while its coefficient changes from G to H. So the 2×2 determinant with the row (Q^{1/2}H, −G) removes it. This is the Casoratian of the first row of the frame at the classical points, read below the axis.

## 3. Proof of Lemma P418

By Proposition M of v24 (Part I, Theorem 2.6 (i)), continued to the cut plane (the powers are those of x): I(1/b) = e^{−πi/4}(2/√5)s₁·Q^{1/60}P^{−19/30} and I(b + 1/b) = −e^{−πi/4}(2/√5)s₂·Q^{19/60}P^{−19/30}, with s₁ = sin(π/5), s₂ = sin(2π/5). So

    Q^{1/2}H·I(1/b) − G·I(b + 1/b) = e^{−πi/4}·P^{−19/30}·Q^{1/3}·(2/√5)·[s₂·η_G(Q) + s₁·η_H(Q)],

with η_G(Q) = Q^{−1/60}G(Q), η_H(Q) = Q^{11/60}H(Q). The transformation of the Rogers–Ramanujan pair under τ ↦ −1/τ, for the nomes Q = e^{2πi(−x)} and P² = e^{2πi/x}, is (η_G, η_H)(Q) = 𝒮·(η_G, η_H)(P²) with 𝒮 = (2/√5)·[[s₂, s₁], [s₁, −s₂]], and 𝒮² = 1; so the bracket with its factor is the first component of 𝒮·(η_G, η_H)(Q), which is η_G(P²) = P^{−1/30}G(P²). With Lemma P417 (b) and C″(1) = P^{−3/4}G(P²)/(P²;P²)_∞:

    ℬ(Q) = e^{−πi/4}·b^{−1}·Q^{1/3}·P^{−19/30−1/30+3/4}·(P²;P²)_∞ = (ix)^{−1/2}·Q^{1/3}·P^{1/12}(P²;P²)_∞.

By η(−1/τ) = (−iτ)^{1/2}η(τ) at τ = 1/x: Q^{1/24}(Q;Q)_∞ = η(−x) = (ix)^{−1/2}η(1/x) = (ix)^{−1/2}P^{1/12}(P²;P²)_∞. Hence ℬ(Q) = Q^{1/3+1/24}(Q;Q)_∞ = Q^{3/8}(Q;Q)_∞. ∎

## 4. Proof of Theorem 342 and Corollary 161

**The left side of Lemma P417 (a) is known.** J(1/b) = M₁/(2i·q^{11/60}P_I) and J(b + 1/b) = M₀/(2i·q^{29/60}P_I), where P_I·b = Q^{1/6}P^{1/24}/√2 is the factor of Part I, (2.3) (written P_I here to keep P for the nome), and by Lemma P6 of v53 with its consequence (Part III, Lemma 8.2 (iii)), for Im x < 0,

    (M₁, M₀) = (Θ_B(4x), Θ_A(4x)) + c₀(x)·𝒮·(Θ_A(−1/x), −Θ_B(−1/x)),

with Θ_A(4x) = Q^{1/60}A(Q²), Θ_B(4x) = Q^{49/60}B(Q²), Θ_A(−1/x) = P^{1/120}A(P), Θ_B(−1/x) = P^{49/120}B(P), c₀(x) = e^{πi/4}(2x)^{−1/2}. So the left side of (a), divided by b, is K_a + K_b with

    K_a = (√2/(2i))·P^{−1/24}Q^{−1/6}·[Q^{41/60}H(Q)·Θ_B(4x) − Q^{29/60}G(Q)·Θ_A(4x)],
    K_b = (√2/(2i))·P^{−1/24}Q^{−1/6}·c₀(x)·[Q^{41/60}H(Q)·(𝒮Θ^{AB})₁ − Q^{29/60}G(Q)·(𝒮Θ^{AB})₂],  Θ^{AB} = (Θ_A, −Θ_B)(−1/x).

**The function Ψ.** By Lemma P417 (a), r₀𝒜 + C(1)ℬ = K_a + K_b. Put

    Ψ(x) = Q^{−1/3}P^{1/24}·[r₀·𝒜(Q) − K_a] = Q^{−1/3}P^{1/24}·[K_b − C(1)·ℬ(Q)].

*The first form is a power series in Q.* By η(−1/τ) = (−iτ)^{1/2}η(τ) for η(τ/2)/η(τ) at τ = 1/x: (P;P²)_∞ = √2·P^{1/24}Q^{1/24}(−Q;Q)_∞, so r₀ = P^{−1/24}Q^{−1/24}/(√2(−Q;Q)_∞). With the definitions of 𝒜 and K_a,

    Ψ = (i/√2)·𝔡(Q),  𝔡(Q) = [−Q^{1/2}H·T₀ + G·H + Q^{1/2}G·T₁]/(−Q;Q)_∞ − G(Q)·A(Q²) + Q·H(Q)·B(Q²),

a power series in Q with integer exponents ≥ 0, convergent for |Q| < 1.

*The second form is x^{−1/2}P^{3/8} times a power series in P.* In K_b the two products are η_H(Q)·(𝒮Θ^{AB})₁ − η_G(Q)·(𝒮Θ^{AB})₂ (times Q^{1/2}). With u = (η_G, η_H)(Q) = 𝒮u′, u′ = (η_G, η_H)(P²), this is −det[𝒮u′, 𝒮Θ^{AB}] = det[u′, Θ^{AB}] (det 𝒮 = −1), that is

    −η_G(P²)·Θ_B(−1/x) − η_H(P²)·Θ_A(−1/x) = −P^{3/8}·[G(P²)·B(P) + H(P²)·A(P)]

(the exponents are −1/30 + 49/120 = 11/30 + 1/120 = 3/8). So Q^{−1/3}P^{1/24}·K_b = −½·e^{−πi/4}x^{−1/2}·P^{3/8}·[G(P²)B(P) + H(P²)A(P)]. By Lemma P418 and the η-identity of §3, ℬ(Q) = Q^{1/3}(ix)^{−1/2}P^{1/12}(P²;P²)_∞, and C(1) = −P^{1/4}L(P)/(P²;P²)_∞; so Q^{−1/3}P^{1/24}·C(1)ℬ = −e^{−πi/4}x^{−1/2}·P^{3/8}·L(P) (1/4 + 1/12 + 1/24 = 3/8). Together

    Ψ = e^{−πi/4}·x^{−1/2}·P^{3/8}·𝔎(P),  𝔎(q) = L(q) − ½·[H(q²)A(q) + G(q²)B(q)],

and 𝔎 is a power series with integer exponents ≥ 0. Theorem 342 is 𝔎 = 0, and Corollary 161 is 𝔡 = 0.

**Ψ = 0.** Let τ = −x ∈ ℍ and f(τ) = Ψ(x). By the first form, f is holomorphic on ℍ, f(τ + 1) = f(τ), and f is a power series in e^{2πiτ}. By the second form, with σ = −1/τ = 1/x and g(σ) = e^{3πiσ/8}·𝔎(e^{πiσ}),

    f(τ) = e^{−πi/4}·(−τ)^{−1/2}·g(−1/τ),  g(σ + 2) = e^{3πi/4}·g(σ).

Let F = f¹⁶ and h = g¹⁶. Then F(τ) = τ^{−8}h(−1/τ), h(σ + 2) = h(σ), and h(σ) = e^{6πiσ}·𝔎(e^{πiσ})¹⁶. So F is invariant in weight 8 under T: τ ↦ τ + 1, and F|₈S = h is invariant under T²; hence F is invariant under T and S T² S⁻¹ = [[1, 0], [−2, 1]], which generate Γ₀(2) up to ±1. F is holomorphic on ℍ, holomorphic at the cusp ∞ (a power series in e^{2πiτ}), and at the cusp 0, in the local variable q₂ = e^{πiτ} of this cusp of width 2, F|₈S = q₂⁶·𝔎(q₂)¹⁶ vanishes to the order ≥ 6. So F ∈ M₈(Γ₀(2)).

The valence formula for Γ₀(2) (index 3): a form F ≠ 0 of weight k satisfies ord_∞F + ord₀F + ½·ord_{(1+i)/2}F + Σ ord_PF = k/4, all terms ≥ 0. For k = 8 the right side is 2 < 6. So F = 0, f = 0, and both forms of Ψ vanish identically. ∎

*(Reference, from the answer to S15, read there on the page images: the valence formula in this form is Frye–Garvan, Theorem 2.4 (after Rankin): the total order is μk/12 with μ the index, here 3·8/12 = 2. The same step can be said with dim M₈(Γ₀(2)) = 3, Stein, *Modular forms, a computational approach*, Proposition 6.1.)*

*Remarks.*

1. **What made it work.** The exponent 3/8 of P at the cusp 0. Without the 16th power: a form of weight ½ on Γ₀(2) has ¹⁄₈ zeros in all, and Ψ has at least ³⁄₈ at one cusp. No coefficient has to be computed. The check that both sides of (★) begin with 1 + q + q² + q³ + 2q⁴ is not needed for the proof.
2. **Why the direct routes fail.** Written as Σ_m q^m·N_{q²}(q^{2m+2}), the left side of (★) is a sum of shifted Rogers–Ramanujan sums, each a combination of G(q²), H(q²) with Schur polynomials in 1/q² as coefficients; the two coefficient series then diverge for |q| < 1 and converge for |q| > 1, where the coefficient of H(q²) is φ₀(−1/q) and that of G(q²) is −φ₁(−1/q) (computed in this session by iterating the recurrence of the shifted sums backwards; not written up, and not used). So (★) is the statement 'φ₀(−r) ↦ ½A, φ₁(−r) ↦ −½B' of Part III, Corollary 6.2, for this sum; this is how it was found in v55. The proof above does not use Corollary 6.2: the functions A, B enter through Lemma P6 (the kernel integrals M below the axis).
3. **The coefficient of μ(½).** Theorem 342 is the statement of v55 §4.4 that the Mordell integral μ(½) cancels in the continued formula at a = 1 when φ₀(−p), φ₁(−p) are replaced by ½A(P), −½B(P). So Remark 13.4 (b) of Part III can now read: the coefficient vanishes.
4. **The second identity asked for in v55 §6 item 2** ('the elementary parts must add up to −½Q·B(Q²)') is of the type of Corollary 161: a relation between the double sums over the cone, G, H and the false theta functions at Q². I have not derived that exact form from Corollary 161.
5. **Lemma P418 and Corollary 161 as identities of Hecke type.** With e(j, m) an indefinite quadratic form on a cone, the sums S, T are of the kind that Part III, Section 12.1 calls the side of Q. I do not know these two identities from the literature; search request S15 asks. *(Answer of 29 Dec 2026: not found. Two corrections to my wording. 'Hecke type' is loose: Hecke-type double sums in the sense of Hickerson–Mortenson are pure theta sums, and S, T have the factor 1/(Q;Q)ⱼ. And the form (j² + 2jm − m²)/2 = ((j + m)² − 2m²)/2 has discriminant 8, the field ℚ(√2); it is not the form of Andrews' Hecke series for the fifth-order functions, which are over ℚ(√10) and ℚ(√15).)*

## 5. Checks

`psi_star/v292/star_identity.py` (Python 3, mpmath; self-contained; 13 s), log `run_log.txt`: 31 checks, all pass.

| | what | result |
|---|---|---|
| A1 | Theorem 342 as power series, integer arithmetic | exact to q³⁰⁰ |
| A2 | Lemma P418 as power series | exact to Q¹⁵⁰ |
| A3 | Corollary 161 as power series (left side 1 + Q + 3Q² + 4Q³ + …) | exact to Q¹⁵⁰ |
| B1 | Lemma P417 (a), (b) with J, I by quadrature along L\* (product of v55 §1), at x = 0.3 − 0.8i and −0.2 − 0.6i; Proposition M below the axis; ℬ numerically | ≤ 3·10⁻²⁵ |
| B2 | M from the kernel integrals against Lemma P6; the four pieces of Ψ with their constants (K_a, r₀𝒜 in Q; K_b, C(1)ℬ in P); Ψ = 0 | ≤ 4·10⁻²⁶ |
| B3 | the three classical transformations as used | ≤ 7·10⁻²⁶ |

The four pieces of Ψ were tested one by one, so that an error in a constant of §4 would show even though the sum is 0.

## 6. Open

1. *[Done 29 Dec 2026, Claude Opus 5.5: independent check note at the top; no error.]* A second model has not read this. The places to look at first: the shift rules of §2 (the factor Q^{1/2}/z of E), the sign det 𝒮 = −1 and the exponents ⅜ in §4, and the claim that f¹⁶ is a holomorphic form on the whole of Γ₀(2).
2. Formalisation: Lemma P417 is algebra on Theorem 37 (`N27.n27_theorem37`); Lemma P418 needs Proposition M below the axis and the two classical transformations; Theorem 342 needs the valence formula for Γ₀(2) (or dim M₈(Γ₀(2)) = 3 with a basis), which may not be in Mathlib.
3. The same elimination at the fixed point y = −q^{1/2} (Theorem 38 at z₁ = 1, q) should give the analogous identity for the kernel sums C_{w̃} with w̃ = −1, with the twisted false theta functions A(−R), B(−R). Not done. *(Done the same evening: `docs/addendum-v293.md`. The kernel sum at w̃ = −1 is L(−P), so the identity in P is Theorem 342 again at −q; the side of Q gives a double-sum formula for L (Theorem 344), and the elimination holds at every a (Corollary 162), with ℬ = (Q;Q)_∞ for every Jacobi variable by an elementary argument (Theorem 343), so that Lemma P418 no longer needs Proposition M.)*
4. Whether Theorem 342, Lemma P418 and Corollary 161 are known: search request S15 (`docs/search-requests.md`, filed 29 Dec 2026, an hour after the addendum; Mario asked). Until it is answered the addendum does not call them new. **Answered 29 Dec 2026** (`psi_star/literature/s15-readings-2026-12-29.md`): none of the three was found in print, and the coefficient sequences are not in the OEIS. That is 'not found in the places searched', with the gaps named there (some papers known by title only). To cite: for Lemma P418, Shibukawa–Tsuchimi, arXiv:2603.03693, Corollary 1 (1.51), an identity G·M₁ + H·M₀ = 1 of the same shape with other second factors; for the pole 1/(1 − q^{2k+1}), Lovejoy–Osburn, arXiv:1502.00387, Theorem 1.3, a change of Bailey pairs that produces exactly this pole and double sums. Whether Theorem 342 or Lemma P418 follows from Lovejoy–Osburn was not tested; literature request L27 asks for the statement so that it can be. **Tested the same evening, for Theorem 342: `docs/addendum-v294.md` gives a second, elementary proof** (a Bailey pair with this pole, proved there directly, then a change of lattice and a finite check); it uses nothing of this addendum.
5. Part III is submitted (hexagon:2612.11533) and frozen; Remark 13.4 (b) there says 'We have no proof'. A second version could quote Theorem 342. Mario's decision.
