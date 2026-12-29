# Mock theta search: addendum v55 (general z below the real axis: the kernel integral is a Rogers–Ramanujan-type sum times Mordell integrals in the Jacobi variable)

Session of 30 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Task: the open item "the other side for general z" (`addendum-v38.md` §7 item 2, `addendum-v53.md` §5 item 2): what are the kernel integral 𝒥 and the state integrals of the type y = −q below the real axis, when z is not a classical point? Scripts and output are in `psi_star/v55/`.

**Independent check** (Claude Opus, 30 Nov 2026, `psi_star/v56/check_v55_56.py`, own code: the left sides by direct quadrature of the integrand along the line of §1, with 1/Φ_b written as the product of v55 §1 (no Euler series, no partial fractions); the right sides typed in from the formulas of the addendum; μ by its own quadrature over ℝ; nothing from `psi_star/v55`, `v56`; 25 digits; a spot check). **Theorem 37**, both lines (I and J), at (x, a) = (0.3 − 0.8i, 0.37), (−0.5 − 0.6i, 0.2 + 0.1i), (0.8 − 0.5i, 1): to 4·10⁻²⁴ (I) and 2·10⁻²⁶ (J), with |I|, |J| between 0.3 and 1.5. **The identity (★)** of §0 item 6 holds exactly as power series to q¹⁵⁰⁰ (integer arithmetic). Not checked here: Corollary D and §4.

*Further check (Claude Opus, 9 Dec 2026, `psi_star/v56/check_further_v55_56.py`, the setting and series of my check_v55_56.py; quadrature, 25 digits; x = 0.3 − 0.8i and −0.5 − 0.6i):* Lemma P9, J(a/b) and I(a/b) by quadrature of the full integrand against b·Σ_j c_j𝒦(a + jx), b·Σ_j c_j𝒦″(a + jx) with 𝒦, 𝒦″ by quadrature along L\* (≤ 1.3·10⁻²⁶); Lemma P10 (i), both partial fractions at three w (≤ 5·10⁻²⁶), and (ii), 𝒦(c), 𝒦″(c) against the μ-sums at two c each (≤ 6·10⁻²⁵). A slip of my own: my first μ by quadrature had breakpoints only at |s| ≤ 2 and was wrong at the shifted arguments c − k − ½ of (ii), where the integrand peaks far out; with breakpoints to |s| = 40 it passes.

Labels: **proved** (a complete argument is written here; nobody else has checked it), **verified** (numerics, or exact power series to a stated order), **inference**, **from memory**.

---

## 0. Summary

1. **Theorem 37 (proved; the integrals taken along the line of §1).** For Im x < 0 and every a (z = e^{2πia}), with Q = 1/q, P = 1/p:

     J(a/b) = b·{ N_Q(1/z)·[ r₀·μ(a) + C(a)·μ(a − ½) + E(a) ] + r₀·𝒬₀(a) + C(a)·𝒬₁(a) },
     I(a/b) = b·{ N_Q(1/z)·[ C″(a)·μ(a − ½) + E″(a) ] + C″(a)·𝒬₁(a) }.

   Here
   - N_Q(v) = Σ Q^{j²}vʲ/(Q;Q)ⱼ is the Rogers–Ramanujan sum with a Jacobi variable (at z = 1 it is G(Q));
   - μ(c) = ∫_ℝ e^{−πixs²+2πcs}/(1 + e^{2πs}) ds is a Mordell integral with the Jacobi variable as its second argument;
   - r₀ = 1/(P;P²)∞, and C, C″, E, E″ are explicit convergent series in P and e^{2πia/x};
   - 𝒬₀, 𝒬₁ are explicit double sums in Q and z with the indefinite exponent (j² + 2jm − m²)/2.

   Verified to 10⁻²² at six points (x, a), among them a = 1, ½, 1 + x and complex a. The integrals along the line of §1 are the continuations I and J from the upper half-plane (Lemma P58 of v88), so the theorem holds for the continuations (added 2 Dec 2026).
2. **The answer to the question as posed.** For real 0 < a < 1 the Mordell integral is a period integral of a theta function whose characteristic is the Jacobi variable (Lemma P2 of v51):

     μ(a) = e^{−πi/4}·∫₀^{i∞} ϑ_{a−½}(z′)·(z′ − x)^{−1/2} dz′,  ϑ_c(z′) = Σ_{n≥0} (−1)ⁿ(n + ½)·cos(2πc(n + ½))·e^{πi(n+½)²z′}.

   So below the axis the kernel integral at general z is: a Nahm sum in Q, times series in P, times two such period integrals (at c = a − ½ and c = a − 1), plus explicit series.
3. **Why this works below the axis and not above (proved observation).** Below the axis 1/Φ_b = (−Q^{1/2}e^{2πby};Q)∞/(−Pe^{2πy/b};P²)∞: the q-side is in the numerator. On the line where e^{2πby} has modulus 1 Euler's series can be integrated term by term, and what is left has poles in one variable only; partial fractions turn it into Mordell integrals. Above the axis the q-side is in the denominator together with the kernel, and the same steps give integrals with two kernels, one in each variable.
4. **Where μ(a) enters (remark; rewritten 30 Nov 2026 after v56 §2).** In the formula of Theorem Z, continued below the axis, μ(a) occurs only in J, with the coefficient b·N_Q(1/z)/(P;P²)∞; μ(a − ½) occurs in J and in both state integrals. μ(a) is a finite sum of Gaussians for a ∈ ℤ + ℤx. This does not decide what kind of function stands on the other side (v56).
5. **The sign twist (remark).** At z = −1 (ψ₁\*) the Mordell integral is μ(½) = (e^{−πi/4}/2)·∫₀^{i∞} η(z′)³·(z′ − x)^{−1/2} dz′ = ½∫ e^{−πixs²}/cosh(πs) ds, with the coefficient N_Q(−1)/(P;P²)∞.
6. **A test at the classical point, and an identity (verified to q²⁰⁰).** At a = 1, μ(1) is elementary but μ(½) occurs in J and in both state integrals. It cancels in the formula of Theorem Z with the other sides ½A(P), −½B(P) of φ₀(−p), φ₁(−p) (v51) if and only if

     Σ_{k≥0} q^{2k²+2k}/((q²;q²)ₖ·(1 − q^{2k+1})) = ½·[ H(q²)·A(q) + G(q²)·B(q) ],

   with the Rogers–Ramanujan functions G, H and the false theta functions A, B of the Poincaré sphere. This was predicted from the theorem and then found true as an identity of power series to q²⁰⁰.

What this is not: a formula for the other side of F(z) itself. That needs the dual series 𝒲 below the axis, which belongs to the type y = q^{1/2}; the method of §1–§2 should apply to its kernel integral too (§6).

---

## 1. Setting

Im x < 0; b = √x (fourth quadrant); Q = e^{−2πix}, P = e^{πi/x}, both of modulus < 1; powers Q^α = e^{−2πixα}, P^α = e^{πiα/x}; z = e^{2πia}.

- **Φ_b below the axis.** Φ_b(y) = (−P·e^{2πy/b}; P²)∞ / (−Q^{1/2}·e^{2πby}; Q)∞. This is the continuation by unitarity used in v38 (Φ_b(y) = 1/conj Φ_{b̄}(ȳ)), written out; checked against that code (§5 line p).
- **The integrals.** J(u) = ∫ e^{−πiy²+2πuy}/(Φ_b(y)(1 + e^{2πy/b})) dy and I(u) = ∫ e^{−πiy²+2πuy}/Φ_b(y) dy, as in v12, at u = a/b.
- **The line.** Put s = y/b, w = e^{2πs}, σ = −i/(2x) (Re σ > 0), and L\* = σ·ℝ. On L\*: xs = −it/2 for s = tσ, so e^{2πxs} has modulus 1, and e^{−πixs²} = e^{πit²/(4x)} decays like a Gaussian. The poles of the integrand of J are the kernel poles s = i(n + ½) and the poles s = −i(m − ½) + (2k + 1)σ (m ≥ 1, k ≥ 0) of 1/Φ_b; none lies on L\*, the kernel poles ±i/2 are on opposite sides, and all poles of 1/Φ_b are on the lower side. So b·L\* is a line of the kind used in v35 and v38. The integrals along b·L\* are the continuations I and J from the upper half-plane: the line can be turned by a small angle into the lines of v30, v35, with a bound for 1/Φ_b in the sector from the two shift relations of the product (Lemma P58 of v88; added 2 Dec 2026). The agreement with the integrals along the line of v38 is also verified numerically (§5).
- **The Mordell integral.** μ(c) = ∫_ℝ e^{−πixs²+2πcs}/(1 + e^{2πs}) ds, entire in c. (In Zwegers' notation μ(c) = ½·h(½ − c; −x), with h(z; τ) = ∫_ℝ e^{πiτs²−2πzs}/cosh(πs) ds: this is the identity e^{−πs}/(2cosh πs) = 1/(1 + e^{2πs}); it was marked 'from memory' and is now the definition used in Lean, 24 Dec 2026.) With γ(c) = (ix)^{−1/2}·e^{−πic²/x}:
  - (M1) μ(c) + μ(c + 1) = γ(c) (the two kernels add up to 1);
  - (M2) μ(c + x) = Q^{1/2}·e^{−2πic}·μ(c) + i·Q^{3/8}·e^{−πic} (shift s → s + i; the residue at s = i/2);
  - μ(0) = μ(1) = ½·γ(0);
  - the same integral along L\* instead of ℝ has the same value (both lines pass through 0, the poles are on the imaginary axis, and the Gaussian decays in the sector between them).

---

## 2. Two lemmas

Put cⱼ = Q^{j²/2}/(Q;Q)ⱼ and

  𝒦(c) = ∫_{L\*} e^{−πixs²+2πcs}/((1 + w)·(−Pw;P²)∞) ds,  𝒦″(c) = ∫_{L\*} e^{−πixs²+2πcs}/(−Pw;P²)∞ ds.

**Lemma P9 (proved).** J(a/b) = b·Σ_{j≥0} cⱼ·𝒦(a + jx) and I(a/b) = b·Σ_{j≥0} cⱼ·𝒦″(a + jx).

Proof. With y = bs: e^{−πiy²+2πuy} = e^{−πixs²+2πas} and e^{2πby} = e^{2πxs}. Euler: (−Q^{1/2}e^{2πxs};Q)∞ = Σ cⱼ·e^{2πjxs}. On L\* the terms have modulus |cⱼ|, the rest of the integrand is bounded by a Gaussian times an exponential (no pole on L\*, and 1/((1 + w)(−Pw;P²)∞) has finite limits at both ends), so the sum can be integrated term by term. ∎

**Lemma P10 (proved).** With r₀ = 1/(P;P²)∞ and

  ρₖ = (−1)^{k+1}·P^{k²+3k+1}/((P²;P²)∞(P²;P²)ₖ(1 − P^{2k+1})),  ρ″ₖ = (−1)ᵏ·P^{k²+k}/((P²;P²)∞(P²;P²)ₖ):

- (i) 1/((1 + w)(−Pw;P²)∞) = r₀/(1 + w) + Σ_{k≥0} ρₖ/(1 + P^{2k+1}w) and 1/(−Pw;P²)∞ = Σ_{k≥0} ρ″ₖ/(1 + P^{2k+1}w);
- (ii) 𝒦(c) = r₀·μ(c) + Σ_{k≥0} ρₖ·P^{(k+½)²}·e^{−2πic(k+½)/x}·μ(c − k − ½), and 𝒦″(c) is the same sum with ρ″ₖ and without the first term.

Proof. (i) Both functions tend to 0 on the circles |w| = |P|^{−2N}, so they are the sums of their principal parts. At w = −P^{−(2k+1)} the other factors of (−Pw;P²)∞ give (P^{−2k};P²)ₖ(P²;P²)∞ = (−1)ᵏP^{−k(k+1)}(P²;P²)ₖ(P²;P²)∞, and 1/(1 + w) = −P^{2k+1}/(1 − P^{2k+1}).

(ii) P^ν = e^{−2πνσ}, so 1 + P^νw = 1 + e^{2π(s − νσ)}. On L\* this is bounded away from 0 uniformly in ν, and Σ|ρₖ| < ∞, so the sum in (i) can be integrated term by term. Substitute s = s′ + νσ; the line L\* is mapped to itself. With xσ = −i/2:

  −πix(s′ + νσ)² + 2πc(s′ + νσ) = −πixs′² + 2π(c − ν/2)s′ + πiν²/(4x) − πicν/x,

so ∫_{L\*} e^{−πixs²+2πcs}/(1 + P^νw) ds = P^{ν²/4}·e^{−πicν/x}·μ(c − ν/2). Take ν = 2k + 1. ∎

So 𝒦 is a combination of Mordell integrals at the points c, c − ½, c − 3⁄2, …, and J is a Q-series of such combinations at c = a, a + x, a + 2x, …. The rules (M1), (M2) reduce all of them to μ(a) and μ(a − ½).

---

## 3. The theorem

Notation for the reduced form.

- N_Q(v) = Σ_{j≥0} Q^{j²}·vʲ/(Q;Q)ⱼ.
- For r = ρ or ρ″: C[r](a) = Σ_{k≥0} (−1)ᵏ·rₖ·P^{(k+½)²}·e^{−2πia(k+½)/x}, E[r](a) = Σ_{k≥1} rₖ·P^{(k+½)²}·e^{−2πia(k+½)/x}·Σ_{i=1}^{k} (−1)^{k−i}·γ(a − ½ − i). Write C = C[ρ], E = E[ρ], C″ = C[ρ″], E″ = E[ρ″]. Explicitly

    C″(a) = (P^{1/4}·e^{−πia/x}/(P²;P²)∞)·Σ_k P^{2k²+2k}·e^{−2πiak/x}/(P²;P²)ₖ,
    C(a) = −(P^{5/4}·e^{−πia/x}/(P²;P²)∞)·Σ_k P^{2k²+4k}·e^{−2πiak/x}/((P²;P²)ₖ(1 − P^{2k+1})).

  C″ is a Rogers–Ramanujan-type sum in P²; C has in addition the denominators 1 − P^{2k+1}.
- 𝒬₀(a) = i·Q^{3/8}·e^{−πia}·Σ_{j>m≥0} cⱼ·z^{−m}·Q^{(2jm+j−1−m−m²)/2},  𝒬₁(a) = −Q^{3/8}·e^{−πia}·Σ_{j>m≥0} (−1)ʲ·cⱼ·(−z)^{−m}·Q^{(2jm+j−1−m−m²)/2}. With cⱼ = Q^{j²/2}/(Q;Q)ⱼ the exponent of Q is (j² + 2jm − m² + j − m − 1)/2 over (Q;Q)ⱼ: an indefinite form on the cone j > m ≥ 0.

**Theorem 37 (proved, for the integrals along b·L\*).** For Im x < 0 and all a ∈ ℂ:

  J(a/b) = b·{ N_Q(1/z)·[ r₀·μ(a) + C(a)·μ(a − ½) + E(a) ] + r₀·𝒬₀(a) + C(a)·𝒬₁(a) },

  I(a/b) = b·{ N_Q(1/z)·[ C″(a)·μ(a − ½) + E″(a) ] + C″(a)·𝒬₁(a) }.

By Lemma P58 of v88 the integrals along b·L\* are the continuations I and J from the upper half-plane, so the theorem holds for the continuations, without the restriction "for the integrals along b·L\*" (added 2 Dec 2026).

Proof. By Lemmas P9, P10, J(a/b)/b = Σⱼ cⱼ·{ r₀·μ(a + jx) + Σₖ ρₖ·P^{(k+½)²}·e^{−2πi(a+jx)(k+½)/x}·μ(a + jx − k − ½) }, and e^{−2πi(a+jx)(k+½)/x} = (−1)ʲ·e^{−2πia(k+½)/x}.

- *The shift by jx.* Iterating (M2): μ(c + jx) = Q^{j²/2}·e^{−2πijc}·μ(c) + εⱼ(c), εⱼ(c) = i·Q^{3/8}·e^{−πic}·Σ_{m=0}^{j−1} e^{−2πimc}·Q^{(2jm+j−1−m−m²)/2}. (Induction: ε_{j+1}(c) = Q^{1/2+j}e^{−2πic}·εⱼ(c) + i·Q^{3/8+j/2}·e^{−πic}.)
- *The shift by k.* Iterating (M1): μ(c − k) = (−1)ᵏ·μ(c) + Σ_{i=1}^{k} (−1)^{k−i}·γ(c − i).
- *The first term.* Σⱼ cⱼ·μ(a + jx) = N_Q(1/z)·μ(a) + Σⱼ cⱼεⱼ(a), and Σⱼ cⱼεⱼ(a) = 𝒬₀(a).
- *The other terms.* At c = a − k − ½: e^{−2πic} = −1/z and e^{−πic} = i·(−1)ᵏ·e^{−πia}. So (−1)ʲ·μ(c + jx) = Q^{j²/2}·z^{−j}·μ(a − ½ − k) + (−1)ʲεⱼ(c), with (−1)ʲεⱼ(c) = −(−1)ᵏ·Q^{3/8}e^{−πia}·(−1)ʲ·Σ_m (−z)^{−m}Q^{…}. Summing over j with cⱼ gives N_Q(1/z)·μ(a − ½ − k) + (−1)ᵏ·𝒬₁(a). Then the shift by k, and the sum over k with ρₖP^{(k+½)²}e^{−2πia(k+½)/x}: the three parts are C(a)·N_Q(1/z)·μ(a − ½), N_Q(1/z)·E(a) and C(a)·𝒬₁(a).

For I the same with ρ″ and without the first term. All series converge absolutely for every a (the factors P^{k²}, Q^{j²/2} dominate). ∎

The structure is bilinear, as for the state integrals above the axis: three functions on the Q-side, N_Q(1/z), 𝒬₀, 𝒬₁, against three on the P-side, [r₀μ(a) + Cμ(a − ½) + E], r₀, C.

---

## 4. Consequences

**4.1 Period integrals with the Jacobi variable as characteristic (proved).** For real 0 < c < 1, μ(c) = ½·∫_ℝ e^{πi(−x)s²}·cosh(2π(c − ½)s)/cosh(πs) ds, and Lemma P2 of v51 with σ = −x gives

  μ(c) = e^{−πi/4}·∫₀^{i∞} ϑ_{c−½}(z′)·(z′ − x)^{−1/2} dz′.

So for ½ < a < 1 both Mordell integrals of Theorem 37 are period integrals, of ϑ_{a−½} and ϑ_{a−1}; for other real a use (M1) first. The point −x lies above the axis: these period integrals are on their own mock side. ϑ_{±½} = 0, and ϑ₀ = ½·η³.

**4.2 Where the Mordell integrals are elementary.** By (M1), (M2) and μ(0) = ½γ(0), μ(a) is a finite sum of Gaussians for a ∈ ℤ + ℤx. For a ∈ ½ + ℤ + ℤx it reduces to μ(½) = ½·∫_ℝ e^{−πixs²}/cosh(πs) ds.

**4.3 The formula of Theorem Z below the axis (remark; rewritten 30 Nov 2026 after v56 §2).** For Im x > 0, F(z) = i·P·e^{−πia}·[J(a/b) − I((a−1)/b)·𝒲(T) + p·T·I(a/b)·𝒲(p²T)] (v18). Below the axis J and I are given by Theorem 37. The Mordell integrals in the bracket are μ(a), from J only, with the coefficient b·N_Q(1/z)/(P;P²)∞, and μ(a − ½), from all three terms (μ(a − 3⁄2) = γ(a − 3⁄2) − μ(a − ½)). At z ∈ q^ℤ, μ(a) is a sum of Gaussians. No conclusion about the kind of function on the other side is drawn from this: see v56 §2.

**4.4 The classical point as a test (verified).** At a = 1 the bracket is J(1/b) − I(0)·φ₀(−p) − I(1/b)·φ₁(−p)/p (v24), and below the axis φ₀(−p), φ₁(−p) are replaced by ½A(P), −½B(P) (v51). The coefficient of μ(½) in the bracket is b·G(Q) times

  C(1) + ½·C″(0)·A(P) + ½·P·C″(1)·B(P),

and C″(0) = P^{1/4}H(P²)/(P²;P²)∞, C″(1) = P^{−3/4}G(P²)/(P²;P²)∞, C(1) = −(P^{1/4}/(P²;P²)∞)·Σ P^{2k²+2k}/((P²;P²)ₖ(1 − P^{2k+1})). So μ(½) cancels exactly when

  (★)  Σ_{k≥0} q^{2k²+2k}/((q²;q²)ₖ(1 − q^{2k+1})) = ½·[ H(q²)·A(q) + G(q²)·B(q) ].

(★) holds as an identity of power series to q²⁰⁰, and numerically at P (§5 line c). *(Note of 29 Dec 2026: (★) is proved, Theorem 342 of `docs/addendum-v292.md`; the proof eliminates μ(½) between a = 1 and a = 1 + x and ends with the valence formula for Γ₀(2).)* When this was written I had no proof of it; the left side is 1 + q + q² + q³ + 2q⁴ + q⁵ + 2q⁶ + ….

Also at a = 1: I(0) and I(1/b) below the axis are the pure powers of Proposition M (v24), as v38 assumed (§5 line c). With Theorem 37 each of these is a formula for the classical Mordell integral μ(½) in terms of G(Q), a Rogers–Ramanujan sum in P² and 𝒬₁.

**4.5 Above and below.** Above the axis 1/Φ_b = (−p·w;p²)∞/(−q^{1/2}e^{2πby};q)∞. Expanding the numerator and taking partial fractions of the denominator gives integrals of e^{−πiy²+2πuy}·wᵏ/((1 + w)(1 + q^{m+½}e^{2πby})), with one kernel in each variable; these are not Mordell integrals. Above the axis they carry the hyperbolic volume (Theorem 13). So for general z the two sides of the real axis are of different kinds: integrals with two kernels and volume growth above, Mordell integrals in the Jacobi variable below.

---

## 5. Numerics (`psi_star/v55/run_log.txt`, 22 digits)

| line | check | result |
|---|---|---|
| p | the product formula of Φ_b below the axis against the continuation of v38, three y | ≤ 2·10⁻²³ |
| f | the two partial fraction expansions at w = 0.7 − 1.3i | ≤ 2·10⁻²³ |
| m | (M1), (M2) at c = 0.37 + 0.2i | ≤ 6·10⁻²³ |
| e | Lemma P10 (𝒦 by quadrature on L\* against the Mordell form) and Lemma P9 (J along the line of v38 against b·Σcⱼ𝒦(a + jx)), (x, a) = (0.3 − 0.6i, 0.37), (−0.2 − 0.5i, 0.8 + 0.15i) | ≤ 10⁻²⁴ |
| j | Theorem 37: J and I by quadrature along the line of v38 against the formulas, at (0.3 − 0.6i, 0.37), (−0.2 − 0.5i, 0.8 + 0.15i), (0.7 − 0.4i, −0.3 + 0.1i), (0.3 − 0.6i, 1), (0.3 − 0.6i, ½), (−0.2 − 0.5i, 0.8 − 0.5i = 1 + x) | ≤ 10⁻²¹ |
| c | I(0), I(1/b) against the pure powers of Proposition M; the coefficient of μ(½) at a = 1; (★) as power series | ≤ 4·10⁻²²; 4·10⁻²⁴; exact to q²⁰⁰ |

---

## 6. Open

1. **The other side of F(z) for general z.** It needs the dual series 𝒲(T; p) = 𝔉(−T, p; p²) below the axis, which is of the type y = q^{1/2} at the modulus of p. The steps of §1–§2 use only that the kernel is a function of w, so they apply to the kernel integrals of the types y = ∓q^{1/2} too (Theorem Y′ of v35); then the fixed-point law of the frame (Theorems 26, 29) can be continued with explicit entries. Not done.
2. **A proof of (★)** *(done: v292, Theorem 342, 29 Dec 2026; a companion on the side of Q is Corollary 161 there)*, and the second identity hidden at a = 1: the elementary parts must add up to −½Q·B(Q²) (Theorem 34).
3. **The series.** Is C(a) an Appell–Lerch sum in P²? Are 𝒬₀, 𝒬₁ Hecke-type series of a known kind? With Zwegers' relation between h and the Appell–Lerch sums, J below the axis should be a combination of Appell–Lerch sums in Q and in P²; not written out.
4. **The sign twist** (v39–v41): at z = −1 the kernel integral contains N_Q(−1)·μ(½)/(P;P²)∞. How the explicit entries fit the "half rigid, half free" law of v39 was not examined.
5. **Rigour.** The equality of the integrals along b·L\* and along the line of v38 is numerical here. Done in v88 (Lemma P58 there): the integrals along b·L\* are the continuations I and J from the upper half-plane; the line can be turned by a small angle into the lines of v30, v35, with a bound for 1/Φ_b in the sector from the two shift relations of the product. v88 §5 line 5 also tests the formulas against quadrature along a turned line, to 10⁻²⁵.

---

## 7. Scripts (`psi_star/v55/`)

- `k1_below.py [p f m e j c]`: all checks of §5; the class `Below(x)` implements both sides of Theorem 37. 8 minutes.
- `run_log.txt`: the complete output. `README.md`: requirements and numerical notes.
