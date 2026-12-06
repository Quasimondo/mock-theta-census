# Mock theta search: addendum v121 (the second step, on one ray: on arg x = arctan ½ the sums G(±1) and G′(±1) are 𝔄_±·exp(−i·Cl₂(π/3)/t)·(1 + o(1)); a Phragmén–Lindelöf lemma shows that one ray is enough, so S_± and G′(±1) do not have modular growth at p = −1, which is the conclusion of Corollary 11 of v115, now with a proof that rests on two inequalities, verified on grids here and certified in v122; a note by another model on this step, checked; near the tangent no bound by absolute values exists)

Session of 4 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Mario Klingemann passed on a note by another model (ChatGPT) on step (R2) of v116 for S_±: the exact ratio of the coefficients, a bound for it, and a plan in three regions with a uniform bound for the bulk as the first goal. The statements of the note are correct (§1). Its plan is carried out here on one ray, where the bulk can be bounded by absolute values; near the tangent it cannot (§6). A lemma of Phragmén–Lindelöf type (§2) shows that the tangent is not needed.

**Independent check** (Claude Opus, 6 Dec 2026, `psi_star/v121/check_v121_127.py`, one script for v121 to v127, own code from the texts; nothing from the scripts of v121–v127 or of ChatGPT; 70 seconds). **Theorem 124** numerically, from the double sum G(ε) = Σ_{r,s} ε^r c_r w_s p^{−rs} at p = −p₀ on the ray arg x = arctan ½, against 𝔄_ε·exp(−i·Cl₂/t): relative errors 0.0894, 0.0442, 0.0217, 0.0107 (ε = 1) and 0.1388, 0.0678, 0.0330, 0.0163 (ε = −1) at |t| = 0.2, 0.1, 0.05, 0.025, the same as §7 to the digits printed, and halving with |t|; G′(±1) at |t| = 0.1, 0.05 likewise (0.0600, 0.0217; 0.1173, 0.0331). 𝔄_± and their moduli. Lemma P102 (i): g₁(∞), g₂(∞) by quadrature against (π²/6)·sin ε, −(π²/12)·sin ε, and the closed forms with the dilogarithm; (iii): max h = π²/10 to 25 digits, at e^{−b/2} = (√5 − 1)/2; (iv): the identity Ẽ(Y)Ẽ(Q̃^{1/2}Y) − Õ(Y)Õ(Q̃^{1/2}Y) = 1 at three random nomes and arguments to 10⁻³⁰. Every constant of the proofs of Theorem 124 and Corollary 14 recomputed with the direction in which it is used (0.90779 > 0.9077, 0.683697 < 0.684, 0.73564 < 0.7357, 0.80920 < 0.8093, 0.36782 < 0.3679, 2.94255 > 2.942, λ₀, the tail exponents of Step 5 as corrected in v126, v127). (I), (I′) on grids: max Λ = 0.8114 near (0.400, 1.12), max J₁ = 0.2585, max J₂ = 1.4953, as stated (the certificate is Lemma P103 of v122, re-certified in ball arithmetic in stress round 13b). Lemma P101 (Phragmén–Lindelöf in the sector of ζ = 1/t) and the proofs of Theorem 124 (as corrected in v126, v127) and Corollary 14 were read; Lemma P102 (ii) rests on the contours of Theorems 122, 123, which were tested in stress round 14a and not here. Observation M25 not rechecked. A slip of my own: the first quadrature of g₁(∞) stopped at u = 60 and missed 5·10⁻¹³; to infinity it agrees.

Labels: **proved** (a complete argument is written here; nobody else has checked it), **proved, given …** (complete once the named results are granted), **classical**, **verified** (numerics), **derivation** (a computation without error bounds).

Notation of v118, v120: Im x > 0, ε = arg x, τ = tan ε, t = −2πix, 1/t = i·e^{−iε}/|t|, Q = e^{−t}, p₀ = e^{−t/2}, p = −p₀ = Q^{1/2}, Q̃ = e^{−4π²/t}; W = ω₀ at the nome p₀, A_c = W(i·Q^c), B_c = W(−i·Q^c), M_c, N_c the combinations of Theorems 122, 123; κ = 2^{1/2}3^{−1/4}; Cl₂ = Cl₂(π/3) = 1.01494. From v113–v116: c_r = p^{r²+r}/(p³; p²)_r, w_s = p^{s(s+1)/2}/(p²; p²)_s, a_n = ω₀(p^{n+1}), G(ε) = Σ_{r≥0} ε^r c_r a_{−r−1} (S₊ = G(1), S₋ = −G(−1)), G′(ε) = −ε(1 − p)·Σ_{n≥0} (−εp)ⁿ(p; p²)_n a_n, ℋ = ℱ − ℱ̃, α_ε, β_ε (Lemma P94); in these, ε = ±1 is the sign, not the angle. New: t̂ = t/|t| = sin ε − i·cos ε;

  g₁(b) = −∫₀^b log|1 − e^{−u t̂}| du,  g₂(a) = −∫₀^a log|1 + e^{−u t̂}| du,  Λ(a, b) = −(sin ε/2)·(a² − ab + b²/2) + g₂(a) + g₁(b);

𝔄_± = (κ/2)·[1/(1 ∓ ½e^{−iπ/6}) − i/(1 ± ½e^{−iπ/6})], the amplitude 𝔄_±^σ of v116 for σ = −1: 𝔄₊ = 0.85685 − 0.71368i, 𝔄₋ = 0.01404 − 0.72989i. The ray: ε₁ = arctan ½ = 26.565°, sin ε₁ = 5^{−1/2}, cos ε₁ = 2·5^{−1/2}, Cl₂·cos ε₁ = 0.90779.

---

## 0. Summary

1. **The note (checked; §1).** c_{r+1}/c_r = p₀^{2r+2}/(1 + p₀^{2r+3}), the place where the denominator comes close to 0, and the bound |c_{r+1}/c_r| ≤ 2^{−1/2} on the first part of the range are correct; the bound is used in §4.
2. **One ray is enough (Lemma P101; proved, given the theorem of Phragmén and Lindelöf; §2).** If f has modular growth at the cusp and |f| ≤ C·|x|^{−B}·e^{K/|t|} on the radius arg x = 90°, then on every ray limsup |t|·log|f| ≤ K·sin ε. A function that grows like exp(Cl₂·cos ε₁/|t|) on one ray with Cl₂·cos ε₁ > K·sin ε₁ cannot have modular growth.
3. **Bounds (Lemma P102; proved, (ii) given the estimates in the proofs of Theorems 122 and 123; §3).** (i) Finite and infinite products against integrals, uniformly. (ii) For real c with −0.2/|t| ≤ c ≤ 0: |N_c| ≤ C·exp(Cl₂·cos ε/|t|) and |M_c| ≤ C·|t|^{−1/2}·exp((−Cl₂ + 0.0371)·cos ε/|t|), on the contours of those theorems, where the factor e^{cv} has modulus 1 at the saddle point. (iii) On the radius: |G(±1)| ≤ C·|t|^{−1}·e^{π²/(6|t|)} and |G′(±1)| ≤ C·|t|^{−2}·e^{11π²/(60|t|)}.
4. **The sums on one ray (Theorem 124; proved, given Corollary 13 of v120, Lemma P102, Lemma P95 of v114 and the inequalities (I), (I′) of §4, which are Lemma P103 of v122; §4).** For x → 0 on the ray arg x = arctan ½: G(±1) = 𝔄_±·exp(−i·Cl₂/t)·(1 + o(1)) and G′(±1) = 𝔄_±·exp(−i·Cl₂/t)·(1 + o(1)). This is Observation M23 (b), (c) of v116 on that ray, with o(1) in place of the measured O(|t|).
5. **Not modular (Corollary 14; proved, given Theorem 124, Lemma P101 and the Lemma of v28; §5).** None of S₊, S₋, G′(1), G′(−1) has modular growth at p = −1. So none of them is a weakly holomorphic modular form, a mock modular form in the sense of the Lemma of v28, a false or partial theta function, or a finite sum of products of these. This is the conclusion of Corollary 11 of v115, which was derived there from the measured law of Observation M22.
6. **Where absolute values work (Observation M25; verified; §6).** With the split of §4 the bound by absolute values of the bulk is below the main term for arg x between 10° and 35° and above it at 5° and 2°, where single terms reach exp(1.07/|t|) and exp(1.62/|t|).
7. **Open:** the two inequalities are verified here, not proved (certified in v122, Lemma P103; see §4); the error term O(|t|); the law of Observation M22 at the other cusps and in the other directions.

---

## 1. The note

The note has four statements and a plan. In its notation p₀ = e^{−t}, t = ρ·e^{−iα} (that of v116); here p₀ = e^{−t/2} and α = π/2 − ε.

- **The ratio (correct).** c_{r+1}/c_r = p^{2r+2}/(1 − p^{2r+3}) by the definition, which is p₀^{2r+2}/(1 + p₀^{2r+3}) at p = −p₀.
- **The resonance (correct).** arg p₀^{2r+3} = (2r + 3)·|t|·cos ε/2. It reaches π at r\* ≈ π/(|t|·cos ε), where |1 + p₀^{2r+3}| = 1 − e^{−πτ}·(1 + O(|t|)), which tends to 0 with τ.
- **The bound (correct; used in §4).** |1 + z·e^{iθ}|² = (1 − z)² + 4z·cos²(θ/2) ≥ 4z·cos²(θ/2) for z > 0. With z = |p₀|^{2r+3} and |θ| ≤ π/2: |1 + p₀^{2r+3}| ≥ (2z)^{1/2}, so |c_{r+1}/c_r| ≤ |p₀|^{r+1/2}·2^{−1/2} ≤ 2^{−1/2}.
- **The warning (correct).** Theorem 123 is not uniform in c. §3 (ii) supplies upper bounds that are; asymptotics uniform in c are not needed.
- **The plan.** Three regions: fixed r, r up to a multiple of 1/|t| before the resonance, and the bulk. §4 follows it, with the split at r = 0.4/|t|. The note asks for a uniform bound of the bulk near the tangent as the first goal. By §6 there is none by absolute values near the tangent, and by Lemma P101 the tangent is not needed.
- **The sum over r under the integral (derivation; not pursued).** In the integrals of Theorems 122, 123 the parameter c = −r/2 enters through e^{cw}, so the sum over r would put ℱ(±ε·i·p₀^{1/2}e^{−w/2}) under the integral. On a horizontal line the r-th integral of the absolute value is of the size exp(r²|t|/(4·sin ε)), and |c_r| is of the size exp(−r²|t|·sin ε/2). So the interchange is not justified on the contours of those theorems for sin²ε < ½, which is the whole range here.

---

## 2. Lemma P101

Modular growth at the cusp p = −1 (v28 §1, as in Corollary 12 of v118): there is a D such that in every cone δ ≤ arg x ≤ π − δ, |f| ≤ C·|x|^{−B}·exp(4πD·sin ε/|t|) for small |x|, with C and B depending on δ.

**Lemma P101 (proved, given the theorem of Phragmén and Lindelöf).** Let f be holomorphic for Im x > 0, |x| < r₀, with modular growth, and let |f(x)| ≤ C·|x|^{−B}·exp(K/|t|) on the ray arg x = π/2. Then for every ε₁ ∈ (0, π/2):

  limsup_{x→0, arg x = ε₁} |t|·log|f(x)| ≤ K·sin ε₁.

Proof. Put ζ = 1/t, so ζ = |ζ|·e^{iφ} with φ = π/2 − ε, and fix ε₀ ∈ (0, ε₁), φ₀ = π/2 − ε₀. In the sector S = {|ζ| ≥ R₀, 0 ≤ φ ≤ φ₀}, of opening less than π/2, f is holomorphic and |f| ≤ C·|ζ|^{B}·e^{4π|D||ζ|}. On φ = 0: |f| ≤ C·|ζ|^{B}·e^{K|ζ|}. On φ = φ₀: |f| ≤ C·|ζ|^{B}·exp(4πD·sin ε₀·|ζ|). Let μ = (4πD − K)·tan ε₀ and g(ζ) = f·ζ^{−B}·exp(−(K − iμ)ζ). Then |exp(−(K − iμ)ζ)| = exp(−|ζ|·(K·cos φ + μ·sin φ)), which is e^{−K|ζ|} on φ = 0 and exp(−4πD·sin ε₀·|ζ|) on φ = φ₀, because cos φ₀ = sin ε₀ and sin φ₀ = cos ε₀. So g is bounded on the two rays and on the arc |ζ| = R₀, and |g| ≤ C·e^{C′|ζ|} in S. By the theorem of Phragmén and Lindelöf for a sector of opening less than π (**classical**; a function of order 1 that is bounded on the boundary is bounded inside), g is bounded in S. At φ = π/2 − ε₁ this gives |f| ≤ C·|ζ|^{B}·exp(|ζ|·(K·sin ε₁ + μ·cos ε₁)), so the limsup is at most K·sin ε₁ + (4πD − K)·tan ε₀·cos ε₁. Let ε₀ → 0. ∎

Remarks.

- **In words.** For a function of modular growth, the rate on a ray divided by sin ε cannot decrease towards the real axis. For Q̃^{−D} the rate is 4π²D·sin ε on every ray. A rate Cl₂·cos ε, divided by sin ε, grows towards the real axis.
- **What it replaces.** Theorem 19 of v28 and Corollaries 12, 13 use rays arbitrarily close to the real axis, because the constant D of a hypothetical modular form is not known. With a bound on the radius, which absolute values give, one ray at a moderate angle is enough.

---

## 3. Lemma P102

**Lemma P102 (proved; (ii) given the estimates in the proofs of Theorem 122 of v118 and Theorem 123 of v120).**

- (i) *Products.* On a fixed ray 0 < ε < π/2 there are C and ρ₀ such that for 0 < |t| ≤ ρ₀, every m with 0 ≤ m ≤ ∞ and σ ∈ {½, 1, 3/2}: the logarithm of |Π_{j=0}^{m−1} (1 − Q^{j+σ})| differs from −g₁(m|t|)/|t|, and that of |Π_{j=0}^{m−1} (1 + Q^{j+σ})| from −g₂(m|t|)/|t|, by at most C·log(1/|t|). Further g₁(∞) = (π²/6)·sin ε, g₂(∞) = −(π²/12)·sin ε, and g₁, g₂ ≤ π²/(6·sin ε).
- (ii) *The blocks at real c.* Let 0 < arg x ≤ arctan ½ and c real with −0.2/|t| ≤ c ≤ 0. Then |N_c| ≤ C·exp(Cl₂·cos ε/|t|) and |M_c| ≤ C·|t|^{−1/2}·exp((−Cl₂ + 0.0371)·cos ε/|t|), with C independent of c and x. On a fixed ray in this range, |A_c| + |B_c| ≤ C·exp(Cl₂·cos ε/|t|) for these c, and |a_{−r−1}| ≤ C·exp(Cl₂·cos ε/|t|) for 0 ≤ r ≤ 0.4/|t|.
- (iii) *The radius.* For arg x = π/2 (p = −p₀ with 0 < p₀ < 1) and ε = ±1: |G(ε)| ≤ C·|t|^{−1}·e^{π²/(6|t|)} and |G′(ε)| ≤ C·|t|^{−2}·e^{11π²/(60|t|)}.
- (iv) *The system.* Ẽ(Y)·Ẽ(Q̃^{1/2}Y) − Õ(Y)·Õ(Q̃^{1/2}Y) = 1 for every Y. So A_c = Ẽ(Q̃^{1/2}Ỹ_c)·M_c − Õ(Ỹ_c)·N_c and B_c = Ẽ(Ỹ_c)·N_c − Õ(Q̃^{1/2}Ỹ_c)·M_c exactly.

Proof. (i) Q^{j+σ} = e^{−(j+σ)|t|·t̂}, so the logarithm of the first product is Σ_j f₁((j + σ)|t|) with f₁(u) = log|1 − e^{−u t̂}|. For a function f of bounded variation on an interval of length m·h, |h·Σ_{j<m} f(y + jh) − ∫_y^{y+mh} f| ≤ h·Var(f). Here |f₁′(u)| ≤ 1/|e^{u t̂} − 1|, which is at most 2/u for u ≤ 1 and at most e^{−u·sin ε}/(1 − e^{−sin ε}) for u ≥ 1; so the variation of f₁ on [|t|/2, ∞) is at most 2·log(2/|t|) + C. The integrals of |f₁| over [0, σ|t|] and over an interval of length σ|t| are O(|t|·log(1/|t|)). The same for f₂(u) = log|1 + e^{−u t̂}|, which is bounded with bounded variation on [0, ∞), because 1 + e^{−u t̂} does not vanish for u ≥ 0 and tends to 1. The integrands are real parts of derivatives: g₁(b) = −Re[(Li₂(e^{−b t̂}) − π²/6)/t̂] and g₂(a) = −Re[(Li₂(−e^{−a t̂}) + π²/12)/t̂]. With Re(1/t̂) = sin ε this gives g₁(∞) = (π²/6)·sin ε and g₂(∞) = −(π²/12)·sin ε. Finally −log|1 ∓ e^{−u t̂}| ≤ −log(1 − e^{−u·sin ε}), whose integral over [0, ∞) is π²/(6·sin ε).

(ii) Write c = −|c|. In Theorem 122, M_c = e^{−π²/(12t) − iπc + t(1/48+c/2)}·(2πb)⁻¹·∫_Γ E dw with E = Φ_b·e^{−w²/(4t)}·e^{cw}, and |e^{cw}| = e^{−|c|·Re w}. For Re w ≥ 0 this is at most 1, and Steps 4, 5 there give ∫ |E| ≤ C·exp(cos ε·H_τ(w\*)/|t|) over that part of Γ. On the left half of Γ_h, w = r + 2πi/3 with r ≤ 0: |E| ≤ 2·exp(cos ε·(H_τ(w\*) − 0.3374·min(r², |r|))/|t| + |c||r|), and |c| ≤ (cos ε/|t|)·0.2237 because cos ε ≥ 2·5^{−1/2}. Now 0.2237·|r| − 0.3374·r² ≤ 0.0371 and, for |r| ≥ 1, 0.2237·|r| − 0.3374·|r| = −0.1137·|r|. So ∫_Γ |E| ≤ C·exp(cos ε·(H_τ(w\*) + 0.0371)/|t|) with H_τ(w\*) = −Cl₂ + τπ²/12. The prefactor has modulus e^{−(π²/12)·sin ε/|t|}·e^{−|c|·Re t/2}·O(|t|^{−1/2}), and (π²/12)·sin ε = cos ε·τπ²/12. This is the bound for M_c.

In Theorem 123, N_c = i·e^{iπc − π²/(12t) + t(1/48+c/2)}·(2πb)⁻¹·(T₁ + T₂ + T₃), each T_j with the factor e^{cv} in the integrand. On the imaginary axis |e^{cv}| = 1, and Steps 4 (b) and 5 there give ∫ |E₀| ≤ C·|t|^{1/2}·exp(cos ε·H_τ(v₋)/|t|) over that part of L″, from H_τ − H_τ(v₋) ≤ −0.0413·ℓ². On the line Im v = 2π/3 of L″ the estimate of the last paragraph gives C·exp(cos ε·(H_τ(v₊) + 0.0371)/|t|), and H_τ(v₊) = H_τ(v₋) − 2Cl₂. The move of the contour from Λ_L to L″ is not affected, since the Gaussian factor dominates e^{|c||Re v|}. In T₂, v = −iπ − s and |e^{cv}| = e^{|c|s}: the exponent of Step 6 becomes cos ε·(1.81τ − (3π/2 − 0.2237)·s)/|t|. In T₃, Re v ≥ 0 and |e^{cv}| ≤ 1. So |T₁ + T₂ + T₃| ≤ C·|t|^{1/2}·exp(cos ε·(Cl₂ + τπ²/12)/|t|), and the prefactor is as before.

By (iv), and since Ẽ, Õ at arguments of modulus |Q̃|^{1/4}, |Q̃|^{3/4} are bounded on a ray: |A_c| + |B_c| ≤ C·(|M_c| + |N_c|). By Lemma P97 (i), a_{−r−1} = ½·[(1 + i(−1)^r)·A_c + (1 − i(−1)^r)·B_c] with c = −r/2, so |a_{−r−1}| ≤ (|A_c| + |B_c|)/√2.

(iii) At p = −p₀: |c_r| = p₀^{r²+r}/(−p₀³; Q)_r ≤ p₀^{r²+r} and |w_s| ≤ p₀^{s(s+1)/2}/(Q; Q)∞, so |G(ε)| ≤ (Q; Q)∞⁻¹·Σ_{r,s} p₀^{(r−s/2)²+s²/4} ≤ C·|t|⁻¹·(Q; Q)∞⁻¹, and −log (Q; Q)∞ = Σ_k k⁻¹·Q^k/(1 − Q^k) ≤ Σ_k 1/(k²|t|) = π²/(6|t|). For G′, by Lemma P96 of v115: |G′(ε)| ≤ 2·Σ_{n,s} p₀^{n+sn+s(s+3)/2}·(−p₀; Q)_n/(Q; Q)_s ≤ 2·(−p₀; Q)∞·Σ_s p₀^{s(s+3)/2}/((Q; Q)_s·(1 − p₀^{s+1})). Since log(1 + e^{−u}) decreases, log (−p₀; Q)∞ ≤ log 2 + |t|⁻¹·∫₀^∞ log(1 + e^{−u}) du = log 2 + π²/(12|t|). Since log(1 − e^{−u}) increases, −log (Q; Q)_s ≤ −|t|⁻¹·∫₀^{s|t|} log(1 − e^{−u}) du = (π²/6 − Li₂(e^{−b}))/|t| with b = s|t|, and p₀^{s²/2} = e^{−b²/(4|t|)}. The function h(b) = −b²/4 + π²/6 − Li₂(e^{−b}) is concave, with its maximum where e^{−b/2} = 1 − e^{−b}, that is e^{−b/2} = (√5 − 1)/2; there Li₂(e^{−b}) = π²/15 − b²/4 (**classical**: the value of the dilogarithm at (3 − √5)/2), so h ≤ π²/10. The remaining sum Σ_s p₀^{3s/2}/(1 − p₀^{s+1}) is O(|t|⁻²). π²/12 + π²/10 = 11π²/60.

(iv) Lemma P99 (i) of v118 in the variable Z = Y·q^{1/4}: ω(Z)·ω(−q^{1/2}Z) + ω(−Z)·ω(q^{1/2}Z) = 2 for every nome q. With ω = E + O in even and odd parts the left side is 2·[E(Z)·E(q^{1/2}Z) − O(Z)·O(q^{1/2}Z)]. At the nome Q̃ this is the determinant of the system M_c = A_c·Ẽ(Ỹ_c) + B_c·Õ(Ỹ_c), N_c = B_c·Ẽ(Q̃^{1/2}Ỹ_c) + A_c·Õ(Q̃^{1/2}Ỹ_c). ∎

Remark. (iv) sharpens a step of Corollary 13 of v120, where the determinant was only estimated.

---

## 4. Theorem 124

Two inequalities at tan ε = ½, verified numerically (§7) and certified in v122 (see below):

- **(I)** Λ(a, b) ≤ 0.82 for all a ≥ 0.4, b ≥ 0. (On a grid of step 0.002 with a bound for the derivative on every cell: at most 0.8167; the largest value found is 0.8114 at (a, b) = (0.400, 1.128).)
- **(I′)** For all a ≥ 0: −(sin ε/2)·a² − g₁(a) + g₁(2a) ≤ 0.27 and −(sin ε/2)·a² − g₂(a) + g₁(2a) ≤ 1.6. (On a grid of step 0.001: 0.2585 and 1.4953.)

Both inequalities are certified in v122 (Lemma P103: interval enclosures at grid nodes and analytic bounds on the cells; a script by another model, checked): Λ ≤ 0.8168, and the two functions of (I′) are at most 0.2650 and 1.5116. So wherever (I), (I′) are called "verified on grids" in the labels of Theorem 124 and Corollary 14, this can be read as "Lemma P103 of v122" (added 4 Dec 2026).

**Theorem 124 (proved, given Corollary 13 of v120, Lemma P102, Lemma P95 of v114 and the inequalities (I), (I′), which are Lemma P103 of v122).** Let x → 0 on the ray arg x = arctan ½, and ε = ±1. Then

  G(ε) = 𝔄_ε·exp(−i·Cl₂/t)·(1 + o(1))  and  G′(ε) = 𝔄_ε·exp(−i·Cl₂/t)·(1 + o(1)).

Both have the modulus |𝔄_ε|·exp(Cl₂·cos ε₁/|t|)·(1 + o(1)), with |𝔄₊| = 1.1151 and |𝔄₋| = 0.7300.

Proof. Write ρ = |t| and Z = exp(Cl₂·cos ε₁/ρ) = |exp(−i·Cl₂/t)|. Fix R ≥ 1 and split G(ε) = Σ_{r<R} + Σ_{R≤r≤0.4/ρ} + Σ_{r>0.4/ρ}.

*Step 1: the head.* For fixed r, c_r = p₀^{r²+r}/(−p₀³; Q)_r → 2^{−r}, and by Corollary 13 (iii) with n = −r − 1: a_{−r−1} = ω₀(p^{−r}) = ½·(1 − (−1)^r·i)·κ·e^{−iπr/6}·exp(−i·Cl₂/t)·(1 + O(ρ)). So Σ_{r<R} ε^r c_r a_{−r−1} = exp(−i·Cl₂/t)·(𝔄_{ε,R} + o(1)) with 𝔄_{ε,R} = (κ/2)·Σ_{r<R} (ε/2)^r·(1 − (−1)^r·i)·e^{−iπr/6}, and 𝔄_{ε,R} → 𝔄_ε for R → ∞, with |𝔄_ε − 𝔄_{ε,R}| ≤ 2κ·2^{−R}.

*Step 2: the middle.* For r ≤ 0.4/ρ and small ρ: (2r + 3)·ρ·cos ε₁/2 ≤ 0.4 + 1.5ρ < π/2, so by the bound of §1 (from the note) |c_r| ≤ 2^{−r/2}. By Lemma P102 (ii), |a_{−r−1}| ≤ C·Z. So |Σ_{R≤r≤0.4/ρ}| ≤ C·Z·2^{−R/2}/(1 − 2^{−1/2}), with C independent of R and ρ.

*Step 3: the bulk.* |c_r| = |p₀|^{r²+r}/|(−p₀³; Q)_r| and |a_{−r−1}| ≤ Σ_s |p₀|^{s(s+1)/2−rs}/|(Q; Q)_s|. By Lemma P102 (i) with a = rρ, b = sρ, and |p₀| = e^{−ρ·sin ε/2}: |c_r|·|w_s|·|p₀|^{−rs} ≤ ρ^{−C}·exp(Λ(a, b)/ρ). By (i) again g₁, g₂ ≤ π²/(6·sin ε), and the form a² − ab + b²/2 has the smaller eigenvalue λ₀ = (3 − √5)/4 = 0.19098…, so Λ(a, b) ≤ π²/(3·sin ε) − γ·(a² + b²) with γ = λ₀·sin ε/2. The pairs (r, s) with r > 0.4/ρ fall into two sets.

- *a ≤ 12.51 and b ≤ 12.51.* There are at most C/ρ² such pairs, and Λ ≤ 0.82 by (I). Their sum is at most ρ^{−C}·e^{0.82/ρ}.
- *a > 12.51 or b > 12.51.* Then n := r² + s² > 12.5²/ρ². For an integer n the number of pairs of non-negative integers with r² + s² = n is at most √n + 1 (one s for each r ≤ √n). So the sum of exp(Λ/ρ) over this set is at most e^{π²/(3·sin ε·ρ)}·Σ_{n>12.5²/ρ²} (√n + 1)·e^{−γρn} ≤ C·ρ⁻²·exp((π²/(3·sin ε) − γ·12.5²)/ρ). On the ray the exponent is π²/(3·sin ε₁) − γ·12.5² = 0.68370 < 0.684 (Lemma P103 (d) of v122 has the same number). So the sum over this set is at most ρ^{−C}·e^{0.684/ρ}. It is not bounded, and it need not be.

Together |Σ_{r>0.4/ρ}| ≤ ρ^{−C}·e^{0.82/ρ}, which is o(Z) because 0.82 < 0.9077 < Cl₂·cos ε₁.

*Step 4.* For every R: limsup_{ρ→0} |G(ε)·exp(i·Cl₂/t) − 𝔄_ε| ≤ 2κ·2^{−R} + C·2^{−R/2}. Hence the limit is 0.

*Step 5: G′.* By Lemma P95 (iv) of v114, G(ε) − G′(ε) = α_ε·ℋ(ε) + β_ε·ℋ(ε/p), an identity of power series in p whose terms are holomorphic in the unit disc. By Lemma P95 (iii): ℋ(1) = 2(1 − p)·(−q; q)∞²(q; q)∞/((p; q)∞(−p; q)∞), ℋ(1/p) = (1 − p)·(−p; q)∞²(q; q)∞/((p; q)∞(−q; q)∞), ℋ(−1) = 0, ℋ(−1/p) = (1 − p)·(p; q)∞, with q = p². At p = −p₀, by Lemma P102 (i) with m = ∞: |ℋ(1)| and |ℋ(−1/p)| are at most ρ^{−C}·exp((π²/12)·sin ε/ρ), and |ℋ(1/p)| ≤ ρ^{−C}·exp(−(2π²/3)·sin ε/ρ). The terms of α₊ and of β₋ have the moduli |p₀|^{l²+2l}·|(p₀; Q)_l|/|(Q; Q)_{2l}| and |p₀|^{l²+3l+1}·|(Q; Q)_l|/|(Q; Q)_{2l+1}|, at most ρ^{−C}·exp((−(sin ε/2)·a² − g₁(a) + g₁(2a))/ρ) with a = lρ; those of β₊ have |(−Q; Q)_l| in place of |(Q; Q)_l|, with g₂(a) in place of g₁(a). By (I′) the at most C/ρ terms with a ≤ 6 are at most ρ^{−C}·e^{0.27/ρ}, resp. ρ^{−C}·e^{1.6/ρ}. For a ≥ 6 the two exponents are at most −(sin ε/2)·a² + C₀ with a constant C₀, because g₁, g₂ are bounded; and Σ_{l≥L} e^{−cl²} ≤ e^{−cL²}/(1 − e^{−2cL}), with c = ρ·sin ε/2 and L = ⌈6/ρ⌉, shows that these terms, each of which carries the factor ρ^{−C} of Lemma P102 (i), add up to at most ρ^{−C}·exp((C₀ − 18·sin ε)/ρ), where C₀ − 18·sin ε₁ < −6.61 (Lemma P103 (e) of v122; −6.79 with the sharper bound given there). So α₊, β₋ are at most ρ^{−C}·e^{0.27/ρ} and β₊ is at most ρ^{−C}·e^{1.6/ρ}. With (π²/12)·sin ε₁ < 0.3679 and (2π²/3)·sin ε₁ > 2.942: |G(ε) − G′(ε)| ≤ ρ^{−C}·e^{0.64/ρ} = o(Z). ∎

Remarks.

- **Why the middle is easy.** On the imaginary axis, where the saddle point v₋ of Theorem 123 lies, e^{cv} has modulus 1 for real c. So the contour of Theorem 123 gives an upper bound with the exponent of the fixed saddle point for every real c, however large; only the line Im v = 2π/3, which is lower by 2Cl₂, limits c.
- **Why the bulk needs the ray.** The bound of Step 3 forgets all phases. At a = 0 the supremum of Λ over b is 1.0086 at this angle, above Cl₂·cos ε₁ = 0.90779…, because the integers s do not pass through the saddle point of the block; it falls below that value only from a ≈ 0.21 on. Steps 1, 2 cover that range with the phases kept.
- **The error.** Numerically the error is O(|t|) (§7). The proof gives o(1), since Corollary 13 is used for fixed r only.

---

## 5. Corollary 14

**Corollary 14 (proved, given Theorem 124, Lemma P101 and the Lemma of v28).** The functions p ↦ S₊ = G(1), S₋ = −G(−1), G′(1), G′(−1) on the unit disc do not have modular growth at the cusp p = −1. So none of them is a weakly holomorphic modular form, a mock modular form in the sense of the Lemma of v28, a false or partial theta function, or a finite sum of products of these, of any weight and level.

Proof. The series converge absolutely for |p| < 1 (Lemma P94 of v113, Lemma P96 of v115), so the four functions are holomorphic in x. On the radius, |G(ε)| ≤ C·|t|⁻¹·e^{K/|t|} with K = π²/6 and |G′(ε)| ≤ C·|t|⁻²·e^{K′/|t|} with K′ = 11π²/60 (Lemma P102 (iii)). If one of them had modular growth, then by Lemma P101 on the ray arg x = ε₁ = arctan ½ its rate limsup |t|·log|f| would be at most K·sin ε₁ < 0.7357, resp. K′·sin ε₁ < 0.8093. By Theorem 124 the rate is Cl₂·cos ε₁ > 0.9077, because 𝔄_± ≠ 0. The classes named have modular growth at every rational cusp (the Lemma of v28, as in Corollary 12 (iii) of v118). ∎

Remark (scope; added 4 Dec 2026 after the audit recorded in v126). "Mock modular form" here is what the Lemma of v28 covers: the holomorphic part of a harmonic weak Maass form whose shadow has coefficients of polynomial growth. Mock modular forms of higher depth, and other objects for which modular growth at the cusps has not been shown, are not excluded by this corollary.

Remarks.

- **The earlier derivation.** Corollary 11 of v115 stated this as a derivation from the measured law of Observation M22. Its conclusion is now proved from the single cusp p = −1 and a single ray, given the results named in Theorem 124 and the two inequalities. Observation M22 itself (the law at all cusps and in all directions) is not proved.
- **For the corrections of Theorem 121:** by Lemma P93 of v111, 𝒞₂ at the special points is S₊·X₁(Q̃) + i·Q̃^{−1/4}·S₋·χ(Q̃) up to a factor. The corollary says that the two series in Q in it are outside the classes named. It says nothing about the relation (†).

---

## 6. Observation M25

**Observation M25 (verified on grids of step 0.01; no proof of the table; on the ray arg x = arctan ½ the upper bound Λ ≤ 0.82 is certified in v122, Lemma P103 (I)).** The supremum of Λ(a, b) over a ≥ 0.4, b ≥ 0, against Cl₂·cos ε:

| arg x | sup over a ≥ 0.4 | at (a, b) | Cl₂·cos ε | (π²/6)·sin ε |
|---|---|---|---|---|
| 2° | 1.6228 | (4.12, 1.13) | 1.0143 | 0.0574 |
| 5° | 1.0696 | (4.00, 1.27) | 1.0111 | 0.1434 |
| 10° | 0.7692 | (0.40, 1.08) | 0.9995 | 0.2856 |
| 15° | 0.7829 | (0.40, 1.10) | 0.9804 | 0.4257 |
| 20° | 0.7958 | (0.40, 1.11) | 0.9537 | 0.5626 |
| 26.565° | 0.8114 | (0.40, 1.13) | 0.9078 | 0.7356 |
| 35° | 0.8290 | (0.40, 1.14) | 0.8314 | 0.9435 |

So the argument of §4, §5 works as it stands for 10° ≤ arg x ≤ arctan ½ (the bulk below the main term, and the main term above (π²/6)·sin ε), and the choice of the ray is not delicate. At 5° and 2° the largest terms of the double sum sit near a = 4π/3·(1/cos ε), b = π/3·(1/cos ε), where the product (−p₀³; Q)_r is smallest and the weight of ω largest: in the limit ε → 0 the supremum is 2Cl₂. There the sum is exponentially smaller than its largest terms, and a bound needs the phases.

Remark (the other order; `spiral.py`, verified at one point, and a derivation). With the sum over s outside, G(ε) = Σ_s w_s·ℱ(εp^{−s}) and G′(ε) = Σ_s w_s·ℱ̃(εp^{−s}) (Lemmas P94, P95), the terms are smaller. At 5°, |t| = 0.03 and ε = 1 the terms of G′ have a single peak at s|t|·cos ε = π/3 for both parities of s, where ℱ̃(y) is (1 + p₀)/(1 + p₀ − y), the fixed point of its recurrence, to 2.4 per cent. For odd s the function ℱ̃(εp^{−s}) leaves the fixed point from s|t|·cos ε ≈ 1.2 on and is then about half of ℋ(εp^{−s}) in modulus, with terms below the peak. In the limit ε → 0 the profile of the terms w_s·ℋ(p^{−s}), s odd, has the supremum of Cl₂(θ) + Cl₂(π − θ/2), which is 1.4412 at θ = 1.5011, minus (2π²/3)·sin ε from ℋ(1/p). This is below Cl₂ only for sin ε > 0.0648, that is above 3.7°. So this order reaches closer to the tangent than the other, and not to it.

---

## 7. Numerics

`psi_star/v121/ray.py`, complete log (60 digits; direct summation of the double series).

- **The note.** The identity for the ratio to 10⁻⁶¹; the largest ratio on the range of the bound is 0.497, 0.592, 0.671, 0.690 at arg x = 26.565°, 10°, 3°, 1°, below 2^{−1/2}; beyond the range it reaches 1.39, 5.6, 17.5 at 10°, 3°, 1°.
- **The sums on the ray (Theorem 124).** |G(ε)/(𝔄_ε·exp(−i·Cl₂/t)) − 1| on the ray at |t| = 0.2, 0.1, 0.05, 0.025: 0.0894, 0.0442, 0.0217, 0.0107 for ε = 1 and 0.1388, 0.0678, 0.0330, 0.0163 for ε = −1. For G′ at |t| = 0.1, 0.05: 0.0600, 0.0217 and 0.1173, 0.0331. The bulk r > 0.4/|t| is 10⁻⁶ of the sum at |t| = 0.025, and |t|·log|bulk| is at most 0.57, below the bound 0.82.
- **The blocks at real c (Lemma P102 (ii)).** The supremum over 0 ≤ r ≤ 0.4/|t| of |N_c|·exp(−Cl₂·cos ε/|t|) is 1.081, 1.078, 1.076 at |t| = 0.1, 0.05, 0.025 (κ = 1.0746); of |a_{−r−1}|·exp(−Cl₂·cos ε/|t|): 0.765, 0.762, 0.761 (κ/√2 = 0.7599); of |M_c|·exp((Cl₂ − 0.0371)·cos ε/|t|): below 1. (iv) at two generic points to 10⁻⁶¹.
- **The radius (Lemma P102 (iii)).** max h = π²/10 to 40 digits. On the radius at |t| = 0.2, 0.1, 0.05: |t|·log|G(±1)| is between −0.1 and 0.12; |t|·log|G′(1)| = 1.006, 0.833, 0.728 and |t|·log|G′(−1)| = 1.128, 0.987, 0.900, falling towards the values (5/7)·π²/12 = 0.587 and π²/12 = 0.822 of Observation M22 (iii).
- **The theta part (Lemma P95 (iv) of v114)** on the ray: G − G′ against α_ε·ℋ(ε) + β_ε·ℋ(ε/p), to 10⁻⁵²; |t|·log|G − G′| = 0.40 to 0.58, below the bound 0.64.
- **(I), (I′), Observation M25:** as stated. g₁, g₂ are evaluated in closed form with the dilogarithm of scipy (double precision) and compared with quadrature of the integrals at one point.

---

## 8. Open

1. Proofs of (I) and (I′): they are statements about two explicit functions of one and two real variables; interval arithmetic would do. Done in v122 (Lemma P103; see §4).
2. The error term O(|t|) in Theorem 124 (Corollary 13 uniformly for r up to a small multiple of log(1/|t|), or of 1/|t|).
3. The rest of Observation M22: other rays at p = −1 (the method covers 10° to arctan ½), the tangent and the radius, where the real exponents (5/7)·π²/12 and π²/12 of G′ appear, and the other cusps.
4. Whether Lemma P101 shortens earlier arguments (Theorem 19 of v28, Theorem 27).

---

## 9. Scripts

`psi_star/v121/ray.py`, log `run_log.txt`.
