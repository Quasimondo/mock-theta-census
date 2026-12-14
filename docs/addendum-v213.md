# Mock theta search: addendum v213 (the odd-even partitions: the coefficients of the proved expansions are the coefficients of the note, a_j = α_j and b_j = β_j for every j; the two recipes are one rational function of the saddle point; the formal recipe of v45 gives the true expansion for real s; the case A = 0 for all orders; the coefficients are rational for even j and rational multiples of √5, resp. √−3, for odd j)

Session of 11 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v212.md`. Task: a_j = α_j and b_j = β_j for all j (v190 §7 item 2, v212 §6 item 2).

**Independent check** (Claude Opus, 14 Dec 2026, `psi_star/v213/check_v213.py`, own code: the recipe (S) implemented from the notation paragraph (graded exponential, exact arithmetic in ℚ, ℚ(√5), ℚ(√−3)); the recipe (R) is my own code of `psi_star/v190/check_v190.py`; nothing from `recipes.py`, `v45/formal.py` or `v190/recipe.py`; 11 seconds). The proofs of **Lemmas P251 to P254**, **Theorem 226** and **Corollaries 74 to 76** (**Corollary 74**, **Corollary 75**, **Corollary 76**) were read; no gap. Corollary 75 says only that the series of the earlier theorems are those of the note, which is Theorem 226 at the two points. The points of §7 item 1: in P252 the steps (i) (the two sides of the maximum), (iv) (N partial integrations with |p′| ≥ 2π|k|) and the uniformity in (iii) (Cauchy bounds on 𝔑); P253 (the reflection formula); the sign count in P254 (every term of S checked, including −h/24 with the term k = 1, m = 0). Tested: **Theorem 226** exactly, j ≤ 10, at 11 rational y₀ (seven outside (0, φ]), with c₁, c₂ at y₀ = ½ and −⅓ as in the table; and at the two points of the note, exactly in ℚ(√5) and ℚ(√−3) for j ≤ 14: a_j = α_j, b_j = β_j. The recipe (S) as written reproduces the α_j, β_j printed by `formal.py` in `psi_star/v45/run_log.txt` (j ≤ 14, to their 6 digits), which settles the second point of §7 item 1. **Lemma P252** (b) numerically at (A, B, y) = (½, ¼, 2), (½, ¼, ½), (1, −⅓, 3/2), (2, ⅕, ⅓): the quotient for J = 1 to 4 is 0.97 to 1.01 at h = 0.02 (the first two rows as in the table); (a) for four (A, B, s), h = 0.2, 0.05, all m < 12/h; **Lemma P251** at y₀ = 1, ½ against the recipe (R); **Lemma P253** at s = 0.3, 0.8, 1; **Corollary 74** exactly, j ≤ 10, at seven points (the three of Observation M85 among them); **Lemma P254** exactly, j ≤ 8, 24 cases; **Corollary 76**: the parity of α_j, β_j for j ≤ 14 and c_j(−y₀/(1 + y₀)) = (−1)^j c_j(y₀).

Labels: **proved** (a complete argument is written here), **proved, given …**, **classical**, **verified**, **from memory** (literature not opened in this session), **interpretation**.

Notation. Q = e^{−h}, h > 0; F_s(Q) = Σ_{m≥0} s^m·Q^{Am²/2+Bm}/(Q; Q)_m with real A ≥ 0 and B. For A = ½, B = ¼ and h = 2τ this is g_s(τ) = Σ_n sⁿe^{−τn(n+1)/2}/(Q; Q)_n of v189, with g₁(τ) = 𝒪(e^{−τ}), 𝒪(q) = Σ_m q^{m(m+1)/2}/(q²; q²)_m = Σ OE(n)qⁿ. φ = (1 + √5)/2. p_n(y), n ≥ 0, are the polynomials with Li_{−n}(x) = p_n(x/(1 − x)): p₀ = y, p_{n+1} = y(1 + y)·p_n′. B_{2k} are the Bernoulli numbers. The two recipes:

- **(R)** (v190 §2): c_j(y₀) ∈ ℚ[y₀, (1 + y₀/2)^{−1}], y₀ = w₀/(1 − w₀); a_j = c_j(φ), b_j = c_j(e^{2πi/3}). These are the coefficients in Theorems 197, 198 of v190, 221 of v210, 222, 223 of v211, 224, 225 of v212.
- **(S)** (v45 §1, `psi_star/v45/formal.py`, function `coeffs`): for a number y with D = A + y ≠ 0 let

      S(t, h) = (1/h)·Σ_{m≥3} φ_m·t^m/m! + Σ_{m≥1} ℓ_m·t^m/m! − h/24 − Σ_{k≥1} (B_{2k}·h^{2k−1}/(2k)!)·Σ_{m≥0} p_{2k+m−2}(y)·t^m/m!,
      φ_m = −p_{m−2}(y) (m ≥ 3),    ℓ₁ = B + y/2,    ℓ_m = ½·p_{m−1}(y) (m ≥ 2),

  and a_j(A, B; y) = the coefficient of h^j in ⟨e^{S(t,h)}⟩, where ⟨t^{2m}⟩ = (2m − 1)!!·(h/D)^m and ⟨t^{2m+1}⟩ = 0. (With t of the weight ½ and h of the weight 1 every term of S has a positive weight, so this is a finite computation for each j, and a₀ = 1.) So a_j(A, B; y) ∈ ℚ[A, B, y, (A + y)^{−1}]. The coefficients of the note are α_j = 2^j·a_j(½, ¼; (√5 − 1)/2) and β_j = 2^j·a_j(½, ¼; e^{−2πi/3}).

---

## 0. Summary

1. **Theorem 226 (proved; §3).** c_j(y₀) = 2^j·a_j(½, ¼; 1/y₀) as rational functions of y₀, for every j. At y₀ = φ and y₀ = e^{2πi/3}: **a_j = α_j and b_j = β_j for every j.** So the series M and W in Theorems 197, 198, 221 to 225 are the series of the note (Corollary 75), and the formal expansions of v45 at q = 1 and q = −1 are asymptotic expansions to every order.
2. **How (§1, §2).** For real 0 < s ≤ 1 the sum g_s(t) has positive terms, and both recipes can be justified for it: the recipe (R) as before from the integral of Lemma P184 of v189 (Lemma P251), the recipe (S) by the Laplace method for sums: a bound for the terms away from the largest one, Poisson summation, and Lemma P190 of v190 (Lemma P252). The two expansions belong to one function, so the coefficients agree for y₀ in the interval (0, φ]; they are rational functions of y₀, so they agree everywhere, in particular at the complex point y₀ = e^{2πi/3} of q = −1, where no direct argument for the recipe (S) is known to me.
3. **Lemma P252 for general A, B (proved).** For real s > 0, A > 0 (or A = 0 and s < 1) and real B the recipe (S) gives the asymptotic expansion of F_s(e^{−h}) as h → 0+ to every order. For s = 1 this is the known asymptotic expansion of a Nahm sum of the rank 1 at q → 1 (Zagier; Garoufalidis–Zagier; **from memory**, not compared).
4. **Corollary 74 (proved): Observation M85 of v212 for all orders.** For A = B = 0 the recipe (S) gives the Bernoulli series of the product 1/(s; Q)_∞.
5. **The duality and the parity (Lemma P254 and Corollary 76, both proved).** a_j(1 − A, ½ − B; −1 − y) = (−1)^j·a_j(A, B; y). The pair A = ½, B = ¼ is fixed, and y ↦ −1 − y is the conjugation of ℚ(√5), resp. ℚ(√−3), at the two points of the note. So α_j = a_j ∈ ℚ for even j and ∈ ℚ·√5 for odd j, and β_j = b_j ∈ ℚ for even j and ∈ ℚ·√−3 for odd j (verified for j ≤ 20 in v190, open there).
6. **Checks (`psi_star/v213/recipes.py`, 18 seconds, 6 checks).** Theorem 226 in exact arithmetic to the order 10 at ten rational points; Lemma P252 numerically at two real s; the bound of Lemma P252 (a); Corollary 74 to the order 10 at six points; Lemma P254 to the order 8 for six pairs (A, B) and four y; the parity for j ≤ 12.
7. **What is not done.** Nothing here changes the error terms or the cuts of Theorems 221 to 225. The clause of Conjecture 1 on "optimal truncation" in the sense of the smallest term, a smaller exponent than 0.994, and Conjectures 2 and 3 of the note are open as before.

---

## 1. The recipe (R) for real s

**Lemma P251 (proved, given Lemma P184 of v189 and Lemmas P190, P191 of v190).** Let 0 < s ≤ 1, and let w₀ ∈ (0, 1) be the root of w₀² = s²(1 − w₀), L = −½·log(1 − w₀) > 0, y₀ = w₀/(1 − w₀). For every J ≥ 1, as t → 0+ (t real):

    g_s(t) = e^{(L² + Li₂(w₀))/(2t)}·(1 − w₀)^{1/4}·(1 − w₀/2)^{−1/2}·(Σ_{j<J} c_j(y₀)·t^j + O(t^J)).

*Proof.* This is the proof of Lemma P192 (b) of v190 with s in the place of 1. *The integral.* The proof of Lemma P184 of v189 uses of c only that |c·e^{−τ/2+iu}| < 1; so for 0 < s ≤ 1 and t > 0, in the form of the remark after that lemma,

    g_s(t) = (2πt)^{−1/2}·e^{t/8}·∫_{ℝ+it/2} e^{iũ/2}·e^{−ũ²/(2t)}/(w; Q)_∞ dũ,        w = s·e^{iũ},    Q = e^{−2t}.

*The line.* Let t < 2L. In the strip t/2 ≤ Im ũ ≤ L: |w| = s·e^{−Im ũ} ≤ s·e^{−t/2} < 1, so the integrand is analytic, 1/|(w; Q)_∞| ≤ 1/(s·e^{−t/2}; Q)_∞, and |e^{−ũ²/(2t)}| ≤ e^{L²/(2t)}·e^{−(Re ũ)²/(2t)}. So the line may be moved to ℝ + iL. There ũ = x + iL and w = w₀·e^{ix}, because s·e^{−L} = s(1 − w₀)^{1/2} = w₀; so |w| = w₀ and |1 − w| ≥ 1 − w₀.

*The integrand on the line.* By Lemma P191 of v190 (z = w, δ₀ = 1 − w₀, τ = t, K with 2K − 1 ≥ J) the integrand is 𝒜(ũ, t)·e^{Φ_s(ũ)/t} with Φ_s(ũ) = −ũ²/2 + Li₂(s·e^{iũ})/2 and

    𝒜(ũ, t) = e^{t/8}·e^{iũ/2}·(1 − w)^{−1/2}·exp(Σ_{k=1}^{K−1} B_{2k}(2t)^{2k−1}·Li_{2−2k}(w)/(2k)! + R_K(w, t)),

bounded on the line, and 𝒜 = Σ_{k<J} 𝔞_k(ũ)t^k + O(t^J) uniformly on the line, with functions 𝔞_k analytic near ũ₀ = iL. Φ_s′(ũ) = −ũ − (i/2)·log(1 − w) vanishes at ũ₀, Φ_s(ũ₀) = (L² + Li₂(w₀))/2, and Φ_s″(ũ₀) = −1 − y₀/2. The coefficients of Li₂ are positive, so Re Li₂(w₀e^{ix}) ≤ Li₂(w₀), and

    Re Φ_s(x + iL) ≤ Φ_s(iL) − x²/2        for all real x.

*Laplace.* The part |x| ≥ 0.1 of the integral is at most C·e^{Φ_s(iL)/t}·e^{−0.005/t}. On |x| ≤ 0.1 Lemma P190 of v190 applies with T = (0, t₀], κ = ½, Ψ(v) = Φ_s(iL + v) − Φ_s(iL), β = 1 + y₀/2: the integral is e^{Φ_s(iL)/t}·(2πt/β)^{1/2}·(Σ_{j<J} c̃_jt^j + O(t^J)). The computation at the end of the proof of Lemma P192 of v190 ("that c_j/c₀ is the c_j(w₀) of the recipe") uses only that ũ₀ is the saddle and w₀ = c·e^{iũ₀}; so c̃_j = c₀·c_j(y₀) with c₀ = e^{iũ₀/2}(1 − w₀)^{−1/2} = (1 − w₀)^{−1/4}. The constant is (2πt)^{−1/2}(2πt/β)^{1/2}c₀ = (1 − w₀)^{−1/4}·((1 − w₀/2)/(1 − w₀))^{−1/2}. ∎

For s = 1: w₀ = 1/φ, L = log φ, the exponent is π²/(20t) and the constant (2/√5)^{1/2}: Lemma P192 (b) of v190.

---

## 2. The recipe (S) for real s

Let s > 0, A ≥ 0, with s < 1 if A = 0, and B real. For μ > 0 put

    Ψ(μ) = μ·log s − Aμ²/2 + π²/6 − Li₂(e^{−μ}),        Ψ′(μ) = log s − Aμ − log(1 − e^{−μ}),        Ψ″(μ) = −A − 1/(e^{μ} − 1) < 0,

Ψ(0) = 0. Ψ′ decreases from +∞ to −∞ (to log s < 0 if A = 0), so Ψ has one maximum, at the point μ\* with X = e^{−μ\*} ∈ (0, 1), 1 − X = s·X^A. Put y = X/(1 − X) and D = A + y = −Ψ″(μ\*).

**Lemma P252 (proved, given Lemmas P190, P191 of v190; classical inputs: Poisson's summation formula, the transformation of η).** (a) For integers m ≥ 0 and h > 0: s^m·Q^{Am²/2+Bm}/(Q; Q)_m ≤ exp(Ψ(hm)/h − B·hm).

(b) For every J ≥ 1, as h → 0+:

    F_s(e^{−h}) = e^{Ψ(μ\*)/h}·X^B·(X + A(1 − X))^{−1/2}·(Σ_{j<J} a_j(A, B; y)·h^j + O(h^J)).

*Proof.* (a) −log(Q; Q)_m = Σ_{j=1}^m ψ(hj) with ψ(v) = −log(1 − e^{−v}), positive and decreasing; so the sum is at most (1/h)∫_0^{hm} ψ(v)dv = (π²/6 − Li₂(e^{−hm}))/h, because (d/dv)Li₂(e^{−v}) = log(1 − e^{−v}).

(b) Write f(m) = s^m·Q^{Am²/2+Bm}·(Q^{m+1}; Q)_∞/(Q; Q)_∞, an entire function of m that is the summand at the integers m ≥ 0. Let δ = μ\*/4 and η = Ψ(μ\*) − max(Ψ(μ\* − δ), Ψ(μ\* + δ)) > 0.

*(i) The terms with |hm − μ\*| ≥ δ.* For hm ≤ μ\* − δ: Ψ increases on [0, μ\*], so by (a) each term is at most e^{|B|μ\*}·e^{Ψ(μ\*−δ)/h}, and there are at most μ\*/h + 1 of them. For hm ≥ μ\* + δ: Ψ is concave, so Ψ(μ) ≤ Ψ(μ\* + δ) − c₁(μ − μ\* − δ) with c₁ = −Ψ′(μ\* + δ) > 0; with m₁ the smallest such m and h ≤ c₁/(2|B| + 1) the term is at most C·e^{Ψ(μ\*+δ)/h}·e^{−(c₁/2)(m−m₁)}. Together these terms are at most C·h^{−1}·e^{(Ψ(μ\*)−η)/h}.

*(ii) The cut.* Let χ be a smooth function with 0 ≤ χ ≤ 1, χ = 1 on [μ\* − δ, μ\* + δ] and χ = 0 outside [μ\*/2, 3μ\*/2]. The terms are positive, so by (i) F_s(e^{−h}) = Σ_{m∈ℤ} f(m)χ(hm) + O(h^{−1}e^{(Ψ(μ\*)−η)/h}). By Poisson's summation formula for a smooth function with compact support (**classical**), Σ_{m∈ℤ} f(m)χ(hm) = Σ_{k∈ℤ} Î_k with Î_k = ∫ f(m)χ(hm)e^{−2πikm}dm.

*(iii) The summand.* Let 𝔑 = {μ: μ\*/4 ≤ Re μ ≤ 7μ\*/4, |Im μ| ≤ μ\*/4} and x = e^{−μ}; on 𝔑: |x| ≤ e^{−μ\*/4} < 1 and |1 − x| ≥ δ₀ = 1 − e^{−μ\*/4}. With (xQ; Q)_∞ = (x; Q)_∞/(1 − x), Lemma P191 of v190 (z = x, τ = h/2) and (Q; Q)_∞ = (2π/h)^{1/2}·e^{−π²/(6h)+h/24}·(Q̃; Q̃)_∞, Q̃ = e^{−4π²/h} (**classical**):

    f(μ/h) = (h/2π)^{1/2}·e^{Ψ(μ)/h}·𝒢(μ, h),
    𝒢(μ, h) = e^{−Bμ}·(1 − x)^{−1/2}·exp(−h/24 − Σ_{k=1}^{K−1} B_{2k}h^{2k−1}·Li_{2−2k}(x)/(2k)! − R_K(x, h/2))/(Q̃; Q̃)_∞,

where Ψ is continued to Re μ > 0. 𝒢 is analytic in μ near 𝔑 (f and Ψ are), |𝒢| ≤ C on 𝔑 for h ≤ h₀, and 𝒢 = Σ_{k<J} 𝔤_k(μ)h^k + O(h^J) uniformly on 𝔑 (K with 2K − 1 ≥ J), with 𝔤_k analytic: products of e^{−Bμ}(1 − x)^{−1/2} with polynomials in the Li_{2−2k}(x). By Cauchy's bounds on discs of the radius μ\*/4: |∂_μⁿ𝒢(μ, h)| ≤ C_n for real μ ∈ [μ\*/2, 3μ\*/2] and h ≤ h₀.

*(iv) k ≠ 0.* Î_k = (2πh)^{−1/2}·∫ 𝒢(μ, h)χ(μ)·e^{p(μ)/h}dμ with p(μ) = Ψ(μ) − 2πikμ. Ψ′ is real, so |p′| ≥ 2π|k|. With 𝖫g = (g/p′)′ and N partial integrations (no boundary terms): ∫ g·e^{p/h}dμ = (−h)^N·∫ 𝖫^Ng·e^{p/h}dμ. By induction 𝖫^Ng is a sum of terms const·g^{(a)}·Ψ^{(b₁)}⋯Ψ^{(b_r)}·(p′)^{−N−r} with a ≤ N, b_i ≥ 2, r ≥ 0; the derivatives of Ψ are bounded on [μ\*/2, 3μ\*/2], so |𝖫^Ng| ≤ C_N·|k|^{−N}·max_{a≤N}|g^{(a)}|. With |e^{p/h}| = e^{Ψ/h} ≤ e^{Ψ(μ\*)/h}, (iii) and N ≥ 2: Σ_{k≠0} |Î_k| ≤ C_N·h^{N−1/2}·e^{Ψ(μ\*)/h}.

*(v) k = 0.* Î₀ = (2πh)^{−1/2}·∫ 𝒢χ·e^{Ψ/h}dμ. The part δ ≤ |μ − μ\*| ≤ 2δ is at most C·h^{−1/2}·e^{(Ψ(μ\*)−η)/h}. On |v| ≤ δ, v = μ − μ\*, Lemma P190 of v190 applies with τ = h, T = (0, h₀], the function Ψ(μ\* + v) − Ψ(μ\*) ≤ −κv² (κ = ½·min(−Ψ″) > 0 on the interval), β = D, and the amplitude 𝒢(μ\* + v, h): the part is e^{Ψ(μ\*)/h}·D^{−1/2}·(Σ_{j<J} c̃_jh^j + O(h^J)), c̃_j the formal Gaussian integral of that lemma. With (i), (ii), (iv) this is the expansion of F_s(e^{−h}).

*(vi) c̃_j = c̃₀·a_j(A, B; y), c̃₀ = X^B(1 − X)^{−1/2}.* Put u = −μ, u₀ = −μ\*, t = u − u₀ = −v, x = e^u = X·e^t. Then Ψ(μ) = −u·log s + Φ(u) with Φ(u) = π²/6 − Li₂(e^u) − Au²/2, and (d/du)^mΦ = −Li_{2−m}(x) for m ≥ 3, so Ψ(μ\* + v) − Ψ(μ\*) + Dv²/2 = Σ_{m≥3} φ_m·t^m/m!. Further e^{−Bμ}(1 − x)^{−1/2} = X^B(1 − X)^{−1/2}·exp(Bt + ½·Σ_{m≥1} Li_{1−m}(X)t^m/m!) (the derivative of −½·log(1 − e^u) is ½·Li₀(e^u)), and Li_{2−2k}(X·e^t) = Σ_m Li_{2−2k−m}(X)·t^m/m!. So the formal integrand of Lemma P190 is c̃₀·e^{S(t,h)}, and the moments ⟨v^{2m}⟩ = (2m − 1)!!(h/D)^m are those of the recipe (the odd ones vanish, so the sign of t does not matter). The constant is c̃₀·D^{−1/2} = X^B·((1 − X)(A + X/(1 − X)))^{−1/2}. ∎

*Check* (script, parts B, C). (b) for A = ½, B = ¼ at y = 2 and y = ½ (s = 0.4082 and 1.1547): the quotient (F_s·e^{−Ψ(μ\*)/h}/constant − Σ_{j<J} a_jh^j)/(a_Jh^J) for J = 1, …, 4 is 1 + r with |r| ≤ 0.11 at h = 0.08, ≤ 0.056 at h = 0.04, ≤ 0.028 at h = 0.02. (a) for four triples (A, B, s) and h = 0.2, 0.05, all m < 12/h (equality at m = 0).

**Lemma P253 (the dictionary; proved).** Let 0 < s ≤ 1, A = ½, B = ¼, and w₀, L, y₀ as in Lemma P251. Then X = 1 − w₀, μ\* = 2L, y = 1/y₀, Ψ(μ\*) = L² + Li₂(w₀), and X^B(X + A(1 − X))^{−1/2} = (1 − w₀)^{1/4}(1 − w₀/2)^{−1/2}. The map s ↦ y₀ is an increasing bijection from (0, 1] to (0, φ].

*Proof.* X = 1 − w₀ solves 1 − X = s·X^{1/2}, which is w₀ = s(1 − w₀)^{1/2}, and the solution in (0, 1) is unique. So μ\* = −log(1 − w₀) = 2L and y = (1 − w₀)/w₀. With log s = log w₀ + L: Ψ(μ\*) = 2L·log w₀ + 2L² − L² + π²/6 − Li₂(1 − w₀), and by Euler's reflection formula Li₂(w) + Li₂(1 − w) = π²/6 − log w·log(1 − w) (**classical**) the last two terms are Li₂(w₀) − 2L·log w₀. The constant: X + (1 − X)/2 = 1 − w₀/2. Finally s² = w₀²/(1 − w₀) increases with w₀, y₀ with w₀, and s = 1 gives w₀ = 1/φ, y₀ = φ. ∎

---

## 3. The theorem

**Theorem 226 (the two recipes agree; proved, given Lemmas P251, P252, P253).** For every j ≥ 0, as rational functions of y₀ with rational coefficients:

    c_j(y₀) = 2^j·a_j(½, ¼; 1/y₀).

In particular a_j = α_j and b_j = β_j for every j ≥ 0.

*Proof.* Let 0 < s ≤ 1. g_s(t) = F_s(e^{−2t}) with A = ½, B = ¼. Lemma P251 and Lemma P252 (b) with h = 2t are two expansions of this function as t → 0+, and by Lemma P253 they have the same exponential and the same constant. So Σ_{j<J} (c_j(y₀) − 2^j·a_j(½, ¼; 1/y₀))·t^j = O(t^J) for every J, and the coefficients are equal, for every y₀ ∈ (0, φ]. Both sides are rational functions of y₀ over ℚ (c_j ∈ ℚ[y₀, (1 + y₀/2)^{−1}], a_j ∈ ℚ[y, (½ + y)^{−1}] with y = 1/y₀); two rational functions that agree at infinitely many points are equal. The only pole of c_j is y₀ = −2, so both sides are regular at the two points of the note. At y₀ = φ: 1/y₀ = (√5 − 1)/2, so a_j = c_j(φ) = 2^j·a_j(½, ¼; (√5 − 1)/2) = α_j. At y₀ = e^{2πi/3}: 1/y₀ = e^{−2πi/3}, so b_j = β_j. ∎

For a_j = α_j the last step is not needed (s = 1 is in the range of both lemmas). For b_j = β_j it is the whole point: at s = i the terms of g_i(t) oscillate and the sum is of the order 1 for real t, so the recipe (S) cannot be justified there by the argument of Lemma P252.

*Check* (script, part A): the identity in exact rational arithmetic for j ≤ 10 at y₀ = ½, 1, 3/2, 2, 5, 1/7, 7/3, −3, −1/3, −5/2 (six of them outside the interval (0, φ] of the proof). In v190 (`recipe.py 20`): at the two points of the note for j ≤ 20.

**Corollary 74 (the case A = 0; proved, given Lemma P252 and Lemma P191 of v190).** Let e_j(s) be defined by Σ_j e_j(s)h^j = exp(Σ_{k≥1} B_{2k}·h^{2k−1}·Li_{2−2k}(s)/(2k)!). Then a_j(0, 0; (1 − s)/s) = e_j(s) for every j, as rational functions of s.

*Proof.* For 0 < s < 1, by Euler F_s(Q) = Σ_m s^m/(Q; Q)_m = 1/(s; Q)_∞, and by Lemma P191 of v190 (z = s, τ = h/2) this is e^{Li₂(s)/h}(1 − s)^{−1/2}(Σ_{j<J} e_j(s)h^j + O(h^J)). In Lemma P252 with A = B = 0: X = 1 − s, y = (1 − s)/s, the constant is (1 − s)^{−1/2}, and Ψ(μ\*) = −log(1 − s)·log s + π²/6 − Li₂(1 − s) = Li₂(s) by the reflection formula. So a_j = e_j on (0, 1), and both are rational functions of s. ∎

This is Observation M85 of v212 for all orders. The plan of v212 §4 (a q-difference equation for the formal series, and a normalisation at w → −∞) is not needed for it. *Check* (script, part D): exact, j ≤ 10, at y = 2, 1/3, 5, 1, 7/2, −4.

**Corollary 75 (the series of the note; proved, given Theorem 226).** (a) Lemma P193 (ii) of v190 holds for every j. (b) In Theorems 197 and 198 of v190, Theorem 221 and Corollary 73 of v210, Theorems 222 and 223 of v211 and Theorems 224 and 225 of v212 the series M and W are the series of the note `docs/odd-even-partitions-note-v4.md`, with its coefficients α_j and β_j to every order. In particular (Theorem 225) OE(n) = M_{⌊0.5162√n⌋}(n) + (−1)ⁿ·W_{⌊√n/4⌋}(n) + O(e^{0.994√n}) is a statement about the two series of the note. (c) The formal expansions of v45 on the radius at q = 1 and q = −1 are asymptotic expansions to every order: Corollary 50 of v190 with α_j, β_j.

---

## 4. The duality and the parity of the coefficients

**Lemma P254 (the duality of the formal recipe; proved).** For all A, B, y with A + y ≠ 0 and every j ≥ 0:

    a_j(1 − A, ½ − B; −1 − y) = (−1)^j·a_j(A, B; y).

*Proof.* Let ι(y) = −1 − y. *The polynomials.* y(1 + y) is invariant under ι, and (p∘ι)′ = −p′∘ι; so p_{n+1}∘ι = −(y(1 + y)·(p_n∘ι)′). With p₁ = y(1 + y): p_n∘ι = (−1)^{n+1}·p_n for n ≥ 1, and p₀∘ι = −1 − p₀. (This is Li_{−n}(1/x) = (−1)^{n+1}Li_{−n}(x), **classical**.)

*The series.* Write S(t, h; A, B, y). Claim: S(−t, −h; 1 − A, ½ − B, ι(y)) = S(t, h; A, B, y). Term by term: (1/h)·φ_m·t^m with φ_m = −p_{m−2}, m ≥ 3, gets the signs (−1)·(−1)^{m−1}·(−1)^m = 1. For m ≥ 2, ℓ_m·t^m = ½p_{m−1}·t^m gets (−1)^m·(−1)^m = 1. The linear term (B + y/2)·t becomes (½ − B + (−1 − y)/2)·(−t) = (B + y/2)·t. The terms h^{2k−1}·p_{2k+m−2}·t^m with 2k + m − 2 ≥ 1 get (−1)·(−1)^{2k+m−1}·(−1)^m = 1. There remain −h/24 and the term with k = 1, m = 0, which is −(h/12)·y; together they become h/24 + (h/12)(−1 − y) = −h/24 − (h/12)·y.

*The moments.* D′ = 1 − A + ι(y) = −D. The recipe for (1 − A, ½ − B, ι(y)) is the coefficient of h^j in ⟨e^{S(−t,−h;A,B,y)}⟩ with ⟨t^{2m}⟩ = (2m − 1)!!·(h/D′)^m = (2m − 1)!!·((−h)/D)^m. The odd moments vanish, so t ↦ −t changes nothing, and the result is the series Σ_j a_j(A, B; y)·h^j with −h in the place of h. ∎

**Corollary 76 (the parity; proved, given Lemma P254 and Theorem 226).** a_j(½, ¼; −1 − y) = (−1)^j·a_j(½, ¼; y), and c_j(−y₀/(1 + y₀)) = (−1)^j·c_j(y₀). For every j: α_j = a_j ∈ ℚ for even j and ∈ ℚ·√5 for odd j; β_j = b_j ∈ ℚ for even j and ∈ ℚ·√−3 for odd j.

*Proof.* The pair (½, ¼) is fixed by (A, B) ↦ (1 − A, ½ − B). With y = 1/y₀: −1 − y = −(1 + y₀)/y₀. For y = (√5 − 1)/2 the number −1 − y = −(√5 + 1)/2 is the conjugate of y in ℚ(√5), and a_j(½, ¼; ·) has rational coefficients; so the conjugate of a_j(½, ¼; y) is (−1)^j times itself. The same with y = e^{−2πi/3} = (−1 − √−3)/2 and −1 − y = (−1 + √−3)/2. ∎

So β_j is real for even j and purely imaginary for odd j. At q = 1 the statement in the form S^σ(w) = S(−w) was found numerically in v50 §4 (40 coefficients). With it the large-order relation of v48 §5 becomes a relation of each series with itself (v214, Observation M86). *Check* (script, part E): Lemma P254 exactly for j ≤ 8, (A, B) = (½, ¼), (2, 0), (1, 1/3), (1/3, −2), (0, 0), (5/2, 7/4) and y = 2, 1/3, −5/3, 4/7; the parity for j ≤ 12 at the two points (for j ≤ 20 in v190).

**Remark (interpretation).** The duality is q ↦ 1/q: (Q^{−1}; Q^{−1})_m = (−1)^m·Q^{−m(m+1)/2}·(Q; Q)_m gives, term by term, F_s^{(A,B)}(1/Q) = F_{−s}^{(1−A,½−B)}(Q), and at the saddle x ↦ 1/x is y ↦ −1 − y. For A = ½, B = ¼: g_s(−τ) = g_{−s}(τ) as series. The lemma does not use this: h ↦ −h has no meaning for the functions (they live in |Q| < 1), only for the formal series, and the proof is an identity of formal series. In the variable w₀ of the recipe (R) the map is w₀ ↦ w₀/(w₀ − 1), the map of Landen's formula for Li₂.

---

## 5. Numerics

| quantity | value | where |
|---|---|---|
| Theorem 226, exact, j ≤ 10, ten rational y₀ | equal | part A |
| the same at the two points of the note, j ≤ 20 | equal | v190, `recipe.py 20` |
| c₁, c₂ at y₀ = ½ (s² = 1/6) | −19/600, 25997/3600000 | part A |
| c₁, c₂ at y₀ = −1/3 (the other root for s² = 1/6) | 19/600, 25997/3600000 | part A; Corollary 76 |
| Lemma P252 (b), A = ½, B = ¼, y = 2: quotients for J = 1, …, 4 at h = 0.02 | 0.99772, 1.00065, 0.97203, 0.98821 | part B |
| the same, y = ½ | 0.99615, 0.99552, 0.99244, 0.99038 | part B |
| Lemma P252 (a): largest value of log(term) − bound | 0 (at m = 0) | part C |
| Corollary 74, exact, j ≤ 10, six points | equal | part D |
| Lemma P254, exact, j ≤ 8, 24 cases | equal | part E |
| parity of α_j, β_j, j ≤ 12 | holds | part E |

---

## 6. Remarks

1. **Why the detour through real s.** The coefficients at q = −1 belong to the complex saddle y₀ = e^{2πi/3}; the recipe (S) there is a formal Gaussian integral over a sum whose terms do not have a largest one. The recipe (R) had been proved there (Lemma P192 (a) of v190) because Lemma P184 turns the sum into an integral exactly. The comparison of the two is made where both are easy, at real s, and carried to q = −1 by the fact that everything is a rational function of the saddle point.

2. **Literature.** Lemma P252 for s = 1 and A > 0 is the asymptotic expansion of a Nahm sum of the rank 1 at q → 1: Zagier, "The dilogarithm function" (2007), and Garoufalidis–Zagier, "Asymptotics of Nahm sums at roots of unity" (Ramanujan J. 55, 2021) (**from memory**; not opened in this session and not compared; their method for other roots of unity is a different one). The Laplace method for sums with Poisson's formula is standard. I do not claim Lemma P252, Corollary 74 or Lemma P254 as new; what is new here is their use for the two series of the note.

3. **What did not work, or was not used.**

| what | test and outcome | what it means |
|---|---|---|
| justify the recipe (S) directly at s = i (Abel–Plana, or Poisson's formula, for Σ iᵐ·(…)) | no computation made; for real t the sum is of the order 1 and the terms of the order e^{c/t}, so every term of a summation formula has to be controlled to the relative size e^{−c/t}; at complex τ in the sector the endpoint m = 0 enters | given up for the comparison at real s |
| the plan of v212 §4: q-difference equation for the formal series, quotient independent of w, normalisation at w → −∞ | steps (1), (2) are formal identities; step (3) needs the formal series in a limit where the saddle leaves the region of Lemma P191; not carried out | not needed: Corollary 74 follows from Lemma P252 |
| the parity from true asymptotics at −s (the other root w₀ < 0) | on the line Im ũ = L the bound Re Li₂(w₀e^{ix}) − Li₂(w₀) ≤ x²·r/(2(1 − r)), r = \|w₀\|, keeps the Gaussian only for r < 2/3; and the relation between s and −s is τ ↦ −τ, which leaves the disc | replaced by the formal identity of Lemma P254 |

---

## 7. Open

1. For the second instance: the proof of Lemma P252 (steps (i), (iv) and the uniformity in (iii)); that the recipe (S) as written in the notation paragraph is what `formal.py` computes (step (vi) and the weights in the code: s^i·t^j with s = √h); Lemma P253; the sign count in Lemma P254.
2. The clause on optimal truncation in Conjecture 1 (cuts at the smallest terms, near 5.6√n for M), a smaller exponent than 0.994, the true rates of α_j, β_j; Conjectures 2 and 3 of the note. As in v212 §6.
3. An expansion of g_s(τ) at complex s with |s| = 1 other than 1 and i (other roots of unity in the nome): the recipe (S) with the saddle y = 1/y₀(s) is now known to give the coefficients of Lemma P192-type expansions wherever the proof of that lemma goes through; not looked at.

---

## Scripts

`psi_star/v213/recipes.py` with `run_log.txt` (6 checks, 18 seconds; mpmath; imports `../v190/recipe.py` and `../v45/formal.py`); `psi_star/v213/README.md`.
