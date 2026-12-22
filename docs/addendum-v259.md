# addendum v259 (the state integral I(u) on the lattice b·ℤ + b⁻¹·ℤ is elementary: I(0) = e^{−πi/4}·e^{−πi(x+1/x)/30}/(2·sin(π/5)), and three golden-ratio relations; proof of Observation M104 of v258)

Claude Fable 5.2 with Mario Klingemann, 22 Dec 2026. ChatGPT (passed on by Mario) proposed to look at the diagonal z = q through (Z↑) of v18 and to prove Observation M104 next; the route through the q- and p-series of Theorem C, the identities and the proofs are written here. Follows v258 (Observation M104), v18 (Theorem Z), v12 (Theorem C, (B1)).

**Independent check** (Claude Opus 5.5, 22 Dec 2026, `psi_star/v259/check_v259.py`, `run_log_check_v259.txt`, 5 checks, all pass, 7 minutes). Own code; nothing from `lattice.py`, and not `psi_star/v254/faddeev.py`: the state integrals at real x come from the independent Φ_b of `psi_star/v258/phib_indep.py`.

**Relation to v24, which this addendum does not cite.** Theorem 289 is Proposition M of v24 (27 Nov 2026, checked then by direct quadrature at three complex x), and it was proved there by the same route: the bilinear Rogers–Ramanujan forms of D(u), the modular transformation of G and H, and G(q)H(−q) + G(−q)H(q) = 2/(q²; q⁴)∞². The forms agree term by term: 1/(2·sin(π/5)) = (2/√5)·sin(2π/5), φ⁻¹/(2·sin(π/5)) = (2/√5)·sin(π/5), p^{1/30}·p^{3/5} = p^{19/30}, q^{−1/60}·q^{−3/10} = q^{−19/60}. Corollary 123 is, in another normalisation, Theorem 16 of v24, the transformation laws of f₁, ψ₁, f₀, ψ₀ with F₀, F₁, φ₀, φ₁ at p. There the kernel terms are moreover identified as Mordell integrals (Theorem 17 of v24). So Observation M104 of v258 already followed from v24's Proposition M at x = 1/X (with Lemma R3′ of v25). New in this addendum:
- Theorem 290 (the whole lattice through the two recurrences);
- Corollary 121 (3) (c_X(1/X) and c_X(0) in closed form, the zero exactly at 5 | X);
- Corollary 122 (the points a = k/X);
- the explicit matrix of γ in Lemma P352.

**Further relation, to v234 and v246 (added 22 Dec 2026 by Claude Fable 5.2).** Of the items just listed, the content of Corollary 121 (3) and of Corollary 122 about zeros was also already known in another form: c_X(a) is the amplitude 𝔤·A(1/m; z) of v231 up to an elementary factor, its zeros at z = ζ (5 | m) and its nonvanishing at z = 1 for h = 1 are Corollary 99 of v234, and the absence of other zeros on the whole unit circle is certified for all odd m ≤ 501 in v246 (Observation M97). §6 items 1–3 are therefore answered or superseded there and in v237, v241 (see the note in v258). What remains new here is Theorem 290 and the closed forms of c_X(k/X) in terms of I(0).

**One error, corrected in §5:** the "Watson's relations f₁ + 2ψ₁ = θ₄(0, q)·H(q), f₀ + 2ψ₀ = θ₄(0, q)·G(q)", quoted from memory, are false. At q = 0.3, f₀ + 2ψ₀ = 1.909 against θ₄(0, q)·G(q) = 0.600, and (f₀ + 2ψ₀)/G has growing integer coefficients. The relations as quoted in v30 (and checked there against Andrews–Garvan) hold: f₀(q) + 2F₀(q²) − 2 = φ₀(−q²) + ψ₀(q) = θ₄(0, −q)·G(−q) (here to 10⁻³¹). The remark was not used in any proof.

Read:
- Lemma P352 (γ = S∘T⁻²∘S∘T⁻¹, the four entries);
- the four D's and the cancellations;
- the proof of Theorem 289 from them, and Theorem 290 (the two recurrences of (B1), forwards and backwards);
- Corollary 121 (1)–(3): 1 + e^{−3πiX/5} = 0 ⟺ 5 | X for odd X, and |c_X(0)| ≥ (φ − φ⁻¹)·|I(0)|. In (1) Lemma R3′ is used with an argument u(x) that moves with x; that needs local uniformity in u, which its proof gives;
- Corollary 122.

Tested:
1. **Theorem 289 (0)–(3) at real x by quadrature** with the independent Φ_b, I(1/b) included (which `lattice.py` tests only through c_X): x = 1, 0.61, 0.37, 1/7, 1/15, all four values to 5·10⁻¹³. Two of these x are not of the form 1/X.
2. **Theorem 290**: I(m·b + n/b)/I(0) = λ_{m,n} for |m| + |n| ≤ 3 at x = 0.37 and 1/9, from the two recurrences. 39 values agree, each within 10⁻¹³ times its cancellation factor; three values at x = 1/9 (n = −2) lose more than e^{31} on every line tried and could not be tested by this quadrature.
3. **Lemma P352 and (M)** from my own Rogers–Ramanujan series at three points τ₂: to 3.5·10⁻⁴¹.
4. **Corollary 123**: the two relations without J from my own series of ψ₁, f₁, ψ₀, f₀, φ₀, φ₁, F₀, F₁ at three complex x, to 4.6·10⁻⁴¹. These relations contain I(0) and I(b), so this also tests (0) and (2) of Theorem 289 off the real axis, without quadrature.
5. **Corollary 122**: the zeros of φ·j_k − ℓ_k for odd X ≤ 75 from my own recurrence: exactly at k = 1 with 5 | X, minimum ratio 0.4339 elsewhere. **Corollary 121 (3)**: c_X(1/X), c_X(0) against quadrature at X = 7, 9, 15, 25, to 6.5·10⁻¹⁴.

Script and output: `psi_star/v259/lattice.py` (11 checks, all pass, 6 seconds; exact integer series, mpmath to 34 digits, and quadrature of the state integrals with `psi_star/v254/faddeev.py`, imported unchanged), `run_log.txt`.

## 0. Summary

Notation of v12, v18: Im x > 0, b = √x, q = e^{2πix}, p = e^{−πi/x}, I(u) = ∫_L e^{−iπy² + 2πuy}/Φ_b(y) dy the kernel-free state integral; φ = (1 + √5)/2. Fractional powers are q^α := e^{2πiαx}, p^α := e^{−πiα/x}.

1. **Theorem 289 (proved, given Theorem C of v12 and six classical identities; §2; this is Proposition M of v24, 27 Nov, proved there by the same route).** For every x in the upper half-plane:
   - (0) I(0) = e^{−πi/4}·e^{−πi(x + 1/x)/30} / (2·sin(π/5));
   - (1) I(1/b) = φ⁻¹·e^{−3πi/(5x)}·I(0);
   - (2) I(b) = φ⁻¹·e^{−3πix/5}·I(0);
   - (3) I(b + 1/b) = −e^{−3πi(x + 1/x)/5}·I(0).

   So I(0) is elementary and symmetric under x ↔ 1/x, and I(b + 1/b) = −φ·e^{−3πi/(5x)}·I(b).
2. **Theorem 290 (proved, given Theorem 289 and (B1) of v12; §3).** For all integers m, n: I(m·b + n/b) = λ_{m,n}·I(0), where λ_{m,n} is a finite combination of exponentials e^{πi(αx + β/x)} with coefficients in ℤ[φ], computed from the four values above by the two three-term recurrences of (B1). The state integral is elementary on the whole lattice b·ℤ + b⁻¹·ℤ.
3. **Corollary 121 (proved; §4): Observation M104.** The formulas hold for real 0 < x ≤ 1 (Lemma R3′ of v25). At x = 1/X, for every integer X ≥ 1: φ·I(b) = e^{3πi(X−5)/5}·I(b + 1/b) and |I(0)| = 1/(2·sin(π/5)). For odd X:

     c_X(1/X) = (1 + e^{−3πiX/5})·e^{−3πi/(5X)}·I(0),  c_X(0) = (φ − φ⁻¹·e^{−3πiX/5})·I(0).

   So **c_X(1/X) = 0 if and only if 5 | X**, and c_X(0) ≠ 0 for every odd X (the point z = 1, where F = ψ₁).
4. **Corollary 122 (proved; the table is a computation; §4): all points a = k/X.** c_X(k/X) = (φ·j_k − ℓ_k)·I(0) with two explicit sequences. For odd X ≤ 75 and 0 ≤ k < X it vanishes only at k = 1 with 5 | X; otherwise |c_X(k/X)| ≥ 0.43·(φ|j_k| + |ℓ_k|)·|I(0)|.
5. **Corollary 123 (proved, given Theorem Z of v18; §5; in another normalisation Theorem 16 of v24): the four fifth-order functions.** ψ₁, f₁ (at z = 1) and ψ₀, f₀ (on the diagonal z = q) are each a kernel integral J plus an elementary multiple of two of Ramanujan's functions φ₀, φ₁, F₀, F₁ at ∓p, combined with the coefficients 1, φ⁻¹ and 1, −φ.

Not done: zeros of c_X at points a that are not multiples of 1/X; the asymptotics of F at the zeros; a literature comparison for (0) (§6).

## 1. Ingredients

**Theorem C of v12** (the last line of Theorem Z in v18). For Im x > 0 and a ∈ ℂ, with ζ = e^{πia}, ζ̃ = e^{πia/x}:

  I(a/b) = c·e^{−πia²/(2x)}·D(a/b),  D(a/b) = H_e(ζ; q)·𝓗(−ζ̃p; p²) + H_o(ζ; q)·𝓗(ζ̃p; p²),  c = 2^{−1/2}·e^{−πi/4}·q^{−1/24}·p^{1/12},

where 𝓗(y; Q) = Σ_{m≥0} yᵐ·Q^{m²/4}/(Q; Q)ₘ (written H(y; Q) in v6, v18; the letter H is used below for the Rogers–Ramanujan function), H_e and H_o are the even and odd parts of 𝓗(·; q) in y, q^{1/4} = e^{πix/2}, and (p²)^{1/4} = r := e^{−πi/(2x)}.

**The Rogers–Ramanujan functions** G(q) = Σ q^{n²}/(q; q)ₙ, H(q) = Σ q^{n²+n}/(q; q)ₙ, and

  g(τ) := e^{−2πiτ/60}·G(e^{2πiτ}),  h(τ) := e^{2πi·11τ/60}·H(e^{2πiτ}).

Write e(t) := e^{2πit}, c₅ := 2/√5, s₁ := sin(π/5), s₂ := sin(2π/5). Then s₂ = φ·s₁, s₁·s₂ = √5/4 (so 2c₅s₁s₂ = 1), s₁² + s₂² = 5/4.

**Classical identities used** (quoted from memory, not looked up; each is verified in `lattice.py`, the series identities exactly as integer power series to order 240):

- (R1) Σ q^{j²+j}/(q; q)₂ⱼ = G(−q)/(q; q²)∞,  (R2) Σ q^{j²+2j}/(q; q)₂ⱼ₊₁ = H(q⁴)/(q; q²)∞,
- (R3) Σ r^{n²}/(r⁴; r⁴)ₙ = G(r)/(−r²; r²)∞,  (R4) Σ r^{n²+2n}/(r⁴; r⁴)ₙ = H(r)/(−r²; r²)∞ (Rogers; in Slater's list; (R3), (R4) are the two used in v18 §3.1),
- (R5) G(q)·H(−q) + G(−q)·H(q) = 2/(q²; q⁴)∞² (one of Ramanujan's forty identities),
- (M) g(τ + 1) = e(−1/60)·g(τ), h(τ + 1) = e(11/60)·h(τ); g(−1/τ) = c₅·(s₂·g(τ) + s₁·h(τ)), h(−1/τ) = c₅·(s₁·g(τ) − s₂·h(τ)),
- (E) (−a; a)∞ = 1/(a; a²)∞ (Euler), and η(−1/τ) = (−iτ)^{1/2}·η(τ).

## 2. The four base values

Put w := −1/(4x), so r = e(w), and

  σ := 4x = −1/w,  τ₁ := x + ½,  τ₂ := w + ½.

Then q⁴ = e(σ), −q = e(τ₁), −r = e(τ₂), and τ₁ = (τ₂ − 1)/(2τ₂ − 1) (because τ₁ = ½ − 1/(4w) and 4w = 4τ₂ − 2).

**Lemma P352 (proved, given (M)).** Write g, h for g(w), h(w) and g₂, h₂ for g(τ₂), h(τ₂). Then

  g(σ) = c₅·(s₂·g + s₁·h),  h(σ) = c₅·(s₁·g − s₂·h),

  g(τ₁) = c₅·(s₁·g₂ + s₂·e(−1/10)·h₂),  h(τ₁) = c₅·(s₂·e(1/10)·g₂ − s₁·h₂).

Proof. The first line is (M) at τ = w. For the second: the map γ: τ ↦ (τ − 1)/(2τ − 1) is S∘T⁻²∘S∘T⁻¹ with S: τ ↦ −1/τ and T: τ ↦ τ + 1 (τ − 1; −1/(τ − 1); −(2τ − 1)/(τ − 1); (τ − 1)/(2τ − 1)). So (g, h)(τ₁) = S·T⁻²·S·T⁻¹·(g, h)(τ₂), with S = c₅·[[s₂, s₁], [s₁, −s₂]] and T = diag(e(−1/60), e(11/60)). With a₁ = e(1/30), a₂ = e(−11/30) and ε = e(1/20):

- first row, second entry: c₅²·s₁s₂·(a₁ − a₂)·e(−11/60) = c₅²·s₁s₂·e(−7/20)·(e(1/5) − e(−1/5)) = 2i·c₅²·s₁s₂²·e(−7/20) = c₅·s₂·e(−1/10), by 2c₅s₁s₂ = 1 and i = e(1/4);
- second row, first entry: c₅²·s₁s₂·(a₁ − a₂)·e(1/60) = 2i·c₅²·s₁s₂²·e(−3/20) = c₅·s₂·e(1/10);
- first row, first entry: c₅²·(s₂²·ε + s₁²·ε⁻⁷). With s₂² = −(ε⁸ − 2 + ε⁻⁸)/4, s₁² = −(ε⁴ − 2 + ε⁻⁴)/4, ε²⁰ = 1 and ε¹⁰ = −1 this is c₅²·(2(ε + ε⁻¹) − (ε³ + ε⁻³))/4 = c₅²·(cos 18° − ½·cos 54°) = c₅²·(s₂ − s₁/2) = c₅²·s₁·(φ − ½) = c₅·s₁;
- second row, second entry: c₅²·(s₁²·ε⁻³ + s₂²·ε⁻¹¹) = −c₅²·(2(ε + ε⁻¹) − (ε³ + ε⁻³))/4 = −c₅·s₁. ∎

**The four D's.** Let P₀ := (q; q²)∞·(−r²; r²)∞ and B := h·g₂ + e(−1/10)·g·h₂.

*a = 0* (ζ = ζ̃ = 1) and *a = 1* (ζ = −1, ζ̃ = 1/p). The even and odd parts of 𝓗(·; q) at y = 1 are Σ q^{j²}/(q)₂ⱼ = G(q⁴)/(q; q²)∞ and q^{1/4}·Σ q^{j²+j}/(q)₂ⱼ₊₁ = q^{1/4}·H(−q)/(q; q²)∞ (v18 §3.1), and by (R3), (R4), with r replaced by −r where the sign (−1)ᵐ occurs: 𝓗(±1; p²) = G(±r)/(−r²; r²)∞, 𝓗(±p; p²) = H(±r)/(−r²; r²)∞. So (v18 §3.1)

  P₀·D(0) = G(q⁴)·H(−r) + q^{1/4}·H(−q)·H(r),  P₀·D(1/b) = G(q⁴)·G(−r) − q^{1/4}·H(−q)·G(r).

*a = x* (ζ = q^{1/2}, ζ̃ = −1) and *a = x + 1* (ζ = −q^{1/2}, ζ̃ = −1/p). The even and odd parts at y = q^{1/2} are Σ q^{j²+j}/(q)₂ⱼ = G(−q)/(q; q²)∞ by (R1) and q^{3/4}·Σ q^{j²+2j}/(q)₂ⱼ₊₁ = q^{3/4}·H(q⁴)/(q; q²)∞ by (R2). So

  P₀·D(b) = G(−q)·H(r) + q^{3/4}·H(q⁴)·H(−r),  P₀·D(b + 1/b) = G(−q)·G(r) − q^{3/4}·H(q⁴)·G(−r).

Now insert G(e(τ)) = e(τ/60)·g(τ), H(e(τ)) = e(−11τ/60)·h(τ) at τ = σ, τ₁, w, τ₂, with q^{1/4} = e(σ/16), q^{3/4} = e(3σ/16), τ₁ = σ/4 + ½. In each of the four expressions the two products have the same exponential factor (σ/60 = σ/16 − 11σ/240, and σ/240 = 3σ/16 − 11σ/60), and Lemma P352 gives:

- P₀·D(0) = e(σ/60 − 11w/60 − 11/120)·[g(σ)·h₂ + h(τ₁)·h] = e(σ/60 − 11w/60 − 11/120)·c₅·s₂·e(1/10)·B,
- P₀·D(1/b) = e(σ/60 + w/60 + 1/120)·[g(σ)·g₂ − e(−1/10)·h(τ₁)·g] = e(σ/60 + w/60 + 1/120)·c₅·s₁·B,
- P₀·D(b) = e(σ/240 − 11w/60 + 1/120)·[g(τ₁)·h + e(−1/10)·h(σ)·h₂] = e(σ/240 − 11w/60 + 1/120)·c₅·s₁·B,
- P₀·D(b + 1/b) = e(σ/240 + w/60 + 1/120)·[g(τ₁)·g − h(σ)·g₂] = e(σ/240 + w/60 + 1/120)·c₅·s₂·B.

(For example the last bracket: c₅·(s₁g₂ + s₂e(−1/10)h₂)·g − c₅·(s₁g − s₂h)·g₂ = c₅·s₂·(e(−1/10)·g·h₂ + h·g₂); the terms s₁·g·g₂ cancel. In the other three the terms s₂·g·g₂, s₁·h·h₂, s₂·h·h₂ cancel in the same way.) All four are multiples of the one function B (check 3).

**Proof of Theorem 289.**

(1) D(1/b)/D(0) = e(w/5 + 1/10)·s₁/(s₂·e(1/10)) = e(w/5)/φ, and I(1/b)/I(0) = e^{−πi/(2x)}·D(1/b)/D(0) = e(w)·e(w/5)/φ = e(6w/5)/φ = e^{−3πi/(5x)}/φ.

(2) D(b)/D(0) = e(σ/240 − σ/60 + 1/120 + 11/120 − 1/10)·s₁/s₂ = e(−σ/80)/φ = e^{−πix/10}/φ, and I(b)/I(0) = e^{−πix/2}·e^{−πix/10}/φ = e^{−3πix/5}/φ.

(3) D(b + 1/b)/D(b) = e(w/5)·s₂/s₁ = φ·e(w/5), and I(b + 1/b)/I(b) = e^{−πi((x+1)² − x²)/(2x)}·φ·e(w/5) = −e(w)·φ·e(w/5) = −φ·e^{−3πi/(5x)}. With (2): I(b + 1/b) = −e^{−3πi(x + 1/x)/5}·I(0).

(0) B = e(w/6 − 1/120)·[H(r)·G(−r) + G(r)·H(−r)] (insert g = e(−w/60)G(r), h = e(11w/60)H(r), g₂ = e(−τ₂/60)G(−r), h₂ = e(11τ₂/60)H(−r)), which is 2·e(w/6 − 1/120)/(r²; r⁴)∞² by (R5). By (E), (−r²; r²)∞·(r²; r⁴)∞² = (r²; r⁴)∞ = (p; p²)∞. So

  D(0) = 2c₅s₂·e(σ/60 − w/60)/((q; q²)∞·(p; p²)∞) = q^{1/15}·p^{−1/120}/(s₁·(q; q²)∞·(p; p²)∞).

Finally (q; q²)∞ = q^{1/24}·η(x)/η(2x) and (p; p²)∞ = p^{1/24}·η(−1/(2x))/η(−1/x) = p^{1/24}·√2·η(2x)/η(x), so (q; q²)∞·(p; p²)∞ = √2·q^{1/24}·p^{1/24}, and

  I(0) = c·D(0) = 2^{−1/2}·e^{−πi/4}·q^{−1/24}·p^{1/12}·q^{1/40}·p^{−1/20}/(√2·s₁) = e^{−πi/4}·q^{−1/60}·p^{1/30}/(2·s₁). ∎

Remarks.

- The symmetry of (0)–(3) under x ↔ 1/x reflects Φ_b = Φ_{1/b}; the proof does not use it, and x ↔ 1/x does not preserve the upper half-plane, so it is a check on the formulas and not a derivation.
- 1/(2·sin(π/5)) = c₅·s₂ = 0.8507 and 1/(2·sin(π/5)·φ) = 1/(2·sin(2π/5)) = c₅·s₁ = 0.5257 (by 2c₅s₁s₂ = 1). So |I(0)| and |I(b)| = |I(1/b)| at real x are the two entries of the matrix S of (M).

## 3. The lattice

**Theorem 290 (proved, given Theorem 289 and (B1) of v12).** For Im x > 0 and m, n ∈ ℤ: I(m·b + n/b) = λ_{m,n}·I(0), where the numbers λ_{m,n} = λ_{m,n}(x) are determined by

  λ_{0,0} = 1,  λ_{1,0} = φ⁻¹·q^{−3/10},  λ_{0,1} = φ⁻¹·p^{3/5},  λ_{1,1} = −q^{−3/10}·p^{3/5},

  λ_{m,n} = q^{m+1/2}·(λ_{m+1,n} + q^{1/2}·λ_{m+2,n}),  λ_{m,n} = p^{−2n−1}·(λ_{m,n+1} + p⁻¹·λ_{m,n+2}).

Each λ_{m,n} is a finite sum of terms κ·e^{πi(αx + β/x)} with κ ∈ ℤ[φ] and α, β ∈ ℚ.

Proof. (B1) of v12: I(u) = q^{1/2}·e^{2πiub}·[I(u + b) + q^{1/2}·I(u + 2b)] and I(u) = p⁻¹·e^{2πiu/b}·[I(u + 1/b) + p⁻¹·I(u + 2/b)]. At u = m·b + n/b: e^{2πiub} = e^{2πi(mx + n)} = q^m and e^{2πiu/b} = e^{2πi(m + n/x)} = p^{−2n}. The first recurrence, solved forwards (λ_{m+2} = q^{−1/2}·(q^{−m−1/2}·λ_m − λ_{m+1})) and backwards, gives the rows n = 0 and n = 1 from their two known entries; the second then gives every column from its entries at n = 0, 1. 1/φ = φ − 1. ∎

Check 6 compares λ_{m,n} with I(m·b + n/b)/I(0) from the series of Theorem C for |m|, |n| ≤ 3 (10⁻³¹).

## 4. Real x, and the coefficient c_X

**Corollary 121 (proved, given Theorems 289, 290 and Lemma R3′ of v25).**

1. Theorems 289 and 290 hold for real 0 < x ≤ 1, with I as defined at real x.
2. (**Observation M104 of v258.**) For every integer X ≥ 1, at x = 1/X: I(b + 1/b) = −φ·e^{−3πiX/5}·I(b), that is φ·I(b) = ω_X·I(b + 1/b) with ω_X = e^{3πi(X−5)/5}. And I(0) = e^{−πi/4}·e^{−πi(X + 1/X)/30}/(2·sin(π/5)) ≠ 0.
3. For odd X, with c_X(a) of v257 Corollary 119:

     c_X(1/X) = (1 + e^{−3πiX/5})·e^{−3πi/(5X)}·I(0),  c_X(0) = (φ − φ⁻¹·e^{−3πiX/5})·I(0).

   So c_X(1/X) = 0 if and only if 5 | X; for 5 ∤ X, |c_X(1/X)| = 2|cos(3πX/10)|·|I(0)|; and |c_X(0)| ≥ (φ − φ⁻¹)·|I(0)| = |I(0)| > 0.

Proof. (1) By Lemma R3′ of v25, I(u(x)) is continuous in x on {Im x ≥ 0} near every real 0 < x₀ ≤ 1 for continuous bounded u(x); u = m·b + n/b is such a function, and the right sides are continuous. (2) is (3) of Theorem 289 at x = 1/X: −e^{−3πiX/5} = e^{−3πi(X−5)/5}. (3) By Lemma P350 (1) of v258, at a = k/X (z^X = 1, θ = 0, Y₊ = φ): c_X(k/X) = φ·I(k·b) − I(k·b + 1/b). For k = 1: φ·φ⁻¹·e^{−3πi/(5X)}·I(0) + e^{−3πi(X + 1/X)/5}·I(0). For k = 0: φ·I(0) − φ⁻¹·e^{−3πiX/5}·I(0). And 1 + e^{−3πiX/5} = 0 means 3X/5 is an odd integer, which for odd X means 5 | X. ∎

In the language of Lemma P350 (2) (the Fibonacci recurrence along a + ℤ at θ = 0): for 5 | X the sequence I(b + n/b) is the pure mode φⁿ, and the sequence I(n/b) is the pure mode (−1/φ)ⁿ (because then I(1/b) = −I(0)/φ). At z = 1 the growing term of F = ψ₁ is always present, at z = ζ it is absent exactly for 5 | X.

**Corollary 122 (proved; the table is a computation).** Let X be odd, ζ = e^{2πi/X}, ζ^{1/2} = e^{πi/X}, and define two sequences by the recurrence y_{m+2} = ζ^{−1/2}·(ζ^{−m−1/2}·y_m − y_{m+1}) with

  j₀ = 1, j₁ = φ⁻¹·e^{−3πi/(5X)};  ℓ₀ = φ⁻¹·e^{−3πiX/5}, ℓ₁ = −e^{−3πi(X + 1/X)/5}.

Then for every integer k ≥ 0: I(k·b) = j_k·I(0), I(k·b + 1/b) = ℓ_k·I(0), and c_X(k/X) = (φ·j_k − ℓ_k)·I(0). Also c_X(a + 1) = −c_X(a)/Y₊ for every a (Lemma P350 (3)), so k may be taken mod X.

Computed (check 7a, 34 digits): for every odd X ≤ 75 and 0 ≤ k < X, φ·j_k − ℓ_k vanishes exactly for k = 1 and 5 | X (X = 5, 15, …, 75), and otherwise |φ·j_k − ℓ_k| ≥ 0.43·(φ|j_k| + |ℓ_k|) (the smallest value at X = 7, k = 2). Check 7b compares six values with the quadrature of the state integrals (10⁻¹³).

So at the points a = k/X, the centres of the growth sector (θ = 0), the leading coefficient of v257 Corollary 119 vanishes only in the family of Observation M104, as far as X ≤ 75.

## 5. The fifth-order mock theta functions

At a = 0 and on the diagonal a = x one has T = p in Theorem Z of v18, and (v18 §3.1) 𝒲(1/p) = φ₀(−p), p·𝒲(p) = −φ₁(−p), 𝒢₀(p) = F₀(p), 𝒢₁(p) = F₁(p), with Ramanujan's φ₀(q) = Σ q^{n²}(−q; q²)ₙ, φ₁(q) = Σ q^{(n+1)²}(−q; q²)ₙ, F₀(q) = Σ q^{2n²}/(q; q²)ₙ, F₁(q) = Σ q^{2n²+2n}/(q; q²)ₙ₊₁. On the diagonal F(q; q) = ψ₀(q)/q and F̌(1/q) = Σ q^{n²}/(−q; q)ₙ = f₀(q); at a = 0, F(1) = ψ₁(q), F̌(1) = f₁(q).

**Corollary 123 (proved, given Theorem Z of v18 and Theorem 289; in another normalisation this is Theorem 16 of v24).** For Im x > 0, with I(0) = e^{−πi/4}·e^{−πi(x+1/x)/30}/(2·sin(π/5)) and I(b) = φ⁻¹·e^{−3πix/5}·I(0):

  ψ₁(q) = i·P·[ J(0) + I(0)·(φ₀(−p) − 1 + φ⁻¹·e^{2πi/(5x)}·φ₁(−p)) ],

  f₁(q) = −2i·P·[ J(0) − I(0)·(F₀(p) − φ⁻¹·e^{−3πi/(5x)}·F₁(p)) ],

  ψ₀(q)/q = i·P·e^{−πix}·[ J(b) + I(b)·(φ₀(−p) − 1 − φ·e^{2πi/(5x)}·φ₁(−p)) ],

  f₀(q) = −2i·P·e^{πix}·[ J(b) − I(b)·(F₀(p) + φ·e^{−3πi/(5x)}·F₁(p)) ].

Proof. (Z↑) and (Z↓) at a = 0 and at a = x (T/p = 1, T/p² = 1/p), with I(1/b) = φ⁻¹e^{−3πi/(5x)}I(0) and I(b + 1/b) = −φ·e^{−3πi/(5x)}·I(b), and e^{−3πi/(5x)}/p = e^{2πi/(5x)}. ∎

So each of the four functions is its kernel integral (the term of Mordell type) plus an elementary factor times a combination of two dual functions, and the two combinations are (1, φ⁻¹) at z = 1 and (1, −φ) on the diagonal, the rows of the matrix in (M). Eliminating J gives two relations without integrals (check 10, 10⁻³⁴ at three points):

  ψ₁(q) + ½·f₁(q) = i·P·I(0)·[ φ₀(−p) − 1 + F₀(p) + φ⁻¹·(e^{2πi/(5x)}·φ₁(−p) − e^{−3πi/(5x)}·F₁(p)) ],

  q^{−1/2}·(ψ₀(q) + ½·f₀(q)) = i·P·I(b)·[ φ₀(−p) − 1 + F₀(p) − φ·(e^{2πi/(5x)}·φ₁(−p) − e^{−3πi/(5x)}·F₁(p)) ].

(Corrected on 22 Dec in the check: the first version said here that the left sides are θ₄·H/2 and q^{−1/2}·θ₄·G/2 by "Watson's relations f₁ + 2ψ₁ = θ₄(0, q)·H(q), f₀ + 2ψ₀ = θ₄(0, q)·G(q)", quoted from memory. Those relations are false; the left sides are not theta products. Watson's relations as quoted in v30 (checked there against Andrews–Garvan) are f₀(q) + 2F₀(q²) − 2 = φ₀(−q²) + ψ₀(q) = θ₄(0, −q)·G(−q) and f₁(q) + 2q·F₁(q²) = ψ₁(q) − φ₁(−q²)/q = θ₄(0, −q)·H(−q).)

## 6. Checks (`psi_star/v259/lattice.py`), and what is open

| | what | result |
|---|---|---|
| 1 | (R1)–(R4) as integer power series | equal to order 240 |
| 2 | (M) under S and T; the matrix of γ against Lemma P352 | 10⁻³⁵ |
| 3 | the four D's from the series of Theorem C against the multiples of B/P₀ | 10⁻³⁴, four points x |
| 4 | Theorem 289 (1)–(3) from the series of Theorem C | 10⁻³⁴, four points x |
| 5, 9b | Theorem 289 (0), (2), (3) at x = 1/X by quadrature, X = 5, 7, 9, 15, 25 | 1.5·10⁻¹² |
| 6 | Theorem 290 against the series, \|m\|, \|n\| ≤ 3 | 10⁻³¹ |
| 7a | zeros of φ·j_k − ℓ_k, odd X ≤ 75 | only k = 1, 5 \| X |
| 7b | c_X(k/X)/I(0) from the recurrence against quadrature, six cases (this also tests (1) at real x) | 2.4·10⁻¹³ |
| 8 | (R5) as integer power series; (q; q²)∞(p; p²)∞ = √2·q^{1/24}p^{1/24} | order 240; 10⁻³⁵ |
| 9a | Theorem 289 (0) from c·D(0) | 10⁻³⁵, four points x |
| 10 | the two relations of §5 without J | 10⁻³⁴, three points x |

The direct quadrature of I(1/b) at x = 1/X on the line through 0 is not accurate (the integrand oscillates there); (1) at real x is tested through check 7b.

Open, and not done:

1. Zeros of c_X(a) at points of the growth sector that are not multiples of 1/X (v258 §5, item 2). The lattice gives nothing there.
2. The asymptotics of F(ζ; ζe^{−s}) for 5 | X (v258 §5, item 3): the next term of Theorem 286 of v257.
3. A proof that the zeros at a = k/X are only those with k = 1, 5 | X, for all odd X (Corollary 122 computes X ≤ 75).
4. Literature: the classical identities are quoted from memory with their verification. **Search of 22 Dec 2026** (web search and a page reader; `docs/library.md`): the integral I(u) belongs to the families of one-dimensional state integrals of Garoufalidis–Kashaev (arXiv:1304.2705: ∫Φ_b^B·e^{−Aπix²}, treated for B > A > 0) and, with a Jacobi variable, of Garoufalidis–Wheeler (arXiv:2203.17029, (246)), and the values on the lattice are 'descendant state integrals' in the sense of An–Garoufalidis–Li (arXiv:2403.02880); the factorisation into q- and p-series (Theorem C of v12) and the two recurrences are the general mechanism of those papers. Our case, one factor Φ_b with exponent −2πix² after the inversion relation, lies outside the range treated in the first paper, and, as far as a page reader reports, none of the three mentions the Rogers–Ramanujan functions or an elementary value. The golden-ratio matrix of Corollary 123 is the classical one of the fifth-order transformation laws (Gordon–McIntosh; Watson). **Not found:** Theorem 289 (0)–(3), Theorem 290 for this integral, and the vanishing of c_X at z = e^{2πi/X} for 5 | X. This is a bounded search through abstracts and a reader; Wheeler's thesis (Bonn 2023, §6.4 on the Rogers–Ramanujan identities) and arXiv:2403.02880 were not read. **Later on 22 Dec: arXiv:2203.17029 read directly (text of all 65 pages, PDF from Mario).** It confirms the reader's report: the paper proves that certain q-difference equations are 'modular' (the cocycle (U|γ)U⁻¹ extends to a cut plane), with cocycles given by state integrals, and has the pair 'state integral, state integral with the kernel 1/(1 + q̃^{1/2}e^{−2πx/b})' ((34), (38)) that Theorem Z of v18 has with I and J; it treats (A, B) = (1, 2), not our (2, 1), and contains no Rogers–Ramanujan functions, no mock theta functions and no elementary value. In its language Theorem 289 is the statement that the cocycle of our equation, at the points where the solutions are modular functions, is the S-matrix of (G, H) up to elementary factors; an expert in that framework would probably expect this, but it is not stated there. No claim of novelty.
5. The kernel integrals J(0), J(b) as Mordell integrals (v18 §6).
