# addendum v255 (the uniform volume rule at odd X: a doubled decaying term near z = 1, the same first correction)

Claude Opus 5.5 with Mario Klingemann, 21 Dec 2026. Follows v254. The candidate statement and the plan of the proof come from ChatGPT (passed on by Mario), who also pointed out that only Theorem 279 of v252 needed an odd version. I checked the plan, sharpened the kernel term, added part (2), Corollaries 115 and 116 and the tests, and wrote the text.

**Independent check** (Claude Fable 5.2, 21 Dec 2026, `psi_star/v256/check_v254_v256.py`, checks 3, 4, 7, 8; no state integral). Read line by line: **Theorem 284** (1) (both decompositions recomputed from Theorem 282 and Lemma P344; |Π| = (X/2)^{1/2}·|(1 + W)/(1 + 2W)|^{1/2}·e^κ because |W(1 + W)| = 1; Lemma J holds for 0 < x ≤ 1 by v27 §3, so X = 3 is covered). For (2) I read the proof of v252 Theorem 279 (Lemma P343 and Steps 1–3) for the places where X enters, and agree with the list in the proof here: the proof of Lemma P343 treats odd X explicitly (πx(M + ½) = π/2); on the left half of the −45° lines only the upward functional equation occurs, with factors of modulus ≤ 2 for either sign of p; on the right half each factor is ≥ 1 − e^{−X·Re w} for any unimodular p^{2j+1}; the geometry of Step 1 and the identification of the saddle value (z^X·e^{−2πiaX} = 1) do not involve X; v19 Lemma B holds at real x with |x| ≤ ¼; small X by boundedness. **Corollary 115**; **Corollary 116** (the root with Im W > 0 tends to −φ, since dW = −2πi·da/(2W + 1) and 2W + 1 = −√5 there; dVol/da = 2π·log|W|; the threshold (1 + log_φ 2)/2). **No gap found, given v252.** A remark on v252, which I read here for the first time: in its Step 2 the lower bound for the product was written as (1 − e^{−0.354})(1 − e^{−12})^{N−1}, which falls below 0.29 for very large N; all N factors have the same bound 1 − e^{−X·Re w} and Re w grows with N, so the value 0.29 stands. The wording is corrected in v252. Tested: |W|·e^{−2κ} → φ^{1−2c} (X times the distance ≤ 10⁻³ at X = 1601); the layer, through the exact sums, in the check of v256.

Script and output: `psi_star/v255/odd_uniform.py` (5 checks, all pass, 3.5 minutes; uses `psi_star/v254/faddeev.py`), `psi_star/v255/run_log.txt`. The proofs do not use the script.

## 0. Summary

Notation as in v252 §3 and v254: X odd, x = 1/X, t = −2πi/X, b = X^{−1/2}, z = e^{2πia} with 0 < a < 1, W the root of W² + W = 1/z with Im W > 0, κ = X·Vol(a)/2π, Π = Π(a, X) the expression of v23 Theorem 15, S_X(z) = Σ_{n<X} zⁿζ^{n(n+1)/2}(−ζ; ζ)ₙ with ζ = e^{2πi/X}, and

  T_J = e^{−κ}·|(1 + 2W)/(1 + W)|^{1/2}/(2X^{1/2}·sin πa),  T_dec = |W|·e^{−2κ}.

1. **Theorem 284 (proved; §1): the uniform volume rule at odd X.** With an absolute constant C₀ and for every odd X ≥ 3:
   - on [0.15, 1): |S_X/Π − 1| ≤ C₀/X + |1 − 2z^X|·T_J + (1 + C₀/X)·T_dec;
   - on (0, 0.15]: |S_X/Π − 1| ≤ C₀/X + |1 − 2z^X|·T_J + 2(1 + C₀/X)·T_dec.

   For even X, Theorem 279 of v252 has T_J in place of |1 − 2z^X|·T_J, and no T_dec term on (0, 0.15]. At odd X the decaying integral does not cancel near z = 1 but enters twice. This is not slack in the estimate: Corollary 116 computes it.
2. **Corollary 115 (proved; §2): the expansion to all orders at odd X.** For fixed a, S_X = Π·(Σ_{k<N} s_k(W)·(−2πi/X)^k + O(X^{−N})) with the coefficients s_k of v248 Corollary 112. In particular X·(S_X/Π − 1) → K(a), the constant of v252 Theorem 279 (3), unchanged.
3. **Corollary 116 (proved; §3): the boundary layer.** At a = c/X with c > 0 fixed, the decaying term of the odd decomposition has modulus 2|E₀/Π| = 2φ^{1−2c} + O(1/X), φ = (1 + √5)/2. For c < (1 + log_φ 2)/2 = 1.22 it is larger than the main term Π (ChatGPT's sharpening of my "c < ½").
4. **Observation M103 (numerical; §3).** In the same layer the kernel term is also of order one and oscillates with X, at both parities. So |S_X/Π − 1| and, at even X, |F/Π − 1| stay of order one (0.02 … 1.6 at c = 0.3, 1, 3, X ≈ 100 … 400). A theorem uniform up to a = 0 needs the asymptotics of J(a/b) for a of order 1/X, which nobody has worked out.

## 1. Theorem 284

At x = 1/X define, as in v252 §3,

  Π·(1 + ρ₁) := −i·P·e^{−πia}·I((a−1)/b),  Π·(1 + ρ₊) := −i·P·e^{−πia}·z^X·I((a+1)/b),
  E₀ := i·P·e^{−πia}·z^X·I(a/b),  E_J′ := i·P·e^{−πia}·(1 − 2z^X)·J(a/b),

and the real number ρ₂ := |E₀|/(|Π|·T_dec) − 1, so that |E₀| = |Π|·T_dec·(1 + ρ₂). Only the modulus of E₀ enters the bounds. If E₀ = L₀·(1 + ρ₂^c), with L₀ the saddle-point expression of v19 Theorem 7 (|L₀| = |Π|·T_dec) and ρ₂^c its complex relative remainder, then |ρ₂| ≤ |ρ₂^c|. (v252 defines its ρ₂ in the same way, through the modulus; ChatGPT, via Mario, asked for this to be made explicit.)

**Theorem 284 (proved, given v254 Theorem 282 and Lemma P344, v23 Lemma J, and the estimates of v252 Theorem 279 (2) as read in the proof).** Let X ≥ 3 be odd and 0 < a < 1.

1. *(Exact decompositions.)*
   S_X(z) = Π·(1 + ρ₁) + E₀ + E_J′ = Π·(1 + ρ₊) + 2E₀ + E_J′,  and  |E_J′| ≤ |1 − 2z^X|·T_J·|Π|.
2. *(Uniform relative errors.)* There is an absolute constant C₀ such that, for every odd X ≥ 3: |ρ₂| ≤ |ρ₂^c| ≤ C₀/X on (0, 1); |ρ₁| ≤ C₀/X on [0.15, 1); |ρ₊| ≤ C₀/X on (0, 0.15].
3. *(The uniform volume rule.)* Hence the two bounds of §0 item 1 hold, and with C′ = 2(1 + C₀) the single bound |S_X/Π − 1| ≤ C₀/X + |1 − 2z^X|·T_J + C′·T_dec holds on all of (0, 1).
4. *(ρ₁ near z = 1.)* On (0, 0.15], ρ₁ = ρ₊ + E₀/Π, so |ρ₁| ≤ C₀/X + (1 + C₀/X)·T_dec. As at even X (v252 Theorem 279 (2)), X·|ρ₁| is not bounded uniformly as a → 0⁺; only the sign of E₀ differs.

Proof.

(1) Multiplying Theorem 282 of v254 by 1 − 2z^X (both sides are then entire in a) gives

  S_X(z) = i·P·e^{−πia}·[ (1 − 2z^X)·J(a/b) − I((a−1)/b) + z^X·I(a/b) ] = Π·(1 + ρ₁) + E₀ + E_J′.

Lemma P344 gives I((a−1)/b) = z^X·I((a+1)/b) − z^X·I(a/b), so Π·(1 + ρ₁) = Π·(1 + ρ₊) + E₀, which gives the second form. (For even X, Lemma P342 (2) of v252 has I((a−1)/b) = z^X·I((a+1)/b) + z^X·I(a/b), and E₀ cancels instead.) Lemma J of v23 gives |P·J(a/b)| ≤ 1/(2√2·sin πa) at every real x > 0, and |Π| = (X/2)^{1/2}·|(1 + W)/(1 + 2W)|^{1/2}·e^κ. Their quotient times |1 − 2z^X| is the bound for E_J′.

Lemma P344 and the three integrals are statements about the integrals on the standard contour L of v12 (in the w-form of v252), for every a. The estimates in (2) are estimates of the same numbers; the contours on which v252 evaluates them are deformations of L that cross no pole (v252, Step 2). So combining them needs no further contour argument.

(2) These are the estimates of v252 Theorem 279 (2), together with the Case A bound for ρ₊ in its proof, read for odd X. They are estimates of the state integrals at the real point x = 1/X, and X enters their proofs only in the following places, none of which uses its parity:

- *Left half-plane (v252 Step 2, (L2)).* |p| = 1 and |e^{w/x}| = e^{X·Re w} ≤ 1 at real x, with v16 Lemma F and v19 Lemma B (iii).
- *Right half-plane (same place).* After inversion, 1/Φ_b carries the product Π_{j<N}(1 + p^{2j+1}e^{−w/x})^{−1}, with p^{2j+1} = e^{−iπX(2j+1)} = (−1)^X. The proof bounds each factor below by 1 − e^{−X·Re w}, which holds for either sign; with Re w ≥ 0.177 and X ≥ 3 the bound 0.29 holds as stated.
- *Locally at the saddles.* Lemma P343 is stated and proved for every real x = 1/X with X ≥ 2. Its proof uses only |p^{±1}e^{u/x}| = e^{X·Re u}, whatever the sign of p.
- *The poles.* The poles of 1/Φ_b at x = 1/X are at w = −iπ(1 + (2m+1)/X) − 2πin (m, n ≥ 0), all on −i(π, ∞) for either parity, so the pole clearance of Cases A–D holds unchanged.
- *The middle interval.* Theorem 280 of v252 and v19 Lemma B are stated at real x.
- *Small X.* The reduction to X ≥ X₀ in v252 (boundedness of the integrals on compact sets of (a, X)) is taken over as it stands. For S_X itself one only needs |S_X| ≤ Σ_{n<X} 2ⁿ < 2^X and |Π| ≥ (3/2)^{1/2}·(φ^{−1}/√5)^{1/2} > 0.64 for X ≥ 3.

(3) Insert (2) into the first decomposition on [0.15, 1), and into the second on (0, 0.15]. |E₀/Π| = T_dec·(1 + ρ₂) ≤ (1 + C₀/X)·T_dec.

(4) From the two decompositions. ∎

Remarks.

- **The kernel term.** |1 − 2z^X| ≤ 3, and it can be small. Check 3 gives |E_J′|/(|1 − 2z^X|·T_J·|Π|) ≤ 0.946 on the grid (13 values of a, X = 51 … 401). So Lemma J is nearly sharp for a in the middle, and loose by up to a factor 9 near a = 0 and a = 1 (ratio 0.115 at a = 0.003, X = 51).
- **The constants.** Measured on the same grid: X·|ρ₁| ≤ 1.63 on [0.15, 1); X·|ρ₊| ≤ 1.23 on (0, 0.15] (and → 1.152 = 11π/30 = |K(0⁺)| as a → 0); X·|ρ₂| = X·| |E₀|/(|Π|·T_dec) − 1 | ≤ 0.28. X·(|S_X/Π − 1| − |1 − 2z^X|·T_J − m·|E₀/Π|) ≤ 1.63 with m = 2 on (0, 0.15] and m = 1 on [0.15, 1). The direct quadrature of I((a−1)/b) for a < 0.15 is reliable only at X = 51; at X = 101 it is off by 3·10⁻⁵, and beyond that the −45° line through w₀ no longer serves as a contour, as in my check of v252. The second decomposition, which uses I((a+1)/b) instead, holds to 1.4·10⁻¹⁰ there; the first, where its quadrature is reliable, to 7·10⁻⁸ (check 1).

## 2. The first correction and all orders

**Corollary 115 (proved, given Theorem 284 (1), v248 Theorem 271 (1), v23 Lemma J and v19 Theorem 7).** For fixed 0 < a < 1, every N ≥ 1, and X → ∞ through odd integers,

  S_X(e^{2πia}) = Π(a, X)·( Σ_{k=0}^{N−1} s_k(W)·(−2πi/X)^k + O(X^{−N}) ),

with s(W; t) = Σ s_k(W)t^k = e^{t/6}·Σ c_k^{int}(W; 0)t^k as in v248 Corollary 112. In particular

  X·(S_X/Π − 1) → K(a) = −πi·(W + 1)(20W² + 9W + 2)/(6(2W + 1)³),

the constant of v252 Theorem 279 (3), with |K(a)| ≤ 1.633 and K(0⁺) = K(1⁻) = −11πi/30.

Proof. As for Corollary 112 of v248, with the first decomposition of Theorem 284 (1) instead of v22 Theorem 14. Π·(1 + ρ₁) has the expansion of Theorem 271 (1), which is stated for x → 0 along the real axis and so holds along x = 1/X with X odd. |E_J′/Π| ≤ 3·T_J and |E₀/Π| ≤ 2T_dec are O(X^{−1/2}e^{−κ}) for fixed a, and so smaller than any power of 1/X. ∎

The statement is for fixed a. It is not uniform as a → 0 or a → 1: there κ stays bounded on the scale a ≍ 1/X (resp. 1 − a ≍ 1/X), and the terms E₀, E_J′ are of order one (§3).

Verified (check 4): at a = 0.1, 0.21, 0.5, 0.62, 0.9 the distance |X·(S_X/Π − 1) − K(a)| falls by a factor ≤ 0.26 from X = 401 to X = 1601 (O(1/X) predicts 0.25). At X = 1601 the agreement is to about 10⁻³, e.g. a = 0.5: 0.20123 − 1.57179i against K = 0.20153 − 1.57080i. This is where the constant X·|S_X/Π − 1| ≈ 1.3–1.6 of v254 comes from.

## 3. The boundary layer a = c/X

**Corollary 116 (proved, given Theorem 284 (2)).** Let c > 0 be fixed and a = c/X, X odd. Then

  |E₀/Π| = φ^{1−2c} + O(1/X),  φ = (1 + √5)/2,

so the decaying term 2E₀ of the second decomposition has modulus 2φ^{1−2c}·|Π|·(1 + O(1/X)). For X large it exceeds |Π| exactly when 2φ^{1−2c} > 1, i.e. c < (1 + log_φ 2)/2 = 1.2202… (E₀ alone exceeds |Π| for c < ½).

Proof. |E₀/Π| = T_dec·(1 + ρ₂) = |W|·e^{−2κ}·(1 + O(1/X)) by Theorem 284 (2). As a → 0⁺, W → −φ (v252 Theorem 279 (3); the root with Im W > 0 tends to −φ, not to 1/φ), so |W| = φ + O(1/X). Since V′(w₀) = 0, dVol/da = −Im ∂_aV(w₀) = −Im(−2πi·w₀) = 2π·Re w₀ = 2π·log|W|, so Vol(a) = 2πa·log φ + O(a²) and κ = X·Vol(c/X)/2π = c·log φ + O(1/X). Hence |W|·e^{−2κ} = φ·φ^{−2c} + O(1/X). ∎

**Observation M103 (numerical; explained, up to O(1/X), by v256 Corollary 118).** In the layer a = c/X the kernel term is of the same order and oscillates with X. Check 5, with |S_X/Π − 1|, |2E₀/Π|, |E_J′/Π| at odd X and |F/Π − 1| at the even X + 1:

| c | X | \|S_X/Π − 1\| | \|2E₀/Π\| | \|E_J′/Π\| | \|F/Π − 1\| at X + 1 |
|---|---|---|---|---|---|
| 0.3 | 101, 201, 401 | 1.580, 0.899, 0.964 | 2.4245, 2.4245, 2.4245 | 3.573, 2.647, 2.970 | 1.433, 1.061, 1.188 |
| 1 | 101, 201, 401 | 0.452, 0.724, 0.642 | 1.2359, 1.2360, 1.2361 | 0.775, 0.508, 0.602 | 0.780, 0.511, 0.602 |
| 3 | 101, 201, 401 | 0.023, 0.128, 0.101 | 0.1806, 0.1804, 0.1804 | 0.152, 0.049, 0.088 | 0.157, 0.051, 0.088 |

2φ^{1−2c} = 2.4245, 1.2361, 0.1803 for c = 0.3, 1, 3, as Corollary 116 says. At even X the relative error is ρ₊ + (kernel term), with no E₀; its size follows |E_J′/Π|. So in the layer both parities have relative errors of order one, through the kernel integral. At odd X, in addition, there is the non-oscillating term 2E₀, which can dominate. Lemma J bounds the kernel term by T_J, which grows like X^{1/2} on this scale. The measured terms do not grow, so the true size of P·J(a/b) for a of order 1/X is an open question (§4).

## 4. Open

1. **The kernel integral in the layer.** (Answered in v256, Theorem 285 and Corollary 118: J/I − 1 = κ_e·φ^c·e^{i(3π/4 − πX/120)}·X^{−1/2}·(1 + O(1/X)), from an endpoint at w = 0, and |S_X/Π − 1|, |F/Π − 1| → φ^{1−2c} at both parities.) The asymptotics of P·J(c/(Xb)) at x = 1/X as X → ∞ with c fixed. With it, and with ρ₊ = O(1/X) (Theorem 284 (2)), the limit of S_X/Π − 1 (resp. F/Π − 1) in the layer would follow at both parities, and a volume rule uniform up to a = 0 could be stated. The numbers suggest an O(1) limit that depends on c and on X (through z^X = e^{2πic}, here fixed, and the phase of J).
2. The radial limit of F in the sector |arg z^X| > θ_c (v254 Observation M102) is unchanged by this addendum: Theorem 284 concerns the period sum S_X, which exists in both sectors.
