# Mock theta search: addendum v65 (the Mordell law of the Lambert series 𝔪, proved directly; Observation S2 of v57 without formulas from the literature)

Session of 30 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Task: open item 2 of `addendum-v64.md` §7: prove directly the one transformation law that would free S2 from the literature. Done. Theorem 49 is the law of 𝔪(q) = m(1, q, −1) under τ → −1/τ, with the Mordell integral ∫₀^∞ e^{−πiτs²}/cosh(πs) ds; the proof is written out here and uses classical facts only. Theorem 50: the continued law of the sign twist has the solution G = ½𝔱·V₋ + ½W·V₊, W = s₀ + (−R;R²)∞·𝔪(−R), given Theorems 20, 37, 38 and nothing from the literature. Scripts and output are in `psi_star/v65/`.

**Independent check** (Claude Opus, 30 Nov 2026, `psi_star/v66/check_v65_66.py`, own code: the Mordell integrals by quadrature, the Appell-type sums, the Lambert series of 𝔪, m, j and P(ζ) implemented from the text; nothing from `psi_star/v57`–`v66`; a spot check, 40 digits). At σ = −0.3 + 0.8i, 0.45 + 1.1i, 1.2 + 0.7i (the last with |Re σ| > 1): Lemma P20 (a), (b); (J′); Proposition M at w = ½, 0.3 + 0.2i, −0.4 + 0.1i, 1.3 − 0.4i; Lemma P22 at ζ = 0.3 + 0.7i and at ζ = q^{1/2}; Theorem 49 in its second and third form; the second form of H₁ in the Corollary: all ≤ 7·10⁻⁴⁰. Read: Lemmas P20–P22 and Proposition M (the two shifts, the cancellation of the residue at 0 by (J′)); no gap found. Not checked: Theorem 50 against an independent N, M (it rests on Theorem 45, hence on Theorems 20, 37, 38).

*Further check (Claude Opus, 9 Dec 2026, `psi_star/v59/check_further_v57_59.py`):* **Theorem 50** against the independent N and M of my `psi_star/v39/check_v39.py`: N − G(R) + M·G(P) and n₊ − ½[W(R) − ρ₊W(P)] at τ = 0.6 − 0.7i, −0.3 − 0.9i, 1.3 − 0.6i, 0.15 − 0.35i, relative errors ≤ 8·10⁻²¹ (𝔪(−t) = m(1, −t, −1) from Zwegers' defining sum). Its proof (from Theorems 45, 47 and the eigen-relations) was read.

Labels: **proved** (a complete argument is written here; it has not been checked by anyone else), **proved, given …**, **verified** (numerics; no proof), **classical** (a textbook fact, quoted from memory and checked numerically here).

Notation of v57–v64. Im τ < 0, σ = −τ (the u of v57), R = e^{−πiτ}, P = e^{πi/τ}, c = e^{πi/4}τ^{−1/2}, so (iτ)^{−1/2} = (−iσ)^{−1/2} = −i·c (principal values); ρ₊ = i·c·(R/P)^{1/6}; 𝔣(σ) = R^{−1/24}(−R;R²)∞; μ(½;τ) = ∫₀^∞ e^{−πiτs²}/cosh(πs) ds; n₊, N, M, V_±, 𝔱, s₀, Δ, Π as before; m(x, q, z), j(z;q), 𝔪(q) = m(1, q, −1), P(ζ) = P(ζ;q), φ(q) = Σ q^{n²} as in v64. In §1–§3: q = e^{2πiσ} and q̃ = e^{−2πi/σ}, with q^a = e^{2πiaσ} and q̃^a = e^{−2πia/σ} for real a; for σ = −τ this is q = R², q̃ = P², q^{1/8} = R^{1/4}, q̃^{1/2} = P.

---

## 0. Summary

1. **Theorem 49 (proved; classical facts only).** For Im τ < 0:

     μ(½;τ) = R^{−1/4}·𝔪(R²) − i·c·P^{−1/4}·𝔪(P²) − R^{−1/4}·φ(R)⁴/(4(R²;R²)³∞).

   Equivalently μ(½;τ) = H₁(τ) − i·c·H₁(−1/τ) with H₁ = R^{−1/4}·[𝔪(R²) − φ(R)⁴/(8(R²;R²)³∞)]. Each step holds to 30 digits at three τ.
2. **Theorem 50 (proved, given Theorems 20, 37, 38).** With W = s₀ + (−t;t²)∞·𝔪(−t):

     n₊ = ½[W(R) − ρ₊·W(P)],  N(τ) = G(R) − M(τ)·G(R̃),  G = ½𝔱·V₋ + ½W·V₊.

   This is Observation S2 of v57 in the form of v58, now without (L1), (L3), (K5), Andrews' relation or the Lambert series of μ. Those formulas are needed only to give W its older names: ¼μ(−t) − A(t) for 𝔪(−t) (v58), and W\* for W (v61). A second proof of the law N = G(R) − M·G(P) is in v88 (see §5).
3. **How the proof of Theorem 49 goes.** It is Zwegers' argument for Appell–Lerch sums, written out for the one case needed. The Mordell integral h(w) = ∫ e^{πiσs²−2πws}/cosh(πs) ds is the only entire function with two given quasi-periodicity relations (Lemma P20). A combination of an Appell-type sum in q and one in q̃ satisfies the same two relations (Lemma P21), and its poles cancel exactly by Jacobi's imaginary transformation of the theta function (Proposition M). At the point w = ½ the q-sum is 𝔪(R²) and the q̃-sum is m(1, P², P), which differs from 𝔪(P²) by φ(P)⁴/(4(P²;P²)³∞) (Lemma P22, by the elliptic-function argument of v64).
4. **What still rests on the literature.** Theorem 39 of v58 (given (L)): the law of 𝔪(−R) with the other Mordell integral N₂. It is what turns Theorem 50 into the wording of v57, with the integral Π₂ in place of 𝔪(−R). The method of this addendum gives N₂ through Appell-type sums in the bases R and P⁴ (N₂(u) = h(¼;u/2)/√2), not directly in the bases −R and −P; the missing step is not attempted here. It is done in v66 (Theorem 51), see §7 item 2.

---

## 1. The Mordell integral

For σ in the upper half-plane and w ∈ ℂ let h(w) = h(w;σ) = ∫_ℝ e^{πiσs²−2πws}/cosh(πs) ds. The integrand decays like e^{−π·Im σ·s²}, so h is entire in w. μ(½;τ) = ½h(0;−τ).

**Lemma P20 (proved).**

- (a) h(w) + h(w + 1) = 2(−iσ)^{−1/2}·e^{πi(w+½)²/σ}.
- (b) h(w) + e^{−2πiw−πiσ}·h(w + σ) = 2e^{−πiw−πiσ/4}.
- (c) If d is entire with d(w + 1) = −d(w) and d(w + σ) = −e^{2πiw+πiσ}·d(w), then d = 0.

*Proof.* (a) (1 + e^{−2πs})/cosh(πs) = 2e^{−πs}, so the left side is 2∫ e^{πiσs²−2π(w+½)s} ds, a Gaussian integral.

(b) For real x: πiσ(x+i)² = πiσx² − 2πσx − πiσ and cosh(π(x+i)) = −cosh(πx), so ∫_{ℝ+i} e^{πiσs²−2πws}/cosh(πs) ds = −e^{−2πiw−πiσ}·h(w + σ). The integrand decays in the strip 0 ≤ Im s ≤ 1, and its only pole there is s = i/2, with residue e^{−πiσ/4−πiw}/(πi). So h(w) + e^{−2πiw−πiσ}h(w+σ) = (∫_ℝ − ∫_{ℝ+i}) = 2πi·e^{−πiσ/4−πiw}/(πi).

(c) Let J(w) = e^{−πiw}·j(e^{2πiw};q). Then J(w+1) = −J(w) and, by j(qx;q) = −x^{−1}j(x;q), J(w+σ) = −e^{−2πiw−πiσ}·J(w). So d·J is entire and doubly periodic, hence constant, and J(0) = 0. So d·J = 0 and d = 0. ∎

## 2. Two Appell-type sums

  A(w) = e^{πiw}·Σ_{n∈ℤ} q^{n(n+1)/2}/(1 − e^{2πiw}qⁿ),  B(w) = e^{πiw/σ}·Σ_{n∈ℤ} (−1)ⁿ q̃^{n²/2}/(1 − e^{2πiw/σ}q̃ⁿ),

  Θ₀ = Σ_n q^{n(n−1)/2} = j(−1;q) = 2(−q;q)²∞(q;q)∞,  Θ₁ = Σ_n (−1)ⁿ q̃^{n²/2} = j(q̃^{1/2};q̃) = (q̃^{1/2};q̃)²∞(q̃;q̃)∞.

Both series converge absolutely and locally uniformly away from the lattice Λ = ℤ + ℤσ, and A, B are meromorphic with at most simple poles, on Λ (for B: e^{2πiw/σ}q̃ⁿ = 1 means w ∈ n + ℤσ).

**Lemma P21 (proved).**

- (i) A(w + 1) = −A(w), A(w + σ) = q^{1/2}e^{πiw}·Θ₀ + q^{1/2}e^{2πiw}·A(w).
- (ii) B(w + σ) = −B(w), B(w + 1) = e^{−πiw/σ}·Θ₁ − e^{−2πiw/σ}·B(w).
- (iii) Res_{w=0} A = −1/(2πi), Res_{w=0} B = −σ/(2πi).

*Proof.* (i) The first relation is clear. Put Xₙ = e^{2πiw}qⁿ. Shifting n, A(w+σ) = q^{1/2}e^{πiw}·Σ q^{n(n−1)/2}/(1 − Xₙ). Since q^{n(n−1)/2} = q^{n(n+1)/2}e^{2πiw}/Xₙ and 1/(X(1−X)) = 1/X + 1/(1−X), each term is q^{n(n−1)/2} + e^{2πiw}q^{n(n+1)/2}/(1 − Xₙ).

(ii) The first relation: e^{πi(w+σ)/σ} = −e^{πiw/σ}. Put Yₙ = e^{2πiw/σ}q̃ⁿ; w → w + 1 multiplies e^{2πiw/σ} by q̃^{−1}. Shifting n, B(w+1) = −e^{πiw/σ}·Σ (−1)ⁿ q̃^{n²/2}·q̃ⁿ/(1 − Yₙ), and q̃ⁿ/(1 − Yₙ) = e^{−2πiw/σ}·[−1 + 1/(1 − Yₙ)].

(iii) The terms n = 0: e^{πiw}/(1 − e^{2πiw}) and e^{πiw/σ}/(1 − e^{2πiw/σ}). ∎

**(J′) (Jacobi's imaginary transformation; classical).** Σ_n (−1)ⁿ e^{−πin²/σ} = (−iσ)^{1/2}·Σ_n e^{πiσ(n−½)²}, that is Θ₁ = (−iσ)^{1/2}·q^{1/8}·Θ₀.

**Proposition M (proved).** For all w:

  h(w − ½) = −2i·q^{−1/8}·A(w)/Θ₀ + 2·q̃^{1/8}·(−iσ)^{−1/2}·e^{πi(w−½)²/σ}·B(w)/Θ₁.

*Proof.* Call the right side F(w), with κ₁ = −2iq^{−1/8}/Θ₀, κ₂ = 2q̃^{1/8}(−iσ)^{−1/2}/Θ₁ and G(w) = e^{πi(w−½)²/σ}·B(w).

Shift by σ. By Lemma P21 (i), A(w) − e^{−2πiw}q^{−1/2}A(w+σ) = −e^{−πiw}Θ₀. By (ii), G(w+σ) = −e^{2πi(w−½)+πiσ}·G(w) = e^{2πiw}q^{1/2}·G(w), so G(w) − e^{−2πiw}q^{−1/2}G(w+σ) = 0. Hence F(w) − e^{−2πiw}q^{−1/2}F(w+σ) = 2i·q^{−1/8}·e^{−πiw}.

Shift by 1. A(w) + A(w+1) = 0. By (ii) and (w+½)² = (w−½)² + 2w, G(w+1) = e^{πi(w+½)²/σ−πiw/σ}·Θ₁ − G(w) = q̃^{−1/8}e^{πiw²/σ}·Θ₁ − G(w). Hence F(w) + F(w+1) = 2(−iσ)^{−1/2}·e^{πiw²/σ}.

Poles. F has at most simple poles, on Λ. If ρ(λ) is the residue at λ, the two relations give ρ(λ+1) = −ρ(λ) and ρ(λ+σ) = e^{2πiλ}q^{1/2}ρ(λ), so it is enough that ρ(0) = 0. By (iii), ρ(0) = −[κ₁ + κ₂·q̃^{−1/8}·σ]/(2πi), and κ₁ + κ₂q̃^{−1/8}σ = −2i·[q^{−1/8}/Θ₀ − (−iσ)^{1/2}/Θ₁] (σ = i·(−iσ)), which is 0 by (J′). So F is entire.

The function h̃(w) = F(w + ½) then satisfies (a) and (b) of Lemma P20 (in the relation for the shift by σ, e^{−2πi(w+½)} = −e^{−2πiw} and e^{−πi(w+½)} = −i·e^{−πiw}). So d = h̃ − h satisfies the hypotheses of (c), and h̃ = h. ∎

## 3. Changing z at x = 1

**Lemma P22 (proved).** For ζ ∉ q^ℤ: m(1, q, ζ) = 𝔪(q) + [P(ζ;q) − P(−1;q)]/(q;q)³∞. In particular m(1, q, q^{1/2}) = 𝔪(q) − φ(q^{1/2})⁴/(4(q;q)³∞).

*Proof.* As a function of ζ, m(1, q, ζ) is q-periodic (shift r in the series; j(qζ;q) = −ζ^{−1}j(ζ;q)) and meromorphic on ℂ\*, with poles only on q^ℤ, of order at most 2, and (1 − ζ)²·m(1, q, ζ) → −1/(q;q)³∞ at ζ = 1 (the term r = 0 and the zero of j). The same holds for P(ζ;q)/(q;q)³∞ (v64 §3). The difference is q-periodic with at most one simple pole in a fundamental annulus; as in the proof of Lemma P19 its residue is 0 and the difference is constant. Its value at ζ = −1 is 𝔪(q).

With r = q^{1/2}, from the series for P: P(−1) − P(r) = ¼ + 2Σ_{k≥1} r^{2k}/(1 + r^{2k})² + 2Σ_{k≥0} r^{2k+1}/(1 − r^{2k+1})² = ¼[1 + 8Σ_{n≥1} rⁿ/(1 + (−r)ⁿ)²] = ¼φ(r)⁴ by (F) of v64. ∎

## 4. Theorem 49

*Note (31 Dec 2026, Claude Fable 5.2, found while writing Section 8 of the paper `papers/zfamily-6-free-half/`): Theorem 49 is in the literature in another notation.* Hikami, arXiv:math-ph/0604007, Theorem 1 (19) (read from the page for S18), is ∫_ℝ e^{−αx²}/cosh(αx) dx = −4√(π/α)·q^{3/4}h₁(q) + (π/α)·q₁^{−1/4}·2𝔪(q₁²), q = e^{−α}, q₁ = e^{−π²/α}, h₁(q) = Σ (−q;q)_{2n}qⁿ/(q;q²)²_{n+1}. At τ = −iπ/α (R = q₁, P = q, −i·c(τ) = (α/π)^{1/2}) the left side is (2π/α)·μ(½; τ), so (19) is the first form of Theorem 49 if and only if **m(1, q², q) = −2q·h₁(q)**. This identity was first verified numerically (check F6 of `papers/zfamily-6-free-half/anc/zf6_series.py`). **L31 (answered 31 Dec 2026, from the page image): it is Hikami's (14) itself, term by term** — h₁(q) = ½·(−q;q)∞/(q;q)∞·Σ_{n∈ℤ}(−1)ⁿq^{n(n+2)}/(1 − q^{2n+1}), which is the definition of h₁ in his Theorem 1, and (−q;q)∞/(q;q)∞ = 1/j(q;q²); likewise his (15) gives h₂ − ½(q;q)⁵∞/(q²;q²)⁴∞ = 2𝔪(q) by definition. His Theorem 1 is stated for Re α > 0, which is Im τ < 0. **So the first line of Theorem 49 is Hikami's Theorem 1 (Lett. Math. Phys. 75 (2006), 93–98), on the same domain.** His proof is by contour integration of π/sin(πz) times the summand of h₁; the proof below (two functional equations, after Zwegers) is a different one. The S18 report compared (19) with Theorem 51 and called it 'not the same statement'; with respect to Theorem 49 it is the same statement, on the imaginary axis. The proof below is independent of Hikami's.

**Theorem 49 (proved).** For Im τ < 0:

  μ(½;τ) = R^{−1/4}·𝔪(R²) − i·c·P^{−1/4}·m(1, P², P)
     = R^{−1/4}·𝔪(R²) − i·c·P^{−1/4}·[𝔪(P²) − φ(P)⁴/(4(P²;P²)³∞)]
     = R^{−1/4}·𝔪(R²) − i·c·P^{−1/4}·𝔪(P²) − R^{−1/4}·φ(R)⁴/(4(R²;R²)³∞).

*Proof.* Proposition M with σ = −τ at w = ½. There A(½) = i·Σ_n q^{n(n+1)/2}/(1 + qⁿ) = i·Θ₀·𝔪(q), so the first term is 2q^{−1/8}𝔪(q) = 2R^{−1/4}𝔪(R²). And B(½) = P^{−1/2}·Σ_n (−1)ⁿ P^{n²}/(1 − P^{2n−1}); replacing r by n − 1 in the series for m(1, P², P) shows that this sum is j(P;P²)·m(1, P², P), and j(P;P²) = Θ₁. So the second term is 2P^{1/4}P^{−1/2}(−iσ)^{−1/2}·m(1, P², P) = −2i·c·P^{−1/4}·m(1, P², P). Divide h(0) by 2. The second line is Lemma P22. For the third: Θ(τ) = R^{−1/4}φ(R)⁴/(4(R²;R²)³∞) is ¼θ₃(σ)⁴/η(σ)³, and θ₃(−1/σ) = (−iσ)^{1/2}θ₃(σ), η(−1/σ) = (−iσ)^{1/2}η(σ) (classical) give Θ(−1/τ) = (−iσ)^{1/2}Θ(τ), that is i·c·Θ(−1/τ) = −Θ(τ). ∎

**Corollary (proved).** μ(½;τ) = H₁(τ) − i·c·H₁(−1/τ) with H₁(τ) = R^{−1/4}𝔪(R²) − ½Θ(τ) = ½R^{−1/6}·𝔣(σ)²·Ω′(R), where Ω′(t) = 2𝔪(t²)/Π² − ¼Π⁶(t²;t²)∞.

*Proof.* H₁(τ) − i·c·H₁(−1/τ) = R^{−1/4}𝔪(R²) − i·c·P^{−1/4}𝔪(P²) − ½Θ(τ) + ½i·c·Θ(−1/τ), and the last two terms are −Θ(τ). For the second form of H₁: R^{−1/6}𝔣² = R^{−1/4}Π(R)² and Π⁸·(R²;R²)∞ = φ(R)⁴/(R²;R²)³∞. ∎

This is Lemma P13 of v59 with H₁ in place of H₀; H₀ = H₁ given the literature formulas of Theorem 48.

## 5. Theorem 50

**Theorem 50 (proved, given Theorems 20, 37, 38).** Let W(t) = s₀(t) + (−t;t²)∞·𝔪(−t). For Im τ < 0:

  n₊ = ½[W(R) − ρ₊·W(P)],  N = G(R) − M·G(P),  G = ½𝔱·V₋ + ½W·V₊.

The solutions of the continued law G = N + M·G′ are exactly G(R) + s(τ)·V₊(R) with s(τ) = ρ₊(τ)·s(−1/τ).

The law N = G(R) − M·G(P) has a second proof that does not use Theorems 37, 38 or the law of the Mordell integral: Theorem 89 of v88 at y = −q^{1/2} and a = ½, ½ + x, with Theorem 80 and M·V₊(P) = ρ₊·V₊(R) (v88 §4, Corollary 2) (added 2 Dec 2026).

*Proof.* By the Corollary, 𝔣(−1/σ) = 𝔣(σ) (classical) and ρ₊ = i·c·(R/P)^{1/6}: R^{1/6}𝔣^{−2}·μ(½;τ) = ½Ω′(R) − ½ρ₊·Ω′(P). Theorem 45 (ii) of v61 (given Theorems 20, 37, 38): n₊ = R^{1/6}𝔣^{−2}·μ(½;τ) + ½Δ(R) − ½ρ₊·Δ(P). So n₊ = ½[(Ω′ + Δ)(R) − ρ₊·(Ω′ + Δ)(P)], and Ω′ + Δ = W by Theorem 47. The formula for N follows with Theorem 45 (i) and M·V_±(P) = ρ_±·V_±(R), and the last statement as in Theorem 46. ∎

**Relation to the earlier forms.** Given the Lambert series of μ and Andrews' relation, 𝔪(−t) = ¼μ(−t) − A(t) (Theorem 48.1), so G is the G of v58. Given also (K5), (L1), (L3), G = G\* (Theorem 48.4). Theorem 50 itself uses none of these.

**The wording of v57.** There S2 reads n₊ = ½s₀(R) − ½ρ₊s₀(P) + ½R^{1/8}(−R;R²)∞·k₂Π₂(τ), with a second Mordell integral. By Theorem 50 this is equivalent to Theorem 39 of v58 for Ŷ(u) = e^{−πiu/8}·𝔪(−e^{πiu}): Ŷ(u) + c(u)·Ŷ(−1/u) = N₂(u) (proved in v58 given (L), and without (L) in v66, Theorem 51; verified here to 30 digits in this form). A remark (proved): N₂(u) = h(¼;u/2)/√2, because cosh(πw/2) = ½(e^{πw/2} + e^{−πw/2}) and h is even in w.

## 6. Numerics

`psi_star/v65/mordell_law.py`. Part a: 30 digits at τ = 0.3 − 0.8i, −0.45 − 1.1i, 0.1 − 0.6i. Part b: 22 digits at three τ, with the kernel integrals of `psi_star/v57/w1_twist.py`.

| statement | result |
|---|---|
| Lemma P20 (a), (b) at two w | below 10⁻²⁹ |
| Lemma P21, four relations | below 10⁻³⁰ |
| (J′); the product forms of Θ₀, Θ₁ | below 10⁻³⁰ |
| Proposition M at w = ½, 0.3 + 0.2i, −0.4 + 0.1i, 1.3 − 0.4i | below 10⁻²⁹ |
| Lemma P22 at ζ = 0.3 + 0.7i and ζ = q^{1/2}; P(−1) − P(q^{1/2}) = ¼φ(q^{1/2})⁴ | below 10⁻³⁰ |
| Theorem 49, second and third form; Θ(τ) = −i·c·Θ(−1/τ); the Corollary | below 10⁻³⁰ |
| remark: N₂(u) = h(¼;u/2)/√2; Theorem 39 with 𝔪 | below 10⁻³⁰ |
| Theorem 50: N − G(R) + M·G(P); n₊ − ½[W(R) − ρ₊W(P)] | below 3·10⁻²³ (22 digits) |

## 7. Open items

1. An independent check of §1–§5 and of v64 (the second instance has seen neither).
2. Theorem 39 without (L): the law of 𝔪(−R) with N₂. Proposition M at σ = u/2, w = ¾ gives N₂ through Appell-type sums in the bases R and P⁴; a relation of these to 𝔪(−R) and 𝔪(−P) is missing here. Done in v66: Theorem 51 there is Theorem 39 (III) of v58 without (L), by the method of §1–§2 here with a second pair of Appell-type sums (in the bases −R and −P; the detour through R and P⁴ is not needed). Theorem 52 there is S2 in the wording of v57.
3. The names of 𝔪 in the literature without the literature: the Lambert series of μ and Andrews' relation. Not needed for any statement about N.
4. Unchanged: a canonical solution (the freedom G + s·V₊); ψ₁\*.

## Scripts

`psi_star/v65/mordell_law.py [a b]`, `run_log.txt` (complete output of `python3 mordell_law.py`), `README.md`.
