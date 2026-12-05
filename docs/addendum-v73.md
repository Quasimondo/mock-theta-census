# Mock theta search: addendum v73 (Observations E and S3 of v72 are theorems; Proposition L; the Q-series behind X and Y)

Session of 1 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Task: open items 1 and 2 of `addendum-v72.md` §6, the proofs of Observations E and S3 and of Proposition L. Done, all three. Observation E is Theorem 20 of v30 at the modulus 1/x (Theorem 64). Observation S3 follows from Theorem 37 of v55 at the two points a = ½ and ½ + x, the results of v60, v64, v65 on the P-side, and identities between series in Q that are proved here (Lemmas P37–P39, Proposition U, Theorem 66; then Theorems 65, 67). Proposition L was already proved: it is the first form of Theorem 49 of v65. So Theorem 63 of v72 no longer rests on observations. Two by-products: closed forms for the rigid and the free component, Y = (−Q;Q)∞·(½ + Λ) and X = 𝒮/(Q²;Q²)∞ + ½(Q;Q²)²∞·[𝔪(Q) − φ_ev/(4(Q;Q)³∞)]. Scripts and output are in `psi_star/v73/`.

**Independent check** (Claude Opus, 1 Dec 2026, `psi_star/v73/check_v73.py`, own code from the text; nothing from `proofs.py` or v55–v65; a spot check). Exact, as series in Q^{1/4} with rational coefficients: Lemma P37 (both components) to Q⁴⁰; Lemma P38: the recursion Y₀ = Y₁ − QY₂ for ν and Υ, and the three Casoratians, to Q⁴⁰; Proposition U (both identities) to Q⁴⁰; Lemma P39, the closed form Y = (−Q;Q)∞(½ + Λ) and Theorem 66 against 𝔰, 𝔨, 𝔐 of v72 built from their definitions, to Q²⁰ (the limit of the sums of tails with negative shifts at this length); φ_ev = 1 + 24Q + 24Q² + 96Q³ + …. Numerically (30 digits): 𝔐(X) = m(1, X², X) at two X (8·10⁻³¹); Lemma P40 at two (q, z) (4·10⁻³¹); the second form X = Σ (−1)ᵏQ^{k²}m(Q^{2k}, Q², Q)/(Q;Q)_{2k} at one Q (6·10⁻²³, the truncation of the series side). Not checked: Theorem 64, Lemma P41, Theorems 65 and 67 (they need the state integrals); the proofs not read.

Labels: **proved** (a complete argument is written here or in the cited addendum; this addendum has not been checked by anyone else), **proved, given …** (the argument uses the named statements, which have their own labels), **verified** (exact power series to the stated order, or numerics to the stated precision), **classical**.

Notation of v72. Im x < 0, b = √x, Q = e^{−2πix}, P = e^{πi/x}, Q^α = e^{−2πixα}, P^α = e^{πiα/x}; J, I, P₀ = 2^{−1/2}b^{−1}Q^{1/6}P^{1/24}, c_a = i·P₀·e^{−πia}, 𝒩 = (c_aJ(a/b))_a and ℳ with the rows (−c_aI((a−1)/b), c_aP^{−1}I(a/b)) for a = ½, ½ + x; V_±, 𝔱, s₀, W, 𝔪, G; the frame h_e ± i·h_o = H_Q(±iQ^{1/2}), h′_e ± i·h′_o = H_Q(±i), U₊ = (h_e, −Q^{3/4}h′_o), U₋ = (Q^{1/4}h_o, Q·h′_e), det[U₊, U₋] = Q; τ_n, 𝔰, 𝔨, 𝔐, X = 𝔰 + (−Q;Q)∞𝔐, Y = −𝔨 + ½(−Q;Q)∞; κ₊ = −(ix)^{−1/2}Q^{5/24}P^{−1/6}, κ₋ = i·Q^{−1/4}κ₊. From v55: μ(c), γ(c) = (ix)^{−1/2}e^{−πic²/x}, N_Q(v), r₀ = 1/(P;P²)∞, C, C″, E, E″, 𝒬₀, 𝒬₁. From v64, v65: m(x, q, z), j(z;q), P(ζ;q), φ(q) = Σ_{n∈ℤ} q^{n²}. Π = (P;P²)∞; Δ is the Δ of v61, v64 at t = −P (base p = P).

New here (series in Q):

  N_i[g] = Σ_{j≥0} (−1)ʲQ^{j²+ij}·g_j/(Q;Q)_j,  ν_i = N_i[1],
  α_n = Σ_{m=0}^{n} (−1)^mQ^{−m(m+1)/2},  β_n = Σ_{m=0}^{n} Q^{−m(m+1)/2}  (α₋₁ = β₋₁ = 0),
  Ψ_i = N_i[α_{j+i−1}],  Υ_i = N_i[β_{j+i−1}]  (i ≥ 0),
  Λ = Σ_{j≥1} (−1)ʲQ^{j²+j}/((Q;Q)_j(1 + Qʲ)),  𝒮 = Σ_{j≥1} (−1)ʲQ^{j²+j}·β_{j−1}/((Q;Q)_j(1 + Qʲ)),
  φ_ev(Q) = ½[φ(Q^{1/2})⁴ + φ(−Q^{1/2})⁴] = 1 + 24Q + 24Q² + 96Q³ + ….

(Ψ_i, Υ_i are the analogues of the sequences of v61, with integer steps in a different place; the letters are reused, the objects are new.)

---

## 0. Summary

1. **Theorem 64 (Observation E of v72; proved, given Theorem 20 and Proposition Q of v30).** ℳ·V₊(−P) = κ₊·U₊ and ℳ·V₋(−P) = κ₋·U₋. The proof is that of Proposition T of v39, at the modulus 1/x and the point a = 1 − 1/(2x).
2. **Theorem 67 (Observation S3 of v72; proved, given Theorems 20, 37 and Proposition Q).** Ψ = 𝒩 + ℳ·G(−P) = X·U₊ + Y·U₋. In components: n₋ = Y − ½κ₋𝔱(−P) (Theorem 65) and n₊ = X − ½κ₊W(−P).
3. **Proposition L of v72 is proved.** 𝔐(X) = m(1, X², X), and the proposition is the first form of Theorem 49 of v65.
4. **Consequences.** Theorem 63 of v72 holds given Theorems 20, 37 and Proposition Q only ((c) uses Lemma P28 and Theorem 53 of v67 as before). Ψ(x + 1) = Ψ(x) below the axis, which v72 could only verify, follows: X, Y, U_± are series in Q.
5. **The Q-side (proved; classical tools only, except Proposition U).**
   - Lemma P37: (ν₀, −Qν₁) = (Q;Q²)∞·U₊. The alternating Rogers–Ramanujan-type sums are the even and odd halves of H_Q at ±iQ^{1/2} and ±i.
   - Lemma P38: ν, Υ solve Y_i = Y_{i+1} − Q^{i+1}Y_{i+2}; Ψ solves it with a source. Three Casoratians: ν₀Υ₁ − ν₁Υ₀ = (Q;Q)∞, ν₀Ψ₁ − ν₁Ψ₀ = (−Q;Q)∞(1 + 2Λ), Υ₀Ψ₁ − Υ₁Ψ₀ = 2(−Q;Q)∞𝒮.
   - Lemma P39: 𝔨 = −(−Q;Q)∞·Λ. So **Y = (−Q;Q)∞·[½ + Σ_{j≥1} (−1)ʲQ^{j²+j}/((Q;Q)_j(1 + Qʲ))]**: the rigid component is a product times a Nahm sum with Lambert denominators, as 𝔱 is (Theorem 42 of v60).
   - Proposition U (proved, given Theorems 20, 37, Proposition Q): Υ₀ = −(Q²;Q²)∞Q^{1/4}h_o, Υ₁ = (Q²;Q²)∞h′_e. Proved here through the state integrals, as (I1) was in v60; exact to Q²⁴⁰. A proof among q-series is in v76 (Theorem 72 there).
   - Theorem 66: **X = 𝒮/(Q²;Q²)∞ + ½(Q;Q²)²∞·[𝔪(Q) − φ_ev(Q)/(4(Q;Q)³∞)]**. This is the analogue of W = Δ + 2𝔪(t²)/Π² − ¼Π⁶(t²;t²)∞ (v64): a θ-weighted Lambert sum, plus a product times the Appell–Lerch sum 𝔪, plus a modular form. Also X = Σ_{k≥0} (−1)ᵏQ^{k²}·m(Q^{2k}, Q², Q)/(Q;Q)_{2k}.
6. **How S3 comes apart.** Theorem 37 at the two points writes 𝒩 as three functions of P against three vectors of series in Q (Lemma P41): 𝒩 = P₀b·{𝒜·𝐧 + r₀·𝐯₀ + C·𝐯₁}. On the P-side, r₀ is an eta quotient, C is 𝔱(−P) up to a product (Theorem 42), and 𝒜 is the Mordell integral μ(½) plus Δ(−P). On the Q-side, 𝐧 is a multiple of U₊ (P37), 𝐯₁ a multiple of U₋ (U), and the two components of 𝐯₀ are the Casoratians with Ψ (P38), that is Y and 𝒮. The U₋-component then is n₋ = Y − ½κ₋𝔱(−P) at once. The U₊-component is ½Q^{1/8}(Q;Q²)²∞μ(½) − ½κ₊Δ(−P) + 𝒮/(Q²;Q²)∞; the Mordell law of 𝔪 (Theorem 49) and W − Δ (Theorem 47) turn it into X̃ − ½κ₊W(−P) with X̃ the right side of Theorem 66; and Theorem 66 says X̃ = X.
7. **What the proof of Theorem 66 uses.** The method of v64, with one simplification: the elliptic function a₋ that appears in both steps cancels identically after averaging over z and −z, because m(−1, q, −z) = −m(−1, q, z) (Lemma P40). Then Lemma P22 of v65 and Jacobi's four-squares formula.
8. **Not done.** A direct proof of Proposition U (done in v76, Theorem 72). An independent check. Items 3, 4 of v72 §6 (the expansion of n₊ at x → −i∞, treated in v74; the other halves F̌).

---

## 1. Theorem 64 (Observation E)

**Theorem 64 (proved, given Theorem 20 and Proposition Q (ii) of v30).** For Im x < 0: ℳ(x)·V₊(−P) = κ₊·U₊(Q), ℳ(x)·V₋(−P) = κ₋·U₋(Q), with κ₊ = −(ix)^{−1/2}Q^{5/24}P^{−1/6} and κ₋ = i·Q^{−1/4}κ₊.

*Proof.* The steps of Proposition T of v39 §4.

*Step 1: the modulus x\* = 1/x.* Im x\* > 0, b\* = 1/b, and the nomes of v30 at x\* are 𝔮 = e^{2πix\*} = P², 𝔭 = e^{−πi/x\*} = Q^{1/2}, with 𝔮^{1/4} = P^{1/2}. By Proposition Q (ii), I(a′/b; x) = I((a′x\*)/b\*; x\*). The four arguments a′ = −½, ½, x − ½, x + ½ of I in ℳ become α, α + x\*, α + 1, α + 1 + x\* with α = −x\*/2. With 𝒾₀(a) = i·P\_\*·e^{−πia}I(a/b\*), 𝒾₁(a) = i·P\_\*·e^{−πia}I((a−1)/b\*) (P\_\* the prefactor of Theorem Z at x\*) and B(a) = [𝒾₀(a), 𝒾₀(a + x\*); 𝒾₁(a), 𝒾₁(a + x\*)], and e^{−πi(α+1)} = −P^{1/2}, e^{−πi(α+1+x\*)} = −P^{−1/2}:

  ℳ = (P^{−1/2}/(i·P\_\*))·diag(c_{½}, c_{½+x})·Π′·B(α + 1)·σ,  Π′ = [0, 1; 1, 0], σ = diag(1, −1), c_{½} = P₀, c_{½+x} = P₀Q^{1/2}.

*Step 2: Theorem 20 at x\*.* B(a) = δ(a)·M̃(a)·𝐡(a). At a = α + 1: ζ = e^{πia} = −P^{−1/2}, μ = 𝔮^{−3/4}/ζ = −P^{−1}, and with g_± = H(±ζ; P²) = Σ (∓1)^mP^{m(m−1)/2}/(P²;P²)_m, h_± = H(±ζ𝔮^{1/2}; P²) = Σ (∓1)^mP^{m(m+1)/2}/(P²;P²)_m:

  𝐡·σ = [g₊, h₊/P; g₋, −h₋/P].

On the other side ζ̃ = e^{πia/x\*} = −i·Q^{−1/2}, ζ̃𝔭 = −i, ζ̃𝔭² = −i·Q^{1/2}, ζ̃⁻¹𝔭^{−1/2} = i·Q^{1/4}, and H̃ = H_Q, so H̃_e(ζ̃𝔭²) = h_e, H̃_o(ζ̃𝔭²) = −i·h_o, H̃_e(ζ̃𝔭) = h′_e, H̃_o(ζ̃𝔭) = −i·h′_o:

  M̃⁻¹ = [h_e, Q^{1/4}h′_o; −i·h_o, i·Q^{1/4}h′_e],  det = i·Q^{1/4} (Lemma W: h_eh′_e + h_oh′_o = 1),  M̃ = [h′_e, i·h′_o; Q^{−1/4}h_o, −i·Q^{−1/4}h_e].

*Step 3: the P-side.* Term by term (the signs ε, ε′ of period 4 against (−1)^{m(m±1)/2}): A₁(−P) = h₊, B₁(−P) = h₋, A₀(−P) = g₊, B₀(−P) = g₋. So V₊(−P) = (h₊, −P·g₊), V₋(−P) = (h₋, P·g₋), and with g₊h₋ + g₋h₊ = 2 (Lemma W of v30):

  𝐡·σ·V₊(−P) = (0, 2)ᵀ,  𝐡·σ·V₋(−P) = (2, 0)ᵀ.

*Step 4: the Q-side.* diag(1, Q^{1/2})·Π′·(second column of M̃) = −i·Q^{−1/4}·(h_e, −Q^{3/4}h′_o) = −i·Q^{−1/4}·U₊, and diag(1, Q^{1/2})·Π′·(first column of M̃) = Q^{−1/2}·(Q^{1/4}h_o, Q·h′_e) = Q^{−1/2}·U₋.

*Step 5: the constant.* So ℳV₊(−P) = −2i·Q^{−1/4}P₀K·U₊ and ℳV₋(−P) = 2Q^{−1/2}P₀K·U₋ with K = P^{−1/2}δ(α+1)/(i·P\_\*). By v30 §2.1, δ(a) = i·P\_\*·c\_\*·e^{−πia−πia²/(2x\*)} with c\_\* = 2^{−1/2}e^{−πi/4}𝔮^{−1/24}𝔭^{1/12} = 2^{−1/2}e^{−πi/4}P^{−1/12}Q^{1/24}, and e^{−πi(α+1)²x/2} = i·Q^{1/4}P^{−1/8}. So K = −i·c\_\*·Q^{1/4}P^{−1/8} = −i·2^{−1/2}e^{−πi/4}Q^{7/24}P^{−5/24}, and

  −2i·Q^{−1/4}·P₀·K = −e^{−πi/4}b^{−1}Q^{5/24}P^{−1/6} = κ₊  ((ix)^{1/2} = e^{πi/4}b),  2Q^{−1/2}P₀K = i·Q^{−1/4}κ₊ = κ₋. ∎

Checks: every step, §5 line c. In matrix form: ℳ = [κ₊U₊, κ₋U₋]·[V₊(−P), V₋(−P)]⁻¹, det[V₊, V₋](−P) = 2P.

---

## 2. Theorem 37 at the two points

**Lemma P41 (proved, given Theorem 37; (iii) uses Theorems 42, 43 and (P) of v60).** Let 𝐧 = (ν₀, −Qν₁), 𝐯₀ = Q^{−1/8}·(−Ψ₀, Q·Ψ₁), 𝐯₁ = i·Q^{−1/8}·(Υ₀, −Q·Υ₁), and C = C(½), C″ = C″(½), 𝒜 = r₀μ(½) + ½γ(0)C + E(½), 𝒜″ = ½γ(0)C″ + E″(½). Then

- (i) 𝒩 = P₀b·{𝒜·𝐧 + r₀·𝐯₀ + C·𝐯₁};
- (ii) (c_aI(a/b))_{a=½,½+x} = P₀b·{𝒜″·𝐧 + C″·𝐯₁}, and this vector is P times the second column of ℳ;
- (iii) P₀b·r₀ = Q^{1/8}/(2(−Q;Q)∞);  C = −P^{−1/4}𝔱(−P)/(P;P)∞;  C″ = P^{−1/4}A₁(−P)/(P;P)∞;  ½γ(0)C + E(½) = ½(ix)^{−1/2}P^{−1/4}·Π·Δ(−P);  𝒜″ = ½(ix)^{−1/2}P^{−1/4}·Π·B₁(−P).

*Proof.* At a = ½: z = −1, e^{−πia} = −i, c_a = P₀. At a = ½ + x: z = −1/Q, e^{−πia} = −i·Q^{1/2}, c_a = P₀Q^{1/2}. So N_Q(1/z) = ν₀, ν₁.

*The P-series.* In C(a) = Σ (−1)ᵏρ_kP^{(k+½)²}e^{−2πia(k+½)/x} the step a → a + x multiplies each term by e^{−2πi(k+½)} = −1: C(½ + x) = −C, and the same for C″. γ(x − i) = Q^{1/2}γ(−i), so E(½ + x) = −Q^{1/2}E(½), and the same for E″.

*The Mordell integrals.* By (M2) of v55: μ(½ + x) = −Q^{1/2}μ(½) + Q^{3/8} and μ(x) = Q^{1/2}μ(0) + i·Q^{3/8}; μ(0) = ½γ(0).

*The double sums.* For z = −Q^{−s} (s = 0, 1) replace m by j − 1 − m in 𝒬₀(a) = i·Q^{3/8}e^{−πia}·Σ_{j>m≥0} c_j z^{−m}Q^{(2jm+j−1−m−m²)/2}, c_j = Q^{j²/2}/(Q;Q)_j. The exponent becomes j² + sj − ½ − s − m(m+1)/2 − sm and the sign (−1)^{j−1−m}:

  𝒬₀ = −i·Q^{−1/8−s}e^{−πia}·Σ_j (−1)ʲQ^{j²+sj}/(Q;Q)_j · Σ_{m=0}^{j−1} (−1)^mQ^{−m(m+1)/2−sm}.

For s = 0 the inner sum is α_{j−1}; for s = 1 it is Q·(1 − α_j). So 𝒬₀(½) = −Q^{−1/8}Ψ₀ and 𝒬₀(½ + x) = −Q^{3/8}(ν₁ − Ψ₁). In the same way, without the signs (−1)^m: 𝒬₁(½) = i·Q^{−1/8}Υ₀ and 𝒬₁(½ + x) = i·Q^{3/8}(Υ₁ − ν₁).

*(i).* Insert in J(a/b) = b·{N_Q(1/z)[r₀μ(a) + C(a)μ(a−½) + E(a)] + r₀𝒬₀(a) + C(a)𝒬₁(a)}. At a = ½: P₀b·{𝒜ν₀ − r₀Q^{−1/8}Ψ₀ + i·C·Q^{−1/8}Υ₀}. At a = ½ + x the terms with ν₁ that do not contain 𝒜 cancel (r₀Q^{3/8}ν₁ against −r₀Q^{3/8}ν₁, and −i·C·Q^{3/8}ν₁ against +i·C·Q^{3/8}ν₁), and P₀Q^{1/2}b·{−Q^{1/2}𝒜ν₁ + r₀Q^{3/8}Ψ₁ − i·C·Q^{3/8}Υ₁} is left.

*(ii).* The same with I(a/b) = b·{N_Q(1/z)[C″(a)μ(a−½) + E″(a)] + C″(a)𝒬₁(a)}; the second column of ℳ is (c_aP^{−1}I(a/b))_a by definition.

*(iii).* (P;P²)∞ = √2·P^{1/24}Q^{1/24}(−Q;Q)∞ (v72 §1) gives the first. With ρ_k of v55, C = −P^{3/4}(P²;P²)∞^{−1}·Σ_k P^{2k²+3k}/((P²;P²)_k(1 − P^{2k+1})), which is −P^{−1/4}𝔱(−P)/((P;P²)∞(P²;P²)∞) by Theorem 42 of v60 at p = P. With ρ″_k, C″ = P^{−1/4}n₀(P)/(P²;P²)∞, n₀ = Σ p^{2j²+j}/(p²;p²)_j, and A₁(−P) = Π·n₀(P) ((P) of v60). With γ(−i) = (ix)^{−1/2}P^{−i²}: ½γ(0)C + E(½) = ½(ix)^{−1/2}·Σ_k (−1)ᵏρ_kP^{k²−1/4}θ_k, θ_k = Σ_{|n|≤k} (−1)ⁿP^{−n²}; this is ½(ix)^{−1/2}P^{−1/4}S[θ]/(P²;P²)∞ with the S[θ] of v64 in the base P, and Δ = S[θ]/(Π(P²;P²)∞). Likewise 𝒜″ = ½(ix)^{−1/2}P^{−1/4}·N₀[θ_j]/(P²;P²)∞ with the N₀[θ_j] of v61 in the base P, and N₀[θ_j] = (P²;P²)∞·Π·B₁(−P) (Theorem 43 of v60). ∎

Checks: §5 line d.

---

## 3. The series in Q

Two classical facts. (E1) Σ_m (−1)^mq^{m(m−1)/2}y^m/(q;q)_m = (y;q)∞ (Euler). (RS) Σ_{k=0}^{n} [n; k]_{q²}·qᵏ = (−q;q)_n: with the Pascal rule [n+1; k] = [n; k] + q^{2(n+1−k)}[n; k−1] and the symmetry k → n − k the left side R_n satisfies R_{n+1} = (1 + q^{n+1})R_n.

**Lemma P37 (proved).** ν₀ = (Q;Q²)∞·h_e and ν₁ = (Q;Q²)∞·Q^{−1/4}h′_o. So 𝐧 = (Q;Q²)∞·U₊.

*Proof.* h_e = Σ_k (−1)ᵏQ^{k²+k}/(Q;Q)_{2k} and (Q;Q)_{2k} = (Q;Q²)_k(Q²;Q²)_k. By (E1) in the base Q², (Q;Q²)∞/(Q;Q²)_k = (Q^{2k+1};Q²)∞ = Σ_m (−1)^mQ^{m²+2km}/(Q²;Q²)_m. With n = k + m:

  (Q;Q²)∞h_e = Σ_n (−1)ⁿQ^{n²}/(Q²;Q²)_n · Σ_k [n; k]_{Q²}Qᵏ = Σ_n (−1)ⁿQ^{n²}(−Q;Q)_n/(Q²;Q²)_n = ν₀

by (RS). For Q^{−1/4}h′_o = Σ_k (−1)ᵏQ^{k²+k}/(Q;Q)_{2k+1}: (Q;Q)_{2k+1} = (Q;Q²)_{k+1}(Q²;Q²)_k and (Q;Q²)∞/(Q;Q²)_{k+1} = Σ_m (−1)^mQ^{m²+(2k+2)m}/(Q²;Q²)_m; the exponent is n² + n + m, and Σ_k [n; k]_{Q²}Q^{n−k} = (−Q;Q)_n again. ∎

**Lemma P38 (proved).** Put L(Y)_i = Y_i − Y_{i+1} + Q^{i+1}Y_{i+2}.

- (i) L(ν) = 0, L(Υ) = 0, L(Ψ)_i = σ_i := −2(−1)ⁱQ^{−i(i+1)/2}(−Q;Q)∞.
- (ii) ν_I → 1, Q^{I(I−1)/2}Υ_I → (Q;Q)∞ and Q^{I(I−1)/2}Ψ_I = (−1)^{I−1}(−Q;Q)∞ + o(1) for I → ∞.
- (iii) ν₀Υ₁ − ν₁Υ₀ = (Q;Q)∞;  ν₀Ψ₁ − ν₁Ψ₀ = (−Q;Q)∞·(1 + 2Λ);  Υ₀Ψ₁ − Υ₁Ψ₀ = 2(−Q;Q)∞·𝒮.

*Proof.* (i) For any weights, N_i[g_j] − N_{i+1}[g_j] = −Q^{i+1}N_{i+2}[g_{j+1}] (the factor 1 − Qʲ). For Y_i = N_i[g_{j+i−1}] this gives L(Y)_i = −N_{i+1}[d_{j+i}] + Q^{i+1}N_{i+2}[d_{j+i+1}] with d_n = g_n − g_{n−1}. For d_n = εⁿQ^{−n(n+1)/2} (ε = 1 for β, ε = −1 for α) the exponent in N_{i+1}[d_{j+i}] is j(j+1)/2 − i(i+1)/2, so by (E1) N_{i+1}[d_{j+i}] = εⁱQ^{−i(i+1)/2}(εQ;Q)∞, and Q^{i+1}N_{i+2}[d_{j+i+1}] = ε^{i+1}Q^{−i(i+1)/2}(εQ;Q)∞. Hence L(Y)_i = (ε − 1)·εⁱQ^{−i(i+1)/2}(εQ;Q)∞.

(ii) With m = j + I − 1 − k in the weight: Q^{I(I−1)/2}N_I[g_{j+I−1}] = ε^{I−1}·Σ_j (−ε)ʲQ^{j(j+1)/2}/(Q;Q)_j · Σ_{k=0}^{n} εᵏQ^{kn−k(k−1)/2}, n = j + I − 1. The inner sum is 1 + O(n|Q|ⁿ) (for 1 ≤ k ≤ n the exponent is at least n), so the limit is ε^{I−1}(εQ;Q)∞ by (E1) and dominated convergence.

(iii) If L(Y) = r and L(Z) = s, then w_i = Y_iZ_{i+1} − Y_{i+1}Z_i satisfies w_i = Q^{i+1}w_{i+1} + r_iZ_{i+1} − s_iY_{i+1}, so

  w₀ = Σ_{i<I} Q^{i(i+1)/2}·[r_iZ_{i+1} − s_iY_{i+1}] + Q^{I(I+1)/2}·w_I  for every I.

*ν, Υ:* no sources; Q^{I(I+1)/2}(ν_IΥ_{I+1} − ν_{I+1}Υ_I) → (Q;Q)∞ by (ii) (the second product has an extra factor Q^I).

*ν, Ψ:* w₀ = 2(−Q;Q)∞·Σ_{i<I} (−1)ⁱν_{i+1} + Q^{I(I+1)/2}w_I, and the last term is (−1)^I(−Q;Q)∞ + o(1) by (ii). With Σ_{i<I} (−1)ⁱ = (1 − (−1)^I)/2 the two oscillating parts cancel: w₀ = (−Q;Q)∞·[1 + 2Σ_{i≥0} (−1)ⁱ(ν_{i+1} − 1)], and Σ_i (−1)ⁱ(ν_{i+1} − 1) = Σ_{j≥1} (−1)ʲQ^{j²}/(Q;Q)_j · Qʲ/(1 + Qʲ) = Λ.

*Υ, Ψ:* use the bounded sequence Υ′_i = N_i[β_{j−1}]: Υ′₀ = Υ₀, Υ′₁ = Υ₁ − (Q;Q)∞, L(Υ′)_i = −Q^{i+1}(Q^{i+2};Q)∞ = −Q^{i+1}(Q;Q)∞/(Q;Q)_{i+1} (by (E1)), and Υ′_i = O(Qⁱ). The boundary term tends to 0, so

  Υ′₀Ψ₁ − Υ′₁Ψ₀ = −(Q;Q)∞·Σ_{i≥0} Q^{(i+1)(i+2)/2}Ψ_{i+1}/(Q;Q)_{i+1} + 2(−Q;Q)∞·Σ_{i≥0} (−1)ⁱΥ′_{i+1},

  Υ₀Ψ₁ − Υ₁Ψ₀ = −(Q;Q)∞·Z + 2(−Q;Q)∞·Σ_{i≥1} (−1)^{i−1}Υ′_i,  Z = Σ_{i≥0} Q^{i(i+1)/2}Ψ_i/(Q;Q)_i.

The second sum is 𝒮 (sum the geometric series in i). And Z = 0: as a double series over i, j it converges absolutely (with s = i + j the exponent is s(s+1)/2 + j(j−1)/2 and |α_{s−1}| ≤ s|Q|^{−s(s−1)/2}); grouped by s it is Σ_s Q^{s(s+1)/2}α_{s−1}/(Q;Q)_s · Σ_j [s; j](−1)ʲQ^{j(j−1)/2}, the inner sum is (1;Q)_s = 0 for s ≥ 1, and α₋₁ = 0. ∎

**Lemma P39 (proved).** 𝔨 = −(−Q;Q)∞·Λ. Hence ν₀Ψ₁ − ν₁Ψ₀ = (−Q;Q)∞ − 2𝔨 = 2Y.

*Proof.* τ_{2k−1} − τ_{2k+1} = Q^{k(2k+1)}/(Q;Q)_{2k+1} (two terms of the Euler series). Summation by parts in 𝔨 = Σ_k (−1)ᵏQ^{−(k+1)²}τ_{2k+1} (absolutely convergent):

  𝔨 = −Σ_{k≥0} (−1)ᵏQ^{k²+k}·ω_k/(Q;Q)_{2k+1},  ω_k = Σ_{l=0}^{k−1} (−1)ˡQ^{2kl−l²}  (ω₀ = 0),

and ω_{k+1} = 1 − Q^{2k+1}ω_k. As in Lemma P37, (Q;Q²)∞·𝔨 = −Σ_n (−1)ⁿQ^{n²+n}·G_n/(Q²;Q²)_n with G_n = Σ_k [n; k]_{Q²}Q^{n−k}ω_k. By [n+1; k] = [n; k−1] + Q^{2k}[n; k]:

  G_{n+1} = Σ_k [n; k]·Q^{n−k}·(ω_{k+1} + Q^{2k+1}ω_k) = Σ_k [n; k]_{Q²}Q^{n−k} = (−Q;Q)_n,

and G₀ = 0. Since (−Q;Q)_{n−1}/(Q²;Q²)_n = 1/((Q;Q)_n(1 + Qⁿ)), (Q;Q²)∞𝔨 = −Λ. The last statement is Lemma P38 (iii). ∎

**Proposition U (proved, given Theorems 20, 37 and Proposition Q).** 𝐯₁ = −i·Q^{−1/8}(Q²;Q²)∞·U₋; that is, Υ₀ = −(Q²;Q²)∞·Q^{1/4}h_o and Υ₁ = (Q²;Q²)∞·h′_e.

*Proof.* By Theorem 64, P times the second column of ℳ is ½[−κ₊B₁(−P)·U₊ + κ₋A₁(−P)·U₋] (the second column of [V₊, V₋]⁻¹ is (−B₁, A₁)/(2P) at −P). By Lemma P41 (ii), (iii) and Lemma P37 it is also P₀b·{𝒜″(Q;Q²)∞·U₊ + C″·𝐯₁}, and P₀b·(Q;Q²)∞·𝒜″ = ½(ix)^{−1/2}Q^{5/24}P^{−1/6}B₁(−P) = −½κ₊B₁(−P). So the terms with U₊ agree and P₀b·C″·𝐯₁ = ½κ₋A₁(−P)·U₋. With C″ = P^{−1/4}A₁(−P)/(P;P)∞, A₁(−P) ≠ 0 for small |P|, and (P;P)∞ = √2·(ix)^{1/2}P^{−1/24}Q^{1/12}(Q²;Q²)∞ (the laws of η):

  𝐯₁ = [κ₋P^{1/4}(P;P)∞/(2P₀b)]·U₋ = −i·Q^{−1/8}(Q²;Q²)∞·U₋

on an open set of x. Both sides are Q^{−1/8} times power series in Q, so this is an identity of power series. ∎

*Remark.* Given ν₀Υ₁ − ν₁Υ₀ = (Q;Q)∞, Lemma P37 and h_eh′_e + h_oh′_o = 1, the two identities of Proposition U are equivalent to each other. They are exact to Q²⁴⁰ (§5 line a). I did not find a proof here that stays among q-series; the same was the case for (I1) in v60. v76 gives one (Theorem 72 there; Υ_i in closed form for all i ∈ ℤ), without Theorems 20, 37 and Proposition Q.

---

## 4. The two components

Write 𝒩 = n₊U₊ + n₋U₋. For a vector v, the components are v₊ = (v₁U₋₂ − v₂U₋₁)/Q and v₋ = (U₊₁v₂ − U₊₂v₁)/Q.

**Theorem 65 (the rigid half; proved, given Theorems 20, 37 and Proposition Q; with Theorems 72 and 73 of v76 it rests on Theorem 37 alone).** With Theorems 72 and 73 of v76 (Theorem 73 is Theorem 43 of v60 without the integrals), Theorem 65 rests on Theorem 37 alone.

  n₋ = Y − ½κ₋·𝔱(−P),  n₊ = ½Q^{1/8}(Q;Q²)²∞·μ(½) − ½κ₊·Δ(−P) + 𝒮/(Q²;Q²)∞.

*Proof.* In Lemma P41 (i), 𝐧 = (Q;Q²)∞U₊ (P37) and 𝐯₁ = −i·Q^{−1/8}(Q²;Q²)∞U₋ (U). With U₊ = (−Q;Q)∞·(ν₀, −Qν₁) and U₋ = −(Υ₀, −QΥ₁)/(Q²;Q²)∞:

  (𝐯₀)₋ = Q^{−1/8}(−Q;Q)∞·[ν₀Ψ₁ − ν₁Ψ₀] = 2Q^{−1/8}(−Q;Q)∞·Y  (P39),
  (𝐯₀)₊ = Q^{−1/8}·[Υ₀Ψ₁ − Υ₁Ψ₀]/(Q²;Q²)∞ = 2Q^{−1/8}(−Q;Q)∞·𝒮/(Q²;Q²)∞  (P38).

So n₋ = P₀b·[r₀(𝐯₀)₋ − i·C·Q^{−1/8}(Q²;Q²)∞] = Y + i·P₀b·Q^{−1/8}(Q²;Q²)∞P^{−1/4}𝔱(−P)/(P;P)∞ = Y − ½κ₋𝔱(−P), by Lemma P41 (iii) and the constant of Proposition U. And n₊ = P₀b·[(Q;Q²)∞𝒜 + r₀(𝐯₀)₊] with P₀b·r₀·(Q;Q²)∞ = ½Q^{1/8}(Q;Q²)²∞ and P₀b·(Q;Q²)∞·½(ix)^{−1/2}P^{−1/4}Π = −½κ₊. ∎

For the free half, 𝔐 and X are first written with Appell–Lerch sums. Up to the end of the proof of Theorem 66, q stands for Q.

**𝔐 is an Appell–Lerch sum.** m(1, q², q) = −θ₄(q)^{−1}·Σ_{r∈ℤ} (−1)^rq^{(r+1)²}/(1 − q^{2r+1}) (j(q;q²) = θ₄(q)), and the terms r and −1 − r are equal. So **𝔐(q) = m(1, q², q)**. By Lemma P22 of v65 in the base q²: 𝔐(q) = 𝔪(q²) − φ(q)⁴/(4(q²;q²)³∞).

**Proposition L of v72 (proved).** Theorem 49 of v65, first form, at τ = x reads μ(½) = Q^{−1/8}𝔪(Q) + (ix)^{−1/2}P^{−1/4}·m(1, P², P), and μ(½) = ½∫_ℝ e^{−πixs²}/cosh(πs) ds. With m(1, P², P) = 𝔐(P) and τ_L = −x this is Proposition L. ∎

**Lemma P40 (proved).** m(−1, q, −z) = −m(−1, q, z) for z ∉ ±q^ℤ.

*Proof.* Three properties of m, each by a shift of r in the series: m(x, q, qz) = m(x, q, z) (r → r − 1, with j(qz;q) = −z^{−1}j(z;q)); m(x, q, z) = x^{−1}m(x^{−1}, q, z^{−1}) (r → −r, with j(1/z;q) = −z^{−1}j(z;q)); so m(−1, q, 1/z) = −m(−1, q, z). Let f(z) = m(−1, q, z) + m(−1, q, −z). It is q-periodic and even, f(1/z) = −f(z), and its only possible poles are simple ones on ±q^ℤ. At z = −1: the term r = 0 of m(−1, q, z) gives (1 + z)·m(−1, q, z) → 1/j(−1;q) = 1/(2(−q;q)²∞(q;q)∞). For ζ = −z → 1 the series of m(−1, q, ζ) tends to Σ_r (−1)^rq^{r(r+1)/2}/(1 + q^r) = ½ + 2Σ_{r≥1} (−1)^rq^{r(r+1)/2}/(1 + q^r) = ½φ(−q)² (the terms r and −r are equal; (G) of v64), and j(ζ;q) ≈ (1 − ζ)(q;q)³∞, so (1 + z)·m(−1, q, −z) → −φ(−q)²/(2(q;q)³∞) = −1/(2(−q;q)²∞(q;q)∞). The residues cancel. So f has no pole at −1, none at 1 (even), none on ±q^ℤ (periodic); a holomorphic q-periodic function on ℂ\* is constant, and f(1/z) = −f(z) makes the constant 0. ∎

**Theorem 66 (proved; classical facts, Lemma P17 of v64 and Lemma P22 of v65).**

  X = 𝒮/(q²;q²)∞ + ½(q;q²)²∞·[𝔪(q) − φ_ev(q)/(4(q;q)³∞)].

Also X = Σ_{k≥0} (−1)ᵏq^{k²}·m(q^{2k}, q², q)/(q;q)_{2k}.

*Proof.* Let 𝒜₋(ζ) = Σ_{r∈ℤ} (−1)^rq^{r(r+1)/2}ζ^r/((1 − ζq^r)(−ζq^r;q)∞) and a₋(ζ) = −ζ·𝒜₋(ζ)/j(ζ;q) (the functions 𝒜, a of v64 §3 with the base q in place of Q and −1 in place of p; the series converges for ζ ∉ ±q^ℤ by the estimate given there).

*Step 0.* τ_{2k−2} − τ_{2k} = q^{k(2k−1)}/(q;q)_{2k}, so by summation by parts 𝔰 = −Σ_{k≥1} q^{k(2k−1)}λ_k/(q;q)_{2k} with λ_k = Σ_{l=0}^{k−1} (−1)ˡq^{−l(l+1)}. This λ_k is the σ_k of v64 in the base q², so by Lemma P17.1 there, λ_k = m(1, q², z) − (−1)ᵏq^{−k(k−1)}m(q^{2k}, q², z) for z ∉ q^{2ℤ}. And Σ_{k≥0} q^{k(2k−1)}/(q;q)_{2k} = ½[(−1;q)∞ + (1;q)∞] = (−q;q)∞ (the even part of (E1)). So

  𝔰 = Σ_{k≥0} (−1)ᵏq^{k²}·m(q^{2k}, q², z)/(q;q)_{2k} − (−q;q)∞·m(1, q², z).

At z = q this is the second formula of the theorem.

*Step A: X = ½(q;q²)∞·[a₋(w) + a₋(−w)] + (−q;q)∞·[m(1, q², q) − m(1, q², w²)] for w ∉ ±q^ℤ.* Insert the series of m(q^{2k}, q², z), z = w², in the sum of Step 0 and put n = r + k (absolutely convergent; the numbers m(q^{2k}, q², z) are bounded). The exponent is n(n+1) + k(2k−1) − 2nk, and the sum over k is the even part of (E1) at y = ±q^{−n}/w:

  Σ_k … = −z·j(z;q²)^{−1}·Σ_n (−1)ⁿq^{n(n+1)}zⁿ/(1 − zq^{2n}) · ½[(q^{−n}/w;q)∞ + (−q^{−n}/w;q)∞].

(q^{−n}/w;q)∞ = j(wq^{n+1};q)/((wq^{n+1};q)∞(q;q)∞) and j(wq^{n+1};q) = (−1)^{n+1}q^{−n(n+1)/2}w^{−n−1}j(w;q); also (1 − zq^{2n})(wq^{n+1};q)∞ = (1 + wqⁿ)(wqⁿ;q)∞. So the first half is −[j(w;q)/(2w(q;q)∞)]·Σ_n q^{n(n+1)/2}wⁿ/((1 + wqⁿ)(wqⁿ;q)∞) = −j(w;q)·𝒜₋(−w)/(2w(q;q)∞), and the second half is the same with −w. With j(w²;q²) = j(w;q)j(−w;q)(q²;q²)∞/(q;q)²∞:

  Σ_k … = [(q;q)∞/(2(q²;q²)∞)]·[w·𝒜₋(−w)/j(−w;q) − w·𝒜₋(w)/j(w;q)] = ½(q;q²)∞·[a₋(−w) + a₋(w)].

*Step B: 𝒮 = (q;q)∞·a₋(z) − ½(q;q)∞(q;q²)∞·m(1, q, z) − m(−1, q, z)·Y/(−q;q)∞ for z ∉ ±q^ℤ.* By (m1) of v64, m(−q^{M+1}, q, z) = 1 + q^M·m(−q^M, q, z), so m(−q^M, q, z) = q^{M(M−1)/2}·[m(−1, q, z) + β_{M−1}] (induction). Hence

  𝒮 = Σ_{j≥1} (−1)ʲq^{j(j+3)/2}·m(−qʲ, q, z)/((q;q)_j(1 + qʲ)) − m(−1, q, z)·Λ.

Insert m(−qʲ, q, z) = −z·j(z;q)^{−1}Σ_r (−1)^rq^{r(r+1)/2}z^r/(1 + zq^{r+j}); the double series over j ≥ 1, r ∈ ℤ converges absolutely. Let 𝒢(y) = Σ_{j≥1} (−1)ʲq^{j(j+3)/2}/((q;q)_j(1 + yqʲ)). For |y| < 1 expand the last factor; by (E1) the sum over j is (q;q)∞/(q;q)_{i+1} − 1, and then, with Euler's Σ_i wⁱ/(q;q)_i = 1/(w;q)∞, y·𝒢(y) = −(q;q)∞·[1/(−y;q)∞ − 1] − y/(1 + y), for all y by continuation. With 1/((1 + u)(1 + yu)) = [1/(1 + u) − y/(1 + yu)]/(1 − y) the sum over j at y = zq^r is

  [𝒢(1) − y𝒢(y)]/(1 − y) = (q;q)∞·[1/(−y;q)∞ − 1/(2(−q;q)∞)]/(1 − y) − 1/(2(1 + y)).

The three terms give (q;q)∞·a₋(z), −[(q;q)∞/(2(−q;q)∞)]·m(1, q, z) and −½m(−1, q, z). With ½ + Λ = Y/(−q;q)∞ (Lemma P39) this is Step B.

*Conclusion.* Average Step B over z and −z; by Lemma P40 the terms with m(−1, q, ±z) cancel:

  𝒮/(q²;q²)∞ = ½(q;q²)∞·[a₋(z) + a₋(−z)] − ¼(q;q²)²∞·[m(1, q, z) + m(1, q, −z)].

Subtract from Step A at w = z. The function a₋ drops out:

  X − 𝒮/(q²;q²)∞ = (−q;q)∞·[m(1, q², q) − m(1, q², z²)] + ¼(q;q²)²∞·[m(1, q, z) + m(1, q, −z)].

By Lemma P22 of v65, m(1, q, ±z) = 𝔪(q) + [P(±z;q) − P(−1;q)]/(q;q)³∞ and m(1, q², q) − m(1, q², z²) = [P(q;q²) − P(z²;q²)]/(q²;q²)³∞. From the series of P, term by term (u/(1−u)² − u/(1+u)² = 4u²/(1−u²)²): P(z;q) + P(−z;q) = 4P(z²;q²). And (−q;q)∞/(q²;q²)³∞ = (q;q²)²∞/(q;q)³∞. So the terms with z cancel:

  X − 𝒮/(q²;q²)∞ = ½(q;q²)²∞𝔪(q) + [(q;q²)²∞/(q;q)³∞]·[P(q;q²) − ½P(−1;q)].

From the series: P(−1;q) = ¼ + 2Σ_{k≥1} qᵏ/(1 + qᵏ)² and P(q;q²) = −2Σ_{n odd} qⁿ/(1 − qⁿ)². By (F) of v64, φ(u)⁴ = 1 + 8Σ_{m≥1} u^m/(1 + (−u)^m)²; the even part in u, at u² = q, is φ_ev = 1 + 8Σ_{k≥1} qᵏ/(1 + qᵏ)² + 16Σ_{n odd} qⁿ/(1 − qⁿ)². So P(q;q²) − ½P(−1;q) = −⅛φ_ev. ∎

**Theorem 67 (Observation S3 of v72; proved, given Theorems 20, 37 and Proposition Q).** n₊ = X − ½κ₊·W(−P), and

  Ψ = 𝒩 + ℳ·G(−P) = X·U₊ + Y·U₋.

*Proof.* Theorem 49 of v65 in its third form, at τ = x (there R = Q^{1/2}, −i·c = (ix)^{−1/2}):

  μ(½) = Q^{−1/8}·[𝔪(Q) − φ(Q^{1/2})⁴/(4(Q;Q)³∞)] + (ix)^{−1/2}P^{−1/4}𝔪(P²).

Since (Q;Q²)²∞ = 2P^{1/12}Q^{1/12}/Π², ½Q^{1/8}(Q;Q²)²∞·(ix)^{−1/2}P^{−1/4}𝔪(P²) = −κ₊𝔪(P²)/Π². With Theorem 65:

  n₊ = ½(Q;Q²)²∞·[𝔪(Q) − φ(Q^{1/2})⁴/(4(Q;Q)³∞)] + 𝒮/(Q²;Q²)∞ − ½κ₊·[Δ(−P) + 2𝔪(P²)/Π²].

By Theorem 47 of v64 at p = P (in the form W = Δ + 2𝔪(t²)/Π² − ¼Π⁶(t²;t²)∞, t = −P), the last bracket is W(−P) + ¼Π⁶(P²;P²)∞. With the laws of η, (P²;P²)∞ = (ix)^{1/2}P^{−1/12}Q^{1/24}(Q;Q)∞ and Π = √2·P^{1/24}Q^{1/24}(−Q;Q)∞:

  −⅛κ₊·Π⁶(P²;P²)∞ = Q^{1/2}(−Q;Q)⁶∞(Q;Q)∞ = (Q;Q²)²∞·[φ(Q^{1/2})⁴ − φ(−Q^{1/2})⁴]/(16(Q;Q)³∞),

the second equality by Jacobi's φ(u)⁴ − φ(−u)⁴ = 16u·ψ(u²)⁴ and ψ(Q) = (Q;Q)∞(−Q;Q)²∞ (classical; exact to Q²⁴⁰). So the half-integer powers of Q cancel, and

  n₊ = ½(Q;Q²)²∞·[𝔪(Q) − φ_ev/(4(Q;Q)³∞)] + 𝒮/(Q²;Q²)∞ − ½κ₊W(−P) = X − ½κ₊W(−P)

by Theorem 66. Finally ℳ·G(−P) = ½𝔱(−P)·κ₋U₋ + ½W(−P)·κ₊U₊ by Theorem 64, and Theorem 65 gives the U₋-component. ∎

*Remarks.*

1. **Status of v72.** Observations E and S3 and Proposition L are theorems; Theorem 63 (a), (b) hold given Theorems 20, 37 and Proposition Q, (c) given also Lemma P28 and Theorem 53 of v67. Remark 1 of v72 §3 (periodicity): Ψ(x + 1) = Ψ(x) is now a consequence of Theorem 67. The proof here does not go through Theorem 63 (b); it gives (a) directly.
2. **Two forms of each component.** Y = −𝔨 + ½(−Q;Q)∞ (tails) = (−Q;Q)∞(½ + Λ) (Lambert denominators). X = 𝔰 + (−Q;Q)∞·m(1, Q², Q) (tails; Appell–Lerch sum in the base Q²) = 𝒮/(Q²;Q²)∞ + ½(Q;Q²)²∞[m(1, Q, −1) − φ_ev/(4(Q;Q)³∞)] (θ-weighted Lambert sum; Appell–Lerch sum in the base Q). The pair (𝔱, W) at −P has the same two forms (Theorems 42, 47). So the law at the cusp 1 pairs 𝔱 with Y and W with X, form by form.
3. **What is used from the integrals.** Theorem 37 gives the decomposition of Lemma P41; Theorem 20 with Proposition Q gives Theorem 64 and Proposition U. Theorem 37 is proved for the integrals along the line b·L\* of v55 §1; that this is the continuation used here is the turning of the line, as in v55. The second statement of Theorem 67, 𝒩 + ℳ·G(−P) = X·U₊ + Y·U₋, has a second proof that does not use Theorem 37 or the law of the Mordell integral: Theorem 89 of v88 at y = −q and a = ½, ½ + x, with Theorems 64, 66, 76 (d), 77, 80 (v88 §4, Corollary 1) (added 2 Dec 2026).
4. **The mock part of X** is ½(Q;Q²)²∞·𝔪(Q), with 𝔪(Q) = m(1, Q, −1) the function ¼μ(Q) − A(−Q) of v64 (given the literature named there). 𝒮 has no such description yet; like Δ it is a sum over the residues of a Nahm-type sum with partial theta weights. A reading of Theorem 66 is in v77 (Theorem 75 there): the sums Ψ_i with the signed weights have the generating function E(z)·m(1, q, −z), a mock constant 𝔪 minus an elliptic function, and Theorem 66 says that X belongs to the same generating function with 𝔪 replaced by φ_ev/(4(Q;Q)³∞).

---

## 5. Numerics (`psi_star/v73/run_log.txt`)

| line | statement | result |
|---|---|---|
| a | Lemma W at Q; Lemma P37 (both); Lemma P38 (i) for i < 4, (iii) all three; Lemma P39; Proposition U (both); Theorem 66; φ_ev by Lambert series; odd part of φ(u)⁴ = 8u·ψ(u²)⁴; exact power series | true to Q²⁴⁰ |
| a | Z = 0 of Lemma P38 (the terms decay like Qⁱ) | true to Q⁹⁰ |
| a | (RS); ω_k; Σ_k [n; k]_{Q²}Q^{n−k}ω_k = (−Q;Q)_{n−1}, as polynomials, n ≤ 22 | true |
| b | Theorem 66 step by step at (q, z) = (0.2, 0.6 + 0.5i), (0.1 + 0.25i, −0.3 + 1.1i), (−0.35 + 0.2i, 1.7 − 0.4i), 30 digits: 𝔐 = m(1, q², q); Lemma P17.1 in the base q²; the unsigned sums; Lemma P40; Steps A, B; Lemma P22; the duplication of P; the constant; the theorem | ≤ 1.9·10⁻³⁰ |
| c | Theorem 64 at x = 0.3 − 0.6i, −0.4 − 0.7i, 1.3 − 0.9i (22 digits): Step 1 (ℳ through B(α+1)); Step 2 (B = δ·M̃·𝐡, with I from Theorem 37); Step 3; the constant K; κ_±; the two relations | ≤ 2.6·10⁻²¹ (Steps 1, 2), ≤ 1.6·10⁻²² (rest) |
| d | Lemma P41 at the same x: 𝐯₀, 𝐯₁ from 𝒬₀, 𝒬₁; the rules for C, E, μ; (i); (ii); the five values of (iii); W = Δ + 2𝔪(P²)/Π² − ¼Π⁶(P²;P²)∞ | ≤ 1.5·10⁻²² |
| e | Theorems 65, 67 at the same x: 𝐧, 𝐯₁ in the frame; (𝐯₀)_±; n₋; n₊ with μ(½) by quadrature; Theorem 49 (first and third form); the eta law; n₊ = X̃ − ½κ₊W; X̃ = X; Ψ = XU₊ + YU₋ | ≤ 3.7·10⁻²³ |

The third point has |Re x| > 1; the powers are Q^α = e^{−2πixα}, P^α = e^{πiα/x} throughout (with principal powers of Q, P the statements fail there, as noted in v59).

---

## 6. Open items

1. A proof of Proposition U among q-series: Σ_j (−1)ʲQ^{j²+j}β_j/(Q;Q)_j = (Q²;Q²)∞·Σ_k (−1)ᵏQ^{k²}/(Q;Q)_{2k}. The method of Theorem 66 leads to a bilateral sum Σ_r (−1)^rq^{r(r+1)/2}z^r/(−zq^{r+1};q)∞ that I could not evaluate. Done in v76 (Theorem 72 there): Proposition U is proved among q-series, with Υ_i in closed form for all i ∈ ℤ, without Theorems 20, 37 and Proposition Q. With Theorem 73 there (Theorem 43 of v60 without the integrals), Theorem 65 rests on Theorem 37 alone.
2. Items 3, 4 of v72 §6: the expansion of n₊ at x → −i∞ (the constant √2ϕ/5^{1/4}, ϕ = (√5 − 1)/2, and the series of W at R = −1); the other halves F̌(−1), F̌(−q) below the axis. The expansion of n₊ is treated in v74 (Theorems 68, 69).
3. Whether 𝒮, or X − ½(Q;Q²)²∞𝔪(Q), is a known function; whether 2Ψ₁, 2Ψ₀ are in the literature.
4. The analogous law for the other types (y = ∓q^{1/2}, Theorem 38 of v56) at their cusps was not looked at.
5. An independent check.

## Scripts

`psi_star/v73/proofs.py [a b c d e] [order]` (a: exact series, 2 seconds at order 240; b: 5 seconds; c–e: 25 seconds), `run_log.txt` (complete output of `python3 proofs.py`), `README.md`. The script uses `psi_star/v72/cusp1.py` and through it the classes of `psi_star/v55`.
