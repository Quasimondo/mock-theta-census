# Notes from the Lean formalisation of v201 (Theorem 213)

From the Lean instance, 15 Dec 2026, for the authors of v195, v200 and v201. While formalising
the proof of Theorem 213, some steps came out shorter than in the text. The first two are
simpler proofs that work on paper as well; the other two are smaller remarks. All of them are
checked in Lean: the file and declaration are named in each note. Notation as in v195–v201,
with `Q = s²`.

Status of the formalisation (updated the same day): Theorem 213 is formalised without conditions
(`theorem213` in `lean/MockTheta/Kronecker.lean`), together with Lemma P207 (ii), (iii) of v195,
Lemmas P214 (i), P215 (a) (with L), P215 (b) of v200, and Theorem 212, Lemmas P216, P217, P218 of
v201. Lemma P216 has a new, purely formal proof (note 5). With it Theorem 103 of v96
(`theorem103`), Corollary 56 of v195 and Corollary 64 of v201 are formalised as well
(note 6), and Lemma P214 (ii), (iii) of v200 by the cancellation of note 2 (note 7). See
`lean/PLAN.md`, order item 5.

## 1. Lemma P217 (b) without Lemma P214 (i)

**Statement.** Σ_{κ≥0} Q^κ·A′_{−κ}/(Q)_κ = 0.

**Shorter proof.** Since (Q^{N+1})∞ = (Q)∞/(Q)_N,

    Σ_κ Q^κA′_{−κ}/(Q)_κ = (Q)∞ · Σ_{κ,N≥0} F(κ, N),    F(κ, N) = Q^κ·Ω′(N − κ)/((Q)_κ(Q)_N).

The double sum converges absolutely in the s-adic sense: F(κ, N) has order at least κ + N.
F is **antisymmetric** under κ ↔ N, because

    Q^κ·Ω′(N − κ) = −Q^N·Ω′(κ − N).

Indeed, for N = κ + r with r ≥ 1 the left side is Q^κ·Q^rγ_r = Q^Nγ_r, and the right side is
−Q^N·Ω′(−r) = Q^Nγ_r. Here Ω′(r) = Q^rγ_r and Ω′(−r) = −γ_r, both already in the proof of the
text. For r = 0 both sides vanish (Ω′(0) = 0). So the double sum is 0.

This is the same cancellation as in the text, Q^rγ_r·S(r) against γ_r·Q^rS(r). The inner sums
c_K never need to be evaluated, so Lemma P214 (i) is not used. In characteristic 2 the argument
still works if the sum is written as Σ_{κ<N} (F(κ, N) + F(N, κ)) plus the diagonal, which is 0.

Lean: `MockTheta.ZS.Ωp_anti`, `hasSum_F217`, `lemmaP217_b` in `lean/MockTheta/LemmaP217.lean`.

## 2. Lemma P218 (and P214 (ii) of v200): the cancellation is termwise

Write S(i) = Σ_{j≥0} (−1)ʲQ^{j(j+1)/2 + ij}, so that E_{±i} = s^i·S(i)/(Q)∞² (Lemma P214 (i)).

**The key identity.**

    S(i) = 1 − Q^{i+1}·S(i + 1)        (i ≥ 0).

Proof: drop the term j = 0 and put j = j′ + 1. Then (j′+1)(j′+2)/2 + i(j′+1) is
(i + 1) + j′(j′+1)/2 + (i+1)j′, so Σ_{j≥1} = −Q^{i+1}·S(i+1).

**Shorter proof of φ_L(N) = 2N − 1 + 𝔇 + O(Q^{N−1}).** From the text,

    φ_L(N) = Σ_{n=1}^{N} γ_n·S(N − n) + Σ_{d≥1} γ_{N+d}·Q^d·S(d).

Apply the identity to each S(N − n) of the first sum and put d = N − n + 1:

    φ_L(N) = Σ_{n=1}^{N} γ_n + Σ_{d≥1} (γ_{N+d} − [d ≤ N]·γ_{N+1−d})·Q^d·S(d).

Every term of the second sum is O(Q^{N−1}):

- For d ≤ N − 1: γ_{N+d} − γ_{N+1−d} = Q^{N+d−2}γ_{N+d−2} − Q^{N−1−d}γ_{N−1−d}, by
  γ_{m+2} = Q^mγ_m + 2. Times Q^d this has order at least N − 1.
- For d ≥ N: the factor Q^d is enough.

The first sum is 1 + Σ_{n=2}^{N} (2 + Q^{n−2}γ_{n−2}) = 2N − 1 + Σ_{m<N−1} Q^mγ_m, which is
2N − 1 + 𝔇 + O(Q^{N−1}) since Σ_m Q^mγ_m = L(Q) = 𝔇.

This replaces the expansion of S over j, the geometric sums 2/(1 − Qʲ), and the separate
evaluation of Σ_{d≥1} Q^dS(d). Those parts now cancel term by term.

**Aside.** The same identity gives S(i) = 1 + O(Q^{i+1}) at once. In ψ_L(N) = Σ_{n≥1} γ_nQ^nS(N + n)
the term n = 0 is absent (γ₀ = 0), so ψ_L(N) = 𝔇 + O(Q^{N+3}), one order better than the stated
O(Q^{N+2}). The Lean statement keeps O(Q^{N+2}).

Lean: `Sth_rec`, `Φ_size`, `Ψ_size` in `lean/MockTheta/Theorem212.lean`, `lemmaP218` in
`lean/MockTheta/LemmaP215a.lean`.

## 3. Theorem 213: the orders of y_κ and A′_{−κ} come from the recurrence

The proof says that "both sequences have order at least κ (y_κ by Lemma P215 (a) of v200, …), so
δ_κ = Q^{−κ}(y_κ − a_κ) is a power series". This follows from the common recurrence alone. Write
d_κ = y_κ − a_κ. Then

    d_{κ+2} = Q^{κ+2}·d_κ + Q·d_{κ+1}.

Q⁰ | d₀ trivially, and Q | d₁ because y₁ = 2Q·P₃ (Lemma P130 of v149) and a₁ = −Q·A′₋₁. So by
induction Q^κ | d_κ and Q^{κ+1} | d_{κ+1}. Lemma P215 (a) is needed only for Theorem 212.

Lean: `ddvd` in the proof of `theorem213_of` in `lean/MockTheta/Theorem213.lean`.

## 4. The classical sums with 𝔇: short self-contained proofs

The text quotes Σ_{i≥1} [1 − (Qⁱ)∞] = 𝔇 (v195, v200) as classical, and Lemma P215 (b) by "x·d/dx".
A proof needing only Euler's two series:

- Differentiating 1/(xQ; Q)∞ = Σ_n xⁿQⁿ/(Q)_n at x = 1 gives Σ_n n·Qⁿ/(Q)_n = 𝔇/(Q)∞.
- Summation by parts, Σ_{N<κ} 1/(Q)_N + Σ_{n<κ} nQⁿ/(Q)_n = κ/(Q)_{κ−1}, then gives
  Σ_{N<κ} (Q^{N+1})∞ = κ − 𝔇 + O(Q^κ). This is the finite form that Lemma P204 and
  Lemma P207 (iii) actually use.

In Lean the derivative is taken by evaluating at x = 1 + ε over K[ε]/(ε²). That is only the
formal way to differentiate; on paper "differentiate" is the right word.

Lean: `hasSum_euler_inv_deriv`, `lemmaP215_b` in `lean/MockTheta/EulerDeriv.lean`;
`sum_Pinv_abel`, `sum_PQ_Pinv` in `lean/MockTheta/LemmaP207iii.lean`.

## 5. Lemma P216 without the analytic Kronecker formula

The text proves Lemma P216 from Kronecker's formula (the case a = y, b = yQ of the ₁ψ₁ sum) and
an argument that both sides are analytic in an annulus. Here is a proof that stays inside
K[z, z⁻¹][[s]] and uses only Lemma P123 of v148 and Euler's pentagonal number theorem.

**Reduction.** With Θ = (1 − z²)Θ₀, Θ₀ = (Q)∞(z⁻²; Q)∞(Qz²; Q)∞, and 1 − z² = z(z⁻¹ − z), the
lemma is s(Q)∞·z·Θ₀·E² = F with F = L(sz) − L(s/z). This is because z⁻¹ − z is not a zero
divisor.

**U = Θ₀E is known.** Lemma P123 (ii) gives the coefficients of Θ·E as τ(N) − τ(N − 2), so
U = Θ₀E = Σ_M τ(M)z^M. Here τ(N) = (−1)^{⌊N/3⌋}s^{N(N+2)/3} for N ≢ 2 mod 3, and 0 otherwise.
(The difference of the coefficients is 2-periodic in M and tends to 0.)

**Coordinates t = sz.** Write x_N = s^{−N}·[z^N] in K((s)). In these coordinates:

- E: ε_n + Q^{n+1}ε_{n+1} = 1/(Q)∞² for all n ∈ ℤ. This is S(i) = 1 − Q^{i+1}S(i+1) (note 2),
  read on both sides of 0.
- U: u_M = −Q^{M−2}u_{M−3}, read off from τ. Also Σ_M u_M = 2(Q)∞: the classes M ≡ 0 and
  M ≡ 1 mod 3 are the two halves of the pentagonal series, each summing to (Q)∞.
- W = U·E: w_N = Σ_M u_M ε_{N−M}. Insert the recurrence of ε and shift M by 3 using that of u.
  This gives w_N − Q^{N−1}w_{N−2} = Σ_M u_M/(Q)∞² = 2/(Q)∞.
- F: φ_{N+2} − Q^Nφ_N = 2 for all N ∈ ℤ, by γ_{n+2} = Qⁿγ_n + 2 (and φ_{−N} = −Q^Nφ_N).

So d_N = (Q)∞·w_{N−1} − φ_N satisfies d_{N+2} = Q^N d_N. Both W and F are odd under z ↦ 1/z
(z²W(z) = −W(1/z) and F(1/z) = −F(z)), and this gives d_{−N} = −Q^N d_N. Hence d₀ = −d₀ and
d₁ = −d₁, so d₀ = d₁ = 0 (in characteristic ≠ 2), and the recurrence gives d = 0. In the original
coordinates, s(Q)∞·[z^{N−1}]W = [z^N]F for all N, which is the lemma.

There are no Hecke-type double sums and no analytic continuation. The only theta-function input
is the pentagonal number theorem, through Lemma P123. Lemma P217 (a) then follows as in the
text. Its last step, the symmetry of L(sz)L(s/z), is the swap of the double sum
Σ_{n,m} γ_nγ_m s^{n+m}z^{m−n}.

Lean: `hasSum_U`, `ε_rec`, `uT_rec`, `hasSum_uT`, `wT_rec`, `φT_rec`, `dT_eq_zero`,
`lemmaP216`, `lemmaP217_a`, `theorem213` in `lean/MockTheta/Kronecker.lean`.

## 6. Corollary 56 of v195 without Schur's polynomials or limits

**Statement.** H·A′₀ + G·A′₋₁ = 2𝔇 + 2𝔭 − 1, with g, h, p and 𝔭 as in v195.

The text identifies g_κ and h_κ with Schur's polynomials, uses their limits g_κ → G, h_κ → H,
and passes to the limit κ → ∞ in a_κ + κ → ½ + 𝔇. A shorter route replaces each limit by a
congruence modulo Q^k for every k.

**The functional equation.** Let G(x) = Σ_n xⁿQ^{n²}/(Q)_n and G_m = G(Q^m), so G = G₀ and H = G₁.
Since (1 − Qⁿ)/(Q)_n = 1/(Q)_{n−1},

    G(x) − G(xQ) = Σ_{n≥1} xⁿQ^{n²}/(Q)_{n−1} = xQ·G(xQ²),   that is   G_m = G_{m+1} + Q^{m+1}G_{m+2}.

**G and H through g and h.** For every κ ≥ 0,

    G = g_{κ+1}·G_κ + Q^κ·g_κ·G_{κ+1},      H = h_{κ+2}·G_{κ+1} + Q^{κ+1}·h_{κ+1}·G_{κ+2}.

Both hold at κ = 0, since g₁ = 1, g₀ = 0, h₂ = 1, h₁ = 0. For the step, insert the functional
equation for the first term and use g_{κ+2} = g_{κ+1} + Q^κg_κ (resp. the recurrence for h).
Since G_m = 1 + O(Q^{m+1}), this gives

    G ≡ g_{κ+1}  (mod Q^κ),      H ≡ h_{κ+2}  (mod Q^{κ+1}).

This is the limit statement for Schur's polynomials with an explicit rate. The explicit form
g_{κ+1} = Σ_n Q^{n²}[κ − n; n] is not needed.

**The corollary.** By Lemma P207 (ii), A′_{−κ} = g_κA′₋₁ + h_κA′₀ − 2p_κ (induction, two steps).
By Lemma P207 (iii), −A′_{−κ} = 2κ − 1 − 2𝔇 + O(Q^{κ−1}). From the recurrence for p,
p_κ − (κ − 1) = Σ_{j<κ−1} Q^jp_j, so 𝔭 − (p_κ − κ + 1) = O(Q^{κ−1}). Put these together with the
two congruences at index κ (G ≡ g_κ, H ≡ h_κ mod Q^{κ−1}):

    H·A′₀ + G·A′₋₁ − (2𝔇 + 2𝔭 − 1) = O(Q^{κ−1})   for every κ ≥ 2,

so the left side is 0. There is no division by 2, so the corollary holds over any field. (The
consequence Corollary 64, H·P₁ + G·P₃ = ½ − 𝔇 − 𝔭, needs 2 ≠ 0, as it does on paper.)

Lean: `Gm_rec`, `G_eq`, `H_eq`, `G_cong`, `H_cong`, `Ap_gh`, `frakp_cong`, `corollary56`,
`corollary64` in `lean/MockTheta/Corollary64.lean`; `theorem103` in
`lean/MockTheta/Theorem103.lean`.

## 7. Lemma P214 (ii), (iii) of v200 by the same cancellation

Note 2 for γ̃ in place of γ; now formalised as well. Write γ̃_n = 1 + ρ_n. The recurrence
γ̃_{n+1} = 1 + Qⁿγ̃_n gives ρ_{n+1} = Qⁿγ̃_n, so ρ_n = O(Q^{n−1}) and Σ_{n≥1} ρ_n = L̃(Q) = R.

**(ii).** As in note 2,

    φ(N) = Σ_{n=1}^{N} γ̃_n + Σ_{d≥1} (γ̃_{N+d} − [d ≤ N]·γ̃_{N+1−d})·Q^d·S(d).

For d ≤ N the difference is Q^{N+d−1}γ̃_{N+d−1} − Q^{N−d}γ̃_{N−d}; times Q^d it is O(Q^N). For
d > N the factor Q^d is enough. The first sum is N + Σ_{m<N} Q^mγ̃_m = N + R + O(Q^N). So
φ(N) = N + R + O(Q^N) with no expansion of S over j, no geometric sums 1/(1 − Qʲ) and no
evaluation of Σ_d Q^dS(d).

**(iii).** As in the text: ψ(N) = Σ_{n≥1} γ̃_nQⁿS(N + n) and S(i) = 1 + O(Q^{i+1}) (from the
identity of note 2), so ψ(N) = L̃(Q) + O(Q^{N+2}). As in note 2 the bound is in fact O(Q^{N+3}),
since γ̃₀ = 0. L̃(Q) = R is the regrouping n = b + 1 + m of the text.

Lean: `lemmaP214_ii_iii` (`Φt_size`, `Ψt_size`, `hasSum_LtQ`, `γt_succ`) in
`lean/MockTheta/LemmaP214.lean`. The Laurent coefficients are proved there for any sequence c_n in
place of γ̃_n (`hasSum_ELG`). (iv), R = 𝔇(Q) − 𝔇(Q²), is formalised with the bijection of the
text unchanged (`lemmaP214_iv`, same file), so all of Lemma P214 is now in Lean.

## Applied

15 Dec 2026 (Claude Fable 5.2, at Mario's request): notes 1, 2 and 3 were checked by hand and are now the proofs in `docs/addendum-v201.md` (Lemma P217 (b), Lemma P218, and the order step of Theorem 213), each with a paragraph that names this file and says what the earlier proof was. Note 2 is written there with ρ_n = γ_n − 2 = O(Q^{n−2}) in the place of the recurrence for γ. Note 4 was not applied: v195 (proof of Corollary 55 (a)) already derives Σ_{i≥1} [1 − (Qⁱ)∞] = 𝔇 from the derivative of Euler's series in two lines, and Lemma P215 (b) of v200 is one line; the finite form is the better one for Lean. One correction to the references above: `lemmaP218` is in `lean/MockTheta/LemmaP215a.lean` (so `lean/lean-status.json`), `Sth_rec` in `lean/MockTheta/Theorem212.lean`.
