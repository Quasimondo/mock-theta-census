# Mock theta search: addendum v277 (Cohen's σ at e(−1/N), N even, on paper and to all orders: σ(e(−1/N)) = −√2·N·e(−N/48 + 1/(24N)) + σ̂(2πi/N), where σ̂(t) = 2 − 2t + 5t² − … is the expansion of σ at q = 1; the sum Σ(−ζ;ζ)_i and Δ_e of Observation M72 with it)

Session of 26 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v276.md`. Task (Mario): a proof on paper of the statement that the Lean session proved on its own, σ(e(−1/N)) = −√2·N·e(−N/48) + O(1) for even N (`MockTheta.N77.n77_c9_sigma_size`; the note of 26 Dec in `docs/addendum-v187.md`).

**What came out.** The proof on paper is shorter than the route of the Lean files, and it gives more: the O(1) is 2 − (√2πi/12)·e(−N/48) + O(1/N), and behind it there is an expansion to every order. The reason is one elementary observation (Lemma P378): Cohen's finite sum for σ at a root of even order 2M splits at its middle; the second half is, exactly, a product (ζ;ζ)_M times the alternating sum whose size is Corollary 54 of v193 (the false theta function Ψ at the root), and the first half read from its upper end is the series of Ψ again, term by term. The two copies of Ψ cancel to all orders, and what is left of the first half is the series of σ itself at q = 1.

**Status of the pieces.** Lemma P378: proved (finite algebra). Lemma P379: proved; part (c) given Theorems 202 and 203 of v193. Theorem 309 and Corollary 144: proved, given Corollary 54 (b) of v193 (and, for Δ_e, Theorem 194 and Lemma P183 (c) of v187). Formalised in full the same day (Lean session, 26 Dec: `MockTheta.N77.n77_n9_P378`, `n77_n9_P379`, `n77_n9_thm309`, `n77_n9_cor144`; reviewed in `docs/lean-review.md`, all four 'matches; whole').

**Independent check** (Claude Opus 5.5, 26 Dec 2026; own code, nothing imported from `sigma_root.py`: `psi_star/v277/check_v277_opus.py`, log `run_log_check_opus.txt`). **No gap; nothing to correct.** Read in full and redone by hand:
- Lemma P378: (a) to (e), including the functional equation (1 − y)𝒫(y) = 1 + ζy𝒫(ζy) (its term at y^M carries −P(M − 1)) and the induction behind σ = −2A.
- Lemma P379: (a) with the pairing bound sin x·sin y ≤ sin²((x + y)/2); (b) with the constants 1 + e^{−1/4}cos(1/4) = 1.755, e^{1/8} = 1.133 and 1.133/1.75 = 0.648, the Cauchy radius 1/(4k), and the three ranges of k; (c) with the Dawson expansion term by term (the factor (2/π)(2m − 1)!!(α/(2π²))^m), the m = 0 term handled by the absolutely summable remainder, and uniqueness of asymptotic expansions.
- The three phases the addendum names as likely places for an error: e(M/2 + 1/8 + (M − 1)/8 + M/3) = e(−N/48) in Theorem 309; w·e^{iπN/3} and the sign −(−1)^{(e+1)/2} in Corollary 144 (b); 2M^{1/2} = (2N)^{1/2}.
- Remark 2 (f(N/2) = 2e(N/48)).

My own numerics:
- σ̂ from its definition, exactly: 2, −2, 5, −55/3, 1073/12, −32671/60, 286333/72.
- Ψ̂ by summing the Taylor coefficients of a_k(e^{−τ}) over k agrees with the right side of Lemma P379 (c) (L_s from Hurwitz zeta, L₁ = π/3) to order 6, to 10⁻²⁶.
- Lemma P378 (a), (b), (c), (e) at every primitive root of order 2M, M ≤ 30 (not only e(−1/N)), to 10⁻³⁵, and (d) for M ≤ 300.
- Theorem 309 from Cohen's terminating sum at N up to 4000: N^J times the remainder over |s_J|(2π)^J is 0.99988 to 0.999995 at N = 4000 for J = 0, …, 6, and closer to 1 than at N = 2000 in every case.
- Corollary 144 (a) and (b) at N = 200 and 800, J = 4: the error is the next term (ratio 0.998 at N = 800); √N·|Δ_e/(±2NΨ(ζ)) − 1| stays bounded (0.62 at N = 800). The literature: reading requests L15, L17 and search request S9 (research session); see §4.

**Notation.** e(x) = e^{2πix}, w = e^{iπ/4}. N = 2M is even, ζ is a primitive N-th root of unity, so ζ^M = −1; from Lemma P378 (d) on, ζ = e(−1/N) and τ = 2πi/N, so that ζ = e^{−τ}. (x;q)_n = (1 − x)(1 − xq)⋯(1 − xq^{n−1}). P(i) = (−ζ;ζ)_i (as in v187). a_k(q) = (−1)^k q^{k(k+1)/2}/(−q;q)_k, and Ψ(q) = Σ_{k≥0} a_k(q) is the false theta function of v186 to v193 (Lemma P200 of v193). Cohen's function at a root of unity is the terminating sum

    σ(ζ) = 1 + Σ_{0≤n<N} (−1)ⁿ ζ^{n+1} (ζ;ζ)_n

(the second of Cohen's two series; the convention of Cohen and of Zagier, by the reading of the research session, L15 question 5). Two formal power series in τ:

    σ̂(τ) = 2·Σ_{m≥0} (−1)^m (e^{−τ}; e^{−τ})_m = 2 − 2τ + 5τ² − (55/3)τ³ + (1073/12)τ⁴ − (32671/60)τ⁵ + …,
    Ψ̂(τ) = Σ_{k≥0} a_k(e^{−τ}) = 2/3 + (2/27)τ + (1/81)τ² + (1/243)τ³ + 0.0020957…·τ⁴ + ….

The first is a finite sum in every coefficient (the m-th term is divisible by τ^m), with rational coefficients; the second converges coefficient by coefficient (proof of Lemma P379 (b)). A subscript J means the truncation before τ^J: σ̂_J(τ) = Σ_{j<J} s_j τ^j.

---

## 0. Summary

1. **Lemma P378 (the splitting; proved; §1).** For a primitive root ζ of even order N = 2M, with S = Σ_{m<M} (−1)^m (ζ;ζ)_m and B = Σ_{i<M} (−1)^i P(i):

       σ(ζ) = 2·Σ_{n<N} (−1)ⁿ(ζ;ζ)_n = 2S + 2·(−1)^M·(ζ;ζ)_M·B,
       (ζ;ζ)_{M−1−k} = (ζ;ζ)_{M−1}·ζ^{k(k+1)/2}/P(k)   (0 ≤ k < M),

   so that (−1)^m(ζ;ζ)_m = (−1)^{M−1}(ζ;ζ)_{M−1}·a_k(ζ) for m = M − 1 − k: the sum S, read from its upper end, is the series of Ψ at ζ. At ζ = e(−1/N): (ζ;ζ)_M = 2(ζ;ζ)_{M−1} = 2·M^{1/2}·e((M − 1)/8). Also σ(ζ) = −2·Σ_{i<M} P(i) (Cohen's Remark 4.6, with a short proof).
2. **Lemma P379 (the two ends and the two series; proved, (c) given Theorems 202, 203 of v193; §2).** At ζ = e(−1/N), with K = ⌈M/2⌉, for every J: the lower end Σ_{m<M−K} (−1)^m(ζ;ζ)_m is ½σ̂_J(τ) + O(N^{−J}); the upper end Σ_{k<K} a_k(ζ) is Ψ̂_J(τ) + O(N^{−J}); and ζ^{−1/24}·Λ(N) = Ψ̂_J(τ) + O(N^{−J}) for the function Λ of Theorem 203 of v193, because Ψ̂(τ) = e^{τ/24}·Σ_m (2/π)(2m − 1)!!·L_{2m+1}·(3τ/(4π²))^m as formal series.
3. **Theorem 309 (Cohen's σ at e(−1/N), N even; proved, given Corollary 54 (b) of v193; §3).** For every J ≥ 0 there is a constant C_J with

       | σ(e(−1/N)) + √2·N·e(−N/48 + 1/(24N)) − σ̂_J(2πi/N) | ≤ C_J·N^{−J}        for all even N.

   In particular σ(e(−1/N)) = −√2·N·e(−N/48) + 2 − (√2πi/12)·e(−N/48) + O(1/N). For f(x) = q^{1/24}σ(q), q = e(x): f(−1/N) = −√2·N·e(−N/48) + [e^{−τ/24}σ̂(τ)]_J + O(N^{−J}).
4. **Corollary 144 (the sum of Observation M72, and Δ_e; proved, given the same and Theorem 194, Lemma P183 (c) of v187; §3).** At ζ = e(−1/N), N even: Σ_{i<M} (−ζ;ζ)_i = (N/√2)·e(−N/48 + 1/(24N)) − ½σ̂_J(τ) + O(N^{−J}), and for odd e

       Δ_e = (−1)^{(e+1)/2}·[ −2w·N^{3/2}·e^{iπN/3}·e(1/(24N)) + (−1)^M·(2N)^{1/2}·e(−(M − 1)/8)·σ̂_J(τ) ] + O(N^{1/2−J}).

   So Δ₋₁ = −2w·N^{3/2}·e^{iπN/3}·(1 + O(1/N)) and Δ_e = (−1)^{(e+1)/2}·2N·Ψ(ζ)·(1 + O(N^{−1/2})): the statements of Observation M72 of v187 at even order, now with a proof on paper.
5. **Numbers** (`psi_star/v277/sigma_root.py`, 21 checks): N^J times the remainder of Theorem 309 tends to |s_J|·(2π)^J for J = 0, …, 6 (at N = 6000: 2.0000, 12.566, 197.39, 4547.5, 1.3936·10⁵, 5.3320·10⁶, 2.4468·10⁸ against the limits 2, 12.566, 197.39, 4547.6, 1.3936·10⁵, 5.3323·10⁶, 2.4469·10⁸).
6. **Not treated.** Odd N; the roots e(−h/N) with h > 1 (Cohen's question in general); a derivation from the transformation law of Cohen's Maass form (§4 remark 2).

---

## 1. The splitting

**Lemma P378 (proved).** Let ζ be a primitive root of unity of even order N = 2M, S = Σ_{m<M} (−1)^m(ζ;ζ)_m, B = Σ_{i<M} (−1)^i P(i), A = Σ_{i<M} P(i), R = Σ_{k<M} a_k(ζ).

- (a) σ(ζ) = 2·Σ_{n<N} (−1)ⁿ(ζ;ζ)_n.
- (b) σ(ζ) = 2S + 2·(−1)^M·(ζ;ζ)_M·B.
- (c) (ζ;ζ)_M = 2·(ζ;ζ)_{M−1}, and (ζ;ζ)_{M−1−k} = (ζ;ζ)_{M−1}·ζ^{k(k+1)/2}/P(k) for 0 ≤ k < M. Hence, for every 0 ≤ K ≤ M,

      S = Σ_{m<M−K} (−1)^m(ζ;ζ)_m + (−1)^{M−1}·(ζ;ζ)_{M−1}·Σ_{k<K} a_k(ζ).

- (d) At ζ = e(−1/N): (ζ;ζ)_{M−1} = M^{1/2}·e((M − 1)/8).
- (e) σ(ζ) = −2A, and A = (−1)^M·ζ^{−M(M+1)/2}·P(M − 1)·(2B − R).

*Proof.* (a) (ζ;ζ)_{n+1} = (1 − ζ^{n+1})(ζ;ζ)_n, so ζ^{n+1}(ζ;ζ)_n = (ζ;ζ)_n − (ζ;ζ)_{n+1} and

    Σ_{n<N} (−1)ⁿζ^{n+1}(ζ;ζ)_n = Σ_{n<N} (−1)ⁿ(ζ;ζ)_n + Σ_{1≤n≤N} (−1)ⁿ(ζ;ζ)_n = 2·Σ_{n<N} (−1)ⁿ(ζ;ζ)_n − 1 + (ζ;ζ)_N,

and (ζ;ζ)_N = 0 (N is even, so the sign of the last term is +).

(b) For 0 ≤ i < M: ζ^{M+j} = −ζ^j, so (ζ;ζ)_{M+i} = (ζ;ζ)_M·Π_{1≤j≤i} (1 + ζ^j) = (ζ;ζ)_M·P(i), and Σ_{M≤n<N} (−1)ⁿ(ζ;ζ)_n = (−1)^M(ζ;ζ)_M·B.

(c) 1 − ζ^M = 2. For 1 ≤ j < M: ζ^{M−j} = −ζ^{−j}, so 1 − ζ^{M−j} = ζ^{−j}(1 + ζ^j), and (ζ;ζ)_{M−1} = (ζ;ζ)_{M−1−k}·Π_{1≤j≤k} (1 − ζ^{M−j}) = (ζ;ζ)_{M−1−k}·ζ^{−k(k+1)/2}·P(k). P(k) ≠ 0 for k < M since ζ^j ≠ −1 for 0 < j < M. With m = M − 1 − k this is (−1)^m(ζ;ζ)_m = (−1)^{M−1}(ζ;ζ)_{M−1}·(−1)^kζ^{k(k+1)/2}/P(k) = (−1)^{M−1}(ζ;ζ)_{M−1}·a_k(ζ); sum over k < K, that is over M − K ≤ m < M.

(d) For 0 < θ < 1: 1 − e(−θ) = 2 sin(πθ)·e(1/4 − θ/2). So (ζ;ζ)_{M−1} = Π_{1≤j<M} 2 sin(πj/N)·e((M − 1)/4 − M(M − 1)/(4N)) = Π_{1≤j<M} 2 sin(πj/N)·e((M − 1)/8). And Π_{1≤j<N} 2 sin(πj/N) = N (the absolute value of Π_{1≤j<N} (1 − e(j/N)) = N); the factor j = M is 2 and the factors j and N − j are equal, so (Π_{1≤j<M} 2 sin(πj/N))² = M.

(e) The second formula follows from (a), (b), (c) once σ = −2A is known: by (c) with K = M, S = (−1)^{M−1}(ζ;ζ)_{M−1}·R, so σ = 2(−1)^M(ζ;ζ)_{M−1}(2B − R), and by (c) with k = M − 1, (ζ;ζ)_{M−1} = ζ^{−M(M−1)/2}·P(M − 1) = −ζ^{−M(M+1)/2}·P(M − 1). For σ = −2A: put 𝒫(y) = Σ_{i<M} P(i)yⁱ. Since P(i) − P(i − 1) = ζⁱP(i − 1) for 1 ≤ i ≤ M (with P(M) = 0), (1 − y)𝒫(y) = 1 + ζy·𝒫(ζy). At y = ζ^{−k−1}: 𝒫(ζ^{−k}) = ζ^k·[(1 − ζ^{−k−1})·𝒫(ζ^{−k−1}) − 1]. By induction on k, 𝒫(1) = c_k·𝒫(ζ^{−k}) − Σ_{i<k} c_iζⁱ with c_i = Π_{j<i} ζ^j(1 − ζ^{−j−1}) = ζ^{i(i−1)/2}·(−1)ⁱζ^{−i(i+1)/2}(ζ;ζ)_i = (−1)ⁱζ^{−i}(ζ;ζ)_i. At k = N, c_N = 0 and A = 𝒫(1) = −Σ_{i<N} (−1)ⁱ(ζ;ζ)_i = −σ(ζ)/2 by (a). ∎

*Remarks.* (i) Parts (a) to (d) are all that Theorem 309 uses; (e) connects it with the sum A of Observation M72 and with the Lean files. The identity σ(ζ) = −2A is Cohen's Remark 4.6 (*q-identities for Maass waveforms*, Invent. Math. 91 (1988), p. 421, stated there without proof); proofs are in print in Lovejoy (2021) and Dousse–Lovejoy (2025), by other methods (S9; references in §4). The formula for A in (e) is the one the Lean session proved (`n77_c9_Delta_eq` and `QSeries.Identities.RootPochAlt.alt_sum_eq`, by unrolling the same functional equation of 𝒫 in the other direction, from y = −1 to y = 1).

(ii) What (c) says: the terms of Cohen's sum with index just below M are M^{1/2} times the first terms 1, −½, ¼, … of Ψ's series. They are large; R = 2/3 + O(N^{−1/2}) in the Lean files is their sum, and the O(N^{−1/2}) there is the lower end of S, which is of size 1 and is the place where σ's own series sits.

---

## 2. The two ends, and the two series

**Lemma P379 (proved; (c) given Theorems 202 and 203 of v193).** Let ζ = e(−1/N), τ = 2πi/N, K = ⌈M/2⌉. For every J ≥ 0 there is C_J such that for all even N:

- (a) | Σ_{m<M−K} (−1)^m(ζ;ζ)_m − ½σ̂_J(τ) | ≤ C_J·N^{−J};
- (b) | Σ_{k<K} a_k(ζ) − Ψ̂_J(τ) | ≤ C_J·N^{−J};
- (c) Ψ̂(τ) = e^{τ/24}·Σ_{m≥0} (2/π)·(2m − 1)!!·L_{2m+1}·(3τ/(4π²))^m in ℂ[[τ]], with L_s = Σ_{k≥1} sin(πk/3)·k^{−s}; and | ζ^{−1/24}·Λ(N) − Ψ̂_J(τ) | ≤ C_J·N^{−J} for the function Λ of Theorem 203 of v193.

*Proof.* T_J denotes the Taylor polynomial at τ = 0 before τ^J. Throughout |τ| = 2π/N ≤ π. There are finitely many N with M − K = ⌊M/2⌋ < J; for these all quantities are bounded, and C_J is enlarged to cover them. So let ⌊M/2⌋ ≥ J.

(a) g_m(τ) = Π_{1≤l≤m} (1 − e^{−lτ}) is entire, does not depend on N, and is divisible by τ^m. For m < J: |g_m(τ) − T_J g_m(τ)| ≤ c_{m,J}|τ|^J on |τ| ≤ π. For m ≥ J: T_J g_m = 0, and at τ = 2πi/N, |g_m(τ)| = Π_{l≤m} 2 sin(πl/N). Pair l with m + 1 − l and use sin x·sin y ≤ sin²((x + y)/2) (which is cos(x − y) ≤ 1): Π_{l≤m} 2 sin(πl/N) ≤ (2 sin(π(m + 1)/(2N)))^m. For m < ⌊M/2⌋ we have m + 1 ≤ N/4, so 2 sin(π(m + 1)/(2N)) ≤ min(π(m + 1)/N, 2 sin(π/8)) and 2 sin(π/8) < 0.77. Hence |g_m(τ)| ≤ (π(m + 1)/N)^J·0.77^{m−J}, and Σ_{m≥J} (π(m + 1))^J·0.77^{m−J} is finite. Finally ½σ̂_J = Σ_{m<J} (−1)^m T_J g_m by the definition of σ̂.

(b) h_k(τ) = a_k(e^{−τ}) = (−1)^k e^{−τk(k+1)/2}/Π_{1≤j≤k} (1 + e^{−jτ}), h_0 = 1. Let k ≥ 1 and |τ| ≤ 1/(4k). Then |jτ| ≤ 1/4 for j ≤ k, so |1 + e^{−jτ}| ≥ 1 + Re e^{−jτ} ≥ 1 + e^{−1/4}cos(1/4) > 1.75, and |e^{−τk(k+1)/2}| ≤ e^{(k+1)/8}. So h_k is analytic in this disc with |h_k| ≤ e^{1/8}·(e^{1/8}/1.75)^k ≤ 1.14·0.65^k there. By Cauchy's estimate its Taylor coefficients satisfy |h_{k,j}| ≤ 1.14·0.65^k·(4k)^j; so ψ_j = Σ_k h_{k,j} converges absolutely (this is the definition of Ψ̂), and

    |h_k(τ) − T_J h_k(τ)| ≤ 2.28·0.65^k·(4k|τ|)^J        for |τ| ≤ 1/(8k).

Now τ = 2πi/N. For 1 ≤ k ≤ N/(16π) this gives the bound 2.28·0.65^k·(8πk/N)^J. For N/(16π) < k < K: j ≤ k ≤ K − 1 ≤ (M − 1)/2 < N/4, so |h_k(τ)| = Π_{j≤k} (2cos(πj/N))^{−1} ≤ 2^{−k/2} ≤ 0.71^k ≤ 2^J·0.71^k·(8πk/N)^J, and |T_J h_k(τ)| ≤ Σ_{j<J} 1.14·0.65^k(8πk/N)^j ≤ 1.14·J·2^J·0.65^k·(8πk/N)^J (both because 8πk/N > ½). So |h_k(τ) − T_J h_k(τ)| ≤ c_J·0.71^k·(8πk/N)^J for all 1 ≤ k < K, and the sum over k is O(N^{−J}). The rest of the formal series, Σ_{k≥K} T_J h_k(τ), is at most Σ_{k≥K} 1.14·J·0.65^k·(8πk/N)^J (here 8πk/N ≥ 2π > 1), again O(N^{−J}).

(c) *Step 1: Ψ(e^{−t}) = Ψ̂_J(t) + O(t^J) as t → 0+ through real t.* Ψ(e^{−t}) = Σ_k h_k(t). For 1 ≤ k ≤ 1/(8t) the remainder is at most 2.28·0.65^k(4kt)^J as in (b). For k > 1/(8t): |h_k(t)| ≤ e^{−tk(k+1)/2} ≤ e^{−k/16} (the denominators are ≥ 1), and |T_J h_k(t)| ≤ 1.14·J·2^J·0.65^k(4kt)^J (since 4kt > ½). The sums over k are O(t^J): Σ_{k>1/(8t)} e^{−k/16} ≤ 17·e^{−1/(128t)}.

*Step 2: the expansion from Theorem 202 of v193.* For real t > 0 that theorem says e^{−t/24}·Ψ(e^{−t}) = (4/√α)·Σ_{k≥1} sin(πk/3)·F(πk/√α), α = 3t/2, F Dawson's function, the series as the limit of its partial sums. Classically F(x) = Σ_{m<J} (2m − 1)!!/(2^{m+1}x^{2m+1}) + O_J(x^{−2J−1}) for x ≥ 1 (J ≥ 1; from F(x) = ∫_0^∞ e^{−u²} sin(2xu) du by partial integration). The term with m gives (4/√α)·(2m − 1)!!·2^{−m−1}·(√α/π)^{2m+1}·L_{2m+1} = (2/π)(2m − 1)!!·L_{2m+1}·(α/(2π²))^m, and α/(2π²) = 3t/(4π²); for m = 0 the series L₁ = Σ sin(πk/3)/k converges conditionally, in accordance with the limit of partial sums. The remainder is (4/√α)·Σ_k O((√α/(πk))^{2J+1}) = O(t^J). So e^{−t/24}Ψ(e^{−t}) has the asymptotic expansion Σ_m (2/π)(2m − 1)!!L_{2m+1}(3t/(4π²))^m as t → 0+.

*Step 3.* An asymptotic expansion is unique, so Steps 1 and 2 give the identity of formal series. Theorem 203 of v193 states Λ(y) ~ (2/π)·Σ_m (2m − 1)!!·L_{2m+1}·(3i/(2πy))^m for y → +∞, and at y = N, 3i/(2πN) = 3τ/(4π²). So Λ(N) = [e^{−τ/24}Ψ̂(τ)]_J + O(N^{−J}); multiply by ζ^{−1/24} = e^{τ/24}. ∎

*Remark.* The identity in (c) holds with the first coefficients 2/3, 2/27 on the left and 2/3, 5/108 (from L₁ = π/3, L₃ = 5π³/162) on the right: 2/27 = 2/(3·24) + 5/108. It was tested to order 8 (part B of the script). In words: the function Λ(N) of v193, which there appeared as "what is left of Ψ(e(−1/N)) after the term of size N^{1/2}", is the series Σ a_k of Ψ expanded term by term at τ = 2πi/N.

---

## 3. The theorem

**Theorem 309 (proved, given Corollary 54 (b) of v193).** For every J ≥ 0 there is C_J such that for all even N, with ζ = e(−1/N) and τ = 2πi/N,

    | σ(ζ) + √2·N·e(−N/48 + 1/(24N)) − σ̂_J(τ) | ≤ C_J·N^{−J}.

*Proof.* By Lemma P378 (b), (c), (d) with K = ⌈M/2⌉:

    σ(ζ) = 2·Σ_{m<M−K} (−1)^m(ζ;ζ)_m − 2·(−1)^M·M^{1/2}e((M − 1)/8)·Σ_{k<K} a_k(ζ) + 2·(−1)^M·M^{1/2}e((M − 1)/8)·2B.

Corollary 54 (b) of v193: 2B = ζ^{−1/24}·[−w·N^{1/2}·e^{iπN/3} + Λ(N)]. So

    σ(ζ) = 2·Σ_{m<M−K} (−1)^m(ζ;ζ)_m − 2·(−1)^M·w·(MN)^{1/2}·e((M − 1)/8)·e^{iπN/3}·ζ^{−1/24} + 2·(−1)^M·M^{1/2}e((M − 1)/8)·[ζ^{−1/24}Λ(N) − Σ_{k<K} a_k(ζ)].

In the middle term 2(MN)^{1/2} = √2·N, and the phase is (−1)^M·e(1/8)·e((M − 1)/8)·e(M/3) = e(M/2 + M/8 + M/3) = e(23M/24) = e(−N/48); with ζ^{−1/24} = e(1/(24N)) it is −√2·N·e(−N/48 + 1/(24N)). The bracket is at most 2C_{J+1}N^{−J−1} by Lemma P379 (b), (c) with J + 1 in place of J, so the last term is O(N^{−J−1/2}). The first term is σ̂_J(τ) + O(N^{−J}) by Lemma P379 (a). ∎

With J = 1 and e(1/(24N)) = 1 + πi/(12N) + O(N^{−2}): σ(e(−1/N)) = −√2·N·e(−N/48) + 2 − (√2πi/12)·e(−N/48) + O(1/N). The term of size 1 has absolute value between 2 − 0.370 and 2 + 0.370, depending on N modulo 48.

**Corollary 144 (proved, given Corollary 54 (b) of v193; (b) also given Theorem 194 and Lemma P183 (c) of v187).** At ζ = e(−1/N), N = 2M, for every J:

- (a) Σ_{i<M} (−ζ;ζ)_i = (N/√2)·e(−N/48 + 1/(24N)) − ½σ̂_J(τ) + O(N^{−J}); in particular it is (N/√2)·e(−N/48) − 1 + (πi/(12√2))·e(−N/48) + O(1/N).
- (b) For odd e: Δ_e = (−1)^{(e+1)/2}·[−2w·N^{3/2}·e^{iπN/3}·e(1/(24N)) + (−1)^M·(2N)^{1/2}·e(−(M − 1)/8)·σ̂_J(τ)] + O(N^{1/2−J}). Hence Δ₋₁ = −2w·N^{3/2}·e^{iπN/3}·(1 + O(1/N)), and Δ_e = (−1)^{(e+1)/2}·2N·Ψ(ζ)·(1 + O(N^{−1/2})).

*Proof.* (a) Lemma P378 (e) and Theorem 309. (b) Theorem 194 of v187: Δ_e = 4·(−1)^{M+(e−1)/2}·P(M − 1)·A, and P(M − 1) = M^{1/2}e(−(M − 1)/8) (Lemma P183 (c)). Insert (a): 4·M^{1/2}·N/√2 = 2N^{3/2}, and (−1)^M·e(−(M − 1)/8)·e(−N/48) = e(1/8)·e(M/2 − M/8 − M/24) = w·e(M/3) = w·e^{iπN/3}; the sign (−1)^{(e−1)/2} = −(−1)^{(e+1)/2}. For the last statement: Ψ(ζ) = 2B = ζ^{−1/24}(−w·N^{1/2}e^{iπN/3} + Λ(N)) by Theorem 199 of v191 and Corollary 54 (b), so Δ_e = (−1)^{(e+1)/2}·2N·(Ψ(ζ) + O(1)) and |Ψ(ζ)| ≥ N^{1/2} − 1 for large N. ∎

This is the part of Observation M72 of v187 at even order (the size of Δ₋₁, and Δ_e against 2N·Ψ(ζ)); the label of M72 in v187 is updated. The clause of M72 at odd N is not treated here (in Lean: `MockTheta.N77.n77_c9_obsM72`).

---

## 4. Remarks

1. **Against the Lean statement.** `n77_c9_sigma_size` is the case J = 0 with e(1/(24N)) replaced by 1: an O(1) without a value. Its proof goes through A = (−1)^M e((M + 1)/4)·P(M − 1)·(2B − R) and R = 2/3 + O(N^{−1/2}) (`n77_c9_R_bound`), where the 2/3 of R cancels the 2/3 of Λ. Here the same sum is split one step earlier (Lemma P378 (b), (c)), which shows what the remaining O(1) is. (When this was written nothing beyond that case was formalised; since the afternoon of 26 Dec all of Theorem 309 is, `n77_n9_thm309`.)
2. **How it looks from quantum modularity (a remark, nothing proved from it).** f(N/2) = e(N/48)·σ(1) = 2e(N/48) (at q = 1 Cohen's sum has the one term n = 0, so σ(1) = 2). So Theorem 309 reads

       f(−1/N) = −(N/√2)·conj f(N/2) + f̂(2πi/N) + O(N^{−J}),        f̂(τ) = e^{−τ/24}σ̂(τ) = 2 − (25/12)τ + …,

   and −1/N is the image of N/2 under x ↦ −1/(2x). So at these points the "error" of f under the involution x ↦ −1/(2x), with weight 1 and a complex conjugation, is the formal expansion of f itself at 0. By the reading of the research session (L15, question 6), Zagier (*Quantum modular forms*, Example 1) proves the transformation law of f for the generators of Γ₀(2) with an error function h that is smooth on ℝ, and uses u(−1/(2z)) = conj u(z) for Cohen's Maass form u inside that proof; a statement for the involution, or a main term at −1/N, is not printed there. I did not derive Theorem 309 from that law and do not know whether it follows in a few lines. That σ̂ is the asymptotic expansion of σ(e^{−t}) for t → 0+ is Zagier's statement (he prints 2 − 2t + 5t² − (55/3)t³ + …, the same first four coefficients; reading of the research session); Theorem 309 does not use it, σ̂ being defined here as a formal series.
3. **The literature, as far as it was read** (all readings by the research session, from page images unless said otherwise; reading requests L15, L17, search request S9). The size of σ at roots of unity was not found in print: Cohen writes after his (20), p. 421, that he does not know whether the radial limit can be computed explicitly; Zagier gives the values at denominators ≤ 4; the search S9 (forward citations of Cohen, Zagier, Bruggeman, Li–Ngo–Rhoades, Andrews–Dyson–Hickerson, by abstracts) found no size or evaluation. Identities at roots of unity are in print: Cohen's Remark 4.6 (= Lemma P378 (e), first part), proved in J. Lovejoy, *Quantum q-series identities*, Hardy–Ramanujan J. 44 (2021), (1.13) (text layer only so far; L17 is open) and in J. Dousse, J. Lovejoy, *Bailey pairs and quantum q-series identities. I*, arXiv:2509.21230, whose Proposition 3.2, (3.5), writes Σ_{i<M} (−ζ;ζ)_i as a truncated indefinite theta sum. Neither gives a size. Whether the splitting of Lemma P378 (b), (c) is in print I do not know; it is two lines, and I make no claim. Theorem 309 is "not found in print" within these limits.
4. **What the proof needs from earlier addenda.** Only Corollary 54 (b) of v193 (the alternating sum B through 𝒢(N, 1) and Λ(N); it rests on Theorem 199 of v191 and Theorems 202, 203 of v193), and for Lemma P379 (c) the statements of Theorems 202 and 203. For Corollary 144 (b), Theorem 194 and Lemma P183 (c) of v187.
5. **Why only h = 1 and even N.** Lemma P378 (a) to (c) hold at every primitive root of even order. At e(−h/N) Theorem 203 of v193 gives Ψ at the root, with a Gauss sum 𝒢(N, h) in place of the single phase; but the estimates of Lemma P379 use that the terms of S are small at both ends, which is special to h = 1 (for h > 1 the products Π 2 sin(πlh/N) are not monotone in the same way). At odd N there is no splitting at the middle.

---

## 5. Open

1. *(Done, 26 Dec: checked by Claude Opus 5.5, no gap, note at the top.)* The check by the second instance.
2. *(Done, 26 Dec: `n77_n9_thm309` for every J, with Theorems 202, 203 of v193 formal through a new file on the expansion of Dawson's function.)* Formalisation of Theorem 309 for J ≥ 1.
3. *(Resolved in `docs/addendum-v289.md`, 27 Dec 2026, Gemini Neon, not yet checked by a second instance: Theorem 337 & Corollary 158.)* **Odd N, and e(−h/N) with h > 1** (remark 5): for every $N \ge 1$ (even or odd) and every coprime $h \ge 1$ ($N = 2h q + r$), $\sigma(e(-h/N)) = -\frac{N}{h\sqrt{2}}\,\overline{f(r/(2h))}\,e(-\frac{N-r}{48h} + \frac{h}{24N}) + \widehat{\sigma}_J(\frac{2\pi i h}{N}) + O_J((h/N)^J)$ with explicit Gevrey-1 remainder constants; in particular at $h = 1$, $\sigma(e(-1/N)) = (-1)^{N+1}\sqrt{2}\,N\,e(-N/48 + 1/(24N)) + \widehat{\sigma}_J(2\pi i/N) + O_J(N^{-J})$ (exact opposite sign for odd $N$).
4. *(Resolved in `docs/addendum-v289.md`, 27 Dec 2026, Gemini Neon, not yet checked by a second instance: Lemmas P410–P411.)* **A derivation from the transformation law** of Cohen's Maass form (remark 2): derived directly from $u(-1/(2\tau)) = \overline{u(\tau)}$ and the normalized Lewis–Zagier Green's-form integral (`Zagier (13)`), yielding the exact Fricke involution law $f(-1/(2z)) + \sqrt{2}\,z\,f(-z) = H_{W_2}(z)$ on $\operatorname{Re} z > 0$, exact Artin $L$-values $L_{\mathrm{odd}}(2k+1), L_{\mathrm{even}}(2k+2)$ in terms of $\widehat{f}_m$, and all roots $e(-h/N)$ at once.
5. **The literature**: L17 (Lovejoy's proof from the page images; Bettin–Drappeau for non-zero weight).

---

## Scripts

`psi_star/v277/sigma_root.py` with `run_log.txt` (21 checks, 20 seconds; mpmath and exact rationals; own code): A the identities of Lemma P378 at 113 primitive roots of order 2 to 100 and (d) for M up to 257; B the two formal series, the identity of Lemma P379 (c) to order 8, Λ(N) against six terms, and Corollary 54 (b) of v193 at N = 8, 18, 40, 102; C the two inequalities used in Lemma P379; D Theorem 309 for J = 0, …, 6 at fifteen values of N from 8 to 6000 (the working precision grows with N, since the terms of the sums reach e^{0.16N}); E Corollary 144.
