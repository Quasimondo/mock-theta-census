# Mock theta search: addendum v117 (the two-variable function behind G′(±1): F(T, Y) = Σ (−T)ⁿpⁿ(p; p²)_n·ω₀(Ypⁿ), its two functional equations, a scalar q-difference equation of order four for the member that gives G′, its poles in T and an entire normalisation with a two-component system; after notes by another model, every identity checked)

Session of 4 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). While v116 was written, another model (ChatGPT) worked on the second question of v115 §6: keep the argument of ω in Lemma P96 as a variable and look for a family. Mario Klingemann passed on its four notes and asked for a thorough check. The definitions and identities of §1 are from those notes. I checked each one by hand and as an exact power series; the proofs written below are mine. All identities are correct except one printed coefficient (§3). §2 is my assessment of what they give.

**Independent check** (Claude Opus, 4 Dec 2026, `psi_star/v120/check_v115_120.py`, one script for v115–v120, own code from the text; nothing from the scripts there). Lemma P98 (i): G′(ε) = −ε(1 − p)F(ε, p) exactly to p²⁰⁰; (A) and (B) at Y = p^m, m = −2 … 3; (ii) the equation (F) for F₁(T) to T⁸, all exactly to p¹⁶⁰. Not checked: (iii), (iv).

**Later remark** (4 Dec 2026, `docs/addendum-v119.md`). (1) §5 item 3 is answered: U = ½[ω₀(−1)F(T, p) + ω₀(1)F(−T, −p)], V = ½[ω₀(−p)F(T, p) − ω₀(p)F(−T, −p)], and X_n, Y_n, U, V have closed forms with Gaussian binomial coefficients (Lemma P100). (2) The sentence of §2 that U(±1), V(±1) "must carry the real exponents" says too little: they grow with the real exponent of (p; p²)∞ and with the tetrahedron at once (Observation M24), so the two terms of F₁ = Ω₁U + Ω₀V cancel to leading order and the split is not a way to step (R2) of v116.

Labels: **proved** (a complete argument is written here; nobody else has checked it; all of it also verified as exact power series to p¹²⁰), **interpretation**.

Notation of v115: q = p², |p| < 1; ω₀(Y) = Σ_{s≥0} p^{s(s+1)/2}Y^s/(q; q)_s, with ω₀(Y) = ω₀(qY) + pY·ω₀(pY); f(z) = Σ_n (p; q)_n zⁿ; a_n = ω₀(p^{n+1}); G′(ε) of v114. New: Ω_m = ω₀(p^m), so Ω₀ = a_{−1} and Ω₁ = a₀.

---

## 0. Summary

1. **The function (Lemma P98 (i); proved).** F(T, Y) = Σ_{n≥0} (−T)ⁿpⁿ(p; q)_n·ω₀(Ypⁿ) for |Tp| < 1, and G′(ε) = −ε(1 − p)·F(ε, p). It satisfies (A) F(T, Y) = F(T, qY) + pY·F(pT, pY) and (B) F(T, Y) = ω₀(Y) − pT·F(T, pY) + p²T·F(p²T, pY). (B) alone determines F among power series in T; (A) then follows from the recurrence of ω₀.
2. **One variable (Lemma P98 (ii); proved).** F₁(T) = F(T, p), the member with G′(ε) = −ε(1 − p)F₁(ε), satisfies

   (1 − p²T²)F₁(T) − p²T·F₁(pT) + p³(1 + p²)T²·F₁(p²T) + p³T·F₁(p³T) − p⁶T²·F₁(p⁴T) = Ω₁ + (p² − p)T·Ω₀.

   So F₁ = Ω₁·U + Ω₀·V with two power series U, V in T whose coefficients are polynomials in p: the solutions of the same equation with right sides 1 and (p² − p)T.
3. **Poles and an entire normalisation (Lemma P98 (iii); proved).** F(T, Y) = Σ_{r≥1} C_r(Y)/(1 + Tp^r), meromorphic in T with at most simple poles at T = −p^{−r}, and Σ_r C_r(Y)u^{r−1} = (p; q)∞·ω₀(Yu)/(pu²; q)∞. ℋ = (−Tp; p)∞·F is entire in T and Y.
4. **Parity (Lemma P98 (iv); proved).** With the even and odd parts of ω₀ in Y, F = F_e + F_o; F_e has its poles at odd r and F_o at even r; ℋ_e = (−pT; q)∞F_e and ℋ_o = (−qT; q)∞F_o are entire and satisfy a system of two equations.
5. **Assessment (§2).** The exact content is the equation of item 2: G′(±1) are values of a function that is q-holonomic in T, of order four with two inhomogeneous terms, and the inhomogeneous terms are the two blocks Ω₀, Ω₁ that carry the tetrahedron (v116). The resemblance to the family 𝔉(z, y; q) of this project is weaker than the notes say: the equation of 𝔉 in z has order two with one inhomogeneous term, and the Gaussian weights that the notes point to come from the product used to clear the poles.

---

## 1. Lemma P98

**Lemma P98 (proved).** After notes by another model.

- (i) For |Tp| < 1 and every Y, F(T, Y) = Σ_{n≥0} (−T)ⁿpⁿ(p; q)_n·ω₀(Ypⁿ) = Σ_{s≥0} p^{s(s+1)/2}Y^s/(q; q)_s·f(−Tp^{s+1}) converges, and G′(ε) = −ε(1 − p)·F(ε, p). It satisfies (A) and (B) of §0. If a power series Σ_n c_n(Y)Tⁿ satisfies (B), then c_n(Y) = (−1)ⁿpⁿ(p; q)_n·ω₀(pⁿY).
- (ii) Let F_m(T) = F(T, p^m). Then (C) F_m(T) = F_{m+2}(T) + p^{m+1}F_{m+1}(pT); (D) F₀(T) = Ω₀ − pT·F₁(T) + p²T·F₁(p²T); (E) F₁(T) = Ω₁ − pT·F₀(T) + p²T·F₁(pT) + p²T·F₀(p²T) − p³T·F₁(p³T); and the equation of §0 item 2, called (F). With a_n = X_n·a₀ + Y_n·a_{−1} (X₀ = 1, X_{−1} = 0, Y₀ = 0, Y_{−1} = 1, and the recurrence a_{n+2} = a_n − p^{n+2}a_{n+1} for both): F₁ = Ω₁·U + Ω₀·V with U = Σ (−T)ⁿpⁿ(p; q)_n X_n and V likewise with Y_n; if L denotes the left side of (F), L·U = 1 and L·V = (p² − p)T.
- (iii) (G) F(T, Y) = (p; q)∞·Σ_{s,j≥0} p^{s(s+1)/2+j}Y^s/((q; q)_s(q; q)_j(1 + Tp^{s+2j+1})); (H) F(T, Y) = Σ_{r≥1} C_r(Y)/(1 + Tp^r) with C_r(Y) = (p; q)∞·Σ_{s+2j+1=r} p^{s(s+1)/2+j}Y^s/((q; q)_s(q; q)_j); (I) Σ_{r≥1} C_r(Y)u^{r−1} = (p; q)∞·ω₀(Yu)/(pu²; q)∞ for |u| < |p|^{−1/2}. The series (H) converges for every T that is not of the form −p^{−r}, so F is meromorphic in T with at most simple poles there, and ℋ(T, Y) = (−Tp; p)∞·F(T, Y) is entire in T and Y. It satisfies (J) ℋ(T, Y) = ℋ(T, qY) + pY(1 + Tp)·ℋ(pT, pY) and (K) ℋ(T, Y) = (−Tp; p)∞·ω₀(Y) − pT·ℋ(T, pY) + p²T(1 + Tp)(1 + Tp²)·ℋ(p²T, pY). Its Taylor coefficients are h_N(Y) = p^{N(N+1)/2}/(p; p)_N·Σ_{n=0}^{N} (p^{−N}; p)_n(p; q)_n pⁿ·ω₀(Ypⁿ).
- (iv) Let ω_e, ω_o be the even and odd parts of ω₀ and F_e, F_o the same sums with ω_e, ω_o. F_e has poles only at T = −p^{−r} with r odd and F_o only with r even; ℋ_e = (−pT; q)∞·F_e and ℋ_o = (−qT; q)∞·F_o are entire, ℋ = (−qT; q)∞·ℋ_e + (−pT; q)∞·ℋ_o, and

    ℋ_e(T, Y) = ℋ_e(T, qY) + pY(1 + pT)·ℋ_o(pT, pY),  ℋ_o(T, Y) = ℋ_o(T, qY) + pY·ℋ_e(pT, pY).

  Their Taylor coefficients are e_N(Y) = p^{N²}/(q; q)_N·Σ_{n=0}^{N} (q^{−N}; q)_n(p; q)_n qⁿ·ω_e(Ypⁿ) and o_N(Y) = p^{N(N+1)}/(q; q)_N·Σ_{n=0}^{N} (q^{−N}; q)_n(p; q)_n pⁿ·ω_o(Ypⁿ), with e_N(Y) − e_N(qY) = p^{N+1}Y·[o_N(pY) + o_{N−1}(pY)] and o_N(Y) − o_N(qY) = p^{N+1}Y·e_N(pY).

Proof. (i) ω₀(Ypⁿ) → 1 and (p; q)_n is bounded, so the first series converges for |Tp| < 1; Σ_n (−T)ⁿpⁿ(p; q)_n p^{ns} = f(−Tp^{s+1}) gives the second, the double series being absolutely convergent. At Y = p, T = ε the first is form (iv) of Lemma P96. (A): the recurrence of ω₀ at Ypⁿ, and Σ_n (−T)ⁿpⁿ(p; q)_n·pYpⁿ·ω₀(Yp^{n+1}) = pY·F(pT, pY). (B) and uniqueness: comparing coefficients of Tⁿ, (B) says c₀ = ω₀(Y) and c_n(Y) = −p(1 − p^{2n−1})·c_{n−1}(pY) for n ≥ 1.

(ii) (C) is (A) at Y = p^m. (D) and (E) are (B) at Y = 1 and Y = p, with F₂(T) = F₀(T) − p·F₁(pT) from (C) in (E). Inserting (D) at T and at p²T into (E) and collecting gives (F). The X_n, Y_n are polynomials in p, so U, V are power series in T with coefficients in ℤ[p], and F₁ = Ω₁U + Ω₀V termwise. The coefficient of Tⁿ in L·g is g_n plus a combination of g_{n−1}, g_{n−2}, so a power series solution of L·g = r is unique. The derivation of (F) uses only the recurrence of the sequence Ω_m, so (F) holds with any solution of that recurrence in its place; for the solutions (X_n) and (Y_n) it reads L·U = 1 and L·V = (p² − p)T. (Both are also verified directly.)

(iii) (G): Lemma P96 (i), f(z) = (p; q)∞·Σ_j p^j/((q; q)_j(1 − zp^{2j})), at z = −Tp^{s+1}. (H): collect r = s + 2j + 1. (I): the sum over s and j factorises, Σ_j (pu²)^j/(q; q)_j = 1/(pu²; q)∞. By (I), |C_r(Y)| ≤ c·ρ^r for every ρ > |p|^{1/2}, locally uniformly in Y, so (H) converges locally uniformly away from the points −p^{−r} and defines the meromorphic continuation; the product (−Tp; p)∞ = Π_{r≥1} (1 + Tp^r) cancels the poles. (J), (K): (A), (B) times (−Tp; p)∞, with (−Tp; p)∞ = (1 + Tp)·(−Tp²; p)∞. Coefficients: Euler's expansion (−Tp; p)∞ = Σ_j p^{j(j+1)/2}T^j/(p; p)_j and p^{(N−n)(N−n+1)/2}/(p; p)_{N−n} = (−1)ⁿ(p^{−N}; p)_n·p^{N(N+1)/2}/(p; p)_N.

(iv) In (G) the terms with s even have r odd and those with s odd have r even. (−pT; q)∞ = (1 + pT)·(−p³T; q)∞ and (−qT; q)∞ at pT is (−p³T; q)∞, which gives the factor 1 + pT in the first equation and 1 in the second, from the two parity parts of (A). Coefficients as in (iii), with (−pT; q)∞ = Σ p^{j²}T^j/(q; q)_j and (−qT; q)∞ = Σ p^{j(j+1)}T^j/(q; q)_j. ∎

---

## 2. Assessment

- **What is gained (interpretation).** G′(±1) are two values of one function of T that satisfies a linear q-difference equation with polynomial coefficients. Everything that is not polynomial in p enters through the two numbers Ω₀ = ω₀(1), Ω₁ = ω₀(p). At p = −e^{−t} these are, by Lemma P97 of v116, combinations of ω at the imaginary arguments ±i and ±i·p₀, the carriers of the exponent ±i·Cl₂(π/3). U(±1) and V(±1) are series with integer coefficients in p; they must carry the real exponents of v115, v116, and they are not understood. This does not shorten the proof asked for in v116 §4: (R2) there is now a statement about U(±1), V(±1).
- **The poles (interpretation).** For p → −1 the poles T = −p^{−r} approach T = +1 for odd r and T = −1 for even r, from outside the unit circle. So the two points at which G′(±1) are taken are limits of poles, G′(1) of those of F_e and G′(−1) of those of F_o. For fixed n the Taylor coefficients (−1)ⁿpⁿ(p; q)_n·a_n grow like 2ⁿ as p → −1, which is the divergent series of v116 §2; the function itself is analytic for |T| < 1/|p|.
- **The resemblance to 𝔉(z, y; q).** 𝔉(z) = 1 + zq·𝔉(zq) − yzq·𝔉(zq²) (v18): order two in z, one inhomogeneous term. (F) has order four and two inhomogeneous terms; the homogeneous equation (E − 1)(E − p)L, E the shift T → pT, has order six. So if F₁ is the third order analogue, its frame has six entries where that of 𝔉 has three. The weights p^{N(N+1)}/(q; q)_N in o_N, which one note compares with the weights of the dual series 𝒲, are the coefficients of the product (−qT; q)∞ that was multiplied in; any series would show them. What is shared with 𝒲 is the factor (p; q)_n and the kind of equation, no more.
- **What the notes do not contain** and would be the test of the hypothesis of a family: a transformation of F(T, Y) under x → −1/x, that is, a state integral whose residues are the terms of (G) or (H).

---

## 3. One correction to the notes

The Taylor coefficient h₂ is p³/((1 − p)(1 − p²))·ω₀(Y) − p²·ω₀(pY) + p²(1 − p)(1 − p³)·ω₀(p²Y). The note has −p²(1 − p)·ω₀(pY) for the middle term. The general formula for h_N in the same note is correct. Nothing else was found.

---

## 4. Numerics

`psi_star/v117/family.py`, complete log: every identity of Lemma P98 as an exact power series in p with rational coefficients to p¹²⁰, at the points (T, Y) = (1, p), (−1, p), (2/3, −5/7), (−3p/2, 4p²/3), (1, 1); the coefficients h_N, e_N, o_N for N ≤ 5; (I) at two values of u.

---

## 5. Open

1. The homogeneous solutions of L: whether L factorises, and whether U(±1), V(±1) are known series.
2. A state integral for F(T, Y), with the transformation x → −1/x.
3. The values F(−T, −p). With the second solution ã_n = (−1)ⁿω₀(−p^{n+1}) of the recurrence, Σ_n (−T)ⁿpⁿ(p; q)_n·ã_n = F(−T, −p), and X_n = (a_n·ã_{−1} − ã_n·a_{−1})/(a₀·ã_{−1} − ã₀·a_{−1}). So U and V are combinations of F(T, p) and F(−T, −p) with coefficients built from ω₀(±1), ω₀(±p). Not examined.

---

## 6. Scripts

`psi_star/v117/family.py`, log `run_log.txt`.
