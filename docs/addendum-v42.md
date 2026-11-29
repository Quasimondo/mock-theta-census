# Mock theta search: addendum v42 (the single-sum formula for the whole family; the classical points; Ramanujan's identity of page 27)

Session of 29 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Task: open item 3 of v41, the single-sum construction at the mock points. Result: the formula of v41 holds for the whole family 𝔉(z, y; q) with a three-line proof (Theorem 32); at the classical points it gives uniform formulas for φ₀, φ₁, ψ₀, ψ₁; and it turns out to be the companion of an identity on page 27 of Ramanujan's Lost Notebook. So the general formula is not new in substance. Scripts and output are in `psi_star/v42/`.

**Independent check** (Claude Opus, 29 Nov 2026, `psi_star/v43/check_v40_43.py`, own code; a spot check). Theorem 32 (a) and (d), with c = ζ·y·q^{−1/4} as stated, at two random points (ζ, y, x), one with |y| > 1 and Re x < 0: ≤ 4·10⁻³¹ at 30 digits. The classical points of §3, the bilateral identity of §2 and the comparison with Dixit–Kumar were read, not recomputed.

Labels: **proved** (a complete argument is written here or in an earlier addendum; nobody else has checked it), **verified** (numerics or exact power series to a stated order), **literature** (a statement taken from a cited paper; I verified it numerically but did not check its proof).

Notation. |q| < 1, y ≠ 0, ζ ∈ ℂ; fractional powers of q with one fixed branch of log q.

  𝔉(z, y; q) = Σ zⁿ q^{n(n+1)/2} (y;q)_n,  H(ζ) = Σ ζ^m q^{m²/4}/(q;q)_m,
  T_n(y) = Σ_{m=0}^{n} (q/y)^m/(q;q)_m,  𝒯_y(ζ) = Σ_{n≥0} (ζy)ⁿ q^{n(n−2)/4} T_n(y).

In v41 (q = r², y = −r, ζ = x·r^{1/2}): H(ζ) = G(x), 𝒯_y(ζ) = 𝒯(−x), 𝔉 = U(x²).

---

## 0. Summary

1. **Theorem 32 (proved).** For z = −ζ²y/q:

     𝔉(z, y; q) = ½·[H(−ζ)·𝒯_y(ζ) + H(ζ)·𝒯_y(−ζ)].

   So every member of the family is the even part in ζ of (Nahm-type sum) × (theta-weighted partial sums). The proof is the q-binomial theorem, twice. Theorem 31 of v41 is the case y = −q^{1/2}, ζ = i·q^{1/4}.
2. **It is the companion of an identity of Ramanujan (literature + verified).** Page 27 of the Lost Notebook has the same identity for the series Σ a^{−2m} q^{m²}/(bq;q)_m, as stated by Dixit and Kumar (arXiv:2411.06412, eq. (1.1)). That series and 𝔉 are the two halves of one bilateral series. Theorem 32 and Ramanujan's identity add up to a theta identity for the bilateral series (§2; verified to 30 digits). So Theorem 32 is Ramanujan's identity for the other half. I did not find out whether this half is stated in the literature.
3. **The classical points (verified exactly to t²⁴⁰).** With Rogers' products P₀, P₁ and Ev = even part in t:

     φ₀(t²) = Ev[P₀·Σ t^{n²}·T_n],  φ₁(t²) = t²·Ev[P₁·Σ t^{n²+2n}·T_n],  T_n = Σ_{m≤n} (−t²)^m/(t⁴;t⁴)_m,
     ψ₁(t⁴) = Ev[P₀·Σ t^{n²+2n}·T′_n],  ψ₀(t⁴) = t⁴·Ev[P₁·Σ t^{n²+4n}·T′_n],  T′_n = Σ_{m≤n} (−1)^m/(t⁴;t⁴)_m.

   The Casoratian identity of v41 becomes the classical relation G(q)·H(−q) + G(−q)·H(q) = 2(−q²;q²)∞² of the Rogers–Ramanujan functions.
4. **What this says about the sign twist.** The series μ₊ − i·μ₋ of v41 is Ramanujan's partial-sum theta function at a = −i·r^{1/2}, b = −1/r. In the classical fifth-order cases a is a sign times a power of the nome; the sign twist is the same two-variable function with a fourth root of unity in place of the sign. That is where the object sits in the literature. It is still not identified as a mock, false or mixed object.

---

## 1. Theorem 32

**Theorem 32 (proved).** Let |q| < 1, y ≠ 0, ζ ∈ ℂ, z = −ζ²y/q, ζ′ = ζ·q^{1/2}, c = ζ·y·q^{−1/4}.

- (a) 𝔉(z, y; q) = ½·[H(−ζ)·𝒯_y(ζ) + H(ζ)·𝒯_y(−ζ)].
- (b) H(ζ′)·𝔉(z, y; q) + c·H(ζ)·𝔉(zq, y; q) = 𝒯_y(ζ).
- (c) H(ζ)·H(−ζ′) + H(ζ′)·H(−ζ) = 2.
- (d) 𝒯_y(ζ) − c·𝒯_y(ζ′) = H(ζ′).

Proof.

*(d).* c·𝒯_y(ζ′) = Σ_{n≥1} (ζy)ⁿ q^{n(n−2)/4} T_{n−1}, so the difference is Σ (ζy)ⁿ q^{n(n−2)/4}·(q/y)ⁿ/(q;q)_n = Σ ζⁿ q^{n(n+2)/4}/(q;q)_n = H(ζ′).

*(c).* H(ζ) − H(ζq) = ζ·q^{1/4}·H(ζ′) (compare coefficients). Put g_j = H(ζq^{j/2}), ĝ_j = H(−ζq^{j/2}), c_j = ζ·q^{j/2+1/4}. Then g_j = g_{j+2} + c_j·g_{j+1} and ĝ_j = ĝ_{j+2} − c_j·ĝ_{j+1}, so V_j := g_j·ĝ_{j+1} + g_{j+1}·ĝ_j = g_{j+2}·ĝ_{j+1} + g_{j+1}·ĝ_{j+2} = V_{j+1}. Hence V₀ = lim V_j = 2.

*(a).* Both sides are entire in ζ and even. The coefficient of ζ^{2n} on the left is (−1)ⁿ yⁿ q^{n(n−1)/2} (y;q)_n. On the right it is Σ_{k=0}^{2n} (−1)^k y^k q^{e(k)} T_k/(q;q)_{2n−k} with e(k) = [(2n−k)² + k² − 2k]/4 = n² − nk + k(k−1)/2. Insert T_k = Σ_{j≤k} (q/y)^j/(q;q)_j and collect the power y^d, d = k − j, with M = 2n − d:

  coefficient of y^d = (−1)^d q^{e₀}/(q;q)_M · Σ_{j=0}^{M} (−1)^j q^{j(j−1)/2} [M over j]·X^j,  X = q^{d+1−n},  e₀ = [(2n−d)² + d² − 2d]/4,

because e(j + d) + j = e₀ + j(j−1)/2 − j(n − d − 1). By the q-binomial theorem the sum is (X;q)_M = (q^{d+1−n};q)_{2n−d}. For d < n this contains the factor 1 − q⁰ and vanishes. For d = n + i, 0 ≤ i ≤ n, we have M = n − i and (q^{i+1};q)_{n−i} = (q;q)_n/(q;q)_i = (q;q)_M·[n over i], and e₀ = n(n−1)/2 + i(i−1)/2. So the right side is (−1)ⁿ yⁿ q^{n(n−1)/2}·Σ_i (−1)^i q^{i(i−1)/2} [n over i] y^i = (−1)ⁿ yⁿ q^{n(n−1)/2} (y;q)_n, by the q-binomial theorem again.

*(b).* Write (a) at ζ and at ζ′ (which replaces z by zq), and eliminate 𝒯_y(±ζ′) by (d). The result is ½·𝒯_y(ζ)·[H(ζ′)·H(−ζ) + H(ζ)·H(−ζ′)], which is 𝒯_y(ζ) by (c). ∎

Remarks.

- **A second proof of (b).** The Casoratian argument of v41 (steps 1 to 6) works for every ζ and y with the homogeneous solutions (ζ/z)^j q^{−j(j+2)/4}·H(ζq^{j/2}) of 𝔉(z) = 1 + zq·𝔉(zq) − zqy·𝔉(zq²). It gives (b) directly.
- **The finite identity** in the proof of (a) is checked in exact rational arithmetic for n ≤ 7.
- **𝒯 in the language of v29.** By (d), 𝒯_y solves a first-order equation whose right side is a homogeneous solution of the second-order equation. This is the "Appell–Lerch type, one level up" pattern of v29.

---

## 2. Ramanujan's identity

**The identity (literature).** A. Dixit and G. Kumar, *The Rogers–Ramanujan dissection of a theta function*, arXiv:2411.06412, state the identity of page 27 of the Lost Notebook as their eq. (1.1). In the present notation, with

  A = Σ_m a^{−2m} q^{m²}/(bq;q)_m,  A₁ = Σ_m a^{−2m} q^{m²+m}/(bq;q)_m,  R_n = Σ_{ℓ<n} b^ℓ/(q;q)_ℓ,  Θ(a) = Σ_{n∈ℤ} aⁿ q^{n²/4},

it reads

  (R)  A·H(ab) + (q^{1/4}/a)·A₁·H(ab·q^{1/2}) = Θ(a)/(bq;q)∞ − (1 − b)·Σ_{n≥1} aⁿ q^{n²/4} R_n.

According to that paper, special cases are a modular relation between the Rogers–Ramanujan functions and a relation between the fifth-order functions f₀(q⁴), f₁(q⁴) and G(q), H(q) (their eq. (1.7)); their main theorem generalises (R) to q^{n²/(2s)}. (When this section was written I had read the paper through a summary of its arXiv page only; see §8 for the reading of the full text.)

**Theorem 32 in the same variables (proved).** Put y = 1/b, ζ = ab·q^{1/2}, so z = −b·a². Since T_n(1/b) = (1 − b)·R_n + bⁿ/(q;q)_n, Theorem 32 (b) reads

  (T)  H(abq)·𝔉(z) + a·q^{1/4}·H(ab·q^{1/2})·𝔉(zq) = H(ab) + (1 − b)·Σ_{n≥1} aⁿ q^{n²/4} R_n.

**The two halves of a bilateral series (proved, given (R)).** For m ≥ 1, the term of index −m of Σ a^{−2m} q^{m²}/(bq;q)_m is (−b·a²)^m q^{m(m+1)/2} (1/b;q)_m. So the bilateral series is Bil(a) = A + 𝔉(z, 1/b; q) − 1, and in the same way A₁ + 𝔉(z/q, 1/b; q) − 1 = Bil(a·q^{−1/2}). Adding (R) and (T), and using H(ab) = H(abq) + ab·q^{1/4}·H(ab·q^{1/2}) and the equation of 𝔉 at z/q, gives

  (B)  H(ab)·Bil(a) + (q^{1/4}/a)·H(ab·q^{1/2})·Bil(a·q^{−1/2}) = Θ(a)/(bq;q)∞.

So (R) is the statement for the half m ≥ 0, (T) the statement for the half m < 0, and the partial-sum terms cancel in the sum. All three are verified to 30 digits at four points.

**Status.** Theorem 32 is proved here independently, but in substance it is Ramanujan's identity (R) for the other half of the bilateral series. I do not claim it is new. What I did not find out: whether (T) or (B) is stated in the literature. Dixit and Kumar prove their theorem from two partial-theta identities; I did not compare those with (T).

---

## 3. The classical points

Put q = t⁴. The homogeneous solutions at the mock points are

  P₀(t) = Σ t^{m²}/(t⁴;t⁴)_m = (t²;t⁴)∞·G(t),  P₁(t) = Σ t^{m²+2m}/(t⁴;t⁴)_m = (t²;t⁴)∞·H_RR(t),

with the Rogers–Ramanujan functions G(t) = 1/((t;t⁵)∞(t⁴;t⁵)∞), H_RR(t) = 1/((t²;t⁵)∞(t³;t⁵)∞) (Rogers; **verified** as power series to t²⁴⁰).

**Corollary (proved, given Rogers' two product formulas; verified exactly to t²⁴⁰).**

| function | point (ζ, y) | formula |
|---|---|---|
| φ₀(t²) = Σ t^{2n²}(−t²;t⁴)_n | ζ = 1, y = −t² | Ev[P₀·Σ t^{n²}·T_n] |
| φ₁(t²) | ζ = t², y = −t² | t²·Ev[P₁·Σ t^{n²+2n}·T_n] |
| ψ₁(t⁴) = Σ t^{2n(n+1)}(−t⁴;t⁴)_n | ζ = 1, y = −t⁴ | Ev[P₀·Σ t^{n²+2n}·T′_n] |
| ψ₀(t⁴) | ζ = t², y = −t⁴ | t⁴·Ev[P₁·Σ t^{n²+4n}·T′_n] |

with T_n = Σ_{m≤n} (−t²)^m/(t⁴;t⁴)_m and T′_n = Σ_{m≤n} (−1)^m/(t⁴;t⁴)_m. The half identities (Theorem 32 (b)) are

  P₁(t)·φ₀(t²) − P₀(t)·φ₁(t²)/t = Σ (−1)ⁿ t^{n²} T_n,  P₁(t)·ψ₁(t⁴) − P₀(t)·ψ₀(t⁴)/t = Σ (−1)ⁿ t^{n²+2n} T′_n.

Remarks.

- **One function for each pair.** φ₀ and φ₁ both come from S(t) = Σ t^{n²} T_n (φ₁(t²) is also t·(odd part of P₁·S)); ψ₀ and ψ₁ both come from S′(t) = Σ t^{n²+2n} T′_n. S = 1 + t − t³ + t⁴ − t⁶ − t⁷ + t⁸ + t⁹ − t¹⁰ − 2t¹¹ + …
- **The Casoratian is classical.** Theorem 32 (c) at ζ = 1 is P₀(t)·P₁(−t) + P₀(−t)·P₁(t) = 2, that is G(t)·H_RR(−t) + G(−t)·H_RR(t) = 2/(t²;t⁴)∞² = 2(−t²;t²)∞². This is a known relation of the Rogers–Ramanujan functions (eq. (6.3) of Dixit–Kumar).
- **The ψ-formula against the literature.** According to Dixit–Kumar, their eq. (1.7) is (R) at a = b = −1 with q replaced by q⁴: a relation between f₀(q⁴), f₁(q⁴), G(q) and H(q). The matching case of (T) has y = −1, where 𝔉(1, −1; q) = 1 + 2ψ₀(q); the ψ-formulas of the table are at y = −q, one lattice step away. At this point Bil = f₀ + 2ψ₀, so (B) is of the type of Watson's relations f_j + 2ψ_j = (sums of theta products) (v29).
- **The single sums at the mock points are mixed mock modular forms**: by the half identities they are (modular) × (mock theta) combinations. This is the model case for μ₊ of v41, where the homogeneous solutions are not products.

---

## 4. The sign twist in this frame

At the point of v41 (q = r², y = −r, ζ = i·r^{1/2}), Ramanujan's variables are b = −1/r and a = −i·r^{1/2}, and

  μ₊ − i·μ₋ = (1 − i)·𝒯(−i; r) = (1 − i)·[G(i/r) + (1 + 1/r)·Σ_{n≥1} (−i)ⁿ r^{n(n+1)/2} R_n],  R_n = Σ_{ℓ<n} (−1/r)^ℓ/(r²;r²)_ℓ

(**proved**: (T) with these values, where H(ab) = G(i/r); checked to 25 digits at one r). So the content of the sign twist is the partial-sum theta function Σ aⁿ q^{n²/4} R_n of Ramanujan's identity at a fourth root of unity times r^{1/2}. In the classical cases of §3 the corresponding a is −1, −t², −t², −t⁴: a sign times a power of the nome, and there the Nahm-type sums H are Rogers' products. At the sign twist a is ±i times a power of the nome; there the sums H are not products (v39), and the single sum splits into the free and the rigid part of v41.

---

## 5. Numerical checks (`psi_star/v42/run_log.txt`)

| check | result |
|---|---|
| the finite identity of the proof of (a), exact rational arithmetic, n ≤ 7, three (q, y) | exact |
| Theorem 32 (a), (b), (c), (d), 30 digits, five points (two with |q/y| > 1; one is the sign twist) | ≤ 9·10⁻³⁰ |
| P₀, P₁ against Rogers' products; P₀(t)P₁(−t) + P₀(−t)P₁(t) = 2 | exact to t²⁴⁰ |
| the four formulas of §3 and the two half identities | exact to t²⁴⁰ |
| (R), (T), (B), 30 digits, four points (q, a, b), one of them a = 1, b = −1 | ≤ 8·10⁻³¹ |

---

## 6. Open

1. **Is (T) or (B) in the literature?** A reading of Dixit–Kumar §3 (their two partial-theta identities) and of Andrews' treatment of page 27 would settle it.
2. **What μ₊ and μ₋ are** (v41 §5), now in this form: the modular behaviour of Σ aⁿ q^{n²/4} R_n at a fourth root of unity.
3. **The other mock points of the family.** The same table for other (ζ, y) where H is a product (tenth-order functions, if any lie in the family). Not done.
4. Unchanged: v41 §5 item 4.

---

## 7. Scripts (`psi_star/v42/`)

- `g1_general.py [a b]`: the finite identity in exact rational arithmetic; Theorem 32 at five points, 30 digits.
- `m1_mock.py [order]`: the classical points as exact integer power series in t. No external modules.
- `r1_ramanujan.py`: (R), (T), (B) at four points, 30 digits.
- `run_log.txt`: output of the three scripts in this order (`m1_mock.py 240`). `README.md`.
- `n1_nome.py [order]`: §8: the sign twist in the nome q = −r, the identity of Andrews quoted by Dixit–Kumar, their Corollary 1.8; exact integer power series; output in `nome_log.txt`.

---

## 8. Later remarks: after reading Dixit–Kumar in full (29 Nov)

Mario Klingemann uploaded the paper (arXiv:2411.06412v1, 23 pages); I read all of it. References below are to its numbering.

**What is and is not in the paper.**

- (R) is their (1.1) = Corollary 1.2, the case s = 2 of their Theorem 1.1. My transcription in §2 is correct.
- **(T) and (B) are not in the paper.** The series 𝔉 (a Pochhammer symbol in the numerator) does not occur in it. Their proof splits (R) differently: Theorem 3.4 keeps the tail n > sm + k of the Nahm-type sum and gives the part Σ_{n≥1} of the theta function together with the partial-sum term; Theorem 3.5 keeps the terms n ≤ sm + k and gives the part Σ_{n≤0}. So the status of (T), (B) in the literature is still open; the places to look are Andrews, *Partitions: Yesterday and Today* (New Zealand Math. Soc., 1979), Chapter II, where (R) was first proved, and Andrews–Berndt, *Ramanujan's Lost Notebook, Part II*, §7.2.
- **Theorem 32 (c) is in the paper** (the display before the end of their §6): they obtain H(a·q^{1/2})·H(−a) + H(−a·q^{1/2})·H(a) = 2 from (R) at b = 1 and Ramanujan's companion identity (6.1) of page 26, and specialise it to (6.3). They remark that this derivation seems not to have been noticed before. Here it is a three-line consequence of the equation of H.
- **Nothing on fourth roots of unity.** Their concluding section distinguishes a = b = 1 (modular) from a = b = −1 (mock: third order for s = 1, fifth order for s = 2) and says that for s > 2 the identities leave the modular world. Other values of a are not discussed.
- **A question of theirs that this project answers in part.** Their problem (1) asks whether (1.1) and its companion (6.1), which "vaguely resemble a pair of inversion formulas", hint at some homogeneous system. In the present setting they do: the series A, 𝔉 and the two Nahm-type sums are the solutions of one second-order q-difference equation (v29, v34), (R), (T), (B) are Casoratian identities of its frame, and the frame has an explicit inverse and an S-transformation by state integrals (v30, v35).

**The sign twist in the nome q = −r (proved; `n1_nome.py`, exact to q²⁰⁰).** The paper points out (after Corollary 1.8) that Σ q^{n(n+1)/2}/(q²;q²)_n is the main object of Andrews, *Ramanujan's "Lost" Notebook IV: Stacks and alternating parity in partitions* (Adv. Math. 53 (1984)), with four identities in the Lost Notebook. These are our Nahm-type sums: with r = −q the sign patterns of period 4 disappear,

  B₁(r) = G(1), A₁(r) = G(−1), A₃(r) = G(q), A₂(r) = G(−q), where G(x) = Σ x^m q^{m(m+1)/2}/(q²;q²)_m,
  u(r) = Σ (−1)ⁿ q^{n(n+1)} (q;q²)_n, v(r) = Σ (−1)ⁿ q^{n(n+3)} (q;q²)_n,
  μ₊ = Σ_n q^{n(n+1)/2} T_n, μ₋ = Σ_n (−1)ⁿ q^{n(n+1)/2} T_n, T_n = Σ_{m≤n} q^m/(q²;q²)_m.

So in the nome q = −r:

- μ₊ and σ have positive coefficients (this is the alternating sign pattern of v40, now explained): μ₊ = 1 + q + q² + q³ + 2q⁴ + q⁵ + 3q⁶ + 2q⁷ + 3q⁸ + 4q⁹ + … The OEIS has no match for 1, 1, 1, 1, 2, 1, 3, 2, 3, 4, 4, 5, 5, 8, 6, 10, 9, 13, 11, 16, 15, 22 (queried by Mario Klingemann, 29 Nov).
- T_n is the generating function of partitions into at most n odd parts, and q^{n(n+1)/2} is a staircase, so μ₊ counts partitions into distinct parts with parity conditions on the differences. This is the subject of Andrews' paper (the generating function Σ_{n≥1} q^{n(n−1)/2}/(q²;q²)_n is OEIS A179080 according to Dixit–Kumar).
- In Ramanujan's variables the sign twist has real parameters: nome Q = q², b = Q^{−1/2}, a = ±Q^{1/4}.

**One of the four Lost Notebook identities (literature; verified exactly to q²⁰⁰).** Quoted in their §4.2 from Andrews:

  G(1)·(−q;−q)∞ = Σ_{n≥0} q^{2n²+n}/(−q²;q²)_n + 2·Σ_{n≥1} q^{n²}(−q²;q²)_{n−1}.

The right side is the bilateral series Σ_{n∈ℤ} q^{2n²+n}/(−q²;q²)_n (**proved**: the term of index −m is 2q^{m²}(−q²;q²)_{m−1}). So this identity says that at this point the bilateral series is a product times one Nahm-type sum, namely the sum B₁ of the sign twist. Their Corollary 1.8 (verified exactly to q²⁰⁰) is (R) at the same point, where the theta function vanishes.

**A related paper (literature, read through a summary of its arXiv page, and not to the end).** A. Folsom, J. Males, L. Rolen, M. Storzer, *Oscillating asymptotics and conjectures of Andrews*, arXiv:2305.16654, study the sibling series v₁(q) = Σ q^{n(n+1)/2}/(−q²;q²)_n from the same paper of Andrews (our G(1) has (q²;q²)_n in the denominator). According to the summary they obtain its asymptotics at roots of unity with methods inspired by Garoufalidis–Zagier and the circle method, state no modular or mock modular law for it, and say that a q-series identity for it would be of interest. So for the nearest relative in the literature the nature is also open; the tools they use are the ones of v19 to v25 here.

**The function itself in the literature (found by Mario Klingemann; literature, read through a summary of the first part of its arXiv page).** M.-J. Jang, *Asymptotic behavior of odd-even partitions*, arXiv:1703.01837 (Electron. J. Combin. 24 (2017) P3.62), studies exactly G(1) = Σ q^{m(m+1)/2}/(q²;q²)_m, that is B₁(−q), the Nahm-type sum of the rigid direction of the sign twist. According to the summary:

- G(1) is the generating function of the odd-even partitions of Andrews (parts alternate in parity, smallest part odd); OE(n) = 1, 1, 0, 2, 0, 2, 1, 3, 1, … (**verified** against our series).
- Ramanujan's Lost Notebook has no product for it, and Zagier's table of modular Nahm sums excludes it: it is not modular. In Nahm's notation it is the case A = ½, B = ¼ in the nome q² (my reading; the cases B = 0 and B = ½ are Rogers' products P₀, P₁ of §3).
- Theorem: OE(n) ~ e^{π√(n/5)}/(2√5·n^{3/4}). Our coefficients give the ratios 0.91, 0.98, 0.98, 0.97 at n = 50, 100, 150, 200 (**verified**; the sequence is not monotone).
- The companion for overpartitions is a product times the third-order mock theta function f(q), a mixed mock modular form.

**What this project has for that function, beyond asymptotics (proved in v39, v41).** With r = −q, the vectors D̂₋ = (B₁, A₃/r) = (G(1), −G(q)/q) and D̂₊ = (A₁, −A₂/r) = (G(−1), G(−q)/q) satisfy M(τ)·D̂_±(−1/τ) = λ_±(τ)·D̂_±(τ), with λ_± elementary and M a matrix of kernel-free state integrals that is holomorphic on the cut plane ℂ ∖ (−∞, 0]. So the non-modular function of Andrews and Jang has an exact law under τ → −1/τ whose "matrix" is not constant but extends across the real axis. This is the pattern of Garoufalidis–Zagier for Nahm sums that are not modular. Jang's exponent π√(n/5) should follow from the asymptotics of these state integrals (v19); not done.

**Later (v43).** Jang's paper has since been read in full, and the test proposed above is done in `docs/addendum-v43.md`: her asymptotic formula is the leading term of an exact state-integral formula, and at q = −1 the function oscillates.

**Next lead.** Andrews' 1984 paper and its four identities (1.8) to (1.11) for G(1): they express the homogeneous solutions of the sign twist through series of mock or false type, which is the most direct route to "what D₊ and σ are". I do not have that paper.

**Later (v46).** The paper has been read in full; see `docs/addendum-v46.md`. Its identities are at the point z = 1 of the family, not at the sign twist z = −1, so they do not settle what σ is.
