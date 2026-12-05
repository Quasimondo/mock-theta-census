# Mock theta search: addendum v46 (Andrews' paper on odd-even partitions read in full; a note for outside readers)

Session of 29 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Two tasks: (1) read G. E. Andrews, *Ramanujan's "Lost" Notebook IV: Stacks and alternating parity in partitions*, Adv. Math. 53 (1984), 55–74 (uploaded by Mario Klingemann; 20 pages, all read), the lead named in v42 §8; (2) write a standalone note on the partition result of v43 to v45. Results: the note is `docs/odd-even-partitions-note-v1.md` (since revised: `docs/odd-even-partitions-note-v2.md`). Andrews' paper does not identify the series σ, μ₊ of the sign twist; it places 𝒪 among Ramanujan's identities and links it to the series v₁ of Folsom–Males–Rolen–Storzer. Script and output are in `psi_star/v46/`.

**Independent check** (Claude Opus, 29 Nov 2026, `psi_star/v47/check_v46_47.py`, own code; a spot check). Ramanujan's identities (1.10) and (1.11) as quoted in §1, and θ₄·𝒪 = v₁(−q) − 2P, hold exactly as integer power series to q¹⁶¹⁰, with v₁(q) = Σ q^{m(m+1)/2}/(−q²;q²)_m and P as in §1. (1.8), (1.9), the growth table and the reading of the paper were not checked.

Labels: **literature** (taken from the paper), **verified** (exact integer power series to q³⁰⁰⁰), **proved**.

Notation: 𝒪(q) = Σ q^{m(m+1)/2}/(q²;q²)_m = G(1; q); v₁(q) = Σ q^{m(m+1)/2}/(−q²;q²)_m; θ₄(q) = Σ (−1)ⁿq^{n²} = (q;q)∞/(−q;q)∞; U(z; q) = Σ zⁿq^{n(n+1)}(−q;q²)_n as in v35.

---

## 1. What the paper contains (literature)

- OE(n) and its generating function 𝒪; the remark that 𝒪 has no product formula in the list of classical series of this shape.
- Four identities from the Lost Notebook, with proofs (bilateral series for the first two; two lemmas on truncated series and three ₁₀φ₉ transformations for the other two):
  - (1.8) (−q;−q)∞·𝒪(q) = Σ_{n≥0} q^{2n²+n}/(−q²;q²)_n + 2·Σ_{n≥1} q^{n²}(−q²;q²)_{n−1},
  - (1.9) (q⁴;q⁴)∞·𝒪(q) = Σ_{n≥1} q^{2n²−n}/(−q;q²)_n + Σ_{n≥0} q^{n²+n}(−q;q²)_n,
  - (1.10) θ₄(q)·𝒪(q) + Σ (−1)ⁿq^{n(n+1)/2}/(−q;q)_n² = 2·v₁(−q),
  - (1.11) θ₄(q)·𝒪(q) − Σ (−1)ⁿq^{n(n+1)/2}/(−q;q)_n² = −4·P(q), P(q) = Σ_{n≥1} (−1)^{n−1}q^{2n²}/(−q;q²)_{2n}.
- Combinatorics: stacks with summits and gradual stacks; v₁ is the generating function of OE₊(n) − OE₋(n) (odd-even partitions by the parity of half the rank); P counts a class of partitions with sign; four theorems that are the coefficient forms of the identities.
- No asymptotics, and nothing on the dependence of OE(n) on the parity of n.

**A remark on (1.9).** In the copy I read, the statement (1.9) in the introduction has the denominators (1 + q²)…(1 + q^{2m}) on the left, that is v₁ in place of 𝒪. The last line of the proof, Theorem 3 of the paper, and the power series check all have (q²;q²)_m, as written above. With (−q²;q²)_m the identity fails at q³.

---

## 2. What it means here

- **(1.8) and (1.9) are bilateral statements (proved for (1.8) in v42 §8; the same computation for (1.9)).** The right side of (1.9) is the bilateral series Σ_{n∈ℤ} q^{2n²+3n+1}/(−q;q²)_{n+1}; its second half is U(1; q), the member z = 1 of our family at the type y = −q^{1/2}. So

    U(1; q) = (q⁴;q⁴)∞·𝒪(q) − Σ_{n≥1} q^{2n²−n}/(−q;q²)_n.

  At z = 1/q and z = q the same family gives the fifth-order functions φ₀, φ₁, with Rogers' products as Nahm-type sums (v42 §3). The point z = 1 lies half-way between them, and its Nahm-type sum is the non-modular 𝒪. The sign twist of v39 is z = −1 at the same type.
- **Nothing on z = −1.** The identities concern z = 1 (and the type y = −1 for (1.8)). They do not express u, v, μ₊ or σ of the sign twist. The question "what is σ" stays open; what the paper adds is the precise neighbourhood: the sign twist is the twist by −1 of a point for which Ramanujan had identities.
- **The link to v₁ (verified).** (1.10) + (1.11): θ₄(q)·𝒪(q) = v₁(−q) − 2P(q). Folsom–Males–Rolen–Storzer (arXiv:2305.16654) treat the coefficients of v₁, with the same dilogarithm constant as our q = −1 point. Measured growth, log|a(n)|/√n at n = 3000: 0.43 for v₁, 0.91 for P, 0.93 for θ₄·𝒪 (the limits should be √Cl₂/2 = 0.504 for the first and √Cl₂ = 1.0075 for the other two). So in the identity two terms of size e^{√(Cl₂n)} cancel to size e^{√(Cl₂n)/2}. How the parity term W of v44 relates to their theorem is not worked out.

---

## 3. The note

`docs/odd-even-partitions-note-v1.md` (since replaced; the current version is `docs/odd-even-partitions-note-v4.md`): the conjecture OE(n) = M(n) + (−1)ⁿW(n) + (smaller) with the exact coefficients of v45, its leading forms, where it comes from, what is proved (Proposition J of v43 only), the evidence, the relation to Andrews, Jang, Folsom–Males–Rolen–Storzer, Zagier and Garoufalidis–Zagier, three questions, and how to rerun everything.

New in the note (verified, 40 digits, n = 10³ … 10⁷): the leading form of the parity term,

  W(n) ~ (Cl₂/(6π²))^{1/4}·n^{−3/4}·e^{√(Cl₂·n)}·cos(√(Cl₂·n) + 3π/8),

with (Cl₂/(6π²))^{1/4} = 0.36182; the difference from the full Bessel series, divided by the envelope, falls from 4·10⁻³ at n = 10³ to 4·10⁻⁵ at n = 10⁷.

---

## 4. Numerical checks (`psi_star/v46/run_log.txt`)

| check | result |
|---|---|
| (1.8), (1.9) with (q²;q²)_m, (1.10), (1.11), and θ₄·𝒪 = v₁(−q) − 2P | exact to q³⁰⁰⁰ |
| (1.9) with (−q²;q²)_m on the left | false |
| log\|a(n)\|/√n at n = 750, 1500, 3000: OE | 1.169, 1.225, 1.268 (limit π/√5 = 1.405) |
| the same: v₁; P; θ₄·𝒪 | 0.356, 0.383, 0.433; 0.851, 0.871, 0.913; 0.877, 0.889, 0.926 |

---

## 5. Open

1. The relation between W(n) and the theorem of Folsom–Males–Rolen–Storzer through θ₄·𝒪 = v₁(−q) − 2P.
2. Identities of Ramanujan's type at z = −1: the bilateral series of the sign twist (in the nome q = −r: Σ_{m≥0} q^{2m²−m}/(q;q²)_m plus u − 1) as a combination of G(1; q) and G(−1; q) with theta coefficients. This would be the analogue of (1.9) and the most direct statement about u.
3. Unchanged: v45 §5.

---

**Later remark (v47).** Item 1 of §5 is settled in `docs/addendum-v47.md` after reading the paper of Folsom–Males–Rolen–Storzer in full: W does not follow from their theorem; the identity θ₄·𝒪 = v₁(−q) − 2P separates their layer (roots of order divisible by 4) from ours (q = −1), and c(n) = C(n) + (−1)ⁿV₁(n) to the accuracy of the next layer. The note is now `docs/odd-even-partitions-note-v2.md`.

---

## 6. Scripts (`psi_star/v46/`)

- `a1_andrews.py [order]`: the four identities and the growth rates, exact integers, no external modules (under a second at order 3000).
- `run_log.txt`: its output. `README.md`.
