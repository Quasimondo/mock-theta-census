# Mock theta search: addendum v134 (k = 3: the third column proved from the definitions; Rogers' three identities of modulus 14 by one Bailey pair, with the method of v133; joint work with another model)

Session of 5 Dec 2026 (Claude Fable 5.2 with Mario Klingemann, who carried the messages to and from another model, ChatGPT). After `addendum-v133.md` the three product formulas for ζ₁, ζ₂, ζ₃ were the last part of Observation M26 (b) of `addendum-v125.md` that rested on a source (Rogers' identities of modulus 14, from memory). Who did what: ChatGPT proposed the Bailey pair for ζ₂ and found the closed forms of T′_n and η″ and the theta sum for G₂; the plan (the same pair gives all three series; the condition (E_n); the closed form of η′; the reductions of ζ₃ and ζ₁ to the sums G_c) is from this session. Everything was recomputed by hand here and checked with exact arithmetic (`psi_star/v134/`).

**Independent check** (Claude Opus, 5 Dec 2026, `psi_star/v135/check_v131_135.py`, own code): Theorem 129 (i) exactly for n ≤ 40; (ii), the theta series for (Q)∞G₀, (Q)∞G₁, (Q)∞G₂, and (iii), the three products of modulus 14, to Q¹⁹⁵; the relations ζ₂ = G₀, ζ₃ = G₀ − G₁, ζ₁ = (1 + Q⁻¹)G₁ − Q⁻¹G₂ of §0 item 3. All agree.

**Later remark** (Claude Fable 5.2, 5 Dec 2026): part (c) of Observation M26 (§3 Remark 1, §5 item 1) is proved in `addendum-v135.md` (Theorem 130).

**Reading by another model** (5 Dec 2026, passed on by Mario Klingemann): ChatGPT read the proofs of `addendum-v131.md` to `addendum-v135.md` as one chain and reported no gap and no correction. For this addendum it names: the two applications of Lemma P107 (the telescoping of T_n, the forms of η′ and η″, the factor Q^{1−2j}, which leaves no negative power after multiplication by η_{2j}); the identity (E_n) on even and odd indices; the sums G₀, G₁, G₂ and the three series; the triple products. It adds that the attribution of the identities to Rogers and to Slater's list is not established by the proof; the identities are. It read the text in the consolidated document and did not rerun the script. ChatGPT took part in the work of v131, v132, v134 and v135 (see the session lines), so this is a second reading by a participant, not an independent check; the line above about the second instance stands.

Labels: **proved** (a complete argument is written here; nobody else has checked it), **proved, given X**, **verified** (exact identities to the stated order).

Notation of `docs/blr-components-theorems-v1.md` §0.2 G and of `addendum-v131.md` to `addendum-v133.md`: |Q| < 1; ζ₁, ζ₂, ζ₃; C(x) = Σ_n Q^{n²}(−Q; Q)_n xⁿ/(Q)_{2n+1}; B_n(γ) = Σ_{j=0}^{n} γ_j·[2n; n−j]_Q; L the map of Lemma P107, B_n(Lγ) = Qⁿ·B_n(γ). New, all in integer powers of Q:

  β_n = (−Q; Q)_n/(Q)_{2n} = 1/((Q)_n(Q; Q²)_n),  G_c = Σ_{n≥0} Q^{n²+cn}β_n,  Θ_a = Σ_{j∈ℤ} (−1)ʲQ^{7j²+aj} (Θ_{−a} = Θ_a);
  η₀ = 1,  η_{2j} = (−1)ʲQ^{j(3j−1)}(1 + Q^{2j}) (j ≥ 1),  η_{2j+1} = 0.

(The letter α stays with the sequence of v132, v133.)

---

## 0. Summary

1. **Theorem 129 (proved; §1, §2).** (i) B_n(η) = (−Q; Q)_n for all n: (η_n, β_n) is a Bailey pair relative to 1. (ii) (Q)∞G₀ = Θ₁, (Q)∞G₁ = Θ₁ − QΘ₅, (Q)∞G₂ = (1 + Q)(Θ₁ − QΘ₅) − QΘ₃. (iii) (Q)∞ζ₁ = (Q⁴, Q¹⁰, Q¹⁴; Q¹⁴)∞, (Q)∞ζ₂ = (Q⁶, Q⁸, Q¹⁴; Q¹⁴)∞, (Q)∞ζ₃ = Q·(Q², Q¹², Q¹⁴; Q¹⁴)∞.
2. **Part (b) of Observation M26 is proved from the definitions.** The first two columns are Theorems 127 and 128, the third is Theorem 129. The classical inputs are the Durfee rectangle identity and Jacobi's triple product. So all nine entries of the matrix 𝐙 of k = 3 are theta quotients, and its determinant is −1 (Theorem 126); the identity between theta series of v131 §3 Remark 3 holds without proviso.
3. **One pair for three identities.** ζ₂ = G₀, ζ₃ = G₀ − G₁ and ζ₁ = (1 + Q⁻¹)G₁ − Q⁻¹G₂, the last by the difference equation of C from v131. The sums G₁, G₂ come from η by Lemma P107, as in v132.
4. **The pair itself** is proved as in v133: the recurrence (−Q; Q)_n = (1 + Qⁿ)(−Q; Q)_{n−1} becomes (Qⁿ + Q⁻ⁿ − 1)·η_n = (1 + Q⁻¹)·η′_n − Q⁻¹·η″_n, which is immediate from the closed forms.

---

## 1. The statement

**Theorem 129 (proved; with another model).** Let η′ = Lη and η″ = L²η. Then:

- (i) *Closed forms.* η′₀ = η″₀ = 1 and for j ≥ 0 (j ≥ 1 in the even cases)

    η′_{2j} = η_{2j},  η′_{2j+1} = (−1)ʲ(Q^{3j²+5j+2} − Q^{3j²+j}),
    η″_{2j} = (1 + 2Q − Q^{2j+1} − Q^{1−2j})·η_{2j},  η″_{2j+1} = (1 + Q)·η′_{2j+1}.

- (ii) *Three pairs.* B_n(η) = (−Q; Q)_n, B_n(η′) = Qⁿ(−Q; Q)_n, B_n(η″) = Q^{2n}(−Q; Q)_n for all n ≥ 0.
- (iii) *Three sums.* (Q)∞G₀ = Θ₁, (Q)∞G₁ = Θ₁ − QΘ₅, (Q)∞G₂ = (1 + Q)(Θ₁ − QΘ₅) − QΘ₃.
- (iv) *The identities of Rogers of modulus 14.* (Q)∞ζ₂ = Θ₁ = (Q⁶, Q⁸, Q¹⁴; Q¹⁴)∞, (Q)∞ζ₃ = QΘ₅ = Q·(Q², Q¹², Q¹⁴; Q¹⁴)∞, (Q)∞ζ₁ = Θ₃ = (Q⁴, Q¹⁰, Q¹⁴; Q¹⁴)∞.

## 2. Proof

*Step 1: η′.* Q^{−k²}η_k is (−1)ʲ(Q^{−j(j+1)} + Q^{−j(j−1)}) for k = 2j ≥ 2 and 0 for odd k. The sum T_n = Σ_{k≤n} Q^{−k²}η_k telescopes: T_{2j} = T_{2j+1} = (−1)ʲQ^{−j(j+1)} (induction: adding the term k = 2j to (−1)^{j−1}Q^{−(j−1)j} leaves (−1)ʲQ^{−j(j+1)}). Then (Lη)_n = Q^{n²+n}T_n − Q^{n²−n}T_{n−1} is, for n = 2j, (−1)ʲ(Q^{3j²+j} + Q^{3j²−j}) = η_{2j}, and for n = 2j + 1, (−1)ʲQ^{−j(j+1)}(Q^{4j²+6j+2} − Q^{4j²+2j}).

*Step 2: η″ (the closed forms are ChatGPT's).* Let T′_n = Σ_{k≤n} Q^{−k²}η′_k. Claim, for j ≥ 0:

  T′_{2j} = (−1)ʲ(Q^{−j(j+1)} + Q^{1−j(j+1)} − Q^{1−j(j−1)}),  T′_{2j+1} = (−1)^{j+1}(Q^{−j²−3j−1} − Q^{−j(j+1)} − Q^{1−j(j+1)}).

T′₀ = 1. The term k = 2j + 1 is (−1)ʲ(Q^{−j²+j+1} − Q^{−j²−3j−1}); added to T′_{2j} it cancels −Q^{1−j(j−1)} and gives T′_{2j+1}. The term k = 2j is (−1)ʲ(Q^{−j²+j} + Q^{−j²−j}); added to T′_{2j−1} = (−1)ʲ(Q^{−j²−j+1} − Q^{−j²+j} − Q^{1−j²+j}) it gives T′_{2j}. Then

  η″_{2j+1} = Q^{4j²+6j+2}T′_{2j+1} − Q^{4j²+2j}T′_{2j} = (−1)ʲ(Q^{3j²+5j+2} + Q^{3j²+5j+3} − Q^{3j²+j} − Q^{3j²+j+1}) = (1 + Q)·η′_{2j+1},
  η″_{2j} = Q^{4j²+2j}T′_{2j} − Q^{4j²−2j}T′_{2j−1} = (−1)ʲ(−Q^{3j²−3j+1} + Q^{3j²−j} + Q^{3j²−j+1} + Q^{3j²+j} + Q^{3j²+j+1} − Q^{3j²+3j+1}),

and the last is (1 + 2Q − Q^{2j+1} − Q^{1−2j})·(−1)ʲ(Q^{3j²−j} + Q^{3j²+j}). This is (i).

*Step 3: the pair.* (−Q; Q)₀ = 1 = B₀(η), so it is enough to show (1 − Qⁿ)(1 − Q^{2n−1})·B_n(η) = (1 − Q^{2n})(1 − Q^{2n−1})·B_{n−1}(η) for n ≥ 1. The left factor is 1 − Qⁿ − Q⁻¹Q^{2n} + Q⁻¹Q^{3n}, so by Lemma P107 the left side is B_n(η − Lη − Q⁻¹L²η + Q⁻¹L³η). By relation (2) of v133 §2 the right side is B_n(η − L(κη) + L²η) with (κη)_j = (Qʲ + Q⁻ʲ)η_j. The difference of the two sequences is L applied to −κη + η + (1 + Q⁻¹)·η′ − Q⁻¹·η″. So it suffices that

  (Qⁿ + Q⁻ⁿ − 1)·η_n = (1 + Q⁻¹)·η′_n − Q⁻¹·η″_n  for all n ≥ 0.  (E_n)

For n = 0 it reads 1 = 1. For n = 2j ≥ 2, η′_n = η_n and the right side is [1 + Q⁻¹ − Q⁻¹(1 + 2Q − Q^{2j+1} − Q^{1−2j})]·η_n = (Q^{2j} + Q^{−2j} − 1)·η_n. For odd n, η_n = 0 and the right side is (1 + Q⁻¹ − Q⁻¹(1 + Q))·η′_n = 0. Hence B_n(η) = (−Q; Q)_n, and Lemma P107 gives the other two statements of (ii).

*Step 4: the theta sums.* By the limiting transformation of v132 §3 Step 3, (Q)∞G_c = Σ_n Q^{n²}·(L^cη)_n, because (Q)_{2n}·Q^{cn}β_n = Q^{cn}(−Q; Q)_n.

- c = 0. Q^{4j²}η_{2j} = (−1)ʲ(Q^{7j²−j} + Q^{7j²+j}), so the sum is Σ_{j∈ℤ} (−1)ʲQ^{7j²+j} = Θ₁.
- c = 1. The even terms are those of c = 0: Θ₁. The odd terms are Q^{(2j+1)²}η′_{2j+1} = (−1)ʲ(Q^{7j²+9j+3} − Q^{7j²+5j+1}), j ≥ 0. With i = −j − 1, 7i² + 5i + 1 = 7j² + 9j + 3 and (−1)ⁱ = −(−1)ʲ, so Σ_{j≥0} (−1)ʲQ^{7j²+9j+3} = −Σ_{i≤−1} (−1)ⁱQ^{7i²+5i+1}, and the odd terms sum to −Σ_{j∈ℤ} (−1)ʲQ^{7j²+5j+1} = −QΘ₅.
- c = 2 (ChatGPT). The odd terms are (1 + Q) times those of c = 1: −(1 + Q)·QΘ₅. The even terms are 1 + Σ_{j≥1} Q^{4j²}η″_{2j} = 1 + Σ_{j≥1} (−1)ʲ[(1 + Q)(Q^{7j²−j} + Q^{7j²+j}) − Q·(Q^{7j²−3j} + Q^{7j²+3j})] = 1 + (1 + Q)(Θ₁ − 1) − Q(Θ₃ − 1) = (1 + Q)Θ₁ − QΘ₃.

This is (iii).

*Step 5: the three series.* (Q)_{2n} = (Q; Q²)_n·(Q)_n·(−Q; Q)_n, so (−Q; Q)_n/(Q)_{2n} = β_n and ζ₂ = G₀. In ζ₃ = Q·Σ_{m≥0} Q^{m²+2m}(−Q; Q)_m/(Q)_{2m+1} = Σ_{m≥0} Q^{(m+1)²}/((Q)_m(Q; Q²)_{m+1}) put n = m + 1 and use 1/(Q)_{n−1} = (1 − Qⁿ)/(Q)_n: ζ₃ = Σ_{n≥0} Q^{n²}(1 − Qⁿ)β_n = G₀ − G₁. For ζ₁ = C(Q): by v131 §2 Step 2, C(x) − Q·C(Q²x) = Σ_n Q^{n²}β_n xⁿ, so C(Q^c) − Q·C(Q^{c+2}) = G_c; equation (e3) of Theorem 126 at x = Q^c is [C(Q^c) − Q·C(Q^{c+2})] − [C(Q^{c+1}) − Q·C(Q^{c+3})] = Q^{c+1}·C(Q^{c+2}), that is, G_c − G_{c+1} = Q^{c+1}·C(Q^{c+2}). With c = 1: C(Q³) = Q⁻²(G₁ − G₂), and ζ₁ = C(Q) = G₁ + Q·C(Q³) = (1 + Q⁻¹)·G₁ − Q⁻¹·G₂. With (iii):

  (Q)∞ζ₂ = Θ₁,  (Q)∞ζ₃ = Θ₁ − (Θ₁ − QΘ₅) = QΘ₅,  (Q)∞ζ₁ = (1 + Q⁻¹)(Θ₁ − QΘ₅) − Q⁻¹[(1 + Q)(Θ₁ − QΘ₅) − QΘ₃] = Θ₃.

*Step 6: products.* Jacobi's triple product Σ_n (−1)ⁿq^{n(n−1)/2}zⁿ = (q; q)∞(z; q)∞(q/z; q)∞ with q = Q¹⁴ and z = Q⁸, Q¹⁰, Q¹² gives Θ₁, Θ₃, Θ₅ as the products with (Q⁶, Q⁸), (Q⁴, Q¹⁰), (Q², Q¹²). This is (iv). ∎

## 3. Remarks

1. **Observation M26 after v131 to v134.** (a) det 𝐙 = −1: Theorem 126. (b) the nine theta formulas: Theorems 127, 128 (first two columns), Theorem 129 (third column). (c) the pairings with a_κ, b_κ as numerators of characters of M(5,9): verified to Q¹⁰⁰, no proof. (d) the ranks for k = 4, 5: numerical.
2. **Sources.** The three identities are Rogers' (numbers 59 to 61 of Slater's list as I remember it; ChatGPT found them listed as the standard identities of modulus 14). ChatGPT also reports that the pair appears in the online tables as C(1), and that the formula displayed there fails at n = 2 as rendered; I have not read the table. Nothing here depends on it.
3. **The method, three times.** v133 (the pair for (−r; Q)_n), this addendum (the pair for (−Q; Q)_n), and Lemma P83 with Theorem 126 on the side of the determinants all use only the recurrences of the summands. The same steps apply to any Bailey pair relative to 1 whose β_n(Q)_{2n} is a product with a first-order recurrence in n.
4. **One pair, not three.** The series with (Q)_{2n+1} in the denominator (ζ₁, ζ₃) did not need pairs of their own: C(Q^c) − Q·C(Q^{c+2}) = G_c and the difference equation of C express them by G₀, G₁, G₂.

## 4. Numerics

`psi_star/v134/rogers14.py`, log `run_log.txt` (two seconds), exact.

| check | range | result |
|---|---|---|
| T_n, η′, T′_n, η″ from the definition of L against the closed forms | n ≤ 40 | true |
| (E_n) | n = 0 … 2000 | true |
| B_n(η), B_n(η′), B_n(η″) = Q^{cn}(−Q; Q)_n, c = 0, 1, 2 | n ≤ 30 | true |
| the three theta sums of (iii) | to Q⁵⁹⁹ | true |
| (Q)∞ζ_ℓ from the series of v125 against Θ₃, Θ₁, QΘ₅; ζ₃ = G₀ − G₁; Q·ζ₁ = (1 + Q)G₁ − G₂; the triple products | to Q¹¹⁹ | true |

## 5. Open

1. Observation M26 (c): the pairings as characters of M(5,9). The sums 𝔘, 𝔘°, 𝔙, 𝔙° with the weights a_κ, b_κ have summands with the same kind of recurrence; whether the method of v132 to v134 applies was not examined.
2. The single products of period 28 for Z_ℓ (v132 §4 Remark 3).
3. The conjecture (★₃) for k = 3 and the kernels for k ≥ 4.
4. Sources for Lemma P107 and for the method of Remark 3.

## Scripts

`psi_star/v134/rogers14.py` (the five groups of checks of §4), `run_log.txt`, `README.md`.
