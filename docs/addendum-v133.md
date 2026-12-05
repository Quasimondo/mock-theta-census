# Mock theta search: addendum v133 (the Bailey pair I(3) proved for all n by Lemma P107 and a six-term identity; Theorem 127 of v132 holds without a source)

Session of 5 Dec 2026 (Claude Fable 5.2 with Mario Klingemann, who carried the messages to and from another model, ChatGPT). `addendum-v132.md` proved the theta formulas for Z₁, Z₂, Z₃ of k = 3 from one statement taken from the literature, the Bailey pair I(3) of Slater's list. ChatGPT set out to prove that pair, located it in the online tables as a specialisation of Bailey's ₆ψ₆ summation, and reported that the finite algebra from there was not closed. The proof below is from this session: it uses only Lemma P107 of v132 and the two sequences α′, α″ that v132 computed. ChatGPT then checked it step by step and agreed.

**Independent check** (Claude Opus, 5 Dec 2026, `psi_star/v135/check_v131_135.py`, own code): Theorem 128, Σ_j α_j·[2n; n−j]_Q = (−r; Q)_n, as exact polynomials for n ≤ 40. Agrees; with one sign of α_n changed it fails.

**Later remark** (Claude Fable 5.2, 5 Dec 2026): §3 Remark 5 and §5 item 1 are done in `addendum-v134.md` (Theorem 129).

**Reading by another model** (5 Dec 2026, passed on by Mario Klingemann): ChatGPT read the proofs of `addendum-v131.md` to `addendum-v135.md` as one chain and reported no gap and no correction. For this addendum it names: the recurrence of (−r; Q)_n, the two expressions for the shifted sum, the six-term identity (E_n) and its case n = 0; and that the proof does not use the conclusion of Theorem 127. It read the text in the consolidated document and did not rerun the script. ChatGPT took part in the work of v131, v132, v134 and v135 (see the session lines), so this is a second reading by a participant, not an independent check; the line above about the second instance stands.

Labels: **proved** (a complete argument is written here; nobody else has checked it), **proved, given X**, **verified** (exact identities of polynomials to the stated order).

Notation of `docs/blr-components-theorems-v1.md` §0.2 G and of `addendum-v132.md`: r = Q^{1/2}; s_m = (−1)^{⌊m/2⌋}, so s_{m+2} = −s_m; B_n(γ) = Σ_{j=0}^{n} γ_j·[2n; n−j]_Q; for a sequence γ, Lγ is the sequence γ′ of Lemma P107, (Lγ)₀ = γ₀, (Lγ)_n = Q^{n²+n}T_n − Q^{n²−n}T_{n−1} with T_n = Σ_{k≤n} Q^{−k²}γ_k, so that B_n(Lγ) = Qⁿ·B_n(γ). L is linear over ℤ[r, r⁻¹]. The sequences α, α′, α″ and u_m are those of Theorem 127.

---

## 0. Summary

1. **Theorem 128 (proved; §1, §2).** Let α₀ = 1 and α_n = s_n r^{n(3n−1)/2} − s_{n−1} r^{n(3n+1)/2} for n ≥ 1. Then Σ_{j=0}^{n} α_j·[2n; n−j]_Q = (−r; Q)_n for all n ≥ 0: (α_n, 1/((r; Q)_n(Q²; Q²)_n)) is a Bailey pair relative to 1 with base Q. This is the pair I(3).
2. **Theorem 127 of v132 holds without the proviso.** Its only input from outside was this pair. So the three formulas of Observation M26 (b) of v125 for Z_ℓ are proved from the definitions, with the Durfee rectangle identity and the triple product as the only classical inputs.
3. **The proof** turns the recurrence (−r; Q)_n = (1 + rQ^{n−1})·(−r; Q)_{n−1} into an identity between sequences, by Lemma P107 on one side and a relation between [2n−2; n−1−j] and [2n; n−j] on the other. The identity is (Qⁿ + Q⁻ⁿ − r⁻¹)·α_n = 2α′_n − r⁻¹α″_n, six monomials on each side.
4. **Not used:** the ₆ψ₆ summation, or any table.

---

## 1. The statement

**Theorem 128 (proved).** Let α₀ = 1 and α_n = s_n r^{n(3n−1)/2} − s_{n−1} r^{n(3n+1)/2} for n ≥ 1. Then B_n(α) = (−r; Q)_n for every n ≥ 0.

For n = 2j this α_n is (−1)ʲ(r^{6j²−j} + r^{6j²+j}), and for n = 2j + 1 it is (−1)ʲ(r^{6j²+5j+1} − r^{6j²+7j+2}): the sequence of Theorem 127 (s_{2j} = (−1)ʲ = −s_{2j−1}, s_{2j+1} = s_{2j} = (−1)ʲ).

## 2. Proof

*Step 1: what to show.* (−r; Q)₀ = 1 = B₀(α), and (−r; Q)_n = (1 + rQ^{n−1})·(−r; Q)_{n−1}. Since (1 − rQ^{n−1})(1 + rQ^{n−1}) = 1 − Q^{2n−1}, it is enough to show for n ≥ 1

  (1 − rQ^{n−1})(1 − Q^{2n})·B_n(α) = (1 − Q^{2n−1})(1 − Q^{2n})·B_{n−1}(α);  (1)

the factor (1 − rQ^{n−1})(1 − Q^{2n}) is not zero, and induction on n gives the theorem.

*Step 2: the left side.* rQ^{n−1} = r⁻¹Qⁿ, so the factor is 1 − r⁻¹Qⁿ − Q^{2n} + r⁻¹Q^{3n}. By Lemma P107, applied once, twice and three times, the left side of (1) is B_n(X) with

  X = α − r⁻¹·Lα − L²α + r⁻¹·L³α.

*Step 3: the right side.* For 0 ≤ j ≤ n − 1, [2n; n−j] = [2n−2; n−1−j]·(1 − Q^{2n−1})(1 − Q^{2n})/((1 − Q^{n−j})(1 − Q^{n+j})). So for any sequence γ

  (1 − Q^{2n−1})(1 − Q^{2n})·B_{n−1}(γ) = Σ_{j=0}^{n} γ_j·(1 − Q^{n−j})(1 − Q^{n+j})·[2n; n−j]  (2)

(the term j = n vanishes), and (1 − Q^{n−j})(1 − Q^{n+j}) = 1 − Qⁿ(Qʲ + Q⁻ʲ) + Q^{2n}. With (κγ)_j = (Qʲ + Q⁻ʲ)·γ_j and Lemma P107, the right side of (1) is B_n(Y) with

  Y = α − L(κα) + L²α.

*Step 4: the sequences.* Y − X = L(−κα + 2·Lα + r⁻¹α − r⁻¹·L²α) because L is linear. By v132 §3 Steps 1 and 2, Lα = α′ and L²α = α″; those steps compute the sums T_n and T′_n for the explicit sequences and do not use the statement proved here. So X = Y, and with it (1), follows from

  (Qⁿ + Q⁻ⁿ − r⁻¹)·α_n = 2α′_n − r⁻¹·α″_n  for all n ≥ 0.  (E_n)

*Step 5: (E_n).* For n = 0 both sides are 2 − r⁻¹. Let n ≥ 1. The left side is (r^{2n} + r^{−2n} − r⁻¹)(s_n r^{(3n²−n)/2} − s_{n−1}r^{(3n²+n)/2}), that is,

  s_n·[r^{(3n²+3n)/2} + r^{(3n²−5n)/2} − r^{(3n²−n−2)/2}] − s_{n−1}·[r^{(3n²+5n)/2} + r^{(3n²−3n)/2} − r^{(3n²+n−2)/2}].  (3)

On the right, α′_n = s_n r^{(3n²+3n)/2} − s_{n−1}r^{(3n²−3n)/2} and α″_n = u_{n−2} − u_{n−1} with

  u_{n−1} = s_{n−1}(r^{(3n²+n)/2} − r^{(3n²+5n+2)/2}) − s_n r^{(3n²+3n+2)/2},  u_{n−2} = −s_n(r^{(3n²−5n+2)/2} − r^{(3n²−n)/2}) − s_{n−1}r^{(3n²−3n+2)/2}

(the exponents a, b, c of Theorem 127 at m = n − 1 and m = n − 2, and s_{n−2} = −s_n; for n = 1 the second line is u₋₁ = −1). Hence

  r⁻¹α″_n = s_n·[−r^{(3n²−5n)/2} + r^{(3n²−n−2)/2} + r^{(3n²+3n)/2}] + s_{n−1}·[−r^{(3n²−3n)/2} − r^{(3n²+n−2)/2} + r^{(3n²+5n)/2}],

and 2α′_n − r⁻¹α″_n is (3), term by term. ∎

## 3. Remarks

1. **No circle.** The proof of Theorem 127 used the pair I(3) in one place only: the statement B_n(α) = (−r; Q)_n, from which Lemma P107 gave B_n(α′) and B_n(α″). The formulas Lα = α′ and L²α = α″ themselves are identities between explicit sequences. The present proof uses these and the lemma, which holds for every sequence.
2. **What the argument is.** β_n = (−r; Q)_n/(Q)_{2n} satisfies a recurrence of order one in n with coefficients that are polynomials in Qⁿ. Lemma P107 turns multiplication by Qⁿ into the map L on the α side, and (2) turns the shift n → n − 1 into α → α − L(κα) + L²α. So a Bailey pair relative to 1 whose β has such a recurrence can be proved by checking one identity for its α. I expect this to be known; I have not looked for it.
3. **The other pairs.** The pair for Qⁿβ_n (I(4) of the list) and the six-term pair for Q^{2n}β_n of Theorem 127 (i) now hold for all n without any source.
4. **Sources.** ChatGPT reports that the online tables of Bailey pairs give I(3) with exactly this α and β and derive it from Bailey's ₆ψ₆ summation (a = Q, d = Q^{3/2}, e → ∞). I have not read them. They are no longer an input.
5. **The third column** of the matrix of k = 3 still rests on Rogers' identities of modulus 14 (classical, from memory; v131 §3 Remark 2). The same method should prove them here (the sums are Σ Q^{n²+cn}/((Q; Q²)_{n+ε}(Q)_n)); this was not done.

## 4. Numerics

`psi_star/v133/i3.py`, log `run_log.txt` (one second), exact.

| check | range | result |
|---|---|---|
| (E_n), as sparse Laurent polynomials in r | n = 1 … 2000 | true |
| relation (2) on a random sequence | n = 1 … 10 | true |
| B_n(α) = (−r; Q)_n with α in the form of Theorem 128 | n = 0 … 30 | true |

## 5. Open

1. Rogers' identities of modulus 14 for ζ₁, ζ₂, ζ₃ proved here (Remark 5), or their source read.
2. Sources for Lemma P107 and for Remark 2.
3. Observation M26 (c) of v125, the single products of v132 §4 Remark 3, and the conjecture (★₃).

## Scripts

`psi_star/v133/i3.py` (the three checks of §4), `run_log.txt`, `README.md`.
