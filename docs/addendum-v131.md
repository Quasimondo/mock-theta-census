# Mock theta search: addendum v131 (k = 3: the determinant of the matrix of v125 is −1, by a Casoratian of three q-difference equations of order three; a proof by another model, read and checked here)

Session of 5 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Mario Klingemann passed on work of another model (ChatGPT) on part (a) of Observation M26 of `addendum-v125.md`, the statement det 𝐙 = −1 for the 3 × 3 matrix of the collapse for k = 3. ChatGPT first rewrote the statement, with part (b) of the observation, as a determinant of theta series (§3 Remark 3); that route did not close. After a hint to the Casoratian of Lemma P83 of v104, which is the same statement for k = 2, it found the proof below, which uses the defining series only. I read it line by line, replaced its expansion of two determinants by one row operation, and checked every step with exact series (`psi_star/v131/`). The idea and the three equations are ChatGPT's.

**Independent check** (Claude Opus, 5 Dec 2026, `psi_star/v135/check_v131_135.py`, own code, exact integer series in r = Q^{1/2} to r⁴⁰⁰): det 𝐙 = −1 to Q¹⁹⁵, computed from the definitions of Z_ℓ, ζ_ℓ in v125 and not through E, O, C; (e1), (e2), (e3) coefficientwise in x for x⁰ … x⁹; D(x) = −1 at x = Q^m for m = −2 … 3. All agree.

**Later remark** (Claude Fable 5.2, 5 Dec 2026): the theta formulas for Z₁, Z₂, Z₃ that §0 item 4, §3 Remarks 2, 3 and §5 item 1 call verified only are proved in `addendum-v132.md` (Theorem 127, from one Bailey pair of Slater's list). So the theta identity of §3 Remark 3 now holds up to that pair and the identities of Rogers.

**Later remark 2** (Claude Fable 5.2, 5 Dec 2026): the identities of Rogers for the third column (§0 item 4, §3 Remark 2) are proved in `addendum-v134.md` (Theorem 129), and the pair I(3) in `addendum-v133.md`. So the theta identity of §3 Remark 3 holds without proviso.

**Reading by another model** (5 Dec 2026, passed on by Mario Klingemann): ChatGPT read the proofs of `addendum-v131.md` to `addendum-v135.md` as one chain and reported no gap and no correction. For this addendum it names: the coefficient recurrences and the equations (e1) to (e3) with their signs and shifts; the matrix after the row operation; D(Qx) = D(x) by the column exchange and the cyclic permutation of rows; D(0) = (Q − 1)·C(0) = −1; the argument for formal series. It read the text in the consolidated document and did not rerun the script. ChatGPT took part in the work of v131, v132, v134 and v135 (see the session lines), so this is a second reading by a participant, not an independent check; the line above about the second instance stands.

Labels: **proved** (a complete argument is written here; nobody else has checked it), **verified** (exact power series to the stated order), **classical, from memory**.

Notation of `docs/blr-components-theorems-v1.md` §0.2 G (v125): |Q| < 1, r = Q^{1/2}; Z₁, Z₂, Z₃ and ζ₁, ζ₂, ζ₃; Z_ℓ = Z_{ℓ,e} + r·Z_{ℓ,o} with Z_{ℓ,e}, Z_{ℓ,o} power series in Q; 𝐙 = (Z_{ℓ,e}, Z_{ℓ,o}, ζ_ℓ)_{ℓ=1,2,3}. New:

  A_±(x) = Σ_{n≥0} Q^{n²}(∓r; Q)_n·xⁿ/(Q)_{2n},  E(x) = ½[A₊(x) + A₋(x)],  O(x) = [A₊(x) − A₋(x)]/(2r),
  C(x) = Σ_{n≥0} Q^{n²}(−Q; Q)_n·xⁿ/(Q)_{2n+1},  f_j = f(Qʲx) for f = E, O, C and j ∈ ℤ.

The coefficients of xⁿ in E, O, C are power series in Q divisible by Q^{n²−n}, so the three functions are entire in x, and so are the f_j.

---

## 0. Summary

1. **Theorem 126 (proved; after a proof by another model; §1, §2).** For all x,

     D(x) := det [ E₀, O₀, C₁ ; Q·O₋₁, E₋₁, C₀ ; Q·O₁, E₁, Q·C₂ ] = −1,

   and det 𝐙 = D(1) = −1.
2. **Part (a) of Observation M26 of v125 is proved.** No theta identity is used: the proof does not need part (b) of the observation, and none of the product formulas. Parts (b), (c), (d) stay as they were, verified.
3. **The mechanism.** E, O, C satisfy three linear q-difference equations of order three in x → Qx, two of them coupled. They make D(Qx) = D(x), and D(0) = −1. This is the argument of Lemma P83 of v104 (k = 2: a 2 × 2 determinant from one equation of order two) one size up.
4. **The third column is classical (from memory; §3 Remark 2).** The three series ζ_ℓ are the left sides of Rogers' three identities of modulus 14, so the three product formulas for (Q)∞ζ_ℓ in part (b) of Observation M26 are known identities. The six formulas for the even and odd parts of Z_ℓ are still verified only.
5. **Not done.** Proofs of parts (b), (c) of Observation M26; the same construction for k ≥ 4 (§3 Remark 4).

---

## 1. The statement

**Theorem 126 (proved; after a proof by another model).** Let |Q| < 1.

- (i) For all x:

    (e1)  E(x) − O(Qx) − (1 + Qx)·E(Q²x) + O(Q³x) = 0,
    (e2)  Q·O(x) − E(Qx) − Q(1 + Qx)·O(Q²x) + E(Q³x) = 0,
    (e3)  C(x) − C(Qx) − Q(1 + x)·C(Q²x) + Q·C(Q³x) = 0.

- (ii) D(x) = −1 for all x ∈ ℂ.
- (iii) det 𝐙 = −1. Hence 𝐙⁻¹ = −adj 𝐙: the entries of the inverse are, up to sign, the 2 × 2 minors of 𝐙.

The statements hold as identities of formal power series in Q and x as well.

## 2. Proof

*Step 1: the equations.* Let a_n = Q^{n²}(−r; Q)_n/(Q)_{2n}, the coefficient of xⁿ in A₊. Then a_{n+1}/a_n = Q^{2n+1}(1 + rQⁿ)/((1 − Q^{2n+1})(1 − Q^{2n+2})), and 1 − Q^{2n+1} = (1 − rQⁿ)(1 + rQⁿ) because r² = Q. So

  (1 − rQ^{m−1})(1 − Q^{2m})·a_m = Q^{2m−1}·a_{m−1}  for m ≥ 0, with a₋₁ = 0

(for m = 0 the left side vanishes). Multiply by x^m and sum over m ≥ 0. Since Σ Q^{jm}a_m x^m = A₊(Qʲx) and r/Q = 1/r:

  A₊(x) − r⁻¹A₊(Qx) − A₊(Q²x) + r⁻¹A₊(Q³x) = Qx·A₊(Q²x).

A₋ satisfies the same with −r for r. Half the sum of the two equations is (e1); half their difference is r·O(x) − r⁻¹E(Qx) − (1 + Qx)·r·O(Q²x) + r⁻¹E(Q³x) = 0, and r times this is (e2). For C let c_n = Q^{n²}(−Q; Q)_n/(Q)_{2n+1}. Then c_{n+1}/c_n = Q^{2n+1}(1 + Q^{n+1})/((1 − Q^{2n+2})(1 − Q^{2n+3})) = Q^{2n+1}/((1 − Q^{n+1})(1 − Q^{2n+3})), so (1 − Q^m)(1 − Q^{2m+1})·c_m = Q^{2m−1}c_{m−1} for m ≥ 0 with c₋₁ = 0, and summing gives C(x) − C(Qx) − Q·C(Q²x) + Q·C(Q³x) = Qx·C(Q²x), which is (e3).

*Step 2: the matrix.* From the definitions of v125,

  Z₁ = A₊(1),  Z₂ = r·[A₊(1/Q) − A₊(Q)],  Z₃ = r·A₊(Q),

the second because 1/(Q)_{2t−1} = (1 − Q^{2t})/(Q)_{2t} (the term t = 0 drops out). With A₊ = E + r·O and r² = Q, the even and odd parts in r are

  Z₁: E(1), O(1);  Z₂: Q·[O(1/Q) − O(Q)], E(1/Q) − E(Q);  Z₃: Q·O(Q), E(Q).

For the third column, ζ₁ = C(Q) and ζ₃ = Q·C(Q²) by definition, and C(x) − Q·C(Q²x) = Σ Q^{n²}(−Q; Q)_n·xⁿ(1 − Q^{2n+1})/(Q)_{2n+1} = Σ Q^{n²}(−Q; Q)_n·xⁿ/(Q)_{2n}, so ζ₂ = C(1) − Q·C(Q²). Adding the third row of 𝐙 to the second gives the rows (E(1), O(1), C(Q)), (Q·O(1/Q), E(1/Q), C(1)), (Q·O(Q), E(Q), Q·C(Q²)). This is the matrix of D at x = 1. So det 𝐙 = D(1).

*Step 3: D(Qx) = D(x).* Multiply the second column of the matrix of D(x) by Q and take the factor Q out of its third row; the determinant is unchanged, and

  D(x) = det [ a ; b ; c ],  a = (E₀, Q·O₀, C₁),  b = (Q·O₋₁, Q·E₋₁, C₀),  c = (O₁, E₁, C₂).

D(Qx) is the determinant with the rows ρ₁ = (E₁, O₁, C₂), ρ₂ = (Q·O₀, E₀, C₁), ρ₃ = (Q·O₂, E₂, Q·C₃). Now (e1), (e2), (e3) at x/Q and (e3) at x give

  O₂ = −E₋₁ + O₀ + (1 + x)E₁,  E₂ = −Q·O₋₁ + E₀ + Q(1 + x)·O₁,  Q·C₃ = −C₀ + C₁ + Q(1 + x)·C₂,

that is, ρ₃ = Q(1 + x)·ρ₁ + ρ₂ − (Q·E₋₁, Q·O₋₁, C₀). The first two terms do not contribute to the determinant, so D(Qx) = −det [ ρ₁ ; ρ₂ ; (Q·E₋₁, Q·O₋₁, C₀) ]. Exchanging the first two columns changes the sign and turns the three rows into c, a, b. So D(Qx) = det [ c ; a ; b ] = det [ a ; b ; c ] = D(x), a cyclic permutation of three rows being even.

*Step 4: the value.* D is entire in x, so D(x) = D(Qⁿx) → D(0) as n → ∞. At x = 0: E = 1, O = 0, C = 1/(1 − Q), and D(0) = det [ 1, 0, C(0) ; 0, 1, C(0) ; 0, 1, Q·C(0) ] = (Q − 1)·C(0) = −1. This is (ii); (iii) is (ii) at x = 1 with Step 2, and adj 𝐙 = det 𝐙 · 𝐙⁻¹. For formal power series the same steps hold coefficient by coefficient: D(x) = D(Qx) says that the coefficient of xⁿ in D is Qⁿ times itself, so it vanishes for n ≥ 1. ∎

## 3. Remarks

1. **What changes in v125.** §2 there showed that det 𝐙 is a unit of ℤ[[Q]] from its constant term, which is what the equivalence (★₃) needs; the value −1 and the formula 𝐙⁻¹ = −adj 𝐙 were stated with Observation M26 (a). Both are now proved. (★₃) itself, the conjecture for k = 3 in single sums, is as open as before.
2. **The third column (classical, from memory).** With (Q)_{2n} = (Q; Q²)_n·(Q)_n·(−Q; Q)_n the three series are ζ₂ = Σ Q^{n²}/((Q; Q²)_n(Q)_n), ζ₁ = Σ Q^{n²+n}/((Q; Q²)_{n+1}(Q)_n), ζ₃ = Q·Σ Q^{n²+2n}/((Q; Q²)_{n+1}(Q)_n). These are the sums in Rogers' identities of modulus 14 (numbers 61, 60, 59 of Slater's list, as I remember the numbering), whose products are (Q⁶, Q⁸, Q¹⁴; Q¹⁴)∞/(Q)∞, (Q⁴, Q¹⁰, Q¹⁴; Q¹⁴)∞/(Q)∞, (Q², Q¹², Q¹⁴; Q¹⁴)∞/(Q)∞: the three formulas of Observation M26 (b) for (Q)∞ζ_ℓ. The rewriting of the series is exact; the attribution was not looked up. I do not know a source for the six formulas of the first two columns (products of period 28 in r).
3. **The determinant as a theta identity (proved, given Observation M26 (b)).** This was ChatGPT's first reduction. Let J_d = j(−r^d; r¹¹²) = Σ_k r^{56k² + (d−56)k}, and for c = −1, −5, 3 let E_c = J_{56+2c} − r^{3(21+c)/2}·J_{140+2c} and O_c = r^{(5+c)/2}·J_{84+2c} − r^{13+c}·J_{112+2c}, the even part and the odd part divided by r of Σ_n (−1)^{⌊n/2⌋}r^{n(7n+c)/2} (split n modulo 4). If the theta formulas of part (b) hold, Theorem 126 is the identity

     det [ E₋₁, O₋₁, j(Q¹⁰; Q¹⁴) ; Q·O₋₅, E₋₅, j(Q⁸; Q¹⁴) ; Q·O₃, E₃, Q·j(Q¹²; Q¹⁴) ] = −(Q)∞³

   between theta series of level 28 in r. It holds exactly to Q¹⁰⁰ by the checks of v125. Read the other way, the identity is now a consequence of part (b) and needs no proof of its own.
4. **Other k.** For k = 2 the matrix is 2 × 2 and comes from one function ω with an equation of order two (Lemma P83). For k = 3 it is 3 × 3 and comes from the pair (E, O), coupled by two equations of order three, and the single function C with one. So the three rows of 𝐙 are three consecutive shifts of one vector of solutions, which is what a Casoratian is. Whether the kernels of k = 4, 5 (v125 §3 (d): ranks ⌈k/2⌉ and ⌊k/2⌋ numerically) come from a system of order k in the same way was not examined; their closed forms are not known.
5. **D is constant in x, the entries are not.** The theorem holds at every x, and 𝐙 is the value at x = 1. The other values have no use here so far.

## 4. Numerics

`psi_star/v131/casoratian.py`, log `run_log.txt` (two seconds). Exact rational arithmetic: power series in r truncated at r⁸², polynomials in x to x¹⁰.

| check | result |
|---|---|
| (e1), (e2), (e3), the coefficients of x⁰ … x¹⁰ | zero to r⁴¹ |
| the rows of 𝐙 from the definitions of v125 against (E(1), O(1), C(Q)), (Q·O(1/Q), E(1/Q), C(1)) for the sum of rows 2 and 3, (Q·O(Q), E(Q), Q·C(Q²)) | equal to r⁷⁹ (the second to r⁶⁵) |
| D(x): the coefficient of x⁰ is −1, those of x¹ … x¹⁰ vanish | true to r⁴¹ |
| det 𝐙 from the definitions of v125 | −1 to r⁷⁹ |

## 5. Open

1. Parts (b), (c) of Observation M26: the six theta formulas for the even and odd parts of Z_ℓ, and the pairings with a_κ, b_κ as numerators of characters of M(5,9).
2. The conjecture for k = 3, (★₃) of v125, and the remainders 𝒞\*.
3. A source for Remark 2, and whether the six formulas of the first two columns are in the lists of identities of Rogers–Ramanujan type.
4. The kernels for k = 4, 5 in closed form, and a Casoratian for them.

## Scripts

`psi_star/v131/casoratian.py` (the four checks of §4), `run_log.txt`, `README.md`.
