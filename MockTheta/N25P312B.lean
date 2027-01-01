module

public import MockTheta.N25P312
public import MockTheta.N25T264A
public import MockTheta.N25EBase
public import QSeries.Arithmetic.SqrtFifteen
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic

/-!
# v235 Lemma P312 (b), (c): `R₀`, `R₁`, the ideals of `ℤ[√15]` and Wang's parity theorems

`docs/addendum-v235.md` §2. With `𝓕(D) = {15y² − x² = D, y > 0, 0 < x < 3y}` (`n25_dFD`) and the
counts `A₀, B₀, A₁, B₁` of `MockTheta/N25DDefs.lean`:

* `n25_iHypR15`: the ideal count of `ℤ[√15]`, `2·#𝓕(D) = Σ_{d∣D} (15/d)` for
  `D ≡ 11, 59 (mod 60)` (the classical part of the proof of (b): every ideal of such a norm
  is principal with a generator of negative norm, and `𝓕(D)` is half of a fundamental domain
  for the unit `4 + √15`); it is proved in `QSeries.Arithmetic.SqrtFifteen.card_fundDomain`
  (`n25_i_hypR15`);
* `n25_iR0 D = A₀(D) + B₀(D)`, `n25_iR1 D = A₁(D) + B₁(D)`; they are `#𝓕(D)` for
  `D ≡ 59`, resp. `11 (mod 60)` (`n25_i_R0_card`, `n25_i_R1_card`);
* `n25_lemmaP312_b`: Lemma P312 (b), `2R₀(60n − 1) = Σ_{d∣60n−1} (15/d)`,
  `2R₁(60n + 11) = Σ_{d∣60n+11} (15/d)`;
* `n25_i_psi0_F3`, `n25_i_psi1_F1`: `c(ψ₀; n) ≡ c(F₃(1, 1); n)`, `c(ψ₁; n) ≡ c(F₁(1, 1); n)
  (mod 2)`;
* `n25_i_jac_sum_mod4`: `Σ_{d∣D} (15/d) ≡ τ(D) (mod 4)` for `D ≡ 11, 59 (mod 60)`;
* `n25_i_form_mod`: if `p^{4a+1}m² ≡ 11, 59 (mod 60)` then `p ≡ 11, 59 (mod 60)`;
* `n25_i_core`: for `D ≡ 11, 59 (mod 60)` and `2R = Σ_{d∣D} (15/d)`: `H(D) ∈ ℤ`,
  `R ≡ H(D) (mod 2)`, and `R` is odd iff `D = p^{4a+1}m²`, `p ≡ 11, 59 (mod 60)` prime, `p ∤ m`;
* `n25_lemmaP312_c`: Lemma P312 (c); `n25_lemmaP312`: the whole lemma.

## Proof of (c)

As in the text: `(−q; q)_m ≡ (q; q)_m (mod 2)` term by term, so `c(ψ₀; n) ≡ −c(F₃(1, 1); n) =
A₀ − B₀ ≡ R₀` by (a). The divisors `d` and `D/d` of `D ≡ 11, 59 (mod 60)` have the same symbol
`(15/·) = ±1`, because `(15/D) = +1`, and `D` is not a square; so `R = ½Σ_{d∣D} (15/d) =
Σ_{d∣D, d² < D} (15/d) ≡ #{d ∣ D : d² < D} = τ(D)/2 (mod 2)`. The same holds for `H(D)`
(`Z4.z4_H3_mod`; this replaces the reference to Hurwitz's formula), and `τ(D) ≡ 2 (mod 4)` iff
`D = p^{4a+1}m²` (`n25_b_tau_form`).
-/

@[expose] public section

open Finset PowerSeries

namespace MockTheta.N25

open MockTheta.Z4

/-! ## The hypothesis and `R₀`, `R₁` -/

/-- The number of points of the fundamental domain of `15y² − x² = D`, `D ≡ 11, 59 (mod 60)`,
is half the number `Σ_{d∣D} (15/d)` of ideals of norm `D` of `ℤ[√15]`. -/
def n25_iHypR15 : Prop :=
  ∀ D : ℕ, D % 60 = 11 ∨ D % 60 = 59 →
    (2 * (((Finset.Icc (1 : ℤ) (3 * D)) ×ˢ (Finset.Icc (1 : ℤ) D)).filter
      fun p : ℤ × ℤ ↦ 15 * p.2 ^ 2 - p.1 ^ 2 = (D : ℤ) ∧ p.1 < 3 * p.2).card : ℤ) =
    ∑ d ∈ D.divisors, jacobiSym 15 d

/-- The ideal count of `ℤ[√15]` (`QSeries.Arithmetic.SqrtFifteen.card_fundDomain`). -/
theorem n25_i_hypR15 : n25_iHypR15 :=
  fun _ hD ↦ QSeries.Arithmetic.SqrtFifteen.card_fundDomain hD

/-- The statement `n25_iHypR15` in terms of `𝓕(D)`. -/
lemma n25_i_hyp_FD (h15 : n25_iHypR15) {D : ℕ} (hD : D % 60 = 11 ∨ D % 60 = 59) :
    2 * ((n25_dFD D).card : ℤ) = ∑ d ∈ D.divisors, jacobiSym 15 d :=
  h15 D hD

/-- `R₀(D) = A₀(D) + B₀(D)` (for `D ≡ 59 (mod 60)`). -/
def n25_iR0 (D : ℕ) : ℕ := n25_dA0 D + n25_dB0 D

/-- `R₁(D) = A₁(D) + B₁(D)` (for `D ≡ 11 (mod 60)`). -/
def n25_iR1 (D : ℕ) : ℕ := n25_dA1 D + n25_dB1 D

/-- For `D ≡ 59 (mod 60)` every point of `𝓕(D)` is counted by `A₀` or by `B₀`:
`R₀(D) = #𝓕(D)`. -/
lemma n25_i_R0_card {D : ℕ} (hD : D % 60 = 59) : n25_iR0 D = (n25_dFD D).card := by
  have e : (D : ℤ) = 60 * (((D : ℤ) + 1) / 60) + -1 := by omega
  rw [n25_iR0, n25_dA0, n25_dB0, ← card_union_of_disjoint, ← filter_or]
  · congr 1
    refine filter_true_of_mem fun p hp ↦ ?_
    obtain ⟨x, y⟩ := p
    rw [n25_d_mem_FD, e] at hp
    rcases n25_d_sign1 hp.1 with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  · exact disjoint_filter.2 fun p _ h1 h2 ↦ by omega

/-- For `D ≡ 11 (mod 60)` every point of `𝓕(D)` is counted by `A₁` or by `B₁`:
`R₁(D) = #𝓕(D)`. -/
lemma n25_i_R1_card {D : ℕ} (hD : D % 60 = 11) : n25_iR1 D = (n25_dFD D).card := by
  have e : (D : ℤ) = 60 * (((D : ℤ) - 11) / 60) + 11 := by omega
  rw [n25_iR1, n25_dA1, n25_dB1, ← card_union_of_disjoint, ← filter_or]
  · congr 1
    refine filter_true_of_mem fun p hp ↦ ?_
    obtain ⟨x, y⟩ := p
    rw [n25_d_mem_FD, e] at hp
    rcases n25_d_sign3 hp.1 with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  · exact disjoint_filter.2 fun p _ h1 h2 ↦ by omega

/-! ## Lemma P312 (b) -/

/-- **Lemma P312 (b)** (v235): for `n ≥ 1`,
`R₀(60n − 1) = A₀(60n − 1) + B₀(60n − 1) = ½ Σ_{d∣60n−1} (15/d)`, and for `n ≥ 0`,
`R₁(60n + 11) = A₁(60n + 11) + B₁(60n + 11) = ½ Σ_{d∣60n+11} (15/d)`.

Scope: `R₀ = A₀ + B₀`, `R₁ = A₁ + B₁` are the definitions `n25_iR0`, `n25_iR1` (the counts
`n25_dA0, …` on `𝓕(D) = {15y² − x² = D, y > 0, 0 < x < 3y}`, `n25_dFD`), and the identities are
written without the factor `½`, as `2R = Σ_{d∣D} (15/d)` in `ℤ`, with `60n − 1` as a natural
number. The Kronecker symbol `(15/d)` is the Jacobi symbol `jacobiSym 15 d` (the divisors `d` of
`D` are odd and positive). What is proved here is that `A + B` counts all of `𝓕(D)`
(`n25_i_R0_card`, `n25_i_R1_card`: no other residues of `x` modulo `30` occur).
The ideal count of `ℤ[√15]` (that `𝓕(D)` holds half of the `Σ_{d∣D} (15/d)` ideals of norm
`D ≡ 11, 59 (mod 60)`) is `QSeries.Arithmetic.SqrtFifteen.card_fundDomain`: every such ideal is
principal by a pigeonhole argument and a reduction modulo 5, in place of the genus theory of
the text. No hypothesis.
[formalises: v235 Lemma P312 (b)] -/
theorem n25_lemmaP312_b :
    (∀ n : ℕ, 1 ≤ n →
      2 * (n25_iR0 (60 * n - 1) : ℤ) = ∑ d ∈ (60 * n - 1).divisors, jacobiSym 15 d) ∧
    ∀ n : ℕ, 2 * (n25_iR1 (60 * n + 11) : ℤ) = ∑ d ∈ (60 * n + 11).divisors, jacobiSym 15 d := by
  refine ⟨fun n hn ↦ ?_, fun n ↦ ?_⟩
  · rw [n25_i_R0_card (by omega)]
    exact n25_i_hyp_FD n25_i_hypR15 (by omega)
  · rw [n25_i_R1_card (by omega)]
    exact n25_i_hyp_FD n25_i_hypR15 (by omega)

/-! ## `ψ₀ ≡ −F₃(1, 1)`, `ψ₁ ≡ F₁(1, 1)` modulo `2` -/

/-- `(−q; q)_n ≡ (q; q)_n (mod 2)`. -/
lemma n25_i_poch_mod2 (n : ℕ) : ∃ W : ℤ⟦X⟧, n25_dposPoch n = n25_dnegPoch n + (W + W) := by
  induction n with
  | zero => exact ⟨0, by simp [n25_dposPoch, n25_dnegPoch]⟩
  | succ n ih =>
    obtain ⟨W, hW⟩ := ih
    refine ⟨W * (1 + X ^ (n + 1)) + n25_dnegPoch n * X ^ (n + 1), ?_⟩
    rw [n25_dposPoch, n25_dnegPoch, prod_range_succ, prod_range_succ, ← n25_dposPoch,
      ← n25_dnegPoch, hW]
    ring

/-- The terms of `ψ₀`, `ψ₁` and of `F₃(1, 1)`, `F₁(1, 1)` agree modulo `2`. -/
lemma n25_i_term_mod2 (m k j n : ℕ) :
    coeff m ((X : ℤ⟦X⟧) ^ k * n25_dposPoch n) ≡
      coeff m ((-1) ^ j * (X : ℤ⟦X⟧) ^ k * n25_dnegPoch n) [ZMOD 2] := by
  obtain ⟨W, hW⟩ := n25_i_poch_mod2 n
  obtain ⟨V, hV⟩ : ∃ V : ℤ⟦X⟧, (X : ℤ⟦X⟧) ^ k * n25_dposPoch n =
      (-1) ^ j * (X : ℤ⟦X⟧) ^ k * n25_dnegPoch n + (V + V) := by
    rcases neg_one_pow_eq_or ℤ⟦X⟧ j with h | h
    · exact ⟨X ^ k * W, by rw [h, hW]; ring⟩
    · exact ⟨X ^ k * W + X ^ k * n25_dnegPoch n, by rw [h, hW]; ring⟩
  rw [hV, map_add, map_add, Int.modEq_iff_dvd]
  exact ⟨-coeff m V, by ring⟩

/-- `c(ψ₀; n) ≡ c(F₃(1, 1); n) (mod 2)` (and `F₃ ≡ −F₃`). -/
lemma n25_i_psi0_F3 (n : ℕ) : n25_dcψ0 n ≡ n25_dcF3 n [ZMOD 2] := by
  rw [n25_dcψ0, n25_dcF3, n25_dpsi0, n25_dF3, coeff_mk, coeff_mk, Int.modEq_iff_dvd,
    ← sum_sub_distrib]
  exact dvd_sum fun i _ ↦ Int.modEq_iff_dvd.1 (n25_i_term_mod2 n _ _ i)

/-- `c(ψ₁; n) ≡ c(F₁(1, 1); n) (mod 2)`. -/
lemma n25_i_psi1_F1 (n : ℕ) : n25_dcψ1 n ≡ n25_dcF1 n [ZMOD 2] := by
  rw [n25_dcψ1, n25_dcF1, n25_dpsi1, n25_dF1, coeff_mk, coeff_mk, Int.modEq_iff_dvd,
    ← sum_sub_distrib]
  exact dvd_sum fun i _ ↦ Int.modEq_iff_dvd.1 (n25_i_term_mod2 n _ _ i)

/-! ## The symbol `(15/d)` on the divisors of `D ≡ 11, 59 (mod 60)` -/

/-- `D ≡ 11, 59 (mod 60)` is prime to `60`. -/
lemma n25_i_coprime {D : ℕ} (hD : D % 60 = 11 ∨ D % 60 = 59) : Nat.Coprime D 60 := by
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
  rcases hD with h | h <;> rw [h] <;> rfl

/-- `(15/D) = +1` for `D ≡ 11, 59 (mod 60)`. -/
lemma n25_i_jac_one {D : ℕ} (hD : D % 60 = 11 ∨ D % 60 = 59) : jacobiSym 15 D = 1 := by
  rw [jacobiSym.mod_right 15 (Nat.odd_iff.2 (by omega)), show 4 * (15 : ℤ).natAbs = 60 from rfl]
  rcases hD with h | h <;> rw [h] <;> norm_num

/-- Complementary divisors `d·e = D ≡ 11, 59 (mod 60)` have the same symbol `(15/·) = ±1`. -/
lemma n25_i_jac_pair {D d e : ℕ} (hD : D % 60 = 11 ∨ D % 60 = 59) (hde : d * e = D) :
    (jacobiSym 15 d = 1 ∧ jacobiSym 15 e = 1) ∨ (jacobiSym 15 d = -1 ∧ jacobiSym 15 e = -1) := by
  have hd0 : d ≠ 0 := by rintro rfl; omega
  have he0 : e ≠ 0 := by rintro rfl; omega
  have h1 := n25_i_jac_one hD
  rw [← hde, jacobiSym.mul_right' 15 hd0 he0] at h1
  rcases jacobiSym.trichotomy 15 d with h | h | h <;>
    rcases jacobiSym.trichotomy 15 e with h' | h' | h' <;> rw [h, h'] at h1 <;> simp_all

/-- `Σ_{d∣D} (15/d) ≡ 2·#{d ∣ D : d² < D} (mod 4)` for `D ≡ 11, 59 (mod 60)`. -/
lemma n25_i_jac_sum_small {D : ℕ} (hD : D % 60 = 11 ∨ D % 60 = 59) :
    (4 : ℤ) ∣ ∑ d ∈ D.divisors, jacobiSym 15 d - 2 * (z4_small D).card := by
  have h := z4_pair_mod (z4_ne_sq (M := D) (by omega)) (fun d ↦ jacobiSym 15 d) 4 1 2
    fun d e hde ↦ by
      rcases n25_i_jac_pair hD hde with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> norm_num
  rwa [one_mul] at h

/-- `Σ_{d∣D} (15/d) ≡ τ(D) (mod 4)` for `D ≡ 11, 59 (mod 60)`. -/
lemma n25_i_jac_sum_mod4 {D : ℕ} (hD : D % 60 = 11 ∨ D % 60 = 59) :
    ∑ d ∈ D.divisors, jacobiSym 15 d ≡ D.divisors.card [ZMOD 4] := by
  have h := n25_i_jac_sum_small hD
  rw [z4_card_divisors (z4_ne_sq (M := D) (by omega))]
  push_cast
  exact (Int.modEq_iff_dvd.2 h).symm

/-! ## The prime of `D = p^{4a+1}m²` modulo `60` -/

/-- `r⁴ ≡ 1 (mod 60)` for `r` prime to `60`. -/
lemma n25_i_pow4 : ∀ r < 60, Nat.Coprime r 60 → r ^ 4 % 60 = 1 := by decide

/-- If `r·s² ≡ 11, 59 (mod 60)` then `r ≡ 11, 59 (mod 60)`. -/
lemma n25_i_res60 : ∀ r < 60, ∀ s < 60, (r * (s * s)) % 60 = 11 ∨ (r * (s * s)) % 60 = 59 →
    r = 11 ∨ r = 59 := by decide +kernel

/-- If `D = p^{4a+1}m² ≡ 11, 59 (mod 60)` then `p ≡ 11, 59 (mod 60)`. -/
lemma n25_i_form_mod {p a m D : ℕ} (hD : D % 60 = 11 ∨ D % 60 = 59)
    (h : D = p ^ (4 * a + 1) * m ^ 2) : p % 60 = 11 ∨ p % 60 = 59 := by
  have hp : Nat.Coprime (p % 60) 60 := by
    have h1 : Nat.Coprime p 60 :=
      Nat.Coprime.coprime_dvd_left (h ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _)
        (n25_i_coprime hD)
    rwa [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec] at h1
  have h4 : p ^ 4 ≡ 1 [MOD 60] := by
    have := n25_i_pow4 (p % 60) (Nat.mod_lt _ (by norm_num)) hp
    rw [← Nat.pow_mod] at this
    exact this
  have h5 : p ^ (4 * a + 1) ≡ p % 60 [MOD 60] := by
    rw [pow_succ, pow_mul]
    have := (h4.pow a).mul (Nat.mod_modEq p 60).symm
    rwa [one_pow, one_mul] at this
  have h6 : D ≡ p % 60 * (m % 60 * (m % 60)) [MOD 60] := by
    rw [h, sq]
    exact h5.mul ((Nat.mod_modEq m 60).symm.mul (Nat.mod_modEq m 60).symm)
  refine n25_i_res60 (p % 60) (Nat.mod_lt _ (by norm_num)) (m % 60) (Nat.mod_lt _ (by norm_num)) ?_
  rw [← h6]
  exact hD

/-! ## The parity of `R` and of `H(D)` -/

/-- For `D ≡ 11, 59 (mod 60)` and `2R = Σ_{d∣D} (15/d)`: `H(D)` is an integer, `R ≡ H(D)
(mod 2)`, and `R` is odd iff `D = p^{4a+1}m²` with `p ≡ 11, 59 (mod 60)` prime, `p ∤ m`. -/
lemma n25_i_core {D : ℕ} (hD : D % 60 = 11 ∨ D % 60 = 59) {R : ℤ}
    (hR : 2 * R = ∑ d ∈ D.divisors, jacobiSym 15 d) :
    (∃ h : ℤ, n25_H (D : ℤ) = h ∧ R ≡ h [ZMOD 2]) ∧
    (Odd R ↔ ∃ p a m : ℕ, p.Prime ∧ (p % 60 = 11 ∨ p % 60 = 59) ∧ ¬ p ∣ m ∧
      D = p ^ (4 * a + 1) * m ^ 2) := by
  have h4 : D % 4 = 3 := by omega
  have h5 : D % 5 = 1 ∨ D % 5 = 4 := by omega
  have hs := n25_i_jac_sum_small hD
  rw [← hR] at hs
  have hτ := z4_card_divisors (z4_ne_sq (M := D) h4)
  have hred := n25_e_card_red_mod h4 h5
  unfold Int.ModEq at hred
  refine ⟨⟨(z4_red D).card, n25_e_H_eq h4 h5, ?_⟩, ?_⟩
  · unfold Int.ModEq
    omega
  · rw [Int.odd_iff]
    have key : R % 2 = 1 ↔ D.divisors.card % 4 = 2 := by omega
    rw [key, n25_b_tau_form D (by omega)]
    constructor
    · rintro ⟨p, a, m, hp, hm, e⟩
      exact ⟨p, a, m, hp, n25_i_form_mod hD e, hm, e⟩
    · rintro ⟨p, a, m, hp, -, hm, e⟩
      exact ⟨p, a, m, hp, hm, e⟩

/-! ## Lemma P312 (c) and the whole lemma -/

/-- **Lemma P312 (c)** (v235, Wang's parity theorems): for `n ≥ 1`,
`c(ψ₀; n) ≡ R₀(60n − 1) ≡ H(60n − 1) (mod 2)`, and for `n ≥ 0`,
`c(ψ₁; n) ≡ R₁(60n + 11) ≡ H(60n + 11) (mod 2)`. In particular `c(ψ₀; n)` is odd iff
`60n − 1 = p^{4a+1}m²` with `p ≡ 11, 59 (mod 60)` prime and `p ∤ m`, and `c(ψ₁; n)` is odd iff
`60n + 11` is of this form.

Scope: `c(ψ₀; n) = n25_dcψ0 n`, `c(ψ₁; n) = n25_dcψ1 n` are the coefficients of the integer
power series `n25_dpsi0`, `n25_dpsi1` (`MockTheta/N25DDefs.lean`), `R₀ = n25_iR0`,
`R₁ = n25_iR1`, and `60n − 1` is a natural number. The Hurwitz class number `H(D) = n25_H D` is
a rational number (reduced forms with weights, `Z4.z4_H3 D / 3`), so the congruence with `H`
is stated as: there is an integer `h` with `H(D) = h` and `R ≡ h (mod 2)`. The congruences are
`Int.ModEq 2`. The parity of `H(D)` is taken from `Z4.z4_H3_mod` (`3H(D) ≡ τ(D)/2 (mod 2)`,
by counting ambiguous forms) in place of Hurwitz's formula, and that of `R` from pairing the
divisors `d ↔ D/d` in place of the local factors `R_loc`. Part (b) enters only through
`n25_lemmaP312_b`. No hypothesis.
[formalises: v235 Lemma P312 (c)] -/
theorem n25_lemmaP312_c :
    (∀ n : ℕ, 1 ≤ n →
      (∃ h : ℤ, n25_H ((60 * n - 1 : ℕ) : ℤ) = h ∧
        n25_dcψ0 n ≡ n25_iR0 (60 * n - 1) [ZMOD 2] ∧
        (n25_iR0 (60 * n - 1) : ℤ) ≡ h [ZMOD 2]) ∧
      (Odd (n25_dcψ0 n) ↔ ∃ p a m : ℕ, p.Prime ∧ (p % 60 = 11 ∨ p % 60 = 59) ∧ ¬ p ∣ m ∧
        60 * n - 1 = p ^ (4 * a + 1) * m ^ 2)) ∧
    ∀ n : ℕ,
      (∃ h : ℤ, n25_H ((60 * n + 11 : ℕ) : ℤ) = h ∧
        n25_dcψ1 n ≡ n25_iR1 (60 * n + 11) [ZMOD 2] ∧
        (n25_iR1 (60 * n + 11) : ℤ) ≡ h [ZMOD 2]) ∧
      (Odd (n25_dcψ1 n) ↔ ∃ p a m : ℕ, p.Prime ∧ (p % 60 = 11 ∨ p % 60 = 59) ∧ ¬ p ∣ m ∧
        60 * n + 11 = p ^ (4 * a + 1) * m ^ 2) := by
  obtain ⟨⟨-, ha0⟩, ha1⟩ := n25_lemmaP312_a
  obtain ⟨hb0, hb1⟩ := n25_lemmaP312_b
  refine ⟨fun n hn ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨⟨h, hH, hRh⟩, hodd⟩ := n25_i_core (D := 60 * n - 1) (by omega) (hb0 n hn)
    have hc : n25_dcψ0 n ≡ n25_iR0 (60 * n - 1) [ZMOD 2] := by
      have h1 := n25_i_psi0_F3 n
      have h2 := ha0 n hn
      unfold Int.ModEq at h1 ⊢
      rw [n25_iR0]
      push_cast
      omega
    refine ⟨⟨h, hH, hc, hRh⟩, ?_⟩
    rw [← hodd, Int.odd_iff, Int.odd_iff]
    unfold Int.ModEq at hc
    omega
  · obtain ⟨⟨h, hH, hRh⟩, hodd⟩ := n25_i_core (D := 60 * n + 11) (by omega) (hb1 n)
    have hc : n25_dcψ1 n ≡ n25_iR1 (60 * n + 11) [ZMOD 2] := by
      have h1 := n25_i_psi1_F1 n
      have h2 := ha1 n
      unfold Int.ModEq at h1 ⊢
      rw [n25_iR1]
      push_cast
      omega
    refine ⟨⟨h, hH, hc, hRh⟩, ?_⟩
    rw [← hodd, Int.odd_iff, Int.odd_iff]
    unfold Int.ModEq at hc
    omega

/-- **Lemma P312** (v235), the three parts together. (a) `−F₃(1, 1; q) =
Σ_{n≥1} (A₀(60n − 1) − B₀(60n − 1))qⁿ` and `F₁(1, 1; q) = Σ_{n≥0} (A₁(60n + 11) − B₁(60n + 11))qⁿ`
in `ℤ[[q]]`. (b) `R₀(60n − 1) = A₀ + B₀ = ½ Σ_{d∣60n−1} (15/d)` (`n ≥ 1`) and
`R₁(60n + 11) = A₁ + B₁ = ½ Σ_{d∣60n+11} (15/d)` (`n ≥ 0`). (c) `c(ψ₀; n) ≡ R₀(60n − 1) ≡
H(60n − 1) (mod 2)`, `c(ψ₁; n) ≡ R₁(60n + 11) ≡ H(60n + 11) (mod 2)`, and `c(ψ₀; n)`, resp.
`c(ψ₁; n)`, is odd iff `60n − 1`, resp. `60n + 11`, is `p^{4a+1}m²` with `p ≡ 11, 59 (mod 60)`
prime and `p ∤ m`.

Scope: the conjunction of `n25_lemmaP312_a` (`MockTheta/N25P312.lean`), `n25_lemmaP312_b` and
`n25_lemmaP312_c`, with the encodings described there: (a) coefficientwise for the integer
sequences `n25_dcF3`, `n25_dcF1` (the vanishing of the constant term of `F₃(1, 1)` and the
coefficients for `n ≥ 1`), without the middle members `𝒩⁺_{(1,1)}`, `𝒩⁺_{(3,1)}`, which are the
cone sums of v244 Lemma P329 (b) from which the proof starts; (b) as `2R = Σ_{d∣D} (15/d)` in
`ℤ` with `R₀ = n25_iR0`, `R₁ = n25_iR1` and the Jacobi symbol `jacobiSym 15 d`; (c) with
`H(D) = n25_H D ∈ ℚ` equal to an integer `h` and `R ≡ h (mod 2)`. `60n − 1` is a natural number
throughout, `c(ψ₀; n) = n25_dcψ0 n`, `c(ψ₁; n) = n25_dcψ1 n`.
No hypothesis: the ideal count of `ℤ[√15]` in (b) is proved (`n25_i_hypR15`).
[formalises: v235 Lemma P312] -/
theorem n25_lemmaP312 :
    ((n25_dcF3 0 = 0 ∧
        ∀ n : ℕ, 1 ≤ n → -n25_dcF3 n = (n25_dA0 (60 * n - 1) : ℤ) - n25_dB0 (60 * n - 1)) ∧
      ∀ n : ℕ, n25_dcF1 n = (n25_dA1 (60 * n + 11) : ℤ) - n25_dB1 (60 * n + 11)) ∧
    ((∀ n : ℕ, 1 ≤ n →
        2 * (n25_iR0 (60 * n - 1) : ℤ) = ∑ d ∈ (60 * n - 1).divisors, jacobiSym 15 d) ∧
      ∀ n : ℕ,
        2 * (n25_iR1 (60 * n + 11) : ℤ) = ∑ d ∈ (60 * n + 11).divisors, jacobiSym 15 d) ∧
    ((∀ n : ℕ, 1 ≤ n →
        (∃ h : ℤ, n25_H ((60 * n - 1 : ℕ) : ℤ) = h ∧
          n25_dcψ0 n ≡ n25_iR0 (60 * n - 1) [ZMOD 2] ∧
          (n25_iR0 (60 * n - 1) : ℤ) ≡ h [ZMOD 2]) ∧
        (Odd (n25_dcψ0 n) ↔ ∃ p a m : ℕ, p.Prime ∧ (p % 60 = 11 ∨ p % 60 = 59) ∧ ¬ p ∣ m ∧
          60 * n - 1 = p ^ (4 * a + 1) * m ^ 2)) ∧
      ∀ n : ℕ,
        (∃ h : ℤ, n25_H ((60 * n + 11 : ℕ) : ℤ) = h ∧
          n25_dcψ1 n ≡ n25_iR1 (60 * n + 11) [ZMOD 2] ∧
          (n25_iR1 (60 * n + 11) : ℤ) ≡ h [ZMOD 2]) ∧
        (Odd (n25_dcψ1 n) ↔ ∃ p a m : ℕ, p.Prime ∧ (p % 60 = 11 ∨ p % 60 = 59) ∧ ¬ p ∣ m ∧
          60 * n + 11 = p ^ (4 * a + 1) * m ^ 2)) :=
  ⟨n25_lemmaP312_a, n25_lemmaP312_b, n25_lemmaP312_c⟩

end MockTheta.N25
