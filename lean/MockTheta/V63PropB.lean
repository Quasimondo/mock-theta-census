module

public import QSeries.Identities.Theta
public import QSeries.Identities.QPochhammerSplit
public import MockTheta.ForMathlib.ValuedStrong
import Mathlib.Tactic

/-!
# v63: Proposition B and Corollary B (the odd part of McIntosh's `B`)

In formal Laurent series `K⸨X⸩` with a base `q`, `v(q) < 1`, and `t = q²`: McIntosh's
second-order mock theta functions `μ`, `A`, `B` as series, `B(q) = B_e(q²) + q·B_o(q²)`, and

* **Proposition B** (given (K5)): `μ(t²) + 2t·B_o(t) = ½(−t;t²)⁸∞(t²;t²)∞ + ½(t²;t⁴)⁵∞(t⁴;t⁴)∞`
  and `B_e(t) = (t²;t²)⁵∞/(t;t)⁴∞`;
* **Corollary B** (given (K5) and Andrews' relation): the identity (B) of v62, the formula for
  `Ω₀`, and the equivalence of (I4) and (I4′).

(K5) (Gordon–McIntosh) and Andrews' relation are hypotheses. The classical inputs (the product
form and the 2-dissection of `φ`, `φ(q)² + φ(−q)² = 2φ(q²)²`) are in
`QSeries/Identities/Theta.lean`.
-/

open Filter WithZero
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.V63

open QSeries.Identities

variable {K : Type*} [Field K]

/-! ### Products -/

/-- `e_k = (q^k; q^k)∞`. -/
noncomputable def ve_E (q : K⸨X⸩) (k : ℕ) : K⸨X⸩ := (q ^ k; q ^ k)_∞

lemma ve_v_pow {q : K⸨X⸩} (hq : Valued.v q < 1) {k : ℕ} (hk : 0 < k) : Valued.v (q ^ k) < 1 := by
  rw [map_pow]; exact pow_lt_one₀ zero_le hq hk.ne'

lemma ve_tn {q : K⸨X⸩} (hq : Valued.v q < 1) : IsTopologicallyNilpotent q :=
  isTopologicallyNilpotent_of_valuation_le (le_exp_neg_one_of_lt_one hq)

lemma ve_ne {a b : K⸨X⸩} (ha : Valued.v a < 1) (hb : Valued.v b < 1) : (a; b)_∞ ≠ 0 :=
  (isUnit_qPochhammerInf (ve_tn ha) (ve_tn hb)).ne_zero

lemma ve_E_ne {q : K⸨X⸩} (hq : Valued.v q < 1) {k : ℕ} (hk : 0 < k) : ve_E q k ≠ 0 :=
  ve_ne (ve_v_pow hq hk) (ve_v_pow hq hk)

lemma ve_E_neg {q : K⸨X⸩} (k : ℕ) : ve_E (-q) (2 * k) = ve_E q (2 * k) := by
  simp only [ve_E, (even_two_mul k).neg_pow]

/-- `(−c; c)∞ (c; c)∞ = (c²; c²)∞`. -/
lemma ve_negE {c : K⸨X⸩} (hc : Valued.v c < 1) :
    (-c; c)_∞ = (c ^ 2; c ^ 2)_∞ / (c; c)_∞ := by
  rw [eq_div_iff (ve_ne hc hc), mul_comm, qPochhammerInf_mul_neg c (ve_tn hc)]

/-- `(c; c²)∞ = (c; c)∞/(c²; c²)∞`. -/
lemma ve_oddS {c : K⸨X⸩} (hc : Valued.v c < 1) :
    (c; c ^ 2)_∞ = (c; c)_∞ / (c ^ 2; c ^ 2)_∞ := by
  have h2 := ve_v_pow hc (k := 2) (by norm_num)
  rw [eq_div_iff (ve_ne h2 h2), qPochhammerInf_eq_mul_sq c (ve_tn hc), ← sq]

/-- `(−c; c²)∞ = (c²; c²)²∞/((c; c)∞ (c⁴; c⁴)∞)`. -/
lemma ve_negS {c : K⸨X⸩} (hc : Valued.v c < 1) :
    (-c; c ^ 2)_∞ = (c ^ 2; c ^ 2)_∞ ^ 2 / ((c; c)_∞ * (c ^ 4; c ^ 4)_∞) := by
  have h2 := ve_v_pow hc (k := 2) (by norm_num)
  have h4 := ve_v_pow hc (k := 4) (by norm_num)
  have e1 := qPochhammerInf_eq_mul_sq (-c) (ve_tn hc)
  rw [ve_negE hc, neg_mul, ← sq, ve_negE h2, ← pow_mul] at e1
  have := ve_ne hc hc
  have := ve_ne h2 h2
  have := ve_ne h4 h4
  rw [eq_div_iff (by positivity)]
  field_simp at e1
  rw [show 2 * 2 = 4 from rfl] at e1
  linear_combination -e1

lemma ve_negS' {q : K⸨X⸩} (hq : Valued.v q < 1) (k : ℕ) (hk : 0 < k) :
    (-q ^ k; q ^ (2 * k))_∞ = ve_E q (2 * k) ^ 2 / (ve_E q k * ve_E q (4 * k)) := by
  have h := ve_negS (ve_v_pow hq hk)
  simp only [← pow_mul, mul_comm k] at h
  exact h

lemma ve_negE' {q : K⸨X⸩} (hq : Valued.v q < 1) (k : ℕ) (hk : 0 < k) :
    (-q ^ k; q ^ k)_∞ = ve_E q (2 * k) / ve_E q k := by
  have h := ve_negE (ve_v_pow hq hk)
  simp only [← pow_mul, mul_comm k] at h
  exact h

lemma ve_oddS' {q : K⸨X⸩} (hq : Valued.v q < 1) (k : ℕ) (hk : 0 < k) :
    (q ^ k; q ^ (2 * k))_∞ = ve_E q k / ve_E q (2 * k) := by
  have h := ve_oddS (ve_v_pow hq hk)
  simp only [← pow_mul, mul_comm k] at h
  exact h

/-- The right side of (K5): `E(q) = e₂e₄³e₈/(e₁²e₁₆²)`. -/
noncomputable def ve_K5rhs (q : K⸨X⸩) : K⸨X⸩ :=
  ve_E q 2 * ve_E q 4 ^ 3 * ve_E q 8 / (ve_E q 1 ^ 2 * ve_E q 16 ^ 2)

/-- `E(q) = e₄³e₈⁶/(e₂⁴e₁₆⁴) + 2q·e₄⁵/e₂⁴` (from the 2-dissection of `φ`). -/
lemma ve_K5rhs_eq {q : K⸨X⸩} (hq : Valued.v q < 1) :
    ve_K5rhs q = ve_E q 4 ^ 3 * ve_E q 8 ^ 6 / (ve_E q 2 ^ 4 * ve_E q 16 ^ 4) +
      2 * q * (ve_E q 4 ^ 5 / ve_E q 2 ^ 4) := by
  have hΦ := qPochhammerInf_theta_dissection (ve_tn hq)
  have n1 := ve_negS' hq 1 one_pos
  have n4 := ve_negS' hq 4 (by norm_num)
  have n8 := ve_negE' hq 8 (by norm_num)
  simp only [pow_one, mul_one, Nat.reduceMul] at n1 n4 n8
  rw [n1, n4, n8] at hΦ
  have := ve_E_ne hq (k := 1) one_pos
  have := ve_E_ne hq (k := 2) (by norm_num)
  have := ve_E_ne hq (k := 4) (by norm_num)
  have := ve_E_ne hq (k := 8) (by norm_num)
  have := ve_E_ne hq (k := 16) (by norm_num)
  have c : ve_E q 2 = (q ^ 2; q ^ 2)_∞ ∧ ve_E q 8 = (q ^ 8; q ^ 8)_∞ := ⟨rfl, rfl⟩
  rw [← c.1, ← c.2] at hΦ
  set C := ve_E q 4 ^ 5 * ve_E q 8 / (ve_E q 2 ^ 4 * ve_E q 16 ^ 2)
  have l : ve_K5rhs q = C * (ve_E q 2 * (ve_E q 2 ^ 2 / (ve_E q 1 * ve_E q 4)) ^ 2) := by
    simp only [ve_K5rhs, C]; field_simp
  rw [l, hΦ]
  simp only [C]
  field_simp

/-! ### McIntosh's second-order functions -/

/-- `μ(q) = Σ_{n≥0} (−1)ⁿ q^{n²} (q; q²)_n/(−q²; q²)_n²`. -/
noncomputable def ve_mu (q : K⸨X⸩) : K⸨X⸩ :=
  ∑' n : ℕ, (-1) ^ n * q ^ (n ^ 2) * (q; q ^ 2)_n / (-q ^ 2; q ^ 2)_n ^ 2

/-- `A(q) = Σ_{n≥0} q^{(n+1)²} (−q; q²)_n/(q; q²)_{n+1}²`. -/
noncomputable def ve_A (q : K⸨X⸩) : K⸨X⸩ :=
  ∑' n : ℕ, q ^ ((n + 1) ^ 2) * (-q; q ^ 2)_n / (q; q ^ 2)_(n + 1) ^ 2

/-- `B(q) = Σ_{n≥0} q^{n(n+1)} (−q²; q²)_n/(q; q²)_{n+1}²`. -/
noncomputable def ve_B (q : K⸨X⸩) : K⸨X⸩ :=
  ∑' n : ℕ, q ^ (n * (n + 1)) * (-q ^ 2; q ^ 2)_n / (q; q ^ 2)_(n + 1) ^ 2

/-- `B_e(q²) = (B(q) + B(−q))/2`, the even part of `B`. -/
noncomputable def ve_Be (q : K⸨X⸩) : K⸨X⸩ := (ve_B q + ve_B (-q)) / 2

/-- `B_o(q²) = (B(q) − B(−q))/(2q)`, so that `B(q) = B_e(q²) + q·B_o(q²)`. -/
noncomputable def ve_Bo (q : K⸨X⸩) : K⸨X⸩ := (ve_B q - ve_B (-q)) / (2 * q)

/-- **(K5)** (Gordon–McIntosh) at the base `q`: `μ(q⁴) + 2q·B(q) = e₂e₄³e₈/(e₁²e₁₆²)`. -/
def ve_K5 (q : K⸨X⸩) : Prop := ve_mu (q ^ 4) + 2 * q * ve_B q = ve_K5rhs q

/-- **Andrews' relation** at the base `q`: `μ(q) + 4A(−q) = (q; q²)⁵∞(q²; q²)∞`. -/
def ve_Andrews (q : K⸨X⸩) : Prop :=
  ve_mu q + 4 * ve_A (-q) = (q; q ^ 2)_∞ ^ 5 * (q ^ 2; q ^ 2)_∞

lemma ve_two_ne (h2 : (2 : K) ≠ 0) : (2 : K⸨X⸩) ≠ 0 := by
  have e : (2 : K⸨X⸩) = HahnSeries.C (2 : K) := by rw [map_ofNat]
  rw [e]
  exact fun h ↦ h2 (HahnSeries.C_injective (h.trans (map_zero _).symm))

/-- The even and odd parts of (K5). -/
lemma ve_K5_parts {q : K⸨X⸩} (hq : Valued.v q < 1) (hq0 : q ≠ 0) (h2 : (2 : K) ≠ 0)
    (hK : ve_K5 q) (hK' : ve_K5 (-q)) :
    ve_mu (q ^ 4) + 2 * q ^ 2 * ve_Bo q =
        ve_E q 4 ^ 3 * ve_E q 8 ^ 6 / (ve_E q 2 ^ 4 * ve_E q 16 ^ 4) ∧
      ve_Be q = ve_E q 4 ^ 5 / ve_E q 2 ^ 4 := by
  have hq' : Valued.v (-q) < 1 := by rwa [Valuation.map_neg]
  unfold ve_K5 at hK hK'
  rw [ve_K5rhs_eq hq] at hK
  rw [ve_K5rhs_eq hq'] at hK'
  have e : ∀ k : ℕ, Even k → ve_E (-q) k = ve_E q k := fun k hk ↦ by simp only [ve_E, hk.neg_pow]
  rw [e 2 (by decide), e 4 (by decide), e 8 (by decide), e 16 (by decide),
    (by decide : Even 4).neg_pow] at hK'
  have h2' := ve_two_ne h2
  refine ⟨?_, ?_⟩
  · simp only [ve_Bo]
    linear_combination (norm := (field_simp; ring)) (hK + hK') / 2
  · simp only [ve_Be]
    linear_combination (norm := (field_simp; ring)) (hK - hK') / (2 * (2 * q))

lemma ve_E_def (q : K⸨X⸩) (k : ℕ) : (q ^ k; q ^ k)_∞ = ve_E q k := rfl

/-- **Proposition B** (v63), with `t = q²`:
`μ(t²) + 2t·B_o(t) = ½(−t;t²)⁸∞(t²;t²)∞ + ½(t²;t⁴)⁵∞(t⁴;t⁴)∞` and `B_e(t) = (t²;t²)⁵∞/(t;t)⁴∞`.

Scope: in `K⸨X⸩` over a field `K` with `2 ≠ 0`, for a base `q ≠ 0` with `v(q) < 1` (e.g. `q = X`)
and `t = q²`; `μ`, `B` are McIntosh's series (`ve_mu`, `ve_B`), `B_e(t)`, `B_o(t)` are defined
through `B(q) = B_e(q²) + q·B_o(q²)` (`ve_Be`, `ve_Bo`), so the statements are identities in `t`
evaluated at `t = q²`. The hypothesis is (K5) at `q` and at `−q` (`ve_K5`): Gordon–McIntosh,
*A survey of classical mock theta functions*, eq. (5.2), as cited in Kang, eq. (2.5), with
`(q⁸;q⁸)∞` in the numerator as corrected in v63 Summary 2; not proved here. The classical
theta identities are proved (`QSeries.Identities.qPochhammerInf_theta_dissection`,
`qPochhammerInf_theta_sq_add_sq`).

[formalises: v63 Proposition B] -/
theorem propositionB {q : K⸨X⸩} (hq : Valued.v q < 1) (hq0 : q ≠ 0) (h2 : (2 : K) ≠ 0)
    (hK : ve_K5 q) (hK' : ve_K5 (-q)) :
    ve_mu ((q ^ 2) ^ 2) + 2 * q ^ 2 * ve_Bo q =
        (-q ^ 2; (q ^ 2) ^ 2)_∞ ^ 8 * ((q ^ 2) ^ 2; (q ^ 2) ^ 2)_∞ / 2 +
          ((q ^ 2) ^ 2; (q ^ 2) ^ 4)_∞ ^ 5 * ((q ^ 2) ^ 4; (q ^ 2) ^ 4)_∞ / 2 ∧
      ve_Be q = ((q ^ 2) ^ 2; (q ^ 2) ^ 2)_∞ ^ 5 / (q ^ 2; q ^ 2)_∞ ^ 4 := by
  obtain ⟨p1, p2⟩ := ve_K5_parts hq hq0 h2 hK hK'
  have hq2 := ve_v_pow hq (k := 2) (by norm_num)
  have hsq := qPochhammerInf_theta_sq_add_sq hq2
  have n2 := ve_negS' hq 2 (by norm_num)
  have o2 := ve_oddS' hq 2 (by norm_num)
  have n4 := ve_negS' hq 4 (by norm_num)
  have o4 := ve_oddS' hq 4 (by norm_num)
  simp only [Nat.reduceMul] at n2 o2 n4 o4
  simp only [← pow_mul, Nat.reduceMul] at hsq p1 ⊢
  rw [n2, o2, n4] at hsq
  rw [n2, o4]
  simp only [ve_E_def] at hsq ⊢
  have := ve_E_ne hq (k := 2) (by norm_num)
  have := ve_E_ne hq (k := 4) (by norm_num)
  have := ve_E_ne hq (k := 8) (by norm_num)
  have := ve_E_ne hq (k := 16) (by norm_num)
  have h2' := ve_two_ne h2
  refine ⟨?_, p2⟩
  rw [p1]
  linear_combination (norm := (field_simp; ring))
    (-(ve_E q 4 ^ 7 / (2 * ve_E q 2 ^ 4 * ve_E q 8 ^ 4))) * hsq

/-- `Ω₀ = [μ(t²) − 4A(−t²) − 4t·B_o(t)]/(4Π²)` with `t = q²`, `Π = (−t; t²)∞` (v59). -/
noncomputable def ve_Omega0 (q : K⸨X⸩) : K⸨X⸩ :=
  (ve_mu ((q ^ 2) ^ 2) - 4 * ve_A (-(q ^ 2) ^ 2) - 4 * q ^ 2 * ve_Bo q) /
    (4 * (-q ^ 2; (q ^ 2) ^ 2)_∞ ^ 2)

/-- **Corollary B** (v63), with `t = q²`, `Π = (−t; t²)∞`:
1. (B) of v62: `4t·B_o(t) = Π⁸(t²;t²)∞ − μ(t²) + 4A(−t²)`;
2. `Ω₀ = μ(t²)/Π² − ½(t²;t⁴)⁵∞(t⁴;t⁴)∞/Π² − ¼Π⁶(t²;t²)∞`;
3. for any `s₀`, `Δ`, with `W = s₀ + Π·(¼μ(−t) − A(t))`: (I4) `W − Δ = Ω₀` holds if and only if
   (I4′) `s₀ − Δ = μ(t²)/Π² − ½Π·μ(−t) − ½(t²;t⁴)⁵∞(t⁴;t⁴)∞/Π²` holds.

Scope: as in `propositionB` (`K⸨X⸩`, `2 ≠ 0`, `q ≠ 0`, `v(q) < 1`, `t = q²`); in item 3 the
tail series `s₀` and `Δ = S[θ]/(Π(t²;t²)∞)` of v59 are replaced by arbitrary elements, since the
equivalence holds for all values. Hypotheses: (K5) at `q`, `−q` (Gordon–McIntosh, survey,
eq. (5.2), as cited in Kang, eq. (2.5), corrected as in v63), and Andrews' relation
`μ(q) + 4A(−q) = (q;q²)⁵∞(q²;q²)∞` (`ve_Andrews`; McIntosh, eq. (9), after Andrews) at `t²` and at
`−t`; neither is proved here.

[formalises: v63 Corollary B] -/
theorem corollaryB {q : K⸨X⸩} (hq : Valued.v q < 1) (hq0 : q ≠ 0) (h2 : (2 : K) ≠ 0)
    (hK : ve_K5 q) (hK' : ve_K5 (-q)) (hA : ve_Andrews ((q ^ 2) ^ 2))
    (hA' : ve_Andrews (-q ^ 2)) :
    4 * q ^ 2 * ve_Bo q = (-q ^ 2; (q ^ 2) ^ 2)_∞ ^ 8 * ((q ^ 2) ^ 2; (q ^ 2) ^ 2)_∞ -
        ve_mu ((q ^ 2) ^ 2) + 4 * ve_A (-(q ^ 2) ^ 2) ∧
    ve_Omega0 q = ve_mu ((q ^ 2) ^ 2) / (-q ^ 2; (q ^ 2) ^ 2)_∞ ^ 2 -
        ((q ^ 2) ^ 2; (q ^ 2) ^ 4)_∞ ^ 5 * ((q ^ 2) ^ 4; (q ^ 2) ^ 4)_∞ /
          (2 * (-q ^ 2; (q ^ 2) ^ 2)_∞ ^ 2) -
        (-q ^ 2; (q ^ 2) ^ 2)_∞ ^ 6 * ((q ^ 2) ^ 2; (q ^ 2) ^ 2)_∞ / 4 ∧
    ∀ s₀ Δ : K⸨X⸩,
      (s₀ + (-q ^ 2; (q ^ 2) ^ 2)_∞ * (ve_mu (-q ^ 2) / 4 - ve_A (q ^ 2)) - Δ = ve_Omega0 q ↔
        s₀ - Δ = ve_mu ((q ^ 2) ^ 2) / (-q ^ 2; (q ^ 2) ^ 2)_∞ ^ 2 -
          (-q ^ 2; (q ^ 2) ^ 2)_∞ * ve_mu (-q ^ 2) / 2 -
          ((q ^ 2) ^ 2; (q ^ 2) ^ 4)_∞ ^ 5 * ((q ^ 2) ^ 4; (q ^ 2) ^ 4)_∞ /
            (2 * (-q ^ 2; (q ^ 2) ^ 2)_∞ ^ 2)) := by
  have pb := (propositionB hq hq0 h2 hK hK').1
  unfold ve_Andrews at hA hA'
  simp only [neg_sq, neg_neg] at hA'
  have hq2 := ve_v_pow hq (k := 2) (by norm_num)
  have hq4 := ve_v_pow hq (k := 4) (by norm_num)
  have hm2 : Valued.v (-q ^ 2) < 1 := by rwa [Valuation.map_neg]
  have hq4' : Valued.v ((q ^ 2) ^ 2) < 1 := by rw [← pow_mul]; exact hq4
  have hPi : (-q ^ 2; (q ^ 2) ^ 2)_∞ ≠ 0 := ve_ne hm2 hq4'
  have h2' := ve_two_ne h2
  have h4' : (4 : K⸨X⸩) ≠ 0 := by
    have := mul_ne_zero h2' h2'; norm_num at this; exact this
  have i1 : 4 * q ^ 2 * ve_Bo q = (-q ^ 2; (q ^ 2) ^ 2)_∞ ^ 8 * ((q ^ 2) ^ 2; (q ^ 2) ^ 2)_∞ -
      ve_mu ((q ^ 2) ^ 2) + 4 * ve_A (-(q ^ 2) ^ 2) := by
    simp only [← pow_mul, Nat.reduceMul] at pb hA ⊢
    linear_combination (norm := (field_simp; ring)) 2 * pb - hA
  have i2 : ve_Omega0 q = ve_mu ((q ^ 2) ^ 2) / (-q ^ 2; (q ^ 2) ^ 2)_∞ ^ 2 -
      ((q ^ 2) ^ 2; (q ^ 2) ^ 4)_∞ ^ 5 * ((q ^ 2) ^ 4; (q ^ 2) ^ 4)_∞ /
        (2 * (-q ^ 2; (q ^ 2) ^ 2)_∞ ^ 2) -
      (-q ^ 2; (q ^ 2) ^ 2)_∞ ^ 6 * ((q ^ 2) ^ 2; (q ^ 2) ^ 2)_∞ / 4 := by
    unfold ve_Omega0
    simp only [← pow_mul, Nat.reduceMul] at hA i1 hPi ⊢
    linear_combination (norm := (field_simp; ring))
      (-i1 - 2 * hA) / (4 * (-q ^ 2; q ^ 4)_∞ ^ 2)
  refine ⟨i1, i2, fun s₀ Δ ↦ ?_⟩
  rw [i2, ← sub_eq_zero, ← sub_eq_zero (a := s₀ - Δ)]
  simp only [← pow_mul, Nat.reduceMul] at hA' hPi ⊢
  constructor <;> intro h
  · linear_combination (norm := (field_simp; ring)) h + ((-q ^ 2; q ^ 4)_∞ / 4) * hA'
  · linear_combination (norm := (field_simp; ring)) h - ((-q ^ 2; q ^ 4)_∞ / 4) * hA'

end MockTheta.V63
