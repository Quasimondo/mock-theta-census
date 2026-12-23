module

public import MockTheta.N26T48
public import MockTheta.N20T80
public import QSeries.AppellLerch.PhiDissection
import Mathlib.Tactic

/-!
# Theorem 48 (v64), parts 3 and 4, given (AL), Andrews' relation, (K5): `W = W*`, `G = G*`

Over `ℂ`, with a base `r`, `0 < |r| < 1`, and `t = r²` (so that the odd part `B_o` of McIntosh's
`B`, `B(x) = B_e(x²) + x·B_o(x²)`, is `B_o(t) = (B(r) − B(−r))/(2r)`, `n26_t48_Bo`):

* `n26_t48_K5 r`: (K5) of v63 (Gordon–McIntosh) at `r`, as a proposition (proved in
  `MockTheta.N26T48K5`), `μ(r⁴) + 2r·B(r) = e₂e₄³e₈/(e₁²e₁₆²)`, `e_k = (r^k; r^k)∞`;
* `n26_t48_propB`: Proposition B of v63 over `ℂ`, given (K5) at `±r`,
  `μ(t²) + 2t·B_o(t) = ½Π⁸(t²; t²)∞ + ½(t²; t⁴)∞⁵(t⁴; t⁴)∞` (the classical inputs are
  `QSeries.AppellLerch.qPochhammerInf_phi_dissection`, `qPochhammerInf_phi_sq_add_sq`);
* `n26_t48_Omega0`, `n26_t48_W`, `n26_t48_Wstar`, `n26_t48_Gstar`: `Ω₀`, `W`, `W*`, `G*` of
  v59, v61;
* `n26_t48_W_eq`: `W = s₀ + Π·𝔪(−t)` (`n18_W`), given (AL) and Andrews' relation at `−t`
  (the Corollary of v64 §5);
* `n26_t48_part3_of`: part 3, `W − Δ = Ω₀` and `W = W*`, given (AL), Andrews' relation, (K5);
* `n26_t48_part4_of`: of part 4 the clause `G = G*`, given the same.

The theorems with the tags, without these hypotheses, are in `MockTheta.N26T48c`.
-/

@[expose] public section

namespace MockTheta.N26

open Finset QSeries.AppellLerch QSeries.Identities QSeries.Analytic MockTheta.N14 MockTheta.N18
  MockTheta.N20

variable {r c : ℂ}

/-! ### Products -/

/-- `e_k = (r^k; r^k)∞`. -/
noncomputable def n26_t48_e (r : ℂ) (k : ℕ) : ℂ := qPochhammerInf (r ^ k) (r ^ k)

theorem n26_t48_e_def (r : ℂ) (k : ℕ) : qPochhammerInf (r ^ k) (r ^ k) = n26_t48_e r k := rfl

theorem n26_t48_e_one (r : ℂ) : qPochhammerInf r r = n26_t48_e r 1 := by
  rw [n26_t48_e, pow_one]

theorem n26_t48_norm_pow_lt (hr : ‖r‖ < 1) {k : ℕ} (hk : 0 < k) : ‖r ^ k‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg r) hr hk.ne'

theorem n26_t48_e_ne (hr : ‖r‖ < 1) {k : ℕ} (hk : 0 < k) : n26_t48_e r k ≠ 0 :=
  qPochhammerInf_self_ne_zero (n26_t48_norm_pow_lt hr hk)

theorem n26_t48_e_neg (r : ℂ) {k : ℕ} (hk : Even k) : n26_t48_e (-r) k = n26_t48_e r k := by
  simp only [n26_t48_e, hk.neg_pow]

/-- `(−c; c)∞ = (c²; c²)∞/(c; c)∞`. -/
theorem n26_t48_negE (hc : ‖c‖ < 1) :
    qPochhammerInf (-c) c = qPochhammerInf (c ^ 2) (c ^ 2) / qPochhammerInf c c := by
  rw [eq_div_iff (qPochhammerInf_self_ne_zero hc), mul_comm, qPochhammerInf_mul_neg hc c]

/-- `(c; c²)∞ = (c; c)∞/(c²; c²)∞`. -/
theorem n26_t48_oddS (hc : ‖c‖ < 1) :
    qPochhammerInf c (c ^ 2) = qPochhammerInf c c / qPochhammerInf (c ^ 2) (c ^ 2) := by
  rw [eq_div_iff (qPochhammerInf_self_ne_zero (n18_norm_sq_lt hc)), ← n18_e1_eq hc]

/-- `(−c; c²)∞ = (c²; c²)∞²/((c; c)∞(c⁴; c⁴)∞)`. -/
theorem n26_t48_negS (hc : ‖c‖ < 1) :
    qPochhammerInf (-c) (c ^ 2) =
      qPochhammerInf (c ^ 2) (c ^ 2) ^ 2 /
        (qPochhammerInf c c * qPochhammerInf (c ^ 4) (c ^ 4)) := by
  have h2 := n18_norm_sq_lt hc
  have e1 := qPochhammerInf_even_mul_odd hc (-c)
  rw [n26_t48_negE hc, show -c * c = -c ^ 2 by ring, n26_t48_negE h2, ← pow_mul] at e1
  norm_num only at e1
  have n1 := qPochhammerInf_self_ne_zero hc
  have n2 := qPochhammerInf_self_ne_zero h2
  have n4 : qPochhammerInf (c ^ 4) (c ^ 4) ≠ 0 :=
    qPochhammerInf_self_ne_zero (n26_t48_norm_pow_lt hc (by norm_num))
  rw [eq_div_iff (mul_ne_zero n1 n4)]
  calc qPochhammerInf (-c) (c ^ 2) * (qPochhammerInf c c * qPochhammerInf (c ^ 4) (c ^ 4))
      = qPochhammerInf (-c) (c ^ 2) *
          (qPochhammerInf (c ^ 4) (c ^ 4) / qPochhammerInf (c ^ 2) (c ^ 2)) *
          (qPochhammerInf c c * qPochhammerInf (c ^ 2) (c ^ 2)) := by field_simp
    _ = qPochhammerInf (c ^ 2) (c ^ 2) / qPochhammerInf c c *
          (qPochhammerInf c c * qPochhammerInf (c ^ 2) (c ^ 2)) := by rw [← e1]
    _ = _ := by field_simp

theorem n26_t48_negS_pow (hr : ‖r‖ < 1) (k : ℕ) (hk : 0 < k) :
    qPochhammerInf (-r ^ k) (r ^ (2 * k)) =
      n26_t48_e r (2 * k) ^ 2 / (n26_t48_e r k * n26_t48_e r (4 * k)) := by
  have h := n26_t48_negS (n26_t48_norm_pow_lt hr hk)
  simp only [← pow_mul, mul_comm k] at h
  exact h

theorem n26_t48_negE_pow (hr : ‖r‖ < 1) (k : ℕ) (hk : 0 < k) :
    qPochhammerInf (-r ^ k) (r ^ k) = n26_t48_e r (2 * k) / n26_t48_e r k := by
  have h := n26_t48_negE (n26_t48_norm_pow_lt hr hk)
  simp only [← pow_mul, mul_comm k] at h
  exact h

theorem n26_t48_oddS_pow (hr : ‖r‖ < 1) (k : ℕ) (hk : 0 < k) :
    qPochhammerInf (r ^ k) (r ^ (2 * k)) = n26_t48_e r k / n26_t48_e r (2 * k) := by
  have h := n26_t48_oddS (n26_t48_norm_pow_lt hr hk)
  simp only [← pow_mul, mul_comm k] at h
  exact h

/-! ### (K5) and Proposition B over `ℂ` -/

/-- The right side of (K5): `E(r) = e₂e₄³e₈/(e₁²e₁₆²)`. -/
noncomputable def n26_t48_K5rhs (r : ℂ) : ℂ :=
  n26_t48_e r 2 * n26_t48_e r 4 ^ 3 * n26_t48_e r 8 / (n26_t48_e r 1 ^ 2 * n26_t48_e r 16 ^ 2)

/-- **(K5)** (v63; Gordon–McIntosh, survey, eq. (5.2), with `(q⁸; q⁸)∞` in the numerator as
corrected in v63) at the point `r`:
`μ(r⁴) + 2r·B(r) = (r²;r²)∞(r⁴;r⁴)∞³(r⁸;r⁸)∞/((r;r)∞²(r¹⁶;r¹⁶)∞²)`. -/
def n26_t48_K5 (r : ℂ) : Prop :=
  n26_t48_mu (r ^ 4) + 2 * r * n26_t48_B r =
    qPochhammerInf (r ^ 2) (r ^ 2) * qPochhammerInf (r ^ 4) (r ^ 4) ^ 3 *
      qPochhammerInf (r ^ 8) (r ^ 8) /
        (qPochhammerInf r r ^ 2 * qPochhammerInf (r ^ 16) (r ^ 16) ^ 2)

theorem n26_t48_K5_iff (r : ℂ) :
    n26_t48_K5 r ↔ n26_t48_mu (r ^ 4) + 2 * r * n26_t48_B r = n26_t48_K5rhs r := by
  rw [n26_t48_K5, n26_t48_K5rhs, n26_t48_e_one r]
  rfl

/-- `E(r) = e₄³e₈⁶/(e₂⁴e₁₆⁴) + 2r·e₄⁵/e₂⁴` (from the 2-dissection of `φ`). -/
theorem n26_t48_K5rhs_eq (hr0 : r ≠ 0) (hr : ‖r‖ < 1) :
    n26_t48_K5rhs r = n26_t48_e r 4 ^ 3 * n26_t48_e r 8 ^ 6 /
        (n26_t48_e r 2 ^ 4 * n26_t48_e r 16 ^ 4) +
      2 * r * (n26_t48_e r 4 ^ 5 / n26_t48_e r 2 ^ 4) := by
  have hΦ := qPochhammerInf_phi_dissection hr0 hr
  have n1 := n26_t48_negS_pow hr 1 one_pos
  have n4 := n26_t48_negS_pow hr 4 (by norm_num)
  have n8 := n26_t48_negE_pow hr 8 (by norm_num)
  simp only [pow_one, mul_one, Nat.reduceMul] at n1 n4 n8
  rw [n1, n4, n8, n26_t48_e_def, n26_t48_e_def] at hΦ
  have := n26_t48_e_ne hr (k := 1) one_pos
  have := n26_t48_e_ne hr (k := 2) (by norm_num)
  have := n26_t48_e_ne hr (k := 4) (by norm_num)
  have := n26_t48_e_ne hr (k := 8) (by norm_num)
  have := n26_t48_e_ne hr (k := 16) (by norm_num)
  have l : n26_t48_K5rhs r = n26_t48_e r 4 ^ 5 * n26_t48_e r 8 /
      (n26_t48_e r 2 ^ 4 * n26_t48_e r 16 ^ 2) *
      (n26_t48_e r 2 * (n26_t48_e r 2 ^ 2 / (n26_t48_e r 1 * n26_t48_e r 4)) ^ 2) := by
    rw [n26_t48_K5rhs]; field_simp
  rw [l, hΦ]
  field_simp

/-- `B_o(r²) = (B(r) − B(−r))/(2r)`: the odd part of `B`, `B(x) = B_e(x²) + x·B_o(x²)`. -/
noncomputable def n26_t48_Bo (r : ℂ) : ℂ := (n26_t48_B r - n26_t48_B (-r)) / (2 * r)

/-- **Proposition B** of v63 over `ℂ` (first identity), with `t = r²`, given (K5) at `±r`:
`μ(t²) + 2t·B_o(t) = ½(−t; t²)∞⁸(t²; t²)∞ + ½(t²; t⁴)∞⁵(t⁴; t⁴)∞`. -/
theorem n26_t48_propB (hr0 : r ≠ 0) (hr : ‖r‖ < 1) (hK : n26_t48_K5 r)
    (hK' : n26_t48_K5 (-r)) :
    n26_t48_mu (r ^ 4) + 2 * r ^ 2 * n26_t48_Bo r =
      qPochhammerInf (-r ^ 2) (r ^ 4) ^ 8 * qPochhammerInf (r ^ 4) (r ^ 4) / 2 +
        qPochhammerInf (r ^ 4) (r ^ 8) ^ 5 * qPochhammerInf (r ^ 8) (r ^ 8) / 2 := by
  have hr' : ‖-r‖ < 1 := by rwa [norm_neg]
  rw [n26_t48_K5_iff, n26_t48_K5rhs_eq hr0 hr] at hK
  rw [n26_t48_K5_iff, n26_t48_K5rhs_eq (neg_ne_zero.mpr hr0) hr',
    n26_t48_e_neg r (by decide : Even 2), n26_t48_e_neg r (by decide : Even 4),
    n26_t48_e_neg r (by decide : Even 8), n26_t48_e_neg r (by decide : Even 16),
    (by decide : Even 4).neg_pow] at hK'
  have hsq := qPochhammerInf_phi_sq_add_sq (pow_ne_zero 2 hr0) (n18_norm_sq_lt hr)
  have n2 := n26_t48_negS_pow hr 2 (by norm_num)
  have o2 := n26_t48_oddS_pow hr 2 (by norm_num)
  have n4 := n26_t48_negS_pow hr 4 (by norm_num)
  have o4 := n26_t48_oddS_pow hr 4 (by norm_num)
  simp only [Nat.reduceMul] at n2 o2 n4 o4
  simp only [← pow_mul, Nat.reduceMul] at hsq
  rw [n2, o2, n4] at hsq
  rw [n2, o4]
  simp only [n26_t48_e_def] at hsq ⊢
  have := n26_t48_e_ne hr (k := 2) (by norm_num)
  have := n26_t48_e_ne hr (k := 4) (by norm_num)
  have := n26_t48_e_ne hr (k := 8) (by norm_num)
  have := n26_t48_e_ne hr (k := 16) (by norm_num)
  have p1 : n26_t48_mu (r ^ 4) + 2 * r ^ 2 * n26_t48_Bo r =
      n26_t48_e r 4 ^ 3 * n26_t48_e r 8 ^ 6 / (n26_t48_e r 2 ^ 4 * n26_t48_e r 16 ^ 4) := by
    have hBo : 2 * r ^ 2 * n26_t48_Bo r = r * (n26_t48_B r - n26_t48_B (-r)) := by
      rw [n26_t48_Bo]; field_simp
    rw [hBo]
    linear_combination (hK + hK') / 2
  rw [p1]
  linear_combination (norm := (field_simp; ring))
    (-(n26_t48_e r 4 ^ 7 / (2 * n26_t48_e r 2 ^ 4 * n26_t48_e r 8 ^ 4))) * hsq

/-! ### `Ω₀`, `W`, `W*`, `G*` -/

/-- `Ω₀ = [μ(t²) − 4A(−t²) − 4t·B_o(t)]/(4Π²)` with `t = r²`, `Π = (−t; t²)∞` (v59, v61). -/
noncomputable def n26_t48_Omega0 (r : ℂ) : ℂ :=
  (n26_t48_mu ((r ^ 2) ^ 2) - 4 * n26_t48_A (-(r ^ 2) ^ 2) - 4 * r ^ 2 * n26_t48_Bo r) /
    (4 * qPochhammerInf (-r ^ 2) ((r ^ 2) ^ 2) ^ 2)

/-- `W = s₀ + Π·(¼μ(−t) − A(t))`, `Π = (−t; t²)∞` (v58, v59, v64), in the variable `t` (`s₀` in
the base `p = −t`). -/
noncomputable def n26_t48_W (t : ℂ) : ℂ :=
  n18_s0 (-t) + qPochhammerInf (-t) (t ^ 2) * (n26_t48_mu (-t) / 4 - n26_t48_A t)

/-- `W* = Ω₀ + Δ` with `t = r²` (v61, Theorem 46). -/
noncomputable def n26_t48_Wstar (r : ℂ) : ℂ := n26_t48_Omega0 r + n18_Delta (-r ^ 2)

/-- `G* = ½𝔱·V₋ + ½W*·V₊` with `t = r²` (v61, Theorem 46). -/
noncomputable def n26_t48_Gstar (r : ℂ) : ℂ × ℂ :=
  (1 / 2 * n20_frt (r ^ 2)) • n20_Vm (r ^ 2) + (1 / 2 * n26_t48_Wstar r) • n20_Vp (r ^ 2)

/-- The Corollary of v64 §5: `¼μ(−t) − A(t) = 𝔪(−t)`, so `W = s₀ + Π·𝔪(−t)` (`n18_W`), given
(AL) and Andrews' relation at `−t`. -/
theorem n26_t48_W_eq {t : ℂ} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (hAL : n26_t48_AL (-t))
    (hA : n26_t48_Andrews (-t)) : n26_t48_W t = n18_W t := by
  have h := (n26_t48_part1_of_AL (neg_ne_zero.mpr ht0) (by rwa [norm_neg]) hAL).2 hA
  rw [neg_neg] at h
  rw [n26_t48_W, n18_W, h]

/-- Theorem 48, part 3 (v64), given (AL), Andrews' relation and (K5) of v63: (I4) of v59,
`W − Δ = Ω₀`, that is `W = W*`, with `t = r²`. The proof of the text: (I4′) (part 2), Andrews'
relation at `−t` and `t²`, and Corollary B.3 of v63 (`n26_t48_propB`). The form without
hypotheses is `n26_theorem48_3`. -/
theorem n26_t48_part3_of (hr0 : r ≠ 0) (hr : ‖r‖ < 1)
    (hAL1 : n26_t48_AL (-r ^ 2)) (hAL2 : n26_t48_AL ((r ^ 2) ^ 2))
    (hA1 : n26_t48_Andrews (-r ^ 2)) (hA2 : n26_t48_Andrews ((r ^ 2) ^ 2))
    (hK : n26_t48_K5 r) (hK' : n26_t48_K5 (-r)) :
    n26_t48_W (r ^ 2) - n18_Delta (-r ^ 2) = n26_t48_Omega0 r ∧
    n26_t48_W (r ^ 2) = n26_t48_Wstar r := by
  have ht0 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have ht := n18_norm_sq_lt hr
  have hmt : ‖-r ^ 2‖ < 1 := by rwa [norm_neg]
  have h4 := n26_t48_norm_pow_lt hr (k := 4) (by norm_num)
  have h2 := n26_t48_part2_of_AL ht0 ht hAL1 hAL2
  have hB := n26_t48_propB hr0 hr hK hK'
  have e1 := n18_e1_eq hmt
  have e2 := n18_e1_eq h4
  unfold n26_t48_Andrews at hA1 hA2
  rw [neg_sq] at e1 hA1
  rw [neg_neg] at hA1
  simp only [← pow_mul, Nat.reduceMul] at h2 hA1 hA2 e1 e2
  have hPi : qPochhammerInf (-r ^ 2) (r ^ 4) ≠ 0 := by
    have := n18_Pi_ne_zero ht
    rwa [← pow_mul] at this
  have hJ4 := qPochhammerInf_self_ne_zero h4
  have hJ8 := qPochhammerInf_self_ne_zero (n26_t48_norm_pow_lt hr (k := 8) (by norm_num))
  rw [e1] at hA1
  rw [e2] at hA2
  have key : n26_t48_W (r ^ 2) - n18_Delta (-r ^ 2) = n26_t48_Omega0 r := by
    rw [n26_t48_W, n26_t48_Omega0]
    simp only [← pow_mul, Nat.reduceMul]
    rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hPi))]
    linear_combination (norm := (field_simp; ring))
      (4 * qPochhammerInf (-r ^ 2) (r ^ 4) ^ 2) * h2 -
        qPochhammerInf (-r ^ 2) (r ^ 4) ^ 3 * hA1 + hA2 + 2 * hB
  exact ⟨key, by rw [n26_t48_Wstar]; linear_combination key⟩

/-- Theorem 48, part 4 (v64), the clause `G = G*`, given (AL), Andrews' relation and (K5),
with `t = r²`; the second clause: `G` is the vector `n20_G` of Theorem 80. The form without
hypotheses is `n26_theorem48_4`. -/
theorem n26_t48_part4_of (hr0 : r ≠ 0) (hr : ‖r‖ < 1)
    (hAL1 : n26_t48_AL (-r ^ 2)) (hAL2 : n26_t48_AL ((r ^ 2) ^ 2))
    (hA1 : n26_t48_Andrews (-r ^ 2)) (hA2 : n26_t48_Andrews ((r ^ 2) ^ 2))
    (hK : n26_t48_K5 r) (hK' : n26_t48_K5 (-r)) :
    (1 / 2 * n20_frt (r ^ 2)) • n20_Vm (r ^ 2) + (1 / 2 * n26_t48_W (r ^ 2)) • n20_Vp (r ^ 2) =
      n26_t48_Gstar r ∧
    n20_G (r ^ 2) = n26_t48_Gstar r := by
  have h3 := (n26_t48_part3_of hr0 hr hAL1 hAL2 hA1 hA2 hK hK').2
  have hW := n26_t48_W_eq (pow_ne_zero 2 hr0) (n18_norm_sq_lt hr) hAL1 hA1
  refine ⟨by rw [n26_t48_Gstar, h3], ?_⟩
  rw [n20_G, ← hW, n26_t48_Gstar, h3]

end MockTheta.N26
