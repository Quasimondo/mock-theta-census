module

public import MockTheta.N77U1T323
import Mathlib.Tactic

/-!
# v282 Theorem 324: the two Bajpai bridge identities

For `0 < |q| < 1`, with `ϑ₄(0, q) = Σ_{n∈ℤ} (−1)ⁿq^{n²}` (`n77_u3_th4`) and the notation of
`MockTheta/N77U1T323.lean`:

* `n77_u3_master_minus`: `Σ_{k∈ℤ} zᵏq^{k²}(q^{k+1}; q)_∞ = Θ₀(z)U₀(z) − Θ₁(z)U₁(z)` (`z ≠ 0`), the
  companion of `n77_u1_master` with `(q^{k+1}; q)_∞` in place of `(−q^{k+1}; q)_∞` (Euler's
  expansion has the signs `(−1)ᵐ`, which survive only for odd `m`);
* at `z = 1` and `z = q` the left side is `(q; q)_∞Σ_{k≥0} q^{k²}/(q; q)_k = (q; q)_∞G(q)` and
  `(q; q)_∞H(q)` (the terms `k < 0` vanish; Rogers–Ramanujan);
* `n77_u3_bridges`: `ϑ₃G(−q) − ϑ₄G(q) = 2qψ(q²)H(q⁴)` and `ϑ₃H(−q) + ϑ₄H(q) = 2ψ(q²)G(q⁴)`,
  from these and `v282` Theorem 323 (1) (`n77_u1_thm323_1`).

This route needs no modular forms, unlike the text's (Lemma P393 and Sturm's bound).
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N21 QSeries.Analytic

/-- `Ĝ(z; q) = Σ_{k∈ℤ} zᵏq^{k²}(q^{k+1}; q)_∞`. -/
def n77_u3_Gh (z q : ℂ) : ℂ := ∑' k : ℤ, z ^ k * q ^ (k ^ 2) * (q ^ (k + 1); q)_∞

/-- `ϑ₄(0, q) = Σ_{n∈ℤ} (−1)ⁿq^{n²}`. -/
def n77_u3_th4 (q : ℂ) : ℂ := ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n ^ 2)

variable {q z : ℂ}

lemma n77_u3_th4_eq (hq : ‖q‖ < 1) : n77_u3_th4 q = (q; q)_∞ / (-q; q)_∞ := by
  rw [← n77_u1_Th0_neg_one hq]; rfl

/-- **The theta–`U` decomposition with signs**:
`Σ_{k∈ℤ} zᵏq^{k²}(q^{k+1}; q)_∞ = Θ₀(z)U₀(z) − Θ₁(z)U₁(z)`. -/
theorem n77_u3_master_minus (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    n77_u3_Gh z q = n77_u1_Th0 z q * n77_u1_U0 z q - n77_u1_Th1 z q * n77_u1_U1 z q := by
  have hth0 : Summable fun j : ℤ ↦ ‖z ^ j * q ^ (j ^ 2 + 0 * j)‖ :=
    n77_u1_summable_th (z := z) hq 0 (Or.inl rfl)
  have hth1 : Summable fun j : ℤ ↦ ‖z ^ j * q ^ (j ^ 2 + 1 * j)‖ :=
    n77_u1_summable_th (z := z) hq 1 (Or.inr rfl)
  have hu0 : Summable fun r : ℕ ↦ ‖z ^ (-(r : ℤ)) * q ^ (r ^ 2 + r) / (q; q)_(2 * r)‖ :=
    n77_u1_summable_u hq z 2 0 (fun r ↦ r ^ 2 + r) fun r ↦
      (n77_u1_choose_le_sq r).trans (Nat.le_add_right _ _)
  have hu1 : Summable fun r : ℕ ↦
      ‖z ^ (-(r : ℤ)) * q ^ (r ^ 2 + 2 * r + 1) / (q; q)_(2 * r + 1)‖ :=
    n77_u1_summable_u hq z 2 1 (fun r ↦ r ^ 2 + 2 * r + 1) fun r ↦
      (n77_u1_choose_le_sq r).trans (by omega)
  have H0 := HasSum.mul (hth0.of_norm.hasSum) (hu0.of_norm.hasSum)
    (summable_mul_of_summable_norm hth0 hu0)
  have H1 := HasSum.mul (f := fun j : ℤ ↦ z ^ j * q ^ (j ^ 2 + 1 * j))
    (g := fun r : ℕ ↦ z ^ (-(r : ℤ)) * q ^ (r ^ 2 + 2 * r + 1) / (q; q)_(2 * r + 1))
    (hth1.of_norm.hasSum) (hu1.of_norm.hasSum)
    (summable_mul_of_summable_norm (f := fun j : ℤ ↦ z ^ j * q ^ (j ^ 2 + 1 * j))
      (g := fun r : ℕ ↦ z ^ (-(r : ℤ)) * q ^ (r ^ 2 + 2 * r + 1) / (q; q)_(2 * r + 1)) hth1 hu1)
  have th0 : ∑' j : ℤ, z ^ j * q ^ (j ^ 2 + 0 * j) = n77_u1_Th0 z q := by
    rw [n77_u1_Th0]; congr 1; funext j; rw [zero_mul, add_zero]
  have th1 : ∑' j : ℤ, z ^ j * q ^ (j ^ 2 + 1 * j) = n77_u1_Th1 z q := by
    rw [n77_u1_Th1]; congr 1; funext j; rw [one_mul]
  rw [th0] at H0
  rw [th1] at H1
  set dS : ℤ × ℕ → ℂ := fun p ↦ (-1 : ℂ) ^ p.2 * n77_u1_dT z q p with hdS
  have HS : HasSum (dS ∘ n77_u1_eqv)
      (n77_u1_Th0 z q * n77_u1_U0 z q + -(n77_u1_Th1 z q * n77_u1_U1 z q)) := by
    have e0 : dS ∘ n77_u1_eqv ∘ Sum.inl = fun p : ℤ × ℕ ↦
        (z ^ p.1 * q ^ (p.1 ^ 2 + 0 * p.1)) *
          (z ^ (-(p.2 : ℤ)) * q ^ (p.2 ^ 2 + p.2) / (q; q)_(2 * p.2)) := funext fun p ↦ by
      simp only [Function.comp_apply, hdS]
      rw [← n77_u1_dT_inl hq0 hz p.1 p.2, n77_u1_eqv_inl, pow_mul, neg_one_sq, one_pow,
        one_mul]
    have e1 : dS ∘ n77_u1_eqv ∘ Sum.inr = fun p : ℤ × ℕ ↦
        -((z ^ p.1 * q ^ (p.1 ^ 2 + 1 * p.1)) *
          (z ^ (-(p.2 : ℤ)) * q ^ (p.2 ^ 2 + 2 * p.2 + 1) / (q; q)_(2 * p.2 + 1))) :=
      funext fun p ↦ by
        simp only [Function.comp_apply, hdS]
        rw [← n77_u1_dT_inr hq0 hz p.1 p.2, n77_u1_eqv_inr, pow_succ, pow_mul, neg_one_sq,
          one_pow, one_mul, neg_one_mul]
    refine HasSum.sum ?_ ?_
    · rw [Function.comp_assoc, e0]; exact H0
    · rw [Function.comp_assoc, e1]; exact H1.neg
  have HT := (n77_u1_eqv.hasSum_iff).1 HS
  have hfib : ∀ k : ℤ, HasSum (fun m : ℕ ↦ dS (k, m))
      (z ^ k * q ^ (k ^ 2) * (q ^ (k + 1); q)_∞) := fun k ↦ by
    have h := (hasSum_qPochhammerInf_euler hq0 hq (q ^ (k + 1))).mul_left (z ^ k * q ^ (k ^ 2))
    refine h.congr_fun fun m ↦ ?_
    simp only [hdS, n77_u1_dT]
    rw [neg_pow (q ^ (k + 1)) m]
    ring_nf
    rw [mul_comm m 2, pow_mul, neg_one_sq, one_pow, mul_one]
  have hB := HT.prod_fiberwise hfib
  rw [n77_u3_Gh, hB.tsum_eq]
  ring

/-- `(q^{−n}; q)_∞ = 0` for `n ≥ 0`. -/
lemma n77_u3_poch_neg (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (n : ℕ) : (q ^ (-(n : ℤ)); q)_∞ = 0 := by
  induction n with
  | zero => rw [qPochhammerInf_eq_one_sub_mul _ hq]; simp
  | succ n ih =>
    rw [qPochhammerInf_eq_one_sub_mul _ hq, show q ^ (-((n + 1 : ℕ) : ℤ)) * q =
      q ^ (-(n : ℤ)) by rw [← zpow_add_one₀ hq0]; congr 1; push_cast; ring, ih, mul_zero]

/-- `Σ_{k∈ℤ} q^{k²+ak}(q^{k+1}; q)_∞ = (q; q)_∞Σ_{k≥0} q^{k²+ak}/(q; q)_k`. -/
lemma n77_u3_Gh_qa (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (a : ℕ) :
    n77_u3_Gh (q ^ a) q = (q; q)_∞ * ∑' k : ℕ, q ^ (k ^ 2 + a * k) / (q; q)_k := by
  have hpos : ∀ k : ℕ, (q ^ a) ^ (k : ℤ) * q ^ ((k : ℤ) ^ 2) * (q ^ ((k : ℤ) + 1); q)_∞ =
      (q; q)_∞ * (q ^ (k ^ 2 + a * k) / (q; q)_k) := fun k ↦ by
    have e := qPochhammerInf_eq_qPochhammer_mul q hq k
    rw [show q * q ^ k = q ^ ((k : ℤ) + 1) by rw [zpow_add_one₀ hq0, zpow_natCast]; ring] at e
    have hne : (q; q)_k ≠ 0 := by
      intro h0
      have := qPochhammerInf_self_ne_zero hq
      rw [e, h0, zero_mul] at this
      exact this rfl
    rw [e, zpow_natCast, ← pow_mul, show ((k : ℤ) ^ 2) = ((k ^ 2 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast]
    field_simp
    ring
  have hsum : Summable fun k : ℕ ↦ q ^ (k ^ 2 + a * k) / (q; q)_k := by
    have := n77_u1_summable_u hq 1 1 0 (fun k ↦ k ^ 2 + a * k) fun k ↦
      (n77_u1_choose_le_sq k).trans (Nat.le_add_right _ _)
    refine this.of_norm.congr fun k ↦ ?_
    simp
  have h1 : HasSum (fun k : ℕ ↦ (q ^ a) ^ (k : ℤ) * q ^ ((k : ℤ) ^ 2) *
      (q ^ ((k : ℤ) + 1); q)_∞) ((q; q)_∞ * ∑' k : ℕ, q ^ (k ^ 2 + a * k) / (q; q)_k) := by
    simp only [hpos]; exact hsum.hasSum.mul_left _
  have h2 : HasSum (fun k : ℕ ↦ (q ^ a) ^ (-((k : ℤ) + 1)) * q ^ ((-((k : ℤ) + 1)) ^ 2) *
      (q ^ (-((k : ℤ) + 1) + 1); q)_∞) 0 := by
    convert hasSum_zero with k
    rw [show -((k : ℤ) + 1) + 1 = -(k : ℤ) by ring, n77_u3_poch_neg hq0 hq, mul_zero]
  rw [n77_u3_Gh, (HasSum.of_nat_of_neg_add_one h1 h2).tsum_eq, add_zero]

/-- **v282 Theorem 324, the Bajpai bridge identities.** For `0 < |q| < 1`:
`ϑ₃(0, q)G(−q) − ϑ₄(0, q)G(q) = 2qψ(q²)H(q⁴)` and
`ϑ₃(0, q)H(−q) + ϑ₄(0, q)H(q) = 2ψ(q²)G(q⁴)`.

Scope: `ϑ₃ = n77_u1_th3`, `ϑ₄ = n77_u3_th4`, `ψ = n77_u1_psi`, `G`, `H` as products
(`n77_u1_G`, `n77_u1_H`); `q ≠ 0`. The proof is a q-series one (`n77_u3_master_minus`, the
Rogers–Ramanujan identities and Theorem 323 (1)), not the text's modular one; the unary-theta
closed forms of the theorem are not covered here.
[formalises: v282 Theorem 324 (bridge identities)] -/
theorem n77_u3_bridges (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_u1_th3 q * n77_u1_G (-q) - n77_u3_th4 q * n77_u1_G q =
      2 * q * n77_u1_psi (q ^ 2) * n77_u1_H (q ^ 4) ∧
    n77_u1_th3 q * n77_u1_H (-q) + n77_u3_th4 q * n77_u1_H q =
      2 * n77_u1_psi (q ^ 2) * n77_u1_G (q ^ 4) := by
  obtain ⟨u1, u2, u3, u4⟩ := n77_u1_thm323_1 hq0 hq
  have hP := qPochhammerInf_neg_self_ne_zero hq
  have g1 := n77_u3_master_minus hq0 hq one_ne_zero
  have g2 := n77_u3_master_minus hq0 hq hq0
  have e1 := n77_u3_Gh_qa hq0 hq 0
  have e2 := n77_u3_Gh_qa hq0 hq 1
  simp only [pow_zero, zero_mul, add_zero, pow_one, one_mul] at e1 e2
  rw [← n77_u1_G_eq hq] at e1
  rw [← n77_u1_H_eq hq] at e2
  rw [n77_u3_th4_eq hq]
  constructor
  · rw [e1, n77_u1_th0_one, n77_u1_th1_one hq, u1, u2] at g1
    apply mul_left_cancel₀ hP
    field_simp
    linear_combination -g1
  · rw [e2, n77_u1_th0_q hq0 hq, n77_u1_th1_q hq0, u3, u4,
      show q⁻¹ * n77_u1_th3 q * ((-q; q)_∞ * (q * n77_u1_H (-q))) =
        n77_u1_th3 q * ((-q; q)_∞ * n77_u1_H (-q)) by field_simp] at g2
    apply mul_left_cancel₀ hP
    field_simp
    linear_combination g2

end MockTheta.N77
