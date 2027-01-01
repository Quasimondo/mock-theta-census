module

public import MockTheta.K156Lam
public import MockTheta.ForMathlib.ValuedNonarchimedean
import Mathlib.Tactic

/-!
# v156 Lemma P149 (i): division by `1 − Q^m z^{±2}` in the Gaussian series

Coefficientwise in `K((s))`: a sequence `A : ℤ → K((s))` is Gaussian if `ord A_d ≥ a·d² − C`
(`km_IsG`, with `a = 1/α`); `(1 − Q^m z²)·B = A` is `B_d − Q^m B_{d−2} = A_d`.
-/

@[expose] public section

open Filter Topology WithZero
open scoped LaurentSeries

namespace MockTheta.KM

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

/-- The Gaussian class `𝒢`, coefficientwise: `ord_s A_d ≥ (d² − C)/α`. -/
def km_IsG (A : ℤ → K⸨X⸩) : Prop :=
  ∃ (α : ℕ) (C : ℤ), 0 < α ∧ ∀ d e : ℤ, α * e ≤ d ^ 2 - C → Valued.v (A d) ≤ exp (-e)

lemma km_v_term {A : ℤ → K⸨X⸩} {α : ℕ} {C : ℤ}
    (hA : ∀ d e : ℤ, α * e ≤ d ^ 2 - C → Valued.v (A d) ≤ exp (-e)) (j e F : ℤ)
    (h : α * F ≤ α * j + e ^ 2 - C) : Valued.v ((sL : K⸨X⸩) ^ j * A e) ≤ exp (-F) := by
  have h1 := hA e (F - j) (by linarith)
  rw [map_mul, km_v_sL_zpow, show -F = -j + -(F - j) by ring, exp_add]
  exact mul_le_mul_right h1 _

/-- The families `n ↦ Q^{μn}·A_{d+2σn}` (`σ = ±1`) are summable. -/
lemma km_summable_G {A : ℤ → K⸨X⸩} (hA : km_IsG A) (μ σ d : ℤ) (hσ : σ ^ 2 = 1) :
    Summable (fun n : ℕ ↦ (sL : K⸨X⸩) ^ (2 * μ * n) * A (d + 2 * σ * n)) := by
  obtain ⟨α, C, hα, hA⟩ := hA
  set b : ℤ := 2 * α * μ + 4 * σ * d - α
  set c : ℤ := b ^ 2 + C.natAbs + d ^ 2
  refine LaurentSeries.summable_of_valuation_le c fun n ↦ ?_
  refine (km_v_term hA _ _ ((n : ℤ) - c) ?_).trans_eq (by congr 1; ring)
  have hα1 : (1 : ℤ) ≤ α := by exact_mod_cast hα
  have hc0 : 0 ≤ c := by positivity
  have hc : c ≤ α * c := by nlinarith
  have hC : C ≤ (C.natAbs : ℤ) := Int.le_natAbs
  have hq : 0 ≤ 4 * (n : ℤ) ^ 2 + b * n + b ^ 2 := by
    nlinarith [sq_nonneg (8 * (n : ℤ) + b), sq_nonneg b]
  have e : (d + 2 * σ * n) ^ 2 = 4 * σ ^ 2 * n ^ 2 + 4 * σ * d * n + d ^ 2 := by ring
  rw [e, hσ]
  have : α * (2 * μ * (n : ℤ)) + 4 * σ * d * n - α * n = b * n := by simp only [b]; ring
  nlinarith

lemma km_summable_G' {A : ℤ → K⸨X⸩} (hA : km_IsG A) (μ d : ℤ) :
    Summable (fun n : ℕ ↦ (sL : K⸨X⸩) ^ (2 * μ * n) * A (d - 2 * n)) :=
  (km_summable_G hA μ (-1) d (by norm_num)).congr fun n ↦ by congr 2

/-- `B_d = Σ_{n≥0} Q^{mn}·A_{d−2n}`. -/
noncomputable def km_Bq (A : ℤ → K⸨X⸩) (m d : ℤ) : K⸨X⸩ :=
  ∑' n : ℕ, (sL : K⸨X⸩) ^ (2 * m * n) * A (d - 2 * n)

/-- `B_d − Q^m·B_{d−2} = A_d`. -/
lemma km_Bq_rec {A : ℤ → K⸨X⸩} (hA : km_IsG A) (m d : ℤ) :
    km_Bq A m d - sL ^ (2 * m) * km_Bq A m (d - 2) = A d := by
  rw [km_Bq, km_Bq, (km_summable_G' hA m d).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [Nat.cast_zero, mul_zero, zpow_zero, sub_zero, one_mul]
  rw [add_sub_assoc, add_eq_left, sub_eq_zero]
  refine tsum_congr fun n ↦ ?_
  rw [← mul_assoc, ← zpow_add₀ km_sL_ne]
  congr 2 <;> push_cast <;> ring

/-- The evaluations at `±s^{−m}` vanish: the sum over each parity class vanishes. -/
lemma km_hasSum_par (h2 : (2 : K) ≠ 0) {A : ℤ → K⸨X⸩} {m : ℤ}
    (hp : HasSum (fun e ↦ (sL : K⸨X⸩) ^ (-m * e) * A e) 0)
    (hn : HasSum (fun e ↦ (e.negOnePow : K⸨X⸩) * sL ^ (-m * e) * A e) 0) (d : ℤ) :
    HasSum (fun e ↦ if Even (e - d) then (sL : K⸨X⸩) ^ (-m * e) * A e else 0) 0 := by
  have h2' : (2 : K⸨X⸩) ≠ 0 := by
    rw [show (2 : K⸨X⸩) = HahnSeries.C (2 : K) from (map_ofNat _ 2).symm]
    exact (map_ne_zero _).2 h2
  have h := ((hp.add (hn.mul_left (d.negOnePow : K⸨X⸩))).mul_left (2⁻¹ : K⸨X⸩))
  simp only [add_zero, mul_zero] at h
  refine h.congr_fun fun e ↦ ?_
  have hc : ((d.negOnePow : ℤ) : K⸨X⸩) * ((e.negOnePow : ℤ) : K⸨X⸩) =
      (((e - d).negOnePow : ℤ) : K⸨X⸩) := by
    rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add,
      show d + e = (e - d) + 2 * d by ring, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]
  rw [← mul_assoc, ← mul_assoc, hc]
  split_ifs with he
  · rw [Int.negOnePow_even _ he]
    field_simp
    push_cast; ring
  · rw [Int.negOnePow_odd _ (Int.not_even_iff_odd.1 he)]
    push_cast; ring

/-- Splitting a sum over one parity class at `d`. -/
lemma km_split {P : ℤ → K⸨X⸩} (d : ℤ) (hP : HasSum (fun e ↦ if Even (e - d) then P e else 0) 0)
    (hf : Summable (fun n : ℕ ↦ P (d - 2 * n)))
    (hg : Summable (fun n : ℕ ↦ P (d + 2 * (n + 1)))) :
    ∑' n : ℕ, P (d - 2 * n) + ∑' n : ℕ, P (d + 2 * (n + 1)) = 0 := by
  classical
  set F1 : ℤ → K⸨X⸩ := fun e ↦ if e ≤ d ∧ Even (e - d) then P e else 0
  set F2 : ℤ → K⸨X⸩ := fun e ↦ if d < e ∧ Even (e - d) then P e else 0
  have i1 : Function.Injective (fun n : ℕ ↦ d - 2 * (n : ℤ)) := fun a b h ↦ by
    simp only at h; omega
  have i2 : Function.Injective (fun n : ℕ ↦ d + 2 * ((n : ℤ) + 1)) := fun a b h ↦ by
    simp only at h; omega
  have h1 : HasSum F1 (∑' n : ℕ, P (d - 2 * n)) := by
    rw [← i1.hasSum_iff]
    · refine hf.hasSum.congr_fun fun n ↦ ?_
      have : Even (d - 2 * (n : ℤ) - d) := ⟨-n, by ring⟩
      simp only [Function.comp, F1, this, and_true, show d - 2 * (n : ℤ) ≤ d by omega,
        ↓reduceIte]
    · intro e he
      simp only [Set.mem_range, not_exists] at he
      simp only [F1]
      split_ifs with h
      · obtain ⟨hle, r, hr⟩ := h
        exact absurd (show d - 2 * ((-r).toNat : ℤ) = e by omega) (he _)
      · rfl
  have h2 : HasSum F2 (∑' n : ℕ, P (d + 2 * (n + 1))) := by
    rw [← i2.hasSum_iff]
    · refine hg.hasSum.congr_fun fun n ↦ ?_
      have : Even (d + 2 * ((n : ℤ) + 1) - d) := ⟨n + 1, by ring⟩
      simp only [Function.comp, F2, this, and_true, show d < d + 2 * ((n : ℤ) + 1) by omega,
        ↓reduceIte]
    · intro e he
      simp only [Set.mem_range, not_exists] at he
      simp only [F2]
      split_ifs with h
      · obtain ⟨hlt, r, hr⟩ := h
        exact absurd (show d + 2 * (((r - 1).toNat : ℤ) + 1) = e by omega) (he _)
      · rfl
  refine (h1.add h2).unique (hP.congr_fun fun e ↦ ?_)
  simp only [F1, F2]
  by_cases he : Even (e - d)
  · rcases le_or_gt e d with h | h
    · simp [he, h, not_lt.2 h]
    · simp [he, h, not_le.2 h]
  · simp [he]

/-- `B_d = −Σ_{n≥1} Q^{−mn}·A_{d+2n}`. -/
lemma km_Bq_neg (h2 : (2 : K) ≠ 0) {A : ℤ → K⸨X⸩} (hA : km_IsG A) {m : ℤ}
    (hp : HasSum (fun e ↦ (sL : K⸨X⸩) ^ (-m * e) * A e) 0)
    (hn : HasSum (fun e ↦ (e.negOnePow : K⸨X⸩) * sL ^ (-m * e) * A e) 0) (d : ℤ) :
    km_Bq A m d =
      -∑' n : ℕ, (sL : K⸨X⸩) ^ (2 * (-m) * n) * A (d + 2 * (n + 1)) * sL ^ (-2 * m) := by
  set P : ℤ → K⸨X⸩ := fun e ↦ (sL : K⸨X⸩) ^ (-m * e) * A e
  have hs1 : Summable (fun n : ℕ ↦ P (d - 2 * n)) :=
    ((km_summable_G' hA m d).mul_left (sL ^ (-m * d))).congr fun n ↦ by
      simp only [P]; rw [← mul_assoc, ← zpow_add₀ km_sL_ne]; congr 2; ring
  have hs2 : Summable (fun n : ℕ ↦ P (d + 2 * (n + 1))) :=
    (((km_summable_G hA (-m) 1 (d + 2) (by norm_num)).mul_left
      (sL ^ (-m * (d + 2)))).congr fun n ↦ by
      simp only [P]; rw [← mul_assoc, ← zpow_add₀ km_sL_ne]; congr 2 <;> ring)
  have hz := km_split d (km_hasSum_par h2 hp hn d) hs1 hs2
  have e1 : km_Bq A m d = sL ^ (m * d) * ∑' n : ℕ, P (d - 2 * n) := by
    rw [km_Bq, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [P]; rw [← mul_assoc, ← zpow_add₀ km_sL_ne]; congr 2; ring
  have e2 : ∑' n : ℕ, (sL : K⸨X⸩) ^ (2 * (-m) * n) * A (d + 2 * (n + 1)) * sL ^ (-2 * m) =
      sL ^ (m * d) * ∑' n : ℕ, P (d + 2 * (n + 1)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [P]
    rw [mul_comm _ (sL ^ (-2 * m)), ← mul_assoc, ← mul_assoc, ← zpow_add₀ km_sL_ne,
      ← zpow_add₀ km_sL_ne]
    congr 2; ring
  rw [e1, e2, ← mul_neg]
  exact congrArg _ (eq_neg_iff_add_eq_zero.2 hz)

/-- `B ∈ 𝒢`: `ord B_d ≥ (d² − C − α²m²)/α`. -/
lemma km_Bq_G (h2 : (2 : K) ≠ 0) {A : ℤ → K⸨X⸩} (hA : km_IsG A) {m : ℤ}
    (hp : HasSum (fun e ↦ (sL : K⸨X⸩) ^ (-m * e) * A e) 0)
    (hn : HasSum (fun e ↦ (e.negOnePow : K⸨X⸩) * sL ^ (-m * e) * A e) 0) :
    km_IsG (km_Bq A m) := by
  obtain ⟨α, C, hα, hA'⟩ := id hA
  refine ⟨α, C + α ^ 2 * m ^ 2, hα, fun d e he ↦ ?_⟩
  rcases le_or_gt d 0 with hd | hd
  · refine LaurentSeries.valuation_le_of_hasSum (km_summable_G' hA m d).hasSum _ fun n ↦ ?_
    refine km_v_term hA' _ _ _ ?_
    have : d ^ 2 + 4 * (n : ℤ) ^ 2 ≤ (d - 2 * n) ^ 2 := by nlinarith [(n.cast_nonneg : (0 : ℤ) ≤ n)]
    nlinarith [sq_nonneg (4 * (n : ℤ) + α * m)]
  · rw [km_Bq_neg h2 hA hp hn d, Valuation.map_neg]
    have hs := ((km_summable_G hA (-m) 1 (d + 2) (by norm_num)).mul_right
      ((sL : K⸨X⸩) ^ (-2 * m)))
    refine LaurentSeries.valuation_le_of_hasSum ((hs.congr fun n ↦ by
      congr 2; ring).hasSum) _ fun n ↦ ?_
    rw [mul_right_comm, ← zpow_add₀ km_sL_ne]
    refine km_v_term hA' _ _ _ ?_
    have hN : (1 : ℤ) ≤ n + 1 := by omega
    have : d ^ 2 + 4 * ((n : ℤ) + 1) ^ 2 ≤ (d + 2 * (n + 1)) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (4 * ((n : ℤ) + 1) - α * m)]

lemma km_IsG_neg {A : ℤ → K⸨X⸩} (hA : km_IsG A) : km_IsG (fun d ↦ A (-d)) := by
  obtain ⟨α, C, hα, hA⟩ := hA
  exact ⟨α, C, hα, fun d e he ↦ hA (-d) e (by rwa [neg_sq])⟩

/-- **Lemma P149 (i)** (v156): if `A ∈ 𝒢` and `A(s^{−m}) = A(−s^{−m}) = 0`, then
`B_d = Σ_{n≥0} Q^{mn}·A_{d−2n}` converges, `B ∈ 𝒢` and `(1 − Q^m z²)·B = A`; mirrored, if
`A(s^m) = A(−s^m) = 0`, then `B_d = Σ_{n≥0} Q^{mn}·A_{d+2n}` converges, `B ∈ 𝒢` and
`(1 − Q^m z⁻²)·B = A`.

Scope: coefficientwise, for sequences `A : ℤ → K((s))`, `K` a field with `2 ≠ 0`, `Q = s²`,
`m ∈ ℤ`; `𝒢` is `km_IsG` (`ord_s A_d ≥ (d² − C)/α` with `α ≥ 1`, that is `a = 1/α` in `s`); the
evaluations `A(±s^{∓m}) = Σ_d A_d(±1)^d s^{∓md}` as `HasSum … 0`; `(1 − Q^m z^{±2})·B = A` as
`B_d − Q^m B_{d∓2} = A_d`. The text's `𝒢` has coefficients in `ℤ((s))` (Laurent series, since
`B_d` may have negative order); this is the reason for stating the lemma coefficientwise, outside
`K[z, z⁻¹][[s]]`.

[formalises: v156 Lemma P149 (i)] -/
theorem lemmaP149_i (h2 : (2 : K) ≠ 0) (A : ℤ → K⸨X⸩) (hA : km_IsG A) (m : ℤ) :
    (HasSum (fun e ↦ (sL : K⸨X⸩) ^ (-m * e) * A e) 0 →
      HasSum (fun e ↦ (e.negOnePow : K⸨X⸩) * sL ^ (-m * e) * A e) 0 →
      ∃ B : ℤ → K⸨X⸩, (∀ d, HasSum (fun n : ℕ ↦ (sL : K⸨X⸩) ^ (2 * m * n) * A (d - 2 * n))
        (B d)) ∧ km_IsG B ∧ ∀ d, B d - sL ^ (2 * m) * B (d - 2) = A d) ∧
    (HasSum (fun e ↦ (sL : K⸨X⸩) ^ (m * e) * A e) 0 →
      HasSum (fun e ↦ (e.negOnePow : K⸨X⸩) * sL ^ (m * e) * A e) 0 →
      ∃ B : ℤ → K⸨X⸩, (∀ d, HasSum (fun n : ℕ ↦ (sL : K⸨X⸩) ^ (2 * m * n) * A (d + 2 * n))
        (B d)) ∧ km_IsG B ∧ ∀ d, B d - sL ^ (2 * m) * B (d + 2) = A d) := by
  refine ⟨fun hp hn ↦ ⟨km_Bq A m, fun d ↦ (km_summable_G' hA m d).hasSum,
    km_Bq_G h2 hA hp hn, km_Bq_rec hA m⟩, fun hp hn ↦ ?_⟩
  set A' : ℤ → K⸨X⸩ := fun d ↦ A (-d)
  have hA' := km_IsG_neg hA
  have hp' : HasSum (fun e ↦ (sL : K⸨X⸩) ^ (-m * e) * A' e) 0 :=
    ((Equiv.neg ℤ).hasSum_iff.2 hp).congr_fun fun e ↦ by
      simp only [A', Function.comp, Equiv.neg_apply]; congr 2; ring
  have hn' : HasSum (fun e ↦ (e.negOnePow : K⸨X⸩) * sL ^ (-m * e) * A' e) 0 :=
    ((Equiv.neg ℤ).hasSum_iff.2 hn).congr_fun fun e ↦ by
      simp only [A', Function.comp, Equiv.neg_apply, Int.negOnePow_neg]; congr 3; ring
  refine ⟨fun d ↦ km_Bq A' m (-d), fun d ↦ ((km_summable_G' hA' m (-d)).hasSum).congr_fun
    fun n ↦ by rw [show d + 2 * (n : ℤ) = -(-d - 2 * n) by ring], ?_, fun d ↦ ?_⟩
  · have := km_IsG_neg (km_Bq_G h2 hA' hp' hn')
    exact this
  · have := km_Bq_rec hA' m (-d)
    rw [show -d - 2 = -(d + 2) by ring] at this
    simpa [A'] using this

end MockTheta.KM
