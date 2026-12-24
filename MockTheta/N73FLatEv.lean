module

public import MockTheta.N73FLatRec
public import QSeries.Analytic.LaurentEvalZ
public import QSeries.Analytic.LaurentEvalInv
public import QSeries.Analytic.LaurentEvalPoch
public import QSeries.Analytic.LaurentEvalExpand
import Mathlib.Tactic

/-!
# The lattice values `Ĝ(−Qᵏ)` as analytic functions on `0 < |Q| < 1`

The double sums of Theorem 94 (b) of v92 (`n73f_Df`, formal, `Q = X⁴` in `ℂ⸨X⸩`) converge
absolutely for `0 < |Q| < 1`: `n73f_uA Q k` is their value, and the formal series evaluates to it
at every `t` with `t⁴ = Q` (`n73f_lev_Df`, with `LEvZ` of `QSeries/Analytic/LaurentEvalZ.lean`).
So the formal lattice recursion `n73f_Df_rec` gives the analytic one (`n73f_uA_rec`):
`u_k = 1 − Q^{k−1}u_{k−1} + Q^{k−2}u_{k−2}` for all `k ∈ ℤ`.
-/

@[expose] public section

open Finset Filter WithZero QSeries.Analytic QSeries.Identities
open scoped QTheory LaurentSeries

noncomputable section

namespace MockTheta.N73

open MockTheta.Theorem31 MockTheta.V85 MockTheta.V92

/-! ### The analytic double sums -/

/-- `1/(Q;Q)ₙ`, `0` for `n < 0`. -/
def n73f_ipA (Q : ℂ) (n : ℤ) : ℂ := if 0 ≤ n then ((Q; Q)_(n.toNat))⁻¹ else 0

/-- The summand `Q^{k(a−1)+ab}/(Q;Q)_{a+b−1}` of Theorem 94 (b) of v92. -/
def n73f_zA (Q : ℂ) (k a b : ℤ) : ℂ := Q ^ (k * (a - 1) + a * b) * n73f_ipA Q (a + b - 1)

/-- `Σ_{a≥1} Σ_{b≥a+c} Q^{k(a−1)+ab}/(Q;Q)_{a+b−1}`, over `(a − 1, b − a − c) ∈ ℕ²`. -/
def n73f_RA (Q : ℂ) (k c : ℤ) : ℂ :=
  ∑' p : ℕ × ℕ, n73f_zA Q k ((p.1 : ℤ) + 1) ((p.1 : ℤ) + 1 + c + p.2)

/-- `Σ_{a∈ℤ} Σ_{b=a}^{a+L−1} Q^{k(a−1)+ab}/(Q;Q)_{a+b−1}`. -/
def n73f_WA (Q : ℂ) (k : ℤ) (L : ℕ) : ℂ := ∑' a : ℤ, ∑ i ∈ range L, n73f_zA Q k a (a + i)

/-- **`u_k = Ĝ(−Qᵏ)`** (Theorem 94 (b) of v92): for `k ≥ 0`
`½(Q)∞·Σ_{a≥1}[Σ_{b≥a} + Σ_{b≥a+1−2k}] Q^{k(a−1)+ab}/(Q)_{a+b−1}`, for `k < 0`
`(Q)∞·Σ_{a≥1}Σ_{b≥a} − ½(Q)∞·Σ_{a∈ℤ}Σ_{b=a}^{a−2k}` of the same summand. -/
def n73f_uA (Q : ℂ) (k : ℤ) : ℂ :=
  if 0 ≤ k then qPochhammerInf Q Q / 2 * (n73f_RA Q k 0 + n73f_RA Q k (1 - 2 * k))
  else qPochhammerInf Q Q * n73f_RA Q k 0 -
    qPochhammerInf Q Q / 2 * n73f_WA Q k (1 - 2 * k).toNat

/-! ### The formal double sums -/

variable {K : Type*} [Field K]

/-- The formal row sums `Σ_{a≥1} Σ_{b≥a+c} Q^{k(a−1)+ab}/(Q)_{a+b−1}`. -/
def n73f_Rf (k c : ℤ) : K⸨X⸩ :=
  ∑' p : ℕ × ℕ, ve_Zk k ((p.1 : ℤ) + 1) ((p.1 : ℤ) + 1 + c + p.2)

/-- The formal window sums `Σ_{a∈ℤ} Σ_{b=a}^{a+L−1} Q^{k(a−1)+ab}/(Q)_{a+b−1}`. -/
def n73f_Wf (k : ℤ) (L : ℕ) : K⸨X⸩ := ∑' a : ℤ, ∑ i ∈ range L, ve_Zk k a (a + i)

/-- The shift that makes the exponents of the rows `≥ (a − 1) + (b − a − c)`. -/
def n73f_Mr (k c : ℤ) : ℕ := ((k + c - 1) ^ 2 + |k|).toNat

lemma n73f_e_row (k c : ℤ) (p : ℕ × ℕ) :
    ((p.1 + p.2 : ℕ) : ℤ) ≤ k * ((p.1 : ℤ) + 1 - 1) + ((p.1 : ℤ) + 1) * ((p.1 : ℤ) + 1 + c + p.2)
      + n73f_Mr k c := by
  have hM : (k + c - 1) ^ 2 + |k| ≤ (n73f_Mr k c : ℤ) := by
    rw [n73f_Mr]; exact Int.self_le_toNat _
  have h1 : 0 ≤ (2 * ((p.1 : ℤ) + 1) + (k + c - 1)) ^ 2 + 3 * (k + c - 1) ^ 2 := by positivity
  have h2 : 0 ≤ (p.1 : ℤ) * p.2 := by positivity
  have h3 : -k ≤ |k| := neg_le_abs k
  set s := k + c - 1
  set A : ℤ := (p.1 : ℤ) + 1
  have e : 4 * (k * (A - 1) + A * (A + c + p.2) + n73f_Mr k c) - 4 * ((p.1 : ℤ) + p.2) =
      ((2 * A + s) ^ 2 + 3 * s ^ 2) + 4 * ((p.1 : ℤ) * p.2) +
        4 * ((n73f_Mr k c : ℤ) - (s ^ 2 + |k|)) + 4 * (|k| - k) + 4 := by
    simp only [s, A]; ring
  push_cast
  have : A + c + (p.2 : ℤ) = (p.1 : ℤ) + 1 + c + p.2 := by simp only [A]
  rw [← this]
  have hT : 0 ≤ ((2 * A + s) ^ 2 + 3 * s ^ 2) + 4 * ((p.1 : ℤ) * p.2) +
      4 * ((n73f_Mr k c : ℤ) - (s ^ 2 + |k|)) + 4 * (|k| - k) :=
    add_nonneg (add_nonneg (add_nonneg h1 (mul_nonneg (by norm_num) h2))
      (mul_nonneg (by norm_num) (sub_nonneg.2 hM))) (mul_nonneg (by norm_num)
      (sub_nonneg.2 (le_abs_self k)))
  generalize ((2 * A + s) ^ 2 + 3 * s ^ 2) + 4 * ((p.1 : ℤ) * p.2) +
      4 * ((n73f_Mr k c : ℤ) - (s ^ 2 + |k|)) + 4 * (|k| - k) = T at e hT
  generalize k * (A - 1) + A * (A + c + p.2) + (n73f_Mr k c : ℤ) = Z at e ⊢
  linarith

lemma n73f_summable_prod_shift {f : ℕ × ℕ → K⸨X⸩} (C : ℤ)
    (h : ∀ p, Valued.v (f p) ≤ exp (-((p.1 + p.2 : ℕ) : ℤ) + C)) : Summable f := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  have hfin : {p : ℕ × ℕ | ¬ ((D + C).toNat ≤ p.1 + p.2)}.Finite := by
    refine (Set.finite_Iio (D + C).toNat |>.prod (Set.finite_Iio (D + C).toNat)).subset
      fun p hp ↦ ?_
    simp only [Set.mem_ofPred_eq, not_le] at hp
    exact ⟨by simp; omega, by simp; omega⟩
  filter_upwards [hfin.eventually_cofinite_notMem] with p hp
  simp only [not_not] at hp
  exact (h p).trans (exp_le_exp.mpr (by omega))

lemma n73f_summable_row (k c : ℤ) :
    Summable (fun p : ℕ × ℕ ↦ ve_Zk (K := K) k ((p.1 : ℤ) + 1) ((p.1 : ℤ) + 1 + c + p.2)) := by
  refine n73f_summable_prod_shift (4 * n73f_Mr k c) fun p ↦ (ve_v_Zk _ _ _).trans ?_
  rw [exp_le_exp]
  have := n73f_e_row k c p
  have h0 : (0 : ℤ) ≤ ((p.1 + p.2 : ℕ) : ℤ) := by positivity
  linarith

lemma n73f_hasSum_rows (k c : ℤ) :
    HasSum (fun a : ℕ ↦ ∑' i : ℕ, ve_Zk (K := K) k ((a : ℤ) + 1) ((a : ℤ) + 1 + c + i))
      (n73f_Rf k c) :=
  (n73f_summable_row k c).hasSum.prod_fiberwise fun a ↦
    (ve_summable_row k a ((a : ℤ) + 1 + c)).hasSum

lemma n73f_row_ge (k c : ℤ) (a : ℕ) :
    (∑' b : ℤ, if (a : ℤ) + 1 + c ≤ b then ve_Zk (K := K) k ((a : ℤ) + 1) b else 0) =
      ∑' i : ℕ, ve_Zk k ((a : ℤ) + 1) ((a : ℤ) + 1 + c + i) :=
  ve_tsum_ge k a _

/-- The double sums of Theorem 94 (b) as row and window sums. -/
lemma n73f_Df_eq (k : ℤ) :
    (n73f_Df k : K⸨X⸩) = if 0 ≤ k then ve_E / 2 * (n73f_Rf k 0 + n73f_Rf k (1 - 2 * k))
      else ve_E * n73f_Rf k 0 - ve_E / 2 * n73f_Wf k (1 - 2 * k).toNat := by
  have r0 := n73f_hasSum_rows (K := K) k 0
  rw [n73f_Df]
  split_ifs with hk
  · have r1 := n73f_hasSum_rows (K := K) k (1 - 2 * k)
    congr 1
    have e : ∀ a : ℕ,
        ((∑' b : ℤ, if (a : ℤ) + 1 ≤ b then ve_Zk (K := K) k ((a : ℤ) + 1) b else 0) +
          ∑' b : ℤ, if (a : ℤ) + 1 + 1 - 2 * k ≤ b then ve_Zk k ((a : ℤ) + 1) b else 0) =
        (∑' i : ℕ, ve_Zk k ((a : ℤ) + 1) ((a : ℤ) + 1 + 0 + i)) +
          ∑' i : ℕ, ve_Zk k ((a : ℤ) + 1) ((a : ℤ) + 1 + (1 - 2 * k) + i) := by
      intro a
      rw [← n73f_row_ge, ← n73f_row_ge, add_zero,
        show (a : ℤ) + 1 + 1 - 2 * k = (a : ℤ) + 1 + (1 - 2 * k) by ring]
    simp only [e]
    exact (r0.add r1).tsum_eq
  · congr 2
    have e : ∀ a : ℕ,
        (∑' b : ℤ, if (a : ℤ) + 1 ≤ b then ve_Zk (K := K) k ((a : ℤ) + 1) b else 0) =
        ∑' i : ℕ, ve_Zk k ((a : ℤ) + 1) ((a : ℤ) + 1 + 0 + i) := by
      intro a
      rw [← n73f_row_ge]; simp only [add_zero]
    simp only [e]
    exact r0.tsum_eq

/-! ### Evaluation -/

/-- `x = X`, the variable (`= pp`). -/
abbrev n73f_x : ℂ⸨X⸩ := HahnSeries.single 1 1

lemma n73f_pp_eq : (pp : ℂ⸨X⸩) = n73f_x := rfl

/-- The bound for one summand. -/
def n73f_bZ (r : ℝ) (M : ℕ) (k a b : ℤ) : ℝ :=
  if 0 ≤ a + b - 1 then
    r ^ (k * (a - 1) + a * b + M).toNat * ∏ i ∈ range (a + b - 1).toNat, (1 - r ^ (i + 1))⁻¹
  else 0

lemma n73f_ve_ip_expand (n : ℕ) :
    (((ve_Q : ℂ⸨X⸩); ve_Q)_n)⁻¹ = expandL 4 (((n73f_x; n73f_x)_n)⁻¹) := by
  rw [map_inv₀]
  congr 1
  simp only [qPochhammer, map_prod, map_sub, map_one, map_mul, map_pow, expandL_X]
  rfl

lemma n73f_lev_Zk {t : ℂ} (ht : t ≠ 0) (hQ : ‖t ^ 4‖ < 1) (M : ℕ) (k a b : ℤ)
    (he : 0 ≤ a + b - 1 → 0 ≤ k * (a - 1) + a * b + M) :
    LEv (n73f_x ^ (4 * M) * ve_Zk k a b) t (t ^ (4 * M) * n73f_zA (t ^ 4) k a b)
      (n73f_bZ ‖t ^ 4‖ M k a b) := by
  unfold ve_Zk ve_ip n73f_zA n73f_ipA n73f_bZ
  split_ifs with hn
  · set N := (k * (a - 1) + a * b + M).toNat with hN
    have hNe : (N : ℤ) = k * (a - 1) + a * b + M := Int.toNat_of_nonneg (he hn)
    have hx : n73f_x ^ (4 * M) * ve_Q ^ (k * (a - 1) + a * b) = n73f_x ^ (4 * N) := by
      have hx0 : n73f_x ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
      rw [ve_Q_zpow, n73f_pp_eq, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hx0]
      congr 1; push_cast; rw [hNe]; ring
    rw [← mul_assoc, hx, n73f_ve_ip_expand]
    have h1 := LEv.X_pow t (4 * N)
    have h2 : LEv (expandL 4 (((n73f_x; n73f_x)_((a + b - 1).toNat))⁻¹)) t
        (((t ^ 4; t ^ 4)_((a + b - 1).toNat))⁻¹)
        (∏ i ∈ range (a + b - 1).toNat, (1 - ‖t ^ 4‖ ^ (i + 1))⁻¹) :=
      LEv.expandL_iff.mpr (LEv.inv_qPochhammer hQ _)
    have h := h1.mul h2
    have ev : t ^ (4 * N) = t ^ (4 * M) * (t ^ 4) ^ (k * (a - 1) + a * b) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ ht]
      congr 1; push_cast; rw [hNe]; ring
    have bd : ‖t‖ ^ (4 * N) = ‖t ^ 4‖ ^ N := by rw [norm_pow, pow_mul]
    rw [ev, bd] at h
    convert h using 1; ring
  · simp only [mul_zero]
    have := LEv.C (0 : ℂ) t
    simpa using this

/-- **Sums**: a summable family whose shifted terms evaluate with summable bounds. -/
lemma n73f_levZ_tsum {ι : Type*} {F : ι → ℂ⸨X⸩} {v : ι → ℂ} {B : ι → ℝ} {t : ℂ} (m : ℕ)
    (hF : Summable F) (h : ∀ i, LEv (n73f_x ^ m * F i) t (t ^ m * v i) (B i))
    (hB : Summable B) (ht : t ≠ 0) :
    LEvZ (∑' i, F i) t (∑' i, v i) ∧ HasSum v (∑' i, v i) ∧ Summable (fun i ↦ ‖v i‖) := by
  have hs := hF.hasSum.mul_left (n73f_x ^ m)
  obtain ⟨h1, h2, h3⟩ := LEv.hasSum hs h hB
  have htm : t ^ m ≠ 0 := pow_ne_zero _ ht
  have hv : Summable v := by
    have := h2.summable.mul_left (t ^ m)⁻¹
    simpa [← mul_assoc, inv_mul_cancel₀ htm] using this
  have e : ∑' i, t ^ m * v i = t ^ m * ∑' i, v i := tsum_mul_left
  refine ⟨⟨m, _, by rw [← e]; exact h1⟩, hv.hasSum, ?_⟩
  have := h3.mul_left ‖(t ^ m)⁻¹‖
  refine this.congr fun i ↦ ?_
  rw [← norm_mul, ← mul_assoc, inv_mul_cancel₀ htm, one_mul]

/-- `Π_{i<n} (1 − r^{i+1})⁻¹ ≤ exp(1/(1 − r)²)` for `0 ≤ r < 1`. -/
lemma n73f_prod_inv_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (n : ℕ) :
    ∏ i ∈ range n, (1 - r ^ (i + 1))⁻¹ ≤ Real.exp (1 / (1 - r) ^ 2) := by
  have h1r : 0 < 1 - r := by linarith
  have hfac : ∀ i : ℕ, (1 - r ^ (i + 1))⁻¹ ≤ Real.exp (r ^ i / (1 - r)) := by
    intro i
    have hy : r ^ (i + 1) ≤ r := pow_le_of_le_one hr0 hr.le (by omega)
    have hy0 : 0 ≤ r ^ (i + 1) := by positivity
    have hpos : 0 < 1 - r ^ (i + 1) := by linarith
    have e : (1 - r ^ (i + 1))⁻¹ = 1 + r ^ (i + 1) / (1 - r ^ (i + 1)) := by
      field_simp; ring
    rw [e]
    refine (Real.add_one_le_exp _ |>.trans' (by linarith)).trans (Real.exp_le_exp.mpr ?_)
    rw [div_le_div_iff₀ hpos h1r]
    have key : r * (1 - r) ≤ 1 - r ^ (i + 1) := by nlinarith
    calc r ^ (i + 1) * (1 - r) = r ^ i * (r * (1 - r)) := by ring
      _ ≤ r ^ i * (1 - r ^ (i + 1)) := mul_le_mul_of_nonneg_left key (by positivity)
  calc ∏ i ∈ range n, (1 - r ^ (i + 1))⁻¹ ≤ ∏ i ∈ range n, Real.exp (r ^ i / (1 - r)) :=
        prod_le_prod₀ (fun i _ ↦ by
          have : r ^ (i + 1) < 1 := pow_lt_one₀ hr0 hr (by omega)
          exact inv_nonneg.2 (by linarith)) fun i _ ↦ hfac i
    _ = Real.exp (∑ i ∈ range n, r ^ i / (1 - r)) := (Real.exp_sum _ _).symm
    _ ≤ _ := by
        refine Real.exp_le_exp.mpr ?_
        rw [← sum_div, div_le_div_iff₀ h1r (by positivity), sq, ← mul_assoc]
        have hg := geom_sum_mul_neg r n
        have : (∑ i ∈ range n, r ^ i) * (1 - r) ≤ 1 := by
          rw [hg]; have : 0 ≤ r ^ n := by positivity
          linarith
        nlinarith

lemma n73f_bZ_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (M : ℕ) (k a b : ℤ) (D : ℕ)
    (hD : (D : ℤ) ≤ k * (a - 1) + a * b + M) :
    n73f_bZ r M k a b ≤ Real.exp (1 / (1 - r) ^ 2) * r ^ D := by
  unfold n73f_bZ
  split_ifs
  · rw [mul_comm]
    exact mul_le_mul (n73f_prod_inv_le hr0 hr _) (pow_le_pow_of_le_one hr0 hr.le (by omega))
      (by positivity) (by positivity)
  · positivity

lemma n73f_bZ_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (M : ℕ) (k a b : ℤ) :
    0 ≤ n73f_bZ r M k a b := by
  unfold n73f_bZ
  split_ifs
  · exact mul_nonneg (by positivity) (prod_nonneg fun i _ ↦ inv_nonneg.2 (by
      have : r ^ (i + 1) < 1 := pow_lt_one₀ hr0 hr (by omega)
      linarith))
  · exact le_rfl

/-- **The rows evaluate.** -/
lemma n73f_lev_Rf {t : ℂ} (ht : t ≠ 0) (hQ : ‖t ^ 4‖ < 1) (k c : ℤ) :
    LEvZ (n73f_Rf k c) t (n73f_RA (t ^ 4) k c) ∧
      Summable (fun p : ℕ × ℕ ↦
        ‖n73f_zA (t ^ 4) k ((p.1 : ℤ) + 1) ((p.1 : ℤ) + 1 + c + p.2)‖) := by
  set r := ‖t ^ 4‖
  have hr0 : 0 ≤ r := norm_nonneg _
  set M := n73f_Mr k c
  have he : ∀ p : ℕ × ℕ, ((p.1 + p.2 : ℕ) : ℤ) ≤
      k * ((p.1 : ℤ) + 1 - 1) + ((p.1 : ℤ) + 1) * ((p.1 : ℤ) + 1 + c + p.2) + M :=
    n73f_e_row k c
  have hB : Summable fun p : ℕ × ℕ ↦
      n73f_bZ r M k ((p.1 : ℤ) + 1) ((p.1 : ℤ) + 1 + c + p.2) := by
    have hg : Summable fun p : ℕ × ℕ ↦ Real.exp (1 / (1 - r) ^ 2) * r ^ (p.1 + p.2) := by
      refine Summable.mul_left _ ?_
      have hge := summable_geometric_of_lt_one hr0 hQ
      simp only [pow_add]
      exact hge.mul_of_nonneg hge (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    refine Summable.of_nonneg_of_le (fun p ↦ n73f_bZ_nonneg hr0 hQ _ _ _ _) (fun p ↦ ?_) hg
    exact n73f_bZ_le hr0 hQ M k _ _ _ (he p)
  have h := n73f_levZ_tsum (4 * M) (n73f_summable_row k c)
    (fun p ↦ n73f_lev_Zk ht hQ M k _ _ fun _ ↦ le_trans (by positivity) (he p)) hB ht
  exact ⟨h.1, h.2.2⟩

/-! ### The window sums -/

/-- The shift for the window sums. -/
def n73f_Mw (k : ℤ) (L : ℕ) : ℕ := (2 * k ^ 2 + 2 * (L : ℤ) ^ 2 + |k| + L).toNat

lemma n73f_e_win (k a : ℤ) {L i : ℕ} (hi : i < L) :
    a + L ≤ k * (a - 1) + a * (a + i) + n73f_Mw k L := by
  have hM : 2 * k ^ 2 + 2 * (L : ℤ) ^ 2 + |k| + L ≤ (n73f_Mw k L : ℤ) := by
    rw [n73f_Mw]; exact Int.self_le_toNat _
  set s : ℤ := k + i - 1
  have h1 : 0 ≤ (2 * a + s) ^ 2 + 3 * s ^ 2 := by positivity
  have h2 : 0 ≤ (k - ((i : ℤ) - 1)) ^ 2 := by positivity
  have h3 : ((i : ℤ) - 1) ^ 2 ≤ (L : ℤ) ^ 2 := sq_le_sq' (by omega) (by omega)
  have e : 4 * (k * (a - 1) + a * (a + i) + n73f_Mw k L) - 4 * (a + L) =
      ((2 * a + s) ^ 2 + 3 * s ^ 2) + 4 * (k - ((i : ℤ) - 1)) ^ 2 +
        8 * ((L : ℤ) ^ 2 - ((i : ℤ) - 1) ^ 2) +
        4 * ((n73f_Mw k L : ℤ) - (2 * k ^ 2 + 2 * (L : ℤ) ^ 2 + |k| + L)) + 4 * (|k| - k) := by
    simp only [s]; ring
  have hT : 0 ≤ ((2 * a + s) ^ 2 + 3 * s ^ 2) + 4 * (k - ((i : ℤ) - 1)) ^ 2 +
        8 * ((L : ℤ) ^ 2 - ((i : ℤ) - 1) ^ 2) +
        4 * ((n73f_Mw k L : ℤ) - (2 * k ^ 2 + 2 * (L : ℤ) ^ 2 + |k| + L)) + 4 * (|k| - k) :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg h1 (mul_nonneg (by norm_num) h2))
      (mul_nonneg (by norm_num) (sub_nonneg.2 h3))) (mul_nonneg (by norm_num) (sub_nonneg.2 hM)))
      (mul_nonneg (by norm_num) (sub_nonneg.2 (le_abs_self k)))
  generalize ((2 * a + s) ^ 2 + 3 * s ^ 2) + 4 * (k - ((i : ℤ) - 1)) ^ 2 +
        8 * ((L : ℤ) ^ 2 - ((i : ℤ) - 1) ^ 2) +
        4 * ((n73f_Mw k L : ℤ) - (2 * k ^ 2 + 2 * (L : ℤ) ^ 2 + |k| + L)) + 4 * (|k| - k) = T
    at e hT
  generalize k * (a - 1) + a * (a + i) + (n73f_Mw k L : ℤ) = Z at e ⊢
  linarith

lemma n73f_Zk_neg {k a b : ℤ} (h : a + b - 1 < 0) : ve_Zk (K := K) k a b = 0 := by
  simp only [ve_Zk, ve_ip, ite_eq_right (not_le.2 h), mul_zero]

lemma n73f_summable_win (k : ℤ) (L : ℕ) :
    Summable (fun a : ℤ ↦ ∑ i ∈ range L, ve_Zk (K := K) k a (a + i)) := by
  set F := fun a : ℤ ↦ ∑ i ∈ range L, ve_Zk (K := K) k a (a + i)
  have hinj : Function.Injective fun m : ℕ ↦ (m : ℤ) - L := fun x y h ↦ by simpa using h
  have hz : ∀ a ∉ Set.range (fun m : ℕ ↦ (m : ℤ) - L), F a = 0 := by
    intro a ha
    refine sum_eq_zero fun i hi ↦ n73f_Zk_neg ?_
    rw [mem_range] at hi
    by_contra h
    exact ha ⟨(a + L).toNat, by simp only; omega⟩
  rw [← hinj.summable_iff hz]
  refine LaurentSeries.summable_of_valuation_le (4 * n73f_Mw k L) fun m ↦ ?_
  refine Valuation.map_sum_le _ fun i hi ↦ (ve_v_Zk _ _ _).trans (exp_le_exp.mpr ?_)
  rw [mem_range] at hi
  have := n73f_e_win k ((m : ℤ) - L) hi
  linarith

/-- `bZ` vanishes off the support, and is bounded on it. -/
lemma n73f_bZ_le2 {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (M : ℕ) (k a b : ℤ) (D : ℕ)
    (hD : 0 ≤ a + b - 1 → (D : ℤ) ≤ k * (a - 1) + a * b + M) :
    n73f_bZ r M k a b ≤ Real.exp (1 / (1 - r) ^ 2) * r ^ D := by
  by_cases h : 0 ≤ a + b - 1
  · exact n73f_bZ_le hr0 hr M k a b D (hD h)
  · rw [n73f_bZ, ite_eq_right h]; positivity

lemma n73f_lev_sum {t : ℂ} {ι : Type*} (s : Finset ι) {F : ι → ℂ⸨X⸩} {v : ι → ℂ} {B : ι → ℝ}
    (h : ∀ i ∈ s, LEv (F i) t (v i) (B i)) :
    LEv (∑ i ∈ s, F i) t (∑ i ∈ s, v i) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LEv.C (0 : ℂ) t
  | insert j s hj ih =>
    rw [sum_insert hj, sum_insert hj, sum_insert hj]
    exact (h j (mem_insert_self j s)).add (ih fun i hi ↦ h i (mem_insert_of_mem hi))

/-- **The windows evaluate.** -/
lemma n73f_lev_Wf {t : ℂ} (ht : t ≠ 0) (hQ : ‖t ^ 4‖ < 1) (k : ℤ) (L : ℕ) :
    LEvZ (n73f_Wf k L) t (n73f_WA (t ^ 4) k L) := by
  set r := ‖t ^ 4‖
  have hr0 : 0 ≤ r := norm_nonneg _
  set M := n73f_Mw k L
  have hterm : ∀ a : ℤ, LEv (n73f_x ^ (4 * M) * ∑ i ∈ range L, ve_Zk k a (a + i)) t
      (t ^ (4 * M) * ∑ i ∈ range L, n73f_zA (t ^ 4) k a (a + i))
      (∑ i ∈ range L, n73f_bZ r M k a (a + i)) := by
    intro a
    rw [mul_sum, mul_sum]
    refine n73f_lev_sum _ fun i hi ↦ n73f_lev_Zk ht hQ M k _ _ fun h ↦ ?_
    rw [mem_range] at hi
    have := n73f_e_win k a hi
    omega
  set g : ℤ → ℝ := fun a ↦
    if -(L : ℤ) ≤ a then (L : ℝ) * (Real.exp (1 / (1 - r) ^ 2) * r ^ (a + L).toNat) else 0
  have hg : Summable g := by
    have hinj : Function.Injective fun m : ℕ ↦ (m : ℤ) - L := fun x y h ↦ by simpa using h
    have hz : ∀ a ∉ Set.range (fun m : ℕ ↦ (m : ℤ) - L), g a = 0 := by
      intro a ha
      simp only [g]
      rw [ite_eq_right]
      intro h; exact ha ⟨(a + L).toNat, by simp only; omega⟩
    rw [← hinj.summable_iff hz]
    refine ((summable_geometric_of_lt_one hr0 hQ).mul_left
      ((L : ℝ) * Real.exp (1 / (1 - r) ^ 2))).congr fun m ↦ ?_
    simp only [Function.comp_apply, g, show -(L : ℤ) ≤ (m : ℤ) - L by omega, ite_true,
      show ((m : ℤ) - L + L).toNat = m by omega]
    ring
  have hB : Summable fun a : ℤ ↦ ∑ i ∈ range L, n73f_bZ r M k a (a + i) := by
    refine Summable.of_nonneg_of_le (fun a ↦ sum_nonneg fun i _ ↦ n73f_bZ_nonneg hr0 hQ _ _ _ _)
      (fun a ↦ ?_) hg
    by_cases ha : -(L : ℤ) ≤ a
    · simp only [g, ha, ite_true]
      calc ∑ i ∈ range L, n73f_bZ r M k a (a + i) ≤
            ∑ _i ∈ range L, Real.exp (1 / (1 - r) ^ 2) * r ^ (a + L).toNat :=
          sum_le_sum fun i hi ↦ n73f_bZ_le2 hr0 hQ M k _ _ _ fun _ ↦ by
            rw [mem_range] at hi
            have := n73f_e_win k a hi; omega
        _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
    · simp only [g, ha, ite_false]
      refine le_of_eq (sum_eq_zero fun i hi ↦ ?_)
      rw [mem_range] at hi
      rw [n73f_bZ, ite_eq_right (by omega)]
  exact (n73f_levZ_tsum (4 * M) (n73f_summable_win k L) hterm hB ht).1

/-! ### `(Q;Q)∞` and the lattice values -/

lemma n73f_lev_E {t : ℂ} (hQ : ‖t ^ 4‖ < 1) :
    ∃ B, LEv (ve_E : ℂ⸨X⸩) t (qPochhammerInf (t ^ 4) (t ^ 4)) B := by
  have hx : IsTopologicallyNilpotent n73f_x :=
    isTopologicallyNilpotent_of_valuation_le v_single_one_le
  obtain ⟨B, hB⟩ := LEv.qPochhammerInf_C (c := (1 : ℂ)) (norm_one.le) hQ
  refine ⟨B, ?_⟩
  have e : (ve_E : ℂ⸨X⸩) = expandL 4 (qPochhammerInf (HahnSeries.C 1 * n73f_x) n73f_x) := by
    rw [expandL_qPochhammerInf _ hx, map_mul, expandL_C, expandL_X]
    simp [ve_E, ve_Q, n73f_pp_eq]
  rw [e]
  simpa using LEv.expandL_iff.mpr hB

lemma n73f_levZ_half {t : ℂ} {f : ℂ⸨X⸩} {v : ℂ} (h : LEvZ f t v) : LEvZ (f / 2) t (v / 2) := by
  have h2 : (2 : ℂ⸨X⸩)⁻¹ = HahnSeries.C (2⁻¹ : ℂ) := by
    rw [map_inv₀, map_ofNat]
  rw [div_eq_mul_inv, div_eq_mul_inv, h2]
  exact h.mul (LEvZ.C _ t)

/-- **The formal lattice values evaluate to `u_k`.** -/
theorem n73f_lev_Df {t : ℂ} (ht : t ≠ 0) (hQ : ‖t ^ 4‖ < 1) (k : ℤ) :
    LEvZ (n73f_Df k : ℂ⸨X⸩) t (n73f_uA (t ^ 4) k) := by
  obtain ⟨B, hE⟩ := n73f_lev_E hQ
  have hEZ := LEvZ.of_LEv hE
  rw [n73f_Df_eq, n73f_uA]
  split_ifs
  · exact (n73f_levZ_half hEZ).mul ((n73f_lev_Rf ht hQ k 0).1.add (n73f_lev_Rf ht hQ k _).1)
  · exact (hEZ.mul (n73f_lev_Rf ht hQ k 0).1).sub ((n73f_levZ_half hEZ).mul
      (n73f_lev_Wf ht hQ k _))

/-- **The lattice recursion** for `u_k = Ĝ(−Qᵏ)` on `0 < |Q| < 1`:
`u_k = 1 − Q^{k−1}u_{k−1} + Q^{k−2}u_{k−2}` for every `k ∈ ℤ`. -/
theorem n73f_uA_rec {Q : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (k : ℤ) :
    n73f_uA Q k = 1 - Q ^ (k - 1) * n73f_uA Q (k - 1) + Q ^ (k - 2) * n73f_uA Q (k - 2) := by
  set t : ℂ := Q ^ ((4 : ℂ)⁻¹)
  have ht4 : t ^ 4 = Q := Complex.cpow_ofNat_inv_pow Q 4
  have ht : t ≠ 0 := by rintro h; rw [h] at ht4; simp at ht4; exact hQ0 ht4.symm
  have hQ' : ‖t ^ 4‖ < 1 := by rwa [ht4]
  have hx : ∀ j : ℤ, LEvZ ((ve_Q : ℂ⸨X⸩) ^ j) t (Q ^ j) := by
    intro j
    have := LEvZ.zpow_X ht (4 * j)
    rw [ve_Q_zpow, n73f_pp_eq]
    convert this using 1
    rw [← ht4, ← zpow_natCast, ← zpow_mul]; push_cast; ring_nf
  have hrhs := ((LEvZ.one t).sub ((hx (k - 1)).mul (n73f_lev_Df ht hQ' (k - 1)))).add
    ((hx (k - 2)).mul (n73f_lev_Df ht hQ' (k - 2)))
  rw [← n73f_Df_rec (K := ℂ) (by norm_num) k, ht4] at hrhs
  have hl := n73f_lev_Df ht hQ' k
  rw [ht4] at hl
  exact hl.unique hrhs ht

end MockTheta.N73
