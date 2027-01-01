module

public import MockTheta.N55DP195
public import MockTheta.N55DP196
public import QSeries.Analytic.FalseThetaDual
import Mathlib.Tactic

/-!
# v191 Theorem 199: Rogers' false theta function at the roots of even order

`Ψ(q) = Σ_{m≥0} a_m(q)`, `a_m = (−1)^m q^{m(m+1)/2}/(−q; q)_m` (`N55.n55d_am`). For `‖q‖ < 1`,
`Ψ(q) = 1 − Σ_{j≥0} (−1)^j q^{j+1}(−q; q)_j` (`QSeries.Analytic.falseTheta_eq_dual` at `z = 1`;
the analytic form of Lemma P181 (a) of v185). At `q = ζe^{−t}`, `ζ` primitive of order `N = 2M`,
the tail `j ≥ NJ` is `O(t^{J−1/2})` by Lemma P195 (`N55.n55d_lemmaP195`), and the finite sum
at `q = ζ` is `2·Σ_{i<M} (−1)^i (−ζ; ζ)_i` by the telescoping identity
`1 − Σ_{i<n} (−1)^i q^{i+1}P(i) = 2·Σ_{i<n} (−1)^i P(i) + (−1)^n P(n)`, `P(i) = (−q; q)_i`.
-/

@[expose] public section

open Filter Topology Finset Complex QSeries.Analytic

noncomputable section

namespace MockTheta.N75

open MockTheta.N55

/-- Rogers' false theta function `Ψ(q) = Σ_{m≥0} (−1)^m q^{m(m+1)/2}/(−q; q)_m` over `ℂ`. -/
def n75_Psi (q : ℂ) : ℂ := ∑' m : ℕ, n55d_am q m

/-- The finite sums `S_J = 1 − Σ_{j<NJ} (−1)^j q^{j+1}(−q; q)_j` (with `L = NJ`). -/
def n75_S (q : ℂ) (L : ℕ) : ℂ :=
  1 - ∑ j ∈ range L, (-1) ^ j * q ^ (j + 1) * qPochhammer (-q) q j

lemma n75_am_eq (q : ℂ) (m : ℕ) : n55d_am q m = falseThetaTerm q 1 m := by
  simp [n55d_am, falseThetaTerm]

lemma n75_dual_eq (q : ℂ) (j : ℕ) :
    falseThetaDualTerm q 1 j = (-1) ^ j * q ^ (j + 1) * qPochhammer (-q) q j := by
  simp [falseThetaDualTerm]

/-- `Ψ(q) = 1 − Σ_{j≥0} (−1)^j q^{j+1}(−q; q)_j` for `‖q‖ < 1`. -/
lemma n75_Psi_dual {q : ℂ} (hq : ‖q‖ < 1) :
    n75_Psi q = 1 - ∑' j : ℕ, (-1) ^ j * q ^ (j + 1) * qPochhammer (-q) q j := by
  have h := falseTheta_eq_dual hq 1
  simp only [falseThetaF, falseThetaG, one_mul] at h
  simp_rw [n75_dual_eq] at h
  rw [n75_Psi]
  simp_rw [n75_am_eq]
  exact h

lemma n75_summable_am {q : ℂ} (hq : ‖q‖ < 1) : Summable (n55d_am q) := by
  exact (summable_falseThetaTerm hq 1).congr fun m ↦ (n75_am_eq q m).symm

lemma n75_summable_dual {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun j : ℕ ↦ (-1) ^ j * q ^ (j + 1) * qPochhammer (-q) q j := by
  exact (summable_falseThetaDualTerm hq 1).congr fun j ↦ n75_dual_eq q j

/-- The telescoping identity `1 − Σ_{i<n} (−1)^i q^{i+1}P(i) = 2·Σ_{i<n} (−1)^i P(i) +
(−1)^n P(n)`, `P(i) = (−q; q)_i`, in any commutative ring. -/
lemma n75_telescope {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    1 - ∑ i ∈ range n, (-1) ^ i * q ^ (i + 1) * qPochhammer (-q) q i =
      2 * ∑ i ∈ range n, (-1) ^ i * qPochhammer (-q) q i + (-1) ^ n * qPochhammer (-q) q n := by
  induction n with
  | zero => simp [qPochhammer]
  | succ n ih =>
    have hP : qPochhammer (-q) q (n + 1) = qPochhammer (-q) q n * (1 + q ^ (n + 1)) := by
      unfold qPochhammer; rw [prod_range_succ]; ring
    rw [sum_range_succ, sum_range_succ, hP]
    linear_combination ih

lemma n75_ps_norm_q {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (t : ℝ) :
    ‖ζ * cexp (-t)‖ = Real.exp (-t) := by
  rw [norm_mul, hζ.norm'_eq_one hN.ne', one_mul, Complex.norm_exp]
  simp

lemma n75_norm_q_lt {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {t : ℝ}
    (ht : 0 < t) : ‖ζ * cexp (-t)‖ < 1 := by
  rw [n75_ps_norm_q hN hζ]; exact Real.exp_lt_one_iff.2 (by linarith)

/-- The first statement of Theorem 199: `Ψ(ζe^{−t}) = S_J + O(t^{J−1/2})`. -/
theorem n75_thm199_tail {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (J : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖n75_Psi (ζ * cexp (-t)) - n75_S (ζ * cexp (-t)) (2 * M * J)‖ ≤
        C * t ^ ((J : ℝ) - 1 / 2) := by
  obtain ⟨C, hC⟩ := n55d_lemmaP195 hζ hM (2 * M * J)
  refine ⟨C, fun t ht ht1 ↦ ?_⟩
  set q := ζ * cexp (-t) with hqdef
  have hN : 0 < 2 * M := by omega
  have hq := n75_norm_q_lt hN hζ ht
  set G := 2 * M * J
  have hs := n75_summable_dual hq
  have hsplit := hs.sum_add_tsum_nat_add G
  have hdiff : n75_Psi q - n75_S q G =
      -∑' n : ℕ, (-1) ^ (n + G) * q ^ (n + G + 1) * qPochhammer (-q) q (n + G) := by
    rw [n75_Psi_dual hq, n75_S, ← hsplit]
    ring
  obtain ⟨hsum, hle⟩ := hC t ht ht1
  rw [hdiff, norm_neg]
  have hexp : (G : ℝ) / (2 * M : ℕ) - 1 / 2 = (J : ℝ) - 1 / 2 := by
    simp only [G]
    push_cast
    field_simp
  have hexp2 : (G : ℝ) / (2 * M) - 1 / 2 = (J : ℝ) - 1 / 2 := by
    rw [← hexp]; push_cast; ring
  rw [hexp2] at hle
  refine (tsum_of_norm_bounded hsum.hasSum fun n ↦ ?_).trans hle
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    hqdef, n75_ps_norm_q hN hζ, add_comm n G]
  gcongr
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.2
  push_cast
  nlinarith

/-- The value at `q = ζ`: `S_N(ζ) = 2·Σ_{i<M} (−1)^i P(i) = 1 − Σ_{j<M} (−1)^j ζ^{j+1} P(j)`. -/
lemma n75_S_zeta {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    n75_S ζ (2 * M) = 2 * ∑ i ∈ range M, (-1) ^ i * qPochhammer (-ζ) ζ i ∧
    1 - ∑ j ∈ range M, (-1) ^ j * ζ ^ (j + 1) * qPochhammer (-ζ) ζ j =
      2 * ∑ i ∈ range M, (-1) ^ i * qPochhammer (-ζ) ζ i := by
  have hz : ∀ g, M ≤ g → qPochhammer (-ζ) ζ g = 0 :=
    fun g hg ↦ (n55d_negPoch_zeta_eq_zero_iff hζ hM g).2 hg
  have hcut : ∀ f : ℕ → ℂ, ∑ i ∈ range (2 * M), f i * qPochhammer (-ζ) ζ i =
      ∑ i ∈ range M, f i * qPochhammer (-ζ) ζ i := by
    intro f
    rw [show 2 * M = M + M by ring, sum_range_add]
    simp [hz _ (Nat.le_add_right M _)]
  have h2 := n75_telescope ζ M
  rw [hz _ le_rfl, mul_zero, add_zero] at h2
  have h3 := hcut (fun i ↦ (-1) ^ i * ζ ^ (i + 1))
  exact ⟨by rw [n75_S, h3, ← h2], h2⟩

/-- `S_N(ζe^{−t}) → S_N(ζ)` as `t → 0+`. -/
lemma n75_S_tendsto (ζ : ℂ) (L : ℕ) :
    Tendsto (fun t : ℝ ↦ n75_S (ζ * cexp (-t)) L) (𝓝[>] 0) (𝓝 (n75_S ζ L)) := by
  have hc : Continuous fun t : ℝ ↦ n75_S (ζ * cexp (-t)) L := by
    unfold n75_S qPochhammer
    fun_prop
  have := hc.tendsto 0
  simp only [ofReal_zero, neg_zero, Complex.exp_zero, mul_one] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- The limit of Theorem 199: `Ψ(ζe^{−t}) → 2·Σ_{i<M} (−1)^i (−ζ; ζ)_i`. -/
theorem n75_thm199_limit {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    Tendsto (fun t : ℝ ↦ n75_Psi (ζ * cexp (-t))) (𝓝[>] 0)
      (𝓝 (2 * ∑ i ∈ range M, (-1) ^ i * qPochhammer (-ζ) ζ i)) := by
  obtain ⟨C, hC⟩ := n75_thm199_tail hζ hM 1
  rw [← (n75_S_zeta hζ hM).1]
  have hS := n75_S_tendsto ζ (2 * M)
  rw [mul_one] at hC
  have h0 : Tendsto (fun t : ℝ ↦ C * t ^ ((1 : ℕ) - 1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ t ^ ((1 : ℕ) - 1 / 2 : ℝ)) 0 :=
      Real.continuousAt_rpow_const 0 _ (Or.inr (by norm_num))
    have := (hc.tendsto.const_mul C).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [Real.zero_rpow (by norm_num), mul_zero] at this
  have hd : Tendsto (fun t : ℝ ↦ n75_Psi (ζ * cexp (-t)) - n75_S (ζ * cexp (-t)) (2 * M))
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h0
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo 0 1 :=
      Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hev] with t ht
    simpa using hC t ht.1 ht.2.le
  simpa using hd.add hS

end MockTheta.N75
