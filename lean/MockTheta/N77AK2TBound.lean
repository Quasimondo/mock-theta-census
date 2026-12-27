module

public import MockTheta.N77AE1Thm337
public import MockTheta.Z2V196
public import MockTheta.Theorem208
import Mathlib.Tactic

/-!
# A linear bound for Cohen's `T(n)` and the convergence of `L_{|T|}(s)`, `s ≥ 3`

`σ(−Q) = 𝒩⁻_{(0,1)}` and `σ*(Q²) = 𝒩⁻_{(2,1)}` (in `ℚ⟦s⟧`, `Q = s²`; v196 Corollary 57 (a),
v200 Theorem 211 and v198 Lemma P211: `MockTheta.ZS.Acal_neg_one`, `Acal_zero`, `theorem211`,
`ytG_cone`) are cone sums with coefficients `±1` over the points `(ν, n′)` with
`|8n′ + α| < |6ν + 1|`. The coefficient of `s^k` is a sum over points with `(6ν + 1)² ≤ 48k + 4`,
at most `384k + 82` of them (`n77_ak2_coeff_Nminus2_le`). Hence `|T(n)| ≤ 210|n|`
(`n77_ak2_T_le`) and `Σ_n |T(n)|/|n|^s` converges for `s ≥ 3` (`n77_ak2_LT_summable`), so the
`tsum` `n77_ae1_LT s` of `N77AE1Thm337` is the value of the Dirichlet series for `s ≥ 3`.
(The Andrews–Dyson–Hickerson Hecke sums give `O(√|n|)`; the linear bound suffices here.)
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

noncomputable section

namespace MockTheta.N77

open MockTheta.ZS

/-- `𝒩⁻_{(0,1)} = σ(−Q)` in `ℚ⟦s⟧`, `Q = s²`. -/
lemma n77_ak2_N0 : (Nminus2 0 : ℚ⟦X⟧) = sigmaQ (-X ^ 2) := by
  have h1 := (ytG_cone (K := ℚ)).2
  have h2 := theorem211 (K := ℚ) two_ne_zero 1
  rw [h2, show ((1 : ℕ) : ℤ) = 1 by rfl, Acal_neg_one] at h1
  have hX : (X : ℚ⟦X⟧) ^ 2 ≠ 0 := pow_ne_zero _ X_ne_zero
  refine (mul_left_cancel₀ hX ?_).symm
  rw [← h1]; ring

/-- `𝒩⁻_{(2,1)} = σ*(Q²)` in `ℚ⟦s⟧`, `Q = s²`. -/
lemma n77_ak2_N2 : (Nminus2 2 : ℚ⟦X⟧) = sigmaStar (X ^ 4) := by
  have h1 := (ytG_cone (K := ℚ)).1
  have h2 := theorem211 (K := ℚ) two_ne_zero 0
  rw [h2, show ((0 : ℕ) : ℤ) = 0 by rfl, neg_zero, Acal_zero] at h1
  rw [← h1]; ring

lemma n77_ak2_continuous_coeff (k : ℕ) : Continuous (coeff k : ℚ⟦X⟧ → ℚ) := by
  refine continuous_iff_continuousAt.2 fun g ↦ ?_
  have h := (PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const id (𝓝 g) g).1
    tendsto_id
  exact tendsto_const_nhds.congr' ((h k).mono fun x hx ↦ by simpa using hx.symm)

lemma n77_ak2_rescale_sigma : (sigmaQ (-X) : ℚ⟦X⟧) = rescale (-1 : ℚ) (sigmaQ X) := by
  rw [← zf_rescale_sigma (K := ℚ), ← RingHom.comp_apply, ← rescale_mul]; simp

lemma n77_ak2_coeff_sigmaQ (m : ℕ) :
    coeff (2 * m) (sigmaQ (-X ^ 2) : ℚ⟦X⟧) = (-1) ^ m * coeff m (sigmaQ (X : ℚ⟦X⟧)) := by
  rw [← zf_ex2_sigma, n77_ak2_rescale_sigma, ex2, coeff_expand, if_pos (dvd_mul_right 2 m),
    Nat.mul_div_cancel_left _ two_pos, coeff_rescale]

lemma n77_ak2_summable_sigmaStar (q : ℚ⟦X⟧) (hq : X ∣ q) :
    Summable (fun n : ℕ ↦ q ^ (n + 1) * (q ^ 2; q ^ 2)_n) :=
  summable_of_dvd fun n ↦ dvd_mul_of_dvd_left
    ((pow_dvd_pow _ (Nat.le_succ n)).trans (pow_dvd_pow_of_dvd hq _)) _

lemma n77_ak2_ex2_sigmaStar (q : ℚ⟦X⟧) (hq : X ∣ q) :
    ex2 (sigmaStar q) = sigmaStar (ex2 q) := by
  rw [sigmaStar, sigmaStar, map_mul, ← ((n77_ak2_summable_sigmaStar q hq).hasSum.map
    (ex2 (K := ℚ)) continuous_ex2).tsum_eq]
  congr 1
  · rw [map_neg, map_ofNat (ex2 (K := ℚ)) 2]
  · congr 1; funext n
    simp only [Function.comp_apply, map_mul, map_pow, map_qPochhammer]

lemma n77_ak2_coeff_sigmaStar (m : ℕ) :
    coeff (4 * m) (sigmaStar (X ^ 4) : ℚ⟦X⟧) = coeff m (sigmaStar (X : ℚ⟦X⟧)) := by
  have e : (X : ℚ⟦X⟧) ^ 4 = ex2 (ex2 X) := by simp; ring
  have e2 : (X : ℚ⟦X⟧) ∣ ex2 X := by simp
  rw [e, ← n77_ak2_ex2_sigmaStar _ e2, ← n77_ak2_ex2_sigmaStar _ dvd_rfl, ex2, coeff_expand,
    coeff_expand]
  rw [if_pos (show 2 ∣ 4 * m from ⟨2 * m, by ring⟩), if_pos (show 2 ∣ 4 * m / 2 from ⟨m, by omega⟩),
    show 4 * m / 2 / 2 = m by omega]

/-! ### Counting the points of the cone -/

lemma n77_ak2_abs_negOnePow (n : ℤ) : |(((n.negOnePow : ℤ) : ℚ))| = 1 := by
  rcases Int.even_or_odd n with h | h
  · simp [Int.negOnePow_even _ h]
  · simp [Int.negOnePow_odd _ h]

/-- The weight of the term of `𝒩⁻` at `p` (`0` outside the cone). -/
def n77_ak2_w (α : ℤ) (p : ℤ × ℤ) : ℚ :=
  if |8 * p.2 + α| ≤ |6 * p.1 + 1| then
    (if |8 * p.2 + α| < |6 * p.1 + 1| then 1 else (2⁻¹ : ℚ)) * (((p.1 + p.2).negOnePow : ℤ) : ℚ)
  else 0

lemma n77_ak2_coneT2_eq (α : ℤ) (p : ℤ × ℤ) :
    (coneT2 α p : ℚ⟦X⟧) = C (n77_ak2_w α p) * X ^ (coneE2 α p.1 p.2).toNat := by
  unfold coneT2 n77_ak2_w
  split_ifs <;> simp [map_mul]

lemma n77_ak2_abs_w_le (α : ℤ) (p : ℤ × ℤ) : |n77_ak2_w α p| ≤ 1 := by
  unfold n77_ak2_w
  split_ifs <;> simp [abs_mul]; norm_num

lemma n77_ak2_coeff_Nminus2 {α : ℤ} (hα : α = 0 ∨ α = 2) (k : ℕ) :
    HasSum (fun p : ℤ × ℤ ↦ if (coneE2 α p.1 p.2).toNat = k then n77_ak2_w α p else 0)
      (coeff k (Nminus2 α : ℚ⟦X⟧)) := by
  have hs : Summable (coneT2 (K := ℚ) α) := by
    rcases hα with rfl | rfl
    · exact (fold2 (K := ℚ) 1 le_rfl (hasSum_fam2 1 le_rfl)).1
    · exact (fold2 (K := ℚ) 0 (by norm_num) (hasSum_fam2 0 (by norm_num))).1
  have h := hs.hasSum.map (coeff (R := ℚ) k) (n77_ak2_continuous_coeff k)
  convert h using 1
  swap; · rfl
  funext p
  simp only [Function.comp_apply, n77_ak2_coneT2_eq, coeff_C_mul_X_pow]
  by_cases hk : (coneE2 α p.1 p.2).toNat = k
  · rw [if_pos hk, if_pos hk.symm]
  · rw [if_neg hk, if_neg (Ne.symm hk)]

/-- The points that contribute to the coefficient of `s^k` lie in a box of side `2√(48k+4)`. -/
lemma n77_ak2_mem_box {α : ℤ} {p : ℤ × ℤ} {k : ℕ} (hw : n77_ak2_w α p ≠ 0)
    (hk : (coneE2 α p.1 p.2).toNat = k) :
    p ∈ Icc (-(Nat.sqrt (48 * k + 4) : ℤ)) (Nat.sqrt (48 * k + 4)) ×ˢ
      Icc (-((Nat.sqrt (48 * k + 4) : ℤ) + |α|)) ((Nat.sqrt (48 * k + 4) : ℤ) + |α|) := by
  have hc : |8 * p.2 + α| ≤ |6 * p.1 + 1| := by
    by_contra h; exact hw (by simp [n77_ak2_w, h])
  have he : coneE2 α p.1 p.2 ≤ k := by rw [← hk]; exact Int.self_le_toNat _
  have h48 := coneE2_eq α p.1 p.2
  have hsq : (8 * p.2 + α) ^ 2 ≤ (6 * p.1 + 1) ^ 2 := sq_le_sq.2 hc
  have hY : ((6 * p.1 + 1).natAbs) ^ 2 ≤ 48 * k + 4 := by
    have : ((6 * p.1 + 1).natAbs : ℤ) ^ 2 ≤ 48 * k + 4 := by
      rw [Int.natAbs_sq]; nlinarith [sq_nonneg α, sq_nonneg (8 * p.2 + α)]
    exact_mod_cast this
  have hR0 : (6 * p.1 + 1).natAbs ≤ Nat.sqrt (48 * k + 4) := Nat.le_sqrt'.2 hY
  have hR : |6 * p.1 + 1| ≤ (Nat.sqrt (48 * k + 4) : ℤ) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast hR0
  have hX : |8 * p.2 + α| ≤ Nat.sqrt (48 * k + 4) := hc.trans hR
  rw [abs_le] at hR hX
  have hα := abs_le.1 (le_refl |α|)
  simp only [mem_product, mem_Icc]
  refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩

/-- `|[s^k]𝒩⁻_{(α,1)}| ≤ 384k + 82` for `α ∈ {0, 2}`. -/
theorem n77_ak2_coeff_Nminus2_le {α : ℤ} (hα : α = 0 ∨ α = 2) (k : ℕ) :
    |coeff k (Nminus2 α : ℚ⟦X⟧)| ≤ 384 * k + 82 := by
  set R : ℤ := ((Nat.sqrt (48 * k + 4) : ℕ) : ℤ) with hRdef
  set B := Icc (-R) R ×ˢ Icc (-(R + |α|)) (R + |α|)
  have h := n77_ak2_coeff_Nminus2 hα k
  have hα2 : |α| ≤ 2 := by rcases hα with rfl | rfl <;> simp
  rw [← h.tsum_eq, tsum_eq_sum (s := B) fun p hp ↦ by
    split_ifs with hk
    · by_contra hw; exact hp (n77_ak2_mem_box hw hk)
    · rfl]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∑ p ∈ B, |if (coneE2 α p.1 p.2).toNat = k then n77_ak2_w α p else 0| ≤
      ∑ p ∈ B, (1 : ℚ) := sum_le_sum fun p _ ↦ by
    split_ifs
    · exact n77_ak2_abs_w_le α p
    · simp
  refine h1.trans ?_
  rw [sum_const, nsmul_one, card_product, Int.card_Icc, Int.card_Icc]
  have hR0 : 0 ≤ R := by positivity
  have hRs : R ^ 2 ≤ 48 * k + 4 := by
    have := Nat.sqrt_le' (48 * k + 4)
    simp only [R]; exact_mod_cast this
  have ha0 := abs_nonneg α
  rw [show R + 1 - -R = 2 * R + 1 by ring, show R + |α| + 1 - -(R + |α|) = 2 * R + 2 * |α| + 1 by
    ring]
  have e1 : (((2 * R + 1).toNat : ℕ) : ℤ) = 2 * R + 1 := Int.toNat_of_nonneg (by omega)
  have e2 : (((2 * R + 2 * |α| + 1).toNat : ℕ) : ℤ) = 2 * R + 2 * |α| + 1 :=
    Int.toNat_of_nonneg (by omega)
  have e3 : (((2 * R + 1).toNat * (2 * R + 2 * |α| + 1).toNat : ℕ) : ℚ) =
      (((2 * R + 1) * (2 * R + 2 * |α| + 1) : ℤ) : ℚ) := by
    rw [Nat.cast_mul, ← Int.cast_natCast (R := ℚ) (2 * R + 1).toNat, e1,
      ← Int.cast_natCast (R := ℚ) (2 * R + 2 * |α| + 1).toNat, e2]; push_cast; ring
  rw [e3]
  have : ((2 * R + 1) * (2 * R + 2 * |α| + 1) : ℤ) ≤ 384 * k + 82 := by nlinarith
  exact_mod_cast this

/-! ### The bound for `T(n)` -/

/-- **`|T(n)| ≤ 210|n|`** for Cohen's `T(n)` (from the coefficients of `σ` and `σ*`). -/
theorem n77_ak2_T_le (n : ℤ) : |(N75.n75_q_T n : ℝ)| ≤ 210 * |(n : ℝ)| := by
  unfold N75.n75_q_T
  split_ifs with h24 hpos
  · set m := ((n - 1) / 24).toNat
    have hm : (24 * m : ℤ) = n - 1 := by simp only [m]; omega
    have h1 := n77_ak2_coeff_Nminus2_le (α := 0) (Or.inl rfl) (2 * m)
    rw [n77_ak2_N0, n77_ak2_coeff_sigmaQ, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul] at h1
    have h2 : |((coeff m (sigmaQ (X : ℚ⟦X⟧)) : ℚ) : ℝ)| ≤ 384 * (2 * m : ℕ) + 82 := by
      exact_mod_cast h1
    have hn : (24 * m : ℝ) = n - 1 := by exact_mod_cast hm
    rw [abs_of_pos (by exact_mod_cast hpos : (0 : ℝ) < n)]
    push_cast at h2
    have : (1 : ℝ) ≤ n := by exact_mod_cast hpos
    linarith
  · set m := ((1 - n) / 24).toNat
    have hm : (24 * m : ℤ) = 1 - n := by simp only [m]; omega
    have h1 := n77_ak2_coeff_Nminus2_le (α := 2) (Or.inr rfl) (4 * m)
    rw [n77_ak2_N2, n77_ak2_coeff_sigmaStar] at h1
    have h2 : |((coeff m (sigmaStar (X : ℚ⟦X⟧)) : ℚ) : ℝ)| ≤ 384 * (4 * m : ℕ) + 82 := by
      exact_mod_cast h1
    have hn : (24 * m : ℝ) = 1 - n := by exact_mod_cast hm
    have hneg : (n : ℝ) ≤ -1 := by
      have : n ≤ -1 := by omega
      exact_mod_cast this
    rw [abs_of_neg (by linarith : (n : ℝ) < 0)]
    push_cast at h2
    linarith
  · simp

/-- `Σ_n |T(n)|/|n|^s` converges for `s ≥ 3`, so `n77_ae1_LT s` is its value. -/
theorem n77_ak2_LT_summable {s : ℕ} (hs : 3 ≤ s) :
    Summable fun n : ℤ ↦ |(N75.n75_q_T n : ℝ)| / |(n : ℝ)| ^ s := by
  have h2 : Summable fun n : ℤ ↦ 210 * (1 / (n : ℝ) ^ 2) :=
    (Real.summable_one_div_int_pow.2 one_lt_two).mul_left _
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) h2
  rcases eq_or_ne n 0 with rfl | hn
  · simp [zero_pow (by omega : s ≠ 0)]
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
  have hpow : |(n : ℝ)| ^ 3 ≤ |(n : ℝ)| ^ s := pow_le_pow_right₀ hn1 hs
  have hsq : (n : ℝ) ^ 2 = |(n : ℝ)| ^ 2 := (sq_abs _).symm
  rw [hsq, div_le_iff₀ (by positivity)]
  calc |(N75.n75_q_T n : ℝ)| ≤ 210 * |(n : ℝ)| := n77_ak2_T_le n
    _ = 210 * (1 / |(n : ℝ)| ^ 2) * |(n : ℝ)| ^ 3 := by field_simp
    _ ≤ 210 * (1 / |(n : ℝ)| ^ 2) * |(n : ℝ)| ^ s := by gcongr

/-- `n77_ae1_LT s = Σ_n |T(n)|/|n|^s` as a convergent sum for `s ≥ 3`. -/
theorem n77_ak2_LT_hasSum {s : ℕ} (hs : 3 ≤ s) :
    HasSum (fun n : ℤ ↦ |(N75.n75_q_T n : ℝ)| / |(n : ℝ)| ^ s) (n77_ae1_LT s) :=
  (n77_ak2_LT_summable hs).hasSum

end MockTheta.N77
