module

public import MockTheta.N77V7Hecke
import Mathlib.Tactic

/-!
# The radial limits of `F₁(k, ℓ; ρ)` and `F₃(k, ℓ; ρ)` at `ρ → 1⁻`

For `1 ≤ ℓ ≤ k`: `Σ_r t₁(r) → 1` (`n77_v7_lim1`) and `Σ_r t₃(r) → −ℓ` (`n77_v7_lim3`) as
`ρ → 1⁻`. The inner alternating sums have nondecreasing terms with nondecreasing differences
(`QSeries.Analytic.alt_sum_convex`), so they are half their end terms up to the last difference;
the end terms give `Σ_r (ρ^{r²} − ρ^{(r+1)²})φ_ρ(r)` with `φ_ρ(r) → 1` (resp. `→ −ℓ`) at rate
`O((r + 1)(1 − ρ))` (`QSeries.Analytic.tendsto_tsum_sq_diff_mul`), and the rest is
`O(((1 − ρ)²(r + 1)² + (1 − ρ))ρ^{r²})` (`QSeries.Analytic.tendsto_tsum_gauss_err`).
-/

@[expose] public section

open Filter Topology Finset QSeries.Analytic

noncomputable section

namespace MockTheta.N77

/-! ## Powers of `ρ` and `ρ⁻¹` -/

lemma n77_v7_pow_inv {ρ : ℝ} (h0 : ρ ≠ 0) (a s : ℕ) : ρ ^ (a + s) * ρ⁻¹ ^ a = ρ ^ s := by
  rw [pow_add, mul_comm (ρ ^ a), mul_assoc, ← mul_pow, mul_inv_cancel₀ h0, one_pow, mul_one]

/-- `0 ≤ ρ⁻^{a+D} − ρ⁻^a ≤ ρ⁻^{a+D}·D(1 − ρ)` for `0 < ρ ≤ 1`. -/
lemma n77_v7_inv_diff {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) (a D : ℕ) :
    0 ≤ ρ⁻¹ ^ (a + D) - ρ⁻¹ ^ a ∧
      ρ⁻¹ ^ (a + D) - ρ⁻¹ ^ a ≤ ρ⁻¹ ^ (a + D) * (D * (1 - ρ)) := by
  have hX : 1 ≤ ρ⁻¹ := one_le_inv₀ h0 |>.2 h1
  have he : ρ⁻¹ ^ a = ρ⁻¹ ^ (a + D) * ρ ^ D := by
    rw [pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ h0.ne', one_pow, mul_one]
  have hb := one_sub_pow_le h0.le D
  have hD : ρ ^ D ≤ 1 := pow_le_one₀ h0.le h1
  have hp : 0 < ρ⁻¹ ^ (a + D) := by positivity
  rw [he]
  constructor <;> nlinarith

/-! ## `F₁` -/

/-- The weight `φ_ρ(r) = (ρ^{ℓr} + ρ^{(2k+1−ℓ)r})/2`. -/
def n77_v7_phi1 (k ℓ : ℕ) (ρ : ℝ) (r : ℕ) : ℝ := (ρ ^ (ℓ * r) + ρ ^ ((2 * k + 1 - ℓ) * r)) / 2

lemma n77_v7_phi1_le {k ℓ : ℕ} (h2 : ℓ ≤ k) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (r : ℕ) :
    |n77_v7_phi1 k ℓ ρ r - 1| ≤ (2 * k + 1) * ((r : ℝ) + 1) * (1 - ρ) := by
  have a1 := one_sub_pow_le h0.le (ℓ * r)
  have a2 := one_sub_pow_le h0.le ((2 * k + 1 - ℓ) * r)
  have b1 : ρ ^ (ℓ * r) ≤ 1 := pow_le_one₀ h0.le h1.le
  have b2 : ρ ^ ((2 * k + 1 - ℓ) * r) ≤ 1 := pow_le_one₀ h0.le h1.le
  have c1 : ((ℓ * r : ℕ) : ℝ) ≤ (2 * k + 1) * ((r : ℝ) + 1) := by
    push_cast
    have : (ℓ : ℝ) ≤ 2 * k + 1 := by exact_mod_cast (by omega : ℓ ≤ 2 * k + 1)
    nlinarith [(r.cast_nonneg : (0 : ℝ) ≤ r)]
  have c2 : (((2 * k + 1 - ℓ) * r : ℕ) : ℝ) ≤ (2 * k + 1) * ((r : ℝ) + 1) := by
    have : (2 * k + 1 - ℓ) * r ≤ (2 * k + 1) * (r + 1) := by
      calc (2 * k + 1 - ℓ) * r ≤ (2 * k + 1) * r := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ r)
    exact_mod_cast this
  have hρ : 0 ≤ 1 - ρ := by linarith
  rw [n77_v7_phi1, abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right c1 hρ, mul_le_mul_of_nonneg_right c2 hρ]

/-- The step `E₊(r) = E₊(r − 1) + D` with `D ≤ (2k + 1)r`. -/
lemma n77_v7_Ep_pred (k ℓ r : ℕ) : ∃ D, n77_v7_Ep k ℓ r = n77_v7_Ep k ℓ (r - 1) + D ∧
    D ≤ (2 * k + 1) * r := by
  rcases r with _ | s
  · exact ⟨0, by simp, by simp⟩
  · refine ⟨(2 * k + 1) * s + (2 * k + 1 - ℓ), by simpa using n77_v7_Ep_succ k ℓ s, ?_⟩
    have : (2 * k + 1) * (s + 1) = (2 * k + 1) * s + (2 * k + 1) := by ring
    omega

/-- The step `E₋(r) = E₋(r − 1) + D` with `D ≤ (2k + 1)r`. -/
lemma n77_v7_Em_pred {k ℓ : ℕ} (h2 : ℓ ≤ k) (r : ℕ) : ∃ D, n77_v7_Em k ℓ r =
    n77_v7_Em k ℓ (r - 1) + D ∧ D ≤ (2 * k + 1) * r := by
  rcases r with _ | s
  · exact ⟨0, by simp, by simp⟩
  · refine ⟨(2 * k + 1) * s + ℓ, by simpa using n77_v7_Em_succ k ℓ s, ?_⟩
    have : (2 * k + 1) * (s + 1) = (2 * k + 1) * s + (2 * k + 1) := by ring
    omega

/-- `ρ^{A(r)}(ρ⁻^{E(r)} − ρ⁻^{E(r−1)}) ≤ (2k + 1)r(1 − ρ)ρ^{r²}` when `A(r) = E(r) + s`,
`s ≥ r²`. -/
lemma n77_v7_step_le {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (A E E' D s k r : ℕ)
    (hA : A = E + s) (hs : r ^ 2 ≤ s) (hE : E = E' + D) (hD : D ≤ (2 * k + 1) * r) :
    0 ≤ ρ ^ A * (ρ⁻¹ ^ E - ρ⁻¹ ^ E') ∧
      ρ ^ A * (ρ⁻¹ ^ E - ρ⁻¹ ^ E') ≤ (2 * k + 1) * r * (1 - ρ) * ρ ^ (r ^ 2) := by
  obtain ⟨d0, d1⟩ := n77_v7_inv_diff h0 h1.le E' D
  rw [← hE] at d0 d1
  have hp : 0 ≤ ρ ^ A := by positivity
  refine ⟨mul_nonneg hp d0, ?_⟩
  have e1 : ρ ^ A * ρ⁻¹ ^ E = ρ ^ s := by rw [hA, n77_v7_pow_inv h0.ne']
  have hss : ρ ^ s ≤ ρ ^ (r ^ 2) := pow_le_pow_of_le_one h0.le h1.le hs
  have hD' : (D : ℝ) ≤ (2 * k + 1) * r := by exact_mod_cast hD
  calc ρ ^ A * (ρ⁻¹ ^ E - ρ⁻¹ ^ E') ≤ ρ ^ A * (ρ⁻¹ ^ E * (D * (1 - ρ))) :=
        mul_le_mul_of_nonneg_left d1 hp
    _ = ρ ^ s * (D * (1 - ρ)) := by rw [← mul_assoc, e1]
    _ ≤ ρ ^ (r ^ 2) * ((2 * k + 1) * r * (1 - ρ)) := by
        apply mul_le_mul hss _ (by nlinarith) (by positivity)
        nlinarith
    _ = _ := by ring

/-- The error of the end-term approximation of `t₁(r)`. -/
lemma n77_v7_t1_err {k ℓ : ℕ} (h2 : ℓ ≤ k) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (r : ℕ) :
    |n77_v7_t1 k ℓ ρ r - (ρ ^ (r ^ 2) - ρ ^ ((r + 1) ^ 2)) * n77_v7_phi1 k ℓ ρ r| ≤
      2 * (2 * k + 1) * ((1 - ρ) ^ 2 * ((r : ℝ) + 1) ^ 2 + (1 - ρ)) * ρ ^ (r ^ 2) := by
  set X := ρ⁻¹ with hXdef
  have hX : 1 ≤ X := one_le_inv₀ h0 |>.2 h1.le
  have cp := convex_seq_pow hX (n77_v7_Ep k ℓ) (fun i ↦ (2 * k + 1) * i + (2 * k + 1 - ℓ))
    (n77_v7_Ep_succ k ℓ) (fun a b h ↦ by dsimp only; gcongr)
  have cm := convex_seq_pow hX (n77_v7_Em k ℓ) (fun i ↦ (2 * k + 1) * i + ℓ)
    (n77_v7_Em_succ k ℓ) (fun a b h ↦ by dsimp only; gcongr)
  have ap := abs_alt_sum_convex_le (fun i ↦ X ^ n77_v7_Ep k ℓ i) cp.1 cp.2 r
  have am := abs_alt_sum_convex_le (fun i ↦ X ^ n77_v7_Em k ℓ i) cm.1 cm.2 r
  have hp0 : n77_v7_Ep k ℓ 0 = 0 := by simp [n77_v7_Ep]
  have hm0 : n77_v7_Em k ℓ 0 = 0 := by simp [n77_v7_Em]
  simp only [hp0, hm0, pow_zero] at ap am
  set Sp := ∑ i ∈ range (r + 1), (-1) ^ i * X ^ n77_v7_Ep k ℓ i
  set Sm := ∑ i ∈ range (r + 1), (-1) ^ i * X ^ n77_v7_Em k ℓ i
  set δp := 2 * Sp - 1 - (-1) ^ r * X ^ n77_v7_Ep k ℓ r
  set δm := 2 * Sm - 1 - (-1) ^ r * X ^ n77_v7_Em k ℓ r
  -- the end terms
  have hAp : ρ ^ n77_v7_A k r * X ^ n77_v7_Ep k ℓ r = ρ ^ (r ^ 2) * ρ ^ (ℓ * r) := by
    rw [n77_v7_A_Ep h2, n77_v7_pow_inv h0.ne', pow_add]
  have hAm : ρ ^ n77_v7_A k r * X ^ n77_v7_Em k ℓ r =
      ρ ^ (r ^ 2) * ρ ^ ((2 * k + 1 - ℓ) * r) := by
    rw [n77_v7_A_Em h2, n77_v7_pow_inv h0.ne', pow_add]
  have hd : ρ ^ (r ^ 2) - ρ ^ ((r + 1) ^ 2) = ρ ^ (r ^ 2) * (1 - ρ ^ (2 * r + 1)) := by
    rw [show (r + 1) ^ 2 = r ^ 2 + (2 * r + 1) by ring, pow_add]; ring
  have hI : n77_v7_I1 k ℓ ρ r = ((-1) ^ r * (X ^ n77_v7_Ep k ℓ r + X ^ n77_v7_Em k ℓ r) +
      δp + δm) / 2 := by
    simp only [n77_v7_I1, δp, δm, Sp, Sm, X]; ring
  have hsq : ((-1 : ℝ) ^ r) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have hdiff : n77_v7_t1 k ℓ ρ r - (ρ ^ (r ^ 2) - ρ ^ ((r + 1) ^ 2)) * n77_v7_phi1 k ℓ ρ r =
      (-1) ^ r * ρ ^ n77_v7_A k r * (1 - ρ ^ (2 * r + 1)) * ((δp + δm) / 2) := by
    rw [n77_v7_t1, hI, hd, n77_v7_phi1]
    have e : (-1) ^ r * ρ ^ n77_v7_A k r * (1 - ρ ^ (2 * r + 1)) *
        (((-1) ^ r * (X ^ n77_v7_Ep k ℓ r + X ^ n77_v7_Em k ℓ r) + δp + δm) / 2) =
        ((-1 : ℝ) ^ r) ^ 2 * (1 - ρ ^ (2 * r + 1)) *
          (ρ ^ n77_v7_A k r * X ^ n77_v7_Ep k ℓ r + ρ ^ n77_v7_A k r * X ^ n77_v7_Em k ℓ r) / 2 +
        (-1) ^ r * ρ ^ n77_v7_A k r * (1 - ρ ^ (2 * r + 1)) * ((δp + δm) / 2) := by ring
    rw [e, hsq, hAp, hAm]; ring
  rw [hdiff]
  -- the bounds
  obtain ⟨Dp, hEp, hDp⟩ := n77_v7_Ep_pred k ℓ r
  obtain ⟨Dm, hEm, hDm⟩ := n77_v7_Em_pred h2 r
  obtain ⟨bp0, bp⟩ :=
    n77_v7_step_le h0 h1 _ _ _ _ _ k r (n77_v7_A_Ep h2 r) (by nlinarith) hEp hDp
  obtain ⟨bm0, bm⟩ :=
    n77_v7_step_le h0 h1 _ _ _ _ _ k r (n77_v7_A_Em h2 r) (by nlinarith) hEm hDm
  have hw0 : 0 ≤ 1 - ρ ^ (2 * r + 1) := by linarith [pow_le_one₀ (n := 2 * r + 1) h0.le h1.le]
  have hw1 := one_sub_pow_le h0.le (2 * r + 1)
  have hA0 : 0 < ρ ^ n77_v7_A k r := by positivity
  have hδ : |δp + δm| ≤ (X ^ n77_v7_Ep k ℓ r - X ^ n77_v7_Ep k ℓ (r - 1)) +
      (X ^ n77_v7_Em k ℓ r - X ^ n77_v7_Em k ℓ (r - 1)) :=
    (abs_add_le _ _).trans (add_le_add ap am)
  have hρ : 0 ≤ 1 - ρ := by linarith
  have hr : (0 : ℝ) ≤ r := r.cast_nonneg
  have hpr : 0 ≤ ρ ^ (r ^ 2) := by positivity
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hA0,
    abs_of_nonneg hw0, abs_div, abs_two]
  set K : ℝ := 2 * k + 1
  have hK : 0 < K := by positivity
  have hP : 0 ≤ (1 - ρ) ^ 2 * ρ ^ (r ^ 2) := by positivity
  have hr2 : (2 * (r : ℝ) + 1) * r ≤ 2 * ((r : ℝ) + 1) ^ 2 := by nlinarith
  calc ρ ^ n77_v7_A k r * (1 - ρ ^ (2 * r + 1)) * (|δp + δm| / 2) ≤
        (1 - ρ ^ (2 * r + 1)) * (ρ ^ n77_v7_A k r * (X ^ n77_v7_Ep k ℓ r -
          X ^ n77_v7_Ep k ℓ (r - 1)) + ρ ^ n77_v7_A k r * (X ^ n77_v7_Em k ℓ r -
          X ^ n77_v7_Em k ℓ (r - 1))) / 2 := by
        have := mul_le_mul_of_nonneg_left hδ (mul_nonneg hA0.le hw0)
        have e : (1 - ρ ^ (2 * r + 1)) * (ρ ^ n77_v7_A k r * (X ^ n77_v7_Ep k ℓ r -
            X ^ n77_v7_Ep k ℓ (r - 1)) + ρ ^ n77_v7_A k r * (X ^ n77_v7_Em k ℓ r -
            X ^ n77_v7_Em k ℓ (r - 1))) / 2 = ρ ^ n77_v7_A k r * (1 - ρ ^ (2 * r + 1)) *
            ((X ^ n77_v7_Ep k ℓ r - X ^ n77_v7_Ep k ℓ (r - 1)) +
            (X ^ n77_v7_Em k ℓ r - X ^ n77_v7_Em k ℓ (r - 1))) / 2 := by ring
        rw [e, mul_div_assoc']
        exact div_le_div_of_nonneg_right this zero_le_two
    _ ≤ ((2 * r + 1 : ℕ) * (1 - ρ)) * (K * r * (1 - ρ) * ρ ^ (r ^ 2) +
          K * r * (1 - ρ) * ρ ^ (r ^ 2)) / 2 := by
        gcongr
    _ = K * ((2 * (r : ℝ) + 1) * r) * ((1 - ρ) ^ 2 * ρ ^ (r ^ 2)) := by push_cast; ring
    _ ≤ K * (2 * ((r : ℝ) + 1) ^ 2) * ((1 - ρ) ^ 2 * ρ ^ (r ^ 2)) := by gcongr
    _ ≤ 2 * K * ((1 - ρ) ^ 2 * ((r : ℝ) + 1) ^ 2 + (1 - ρ)) * ρ ^ (r ^ 2) := by
        have : 0 ≤ 2 * K * (1 - ρ) * ρ ^ (r ^ 2) := by positivity
        have e : 2 * K * ((1 - ρ) ^ 2 * ((r : ℝ) + 1) ^ 2 + (1 - ρ)) * ρ ^ (r ^ 2) =
            K * (2 * ((r : ℝ) + 1) ^ 2) * ((1 - ρ) ^ 2 * ρ ^ (r ^ 2)) +
              2 * K * (1 - ρ) * ρ ^ (r ^ 2) := by ring
        rw [e]; linarith

/-- **The radial limit of `F₁(k, ℓ; ρ)` at `ρ = 1`**: `Σ_r t₁(r) → 1`. -/
theorem n77_v7_lim1 {k ℓ : ℕ} (h2 : ℓ ≤ k) :
    Tendsto (fun ρ ↦ ∑' r, n77_v7_t1 k ℓ ρ r) (𝓝[<] 1) (𝓝 1) := by
  set e : ℝ → ℕ → ℝ := fun ρ r ↦
    n77_v7_t1 k ℓ ρ r - (ρ ^ (r ^ 2) - ρ ^ ((r + 1) ^ 2)) * n77_v7_phi1 k ℓ ρ r
  obtain ⟨hes, hel⟩ := tendsto_tsum_gauss_err e _ fun ρ h0 h1 r ↦ n77_v7_t1_err h2 h0 h1 r
  have hm := tendsto_tsum_sq_diff_mul (n77_v7_phi1 k ℓ) 1 _ fun ρ h0 h1 r ↦
    n77_v7_phi1_le h2 h0 h1 r
  have h := hm.add hel
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_Ioo_one] with ρ ⟨h0, h1⟩
  have hs : Summable fun r : ℕ ↦ (ρ ^ (r ^ 2) - ρ ^ ((r + 1) ^ 2)) * n77_v7_phi1 k ℓ ρ r := by
    refine Summable.of_nonneg_of_le (fun r ↦ ?_) (fun r ↦ ?_) (hasSum_sq_diff h0 h1).summable
    · exact mul_nonneg (sq_diff_le h0 h1 r).1 (by unfold n77_v7_phi1; positivity)
    · refine mul_le_of_le_one_right (sq_diff_le h0 h1 r).1 ?_
      unfold n77_v7_phi1
      linarith [pow_le_one₀ (n := ℓ * r) h0.le h1.le,
        pow_le_one₀ (n := (2 * k + 1 - ℓ) * r) h0.le h1.le]
  rw [← hs.tsum_add (hes ρ h0 h1)]
  exact tsum_congr fun r ↦ by simp only [e]; ring

/-! ## `F₃` -/

/-- `ρ^A(ρ⁻^E − ρ⁻^{E'}) ≤ D(1 − ρ)ρ^{r²}` when `A = E + s`, `s ≥ r²`, `E = E' + D`. -/
lemma n77_v7_step_gen {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (A E E' D s r : ℕ)
    (hA : A = E + s) (hs : r ^ 2 ≤ s) (hE : E = E' + D) :
    0 ≤ ρ ^ A * (ρ⁻¹ ^ E - ρ⁻¹ ^ E') ∧
      ρ ^ A * (ρ⁻¹ ^ E - ρ⁻¹ ^ E') ≤ D * (1 - ρ) * ρ ^ (r ^ 2) := by
  obtain ⟨d0, d1⟩ := n77_v7_inv_diff h0 h1.le E' D
  rw [← hE] at d0 d1
  have hp : 0 ≤ ρ ^ A := by positivity
  refine ⟨mul_nonneg hp d0, ?_⟩
  have e1 : ρ ^ A * ρ⁻¹ ^ E = ρ ^ s := by rw [hA, n77_v7_pow_inv h0.ne']
  have hss : ρ ^ s ≤ ρ ^ (r ^ 2) := pow_le_pow_of_le_one h0.le h1.le hs
  have hD : 0 ≤ (D : ℝ) * (1 - ρ) := mul_nonneg D.cast_nonneg (by linarith)
  calc ρ ^ A * (ρ⁻¹ ^ E - ρ⁻¹ ^ E') ≤ ρ ^ A * (ρ⁻¹ ^ E * (D * (1 - ρ))) :=
        mul_le_mul_of_nonneg_left d1 hp
    _ = ρ ^ s * (D * (1 - ρ)) := by rw [← mul_assoc, e1]
    _ ≤ ρ ^ (r ^ 2) * (D * (1 - ρ)) := mul_le_mul_of_nonneg_right hss hD
    _ = _ := by ring

/-- `ψ_ρ(r) = (1 + ρ^{r+1})ρ^{(k−ℓ)(r+1)}ρ^{2r+1}Σ_{i<ℓ}ρ^{(2r+1)i}`. -/
def n77_v7_psi3 (k ℓ : ℕ) (ρ : ℝ) (r : ℕ) : ℝ :=
  (1 + ρ ^ (r + 1)) * ρ ^ ((k - ℓ) * (r + 1)) * ρ ^ (2 * r + 1) *
    ∑ i ∈ range ℓ, (ρ ^ (2 * r + 1)) ^ i

lemma n77_v7_psi3_le {k ℓ : ℕ} (h2 : ℓ ≤ k) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (r : ℕ) :
    |-n77_v7_psi3 k ℓ ρ r / 2 - (-(ℓ : ℝ))| ≤ ℓ * (2 * k + 3) * ((r : ℝ) + 1) * (1 - ρ) := by
  set y := ρ ^ (2 * r + 1)
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := pow_le_one₀ h0.le h1.le
  have hs1 : ∑ i ∈ range ℓ, y ^ i ≤ ℓ := by
    have := sum_le_card_nsmul (range ℓ) (fun i ↦ y ^ i) 1 fun i _ ↦ pow_le_one₀ hy0 hy1
    simpa using this
  have hs0 : ℓ * y ^ ℓ ≤ ∑ i ∈ range ℓ, y ^ i := by
    have := card_nsmul_le_sum (range ℓ) (fun i ↦ y ^ i) (y ^ ℓ) fun i hi ↦
      pow_le_pow_of_le_one hy0 hy1 (mem_range.1 hi).le
    simpa using this
  set P := (r + 1) + (k - ℓ) * (r + 1) + (2 * r + 1) + (2 * r + 1) * ℓ
  have hP : (P : ℝ) ≤ (2 * k + 3) * ((r : ℝ) + 1) := by
    have : P ≤ (2 * k + 3) * (r + 1) := by
      have e : (k - ℓ) + ℓ = k := Nat.sub_add_cancel h2
      have : P + ℓ * (r + 1) ≤ (2 * k + 3) * (r + 1) + ℓ * (r + 1) := by
        simp only [P]; nlinarith
      omega
    exact_mod_cast this
  have hpow : ρ ^ P = ρ ^ (r + 1) * ρ ^ ((k - ℓ) * (r + 1)) * y * y ^ ℓ := by
    simp only [P, y, pow_add]; ring_nf
  have a1 : 2 * ρ ^ (r + 1) ≤ 1 + ρ ^ (r + 1) := by linarith [pow_le_one₀ (n := r + 1) h0.le h1.le]
  have a2 : 1 + ρ ^ (r + 1) ≤ 2 := by linarith [pow_le_one₀ (n := r + 1) h0.le h1.le]
  have b1 : ρ ^ ((k - ℓ) * (r + 1)) ≤ 1 := pow_le_one₀ h0.le h1.le
  have hlow : 2 * ℓ * ρ ^ P ≤ n77_v7_psi3 k ℓ ρ r := by
    rw [hpow, n77_v7_psi3]
    have q1 : 0 ≤ ρ ^ ((k - ℓ) * (r + 1)) := by positivity
    have q2 : 0 ≤ ρ ^ (r + 1) := by positivity
    calc 2 * ℓ * (ρ ^ (r + 1) * ρ ^ ((k - ℓ) * (r + 1)) * y * y ^ ℓ) =
          (2 * ρ ^ (r + 1)) * ρ ^ ((k - ℓ) * (r + 1)) * y * (ℓ * y ^ ℓ) := by ring
      _ ≤ (1 + ρ ^ (r + 1)) * ρ ^ ((k - ℓ) * (r + 1)) * y * ∑ i ∈ range ℓ, y ^ i := by
          gcongr
  have hup : n77_v7_psi3 k ℓ ρ r ≤ 2 * ℓ := by
    rw [n77_v7_psi3]
    calc (1 + ρ ^ (r + 1)) * ρ ^ ((k - ℓ) * (r + 1)) * y * ∑ i ∈ range ℓ, y ^ i ≤
          2 * 1 * 1 * ℓ := by gcongr
      _ = 2 * ℓ := by ring
  have hb := one_sub_pow_le h0.le P
  have hl : (0 : ℝ) ≤ ℓ := ℓ.cast_nonneg
  have hρ : 0 ≤ 1 - ρ := by linarith
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hP hρ]
  · nlinarith [mul_le_mul_of_nonneg_right hP hρ, mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hP hρ) hl, mul_le_mul_of_nonneg_left hb hl]

lemma n77_v7_h_eq {k ℓ : ℕ} (h2 : ℓ ≤ k) (ρ : ℝ) (i : ℕ) :
    n77_v7_h k ℓ ρ i = ρ⁻¹ ^ n77_v7_Ep k ℓ i * (ρ⁻¹ ^ (ℓ * (2 * i + 1)) - 1) := by
  rw [n77_v7_h, n77_v7_Em_succ_Ep h2, pow_add]; ring

lemma n77_v7_h_conv {k ℓ : ℕ} (h2 : ℓ ≤ k) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    (∀ i, n77_v7_h k ℓ ρ i ≤ n77_v7_h k ℓ ρ (i + 1)) ∧
      ∀ i, n77_v7_h k ℓ ρ (i + 1) - n77_v7_h k ℓ ρ i ≤
        n77_v7_h k ℓ ρ (i + 2) - n77_v7_h k ℓ ρ (i + 1) := by
  have hX : 1 ≤ ρ⁻¹ := one_le_inv₀ h0 |>.2 h1.le
  have cf := convex_seq_pow hX (n77_v7_Ep k ℓ) (fun i ↦ (2 * k + 1) * i + (2 * k + 1 - ℓ))
    (n77_v7_Ep_succ k ℓ) (fun a b h ↦ by dsimp only; gcongr)
  have cg := convex_seq_pow hX (fun i ↦ ℓ * (2 * i + 1)) (fun _ ↦ 2 * ℓ) (fun i ↦ by ring)
    monotone_const
  have ch := convex_seq_mul (fun i ↦ ρ⁻¹ ^ n77_v7_Ep k ℓ i) (fun i ↦ ρ⁻¹ ^ (ℓ * (2 * i + 1)) - 1)
    (fun i ↦ by positivity) (fun i ↦ by linarith [one_le_pow₀ (n := ℓ * (2 * i + 1)) hX]) cf.1
    (fun i ↦ by linarith [cg.1 i]) cf.2 (fun i ↦ by linarith [cg.2 i])
  simp only [n77_v7_h_eq h2]
  exact ch

/-- The end term: `ρ^{A₃(r+1)}(1 + ρ^{r+1})h(r) = (ρ^{r²} − ρ^{(r+1)²})ψ_ρ(r)`. -/
lemma n77_v7_main3 {k ℓ : ℕ} (h2 : ℓ ≤ k) {ρ : ℝ} (h0 : 0 < ρ) (r : ℕ) :
    ρ ^ n77_v7_A3 k (r + 1) * (1 + ρ ^ (r + 1)) * n77_v7_h k ℓ ρ r =
      (ρ ^ (r ^ 2) - ρ ^ ((r + 1) ^ 2)) * n77_v7_psi3 k ℓ ρ r := by
  set B := (r + 1) ^ 2 + (k - ℓ) * (r + 1)
  have hA := n77_v7_A3_Em h2 (r + 1)
  have e1 : ρ ^ n77_v7_A3 k (r + 1) * ρ⁻¹ ^ n77_v7_Em k ℓ (r + 1) = ρ ^ B := by
    rw [hA, n77_v7_pow_inv h0.ne']
  have e2 : ρ ^ n77_v7_A3 k (r + 1) * ρ⁻¹ ^ n77_v7_Ep k ℓ r = ρ ^ (ℓ * (2 * r + 1) + B) := by
    rw [hA, n77_v7_Em_succ_Ep h2, add_assoc, n77_v7_pow_inv h0.ne']
  have hg := geom_sum_mul_neg (ρ ^ (2 * r + 1)) ℓ
  have ey : ρ ^ (ℓ * (2 * r + 1)) = (ρ ^ (2 * r + 1)) ^ ℓ := by rw [mul_comm, pow_mul]
  have eB : ρ ^ B = ρ ^ (r ^ 2) * ρ ^ (2 * r + 1) * ρ ^ ((k - ℓ) * (r + 1)) := by
    simp only [B, show (r + 1) ^ 2 = r ^ 2 + (2 * r + 1) by ring, pow_add]
  have e3 : ρ ^ ((r + 1) ^ 2) = ρ ^ (r ^ 2) * ρ ^ (2 * r + 1) := by
    simp only [show (r + 1) ^ 2 = r ^ 2 + (2 * r + 1) by ring, pow_add]
  have lhs : ρ ^ n77_v7_A3 k (r + 1) * (1 + ρ ^ (r + 1)) * n77_v7_h k ℓ ρ r =
      (1 + ρ ^ (r + 1)) * (ρ ^ n77_v7_A3 k (r + 1) * ρ⁻¹ ^ n77_v7_Em k ℓ (r + 1) -
        ρ ^ n77_v7_A3 k (r + 1) * ρ⁻¹ ^ n77_v7_Ep k ℓ r) := by
    rw [n77_v7_h]; ring
  rw [lhs, e1, e2, pow_add ρ (ℓ * (2 * r + 1)) B, ey, eB, e3, n77_v7_psi3]
  linear_combination (-((1 + ρ ^ (r + 1)) * ρ ^ (r ^ 2) * ρ ^ (2 * r + 1) *
    ρ ^ ((k - ℓ) * (r + 1)))) * hg

lemma n77_v7_A3_ge {k ℓ : ℕ} (h2 : ℓ ≤ k) (r : ℕ) : ℓ + r ^ 2 ≤ n77_v7_A3 k (r + 1) := by
  rw [n77_v7_A3_Em h2]
  have : ℓ * (r + 1) ≤ n77_v7_Em k ℓ (r + 1) := Nat.le_add_left _ _
  nlinarith

/-- `0 ≤ ρ^{A₃(r+1)}h(0) ≤ ℓ(1 − ρ)ρ^{r²}`. -/
lemma n77_v7_h0_bd {k ℓ : ℕ} (h2 : ℓ ≤ k) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (r : ℕ) :
    0 ≤ ρ ^ n77_v7_A3 k (r + 1) * n77_v7_h k ℓ ρ 0 ∧
      ρ ^ n77_v7_A3 k (r + 1) * n77_v7_h k ℓ ρ 0 ≤ ℓ * (1 - ρ) * ρ ^ (r ^ 2) := by
  have hge := n77_v7_A3_ge h2 r
  have hh : n77_v7_h k ℓ ρ 0 = ρ⁻¹ ^ (0 + ℓ) - ρ⁻¹ ^ 0 := by
    simp [n77_v7_h, n77_v7_Em, n77_v7_Ep]
  rw [hh]
  exact n77_v7_step_gen h0 h1 _ _ _ _ (n77_v7_A3 k (r + 1) - ℓ) r (by simp; omega) (by omega) rfl

/-- `ρ^{A₃(r+1)}(h(r) − h(r−1)) ≤ (1 − ρ)ρ^{r²}((2k + 1)rℓ(2r + 1)(1 − ρ) + 2ℓ)`. -/
lemma n77_v7_hdiff_bd {k ℓ : ℕ} (h2 : ℓ ≤ k) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (r : ℕ) :
    ρ ^ n77_v7_A3 k (r + 1) * (n77_v7_h k ℓ ρ r - n77_v7_h k ℓ ρ (r - 1)) ≤
      (1 - ρ) * ρ ^ (r ^ 2) * ((2 * k + 1) * r * (ℓ * (2 * r + 1)) * (1 - ρ) + 2 * ℓ) := by
  have hρ : 0 ≤ 1 - ρ := by linarith
  have hP : 0 ≤ ρ ^ (r ^ 2) := by positivity
  rcases r with _ | s
  · simp only [Nat.zero_sub, sub_self, mul_zero]
    have : (0 : ℝ) ≤ (2 * k + 1) * ((0 : ℕ) : ℝ) * (ℓ * (2 * ((0 : ℕ) : ℝ) + 1)) * (1 - ρ) +
      2 * ℓ := by push_cast; positivity
    positivity
  simp only [Nat.add_sub_cancel]
  set r := s + 1 with hr
  set X := ρ⁻¹
  have hX : 1 ≤ X := one_le_inv₀ h0 |>.2 h1.le
  set m := ℓ * (2 * r + 1)
  set B := (r + 1) ^ 2 + (k - ℓ) * (r + 1)
  have hA : n77_v7_A3 k (r + 1) = n77_v7_Ep k ℓ r + m + B := by
    rw [n77_v7_A3_Em h2, n77_v7_Em_succ_Ep h2]
  have eAB : ρ ^ n77_v7_A3 k (r + 1) * (X ^ n77_v7_Ep k ℓ r * X ^ m) = ρ ^ B := by
    rw [← pow_add, hA, n77_v7_pow_inv h0.ne']
  have hBr : ρ ^ B ≤ ρ ^ (r ^ 2) := pow_le_pow_of_le_one h0.le h1.le (by simp only [B]; nlinarith)
  have hEp := n77_v7_Ep_succ k ℓ s
  set Dp := (2 * k + 1) * s + (2 * k + 1 - ℓ)
  have hDp : (Dp : ℝ) ≤ (2 * k + 1) * r := by
    have : Dp ≤ (2 * k + 1) * r := by
      have e : (2 * k + 1) * r = (2 * k + 1) * s + (2 * k + 1) := by simp only [hr]; ring
      omega
    exact_mod_cast this
  obtain ⟨f0, f1⟩ := n77_v7_inv_diff h0 h1.le (n77_v7_Ep k ℓ s) Dp
  rw [← hEp] at f0 f1
  obtain ⟨g0, g1⟩ := n77_v7_inv_diff h0 h1.le 0 m
  rw [zero_add, pow_zero] at g0 g1
  have hm2 : ℓ * (2 * r + 1) = ℓ * (2 * s + 1) + 2 * ℓ := by simp only [hr]; ring
  obtain ⟨u0, u1⟩ := n77_v7_inv_diff h0 h1.le (ℓ * (2 * s + 1)) (2 * ℓ)
  rw [← hm2] at u0 u1
  have hfs : X ^ n77_v7_Ep k ℓ s ≤ X ^ n77_v7_Ep k ℓ r := by linarith
  have hfs0 : 0 ≤ X ^ n77_v7_Ep k ℓ s := by positivity
  have hd : n77_v7_h k ℓ ρ r - n77_v7_h k ℓ ρ s =
      (X ^ n77_v7_Ep k ℓ r - X ^ n77_v7_Ep k ℓ s) * (X ^ m - 1) +
        X ^ n77_v7_Ep k ℓ s * (X ^ m - X ^ (ℓ * (2 * s + 1))) := by
    rw [n77_v7_h_eq h2, n77_v7_h_eq h2]; ring
  have hA0 : 0 ≤ ρ ^ n77_v7_A3 k (r + 1) := by positivity
  have hXr : 0 ≤ X ^ n77_v7_Ep k ℓ r := by positivity
  have hXm : 0 ≤ X ^ m := by positivity
  have T1 : (X ^ n77_v7_Ep k ℓ r - X ^ n77_v7_Ep k ℓ s) * (X ^ m - 1) ≤
      (X ^ n77_v7_Ep k ℓ r * X ^ m) * (Dp * (1 - ρ) * (m * (1 - ρ))) := by
    calc (X ^ n77_v7_Ep k ℓ r - X ^ n77_v7_Ep k ℓ s) * (X ^ m - 1) ≤
          (X ^ n77_v7_Ep k ℓ r * (Dp * (1 - ρ))) * (X ^ m * (m * (1 - ρ))) :=
          mul_le_mul f1 g1 g0 (by positivity)
      _ = _ := by ring
  have T2 : X ^ n77_v7_Ep k ℓ s * (X ^ m - X ^ (ℓ * (2 * s + 1))) ≤
      (X ^ n77_v7_Ep k ℓ r * X ^ m) * ((2 * ℓ : ℕ) * (1 - ρ)) := by
    calc X ^ n77_v7_Ep k ℓ s * (X ^ m - X ^ (ℓ * (2 * s + 1))) ≤
          X ^ n77_v7_Ep k ℓ r * (X ^ m * ((2 * ℓ : ℕ) * (1 - ρ))) :=
          mul_le_mul hfs u1 u0 hXr
      _ = _ := by ring
  have hsum : n77_v7_h k ℓ ρ r - n77_v7_h k ℓ ρ s ≤ (X ^ n77_v7_Ep k ℓ r * X ^ m) *
      (Dp * (1 - ρ) * (m * (1 - ρ)) + (2 * ℓ : ℕ) * (1 - ρ)) := by
    rw [hd]
    have := mul_add (X ^ n77_v7_Ep k ℓ r * X ^ m) (Dp * (1 - ρ) * (m * (1 - ρ)))
      ((2 * ℓ : ℕ) * (1 - ρ))
    linarith
  have hc0 : 0 ≤ Dp * (1 - ρ) * (m * (1 - ρ)) + (2 * ℓ : ℕ) * (1 - ρ) := by positivity
  calc ρ ^ n77_v7_A3 k (r + 1) * (n77_v7_h k ℓ ρ r - n77_v7_h k ℓ ρ s) ≤
        ρ ^ n77_v7_A3 k (r + 1) * ((X ^ n77_v7_Ep k ℓ r * X ^ m) *
          (Dp * (1 - ρ) * (m * (1 - ρ)) + (2 * ℓ : ℕ) * (1 - ρ))) :=
        mul_le_mul_of_nonneg_left hsum hA0
    _ = ρ ^ B * (Dp * (1 - ρ) * (m * (1 - ρ)) + (2 * ℓ : ℕ) * (1 - ρ)) := by
        rw [← mul_assoc, eAB]
    _ ≤ ρ ^ (r ^ 2) * (((2 * k + 1) * r) * (1 - ρ) * (m * (1 - ρ)) +
          (2 * ℓ : ℕ) * (1 - ρ)) := by
        gcongr
    _ = _ := by simp only [m]; push_cast; ring

lemma n77_v7_psi3_bd (k ℓ : ℕ) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (r : ℕ) :
    0 ≤ n77_v7_psi3 k ℓ ρ r ∧ n77_v7_psi3 k ℓ ρ r ≤ 2 * ℓ := by
  have hy0 : 0 ≤ ρ ^ (2 * r + 1) := by positivity
  have hy1 : ρ ^ (2 * r + 1) ≤ 1 := pow_le_one₀ h0.le h1.le
  have hs1 : ∑ i ∈ range ℓ, (ρ ^ (2 * r + 1)) ^ i ≤ ℓ := by
    have := sum_le_card_nsmul (range ℓ) (fun i ↦ (ρ ^ (2 * r + 1)) ^ i) 1 fun i _ ↦
      pow_le_one₀ hy0 hy1
    simpa using this
  refine ⟨by unfold n77_v7_psi3; positivity, ?_⟩
  rw [n77_v7_psi3]
  have a2 : 1 + ρ ^ (r + 1) ≤ 2 := by linarith [pow_le_one₀ (n := r + 1) h0.le h1.le]
  have b1 : ρ ^ ((k - ℓ) * (r + 1)) ≤ 1 := pow_le_one₀ h0.le h1.le
  calc (1 + ρ ^ (r + 1)) * ρ ^ ((k - ℓ) * (r + 1)) * ρ ^ (2 * r + 1) *
        ∑ i ∈ range ℓ, (ρ ^ (2 * r + 1)) ^ i ≤ 2 * 1 * 1 * ℓ := by gcongr
    _ = 2 * ℓ := by ring

/-- The error of the end-term approximation of `t₃(r)`. -/
lemma n77_v7_t3_err {k ℓ : ℕ} (h2 : ℓ ≤ k) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (r : ℕ) :
    |n77_v7_t3 k ℓ ρ r - (ρ ^ (r ^ 2) - ρ ^ ((r + 1) ^ 2)) * (-n77_v7_psi3 k ℓ ρ r / 2)| ≤
      (4 * k + 5) * ℓ * ((1 - ρ) ^ 2 * ((r : ℝ) + 1) ^ 2 + (1 - ρ)) * ρ ^ (r ^ 2) := by
  have hc := n77_v7_h_conv h2 h0 h1
  have ah := abs_alt_sum_convex_le (n77_v7_h k ℓ ρ) hc.1 hc.2 r
  set S := ∑ i ∈ range (r + 1), (-1) ^ i * n77_v7_h k ℓ ρ i
  set δ := 2 * S - n77_v7_h k ℓ ρ 0 - (-1) ^ r * n77_v7_h k ℓ ρ r
  have hmain := n77_v7_main3 h2 h0 r
  set W := ρ ^ n77_v7_A3 k (r + 1)
  have hsq : ((-1 : ℝ) ^ r) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have hid : n77_v7_t3 k ℓ ρ r - (ρ ^ (r ^ 2) - ρ ^ ((r + 1) ^ 2)) * (-n77_v7_psi3 k ℓ ρ r / 2) =
      (-1) ^ (r + 1) * (1 + ρ ^ (r + 1)) * (W * n77_v7_h k ℓ ρ 0 + W * δ) / 2 := by
    have hS : S = (δ + n77_v7_h k ℓ ρ 0 + (-1) ^ r * n77_v7_h k ℓ ρ r) / 2 := by
      simp only [δ]; ring
    rw [n77_v7_t3]
    change (-1) ^ (r + 1) * W * (1 + ρ ^ (r + 1)) * S -
      (ρ ^ (r ^ 2) - ρ ^ ((r + 1) ^ 2)) * (-n77_v7_psi3 k ℓ ρ r / 2) = _
    rw [hS, pow_succ]
    linear_combination (-(W * (1 + ρ ^ (r + 1)) * n77_v7_h k ℓ ρ r) / 2) * hsq +
      (-1 / 2 : ℝ) * hmain
  rw [hid]
  obtain ⟨b00, b01⟩ := n77_v7_h0_bd h2 h0 h1 r
  have bd := n77_v7_hdiff_bd h2 h0 h1 r
  have hW0 : 0 < W := by positivity
  have hmono : n77_v7_h k ℓ ρ (r - 1) ≤ n77_v7_h k ℓ ρ r := by
    rcases r with _ | s
    · exact le_rfl
    · simpa using hc.1 s
  have hd0 : 0 ≤ W * (n77_v7_h k ℓ ρ r - n77_v7_h k ℓ ρ (r - 1)) :=
    mul_nonneg hW0.le (by linarith)
  have hWδ : |W * δ| ≤ W * (n77_v7_h k ℓ ρ r - n77_v7_h k ℓ ρ (r - 1)) := by
    rw [abs_mul, abs_of_pos hW0]; exact mul_le_mul_of_nonneg_left ah hW0.le
  have ha : 1 + ρ ^ (r + 1) ≤ 2 := by linarith [pow_le_one₀ (n := r + 1) h0.le h1.le]
  have ha0 : 0 ≤ 1 + ρ ^ (r + 1) := by positivity
  have hρ : 0 ≤ 1 - ρ := by linarith
  have hP : 0 ≤ ρ ^ (r ^ 2) := by positivity
  have hr : (0 : ℝ) ≤ r := r.cast_nonneg
  have hl : (0 : ℝ) ≤ ℓ := ℓ.cast_nonneg
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have step1 : |(-1) ^ (r + 1) * (1 + ρ ^ (r + 1)) * (W * n77_v7_h k ℓ ρ 0 + W * δ) / 2| ≤
      W * n77_v7_h k ℓ ρ 0 + W * (n77_v7_h k ℓ ρ r - n77_v7_h k ℓ ρ (r - 1)) := by
    rw [abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_two,
      abs_of_nonneg ha0]
    have h3 : |W * n77_v7_h k ℓ ρ 0 + W * δ| ≤
        W * n77_v7_h k ℓ ρ 0 + W * (n77_v7_h k ℓ ρ r - n77_v7_h k ℓ ρ (r - 1)) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg b00]; linarith
    have h4 : 0 ≤ W * n77_v7_h k ℓ ρ 0 + W * (n77_v7_h k ℓ ρ r - n77_v7_h k ℓ ρ (r - 1)) := by
      linarith
    rw [div_le_iff₀ two_pos]
    calc (1 + ρ ^ (r + 1)) * |W * n77_v7_h k ℓ ρ 0 + W * δ| ≤
          2 * (W * n77_v7_h k ℓ ρ 0 + W * (n77_v7_h k ℓ ρ r - n77_v7_h k ℓ ρ (r - 1))) :=
          mul_le_mul ha h3 (abs_nonneg _) zero_le_two
      _ = _ := by ring
  refine step1.trans ?_
  have hm : W * (n77_v7_h k ℓ ρ r - n77_v7_h k ℓ ρ (r - 1)) =
      ρ ^ n77_v7_A3 k (r + 1) * (n77_v7_h k ℓ ρ r - n77_v7_h k ℓ ρ (r - 1)) := rfl
  have hr2 : (2 * k + 1) * (r : ℝ) * (ℓ * (2 * r + 1)) ≤ (4 * k + 2) * ℓ * ((r : ℝ) + 1) ^ 2 := by
    have : (r : ℝ) * (2 * r + 1) ≤ 2 * ((r : ℝ) + 1) ^ 2 := by nlinarith
    have h5 : 0 ≤ (2 * (k : ℝ) + 1) * ℓ := by positivity
    calc (2 * k + 1) * (r : ℝ) * (ℓ * (2 * r + 1)) = ((2 * k + 1) * ℓ) * (r * (2 * r + 1)) := by
          ring
      _ ≤ ((2 * k + 1) * ℓ) * (2 * ((r : ℝ) + 1) ^ 2) := mul_le_mul_of_nonneg_left this h5
      _ = _ := by ring
  have hQ : 0 ≤ (1 - ρ) * ρ ^ (r ^ 2) := mul_nonneg hρ hP
  calc W * n77_v7_h k ℓ ρ 0 + W * (n77_v7_h k ℓ ρ r - n77_v7_h k ℓ ρ (r - 1)) ≤
        ℓ * (1 - ρ) * ρ ^ (r ^ 2) + (1 - ρ) * ρ ^ (r ^ 2) *
          ((2 * k + 1) * r * (ℓ * (2 * r + 1)) * (1 - ρ) + 2 * ℓ) := add_le_add b01 (hm ▸ bd)
    _ = (1 - ρ) * ρ ^ (r ^ 2) * (3 * ℓ) +
          ((1 - ρ) * ρ ^ (r ^ 2) * (1 - ρ)) * ((2 * k + 1) * r * (ℓ * (2 * r + 1))) := by ring
    _ ≤ (1 - ρ) * ρ ^ (r ^ 2) * ((4 * k + 5) * ℓ) +
          ((1 - ρ) * ρ ^ (r ^ 2) * (1 - ρ)) * ((4 * k + 5) * ℓ * ((r : ℝ) + 1) ^ 2) := by
        have c1 : (3 : ℝ) * ℓ ≤ (4 * k + 5) * ℓ := by nlinarith
        have c2 : (2 * k + 1) * (r : ℝ) * (ℓ * (2 * r + 1)) ≤
            (4 * k + 5) * ℓ * ((r : ℝ) + 1) ^ 2 := by
          have : 0 ≤ 3 * (ℓ : ℝ) * ((r : ℝ) + 1) ^ 2 := by positivity
          linarith
        have hB : 0 ≤ (1 - ρ) * ρ ^ (r ^ 2) * (1 - ρ) := mul_nonneg hQ hρ
        exact add_le_add (mul_le_mul_of_nonneg_left c1 hQ) (mul_le_mul_of_nonneg_left c2 hB)
    _ = _ := by ring

/-- **The radial limit of `F₃(k, ℓ; ρ)` at `ρ = 1`**: `Σ_r t₃(r) → −ℓ`. -/
theorem n77_v7_lim3 {k ℓ : ℕ} (h2 : ℓ ≤ k) :
    Tendsto (fun ρ ↦ ∑' r, n77_v7_t3 k ℓ ρ r) (𝓝[<] 1) (𝓝 (-(ℓ : ℝ))) := by
  set e : ℝ → ℕ → ℝ := fun ρ r ↦
    n77_v7_t3 k ℓ ρ r - (ρ ^ (r ^ 2) - ρ ^ ((r + 1) ^ 2)) * (-n77_v7_psi3 k ℓ ρ r / 2)
  obtain ⟨hes, hel⟩ := tendsto_tsum_gauss_err e _ fun ρ h0 h1 r ↦ n77_v7_t3_err h2 h0 h1 r
  have hm := tendsto_tsum_sq_diff_mul (fun ρ r ↦ -n77_v7_psi3 k ℓ ρ r / 2) (-(ℓ : ℝ)) _
    fun ρ h0 h1 r ↦ n77_v7_psi3_le h2 h0 h1 r
  have h := hm.add hel
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_Ioo_one] with ρ ⟨h0, h1⟩
  have hs : Summable fun r : ℕ ↦
      (ρ ^ (r ^ 2) - ρ ^ ((r + 1) ^ 2)) * (-n77_v7_psi3 k ℓ ρ r / 2) := by
    refine Summable.of_norm_bounded ((hasSum_sq_diff h0 h1).summable.mul_right (ℓ : ℝ))
      fun r ↦ ?_
    obtain ⟨p0, p1⟩ := n77_v7_psi3_bd k ℓ h0 h1 r
    obtain ⟨d0, -⟩ := sq_diff_le h0 h1 r
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg d0, abs_div, abs_neg, abs_of_nonneg p0, abs_two]
    exact mul_le_mul_of_nonneg_left (by linarith) d0
  rw [← hs.tsum_add (hes ρ h0 h1)]
  exact tsum_congr fun r ↦ by simp only [e]; ring

end MockTheta.N77
