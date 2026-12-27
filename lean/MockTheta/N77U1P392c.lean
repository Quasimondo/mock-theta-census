module

public import MockTheta.N77U1P392
import Mathlib.Tactic

/-!
# v282 Lemma P392 (3): the theta–`U` decomposition of `B₀(z; q)`

For `0 < |q| < 1` and `z ≠ 0`, with `Θ₀(z) = Σ_{j∈ℤ} zʲq^{j²}`, `Θ₁(z) = Σ_{j∈ℤ} zʲq^{j²+j}`,
`U₀(z) = Σ_r z^{−r}q^{r²+r}/(q; q)_{2r}`, `U₁(z) = Σ_r z^{−r}q^{r²+2r+1}/(q; q)_{2r+1}`:

* `n77_u1_P_mul_inf`: `(−q; q)_k(−q^{k+1}; q)_∞ = (−q; q)_∞` for all `k ∈ ℤ`;
* `n77_u1_master`: `B₀(z) = ((−q; q)_∞)⁻¹(Θ₀(z)U₀(z) + Θ₁(z)U₁(z))`, by Euler's expansion of
  `(−q^{k+1}; q)_∞` and the substitution `m = 2r` or `2r + 1`, `k = j − r` in the double sum;
* `n77_u1_lemmaP392_3`: with the specialisations at `z = −1` (`Θ₁(−1) = 0`) and `z = −q`
  (`Θ₀(−q) = 0`).
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N21 QSeries.Analytic

/-- `Θ₀(z; q) = Σ_{j∈ℤ} zʲq^{j²}`. -/
def n77_u1_Th0 (z q : ℂ) : ℂ := ∑' j : ℤ, z ^ j * q ^ (j ^ 2)

/-- `Θ₁(z; q) = Σ_{j∈ℤ} zʲq^{j²+j}`. -/
def n77_u1_Th1 (z q : ℂ) : ℂ := ∑' j : ℤ, z ^ j * q ^ (j ^ 2 + j)

/-- `U₀(z; q) = Σ_{r≥0} z^{−r}q^{r²+r}/(q; q)_{2r}`. -/
def n77_u1_U0 (z q : ℂ) : ℂ := ∑' r : ℕ, z ^ (-(r : ℤ)) * q ^ (r ^ 2 + r) / (q; q)_(2 * r)

/-- `U₁(z; q) = Σ_{r≥0} z^{−r}q^{r²+2r+1}/(q; q)_{2r+1}`. -/
def n77_u1_U1 (z q : ℂ) : ℂ :=
  ∑' r : ℕ, z ^ (-(r : ℤ)) * q ^ (r ^ 2 + 2 * r + 1) / (q; q)_(2 * r + 1)

variable {q z : ℂ}

/-- `(−q; q)_k (−q^{k+1}; q)_∞ = (−q; q)_∞` for every `k ∈ ℤ`. -/
lemma n77_u1_P_mul_inf (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (k : ℤ) :
    n77_u1_P q k * (-q ^ (k + 1); q)_∞ = (-q; q)_∞ := by
  have step : ∀ k : ℤ, (-q ^ (k + 1); q)_∞ = (1 + q ^ (k + 1)) * (-q ^ (k + 1 + 1); q)_∞ :=
    fun k ↦ by
      rw [qPochhammerInf_eq_one_sub_mul _ hq, zpow_add_one₀ hq0 (k + 1)]
      ring_nf
  induction k using Int.induction_on with
  | zero =>
    change n77_u1_P q (Int.ofNat 0) * _ = _
    simp [n77_u1_P, qPochhammer]
  | succ k ih =>
    rw [n77_u1_P_succ hq0 hq, ← ih, step k]
    ring
  | pred k ih =>
    have h := n77_u1_P_succ hq0 hq (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 1 + 1 = -k by ring] at h
    rw [← ih, h, step (-(k : ℤ) - 1), show -(k : ℤ) - 1 + 1 + 1 = -k + 1 by ring]
    ring_nf

/-! ### Summability of the four series -/

lemma n77_u1_summable_aux {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (a : ℝ) {e : ℕ → ℕ}
    (he : ∀ n, n.choose 2 ≤ e n) : Summable fun n : ℕ ↦ |a| ^ n * ρ ^ e n := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (summable_pow_choose_two_mul_pow_of_nonneg hρ0 hρ |a|)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hρ0 hρ.le (he n)) (by positivity)

lemma n77_u1_sq_eq (n : ℕ) : ((-((n : ℤ) + 1)) ^ 2 : ℤ) = (((n + 1) ^ 2 : ℕ) : ℤ) := by
  push_cast; ring

lemma n77_u1_summable_th (hq : ‖q‖ < 1) (c : ℤ) (hc : c = 0 ∨ c = 1) :
    Summable fun j : ℤ ↦ ‖z ^ j * q ^ (j ^ 2 + c * j)‖ := by
  set ρ := ‖q‖
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · have hs := n77_u1_summable_aux hρ0 hq ‖z‖ (e := fun n ↦ n ^ 2 + c.toNat * n) fun n ↦
      (n77_u1_choose_le_sq n).trans (Nat.le_add_right _ _)
    refine hs.congr fun n ↦ ?_
    rw [norm_mul, norm_zpow, norm_zpow, zpow_natCast, abs_norm]
    rw [show ((n : ℤ) ^ 2 + c * n) = ((n ^ 2 + c.toNat * n : ℕ) : ℤ) by
      rcases hc with rfl | rfl <;> push_cast <;> ring, zpow_natCast]
  · have hs := (n77_u1_summable_aux hρ0 hq ‖z⁻¹‖
      (e := fun n ↦ (n + 1) ^ 2 - c.toNat * (n + 1)) fun n ↦ by
        rcases hc with rfl | rfl
        · simp only [Int.toNat_zero, zero_mul, Nat.sub_zero]
          exact (n77_u1_choose_le_sq n).trans (Nat.pow_le_pow_left (by omega) 2)
        · simp only [Int.toNat_one, one_mul]
          have := n77_u1_choose_le_sq n
          have : (n + 1) ^ 2 - (n + 1) = n ^ 2 + n := by
            rw [show (n + 1) ^ 2 = n ^ 2 + n + (n + 1) by ring]; omega
          omega).mul_left ‖z⁻¹‖
    refine hs.congr fun n ↦ ?_
    rw [norm_mul, norm_zpow, norm_zpow, abs_norm]
    rw [show (-((n : ℤ) + 1)) = -(((n + 1 : ℕ)) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      ← inv_pow, norm_inv]
    have : (-(((n + 1 : ℕ)) : ℤ)) ^ 2 + c * -(((n + 1 : ℕ)) : ℤ) =
        (((n + 1) ^ 2 - c.toNat * (n + 1) : ℕ) : ℤ) := by
      rcases hc with rfl | rfl
      · simp only [Int.toNat_zero, zero_mul, Nat.sub_zero]; push_cast; ring
      · simp only [Int.toNat_one, one_mul]
        rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
    rw [this, zpow_natCast]
    ring

lemma n77_u1_inv_poch_le (hq : ‖q‖ < 1) (m : ℕ) :
    ‖((q; q)_m)⁻¹‖ ≤ Real.exp (‖q‖ / ((1 - ‖q‖) * (1 - ‖q‖))) := by
  have h := pochPow_norm_ge (w := q) (r := ‖q‖) hq le_rfl hq m
  rw [norm_inv]
  have hp : 0 < ‖(q; q)_m‖ := lt_of_lt_of_le (Real.exp_pos _) h
  rw [inv_le_comm₀ hp (Real.exp_pos _), ← Real.exp_neg]
  exact h

lemma n77_u1_summable_u (hq : ‖q‖ < 1) (z : ℂ) (a b : ℕ) (e : ℕ → ℕ)
    (he : ∀ r, r.choose 2 ≤ e r) :
    Summable fun r : ℕ ↦ ‖z ^ (-(r : ℤ)) * q ^ e r / (q; q)_(a * r + b)‖ := by
  set ρ := ‖q‖
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  set C := Real.exp (ρ / ((1 - ρ) * (1 - ρ)))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
    ((n77_u1_summable_aux hρ0 hq ‖z⁻¹‖ he).mul_left C)
  rw [div_eq_mul_inv, norm_mul, norm_mul, norm_zpow, zpow_neg, zpow_natCast, norm_pow, abs_norm,
    ← inv_pow, ← norm_inv]
  calc ‖z⁻¹‖ ^ r * ρ ^ e r * ‖((q; q)_(a * r + b))⁻¹‖ ≤ ‖z⁻¹‖ ^ r * ρ ^ e r * C :=
        mul_le_mul_of_nonneg_left (n77_u1_inv_poch_le hq _) (by positivity)
    _ = C * (‖z⁻¹‖ ^ r * ρ ^ e r) := by ring

/-! ### The double series -/

/-- The term `zᵏq^{k²}·[m-th term of Euler's expansion of (−q^{k+1}; q)_∞]`. -/
def n77_u1_dT (z q : ℂ) (p : ℤ × ℕ) : ℂ :=
  z ^ p.1 * q ^ (p.1 ^ 2) * (eulerCoeff q p.2 * (-q ^ (p.1 + 1)) ^ p.2)

/-- `(j, r) ↦ (j − r, 2r)` and `(j, r) ↦ (j − r, 2r + 1)`. -/
def n77_u1_shear : ℤ × ℕ ≃ ℤ × ℕ where
  toFun p := (p.1 - (p.2 / 2 : ℕ), p.2)
  invFun p := (p.1 + (p.2 / 2 : ℕ), p.2)
  left_inv p := by simp
  right_inv p := by simp

def n77_u1_eqv : (ℤ × ℕ) ⊕ (ℤ × ℕ) ≃ ℤ × ℕ :=
  ((Equiv.prodSumDistrib ℤ ℕ ℕ).symm.trans
    (Equiv.prodCongr (Equiv.refl ℤ) Equiv.natSumNatEquivNat)).trans n77_u1_shear

lemma n77_u1_eqv_inl (j : ℤ) (r : ℕ) : n77_u1_eqv (Sum.inl (j, r)) = (j - r, 2 * r) := by
  simp [n77_u1_eqv, n77_u1_shear, Equiv.natSumNatEquivNat_apply]

lemma n77_u1_eqv_inr (j : ℤ) (r : ℕ) : n77_u1_eqv (Sum.inr (j, r)) = (j - r, 2 * r + 1) := by
  simp [n77_u1_eqv, n77_u1_shear, Equiv.natSumNatEquivNat_apply]
  omega

lemma n77_u1_choose_even (r : ℕ) : (((2 * r).choose 2 : ℕ) : ℤ) = r * (2 * r - 1) := by
  rw [Nat.choose_two_right]
  rcases r with _ | r
  · simp
  have h : 2 * (r + 1) * (2 * (r + 1) - 1) = 2 * ((r + 1) * (2 * r + 1)) := by
    rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega]; ring
  rw [h, Nat.mul_div_cancel_left _ two_pos]
  push_cast; ring

lemma n77_u1_choose_odd (r : ℕ) : (((2 * r + 1).choose 2 : ℕ) : ℤ) = r * (2 * r + 1) := by
  rw [Nat.choose_two_right, show 2 * r + 1 - 1 = 2 * r by omega,
    show (2 * r + 1) * (2 * r) = 2 * (r * (2 * r + 1)) by ring, Nat.mul_div_cancel_left _ two_pos]
  push_cast; ring

lemma n77_u1_dT_inl (hq0 : q ≠ 0) (hz : z ≠ 0) (j : ℤ) (r : ℕ) :
    n77_u1_dT z q (n77_u1_eqv (Sum.inl (j, r))) =
      z ^ j * q ^ (j ^ 2 + 0 * j) * (z ^ (-(r : ℤ)) * q ^ (r ^ 2 + r) / (q; q)_(2 * r)) := by
  rw [n77_u1_eqv_inl, n77_u1_dT, eulerCoeff]
  simp only
  rw [pow_mul, neg_one_sq, one_pow, one_mul, show (2 * r) = 2 * r from rfl,
    Even.neg_pow ⟨r, two_mul r⟩, ← zpow_natCast (q ^ (j - r + 1)), ← zpow_mul,
    ← zpow_natCast q ((2 * r).choose 2), n77_u1_choose_even, ← zpow_natCast q (r ^ 2 + r),
    zpow_sub₀ hz]
  have e : q ^ ((j - r) ^ 2) * (q ^ ((r : ℤ) * (2 * r - 1)) * q ^ ((j - r + 1) * ((2 * r : ℕ) : ℤ)))
      = q ^ (j ^ 2 + 0 * j) * q ^ (((r ^ 2 + r : ℕ)) : ℤ) := by
    rw [← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
    congr 1; push_cast; ring
  rw [zpow_neg, zpow_natCast]
  calc _ = z ^ j / z ^ r * (q ^ ((j - r) ^ 2) * (q ^ ((r : ℤ) * (2 * r - 1)) *
        q ^ ((j - r + 1) * ((2 * r : ℕ) : ℤ)))) / (q; q)_(2 * r) := by ring
    _ = _ := by rw [e]; field_simp

lemma n77_u1_dT_inr (hq0 : q ≠ 0) (hz : z ≠ 0) (j : ℤ) (r : ℕ) :
    n77_u1_dT z q (n77_u1_eqv (Sum.inr (j, r))) =
      z ^ j * q ^ (j ^ 2 + 1 * j) *
        (z ^ (-(r : ℤ)) * q ^ (r ^ 2 + 2 * r + 1) / (q; q)_(2 * r + 1)) := by
  rw [n77_u1_eqv_inr, n77_u1_dT, eulerCoeff]
  simp only
  have hodd : Odd (2 * r + 1) := ⟨r, rfl⟩
  rw [hodd.neg_one_pow, hodd.neg_pow, ← zpow_natCast (q ^ (j - r + 1)), ← zpow_mul,
    ← zpow_natCast q ((2 * r + 1).choose 2), n77_u1_choose_odd,
    ← zpow_natCast q (r ^ 2 + 2 * r + 1), zpow_sub₀ hz]
  have e : q ^ ((j - r) ^ 2) *
      (q ^ ((r : ℤ) * (2 * r + 1)) * q ^ ((j - r + 1) * ((2 * r + 1 : ℕ) : ℤ)))
      = q ^ (j ^ 2 + 1 * j) * q ^ (((r ^ 2 + 2 * r + 1 : ℕ)) : ℤ) := by
    rw [← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
    congr 1; push_cast; ring
  rw [zpow_neg, zpow_natCast]
  calc _ = z ^ j / z ^ r * (q ^ ((j - r) ^ 2) * (q ^ ((r : ℤ) * (2 * r + 1)) *
        q ^ ((j - r + 1) * ((2 * r + 1 : ℕ) : ℤ)))) / (q; q)_(2 * r + 1) := by ring
    _ = _ := by rw [e]; field_simp

/-- **The theta–`U` decomposition**: `(−q; q)_∞B₀(z) = Θ₀(z)U₀(z) + Θ₁(z)U₁(z)`. -/
theorem n77_u1_master (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    (-q; q)_∞ * n77_u1_B0 z q =
      n77_u1_Th0 z q * n77_u1_U0 z q + n77_u1_Th1 z q * n77_u1_U1 z q := by
  -- the two product series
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
  have HS : HasSum (n77_u1_dT z q ∘ n77_u1_eqv)
      (n77_u1_Th0 z q * n77_u1_U0 z q + n77_u1_Th1 z q * n77_u1_U1 z q) := by
    have e0 : n77_u1_dT z q ∘ n77_u1_eqv ∘ Sum.inl = fun p : ℤ × ℕ ↦
        (z ^ p.1 * q ^ (p.1 ^ 2 + 0 * p.1)) *
          (z ^ (-(p.2 : ℤ)) * q ^ (p.2 ^ 2 + p.2) / (q; q)_(2 * p.2)) :=
      funext fun p ↦ n77_u1_dT_inl hq0 hz p.1 p.2
    have e1 : n77_u1_dT z q ∘ n77_u1_eqv ∘ Sum.inr = fun p : ℤ × ℕ ↦
        (z ^ p.1 * q ^ (p.1 ^ 2 + 1 * p.1)) *
          (z ^ (-(p.2 : ℤ)) * q ^ (p.2 ^ 2 + 2 * p.2 + 1) / (q; q)_(2 * p.2 + 1)) :=
      funext fun p ↦ n77_u1_dT_inr hq0 hz p.1 p.2
    refine HasSum.sum ?_ ?_
    · rw [Function.comp_assoc, e0]; exact H0
    · rw [Function.comp_assoc, e1]; exact H1
  have HT := (n77_u1_eqv.hasSum_iff).1 HS
  -- the fibres
  have hfib : ∀ k : ℤ, HasSum (fun m : ℕ ↦ n77_u1_dT z q (k, m))
      ((-q; q)_∞ * n77_u1_bt z q k) := fun k ↦ by
    have h := (hasSum_qPochhammerInf_euler hq0 hq (-q ^ (k + 1))).mul_left (z ^ k * q ^ (k ^ 2))
    have e : (-q; q)_∞ * n77_u1_bt z q k = z ^ k * q ^ (k ^ 2) * (-q ^ (k + 1); q)_∞ := by
      rw [n77_u1_bt, ← n77_u1_P_mul_inf hq0 hq k]
      have := n77_u1_P_ne hq0 hq k
      field_simp
    rw [e]; exact h
  have hB := HT.prod_fiberwise hfib
  rw [n77_u1_B0, ← tsum_mul_left]
  exact hB.tsum_eq

/-! ### The specialisations `z = −1`, `z = −q` -/

lemma n77_u1_neg_one_zpow_sq (j : ℤ) : ((-1 : ℂ) ^ j) * (-1 : ℂ) ^ j = 1 := by
  rw [← mul_zpow]; norm_num

lemma n77_u1_neg_one_zpow_natAbs (j : ℤ) : (-1 : ℂ) ^ j = (-1 : ℂ) ^ j.natAbs := by
  rcases j with n | n
  · simp
  · rw [zpow_negSucc, Int.natAbs_negSucc, ← inv_pow, inv_neg_one]

lemma n77_u1_zpow_sq_natAbs (j : ℤ) : q ^ (j ^ 2) = q ^ (j.natAbs ^ 2) := by
  rw [← zpow_natCast, Nat.cast_pow, Int.natAbs_sq]

/-- `Σ_{j∈ℤ} (−1)ʲq^{j²+j} = 0`. -/
lemma n77_u1_alt_zero (hq : ‖q‖ < 1) : ∑' j : ℤ, (-1 : ℂ) ^ j * q ^ (j ^ 2 + j) = 0 := by
  set f : ℤ → ℂ := fun j ↦ (-1 : ℂ) ^ j * q ^ (j ^ 2 + j) with hf
  have hs : Summable f := by
    have := (n77_u1_summable_th (z := -1) hq 1 (Or.inr rfl)).of_norm
    simpa [hf] using this
  let σ : ℤ ≃ ℤ := (Equiv.neg ℤ).trans (Equiv.addRight (-1))
  have hσ : ∀ j, f (σ j) = -f j := fun j ↦ by
    simp only [hf, σ, Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]
    have e1 : (-j + -1) ^ 2 + (-j + -1) = j ^ 2 + j := by ring
    have e2 : (-1 : ℂ) ^ (-j + -1) = -(-1 : ℂ) ^ j := by
      rw [zpow_add₀ (by norm_num), zpow_neg, zpow_neg, zpow_one, ← inv_zpow, inv_neg_one]
      ring
    rw [e1, e2]; ring
  have h := σ.tsum_eq f
  simp only [hσ, tsum_neg] at h
  linear_combination (-1 / 2 : ℂ) * h

lemma n77_u1_Th0_neg_one (hq : ‖q‖ < 1) : n77_u1_Th0 (-1) q = (q; q)_∞ / (-q; q)_∞ := by
  rw [← theta4_eq_qPochhammerInf_div hq, theta4_nat_eq_tsum_int hq, n77_u1_Th0]
  exact tsum_congr fun j ↦ by rw [n77_u1_neg_one_zpow_natAbs, n77_u1_zpow_sq_natAbs]

lemma n77_u1_Th1_neg_one (hq : ‖q‖ < 1) : n77_u1_Th1 (-1) q = 0 := n77_u1_alt_zero hq

lemma n77_u1_neg_q_zpow (j : ℤ) : (-q) ^ j = (-1 : ℂ) ^ j * q ^ j := by
  rw [neg_eq_neg_one_mul, mul_zpow]

lemma n77_u1_Th0_neg_q (hq0 : q ≠ 0) (hq : ‖q‖ < 1) : n77_u1_Th0 (-q) q = 0 := by
  rw [n77_u1_Th0, ← n77_u1_alt_zero hq]
  exact tsum_congr fun j ↦ by
    rw [n77_u1_neg_q_zpow, mul_assoc, ← zpow_add₀ hq0, add_comm j]

lemma n77_u1_Th1_neg_q (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_u1_Th1 (-q) q = -q⁻¹ * ((q; q)_∞ / (-q; q)_∞) := by
  rw [n77_u1_Th1, ← n77_u1_Th0_neg_one hq, n77_u1_Th0,
    ← (Equiv.addRight (1 : ℤ)).tsum_eq (fun j : ℤ ↦ (-1 : ℂ) ^ j * q ^ (j ^ 2)), ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  simp only [Equiv.coe_addRight]
  rw [n77_u1_neg_q_zpow, zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0),
    show (j + 1) ^ 2 = (j ^ 2 + j) + j + 1 by ring, zpow_add_one₀ hq0, zpow_add₀ hq0]
  field_simp
  rw [← zpow_natCast (q ^ j) 2, ← zpow_mul, ← zpow_add₀ hq0]
  congr 1; push_cast; ring

lemma n77_u1_U0_neg_one : n77_u1_U0 (-1) q =
    ∑' r : ℕ, (-1 : ℂ) ^ r * q ^ (r ^ 2 + r) / (q; q)_(2 * r) := by
  refine tsum_congr fun r ↦ ?_
  rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg_one]

lemma n77_u1_U1_neg_q (hq0 : q ≠ 0) : n77_u1_U1 (-q) q =
    q * ∑' r : ℕ, (-1 : ℂ) ^ r * q ^ (r ^ 2 + r) / (q; q)_(2 * r + 1) := by
  rw [n77_u1_U1, ← tsum_mul_left]
  refine tsum_congr fun r ↦ ?_
  rw [zpow_neg, zpow_natCast, neg_eq_neg_one_mul, mul_pow, show r ^ 2 + 2 * r + 1 =
    (r ^ 2 + r) + r + 1 by ring, pow_add, pow_add, pow_one]
  have : ((-1 : ℂ) ^ r)⁻¹ = (-1) ^ r := by rw [← inv_pow, inv_neg_one]
  rw [mul_inv, this]
  field_simp

/-- **v282 Lemma P392 (3).** For `0 < |q| < 1` and `z ≠ 0`,
`B₀(z; q) = (Θ₀(z; q)U₀(z; q) + Θ₁(z; q)U₁(z; q))/(−q; q)_∞`. At `z = −1` and `z = −q`:
`B₀(−1) = f(−1) − 2qF(−q) = (q; q)_∞/(−q; q)_∞²·Σ_r (−1)^r q^{r²+r}/(q; q)_{2r}` and
`B₀(−q) = f(−q) − 2F(−1) = −(q; q)_∞/(−q; q)_∞²·Σ_r (−1)^r q^{r²+r}/(q; q)_{2r+1}`.

Scope: notation of `n77_u1_lemmaP392_1`; `Θ₀ = n77_u1_Th0`, `Θ₁ = n77_u1_Th1`, `U₀ = n77_u1_U0`,
`U₁ = n77_u1_U1`. In the text's notation `f(−1) = f₀*`, `f(−q) = f₁*`, `F(−1) = ψ₁*` and
`qF(−q) = ψ₀*` (the text's notation line has `−qF(−q; q) = ψ₀*`, a sign slip; with it the
stated `B₀(−1) = f₀* − 2ψ₀*` would be false).
[formalises: v282 Lemma P392 (3)] -/
theorem n77_u1_lemmaP392_3 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    n77_u1_B0 z q = ((-q; q)_∞)⁻¹ *
      (n77_u1_Th0 z q * n77_u1_U0 z q + n77_u1_Th1 z q * n77_u1_U1 z q) ∧
    n77_u1_B0 (-1) q = n77_u1_f (-1) q - 2 * (q * n21_F q (-q)) ∧
    n77_u1_B0 (-1) q = (q; q)_∞ / ((-q; q)_∞) ^ 2 *
      ∑' r : ℕ, (-1 : ℂ) ^ r * q ^ (r ^ 2 + r) / (q; q)_(2 * r) ∧
    n77_u1_B0 (-q) q = n77_u1_f (-q) q - 2 * n21_F q (-1) ∧
    n77_u1_B0 (-q) q = -((q; q)_∞ / ((-q; q)_∞) ^ 2) *
      ∑' r : ℕ, (-1 : ℂ) ^ r * q ^ (r ^ 2 + r) / (q; q)_(2 * r + 1) := by
  have hP := qPochhammerInf_neg_self_ne_zero hq
  have hm : ∀ w : ℂ, w ≠ 0 → n77_u1_B0 w q = ((-q; q)_∞)⁻¹ *
      (n77_u1_Th0 w q * n77_u1_U0 w q + n77_u1_Th1 w q * n77_u1_U1 w q) := fun w hw ↦ by
    rw [← n77_u1_master hq0 hq hw]; field_simp
  have h1 : (-1 : ℂ) ≠ 0 := by norm_num
  have hq' : -q ≠ 0 := neg_ne_zero.2 hq0
  refine ⟨hm z hz, ?_, ?_, ?_, ?_⟩
  · rw [n77_u1_B0_eq hq0 hq h1, show q / (-1 : ℂ) = -q by ring]; ring
  · rw [hm _ h1, n77_u1_Th0_neg_one hq, n77_u1_Th1_neg_one hq, n77_u1_U0_neg_one, zero_mul,
      add_zero]
    field_simp
  · rw [n77_u1_B0_eq hq0 hq hq', show q / -q = (-1 : ℂ) by field_simp]
    field_simp; ring
  · rw [hm _ hq', n77_u1_Th0_neg_q hq0 hq, n77_u1_Th1_neg_q hq0 hq, n77_u1_U1_neg_q hq0]
    field_simp
    ring

/-- **v282 Lemma P392.** Parts (1), (2), (3) together (see `n77_u1_lemmaP392_1`,
`n77_u1_lemmaP392_2`, `n77_u1_lemmaP392_3`).

Scope: for `0 < |q| < 1` and `z ≠ 0`, notation as in those theorems.
[formalises: v282 Lemma P392] -/
theorem n77_u1_lemmaP392 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    ((Summable fun k : ℤ ↦ ‖n77_u1_bt z q k‖) ∧ (Summable fun n : ℤ ↦ ‖n77_u1_Bt z q n‖) ∧
      n77_u1_B0 z q = n77_u1_f z q + 2 * q / z * n21_F q (q / z) ∧
      n77_u1_BB z q = 1 / (2 * z) * n77_u1_B0 (q / z) q ∧
      n77_u1_BB z q = n21_F q z + 1 / (2 * z) * n77_u1_f (q / z) q) ∧
    (n77_u1_B0 z q + n77_u1_B0 (q * z) q - q * z * n77_u1_B0 (q ^ 2 * z) q = 0 ∧
      n77_u1_BB z q - q * z * n77_u1_BB (q * z) q - q ^ 2 * z * n77_u1_BB (q ^ 2 * z) q = 0 ∧
      n77_u1_f z q + n77_u1_f (q * z) q - q * z * n77_u1_f (q ^ 2 * z) q = 2) ∧
    (n77_u1_B0 z q = ((-q; q)_∞)⁻¹ *
        (n77_u1_Th0 z q * n77_u1_U0 z q + n77_u1_Th1 z q * n77_u1_U1 z q) ∧
      n77_u1_B0 (-1) q = n77_u1_f (-1) q - 2 * (q * n21_F q (-q)) ∧
      n77_u1_B0 (-1) q = (q; q)_∞ / ((-q; q)_∞) ^ 2 *
        ∑' r : ℕ, (-1 : ℂ) ^ r * q ^ (r ^ 2 + r) / (q; q)_(2 * r) ∧
      n77_u1_B0 (-q) q = n77_u1_f (-q) q - 2 * n21_F q (-1) ∧
      n77_u1_B0 (-q) q = -((q; q)_∞ / ((-q; q)_∞) ^ 2) *
        ∑' r : ℕ, (-1 : ℂ) ^ r * q ^ (r ^ 2 + r) / (q; q)_(2 * r + 1)) :=
  ⟨n77_u1_lemmaP392_1 hq0 hq hz, n77_u1_lemmaP392_2 hq0 hq hz, n77_u1_lemmaP392_3 hq0 hq hz⟩

end MockTheta.N77
