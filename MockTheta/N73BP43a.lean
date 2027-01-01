module

public import MockTheta.N73BT70
public import MockTheta.V75P43
public import MockTheta.N20I2aLev
public import QSeries.Analytic.LaurentEvalPochPow
public import QSeries.Analytic.LaurentEvalExpand
import Mathlib.Tactic

/-!
# v75 Lemma P43 for complex `|r| < 1`, and Theorem 70 without hypotheses

Lemma P43 of v75 is proved as an identity in `ℂ⸨X⸩`, `X = r^{1/2}` (`V75.lemmaP43`). Here it is
evaluated at `t` with `0 < |t| < 1`, `r = t²`, in the sense of `QSeries.Analytic.LEv`: the
bilateral sums `𝒰_j` split into their halves `n ≥ 0` (`u`, `v`, `n37_F`) and `n < 0` (`ǔ`, `v̌`,
`n73b_uc`, `n73b_vc`), all terms evaluate with norm sums `≤ |t|ⁿ/(|t|; |t|)_∞`
(`QSeries.Analytic.LEv.inv_qPochhammer_C_pow_le`), and `(−r; r²)_∞`, `(r²; r²)_∞` evaluate by
`X ↦ X²`, `X ↦ X⁴` from `(−X; X²)_∞`, `(X; X)_∞`.

* `n73b_P43_t`: `(−r; r²)²_∞(u − ǔ) = (r²; r²)_∞A₁`, `(−r; r²)²_∞·r(v − v̌) = −(r²; r²)_∞A₂`;
* `n73b_lemmaP43_analytic`: the hypothesis `hP43` of `n73b_theorem70`, `𝔟 = 𝔣^{−2}·D₊`;
* `n73b_theorem70_whole`: **Theorem 70** of v75.
-/

@[expose] public section

open Complex Finset Filter WithZero QSeries.Analytic Matrix
open scoped QTheory LaurentSeries Real

noncomputable section

namespace MockTheta.N73

open MockTheta.Theorem31 MockTheta.V75 MockTheta.N20 MockTheta.N37 MockTheta.N54 MockTheta.N58
  MockTheta.N61 MockTheta.Z9 QSeries.Identities QSeries.Modular

/-! ### Formal rewriting -/

lemma n73b_rr_pow (m : ℕ) :
    (rr : ℂ⸨X⸩) ^ m = (HahnSeries.single 1 1 : ℂ⸨X⸩) ^ (2 * m) := by
  rw [rr, pp, ← pow_mul]

lemma n73b_P_eq (n : ℕ) : (-(rr : ℂ⸨X⸩); (rr : ℂ⸨X⸩) ^ 2)_n =
    (HahnSeries.C (-1 : ℂ) * (HahnSeries.single 1 1 : ℂ⸨X⸩) ^ 2;
      (HahnSeries.single 1 1 : ℂ⸨X⸩) ^ 4)_n := by
  rw [map_neg, map_one, neg_one_mul, rr, pp, ← pow_mul]

lemma n73b_Q_eq (n : ℕ) : ((rr : ℂ⸨X⸩) ^ 2; (rr : ℂ⸨X⸩) ^ 2)_n =
    (HahnSeries.C (1 : ℂ) * (HahnSeries.single 1 1 : ℂ⸨X⸩) ^ 4;
      (HahnSeries.single 1 1 : ℂ⸨X⸩) ^ 4)_n := by
  rw [map_one, one_mul, rr, pp, ← pow_mul]

lemma n73b_neg_one_pow (k : ℕ) : (-1 : ℂ⸨X⸩) ^ k = HahnSeries.C ((-1 : ℂ) ^ k) := by
  rw [map_pow, map_neg, map_one]

/-- The terms `n ≥ 0` of `𝒰₀`. -/
lemma n73b_t0_nat (n : ℕ) : ve_t 0 (n : ℤ) =
    (-1 : ℂ⸨X⸩) ^ n * (rr : ℂ⸨X⸩) ^ (n * (n + 1)) * (-(rr : ℂ⸨X⸩); (rr : ℂ⸨X⸩) ^ 2)_n := by
  rw [ve_t, ve_P_nat, zpow_natCast,
    show 2 * (0 : ℤ) * n + n * (n + 1) = ((n * (n + 1) : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast]

/-- The terms `n < 0` of `𝒰₀`. -/
lemma n73b_t0_neg (k : ℕ) : ve_t 0 (-((k : ℤ) + 1)) =
    -((-1 : ℂ⸨X⸩) ^ k * (rr : ℂ⸨X⸩) ^ (2 * k ^ 2 + 3 * k + 1) *
      ((-(rr : ℂ⸨X⸩); (rr : ℂ⸨X⸩) ^ 2)_(k + 1))⁻¹) := by
  rw [ve_t, show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, ve_P_neg _ (by omega),
    ve_neg_one_zpow_neg, zpow_natCast,
    show 2 * (0 : ℤ) * -((k + 1 : ℕ) : ℤ) + -((k + 1 : ℕ) : ℤ) * (-((k + 1 : ℕ) : ℤ) + 1) =
      ((k * (k + 1) : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    show 2 * k ^ 2 + 3 * k + 1 = k * (k + 1) + (k + 1) ^ 2 by ring, pow_add, pow_succ]
  ring

/-- The terms `n ≥ 0` of `r·𝒰₁`. -/
lemma n73b_t1_nat (n : ℕ) : (rr : ℂ⸨X⸩) * ve_t 1 (n : ℤ) =
    (-1 : ℂ⸨X⸩) ^ n * (rr : ℂ⸨X⸩) ^ (n * (n + 1) + 2 * n + 1) *
      (-(rr : ℂ⸨X⸩); (rr : ℂ⸨X⸩) ^ 2)_n := by
  rw [ve_t, ve_P_nat, zpow_natCast,
    show 2 * (1 : ℤ) * n + n * (n + 1) = ((n * (n + 1) + 2 * n : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, pow_succ]
  ring

/-- The terms `n < 0` of `r·𝒰₁`. -/
lemma n73b_t1_neg (k : ℕ) : (rr : ℂ⸨X⸩) * ve_t 1 (-((k : ℤ) + 1)) =
    -((-1 : ℂ⸨X⸩) ^ k * (rr : ℂ⸨X⸩) ^ (2 * k ^ 2 + k) *
      ((-(rr : ℂ⸨X⸩); (rr : ℂ⸨X⸩) ^ 2)_(k + 1))⁻¹) := by
  have hr := ve_rr_ne (K := ℂ)
  rw [ve_t, show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, ve_P_neg _ (by omega),
    ve_neg_one_zpow_neg, zpow_natCast]
  have e : (rr : ℂ⸨X⸩) * rr ^ (2 * (1 : ℤ) * -((k + 1 : ℕ) : ℤ) +
      -((k + 1 : ℕ) : ℤ) * (-((k + 1 : ℕ) : ℤ) + 1)) * rr ^ ((k + 1) ^ 2) =
      rr ^ (2 * k ^ 2 + k) := by
    rw [← zpow_natCast, ← zpow_natCast rr (2 * k ^ 2 + k), ← zpow_one_add₀ hr,
      ← zpow_add₀ hr]
    congr 1; push_cast; ring
  rw [pow_succ, div_eq_mul_inv, ← e]
  ring

/-! ### Formal summation -/

lemma n73b_p43_split (j : ℤ) :
    HasSum (fun n : ℕ ↦ (ve_t j (n : ℤ) : ℂ⸨X⸩)) (∑' n : ℕ, ve_t j (n : ℤ)) ∧
      HasSum (fun k : ℕ ↦ (ve_t j (-((k : ℤ) + 1)) : ℂ⸨X⸩))
        (∑' k : ℕ, ve_t j (-((k : ℤ) + 1))) ∧
      (ve_U j : ℂ⸨X⸩) = ∑' n : ℕ, ve_t j (n : ℤ) + ∑' k : ℕ, ve_t j (-((k : ℤ) + 1)) := by
  have hs := ve_summable_t (K := ℂ) j
  have h1 : Summable (fun n : ℕ ↦ (ve_t j (n : ℤ) : ℂ⸨X⸩)) :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (hs.tendsto_cofinite_zero.comp Nat.cast_injective.tendsto_cofinite)
  have hinj : Function.Injective (fun k : ℕ ↦ -((k : ℤ) + 1)) := fun a b h ↦ by
    simp only [neg_inj, add_left_inj, Nat.cast_inj] at h; exact h
  have h2 : Summable (fun k : ℕ ↦ (ve_t j (-((k : ℤ) + 1)) : ℂ⸨X⸩)) :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (hs.tendsto_cofinite_zero.comp hinj.tendsto_cofinite)
  refine ⟨h1.hasSum, h2.hasSum, ?_⟩
  rw [ve_U]; exact (h1.hasSum.of_nat_of_neg_add_one h2.hasSum).tsum_eq

lemma n73b_summable_A (e : ℕ → ℤ) (g : ℕ → ℕ) (hg : ∀ m, m ≤ g m) :
    Summable (fun m : ℕ ↦ (e m : ℂ⸨X⸩) * (rr : ℂ⸨X⸩) ^ g m / ((rr : ℂ⸨X⸩) ^ 2; rr ^ 2)_m) := by
  refine ve_summable (fun m ↦ 2 * (g m : ℤ)) ?_ fun m ↦ ?_
  · rw [Nat.cofinite_eq_atTop]
    exact tendsto_atTop_mono (fun m ↦ by have := hg m; omega) tendsto_natCast_atTop_atTop
  · rw [map_div₀, map_mul, ve_v_qPoch_rr2, div_one, ve_v_rr_pow]
    have h1 : Valued.v ((e m : ℤ) : ℂ⸨X⸩) ≤ 1 := by
      rw [← map_intCast (HahnSeries.C (Γ := ℤ) (R := ℂ))]; exact ve_v_C _
    calc Valued.v ((e m : ℤ) : ℂ⸨X⸩) * WithZero.exp (-(2 * (g m : ℤ)))
        ≤ 1 * WithZero.exp (-(2 * (g m : ℤ))) := by gcongr
      _ = WithZero.exp (-(2 * (g m : ℤ))) := one_mul _

/-- The formal identities: `(−r; r²)²_∞·𝒰₀ = (r²; r²)_∞A₁`, `(−r; r²)²_∞·r𝒰₁ = −(r²; r²)_∞A₂`. -/
lemma n73b_formal :
    (ve_Pinf : ℂ⸨X⸩) ^ 2 * ve_U 0 = ((rr : ℂ⸨X⸩) ^ 2; rr ^ 2)_∞ * ve_A1 ∧
      (ve_Pinf : ℂ⸨X⸩) ^ 2 * ((rr : ℂ⸨X⸩) * ve_U 1) =
        -(((rr : ℂ⸨X⸩) ^ 2; rr ^ 2)_∞ * ve_A2) := by
  obtain ⟨h1, h2⟩ := lemmaP43 (K := ℂ) Complex.I_sq two_ne_zero
  have e0 := ve_bU_eq (K := ℂ) 0
  have e1 := ve_bU_eq (K := ℂ) 1
  simp only [mul_zero, mul_one, zpow_ofNat, pow_zero] at e0 e1
  rw [e0, ve_vth_weber] at h1
  rw [e1, ve_vth_weber] at h2
  have hP := ve_Pinf_ne (K := ℂ)
  have hr := ve_rr_ne (K := ℂ)
  constructor
  · rw [h1]; field_simp
  · rw [h2]; field_simp

/-! ### Evaluation of the terms -/

variable {t : ℂ}

/-- A monomial `σ·x^m` times a series evaluating with norm sum `K`: norm sum `K·|t|ⁿ`, `n ≤ m`. -/
lemma n73b_lev_mon (ht : ‖t‖ < 1) {σ : ℂ} (hσ : ‖σ‖ ≤ 1) {m n : ℕ} (hmn : n ≤ m)
    {F : ℂ⸨X⸩} {v : ℂ} {K : ℝ} (hF : LEv F t v K) :
    LEv (HahnSeries.C σ * (HahnSeries.single 1 1 : ℂ⸨X⸩) ^ m * F) t (σ * t ^ m * v)
      (K * ‖t‖ ^ n) := by
  refine (((LEv.C σ t).mul (LEv.X_pow t m)).mul hF).mono ?_
  have hK := hF.nonneg
  have h1 : ‖t‖ ^ m ≤ ‖t‖ ^ n := pow_le_pow_of_le_one (norm_nonneg _) ht.le hmn
  calc ‖σ‖ * ‖t‖ ^ m * K ≤ 1 * ‖t‖ ^ n * K := by gcongr
    _ = K * ‖t‖ ^ n := by ring

lemma n73b_val_P (k m j : ℕ) :
    (-1 : ℂ) ^ k * t ^ (2 * m) * (-1 * t ^ 2; t ^ 4)_j =
      (-1) ^ k * (t ^ 2) ^ m * (-(t ^ 2); (t ^ 2) ^ 2)_j := by
  rw [← pow_mul, ← pow_mul, neg_one_mul]

/-- `(−1)ᵏ r^m (−r; r²)_j` evaluated at `t`, `r = t²`. -/
lemma n73b_lev_P (ht : ‖t‖ < 1) (k m j n : ℕ) (hn : n ≤ 2 * m) :
    LEv ((-1 : ℂ⸨X⸩) ^ k * (rr : ℂ⸨X⸩) ^ m * (-(rr : ℂ⸨X⸩); (rr : ℂ⸨X⸩) ^ 2)_j) t
      ((-1) ^ k * (t ^ 2) ^ m * (-(t ^ 2); (t ^ 2) ^ 2)_j)
      ((qPochhammerInf ‖t‖ ‖t‖)⁻¹ * ‖t‖ ^ n) := by
  have h := n73b_lev_mon ht (σ := (-1) ^ k) (by simp) hn
    (LEv.qPochhammer_C_pow_le (c := -1) (by simp) ht (a := 2) (d := 4) (by norm_num)
      (by norm_num) j)
  rw [n73b_val_P] at h
  rwa [n73b_neg_one_pow, n73b_rr_pow, n73b_P_eq]

/-- `(−1)ᵏ r^m/(−r; r²)_j` evaluated at `t`, `r = t²`. -/
lemma n73b_lev_Pinv (ht : ‖t‖ < 1) (k m j n : ℕ) (hn : n ≤ 2 * m) :
    LEv ((-1 : ℂ⸨X⸩) ^ k * (rr : ℂ⸨X⸩) ^ m * ((-(rr : ℂ⸨X⸩); (rr : ℂ⸨X⸩) ^ 2)_j)⁻¹) t
      ((-1) ^ k * (t ^ 2) ^ m / (-(t ^ 2); (t ^ 2) ^ 2)_j)
      ((qPochhammerInf ‖t‖ ‖t‖)⁻¹ * ‖t‖ ^ n) := by
  have h := n73b_lev_mon ht (σ := (-1) ^ k) (by simp) hn
    (LEv.inv_qPochhammer_C_pow_le (c := -1) (by simp) ht (a := 2) (d := 4) (by norm_num)
      (by norm_num) j)
  have ev : (-1 : ℂ) ^ k * t ^ (2 * m) * ((-1 * t ^ 2; t ^ 4)_j)⁻¹ =
      (-1) ^ k * (t ^ 2) ^ m / (-(t ^ 2); (t ^ 2) ^ 2)_j := by
    rw [div_eq_mul_inv, ← pow_mul, ← pow_mul, neg_one_mul]
  rw [ev] at h
  rwa [n73b_neg_one_pow, n73b_rr_pow, n73b_P_eq]

/-- `e·r^m/(r²; r²)_j` evaluated at `t`, `r = t²`, for an integer `|e| ≤ 1`. -/
lemma n73b_lev_A (ht : ‖t‖ < 1) (e : ℤ) (he : ‖(e : ℂ)‖ ≤ 1) (m j n : ℕ) (hn : n ≤ 2 * m) :
    LEv ((e : ℂ⸨X⸩) * (rr : ℂ⸨X⸩) ^ m / ((rr : ℂ⸨X⸩) ^ 2; (rr : ℂ⸨X⸩) ^ 2)_j) t
      ((e : ℂ) * (t ^ 2) ^ m / qPochhammer ((t ^ 2) ^ 2) ((t ^ 2) ^ 2) j)
      ((qPochhammerInf ‖t‖ ‖t‖)⁻¹ * ‖t‖ ^ n) := by
  have h := n73b_lev_mon ht (σ := (e : ℂ)) he hn
    (LEv.inv_qPochhammer_C_pow_le (c := 1) (by simp) ht (a := 4) (d := 4) (by norm_num)
      (by norm_num) j)
  have ev : (e : ℂ) * t ^ (2 * m) * ((1 * t ^ 4; t ^ 4)_j)⁻¹ =
      (e : ℂ) * (t ^ 2) ^ m / qPochhammer ((t ^ 2) ^ 2) ((t ^ 2) ^ 2) j := by
    rw [div_eq_mul_inv, ← pow_mul, ← pow_mul, one_mul]
  rw [ev] at h
  rwa [div_eq_mul_inv, ← map_intCast (HahnSeries.C (Γ := ℤ) (R := ℂ)), n73b_rr_pow, n73b_Q_eq]

/-! ### The infinite products -/

lemma n73b_lev_Pinf (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    ∃ B, LEv (ve_Pinf : ℂ⸨X⸩) t (qPochhammerInf (-(t ^ 2)) ((t ^ 2) ^ 2)) B := by
  have e : (ve_Pinf : ℂ⸨X⸩) = expandL 2 ((-(pp : ℂ⸨X⸩); pp ^ 2)_∞) := by
    have hx : expandL 2 (pp : ℂ⸨X⸩) = pp ^ 2 := expandL_X
    have h2 : IsTopologicallyNilpotent ((pp : ℂ⸨X⸩) ^ 2) := by
      exact isTopologicallyNilpotent_of_valuation_le (by
        rw [map_pow, v_pp, ← WithZero.exp_nsmul, WithZero.exp_le_exp]; norm_num)
    rw [expandL_qPochhammerInf _ h2, map_neg, map_pow, hx]
    rfl
  have ht2 : ‖t ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ht two_ne_zero
  obtain ⟨B, h⟩ := n20a_lev_Pi (pow_ne_zero 2 ht0) ht2
  exact ⟨B, e ▸ LEv.expandL_iff.mpr h⟩

lemma n73b_lev_E (ht : ‖t‖ < 1) :
    ∃ B, LEv (((rr : ℂ⸨X⸩) ^ 2; (rr : ℂ⸨X⸩) ^ 2)_∞) t
      (qPochhammerInf ((t ^ 2) ^ 2) ((t ^ 2) ^ 2)) B := by
  have hx : IsTopologicallyNilpotent (HahnSeries.single 1 1 : ℂ⸨X⸩) :=
    isTopologicallyNilpotent_of_valuation_le v_single_one_le
  have e : ((rr : ℂ⸨X⸩) ^ 2; (rr : ℂ⸨X⸩) ^ 2)_∞ =
      expandL 4 (qPochhammerInf (HahnSeries.C 1 * HahnSeries.single 1 1)
        (HahnSeries.single 1 1)) := by
    rw [expandL_qPochhammerInf _ hx, map_mul, expandL_C, expandL_X, map_one, one_mul, rr, pp,
      ← pow_mul]
  have ht4 : ‖t ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ht (by norm_num)
  obtain ⟨B, h⟩ := LEv.qPochhammerInf_C (c := (1 : ℂ)) norm_one.le ht4
  rw [one_mul] at h
  have h' : LEv (qPochhammerInf (HahnSeries.C 1 * HahnSeries.single 1 1)
      (HahnSeries.single 1 1 : ℂ⸨X⸩)) (t ^ 4) (qPochhammerInf ((t ^ 2) ^ 2) ((t ^ 2) ^ 2)) B := by
    convert h using 2 <;> ring
  exact ⟨B, e ▸ LEv.expandL_iff.mpr h'⟩

/-! ### The four half sums and `A₁`, `A₂` -/

lemma n73b_lev_u (ht : ‖t‖ < 1) (n : ℕ) :
    LEv (ve_t 0 (n : ℤ) : ℂ⸨X⸩) t
      ((-1) ^ n * ((t ^ 2) ^ 2) ^ (n * (n + 1) / 2) * (-(t ^ 2); (t ^ 2) ^ 2)_n)
      ((qPochhammerInf ‖t‖ ‖t‖)⁻¹ * ‖t‖ ^ n) := by
  rw [n73b_t0_nat, ← pow_mul, n37_two_mul_tri]
  exact n73b_lev_P ht n _ n n (by nlinarith)

lemma n73b_lev_uc (ht : ‖t‖ < 1) (k : ℕ) :
    LEv (ve_t 0 (-((k : ℤ) + 1)) : ℂ⸨X⸩) t
      (-((-1) ^ k * (t ^ 2) ^ (2 * k ^ 2 + 3 * k + 1) / (-(t ^ 2); (t ^ 2) ^ 2)_(k + 1)))
      ((qPochhammerInf ‖t‖ ‖t‖)⁻¹ * ‖t‖ ^ k) := by
  rw [n73b_t0_neg]
  exact (n73b_lev_Pinv ht k _ (k + 1) k (by nlinarith)).neg

lemma n73b_lev_v (ht : ‖t‖ < 1) (n : ℕ) :
    LEv ((rr : ℂ⸨X⸩) * ve_t 1 (n : ℤ)) t
      (t ^ 2 * ((-((t ^ 2) ^ 2)) ^ n * ((t ^ 2) ^ 2) ^ (n * (n + 1) / 2) *
        (-(t ^ 2); (t ^ 2) ^ 2)_n))
      ((qPochhammerInf ‖t‖ ‖t‖)⁻¹ * ‖t‖ ^ n) := by
  rw [n73b_t1_nat]
  have h := n73b_lev_P ht n (n * (n + 1) + 2 * n + 1) n n (by nlinarith)
  convert h using 1
  rw [← pow_mul (t ^ 2) 2 (n * (n + 1) / 2), n37_two_mul_tri, neg_pow, ← pow_mul]
  ring

lemma n73b_lev_vc (ht : ‖t‖ < 1) (k : ℕ) :
    LEv ((rr : ℂ⸨X⸩) * ve_t 1 (-((k : ℤ) + 1))) t
      (-((-1) ^ k * (t ^ 2) ^ (2 * k ^ 2 + k) / (-(t ^ 2); (t ^ 2) ^ 2)_(k + 1)))
      ((qPochhammerInf ‖t‖ ‖t‖)⁻¹ * ‖t‖ ^ k) := by
  rw [n73b_t1_neg]
  exact (n73b_lev_Pinv ht k _ (k + 1) k (by nlinarith)).neg

lemma n73b_eps (m : ℕ) : n20_eps m = ((ve_eps m : ℤ) : ℂ) ∧
    n20_epsp m = ((ve_eps' m : ℤ) : ℂ) := by
  unfold n20_eps n20_epsp ve_eps ve_eps'
  rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with h | h | h | h <;>
    simp [h]

lemma n73b_norm_eps (m : ℕ) : ‖((ve_eps m : ℤ) : ℂ)‖ ≤ 1 ∧ ‖((ve_eps' m : ℤ) : ℂ)‖ ≤ 1 := by
  unfold ve_eps ve_eps'
  constructor <;> split_ifs <;> simp

lemma n73b_le_choose (m : ℕ) :
    m ≤ (m + 1).choose 2 + m ∧ m ≤ 2 * (m + 1).choose 2 ∧ m ≤ (m + 1).choose 2 := by
  have := ve_choose_two m
  refine ⟨by omega, ?_, ?_⟩ <;> zify <;> nlinarith

lemma n73b_lev_A1 (ht : ‖t‖ < 1) :
    ∃ B, LEv (ve_A1 : ℂ⸨X⸩) t (n20_A1 (t ^ 2)) B := by
  have hB : Summable (fun n : ℕ ↦ (qPochhammerInf ‖t‖ ‖t‖)⁻¹ * ‖t‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg _) ht).mul_left _
  have hs := n73b_summable_A (fun m ↦ ve_eps m) (fun m ↦ (m + 1).choose 2)
    (fun m ↦ (n73b_le_choose m).2.2)
  obtain ⟨h, -, -⟩ := LEv.hasSum hs.hasSum (fun m ↦ n73b_lev_A ht (ve_eps m)
    (n73b_norm_eps m).1 _ m m (n73b_le_choose m).2.1) hB
  rw [show (∑' m : ℕ, ((ve_eps m : ℤ) : ℂ) * (t ^ 2) ^ (m + 1).choose 2 /
      qPochhammer ((t ^ 2) ^ 2) ((t ^ 2) ^ 2) m) = n20_A1 (t ^ 2) from
    tsum_congr fun m ↦ by rw [(n73b_eps m).1]] at h
  rw [ve_A1]; exact ⟨_, h⟩

lemma n73b_lev_A2 (ht : ‖t‖ < 1) :
    ∃ B, LEv (ve_A2 : ℂ⸨X⸩) t (n54_d_A2 (t ^ 2)) B := by
  have hB : Summable (fun n : ℕ ↦ (qPochhammerInf ‖t‖ ‖t‖)⁻¹ * ‖t‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg _) ht).mul_left _
  have hs := n73b_summable_A (fun m ↦ ve_eps' m) (fun m ↦ (m + 1).choose 2 + m)
    (fun m ↦ (n73b_le_choose m).1)
  obtain ⟨h, -, -⟩ := LEv.hasSum hs.hasSum (fun m ↦ n73b_lev_A ht (ve_eps' m)
    (n73b_norm_eps m).2 _ m m (by have := (n73b_le_choose m).1; omega)) hB
  rw [show (∑' m : ℕ, ((ve_eps' m : ℤ) : ℂ) * (t ^ 2) ^ ((m + 1).choose 2 + m) /
      qPochhammer ((t ^ 2) ^ 2) ((t ^ 2) ^ 2) m) = n54_d_A2 (t ^ 2) from
    tsum_congr fun m ↦ by rw [(n73b_eps m).2]] at h
  rw [ve_A2]; exact ⟨_, h⟩

/-! ### Lemma P43 at `r = t²` -/

/-- **Lemma P43** of v75 for `r = t²`, `0 < |t| < 1`:
`(−r; r²)²_∞(u − ǔ) = (r²; r²)_∞A₁` and `(−r; r²)²_∞(r·v − r·v̌) = −(r²; r²)_∞A₂`. -/
theorem n73b_P43_t (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    qPochhammerInf (-(t ^ 2)) ((t ^ 2) ^ 2) ^ 2 *
        (n37_F (-1) (-(t ^ 2)) ((t ^ 2) ^ 2) - n73b_uc (t ^ 2)) =
      qPochhammerInf ((t ^ 2) ^ 2) ((t ^ 2) ^ 2) * n20_A1 (t ^ 2) ∧
    qPochhammerInf (-(t ^ 2)) ((t ^ 2) ^ 2) ^ 2 *
        (t ^ 2 * n37_F (-((t ^ 2) ^ 2)) (-(t ^ 2)) ((t ^ 2) ^ 2) - t ^ 2 * n73b_vc (t ^ 2)) =
      -(qPochhammerInf ((t ^ 2) ^ 2) ((t ^ 2) ^ 2) * n54_d_A2 (t ^ 2)) := by
  have hB : Summable (fun n : ℕ ↦ (qPochhammerInf ‖t‖ ‖t‖)⁻¹ * ‖t‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg _) ht).mul_left _
  obtain ⟨BP, hP⟩ := n73b_lev_Pinf ht0 ht
  obtain ⟨BE, hE⟩ := n73b_lev_E ht
  obtain ⟨B1, hA1⟩ := n73b_lev_A1 ht
  obtain ⟨B2, hA2⟩ := n73b_lev_A2 ht
  obtain ⟨F1, F2⟩ := n73b_formal
  obtain ⟨s1, s2, hU0⟩ := n73b_p43_split 0
  obtain ⟨s3, s4, hU1⟩ := n73b_p43_split 1
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
  constructor
  · have L1 := (LEv.hasSum s1 (n73b_lev_u ht) hB).1
    have L2 := (LEv.hasSum s2 (n73b_lev_uc ht) hB).1
    have LU := L1.add L2
    rw [← hU0] at LU
    have lhs := (hP.pow 2).mul LU
    rw [F1] at lhs
    have e := lhs.unique (hE.mul hA1)
    rw [tsum_neg] at e
    rw [← e, sub_eq_add_neg]
    rfl
  · have L3 := (LEv.hasSum (s3.mul_left (rr : ℂ⸨X⸩)) (n73b_lev_v ht) hB).1
    have L4 := (LEv.hasSum (s4.mul_left (rr : ℂ⸨X⸩)) (n73b_lev_vc ht) hB).1
    have LU := L3.add L4
    rw [← mul_add, ← hU1] at LU
    have lhs := (hP.pow 2).mul LU
    rw [F2] at lhs
    have e := lhs.unique (hE.mul hA2).neg
    rw [tsum_neg, tsum_mul_left] at e
    rw [← e, sub_eq_add_neg, n73b_vc, ← mul_assoc, mul_inv_cancel₀ ht2, one_mul]
    rfl

/-! ### The analytic form of Lemma P43 and Theorem 70 -/

lemma n73b_Pinf_ne {r : ℂ} (hr : ‖r‖ < 1) : qPochhammerInf (-r) (r ^ 2) ≠ 0 := by
  have hr2 : ‖r ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hr two_ne_zero
  refine qPochhammerInf_ne_zero _ hr2 fun i h ↦ ?_
  have h1 := congrArg norm h
  rw [norm_mul, norm_neg, norm_pow, norm_pow, norm_one] at h1
  have h3 : (‖r‖ ^ 2) ^ i ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith [norm_nonneg r])
  have h4 : 0 ≤ (‖r‖ ^ 2) ^ i := by positivity
  nlinarith [norm_nonneg r]

/-- `𝔣(τ)^{−2}·r^{−1/12}(r²; r²)_∞ = (r²; r²)_∞/(−r; r²)²_∞`, `r = e^{πiτ}`. -/
lemma n73b_weber (τ : ℂ) (hP : qPochhammerInf (-n54_d_r τ) (n54_d_r τ ^ 2) ≠ 0) :
    weberF τ ^ (-2 : ℤ) * n61_g τ = qPochhammerInf (n54_d_r τ ^ 2) (n54_d_r τ ^ 2) /
      qPochhammerInf (-n54_d_r τ) (n54_d_r τ ^ 2) ^ 2 := by
  unfold weberF n61_g
  have hq2 : qOf (τ / 2) = n54_d_r τ := by unfold qOf n54_d_r; congr 1; ring
  have hq : qOf τ = n54_d_r τ ^ 2 := by
    rw [← hq2, qOf, qOf, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have ha : qOf (-τ / 48) ^ 2 = cexp (-(π * I * τ / 12)) := by
    rw [qOf, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have ha0 : qOf (-(τ / 48)) ≠ 0 := Complex.exp_ne_zero _
  rw [hq2, hq, mul_zpow, show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, _root_.zpow_neg,
    _root_.zpow_neg, zpow_natCast, zpow_natCast, ← ha]
  field_simp

/-- **Lemma P43** of v75 in the analytic form used by Theorem 70: for `Im τ > 0`,
`𝔟 = (𝒰(−1), 𝒰(−r²)) = w − w̌` equals `𝔣^{−2}·D₊`, `r = e^{πiτ}`. -/
theorem n73b_lemmaP43_analytic :
    ∀ τ : ℂ, 0 < τ.im → n73b_t70_b τ = weberF τ ^ (-2 : ℤ) • n61_Dp τ := by
  intro τ hτ
  have hr : ‖n54_d_r τ‖ < 1 := n54_d_norm_rr hτ
  have hr0 : n54_d_r τ ≠ 0 := n54_d_r_ne τ
  have hP := n73b_Pinf_ne hr
  have hw := n73b_weber τ hP
  set t := qOf (τ / 4)
  have ht2 : t ^ 2 = n54_d_r τ := by
    simp only [t, qOf, n54_d_r]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have ht : ‖t‖ < 1 := norm_qOf_lt_one (by rw [Complex.div_ofNat_im]; positivity)
  have ht0 : t ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨e1, e2⟩ := n73b_P43_t ht0 ht
  rw [ht2] at e1 e2
  funext i
  fin_cases i
  · simp only [n73b_t70_b, n73b_t70_wc, n58_gp_w, n61_Dp, n54_d_Dhp, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Matrix.cons_val_zero]
    rw [← mul_assoc, hw]
    field_simp
    linear_combination e1
  · simp only [n73b_t70_b, n73b_t70_wc, n58_gp_w, n61_Dp, n54_d_Dhp, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [← mul_assoc, hw]
    field_simp
    linear_combination e2

/-- **Theorem 70** of v75. For `Im τ > 0`: `𝔟(τ) = M(τ)·𝔟(−1/τ)`, and
`w̌(r) = N(τ) + M(τ)·w̌(r̃)`.

Scope: as `n73b_theorem70`, with its hypothesis, the analytic form `𝔟 = 𝔣^{−2}·D₊` of Lemma P43,
proved (`n73b_lemmaP43_analytic`, the formal `V75.lemmaP43` evaluated at `r = e^{πiτ}`). No
hypotheses. The Corollary (the scalar form) is not formalised here.
[formalises: v75 Theorem 70] -/
theorem n73b_theorem70_whole :
    ∀ τ : ℂ, 0 < τ.im →
      n73b_t70_b τ = n54_d_M τ *ᵥ n73b_t70_b (-1 / τ) ∧
        n73b_t70_wc τ = n58_gp_N τ + n54_d_M τ *ᵥ n73b_t70_wc (-1 / τ) :=
  n73b_theorem70 n73b_lemmaP43_analytic

end MockTheta.N73
