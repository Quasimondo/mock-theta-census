module

public import MockTheta.N74EM35
import Mathlib.Tactic

/-!
# Observation M35 (b) of v148: the single sums of `k = 2` with `c`, `π`, `π̃` below `Q¹²⁰`

`𝔲₊[x] = Σ_i Q^{i²−i}x_{2i}/(Q)_{2i}` and `𝔲₋[x] = Σ_i Q^{i²}x_{2i+1}/(Q)_{2i+1}` (`n74_e_uP`,
`n74_e_uM`, as sums in `ℤ[[Q]]`). Below `Q¹²⁰` only `i ≤ 11` contributes, and `1/(Q)_m` agrees
with the product `V_m` of the truncated geometric series `Σ_{j≤120/k} Q^{jk}`, `k ≤ m`
(`n74_e_coeff_inv_qPoch`). The polynomials `U = Σ_i Q^{e_i}x·V` and `Σ_{|n|≤32}(−1)ⁿQ^{n(3n−1)/2}·U`
are evaluated at `Q = 2^{150}` modulo `2^{150·120}` and their balanced digits are checked by the
kernel (`n74_e_checkM35b_true`); the bound `tl₁₂₀(U) ≤ 2^{138}` makes the digits the coefficients.
-/

@[expose] public section

open Polynomial Finset QSeries.KronInt Filter
open scoped QTheory PowerSeries PowerSeries.DiscreteTopology

namespace MockTheta.N74

/-! ### The six series -/

/-- `π_κ = π̃_κ − c_κ` (v148 §4). -/
noncomputable def n74_e_pi (κ : ℕ) : ℤ[X] := n74_e_pt κ - n74_e_c κ

/-- `𝔲₊[x] = Σ_i Q^{i²−i}x_{2i}/(Q)_{2i}` (v148 (b), v104). -/
noncomputable def n74_e_uP (x : ℕ → ℤ[X]) : ℤ⟦X⟧ :=
  ∑' i : ℕ, (x (2 * i) : ℤ⟦X⟧) * Ring.inverse ((PowerSeries.X; PowerSeries.X)_(2 * i)) *
    PowerSeries.X ^ (i * i - i)

/-- `𝔲₋[x] = Σ_i Q^{i²}x_{2i+1}/(Q)_{2i+1}` (v148 (b), v104). -/
noncomputable def n74_e_uM (x : ℕ → ℤ[X]) : ℤ⟦X⟧ :=
  ∑' i : ℕ, (x (2 * i + 1) : ℤ⟦X⟧) *
    Ring.inverse ((PowerSeries.X; PowerSeries.X)_(2 * i + 1)) * PowerSeries.X ^ (i * i)

/-- The claims of (b) for one series `F` with coefficient bound `b`: below `Q¹²⁰` the
coefficients of `(Q)∞·F` have absolute value `≤ b` and between 81 and 105 of them are nonzero,
and those of `F` have absolute value `< 4.75·10⁹`. -/
def n74_e_M35b (F : ℤ⟦X⟧) (b : ℕ) : Prop :=
  (∀ n < 120, |PowerSeries.coeff n ((PowerSeries.X; PowerSeries.X)_∞ * F)| ≤ (b : ℤ)) ∧
  81 ≤ ((List.range 120).filter fun n ↦
    PowerSeries.coeff n ((PowerSeries.X; PowerSeries.X)_∞ * F) ≠ 0).length ∧
  ((List.range 120).filter fun n ↦
    PowerSeries.coeff n ((PowerSeries.X; PowerSeries.X)_∞ * F) ≠ 0).length ≤ 105 ∧
  ∀ n < 120, |PowerSeries.coeff n F| < 4750000000

/-! ### Truncations -/

lemma n74_e_unb_P : Unbounded fun i : ℕ ↦ i * i - i := by
  rw [Unbounded.nat_def, Nat.cofinite_eq_atTop]
  refine tendsto_atTop_mono (fun i ↦ ?_) (tendsto_sub_atTop_nat 1)
  rcases i with _ | i
  · simp
  · rw [show (i + 1) * (i + 1) - (i + 1) = (i + 1) * i by rw [Nat.mul_succ]; omega]
    simpa using Nat.le_mul_of_pos_left i (Nat.succ_pos i)

lemma n74_e_unb_M : Unbounded fun i : ℕ ↦ i * i := by
  rw [Unbounded.nat_def, Nat.cofinite_eq_atTop]
  exact tendsto_atTop_mono (fun i ↦ Nat.le_mul_self i) tendsto_id

lemma n74_e_coeff_uP (x : ℕ → ℤ[X]) {d : ℕ} (hd : d < 120) :
    PowerSeries.coeff d (n74_e_uP x) = ∑ i ∈ range 12, PowerSeries.coeff d
      ((x (2 * i) : ℤ⟦X⟧) * Ring.inverse ((PowerSeries.X; PowerSeries.X)_(2 * i)) *
        PowerSeries.X ^ (i * i - i)) :=
  n74_e_unb_P.coeff_tsum_eq_sum _ d _ (fun i hi ↦ by
    have : 12 ≤ i := by simpa using hi
    have : 12 * i ≤ i * i := Nat.mul_le_mul_right i this
    omega)

lemma n74_e_coeff_uM (x : ℕ → ℤ[X]) {d : ℕ} (hd : d < 120) :
    PowerSeries.coeff d (n74_e_uM x) = ∑ i ∈ range 11, PowerSeries.coeff d
      ((x (2 * i + 1) : ℤ⟦X⟧) * Ring.inverse ((PowerSeries.X; PowerSeries.X)_(2 * i + 1)) *
        PowerSeries.X ^ (i * i)) :=
  n74_e_unb_M.coeff_tsum_eq_sum _ d _ (fun i hi ↦ by
    have : 11 ≤ i := by simpa using hi
    have : 11 * i ≤ i * i := Nat.mul_le_mul_right i this
    omega)

/-- `Σ_{j≤120/(k+1)} Q^{j(k+1)}`, the geometric series of `1/(1 − Q^{k+1})` below `Q¹²⁰`. -/
noncomputable def n74_e_G (k : ℕ) : ℤ[X] := ∑ j ∈ range (120 / (k + 1) + 1), X ^ (j * (k + 1))

/-- `V_m = Π_{k<m} n74_e_G k`, agreeing with `1/(Q)_m` below `Q¹²⁰`. -/
noncomputable def n74_e_V : ℕ → ℤ[X]
  | 0 => 1
  | m + 1 => n74_e_V m * n74_e_G m

lemma n74_e_G_mul (k : ℕ) : (1 - X ^ (k + 1)) * n74_e_G k =
    1 - X ^ ((120 / (k + 1) + 1) * (k + 1)) := by
  rw [n74_e_G, mul_sum]
  have : ∀ j ∈ range (120 / (k + 1) + 1), (1 - X ^ (k + 1)) * (X : ℤ[X]) ^ (j * (k + 1)) =
      X ^ (j * (k + 1)) - X ^ ((j + 1) * (k + 1)) := fun j _ ↦ by ring
  rw [sum_congr rfl this, sum_range_sub']
  simp

lemma n74_e_qPoch_coe (m : ℕ) : ((PowerSeries.X : ℤ⟦X⟧); PowerSeries.X)_m =
    ((∏ i ∈ range m, (1 - X ^ (i + 1)) : ℤ[X]) : ℤ⟦X⟧) := by
  rw [qPochhammer, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  refine prod_congr rfl fun i _ ↦ ?_
  simp [pow_succ']

lemma n74_e_qPoch_V (m : ℕ) :
    X ^ 120 ∣ (∏ i ∈ range m, (1 - X ^ (i + 1)) : ℤ[X]) * n74_e_V m - 1 := by
  induction m with
  | zero => simp [n74_e_V]
  | succ m ih =>
    rw [prod_range_succ, n74_e_V]
    have e : (∏ i ∈ range m, (1 - X ^ (i + 1)) : ℤ[X]) * (1 - X ^ (m + 1)) *
        (n74_e_V m * n74_e_G m) - 1 = ((∏ i ∈ range m, (1 - X ^ (i + 1)) : ℤ[X]) * n74_e_V m - 1) *
        ((1 - X ^ (m + 1)) * n74_e_G m) + ((1 - X ^ (m + 1)) * n74_e_G m - 1) := by ring
    rw [e, n74_e_G_mul]
    refine dvd_add (ih.mul_right _) ?_
    rw [sub_sub_cancel_left, dvd_neg]
    refine pow_dvd_pow X ?_
    have := Nat.lt_div_mul_add (a := 120) (b := m + 1) (by omega)
    rw [add_mul, one_mul]
    omega

/-- `1/(Q)_m` and `V_m` agree below `Q¹²⁰`. -/
lemma n74_e_coeff_inv_qPoch (m : ℕ) {d : ℕ} (hd : d < 120) :
    PowerSeries.coeff d (Ring.inverse ((PowerSeries.X; PowerSeries.X)_m : ℤ⟦X⟧)) =
      PowerSeries.coeff d ((n74_e_V m : ℤ[X]) : ℤ⟦X⟧) := by
  obtain ⟨E, hE⟩ := n74_e_qPoch_V m
  rw [n74_e_qPoch_coe]
  set P : ℤ[X] := ∏ i ∈ range m, (1 - X ^ (i + 1))
  have hu : IsUnit ((P : ℤ[X]) : ℤ⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe, coeff_zero_eq_eval_zero]
    have : P.eval 0 = 1 := by
      simp only [P, eval_prod, eval_sub, eval_one, eval_pow, eval_X]
      simp
    rw [this]; exact isUnit_one
  have hV : ((n74_e_V m : ℤ[X]) : ℤ⟦X⟧) = Ring.inverse ((P : ℤ[X]) : ℤ⟦X⟧) +
      PowerSeries.X ^ 120 * (Ring.inverse ((P : ℤ[X]) : ℤ⟦X⟧) * (E : ℤ⟦X⟧)) := by
    have h0 : P * n74_e_V m = 1 + X ^ 120 * E := by linear_combination hE
    have h1 : (P : ℤ⟦X⟧) * (n74_e_V m : ℤ⟦X⟧) = 1 + PowerSeries.X ^ 120 * (E : ℤ⟦X⟧) := by
      rw [← Polynomial.coe_mul, h0, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow,
        Polynomial.coe_X, Polynomial.coe_one]
    calc ((n74_e_V m : ℤ[X]) : ℤ⟦X⟧) = Ring.inverse (P : ℤ⟦X⟧) * ((P : ℤ⟦X⟧) *
          (n74_e_V m : ℤ⟦X⟧)) := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
      _ = _ := by rw [h1]; ring
  rw [hV, map_add, PowerSeries.coeff_X_pow_mul']
  simp only [show ¬ 120 ≤ d by omega, ↓reduceIte, add_zero]

/-- Below `Q¹²⁰`, `F·(1/(Q)_m)·Q^e` agrees with the polynomial `F·V_m·Q^e`. -/
lemma n74_e_coeff_term (A : ℤ[X]) (m e : ℕ) {d : ℕ} (hd : d < 120) :
    PowerSeries.coeff d ((A : ℤ⟦X⟧) * Ring.inverse ((PowerSeries.X; PowerSeries.X)_m) *
      PowerSeries.X ^ e) = (A * n74_e_V m * X ^ e).coeff d := by
  have h1 : ∀ j < 120, PowerSeries.coeff j ((A : ℤ⟦X⟧) *
      Ring.inverse ((PowerSeries.X; PowerSeries.X)_m)) =
      PowerSeries.coeff j ((A : ℤ⟦X⟧) * ((n74_e_V m : ℤ[X]) : ℤ⟦X⟧)) := fun j hj ↦ by
    rw [mul_comm, mul_comm (A : ℤ⟦X⟧)]
    exact n74_e_coeff_mul_congr (fun k hk ↦ n74_e_coeff_inv_qPoch m (by omega)) j hj
  rw [n74_e_coeff_mul_congr h1 d hd, ← Polynomial.coeff_coe, Polynomial.coe_mul,
    Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]

/-- The polynomial `U₊[x] = Σ_{i<12} x_{2i}V_{2i}Q^{i²−i}`. -/
noncomputable def n74_e_UP (x : ℕ → ℤ[X]) : ℤ[X] :=
  ∑ i ∈ range 12, x (2 * i) * n74_e_V (2 * i) * X ^ (i * i - i)

/-- The polynomial `U₋[x] = Σ_{i<11} x_{2i+1}V_{2i+1}Q^{i²}`. -/
noncomputable def n74_e_UM (x : ℕ → ℤ[X]) : ℤ[X] :=
  ∑ i ∈ range 11, x (2 * i + 1) * n74_e_V (2 * i + 1) * X ^ (i * i)

lemma n74_e_coeff_uP_UP (x : ℕ → ℤ[X]) {d : ℕ} (hd : d < 120) :
    PowerSeries.coeff d (n74_e_uP x) = (n74_e_UP x).coeff d := by
  rw [n74_e_coeff_uP x hd, n74_e_UP, finsetSum_coeff]
  exact sum_congr rfl fun i _ ↦ n74_e_coeff_term _ _ _ hd

lemma n74_e_coeff_uM_UM (x : ℕ → ℤ[X]) {d : ℕ} (hd : d < 120) :
    PowerSeries.coeff d (n74_e_uM x) = (n74_e_UM x).coeff d := by
  rw [n74_e_coeff_uM x hd, n74_e_UM, finsetSum_coeff]
  exact sum_congr rfl fun i _ ↦ n74_e_coeff_term _ _ _ hd

/-! ### Coefficient bounds -/

/-- `Π_{k<m}(120/(k+1) + 1)`. -/
def n74_e_Vb : ℕ → ℕ
  | 0 => 1
  | m + 1 => n74_e_Vb m * (120 / (m + 1) + 1)

lemma n74_e_tl_V (L : ℕ) : ∀ m, tl L (n74_e_V m) ≤ n74_e_Vb m
  | 0 => by simpa [n74_e_V, n74_e_Vb] using tl_one L
  | m + 1 => by
    rw [n74_e_V, n74_e_Vb]
    refine (tl_mul _ _ _).trans (Nat.mul_le_mul (n74_e_tl_V L m) ?_)
    refine (tl_sum _ _ _).trans ?_
    calc ∑ j ∈ range (120 / (m + 1) + 1), tl L ((X : ℤ[X]) ^ (j * (m + 1)))
        ≤ ∑ j ∈ range (120 / (m + 1) + 1), 1 := sum_le_sum fun j _ ↦ tl_X_pow L _
      _ = 120 / (m + 1) + 1 := by simp

lemma n74_e_Vb_le : ∀ m ≤ 23, n74_e_Vb m ≤ 2 ^ 87 := by decide +kernel

lemma n74_e_tl_pi (L n : ℕ) : tl L (n74_e_pi n) ≤ 2 * 4 ^ n :=
  (tl_sub L _ _).trans (by have := n74_e_tl_pt L n; have := n74_e_tl_c L n; omega)

lemma n74_e_tl_UP (x : ℕ → ℤ[X]) (hx : ∀ n ≤ 23, tl 120 (x n) ≤ 2 * 4 ^ 23) :
    tl 120 (n74_e_UP x) ≤ 2 ^ 138 := by
  refine (tl_sum _ _ _).trans ?_
  have : ∀ i ∈ range 12, tl 120 (x (2 * i) * n74_e_V (2 * i) * X ^ (i * i - i)) ≤
      2 * 4 ^ 23 * 2 ^ 87 := fun i hi ↦ by
    have hi' := mem_range.1 hi
    rw [mul_comm _ (X ^ _)]
    refine (tl_X_pow_mul _ _ _).trans ((tl_mul _ _ _).trans ?_)
    exact Nat.mul_le_mul (hx _ (by omega)) ((n74_e_tl_V _ _).trans (n74_e_Vb_le _ (by omega)))
  refine (sum_le_sum this).trans ?_
  simp only [sum_const, card_range, smul_eq_mul]
  norm_num

lemma n74_e_tl_UM (x : ℕ → ℤ[X]) (hx : ∀ n ≤ 23, tl 120 (x n) ≤ 2 * 4 ^ 23) :
    tl 120 (n74_e_UM x) ≤ 2 ^ 138 := by
  refine (tl_sum _ _ _).trans ?_
  have : ∀ i ∈ range 11, tl 120 (x (2 * i + 1) * n74_e_V (2 * i + 1) * X ^ (i * i)) ≤
      2 * 4 ^ 23 * 2 ^ 87 := fun i hi ↦ by
    have hi' := mem_range.1 hi
    rw [mul_comm _ (X ^ _)]
    refine (tl_X_pow_mul _ _ _).trans ((tl_mul _ _ _).trans ?_)
    exact Nat.mul_le_mul (hx _ (by omega)) ((n74_e_tl_V _ _).trans (n74_e_Vb_le _ (by omega)))
  refine (sum_le_sum this).trans ?_
  simp only [sum_const, card_range, smul_eq_mul]
  norm_num

/-! ### The transfer from digits to coefficients -/

/-- The checks on the digits of `u ≡ U(2^{150})` and of `w ≡ (Σ_{|n|≤32}…)·U(2^{150})`. -/
def n74_e_chk (u : ℕ) (b : ℕ) : Bool :=
  let w : ℤ := n74_e_pentv 150 32 * u % 2 ^ (150 * 120)
  (List.range 120).all (fun n ↦ decide ((digit 150 n w).natAbs ≤ b)) &&
  decide (81 ≤ ((List.range 120).filter fun n ↦ digit 150 n w ≠ 0).length) &&
  decide (((List.range 120).filter fun n ↦ digit 150 n w ≠ 0).length ≤ 105) &&
  (List.range 120).all (fun n ↦ decide ((digit 150 n u).natAbs < 4750000000))

set_option exponentiation.threshold 600 in
/-- Below `Q¹²⁰` the coefficients of `F` are the balanced digits of `u ≡ U(2^{150})`. -/
lemma n74_e_dig_of (F : ℤ⟦X⟧) (U : ℤ[X]) (hF : ∀ n < 120, PowerSeries.coeff n F = U.coeff n)
    (hU : tl 120 U ≤ 2 ^ 138) (u : ℕ) (hu : U.eval (2 ^ 150) ≡ u [ZMOD 2 ^ (150 * 120)]) :
    ∀ n < 120, PowerSeries.coeff n F = digit 150 n u := by
  have hbU : ∀ i < 120, 2 * |U.coeff i| < 2 ^ 150 := fun i hi ↦ by
    have := abs_coeff_le_tl U hi
    have h' : ((tl 120 U : ℕ) : ℤ) ≤ 2 ^ 138 := by exact_mod_cast hU
    have : (2 : ℤ) * 2 ^ 138 < 2 ^ 150 := by norm_num
    linarith
  intro n hn
  rw [hF n hn, coeff_eq_digit 120 _ _ hbU hu n hn]

set_option exponentiation.threshold 600 in
lemma n74_e_M35b_of (F : ℤ⟦X⟧) (U : ℤ[X]) (hF : ∀ n < 120, PowerSeries.coeff n F = U.coeff n)
    (hU : tl 120 U ≤ 2 ^ 138) (u : ℕ) (hu : U.eval (2 ^ 150) ≡ u [ZMOD 2 ^ (150 * 120)]) (b : ℕ)
    (hchk : n74_e_chk u b = true) : n74_e_M35b F b := by
  simp only [n74_e_chk, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hchk
  set w : ℤ := n74_e_pentv 150 32 * u % 2 ^ (150 * 120)
  -- `(Q)∞·F` against `pent·U`
  have hE : ∀ n < 120, PowerSeries.coeff n ((PowerSeries.X; PowerSeries.X)_∞ * F) =
      (n74_e_pent 32 * U).coeff n := by
    intro n hn
    rw [← Polynomial.coeff_coe, Polynomial.coe_mul]
    have h5 := n74_e_coeff_mul_congr (H := F) (N := 120)
      (G := ((n74_e_pent 32 : ℤ[X]) : ℤ⟦X⟧)) (fun j hj ↦ by
        rw [n74_e_coeff_euler (by omega), Polynomial.coeff_coe]) n hn
    rw [h5, mul_comm, mul_comm ((n74_e_pent 32 : ℤ[X]) : ℤ⟦X⟧)]
    exact n74_e_coeff_mul_congr (fun j hj ↦ by rw [hF j hj, Polynomial.coeff_coe]) n hn
  have htW : tl 120 (n74_e_pent 32 * U) ≤ 65 * 2 ^ 138 :=
    (tl_mul _ _ _).trans (Nat.mul_le_mul (n74_e_tl_pent _ _) hU)
  have hbW : ∀ i < 120, 2 * |(n74_e_pent 32 * U).coeff i| < 2 ^ 150 := fun i hi ↦ by
    have := abs_coeff_le_tl (n74_e_pent 32 * U) hi
    have h' : ((tl 120 (n74_e_pent 32 * U) : ℕ) : ℤ) ≤ 65 * 2 ^ 138 := by exact_mod_cast htW
    have : (2 : ℤ) * (65 * 2 ^ 138) < 2 ^ 150 := by norm_num
    linarith
  have hbU : ∀ i < 120, 2 * |U.coeff i| < 2 ^ 150 := fun i hi ↦ by
    have := abs_coeff_le_tl U hi
    have h' : ((tl 120 U : ℕ) : ℤ) ≤ 2 ^ 138 := by exact_mod_cast hU
    have : (2 : ℤ) * 2 ^ 138 < 2 ^ 150 := by norm_num
    linarith
  have hw : (n74_e_pent 32 * U).eval (2 ^ 150) ≡ w [ZMOD 2 ^ (150 * 120)] := by
    rw [eval_mul, n74_e_eval_pent]
    exact ((Int.ModEq.refl _).mul hu).trans (Int.mod_modEq _ _).symm
  have dW := coeff_eq_digit 120 _ _ hbW hw
  have dU := coeff_eq_digit 120 _ _ hbU hu
  have hfilt : ((List.range 120).filter fun n ↦
      PowerSeries.coeff n ((PowerSeries.X; PowerSeries.X)_∞ * F) ≠ 0) =
      ((List.range 120).filter fun n ↦ digit 150 n w ≠ 0) := by
    refine List.filter_congr fun n hn ↦ ?_
    rw [hE n (List.mem_range.1 hn), dW n (List.mem_range.1 hn)]
  refine ⟨fun n hn ↦ ?_, by rw [hfilt]; exact h2, by rw [hfilt]; exact h3, fun n hn ↦ ?_⟩
  · rw [hE n hn, dW n hn, Int.abs_eq_natAbs]; exact_mod_cast h1 n hn
  · rw [hF n hn, dU n hn, Int.abs_eq_natAbs]; exact_mod_cast h4 n hn

/-! ### The certificate -/

/-- `M = 2^{150·120}`. -/
def n74_e_M5 : ℕ := 2 ^ (150 * 120)

/-- `c_n` at `Q = 2^{150}` modulo `M`. -/
def n74_e_cv (n : ℕ) : ℕ := (n74_e_st 150 n74_e_M5 (fun _ _ ↦ n74_e_M5 - 1) 0 0 n).2.2.1

/-- `π̃_n` at `Q = 2^{150}` modulo `M`. -/
def n74_e_ptv (n : ℕ) : ℕ :=
  (n74_e_st 150 n74_e_M5 (fun n row ↦ n74_e_rsum (fun m ↦ row.getD m 0 * 2 ^ (150 * m)) (n + 1) %
    n74_e_M5) 0 (2 ^ 150) n).2.2.1

/-- `π_n = π̃_n − c_n` at `Q = 2^{150}` modulo `M`. -/
def n74_e_piv (n : ℕ) : ℕ := (n74_e_ptv n + (n74_e_M5 - n74_e_cv n % n74_e_M5)) % n74_e_M5

/-- `V_m` at `Q = 2^{150}` modulo `M`. -/
def n74_e_Vv : ℕ → ℕ
  | 0 => 1
  | m + 1 => n74_e_Vv m * (n74_e_rsum (fun j ↦ 2 ^ (150 * (j * (m + 1)))) (120 / (m + 1) + 1)) %
      n74_e_M5

/-- `U₊[x]` at `Q = 2^{150}` modulo `M`, from the values `xv` of `x`. -/
def n74_e_UPv (xv : ℕ → ℕ) : ℕ :=
  n74_e_rsum (fun i ↦ xv (2 * i) * n74_e_Vv (2 * i) * 2 ^ (150 * (i * i - i))) 12 % n74_e_M5

/-- `U₋[x]` at `Q = 2^{150}` modulo `M`. -/
def n74_e_UMv (xv : ℕ → ℕ) : ℕ :=
  n74_e_rsum (fun i ↦ xv (2 * i + 1) * n74_e_Vv (2 * i + 1) * 2 ^ (150 * (i * i))) 11 % n74_e_M5

/-- All six series, and the coefficient `≥ 4.7·10⁹` of `𝔲₊[π]`. -/
def n74_e_checkM35b : Bool :=
  n74_e_chk (n74_e_UPv n74_e_cv) 6 && n74_e_chk (n74_e_UMv n74_e_cv) 6 &&
  n74_e_chk (n74_e_UPv n74_e_piv) 11 && n74_e_chk (n74_e_UMv n74_e_piv) 11 &&
  n74_e_chk (n74_e_UPv n74_e_ptv) 7 && n74_e_chk (n74_e_UMv n74_e_ptv) 7 &&
  (List.range 120).any fun n ↦ decide (4700000000 ≤ (digit 150 n (n74_e_UPv n74_e_piv)).natAbs)

set_option maxRecDepth 100000 in
theorem n74_e_checkM35b_true : n74_e_checkM35b = true := by decide +kernel

/-! ### Correctness of the evaluations -/

lemma n74_e_M5_pos : 0 < n74_e_M5 := Nat.pos_of_ne_zero (by rw [n74_e_M5]; positivity)

lemma n74_e_cv_spec (n : ℕ) : ((n74_e_cv n : ℕ) : ℤ) ≡ (n74_e_c n).eval (2 ^ 150)
    [ZMOD (n74_e_M5 : ℤ)] := by
  have key : ∀ M : ℕ, 0 < M → (((n74_e_st 150 M (fun _ _ ↦ M - 1) 0 0 n).2.2.1 : ℕ) : ℤ) ≡
      (n74_e_c n).eval (2 ^ 150) [ZMOD M] := fun M hM ↦
    (n74_e_st_spec 150 M hM (fun _ ↦ -1) 0 0 (fun _ _ ↦ M - 1) 0 0
      (by simp only [Nat.cast_zero, eval_zero]; rfl) (by simp only [Nat.cast_zero, eval_zero]; rfl)
      (fun n row _ ↦ by
        rw [Nat.cast_sub (by omega), eval_neg, eval_one, Int.ModEq]
        simp) n).2.2.2.1
  exact key n74_e_M5 n74_e_M5_pos

lemma n74_e_ptv_spec (n : ℕ) : ((n74_e_ptv n : ℕ) : ℤ) ≡ (n74_e_pt n).eval (2 ^ 150)
    [ZMOD (n74_e_M5 : ℤ)] := by
  have key : ∀ M : ℕ, 0 < M → (((n74_e_st 150 M (fun n row ↦
      n74_e_rsum (fun m ↦ row.getD m 0 * 2 ^ (150 * m)) (n + 1) % M) 0 (2 ^ 150) n).2.2.1 : ℕ) :
      ℤ) ≡ (n74_e_pt n).eval (2 ^ 150) [ZMOD M] := fun M hM ↦
    (n74_e_st_spec 150 M hM n74_e_h 0 X _ 0 (2 ^ 150)
      (by simp only [Nat.cast_zero, eval_zero]; rfl) (by push_cast; rw [eval_X])
      (fun n row hrow ↦ by
        refine (n74_e_mod_modEq _ _).trans ?_
        rw [n74_e_h, eval_finsetSum]
        refine n74_e_rsum_modEq _ _ _ fun m _ ↦ ?_
        simp only [eval_mul, eval_pow, eval_X, n74_e_eval_qChoose]
        push_cast
        rw [pow_mul]
        exact (hrow m).mul (Int.ModEq.refl _)) n).2.2.2.1
  exact key n74_e_M5 n74_e_M5_pos

lemma n74_e_piv_spec (n : ℕ) : ((n74_e_piv n : ℕ) : ℤ) ≡ (n74_e_pi n).eval (2 ^ 150)
    [ZMOD (n74_e_M5 : ℤ)] := by
  refine (n74_e_mod_modEq _ _).trans ?_
  have hlt : n74_e_cv n % n74_e_M5 ≤ n74_e_M5 := (Nat.mod_lt _ n74_e_M5_pos).le
  rw [Nat.cast_add, Nat.cast_sub hlt]
  have hM0 : ((n74_e_M5 : ℕ) : ℤ) ≡ 0 [ZMOD (n74_e_M5 : ℤ)] := Int.modEq_zero_iff_dvd.2 dvd_rfl
  have := ((n74_e_ptv_spec n).add hM0).sub ((n74_e_mod_modEq _ _).trans (n74_e_cv_spec n))
  rw [add_zero] at this
  rwa [n74_e_pi, eval_sub, ← add_sub_assoc]

lemma n74_e_Vv_spec : ∀ m, ((n74_e_Vv m : ℕ) : ℤ) ≡ (n74_e_V m).eval (2 ^ 150)
    [ZMOD (n74_e_M5 : ℤ)]
  | 0 => by rw [n74_e_Vv, n74_e_V, eval_one, Nat.cast_one]
  | m + 1 => by
    rw [n74_e_Vv, n74_e_V]
    refine (n74_e_mod_modEq _ _).trans ?_
    rw [eval_mul, Nat.cast_mul]
    refine (n74_e_Vv_spec m).mul ?_
    rw [n74_e_G, eval_finsetSum]
    refine n74_e_rsum_modEq _ _ _ fun j _ ↦ ?_
    rw [eval_pow, eval_X, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]

lemma n74_e_UPv_spec (x : ℕ → ℤ[X]) (xv : ℕ → ℕ)
    (hx : ∀ n, ((xv n : ℕ) : ℤ) ≡ (x n).eval (2 ^ 150) [ZMOD (n74_e_M5 : ℤ)]) :
    (n74_e_UP x).eval (2 ^ 150) ≡ ((n74_e_UPv xv : ℕ) : ℤ) [ZMOD 2 ^ (150 * 120)] := by
  have h : ((n74_e_UPv xv : ℕ) : ℤ) ≡ (n74_e_UP x).eval (2 ^ 150) [ZMOD (n74_e_M5 : ℤ)] := by
    refine (n74_e_mod_modEq _ _).trans ?_
    rw [n74_e_UP, eval_finsetSum]
    refine n74_e_rsum_modEq _ _ _ fun i _ ↦ ?_
    rw [eval_mul, eval_mul, eval_pow, eval_X, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, ← pow_mul]
    exact ((hx _).mul (n74_e_Vv_spec _)).mul (Int.ModEq.refl _)
  have := h.symm
  rwa [n74_e_M5, Nat.cast_pow, Nat.cast_ofNat] at this

lemma n74_e_UMv_spec (x : ℕ → ℤ[X]) (xv : ℕ → ℕ)
    (hx : ∀ n, ((xv n : ℕ) : ℤ) ≡ (x n).eval (2 ^ 150) [ZMOD (n74_e_M5 : ℤ)]) :
    (n74_e_UM x).eval (2 ^ 150) ≡ ((n74_e_UMv xv : ℕ) : ℤ) [ZMOD 2 ^ (150 * 120)] := by
  have h : ((n74_e_UMv xv : ℕ) : ℤ) ≡ (n74_e_UM x).eval (2 ^ 150) [ZMOD (n74_e_M5 : ℤ)] := by
    refine (n74_e_mod_modEq _ _).trans ?_
    rw [n74_e_UM, eval_finsetSum]
    refine n74_e_rsum_modEq _ _ _ fun i _ ↦ ?_
    rw [eval_mul, eval_mul, eval_pow, eval_X, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, ← pow_mul]
    exact ((hx _).mul (n74_e_Vv_spec _)).mul (Int.ModEq.refl _)
  have := h.symm
  rwa [n74_e_M5, Nat.cast_pow, Nat.cast_ofNat] at this

lemma n74_e_tl_c23 : ∀ n ≤ 23, tl 120 (n74_e_c n) ≤ 2 * 4 ^ 23 := fun n hn ↦
  (n74_e_tl_c _ n).trans ((Nat.pow_le_pow_right (by norm_num) hn).trans (by omega))

lemma n74_e_tl_pt23 : ∀ n ≤ 23, tl 120 (n74_e_pt n) ≤ 2 * 4 ^ 23 := fun n hn ↦
  (n74_e_tl_pt _ n).trans ((Nat.pow_le_pow_right (by norm_num) hn).trans (by omega))

lemma n74_e_tl_pi23 : ∀ n ≤ 23, tl 120 (n74_e_pi n) ≤ 2 * 4 ^ 23 := fun n hn ↦
  (n74_e_tl_pi _ n).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) hn))

/-- **Observation M35 (b)** (v148): for `k = 2` and `x = c, π, π̃`, the six series
`𝔲₊[x] = Σ_i Q^{i²−i}x_{2i}/(Q)_{2i}`, `𝔲₋[x] = Σ_i Q^{i²}x_{2i+1}/(Q)_{2i+1}` have, below `Q¹²⁰`,
coefficients of absolute value `< 4.75·10⁹`, one of them (in `𝔲₊[π]`) `≥ 4.7·10⁹`; times `(Q)∞`
their coefficients have absolute value at most 6, 6, 11, 11, 7, 7, and between 81 and 105 of the
120 are not zero.

Scope: in `ℤ[[Q]]`; `π_κ` is taken as `π̃_κ − c_κ` (`n74_e_pi`; the identity `π = −c + π̃` of
v148 §4 is not re-derived from the recurrence of `π`); "up to 4.7·10⁹" is read as the two bounds
above; the bounds 6, 11, 7 are per `x` (both signs). Kernel-checked (`n74_e_checkM35b_true`).

[formalises: v148 Observation M35 (b)] -/
theorem n74_e_observationM35_b :
    n74_e_M35b (n74_e_uP n74_e_c) 6 ∧ n74_e_M35b (n74_e_uM n74_e_c) 6 ∧
    n74_e_M35b (n74_e_uP n74_e_pi) 11 ∧ n74_e_M35b (n74_e_uM n74_e_pi) 11 ∧
    n74_e_M35b (n74_e_uP n74_e_pt) 7 ∧ n74_e_M35b (n74_e_uM n74_e_pt) 7 ∧
    ∃ n < 120, 4700000000 ≤ |PowerSeries.coeff n (n74_e_uP n74_e_pi)| := by
  have hc := n74_e_checkM35b_true
  simp only [n74_e_checkM35b, Bool.and_eq_true, List.any_eq_true, List.mem_range,
    decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, ⟨n, hn, h7⟩⟩ := hc
  refine ⟨n74_e_M35b_of _ _ (fun _ h ↦ n74_e_coeff_uP_UP _ h) (n74_e_tl_UP _ n74_e_tl_c23) _
      (n74_e_UPv_spec _ _ n74_e_cv_spec) _ h1,
    n74_e_M35b_of _ _ (fun _ h ↦ n74_e_coeff_uM_UM _ h) (n74_e_tl_UM _ n74_e_tl_c23) _
      (n74_e_UMv_spec _ _ n74_e_cv_spec) _ h2,
    n74_e_M35b_of _ _ (fun _ h ↦ n74_e_coeff_uP_UP _ h) (n74_e_tl_UP _ n74_e_tl_pi23) _
      (n74_e_UPv_spec _ _ n74_e_piv_spec) _ h3,
    n74_e_M35b_of _ _ (fun _ h ↦ n74_e_coeff_uM_UM _ h) (n74_e_tl_UM _ n74_e_tl_pi23) _
      (n74_e_UMv_spec _ _ n74_e_piv_spec) _ h4,
    n74_e_M35b_of _ _ (fun _ h ↦ n74_e_coeff_uP_UP _ h) (n74_e_tl_UP _ n74_e_tl_pt23) _
      (n74_e_UPv_spec _ _ n74_e_ptv_spec) _ h5,
    n74_e_M35b_of _ _ (fun _ h ↦ n74_e_coeff_uM_UM _ h) (n74_e_tl_UM _ n74_e_tl_pt23) _
      (n74_e_UMv_spec _ _ n74_e_ptv_spec) _ h6, n, hn, ?_⟩
  rw [n74_e_dig_of _ _ (fun _ h ↦ n74_e_coeff_uP_UP _ h) (n74_e_tl_UP _ n74_e_tl_pi23) _
    (n74_e_UPv_spec _ _ n74_e_piv_spec) n hn, Int.abs_eq_natAbs]
  exact_mod_cast h7

/-- **Observation M35** (v148), both parts.

Scope: the conjunction of `n74_e_observationM35_a` and `n74_e_observationM35_b`, with their
scopes.

[formalises: v148 Observation M35] -/
theorem n74_e_observationM35 :
    (∀ r, 12 ≤ r → r ≤ 82 → ∀ J ≤ (2 * r - 7) / 10 - 1,
      ∀ i < (r + 1) / 2 - 1 + n74_e_b r (J + 1),
      (n74_e_dual n74_e_pt r).coeff i =
        (C (-2) * X ^ ((r + 1) / 2 - 1) * n74_e_T r J).coeff i ∧
      (n74_e_dual (fun κ ↦ n74_e_pt κ - n74_e_c κ) r).coeff i =
        PowerSeries.coeff i (-2 * PowerSeries.X ^ ((r + 1) / 2 - 1) *
          ((PowerSeries.X; PowerSeries.X)_∞ * ((n74_e_S r J : ℤ[X]) : ℤ⟦X⟧) +
            ((n74_e_T r J : ℤ[X]) : ℤ⟦X⟧)))) ∧
    (n74_e_M35b (n74_e_uP n74_e_c) 6 ∧ n74_e_M35b (n74_e_uM n74_e_c) 6 ∧
      n74_e_M35b (n74_e_uP n74_e_pi) 11 ∧ n74_e_M35b (n74_e_uM n74_e_pi) 11 ∧
      n74_e_M35b (n74_e_uP n74_e_pt) 7 ∧ n74_e_M35b (n74_e_uM n74_e_pt) 7 ∧
      ∃ n < 120, 4700000000 ≤ |PowerSeries.coeff n (n74_e_uP n74_e_pi)|) :=
  ⟨fun r h1 h2 J hJ i hi ↦ n74_e_observationM35_a r h1 h2 J hJ i hi, n74_e_observationM35_b⟩

end MockTheta.N74
