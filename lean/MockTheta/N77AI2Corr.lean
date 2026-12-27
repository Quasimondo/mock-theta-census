module

public import MockTheta.N77AI2Phi
public import QSeries.IndefTwo.Factor
public import QSeries.Analytic.JacobiCubeEval
public import QSeries.Modular.EtaTransform
import Mathlib.Tactic

/-!
# The two correction series of the order-11 theta vector

Notation of `MockTheta.N77AI2Phi`. Summed against the weights `X_i(m, n) = (−4/m)χ_{i+1}^{(11)}(n)`:

* `n77_ai2_corr2_zero`: the correction series of `c₂ = (11, 2)` vanishes: the reflection
  `σ(m, n) = (−23m + 4n, −132m + 23n)` fixes `X_i`, `11m − 2n` and `Q`, and changes the sign of
  `B(r, w) = m − n/6`, while `B(c₂, w) = 0` kills the Gaussian term;
* `n77_ai2_corr1`: the correction series of `c₁ = (0, 1)` is `4η(τ)³R_i(τ)` with
  `R_i(τ) = Σ_{n≥0} χ_{i+1}^{(11)}(n)(E(−n√(v/66)) + sgn n)q^{−n²/264}` (`n77_ai2_R`), by
  factoring over `ℤ × ℤ` and Jacobi's identity `Σ_{m∈ℤ}(−4/m)m q^{m²/8} = 2η³`
  (`n77_ai2_tsum_A1`).
-/

@[expose] public section

open Complex QSeries.Modular QSeries.Indefinite QSeries.IndefTwo Finset
open scoped Real

noncomputable section

namespace MockTheta.N77

/-! ### The correction series of `c₂` -/

/-- The reflection `σ(m, n) = (−23m + 4n, −132m + 23n)`. -/
def n77_ai2_sig (x : ℤ × ℤ) : ℤ × ℤ := (-23 * x.1 + 4 * x.2, -132 * x.1 + 23 * x.2)

lemma n77_ai2_sig_invol : Function.Involutive n77_ai2_sig := fun x ↦ by
  simp only [n77_ai2_sig]; ext <;> ring

lemma n77_ai2_chi23_fin :
    ∀ j : Fin 5, ∀ r : Fin 132,
      n77_ac2_chiP 11 ((j : ℕ) + 1) (23 * ((r : ℕ) : ℤ)) =
        n77_ac2_chiP 11 ((j : ℕ) + 1) (r : ℕ) := by
  decide +kernel

lemma n77_ai2_chi23 (i : Fin ((11 - 1) / 2)) (n : ℤ) :
    n77_ac2_chiC 11 (i + 1) (23 * n) = n77_ac2_chiC 11 (i + 1) n := by
  have h0 : 0 ≤ n % 132 := Int.emod_nonneg n (by norm_num)
  have h1 : n % 132 < 132 := Int.emod_lt_of_pos n (by norm_num)
  have hr : (((⟨(n % 132).toNat, by omega⟩ : Fin 132) : ℕ) : ℤ) = n % 132 := by
    simp [Int.toNat_of_nonneg h0]
  have e1 : n = (n / 132) * 132 + n % 132 := by omega
  have e2 : 23 * n = (23 * (n / 132)) * 132 + 23 * (n % 132) := by omega
  rw [e2, n77_ai2_chi_add]
  conv_rhs => rw [e1, n77_ai2_chi_add]
  have := n77_ai2_chi23_fin ⟨i, i.2⟩ ⟨(n % 132).toNat, by omega⟩
  simp only [n77_ac2_chiC]
  rw [← hr]
  exact_mod_cast this

lemma n77_ai2_X_sig (i : Fin ((11 - 1) / 2)) (x : ℤ × ℤ) :
    n77_ai2_X i (n77_ai2_sig x) = n77_ai2_X i x := by
  simp only [n77_ai2_X, n77_ai2_sig]
  have h1 : n77_ai1_km4 (-23 * x.1 + 4 * x.2) = n77_ai1_km4 x.1 := by
    unfold n77_ai1_km4
    have : (-23 * x.1 + 4 * x.2) % 4 = x.1 % 4 := by omega
    rw [this]
  have h2 : n77_ac2_chiC 11 (i + 1) (-132 * x.1 + 23 * x.2) = n77_ac2_chiC 11 (i + 1) x.2 := by
    rw [show -132 * x.1 + 23 * x.2 = (-x.1) * 132 + 23 * x.2 by ring, n77_ai2_chi_add,
      n77_ai2_chi23]
  rw [h1, h2]

lemma n77_ai2_B0 (r : ℝ × ℝ) : Bf ((4 : ℕ) : ℝ) ((132 : ℕ) : ℝ) r 0 = 0 := by simp [Bf]

lemma n77_ai2_corr2_sig (τ : ℂ) (x : ℤ × ℤ) :
    n77_ai2_corr n77_ai2_c2 τ (n77_ai2_r (n77_ai2_sig x)) =
      -n77_ai2_corr n77_ai2_c2 τ (n77_ai2_r x) := by
  have h1 : 11 * ((n77_ai2_sig x).1 : ℝ) - 2 * (n77_ai2_sig x).2 = 11 * x.1 - 2 * x.2 := by
    simp only [n77_ai2_sig]; push_cast; ring
  have h2 : ((n77_ai2_sig x).1 : ℝ) - (n77_ai2_sig x).2 / 6 = -(x.1 - x.2 / 6) := by
    simp only [n77_ai2_sig]; push_cast; ring
  have h3 : ((n77_ai2_sig x).1 : ℝ) ^ 2 / 8 - ((n77_ai2_sig x).2 : ℝ) ^ 2 / 264 =
      (x.1 : ℝ) ^ 2 / 8 - (x.2 : ℝ) ^ 2 / 264 := by
    simp only [n77_ai2_sig]; push_cast; ring
  simp only [n77_ai2_corr, corrLinTerm, rhoC, gaussC, n77_ai2_Bc2, n77_ai2_Bw, n77_ai2_Qr,
    n77_ai2_Bc2w, n77_ai2_B0, h1, h2, h3]
  push_cast
  ring

/-- **The correction series of `c₂` vanishes** against `X_i`. -/
theorem n77_ai2_corr2_zero (τ : ℂ) (i : Fin ((11 - 1) / 2)) :
    ∑' x, n77_ai2_X i x * n77_ai2_corr n77_ai2_c2 τ (n77_ai2_r x) = 0 := by
  set S := ∑' x, n77_ai2_X i x * n77_ai2_corr n77_ai2_c2 τ (n77_ai2_r x) with hS
  have e : S = -S := by
    conv_lhs => rw [hS, ← (Function.Involutive.toPerm _ n77_ai2_sig_invol).tsum_eq]
    rw [hS, ← tsum_neg]
    refine tsum_congr fun x ↦ ?_
    simp only [Function.Involutive.coe_toPerm, n77_ai2_X_sig, n77_ai2_corr2_sig]
    ring
  linear_combination e / 2

/-! ### The correction series of `c₁` -/

/-- `q^{m²/8}`. -/
def n77_ai2_e1 (τ : ℂ) (m : ℤ) : ℂ := cexp (2 * π * I * τ * (((m : ℝ) ^ 2 / 8 : ℝ) : ℂ))

/-- `q^{−n²/264}`. -/
def n77_ai2_e2 (τ : ℂ) (n : ℤ) : ℂ := cexp (2 * π * I * τ * ((-((n : ℝ) ^ 2 / 264) : ℝ) : ℂ))

/-- `ε(n) = E(−n√v/√66) + sgn n`, i.e. `ρ^{c₁} − sgn B(c₁, ·)` at `r = (m/4, n/132)`. -/
def n77_ai2_eps (v : ℝ) (n : ℤ) : ℝ := erfE (√v * (-(n : ℝ)) / √66) - Real.sign (-(n : ℝ))

/-- `(−4/m)·m·q^{m²/8}`. -/
def n77_ai2_A1 (τ : ℂ) (m : ℤ) : ℂ := (n77_ai1_km4 m : ℂ) * (m : ℂ) * n77_ai2_e1 τ m

/-- `(−4/m)·q^{m²/8}`. -/
def n77_ai2_A0 (τ : ℂ) (m : ℤ) : ℂ := (n77_ai1_km4 m : ℂ) * n77_ai2_e1 τ m

/-- `χ_i(n)·ε(n)·q^{−n²/264}`. -/
def n77_ai2_B1 (i : Fin ((11 - 1) / 2)) (τ : ℂ) (n : ℤ) : ℂ :=
  n77_ac2_chiC 11 (i + 1) n * (n77_ai2_eps τ.im n : ℂ) * n77_ai2_e2 τ n

/-- `χ_i(n)·(−(n/6)ε(n) − g(n)/(4πv))·q^{−n²/264}`. -/
def n77_ai2_B0f (i : Fin ((11 - 1) / 2)) (τ : ℂ) (n : ℤ) : ℂ :=
  n77_ac2_chiC 11 (i + 1) n * ((-(n : ℝ) / 6 * n77_ai2_eps τ.im n -
    2 * rexp (-π * (√τ.im * (-(n : ℝ)) / √66) ^ 2) * (√τ.im * (-22) / √66) /
      (4 * π * τ.im) : ℝ) : ℂ) * n77_ai2_e2 τ n

/-- `R_i(τ) = Σ_{n≥0} χ_i(n)·ε(n)·q^{−n²/264}`. -/
def n77_ai2_R (τ : ℂ) : Fin ((11 - 1) / 2) → ℂ := fun i ↦ ∑' n : ℕ, n77_ai2_B1 i τ n

lemma n77_ai2_corr1_eq (i : Fin ((11 - 1) / 2)) (τ : ℂ) (x : ℤ × ℤ) :
    n77_ai2_X i x * n77_ai2_corr n77_ai2_c1 τ (n77_ai2_r x) =
      n77_ai2_A1 τ x.1 * n77_ai2_B1 i τ x.2 + n77_ai2_A0 τ x.1 * n77_ai2_B0f i τ x.2 := by
  have hq : cexp (2 * π * I * τ * ((((x.1 : ℝ) ^ 2 / 8 - (x.2 : ℝ) ^ 2 / 264) : ℝ) : ℂ)) =
      n77_ai2_e1 τ x.1 * n77_ai2_e2 τ x.2 := by
    rw [n77_ai2_e1, n77_ai2_e2, ← Complex.exp_add]; congr 1; push_cast; ring
  have hQ : -Qf ((4 : ℕ) : ℝ) ((132 : ℕ) : ℝ) n77_ai2_c1 = 66 := by rw [n77_ai2_Qc1]; norm_num
  simp only [n77_ai2_corr, corrLinTerm, rhoC, gaussC, n77_ai2_Bc1, n77_ai2_Bw, n77_ai2_Qr,
    n77_ai2_Bc1w, n77_ai2_B0, hQ, hq, n77_ai2_X, n77_ai2_A1, n77_ai2_A0, n77_ai2_B1,
    n77_ai2_B0f, n77_ai2_eps]
  push_cast
  simp only [mul_zero, Complex.exp_zero, mul_one]
  ring

lemma n77_ai2_norm_e1 (τ : ℂ) (m : ℤ) :
    ‖n77_ai2_e1 τ m‖ = rexp (-π * (τ.im / 4) * (0 + m) ^ 2) := by
  rw [n77_ai2_e1, norm_cexp_tau_real]; congr 1; push_cast; ring

lemma n77_ai2_norm_e2 (τ : ℂ) (n : ℤ) :
    ‖n77_ai2_e2 τ n‖ = rexp (π * τ.im * (n : ℝ) ^ 2 / 132) := by
  rw [n77_ai2_e2, norm_cexp_tau_real]; congr 1; ring

lemma n77_ai2_summable_A1 {τ : ℂ} (hτ : 0 < τ.im) : Summable fun m ↦ ‖n77_ai2_A1 τ m‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    (summable_abs_gauss1 (by positivity : 0 < τ.im / 4) 0)
  rw [n77_ai2_A1, norm_mul, norm_mul, n77_ai2_norm_e1, Complex.norm_intCast, Complex.norm_intCast]
  have h := n77_ai2_km4_abs m
  have hm : |(m : ℝ)| = |0 + (m : ℝ)| := by rw [zero_add]
  rw [← hm]
  have : 0 ≤ |(m : ℝ)| * rexp (-π * (τ.im / 4) * (0 + m) ^ 2) := by positivity
  nlinarith [abs_nonneg (n77_ai1_km4 m : ℝ)]

lemma n77_ai2_abs_eps {v : ℝ} (hv : 0 < v) (n : ℤ) :
    |n77_ai2_eps v n| ≤ rexp (-π * v * (n : ℝ) ^ 2 / 66) := by
  have hk : 0 < √v / √66 := div_pos (Real.sqrt_pos.2 hv) (Real.sqrt_pos.2 (by norm_num))
  have h := abs_erfE_sub_sign_le (√v * (-(n : ℝ)) / √66)
  have hs : Real.sign (√v * (-(n : ℝ)) / √66) = Real.sign (-(n : ℝ)) := by
    rw [mul_div_right_comm, sign_pos_mul hk]
  rw [hs] at h
  refine h.trans_eq ?_
  congr 1
  rw [div_pow, mul_pow, Real.sq_sqrt hv.le, Real.sq_sqrt (by norm_num)]
  ring

lemma n77_ai2_summable_B1 (i : Fin ((11 - 1) / 2)) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun n ↦ ‖n77_ai2_B1 i τ n‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_gauss1 (by positivity : 0 < τ.im / 132) one_ne_zero 0).mul_left 4)
  rw [n77_ai2_B1, norm_mul, norm_mul, n77_ai2_norm_e2, Complex.norm_real, Real.norm_eq_abs]
  have h1 := n77_ac2_chiC_norm 11 (i + 1) n
  have h2 := n77_ai2_abs_eps hτ n
  have he : rexp (-π * τ.im * (n : ℝ) ^ 2 / 66) * rexp (π * τ.im * (n : ℝ) ^ 2 / 132) =
      rexp (-π * (τ.im / 132) * (1 * n + 0) ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖n77_ac2_chiC 11 (i + 1) n‖ * |n77_ai2_eps τ.im n| *
        rexp (π * τ.im * (n : ℝ) ^ 2 / 132) ≤
      4 * (rexp (-π * τ.im * (n : ℝ) ^ 2 / 66) * rexp (π * τ.im * (n : ℝ) ^ 2 / 132)) := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num))
          (Real.exp_pos _).le
    _ = _ := by rw [he]

lemma n77_ai2_A0_neg (τ : ℂ) (m : ℤ) : n77_ai2_A0 τ (-m) = -n77_ai2_A0 τ m := by
  simp only [n77_ai2_A0, n77_ai2_e1, n77_ai2_km4_neg]
  push_cast
  ring_nf

lemma n77_ai2_A1_neg (τ : ℂ) (m : ℤ) : n77_ai2_A1 τ (-m) = n77_ai2_A1 τ m := by
  simp only [n77_ai2_A1, n77_ai2_e1, n77_ai2_km4_neg]
  push_cast
  ring_nf

lemma n77_ai2_eps_neg (v : ℝ) (n : ℤ) : n77_ai2_eps v (-n) = -n77_ai2_eps v n := by
  simp only [n77_ai2_eps, Int.cast_neg, neg_neg, Real.sign_neg]
  rw [show √v * (n : ℝ) / √66 = -(√v * (-(n : ℝ)) / √66) by ring, erfE_neg]
  ring

lemma n77_ai2_B1_neg (i : Fin ((11 - 1) / 2)) (τ : ℂ) (n : ℤ) :
    n77_ai2_B1 i τ (-n) = n77_ai2_B1 i τ n := by
  simp only [n77_ai2_B1, n77_ai2_eps_neg, n77_ac2_chiC_odd, n77_ai2_e2]
  push_cast
  ring_nf

lemma n77_ai2_km4_odd (n : ℕ) : n77_ai1_km4 (2 * n + 1) = (-1) ^ n := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have : (2 * ((k + k : ℕ) : ℤ) + 1) % 4 = 1 := by push_cast; omega
    simp only [n77_ai1_km4, this, ↓reduceIte]
    rw [← two_mul, pow_mul]; norm_num
  · have : (2 * ((2 * k + 1 : ℕ) : ℤ) + 1) % 4 = 3 := by push_cast; omega
    simp only [n77_ai1_km4, this]
    rw [pow_succ, pow_mul]; norm_num

/-- `(−4/m)m q^{m²/8}` at `m = 2n + 1` is `e^{2πiτ/8}·(−1)ⁿ(2n + 1)q^{n(n+1)/2}`. -/
lemma n77_ai2_A1_odd (τ : ℂ) (n : ℕ) :
    n77_ai2_A1 τ (2 * n + 1) =
      cexp (2 * π * I * τ / 8) * ((-1) ^ n * (2 * n + 1) * qOf τ ^ (n + 1).choose 2) := by
  rw [n77_ai2_A1, n77_ai2_km4_odd, n77_ai2_e1, qOf, ← Complex.exp_nat_mul, Nat.cast_choose_two]
  have e : cexp (2 * π * I * τ * ((((2 * (n : ℤ) + 1 : ℤ) : ℝ) ^ 2 / 8 : ℝ) : ℂ)) =
      cexp (2 * π * I * τ / 8) * cexp (((n + 1 : ℕ) : ℂ) * (((n + 1 : ℕ) : ℂ) - 1) / 2 *
        (2 * π * I * τ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [e]
  push_cast
  ring

lemma n77_ai2_eta_cube {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta τ ^ 3 = cexp (2 * π * I * τ / 8) * qPochhammerInf (qOf τ) (qOf τ) ^ 3 := by
  rw [eta_eq_qPochhammerInf hτ, mul_pow, ← Complex.exp_nat_mul]
  congr 2; push_cast; ring

/-- **Jacobi's identity**: `Σ_{m∈ℤ}(−4/m)m q^{m²/8} = 2η(τ)³`. -/
theorem n77_ai2_hasSum_A1 {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (n77_ai2_A1 τ) (2 * ModularForm.eta τ ^ 3) := by
  have hJ := (QSeries.Analytic.hasSum_jacobi_cube (norm_qOf_lt_one hτ)).mul_left
    (cexp (2 * π * I * τ / 8))
  rw [← n77_ai2_eta_cube hτ] at hJ
  have hN : HasSum (fun n : ℕ ↦ n77_ai2_A1 τ (2 * (n : ℤ) + 1)) (ModularForm.eta τ ^ 3) := by
    refine hJ.congr_fun fun n ↦ ?_
    rw [n77_ai2_A1_odd]
  have hZ : HasSum (fun k : ℤ ↦ n77_ai2_A1 τ (2 * k + 1))
      (ModularForm.eta τ ^ 3 + ModularForm.eta τ ^ 3) := by
    refine hN.of_nat_of_neg_add_one (hN.congr_fun fun n ↦ ?_)
    rw [show 2 * (-((n : ℤ) + 1)) + 1 = -(2 * (n : ℤ) + 1) by ring, n77_ai2_A1_neg]
  rw [two_mul]
  have hinj : Function.Injective (fun k : ℤ ↦ 2 * k + 1) := fun a b h ↦ by simp at h; exact h
  refine (hinj.hasSum_iff fun m hm ↦ ?_).1 hZ
  have hev : m % 2 = 0 := by
    by_contra h
    exact hm ⟨m / 2, by simp only; omega⟩
  simp only [n77_ai2_A1, n77_ai1_km4]
  have h1 : m % 4 ≠ 1 := by omega
  have h3 : m % 4 ≠ 3 := by omega
  simp [h1, h3]

/-- `Σ_{n∈ℤ} χ_i(n)ε(n)q^{−n²/264} = 2R_i(τ)`. -/
theorem n77_ai2_hasSum_B1 (i : Fin ((11 - 1) / 2)) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (n77_ai2_B1 i τ) (2 * n77_ai2_R τ i) := by
  have hs : Summable fun n : ℕ ↦ n77_ai2_B1 i τ n :=
    (n77_ai2_summable_B1 i hτ).of_norm.comp_injective Nat.cast_injective
  have h1 : HasSum (fun n : ℕ ↦ n77_ai2_B1 i τ n) (n77_ai2_R τ i) := hs.hasSum
  have h0 : n77_ai2_B1 i τ 0 = 0 := by simp [n77_ai2_B1, n77_ac2_chiC_zero]
  have h2 : HasSum (fun n : ℕ ↦ n77_ai2_B1 i τ (-((n : ℤ) + 1))) (n77_ai2_R τ i) := by
    have := (hasSum_nat_add_iff' 1).2 h1
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, h0, sub_zero] at this
    refine this.congr_fun fun n ↦ ?_
    rw [n77_ai2_B1_neg]; push_cast; rfl
  rw [two_mul]
  exact h1.of_nat_of_neg_add_one h2

/-- **The correction series of `c₁`**: `Σ_x X_i(x)·[correction of c₁](r(x)) = 4η(τ)³R_i(τ)`. -/
theorem n77_ai2_corr1 {τ : ℂ} (hτ : 0 < τ.im) (i : Fin ((11 - 1) / 2)) :
    ∑' x, n77_ai2_X i x * n77_ai2_corr n77_ai2_c1 τ (n77_ai2_r x) =
      4 * ModularForm.eta τ ^ 3 * n77_ai2_R τ i := by
  have sX := (n77_ai2_Phi_tsum hτ i).2.1
  have s1 := summable_mul_of_summable_norm (n77_ai2_summable_A1 hτ) (n77_ai2_summable_B1 i hτ)
  have e1 := tsum_mul_tsum_of_summable_norm (n77_ai2_summable_A1 hτ) (n77_ai2_summable_B1 i hτ)
  have s0 : Summable fun x : ℤ × ℤ ↦ n77_ai2_A0 τ x.1 * n77_ai2_B0f i τ x.2 := by
    refine (sX.sub s1).congr fun x ↦ ?_
    rw [n77_ai2_corr1_eq]; ring
  have z0 : ∑' x : ℤ × ℤ, n77_ai2_A0 τ x.1 * n77_ai2_B0f i τ x.2 = 0 := by
    set S := ∑' x : ℤ × ℤ, n77_ai2_A0 τ x.1 * n77_ai2_B0f i τ x.2 with hS
    have e : S = -S := by
      conv_lhs => rw [hS, ← ((Equiv.neg ℤ).prodCongr (Equiv.refl ℤ)).tsum_eq]
      rw [hS, ← tsum_neg]
      refine tsum_congr fun x ↦ ?_
      simp only [Equiv.prodCongr_apply, Equiv.neg_apply, Equiv.coe_refl, Prod.map_fst,
        Prod.map_snd, id_eq, n77_ai2_A0_neg]
      ring
    linear_combination e / 2
  rw [tsum_congr (n77_ai2_corr1_eq i τ), s1.tsum_add s0, z0, add_zero, ← e1,
    (n77_ai2_hasSum_A1 hτ).tsum_eq, (n77_ai2_hasSum_B1 i hτ).tsum_eq]
  ring

end MockTheta.N77
