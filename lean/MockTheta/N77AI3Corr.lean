module

public import MockTheta.N77AI3Phi
public import QSeries.Modular.EtaTransform
public import QSeries.Analytic.QuintupleAnalytic
import Mathlib.Tactic

/-!
# The two correction series of the order-7 theta vector

Notation of `MockTheta.N77AI3Phi`. With `u = x − 7y = B(c₁, r)` and `w = x − y`, so that
`Q(r) = w²/24 − u²/168`:

* `n77_ai3_X_split`: `X_i(x, y) = Σ_{t=1,5,3} F_{i,t}(u)·G_t(w)` with
  `G_t(w) = [w ≡ t (12)] − [w ≡ t + 6 (12)]` (finite check);
* `n77_ai3_G1`: `Σ_{w∈ℤ} G₁(w)q^{w²/24} = η(τ)` (Euler's pentagonal theorem), `G₅` gives `−η`,
  `G₃` gives `0`;
* `n77_ai3_corr1`: the correction series of `c₁ = (1, 7)` is `2η(τ)R_i(τ)` with
  `R_i(τ) = Σ_{n≥0} χ_{i+1}^{(7)}(n)(E(−n√(v/42)) + sgn n)q^{−n²/168}` (`n77_ai3_R`), using
  `F_{i,1} − F_{i,5} = −χ_{i+1}^{(7)}` (finite check);
* `n77_ai3_corr2`: the correction series of `c₂ = (−1, 7)` is `−2η(τ)R_i(τ)` (the reflection
  `y ↦ −y`).
-/

@[expose] public section

open Complex QSeries.Modular QSeries.Indefinite QSeries.IndefTwo Finset
open scoped Real

noncomputable section

namespace MockTheta.N77

/-! ### Splitting the weights -/

/-- `t = 1, 5, 3`. -/
def n77_ai3_tOf (t : Fin 3) : ℤ := ![1, 5, 3] t

lemma n77_ai3_tOf0 : n77_ai3_tOf 0 = 1 := rfl
lemma n77_ai3_tOf1 : n77_ai3_tOf 1 = 5 := rfl
lemma n77_ai3_tOf2 : n77_ai3_tOf 2 = 3 := rfl

/-- `G_t(w) = [w ≡ t (12)] − [w ≡ t + 6 (12)]`. -/
def n77_ai3_G (t : Fin 3) (w : ℤ) : ℤ :=
  (if w % 12 = n77_ai3_tOf t then 1 else 0) - (if w % 12 = n77_ai3_tOf t + 6 then 1 else 0)

/-- `F_{i,t}(u) = X_i((7t − u)/6, (t − u)/6)` for `u ≡ t (6)`, else `0`. -/
def n77_ai3_F (i : Fin ((7 - 1) / 2)) (t : Fin 3) (u : ℤ) : ℤ :=
  if (u - n77_ai3_tOf t) % 6 = 0 then
    n77_ai3_XZ i ((7 * n77_ai3_tOf t - u) / 6, (n77_ai3_tOf t - u) / 6) else 0

lemma n77_ai3_XZ_periodic (i : Fin ((7 - 1) / 2)) (x y k l : ℤ) :
    n77_ai3_XZ i (x + 14 * k, y + 2 * l) = n77_ai3_XZ i (x, y) := by
  simp only [n77_ai3_XZ]
  rw [show x + 14 * k = k * 14 + x by ring, show y + 2 * l = l * 2 + y by ring,
    n77_ai3_X0_periodic, show -(k * 14 + x) = (-k) * 14 + -x by ring, n77_ai3_X0_periodic]

lemma n77_ai3_split_fin : ∀ i : Fin ((7 - 1) / 2), ∀ u : Fin 84, ∀ w : Fin 12,
    ((u : ℤ) - (w : ℤ)) % 6 = 0 →
      n77_ai3_XZ i ((7 * (w : ℤ) - u) / 6, ((w : ℤ) - u) / 6) =
        ∑ t : Fin 3, n77_ai3_F i t u * n77_ai3_G t w := by
  decide +kernel

lemma n77_ai3_F_periodic (i : Fin ((7 - 1) / 2)) (t : Fin 3) (u k : ℤ) :
    n77_ai3_F i t (u + 84 * k) = n77_ai3_F i t u := by
  simp only [n77_ai3_F]
  have h1 : (u + 84 * k - n77_ai3_tOf t) % 6 = (u - n77_ai3_tOf t) % 6 := by omega
  rw [h1]
  split_ifs with h
  · have e1 : (7 * n77_ai3_tOf t - (u + 84 * k)) / 6 = (7 * n77_ai3_tOf t - u) / 6 + 14 * (-k) := by
      omega
    have e2 : (n77_ai3_tOf t - (u + 84 * k)) / 6 = (n77_ai3_tOf t - u) / 6 + 2 * (-7 * k) := by
      omega
    rw [e1, e2, n77_ai3_XZ_periodic]
  · rfl

lemma n77_ai3_G_periodic (t : Fin 3) (w k : ℤ) : n77_ai3_G t (w + 12 * k) = n77_ai3_G t w := by
  simp only [n77_ai3_G]
  rw [show (w + 12 * k) % 12 = w % 12 by omega]

/-- `X_i(x, y) = Σ_t F_{i,t}(x − 7y)·G_t(x − y)`. -/
lemma n77_ai3_X_split (i : Fin ((7 - 1) / 2)) (x y : ℤ) :
    n77_ai3_XZ i (x, y) = ∑ t : Fin 3, n77_ai3_F i t (x - 7 * y) * n77_ai3_G t (x - y) := by
  set u0 := (x - 7 * y) % 84 with hu0
  set w0 := (x - y) % 12 with hw0
  have hu1 : 0 ≤ u0 := Int.emod_nonneg _ (by norm_num)
  have hu2 : u0 < 84 := Int.emod_lt_of_pos _ (by norm_num)
  have hw1 : 0 ≤ w0 := Int.emod_nonneg _ (by norm_num)
  have hw2 : w0 < 12 := Int.emod_lt_of_pos _ (by norm_num)
  have h := n77_ai3_split_fin i ⟨u0.toNat, by omega⟩ ⟨w0.toNat, by omega⟩
  simp only [Int.toNat_of_nonneg hu1, Int.toNat_of_nonneg hw1] at h
  have h6 : (u0 - w0) % 6 = 0 := by omega
  have ex : x = (7 * w0 - u0) / 6 + 14 * ((x - y) / 12 - (x - 7 * y) / 84) := by omega
  have ey : y = (w0 - u0) / 6 + 2 * ((x - y) / 12 - 7 * ((x - 7 * y) / 84)) := by omega
  have eu : x - 7 * y = u0 + 84 * ((x - 7 * y) / 84) := by omega
  have ew : x - y = w0 + 12 * ((x - y) / 12) := by omega
  rw [eu, ew]
  simp only [n77_ai3_F_periodic, n77_ai3_G_periodic]
  rw [ex, ey, n77_ai3_XZ_periodic]
  exact h h6

/-- `F_{i,1}(u) − F_{i,5}(u) = −χ_{i+1}^{(7)}(u)`, and `F_{i,t} = 0` off `u ≡ t (6)`. -/
lemma n77_ai3_F_chi_fin : ∀ i : Fin ((7 - 1) / 2), ∀ u : Fin 84,
    n77_ai3_F i 0 u - n77_ai3_F i 1 u = -n77_ac2_chiP 7 ((i : ℕ) + 1) u := by
  decide +kernel

lemma n77_ai3_F_chi (i : Fin ((7 - 1) / 2)) (u : ℤ) :
    n77_ai3_F i 0 u - n77_ai3_F i 1 u = -n77_ac2_chiP 7 ((i : ℕ) + 1) u := by
  have h1 : 0 ≤ u % 84 := Int.emod_nonneg _ (by norm_num)
  have h2 : u % 84 < 84 := Int.emod_lt_of_pos _ (by norm_num)
  have h := n77_ai3_F_chi_fin i ⟨(u % 84).toNat, by omega⟩
  simp only [Int.toNat_of_nonneg h1] at h
  have eu : u = u % 84 + 84 * (u / 84) := by omega
  have ec : n77_ac2_chiP 7 ((i : ℕ) + 1) u = n77_ac2_chiP 7 ((i : ℕ) + 1) (u % 84) := by
    conv_lhs => rw [eu]
    induction (u / 84) using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [show u % 84 + 84 * ((k : ℤ) + 1) = u % 84 + 84 * k + 12 * (7 : ℕ) by push_cast; ring,
        n77_ac2_chiP_periodic, ih]
    | pred k ih =>
      rw [← ih, show u % 84 + 84 * (-(k : ℤ)) = u % 84 + 84 * (-(k : ℤ) - 1) + 12 * (7 : ℕ) by
        push_cast; ring, n77_ac2_chiP_periodic]
  have ef : ∀ t, n77_ai3_F i t u = n77_ai3_F i t (u % 84) := fun t ↦ by
    conv_lhs => rw [eu]
    exact n77_ai3_F_periodic i t _ _
  rw [ec, ef, ef]
  exact h

/-! ### The theta factors -/

/-- `q^{w²/24}`. -/
def n77_ai3_e1 (τ : ℂ) (w : ℤ) : ℂ := cexp (2 * π * I * τ * (((w : ℝ) ^ 2 / 24 : ℝ) : ℂ))

/-- `q^{−n²/168}`. -/
def n77_ai3_e2 (τ : ℂ) (n : ℤ) : ℂ := cexp (2 * π * I * τ * ((-((n : ℝ) ^ 2 / 168) : ℝ) : ℂ))

/-- `ε(n) = E(−n√v/√42) + sgn n`. -/
def n77_ai3_eps (v : ℝ) (n : ℤ) : ℝ := erfE (√v * (-(n : ℝ)) / √42) - Real.sign (-(n : ℝ))

/-- `G_t(w)q^{w²/24}`. -/
def n77_ai3_GS (t : Fin 3) (τ : ℂ) (w : ℤ) : ℂ := (n77_ai3_G t w : ℂ) * n77_ai3_e1 τ w

/-- `−F_{i,t}(u)ε(u)q^{−u²/168}`. -/
def n77_ai3_AF (i : Fin ((7 - 1) / 2)) (t : Fin 3) (τ : ℂ) (u : ℤ) : ℂ :=
  -(n77_ai3_F i t u : ℂ) * (n77_ai3_eps τ.im u : ℂ) * n77_ai3_e2 τ u

/-- `χ_i(n)·ε(n)·q^{−n²/168}`. -/
def n77_ai3_B1 (i : Fin ((7 - 1) / 2)) (τ : ℂ) (n : ℤ) : ℂ :=
  n77_ac2_chiC 7 (i + 1) n * (n77_ai3_eps τ.im n : ℂ) * n77_ai3_e2 τ n

/-- `R_i(τ) = Σ_{n≥0} χ_{i+1}^{(7)}(n)·ε(n)·q^{−n²/168}`. -/
def n77_ai3_R (τ : ℂ) : Fin ((7 - 1) / 2) → ℂ := fun i ↦ ∑' n : ℕ, n77_ai3_B1 i τ n

lemma n77_ai3_norm_e1 (τ : ℂ) (w : ℤ) :
    ‖n77_ai3_e1 τ w‖ = rexp (-π * (τ.im / 12) * (1 * w + 0) ^ 2) := by
  rw [n77_ai3_e1, norm_cexp_tau_real]; congr 1; ring

lemma n77_ai3_norm_e2 (τ : ℂ) (n : ℤ) :
    ‖n77_ai3_e2 τ n‖ = rexp (π * τ.im * (n : ℝ) ^ 2 / 84) := by
  rw [n77_ai3_e2, norm_cexp_tau_real]; congr 1; ring

lemma n77_ai3_abs_eps {v : ℝ} (hv : 0 < v) (n : ℤ) :
    |n77_ai3_eps v n| ≤ rexp (-π * v * (n : ℝ) ^ 2 / 42) := by
  have hk : 0 < √v / √42 := div_pos (Real.sqrt_pos.2 hv) (Real.sqrt_pos.2 (by norm_num))
  have h := abs_erfE_sub_sign_le (√v * (-(n : ℝ)) / √42)
  have hs : Real.sign (√v * (-(n : ℝ)) / √42) = Real.sign (-(n : ℝ)) := by
    rw [mul_div_right_comm, sign_pos_mul hk]
  rw [hs] at h
  refine h.trans_eq ?_
  congr 1
  rw [div_pow, mul_pow, Real.sq_sqrt hv.le, Real.sq_sqrt (by norm_num)]
  ring

lemma n77_ai3_gauss_bd {τ : ℂ} (hτ : 0 < τ.im) (c : ℤ → ℂ) {C : ℝ} (hc : ∀ n, ‖c n‖ ≤ C) :
    Summable fun n ↦ ‖c n * (n77_ai3_eps τ.im n : ℂ) * n77_ai3_e2 τ n‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_gauss1 (by positivity : 0 < τ.im / 84) one_ne_zero 0).mul_left C)
  rw [norm_mul, norm_mul, n77_ai3_norm_e2, Complex.norm_real, Real.norm_eq_abs]
  have h2 := n77_ai3_abs_eps hτ n
  have hC : 0 ≤ C := (norm_nonneg _).trans (hc 0)
  have he : rexp (-π * τ.im * (n : ℝ) ^ 2 / 42) * rexp (π * τ.im * (n : ℝ) ^ 2 / 84) =
      rexp (-π * (τ.im / 84) * (1 * n + 0) ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖c n‖ * |n77_ai3_eps τ.im n| * rexp (π * τ.im * (n : ℝ) ^ 2 / 84) ≤
      C * (rexp (-π * τ.im * (n : ℝ) ^ 2 / 42) * rexp (π * τ.im * (n : ℝ) ^ 2 / 84)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hc n) h2 (abs_nonneg _) hC)
          (Real.exp_pos _).le
    _ = _ := by rw [he]

lemma n77_ai3_XZ_abs (i : Fin ((7 - 1) / 2)) (x : ℤ × ℤ) : |n77_ai3_XZ i x| ≤ 2 := by
  have h1 := n77_ai3_X0_abs (n77_ai3_aOf i) x.1 x.2
  have h2 := n77_ai3_X0_abs (n77_ai3_aOf i) (-x.1) x.2
  rw [n77_ai3_XZ]
  exact (abs_sub _ _).trans (by linarith)

lemma n77_ai3_F_norm (i : Fin ((7 - 1) / 2)) (t : Fin 3) (u : ℤ) :
    ‖-(n77_ai3_F i t u : ℂ)‖ ≤ 2 := by
  rw [norm_neg, Complex.norm_intCast]
  unfold n77_ai3_F
  split_ifs
  · exact_mod_cast n77_ai3_XZ_abs i _
  · norm_num

lemma n77_ai3_summable_AF (i : Fin ((7 - 1) / 2)) (t : Fin 3) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun u ↦ ‖n77_ai3_AF i t τ u‖ :=
  n77_ai3_gauss_bd hτ _ (n77_ai3_F_norm i t)

lemma n77_ai3_summable_B1 (i : Fin ((7 - 1) / 2)) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun n ↦ ‖n77_ai3_B1 i τ n‖ :=
  n77_ai3_gauss_bd hτ _ (n77_ac2_chiC_norm 7 (i + 1))

lemma n77_ai3_G_abs (t : Fin 3) (w : ℤ) : |n77_ai3_G t w| ≤ 1 := by
  unfold n77_ai3_G; split_ifs <;> simp_all

lemma n77_ai3_summable_GS (t : Fin 3) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun w ↦ ‖n77_ai3_GS t τ w‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun w ↦ ?_)
    (summable_gauss1 (by positivity : 0 < τ.im / 12) one_ne_zero 0)
  rw [n77_ai3_GS, norm_mul, n77_ai3_norm_e1, Complex.norm_intCast]
  have h := n77_ai3_G_abs t w
  have : 0 ≤ rexp (-π * (τ.im / 12) * (1 * w + 0) ^ 2) := (Real.exp_pos _).le
  have h' : |(n77_ai3_G t w : ℝ)| ≤ 1 := by exact_mod_cast h
  nlinarith

/-! ### The `w`-sums -/

lemma n77_ai3_G_supp (t : Fin 3) (w : ℤ) (h : n77_ai3_G t w ≠ 0) :
    w % 6 = n77_ai3_tOf t := by
  fin_cases t <;> simp only [n77_ai3_G, n77_ai3_tOf] at h ⊢ <;> split_ifs at h <;> simp_all <;>
    omega

/-- `Σ_w G₁(w)q^{w²/24} = η(τ)` (Euler's pentagonal theorem). -/
theorem n77_ai3_G1 {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (n77_ai3_GS 0 τ) (ModularForm.eta τ) := by
  have hP := (QSeries.Analytic.Quintuple.hasSum_pent (qOf_ne_zero τ) (norm_qOf_lt_one hτ)).mul_left
    (cexp (2 * π * I * τ / 24))
  rw [← eta_eq_qPochhammerInf hτ] at hP
  have hJ : HasSum (fun j : ℤ ↦ n77_ai3_GS 0 τ (1 - 6 * j)) (ModularForm.eta τ) := by
    refine hP.congr_fun fun j ↦ ?_
    have hG : ((n77_ai3_G 0 (1 - 6 * j) : ℤ) : ℂ) = (-1 : ℂ) ^ j := by
      rcases Int.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
      · have : (1 - 6 * j) % 12 = 1 := by omega
        simp only [n77_ai3_G, n77_ai3_tOf0, this]
        rw [Even.neg_one_zpow ⟨k, hk⟩]; norm_num
      · have : (1 - 6 * j) % 12 = 7 := by omega
        simp only [n77_ai3_G, n77_ai3_tOf0, this]
        rw [Odd.neg_one_zpow ⟨k, hk⟩]; norm_num
    rw [n77_ai3_GS, hG, qOf, ← Complex.exp_int_mul, n77_ai3_e1,
      show ∀ A B C : ℂ, A * (B * C) = B * (A * C) from fun A B C ↦ by ring, ← Complex.exp_add]
    congr 2
    have h2 := QSeries.Analytic.Quintuple.zP_mul_two j
    have : (QSeries.Analytic.Quintuple.zP j : ℂ) = (j * (3 * j - 1) : ℤ) / 2 := by
      rw [← h2]; push_cast; ring
    rw [this]; push_cast; ring
  have hinj : Function.Injective (fun j : ℤ ↦ 1 - 6 * j) := fun a b h ↦ by simp at h; omega
  refine (hinj.hasSum_iff fun w hw ↦ ?_).1 hJ
  rw [n77_ai3_GS]
  by_contra h
  have h1 := n77_ai3_G_supp 0 w (by intro h0; apply h; rw [h0]; simp)
  rw [n77_ai3_tOf0] at h1
  exact hw ⟨(1 - w) / 6, show 1 - 6 * ((1 - w) / 6) = w by omega⟩

lemma n77_ai3_GS_neg (τ : ℂ) (w : ℤ) :
    n77_ai3_GS 1 τ w = -n77_ai3_GS 0 τ (-w) ∧ n77_ai3_GS 2 τ (-w) = -n77_ai3_GS 2 τ w := by
  have e : n77_ai3_e1 τ (-w) = n77_ai3_e1 τ w := by simp [n77_ai3_e1]
  have h1 : n77_ai3_G 1 w = -n77_ai3_G 0 (-w) := by
    simp only [n77_ai3_G, n77_ai3_tOf0, n77_ai3_tOf1]
    split_ifs <;> omega
  have h2 : n77_ai3_G 2 (-w) = -n77_ai3_G 2 w := by
    simp only [n77_ai3_G, n77_ai3_tOf2]
    split_ifs <;> omega
  simp only [n77_ai3_GS, e, h1, h2]
  push_cast
  constructor <;> ring

lemma n77_ai3_tsum_GS {τ : ℂ} (hτ : 0 < τ.im) :
    ∑' w, n77_ai3_GS 0 τ w = ModularForm.eta τ ∧ ∑' w, n77_ai3_GS 1 τ w = -ModularForm.eta τ ∧
      ∑' w, n77_ai3_GS 2 τ w = 0 := by
  have h0 := (n77_ai3_G1 hτ).tsum_eq
  refine ⟨h0, ?_, ?_⟩
  · rw [tsum_congr fun w ↦ (n77_ai3_GS_neg τ w).1, tsum_neg, ← h0]
    congr 1
    exact (Equiv.neg ℤ).tsum_eq (n77_ai3_GS 0 τ)
  · set S := ∑' w, n77_ai3_GS 2 τ w with hS
    have e : S = -S := by
      conv_lhs => rw [hS, ← (Equiv.neg ℤ).tsum_eq]
      rw [hS, ← tsum_neg]
      exact tsum_congr fun w ↦ (n77_ai3_GS_neg τ w).2
    linear_combination e / 2

/-! ### The correction series of `c₁` -/

/-- `(x, y) ↦ (x − 7y, x − y)`. -/
def n77_ai3_psi (x : ℤ × ℤ) : ℤ × ℤ := (x.1 - 7 * x.2, x.1 - x.2)

lemma n77_ai3_psi_inj : Function.Injective n77_ai3_psi := fun a b h ↦ by
  simp only [n77_ai3_psi, Prod.mk.injEq] at h
  ext <;> omega

/-- The summand in `(u, w)`. -/
def n77_ai3_g (i : Fin ((7 - 1) / 2)) (τ : ℂ) (p : ℤ × ℤ) : ℂ :=
  ∑ t : Fin 3, n77_ai3_AF i t τ p.1 * n77_ai3_GS t τ p.2

lemma n77_ai3_corr1_eq (i : Fin ((7 - 1) / 2)) (τ : ℂ) (x : ℤ × ℤ) :
    n77_ai3_X i x * n77_ai3_corr n77_ai3_c1 τ (n77_ai3_r x) = n77_ai3_g i τ (n77_ai3_psi x) := by
  have hq : cexp (2 * π * I * τ * ((((x.1 : ℝ) ^ 2 - 7 * (x.2 : ℝ) ^ 2) / 28 : ℝ) : ℂ)) =
      n77_ai3_e2 τ (x.1 - 7 * x.2) * n77_ai3_e1 τ (x.1 - x.2) := by
    rw [n77_ai3_e1, n77_ai3_e2, ← Complex.exp_add]; congr 1; push_cast; ring
  have hQ : -Qf ((14 : ℕ) : ℝ) ((2 : ℕ) : ℝ) n77_ai3_c1 = 42 := by rw [n77_ai3_Qc1]; norm_num
  have hs : erfE (√τ.im * ((x.1 : ℝ) - 7 * x.2) / √42) - Real.sign ((x.1 : ℝ) - 7 * x.2) =
      -n77_ai3_eps τ.im (x.1 - 7 * x.2) := by
    rw [n77_ai3_eps]; push_cast
    rw [show √τ.im * -((x.1 : ℝ) - 7 * x.2) / √42 = -(√τ.im * ((x.1 : ℝ) - 7 * x.2) / √42) by
      ring, erfE_neg, Real.sign_neg]
    ring
  simp only [n77_ai3_corr, rhoC, n77_ai3_Bc1, n77_ai3_Qr, n77_ai3_B0, hQ, hs, hq, n77_ai3_X,
    n77_ai3_g, n77_ai3_psi, n77_ai3_AF, n77_ai3_GS]
  rw [show x = (x.1, x.2) from rfl, n77_ai3_X_split]
  push_cast
  simp only [mul_zero, Complex.exp_zero, mul_one, sum_mul]
  refine sum_congr rfl fun t _ ↦ ?_
  ring

lemma n77_ai3_g_supp (i : Fin ((7 - 1) / 2)) (τ : ℂ) :
    Function.support (n77_ai3_g i τ) ⊆ Set.range n77_ai3_psi := by
  intro p hp
  obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  have hF : n77_ai3_F i t p.1 ≠ 0 := fun h ↦ ht (by simp [n77_ai3_AF, h])
  have hG : n77_ai3_G t p.2 ≠ 0 := fun h ↦ ht (by simp [n77_ai3_GS, h])
  have h1 := n77_ai3_G_supp t p.2 hG
  have h2 : (p.1 - n77_ai3_tOf t) % 6 = 0 := by
    by_contra h; exact hF (by simp [n77_ai3_F, h])
  refine ⟨((7 * p.2 - p.1) / 6, (p.2 - p.1) / 6), ?_⟩
  simp only [n77_ai3_psi]
  ext <;> simp only <;> omega

/-- **The correction series of `c₁`**: `Σ_x X_i(x)·[correction of c₁](r(x)) = 2η(τ)R_i(τ)`. -/
theorem n77_ai3_corr1 {τ : ℂ} (hτ : 0 < τ.im) (i : Fin ((7 - 1) / 2)) :
    ∑' x, n77_ai3_X i x * n77_ai3_corr n77_ai3_c1 τ (n77_ai3_r x) =
      2 * ModularForm.eta τ * n77_ai3_R τ i := by
  have sP : ∀ t : Fin 3, Summable fun p : ℤ × ℤ ↦ n77_ai3_AF i t τ p.1 * n77_ai3_GS t τ p.2 :=
    fun t ↦ summable_mul_of_summable_norm (n77_ai3_summable_AF i t hτ) (n77_ai3_summable_GS t hτ)
  have eP : ∀ t : Fin 3, ∑' p : ℤ × ℤ, n77_ai3_AF i t τ p.1 * n77_ai3_GS t τ p.2 =
      (∑' u, n77_ai3_AF i t τ u) * ∑' w, n77_ai3_GS t τ w := fun t ↦
    (tsum_mul_tsum_of_summable_norm (n77_ai3_summable_AF i t hτ)
      (n77_ai3_summable_GS t hτ)).symm
  rw [tsum_congr (n77_ai3_corr1_eq i τ), n77_ai3_psi_inj.tsum_eq (n77_ai3_g_supp i τ)]
  simp only [n77_ai3_g]
  rw [Summable.tsum_finsetSum fun t _ ↦ sP t]
  simp only [eP, Fin.sum_univ_three]
  obtain ⟨g0, g1, g2⟩ := n77_ai3_tsum_GS hτ
  rw [g0, g1, g2]
  have hB : HasSum (n77_ai3_B1 i τ) (2 * n77_ai3_R τ i) := by
    have hs : Summable fun n : ℕ ↦ n77_ai3_B1 i τ n :=
      (n77_ai3_summable_B1 i hτ).of_norm.comp_injective Nat.cast_injective
    have h1 : HasSum (fun n : ℕ ↦ n77_ai3_B1 i τ n) (n77_ai3_R τ i) := hs.hasSum
    have h0 : n77_ai3_B1 i τ 0 = 0 := by simp [n77_ai3_B1, n77_ac2_chiC_zero]
    have hneg : ∀ n : ℤ, n77_ai3_B1 i τ (-n) = n77_ai3_B1 i τ n := fun n ↦ by
      have he : n77_ai3_eps τ.im (-n) = -n77_ai3_eps τ.im n := by
        simp only [n77_ai3_eps, Int.cast_neg, neg_neg, Real.sign_neg]
        rw [show √τ.im * (n : ℝ) / √42 = -(√τ.im * (-(n : ℝ)) / √42) by ring, erfE_neg]
        ring
      simp only [n77_ai3_B1, he, n77_ac2_chiC_odd, n77_ai3_e2]
      push_cast
      ring_nf
    have h2 : HasSum (fun n : ℕ ↦ n77_ai3_B1 i τ (-((n : ℤ) + 1))) (n77_ai3_R τ i) := by
      have := (hasSum_nat_add_iff' 1).2 h1
      simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, h0, sub_zero] at this
      refine this.congr_fun fun n ↦ ?_
      rw [hneg]; push_cast; rfl
    rw [two_mul]
    exact h1.of_nat_of_neg_add_one h2
  have hA : ∑' u, n77_ai3_AF i 0 τ u - ∑' u, n77_ai3_AF i 1 τ u = 2 * n77_ai3_R τ i := by
    rw [← (n77_ai3_summable_AF i 0 hτ).of_norm.tsum_sub (n77_ai3_summable_AF i 1 hτ).of_norm,
      ← hB.tsum_eq]
    refine tsum_congr fun u ↦ ?_
    have hc := n77_ai3_F_chi i u
    simp only [n77_ai3_AF, n77_ai3_B1, n77_ac2_chiC]
    have hc' : ((n77_ac2_chiP 7 ((i : ℕ) + 1) u : ℤ) : ℂ) =
        -((n77_ai3_F i 0 u : ℤ) : ℂ) + (n77_ai3_F i 1 u : ℤ) := by
      rw [show n77_ac2_chiP 7 ((i : ℕ) + 1) u = -n77_ai3_F i 0 u + n77_ai3_F i 1 u by omega]
      push_cast; ring
    rw [hc']
    ring
  linear_combination ModularForm.eta τ * hA

/-! ### The correction series of `c₂` -/

lemma n77_ai3_X_negy (i : Fin ((7 - 1) / 2)) (x y : ℤ) :
    n77_ai3_X i (x, -y) = n77_ai3_X i (x, y) := by
  simp only [n77_ai3_X, n77_ai3_XZ, n77_ai3_X0]
  have h1 : (x + -y) % 2 = (x + y) % 2 := by omega
  have h2 : (-x + -y) % 2 = (-x + y) % 2 := by omega
  rw [h1, h2]

lemma n77_ai3_corr2_eq (i : Fin ((7 - 1) / 2)) (τ : ℂ) (x y : ℤ) :
    n77_ai3_X i (x, -y) * n77_ai3_corr n77_ai3_c2 τ (n77_ai3_r (x, -y)) =
      -(n77_ai3_X i (x, y) * n77_ai3_corr n77_ai3_c1 τ (n77_ai3_r (x, y))) := by
  have hQ1 : -Qf ((14 : ℕ) : ℝ) ((2 : ℕ) : ℝ) n77_ai3_c1 = 42 := by rw [n77_ai3_Qc1]; norm_num
  have hQ2 : -Qf ((14 : ℕ) : ℝ) ((2 : ℕ) : ℝ) n77_ai3_c2 = 42 := by rw [n77_ai3_Qc2]; norm_num
  rw [n77_ai3_X_negy]
  simp only [n77_ai3_corr, rhoC, n77_ai3_Bc1, n77_ai3_Bc2, n77_ai3_Qr, n77_ai3_B0, hQ1, hQ2]
  push_cast
  rw [show √τ.im * (-(x : ℝ) - 7 * -(y : ℝ)) / √42 = -(√τ.im * ((x : ℝ) - 7 * y) / √42) by ring,
    erfE_neg, show -(x : ℝ) - 7 * -(y : ℝ) = -((x : ℝ) - 7 * y) by ring, Real.sign_neg]
  push_cast
  ring_nf

/-- **The correction series of `c₂`**: `Σ_x X_i(x)·[correction of c₂](r(x)) = −2η(τ)R_i(τ)`. -/
theorem n77_ai3_corr2 {τ : ℂ} (hτ : 0 < τ.im) (i : Fin ((7 - 1) / 2)) :
    ∑' x, n77_ai3_X i x * n77_ai3_corr n77_ai3_c2 τ (n77_ai3_r x) =
      -(2 * ModularForm.eta τ * n77_ai3_R τ i) := by
  rw [← n77_ai3_corr1 hτ i, ← tsum_neg,
    ← ((Equiv.refl ℤ).prodCongr (Equiv.neg ℤ)).tsum_eq]
  refine tsum_congr fun x ↦ ?_
  simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Equiv.neg_apply]
  exact n77_ai3_corr2_eq i τ x.1 x.2

end MockTheta.N77
