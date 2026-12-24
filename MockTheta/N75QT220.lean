module

public import MockTheta.N75QVec
public import MockTheta.N73FT106
import Mathlib.Tactic

/-!
# v209 Theorem 220: the two halves of every component at the rational points

The vector `G = (u, 𝔳 + 𝔴, 𝔳 − 𝔴)` of the 6k(k + 1) `K₀`-series of v209 (`MockTheta.V209.uK`,
`vK`, `wK`), indexed by `Fin 3 × (Fin (2k + 2) × Fin k)`:

* `n75_q_G_eq`: each component is the general `K₀`-series of `MockTheta.N75QVec` on the upper
  half-plane;
* `n75_q_W`, `n75_q_W_sq`: the matrix of `τ ↦ −1/τ` in this basis,
  `W = [0, C/2, C/2; C⁻¹, K/2, −K/2; C⁻¹, −K/2, K/2]`, `W² = 1`, and `G(−1/τ) = W·G(τ)`
  (`n75_q_hmod`, from Theorem 219 (a)–(c));
* `n75_q_setting`: `G` is a vector as in Lemma P71 with `s = ½` (`n73f_Setting`), with
  `κ = Q(a)`, `Q(y₁)`, `Q(y₁) + ½` and the Fourier coefficients `A_m = Σ_{Q(r) = m+κ} c(r)`;
* `n75_q_hdec`: the decay of the halves;
* `n75_q_theorem220`: Theorem 220, from Theorems 104 (a) and 106 (a) for vectors as in
  Lemma P71.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic MockTheta.N65 MockTheta.N73 MockTheta.V209
  MockTheta.ZwegersS
open scoped Real

noncomputable section

namespace MockTheta.N75

variable {k : ℕ}

/-! ### The series of one coset -/

/-- `Σ_n w(r)s(n)K₀(2π|Q(r)|v)e(Q(r)u)`, `r = x + n`. -/
def n75_q_P (k : ℕ) (x : ℝ × ℝ) (s : ℤ × ℤ → ℂ) (τ : ℂ) : ℂ :=
  ∑' n, (n75_q_w k x n : ℂ) * s n * (K0 (2 * π * |QQ k (pt x n)| * τ.im) : ℂ) *
    cexp (2 * π * I * QQ k (pt x n) * τ.re)

lemma n75_q_Vk (x : ℝ × ℝ) (τ : ℂ) : Vk k x τ = (√τ.im : ℂ) * n75_q_P k x (fun _ ↦ 1) τ := by
  simp only [Vk, n75_q_P, mul_one]

lemma n75_q_Uk (x : ℝ × ℝ) (τ : ℂ) :
    Uk k x τ = (√τ.im : ℂ) * n75_q_P k x (fun n ↦ (-1 : ℂ) ^ (n.1 + n.2)) τ := rfl

lemma n75_q_P_summ (X Y : ℤ) (hX : Odd X) (s : ℤ × ℤ → ℂ) (hs : ∀ n, ‖s n‖ ≤ 2) {τ : ℂ}
    (hτ : 0 < τ.im) : Summable fun n ↦ (n75_q_w k (od k X Y) n : ℂ) * s n *
      (K0 (2 * π * |QQ k (pt (od k X Y) n)| * τ.im) : ℂ) *
        cexp (2 * π * I * QQ k (pt (od k X Y) n) * τ.re) := by
  have hx : ¬ ((8 * k + 8 : ℤ) ∣ X ∧ (8 * k + 4 : ℤ) ∣ Y) := by
    rintro ⟨h, -⟩
    have h2 : (2 : ℤ) ∣ X := dvd_trans ⟨4 * k + 4, by ring⟩ h
    exact (Int.not_even_iff_odd.2 hX) (even_iff_two_dvd.2 h2)
  have hε : (0 : ℝ) < 1 / (8 * k + 8) ^ 2 := by positivity
  refine ((summable_w (k := k) hε hτ (cls_eps X Y hx)).mul_left 2).of_norm_bounded fun n ↦ ?_
  rw [norm_mul, norm_mul, norm_mul, n75_q_norm_E, mul_one, norm_real, norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (w_nonneg _), abs_of_nonneg (K0_nonneg _)]
  have := w_nonneg (k := k) (pt (od k X Y) n)
  have := K0_nonneg (2 * π * |QQ k (pt (od k X Y) n)| * τ.im)
  calc n75_q_w k (od k X Y) n * ‖s n‖ * K0 (2 * π * |QQ k (pt (od k X Y) n)| * τ.im)
      = ‖s n‖ * (n75_q_w k (od k X Y) n * K0 (2 * π * |QQ k (pt (od k X Y) n)| * τ.im)) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hs n) (by positivity)

lemma n75_q_P_lin (X Y : ℤ) (hX : Odd X) (s : ℤ × ℤ → ℂ) (hs : ∀ n, ‖s n‖ ≤ 1) (a b : ℂ)
    {τ : ℂ} (hτ : 0 < τ.im) :
    n75_q_P k (od k X Y) (fun n ↦ a * (1 + b * s n)) τ =
      a * (n75_q_P k (od k X Y) (fun _ ↦ 1) τ + b * n75_q_P k (od k X Y) s τ) := by
  have h1 := n75_q_P_summ (k := k) X Y hX (fun _ ↦ 1) (fun n ↦ by simp) hτ
  have h2 := n75_q_P_summ (k := k) X Y hX s (fun n ↦ (hs n).trans (by norm_num)) hτ
  rw [n75_q_P, n75_q_P, n75_q_P, ← tsum_mul_left, ← h1.tsum_add (h2.mul_left b), ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  ring

/-- The terms of `n75_q_ser` on one coset. -/
lemma n75_q_ser_piece (x : ℝ × ℝ) (s : ℤ × ℤ → ℂ) (τ : ℂ) :
    ∑' n, (n75_q_w k x n : ℂ) * s n * (cexp (2 * π * I * QQ k (pt x n) * τ.re) *
      ((sqrtK0 (2 * π * |QQ k (pt x n)|) τ.im : ℝ) : ℂ)) = (√τ.im : ℂ) * n75_q_P k x s τ := by
  rw [n75_q_P, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [sqrtK0, ← n65e_K0_eq]
  push_cast
  ring

lemma n75_q_negpow_sub (t : ℕ) (ht : t ≤ k) :
    (-1 : ℂ) ^ ((k : ℤ) - t) = (-1 : ℂ) ^ (k - t) := by
  rw [← zpow_natCast, Nat.cast_sub ht]

/-- `u_{α,β}` is the series of `n75_q_cU`. -/
lemma n75_q_ser_U (x : n75_q_Ix k) {τ : ℂ} (hτ : 0 < τ.im) :
    n75_q_ser (n75_q_cU k x) (n75_q_QU k x) τ = uK k x.1 x.2 τ := by
  have hs := n75_q_summable (n75_q_hyp_U x) hτ
  rw [n75_q_ser, (hs.comp_injective Sum.inl_injective).tsum_sum
    (hs.comp_injective Sum.inr_injective)]
  simp only [n75_q_f, n75_q_cU, n75_q_QU, Sum.elim_inl, Sum.elim_inr, zero_mul, tsum_zero,
    add_zero]
  rw [n75_q_ser_piece, uK, n75_q_Uk]

/-- `𝔳 + (−1)^e𝔴` is the series of `n75_q_cS e`. -/
lemma n75_q_ser_S (e : ℕ) (x : n75_q_Ix k) {τ : ℂ} (hτ : 0 < τ.im) :
    n75_q_ser (n75_q_cS k e x) (n75_q_QS k x) τ =
      vK k x.1 x.2 τ + (-1) ^ e * wK k x.1 x.2 τ := by
  have hs := n75_q_summable (n75_q_hyp_S e x) hτ
  have ht : (x.2 : ℕ) ≤ k := x.2.2.le
  rw [n75_q_ser, (hs.comp_injective Sum.inl_injective).tsum_sum
    (hs.comp_injective Sum.inr_injective)]
  simp only [n75_q_f, n75_q_cS, n75_q_QS, Sum.elim_inl, Sum.elim_inr]
  rw [n75_q_ser_piece, n75_q_ser_piece]
  have hj : Odd (2 * ((x.1 : ℕ) : ℤ) + 1) := ⟨_, rfl⟩
  have hsg : ∀ n : ℤ × ℤ, ‖(-1 : ℂ) ^ (n.1 + n.2)‖ ≤ 1 := fun n ↦ by simp
  have e1 : n75_q_P k (n75_q_y1 k x)
      (fun n ↦ 1 + (-1) ^ e * (-1 : ℂ) ^ (0 : ℤ) * (-1 : ℂ) ^ (n.1 + n.2)) τ =
      1 * (n75_q_P k (n75_q_y1 k x) (fun _ ↦ 1) τ +
        (-1) ^ e * n75_q_P k (n75_q_y1 k x) (fun n ↦ (-1 : ℂ) ^ (n.1 + n.2)) τ) := by
    rw [← n75_q_P_lin _ _ hj _ hsg _ _ hτ]
    congr 1; funext n; simp
  have e2 : n75_q_P k (n75_q_y2 k x)
      (fun n ↦ -(1 + (-1) ^ e * (-1 : ℂ) ^ ((k : ℤ) - (x.2 : ℕ)) * (-1 : ℂ) ^ (n.1 + n.2))) τ =
      -1 * (n75_q_P k (n75_q_y2 k x) (fun _ ↦ 1) τ +
        ((-1) ^ e * (-1 : ℂ) ^ (k - (x.2 : ℕ))) *
          n75_q_P k (n75_q_y2 k x) (fun n ↦ (-1 : ℂ) ^ (n.1 + n.2)) τ) := by
    rw [← n75_q_P_lin _ _ hj _ hsg _ _ hτ, n75_q_negpow_sub _ ht]
    congr 1; funext n; ring
  rw [e1, e2, vK, wK, n75_q_Vk, n75_q_Vk, n75_q_Uk, n75_q_Uk]
  ring

/-! ### The vector -/

/-- The index set `Fin 3 × (Fin (2k + 2) × Fin k)`: the blocks `u`, `𝔳 + 𝔴`, `𝔳 − 𝔴`. -/
abbrev n75_q_I (k : ℕ) : Type := Fin 3 × n75_q_Ix k

/-- The components of `G = (u, 𝔳 + 𝔴, 𝔳 − 𝔴)`. -/
def n75_q_Gc (k : ℕ) : Fin 3 → n75_q_Ix k → ℂ → ℂ
  | 0, x, τ => uK k x.1 x.2 τ
  | 1, x, τ => vK k x.1 x.2 τ + wK k x.1 x.2 τ
  | 2, x, τ => vK k x.1 x.2 τ - wK k x.1 x.2 τ

/-- The vector `G`. -/
def n75_q_G (k : ℕ) (p : n75_q_I k) (τ : ℂ) : ℂ := n75_q_Gc k p.1 p.2 τ

/-- The coefficients of the components. -/
def n75_q_cc (k : ℕ) : Fin 3 → n75_q_Ix k → n75_q_J → ℂ
  | 0, x => n75_q_cU k x
  | 1, x => n75_q_cS k 0 x
  | 2, x => n75_q_cS k 1 x

/-- The frequencies of the components. -/
def n75_q_QQc (k : ℕ) : Fin 3 → n75_q_Ix k → n75_q_J → ℝ
  | 0, x => n75_q_QU k x
  | 1, x => n75_q_QS k x
  | 2, x => n75_q_QS k x

/-- The cosets `κ + ℤ` of the frequencies: `Q(a)`, `Q(y₁)`, `Q(y₁) + ½`. -/
def n75_q_kapc (k : ℕ) : Fin 3 → n75_q_Ix k → ℝ
  | 0, x => QQ k (n75_q_aE k x)
  | 1, x => QQ k (n75_q_y1 k x) + ((0 : ℕ) : ℝ) / 2
  | 2, x => QQ k (n75_q_y1 k x) + ((1 : ℕ) : ℝ) / 2

/-- `κ` of the vector. -/
def n75_q_kap (k : ℕ) (p : n75_q_I k) : ℝ := n75_q_kapc k p.1 p.2

/-- The Fourier coefficients `A_m = Σ_{Q(r) = m+κ} c(r)` of the vector. -/
def n75_q_AA (k : ℕ) (p : n75_q_I k) (m : ℤ) : ℂ :=
  n75_q_A (n75_q_cc k p.1 p.2) (n75_q_QQc k p.1 p.2) (n75_q_kap k p) m

lemma n75_q_hyp (p : n75_q_I k) :
    n75_q_Hyp (n75_q_cc k p.1 p.2) (n75_q_QQc k p.1 p.2) (n75_q_kap k p) (n75_q_mu k) := by
  obtain ⟨a, x⟩ := p
  match a with
  | 0 => exact n75_q_hyp_U x
  | 1 => exact n75_q_hyp_S 0 x
  | 2 => exact n75_q_hyp_S 1 x

lemma n75_q_G_eq (p : n75_q_I k) {τ : ℂ} (hτ : 0 < τ.im) :
    n75_q_G k p τ = n75_q_ser (n75_q_cc k p.1 p.2) (n75_q_QQc k p.1 p.2) τ := by
  obtain ⟨a, x⟩ := p
  match a with
  | 0 => exact (n75_q_ser_U x hτ).symm
  | 1 =>
    change n75_q_Gc k 1 x τ = _
    rw [n75_q_cc, n75_q_QQc, n75_q_ser_S 0 x hτ]; simp [n75_q_Gc]
  | 2 =>
    change n75_q_Gc k 2 x τ = _
    rw [n75_q_cc, n75_q_QQc, n75_q_ser_S 1 x hτ]; simp [n75_q_Gc, sub_eq_add_neg]

/-! ### The matrix of `τ ↦ −1/τ` -/

/-- `C`, `C⁻¹`, `K` of Theorem 219 as complex matrices. -/
abbrev n75_q_Cc (k : ℕ) : Matrix (n75_q_Ix k) (n75_q_Ix k) ℂ := (Cmat k).map ((↑) : ℝ → ℂ)
abbrev n75_q_Ci (k : ℕ) : Matrix (n75_q_Ix k) (n75_q_Ix k) ℂ := (Cinv k).map ((↑) : ℝ → ℂ)
abbrev n75_q_Kc (k : ℕ) : Matrix (n75_q_Ix k) (n75_q_Ix k) ℂ := (Kmat k).map ((↑) : ℝ → ℂ)

/-- The blocks of `W = [0, C/2, C/2; C⁻¹, K/2, −K/2; C⁻¹, −K/2, K/2]`. -/
def n75_q_Bl (k : ℕ) : Fin 3 → Fin 3 → Matrix (n75_q_Ix k) (n75_q_Ix k) ℂ
  | 0, 0 => 0
  | 0, 1 => (1 / 2 : ℂ) • n75_q_Cc k
  | 0, 2 => (1 / 2 : ℂ) • n75_q_Cc k
  | 1, 0 => n75_q_Ci k
  | 1, 1 => (1 / 2 : ℂ) • n75_q_Kc k
  | 1, 2 => -((1 / 2 : ℂ) • n75_q_Kc k)
  | 2, 0 => n75_q_Ci k
  | 2, 1 => -((1 / 2 : ℂ) • n75_q_Kc k)
  | 2, 2 => (1 / 2 : ℂ) • n75_q_Kc k

/-- The matrix `W` of `τ ↦ −1/τ` in the basis `(u, 𝔳 + 𝔴, 𝔳 − 𝔴)`. -/
def n75_q_W (k : ℕ) : Matrix (n75_q_I k) (n75_q_I k) ℂ := fun p q ↦ n75_q_Bl k p.1 q.1 p.2 q.2

lemma n75_q_map_mul (A B : Matrix (n75_q_Ix k) (n75_q_Ix k) ℝ) (h : A * B = 1) :
    A.map ((↑) : ℝ → ℂ) * B.map ((↑) : ℝ → ℂ) = 1 := by
  have e : ∀ M : Matrix (n75_q_Ix k) (n75_q_Ix k) ℝ, M.map ((↑) : ℝ → ℂ) = M.map ofRealHom :=
    fun M ↦ rfl
  rw [e, e, ← Matrix.map_mul, h]
  exact Matrix.map_one _ (map_zero _) (map_one _)

lemma n75_q_BB (a c : Fin 3) :
    n75_q_Bl k a 0 * n75_q_Bl k 0 c + n75_q_Bl k a 1 * n75_q_Bl k 1 c +
      n75_q_Bl k a 2 * n75_q_Bl k 2 c = if a = c then 1 else 0 := by
  have hCi := n75_q_map_mul (k := k) _ _ (Cmat_mul_Cinv k)
  have hiC := n75_q_map_mul (k := k) _ _ (Cinv_mul_Cmat k)
  have hK := n75_q_map_mul (k := k) _ _ (Kmat_sq k)
  match a, c with
  | 0, 0 => simp only [n75_q_Bl, smul_mul_assoc, hCi]; simp; module
  | 0, 1 => simp only [n75_q_Bl, smul_mul_assoc, mul_smul_comm, mul_neg]; simp
  | 0, 2 => simp only [n75_q_Bl, smul_mul_assoc, mul_smul_comm, mul_neg]; simp
  | 1, 0 => simp only [n75_q_Bl, smul_mul_assoc, neg_mul]; simp
  | 1, 1 => simp only [n75_q_Bl, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, hK, hiC]
            simp; module
  | 1, 2 => simp only [n75_q_Bl, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, hK, hiC]
            simp; module
  | 2, 0 => simp only [n75_q_Bl, smul_mul_assoc, neg_mul]; simp
  | 2, 1 => simp only [n75_q_Bl, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, hK, hiC]
            simp; module
  | 2, 2 => simp only [n75_q_Bl, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, hK, hiC]
            simp; module

lemma n75_q_W_sq : n75_q_W k * n75_q_W k = 1 := by
  ext ⟨a, x⟩ ⟨c, z⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [n75_q_W]
  rw [← Matrix.mul_apply, ← Matrix.mul_apply, ← Matrix.mul_apply, ← Matrix.add_apply,
    ← Matrix.add_apply, n75_q_BB a c, Matrix.one_apply]
  by_cases h : a = c
  · subst h; simp [Matrix.one_apply]
  · simp [h]

/-! ### The law under `τ ↦ −1/τ` and the setting of Lemma P71 -/

lemma n75_q_hmod (p : n75_q_I k) (z : ℂ) (hz : 0 < z.im) :
    n75_q_G k p (-1 / z) = ∑ j, n75_q_W k p j * n75_q_G k j z := by
  obtain ⟨a, x⟩ := p
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [n75_q_W, n75_q_G]
  have hA : uK k x.1 x.2 (-1 / z) = ∑ y : n75_q_Ix k, (Cmat k x y : ℂ) * vK k y.1 y.2 z := by
    rw [theorem219_a z hz x.1 x.2, Fintype.sum_prod_type]
  have hB : vK k x.1 x.2 (-1 / z) = ∑ y : n75_q_Ix k, (Cinv k x y : ℂ) * uK k y.1 y.2 z := by
    rw [(theorem219_b_full (k := k)).2 z hz x.1 x.2, Fintype.sum_prod_type]
  have hC : wK k x.1 x.2 (-1 / z) = ∑ y : n75_q_Ix k, (Kmat k x y : ℂ) * wK k y.1 y.2 z := by
    rw [(theorem219_c_full (k := k)).2 z hz x.1 x.2, Fintype.sum_prod_type]
  match a with
  | 0 =>
    simp only [n75_q_Gc, n75_q_Bl, Matrix.zero_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, zero_mul, Finset.sum_const_zero, zero_add]
    rw [hA, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  | 1 =>
    simp only [n75_q_Gc, n75_q_Bl, Matrix.neg_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul]
    rw [hB, hC]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  | 2 =>
    simp only [n75_q_Gc, n75_q_Bl, Matrix.neg_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul]
    rw [hB, hC]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring

/-- **`G` in the setting of Lemma P71** with `s = ½`: Fourier expansions
`G_p(x + iy) = √y·Σ_m A_{p,m}K₀(2π|m + κ_p|y)e((m + κ_p)x)`, `A_{p,m} = O(|m + κ_p|)`,
`A_{p,m} = 0` if `m + κ_p = 0`, `G(−1/τ) = W·G(τ)`, `W² = 1`, ℝ-differentiable. -/
theorem n75_q_setting : n73f_Setting (n75_q_kap k) (n75_q_AA k) (n75_q_W k) (n75_q_G k) where
  hW := n75_q_W_sq
  hA0 p m hm := n75_q_A_zero (n75_q_hyp p) m hm
  hgrowth := by
    choose B hB using fun p ↦ n75_q_A_le (n75_q_hyp (k := k) p)
    refine ⟨1, ∑ p, |B p|, fun p m ↦ (hB p m).trans ?_⟩
    refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (by positivity)
    exact Finset.single_le_sum (fun p _ ↦ abs_nonneg (B p)) (Finset.mem_univ p)
  hexp p x y hy := by
    rw [n75_q_G_eq p (by simpa using hy)]
    exact n75_q_hexp (n75_q_hyp p) x y hy
  hmod := n75_q_hmod
  hsmooth p := (n75_q_diff (n75_q_hyp p)).congr fun z hz ↦ n75_q_G_eq p hz

/-- **The decay of the halves**: `|F_p(z)| ≤ C·e^{−πμ|Im z|}` for `|Im z| ≥ 1`. -/
lemma n75_q_hdec : ∃ C c : ℝ, 0 < c ∧ ∀ p z, 1 ≤ |z.im| →
    ‖n65fF (n75_q_kap k) (n75_q_AA k) (1 / 2) p z‖ ≤ C * Real.exp (-(c * |z.im|)) := by
  choose C hC0 hC using fun p ↦ n75_q_decay (κv := n75_q_kap k) (Av := n75_q_AA k) (i := p)
    (n75_q_hyp p) (fun m ↦ rfl)
  refine ⟨∑ p, C p, π * n75_q_mu k, by have := n75_q_mu_pos (k := k); positivity,
    fun p z hz ↦ (hC p z hz).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun p _ ↦ hC0 p) (Finset.mem_univ p))
    (Real.exp_pos _).le

/-- **v209 Theorem 220.** For every `k` and each of the 6k(k + 1) functions `g = G_p` of the
vector `G = (u_{α,β}, 𝔳_{j,l} + 𝔴_{j,l}, 𝔳_{j,l} − 𝔴_{j,l})` (`n75_q_G`): `g` has the expansion
`g(x + iy) = √y·Σ_m A_m K₀(2π|m + κ|y)e((m + κ)x)` of the setting of Lemma P71 (first conjunct),
and `F_g = n65fF` (the series of the coefficients of positive frequency above the axis, minus that
of the negative frequencies below) has at every rational `x₀` one complete asymptotic expansion in
powers of `z − x₀` inside every double cone `|Re z − x₀| ≤ K|Im z|`, `Im z ≠ 0`, i.e. from above
and from below, and they coincide (second conjunct); in particular the limits from above and
below exist and are equal (third conjunct).

Scope: `u`, `𝔳`, `𝔴` are the `K₀`-series of Zwegers' `Φ` (`uK`, `vK`, `wK`), with
Theorem 219 for them (`theorem219_a`, `theorem219_b_full`, `theorem219_c_full`); the setting of
Lemma P71 is proved (Fourier regrouping, `|Q| ≥ 1/(16pp′)`, growth, ℝ-differentiability), and the
decay of `F` for `|Im z| ≥ 1` is proved, so Theorems 104 (a) and 106 (a) for vectors as in
Lemma P71 apply without hypotheses. Not formalised: the restatement in the notation of v204
(`𝒩^±`, `F₂`, `F₄` and the rule), which is a remark after the proof.
[formalises: v209 Theorem 220] -/
theorem n75_q_theorem220 :
    n73f_Setting (n75_q_kap k) (n75_q_AA k) (n75_q_W k) (n75_q_G k) ∧
    (∀ x₀ : ℚ, NTE (n65fF (n75_q_kap k) (n75_q_AA k) (1 / 2)) x₀) ∧
    (∀ x₀ : ℚ, ∃ ℓ : n75_q_I k → ℂ, ∀ p (K : ℝ),
      Tendsto (n65fF (n75_q_kap k) (n75_q_AA k) (1 / 2) p) (𝓝[ntCone K x₀] ((x₀ : ℝ) : ℂ))
        (𝓝 (ℓ p))) := by
  obtain ⟨Φ, hd, he, -⟩ := n73f_P71 (n75_q_setting (k := k))
  exact ⟨n75_q_setting, (n73f_theorem106_a n75_q_setting hd he n75_q_hdec).1,
    (n73f_theorem104_a n75_q_setting hd he n75_q_hdec).1⟩

end MockTheta.N75
