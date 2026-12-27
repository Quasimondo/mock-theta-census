module

public import QSeries.Analytic.SectorOnePlus
import Mathlib.Tactic

/-!
# Exact cusp asymptotics `K·u^m·e^{x/t}·(1 + O(|t|))`

`CuspAsy f K m x`: `K > 0` and `f(t) = K·(t^{1/2})^m·e^{x/t}·g(t)` for `Re t > 0` with
`g = 1 + O(|t|)` in every sector (`OnePlusO`); closed under products, inverses, quotients,
powers and sums with the same `(m, x)`.
-/

open Complex

@[expose] public section

noncomputable section

namespace QSeries.Analytic

/-- `u(t) = t^{1/2}` (principal). -/
def cuspU (t : ℂ) : ℂ := t ^ (1 / 2 : ℂ)

lemma cuspU_sq (t : ℂ) : cuspU t ^ 2 = t := by
  rw [cuspU, one_div]; exact cpow_ofNat_inv_pow _ 2

lemma cuspU_ne {t : ℂ} (ht : t ≠ 0) : cuspU t ≠ 0 := fun h ↦ ht (by rw [← cuspU_sq t, h]; ring)

/-- `f(t) = K·u^m·e^{x/t}·(1 + O(|t|))`, `K > 0`. -/
def CuspAsy (f : ℂ → ℂ) (K : ℝ) (m : ℤ) (x : ℝ) : Prop :=
  0 < K ∧ ∃ g : ℂ → ℂ, OnePlusO g ∧
    ∀ t : ℂ, 0 < t.re → f t = K * cuspU t ^ m * cexp (x / t) * g t

namespace CuspAsy

variable {f f' : ℂ → ℂ} {K L : ℝ} {m n : ℤ} {x y : ℝ}

lemma ne_zero_of_re {t : ℂ} (ht : 0 < t.re) : t ≠ 0 := by
  rintro rfl; simp at ht

theorem congr (hf : CuspAsy f K m x) (h : ∀ t : ℂ, 0 < t.re → f t = f' t) :
    CuspAsy f' K m x := by
  obtain ⟨hK, g, hg, he⟩ := hf
  exact ⟨hK, g, hg, fun t ht ↦ by rw [← h t ht, he t ht]⟩

theorem of_eq (hf : CuspAsy f K m x) {K' : ℝ} {m' : ℤ} {x' : ℝ} (hK : K = K') (hm : m = m')
    (hx : x = x') : CuspAsy f K' m' x' := by subst hK hm hx; exact hf

theorem mul (hf : CuspAsy f K m x) (hf' : CuspAsy f' L n y) :
    CuspAsy (fun t ↦ f t * f' t) (K * L) (m + n) (x + y) := by
  obtain ⟨hK, g, hg, he⟩ := hf
  obtain ⟨hL, g', hg', he'⟩ := hf'
  refine ⟨mul_pos hK hL, fun t ↦ g t * g' t, hg.mul hg', fun t ht ↦ ?_⟩
  beta_reduce
  rw [he t ht, he' t ht, zpow_add₀ (cuspU_ne (ne_zero_of_re ht))]
  push_cast
  rw [add_div, Complex.exp_add]; ring

theorem inv (hf : CuspAsy f K m x) : CuspAsy (fun t ↦ (f t)⁻¹) K⁻¹ (-m) (-x) := by
  obtain ⟨hK, g, hg, he⟩ := hf
  refine ⟨inv_pos.2 hK, fun t ↦ (g t)⁻¹, hg.inv, fun t ht ↦ ?_⟩
  beta_reduce
  rw [he t ht, zpow_neg]
  push_cast
  rw [neg_div, Complex.exp_neg]; simp only [mul_inv]

theorem div (hf : CuspAsy f K m x) (hf' : CuspAsy f' L n y) :
    CuspAsy (fun t ↦ f t / f' t) (K / L) (m - n) (x - y) :=
  ((hf.mul hf'.inv).congr fun _ _ ↦ (div_eq_mul_inv _ _).symm).of_eq (div_eq_mul_inv _ _).symm
    (sub_eq_add_neg _ _).symm (sub_eq_add_neg _ _).symm

theorem pow (hf : CuspAsy f K m x) (k : ℕ) : CuspAsy (fun t ↦ f t ^ k) (K ^ k) (k * m) (k * x) := by
  induction k with
  | zero =>
    refine ⟨one_pos, fun _ ↦ 1, OnePlusO.one, fun _ _ ↦ ?_⟩
    simp
  | succ k ih =>
    refine ((ih.mul hf).congr fun t _ ↦ (pow_succ _ _).symm).of_eq (pow_succ _ _).symm
      (by push_cast; ring) (by push_cast; ring)

theorem of_onePlusO {g : ℂ → ℂ} (hg : OnePlusO g) : CuspAsy g 1 0 0 :=
  ⟨one_pos, g, hg, fun t _ ↦ by simp⟩

theorem const_mul (hf : CuspAsy f K m x) {c : ℝ} (hc : 0 < c) :
    CuspAsy (fun t ↦ c * f t) (c * K) m x := by
  obtain ⟨hK, g, hg, he⟩ := hf
  exact ⟨mul_pos hc hK, g, hg, fun t ht ↦ by beta_reduce; rw [he t ht]; push_cast; ring⟩

theorem id : CuspAsy (fun t ↦ t) 1 2 0 :=
  ⟨one_pos, fun _ ↦ 1, OnePlusO.one, fun t _ ↦ by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, cuspU_sq]; simp⟩

/-- Sums with the same `(m, x)`: the constants add. -/
theorem add (hf : CuspAsy f K m x) (hf' : CuspAsy f' L m x) :
    CuspAsy (fun t ↦ f t + f' t) (K + L) m x := by
  obtain ⟨hK, g, hg, he⟩ := hf
  obtain ⟨hL, g', hg', he'⟩ := hf'
  have hKL : 0 < K + L := add_pos hK hL
  refine ⟨hKL, fun t ↦ (K * g t + L * g' t) / (K + L), fun κ hκ ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨C, δ, hδ, hb⟩ := hg κ hκ
    obtain ⟨C', δ', hδ', hb'⟩ := hg' κ hκ
    refine ⟨(K * |C| + L * |C'|) / (K + L), min δ δ', lt_min hδ hδ', fun t ht0 hs hδt ↦ ?_⟩
    have e : (K * g t + L * g' t) / ((K + L : ℝ) : ℂ) - 1 =
        ((K : ℂ) * (g t - 1) + (L : ℂ) * (g' t - 1)) / ((K + L : ℝ) : ℂ) := by
      have : ((K + L : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hKL.ne'
      field_simp; push_cast; ring
    push_cast at e ⊢
    rw [show (K : ℂ) + L = ((K + L : ℝ) : ℂ) by push_cast; ring] at e ⊢
    rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg hKL.le, div_le_iff₀ hKL]
    have h1 := hb t ht0 hs (hδt.trans_le (min_le_left _ _))
    have h2 := hb' t ht0 hs (hδt.trans_le (min_le_right _ _))
    have h1' : ‖g t - 1‖ ≤ |C| * ‖t‖ := h1.trans (by gcongr; exact le_abs_self _)
    have h2' : ‖g' t - 1‖ ≤ |C'| * ‖t‖ := h2.trans (by gcongr; exact le_abs_self _)
    calc _ ≤ ‖(K : ℂ) * (g t - 1)‖ + ‖(L : ℂ) * (g' t - 1)‖ := norm_add_le _ _
      _ = K * ‖g t - 1‖ + L * ‖g' t - 1‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hK.le, Real.norm_of_nonneg hL.le]
      _ ≤ K * (|C| * ‖t‖) + L * (|C'| * ‖t‖) := by gcongr
      _ = _ := by field_simp
  · beta_reduce
    rw [he t ht, he' t ht]
    have : (K : ℂ) + L ≠ 0 := by exact_mod_cast hKL.ne'
    push_cast; field_simp

end CuspAsy

end QSeries.Analytic
