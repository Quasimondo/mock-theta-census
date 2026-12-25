module

public import MockTheta.Z8P300c
import Mathlib.Tactic

/-!
# v231 Lemma P300 (b) at `z = 1`: the statement

For odd `m`, `ζ` a primitive `m`-th root of unity, `0 < t`, `0 ≤ r < m`, `T = m²t`, `X = Tx`
with `Re X ≥ 0`, `|Im X| ≤ 1`: `f_r(x) = e^{U(X)/T}·𝔞_r(X)·e^{E}` with `|E| ≤ Ct`, and
`|𝔞_r(X)| ≤ C`; `C` depends on `m` and `ζ` only.
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section

namespace MockTheta.Z8

open MockTheta.V231 MockTheta.V189 QSeries.Analytic

/-- `ℓ_k(X) = log(1 + ζ^k e^{−X/m})`. -/
def z8_l (m : ℕ) (ζ : ℂ) (k : ℕ) (X : ℂ) : ℂ := Complex.log (1 + ζ ^ k * cexp (-X / m))

/-- `B_r(X) = −(r + ½)X/m + Σ_ρ (θ_ρ/m − ½)ℓ_ρ(X) − Σ_ρ (ρ/m − ½)ℓ_ρ(0)`. -/
def z8_B (m : ℕ) (ζ : ℂ) (r : ℕ) (X : ℂ) : ℂ :=
  ((-((r : ℝ) + 1 / 2) / m : ℝ) : ℂ) * X +
    ∑ ρ ∈ range m, ((z8_th m r (ρ + 1) / m - 1 / 2 : ℝ) : ℂ) * z8_l m ζ (ρ + 1) X -
    ∑ ρ ∈ range m, ((((ρ + 1 : ℕ) : ℝ) / m - 1 / 2 : ℝ) : ℂ) * z8_l m ζ (ρ + 1) 0

/-- `𝔞_r(X) = ζ^{r(r+1)/2} e^{B_r(X)}`. -/
def z8_a (m : ℕ) (ζ : ℂ) (r : ℕ) (X : ℂ) : ℂ := ζ ^ (r * (r + 1) / 2) * cexp (z8_B m ζ r X)

lemma z8_Li2_neg_one : V210.Li2 (-1) = -((π : ℂ) ^ 2 / 12) := by
  have h := Li2R_dup (x := 1) (by norm_num)
  rw [one_pow, Li2R_one] at h
  have : Li2R (-1) = -(π ^ 2 / 12) := by linarith
  rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by push_cast; rfl, z8_Li2_ofReal, this]
  push_cast; ring

lemma z8_th_le {m r ρ : ℕ} (hρ : ρ ≤ m) : z8_th m r ρ ≤ 2 * m := by
  unfold z8_th z8_eps
  have : (ρ : ℝ) ≤ m := by exact_mod_cast hρ
  split_ifs <;> linarith

lemma z8_th_nonneg (m r ρ : ℕ) : 0 ≤ z8_th m r ρ := by
  unfold z8_th z8_eps; split_ifs <;> positivity

/-- **Lemma P300 (b)** of v231 at `z = 1` (the representation). -/
theorem z8_P300b {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    ∃ C, ∀ t : ℝ, 0 < t → ∀ r, r < m → ∀ x : ℂ, 0 ≤ ((m : ℂ) ^ 2 * t * x).re →
      |((m : ℂ) ^ 2 * t * x).im| ≤ 1 → ∃ E : ℂ, ‖E‖ ≤ C * t ∧
        z8_f m ζ t r x = cexp (z8_U ((m : ℂ) ^ 2 * t * x) / ((m : ℂ) ^ 2 * t)) *
          z8_a m ζ r ((m : ℂ) ^ 2 * t * x) * cexp E := by
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  obtain ⟨C₅, hC₅⟩ := z8_sum_L hodd hζ
  obtain ⟨δ, hδ0, hδ⟩ := z8_delta hodd
  refine ⟨2 * C₅ + m ^ 2, fun t ht r hr x hXre hXim ↦ ?_⟩
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  set X := (m : ℂ) ^ 2 * t * x with hX
  have hXm : cexp (-X / m) = cexp (-((m : ℂ) * t * x)) := by
    congr 1; rw [hX]; field_simp
  have hpow : ∀ ρ : ℕ, (ζ ^ (ρ + 1)) ^ m = 1 := fun ρ ↦ by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  -- the points `u_ρ(x)`, `u⁰_ρ`
  set th : ℕ → ℝ := fun ρ ↦ z8_th m r (ρ + 1) with hth
  set th0 : ℕ → ℝ := fun ρ ↦ ((ρ + 1 : ℕ) : ℝ) with hth0
  have hu : ∀ ρ, z8_u m ζ t r (ρ + 1) x =
      -ζ ^ (ρ + 1) * cexp (-X / m) * cexp (-((th ρ : ℂ) * t)) := fun ρ ↦ by
    rw [z8_u, hXm]; ring
  have hu0 : ∀ ρ, z8_u0 ζ t (ρ + 1) =
      -ζ ^ (ρ + 1) * cexp (-0 / m) * cexp (-((th0 ρ : ℂ) * t)) := fun ρ ↦ by
    simp [z8_u0, hth0]
  have hthp : ∀ ρ ∈ range m, 0 ≤ th ρ ∧ th ρ ≤ 2 * m := fun ρ hρ ↦
    ⟨z8_th_nonneg _ _ _, z8_th_le (by have := mem_range.1 hρ; omega)⟩
  have hth0p : ∀ ρ ∈ range m, 0 ≤ th0 ρ ∧ th0 ρ ≤ 2 * m := fun ρ hρ ↦ by
    have := mem_range.1 hρ
    refine ⟨by positivity, ?_⟩
    have : ((ρ + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast this
    simp only [hth0]; linarith
  have hXi' : |X.im| ≤ 1 := hXim
  have hqx : ∀ ρ, qPochhammerInf (z8_u m ζ t r (ρ + 1) x) (z8_Q m t) =
      cexp (-z8_L m t (-ζ ^ (ρ + 1) * cexp (-X / m) * cexp (-((th ρ : ℂ) * t)))) := fun ρ ↦ by
    have hs : (0 : ℝ) ≤ th ρ * t := mul_nonneg (z8_th_nonneg _ _ _) ht.le
    obtain ⟨h1, h2⟩ := z8_v_props hm hδ (hpow ρ) hXre hXi' _ hs
    push_cast at h1 h2
    rw [hu]
    exact z8_qpi_eq hm ht h1 (z8_mem_Uslit_of hδ0 h1 h2).2
  have hq0 : ∀ ρ, qPochhammerInf (z8_u0 ζ t (ρ + 1)) (z8_Q m t) =
      cexp (-z8_L m t (-ζ ^ (ρ + 1) * cexp (-0 / m) * cexp (-((th0 ρ : ℂ) * t)))) := fun ρ ↦ by
    have hs : (0 : ℝ) ≤ th0 ρ * t := by positivity
    obtain ⟨h1, h2⟩ := z8_v_props hm hδ (hpow ρ) (W := 0) (by simp) (by simp) _ hs
    push_cast at h1 h2
    rw [hu0]
    exact z8_qpi_eq hm ht h1 (z8_mem_Uslit_of hδ0 h1 h2).2
  set Sx := ∑ ρ ∈ range m, z8_L m t (-ζ ^ (ρ + 1) * cexp (-X / m) * cexp (-((th ρ : ℂ) * t)))
  set S0 := ∑ ρ ∈ range m,
    z8_L m t (-ζ ^ (ρ + 1) * cexp (-0 / m) * cexp (-((th0 ρ : ℂ) * t)))
  have hprod : ∏ ρ ∈ range m, qPochhammerInf (z8_u0 ζ t (ρ + 1)) (z8_Q m t) /
      qPochhammerInf (z8_u m ζ t r (ρ + 1) x) (z8_Q m t) = cexp (Sx - S0) := by
    rw [← sum_sub_distrib, Complex.exp_sum]
    refine prod_congr rfl fun ρ _ ↦ ?_
    rw [hqx, hq0, ← Complex.exp_sub]; ring_nf
  set q := -((t : ℂ) * ((m * x + r) * (m * x + r + 1))) / 2
  set E := q + (Sx - S0) - z8_U X / ((m : ℂ) ^ 2 * t) - z8_B m ζ r X with hE
  refine ⟨E, ?_, ?_⟩
  swap
  · rw [z8_f, hprod, z8_a]
    have : q + (Sx - S0) = z8_U X / ((m : ℂ) ^ 2 * t) + z8_B m ζ r X + E := by rw [hE]; ring
    rw [mul_assoc, ← Complex.exp_add, this, Complex.exp_add, Complex.exp_add]
    ring
  -- the bound
  set Sgx := ∑ ρ ∈ range m, ((th ρ / m - 1 / 2 : ℝ) : ℂ) *
    Complex.log (1 + ζ ^ (ρ + 1) * cexp (-X / m))
  set Sg0 := ∑ ρ ∈ range m, ((th0 ρ / m - 1 / 2 : ℝ) : ℂ) *
    Complex.log (1 + ζ ^ (ρ + 1) * cexp (-0 / m))
  have hB : z8_B m ζ r X = ((-((r : ℝ) + 1 / 2) / m : ℝ) : ℂ) * X + Sgx - Sg0 := rfl
  have hDx : ‖Sx - V210.Li2 (-cexp (-X)) / ((m : ℂ) ^ 2 * t) - Sgx‖ ≤ C₅ * t :=
    hC₅ t ht X hXre hXi' th hthp
  have hD0 : ‖S0 - V210.Li2 (-cexp (-0)) / ((m : ℂ) ^ 2 * t) - Sg0‖ ≤ C₅ * t :=
    hC₅ t ht 0 (by simp) (by simp) th0 hth0p
  have hSt : X ∈ z8_St := lt_of_le_of_lt hXi' z8_one_lt_pi_div_two
  have hLi : Li2c (-cexp (-X)) = V210.Li2 (-cexp (-X)) := by
    refine Li2c_eq_Li2 ?_ ?_
    · rw [norm_neg, Complex.norm_exp, Real.exp_le_one_iff]; simp; linarith
    · intro h
      have := congrArg Complex.re h
      simp only [neg_re, one_re] at this
      linarith [z8_exp_re_pos hSt]
  have hrr : E = (Sx - V210.Li2 (-cexp (-X)) / ((m : ℂ) ^ 2 * t) - Sgx) -
      (S0 - V210.Li2 (-cexp (-0)) / ((m : ℂ) ^ 2 * t) - Sg0) -
      (((t * (r * (r + 1)) / 2 : ℝ)) : ℂ) := by
    rw [hE, hB, z8_U, hLi, neg_zero, Complex.exp_zero, z8_Li2_neg_one, hX]
    push_cast
    field_simp
    ring
  rw [hrr]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hr' : (r : ℝ) * (r + 1) ≤ m ^ 2 := by
    have : (r : ℝ) + 1 ≤ m := by exact_mod_cast hr
    have : (0 : ℝ) ≤ r := by positivity
    nlinarith
  have : t * (r * (r + 1)) / 2 ≤ m ^ 2 * t := by nlinarith
  linarith

/-- `|𝔞_r(X)| ≤ C` for `Re X ≥ 0`, `|Im X| ≤ 1`. -/
theorem z8_a_bound {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    ∃ C, ∀ r, r < m → ∀ X : ℂ, 0 ≤ X.re → |X.im| ≤ 1 → ‖z8_a m ζ r X‖ ≤ C := by
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨δ, hδ0, hδ⟩ := z8_delta hodd
  set Λ := |Real.log δ| + Real.log 2
  refine ⟨Real.exp (3 * m * Λ), fun r hr X hX hXi ↦ ?_⟩
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hm.ne'
  have hpow : ∀ ρ : ℕ, (ζ ^ (ρ + 1)) ^ m = 1 := fun ρ ↦ by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hl : ∀ ρ : ℕ, ∀ W : ℂ, 0 ≤ W.re → |W.im| ≤ 1 → |(z8_l m ζ (ρ + 1) W).re| ≤ Λ := by
    intro ρ W hW hWi
    have h1 := hδ _ (hpow ρ) W hW hWi
    have h2 : ‖1 + ζ ^ (ρ + 1) * cexp (-W / m)‖ ≤ 2 := by
      have := (z8_v_props hm hδ (hpow ρ) hW hWi 0 le_rfl).1
      simp only [ofReal_zero, neg_zero, Complex.exp_zero, mul_one] at this
      calc _ ≤ ‖(1 : ℂ)‖ + ‖ζ ^ (ρ + 1) * cexp (-W / m)‖ := norm_add_le _ _
        _ ≤ 1 + 1 := by rw [norm_one]; gcongr; simpa [neg_mul] using this
        _ = 2 := by norm_num
    rw [z8_l, Complex.log_re]
    set y := ‖1 + ζ ^ (ρ + 1) * cexp (-W / m)‖
    have hy : 0 < y := lt_of_lt_of_le hδ0 h1
    rcases le_or_gt 1 y with hy1 | hy1
    · rw [abs_of_nonneg (Real.log_nonneg hy1)]
      have := Real.log_le_log hy h2
      have : 0 ≤ |Real.log δ| := abs_nonneg _
      linarith
    · rw [abs_of_neg (Real.log_neg hy hy1)]
      have := Real.log_le_log hδ0 h1
      have := neg_abs_le (Real.log δ)
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith
  rw [z8_a, norm_mul, norm_pow, hζ1, one_pow, one_mul, Complex.norm_exp, Real.exp_le_exp, z8_B]
  simp only [sub_re, add_re, re_sum, re_ofReal_mul]
  have t1 : -((r : ℝ) + 1 / 2) / m * X.re ≤ 0 := by
    rw [neg_div, neg_mul]; simp only [neg_nonpos]; positivity
  have t2 : ∑ ρ ∈ range m, (z8_th m r (ρ + 1) / m - 1 / 2) * (z8_l m ζ (ρ + 1) X).re ≤
      ∑ ρ ∈ range m, 2 * Λ := by
    refine sum_le_sum fun ρ hρ ↦ ?_
    have hc : |z8_th m r (ρ + 1) / m - 1 / 2| ≤ 2 := by
      have h1 := z8_th_nonneg m r (ρ + 1)
      have h2 := z8_th_le (m := m) (r := r) (by have := mem_range.1 hρ; omega : ρ + 1 ≤ m)
      have h3 : z8_th m r (ρ + 1) / m ≤ 2 := by rw [div_le_iff₀ hm']; linarith
      have h4 : 0 ≤ z8_th m r (ρ + 1) / m := by positivity
      rw [abs_le]; constructor <;> linarith
    calc _ ≤ |(z8_th m r (ρ + 1) / m - 1 / 2) * (z8_l m ζ (ρ + 1) X).re| := le_abs_self _
      _ = |z8_th m r (ρ + 1) / m - 1 / 2| * |(z8_l m ζ (ρ + 1) X).re| := abs_mul _ _
      _ ≤ 2 * Λ := by gcongr; exact hl ρ X hX hXi
  have t3 : -∑ ρ ∈ range m, ((((ρ + 1 : ℕ) : ℝ)) / m - 1 / 2) * (z8_l m ζ (ρ + 1) 0).re ≤
      ∑ ρ ∈ range m, Λ := by
    rw [← sum_neg_distrib]
    refine sum_le_sum fun ρ hρ ↦ ?_
    have hc : |(((ρ + 1 : ℕ) : ℝ)) / m - 1 / 2| ≤ 1 := by
      have h2 : ((ρ + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast (mem_range.1 hρ)
      have h3 : ((ρ + 1 : ℕ) : ℝ) / m ≤ 1 := by rw [div_le_iff₀ hm']; linarith
      have h4 : 0 ≤ ((ρ + 1 : ℕ) : ℝ) / m := by positivity
      rw [abs_le]; constructor <;> linarith
    calc _ ≤ |(((ρ + 1 : ℕ) : ℝ) / m - 1 / 2) * (z8_l m ζ (ρ + 1) 0).re| := neg_le_abs _
      _ = |((ρ + 1 : ℕ) : ℝ) / m - 1 / 2| * |(z8_l m ζ (ρ + 1) 0).re| := abs_mul _ _
      _ ≤ 1 * Λ := by gcongr; exact hl ρ 0 (by simp) (by simp)
      _ = Λ := one_mul _
  rw [sum_const, card_range, nsmul_eq_mul] at t2 t3
  linarith

end MockTheta.Z8
