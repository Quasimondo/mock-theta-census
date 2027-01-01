module

public import MockTheta.N77AA2Neg
public import MockTheta.N77AA1P399a
public import QSeries.Analytic.RootPochTwoSided
import Mathlib.Tactic

/-!
# v284 Lemma P399 (b) on the window `−2T ≤ Re X ≤ 0`

Two steps of the recursion `f_r(x + 1) = f_r(x)·e^{−tm(2(mx + r) + m + 1)/2}Π_ρ(1 − u_ρ(x))`
(`n77_aa1_f_succ`) carry `x` to `x + 2` (`Re X + 2T ≥ 0`), where v231 Lemma P300 (b) holds
(`n76_P300b_y`). The two factors are `e^{−2X + O(t)}(1 + e^{−X})²e^{O(t)}`
(`Π_ρ(1 + ζ^ρY) = 1 + Y^m`), and `(U(X + 2T) − U(X))/T = 2U′(X) + O(T)` with
`U′(X) = −X + log(1 + e^{−X})` (`n77_aa2_U_taylor`), so the leading terms cancel.
-/

@[expose] public section

open Complex Finset Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V231 MockTheta.V189 MockTheta.Z8 MockTheta.Z10 MockTheta.N76 MockTheta.N49
  QSeries.Analytic

/-- Taylor's bound `|U(X + h) − U(X) − hU′(X)| ≤ Mh²` along a horizontal segment where
`|U″| ≤ M`. -/
lemma n77_aa2_U_taylor {X : ℂ} (hX : |X.im| < π) {h M : ℝ} (hh : 0 ≤ h)
    (hM : ∀ s ∈ Icc 0 h, ‖z8_U2 (X + s)‖ ≤ M) :
    ‖z8_U (X + h) - z8_U X - h * z8_U1 X‖ ≤ M * h ^ 2 := by
  have hS : ∀ s : ℝ, X + s ∈ z10_St := fun s ↦ by
    change |(X + (s : ℂ)).im| < π; simpa using hX
  have d0 : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ z8_U (X + s)) (z8_U1 (X + s)) s := fun s ↦ by
    have := ((z10_hasDerivAt_U (hS s)).comp (s : ℂ) ((hasDerivAt_id (s : ℂ)).const_add X))
    simpa using this.comp_ofReal
  have d1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ z8_U1 (X + s)) (z8_U2 (X + s)) s := fun s ↦ by
    have := ((z10_hasDerivAt_U1 (hS s)).comp (s : ℂ) ((hasDerivAt_id (s : ℂ)).const_add X))
    simpa using this.comp_ofReal
  have b1 : ∀ s ∈ Icc 0 h, ‖z8_U1 (X + s) - z8_U1 (X + (0 : ℝ))‖ ≤ M * (s - 0) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s : ℝ ↦ z8_U1 (X + s))
      (fun s _ ↦ (d1 s).hasDerivWithinAt) (fun s hs ↦ hM s (Set.Ico_subset_Icc_self hs))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hh⟩)
  have b2 := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun s : ℝ ↦ z8_U (X + s) - s * z8_U1 X) (C := M * h) (a := 0) (b := h)
    (f' := fun s ↦ z8_U1 (X + s) - z8_U1 X)
    (fun s _ ↦ by
      have := (d0 s).fun_sub ((hasDerivAt_id (s : ℂ)).comp_ofReal.mul_const (z8_U1 X))
      simpa using this.hasDerivWithinAt)
    (fun s hs ↦ by
      have := b1 s (Set.Ico_subset_Icc_self hs)
      simp only [ofReal_zero, add_zero, sub_zero] at this
      exact this.trans (mul_le_mul_of_nonneg_left hs.2.le hM0)) h ⟨hh, le_rfl⟩
  simp only [ofReal_zero, add_zero, zero_mul, sub_zero] at b2
  calc _ = ‖z8_U (X + h) - h * z8_U1 X - z8_U X‖ := by ring_nf
    _ ≤ M * h * h := b2
    _ = M * h ^ 2 := by ring

/-- `Π_{ρ<m}(1 + ζ^{ρ+1}Y) = 1 + Y^m` (`m` odd, `ζ` primitive). -/
lemma n77_aa2_prod_one_add {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (Y : ℂ) :
    ∏ ρ ∈ range m, (1 + ζ ^ (ρ + 1) * Y) = 1 + Y ^ m := by
  have h := prod_one_sub_mul_root hζ hodd.pos (-Y)
  rw [neg_pow, hodd.neg_one_pow] at h
  rw [show (1 : ℂ) + Y ^ m = 1 - -1 * Y ^ m by ring, ← h]
  refine prod_congr rfl fun ρ _ ↦ ?_
  ring

/-- `n76_f` at `z = 1`, `α = 0` is `z8_f`. -/
lemma n77_aa2_f_one (m : ℕ) (ζ : ℂ) (t : ℝ) (r : ℕ) (x : ℂ) :
    n76_f m ζ t 1 0 r x = z8_f m ζ t r x := by
  simp [n76_f]

set_option maxHeartbeats 800000 in
/-- **Lemma P300 (b) on the window** `−2T ≤ Re X ≤ 0` (`T = m²t ≤ 1`):
`f_r(x) = e^{U(X)/T}·𝔞_r(X)·e^{E}`, `|E| ≤ Ct`, `|Im X| ≤ y₁ < π`. -/
theorem n77_aa2_P300b_win {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {y₁ : ℝ}
    (hy₀ : 0 ≤ y₁) (hy₁ : y₁ < π) :
    ∃ C, ∀ t : ℝ, 0 < t → (m : ℝ) ^ 2 * t ≤ 1 → ∀ r, r < m → ∀ x : ℂ,
      -(2 * (m : ℝ) ^ 2 * t) ≤ ((m : ℂ) ^ 2 * t * x).re → ((m : ℂ) ^ 2 * t * x).re ≤ 0 →
      |((m : ℂ) ^ 2 * t * x).im| ≤ y₁ → ∃ E : ℂ, ‖E‖ ≤ C * t ∧
        z8_f m ζ t r x = cexp (z8_U ((m : ℂ) ^ 2 * t * x) / ((m : ℂ) ^ 2 * t)) *
          z8_a m ζ r ((m : ℂ) ^ 2 * t * x) * cexp E := by
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hπ := Real.pi_pos
  obtain ⟨C₁, hC₁⟩ := n76_P300b_y hodd hζ hy₀ hy₁
  obtain ⟨δ, hδ0, hδ⟩ := n77_aa2_delta_all hodd hy₀ hy₁
  obtain ⟨δU, hδU0, hδU⟩ := n77_aa2_delta_all odd_one hy₀ hy₁
  set M := Real.exp 2 with hMd
  have hM0 : 0 < M := Real.exp_pos 2
  set MU := 1 + M / δU with hMU
  refine ⟨4 * m ^ 2 * MU + m ^ 2 * (2 + 4 * M / δ) + |C₁| + 4 * m ^ 2 + 5 * m ^ 2 * M / δ,
    fun t ht hT r hr x hre1 hre2 him ↦ ?_⟩
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  set T := (m : ℝ) ^ 2 * t with hTd
  have hT0 : 0 < T := by positivity
  have hTc : (m : ℂ) ^ 2 * t = (T : ℂ) := by rw [hTd]; push_cast; ring
  set X := (m : ℂ) ^ 2 * t * x with hX
  have hX₂ : (m : ℂ) ^ 2 * t * (x + 2) = X + ((2 * T : ℝ) : ℂ) := by
    rw [hX, hTd]; push_cast; ring
  have hXπ : |X.im| < π := lt_of_le_of_lt him hy₁
  -- the point `x + 2`
  obtain ⟨E₀, hE₀, hf2⟩ := hC₁ t ht r hr (x + 2) (by rw [hX₂]; simp; linarith)
    (by rw [hX₂]; simpa using him)
  rw [hX₂] at hf2
  set X₂ := X + ((2 * T : ℝ) : ℂ) with hX₂d
  have hpow : ∀ ρ : ℕ, (ζ ^ (ρ + 1)) ^ m = 1 := fun ρ ↦ by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  set th : ℕ → ℝ := fun ρ ↦ z8_th m r (ρ + 1) with hth
  have hthp : ∀ ρ ∈ range m, 0 ≤ th ρ ∧ th ρ ≤ 2 * m := fun ρ hρ ↦
    ⟨z8_th_nonneg _ _ _, z8_th_le (by have := mem_range.1 hρ; omega)⟩
  set w : ℕ → ℂ := fun ρ ↦ -ζ ^ (ρ + 1) * cexp (-X / m) with hwd
  have hXm : cexp (-X / m) = cexp (-((m : ℂ) * t * x)) := by
    congr 1; rw [hX]; field_simp
  have hux : ∀ ρ, 1 - z8_u m ζ t r (ρ + 1) x = 1 - w ρ * cexp (-((th ρ * t : ℝ) : ℂ)) :=
    fun ρ ↦ by simp only [z8_u, hwd, hth, hXm, ofReal_mul]; ring
  have hux1 : ∀ ρ, 1 - z8_u m ζ t r (ρ + 1) (x + 1) =
      1 - w ρ * cexp (-(((th ρ + m) * t : ℝ) : ℂ)) := fun ρ ↦ by
    simp only [z8_u, hwd, hth, hXm]
    rw [mul_assoc, ← Complex.exp_add, mul_assoc (-ζ ^ (ρ + 1)), ← Complex.exp_add]
    push_cast; ring_nf
  -- the conditions along the rays
  have hcond : ∀ ρ, ∀ s : ℝ, 0 ≤ s → 1 - w ρ * cexp (-(s : ℂ)) ∈ slitPlane ∧
      ‖w ρ * cexp (-(s : ℂ))‖ ≤ M ∧ δ ≤ ‖1 - w ρ * cexp (-(s : ℂ))‖ := by
    intro ρ s hs
    set W := X + ((m * s : ℝ) : ℂ) with hWd
    have e : 1 - w ρ * cexp (-(s : ℂ)) = 1 + ζ ^ (ρ + 1) * cexp (-W / m) := by
      simp only [hwd, hWd]
      rw [neg_mul, neg_mul, sub_neg_eq_add, mul_assoc, ← Complex.exp_add]
      congr 3; push_cast; field_simp; ring
    have hWim : W.im = X.im := by simp [hWd]
    have hWre : W.re = X.re + m * s := by simp [hWd]
    refine ⟨e ▸ n77_aa2_slit hodd (hpow ρ) (by rwa [hWim]), ?_,
      e ▸ hδ _ (hpow ρ) W (by rwa [hWim])⟩
    have e2 : w ρ * cexp (-(s : ℂ)) = -(ζ ^ (ρ + 1) * cexp (-W / m)) := by
      have := e; linear_combination -this
    rw [e2, norm_neg, norm_mul, norm_pow, hζ.norm'_eq_one hm.ne', one_pow, one_mul,
      Complex.norm_exp, hMd, Real.exp_le_exp]
    have : (-W / (m : ℂ)).re = -(W.re / m) := by
      rw [show (m : ℂ) = ((m : ℝ) : ℂ) by norm_cast, div_ofReal_re]; simp [neg_div]
    rw [this, hWre, neg_le, le_div_iff₀ hm']
    nlinarith
  have hne : ∀ ρ, ∀ s : ℝ, 0 ≤ s → 1 - w ρ * cexp (-(s : ℂ)) ≠ 0 := fun ρ s hs h ↦ by
    have := (hcond ρ s hs).2.2; rw [h, norm_zero] at this; linarith
  -- the recursion, twice
  have hs1 := n77_aa1_f_succ hm ht 1 0 r x (fun ρ _ ↦ by
    rw [hux]; exact hne ρ _ (by have := (hthp ρ ‹_›).1; positivity))
  have hs2 := n77_aa1_f_succ hm ht 1 0 r (x + 1) (fun ρ _ ↦ by
    rw [hux1]; exact hne ρ _ (by have := (hthp ρ ‹_›).1; positivity))
  rw [n77_aa2_f_one, n77_aa2_f_one] at hs1 hs2
  rw [show x + 1 + 1 = x + 2 by ring, hs1] at hs2
  rw [hf2] at hs2
  simp only [hux, hux1, ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hs2
  -- logarithms
  set l : ℕ → ℝ → ℂ := fun ρ s ↦ Complex.log (1 - w ρ * cexp (-(s : ℂ))) with hld
  have hlip : ∀ ρ, ∀ s : ℝ, 0 ≤ s → ‖l ρ s - l ρ 0‖ ≤ M / δ * s := fun ρ s hs ↦ by
    have := n77_aa2_log_lip (w := w ρ) hδ0 hs fun s' hs' ↦ hcond ρ s' hs'.1
    simpa [hld] using this
  have hexpl : ∀ ρ, ∀ s : ℝ, 0 ≤ s → cexp (l ρ s) = 1 - w ρ * cexp (-(s : ℂ)) :=
    fun ρ s hs ↦ Complex.exp_log (hne ρ s hs)
  set Λ := ∑ ρ ∈ range m, l ρ 0
  set Λ1 := ∑ ρ ∈ range m, l ρ (th ρ * t)
  set Λ2 := ∑ ρ ∈ range m, l ρ ((th ρ + m) * t)
  have hP1 : ∏ ρ ∈ range m, (1 - w ρ * cexp (-((th ρ * t : ℝ) : ℂ))) = cexp Λ1 := by
    rw [Complex.exp_sum]; refine prod_congr rfl fun ρ hρ ↦ (hexpl ρ _ ?_).symm
    have := (hthp ρ hρ).1; positivity
  have hP2 : ∏ ρ ∈ range m, (1 - w ρ * cexp (-(((th ρ + m) * t : ℝ) : ℂ))) = cexp Λ2 := by
    rw [Complex.exp_sum]; refine prod_congr rfl fun ρ hρ ↦ (hexpl ρ _ ?_).symm
    have := (hthp ρ hρ).1; positivity
  have hΛ : cexp Λ = 1 + cexp (-X) := by
    rw [Complex.exp_sum]
    have : ∀ ρ ∈ range m, cexp (l ρ 0) = 1 + ζ ^ (ρ + 1) * cexp (-X / m) := fun ρ _ ↦ by
      rw [hexpl ρ 0 le_rfl, hwd]; simp
    rw [prod_congr rfl this, n77_aa2_prod_one_add hodd hζ, ← Complex.exp_nat_mul]
    congr 2; field_simp
  have hX1 : 1 + cexp (-X) ≠ 0 := z10_one_add_ne hXπ
  have hU1 : cexp (z8_U1 X) = cexp (-X) * (1 + cexp (-X)) := by
    rw [z8_U1, Complex.exp_add, Complex.exp_log hX1]
  rw [hP1, hP2] at hs2
  -- the amplitude
  have hBX : ∀ ρ, z8_l m ζ (ρ + 1) X = l ρ 0 := fun ρ ↦ by
    simp [z8_l, hld, hwd]
  have hBX₂ : ∀ ρ, z8_l m ζ (ρ + 1) X₂ = l ρ (2 * T / m) := fun ρ ↦ by
    simp only [z8_l, hld, hwd, hX₂d]
    congr 1
    rw [show ∀ a b c : ℂ, 1 - -a * b * c = 1 + a * (b * c) from fun a b c ↦ by ring,
      ← Complex.exp_add]
    congr 3; push_cast; field_simp; ring
  have hΔB : z8_B m ζ r X₂ - z8_B m ζ r X = ((-((r : ℝ) + 1 / 2) / m : ℝ) : ℂ) * (2 * T : ℝ) +
      ∑ ρ ∈ range m, ((z8_th m r (ρ + 1) / m - 1 / 2 : ℝ) : ℂ) * (l ρ (2 * T / m) - l ρ 0) := by
    simp only [z8_B, hBX, hBX₂, mul_sub, sum_sub_distrib]; rw [hX₂d]; push_cast; ring
  -- the error term
  set E := (z8_U X₂ - z8_U X) / ((m : ℂ) ^ 2 * t) - 2 * z8_U1 X +
    (z8_B m ζ r X₂ - z8_B m ζ r X) + E₀ + (t : ℂ) * m * (2 * r + 2 * m + 1) -
    ((Λ1 - Λ) + (Λ2 - Λ)) with hEd
  refine ⟨E, ?_, ?_⟩
  swap
  · -- the identity
    have hg : cexp (-((t : ℂ) * (m * (2 * (m * x + r) + m + 1))) / 2) * cexp Λ1 *
        (cexp (-((t : ℂ) * (m * (2 * (m * (x + 1) + r) + m + 1))) / 2) * cexp Λ2) ≠ 0 := by
      simp only [ne_eq, mul_eq_zero, Complex.exp_ne_zero, or_self, not_false_eq_true]
    refine mul_right_cancel₀ hg ?_
    rw [← mul_assoc, ← hs2, z8_a, z8_a]
    have key : cexp (2 * z8_U1 X + 2 * X - 2 * Λ) = 1 := by
      have e : cexp (2 * z8_U1 X + 2 * X - 2 * Λ) =
          (cexp (z8_U1 X) * cexp X / cexp Λ) ^ 2 := by
        rw [div_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
          ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_sub]
        congr 1
      have h1 : cexp (-X) * cexp X = 1 := by
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      rw [e, hΛ, hU1, show cexp (-X) * (1 + cexp (-X)) * cexp X =
        (1 + cexp (-X)) * (cexp (-X) * cexp X) by ring, h1, mul_one, div_self hX1, one_pow]
    have e2 : cexp (z8_U X₂ / ((m : ℂ) ^ 2 * t)) * (ζ ^ (r * (r + 1) / 2) *
        cexp (z8_B m ζ r X₂)) * cexp E₀ =
        cexp (z8_U X / ((m : ℂ) ^ 2 * t)) * (ζ ^ (r * (r + 1) / 2) * cexp (z8_B m ζ r X)) *
          cexp E * (cexp (-((t : ℂ) * (m * (2 * (m * x + r) + m + 1))) / 2) * cexp Λ1 *
            (cexp (-((t : ℂ) * (m * (2 * (m * (x + 1) + r) + m + 1))) / 2) * cexp Λ2)) *
          cexp (2 * z8_U1 X + 2 * X - 2 * Λ) := by
      have e3 : cexp (z8_U X₂ / ((m : ℂ) ^ 2 * t) + z8_B m ζ r X₂ + E₀) =
          cexp (z8_U X / ((m : ℂ) ^ 2 * t) + z8_B m ζ r X + E +
            (-((t : ℂ) * (m * (2 * (m * x + r) + m + 1))) / 2 + Λ1 +
              (-((t : ℂ) * (m * (2 * (m * (x + 1) + r) + m + 1))) / 2 + Λ2)) +
            (2 * z8_U1 X + 2 * X - 2 * Λ)) := by
        congr 1
        rw [hEd, hX]
        generalize z8_U X₂ = A
        generalize z8_U ((m : ℂ) ^ 2 * t * x) = A'
        field_simp
        ring
      calc _ = ζ ^ (r * (r + 1) / 2) *
            cexp (z8_U X₂ / ((m : ℂ) ^ 2 * t) + z8_B m ζ r X₂ + E₀) := by
            simp only [Complex.exp_add]; ring
        _ = _ := by rw [e3]; simp only [Complex.exp_add]; ring
    rw [e2, key, mul_one]
  -- the bound
  have hUt := n77_aa2_U_taylor hXπ (h := 2 * T) (M := MU) (by positivity) (fun s hs ↦ by
    have hZ : |(X + (s : ℂ)).im| < π := by simpa using hXπ
    have h1 : ‖cexp (-(X + (s : ℂ)))‖ ≤ M := by
      rw [Complex.norm_exp, hMd, Real.exp_le_exp]; simp; nlinarith [hs.1]
    have h2 : δU ≤ ‖1 + cexp (-(X + (s : ℂ)))‖ := by
      have := hδU 1 (one_pow 1) (X + s) (by simpa using him); simpa using this
    rw [z8_U2]
    calc ‖-1 - cexp (-(X + (s : ℂ))) / (1 + cexp (-(X + (s : ℂ))))‖ ≤
          ‖(-1 : ℂ)‖ + ‖cexp (-(X + (s : ℂ))) / (1 + cexp (-(X + (s : ℂ))))‖ := norm_sub_le _ _
      _ ≤ 1 + M / δU := by
          rw [norm_neg, norm_one, norm_div]
          gcongr)
  have n1 : ‖(z8_U X₂ - z8_U X) / ((m : ℂ) ^ 2 * t) - 2 * z8_U1 X‖ ≤ 4 * m ^ 2 * MU * t := by
    have e : (z8_U X₂ - z8_U X) / ((m : ℂ) ^ 2 * t) - 2 * z8_U1 X =
        (z8_U (X + ((2 * T : ℝ) : ℂ)) - z8_U X - ((2 * T : ℝ) : ℂ) * z8_U1 X) / (T : ℂ) := by
      rw [hTc, hX₂d]
      generalize z8_U (X + ((2 * T : ℝ) : ℂ)) = A
      have hTne : (T : ℂ) ≠ 0 := by exact_mod_cast hT0.ne'
      push_cast; field_simp
    rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg hT0.le, div_le_iff₀ hT0]
    refine hUt.trans_eq ?_
    rw [hTd]; ring
  have n2 : ‖z8_B m ζ r X₂ - z8_B m ζ r X‖ ≤ m ^ 2 * (2 + 4 * M / δ) * t := by
    rw [hΔB]
    refine (norm_add_le _ _).trans ?_
    have a1 : ‖((-((r : ℝ) + 1 / 2) / m : ℝ) : ℂ) * ((2 * T : ℝ) : ℂ)‖ ≤ 2 * T := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (show 0 < 2 * T by positivity),
        abs_of_nonpos (show -((r : ℝ) + 1 / 2) / m ≤ 0 from
          div_nonpos_of_nonpos_of_nonneg (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
            hm'.le), neg_div, neg_neg]
      have : ((r : ℝ) + 1 / 2) / m ≤ 1 := by
        rw [div_le_one hm']; have : (r : ℝ) + 1 ≤ m := by exact_mod_cast hr
        linarith
      nlinarith
    have a2 : ‖∑ ρ ∈ range m, ((z8_th m r (ρ + 1) / m - 1 / 2 : ℝ) : ℂ) *
        (l ρ (2 * T / m) - l ρ 0)‖ ≤ m * (2 * (M / δ * (2 * T / m))) := by
      refine (norm_sum_le _ _).trans ?_
      refine (sum_le_sum fun ρ hρ ↦ ?_).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul])
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hc : |z8_th m r (ρ + 1) / m - 1 / 2| ≤ 2 := by
        have h1 := (hthp ρ hρ).1
        have h2 := (hthp ρ hρ).2
        have h3 : z8_th m r (ρ + 1) / m ≤ 2 := by
          rw [div_le_iff₀ hm']; simp only [hth] at h2; linarith
        have h4 : 0 ≤ z8_th m r (ρ + 1) / m := by simp only [hth] at h1; positivity
        rw [abs_le]; constructor <;> linarith
      exact mul_le_mul hc (hlip ρ _ (by positivity)) (norm_nonneg _) (by norm_num)
    have : m * (2 * (M / δ * (2 * T / m))) = 4 * M / δ * T := by field_simp; ring
    rw [hTd] at a1 this
    nlinarith
  have n3 : ‖(t : ℂ) * m * (2 * r + 2 * m + 1)‖ ≤ 4 * m ^ 2 * t := by
    rw [show (t : ℂ) * m * (2 * r + 2 * m + 1) = ((t * m * (2 * r + 2 * m + 1) : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have : (2 * r + 2 * m + 1 : ℝ) ≤ 4 * m := by
      have : (r : ℝ) + 1 ≤ m := by exact_mod_cast hr
      linarith
    nlinarith
  have n4 : ‖(Λ1 - Λ) + (Λ2 - Λ)‖ ≤ 5 * m ^ 2 * M / δ * t := by
    have e : (Λ1 - Λ) + (Λ2 - Λ) = ∑ ρ ∈ range m, ((l ρ (th ρ * t) - l ρ 0) +
        (l ρ ((th ρ + m) * t) - l ρ 0)) := by
      simp only [Λ1, Λ2, Λ, sum_add_distrib, sum_sub_distrib]
    rw [e]
    have hb : ∀ ρ ∈ range m, ‖(l ρ (th ρ * t) - l ρ 0) + (l ρ ((th ρ + m) * t) - l ρ 0)‖ ≤
        5 * m * M / δ * t := by
      intro ρ hρ
      have h1 := (hthp ρ hρ).1
      have h2 := (hthp ρ hρ).2
      refine (norm_add_le _ _).trans ?_
      have b1 := hlip ρ (th ρ * t) (by positivity)
      have b2 := hlip ρ ((th ρ + m) * t) (by positivity)
      have : M / δ * (th ρ * t) + M / δ * ((th ρ + m) * t) ≤ 5 * m * M / δ * t := by
        have hMd0 : 0 ≤ M / δ := by positivity
        have : M / δ * (th ρ * t) + M / δ * ((th ρ + m) * t) = M / δ * ((2 * th ρ + m) * t) := by
          ring
        rw [this, show 5 * m * M / δ * t = M / δ * (5 * m * t) by ring]
        exact mul_le_mul_of_nonneg_left (by nlinarith) hMd0
      linarith
    refine (norm_sum_le _ _).trans ((sum_le_sum hb).trans_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]; ring
  rw [hEd]
  have hE₀' : ‖E₀‖ ≤ |C₁| * t := hE₀.trans (by nlinarith [le_abs_self C₁])
  calc _ ≤ ‖(z8_U X₂ - z8_U X) / ((m : ℂ) ^ 2 * t) - 2 * z8_U1 X‖ +
        ‖z8_B m ζ r X₂ - z8_B m ζ r X‖ + ‖E₀‖ + ‖(t : ℂ) * m * (2 * r + 2 * m + 1)‖ +
        ‖(Λ1 - Λ) + (Λ2 - Λ)‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        exact norm_add_le _ _
    _ ≤ _ := by nlinarith

end MockTheta.N77
