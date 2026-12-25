module

public import MockTheta.Z10U
public import MockTheta.Z8Sum
import Mathlib.Tactic

/-!
# v231 Lemma P300 (b) on the strip `|Im X| ≤ 3`

The proofs of `MockTheta/Z8P300b.lean` to `Z8P300d.lean` and of `z8_bound_f` (Lemma P300 (b) at
`z = 1` on `|Im X| ≤ 1`), copied with the strip widened to `|Im X| ≤ 3` (`3 < π`), as needed for
the saddle of `V_α` at height `y* < 2π/3`: for odd `m`, `ζ` primitive, `0 ≤ r < m`, `T = m²t`,
`X = Tx`, `Re X ≥ 0`, `|Im X| ≤ 3`: `f_r(x) = e^{U(X)/T}·𝔞_r(X)·e^{E}`, `|E| ≤ Ct`,
`|𝔞_r(X)| ≤ C` (`z10_P300b`, `z10_a_bound`), and `|f_r(x)| ≤ K e^{Re U(X)/T}` (`z10_bound_f`).
The only change in the proofs: `cos y ≠ −1` for `|y| ≤ 3` in place of `cos y > 0` for `|y| ≤ 1`,
and `1 + e^{−X} ≠ 0` on `|Im X| < π`.
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section

namespace MockTheta.Z10

open MockTheta.V231 MockTheta.V189 MockTheta.Z8 QSeries.Analytic

lemma z10_neg_one_lt_cos {y : ℝ} (hy : |y| < π) : -1 < Real.cos y := by
  have h1 : Real.cos (y + π) ≠ 1 := fun h ↦ by
    rw [Real.cos_eq_one_iff_of_lt_of_lt (by linarith [abs_lt.1 hy])
      (by linarith [abs_lt.1 hy])] at h
    linarith [abs_lt.1 hy]
  rw [Real.cos_add_pi] at h1
  rcases (Real.neg_one_le_cos y).lt_or_eq with h | h
  · exact h
  · exact absurd (by linarith) h1

/-- `|1 + pe^{−W/m}| ≥ δ` for `p^m = 1`, `Re W ≥ 0`, `|Im W| ≤ 3` (`m` odd), by compactness. -/
lemma z10_delta {m : ℕ} (hodd : Odd m) : ∃ δ > 0, ∀ p : ℂ, p ^ m = 1 → ∀ W : ℂ, 0 ≤ W.re →
    |W.im| ≤ 3 → δ ≤ ‖1 + p * cexp (-W / m)‖ := by
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set R : Set ℂ := {p | p ^ m = 1}
  have hRc : IsCompact R := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq (continuous_pow m)
      continuous_const) (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1) |>.subset ?_)
    intro p hp
    have := congrArg norm (show p ^ m = 1 from hp)
    rw [norm_pow, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne'] at this
    simp [this]
  set K := R ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-3 : ℝ) 3)
  have hK : IsCompact K := hRc.prod (isCompact_Icc.prod isCompact_Icc)
  set F : ℂ × ℝ × ℝ → ℝ := fun x ↦
    ‖1 + x.1 * ((x.2.1 : ℂ) * cexp (-((x.2.2 / m : ℝ) : ℂ) * I))‖
  have hF : Continuous F := by fun_prop
  have hne : K.Nonempty := ⟨(1, 0, 0), by simp [K, R]⟩
  obtain ⟨x0, hx0, hmin⟩ := hK.exists_isMinOn hne hF.continuousOn
  refine ⟨F x0, ?_, fun p hp W hW hWi ↦ ?_⟩
  · obtain ⟨p, l, y⟩ := x0
    obtain ⟨hp, ⟨hl0, hl1⟩, ⟨hy0, hy1⟩⟩ := hx0
    refine norm_pos_iff.2 fun h0 ↦ ?_
    have hp1 : ‖p‖ = 1 := by
      have := congrArg norm (show p ^ m = 1 from hp)
      rwa [norm_pow, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne'] at this
    have he : cexp (-((y / m : ℝ) : ℂ) * I) = cexp (((-(y / m) : ℝ) : ℂ) * I) := by
      push_cast; ring_nf
    have he1 : ‖cexp (-((y / m : ℝ) : ℂ) * I)‖ = 1 := by
      rw [he, Complex.norm_exp_ofReal_mul_I]
    have hpe : p * ((l : ℂ) * cexp (-((y / m : ℝ) : ℂ) * I)) = -1 := by
      linear_combination h0
    have hl : l = 1 := by
      have := congrArg norm hpe
      rw [norm_mul, norm_mul, hp1, he1, Complex.norm_real, Real.norm_of_nonneg hl0, norm_neg,
        norm_one] at this
      linarith
    rw [hl, Complex.ofReal_one, one_mul] at hpe
    have hpow := congrArg (· ^ m) hpe
    rw [mul_pow, show p ^ m = 1 from hp, one_mul, hodd.neg_one_pow, ← Complex.exp_nat_mul] at hpow
    have hre := congrArg Complex.re hpow
    rw [Complex.exp_re] at hre
    have e3 : ((m : ℂ) * (-((y / m : ℝ) : ℂ) * I)).re = 0 := by simp
    have e4 : ((m : ℂ) * (-((y / m : ℝ) : ℂ) * I)).im = -y := by
      simp; field_simp
    rw [e3, e4, Real.exp_zero, one_mul, Real.cos_neg] at hre
    have : -1 < Real.cos y := z10_neg_one_lt_cos (by rw [abs_lt]; constructor <;>
      linarith [Real.pi_gt_three])
    simp at hre; linarith
  · have hx : (p, Real.exp (-W.re / m), W.im) ∈ K := by
      refine ⟨hp, ⟨(Real.exp_pos _).le, ?_⟩, ?_⟩
      · rw [Real.exp_le_one_iff]
        have : 0 ≤ W.re / m := by positivity
        rw [neg_div]; linarith
      · exact ⟨by linarith [(abs_le.1 hWi).1], (abs_le.1 hWi).2⟩
    have := hmin hx
    refine this.trans_eq ?_
    simp only [F]
    congr 3
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp [neg_div]

/-- `v·e^{−s}` with `v = −pe^{−W/m}` stays in the closed disc and away from `1`. -/
lemma z10_v_props {m : ℕ} (hm : 0 < m) {δ : ℝ}
    (hδ : ∀ p : ℂ, p ^ m = 1 → ∀ W : ℂ, 0 ≤ W.re → |W.im| ≤ 3 → δ ≤ ‖1 + p * cexp (-W / m)‖)
    {p : ℂ} (hp : p ^ m = 1) {W : ℂ} (hW : 0 ≤ W.re) (hWi : |W.im| ≤ 3) (s : ℝ) (hs : 0 ≤ s) :
    ‖-p * cexp (-W / m) * cexp (-(s : ℂ))‖ ≤ 1 ∧
      δ ≤ ‖1 - -p * cexp (-W / m) * cexp (-(s : ℂ))‖ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hp1 : ‖p‖ = 1 := by
    have := congrArg norm hp
    rwa [norm_pow, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne'] at this
  have e : -p * cexp (-W / m) * cexp (-(s : ℂ)) = -(p * cexp (-(W + m * s) / m)) := by
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [neg_mul, neg_mul, mul_assoc, ← Complex.exp_add]
    congr 3; field_simp; ring
  have hre : 0 ≤ (W + m * s).re := by
    simp only [add_re, mul_re, natCast_re, ofReal_re, natCast_im, ofReal_im, mul_zero, sub_zero]
    positivity
  have him : |(W + m * s).im| ≤ 3 := by simpa using hWi
  rw [e]
  refine ⟨?_, ?_⟩
  · rw [norm_neg, norm_mul, hp1, one_mul, Complex.norm_exp, Real.exp_le_one_iff]
    have : (-(W + m * s) / (m : ℂ)).re = -((W + m * s).re / m) := by
      rw [show (-(W + m * s) / (m : ℂ)) = (-(W + m * s)) * ((1 / (m : ℝ) : ℝ) : ℂ) by
        push_cast; ring, Complex.mul_re]
      simp; ring
    rw [this]
    have : 0 ≤ (W + m * s).re / m := by positivity
    linarith
  · rw [sub_neg_eq_add]; exact hδ p hp _ hre him

/-- The sum over `ρ` in Lemma P300 (b): with `Y = e^{−W/m}`,
`Σ_ρ L(−ζ^ρYe^{−θ_ρt}) = Li₂(−e^{−W})/(m²t) + Σ_ρ (θ_ρ/m − ½)log(1 + ζ^ρY) + O(t)`. -/
theorem z10_sum_L {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    ∃ C, ∀ t : ℝ, 0 < t → ∀ W : ℂ, 0 ≤ W.re → |W.im| ≤ 3 → ∀ θ : ℕ → ℝ,
      (∀ ρ ∈ range m, 0 ≤ θ ρ ∧ θ ρ ≤ 2 * m) →
      ‖∑ ρ ∈ range m, z8_L m t (-ζ ^ (ρ + 1) * cexp (-W / m) * cexp (-((θ ρ : ℂ) * t))) -
          V210.Li2 (-cexp (-W)) / ((m : ℂ) ^ 2 * t) -
          ∑ ρ ∈ range m, ((θ ρ / m - 1 / 2 : ℝ) : ℂ) *
            Complex.log (1 + ζ ^ (ρ + 1) * cexp (-W / m))‖ ≤ C * t := by
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨δ, hδ0, hδ⟩ := z10_delta hodd
  refine ⟨m * (4 * m / δ + m / δ + 8 * m / (3 * δ)), fun t ht W hW hWi θ hθ ↦ ?_⟩
  have hmt : (m : ℂ) * t ≠ 0 := by
    have : (m : ℝ) * t ≠ 0 := by positivity
    exact_mod_cast this
  set Y := cexp (-W / m)
  have hY : ‖Y‖ ≤ 1 := by
    have := (z10_v_props hm hδ (one_pow m) hW hWi 0 le_rfl).1
    simpa using this
  set ap : ℕ → ℂ := fun ρ ↦ V210.Li2 (-ζ ^ (ρ + 1) * Y) / ((m : ℂ) * t) +
    θ ρ / m * Complex.log (1 - -ζ ^ (ρ + 1) * Y) - Complex.log (1 - -ζ ^ (ρ + 1) * Y) / 2
    with hap
  have hsum : ∑ ρ ∈ range m, ap ρ = V210.Li2 (-cexp (-W)) / ((m : ℂ) ^ 2 * t) +
      ∑ ρ ∈ range m, ((θ ρ / m - 1 / 2 : ℝ) : ℂ) *
        Complex.log (1 + ζ ^ (ρ + 1) * cexp (-W / m)) := by
    have hYm : -Y ^ m = -cexp (-W) := by
      rw [← Complex.exp_nat_mul]; congr 2
      have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      field_simp
    have h1 : ∑ ρ ∈ range m, ap ρ = (∑ ρ ∈ range m, V210.Li2 (-ζ ^ (ρ + 1) * Y)) / ((m : ℂ) * t) +
        ∑ ρ ∈ range m, ((θ ρ / m - 1 / 2 : ℝ) : ℂ) *
          Complex.log (1 + ζ ^ (ρ + 1) * cexp (-W / m)) := by
      rw [sum_div, ← sum_add_distrib]
      refine sum_congr rfl fun ρ _ ↦ ?_
      simp only [hap, sub_neg_eq_add, neg_mul]
      push_cast; ring
    rw [h1, z8_sum_Li2 hodd hζ hY, hYm]
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    congr 1
    field_simp
  have heq : ∑ ρ ∈ range m, z8_L m t (-ζ ^ (ρ + 1) * cexp (-W / m) * cexp (-((θ ρ : ℂ) * t))) -
      V210.Li2 (-cexp (-W)) / ((m : ℂ) ^ 2 * t) -
      ∑ ρ ∈ range m, ((θ ρ / m - 1 / 2 : ℝ) : ℂ) * Complex.log (1 + ζ ^ (ρ + 1) * cexp (-W / m)) =
      ∑ ρ ∈ range m, (z8_L m t (-ζ ^ (ρ + 1) * Y * cexp (-((θ ρ : ℂ) * t))) - ap ρ) := by
    rw [sum_sub_distrib, hsum]; ring
  rw [heq]
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ ρ ∈ range m, ‖z8_L m t (-ζ ^ (ρ + 1) * Y * cexp (-((θ ρ : ℂ) * t))) - ap ρ‖ ≤
      (4 * m / δ + m / δ + 8 * m / (3 * δ)) * t := by
    intro ρ hρ
    have hp : (ζ ^ (ρ + 1)) ^ m = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have h := z8_L_approx hm (θ := θ ρ) ht (hθ ρ hρ).1 hδ0
      (v := -ζ ^ (ρ + 1) * Y) fun s hs ↦ z10_v_props hm hδ hp hW hWi s hs
    refine h.trans ?_
    obtain ⟨h0, h2⟩ := hθ ρ hρ
    have e1 : θ ρ ^ 2 * t / (m * δ) ≤ 4 * m / δ * t := by
      rw [div_le_iff₀ (by positivity)]
      have : θ ρ ^ 2 ≤ 4 * m ^ 2 := by nlinarith
      calc θ ρ ^ 2 * t ≤ 4 * m ^ 2 * t := by gcongr
        _ = 4 * m / δ * t * (m * δ) := by field_simp
    have e2 : θ ρ * t / (2 * δ) ≤ m / δ * t := by
      rw [div_le_iff₀ (by positivity)]
      calc θ ρ * t ≤ 2 * m * t := by gcongr
        _ = m / δ * t * (2 * δ) := by field_simp
    have e3 : 8 * m * t / (3 * δ) = 8 * m / (3 * δ) * t := by ring
    linarith
  refine (sum_le_sum hb).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- Lemma P300 (b) of v231 for the single blocks `f_r` (independent of `z`) on `|Im X| ≤ 3`. -/
theorem z10_P300b {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    ∃ C, ∀ t : ℝ, 0 < t → ∀ r, r < m → ∀ x : ℂ, 0 ≤ ((m : ℂ) ^ 2 * t * x).re →
      |((m : ℂ) ^ 2 * t * x).im| ≤ 3 → ∃ E : ℂ, ‖E‖ ≤ C * t ∧
        z8_f m ζ t r x = cexp (z8_U ((m : ℂ) ^ 2 * t * x) / ((m : ℂ) ^ 2 * t)) *
          z8_a m ζ r ((m : ℂ) ^ 2 * t * x) * cexp E := by
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  obtain ⟨C₅, hC₅⟩ := z10_sum_L hodd hζ
  obtain ⟨δ, hδ0, hδ⟩ := z10_delta hodd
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
  have hXi' : |X.im| ≤ 3 := hXim
  have hqx : ∀ ρ, qPochhammerInf (z8_u m ζ t r (ρ + 1) x) (z8_Q m t) =
      cexp (-z8_L m t (-ζ ^ (ρ + 1) * cexp (-X / m) * cexp (-((th ρ : ℂ) * t)))) := fun ρ ↦ by
    have hs : (0 : ℝ) ≤ th ρ * t := mul_nonneg (z8_th_nonneg _ _ _) ht.le
    obtain ⟨h1, h2⟩ := z10_v_props hm hδ (hpow ρ) hXre hXi' _ hs
    push_cast at h1 h2
    rw [hu]
    exact z8_qpi_eq hm ht h1 (z8_mem_Uslit_of hδ0 h1 h2).2
  have hq0 : ∀ ρ, qPochhammerInf (z8_u0 ζ t (ρ + 1)) (z8_Q m t) =
      cexp (-z8_L m t (-ζ ^ (ρ + 1) * cexp (-0 / m) * cexp (-((th0 ρ : ℂ) * t)))) := fun ρ ↦ by
    have hs : (0 : ℝ) ≤ th0 ρ * t := by positivity
    obtain ⟨h1, h2⟩ := z10_v_props hm hδ (hpow ρ) (W := 0) (by simp) (by simp) _ hs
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
  have hSt : X ∈ z10_St := lt_of_le_of_lt hXi' (by linarith [Real.pi_gt_three])
  have hLi : Li2c (-cexp (-X)) = V210.Li2 (-cexp (-X)) := by
    refine Li2c_eq_Li2 ?_ ?_
    · rw [norm_neg, Complex.norm_exp, Real.exp_le_one_iff]; simp; linarith
    · intro h
      exact z10_one_add_ne hSt (by linear_combination -h)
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
theorem z10_a_bound {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    ∃ C, ∀ r, r < m → ∀ X : ℂ, 0 ≤ X.re → |X.im| ≤ 3 → ‖z8_a m ζ r X‖ ≤ C := by
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨δ, hδ0, hδ⟩ := z10_delta hodd
  set Λ := |Real.log δ| + Real.log 2
  refine ⟨Real.exp (3 * m * Λ), fun r hr X hX hXi ↦ ?_⟩
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hm.ne'
  have hpow : ∀ ρ : ℕ, (ζ ^ (ρ + 1)) ^ m = 1 := fun ρ ↦ by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hl : ∀ ρ : ℕ, ∀ W : ℂ, 0 ≤ W.re → |W.im| ≤ 3 → |(z8_l m ζ (ρ + 1) W).re| ≤ Λ := by
    intro ρ W hW hWi
    have h1 := hδ _ (hpow ρ) W hW hWi
    have h2 : ‖1 + ζ ^ (ρ + 1) * cexp (-W / m)‖ ≤ 2 := by
      have := (z10_v_props hm hδ (hpow ρ) hW hWi 0 le_rfl).1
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

/-- Lemma P300 (b) as a bound: `|f_r(x)| ≤ K e^{Re U(X)/T}`. -/
theorem z10_bound_f {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    ∃ K t₁, 0 < K ∧ 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ → ∀ r, r < m → ∀ x : ℂ,
      0 ≤ ((m : ℂ) ^ 2 * t * x).re → |((m : ℂ) ^ 2 * t * x).im| ≤ 3 →
      ‖z8_f m ζ t r x‖ ≤ K * Real.exp ((z8_U ((m : ℂ) ^ 2 * t * x)).re / ((m : ℝ) ^ 2 * t)) := by
  obtain ⟨C₁, hC₁⟩ := z10_P300b hodd hζ
  obtain ⟨Ca, hCa⟩ := z10_a_bound hodd hζ
  refine ⟨(|Ca| + 1) * Real.exp 1, 1 / (|C₁| + 1), by positivity, by positivity,
    fun t ht ht1 r hr x hXre hXim ↦ ?_⟩
  obtain ⟨E, hE, hf⟩ := hC₁ t ht r hr x hXre hXim
  rw [hf, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
  have h1 : (z8_U ((m : ℂ) ^ 2 * t * x) / ((m : ℂ) ^ 2 * t)).re =
      (z8_U ((m : ℂ) ^ 2 * t * x)).re / ((m : ℝ) ^ 2 * t) := by
    rw [z8_T_cast, Complex.div_ofReal_re]
  rw [h1]
  have h2 := hCa r hr _ hXre hXim
  have h3 : Real.exp E.re ≤ Real.exp 1 := by
    gcongr
    refine (Complex.re_le_norm E).trans (hE.trans ?_)
    rw [le_div_iff₀ (by positivity)] at ht1
    nlinarith [le_abs_self C₁, abs_nonneg C₁]
  have h4 : ‖z8_a m ζ r ((m : ℂ) ^ 2 * t * x)‖ ≤ |Ca| + 1 := by
    linarith [le_abs_self Ca]
  calc Real.exp _ * ‖z8_a m ζ r ((m : ℂ) ^ 2 * t * x)‖ * Real.exp E.re ≤
        Real.exp _ * (|Ca| + 1) * Real.exp 1 := by gcongr
    _ = _ := by ring

end MockTheta.Z10
