module

public import MockTheta.N74MNc
public import MockTheta.N74DC13
public import MockTheta.N74DG
import Mathlib.Tactic

/-!
# v121 Lemma P102 (ii): the blocks at real `c`, uniformly for `−0.2/|t| ≤ c ≤ 0`

Notation of v121 (`MockTheta.N74DC13`): `t = −2πix`, `A_c = cA x c`, `B_c = cB x c`,
`M_c = cM x c`, `N_c = n74_d_N x c`, `a_n = ω₀(p^{n+1})` at `p = −e^{πix}` (`n74_d_a`),
`Cl₂ = Cl₂(π/3)`, `ε = arg x`.

* `n74_m_Mc_fC`: `|M_c| ≤ C·exp(Cl₂·cos ε/|t|)` (from `n74_m_Mc_le`, with room to spare);
* `n74_m_AB_le`: on every sector `ε₁ ≤ arg x ≤ arctan ½`: `|A_c| + |B_c| ≤ C·exp(Cl₂·cos ε/|t|)`,
  by Lemma P102 (iv) (`n74_d_lemmaP102_iv`) and `|Ẽ|, |Õ| ≤ 1 + 2/L` at arguments of modulus
  `≤ 1` when `|Q̃^{1/4}| ≤ ½`;
* `n74_m_a_le`: `|a_{−r−1}| ≤ C·exp(Cl₂·cos ε/|t|)` for `0 ≤ r ≤ 0.4/|t|` (`c = −r/2`,
  Lemma P97 (i) in the form `n74_d_omega_AB`);
* `n74_m_P102_ii` (tagged): the statement of Lemma P102 (ii).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N74

open MockTheta.V189 MockTheta.V118C

/-- `|Ẽ(Y)|, |Õ(Y)| ≤ 1 + 2/L` for `0 < |r| ≤ ½`, `|Y| ≤ 1`. -/
lemma n74_m_EO_le {r Y : ℂ} (hr0 : r ≠ 0) (hr : ‖r‖ ≤ 1 / 2) (hY : ‖Y‖ ≤ 1) :
    ‖cE r Y‖ ≤ 1 + 2 / n74_d_L ∧ ‖cO r Y‖ ≤ 1 + 2 / n74_d_L := by
  have hL := n74_d_L_pos
  have hr4 : ‖r‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
  have hr9 : ‖r‖ ^ 9 ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
  constructor
  · have h := n74_d_cE_approx hr0 hr hY
    have h1 : 2 * ‖r‖ ^ 4 / n74_d_L ≤ 2 / n74_d_L := by gcongr; linarith
    have := norm_le_insert' (cE r Y) 1
    rw [norm_one] at this
    linarith
  · have h := n74_d_cO_approx hr0 hr hY
    have h1 : 2 * ‖r‖ ^ 9 / n74_d_L ≤ 2 / n74_d_L := by gcongr; linarith
    have h4 := n74_d_one_sub_r4 hr
    have h2 : ‖r * Y / (1 - r ^ 4)‖ ≤ 1 := by
      rw [norm_div, norm_mul, div_le_one (by linarith)]
      have : ‖r‖ * ‖Y‖ ≤ 1 / 2 := by
        calc ‖r‖ * ‖Y‖ ≤ 1 / 2 * 1 := mul_le_mul hr hY (norm_nonneg _) (by norm_num)
          _ = 1 / 2 := by ring
      linarith
    have := norm_le_insert' (cO r Y) (r * Y / (1 - r ^ 4))
    linarith

/-- `|M_c| ≤ C·exp(Cl₂·cos ε/|t|)` uniformly. -/
theorem n74_m_Mc_fC : ∃ C ρ₀ : ℝ, 0 ≤ C ∧ 0 < ρ₀ ∧ ∀ x : ℂ, x ≠ 0 → 0 < arg x →
    arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ ρ₀ → ∀ c : ℝ, c ≤ 0 → -c * ‖n74_d_t x‖ ≤ 0.2 →
    ‖cM x c‖ ≤ C * ‖n74_d_fC x‖ := by
  obtain ⟨C, ρ₀, hC, hρ₀, h⟩ := n74_m_Mc_le
  have hpi := Real.pi_pos
  refine ⟨C, min ρ₀ (1 / (2 * π)), hC, lt_min hρ₀ (by positivity),
    fun x hx0 h0 h1 hxρ c hc hcT ↦ ?_⟩
  obtain ⟨hxi, hxr, ha, hb, hba, hab, harg, h89, hcone⟩ := n74_f_sector hx0 h0 h1
  refine (h x hx0 h0 h1 (hxρ.trans (min_le_left _ _)) c hc hcT).trans ?_
  have htn := n74_d_t_norm x
  set T := ‖n74_d_t x‖ with hTdef
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hT0 : 0 < T := by rw [htn]; positivity
  have hT1 : T ≤ 1 := by
    rw [htn]; have := hxρ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  set K := Cl2 (π / 3) * Real.cos (arg x) with hKdef
  have hcos : Real.cos (arg x) = x.re / ‖x‖ := Complex.cos_arg hx0
  have hK : 0.89 ≤ K := by
    have := n74_d_Cl2_ge
    rw [hKdef, hcos]; nlinarith
  have heC : ‖n74_d_eC x‖ = Real.exp (-(K / T)) := by rw [n74_d_eC_norm hx0, htn]
  have hfC : ‖n74_d_fC x‖ = Real.exp (K / T) := by rw [n74_d_fC_norm hx0, htn]
  rw [heC, hfC]
  -- `T^{−1/2} ≤ e^{1/T} ≤ e^{(2K − 0.04)/T}`
  have hsT : 1 / √T ≤ Real.exp ((2 * K - 0.04) / T) := by
    have h1 : 1 / √T ≤ 1 / T := by
      have hs : T ≤ √T := by rw [Real.le_sqrt' hT0]; nlinarith
      exact one_div_le_one_div_of_le hT0 hs
    have h2 : 1 / T ≤ Real.exp (1 / T) := by
      have := Real.add_one_le_exp (1 / T); linarith
    have h3 : Real.exp (1 / T) ≤ Real.exp ((2 * K - 0.04) / T) :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) hT0.le)
    linarith
  have e : Real.exp (0.04 / T) * Real.exp (-(K / T)) * Real.exp ((2 * K - 0.04) / T) =
      Real.exp (K / T) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
  have hE := Real.exp_pos (0.04 / T)
  have hE2 := Real.exp_pos (-(K / T))
  calc C / √T * Real.exp (0.04 / T) * Real.exp (-(K / T))
      = C * (1 / √T) * (Real.exp (0.04 / T) * Real.exp (-(K / T))) := by ring
    _ ≤ C * Real.exp ((2 * K - 0.04) / T) * (Real.exp (0.04 / T) * Real.exp (-(K / T))) := by
        gcongr
    _ = C * Real.exp (K / T) := by rw [← e]; ring

/-- On a sector `ε₁ ≤ arg x ≤ arctan ½`: `|A_c| + |B_c| ≤ C·exp(Cl₂·cos ε/|t|)` for
`−0.2/|t| ≤ c ≤ 0`. -/
theorem n74_m_AB_le {ε₁ : ℝ} (hε₁ : 0 < ε₁) : ∃ C ρ₀ : ℝ, 0 ≤ C ∧ 0 < ρ₀ ∧ ∀ x : ℂ, x ≠ 0 →
    ε₁ ≤ arg x → arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ ρ₀ → ∀ c : ℝ, c ≤ 0 →
    -c * ‖n74_d_t x‖ ≤ 0.2 → ‖cA x c‖ + ‖cB x c‖ ≤ C * ‖n74_d_fC x‖ := by
  obtain ⟨CM, ρM, hCM, hρM, hM⟩ := n74_m_Mc_fC
  obtain ⟨CN, ρN, hCN, hρN, hN⟩ := n74_m_Nc_le
  obtain ⟨R₁, K₂, r₁, hR₁, hK₂, hr₁, hS⟩ := n74_d_sector hε₁
  have hL := n74_d_L_pos
  set E := 1 + 2 / n74_d_L
  have hE0 : 0 ≤ E := by positivity
  refine ⟨2 * E * (CM + CN), min (min ρM ρN) r₁, by positivity,
    lt_min (lt_min hρM hρN) hr₁, fun x hx0 he1 he2 hxρ c hc hcT ↦ ?_⟩
  have hxM : ‖x‖ ≤ ρM := hxρ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hxN : ‖x‖ ≤ ρN := hxρ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hx1 : ‖x‖ ≤ r₁ := hxρ.trans (min_le_right _ _)
  obtain ⟨ha0, him, hT1, hr2, -, -, -, -⟩ := hS x hx0 he1 he2 hx1
  have hMb := hM x hx0 ha0 he2 hxM c hc hcT
  have hNb := hN x hx0 ha0 he2 hxN c hc hcT
  obtain ⟨-, hA, hB⟩ := n74_d_lemmaP102_iv him c
  have hr0 := crt_ne_zero x
  have hY : ‖cYt x c‖ ≤ 1 := by rw [n74_d_cYt_norm]; linarith
  have hY2 : ‖crt x ^ 2 * cYt x c‖ ≤ 1 := by
    rw [norm_mul, norm_pow, n74_d_cYt_norm]
    have h0 := norm_nonneg (crt x)
    have : ‖crt x‖ ^ 2 * ‖crt x‖ ≤ 1 := by
      have h3 : ‖crt x‖ ^ 2 ≤ 1 := pow_le_one₀ h0 (by linarith)
      nlinarith
    linarith
  obtain ⟨hE1, hO1⟩ := n74_m_EO_le hr0 hr2 hY
  obtain ⟨hE2, hO2⟩ := n74_m_EO_le hr0 hr2 hY2
  have hMn := norm_nonneg (cM x c)
  have hNn := norm_nonneg (n74_d_N x c)
  have hAle : ‖cA x c‖ ≤ E * ‖cM x c‖ + E * ‖n74_d_N x c‖ := by
    rw [hA]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    gcongr
  have hBle : ‖cB x c‖ ≤ E * ‖n74_d_N x c‖ + E * ‖cM x c‖ := by
    rw [hB]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    gcongr
  have hfC := norm_nonneg (n74_d_fC x)
  have h1 : E * ‖cM x c‖ ≤ E * (CM * ‖n74_d_fC x‖) := mul_le_mul_of_nonneg_left hMb hE0
  have h2 : E * ‖n74_d_N x c‖ ≤ E * (CN * ‖n74_d_fC x‖) := mul_le_mul_of_nonneg_left hNb hE0
  nlinarith

/-- `|a_{−r−1}| ≤ C·exp(Cl₂·cos ε/|t|)` for `0 ≤ r ≤ 0.4/|t|` on a sector. -/
theorem n74_m_a_le {ε₁ : ℝ} (hε₁ : 0 < ε₁) : ∃ C ρ₀ : ℝ, 0 ≤ C ∧ 0 < ρ₀ ∧ ∀ x : ℂ, x ≠ 0 →
    ε₁ ≤ arg x → arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ ρ₀ → ∀ r : ℕ,
    (r : ℝ) * ‖n74_d_t x‖ ≤ 0.4 →
    ‖n74_d_a (n74_d_p x) (-(r : ℤ) - 1)‖ ≤ C * ‖n74_d_fC x‖ := by
  obtain ⟨C, ρ₀, hC, hρ₀, h⟩ := n74_m_AB_le hε₁
  refine ⟨C, ρ₀, hC, hρ₀, fun x hx0 he1 he2 hxρ r hr ↦ ?_⟩
  have ha0 : 0 < arg x := lt_of_lt_of_le hε₁ he1
  obtain ⟨hxi, -⟩ := n74_f_sector hx0 ha0 he2
  have hcast : (((-(r : ℤ) - 1 : ℤ) : ℝ) + 1) / 2 = -((r : ℝ) / 2) := by push_cast; ring
  obtain ⟨e1, -⟩ := n74_d_omega_AB hxi (-(r : ℤ) - 1)
  rw [hcast] at e1
  have hAB := h x hx0 he1 he2 hxρ (-((r : ℝ) / 2)) (by have := r.cast_nonneg (α := ℝ); linarith)
    (by rw [neg_neg]; linarith)
  rw [n74_d_a, e1]
  have hσ : ((-1 : ℂ)) ^ (-(r : ℤ) - 1 + 1) = 1 ∨ ((-1 : ℂ)) ^ (-(r : ℤ) - 1 + 1) = -1 :=
    neg_one_zpow_cases _
  obtain ⟨n1, n2⟩ := n74_d_norm_one_pm hσ
  have hs := n74_d_sqrt2_half
  set σ := ((-1 : ℂ)) ^ (-(r : ℤ) - 1 + 1)
  set A := cA x (-((r : ℝ) / 2))
  set B := cB x (-((r : ℝ) / 2))
  have e : ((1 - σ * I) * B + (1 + σ * I) * A) / 2 = (1 - σ * I) / 2 * B + (1 + σ * I) / 2 * A := by
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, n1, n2]
  have hA0 := norm_nonneg A
  have hB0 := norm_nonneg B
  nlinarith

/-- **v121 Lemma P102 (ii).** Let `0 < arg x ≤ arctan ½` and `c` real with
`−0.2/|t| ≤ c ≤ 0`. Then `|N_c| ≤ C·exp(Cl₂·cos ε/|t|)` and
`|M_c| ≤ C·|t|^{−1/2}·exp((−Cl₂·cos ε + 0.04)/|t|)`, with `C` independent of `c` and `x`
(`|x|` small). On a sector `ε₁ ≤ arg x ≤ arctan ½` (in particular on a fixed ray),
`|A_c| + |B_c| ≤ C·exp(Cl₂·cos ε/|t|)` for these `c`, and `|a_{−r−1}| ≤ C·exp(Cl₂·cos ε/|t|)`
for `0 ≤ r ≤ 0.4/|t|`.

Scope: `t = −2πix`, `ε = arg x`, `p = −e^{πix}`; the blocks as in v118–v120 (`cA`, `cB`, `cM`,
`n74_d_N`). The bound for `M_c` has the exponent `−Cl₂·cos ε + 0.04` in place of
`(−Cl₂ + 0.0371)·cos ε` (the left half-line is bounded with the slope estimate of
`MockTheta.N74FL1`, not with `0.3374·min(r², |r|)`); everything else is as in the text, and the
contour estimates of Theorems 122, 123 are proved here (`MockTheta.N74MMc`, `MockTheta.N74MT1`,
`MockTheta.N74MT23`), not assumed.
[formalises: v121 Lemma P102 (ii, with −Cl₂·cos ε + 0.04 for M_c)] -/
theorem n74_m_P102_ii :
    (∃ C ρ₀ : ℝ, 0 ≤ C ∧ 0 < ρ₀ ∧ ∀ x : ℂ, x ≠ 0 → 0 < arg x →
      arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ ρ₀ → ∀ c : ℝ, c ≤ 0 → -c * ‖n74_d_t x‖ ≤ 0.2 →
      ‖n74_d_N x c‖ ≤ C * Real.exp (Cl2 (π / 3) * Real.cos (arg x) / ‖n74_d_t x‖) ∧
      ‖cM x c‖ ≤ C / √‖n74_d_t x‖ *
        Real.exp ((-(Cl2 (π / 3) * Real.cos (arg x)) + 0.04) / ‖n74_d_t x‖)) ∧
    (∀ ε₁ : ℝ, 0 < ε₁ → ∃ C ρ₀ : ℝ, 0 ≤ C ∧ 0 < ρ₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₁ ≤ arg x →
      arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ ρ₀ →
      (∀ c : ℝ, c ≤ 0 → -c * ‖n74_d_t x‖ ≤ 0.2 →
        ‖cA x c‖ + ‖cB x c‖ ≤ C * Real.exp (Cl2 (π / 3) * Real.cos (arg x) / ‖n74_d_t x‖)) ∧
      ∀ r : ℕ, (r : ℝ) * ‖n74_d_t x‖ ≤ 0.4 →
        ‖n74_d_a (n74_d_p x) (-(r : ℤ) - 1)‖ ≤
          C * Real.exp (Cl2 (π / 3) * Real.cos (arg x) / ‖n74_d_t x‖)) := by
  have hfC : ∀ x : ℂ, x ≠ 0 →
      ‖n74_d_fC x‖ = Real.exp (Cl2 (π / 3) * Real.cos (arg x) / ‖n74_d_t x‖) := fun x hx ↦ by
    rw [n74_d_fC_norm hx, n74_d_t_norm]
  refine ⟨?_, fun ε₁ hε₁ ↦ ?_⟩
  · obtain ⟨CM, ρM, hCM, hρM, hM⟩ := n74_m_Mc_le
    obtain ⟨CN, ρN, hCN, hρN, hN⟩ := n74_m_Nc_le
    refine ⟨max CM CN, min ρM ρN, le_max_of_le_left hCM, lt_min hρM hρN,
      fun x hx0 h0 h1 hxρ c hc hcT ↦ ⟨?_, ?_⟩⟩
    · refine (hN x hx0 h0 h1 (hxρ.trans (min_le_right _ _)) c hc hcT).trans ?_
      rw [hfC x hx0]; gcongr; exact le_max_right _ _
    · refine (hM x hx0 h0 h1 (hxρ.trans (min_le_left _ _)) c hc hcT).trans ?_
      have he : ‖n74_d_eC x‖ * Real.exp (0.04 / ‖n74_d_t x‖) =
          Real.exp ((-(Cl2 (π / 3) * Real.cos (arg x)) + 0.04) / ‖n74_d_t x‖) := by
        rw [n74_d_eC_norm hx0, ← n74_d_t_norm, ← Real.exp_add]; congr 1; ring
      rw [mul_assoc, mul_comm (Real.exp _), he]
      have : 0 ≤ Real.exp ((-(Cl2 (π / 3) * Real.cos (arg x)) + 0.04) / ‖n74_d_t x‖) :=
        (Real.exp_pos _).le
      gcongr
      exact le_max_left _ _
  · obtain ⟨CA, ρA, hCA, hρA, hA⟩ := n74_m_AB_le hε₁
    obtain ⟨Ca, ρa, hCa, hρa, ha⟩ := n74_m_a_le hε₁
    refine ⟨max CA Ca, min ρA ρa, le_max_of_le_left hCA, lt_min hρA hρa,
      fun x hx0 he1 he2 hxρ ↦ ⟨fun c hc hcT ↦ ?_, fun r hr ↦ ?_⟩⟩
    · refine (hA x hx0 he1 he2 (hxρ.trans (min_le_left _ _)) c hc hcT).trans ?_
      rw [hfC x hx0]; gcongr; exact le_max_left _ _
    · refine (ha x hx0 he1 he2 (hxρ.trans (min_le_right _ _)) r hr).trans ?_
      rw [hfC x hx0]; gcongr; exact le_max_right _ _

end MockTheta.N74
