module

public import MockTheta.N74MBulk
public import MockTheta.N74MHead
public import MockTheta.N74MMid
public import MockTheta.N74MP102
import Mathlib.Tactic

/-!
# v121 Theorem 124 for `G(ε)`

On the ray `x = ρ·e^{i·arctan ½}` (`n74_d_xr`), for `ε = ±1`:
`G(ε)·exp(i·Cl₂/t) → 𝔄_ε` as `ρ → 0⁺` (`n74_m_thm124_G`).

The proof follows v121: the head `r < R` by Corollary 13 (`n74_m_head_tendsto`), the middle
`R ≤ r ≤ 0.4/|t|` by `|c_r| ≤ 2^{−r/2}` (`n74_m_c_le`) and Lemma P102 (ii) (`n74_m_a_le`),
the bulk `r > 0.4/|t|` by Lemma P102 (i) and Lemma P103 (I) (`n74_m_row_le`), which is
`O(h^{−2C−2}·exp(−0.0177/h))` after multiplication by `|exp(i·Cl₂/t)| = exp(−Cl₂·cos ε₁/h)`
since `Cl₂·cos ε₁ ≥ 1.01·2/√5 ≥ 0.9033 > 0.8856` (`n74_m_bulk_small`).
-/

@[expose] public section

open Complex Filter Topology Finset
open scoped Real

noncomputable section

namespace MockTheta.N74

open MockTheta.V118C MockTheta.V189

/-- The row sums in the bulk: for `rh ≥ 0.4`,
`|ε^r c_r a_{−r−1}| ≤ h^{−2C}·e^{0.8856/h}·q^r/(1 − q)`, `q = e^{−0.0004h}`. -/
theorem n74_m_row_le {ρ : ℝ} (hρ : 0 < ρ) (hh1 : 2 * π * ρ ≤ Real.exp (-1)) {ε : ℂ}
    (hε : ‖ε‖ = 1) {r : ℕ} (hr : 0.4 ≤ r * (2 * π * ρ)) :
    ‖ε ^ r * n74_d_c (n74_d_p (n74_d_xr ρ)) r * n74_d_a (n74_d_p (n74_d_xr ρ)) (-(r : ℤ) - 1)‖ ≤
      Real.exp (2 * n74_k_C n74_k_z * Real.log (1 / (2 * π * ρ))) *
        Real.exp (0.8856 / (2 * π * ρ)) * Real.exp (-(0.0004 * (2 * π * ρ))) ^ r *
          (1 - Real.exp (-(0.0004 * (2 * π * ρ))))⁻¹ := by
  have hpi := Real.pi_pos
  set h := 2 * π * ρ with hh
  have hh0 : 0 < h := by positivity
  set p := n74_d_p (n74_d_xr ρ)
  have hp : ‖p‖ < 1 := by
    rw [n74_m_p_norm_xr, Real.exp_lt_one_iff, neg_lt_zero]
    have := n74_k_s_pos; positivity
  have hp0 : p ≠ 0 := by
    rw [← norm_pos_iff, n74_m_p_norm_xr]; exact Real.exp_pos _
  set q := Real.exp (-(0.0004 * h))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by rw [Real.exp_lt_one_iff]; nlinarith
  set E := Real.exp (2 * n74_k_C n74_k_z * Real.log (1 / h)) * Real.exp (0.8856 / h)
  have hE : 0 ≤ E := by positivity
  have hrow : HasSum (fun n : ℕ ↦ n74_d_TD ε p (r, n))
      (ε ^ r * n74_d_c p r * n74_d_a p (-(r : ℤ) - 1)) := by
    rw [n74_d_a]
    have := (hasSum_cω hp (p ^ ((-(r : ℤ) - 1) + 1))).mul_left (ε ^ r * n74_d_c p r)
    refine this.congr_fun fun n ↦ ?_
    exact (n74_d_TD_eq hp0 hp r n).symm
  have hg : HasSum (fun n : ℕ ↦ E * q ^ r * q ^ n) (E * q ^ r * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 hq1).mul_left _
  refine hrow.norm_le_of_bounded hg fun n ↦ ?_
  refine (n74_m_TD_Lam hρ hh1 hε r n).trans ?_
  have hb : (0 : ℝ) ≤ n * h := by positivity
  have hL := n74_m_Lam_decay hr hb
  have hr2 : (r : ℝ) ≤ r ^ 2 := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ r := by exact_mod_cast h0
      nlinarith
  have hn2 : (n : ℝ) ≤ n ^ 2 := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h0
      nlinarith
  have hexp : Real.exp (n74_k_Lam (r * h) (n * h) / h) ≤
      Real.exp (0.8856 / h) * q ^ r * q ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
      Real.exp_le_exp, div_le_iff₀ hh0]
    have e : (0.8856 / h + r * -(0.0004 * h) + n * -(0.0004 * h)) * h =
        0.8856 - 0.0004 * (r * h ^ 2 + n * h ^ 2) := by field_simp; ring
    rw [e]
    have : r * h ^ 2 + n * h ^ 2 ≤ (r * h) ^ 2 + (n * h) ^ 2 := by
      have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
      nlinarith
    linarith
  calc _ ≤ Real.exp (2 * n74_k_C n74_k_z * Real.log (1 / h)) *
        (Real.exp (0.8856 / h) * q ^ r * q ^ n) := by gcongr
    _ = E * q ^ r * q ^ n := by ring

/-- `h^{−2C}·exp(−0.0177/h)·(1 − e^{−0.0004h})^{−2} → 0` as `h = 2πρ → 0⁺`. -/
theorem n74_m_bulk_small (C : ℝ) {η : ℝ} (hη : 0 < η) : ∃ δ > 0, ∀ ρ : ℝ, 0 < ρ → ρ < δ →
    Real.exp (2 * C * Real.log (1 / (2 * π * ρ))) * Real.exp (-(0.0177 / (2 * π * ρ))) *
      ((1 - Real.exp (-(0.0004 * (2 * π * ρ))))⁻¹) ^ 2 < η := by
  have hpi := Real.pi_pos
  set γ : ℝ := 0.0004
  have hf := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * C + 2) 0.0177 (by norm_num)
  have hpos : 0 < η / (4 / γ ^ 2) := by positivity
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 hf).2 _ hpos)
  set X₁ := max X₀ 1
  refine ⟨1 / (2 * π * X₁), by positivity, fun ρ hρ hρδ ↦ ?_⟩
  set h := 2 * π * ρ with hh
  have hh0 : 0 < h := by positivity
  have hX1 : 1 ≤ X₁ := le_max_right _ _
  have hhX : h < 1 / X₁ := by
    rw [lt_div_iff₀ (by positivity)] at hρδ ⊢
    rw [hh]; nlinarith
  set X := 1 / h with hX
  have hX0 : 0 < X := by positivity
  have hXX : X₁ < X := by
    rw [hX, lt_div_iff₀ hh0]; rw [lt_div_iff₀ (by positivity)] at hhX; linarith
  have hXb := hX₀ X (le_trans (le_max_left _ _) hXX.le)
  -- `(1 − q)^{−1} ≤ (2/γ)·X`
  have hγh : γ * h ≤ 1 := by
    have : h < 1 := hhX.trans_le (by rw [div_le_one (by positivity)]; exact hX1)
    rw [show γ = 0.0004 from rfl]; nlinarith
  have hq : (1 - Real.exp (-(γ * h)))⁻¹ ≤ 2 / γ * X := by
    have h1 := Real.add_one_le_exp (γ * h)
    have hgh : 0 < γ * h := by positivity
    have h2 : Real.exp (-(γ * h)) ≤ 1 / (1 + γ * h) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) (by linarith)
    have h3 : γ * h / (1 + γ * h) ≤ 1 - Real.exp (-(γ * h)) := by
      have : 1 - 1 / (1 + γ * h) = γ * h / (1 + γ * h) := by field_simp; ring
      linarith
    have h4 : 0 < γ * h / (1 + γ * h) := by positivity
    calc (1 - Real.exp (-(γ * h)))⁻¹ ≤ (γ * h / (1 + γ * h))⁻¹ := inv_anti₀ h4 h3
      _ = (1 + γ * h) / (γ * h) := by rw [inv_div]
      _ ≤ 2 / (γ * h) := by gcongr; linarith
      _ = 2 / γ * X := by rw [hX]; field_simp
  have hq0 : 0 ≤ (1 - Real.exp (-(γ * h)))⁻¹ := by
    have : Real.exp (-(γ * h)) < 1 := by
      rw [Real.exp_lt_one_iff]; have : 0 < γ * h := by positivity
      linarith
    exact inv_nonneg.2 (by linarith)
  have hrp : Real.exp (2 * C * Real.log X) = X ^ (2 * C) := by
    rw [Real.rpow_def_of_pos hX0, mul_comm]
  have hexp : Real.exp (-(0.0177 / h)) = Real.exp (-0.0177 * X) := by
    congr 1; rw [hX]; ring
  have hpow : X ^ (2 * C) * X ^ 2 = X ^ (2 * C + 2) := by
    rw [Real.rpow_add hX0, Real.rpow_two]
  calc Real.exp (2 * C * Real.log X) * Real.exp (-(0.0177 / h)) *
        ((1 - Real.exp (-(γ * h)))⁻¹) ^ 2
      ≤ X ^ (2 * C) * Real.exp (-0.0177 * X) * (2 / γ * X) ^ 2 := by
        rw [hrp, hexp]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq 2) (by positivity)
    _ = 4 / γ ^ 2 * (X ^ (2 * C + 2) * Real.exp (-0.0177 * X)) := by
        rw [← hpow]; ring
    _ < 4 / γ ^ 2 * (η / (4 / γ ^ 2)) := by gcongr
    _ = η := by
        have hγ : γ ≠ 0 := by rw [show γ = 0.0004 from rfl]; norm_num
        field_simp

lemma n74_m_xr_re_im {ρ : ℝ} (hρ : 0 < ρ) : 0 ≤ (n74_d_xr ρ).re ∧ 0 ≤ (n74_d_xr ρ).im := by
  have hs := n74_k_s_pos
  rw [n74_d_xr, n74_m_cexp_arctan]
  constructor <;> simp <;> positivity

/-- `‖exp(i·Cl₂/t)‖ ≤ exp(−0.9033/h)` on the ray. -/
lemma n74_m_eC_le {ρ : ℝ} (hρ : 0 < ρ) :
    ‖n74_d_eC (n74_d_xr ρ)‖ ≤ Real.exp (-(0.9033 / (2 * π * ρ))) := by
  have hpi := Real.pi_pos
  rw [n74_d_eC_norm (n74_d_xr_ne hρ), n74_m_arg_xr hρ, n74_m_norm_xr hρ, n74_d_cos_arctan,
    Real.exp_le_exp, neg_le_neg_iff]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hCl := n74_d_Cl2_gt
  have hs := n74_k_s_num
  have e : 2 / √5 = 2 * n74_k_s := by rw [n74_k_s]; ring
  rw [e]
  have h1 : (1.01 : ℝ) * (2 * 0.4472) ≤ Cl2 (π / 3) * (2 * n74_k_s) :=
    mul_le_mul hCl (by linarith) (by norm_num) (by linarith)
  linarith

/-- **v121 Theorem 124 for `G`**: on the ray `arg x = arctan ½`, for `ε = ±1`,
`G(ε) = 𝔄_ε·exp(−i·Cl₂/t)·(1 + o(1))`, i.e. `G(ε)·exp(i·Cl₂/t) → 𝔄_ε` as `x → 0`.

Scope: `x = ρ·e^{i·arctan ½}` (`n74_d_xr`), `ρ → 0⁺`, `p = −e^{πix}`, `G(ε) = Σ_r ε^r c_r a_{−r−1}`
(`n74_d_G`), `𝔄_ε = n74_d_A ε`; the first component of `n74_d_thm124`. Without hypotheses:
Corollary 13 is `n74_f_cor13`, Lemma P102 (i) is `n74_k_P102_i`, (ii) is `n74_m_P102_ii`, and (I)
of Lemma P103 is `n74_k_P103_I`. Not formalised: the statement for `G′(ε)` (Step 5 of the proof).
[formalises: v121 Theorem 124 (for G)] -/
theorem n74_m_thm124_G {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    Tendsto (fun ρ : ℝ ↦ n74_d_G ε (n74_d_p (n74_d_xr ρ)) * n74_d_eC (n74_d_xr ρ))
      (𝓝[>] 0) (𝓝 (n74_d_A ε)) := by
  have hpi := Real.pi_pos
  have hκ := n74_d_κ_pos
  have hεn : ‖ε‖ = 1 := by rcases hε with rfl | rfl <;> simp
  have hε1 : ‖ε‖ ≤ 1 := hεn.le
  have hε₁ : 0 < Real.arctan (1 / 2) := Real.arctan_pos.2 (by norm_num)
  obtain ⟨Ca, ρa, hCa, hρa, ha⟩ := n74_m_a_le hε₁
  set C := n74_k_C n74_k_z
  set w : ℝ := 1 / √2
  have hw0 : 0 < w := by positivity
  have hw1 : w < 1 := by
    rw [div_lt_one (by positivity), Real.lt_sqrt (by norm_num)]; norm_num
  have hw2 : (1 / 2 : ℝ) ≤ w := by
    rw [le_div_iff₀ (by positivity)]
    have : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  set κ' := (1 - w)⁻¹
  have hκ' : 0 < κ' := inv_pos.2 (by linarith)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  set K := 2 * n74_d_κ + Ca * κ' + 1
  have hK : 0 < K := by positivity
  obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < η / (4 * K)) hw1
  have hRw : 0 ≤ w ^ R := by positivity
  have hhalf : (1 / 2 : ℝ) ^ R ≤ w ^ R := pow_le_pow_left₀ (by norm_num) hw2 R
  obtain ⟨δ₁, hδ₁, hhead⟩ := Metric.tendsto_nhdsWithin_nhds.1 (n74_m_head_tendsto ε R) (η / 4)
    (by positivity)
  obtain ⟨δ₂, hδ₂, hbulk⟩ := n74_m_bulk_small C (by positivity : 0 < η / 4)
  set δ := min (min δ₁ δ₂) (min ρa (Real.exp (-1) / (2 * π)))
  refine ⟨δ, by positivity, fun ρ hρ hρd ↦ ?_⟩
  have hρ0 : 0 < ρ := hρ
  rw [Real.dist_eq, sub_zero, abs_of_pos hρ0] at hρd
  have hρ1 : ρ < δ₁ := hρd.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hρ2 : ρ < δ₂ := hρd.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hρ3 : ρ < ρa := hρd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρ4 : ρ < Real.exp (-1) / (2 * π) := hρd.trans_le ((min_le_right _ _).trans
    (min_le_right _ _))
  set x := n74_d_xr ρ with hxdef
  set h := 2 * π * ρ with hh
  have hh0 : 0 < h := by positivity
  have hh1 : h ≤ Real.exp (-1) := by
    rw [lt_div_iff₀ (by positivity)] at hρ4; rw [hh]; linarith
  have hh1' : h ≤ 1 := hh1.trans (by
    rw [Real.exp_le_one_iff]; norm_num)
  have hx0 : x ≠ 0 := n74_d_xr_ne hρ0
  have hxn : ‖x‖ = ρ := n74_m_norm_xr hρ0
  have harg : arg x = Real.arctan (1 / 2) := n74_m_arg_xr hρ0
  have htn : ‖n74_d_t x‖ = h := by rw [n74_d_t_norm, hxn]
  obtain ⟨hre, him⟩ := n74_m_xr_re_im hρ0
  set p := n74_d_p x
  have hp : ‖p‖ < 1 := by
    rw [n74_m_p_norm_xr, Real.exp_lt_one_iff, neg_lt_zero]
    have := n74_k_s_pos; positivity
  have hp0 : p ≠ 0 := by
    rw [← norm_pos_iff, n74_m_p_norm_xr]; exact Real.exp_pos _
  set u : ℕ → ℂ := fun r ↦ ε ^ r * n74_d_c p r * n74_d_a p (-(r : ℤ) - 1)
  -- summability of the rows
  have hS := n74_d_TD_summable hε1 hp
  have hrow : ∀ r : ℕ, HasSum (fun n : ℕ ↦ n74_d_TD ε p (r, n)) (u r) := by
    intro r
    simp only [u, n74_d_a]
    have := (hasSum_cω hp (p ^ ((-(r : ℤ) - 1) + 1))).mul_left (ε ^ r * n74_d_c p r)
    refine this.congr_fun fun n ↦ ?_
    exact (n74_d_TD_eq hp0 hp r n).symm
  have hu : Summable u := (hS.hasSum.prod_fiberwise hrow).summable
  have hG : n74_d_G ε p = (∑ r ∈ range R, u r) + ∑' r : ℕ, u (r + R) := by
    rw [n74_d_G]; exact (hu.sum_add_tsum_nat_add R).symm
  -- the bound on each tail term
  set q := Real.exp (-(0.0004 * h))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by rw [Real.exp_lt_one_iff]; nlinarith
  set E := Real.exp (2 * C * Real.log (1 / h)) * Real.exp (0.8856 / h)
  have hE : 0 ≤ E := by positivity
  set F := ‖n74_d_fC x‖
  have hF : 0 ≤ F := norm_nonneg _
  have hterm : ∀ r : ℕ, ‖u (r + R)‖ ≤ Ca * F * w ^ R * w ^ r + E * (1 - q)⁻¹ * q ^ r := by
    intro r
    have hq' : 0 ≤ E * (1 - q)⁻¹ * q ^ r := by
      have : 0 < 1 - q := by linarith
      positivity
    have hcw : 0 ≤ Ca * F * w ^ R * w ^ r := by positivity
    by_cases hmid : ((r + R : ℕ) : ℝ) * h ≤ 0.4
    · have hc := n74_m_c_le him hre (by rw [hxn]; exact hh1') (r := r + R) (by rw [hxn]; exact hmid)
      have hab := (ha x hx0 harg.ge harg.le (by rw [hxn]; exact hρ3.le) (r + R)
        (by rw [htn]; exact hmid))
      simp only [u]
      rw [norm_mul, norm_mul, norm_pow, hεn, one_pow, one_mul]
      have : ‖n74_d_c p (r + R)‖ * ‖n74_d_a p (-((r + R : ℕ) : ℤ) - 1)‖ ≤
          w ^ (r + R) * (Ca * F) := mul_le_mul hc hab (norm_nonneg _) (by positivity)
      rw [pow_add] at this
      nlinarith
    · push Not at hmid
      have hb := n74_m_row_le hρ0 hh1 hεn hmid.le
      simp only [u]
      have : ‖ε ^ (r + R) * n74_d_c p (r + R) * n74_d_a p (-((r + R : ℕ) : ℤ) - 1)‖ ≤
          E * (1 - q)⁻¹ * q ^ r := by
        refine hb.trans ?_
        have hqR : q ^ (r + R) ≤ q ^ r := pow_le_pow_of_le_one hq0 hq1.le (by omega)
        have : 0 ≤ (1 - q)⁻¹ := inv_nonneg.2 (by linarith)
        calc E * q ^ (r + R) * (1 - q)⁻¹ ≤ E * q ^ r * (1 - q)⁻¹ := by gcongr
          _ = _ := by ring
      linarith
  have hgsum : HasSum (fun r : ℕ ↦ Ca * F * w ^ R * w ^ r + E * (1 - q)⁻¹ * q ^ r)
      (Ca * F * w ^ R * κ' + E * (1 - q)⁻¹ * (1 - q)⁻¹) :=
    ((hasSum_geometric_of_lt_one hw0.le hw1).mul_left _).add
      ((hasSum_geometric_of_lt_one hq0 hq1).mul_left _)
  have htail := ((summable_nat_add_iff R).2 hu).hasSum.norm_le_of_bounded hgsum hterm
  -- assemble
  have hfe : F * ‖n74_d_eC x‖ = 1 := by
    rw [← norm_mul, n74_m_fC_eC, norm_one]
  have heC := n74_m_eC_le hρ0
  have heC0 : 0 ≤ ‖n74_d_eC x‖ := norm_nonneg _
  have hbulk' := hbulk ρ hρ0 hρ2
  have hB : E * (1 - q)⁻¹ * (1 - q)⁻¹ * ‖n74_d_eC x‖ < η / 4 := by
    refine lt_of_le_of_lt ?_ hbulk'
    have e : Real.exp (0.8856 / h) * Real.exp (-(0.9033 / h)) = Real.exp (-(0.0177 / h)) := by
      rw [← Real.exp_add]; congr 1; field_simp; norm_num
    have hqq : 0 ≤ (1 - q)⁻¹ := inv_nonneg.2 (by linarith)
    calc E * (1 - q)⁻¹ * (1 - q)⁻¹ * ‖n74_d_eC x‖
        ≤ E * (1 - q)⁻¹ * (1 - q)⁻¹ * Real.exp (-(0.9033 / h)) := by gcongr
      _ = _ := by rw [← e]; ring
  have hhd := hhead hρ (by rw [Real.dist_eq, sub_zero, abs_of_pos hρ0]; exact hρ1)
  rw [dist_eq_norm] at hhd ⊢
  have hAR := n74_m_AR_sub hε R
  rw [hG]
  have e : ((∑ r ∈ range R, u r) + ∑' r : ℕ, u (r + R)) * n74_d_eC x - n74_d_A ε =
      ((∑ r ∈ range R, u r) * n74_d_eC x - n74_m_AR ε R) - (n74_d_A ε - n74_m_AR ε R) +
        (∑' r : ℕ, u (r + R)) * n74_d_eC x := by ring
  rw [e]
  have hT : ‖(∑' r : ℕ, u (r + R)) * n74_d_eC x‖ ≤
      Ca * w ^ R * κ' + E * (1 - q)⁻¹ * (1 - q)⁻¹ * ‖n74_d_eC x‖ := by
    rw [norm_mul]
    calc _ ≤ (Ca * F * w ^ R * κ' + E * (1 - q)⁻¹ * (1 - q)⁻¹) * ‖n74_d_eC x‖ := by gcongr
      _ = Ca * w ^ R * κ' * (F * ‖n74_d_eC x‖) +
          E * (1 - q)⁻¹ * (1 - q)⁻¹ * ‖n74_d_eC x‖ := by ring
      _ = _ := by rw [hfe, mul_one]
  have h1 := norm_add_le (((∑ r ∈ range R, u r) * n74_d_eC x - n74_m_AR ε R) -
    (n74_d_A ε - n74_m_AR ε R)) ((∑' r : ℕ, u (r + R)) * n74_d_eC x)
  have h2 := norm_sub_le ((∑ r ∈ range R, u r) * n74_d_eC x - n74_m_AR ε R)
    (n74_d_A ε - n74_m_AR ε R)
  have hRK : 2 * n74_d_κ * w ^ R + Ca * w ^ R * κ' ≤ η / 4 := by
    rw [show 2 * n74_d_κ * w ^ R + Ca * w ^ R * κ' = (2 * n74_d_κ + Ca * κ') * w ^ R by ring]
    have : (2 * n74_d_κ + Ca * κ') * w ^ R ≤ K * w ^ R := by
      gcongr; linarith
    have h4 : K * w ^ R < K * (η / (4 * K)) := mul_lt_mul_of_pos_left hR hK
    have h5 : K * (η / (4 * K)) = η / 4 := by field_simp
    linarith
  have hAR' : ‖n74_d_A ε - n74_m_AR ε R‖ ≤ 2 * n74_d_κ * w ^ R :=
    hAR.trans (by gcongr)
  linarith

end MockTheta.N74
