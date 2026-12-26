module

public import MockTheta.N77K9GHead
public import MockTheta.N77K9NT124
public import MockTheta.N77GT124
import Mathlib.Tactic

/-!
# v116 Observation M23 (b), (c) on the ray `α = 3/2`, given a bound for the band rows

A copy of `MockTheta.N77A9GT124` for the ray `x = ρe^{iε}`, `ε = π/2 − 3/2` (`n77_k9_xr`;
`α = 3/2`, `σ = −1` in the notation of v116), with `h = 2πρ = |t|`. On this ray the bound by
absolute values of v121 fails for the rows `3.3 < rh < 5` (there `sup Λ = 1.2348` at `a = 4`,
above `Cl₂·cos ε = 1.0124`; the rows are small only by cancellation in the inner sum
`a_{−r−1} = ω₀(p^{−r})`). The band rows enter as the hypothesis `n77_k9_g_band`:
`|c_r·a_{−r−1}| ≤ e^{0.98/h}` for `3.3 ≤ rh ≤ 5` and small `ρ` (numerically the rows have size
`e^{0.75/h}` to `e^{0.80/h}` at `h = 0.04`, `0.1`).

* `n77_k9_g_thm124_G_O`: given the band bound, `|G(ε)·exp(i·Cl₂/t) − 𝔄_ε| ≤ K·|t|` for small
  `ρ` (the head by `n77_k9_g_head`, the middle by Lemma P102 (ii), the bulk off the band by (I) off
  the band, `n77_k9_k_P103_I`);
* `n77_k9_g_thm124_O`: the same for `G′(ε)` (with `n77_k9_n_diff_le`, needing no hypothesis);
* `n77_k9_g_M23bc`: Observation M23 (b), (c) on this ray with the measured `O(t)`, given the band
  bound.
-/

@[expose] public section

open Complex Filter Topology Finset
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N74 MockTheta.V118C MockTheta.V189

/-- `(1/√2)^R ≤ 200·h` when `0.01 < (R + 1)·h`. -/
lemma n77_k9_g_wR {h : ℝ} (hh : 0 < h) {R : ℕ} (hR : 0.01 < (R + 1) * h) :
    (1 / √2 : ℝ) ^ R ≤ 200 * h := by
  set w : ℝ := 1 / √2
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 := by
    rw [div_le_one (by positivity)]; exact Real.one_le_sqrt.2 (by norm_num)
  have hw2 : w ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  set k := R / 2
  have hk : 2 * k ≤ R := Nat.mul_div_le R 2
  have hk2 : R + 1 ≤ 2 * (k + 1) := by omega
  have h1 : w ^ R ≤ w ^ (2 * k) := pow_le_pow_of_le_one hw0 hw1 hk
  have h2 : w ^ (2 * k) = (1 / 2) ^ k := by rw [pow_mul, hw2]
  have h3 : ((k : ℝ) + 1) ≤ 2 ^ k := by
    have := Nat.lt_two_pow_self (n := k)
    exact_mod_cast this
  have h4 : (1 / 2 : ℝ) ^ k ≤ 1 / ((k : ℝ) + 1) := by
    rw [one_div_pow]; exact one_div_le_one_div_of_le (by positivity) h3
  have h5 : ((R : ℝ) + 1) ≤ 2 * ((k : ℝ) + 1) := by exact_mod_cast hk2
  have h6 : 1 / ((k : ℝ) + 1) ≤ 200 * h := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

/-- The bulk bound `h^{−2C}·e^{−g/h}·(1 − e^{−γh})^{−2}` (`n77_k9_m_bulk_small`) is at most
`h = 2πρ` for small `ρ`. -/
lemma n77_k9_g_bulk_le (C : ℝ) {g γ : ℝ} (hg : 0 < g) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ δ > 0, ∀ ρ : ℝ, 0 < ρ → ρ < δ →
    Real.exp (2 * C * Real.log (1 / (2 * π * ρ))) * Real.exp (-(g / (2 * π * ρ))) *
      ((1 - Real.exp (-(γ * (2 * π * ρ))))⁻¹) ^ 2 ≤ 2 * π * ρ := by
  obtain ⟨δ, hδ, h⟩ := n77_k9_m_bulk_small (C + 1 / 2) hg hγ0 hγ1 one_pos
  refine ⟨δ, hδ, fun ρ hρ hρδ ↦ ?_⟩
  have hpi := Real.pi_pos
  have hh : 0 < 2 * π * ρ := by positivity
  have hb := h ρ hρ hρδ
  have e : Real.exp (2 * (C + 1 / 2) * Real.log (1 / (2 * π * ρ))) =
      Real.exp (2 * C * Real.log (1 / (2 * π * ρ))) * (1 / (2 * π * ρ)) := by
    rw [show 2 * (C + 1 / 2) * Real.log (1 / (2 * π * ρ)) =
      2 * C * Real.log (1 / (2 * π * ρ)) + Real.log (1 / (2 * π * ρ)) by ring, Real.exp_add,
      Real.exp_log (by positivity)]
  rw [e] at hb
  set X := Real.exp (2 * C * Real.log (1 / (2 * π * ρ))) * Real.exp (-(g / (2 * π * ρ))) *
      ((1 - Real.exp (-(γ * (2 * π * ρ))))⁻¹) ^ 2
  have : X * (1 / (2 * π * ρ)) < 1 := by
    have e2 : X * (1 / (2 * π * ρ)) = Real.exp (2 * C * Real.log (1 / (2 * π * ρ))) *
        (1 / (2 * π * ρ)) * Real.exp (-(g / (2 * π * ρ))) *
        ((1 - Real.exp (-(γ * (2 * π * ρ))))⁻¹) ^ 2 := by simp only [X]; ring
    rw [e2]; exact hb
  rw [mul_one_div, div_lt_one hh] at this
  exact this.le

/-- The bound for the rows in the band `3.3 ≤ rh ≤ 5` that the proof needs on the ray `α = 3/2`:
`|c_r·a_{−r−1}| ≤ e^{0.98/h}` (`h = 2πρ`) for all small `ρ`. Not proved here. -/
def n77_k9_g_band : Prop :=
  ∃ ρ₀ > 0, ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ∀ r : ℕ, 3.3 ≤ r * (2 * π * ρ) → r * (2 * π * ρ) ≤ 5 →
    ‖n74_d_c (n74_d_p (n77_k9_xr ρ)) r * n74_d_a (n74_d_p (n77_k9_xr ρ)) (-(r : ℤ) - 1)‖ ≤
      Real.exp (0.98 / (2 * π * ρ))

-- a long proof (that of `N74.n77_k9_m_thm124_G` with a head length depending on `h`)
set_option maxHeartbeats 1000000 in
/-- **v121 Theorem 124 for `G` with `O(|t|)`, given the band bound**: on the ray
`arg x = π/2 − 3/2`, for `ε = ±1`, if `n77_k9_g_band` holds, then
`|G(ε)·exp(i·Cl₂/t) − 𝔄_ε| ≤ K·|t|` (`|t| = 2πρ`) for `0 < ρ < δ`. -/
theorem n77_k9_g_thm124_G_O (hband : n77_k9_g_band) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    ∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < δ →
    ‖n74_d_G ε (n74_d_p (n77_k9_xr ρ)) * n74_d_eC (n77_k9_xr ρ) - n74_d_A ε‖ ≤ K * (2 * π * ρ) := by
  have hpi := Real.pi_pos
  have hκ := n74_d_κ_pos
  have hεn : ‖ε‖ = 1 := by rcases hε with rfl | rfl <;> simp
  have hε1 : ‖ε‖ ≤ 1 := hεn.le
  have hε₁ : 0 < n77_k9_eps := n77_k9_eps_pos
  obtain ⟨Ca, ρa, hCa, hρa, ha⟩ := n74_m_a_le hε₁
  obtain ⟨Kh, ρ₁, hKh, hρ₁, hhead⟩ := n77_k9_g_head hεn
  set C := n74_k_C n77_k9_k_z
  obtain ⟨δ₂, hδ₂, hbulk⟩ := n77_k9_g_bulk_le C (g := 0.0269) (γ := 0.000001) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨δ₃, hδ₃, hbulk0⟩ := n77_k9_g_bulk_le 0 (g := 0.0269) (γ := 0.000001) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨ρ₀, hρ₀, hb0⟩ := hband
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
  refine ⟨Kh + 400 * n74_d_κ + 200 * Ca * κ' + 3,
    min (min (min ρa ρ₁) (min δ₃ ρ₀)) (min δ₂ (min (Real.exp (-1) / (2 * π)) (0.003 / (2 * π)))),
    by positivity, by positivity, fun ρ hρ0 hρd' ↦ ?_⟩
  have hρd : ρ < min (min ρa ρ₁) (min δ₂ (min (Real.exp (-1) / (2 * π)) (0.003 / (2 * π)))) :=
    lt_min (hρd'.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (hρd'.trans_le (min_le_right _ _))
  have hρ6 : ρ < δ₃ := hρd'.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have hρ7 : ρ < ρ₀ := hρd'.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _)))
  have hρ3 : ρ < ρa := hρd.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hρ1 : ρ < ρ₁ := hρd.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hρ2 : ρ < δ₂ := hρd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρ4 : ρ < Real.exp (-1) / (2 * π) := hρd.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hρ5 : ρ < 0.003 / (2 * π) := hρd.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  set x := n77_k9_xr ρ with hxdef
  set h := 2 * π * ρ with hh
  have hh0 : 0 < h := by positivity
  have hh1 : h ≤ Real.exp (-1) := by
    rw [lt_div_iff₀ (by positivity)] at hρ4; rw [hh]; linarith
  have hh3 : h ≤ 0.003 := by
    rw [lt_div_iff₀ (by positivity)] at hρ5; rw [hh]; linarith
  have hh1' : h ≤ 1 := by linarith
  have hx0 : x ≠ 0 := n77_k9_xr_ne hρ0
  have hxn : ‖x‖ = ρ := n77_k9_m_norm_xr hρ0
  have harg : arg x = n77_k9_eps := n77_k9_m_arg_xr hρ0
  have htn : ‖n74_d_t x‖ = h := by rw [n74_d_t_norm, hxn]
  obtain ⟨hre, him⟩ := n77_k9_m_xr_re_im hρ0
  set p := n74_d_p x
  have hp : ‖p‖ < 1 := n77_k9_g_p_xr hρ0
  have hp0 : p ≠ 0 := n77_k9_g_p_ne _
  -- the length of the head
  set R : ℕ := ⌊0.01 / h⌋₊ with hRdef
  have hR1 : (R : ℝ) ≤ 0.01 / h := Nat.floor_le (by positivity)
  have hR2 : 0.01 / h < (R : ℝ) + 1 := Nat.lt_floor_add_one _
  have hRh : (R : ℝ) * h ≤ 0.01 := by rwa [le_div_iff₀ hh0] at hR1
  have hRh2 : 0.01 < ((R : ℝ) + 1) * h := by rwa [div_lt_iff₀ hh0] at hR2
  have hwR : w ^ R ≤ 200 * h := n77_k9_g_wR hh0 hRh2
  have hhalfR : (1 / 2 : ℝ) ^ R ≤ w ^ R := pow_le_pow_left₀ (by norm_num) hw2 R
  set u : ℕ → ℂ := fun r ↦ ε ^ r * n74_d_c p r * n74_d_a p (-(r : ℤ) - 1)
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
  -- the tail
  set q := Real.exp (-(0.000001 * h))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by rw [Real.exp_lt_one_iff]; nlinarith
  have hqi : 1 ≤ (1 - q)⁻¹ := by rw [one_le_inv₀ (by linarith)]; linarith
  set E := Real.exp (2 * C * Real.log (1 / h)) * Real.exp (0.98 / h)
  have hE : 0 ≤ E := by positivity
  set Eb := Real.exp (0.98 / h)
  have hEb : 0 ≤ Eb := by positivity
  set F := ‖n74_d_fC x‖
  have hF : 0 ≤ F := norm_nonneg _
  have hterm : ∀ r : ℕ, ‖u (r + R)‖ ≤
      Ca * F * w ^ R * w ^ r + (E + 2 * Eb) * (1 - q)⁻¹ * q ^ r := by
    intro r
    have hq' : 0 ≤ E * (1 - q)⁻¹ * q ^ r := by
      have : 0 < 1 - q := by linarith
      positivity
    have hq'' : 0 ≤ 2 * Eb * (1 - q)⁻¹ * q ^ r := by
      have : 0 < 1 - q := by linarith
      positivity
    have hsplit : (E + 2 * Eb) * (1 - q)⁻¹ * q ^ r =
        E * (1 - q)⁻¹ * q ^ r + 2 * Eb * (1 - q)⁻¹ * q ^ r := by ring
    rw [hsplit]
    have hcw : 0 ≤ Ca * F * w ^ R * w ^ r := by positivity
    by_cases hmid : ((r + R : ℕ) : ℝ) * h ≤ 0.4
    · have hc := n74_m_c_le him hre (by rw [hxn]; exact hh1') (r := r + R)
        (by rw [hxn]; exact hmid)
      have hab := (ha x hx0 harg.ge (harg.le.trans n77_k9_eps_le) (by rw [hxn]; exact hρ3.le) (r +
          R)
        (by rw [htn]; exact hmid))
      simp only [u]
      rw [norm_mul, norm_mul, norm_pow, hεn, one_pow, one_mul]
      have : ‖n74_d_c p (r + R)‖ * ‖n74_d_a p (-((r + R : ℕ) : ℤ) - 1)‖ ≤
          w ^ (r + R) * (Ca * F) := mul_le_mul hc hab (norm_nonneg _) (by positivity)
      rw [pow_add] at this
      nlinarith
    · push Not at hmid
      by_cases hin : 3.3 < ((r + R : ℕ) : ℝ) * h ∧ ((r + R : ℕ) : ℝ) * h < 5
      · -- a row in the band: the hypothesis
        have hb : ‖n74_d_c p (r + R) * n74_d_a p (-((r + R : ℕ) : ℤ) - 1)‖ ≤ Eb :=
          hb0 ρ hρ0 hρ7 (r + R) hin.1.le hin.2.le
        simp only [u]
        rw [norm_mul, norm_mul, norm_pow, hεn, one_pow, one_mul, ← norm_mul]
        have hqr : 1 / 2 ≤ q ^ r := by
          rw [← Real.exp_nat_mul]
          have h5 : (r : ℝ) * h ≤ 5 := by
            have : (r : ℝ) ≤ ((r + R : ℕ) : ℝ) := by push_cast; linarith [R.cast_nonneg (α := ℝ)]
            nlinarith
          have := Real.add_one_le_exp (r * -(0.000001 * h))
          nlinarith
        have : Eb ≤ 2 * Eb * (1 - q)⁻¹ * q ^ r := by
          have h2 : Eb ≤ 2 * Eb * q ^ r := by nlinarith
          calc Eb ≤ 2 * Eb * q ^ r := h2
            _ = 2 * Eb * 1 * q ^ r := by ring
            _ ≤ 2 * Eb * (1 - q)⁻¹ * q ^ r := by gcongr
        linarith
      · have hband : ((r + R : ℕ) : ℝ) * h ≤ 3.3 ∨ 5 ≤ ((r + R : ℕ) : ℝ) * h := by
          by_contra hc; push Not at hc; exact hin hc
        have hb := n77_k9_m_row_le hρ0 hh1 hεn hmid.le hband
        simp only [u]
        have : ‖ε ^ (r + R) * n74_d_c p (r + R) * n74_d_a p (-((r + R : ℕ) : ℤ) - 1)‖ ≤
            E * (1 - q)⁻¹ * q ^ r := by
          refine hb.trans ?_
          have hqR : q ^ (r + R) ≤ q ^ r := pow_le_pow_of_le_one hq0 hq1.le (by omega)
          have : 0 ≤ (1 - q)⁻¹ := inv_nonneg.2 (by linarith)
          calc E * q ^ (r + R) * (1 - q)⁻¹ ≤ E * q ^ r * (1 - q)⁻¹ := by gcongr
            _ = _ := by ring
        linarith
  have hgsum : HasSum (fun r : ℕ ↦ Ca * F * w ^ R * w ^ r + (E + 2 * Eb) * (1 - q)⁻¹ * q ^ r)
      (Ca * F * w ^ R * κ' + (E + 2 * Eb) * (1 - q)⁻¹ * (1 - q)⁻¹) :=
    ((hasSum_geometric_of_lt_one hw0.le hw1).mul_left _).add
      ((hasSum_geometric_of_lt_one hq0 hq1).mul_left _)
  have htail := ((summable_nat_add_iff R).2 hu).hasSum.norm_le_of_bounded hgsum hterm
  have hfe : F * ‖n74_d_eC x‖ = 1 := by
    rw [← norm_mul, n77_k9_m_fC_eC, norm_one]
  have heC := n77_k9_m_eC_le hρ0
  have heC0 : 0 ≤ ‖n74_d_eC x‖ := norm_nonneg _
  have e0 : Real.exp (0.98 / h) * Real.exp (-(1.0069 / h)) = Real.exp (-(0.0269 / h)) := by
    rw [← Real.exp_add]; congr 1; field_simp; norm_num
  have hqq : 0 ≤ (1 - q)⁻¹ := inv_nonneg.2 (by linarith)
  have hB1 : E * (1 - q)⁻¹ * (1 - q)⁻¹ * ‖n74_d_eC x‖ ≤ h := by
    refine le_trans ?_ (hbulk ρ hρ0 hρ2)
    calc E * (1 - q)⁻¹ * (1 - q)⁻¹ * ‖n74_d_eC x‖
        ≤ E * (1 - q)⁻¹ * (1 - q)⁻¹ * Real.exp (-(1.0069 / h)) := by gcongr
      _ = _ := by rw [← e0]; ring
  have hB2 : Eb * (1 - q)⁻¹ * (1 - q)⁻¹ * ‖n74_d_eC x‖ ≤ h := by
    refine le_trans ?_ (hbulk0 ρ hρ0 hρ6)
    rw [mul_zero, zero_mul, Real.exp_zero, one_mul]
    calc Eb * (1 - q)⁻¹ * (1 - q)⁻¹ * ‖n74_d_eC x‖
        ≤ Eb * (1 - q)⁻¹ * (1 - q)⁻¹ * Real.exp (-(1.0069 / h)) := by gcongr
      _ = _ := by rw [← e0]; ring
  have hB : (E + 2 * Eb) * (1 - q)⁻¹ * (1 - q)⁻¹ * ‖n74_d_eC x‖ ≤ 3 * h := by
    have e : (E + 2 * Eb) * (1 - q)⁻¹ * (1 - q)⁻¹ * ‖n74_d_eC x‖ =
        E * (1 - q)⁻¹ * (1 - q)⁻¹ * ‖n74_d_eC x‖ +
          2 * (Eb * (1 - q)⁻¹ * (1 - q)⁻¹ * ‖n74_d_eC x‖) := by ring
    rw [e]; linarith
  -- the head
  have hhd := hhead ρ hρ0 hρ1.le R (by nlinarith)
  have hAR := n77_k9_m_AR_sub hε R
  rw [hG]
  have e : ((∑ r ∈ range R, u r) + ∑' r : ℕ, u (r + R)) * n74_d_eC x - n74_d_A ε =
      ((∑ r ∈ range R, u r) * n74_d_eC x - n77_k9_m_AR ε R) - (n74_d_A ε - n77_k9_m_AR ε R) +
        (∑' r : ℕ, u (r + R)) * n74_d_eC x := by ring
  rw [e]
  have hT : ‖(∑' r : ℕ, u (r + R)) * n74_d_eC x‖ ≤
      Ca * w ^ R * κ' + (E + 2 * Eb) * (1 - q)⁻¹ * (1 - q)⁻¹ * ‖n74_d_eC x‖ := by
    rw [norm_mul]
    calc _ ≤ (Ca * F * w ^ R * κ' + (E + 2 * Eb) * (1 - q)⁻¹ * (1 - q)⁻¹) * ‖n74_d_eC x‖ := by
          gcongr
      _ = Ca * w ^ R * κ' * (F * ‖n74_d_eC x‖) +
          (E + 2 * Eb) * (1 - q)⁻¹ * (1 - q)⁻¹ * ‖n74_d_eC x‖ := by ring
      _ = _ := by rw [hfe, mul_one]
  have h1 := norm_add_le (((∑ r ∈ range R, u r) * n74_d_eC x - n77_k9_m_AR ε R) -
    (n74_d_A ε - n77_k9_m_AR ε R)) ((∑' r : ℕ, u (r + R)) * n74_d_eC x)
  have h2 := norm_sub_le ((∑ r ∈ range R, u r) * n74_d_eC x - n77_k9_m_AR ε R)
    (n74_d_A ε - n77_k9_m_AR ε R)
  have hAR' : ‖n74_d_A ε - n77_k9_m_AR ε R‖ ≤ 2 * n74_d_κ * (200 * h) :=
    hAR.trans (by gcongr; linarith)
  have hCw : Ca * w ^ R * κ' ≤ Ca * (200 * h) * κ' := by gcongr
  have hfin : Kh * h + 2 * n74_d_κ * (200 * h) + (Ca * (200 * h) * κ' + 3 * h) =
      (Kh + 400 * n74_d_κ + 200 * Ca * κ' + 3) * h := by ring
  linarith

/-- **v121 Theorem 124 with `O(|t|)`, given the band bound**: on the ray `arg x = π/2 − 3/2`,
for `ε = ±1`, if `n77_k9_g_band` holds, then `|G(ε)·exp(i·Cl₂/t) − 𝔄_ε| ≤ K·|t|` and
`|G′(ε)·exp(i·Cl₂/t) − 𝔄_ε| ≤ K·|t|` for `0 < ρ < δ`. -/
theorem n77_k9_g_thm124_O (hband : n77_k9_g_band) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    ∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < δ →
    ‖n74_d_G ε (n74_d_p (n77_k9_xr ρ)) * n74_d_eC (n77_k9_xr ρ) - n74_d_A ε‖ ≤
      K * (2 * π * ρ) ∧
    ‖n74_d_Gp ε (n74_d_p (n77_k9_xr ρ)) * n74_d_eC (n77_k9_xr ρ) - n74_d_A ε‖ ≤
      K * (2 * π * ρ) := by
  have hpi := Real.pi_pos
  obtain ⟨K, δ, hK, hδ, h⟩ := n77_k9_g_thm124_G_O hband hε
  obtain ⟨δ₂, hδ₂, hb⟩ := n77_k9_g_bulk_le (7 / 2 * n74_k_C n77_k9_k_z) (g := 0.007)
    (γ := 0.0001) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨K + 8, min δ (min δ₂ (Real.exp (-1) / (2 * π))), by positivity, by positivity,
    fun ρ hρ hρd ↦ ?_⟩
  have h1 := h ρ hρ (hρd.trans_le (min_le_left _ _))
  have hρ4 : ρ < Real.exp (-1) / (2 * π) :=
    hρd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hh1 : 2 * π * ρ ≤ Real.exp (-1) := by
    rw [lt_div_iff₀ (by positivity)] at hρ4; linarith
  have hd := (n77_k9_n_diff_le hρ hh1 hε).trans
    (mul_le_mul_of_nonneg_left (hb ρ hρ (hρd.trans_le ((min_le_right _ _).trans
      (min_le_left _ _)))) (by norm_num))
  have hh0 : 0 ≤ 2 * π * ρ := by positivity
  refine ⟨h1.trans (by nlinarith), ?_⟩
  set G := n74_d_G ε (n74_d_p (n77_k9_xr ρ))
  set Gp := n74_d_Gp ε (n74_d_p (n77_k9_xr ρ))
  set eC := n74_d_eC (n77_k9_xr ρ)
  have e : Gp * eC - n74_d_A ε = (G * eC - n74_d_A ε) - (G - Gp) * eC := by ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  nlinarith

/-- **v116 Observation M23 (b), (c) on the ray `α = 1.5`, given the band bound.** On the ray
`x = ρe^{iε}`, `ε = π/2 − 3/2` (`α = 3/2`, `σ = −1`), if the band rows satisfy
`|c_r·a_{−r−1}| ≤ e^{0.98/h}` for `3.3 ≤ rh ≤ 5` and small `ρ` (`n77_k9_g_band`), then for
`ε = ±1` there are `K`, `δ` with, for `0 < ρ < δ`,
`|G′(ε)/(𝔄_ε·(1 + p₀)/2·exp(−i·Cl₂/T)) − 1| ≤ K·|t|` and
`|G(ε)/(𝔄_ε·exp(−i·Cl₂/T)) − 1| ≤ K·|t|` (`|t| = 2πρ`).

Scope: the form of `N77.n77_a9_M23bc` (`T = t = −2πix`, `p₀ = e^{πix}`, `G`, `G′`, `𝔄_ε` as in
`N74.n74_n_M23bc`; the measured order `O(t)` of the error is proved in place of the numerical
tables at `r = 0.01, 0.005, 0.0025`), but conditional: the proof of Theorem 124 of v121 is redone
on this ray with (I) off the band `3.3 < a < 5` and (I′) there (`n77_k9_k_P103_I`: `Λ ≤ 0.98 −
10⁻⁶(a² + b²)`; `J₁ ≤ 0.5`, `J₂ ≤ 1.465`, checked by the kernel), and the rows in the band, where
the bound by absolute values fails (`sup Λ = 1.2348 > Cl₂·sin 1.5 = 1.0124`), are the hypothesis
`n77_k9_g_band`, which is not proved (numerically it holds with the rows of size `e^{0.8/h}`).
[formalises: v116 Observation M23 (b and c on the ray α = 1.5, given the band bound)] -/
theorem n77_k9_g_M23bc (hband : n77_k9_g_band) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    ∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < δ →
    ‖n74_d_Gp ε (n74_d_p (n77_k9_xr ρ)) /
      (n74_d_A ε * ((1 + cexp (π * I * n77_k9_xr ρ)) / 2) * n74_d_fC (n77_k9_xr ρ)) - 1‖ ≤
      K * (2 * π * ρ) ∧
    ‖n74_d_G ε (n74_d_p (n77_k9_xr ρ)) / (n74_d_A ε * n74_d_fC (n77_k9_xr ρ)) - 1‖ ≤
      K * (2 * π * ρ) := by
  have hpi := Real.pi_pos
  obtain ⟨K, δ, hK, hδ, h⟩ := n77_k9_g_thm124_O hband hε
  have hA := n74_d_A_ne hε
  have hAn : 0 < ‖n74_d_A ε‖ := norm_pos_iff.2 hA
  set a := ‖n74_d_A ε‖
  refine ⟨2 * (K + a) / a, min δ (1 / (2 * π)), by positivity, by positivity,
    fun ρ hρ hρd ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h ρ hρ (hρd.trans_le (min_le_left _ _))
  have hρ1 : ρ < 1 / (2 * π) := hρd.trans_le (min_le_right _ _)
  have hh1 : 2 * π * ρ ≤ 1 := by rw [lt_div_iff₀ (by positivity)] at hρ1; linarith
  set x := n77_k9_xr ρ
  set h := 2 * π * ρ with hh
  have hh0 : 0 < h := by positivity
  have hxn : ‖x‖ = ρ := n77_k9_m_norm_xr hρ
  have hfe : n74_d_fC x = (n74_d_eC x)⁻¹ := by rw [n74_d_fC, n74_d_eC, Complex.exp_neg]
  have he0 : n74_d_eC x ≠ 0 := Complex.exp_ne_zero _
  -- `s = (1 + p₀)/2`, `|s − 1| ≤ h/2`
  set s := (1 + cexp (π * I * x)) / 2 with hs
  have hs1 : ‖s - 1‖ ≤ h / 2 := by
    have hz : ‖π * I * x‖ ≤ 1 := by
      rw [norm_mul, norm_mul, Complex.norm_real, norm_I, hxn, Real.norm_of_nonneg hpi.le]
      nlinarith
    have := Complex.norm_exp_sub_one_le hz
    rw [show s - 1 = (cexp (π * I * x) - 1) / 2 by rw [hs]; ring, norm_div,
      show ‖(2 : ℂ)‖ = 2 by norm_num]
    rw [norm_mul, norm_mul, Complex.norm_real, norm_I, hxn, Real.norm_of_nonneg hpi.le] at this
    linarith
  have hsn : 1 / 2 ≤ ‖s‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - s)
    rw [show (1 : ℂ) - (1 - s) = s by ring, norm_sub_rev, norm_one] at this
    linarith
  have hs0 : s ≠ 0 := by intro h0; rw [h0, norm_zero] at hsn; norm_num at hsn
  constructor
  · set Gp := n74_d_Gp ε (n74_d_p x)
    have e : Gp / (n74_d_A ε * s * n74_d_fC x) - 1 =
        ((Gp * n74_d_eC x - n74_d_A ε) - n74_d_A ε * (s - 1)) / (n74_d_A ε * s) := by
      rw [hfe]; field_simp; ring
    rw [e, norm_div, norm_mul, div_le_iff₀ (by positivity)]
    have t1 := norm_sub_le (Gp * n74_d_eC x - n74_d_A ε) (n74_d_A ε * (s - 1))
    rw [norm_mul] at t1
    have t2 : a * ‖s - 1‖ ≤ a * (h / 2) := mul_le_mul_of_nonneg_left hs1 hAn.le
    have t3 : 2 * (K + a) / a * h * (a * (1 / 2)) ≤ 2 * (K + a) / a * h * (a * ‖s‖) := by
      gcongr
    have t4 : 2 * (K + a) / a * h * (a * (1 / 2)) = (K + a) * h := by field_simp
    nlinarith
  · set G := n74_d_G ε (n74_d_p x)
    have e : G / (n74_d_A ε * n74_d_fC x) - 1 = (G * n74_d_eC x - n74_d_A ε) / n74_d_A ε := by
      rw [hfe]; field_simp
    rw [e, norm_div, div_le_iff₀ hAn]
    have t4 : 2 * (K + a) / a * h * a = 2 * (K + a) * h := by field_simp
    nlinarith

end MockTheta.N77
