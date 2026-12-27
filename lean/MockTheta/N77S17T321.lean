module

public import MockTheta.N77S17Head
public import MockTheta.N77S17Bulk
public import MockTheta.N77S17MidB
public import MockTheta.N77S9T320
import Mathlib.Tactic

/-!
# v281 Theorem 321 (1): `G(±1) = 𝔄_± exp(−i·Cl₂/t)(1 + O(|t|))` on `[6°, 90°)`

Notation of v121 (`MockTheta.N74DG`, `MockTheta.N74DC14`): `t = −2πix`, `h = |t| = 2π|x|`,
`p = −e^{πix}`, `G(ε) = Σ_r ε^r c_r a_{−r−1}`, `𝔄_ε`, `exp(±i·Cl₂/t)` (`n74_d_eC`, `n74_d_fC`).

`n77_s17_T321_1`: for `6° ≤ ε₀ ≤ arg x ≤ ε_max < 90°` and `ε = ±1`,
`|G(ε)·exp(i·Cl₂/t) − 𝔄_ε| ≤ K·|t|` for small `|x|`. The split is the text's: the head
`r < R = ⌊0.01/h⌋` (`n77_s17_head`; the text's `R = ⌈4 log₂(1/ρ)⌉` replaced by a length `≍ 1/h`,
which the head estimate allows), the middle `R ≤ r ≤ a₁(ε)/h` (`n77_s17_mid`) and the bulk
`r > a₁(ε)/h` (`n77_s17_row_le`, from Lemma P390).
-/

@[expose] public section

open Complex Filter Topology Finset
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N74 MockTheta.V118C MockTheta.V189

/-- `(1/√2)^R ≤ 160000·h²` when `0.01 < (R + 1)·h`. -/
lemma n77_s17_wR2 {h : ℝ} (hh : 0 < h) {R : ℕ} (hR : 0.01 < (R + 1) * h) :
    (1 / √2 : ℝ) ^ R ≤ 160000 * h ^ 2 := by
  set w : ℝ := 1 / √2
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 := by
    rw [div_le_one (by positivity)]; exact Real.one_le_sqrt.2 (by norm_num)
  set k := R / 2
  have hk : 2 * k ≤ R := Nat.mul_div_le R 2
  have hk2 : R + 1 ≤ 2 * (k + 1) := by omega
  have hk2' : ((R : ℝ) + 1) ≤ 2 * ((k : ℝ) + 1) := by exact_mod_cast hk2
  have hkR : 0.01 < ((k : ℝ) + 1) * (2 * h) := by nlinarith
  have h1 := n77_gg_wR (by positivity) hkR
  have h2 : w ^ R ≤ w ^ (2 * k) := pow_le_pow_of_le_one hw0 hw1 hk
  rw [pow_mul] at h2
  have h3 : (w ^ 2) ^ k = (w ^ k) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [h3] at h2
  have h4 : (w ^ k) ^ 2 ≤ (200 * (2 * h)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  nlinarith

/-- `h^{−1/2}·y ≤ C·h` if `y ≤ C·h²`, `0 < h ≤ 1`. -/
lemma n77_s17_isq {h y C : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hC : 0 ≤ C) (hy : y ≤ C * h ^ 2) :
    1 / √h * y ≤ C * h := by
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hs1 : √h ≤ 1 := Real.sqrt_le_one.2 hh1
  have hsq : √h ^ 2 = h := Real.sq_sqrt hh.le
  rw [one_div_mul_eq_div, div_le_iff₀ hs]
  calc y ≤ C * h ^ 2 := hy
    _ = C * h * (√h * √h) := by rw [← sq, hsq]; ring
    _ ≤ C * h * √h := by
        have : √h * √h ≤ √h := by nlinarith
        have : 0 ≤ C * h := by positivity
        nlinarith

set_option maxHeartbeats 1600000 in
-- the assembly of head, middle and bulk in one context
/-- **v281 Theorem 321 (1)**: for `π/30 ≤ ε₀`, `ε_max < π/2` and `ε = ±1` there are `K`, `r₀`
with `|G(ε)·exp(i·Cl₂/t) − 𝔄_ε| ≤ K·|t|` for `ε₀ ≤ arg x ≤ ε_max`, `0 < |x| ≤ r₀`. -/
theorem n77_s17_T321_1 {ε₀ εm : ℝ} (hε₀ : π / 30 ≤ ε₀) (hεm : εm < π / 2) {ε : ℂ}
    (hε : ε = 1 ∨ ε = -1) :
    ∃ K r₀ : ℝ, 0 ≤ K ∧ 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₀ ≤ arg x → arg x ≤ εm → ‖x‖ ≤ r₀ →
      ‖n74_d_G ε (n74_d_p x) * n74_d_eC x - n74_d_A ε‖ ≤ K * ‖n74_d_t x‖ := by
  have hpi := Real.pi_pos
  have hκ := n74_d_κ_pos
  have hεn : ‖ε‖ = 1 := by rcases hε with rfl | rfl <;> simp
  have hε1 : ‖ε‖ ≤ 1 := hεn.le
  have hε₀0 : 0 < ε₀ := lt_of_lt_of_le (by positivity) hε₀
  rcases lt_or_ge εm ε₀ with hlt | hle
  · exact ⟨0, 1, le_rfl, one_pos, fun x _ h1 h2 ↦ absurd (h1.trans h2) (not_le.2 hlt)⟩
  obtain ⟨Kh, ρ₁, hKh, hρ₁, hhead⟩ := n77_s17_head hεn hε₀0 hεm
  obtain ⟨D, δ, r₂, hD, hδ, hr₂, hmid⟩ := n77_s17_mid hε₀0 hεm
  set s₀ := Real.sin ε₀ with hs₀
  have hs₀0 : 0 < s₀ := Real.sin_pos_of_pos_of_lt_pi hε₀0 (by linarith)
  have hs₀1 : s₀ ≤ 1 := Real.sin_le_one _
  set γ := s₀ ^ 2 / 5000 with hγ
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ ≤ 1 := by rw [hγ]; nlinarith
  set C := n77_s17_C s₀
  obtain ⟨δ₂, hδ₂, hbulk⟩ := n77_k9_g_bulk_le C (g := 0.01) (by norm_num) hγ0 hγ1
  have hcm : 0 < Real.cos εm := Real.cos_pos_of_mem_Ioo ⟨by linarith, hεm⟩
  set A₁ := π / (2 * Real.cos εm) with hA₁
  have hA₁0 : 0 < A₁ := by positivity
  set q₂ := Real.exp (-(δ / (2 * A₁))) with hq₂
  have hq₂0 : 0 ≤ q₂ := (Real.exp_pos _).le
  have hq₂1 : q₂ < 1 := by
    have : 0 < δ / (2 * A₁) := by positivity
    exact Real.exp_lt_one_iff.2 (by linarith)
  set w : ℝ := 1 / √2
  have hw0 : 0 < w := by positivity
  have hw1 : w < 1 := by
    rw [div_lt_one (by positivity), Real.lt_sqrt (by norm_num)]; norm_num
  have hw2 : (1 / 2 : ℝ) ≤ w := by
    rw [le_div_iff₀ (by positivity)]
    have : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  set κw := (1 - w)⁻¹
  have hκw : 0 < κw := inv_pos.2 (by linarith)
  set κ2 := (1 - q₂)⁻¹
  have hκ2 : 0 < κ2 := inv_pos.2 (by linarith)
  refine ⟨Kh + 2 * n74_d_κ * 160000 + D * (160000 * κw + 8 / δ ^ 2 * κ2) + 1,
    min (min ρ₁ r₂) (min (δ₂ / 2) (min (Real.exp (-1) / (2 * π)) (0.003 / (2 * π)))),
    by positivity, by positivity, fun x hx0 h1 h2 hx ↦ ?_⟩
  have hx1 : ‖x‖ ≤ ρ₁ := hx.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hx2 : ‖x‖ ≤ r₂ := hx.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hx3 : ‖x‖ ≤ δ₂ / 2 := hx.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hx4 : ‖x‖ ≤ Real.exp (-1) / (2 * π) := hx.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hx5 : ‖x‖ ≤ 0.003 / (2 * π) := hx.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set h := 2 * π * ‖x‖ with hh
  have hh0 : 0 < h := by positivity
  have hh1 : h ≤ Real.exp (-1) := by
    rw [le_div_iff₀ (by positivity)] at hx4; rw [hh]; linarith
  have hh3 : h ≤ 0.003 := by
    rw [le_div_iff₀ (by positivity)] at hx5; rw [hh]; linarith
  have hh1' : h ≤ 1 := by linarith
  have htn : ‖n74_d_t x‖ = h := n74_d_t_norm x
  set ε' := arg x with hε'
  have ha0 : 0 < ε' := hε₀0.trans_le h1
  have hεπ : ε' < π / 2 := lt_of_le_of_lt h2 hεm
  have him : 0 < x.im := by
    have hs : 0 < Real.sin ε' := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith)
    rw [hε', Complex.sin_arg] at hs; exact (div_pos_iff_of_pos_right hxn).1 hs
  have hs₀s : s₀ ≤ Real.sin ε' :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hεπ.le h1
  have hcε : 0 < Real.cos ε' := Real.cos_pos_of_mem_Ioo ⟨by linarith, hεπ⟩
  have hcεm : Real.cos εm ≤ Real.cos ε' :=
    Real.cos_le_cos_of_nonneg_of_le_pi ha0.le (by linarith) h2
  have ha1A : π / (2 * Real.cos ε') ≤ A₁ :=
    div_le_div_of_nonneg_left hpi.le (by positivity) (by linarith)
  set p := n74_d_p x
  have hp : ‖p‖ < 1 := n77_s17_p_lt him
  have hp0 : p ≠ 0 := n77_gg_p_ne _
  -- the length of the head
  set R : ℕ := ⌊0.01 / h⌋₊ with hRdef
  have hR1 : (R : ℝ) ≤ 0.01 / h := Nat.floor_le (by positivity)
  have hR2 : 0.01 / h < (R : ℝ) + 1 := Nat.lt_floor_add_one _
  have hRh : (R : ℝ) * h ≤ 0.01 := by rwa [le_div_iff₀ hh0] at hR1
  have hRh2 : 0.01 < ((R : ℝ) + 1) * h := by rwa [div_lt_iff₀ hh0] at hR2
  have hwR : w ^ R ≤ 160000 * h ^ 2 := n77_s17_wR2 hh0 hRh2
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
  set q := Real.exp (-(γ * h))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by rw [Real.exp_lt_one_iff]; nlinarith
  set K₀ := Cl2 (π / 3) * Real.cos ε'
  set E := Real.exp (2 * C * Real.log (1 / h)) * Real.exp ((K₀ - 0.01) / h)
  have hE : 0 ≤ E := by positivity
  set F := ‖n74_d_fC x‖
  have hF : 0 ≤ F := norm_nonneg _
  set e2 := Real.exp (-(δ / 2 / h))
  have he2 : 0 ≤ e2 := (Real.exp_pos _).le
  set Dh := D / √h
  have hDh : 0 ≤ Dh := by positivity
  have hterm : ∀ r : ℕ, ‖u (r + R)‖ ≤
      Dh * F * (w ^ R * w ^ r + e2 * q₂ ^ r) + E * (1 - q)⁻¹ * q ^ r := by
    intro r
    have hq' : 0 ≤ E * (1 - q)⁻¹ * q ^ r := by
      have : 0 < 1 - q := by linarith
      positivity
    have hcw : 0 ≤ Dh * F * (w ^ R * w ^ r + e2 * q₂ ^ r) := by positivity
    by_cases hmidr : ((r + R : ℕ) : ℝ) * h ≤ π / (2 * Real.cos ε')
    · have hm := hmid x hx0 h1 h2 hx2 (r + R) hmidr
      simp only [u]
      rw [norm_mul, norm_mul, norm_pow, hεn, one_pow, one_mul]
      have hee : Real.exp (-(δ / h)) ≤ e2 * q₂ ^ r := by
        have hA : ((r : ℝ)) * h ≤ A₁ := by
          have : ((r : ℝ)) ≤ ((r + R : ℕ) : ℝ) := by
            push_cast; linarith [R.cast_nonneg (α := ℝ)]
          nlinarith
        rw [hq₂, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
        have : (r : ℝ) * (δ / (2 * A₁)) ≤ δ / 2 / h := by
          rw [le_div_iff₀ hh0]
          have : (r : ℝ) * (δ / (2 * A₁)) * h = δ / 2 * ((r * h) / A₁) := by
            field_simp
          rw [this]
          have : (r * h) / A₁ ≤ 1 := (div_le_one hA₁0).2 hA
          nlinarith
        have : -(δ / h) = -(δ / 2 / h) + -(δ / 2 / h) := by ring
        nlinarith
      have hwr : (1 / √2 : ℝ) ^ (r + R) = w ^ R * w ^ r := by rw [pow_add]; ring
      rw [hwr] at hm
      calc ‖n74_d_c p (r + R)‖ * ‖n74_d_a p (-((r + R : ℕ) : ℤ) - 1)‖
          ≤ Dh * F * (w ^ R * w ^ r + Real.exp (-(δ / h))) := hm
        _ ≤ Dh * F * (w ^ R * w ^ r + e2 * q₂ ^ r) := by gcongr
        _ ≤ _ := by linarith
    · push Not at hmidr
      have hb := n77_s17_row_le hx0 (hε₀.trans h1) hεπ hs₀0 hs₀s hh1 hεn hmidr.le
      simp only [u]
      have : ‖ε ^ (r + R) * n74_d_c p (r + R) * n74_d_a p (-((r + R : ℕ) : ℤ) - 1)‖ ≤
          E * (1 - q)⁻¹ * q ^ r := by
        refine hb.trans ?_
        have hqR : q ^ (r + R) ≤ q ^ r := pow_le_pow_of_le_one hq0 hq1.le (by omega)
        have : 0 ≤ (1 - q)⁻¹ := inv_nonneg.2 (by linarith)
        calc E * q ^ (r + R) * (1 - q)⁻¹ ≤ E * q ^ r * (1 - q)⁻¹ := by gcongr
          _ = _ := by ring
      linarith
  have hgsum : HasSum (fun r : ℕ ↦ Dh * F * (w ^ R * w ^ r + e2 * q₂ ^ r) +
      E * (1 - q)⁻¹ * q ^ r)
      (Dh * F * (w ^ R * κw + e2 * κ2) + E * (1 - q)⁻¹ * (1 - q)⁻¹) := by
    have h1' := ((hasSum_geometric_of_lt_one hw0.le hw1).mul_left (w ^ R)).add
      ((hasSum_geometric_of_lt_one hq₂0 hq₂1).mul_left e2)
    exact (h1'.mul_left (Dh * F)).add ((hasSum_geometric_of_lt_one hq0 hq1).mul_left _)
  have htail := ((summable_nat_add_iff R).2 hu).hasSum.norm_le_of_bounded hgsum hterm
  have hfe : F * ‖n74_d_eC x‖ = 1 := by
    rw [← norm_mul, n74_m_fC_eC, norm_one]
  have heC0 : 0 ≤ ‖n74_d_eC x‖ := norm_nonneg _
  have heCn : ‖n74_d_eC x‖ = Real.exp (-(K₀ / h)) := by rw [n74_d_eC_norm hx0]
  have hB : E * (1 - q)⁻¹ * (1 - q)⁻¹ * ‖n74_d_eC x‖ ≤ h := by
    refine le_trans ?_ (hbulk ‖x‖ hxn (by linarith))
    have e : Real.exp ((K₀ - 0.01) / h) * Real.exp (-(K₀ / h)) = Real.exp (-(0.01 / h)) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    rw [heCn]
    calc E * (1 - q)⁻¹ * (1 - q)⁻¹ * Real.exp (-(K₀ / h))
        = Real.exp (2 * C * Real.log (1 / h)) * (Real.exp ((K₀ - 0.01) / h) *
            Real.exp (-(K₀ / h))) * ((1 - q)⁻¹) ^ 2 := by ring
      _ ≤ _ := by rw [e]
  -- `h^{−1/2}·(1/√2)^R ≤ 160000·h`, `h^{−1/2}·e^{−δ/(2h)} ≤ (8/δ²)·h`
  have hw' : 1 / √h * w ^ R ≤ 160000 * h := n77_s17_isq hh0 hh1' (by norm_num) hwR
  have he2' : 1 / √h * e2 ≤ 8 / δ ^ 2 * h := by
    refine n77_s17_isq hh0 hh1' (by positivity) ?_
    have := n77_s9_exp_neg_le (a := δ / 2) (T := h) (by positivity) hh0
    rw [← Real.exp_neg, ← neg_div] at this
    calc e2 = Real.exp (-(δ / 2) / h) := by rw [neg_div]
      _ ≤ 2 * h ^ 2 / (δ / 2) ^ 2 := this
      _ = 8 / δ ^ 2 * h ^ 2 := by field_simp; ring
  -- the head
  have hhd := hhead x hx0 h1 h2 hx1 R (by nlinarith)
  have hAR := n74_m_AR_sub hε R
  rw [hG]
  have e : ((∑ r ∈ range R, u r) + ∑' r : ℕ, u (r + R)) * n74_d_eC x - n74_d_A ε =
      ((∑ r ∈ range R, u r) * n74_d_eC x - n74_m_AR ε R) - (n74_d_A ε - n74_m_AR ε R) +
        (∑' r : ℕ, u (r + R)) * n74_d_eC x := by ring
  rw [e, htn]
  have hT : ‖(∑' r : ℕ, u (r + R)) * n74_d_eC x‖ ≤
      D * (1 / √h * w ^ R) * κw + D * (1 / √h * e2) * κ2 +
        E * (1 - q)⁻¹ * (1 - q)⁻¹ * ‖n74_d_eC x‖ := by
    rw [norm_mul]
    calc _ ≤ (Dh * F * (w ^ R * κw + e2 * κ2) + E * (1 - q)⁻¹ * (1 - q)⁻¹) * ‖n74_d_eC x‖ := by
          gcongr
      _ = Dh * (w ^ R * κw + e2 * κ2) * (F * ‖n74_d_eC x‖) +
          E * (1 - q)⁻¹ * (1 - q)⁻¹ * ‖n74_d_eC x‖ := by ring
      _ = _ := by rw [hfe]; simp only [Dh]; ring
  have h1' := norm_add_le (((∑ r ∈ range R, u r) * n74_d_eC x - n74_m_AR ε R) -
    (n74_d_A ε - n74_m_AR ε R)) ((∑' r : ℕ, u (r + R)) * n74_d_eC x)
  have h2' := norm_sub_le ((∑ r ∈ range R, u r) * n74_d_eC x - n74_m_AR ε R)
    (n74_d_A ε - n74_m_AR ε R)
  have hhR : (1 / 2 : ℝ) ^ R ≤ 160000 * h := by
    have : h ^ 2 ≤ h := by rw [sq]; exact mul_le_of_le_one_left hh0.le hh1'
    linarith
  have hAR' : ‖n74_d_A ε - n74_m_AR ε R‖ ≤ 2 * n74_d_κ * (160000 * h) :=
    hAR.trans (by gcongr)
  have t1 : D * (1 / √h * w ^ R) * κw ≤ D * (160000 * h) * κw := by gcongr
  have t2 : D * (1 / √h * e2) * κ2 ≤ D * (8 / δ ^ 2 * h) * κ2 := by gcongr
  have hfin : Kh * h + 2 * n74_d_κ * (160000 * h) + (D * (160000 * h) * κw +
      D * (8 / δ ^ 2 * h) * κ2 + h) =
      (Kh + 2 * n74_d_κ * 160000 + D * (160000 * κw + 8 / δ ^ 2 * κ2) + 1) * h := by ring
  linarith

end MockTheta.N77
