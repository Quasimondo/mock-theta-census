module

public import MockTheta.N75ET185
import Mathlib.Tactic

/-!
# v180 Theorem 185: the estimates and the theorem

Continuation of `MockTheta.N75ET185`: the bounds of the terms `T_g`, `c_j(g)`, the remainder
`Σ_g T_g R_g` (Theorem 181 of v178 as the hypothesis `n75_H181`, `S_F < 0` as `n75_SFneg`), the
tail over `g ≥ NJ₁` (Lemma P174 (c)) and the finitely many middle terms (Lemma P174 (b)).
-/

@[expose] public section

open Finset Complex Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open MockTheta.N55 MockTheta.N57 MockTheta.N69 MockTheta.N46 QSeries.Analytic

/-! ### Bounds of single terms -/

/-- The exponent `(a_g g² + d_g g)/2` of `T_g`. -/
def n75_Eg (ag dg : ℤ) (g : ℕ) : ℤ := (ag * g ^ 2 + dg * g) / 2

lemma n75_T_eq (ag dg : ℤ) (sg q : ℂ) (g : ℕ) :
    n75_T ag dg sg q g = sg ^ g * q ^ (n75_Eg ag dg g) * qPochhammer (-q) q g := rfl

lemma n75_T_exp_lower (ag dg : ℤ) (g : ℕ) :
    (ag : ℝ) * (g : ℝ) ^ 2 / 2 - |(dg : ℝ)| * g / 2 - 1 ≤ (n75_Eg ag dg g : ℝ) := by
  have h1 : ∀ x : ℤ, x - 1 ≤ 2 * (x / 2) := fun x ↦ by omega
  have h1' : (ag : ℝ) * (g : ℝ) ^ 2 + dg * g - 1 ≤ 2 * (n75_Eg ag dg g : ℝ) := by
    have := h1 (ag * (g : ℤ) ^ 2 + dg * g)
    unfold n75_Eg
    exact_mod_cast this
  have hd : -(|(dg : ℝ)| * g) ≤ dg * g := by
    nlinarith [neg_abs_le (dg : ℝ), (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  linarith

lemma n75_norm_T_le (ag dg : ℤ) {sg ζ : ℂ} (hs : ‖sg‖ = 1) (hζ : ‖ζ‖ = 1) {t : ℝ}
    (ht : 0 < t) (g : ℕ) :
    ‖n75_T ag dg sg (ζ * cexp (-(t : ℂ))) g‖ ≤
      Real.exp t * n75_w ζ ag (|(dg : ℝ)| / 2) t g := by
  rw [n75_T_eq]
  unfold n75_w
  rw [norm_mul, norm_mul, norm_pow, hs, one_pow, one_mul, n75_norm_zpow hζ]
  have hE := n75_T_exp_lower ag dg g
  have hx : Real.exp (-((n75_Eg ag dg g : ℝ) * t)) ≤
      Real.exp t * Real.exp (-((ag : ℝ) * t * (g : ℝ) ^ 2 / 2) + |(dg : ℝ)| / 2 * t * g) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_right hE ht.le]
  calc Real.exp (-((n75_Eg ag dg g : ℝ) * t)) *
        ‖qPochhammer (-(ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ))) g‖
      ≤ (Real.exp t * Real.exp (-((ag : ℝ) * t * (g : ℝ) ^ 2 / 2) + |(dg : ℝ)| / 2 * t * g)) *
        ‖qPochhammer (-(ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ))) g‖ := by gcongr
    _ = _ := by ring

lemma n75_norm_zpow_le {ζ : ℂ} (hζ : ‖ζ‖ = 1) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (E : ℤ) :
    ‖(ζ * cexp (-(t : ℂ))) ^ E‖ ≤ Real.exp |(E : ℝ)| := by
  rw [n75_norm_zpow hζ]
  refine Real.exp_le_exp.2 ?_
  have h1 : -((E : ℝ) * t) ≤ |(E : ℝ)| * t := by
    nlinarith [neg_abs_le (E : ℝ), abs_nonneg (E : ℝ)]
  nlinarith [abs_nonneg (E : ℝ)]

lemma n75_norm_c_le (α δ b : ℤ) {σ ζ : ℂ} (hσ : ‖σ‖ = 1) (hζ : ‖ζ‖ = 1) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) (g j : ℕ) :
    ‖n75_c α δ b σ (ζ * cexp (-(t : ℂ))) g j‖ ≤
      2 * Real.exp |(n75_E0 α δ j : ℝ)| * Real.exp (|(b : ℝ)| * j * (g * t)) *
        ‖qPochhammer (-(ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ))) (j - 1)‖ := by
  unfold n75_c
  rw [norm_mul, norm_mul, norm_mul, norm_pow, hσ, one_pow, mul_one, n75_norm_zpow hζ]
  have hx : Real.exp (-((((n75_E0 α δ j - b * j * g) : ℤ) : ℝ) * t)) ≤
      Real.exp |(n75_E0 α δ j : ℝ)| * Real.exp (|(b : ℝ)| * j * (g * t)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    push_cast
    set E : ℝ := (n75_E0 α δ j : ℝ)
    have h1 : -(E * t) ≤ |E| := by
      nlinarith [neg_abs_le E, abs_nonneg E]
    have h2 : (b : ℝ) * j * g * t ≤ |(b : ℝ)| * j * (g * t) := by
      have : 0 ≤ (j : ℝ) * (g * t) := by positivity
      nlinarith [le_abs_self (b : ℝ)]
    nlinarith
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  calc 2 * Real.exp (-((((n75_E0 α δ j - b * j * g) : ℤ) : ℝ) * t)) *
        ‖qPochhammer (-(ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ))) (j - 1)‖
      ≤ 2 * (Real.exp |(n75_E0 α δ j : ℝ)| * Real.exp (|(b : ℝ)| * j * (g * t))) *
        ‖qPochhammer (-(ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ))) (j - 1)‖ := by gcongr
    _ = _ := by ring

lemma n75_w_mul_exp (ζ : ℂ) (lam C₁ C₂ t : ℝ) (g : ℕ) :
    n75_w ζ lam C₁ t g * Real.exp (C₂ * t * g) = n75_w ζ lam (C₁ + C₂) t g := by
  unfold n75_w
  rw [mul_right_comm, ← Real.exp_add]
  congr 2
  ring

lemma n75_rpow_le_pow {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {x : ℝ} {J : ℕ} (hx : (J : ℝ) ≤ x) :
    t ^ x ≤ t ^ J := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge ht ht1 hx

lemma n75_rpow_half_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) : t ^ (-(1 / 2 : ℝ)) ≤ t⁻¹ := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num)

/-- A sum bound `Σ w ≤ C·t^{−1/2}` gives `Σ w ≤ |C|/t`. -/
lemma n75_sum_le_div {S C t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (h : S ≤ C * t ^ (-(1 / 2 : ℝ))) :
    S ≤ |C| / t := by
  refine h.trans ?_
  have h0 : 0 ≤ t ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ht.le _
  calc C * t ^ (-(1 / 2 : ℝ)) ≤ |C| * t ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) h0
    _ ≤ |C| * t⁻¹ := mul_le_mul_of_nonneg_left (n75_rpow_half_le ht ht1) (abs_nonneg C)
    _ = |C| / t := by rw [div_eq_mul_inv]

/-- A middle term `T_g c_j(g)` with `g ≥ NJ` or `j − 1 ≥ NJ` is `O(t^J)`. -/
lemma n75_mid_TC {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    (ag dg α δ b : ℤ) {sg σ : ℂ} (hs : ‖sg‖ = 1) (hσ : ‖σ‖ = 1) {J g j : ℕ}
    (hgj : 2 * M * J ≤ g ∨ 2 * M * J ≤ j - 1) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖n75_T ag dg sg (ζ * cexp (-(t : ℂ))) g * n75_c α δ b σ (ζ * cexp (-(t : ℂ))) g j‖ ≤
      (Real.exp |(n75_Eg ag dg g : ℝ)| * 2 ^ g *
        (2 * Real.exp |(((n75_E0 α δ j - b * j * g) : ℤ) : ℝ)| * 2 ^ (j - 1)) *
        ((g : ℝ) ^ ((g + M) / (2 * M)) + ((j - 1 : ℕ) : ℝ) ^ ((j - 1 + M) / (2 * M)))) *
        t ^ J := by
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  have hq : ‖ζ * cexp (-(t : ℂ))‖ ≤ 1 := by
    rw [n75_norm_q hζ1]; exact Real.exp_le_one_iff.2 (by linarith)
  have hb := (n69_c_lemmaP174 hζ hM).2.1.1 t ht
  have hpow : ∀ g : ℕ, 2 * M * J ≤ g → t ^ ((g + M) / (2 * M)) ≤ t ^ J := fun g hg ↦
    pow_le_pow_of_le_one ht.le ht1 ((Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith))
  set q := ζ * cexp (-(t : ℂ))
  set P := fun k : ℕ ↦ ‖qPochhammer (-q) q k‖
  have hTn : ‖n75_T ag dg sg q g‖ ≤
      Real.exp |(n75_Eg ag dg g : ℝ)| * P g := by
    rw [n75_T_eq, norm_mul, norm_mul, norm_pow, hs, one_pow, one_mul]
    gcongr
    exact n75_norm_zpow_le hζ1 ht ht1 _
  have hcn : ‖n75_c α δ b σ q g j‖ ≤
      2 * Real.exp |(((n75_E0 α δ j - b * j * g) : ℤ) : ℝ)| * P (j - 1) := by
    unfold n75_c
    rw [norm_mul, norm_mul, norm_mul, norm_pow, hσ, one_pow, mul_one]
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h2]
    gcongr
    exact n75_norm_zpow_le hζ1 ht ht1 _
  have hP2 : ∀ k, P k ≤ 2 ^ k := fun k ↦ n75_norm_poch_le_two_pow hq k
  set A := Real.exp |(n75_Eg ag dg g : ℝ)|
  set B := 2 * Real.exp |(((n75_E0 α δ j - b * j * g) : ℤ) : ℝ)|
  set x := (g : ℝ) ^ ((g + M) / (2 * M))
  set y := ((j - 1 : ℕ) : ℝ) ^ ((j - 1 + M) / (2 * M))
  have hA : 0 ≤ A := (Real.exp_pos _).le
  have hB : 0 ≤ B := by positivity
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  have htJ : 0 ≤ t ^ J := by positivity
  have hP0 : ∀ k, 0 ≤ P k := fun k ↦ norm_nonneg _
  rw [norm_mul]
  refine (mul_le_mul hTn hcn (norm_nonneg _) (by positivity)).trans ?_
  rcases hgj with hg | hj
  · have h1 : P g ≤ 2 ^ g * x * t ^ J :=
      (hb g).trans (mul_le_mul_of_nonneg_left (hpow g hg) (by positivity))
    calc A * P g * (B * P (j - 1)) ≤ A * (2 ^ g * x * t ^ J) * (B * 2 ^ (j - 1)) := by
          gcongr; exact hP2 _
      _ = A * 2 ^ g * (B * 2 ^ (j - 1)) * x * t ^ J := by ring
      _ ≤ A * 2 ^ g * (B * 2 ^ (j - 1)) * (x + y) * t ^ J := by gcongr; linarith
  · have h1 : P (j - 1) ≤ 2 ^ (j - 1) * y * t ^ J :=
      (hb (j - 1)).trans (mul_le_mul_of_nonneg_left (hpow (j - 1) hj) (by positivity))
    calc A * P g * (B * P (j - 1)) ≤ A * 2 ^ g * (B * (2 ^ (j - 1) * y * t ^ J)) := by
          gcongr; exact hP2 _
      _ = A * 2 ^ g * (B * 2 ^ (j - 1)) * y * t ^ J := by ring
      _ ≤ A * 2 ^ g * (B * 2 ^ (j - 1)) * (x + y) * t ^ J := by gcongr; linarith

/-- `T_g` times the second part of the remainder of Theorem 181: by Lemma P174 (a) and
`Ψ_F(V) ≤ s/2 − μV²` it is at most `C·t^{−1/2−p}·e^{s/(2N²t)}·e^{C₂v − μtg²}`. -/
lemma n75_TR2_le {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    {ag dg α b : ℤ} {sg : ℂ} (hs : ‖sg‖ = 1) {Ca : ℝ} (hCa0 : 0 < Ca)
    (hCa : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ g : ℕ,
      ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) g‖ ≤
        Ca * t ^ (-(1 / 2 : ℝ)) * Real.exp (-n57c_A (2 * M * t * g) / ((2 * M) ^ 2 * t)))
    {μ s : ℝ} (hPsi : ∀ V : ℝ, 0 ≤ V →
      n75_W α b V - ag * V ^ 2 / 2 - n57c_A V + n75_κ0 α ≤ s / 2 - μ * V ^ 2)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (C₁ : ℝ) (p : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (g : ℕ) :
    ‖n75_T ag dg sg (ζ * cexp (-(t : ℂ))) g‖ *
      (C₀ / t ^ p * Real.exp (C₁ * (g * t)) *
        Real.exp ((n75_W α b (2 * M * (g * t)) + n75_κ0 α) / ((2 * M) ^ 2 * t))) ≤
      Real.exp 1 * Ca * C₀ * t ^ (-(1 / 2 : ℝ)) / t ^ p *
        Real.exp (s / (2 * (2 * M) ^ 2 * t)) *
        Real.exp ((|(dg : ℝ)| / 2 + |C₁|) * (g * t) - μ * t * g ^ 2) := by
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  have hT := n75_norm_T_le ag dg hs hζ1 ht g
  unfold n75_w at hT
  have hP := hCa t ht ht1 g
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hgt : (0 : ℝ) ≤ g * t := by positivity
  set V : ℝ := 2 * M * (g * t) with hV
  have hV0 : 0 ≤ V := by positivity
  have hAV : n57c_A (2 * M * t * g) = n57c_A V := by rw [hV]; ring_nf
  rw [hAV] at hP
  set D : ℝ := (2 * M) ^ 2 * t with hD
  have hD0 : 0 < D := by positivity
  set W := n75_W α b V
  set A := n57c_A V
  set κ := n75_κ0 α
  have key := hPsi V hV0
  have e1 : -((ag : ℝ) * t * (g : ℝ) ^ 2 / 2) + -A / D + (W + κ) / D =
      (W - ag * V ^ 2 / 2 - A + κ) / D := by
    rw [hV, hD]; field_simp; ring
  have e3 : (s / 2 - μ * V ^ 2) / D = s / (2 * (2 * M) ^ 2 * t) - μ * t * g ^ 2 := by
    rw [hV, hD]; field_simp
  have key' : (W - ag * V ^ 2 / 2 - A + κ) / D ≤ (s / 2 - μ * V ^ 2) / D :=
    div_le_div_of_nonneg_right key hD0.le
  have hC1 : C₁ * (g * t) ≤ |C₁| * (g * t) := mul_le_mul_of_nonneg_right (le_abs_self C₁) hgt
  have hexp : (-((ag : ℝ) * t * (g : ℝ) ^ 2 / 2) + |(dg : ℝ)| / 2 * t * g) + -A / D +
      C₁ * (g * t) + (W + κ) / D ≤
      s / (2 * (2 * M) ^ 2 * t) + ((|(dg : ℝ)| / 2 + |C₁|) * (g * t) - μ * t * g ^ 2) := by
    nlinarith
  have hr0 : 0 ≤ t ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ht.le _
  have hP0 : 0 ≤ C₀ / t ^ p * Real.exp (C₁ * (g * t)) * Real.exp ((W + κ) / D) := by positivity
  calc ‖n75_T ag dg sg (ζ * cexp (-(t : ℂ))) g‖ *
        (C₀ / t ^ p * Real.exp (C₁ * (g * t)) * Real.exp ((W + κ) / D))
      ≤ (Real.exp t * (Real.exp (-((ag : ℝ) * t * (g : ℝ) ^ 2 / 2) + |(dg : ℝ)| / 2 * t * g) *
          (Ca * t ^ (-(1 / 2 : ℝ)) * Real.exp (-A / D)))) *
        (C₀ / t ^ p * Real.exp (C₁ * (g * t)) * Real.exp ((W + κ) / D)) := by
        refine mul_le_mul_of_nonneg_right (hT.trans ?_) hP0
        gcongr
    _ = Real.exp t * Ca * C₀ * t ^ (-(1 / 2 : ℝ)) / t ^ p *
        Real.exp ((-((ag : ℝ) * t * (g : ℝ) ^ 2 / 2) + |(dg : ℝ)| / 2 * t * g) + -A / D +
          C₁ * (g * t) + (W + κ) / D) := by
        simp only [Real.exp_add]; ring
    _ ≤ Real.exp 1 * Ca * C₀ * t ^ (-(1 / 2 : ℝ)) / t ^ p *
        Real.exp (s / (2 * (2 * M) ^ 2 * t) + ((|(dg : ℝ)| / 2 + |C₁|) * (g * t) -
          μ * t * g ^ 2)) := by
        gcongr
    _ = _ := by rw [Real.exp_add]; ring

set_option maxHeartbeats 1000000 in
-- one long proof with many `set` abbreviations
/-- **The expansion of Theorem 185 with finite sums**: given Theorem 181 of v178 and `S_F < 0`,
for every `J`: `f = −Σ_{g<NJ} Σ_{j=1}^{NJ} T_g c_j(g) + O(t^J)`, the series over `g` converging
absolutely. -/
theorem n75_thm185_sum {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    {ag dg α δ b : ℤ} (hag : 0 < ag) (hα : 0 < α) (hb : b ^ 2 < ag * α) {sg σ : ℂ}
    (hs : ‖sg‖ = 1) (hσ : ‖σ‖ = 1) (h181 : n75_H181 M ζ α δ b σ) (hSF : n75_SFneg ag α b)
    (J : ℕ) : ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (fun g : ℕ ↦ n75_T ag dg sg (ζ * cexp (-(t : ℂ))) g *
        n75_I α δ b σ (ζ * cexp (-(t : ℂ))) g) ∧
      ‖n75_fA ag dg α δ b sg σ (ζ * cexp (-(t : ℂ))) +
        ∑ p ∈ range (2 * M * J) ×ˢ Icc 1 (2 * M * J),
          n75_T ag dg sg (ζ * cexp (-(t : ℂ))) p.1 *
            n75_c α δ b σ (ζ * cexp (-(t : ℂ))) p.1 p.2‖ ≤ C * t ^ J := by
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  have hag' : (0 : ℝ) < ag := by exact_mod_cast hag
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set K := 2 * M * (J + 3) with hK
  obtain ⟨C₀, C₁, p, hH⟩ := h181 (J + 3) (by omega)
  obtain ⟨s, hs0, hS⟩ := hSF
  obtain ⟨μ, hμ, hPsi⟩ := n75_Psi_le hα hag hb hs0 hS
  obtain ⟨Ca, hCa0, hCa⟩ := (n69_c_lemmaP174 hζ hM).1.1
  set C₂ : ℝ := |(dg : ℝ)| / 2 + |C₁| with hC₂
  set D₂ : ℝ := |(dg : ℝ)| / 2 + |(b : ℝ)| * K with hD₂
  obtain ⟨Cx, hCx⟩ := n75_P174c0 hζ hM hag' C₂
  obtain ⟨Cs, hCs⟩ := n75_P174c0 hζ hM hag' D₂
  obtain ⟨Ct, hCt⟩ := n75_P174c hζ hM hag' D₂ K
  set c₀ : ℝ := -s / (2 * (2 * M) ^ 2) with hc₀
  have hc₀0 : 0 < c₀ := by rw [hc₀]; apply div_pos (by linarith); positivity
  obtain ⟨Ce, hCe0, hCe⟩ := n75_exp_neg_div_le hc₀0 (p + 2) J
  set B : ℝ := ∑ j ∈ Icc 1 K, 2 * Real.exp |(n75_E0 α δ j : ℝ)| * 2 ^ (j - 1) with hB
  have hB0 : 0 ≤ B := sum_nonneg fun j _ ↦ by positivity
  set Smid := (range K ×ˢ Icc 1 K) \ (range (2 * M * J) ×ˢ Icc 1 (2 * M * J)) with hSmid
  set Bm : ℕ × ℕ → ℝ := fun p ↦ Real.exp |(n75_Eg ag dg p.1 : ℝ)| * 2 ^ p.1 *
        (2 * Real.exp |(((n75_E0 α δ p.2 - b * p.2 * p.1) : ℤ) : ℝ)| * 2 ^ (p.2 - 1)) *
        ((p.1 : ℝ) ^ ((p.1 + M) / (2 * M)) + ((p.2 - 1 : ℕ) : ℝ) ^ ((p.2 - 1 + M) / (2 * M)))
    with hBm
  refine ⟨|C₀| * Real.exp 1 * |Cx| +
    Real.exp 1 * Ca * |C₀| * (Real.exp (C₂ ^ 2 / (2 * μ)) * (1 + 2 / μ)) * Ce +
    B * Real.exp 1 * |Ct| + ∑ p ∈ Smid, Bm p, fun t ht ht1 ↦ ?_⟩
  set q := ζ * cexp (-(t : ℂ)) with hq_def
  have hq1 : ‖q‖ ≤ 1 := by rw [n75_norm_q hζ1]; exact Real.exp_le_one_iff.2 (by linarith)
  have he1 : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.2 ht1
  set T : ℕ → ℂ := fun g ↦ n75_T ag dg sg q g with hT
  set I : ℕ → ℂ := fun g ↦ n75_I α δ b σ q g with hI
  set c : ℕ → ℕ → ℂ := fun g j ↦ n75_c α δ b σ q g j with hc
  set S : ℕ → ℂ := fun g ↦ ∑ j ∈ Icc 1 K, c g j with hS_def
  set R : ℕ → ℂ := fun g ↦ I g + S g with hR_def
  -- the remainder of Theorem 181
  have hR : ∀ g : ℕ, ‖R g‖ ≤ |C₀| * Real.exp (C₁ * (g * t)) * t ^ (J + 2) +
      |C₀| / t ^ p * Real.exp (C₁ * (g * t)) *
        Real.exp ((n75_W α b (2 * M * (g * t)) + n75_κ0 α) / ((2 * M) ^ 2 * t)) := by
    intro g
    have h := hH t ht ht1 g
    have e : J + 3 - 1 = J + 2 := by omega
    rw [e] at h
    refine h.trans ?_
    have h1 : 0 ≤ Real.exp (C₁ * (g * t)) * t ^ (J + 2) := by positivity
    have h2 : 0 ≤ 1 / t ^ p * Real.exp (C₁ * (g * t)) *
        Real.exp ((n75_W α b (2 * M * (g * t)) + n75_κ0 α) / ((2 * M) ^ 2 * t)) := by
      positivity
    have h3 := le_abs_self C₀
    have h4 := mul_le_mul_of_nonneg_right h3 h1
    have h5 := mul_le_mul_of_nonneg_right h3 h2
    calc C₀ * Real.exp (C₁ * (g * t)) * t ^ (J + 2) + C₀ / t ^ p * Real.exp (C₁ * (g * t)) *
          Real.exp ((n75_W α b (2 * M * (g * t)) + n75_κ0 α) / ((2 * M) ^ 2 * t))
        = C₀ * (Real.exp (C₁ * (g * t)) * t ^ (J + 2)) + C₀ * (1 / t ^ p *
          Real.exp (C₁ * (g * t)) *
          Real.exp ((n75_W α b (2 * M * (g * t)) + n75_κ0 α) / ((2 * M) ^ 2 * t))) := by ring
      _ ≤ |C₀| * (Real.exp (C₁ * (g * t)) * t ^ (J + 2)) + |C₀| * (1 / t ^ p *
          Real.exp (C₁ * (g * t)) *
          Real.exp ((n75_W α b (2 * M * (g * t)) + n75_κ0 α) / ((2 * M) ^ 2 * t))) :=
          add_le_add h4 h5
      _ = _ := by ring
  set X : ℕ → ℝ := fun g ↦ |C₀| * t ^ (J + 2) * (Real.exp t * n75_w ζ ag C₂ t g) with hX
  set Y : ℕ → ℝ := fun g ↦ Real.exp 1 * Ca * |C₀| * t ^ (-(1 / 2 : ℝ)) / t ^ p *
      Real.exp (s / (2 * (2 * M) ^ 2 * t)) * Real.exp (C₂ * (g * t) - μ * t * g ^ 2) with hY
  have hTR : ∀ g, ‖T g * R g‖ ≤ X g + Y g := by
    intro g
    rw [norm_mul]
    have hTg := n75_norm_T_le ag dg hs hζ1 ht g
    refine (mul_le_mul_of_nonneg_left (hR g) (norm_nonneg _)).trans ?_
    rw [mul_add]
    refine add_le_add ?_ (n75_TR2_le hζ hM hs hCa0 hCa hPsi (abs_nonneg C₀) C₁ p ht ht1 g)
    have hw : n75_w ζ ag (|(dg : ℝ)| / 2) t g * Real.exp (C₁ * (g * t)) ≤
        n75_w ζ ag C₂ t g := by
      rw [hC₂, ← n75_w_mul_exp]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (n75_w_nonneg _ _ _ _ _)
      have : (0 : ℝ) ≤ g * t := by positivity
      nlinarith [le_abs_self C₁]
    have hC0 := abs_nonneg C₀
    calc ‖T g‖ * (|C₀| * Real.exp (C₁ * (g * t)) * t ^ (J + 2))
        ≤ (Real.exp t * n75_w ζ ag (|(dg : ℝ)| / 2) t g) *
          (|C₀| * Real.exp (C₁ * (g * t)) * t ^ (J + 2)) :=
          mul_le_mul_of_nonneg_right hTg (by positivity)
      _ = |C₀| * t ^ (J + 2) *
          (Real.exp t * (n75_w ζ ag (|(dg : ℝ)| / 2) t g * Real.exp (C₁ * (g * t)))) := by ring
      _ ≤ X g := by
          simp only [hX]
          gcongr
  obtain ⟨hwx, hwx'⟩ := hCx t ht ht1
  have hXs : Summable X := (hwx.mul_left (Real.exp t)).mul_left _
  obtain ⟨hgs, hgs'⟩ := n75_gauss_sum hμ C₂ ht ht1
  have hYs : Summable Y := hgs.mul_left _
  have hTRs : Summable (fun g ↦ T g * R g) := Summable.of_norm_bounded (hXs.add hYs) hTR
  -- the sums `S_g`
  have hTS : ∀ g, ‖T g * S g‖ ≤ B * (Real.exp t * n75_w ζ ag D₂ t g) := by
    intro g
    have hSg : ‖S g‖ ≤ B * Real.exp (|(b : ℝ)| * K * t * g) := by
      refine (norm_sum_le _ _).trans ?_
      rw [hB, sum_mul]
      refine sum_le_sum fun j hj ↦ ?_
      have hj' := mem_Icc.1 hj
      refine (n75_norm_c_le α δ b hσ hζ1 ht ht1 g j).trans ?_
      have hP := n75_norm_poch_le_two_pow hq1 (j - 1)
      have he : Real.exp (|(b : ℝ)| * j * (g * t)) ≤ Real.exp (|(b : ℝ)| * K * t * g) := by
        apply Real.exp_le_exp.2
        have h1 : (j : ℝ) ≤ K := by exact_mod_cast hj'.2
        have h2 : 0 ≤ (g : ℝ) * t := by positivity
        have h3 := abs_nonneg (b : ℝ)
        have h4 := mul_le_mul_of_nonneg_left h1 h3
        nlinarith
      calc 2 * Real.exp |(n75_E0 α δ j : ℝ)| * Real.exp (|(b : ℝ)| * j * (g * t)) *
            ‖qPochhammer (-q) q (j - 1)‖
          ≤ 2 * Real.exp |(n75_E0 α δ j : ℝ)| * Real.exp (|(b : ℝ)| * K * t * g) *
            2 ^ (j - 1) := by gcongr
        _ = _ := by ring
    rw [norm_mul]
    calc ‖T g‖ * ‖S g‖ ≤ (Real.exp t * n75_w ζ ag (|(dg : ℝ)| / 2) t g) *
          (B * Real.exp (|(b : ℝ)| * K * t * g)) :=
          mul_le_mul (n75_norm_T_le ag dg hs hζ1 ht g) hSg (norm_nonneg _)
            (mul_nonneg (Real.exp_pos _).le (n75_w_nonneg _ _ _ _ _))
      _ = B * (Real.exp t * (n75_w ζ ag (|(dg : ℝ)| / 2) t g *
          Real.exp (|(b : ℝ)| * K * t * g))) := by ring
      _ = _ := by rw [n75_w_mul_exp]
  obtain ⟨hws, -⟩ := hCs t ht ht1
  have hTSs : Summable (fun g ↦ T g * S g) :=
    Summable.of_norm_bounded ((hws.mul_left (Real.exp t)).mul_left B) hTS
  have hTIs : Summable (fun g ↦ T g * I g) := by
    have : (fun g ↦ T g * I g) = fun g ↦ T g * R g - T g * S g := by
      funext g; simp only [hR_def]; ring
    rw [this]; exact hTRs.sub hTSs
  refine ⟨hTIs, ?_⟩
  -- the decomposition
  have hf : n75_fA ag dg α δ b sg σ q = ∑' g, T g * R g - ∑' g, T g * S g := by
    change ∑' g, T g * I g = _
    rw [← hTRs.tsum_sub hTSs]
    exact tsum_congr fun g ↦ by simp only [hR_def]; ring
  have hsplit := hTSs.sum_add_tsum_nat_add K
  have hfin : ∑ g ∈ range K, T g * S g = ∑ p ∈ range K ×ˢ Icc 1 K, T p.1 * c p.1 p.2 := by
    rw [sum_product]; exact sum_congr rfl fun g _ ↦ by rw [mul_sum]
  have hsub : range (2 * M * J) ×ˢ Icc 1 (2 * M * J) ⊆ range K ×ˢ Icc 1 K := by
    intro x hx
    simp only [mem_product, mem_range, mem_Icc] at hx ⊢
    refine ⟨by nlinarith [hx.1], hx.2.1, by nlinarith [hx.2.2]⟩
  have key : n75_fA ag dg α δ b sg σ q +
      ∑ p ∈ range (2 * M * J) ×ˢ Icc 1 (2 * M * J), T p.1 * c p.1 p.2 =
      ∑' g, T g * R g - ∑' n, T (n + K) * S (n + K) - ∑ p ∈ Smid, T p.1 * c p.1 p.2 := by
    rw [hf, ← hsplit, hfin, ← sum_sdiff hsub]; ring
  change ‖n75_fA ag dg α δ b sg σ q +
      ∑ p ∈ range (2 * M * J) ×ˢ Icc 1 (2 * M * J), T p.1 * c p.1 p.2‖ ≤ _
  rw [key]
  -- the remainder
  have ha : ‖∑' g, T g * R g‖ ≤ ∑' g, X g + ∑' g, Y g :=
    (tsum_of_norm_bounded (hXs.add hYs).hasSum hTR).trans (le_of_eq (hXs.tsum_add hYs))
  have hXsum : ∑' g, X g ≤ |C₀| * Real.exp 1 * |Cx| * t ^ J := by
    have e : ∑' g, X g = |C₀| * t ^ (J + 2) * (Real.exp t * ∑' g, n75_w ζ ag C₂ t g) := by
      simp only [hX]; rw [tsum_mul_left, tsum_mul_left]
    rw [e]
    have h1 := n75_sum_le_div ht ht1 hwx'
    have hw0 : 0 ≤ ∑' g, n75_w ζ ag C₂ t g := tsum_nonneg fun g ↦ n75_w_nonneg _ _ _ _ _
    have h3 : Real.exp t * ∑' g, n75_w ζ ag C₂ t g ≤ Real.exp 1 * (|Cx| / t) :=
      mul_le_mul he1 h1 hw0 (Real.exp_pos 1).le
    have h4 : t ^ (J + 2) / t ≤ t ^ J := by
      rw [div_le_iff₀ ht]
      calc t ^ (J + 2) = t ^ J * t * t := by ring
        _ ≤ t ^ J * t * 1 := by gcongr
        _ = t ^ J * t := by ring
    have hC0 := abs_nonneg C₀
    calc |C₀| * t ^ (J + 2) * (Real.exp t * ∑' g, n75_w ζ ag C₂ t g)
        ≤ |C₀| * t ^ (J + 2) * (Real.exp 1 * (|Cx| / t)) := by gcongr
      _ = |C₀| * Real.exp 1 * |Cx| * (t ^ (J + 2) / t) := by ring
      _ ≤ |C₀| * Real.exp 1 * |Cx| * t ^ J := by gcongr
  have hYsum : ∑' g, Y g ≤
      Real.exp 1 * Ca * |C₀| * (Real.exp (C₂ ^ 2 / (2 * μ)) * (1 + 2 / μ)) * Ce * t ^ J := by
    have e : ∑' g, Y g = Real.exp 1 * Ca * |C₀| * t ^ (-(1 / 2 : ℝ)) / t ^ p *
        Real.exp (s / (2 * (2 * M) ^ 2 * t)) *
        ∑' g : ℕ, Real.exp (C₂ * (g * t) - μ * t * g ^ 2) := by
      simp only [hY]; rw [tsum_mul_left]
    rw [e]
    have hA0 : 0 ≤ Real.exp 1 * Ca * |C₀| := by positivity
    have hexp : Real.exp (s / (2 * (2 * M) ^ 2 * t)) = Real.exp (-(c₀ / t)) := by
      congr 1; rw [hc₀]; field_simp
    have hCe' := hCe t ht ht1
    have hr := n75_rpow_half_le ht ht1
    have hr0 : 0 ≤ t ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ht.le _
    have hG0 : 0 ≤ Real.exp (C₂ ^ 2 / (2 * μ)) * (1 + 2 / μ) := by positivity
    rw [hexp]
    calc Real.exp 1 * Ca * |C₀| * t ^ (-(1 / 2 : ℝ)) / t ^ p * Real.exp (-(c₀ / t)) *
          ∑' g : ℕ, Real.exp (C₂ * (g * t) - μ * t * g ^ 2)
        ≤ Real.exp 1 * Ca * |C₀| * t⁻¹ / t ^ p * Real.exp (-(c₀ / t)) *
          (Real.exp (C₂ ^ 2 / (2 * μ)) * (1 + 2 / μ) / t) := by gcongr
      _ = Real.exp 1 * Ca * |C₀| * (Real.exp (C₂ ^ 2 / (2 * μ)) * (1 + 2 / μ)) *
          (Real.exp (-(c₀ / t)) / t ^ (p + 2)) := by
          rw [pow_add]; field_simp
      _ ≤ Real.exp 1 * Ca * |C₀| * (Real.exp (C₂ ^ 2 / (2 * μ)) * (1 + 2 / μ)) *
          (Ce * t ^ J) := by gcongr
      _ = _ := by ring
  -- the tail over `g ≥ K`
  have htail : ‖∑' n, T (n + K) * S (n + K)‖ ≤ B * Real.exp 1 * |Ct| * t ^ J := by
    obtain ⟨hts, hts'⟩ := hCt t ht ht1
    refine (tsum_of_norm_bounded ((hts.mul_left (Real.exp t)).mul_left B).hasSum
      fun n ↦ hTS (n + K)).trans ?_
    rw [tsum_mul_left, tsum_mul_left]
    have hKr : (K : ℝ) / (2 * M) = J + 3 := by
      rw [hK]; push_cast; field_simp
    have hx : (J : ℝ) ≤ (K : ℝ) / (2 * M) - 1 / 2 := by rw [hKr]; linarith
    have hp := n75_rpow_le_pow ht ht1 hx
    have hw0 : 0 ≤ ∑' n, n75_w ζ ag D₂ t (n + K) := tsum_nonneg fun n ↦ n75_w_nonneg _ _ _ _ _
    have hr0 : 0 ≤ t ^ ((K : ℝ) / (2 * M) - 1 / 2) := Real.rpow_nonneg ht.le _
    have hCt' : ∑' n, n75_w ζ ag D₂ t (n + K) ≤ |Ct| * t ^ J := by
      refine hts'.trans ?_
      calc Ct * t ^ ((K : ℝ) / (2 * M) - 1 / 2) ≤ |Ct| * t ^ ((K : ℝ) / (2 * M) - 1 / 2) :=
            mul_le_mul_of_nonneg_right (le_abs_self Ct) hr0
        _ ≤ |Ct| * t ^ J := mul_le_mul_of_nonneg_left hp (abs_nonneg Ct)
    calc B * (Real.exp t * ∑' n, n75_w ζ ag D₂ t (n + K))
        ≤ B * (Real.exp 1 * (|Ct| * t ^ J)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul he1 hCt' hw0 (Real.exp_pos 1).le) hB0
      _ = _ := by ring
  -- the middle terms
  have hmid : ‖∑ p ∈ Smid, T p.1 * c p.1 p.2‖ ≤ (∑ p ∈ Smid, Bm p) * t ^ J := by
    rw [sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun x hx ↦ ?_)
    have hx' : 2 * M * J ≤ x.1 ∨ 2 * M * J ≤ x.2 - 1 := by
      have h1 := mem_sdiff.1 hx
      simp only [mem_product, mem_range, mem_Icc, not_and_or, not_lt, not_le] at h1
      omega
    exact n75_mid_TC hζ hM ag dg α δ b hs hσ hx' ht ht1
  have hn1 := norm_sub_le (∑' g, T g * R g - ∑' n, T (n + K) * S (n + K))
    (∑ p ∈ Smid, T p.1 * c p.1 p.2)
  have hn2 := norm_sub_le (∑' g, T g * R g) (∑' n, T (n + K) * S (n + K))
  rw [add_mul, add_mul, add_mul]
  linarith

/-! ### The limit and the expansion -/

/-- The finite sum `−Σ_{g<L} Σ_{j=1}^{L} T_g c_j(g)` as an entire function of `z`
(`q = ζe^{−z}`). -/
def n75_PA (ag dg α δ b : ℤ) (sg σ ζ : ℂ) (L : ℕ) (z : ℂ) : ℂ :=
  -∑ p ∈ range L ×ˢ Icc 1 L,
    (sg ^ p.1 * (ζ ^ (n75_Eg ag dg p.1) * cexp (-((n75_Eg ag dg p.1 : ℂ) * z))) *
      qPochhammer (-(ζ * cexp (-z))) (ζ * cexp (-z)) p.1) *
    (2 * σ ^ p.2 * (ζ ^ (n75_E0 α δ p.2 - b * p.2 * p.1) *
      cexp (-(((n75_E0 α δ p.2 - b * p.2 * p.1 : ℤ) : ℂ) * z))) *
      qPochhammer (-(ζ * cexp (-z))) (ζ * cexp (-z)) (p.2 - 1))

lemma n75_PA_eq (ag dg α δ b : ℤ) (sg σ : ℂ) {ζ : ℂ} (hζ : ζ ≠ 0) (L : ℕ) (z : ℂ) :
    n75_PA ag dg α δ b sg σ ζ L z = -∑ p ∈ range L ×ˢ Icc 1 L,
      n75_T ag dg sg (ζ * cexp (-z)) p.1 * n75_c α δ b σ (ζ * cexp (-z)) p.1 p.2 := by
  unfold n75_PA n75_c
  congr 1
  exact sum_congr rfl fun p _ ↦ by rw [n75_T_eq, n75_zpow_eq hζ, n75_zpow_eq hζ]

lemma n75_PA_diff (ag dg α δ b : ℤ) (sg σ ζ : ℂ) (L : ℕ) :
    Differentiable ℂ (n75_PA ag dg α δ b sg σ ζ L) := by
  unfold n75_PA qPochhammer
  fun_prop

/-- `f^♮(ζ) = −2·Σ_{g<M} Σ_{j=1}^{M} s_g^g σ^j ζ^{(a_g g²+d_g g)/2 + ((α−1)j²−(δ−1)j)/2 − bjg}
(−ζ; ζ)_g (−ζ; ζ)_{j−1}`. -/
def n75_fnat (ag dg α δ b : ℤ) (sg σ ζ : ℂ) (M : ℕ) : ℂ :=
  -2 * ∑ p ∈ range M ×ˢ Icc 1 M, sg ^ p.1 * σ ^ p.2 *
    ζ ^ (n75_Eg ag dg p.1 + n75_E0 α δ p.2 - b * p.2 * p.1) *
    qPochhammer (-ζ) ζ p.1 * qPochhammer (-ζ) ζ (p.2 - 1)

lemma n75_PA_zero {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    (ag dg α δ b : ℤ) (sg σ : ℂ) :
    n75_PA ag dg α δ b sg σ ζ (2 * M * 1) 0 = n75_fnat ag dg α δ b sg σ ζ M := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have h0 : ∀ g, M ≤ g → qPochhammer (-ζ) ζ g = 0 := fun g hg ↦
    ((n69_c_lemmaP174 hζ hM).2.1.2 g).2 hg
  rw [n75_PA_eq ag dg α δ b sg σ hζ0]
  simp only [neg_zero, Complex.exp_zero, mul_one]
  have hsub : range M ×ˢ Icc 1 M ⊆ range (2 * M) ×ˢ Icc 1 (2 * M) := by
    intro x hx
    simp only [mem_product, mem_range, mem_Icc] at hx ⊢
    omega
  rw [← sum_subset hsub]
  · unfold n75_fnat
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [n75_T_eq]
    unfold n75_c
    simp only [zpow_sub₀ hζ0, zpow_add₀ hζ0]
    ring
  · intro x hx hx'
    simp only [mem_product, mem_range, mem_Icc, not_and_or, not_lt, not_le] at hx hx'
    rw [n75_T_eq]
    unfold n75_c
    rcases hx' with h | h | h
    · rw [h0 x.1 h]; ring
    · omega
    · rw [h0 (x.2 - 1) (by omega)]; ring

/-- **v180 Theorem 185** (case A: a factor `(−q)` and an alternating variable), at
`q = ζe^{−t}`, `ζ` a primitive root of unity of even order `N = 2M`,
`f = Σ_g T_g·I_g`, `T_g = s_g^g q^{(a_g g²+d_g g)/2}(−q)_g`,
`I_g = Σ_h σ^h q^{(αh²+δh)/2+bgh}/(−q)_h`, `c_j(g) = 2σ^j q^{((α−1)j²−(δ−1)j)/2−bjg}(−q)_{j−1}`,
given Theorem 181 of v178 (`n75_H181`) and `S_F < 0` (`n75_SFneg`):
(1) for every `J`, `f = −Σ_{g<NJ} Σ_{j=1}^{NJ} T_g c_j(g) + O(t^J)` (for `J = 0`: `f` is
bounded), the series over `g` converging absolutely; (2) `f(ζe^{−t}) → f^♮(ζ)
= −2·Σ_{g<M} Σ_{j=1}^{M} s_g^g σ^j ζ^{…}(−ζ; ζ)_g(−ζ; ζ)_{j−1}`; (3) `f(ζe^{−t})` has an
asymptotic expansion `Σ_k A_k t^k` to all orders; (4) at `ζ = −1`:
`f^♮(−1) = −2σ(−1)^{(α−δ)/2}`.

Scope: setting as in the text, with `f` written as the iterated sum `Σ_g T_g I_g` (the text
reduces the double series to it by Theorem 167 of v173) and exponents by integer division
(exact for the parities of the census). Hypotheses that differ: Theorem 181 of v178 is the
explicit hypothesis `n75_H181` (it is where `α` and `δ` odd enter), `a_g > 0` and `a_gα > b²`
are assumed (positive definite form), `s_g`, `σ` are any complex numbers of modulus `1`.
Not formalised: Theorem 181 itself.
[formalises: v180 Theorem 185 (given Theorem 181)] -/
theorem n75_thm185 {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    {ag dg α δ b : ℤ} (hag : 0 < ag) (hα : 0 < α) (hb : b ^ 2 < ag * α) {sg σ : ℂ}
    (hs : ‖sg‖ = 1) (hσ : ‖σ‖ = 1) (h181 : n75_H181 M ζ α δ b σ) (hSF : n75_SFneg ag α b) :
    (∀ J : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (fun g : ℕ ↦ n75_T ag dg sg (ζ * cexp (-(t : ℂ))) g *
        n75_I α δ b σ (ζ * cexp (-(t : ℂ))) g) ∧
      ‖n75_fA ag dg α δ b sg σ (ζ * cexp (-(t : ℂ))) +
        ∑ p ∈ range (2 * M * J) ×ˢ Icc 1 (2 * M * J),
          n75_T ag dg sg (ζ * cexp (-(t : ℂ))) p.1 *
            n75_c α δ b σ (ζ * cexp (-(t : ℂ))) p.1 p.2‖ ≤ C * t ^ J) ∧
    Tendsto (fun t : ℝ ↦ n75_fA ag dg α δ b sg σ (ζ * cexp (-(t : ℂ)))) (𝓝[>] 0)
      (𝓝 (n75_fnat ag dg α δ b sg σ ζ M)) ∧
    (∃ A : ℕ → ℂ, ∀ J : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖n75_fA ag dg α δ b sg σ (ζ * cexp (-(t : ℂ))) -
        ∑ k ∈ range J, A k * (t : ℂ) ^ k‖ ≤ C * t ^ J) ∧
    (ζ = -1 → n75_fnat ag dg α δ b sg σ ζ M = -2 * σ * (-1) ^ ((α - δ) / 2)) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hsum := n75_thm185_sum (dg := dg) (δ := δ) hζ hM hag hα hb hs hσ h181 hSF
  have happrox : ∀ J : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖n75_fA ag dg α δ b sg σ (ζ * cexp (-(t : ℂ))) -
        n75_PA ag dg α δ b sg σ ζ (2 * M * J) t‖ ≤ C * t ^ J := by
    intro J
    obtain ⟨C, hC⟩ := hsum J
    refine ⟨C, fun t ht ht1 ↦ ?_⟩
    rw [n75_PA_eq ag dg α δ b sg σ hζ0, sub_neg_eq_add]
    exact (hC t ht ht1).2
  refine ⟨hsum, ?_, expansion_of_entire_approx (fun J ↦ n75_PA_diff _ _ _ _ _ _ _ _ _) happrox,
    fun h ↦ ?_⟩
  · rw [← n75_PA_zero hζ hM ag dg α δ b sg σ]
    exact n75_lim_of_approx (P := fun J ↦ n75_PA ag dg α δ b sg σ ζ (2 * M * J))
      (fun J ↦ n75_PA_diff _ _ _ _ _ _ _ _ _) happrox
  · subst h
    have h1 : 2 * M = 2 * 1 := hζ.unique (IsPrimitiveRoot.neg_one 0 (by norm_num))
    have hM1 : M = 1 := by omega
    subst hM1
    unfold n75_fnat
    have hr : range 1 ×ˢ Icc 1 1 = {((0 : ℕ), (1 : ℕ))} := by decide
    rw [hr, sum_singleton]
    have he : n75_Eg ag dg 0 + n75_E0 α δ 1 - b * ((1 : ℕ) : ℤ) * ((0 : ℕ) : ℤ) =
        (α - δ) / 2 := by
      unfold n75_Eg n75_E0; push_cast; ring_nf; simp
    simp only [he, qPochhammer, range_zero, prod_empty, pow_zero, pow_one, Nat.sub_self]
    ring

end MockTheta.N75
