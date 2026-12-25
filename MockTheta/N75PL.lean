module

public import MockTheta.N75PK
public import MockTheta.N75PB
public import MockTheta.N74BT168
public import MockTheta.N55CP168
public import MockTheta.N74AC35
import Mathlib.Tactic

/-!
# v182 Theorem 191: the mirror of a growing function

`n75_p_mir182`: the mirror `𝔪_h f = Σ_{h,g≥0} σ^h σ′^g q^{E(h,g)}(−q)_h/(−q)_g`,
`E(h, g) = ((α − 1)h² + (2α − 1 − δ)h)/2 − bhg + g² + (ε − 2b)g/2`, of
`f = Σ_g σ′^g T_g(ε) I_g` (`n75_m_f182`). `n75_p_relM`: the relation (M),
`σ′^g T_g c_{h+1}(g) = 2σq^{(α−δ)/2}·term_{𝔪f}(h, g)`.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N55 MockTheta.N57 MockTheta.N69 MockTheta.N74 MockTheta.V189
  MockTheta.K159

variable {M : ℕ} {ζ : ℂ} {α δ b : ℤ}

/-- The sum over `g` of `σ′^g T_g(ε)·R_g`, `R_g = I_g + Σ_{j=1}^{N(J+3)} c_j(g)` (as
`n75_m_rem_sum`, for every `J`). -/
theorem n75_p_rem_sumJ (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (hα1 : 1 ≤ α) (hα : Odd α)
    (hδ : Odd δ) {σ σ' : ℂ} (hσ : σ ^ 2 = 1) (hσ' : ‖σ'‖ = 1) (hb : b ^ 2 < 2 * α) {s : ℝ}
    (hs : s < π ^ 2 / 15) (hS : n75_m_Shyp α b s) (e : ℤ) (J : ℕ) :
    ∃ C s' : ℝ, ∃ p : ℕ, s' < π ^ 2 / 15 ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (fun g : ℕ ↦ ‖σ' ^ g * n74_a_T ζ t e g *
        (n75_I α δ b σ (ζ * cexp (-(t : ℂ))) g +
          ∑ j ∈ Icc 1 (2 * M * (J + 3)), n75_c α δ b σ (ζ * cexp (-(t : ℂ))) g j)‖) ∧
      ∑' g : ℕ, ‖σ' ^ g * n74_a_T ζ t e g *
        (n75_I α δ b σ (ζ * cexp (-(t : ℂ))) g +
          ∑ j ∈ Icc 1 (2 * M * (J + 3)), n75_c α δ b σ (ζ * cexp (-(t : ℂ))) g j)‖ ≤
        C * t ^ J * Real.exp (n74_a_H M / t) + C / t ^ p * Real.exp (s' / ((2 * M : ℝ) ^ 2 * t))
    := by
  obtain ⟨C₀, C₁, p, h181⟩ := n75_m_thm181 (b := b) hζ hM hα1 hα hδ hσ (J + 3) (by omega)
  obtain ⟨CT, hCT, hT⟩ := n75_m_T_le hζ hM
  obtain ⟨s', μ, hs', hμ, hE⟩ := n75_m_E_le hα1 hb hs hS
  set c : ℝ := |(e : ℝ)| + |C₁| with hc
  have hc0 : 0 ≤ c := by positivity
  set KA : ℝ := Real.exp (c * n57c_uN (2 * M) + (c + 1) ^ 2 / 4 + n57c_uN (2 * M)) with hKA
  set KB : ℝ := Real.exp ((c + 1) ^ 2 / (4 * μ)) with hKB
  refine ⟨2 * (CT * |C₀| * (KA + KB)), s', p + 2, hs', fun t ht ht1 ↦ ?_⟩
  set H := Real.exp (n74_a_H M / t) with hH
  set X := Real.exp (s' / ((2 * M : ℝ) ^ 2 * t)) with hX
  set K := CT * |C₀| * KA * t ^ (J + 1) * H + CT * |C₀| * KB / t ^ (p + 1) * X with hK
  have hpt : ∀ g : ℕ, ‖σ' ^ g * n74_a_T ζ t e g *
      (n75_I α δ b σ (ζ * cexp (-(t : ℂ))) g +
        ∑ j ∈ Icc 1 (2 * M * (J + 3)), n75_c α δ b σ (ζ * cexp (-(t : ℂ))) g j)‖ ≤
      K * Real.exp (-(g * t)) := by
    intro g
    have hu : (0 : ℝ) ≤ g * t := by positivity
    rw [norm_mul, norm_mul, norm_pow, hσ', one_pow, one_mul]
    have hR := h181 t ht ht1 g
    simp only [show J + 3 - 1 = J + 2 from rfl] at hR
    have hTg := hT t ht ht1 e g
    have eC : Real.exp (C₁ * (g * t)) ≤ Real.exp (|C₁| * (g * t)) := by
      gcongr; exact le_abs_self _
    have hR' : ‖n75_I α δ b σ (ζ * cexp (-(t : ℂ))) g +
        ∑ j ∈ Icc 1 (2 * M * (J + 3)), n75_c α δ b σ (ζ * cexp (-(t : ℂ))) g j‖ ≤
        |C₀| * Real.exp (|C₁| * (g * t)) * t ^ (J + 2) + |C₀| / t ^ p * Real.exp (|C₁| * (g * t)) *
          Real.exp ((n75_W α b (2 * M * (g * t)) + n75_κ0 α) / ((2 * M : ℝ) ^ 2 * t)) := by
      refine hR.trans ?_
      have h1 : C₀ ≤ |C₀| := le_abs_self _
      have : 0 ≤ t ^ (J + 2) := by positivity
      have : 0 < t ^ p := by positivity
      gcongr
    have hA := n75_m_h_exp_le hM hc0 ht ht1 hu
    have hB := n75_m_hW_exp_le (α := α) (b := b) (c := c) hM hμ ht ht1 hu hE
    rw [← hKA] at hA
    rw [← hKB] at hB
    have hec : Real.exp (|(e : ℝ)| * (g * t)) * Real.exp (|C₁| * (g * t)) =
        Real.exp (c * (g * t)) := by rw [← Real.exp_add, hc]; ring_nf
    calc ‖n74_a_T ζ t e g‖ * _
        ≤ (CT / t * Real.exp (n57c_h (2 * M) (g * t) / t) * Real.exp (|(e : ℝ)| * (g * t))) *
          (|C₀| * Real.exp (|C₁| * (g * t)) * t ^ (J + 2) + |C₀| / t ^ p *
            Real.exp (|C₁| * (g * t)) *
            Real.exp ((n75_W α b (2 * M * (g * t)) + n75_κ0 α) / ((2 * M : ℝ) ^ 2 * t))) :=
          mul_le_mul hTg hR' (norm_nonneg _) (by positivity)
      _ = CT * |C₀| * t ^ (J + 1) * (Real.exp (n57c_h (2 * M) (g * t) / t) *
            (Real.exp (|(e : ℝ)| * (g * t)) * Real.exp (|C₁| * (g * t)))) +
          CT * |C₀| / t ^ (p + 1) * (Real.exp (n57c_h (2 * M) (g * t) / t) *
            Real.exp ((n75_W α b (2 * M * (g * t)) + n75_κ0 α) / ((2 * M : ℝ) ^ 2 * t)) *
            (Real.exp (|(e : ℝ)| * (g * t)) * Real.exp (|C₁| * (g * t)))) := by
          rw [pow_succ]; field_simp; ring
      _ = CT * |C₀| * t ^ (J + 1) * (Real.exp (n57c_h (2 * M) (g * t) / t) *
            Real.exp (c * (g * t))) +
          CT * |C₀| / t ^ (p + 1) * (Real.exp (n57c_h (2 * M) (g * t) / t) *
            Real.exp ((n75_W α b (2 * M * (g * t)) + n75_κ0 α) / ((2 * M : ℝ) ^ 2 * t)) *
            Real.exp (c * (g * t))) := by rw [hec]
      _ ≤ CT * |C₀| * t ^ (J + 1) * (H * KA * Real.exp (-(g * t))) +
          CT * |C₀| / t ^ (p + 1) * (X * KB * Real.exp (-(g * t))) := by
          gcongr
      _ = K * Real.exp (-(g * t)) := by rw [hK]; ring
  obtain ⟨hsum, hle⟩ := n75_m_geom_sum ht ht1 (fun g ↦ norm_nonneg _) hpt
  refine ⟨hsum, hle.trans ?_⟩
  have e : 2 * K / t = 2 * (CT * |C₀|) * KA * (t ^ J * H) +
      2 * (CT * |C₀|) * KB * (1 / t ^ (p + 2) * X) := by
    rw [hK, pow_succ, pow_succ, pow_succ, pow_succ]; field_simp
  rw [e]
  have hKA0 : 0 < KA := Real.exp_pos _
  have hKB0 : 0 < KB := Real.exp_pos _
  have h1 : 0 ≤ 2 * (CT * |C₀|) := by positivity
  have h2 : 0 ≤ t ^ J * H := by positivity
  have h3 : 0 ≤ 1 / t ^ (p + 2) * X := by positivity
  have e2 : 2 * (CT * |C₀| * (KA + KB)) * t ^ J * H +
      2 * (CT * |C₀| * (KA + KB)) / t ^ (p + 2) * X =
      2 * (CT * |C₀|) * (KA + KB) * (t ^ J * H) +
        2 * (CT * |C₀|) * (KA + KB) * (1 / t ^ (p + 2) * X) := by ring
  rw [e2]
  have h4 : 2 * (CT * |C₀|) * KA * (t ^ J * H) ≤ 2 * (CT * |C₀|) * (KA + KB) * (t ^ J * H) := by
    gcongr; linarith
  have h5 : 2 * (CT * |C₀|) * KB * (1 / t ^ (p + 2) * X) ≤
      2 * (CT * |C₀|) * (KA + KB) * (1 / t ^ (p + 2) * X) := by
    gcongr; linarith
  linarith


/-- The mirror `𝔪_h f = Σ_{h,g≥0} σ^h σ′^g q^{E(h,g)}(−q)_h/(−q)_g`,
`E(h, g) = ((α − 1)h² + (2α − 1 − δ)h)/2 − bhg + g² + (e − b)g` (`ε = 2e`). -/
def n75_p_mir182 (ζ : ℂ) (t : ℝ) (σ' : ℂ) (e α δ b : ℤ) (σ : ℂ) : ℂ :=
  n74_b_f ζ t σ σ' (α - 1) (-b) 2 (2 * α - 1 - δ) (2 * e - 2 * b) (-1) 1

/-- **The relation (M)**: `σ′^g T_g(ε) c_{h+1}(g) = 2σq^{(α−δ)/2}·term_{𝔪f}(h, g)`. -/
lemma n75_p_relM (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (hα : Odd α) (hδ : Odd δ)
    {t : ℝ} (ht : 0 < t) (σ σ' : ℂ) (e : ℤ) (h g : ℕ) :
    σ' ^ g * n74_a_T ζ t e g * n75_c α δ b σ (ζ * cexp (-(t : ℂ))) g (h + 1) =
      2 * σ * (ζ * cexp (-(t : ℂ))) ^ ((α - δ) / 2) *
        n74_b_term ζ t σ σ' (α - 1) (-b) 2 (2 * α - 1 - δ) (2 * e - 2 * b) (-1) 1 (h, g) := by
  set q := ζ * cexp (-(t : ℂ)) with hq
  have hq0 : q ≠ 0 := n74_a_q_ne hζ hM t
  have hpoch : qPochhammer (-q) q g ≠ 0 := n55d_negPoch_ne (n75_m_norm_q_lt hζ hM ht) g
  have hE : ((g : ℤ) ^ 2 + e * g) + (n75_E0 α δ (h + 1) - b * ((h + 1 : ℕ) : ℤ) * g) =
      (α - δ) / 2 + kf_E (α - 1) (-b) 2 (2 * α - 1 - δ) (2 * e - 2 * b) h g := by
    have h1 := n75_p_E0_two hα hδ (h + 1)
    have had : Even (α - 1 - (2 * α - 1 - δ)) := by
      obtain ⟨a, rfl⟩ := hα; obtain ⟨d, rfl⟩ := hδ; exact ⟨d - a, by ring⟩
    have hce : Even ((2 : ℤ) - (2 * e - 2 * b)) := ⟨1 - e + b, by ring⟩
    have h2 := kf_two_E (b := -b) had hce (h : ℤ) (g : ℤ)
    have h3 : 2 * ((α - δ) / 2) = α - δ := by
      apply Int.mul_ediv_cancel'
      obtain ⟨a, rfl⟩ := hα; obtain ⟨d, rfl⟩ := hδ; exact ⟨a - d, by ring⟩
    have : 2 * (((g : ℤ) ^ 2 + e * g) + (n75_E0 α δ (h + 1) - b * ((h + 1 : ℕ) : ℤ) * g)) =
        2 * ((α - δ) / 2 + kf_E (α - 1) (-b) 2 (2 * α - 1 - δ) (2 * e - 2 * b) h g) := by
      push_cast at h1 ⊢
      linear_combination h1 - h3 - h2
    exact mul_left_cancel₀ two_ne_zero this
  have hqq : q ^ ((g : ℤ) ^ 2 + e * g) * q ^ (n75_E0 α δ (h + 1) - b * ((h + 1 : ℕ) : ℤ) * g) =
      q ^ ((α - δ) / 2) * q ^ kf_E (α - 1) (-b) 2 (2 * α - 1 - δ) (2 * e - 2 * b) h g := by
    rw [← zpow_add₀ hq0, ← zpow_add₀ hq0, hE]
  unfold n74_a_T n75_c n74_b_term n74_b_F
  simp only [Nat.add_sub_cancel, neg_neg, zpow_one, zpow_neg_one]
  rw [← hq]
  rw [div_eq_mul_inv]
  linear_combination (2 * σ ^ h * σ * σ' ^ g * qPochhammer (-q) q h *
    (qPochhammer (-q) q g)⁻¹) * hqq


/-- **The identity**: `f + 2σq^{(α−δ)/2}𝔪_h f = Σ_g σ′^g T_g R_g + 2σq^{(α−δ)/2}·(the part of
𝔪_h f with h ≥ L)`, `R_g = I_g + Σ_{j=1}^{L} c_j(g)`. -/
lemma n75_p_mir_split (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (hα : Odd α) (hδ : Odd δ)
    {t : ℝ} (ht : 0 < t) (σ σ' : ℂ) (e : ℤ) (L : ℕ)
    (hF : Summable (fun g : ℕ ↦ σ' ^ g * n74_a_T ζ t e g *
      (n75_I α δ b σ (ζ * cexp (-(t : ℂ))) g +
        ∑ j ∈ Icc 1 L, n75_c α δ b σ (ζ * cexp (-(t : ℂ))) g j)))
    (hG : ∀ j ∈ Icc 1 L, Summable (fun g : ℕ ↦
      σ' ^ g * n74_a_T ζ t e g * n75_c α δ b σ (ζ * cexp (-(t : ℂ))) g j))
    (hm : Summable (n74_b_term ζ t σ σ' (α - 1) (-b) 2 (2 * α - 1 - δ) (2 * e - 2 * b) (-1) 1)) :
    n75_m_f182 ζ t σ' e α δ b σ + 2 * σ * (ζ * cexp (-(t : ℂ))) ^ ((α - δ) / 2) *
        n75_p_mir182 ζ t σ' e α δ b σ =
      ∑' g : ℕ, σ' ^ g * n74_a_T ζ t e g * (n75_I α δ b σ (ζ * cexp (-(t : ℂ))) g +
        ∑ j ∈ Icc 1 L, n75_c α δ b σ (ζ * cexp (-(t : ℂ))) g j) +
      2 * σ * (ζ * cexp (-(t : ℂ))) ^ ((α - δ) / 2) *
        ∑' p : ℕ × ℕ, {p : ℕ × ℕ | L ≤ p.1}.indicator
          (n74_b_term ζ t σ σ' (α - 1) (-b) 2 (2 * α - 1 - δ) (2 * e - 2 * b) (-1) 1) p := by
  set q := ζ * cexp (-(t : ℂ)) with hq
  set T' : ℕ → ℂ := fun g ↦ σ' ^ g * n74_a_T ζ t e g with hT'
  set mt := n74_b_term ζ t σ σ' (α - 1) (-b) 2 (2 * α - 1 - δ) (2 * e - 2 * b) (-1) 1 with hmt
  set κ := 2 * σ * q ^ ((α - δ) / 2) with hκ
  set A : Set (ℕ × ℕ) := {p | p.1 < L} with hA
  set B : Set (ℕ × ℕ) := {p | L ≤ p.1} with hB
  -- `f`
  have hTI : ∀ g, σ' ^ g * n74_a_T ζ t e g * n75_I α δ b σ q g =
      σ' ^ g * n74_a_T ζ t e g * (n75_I α δ b σ q g + ∑ j ∈ Icc 1 L, n75_c α δ b σ q g j) -
        ∑ j ∈ Icc 1 L, σ' ^ g * n74_a_T ζ t e g * n75_c α δ b σ q g j := by
    intro g; rw [mul_add, Finset.mul_sum]; ring
  have hf : n75_m_f182 ζ t σ' e α δ b σ =
      ∑' g : ℕ, σ' ^ g * n74_a_T ζ t e g * (n75_I α δ b σ q g +
        ∑ j ∈ Icc 1 L, n75_c α δ b σ q g j) -
      ∑ j ∈ Icc 1 L, ∑' g : ℕ, σ' ^ g * n74_a_T ζ t e g * n75_c α δ b σ q g j := by
    unfold n75_m_f182
    simp only [← hq]
    simp_rw [hTI]
    rw [hF.tsum_sub (summable_sum hG), Summable.tsum_finsetSum hG]
  -- `𝔪f`, split at `h = L`
  have hsplit : ∀ p, mt p = A.indicator mt p + B.indicator mt p := by
    intro p
    simp only [hA, hB, Set.indicator, Set.mem_setOf_eq]
    split_ifs with h1 h2 h2 <;> first | omega | simp
  have hmir : n75_p_mir182 ζ t σ' e α δ b σ = ∑' p, A.indicator mt p + ∑' p, B.indicator mt p := by
    unfold n75_p_mir182 n74_b_f
    rw [← (hm.indicator A).tsum_add (hm.indicator B)]
    exact tsum_congr hsplit
  have hhead : ∑' p, A.indicator mt p = ∑ h ∈ range L, ∑' g : ℕ, mt (h, g) := by
    rw [(hm.indicator A).tsum_prod' fun h ↦ (hm.indicator A).prod_factor h]
    have e1 : ∀ h : ℕ, ∑' g : ℕ, A.indicator mt (h, g) =
        if h < L then ∑' g : ℕ, mt (h, g) else 0 := by
      intro h
      by_cases hh : h < L
      · rw [if_pos hh]; exact tsum_congr fun g ↦ by simp [hA, Set.indicator, hh]
      · rw [if_neg hh]; simp [hA, Set.indicator, hh]
    simp_rw [e1]
    rw [tsum_eq_sum (s := range L) (fun h hh ↦ by rw [mem_range] at hh; rw [if_neg hh])]
    exact Finset.sum_congr rfl fun h hh ↦ by rw [if_pos (mem_range.1 hh)]
  have hhead2 : κ * ∑ h ∈ range L, ∑' g : ℕ, mt (h, g) =
      ∑ j ∈ Icc 1 L, ∑' g : ℕ, σ' ^ g * n74_a_T ζ t e g * n75_c α δ b σ q g j := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun h ↦ h + 1) (fun j ↦ j - 1) ?_ ?_ ?_ ?_ ?_
    · intro h hh; simp only [mem_range, mem_Icc] at hh ⊢; omega
    · intro j hj; simp only [mem_range, mem_Icc] at hj ⊢; omega
    · intro h _; simp
    · intro j hj; simp only [mem_Icc] at hj; omega
    · intro h _
      rw [← tsum_mul_left]
      exact tsum_congr fun g ↦ (n75_p_relM hζ hM hα hδ ht σ σ' e h g).symm
  rw [hf, hmir, hhead]
  linear_combination hhead2


lemma n75_p_exp_max_le (a b T : ℝ) :
    Real.exp (max a b / T) ≤ Real.exp (a / T) + Real.exp (b / T) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; linarith [Real.exp_pos (a / T)]
  · rw [max_eq_left h]; linarith [Real.exp_pos (b / T)]

/-- `H_even = H` of Lemma P168 for the form `(α − 1, −b, 2)` with the factors `(−q)_h`,
`1/(−q)_g`, and the bound on the region `U ≥ U₀`. -/
lemma n75_p_H_tail {M : ℕ} (hM : 0 < M) {α b : ℤ} (hα : 2 ≤ α) (hb : b ≤ 1) {U₀ : ℝ}
    (hU₀ : 0 ≤ U₀) (U V : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V) (hUU : U₀ ≤ U) :
    n74_b_H (2 * M) (α - 1) (-b) 2 (-1) 1 U V ≤ π ^ 2 / 15 - n55c_D U₀ := by
  have hev : Even (2 * M) := even_two_mul M
  have e : n74_b_H (2 * M) (α - 1) (-b) 2 (-1) 1 U V = n55c_H ((α : ℝ) - 1) (-(b : ℝ)) U V := by
    simp only [n74_b_H, n74_b_w, hev, if_true, n74_b_Q, n55c_H, n55c_A, n57c_A]
    push_cast
    ring
  rw [e]
  have h1 : (1 : ℝ) ≤ (α : ℝ) - 1 := by
    have : (2 : ℝ) ≤ α := by exact_mod_cast hα
    linarith
  have h2 : (-1 : ℝ) ≤ -(b : ℝ) := by
    have : (b : ℝ) ≤ 1 := by exact_mod_cast hb
    linarith
  have hH := n55c_H_le h1 h2 hU hV
  have hD := n55c_D_strictMonoOn.monotoneOn (Set.mem_Ici.2 hU₀) (Set.mem_Ici.2 hU) hUU
  linarith

set_option maxHeartbeats 1000000 in
-- the final estimate combines four bounds
/-- **v182 Theorem 191** (the mirror, growing functions): for
`f = Σ_{g,h≥0} σ′^g σ^h q^{g²+εg/2+bgh+(αh²+δh)/2}/((−q)_g(−q)_h)` with `b = ±1` and `S < π²/15`,
and its mirror `𝔪_h f`, at every primitive root of unity `ζ` of even order `N = 2M`,
`q = ζe^{−t}`: `(f + 2σq^{(α−δ)/2}·𝔪_h f)/E = O(t^J)` for every `J`.

Scope: `f` is `n75_m_f182` (the iterated sum `Σ_g σ′^g T_g(ε)·I_g`, `ε = 2e`), `𝔪_h f` is
`n75_p_mir182` (the double sum with the factors `(−q)_h`, `1/(−q)_g`, the coefficients
`(α − 1, 2α − 1 − δ)`, the coupling `−b` and `ε − 2b`), `E = n74_a_E` as in Theorem 161 of v168;
`S < π²/15` is `n75_m_Shyp α b s` with `s < π²/15`; `α ≥ 3` odd (the mirror converges for
`α ≥ 3`), `δ` odd, `σ, σ′ = ±1`; the bound holds for `0 < t ≤ t₀`. The size of `f` and `𝔪_h f`
(of the size of `E`) is Theorem 182 (`n75_p_thm182`) and is not repeated here.
[formalises: v182 Theorem 191] -/
theorem n75_p_thm191 (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (hα3 : 3 ≤ α) (hα : Odd α)
    (hδ : Odd δ) {σ σ' : ℂ} (hσ : σ ^ 2 = 1) (hσ' : σ' = 1 ∨ σ' = -1) (hb : b = 1 ∨ b = -1)
    {s : ℝ} (hs : s < π ^ 2 / 15) (hS : n75_m_Shyp α b s) (e : ℤ) (J : ℕ) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖(n75_m_f182 ζ t σ' e α δ b σ + 2 * σ * (ζ * cexp (-(t : ℂ))) ^ ((α - δ) / 2) *
        n75_p_mir182 ζ t σ' e α δ b σ) / n74_a_E M ζ t‖ ≤ C * t ^ J := by
  have hσ1 : σ = 1 ∨ σ = -1 := sq_eq_one_iff.1 hσ
  have hnσ : ‖σ‖ = 1 := n75_m_norm_sigma hσ
  have hnσ' : ‖σ'‖ = 1 := by rcases hσ' with rfl | rfl <;> simp
  have hb2 : b ^ 2 < 2 * α := by rcases hb with rfl | rfl <;> omega
  have hbpd : (-b) ^ 2 < (α - 1) * 2 := by rcases hb with rfl | rfl <;> norm_num <;> omega
  have hb1 : b ≤ 1 := by rcases hb with rfl | rfl <;> omega
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨C1, s', p, hs', hrem⟩ := n75_p_rem_sumJ hζ hM (by omega) hα hδ hσ hnσ' hb2 hs hS e (J + 2)
  obtain ⟨CP, hCP, hP⟩ := n74_b_lemmaP167 (N := 2 * M) (by omega) hζ hσ1 hσ' (2 * α - 1 - δ)
    (2 * e - 2 * b) (a := α - 1) (b := -b) (c := 2) (by omega) (by norm_num) hbpd
    (ε₁ := -1) (ε₂ := 1) (Or.inr rfl) (Or.inl rfl) (K := 1) one_pos
  obtain ⟨cE, t₀, hcE, ht₀, hEl⟩ := n74_a_E_lower hζ hM
  set NN : ℝ := (2 * (M : ℝ)) ^ 2 with hNN
  have hNN0 : 0 < NN := by positivity
  set Hx : ℝ := π ^ 2 / 15 with hHx
  have ha1 : 0 < (Hx - s') / NN := div_pos (by linarith) hNN0
  obtain ⟨Ce1, hCe1, hCe1'⟩ := n75_m_exp_neg_div_le ha1 (J + p + 1)
  have ha2 : 0 < 1 / NN := by positivity
  obtain ⟨Ce2, hCe2, hCe2'⟩ := n75_m_exp_neg_div_le ha2 (J + 5)
  set Kq : ℝ := 2 * Real.exp |(((α - δ) / 2 : ℤ) : ℝ)| with hKq
  set L : ℕ := 2 * M * (J + 2 + 3) with hL
  set D5 : ℝ := (NN * (J + 5)) ^ (J + 5) with hD5
  refine ⟨|C1| / cE + |C1| * Ce1 / cE + Kq * CP * D5 / cE + Kq * CP * Ce2 / cE, min t₀ 1,
    lt_min ht₀ one_pos, fun t ht htt ↦ ?_⟩
  have ht1 : t ≤ 1 := htt.trans (min_le_right _ _)
  have htt0 : t ≤ t₀ := htt.trans (min_le_left _ _)
  set q := ζ * cexp (-(t : ℂ)) with hq
  set T : ℝ := NN * t with hT
  have hT0 : 0 < T := by positivity
  obtain ⟨hsumF, hleF⟩ := hrem t ht ht1
  have hG : ∀ j ∈ Icc 1 L, Summable (fun g : ℕ ↦
      σ' ^ g * n74_a_T ζ t e g * n75_c α δ b σ q g j) := fun j hj ↦
    (n75_m_Tc_summable hζ hM hnσ hnσ' e j (by rw [mem_Icc] at hj; omega) ht ht1).of_norm
  -- the tail of the mirror
  set U₀ : ℝ := ((2 * M : ℕ) : ℝ) * ((L : ℝ) * t) with hU₀
  have hU₀0 : 0 < U₀ := by
    have : (0 : ℝ) < L := by rw [hL]; push_cast; positivity
    positivity
  have hU₀T : U₀ = T * (J + 5) := by
    rw [hU₀, hT, hNN, hL]; push_cast; ring
  obtain ⟨hmsum, hmle⟩ := hP {x : ℝ × ℝ | U₀ ≤ x.1} (π ^ 2 / 15 - n55c_D U₀)
    (fun U V hU hV hS' ↦ n75_p_H_tail hM (by omega) hb1 hU₀0.le U V hU hV hS') t ht ht1
  have hid := n75_p_mir_split hζ hM hα hδ ht σ σ' e L hsumF.of_norm hG hmsum.of_norm
  set mt := n74_b_term ζ t σ σ' (α - 1) (-b) 2 (2 * α - 1 - δ) (2 * e - 2 * b) (-1) 1 with hmt
  set B : Set (ℕ × ℕ) := {p : ℕ × ℕ | L ≤ p.1} with hB
  have hsumB : Summable (fun p ↦ ‖B.indicator mt p‖) :=
    (hmsum.indicator B).congr fun p ↦ (norm_indicator_eq_indicator_norm (f := mt) p).symm
  have htail : ‖∑' p, B.indicator mt p‖ ≤
      CP / t ^ 4 * Real.exp (max (π ^ 2 / 15 - n55c_D U₀) (-1) / (((2 * M : ℕ) : ℝ) ^ 2 * t)) := by
    refine (norm_tsum_le_tsum_norm hsumB).trans (le_trans ?_ hmle)
    refine Summable.tsum_le_tsum (fun p ↦ ?_) hsumB (hmsum.indicator _)
    rw [norm_indicator_eq_indicator_norm]
    refine Set.indicator_le_indicator_of_subset (fun p hp ↦ ?_) (fun _ ↦ norm_nonneg _) p
    simp only [hB, Set.mem_setOf_eq] at hp
    simp only [Set.mem_setOf_eq]
    rw [hU₀]
    have : (L : ℝ) ≤ p.1 := by exact_mod_cast hp
    gcongr
  -- the norm of `f + κ𝔪f`
  have hκ : ‖2 * σ * q ^ ((α - δ) / 2)‖ ≤ Kq := by
    rw [norm_mul, norm_mul, hnσ, mul_one, hKq, Complex.norm_ofNat]
    gcongr
    exact n75_norm_zpow_le (hζ.norm'_eq_one (by omega)) ht ht1 _
  have hX : ‖n75_m_f182 ζ t σ' e α δ b σ + 2 * σ * q ^ ((α - δ) / 2) *
      n75_p_mir182 ζ t σ' e α δ b σ‖ ≤
      (C1 * t ^ (J + 2) * Real.exp (n74_a_H M / t) +
        C1 / t ^ p * Real.exp (s' / ((2 * M : ℝ) ^ 2 * t))) +
      Kq * (CP / t ^ 4 * Real.exp (max (π ^ 2 / 15 - n55c_D U₀) (-1) /
        (((2 * M : ℕ) : ℝ) ^ 2 * t))) := by
    rw [hid]
    refine (norm_add_le _ _).trans (add_le_add ((norm_tsum_le_tsum_norm hsumF).trans hleF) ?_)
    rw [norm_mul]
    exact mul_le_mul hκ htail (norm_nonneg _) (by positivity)
  -- the exponentials
  set Y : ℝ := Real.exp (Hx / T) with hY
  have hY1 : 1 ≤ Y := Real.one_le_exp (by positivity)
  have hH : n74_a_H M / t = Hx / T := by
    rw [hHx, hT, hNN]; unfold n74_a_H; push_cast; field_simp
  have hNsq : (((2 * M : ℕ) : ℝ) ^ 2 * t) = T := by rw [hT, hNN]; push_cast; ring
  have hNsq' : ((2 * M : ℝ) ^ 2 * t) = T := by rw [hT, hNN]
  rw [hH, hNsq', hNsq] at hX
  have hs'e : Real.exp (s' / T) ≤ Y * (Ce1 * t ^ (J + p + 1)) := by
    have e1 : s' / T = Hx / T + -((Hx - s') / NN / t) := by rw [hT]; field_simp; ring
    rw [e1, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (hCe1' t ht) (Real.exp_pos _).le
  have hm1 : Real.exp (-1 / T) ≤ Y * (Ce2 * t ^ (J + 5)) := by
    have e1 : -1 / T = -(1 / NN / t) := by rw [hT]; field_simp
    rw [e1]
    have := hCe2' t ht
    have : 0 ≤ Ce2 * t ^ (J + 5) := by positivity
    nlinarith
  have hD : Real.exp ((π ^ 2 / 15 - n55c_D U₀) / T) ≤ Y * (D5 * t ^ (J + 5)) := by
    have e1 : (π ^ 2 / 15 - n55c_D U₀) / T = Hx / T + -(n55c_D U₀ / T) := by ring
    rw [e1, Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hDge := n55c_D_ge hU₀0
    have h1 : -(n55c_D U₀ / T) ≤ (J + 5 : ℝ) * Real.log U₀ := by
      rw [one_div, Real.log_inv] at hDge
      set lU := Real.log U₀ with hlU
      have h2 : -(n55c_D U₀) ≤ U₀ * lU := by linarith
      have e : U₀ * lU = T * ((J + 5) * lU) := by rw [hU₀T]; ring
      have e2 : -(n55c_D U₀ / T) = (-(n55c_D U₀)) / T := by ring
      rw [e2, div_le_iff₀ hT0]
      linarith
    calc Real.exp (-(n55c_D U₀ / T)) ≤ Real.exp ((J + 5 : ℝ) * Real.log U₀) := Real.exp_le_exp.2 h1
      _ = U₀ ^ (J + 5) := by
          rw [show ((J : ℝ) + 5) = ((J + 5 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul,
            Real.exp_log hU₀0]
      _ = D5 * t ^ (J + 5) := by rw [hU₀T, hD5, hT, ← mul_pow]; push_cast; ring
  have hmax := n75_p_exp_max_le (π ^ 2 / 15 - n55c_D U₀) (-1) T
  -- dividing by `E`
  have hEt := hEl t ht htt0
  rw [hH] at hEt
  have hden : 0 < cE * t * Y := by positivity
  rw [norm_div]
  refine (div_le_div_of_nonneg_left (norm_nonneg _) hden hEt).trans ?_
  rw [div_le_iff₀ hden]
  refine hX.trans ?_
  have hpJ : t ^ (J + p + 1) = t ^ J * t ^ p * t := by rw [pow_add, pow_add, pow_one]
  have h5 : t ^ (J + 5) = t ^ J * t ^ 4 * t := by rw [show J + 5 = J + 4 + 1 by ring, pow_add,
    pow_add, pow_one]
  have htJ : t ^ (J + 2) = t ^ J * t * t := by rw [pow_add]; ring
  have htp : 0 < t ^ p := by positivity
  have ht4 : 0 < t ^ 4 := by positivity
  have hJ0 : 0 ≤ t ^ J := by positivity
  have hKq0 : 0 ≤ Kq := by positivity
  -- term by term
  have T1 : C1 * t ^ (J + 2) * Y ≤ |C1| / cE * t ^ J * (cE * t * Y) := by
    rw [htJ]
    have e1 : |C1| / cE * t ^ J * (cE * t * Y) = |C1| * t ^ J * t * Y := by
      field_simp
    rw [e1]
    have h1 : C1 * (t ^ J * t * t) * Y ≤ |C1| * (t ^ J * t * t) * Y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
        (by positivity)
    have h2 : |C1| * t ^ J * t * Y * t ≤ |C1| * t ^ J * t * Y :=
      mul_le_of_le_one_right (by positivity) ht1
    have e2 : |C1| * (t ^ J * t * t) * Y = |C1| * t ^ J * t * Y * t := by ring
    linarith
  have T2 : C1 / t ^ p * Real.exp (s' / T) ≤ |C1| * Ce1 / cE * t ^ J * (cE * t * Y) := by
    have : C1 / t ^ p * Real.exp (s' / T) ≤ |C1| / t ^ p * (Y * (Ce1 * t ^ (J + p + 1))) := by
      gcongr; exact le_abs_self _
    refine this.trans (le_of_eq ?_)
    rw [hpJ]; field_simp
  have T3 : Kq * (CP / t ^ 4 * Real.exp (max (π ^ 2 / 15 - n55c_D U₀) (-1) / T)) ≤
      Kq * CP * D5 / cE * t ^ J * (cE * t * Y) + Kq * CP * Ce2 / cE * t ^ J * (cE * t * Y) := by
    have : Kq * (CP / t ^ 4 * Real.exp (max (π ^ 2 / 15 - n55c_D U₀) (-1) / T)) ≤
        Kq * (CP / t ^ 4 * (Y * (D5 * t ^ (J + 5)) + Y * (Ce2 * t ^ (J + 5)))) := by
      gcongr; exact hmax.trans (add_le_add hD hm1)
    refine this.trans (le_of_eq ?_)
    rw [h5]; field_simp
  have hsum : (|C1| / cE + |C1| * Ce1 / cE + Kq * CP * D5 / cE + Kq * CP * Ce2 / cE) * t ^ J *
      (cE * t * Y) = |C1| / cE * t ^ J * (cE * t * Y) + |C1| * Ce1 / cE * t ^ J * (cE * t * Y) +
        (Kq * CP * D5 / cE * t ^ J * (cE * t * Y) + Kq * CP * Ce2 / cE * t ^ J * (cE * t * Y)) := by
    ring
  rw [hsum]
  linarith

end MockTheta.N75
