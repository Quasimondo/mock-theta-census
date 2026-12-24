module

public import MockTheta.N75PH
import Mathlib.Tactic

/-!
# v179 Theorem 183 (b)

`n75_p_thm183b`: if `S° < 0`, then `f = Σ_{j,j′=1}^{NJ} c_{j,j′} + O(t^J)` for every `J ≥ 0`
(the hypothesis `n75_H183b` of Theorem 184).
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.V189

variable {M : ℕ} {ζ : ℂ}

lemma n75_p_odd_sub {ε : ℤ} (hε : Odd ε) (b : ℤ) (j : ℕ) : Odd (ε - 2 * b * j) := by
  obtain ⟨e, rfl⟩ := hε
  exact ⟨e - b * j, by ring⟩

lemma n75_p_norm_sign {σ : ℂ} (hσ : σ ^ 2 = 1) : ‖σ‖ = 1 := by
  have h : ‖σ‖ ^ 2 = 1 := by rw [← norm_pow, hσ, norm_one]
  have h0 := norm_nonneg σ
  nlinarith

lemma n75_p_div_le {M J₁ : ℕ} (hM : 0 < M) {j : ℕ} (hj : 2 * M * J₁ < j) :
    J₁ ≤ (j - 1 + M) / (2 * M) := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  have : J₁ * (2 * M) = 2 * M * J₁ := by ring
  rw [this]
  generalize 2 * M * J₁ = X at *
  omega

/-- **The limit of the blocks.** With `Z = Σ_{j,j′ ≤ NJ} c_{j,j′} + Σ_j c_j I(γ, ε − 2bj, σ′)
+ Σ_{j′} c′_{j′} I(α, δ − 2bj′, σ) + f`: `|Z| ≤ N²·(bound of one block)`. -/
theorem n75_p_limit (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {α δ b γ ε : ℤ} (hα1 : 1 ≤ α)
    (hγ1 : 1 ≤ γ) (hb : b ^ 2 < α * γ) (hα : Odd α) (hδ : Odd δ) (hγ : Odd γ) (hε : Odd ε)
    {σ σ' : ℂ} (hσ : σ ^ 2 = 1) (hσ' : σ' ^ 2 = 1) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (J : ℕ)
    {Bm E : ℝ}
    (hE : ∀ K : ℕ, ∀ r r' : ℕ, r < 2 * M → r' < 2 * M →
      ‖∑ k ∈ range (K + 1), ∑ l ∈ range (K + 1), (-1 : ℂ) ^ k * (-1) ^ l *
          n75_p_G M ζ α δ b γ ε σ σ' t r r' ((k : ℂ) - J) ((l : ℂ) - J)‖ ≤
        Bm + E * Real.exp (-max ((2 * M : ℝ) ^ 2 * t * ((K : ℝ) + 1 / 2 - J)) 0) ^ 2) :
    ‖∑ p ∈ Icc 1 (2 * M * J) ×ˢ Icc 1 (2 * M * J),
          n75_cc α δ b γ ε σ σ' (ζ * cexp (-(t : ℂ))) p.1 p.2 +
        ∑ j ∈ Icc 1 (2 * M * J), n75_c α δ 0 σ (ζ * cexp (-(t : ℂ))) 0 j *
          n75_I γ (ε - 2 * b * j) 0 σ' (ζ * cexp (-(t : ℂ))) 0 +
        ∑ j' ∈ Icc 1 (2 * M * J), n75_c γ ε 0 σ' (ζ * cexp (-(t : ℂ))) 0 j' *
          n75_I α (δ - 2 * b * j') 0 σ (ζ * cexp (-(t : ℂ))) 0 +
        n75_fH α δ b γ ε σ σ' (ζ * cexp (-(t : ℂ)))‖ ≤ (2 * M : ℝ) ^ 2 * Bm := by
  set q := ζ * cexp (-(t : ℂ)) with hq
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set T : ℝ := (2 * M : ℝ) ^ 2 * t with hT
  have hT0 : 0 < T := by positivity
  set F : ℕ → ℂ := fun K ↦ ∑ r ∈ range (2 * M), ∑ r' ∈ range (2 * M),
    ∑ k ∈ range (J + K + 1), ∑ l ∈ range (J + K + 1),
      (-1 : ℂ) ^ k * (-1) ^ l * n75_p_G M ζ α δ b γ ε σ σ' t r r' ((k : ℂ) - J) ((l : ℂ) - J)
    with hF
  have hlim : Tendsto F atTop (𝓝 (∑ p ∈ Icc 1 (2 * M * J) ×ˢ Icc 1 (2 * M * J),
          n75_cc α δ b γ ε σ σ' q p.1 p.2 +
        ∑ j ∈ Icc 1 (2 * M * J), n75_c α δ 0 σ q 0 j * n75_I γ (ε - 2 * b * j) 0 σ' q 0 +
        ∑ j' ∈ Icc 1 (2 * M * J), n75_c γ ε 0 σ' q 0 j' * n75_I α (δ - 2 * b * j') 0 σ q 0 +
        n75_fH α δ b γ ε σ σ' q)) := by
    refine Tendsto.congr (fun K ↦ (n75_p_decomp hζ hM b hα hδ hγ hε hσ hσ' ht J K).symm) ?_
    refine ((tendsto_const_nhds.add ?_).add ?_).add ?_
    · refine tendsto_finsetSum _ fun j _ ↦ tendsto_const_nhds.mul ?_
      exact n75_p_tI_tendsto hζ hM hγ1 hγ (n75_p_odd_sub hε b j) hσ' ht ht1
    · refine tendsto_finsetSum _ fun j' _ ↦ tendsto_const_nhds.mul ?_
      exact n75_p_tI_tendsto hζ hM hα1 hα (n75_p_odd_sub hδ b j') hσ ht ht1
    · exact n75_p_fH_tendsto (n75_p_tH_summable hζ hM hα1 hγ1 hb hα hδ hγ hε hσ hσ' ht ht1)
        (2 * M) (by omega)
  set ω : ℕ → ℝ := fun K ↦ Real.exp (-max ((2 * M : ℝ) ^ 2 * t * (((J + K : ℕ) : ℝ) + 1 / 2 - J))
    0) with hω
  have hω0 : Tendsto (fun K ↦ ω K ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun K : ℕ ↦ Real.exp (-(T * K))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hT0)
    refine squeeze_zero (fun K ↦ sq_nonneg _) (fun K ↦ ?_) h1
    have hpos : 0 ≤ ω K := (Real.exp_pos _).le
    have hle1 : ω K ≤ 1 := Real.exp_le_one_iff.2 (by simp)
    have h2 : ω K ≤ Real.exp (-(T * K)) := by
      rw [hω]
      apply Real.exp_le_exp.2
      apply neg_le_neg
      refine le_trans ?_ (le_max_left _ _)
      push_cast
      rw [hT]
      have : (0 : ℝ) ≤ (2 * M : ℝ) ^ 2 * t := by positivity
      nlinarith
    nlinarith
  have hbd : ∀ K, ‖F K‖ ≤ (2 * M : ℝ) ^ 2 * Bm + (2 * M : ℝ) ^ 2 * (E * ω K ^ 2) := by
    intro K
    calc ‖F K‖ ≤ ∑ r ∈ range (2 * M), ‖∑ r' ∈ range (2 * M),
          ∑ k ∈ range (J + K + 1), ∑ l ∈ range (J + K + 1),
          (-1 : ℂ) ^ k * (-1) ^ l * n75_p_G M ζ α δ b γ ε σ σ' t r r' ((k : ℂ) - J)
            ((l : ℂ) - J)‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ range (2 * M), ∑ r' ∈ range (2 * M), ‖∑ k ∈ range (J + K + 1),
          ∑ l ∈ range (J + K + 1), (-1 : ℂ) ^ k * (-1) ^ l *
            n75_p_G M ζ α δ b γ ε σ σ' t r r' ((k : ℂ) - J) ((l : ℂ) - J)‖ :=
          sum_le_sum fun r _ ↦ norm_sum_le _ _
      _ ≤ ∑ r ∈ range (2 * M), ∑ r' ∈ range (2 * M), (Bm + E * ω K ^ 2) :=
          sum_le_sum fun r hr ↦ sum_le_sum fun r' hr' ↦
            hE (J + K) r r' (mem_range.1 hr) (mem_range.1 hr')
      _ = _ := by
          simp only [sum_const, card_range, nsmul_eq_mul]
          push_cast
          ring
  have hbl : Tendsto (fun K ↦ (2 * M : ℝ) ^ 2 * Bm + (2 * M : ℝ) ^ 2 * (E * ω K ^ 2)) atTop
      (𝓝 ((2 * M : ℝ) ^ 2 * Bm + (2 * M : ℝ) ^ 2 * (E * 0))) :=
    tendsto_const_nhds.add ((hω0.const_mul E).const_mul _)
  have := le_of_tendsto_of_tendsto' hlim.norm hbl hbd
  simpa using this

/-- **v179 Theorem 183 (b)**: if `S° < 0`, then for every `J ≥ 0`
`f = Σ_{j,j′=1}^{NJ} c_{j,j′} + O(t^J)`, `f = Σ_{m,n≥0} σ^m σ′^n q^{E(m,n)}/((−q)_m(−q)_n)`.

Scope: `ζ` a primitive root of unity of even order `N = 2M`, `q = ζe^{−t}`, `0 < t ≤ 1`;
`α, γ ≥ 1` odd, `δ, ε` odd, `αγ > b²`, `σ, σ′ = ±1` (stated as `σ² = σ′² = 1`), as in the
notation of v179; `S°` is `n75_p_Sdeg` (`S_HH` is `n75_p_SHH`, `W` is `n75_Walpha`); the statement
is the hypothesis `n75_H183b` of Theorem 184. The bounds on `c_{j,j′}` are `n75_thm183_bounds`.
The proof follows the text: the residue theorem in both variables on the rectangles with the
horizontal sides at `|Im| = Θᵢ/(N²t)`, the parts `H × H`, `H × L`, `L × H`, `L × L`, the strips
by part (a).
[formalises: v179 Theorem 183 (b)] -/
theorem n75_p_thm183b (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {α δ b γ ε : ℤ}
    (hα1 : 1 ≤ α) (hγ1 : 1 ≤ γ) (hb : b ^ 2 < α * γ) (hα : Odd α) (hδ : Odd δ) (hγ : Odd γ)
    (hε : Odd ε) {σ σ' : ℂ} (hσ : σ ^ 2 = 1) (hσ' : σ' ^ 2 = 1) (hS : n75_p_Sdeg α b γ < 0) :
    n75_H183b M ζ α δ b γ ε σ σ' := by
  set S := n75_p_Sdeg α b γ with hSd
  have hα0 : 0 < α := by omega
  have hγ0 : 0 < γ := by omega
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hWa : n75_Walpha α ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hWc : n75_Walpha γ ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have hΨ : ∀ U U' : ℝ, 0 ≤ U → 0 ≤ U' → n75_p_Psi α b γ U U' + n75_p_kHH α b γ ≤ S :=
    fun U U' hU hU' ↦ (n75_p_le_SHH hα0 hγ0 hb hU hU').trans (le_max_left _ _)
  have hWα : ∀ U : ℝ, 0 ≤ U → -(α * U ^ 2 / 2) + n75_R U (n75_Θ0 α) + n75_κ0 α ≤ S :=
    fun U hU ↦ (n75_p_le_Walpha hα0 hU).trans hWa
  have hWγ : ∀ U : ℝ, 0 ≤ U → -(γ * U ^ 2 / 2) + n75_R U (n75_Θ0 γ) + n75_κ0 γ ≤ S :=
    fun U hU ↦ (n75_p_le_Walpha hγ0 hU).trans hWc
  obtain ⟨p₀, hblk⟩ := n75_p_block (δ := δ) (ε := ε) hζ hM hα1 hγ1 hb hσ hσ' hS hΨ hWα hWγ
  intro J₁
  set J := J₁ + p₀ + 1 with hJd
  obtain ⟨C, P, hC, hB⟩ := hblk J (by omega)
  set N := 2 * M with hNd
  -- the strips, by part (a)
  have hs1 : ∀ j : ℕ, ∃ Cj : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖n75_I γ (ε - 2 * b * j) 0 σ' (ζ * cexp (-(t : ℂ))) 0 + ∑ j' ∈ Icc 1 (2 * M * J),
        n75_c γ (ε - 2 * b * j) 0 σ' (ζ * cexp (-(t : ℂ))) 0 j'‖ ≤ Cj * t ^ J := fun j ↦
    n75_m_thm183a hζ hM hγ1 hγ (n75_p_odd_sub hε b j) hσ' (lt_of_le_of_lt hWc hS) J
  have hs2 : ∀ j' : ℕ, ∃ Cj : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖n75_I α (δ - 2 * b * j') 0 σ (ζ * cexp (-(t : ℂ))) 0 + ∑ j ∈ Icc 1 (2 * M * J),
        n75_c α (δ - 2 * b * j') 0 σ (ζ * cexp (-(t : ℂ))) 0 j‖ ≤ Cj * t ^ J := fun j' ↦
    n75_m_thm183a hζ hM hα1 hα (n75_p_odd_sub hδ b j') hσ (lt_of_le_of_lt hWa hS) J
  choose Cs1 hCs1 using hs1
  choose Cs2 hCs2 using hs2
  -- the sizes of the terms
  have hnσ := n75_p_norm_sign hσ
  have hnσ' := n75_p_norm_sign hσ'
  obtain ⟨hc1, hcc⟩ := n75_thm183_bounds hζ hM α δ b γ ε hnσ hnσ'
  obtain ⟨hc2, -⟩ := n75_thm183_bounds hζ hM γ ε b α δ hnσ' hnσ
  choose Cc1 hCc1 using hc1
  choose Cc2 hCc2 using hc2
  choose Ccc hCcc using hcc
  -- the exponentially small part
  set a : ℝ := -S / (2 * M : ℝ) ^ 2 with ha
  have ha0 : 0 < a := by rw [ha]; apply div_pos (by linarith) (by positivity)
  obtain ⟨Ce, hCe0, hCe⟩ := n75_m_exp_neg_div_le ha0 (J₁ + P)
  set sqJ := Icc 1 (2 * M * J) ×ˢ Icc 1 (2 * M * J)
  set sq1 := Icc 1 (2 * M * J₁) ×ˢ Icc 1 (2 * M * J₁)
  have hsub : sq1 ⊆ sqJ := by
    apply Finset.product_subset_product <;> apply Finset.Icc_subset_Icc le_rfl <;>
      exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨(2 * M : ℝ) ^ 2 * (C * Ce + C) +
    ∑ j ∈ Icc 1 (2 * M * J), |Cc1 j| * |Cs1 j| + ∑ j' ∈ Icc 1 (2 * M * J), |Cc2 j'| * |Cs2 j'| +
    ∑ p ∈ sqJ \ sq1, |Ccc p.1 p.2|, fun t ht ht1 ↦ ?_⟩
  set q := ζ * cexp (-(t : ℂ)) with hq
  have hq0 : q ≠ 0 := mul_ne_zero (hζ.ne_zero (by omega)) (Complex.exp_ne_zero _)
  have htJ : t ^ J ≤ t ^ J₁ := pow_le_pow_of_le_one ht.le ht1 (by omega)
  have htJ0 : 0 ≤ t ^ J₁ := by positivity
  -- the limit
  obtain ⟨E, hE⟩ := hB t ht ht1
  have hZ := n75_p_limit hζ hM hα1 hγ1 hb hα hδ hγ hε hσ hσ' ht ht1 J
    (Bm := C / t ^ P * Real.exp (S / ((2 * M : ℝ) ^ 2 * t)) + C / t ^ p₀ * (t ^ J * t ^ J))
    (E := E) (fun K r r' hr hr' ↦ hE K r r' hr hr')
  have hBm : C / t ^ P * Real.exp (S / ((2 * M : ℝ) ^ 2 * t)) + C / t ^ p₀ * (t ^ J * t ^ J) ≤
      (C * Ce + C) * t ^ J₁ := by
    have h1 : Real.exp (S / ((2 * M : ℝ) ^ 2 * t)) ≤ Ce * t ^ (J₁ + P) := by
      have e : S / ((2 * M : ℝ) ^ 2 * t) = -(a / t) := by rw [ha]; field_simp
      rw [e]; exact hCe t ht
    have h2 : C / t ^ P * Real.exp (S / ((2 * M : ℝ) ^ 2 * t)) ≤ C * Ce * t ^ J₁ := by
      calc C / t ^ P * Real.exp (S / ((2 * M : ℝ) ^ 2 * t)) ≤ C / t ^ P * (Ce * t ^ (J₁ + P)) := by
            gcongr
        _ = C * Ce * t ^ J₁ := by rw [pow_add]; field_simp
    have h3 : C / t ^ p₀ * (t ^ J * t ^ J) ≤ C * t ^ J₁ := by
      have e : C / t ^ p₀ * (t ^ J * t ^ J) = C * t ^ J₁ * (t * t ^ J) := by
        rw [hJd, pow_add, pow_add]; field_simp
      rw [e]
      have : t * t ^ J ≤ 1 := by
        have := pow_le_one₀ ht.le ht1 (n := J)
        nlinarith
      have : 0 ≤ C * t ^ J₁ := by positivity
      nlinarith [mul_nonneg ht.le (pow_nonneg ht.le J)]
    linarith
  -- the corner as products
  have hA1 : ∑ j ∈ Icc 1 (2 * M * J), n75_c α δ 0 σ q 0 j *
      ∑ j' ∈ Icc 1 (2 * M * J), n75_c γ (ε - 2 * b * j) 0 σ' q 0 j' =
      ∑ p ∈ sqJ, n75_cc α δ b γ ε σ σ' q p.1 p.2 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j' _ ↦ n75_p_cc_eq hα hδ hγ hε hq0 j j'
  have hA2 : ∑ j' ∈ Icc 1 (2 * M * J), n75_c γ ε 0 σ' q 0 j' *
      ∑ j ∈ Icc 1 (2 * M * J), n75_c α (δ - 2 * b * j') 0 σ q 0 j =
      ∑ p ∈ sqJ, n75_cc α δ b γ ε σ σ' q p.1 p.2 := by
    rw [Finset.sum_product_right]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ n75_p_cc_eq_swap hα hδ hγ hε hq0 j j'
  have hA3 : ∑ p ∈ sqJ, n75_cc α δ b γ ε σ σ' q p.1 p.2 =
      ∑ p ∈ sqJ \ sq1, n75_cc α δ b γ ε σ σ' q p.1 p.2 +
        ∑ p ∈ sq1, n75_cc α δ b γ ε σ σ' q p.1 p.2 := (Finset.sum_sdiff hsub).symm
  set Z := ∑ p ∈ sqJ, n75_cc α δ b γ ε σ σ' q p.1 p.2 +
        ∑ j ∈ Icc 1 (2 * M * J), n75_c α δ 0 σ q 0 j * n75_I γ (ε - 2 * b * j) 0 σ' q 0 +
        ∑ j' ∈ Icc 1 (2 * M * J), n75_c γ ε 0 σ' q 0 j' * n75_I α (δ - 2 * b * j') 0 σ q 0 +
        n75_fH α δ b γ ε σ σ' q with hZd
  set X1 := ∑ j ∈ Icc 1 (2 * M * J), n75_c α δ 0 σ q 0 j * (n75_I γ (ε - 2 * b * j) 0 σ' q 0 +
    ∑ j' ∈ Icc 1 (2 * M * J), n75_c γ (ε - 2 * b * j) 0 σ' q 0 j') with hX1
  set X2 := ∑ j' ∈ Icc 1 (2 * M * J), n75_c γ ε 0 σ' q 0 j' *
    (n75_I α (δ - 2 * b * j') 0 σ q 0 +
      ∑ j ∈ Icc 1 (2 * M * J), n75_c α (δ - 2 * b * j') 0 σ q 0 j) with hX2
  have hkey : n75_fH α δ b γ ε σ σ' q - ∑ p ∈ sq1, n75_cc α δ b γ ε σ σ' q p.1 p.2 =
      Z - X1 - X2 + ∑ p ∈ sqJ \ sq1, n75_cc α δ b γ ε σ σ' q p.1 p.2 := by
    have e1 : X1 = ∑ j ∈ Icc 1 (2 * M * J), n75_c α δ 0 σ q 0 j *
        n75_I γ (ε - 2 * b * j) 0 σ' q 0 + ∑ p ∈ sqJ, n75_cc α δ b γ ε σ σ' q p.1 p.2 := by
      rw [hX1, ← hA1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have e2 : X2 = ∑ j' ∈ Icc 1 (2 * M * J), n75_c γ ε 0 σ' q 0 j' *
        n75_I α (δ - 2 * b * j') 0 σ q 0 + ∑ p ∈ sqJ, n75_cc α δ b γ ε σ σ' q p.1 p.2 := by
      rw [hX2, ← hA2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [e1, e2, hZd, hA3]
    ring
  rw [hkey]
  -- the bounds of the four parts
  have hb1 : ‖X1‖ ≤ (∑ j ∈ Icc 1 (2 * M * J), |Cc1 j| * |Cs1 j|) * t ^ J₁ := by
    rw [hX1, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul]
    have h1 : ‖n75_c α δ 0 σ q 0 j‖ ≤ |Cc1 j| := by
      refine (hCc1 j t ht ht1).trans ?_
      have := pow_le_one₀ ht.le ht1 (n := (j - 1 + M) / (2 * M))
      have := pow_nonneg ht.le ((j - 1 + M) / (2 * M))
      nlinarith [le_abs_self (Cc1 j), abs_nonneg (Cc1 j)]
    have h2 := hCs1 j t ht ht1
    have h3 : Cs1 j * t ^ J ≤ |Cs1 j| * t ^ J₁ := by
      have := pow_nonneg ht.le J
      nlinarith [le_abs_self (Cs1 j), abs_nonneg (Cs1 j)]
    calc ‖n75_c α δ 0 σ q 0 j‖ * ‖n75_I γ (ε - 2 * b * j) 0 σ' q 0 +
          ∑ j' ∈ Icc 1 (2 * M * J), n75_c γ (ε - 2 * b * j) 0 σ' q 0 j'‖
        ≤ |Cc1 j| * (|Cs1 j| * t ^ J₁) := by gcongr; exact h2.trans h3
      _ = _ := by ring
  have hb2 : ‖X2‖ ≤ (∑ j' ∈ Icc 1 (2 * M * J), |Cc2 j'| * |Cs2 j'|) * t ^ J₁ := by
    rw [hX2, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j' _ ↦ ?_)
    rw [norm_mul]
    have h1 : ‖n75_c γ ε 0 σ' q 0 j'‖ ≤ |Cc2 j'| := by
      refine (hCc2 j' t ht ht1).trans ?_
      have := pow_le_one₀ ht.le ht1 (n := (j' - 1 + M) / (2 * M))
      have := pow_nonneg ht.le ((j' - 1 + M) / (2 * M))
      nlinarith [le_abs_self (Cc2 j'), abs_nonneg (Cc2 j')]
    have h2 := hCs2 j' t ht ht1
    have h3 : Cs2 j' * t ^ J ≤ |Cs2 j'| * t ^ J₁ := by
      have := pow_nonneg ht.le J
      nlinarith [le_abs_self (Cs2 j'), abs_nonneg (Cs2 j')]
    calc ‖n75_c γ ε 0 σ' q 0 j'‖ * ‖n75_I α (δ - 2 * b * j') 0 σ q 0 +
          ∑ j ∈ Icc 1 (2 * M * J), n75_c α (δ - 2 * b * j') 0 σ q 0 j‖
        ≤ |Cc2 j'| * (|Cs2 j'| * t ^ J₁) := by gcongr; exact h2.trans h3
      _ = _ := by ring
  have hb3 : ‖∑ p ∈ sqJ \ sq1, n75_cc α δ b γ ε σ σ' q p.1 p.2‖ ≤
      (∑ p ∈ sqJ \ sq1, |Ccc p.1 p.2|) * t ^ J₁ := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun p hp ↦ ?_)
    have hp' := Finset.mem_sdiff.1 hp
    have hm1 := Finset.mem_product.1 hp'.1
    rw [mem_Icc, mem_Icc] at hm1
    have hn1 : ¬ (p.1 ≤ 2 * M * J₁ ∧ p.2 ≤ 2 * M * J₁) := by
      intro h
      exact hp'.2 (Finset.mem_product.2 ⟨mem_Icc.2 ⟨hm1.1.1, h.1⟩, mem_Icc.2 ⟨hm1.2.1, h.2⟩⟩)
    have hexp : J₁ ≤ (p.1 - 1 + M) / (2 * M) + (p.2 - 1 + M) / (2 * M) := by
      by_cases h : p.1 ≤ 2 * M * J₁
      · have h' : 2 * M * J₁ < p.2 := by
          by_contra h''; exact hn1 ⟨h, not_lt.1 h''⟩
        exact le_add_left (n75_p_div_le hM h')
      · exact le_add_right (n75_p_div_le hM (not_le.1 h))
    refine (hCcc p.1 p.2 t ht ht1).trans ?_
    have h1 := pow_le_pow_of_le_one ht.le ht1 hexp
    have h2 := pow_nonneg ht.le ((p.1 - 1 + M) / (2 * M) + (p.2 - 1 + M) / (2 * M))
    nlinarith [le_abs_self (Ccc p.1 p.2), abs_nonneg (Ccc p.1 p.2)]
  have hZ' : ‖Z‖ ≤ (2 * M : ℝ) ^ 2 * ((C * Ce + C) * t ^ J₁) :=
    hZ.trans (mul_le_mul_of_nonneg_left hBm (by positivity))
  calc ‖Z - X1 - X2 + ∑ p ∈ sqJ \ sq1, n75_cc α δ b γ ε σ σ' q p.1 p.2‖
      ≤ ‖Z‖ + ‖X1‖ + ‖X2‖ + ‖∑ p ∈ sqJ \ sq1, n75_cc α δ b γ ε σ σ' q p.1 p.2‖ := by
        have h1 := norm_sub_le (Z - X1) X2
        have h2 := norm_sub_le Z X1
        have h3 := norm_add_le (Z - X1 - X2) (∑ p ∈ sqJ \ sq1, n75_cc α δ b γ ε σ σ' q p.1 p.2)
        linarith
    _ ≤ _ := by nlinarith

end MockTheta.N75
