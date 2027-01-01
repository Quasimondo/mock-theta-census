module

public import MockTheta.N75PF
import Mathlib.Tactic

/-!
# v179 Theorem 183 (b): the bound for one block `(r, r′)`

`n75_p_block`: if `Ψ + const ≤ S`, `W(α), W(γ) ≤ S` (as pointwise statements) with `S < 0`, then
for `J ≥ 1`
`|Σ_{k,l=0}^{K} (−1)^{k+l} G_{r,r′}(k − J, l − J)| ≤ (C/t^P)(e^{S/(N²t)} + t^{2J}) + E_t·ω_K²`
with `ω_K = e^{−max(N²t(K + ½ − J), 0)}` (the right sides of the rectangles, which vanish as
`K → ∞`).
-/

@[expose] public section

open Complex Finset Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.V189

variable {M : ℕ} {ζ : ℂ}

lemma n75_p_inv_pow_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {p P : ℕ} (h : p ≤ P) :
    1 / t ^ p ≤ 1 / t ^ P :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_of_le_one ht.le ht1 h)

lemma n75_p_altKer_le_Ka {Nsq Θ₁ Θ₂ t η₁ : ℝ} (hN : 0 < Nsq) (hΘ₁ : 0 < Θ₁) (ht : 0 < t)
    (ht1 : t ≤ 1) (hη₁ : η₁ = Θ₁ / (Nsq * t)) (K : ℕ) {x : ℂ}
    (hx : (-1 / 2 ≤ x.re ∧ x.re ≤ K + 1 / 2 ∧ |x.im| = η₁) ∨ x.re = -1 / 2 ∨ x.re = K + 1 / 2) :
    ‖altKer x‖ ≤ max 1 (max (1 / (1 - Real.exp (-(2 * π * Θ₁ / Nsq))))
      (1 / (1 - Real.exp (-(2 * π * Θ₂ / Nsq))))) := by
  rcases hx with h | h | h
  · have := n75_p_altKer_hor hN hΘ₁ ht ht1 (h.2.2.trans hη₁)
    refine this.trans ((le_trans ?_ (le_max_left _ _)).trans (le_max_right _ _))
    rw [div_eq_mul_one_div]
    have h1 : Real.exp (-(π * Θ₁ / (Nsq * t))) ≤ 1 :=
      Real.exp_le_one_iff.2 (by have : 0 < π * Θ₁ / (Nsq * t) := by positivity
                                linarith)
    have h2 : 0 ≤ 1 / (1 - Real.exp (-(2 * π * Θ₁ / Nsq))) := by
      have : Real.exp (-(2 * π * Θ₁ / Nsq)) < 1 :=
        Real.exp_lt_one_iff.2 (by have : 0 < 2 * π * Θ₁ / Nsq := by positivity
                                  linarith)
      exact div_nonneg zero_le_one (by linarith)
    nlinarith
  · exact (norm_altKer_le_one_of_re_half (k := -1) (by rw [h]; norm_num)).trans (le_max_left _ _)
  · exact (norm_altKer_le_one_of_re_half (k := K) (by rw [h]; push_cast; ring)).trans
      (le_max_left _ _)

set_option maxHeartbeats 1000000 in
-- one long proof combining the four kinds of parts
/-- **One block.** -/
theorem n75_p_block (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {α δ b γ ε : ℤ} (hα : 1 ≤ α)
    (hγ : 1 ≤ γ) (hb : b ^ 2 < α * γ) {σ σ' : ℂ} (hσ : σ ^ 2 = 1) (hσ' : σ' ^ 2 = 1) {S : ℝ}
    (hS : S < 0)
    (hΨ : ∀ U U' : ℝ, 0 ≤ U → 0 ≤ U' → n75_p_Psi α b γ U U' + n75_p_kHH α b γ ≤ S)
    (hWα : ∀ U : ℝ, 0 ≤ U → -(α * U ^ 2 / 2) + n75_R U (n75_Θ0 α) + n75_κ0 α ≤ S)
    (hWγ : ∀ U : ℝ, 0 ≤ U → -(γ * U ^ 2 / 2) + n75_R U (n75_Θ0 γ) + n75_κ0 γ ≤ S) :
    ∃ p₀ : ℕ, ∀ J : ℕ, 1 ≤ J →
    ∃ C : ℝ, ∃ P : ℕ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ E : ℝ, ∀ K : ℕ, ∀ r r' : ℕ,
      r < 2 * M → r' < 2 * M →
      ‖∑ k ∈ range (K + 1), ∑ l ∈ range (K + 1), (-1 : ℂ) ^ k * (-1) ^ l *
          n75_p_G M ζ α δ b γ ε σ σ' t r r' ((k : ℂ) - J) ((l : ℂ) - J)‖ ≤
        C / t ^ P * Real.exp (S / ((2 * M : ℝ) ^ 2 * t)) + C / t ^ p₀ * (t ^ J * t ^ J) +
          E * Real.exp (-max ((2 * M : ℝ) ^ 2 * t * ((K : ℝ) + 1 / 2 - J)) 0) ^ 2 := by
  obtain ⟨p₄, h₄'⟩ := n75_p_LL (δ := δ) (ε := ε) (b := b) hζ hM hα hγ hσ hσ' hS hΨ
  refine ⟨p₄ + 2, fun J hJ ↦ ?_⟩
  obtain ⟨C₁, p₁, hC₁, h₁⟩ := n75_p_HH (δ := δ) (ε := ε) hζ hM hα hγ hb hσ hσ' hΨ J
  obtain ⟨C₂, p₂, hC₂, h₂⟩ := n75_p_HL (δ := δ) (ε := ε) hζ hM hα hγ hσ hσ' hΨ hWα J hJ
  obtain ⟨C₃, p₃, hC₃, h₃⟩ := n75_p_LH (δ := δ) (ε := ε) hζ hM hα hγ hσ hσ' hΨ hWγ J hJ
  obtain ⟨C₄, hC₄, h₄⟩ := h₄' J hJ
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hΘ₁ := n75_m_Θ0_pos hα
  have hΘ₂ := n75_m_Θ0_pos hγ
  have hΘ₁π := n75_m_Θ0_le hα
  have hΘ₂π := n75_m_Θ0_le hγ
  set Nsq : ℝ := (2 * M : ℝ) ^ 2 with hNsq
  have hN : 0 < Nsq := by positivity
  set P := p₁ + p₂ + p₃ with hPd
  set Ct := C₁ + C₂ + C₃
  set D : ℝ := 2 * (Real.exp (Nsq * (J + 1)) + π) / Nsq with hDd
  refine ⟨D * D * (Ct + C₄), P + 2, by positivity, fun t ht ht1 ↦ ?_⟩
  have hT : 0 < Nsq * t := by positivity
  have hTN : Nsq * t ≤ Nsq := by nlinarith
  set η₁ := n75_Θ0 α / (Nsq * t) with hη₁
  set η₂ := n75_Θ0 γ / (Nsq * t) with hη₂
  have hη₁0 : 0 < η₁ := by positivity
  have hη₂0 : 0 < η₂ := by positivity
  set B : ℝ := Ct / t ^ P * Real.exp (S / (Nsq * t)) + C₄ / t ^ p₄ * (t ^ J * t ^ J) with hB
  have hB0 : 0 ≤ B := by positivity
  obtain ⟨Cc, hCc, hcr⟩ := n75_p_crude (δ := δ) (ε := ε) hζ hM hα hγ hb hσ hσ' J ht ht1
  set Ka := max 1 (max (1 / (1 - Real.exp (-(2 * π * n75_Θ0 α / Nsq))))
    (1 / (1 - Real.exp (-(2 * π * n75_Θ0 γ / Nsq)))))
  have hKa : 1 ≤ Ka := le_max_left _ _
  set Q := Ka * Ka * Cc with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set ω : ℝ → ℝ := fun s ↦ Real.exp (-max (Nsq * t * (s - J)) 0) with hω
  have hωc : Continuous ω := by rw [hω]; fun_prop
  set Λb : ℝ := Real.exp (Nsq * t * (J + 1 / 2)) / (Nsq * t)
  set E : ℝ := Q * ((2 * Λb + 2 * η₁) * (2 * η₂) + 2 * η₁ * (2 * Λb + 4 * η₂))
  refine ⟨E, fun K r r' hr hr' ↦ ?_⟩
  rw [n75_p_contour2 hζ hM α δ b γ ε σ σ' ht r r' J K hη₁0 hη₂0]
  have hit := n75_p_iter_bound (fun x y ↦ n75_p_G M ζ α δ b γ ε σ σ' t r r' (x - J) (y - J)) K
    hη₁0 hη₂0 hB0 hQ0 ω hωc
    (fun s ↦ (Real.exp_pos _).le) (fun s ↦ Real.exp_le_one_iff.2 (by simp))
  have hshift : ∀ {x : ℂ}, x.re = -1 / 2 → x = (((-1 / 2 : ℝ)) : ℂ) + x.im * I := fun hx ↦ by
    apply Complex.ext <;> simp [hx]
  have hω1 : ω (-1 / 2) = 1 := by
    rw [hω]; simp only
    rw [max_eq_right (by have : (0 : ℝ) ≤ J := J.cast_nonneg; nlinarith), neg_zero,
      Real.exp_zero]
  have hwx : ∀ x : ℂ, n75_p_w M J t x = ω x.re := fun x ↦ rfl
  have hpow : ∀ {p : ℕ}, p ≤ P → ∀ {c : ℝ}, 0 ≤ c → c / t ^ p ≤ c / t ^ P := by
    intro p hp c hc
    rw [div_eq_mul_one_div, div_eq_mul_one_div c]
    exact mul_le_mul_of_nonneg_left (n75_p_inv_pow_le ht ht1 hp) hc
  have hpos : 0 ≤ Real.exp (S / (Nsq * t)) := (Real.exp_pos _).le
  have hpos2 : 0 ≤ t ^ J * t ^ J := by positivity
  have hP1 : ∀ x y : ℂ,
      ((-1 / 2 ≤ x.re ∧ x.re ≤ K + 1 / 2 ∧ |x.im| = η₁) ∨ (x.re = -1 / 2 ∧ |x.im| ≤ η₁)) →
      ((-1 / 2 ≤ y.re ∧ y.re ≤ K + 1 / 2 ∧ |y.im| = η₂) ∨ (y.re = -1 / 2 ∧ |y.im| ≤ η₂)) →
      ‖altKer x‖ * ‖altKer y‖ * ‖n75_p_G M ζ α δ b γ ε σ σ' t r r' (x - J) (y - J)‖ ≤
        B * (ω x.re * ω y.re) := by
    intro x y hx hy
    have hωx : 0 ≤ ω x.re := (Real.exp_pos _).le
    have hωy : 0 ≤ ω y.re := (Real.exp_pos _).le
    have hBexp : ∀ {p : ℕ} {c : ℝ}, p ≤ P → 0 ≤ c → c ≤ Ct →
        c / t ^ p * Real.exp (S / (Nsq * t)) ≤ B := by
      intro p c hp hc hcC
      have h1 : c / t ^ p ≤ Ct / t ^ P :=
        (hpow hp hc).trans (div_le_div_of_nonneg_right hcC (by positivity))
      calc c / t ^ p * Real.exp (S / (Nsq * t)) ≤ Ct / t ^ P * Real.exp (S / (Nsq * t)) :=
            mul_le_mul_of_nonneg_right h1 hpos
        _ ≤ B := by
            rw [hB]
            have : 0 ≤ C₄ / t ^ p₄ * (t ^ J * t ^ J) := by positivity
            linarith
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · -- H × H
      have := h₁ t ht ht1 r r' hr hr' x y hx.1 hy.1 hx.2.2 hy.2.2
      rw [hwx, hwx] at this
      refine this.trans ?_
      gcongr
      exact hBexp (by omega) hC₁.le (by linarith)
    · -- H × L
      rw [hshift hy.1]
      have := h₂ t ht ht1 r r' hr hr' x y.im hx.1 hx.2.2
        (by rw [hη₂] at hy; have := hy.2; rw [le_div_iff₀ hT] at this; linarith)
      rw [hwx] at this
      refine this.trans ?_
      have e : ω (((((-1 / 2 : ℝ)) : ℂ) + y.im * I)).re = 1 := by simpa using hω1
      rw [e, mul_one]
      gcongr
      exact hBexp (by omega) hC₂.le (by linarith)
    · -- L × H
      rw [hshift hx.1]
      have := h₃ t ht ht1 r r' hr hr' x.im y hy.1 hy.2.2
        (by rw [hη₁] at hx; have := hx.2; rw [le_div_iff₀ hT] at this; linarith)
      rw [hwx] at this
      refine this.trans ?_
      have e : ω (((((-1 / 2 : ℝ)) : ℂ) + x.im * I)).re = 1 := by simpa using hω1
      rw [e, one_mul]
      gcongr
      exact hBexp (by omega) hC₃.le (by linarith)
    · -- L × L
      rw [hshift hx.1, hshift hy.1]
      have := h₄ t ht ht1 r r' hr hr' x.im y.im
        (by rw [hη₁] at hx; have := hx.2; rw [le_div_iff₀ hT] at this; linarith)
        (by rw [hη₂] at hy; have := hy.2; rw [le_div_iff₀ hT] at this; linarith)
      refine this.trans ?_
      have e1 : ω (((((-1 / 2 : ℝ)) : ℂ) + x.im * I)).re = 1 := by simpa using hω1
      have e2 : ω (((((-1 / 2 : ℝ)) : ℂ) + y.im * I)).re = 1 := by simpa using hω1
      rw [e1, e2, mul_one, mul_one, hB]
      have : 0 ≤ Ct / t ^ P * Real.exp (S / (Nsq * t)) := by positivity
      have e : C₄ * (t ^ J * t ^ J) / t ^ p₄ = C₄ / t ^ p₄ * (t ^ J * t ^ J) := by ring
      linarith
  have hP2 : ∀ x y : ℂ, -1 / 2 ≤ x.re → x.re ≤ K + 1 / 2 → |x.im| ≤ η₁ →
      -1 / 2 ≤ y.re → y.re ≤ K + 1 / 2 → |y.im| ≤ η₂ →
      ((-1 / 2 ≤ x.re ∧ x.re ≤ K + 1 / 2 ∧ |x.im| = η₁) ∨ x.re = -1 / 2 ∨ x.re = K + 1 / 2) →
      ((-1 / 2 ≤ y.re ∧ y.re ≤ K + 1 / 2 ∧ |y.im| = η₂) ∨ y.re = -1 / 2 ∨ y.re = K + 1 / 2) →
      ‖altKer x‖ * ‖altKer y‖ * ‖n75_p_G M ζ α δ b γ ε σ σ' t r r' (x - J) (y - J)‖ ≤
        Q * (ω x.re ^ 2 * ω y.re ^ 2) := by
    intro x y hx1 hx2 hx3 hy1 hy2 hy3 hx hy
    have hAx := n75_p_altKer_le_Ka (Θ₂ := n75_Θ0 γ) hN hΘ₁ ht ht1 hη₁ K hx
    have hAy : ‖altKer y‖ ≤ Ka := by
      have := n75_p_altKer_le_Ka (Θ₂ := n75_Θ0 α) hN hΘ₂ ht ht1 hη₂ K hy
      refine this.trans (le_of_eq ?_)
      congr 1; exact max_comm _ _
    have hG := hcr r r' hr hr' x y hx1 hy1 hx3 hy3
    rw [hwx, hwx] at hG
    calc ‖altKer x‖ * ‖altKer y‖ * ‖n75_p_G M ζ α δ b γ ε σ σ' t r r' (x - J) (y - J)‖
        ≤ Ka * Ka * (Cc * (ω x.re ^ 2 * ω y.re ^ 2)) := by gcongr
      _ = _ := by rw [hQ]; ring
  have hmain := hit hP1 hP2
  refine hmain.trans ?_
  -- `Λ ≤ Λb`
  have hK : (-1 / 2 : ℝ) ≤ K + 1 / 2 := by have : (0 : ℝ) ≤ K := K.cast_nonneg; linarith
  have hΛ : (∫ s in (-1 / 2 : ℝ)..(K + 1 / 2), ω s) ≤ Λb := by
    calc (∫ s in (-1 / 2 : ℝ)..(K + 1 / 2), ω s)
        ≤ ∫ s in (-1 / 2 : ℝ)..(K + 1 / 2), Real.exp (-(Nsq * t * (s - J))) := by
          refine intervalIntegral.integral_mono_on hK (hωc.intervalIntegrable _ _)
            ((by fun_prop : Continuous fun s : ℝ ↦
              Real.exp (-(Nsq * t * (s - J)))).intervalIntegrable
              _ _) fun s _ ↦ ?_
          rw [hω]
          exact Real.exp_le_exp.2 (neg_le_neg (le_max_left _ _))
      _ ≤ Real.exp (-(Nsq * t * (-1 / 2 - J))) / (Nsq * t) := n75_m_int_exp hK hT
      _ = Λb := by congr 2; ring
  have hΛ0 : 0 ≤ ∫ s in (-1 / 2 : ℝ)..(K + 1 / 2), ω s :=
    intervalIntegral.integral_nonneg hK fun s _ ↦ (Real.exp_pos _).le
  set Λ := ∫ s in (-1 / 2 : ℝ)..(K + 1 / 2), ω s
  have hωK : ω (K + 1 / 2) = Real.exp (-max (Nsq * t * ((K : ℝ) + 1 / 2 - J)) 0) := rfl
  rw [hωK]
  set ωK := Real.exp (-max (Nsq * t * ((K : ℝ) + 1 / 2 - J)) 0)
  have hωK0 : 0 ≤ ωK ^ 2 := by positivity
  -- the main term
  have hD : 2 * Λb + 2 * η₁ ≤ D / t ∧ 2 * Λb + 2 * η₂ ≤ D / t := by
    have h1 : Real.exp (Nsq * t * (J + 1 / 2)) ≤ Real.exp (Nsq * (J + 1)) := by
      apply Real.exp_le_exp.2
      have : (0 : ℝ) ≤ J := J.cast_nonneg
      nlinarith
    have e : D / t = 2 * (Real.exp (Nsq * (J + 1)) + π) / (Nsq * t) := by
      rw [hDd]; field_simp
    rw [e]
    constructor
    · have : 2 * Λb + 2 * η₁ = 2 * (Real.exp (Nsq * t * (J + 1 / 2)) + n75_Θ0 α) / (Nsq * t) := by
        rw [hη₁]; ring
      rw [this]
      apply div_le_div_of_nonneg_right _ hT.le
      linarith
    · have : 2 * Λb + 2 * η₂ = 2 * (Real.exp (Nsq * t * (J + 1 / 2)) + n75_Θ0 γ) / (Nsq * t) := by
        rw [hη₂]; ring
      rw [this]
      apply div_le_div_of_nonneg_right _ hT.le
      linarith
  have hm1 : (2 * Λ + 2 * η₁) * (2 * Λ + 2 * η₂) * B ≤ D / t * (D / t) * B := by
    have h1 : 2 * Λ + 2 * η₁ ≤ D / t := by linarith [hD.1]
    have h2 : 2 * Λ + 2 * η₂ ≤ D / t := by linarith [hD.2]
    gcongr
  have hm2 : D / t * (D / t) * B ≤ D * D * (Ct + C₄) / t ^ (P + 2) * Real.exp (S / (Nsq * t)) +
      D * D * (Ct + C₄) / t ^ (p₄ + 2) * (t ^ J * t ^ J) := by
    have e : D / t * (D / t) * B = D * D * Ct / t ^ (P + 2) * Real.exp (S / (Nsq * t)) +
        D * D * C₄ / t ^ (p₄ + 2) * (t ^ J * t ^ J) := by
      rw [hB, pow_add, pow_add, hPd]; field_simp; ring
    rw [e]
    have h1 : D * D * Ct / t ^ (P + 2) ≤ D * D * (Ct + C₄) / t ^ (P + 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (mul_self_nonneg D))
        (by positivity)
    have hCt : 0 < Ct := by positivity
    have h2 : D * D * C₄ / t ^ (p₄ + 2) ≤ D * D * (Ct + C₄) / t ^ (p₄ + 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (mul_self_nonneg D))
        (by positivity)
    have := mul_le_mul_of_nonneg_right h1 hpos
    have := mul_le_mul_of_nonneg_right h2 hpos2
    linarith
  have he : Q * ωK ^ 2 * ((2 * Λ + 2 * η₁) * (2 * η₂) + 2 * η₁ * (2 * Λ + 4 * η₂)) ≤
      E * ωK ^ 2 := by
    have : (2 * Λ + 2 * η₁) * (2 * η₂) + 2 * η₁ * (2 * Λ + 4 * η₂) ≤
        (2 * Λb + 2 * η₁) * (2 * η₂) + 2 * η₁ * (2 * Λb + 4 * η₂) := by
      have := mul_le_mul_of_nonneg_left hΛ (by positivity : (0 : ℝ) ≤ 4 * η₂ + 4 * η₁)
      linarith
    calc Q * ωK ^ 2 * ((2 * Λ + 2 * η₁) * (2 * η₂) + 2 * η₁ * (2 * Λ + 4 * η₂))
        ≤ Q * ωK ^ 2 * ((2 * Λb + 2 * η₁) * (2 * η₂) + 2 * η₁ * (2 * Λb + 4 * η₂)) := by
          gcongr
      _ = E * ωK ^ 2 := by ring
  linarith

end MockTheta.N75
