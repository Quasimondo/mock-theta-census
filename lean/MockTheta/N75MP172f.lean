module

public import MockTheta.N75MP172e
import Mathlib.Tactic

/-!
# v178 Lemma P172 (d): `D_r` on the line `κ = −J − ½`

At `k = −J − ½ + iτ`: `−e^{−Ntk}q^{r+1+i} = e^{−iϑ}q^{i−L₀}`, `ϑ = Ntτ`, `L₀ = NJ + M − r − 1`;
the `J` factors with `i − L₀ ∈ {0, −N, …, −N(J − 1)}` are `1 − e^{−iϑ}e^{Ntl}`, of size
`O(t(1 + |τ|))`, and the tail is `(e^{−iϑ}q; q)_∞`.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.V189

variable {M : ℕ} {ζ : ℂ}

lemma n75_m_zeta_M (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) : ζ ^ M = -1 :=
  (hζ.pow (by omega) (by ring) : IsPrimitiveRoot (ζ ^ M) 2).eq_neg_one_of_two_right

/-- On the line: `−e^{−Ntk}q^{n} = e^{t(NJ+M) − iϑ}ζ^n e^{−tn}`. -/
lemma n75_m_line_term (t τ : ℝ) (J n : ℕ) :
    -(cexp (-(2 * M * t * ((((-(J : ℝ) - 1 / 2 : ℝ)) : ℂ) + τ * I))) * (ζ * cexp (-(t : ℂ))) ^ n) =
      -(ζ ^ n * cexp (((t * (2 * M * J + M) - t * n : ℝ) : ℂ) -
        ((2 * M * t * τ : ℝ) : ℂ) * I)) := by
  rw [mul_pow, ← Complex.exp_nat_mul]
  have : cexp (-(2 * M * t * ((((-(J : ℝ) - 1 / 2 : ℝ)) : ℂ) + τ * I))) *
      (ζ ^ n * cexp (n * -(t : ℂ)))
      = ζ ^ n * (cexp (-(2 * M * t * ((((-(J : ℝ) - 1 / 2 : ℝ)) : ℂ) + τ * I))) *
        cexp (n * -(t : ℂ)))
      := by ring
  rw [this, ← Complex.exp_add]
  congr 3
  push_cast; ring

set_option maxHeartbeats 1000000 in
-- a long proof with many real estimates
/-- **Lemma P172 (d)** (up to a power of `t`): on the line `κ = −J − ½`, `J ≥ 1`, for
`Θ = N²t|τ| ≤ 2π`: `|D_r(k)| ≤ C·t^J·t^{−p}·(1 + |τ|)^J·e^{(πΘ/2−Θ²/4)/(N²t)}`. -/
theorem n75_m_P172d (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    ∃ p : ℕ, ∀ J : ℕ, 1 ≤ J → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ r : ℕ, r < 2 * M →
      ∀ τ : ℝ,
      (2 * M : ℝ) ^ 2 * t * |τ| ≤ 2 * π →
      ‖n75_m_D M ζ t r ((((-(J : ℝ) - 1 / 2 : ℝ)) : ℂ) + τ * I)‖ ≤
        C * t ^ J / t ^ p * (1 + |τ|) ^ J *
          Real.exp ((π * ((2 * M : ℝ) ^ 2 * t * |τ|) / 2 - ((2 * M : ℝ) ^ 2 * t * |τ|) ^ 2 / 4) /
            ((2 * M : ℝ) ^ 2 * t)) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hζM := n75_m_zeta_M hζ hM
  set C' := rootGapConst (2 * M) with hC'
  have hC'0 : 0 ≤ C' := rootGapConst_nonneg _
  set c : ℝ := 2 * M with hc
  have hc1 : 1 ≤ c := by rw [hc]; linarith
  set K₁ : ℝ := c / (2 * M : ℝ) ^ 2 + 2 * (1 + C') with hK₁
  set K₀ : ℝ := c / (2 * M : ℝ) ^ 2 * (1 + c / 2) + 2 * (1 + C') * Real.log 2 with hK₀
  obtain ⟨Cp, p, hCp, hpow⟩ := n75_m_pow (K₀ := K₀) (K₁ := K₁) (by positivity)
  refine ⟨p, fun J hJ ↦ ?_⟩
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  set X : ℝ := Real.exp (2 * M * (J + 1)) with hX
  set K : ℝ := 2 * M * J * Real.exp (2 * M * J) with hK
  have hK0 : 0 < K := by positivity
  set F₀ : ℝ := K ^ J * (1 + X) ^ (2 * M * J + M) with hF₀
  refine ⟨F₀ * Cp, by positivity, fun t ht ht1 r hr τ hΘ ↦ ?_⟩
  set k : ℂ := (((-(J : ℝ) - 1 / 2 : ℝ)) : ℂ) + τ * I with hk
  set q := ζ * cexp (-(t : ℂ)) with hq
  set n₀ : ℕ := 2 * M * J + M - r with hn₀
  have h2MJ : 2 * M ≤ 2 * M * J := Nat.le_mul_of_pos_right _ hJ
  have hn₀r : r + n₀ = 2 * M * J + M := by omega
  have hrJ : 2 * M * (J - 1) + 1 ≤ n₀ := by
    have : 2 * M * J = 2 * M * (J - 1) + 2 * M := by
      rw [← mul_add_one]; congr 1; omega
    omega
  set x := -(cexp (-(2 * M * t * k)) * q ^ (r + 1)) with hx
  set ϑ : ℝ := 2 * M * t * τ with hϑ
  -- the terms
  have hxq : ∀ i : ℕ, x * q ^ i =
      -(ζ ^ (r + 1 + i) * cexp (((t * (2 * M * J + M) - t * ((r + 1 + i : ℕ) : ℝ) : ℝ) : ℂ) -
        (ϑ : ℂ) * I)) := by
    intro i
    rw [hx, show -(cexp (-(2 * M * t * k)) * q ^ (r + 1)) * q ^ i =
      -(cexp (-(2 * M * t * k)) * q ^ (r + 1 + i)) by rw [pow_add]; ring, hk, hq,
      n75_m_line_term]
  have hnx : ‖x‖ ≤ X := by
    have := hxq 0
    rw [pow_zero, mul_one] at this
    rw [this, norm_neg, norm_mul, norm_pow, hζ.norm'_eq_one (by omega), one_pow, one_mul,
      Complex.norm_exp, hX]
    refine Real.exp_le_exp.2 ?_
    simp only [sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero]
    have h1 : t * (2 * M * J + M) ≤ 2 * M * (J + 1) := by
      have := mul_le_mul_of_nonneg_right ht1 (show (0 : ℝ) ≤ 2 * M * J + M by positivity)
      nlinarith
    have : 0 ≤ t * ((r + 1 + 0 : ℕ) : ℝ) := by positivity
    linarith
  -- the tail term `a = e^{−iϑ}q`
  have ha_eq : x * q ^ n₀ = cexp (-((ϑ : ℂ) * I)) * q := by
    rw [hxq, show r + 1 + n₀ = 2 * M * J + 1 + M by omega, pow_add, pow_add, pow_mul,
      hζ.pow_eq_one, one_pow, one_mul, pow_one, hζM, hq]
    have e : ((t * (2 * M * J + M) - t * ((2 * M * J + 1 + M : ℕ) : ℝ) : ℝ) : ℂ) = -(t : ℂ) := by
      push_cast; ring
    rw [e, sub_eq_add_neg, Complex.exp_add]
    ring
  have hqn := n75_m_norm_q hζ hM t
  have ha : ‖x * q ^ n₀‖ ≤ Real.exp (-t) := by
    rw [ha_eq, norm_mul, hqn, Complex.norm_exp]; simp
  have haN : (x * q ^ n₀) ^ (2 * M) =
      cexp (-(((2 * M * t : ℝ)) : ℂ) - (((2 * M : ℝ) ^ 2 * t * τ : ℝ) : ℂ) * I) := by
    rw [ha_eq, mul_pow, hq, mul_pow, pow_mul ζ, ← pow_mul, hζ.pow_eq_one, one_mul,
      ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    · congr 1; rw [hϑ]; push_cast; ring
  -- the small factors
  have hsmall : ∀ l, l < J → ‖1 - x * q ^ (n₀ - 1 - 2 * M * l)‖ ≤ K * t * (1 + |τ|) := by
    intro l hl
    have hlJ : 2 * M * l ≤ 2 * M * (J - 1) := Nat.mul_le_mul_left _ (by omega)
    have hidx : r + 1 + (n₀ - 1 - 2 * M * l) + 2 * M * l = 2 * M * J + M := by omega
    have hζ1 : ζ ^ (r + 1 + (n₀ - 1 - 2 * M * l)) = -1 := by
      have h1 : ζ ^ (r + 1 + (n₀ - 1 - 2 * M * l)) * ζ ^ (2 * M * l) = -1 := by
        rw [← pow_add, hidx, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul, hζM]
      rwa [pow_mul, hζ.pow_eq_one, one_pow, mul_one] at h1
    have hidx' : ((r + 1 + (n₀ - 1 - 2 * M * l) : ℕ) : ℝ) = 2 * M * J + M - 2 * M * l := by
      have : ((r + 1 + (n₀ - 1 - 2 * M * l) + 2 * M * l : ℕ) : ℝ) = ((2 * M * J + M : ℕ) : ℝ) := by
        rw [hidx]
      push_cast at this ⊢; linarith
    set y : ℝ := 2 * M * t * l with hy
    have hy0 : 0 ≤ y := by positivity
    have hterm : x * q ^ (n₀ - 1 - 2 * M * l) = cexp (-((ϑ : ℂ) * I)) * (Real.exp y : ℂ) := by
      rw [hxq, hζ1, hidx', Complex.ofReal_exp, ← Complex.exp_add]
      have e : ((t * (2 * M * J + M) - t * (2 * M * J + M - 2 * M * l) : ℝ) : ℂ) = (y : ℂ) := by
        rw [hy]; push_cast; ring
      rw [e]; ring_nf
    rw [hterm]
    have e2 : 1 - cexp (-((ϑ : ℂ) * I)) * (Real.exp y : ℂ) =
        -(cexp (I * ((-ϑ : ℝ) : ℂ)) - 1) + cexp (-((ϑ : ℂ) * I)) * ((1 - Real.exp y : ℝ) : ℂ) := by
      push_cast; ring_nf
    rw [e2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_mul, Complex.norm_exp]
    have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -ϑ)
    rw [Real.norm_eq_abs, abs_neg] at h1
    have h2 : (-((ϑ : ℂ) * I)).re = 0 := by simp
    rw [h2, Real.exp_zero, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith [Real.one_le_exp hy0])]
    have h3 : Real.exp y - 1 ≤ y * Real.exp y := by
      have := Real.add_one_le_exp (-y)
      have h4 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos y]
    have h5 : y * Real.exp y ≤ 2 * M * t * J * Real.exp (2 * M * J) := by
      have hl' : (l : ℝ) ≤ J := by exact_mod_cast hl.le
      have hyJ : y ≤ 2 * M * J := by
        rw [hy]
        have := mul_le_mul_of_nonneg_right ht1 (show (0 : ℝ) ≤ 2 * M * l by positivity)
        nlinarith
      have hyt : y ≤ 2 * M * t * J := by rw [hy]; gcongr
      calc y * Real.exp y ≤ (2 * M * t * J) * Real.exp (2 * M * J) :=
            mul_le_mul hyt (Real.exp_le_exp.2 hyJ) (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    have h6 : |ϑ| = 2 * M * t * |τ| := by
      rw [hϑ, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * M * t)]
    have h7 : 2 * M * t * |τ| ≤ K * t * |τ| := by
      have hKM : (2 * M : ℝ) ≤ K := by
        rw [hK]
        calc (2 * M : ℝ) = 2 * M * 1 * 1 := by ring
          _ ≤ 2 * M * J * Real.exp (2 * M * J) := by
            gcongr
            exact Real.one_le_exp (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKM ht.le) (abs_nonneg τ)
    have h8 : 2 * M * t * J * Real.exp (2 * M * J) = K * t := by rw [hK]; ring
    have e9 : K * t * (1 + |τ|) = K * t + K * t * |τ| := by ring
    rw [e9]
    linarith
  -- the finite product
  set S : Finset ℕ := (range J).image (fun l ↦ n₀ - 1 - 2 * M * l) with hS
  have hSsub : S ⊆ range n₀ := by
    intro i hi
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hi
    rw [mem_range] at hl ⊢
    omega
  have hScard : S.card = J := by
    rw [hS, card_image_of_injOn, card_range]
    intro l₁ h₁ l₂ h₂ he
    simp only [coe_range, Set.mem_Iio] at h₁ h₂
    have a1 : 2 * M * l₁ ≤ 2 * M * (J - 1) := Nat.mul_le_mul_left _ (by omega)
    have a2 : 2 * M * l₂ ≤ 2 * M * (J - 1) := Nat.mul_le_mul_left _ (by omega)
    have : 2 * M * l₁ = 2 * M * l₂ := by simp only at he; omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have hqle : ‖q‖ ≤ 1 := by rw [hq, hqn]; exact Real.exp_le_one_iff.2 (by linarith)
  have hfin : ‖qPochhammer x q n₀‖ ≤ (K * t * (1 + |τ|)) ^ J * (1 + X) ^ (2 * M * J + M) := by
    unfold qPochhammer
    refine (Finset.norm_prod_le _ _).trans ?_
    calc ∏ i ∈ range n₀, ‖1 - x * q ^ i‖ ≤
        ∏ i ∈ range n₀, (if i ∈ S then K * t * (1 + |τ|) else 1 + X) := by
          gcongr with i hi
          split_ifs with hiS
          · obtain ⟨l, hl, rfl⟩ := mem_image.1 hiS
            exact hsmall l (mem_range.1 hl)
          · refine (norm_sub_le _ _).trans ?_
            rw [norm_one, norm_mul, norm_pow]
            have : ‖q‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg _) hqle
            have := norm_nonneg x
            nlinarith
      _ = (K * t * (1 + |τ|)) ^ (filter (· ∈ S) (range n₀)).card *
          (1 + X) ^ (filter (fun i ↦ i ∉ S) (range n₀)).card := by
          rw [prod_ite, prod_const, prod_const]
      _ ≤ (K * t * (1 + |τ|)) ^ J * (1 + X) ^ (2 * M * J + M) := by
          have hf : filter (· ∈ S) (range n₀) = S := by
            rw [filter_mem_eq_inter, inter_eq_right.2 hSsub]
          rw [hf, hScard]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine pow_le_pow_right₀ (le_add_of_nonneg_right (by rw [hX]; positivity)) ?_
          refine (card_filter_le _ _).trans ?_
          rw [card_range]; omega
  -- assemble
  have hD := n75_m_D_le hζ hM ht ht1 r k n₀ ha
  rw [haN, n75_m_re_li2_abs, abs_mul, abs_of_pos (by positivity :
    (0 : ℝ) < (2 * M : ℝ) ^ 2 * t), ← hC'] at hD
  set Θ : ℝ := (2 * M : ℝ) ^ 2 * t * |τ| with hΘd
  have hsh := n75_m_li2_shift (le_refl (0 : ℝ)) (show (0 : ℝ) ≤ 2 * M * t by positivity) Θ
  have hΘ0 : 0 ≤ Θ := mul_nonneg (by positivity) (abs_nonneg τ)
  have hΘ2 : Θ ≤ 2 * π := hΘ
  have hR0 := n75_R_zero hΘ0 hΘ2
  rw [n75_R, n75_m_Li2_eq] at hR0
  rw [sub_zero] at hsh
  have hAs := n75_m_A_small hc1 (by positivity : (0 : ℝ) < 2 * M) ht ht1
  rw [hc] at hAs
  set L1 := (li2 (cexp (-(((2 * M * t : ℝ)) : ℂ) - (Θ : ℂ) * I))).re with hL1
  set L0 := (li2 (cexp (-((0 : ℝ) : ℂ) - (Θ : ℂ) * I))).re with hL0
  set Q := ‖qPochhammer x q n₀‖ with hQ
  clear_value L1 L0 Q
  have hN2 : 0 < (2 * M : ℝ) ^ 2 * t := by positivity
  have hlog2 : Real.log (2 / t) = Real.log 2 + Real.log (1 / t) := by
    rw [div_eq_mul_one_div 2 t, Real.log_mul (by norm_num) (by positivity)]
  have hexp : (π ^ 2 / 6 - L1) / ((2 * M : ℝ) ^ 2 * t) + 2 * (1 + C') * Real.log (2 / t) ≤
      (π * Θ / 2 - Θ ^ 2 / 4) / ((2 * M : ℝ) ^ 2 * t) + (K₀ + K₁ * Real.log (1 / t)) := by
    have h1 : (π ^ 2 / 6 - L1) / ((2 * M : ℝ) ^ 2 * t) ≤
        (π * Θ / 2 - Θ ^ 2 / 4) / ((2 * M : ℝ) ^ 2 * t) +
          n57c_A (2 * M * t) / ((2 * M : ℝ) ^ 2 * t) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hN2.le
    rw [hlog2, hK₀, hK₁, hc]
    have e : (π * Θ / 2 - Θ ^ 2 / 4) / ((2 * M : ℝ) ^ 2 * t) + (2 * M / (2 * M : ℝ) ^ 2 *
        (1 + 2 * M / 2) + 2 * (1 + C') * Real.log 2 + (2 * M / (2 * M : ℝ) ^ 2 + 2 * (1 + C')) *
        Real.log (1 / t)) = (π * Θ / 2 - Θ ^ 2 / 4) / ((2 * M : ℝ) ^ 2 * t) +
        (2 * M / (2 * M : ℝ) ^ 2 * (1 + 2 * M / 2) + 2 * M / (2 * M : ℝ) ^ 2 * Real.log (1 / t)) +
        2 * (1 + C') * (Real.log 2 + Real.log (1 / t)) := by ring
    rw [e]
    linarith
  refine hD.trans ?_
  have hQ0 : 0 ≤ Q := by rw [hQ]; exact norm_nonneg _
  calc Q * Real.exp ((π ^ 2 / 6 - L1) / ((2 * M : ℝ) ^ 2 * t) + 2 * (1 + C') * Real.log (2 / t))
      ≤ ((K * t * (1 + |τ|)) ^ J * (1 + X) ^ (2 * M * J + M)) *
        (Real.exp ((π * Θ / 2 - Θ ^ 2 / 4) / ((2 * M : ℝ) ^ 2 * t)) *
          Real.exp (K₀ + K₁ * Real.log (1 / t))) := by
        rw [← Real.exp_add]
        exact mul_le_mul hfin (Real.exp_le_exp.2 hexp) (Real.exp_pos _).le (by positivity)
    _ ≤ ((K * t * (1 + |τ|)) ^ J * (1 + X) ^ (2 * M * J + M)) *
        (Real.exp ((π * Θ / 2 - Θ ^ 2 / 4) / ((2 * M : ℝ) ^ 2 * t)) * (Cp / t ^ p)) := by
        gcongr; exact hpow t ht ht1
    _ = _ := by rw [hF₀, mul_pow, mul_pow]; ring

end MockTheta.N75
