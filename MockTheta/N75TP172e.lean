module

public import MockTheta.N75TP172d
public import MockTheta.N75JP172
public import MockTheta.N75MP172g
import Mathlib.Tactic

/-!
# v178 Lemma P172 (d) with the power `t^{J−1}`, and Lemma P172 as a whole

On the line `κ = −J − ½`, `D_r(k) = (x; q)_{n₀}·(e^{−iϑ}q; q)_∞/(−q; q)_∞` with `J` small factors
in the finite product (as in `n75_m_P172d`). For `Nt ≤ 1` the tail and the denominator are
bounded by `n75_t_tail_le` and `n75_t_den_ge` with a loss of only `2/t`; for `Nt > 1` the
weaker bound `n75_m_P172d` suffices.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.V189

variable {M : ℕ} {ζ : ℂ}

set_option maxHeartbeats 1000000 in
-- a long proof with many real estimates
/-- The case `Nt ≤ 1`. -/
lemma n75_t_P172d_small (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (J : ℕ) (hJ : 1 ≤ J) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → 2 * M * t ≤ 1 → ∀ r : ℕ, r < 2 * M → ∀ τ : ℝ,
      (2 * M : ℝ) ^ 2 * t * |τ| ≤ 2 * π →
      ‖n75_m_D M ζ t r ((((-(J : ℝ) - 1 / 2 : ℝ)) : ℂ) + τ * I)‖ ≤
        C * t ^ (J - 1) * (1 + |τ|) ^ J *
          Real.exp ((π * ((2 * M : ℝ) ^ 2 * t * |τ|) / 2 - ((2 * M : ℝ) ^ 2 * t * |τ|) ^ 2 / 4) /
            ((2 * M : ℝ) ^ 2 * t)) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hζM := n75_m_zeta_M hζ hM
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  set X : ℝ := Real.exp (2 * M * (J + 1)) with hX
  set K : ℝ := 2 * M * J * Real.exp (2 * M * J) with hK
  have hK0 : 0 < K := by positivity
  set F₀ : ℝ := K ^ J * (1 + X) ^ (2 * M * J + M) with hF₀
  set E : ℝ := Real.exp (2 * M * n75_t_B M + 2 * M * n75_t_B2 M) with hE
  refine ⟨2 * F₀ * E, by positivity, fun t ht hh1 r hr τ hΘ ↦ ?_⟩
  have ht1 : t ≤ 1 := by nlinarith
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
  have ha_eq : x * q ^ n₀ = cexp (-((ϑ : ℂ) * I)) * q := by
    rw [hxq, show r + 1 + n₀ = 2 * M * J + 1 + M by omega, pow_add, pow_add, pow_mul,
      hζ.pow_eq_one, one_pow, one_mul, pow_one, hζM, hq]
    have e : ((t * (2 * M * J + M) - t * ((2 * M * J + 1 + M : ℕ) : ℝ) : ℝ) : ℂ) = -(t : ℂ) := by
      push_cast; ring
    rw [e, sub_eq_add_neg, Complex.exp_add]
    ring
  have hqn := n75_m_norm_q hζ hM t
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
  -- the tail and the denominator
  have hu : ‖cexp (-((ϑ : ℂ) * I))‖ = 1 := by rw [Complex.norm_exp]; simp
  have htail := n75_t_tail_le hζ hM hu ht hh1
  have hden := n75_t_den_ge hζ hM ht hh1
  have huN : (cexp (-((ϑ : ℂ) * I))) ^ (2 * M) =
      cexp (-((0 : ℝ) : ℂ) - (((2 * M : ℝ) ^ 2 * t * τ : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_nat_mul]; congr 1; rw [hϑ]; push_cast; ring
  rw [huN, n75_m_re_li2_abs, abs_mul, abs_of_pos (by positivity :
    (0 : ℝ) < (2 * M : ℝ) ^ 2 * t)] at htail
  set Θ : ℝ := (2 * M : ℝ) ^ 2 * t * |τ| with hΘd
  have hΘ0 : 0 ≤ Θ := mul_nonneg (by positivity) (abs_nonneg τ)
  have hR0 := n75_R_zero hΘ0 hΘ
  rw [n75_R, n75_m_Li2_eq] at hR0
  set L0 := (li2 (cexp (-((0 : ℝ) : ℂ) - (Θ : ℂ) * I))).re with hL0
  have hq1 := n75_m_norm_q_lt hζ hM ht
  have hD : ‖n75_m_D M ζ t r k‖ = ‖qPochhammer x q n₀‖ *
      ‖qPochhammerInf (cexp (-((ϑ : ℂ) * I)) * q) q‖ / ‖qPochhammerInf (-q) q‖ := by
    unfold n75_m_D
    rw [← hq, ← hx, qPochhammerInf_eq_qPochhammer_mul x hq1 n₀, ha_eq, norm_div, norm_mul]
  rw [hD]
  have hden0 : 0 < Real.exp (-(π ^ 2 / 6) / ((2 * M : ℝ) ^ 2 * t) - 2 * M * n75_t_B2 M) :=
    Real.exp_pos _
  have hN2 : 0 < (2 * M : ℝ) ^ 2 * t := by positivity
  rw [div_le_iff₀ (lt_of_lt_of_le hden0 hden)]
  have hT0 : 0 ≤ ‖qPochhammerInf (cexp (-((ϑ : ℂ) * I)) * q) q‖ := norm_nonneg _
  have hQ0 : 0 ≤ ‖qPochhammer x q n₀‖ := norm_nonneg _
  have hlog : Real.exp (Real.log (2 / t)) = 2 / t := Real.exp_log (by positivity)
  -- the target, rewritten
  have hexp : Real.exp (-L0 / ((2 * M : ℝ) ^ 2 * t) + Real.log (2 / t) + 2 * M * n75_t_B M) =
      (2 / t) * E * Real.exp ((π * Θ / 2 - Θ ^ 2 / 4) / ((2 * M : ℝ) ^ 2 * t)) *
        Real.exp (-(π ^ 2 / 6) / ((2 * M : ℝ) ^ 2 * t) - 2 * M * n75_t_B2 M) := by
    conv_rhs => rw [← hlog, hE, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [← hR0]
    field_simp
    ring
  have hJt : t ^ J = t * t ^ (J - 1) := by
    rw [← pow_succ']; congr 1; omega
  calc ‖qPochhammer x q n₀‖ * ‖qPochhammerInf (cexp (-((ϑ : ℂ) * I)) * q) q‖
      ≤ ((K * t * (1 + |τ|)) ^ J * (1 + X) ^ (2 * M * J + M)) *
        Real.exp (-L0 / ((2 * M : ℝ) ^ 2 * t) + Real.log (2 / t) + 2 * M * n75_t_B M) :=
        mul_le_mul hfin htail hT0 (by positivity)
    _ = 2 * F₀ * E * t ^ (J - 1) * (1 + |τ|) ^ J *
          Real.exp ((π * Θ / 2 - Θ ^ 2 / 4) / ((2 * M : ℝ) ^ 2 * t)) *
        Real.exp (-(π ^ 2 / 6) / ((2 * M : ℝ) ^ 2 * t) - 2 * M * n75_t_B2 M) := by
        rw [hexp, mul_pow, mul_pow, hJt, hF₀]
        field_simp
    _ ≤ 2 * F₀ * E * t ^ (J - 1) * (1 + |τ|) ^ J *
          Real.exp ((π * Θ / 2 - Θ ^ 2 / 4) / ((2 * M : ℝ) ^ 2 * t)) *
        ‖qPochhammerInf (-q) q‖ := by
        gcongr

/-- **Lemma P172 (d)** of v178: on the line `κ = −J − ½`, `J ≥ 1`, for `Θ = N²t|τ| ≤ 2π`:
`|D_r(k)| ≤ C·t^{J−1}·(1 + |τ|)^J·e^{(πΘ/2 − Θ²/4)/(N²t)}`.

Scope: `ζ` a primitive root of unity of even order `N = 2M`, `q = ζe^{−t}`, `0 ≤ r < N`,
`D_r = n75_m_D`, `k = −J − ½ + iτ`, `0 < t ≤ 1`. Hypotheses that differ: the text states the
bound for all `Θ`; it is proved here for `Θ ≤ 2π`, the range where `πΘ/2 − Θ²/4` equals
`π²/6 − Re Li₂(e^{−iΘ})`. The proof is not the text's: each of the `N` residue classes of the
tail factors is compared with the primitive `Re Li₂(we^{−x})`; only the class with `w` near `1`
costs a factor `1/t`.
[formalises: v178 Lemma P172 (d)] -/
theorem n75_t_P172d (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    ∀ J : ℕ, 1 ≤ J → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ r : ℕ, r < 2 * M →
      ∀ τ : ℝ, (2 * M : ℝ) ^ 2 * t * |τ| ≤ 2 * π →
      ‖n75_m_D M ζ t r ((((-(J : ℝ) - 1 / 2 : ℝ)) : ℂ) + τ * I)‖ ≤
        C * t ^ (J - 1) * (1 + |τ|) ^ J *
          Real.exp ((π * ((2 * M : ℝ) ^ 2 * t * |τ|) / 2 - ((2 * M : ℝ) ^ 2 * t * |τ|) ^ 2 / 4) /
            ((2 * M : ℝ) ^ 2 * t)) := by
  intro J hJ
  obtain ⟨p, hp⟩ := n75_m_P172d hζ hM
  obtain ⟨C₀, hC₀, h₀⟩ := hp J hJ
  obtain ⟨C₁, hC₁, h₁⟩ := n75_t_P172d_small hζ hM J hJ
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨C₀ * (2 * M) ^ p + C₁, by positivity, fun t ht ht1 r hr τ hΘ ↦ ?_⟩
  set R := Real.exp ((π * ((2 * M : ℝ) ^ 2 * t * |τ|) / 2 - ((2 * M : ℝ) ^ 2 * t * |τ|) ^ 2 / 4) /
    ((2 * M : ℝ) ^ 2 * t)) with hR
  have hR0 : 0 < R := Real.exp_pos _
  have hτ : 0 ≤ (1 + |τ|) ^ J := by positivity
  have htJ : 0 ≤ t ^ (J - 1) := by positivity
  rcases le_or_gt (2 * M * t) 1 with hs | hs
  · refine (h₁ t ht hs r hr τ hΘ).trans ?_
    have : C₁ ≤ C₀ * (2 * M) ^ p + C₁ := by have : 0 ≤ C₀ * (2 * M : ℝ) ^ p := by positivity
                                            linarith
    gcongr
  · refine (h₀ t ht ht1 r hr τ hΘ).trans ?_
    have h1 : t ^ J / t ^ p ≤ (2 * M) ^ p * t ^ (J - 1) := by
      rw [div_le_iff₀ (by positivity)]
      have h2 : t ^ J ≤ t ^ (J - 1) := pow_le_pow_of_le_one ht.le ht1 (by omega)
      have h3 : 1 ≤ (2 * M) ^ p * t ^ p := by
        rw [← mul_pow]; exact one_le_pow₀ hs.le
      nlinarith
    calc C₀ * t ^ J / t ^ p * (1 + |τ|) ^ J * R = C₀ * (t ^ J / t ^ p) * (1 + |τ|) ^ J * R := by
          ring
      _ ≤ C₀ * ((2 * M) ^ p * t ^ (J - 1)) * (1 + |τ|) ^ J * R := by gcongr
      _ ≤ (C₀ * (2 * M) ^ p + C₁) * t ^ (J - 1) * (1 + |τ|) ^ J * R := by
          have : 0 ≤ C₁ * t ^ (J - 1) * (1 + |τ|) ^ J * R := by positivity
          nlinarith


/-- **v178 Lemma P172.** At `q = ζe^{−t}`, `ζ` a primitive root of unity of even order `N = 2M`:
(a) `Φ⁻(ε)/E → λ⁻_ε(ζ) = φ^{1/2}λ_{ε+N}(ζ)` and `|Φ⁻(ε)| ≤ (C/t²)e^{π²/(15N²t)}`;
(b) `D_r(k) = (−e^{−Ntk}q^{r+1}; q)_∞/(−q; q)_∞` is entire, with the values at integers;
(c) `|D_r(k)| ≤ (C/t^p)e^{(π²/6 − Re Li₂(e^{−U⁺−iΘ}))/(N²t)}` for `Re k ≥ −J − ½`;
(d) `|D_r(−J − ½ + iτ)| ≤ C·t^{J−1}(1 + |τ|)^J e^{(πΘ/2 − Θ²/4)/(N²t)}`.

Scope: the conjunction of `n75_j_P172a` (a), `n75_m_P172` (b and c) and `n75_t_P172d` (d); see
their docstrings for the settings. Hypotheses that differ: (c) holds for all `Θ`, (d) is
proved for `Θ ≤ 2π` only.
[formalises: v178 Lemma P172] -/
theorem n75_t_P172 (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    ((∀ k : ℤ, Tendsto (fun t ↦ n75_j_PhiS ζ t (-1) k / N74.n74_a_E M ζ t) (𝓝[>] 0)
      (𝓝 ((Real.sqrt Real.goldenRatio : ℂ) * N74.n74_a_lam M ζ (k + M)))) ∧
    (∀ k : ℕ, Tendsto (fun t ↦ n75_j_PhiS ζ t (-1) k / N74.n74_a_E M ζ t) (𝓝[>] 0)
      (𝓝 (n75_j_LamS M ζ (-1) k))) ∧
    (∀ k : ℕ, n75_j_LamS M ζ (-1) k =
      (Real.sqrt Real.goldenRatio : ℂ) * N74.n74_a_Lam M ζ (k + M)) ∧
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ k : ℤ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖n75_j_PhiS ζ t (-1) k‖ ≤ C / t ^ 2 * Real.exp (N74.n74_a_H M / t)) ∧
    ((∀ t : ℝ, 0 < t → ∀ r : ℕ, Differentiable ℂ (n75_m_D M ζ t r)) ∧
    (∀ t : ℝ, 0 < t → ∀ (r : ℕ) (k : ℤ) (m : ℕ), 2 * (M : ℤ) * k + r = m →
      n75_m_D M ζ t r k = 1 / qPochhammer (-(ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ))) m) ∧
    (∀ t : ℝ, 0 < t → ∀ (r : ℕ) (k : ℤ) (j : ℕ), 0 < j → 2 * (M : ℤ) * k + r = -(j : ℤ) →
      n75_m_D M ζ t r k = 2 * ((ζ * cexp (-(t : ℂ))) ^ (j * (j - 1) / 2))⁻¹ *
        qPochhammer (-(ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ))) (j - 1)) ∧
    (∀ J : ℕ, ∃ C : ℝ, ∃ p : ℕ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ r : ℕ, r < 2 * M →
      ∀ k : ℂ, -(J : ℝ) - 1 / 2 ≤ k.re →
      ‖n75_m_D M ζ t r k‖ ≤ C / t ^ p * Real.exp (n75_R (max ((2 * M : ℝ) ^ 2 * t * k.re) 0)
        ((2 * M : ℝ) ^ 2 * t * |k.im|) / ((2 * M : ℝ) ^ 2 * t)))) ∧
    (∀ J : ℕ, 1 ≤ J → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ r : ℕ, r < 2 * M →
      ∀ τ : ℝ, (2 * M : ℝ) ^ 2 * t * |τ| ≤ 2 * π →
      ‖n75_m_D M ζ t r ((((-(J : ℝ) - 1 / 2 : ℝ)) : ℂ) + τ * I)‖ ≤
        C * t ^ (J - 1) * (1 + |τ|) ^ J *
          Real.exp ((π * ((2 * M : ℝ) ^ 2 * t * |τ|) / 2 - ((2 * M : ℝ) ^ 2 * t * |τ|) ^ 2 / 4) /
            ((2 * M : ℝ) ^ 2 * t))) :=
  ⟨n75_j_P172a hζ hM, n75_m_P172 hζ hM, n75_t_P172d hζ hM⟩

end MockTheta.N75
