module

public import MockTheta.N73FT109
public import MockTheta.Corollary9
public import MockTheta.N75NPair1
public import QSeries.Analytic.BaileyRhoInf
import Mathlib.Tactic

/-!
# Statement (P) of v99 Corollary 6 for every `k`: Bringmann–Lovejoy–Rolen Proposition 3.2 for
`F₁` and `F₃`

For `1 ≤ ℓ ≤ k` and `0 < |q| < 1` let
`F₁(k, ℓ; q) = Σ_{n≥0} (−1)ⁿq^{n(n+1)/2}(q)_n H_n(k, ℓ; 0; q)` and
`F₃(k, ℓ; q) = Σ_{n≥1} (−1)ⁿq^{n(n+1)/2}(q)_{n−1} H_n(k, ℓ; 1; q)` (`N6.n6_t278_H`; these are
`n6_t278_F1`, `n6_t278_F3` read at `q`). Then the positive halves of the components
`(α, β) = (2k + 1, 2k − 2ℓ + 1)` and `(1, 2k − 2ℓ + 1)` of `U_k` (Theorem 109 of v99) are
`q^{Q(a)}F₁(k, ℓ; q)` and `−q^{Q(a)}F₃(k, ℓ; q)` (`n77_xx_P1`, `n77_xx_P3`).

Proof: Bailey's lemma with `ρ₁ → ∞`, `ρ₂ = aq` (`QSeries.Analytic.BaileyRhoInf`) applied to the
pairs of Lemma 3.1 of the paper (`N75.n75_l_pairQ`, `N75.n75_n_lemma31one`) gives
`F₁ = (1 − q)Σ_r (−1)^r q^{r(r+1)/2}α_r` and `F₃ = Σ_{r≥1} (−1)^r q^{r(r+1)/2}α_r/(1 − q^r)`; the
terms of these sums are the rows `n = r`, `n = −r − 1` (resp. `n = ±r`) of the cone sums, because
the cones are `V105.IB` and `Ico (−|n|) |n|` row by row (`V105.cone_iff_B`, `V105.cone_iff_A`).
-/

@[expose] public section

open Complex Filter Topology Finset MockTheta.N60 MockTheta.N65 MockTheta.N73
open scoped Real QTheory

noncomputable section

namespace MockTheta.N77

/-! ## The series -/

/-- `F₁(k, ℓ; q) = Σ_n (−1)ⁿq^{n(n+1)/2}(q)_n H_n(k, ℓ; 0; q)`. -/
def n77_xx_F1 (k ℓ : ℕ) (q : ℂ) : ℂ :=
  ∑' n : ℕ, (-1) ^ n * q ^ ((n + 1).choose 2) * (q; q)_n * N6.n6_t278_H q k ℓ 0 n

/-- `F₃(k, ℓ; q) = Σ_{n≥1} (−1)ⁿq^{n(n+1)/2}(q)_{n−1}H_n(k, ℓ; 1; q)` (index shifted by one). -/
def n77_xx_F3 (k ℓ : ℕ) (q : ℂ) : ℂ :=
  ∑' n : ℕ, (-1) ^ (n + 1) * q ^ ((n + 2).choose 2) * (q; q)_n * N6.n6_t278_H q k ℓ 1 (n + 1)

lemma n77_xx_alpha_sum (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) {q : ℂ} (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) : Summable fun r ↦ ‖N75.n75_l_alpha q k ℓ r‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
    (N75.n75_l_alpha_summable k ℓ h1 h2 hq0 hq)
  exact le_div_self (norm_nonneg _) (pow_pos (norm_pos_iff.2 hq0) r)
    (pow_le_one₀ (norm_nonneg _) hq.le)

/-- `F₁ = (1 − q)Σ_r (−1)^r q^{r(r+1)/2}α_r` (Bailey's lemma, `ρ₁ → ∞`, `ρ₂ = q`). -/
lemma n77_xx_F1_hecke (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) {q : ℂ} (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (-1) ^ n * q ^ ((n + 1).choose 2) * (q; q)_n * N6.n6_t278_H q k ℓ 0 n)
      ((1 - q) * ∑' r, (-1) ^ r * q ^ ((r + 1).choose 2) * N75.n75_l_alpha q k ℓ r) := by
  have h := QSeries.Analytic.BaileyRhoInf.hasSum_q hq0 hq (N75.n75_l_alpha q k ℓ)
    (n77_xx_alpha_sum k ℓ h1 h2 hq0 hq)
  refine h.congr_fun fun n ↦ ?_
  rw [QSeries.Analytic.BaileyAvg.beta, N75.n75_l_pairQ (N75.n75_l_gen hq0 hq) k ℓ h1 h2 n]

/-- `F₃ = Σ_{r≥1} (−1)^r q^{r(r+1)/2}α_r/(1 − q^r)` (Bailey's lemma, `a = 1`). -/
lemma n77_xx_F3_hecke (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) {q : ℂ} (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (-1) ^ (n + 1) * q ^ ((n + 2).choose 2) * (q; q)_n *
        N6.n6_t278_H q k ℓ 1 (n + 1))
      (∑' r, (-1) ^ (r + 1) * q ^ ((r + 2).choose 2) * N75.n75_l_alpha1 q k ℓ (r + 1) /
        (1 - q ^ (r + 1))) := by
  have hα0 : N75.n75_l_alpha1 q k ℓ 0 = 0 := by simp [N75.n75_l_alpha1]
  have h := QSeries.Analytic.BaileyRhoInf.hasSum_one hq0 hq (N75.n75_l_alpha1 q k ℓ) hα0
    (N75.n75_l_alpha1_summable k ℓ h1 h2 hq0 hq)
  refine h.congr_fun fun n ↦ ?_
  rw [QSeries.Analytic.BaileyOne.beta1, N75.n75_n_lemma31one k ℓ h1 h2 q hq0 hq (n + 1) (by omega)]

/-! ## The terms of the positive halves -/

/-- `(−1)^{n+ν}q^{e}`, `e = (pn² + αn)/2 − (p′ν² + βν)/2`, `α = 2a + 1`. -/
def n77_xx_G (k ℓ a : ℕ) (q : ℂ) (p : ℤ × ℤ) : ℂ :=
  (-1 : ℂ) ^ (p.1 + p.2) * q ^ V105.eP k ℓ a p.1 p.2

/-- The summand of the cone sum `𝒩⁺_{(α, β)}` at `q`. -/
def n77_xx_f (k ℓ a : ℕ) (q : ℂ) (p : ℤ × ℤ) : ℂ :=
  if V105.coneP k ℓ a p.1 p.2 then n77_xx_G k ℓ a q p else 0

/-- `p|Y| = p′|X|` does not happen. -/
lemma n77_xx_ne (k ℓ a : ℕ) (ha : a ≤ k) (n ν : ℤ) :
    (2 * k + 3 : ℤ) * |2 * (2 * k + 1) * ν + (2 * ((k : ℤ) - ℓ) + 1)| ≠
      (2 * k + 1) * |2 * (2 * k + 3) * n + (2 * a + 1)| := by
  intro h
  set Y := |2 * (2 * k + 1) * ν + (2 * ((k : ℤ) - ℓ) + 1)|
  have hak : (a : ℤ) ≤ k := by exact_mod_cast ha
  obtain ⟨j, hj⟩ : ∃ j : ℤ, 2 * (2 * (a : ℤ) + 1) = (2 * k + 3) * j := by
    rcases abs_cases (2 * (2 * (k : ℤ) + 3) * n + (2 * a + 1)) with ⟨hX, -⟩ | ⟨hX, -⟩ <;>
      rw [hX] at h
    · exact ⟨2 * (2 * k + 3) * n + (2 * a + 1) - Y - 4 * n, by linear_combination h⟩
    · exact ⟨(2 * (2 * k + 3) * n + (2 * a + 1)) + Y - 4 * n, by linear_combination -h⟩
  have hj0 : 0 < j := by
    by_contra hc; push Not at hc; nlinarith
  have hj2 : j < 2 := by
    by_contra hc; push Not at hc; nlinarith
  have : j = 1 := by omega
  subst this; omega

lemma n77_xx_two_eP (k ℓ a : ℕ) (n ν : ℤ) :
    2 * V105.eP k ℓ a n ν = (2 * k + 3) * n ^ 2 + (2 * a + 1) * n -
      ((2 * k + 1) * ν ^ 2 + (2 * ((k : ℤ) - ℓ) + 1) * ν) := by
  rw [V105.eP, mul_sub, V105.two_en, V105.two_eν]

/-- The point `r = a + (n, ν)` of the class `(α/(2p), β/(2p′))`: `Q(r) = Q(a) + e`. -/
lemma n77_xx_Q (k ℓ a : ℕ) (n : ℤ × ℤ) :
    n60f_Q k (n60f_pt (n60f_ev k (2 * a + 1) (2 * ((k : ℤ) - ℓ) + 1)) n) =
      n60f_Q k (n60f_ev k (2 * a + 1) (2 * ((k : ℤ) - ℓ) + 1)) + V105.eP k ℓ a n.1 n.2 := by
  have h1 := n60f_N1_pos k
  have h2 := n60f_N2_pos k
  have hQ := n60f_Q_XY (k := k) (n60f_pt (n60f_ev k (2 * a + 1) (2 * ((k : ℤ) - ℓ) + 1)) n)
  have hQ0 := n60f_Q_XY (k := k) (n60f_ev k (2 * a + 1) (2 * ((k : ℤ) - ℓ) + 1))
  have h0 := n60f_X_ev (k := k) (2 * a + 1) (2 * ((k : ℤ) - ℓ) + 1) (0, 0)
  have h0' := n60f_Y_ev (k := k) (2 * a + 1) (2 * ((k : ℤ) - ℓ) + 1) (0, 0)
  simp only [Prod.mk_zero_zero, Int.cast_zero, Prod.fst_zero, Prod.snd_zero,
    show n60f_pt (n60f_ev k (2 * a + 1) (2 * ((k : ℤ) - ℓ) + 1)) (0 : ℤ × ℤ) =
      n60f_ev k (2 * a + 1) (2 * ((k : ℤ) - ℓ) + 1) by simp] at h0 h0'
  rw [n60f_X_ev, n60f_Y_ev] at hQ
  rw [h0, h0'] at hQ0
  have he : (2 * V105.eP k ℓ a n.1 n.2 : ℤ) = _ := n77_xx_two_eP k ℓ a n.1 n.2
  have he' : (2 : ℝ) * (V105.eP k ℓ a n.1 n.2 : ℝ) = (((2 * k + 3) * n.1 ^ 2 + (2 * a + 1) * n.1 -
      ((2 * k + 1) * n.2 ^ 2 + (2 * ((k : ℤ) - ℓ) + 1) * n.2) : ℤ) : ℝ) := by
    rw [← he]; push_cast; ring
  push_cast at hQ hQ0 he'
  rw [n60f_N1_eq, n60f_N2_eq] at hQ hQ0
  have hpp : (0 : ℝ) < 8 * (2 * k + 3) * (2 * k + 1) := by positivity
  apply mul_left_cancel₀ hpp.ne'
  linear_combination hQ - hQ0 - 4 * (2 * (k : ℝ) + 3) * (2 * k + 1) * he'

/-- The term of `n73f_gp` is `e(Q(a)z)` times the cone summand at `q = e(z)`. -/
lemma n77_xx_gp (k ℓ a : ℕ) (ha : a ≤ k) (z : ℂ) (n : ℤ × ℤ) :
    n73f_gp k (n60f_ev k (2 * a + 1) (2 * ((k : ℤ) - ℓ) + 1)) z n =
      cexp (2 * π * I * z * n60f_Q k (n60f_ev k (2 * a + 1) (2 * ((k : ℤ) - ℓ) + 1))) *
        n77_xx_f k ℓ a (cexp (2 * π * I * z)) n := by
  set c := n60f_ev k (2 * a + 1) (2 * ((k : ℤ) - ℓ) + 1)
  have hQ := n77_xx_Q k ℓ a n
  have hXY := n60f_Q_XY (k := k) (n60f_pt c n)
  have hX := n60f_X_ev (k := k) (2 * a + 1) (2 * ((k : ℤ) - ℓ) + 1) n
  have hY := n60f_Y_ev (k := k) (2 * a + 1) (2 * ((k : ℤ) - ℓ) + 1) n
  have hexp : cexp (2 * π * I * (n60f_Q k (n60f_pt c n) : ℂ) * z) =
      cexp (2 * π * I * z * n60f_Q k c) * cexp (2 * π * I * z) ^ V105.eP k ℓ a n.1 n.2 := by
    rw [← Complex.exp_int_mul, ← Complex.exp_add, hQ]; congr 1; push_cast; ring
  have h1 := n60f_N1_pos k
  have h2 := n60f_N2_pos k
  rw [n60f_N1_eq] at h1 hXY
  rw [n60f_N2_eq] at h2 hXY
  simp only [n73f_gp, n77_xx_f, n65e_lW, n60f_w, n77_xx_G, hexp]
  set X := n60f_X k (n60f_pt c n)
  set Y := n60f_Y k (n60f_pt c n)
  set Xi : ℤ := 2 * (2 * k + 3) * n.1 + (2 * a + 1) with hXi
  set Yi : ℤ := 2 * (2 * k + 1) * n.2 + (2 * ((k : ℤ) - ℓ) + 1) with hYi
  have kX : ((((2 * k + 1 : ℤ) * |Xi|) : ℤ) : ℝ) = (2 * k + 1 : ℝ) * |X| := by
    rw [hX, hXi]; push_cast; ring_nf
  have kY : ((((2 * k + 3 : ℤ) * |Yi|) : ℤ) : ℝ) = (2 * k + 3 : ℝ) * |Y| := by
    rw [hY, hYi]; push_cast; ring_nf
  have hc : V105.coneP k ℓ a n.1 n.2 ↔ (2 * k + 3 : ℝ) * |Y| < (2 * k + 1) * |X| := by
    rw [← kX, ← kY, Int.cast_lt]
  have hne : (2 * k + 3 : ℝ) * |Y| ≠ (2 * k + 1) * |X| := by
    rw [← kX, ← kY, Ne, Int.cast_inj]
    exact n77_xx_ne k ℓ a ha n.1 n.2
  have hX0 := abs_nonneg X
  have hY0 := abs_nonneg Y
  have hX2 : X ^ 2 = |X| ^ 2 := (sq_abs X).symm
  have hY2 : Y ^ 2 = |Y| ^ 2 := (sq_abs Y).symm
  by_cases hcone : V105.coneP k ℓ a n.1 n.2
  · have hc' := hc.1 hcone
    have hYX : |Y| < |X| := by nlinarith
    have hsq : ((2 * k + 3 : ℝ) * |Y|) ^ 2 < ((2 * k + 1) * |X|) ^ 2 :=
      pow_lt_pow_left₀ hc' (by positivity) two_ne_zero
    have h3 : (2 * k + 3 : ℝ) * ((2 * k + 3) * |Y| ^ 2) <
        (2 * k + 3) * ((2 * k + 1) * |X| ^ 2) := by
      nlinarith
    have h4 := lt_of_mul_lt_mul_left h3 h1.le
    have hQpos : 0 < n60f_Q k (n60f_pt c n) := by
      by_contra hc0; push Not at hc0
      have := mul_nonpos_of_nonneg_of_nonpos
        (by positivity : (0 : ℝ) ≤ 8 * (2 * k + 3) * (2 * k + 1)) hc0
      rw [hXY, hX2, hY2] at this; linarith
    have e1 : (n60f_N1 k : ℝ) * |Y| < n60f_N2 k * |X| := by
      rw [n60f_N1_eq, n60f_N2_eq]; exact hc'
    rw [if_pos hQpos, if_pos hcone, V209.half3, V209.half3, if_pos e1, if_neg (by linarith),
      if_neg (by linarith)]
    push_cast; ring
  · rw [if_neg hcone, mul_zero]
    split_ifs with hQpos
    · have hlt : ¬ (2 * k + 3 : ℝ) * |Y| < (2 * k + 1) * |X| := fun h ↦ hcone (hc.2 h)
      have hXY' : ¬ |X| ≤ |Y| := fun h ↦ by
        have h5 := pow_le_pow_left₀ hX0 h 2
        have h6 := mul_pos (by positivity : (0 : ℝ) < 8 * (2 * k + 3) * (2 * k + 1)) hQpos
        rw [hXY, hX2, hY2] at h6; nlinarith
      rw [V209.half3, V209.half3, n60f_N1_eq, n60f_N2_eq, if_neg hlt, if_neg hne, if_neg
        (fun h ↦ hXY' h.le), if_neg (fun h ↦ hXY' h.le)]
      simp
    · rfl

/-! ## The cone sums row by row -/

lemma n77_xx_row (k ℓ a : ℕ) (q : ℂ) (T : ℤ → Finset ℤ)
    (hT : ∀ n ν, V105.coneP k ℓ a n ν ↔ ν ∈ T n) (n : ℤ) :
    HasSum (fun ν ↦ n77_xx_f k ℓ a q (n, ν)) (∑ ν ∈ T n, n77_xx_G k ℓ a q (n, ν)) := by
  have e : (fun ν ↦ n77_xx_f k ℓ a q (n, ν)) =
      fun ν ↦ if ν ∈ T n then n77_xx_G k ℓ a q (n, ν) else 0 := by
    funext ν; exact if_congr (hT n ν) rfl rfl
  rw [e]
  have h : HasSum (fun ν : ℤ ↦ if ν ∈ T n then n77_xx_G k ℓ a q (n, ν) else 0)
      (∑ ν ∈ T n, if ν ∈ T n then n77_xx_G k ℓ a q (n, ν) else 0) :=
    hasSum_sum_of_ne_finset_zero (fun ν hν ↦ if_neg hν)
  rwa [sum_congr rfl fun ν hν ↦ if_pos hν] at h

lemma n77_xx_cone1 (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (n ν : ℤ) :
    V105.coneP k ℓ k n ν ↔ ν ∈ V105.IB n := by
  rw [V105.cone_iff_B k ℓ k hℓ le_rfl, ← V105.DB_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact h
    · omega
  · intro h; exact Or.inl ⟨h, by omega⟩

lemma n77_xx_cone0 (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (n ν : ℤ) :
    V105.coneP k ℓ 0 n ν ↔ ν ∈ Ico (-|n|) |n| := by
  have h := V105.cone_iff_A k ℓ 0 hℓ1 hℓ (Nat.zero_le k) (-n) ν
  rw [neg_neg] at h
  rw [h, ← abs_neg n, ← V105.DA_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact h
    · omega
  · intro h; exact Or.inl ⟨h, by omega⟩

lemma n77_xx_two_choose (r : ℕ) : (2 * ((r + 1).choose 2 : ℕ) : ℤ) = r * (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.choose_succ_succ' (r + 1) 1, Nat.choose_one_right]
    push_cast at ih ⊢
    linear_combination ih

/-- The shells of `F₁`: `(1 − q)(−1)^r q^{r(r+1)/2}α_r` is the sum of the rows `n = r` and
`n = −r − 1` of the cone sum of `(2k + 1, β)`. -/
lemma n77_xx_shell1 (k ℓ : ℕ) {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (r : ℕ) :
    (1 - q) * ((-1) ^ r * q ^ ((r + 1).choose 2) * N75.n75_l_alpha q k ℓ r) =
      ∑ ν ∈ V105.IB r, n77_xx_G k ℓ k q ((r : ℤ), ν) +
        ∑ ν ∈ V105.IB (-((r : ℤ) + 1)), n77_xx_G k ℓ k q (-((r : ℤ) + 1), ν) := by
  have hI1 : V105.IB (r : ℤ) = Icc (-(r : ℤ)) r := by simp [V105.IB]
  have hI2 : V105.IB (-((r : ℤ) + 1)) = Icc (-(r : ℤ)) r := by
    rw [V105.IB, if_neg (by omega)]; congr 1 <;> ring
  rw [hI1, hI2, ← sum_add_distrib, N75.n75_l_alpha, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun ν _ ↦ ?_
  simp only [n77_xx_G]
  have hc := n77_xx_two_choose r
  have h1 := n77_xx_two_eP k ℓ k r ν
  have h2 := n77_xx_two_eP k ℓ k (-((r : ℤ) + 1)) ν
  have he := V105.two_eν k ℓ ν
  have e1 : V105.eP k ℓ k r ν =
      (((k + 1) * r ^ 2 + k * r + (r + 1).choose 2 : ℕ) : ℤ) + -V105.eν k ℓ ν := by
    push_cast; linarith
  have e2 : V105.eP k ℓ k (-((r : ℤ) + 1)) ν =
      (((k + 1) * r ^ 2 + k * r + (r + 1).choose 2 : ℕ) : ℤ) + ((2 * r + 1 : ℕ) : ℤ) +
        -V105.eν k ℓ ν := by
    push_cast; linarith
  rw [e1, e2, zpow_add₀ hq0, zpow_add₀ hq0, zpow_add₀ hq0]
  simp only [zpow_natCast]
  rw [zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_natCast]
  rw [show -((r : ℤ) + 1) = -(r : ℤ) - 1 by ring, N75.n75_l_neg_one_zpow]
  have h1q : (1 : ℂ) - q ≠ 0 := sub_ne_zero.2 (Ne.symm hq1)
  field_simp
  ring

/-- The shells of `F₃`: minus the `r + 1`-st term of `F₃` is the sum of the rows `n = ±(r + 1)`
of the cone sum of `(1, β)`. -/
lemma n77_xx_shell3 (k ℓ : ℕ) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (r : ℕ) :
    -((-1) ^ (r + 1) * q ^ ((r + 2).choose 2) * N75.n75_l_alpha1 q k ℓ (r + 1) /
        (1 - q ^ (r + 1))) =
      ∑ ν ∈ Ico (-|((r + 1 : ℕ) : ℤ)|) |((r + 1 : ℕ) : ℤ)|,
          n77_xx_G k ℓ 0 q (((r + 1 : ℕ) : ℤ), ν) +
        ∑ ν ∈ Ico (-|-((r + 1 : ℕ) : ℤ)|) |-((r + 1 : ℕ) : ℤ)|,
          n77_xx_G k ℓ 0 q (-((r + 1 : ℕ) : ℤ), ν) := by
  rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _), ← sum_add_distrib, N75.n75_l_alpha1,
    mul_sum, mul_sum, sum_div, ← sum_neg_distrib]
  refine sum_congr rfl fun ν _ ↦ ?_
  simp only [n77_xx_G]
  set R := r + 1 with hR
  clear_value R
  have hc := n77_xx_two_choose (r + 1)
  have h1 := n77_xx_two_eP k ℓ 0 R ν
  have h2 := n77_xx_two_eP k ℓ 0 (-(R : ℤ)) ν
  have hRR : R ≤ (k + 1) * R ^ 2 := by nlinarith
  have he := V105.two_eν k ℓ ν
  have hC : (2 * ((r + 2).choose 2 : ℕ) : ℤ) = R * (R + 1) := by
    rw [show r + 2 = r + 1 + 1 by ring, hc, hR]
  have e2 : V105.eP k ℓ 0 (-(R : ℤ)) ν =
      (((k + 1) * R ^ 2 - R + (r + 2).choose 2 : ℕ) : ℤ) + -V105.eν k ℓ ν := by
    rw [Nat.cast_add, Nat.cast_sub hRR]
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0)
    push_cast
    linear_combination h2 + he - hC
  have e1 : V105.eP k ℓ 0 R ν = V105.eP k ℓ 0 (-(R : ℤ)) ν + R := by
    have : (2 : ℤ) * V105.eP k ℓ 0 R ν = 2 * (V105.eP k ℓ 0 (-(R : ℤ)) ν + R) := by
      rw [h1, mul_add, h2]; ring
    linarith
  rw [e1, zpow_add₀ hq0, e2, zpow_add₀ hq0]
  simp only [zpow_natCast]
  have hq1 : (1 : ℂ) - q ^ R ≠ 0 :=
    sub_ne_zero.2 (QSeries.Analytic.BaileyRhoInf.pow_ne_one hq R (by omega)).symm
  have hs1 : (-1 : ℂ) ^ ((R : ℤ) + ν) = (-1) ^ R * (-1) ^ ν := by
    rw [zpow_add₀ (by norm_num), zpow_natCast]
  have hs2 : (-1 : ℂ) ^ (-(R : ℤ) + ν) = (-1) ^ R * (-1) ^ ν := by
    rw [zpow_add₀ (by norm_num), zpow_neg, zpow_natCast]
    congr 1
    rcases neg_one_pow_eq_or ℂ R with h | h <;> rw [h] <;> norm_num
  rw [hs1, hs2, show (1 : ℂ) - q ^ (2 * R) = (1 - q ^ R) * (1 + q ^ R) by ring, pow_add]
  field_simp
  ring

/-! ## (P) -/

/-- The cone sum of `(2k + 1, β)` is `F₁`. -/
lemma n77_xx_cone_F1 (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) {q : ℂ} (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) (hs : Summable (n77_xx_f k ℓ k q)) :
    ∑' p, n77_xx_f k ℓ k q p = n77_xx_F1 k ℓ q := by
  have hq1 : q ≠ 1 := by rintro rfl; simp at hq
  have hrow := hs.hasSum.prod_fiberwise (n77_xx_row k ℓ k q V105.IB (n77_xx_cone1 k ℓ h1 h2))
  have key := hrow.nat_add_neg_add_one.congr_fun fun r ↦ n77_xx_shell1 k ℓ hq0 hq1 r
  rw [n77_xx_F1, (n77_xx_F1_hecke k ℓ h1 h2 hq0 hq).tsum_eq, ← tsum_mul_left, key.tsum_eq]

/-- The cone sum of `(1, β)` is `−F₃`. -/
lemma n77_xx_cone_F3 (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) {q : ℂ} (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) (hs : Summable (n77_xx_f k ℓ 0 q)) :
    ∑' p, n77_xx_f k ℓ 0 q p = -n77_xx_F3 k ℓ q := by
  have hrow := hs.hasSum.prod_fiberwise
    (n77_xx_row k ℓ 0 q (fun n ↦ Ico (-|n|) |n|) (n77_xx_cone0 k ℓ h1 h2))
  have hsh := (hasSum_nat_add_iff' 1).2 hrow.nat_add_neg
  have key : HasSum (fun r : ℕ ↦ -((-1) ^ (r + 1) * q ^ ((r + 2).choose 2) *
      N75.n75_l_alpha1 q k ℓ (r + 1) / (1 - q ^ (r + 1)))) (∑' p, n77_xx_f k ℓ 0 q p) := by
    convert hsh using 1
    · funext r; rw [n77_xx_shell3 k ℓ hq0 hq r]
    · simp
  rw [n77_xx_F3, (n77_xx_F3_hecke k ℓ h1 h2 hq0 hq).tsum_eq, ← tsum_neg, key.tsum_eq]

end MockTheta.N77
