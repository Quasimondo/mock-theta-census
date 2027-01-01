module

public import MockTheta.N77AD4Out
import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# v288 Corollary 157 (3): the growth of `𝒞₁(e^{−t})`

By Lemma P409 (2), `𝒞₁ = 2 − 𝒞₂ + 2(−q; q)_∞(q²; q²)_∞³/((q; q)_∞(q⁶; q⁶)_∞)`, and with
`(−q; q)_∞ = (q²; q²)_∞/(q; q)_∞` the eta quotient is `E(2t)⁴/(E(t)²E(6t))`. By
`QSeries.Modular.qPochhammerInf_exp_neg`, twice it equals `M·W` with
`M = √(3π/t)e^{π²/(36t)}` exactly (`n77_ad4_main_eq`) and `W = D(2t)⁴/(D(t)²D(6t))`,
`|W − 1| ≤ 103·2e²e^{−2π²/(3t)}`. With `|𝒞₂(e^{−t})| ≤ 49/6` (`n77_ad4_C2_norm_le`) this gives
`𝒞₁(e^{−t}) = M(1 + O(t^{1/2}e^{−π²/(36t)}))` (`n77_ad4_cor157_grow_in`).
-/

@[expose] public section

open Finset Filter Topology Complex Real QSeries.Analytic QSeries.Modular
open scoped QTheory Nat

noncomputable section

namespace MockTheta.N77

lemma n77_ad4_omega0 : ∃ ω : ℂ, ω ^ 2 + ω + 1 = 0 := by
  refine ⟨(-1 + I * ((√3 : ℝ) : ℂ)) / 2, ?_⟩
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  linear_combination (((√3 : ℝ) : ℂ) ^ 2 / 4) * I_sq - (1 / 4) * h3

/-- `|𝒞₂(a)| ≤ 49/6` for `0 < a < 1`. -/
lemma n77_ad4_C2_norm_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : ‖n77_ad1_C2 (a : ℂ)‖ ≤ 49 / 6 := by
  have hg : HasSum (fun n : ℕ ↦ 7 / 6 * (6 / 7 : ℝ) ^ n) (7 / 6 * (1 - 6 / 7)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have h := tsum_of_norm_bounded hg (f := fun n : ℕ ↦
    (a : ℂ) ^ n.choose 2 * ((a : ℂ) ^ 2; (a : ℂ) ^ 2)_n / ((a : ℂ) ^ 3; (a : ℂ) ^ 3)_n)
    fun n ↦ by
      rw [n77_ad2_term_eq ha0 ha1, norm_real, Real.norm_of_nonneg (n77_ad2_T_bound ha0 ha1 n).1]
      exact (n77_ad2_T_bound ha0 ha1 n).2
  rw [n77_ad1_C2]
  refine h.trans (le_of_eq ?_)
  norm_num

/-- `A(s) = √(2π/s)e^{s/24 − π²/(6s)}`, so that `E(s) = A(s)D(s)`. -/
def n77_ad4_A (s : ℝ) : ℝ := √(2 * π / s) * rexp (s / 24 - π ^ 2 / (6 * s))

lemma n77_ad4_pochE {t : ℝ} (ht : 0 < t) (k : ℕ) (hk : 0 < k) :
    (n77_ad4_b t ^ k; n77_ad4_b t ^ k)_∞ = (n77_ad4_A (k * t) : ℂ) * etaDual (k * t) := by
  rw [n77_ad4_b_pow, n77_ad4_A]
  exact qPochhammerInf_exp_neg (by positivity)

/-- `2A(2t)⁴/(A(t)²A(6t)) = √(3π/t)e^{π²/(36t)}`. -/
lemma n77_ad4_main_eq {t : ℝ} (ht : 0 < t) :
    2 * n77_ad4_A (2 * t) ^ 4 / (n77_ad4_A (1 * t) ^ 2 * n77_ad4_A (6 * t)) =
      √(3 * π / t) * rexp (π ^ 2 / (36 * t)) := by
  have hπ := Real.pi_pos
  unfold n77_ad4_A
  have s2 : √(2 * π / (2 * t)) ^ 2 = π / t := by
    rw [Real.sq_sqrt (by positivity)]; field_simp
  have s1 : √(2 * π / (1 * t)) ^ 2 = 2 * π / t := by
    rw [Real.sq_sqrt (by positivity)]; ring
  have s6 : √(2 * π / (6 * t)) * √(3 * π / t) = π / t := by
    rw [← Real.sqrt_mul (by positivity), show 2 * π / (6 * t) * (3 * π / t) = (π / t) ^ 2 by
      field_simp; ring, Real.sqrt_sq (by positivity)]
  have hE : rexp (2 * t / 24 - π ^ 2 / (6 * (2 * t))) ^ 4 =
      rexp (π ^ 2 / (36 * t)) * (rexp (1 * t / 24 - π ^ 2 / (6 * (1 * t))) ^ 2 *
        rexp (6 * t / 24 - π ^ 2 / (6 * (6 * t)))) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1; push_cast; field_simp; ring
  have hp1 : 0 < √(2 * π / (1 * t)) := Real.sqrt_pos.2 (by positivity)
  have hp6 : 0 < √(2 * π / (6 * t)) := Real.sqrt_pos.2 (by positivity)
  rw [div_eq_iff (by positivity)]
  calc 2 * (√(2 * π / (2 * t)) * rexp (2 * t / 24 - π ^ 2 / (6 * (2 * t)))) ^ 4
      = 2 * (√(2 * π / (2 * t)) ^ 2) ^ 2 * rexp (2 * t / 24 - π ^ 2 / (6 * (2 * t))) ^ 4 := by
        ring
    _ = 2 * (π / t) ^ 2 * (rexp (π ^ 2 / (36 * t)) * (rexp (1 * t / 24 - π ^ 2 / (6 * (1 * t))) ^ 2
        * rexp (6 * t / 24 - π ^ 2 / (6 * (6 * t))))) := by rw [s2, hE]
    _ = √(3 * π / t) * rexp (π ^ 2 / (36 * t)) * ((√(2 * π / (1 * t)) *
        rexp (1 * t / 24 - π ^ 2 / (6 * (1 * t)))) ^ 2 * (√(2 * π / (6 * t)) *
        rexp (6 * t / 24 - π ^ 2 / (6 * (6 * t))))) := by
        rw [mul_pow, s1]
        have : 2 * (π / t) ^ 2 = √(3 * π / t) * (2 * π / t) * √(2 * π / (6 * t)) := by
          rw [mul_comm (√(3 * π / t)), mul_assoc, mul_comm _ (√(2 * π / (6 * t))) , s6]; ring
        rw [this]; ring

lemma n77_ad4_mul_sub_one {a b : ℂ} {ε δ B : ℝ} (ha : ‖a - 1‖ ≤ ε) (hb : ‖b - 1‖ ≤ δ)
    (hB : ‖b‖ ≤ B) (hε : 0 ≤ ε) : ‖a * b - 1‖ ≤ ε * B + δ := by
  have e : a * b - 1 = (a - 1) * b + (b - 1) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  gcongr

lemma n77_ad4_norm_le_of {a : ℂ} {ε : ℝ} (ha : ‖a - 1‖ ≤ ε) : ‖a‖ ≤ 1 + ε := by
  have := norm_sub_norm_le a 1
  rw [norm_one] at this; linarith

/-- `|W − 1| ≤ 103ε` for `W = x⁴/(y²z)`, `|x − 1|, |y − 1|, |z − 1| ≤ ε ≤ 1/8`. -/
lemma n77_ad4_W_le {x y z : ℂ} {ε : ℝ} (hε : 0 ≤ ε) (hε8 : ε ≤ 1 / 8) (hx : ‖x - 1‖ ≤ ε)
    (hy : ‖y - 1‖ ≤ ε) (hz : ‖z - 1‖ ≤ ε) : ‖x ^ 4 / (y ^ 2 * z) - 1‖ ≤ 103 * ε := by
  have nx := n77_ad4_norm_le_of hx
  have ny := n77_ad4_norm_le_of hy
  have nz := n77_ad4_norm_le_of hz
  have hy0 : 1 / 2 ≤ ‖y‖ := by
    have := norm_sub_norm_le 1 y; rw [norm_one, norm_sub_rev] at this; linarith
  have hz0 : 1 / 2 ≤ ‖z‖ := by
    have := norm_sub_norm_le 1 z; rw [norm_one, norm_sub_rev] at this; linarith
  have x2 : ‖x ^ 2 - 1‖ ≤ ε * (1 + ε) + ε := by
    rw [sq]; exact n77_ad4_mul_sub_one hx hx nx hε
  have nx2 : ‖x ^ 2‖ ≤ 1 + (ε * (1 + ε) + ε) := n77_ad4_norm_le_of x2
  have x4 : ‖x ^ 4 - 1‖ ≤ (ε * (1 + ε) + ε) * (1 + (ε * (1 + ε) + ε)) + (ε * (1 + ε) + ε) := by
    rw [show x ^ 4 = x ^ 2 * x ^ 2 by ring]
    exact n77_ad4_mul_sub_one x2 x2 nx2 (by positivity)
  have y2 : ‖y ^ 2 - 1‖ ≤ ε * (1 + ε) + ε := by
    rw [sq]; exact n77_ad4_mul_sub_one hy hy ny hε
  have yz : ‖y ^ 2 * z - 1‖ ≤ (ε * (1 + ε) + ε) * (1 + ε) + ε :=
    n77_ad4_mul_sub_one y2 hz nz (by positivity)
  have hd : 1 / 8 ≤ ‖y ^ 2 * z‖ := by
    rw [norm_mul, norm_pow]
    calc (1 : ℝ) / 8 = (1 / 2) ^ 2 * (1 / 2) := by norm_num
      _ ≤ _ := by gcongr
  have hd0 : y ^ 2 * z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hd; norm_num at hd
  rw [div_sub_one hd0, norm_div, div_le_iff₀ (by linarith)]
  have e : x ^ 4 - y ^ 2 * z = (x ^ 4 - 1) - (y ^ 2 * z - 1) := by ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have hε2 : ε * ε ≤ ε / 8 := by nlinarith
  have hε3 : ε * ε * ε ≤ ε / 64 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ 103 * ε)]

lemma n77_ad4_exp_le_inv {x : ℝ} (hx : 0 < x) : rexp (-x) ≤ x⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ hx (by linarith [Real.add_one_le_exp x])

/-- **v288 Corollary 157 (3)**, the inside growth: there is `C` with
`|𝒞₁(e^{−t})/(√(3π/t)e^{π²/(36t)}) − 1| ≤ C·t^{1/2}e^{−π²/(36t)}` for `0 < t ≤ 1/2`.

Scope: of (3), the first asymptotic formula (with an explicit range `0 < t ≤ 1/2` for the
`O`); the outside growth rates of `𝒞₁(e^{+t})`, `𝒞₁⁽²⁾(e^{+t})` are in `N77AD4Grow2`, the limit
of `𝒞₁⋆(e^{+t})` in `n77_ad2_cor157_limits`.
[formalises: v288 Corollary 157 (part 3, growth of C1 inside)] -/
theorem n77_ad4_cor157_grow_in : ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
    ‖n77_ad1_C1 (rexp (-t) : ℂ) / ((√(3 * π / t) * rexp (π ^ 2 / (36 * t)) : ℝ) : ℂ) - 1‖ ≤
      C * (√t * rexp (-(π ^ 2 / (36 * t)))) := by
  obtain ⟨ω, hω⟩ := n77_ad4_omega0
  refine ⟨(2 + 49 / 6) / √(3 * π) + 103 * (2 * Real.exp 2), fun t ht ht2 ↦ ?_⟩
  have hπ := Real.pi_pos
  change ‖n77_ad1_C1 (n77_ad4_b t) / _ - 1‖ ≤ _
  set b := n77_ad4_b t with hbdef
  have hb0 : b ≠ 0 := n77_ad4_b_ne
  have hb := n77_ad4_norm_b_lt ht
  obtain ⟨-, -, hsum⟩ := (n77_ad1_lemmaP409_two hb0 hb).2 ω hω
  have hneg := qPochhammerInf_mul_neg_sq b hb
  have e1 := n77_ad4_pochE ht 1 one_pos
  have e2 := n77_ad4_pochE ht 2 two_pos
  have e6 := n77_ad4_pochE ht 6 (by norm_num)
  rw [pow_one, ← hbdef] at e1
  rw [← hbdef] at e2 e6
  push_cast at e1 e2 e6
  -- `D` bounds
  set ε := 2 * Real.exp 2 * rexp (-(2 * π ^ 2 / (3 * t))) with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have hDc : ∀ c : ℝ, 1 ≤ c → c ≤ 6 → ‖etaDual (c * t) - 1‖ ≤ ε := by
    intro c hc1 hc6
    refine (norm_etaDual_sub_one_le (by positivity) (by nlinarith)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hc6 (by positivity : 0 ≤ π ^ 2 * t)]
  have hε8 : ε ≤ 1 / 8 := by
    have h1 : rexp (-(2 * π ^ 2 / (3 * t))) ≤ rexp (-8) := by
      apply Real.exp_le_exp.2
      have : 8 ≤ 2 * π ^ 2 / (3 * t) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
      linarith
    have h2 : 2 * Real.exp 2 * rexp (-8) ≤ 1 / 8 := by
      rw [mul_assoc, ← Real.exp_add]
      have e1 := Real.add_one_le_exp 1
      have h4 : 4 ≤ rexp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
      have h6 : rexp (2 + -8) = (rexp 2 ^ 3)⁻¹ := by
        rw [← Real.exp_nat_mul, ← Real.exp_neg]; norm_num
      rw [h6, mul_inv_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul h4 h4 (by norm_num) (by positivity)]
    calc ε ≤ 2 * Real.exp 2 * rexp (-8) := by rw [hεdef]; gcongr
      _ ≤ _ := h2
  have hW := n77_ad4_W_le hε0 hε8 (hDc 2 (by norm_num) (by norm_num))
    (hDc 1 le_rfl (by norm_num)) (hDc 6 (by norm_num) le_rfl)
  -- the main identity
  set W := etaDual (2 * t) ^ 4 / (etaDual (1 * t) ^ 2 * etaDual (6 * t)) with hWdef
  set M : ℝ := √(3 * π / t) * rexp (π ^ 2 / (36 * t)) with hMdef
  have hM0 : 0 < M := by positivity
  have hA1 : 0 < n77_ad4_A (1 * t) := by unfold n77_ad4_A; positivity
  have hA6 : 0 < n77_ad4_A (6 * t) := by unfold n77_ad4_A; positivity
  have hD1 : etaDual (1 * t) ≠ 0 := fun h ↦ by
    have := (etaDual_bounds (s := 1 * t) (by positivity) (by linarith)).1
    rw [h, norm_zero] at this; norm_num at this
  have hD6 : etaDual (6 * t) ≠ 0 := fun h ↦ by
    have := (etaDual_bounds (s := 6 * t) (by positivity) (by linarith)).1
    rw [h, norm_zero] at this
    norm_num at this
  have hE1 : (b; b)_∞ ≠ 0 := qPochhammerInf_self_ne_zero hb
  have hQ : 2 * ((-b; b)_∞ * (b ^ 2; b ^ 2)_∞ ^ 3 / ((b; b)_∞ * (b ^ 6; b ^ 6)_∞)) =
      (M : ℂ) * W := by
    have hm := n77_ad4_main_eq ht
    have hnb : (-b; b)_∞ = (b ^ 2; b ^ 2)_∞ / (b; b)_∞ := by
      rw [eq_div_iff hE1, mul_comm, hneg]
    rw [hnb, e1, e2, e6, hWdef, hMdef, ← hm]
    push_cast
    have hA1c : (n77_ad4_A (1 * t) : ℂ) ≠ 0 := by exact_mod_cast hA1.ne'
    have hA6c : (n77_ad4_A (6 * t) : ℂ) ≠ 0 := by exact_mod_cast hA6.ne'
    field_simp
  have hC1 : n77_ad1_C1 b = 2 - n77_ad1_C2 b + (M : ℂ) * W := by
    rw [← hQ]; linear_combination hsum
  have hC2 := n77_ad4_C2_norm_le (Real.exp_pos (-t)) (Real.exp_lt_one_iff.2 (by linarith))
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
  have hsplit : n77_ad1_C1 b / (M : ℂ) - 1 = (2 - n77_ad1_C2 b) / (M : ℂ) + (W - 1) := by
    rw [hC1]; field_simp; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  -- first term
  have hT1 : ‖(2 - n77_ad1_C2 b) / (M : ℂ)‖ ≤ (2 + 49 / 6) / √(3 * π) *
      (√t * rexp (-(π ^ 2 / (36 * t)))) := by
    rw [norm_div, norm_real, Real.norm_of_nonneg hM0.le]
    have hn : ‖(2 : ℂ) - n77_ad1_C2 b‖ ≤ 2 + 49 / 6 := by
      refine (norm_sub_le _ _).trans ?_
      rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
      rw [hbdef, n77_ad4_b]; linarith
    have hM : M = √(3 * π) / √t * rexp (π ^ 2 / (36 * t)) := by
      rw [hMdef, Real.sqrt_div' _ ht.le]
    have hst : 0 < √t := Real.sqrt_pos.2 ht
    have h3 : 0 < √(3 * π) := Real.sqrt_pos.2 (by positivity)
    rw [div_le_iff₀ hM0, hM]
    have hex : rexp (-(π ^ 2 / (36 * t))) * rexp (π ^ 2 / (36 * t)) = 1 := by
      rw [← Real.exp_add]; simp
    calc ‖(2 : ℂ) - n77_ad1_C2 b‖ ≤ 2 + 49 / 6 := hn
      _ = (2 + 49 / 6) / √(3 * π) * (√t * rexp (-(π ^ 2 / (36 * t)))) *
          (√(3 * π) / √t * rexp (π ^ 2 / (36 * t))) := by
          field_simp
          exact hex.symm
  -- second term
  have hkey : rexp (-(2 * π ^ 2 / (3 * t))) ≤ √t * rexp (-(π ^ 2 / (36 * t))) := by
    have hsplit2 : rexp (-(2 * π ^ 2 / (3 * t))) =
        rexp (-(23 * π ^ 2 / (36 * t))) * rexp (-(π ^ 2 / (36 * t))) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    rw [hsplit2]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hx : 0 < 23 * π ^ 2 / (36 * t) := by positivity
    refine (n77_ad4_exp_le_inv hx).trans ?_
    rw [inv_div, div_le_iff₀ (by positivity)]
    have hst : t ≤ √t := by
      have := Real.sqrt_le_sqrt (show t ^ 2 ≤ t by nlinarith)
      rwa [Real.sqrt_sq ht.le] at this
    have h36 : (36 : ℝ) ≤ 23 * π ^ 2 := by nlinarith [Real.pi_gt_three]
    nlinarith [mul_le_mul_of_nonneg_right h36 (Real.sqrt_nonneg t)]
  have hT2 : ‖W - 1‖ ≤ 103 * (2 * Real.exp 2) * (√t * rexp (-(π ^ 2 / (36 * t)))) := by
    refine hW.trans ?_
    rw [hεdef]
    have := Real.exp_pos 2
    nlinarith
  linarith

end MockTheta.N77
