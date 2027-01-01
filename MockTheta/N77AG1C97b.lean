module

public import MockTheta.N77AG1C97a
public import MockTheta.N77AB2C154num
import Mathlib.Tactic

/-!
# v232 Corollary 97 (b): `OE(n) − M_J(n) − (−1)ⁿW_J(n) = O(n^{−3/4}e^w)` and its limsup

`X(n) = OE(n) − M_J(n) − (−1)ⁿW_J(n)`, `w = √(Vn)/2`. From Theorem 243 and Corollary 97 (a):
`|X(n)| = K₄n^{−3/4}e^w|br(n)| + O(n^{−5/4}e^w)` (`n77_ag1_X_lead`). The bracket satisfies
`|br(n)| ≤ A = (a₊² + a₋²)^{1/2} = 2^{1/4}` (Cauchy–Schwarz, the squares of the two cosines add to
`1`), and along `n = 4m` it is `a₋cos θ − a₊sin θ`, `θ = w + π/8`, which is `A` at `θ = θ* + 2πk`,
`θ* = −arccos(a₋/A)`; since `w(n + 4) − w(n) → 0` and `w → ∞`, `θ(4m)` comes within any `δ` of
`θ* + 2πk` for some `k` and arbitrarily large `m` (`n77_ag1_hit`).
-/

@[expose] public section

open Complex Real Set Filter

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.V210 MockTheta.V215 MockTheta.Z7 MockTheta.N71

/-- `X(n) = OE(n) − M_J(n) − (−1)ⁿW_J(n)`. -/
def n77_ag1_X (n : ℕ) : ℂ :=
  (OE n : ℂ) - (MJn (n71_f_J n) n + (((-1) ^ n * WJ V190.bP (n71_f_J n) n : ℝ) : ℂ))

/-- `A = (a₊² + a₋²)^{1/2}`. -/
def n77_ag1_A : ℝ := √(N44.n44_ap ^ 2 + N44.n44_am ^ 2)

lemma n77_ag1_am_pos : 0 < N44.n44_am := by
  unfold N44.n44_am
  have : √3 < 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact Real.rpow_pos_of_pos (by linarith) _

lemma n77_ag1_ap_pos : 0 < N44.n44_ap := by unfold N44.n44_ap; positivity

lemma n77_ag1_A_pos : 0 < n77_ag1_A := by
  have := n77_ag1_am_pos; unfold n77_ag1_A; positivity

lemma n77_ag1_A_sq : n77_ag1_A ^ 2 = N44.n44_ap ^ 2 + N44.n44_am ^ 2 := by
  unfold n77_ag1_A; rw [Real.sq_sqrt (by positivity)]

/-- `|X(n) − K₄n^{−3/4}e^w|br(n)|| ≤ Cn^{−5/4}e^w`. -/
lemma n77_ag1_X_lead : ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    |(‖n77_ag1_X n‖ - n77_ag1_K4 * (n : ℝ) ^ (-(3 / 4 : ℝ)) * Real.exp (N44.n44_wn n) *
      |n77_ag1_br n|)| ≤ C * ((n : ℝ) ^ (-(5 / 4 : ℝ)) * Real.exp (N44.n44_wn n)) := by
  obtain ⟨K1, N1, h1⟩ := n77_ag1_T243
  obtain ⟨K2, N2, h2⟩ := n77_ag1_C97a
  refine ⟨K1 + K2, max N1 N2, fun n hn ↦ ?_⟩
  have e1 := h1 n (le_of_max_le_left hn)
  have e2 := h2 n (le_of_max_le_right hn)
  have hw : Real.exp (√(Vcl * n) / 2) = Real.exp (N44.n44_wn n) := rfl
  rw [hw] at e1
  have hX : (OE n : ℂ) - (MJn (n71_f_J n) n +
      (((-1) ^ n * WJ V190.bP (n71_f_J n) n + n77_ag1_F4 n : ℝ) : ℂ)) =
      n77_ag1_X n - (n77_ag1_F4 n : ℂ) := by
    rw [n77_ag1_X]; push_cast; ring
  rw [hX] at e1
  have hK4 : 0 ≤ n77_ag1_K4 * (n : ℝ) ^ (-(3 / 4 : ℝ)) * Real.exp (N44.n44_wn n) := by
    have := N71.n71_f_Vpos; unfold n77_ag1_K4; positivity
  have e3 : |(‖n77_ag1_X n‖ - |n77_ag1_F4 n|)| ≤ ‖n77_ag1_X n - (n77_ag1_F4 n : ℂ)‖ := by
    have := abs_norm_sub_norm_le (n77_ag1_X n) (n77_ag1_F4 n : ℂ)
    rwa [Complex.norm_real, Real.norm_eq_abs] at this
  have e4 : |((|n77_ag1_F4 n|) - n77_ag1_K4 * (n : ℝ) ^ (-(3 / 4 : ℝ)) *
      Real.exp (N44.n44_wn n) * |n77_ag1_br n|)| ≤ |n77_ag1_F4 n - n77_ag1_K4 *
        (n : ℝ) ^ (-(3 / 4 : ℝ)) * Real.exp (N44.n44_wn n) * n77_ag1_br n| := by
    rw [← abs_of_nonneg hK4, ← abs_mul, abs_of_nonneg hK4]
    exact abs_abs_sub_abs_le_abs_sub _ _
  calc _ ≤ |(‖n77_ag1_X n‖ - |n77_ag1_F4 n|)| + |((|n77_ag1_F4 n|) - n77_ag1_K4 *
        (n : ℝ) ^ (-(3 / 4 : ℝ)) * Real.exp (N44.n44_wn n) * |n77_ag1_br n|)| :=
        abs_sub_le _ _ _
    _ ≤ _ := by linarith

/-- `|br(n)| ≤ A`. -/
lemma n77_ag1_br_le (n : ℕ) : |n77_ag1_br n| ≤ n77_ag1_A := by
  set x := Real.cos (N44.n44_wn n + 5 * π / 8 - π * n / 2)
  set y := Real.cos (N44.n44_wn n + π / 8 + π * n / 2)
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    have : N44.n44_wn n + 5 * π / 8 - π * n / 2 =
        (N44.n44_wn n + π / 8 + π * n / 2) + π / 2 - n * π := by ring
    simp only [x, y]
    rw [this, Real.cos_sub_nat_mul_pi, Real.cos_add_pi_div_two, mul_pow, neg_sq, ← pow_mul,
      mul_comm n 2, pow_mul, neg_one_sq, one_pow, one_mul, Real.sin_sq_add_cos_sq]
  have hA := n77_ag1_A_pos
  rw [abs_le]
  have hsq : (n77_ag1_br n) ^ 2 ≤ n77_ag1_A ^ 2 := by
    rw [n77_ag1_A_sq, n77_ag1_br]
    nlinarith [sq_nonneg (N44.n44_ap * y - N44.n44_am * x)]
  constructor <;> nlinarith [sq_nonneg (n77_ag1_br n + n77_ag1_A),
    sq_nonneg (n77_ag1_br n - n77_ag1_A)]

/-- `w(n + 4) ≤ w(n) + δ` for `n ≥ V/δ²`. -/
lemma n77_ag1_w_step {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : Vcl / δ ^ 2 ≤ n) :
    N44.n44_wn (n + 4) ≤ N44.n44_wn n + δ := by
  have hV := N71.n71_f_Vpos
  simp only [N44.n44_wn]
  have hs : Vcl / δ ≤ √(Vcl * n) := by
    rw [Real.le_sqrt (by positivity) (by positivity), div_pow]
    rw [div_le_iff₀ (by positivity)] at hn
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hs' : Vcl ≤ δ * √(Vcl * n) := by
    rw [div_le_iff₀ hδ] at hs; linarith
  have h0 : 0 ≤ √(Vcl * n) := Real.sqrt_nonneg _
  have : √(Vcl * ((n + 4 : ℕ) : ℝ)) ≤ √(Vcl * n) + 2 * δ := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [add_sq, Real.sq_sqrt (by positivity)]; push_cast; nlinarith
  linarith

lemma n77_ag1_w_large (a : ℝ) : ∃ m : ℕ, a ≤ N44.n44_wn (4 * m) := by
  have hV := N71.n71_f_Vpos
  refine ⟨⌈a ^ 2 / Vcl⌉₊, ?_⟩
  simp only [N44.n44_wn]
  have hc : a ^ 2 / Vcl ≤ (⌈a ^ 2 / Vcl⌉₊ : ℝ) := Nat.le_ceil _
  have : a ^ 2 ≤ Vcl * ((4 * ⌈a ^ 2 / Vcl⌉₊ : ℕ) : ℝ) / 4 := by
    rw [div_le_iff₀ hV] at hc; push_cast; nlinarith
  have h2 : |a| ≤ √(Vcl * ((4 * ⌈a ^ 2 / Vcl⌉₊ : ℕ) : ℝ)) / 2 := by
    rw [le_div_iff₀ (by norm_num), ← Real.sqrt_sq (by positivity : 0 ≤ |a| * 2)]
    exact Real.sqrt_le_sqrt (by rw [mul_pow, sq_abs]; nlinarith)
  exact (le_abs_self a).trans h2

lemma n77_ag1_w_mono {m m' : ℕ} (h : m ≤ m') : N44.n44_wn m ≤ N44.n44_wn m' := by
  have hV := N71.n71_f_Vpos
  simp only [N44.n44_wn]
  gcongr

/-- **Hitting**: `w(4m)` comes within `δ` of `x + 2πk` for some `k` and some `m ≥ M`. -/
lemma n77_ag1_hit (x : ℝ) {δ : ℝ} (hδ : 0 < δ) (M : ℕ) (hM : Vcl / δ ^ 2 ≤ 4 * M) :
    ∃ m : ℕ, M ≤ m ∧ ∃ k : ℕ, |N44.n44_wn (4 * m) - (x + k * (2 * π))| ≤ δ := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((N44.n44_wn (4 * M) - x) / (2 * π))
  have hπ := Real.pi_pos
  set a := x + k * (2 * π)
  have ha : N44.n44_wn (4 * M) < a := by
    rw [div_lt_iff₀ (by positivity)] at hk; simp only [a]; linarith
  have hex : ∃ m, a ≤ N44.n44_wn (4 * m) := n77_ag1_w_large a
  classical
  set m1 := Nat.find hex
  have hm1 : a ≤ N44.n44_wn (4 * m1) := Nat.find_spec hex
  have hgt : M < m1 := by
    by_contra hle
    push Not at hle
    have := n77_ag1_w_mono (Nat.mul_le_mul_left 4 hle)
    linarith
  obtain ⟨m0, hm0e⟩ : ∃ m0, m1 = m0 + 1 := ⟨m1 - 1, by omega⟩
  have hm0 : N44.n44_wn (4 * m0) < a := by
    have := Nat.find_min hex (show m0 < m1 by omega)
    push Not at this; exact this
  rw [hm0e] at hm1 hgt
  have hstep : N44.n44_wn (4 * m0 + 4) ≤ N44.n44_wn (4 * m0) + δ := by
    refine n77_ag1_w_step hδ ?_
    refine hM.trans ?_
    have : M ≤ m0 := by omega
    exact_mod_cast Nat.mul_le_mul_left 4 this
  refine ⟨m0 + 1, by omega, k, ?_⟩
  rw [show 4 * (m0 + 1) = 4 * m0 + 4 by ring] at hm1 ⊢
  rw [abs_le]; constructor <;> linarith

/-- The bracket along `n = 4m`: `br(4m) = a₋cos θ − a₊sin θ`, `θ = w + π/8`. -/
lemma n77_ag1_br_four (m : ℕ) : n77_ag1_br (4 * m) =
    N44.n44_am * Real.cos (N44.n44_wn (4 * m) + π / 8) -
      N44.n44_ap * Real.sin (N44.n44_wn (4 * m) + π / 8) := by
  rw [n77_ag1_br]
  have e1 : N44.n44_wn (4 * m) + 5 * π / 8 - π * ((4 * m : ℕ) : ℝ) / 2 =
      (N44.n44_wn (4 * m) + π / 8) + π / 2 - m * (2 * π) := by push_cast; ring
  have e2 : N44.n44_wn (4 * m) + π / 8 + π * ((4 * m : ℕ) : ℝ) / 2 =
      (N44.n44_wn (4 * m) + π / 8) + m * (2 * π) := by push_cast; ring
  rw [e1, e2, Real.cos_sub_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi_div_two]
  ring

/-- Near `θ* + 2πk` the bracket is near `A`. -/
lemma n77_ag1_br_near (m k : ℕ) :
    n77_ag1_A - (N44.n44_ap + N44.n44_am) * |N44.n44_wn (4 * m) + π / 8 -
      (-Real.arccos (N44.n44_am / n77_ag1_A) + k * (2 * π))| ≤ n77_ag1_br (4 * m) := by
  set θs := -Real.arccos (N44.n44_am / n77_ag1_A)
  set θ := N44.n44_wn (4 * m) + π / 8
  have hA := n77_ag1_A_pos
  have hap := n77_ag1_ap_pos
  have ham := n77_ag1_am_pos
  have hcs : Real.cos θs = N44.n44_am / n77_ag1_A := by
    simp only [θs]; rw [Real.cos_neg, Real.cos_arccos]
    · have : 0 ≤ N44.n44_am / n77_ag1_A := by positivity
      linarith
    · rw [div_le_one hA, n77_ag1_A, Real.le_sqrt ham.le (by positivity)]; nlinarith
  have hsn : Real.sin θs = -(N44.n44_ap / n77_ag1_A) := by
    simp only [θs]; rw [Real.sin_neg, Real.sin_arccos]
    congr 1
    rw [show 1 - (N44.n44_am / n77_ag1_A) ^ 2 = (N44.n44_ap / n77_ag1_A) ^ 2 by
      rw [div_pow, div_pow, eq_div_iff (by positivity), sub_mul, one_mul,
        div_mul_cancel₀ _ (by positivity), n77_ag1_A_sq]; ring]
    exact Real.sqrt_sq (by positivity)
  have hval : N44.n44_am * Real.cos θs - N44.n44_ap * Real.sin θs = n77_ag1_A := by
    rw [hcs, hsn]; field_simp; rw [n77_ag1_A_sq]; ring
  set e := θ - (θs + k * (2 * π))
  have hθ : θ = (θs + e) + k * (2 * π) := by simp only [e]; ring
  have hc : Real.cos θ = Real.cos (θs + e) := by rw [hθ, Real.cos_add_nat_mul_two_pi]
  have hs : Real.sin θ = Real.sin (θs + e) := by rw [hθ, Real.sin_add_nat_mul_two_pi]
  have h1 := Real.abs_cos_sub_cos_le (θs + e) θs
  have h2 := Real.abs_sin_sub_sin_le (θs + e) θs
  rw [show θs + e - θs = e by ring] at h1 h2
  rw [n77_ag1_br_four, ← hval]
  change _ - _ * |e| ≤ N44.n44_am * Real.cos θ - N44.n44_ap * Real.sin θ
  rw [hc, hs]
  have := abs_le.1 h1
  have := abs_le.1 h2
  nlinarith

lemma n77_ag1_scale {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (-(5 / 4 : ℝ)) * Real.exp (N44.n44_wn n) * ((n : ℝ) ^ (3 / 4 : ℝ) *
      Real.exp (-N44.n44_wn n)) = (√n)⁻¹ := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show (n : ℝ) ^ (-(5 / 4 : ℝ)) * Real.exp (N44.n44_wn n) * ((n : ℝ) ^ (3 / 4 : ℝ) *
      Real.exp (-N44.n44_wn n)) = ((n : ℝ) ^ (-(5 / 4 : ℝ)) * (n : ℝ) ^ (3 / 4 : ℝ)) *
      (Real.exp (N44.n44_wn n) * Real.exp (-N44.n44_wn n)) by ring, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, mul_one, ← Real.rpow_add h0, Real.sqrt_eq_rpow,
    ← Real.rpow_neg h0.le]
  norm_num

lemma n77_ag1_scale0 {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (-(3 / 4 : ℝ)) * Real.exp (N44.n44_wn n) * ((n : ℝ) ^ (3 / 4 : ℝ) *
      Real.exp (-N44.n44_wn n)) = 1 := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show (n : ℝ) ^ (-(3 / 4 : ℝ)) * Real.exp (N44.n44_wn n) * ((n : ℝ) ^ (3 / 4 : ℝ) *
      Real.exp (-N44.n44_wn n)) = ((n : ℝ) ^ (-(3 / 4 : ℝ)) * (n : ℝ) ^ (3 / 4 : ℝ)) *
      (Real.exp (N44.n44_wn n) * Real.exp (-N44.n44_wn n)) by ring, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, mul_one, ← Real.rpow_add h0]
  norm_num

/-- The scaled form: `|‖X(n)‖n^{3/4}e^{−w} − K₄|br(n)|| ≤ C/√n`. -/
lemma n77_ag1_X_scaled : ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    |(‖n77_ag1_X n‖ * ((n : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-N44.n44_wn n)) -
      n77_ag1_K4 * |n77_ag1_br n|)| ≤ C * (√n)⁻¹ := by
  obtain ⟨C, N, h⟩ := n77_ag1_X_lead
  refine ⟨C, max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have e := h n (le_of_max_le_left hn)
  have hs : 0 < (n : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-N44.n44_wn n) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn1
    positivity
  have := mul_le_mul_of_nonneg_right e hs.le
  rw [← abs_of_pos hs, ← abs_mul, abs_of_pos hs, sub_mul] at this
  rw [mul_assoc C, n77_ag1_scale hn1] at this
  rw [show n77_ag1_K4 * (n : ℝ) ^ (-(3 / 4 : ℝ)) * Real.exp (N44.n44_wn n) * |n77_ag1_br n| *
      ((n : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-N44.n44_wn n)) = n77_ag1_K4 * |n77_ag1_br n| *
      ((n : ℝ) ^ (-(3 / 4 : ℝ)) * Real.exp (N44.n44_wn n) * ((n : ℝ) ^ (3 / 4 : ℝ) *
        Real.exp (-N44.n44_wn n))) by ring, n77_ag1_scale0 hn1, mul_one] at this
  exact this

/-- `K₄·A = V^{1/4}/√(2π)`. -/
lemma n77_ag1_K4A : n77_ag1_K4 * n77_ag1_A = Vcl ^ (1 / 4 : ℝ) / √(2 * π) := by
  have hA : n77_ag1_A = (2 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [n77_ag1_A, N44.n44_ap, N44.n44_am, n77_ab2_amp, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hA, n77_ag1_K4, Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow 2]
  have h1 : (2 : ℝ) ^ (3 / 4 : ℝ) = (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  rw [h1]
  have : (0 : ℝ) < (2 : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  field_simp

/-- The limsup argument for any `Y` with `|Y(n)n^{3/4}e^{−w} − K₄|br(n)|| ≤ C/√n` eventually. -/
lemma n77_ag1_C97b_gen (Y : ℕ → ℝ) (hY : ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    |(Y n * ((n : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-N44.n44_wn n)) -
      n77_ag1_K4 * |n77_ag1_br n|)| ≤ C * (√n)⁻¹) :
    (∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Y n ≤ K * ((n : ℝ) ^ (-(3 / 4 : ℝ)) * Real.exp (N44.n44_wn n))) ∧
    (∀ ε > 0, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Y n * ((n : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-N44.n44_wn n)) ≤
        Vcl ^ (1 / 4 : ℝ) / √(2 * π) + ε) ∧
    (∀ ε > 0, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      Vcl ^ (1 / 4 : ℝ) / √(2 * π) - ε ≤
        Y n * ((n : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-N44.n44_wn n))) := by
  obtain ⟨C, N0, hC⟩ := hY
  have hK4 : 0 < n77_ag1_K4 := by
    have := N71.n71_f_Vpos; unfold n77_ag1_K4; positivity
  have hA := n77_ag1_A_pos
  rw [← n77_ag1_K4A]
  -- `C/√n ≤ ε` eventually
  have hsmall : ∀ ε > 0, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |C| * (√n)⁻¹ ≤ ε := by
    intro ε hε
    refine ⟨⌈(|C| / ε) ^ 2⌉₊ + 1, fun n hn ↦ ?_⟩
    have hn' : (|C| / ε) ^ 2 < n := by
      have := Nat.le_ceil ((|C| / ε) ^ 2)
      have : ((⌈(|C| / ε) ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      push_cast at this; linarith
    have h0 : (0 : ℝ) < n := lt_of_le_of_lt (sq_nonneg _) hn'
    have hs : |C| / ε ≤ √n := Real.le_sqrt_of_sq_le hn'.le
    have : 0 < √n := Real.sqrt_pos.2 h0
    rw [div_le_iff₀ hε] at hs
    rw [← div_eq_mul_inv, div_le_iff₀ this]; linarith
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨n77_ag1_K4 * n77_ag1_A + |C|, max N0 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_of_max_le_right hn
    have h0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have e := hC n (le_of_max_le_left hn)
    have hs : 0 < (n : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-N44.n44_wn n) := by positivity
    have hsq : (√n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
      rw [Real.one_le_sqrt]; exact_mod_cast hn1)
    have hb := n77_ag1_br_le n
    have hup : Y n * ((n : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-N44.n44_wn n)) ≤
        n77_ag1_K4 * n77_ag1_A + |C| := by
      have := (abs_le.1 e).2
      have : C * (√n)⁻¹ ≤ |C| := by
        calc C * (√n)⁻¹ ≤ |C| * (√n)⁻¹ :=
              mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
          _ ≤ |C| * 1 := by gcongr
          _ = |C| := mul_one _
      have : n77_ag1_K4 * |n77_ag1_br n| ≤ n77_ag1_K4 * n77_ag1_A := by gcongr
      linarith
    have h1 := n77_ag1_scale0 hn1
    calc Y n = Y n * ((n : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-N44.n44_wn n)) *
          ((n : ℝ) ^ (-(3 / 4 : ℝ)) * Real.exp (N44.n44_wn n)) := by
          rw [mul_assoc, mul_comm ((n : ℝ) ^ (3 / 4 : ℝ) * _), h1, mul_one]
      _ ≤ _ := by gcongr
  · intro ε hε
    obtain ⟨N1, hN1⟩ := hsmall ε hε
    refine ⟨max N0 N1, fun n hn ↦ ?_⟩
    have e := (abs_le.1 (hC n (le_of_max_le_left hn))).2
    have := hN1 n (le_of_max_le_right hn)
    have : C * (√n)⁻¹ ≤ |C| * (√n)⁻¹ :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    have : n77_ag1_K4 * |n77_ag1_br n| ≤ n77_ag1_K4 * n77_ag1_A := by
      gcongr; exact n77_ag1_br_le n
    linarith
  · intro ε hε N
    set S := N44.n44_ap + N44.n44_am
    have hS : 0 < S := add_pos n77_ag1_ap_pos n77_ag1_am_pos
    set δ := ε / (2 * (n77_ag1_K4 * S + 1))
    have hδ : 0 < δ := by positivity
    have hδS : n77_ag1_K4 * (S * δ) ≤ ε / 2 := by
      simp only [δ]
      rw [show n77_ag1_K4 * (S * (ε / (2 * (n77_ag1_K4 * S + 1)))) =
        ε / 2 * (n77_ag1_K4 * S / (n77_ag1_K4 * S + 1)) by field_simp]
      have : n77_ag1_K4 * S / (n77_ag1_K4 * S + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      nlinarith
    obtain ⟨N1, hN1⟩ := hsmall (ε / 2) (by positivity)
    set M := N + N0 + N1 + ⌈Vcl / δ ^ 2⌉₊
    have hM : Vcl / δ ^ 2 ≤ 4 * M := by
      have := Nat.le_ceil (Vcl / δ ^ 2)
      have : (⌈Vcl / δ ^ 2⌉₊ : ℝ) ≤ M := by
        have : ⌈Vcl / δ ^ 2⌉₊ ≤ M := by simp only [M]; omega
        exact_mod_cast this
      have : (0 : ℝ) ≤ M := by positivity
      push_cast; linarith
    obtain ⟨m, hm, k, hk⟩ := n77_ag1_hit (-Real.arccos (N44.n44_am / n77_ag1_A) - π / 8) hδ M hM
    have hle : M ≤ 4 * m := by omega
    refine ⟨4 * m, by simp only [M] at hle; omega, ?_⟩
    have hbr := n77_ag1_br_near m k
    rw [show N44.n44_wn (4 * m) + π / 8 - (-Real.arccos (N44.n44_am / n77_ag1_A) +
        k * (2 * π)) = N44.n44_wn (4 * m) - (-Real.arccos (N44.n44_am / n77_ag1_A) - π / 8 +
          k * (2 * π)) by ring] at hbr
    have hb2 : n77_ag1_A - S * δ ≤ |n77_ag1_br (4 * m)| :=
      le_trans (by nlinarith) (hbr.trans (le_abs_self _))
    have e := (abs_le.1 (hC (4 * m) (by simp only [M] at hle; omega))).1
    have := hN1 (4 * m) (by simp only [M] at hle; omega)
    have : C * (√((4 * m : ℕ) : ℝ))⁻¹ ≤ |C| * (√((4 * m : ℕ) : ℝ))⁻¹ :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    have h4 : n77_ag1_K4 * (n77_ag1_A - S * δ) ≤ n77_ag1_K4 * |n77_ag1_br (4 * m)| := by gcongr
    have h5 : n77_ag1_K4 * (n77_ag1_A - S * δ) = n77_ag1_K4 * n77_ag1_A - n77_ag1_K4 * (S * δ) :=
      by ring
    set Y := Y (4 * m) * (((4 * m : ℕ) : ℝ) ^ (3 / 4 : ℝ) *
      Real.exp (-N44.n44_wn (4 * m)))
    set x := C * (√((4 * m : ℕ) : ℝ))⁻¹
    set y := |C| * (√((4 * m : ℕ) : ℝ))⁻¹
    change n77_ag1_K4 * n77_ag1_A - ε ≤ Y
    linarith

/-- **v232 Corollary 97 (b)**: `OE(n) = M_J(n) + (−1)ⁿW_J(n) + O(n^{−3/4}e^{(√V/2)√n})`, and
`limsup |OE(n) − M_J(n) − (−1)ⁿW_J(n)|·n^{3/4}e^{−(√V/2)√n} = V^{1/4}/√(2π)`.

Scope: `J = n71_f_J n = ⌊√n/2⌋`; `M_J` is the complex `MJn` of Theorem 243, `W_J` is `WJ V190.bP`;
`e^{(√V/2)√n}` is written `exp (N44.n44_wn n)`, `n44_wn n = √(Vn)/2`; the limsup is stated
by its two defining properties: eventually `≤ L + ε`, and `≥ L − ε` for arbitrarily large `n`.
[formalises: v232 Corollary 97 (b)] -/
theorem n77_ag1_C97b :
    (∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ‖n77_ag1_X n‖ ≤ K * ((n : ℝ) ^ (-(3 / 4 : ℝ)) * Real.exp (N44.n44_wn n))) ∧
    (∀ ε > 0, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ‖n77_ag1_X n‖ * ((n : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-N44.n44_wn n)) ≤
        Vcl ^ (1 / 4 : ℝ) / √(2 * π) + ε) ∧
    (∀ ε > 0, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      Vcl ^ (1 / 4 : ℝ) / √(2 * π) - ε ≤
        ‖n77_ag1_X n‖ * ((n : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-N44.n44_wn n))) := by
  exact n77_ag1_C97b_gen (fun n ↦ ‖n77_ag1_X n‖) n77_ag1_X_scaled

end MockTheta.N77
