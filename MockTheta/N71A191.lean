module

public import MockTheta.LemmaP191
public import MockTheta.N71A185
import Mathlib.Tactic

/-!
# v217 Lemma P267 (a) for Lemma P191 of v190: `(z; Q)_∞` to every order in the sector `𝒮_Λ`

The proof of `MockTheta/LemmaP191.lean` with `𝒮_Λ = n71_Sec Λ` in the place of `𝒮 = 𝒮_{√15}`.
With `M = (1 + Λ²)^{1/2}` (`n71_a_M`, `= 4` at `Λ = √15`): the poles `a = ±iπ(n + 1)/τ` satisfy
`|a| ≤ M|Im a|`, hence `|x − a| ≥ (x + |a|)/(3M)` (in the place of `/12`), and
`|f(x)| ≤ (M/6)|τ|(2|τ|x)^{2K−2}` (in the place of `2/3`). The constant `C_K` of the lemma becomes
`n71_a_CP191 Λ K` (`= CP191 K` at `Λ = √15`). The definitions and the sector-free lemmas are
those of v190.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory
open scoped fwdDiff

noncomputable section

namespace MockTheta.N71

open MockTheta.V190

variable {Λ : ℝ}

lemma n71_a_Sec_ne {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) : τ ≠ 0 := fun h ↦ by
  have := hτ.1; simp [h] at this

lemma n71_a_Sec_mul_real {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) {x : ℝ} (hx : 0 < x) :
    2 * τ * (x : ℂ) ∈ n71_Sec Λ := by
  have := n71_a_Sec_smul hτ (c := 2 * x) (by positivity)
  convert this using 1; push_cast; ring

lemma n71_a_sq_add_cn_ne {y : ℂ} (hy : y ∈ n71_Sec Λ) (n : ℕ) :
    y ^ 2 + (V189.cn n : ℂ) ≠ 0 :=
  n71_a_sq_add_ne hy n

lemma n71_a_Un_eq {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    Un τ n x = 4 * τ / ((2 * τ * x) ^ 2 + (V189.cn n : ℂ)) := by
  have hτ0 := n71_a_Sec_ne hτ
  have hc := n71_a_sq_add_cn_ne (n71_a_Sec_mul_real hτ hx) n
  have hn : (n : ℂ) + 1 ≠ 0 := V210.succ_ne n
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hprod : ((x : ℂ) - aN τ n) * ((x : ℂ) + aN τ n) =
      ((2 * τ * x) ^ 2 + (V189.cn n : ℂ)) / (4 * τ ^ 2) := by
    rw [← V189.cn_cast]; simp only [aN]; field_simp; ring_nf; rw [Complex.I_sq]; ring
  have hne : ((x : ℂ) - aN τ n) * ((x : ℂ) + aN τ n) ≠ 0 := by
    rw [hprod]; exact div_ne_zero hc (by simp [hτ0])
  have h1 : (x : ℂ) - aN τ n ≠ 0 := left_ne_zero_of_mul hne
  have h2 : (x : ℂ) + aN τ n ≠ 0 := right_ne_zero_of_mul hne
  have e : 1 / ((x : ℂ) - aN τ n) - 1 / ((x : ℂ) + aN τ n) =
      2 * aN τ n / (((x : ℂ) - aN τ n) * ((x : ℂ) + aN τ n)) := by
    field_simp; ring
  rw [Un, e, hprod]
  simp only [aN]
  field_simp

lemma n71_a_hasSum_Un {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n ↦ Un τ n x) (V189.rr (2 * τ * x) / x) := by
  have h := (V189.hasSum_rr (n71_a_Sec_mul_real hτ hx).1).div_const (x : ℂ)
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
  convert h using 1
  funext n
  rw [n71_a_Un_eq hτ n hx]
  field_simp
  ring

lemma n71_a_hasSum_wK {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) (K : ℕ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n ↦ wK K τ n x) (fK K τ x) := by
  set Y := (2 * τ * (x : ℂ)) ^ 2
  have hB : ∀ j ∈ Finset.range (K - 1), HasSum
      (fun n : ℕ ↦ 4 * τ * (-1) ^ j * Y ^ j / (V189.cn n : ℂ) ^ (j + 1))
      (bc (j + 1) * (2 * τ) ^ (2 * j + 1) * (x : ℂ) ^ (2 * j)) := fun j _ ↦ by
    have h := (hasSum_inv_cn_pow (k := j + 1) (by omega)).mul_left (4 * τ * (-1) ^ j * Y ^ j)
    have hs : (-1 : ℂ) ^ j * (-1) ^ (j + 1 + 1) = 1 := by
      rw [← pow_add]; exact Even.neg_one_pow ⟨j + 1, by ring⟩
    convert h using 1
    · funext n; ring
    · simp only [Y, ← pow_mul]
      linear_combination (-(2 * τ * (2 * τ * (x : ℂ)) ^ (2 * j) * bc (j + 1))) * hs
  have hS := hasSum_sum hB
  have hU := n71_a_hasSum_Un hτ hx
  convert hU.sub hS using 1
  · funext n
    rw [n71_a_Un_eq hτ n hx, geom_tail τ Y (V189.cn n : ℂ)
      (Complex.ofReal_ne_zero.2 (V189.cn_pos n).ne')
      (n71_a_sq_add_cn_ne (n71_a_Sec_mul_real hτ hx) n) (K - 1)]
    simp only [wK, Y, ← pow_mul]
    ring
  · rfl

lemma n71_a_norm_wK_le {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) (K : ℕ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖wK K τ n x‖ ≤ 4 * n71_a_M Λ * ‖τ‖ * (2 * ‖τ‖ * x) ^ (2 * (K - 1)) * (1 / V189.cn n) := by
  have hy := n71_a_Sec_mul_real hτ hx
  have hc := V189.cn_pos n
  have hc1 := cn_ge_one n
  have h1 := n71_a_norm_sq_add_ge hy hc.le
  have hM : 0 < n71_a_M Λ := n71_a_M_pos
  have h2 : V189.cn n / n71_a_M Λ ≤ ‖(2 * τ * (x : ℂ)) ^ 2 + (V189.cn n : ℂ)‖ :=
    le_trans (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ‖2 * τ * (x : ℂ)‖]) hM.le) h1
  have hn : ‖2 * τ * (x : ℂ)‖ = 2 * ‖τ‖ * x := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le, Complex.norm_two]
  rw [wK, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_neg,
    norm_one, one_pow, mul_one, Complex.norm_real, Real.norm_of_nonneg hc.le, hn,
    show ‖(4 : ℂ)‖ = 4 by norm_num]
  have hcK : V189.cn n ^ (K - 1) * (V189.cn n / n71_a_M Λ) ≤
      V189.cn n ^ (K - 1) * ‖(2 * τ * (x : ℂ)) ^ 2 + (V189.cn n : ℂ)‖ := by gcongr
  have hpos : 0 < V189.cn n ^ (K - 1) * (V189.cn n / n71_a_M Λ) := by positivity
  rw [div_le_iff₀ (lt_of_lt_of_le hpos hcK)]
  have hK1 : 1 ≤ V189.cn n ^ (K - 1) := one_le_pow₀ hc1
  calc 4 * ‖τ‖ * (2 * ‖τ‖ * x) ^ (2 * (K - 1))
      = 4 * n71_a_M Λ * ‖τ‖ * (2 * ‖τ‖ * x) ^ (2 * (K - 1)) * (1 / V189.cn n) *
          (V189.cn n ^ 0 * (V189.cn n / n71_a_M Λ)) := by field_simp
    _ ≤ 4 * n71_a_M Λ * ‖τ‖ * (2 * ‖τ‖ * x) ^ (2 * (K - 1)) * (1 / V189.cn n) *
          (V189.cn n ^ (K - 1) * (V189.cn n / n71_a_M Λ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hc1 (Nat.zero_le _)) (by positivity)) (by positivity)
    _ ≤ _ := by gcongr

lemma n71_a_norm_fK_le {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) (K : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖fK K τ x‖ ≤ n71_a_M Λ / 6 * ‖τ‖ * (2 * ‖τ‖ * x) ^ (2 * (K - 1)) := by
  have h := (n71_a_hasSum_wK hτ K hx).norm_le_of_bounded
    (V189.hasSum_inv_cn.mul_left (4 * n71_a_M Λ * ‖τ‖ * (2 * ‖τ‖ * x) ^ (2 * (K - 1))))
    (fun n ↦ n71_a_norm_wK_le hτ K n hx)
  linarith

/-- For real `X ≥ 0` and `‖a‖ ≤ M|Im a|`: `|X − a| ≥ (X + |a|)/(3M)`. -/
lemma n71_a_norm_sub_ge {X : ℝ} (hX : 0 ≤ X) {a : ℂ} (ha : ‖a‖ ≤ n71_a_M Λ * |a.im|) :
    (X + ‖a‖) / (3 * n71_a_M Λ) ≤ ‖(X : ℂ) - a‖ := by
  have h1 : |a.im| ≤ ‖(X : ℂ) - a‖ := by
    have := Complex.abs_im_le_norm ((X : ℂ) - a)
    simpa using this
  have h2 : X - ‖a‖ ≤ ‖(X : ℂ) - a‖ := by
    have := norm_sub_norm_le (X : ℂ) a
    rwa [Complex.norm_real, Real.norm_of_nonneg hX] at this
  have hM := n71_a_one_le_M (Λ := Λ)
  rw [div_le_iff₀ (by linarith)]
  rcases le_or_gt X (2 * ‖a‖) with h | h
  · nlinarith [abs_nonneg a.im]
  · nlinarith [norm_nonneg a]

lemma n71_a_aN_im {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) (n : ℕ) : ‖aN τ n‖ ≤ n71_a_M Λ * |(aN τ n).im| := by
  have hτ0 := n71_a_Sec_ne hτ
  have ht : 0 < ‖τ‖ := norm_pos_iff.2 hτ0
  have him : (aN τ n).im = π * ((n : ℝ) + 1) * τ.re / ‖τ‖ ^ 2 := by
    rw [aN, Complex.div_im]
    have : (I * (π : ℂ) * ((n : ℂ) + 1)).re = 0 := by simp
    have h2 : (I * (π : ℂ) * ((n : ℂ) + 1)).im = π * ((n : ℝ) + 1) := by simp
    rw [this, h2, Complex.normSq_eq_norm_sq]; ring
  have h4 := n71_a_norm_le_M_re hτ
  rw [aN_norm, him, abs_of_nonneg (by have := hτ.1; positivity)]
  rw [div_le_iff₀ ht]
  have hp : 0 < π * ((n : ℝ) + 1) := by positivity
  calc π * ((n : ℝ) + 1) = π * ((n : ℝ) + 1) * ‖τ‖ ^ 2 / ‖τ‖ ^ 2 := by field_simp
    _ ≤ π * ((n : ℝ) + 1) * (‖τ‖ * (n71_a_M Λ * τ.re)) / ‖τ‖ ^ 2 := by gcongr; nlinarith
    _ = _ := by ring

lemma n71_a_natCast_add_ne {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) (n : ℕ) (s : ℂ) (m : ℕ) (i : ℕ)
    (hs : s = 1 ∨ s = -1) :
    ((m : ℂ) + 1) + i - s * aN τ n ≠ 0 := by
  have ha : ‖s * aN τ n‖ ≤ n71_a_M Λ * |(s * aN τ n).im| := by
    rcases hs with rfl | rfl <;> simpa using n71_a_aN_im hτ n
  have h := n71_a_norm_sub_ge (X := (m : ℝ) + 1 + i) (by positivity) ha
  intro h0
  have e : (((m : ℝ) + 1 + i : ℝ) : ℂ) - s * aN τ n = ((m : ℂ) + 1) + i - s * aN τ n := by
    push_cast; ring
  rw [e, h0, norm_zero] at h
  have : 0 < ((m : ℝ) + 1 + i + ‖s * aN τ n‖) / (3 * n71_a_M Λ) := by positivity
  linarith

/-- `|Δ^N[1/(x − sa)](m + 1)| ≤ N!·(3M)^{N+1}/(m + 1 + |a|)^{N+1}`, `s = ±1`. -/
lemma n71_a_norm_DN_inv_le {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) (n N m : ℕ) (s : ℂ) (hs : s = 1 ∨ s = -1) :
    ‖DN N (fun x ↦ 1 / (x - s * aN τ n)) ((m : ℂ) + 1)‖ ≤
      N.factorial * (3 * n71_a_M Λ) ^ (N + 1) /
        ((m : ℝ) + 1 + π * ((n : ℝ) + 1) / ‖τ‖) ^ (N + 1) := by
  have hs1 : ‖s‖ = 1 := by rcases hs with rfl | rfl <;> simp
  have ha : ‖s * aN τ n‖ ≤ n71_a_M Λ * |(s * aN τ n).im| := by
    rcases hs with rfl | rfl <;> simpa using n71_a_aN_im hτ n
  have hna : ‖s * aN τ n‖ = π * ((n : ℝ) + 1) / ‖τ‖ := by rw [norm_mul, hs1, one_mul, aN_norm]
  rw [DN_inv N _ _ fun i _ ↦ n71_a_natCast_add_ne hτ n s m i hs]
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast,
    norm_prod]
  set A := π * ((n : ℝ) + 1) / ‖τ‖
  have hA : 0 ≤ A := by positivity
  have hlow : ∀ i ∈ Finset.range (N + 1), ((m : ℝ) + 1 + A) / (3 * n71_a_M Λ) ≤
      ‖((m : ℂ) + 1) + (i : ℂ) - s * aN τ n‖ := fun i _ ↦ by
    have h := n71_a_norm_sub_ge (X := (m : ℝ) + 1 + i) (by positivity) ha
    have e : (((m : ℝ) + 1 + i : ℝ) : ℂ) - s * aN τ n = ((m : ℂ) + 1) + i - s * aN τ n := by
      push_cast; ring
    rw [e, hna] at h
    refine le_trans ?_ h
    have : (0 : ℝ) ≤ i := i.cast_nonneg
    exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
  have hprod : (((m : ℝ) + 1 + A) / (3 * n71_a_M Λ)) ^ (N + 1) ≤
      ∏ i ∈ Finset.range (N + 1), ‖((m : ℂ) + 1) + (i : ℂ) - s * aN τ n‖ := by
    calc (((m : ℝ) + 1 + A) / (3 * n71_a_M Λ)) ^ (N + 1) =
          ∏ _i ∈ Finset.range (N + 1), ((m : ℝ) + 1 + A) / (3 * n71_a_M Λ) := by simp [div_pow]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hlow
  have hpos : 0 < (((m : ℝ) + 1 + A) / (3 * n71_a_M Λ)) ^ (N + 1) := by positivity
  rw [div_le_div_iff₀ (lt_of_lt_of_le hpos hprod) (by positivity)]
  calc (N.factorial : ℝ) * ((m : ℝ) + 1 + A) ^ (N + 1)
      = N.factorial * (3 * n71_a_M Λ) ^ (N + 1) *
          (((m : ℝ) + 1 + A) / (3 * n71_a_M Λ)) ^ (N + 1) := by
        rw [div_pow]; field_simp
    _ ≤ _ := by gcongr

lemma n71_a_norm_DN_Un_le {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) (n N m : ℕ) :
    ‖DN N (Un τ n) ((m : ℂ) + 1)‖ ≤ N.factorial * (3 * n71_a_M Λ) ^ (N + 1) / π / ((n : ℝ) + 1) /
      ((m : ℝ) + 1 + π * ((n : ℝ) + 1) / ‖τ‖) ^ (N + 1) := by
  rw [DN_Un, norm_mul]
  have h1 := n71_a_norm_DN_inv_le hτ n N m 1 (Or.inl rfl)
  have h2 := n71_a_norm_DN_inv_le hτ n N m (-1) (Or.inr rfl)
  have hn : ‖1 / (2 * (π : ℂ) * I * ((n : ℂ) + 1))‖ = 1 / (2 * π * ((n : ℝ) + 1)) := by
    rw [norm_div, norm_one, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_two,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    push_cast; ring
  rw [hn]
  calc 1 / (2 * π * ((n : ℝ) + 1)) * ‖DN N (fun x ↦ 1 / (x - 1 * aN τ n)) ((m : ℂ) + 1) -
        DN N (fun x ↦ 1 / (x - (-1) * aN τ n)) ((m : ℂ) + 1)‖
      ≤ 1 / (2 * π * ((n : ℝ) + 1)) * (2 * (N.factorial * (3 * n71_a_M Λ) ^ (N + 1) /
          ((m : ℝ) + 1 + π * ((n : ℝ) + 1) / ‖τ‖) ^ (N + 1))) := by
        gcongr
        refine (norm_sub_le _ _).trans ?_
        linarith
    _ = _ := by field_simp

lemma n71_a_hasSum_RK {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) (K : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m : ℕ ↦ z ^ (m + 1) * fK K τ ((m : ℂ) + 1)) (RK K z τ) := by
  have h1 := n71_a_hasSum_Rrem hτ hz
  have h2 := hasSum_sum fun j (_ : j ∈ Finset.range (K - 1)) ↦
    (hasSum_Lneg hz (2 * j)).mul_left (bc (j + 1) * (2 * τ) ^ (2 * j + 1))
  convert h1.sub h2 using 1
  · funext m
    simp only [fK, V189.aR, V189.ym, mul_sub, Finset.mul_sum]
    rw [show 2 * τ * ((m : ℂ) + 1) = 2 * ((m : ℂ) + 1) * τ by ring]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · rfl

lemma n71_a_hasSum_DN_fK {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) (K N : ℕ) (hN : 2 * K ≤ N + 1) (m : ℕ) :
    HasSum (fun n ↦ DN N (Un τ n) ((m : ℂ) + 1)) (DN N (fK K τ) ((m : ℂ) + 1)) := by
  set x : ℂ := (m : ℂ) + 1
  have e : DN N (fK K τ) x = DN N (fun x ↦ V189.rr (2 * τ * x) / x) x -
      DN N (fun x ↦ ∑ j ∈ Finset.range (K - 1),
        bc (j + 1) * (2 * τ) ^ (2 * j + 1) * x ^ (2 * j)) x := DN_sub N _ _ x
  have hP : DN N (fun x ↦ ∑ j ∈ Finset.range (K - 1),
      bc (j + 1) * (2 * τ) ^ (2 * j + 1) * x ^ (2 * j)) x = 0 := by
    rw [DN_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [DN_smul, DN_pow_eq_zero (by have := Finset.mem_range.1 hj; omega), mul_zero]
  rw [e, hP, sub_zero]
  have hk : ∀ k ∈ Finset.range (N + 1), HasSum
      (fun n ↦ ((-1 : ℂ) ^ (N - k) * N.choose k) * Un τ n (x + k))
      (((-1 : ℂ) ^ (N - k) * N.choose k) * (V189.rr (2 * τ * (x + k)) / (x + k))) := by
    intro k _
    have hpos : (0 : ℝ) < (m : ℝ) + 1 + k := by positivity
    have h := (n71_a_hasSum_Un hτ hpos).mul_left ((-1 : ℂ) ^ (N - k) * N.choose k)
    have ec : (((m : ℝ) + 1 + k : ℝ) : ℂ) = x + k := by simp only [x]; push_cast; ring
    rw [ec] at h
    exact h
  convert hasSum_sum hk using 1
  · funext n
    simp only [DN]
  · rfl

/-- Partial sums of the double series in `n`, `m`. -/
def n71_a_bnm (Λ : ℝ) (τ : ℂ) (N n m : ℕ) : ℝ :=
  N.factorial * (3 * n71_a_M Λ) ^ (N + 1) / π / ((n : ℝ) + 1) /
    ((m : ℝ) + 1 + π * ((n : ℝ) + 1) / ‖τ‖) ^ (N + 1)

lemma n71_a_bnm_nonneg (τ : ℂ) (N n m : ℕ) : 0 ≤ n71_a_bnm Λ τ N n m := by
  unfold n71_a_bnm; positivity

lemma n71_a_bnm_le_sum {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) {N : ℕ} (hN : 1 ≤ N) (n M : ℕ) :
    ∑ m ∈ Finset.range M, n71_a_bnm Λ τ N n m ≤
      N.factorial * (3 * n71_a_M Λ) ^ (N + 1) / π ^ (N + 1) * ‖τ‖ ^ N *
        (4 * π ^ 2 * (1 / V189.cn n)) := by
  have ht : 0 < ‖τ‖ := norm_pos_iff.2 (n71_a_Sec_ne hτ)
  set A := π * ((n : ℝ) + 1) / ‖τ‖
  have hA : 0 < A := by positivity
  have h := sum_inv_pow_le hA hN M
  have e : ∑ m ∈ Finset.range M, n71_a_bnm Λ τ N n m =
      N.factorial * (3 * n71_a_M Λ) ^ (N + 1) / π / ((n : ℝ) + 1) *
      ∑ m ∈ Finset.range M, 1 / ((m : ℝ) + 1 + A) ^ (N + 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by simp only [n71_a_bnm, A]; ring
  rw [e, ← inv_succ_sq]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
  calc N.factorial * (3 * n71_a_M Λ) ^ (N + 1) / π / ((n : ℝ) + 1) *
        ∑ m ∈ Finset.range M, 1 / ((m : ℝ) + 1 + A) ^ (N + 1)
      ≤ N.factorial * (3 * n71_a_M Λ) ^ (N + 1) / π / ((n : ℝ) + 1) * (1 / A ^ N) := by gcongr
    _ = N.factorial * (3 * n71_a_M Λ) ^ (N + 1) / π ^ (N + 1) * ‖τ‖ ^ N *
          (1 / ((n : ℝ) + 1) ^ (N + 1)) := by
        simp only [A]; rw [div_pow, mul_pow π]; field_simp; ring
    _ ≤ _ := by
        gcongr
        omega

lemma n71_a_summable_bnm {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    Summable fun n ↦ n71_a_bnm Λ τ N n m := by
  refine Summable.of_nonneg_of_le (fun n ↦ n71_a_bnm_nonneg τ N n m) (fun n ↦ ?_)
    ((V189.hasSum_inv_cn.summable.mul_left (4 * π ^ 2)).mul_left
      (N.factorial * (3 * n71_a_M Λ) ^ (N + 1) / π ^ (N + 1) * ‖τ‖ ^ N))
  have := n71_a_bnm_le_sum hτ hN n (m + 1)
  rw [Finset.sum_range_succ] at this
  have h0 : 0 ≤ ∑ i ∈ Finset.range m, n71_a_bnm Λ τ N n i :=
    Finset.sum_nonneg fun i _ ↦ n71_a_bnm_nonneg τ N n i
  linarith

/-- `E_N = N!·(3M)^{N+1}·4π²/(24π^{N+1})`. -/
def n71_a_EN (Λ : ℝ) (N : ℕ) : ℝ :=
  N.factorial * (3 * n71_a_M Λ) ^ (N + 1) / π ^ (N + 1) * (4 * π ^ 2 / 24)

lemma n71_a_norm_tail_le {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) (K N : ℕ) (hN : 2 * K ≤ N + 1) (hN1 : 1 ≤ N)
    {z : ℂ} (hz : ‖z‖ < 1) :
    ‖∑' m : ℕ, z ^ (m + 1) * DN N (fK K τ) ((m : ℂ) + 1)‖ ≤ n71_a_EN Λ N * ‖τ‖ ^ N := by
  have hF : PB fun m : ℕ ↦ fK K τ ((m : ℂ) + 1) := by
    refine ⟨n71_a_M Λ / 6 * ‖τ‖ * (2 * ‖τ‖) ^ (2 * (K - 1)), 2 * (K - 1), fun m ↦ ?_⟩
    have h := n71_a_norm_fK_le hτ K (x := (m : ℝ) + 1) (by positivity)
    push_cast at h
    refine h.trans_eq ?_
    rw [mul_pow]; ring
  have hG : PB fun m : ℕ ↦ DN N (fK K τ) ((m : ℂ) + 1) := by
    have := hF.iter N
    convert this using 1
    funext m
    rw [fwdDiff_iter_nat]
  refine (norm_tsum_le_tsum_norm (hG.summable_norm hz)).trans ?_
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ norm_nonneg _) fun M ↦ ?_
  have hGm : ∀ m : ℕ, ‖DN N (fK K τ) ((m : ℂ) + 1)‖ ≤ ∑' n, n71_a_bnm Λ τ N n m := fun m ↦
    (n71_a_hasSum_DN_fK hτ K N hN m).norm_le_of_bounded (n71_a_summable_bnm hτ hN1 m).hasSum
      fun n ↦ n71_a_norm_DN_Un_le hτ n N m
  have hswap : ∑ m ∈ Finset.range M, ∑' n, n71_a_bnm Λ τ N n m =
      ∑' n, ∑ m ∈ Finset.range M, n71_a_bnm Λ τ N n m :=
    (hasSum_sum fun m _ ↦ (n71_a_summable_bnm hτ hN1 m).hasSum).tsum_eq.symm
  have hsum2 : Summable fun n ↦ ∑ m ∈ Finset.range M, n71_a_bnm Λ τ N n m :=
    summable_sum fun m _ ↦ n71_a_summable_bnm hτ hN1 m
  calc ∑ m ∈ Finset.range M, ‖z ^ (m + 1) * DN N (fK K τ) ((m : ℂ) + 1)‖
      ≤ ∑ m ∈ Finset.range M, ∑' n, n71_a_bnm Λ τ N n m := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [norm_mul, norm_pow]
        calc ‖z‖ ^ (m + 1) * ‖DN N (fK K τ) ((m : ℂ) + 1)‖
            ≤ 1 * ‖DN N (fK K τ) ((m : ℂ) + 1)‖ := by
              gcongr; exact pow_le_one₀ (norm_nonneg _) hz.le
          _ ≤ _ := by rw [one_mul]; exact hGm m
    _ = ∑' n, ∑ m ∈ Finset.range M, n71_a_bnm Λ τ N n m := hswap
    _ ≤ ∑' n, N.factorial * (3 * n71_a_M Λ) ^ (N + 1) / π ^ (N + 1) * ‖τ‖ ^ N *
          (4 * π ^ 2 * (1 / V189.cn n)) :=
        hsum2.tsum_le_tsum (fun n ↦ n71_a_bnm_le_sum hτ hN1 n M)
          ((V189.hasSum_inv_cn.summable.mul_left (4 * π ^ 2)).mul_left _)
    _ = n71_a_EN Λ N * ‖τ‖ ^ N := by
        rw [tsum_mul_left, tsum_mul_left, V189.hasSum_inv_cn.tsum_eq, n71_a_EN]; ring

/-- The constant of Lemma P191 in `𝒮_Λ`: `N·2^{N−1}·(M/6)(2N)^{2K−2} + E_N`, `N = 2K − 1`. -/
def n71_a_CP191 (Λ : ℝ) (K : ℕ) : ℝ :=
  (2 * K - 1 : ℕ) * 2 ^ (2 * K - 1 - 1) * (n71_a_M Λ / 6 * (2 * (2 * K - 1 : ℕ)) ^ (2 * (K - 1))) +
    n71_a_EN Λ (2 * K - 1)

lemma n71_a_norm_RK_lt {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) {K : ℕ} (hK : 1 ≤ K) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖RK K z τ‖ ≤ n71_a_CP191 Λ K * ‖τ‖ ^ (2 * K - 1) / ‖1 - z‖ ^ (2 * K - 1) := by
  set N := 2 * K - 1 with hNdef
  have hN : 2 * K ≤ N + 1 := by omega
  have hN1 : 1 ≤ N := by omega
  set t := ‖τ‖
  have ht : 0 < t := norm_pos_iff.2 (n71_a_Sec_ne hτ)
  have hz1 : (1 : ℂ) - z ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [← h, norm_one] at hz; exact lt_irrefl _ hz
  set d := ‖1 - z‖
  have hd : 0 < d := norm_pos_iff.2 hz1
  have hd2 : d ≤ 2 := by
    calc d ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  set ζ := z / (1 - z)
  have hζ : ‖ζ‖ ≤ 1 / d := by
    simp only [ζ, norm_div]; exact div_le_div_of_nonneg_right hz.le hd.le
  have hF : PB fun m : ℕ ↦ fK K τ ((m : ℂ) + 1) := by
    refine ⟨n71_a_M Λ / 6 * t * (2 * t) ^ (2 * (K - 1)), 2 * (K - 1), fun m ↦ ?_⟩
    have h := n71_a_norm_fK_le hτ K (x := (m : ℝ) + 1) (by positivity)
    push_cast at h
    refine h.trans_eq ?_
    rw [mul_pow]; ring
  have hR := (n71_a_hasSum_RK hτ K hz).tsum_eq
  rw [← hR, sbp_iter hF hz N]
  simp only [fwdDiff_iter_nat]
  set B := n71_a_M Λ / 6 * (2 * (N : ℝ)) ^ (2 * (K - 1)) * t ^ N
  have hB : ∀ i < N, ‖DN i (fK K τ) ((0 : ℕ) + 1 : ℂ)‖ ≤ 2 ^ i * B := fun i hi ↦ by
    refine norm_DN_le i _ _ fun k hk ↦ ?_
    have hpos : (0 : ℝ) < 1 + k := by positivity
    have h := n71_a_norm_fK_le hτ K (x := 1 + k) hpos
    have ec : (((1 + k : ℝ)) : ℂ) = ((0 : ℕ) : ℂ) + 1 + k := by push_cast; ring
    rw [ec] at h
    refine h.trans ?_
    have hk1 : (1 : ℝ) + k ≤ N := by
      have : (k : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : k + 1 ≤ N)
      linarith
    calc n71_a_M Λ / 6 * t * (2 * t * (1 + k)) ^ (2 * (K - 1))
        ≤ n71_a_M Λ / 6 * t * (2 * t * N) ^ (2 * (K - 1)) := by gcongr
      _ = B := by
        simp only [B]
        rw [show N = 2 * (K - 1) + 1 by omega, pow_succ, mul_pow]; ring
  have hB0 : 0 ≤ B := by positivity
  have hT := n71_a_norm_tail_le hτ K N hN hN1 hz
  have hpow : ∀ i < N, ‖ζ‖ ^ (i + 1) ≤ 2 ^ (N - (i + 1)) / d ^ N := fun i hi ↦ by
    calc ‖ζ‖ ^ (i + 1) ≤ (1 / d) ^ (i + 1) := by gcongr
      _ = d ^ (N - (i + 1)) / d ^ N := by
          rw [show d ^ N = d ^ (N - (i + 1)) * d ^ (i + 1) by rw [← pow_add]; congr 1; omega]
          rw [div_pow, one_pow]
          field_simp
      _ ≤ 2 ^ (N - (i + 1)) / d ^ N := by gcongr
  have hsum : ‖∑ i ∈ Finset.range N, ζ ^ (i + 1) * DN i (fK K τ) ((0 : ℕ) + 1 : ℂ)‖ ≤
      N * 2 ^ (N - 1) * B / d ^ N := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i ∈ Finset.range N, ‖ζ ^ (i + 1) * DN i (fK K τ) ((0 : ℕ) + 1 : ℂ)‖ ≤
        2 ^ (N - 1) * B / d ^ N := fun i hi ↦ by
      have hi' := Finset.mem_range.1 hi
      rw [norm_mul, norm_pow]
      calc ‖ζ‖ ^ (i + 1) * ‖DN i (fK K τ) ((0 : ℕ) + 1 : ℂ)‖
          ≤ 2 ^ (N - (i + 1)) / d ^ N * (2 ^ i * B) := by
            gcongr
            · exact hpow i hi'
            · exact hB i hi'
        _ = 2 ^ (N - (i + 1) + i) * B / d ^ N := by rw [pow_add]; ring
        _ = 2 ^ (N - 1) * B / d ^ N := by congr 3; omega
    refine (Finset.sum_le_sum this).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have htail : ‖ζ ^ N * ∑' m : ℕ, z ^ (m + 1) * DN N (fK K τ) ((m : ℂ) + 1)‖ ≤
      n71_a_EN Λ N * t ^ N / d ^ N := by
    rw [norm_mul, norm_pow]
    calc ‖ζ‖ ^ N * ‖∑' m : ℕ, z ^ (m + 1) * DN N (fK K τ) ((m : ℂ) + 1)‖
        ≤ (1 / d) ^ N * (n71_a_EN Λ N * t ^ N) := by gcongr
      _ = _ := by rw [div_pow, one_pow]; ring
  refine (norm_add_le _ _).trans ((add_le_add hsum htail).trans_eq ?_)
  simp only [n71_a_CP191, B, ← hNdef]
  ring

lemma n71_a_continuousWithinAt_RK {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) (K : ℕ) {z₀ : ℂ}
    (h₀ : z₀ ∈ V189.Dp) :
    ContinuousWithinAt (fun z ↦ RK K z τ) V189.Dp z₀ := by
  have h1 := n71_a_continuousWithinAt_Rrem hτ h₀
  have h2a : ContinuousAt (fun z ↦ ∑ j ∈ Finset.range (K - 1),
      bc (j + 1) * (2 * τ) ^ (2 * j + 1) * Lneg (2 * j) z) z₀ :=
    tendsto_finsetSum _ fun j _ ↦
      (continuousAt_const.mul (continuousAt_Lneg (2 * j) h₀.2) :
        ContinuousAt (fun z ↦ bc (j + 1) * (2 * τ) ^ (2 * j + 1) * Lneg (2 * j) z) z₀)
  have h2 := h2a.continuousWithinAt (s := V189.Dp)
  exact h1.sub h2

lemma n71_a_norm_RK_le {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) {K : ℕ} (hK : 1 ≤ K) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hz1 : z ≠ 1) :
    ‖RK K z τ‖ ≤ n71_a_CP191 Λ K * ‖τ‖ ^ (2 * K - 1) / ‖1 - z‖ ^ (2 * K - 1) := by
  set p : ℝ → ℂ := fun s ↦ (s : ℂ) * z
  have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), ‖p s‖ < 1 ∧ p s ∈ V189.Dp := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
    have h1 : ‖p s‖ < 1 := by
      simp only [p, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
      calc s * ‖z‖ ≤ s * 1 := mul_le_mul_of_nonneg_left hz hs.1.le
        _ < 1 := by linarith [hs.2]
    exact ⟨h1, h1.le, fun h ↦ by rw [h, norm_one] at h1; exact lt_irrefl _ h1⟩
  have hpc : Continuous p := by fun_prop
  have hp : Tendsto p (𝓝[<] (1 : ℝ)) (𝓝[V189.Dp] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun s hs ↦ hs.2⟩
    have h := hpc.tendsto 1
    simp only [p, Complex.ofReal_one, one_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hR := (n71_a_continuousWithinAt_RK hτ K ⟨hz, hz1⟩).tendsto.comp hp
  have hz1' : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz1)
  have hb : ContinuousAt
      (fun w : ℂ ↦ n71_a_CP191 Λ K * ‖τ‖ ^ (2 * K - 1) / ‖1 - w‖ ^ (2 * K - 1)) z := by
    have : ‖1 - z‖ ^ (2 * K - 1) ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hz1')
    fun_prop (disch := exact this)
  have hB := hb.tendsto.comp (hp.mono_right nhdsWithin_le_nhds)
  exact le_of_tendsto_of_tendsto (hR.norm) hB
    (hev.mono fun s hs ↦ n71_a_norm_RK_lt hτ hK hs.1)

/-- **Lemma P191** of v190 in the sector `𝒮_Λ` (Lemma P267 (a) of v217, second half).

Scope: `τ ∈ 𝒮_Λ = n71_Sec Λ` for any real `Λ`, `Q = e^{−2τ}`, `K ≥ 1`; `R_K` (`RK`), `Li_{−n}`
(`Lneg`), `B_{2k}/(2k)!` (`bc`) as in `V190.lemmaP191`, with the same four statements. The constant
`C_K = n71_a_CP191 Λ K` depends on `K` and `Λ` (it is `CP191 K` at `Λ = √15`).
[formalises: v217 Lemma P267 (a, for Lemma P191)] -/
theorem n71_a_P191 {K : ℕ} (hK : 1 ≤ K) {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) :
    (∀ z : ℂ, ‖z‖ < 1 → V210.logPoch z τ = V210.Li2 z / (2 * τ) - Complex.log (1 - z) / 2 +
      ∑ j ∈ Finset.range (K - 1), bc (j + 1) * (2 * τ) ^ (2 * j + 1) * Lneg (2 * j) z +
      RK K z τ) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 → HasProd (fun k : ℕ ↦ 1 - z * cexp (-2 * τ) ^ k)
      (cexp (-(V210.Li2 z / (2 * τ) - Complex.log (1 - z) / 2 +
        ∑ j ∈ Finset.range (K - 1), bc (j + 1) * (2 * τ) ^ (2 * j + 1) * Lneg (2 * j) z +
        RK K z τ)))) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 →
      ‖RK K z τ‖ ≤ n71_a_CP191 Λ K * ‖τ‖ ^ (2 * K - 1) / ‖1 - z‖ ^ (2 * K - 1)) ∧
    (∀ δ₀ : ℝ, 0 < δ₀ → ∀ z : ℂ, ‖z‖ ≤ 1 → δ₀ ≤ ‖1 - z‖ →
      ‖RK K z τ‖ ≤ n71_a_CP191 Λ K * ‖τ‖ ^ (2 * K - 1) / δ₀ ^ (2 * K - 1)) := by
  have hsplit : ∀ z : ℂ, V189.Rrem z τ =
      ∑ j ∈ Finset.range (K - 1), bc (j + 1) * (2 * τ) ^ (2 * j + 1) * Lneg (2 * j) z +
        RK K z τ := fun z ↦ by simp only [RK]; ring
  refine ⟨fun z hz ↦ ?_, fun z hz hz1 ↦ ?_, fun z hz hz1 ↦ n71_a_norm_RK_le hτ hK hz hz1,
    fun δ₀ hδ z hz hδz ↦ ?_⟩
  · rw [n71_a_logPoch_formula hτ hz, hsplit]; ring
  · have h := n71_a_hasProd_Gp hτ hz hz1
    rw [V189.Gp, hsplit] at h
    convert h using 2; ring
  · have hz1 : z ≠ 1 := fun h ↦ by
      rw [h, sub_self, norm_zero] at hδz; linarith
    refine (n71_a_norm_RK_le hτ hK hz hz1).trans ?_
    have hC : 0 ≤ n71_a_CP191 Λ K := by
      have := n71_a_M_pos (Λ := Λ); unfold n71_a_CP191 n71_a_EN; positivity
    gcongr

end MockTheta.N71
