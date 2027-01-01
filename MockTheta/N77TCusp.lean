module

public import MockTheta.N77NThm19
public import MockTheta.N77GClasses
import Mathlib.Tactic

/-!
# The classes of the Lemma of v28 at the cusp `½`

`N77NThm19` defines the classes of the Lemma of v28 §1 as in the text (`n77_nn_Mixed`: weakly
holomorphic and mock modular forms of real weight for subgroups of finite index in `SL₂(ℤ)`,
partial and false theta functions, finite sums of products) and proves that they have modular
growth at the cusp `0`. Here the same is proved at the cusp `X = ½`, in the local variable `x`
with `X = (x + 1)/2`, so `e(X) = −e^{πix} = p` (`N74.n74_d_p`): the cusp `p = −1` of v115–v121.

* `n77_tt_half_hm`: for `Γ` of finite index the matrix `U = σTσ⁻¹ = (−1 1; −4 3)`
  (`σ = (1 0; 2 1)`, `σ∞ = ½`) has a power in `Γ`, so `|(F|ₖσ)(τ)|` is periodic, and the growth
  at the cusp `σ∞` gives `N67.n67_c_HMgrowth` for `x ↦ F((x + 1)/2)`;
* `n77_tt_theta_half`, `n77_tt_nonHol_half`: false theta functions and non-holomorphic parts are
  mapped to functions of the same kind by `X = (x + 1)/2`;
* `n77_tt_mixed_half`: every member of `n77_nn_Mixed` has modular growth at `X = ½`;
* `n77_tt_not_mixed`: a function of `p` without modular growth at `p = −1` (v121 §2) is, as a
  function of `X` (`p = e(X)`), not in `n77_nn_Mixed`;
* the corollaries 11–14 of v115–v121 with these classes (tagged).
-/

@[expose] public section

open Complex Filter Topology Set Matrix
open scoped Real MatrixGroups

noncomputable section

namespace MockTheta.N77

open MockTheta.N67 MockTheta.N74 MockTheta.V118C MockTheta.V189

/-! ### The cusp `½` -/

/-- `σ = (1 0; 2 1)`, `σ∞ = ½`. -/
def n77_tt_sig : SL(2, ℤ) := ⟨!![1, 0; 2, 1], by simp [Matrix.det_fin_two]⟩

/-- `U = σTσ⁻¹ = (−1 1; −4 3)`. -/
def n77_tt_U : SL(2, ℤ) := ⟨!![-1, 1; -4, 3], by simp [Matrix.det_fin_two]⟩

lemma n77_tt_U_pow (n : ℕ) :
    ((n77_tt_U ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1 - 2 * (n : ℤ), n; -4 * (n : ℤ), 2 * n + 1] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> rfl
  | succ n ih =>
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [n77_tt_U, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma n77_tt_two_ne {τ : ℂ} (hτ : 0 < τ.im) : 2 * τ + 1 ≠ 0 := fun h ↦ by
  have := congrArg Complex.im h; simp at this; linarith

lemma n77_tt_im_sig {τ : ℂ} (hτ : 0 < τ.im) : 0 < (τ / (2 * τ + 1)).im := by
  have h0 := n77_tt_two_ne hτ
  rw [div_im]
  have hn : 0 < Complex.normSq (2 * τ + 1) := Complex.normSq_pos.2 h0
  have : τ.im * (2 * τ + 1).re / Complex.normSq (2 * τ + 1) -
      τ.re * (2 * τ + 1).im / Complex.normSq (2 * τ + 1) =
      τ.im / Complex.normSq (2 * τ + 1) := by
    simp only [add_re, mul_re, add_im, mul_im]; norm_num; field_simp; ring
  rw [this]; exact div_pos hτ hn

/-- `|(F|ₖσ)(τ)| = |2τ + 1|^{−k}·|F(τ/(2τ + 1))|`. -/
lemma n77_tt_slash_sig (k : ℝ) (F : ℂ → ℂ) (τ : ℂ) :
    ‖n77_nn_slash k n77_tt_sig F τ‖ = ‖2 * τ + 1‖ ^ (-k) * ‖F (τ / (2 * τ + 1))‖ := by
  have h1 : n77_nn_j n77_tt_sig τ = 2 * τ + 1 := by simp [n77_nn_j, n77_tt_sig]
  have h2 : n77_nn_mob n77_tt_sig τ = τ / (2 * τ + 1) := by simp [n77_nn_mob, n77_tt_sig]
  rw [n77_nn_slash, h1, h2, norm_mul, show -(k : ℂ) = ((-k : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_cpow_real]

/-- The periodicity at the cusp `½`. -/
lemma n77_tt_period {Γ : Subgroup SL(2, ℤ)} {k : ℝ} {F : ℂ → ℂ} (hT : n77_nn_transf Γ k F)
    {n : ℕ} (hn : n77_tt_U ^ n ∈ Γ) {τ : ℂ} (hτ : 0 < τ.im) :
    ‖2 * (τ + n) + 1‖ ^ (-k) * ‖F ((τ + n) / (2 * (τ + n) + 1))‖ =
      ‖2 * τ + 1‖ ^ (-k) * ‖F (τ / (2 * τ + 1))‖ := by
  obtain ⟨ν, hν⟩ := hT
  obtain ⟨hν1, hlaw⟩ := hν _ hn
  have h0 := n77_tt_two_ne hτ
  have hτn : 0 < (τ + n).im := by simpa using hτ
  have h0n := n77_tt_two_ne hτn
  have hX := n77_tt_im_sig hτ
  have hden : -4 * (n : ℂ) * (τ / (2 * τ + 1)) + (2 * n + 1) =
      (2 * (τ + n) + 1) / (2 * τ + 1) := by
    rw [eq_div_iff h0, add_mul, mul_assoc, div_mul_cancel₀ _ h0]; ring
  have hmob : n77_nn_mob (n77_tt_U ^ n) (τ / (2 * τ + 1)) = (τ + n) / (2 * (τ + n) + 1) := by
    rw [n77_nn_mob, n77_tt_U_pow]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast
    rw [hden]
    field_simp; ring
  have hj : n77_nn_j (n77_tt_U ^ n) (τ / (2 * τ + 1)) = (2 * (τ + n) + 1) / (2 * τ + 1) := by
    rw [n77_nn_j, n77_tt_U_pow]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast
    exact hden
  have h := hlaw _ hX
  rw [hmob, hj] at h
  rw [h, norm_mul, norm_mul, hν1, one_mul, Complex.norm_cpow_real, norm_div,
    Real.div_rpow (norm_nonneg _) (norm_nonneg _), Real.rpow_neg (norm_nonneg _),
    Real.rpow_neg (norm_nonneg _)]
  have a1 : 0 < ‖2 * (τ + n) + 1‖ ^ k := Real.rpow_pos_of_pos (norm_pos_iff.2 h0n) _
  have a2 : 0 < ‖2 * τ + 1‖ ^ k := Real.rpow_pos_of_pos (norm_pos_iff.2 h0) _
  field_simp

lemma n77_tt_period_int {Γ : Subgroup SL(2, ℤ)} {k : ℝ} {F : ℂ → ℂ} (hT : n77_nn_transf Γ k F)
    {n : ℕ} (hn : n77_tt_U ^ n ∈ Γ) (m : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    ‖2 * (τ + m * n) + 1‖ ^ (-k) * ‖F ((τ + m * n) / (2 * (τ + m * n) + 1))‖ =
      ‖2 * τ + 1‖ ^ (-k) * ‖F (τ / (2 * τ + 1))‖ := by
  have hnat : ∀ (j : ℕ) (σ : ℂ), 0 < σ.im →
      ‖2 * (σ + j * n) + 1‖ ^ (-k) * ‖F ((σ + j * n) / (2 * (σ + j * n) + 1))‖ =
        ‖2 * σ + 1‖ ^ (-k) * ‖F (σ / (2 * σ + 1))‖ := by
    intro j
    induction j with
    | zero => intro σ _; simp
    | succ j ih =>
      intro σ hσ
      have hσ' : 0 < (σ + j * n).im := by simpa using hσ
      have e : σ + ((j + 1 : ℕ) : ℂ) * n = (σ + j * n) + n := by push_cast; ring
      rw [e, n77_tt_period hT hn hσ', ih σ hσ]
  rcases Int.eq_nat_or_neg m with ⟨j, rfl | rfl⟩
  · exact_mod_cast hnat j τ hτ
  · have hσ : 0 < (τ - j * n).im := by simpa using hτ
    have h := hnat j _ hσ
    rw [sub_add_cancel] at h
    have e : τ + ((-(j : ℤ) : ℤ) : ℂ) * n = τ - j * n := by push_cast; ring
    rw [e]; exact h.symm

/-- **The growth at the cusp `½`**: for `Γ` of finite index, a function continuous on the upper
half-plane with the transformation law and growth `|(F|ₖσ)(τ)| ≤ C·e^{c·Im τ}` for `Im τ ≥ y₀`
gives `N67.n67_c_HMgrowth` for `x ↦ F((x + 1)/2)`. -/
theorem n77_tt_half_hm {Γ : Subgroup SL(2, ℤ)} {k : ℝ} {F : ℂ → ℂ} (hΓ : Γ.FiniteIndex)
    (hcont : ContinuousOn F {τ | 0 < τ.im}) (hT : n77_nn_transf Γ k F)
    (hG : ∃ C c y₀ : ℝ, ∀ τ : ℂ, 0 < τ.im → y₀ ≤ τ.im →
      ‖n77_nn_slash k n77_tt_sig F τ‖ ≤ C * Real.exp (c * τ.im)) :
    n67_c_HMgrowth fun x ↦ F ((x + 1) / 2) := by
  obtain ⟨C, c, y₀, hC⟩ := hG
  obtain ⟨n, hn0, -, hn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hΓ.index_ne_zero n77_tt_U
  set g : ℂ → ℝ := fun τ ↦ ‖2 * τ + 1‖ ^ (-k) * ‖F (τ / (2 * τ + 1))‖
  refine ⟨k, max c 0 / 2, fun δ hδ ↦ ?_⟩
  set Y := max (δ / 2) y₀
  set K : Set (ℝ × ℝ) := Icc 0 (n : ℝ) ×ˢ Icc (δ / 2) Y
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  set e : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) + p.2 * I
  have hgc : ContinuousOn (fun p ↦ g (e p)) K := by
    have he : Continuous e := by fun_prop
    have him : ∀ p ∈ K, 0 < (e p).im := fun p hp ↦ by
      simp only [e, add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_zero, zero_add,
        mul_one]
      linarith [hp.2.1]
    have hne : ∀ p ∈ K, 2 * e p + 1 ≠ 0 := fun p hp ↦ n77_tt_two_ne (him p hp)
    have hl : Continuous fun p ↦ 2 * e p + 1 := by fun_prop
    refine ContinuousOn.mul ?_ ?_
    · exact (hl.norm.continuousOn).rpow_const fun p hp ↦ Or.inl (norm_ne_zero_iff.2 (hne p hp))
    · refine (hcont.comp (ContinuousOn.div he.continuousOn hl.continuousOn hne) ?_).norm
      intro p hp; exact n77_tt_im_sig (him p hp)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hgc
  refine ⟨max M |C|, fun x hx hδx ↦ ?_⟩
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  set τ := (-1 / x - 1) / 2
  have hτim : τ.im = (-1 / x).im / 2 := by simp [τ]
  have hτ : 0 < τ.im := by rw [hτim]; linarith
  have h2τ : 2 * τ + 1 = -1 / x := by simp only [τ]; ring
  have hsig : τ / (2 * τ + 1) = (x + 1) / 2 := by
    rw [h2τ]; simp only [τ]; field_simp; ring
  have hnorm : ‖F ((x + 1) / 2)‖ = ‖x‖ ^ (-k) * g τ := by
    simp only [g]
    rw [hsig, h2τ, norm_div, norm_neg, norm_one, Real.div_rpow zero_le_one (norm_nonneg _),
      Real.one_rpow]
    have : 0 < ‖x‖ ^ k := Real.rpow_pos_of_pos (norm_pos_iff.2 hx0) _
    simp only [Real.rpow_neg (norm_nonneg x)]
    field_simp
  have hgτ : g τ ≤ max M |C| * Real.exp (max c 0 * τ.im) := by
    have hE : 1 ≤ Real.exp (max c 0 * τ.im) :=
      Real.one_le_exp (mul_nonneg (le_max_right _ _) hτ.le)
    rcases le_or_gt y₀ τ.im with hy | hy
    · have h1 := hC τ hτ hy
      rw [n77_tt_slash_sig] at h1
      refine h1.trans ?_
      have : Real.exp (c * τ.im) ≤ Real.exp (max c 0 * τ.im) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hτ.le)
      calc C * Real.exp (c * τ.im) ≤ |C| * Real.exp (c * τ.im) := by
            gcongr; exact le_abs_self C
        _ ≤ |C| * Real.exp (max c 0 * τ.im) := by gcongr
        _ ≤ max M |C| * Real.exp (max c 0 * τ.im) := by gcongr; exact le_max_right _ _
    · have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
      set m : ℤ := ⌊τ.re / n⌋
      set τ' := τ + (-m : ℤ) * (n : ℂ)
      have hτ'i : τ'.im = τ.im := by simp [τ']
      have hτ'r : τ'.re = τ.re - m * n := by simp [τ']; ring
      have hp : (τ'.re, τ'.im) ∈ K := by
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · rw [hτ'r]
          have := Int.floor_le (τ.re / n)
          rw [le_div_iff₀ hnpos] at this; simp only [m]; linarith
        · rw [hτ'r]
          have := Int.lt_floor_add_one (τ.re / n)
          rw [div_lt_iff₀ hnpos] at this; simp only [m]; nlinarith
        · rw [hτ'i, hτim]; linarith
        · rw [hτ'i]; exact hy.le.trans (le_max_right _ _)
      have h1 := hM _ hp
      have hep : e (τ'.re, τ'.im) = τ' := by simp [e, Complex.re_add_im]
      rw [hep, Real.norm_eq_abs] at h1
      have hgg : g τ' = g τ := n77_tt_period_int hT hn (-m) hτ
      rw [hgg] at h1
      calc g τ ≤ M := (le_abs_self _).trans h1
        _ ≤ max M |C| := le_max_left _ _
        _ ≤ max M |C| * Real.exp (max c 0 * τ.im) := le_mul_of_one_le_right
            ((le_max_right _ _).trans' (abs_nonneg C)) hE
  rw [hnorm]
  have hxk : 0 ≤ ‖x‖ ^ (-k) := Real.rpow_nonneg (norm_nonneg _) _
  have hex : Real.exp (max c 0 * τ.im) = Real.exp (max c 0 / 2 * (-1 / x).im) := by
    rw [hτim]; ring_nf
  calc ‖x‖ ^ (-k) * g τ ≤ ‖x‖ ^ (-k) * (max M |C| * Real.exp (max c 0 * τ.im)) := by gcongr
    _ = max M |C| * ‖x‖ ^ (-k) * Real.exp (max c 0 / 2 * (-1 / x).im) := by rw [hex]; ring

/-! ### False theta functions and non-holomorphic parts at the cusp `½` -/

lemma n77_tt_im_half {x : ℂ} (hx : 0 < x.im) : 0 < ((x + 1) / 2).im := by
  simp; linarith

lemma n77_tt_norm_cexp_real (r : ℝ) : ‖cexp ((r : ℂ) * I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I r

/-- A false theta function of `X` is one of `x`, `X = (x + 1)/2`. -/
theorem n77_tt_theta_half {f : ℂ → ℂ} (hf : n67_c_falseTheta f) :
    n67_c_falseTheta fun x ↦ f ((x + 1) / 2) := by
  obtain ⟨χ, X, ν, α, m, hm, hχ, hfx⟩ := hf
  refine ⟨fun n ↦ χ n * cexp (((2 * π * ((n : ℝ) + α) ^ 2 / (2 * m) : ℝ) : ℂ) * I), X, ν, α,
    2 * m, by positivity, fun n ↦ ?_, fun x hx ↦ ?_⟩
  · rw [norm_mul, n77_tt_norm_cexp_real, mul_one]; exact hχ n
  · beta_reduce
    rw [hfx _ (n77_tt_im_half hx)]
    refine tsum_congr fun n ↦ ?_
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have e : 2 * π * I * ((x + 1) / 2) * ((n : ℂ) + α) ^ 2 / m =
        ((2 * π * ((n : ℝ) + α) ^ 2 / (2 * m) : ℝ) : ℂ) * I +
          2 * π * I * x * ((n : ℂ) + α) ^ 2 / ((2 * m : ℝ) : ℂ) := by
      push_cast; field_simp; ring
    rw [e, Complex.exp_add]; ring

/-- A non-holomorphic part `f⁻` in `X` is one in `x`, `X = (x + 1)/2` (width `2h`). -/
theorem n77_tt_nonHol_half {fm : ℂ → ℂ} (hfm : n67_c_nonHol fm) :
    n67_c_nonHol fun x ↦ fm ((x + 1) / 2) := by
  obtain ⟨k, h, A, K, c, hh, hc, hfx⟩ := hfm
  refine ⟨k, 2 * h, A, K, fun n ↦ c n * cexp (((-(2 * π * ((n : ℝ) + 1) / (2 * h))) : ℝ) * I),
    by positivity, fun n ↦ ?_, fun x hx ↦ ?_⟩
  · rw [norm_mul, n77_tt_norm_cexp_real, mul_one]; exact hc n
  · beta_reduce
    rw [hfx _ (n77_tt_im_half hx)]
    refine tsum_congr fun n ↦ ?_
    have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    have him : ((x + 1) / 2).im = x.im / 2 := by simp
    have hg : 4 * π * ((n : ℝ) + 1) * ((x + 1) / 2).im / h =
        4 * π * ((n : ℝ) + 1) * x.im / (2 * h) := by rw [him]; field_simp
    have e : -(2 * π * I * ((n : ℂ) + 1) * ((x + 1) / 2) / h) =
        ((-(2 * π * ((n : ℝ) + 1) / (2 * h)) : ℝ) : ℂ) * I +
          -(2 * π * I * ((n : ℂ) + 1) * x / ((2 * h : ℝ) : ℂ)) := by
      push_cast; field_simp; ring
    rw [hg, e, Complex.exp_add]; ring

/-! ### The Lemma at the cusp `½` -/

theorem n77_tt_whf_half {f : ℂ → ℂ} (hf : n77_nn_WHF f) :
    n67_c_modGrowth fun x ↦ f ((x + 1) / 2) := by
  obtain ⟨Γ, k, hΓ, hd, hT, hm⟩ := hf
  exact n67_c_hm_mg (n77_tt_half_hm hΓ hd.continuousOn hT (n77_nn_mer_growth hm _))

theorem n77_tt_hmf_half {F : ℂ → ℂ} (hF : n77_nn_HMF F) :
    n67_c_modGrowth fun x ↦ F ((x + 1) / 2) := by
  obtain ⟨Γ, k, hΓ, hd, -, hT, hg⟩ := hF
  exact n67_c_hm_mg (n77_tt_half_hm hΓ hd.continuousOn hT (hg _))

theorem n77_tt_mock_half {f : ℂ → ℂ} (hf : n77_nn_mock f) :
    n67_c_modGrowth fun x ↦ f ((x + 1) / 2) := by
  obtain ⟨F, fm, hF, hfm, hfx⟩ := hf
  refine n67_c_mg_congr (n67_c_mg_add (n77_tt_hmf_half hF)
    (n67_c_mg_neg (n67_c_nonHol_mg (n77_tt_nonHol_half hfm)))) fun x hx ↦ ?_
  rw [hfx _ (n77_tt_im_half hx), sub_eq_add_neg]

/-- **The Lemma of v28 §1 at the cusp `½`**: every weakly holomorphic modular form and mock
modular form of real weight for a subgroup of finite index in `SL₂(ℤ)`, every partial or false
theta function, and every finite sum of products of these, as a function of `X`, has modular
growth at `X = ½` (in the variable `x`, `X = (x + 1)/2`). -/
theorem n77_tt_mixed_half {f : ℂ → ℂ} (hf : n77_nn_Mixed f) :
    n67_c_modGrowth fun x ↦ f ((x + 1) / 2) := by
  induction hf with
  | wh h => exact n77_tt_whf_half h
  | mock h => exact n77_tt_mock_half h
  | theta h => exact n67_c_theta_mg (n77_tt_theta_half h)
  | add _ _ h1 h2 => exact n67_c_mg_add h1 h2
  | mul _ _ h1 h2 => exact n67_c_mg_mul h1 h2
  | congr _ hfg h => exact n67_c_mg_congr h fun x hx ↦ hfg _ (n77_tt_im_half hx)

lemma n77_tt_e_half (x : ℂ) : cexp (2 * π * I * ((x + 1) / 2)) = n74_d_p x := by
  rw [n74_d_p, show 2 * π * I * ((x + 1) / 2) = π * I * x + π * I by ring, Complex.exp_add,
    Complex.exp_pi_mul_I]; ring

/-- A function `G` of `p` without modular growth at `p = −1` (v121 §2, in `x`, `p = −e^{πix}`)
is, as a function of `X` with `p = e(X)`, not in the classes of the Lemma of v28. -/
theorem n77_tt_not_mixed {G : ℂ → ℂ} (h : ¬ n74_d_modGrowth fun x ↦ G (n74_d_p x)) :
    ¬ n77_nn_Mixed fun X ↦ G (cexp (2 * π * I * X)) := fun hm ↦ by
  have := n77_gg_mg_of_n67 (n77_tt_mixed_half hm)
  simp only [n77_tt_e_half] at this
  exact h this

/-! ### Corollaries 11–14 -/

/-- **v121 Corollary 14.** The functions `S₊ = G(1)`, `S₋ = −G(−1)`, `G′(1)`, `G′(−1)` of `p` on
the unit disc do not have modular growth at the cusp `p = −1`; so none of them is a weakly
holomorphic modular form, a mock modular form, a false or partial theta function, or a finite sum
of products of these, of any weight and level.

Scope: the growth statement as `N74.n74_n_cor14` (the variable `x`, `p = −e^{πix}`, modular growth
`n74_d_modGrowth`); the classes are those of the Lemma of v28 as in the text (`n77_nn_Mixed`:
real weight, subgroups of finite index in `SL₂(ℤ)`, multipliers of modulus `1`), for the functions
of `X` with `p = e(X)`.
[formalises: v121 Corollary 14] -/
theorem n77_tt_cor14 :
    (¬ n74_d_modGrowth (fun x ↦ n74_d_G 1 (n74_d_p x)) ∧
      ¬ n77_nn_Mixed (fun X ↦ n74_d_G 1 (cexp (2 * π * I * X)))) ∧
    (¬ n74_d_modGrowth (fun x ↦ -n74_d_G (-1) (n74_d_p x)) ∧
      ¬ n77_nn_Mixed (fun X ↦ -n74_d_G (-1) (cexp (2 * π * I * X)))) ∧
    (¬ n74_d_modGrowth (fun x ↦ n74_d_Gp 1 (n74_d_p x)) ∧
      ¬ n77_nn_Mixed (fun X ↦ n74_d_Gp 1 (cexp (2 * π * I * X)))) ∧
    (¬ n74_d_modGrowth (fun x ↦ n74_d_Gp (-1) (n74_d_p x)) ∧
      ¬ n77_nn_Mixed (fun X ↦ n74_d_Gp (-1) (cexp (2 * π * I * X)))) := by
  obtain ⟨h1, h2, h3, h4⟩ := n74_n_cor14
  exact ⟨⟨h1, n77_tt_not_mixed (G := fun p ↦ n74_d_G 1 p) h1⟩,
    ⟨h2, n77_tt_not_mixed (G := fun p ↦ -n74_d_G (-1) p) h2⟩,
    ⟨h3, n77_tt_not_mixed (G := fun p ↦ n74_d_Gp 1 p) h3⟩,
    ⟨h4, n77_tt_not_mixed (G := fun p ↦ n74_d_Gp (-1) p) h4⟩⟩

/-- **v115 Corollary 11.** None of `G′(1)`, `G′(−1)`, `G(1)`, `G(−1)` (as functions of `x`,
`p = −e^{πix}`) has modular growth at the cusp `p = −1`; so none of them, as a function of `X`
with `p = e(X)`, is a weakly holomorphic modular form, a mock modular form, a false or partial
theta function, or a finite sum of products of these, for any weight, level and multiplier.

Scope: the text derives this from the law of Observation M22 (iv), (v) (its hypothesis); here the
conclusion is proved without it (`n77_tt_cor14`), so the implication holds a fortiori. The classes
are those of the Lemma of v28 as in the text (`n77_nn_Mixed`). Not formalised: the clause
"in particular" (Hecke-type double sums over cones with rational data and Appell–Lerch sums,
divided by modular forms, lie in the classes; a theorem of the literature).
[formalises: v115 Corollary 11 (without the clause in particular)] -/
theorem n77_tt_cor11 :
    (¬ n74_d_modGrowth (fun x ↦ n74_d_G 1 (n74_d_p x)) ∧
      ¬ n77_nn_Mixed (fun X ↦ n74_d_G 1 (cexp (2 * π * I * X)))) ∧
    (¬ n74_d_modGrowth (fun x ↦ n74_d_G (-1) (n74_d_p x)) ∧
      ¬ n77_nn_Mixed (fun X ↦ n74_d_G (-1) (cexp (2 * π * I * X)))) ∧
    (¬ n74_d_modGrowth (fun x ↦ n74_d_Gp 1 (n74_d_p x)) ∧
      ¬ n77_nn_Mixed (fun X ↦ n74_d_Gp 1 (cexp (2 * π * I * X)))) ∧
    (¬ n74_d_modGrowth (fun x ↦ n74_d_Gp (-1) (n74_d_p x)) ∧
      ¬ n77_nn_Mixed (fun X ↦ n74_d_Gp (-1) (cexp (2 * π * I * X)))) := by
  obtain ⟨⟨h1, -⟩, ⟨h2, -⟩, ⟨h3, -⟩, ⟨h4, -⟩⟩ := n77_gg_cor11
  exact ⟨⟨h1, n77_tt_not_mixed (G := fun p ↦ n74_d_G 1 p) h1⟩,
    ⟨h2, n77_tt_not_mixed (G := fun p ↦ n74_d_G (-1) p) h2⟩,
    ⟨h3, n77_tt_not_mixed (G := fun p ↦ n74_d_Gp 1 p) h3⟩,
    ⟨h4, n77_tt_not_mixed (G := fun p ↦ n74_d_Gp (-1) p) h4⟩⟩

/-- **v118 Corollary 12.** Let `n` be an integer. (i) On every sector `ε₁ ≤ arg x ≤ arctan ½`:
`max(|B_n|, |B_{n+1}|) ≥ κ⁻¹·exp(Cl₂·cos ε/|t|)·(1 + O(|t|))`, and the sum of the moduli of
`ω₀(±p^{n+1})`, `ω₀(±p^{n+2})` is at least `(2√2/κ)·exp(Cl₂·cos ε/|t|)·(1 + O(|t|))`. (ii) At
`p = −p₀`: `|B_n| ≤ (|ω₀(p^{n+1})| + |ω₀(−p^{n+1})|)/√2`. (iii) The four functions
`ω₀(±p^{n+1})`, `ω₀(±p^{n+2})` do not all have modular growth at the cusp `p = −1`, so they are
not all in the classes of the Lemma of v28 (finite sums of products included).

Scope: (i), (ii) and the growth statement of (iii) are `N74.n74_f_cor12`; the classes are those of
the Lemma of v28 as in the text (`n77_nn_Mixed`), for the functions of `X` with `p = e(X)`.
[formalises: v118 Corollary 12] -/
theorem n77_tt_cor12 (n : ℤ) :
    (∀ ε₁ : ℝ, 0 < ε₁ → ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₁ ≤ arg x →
      arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ r₀ →
      n74_d_κ⁻¹ * Real.exp (Cl2 (π / 3) * Real.cos (arg x) / ‖n74_d_t x‖) *
          (1 - C * ‖n74_d_t x‖) ≤
        max ‖cB x (((n : ℝ) + 1) / 2)‖ ‖cB x (((n : ℝ) + 2) / 2)‖ ∧
      2 * √2 * n74_d_κ⁻¹ * Real.exp (Cl2 (π / 3) * Real.cos (arg x) / ‖n74_d_t x‖) *
          (1 - C * ‖n74_d_t x‖) ≤
        ‖cω (n74_d_p x) (n74_d_p x ^ (n + 1))‖ + ‖cω (n74_d_p x) (-(n74_d_p x ^ (n + 1)))‖ +
          ‖cω (n74_d_p x) (n74_d_p x ^ (n + 2))‖ + ‖cω (n74_d_p x) (-(n74_d_p x ^ (n + 2)))‖) ∧
    (∀ x : ℂ, 0 < x.im → ‖cB x (((n : ℝ) + 1) / 2)‖ ≤
      (‖cω (n74_d_p x) (n74_d_p x ^ (n + 1))‖ +
        ‖cω (n74_d_p x) (-(n74_d_p x ^ (n + 1)))‖) / √2) ∧
    ¬ (n74_d_modGrowth (fun x ↦ cω (n74_d_p x) (n74_d_p x ^ (n + 1))) ∧
      n74_d_modGrowth (fun x ↦ cω (n74_d_p x) (-(n74_d_p x ^ (n + 1)))) ∧
      n74_d_modGrowth (fun x ↦ cω (n74_d_p x) (n74_d_p x ^ (n + 2))) ∧
      n74_d_modGrowth (fun x ↦ cω (n74_d_p x) (-(n74_d_p x ^ (n + 2))))) ∧
    ¬ (n77_nn_Mixed (fun X ↦ cω (cexp (2 * π * I * X)) (cexp (2 * π * I * X) ^ (n + 1))) ∧
      n77_nn_Mixed (fun X ↦ cω (cexp (2 * π * I * X)) (-(cexp (2 * π * I * X) ^ (n + 1)))) ∧
      n77_nn_Mixed (fun X ↦ cω (cexp (2 * π * I * X)) (cexp (2 * π * I * X) ^ (n + 2))) ∧
      n77_nn_Mixed (fun X ↦ cω (cexp (2 * π * I * X)) (-(cexp (2 * π * I * X) ^ (n + 2))))) := by
  obtain ⟨h1, h2, h3⟩ := n74_f_cor12 n
  refine ⟨h1, h2, h3, fun ⟨a, b, c, d⟩ ↦ h3 ⟨?_, ?_, ?_, ?_⟩⟩
  · have := n77_gg_mg_of_n67 (n77_tt_mixed_half a)
    simpa only [n77_tt_e_half] using this
  · have := n77_gg_mg_of_n67 (n77_tt_mixed_half b)
    simpa only [n77_tt_e_half] using this
  · have := n77_gg_mg_of_n67 (n77_tt_mixed_half c)
    simpa only [n77_tt_e_half] using this
  · have := n77_gg_mg_of_n67 (n77_tt_mixed_half d)
    simpa only [n77_tt_e_half] using this

/-- **v120 Corollary 13.** Let `0 < ε₁ ≤ arg x ≤ arctan ½`, `x → 0`, `c` real and `n` an
integer. Then (i) `W(−i·Q^c) = κ·e^{iπc/3}·exp(−i·Cl₂/t)·(1 + O(|t|))`; (ii) `W(i·Q^c) =
κ·e^{−iπc/3}·exp(i·Cl₂/t)·(1 + O(|t|)) + i·κ·e^{7πic/3}·Q̃^{1/2}·exp(−i·Cl₂/t)·(1 + O(|t|))`;
(iii) `ω₀(±p^{n+1}) = ½(1 ∓ si)·κ·e^{iπ(n+1)/6}·exp(−i·Cl₂/t)·(1 + O(|t|))`, `s = (−1)^{n+1}`,
so each of `ω₀(p^{n+1})`, `ω₀(−p^{n+1})` lacks modular growth at `p = −1` and is not a modular
form, a mock modular form, a false theta function or a finite sum of products of such.

Scope: (i), (ii) and the growth statement of (iii) are `N74.n74_f_cor13` (errors uniform on
`ε₁ ≤ arg x ≤ arctan ½`); the classes are those of the Lemma of v28 as in the text
(`n77_nn_Mixed`), for the functions of `X` with `p = e(X)`.
[formalises: v120 Corollary 13] -/
theorem n77_tt_cor13 :
    (∀ (c : ℝ) {ε₁ : ℝ}, 0 < ε₁ → ∃ C r₀ : ℝ, 0 ≤ C ∧ 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₁ ≤ arg x →
      arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ r₀ →
      ‖cB x c - n74_d_κ * cexp (π * I * c / 3) * n74_d_fC x‖ ≤
        C * ‖n74_d_t x‖ * ‖n74_d_fC x‖ ∧
      ‖cA x c - n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x -
          I * n74_d_κ * cexp (7 * π * I * c / 3) * (crt x ^ 2 * n74_d_fC x)‖ ≤
        C * ‖n74_d_t x‖ * (‖n74_d_eC x‖ + ‖crt x ^ 2 * n74_d_fC x‖)) ∧
    (∀ (n : ℤ) {ε₁ : ℝ}, 0 < ε₁ → ∃ C r₀ : ℝ, 0 ≤ C ∧ 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₁ ≤ arg x →
      arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ r₀ →
      ‖cω (n74_d_p x) (n74_d_p x ^ (n + 1)) - (1 - (-1) ^ (n + 1) * I) / 2 * n74_d_κ *
          cexp (π * I * ((n : ℂ) + 1) / 6) * n74_d_fC x‖ ≤ C * ‖n74_d_t x‖ * ‖n74_d_fC x‖ ∧
      ‖cω (n74_d_p x) (-(n74_d_p x ^ (n + 1))) - (1 + (-1) ^ (n + 1) * I) / 2 * n74_d_κ *
          cexp (π * I * ((n : ℂ) + 1) / 6) * n74_d_fC x‖ ≤ C * ‖n74_d_t x‖ * ‖n74_d_fC x‖) ∧
    (∀ n : ℤ, (¬ n74_d_modGrowth (fun x ↦ cω (n74_d_p x) (n74_d_p x ^ (n + 1))) ∧
        ¬ n77_nn_Mixed (fun X ↦ cω (cexp (2 * π * I * X)) (cexp (2 * π * I * X) ^ (n + 1)))) ∧
      (¬ n74_d_modGrowth (fun x ↦ cω (n74_d_p x) (-(n74_d_p x ^ (n + 1)))) ∧
        ¬ n77_nn_Mixed
          (fun X ↦ cω (cexp (2 * π * I * X)) (-(cexp (2 * π * I * X) ^ (n + 1)))))) := by
  obtain ⟨h1, h2, h3⟩ := n77_gg_cor13
  exact ⟨h1, h2, fun n ↦
    ⟨⟨(h3 n).1.1, n77_tt_not_mixed (G := fun p ↦ cω p (p ^ (n + 1))) (h3 n).1.1⟩,
    ⟨(h3 n).2.1, n77_tt_not_mixed (G := fun p ↦ cω p (-(p ^ (n + 1)))) (h3 n).2.1⟩⟩⟩

end MockTheta.N77
