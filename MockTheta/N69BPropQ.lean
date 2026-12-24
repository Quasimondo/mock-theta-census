module

public import MockTheta.N58QShift
public import MockTheta.N21Z
import Mathlib.Tactic

/-!
# v30 Proposition Q: the lower half-plane `|q| > 1`

Part (i) is `MockTheta.N58.n58_propQ_i`. Here:

* (ii) `n69_b_I_inv`: `I(u; x) = I(u; 1/x)` on the cut plane (`I = n33_FI`, the state integral
  continued by Proposition E); `n69_b_I_lower`: hence, for `Im x < 0`, the formula of Theorem C
  at `1/x`, `I(a/b) = c·e^{−πia²/(2x)}·[H(ζ̃; p⁻²)·H_e(ζq^{−1/2}; q⁻¹) −
  H(−ζ̃; p⁻²)·H_o(ζq^{−1/2}; q⁻¹)]`;
* (iii) `n69_b_no_laurent`: for `|q| > 1` the coefficient recursion of
  `y(z) − zq·y(zq) − zq²·y(zq²) = 1` has no solution with `Σ cₙzⁿ` summable at any `z ≠ 0`;
* (iv), the growth: `n69_b_growth`: for `|q| > 1`, `z ≠ 0`, the terms `zᵏq^{k(k+1)/2}(−q; q)_k`
  and `z^{−m−1}q^{m²+m}/(2(−q; q)_m)` tend to infinity in norm (the identification of the
  residues, Lemma P105 of v129, is in `MockTheta.N69BP105`);
* `n69_b_propQ`: (i), (ii), (iii) together; all four parts are `n69_b_propQ_whole`
  (`MockTheta.N69BP105`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N69

open MockTheta.Z9 MockTheta.Z7 MockTheta.N21 MockTheta.N27 MockTheta.N29 MockTheta.N33
  MockTheta.N54 MockTheta.N58 QSeries.Modular

/-! ### (ii): `I(u; x) = I(u; 1/x)` -/

lemma n69_b_inv_slit {x : ℂ} (hx : x ∈ slitPlane) : x⁻¹ ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hx ⊢
  rcases hx with h | h
  · left; rw [inv_re]
    have : x ≠ 0 := fun h0 ↦ by simp [h0] at h
    exact div_pos h (normSq_pos.mpr this)
  · right; rw [inv_im]
    have : x ≠ 0 := fun h0 ↦ by simp [h0] at h
    exact div_ne_zero (neg_ne_zero.mpr h) (normSq_pos.mpr this).ne'

lemma n69_b_b_inv {x : ℂ} (hx : x ∈ slitPlane) : z9_b x⁻¹ = (z9_b x)⁻¹ :=
  inv_cpow x _ (slitPlane_arg_ne_pi hx)

lemma n69_b_abs_arg_inv {x : ℂ} (hx : x ∈ slitPlane) :
    |arg (z9_b x⁻¹)| = |arg (z9_b x)| := by
  have h := n33_abs_arg_b hx
  have hne : arg (z9_b x) ≠ π := fun h' ↦ by
    rw [h', abs_of_pos Real.pi_pos] at h; linarith [Real.pi_pos]
  rw [n69_b_b_inv hx, arg_inv, ite_eq_right hne, abs_neg]

/-- For `Im x > 0`: `I(u; 1/x) = I(u; x)`. -/
lemma n69_b_I_upper {x : ℂ} (hx : 0 < x.im) (u : ℂ) : n33_FI x⁻¹ u = n33_FI x u := by
  have hs : x ∈ slitPlane := Or.inr hx.ne'
  have hs' := n69_b_inv_slit hs
  have hneg : (x⁻¹).im < 0 := by
    rw [inv_im]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hx)
      (normSq_pos.mpr (fun h0 ↦ by simp [h0] at hx))
  obtain ⟨hd, hd'⟩ := n33_d0_adm hs'
  rw [n69_b_abs_arg_inv hs] at hd'
  have hd'' : n33_d0 x⁻¹ < π / 2 - arg (z9_b x) := by
    linarith [le_abs_self (arg (z9_b x))]
  rw [(n33_upper_eq hx hd hd'' u).1, n33_FI, n29_FI, ite_eq_right (not_lt.mpr hneg.le),
    ite_eq_left hneg, inv_inv]

/-- **(ii)**: `I(u; x) = I(u; 1/x)` for every `x ∈ ℂ \ (−∞, 0]` and `u ∈ ℂ`. -/
theorem n69_b_I_inv {x : ℂ} (hx : x ∈ slitPlane) (u : ℂ) : n33_FI x u = n33_FI x⁻¹ u := by
  have hI := n33_holo.1
  refine n58_eq_slit (f := fun x ↦ n33_FI x u) (g := fun x ↦ n33_FI x⁻¹ u) ?_ ?_
    (fun y hy ↦ (n69_b_I_upper hy u).symm) hx
  · exact hI.comp (f := fun x : ℂ ↦ (x, u)) (by fun_prop) (fun y hy ↦ ⟨hy, mem_univ _⟩)
  · refine hI.comp (f := fun x : ℂ ↦ (x⁻¹, u)) ?_ (fun y hy ↦ ⟨n69_b_inv_slit hy, mem_univ _⟩)
    intro y hy
    have : y ≠ 0 := slitPlane_ne_zero hy
    exact (DifferentiableAt.prodMk (differentiableAt_inv this) (differentiableAt_const _))
      |>.differentiableWithinAt

lemma n69_b_c_inv (x : ℂ) : n21_c x⁻¹ = n21_c x := by
  have hx : x = 0 ∨ x ≠ 0 := eq_or_ne x 0
  rcases hx with rfl | hx
  · simp
  unfold n21_c
  rw [show -x⁻¹ / 24 = -1 / x / 24 by field_simp, show -1 / x⁻¹ / 24 = -x / 24 by field_simp]
  ring

/-- **(ii), the formula below the axis**: for `Im x < 0` and every `a`, with `ζ = e^{πia}`,
`ζ̃ = e^{πia/x}`, `q⁻¹ = e(−x)`, `p⁻² = e(1/x)`:
`I(a/b) = c·e^{−πia²/(2x)}·[H(ζ̃; p⁻²)·H_e(ζq^{−1/2}; q⁻¹) − H(−ζ̃; p⁻²)·H_o(ζq^{−1/2}; q⁻¹)]`. -/
theorem n69_b_I_lower {x : ℂ} (hx : x.im < 0) (a : ℂ) :
    n33_FI x (a / z9_b x) = n21_c x * cexp (-(π * I * a ^ 2 / (2 * x))) *
      (n21_H x⁻¹ (cexp (π * I * a / x)) * n21_He (-x) (qOf (-x / 2) * cexp (π * I * a)) -
        n21_H x⁻¹ (-cexp (π * I * a / x)) * n21_Ho (-x) (qOf (-x / 2) * cexp (π * I * a))) := by
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
  have hs : x ∈ slitPlane := Or.inr hx.ne
  have hpos : 0 < (x⁻¹).im := by
    rw [inv_im]; exact div_pos (neg_pos.mpr hx) (normSq_pos.mpr hx0)
  obtain ⟨hd, hd'⟩ := n33_d0_adm hs
  rw [← n69_b_abs_arg_inv hs] at hd'
  have hd'' : n33_d0 x < π / 2 - arg (z9_b x⁻¹) := by
    linarith [le_abs_self (arg (z9_b x⁻¹))]
  have hb0 : z9_b x ≠ 0 := by
    intro h0; have := z7_sqrt_sq hx0; rw [show Complex.sqrt x = z9_b x from rfl, h0] at this
    simp at this; exact hx0 this.symm
  have hb2 : z9_b x ^ 2 = x := z7_sqrt_sq hx0
  rw [n33_FI, n29_FI, ite_eq_right (not_lt.mpr hx.le), ite_eq_left hx, n21_thmC hpos hd hd'',
    (n21_D_eq_H hpos _).2, n69_b_b_inv hs, n69_b_c_inv]
  have e1 : π * I * (a / z9_b x) * (z9_b x)⁻¹ = π * I * a / x := by
    calc π * I * (a / z9_b x) * (z9_b x)⁻¹ = π * I * a / z9_b x ^ 2 := by field_simp
      _ = π * I * a / x := by rw [hb2]
  have e2 : π * I * (a / z9_b x) / (z9_b x)⁻¹ = π * I * a := by field_simp
  have e3 : n21_p x⁻¹ = qOf (-x / 2) := by
    unfold n21_p; congr 1; field_simp
  have e4 : -1 / x⁻¹ = -x := by field_simp
  have e5 : -(π * I * (a / z9_b x) ^ 2 / 2) = -(π * I * a ^ 2 / (2 * x)) := by
    rw [div_pow, hb2]; field_simp
  rw [e1, e2, e3, e4, e5]
  unfold n21_He n21_Ho
  ring

/-! ### (iii): no Laurent series solution for `|q| > 1` -/

lemma n69_b_not_tendsto {t : ℕ → ℂ} {M : ℕ} (h0 : t M ≠ 0)
    (hle : ∀ m ≥ M, ‖t m‖ ≤ ‖t (m + 1)‖) : ¬ Tendsto t atTop (𝓝 0) := by
  intro ht
  have hge : ∀ m ≥ M, ‖t M‖ ≤ ‖t m‖ := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact ih.trans (hle k hk)
  have hpos : 0 < ‖t M‖ := norm_pos_iff.mpr h0
  have := (ht.norm).eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < ‖t M‖ by simpa using hpos))
  obtain ⟨N, hN⟩ := eventually_atTop.mp this
  have h1 := hN (max N M) (le_max_left _ _)
  have h2 := hge (max N M) (le_max_right _ _)
  linarith

lemma n69_b_pow_large {r : ℝ} (hr : 1 < r) (K : ℝ) : ∃ N : ℕ, ∀ n ≥ N, K ≤ r ^ n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hr).eventually_ge_atTop K)
  exact ⟨N, hN⟩

/-- **(iii)**: let `|q| > 1`. If `c : ℤ → ℂ` satisfies the coefficient recursion
`cₙ = (qⁿ + q²ⁿ)·cₙ₋₁ + δ_{n,0}` of `y(z) − zq·y(zq) − zq²·y(zq²) = 1` for `y = Σ cₙzⁿ`, then
`Σ cₙzⁿ` is not summable for any `z ≠ 0`. -/
theorem n69_b_no_laurent {q : ℂ} (hq : 1 < ‖q‖) {c : ℤ → ℂ}
    (hc : ∀ n : ℤ, c n = (q ^ n + q ^ (2 * n)) * c (n - 1) + if n = 0 then 1 else 0)
    {z : ℂ} (hz : z ≠ 0) : ¬ Summable (fun n : ℤ ↦ c n * z ^ n) := by
  intro hs
  have hq0 : q ≠ 0 := fun h ↦ by simp [h] at hq; linarith
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hT := hs.tendsto_cofinite_zero
  have hTp : Tendsto (fun m : ℕ ↦ c m * z ^ (m : ℤ)) atTop (𝓝 0) := by
    have := hT.comp (Nat.cast_injective (R := ℤ)).tendsto_cofinite
    rwa [Nat.cofinite_eq_atTop] at this
  have hTn : Tendsto (fun m : ℕ ↦ c (-(m : ℤ) - 1) * z ^ (-(m : ℤ) - 1)) atTop (𝓝 0) := by
    have hinj : Function.Injective (fun m : ℕ ↦ -(m : ℤ) - 1) := by
      intro a b h; simp only [sub_left_inj, neg_inj, Nat.cast_inj] at h; exact h
    have := hT.comp hinj.tendsto_cofinite
    rwa [Nat.cofinite_eq_atTop] at this
  by_cases hA : ∃ n : ℕ, c n ≠ 0
  · -- a nonzero coefficient with `n ≥ 0`: `|cₘ|` grows like `|q|^{m²}`
    obtain ⟨n₀, hn₀⟩ := hA
    have hrec : ∀ m : ℕ, c ((m + 1 : ℕ) : ℤ) =
        q ^ ((m + 1 : ℕ) : ℤ) * (1 + q ^ ((m + 1 : ℕ) : ℤ)) * c m := by
      intro m
      rw [hc, ite_eq_right (by omega), add_zero, show ((m + 1 : ℕ) : ℤ) - 1 = m by push_cast; ring,
        show 2 * ((m + 1 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ) by ring,
        zpow_add₀ hq0]
      ring
    have hfac : ∀ m : ℕ, 1 ≤ m → ‖q‖ ^ m - 1 ≤ ‖1 + q ^ (m : ℤ)‖ := by
      intro m _
      have := norm_sub_norm_le (q ^ (m : ℤ)) (-1)
      rw [norm_neg, norm_one, sub_neg_eq_add, add_comm, zpow_natCast, norm_pow] at this
      exact this
    have hne : ∀ m ≥ n₀, c m ≠ 0 := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => exact hn₀
      | succ k hk ih =>
        rw [hrec]
        refine mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hq0) ?_) ih
        intro h
        have := hfac (k + 1) (by omega)
        rw [h, norm_zero] at this
        have : 1 < ‖q‖ ^ (k + 1) := one_lt_pow₀ hq (by omega)
        linarith
    obtain ⟨N, hN⟩ := n69_b_pow_large hq (max 2 (1 / ‖z‖))
    refine n69_b_not_tendsto (M := max (max N n₀) 1) ?_ ?_ hTp
    · exact mul_ne_zero (hne _ (le_trans (le_max_right _ _) (le_max_left _ _)))
        (zpow_ne_zero _ hz)
    · intro m hm
      have hm1 : N ≤ m + 1 := by omega
      have hK := hN (m + 1) hm1
      have h3 : 1 / ‖z‖ ≤ ‖q‖ ^ (m + 1) := le_trans (le_max_right _ _) hK
      have h2 : (2 : ℝ) ≤ ‖q‖ ^ (m + 1) := le_trans (le_max_left _ _) hK
      have hf := hfac (m + 1) (by omega)
      rw [zpow_natCast] at hf
      have hcm : c ((m : ℤ) + 1) = q ^ (m + 1) * (1 + q ^ (m + 1)) * c m := by
        have := hrec m; rw [zpow_natCast] at this; push_cast at this; exact this
      simp only [Nat.cast_add, Nat.cast_one]
      rw [hcm, zpow_add₀ hz, zpow_one, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
        norm_pow]
      have hz1 : 1 ≤ ‖q‖ ^ (m + 1) * ‖z‖ := by
        rw [div_le_iff₀ hzn] at h3; linarith
      have hA : 0 ≤ ‖c m‖ * ‖z ^ (m : ℤ)‖ := by positivity
      have h4 : 1 ≤ (‖q‖ ^ (m + 1) * ‖z‖) * ‖1 + q ^ (m + 1)‖ := by nlinarith
      calc ‖c m‖ * ‖z ^ (m : ℤ)‖ ≤ ((‖q‖ ^ (m + 1) * ‖z‖) * ‖1 + q ^ (m + 1)‖) *
            (‖c m‖ * ‖z ^ (m : ℤ)‖) := le_mul_of_one_le_left hA h4
        _ = _ := by ring
  · -- all coefficients with `n ≥ 0` vanish: `c₋₁ = −½` and `|c₋ₘ|` grows like `|q|^{m²/2}`
    push Not at hA
    have hm1 : c (-1) = -1 / 2 := by
      have := hc 0
      rw [ite_eq_left rfl, show (0 : ℤ) - 1 = -1 by ring] at this
      have h0 := hA 0
      simp only [Nat.cast_zero] at h0
      rw [h0] at this
      simp at this
      linear_combination (-1 / 2 : ℂ) * this
    have hrec : ∀ m : ℕ, c (-(m : ℤ) - 1) =
        (q ^ (-(m : ℤ) - 1) + q ^ (2 * (-(m : ℤ) - 1))) * c (-((m + 1 : ℕ) : ℤ) - 1) := by
      intro m
      rw [hc, ite_eq_right (by omega), add_zero]
      congr 2; push_cast; ring
    have hne : ∀ m : ℕ, c (-(m : ℤ) - 1) ≠ 0 := by
      intro m
      induction m with
      | zero => rw [Nat.cast_zero, neg_zero, zero_sub, hm1]; norm_num
      | succ k ih =>
        intro h; apply ih; rw [hrec, h, mul_zero]
    obtain ⟨N, hN⟩ := n69_b_pow_large hq (2 * ‖z‖)
    refine n69_b_not_tendsto (M := N) (mul_ne_zero (hne N) (zpow_ne_zero _ hz)) ?_ hTn
    intro m hm
    have hK : 2 * ‖z‖ ≤ ‖q‖ ^ (m + 1) := hN (m + 1) (by omega)
    have hqm : ‖q ^ (-(m : ℤ) - 1)‖ = (‖q‖ ^ (m + 1))⁻¹ := by
      rw [norm_zpow, show -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
        zpow_natCast]
    have hqm2 : ‖q ^ (2 * (-(m : ℤ) - 1))‖ ≤ (‖q‖ ^ (m + 1))⁻¹ := by
      rw [norm_zpow, show 2 * (-(m : ℤ) - 1) = -((2 * (m + 1) : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast]
      apply inv_anti₀ (by positivity)
      exact pow_le_pow_right₀ hq.le (by omega)
    have hsum : ‖q ^ (-(m : ℤ) - 1) + q ^ (2 * (-(m : ℤ) - 1))‖ ≤ 2 * (‖q‖ ^ (m + 1))⁻¹ := by
      calc _ ≤ ‖q ^ (-(m : ℤ) - 1)‖ + ‖q ^ (2 * (-(m : ℤ) - 1))‖ := norm_add_le _ _
        _ ≤ _ := by rw [hqm]; linarith
    have hzpow : ‖z ^ (-(m : ℤ) - 1)‖ = ‖z‖ * ‖z ^ (-((m + 1 : ℕ) : ℤ) - 1)‖ := by
      rw [show -(m : ℤ) - 1 = 1 + (-((m + 1 : ℕ) : ℤ) - 1) by push_cast; ring, zpow_add₀ hz,
        zpow_one, norm_mul]
    have hP : 0 < ‖q‖ ^ (m + 1) := by positivity
    rw [hrec m, norm_mul, norm_mul, hzpow]
    set A := ‖c (-((m + 1 : ℕ) : ℤ) - 1)‖ * ‖z ^ (-((m + 1 : ℕ) : ℤ) - 1)‖
    have hA0 : 0 ≤ A := by positivity
    have hcoef : ‖q ^ (-(m : ℤ) - 1) + q ^ (2 * (-(m : ℤ) - 1))‖ * ‖z‖ ≤ 1 := by
      calc _ ≤ 2 * (‖q‖ ^ (m + 1))⁻¹ * ‖z‖ := by gcongr
        _ ≤ 1 := by
          rw [mul_comm 2, mul_assoc, inv_mul_le_iff₀ hP]; linarith
    calc ‖q ^ (-(m : ℤ) - 1) + q ^ (2 * (-(m : ℤ) - 1))‖ *
          ‖c (-((m + 1 : ℕ) : ℤ) - 1)‖ * (‖z‖ * ‖z ^ (-((m + 1 : ℕ) : ℤ) - 1)‖)
        = (‖q ^ (-(m : ℤ) - 1) + q ^ (2 * (-(m : ℤ) - 1))‖ * ‖z‖) * A := by ring
      _ ≤ 1 * A := by gcongr
      _ = _ := by simp only [A, one_mul, norm_mul]

/-! ### (iv), the growth of the residues -/

lemma n69_b_tendsto_top {t : ℕ → ℂ} {M : ℕ} (h0 : t M ≠ 0)
    (hle : ∀ m ≥ M, 2 * ‖t m‖ ≤ ‖t (m + 1)‖) : Tendsto (fun m ↦ ‖t m‖) atTop atTop := by
  have hpos : 0 < ‖t M‖ := norm_pos_iff.mpr h0
  have hj : ∀ j : ℕ, 2 ^ j * ‖t M‖ ≤ ‖t (M + j)‖ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc 2 ^ (j + 1) * ‖t M‖ = 2 * (2 ^ j * ‖t M‖) := by ring
        _ ≤ 2 * ‖t (M + j)‖ := by gcongr
        _ ≤ ‖t (M + j + 1)‖ := hle _ (by omega)
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨j, hjb⟩ := pow_unbounded_of_one_lt (b / ‖t M‖) (by norm_num : (1 : ℝ) < 2)
  refine ⟨M + j, fun m hm ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h1 : b ≤ 2 ^ j * ‖t M‖ := by rw [div_lt_iff₀ hpos] at hjb; linarith
  have h2 : (2 : ℝ) ^ j ≤ 2 ^ (j + k) := pow_le_pow_right₀ (by norm_num) (by omega)
  calc b ≤ 2 ^ j * ‖t M‖ := h1
    _ ≤ 2 ^ (j + k) * ‖t M‖ := by gcongr
    _ ≤ ‖t (M + (j + k))‖ := hj _
    _ = ‖t (M + j + k)‖ := by rw [add_assoc]

lemma n69_b_poch_ne {q : ℂ} (hq : 1 < ‖q‖) (m : ℕ) : (-q; q)_m ≠ 0 := by
  induction m with
  | zero => simp [qPochhammer]
  | succ m ih =>
    rw [qPochhammer_succ']
    refine mul_ne_zero ih ?_
    intro h
    have : q ^ (m + 1) = -1 := by linear_combination h
    have h2 := congrArg norm this
    rw [norm_pow, norm_neg, norm_one] at h2
    have : 1 < ‖q‖ ^ (m + 1) := one_lt_pow₀ hq (by omega)
    linarith

lemma n69_b_tri (k : ℕ) : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
  rw [show (k + 1) * (k + 1 + 1) = k * (k + 1) + (k + 1) * 2 by ring, Nat.add_mul_div_right _ _
    (by norm_num)]

/-- **(iv), the growth**: let `|q| > 1` and `z ≠ 0`. The terms `zᵏq^{k(k+1)/2}(−q; q)_k` of
`F(z)` and the terms `z^{−m−1}q^{m²+m}/(2(−q; q)_m)` tend to infinity in norm (in particular
neither series converges). -/
theorem n69_b_growth {q z : ℂ} (hq : 1 < ‖q‖) (hz : z ≠ 0) :
    Tendsto (fun k : ℕ ↦ ‖z ^ k * q ^ (k * (k + 1) / 2) * (-q; q)_k‖) atTop atTop ∧
    Tendsto (fun m : ℕ ↦ ‖z ^ (-(m : ℤ) - 1) * q ^ (m ^ 2 + m) / (2 * (-q; q)_m)‖)
      atTop atTop := by
  have hq0 : q ≠ 0 := fun h ↦ by simp [h] at hq; linarith
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hfac : ∀ m : ℕ, ‖q‖ ^ (m + 1) - 1 ≤ ‖1 + q ^ (m + 1)‖ := by
    intro m
    have h := norm_sub_norm_le (q ^ (m + 1)) (-1)
    rw [norm_neg, norm_one, sub_neg_eq_add, norm_pow, add_comm (q ^ (m + 1)) 1] at h
    exact h
  have hfac2 : ∀ m : ℕ, ‖1 + q ^ (m + 1)‖ ≤ 2 * ‖q‖ ^ (m + 1) := by
    intro m
    have h1 : (1 : ℝ) ≤ ‖q‖ ^ (m + 1) := one_le_pow₀ hq.le
    calc _ ≤ ‖(1 : ℂ)‖ + ‖q ^ (m + 1)‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_one, norm_pow]; linarith
  constructor
  · obtain ⟨N, hN⟩ := n69_b_pow_large hq (max 3 (2 / ‖z‖))
    refine n69_b_tendsto_top (M := N) ?_ ?_
    · exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hz) (pow_ne_zero _ hq0)) (n69_b_poch_ne hq N)
    · intro m hm
      have hK := hN (m + 1) (by omega)
      have h3 : (3 : ℝ) ≤ ‖q‖ ^ (m + 1) := le_trans (le_max_left _ _) hK
      have h4 : 2 / ‖z‖ ≤ ‖q‖ ^ (m + 1) := le_trans (le_max_right _ _) hK
      have hz2 : 2 ≤ ‖z‖ * ‖q‖ ^ (m + 1) := by rw [div_le_iff₀ hzn] at h4; linarith
      have e : z ^ (m + 1) * q ^ ((m + 1) * (m + 1 + 1) / 2) * (-q; q)_(m + 1) =
          (z * q ^ (m + 1) * (1 + q ^ (m + 1))) * (z ^ m * q ^ (m * (m + 1) / 2) * (-q; q)_m) := by
        rw [n69_b_tri, qPochhammer_succ', pow_add, pow_succ]; ring
      rw [e, norm_mul (z * q ^ (m + 1) * (1 + q ^ (m + 1)))]
      have hA : 0 ≤ ‖z ^ m * q ^ (m * (m + 1) / 2) * (-q; q)_m‖ := norm_nonneg _
      have hr : 2 ≤ ‖z * q ^ (m + 1) * (1 + q ^ (m + 1))‖ := by
        rw [norm_mul, norm_mul, norm_pow]
        have := hfac m
        have h5 : (2 : ℝ) ≤ ‖1 + q ^ (m + 1)‖ := by linarith
        calc (2 : ℝ) ≤ ‖z‖ * ‖q‖ ^ (m + 1) := hz2
          _ = ‖z‖ * ‖q‖ ^ (m + 1) * 1 := by ring
          _ ≤ ‖z‖ * ‖q‖ ^ (m + 1) * ‖1 + q ^ (m + 1)‖ := by gcongr; linarith
      exact mul_le_mul_of_nonneg_right hr hA
  · obtain ⟨N, hN⟩ := n69_b_pow_large hq (4 * ‖z‖)
    refine n69_b_tendsto_top (M := N) ?_ ?_
    · exact div_ne_zero (mul_ne_zero (zpow_ne_zero _ hz) (pow_ne_zero _ hq0))
        (mul_ne_zero two_ne_zero (n69_b_poch_ne hq N))
    · intro m hm
      have hK : 4 * ‖z‖ ≤ ‖q‖ ^ (m + 1) := hN (m + 1) (by omega)
      have hP := n69_b_poch_ne hq m
      have h1 : 1 + q ^ (m + 1) ≠ 0 := by
        have := n69_b_poch_ne hq (m + 1)
        rw [qPochhammer_succ'] at this
        intro h; apply this; rw [show 1 - -q * q ^ m = 1 + q ^ (m + 1) by ring, h, mul_zero]
      have e : z ^ (-((m + 1 : ℕ) : ℤ) - 1) * q ^ ((m + 1) ^ 2 + (m + 1)) /
            (2 * (-q; q)_(m + 1)) =
          (z⁻¹ * q ^ (m + 1) * (q ^ (m + 1) / (1 + q ^ (m + 1)))) *
            (z ^ (-(m : ℤ) - 1) * q ^ (m ^ 2 + m) / (2 * (-q; q)_m)) := by
        rw [qPochhammer_succ', show 1 - -q * q ^ m = 1 + q ^ (m + 1) by ring,
          show -((m + 1 : ℕ) : ℤ) - 1 = (-(m : ℤ) - 1) + (-1) by push_cast; ring, zpow_add₀ hz,
          show (m + 1) ^ 2 + (m + 1) = (m ^ 2 + m) + (m + 1) + (m + 1) by ring, pow_add,
          pow_add, zpow_neg_one]
        field_simp
      rw [e, norm_mul (z⁻¹ * q ^ (m + 1) * (q ^ (m + 1) / (1 + q ^ (m + 1))))]
      have hr : 2 ≤ ‖z⁻¹ * q ^ (m + 1) * (q ^ (m + 1) / (1 + q ^ (m + 1)))‖ := by
        rw [norm_mul, norm_mul, norm_div, norm_inv, norm_pow]
        have h2 := hfac2 m
        have hpos : 0 < ‖1 + q ^ (m + 1)‖ := norm_pos_iff.mpr h1
        have hQ : 0 < ‖q‖ ^ (m + 1) := by positivity
        have hd : (1 / 2 : ℝ) ≤ ‖q‖ ^ (m + 1) / ‖1 + q ^ (m + 1)‖ := by
          rw [le_div_iff₀ hpos]; linarith
        have hzq : (4 : ℝ) ≤ ‖z‖⁻¹ * ‖q‖ ^ (m + 1) := by
          rw [le_inv_mul_iff₀ hzn]; linarith
        calc (2 : ℝ) = 4 * (1 / 2) := by norm_num
          _ ≤ ‖z‖⁻¹ * ‖q‖ ^ (m + 1) * (‖q‖ ^ (m + 1) / ‖1 + q ^ (m + 1)‖) := by gcongr
      exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)

/-! ### Proposition Q -/

/-- **Proposition Q** of v30, parts (i), (ii), (iii).
(i) For `x ∈ ℂ \ (−∞, 0]`: `L·𝒥 = 1`, `L·𝒾₀ = L·𝒾₁ = 0`, `𝐒(a + x, x) = 𝐒(a, x)·𝐀(z)`,
`𝒥(a) − 𝒥(a + 1) = 𝒾₀(a)` and the recursion of the `𝒾` in `a → a + 1`.
(ii) `I(u; x) = I(u; 1/x)`; hence for `Im x < 0`, `I(a/b) = c·e^{−πia²/(2x)}·[H(ζ̃; p⁻²)·
H_e(ζq^{−1/2}; q⁻¹) − H(−ζ̃; p⁻²)·H_o(ζq^{−1/2}; q⁻¹)]`.
(iii) For `|q| > 1`, `y(z) − zq·y(zq) − zq²·y(zq²) = 1` has no convergent Laurent series
solution.

Scope: `I = n33_FI` (Proposition E; below the axis it is defined through `1/x`, so (ii) is the
statement that the continuation across `(0, ∞)` agrees), `𝐒 = n33_S`; in (ii) `ζ = e^{πia}`,
`ζ̃ = e^{πia/x}`, `H(·; q⁻¹) = n21_H (−x)` (`(q⁻¹)^{1/4} = q^{−1/4}`), `H(·; p⁻²) = n21_H x⁻¹`
(`(p⁻²)^{1/4} = p^{−1/2}`), `c = n21_c x`, `q^{−1/2} = e(−x/2)`; the "2 × 2 block" clause is this
formula at `u = a/b`, `(a − 1)/b`. In (iii) the equation is read coefficientwise
(`cₙ = (qⁿ + q²ⁿ)cₙ₋₁ + δ_{n,0}`, as in the text's proof), and the conclusion is that `Σ cₙzⁿ` is
not summable at any single `z ≠ 0`. Part (iv) is not included (see `n69_b_propQ_iv` and
`MockTheta.N69.n69_b_propQ_whole`). -/
theorem n69_b_propQ :
    (∀ x ∈ slitPlane, ∀ a : ℂ,
      (n33_cJ x a - cexp (2 * π * I * a) * qOf x * n33_cJ x (a + x) -
          cexp (2 * π * I * a) * qOf x ^ 2 * n33_cJ x (a + 2 * x) = 1 ∧
        n33_i0 x a - cexp (2 * π * I * a) * qOf x * n33_i0 x (a + x) -
          cexp (2 * π * I * a) * qOf x ^ 2 * n33_i0 x (a + 2 * x) = 0 ∧
        n33_i1 x a - cexp (2 * π * I * a) * qOf x * n33_i1 x (a + x) -
          cexp (2 * π * I * a) * qOf x ^ 2 * n33_i1 x (a + 2 * x) = 0) ∧
      n33_S x (a + x) = n33_S x a * n54_f_A (qOf x) (cexp (2 * π * I * a)) ∧
      n33_cJ x a - n33_cJ x (a + 1) = n33_i0 x a ∧
      n33_i1 x (a + 1) = -n33_i0 x a ∧
      n33_i0 x (a + 1) = n21_p x * n33_i0 x a - n21_p x / n27_d_T x a * n33_i1 x a ∧
      n33_S x (a + 1) = n58_C x a * n33_S x a) ∧
    (∀ x ∈ slitPlane, ∀ u : ℂ, n33_FI x u = n33_FI x⁻¹ u) ∧
    (∀ x : ℂ, x.im < 0 → ∀ a : ℂ,
      n33_FI x (a / z9_b x) = n21_c x * cexp (-(π * I * a ^ 2 / (2 * x))) *
        (n21_H x⁻¹ (cexp (π * I * a / x)) * n21_He (-x) (qOf (-x / 2) * cexp (π * I * a)) -
          n21_H x⁻¹ (-cexp (π * I * a / x)) *
            n21_Ho (-x) (qOf (-x / 2) * cexp (π * I * a)))) ∧
    (∀ q : ℂ, 1 < ‖q‖ → ∀ c : ℤ → ℂ,
      (∀ n : ℤ, c n = (q ^ n + q ^ (2 * n)) * c (n - 1) + if n = 0 then 1 else 0) →
      ∀ z : ℂ, z ≠ 0 → ¬ Summable (fun n : ℤ ↦ c n * z ^ n)) :=
  ⟨fun _ hx a ↦ n58_propQ_i hx a, fun _ hx u ↦ n69_b_I_inv hx u,
    fun _ hx a ↦ n69_b_I_lower hx a, fun _ hq _ hc _ hz ↦ n69_b_no_laurent hq hc hz⟩

/-- **Proposition Q (iv)** of v30, given the identification of the residues (Lemma P105 of
v129: the residues of the kernel integrand at the upper poles are `C·zᵏq^{k(k+1)/2}(−q; q)_k`,
at the lower poles `C·z^{−m−1}q^{m²+m}/(2(−q; q)_m)`, with `C ≠ 0`). For `|q| > 1` and `z ≠ 0`
both families tend to infinity in norm, so neither residue sum converges.

Scope: `q ∈ ℂ` with `|q| > 1` (`q = e(x)`, `Im x < 0`), `(−q; q)_k = Π_{j=1}^{k} (1 + qʲ)`. Not
formalised: Lemma P105 itself (the residues of `e^{−πiy²+2πuy}/(Φ_b(y)(1 + e^{2πy/b}))` for
`Im x < 0`, `MockTheta.N69.n69_b_P105`); the statement is the growth of the two families, which
is the rest of the proof. -/
theorem n69_b_propQ_iv {q z : ℂ} (hq : 1 < ‖q‖) (hz : z ≠ 0) :
    Tendsto (fun k : ℕ ↦ ‖z ^ k * q ^ (k * (k + 1) / 2) * (-q; q)_k‖) atTop atTop ∧
    Tendsto (fun m : ℕ ↦ ‖z ^ (-(m : ℤ) - 1) * q ^ (m ^ 2 + m) / (2 * (-q; q)_m)‖)
      atTop atTop ∧
    (∀ C : ℂ, C ≠ 0 → ¬ Summable (fun k : ℕ ↦ C * (z ^ k * q ^ (k * (k + 1) / 2) * (-q; q)_k)) ∧
      ¬ Summable (fun m : ℕ ↦ C * (z ^ (-(m : ℤ) - 1) * q ^ (m ^ 2 + m) / (2 * (-q; q)_m)))) := by
  obtain ⟨h1, h2⟩ := n69_b_growth hq hz
  refine ⟨h1, h2, fun C hC ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩⟩
  · have := (hs.tendsto_atTop_zero.norm.const_mul ‖C‖⁻¹)
    simp only [norm_mul, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hC), one_mul,
      norm_zero, mul_zero] at this
    exact not_tendsto_nhds_of_tendsto_atTop h1 _ (by simpa [mul_assoc] using this)
  · have := (hs.tendsto_atTop_zero.norm.const_mul ‖C‖⁻¹)
    simp only [norm_mul, norm_div, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hC),
      one_mul, norm_zero, mul_zero] at this
    refine not_tendsto_nhds_of_tendsto_atTop h2 0 ?_
    simpa [norm_mul, norm_div, mul_assoc, mul_div_assoc] using this

end MockTheta.N69
