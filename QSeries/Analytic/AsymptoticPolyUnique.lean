module

public import Mathlib

/-!
# Uniqueness of the coefficients of a polynomial that is `O(x^n)` as `x → 0⁺`

* `apu_coeff_zero`: if `‖Σ_{k<L} d_k (ux)^k‖ ≤ C·x^n` for `0 < x ≤ x₁` (`u ≠ 0`, `n ≤ L`), then
  `d_k = 0` for every `k < n`;
* `apu_coeff_eq`: two finite expansions `Σ_{k<L} d_k (ux)^k`, `Σ_{k<L'} d′_k (ux)^k` of the same
  function `F` up to `O(x^n)` (`n ≤ L, L'`) have the same coefficients below `n`.
-/

@[expose] public section

open Filter Topology

noncomputable section

namespace QSeries.Analytic

/-- **A polynomial in `ux` that is `O(x^n)` at `0⁺` has no coefficients below `n`.** -/
theorem apu_coeff_zero {d : ℕ → ℂ} {L n : ℕ} (hnL : n ≤ L) {u : ℂ} (hu : u ≠ 0) {C x₁ : ℝ}
    (hx₁ : 0 < x₁)
    (h : ∀ x : ℝ, 0 < x → x ≤ x₁ →
      ‖∑ k ∈ Finset.range L, d k * (u * x) ^ k‖ ≤ C * x ^ n) :
    ∀ k < n, d k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  -- the polynomial divided by `x^k`
  set g : ℝ → ℂ := fun x ↦ ∑ j ∈ Finset.range L,
    if k ≤ j then d j * u ^ j * (x : ℂ) ^ (j - k) else 0 with hg
  have hgc : Continuous g := by
    simp only [g]
    refine continuous_finsetSum _ fun j _ ↦ ?_
    split_ifs <;> fun_prop
  have hsplit : ∀ x : ℝ, ∑ j ∈ Finset.range L, d j * (u * x) ^ j = (x : ℂ) ^ k * g x := by
    intro x
    simp only [g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    by_cases hkj : k ≤ j
    · rw [if_pos hkj, mul_pow, show (x : ℂ) ^ j = (x : ℂ) ^ k * (x : ℂ) ^ (j - k) by
        rw [← pow_add]; congr 1; omega]
      ring
    · rw [if_neg hkj, ih j (by omega) (by omega)]; simp
  have hg0 : g 0 = d k * u ^ k := by
    simp only [g]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      split_ifs with h1
      · rw [Complex.ofReal_zero, zero_pow (by omega)]; simp
      · rfl
    · intro hkL; simp only [Finset.mem_range, not_lt] at hkL; omega
  -- `‖g x‖ ≤ C·x` for small `x`
  have hb : ∀ x : ℝ, 0 < x → x ≤ min x₁ 1 → ‖g x‖ ≤ |C| * x := by
    intro x hx hxx
    have h1 := h x hx (hxx.trans (min_le_left _ _))
    rw [hsplit, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.le] at h1
    have hxk : 0 < x ^ k := pow_pos hx k
    have hx1 : x ≤ 1 := hxx.trans (min_le_right _ _)
    have h2 : C * x ^ n ≤ |C| * x * x ^ k := by
      have : x ^ n ≤ x * x ^ k := by
        rw [← pow_succ']; exact pow_le_pow_of_le_one hx.le hx1 (by omega)
      calc C * x ^ n ≤ |C| * x ^ n := by gcongr; exact le_abs_self C
        _ ≤ |C| * (x * x ^ k) := by gcongr
        _ = _ := by ring
    have := h1.trans h2
    rw [mul_comm (x ^ k)] at this
    exact le_of_mul_le_mul_right this hxk
  have hlim : Tendsto (fun x : ℝ ↦ ‖g x‖) (𝓝[>] 0) (𝓝 ‖g 0‖) :=
    (hgc.norm.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun x : ℝ ↦ |C| * x) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ |C| * x) (𝓝 0) (𝓝 (|C| * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hle : ‖g 0‖ ≤ 0 := by
    refine le_of_tendsto_of_tendsto hlim hlim2 ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hx₁ one_pos)] with x hx
    exact hb x hx.1 hx.2.le
  have : g 0 = 0 := norm_le_zero_iff.1 hle
  rw [hg0] at this
  exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ hu)

/-- **Uniqueness of finite asymptotic expansions**: if `F(x) = Σ_{k<L} d_k (ux)^k + O(x^n)` and
`F(x) = Σ_{k<L′} e_k (ux)^k + O(x^n)` as `x → 0⁺` with `n ≤ L, L′`, then `d_k = e_k` for
`k < n`. -/
theorem apu_coeff_eq {F : ℝ → ℂ} {d e : ℕ → ℂ} {L L' n : ℕ} (hL : n ≤ L) (hL' : n ≤ L')
    {u : ℂ} (hu : u ≠ 0) {C C' x₁ x₁' : ℝ} (hx₁ : 0 < x₁) (hx₁' : 0 < x₁')
    (h : ∀ x : ℝ, 0 < x → x ≤ x₁ → ‖F x - ∑ k ∈ Finset.range L, d k * (u * x) ^ k‖ ≤ C * x ^ n)
    (h' : ∀ x : ℝ, 0 < x → x ≤ x₁' →
      ‖F x - ∑ k ∈ Finset.range L', e k * (u * x) ^ k‖ ≤ C' * x ^ n) :
    ∀ k < n, d k = e k := by
  set M := max L L'
  set f : ℕ → ℂ := fun k ↦ (if k < L then d k else 0) - (if k < L' then e k else 0)
  have hs : ∀ (x : ℝ) (c : ℕ → ℂ) (L₀ : ℕ), L₀ ≤ M → ∑ k ∈ Finset.range L₀, c k * (u * x) ^ k =
      ∑ k ∈ Finset.range M, (if k < L₀ then c k else 0) * (u * x) ^ k := by
    intro x c L₀ hL₀
    rw [← Finset.sum_range_add_sum_Ico _ hL₀, Finset.sum_eq_zero (s := Finset.Ico L₀ M)
      (fun k hk ↦ by simp at hk; rw [if_neg (by omega), zero_mul]), add_zero]
    exact Finset.sum_congr rfl fun k hk ↦ by simp at hk; rw [if_pos hk]
  have hz := apu_coeff_zero (d := f) (L := M) (n := n) (hL.trans (le_max_left _ _)) hu
    (lt_min hx₁ hx₁') (C := C + C')
    (fun x hx hxx ↦ by
      have e1 := h x hx (hxx.trans (min_le_left _ _))
      have e2 := h' x hx (hxx.trans (min_le_right _ _))
      rw [hs x d L (le_max_left _ _)] at e1
      rw [hs x e L' (le_max_right _ _)] at e2
      have : ∑ k ∈ Finset.range M, f k * (u * x) ^ k =
          (F x - ∑ k ∈ Finset.range M, (if k < L' then e k else 0) * (u * x) ^ k) -
          (F x - ∑ k ∈ Finset.range M, (if k < L then d k else 0) * (u * x) ^ k) := by
        simp only [f, sub_mul, Finset.sum_sub_distrib]; ring
      rw [this]
      calc _ ≤ _ := norm_sub_le _ _
        _ ≤ C' * x ^ n + C * x ^ n := add_le_add e2 e1
        _ = _ := by ring)
  intro k hk
  have := hz k hk
  simp only [f, if_pos (show k < L by omega), if_pos (show k < L' by omega)] at this
  exact sub_eq_zero.1 this

end QSeries.Analytic
