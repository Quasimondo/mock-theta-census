module

public import MockTheta.N55ACor72
public import MockTheta.LemmaP237c
public import QSeries.Analytic.FreqDisjoint
import Mathlib.Tactic

/-!
# v209 Corollary 72 (b): blocks I and II have no common nonzero combination

A `K₀`-series `√v·Σ c(m)K₀(2π|m|v)e(mu)` with frequencies in `(1/N)ℤ` determines its
coefficients; by Theorem 219 (e) the frequencies `m` of block I have `16pp′m ≡ 0 (mod 4)` and
those of block II have `16pp′m` odd. So a function that is a linear combination of block I and
also one of block II is `0` (`QSeries.Analytic.tsum_freq_eq_zero_of_disjoint`, for each fixed
`v = Im τ`, with the period `L = 16pp′` in `u = Re τ`), and since `u(−1/τ) = C·𝔳(τ)`
(Theorem 219 (a)), `u_{α,β}(−1/τ)` is a combination of block I only if `u_{α,β} = 0`.
-/

@[expose] public section

open Complex QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N55

open MockTheta.ZwegersS MockTheta.V209

variable {k : ℕ}

/-- A finite sum of absolutely convergent series is one absolutely convergent series. -/
lemma n55_sum_tsum_eq {P N : Type*} [Fintype P] [Countable N] (f : P × N → ℂ)
    (h : ∀ p, Summable fun n ↦ ‖f (p, n)‖) :
    Summable (fun q ↦ ‖f q‖) ∧ ∑ p, ∑' n, f (p, n) = ∑' q, f q := by
  have hs : Summable fun q ↦ ‖f q‖ :=
    (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).2 ⟨h, Summable.of_finite⟩
  refine ⟨hs, ?_⟩
  rw [hs.of_norm.tsum_prod' fun p ↦ (h p).of_norm, tsum_fintype]

/-- The period `L = 16pp′`. -/
def n55_L (k : ℕ) : ℝ := 16 * (2 * k + 2) * (2 * k + 1)

lemma n55_L_pos (k : ℕ) : 0 < n55_L k := by unfold n55_L; positivity

/-- The integer frequencies `16pp′·Q(r)` of block I. -/
def n55_zU (k : ℕ) (α β : ℤ) (n : ℤ × ℤ) : ℤ := 4 * Classical.choose (freq_even (k := k) α β n)

lemma n55_zU_spec (α β : ℤ) (n : ℤ × ℤ) :
    (n55_zU k α β n : ℝ) = n55_L k * QQ k (pt (ev k α β) n) := by
  have h := Classical.choose_spec (freq_even (k := k) α β n)
  rw [n55_zU, n55_L]; push_cast; linarith [h]

/-- The (odd) integer frequencies `16pp′·Q(r)` of the odd classes. -/
def n55_zV (k : ℕ) (j l : ℤ) (n : ℤ × ℤ) : ℤ :=
  if hj : Odd j then Classical.choose (freq_odd (k := k) j l hj n) else 0

lemma n55_zV_spec {j : ℤ} (hj : Odd j) (l : ℤ) (n : ℤ × ℤ) :
    Odd (n55_zV k j l n) ∧ (n55_zV k j l n : ℝ) = n55_L k * QQ k (pt (od k j l) n) := by
  simp only [n55_zV, hj, ↓reduceDIte]
  obtain ⟨h1, h2⟩ := Classical.choose_spec (freq_odd (k := k) j l hj n)
  exact ⟨h1, by rw [← h2, n55_L]⟩

lemma n55_cexp_freq {z : ℤ} {Q : ℝ} (hz : (z : ℝ) = n55_L k * Q) (u : ℝ) :
    cexp (2 * π * I * Q * u) = cexp (2 * π * I * z * u / n55_L k) := by
  have hL : (n55_L k : ℂ) ≠ 0 := by exact_mod_cast (n55_L_pos k).ne'
  congr 1
  have : (z : ℂ) = n55_L k * Q := by exact_mod_cast hz
  rw [this]; field_simp

lemma n55_uTerm_split (x : ℝ × ℝ) (u v : ℝ) (n : ℤ × ℤ) :
    uTerm k x ((u : ℂ) + I * v) n = uTerm k x (I * v) n * cexp (2 * π * I * QQ k (pt x n) * u) := by
  simp [uTerm]

lemma n55_vTerm_split (x : ℝ × ℝ) (u v : ℝ) (n : ℤ × ℤ) :
    vTerm k x ((u : ℂ) + I * v) n = vTerm k x (I * v) n * cexp (2 * π * I * QQ k (pt x n) * u) := by
  simp [vTerm]

lemma n55_summable_uTerm {X Y : ℤ} (hX : ¬ ((8 * k + 8 : ℤ) ∣ X ∧ (8 * k + 4 : ℤ) ∣ Y)) {v : ℝ}
    (hv : 0 < v) : Summable fun n ↦ ‖uTerm k (od k X Y) (I * v) n‖ :=
  ((lemmaP237_c (k := k)).2.2.2.2.2.2.1 X Y hX (I * v) (by simpa using hv)).1

lemma n55_summable_vTerm {X Y : ℤ} (hX : ¬ ((8 * k + 8 : ℤ) ∣ X ∧ (8 * k + 4 : ℤ) ∣ Y)) {v : ℝ}
    (hv : 0 < v) : Summable fun n ↦ ‖vTerm k (od k X Y) (I * v) n‖ :=
  ((lemmaP237_c (k := k)).2.2.2.2.2.2.1 X Y hX (I * v) (by simpa using hv)).2

lemma n55_not_dvd_even (α : ℤ) (b : ℕ) :
    ¬ ((8 * k + 8 : ℤ) ∣ 2 * α ∧ (8 * k + 4 : ℤ) ∣ 2 * (2 * (b : ℤ) + 1)) := by
  rintro ⟨-, ⟨c, hc⟩⟩
  have : (2 : ℤ) * (2 * b + 1) = 4 * ((2 * k + 1) * c) := by rw [hc]; ring
  omega

lemma n55_not_dvd_odd (i : ℕ) (Y : ℤ) : ¬ ((8 * k + 8 : ℤ) ∣ 2 * (i : ℤ) + 1 ∧
    (8 * k + 4 : ℤ) ∣ Y) := by
  rintro ⟨⟨c, hc⟩, -⟩
  have : (2 : ℤ) * i + 1 = 2 * ((4 * k + 4) * c) := by rw [hc]; ring
  omega

/-- The block-I combination as one trigonometric series in `u` at height `v`. -/
lemma n55_blockI_series (a : Fin (2 * k + 2) × Fin k → ℂ) {v : ℝ} (hv : 0 < v) :
    ∃ c : (Fin (2 * k + 2) × Fin k) × (ℤ × ℤ) → ℂ, ∃ z : (Fin (2 * k + 2) × Fin k) × (ℤ × ℤ) → ℤ,
      Summable (fun q ↦ ‖c q‖) ∧ (∀ q, ∃ w : ℤ, z q = 4 * w) ∧ ∀ u : ℝ,
        ∑ p, a p * uK k p.1 p.2 ((u : ℂ) + I * v) =
          ∑' q, c q * cexp (2 * π * I * z q * u / n55_L k) := by
  set x : Fin (2 * k + 2) × Fin k → ℝ × ℝ := fun p ↦ ev k (p.1 : ℕ) (2 * (p.2 : ℕ) + 1)
  set c : (Fin (2 * k + 2) × Fin k) × (ℤ × ℤ) → ℂ := fun q ↦
    a q.1 * (√v : ℂ) * uTerm k (x q.1) (I * v) q.2
  set z : (Fin (2 * k + 2) × Fin k) × (ℤ × ℤ) → ℤ := fun q ↦
    n55_zU k (q.1.1 : ℕ) (2 * (q.1.2 : ℕ) + 1) q.2
  have hc : ∀ p, Summable fun n ↦ ‖c (p, n)‖ := fun p ↦ by
    have h := n55_summable_uTerm (k := k) (n55_not_dvd_even (k := k) (p.1 : ℕ) p.2) hv
    simp only [← ev_eq_od] at h
    refine (h.mul_left (‖a p‖ * ‖(√v : ℂ)‖)).congr fun n ↦ ?_
    simp [c, x, mul_assoc]
  refine ⟨c, z, (n55_sum_tsum_eq c hc).1, fun q ↦ ⟨_, rfl⟩, fun u ↦ ?_⟩
  set f : (Fin (2 * k + 2) × Fin k) × (ℤ × ℤ) → ℂ := fun q ↦
    c q * cexp (2 * π * I * z q * u / n55_L k)
  have hn : ∀ q, ‖f q‖ = ‖c q‖ := fun q ↦ by
    simp only [f, norm_mul]
    rw [show (2 * π * I * z q * u / n55_L k : ℂ) = ((2 * π * z q * u / n55_L k : ℝ) : ℂ) * I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hf : ∀ p, Summable fun n ↦ ‖f (p, n)‖ := fun p ↦ by simp_rw [hn]; exact hc p
  rw [← (n55_sum_tsum_eq f hf).2]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [uK, Uk_eq_tsum, ← mul_assoc, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hIm : ((u : ℂ) + I * v).im = v := by simp
  rw [hIm, n55_uTerm_split, n55_cexp_freq (n55_zU_spec _ _ n) u]
  simp only [f, c, z, x]
  ring

/-- The block-II combination as one trigonometric series in `u` at height `v`. -/
lemma n55_blockII_series (b : Fin (2 * k + 2) × Fin k → ℂ) {v : ℝ} (hv : 0 < v) :
    ∃ d : (Fin (2 * k + 2) × Fin k) × (Bool × (ℤ × ℤ)) → ℂ,
    ∃ y : (Fin (2 * k + 2) × Fin k) × (Bool × (ℤ × ℤ)) → ℤ,
      Summable (fun q ↦ ‖d q‖) ∧ (∀ q, Odd (y q)) ∧ ∀ u : ℝ,
        ∑ p, b p * vK k p.1 p.2 ((u : ℂ) + I * v) =
          ∑' q, d q * cexp (2 * π * I * y q * u / n55_L k) := by
  set l : Fin k → Bool → ℤ := fun t s ↦
    if s then 2 * (t : ℕ) + 1 else 2 * ((2 * k - (t : ℕ) : ℕ) : ℤ) + 1
  set x : Fin (2 * k + 2) × Fin k → Bool → ℝ × ℝ := fun p s ↦
    od k (2 * (p.1 : ℕ) + 1) (l p.2 s)
  set d : (Fin (2 * k + 2) × Fin k) × (Bool × (ℤ × ℤ)) → ℂ := fun q ↦
    b q.1 * (√v : ℂ) * ((if q.2.1 then 1 else -1) * vTerm k (x q.1 q.2.1) (I * v) q.2.2)
  set y : (Fin (2 * k + 2) × Fin k) × (Bool × (ℤ × ℤ)) → ℤ := fun q ↦
    n55_zV k (2 * (q.1.1 : ℕ) + 1) (l q.1.2 q.2.1) q.2.2
  have hd1 : ∀ p s, Summable fun n ↦ ‖d (p, (s, n))‖ := fun p s ↦ by
    have h := n55_summable_vTerm (k := k) (n55_not_dvd_odd (k := k) (p.1 : ℕ) (l p.2 s)) hv
    refine (h.mul_left (‖b p‖ * ‖(√v : ℂ)‖)).congr fun n ↦ ?_
    simp only [d, x, norm_mul]
    have : ‖(if s then (1 : ℂ) else -1)‖ = 1 := by split_ifs <;> simp
    rw [this]; ring
  have hd : ∀ p, Summable fun m : Bool × (ℤ × ℤ) ↦ ‖d (p, m)‖ := fun p ↦
    (n55_sum_tsum_eq (fun m : Bool × (ℤ × ℤ) ↦ d (p, m)) (hd1 p)).1
  refine ⟨d, y, (n55_sum_tsum_eq d hd).1, fun q ↦ (n55_zV_spec (odd_2n1 _) _ _).1, fun u ↦ ?_⟩
  set f : (Fin (2 * k + 2) × Fin k) × (Bool × (ℤ × ℤ)) → ℂ := fun q ↦
    d q * cexp (2 * π * I * y q * u / n55_L k)
  have hn : ∀ q, ‖f q‖ = ‖d q‖ := fun q ↦ by
    simp only [f, norm_mul]
    rw [show (2 * π * I * y q * u / n55_L k : ℂ) = ((2 * π * y q * u / n55_L k : ℝ) : ℂ) * I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hf1 : ∀ p s, Summable fun n ↦ ‖f (p, (s, n))‖ := fun p s ↦ by
    simp_rw [hn]; exact hd1 p s
  have hf : ∀ p, Summable fun m : Bool × (ℤ × ℤ) ↦ ‖f (p, m)‖ := fun p ↦ by
    simp_rw [hn]; exact hd p
  rw [← (n55_sum_tsum_eq f hf).2]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← (n55_sum_tsum_eq (fun m : Bool × (ℤ × ℤ) ↦ f (p, m)) (hf1 p)).2, Fintype.sum_bool]
  have hIm : ((u : ℂ) + I * v).im = v := by simp
  have hT : ∀ s : Bool, ∑' n, f (p, (s, n)) = (if s then 1 else -1) * (b p * ((√v : ℂ) *
      ∑' n, vTerm k (x p s) ((u : ℂ) + I * v) n)) := fun s ↦ by
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [n55_vTerm_split, n55_cexp_freq (n55_zV_spec (k := k) (odd_2n1 (p.1 : ℕ)) (l p.2 s) n).2 u]
    simp only [f, d, y, x]
    ring
  rw [hT, hT, vK, Vk_eq_tsum, Vk_eq_tsum, hIm]
  simp only [x, l, ite_true, Bool.false_eq_true, ite_false]
  ring

/-- **Corollary 72 (b)** of v209, without the non-vanishing for `k ≤ 5`.

[formalises: v209 Corollary 72 (b, without the non-vanishing of u for k ≤ 5)]

Scope: for every `k`, `τ` in the upper half-plane; block I is `u_{α,β} = uK k α b`
(`β = 2b + 1`, `0 ≤ α ≤ p − 1`), block II is `𝔳_{j,l} = vK k i t` (`j = 2i + 1`, `l = 2t + 1`),
the `K₀`-series of Zwegers' `Φ` of `MockTheta.LemmaP237e`. (1) A combination of block I equal to
a combination of block II on the upper half-plane is `0` there. (2) If `u_{α,β}(−1/τ)` is a
combination of block I, then `u_{α,β} = 0`. Not formalised: "no `u_{α,β}` vanishes for
`k ≤ 5`" (verified numerically in the text). -/
theorem n55_corollary72_b :
    (∀ a b : Fin (2 * k + 2) × Fin k → ℂ,
      (∀ τ : ℂ, 0 < τ.im → ∑ p, a p * uK k p.1 p.2 τ = ∑ p, b p * vK k p.1 p.2 τ) →
      ∀ τ : ℂ, 0 < τ.im → ∑ p, a p * uK k p.1 p.2 τ = 0) ∧
    (∀ (α : Fin (2 * k + 2)) (b : Fin k), (∃ a : Fin (2 * k + 2) × Fin k → ℂ,
      ∀ τ : ℂ, 0 < τ.im → uK k α b (-1 / τ) = ∑ p, a p * uK k p.1 p.2 τ) →
      ∀ τ : ℂ, 0 < τ.im → uK k α b τ = 0) := by
  have part1 : ∀ a b : Fin (2 * k + 2) × Fin k → ℂ,
      (∀ τ : ℂ, 0 < τ.im → ∑ p, a p * uK k p.1 p.2 τ = ∑ p, b p * vK k p.1 p.2 τ) →
      ∀ τ : ℂ, 0 < τ.im → ∑ p, a p * uK k p.1 p.2 τ = 0 := by
    intro a b h τ hτ
    obtain ⟨c, z, hc, hz, hU⟩ := n55_blockI_series a hτ
    obtain ⟨d, y, hd, hy, hV⟩ := n55_blockII_series b hτ
    have hzy : ∀ i j, z i ≠ y j := fun i j hij ↦ by
      obtain ⟨w, hw⟩ := hz i
      obtain ⟨m, hm⟩ := hy j
      omega
    have key := tsum_freq_eq_zero_of_disjoint (n55_L_pos k) hc hd z y hzy (fun u ↦ by
      rw [← hU, ← hV]; exact h _ (by simpa using hτ)) τ.re
    have hτe : τ = (τ.re : ℂ) + I * τ.im := by
      apply Complex.ext <;> simp
    rw [hτe, hU, key]
  refine ⟨part1, fun α b ⟨a, ha⟩ τ hτ ↦ ?_⟩
  set σ : ℂ := -1 / τ
  have hσ : 0 < σ.im := by simp only [σ]; rw [im_neg_inv]; have := hτ; positivity
  have hτσ : τ = -1 / σ := by
    have h0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
    simp only [σ]; field_simp
  have h1 := part1 a (fun p ↦ Cmat k (α, b) p) (fun τ' hτ' ↦ by
    rw [← ha τ' hτ', theorem219_a τ' hτ' α b, Fintype.sum_prod_type]) σ hσ
  rw [hτσ, ha σ hσ, h1]

end MockTheta.N55
