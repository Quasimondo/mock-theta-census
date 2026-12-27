module

public import MockTheta.N77W1EM2
import Mathlib.Tactic

/-!
# Square completion: Andrews's double sums as quadrant sums of `F` (v283 §1)

With `q = e^{−s}`, `h = √s`, `n = a + b + r`, `j = a − b` (`r ∈ {0, 1}`) and
`α(r, δ) = (r + δ + 1/6)/2`, `β(r, δ) = (r + δ − 1/6)/2`:
`5(n + δ)² − 3(j + 1/6)² = 2((a + α)² + 8(a + α)(b + β) + (b + β)²)` (`n77_w1_quad`), so

* `n77_w1_sq`: `Σ_{n≥0}Σ_{|j|≤n}(−1)^{n+j}(e^{−s(5(n+δ₁)²−3(j+1/6)²)} + e^{−s(5(n+δ₂)²−3(j+1/6)²)})`
  `= Σ_{r<2}(−1)^r(S(α(r, δ₁), β(r, δ₁); h) + S(α(r, δ₂), β(r, δ₂); h))` for `δ₁, δ₂ ≥ 1/6`
  (the reindexing `(r, b, a) ↦ (a + b + r, a − b)` is a bijection onto `{|j| ≤ n}`).
-/

@[expose] public section

open Complex Set Filter Topology Finset
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

/-- `α(r, δ) = (r + δ + 1/6)/2`. -/
def n77_w1_al (r : ℕ) (δ : ℝ) : ℝ := (r + δ + 1 / 6) / 2

/-- `β(r, δ) = (r + δ − 1/6)/2`. -/
def n77_w1_be (r : ℕ) (δ : ℝ) : ℝ := (r + δ - 1 / 6) / 2

lemma n77_w1_quad (a b r : ℕ) (δ : ℝ) :
    5 * (((a + b + r : ℕ) : ℝ) + δ) ^ 2 - 3 * ((((a : ℤ) - b : ℤ) : ℝ) + 1 / 6) ^ 2 =
      2 * ((a + n77_w1_al r δ) ^ 2 + 8 * (a + n77_w1_al r δ) * (b + n77_w1_be r δ) +
        (b + n77_w1_be r δ) ^ 2) := by
  unfold n77_w1_al n77_w1_be; push_cast; ring

lemma n77_w1_F_real {h s : ℝ} (hs : h ^ 2 = s) (x y : ℝ) :
    n77_w1_F ((h * x : ℝ) : ℂ) ((h * y : ℝ) : ℂ) =
      cexp ((-(2 * s * (x ^ 2 + 8 * x * y + y ^ 2)) : ℝ) : ℂ) := by
  unfold n77_w1_F; rw [← hs]; push_cast; congr 1; ring

lemma n77_w1_F_real_le {h s : ℝ} (hs : h ^ 2 = s) (hs0 : 0 < s) {x y : ℝ} (a b : ℕ)
    (hx : (a : ℝ) ≤ x) (hy : (b : ℝ) ≤ y) :
    ‖n77_w1_F ((h * x : ℝ) : ℂ) ((h * y : ℝ) : ℂ)‖ ≤
      Real.exp (-(2 * s)) ^ b * Real.exp (-(2 * s)) ^ a := by
  rw [n77_w1_F_real hs, Complex.norm_exp_ofReal, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
    ← Real.exp_add]
  apply Real.exp_le_exp.2
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have ha2 : (a : ℝ) ≤ (a : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ a := by exact_mod_cast h0
      nlinarith
  have hb2 : (b : ℝ) ≤ (b : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ b := by exact_mod_cast h0
      nlinarith
  nlinarith [mul_nonneg (ha.trans hx) (hb.trans hy), mul_le_mul hx hx ha (ha.trans hx),
    mul_le_mul hy hy hb (hb.trans hy)]

/-- Summability of `F(h(a + α), h(b + β))` over `(b, a)`. -/
lemma n77_w1_F_summable {h s : ℝ} (hs : h ^ 2 = s) (hs0 : 0 < s) {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) : Summable fun p : ℕ × ℕ ↦
      n77_w1_F ((h * (p.2 + α) : ℝ) : ℂ) ((h * (p.1 + β) : ℝ) : ℂ) := by
  have hq : Real.exp (-(2 * s)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hg := summable_geometric_of_lt_one (Real.exp_pos (-(2 * s))).le hq
  have hsum : Summable fun p : ℕ × ℕ ↦ Real.exp (-(2 * s)) ^ p.1 * Real.exp (-(2 * s)) ^ p.2 :=
    hg.mul_of_nonneg hg (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  exact Summable.of_norm_bounded hsum fun p ↦
    n77_w1_F_real_le hs hs0 p.2 p.1 (by linarith) (by linarith)

lemma n77_w1_neg_one_zpow (a b r : ℕ) :
    (-1 : ℂ) ^ ((((a + b + r : ℕ) : ℤ)) + ((a : ℤ) - b)) = (-1) ^ r := by
  rw [show (((a + b + r : ℕ) : ℤ)) + ((a : ℤ) - b) = ((2 * a + r : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, pow_add, pow_mul]
  norm_num

/-- **Square completion**: Andrews-type double sums as signed quadrant sums of `F`. -/
theorem n77_w1_sq {s h : ℝ} (hs0 : 0 < s) (hs : h ^ 2 = s) {δ₁ δ₂ : ℝ} (h1 : 1 / 6 ≤ δ₁)
    (h2 : 1 / 6 ≤ δ₂) :
    ∑' n : ℕ, ∑ j ∈ Icc (-(n : ℤ)) n, (-1 : ℂ) ^ ((n : ℤ) + j) *
      (cexp ((-(s * (5 * ((n : ℝ) + δ₁) ^ 2 - 3 * ((j : ℝ) + 1 / 6) ^ 2)) : ℝ) : ℂ) +
        cexp ((-(s * (5 * ((n : ℝ) + δ₂) ^ 2 - 3 * ((j : ℝ) + 1 / 6) ^ 2)) : ℝ) : ℂ)) =
    ∑ r ∈ range 2, (-1 : ℂ) ^ r *
      (n77_w1_S (n77_w1_al r δ₁) (n77_w1_be r δ₁) h +
        n77_w1_S (n77_w1_al r δ₂) (n77_w1_be r δ₂) h) := by
  set E : ℝ → ℕ → ℤ → ℂ := fun δ n j ↦
    cexp ((-(s * (5 * ((n : ℝ) + δ) ^ 2 - 3 * ((j : ℝ) + 1 / 6) ^ 2)) : ℝ) : ℂ)
  set T : ℕ × ℤ → ℂ := fun p ↦
    if |p.2| ≤ p.1 then (-1 : ℂ) ^ ((p.1 : ℤ) + p.2) * (E δ₁ p.1 p.2 + E δ₂ p.1 p.2) else 0
  set g : Fin 2 × ℕ × ℕ → ℕ × ℤ := fun x ↦ (x.2.2 + x.2.1 + x.1, (x.2.2 : ℤ) - x.2.1)
  set Fq : ℕ → ℝ → ℕ × ℕ → ℂ := fun r δ p ↦
    n77_w1_F ((h * (p.2 + n77_w1_al r δ) : ℝ) : ℂ) ((h * (p.1 + n77_w1_be r δ) : ℝ) : ℂ)
  set U : Fin 2 × ℕ × ℕ → ℂ := fun x ↦ (-1 : ℂ) ^ (x.1 : ℕ) * (Fq x.1 δ₁ x.2 + Fq x.1 δ₂ x.2)
  have hg : Function.Injective g := by
    rintro ⟨r, b, a⟩ ⟨r', b', a'⟩ hx
    simp only [g, Prod.mk.injEq] at hx
    obtain ⟨e1, e2⟩ := hx
    have hr := r.isLt; have hr' := r'.isLt
    have : (r : ℕ) = r' ∧ b = b' ∧ a = a' := by omega
    obtain ⟨h1, h2, h3⟩ := this
    simp only [Prod.mk.injEq]; exact ⟨Fin.ext h1, h2, h3⟩
  have hsupp : Function.support T ⊆ Set.range g := by
    rintro ⟨n, j⟩ hT
    have hj : |j| ≤ n := by
      by_contra hc; exact hT (by simp only [T]; rw [if_neg hc])
    rw [abs_le] at hj
    set u := (n + j).toNat
    set v := (n - j).toNat
    have hu : (u : ℤ) = n + j := Int.toNat_of_nonneg (by omega)
    have hv : (v : ℤ) = n - j := Int.toNat_of_nonneg (by omega)
    refine ⟨(⟨u % 2, Nat.mod_lt _ (by norm_num)⟩, (v - u % 2) / 2, (u - u % 2) / 2), ?_⟩
    simp only [g, Prod.mk.injEq]
    constructor <;> omega
  have hcomp : ∀ x, T (g x) = U x := by
    rintro ⟨r, b, a⟩
    simp only [T, g, U, Fq]
    rw [if_pos (by rw [abs_le]; push_cast; constructor <;> linarith [r.isLt]),
      n77_w1_neg_one_zpow]
    congr 2
    · simp only [E]
      rw [n77_w1_F_real hs, n77_w1_quad]; congr 3; ring
    · simp only [E]
      rw [n77_w1_F_real hs, n77_w1_quad]; congr 3; ring
  have hal : ∀ (r : ℕ) δ, 1 / 6 ≤ δ → 0 ≤ n77_w1_al r δ := fun r δ hδ ↦ by
    unfold n77_w1_al; positivity
  have hbe : ∀ (r : ℕ) δ, 1 / 6 ≤ δ → 0 ≤ n77_w1_be r δ := fun r δ hδ ↦ by
    unfold n77_w1_be; have : (0 : ℝ) ≤ r := Nat.cast_nonneg r; linarith
  have hFs : ∀ (r : ℕ) δ, 1 / 6 ≤ δ → Summable (Fq r δ) := fun r δ hδ ↦
    n77_w1_F_summable hs hs0 (hal r δ hδ) (hbe r δ hδ)
  have hUs : Summable U := by
    have hq : Real.exp (-(2 * s)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have hg0 := summable_geometric_of_lt_one (Real.exp_pos (-(2 * s))).le hq
    have hsum : Summable fun p : ℕ × ℕ ↦
        Real.exp (-(2 * s)) ^ p.1 * Real.exp (-(2 * s)) ^ p.2 :=
      hg0.mul_of_nonneg hg0 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    have hF2 : Summable fun _ : Fin 2 ↦ (2 : ℝ) :=
      summable_of_ne_finset_zero (s := Finset.univ) (by simp)
    have hb := hF2.mul_of_nonneg hsum (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    refine Summable.of_norm_bounded hb fun x ↦ ?_
    simp only [U, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have b1 := n77_w1_F_real_le hs hs0 x.2.2 x.2.1 (x := x.2.2 + n77_w1_al x.1 δ₁)
      (y := x.2.1 + n77_w1_be x.1 δ₁) (by linarith [hal x.1 δ₁ h1]) (by linarith [hbe x.1 δ₁ h1])
    have b2 := n77_w1_F_real_le hs hs0 x.2.2 x.2.1 (x := x.2.2 + n77_w1_al x.1 δ₂)
      (y := x.2.1 + n77_w1_be x.1 δ₂) (by linarith [hal x.1 δ₂ h2]) (by linarith [hbe x.1 δ₂ h2])
    calc ‖Fq x.1 δ₁ x.2 + Fq x.1 δ₂ x.2‖ ≤ ‖Fq x.1 δ₁ x.2‖ + ‖Fq x.1 δ₂ x.2‖ := norm_add_le _ _
      _ ≤ _ := by simp only [Fq]; linarith
  have hT0 : ∀ x ∉ Set.range g, T x = 0 := fun x hx ↦ by
    by_contra hc; exact hx (hsupp hc)
  have hTs : Summable T := (hg.summable_iff hT0).1 (by
    have : T ∘ g = U := funext hcomp
    rw [this]; exact hUs)
  have hrow : ∀ n : ℕ, ∑' j : ℤ, T (n, j) = ∑ j ∈ Icc (-(n : ℤ)) n, (-1 : ℂ) ^ ((n : ℤ) + j) *
      (E δ₁ n j + E δ₂ n j) := fun n ↦ by
    rw [tsum_eq_sum (s := Icc (-(n : ℤ)) n)]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      simp only [T]; rw [if_pos (abs_le.2 hj)]
    · intro j hj
      rw [Finset.mem_Icc, ← abs_le] at hj
      simp only [T]; rw [if_neg hj]
  have hL : ∑' n : ℕ, ∑ j ∈ Icc (-(n : ℤ)) n, (-1 : ℂ) ^ ((n : ℤ) + j) *
      (E δ₁ n j + E δ₂ n j) = ∑' x, U x := by
    simp_rw [← hrow]
    rw [← hTs.tsum_prod, ← hg.tsum_eq (by intro x hx; by_contra hc; exact hx (hT0 x hc))]
    exact tsum_congr hcomp
  have hR : ∀ (r : ℕ) δ, 1 / 6 ≤ δ → ∑' p, Fq r δ p =
      n77_w1_S (n77_w1_al r δ) (n77_w1_be r δ) h := fun r δ hδ ↦ by
    rw [(hFs r δ hδ).tsum_prod]; rfl
  show ∑' n : ℕ, ∑ j ∈ Icc (-(n : ℤ)) n, (-1 : ℂ) ^ ((n : ℤ) + j) *
      (E δ₁ n j + E δ₂ n j) = _
  rw [hL, hUs.tsum_prod, tsum_fintype, Fin.sum_univ_two, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [U]
  rw [tsum_mul_left, tsum_mul_left, (hFs _ δ₁ h1).tsum_add (hFs _ δ₂ h2),
    (hFs _ δ₁ h1).tsum_add (hFs _ δ₂ h2), hR _ _ h1, hR _ _ h2, hR _ _ h1, hR _ _ h2]
  simp

end MockTheta.N77
