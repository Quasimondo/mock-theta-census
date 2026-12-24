module

public import MockTheta.N32HolCone
import Mathlib.Tactic

/-!
# The holomorphic difference `Δ` of v247 Theorem 269 as a `q`-series

With `L̂`, `R̂` of `QSeries.Indefinite.ShadowCancel` (the completed left- and right-hand sides of
v247 Theorem 269, times `θ₄`) and `L`, `R` their holomorphic parts:

* `n32_th3_nat`, `n32_th4_nat`: `θ₃(τ) = Σ_n n25_θ3c(n)qⁿ`, `θ₄(τ) = Σ_n n25_θ4c(n)qⁿ`;
* `n32_delta_phi`: `L̂_φ − R̂_φ = L_φ − R_φ = q^{1/10}·Σ_k (c₃(2k) − (θ₄·cone10φ)(k))·q^k`,
  `c₃ = θ₃·Σ_n n25_cone5(5n + 1)qⁿ` (Cauchy products `n25_conv`);
* `n32_delta_psi`: `L̂_ψ − R̂_ψ = q^{−1/10}·Σ_k (c₃′(2k) − (θ₄·cone10ψ)(k))·q^k`,
  `c₃′ = θ₃·Σ_n n25_cone5(5n − 1)qⁿ`.

So `Δ_φ = L̂_φ − R̂_φ`, the difference of two real-analytic functions that transform like modular
forms of weight `3/2` (Zwegers), is holomorphic on `ℍ` with an explicit `q`-expansion. (By
v245 Lemma P332 and `θ₃θ₄ = θ₄(q²)²` one expects `c₃(2k) = (θ₄·a_φ)(k)` with
`a_φ = θ₄φ₁₀,even` (`n25_faφ`); that step, the modularity of `Δ` and the valence argument
showing `Δ = 0` are not formalised here.)
-/

@[expose] public section

noncomputable section

open Complex Real Finset QSeries.Indefinite MockTheta.N25

namespace MockTheta.N32

/-! ### Polynomially bounded coefficients -/

lemma n32_norm_qpow (τ : ℂ) (n : ℕ) :
    ‖cexp (2 * π * I * τ * (n : ℂ))‖ = rexp (-2 * π * τ.im) ^ n := by
  rw [Complex.norm_exp, ← Real.exp_nat_mul]
  congr 1
  simp; ring

/-- `Σ_n ‖a(n)qⁿ‖ < ∞` for `|a(n)| ≤ K(n + 1)^d`. -/
lemma n32_summable_poly (a : ℕ → ℂ) (K : ℝ) (d : ℕ) (ha : ∀ n, ‖a n‖ ≤ K * (n + 1 : ℝ) ^ d)
    (τ : ℂ) (hτ : 0 < τ.im) : Summable fun n ↦ ‖a n * cexp (2 * π * I * τ * (n : ℂ))‖ := by
  set r := rexp (-2 * π * τ.im)
  have hr0 : 0 < r := exp_pos _
  have hr1 : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr0.le]; exact Real.exp_lt_one_iff.2 (by nlinarith [pi_pos])
  have hs : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ d * r ^ (n + 1) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ d * r ^ n) 1).2
      (summable_pow_mul_geometric_of_norm_lt_one d hr1)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((hs.mul_left (K / r)))
  rw [norm_mul, n32_norm_qpow]
  have hK : 0 ≤ K := le_trans (norm_nonneg _) ((ha 0).trans_eq (by simp))
  calc ‖a n‖ * r ^ n ≤ K * (n + 1 : ℝ) ^ d * r ^ n :=
        mul_le_mul_of_nonneg_right (ha n) (pow_nonneg hr0.le _)
    _ = K / r * (((n + 1 : ℕ) : ℝ) ^ d * r ^ (n + 1)) := by
        rw [pow_succ, Nat.cast_add, Nat.cast_one]
        have : r ≠ 0 := hr0.ne'
        calc K * (n + 1 : ℝ) ^ d * r ^ n = K * (n + 1 : ℝ) ^ d * r ^ n * (r / r) := by
              rw [div_self this, mul_one]
          _ = _ := by ring

lemma n32_abs_sum_sign_le {s : Finset (ℤ × ℤ)} (f : ℤ × ℤ → ℤ)
    (hf : ∀ p ∈ s, |f p| ≤ 1) : |∑ p ∈ s, f p| ≤ s.card := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ p ∈ s, |f p| ≤ ∑ _p ∈ s, (1 : ℤ) := Finset.sum_le_sum hf
    _ = s.card := by simp

lemma n32_abs_sign_chi (y : ℤ) (c : ℤ) (hc : |c| ≤ 1) : |(-1 : ℤ) ^ y.natAbs * c| ≤ 1 := by
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hc

lemma n32_card_box (A B : ℕ) (P : ℤ × ℤ → Prop) [DecidablePred P] :
    (((Icc (1 : ℤ) A) ×ˢ (Icc (-(B : ℤ)) B)).filter P).card ≤ A * (2 * B + 1) := by
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
  have e1 : ((A : ℤ) + 1 - 1).toNat = A := by omega
  have e2 : ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 := by omega
  rw [e1, e2]

/-- `|n25_cone5 M| ≤ 5M(2M + 1)`. -/
lemma n32_cone5_bound (M : ℕ) : |n25_cone5 M| ≤ 5 * M * (2 * M + 1) := by
  have h := n32_abs_sum_sign_le (s := n25_coneSet M) (fun p ↦ (-1 : ℤ) ^ (p.1 / 5).natAbs)
    (fun p _ ↦ by simp)
  have h2 := n32_card_box (5 * M) M (fun p : ℤ × ℤ ↦
    p.1 ^ 2 - 5 * p.2 ^ 2 = 4 * (M : ℤ) ∧ |5 * p.2| < p.1)
  simp only [n25_cone5]
  refine h.trans ?_
  have : (n25_coneSet M).card ≤ 5 * M * (2 * M + 1) := by
    simpa [n25_coneSet] using h2
  exact_mod_cast this

lemma n32_chi_le {χ : ℤ → ℤ} (hχ : ∀ x, χ x = 1 ∨ χ x = -1 ∨ χ x = 0) (x : ℤ) : |χ x| ≤ 1 := by
  rcases hχ x with h | h | h <;> rw [h] <;> norm_num

/-- `|Σ_{n25_cone10Set T} (−1)^y χ(x)| ≤ 10T(6T + 1)` for `T ≥ 0`. -/
lemma n32_cone10_bound {χ : ℤ → ℤ} (hχ : ∀ x, χ x = 1 ∨ χ x = -1 ∨ χ x = 0) (T : ℕ) :
    |∑ p ∈ n25_cone10Set T, (-1 : ℤ) ^ p.2.natAbs * χ p.1| ≤ 10 * T * (6 * T + 1) := by
  have h := n32_abs_sum_sign_le (s := n25_cone10Set T) (fun p ↦ (-1 : ℤ) ^ p.2.natAbs * χ p.1)
    (fun p _ ↦ n32_abs_sign_chi _ _ (n32_chi_le hχ _))
  refine h.trans ?_
  have h2 := n32_card_box (10 * T) (3 * T) (fun p : ℤ × ℤ ↦
    p.1 ^ 2 - 10 * p.2 ^ 2 = (T : ℤ) ∧ |10 * p.2| < 3 * p.1)
  have : (n25_cone10Set T).card ≤ 10 * T * (6 * T + 1) := by
    have e : n25_cone10Set (T : ℤ) = ((Icc (1 : ℤ) ((10 * T : ℕ) : ℤ)) ×ˢ
        (Icc (-((3 * T : ℕ) : ℤ)) ((3 * T : ℕ) : ℤ))).filter (fun p : ℤ × ℤ ↦
          p.1 ^ 2 - 10 * p.2 ^ 2 = (T : ℤ) ∧ |10 * p.2| < 3 * p.1) := by
      simp only [n25_cone10Set]; push_cast; rfl
    rw [e]; refine h2.trans ?_; nlinarith
  exact_mod_cast this

/-! ### `θ₃`, `θ₄` as `q`-series -/

/-- `Σ_{k∈ℤ} w(k) q^{k²} = Σ_n a(n) qⁿ`, `a(0) = w(0)`, `a(r²) = 2w(r)`, for even `w`. -/
lemma n32_theta_nat (w : ℤ → ℂ) (hw : ∀ k, w (-k) = w k) (τ : ℂ)
    (hs : Summable fun k : ℤ ↦ w k * cexp (2 * π * I * τ * (k : ℂ) ^ 2)) :
    ∑' k : ℤ, w k * cexp (2 * π * I * τ * (k : ℂ) ^ 2) =
      ∑' n : ℕ, (if n = 0 then w 0 else if IsSquare n then 2 * w (n.sqrt : ℤ) else 0) *
        cexp (2 * π * I * τ * (n : ℂ)) := by
  set f : ℤ → ℂ := fun k ↦ w k * cexp (2 * π * I * τ * (k : ℂ) ^ 2)
  set a : ℕ → ℂ := fun n ↦ (if n = 0 then w 0 else if IsSquare n then 2 * w (n.sqrt : ℤ) else 0) *
    cexp (2 * π * I * τ * (n : ℂ))
  have hpos : Summable fun n : ℕ ↦ f (n + 1) :=
    (summable_nat_add_iff 1).2 (hs.comp_injective Nat.cast_injective)
  have hneg : Summable fun n : ℕ ↦ f (-(n + 1 : ℕ)) :=
    hs.comp_injective (fun m n h ↦ by simpa using h)
  have hnat : Summable fun n : ℕ ↦ f n := hs.comp_injective Nat.cast_injective
  have e1 : ∑' k : ℤ, f k = f 0 + 2 * ∑' n : ℕ, f (n + 1) := by
    rw [tsum_of_nat_of_neg_add_one hnat (by simpa using hneg), hnat.tsum_eq_zero_add]
    have : ∀ n : ℕ, f (-(n + 1 : ℤ)) = f (n + 1) := fun n ↦ by
      simp only [f, hw]; push_cast; ring_nf
    simp only [this]
    push_cast
    ring
  -- the injection `m ↦ (m + 1)²`
  have hi : Function.Injective fun m : ℕ ↦ (m + 1) ^ 2 := by
    intro m n h
    have := Nat.pow_left_injective (by norm_num : 2 ≠ 0) h
    simpa using this
  have e2 : ∑' n : ℕ, a (n + 1) = ∑' m : ℕ, 2 * f (m + 1) := by
    have hsupp : Function.support (fun n : ℕ ↦ a (n + 1)) ⊆
        Set.range fun m : ℕ ↦ (m + 1) ^ 2 - 1 := by
      intro n hn
      simp only [Function.mem_support, a, Nat.add_one_ne_zero, ↓reduceIte, ne_eq] at hn
      by_contra hc
      apply hn
      rw [if_neg, zero_mul]
      rintro ⟨r, hr⟩
      apply hc
      refine ⟨r - 1, ?_⟩
      have : 1 ≤ r := by
        rcases Nat.eq_zero_or_pos r with h | h
        · subst h; omega
        · exact h
      simp only
      rw [Nat.sub_add_cancel this, sq, ← hr]; omega
    have hi' : Function.Injective fun m : ℕ ↦ (m + 1) ^ 2 - 1 := by
      intro m n h
      simp only at h
      have h1 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      have h2 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      exact hi (show (m + 1) ^ 2 = (n + 1) ^ 2 by omega)
    rw [← hi'.tsum_eq hsupp]
    refine tsum_congr fun m ↦ ?_
    have h1 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    simp only [a, f]
    rw [Nat.sub_add_cancel h1, if_neg (by positivity), if_pos ⟨m + 1, sq _⟩,
      show (m + 1) ^ 2 = (m + 1) * (m + 1) by ring, Nat.sqrt_eq]
    push_cast
    ring_nf
  have ha : Summable a := by
    have h2 : Summable fun n : ℕ ↦ a (n + 1) := by
      have hsupp : Function.support (fun n : ℕ ↦ a (n + 1)) ⊆
          Set.range fun m : ℕ ↦ (m + 1) ^ 2 - 1 := by
        intro n hn
        simp only [Function.mem_support, a, Nat.add_one_ne_zero, ↓reduceIte, ne_eq] at hn
        by_contra hc
        apply hn
        rw [if_neg, zero_mul]
        rintro ⟨r, hr⟩
        apply hc
        refine ⟨r - 1, ?_⟩
        have : 1 ≤ r := by
          rcases Nat.eq_zero_or_pos r with h | h
          · subst h; omega
          · exact h
        simp only
        rw [Nat.sub_add_cancel this, sq, ← hr]; omega
      have hi' : Function.Injective fun m : ℕ ↦ (m + 1) ^ 2 - 1 := by
        intro m n h
        simp only at h
        have h1 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
        have h2 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
        exact hi (show (m + 1) ^ 2 = (n + 1) ^ 2 by omega)
      refine (hi'.summable_iff (fun n hn ↦ ?_)).1 ?_
      · by_contra hc; exact hn (hsupp hc)
      · refine (hpos.mul_left 2).congr fun m ↦ ?_
        have h1 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
        simp only [Function.comp_apply, a, f]
        rw [Nat.sub_add_cancel h1, if_neg (by positivity), if_pos ⟨m + 1, sq _⟩,
          show (m + 1) ^ 2 = (m + 1) * (m + 1) by ring, Nat.sqrt_eq]
        push_cast
        ring_nf
    exact (summable_nat_add_iff 1).1 h2
  rw [e1, ha.tsum_eq_zero_add, e2, tsum_mul_left]
  simp [a, f]

/-- `θ₃(τ) = Σ_n n25_θ3c(n) qⁿ`. -/
theorem n32_th3_nat (τ : ℂ) (hτ : 0 < τ.im) :
    th3 τ = ∑' n : ℕ, (n25_θ3c n : ℂ) * cexp (2 * π * I * τ * (n : ℂ)) := by
  have hs : Summable fun k : ℤ ↦ (1 : ℂ) * cexp (2 * π * I * τ * (k : ℂ) ^ 2) :=
    ((summable_norm_th3Term τ hτ).of_norm).congr fun k ↦ by simp [th3Term]
  have h := n32_theta_nat (fun _ ↦ 1) (fun _ ↦ rfl) τ hs
  simp only [one_mul] at h
  rw [th3, show (fun k ↦ th3Term τ k) = fun k : ℤ ↦ cexp (2 * π * I * τ * (k : ℂ) ^ 2) from rfl, h]
  refine tsum_congr fun n ↦ ?_
  simp only [n25_θ3c]
  split_ifs <;> push_cast <;> ring

/-- `θ₄(τ) = Σ_n n25_θ4c(n) qⁿ`. -/
theorem n32_th4_nat (τ : ℂ) (hτ : 0 < τ.im) :
    th4 τ = ∑' n : ℕ, (n25_θ4c n : ℂ) * cexp (2 * π * I * τ * (n : ℂ)) := by
  have hw : ∀ k : ℤ, (-1 : ℂ) ^ (-k) = (-1) ^ k := neg_one_zpow_neg
  have h := n32_theta_nat (fun k ↦ (-1 : ℂ) ^ k) hw τ (summable_th4Term τ hτ)
  rw [th4]
  refine h.trans (tsum_congr fun n ↦ ?_)
  simp only [n25_θ4c]
  split_ifs <;> push_cast <;> simp

/-! ### Cauchy products -/

/-- Polynomially bounded integer coefficients. -/
def n32_PolyBd (a : ℕ → ℤ) : Prop := ∃ K : ℝ, ∃ d : ℕ, ∀ n, |(a n : ℝ)| ≤ K * (n + 1 : ℝ) ^ d

lemma n32_summable_of_polyBd {a : ℕ → ℤ} (ha : n32_PolyBd a) (τ : ℂ) (hτ : 0 < τ.im) :
    Summable fun n ↦ ‖(a n : ℂ) * cexp (2 * π * I * τ * (n : ℂ))‖ := by
  obtain ⟨K, d, h⟩ := ha
  exact n32_summable_poly (fun n ↦ (a n : ℂ)) K d (fun n ↦ by rw [Complex.norm_intCast]; exact h n)
    τ hτ

/-- `(Σ a(n)qⁿ)(Σ b(n)qⁿ) = Σ (a ⋆ b)(n)qⁿ`, the right-hand side converging absolutely. -/
lemma n32_cauchy {a b : ℕ → ℤ} (ha : n32_PolyBd a) (hb : n32_PolyBd b) (τ : ℂ) (hτ : 0 < τ.im) :
    Summable (fun n ↦ ‖(n25_conv a b n : ℂ) * cexp (2 * π * I * τ * (n : ℂ))‖) ∧
    (∑' n : ℕ, (a n : ℂ) * cexp (2 * π * I * τ * (n : ℂ))) *
        (∑' n : ℕ, (b n : ℂ) * cexp (2 * π * I * τ * (n : ℂ))) =
      ∑' n : ℕ, (n25_conv a b n : ℂ) * cexp (2 * π * I * τ * (n : ℂ)) := by
  have hf := n32_summable_of_polyBd ha τ hτ
  have hg := n32_summable_of_polyBd hb τ hτ
  have e : ∀ n : ℕ, ∑ k ∈ range (n + 1), (a k : ℂ) * cexp (2 * π * I * τ * (k : ℂ)) *
      ((b (n - k) : ℂ) * cexp (2 * π * I * τ * ((n - k : ℕ) : ℂ))) =
      (n25_conv a b n : ℂ) * cexp (2 * π * I * τ * (n : ℂ)) := by
    intro n
    rw [n25_conv]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have : cexp (2 * π * I * τ * (n : ℂ)) = cexp (2 * π * I * τ * (k : ℂ)) *
        cexp (2 * π * I * τ * ((n - k : ℕ) : ℂ)) := by
      rw [← Complex.exp_add, Nat.cast_sub hk']; ring_nf
    rw [this]; ring
  refine ⟨?_, ?_⟩
  · exact (summable_norm_sum_mul_range_of_summable_norm hf hg).congr fun n ↦ by rw [e n]
  · rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf hg]
    exact tsum_congr e

lemma n32_polyBd_θ3c : n32_PolyBd n25_θ3c :=
  ⟨2, 0, fun n ↦ by simp only [n25_θ3c]; split_ifs <;> norm_num⟩

lemma n32_polyBd_θ4c : n32_PolyBd n25_θ4c := by
  refine ⟨2, 0, fun n ↦ ?_⟩
  simp only [n25_θ4c]
  split_ifs
  · norm_num
  · push_cast
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow]; norm_num
  · norm_num

lemma n32_cone5_le {M n : ℕ} (h : M ≤ 5 * (n + 1)) :
    |(n25_cone5 M : ℝ)| ≤ 275 * (n + 1 : ℝ) ^ 2 := by
  have h1 : |(n25_cone5 M : ℝ)| ≤ 5 * (M : ℝ) * (2 * M + 1) := by
    exact_mod_cast n32_cone5_bound M
  have h2 : (M : ℝ) ≤ 5 * (n + 1) := by exact_mod_cast h
  have h3 : (0 : ℝ) ≤ M := M.cast_nonneg
  have h4 : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith

lemma n32_polyBd_cone5_phi : n32_PolyBd fun n ↦ n25_cone5 (5 * n + 1) :=
  ⟨275, 2, fun n ↦ n32_cone5_le (by omega)⟩

lemma n32_polyBd_cone5_psi : n32_PolyBd fun n ↦ n25_cone5 (5 * n - 1) :=
  ⟨275, 2, fun n ↦ n32_cone5_le (by omega)⟩

lemma n32_cone10_le {χ : ℤ → ℤ} (hχ : ∀ x, χ x = 1 ∨ χ x = -1 ∨ χ x = 0) {T n : ℕ}
    (h : T ≤ 11 * (n + 1)) :
    |((∑ p ∈ n25_cone10Set T, (-1 : ℤ) ^ p.2.natAbs * χ p.1 : ℤ) : ℝ)| ≤
      7370 * (n + 1 : ℝ) ^ 2 := by
  have h1 : |((∑ p ∈ n25_cone10Set T, (-1 : ℤ) ^ p.2.natAbs * χ p.1 : ℤ) : ℝ)| ≤
      10 * (T : ℝ) * (6 * T + 1) := by
    exact_mod_cast n32_cone10_bound hχ T
  have h2 : (T : ℝ) ≤ 11 * (n + 1) := by exact_mod_cast h
  have h3 : (0 : ℝ) ≤ T := T.cast_nonneg
  have h4 : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith

lemma n32_fχφ_vals (x : ℤ) : n25_fχφ x = 1 ∨ n25_fχφ x = -1 ∨ n25_fχφ x = 0 := by
  simp only [n25_fχφ]; split_ifs <;> simp

lemma n32_fχψ_vals (x : ℤ) : n25_fχψ x = 1 ∨ n25_fχψ x = -1 ∨ n25_fχψ x = 0 := by
  simp only [n25_fχψ]; split_ifs <;> simp

lemma n32_polyBd_cone10φ : n32_PolyBd n25_cone10φ := by
  refine ⟨7370, 2, fun n ↦ ?_⟩
  have h := n32_cone10_le n32_fχφ_vals (T := 10 * n + 1) (n := n) (by omega)
  simp only [n25_cone10φ]
  exact_mod_cast h

lemma n32_polyBd_cone10ψ : n32_PolyBd n25_cone10ψ := by
  refine ⟨7370, 2, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : n25_cone10ψ 0 = 0 := by
      simp only [n25_cone10ψ]
      apply Finset.sum_eq_zero
      intro p hp
      simp [n25_cone10Set] at hp
    rw [this]; simp
  · have h := n32_cone10_le n32_fχψ_vals (T := 10 * n - 1) (n := n) (by omega)
    have e : ((10 * n - 1 : ℕ) : ℤ) = 10 * (n : ℤ) - 1 := by omega
    rw [e] at h
    simp only [n25_cone10ψ]
    exact_mod_cast h

/-! ### The even part -/

lemma n32_exp_half_shift (τ : ℂ) (n : ℕ) :
    cexp (2 * π * I * ((τ + 1) / 2) * (n : ℂ)) =
      (-1 : ℂ) ^ n * cexp (2 * π * I * (τ / 2) * (n : ℂ)) := by
  have : 2 * π * I * ((τ + 1) / 2) * (n : ℂ) = n * (π * I) + 2 * π * I * (τ / 2) * (n : ℂ) := by
    ring
  rw [this, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

/-- `½(F(τ/2) + e(−ε/10)F((τ+1)/2)) = q^{ε/10}·Σ_k c(2k)q^k` for
`F(τ) = q^{ε/5}·Σ_n c(n)qⁿ`. -/
lemma n32_even_part (c : ℕ → ℂ) (ε : ℤ) (F : ℂ → ℂ)
    (hF : ∀ τ : ℂ, 0 < τ.im → F τ = cexp (2 * π * I * τ * ε / 5) *
      ∑' n : ℕ, c n * cexp (2 * π * I * τ * (n : ℂ)))
    (hs : ∀ τ : ℂ, 0 < τ.im → Summable fun n : ℕ ↦ ‖c n * cexp (2 * π * I * τ * (n : ℂ))‖)
    (τ : ℂ) (hτ : 0 < τ.im) :
    (F (τ / 2) + cexp (-(2 * π * I * (ε : ℂ) / 10)) * F ((τ + 1) / 2)) / 2 =
      cexp (2 * π * I * τ * ε / 10) * ∑' k : ℕ, c (2 * k) * cexp (2 * π * I * τ * (k : ℂ)) := by
  have h1 : 0 < (τ / 2).im := by simp; linarith
  have h2 : 0 < ((τ + 1) / 2).im := by simp; linarith
  rw [hF _ h1, hF _ h2]
  set x : ℕ → ℂ := fun n ↦ c n * cexp (2 * π * I * (τ / 2) * (n : ℂ))
  have hx := hs _ h1
  have e2 : ∀ n, c n * cexp (2 * π * I * ((τ + 1) / 2) * (n : ℂ)) = (-1 : ℂ) ^ n * x n := by
    intro n; simp only [x]; rw [n32_exp_half_shift]; ring
  have epre : cexp (-(2 * π * I * (ε : ℂ) / 10)) * cexp (2 * π * I * ((τ + 1) / 2) * ε / 5) =
      cexp (2 * π * I * (τ / 2) * ε / 5) := by
    rw [← Complex.exp_add]; congr 1; ring
  have epre2 : cexp (2 * π * I * (τ / 2) * ε / 5) = cexp (2 * π * I * τ * ε / 10) := by
    congr 1; ring
  simp only [e2]
  rw [← mul_assoc, epre, epre2, ← mul_add, mul_div_assoc]
  congr 1
  have hx' : Summable fun n ↦ (-1 : ℂ) ^ n * x n :=
    Summable.of_norm ((hs _ h1).congr fun n ↦ by simp [x])
  set g : ℕ → ℂ := fun n ↦ x n + (-1 : ℂ) ^ n * x n
  have hg : Summable g := hx.of_norm.add hx'
  have hge : Summable fun k ↦ g (2 * k) :=
    hg.comp_injective (fun a b hab ↦ by simpa using hab)
  have hgo : Summable fun k ↦ g (2 * k + 1) :=
    hg.comp_injective (fun a b hab ↦ by simpa using hab)
  have ego : ∀ k, g (2 * k + 1) = 0 := fun k ↦ by
    simp only [g, pow_succ, pow_mul]; ring
  have ege : ∀ k, g (2 * k) = 2 * (c (2 * k) * cexp (2 * π * I * τ * (k : ℂ))) := fun k ↦ by
    simp only [g, x, pow_mul, neg_one_sq, one_pow]; push_cast; ring_nf
  rw [← hx.of_norm.tsum_add hx', ← tsum_even_add_odd hge hgo]
  simp only [ego, ege, tsum_zero, add_zero, tsum_mul_left]
  ring

/-! ### `Δ` -/

lemma n32_delta_gen (c d : ℕ → ℤ) (ε : ℤ) (L R τ : ℂ) (hτ : 0 < τ.im)
    (hsc : ∀ τ : ℂ, 0 < τ.im → Summable fun n : ℕ ↦ ‖(c n : ℂ) * cexp (2 * π * I * τ * (n : ℂ))‖)
    (hsd : Summable fun n : ℕ ↦ ‖(d n : ℂ) * cexp (2 * π * I * τ * (n : ℂ))‖)
    (hL : L = cexp (2 * π * I * τ * ε / 10) *
      ∑' k : ℕ, (c (2 * k) : ℂ) * cexp (2 * π * I * τ * (k : ℂ)))
    (hR : R = cexp (2 * π * I * τ * ε / 10) *
      ∑' k : ℕ, (d k : ℂ) * cexp (2 * π * I * τ * (k : ℂ))) :
    L - R = cexp (2 * π * I * τ * ε / 10) *
      ∑' k : ℕ, ((c (2 * k) - d k : ℤ) : ℂ) * cexp (2 * π * I * τ * (k : ℂ)) := by
  have h1 : 0 < (τ / 2).im := by simp; linarith
  have hc : Summable fun k : ℕ ↦ (c (2 * k) : ℂ) * cexp (2 * π * I * τ * (k : ℂ)) := by
    refine Summable.of_norm (((hsc _ h1).comp_injective
      (fun a b hab ↦ by simpa using hab : Function.Injective fun k : ℕ ↦ 2 * k)).congr
      fun k ↦ ?_)
    simp only [Function.comp_apply]
    push_cast; ring_nf
  rw [hL, hR, ← mul_sub, ← hc.tsum_sub hsd.of_norm]
  congr 1
  refine tsum_congr fun k ↦ ?_
  push_cast; ring

/-- **`Δ_φ` as a `q`-series**: `L̂_φ − R̂_φ = q^{1/10}·Σ_k (c₃(2k) − (θ₄·cone10φ)(k))·q^k`
with `c₃ = θ₃·Σ_n n25_cone5(5n + 1)qⁿ`. -/
theorem n32_delta_phi (τ : ℂ) (hτ : 0 < τ.im) :
    Lhat 2 1 τ - Rhat 1 τ = cexp (2 * π * I * τ / 10) * ∑' k : ℕ,
      ((n25_conv n25_θ3c (fun n ↦ n25_cone5 (5 * n + 1)) (2 * k) -
        n25_conv n25_θ4c n25_cone10φ k : ℤ) : ℂ) * cexp (2 * π * I * τ * (k : ℂ)) := by
  have hc := fun τ (hτ : 0 < τ.im) ↦ n32_cauchy n32_polyBd_θ3c n32_polyBd_cone5_phi τ hτ
  have hd := n32_cauchy n32_polyBd_θ4c n32_polyBd_cone10φ τ hτ
  have hF : ∀ τ : ℂ, 0 < τ.im → Uhol 2 τ = cexp (2 * π * I * τ * ((1 : ℤ) : ℂ) / 5) *
      ∑' n : ℕ, (n25_conv n25_θ3c (fun n ↦ n25_cone5 (5 * n + 1)) n : ℂ) *
        cexp (2 * π * I * τ * (n : ℂ)) := by
    intro τ hτ
    rw [Uhol, n32_th3_nat τ hτ, n32_Th5hol_phi τ hτ, ← (hc τ hτ).2]
    push_cast
    ring_nf
  have hL := n32_even_part _ 1 (Uhol 2) hF (fun τ hτ ↦ (hc τ hτ).1) τ hτ
  rw [shadow_cancel_phi τ hτ]
  have h := n32_delta_gen _ _ 1 (Lhol 2 1 τ) (Rhol 1 τ) τ hτ (fun τ hτ ↦ (hc τ hτ).1) hd.1 hL
    (by rw [Rhol, n32_th4_nat τ hτ, n32_F10hol_phi τ hτ, ← hd.2]; push_cast; ring_nf)
  rw [h]
  push_cast
  ring_nf

/-- **`Δ_ψ` as a `q`-series**: `L̂_ψ − R̂_ψ = q^{−1/10}·Σ_k (c₃′(2k) − (θ₄·cone10ψ)(k))·q^k`
with `c₃′ = θ₃·Σ_n n25_cone5(5n − 1)qⁿ`. -/
theorem n32_delta_psi (τ : ℂ) (hτ : 0 < τ.im) :
    Lhat 4 (-1) τ - Rhat (-3) τ = cexp (-(2 * π * I * τ / 10)) * ∑' k : ℕ,
      ((n25_conv n25_θ3c (fun n ↦ n25_cone5 (5 * n - 1)) (2 * k) -
        n25_conv n25_θ4c n25_cone10ψ k : ℤ) : ℂ) * cexp (2 * π * I * τ * (k : ℂ)) := by
  have hc := fun τ (hτ : 0 < τ.im) ↦ n32_cauchy n32_polyBd_θ3c n32_polyBd_cone5_psi τ hτ
  have hd := n32_cauchy n32_polyBd_θ4c n32_polyBd_cone10ψ τ hτ
  have hF : ∀ τ : ℂ, 0 < τ.im → Uhol 4 τ = cexp (2 * π * I * τ * ((-1 : ℤ) : ℂ) / 5) *
      ∑' n : ℕ, (n25_conv n25_θ3c (fun n ↦ n25_cone5 (5 * n - 1)) n : ℂ) *
        cexp (2 * π * I * τ * (n : ℂ)) := by
    intro τ hτ
    rw [Uhol, n32_th3_nat τ hτ, n32_Th5hol_psi τ hτ, ← (hc τ hτ).2]
    push_cast
    ring_nf
  have hL := n32_even_part _ (-1) (Uhol 4) hF (fun τ hτ ↦ (hc τ hτ).1) τ hτ
  rw [shadow_cancel_psi τ hτ]
  have h := n32_delta_gen _ _ (-1) (Lhol 4 (-1) τ) (Rhol (-3) τ) τ hτ (fun τ hτ ↦ (hc τ hτ).1)
    hd.1 hL (by rw [Rhol, n32_th4_nat τ hτ, n32_F10hol_psi τ hτ, ← hd.2]; push_cast; ring_nf)
  rw [h]
  push_cast
  ring_nf

end MockTheta.N32
