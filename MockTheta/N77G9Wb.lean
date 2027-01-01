module

public import MockTheta.N77G9G
public import MockTheta.N77G9NSide
import Mathlib.Tactic

/-!
# The factors `W(y; r)` near a root of unity

Let `ξᵐ = 1`, `|ξ| = 1`, `q = e^{−t}ξ`, `|y| ≤ R < 1`. At `q = ξ` the factor
`w(r) = W(ξ, y; r) = ∏_{i=1}^{r}(1 − y/ξⁱ)/(y; ξ)_{r+1}` has period `m`, satisfies
`w(m − 1 − r) = w(r)` and `((1 − R)/(1 + R))ᵐ ≤ |w(r)|` (`n77_g9_wper`, `n77_g9_wrefl`,
`n77_g9_wlow`). For `t > 0`, `|W(q, y; r)| ≤ C e^{t(r(r+1)/2 + Kr)}` with `K = Rm/(1 − R)`
(`n77_g9_Wq_le`; the numerator factors are compared with the conjugate Pochhammer symbol, which
is compared block by block with `(y; q)_{r+1}`), and the quotients `W(q, y; r)/w(r)` vary slowly
(`n77_g9_ratio`).
-/

@[expose] public section

open Finset Complex
open scoped QTheory

noncomputable section

namespace MockTheta.N77

/-- Products over a period of a periodic sequence of nonzero numbers do not depend on the
start. -/
lemma n77_g9_per_shift_prod {P : ℕ} {a : ℕ → ℂ} (ha : ∀ i, a (i + P) = a i)
    (hne : ∀ i, a i ≠ 0) (n : ℕ) : ∏ j ∈ range P, a (n + j) = ∏ j ∈ range P, a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← ih]
    have e1 := prod_range_succ (fun j ↦ a (n + j)) P
    have e2 := prod_range_succ' (fun j ↦ a (n + j)) P
    simp only [add_zero] at e2
    rw [ha n] at e1
    have : ∏ j ∈ range P, a (n + 1 + j) = ∏ j ∈ range P, a (n + (j + 1)) :=
      prod_congr rfl fun j _ ↦ by rw [add_assoc, add_comm 1 j]
    rw [this]
    exact mul_left_cancel₀ (hne n) (by rw [mul_comm, ← e2, e1, mul_comm])

lemma n77_g9_one_sub_ne_of {z : ℂ} (hz : ‖z‖ < 1) : (1 : ℂ) - z ≠ 0 := by
  intro h
  have : z = 1 := by linear_combination -h
  rw [this, norm_one] at hz
  exact lt_irrefl _ hz

lemma n77_g9_norm_one_sub_ge {z : ℂ} : 1 - ‖z‖ ≤ ‖(1 : ℂ) - z‖ := by
  have := norm_sub_norm_le (1 : ℂ) z
  rwa [norm_one] at this

lemma n77_g9_norm_one_sub_le {z : ℂ} : ‖(1 : ℂ) - z‖ ≤ 1 + ‖z‖ := by
  have := norm_sub_le (1 : ℂ) z
  rwa [norm_one] at this

section root

variable {m : ℕ} {ξ : ℂ}

lemma n77_g9_xi_ne (hξ1 : ‖ξ‖ = 1) : ξ ≠ 0 := by
  intro h; rw [h, norm_zero] at hξ1; exact zero_ne_one hξ1

lemma n77_g9_inv_pow (hξ : ξ ^ m = 1) (hξ1 : ‖ξ‖ = 1) {i : ℕ} (hi : i < m) :
    (ξ ^ (i + 1))⁻¹ = ξ ^ (m - 1 - i) := by
  have h : ξ ^ (m - 1 - i) * ξ ^ (i + 1) = 1 := by
    rw [← pow_add, show m - 1 - i + (i + 1) = m by omega, hξ]
  exact (eq_inv_of_mul_eq_one_left h).symm

/-- The numerator `N(a) = ∏_{i<a}(1 − y/ξ^{i+1})` at `q = ξ`. -/
def n77_g9_N (ξ y : ℂ) (a : ℕ) : ℂ := ∏ i ∈ range a, (1 - y / ξ ^ (i + 1))

/-- `Q = ∏_{j<m}(1 − yξʲ)`. -/
def n77_g9_Q (m : ℕ) (ξ y : ℂ) : ℂ := ∏ j ∈ range m, (1 - y * ξ ^ j)

lemma n77_g9_Wxi_eq (ξ y : ℂ) (r : ℕ) :
    n77_g9_W ξ y r = n77_g9_N ξ y r / ∏ i ∈ range (r + 1), (1 - y * ξ ^ i) := by
  rfl

/-- `N(a) ∏_{i≤b}(1 − yξⁱ) = Q` if `a + b + 1 = m`. -/
lemma n77_g9_ND (hξ : ξ ^ m = 1) (hξ1 : ‖ξ‖ = 1) (y : ℂ) {a b : ℕ} (hab : a + b + 1 = m) :
    n77_g9_N ξ y a * ∏ i ∈ range (b + 1), (1 - y * ξ ^ i) = n77_g9_Q m ξ y := by
  rw [n77_g9_Q, ← hab, show a + b + 1 = (b + 1) + a by ring,
    prod_range_add (fun j ↦ 1 - y * ξ ^ j) (b + 1) a, mul_comm]
  congr 1
  rw [n77_g9_N, ← prod_range_reflect (fun x ↦ 1 - y * ξ ^ (b + 1 + x)) a]
  refine prod_congr rfl fun j hj ↦ ?_
  have hj' := mem_range.mp hj
  rw [div_eq_mul_inv, n77_g9_inv_pow hξ hξ1 (by omega : j < m)]
  congr 3
  omega

lemma n77_g9_Q_ne (hξ1 : ‖ξ‖ = 1) {y : ℂ} (hy : ‖y‖ < 1) : n77_g9_Q m ξ y ≠ 0 := by
  rw [n77_g9_Q]
  refine prod_ne_zero_iff.mpr fun j _ ↦ n77_g9_one_sub_ne_of ?_
  rw [norm_mul, norm_pow, hξ1, one_pow, mul_one]; exact hy

lemma n77_g9_D_ne (hξ1 : ‖ξ‖ = 1) {y : ℂ} (hy : ‖y‖ < 1) (b : ℕ) :
    ∏ i ∈ range b, (1 - y * ξ ^ i) ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun j _ ↦ n77_g9_one_sub_ne_of ?_
  rw [norm_mul, norm_pow, hξ1, one_pow, mul_one]; exact hy

/-- **Reflection**: `w(a) = w(b)` if `a + b + 1 = m`. -/
lemma n77_g9_wrefl (hξ : ξ ^ m = 1) (hξ1 : ‖ξ‖ = 1) {y : ℂ} (hy : ‖y‖ < 1) {a b : ℕ}
    (hab : a + b + 1 = m) : n77_g9_W ξ y a = n77_g9_W ξ y b := by
  rw [n77_g9_Wxi_eq, n77_g9_Wxi_eq, div_eq_div_iff (n77_g9_D_ne hξ1 hy _)
    (n77_g9_D_ne hξ1 hy _), n77_g9_ND hξ hξ1 y hab,
    n77_g9_ND hξ hξ1 y (by omega : b + a + 1 = m)]

/-- **Reflection for `W₃`**: `w₃(a) = w₃(b)` if `a + b + 2 = m`. -/
lemma n77_g9_w3refl (hξ : ξ ^ m = 1) (hξ1 : ‖ξ‖ = 1) {y : ℂ} (hy : ‖y‖ < 1) {a b : ℕ}
    (hab : a + b + 2 = m) : n77_g9_W3 ξ y a = n77_g9_W3 ξ y b := by
  have e : ∀ r, n77_g9_W3 ξ y r = n77_g9_N ξ y (r + 1) / ∏ i ∈ range (r + 1), (1 - y * ξ ^ i) :=
    fun r ↦ rfl
  rw [e, e, div_eq_div_iff (n77_g9_D_ne hξ1 hy _) (n77_g9_D_ne hξ1 hy _),
    n77_g9_ND hξ hξ1 y (by omega : a + 1 + b + 1 = m),
    n77_g9_ND hξ hξ1 y (by omega : b + 1 + a + 1 = m)]

lemma n77_g9_W3_eq (q y : ℂ) (r : ℕ) :
    n77_g9_W3 q y r = n77_g9_W q y r * (1 - y / q ^ (r + 1)) := by
  rw [n77_g9_W3, n77_g9_W, prod_range_succ]; ring

/-- The recursion `W(r + 1) = W(r)(1 − y/q^{r+1})/(1 − yq^{r+1})`. -/
lemma n77_g9_W_succ (q y : ℂ) (r : ℕ) :
    n77_g9_W q y (r + 1) = n77_g9_W q y r * ((1 - y / q ^ (r + 1)) / (1 - y * q ^ (r + 1))) := by
  rw [n77_g9_W, n77_g9_W, prod_range_succ, qPochhammer_succ' (n := r + 1)]
  rw [div_mul_div_comm]

lemma n77_g9_W3_succ (q y : ℂ) (r : ℕ) :
    n77_g9_W3 q y (r + 1) =
      n77_g9_W3 q y r * ((1 - y / q ^ (r + 2)) / (1 - y * q ^ (r + 1))) := by
  rw [n77_g9_W3, n77_g9_W3, prod_range_succ (n := r + 1), qPochhammer_succ' (n := r + 1)]
  rw [div_mul_div_comm]

/-- **Periodicity**: `w(r + m) = w(r)`. -/
lemma n77_g9_wper (hm : 0 < m) (hξ : ξ ^ m = 1) (hξ1 : ‖ξ‖ = 1) {y : ℂ} (hy : ‖y‖ < 1)
    (r : ℕ) : n77_g9_W ξ y (r + m) = n77_g9_W ξ y r := by
  have hξ0 := n77_g9_xi_ne hξ1
  set a : ℕ → ℂ := fun j ↦ 1 - y / ξ ^ j with ha
  set d : ℕ → ℂ := fun j ↦ 1 - y * ξ ^ j with hd
  have haper : ∀ i, a (i + m) = a i := fun i ↦ by simp only [ha, pow_add, hξ, mul_one]
  have hdper : ∀ i, d (i + m) = d i := fun i ↦ by simp only [hd, pow_add, hξ, mul_one]
  have hnorm : ∀ j, ‖y * ξ ^ j‖ < 1 := fun j ↦ by
    rw [norm_mul, norm_pow, hξ1, one_pow, mul_one]; exact hy
  have hane : ∀ i, a i ≠ 0 := fun i ↦ n77_g9_one_sub_ne_of (by
    rw [norm_div, norm_pow, hξ1, one_pow, div_one]; exact hy)
  have hdne : ∀ i, d i ≠ 0 := fun i ↦ n77_g9_one_sub_ne_of (hnorm i)
  -- the numerator block
  have hNblock : ∏ j ∈ range m, a (r + 1 + j) = n77_g9_Q m ξ y := by
    rw [n77_g9_per_shift_prod haper hane, ← n77_g9_per_shift_prod haper hane 1]
    have h1 : ∏ j ∈ range m, a (1 + j) = n77_g9_N ξ y (m - 1) * (1 - y) := by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [prod_range_succ, n77_g9_N, Nat.add_sub_cancel]
      simp only [ha]
      congr 1
      · exact prod_congr rfl fun j _ ↦ by rw [add_comm]
      · rw [add_comm, hξ, div_one]
    rw [h1, show (1 - y) = ∏ i ∈ range (0 + 1), (1 - y * ξ ^ i) by simp,
      n77_g9_ND hξ hξ1 y (by omega : m - 1 + 0 + 1 = m)]
  have hDblock : ∏ j ∈ range m, d (r + 1 + j) = n77_g9_Q m ξ y := by
    rw [n77_g9_per_shift_prod hdper hdne]; rfl
  rw [n77_g9_Wxi_eq, n77_g9_Wxi_eq, n77_g9_N, n77_g9_N, show r + m + 1 = (r + 1) + m by ring,
    prod_range_add, prod_range_add]
  have eN : ∏ x ∈ range m, (1 - y / ξ ^ (r + x + 1)) = ∏ j ∈ range m, a (r + 1 + j) :=
    prod_congr rfl fun j _ ↦ by simp only [ha]; ring_nf
  have eD : ∏ x ∈ range m, (1 - y * ξ ^ (r + 1 + x)) = ∏ j ∈ range m, d (r + 1 + j) := rfl
  rw [eN, eD, hNblock, hDblock]
  exact mul_div_mul_right _ _ (n77_g9_Q_ne hξ1 hy)

lemma n77_g9_wper_mul (hm : 0 < m) (hξ : ξ ^ m = 1) (hξ1 : ‖ξ‖ = 1) {y : ℂ} (hy : ‖y‖ < 1)
    (r c : ℕ) : n77_g9_W ξ y (r + m * c) = n77_g9_W ξ y r := by
  induction c with
  | zero => simp
  | succ c ih => rw [mul_add, mul_one, ← add_assoc, n77_g9_wper hm hξ hξ1 hy, ih]

/-- **Lower bound**: `((1 − R)/(1 + R))ᵐ ≤ |w(r)|`. -/
lemma n77_g9_wlow (hm : 0 < m) (hξ : ξ ^ m = 1) (hξ1 : ‖ξ‖ = 1) {y : ℂ} {R : ℝ}
    (hy : ‖y‖ ≤ R) (hR : R < 1) (r : ℕ) :
    ((1 - R) / (1 + R)) ^ m ≤ ‖n77_g9_W ξ y r‖ := by
  have hy1 : ‖y‖ < 1 := hy.trans_lt hR
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hy
  rw [← Nat.mod_add_div r m, n77_g9_wper_mul hm hξ hξ1 hy1]
  have hr : r % m < m := Nat.mod_lt _ hm
  set s := r % m
  rw [n77_g9_Wxi_eq, n77_g9_N, norm_div, norm_prod, norm_prod]
  have hN : (1 - R) ^ m ≤ ∏ i ∈ range s, ‖1 - y / ξ ^ (i + 1)‖ := by
    calc (1 - R) ^ m ≤ (1 - R) ^ s := pow_le_pow_of_le_one (by linarith) (by linarith) hr.le
      _ = ∏ _i ∈ range s, (1 - R) := by simp
      _ ≤ _ := prod_le_prod₀ (fun _ _ ↦ by linarith) fun i _ ↦ by
          refine le_trans ?_ n77_g9_norm_one_sub_ge
          rw [norm_div, norm_pow, hξ1, one_pow, div_one]; linarith
  have hD : ∏ i ∈ range (s + 1), ‖1 - y * ξ ^ i‖ ≤ (1 + R) ^ m := by
    calc ∏ i ∈ range (s + 1), ‖1 - y * ξ ^ i‖ ≤ ∏ _i ∈ range (s + 1), (1 + R) :=
          prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ by
            refine n77_g9_norm_one_sub_le.trans ?_
            rw [norm_mul, norm_pow, hξ1, one_pow, mul_one]; linarith
      _ = (1 + R) ^ (s + 1) := by simp
      _ ≤ (1 + R) ^ m := pow_le_pow_right₀ (by linarith) hr
  have hDpos : 0 < ∏ i ∈ range (s + 1), ‖1 - y * ξ ^ i‖ := by
    rw [← norm_prod]; exact norm_pos_iff.mpr (n77_g9_D_ne hξ1 hy1 _)
  rw [div_pow, div_le_div_iff₀ (by positivity) hDpos]
  exact mul_le_mul hN hD hDpos.le (prod_nonneg fun _ _ ↦ norm_nonneg _)

/-- **Upper bound** on a period: `|w(r)| ≤ ((1 + R)/(1 − R))ᵐ` for `r < m`. -/
lemma n77_g9_wup (hξ1 : ‖ξ‖ = 1) {y : ℂ} {R : ℝ} (hy : ‖y‖ ≤ R) (hR : R < 1) {r : ℕ}
    (hr : r < m) : ‖n77_g9_W ξ y r‖ ≤ ((1 + R) / (1 - R)) ^ m := by
  have hy1 : ‖y‖ < 1 := hy.trans_lt hR
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hy
  rw [n77_g9_Wxi_eq, n77_g9_N, norm_div, norm_prod, norm_prod]
  have hN : ∏ i ∈ range r, ‖1 - y / ξ ^ (i + 1)‖ ≤ (1 + R) ^ m := by
    calc ∏ i ∈ range r, ‖1 - y / ξ ^ (i + 1)‖ ≤ ∏ _i ∈ range r, (1 + R) :=
          prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ by
            refine n77_g9_norm_one_sub_le.trans ?_
            rw [norm_div, norm_pow, hξ1, one_pow, div_one]; linarith
      _ = (1 + R) ^ r := by simp
      _ ≤ (1 + R) ^ m := pow_le_pow_right₀ (by linarith) hr.le
  have hD : (1 - R) ^ m ≤ ∏ i ∈ range (r + 1), ‖1 - y * ξ ^ i‖ := by
    calc (1 - R) ^ m ≤ (1 - R) ^ (r + 1) := pow_le_pow_of_le_one (by linarith) (by linarith) hr
      _ = ∏ _i ∈ range (r + 1), (1 - R) := by simp
      _ ≤ _ := prod_le_prod₀ (fun _ _ ↦ by linarith) fun i _ ↦ by
          refine le_trans ?_ n77_g9_norm_one_sub_ge
          rw [norm_mul, norm_pow, hξ1, one_pow, mul_one]; linarith
  rw [div_pow]
  exact div_le_div₀ (by positivity) hN (by apply pow_pos; linarith) hD

end root

/-! ### The factors at `q = e^{−t}ξ` -/

/-- `|1 − a/s| ≤ |1 − as|/s` for `0 < s ≤ 1`, `|a| ≤ 1`. -/
lemma n77_g9_conj_ineq {a : ℂ} (ha : ‖a‖ ≤ 1) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ‖1 - a / (s : ℂ)‖ ≤ ‖1 - a * s‖ / s := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [le_div_iff₀ hs]
  have e : ‖1 - a / (s : ℂ)‖ * s = ‖(s : ℂ) - a‖ := by
    have h1 : (1 - a / (s : ℂ)) * (s : ℂ) = (s : ℂ) - a := by field_simp
    calc ‖1 - a / (s : ℂ)‖ * s = ‖1 - a / (s : ℂ)‖ * ‖(s : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hs.le]
      _ = ‖(s : ℂ) - a‖ := by rw [← norm_mul, h1]
  rw [e]
  have h2 : ‖(s : ℂ) - a‖ ^ 2 ≤ ‖1 - a * s‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    have ha2 : a.re * a.re + a.im * a.im ≤ 1 := by
      have := Complex.sq_norm a
      rw [Complex.normSq_apply] at this
      nlinarith [norm_nonneg a]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr ha2), hs.le]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

/-- `|ρⁿ − ρⁿ'| ≤ mt` for `ρ = e^{−t}`, `|n − n'| ≤ m`. -/
lemma n77_g9_rho_pow_diff {t : ℝ} (ht : 0 ≤ t) {n n' m : ℕ} (h1 : n ≤ n' + m)
    (h2 : n' ≤ n + m) : |Real.exp (-t) ^ n - Real.exp (-t) ^ n'| ≤ m * t := by
  have hρ0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have hρ1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1ρ : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
  have key : ∀ a b : ℕ, a ≤ b → b ≤ a + m →
      |Real.exp (-t) ^ a - Real.exp (-t) ^ b| ≤ m * t := by
    intro a b hab hba
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [pow_add]
    have hd : d ≤ m := by omega
    have hpa : Real.exp (-t) ^ a ≤ 1 := pow_le_one₀ hρ0 hρ1
    have hpd : Real.exp (-t) ^ d ≤ 1 := pow_le_one₀ hρ0 hρ1
    have hpa0 : 0 ≤ Real.exp (-t) ^ a := pow_nonneg hρ0 _
    rw [abs_of_nonneg (by nlinarith)]
    have := n77_g9_one_sub_pow_le hρ0 hρ1 d
    have : (d : ℝ) * (1 - Real.exp (-t)) ≤ m * t := by
      have : (d : ℝ) ≤ m := by exact_mod_cast hd
      have h0 : 0 ≤ 1 - Real.exp (-t) := by linarith
      nlinarith
    nlinarith
  rcases le_total n n' with h | h
  · exact key n n' h h2
  · rw [abs_sub_comm]; exact key n' n h h1

/-- The block involution `s ↦ (m − s) mod m`. -/
lemma n77_g9_sig_inv {m s : ℕ} (hs : s < m) : (m - (m - s) % m) % m = s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · simp
  · rw [Nat.mod_eq_of_lt (by omega : m - s < m), Nat.mod_eq_of_lt (by omega : m - (m - s) < m)]
    omega

lemma n77_g9_sig_lt {m s : ℕ} (hm : 0 < m) : (m - s) % m < m := Nat.mod_lt _ hm

lemma n77_g9_sig_add {m s : ℕ} (hs : s < m) : s + (m - s) % m = 0 ∨ s + (m - s) % m = m := by
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · left; simp
  · right; rw [Nat.mod_eq_of_lt (by omega : m - s < m)]; omega

/-- **The block lemma**: `∏_{n<r}|1 − (y/ξⁿ)ρⁿ| ≤ ((1+R)/(1−R))ᵐ e^{tKr} ∏_{n<r}|1 − yξⁿρⁿ|`
with `K = Rm/(1 − R)`. -/
lemma n77_g9_block {m : ℕ} (hm : 0 < m) {ξ : ℂ} (hξ : ξ ^ m = 1) (hξ1 : ‖ξ‖ = 1) {y : ℂ}
    {R : ℝ} (hy : ‖y‖ ≤ R) (hR : R < 1) {t : ℝ} (ht : 0 ≤ t) (r : ℕ) :
    ∏ n ∈ range r, ‖1 - y / ξ ^ n * ((Real.exp (-t) : ℝ) : ℂ) ^ n‖ ≤
      ((1 + R) / (1 - R)) ^ m * Real.exp (t * (R * m / (1 - R)) * r) *
        ∏ n ∈ range r, ‖1 - y * ξ ^ n * ((Real.exp (-t) : ℝ) : ℂ) ^ n‖ := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hy
  have h1R : 0 < 1 - R := by linarith
  set ρ := Real.exp (-t) with hρ
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  set A : ℕ → ℝ := fun n ↦ ‖1 - y / ξ ^ n * (ρ : ℂ) ^ n‖ with hA
  set D : ℕ → ℝ := fun n ↦ ‖1 - y * ξ ^ n * (ρ : ℂ) ^ n‖ with hD
  set ε := t * (R * m / (1 - R)) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hxn : ∀ n, ‖(ρ : ℂ) ^ n‖ ≤ 1 := fun n ↦ by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0]; exact pow_le_one₀ hρ0 hρ1
  have hA0 : ∀ n, 0 ≤ A n := fun n ↦ norm_nonneg _
  have hDlow : ∀ n, 1 - R ≤ D n := fun n ↦ by
    refine le_trans ?_ n77_g9_norm_one_sub_ge
    rw [norm_mul, norm_mul, norm_pow, hξ1, one_pow, mul_one]
    nlinarith [hxn n, norm_nonneg ((ρ : ℂ) ^ n)]
  have hAup : ∀ n, A n ≤ (1 + R) / (1 - R) * D n := fun n ↦ by
    have h1 : A n ≤ 1 + R := by
      refine n77_g9_norm_one_sub_le.trans ?_
      rw [norm_mul, norm_div, norm_pow, hξ1, one_pow, div_one]
      nlinarith [hxn n, norm_nonneg ((ρ : ℂ) ^ n)]
    calc A n ≤ 1 + R := h1
      _ = (1 + R) / (1 - R) * (1 - R) := by field_simp
      _ ≤ (1 + R) / (1 - R) * D n := by gcongr; exact hDlow n
  -- one factor in a block
  have hfac : ∀ B s, s < m → A (B * m + s) ≤ Real.exp ε * D (B * m + (m - s) % m) := by
    intro B s hs
    set s' := (m - s) % m
    have hs' : s' < m := n77_g9_sig_lt hm
    have hinv : y / ξ ^ (B * m + s) = y * ξ ^ (B * m + s') := by
      have h : ξ ^ (B * m + s) * ξ ^ (B * m + s') = 1 := by
        rw [← pow_add, show B * m + s + (B * m + s') = (2 * B) * m + (s + s') by ring, pow_add,
          mul_comm (2 * B), pow_mul, hξ, one_pow, one_mul]
        rcases n77_g9_sig_add hs with h0 | h0 <;> rw [h0]
        · simp
        · exact hξ
      rw [div_eq_mul_inv, ← eq_inv_of_mul_eq_one_right h]
    simp only [hA, hD]
    rw [hinv]
    set z := y * ξ ^ (B * m + s')
    have hz : ‖z‖ ≤ R := by rw [norm_mul, norm_pow, hξ1, one_pow, mul_one]; exact hy
    have hdiff : |ρ ^ (B * m + s) - ρ ^ (B * m + s')| ≤ m * t :=
      n77_g9_rho_pow_diff ht (by omega) (by omega)
    have h1 : ‖1 - z * (ρ : ℂ) ^ (B * m + s)‖ ≤ ‖1 - z * (ρ : ℂ) ^ (B * m + s')‖ + R * (m * t) := by
      have : (1 : ℂ) - z * (ρ : ℂ) ^ (B * m + s) = (1 - z * (ρ : ℂ) ^ (B * m + s')) +
          z * (((ρ ^ (B * m + s') - ρ ^ (B * m + s) : ℝ)) : ℂ) := by push_cast; ring
      rw [this]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact mul_le_mul hz hdiff (abs_nonneg _) hR0
    have hD' := hDlow (B * m + s')
    simp only [hD] at hD'
    have hmt : 0 ≤ R * (m * t) := by positivity
    calc ‖1 - z * (ρ : ℂ) ^ (B * m + s)‖ ≤ ‖1 - z * (ρ : ℂ) ^ (B * m + s')‖ + R * (m * t) := h1
      _ ≤ ‖1 - z * (ρ : ℂ) ^ (B * m + s')‖ * (1 + ε) := by
          rw [hε]
          have : R * (m * t) = (1 - R) * (t * (R * m / (1 - R))) := by field_simp
          rw [this]
          nlinarith [mul_le_mul_of_nonneg_right hD' hε0]
      _ ≤ ‖1 - z * (ρ : ℂ) ^ (B * m + s')‖ * Real.exp ε := by
          gcongr; linarith [Real.add_one_le_exp ε]
      _ = _ := by rw [mul_comm]
  -- a whole block
  have hblock : ∀ B, ∏ s ∈ range m, A (B * m + s) ≤
      Real.exp ε ^ m * ∏ s ∈ range m, D (B * m + s) := by
    intro B
    have hre : ∏ s ∈ range m, D (B * m + s) = ∏ s ∈ range m, D (B * m + (m - s) % m) := by
      refine prod_nbij' (fun s ↦ (m - s) % m) (fun s ↦ (m - s) % m) ?_ ?_ ?_ ?_ ?_
      · intro s _; exact mem_range.mpr (n77_g9_sig_lt hm)
      · intro s _; exact mem_range.mpr (n77_g9_sig_lt hm)
      · intro s hs; exact n77_g9_sig_inv (mem_range.mp hs)
      · intro s hs; exact n77_g9_sig_inv (mem_range.mp hs)
      · intro s hs; rw [n77_g9_sig_inv (mem_range.mp hs)]
    rw [hre, show Real.exp ε ^ m = ∏ _s ∈ range m, Real.exp ε by simp, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun s _ ↦ hA0 _) fun s hs ↦ hfac B s (mem_range.mp hs)
  have hfull : ∀ B,
      ∏ n ∈ range (B * m), A n ≤ Real.exp (ε * (B * m)) * ∏ n ∈ range (B * m), D n := by
    intro B
    induction B with
    | zero => simp
    | succ B ih =>
      rw [show (B + 1) * m = B * m + m by ring, prod_range_add, prod_range_add]
      have hD0 : 0 ≤ ∏ n ∈ range (B * m), D n := prod_nonneg fun n _ ↦ by linarith [hDlow n]
      calc (∏ n ∈ range (B * m), A n) * ∏ s ∈ range m, A (B * m + s)
          ≤ (Real.exp (ε * (B * m)) * ∏ n ∈ range (B * m), D n) *
            (Real.exp ε ^ m * ∏ s ∈ range m, D (B * m + s)) :=
            mul_le_mul ih (hblock B) (prod_nonneg fun _ _ ↦ hA0 _) (by positivity)
        _ = Real.exp (ε * ((B + 1 : ℕ) * m)) *
            ((∏ n ∈ range (B * m), D n) * ∏ s ∈ range m, D (B * m + s)) := by
            rw [← Real.exp_nat_mul]
            rw [show Real.exp (ε * ((B + 1 : ℕ) * m)) = Real.exp (ε * (B * m)) *
              Real.exp (m * ε) by rw [← Real.exp_add]; push_cast; ring_nf]
            ring
  -- the remainder
  set B := r / m
  set s₀ := r % m
  have hr : r = B * m + s₀ := by rw [mul_comm]; exact (Nat.div_add_mod r m).symm
  have hs₀ : s₀ < m := Nat.mod_lt _ hm
  have hc1 : 1 ≤ (1 + R) / (1 - R) := by rw [le_div_iff₀ h1R]; linarith
  have hrem : ∏ j ∈ range s₀, A (B * m + j) ≤
      ((1 + R) / (1 - R)) ^ m * ∏ j ∈ range s₀, D (B * m + j) := by
    calc ∏ j ∈ range s₀, A (B * m + j) ≤ ∏ j ∈ range s₀, ((1 + R) / (1 - R) * D (B * m + j)) :=
          prod_le_prod₀ (fun _ _ ↦ hA0 _) fun j _ ↦ hAup _
      _ = ((1 + R) / (1 - R)) ^ s₀ * ∏ j ∈ range s₀, D (B * m + j) := by
          rw [prod_mul_distrib, prod_const, card_range]
      _ ≤ ((1 + R) / (1 - R)) ^ m * ∏ j ∈ range s₀, D (B * m + j) := by
          gcongr
  change ∏ n ∈ range r, A n ≤ ((1 + R) / (1 - R)) ^ m * Real.exp (ε * r) * ∏ n ∈ range r, D n
  rw [hr, prod_range_add, prod_range_add]
  have hD1 : 0 ≤ ∏ n ∈ range (B * m), D n := prod_nonneg fun n _ ↦ by linarith [hDlow n]
  have hD2 : 0 ≤ ∏ j ∈ range s₀, D (B * m + j) :=
    prod_nonneg fun n _ ↦ by linarith [hDlow (B * m + n)]
  have hexp : Real.exp (ε * (B * m)) ≤ Real.exp (ε * ((B * m + s₀ : ℕ) : ℝ)) := by
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hε0)
    push_cast; linarith [(s₀.cast_nonneg : (0 : ℝ) ≤ s₀)]
  calc (∏ n ∈ range (B * m), A n) * ∏ j ∈ range s₀, A (B * m + j)
      ≤ (Real.exp (ε * (B * m)) * ∏ n ∈ range (B * m), D n) *
        (((1 + R) / (1 - R)) ^ m * ∏ j ∈ range s₀, D (B * m + j)) :=
        mul_le_mul (hfull B) hrem (prod_nonneg fun _ _ ↦ hA0 _) (by positivity)
    _ ≤ (Real.exp (ε * ((B * m + s₀ : ℕ) : ℝ)) * ∏ n ∈ range (B * m), D n) *
        (((1 + R) / (1 - R)) ^ m * ∏ j ∈ range s₀, D (B * m + j)) := by gcongr
    _ = _ := by ring

end MockTheta.N77
