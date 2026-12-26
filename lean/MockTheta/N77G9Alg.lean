module

public import MockTheta.N77G9Wb
import Mathlib.Tactic

/-!
# The root-of-unity coefficients of the Hecke sides of `F₁` and `F₃`

Let `ξ` be a primitive `m`-th root of unity. Then `ξ^{m(m−1)/2} = (−1)^{m+1}` (`n77_g9_L0`), and
the two-sided coefficients `c(ν) = (−1)^ν ξ^{−e(ν)}` (`e(ν) = ((2k+1)ν² + (2(k−ℓ)+1)ν)/2`) are
antiperiodic: `c(ν + m) = −c(ν)` (`n77_g9_cz_anti`). For an antiperiodic `c` the symmetric sums
`S(r) = Σ_{|ν|≤r} c(ν)` and `S₃(r) = Σ_{−r−1≤ν≤r} c(ν)` satisfy `S(r + m) = −S(r)`,
`S(a) = S(b)` for `a + b + 1 = m`, and the analogues for `S₃` with `a + b + 2 = m`. The signs
`d(r) = (−1)^r ξ^{A(r)}` and `d₃(r) = (−1)^r ξ^{A₃(r+1)}` are antiperiodic and
`d(a)(1 − ξ^{2a+1}) = −d(b)(1 − ξ^{2b+1})`, `d₃(a)(1 + ξ^{a+1}) = −d₃(b)(1 + ξ^{b+1})`.
-/

@[expose] public section

open Finset

noncomputable section

namespace MockTheta.N77

/-! ### Sums of antiperiodic sequences on `ℤ` -/

/-- A primitive of `c : ℤ → ℂ`: `Φ(n + 1) − Φ(n) = c(n)`, `Φ(0) = 0`. -/
def n77_g9_Phi (c : ℤ → ℂ) (n : ℤ) : ℂ :=
  ∑ i ∈ range n.toNat, c i - ∑ i ∈ range (-n).toNat, c (-1 - i)

lemma n77_g9_Phi_nat (c : ℤ → ℂ) (r : ℕ) : n77_g9_Phi c r = ∑ i ∈ range r, c i := by
  simp [n77_g9_Phi]

lemma n77_g9_Phi_neg (c : ℤ → ℂ) (r : ℕ) :
    n77_g9_Phi c (-(r : ℤ)) = -∑ i ∈ range r, c (-1 - i) := by
  simp only [n77_g9_Phi, neg_neg, Int.toNat_natCast]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · have : (-(r : ℤ)).toNat = 0 := by omega
    rw [this]; simp

lemma n77_g9_Phi_succ (c : ℤ → ℂ) (n : ℤ) : n77_g9_Phi c (n + 1) - n77_g9_Phi c n = c n := by
  rcases Int.eq_nat_or_neg n with ⟨j, rfl | rfl⟩
  · rw [show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by push_cast; ring, n77_g9_Phi_nat,
      n77_g9_Phi_nat, sum_range_succ]; ring
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [n77_g9_Phi]
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [show -((i + 1 : ℕ) : ℤ) + 1 = -(i : ℤ) by push_cast; ring, n77_g9_Phi_neg,
        n77_g9_Phi_neg, sum_range_succ]
      push_cast; ring_nf

/-- For antiperiodic `c`, `Φ(n + m) + Φ(n)` is constant. -/
lemma n77_g9_Phi_anti {c : ℤ → ℂ} {m : ℤ} (hc : ∀ ν, c (ν + m) = -c ν) (n : ℤ) :
    n77_g9_Phi c (n + m) + n77_g9_Phi c n = n77_g9_Phi c m + n77_g9_Phi c 0 := by
  set g : ℤ → ℂ := fun n ↦ n77_g9_Phi c (n + m) + n77_g9_Phi c n
  have hg : ∀ n, g (n + 1) = g n := fun n ↦ by
    have h1 := n77_g9_Phi_succ c (n + m)
    have h2 := n77_g9_Phi_succ c n
    simp only [g]
    rw [show n + 1 + m = n + m + 1 by ring]
    linear_combination h1 + h2 + hc n
  have : g n = g 0 := by
    induction n using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [hg, ih]
    | pred i ih => rw [← ih, ← hg (-(i : ℤ) - 1)]; ring_nf
  simpa [g] using this

/-- `S(r) = Σ_{|ν|≤r} c(ν)`. -/
def n77_g9_S (c : ℤ → ℂ) (r : ℕ) : ℂ := n77_g9_Phi c (r + 1) - n77_g9_Phi c (-(r : ℤ))

/-- `S₃(r) = Σ_{−r−1≤ν≤r} c(ν)`. -/
def n77_g9_S3 (c : ℤ → ℂ) (r : ℕ) : ℂ :=
  n77_g9_Phi c (r + 1) - n77_g9_Phi c (-((r : ℤ) + 1))

lemma n77_g9_S_eq (c : ℤ → ℂ) (r : ℕ) :
    n77_g9_S c r = ∑ i ∈ range (r + 1), c i + ∑ i ∈ range (r + 1), c (-(i : ℤ)) - c 0 := by
  rw [n77_g9_S, show ((r : ℤ) + 1) = ((r + 1 : ℕ) : ℤ) by push_cast; ring, n77_g9_Phi_nat,
    n77_g9_Phi_neg, sum_range_succ' (fun i : ℕ ↦ c (-(i : ℤ)))]
  have : ∀ i : ℕ, c (-1 - (i : ℤ)) = c (-((i + 1 : ℕ) : ℤ)) := fun i ↦ by push_cast; ring_nf
  simp only [this]
  push_cast
  ring_nf

lemma n77_g9_S3_eq (c : ℤ → ℂ) (r : ℕ) :
    n77_g9_S3 c r = ∑ i ∈ range (r + 1), (c i + c (-1 - (i : ℤ))) := by
  rw [n77_g9_S3, show ((r : ℤ) + 1) = ((r + 1 : ℕ) : ℤ) by push_cast; ring, n77_g9_Phi_nat,
    n77_g9_Phi_neg, sum_add_distrib]
  ring

section anti

variable {c : ℤ → ℂ} {m : ℕ} (hc : ∀ ν, c (ν + m) = -c ν)
include hc

lemma n77_g9_Phi_shift (n : ℤ) :
    n77_g9_Phi c (n + m) = (n77_g9_Phi c m + n77_g9_Phi c 0) - n77_g9_Phi c n := by
  have := n77_g9_Phi_anti hc n; linear_combination this

lemma n77_g9_S_shift (r : ℕ) : n77_g9_S c (r + m) = -n77_g9_S c r := by
  simp only [n77_g9_S]
  have h1 := n77_g9_Phi_shift hc ((r : ℤ) + 1)
  have h2 := n77_g9_Phi_shift hc (-((r + m : ℕ) : ℤ))
  rw [show -((r + m : ℕ) : ℤ) + m = -(r : ℤ) by push_cast; ring] at h2
  push_cast at h1 h2 ⊢
  ring_nf at h1 h2 ⊢
  linear_combination h1 - h2

lemma n77_g9_S_refl {a b : ℕ} (hab : a + b + 1 = m) : n77_g9_S c a = n77_g9_S c b := by
  simp only [n77_g9_S]
  have h1 := n77_g9_Phi_shift hc (-(b : ℤ))
  have h2 := n77_g9_Phi_shift hc (-(a : ℤ))
  have e1 : -(b : ℤ) + m = (a : ℤ) + 1 := by
    have : ((a + b + 1 : ℕ) : ℤ) = m := by exact_mod_cast hab
    push_cast at this; linarith
  have e2 : -(a : ℤ) + m = (b : ℤ) + 1 := by
    have : ((a + b + 1 : ℕ) : ℤ) = m := by exact_mod_cast hab
    push_cast at this; linarith
  rw [e1] at h1; rw [e2] at h2
  linear_combination h1 - h2

lemma n77_g9_S3_shift (r : ℕ) : n77_g9_S3 c (r + m) = -n77_g9_S3 c r := by
  simp only [n77_g9_S3]
  have h1 := n77_g9_Phi_shift hc ((r : ℤ) + 1)
  have h2 := n77_g9_Phi_shift hc (-(((r + m : ℕ) : ℤ) + 1))
  rw [show -(((r + m : ℕ) : ℤ) + 1) + m = -((r : ℤ) + 1) by push_cast; ring] at h2
  push_cast at h1 h2 ⊢
  ring_nf at h1 h2 ⊢
  linear_combination h1 - h2

lemma n77_g9_S3_refl {a b : ℕ} (hab : a + b + 2 = m) : n77_g9_S3 c a = n77_g9_S3 c b := by
  simp only [n77_g9_S3]
  have h1 := n77_g9_Phi_shift hc (-((b : ℤ) + 1))
  have h2 := n77_g9_Phi_shift hc (-((a : ℤ) + 1))
  have hm : ((a + b + 2 : ℕ) : ℤ) = m := by exact_mod_cast hab
  push_cast at hm
  rw [show -((b : ℤ) + 1) + m = (a : ℤ) + 1 by linarith] at h1
  rw [show -((a : ℤ) + 1) + m = (b : ℤ) + 1 by linarith] at h2
  linear_combination h1 - h2

lemma n77_g9_S3_last (hm : 0 < m) : n77_g9_S3 c (m - 1) = 0 := by
  simp only [n77_g9_S3]
  have h1 := n77_g9_Phi_shift hc 0
  have h2 := n77_g9_Phi_shift hc (-(m : ℤ))
  rw [show ((m - 1 : ℕ) : ℤ) + 1 = m by omega]
  rw [show -(m : ℤ) + m = 0 by ring] at h2
  rw [zero_add] at h1
  linear_combination h1 - h2

lemma n77_g9_anti_nat (ν : ℤ) (j : ℕ) : c (ν + m * j) = (-1) ^ j * c ν := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show ν + (m : ℤ) * ((j + 1 : ℕ) : ℤ) = (ν + m * j) + m by push_cast; ring, hc, ih]
    ring

end anti

/-! ### Roots of unity -/

/-- `ξ^{m(m−1)/2} = (−1)^{m+1}` for a primitive `m`-th root of unity. -/
lemma n77_g9_neg_one_sq (n : ℕ) : ((-1 : ℂ) ^ n) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]; simp

lemma n77_g9_neg_one_pow_odd (n j : ℕ) : ((-1 : ℂ) ^ n) ^ (2 * j + 1) = (-1) ^ n := by
  rw [pow_succ, pow_mul, n77_g9_neg_one_sq, one_pow, one_mul]

lemma n77_g9_L0 {m : ℕ} (hm : 0 < m) {ξ : ℂ} (hp : IsPrimitiveRoot ξ m) :
    ξ ^ m.choose 2 = (-1) ^ (m + 1) := by
  rcases Nat.even_or_odd m with ⟨j, hj⟩ | ⟨j, hj⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · omega
    have hξj : ξ ^ j = -1 := by
      have h2 : ξ ^ j * ξ ^ j = 1 := by rw [← pow_add, ← hj, hp.pow_eq_one]
      rcases mul_self_eq_one_iff.mp h2 with h | h
      · exact absurd h (hp.pow_ne_one_of_pos_of_lt hj0.ne' (by omega))
      · exact h
    have hc : m.choose 2 = j * (2 * j - 1) := by
      rw [Nat.choose_two_right, hj]
      have : (j + j) * (j + j - 1) = 2 * (j * (2 * j - 1)) := by
        rw [show j + j = 2 * j by ring]; ring_nf
      rw [this, Nat.mul_div_cancel_left _ two_pos]
    rw [hc, pow_mul, hξj, hj]
    have hodd : Odd (2 * j - 1) := ⟨j - 1, by omega⟩
    rw [hodd.neg_one_pow, show j + j + 1 = 2 * j + 1 by ring, pow_succ, pow_mul]
    simp
  · have hc : m.choose 2 = m * j := by
      rw [Nat.choose_two_right, hj]
      rw [show (2 * j + 1) * (2 * j + 1 - 1) = 2 * ((2 * j + 1) * j) by
          rw [Nat.add_sub_cancel]; ring,
        Nat.mul_div_cancel_left _ two_pos]
    rw [hc, pow_mul, hp.pow_eq_one, one_pow, hj, show 2 * j + 1 + 1 = 2 * (j + 1) by ring,
      pow_mul]
    simp

/-- The two-sided coefficients `c(ν) = (−1)^ν ξ^{−e(ν)}`. -/
def n77_g9_cz (k ℓ : ℕ) (ξ : ℂ) (ν : ℤ) : ℂ := (-1 : ℂ) ^ ν * (ξ ^ V105.eν k ℓ ν)⁻¹

lemma n77_g9_cz_pos {k ℓ : ℕ} (hℓ : ℓ ≤ k) (ξ : ℂ) (i : ℕ) :
    n77_g9_cz k ℓ ξ i = (-1) ^ i * (ξ ^ n77_v7_Ep k ℓ i)⁻¹ := by
  rw [n77_g9_cz, n77_v7_eν_pos hℓ, zpow_natCast, zpow_natCast]

lemma n77_g9_cz_neg (k ℓ : ℕ) (ξ : ℂ) (i : ℕ) :
    n77_g9_cz k ℓ ξ (-(i : ℤ)) = (-1) ^ i * (ξ ^ n77_v7_Em k ℓ i)⁻¹ := by
  rw [n77_g9_cz, n77_v7_eν_neg, zpow_natCast, zpow_neg, zpow_natCast]
  rw [show ((-1 : ℂ) ^ i)⁻¹ = (-1) ^ i by rw [← inv_pow, inv_neg_one]]

lemma n77_g9_cz_negsucc (k ℓ : ℕ) (ξ : ℂ) (i : ℕ) :
    n77_g9_cz k ℓ ξ (-1 - (i : ℤ)) = -((-1) ^ i * (ξ ^ n77_v7_Em k ℓ (i + 1))⁻¹) := by
  rw [show -1 - (i : ℤ) = -((i + 1 : ℕ) : ℤ) by push_cast; ring, n77_g9_cz_neg, pow_succ]
  ring

lemma n77_g9_cz_zero (k ℓ : ℕ) (ξ : ℂ) : n77_g9_cz k ℓ ξ 0 = 1 := by
  simp [n77_g9_cz, V105.eν]

/-- **Antiperiodicity** `c(ν + m) = −c(ν)`. -/
lemma n77_g9_cz_anti (k ℓ : ℕ) {m : ℕ} (hm0 : 0 < m) {ξ : ℂ} (hp : IsPrimitiveRoot ξ m)
    (ν : ℤ) : n77_g9_cz k ℓ ξ (ν + m) = -n77_g9_cz k ℓ ξ ν := by
  have hξ0 : ξ ≠ 0 := hp.ne_zero hm0.ne'
  have he : V105.eν k ℓ (ν + m) = V105.eν k ℓ ν + m * ((2 * k + 1) * ν - ℓ + (2 * k + 1)) +
      (2 * k + 1) * (m.choose 2 : ℕ) := by
    have h1 := V105.two_eν k ℓ (ν + m)
    have h2 := V105.two_eν k ℓ ν
    have h3 : (2 * (m.choose 2 : ℕ) : ℤ) = (m : ℤ) ^ 2 - m := by
      have := n77_v7_sq m; zify at this; linarith
    have : 2 * V105.eν k ℓ (ν + m) = 2 * (V105.eν k ℓ ν + m * ((2 * k + 1) * ν - ℓ + (2 * k + 1))
        + (2 * k + 1) * (m.choose 2 : ℕ)) := by
      linear_combination h1 - h2 - (2 * (k : ℤ) + 1) * h3
    linarith
  have hm : ξ ^ (m : ℤ) = 1 := by rw [zpow_natCast, hp.pow_eq_one]
  have hL : ξ ^ ((2 * k + 1) * (m.choose 2 : ℕ) : ℤ) = (-1) ^ (m + 1) := by
    rw [show (2 * (k : ℤ) + 1) * ((m.choose 2 : ℕ) : ℤ) = ((m.choose 2 * (2 * k + 1) : ℕ) : ℤ) by
      push_cast; ring, zpow_natCast, pow_mul, n77_g9_L0 hm0 hp, n77_g9_neg_one_pow_odd]
  rw [n77_g9_cz, n77_g9_cz, he, zpow_add₀ hξ0, zpow_add₀ hξ0, zpow_mul, hm, one_zpow, mul_one,
    hL, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast (-1 : ℂ) m]
  have hs : ((-1 : ℂ) ^ (m + 1))⁻¹ = (-1) ^ (m + 1) := by
    rw [← inv_pow, inv_neg_one]
  rw [mul_inv, hs, pow_succ]
  have := n77_g9_neg_one_sq m
  linear_combination (-((-1 : ℂ) ^ ν * (ξ ^ V105.eν k ℓ ν)⁻¹)) * this

/-! ### The signs `d` and `d₃` -/

/-- `ξ^{n + m j} = ξⁿ`. -/
lemma n77_g9_pow_add_mul {m : ℕ} {ξ : ℂ} (hξ : ξ ^ m = 1) (n j : ℕ) : ξ ^ (n + m * j) = ξ ^ n := by
  rw [pow_add, pow_mul, hξ, one_pow, mul_one]

lemma n77_g9_d_shift (k : ℕ) {m : ℕ} (hm0 : 0 < m) {ξ : ℂ} (hp : IsPrimitiveRoot ξ m) (r : ℕ) :
    (-1) ^ (r + m) * ξ ^ n77_v7_A k (r + m) = -((-1) ^ r * ξ ^ n77_v7_A k r) := by
  have he : n77_v7_A k (r + m) = (n77_v7_A k r + m.choose 2) +
      m * ((r + 1) + (k + 1) * (2 * r + m) + k) := by
    have h1 := n77_v7_sq (r + m + 1)
    have h2 := n77_v7_sq (r + 1)
    have h3 := n77_v7_sq m
    simp only [n77_v7_A]
    have : ((r + m + 1).choose 2 : ℚ) = (r + 1).choose 2 + m.choose 2 + m * (r + 1) := by
      have h1' : (2 * (r + m + 1).choose 2 + (r + m + 1) : ℚ) = (r + m + 1) ^ 2 := by
        exact_mod_cast h1
      have h2' : (2 * (r + 1).choose 2 + (r + 1) : ℚ) = (r + 1) ^ 2 := by exact_mod_cast h2
      have h3' : (2 * m.choose 2 + m : ℚ) = m ^ 2 := by exact_mod_cast h3
      linear_combination (h1' - h2' - h3') / 2
    have : ((r + m + 1).choose 2 : ℕ) = (r + 1).choose 2 + m.choose 2 + m * (r + 1) := by
      exact_mod_cast this
    rw [this]; ring
  rw [he, n77_g9_pow_add_mul hp.pow_eq_one, pow_add ξ, n77_g9_L0 hm0 hp, pow_add, pow_succ]
  have := n77_g9_neg_one_sq m
  linear_combination (-(-1 : ℂ) ^ r * ξ ^ n77_v7_A k r) * this

lemma n77_g9_d_refl (k : ℕ) {m : ℕ} {ξ : ℂ} (hp : IsPrimitiveRoot ξ m) {a b : ℕ}
    (hab : a + b + 1 = m) :
    (-1) ^ a * ξ ^ n77_v7_A k a * (1 - ξ ^ (2 * a + 1)) =
      -((-1) ^ b * ξ ^ n77_v7_A k b * (1 - ξ ^ (2 * b + 1))) := by
  have hξ := hp.pow_eq_one
  have hm0 : 0 < m := by omega
  have hξ0 : ξ ≠ 0 := hp.ne_zero hm0.ne'
  have he : n77_v7_A k b + m * ((2 * k + 3) * a + 1) =
      n77_v7_A k a + (2 * a + 1) + m.choose 2 * (2 * k + 3) := by
    have h1 := n77_v7_sq (b + 1)
    have h2 := n77_v7_sq (a + 1)
    have h3 := n77_v7_sq m
    simp only [n77_v7_A]
    have h1' : (2 * (b + 1).choose 2 + (b + 1) : ℚ) = (b + 1) ^ 2 := by exact_mod_cast h1
    have h2' : (2 * (a + 1).choose 2 + (a + 1) : ℚ) = (a + 1) ^ 2 := by exact_mod_cast h2
    have h3' : (2 * m.choose 2 + m : ℚ) = m ^ 2 := by exact_mod_cast h3
    have hm' : (m : ℚ) = a + b + 1 := by exact_mod_cast hab.symm
    have : ((b + 1).choose 2 + ((k + 1) * b ^ 2 + k * b) + m * ((2 * k + 3) * a + 1) : ℚ) =
        (a + 1).choose 2 + ((k + 1) * a ^ 2 + k * a) + (2 * a + 1) + m.choose 2 * (2 * k + 3) := by
      rw [hm'] at h3' ⊢
      linear_combination (h1' - h2' - (2 * k + 3) * h3') / 2
    exact_mod_cast this
  -- `ξ^{A(b)} = ξ^{A(a)+2a+1} (−1)^{m+1}`
  have hA : ξ ^ n77_v7_A k b = ξ ^ n77_v7_A k a * ξ ^ (2 * a + 1) * (-1) ^ (m + 1) := by
    rw [← n77_g9_pow_add_mul hξ (n77_v7_A k b) ((2 * k + 3) * a + 1), he, pow_add, pow_add,
      pow_mul, n77_g9_L0 hm0 hp, show 2 * k + 3 = 2 * (k + 1) + 1 by ring,
      n77_g9_neg_one_pow_odd]
  have hX : ξ ^ (2 * b + 1) * ξ ^ (2 * a + 1) = 1 := by
    rw [← pow_add, show 2 * b + 1 + (2 * a + 1) = m * 2 by omega, pow_mul, hξ, one_pow]
  have hsign : (-1 : ℂ) ^ b * (-1) ^ (m + 1) = (-1) ^ a := by
    rw [← pow_add, show b + (m + 1) = a + 2 * (m - a) by omega, pow_add, pow_mul]; simp
  rw [hA]
  have hX' : ξ ^ (2 * b + 1) = (ξ ^ (2 * a + 1))⁻¹ := eq_inv_of_mul_eq_one_left hX
  rw [hX']
  have hne : ξ ^ (2 * a + 1) ≠ 0 := pow_ne_zero _ hξ0
  have hinv : ξ ^ (2 * a + 1) * (ξ ^ (2 * a + 1))⁻¹ = 1 := mul_inv_cancel₀ hne
  linear_combination (ξ ^ n77_v7_A k a * (ξ ^ (2 * a + 1) - ξ ^ (2 * a + 1) *
    (ξ ^ (2 * a + 1))⁻¹)) * hsign - ((-1) ^ a * ξ ^ n77_v7_A k a) * hinv

lemma n77_g9_d3_shift (k : ℕ) {m : ℕ} (hm0 : 0 < m) {ξ : ℂ} (hp : IsPrimitiveRoot ξ m) (r : ℕ) :
    (-1) ^ (r + m) * ξ ^ n77_v7_A3 k (r + m + 1) = -((-1) ^ r * ξ ^ n77_v7_A3 k (r + 1)) := by
  have he : n77_v7_A3 k (r + m + 1) = (n77_v7_A3 k (r + 1) + m.choose 2) +
      m * ((r + 1) + (k + 1) * (2 * (r + 1) + m)) := by
    have h1 := n77_v7_sq (r + m + 1)
    have h2 := n77_v7_sq (r + 1)
    have h3 := n77_v7_sq m
    simp only [n77_v7_A3]
    have h1' : (2 * (r + m + 1).choose 2 + (r + m + 1) : ℚ) = (r + m + 1) ^ 2 := by
      exact_mod_cast h1
    have h2' : (2 * (r + 1).choose 2 + (r + 1) : ℚ) = (r + 1) ^ 2 := by exact_mod_cast h2
    have h3' : (2 * m.choose 2 + m : ℚ) = m ^ 2 := by exact_mod_cast h3
    have : ((r + m + 1).choose 2 + (k + 1) * (r + m + 1) ^ 2 : ℚ) =
        (r + 1).choose 2 + (k + 1) * (r + 1) ^ 2 + m.choose 2 +
          m * ((r + 1) + (k + 1) * (2 * (r + 1) + m)) := by
      linear_combination (h1' - h2' - h3') / 2
    exact_mod_cast this
  rw [he, n77_g9_pow_add_mul hp.pow_eq_one, pow_add ξ, n77_g9_L0 hm0 hp, pow_add, pow_succ]
  have := n77_g9_neg_one_sq m
  linear_combination (-(-1 : ℂ) ^ r * ξ ^ n77_v7_A3 k (r + 1)) * this

lemma n77_g9_d3_refl (k : ℕ) {m : ℕ} {ξ : ℂ} (hp : IsPrimitiveRoot ξ m) {a b : ℕ}
    (hab : a + b + 2 = m) :
    (-1) ^ a * ξ ^ n77_v7_A3 k (a + 1) * (1 + ξ ^ (a + 1)) =
      -((-1) ^ b * ξ ^ n77_v7_A3 k (b + 1) * (1 + ξ ^ (b + 1))) := by
  have hξ := hp.pow_eq_one
  have hm0 : 0 < m := by omega
  have hξ0 : ξ ≠ 0 := hp.ne_zero hm0.ne'
  have he : n77_v7_A3 k (b + 1) + m * ((2 * k + 3) * (a + 1)) =
      (n77_v7_A3 k (a + 1) + (a + 1) + m.choose 2 * (2 * k + 3)) + m * (k + 1) := by
    have h1 := n77_v7_sq (b + 1)
    have h2 := n77_v7_sq (a + 1)
    have h3 := n77_v7_sq m
    simp only [n77_v7_A3]
    have h1' : (2 * (b + 1).choose 2 + (b + 1) : ℚ) = (b + 1) ^ 2 := by exact_mod_cast h1
    have h2' : (2 * (a + 1).choose 2 + (a + 1) : ℚ) = (a + 1) ^ 2 := by exact_mod_cast h2
    have h3' : (2 * m.choose 2 + m : ℚ) = m ^ 2 := by exact_mod_cast h3
    have hm' : (m : ℚ) = a + b + 2 := by exact_mod_cast hab.symm
    have : ((b + 1).choose 2 + (k + 1) * (b + 1) ^ 2 + m * ((2 * k + 3) * (a + 1)) : ℚ) =
        (a + 1).choose 2 + (k + 1) * (a + 1) ^ 2 + (a + 1) + m.choose 2 * (2 * k + 3) +
          m * (k + 1) := by
      rw [hm'] at h3' ⊢
      linear_combination (h1' - h2' - (2 * k + 3) * h3') / 2
    exact_mod_cast this
  have hA : ξ ^ n77_v7_A3 k (b + 1) = ξ ^ n77_v7_A3 k (a + 1) * ξ ^ (a + 1) * (-1) ^ (m + 1) := by
    rw [← n77_g9_pow_add_mul hξ (n77_v7_A3 k (b + 1)) ((2 * k + 3) * (a + 1)), he,
      n77_g9_pow_add_mul hξ, pow_add, pow_add, pow_mul, n77_g9_L0 hm0 hp,
      show 2 * k + 3 = 2 * (k + 1) + 1 by ring, n77_g9_neg_one_pow_odd]
  have hX : ξ ^ (b + 1) * ξ ^ (a + 1) = 1 := by
    rw [← pow_add, show b + 1 + (a + 1) = m by omega, hξ]
  have hsign : (-1 : ℂ) ^ b * (-1) ^ (m + 1) = -(-1) ^ a := by
    rw [← pow_add, show b + (m + 1) = a + 1 + 2 * (m - a - 1) by omega, pow_add, pow_mul,
      pow_succ]; simp
  rw [hA]
  have hX' : ξ ^ (b + 1) = (ξ ^ (a + 1))⁻¹ := eq_inv_of_mul_eq_one_left hX
  rw [hX']
  have hne : ξ ^ (a + 1) ≠ 0 := pow_ne_zero _ hξ0
  have hinv : ξ ^ (a + 1) * (ξ ^ (a + 1))⁻¹ = 1 := mul_inv_cancel₀ hne
  linear_combination (ξ ^ n77_v7_A3 k (a + 1) * (ξ ^ (a + 1) + ξ ^ (a + 1) *
    (ξ ^ (a + 1))⁻¹)) * hsign - ((-1) ^ a * ξ ^ n77_v7_A3 k (a + 1)) * hinv

end MockTheta.N77
