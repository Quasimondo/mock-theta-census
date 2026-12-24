module

public import MockTheta.Z2Cor99
import Mathlib.Tactic

/-!
# v231 Observation M96 (a): the zeros and the size of `A(h/m; 1)`

At `z = 1`, `y = φ^{−1/m}`, `A(h/m; 1) = W₀` (`zf_Wc m ζ 1 y 0`). Corollary 99 (a), (c) of v234
give `|A|² = m·c/(y(1 + y))` with `c = 1, w², √5w, 0` by the class of `(m, h)` modulo `5`, and
`A = 0` exactly for `5 ∣ m`, `h ≡ ±2`. Since `0 < y < 1`, `|A|² ≥ m·c/2`, which is at least
`0.852²` except for `m = 1` (`|A| = 1`) and `m = 3` (`|A|² = 3w²/(y(1 + y))`, `y³ = w`), where
it is checked by hand: `0.852 < |A| < 0.853` at `m = 3`.

`n76_m96_a`: for every odd `m` (not only `m ≤ 35`) and `gcd(h, m) = 1`, `A(h/m; 1) = 0` iff
`5 ∣ m` and `h ≡ ±2 (mod 5)`, and otherwise `|A| ≥ 0.852`, with `|A| < 0.853` at `m = 3`.
-/

@[expose] public section

open Complex

noncomputable section

namespace MockTheta.N76

open MockTheta.Z2

lemma n76_sqrt5_bounds : 2.2360679 < √5 ∧ √5 < 2.236068 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma n76_w_bounds : 0.61803395 < zf_wφ ∧ zf_wφ < 0.618034 := by
  obtain ⟨h1, h2⟩ := n76_sqrt5_bounds
  unfold zf_wφ
  constructor <;> linarith

/-- `|A|² = m·c/(y(1 + y))` when `w(w + S_m) = c`. -/
lemma n76_A_sq {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) {y : ℝ} (hy0 : 0 < y)
    (hy : y ^ m = zf_wφ) {c : ℝ} (hc : (zf_wφ : ℂ) * (zf_wφ + zf_S ζ 1 m) = c) :
    ‖zf_Wc m ζ 1 y 0‖ ^ 2 = m * c / (y * (1 + y)) := by
  have ha := zf_cor99_a hζ hodd hy0 hy
  rw [mul_assoc, hc] at ha
  exact_mod_cast ha

lemma n76_y_lt_one {m : ℕ} {y : ℝ} (hy : y ^ m = zf_wφ) : y < 1 := by
  by_contra h
  push Not at h
  have := one_le_pow₀ (n := m) h
  rw [hy] at this
  linarith [n76_w_bounds.2]

/-- `|A|² ≥ m·c/2`. -/
lemma n76_A_sq_ge {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) {y : ℝ}
    (hy0 : 0 < y) (hy : y ^ m = zf_wφ) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : (zf_wφ : ℂ) * (zf_wφ + zf_S ζ 1 m) = c) :
    m * c / 2 ≤ ‖zf_Wc m ζ 1 y 0‖ ^ 2 := by
  rw [n76_A_sq hζ hodd hy0 hy hc]
  have hy1 := n76_y_lt_one hy
  have hd : y * (1 + y) ≤ 2 := by nlinarith
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hd

/-- At `m = 3`: `0.852² < 3w²/(y(1 + y)) < 0.853²` for `y > 0`, `y³ = w`. -/
lemma n76_m3_bounds {y : ℝ} (hy0 : 0 < y) (hy : y ^ 3 = zf_wφ) :
    0.852 ^ 2 < 3 * zf_wφ ^ 2 / (y * (1 + y)) ∧ 3 * zf_wφ ^ 2 / (y * (1 + y)) < 0.853 ^ 2 := by
  obtain ⟨hw1, hw2⟩ := n76_w_bounds
  have hyu : y < 0.8519 := by
    by_contra h; push Not at h
    have : (0.8519 : ℝ) ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
    rw [hy] at this; norm_num at this; linarith
  have hyl : 0.8517 < y := by
    by_contra h; push Not at h
    have : y ^ 3 ≤ (0.8517 : ℝ) ^ 3 := pow_le_pow_left₀ hy0.le h 3
    rw [hy] at this; norm_num at this; linarith
  have hd : 0 < y * (1 + y) := by positivity
  have hw2l : 0.3819659 < zf_wφ ^ 2 := by nlinarith
  have hw2u : zf_wφ ^ 2 < 0.3819661 := by nlinarith
  constructor
  · rw [lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ hd]; nlinarith

/-- **Observation M96 (a)** of v231, for every odd `m`: let `gcd(h, m) = 1`, `ζ = e^{2πih/m}`,
`y > 0` with `y^m = 1/φ` (`y = φ^{−1/m}`), `A = A(h/m; 1)`. Then `A = 0` if and only if `5 ∣ m`
and `h ≡ ±2 (mod 5)`; at all other `h/m`, `|A| ≥ 0.852`; and at `m = 3` (the fractions `1/3`,
`2/3`), `0.852 < |A| < 0.853`.

Scope: the observation is numerical, for odd `m ≤ 35`, with "`|A| < 10⁻²²`" at the zeros; here
the zeros are exact (Corollary 99 (c) of v234) and the statement is for every odd `m`. "The value
at `1/3`" is given as the bounds `0.852 < |A| < 0.853` at `m = 3`. `A(h/m; 1)` is
`zf_Wc m ζ 1 y 0` as in `Z2.corollary99_abcd`.

[formalises: v231 Observation M96 (a)] -/
theorem n76_m96_a {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m))) {y : ℝ} (hy0 : 0 < y)
    (hy : y ^ m = zf_wφ) :
    (zf_Wc m ζ 1 y 0 = 0 ↔ m % 5 = 0 ∧ (h % 5 = 2 ∨ h % 5 = 3)) ∧
    (¬ (m % 5 = 0 ∧ (h % 5 = 2 ∨ h % 5 = 3)) → 0.852 ≤ ‖zf_Wc m ζ 1 y 0‖) ∧
    (m = 3 → 0.852 < ‖zf_Wc m ζ 1 y 0‖ ∧ ‖zf_Wc m ζ 1 y 0‖ < 0.853) := by
  have hζ : IsPrimitiveRoot ζ m :=
    hζd ▸ Complex.isPrimitiveRoot_exp_of_coprime h m hodd.pos.ne' hcop
  obtain ⟨⟨-, v1, v2, v3, -⟩, -, ⟨c1, -, -⟩, -⟩ := corollary99_abcd hodd hcop hζd hy0 hy
  obtain ⟨hw1, hw2⟩ := n76_w_bounds
  have h5 := n76_sqrt5_bounds
  have hA0 := norm_nonneg (zf_Wc m ζ 1 y 0)
  -- the value at `m = 3`
  have hm3 : m = 3 → 0.852 < ‖zf_Wc m ζ 1 y 0‖ ∧ ‖zf_Wc m ζ 1 y 0‖ < 0.853 := by
    rintro rfl
    have e := n76_A_sq hζ hodd hy0 hy (c := zf_wφ ^ 2) (by rw [v2 (by norm_num)]; push_cast; ring)
    obtain ⟨b1, b2⟩ := n76_m3_bounds hy0 hy
    push_cast at e
    rw [← e] at b1 b2
    constructor <;> nlinarith
  refine ⟨c1, fun hn ↦ ?_, hm3⟩
  have key : (0.852 : ℝ) ^ 2 ≤ ‖zf_Wc m ζ 1 y 0‖ ^ 2 := by
    have hm1 : 1 ≤ m := hodd.pos
    rcases Nat.lt_or_ge (m % 5) 1 with h0 | h0
    · -- `5 ∣ m`, `h ≡ ±1`
      have hm0 : m % 5 = 0 := by omega
      have hh : h % 5 = 1 ∨ h % 5 = 4 := by
        have hh5 : h % 5 ≠ 0 := by
          intro hh
          have h5h : 5 ∣ Nat.gcd h m :=
            Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hh) (Nat.dvd_of_mod_eq_zero hm0)
          rw [hcop] at h5h; norm_num at h5h
        omega
      have hm5 : 5 ≤ m := by omega
      have := n76_A_sq_ge hζ hodd hy0 hy (c := √5 * zf_wφ) (by positivity)
        (by rw [v3 hm0 hh]; push_cast; ring)
      have hm5' : (5 : ℝ) ≤ m := by exact_mod_cast hm5
      nlinarith [mul_le_mul_of_nonneg_right hm5' (by positivity : (0 : ℝ) ≤ √5 * zf_wφ)]
    · rcases (show m % 5 = 1 ∨ m % 5 = 4 ∨ m % 5 = 2 ∨ m % 5 = 3 by omega) with h1 | h1 | h1 | h1
      · rcases (show m = 1 ∨ 9 ≤ m by obtain ⟨k, hk⟩ := hodd; omega) with rfl | hm9
        · have e := n76_A_sq hζ hodd hy0 hy (c := 1) (by rw [v1 (Or.inl h1)]; simp)
          have hyw : y = zf_wφ := by simpa using hy
          have hyy : y * (1 + y) = 1 := by
            rw [hyw]; unfold zf_wφ; ring_nf
            rw [Real.sq_sqrt (by norm_num)]; ring
          rw [e, hyy]; norm_num
        · have := n76_A_sq_ge hζ hodd hy0 hy (c := 1) zero_le_one (by rw [v1 (Or.inl h1)]; simp)
          have hm9' : (9 : ℝ) ≤ m := by exact_mod_cast hm9
          nlinarith
      · have hm9 : 9 ≤ m := by obtain ⟨k, hk⟩ := hodd; omega
        have := n76_A_sq_ge hζ hodd hy0 hy (c := 1) zero_le_one (by rw [v1 (Or.inr h1)]; simp)
        have hm9' : (9 : ℝ) ≤ m := by exact_mod_cast hm9
        nlinarith
      · have hm7 : 7 ≤ m := by obtain ⟨k, hk⟩ := hodd; omega
        have := n76_A_sq_ge hζ hodd hy0 hy (c := zf_wφ ^ 2) (by positivity)
          (by rw [v2 (Or.inl h1)]; push_cast; ring)
        have hm7' : (7 : ℝ) ≤ m := by exact_mod_cast hm7
        have hw2l : 0.38 < zf_wφ ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hm7' (by positivity : (0 : ℝ) ≤ zf_wφ ^ 2)]
      · rcases (show m = 3 ∨ 13 ≤ m by obtain ⟨k, hk⟩ := hodd; omega) with rfl | hm13
        · have := hm3 rfl; nlinarith
        · have := n76_A_sq_ge hζ hodd hy0 hy (c := zf_wφ ^ 2) (by positivity)
            (by rw [v2 (Or.inr h1)]; push_cast; ring)
          have hm7' : (13 : ℝ) ≤ m := by exact_mod_cast hm13
          have hw2l : 0.38 < zf_wφ ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right hm7' (by positivity : (0 : ℝ) ≤ zf_wφ ^ 2)]
  nlinarith

end MockTheta.N76
