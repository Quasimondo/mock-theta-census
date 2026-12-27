module

public import QSeries.AppellLerch.HeckeShift
public import QSeries.AppellLerch.Basic
import Mathlib.Tactic

/-!
# The Appell–Lerch expression `g_{a,b,c}(x, y, q, z₁, z₀)` and its functional equation in `x`

For `a, b, c ∈ ℤ`, `D = b² − ac`, Hickerson–Mortenson (*Hecke-type double sums, Appell–Lerch
sums, and mock theta functions, I*, Proc. LMS 109 (2014), (0.5)) define

`g_{a,b,c}(x, y, q, z₁, z₀) = Σ_{t<a} G_t(a, b, c; x, y, z₀) + Σ_{t<c} G_t(c, b, a; y, x, z₁)`,
`G_t(a, b, c; x, y, z) = (−y)ᵗ q^{c·t(t−1)/2} j(q^{bt}x; q^a)
    m(−q^{a·(b+1)b/2 − c·(a+1)a/2 − tD}(−y)^a/(−x)^b, q^{aD}, z)`

(`heckeGT`, `heckeG`). For `t ∈ ℤ` the building block satisfies

* `heckeGT_shift_x`: `G_t(q^D x, y) = K·G_{t+b}(x, y)`,
  `K = q^{c·(b+1)b/2 − a·(c+1)c/2}(−x)^c/(−y)^b` (`heckeK`);
* `heckeGT_add`: `G_{t+a} = G_t − (−y)ᵗ q^{c·t(t−1)/2} j(q^{bt}x; q^a)`;
* `heckeGT_shift_y`: `G_t(x, q^D y) = (−q^D y)ᵗ q^{c·t(t−1)/2} j(q^{bt}x; q^a) + K′·G_t(x, y)`;

(the last two for `z ∉ q^{aDℤ}` and the argument of `m` times `z` outside `q^{Dℤ}`). Hence
`g` satisfies the functional equation of `f_{a,b,c}` (`heckeG_fe_x`, `heckeF_fe_x_K`; H–M
Proposition 5.5, here for arbitrary constant `z₀`, `z₁`):

`G(q^D x, y) = K·[G(x, y) − Σ_{m<b} (−y)ᵐ q^{c·m(m−1)/2} j(q^{bm}x; q^a)]
  + Σ_{m<c} (−q^D x)ᵐ q^{a·m(m−1)/2} j(q^{bm}y; q^c)`.
-/

@[expose] public section

namespace QSeries.AppellLerch

open QSeries.Identities Finset

noncomputable section

/-- The argument `−q^{a·(b+1)b/2 − c·(a+1)a/2 − tD}(−y)^a/(−x)^b` of the Appell–Lerch sums. -/
def heckeGArg (a b c : ℤ) (x y q : ℂ) (t : ℤ) : ℂ :=
  -(q ^ (a * zChoose2 (b + 1) - c * zChoose2 (a + 1) - t * (b ^ 2 - a * c))) * (-y) ^ a /
    (-x) ^ b

/-- The building block `G_t = (−y)ᵗ q^{c·t(t−1)/2} j(q^{bt}x; q^a) m(arg_t, q^{aD}, z)`. -/
def heckeGT (a b c : ℤ) (x y q z : ℂ) (t : ℤ) : ℂ :=
  (-y) ^ t * q ^ (c * zChoose2 t) * jTheta (q ^ a) (q ^ (b * t) * x) *
    appellLerch (heckeGArg a b c x y q t) (q ^ (a * (b ^ 2 - a * c))) z

/-- Hickerson–Mortenson's `g_{a,b,c}(x, y, q, z₁, z₀)` ((0.5)). -/
def heckeG (a b c : ℤ) (x y q z₁ z₀ : ℂ) : ℂ :=
  ∑ t ∈ range a.toNat, heckeGT a b c x y q z₀ t + ∑ t ∈ range c.toNat, heckeGT c b a y x q z₁ t

/-- The multiplier `K = q^{c·(b+1)b/2 − a·(c+1)c/2}(−x)^c/(−y)^b` of the functional equation. -/
def heckeK (a b c : ℤ) (x y q : ℂ) : ℂ :=
  q ^ (c * zChoose2 (b + 1) - a * zChoose2 (c + 1)) * (-x) ^ c / (-y) ^ b

lemma heckeZC2_add (u v : ℤ) : zChoose2 (u + v) = zChoose2 u + zChoose2 v + u * v := by
  have h1 := zChoose2_mul_two (u + v); have h2 := zChoose2_mul_two u
  have h3 := zChoose2_mul_two v
  have : zChoose2 (u + v) * 2 = (zChoose2 u + zChoose2 v + u * v) * 2 := by
    linear_combination h1 - h2 - h3
  omega

lemma heckeZC2_neg (u : ℤ) : zChoose2 (-u) = zChoose2 u + u := by
  have h1 := zChoose2_mul_two (-u); have h2 := zChoose2_mul_two u
  have : zChoose2 (-u) * 2 = (zChoose2 u + u) * 2 := by linear_combination h1 - h2
  omega

lemma heckeZC2_succ (u : ℤ) : zChoose2 (u + 1) = zChoose2 u + u := by
  rw [heckeZC2_add]; simp [zChoose2]

lemma heckeNegOne_zpow_neg (k : ℤ) : (-1 : ℂ) ^ (-k) = (-1) ^ k := by
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

variable {a b c : ℤ} {x y q z : ℂ}

/-- `arg_t(q^D x) = arg_{t+b}(x)`. -/
lemma heckeGArg_shift_x (hq0 : q ≠ 0) (t : ℤ) :
    heckeGArg a b c (q ^ (b ^ 2 - a * c) * x) y q t = heckeGArg a b c x y q (t + b) := by
  unfold heckeGArg
  have hD : q ^ ((b ^ 2 - a * c) * b) ≠ 0 := zpow_ne_zero _ hq0
  rw [show -(q ^ (b ^ 2 - a * c) * x) = q ^ (b ^ 2 - a * c) * -x by ring, mul_zpow, ← zpow_mul,
    show a * zChoose2 (b + 1) - c * zChoose2 (a + 1) - t * (b ^ 2 - a * c) =
      (a * zChoose2 (b + 1) - c * zChoose2 (a + 1) - (t + b) * (b ^ 2 - a * c)) +
        (b ^ 2 - a * c) * b by ring, zpow_add₀ hq0]
  field_simp

/-- **The shift in `x`**: `G_t(q^D x, y) = K·G_{t+b}(x, y)`. -/
theorem heckeGT_shift_x (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (ha : 1 ≤ a) (hx : x ≠ 0) (hy : y ≠ 0)
    (t : ℤ) :
    heckeGT a b c (q ^ (b ^ 2 - a * c) * x) y q z t =
      heckeK a b c x y q * heckeGT a b c x y q z (t + b) := by
  have hqa0 : q ^ a ≠ 0 := zpow_ne_zero _ hq0
  have hqa : ‖q ^ a‖ < 1 := by
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, a = n := ⟨a.toNat, by omega⟩
    rw [zpow_natCast, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
  have hu : q ^ (b * (t + b)) * x ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) hx
  have hj : jTheta (q ^ a) (q ^ (b * t) * (q ^ (b ^ 2 - a * c) * x)) =
      (-1) ^ (-c) * (q ^ a) ^ (-zChoose2 (-c)) * (q ^ (b * (t + b)) * x) ^ (-(-c)) *
        jTheta (q ^ a) (q ^ (b * (t + b)) * x) := by
    rw [← jTheta_zpow_mul hqa0 hqa hu (-c), ← mul_assoc, ← mul_assoc, ← zpow_mul, ← zpow_add₀ hq0,
      ← zpow_add₀ hq0]
    ring_nf
  unfold heckeGT heckeK
  rw [heckeGArg_shift_x hq0, hj, neg_neg, heckeNegOne_zpow_neg, heckeZC2_neg, heckeZC2_succ,
    heckeZC2_succ, heckeZC2_add, mul_zpow, show -x = (-1) * x by ring, mul_zpow,
    zpow_add₀ (neg_ne_zero.mpr hy)]
  have eE : c * zChoose2 t + a * -(zChoose2 c + c) + b * (t + b) * c =
      (c * (zChoose2 b + b) - a * (zChoose2 c + c)) + c * (zChoose2 t + zChoose2 b + t * b) := by
    have := zChoose2_mul_two b; linear_combination (-c) * this
  have hqq : q ^ (c * zChoose2 t) * q ^ (a * -(zChoose2 c + c)) * q ^ (b * (t + b) * c) =
      q ^ (c * (zChoose2 b + b) - a * (zChoose2 c + c)) *
        q ^ (c * (zChoose2 t + zChoose2 b + t * b)) := by
    rw [← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0, eE]
  have hy1 : (-y) ^ b ≠ 0 := zpow_ne_zero _ (neg_ne_zero.mpr hy)
  simp only [← zpow_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hy1]
  linear_combination (-y) ^ t * (-y) ^ b * (-1) ^ c * x ^ c *
    jTheta (q ^ a) (q ^ (b * (t + b)) * x) *
    appellLerch (heckeGArg a b c x y q (t + b)) (q ^ (a * (b ^ 2 - a * c))) z * hqq

/-- `arg_t = q^{aD}·arg_{t+a}`. -/
lemma heckeGArg_add (hq0 : q ≠ 0) (t : ℤ) :
    heckeGArg a b c x y q t = q ^ (a * (b ^ 2 - a * c)) * heckeGArg a b c x y q (t + a) := by
  unfold heckeGArg
  rw [show a * zChoose2 (b + 1) - c * zChoose2 (a + 1) - t * (b ^ 2 - a * c) =
      a * (b ^ 2 - a * c) + (a * zChoose2 (b + 1) - c * zChoose2 (a + 1) -
        (t + a) * (b ^ 2 - a * c)) by ring, zpow_add₀ hq0]
  ring

/-- `arg_t(x, q^D y) = q^{aD}·arg_t(x, y)`. -/
lemma heckeGArg_shift_y (t : ℤ) :
    heckeGArg a b c x (q ^ (b ^ 2 - a * c) * y) q t =
      q ^ (a * (b ^ 2 - a * c)) * heckeGArg a b c x y q t := by
  unfold heckeGArg
  rw [show -(q ^ (b ^ 2 - a * c) * y) = q ^ (b ^ 2 - a * c) * -y by ring, mul_zpow, ← zpow_mul,
    mul_comm (b ^ 2 - a * c) a]
  ring

lemma heckeGArg_ne_zero (hq0 : q ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (t : ℤ) :
    heckeGArg a b c x y q t ≠ 0 := by
  unfold heckeGArg
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (zpow_ne_zero _ hq0))
    (zpow_ne_zero _ (neg_ne_zero.mpr hy))) (zpow_ne_zero _ (neg_ne_zero.mpr hx))

lemma heckeNorm_zpow_lt_one (hq : ‖q‖ < 1) {n : ℤ} (hn : 1 ≤ n) : ‖q ^ n‖ < 1 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, by omega⟩
  rw [zpow_natCast, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by omega)

/-- The coefficient identity behind `heckeGT_add`. -/
lemma heckeGT_coef (hq0 : q ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (t : ℤ) :
    (-y) ^ (t + a) * q ^ (c * zChoose2 (t + a)) *
        ((-1) ^ b * (q ^ a) ^ (-zChoose2 b) * (q ^ (b * t) * x) ^ (-b)) =
      -((-y) ^ t * q ^ (c * zChoose2 t)) * heckeGArg a b c x y q (t + a) := by
  unfold heckeGArg
  have eE : c * (zChoose2 t + zChoose2 a + t * a) + a * -zChoose2 b + b * t * -b =
      c * zChoose2 t + (a * (zChoose2 b + b) - c * (zChoose2 a + a) - (t + a) * (b ^ 2 - a * c))
      := by
    have h1 := zChoose2_mul_two a; have h2 := zChoose2_mul_two b
    linear_combination c * h1 - a * h2
  have hqq : q ^ (c * (zChoose2 t + zChoose2 a + t * a)) * q ^ (a * -zChoose2 b) *
      q ^ (b * t * -b) = q ^ (c * zChoose2 t) *
        q ^ (a * (zChoose2 b + b) - c * (zChoose2 a + a) - (t + a) * (b ^ 2 - a * c)) := by
    rw [← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0, eE]
  rw [heckeZC2_add, heckeZC2_succ, heckeZC2_succ, zpow_add₀ (neg_ne_zero.mpr hy),
    mul_zpow, ← zpow_mul, ← zpow_mul, show -x = (-1) * x by ring, mul_zpow]
  have hm1 : ((-1 : ℂ) ^ b) * (-1) ^ b = 1 := by
    rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
  have hxb : x ^ (-b) * x ^ b = 1 := by rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ hx)]
  have h1 : (-1 : ℂ) ^ b ≠ 0 := zpow_ne_zero _ (by norm_num)
  have h2 : x ^ b ≠ 0 := zpow_ne_zero _ hx
  rw [div_eq_mul_inv, mul_inv, show ((-1 : ℂ) ^ b)⁻¹ = (-1) ^ b by
    rw [inv_eq_of_mul_eq_one_right hm1], show (x ^ b)⁻¹ = x ^ (-b) by rw [zpow_neg]]
  linear_combination ((-y) ^ t * (-y) ^ a * (-1) ^ b * x ^ (-b)) * hqq

/-- **Periodicity in `t`**: `G_{t+a} = G_t − (−y)ᵗ q^{c·t(t−1)/2} j(q^{bt}x; q^a)`. -/
theorem heckeGT_add (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (ha : 1 ≤ a) (hD : 1 ≤ b ^ 2 - a * c)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz0 : z ≠ 0) (hz : ∀ k : ℤ, z ≠ (q ^ (a * (b ^ 2 - a * c))) ^ k)
    (t : ℤ) (hxz : ∀ k : ℤ,
      heckeGArg a b c x y q (t + a) * z ≠ (q ^ (a * (b ^ 2 - a * c))) ^ k) :
    heckeGT a b c x y q z (t + a) = heckeGT a b c x y q z t -
      (-y) ^ t * q ^ (c * zChoose2 t) * jTheta (q ^ a) (q ^ (b * t) * x) := by
  set Q₁ := q ^ (a * (b ^ 2 - a * c)) with hQ₁
  have hQ0 : Q₁ ≠ 0 := zpow_ne_zero _ hq0
  have hQ : ‖Q₁‖ < 1 := heckeNorm_zpow_lt_one hq (by nlinarith)
  have hqa0 : q ^ a ≠ 0 := zpow_ne_zero _ hq0
  have hqa : ‖q ^ a‖ < 1 := heckeNorm_zpow_lt_one hq ha
  have hA0 := heckeGArg_ne_zero (a := a) (b := b) (c := c) hq0 hx hy (t + a)
  have hm := appellLerch_q_mul hQ0 hQ hA0 hz0 hz hxz
  rw [← heckeGArg_add hq0] at hm
  have hu : q ^ (b * t) * x ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) hx
  have hj : jTheta (q ^ a) (q ^ (b * (t + a)) * x) =
      (-1) ^ b * (q ^ a) ^ (-zChoose2 b) * (q ^ (b * t) * x) ^ (-b) *
        jTheta (q ^ a) (q ^ (b * t) * x) := by
    rw [← jTheta_zpow_mul hqa0 hqa hu b, ← mul_assoc, ← zpow_mul, ← zpow_add₀ hq0]
    ring_nf
  have hc := heckeGT_coef (a := a) (b := b) (c := c) hq0 hx hy t
  unfold heckeGT
  rw [hj]
  rw [← hQ₁]
  linear_combination (jTheta (q ^ a) (q ^ (b * t) * x) *
    appellLerch (heckeGArg a b c x y q (t + a)) Q₁ z) * hc -
    ((-y) ^ t * q ^ (c * zChoose2 t) * jTheta (q ^ a) (q ^ (b * t) * x)) * hm

/-- **The shift in `y`**: `G_t(x, q^D y) = (−q^D y)ᵗ q^{c·t(t−1)/2} j(q^{bt}x; q^a) +
K′·G_t(x, y)` with `K′ = q^{a·(b+1)b/2 − c·(a+1)a/2}(−y)^a/(−x)^b` (`heckeK c b a y x q`). -/
theorem heckeGT_shift_y (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (ha : 1 ≤ a) (hD : 1 ≤ b ^ 2 - a * c)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz0 : z ≠ 0) (hz : ∀ k : ℤ, z ≠ (q ^ (a * (b ^ 2 - a * c))) ^ k)
    (t : ℤ) (hxz : ∀ k : ℤ, heckeGArg a b c x y q t * z ≠ (q ^ (a * (b ^ 2 - a * c))) ^ k) :
    heckeGT a b c x (q ^ (b ^ 2 - a * c) * y) q z t =
      (-(q ^ (b ^ 2 - a * c) * y)) ^ t * q ^ (c * zChoose2 t) * jTheta (q ^ a) (q ^ (b * t) * x) +
        heckeK c b a y x q * heckeGT a b c x y q z t := by
  set Q₁ := q ^ (a * (b ^ 2 - a * c)) with hQ₁
  have hQ0 : Q₁ ≠ 0 := zpow_ne_zero _ hq0
  have hQ : ‖Q₁‖ < 1 := heckeNorm_zpow_lt_one hq (by nlinarith)
  have hA0 := heckeGArg_ne_zero (a := a) (b := b) (c := c) hq0 hx hy t
  have hm := appellLerch_q_mul hQ0 hQ hA0 hz0 hz hxz
  have hK : (-(q ^ (b ^ 2 - a * c) * y)) ^ t * heckeGArg a b c x y q t =
      -(heckeK c b a y x q * (-y) ^ t) := by
    unfold heckeGArg heckeK
    rw [show -(q ^ (b ^ 2 - a * c) * y) = q ^ (b ^ 2 - a * c) * -y by ring, mul_zpow, ← zpow_mul,
      show a * zChoose2 (b + 1) - c * zChoose2 (a + 1) - t * (b ^ 2 - a * c) =
        (a * zChoose2 (b + 1) - c * zChoose2 (a + 1)) - (b ^ 2 - a * c) * t by ring,
      zpow_sub₀ hq0]
    have : q ^ ((b ^ 2 - a * c) * t) ≠ 0 := zpow_ne_zero _ hq0
    field_simp
  unfold heckeGT
  rw [heckeGArg_shift_y, ← hQ₁, hm]
  linear_combination -(q ^ (c * zChoose2 t) * jTheta (q ^ a) (q ^ (b * t) * x) *
    appellLerch (heckeGArg a b c x y q t) Q₁ z) * hK

/-- Telescoping: `Σ_{t<a} f(t + b) − Σ_{t<a} f(t) = Σ_{t<b} (f(t + a) − f(t))`. -/
lemma heckeSum_range_shift_sub (f : ℤ → ℂ) (a b : ℕ) :
    ∑ t ∈ range a, f ((t : ℤ) + b) - ∑ t ∈ range a, f t =
      ∑ t ∈ range b, (f ((t : ℤ) + a) - f t) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ, ← ih]
    have h := sum_range_sub (fun t : ℕ ↦ f ((t : ℤ) + b)) a
    simp only [Nat.cast_add, Nat.cast_one] at h ⊢
    have e : ∑ t ∈ range a, f ((t : ℤ) + (b + 1)) = ∑ t ∈ range a, f ((t : ℤ) + b) +
        (f ((a : ℤ) + b) - f ((0 : ℕ) + (b : ℤ))) := by
      rw [← h, ← sum_add_distrib]
      refine sum_congr rfl fun t _ ↦ ?_
      ring_nf
    rw [e, Nat.cast_zero, zero_add, add_comm ((a : ℕ) : ℤ) (b : ℤ)]; ring

/-- **The functional equation of `g_{a,b,c}` in `x`** (H–M Proposition 5.5, any constant
`z₀`, `z₁` off the poles): with `D = b² − ac ≥ 1`,
`g(q^D x, y) = K·[g(x, y) − Σ_{t<b} (−y)ᵗ q^{c·t(t−1)/2} j(q^{bt}x; q^a)]
  + Σ_{t<c} (−q^D x)ᵗ q^{a·t(t−1)/2} j(q^{bt}y; q^c)`. -/
theorem heckeG_fe_x (ha : 1 ≤ a) (hb : 0 ≤ b) (hc : 1 ≤ c) (hD : 1 ≤ b ^ 2 - a * c)
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx : x ≠ 0) (hy : y ≠ 0) {z₁ z₀ : ℂ} (hz₀0 : z₀ ≠ 0)
    (hz₀ : ∀ k : ℤ, z₀ ≠ (q ^ (a * (b ^ 2 - a * c))) ^ k) (hz₁0 : z₁ ≠ 0)
    (hz₁ : ∀ k : ℤ, z₁ ≠ (q ^ (c * (b ^ 2 - c * a))) ^ k)
    (hA : ∀ t k : ℤ, heckeGArg a b c x y q t * z₀ ≠ (q ^ (a * (b ^ 2 - a * c))) ^ k)
    (hB : ∀ t k : ℤ, heckeGArg c b a y x q t * z₁ ≠ (q ^ (c * (b ^ 2 - c * a))) ^ k) :
    heckeG a b c (q ^ (b ^ 2 - a * c) * x) y q z₁ z₀ =
      heckeK a b c x y q * (heckeG a b c x y q z₁ z₀ - ∑ t ∈ range b.toNat,
        (-y) ^ (t : ℤ) * q ^ (c * zChoose2 t) * jTheta (q ^ a) (q ^ (b * t) * x)) +
      ∑ t ∈ range c.toNat, (-(q ^ (b ^ 2 - a * c) * x)) ^ (t : ℤ) * q ^ (a * zChoose2 t) *
        jTheta (q ^ c) (q ^ (b * t) * y) := by
  have han : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg (by omega)
  have hbn : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb
  have h1 : ∑ t ∈ range a.toNat, heckeGT a b c (q ^ (b ^ 2 - a * c) * x) y q z₀ t =
      heckeK a b c x y q * (∑ t ∈ range a.toNat, heckeGT a b c x y q z₀ t -
        ∑ t ∈ range b.toNat, (-y) ^ (t : ℤ) * q ^ (c * zChoose2 t) *
          jTheta (q ^ a) (q ^ (b * t) * x)) := by
    have hs := heckeSum_range_shift_sub (heckeGT a b c x y q z₀) a.toNat b.toNat
    rw [han, hbn] at hs
    have hs2 : ∑ t ∈ range b.toNat, (heckeGT a b c x y q z₀ ((t : ℤ) + a) -
        heckeGT a b c x y q z₀ t) = -∑ t ∈ range b.toNat, (-y) ^ (t : ℤ) *
          q ^ (c * zChoose2 t) * jTheta (q ^ a) (q ^ (b * t) * x) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun t _ ↦ ?_
      rw [heckeGT_add hq0 hq ha hD hx hy hz₀0 hz₀ t (hA _)]; ring
    simp only [heckeGT_shift_x (z := z₀) hq0 hq ha hx hy, ← mul_sum]
    congr 1
    linear_combination hs + hs2
  have h2 : ∑ t ∈ range c.toNat, heckeGT c b a y (q ^ (b ^ 2 - a * c) * x) q z₁ t =
      ∑ t ∈ range c.toNat, (-(q ^ (b ^ 2 - a * c) * x)) ^ (t : ℤ) * q ^ (a * zChoose2 t) *
        jTheta (q ^ c) (q ^ (b * t) * y) +
      heckeK a b c x y q * ∑ t ∈ range c.toNat, heckeGT c b a y x q z₁ t := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun t _ ↦ ?_
    have h := heckeGT_shift_y (a := c) (b := b) (c := a) (x := y) (y := x) hq0 hq hc
      (by linarith [mul_comm a c]) hy hx hz₁0 hz₁ t (hB t)
    rwa [show b ^ 2 - c * a = b ^ 2 - a * c by ring] at h
  unfold heckeG
  rw [h1, h2]
  ring

/-- The two forms of the multiplier `K`. -/
lemma heckeK_eq (hq0 : q ≠ 0) (hb : 0 ≤ b) (hc : 0 ≤ c) (hy : y ≠ 0) :
    heckeK a b c x y q = (-(q ^ (b ^ 2 - a * c) * x)) ^ c.toNat *
      q ^ (a * (c.toNat.choose 2 : ℕ)) / ((-y) ^ b.toNat * q ^ (c * (b.toNat.choose 2 : ℕ))) := by
  have hcn : ((c.toNat : ℕ) : ℤ) = c := Int.toNat_of_nonneg hc
  have hbn : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb
  rw [← zpow_natCast, ← zpow_natCast (-y), ← zChoose2_natCast, ← zChoose2_natCast, hcn, hbn]
  unfold heckeK
  rw [show -(q ^ (b ^ 2 - a * c) * x) = q ^ (b ^ 2 - a * c) * -x by ring, mul_zpow, ← zpow_mul]
  have eE : (b ^ 2 - a * c) * c + a * zChoose2 c - c * zChoose2 b =
      c * zChoose2 (b + 1) - a * zChoose2 (c + 1) := by
    rw [heckeZC2_succ, heckeZC2_succ]
    have h1 := zChoose2_mul_two b; have h2 := zChoose2_mul_two c
    linear_combination (-c) * h1 + a * h2
  have hq1 : q ^ ((b ^ 2 - a * c) * c) * q ^ (a * zChoose2 c) / q ^ (c * zChoose2 b) =
      q ^ (c * zChoose2 (b + 1) - a * zChoose2 (c + 1)) := by
    rw [← zpow_add₀ hq0, ← zpow_sub₀ hq0, eE]
  have hy1 : (-y) ^ b ≠ 0 := zpow_ne_zero _ (neg_ne_zero.mpr hy)
  have hq2 : q ^ (c * zChoose2 b) ≠ 0 := zpow_ne_zero _ hq0
  rw [← hq1]
  field_simp

/-- `heckeF_fe_x` with the multiplier `K` and the theta sums in the form of `heckeG_fe_x`. -/
theorem heckeF_fe_x_K (ha : 1 ≤ a) (hb : 0 ≤ b) (hc : 1 ≤ c) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    heckeF a b c (q ^ (b ^ 2 - a * c) * x) y q =
      heckeK a b c x y q * (heckeF a b c x y q - ∑ t ∈ range b.toNat,
        (-y) ^ (t : ℤ) * q ^ (c * zChoose2 t) * jTheta (q ^ a) (q ^ (b * t) * x)) +
      ∑ t ∈ range c.toNat, (-(q ^ (b ^ 2 - a * c) * x)) ^ (t : ℤ) * q ^ (a * zChoose2 t) *
        jTheta (q ^ c) (q ^ (b * t) * y) := by
  rw [heckeF_fe_x ha hb hc hq0 hq hx hy, heckeK_eq hq0 hb (by omega) hy]
  simp only [zpow_natCast, zChoose2_natCast]

end

end QSeries.AppellLerch
