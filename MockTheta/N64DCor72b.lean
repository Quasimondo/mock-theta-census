module

public import MockTheta.N64CFourier
public import MockTheta.N55ACor72b
public import MockTheta.N55ACor72
import Mathlib.Tactic

/-!
# v209 Corollary 72 (b): no `u_{α,β}` vanishes for `k ≤ 5`

A function `u_{α,β}` (block I of v209: `U_a` for `a = (α/(2p), β/(2p′))`, `0 ≤ α ≤ 2k + 1`,
`β = 2b + 1 ≤ 2k − 1`) vanishing on the upper half-plane has all its coefficients
`c(m) = Σ_{Q(r)=m} w(r)(−1)^{n+ν}` zero (`n64_coeff_zero`). For each of the `140` functions with
`k ≤ 5` one coefficient is computed exactly: with `X = 2α + (8k + 8)n`, `Y = 2β + (8k + 4)ν`,
`D = (2k + 1)X² − (2k + 2)Y²`, the frequency `m = D₀/(16(2k + 1)(2k + 2))` has its support in the
box `|X|, |Y| ≤ s`, `s² ≥ 2|D₀|` (`n64_box_bound`), and there `2c(m)` is the integer `n64_cInt`.
The table `n64_certs` of pairs `(D₀, s)` (generator: `lean/tools/n64cert/gen.py`) is checked by
`decide +kernel`.
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section
namespace MockTheta.N64
open MockTheta.ZwegersS MockTheta.V209

/-- `2·half3 a b` for integers: `2` if `a < b`, `1` if `a = b`, `0` otherwise. -/
def n64_h3 (a b : ℤ) : ℤ := if a < b then 2 else if a = b then 1 else 0

/-- `(−1)^m` as an integer. -/
def n64_sgn (m : ℤ) : ℤ := if m % 2 = 0 then 1 else -1

/-- The term of `2c(m)` at the lattice point `n`, `X = X₀ + (8k + 8)n`, `Y = Y₀ + (8k + 4)ν`. -/
def n64_cterm (k : ℕ) (X₀ Y₀ D₀ : ℤ) (n : ℤ × ℤ) : ℤ :=
  if (2 * k + 1) * (X₀ + (8 * k + 8) * n.1) ^ 2 - (2 * k + 2) * (Y₀ + (8 * k + 4) * n.2) ^ 2 = D₀
  then (n64_h3 ((2 * k + 2) * |Y₀ + (8 * k + 4) * n.2|) ((2 * k + 1) * |X₀ + (8 * k + 8) * n.1|) +
    n64_h3 |X₀ + (8 * k + 8) * n.1| |Y₀ + (8 * k + 4) * n.2|) * n64_sgn (n.1 + n.2) else 0

/-- The box `|n| ≤ (s + |X₀|)/(8k + 8)`, `|ν| ≤ (s + |Y₀|)/(8k + 4)`. -/
def n64_box (k : ℕ) (X₀ Y₀ : ℤ) (s : ℕ) : Finset (ℤ × ℤ) :=
  Icc (-((s + |X₀|) / (8 * k + 8))) ((s + |X₀|) / (8 * k + 8)) ×ˢ
    Icc (-((s + |Y₀|) / (8 * k + 4))) ((s + |Y₀|) / (8 * k + 4))

/-- `2c(m)` over the box. -/
def n64_cInt (k : ℕ) (X₀ Y₀ D₀ : ℤ) (s : ℕ) : ℤ := ∑ n ∈ n64_box k X₀ Y₀ s, n64_cterm k X₀ Y₀ D₀ n

/-- The check of a certificate `(D₀, s)`. -/
def n64_check (k : ℕ) (X₀ Y₀ D₀ : ℤ) (s : ℕ) : Bool :=
  decide (2 * |D₀| ≤ (s : ℤ) * s) && decide (n64_cInt k X₀ Y₀ D₀ s ≠ 0)

/-- The certificates `(k, α, b, D₀, s)`, `β = 2b + 1`, from `lean/tools/n64cert/gen.py`. -/
def n64_certs : List (ℕ × ℕ × ℕ × ℤ × ℕ) :=
  [(1, 0, 0, -16, 6), (1, 1, 0, -4, 3), (1, 2, 0, 32, 8), (1, 3, 0, 92, 14), (2, 0, 0, -24, 7),
   (2, 0, 1, -216, 21), (2, 1, 0, -4, 3), (2, 1, 1, -196, 20), (2, 2, 0, 56, 11),
   (2, 2, 1, -136, 17), (2, 3, 0, 156, 18), (2, 3, 1, -36, 9), (2, 4, 0, 296, 25),
   (2, 4, 1, 104, 15), (2, 5, 0, 476, 31), (2, 5, 1, -196, 20), (3, 0, 0, -32, 8),
   (3, 0, 1, -288, 24), (3, 0, 2, -800, 40), (3, 1, 0, -4, 3), (3, 1, 1, -260, 23),
   (3, 1, 2, -772, 40), (3, 2, 0, 80, 13), (3, 2, 1, -176, 19), (3, 2, 2, -688, 38),
   (3, 3, 0, 220, 21), (3, 3, 1, -36, 9), (3, 3, 2, -548, 34), (3, 4, 0, 416, 29),
   (3, 4, 1, 160, 18), (3, 4, 2, -352, 27), (3, 5, 0, 668, 37), (3, 5, 1, 412, 29),
   (3, 5, 2, -100, 15), (3, 6, 0, 976, 45), (3, 6, 1, 720, 38), (3, 6, 2, 208, 21),
   (3, 7, 0, 1340, 52), (3, 7, 1, 1084, 47), (3, 7, 2, -324, 26), (4, 0, 0, -40, 9),
   (4, 0, 1, -360, 27), (4, 0, 2, -1000, 45), (4, 0, 3, -1960, 63), (4, 1, 0, -4, 3),
   (4, 1, 1, -324, 26), (4, 1, 2, -964, 44), (4, 1, 3, -1924, 63), (4, 2, 0, 104, 15),
   (4, 2, 1, -216, 21), (4, 2, 2, -856, 42), (4, 2, 3, -1816, 61), (4, 3, 0, 284, 24),
   (4, 3, 1, -36, 9), (4, 3, 2, -676, 37), (4, 3, 3, -1636, 58), (4, 4, 0, 536, 33),
   (4, 4, 1, 216, 21), (4, 4, 2, -424, 30), (4, 4, 3, -1384, 53), (4, 5, 0, 860, 42),
   (4, 5, 1, 540, 33), (4, 5, 2, -100, 15), (4, 5, 3, -1060, 47), (4, 6, 0, 1256, 51),
   (4, 6, 1, 936, 44), (4, 6, 2, 296, 25), (4, 6, 3, -664, 37), (4, 7, 0, 1724, 59),
   (4, 7, 1, 1404, 53), (4, 7, 2, -676, 37), (4, 7, 3, -196, 20), (4, 8, 0, 2264, 68),
   (4, 8, 1, 1944, 63), (4, 8, 2, 1304, 52), (4, 8, 3, 344, 27), (4, 9, 0, 2876, 76),
   (4, 9, 1, 2556, 72), (4, 9, 2, 1916, 62), (4, 9, 3, -484, 32), (5, 0, 0, -48, 10),
   (5, 0, 1, -432, 30), (5, 0, 2, -1200, 49), (5, 0, 3, -2352, 69), (5, 0, 4, -3888, 89),
   (5, 1, 0, -4, 3), (5, 1, 1, -388, 28), (5, 1, 2, -1156, 49), (5, 1, 3, -2308, 68),
   (5, 1, 4, -3844, 88), (5, 2, 0, 128, 16), (5, 2, 1, -256, 23), (5, 2, 2, -1024, 46),
   (5, 2, 3, -2176, 66), (5, 2, 4, -3712, 87), (5, 3, 0, 348, 27), (5, 3, 1, -36, 9),
   (5, 3, 2, -804, 41), (5, 3, 3, -1956, 63), (5, 3, 4, -3492, 84), (5, 4, 0, 656, 37),
   (5, 4, 1, 272, 24), (5, 4, 2, -496, 32), (5, 4, 3, -1648, 58), (5, 4, 4, -3184, 80),
   (5, 5, 0, 1052, 46), (5, 5, 1, 668, 37), (5, 5, 2, -100, 15), (5, 5, 3, -1252, 51),
   (5, 5, 4, -2788, 75), (5, 6, 0, 1536, 56), (5, 6, 1, 1152, 48), (5, 6, 2, 384, 28),
   (5, 6, 3, -768, 40), (5, 6, 4, -2304, 68), (5, 7, 0, 2108, 65), (5, 7, 1, 1724, 59),
   (5, 7, 2, 956, 44), (5, 7, 3, -196, 20), (5, 7, 4, -1732, 59), (5, 8, 0, 2768, 75),
   (5, 8, 1, 2384, 70), (5, 8, 2, 1616, 57), (5, 8, 3, 464, 31), (5, 8, 4, -1072, 47),
   (5, 9, 0, 3516, 84), (5, 9, 1, 3132, 80), (5, 9, 2, 2364, 69), (5, 9, 3, -900, 43),
   (5, 9, 4, -324, 26), (5, 10, 0, 4352, 94), (5, 10, 1, 3968, 90), (5, 10, 2, 3200, 80),
   (5, 10, 3, 2048, 64), (5, 10, 4, 512, 32), (5, 11, 0, 5276, 103), (5, 11, 1, 4892, 99),
   (5, 11, 2, 4124, 91), (5, 11, 3, 2972, 78), (5, 11, 4, -676, 37)]

/-- The certificate of `(k, α, b)`. -/
def n64_certOf (k α b : ℕ) : ℤ × ℕ :=
  match n64_certs.find? (fun c ↦ c.1 = k ∧ c.2.1 = α ∧ c.2.2.1 = b) with
  | some c => (c.2.2.2.1, c.2.2.2.2)
  | none => (0, 0)

theorem n64_certs_ok : ∀ k : ℕ, k < 6 → ∀ α : ℕ, α < 2 * k + 2 → ∀ b : ℕ, b < k →
    n64_check k (2 * (α : ℤ)) (2 * (2 * (b : ℤ) + 1)) (n64_certOf k α b).1
      (n64_certOf k α b).2 = true := by
  decide +kernel

/-! ### The coefficient over the box -/

variable {k : ℕ}

lemma n64_half3_cast (a b : ℤ) : half3 (a : ℝ) (b : ℝ) = (n64_h3 a b : ℝ) / 2 := by
  unfold half3 n64_h3
  by_cases h1 : a < b
  · have : (a : ℝ) < b := by exact_mod_cast h1
    simp [h1, this]
  · have : ¬ (a : ℝ) < b := by exact_mod_cast h1
    by_cases h2 : a = b
    · subst h2; simp
    · have : ¬ (a : ℝ) = b := by exact_mod_cast h2
      simp [*]

lemma n64_sgn_cast (m : ℤ) : (-1 : ℂ) ^ m = (n64_sgn m : ℂ) := by
  unfold n64_sgn
  rcases Int.even_or_odd m with h | h
  · rw [h.neg_one_zpow, ite_eq_left (Int.even_iff.1 h)]; simp
  · rw [h.neg_one_zpow, ite_eq_right (by rw [Int.odd_iff.1 h]; decide)]
    simp

lemma n64_h3_ne {a b : ℤ} (h : n64_h3 a b ≠ 0) : a ≤ b := by
  unfold n64_h3 at h; split_ifs at h with h1 h2
  · exact h1.le
  · exact h2.le
  · exact absurd rfl h

/-- The support of a frequency: `X², Y² ≤ 2|D₀|`. -/
lemma n64_box_bound {X Y D₀ : ℤ} (hD : (2 * k + 1) * X ^ 2 - (2 * k + 2) * Y ^ 2 = D₀)
    (hw : (2 * k + 2) * |Y| ≤ (2 * k + 1) * |X| ∨ |X| ≤ |Y|) :
    X ^ 2 ≤ 2 * |D₀| ∧ Y ^ 2 ≤ 2 * |D₀| := by
  have hk : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  have ha := abs_nonneg X
  have hb := abs_nonneg Y
  rw [← sq_abs X, ← sq_abs Y] at hD ⊢
  rcases hw with h | h
  · have hba : |Y| ≤ |X| := by nlinarith
    have hsq : ((2 * k + 2) * |Y|) ^ 2 ≤ ((2 * k + 1) * |X|) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h 2
    have hD0 : (2 * k + 1) * |X| ^ 2 ≤ (2 * k + 2) * D₀ := by nlinarith
    have hD1 : 0 ≤ D₀ := by nlinarith
    rw [abs_of_nonneg hD1]
    have h2 : |Y| ^ 2 ≤ |X| ^ 2 := pow_le_pow_left₀ hb hba 2
    constructor <;> nlinarith
  · have h2 : |X| ^ 2 ≤ |Y| ^ 2 := pow_le_pow_left₀ ha h 2
    have hD1 : D₀ ≤ 0 := by nlinarith
    rw [abs_of_nonpos hD1]
    constructor <;> nlinarith

lemma n64_mem_box {X₀ Y₀ D₀ : ℤ} {s : ℕ} (hs : 2 * |D₀| ≤ (s : ℤ) * s) (n : ℤ × ℤ)
    (h : n64_cterm k X₀ Y₀ D₀ n ≠ 0) : n ∈ n64_box k X₀ Y₀ s := by
  unfold n64_cterm at h
  split_ifs at h with hD
  swap
  · exact absurd rfl h
  set X := X₀ + (8 * k + 8) * n.1
  set Y := Y₀ + (8 * k + 4) * n.2
  have hw : (2 * k + 2) * |Y| ≤ (2 * k + 1) * |X| ∨ |X| ≤ |Y| := by
    by_contra hc
    simp only [not_or, not_le] at hc
    have h1 : n64_h3 ((2 * k + 2) * |Y|) ((2 * k + 1) * |X|) = 0 := by
      by_contra h'; exact absurd (n64_h3_ne h') (not_le.2 hc.1)
    have h2 : n64_h3 |X| |Y| = 0 := by
      by_contra h'; exact absurd (n64_h3_ne h') (not_le.2 hc.2)
    rw [h1, h2] at h; simp at h
  obtain ⟨hX, hY⟩ := n64_box_bound hD hw
  have hs0 : (0 : ℤ) ≤ s := Int.natCast_nonneg s
  have hXs : |X| ≤ s := by
    rw [abs_le]; exact abs_le_of_sq_le_sq' (by nlinarith) hs0
  have hYs : |Y| ≤ s := by
    rw [abs_le]; exact abs_le_of_sq_le_sq' (by nlinarith) hs0
  have hk : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  have e1 : |n.1| * (8 * k + 8) ≤ s + |X₀| := by
    have : (8 * k + 8) * n.1 = X - X₀ := by simp only [X]; ring
    have h3 : |(8 * (k : ℤ) + 8) * n.1| ≤ |X| + |X₀| := by rw [this]; exact abs_sub _ _
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 8 * k + 8)] at h3
    linarith
  have e2 : |n.2| * (8 * k + 4) ≤ s + |Y₀| := by
    have : (8 * k + 4) * n.2 = Y - Y₀ := by simp only [Y]; ring
    have h3 : |(8 * (k : ℤ) + 4) * n.2| ≤ |Y| + |Y₀| := by rw [this]; exact abs_sub _ _
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 8 * k + 4)] at h3
    linarith
  have f1 := (Int.le_ediv_iff_mul_le (by positivity : (0 : ℤ) < 8 * k + 8)).2 e1
  have f2 := (Int.le_ediv_iff_mul_le (by positivity : (0 : ℤ) < 8 * k + 4)).2 e2
  rw [n64_box, mem_product, mem_Icc, mem_Icc]
  exact ⟨abs_le.1 f1, abs_le.1 f2⟩

/-- The term of `c(m)` at `n` is half the integer term. -/
lemma n64_term_eq (α β D₀ : ℤ) (n : ℤ × ℤ) :
    (if QQ k (pt (ev k α β) n) = (D₀ : ℝ) / (16 * (2 * k + 1) * (2 * k + 2)) then
      ((rhoA k (pt (ev k α β) n) + rhoP k (pt (ev k α β) n) : ℝ) : ℂ) * (-1) ^ (n.1 + n.2)
      else 0) = (n64_cterm k (2 * α) (2 * β) D₀ n : ℂ) / 2 := by
  rw [ev_eq_od, pt_od, rho_eq_wXY, Xr_od, Yr_od, QQ_od, wXY]
  set X := 2 * α + (8 * k + 8) * n.1
  set Y := 2 * β + (8 * k + 4) * n.2
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hQ : ((X : ℝ) ^ 2 / (16 * (2 * k + 2)) - (Y : ℝ) ^ 2 / (16 * (2 * k + 1)) =
      (D₀ : ℝ) / (16 * (2 * k + 1) * (2 * k + 2))) ↔
      (2 * k + 1) * X ^ 2 - (2 * k + 2) * Y ^ 2 = D₀ := by
    rw [← @Int.cast_inj ℝ]
    push_cast
    constructor <;> intro h
    · field_simp at h; linarith
    · field_simp; linarith
  unfold n64_cterm
  simp only [X, Y] at hQ ⊢
  by_cases hD : (2 * k + 1) * (2 * α + (8 * k + 8) * n.1) ^ 2 -
      (2 * k + 2) * (2 * β + (8 * k + 4) * n.2) ^ 2 = D₀
  · rw [ite_eq_left (hQ.2 hD), ite_eq_left hD]
    rw [← Int.cast_abs, ← Int.cast_abs]
    have c1 : (2 * k + 2 : ℝ) * ((|2 * β + (8 * k + 4) * n.2| : ℤ) : ℝ) =
        (((2 * k + 2) * |2 * β + (8 * k + 4) * n.2| : ℤ) : ℝ) := by push_cast; ring
    have c2 : (2 * k + 1 : ℝ) * ((|2 * α + (8 * k + 8) * n.1| : ℤ) : ℝ) =
        (((2 * k + 1) * |2 * α + (8 * k + 8) * n.1| : ℤ) : ℝ) := by push_cast; ring
    rw [c1, c2, n64_half3_cast, n64_half3_cast, n64_sgn_cast]
    push_cast; ring
  · rw [ite_eq_right (mt hQ.1 hD), ite_eq_right hD]; simp

/-- With a valid certificate, `c(m) = n64_cInt/2 ≠ 0` at `m = D₀/(16(2k + 1)(2k + 2))`. -/
lemma n64_coeff_cert {α β D₀ : ℤ} {s : ℕ} (hc : n64_check k (2 * α) (2 * β) D₀ s = true) :
    n64_coeff k (ev k α β) ((D₀ : ℝ) / (16 * (2 * k + 1) * (2 * k + 2))) ≠ 0 := by
  simp only [n64_check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hs, hne⟩ := hc
  rw [n64_coeff]
  simp_rw [n64_term_eq]
  rw [tsum_eq_sum (s := n64_box k (2 * α) (2 * β) s) fun n hn ↦ by
    rw [show n64_cterm k (2 * α) (2 * β) D₀ n = 0 from by
      by_contra h; exact hn (n64_mem_box hs n h)]; simp]
  rw [← Finset.sum_div, ← Int.cast_sum]
  have : (n64_cInt k (2 * α) (2 * β) D₀ s : ℂ) ≠ 0 := Int.cast_ne_zero.2 hne
  exact div_ne_zero this two_ne_zero

/-- **No `u_{α,β}` vanishes for `k ≤ 5`.** -/
theorem n64_uK_ne_zero {k : ℕ} (hk : k ≤ 5) (α : Fin (2 * k + 2)) (b : Fin k) :
    ∃ τ : ℂ, 0 < τ.im ∧ uK k α b τ ≠ 0 := by
  by_contra hne
  simp only [not_exists, not_and, not_not] at hne
  have hβ : Odd (2 * ((b : ℕ) : ℤ) + 1) := ⟨b, rfl⟩
  have hc := n64_certs_ok k (by omega) α α.isLt b b.isLt
  set D₀ := (n64_certOf k α b).1
  have hcoef := n64_coeff_cert (k := k) (α := (α : ℕ)) (β := 2 * ((b : ℕ) : ℤ) + 1) hc
  have hU : ∀ τ : ℂ, 0 < τ.im → Uk k (ev k (α : ℕ) (2 * ((b : ℕ) : ℤ) + 1)) τ = 0 :=
    fun τ hτ ↦ hne τ hτ
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℤ × ℤ, QQ k (pt (ev k (α : ℕ) (2 * ((b : ℕ) : ℤ) + 1)) n₀) =
      (D₀ : ℝ) / (16 * (2 * k + 1) * (2 * k + 2)) := by
    by_contra h
    simp only [not_exists] at h
    apply hcoef
    rw [n64_coeff]
    simp [h]
  have := n64_coeff_zero hβ hU n₀
  rw [hn₀] at this
  exact hcoef this

/-- **Corollary 72 (b)** (v209): a function that is a combination of block I and of block II is
`0`; if `u_{α,β}(−1/τ)` is a combination of block I then `u_{α,β} = 0`; and for `k ≤ 5` no
`u_{α,β}` vanishes.

Scope: blocks I, II and the first two statements as in `N55.n55_corollary72_b` (every `k`, `τ` in
the upper half-plane, the `K₀`-series `uK`, `vK`); "`u_{α,β}` does not vanish" is
`∃ τ, Im τ > 0 ∧ u_{α,β}(τ) ≠ 0`, proved for the `140` functions with `k ≤ 5` from one exact
non-zero Fourier coefficient each (`n64_uK_ne_zero`, certificates checked by `decide +kernel`).
[formalises: v209 Corollary 72 (b)] -/
theorem n64_corollary72_b (k : ℕ) :
    type_of% (MockTheta.N55.n55_corollary72_b (k := k)) ∧
      (k ≤ 5 → ∀ (α : Fin (2 * k + 2)) (b : Fin k), ∃ τ : ℂ, 0 < τ.im ∧ uK k α b τ ≠ 0) :=
  ⟨MockTheta.N55.n55_corollary72_b, fun hk α b ↦ n64_uK_ne_zero hk α b⟩

/-- **Corollary 72** (v209), (a) and (b).

Scope: (a) as `N55.n55_corollary72_a` (every `k`, every integer `α`, odd `β`, `Φ` the `K₀`-series
`V209.Phi`), (b) as `n64_corollary72_b`.
[formalises: v209 Corollary 72] -/
theorem n64_corollary72 (k : ℕ) :
    type_of% (MockTheta.N55.n55_corollary72_a (k := k)) ∧ type_of% (n64_corollary72_b k) :=
  ⟨MockTheta.N55.n55_corollary72_a, n64_corollary72_b k⟩

end MockTheta.N64
