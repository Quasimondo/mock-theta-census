module

public import MockTheta.ZwegersS
public import MockTheta.Theorem219
import Mathlib.Tactic

/-!
# v209 analytically: Lemma P237 (a), (b), (d) and Theorem 219 (a)–(d) for `Û`, `V̂`

The completed functions `Û_x = e(−B(x, b))·Φ̂_{x,b}`, `V̂_x = Φ̂_{x,0}` of v209 for
`A = diag(2p, −2p′)`, `p = 2k + 2`, `p′ = 2k + 1`, with `Φ̂` defined by (2.7) along any continuous
path on `Q(c) = −1` that is symmetric under `x ↦ x*` (`ZPath`). Proved: the symmetries and the law
under `τ ↦ τ + 1` (Lemma P237 (a), (b)); the law under `τ ↦ −1/τ` in both forms (Lemma P237 (d)),
from formula (S), which is proved in `MockTheta.ZwegersS`; and Theorem 219 (a)–(d) for the blocks
`u`, `𝔳`, `𝔴` built from `Û`, `V̂`, with the matrices of `MockTheta.Theorem219`.

`Φ̂ = Φ` (Lemma P237 (e)) and Theorem 219 for `U`, `V` are in `MockTheta.LemmaP237e`.
Lemma P237 (c), the `K₀`-series, is in `MockTheta.LemmaP237c`.
-/

@[expose] public section

open Complex Real

noncomputable section

namespace MockTheta.ZwegersS

variable (P P' : ℝ)

/-- The term of (2.7) at `r`, with the integral. -/
abbrev phT (c : ℝ → ℝ × ℝ) (t₁ t₂ : ℝ) (b r : ℝ × ℝ) (τ : ℂ) : ℂ :=
  cexp (2 * π * I * τ * Qf P P' r) * cexp (2 * π * I * Bf P P' r b) *
    ∫ x in t₁..t₂, cexp (-(π * τ.im * (Bf P P' r (c x)) ^ 2 : ℝ))

lemma Phihat_def (c : ℝ → ℝ × ℝ) (t₁ t₂ : ℝ) (a b : ℝ × ℝ) (τ : ℂ) :
    Phihat P P' c t₁ t₂ a b τ =
      (√τ.im : ℂ) * ∑' n : ℤ × ℤ, phT P P' c t₁ t₂ b (a + ((n.1 : ℝ), (n.2 : ℝ))) τ := rfl

lemma Qf_neg (r : ℝ × ℝ) : Qf P P' (-r) = Qf P P' r := by simp [Qf]
lemma Bf_neg_left (r s : ℝ × ℝ) : Bf P P' (-r) s = -Bf P P' r s := by simp [Bf]; ring
lemma Bf_neg_right (r s : ℝ × ℝ) : Bf P P' r (-s) = -Bf P P' r s := by simp [Bf]; ring

lemma phT_neg (c : ℝ → ℝ × ℝ) (t₁ t₂ : ℝ) (b r : ℝ × ℝ) (τ : ℂ) :
    phT P P' c t₁ t₂ (-b) (-r) τ = phT P P' c t₁ t₂ b r τ := by
  simp only [phT, Qf_neg, Bf_neg_right, Bf_neg_left, neg_neg, neg_sq]

lemma Phihat_congr (c : ℝ → ℝ × ℝ) (t₁ t₂ : ℝ) (a a' b b' : ℝ × ℝ) (τ : ℂ) (e : ℤ × ℤ ≃ ℤ × ℤ)
    (h : ∀ n : ℤ × ℤ, phT P P' c t₁ t₂ b' (a' + (((e n).1 : ℝ), ((e n).2 : ℝ))) τ =
      phT P P' c t₁ t₂ b (a + ((n.1 : ℝ), (n.2 : ℝ))) τ) :
    Phihat P P' c t₁ t₂ a' b' τ = Phihat P P' c t₁ t₂ a b τ := by
  rw [Phihat_def, Phihat_def, ← e.tsum_eq]
  exact congrArg _ (tsum_congr h)

/-- `Φ̂_{a+λ,b} = Φ̂_{a,b}` for `λ ∈ ℤ²`. -/
lemma Phihat_add_int (c : ℝ → ℝ × ℝ) (t₁ t₂ : ℝ) (a b : ℝ × ℝ) (l : ℤ × ℤ) (τ : ℂ) :
    Phihat P P' c t₁ t₂ (a + ((l.1 : ℝ), (l.2 : ℝ))) b τ = Phihat P P' c t₁ t₂ a b τ := by
  refine (Phihat_congr P P' c t₁ t₂ _ _ b b τ (Equiv.subRight l) fun n ↦ ?_)
  have : a + ((l.1 : ℝ), (l.2 : ℝ)) + ((((Equiv.subRight l) n).1 : ℝ),
      (((Equiv.subRight l) n).2 : ℝ)) = a + ((n.1 : ℝ), (n.2 : ℝ)) := by
    simp only [Equiv.subRight_apply, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
    ext <;> simp
  rw [this]

/-- `Φ̂_{−a,−b} = Φ̂_{a,b}`. -/
lemma Phihat_neg (c : ℝ → ℝ × ℝ) (t₁ t₂ : ℝ) (a b : ℝ × ℝ) (τ : ℂ) :
    Phihat P P' c t₁ t₂ (-a) (-b) τ = Phihat P P' c t₁ t₂ a b τ := by
  refine Phihat_congr P P' c t₁ t₂ _ _ b _ τ (Equiv.neg _) fun n ↦ ?_
  have : -a + ((((Equiv.neg (ℤ × ℤ)) n).1 : ℝ), (((Equiv.neg (ℤ × ℤ)) n).2 : ℝ)) =
      -(a + ((n.1 : ℝ), (n.2 : ℝ))) := by
    simp only [Equiv.neg_apply, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
    ext <;> simp <;> ring
  rw [this, phT_neg]

lemma mul_tsum (u : ℂ) (f : ℤ × ℤ → ℂ) : u * ∑' n, f n = ∑' n, u * f n := tsum_mul_left.symm

lemma cexp_int (z : ℤ) : cexp (2 * π * I * z) = 1 := by
  rw [show 2 * π * I * (z : ℂ) = z * (2 * π * I) by ring]; exact Complex.exp_int_mul_two_pi_mul_I z

lemma Bf_add_right (r s s' : ℝ × ℝ) : Bf P P' r (s + s') = Bf P P' r s + Bf P P' r s' := by
  simp [Bf]; ring

/-- `Φ̂_{a,b+μ} = e(B(a, μ))·Φ̂_{a,b}` when `B(n, μ) ∈ ℤ` for `n ∈ ℤ²`. -/
lemma Phihat_shift_snd (c : ℝ → ℝ × ℝ) (t₁ t₂ : ℝ) (a b μ : ℝ × ℝ)
    (hμ : ∀ n : ℤ × ℤ, ∃ z : ℤ, Bf P P' ((n.1 : ℝ), (n.2 : ℝ)) μ = z) (τ : ℂ) :
    Phihat P P' c t₁ t₂ a (b + μ) τ =
      cexp (2 * π * I * Bf P P' a μ) * Phihat P P' c t₁ t₂ a b τ := by
  suffices h : ∑' n : ℤ × ℤ, phT P P' c t₁ t₂ (b + μ) (a + ((n.1 : ℝ), (n.2 : ℝ))) τ =
      ∑' n : ℤ × ℤ, cexp (2 * π * I * Bf P P' a μ) *
        phT P P' c t₁ t₂ b (a + ((n.1 : ℝ), (n.2 : ℝ))) τ by
    rw [Phihat_def, Phihat_def, h, ← mul_tsum]; ring
  refine tsum_congr fun n ↦ ?_
  obtain ⟨z, hz⟩ := hμ n
  have h : Bf P P' (a + ((n.1 : ℝ), (n.2 : ℝ))) (b + μ) =
      Bf P P' (a + ((n.1 : ℝ), (n.2 : ℝ))) b + Bf P P' a μ + z := by
    rw [Bf_add_right, ← hz]; simp only [Bf, Prod.fst_add, Prod.snd_add]; ring
  simp only [phT]
  rw [h]
  push_cast
  rw [mul_add, mul_add, Complex.exp_add, Complex.exp_add, cexp_int]
  ring

/-- `x* = (−x₁, x₂)`. -/
def star' (x : ℝ × ℝ) : ℝ × ℝ := (-x.1, x.2)

lemma phT_star {c : ℝ → ℝ × ℝ} (hsym : ∀ x, c (-x) = star' (c x)) (T : ℝ) (b r : ℝ × ℝ)
    (τ : ℂ) : phT P P' c (-T) T (star' b) (star' r) τ = phT P P' c (-T) T b r τ := by
  have hQ : Qf P P' (star' r) = Qf P P' r := by simp [Qf, star']
  have hB : Bf P P' (star' r) (star' b) = Bf P P' r b := by simp [Bf, star']
  have hC : ∀ x, Bf P P' (star' r) (c x) = Bf P P' r (c (-x)) := fun x ↦ by
    rw [hsym]; simp [Bf, star']
  have hI : (∫ x in -T..T, cexp (-(π * τ.im * (Bf P P' (star' r) (c x)) ^ 2 : ℝ))) =
      ∫ x in -T..T, cexp (-(π * τ.im * (Bf P P' r (c x)) ^ 2 : ℝ)) := by
    simp only [hC]
    rw [intervalIntegral.integral_comp_neg
      (fun x ↦ cexp (-(π * τ.im * (Bf P P' r (c x)) ^ 2 : ℝ))), neg_neg]
  rw [phT, phT, hQ, hB, hI]

/-- `Φ̂_{a*,b*} = Φ̂_{a,b}` for a path with `c(−x) = c(x)*`, integrated over `[−T, T]`. -/
lemma Phihat_star {c : ℝ → ℝ × ℝ} (hsym : ∀ x, c (-x) = star' (c x)) (T : ℝ) (a b : ℝ × ℝ)
    (τ : ℂ) : Phihat P P' c (-T) T (star' a) (star' b) τ = Phihat P P' c (-T) T a b τ := by
  refine Phihat_congr P P' c _ _ _ _ b _ τ ((Equiv.neg ℤ).prodCongr (Equiv.refl ℤ)) fun n ↦ ?_
  have hr : star' a + ((((Equiv.neg ℤ).prodCongr (Equiv.refl ℤ) n).1 : ℝ),
      (((Equiv.neg ℤ).prodCongr (Equiv.refl ℤ) n).2 : ℝ)) =
      star' (a + ((n.1 : ℝ), (n.2 : ℝ))) := by
    simp only [star', Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.neg_apply,
      Equiv.coe_refl, id_eq, Int.cast_neg, Prod.fst_add, Prod.snd_add]
    ext <;> simp; ring
  rw [hr, phT_star P P' hsym]

/-- The law under `τ ↦ τ + 1`: if `Q(a+n) − Q(a) ≡ B(a+n, w) − B(a, w)` modulo `ℤ`, then
`Φ̂_{a,b}(τ + 1) = e(Q(a) − B(a, w))·Φ̂_{a,b+w}(τ)`. -/
lemma Phihat_T (c : ℝ → ℝ × ℝ) (t₁ t₂ : ℝ) (a b w : ℝ × ℝ)
    (hw : ∀ n : ℤ × ℤ, ∃ z : ℤ, Qf P P' (a + ((n.1 : ℝ), (n.2 : ℝ))) - Qf P P' a -
      (Bf P P' (a + ((n.1 : ℝ), (n.2 : ℝ))) w - Bf P P' a w) = z) (τ : ℂ) :
    Phihat P P' c t₁ t₂ a b (τ + 1) = cexp (2 * π * I * Qf P P' a) *
      cexp (-(2 * π * I * Bf P P' a w)) * Phihat P P' c t₁ t₂ a (b + w) τ := by
  have him : (τ + 1).im = τ.im := by simp
  suffices h : ∑' n : ℤ × ℤ, phT P P' c t₁ t₂ b (a + ((n.1 : ℝ), (n.2 : ℝ))) (τ + 1) =
      ∑' n : ℤ × ℤ, cexp (2 * π * I * Qf P P' a) * cexp (-(2 * π * I * Bf P P' a w)) *
        phT P P' c t₁ t₂ (b + w) (a + ((n.1 : ℝ), (n.2 : ℝ))) τ by
    rw [Phihat_def, Phihat_def, him, h, ← mul_tsum]; ring
  refine tsum_congr fun n ↦ ?_
  obtain ⟨z, hz⟩ := hw n
  set r := a + ((n.1 : ℝ), (n.2 : ℝ))
  have hQ : (Qf P P' r : ℂ) = Qf P P' a + Bf P P' r w - Bf P P' a w + z := by
    have := congrArg (fun t : ℝ ↦ (t : ℂ)) hz
    push_cast at this
    linear_combination this
  have hE : cexp (2 * π * I * (Qf P P' r : ℂ)) = cexp (2 * π * I * Qf P P' a) *
      cexp (2 * π * I * Bf P P' r w) * cexp (-(2 * π * I * Bf P P' a w)) := by
    rw [hQ, show 2 * π * I * ((Qf P P' a : ℂ) + Bf P P' r w - Bf P P' a w + z) =
      2 * π * I * Qf P P' a + 2 * π * I * Bf P P' r w + -(2 * π * I * Bf P P' a w) +
        2 * π * I * z by ring, Complex.exp_add, Complex.exp_add, Complex.exp_add, cexp_int,
      mul_one]
  simp only [phT, him, Bf_add_right]
  rw [show 2 * π * I * (τ + 1) * (Qf P P' r : ℂ) = 2 * π * I * τ * Qf P P' r +
    2 * π * I * Qf P P' r by ring, Complex.exp_add, hE]
  push_cast
  rw [mul_add, Complex.exp_add]
  ring

end MockTheta.ZwegersS

namespace MockTheta.V209

open MockTheta.ZwegersS

/-- `2p = 4k + 4` and `2p′ = 4k + 2`: `A = diag(2p, −2p′)`. -/
def N1 (k : ℕ) : ℕ := 4 * k + 4
def N2 (k : ℕ) : ℕ := 4 * k + 2

instance (k : ℕ) : NeZero (N1 k) := ⟨by simp [N1]⟩
instance (k : ℕ) : NeZero (N2 k) := ⟨by simp [N2]⟩

/-- A path for (2.7): continuous, on the hyperbola `Q(c) = −1` over `[−T, T]`, and symmetric,
`c(−x) = c(x)*`. Zwegers' path between `c₁` and `c₂ = c₁*` is of this kind. -/
structure ZPath (k : ℕ) where
  c : ℝ → ℝ × ℝ
  T : ℝ
  cont : Continuous c
  onQ : ∀ x ∈ Set.uIcc (-T) T, (N1 k : ℝ) * (c x).1 ^ 2 - N2 k * (c x).2 ^ 2 = -2
  symm : ∀ x, c (-x) = star' (c x)

variable {k : ℕ} (γ : ZPath k)

/-- `Φ̂_{x,b}` of (2.7) for `A = diag(2p, −2p′)` along `γ`. -/
def Ph (x b : ℝ × ℝ) (τ : ℂ) : ℂ := Phihat (N1 k) (N2 k) γ.c (-γ.T) γ.T x b τ

/-- `b = (1/(4p), 1/(4p′))`. -/
def b0 (k : ℕ) : ℝ × ℝ := (1 / (2 * N1 k), 1 / (2 * N2 k))

/-- `B(x, y) = 2p x₁y₁ − 2p′ x₂y₂` and `Q(x) = p x₁² − p′ x₂²`. -/
abbrev BB (k : ℕ) (x y : ℝ × ℝ) : ℝ := Bf (N1 k) (N2 k) x y
abbrev QQ (k : ℕ) (x : ℝ × ℝ) : ℝ := Qf (N1 k) (N2 k) x

/-- `Û_x = e(−B(x, b))·Φ̂_{x,b}`. -/
def Uh (x : ℝ × ℝ) (τ : ℂ) : ℂ := cexp (-(2 * π * I * BB k x (b0 k))) * Ph γ x (b0 k) τ

/-- `V̂_x = Φ̂_{x,0}`. -/
def Vh (x : ℝ × ℝ) (τ : ℂ) : ℂ := Ph γ x 0 τ

lemma N1_eq (k : ℕ) : (N1 k : ℝ) = 4 * k + 4 := by simp [N1]
lemma N2_eq (k : ℕ) : (N2 k : ℝ) = 4 * k + 2 := by simp [N2]

lemma N1_pos (k : ℕ) : (0 : ℝ) < N1 k := by rw [N1_eq]; positivity
lemma N2_pos (k : ℕ) : (0 : ℝ) < N2 k := by rw [N2_eq]; positivity

/-- `B(n, μ)` is an integer for `n ∈ ℤ²` and `μ = (α/(2p), β/(2p′))`. -/
lemma B_int_dual (α β : ℤ) (n : ℤ × ℤ) :
    ∃ z : ℤ, BB k ((n.1 : ℝ), (n.2 : ℝ)) ((α : ℝ) / N1 k, (β : ℝ) / N2 k) = z :=
  ⟨n.1 * α - n.2 * β, by
    simp only [Bf]; push_cast; field_simp [(N1_pos k).ne', (N2_pos k).ne']⟩

lemma cexp_pi_int (m : ℤ) : cexp (π * I * m) = (-1) ^ m := by
  rw [show (π : ℂ) * I * m = m * (π * I) by ring, Complex.exp_int_mul, Complex.exp_pi_mul_I]

/-- Lemma P237 (a), periodicity: `V̂_{x+λ} = V̂_x`, `Û_{x+λ} = (−1)^{λ₁+λ₂}·Û_x`. -/
lemma Vh_add_int (x : ℝ × ℝ) (l : ℤ × ℤ) (τ : ℂ) :
    Vh γ (x + ((l.1 : ℝ), (l.2 : ℝ))) τ = Vh γ x τ :=
  Phihat_add_int _ _ _ _ _ _ _ _ _

lemma Uh_add_int (x : ℝ × ℝ) (l : ℤ × ℤ) (τ : ℂ) :
    Uh γ (x + ((l.1 : ℝ), (l.2 : ℝ))) τ = (-1) ^ (l.1 + l.2) * Uh γ x τ := by
  simp only [Uh, Ph, Phihat_add_int]
  have hB : BB k (x + ((l.1 : ℝ), (l.2 : ℝ))) (b0 k) =
      BB k x (b0 k) + ((l.1 - l.2 : ℤ) : ℝ) / 2 := by
    simp only [Bf, b0, Prod.fst_add, Prod.snd_add]; push_cast
    field_simp [(N1_pos k).ne', (N2_pos k).ne']; ring
  have hm : ((-1 : ℂ) ^ (l.1 + l.2) = (-1) ^ (l.2 - l.1)) := by
    rw [show l.1 + l.2 = (l.2 - l.1) + 2 * l.1 by ring, zpow_add₀ (by norm_num), zpow_mul]
    simp
  have hE : cexp (-(2 * π * I * ((BB k x (b0 k) + ((l.1 - l.2 : ℤ) : ℝ) / 2 : ℝ) : ℂ))) =
      (-1) ^ (l.1 + l.2) * cexp (-(2 * π * I * BB k x (b0 k))) := by
    rw [hm, ← cexp_pi_int, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hB, hE, mul_assoc]

lemma star'_zero : star' (0 : ℝ × ℝ) = 0 := by simp [star']

/-- Lemma P237 (a), parity: `V̂` and `Û` are even in each coordinate. -/
lemma Vh_neg (x : ℝ × ℝ) (τ : ℂ) : Vh γ (-x) τ = Vh γ x τ := by
  simp only [Vh, Ph]
  conv_lhs => rw [show (0 : ℝ × ℝ) = -0 by simp]
  exact Phihat_neg _ _ _ _ _ _ _ _

lemma Vh_star (x : ℝ × ℝ) (τ : ℂ) : Vh γ (star' x) τ = Vh γ x τ := by
  simp only [Vh, Ph]
  conv_lhs => rw [← star'_zero]
  exact Phihat_star _ _ γ.symm _ _ _ _

lemma B_int_dual' (α β : ℤ) :
    ∀ n : ℤ × ℤ, ∃ z : ℤ, BB k ((n.1 : ℝ), (n.2 : ℝ)) ((α : ℝ) / N1 k, (β : ℝ) / N2 k) = z :=
  fun n ↦ B_int_dual α β n

lemma Uh_neg (x : ℝ × ℝ) (τ : ℂ) : Uh γ (-x) τ = Uh γ x τ := by
  have h1 : Ph γ (-x) (b0 k) τ = Ph γ x (-b0 k) τ := by
    simp only [Ph]; conv_lhs => rw [show b0 k = -(-b0 k) by simp]
    exact Phihat_neg _ _ _ _ _ _ _ _
  have h2 : -b0 k = b0 k + (((-1 : ℤ) : ℝ) / N1 k, ((-1 : ℤ) : ℝ) / N2 k) := by
    simp only [b0]; ext <;> simp <;> field_simp [(N1_pos k).ne', (N2_pos k).ne'] <;> ring
  have h3 := Phihat_shift_snd (N1 k) (N2 k) γ.c (-γ.T) γ.T x (b0 k) _ (B_int_dual' (-1) (-1)) τ
  simp only [Uh]
  rw [h1, h2, Ph, h3, ← Ph, ← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [Bf, b0, Prod.fst_neg, Prod.snd_neg]
  push_cast
  field_simp [(N1_pos k).ne', (N2_pos k).ne']
  ring

lemma Uh_star (x : ℝ × ℝ) (τ : ℂ) : Uh γ (star' x) τ = Uh γ x τ := by
  have h1 : Ph γ (star' x) (b0 k) τ = Ph γ x (star' (b0 k)) τ := by
    simp only [Ph]; conv_lhs => rw [show b0 k = star' (star' (b0 k)) by simp [star']]
    exact Phihat_star _ _ γ.symm _ _ _ _
  have h2 : star' (b0 k) = b0 k + (((-1 : ℤ) : ℝ) / N1 k, ((0 : ℤ) : ℝ) / N2 k) := by
    simp only [b0, star']; ext <;> simp; field_simp [(N1_pos k).ne']; ring
  have h3 := Phihat_shift_snd (N1 k) (N2 k) γ.c (-γ.T) γ.T x (b0 k) _ (B_int_dual' (-1) 0) τ
  simp only [Uh]
  rw [h1, h2, Ph, h3, ← Ph, ← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [Bf, b0, star']
  push_cast
  field_simp [(N1_pos k).ne', (N2_pos k).ne']
  ring

/-- Lemma P237 (a): `Û_x = 0` if `x₁ ∈ ½ + ℤ`. -/
lemma Uh_half_fst (x : ℝ × ℝ) (m : ℤ) (hx : x.1 = 1 / 2 + m) (τ : ℂ) : Uh γ x τ = 0 := by
  have e : star' x = x + (((-1 - 2 * m : ℤ) : ℝ), ((0 : ℤ) : ℝ)) := by
    simp only [star']; ext <;> simp [hx]; ring
  have := Uh_star γ x τ
  rw [e, Uh_add_int γ x (-1 - 2 * m, 0)] at this
  have h2 : ((-1 : ℂ) ^ ((-1 - 2 * m) + 0)) = -1 := by
    rw [add_zero, show -1 - 2 * m = -1 + 2 * (-m) by ring, zpow_add₀ (by norm_num), zpow_mul]
    simp
  simp only at this
  rw [h2] at this
  linear_combination -this / 2

/-- Lemma P237 (a): `Û_x = 0` if `x₂ ∈ ½ + ℤ`. -/
lemma Uh_half_snd (x : ℝ × ℝ) (m : ℤ) (hx : x.2 = 1 / 2 + m) (τ : ℂ) : Uh γ x τ = 0 := by
  have e : -star' x = x + (((0 : ℤ) : ℝ), ((-1 - 2 * m : ℤ) : ℝ)) := by
    simp only [star']; ext <;> simp [hx]; ring
  have := (Uh_neg γ (star' x) τ).trans (Uh_star γ x τ)
  rw [e, Uh_add_int γ x (0, -1 - 2 * m)] at this
  have h2 : ((-1 : ℂ) ^ (0 + (-1 - 2 * m))) = -1 := by
    rw [zero_add, show -1 - 2 * m = -1 + 2 * (-m) by ring, zpow_add₀ (by norm_num), zpow_mul]
    simp
  simp only at this
  rw [h2] at this
  linear_combination -this / 2

/-- An even class `a = (α/(2p), β/(2p′))`. -/
def ev (k : ℕ) (α β : ℤ) : ℝ × ℝ := ((α : ℝ) / N1 k, (β : ℝ) / N2 k)

/-- An odd class `y = (j/(4p), l/(4p′))` (`j`, `l` odd). -/
def od (k : ℕ) (j l : ℤ) : ℝ × ℝ := ((j : ℝ) / (2 * N1 k), (l : ℝ) / (2 * N2 k))


/-- Lemma P237 (b) for an even class: `Û_a(τ + 1) = e(Q(a))·Û_a(τ)`. -/
lemma Uh_T_even (α β : ℤ) (τ : ℂ) :
    Uh γ (ev k α β) (τ + 1) = cexp (2 * π * I * QQ k (ev k α β)) * Uh γ (ev k α β) τ := by
  have hw : ∀ n : ℤ × ℤ, ∃ z : ℤ, QQ k (ev k α β + ((n.1 : ℝ), (n.2 : ℝ))) - QQ k (ev k α β) -
      (BB k (ev k α β + ((n.1 : ℝ), (n.2 : ℝ))) 0 - BB k (ev k α β) 0) = z := fun n ↦
    ⟨α * n.1 - β * n.2 + (2 * k + 2) * n.1 ^ 2 - (2 * k + 1) * n.2 ^ 2, by
      simp only [Qf, Bf, ev, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
        N1_eq, N2_eq]
      push_cast
      field_simp
      ring⟩
  have := Phihat_T (N1 k) (N2 k) γ.c (-γ.T) γ.T (ev k α β) (b0 k) 0 hw τ
  simp only [Uh, Ph, this, add_zero]
  simp only [Bf, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero, ofReal_zero, neg_zero,
    Complex.exp_zero, mul_one]
  ring

lemma od_hw (j l : ℤ) (hj : Odd j) (hl : Odd l) (n : ℤ × ℤ) :
    ∃ z : ℤ, QQ k (od k j l + ((n.1 : ℝ), (n.2 : ℝ))) - QQ k (od k j l) -
      (BB k (od k j l + ((n.1 : ℝ), (n.2 : ℝ))) (b0 k) - BB k (od k j l) (b0 k)) = z := by
  obtain ⟨j', rfl⟩ := hj
  obtain ⟨l', rfl⟩ := hl
  refine ⟨j' * n.1 - l' * n.2 + (2 * k + 2) * n.1 ^ 2 - (2 * k + 1) * n.2 ^ 2, ?_⟩
  simp only [Qf, Bf, od, b0, Prod.fst_add, Prod.snd_add, N1_eq, N2_eq]
  push_cast
  field_simp
  ring

/-- Lemma P237 (b) for an odd class: `V̂_y(τ + 1) = e(Q(y))·Û_y(τ)`. -/
lemma Vh_T_odd (j l : ℤ) (hj : Odd j) (hl : Odd l) (τ : ℂ) :
    Vh γ (od k j l) (τ + 1) = cexp (2 * π * I * QQ k (od k j l)) * Uh γ (od k j l) τ := by
  have := Phihat_T (N1 k) (N2 k) γ.c (-γ.T) γ.T (od k j l) 0 (b0 k) (od_hw j l hj hl) τ
  simp only [Vh, Uh, Ph, this, zero_add]
  ring

/-- Lemma P237 (b) for an odd class: `Û_y(τ + 1) = e(Q(y))·V̂_y(τ)`. -/
lemma Uh_T_odd (j l : ℤ) (hj : Odd j) (hl : Odd l) (τ : ℂ) :
    Uh γ (od k j l) (τ + 1) = cexp (2 * π * I * QQ k (od k j l)) * Vh γ (od k j l) τ := by
  have h1 := Phihat_T (N1 k) (N2 k) γ.c (-γ.T) γ.T (od k j l) (b0 k) (b0 k) (od_hw j l hj hl) τ
  have h2b : b0 k + b0 k = 0 + (((1 : ℤ) : ℝ) / N1 k, ((1 : ℤ) : ℝ) / N2 k) := by
    simp only [b0]; ext <;> simp <;> field_simp [(N1_pos k).ne', (N2_pos k).ne'] <;> ring
  have h2 := Phihat_shift_snd (N1 k) (N2 k) γ.c (-γ.T) γ.T (od k j l) 0 _
    (B_int_dual' 1 1) τ
  simp only [Vh, Uh, Ph, h1, h2b, h2]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [Bf, Qf, od, b0]
  push_cast
  field_simp [(N1_pos k).ne', (N2_pos k).ne']
  ring

/-- The odd classes `−b + P`, `P ∈ A⁻¹ℤ²/ℤ²`: `((2j − 1)/(4p), (2l − 1)/(4p′))`. -/
def yc (k : ℕ) (j : Fin (N1 k)) (l : Fin (N2 k)) : ℝ × ℝ :=
  -b0 k + (((j : ℕ) : ℝ) / N1 k, ((l : ℕ) : ℝ) / N2 k)

lemma Bf_comm (P P' : ℝ) (x y : ℝ × ℝ) : Bf P P' x y = Bf P P' y x := by simp [Bf]; ring

/-- Lemma P237 (d) for an even class (the first display):
`Û_a(−1/τ) = (4pp′)^{−1/2}·Σ_{y′} e(B(y′, a))·V̂_{y′}(τ)`. -/
lemma Uh_S_even (α β : ℤ) (τ : ℂ) (hτ : 0 < τ.im) :
    Uh γ (ev k α β) (-1 / τ) = 1 / (√((N1 k : ℝ) * N2 k) : ℂ) *
      ∑ j : Fin (N1 k), ∑ l : Fin (N2 k),
        cexp (2 * π * I * BB k (yc k j l) (ev k α β)) * Vh γ (yc k j l) τ := by
  simp only [Uh, Ph, Vh]
  rw [Phihat_S (N1 k) (N2 k) γ.cont γ.onQ (ev k α β) (b0 k) τ hτ]
  have h : ∀ (j : Fin (N1 k)) (l : Fin (N2 k)),
      Phihat (N1 k) (N2 k) γ.c (-γ.T) γ.T (yc k j l) (ev k α β) τ =
        cexp (2 * π * I * BB k (yc k j l) (ev k α β)) *
          Phihat (N1 k) (N2 k) γ.c (-γ.T) γ.T (yc k j l) 0 τ := fun j l ↦ by
    have := Phihat_shift_snd (N1 k) (N2 k) γ.c (-γ.T) γ.T (yc k j l) 0 _ (B_int_dual' α β) τ
    rw [zero_add] at this
    exact this
  simp only [yc] at h ⊢
  simp_rw [h]
  rw [← mul_assoc, mul_div_assoc', ← Complex.exp_add]
  simp

/-- Lemma P237 (d) for an odd class (the first display):
`Û_y(−1/τ) = (4pp′)^{−1/2}·Σ_{y′} e(B(y, y′))·Û_{y′}(τ)`. -/
lemma Uh_S_odd (j l : ℤ) (hj : Odd j) (hl : Odd l) (τ : ℂ) (hτ : 0 < τ.im) :
    Uh γ (od k j l) (-1 / τ) = 1 / (√((N1 k : ℝ) * N2 k) : ℂ) *
      ∑ j' : Fin (N1 k), ∑ l' : Fin (N2 k),
        cexp (2 * π * I * BB k (od k j l) (yc k j' l')) * Uh γ (yc k j' l') τ := by
  obtain ⟨j₀, rfl⟩ := hj
  obtain ⟨l₀, rfl⟩ := hl
  have hμ : od k (2 * j₀ + 1) (2 * l₀ + 1) = b0 k + ev k j₀ l₀ := by
    simp only [od, b0, ev]; ext <;> simp <;> field_simp [(N1_pos k).ne', (N2_pos k).ne'] <;> ring
  simp only [Uh, Ph]
  rw [Phihat_S (N1 k) (N2 k) γ.cont γ.onQ _ (b0 k) τ hτ]
  have h : ∀ (j' : Fin (N1 k)) (l' : Fin (N2 k)),
      Phihat (N1 k) (N2 k) γ.c (-γ.T) γ.T (yc k j' l') (od k (2 * j₀ + 1) (2 * l₀ + 1)) τ =
        cexp (2 * π * I * BB k (od k (2 * j₀ + 1) (2 * l₀ + 1)) (yc k j' l')) *
          (cexp (-(2 * π * I * BB k (yc k j' l') (b0 k))) *
            Phihat (N1 k) (N2 k) γ.c (-γ.T) γ.T (yc k j' l') (b0 k) τ) := fun j' l' ↦ by
    rw [hμ, Phihat_shift_snd (N1 k) (N2 k) γ.c (-γ.T) γ.T (yc k j' l') (b0 k) (ev k j₀ l₀)
      (B_int_dual' j₀ l₀) τ, ← mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [BB, Bf, Prod.fst_add, Prod.snd_add]
    push_cast; ring
  simp only [yc] at h ⊢
  simp_rw [h]
  rw [← mul_assoc, mul_div_assoc', ← Complex.exp_add]
  simp

/-- Folding a sum over the odd residues `2j − 1` (`j < 2h`) modulo `4h` into pairs `±(2i + 1)`. -/
lemma fold_odd (h : ℕ) (F : ℤ → ℂ) (hF : ∀ m, F (m + 4 * h) = F m) :
    ∑ j : Fin (2 * h), F (2 * (j : ℕ) - 1) =
      ∑ i : Fin h, (F (2 * (i : ℕ) + 1) + F (-(2 * (i : ℕ) + 1))) := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ F (2 * (j : ℤ) - 1)),
    Fin.sum_univ_eq_sum_range (fun i ↦ F (2 * (i : ℤ) + 1) + F (-(2 * (i : ℤ) + 1)))]
  have e1 : ∑ j ∈ Finset.range (2 * h), F (2 * (j : ℤ) - 1) =
      ∑ j ∈ Finset.range (2 * h), F (2 * (j : ℤ) + 1) := by
    have a := Finset.sum_range_succ (fun j : ℕ ↦ F (2 * (j : ℤ) - 1)) (2 * h)
    have b := Finset.sum_range_succ' (fun j : ℕ ↦ F (2 * (j : ℤ) - 1)) (2 * h)
    have c : F (2 * ((2 * h : ℕ) : ℤ) - 1) = F (2 * ((0 : ℕ) : ℤ) - 1) :=
      (congrArg F (by push_cast; ring)).trans (hF _)
    rw [c] at a
    have := a.symm.trans b
    simp only [add_left_inj] at this
    rw [this]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; push_cast; ring
  rw [e1, Finset.sum_add_distrib, two_mul, Finset.sum_range_add]
  congr 1
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  refine (congrArg F ?_).trans (hF _)
  have : ((h - 1 - i : ℕ) : ℤ) = h - 1 - i := by omega
  push_cast [this]
  ring

lemma fold_odd' (N h : ℕ) (hN : N = 2 * h) (F : ℤ → ℂ) (hF : ∀ m, F (m + 4 * h) = F m) :
    ∑ j : Fin N, F (2 * (j : ℕ) - 1) =
      ∑ i : Fin h, (F (2 * (i : ℕ) + 1) + F (-(2 * (i : ℕ) + 1))) := by
  subst hN; exact fold_odd h F hF

lemma fold2 (N1' N2' h1 h2 : ℕ) (e1 : N1' = 2 * h1) (e2 : N2' = 2 * h2) (F : ℤ → ℤ → ℂ)
    (hF1 : ∀ m n, F (m + 4 * h1) n = F m n) (hF2 : ∀ m n, F m (n + 4 * h2) = F m n) :
    ∑ j : Fin N1', ∑ l : Fin N2', F (2 * (j : ℕ) - 1) (2 * (l : ℕ) - 1) =
      ∑ i : Fin h1, ∑ t : Fin h2,
        (F (2 * (i : ℕ) + 1) (2 * (t : ℕ) + 1) + F (-(2 * (i : ℕ) + 1)) (2 * (t : ℕ) + 1) +
          F (2 * (i : ℕ) + 1) (-(2 * (t : ℕ) + 1)) +
          F (-(2 * (i : ℕ) + 1)) (-(2 * (t : ℕ) + 1))) := by
  simp_rw [fold_odd' N2' h2 e2 (F _) (hF2 _)]
  rw [Finset.sum_comm]
  rw [Finset.sum_comm (γ := Fin h1)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [fold_odd' N1' h1 e1 (fun m ↦ F m (2 * (t : ℕ) + 1) + F m (-(2 * (t : ℕ) + 1)))
    (fun m ↦ by simp only [hF1])]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

lemma two_cos_exp (θ : ℝ) : cexp (θ * I) + cexp (-θ * I) = 2 * (Real.cos θ : ℂ) := by
  rw [Complex.ofReal_cos, Complex.two_cos]

lemma four_phase (x y : ℝ) :
    cexp (2 * π * I * (x - y : ℝ)) + cexp (2 * π * I * (-x - y : ℝ)) +
      cexp (2 * π * I * (x + y : ℝ)) + cexp (2 * π * I * (-x + y : ℝ)) =
      4 * (Real.cos (2 * π * x) : ℂ) * Real.cos (2 * π * y) := by
  have h1 := two_cos_exp (2 * π * x)
  have h2 := two_cos_exp (2 * π * y)
  have e : ∀ u w : ℝ, cexp (2 * π * I * (u + w : ℝ)) = cexp ((2 * π * u : ℝ) * I) *
      cexp ((2 * π * w : ℝ) * I) := fun u w ↦ by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [show x - y = x + -y by ring, show -x - y = -x + -y by ring, e, e, e, e]
  have hn : ∀ u : ℝ, cexp ((2 * π * -u : ℝ) * I) = cexp (-(2 * π * u : ℝ) * I) := fun u ↦ by
    congr 1; push_cast; ring
  rw [hn, hn, show (4 : ℂ) * (Real.cos (2 * π * x) : ℂ) * Real.cos (2 * π * y) =
    (2 * (Real.cos (2 * π * x) : ℂ)) * (2 * Real.cos (2 * π * y)) by ring, ← h1, ← h2]
  ring

lemma yc_eq (j : Fin (N1 k)) (l : Fin (N2 k)) :
    yc k j l = od k (2 * (j : ℕ) - 1) (2 * (l : ℕ) - 1) := by
  simp only [yc, od, b0]; ext <;> simp <;> field_simp [(N1_pos k).ne', (N2_pos k).ne'] <;> ring

lemma od_neg_fst (m n : ℤ) : od k (-m) n = star' (od k m n) := by
  simp [od, star', neg_div]
lemma od_neg_snd (m n : ℤ) : od k m (-n) = -star' (od k m n) := by
  simp [od, star', neg_div]
lemma od_neg (m n : ℤ) : od k (-m) (-n) = -od k m n := by
  ext <;> simp [od, neg_div]

lemma od_add_fst (m n : ℤ) :
    od k (m + 4 * ((2 * k + 2 : ℕ) : ℤ)) n = od k m n + (((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ)) := by
  simp only [od]; ext
  · simp [N1_eq]; field_simp
  · simp
lemma od_add_snd (m n : ℤ) :
    od k m (n + 4 * ((2 * k + 1 : ℕ) : ℤ)) = od k m n + (((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ)) := by
  simp only [od]; ext
  · simp
  · simp [N2_eq]; field_simp; ring

lemma sqrt_N (k : ℕ) : √((N1 k : ℝ) * N2 k) = 2 * √((2 * k + 2) * (2 * k + 1)) := by
  rw [N1_eq, N2_eq, show (4 * (k : ℝ) + 4) * (4 * k + 2) = 2 ^ 2 * ((2 * k + 2) * (2 * k + 1))
    by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

/-- The summand `e(B(y, a))·V̂_y(τ)` at the odd class `y = (m/(4p), n/(4p′))`. -/
def Fe (α β : ℤ) (τ : ℂ) (m n : ℤ) : ℂ :=
  cexp (2 * π * I * BB k (od k m n) (ev k α β)) * Vh γ (od k m n) τ

lemma BB_od_ev (α β m n : ℤ) : BB k (od k m n) (ev k α β) =
    (m * α / (2 * N1 k) - n * β / (2 * N2 k) : ℝ) := by
  simp only [Bf, od, ev]; field_simp [(N1_pos k).ne', (N2_pos k).ne']

lemma Fe_add_fst (α β : ℤ) (τ : ℂ) (m n : ℤ) :
    Fe γ α β τ (m + 4 * ((2 * k + 2 : ℕ) : ℤ)) n = Fe γ α β τ m n := by
  rw [Fe, Fe, BB_od_ev, BB_od_ev, od_add_fst, Vh_add_int γ _ (1, 0)]
  congr 1
  rw [show ((m + 4 * ((2 * k + 2 : ℕ) : ℤ) : ℤ) : ℝ) * α / (2 * N1 k) - n * β / (2 * N2 k) =
    (m * α / (2 * N1 k) - n * β / (2 * N2 k) : ℝ) + ((α : ℤ) : ℝ) by
      rw [N1_eq]; push_cast; field_simp; ring]
  push_cast
  rw [mul_add, Complex.exp_add, cexp_int, mul_one]

lemma Fe_add_snd (α β : ℤ) (τ : ℂ) (m n : ℤ) :
    Fe γ α β τ m (n + 4 * ((2 * k + 1 : ℕ) : ℤ)) = Fe γ α β τ m n := by
  rw [Fe, Fe, BB_od_ev, BB_od_ev, od_add_snd, Vh_add_int γ _ (0, 1)]
  congr 1
  rw [show (m : ℝ) * α / (2 * N1 k) - ((n + 4 * ((2 * k + 1 : ℕ) : ℤ) : ℤ) : ℝ) * β / (2 * N2 k) =
    (m * α / (2 * N1 k) - n * β / (2 * N2 k) : ℝ) + ((-β : ℤ) : ℝ) by
      rw [N2_eq]; push_cast; field_simp; ring]
  rw [ofReal_add, mul_add, Complex.exp_add, ofReal_intCast, cexp_int, mul_one]

/-- Lemma P237 (d) for an even class, in the cosine form (the second display). -/
theorem Uh_S_even_cos (α β : ℤ) (τ : ℂ) (hτ : 0 < τ.im) :
    Uh γ (ev k α β) (-1 / τ) = 2 / (√((2 * k + 2) * (2 * k + 1) : ℝ) : ℂ) *
      ∑ i : Fin (2 * k + 2), ∑ t : Fin (2 * k + 1),
        (Real.cos (π * α * (2 * (i : ℕ) + 1) / (2 * (2 * k + 2))) : ℂ) *
          Real.cos (π * β * (2 * (t : ℕ) + 1) / (2 * (2 * k + 1))) *
          Vh γ (od k (2 * (i : ℕ) + 1) (2 * (t : ℕ) + 1)) τ := by
  have hS : Uh γ (ev k α β) (-1 / τ) = 1 / (√((N1 k : ℝ) * N2 k) : ℂ) *
      ∑ j : Fin (N1 k), ∑ l : Fin (N2 k), Fe γ α β τ (2 * (j : ℕ) - 1) (2 * (l : ℕ) - 1) := by
    rw [Uh_S_even γ α β τ hτ]; simp_rw [yc_eq]; rfl
  rw [hS]
  rw [fold2 (N1 k) (N2 k) (2 * k + 2) (2 * k + 1) (by simp [N1]; ring) (by simp [N2]; ring)
    (Fe γ α β τ) (Fe_add_fst γ α β τ) (Fe_add_snd γ α β τ)]
  rw [sqrt_N, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  set m : ℤ := 2 * (i : ℕ) + 1
  set n : ℤ := 2 * (t : ℕ) + 1
  have hV1 : Vh γ (od k (-m) n) τ = Vh γ (od k m n) τ := by rw [od_neg_fst, Vh_star]
  have hV2 : Vh γ (od k m (-n)) τ = Vh γ (od k m n) τ := by rw [od_neg_snd, Vh_neg, Vh_star]
  have hV3 : Vh γ (od k (-m) (-n)) τ = Vh γ (od k m n) τ := by rw [od_neg, Vh_neg]
  simp only [Fe, hV1, hV2, hV3, BB_od_ev]
  have h4 := four_phase (m * α / (2 * N1 k)) (n * β / (2 * N2 k))
  push_cast at h4 ⊢
  rw [← add_mul, ← add_mul, ← add_mul]
  rw [show (-(m : ℂ)) * α / (2 * N1 k) - n * β / (2 * N2 k) =
      -(m * α / (2 * N1 k)) - n * β / (2 * N2 k) by ring,
    show (m : ℂ) * α / (2 * N1 k) - -(n : ℂ) * β / (2 * N2 k) =
      m * α / (2 * N1 k) + n * β / (2 * N2 k) by ring,
    show (-(m : ℂ)) * α / (2 * N1 k) - -(n : ℂ) * β / (2 * N2 k) =
      -(m * α / (2 * N1 k)) + n * β / (2 * N2 k) by ring, h4]
  have c1 : 2 * π * ((m : ℝ) * α / (2 * N1 k)) = π * α * (2 * (i : ℕ) + 1) / (2 * (2 * k + 2)) := by
    simp only [m, N1_eq]; push_cast; field_simp; ring
  have c2 : 2 * π * ((n : ℝ) * β / (2 * N2 k)) = π * β * (2 * (t : ℕ) + 1) / (2 * (2 * k + 1)) := by
    simp only [n, N2_eq]; push_cast; field_simp; ring
  have c1' : (2 * π * ((m : ℂ) * α / (2 * N1 k)) : ℂ) =
      π * α * (2 * ((i : ℕ) : ℂ) + 1) / (2 * (2 * k + 2)) := by exact_mod_cast c1
  have c2' : (2 * π * ((n : ℂ) * β / (2 * N2 k)) : ℂ) =
      π * β * (2 * ((t : ℕ) : ℂ) + 1) / (2 * (2 * k + 1)) := by exact_mod_cast c2
  rw [c1', c2']
  have : (√((2 * k + 2) * (2 * k + 1) : ℝ) : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero]; positivity
  field_simp
  ring

/-- The summand `e(B(y, y′))·Û_{y′}(τ)` at `y′ = (m/(4p), n/(4p′))`. -/
def Fo (j l : ℤ) (τ : ℂ) (m n : ℤ) : ℂ :=
  cexp (2 * π * I * BB k (od k j l) (od k m n)) * Uh γ (od k m n) τ

lemma BB_od_od (j l m n : ℤ) : BB k (od k j l) (od k m n) =
    (j * m / (4 * N1 k) - l * n / (4 * N2 k) : ℝ) := by
  simp only [Bf, od]; field_simp [(N1_pos k).ne', (N2_pos k).ne']; ring

lemma negpow_odd {j : ℤ} (hj : Odd j) : ((-1 : ℂ) ^ j) = -1 := by
  obtain ⟨a, rfl⟩ := hj
  rw [zpow_add₀ (by norm_num), zpow_mul]; simp

lemma Fo_add_fst (j l : ℤ) (hj : Odd j) (τ : ℂ) (m n : ℤ) :
    Fo γ j l τ (m + 4 * ((2 * k + 2 : ℕ) : ℤ)) n = Fo γ j l τ m n := by
  rw [Fo, Fo, BB_od_od, BB_od_od, od_add_fst, Uh_add_int γ _ (1, 0)]
  rw [show (j : ℝ) * ((m + 4 * ((2 * k + 2 : ℕ) : ℤ) : ℤ) : ℝ) / (4 * N1 k) - l * n / (4 * N2 k) =
    (j * m / (4 * N1 k) - l * n / (4 * N2 k) : ℝ) + j / 2 by
      rw [N1_eq]; push_cast; field_simp; ring]
  rw [ofReal_add, mul_add, Complex.exp_add]
  have h1 : cexp (2 * π * I * ((j / 2 : ℝ) : ℂ)) = -1 := by
    rw [← negpow_odd hj, ← cexp_pi_int]; congr 1; push_cast; ring
  rw [h1, show ((1 : ℤ) + (0 : ℤ)) = 1 by norm_num, zpow_one]
  ring

lemma Fo_add_snd (j l : ℤ) (hl : Odd l) (τ : ℂ) (m n : ℤ) :
    Fo γ j l τ m (n + 4 * ((2 * k + 1 : ℕ) : ℤ)) = Fo γ j l τ m n := by
  rw [Fo, Fo, BB_od_od, BB_od_od, od_add_snd, Uh_add_int γ _ (0, 1)]
  rw [show (j : ℝ) * m / (4 * N1 k) - l * ((n + 4 * ((2 * k + 1 : ℕ) : ℤ) : ℤ) : ℝ) / (4 * N2 k) =
    (j * m / (4 * N1 k) - l * n / (4 * N2 k) : ℝ) + (-l) / 2 by
      rw [N2_eq]; push_cast; field_simp; ring]
  rw [ofReal_add, mul_add, Complex.exp_add]
  have h1 : cexp (2 * π * I * (((-l) / 2 : ℝ) : ℂ)) = -1 := by
    rw [← negpow_odd hl.neg, ← cexp_pi_int]; congr 1; push_cast; ring
  rw [h1, show ((0 : ℤ) + (1 : ℤ)) = 1 by norm_num, zpow_one]
  ring

/-- Lemma P237 (d) for an odd class, in the cosine form (the second display). -/
theorem Uh_S_odd_cos (j l : ℤ) (hj : Odd j) (hl : Odd l) (τ : ℂ) (hτ : 0 < τ.im) :
    Uh γ (od k j l) (-1 / τ) = 2 / (√((2 * k + 2) * (2 * k + 1) : ℝ) : ℂ) *
      ∑ i : Fin (2 * k + 2), ∑ t : Fin (2 * k + 1),
        (Real.cos (π * j * (2 * (i : ℕ) + 1) / (4 * (2 * k + 2))) : ℂ) *
          Real.cos (π * l * (2 * (t : ℕ) + 1) / (4 * (2 * k + 1))) *
          Uh γ (od k (2 * (i : ℕ) + 1) (2 * (t : ℕ) + 1)) τ := by
  have hS : Uh γ (od k j l) (-1 / τ) = 1 / (√((N1 k : ℝ) * N2 k) : ℂ) *
      ∑ j' : Fin (N1 k), ∑ l' : Fin (N2 k), Fo γ j l τ (2 * (j' : ℕ) - 1) (2 * (l' : ℕ) - 1) := by
    rw [Uh_S_odd γ j l hj hl τ hτ]; simp_rw [yc_eq]; rfl
  rw [hS, fold2 (N1 k) (N2 k) (2 * k + 2) (2 * k + 1) (by simp [N1]; ring) (by simp [N2]; ring)
    (Fo γ j l τ) (Fo_add_fst γ j l hj τ) (Fo_add_snd γ j l hl τ)]
  rw [sqrt_N, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  set m : ℤ := 2 * (i : ℕ) + 1
  set n : ℤ := 2 * (t : ℕ) + 1
  have hU1 : Uh γ (od k (-m) n) τ = Uh γ (od k m n) τ := by rw [od_neg_fst, Uh_star]
  have hU2 : Uh γ (od k m (-n)) τ = Uh γ (od k m n) τ := by rw [od_neg_snd, Uh_neg, Uh_star]
  have hU3 : Uh γ (od k (-m) (-n)) τ = Uh γ (od k m n) τ := by rw [od_neg, Uh_neg]
  simp only [Fo, hU1, hU2, hU3, BB_od_od]
  have h4 := four_phase (j * m / (4 * N1 k)) (l * n / (4 * N2 k))
  push_cast at h4 ⊢
  rw [← add_mul, ← add_mul, ← add_mul]
  rw [show (j : ℂ) * -(m : ℂ) / (4 * N1 k) - l * n / (4 * N2 k) =
      -(j * m / (4 * N1 k)) - l * n / (4 * N2 k) by ring,
    show (j : ℂ) * m / (4 * N1 k) - l * -(n : ℂ) / (4 * N2 k) =
      j * m / (4 * N1 k) + l * n / (4 * N2 k) by ring,
    show (j : ℂ) * -(m : ℂ) / (4 * N1 k) - l * -(n : ℂ) / (4 * N2 k) =
      -(j * m / (4 * N1 k)) + l * n / (4 * N2 k) by ring, h4]
  have c1' : (2 * π * ((j : ℂ) * m / (4 * N1 k)) : ℂ) =
      π * j * (2 * ((i : ℕ) : ℂ) + 1) / (4 * (2 * k + 2)) := by
    simp only [m]; push_cast; rw [show ((N1 k : ℕ) : ℂ) = 4 * k + 4 by simp [N1]]; field_simp; ring
  have c2' : (2 * π * ((l : ℂ) * n / (4 * N2 k)) : ℂ) =
      π * l * (2 * ((t : ℕ) : ℂ) + 1) / (4 * (2 * k + 1)) := by
    have h1 : (4 * (k : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : 4 * k + 2 ≠ 0)
    have h2 : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
    simp only [n]; push_cast; rw [show ((N2 k : ℕ) : ℂ) = 4 * k + 2 by simp [N2]]; field_simp; ring
  rw [c1', c2']
  have : (√((2 * k + 2) * (2 * k + 1) : ℝ) : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero]; positivity
  field_simp
  ring

/-- Block III: `𝔴_{j,l} = Û_{j,l} − (−1)^{(p′−l)/2}·Û_{j,2p′−l}`, `j = 2i + 1`, `l = 2t + 1`. -/
def ww (i : Fin (2 * k + 2)) (t : Fin k) (τ : ℂ) : ℂ :=
  Uh γ (od k (2 * (i : ℕ) + 1) (2 * (t : ℕ) + 1)) τ -
    (-1) ^ (k - (t : ℕ)) * Uh γ (od k (2 * (i : ℕ) + 1) (2 * ((2 * k - (t : ℕ) : ℕ) : ℤ) + 1)) τ

/-- The odd law of Lemma P237 (d) with the matrices `K₁ = KcP p`, `K₁′ = KcP p′`. -/
lemma Uh_S_odd_mat (i : Fin (2 * k + 2)) (u : Fin (2 * k + 1)) (τ : ℂ) (hτ : 0 < τ.im) :
    Uh γ (od k (2 * (i : ℕ) + 1) (2 * (u : ℕ) + 1)) (-1 / τ) =
      2 / (√((2 * k + 2) * (2 * k + 1) : ℝ) : ℂ) * ∑ i' : Fin (2 * k + 2), ∑ u' : Fin (2 * k + 1),
        (K1 k i i' : ℂ) * (KcP (2 * k + 1) u u' : ℂ) *
          Uh γ (od k (2 * (i' : ℕ) + 1) (2 * (u' : ℕ) + 1)) τ := by
  have hj : Odd (2 * ((i : ℕ) : ℤ) + 1) := ⟨(i : ℕ), rfl⟩
  have hl : Odd (2 * ((u : ℕ) : ℤ) + 1) := ⟨(u : ℕ), rfl⟩
  have := Uh_S_odd_cos γ (2 * ((i : ℕ) : ℤ) + 1) (2 * ((u : ℕ) : ℤ) + 1) hj hl τ hτ
  rw [this]
  have c1 : ∀ i' : Fin (2 * k + 2), Real.cos (π * ((2 * ((i : ℕ) : ℤ) + 1 : ℤ) : ℝ) *
      (2 * ((i' : ℕ) : ℝ) + 1) / (4 * (2 * k + 2))) = K1 k i i' := fun i' ↦ by
    simp only [K1, KcP]; congr 1; push_cast; ring
  have c2 : ∀ u' : Fin (2 * k + 1), Real.cos (π * ((2 * ((u : ℕ) : ℤ) + 1 : ℤ) : ℝ) *
      (2 * ((u' : ℕ) : ℝ) + 1) / (4 * (2 * k + 1))) = KcP (2 * k + 1) u u' := fun u' ↦ by
    simp only [KcP]; congr 1; push_cast; ring
  simp only [c1, c2]

lemma sum_Vm (t : Fin k) (f : Fin (2 * k + 1) → ℂ) :
    ∑ u : Fin (2 * k + 1), (Vm k u t : ℂ) * f u =
      f ⟨t, by omega⟩ - (-1) ^ (k - (t : ℕ)) * f ⟨2 * k - t, by omega⟩ := by
  simp only [Vm, ofReal_add, add_mul, Finset.sum_add_distrib]
  have h1 : ∑ u : Fin (2 * k + 1), ((if (u : ℕ) = t then (1 : ℝ) else 0 : ℝ) : ℂ) * f u =
      f ⟨t, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨t, by omega⟩]
    · simp
    · intro b _ hb; rw [ite_eq_right (fun h ↦ hb (Fin.ext h))]; simp
    · simp
  have h2 : ∑ u : Fin (2 * k + 1),
      ((if (u : ℕ) = 2 * k - (t : ℕ) then -(-1) ^ (k - (t : ℕ)) else 0 : ℝ) : ℂ) * f u =
      -(-1) ^ (k - (t : ℕ)) * f ⟨2 * k - t, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨2 * k - t, by omega⟩]
    · simp
    · intro b _ hb; rw [ite_eq_right (fun h ↦ hb (Fin.ext h))]; simp
    · simp
  rw [h1, h2]; ring

lemma ww_eq_sum (i : Fin (2 * k + 2)) (t : Fin k) (τ : ℂ) :
    ww γ i t τ = ∑ u : Fin (2 * k + 1), (Vm k u t : ℂ) *
      Uh γ (od k (2 * (i : ℕ) + 1) (2 * (u : ℕ) + 1)) τ := by
  rw [sum_Vm, ww]

lemma keyR (t : Fin k) (u' : Fin (2 * k + 1)) :
    ∑ u : Fin (2 * k + 1), Vm k u t * KcP (2 * k + 1) u u' =
      ∑ t' : Fin k, K2 k t t' * Vm k u' t' := by
  have h := congrFun (congrFun (KcP_mul_Vm k) u') t
  rw [Matrix.mul_apply, Matrix.mul_apply] at h
  have e1 : ∑ u : Fin (2 * k + 1), Vm k u t * KcP (2 * k + 1) u u' =
      ∑ u, KcP (2 * k + 1) u' u * Vm k u t :=
    Finset.sum_congr rfl fun u _ ↦ by rw [KcP_symm, mul_comm]
  have e2 : ∑ t' : Fin k, K2 k t t' * Vm k u' t' = ∑ t', Vm k u' t' * K2 k t' t :=
    Finset.sum_congr rfl fun t' _ ↦ by
      have h2 := congrFun (congrFun (K2_symm k) t') t
      rw [Matrix.transpose_apply] at h2
      rw [h2, mul_comm]
  rw [e1, e2, h]

lemma keyC (t : Fin k) (u' : Fin (2 * k + 1)) :
    ∑ u : Fin (2 * k + 1), (Vm k u t : ℂ) * (KcP (2 * k + 1) u u' : ℂ) =
      ∑ t' : Fin k, (K2 k t t' : ℂ) * (Vm k u' t' : ℂ) := by
  have := congrArg (fun x : ℝ ↦ (x : ℂ)) (keyR t u')
  simp only [ofReal_sum, ofReal_mul] at this
  exact this

/-- **Theorem 219 (c)** for the completed functions: `𝔴(−1/τ) = K·𝔴(τ)`. -/
theorem ww_S (i : Fin (2 * k + 2)) (t : Fin k) (τ : ℂ) (hτ : 0 < τ.im) :
    ww γ i t (-1 / τ) = ∑ i' : Fin (2 * k + 2), ∑ t' : Fin k,
      (Kmat k (i, t) (i', t') : ℂ) * ww γ i' t' τ := by
  set c : ℂ := 2 / (√((2 * k + 2) * (2 * k + 1) : ℝ) : ℂ)
  set U : Fin (2 * k + 2) → Fin (2 * k + 1) → ℂ :=
    fun i' u' ↦ Uh γ (od k (2 * (i' : ℕ) + 1) (2 * (u' : ℕ) + 1)) τ
  have hK : ∀ i' t', (Kmat k (i, t) (i', t') : ℂ) = c * (K1 k i i' : ℂ) * (K2 k t t' : ℂ) := by
    intro i' t'
    simp only [c, Kmat, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
    push_cast; ring
  calc ww γ i t (-1 / τ)
      = ∑ u : Fin (2 * k + 1), (Vm k u t : ℂ) *
          (c * ∑ i' : Fin (2 * k + 2), ∑ u' : Fin (2 * k + 1),
            (K1 k i i' : ℂ) * (KcP (2 * k + 1) u u' : ℂ) * U i' u') := by
        rw [ww_eq_sum]
        exact Finset.sum_congr rfl fun u _ ↦ by rw [Uh_S_odd_mat γ i u τ hτ]
    _ = c * ∑ i' : Fin (2 * k + 2), (K1 k i i' : ℂ) * ∑ u' : Fin (2 * k + 1),
          (∑ u : Fin (2 * k + 1), (Vm k u t : ℂ) * (KcP (2 * k + 1) u u' : ℂ)) * U i' u' := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i' _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u' _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
        ring
    _ = c * ∑ i' : Fin (2 * k + 2), (K1 k i i' : ℂ) * ∑ t' : Fin k, (K2 k t t' : ℂ) *
          ∑ u' : Fin (2 * k + 1), (Vm k u' t' : ℂ) * U i' u' := by
        simp only [keyC]
        refine congrArg (c * ·) (Finset.sum_congr rfl fun i' _ ↦ congrArg (_ * ·) ?_)
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t' _ ↦ Finset.sum_congr rfl fun u' _ ↦ by ring
    _ = ∑ i' : Fin (2 * k + 2), ∑ t' : Fin k, (Kmat k (i, t) (i', t') : ℂ) * ww γ i' t' τ := by
        simp only [hK, ww_eq_sum γ, U, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun t' _ ↦
          Finset.sum_congr rfl fun u' _ ↦ by ring

/-- Block I: `u_{α,β} = Û_a` for `a = (α/(2p), β/(2p′))`, `β = 2b + 1`. -/
def uh (α : Fin (2 * k + 2)) (b : Fin k) (τ : ℂ) : ℂ :=
  Uh γ (ev k (α : ℕ) (2 * (b : ℕ) + 1)) τ

/-- Block II: `𝔳_{j,l} = V̂_{j,l} − V̂_{j,2p′−l}`, `j = 2i + 1`, `l = 2t + 1`. -/
def vv (i : Fin (2 * k + 2)) (t : Fin k) (τ : ℂ) : ℂ :=
  Vh γ (od k (2 * (i : ℕ) + 1) (2 * (t : ℕ) + 1)) τ -
    Vh γ (od k (2 * (i : ℕ) + 1) (2 * ((2 * k - (t : ℕ) : ℕ) : ℤ) + 1)) τ

/-- Splitting `Fin (2k + 1)` into `t < k`, `k` and `2k − t`. -/
lemma sum_fin_split (f : ℕ → ℂ) :
    ∑ u : Fin (2 * k + 1), f u = ∑ t : Fin k, f t + f k + ∑ t : Fin k, f (2 * k - t) := by
  rw [Fin.sum_univ_eq_sum_range f, Fin.sum_univ_eq_sum_range f,
    Fin.sum_univ_eq_sum_range (fun t ↦ f (2 * k - t)),
    show 2 * k + 1 = (k + 1) + k by ring, Finset.sum_range_add, Finset.sum_range_succ]
  congr 1
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Finset.mem_range] at ht
  congr 1; omega

lemma cos_odd_mid (b : ℕ) :
    Real.cos (π * ((2 * b + 1 : ℕ) : ℝ) * (2 * (k : ℝ) + 1) / (2 * (2 * k + 1))) = 0 := by
  rw [Real.cos_eq_zero_iff]
  refine ⟨b, ?_⟩
  push_cast
  field_simp

lemma cos_odd_refl (b t : ℕ) (ht : t ≤ 2 * k) :
    Real.cos (π * ((2 * b + 1 : ℕ) : ℝ) * (2 * ((2 * k - t : ℕ) : ℝ) + 1) / (2 * (2 * k + 1))) =
      -Real.cos (π * ((2 * b + 1 : ℕ) : ℝ) * (2 * (t : ℝ) + 1) / (2 * (2 * k + 1))) := by
  rw [show π * ((2 * b + 1 : ℕ) : ℝ) * (2 * ((2 * k - t : ℕ) : ℝ) + 1) / (2 * (2 * k + 1)) =
      ((2 * b + 1 : ℕ) : ℝ) * π - π * ((2 * b + 1 : ℕ) : ℝ) * (2 * (t : ℝ) + 1) / (2 * (2 * k + 1))
    by rw [Nat.cast_sub ht]; push_cast; field_simp; ring,
    Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
  rw [show (2 * b + 1 : ℕ) = 2 * b + 1 from rfl, pow_succ, pow_mul]
  simp

/-- **Theorem 219 (a)** for the completed functions: `u(−1/τ) = C·𝔳(τ)`. -/
theorem uh_S (α : Fin (2 * k + 2)) (b : Fin k) (τ : ℂ) (hτ : 0 < τ.im) :
    uh γ α b (-1 / τ) = ∑ i : Fin (2 * k + 2), ∑ t : Fin k,
      (Cmat k (α, b) (i, t) : ℂ) * vv γ i t τ := by
  rw [uh, Uh_S_even_cos γ _ _ τ hτ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_fin_split (k := k) (fun u ↦ (Real.cos (π * (((α : ℕ) : ℤ) : ℝ) * (2 * ((i : ℕ) : ℝ) + 1) /
      (2 * (2 * k + 2))) : ℂ) * Real.cos (π * ((2 * ((b : ℕ) : ℤ) + 1 : ℤ) : ℝ) *
        (2 * (u : ℝ) + 1) / (2 * (2 * k + 1))) *
      Vh γ (od k (2 * ((i : ℕ) : ℤ) + 1) (2 * (u : ℤ) + 1)) τ)]
  have hc : ∀ u : ℕ, π * ((2 * ((b : ℕ) : ℤ) + 1 : ℤ) : ℝ) * (2 * (u : ℝ) + 1) / (2 * (2 * k + 1))
      = π * ((2 * (b : ℕ) + 1 : ℕ) : ℝ) * (2 * (u : ℝ) + 1) / (2 * (2 * k + 1)) := fun u ↦ by
    push_cast; ring
  simp only [hc, cos_odd_mid, ofReal_zero, mul_zero, zero_mul, add_zero]
  have hr : ∀ t : Fin k, Real.cos (π * ((2 * (b : ℕ) + 1 : ℕ) : ℝ) *
      (2 * ((2 * k - (t : ℕ) : ℕ) : ℝ) + 1) / (2 * (2 * k + 1))) =
      -Real.cos (π * ((2 * (b : ℕ) + 1 : ℕ) : ℝ) * (2 * ((t : ℕ) : ℝ) + 1) / (2 * (2 * k + 1))) :=
    fun t ↦ cos_odd_refl _ _ (by omega)
  simp only [hr, vv, Cmat, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul, C1, C2]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have e1 : Real.cos ((2 * ((i : ℕ) : ℝ) + 1) * (π * ((α : ℕ) : ℝ) / (2 * (2 * k + 2)))) =
      Real.cos (π * (((α : ℕ) : ℤ) : ℝ) * (2 * ((i : ℕ) : ℝ) + 1) / (2 * (2 * k + 2))) := by
    congr 1; push_cast; ring
  have e2 : Real.cos ((2 * ((t : ℕ) : ℝ) + 1) * (π * (2 * ((b : ℕ) : ℝ) + 1) / (2 * (2 * k + 1)))) =
      Real.cos (π * ((2 * (b : ℕ) + 1 : ℕ) : ℝ) * (2 * ((t : ℕ) : ℝ) + 1) / (2 * (2 * k + 1))) := by
    congr 1; push_cast; ring
  rw [e1, e2]
  push_cast
  ring

lemma neg_inv_neg_inv (τ : ℂ) (hτ : 0 < τ.im) : -1 / (-1 / τ) = τ := by
  have : τ ≠ 0 := fun h ↦ by rw [h] at hτ; simp at hτ
  field_simp

lemma im_neg_inv_pos (τ : ℂ) (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  rw [im_neg_inv]; have := hτ; positivity

/-- **Theorem 219 (b)** for the completed functions: `𝔳(−1/τ) = C⁻¹·u(τ)`. -/
theorem vv_S (i : Fin (2 * k + 2)) (t : Fin k) (τ : ℂ) (hτ : 0 < τ.im) :
    vv γ i t (-1 / τ) = ∑ α : Fin (2 * k + 2), ∑ b : Fin k,
      (Cinv k (i, t) (α, b) : ℂ) * uh γ α b τ := by
  set τ' := -1 / τ
  have hτ' : 0 < τ'.im := im_neg_inv_pos τ hτ
  have hu : ∀ α b, uh γ α b τ = ∑ i' : Fin (2 * k + 2), ∑ t' : Fin k,
      (Cmat k (α, b) (i', t') : ℂ) * vv γ i' t' τ' := fun α b ↦ by
    rw [← uh_S γ α b τ' hτ', neg_inv_neg_inv τ hτ]
  set F : Fin (2 * k + 2) × Fin k → ℂ := fun p ↦ vv γ p.1 p.2 τ'
  have hone : ∀ p : Fin (2 * k + 2) × Fin k, ∑ q, (Cinv k (i, t) q : ℂ) * (Cmat k q p : ℂ) =
      if (i, t) = p then 1 else 0 := fun p ↦ by
    have h := congrFun (congrFun (Cinv_mul_Cmat k) (i, t)) p
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    have h' := congrArg (fun x : ℝ ↦ (x : ℂ)) h
    simp only [ofReal_sum, ofReal_mul] at h'
    rw [h']; split_ifs <;> simp
  have step : ∑ q, (Cinv k (i, t) q : ℂ) * ∑ p, (Cmat k q p : ℂ) * F p = F (i, t) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, hone, ite_mul, one_mul, zero_mul]
    simp
  rw [← Fintype.sum_prod_type' (fun α b ↦ (Cinv k (i, t) (α, b) : ℂ) * uh γ α b τ)]
  simp only [hu]
  refine step.symm.trans ?_
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  exact congrArg _ (Fintype.sum_prod_type (fun p ↦ (Cmat k q p : ℂ) * F p))

lemma QQ_ev (α β : ℤ) : QQ k (ev k α β) =
    (α : ℝ) ^ 2 / (4 * (2 * k + 2)) - (β : ℝ) ^ 2 / (4 * (2 * k + 1)) := by
  simp only [Qf, ev, N1_eq, N2_eq]; field_simp; ring

lemma QQ_od (j l : ℤ) : QQ k (od k j l) =
    (j : ℝ) ^ 2 / (16 * (2 * k + 2)) - (l : ℝ) ^ 2 / (16 * (2 * k + 1)) := by
  simp only [Qf, od, N1_eq, N2_eq]; field_simp; ring

/-- **Theorem 219 (d)**, block I: `u_{α,β}(τ + 1) = e(α²/(4p) − β²/(4p′))·u_{α,β}(τ)`. -/
theorem uh_T (α : Fin (2 * k + 2)) (b : Fin k) (τ : ℂ) :
    uh γ α b (τ + 1) = cexp (2 * π * I * (((α : ℕ) : ℝ) ^ 2 / (4 * (2 * k + 2)) -
      (2 * ((b : ℕ) : ℝ) + 1) ^ 2 / (4 * (2 * k + 1)) : ℝ)) * uh γ α b τ := by
  rw [uh, uh, Uh_T_even, QQ_ev]
  push_cast; ring_nf

lemma QQ_od_refl (i : ℕ) (t : ℕ) (ht : t ≤ 2 * k) :
    QQ k (od k (2 * (i : ℤ) + 1) (2 * ((2 * k - t : ℕ) : ℤ) + 1)) =
      QQ k (od k (2 * (i : ℤ) + 1) (2 * (t : ℤ) + 1)) - ((k : ℝ) - t) / 2 := by
  rw [QQ_od, QQ_od]; push_cast [Nat.cast_sub ht]; field_simp; ring

lemma phase_refl (i : ℕ) (t : ℕ) (ht : t ≤ k) :
    cexp (2 * π * I * QQ k (od k (2 * (i : ℤ) + 1) (2 * ((2 * k - t : ℕ) : ℤ) + 1))) =
      (-1) ^ (k - t) * cexp (2 * π * I * QQ k (od k (2 * (i : ℤ) + 1) (2 * (t : ℤ) + 1))) := by
  rw [QQ_od_refl i t (by omega), ofReal_sub, mul_sub, Complex.exp_sub, div_eq_mul_inv,
    mul_comm _ (cexp _)]
  congr 1
  have : cexp (2 * π * I * (((k : ℝ) - t) / 2 : ℝ)) = (-1) ^ (k - t) := by
    rw [show (2 * π * I * (((k : ℝ) - t) / 2 : ℝ) : ℂ) = π * I * ((k - t : ℕ) : ℤ) by
      push_cast [Nat.cast_sub ht]; ring, cexp_pi_int]
    simp
  rw [this]
  rcases neg_one_pow_eq_or ℂ (k - t) with h | h <;> rw [h] <;> norm_num

/-- **Theorem 219 (d)**, block II: `𝔳_{j,l}(τ + 1) = e(j²/(16p) − l²/(16p′))·𝔴_{j,l}(τ)`. -/
theorem vv_T (i : Fin (2 * k + 2)) (t : Fin k) (τ : ℂ) :
    vv γ i t (τ + 1) = cexp (2 * π * I * QQ k (od k (2 * (i : ℕ) + 1) (2 * (t : ℕ) + 1))) *
      ww γ i t τ := by
  have hj : Odd (2 * ((i : ℕ) : ℤ) + 1) := ⟨(i : ℕ), rfl⟩
  rw [vv, ww, Vh_T_odd γ _ _ hj ⟨(t : ℕ), rfl⟩, Vh_T_odd γ _ _ hj ⟨((2 * k - (t : ℕ) : ℕ)), rfl⟩,
    phase_refl (i : ℕ) (t : ℕ) (by omega)]
  ring

/-- **Theorem 219 (d)**, block III: `𝔴_{j,l}(τ + 1) = e(j²/(16p) − l²/(16p′))·𝔳_{j,l}(τ)`. -/
theorem ww_T (i : Fin (2 * k + 2)) (t : Fin k) (τ : ℂ) :
    ww γ i t (τ + 1) = cexp (2 * π * I * QQ k (od k (2 * (i : ℕ) + 1) (2 * (t : ℕ) + 1))) *
      vv γ i t τ := by
  have hj : Odd (2 * ((i : ℕ) : ℤ) + 1) := ⟨(i : ℕ), rfl⟩
  rw [vv, ww, Uh_T_odd γ _ _ hj ⟨(t : ℕ), rfl⟩, Uh_T_odd γ _ _ hj ⟨((2 * k - (t : ℕ) : ℕ)), rfl⟩,
    phase_refl (i : ℕ) (t : ℕ) (by omega)]
  have : ((-1 : ℂ) ^ (k - (t : ℕ))) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; simp
  linear_combination (-(cexp (2 * π * I * QQ k (od k (2 * (i : ℕ) + 1) (2 * (t : ℕ) + 1)))) *
    Vh γ (od k (2 * (i : ℕ) + 1) (2 * ((2 * k - (t : ℕ) : ℕ) : ℤ) + 1)) τ) * this

lemma QQ_od_nat (i t : ℕ) : QQ k (od k (2 * (i : ℤ) + 1) (2 * (t : ℤ) + 1)) =
    ((2 * (i : ℝ) + 1) ^ 2 / (16 * (2 * k + 2)) - (2 * (t : ℝ) + 1) ^ 2 / (16 * (2 * k + 1))) := by
  rw [QQ_od]; push_cast; ring

/-- **Lemma P237 (a)**: `V̂_{x+λ} = V̂_x`, `Û_{x+λ} = (−1)^{λ₁+λ₂}·Û_x`; `V̂`, `Û` are even in
each coordinate of `x`; `Û_x = 0` if `x₁ ∈ ½ + ℤ` or `x₂ ∈ ½ + ℤ`.

Scope: for every `k` and every `x ∈ ℝ²` (not only the classes), with `Φ̂` defined by (2.7) as the
lattice sum of the integrals along any continuous path `c` on `Q(c) = −1` with `c(−x) = c(x)*`
(`ZPath`); evenness in `x₂` is `Û_{−x*} = Û_x`. The step `Φ̂ = Φ` (part (e)) is in
`MockTheta.LemmaP237e`.

[formalises: v209 Lemma P237 (a)] -/
theorem lemmaP237_a :
    (∀ (x : ℝ × ℝ) (l : ℤ × ℤ) (τ : ℂ), Vh γ (x + ((l.1 : ℝ), (l.2 : ℝ))) τ = Vh γ x τ ∧
      Uh γ (x + ((l.1 : ℝ), (l.2 : ℝ))) τ = (-1) ^ (l.1 + l.2) * Uh γ x τ) ∧
    (∀ (x : ℝ × ℝ) (τ : ℂ), Vh γ (-x) τ = Vh γ x τ ∧ Vh γ (star' x) τ = Vh γ x τ ∧
      Uh γ (-x) τ = Uh γ x τ ∧ Uh γ (star' x) τ = Uh γ x τ) ∧
    (∀ (x : ℝ × ℝ) (m : ℤ) (τ : ℂ), (x.1 = 1 / 2 + m ∨ x.2 = 1 / 2 + m) → Uh γ x τ = 0) :=
  ⟨fun x l τ ↦ ⟨Vh_add_int γ x l τ, Uh_add_int γ x l τ⟩,
    fun x τ ↦ ⟨Vh_neg γ x τ, Vh_star γ x τ, Uh_neg γ x τ, Uh_star γ x τ⟩,
    fun x m τ h ↦ h.elim (fun h ↦ Uh_half_fst γ x m h τ) (fun h ↦ Uh_half_snd γ x m h τ)⟩

/-- **Lemma P237 (b)**: `Û_a(τ + 1) = e(Q(a))·Û_a(τ)` for an even class `a = (α/(2p), β/(2p′))`;
`V̂_y(τ + 1) = e(Q(y))·Û_y(τ)` and `Û_y(τ + 1) = e(Q(y))·V̂_y(τ)` for an odd class
`y = (j/(4p), l/(4p′))`.

Scope: for every `k`, all integers `α, β` and all odd `j, l`, every `τ ∈ ℂ`; `Φ̂` by (2.7) along
any continuous symmetric path as in (a). `Φ̂ = Φ` (part (e)) is in `MockTheta.LemmaP237e`.

[formalises: v209 Lemma P237 (b)] -/
theorem lemmaP237_b :
    (∀ (α β : ℤ) (τ : ℂ),
      Uh γ (ev k α β) (τ + 1) = cexp (2 * π * I * QQ k (ev k α β)) * Uh γ (ev k α β) τ) ∧
    (∀ (j l : ℤ), Odd j → Odd l → ∀ τ : ℂ,
      Vh γ (od k j l) (τ + 1) = cexp (2 * π * I * QQ k (od k j l)) * Uh γ (od k j l) τ ∧
      Uh γ (od k j l) (τ + 1) = cexp (2 * π * I * QQ k (od k j l)) * Vh γ (od k j l) τ) :=
  ⟨fun α β τ ↦ Uh_T_even γ α β τ,
    fun j l hj hl τ ↦ ⟨Vh_T_odd γ j l hj hl τ, Uh_T_odd γ j l hj hl τ⟩⟩

/-- **Lemma P237 (d)**: both displays. `Û_a(−1/τ) = (4pp′)^{−1/2}·Σ_{y′} e(B(y′, a))·V̂_{y′}(τ)`
and `Û_y(−1/τ) = (4pp′)^{−1/2}·Σ_{y′} e(B(y, y′))·Û_{y′}(τ)` over the `4pp′` odd classes
`y′ = −b + (j′/(2p), l′/(2p′))`; and the cosine forms over `j′ = 2i + 1 ≤ 2p − 1`,
`l′ = 2t + 1 ≤ 2p′ − 1`.

Scope: for every `k`, all integers `α, β` (also `a ∈ ℤ²`, which the addendum excludes) and all odd
`j, l`, every `τ` in the upper half-plane; `Φ̂` by (2.7) along any continuous symmetric path on
`Q(c) = −1` as in (a). The formula (S) is not quoted but proved (`ZwegersS.Phihat_S`, by Poisson
summation on the positive-definite majorant at each point of the path). `Φ̂ = Φ` (part (e)) is in
`MockTheta.LemmaP237e`.

[formalises: v209 Lemma P237 (d)] -/
theorem lemmaP237_d :
    (∀ (α β : ℤ) (τ : ℂ), 0 < τ.im →
      Uh γ (ev k α β) (-1 / τ) = 1 / (√((N1 k : ℝ) * N2 k) : ℂ) *
        ∑ j : Fin (N1 k), ∑ l : Fin (N2 k),
          cexp (2 * π * I * BB k (yc k j l) (ev k α β)) * Vh γ (yc k j l) τ) ∧
    (∀ (j l : ℤ), Odd j → Odd l → ∀ τ : ℂ, 0 < τ.im →
      Uh γ (od k j l) (-1 / τ) = 1 / (√((N1 k : ℝ) * N2 k) : ℂ) *
        ∑ j' : Fin (N1 k), ∑ l' : Fin (N2 k),
          cexp (2 * π * I * BB k (od k j l) (yc k j' l')) * Uh γ (yc k j' l') τ) ∧
    (∀ (α β : ℤ) (τ : ℂ), 0 < τ.im →
      Uh γ (ev k α β) (-1 / τ) = 2 / (√((2 * k + 2) * (2 * k + 1) : ℝ) : ℂ) *
        ∑ i : Fin (2 * k + 2), ∑ t : Fin (2 * k + 1),
          (Real.cos (π * α * (2 * (i : ℕ) + 1) / (2 * (2 * k + 2))) : ℂ) *
            Real.cos (π * β * (2 * (t : ℕ) + 1) / (2 * (2 * k + 1))) *
            Vh γ (od k (2 * (i : ℕ) + 1) (2 * (t : ℕ) + 1)) τ) ∧
    (∀ (j l : ℤ), Odd j → Odd l → ∀ τ : ℂ, 0 < τ.im →
      Uh γ (od k j l) (-1 / τ) = 2 / (√((2 * k + 2) * (2 * k + 1) : ℝ) : ℂ) *
        ∑ i : Fin (2 * k + 2), ∑ t : Fin (2 * k + 1),
          (Real.cos (π * j * (2 * (i : ℕ) + 1) / (4 * (2 * k + 2))) : ℂ) *
            Real.cos (π * l * (2 * (t : ℕ) + 1) / (4 * (2 * k + 1))) *
            Uh γ (od k (2 * (i : ℕ) + 1) (2 * (t : ℕ) + 1)) τ) :=
  ⟨fun α β τ hτ ↦ Uh_S_even γ α β τ hτ, fun j l hj hl τ hτ ↦ Uh_S_odd γ j l hj hl τ hτ,
    fun α β τ hτ ↦ Uh_S_even_cos γ α β τ hτ, fun j l hj hl τ hτ ↦ Uh_S_odd_cos γ j l hj hl τ hτ⟩

/-- **Theorem 219 (a), for `Û`, `V̂`**: `u(−1/τ) = C·𝔳(τ)`, `C = (2/√(pp′))·C₁ ⊗ C₂`.

Scope: for every `k` and `τ` in the upper half-plane, with the blocks `u_{α,β} = Û_a`
(`0 ≤ α ≤ p − 1`, `β = 2b + 1 ≤ 2k − 1`) and `𝔳_{j,l} = V̂_{j,l} − V̂_{j,2p′−l}` built from `Φ̂`
of (2.7) along any continuous symmetric path (Lemma P237 (a)); `C` is `Cmat` of
`MockTheta/Theorem219.lean`. The addendum's blocks are built from `U`, `V`; that they agree is
Lemma P237 (e), proved in `MockTheta.LemmaP237e` for the hyperbola path (`theorem219_a`).

[formalises: v209 Theorem 219 (a, for Û, V̂)] -/
theorem theorem219_a_hat (τ : ℂ) (hτ : 0 < τ.im) (α : Fin (2 * k + 2)) (b : Fin k) :
    uh γ α b (-1 / τ) = ∑ i : Fin (2 * k + 2), ∑ t : Fin k,
      (Cmat k (α, b) (i, t) : ℂ) * vv γ i t τ := uh_S γ α b τ hτ

/-- **Theorem 219 (b), the law for `Û`, `V̂`**: `𝔳(−1/τ) = C⁻¹·u(τ)`.

Scope: as in `theorem219_a_hat`; `C⁻¹` is `Cinv`, and the proof is (a) at `−1/τ` with
`C⁻¹·C = 1` (`Cinv_mul_Cmat`). For `U`, `V`: `MockTheta.LemmaP237e`.

[formalises: v209 Theorem 219 (b, the law for Û, V̂)] -/
theorem theorem219_b_hat (τ : ℂ) (hτ : 0 < τ.im) (i : Fin (2 * k + 2)) (t : Fin k) :
    vv γ i t (-1 / τ) = ∑ α : Fin (2 * k + 2), ∑ b : Fin k,
      (Cinv k (i, t) (α, b) : ℂ) * uh γ α b τ := vv_S γ i t τ hτ

/-- **Theorem 219 (c), the law for `Û`**: `𝔴(−1/τ) = K·𝔴(τ)`, `K = (2/√(pp′))·K₁ ⊗ K₂`.

Scope: for every `k` and `τ` in the upper half-plane, with
`𝔴_{j,l} = Û_{j,l} − (−1)^{(p′−l)/2}·Û_{j,2p′−l}` built from `Φ̂` of (2.7) as in
`theorem219_a_hat`; `K` is `Kmat`, and the passage from `K₁′` to `K₂` is `KcP_mul_Vm`. Lemma
P237 (e) and the blocks of `U`, `V`: `MockTheta.LemmaP237e`.

[formalises: v209 Theorem 219 (c, the law for Û)] -/
theorem theorem219_c_hat (τ : ℂ) (hτ : 0 < τ.im) (i : Fin (2 * k + 2)) (t : Fin k) :
    ww γ i t (-1 / τ) = ∑ i' : Fin (2 * k + 2), ∑ t' : Fin k,
      (Kmat k (i, t) (i', t') : ℂ) * ww γ i' t' τ := ww_S γ i t τ hτ

/-- **Theorem 219 (d), for `Û`, `V̂`**: `u_{α,β}(τ + 1) = e(α²/(4p) − β²/(4p′))·u_{α,β}(τ)`,
`𝔳_{j,l}(τ + 1) = e(j²/(16p) − l²/(16p′))·𝔴_{j,l}(τ)` and
`𝔴_{j,l}(τ + 1) = e(j²/(16p) − l²/(16p′))·𝔳_{j,l}(τ)`; so `𝔳 ± 𝔴` are multiplied by `±e(…)`.

Scope: for every `k` and every `τ ∈ ℂ`, the blocks as in `theorem219_a_hat`. Lemma P237 (e)
and the blocks of `U`, `V`: `MockTheta.LemmaP237e`.

[formalises: v209 Theorem 219 (d, for Û, V̂)] -/
theorem theorem219_d_hat (τ : ℂ) :
    (∀ (α : Fin (2 * k + 2)) (b : Fin k), uh γ α b (τ + 1) =
      cexp (2 * π * I * (((α : ℕ) : ℝ) ^ 2 / (4 * (2 * k + 2)) -
        (2 * ((b : ℕ) : ℝ) + 1) ^ 2 / (4 * (2 * k + 1)) : ℝ)) * uh γ α b τ) ∧
    (∀ (i : Fin (2 * k + 2)) (t : Fin k),
      let e := cexp (2 * π * I * (((2 * ((i : ℕ) : ℝ) + 1) ^ 2 / (16 * (2 * k + 2)) -
        (2 * ((t : ℕ) : ℝ) + 1) ^ 2 / (16 * (2 * k + 1)) : ℝ)))
      vv γ i t (τ + 1) = e * ww γ i t τ ∧ ww γ i t (τ + 1) = e * vv γ i t τ ∧
      vv γ i t (τ + 1) + ww γ i t (τ + 1) = e * (vv γ i t τ + ww γ i t τ) ∧
      vv γ i t (τ + 1) - ww γ i t (τ + 1) = -e * (vv γ i t τ - ww γ i t τ)) := by
  refine ⟨fun α b ↦ uh_T γ α b τ, fun i t ↦ ?_⟩
  intro e
  have h1 : vv γ i t (τ + 1) = e * ww γ i t τ := by rw [vv_T, QQ_od_nat]
  have h2 : ww γ i t (τ + 1) = e * vv γ i t τ := by rw [ww_T, QQ_od_nat]
  refine ⟨h1, h2, ?_, ?_⟩ <;> rw [h1, h2] <;> ring

end MockTheta.V209

end

end
