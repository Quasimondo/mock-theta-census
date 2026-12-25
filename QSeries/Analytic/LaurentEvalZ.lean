module

public import QSeries.Analytic.LaurentEvalInv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Evaluating Laurent series with a pole at `0`

For a complete normed field `𝕜`, `f ∈ 𝕜⸨X⸩` and `s ∈ 𝕜`, `LEvZ f s v` says that `X^m·f` evaluates
to `s^m·v` in the sense of `LEv` for some `m ≥ 0`: `f` has a pole of finite order at `0` and
`Σ_{k∈ℤ} [X^k]f·s^k` converges absolutely with value `v` (`LEvZ.hasSum`, for `s ≠ 0`).

`LEvZ` is compatible with the ring operations (`add`, `neg`, `sub`, `mul`, `pow`, finite sums
and products, determinants of matrices), with integer powers `X^n` (`zpow_X`, `s ≠ 0`) and with
Gaussian binomials (`qChoose`). The value is `lev s f = Σ_{k∈ℤ} [X^k]f·s^k` (`LEvZ.lev_eq`), so
an identity in `𝕜⸨X⸩` gives the identity of the values.
-/

@[expose] public section

namespace QSeries.Analytic

open Finset
open scoped LaurentSeries QTheory

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The value `Σ_{k∈ℤ} [X^k]f·s^k` of a Laurent series at `s`. -/
noncomputable def lev (s : 𝕜) (f : 𝕜⸨X⸩) : 𝕜 := ∑' k : ℤ, f.coeff k * s ^ k

/-- `f` evaluates to `v` at `s`, allowing a pole at `0`: `X^m·f` evaluates to `s^m·v` (`LEv`). -/
def LEvZ (f : 𝕜⸨X⸩) (s v : 𝕜) : Prop :=
  ∃ m : ℕ, ∃ B : ℝ, LEv ((HahnSeries.single 1 1 : 𝕜⸨X⸩) ^ m * f) s (s ^ m * v) B

namespace LEvZ

variable {f g : 𝕜⸨X⸩} {s v w : 𝕜}

theorem of_LEv {B : ℝ} (h : LEv f s v B) : LEvZ f s v := ⟨0, B, by simpa using h⟩

/-- **The value**: for `s ≠ 0`, `Σ_{k∈ℤ} [X^k]f·s^k = v`, absolutely. -/
theorem hasSum (h : LEvZ f s v) (hs : s ≠ 0) :
    HasSum (fun k : ℤ ↦ f.coeff k * s ^ k) v ∧ Summable (fun k : ℤ ↦ ‖f.coeff k * s ^ k‖) := by
  obtain ⟨m, B, hL⟩ := h
  obtain ⟨h1, h2⟩ := LEv.hasSum_int hL hs
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hs)] at h1
  exact ⟨h1, h2⟩

theorem lev_eq (h : LEvZ f s v) (hs : s ≠ 0) : lev s f = v := (h.hasSum hs).1.tsum_eq

theorem unique (h : LEvZ f s v) (h' : LEvZ f s w) (hs : s ≠ 0) : v = w :=
  (h.lev_eq hs).symm.trans (h'.lev_eq hs)

theorem congr (h : LEvZ f s v) (hv : v = w) : LEvZ f s w := hv ▸ h

theorem of_eq (h : LEvZ f s v) (hf : f = g) : LEvZ g s v := hf ▸ h

theorem C (c : 𝕜) (s : 𝕜) : LEvZ (HahnSeries.C c : 𝕜⸨X⸩) s c := of_LEv (LEv.C c s)

theorem zero (s : 𝕜) : LEvZ (0 : 𝕜⸨X⸩) s 0 := by simpa using C (0 : 𝕜) s

theorem one (s : 𝕜) : LEvZ (1 : 𝕜⸨X⸩) s 1 := of_LEv (LEv.one s)

theorem intCast (n : ℤ) (s : 𝕜) : LEvZ (n : 𝕜⸨X⸩) s n := by
  simpa [map_intCast] using C (n : 𝕜) s

theorem neg (hf : LEvZ f s v) : LEvZ (-f) s (-v) := by
  obtain ⟨m, B, h⟩ := hf
  exact ⟨m, B, by simpa [mul_neg] using h.neg⟩

variable [CompleteSpace 𝕜]

/-- Raising the order `m` of the pole. -/
theorem raise (h : LEvZ f s v) : ∃ m₀, ∀ m, m₀ ≤ m →
    ∃ B, LEv ((HahnSeries.single 1 1 : 𝕜⸨X⸩) ^ m * f) s (s ^ m * v) B := by
  obtain ⟨m₀, B, hL⟩ := h
  refine ⟨m₀, fun m hm ↦ ⟨‖s‖ ^ (m - m₀) * B, ?_⟩⟩
  have := (LEv.X_pow s (m - m₀)).mul hL
  rw [← mul_assoc, ← pow_add, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hm] at this
  exact this

theorem add (hf : LEvZ f s v) (hg : LEvZ g s w) : LEvZ (f + g) s (v + w) := by
  obtain ⟨m₁, h₁⟩ := hf.raise
  obtain ⟨m₂, h₂⟩ := hg.raise
  obtain ⟨B₁, hB₁⟩ := h₁ (m₁ + m₂) (by omega)
  obtain ⟨B₂, hB₂⟩ := h₂ (m₁ + m₂) (by omega)
  exact ⟨m₁ + m₂, _, by simpa [mul_add] using hB₁.add hB₂⟩

theorem sub (hf : LEvZ f s v) (hg : LEvZ g s w) : LEvZ (f - g) s (v - w) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : LEvZ f s v) (hg : LEvZ g s w) : LEvZ (f * g) s (v * w) := by
  obtain ⟨m₁, B₁, h₁⟩ := hf
  obtain ⟨m₂, B₂, h₂⟩ := hg
  refine ⟨m₁ + m₂, B₁ * B₂, ?_⟩
  have := h₁.mul h₂
  rw [show (HahnSeries.single 1 1 : 𝕜⸨X⸩) ^ (m₁ + m₂) * (f * g) =
      (HahnSeries.single 1 1 : 𝕜⸨X⸩) ^ m₁ * f * ((HahnSeries.single 1 1) ^ m₂ * g) by ring,
    show s ^ (m₁ + m₂) * (v * w) = s ^ m₁ * v * (s ^ m₂ * w) by ring]
  exact this

theorem pow (hf : LEvZ f s v) (n : ℕ) : LEvZ (f ^ n) s (v ^ n) := by
  induction n with
  | zero => simpa using one s
  | succ n ih => simpa [pow_succ] using ih.mul hf

theorem sum {ι : Type*} (t : Finset ι) {F : ι → 𝕜⸨X⸩} {V : ι → 𝕜}
    (h : ∀ i ∈ t, LEvZ (F i) s (V i)) : LEvZ (∑ i ∈ t, F i) s (∑ i ∈ t, V i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero s
  | insert a t ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a t)).add (ih fun i hi ↦ h i (mem_insert_of_mem hi))

theorem prod {ι : Type*} (t : Finset ι) {F : ι → 𝕜⸨X⸩} {V : ι → 𝕜}
    (h : ∀ i ∈ t, LEvZ (F i) s (V i)) : LEvZ (∏ i ∈ t, F i) s (∏ i ∈ t, V i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using one s
  | insert a t ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (h a (mem_insert_self a t)).mul (ih fun i hi ↦ h i (mem_insert_of_mem hi))

/-- **Determinants**: entries that evaluate give a determinant that evaluates to the determinant
of the values. -/
theorem det {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n 𝕜⸨X⸩} {V : Matrix n n 𝕜}
    (h : ∀ i j, LEvZ (M i j) s (V i j)) : LEvZ M.det s V.det := by
  rw [Matrix.det_apply', Matrix.det_apply']
  refine sum _ fun σ _ ↦ ?_
  refine (intCast _ s).mul (prod _ fun i _ ↦ h _ _)

omit [CompleteSpace 𝕜] in
/-- `X^n`, `n ∈ ℤ`, evaluates to `s^n` at `s ≠ 0`. -/
theorem zpow_X (hs : s ≠ 0) (n : ℤ) :
    LEvZ ((HahnSeries.single 1 1 : 𝕜⸨X⸩) ^ n) s (s ^ n) := by
  have hX : ∀ j : ℤ, (HahnSeries.single 1 1 : 𝕜⸨X⸩) ^ j = HahnSeries.single j 1 := by
    intro j
    rcases Int.eq_nat_or_neg j with ⟨a, rfl | rfl⟩
    · rw [zpow_natCast, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
    · rw [zpow_neg, zpow_natCast, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
      refine inv_eq_of_mul_eq_one_right ?_
      rw [HahnSeries.single_mul_single, one_mul, add_neg_cancel]; rfl
  refine ⟨n.natAbs, ‖s‖ ^ (n.natAbs + n).toNat, ?_⟩
  have e : (HahnSeries.single 1 1 : 𝕜⸨X⸩) ^ n.natAbs * (HahnSeries.single 1 1) ^ n =
      (HahnSeries.single 1 1 : 𝕜⸨X⸩) ^ (n.natAbs + n).toNat := by
    have hx0 : (HahnSeries.single 1 1 : 𝕜⸨X⸩) ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
    rw [← zpow_natCast, ← zpow_add₀ hx0, ← zpow_natCast]; congr 1; omega
  have e2 : s ^ n.natAbs * s ^ n = s ^ (n.natAbs + n).toNat := by
    rw [← zpow_natCast, ← zpow_add₀ hs, ← zpow_natCast]; congr 1; omega
  rw [e, e2]
  exact LEv.X_pow s _

/-- Gaussian binomials of a series that evaluates. -/
theorem qChoose {q : 𝕜⸨X⸩} {w : 𝕜} (hq : LEvZ q s w) (n j : ℕ) :
    LEvZ (_root_.qChoose q n j) s (_root_.qChoose w n j) := by
  induction n generalizing j with
  | zero => cases j <;> simp [_root_.qChoose, one s, zero s]
  | succ n ih =>
    cases j with
    | zero => simpa [_root_.qChoose] using one s
    | succ j =>
      simp only [_root_.qChoose]
      exact (ih j).add ((hq.pow _).mul (ih (j + 1)))

end LEvZ

end QSeries.Analytic
