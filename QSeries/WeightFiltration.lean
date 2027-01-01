module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# Weight filtrations on `A[π][s]`

For a commutative ring `A` and weights `a = wt π`, `b = wt s`, the ideal `wI a b V` of
`A[π][s] = A[X][X]` (outer variable `s = X`, inner variable `π = C X`) is spanned by the
monomials `πʲ sⁱ` of weight `a j + b i ≥ V`; so `f ∈ wI a b (W + 1)` means
`f = O(wt > W)`. This file gives

* the closure properties: `wI U * wI V ≤ wI (U + V)`, monotonicity, powers;
* Taylor's formula to first and second order for the substitution `s ↦ s + Δ`:
  `f(s + Δ) − f(s) ∈ wI (W + D − b)` and `f(s + Δ) − f(s) − Δ f′(s) ∈ wI (W + 2D − 2b)` for
  `f ∈ wI W`, `Δ ∈ wI D`, `b ≤ D`; the derivative lowers the weight by at most `b`;
* cancellation of a factor `u ≡ 1` modulo positive weight;
* images under ring homomorphisms, and the entrywise version for matrices.

No Hasse derivatives are needed.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace QSeries.WeightFiltration

section Ideal

variable {A : Type*} [CommRing A] (a b : ℕ)

/-- The ideal of `A[π][s]` spanned by the monomials `πʲ sⁱ` with `a j + b i ≥ V`. -/
def wI (V : ℕ) : Ideal A[X][X] :=
  Ideal.span {f | ∃ i j : ℕ, V ≤ a * j + b * i ∧ f = C (X ^ j) * X ^ i}

variable {a b}

lemma mono_mem {V i j : ℕ} (h : V ≤ a * j + b * i) : (C (X ^ j) * X ^ i : A[X][X]) ∈ wI a b V :=
  Ideal.subset_span ⟨i, j, h, rfl⟩

lemma wI_anti {V V' : ℕ} (h : V ≤ V') : (wI a b V' : Ideal A[X][X]) ≤ wI a b V :=
  Ideal.span_mono fun _ ⟨i, j, hij, e⟩ ↦ ⟨i, j, h.trans hij, e⟩

lemma wI_zero : (wI a b 0 : Ideal A[X][X]) = ⊤ := by
  have h : (C (X ^ 0) * X ^ 0 : A[X][X]) ∈ wI a b 0 := mono_mem (Nat.zero_le _)
  rw [pow_zero, pow_zero, C_1, one_mul] at h
  exact (Ideal.eq_top_iff_one _).2 h

lemma mem_zero (f : A[X][X]) : f ∈ wI a b 0 := by rw [wI_zero]; trivial

lemma X_mem : (X : A[X][X]) ∈ wI a b b := by
  simpa using mono_mem (A := A) (a := a) (b := b) (i := 1) (j := 0) (by simp)

lemma CX_mem : (C X : A[X][X]) ∈ wI a b a := by
  simpa using mono_mem (A := A) (a := a) (b := b) (i := 0) (j := 1) (by simp)

lemma wI_mul_le (U V : ℕ) : (wI a b U : Ideal A[X][X]) * wI a b V ≤ wI a b (U + V) := by
  rw [wI, wI, Ideal.span_mul_span, Ideal.span_le]
  rintro _ ⟨f, ⟨i, j, hij, rfl⟩, g, ⟨k, l, hkl, rfl⟩, rfl⟩
  change C (X ^ j) * X ^ i * (C (X ^ l) * X ^ k) ∈ _
  have e : (C (X ^ j) * X ^ i * (C (X ^ l) * X ^ k) : A[X][X]) =
      C (X ^ (j + l)) * X ^ (i + k) := by rw [pow_add, pow_add, C_mul]; ring
  rw [e]
  exact mono_mem (by nlinarith)

lemma mul_mem {U V : ℕ} {f g : A[X][X]} (hf : f ∈ wI a b U) (hg : g ∈ wI a b V) :
    f * g ∈ wI a b (U + V) :=
  wI_mul_le U V (Ideal.mul_mem_mul hf hg)

lemma mul_mem' {U V W : ℕ} {f g : A[X][X]} (hf : f ∈ wI a b U) (hg : g ∈ wI a b V)
    (h : W ≤ U + V) : f * g ∈ wI a b W :=
  wI_anti h (mul_mem hf hg)

lemma mem_anti {V V' : ℕ} {f : A[X][X]} (hf : f ∈ wI a b V') (h : V ≤ V') : f ∈ wI a b V :=
  wI_anti h hf

lemma pow_mem {U : ℕ} {f : A[X][X]} (hf : f ∈ wI a b U) : ∀ n : ℕ, f ^ n ∈ wI a b (n * U)
  | 0 => by rw [zero_mul]; exact mem_zero _
  | n + 1 => by rw [pow_succ, add_mul, one_mul]; exact mul_mem (pow_mem hf n) hf

lemma dvd_mem {U : ℕ} {f g : A[X][X]} (hf : f ∈ wI a b U) (h : f ∣ g) : g ∈ wI a b U := by
  obtain ⟨c, rfl⟩ := h; exact Ideal.mul_mem_right _ _ hf

/-- `Δ ∣ r(s + Δ) − r(s)`. -/
lemma dvd_comp_sub (r Δ : A[X][X]) : Δ ∣ r.comp (X + Δ) - r := by
  have h := sub_dvd_eval_sub (X + Δ) X (r.map C)
  rw [add_sub_cancel_left, eval_map, eval_map, eval₂_C_X] at h
  rw [comp]; exact h

/-- Images of `wI V` under a ring homomorphism. -/
lemma map_mem {S : Type*} [CommRing S] (φ : A[X][X] →+* S) (J : Ideal S) {V : ℕ}
    (h : ∀ i j : ℕ, V ≤ a * j + b * i → φ (C (X ^ j) * X ^ i) ∈ J) {f : A[X][X]}
    (hf : f ∈ wI a b V) : φ f ∈ J := by
  have : wI a b V ≤ J.comap φ := by
    rw [wI, Ideal.span_le]
    rintro _ ⟨i, j, hij, rfl⟩
    exact h i j hij
  exact this hf

/-- **Taylor, first order**: `f(s + Δ) − f(s) ∈ wI (W + D − b)`. -/
lemma comp_sub_mem {W D : ℕ} {f Δ : A[X][X]} (hf : f ∈ wI a b W) (hΔ : Δ ∈ wI a b D)
    (hbD : b ≤ D) : f.comp (X + Δ) - f ∈ wI a b (W + D - b) := by
  have hXΔ : X + Δ ∈ wI a b b := Ideal.add_mem _ X_mem (mem_anti hΔ hbD)
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, j, hij, rfl⟩ := hx
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    have e : (C (X ^ j) * X ^ i : A[X][X]).comp (X + Δ) - C (X ^ j) * X ^ i =
        C (X ^ j) * (Δ * ∑ k ∈ range i, (X + Δ) ^ k * X ^ (i - 1 - k)) := by
      rw [mul_comp, C_comp, X_pow_comp, ← mul_sub,
        ← (Commute.all (X + Δ) X).geom_sum₂_mul i, add_sub_cancel_left, mul_comm Δ]
    rw [e, Finset.mul_sum, Finset.mul_sum]
    refine Ideal.sum_mem _ fun k hk ↦ ?_
    have hk := mem_range.1 hk
    have h1 := pow_mem hXΔ k
    have h2 := pow_mem (X_mem (A := A) (a := a) (b := b)) (i - 1 - k)
    have h3 := mono_mem (A := A) (a := a) (b := b) (i := 0) (j := j) (V := a * j) (by simp)
    rw [pow_zero, mul_one] at h3
    refine mul_mem' h3 (mul_mem' hΔ (mul_mem h1 h2) le_rfl) ?_
    have e1 : k * b + (i - 1 - k) * b = b * (i - 1) := by
      rw [← add_mul, mul_comm]; congr 1; omega
    have e2 : b * (i - 1) + b = b * i := by
      rw [← mul_add_one]; congr 1; omega
    generalize k * b = u1 at *; generalize (i - 1 - k) * b = u2 at *
    generalize b * (i - 1) = u3 at *; generalize b * i = u4 at *; generalize a * j = u5 at *
    omega
  | zero => simp
  | add x y _ _ hx hy =>
    rw [add_comp, show x.comp (X + Δ) + y.comp (X + Δ) - (x + y) =
      (x.comp (X + Δ) - x) + (y.comp (X + Δ) - y) by ring]
    exact Ideal.add_mem _ hx hy
  | smul r x hx ih =>
    rw [smul_eq_mul, mul_comp, show r.comp (X + Δ) * x.comp (X + Δ) - r * x =
      r.comp (X + Δ) * (x.comp (X + Δ) - x) + (r.comp (X + Δ) - r) * x by ring]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ih) ?_
    obtain ⟨c, hc⟩ := dvd_comp_sub r Δ
    rw [hc, mul_comm Δ, mul_assoc]
    exact Ideal.mul_mem_left _ _ (mul_mem' hΔ hx (by omega))

lemma comp_mem {W D : ℕ} {f Δ : A[X][X]} (hf : f ∈ wI a b W) (hΔ : Δ ∈ wI a b D)
    (hbD : b ≤ D) : f.comp (X + Δ) ∈ wI a b W := by
  have := Ideal.add_mem _ (mem_anti (comp_sub_mem hf hΔ hbD) (by omega : W ≤ W + D - b)) hf
  rw [sub_add_cancel] at this
  exact mem_anti this (by omega)

/-- The derivative in `s` lowers the weight by at most `b`. -/
lemma derivative_mem {W : ℕ} {f : A[X][X]} (hf : f ∈ wI a b W) :
    derivative f ∈ wI a b (W - b) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, j, hij, rfl⟩ := hx
    rw [derivative_C_mul_X_pow, C_mul, mul_comm (C (X ^ j) : A[X][X]), mul_assoc]
    refine Ideal.mul_mem_left _ _ (mono_mem ?_)
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · omega
    have : b * (i - 1) + b = b * i := by rw [← mul_add_one]; congr 1; omega
    generalize b * (i - 1) = u3 at *; generalize b * i = u4 at *; generalize a * j = u5 at *
    omega
  | zero => simp
  | add x y _ _ hx hy => rw [derivative_add]; exact Ideal.add_mem _ hx hy
  | smul r x hx ih =>
    rw [smul_eq_mul, derivative_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (mem_anti hx (Nat.sub_le _ _)))
      (Ideal.mul_mem_left _ _ ih)

/-- **Taylor, second order**: `f(s + Δ) − f(s) − Δ f′(s) ∈ wI (W + 2D − 2b)`. -/
lemma comp_sub_deriv_mem {W D : ℕ} {f Δ : A[X][X]} (hf : f ∈ wI a b W) (hΔ : Δ ∈ wI a b D)
    (hbD : b ≤ D) : f.comp (X + Δ) - f - Δ * derivative f ∈ wI a b (W + 2 * D - 2 * b) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, j, hij, rfl⟩ := hx
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [pow_zero, mul_one, C_comp, sub_self, derivative_C, mul_zero, sub_zero]
      exact Ideal.zero_mem _
    have e : (C (X ^ j) * X ^ i : A[X][X]).comp (X + Δ) - C (X ^ j) * X ^ i -
        Δ * derivative (C (X ^ j) * X ^ i) =
        C (X ^ j) * (Δ * ∑ k ∈ range i, ((X + Δ) ^ k - X ^ k) * X ^ (i - 1 - k)) := by
      rw [mul_comp, C_comp, X_pow_comp, derivative_C_mul_X_pow]
      have h1 := (Commute.all (X + Δ) X).geom_sum₂_mul i
      rw [add_sub_cancel_left] at h1
      have h4 : ∑ k ∈ range i, (X : A[X][X]) ^ k * X ^ (i - 1 - k) =
          (i : A[X][X]) * X ^ (i - 1) := by
        rw [Finset.sum_congr rfl (g := fun _ ↦ (X : A[X][X]) ^ (i - 1)) fun k hk ↦ by
          rw [← pow_add]; congr 1; have := mem_range.1 hk; omega, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
      have h2 : ∑ k ∈ range i, ((X + Δ) ^ k - X ^ k) * X ^ (i - 1 - k) =
          ∑ k ∈ range i, (X + Δ) ^ k * X ^ (i - 1 - k) - (i : A[X][X]) * X ^ (i - 1) := by
        rw [← h4, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [h2, C_mul, map_natCast]
      linear_combination (-(C (X ^ j) : A[X][X])) * h1
    rw [e]
    have h3 := mono_mem (A := A) (a := a) (b := b) (i := 0) (j := j) (V := a * j) (by simp)
    rw [pow_zero, mul_one] at h3
    refine mul_mem' h3 (mul_mem' hΔ (Ideal.sum_mem _ fun k hk ↦ ?_)
      (W := D + (b * (i - 1) + D - b)) le_rfl) ?_
    · have hk := mem_range.1 hk
      have hXk := pow_mem (X_mem (A := A) (a := a) (b := b)) k
      have := comp_sub_mem (f := X ^ k) hXk hΔ hbD
      rw [X_pow_comp] at this
      refine mul_mem' this (pow_mem X_mem (i - 1 - k)) ?_
      have e1 : k * b + (i - 1 - k) * b = b * (i - 1) := by
        rw [← add_mul, mul_comm]; congr 1; omega
      generalize k * b = u1 at *; generalize (i - 1 - k) * b = u2 at *
      generalize b * (i - 1) = u3 at *
      omega
    · have e2 : b * (i - 1) + b = b * i := by
        rw [← mul_add_one]; congr 1; omega
      generalize b * (i - 1) = u3 at *; generalize b * i = u4 at *; generalize a * j = u5 at *
      omega
  | zero => simp
  | add x y _ _ hx hy =>
    rw [add_comp, derivative_add, show x.comp (X + Δ) + y.comp (X + Δ) - (x + y) -
      Δ * (derivative x + derivative y) = (x.comp (X + Δ) - x - Δ * derivative x) +
      (y.comp (X + Δ) - y - Δ * derivative y) by ring]
    exact Ideal.add_mem _ hx hy
  | smul r x hx ih =>
    have h1 := comp_sub_mem hx hΔ hbD
    obtain ⟨c, hc⟩ : Δ ^ 2 ∣ r.comp (X + Δ) - r - Δ * derivative r := by
      obtain ⟨k, hk⟩ := binomExpansion (r.map C) X Δ
      refine ⟨k, ?_⟩
      simp only [eval_map, eval₂_C_X, derivative_map] at hk
      rw [comp, hk]
      ring
    rw [smul_eq_mul, mul_comp, derivative_mul, show r.comp (X + Δ) * x.comp (X + Δ) - r * x -
      Δ * (derivative r * x + r * derivative x) =
      r * (x.comp (X + Δ) - x - Δ * derivative x) + Δ * derivative r * (x.comp (X + Δ) - x) +
      (r.comp (X + Δ) - r - Δ * derivative r) * x.comp (X + Δ) by ring, hc]
    refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ ih) ?_) ?_
    · rw [mul_comm Δ, mul_assoc]
      exact Ideal.mul_mem_left _ _ (mul_mem' hΔ h1 (by omega))
    · rw [mul_comm (Δ ^ 2), mul_assoc]
      exact Ideal.mul_mem_left _ _ (mul_mem' (pow_mem hΔ 2) (comp_mem hx hΔ hbD) (by omega))

/-- Cancellation of a factor `u ≡ 1` modulo positive weight. -/
lemma cancel_mem {V : ℕ} {u f : A[X][X]} (hu : u - 1 ∈ wI a b 1) (h : u * f ∈ wI a b V) :
    f ∈ wI a b V := by
  suffices ∀ k ≤ V, f ∈ wI a b k from this V le_rfl
  intro k
  induction k with
  | zero => exact fun _ ↦ mem_zero f
  | succ k ih =>
    intro hk
    have e : f = u * f - (u - 1) * f := by ring
    rw [e]
    exact Ideal.sub_mem _ (mem_anti h hk) (mul_mem' hu (ih (by omega)) (by omega))

end Ideal

section Matrix

variable {R : Type*} [CommRing R] {n : Type*}

/-- Every entry of `M` lies in `J`. -/
def MI (J : Ideal R) (M : Matrix n n R) : Prop := ∀ i j, M i j ∈ J

lemma MI_zero (J : Ideal R) : MI J (0 : Matrix n n R) := fun _ _ ↦ J.zero_mem

lemma MI_add {J : Ideal R} {M N : Matrix n n R} (hM : MI J M) (hN : MI J N) : MI J (M + N) :=
  fun i j ↦ J.add_mem (hM i j) (hN i j)

lemma MI_sub {J : Ideal R} {M N : Matrix n n R} (hM : MI J M) (hN : MI J N) : MI J (M - N) :=
  fun i j ↦ J.sub_mem (hM i j) (hN i j)

lemma MI_neg {J : Ideal R} {M : Matrix n n R} (hM : MI J M) : MI J (-M) :=
  fun i j ↦ J.neg_mem_iff.2 (hM i j)

lemma MI_mono {J K : Ideal R} (h : J ≤ K) {M : Matrix n n R} (hM : MI J M) : MI K M :=
  fun i j ↦ h (hM i j)

lemma MI_mul_left [Fintype n] {J : Ideal R} (N : Matrix n n R) {M : Matrix n n R}
    (hM : MI J M) : MI J (N * M) :=
  fun _ j ↦ J.sum_mem fun k _ ↦ J.mul_mem_left _ (hM k j)

lemma MI_mul_right [Fintype n] {J : Ideal R} (N : Matrix n n R) {M : Matrix n n R}
    (hM : MI J M) : MI J (M * N) :=
  fun i _ ↦ J.sum_mem fun k _ ↦ J.mul_mem_right _ (hM i k)

lemma MI_mul [Fintype n] {I J K : Ideal R} (h : I * J ≤ K) {M N : Matrix n n R} (hM : MI I M)
    (hN : MI J N) : MI K (M * N) :=
  fun i j ↦ K.sum_mem fun k _ ↦ h (Ideal.mul_mem_mul (hM i k) (hN k j))

lemma MI_smul {I J K : Ideal R} (h : I * J ≤ K) {c : R} {M : Matrix n n R} (hc : c ∈ I)
    (hM : MI J M) : MI K (c • M) :=
  fun i j ↦ h (Ideal.mul_mem_mul hc (hM i j))

lemma MI_smul_left {J : Ideal R} (c : R) {M : Matrix n n R} (hM : MI J M) : MI J (c • M) :=
  fun i j ↦ J.mul_mem_left c (hM i j)

lemma MI_smul_of_mem {J : Ideal R} {c : R} (hc : c ∈ J) (M : Matrix n n R) : MI J (c • M) :=
  fun _ _ ↦ J.mul_mem_right _ hc

lemma MI_of {J : Ideal R} {x y z w : R} (hx : x ∈ J) (hy : y ∈ J) (hz : z ∈ J) (hw : w ∈ J) :
    MI J !![x, y; z, w] := by
  intro i j; fin_cases i <;> fin_cases j <;> simpa

end Matrix

end QSeries.WeightFiltration

end
