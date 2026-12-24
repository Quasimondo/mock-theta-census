module

public import MockTheta.N26P4
public import MockTheta.T2V38
public import QSeries.Modular.OddCharCusp
import Mathlib.Tactic

/-!
# Lemma P1 (v51): the theta pair `ĝ = (g₁, −g₇)` of weight 3/2

Notation of v51 (and v38 §2): `χ₁`, `χ₇` are the odd characters modulo 120 with
`χ₁ = +1` on `1, 59` and `−1` on `11, 19, 29, 31, 41, 49`, `χ₇ = +1` on `7, 17, 23, 37, 43, 53`
and `−1` on `13, 47` (on `1 ≤ n ≤ 59`; `χ(120 − n) = −χ(n)`) (`n60a_chi1`, `n60a_chi7`),
`χ̂ = (χ₁, −χ₇)ᵀ` (`n60a_chiHat`), `ĝ(z) = Σ_{n≥1} n·χ̂(n)·e^{πin²z/120}` (`n60a_g`),
`𝒮 = (2/√5)·[s₂, s₁; s₁, −s₂]` (`N26.n26_p4_S`).

* `n60a_F0`: the finite identity (F0),
  `(−i/√120)·Σ_{a mod 120} χ̂(a)·e^{2πima/120} = −𝒮·χ̂(m)` for all `m ∈ ℤ`. Through the sine form
  of `ĉ` it is Observation W of v38 (`T2.t2_key1`, `T2.t2_key7`, exact arithmetic in
  `ℚ(e^{πi/60})`) for `1 ≤ m ≤ 59`, extended to all `m` by periodicity and oddness;
* `n60a_S_law`: `ĝ(−1/z) = −(−iz)^{3/2}·𝒮·ĝ(z)`; `n60a_T2_law`:
  `ĝ(z − 2) = diag(e^{−πi/60}, e^{−49πi/60})·ĝ(z)`;
* `n60a_cusp0`, `n60a_cusp1`: the cusp bounds at `0` and `−1`;
* `n60_lemmaP1`: Lemma P1 (i)–(iii).
-/

@[expose] public section

open Complex Finset QSeries.Modular
open scoped Real

noncomputable section

namespace MockTheta.N60

open MockTheta.N26 MockTheta.T2

/-- `χ₁` modulo 120 (v38 §2): `+1` on `1, 59, 71, 79, 89, 91, 101, 109`, `−1` on
`11, 19, 29, 31, 41, 49, 61, 119`. -/
def n60a_chi1 (n : ℤ) : ℤ :=
  if n % 120 = 1 ∨ n % 120 = 59 ∨ n % 120 = 71 ∨ n % 120 = 79 ∨ n % 120 = 89 ∨
      n % 120 = 91 ∨ n % 120 = 101 ∨ n % 120 = 109 then 1
  else if n % 120 = 11 ∨ n % 120 = 19 ∨ n % 120 = 29 ∨ n % 120 = 31 ∨ n % 120 = 41 ∨
      n % 120 = 49 ∨ n % 120 = 61 ∨ n % 120 = 119 then -1 else 0

/-- `χ₇` modulo 120 (v38 §2): `+1` on `7, 17, 23, 37, 43, 53, 73, 107`, `−1` on
`13, 47, 67, 77, 83, 97, 103, 113`. -/
def n60a_chi7 (n : ℤ) : ℤ :=
  if n % 120 = 7 ∨ n % 120 = 17 ∨ n % 120 = 23 ∨ n % 120 = 37 ∨ n % 120 = 43 ∨
      n % 120 = 53 ∨ n % 120 = 73 ∨ n % 120 = 107 then 1
  else if n % 120 = 13 ∨ n % 120 = 47 ∨ n % 120 = 67 ∨ n % 120 = 77 ∨ n % 120 = 83 ∨
      n % 120 = 97 ∨ n % 120 = 103 ∨ n % 120 = 113 then -1 else 0

/-- `χ₁` with complex values. -/
def n60a_c1 (n : ℤ) : ℂ := (n60a_chi1 n : ℂ)

/-- `χ₇` with complex values. -/
def n60a_c7 (n : ℤ) : ℂ := (n60a_chi7 n : ℂ)

/-- `χ̂ = (χ₁, −χ₇)ᵀ` (v51). -/
def n60a_chiHat (n : ℤ) : Fin 2 → ℂ := ![n60a_c1 n, -n60a_c7 n]

/-- `ĝ(z) = Σ_{n≥1} n·χ̂(n)·e^{πin²z/120}` (v51; summed over `n ≥ 0`, the term `n = 0` is
`0`). -/
def n60a_g (z : ℂ) : Fin 2 → ℂ := fun i ↦
  ∑' n : ℕ, (n : ℂ) * n60a_chiHat n i * cexp (π * I * (n : ℂ) ^ 2 * z / 120)

/-! ## The characters -/

theorem n60a_chi1_emod (m : ℤ) : n60a_chi1 (m % 120) = n60a_chi1 m := by
  simp [n60a_chi1]

theorem n60a_chi7_emod (m : ℤ) : n60a_chi7 (m % 120) = n60a_chi7 m := by
  simp [n60a_chi7]

theorem n60a_chi1_add (m : ℤ) : n60a_chi1 (m + 120) = n60a_chi1 m := by
  simp [n60a_chi1]

theorem n60a_chi7_add (m : ℤ) : n60a_chi7 (m + 120) = n60a_chi7 m := by
  simp [n60a_chi7]

theorem n60a_c1_periodic : Function.Periodic n60a_c1 ((120 : ℕ) : ℤ) := fun m ↦ by
  simp [n60a_c1, n60a_chi1]

theorem n60a_c7_periodic : Function.Periodic n60a_c7 ((120 : ℕ) : ℤ) := fun m ↦ by
  simp [n60a_c7, n60a_chi7]

theorem n60a_chi1_neg (m : ℤ) : n60a_chi1 (-m) = -n60a_chi1 m := by
  have h0 := Int.emod_nonneg m (show (120 : ℤ) ≠ 0 by norm_num)
  have h1 := Int.emod_lt_of_pos m (show (0 : ℤ) < 120 by norm_num)
  have h2 : (-m) % 120 = (120 - m % 120) % 120 := by omega
  rw [n60a_chi1, n60a_chi1, h2]
  generalize m % 120 = r at h0 h1
  interval_cases r <;> decide

theorem n60a_chi7_neg (m : ℤ) : n60a_chi7 (-m) = -n60a_chi7 m := by
  have h0 := Int.emod_nonneg m (show (120 : ℤ) ≠ 0 by norm_num)
  have h1 := Int.emod_lt_of_pos m (show (0 : ℤ) < 120 by norm_num)
  have h2 : (-m) % 120 = (120 - m % 120) % 120 := by omega
  rw [n60a_chi7, n60a_chi7, h2]
  generalize m % 120 = r at h0 h1
  interval_cases r <;> decide

theorem n60a_c1_neg (m : ℤ) : n60a_c1 (-m) = -n60a_c1 m := by
  simp [n60a_c1, n60a_chi1_neg]

theorem n60a_c7_neg (m : ℤ) : n60a_c7 (-m) = -n60a_c7 m := by
  simp [n60a_c7, n60a_chi7_neg]

theorem n60a_sum_c1 (f : ℕ → ℂ) :
    ∑ a ∈ Finset.range 120, n60a_c1 a * f a =
      f 1 + f 59 + f 71 + f 79 + f 89 + f 91 + f 101 + f 109
        - f 11 - f 19 - f 29 - f 31 - f 41 - f 49 - f 61 - f 119 := by
  simp [Finset.sum_range_succ, n60a_c1, n60a_chi1]
  ring

theorem n60a_sum_c7 (f : ℕ → ℂ) :
    ∑ a ∈ Finset.range 120, n60a_c7 a * f a =
      f 7 + f 17 + f 23 + f 37 + f 43 + f 53 + f 73 + f 107
        - f 13 - f 47 - f 67 - f 77 - f 83 - f 97 - f 103 - f 113 := by
  simp [Finset.sum_range_succ, n60a_c7, n60a_chi7]
  ring

theorem n60a_u1_eq (b : ℕ) (hb : b ∈ Icc 1 59) : t2_u1 b = n60a_chi1 b := by
  simp only [mem_Icc] at hb
  obtain ⟨h1, h2⟩ := hb
  interval_cases b <;> decide

theorem n60a_u7_eq (b : ℕ) (hb : b ∈ Icc 1 59) : t2_u7 b = n60a_chi7 b := by
  simp only [mem_Icc] at hb
  obtain ⟨h1, h2⟩ := hb
  interval_cases b <;> decide

/-! ## The sine sums for all `m` -/

/-- `f_m(a) = sin(πam/60)`. -/
def n60a_f (m : ℤ) (a : ℕ) : ℝ := Real.sin (π * a * m / 60)

theorem n60a_f_add (m : ℤ) (a : ℕ) : n60a_f (m + 120) a = n60a_f m a := by
  rw [n60a_f, n60a_f, show π * (a : ℝ) * ((m + 120 : ℤ) : ℝ) / 60 =
    π * a * m / 60 + ((a : ℤ) : ℝ) * (2 * π) by push_cast; ring, Real.sin_add_int_mul_two_pi]

theorem n60a_f_neg (m : ℤ) (a : ℕ) : n60a_f (-m) a = -n60a_f m a := by
  rw [n60a_f, n60a_f, ← Real.sin_neg]; congr 1; push_cast; ring

theorem n60a_f_sixty (a : ℕ) : n60a_f 60 a = 0 := by
  rw [n60a_f, ← Real.sin_nat_mul_pi a]; congr 1; push_cast; ring

/-- A `120`-periodic odd function on `ℤ` that vanishes at `60` and on `1, …, 59` is `0`. -/
theorem n60a_zero_of_periodic {E : ℤ → ℝ} (hp : ∀ m, E (m + 120) = E m)
    (ho : ∀ m, E (-m) = -E m) (h60 : E 60 = 0) (hb : ∀ b : ℕ, b ∈ Icc 1 59 → E b = 0)
    (m : ℤ) : E m = 0 := by
  have hper : Function.Periodic E 120 := hp
  have h0 : E 0 = 0 := by have := ho 0; simp at this; linarith
  have hr0 := Int.emod_nonneg m (show (120 : ℤ) ≠ 0 by norm_num)
  have hr1 := Int.emod_lt_of_pos m (show (0 : ℤ) < 120 by norm_num)
  have hm : E m = E (m % 120) := by
    have := hper.int_mul (m / 120) (m % 120)
    rw [← this]; congr 1; push_cast; omega
  rw [hm]
  set r := m % 120
  rcases lt_trichotomy r 60 with h | h | h
  · rcases eq_or_lt_of_le hr0 with h' | h'
    · rw [← h', h0]
    · have := hb r.toNat (by simp only [mem_Icc]; omega)
      rwa [Int.toNat_of_nonneg hr0] at this
  · rw [h, h60]
  · have e1 : E r = E (r - 120) := by rw [← hp (r - 120)]; congr 1; ring
    have e2 : r - 120 = -((120 - r).toNat : ℤ) := by omega
    have := hb (120 - r).toNat (by simp only [mem_Icc]; omega)
    rw [e1, e2, ho, this, neg_zero]

/-- The sine sum of `χ₁` for `1 ≤ b ≤ 59` (Observation W of v38). -/
theorem n60a_key1_nat (b : ℕ) (hb : b ∈ Icc 1 59) :
    n60a_f b 1 - n60a_f b 11 - n60a_f b 19 - n60a_f b 29 - n60a_f b 31 - n60a_f b 41
      - n60a_f b 49 + n60a_f b 59 =
      -2 * (√2 * √3) * (Real.sin (2 * π / 5) * n60a_chi1 b - Real.sin (π / 5) * n60a_chi7 b) := by
  have h := t2_key1 b hb
  rw [t2_sum_u1 (fun a ↦ Real.sin (π * ((a * b : ℕ) : ℝ) / 60)), n60a_u1_eq b hb,
    n60a_u7_eq b hb] at h
  have e : ∀ a : ℕ, n60a_f b a = Real.sin (π * ((a * b : ℕ) : ℝ) / 60) := by
    intro a; rw [n60a_f]; congr 1; push_cast; ring
  simp only [e]
  exact h

/-- The sine sum of `χ₇` for `1 ≤ b ≤ 59` (Observation W of v38). -/
theorem n60a_key7_nat (b : ℕ) (hb : b ∈ Icc 1 59) :
    n60a_f b 7 - n60a_f b 13 + n60a_f b 17 + n60a_f b 23 + n60a_f b 37 + n60a_f b 43
      - n60a_f b 47 + n60a_f b 53 =
      2 * (√2 * √3) * (Real.sin (π / 5) * n60a_chi1 b + Real.sin (2 * π / 5) * n60a_chi7 b) := by
  have h := t2_key7 b hb
  rw [t2_sum_u7 (fun a ↦ Real.sin (π * ((a * b : ℕ) : ℝ) / 60)), n60a_u1_eq b hb,
    n60a_u7_eq b hb] at h
  have e : ∀ a : ℕ, n60a_f b a = Real.sin (π * ((a * b : ℕ) : ℝ) / 60) := by
    intro a; rw [n60a_f]; congr 1; push_cast; ring
  simp only [e]
  exact h

theorem n60a_key1 (m : ℤ) :
    n60a_f m 1 - n60a_f m 11 - n60a_f m 19 - n60a_f m 29 - n60a_f m 31 - n60a_f m 41
      - n60a_f m 49 + n60a_f m 59 =
      -2 * (√2 * √3) * (Real.sin (2 * π / 5) * n60a_chi1 m - Real.sin (π / 5) * n60a_chi7 m) := by
  have := n60a_zero_of_periodic (E := fun m ↦ n60a_f m 1 - n60a_f m 11 - n60a_f m 19
      - n60a_f m 29 - n60a_f m 31 - n60a_f m 41 - n60a_f m 49 + n60a_f m 59 -
      -2 * (√2 * √3) * (Real.sin (2 * π / 5) * n60a_chi1 m - Real.sin (π / 5) * n60a_chi7 m))
    (fun m ↦ by simp only [n60a_f_add, n60a_chi1_add, n60a_chi7_add])
    (fun m ↦ by simp only [n60a_f_neg, n60a_chi1_neg, n60a_chi7_neg]; push_cast; ring)
    (by simp only [n60a_f_sixty]; simp [n60a_chi1, n60a_chi7])
    (fun b hb ↦ by simp only [n60a_key1_nat b hb]; ring) m
  exact sub_eq_zero.mp this

theorem n60a_key7 (m : ℤ) :
    n60a_f m 7 - n60a_f m 13 + n60a_f m 17 + n60a_f m 23 + n60a_f m 37 + n60a_f m 43
      - n60a_f m 47 + n60a_f m 53 =
      2 * (√2 * √3) * (Real.sin (π / 5) * n60a_chi1 m + Real.sin (2 * π / 5) * n60a_chi7 m) := by
  have := n60a_zero_of_periodic (E := fun m ↦ n60a_f m 7 - n60a_f m 13 + n60a_f m 17
      + n60a_f m 23 + n60a_f m 37 + n60a_f m 43 - n60a_f m 47 + n60a_f m 53 -
      2 * (√2 * √3) * (Real.sin (π / 5) * n60a_chi1 m + Real.sin (2 * π / 5) * n60a_chi7 m))
    (fun m ↦ by simp only [n60a_f_add, n60a_chi1_add, n60a_chi7_add])
    (fun m ↦ by simp only [n60a_f_neg, n60a_chi1_neg, n60a_chi7_neg]; push_cast; ring)
    (by simp only [n60a_f_sixty]; simp [n60a_chi1, n60a_chi7])
    (fun b hb ↦ by simp only [n60a_key7_nat b hb]; ring) m
  exact sub_eq_zero.mp this

/-! ## The finite identity (F0) -/

/-- `sin(2πm(120 − a)/120) = −sin(2πma/120)`. -/
theorem n60a_sin_refl (m : ℤ) (a : ℕ) (ha : a ≤ 120) :
    Real.sin (2 * π * m * ((120 - a : ℕ) : ℝ) / ((120 : ℕ) : ℝ)) = -n60a_f m a := by
  rw [n60a_f, ← Real.sin_int_mul_two_pi_sub _ m]
  congr 1
  push_cast [Nat.cast_sub ha]
  ring

theorem n60a_sin_eq (m : ℤ) (a : ℕ) :
    Real.sin (2 * π * m * (a : ℝ) / ((120 : ℕ) : ℝ)) = n60a_f m a := by
  rw [n60a_f]; congr 1; push_cast; ring

theorem n60a_scal : 1 / (√(120 : ℕ) : ℝ) * (2 * (2 * (√2 * √3))) = 2 / √5 := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have h3 : (0 : ℝ) < √3 := by positivity
  have h5 : (0 : ℝ) < √5 := by positivity
  have e : (√(120 : ℕ) : ℝ) = 2 * √2 * √3 * √5 := by
    rw [show ((120 : ℕ) : ℝ) = 2 ^ 2 * 2 * 3 * 5 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [e]
  field_simp

/-- (F0), first component: `χ̂₁ = −(2/√5)·(s₂χ₁ − s₁χ₇)`. -/
theorem n60a_hat1 (m : ℤ) :
    oddCharHat 120 n60a_c1 m = -(((2 / √5 : ℝ) : ℂ) *
      ((Real.sin (2 * π / 5) : ℝ) * n60a_c1 m - (Real.sin (π / 5) : ℝ) * n60a_c7 m)) := by
  rw [oddCharHat_eq_sin n60a_c1_periodic n60a_c1_neg, n60a_sum_c1]
  have r : ∀ a : ℕ, a ≤ 120 → ((Real.sin (2 * π * m * ((120 - a : ℕ) : ℝ) / ((120 : ℕ) : ℝ)) :
      ℝ) : ℂ) = -((n60a_f m a : ℝ) : ℂ) := fun a ha ↦ by rw [n60a_sin_refl m a ha]; push_cast; rfl
  have e : ∀ a : ℕ, ((Real.sin (2 * π * m * (a : ℝ) / ((120 : ℕ) : ℝ)) : ℝ) : ℂ) =
      ((n60a_f m a : ℝ) : ℂ) := fun a ↦ by rw [n60a_sin_eq]
  rw [show (71 : ℕ) = 120 - 49 from rfl, show (79 : ℕ) = 120 - 41 from rfl,
    show (89 : ℕ) = 120 - 31 from rfl, show (91 : ℕ) = 120 - 29 from rfl,
    show (101 : ℕ) = 120 - 19 from rfl, show (109 : ℕ) = 120 - 11 from rfl,
    show (61 : ℕ) = 120 - 59 from rfl, show (119 : ℕ) = 120 - 1 from rfl]
  simp only [r _ (by norm_num : (49 : ℕ) ≤ 120), r _ (by norm_num : (41 : ℕ) ≤ 120),
    r _ (by norm_num : (31 : ℕ) ≤ 120), r _ (by norm_num : (29 : ℕ) ≤ 120),
    r _ (by norm_num : (19 : ℕ) ≤ 120), r _ (by norm_num : (11 : ℕ) ≤ 120),
    r _ (by norm_num : (59 : ℕ) ≤ 120), r _ (by norm_num : (1 : ℕ) ≤ 120), e]
  have h := congrArg (fun x : ℝ ↦ (x : ℂ)) (n60a_key1 m)
  have hs := congrArg (fun x : ℝ ↦ (x : ℂ)) n60a_scal
  rw [n60a_c1, n60a_c7]
  push_cast at h hs ⊢
  linear_combination (1 / (√120 : ℂ)) * 2 * h - (Complex.sin (2 * π / 5) *
    n60a_chi1 m - Complex.sin (π / 5) * n60a_chi7 m) * hs

/-- (F0), second component: `χ̂₇ = (2/√5)·(s₁χ₁ + s₂χ₇)`. -/
theorem n60a_hat7 (m : ℤ) :
    oddCharHat 120 n60a_c7 m = ((2 / √5 : ℝ) : ℂ) *
      ((Real.sin (π / 5) : ℝ) * n60a_c1 m + (Real.sin (2 * π / 5) : ℝ) * n60a_c7 m) := by
  rw [oddCharHat_eq_sin n60a_c7_periodic n60a_c7_neg, n60a_sum_c7]
  have r : ∀ a : ℕ, a ≤ 120 → ((Real.sin (2 * π * m * ((120 - a : ℕ) : ℝ) / ((120 : ℕ) : ℝ)) :
      ℝ) : ℂ) = -((n60a_f m a : ℝ) : ℂ) := fun a ha ↦ by rw [n60a_sin_refl m a ha]; push_cast; rfl
  have e : ∀ a : ℕ, ((Real.sin (2 * π * m * (a : ℝ) / ((120 : ℕ) : ℝ)) : ℝ) : ℂ) =
      ((n60a_f m a : ℝ) : ℂ) := fun a ↦ by rw [n60a_sin_eq]
  rw [show (73 : ℕ) = 120 - 47 from rfl, show (107 : ℕ) = 120 - 13 from rfl,
    show (67 : ℕ) = 120 - 53 from rfl, show (77 : ℕ) = 120 - 43 from rfl,
    show (83 : ℕ) = 120 - 37 from rfl, show (97 : ℕ) = 120 - 23 from rfl,
    show (103 : ℕ) = 120 - 17 from rfl, show (113 : ℕ) = 120 - 7 from rfl]
  simp only [r _ (by norm_num : (47 : ℕ) ≤ 120), r _ (by norm_num : (13 : ℕ) ≤ 120),
    r _ (by norm_num : (53 : ℕ) ≤ 120), r _ (by norm_num : (43 : ℕ) ≤ 120),
    r _ (by norm_num : (37 : ℕ) ≤ 120), r _ (by norm_num : (23 : ℕ) ≤ 120),
    r _ (by norm_num : (17 : ℕ) ≤ 120), r _ (by norm_num : (7 : ℕ) ≤ 120), e]
  have h := congrArg (fun x : ℝ ↦ (x : ℂ)) (n60a_key7 m)
  have hs := congrArg (fun x : ℝ ↦ (x : ℂ)) n60a_scal
  rw [n60a_c1, n60a_c7]
  push_cast at h hs ⊢
  linear_combination (1 / (√120 : ℂ)) * 2 * h + (Complex.sin (π / 5) *
    n60a_chi1 m + Complex.sin (2 * π / 5) * n60a_chi7 m) * hs

/-- `𝒮v = (2/√5)·(s₂v₀ + s₁v₁, s₁v₀ − s₂v₁)`. -/
theorem n60a_S_mulVec (v : Fin 2 → ℂ) :
    n26_p4_S.mulVec v =
      ![((2 / √5 : ℝ) : ℂ) * ((Real.sin (2 * π / 5) : ℝ) * v 0 + (Real.sin (π / 5) : ℝ) * v 1),
        ((2 / √5 : ℝ) : ℂ) *
          ((Real.sin (π / 5) : ℝ) * v 0 - (Real.sin (2 * π / 5) : ℝ) * v 1)] := by
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, n26_p4_S]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, n26_p4_S]; ring

/-- **(F0)** (v51 §1): `(−i/√120)·Σ_{a mod 120} χ̂(a)·e^{2πima/120} = −𝒮·χ̂(m)` for all
`m ∈ ℤ`. -/
theorem n60a_F0 (m : ℤ) :
    (fun i ↦ -I / (√120 : ℝ) * ∑ a ∈ Finset.range 120,
      n60a_chiHat a i * cexp (2 * π * I * m * a / 120)) = -n26_p4_S.mulVec (n60a_chiHat m) := by
  have h1 := n60a_hat1 m
  have h7 := n60a_hat7 m
  simp only [oddCharHat, Nat.cast_ofNat] at h1 h7
  rw [n60a_S_mulVec]
  ext i
  fin_cases i
  · simp only [n60a_chiHat, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Pi.neg_apply, h1]
    ring
  · simp only [n60a_chiHat, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg, h7]
    ring

/-! ## The `S`-law -/

theorem n60a_g_zero (z : ℂ) : n60a_g z 0 = oddCharTheta 120 n60a_c1 z := by
  simp only [n60a_g, oddCharTheta, n60a_chiHat, Matrix.cons_val_zero, Nat.cast_ofNat]

theorem n60a_g_one (z : ℂ) : n60a_g z 1 = -oddCharTheta 120 n60a_c7 z := by
  simp only [n60a_g, oddCharTheta, n60a_chiHat, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Nat.cast_ofNat]
  rw [← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  ring

theorem n60a_im_inv {w : ℂ} (hw : 0 < w.im) : 0 < (-1 / w).im := by
  rw [im_neg_inv]
  have hw0 : w ≠ 0 := fun h ↦ by rw [h, zero_im] at hw; exact lt_irrefl _ hw
  have := norm_pos_iff.2 hw0
  positivity

/-- `(−i·(−1/z))^{−3/2} = (−iz)^{3/2}` for `Im z > 0`. -/
theorem n60a_cpow_inv {z : ℂ} (hz : 0 < z.im) :
    (-I * (-1 / z)) ^ (-(3 : ℂ) / 2) = (-I * z) ^ ((3 : ℂ) / 2) := by
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_im] at hz; exact lt_irrefl _ hz
  have e : -I * (-1 / z) = (-I * z)⁻¹ := by
    rw [mul_inv, inv_neg, Complex.inv_I, neg_neg]; ring
  have harg : (-I * z).arg ≠ π := by
    intro h
    have hre : 0 < (-I * z).re := by simp [hz]
    rw [Complex.arg_eq_pi_iff] at h
    linarith [h.1]
  rw [e, Complex.inv_cpow _ _ harg, neg_div, Complex.cpow_neg, inv_inv]

/-- `F_{χ₁}(−1/z) = −(−iz)^{3/2}·(2/√5)·(s₂F_{χ₁}(z) − s₁F_{χ₇}(z))`. -/
theorem n60a_F1_S {z : ℂ} (hz : 0 < z.im) :
    oddCharTheta 120 n60a_c1 (-1 / z) = -((-I * z) ^ ((3 : ℂ) / 2) * (((2 / √5 : ℝ) : ℂ) *
      ((Real.sin (2 * π / 5) : ℝ) * oddCharTheta 120 n60a_c1 z
        - (Real.sin (π / 5) : ℝ) * oddCharTheta 120 n60a_c7 z))) := by
  have hw := n60a_im_inv hz
  rw [oddCharTheta_S_inv (by norm_num) n60a_c1_periodic n60a_c1_neg hw, n60a_cpow_inv hz,
    show -1 / (-1 / z) = z by field_simp,
    show oddCharHat 120 n60a_c1 = fun n ↦
      (-(((2 / √5 : ℝ) : ℂ) * (Real.sin (2 * π / 5) : ℝ))) * n60a_c1 n
        + (((2 / √5 : ℝ) : ℂ) * (Real.sin (π / 5) : ℝ)) * n60a_c7 n from
      funext fun n ↦ by rw [n60a_hat1]; ring,
    oddCharTheta_lin (by norm_num) n60a_c1_periodic n60a_c7_periodic _ _ hz]
  ring

/-- `F_{χ₇}(−1/z) = (−iz)^{3/2}·(2/√5)·(s₁F_{χ₁}(z) + s₂F_{χ₇}(z))`. -/
theorem n60a_F7_S {z : ℂ} (hz : 0 < z.im) :
    oddCharTheta 120 n60a_c7 (-1 / z) = (-I * z) ^ ((3 : ℂ) / 2) * (((2 / √5 : ℝ) : ℂ) *
      ((Real.sin (π / 5) : ℝ) * oddCharTheta 120 n60a_c1 z
        + (Real.sin (2 * π / 5) : ℝ) * oddCharTheta 120 n60a_c7 z)) := by
  have hw := n60a_im_inv hz
  rw [oddCharTheta_S_inv (by norm_num) n60a_c7_periodic n60a_c7_neg hw, n60a_cpow_inv hz,
    show -1 / (-1 / z) = z by field_simp,
    show oddCharHat 120 n60a_c7 = fun n ↦
      (((2 / √5 : ℝ) : ℂ) * (Real.sin (π / 5) : ℝ)) * n60a_c1 n
        + (((2 / √5 : ℝ) : ℂ) * (Real.sin (2 * π / 5) : ℝ)) * n60a_c7 n from
      funext fun n ↦ by rw [n60a_hat7]; ring,
    oddCharTheta_lin (by norm_num) n60a_c1_periodic n60a_c7_periodic _ _ hz]
  ring

/-- **The `S`-law of Lemma P1 (ii):** `ĝ(−1/z) = −(−iz)^{3/2}·𝒮·ĝ(z)` for `Im z > 0`. -/
theorem n60a_S_law {z : ℂ} (hz : 0 < z.im) :
    n60a_g (-1 / z) = -((-I * z) ^ ((3 : ℂ) / 2) • n26_p4_S.mulVec (n60a_g z)) := by
  rw [n60a_S_mulVec]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      n60a_g_zero, n60a_g_one, n60a_F1_S hz]
    ring
  · simp only [Fin.mk_one, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, n60a_g_zero, n60a_g_one, n60a_F7_S hz]
    ring

/-! ## The shift `z → z − 2` -/

theorem n60a_sq_emod (n : ℤ) : n ^ 2 % 120 = (n % 120) ^ 2 % 120 := by
  rw [sq, sq, Int.mul_emod]

theorem n60a_chi1_sq (n : ℤ) : n60a_chi1 n * (n ^ 2 % 120) = n60a_chi1 n := by
  have h0 := Int.emod_nonneg n (show (120 : ℤ) ≠ 0 by norm_num)
  have h1 := Int.emod_lt_of_pos n (show (0 : ℤ) < 120 by norm_num)
  rw [n60a_sq_emod, ← n60a_chi1_emod]
  generalize n % 120 = r at h0 h1
  interval_cases r <;> decide

theorem n60a_chi7_sq (n : ℤ) : n60a_chi7 n * (n ^ 2 % 120) = 49 * n60a_chi7 n := by
  have h0 := Int.emod_nonneg n (show (120 : ℤ) ≠ 0 by norm_num)
  have h1 := Int.emod_lt_of_pos n (show (0 : ℤ) < 120 by norm_num)
  rw [n60a_sq_emod, ← n60a_chi7_emod]
  generalize n % 120 = r at h0 h1
  interval_cases r <;> decide

/-- `e^{−πin²/60}` depends only on `n² mod 120`. -/
theorem n60a_exp_sq (n : ℤ) (j : ℤ) (h : n ^ 2 % 120 = j) :
    cexp (π * I * (n : ℂ) ^ 2 * (-2) / 120) = cexp (-(π * I * j / 60)) := by
  rw [← cexp_add_int_mul (-(π * I * j / 60)) (-(n ^ 2 / 120))]
  congr 1
  have e := Int.emod_add_ediv_mul (n ^ 2) 120
  rw [h] at e
  have e' : ((n : ℂ)) ^ 2 = (j : ℂ) + ((n ^ 2 / 120 : ℤ) : ℂ) * 120 := by
    exact_mod_cast e.symm
  rw [e']
  push_cast
  ring

theorem n60a_c1_twist (n : ℤ) :
    n60a_c1 n * cexp (π * I * (n : ℂ) ^ 2 * (-2) / 120) = cexp (-(π * I / 60)) * n60a_c1 n := by
  by_cases h : n60a_chi1 n = 0
  · simp [n60a_c1, h]
  · have h1 : n ^ 2 % 120 = 1 := by
      have := n60a_chi1_sq n
      have h' : n60a_chi1 n * (n ^ 2 % 120 - 1) = 0 := by linarith
      rcases mul_eq_zero.1 h' with h'' | h''
      · exact absurd h'' h
      · linarith
    rw [n60a_exp_sq n 1 h1]
    push_cast
    ring_nf

theorem n60a_c7_twist (n : ℤ) :
    n60a_c7 n * cexp (π * I * (n : ℂ) ^ 2 * (-2) / 120) =
      cexp (-(49 * π * I / 60)) * n60a_c7 n := by
  by_cases h : n60a_chi7 n = 0
  · simp [n60a_c7, h]
  · have h1 : n ^ 2 % 120 = 49 := by
      have := n60a_chi7_sq n
      have h' : n60a_chi7 n * (n ^ 2 % 120 - 49) = 0 := by linarith
      rcases mul_eq_zero.1 h' with h'' | h''
      · exact absurd h'' h
      · linarith
    rw [n60a_exp_sq n 49 h1]
    push_cast
    ring_nf

/-- **The shift of Lemma P1 (ii):** `ĝ(z − 2) = diag(e^{−πi/60}, e^{−49πi/60})·ĝ(z)`. -/
theorem n60a_T2_law (z : ℂ) :
    n60a_g (z - 2) =
      (Matrix.diagonal ![cexp (-(π * I / 60)), cexp (-(49 * π * I / 60))]).mulVec (n60a_g z) := by
  ext i
  simp only [Matrix.mulVec_diagonal, n60a_g, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [show π * I * (n : ℂ) ^ 2 * (z - 2) / 120 =
    π * I * (n : ℂ) ^ 2 * z / 120 + π * I * ((n : ℤ) : ℂ) ^ 2 * (-2) / 120 by push_cast; ring,
    Complex.exp_add]
  fin_cases i
  · have h := n60a_c1_twist n
    simp only [n60a_chiHat, Fin.zero_eta, Matrix.cons_val_zero]
    linear_combination ((n : ℂ) * cexp (π * I * (n : ℂ) ^ 2 * z / 120)) * h
  · have h := n60a_c7_twist n
    simp only [n60a_chiHat, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination (-((n : ℂ) * cexp (π * I * (n : ℂ) ^ 2 * z / 120))) * h

/-! ## The cusps `0` and `−1` -/

/-- **The cusp `0` (Lemma P1 (iii)):** in the sector `δ ≤ arg z ≤ π − δ` with `|z| ≤ 1`,
`|ĝ(z)_i| ≤ C·|z|^{−3/2}·e^{−π·Im(−1/z)/120}`. -/
theorem n60a_cusp0 {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, δ ≤ z.arg → z.arg ≤ π - δ → ‖z‖ ≤ 1 → ∀ i,
      ‖n60a_g z i‖ ≤ C * ‖z‖ ^ (-(3 / 2 : ℝ)) * Real.exp (-π * (-1 / z).im / 120) := by
  have hs : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  obtain ⟨C1, hC1, h1⟩ := oddCharTheta_cusp_le (M := 120) (by norm_num) n60a_c1_periodic
    n60a_c1_neg hs
  obtain ⟨C7, hC7, h7⟩ := oddCharTheta_cusp_le (M := 120) (by norm_num) n60a_c7_periodic
    n60a_c7_neg hs
  refine ⟨C1 + C7, by positivity, fun z hz1 hz2 hz3 i ↦ ?_⟩
  obtain ⟨him, hY⟩ := sector_im_inv_ge hδ hδ' hz1 hz2 hz3
  have hP : 0 ≤ ‖z‖ ^ (-(3 / 2 : ℝ)) * Real.exp (-π * (-1 / z).im / 120) := by positivity
  have a1 := h1 z him hY
  have a7 := h7 z him hY
  push_cast at a1 a7
  fin_cases i
  · simp only [Fin.zero_eta, n60a_g_zero]
    nlinarith
  · simp only [Fin.mk_one, n60a_g_one, norm_neg]
    nlinarith

/-- `ĝ(w)` near `−1`: `ĝ(z − 1)_i = ±F_{c}(z)` with `c(n) = χ(n)·e^{−πin²/120}`. -/
theorem n60a_g_sub_one (z : ℂ) :
    n60a_g (z - 1) 0 = oddCharTheta 120
        (fun n ↦ n60a_c1 n * cexp (π * I * (n : ℂ) ^ 2 * ((-1 : ℤ) : ℂ) / ((120 : ℕ) : ℂ))) z ∧
      n60a_g (z - 1) 1 = -oddCharTheta 120
        (fun n ↦ n60a_c7 n * cexp (π * I * (n : ℂ) ^ 2 * ((-1 : ℤ) : ℂ) / ((120 : ℕ) : ℂ))) z := by
  have e : z - 1 = z + ((-1 : ℤ) : ℂ) := by push_cast; ring
  rw [n60a_g_zero, n60a_g_one, e, oddCharTheta_add, oddCharTheta_add]
  exact ⟨rfl, rfl⟩

/-- **The cusp `−1` (Lemma P1 (iii)):** in the sector `δ ≤ arg(z + 1) ≤ π − δ` with
`|z + 1| ≤ 1`, `|ĝ(z)_i| ≤ C·|z + 1|^{−3/2}·e^{−π·Im(−1/(z + 1))/120}`. -/
theorem n60a_cusp1 {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, δ ≤ (z + 1).arg → (z + 1).arg ≤ π - δ → ‖z + 1‖ ≤ 1 → ∀ i,
      ‖n60a_g z i‖ ≤
        C * ‖z + 1‖ ^ (-(3 / 2 : ℝ)) * Real.exp (-π * (-1 / (z + 1)).im / 120) := by
  have hs : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  have hE : Even (120 : ℕ) := by decide
  obtain ⟨C1, hC1, h1⟩ := oddCharTheta_cusp_le (M := 120) (by norm_num)
    (periodic_twist hE n60a_c1_periodic (-1)) (odd_twist n60a_c1_neg _) hs
  obtain ⟨C7, hC7, h7⟩ := oddCharTheta_cusp_le (M := 120) (by norm_num)
    (periodic_twist hE n60a_c7_periodic (-1)) (odd_twist n60a_c7_neg _) hs
  refine ⟨C1 + C7, by positivity, fun z hz1 hz2 hz3 i ↦ ?_⟩
  obtain ⟨him, hY⟩ := sector_im_inv_ge hδ hδ' hz1 hz2 hz3
  have hP : 0 ≤ ‖z + 1‖ ^ (-(3 / 2 : ℝ)) * Real.exp (-π * (-1 / (z + 1)).im / 120) := by
    positivity
  have a1 := h1 (z + 1) him hY
  have a7 := h7 (z + 1) him hY
  obtain ⟨g0, g1⟩ := n60a_g_sub_one (z + 1)
  rw [add_sub_cancel_right] at g0 g1
  rw [Nat.cast_ofNat] at a1 a7
  fin_cases i
  · simp only [Fin.zero_eta, g0]
    nlinarith
  · simp only [Fin.mk_one, g1, norm_neg]
    nlinarith

/-! ## Lemma P1 -/

/-- **Lemma P1** of v51: (i) for an odd `120`-periodic `c`, `F_c(z) = (−iz)^{−3/2}·F_ĉ(−1/z)`
for `Im z > 0`, where `F_c(z) = Σ_{n≥1} n·c(n)·e^{πin²z/120}` and
`ĉ(m) = (−i/√120)·Σ_{a mod 120} c(a)·e^{2πima/120}`; (ii) `ĝ(−1/z) = −(−iz)^{3/2}·𝒮·ĝ(z)` and
`ĝ(z − 2) = diag(e^{−πi/60}, e^{−49πi/60})·ĝ(z)`; (iii) `ĝ` is exponentially small at the cusps
`0` and `−1`: in every sector `δ ≤ arg z ≤ π − δ`,
`|ĝ(z)| ≤ C_δ·|z|^{−3/2}·e^{−π·Im(−1/z)/120}` for `|z| ≤ 1`, and the same with `z + 1` in place
of `z` near `−1`.

Scope: all three parts. (i) is `N26.n26_p4_lemmaP1_i` (`F_c = oddCharTheta 120 c`,
`ĉ = oddCharHat 120 c`). In (ii), (iii) `ĝ = n60a_g : ℂ → Fin 2 → ℂ` with `χ̂ = (χ₁, −χ₇)ᵀ`
(`n60a_chi1`, `n60a_chi7`, the characters of v38 §2 modulo 120), `𝒮 = N26.n26_p4_S` acting by
`Matrix.mulVec`, principal powers; `Im z > 0` in the `S`-law, the shift law for all `z`. (iii)
for both components separately, for every `δ ∈ (0, π/2]` with a constant `C ≥ 0`; near `−1`
the sector is `δ ≤ arg(z + 1) ≤ π − δ` with `|z + 1| ≤ 1`. The finite identity (F0) of the
proof is `n60a_F0`.

[formalises: v51 Lemma P1] -/
theorem n60_lemmaP1 :
    (∀ c : ℤ → ℂ, Function.Periodic c ((120 : ℕ) : ℤ) → (∀ n, c (-n) = -c n) →
      ∀ z : ℂ, 0 < z.im →
        oddCharTheta 120 c z =
          (-I * z) ^ (-(3 : ℂ) / 2) * oddCharTheta 120 (oddCharHat 120 c) (-1 / z)) ∧
    (∀ z : ℂ, 0 < z.im →
      n60a_g (-1 / z) = -((-I * z) ^ ((3 : ℂ) / 2) • n26_p4_S.mulVec (n60a_g z))) ∧
    (∀ z : ℂ, n60a_g (z - 2) =
      (Matrix.diagonal ![cexp (-(π * I / 60)), cexp (-(49 * π * I / 60))]).mulVec (n60a_g z)) ∧
    (∀ δ : ℝ, 0 < δ → δ ≤ π / 2 → ∃ C : ℝ, 0 ≤ C ∧
      (∀ z : ℂ, δ ≤ z.arg → z.arg ≤ π - δ → ‖z‖ ≤ 1 → ∀ i,
        ‖n60a_g z i‖ ≤ C * ‖z‖ ^ (-(3 / 2 : ℝ)) * Real.exp (-π * (-1 / z).im / 120)) ∧
      (∀ z : ℂ, δ ≤ (z + 1).arg → (z + 1).arg ≤ π - δ → ‖z + 1‖ ≤ 1 → ∀ i,
        ‖n60a_g z i‖ ≤
          C * ‖z + 1‖ ^ (-(3 / 2 : ℝ)) * Real.exp (-π * (-1 / (z + 1)).im / 120))) := by
  refine ⟨fun c hper hodd z hz ↦ n26_p4_lemmaP1_i hper hodd hz, fun z hz ↦ n60a_S_law hz,
    n60a_T2_law, fun δ hδ hδ' ↦ ?_⟩
  obtain ⟨C0, hC0, h0⟩ := n60a_cusp0 hδ hδ'
  obtain ⟨C1, hC1, h1⟩ := n60a_cusp1 hδ hδ'
  refine ⟨C0 + C1, by positivity, fun z a b c i ↦ (h0 z a b c i).trans ?_,
    fun z a b c i ↦ (h1 z a b c i).trans ?_⟩
  · have : 0 ≤ ‖z‖ ^ (-(3 / 2 : ℝ)) * Real.exp (-π * (-1 / z).im / 120) := by positivity
    nlinarith
  · have : 0 ≤ ‖z + 1‖ ^ (-(3 / 2 : ℝ)) * Real.exp (-π * (-1 / (z + 1)).im / 120) := by
      positivity
    nlinarith

end MockTheta.N60
