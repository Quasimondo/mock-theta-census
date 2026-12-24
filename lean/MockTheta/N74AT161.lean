module

public import MockTheta.N69CP162
public import QSeries.Analytic.TwoSidedGeom
import Mathlib.Tactic

/-!
# v168 Theorem 161: the fifth-order family at a root of unity of even order

`ζ` a primitive root of unity of even order `N = 2M`, `q = ζe^{−t}`, `T_n(e) = q^{n²+en/2}/(−q)_n`
(here with `e = 2k`, `k ∈ ℤ`), `Φ(e) = Σ_n T_n(e)`, `E = Σ_b T_{Nb}(0)`,
`x_N = e^{−u_N} = φ^{−1/N}` and `Λ_e(ζ) = Σ_{c<N} ζ^{c²+ec/2} x_N^{2c+e/2}/(−ζx_N; ζ)_c`.

The proof is the text's window argument: the blocks `n = Nb + c`, `c < N`, have
`Σ_c T_{Nb+c}(e) = T_{Nb}(0)·A_e(e^{−Nbt}, t)` with `A_e` continuous at `(x_N, 0)` and
`A_e(x_N, 0) = Λ_e`; in the window `|Nbt − u_N| ≤ ε` the phases of the `T_{Nb}(0)` drift by at
most `O(ε)` (the ratio of consecutive blocks is `e^{−(2b+1)N²t}/D_b` with `D_b` within `O(t)` of a
positive real number, `n69_c_block_sub`), and outside the window Lemma P162 (d) makes the terms
exponentially smaller than the largest one.

* `n74_a_lemmaP156`: `Φ(e) + Φ(e + 2) = 2 + q^{1+e/2}Φ(e + 4)` for every even `e` (analytic form);
* `n74_a_T161`: the theorem.
-/

@[expose] public section

open Finset Complex QSeries.Analytic Filter Topology

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.N69

/-! ### Definitions -/

/-- `T_n(2k) = q^{n² + kn}/(−q)_n` at `q = ζe^{−t}`, for every integer `k`. -/
def n74_a_T (ζ : ℂ) (t : ℝ) (k : ℤ) (n : ℕ) : ℂ :=
  (ζ * cexp (-t)) ^ ((n : ℤ) ^ 2 + k * n) / qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) n

/-- `Φ(2k) = Σ_n T_n(2k)`; `f₀ = Φ(0)`, `f₁ = Φ(2)`. -/
def n74_a_Phi (ζ : ℂ) (t : ℝ) (k : ℤ) : ℂ := ∑' n : ℕ, n74_a_T ζ t k n

/-- `E = Σ_b T_{Nb}(0)`, `N = 2M`: the part of `f₀` with `n ≡ 0 mod N`. -/
def n74_a_E (M : ℕ) (ζ : ℂ) (t : ℝ) : ℂ := ∑' b : ℕ, n74_a_T ζ t 0 (2 * M * b)

/-- `x_N = e^{−u_N} = φ^{−1/N}`, `N = 2M`. -/
def n74_a_x (M : ℕ) : ℝ := Real.exp (-n57c_uN (2 * M))

/-- `Λ_{2k}(ζ) = Σ_{c<N} ζ^{c²+kc} x_N^{2c+k}/(−ζx_N; ζ)_c` for `k ≥ 0`. -/
def n74_a_Lam (M : ℕ) (ζ : ℂ) (k : ℕ) : ℂ :=
  ∑ c ∈ range (2 * M), ζ ^ (c ^ 2 + k * c) * ((n74_a_x M : ℝ) : ℂ) ^ (2 * c + k) /
    qPochhammer (-(ζ * (n74_a_x M : ℝ))) ζ c

/-- Auxiliary: `(λ_{−2m}, λ_{2−2m})`. -/
def n74_a_lamAux (M : ℕ) (ζ : ℂ) : ℕ → ℂ × ℂ
  | 0 => (n74_a_Lam M ζ 0, n74_a_Lam M ζ 1)
  | m + 1 => (ζ ^ (-(m : ℤ)) * (n74_a_lamAux M ζ m).2 - (n74_a_lamAux M ζ m).1,
      (n74_a_lamAux M ζ m).1)

/-- `λ_{2k}`: `Λ_{2k}` for `k ≥ 0`, and `λ_e = ζ^{1+e/2}λ_{e+4} − λ_{e+2}` below. -/
def n74_a_lam (M : ℕ) (ζ : ℂ) (k : ℤ) : ℂ :=
  if 0 ≤ k then n74_a_Lam M ζ k.toNat else (n74_a_lamAux M ζ (-k).toNat).1

/-- `π²/(15N²)`, `N = 2M`. -/
def n74_a_H (M : ℕ) : ℝ := Real.pi ^ 2 / (15 * ((2 * M : ℕ) : ℝ) ^ 2)

lemma n74_a_lam_neg_nat (M : ℕ) (ζ : ℂ) (m : ℕ) :
    n74_a_lam M ζ (-(m : ℤ)) = (n74_a_lamAux M ζ m).1 := by
  unfold n74_a_lam
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [n74_a_lamAux]
  · rw [ite_eq_right_iff.2 (fun h ↦ absurd h (by omega))]
    simp

lemma n74_a_lam_one_sub_nat (M : ℕ) (ζ : ℂ) (m : ℕ) :
    n74_a_lam M ζ (1 - (m : ℤ)) = (n74_a_lamAux M ζ m).2 := by
  rcases m with _ | m
  · simp [n74_a_lam, n74_a_lamAux]
  · rw [show (1 : ℤ) - ((m + 1 : ℕ) : ℤ) = -(m : ℤ) by push_cast; ring, n74_a_lam_neg_nat]
    rfl

/-- The recurrence of the `λ_e` below `e = 0`: `λ_e = ζ^{1+e/2}λ_{e+4} − λ_{e+2}` (`e = 2k < 0`). -/
lemma n74_a_lam_rec (M : ℕ) (ζ : ℂ) {k : ℤ} (hk : k < 0) :
    n74_a_lam M ζ k = ζ ^ (1 + k) * n74_a_lam M ζ (k + 2) - n74_a_lam M ζ (k + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -((m + 1 : ℕ) : ℤ) := ⟨(-k - 1).toNat, by omega⟩
  rw [n74_a_lam_neg_nat, show -((m + 1 : ℕ) : ℤ) + 2 = 1 - (m : ℤ) by push_cast; ring,
    show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by push_cast; ring, n74_a_lam_neg_nat,
    n74_a_lam_one_sub_nat, show 1 + -((m + 1 : ℕ) : ℤ) = -(m : ℤ) by push_cast; ring]
  rfl

lemma n74_a_lam_nat (M : ℕ) (ζ : ℂ) (k : ℕ) : n74_a_lam M ζ k = n74_a_Lam M ζ k := by
  simp [n74_a_lam]

/-! ### The terms -/

section Terms

variable {M : ℕ} {ζ : ℂ}

lemma n74_a_norm_q (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (t : ℝ) :
    ‖ζ * cexp (-t)‖ = Real.exp (-t) := by
  rw [n55d_q_eq, ← pow_one (((Real.exp (-t) : ℝ) : ℂ) * ζ),
    n55d_norm_rho_zeta_pow hζ (by omega) (Real.exp_pos _).le, pow_one]

lemma n74_a_q_ne (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (t : ℝ) : ζ * cexp (-t) ≠ 0 := by
  intro h
  have := n74_a_norm_q hζ hM t
  rw [h, norm_zero] at this
  exact (Real.exp_pos _).ne' this.symm

lemma n74_a_one_add_ne {w : ℂ} (hw : ‖w‖ < 1) : 1 + w ≠ 0 := by
  intro h
  rw [show w = -1 by linear_combination h, norm_neg, norm_one] at hw
  exact lt_irrefl _ hw

lemma n74_a_norm_q_pow_lt (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ} (ht : 0 < t)
    {j : ℕ} (hj : 0 < j) : ‖(ζ * cexp (-t)) ^ j‖ < 1 := by
  rw [norm_pow, n74_a_norm_q hζ hM]
  exact pow_lt_one₀ (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith)) hj.ne'

lemma n74_a_negPoch_ne (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ} (ht : 0 < t)
    (n : ℕ) : qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) n ≠ 0 := by
  rw [n55d_negPoch_eq, prod_ne_zero_iff]
  intro i _
  exact n74_a_one_add_ne (n74_a_norm_q_pow_lt hζ hM ht (Nat.succ_pos i))

lemma n74_a_T_nat (ζ : ℂ) (t : ℝ) (k n : ℕ) : n74_a_T ζ t k n = n57c_T ζ t k n := by
  unfold n74_a_T n57c_T
  rw [show ((n : ℤ) ^ 2 + (k : ℤ) * n) = ((n ^ 2 + k * n : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast]

lemma n74_a_T_eq_mul (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (t : ℝ) (k : ℤ) (n : ℕ) :
    n74_a_T ζ t k n = n74_a_T ζ t 0 n * (ζ * cexp (-t)) ^ (k * n) := by
  unfold n74_a_T
  rw [zero_mul, add_zero, div_mul_eq_mul_div, ← zpow_add₀ (n74_a_q_ne hζ hM t)]

lemma n74_a_norm_zpow (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (t : ℝ) (m : ℤ) :
    ‖(ζ * cexp (-t)) ^ m‖ = Real.exp (-(m * t)) := by
  rw [norm_zpow, n74_a_norm_q hζ hM, ← Real.rpow_intCast, ← Real.exp_mul]
  ring_nf

lemma n74_a_norm_T (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (t : ℝ) (k : ℤ) (n : ℕ) :
    ‖n74_a_T ζ t k n‖ = ‖n57c_T ζ t 0 n‖ * Real.exp (-(k * n * t)) := by
  rw [n74_a_T_eq_mul hζ hM, norm_mul, n74_a_norm_zpow hζ hM, ← n74_a_T_nat ζ t 0 n]
  push_cast; ring_nf

end Terms

/-! ### Bounds of the terms -/

section Bounds

variable {M : ℕ} {ζ : ℂ}

/-- Lemma P162 (d) in the form used here: the lower bound and the Gaussian upper bound. -/
lemma n74_a_bounds (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ n : ℕ,
      Real.exp (-C) * t * Real.exp (n57c_h (2 * M) (n * t) / t) ≤ ‖n57c_T ζ t 0 n‖ ∧
      ‖n57c_T ζ t 0 n‖ ≤ Real.exp C / t * Real.exp (n74_a_H M / t) *
        Real.exp (-((n * t - n57c_uN (2 * M)) ^ 2 / t)) := by
  obtain ⟨⟨C, hC⟩, -, -, -, hquad, -⟩ := n57c_lemmaP162d hζ hM
  refine ⟨C, fun t ht ht1 n ↦ ⟨(hC t ht ht1 n).2.1, ?_⟩⟩
  refine (hC t ht ht1 n).2.2.1.trans ?_
  rw [mul_assoc, ← Real.exp_add]
  gcongr
  have h := hquad (n * t) (by positivity)
  have e : n74_a_H M / t + -((n * t - n57c_uN (2 * M)) ^ 2 / t) =
      (Real.pi ^ 2 / (15 * ((2 * M : ℕ) : ℝ) ^ 2) - (n * t - n57c_uN (2 * M)) ^ 2) / t := by
    rw [n74_a_H]; ring
  rw [e]
  exact div_le_div_of_nonneg_right h ht.le

/-- `e^{−x²/t} ≤ e^{−δ²/(2t)}·e^{2t}·e^{−2|x|}` for `|x| ≥ δ ≥ 0`. -/
lemma n74_a_gauss_le {t δ x : ℝ} (ht : 0 < t) (hδ : 0 ≤ δ) (hx : δ ≤ |x|) :
    Real.exp (-(x ^ 2 / t)) ≤
      Real.exp (-(δ ^ 2 / (2 * t))) * Real.exp (2 * t) * Real.exp (-(2 * |x|)) := by
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have key : δ ^ 2 / (2 * t) + 2 * |x| - 2 * t ≤ x ^ 2 / t := by
    rw [le_div_iff₀ ht]
    have e : (δ ^ 2 / (2 * t) + 2 * |x| - 2 * t) * t = δ ^ 2 / 2 + 2 * t * |x| - 2 * t ^ 2 := by
      field_simp
    rw [e]
    nlinarith [sq_abs x, sq_nonneg (|x| - 2 * t), abs_nonneg x]
  linarith

lemma n74_a_abs_summable {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (u : ℝ) :
    Summable (fun n : ℕ ↦ Real.exp (-(a * |n * t - u|))) := by
  have h := (tsum_exp_neg_abs_sub_le (mul_pos ha ht) (u / t)).1
  refine h.congr fun n ↦ ?_
  congr 2
  rw [show (n : ℝ) * t - u = t * (n - u / t) by field_simp, abs_mul, abs_of_pos ht]; ring

lemma n74_a_abs_sum {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) (u : ℝ) :
    ∑' n : ℕ, Real.exp (-(2 * |n * t - u|)) ≤ 2 * Real.exp 1 / t := by
  have h := (tsum_exp_neg_abs_sub_le (by positivity : 0 < 2 * t) (u / t)).2
  have e : (fun n : ℕ ↦ Real.exp (-(2 * |n * t - u|))) =
      fun n : ℕ ↦ Real.exp (-(2 * t * |(n : ℝ) - u / t|)) := by
    funext n
    rw [show (n : ℝ) * t - u = t * (n - u / t) by field_simp, abs_mul, abs_of_pos ht]; ring_nf
  rw [e]
  refine h.trans ?_
  have h1 : t ≤ 1 - Real.exp (-(2 * t)) := by
    have := n55d_one_sub_exp_ge (by positivity : 0 < 2 * t) (by linarith)
    linarith
  have h2 : Real.exp (2 * t) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
  rw [div_le_div_iff₀ (by linarith) ht]
  nlinarith [Real.exp_pos (2 * t), Real.exp_pos 1]

/-- The tail bound: `|T_n(0)| ≤ K·e^{−2|nt − u_N|}` when `|nt − u_N| ≥ δ`. -/
lemma n74_a_T_tail {C : ℝ}
    (hC : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ n : ℕ,
      Real.exp (-C) * t * Real.exp (n57c_h (2 * M) (n * t) / t) ≤ ‖n57c_T ζ t 0 n‖ ∧
      ‖n57c_T ζ t 0 n‖ ≤ Real.exp C / t * Real.exp (n74_a_H M / t) *
        Real.exp (-((n * t - n57c_uN (2 * M)) ^ 2 / t)))
    {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) {δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ}
    (hn : δ ≤ |n * t - n57c_uN (2 * M)|) :
    ‖n57c_T ζ t 0 n‖ ≤ Real.exp C / t * Real.exp (n74_a_H M / t) *
      Real.exp (-(δ ^ 2 / (2 * t))) * Real.exp 1 *
        Real.exp (-(2 * |n * t - n57c_uN (2 * M)|)) := by
  refine (hC t ht (by linarith) n).2.trans ?_
  have hg := n74_a_gauss_le ht hδ hn
  have h2 : Real.exp (2 * t) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
  have hA : 0 ≤ Real.exp C / t * Real.exp (n74_a_H M / t) := by positivity
  calc Real.exp C / t * Real.exp (n74_a_H M / t) *
        Real.exp (-((n * t - n57c_uN (2 * M)) ^ 2 / t))
      ≤ Real.exp C / t * Real.exp (n74_a_H M / t) * (Real.exp (-(δ ^ 2 / (2 * t))) *
          Real.exp (2 * t) * Real.exp (-(2 * |n * t - n57c_uN (2 * M)|))) :=
        mul_le_mul_of_nonneg_left hg hA
    _ ≤ Real.exp C / t * Real.exp (n74_a_H M / t) * (Real.exp (-(δ ^ 2 / (2 * t))) *
          Real.exp 1 * Real.exp (-(2 * |n * t - n57c_uN (2 * M)|))) := by gcongr
    _ = _ := by ring

/-- The terms `T_n(2k)` are summable for every integer `k`, `0 < t ≤ 1`. -/
lemma n74_a_summable_T {C : ℝ}
    (hC : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ n : ℕ,
      Real.exp (-C) * t * Real.exp (n57c_h (2 * M) (n * t) / t) ≤ ‖n57c_T ζ t 0 n‖ ∧
      ‖n57c_T ζ t 0 n‖ ≤ Real.exp C / t * Real.exp (n74_a_H M / t) *
        Real.exp (-((n * t - n57c_uN (2 * M)) ^ 2 / t)))
    (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (k : ℤ) :
    Summable (fun n : ℕ ↦ n74_a_T ζ t k n) := by
  set u := n57c_uN (2 * M)
  set A : ℝ := |(k : ℝ)| + 1
  set K : ℝ := Real.exp C / t * Real.exp (n74_a_H M / t) *
    Real.exp (A ^ 2 * t / 4 + |(k : ℝ)| * |u|)
  refine Summable.of_norm_bounded ((n74_a_abs_summable one_pos ht u).mul_left K) fun n ↦ ?_
  rw [n74_a_norm_T hζ hM]
  have hb := (hC t ht ht1 n).2
  set x := (n : ℝ) * t - u with hx
  have hkey : -(x ^ 2 / t) + -((k : ℝ) * n * t) ≤ A ^ 2 * t / 4 + |(k : ℝ)| * |u| + -(1 * |x|) := by
    have h1 : A * |x| - A ^ 2 * t / 4 ≤ x ^ 2 / t := by
      rw [le_div_iff₀ ht]
      nlinarith [sq_abs x, sq_nonneg (|x| - A * t / 2), abs_nonneg x]
    have h2 : -((k : ℝ) * n * t) ≤ |(k : ℝ)| * (|x| + |u|) := by
      have hnt : (n : ℝ) * t = x + u := by rw [hx]; ring
      have : -((k : ℝ) * n * t) = -(k : ℝ) * (x + u) := by rw [mul_assoc, hnt]; ring
      rw [this]
      calc -(k : ℝ) * (x + u) ≤ |-(k : ℝ) * (x + u)| := le_abs_self _
        _ = |(k : ℝ)| * |x + u| := by rw [abs_mul, abs_neg]
        _ ≤ |(k : ℝ)| * (|x| + |u|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
    simp only [A] at h1 ⊢
    nlinarith [abs_nonneg x, abs_nonneg (k : ℝ)]
  calc ‖n57c_T ζ t 0 n‖ * Real.exp (-((k : ℝ) * n * t))
      ≤ Real.exp C / t * Real.exp (n74_a_H M / t) * Real.exp (-(x ^ 2 / t)) *
          Real.exp (-((k : ℝ) * n * t)) := mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
    _ = Real.exp C / t * Real.exp (n74_a_H M / t) *
          Real.exp (-(x ^ 2 / t) + -((k : ℝ) * n * t)) := by rw [Real.exp_add]; ring
    _ ≤ Real.exp C / t * Real.exp (n74_a_H M / t) *
          Real.exp (A ^ 2 * t / 4 + |(k : ℝ)| * |u| + -(1 * |x|)) := by gcongr
    _ = K * Real.exp (-(1 * |(n : ℝ) * t - u|)) := by
        simp only [K, hx]; rw [Real.exp_add]; ring

end Bounds

/-! ### Blocks and Lemma P156 -/

/-- A summable series over `ℕ` is the sum of its blocks of length `N`. -/
lemma n74_a_hasSum_blocks {f : ℕ → ℂ} (hf : Summable f) {N : ℕ} (hN : 0 < N) :
    HasSum (fun b ↦ ∑ c ∈ range N, f (N * b + c)) (∑' n, f n) := by
  have : NeZero N := ⟨hN.ne'⟩
  have h1 : HasSum (fun p : ℕ × Fin N ↦ f (p.1 * N + p.2)) (∑' n, f n) := by
    have := (Nat.divModEquiv N).symm.hasSum_iff.2 hf.hasSum
    simpa [Function.comp_def, Nat.divModEquiv_symm_apply] using this
  refine h1.prod_fiberwise fun b ↦ ?_
  have := hasSum_fintype (fun c : Fin N ↦ f (b * N + c))
  rw [Fin.sum_univ_eq_sum_range (fun c ↦ f (b * N + c)) N] at this
  simpa [mul_comm] using this

lemma n74_a_negPoch_succ (q : ℂ) (n : ℕ) :
    qPochhammer (-q) q (n + 1) = qPochhammer (-q) q n * (1 + q ^ (n + 1)) := by
  rw [n55d_negPoch_eq, n55d_negPoch_eq, prod_range_succ]

/-- **Lemma P156 of v161** at `q = ζe^{−t}`: `Φ(e) + Φ(e + 2) = 2 + q^{1+e/2}Φ(e + 4)`
(`e = 2k`, any integer `k`, `0 < t ≤ 1`). -/
lemma n74_a_lemmaP156 {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (k : ℤ) :
    n74_a_Phi ζ t k + n74_a_Phi ζ t (k + 1) =
      2 + (ζ * cexp (-t)) ^ (1 + k) * n74_a_Phi ζ t (k + 2) := by
  obtain ⟨C, hC⟩ := n74_a_bounds hζ hM
  have hs := fun j ↦ n74_a_summable_T hC hζ hM ht ht1 j
  set q := ζ * cexp (-t) with hq
  have hq0 : q ≠ 0 := n74_a_q_ne hζ hM t
  unfold n74_a_Phi
  rw [← (hs k).tsum_add (hs (k + 1)), ((hs k).add (hs (k + 1))).tsum_eq_zero_add,
    ← tsum_mul_left]
  have h0 : n74_a_T ζ t k 0 + n74_a_T ζ t (k + 1) 0 = 2 := by
    simp [n74_a_T, qPochhammer]; norm_num
  rw [h0]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have hP := n74_a_negPoch_ne hζ hM ht n
  have h1 : 1 + q ^ (n + 1) ≠ 0 := n74_a_one_add_ne (n74_a_norm_q_pow_lt hζ hM ht n.succ_pos)
  unfold n74_a_T
  rw [← hq, n74_a_negPoch_succ]
  have e1 : ((n + 1 : ℕ) : ℤ) ^ 2 + (k + 1) * ((n + 1 : ℕ) : ℤ) =
      (((n + 1 : ℕ) : ℤ) ^ 2 + k * ((n + 1 : ℕ) : ℤ)) + ((n + 1 : ℕ) : ℤ) := by ring
  have e2 : (1 + k) + ((n : ℤ) ^ 2 + (k + 2) * n) =
      ((n + 1 : ℕ) : ℤ) ^ 2 + k * ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  have hA : q ^ (((n + 1 : ℕ) : ℤ) ^ 2 + (k + 1) * ((n + 1 : ℕ) : ℤ)) =
      q ^ (((n + 1 : ℕ) : ℤ) ^ 2 + k * ((n + 1 : ℕ) : ℤ)) * q ^ (n + 1) := by
    rw [e1, zpow_add₀ hq0, zpow_natCast]
  have hB : q ^ (1 + k) * q ^ ((n : ℤ) ^ 2 + (k + 2) * n) =
      q ^ (((n + 1 : ℕ) : ℤ) ^ 2 + k * ((n + 1 : ℕ) : ℤ)) := by
    rw [← zpow_add₀ hq0, e2]
  rw [hA, mul_div_assoc', hB]
  field_simp

/-! ### Generic estimates -/

/-- The phase of `E′ = Eρ/D` differs from that of `E` by at most `4ε₁/r` if `|D − r| ≤ ε₁ ≤ r/2`
for a real `r > 0`. -/
lemma n74_a_phase {E E' D : ℂ} {ρ r ε₁ : ℝ} (hE : E ≠ 0) (hD : D ≠ 0) (hρ : 0 < ρ)
    (h : E' * D = E * ρ) (hr : 0 < r) (hDr : ‖D - r‖ ≤ ε₁) (hε : 2 * ε₁ ≤ r) :
    ‖E' / (‖E'‖ : ℂ) - E / (‖E‖ : ℂ)‖ ≤ 4 * ε₁ / r := by
  have hE' : E' = E * ρ / D := by field_simp; linear_combination h
  have hEn : ‖E‖ ≠ 0 := norm_ne_zero_iff.2 hE
  have hDn : ‖D‖ ≠ 0 := norm_ne_zero_iff.2 hD
  have hnE' : ‖E'‖ = ‖E‖ * ρ / ‖D‖ := by
    rw [hE', norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have e : E' / (‖E'‖ : ℂ) - E / (‖E‖ : ℂ) = E / (‖E‖ : ℂ) * (((‖D‖ : ℂ) - D) / D) := by
    rw [hnE', hE']
    have : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    have : (‖E‖ : ℂ) ≠ 0 := by exact_mod_cast hEn
    have : (‖D‖ : ℂ) ≠ 0 := by exact_mod_cast hDn
    push_cast
    field_simp
  have hu : ‖E / (‖E‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hEn]
  have hnum : ‖(‖D‖ : ℂ) - D‖ ≤ 2 * ε₁ := by
    have h1 : ‖(‖D‖ : ℂ) - (r : ℂ)‖ ≤ ε₁ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have := abs_norm_sub_norm_le D (r : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg hr.le] at this
      exact this.trans hDr
    have h2 : ‖(r : ℂ) - D‖ ≤ ε₁ := by rwa [norm_sub_rev]
    calc ‖(‖D‖ : ℂ) - D‖ = ‖((‖D‖ : ℂ) - (r : ℂ)) + ((r : ℂ) - D)‖ := by ring_nf
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have hDlow : r / 2 ≤ ‖D‖ := by
    have := norm_sub_norm_le (r : ℂ) D
    rw [Complex.norm_real, Real.norm_of_nonneg hr.le, norm_sub_rev] at this
    linarith
  rw [e, norm_mul, hu, one_mul, norm_div]
  calc ‖(‖D‖ : ℂ) - D‖ / ‖D‖ ≤ (2 * ε₁) / (r / 2) := by
        apply div_le_div₀ (by linarith [norm_nonneg ((‖D‖ : ℂ) - D)]) hnum (by positivity) hDlow
    _ = 4 * ε₁ / r := by field_simp; ring

/-- Telescoping of steps of size `≤ κ`. -/
lemma n74_a_telescope (v : ℕ → ℂ) {κ : ℝ} (b₀ : ℕ) :
    ∀ j : ℕ, (∀ i < j, ‖v (b₀ + i + 1) - v (b₀ + i)‖ ≤ κ) → ‖v (b₀ + j) - v b₀‖ ≤ j * κ
  | 0, _ => by simp
  | j + 1, h => by
      have ih := n74_a_telescope v b₀ j fun i hi ↦ h i (by omega)
      have hj := h j (by omega)
      calc ‖v (b₀ + (j + 1)) - v b₀‖ = ‖(v (b₀ + j + 1) - v (b₀ + j)) + (v (b₀ + j) - v b₀)‖ := by
            ring_nf
        _ ≤ κ + j * κ := (norm_add_le _ _).trans (by linarith)
        _ = ((j + 1 : ℕ) : ℝ) * κ := by push_cast; ring

/-- A sum of numbers whose phases are within `1/2` of a unit `v` has norm at least half the sum
of the norms. -/
lemma n74_a_aligned_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) {v : ℂ} (hv : ‖v‖ = 1)
    (hf : ∀ i ∈ s, f i ≠ 0 → ‖f i / (‖f i‖ : ℂ) - v‖ ≤ 1 / 2) :
    (∑ i ∈ s, ‖f i‖) / 2 ≤ ‖∑ i ∈ s, f i‖ := by
  have hre : ∀ i ∈ s, ‖f i‖ / 2 ≤ (starRingEnd ℂ v * f i).re := by
    intro i hi
    by_cases h0 : f i = 0
    · simp [h0]
    have hn : ‖f i‖ ≠ 0 := norm_ne_zero_iff.2 h0
    set w := f i / (‖f i‖ : ℂ)
    have hnc : (‖f i‖ : ℂ) ≠ 0 := by exact_mod_cast hn
    have hfw : f i = (‖f i‖ : ℂ) * w := by
      simp only [w]; field_simp
    have hw := hf i hi h0
    have h1 : (starRingEnd ℂ v * w).re ≥ 1 / 2 := by
      have e : starRingEnd ℂ v * w = starRingEnd ℂ v * v + starRingEnd ℂ v * (w - v) := by ring
      have hvv : (starRingEnd ℂ v * v).re = 1 := by
        rw [Complex.conj_mul', hv]; simp
      have h2 : -(1 / 2 : ℝ) ≤ (starRingEnd ℂ v * (w - v)).re := by
        have := Complex.abs_re_le_norm (starRingEnd ℂ v * (w - v))
        rw [norm_mul, Complex.norm_conj, hv, one_mul] at this
        have := neg_abs_le (starRingEnd ℂ v * (w - v)).re
        linarith
      rw [e, Complex.add_re, hvv]; linarith
    calc ‖f i‖ / 2 ≤ ‖f i‖ * (starRingEnd ℂ v * w).re := by nlinarith [norm_nonneg (f i)]
      _ = (starRingEnd ℂ v * f i).re := by
          conv_rhs => rw [hfw]
          rw [mul_left_comm, Complex.re_ofReal_mul]
  calc (∑ i ∈ s, ‖f i‖) / 2 = ∑ i ∈ s, ‖f i‖ / 2 := by rw [sum_div]
    _ ≤ ∑ i ∈ s, (starRingEnd ℂ v * f i).re := sum_le_sum hre
    _ = (starRingEnd ℂ v * ∑ i ∈ s, f i).re := by rw [mul_sum, Complex.re_sum]
    _ ≤ ‖starRingEnd ℂ v * ∑ i ∈ s, f i‖ := Complex.re_le_norm _
    _ = ‖∑ i ∈ s, f i‖ := by rw [norm_mul, Complex.norm_conj, hv, one_mul]

lemma n74_a_abs_exp_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a]; exact this hb ha (by linarith)
  have e : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
  have h1 : 0 ≤ 1 - Real.exp (-(b - a)) := by
    linarith [Real.exp_le_one_iff.2 (show -(b - a) ≤ 0 by linarith)]
  have h2 := n55d_one_sub_exp_le (t := b - a)
  have h3 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rw [e, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le h1), abs_sub_comm,
    abs_of_nonneg (by linarith)]
  nlinarith [Real.exp_pos (-a)]

lemma n74_a_exp_neg_div_le {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Real.exp (-(a / t)) ≤ 24 * t ^ 4 / a ^ 4 := by
  have h := Real.pow_div_factorial_le_exp (a / t) (by positivity) 4
  rw [Real.exp_neg]
  have hpos : 0 < (a / t) ^ 4 / (Nat.factorial 4) := by positivity
  calc (Real.exp (a / t))⁻¹ ≤ ((a / t) ^ 4 / (Nat.factorial 4))⁻¹ := inv_anti₀ hpos h
    _ = 24 * t ^ 4 / a ^ 4 := by simp [Nat.factorial]; field_simp

/-! ### Blocks of the fifth-order series -/

section Blocks

variable {M : ℕ} {ζ : ℂ}

/-- `y_b = e^{−Nbt} = q^{Nb}`. -/
def n74_a_y (M : ℕ) (t : ℝ) (b : ℕ) : ℝ := Real.exp (-(((2 * M * b : ℕ) : ℝ) * t))

/-- `A_{c,2k}(y, t) = y^{2c+k}q^{c²+kc}/Π_{j=1}^{c}(1 + yq^j)`, `q = ζe^{−t}`. -/
def n74_a_Ablk (ζ : ℂ) (k c : ℕ) (y t : ℝ) : ℂ :=
  (y : ℂ) ^ (2 * c + k) * (ζ * cexp (-t)) ^ (c ^ 2 + k * c) /
    ∏ j ∈ range c, (1 + (y : ℂ) * (ζ * cexp (-t)) ^ (j + 1))

/-- `A_{2k}(y, t) = Σ_{c<N} A_{c,2k}(y, t)`. -/
def n74_a_A (M : ℕ) (ζ : ℂ) (k : ℕ) (p : ℝ × ℝ) : ℂ :=
  ∑ c ∈ range (2 * M), n74_a_Ablk ζ k c p.1 p.2

/-- `D_b = Π_{j=1}^{N}(1 + q^{Nb+j})`. -/
def n74_a_D (M : ℕ) (ζ : ℂ) (t : ℝ) (b : ℕ) : ℂ :=
  ∏ j ∈ range (2 * M), (1 + (ζ * cexp (-t)) ^ (2 * M * b + j + 1))

lemma n74_a_q_pow_Nb (hζ : IsPrimitiveRoot ζ (2 * M)) (t : ℝ) (b : ℕ) :
    (ζ * cexp (-t)) ^ (2 * M * b) = ((n74_a_y M t b : ℝ) : ℂ) := by
  rw [n57c_q_pow, pow_mul, hζ.pow_eq_one, one_pow, one_mul, n74_a_y]

lemma n74_a_negPoch_add (q : ℂ) (a c : ℕ) :
    qPochhammer (-q) q (a + c) = qPochhammer (-q) q a * ∏ j ∈ range c, (1 + q ^ (a + j + 1)) := by
  rw [n55d_negPoch_eq, n55d_negPoch_eq, prod_range_add]

/-- The block identity: `T_{Nb+c}(2k) = T_{Nb}(0)·A_{c,2k}(y_b, t)`. -/
lemma n74_a_T_block (hζ : IsPrimitiveRoot ζ (2 * M)) (t : ℝ) (k b c : ℕ) :
    n57c_T ζ t k (2 * M * b + c) =
      n57c_T ζ t 0 (2 * M * b) * n74_a_Ablk ζ k c (n74_a_y M t b) t := by
  unfold n57c_T n74_a_Ablk
  set q := ζ * cexp (-t)
  rw [← n74_a_q_pow_Nb hζ t b, n74_a_negPoch_add]
  have hden : ∏ j ∈ range c, (1 + q ^ (2 * M * b + j + 1)) =
      ∏ j ∈ range c, (1 + q ^ (2 * M * b) * q ^ (j + 1)) := by
    refine prod_congr rfl fun j _ ↦ ?_; rw [← pow_add, add_assoc]
  have hnum : q ^ ((2 * M * b + c) ^ 2 + k * (2 * M * b + c)) =
      q ^ ((2 * M * b) ^ 2 + 0 * (2 * M * b)) * ((q ^ (2 * M * b)) ^ (2 * c + k) *
        q ^ (c ^ 2 + k * c)) := by
    rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  rw [hden, hnum, div_mul_div_comm]

/-- The ratio of consecutive blocks: `T_{N(b+1)}(0)·D_b = T_{Nb}(0)·e^{−N²(2b+1)t}`. -/
lemma n74_a_T_succ (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ} (ht : 0 < t) (b : ℕ) :
    n57c_T ζ t 0 (2 * M * (b + 1)) * n74_a_D M ζ t b =
      n57c_T ζ t 0 (2 * M * b) *
        ((Real.exp (-((((2 * M) * (2 * M) * (2 * b + 1) : ℕ) : ℝ) * t)) : ℝ) : ℂ) := by
  unfold n57c_T n74_a_D
  set q := ζ * cexp (-t)
  have hD : ∏ j ∈ range (2 * M), (1 + q ^ (2 * M * b + j + 1)) ≠ 0 := by
    rw [prod_ne_zero_iff]; intro j _
    exact n74_a_one_add_ne (n74_a_norm_q_pow_lt hζ hM ht (by omega))
  have hP := n74_a_negPoch_ne hζ hM ht (2 * M * b)
  have hs : q ^ ((2 * M) * (2 * M) * (2 * b + 1)) =
      ((Real.exp (-((((2 * M) * (2 * M) * (2 * b + 1) : ℕ) : ℝ) * t)) : ℝ) : ℂ) := by
    rw [n57c_q_pow, mul_assoc, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  rw [show 2 * M * (b + 1) = 2 * M * b + 2 * M by ring, n74_a_negPoch_add, ← hs]
  have hnum : q ^ ((2 * M * b + 2 * M) ^ 2 + 0 * (2 * M * b + 2 * M)) =
      q ^ ((2 * M * b) ^ 2 + 0 * (2 * M * b)) * q ^ ((2 * M) * (2 * M) * (2 * b + 1)) := by
    rw [← pow_add]; congr 1; ring
  rw [hnum]
  field_simp

/-- `|D_b − (1 − e^{−(Nb+1)Nt})| ≤ E_N·t`. -/
lemma n74_a_D_approx (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ} (ht : 0 < t)
    (b : ℕ) :
    ‖n74_a_D M ζ t b - ((1 - Real.exp (-t) ^ ((2 * M * b + 1) * (2 * M)) : ℝ) : ℂ)‖ ≤
      n69_c_E (2 * M) * t := by
  set ρ := Real.exp (-t)
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  set w : ℂ := ((ρ : ℂ) * ζ) ^ (2 * M * b + 1)
  have hw : ‖w‖ = ρ ^ (2 * M * b + 1) := n55d_norm_rho_zeta_pow hζ (by omega) hρ0 _
  have hw1 : ‖w‖ ≤ 1 := by rw [hw]; exact pow_le_one₀ hρ0 hρ1
  have h := n69_c_block_sub hζ (by omega) hρ0 hρ1 hw1
  have e1 : n74_a_D M ζ t b = ∏ l ∈ range (2 * M), (1 + w * ((ρ : ℂ) * ζ) ^ l) := by
    unfold n74_a_D
    refine prod_congr rfl fun l _ ↦ ?_
    rw [n55d_q_eq, ← pow_add]; congr 2; ring
  have e2 : (1 : ℂ) - (-w) ^ (2 * M) = ((1 - ρ ^ ((2 * M * b + 1) * (2 * M)) : ℝ) : ℂ) := by
    rw [n55d_tail_pow hζ ρ (2 * M * b)]; push_cast; ring
  rw [e1, ← e2]
  refine h.trans ?_
  have hE := n69_c_E_nonneg (N := 2 * M) (by omega)
  have h1ρ : 1 - ρ ≤ t := n55d_one_sub_exp_le
  have : (1 - ρ) * ‖w‖ ≤ t := by
    have : 0 ≤ 1 - ρ := by linarith
    nlinarith [norm_nonneg w]
  calc n69_c_E (2 * M) * (1 - ρ) * ‖w‖ = n69_c_E (2 * M) * ((1 - ρ) * ‖w‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this hE

lemma n74_a_T_ne (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ} (ht : 0 < t) (k n : ℕ) :
    n57c_T ζ t k n ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (n74_a_q_ne hζ hM t)) (n74_a_negPoch_ne hζ hM ht n)

lemma n74_a_x_pos (M : ℕ) : 0 < n74_a_x M := Real.exp_pos _

lemma n74_a_x_lt_one (hM : 0 < M) : n74_a_x M < 1 :=
  Real.exp_lt_one_iff.2 (by linarith [n57c_uN_pos (N := 2 * M) (by omega)])

/-- `A_{2k}` is continuous at `(x_N, 0)`, where it takes the value `Λ_{2k}(ζ)`. -/
lemma n74_a_A_cont (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (k : ℕ) :
    ContinuousAt (n74_a_A M ζ k) (n74_a_x M, 0) ∧
      n74_a_A M ζ k (n74_a_x M, 0) = n74_a_Lam M ζ k := by
  have hden : ∀ c : ℕ, ∏ j ∈ range c, (1 + ((n74_a_x M : ℝ) : ℂ) * (ζ * cexp (-((0 : ℝ) : ℂ))) ^
      (j + 1)) ≠ 0 := by
    intro c
    rw [prod_ne_zero_iff]; intro j _
    refine n74_a_one_add_ne ?_
    rw [Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one, norm_mul, Complex.norm_real,
      norm_pow, hζ.norm'_eq_one (by omega), one_pow, mul_one,
      Real.norm_of_nonneg (n74_a_x_pos M).le]
    exact n74_a_x_lt_one hM
  constructor
  · unfold n74_a_A
    refine tendsto_finsetSum _ fun c _ ↦ ?_
    unfold n74_a_Ablk
    refine ContinuousAt.div (by fun_prop) (by fun_prop) (hden c)
  · unfold n74_a_A n74_a_Lam
    refine sum_congr rfl fun c _ ↦ ?_
    unfold n74_a_Ablk
    simp only [Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one]
    rw [mul_comm (((n74_a_x M : ℝ) : ℂ) ^ (2 * c + k))]
    congr 1
    unfold qPochhammer
    refine prod_congr rfl fun j _ ↦ ?_
    ring

end Blocks

/-! ### The lower bound of `h_N` near its maximum -/

lemma n74_a_h_lower {N : ℕ} (hN : 0 < N) {s : ℝ} (hs1 : n57c_uN N / 2 ≤ s)
    (hs2 : s ≤ n57c_uN N) :
    Real.pi ^ 2 / (15 * (N : ℝ) ^ 2) -
        (-Real.log (1 - Real.exp (-(N * (n57c_uN N / 2)))) / N) * (n57c_uN N - s) ≤
      n57c_h N s := by
  set u := n57c_uN N
  have hu := n57c_uN_pos hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set L := -Real.log (1 - Real.exp (-(N * (u / 2)))) / N
  rcases eq_or_lt_of_le hs2 with h | h
  · rw [h, sub_self, mul_zero, sub_zero, n57c_h_uN hN]
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope (n57c_h N) (n57c_h1 N) h
    ((n57c_continuousOn_h N).mono fun y hy ↦ Set.mem_Ici.2 (by linarith [hy.1]))
    fun y hy ↦ n57c_hasDerivAt_h hN (by linarith [hy.1])
  have hL : n57c_h1 N ξ ≤ L := by
    have h1 : Real.exp (-(N * ξ)) ≤ Real.exp (-(N * (u / 2))) :=
      Real.exp_le_exp.2 (by nlinarith [hξ.1])
    have h2 : Real.exp (-(N * (u / 2))) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    have h3 : Real.log (1 - Real.exp (-(N * (u / 2)))) ≤ Real.log (1 - Real.exp (-(N * ξ))) :=
      Real.log_le_log (by linarith) (by linarith)
    have h4 : 0 ≤ ξ := by linarith [hξ.1]
    unfold n57c_h1
    simp only [L]
    rw [neg_div]
    have : Real.log (1 - Real.exp (-(N * (u / 2)))) / N ≤ Real.log (1 - Real.exp (-(N * ξ))) / N :=
      div_le_div_of_nonneg_right h3 hNr.le
    linarith
  rw [hξe, div_le_iff₀ (by linarith)] at hL
  rw [← n57c_h_uN hN]
  linarith

/-! ### The window argument -/

/-- The arithmetic of the tail: for `t ≤ Kθ·a⁴/24`, `a = ε²/8`, the tail sum is at most `θ`
times the lower bound of the largest term. -/
lemma n74_a_tail_small {C L H N Λn θ ε t : ℝ} (hN : 0 < N) (hΛ : 0 ≤ Λn) (hθ : 0 < θ)
    (hε : 0 < ε) (ht : 0 < t)
    (htθ : t < θ * Real.exp (-(2 * C + L * N + 2)) / (2 * (N + Λn + 1)) * (ε ^ 2 / 8) ^ 4 / 24) :
    (N + Λn + 1) * (Real.exp C / t * Real.exp (H / t) * Real.exp (-((ε / 2) ^ 2 / (2 * t))) *
      Real.exp 1 * (2 * Real.exp 1 / t)) ≤
      θ * (Real.exp (-C - L * N) * t * Real.exp (H / t)) := by
  set a := ε ^ 2 / 8 with ha
  have ha0 : 0 < a := by positivity
  set Kθ := θ * Real.exp (-(2 * C + L * N + 2)) / (2 * (N + Λn + 1)) with hKθ
  have hKθ0 : 0 < Kθ := by positivity
  have e1 : (ε / 2) ^ 2 / (2 * t) = a / t := by rw [ha]; field_simp; ring
  rw [e1]
  have h1 := n74_a_exp_neg_div_le ha0 ht
  have h2 : 24 * t ^ 4 / a ^ 4 ≤ Kθ * t ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have : 24 * t ≤ Kθ * a ^ 4 := by linarith [htθ]
    have ht3 : 0 < t ^ 3 := by positivity
    nlinarith
  have h3 : Real.exp (-(a / t)) ≤ Kθ * t ^ 3 := h1.trans h2
  have hA : 0 ≤ Real.exp C / t * Real.exp (H / t) := by positivity
  have hB : 0 ≤ Real.exp 1 * (2 * Real.exp 1 / t) := by positivity
  calc (N + Λn + 1) * (Real.exp C / t * Real.exp (H / t) * Real.exp (-(a / t)) *
        Real.exp 1 * (2 * Real.exp 1 / t))
      = (N + Λn + 1) * ((Real.exp C / t * Real.exp (H / t)) * Real.exp (-(a / t)) *
          (Real.exp 1 * (2 * Real.exp 1 / t))) := by ring
    _ ≤ (N + Λn + 1) * ((Real.exp C / t * Real.exp (H / t)) * (Kθ * t ^ 3) *
          (Real.exp 1 * (2 * Real.exp 1 / t))) := by gcongr
    _ = θ * (Real.exp (C + 1 + 1 + -(2 * C + L * N + 2)) * t * Real.exp (H / t)) := by
        rw [hKθ, Real.exp_add, Real.exp_add, Real.exp_add]
        field_simp
    _ = θ * (Real.exp (-C - L * N) * t * Real.exp (H / t)) := by ring_nf

section Core

variable {M : ℕ} {ζ : ℂ}

/-- The final arithmetic of the window argument. -/
lemma n74_a_final {Sw ew tE eN xw tX pN G N Λn θ η : ℝ} (hSw : 0 ≤ Sw) (hG : 0 ≤ G)
    (hN : 0 ≤ N) (hΛ : 0 ≤ Λn) (hη : 0 < η) (hew : Sw / 2 ≤ ew) (htE : tE ≤ G)
    (heN : ew - tE ≤ eN) (hxw : xw ≤ η / 8 * Sw) (htX : tX ≤ (N + Λn) * G)
    (hpN : pN ≤ xw + tX) (hsmall : (N + Λn + 1) * G ≤ θ * Sw) (hθ1 : θ ≤ 1 / 4)
    (hθ2 : θ ≤ η / 8) : Sw / 4 ≤ eN ∧ pN ≤ η * eN := by
  have h1 : G ≤ θ * Sw := by
    have : G ≤ (N + Λn + 1) * G := by nlinarith
    linarith
  have h2 : θ * Sw ≤ Sw / 4 := by nlinarith
  have h3 : (N + Λn) * G ≤ θ * Sw := by nlinarith
  have h4 : θ * Sw ≤ η / 8 * Sw := mul_le_mul_of_nonneg_right hθ2 hSw
  have hE : Sw / 4 ≤ eN := by linarith
  refine ⟨hE, ?_⟩
  have : η * (Sw / 4) ≤ η * eN := mul_le_mul_of_nonneg_left hE hη.le
  linarith

/-- One step of the phase drift of the blocks: for `Nbt ≥ u/2`. -/
lemma n74_a_step (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ} (ht : 0 < t) {u : ℝ}
    (b : ℕ) (hb : u / 2 ≤ ((2 * M : ℕ) : ℝ) * b * t)
    (hEct : 2 * (n69_c_E (2 * M) + 1) * t <
      1 - Real.exp (-(((2 * M : ℕ) : ℝ) * (u / 2)))) :
    ‖n57c_T ζ t 0 (2 * M * (b + 1)) / (‖n57c_T ζ t 0 (2 * M * (b + 1))‖ : ℂ) -
      n57c_T ζ t 0 (2 * M * b) / (‖n57c_T ζ t 0 (2 * M * b)‖ : ℂ)‖ ≤
      4 * ((n69_c_E (2 * M) + 1) * t) / (1 - Real.exp (-(((2 * M : ℕ) : ℝ) * (u / 2)))) := by
  set N : ℝ := ((2 * M : ℕ) : ℝ) with hNdef
  set d := 1 - Real.exp (-(N * (u / 2))) with hddef
  set Ec := n69_c_E (2 * M) + 1 with hEcdef
  have hE0 := n69_c_E_nonneg (N := 2 * M) (by omega)
  have hd : 0 < d := lt_of_le_of_lt (by positivity) hEct
  set r := 1 - Real.exp (-t) ^ ((2 * M * b + 1) * (2 * M)) with hrdef
  have hrd : d ≤ r := by
    rw [hrdef, ← Real.exp_nat_mul]
    have hle : ((((2 * M * b + 1) * (2 * M) : ℕ) : ℝ) * -t) ≤ -(N * (u / 2)) := by
      have e : ((((2 * M * b + 1) * (2 * M) : ℕ) : ℝ) * -t) = -(N * (N * b * t) + N * t) := by
        rw [hNdef]; push_cast; ring
      rw [e]
      have hN0 : 0 ≤ N := by positivity
      have h1 : N * (u / 2) ≤ N * (N * b * t) := mul_le_mul_of_nonneg_left hb hN0
      have h2 : 0 ≤ N * t := by positivity
      linarith
    have := Real.exp_le_exp.2 hle
    rw [hddef]; linarith
  have hr : 0 < r := lt_of_lt_of_le hd hrd
  have hDa := n74_a_D_approx hζ hM ht b
  have hD0 : n74_a_D M ζ t b ≠ 0 := by
    rw [n74_a_D, prod_ne_zero_iff]; intro j _
    exact n74_a_one_add_ne (n74_a_norm_q_pow_lt hζ hM ht (by omega))
  have hph := n74_a_phase (E := n57c_T ζ t 0 (2 * M * b)) (E' := n57c_T ζ t 0 (2 * M * (b + 1)))
    (D := n74_a_D M ζ t b)
    (ρ := Real.exp (-((((2 * M) * (2 * M) * (2 * b + 1) : ℕ) : ℝ) * t))) (r := r)
    (ε₁ := Ec * t) (n74_a_T_ne hζ hM ht 0 _) hD0 (Real.exp_pos _) (n74_a_T_succ hζ hM ht b) hr
    (hDa.trans (mul_le_mul_of_nonneg_right (by rw [hEcdef]; linarith) ht.le))
    (by linarith)
  exact hph.trans (div_le_div_of_nonneg_left (by positivity) hd hrd)

/-- The largest block term: `b* = ⌊u_N/(Nt)⌋` and `|T_{Nb*}(0)| ≥ e^{−C−LN}·t·e^{H/t}`. -/
lemma n74_a_largest {C : ℝ}
    (hC : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ n : ℕ,
      Real.exp (-C) * t * Real.exp (n57c_h (2 * M) (n * t) / t) ≤ ‖n57c_T ζ t 0 n‖ ∧
      ‖n57c_T ζ t 0 n‖ ≤ Real.exp C / t * Real.exp (n74_a_H M / t) *
        Real.exp (-((n * t - n57c_uN (2 * M)) ^ 2 / t)))
    (hM : 0 < M) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hNtu : ((2 * M : ℕ) : ℝ) * t < n57c_uN (2 * M) / 2) :
    ((2 * M : ℕ) : ℝ) * ⌊n57c_uN (2 * M) / (((2 * M : ℕ) : ℝ) * t)⌋₊ * t ≤ n57c_uN (2 * M) ∧
    n57c_uN (2 * M) < ((2 * M : ℕ) : ℝ) * ⌊n57c_uN (2 * M) / (((2 * M : ℕ) : ℝ) * t)⌋₊ * t +
      ((2 * M : ℕ) : ℝ) * t ∧
    Real.exp (-C - (-Real.log (1 - Real.exp (-(((2 * M : ℕ) : ℝ) * (n57c_uN (2 * M) / 2)))) /
      ((2 * M : ℕ) : ℝ)) * ((2 * M : ℕ) : ℝ)) * t * Real.exp (n74_a_H M / t) ≤
      ‖n57c_T ζ t 0 (2 * M * ⌊n57c_uN (2 * M) / (((2 * M : ℕ) : ℝ) * t)⌋₊)‖ := by
  have hN : 0 < 2 * M := by omega
  set N : ℝ := ((2 * M : ℕ) : ℝ) with hNdef
  have hNr : 0 < N := Nat.cast_pos.2 hN
  set u := n57c_uN (2 * M) with hudef
  have hu : 0 < u := n57c_uN_pos hN
  set L := -Real.log (1 - Real.exp (-(N * (u / 2)))) / N with hLdef
  have hL0 : 0 ≤ L := by
    have h0 := Real.exp_pos (-(N * (u / 2)))
    have h1 : Real.exp (-(N * (u / 2))) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    have : Real.log (1 - Real.exp (-(N * (u / 2)))) ≤ 0 :=
      Real.log_nonpos (by linarith) (by linarith)
    exact div_nonneg (by linarith) hNr.le
  set bs := ⌊u / (N * t)⌋₊ with hbsdef
  have hbs1 : N * bs * t ≤ u := by
    have := Nat.floor_le (show 0 ≤ u / (N * t) by positivity)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hbs2 : u < N * bs * t + N * t := by
    have := Nat.lt_floor_add_one (u / (N * t))
    rw [div_lt_iff₀ (by positivity)] at this; linarith
  refine ⟨hbs1, hbs2, ?_⟩
  have h1 := (hC t ht ht1 (2 * M * bs)).1
  have hcast : ((2 * M * bs : ℕ) : ℝ) * t = N * bs * t := by rw [hNdef]; push_cast; ring
  rw [hcast] at h1
  have h2 := n74_a_h_lower hN (s := N * bs * t) (by linarith) hbs1
  refine le_trans ?_ h1
  have h3 : n74_a_H M / t - L * N ≤ n57c_h (2 * M) (N * bs * t) / t := by
    rw [le_div_iff₀ ht]
    have h4 : L * (u - N * bs * t) ≤ L * (N * t) :=
      mul_le_mul_of_nonneg_left (by linarith) hL0
    have e : n74_a_H M = Real.pi ^ 2 / (15 * N ^ 2) := by rw [n74_a_H]
    have e2 : (n74_a_H M / t - L * N) * t = n74_a_H M - L * (N * t) := by
      field_simp
    rw [e2, e]
    linarith
  calc Real.exp (-C - L * N) * t * Real.exp (n74_a_H M / t)
      = Real.exp (-C) * t * Real.exp (n74_a_H M / t - L * N) := by
        rw [Real.exp_sub, Real.exp_sub, Real.exp_neg]; field_simp
    _ ≤ _ := by gcongr

/-- The tail of the blocks outside a window. -/
lemma n74_a_tail_blocks {M : ℕ} (hN : 0 < 2 * M) (W : Finset ℕ) (X E : ℕ → ℂ) (G : ℕ → ℝ)
    (Λn : ℝ) (hΛ : 0 ≤ Λn) (hG0 : ∀ n, 0 ≤ G n) (hGs : Summable G)
    (hXZ : ∀ b, b ∉ W → ‖X b‖ ≤ ∑ c ∈ range (2 * M), G (2 * M * b + c) + Λn * G (2 * M * b))
    (hEG : ∀ b, b ∉ W → ‖E b‖ ≤ G (2 * M * b)) :
    ‖∑' b : ↑((W : Set ℕ)ᶜ), X b‖ ≤ (((2 * M : ℕ) : ℝ) + Λn) * ∑' n, G n ∧
    ‖∑' b : ↑((W : Set ℕ)ᶜ), E b‖ ≤ ∑' n, G n := by
  have hinj : ∀ c : ℕ, Function.Injective (fun b : ℕ ↦ 2 * M * b + c) := fun c b b' h ↦ by
    simp only at h
    have : 2 * M * b = 2 * M * b' := by omega
    exact Nat.eq_of_mul_eq_mul_left hN this
  have hGc : ∀ c : ℕ, Summable (fun b ↦ G (2 * M * b + c)) := fun c ↦ by
    have := hGs.comp_injective (hinj c); simpa [Function.comp_def] using this
  have hG0s : Summable (fun b ↦ G (2 * M * b)) := by simpa using hGc 0
  set Z : ℕ → ℝ := fun b ↦ ∑ c ∈ range (2 * M), G (2 * M * b + c) + Λn * G (2 * M * b)
    with hZdef
  have hZs : Summable Z := (summable_sum fun c _ ↦ hGc c).add (hG0s.mul_left Λn)
  have hZ0 : ∀ b, 0 ≤ Z b := fun b ↦
    add_nonneg (sum_nonneg fun c _ ↦ hG0 _) (mul_nonneg hΛ (hG0 _))
  have hGc_le : ∀ c : ℕ, ∑' b, G (2 * M * b + c) ≤ ∑' n, G n := fun c ↦
    (hGc c).tsum_le_tsum_of_inj (fun b ↦ 2 * M * b + c) (hinj c) (fun n _ ↦ hG0 n)
      (fun _ ↦ le_rfl) hGs
  have hG0le : ∑' b, G (2 * M * b) ≤ ∑' n, G n := by simpa using hGc_le 0
  have hZsum : ∑' b, Z b ≤ (((2 * M : ℕ) : ℝ) + Λn) * ∑' n, G n := by
    rw [hZdef, (summable_sum fun c _ ↦ hGc c).tsum_add (hG0s.mul_left Λn),
      Summable.tsum_finsetSum fun c _ ↦ hGc c, tsum_mul_left]
    have h1 : ∑ c ∈ range (2 * M), ∑' b, G (2 * M * b + c) ≤
        ((2 * M : ℕ) : ℝ) * ∑' n, G n := by
      refine (sum_le_sum fun c _ ↦ hGc_le c).trans ?_
      rw [sum_const, card_range, nsmul_eq_mul]
    have h2 : Λn * ∑' b, G (2 * M * b) ≤ Λn * ∑' n, G n := mul_le_mul_of_nonneg_left hG0le hΛ
    linarith
  have hZsub : Summable (fun b : ↑((W : Set ℕ)ᶜ) ↦ Z b) := hZs.subtype _
  have hXsub : Summable (fun b : ↑((W : Set ℕ)ᶜ) ↦ ‖X b‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun (b : ↑((W : Set ℕ)ᶜ)) ↦ hXZ b b.2) hZsub
  have hEsub : Summable (fun b : ↑((W : Set ℕ)ᶜ) ↦ ‖E b‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun (b : ↑((W : Set ℕ)ᶜ)) ↦ hEG b b.2)
      (hG0s.subtype _)
  refine ⟨?_, ?_⟩
  · refine (norm_tsum_le_tsum_norm hXsub).trans ?_
    refine (hXsub.tsum_le_tsum (fun (b : ↑((W : Set ℕ)ᶜ)) ↦ hXZ b b.2) hZsub).trans ?_
    exact (hZs.tsum_subtype_le Z _ hZ0).trans hZsum
  · refine (norm_tsum_le_tsum_norm hEsub).trans ?_
    refine (hEsub.tsum_le_tsum (fun (b : ↑((W : Set ℕ)ᶜ)) ↦ hEG b b.2) (hG0s.subtype _)).trans ?_
    exact (hG0s.tsum_subtype_le _ _ fun b ↦ hG0 _).trans hG0le

/-- The window estimate behind Theorem 161: a lower bound `c·t·e^{π²/(15N²t)} ≤ |E|`, and
`|Φ(2k) − Λ_{2k}E| ≤ η|E|` for small `t`. -/
theorem n74_a_core (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ η : ℝ, 0 < η → ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t < t₁ →
      c * t * Real.exp (n74_a_H M / t) ≤ ‖n74_a_E M ζ t‖ ∧
      ‖n74_a_Phi ζ t k - n74_a_Lam M ζ k * n74_a_E M ζ t‖ ≤ η * ‖n74_a_E M ζ t‖ := by
  have hN : 0 < 2 * M := by omega
  set N : ℝ := ((2 * M : ℕ) : ℝ) with hNdef
  have hNr : 0 < N := Nat.cast_pos.2 hN
  set u := n57c_uN (2 * M) with hudef
  have hu : 0 < u := n57c_uN_pos hN
  obtain ⟨C, hC⟩ := n74_a_bounds hζ hM
  set d := 1 - Real.exp (-(N * (u / 2))) with hddef
  have hexp1 : Real.exp (-(N * (u / 2))) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hd : 0 < d := by rw [hddef]; linarith
  set L := -Real.log d / N with hLdef
  set Ec := n69_c_E (2 * M) + 1 with hEcdef
  have hE0 := n69_c_E_nonneg (N := 2 * M) hN
  have hEc : 0 < Ec := by rw [hEcdef]; linarith
  set H := n74_a_H M with hHdef
  set Λ := n74_a_Lam M ζ k with hΛdef
  refine ⟨Real.exp (-C - L * N) / 4, by positivity, fun η hη ↦ ?_⟩
  obtain ⟨hcont, hval⟩ := n74_a_A_cont hζ hM k
  obtain ⟨δ, hδ, hδA⟩ := Metric.continuousAt_iff.1 hcont (η / 8) (by positivity)
  set θ := min (1 / 4 : ℝ) (η / 8) with hθdef
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ ≤ 1 / 4 := min_le_left _ _
  have hθ2 : θ ≤ η / 8 := min_le_right _ _
  set ε := min (u / 2) (min (δ / 2) (N * d / (16 * Ec))) with hεdef
  have hε0 : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hεu : ε ≤ u / 2 := min_le_left _ _
  have hεδ : ε ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεd : ε ≤ N * d / (16 * Ec) := (min_le_right _ _).trans (min_le_right _ _)
  set tθ := θ * Real.exp (-(2 * C + L * N + 2)) / (2 * (N + ‖Λ‖ + 1)) * (ε ^ 2 / 8) ^ 4 / 24
    with htθdef
  have htθ0 : 0 < tθ := by positivity
  refine ⟨min (min (1 / 2) (ε / (2 * N))) (min (min (u / (2 * N)) (d / (2 * Ec))) (min δ tθ)),
    by positivity, fun t ht htt ↦ ?_⟩
  have ht2 : t < 1 / 2 := htt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ht1 : t ≤ 1 := by linarith
  have htε : t < ε / (2 * N) := htt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have htu : t < u / (2 * N) :=
    htt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have htd : t < d / (2 * Ec) :=
    htt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have htδ : t < δ :=
    htt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have httθ : t < tθ :=
    htt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hNtε : N * t < ε / 2 := by
    rw [lt_div_iff₀ (by positivity)] at htε; linarith
  have hNtu : N * t < u / 2 := by
    rw [lt_div_iff₀ (by positivity)] at htu; linarith
  have hEct : 2 * Ec * t < d := by
    rw [lt_div_iff₀ (by positivity)] at htd; linarith
  -- the blocks
  set Eb : ℕ → ℂ := fun b ↦ n57c_T ζ t 0 (2 * M * b) with hEbdef
  set y : ℕ → ℝ := fun b ↦ n74_a_y M t b with hydef
  have hT0 : ∀ n : ℕ, n74_a_T ζ t 0 n = n57c_T ζ t 0 n := fun n ↦ by
    have := n74_a_T_nat ζ t 0 n; simpa using this
  have hs0 : Summable (fun n : ℕ ↦ n57c_T ζ t 0 n) := by
    have := n74_a_summable_T hC hζ hM ht ht1 0
    simpa only [hT0] using this
  have hsk : Summable (fun n : ℕ ↦ n57c_T ζ t k n) := by
    have := n74_a_summable_T hC hζ hM ht ht1 k
    simpa only [n74_a_T_nat] using this
  have hEs : Summable Eb := by
    have hinj : Function.Injective (fun b : ℕ ↦ 2 * M * b) := fun b b' h ↦
      Nat.eq_of_mul_eq_mul_left hN h
    have := hs0.comp_injective hinj
    simpa [Function.comp_def] using this
  have hE : n74_a_E M ζ t = ∑' b, Eb b := by
    unfold n74_a_E; simp only [hT0, hEbdef]
  have hblk : ∀ b, Eb b * n74_a_A M ζ k (y b, t) =
      ∑ c ∈ range (2 * M), n57c_T ζ t k (2 * M * b + c) := fun b ↦ by
    simp only [hEbdef, hydef, n74_a_A, mul_sum]
    exact (sum_congr rfl fun c _ ↦ n74_a_T_block hζ t k b c).symm
  have hPhi : HasSum (fun b ↦ Eb b * n74_a_A M ζ k (y b, t)) (n74_a_Phi ζ t k) := by
    have h := n74_a_hasSum_blocks hsk hN
    have e : n74_a_Phi ζ t k = ∑' n, n57c_T ζ t k n := by
      unfold n74_a_Phi; simp only [n74_a_T_nat]
    rw [e, funext hblk]
    exact h
  set X : ℕ → ℂ := fun b ↦ Eb b * (n74_a_A M ζ k (y b, t) - Λ) with hXdef
  have hX : HasSum X (n74_a_Phi ζ t k - Λ * n74_a_E M ζ t) := by
    rw [hE]
    have := hPhi.sub (hEs.hasSum.mul_left Λ)
    convert this using 1
    funext b; simp only [hXdef]; ring
  -- the window
  set W : Finset ℕ := (range (⌊(u + ε) / (N * t)⌋₊ + 1)).filter
    (fun b ↦ |N * b * t - u| ≤ ε) with hWdef
  have hmemW : ∀ b : ℕ, b ∈ W ↔ |N * b * t - u| ≤ ε := by
    intro b
    rw [hWdef, mem_filter, mem_range]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.lt_succ_of_le (Nat.le_floor ?_), h⟩⟩
    rw [le_div_iff₀ (by positivity)]
    have := (abs_le.1 h).2
    linarith
  have hcastb : ∀ b : ℕ, ((2 * M * b : ℕ) : ℝ) * t = N * b * t := fun b ↦ by
    rw [hNdef]; push_cast; ring
  -- the largest term
  obtain ⟨hbs1, hbs2, hlow⟩ := n74_a_largest hC hM ht ht1 hNtu
  simp only [← hNdef, ← hudef] at hbs1 hbs2 hlow
  simp only [← hddef] at hlow
  simp only [← hLdef, ← hHdef] at hlow
  set bs := ⌊u / (N * t)⌋₊ with hbsdef
  have hbsW : bs ∈ W := by
    rw [hmemW, abs_le]; constructor <;> linarith
  -- phases
  set U : ℕ → ℂ := fun b ↦ Eb b / (‖Eb b‖ : ℂ) with hUdef
  have hEb_ne : ∀ b, Eb b ≠ 0 := fun b ↦ n74_a_T_ne hζ hM ht 0 _
  have hstep : ∀ b : ℕ, u / 2 ≤ N * b * t → ‖U (b + 1) - U b‖ ≤ 4 * (Ec * t) / d :=
    fun b hb ↦ n74_a_step hζ hM ht b hb hEct
  have hpair : ∀ b ∈ W, ∀ b' ∈ W, b ≤ b' → ‖U b' - U b‖ ≤ 1 / 2 := by
    intro b hb b' hb' hbb'
    rw [hmemW] at hb hb'
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hbb'
    have hb1 := (abs_le.1 hb).1
    have hstep' : ∀ i < j, ‖U (b + i + 1) - U (b + i)‖ ≤ 4 * (Ec * t) / d := fun i _ ↦ by
      refine hstep (b + i) ?_
      have : N * b * t ≤ N * ((b + i : ℕ) : ℝ) * t := by
        have : (b : ℝ) ≤ ((b + i : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right b i
        gcongr
      linarith
    refine (n74_a_telescope U b j hstep').trans ?_
    have hjN : (j : ℝ) * N * t ≤ 2 * ε := by
      have h2 := (abs_le.1 hb').2
      have e : N * ((b + j : ℕ) : ℝ) * t = N * b * t + j * N * t := by push_cast; ring
      rw [e] at h2
      linarith
    calc (j : ℝ) * (4 * (Ec * t) / d) = ((j : ℝ) * N * t) * (4 * Ec / (N * d)) := by
          field_simp
      _ ≤ (2 * ε) * (4 * Ec / (N * d)) := by gcongr
      _ ≤ (2 * (N * d / (16 * Ec))) * (4 * Ec / (N * d)) := by gcongr
      _ = 1 / 2 := by field_simp; ring
  set v := U bs with hvdef
  have hv : ‖v‖ = 1 := by
    rw [hvdef, hUdef]; simp only
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.2 (hEb_ne bs))]
  have halign : ∀ b ∈ W, Eb b ≠ 0 → ‖Eb b / (‖Eb b‖ : ℂ) - v‖ ≤ 1 / 2 := by
    intro b hb _
    rcases le_total b bs with h | h
    · rw [norm_sub_rev]; exact hpair b hb bs hbsW h
    · exact hpair bs hbsW b hb h
  set Sw := ∑ b ∈ W, ‖Eb b‖ with hSwdef
  have hSw0 : 0 ≤ Sw := sum_nonneg fun b _ ↦ norm_nonneg _
  have hEw : Sw / 2 ≤ ‖∑ b ∈ W, Eb b‖ := n74_a_aligned_sum W Eb hv halign
  have hSw : ‖Eb bs‖ ≤ Sw := single_le_sum (fun b _ ↦ norm_nonneg (Eb b)) hbsW
  -- inside the window
  have hin : ‖∑ b ∈ W, X b‖ ≤ η / 8 * Sw := by
    rw [hSwdef, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun b hb ↦ ?_)
    rw [hXdef]; simp only
    rw [norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hd' : dist (y b, t) (n74_a_x M, 0) < δ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos ht]
      refine ⟨?_, htδ⟩
      have h1 := n74_a_abs_exp_sub (a := N * b * t) (b := u) (by positivity) hu.le
      rw [hmemW] at hb
      have : y b = Real.exp (-(N * b * t)) := by
        rw [hydef]; simp only [n74_a_y]; rw [hcastb]
      rw [this, n74_a_x, ← hudef]
      linarith
    have := hδA hd'
    rw [hval, dist_eq_norm] at this
    exact this.le
  -- the tail
  set K := Real.exp C / t * Real.exp (H / t) * Real.exp (-((ε / 2) ^ 2 / (2 * t))) *
    Real.exp 1 with hKdef
  have hK0 : 0 ≤ K := by positivity
  set G : ℕ → ℝ := fun n ↦ K * Real.exp (-(2 * |n * t - u|)) with hGdef
  have hG0 : ∀ n, 0 ≤ G n := fun n ↦ by positivity
  have hGs : Summable G := (n74_a_abs_summable two_pos ht u).mul_left K
  have hGsum : ∑' n, G n ≤ K * (2 * Real.exp 1 / t) := by
    rw [hGdef, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (n74_a_abs_sum ht ht2.le u) hK0
  have hGle : ∀ n : ℕ, ε / 2 ≤ |n * t - u| → ‖n57c_T ζ t 0 n‖ ≤ G n := fun n hn ↦
    n74_a_T_tail hC ht ht2.le (by positivity) hn
  have hTk : ∀ n : ℕ, ‖n57c_T ζ t k n‖ ≤ ‖n57c_T ζ t 0 n‖ := fun n ↦ by
    rw [← n74_a_T_nat, n74_a_norm_T hζ hM]
    have h1 : Real.exp (-(((k : ℤ) : ℝ) * (n : ℝ) * t)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; push_cast
      have : (0 : ℝ) ≤ k * n * t := by positivity
      linarith
    calc ‖n57c_T ζ t 0 n‖ * Real.exp (-(((k : ℤ) : ℝ) * (n : ℝ) * t))
        ≤ ‖n57c_T ζ t 0 n‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = _ := mul_one _
  have hout : ∀ b : ℕ, b ∉ W → ∀ c < 2 * M, ε / 2 ≤ |((2 * M * b + c : ℕ) : ℝ) * t - u| := by
    intro b hb c hc
    rw [hmemW, not_le] at hb
    have hc' : (c : ℝ) * t ≤ N * t := by
      have : (c : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hc.le
      exact mul_le_mul_of_nonneg_right this ht.le
    have hc0 : 0 ≤ (c : ℝ) * t := by positivity
    have e : ((2 * M * b + c : ℕ) : ℝ) * t - u = (N * b * t - u) + c * t := by
      rw [hNdef]; push_cast; ring
    rw [e]
    rcases lt_abs.1 hb with h | h
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
  have hEG : ∀ b : ℕ, b ∉ W → ‖Eb b‖ ≤ G (2 * M * b) := fun b hb ↦ by
    have := hGle (2 * M * b) (by simpa using hout b hb 0 hN)
    simpa [hEbdef] using this
  have hXZ : ∀ b : ℕ, b ∉ W →
      ‖X b‖ ≤ ∑ c ∈ range (2 * M), G (2 * M * b + c) + ‖Λ‖ * G (2 * M * b) := by
    intro b hb
    have e : X b = ∑ c ∈ range (2 * M), n57c_T ζ t k (2 * M * b + c) - Λ * Eb b := by
      rw [← hblk]; simp only [hXdef]; ring
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (sum_le_sum fun c hc ↦ ?_)
      exact (hTk _).trans (hGle _ (hout b hb c (mem_range.1 hc)))
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hEG b hb) (norm_nonneg _)
  obtain ⟨htailX, htailE⟩ := n74_a_tail_blocks hN W X Eb G ‖Λ‖ (norm_nonneg _) hG0 hGs
    hXZ hEG
  have hsplitX : n74_a_Phi ζ t k - Λ * n74_a_E M ζ t =
      ∑ b ∈ W, X b + ∑' b : ↑((W : Set ℕ)ᶜ), X b := by
    rw [← hX.tsum_eq, hX.summable.sum_add_tsum_compl]
  have hsplitE : n74_a_E M ζ t = ∑ b ∈ W, Eb b + ∑' b : ↑((W : Set ℕ)ᶜ), Eb b := by
    rw [hE, hEs.sum_add_tsum_compl]
  -- the tail is small
  have hsmall : (N + ‖Λ‖ + 1) * ∑' n, G n ≤ θ * Sw := by
    have h1 := n74_a_tail_small (C := C) (L := L) (H := H) (Λn := ‖Λ‖) hNr (norm_nonneg _) hθ0
      hε0 ht httθ
    have hlow' := hlow.trans hSw
    calc (N + ‖Λ‖ + 1) * ∑' n, G n ≤ (N + ‖Λ‖ + 1) * (K * (2 * Real.exp 1 / t)) :=
          mul_le_mul_of_nonneg_left hGsum (by positivity)
      _ ≤ θ * (Real.exp (-C - L * N) * t * Real.exp (H / t)) := by rw [hKdef]; exact h1
      _ ≤ θ * Sw := mul_le_mul_of_nonneg_left hlow' hθ0.le
  have heN : ‖∑ b ∈ W, Eb b‖ - ‖∑' b : ↑((W : Set ℕ)ᶜ), Eb b‖ ≤ ‖n74_a_E M ζ t‖ := by
    rw [hsplitE]
    have := norm_sub_norm_le (∑ b ∈ W, Eb b) (-∑' b : ↑((W : Set ℕ)ᶜ), Eb b)
    rw [sub_neg_eq_add, norm_neg] at this
    exact this
  have hpN : ‖n74_a_Phi ζ t k - Λ * n74_a_E M ζ t‖ ≤
      ‖∑ b ∈ W, X b‖ + ‖∑' b : ↑((W : Set ℕ)ᶜ), X b‖ := by
    rw [hsplitX]; exact norm_add_le _ _
  obtain ⟨hfin1, hfin2⟩ := n74_a_final hSw0 (tsum_nonneg hG0) hNr.le (norm_nonneg Λ) hη hEw
    htailE heN hin htailX hpN hsmall hθ1 hθ2
  refine ⟨?_, hfin2⟩
  calc Real.exp (-C - L * N) / 4 * t * Real.exp (H / t)
      = (Real.exp (-C - L * N) * t * Real.exp (H / t)) / 4 := by ring
    _ ≤ Sw / 4 := by linarith [hlow.trans hSw]
    _ ≤ _ := hfin1

end Core

/-! ### Theorem 161 -/

section Main

variable {M : ℕ} {ζ : ℂ}

lemma n74_a_tendsto_of_core {f g : ℝ → ℂ} {Λ : ℂ}
    (h : ∀ η : ℝ, 0 < η → ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t < t₁ →
      g t ≠ 0 ∧ ‖f t - Λ * g t‖ ≤ η * ‖g t‖) :
    Tendsto (fun t ↦ f t / g t) (𝓝[>] 0) (𝓝 Λ) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨t₁, ht₁, h1⟩ := h (ε / 2) (by positivity)
  refine ⟨t₁, ht₁, fun t ht hdist ↦ ?_⟩
  have ht0 : 0 < t := ht
  rw [Real.dist_eq, sub_zero, abs_of_pos ht0] at hdist
  obtain ⟨hg, hb⟩ := h1 t ht0 hdist
  have hgn : 0 < ‖g t‖ := norm_pos_iff.2 hg
  rw [dist_eq_norm, show f t / g t - Λ = (f t - Λ * g t) / g t by field_simp, norm_div,
    div_lt_iff₀ hgn]
  nlinarith

/-- `1/E → 0`. -/
lemma n74_a_inv_E_tendsto (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    Tendsto (fun t ↦ (n74_a_E M ζ t)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨c, hc, h⟩ := n74_a_core hζ hM 0
  obtain ⟨t₁, ht₁, h1⟩ := h 1 one_pos
  have hH : 0 < n74_a_H M := by
    unfold n74_a_H; have : (0 : ℝ) < ((2 * M : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    positivity
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min t₁ (ε * c * n74_a_H M ^ 2 / 2), by positivity, fun t ht hdist ↦ ?_⟩
  have ht0 : 0 < t := ht
  rw [Real.dist_eq, sub_zero, abs_of_pos ht0] at hdist
  have hlow := (h1 t ht0 (hdist.trans_le (min_le_left _ _))).1
  have hexp := Real.pow_div_factorial_le_exp (n74_a_H M / t) (by positivity) 2
  have hlow2 : c * (n74_a_H M ^ 2 / (2 * t)) ≤ ‖n74_a_E M ζ t‖ := by
    refine le_trans ?_ hlow
    have e : c * (n74_a_H M ^ 2 / (2 * t)) = c * t * ((n74_a_H M / t) ^ 2 / (Nat.factorial 2)) := by
      simp [Nat.factorial]; field_simp
    rw [e]; gcongr
  have hpos : 0 < c * (n74_a_H M ^ 2 / (2 * t)) := by positivity
  rw [dist_eq_norm, sub_zero, norm_inv]
  calc ‖n74_a_E M ζ t‖⁻¹ ≤ (c * (n74_a_H M ^ 2 / (2 * t)))⁻¹ := inv_anti₀ hpos hlow2
    _ = 2 * t / (c * n74_a_H M ^ 2) := by field_simp
    _ < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have := hdist.trans_le (min_le_right _ _)
        rw [lt_div_iff₀ (by norm_num)] at this
        linarith

/-- **v168 Theorem 161.** At `q = ζe^{−t}`, `ζ` a primitive root of unity of even order
`N = 2M`, `t → 0+`, with `E = Σ_b T_{Nb}(0)`:
(i) `c·t·e^{π²/(15N²t)} ≤ |E|`, and `Σ_n |T_n(e)| ≤ (C/t²)e^{π²/(15N²t)}`, so
`|Φ(e)| ≤ (C/t²)e^{π²/(15N²t)}`, for `e ≥ 0`;
(ii) `Φ(e)/E → Λ_e(ζ)` for every even `e ≥ 0`;
(iii) `Φ(e)/E → λ_e` for every even `e`, where `λ_e = Λ_e` for `e ≥ 0` and
`λ_e = ζ^{1+e/2}λ_{e+4} − λ_{e+2}` below; in particular `f₁/f₀ → Λ₂(ζ)/Λ₀(ζ)` where
`Λ₀(ζ) ≠ 0`.

Scope: `e = 2k` throughout: `Φ(2k) = n74_a_Phi ζ t k` (`k ∈ ℤ`), `T_n(2k) = n74_a_T ζ t k n`,
`E = n74_a_E M ζ t`, `Λ_{2k} = n74_a_Lam M ζ k` with `x_N = n74_a_x M = e^{−u_N}`,
`λ_{2k} = n74_a_lam M ζ k`, `f₀ = Φ(0)`, `f₁ = Φ(2)`; the limits are `t → 0+`, the bounds of (i)
for `0 < t ≤ t₀`. No hypothesis differs from the text, and nothing is left out.
[formalises: v168 Theorem 161] -/
theorem n74_a_T161 (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    (∃ c C t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      c * t * Real.exp (n74_a_H M / t) ≤ ‖n74_a_E M ζ t‖ ∧
      ∀ k : ℕ, Summable (fun n : ℕ ↦ ‖n74_a_T ζ t k n‖) ∧
        ∑' n : ℕ, ‖n74_a_T ζ t k n‖ ≤ C / t ^ 2 * Real.exp (n74_a_H M / t) ∧
        ‖n74_a_Phi ζ t k‖ ≤ C / t ^ 2 * Real.exp (n74_a_H M / t)) ∧
    (∀ k : ℕ, Tendsto (fun t ↦ n74_a_Phi ζ t k / n74_a_E M ζ t) (𝓝[>] 0)
      (𝓝 (n74_a_Lam M ζ k))) ∧
    (∀ k : ℤ, Tendsto (fun t ↦ n74_a_Phi ζ t k / n74_a_E M ζ t) (𝓝[>] 0)
      (𝓝 (n74_a_lam M ζ k))) ∧
    (n74_a_Lam M ζ 0 ≠ 0 → Tendsto (fun t ↦ n74_a_Phi ζ t 1 / n74_a_Phi ζ t 0) (𝓝[>] 0)
      (𝓝 (n74_a_Lam M ζ 1 / n74_a_Lam M ζ 0))) := by
  -- (ii)
  have hii : ∀ k : ℕ, Tendsto (fun t ↦ n74_a_Phi ζ t k / n74_a_E M ζ t) (𝓝[>] 0)
      (𝓝 (n74_a_Lam M ζ k)) := by
    intro k
    obtain ⟨c, hc, h⟩ := n74_a_core hζ hM k
    refine n74_a_tendsto_of_core fun η hη ↦ ?_
    obtain ⟨t₁, ht₁, h1⟩ := h η hη
    refine ⟨t₁, ht₁, fun t ht htt ↦ ⟨?_, (h1 t ht htt).2⟩⟩
    have := (h1 t ht htt).1
    intro h0
    rw [h0, norm_zero] at this
    have : 0 < c * t * Real.exp (n74_a_H M / t) := by positivity
    linarith
  -- (iii)
  have hiii : ∀ k : ℤ, Tendsto (fun t ↦ n74_a_Phi ζ t k / n74_a_E M ζ t) (𝓝[>] 0)
      (𝓝 (n74_a_lam M ζ k)) := by
    have hq : Tendsto (fun t : ℝ ↦ ζ * cexp (-(t : ℂ))) (𝓝[>] 0) (𝓝 ζ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have : Continuous (fun t : ℝ ↦ ζ * cexp (-(t : ℂ))) := by fun_prop
      simpa using this.tendsto 0
    have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
    have hinv := n74_a_inv_E_tendsto hζ hM
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ 1 := by
      have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
      have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ 1 :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.eventually (eventually_le_nhds one_pos)
      exact h1.and h2
    have key : ∀ m : ℕ, ∀ j : ℤ, -(m : ℤ) ≤ j → Tendsto (fun t ↦ n74_a_Phi ζ t j /
        n74_a_E M ζ t) (𝓝[>] 0) (𝓝 (n74_a_lam M ζ j)) := by
      intro m
      induction m with
      | zero =>
        intro j hj
        obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = n := ⟨j.toNat, by omega⟩
        rw [n74_a_lam_nat]; exact hii n
      | succ m ih =>
        intro j hj
        rcases lt_or_ge j (-(m : ℤ)) with hjm | hjm
        · have hj' : j = -((m + 1 : ℕ) : ℤ) := by push_cast at hj ⊢; omega
          have hjneg : j < 0 := by omega
          rw [n74_a_lam_rec M ζ hjneg]
          have h1 := ih (j + 2) (by omega)
          have h2 := ih (j + 1) (by omega)
          have h3 := ((hq.zpow₀ (1 + j) (Or.inl hζ0)).mul h1).sub h2
          have h4 := (hinv.const_mul 2).add h3
          rw [mul_zero, zero_add] at h4
          refine h4.congr' ?_
          filter_upwards [hev] with t ht
          have hP := n74_a_lemmaP156 hζ hM ht.1 ht.2 j
          rw [show n74_a_Phi ζ t j = 2 + (ζ * cexp (-(t : ℂ))) ^ (1 + j) *
              n74_a_Phi ζ t (j + 2) - n74_a_Phi ζ t (j + 1) by
            rw [← hP]; ring]
          ring
        · exact ih j hjm
    intro k
    exact key k.natAbs k (by omega)
  refine ⟨?_, hii, hiii, fun h0 ↦ ?_⟩
  · obtain ⟨c, hc, h⟩ := n74_a_core hζ hM 0
    obtain ⟨t₁, ht₁, h1⟩ := h 1 one_pos
    obtain ⟨C, hC⟩ := n74_a_bounds hζ hM
    refine ⟨c, 2 * Real.exp (C + 2), min (t₁ / 2) (1 / 2), hc, by positivity,
      fun t ht htt ↦ ⟨(h1 t ht (by linarith [min_le_left (t₁ / 2) (1 / 2)])).1, fun k ↦ ?_⟩⟩
    have ht2 : t ≤ 1 / 2 := htt.trans (min_le_right _ _)
    set u := n57c_uN (2 * M)
    set K := Real.exp C / t * Real.exp (n74_a_H M / t) * Real.exp 1
    have hb : ∀ n : ℕ, ‖n74_a_T ζ t k n‖ ≤ K * Real.exp (-(2 * |n * t - u|)) := by
      intro n
      rw [n74_a_T_nat, ← n74_a_T_nat ζ t k n, n74_a_norm_T hζ hM]
      have h1 : Real.exp (-(((k : ℤ) : ℝ) * n * t)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; push_cast
        have : (0 : ℝ) ≤ k * n * t := by positivity
        linarith
      have h2 := n74_a_T_tail hC ht ht2 le_rfl (abs_nonneg ((n : ℝ) * t - u))
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
        Real.exp_zero, mul_one] at h2
      calc ‖n57c_T ζ t 0 n‖ * Real.exp (-(((k : ℤ) : ℝ) * n * t)) ≤ ‖n57c_T ζ t 0 n‖ * 1 :=
            mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ ≤ K * Real.exp (-(2 * |n * t - u|)) := by rw [mul_one]; exact h2
    have hs : Summable (fun n : ℕ ↦ ‖n74_a_T ζ t k n‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb
        ((n74_a_abs_summable two_pos ht u).mul_left K)
    have hsum : ∑' n : ℕ, ‖n74_a_T ζ t k n‖ ≤ 2 * Real.exp (C + 2) / t ^ 2 *
        Real.exp (n74_a_H M / t) := by
      refine (hs.tsum_le_tsum hb ((n74_a_abs_summable two_pos ht u).mul_left K)).trans ?_
      rw [tsum_mul_left]
      refine (mul_le_mul_of_nonneg_left (n74_a_abs_sum ht ht2 u) (by positivity)).trans ?_
      simp only [K]
      rw [show C + 2 = C + 1 + 1 by ring, Real.exp_add, Real.exp_add]
      field_simp
      rfl
    exact ⟨hs, hsum, (norm_tsum_le_tsum_norm hs).trans hsum⟩
  · have h1 := hii 1
    have h0' := hii 0
    have := h1.div h0' h0
    refine this.congr' ?_
    have hE : ∀ᶠ t in 𝓝[>] (0 : ℝ), n74_a_E M ζ t ≠ 0 := by
      obtain ⟨c, hc, h⟩ := n74_a_core hζ hM 0
      obtain ⟨t₁, ht₁, h1⟩ := h 1 one_pos
      have : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < t₁ :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.eventually (eventually_lt_nhds ht₁)
      filter_upwards [this, self_mem_nhdsWithin] with t ht htpos
      intro h0
      have := (h1 t htpos ht).1
      rw [h0, norm_zero] at this
      have : 0 < c * t * Real.exp (n74_a_H M / t) := by
        have : (0 : ℝ) < t := htpos
        positivity
      linarith
    filter_upwards [hE] with t ht
    simp only [Pi.div_apply, Nat.cast_one, Nat.cast_zero]
    by_cases h0t : n74_a_Phi ζ t 0 = 0
    · simp [h0t]
    field_simp

end Main

end MockTheta.N74
