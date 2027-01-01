module

public import MockTheta.N75DT180c
import Mathlib.Tactic

/-!
# v177 Theorem 180, part 4: the estimates for the window argument

`f = Σ_k β_{Nk}·W_k + Σ_n β_n T_n` with `W_k = Σ_j R_j(kN²t, t)·L_{Nk+j}` (`n75_d_f180_blocks`);
the bounds outside the window (`n75_d_beta180_out`), the central block (`n75_d_beta180_central`),
the window sum (`n75_d_window_core`) and `W_k → Ω⁻` in the window (`n75_d_W_approx`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.N60

/-- `f(ζe^{−t}) = Σ_n β_n I_n`. -/
def n75_d_f180 (ζ : ℂ) (a b c d e : ℤ) (t : ℝ) : ℂ :=
  ∑' n : ℕ, n75_d_beta180 ζ c e t n * n75_d_I178 ζ a b d t n

/-- `E_β = Σ_k β_{Nk}`. -/
def n75_d_Eb (N : ℕ) (ζ : ℂ) (c e : ℤ) (t : ℝ) : ℂ := ∑' k : ℕ, n75_d_beta180 ζ c e t (N * k)

/-- `W_k = Σ_j R_j(kN²t, t)·L_{Nk+j}`. -/
def n75_d_W180 (N : ℕ) [NeZero N] (ζ : ℂ) (a b c d e : ℤ) (t : ℝ) (k : ℕ) : ℂ :=
  ∑ j : ZMod N, n75_d_R180 N ζ c e j.val (k * (N ^ 2 * t)) t *
    n75_d_L178 N ζ a b d t (j.val + N * k)

/-- Splitting a sum along a finite set. -/
lemma n75_d_tsum_split {F : ℕ → ℂ} (hF : Summable F) (S : Finset ℕ) :
    ∑' k, F k = ∑ k ∈ S, F k + ∑' k, (if k ∈ S then 0 else F k) := by
  have h1 : ∑' k, (if k ∈ S then F k else 0) = ∑ k ∈ S, F k := by
    rw [tsum_eq_sum (s := S) fun k hk ↦ if_neg hk]
    exact Finset.sum_congr rfl fun k hk ↦ if_pos hk
  have hs1 : Summable (fun k ↦ if k ∈ S then F k else 0) :=
    summable_of_ne_finset_zero (s := S) fun k hk ↦ if_neg hk
  have hs2 : Summable (fun k ↦ if k ∈ S then 0 else F k) := by
    refine (hF.sub hs1).congr fun k ↦ ?_
    split_ifs <;> simp
  rw [← h1, ← hs1.tsum_add hs2]
  exact tsum_congr fun k ↦ by split_ifs <;> simp

/-! ### The terms outside the window and the central block -/

/-- Outside the window: `|β_n|e^{Kv} ≤ A·e^{(k_c(v_c) − cε²/4)/τ}e^{−tn}` when `|Nv − v_c| ≥ ε`. -/
lemma n75_d_beta180_out {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {c e : ℤ}
    (hc : 0 < c) (hce : Even (c + e)) {vc : ℝ} (hvc0 : 0 < vc) (hvc : c * vc = n60c_h vc)
    {ε : ℝ} (hε : 0 < ε) (K : ℝ) : ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ n : ℕ,
      ε ≤ |N * (n * t) - vc| →
      ‖n75_d_beta180 ζ c e t n‖ * Real.exp (K * (n * t)) ≤
        A * Real.exp ((n75_d_k c vc - c * ε ^ 2 / 4) / (N ^ 2 * t)) * Real.exp (-t) ^ n := by
  obtain ⟨C, hC, hb⟩ := n75_d_beta180_gauss hN hζ hce hvc0 hvc
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN.pos
  obtain ⟨K₂, hK₂⟩ := n75_d_quad_lin (lam := c / 4) (by positivity) (|(e : ℝ)| / 2 + K) (vc / N)
  refine ⟨Real.exp C * Real.exp K₂, by positivity, fun t ht ht1 n hn ↦ ?_⟩
  set v : ℝ := n * t with hv
  have hsq : ε ^ 2 / N ^ 2 ≤ (v - vc / N) ^ 2 := by
    have e1 : v - vc / N = (N * v - vc) / N := by field_simp
    rw [e1, div_pow]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc ε ^ 2 ≤ |N * v - vc| ^ 2 := by gcongr
      _ = (N * v - vc) ^ 2 := sq_abs _
  have hsplit : c / 2 * (v - vc / N) ^ 2 / t ≥
      c / 4 * (v - vc / N) ^ 2 / t + c * ε ^ 2 / 4 / (N ^ 2 * t) := by
    have h1 : c * ε ^ 2 / 4 / (N ^ 2 * t) = c / 4 * (ε ^ 2 / N ^ 2) / t := by field_simp
    rw [h1, ge_iff_le, ← add_div]
    refine div_le_div_of_nonneg_right ?_ ht.le
    nlinarith
  calc ‖n75_d_beta180 ζ c e t n‖ * Real.exp (K * v) ≤
      Real.exp C * Real.exp (n75_d_k c vc / (N ^ 2 * t)) *
        Real.exp (|(e : ℝ)| / 2 * v - c / 2 * (v - vc / N) ^ 2 / t) * Real.exp (K * v) :=
        mul_le_mul_of_nonneg_right (hb t ht n) (Real.exp_pos _).le
    _ = Real.exp C * Real.exp ((n75_d_k c vc - c * ε ^ 2 / 4) / (N ^ 2 * t)) *
        Real.exp ((|(e : ℝ)| / 2 + K) * v - c / 2 * (v - vc / N) ^ 2 / t +
          c * ε ^ 2 / 4 / (N ^ 2 * t)) := by
        simp only [← Real.exp_add]
        congr 1; ring
    _ ≤ Real.exp C * Real.exp ((n75_d_k c vc - c * ε ^ 2 / 4) / (N ^ 2 * t)) *
        Real.exp (K₂ - n * t) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have := hK₂ t ht ht1 v
        rw [hv] at this ⊢
        linarith
    _ = _ := by rw [n75_d_exp_lin]; ring

/-- The central block `k* = ⌊v_c/τ⌋`: `|β_{Nk*}| ≥ c₂·e^{k_c(v_c)/τ}`. -/
lemma n75_d_beta180_central {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {c e : ℤ}
    (hc : 0 < c) (hce : Even (c + e)) {vc : ℝ} (hvc0 : 0 < vc) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ t : ℝ, 0 < t →
      c₂ * Real.exp (n75_d_k c vc / (N ^ 2 * t)) ≤
        ‖n75_d_beta180 ζ c e t (N * ⌊vc / (N ^ 2 * t)⌋₊)‖ := by
  obtain ⟨C, hC, hb⟩ := n75_d_beta180_bd hN hζ hce
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN.pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN.pos
  refine ⟨Real.exp (-C) * Real.exp (-(|(e : ℝ)| / 2 * vc)) / 2, by positivity, fun t ht ↦ ?_⟩
  set τ : ℝ := N ^ 2 * t with hτ
  have hτ0 : 0 < τ := by positivity
  set k := ⌊vc / τ⌋₊ with hk
  have hk1 : (k : ℝ) * τ ≤ vc := by
    have := Nat.floor_le (div_nonneg hvc0.le hτ0.le)
    rw [← hk, le_div_iff₀ hτ0] at this; exact this
  have hk2 : vc < (k + 1) * τ := by
    have := Nat.lt_floor_add_one (vc / τ)
    rw [← hk, div_lt_iff₀ hτ0] at this; exact this
  have hkτ : 0 ≤ (k : ℝ) * τ := by positivity
  have hV : (N : ℝ) * (((N * k : ℕ) : ℝ) * t) = k * τ := by rw [hτ]; push_cast; ring
  have hv : (((N * k : ℕ) : ℝ) * t) ≤ vc := by
    have : (((N * k : ℕ) : ℝ) * t) = k * τ / N := by rw [hτ]; push_cast; field_simp
    rw [this, div_le_iff₀ hNr]; nlinarith
  have hv0 : 0 ≤ (((N * k : ℕ) : ℝ) * t) := by positivity
  have hkk : n75_d_k c vc - τ * Real.log 2 ≤ n75_d_k c (k * τ) := by
    have hB : n60c_B vc - n60c_B (k * τ) ≤ τ * Real.log 2 := by
      rcases hk1.lt_or_eq with h | h
      · obtain ⟨d, co, an⟩ := n60c_B_data hkτ
        have h1 := (antitoneDeriv_step d co an le_rfl h).2
        have h2 := n60c_h_le_log_two hkτ
        have h3 := (n60c_h_pos (k * τ)).le
        have h4 : vc - k * τ ≤ τ := by linarith
        nlinarith
      · rw [h]; simp; positivity
    rw [n75_d_k, n75_d_k]
    have : (c : ℝ) * ((k : ℝ) * τ) ^ 2 ≤ c * vc ^ 2 := by gcongr
    linarith
  have h1 := (hb t ht (N * k)).1
  rw [hV] at h1
  refine le_trans ?_ h1
  have he : -(e * (((N * k : ℕ) : ℝ) * t) / 2) ≥ -(|(e : ℝ)| / 2 * vc) := by
    have := mul_le_mul (le_abs_self (e : ℝ)) hv hv0 (abs_nonneg _)
    linarith
  calc Real.exp (-C) * Real.exp (-(|(e : ℝ)| / 2 * vc)) / 2 * Real.exp (n75_d_k c vc / τ) =
      Real.exp (-C) * Real.exp ((n75_d_k c vc - τ * Real.log 2) / τ - |(e : ℝ)| / 2 * vc) := by
        have e1 : (n75_d_k c vc - τ * Real.log 2) / τ - |(e : ℝ)| / 2 * vc =
            n75_d_k c vc / τ + -(|(e : ℝ)| / 2 * vc) - Real.log 2 := by field_simp; ring
        rw [e1, Real.exp_sub, Real.exp_add, Real.exp_log two_pos]; ring
    _ ≤ Real.exp (-C) * Real.exp (n75_d_k c (k * τ) / τ - e * (((N * k : ℕ) : ℝ) * t) / 2) := by
        gcongr
        linarith [div_le_div_of_nonneg_right hkk hτ0.le]

/-! ### The window -/

/-- If `|B_k − |B_k|u₀| ≤ |B_k|/2` on `S` with `|u₀| = 1`, then `Σ_S |B_k| ≤ 2|Σ_S B_k|`. -/
lemma n75_d_window_core {S : Finset ℕ} {B : ℕ → ℂ} {u₀ : ℂ} (hu₀ : ‖u₀‖ = 1)
    (hS : ∀ k ∈ S, ‖B k - ‖B k‖ * u₀‖ ≤ ‖B k‖ / 2) :
    ∑ k ∈ S, ‖B k‖ ≤ 2 * ‖∑ k ∈ S, B k‖ := by
  have hre : ∀ k ∈ S, ‖B k‖ / 2 ≤ (starRingEnd ℂ u₀ * B k).re := by
    intro k hk
    have e1 : starRingEnd ℂ u₀ * B k = ‖B k‖ + starRingEnd ℂ u₀ * (B k - ‖B k‖ * u₀) := by
      have : starRingEnd ℂ u₀ * u₀ = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu₀]; simp
      linear_combination (‖B k‖ : ℂ) * this
    rw [e1, Complex.add_re, Complex.ofReal_re]
    have h2 := Complex.abs_re_le_norm (starRingEnd ℂ u₀ * (B k - ‖B k‖ * u₀))
    rw [norm_mul, Complex.norm_conj, hu₀, one_mul] at h2
    have h3 := neg_abs_le (starRingEnd ℂ u₀ * (B k - ‖B k‖ * u₀)).re
    linarith [hS k hk]
  have h1 : ∑ k ∈ S, ‖B k‖ / 2 ≤ (starRingEnd ℂ u₀ * ∑ k ∈ S, B k).re := by
    rw [Finset.mul_sum, Complex.re_sum]
    exact Finset.sum_le_sum hre
  have h2 := Complex.re_le_norm (starRingEnd ℂ u₀ * ∑ k ∈ S, B k)
  rw [norm_mul, Complex.norm_conj, hu₀, one_mul] at h2
  rw [← Finset.sum_div] at h1
  linarith

/-- `|z − |z|u₀| = |z|·|u(z) − u₀|`. -/
lemma n75_d_sub_unit (z u₀ : ℂ) : ‖z - ‖z‖ * u₀‖ = ‖z‖ * ‖n75_d_unit z - u₀‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have h : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
  rw [show z - ‖z‖ * u₀ = (‖z‖ : ℂ) * (n75_d_unit z - u₀) by rw [n75_d_unit]; field_simp,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]

/-! ### The blocks of `Σ β_n L_n` -/

section Blocks

variable {N : ℕ} [NeZero N] (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {a b c d e : ℤ}
  (ha : 1 ≤ a) (had : Even (a + d)) (hce : Even (c + e)) (hD : 0 < a * c - b ^ 2)
  {vc : ℝ} (hvc0 : 0 < vc) (hvc : c * vc = n60c_h vc)
include hN hζ ha had hce hD hvc0 hvc

/-- The bounds of `β_n L_n` and `β_{Nk}`, and the block decomposition of `f`. -/
lemma n75_d_f180_blocks : ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ, 0 < t → (N : ℝ) ^ 2 * t ≤ 1 →
    (∀ n : ℕ, ‖n75_d_beta180 ζ c e t n * n75_d_L178 N ζ a b d t n‖ ≤
      A * Real.exp (n75_d_k c vc / (N ^ 2 * t)) * Real.exp (-t) ^ n) ∧
    (∀ n : ℕ, ‖n75_d_beta180 ζ c e t n‖ ≤
      A * Real.exp (n75_d_k c vc / (N ^ 2 * t)) * Real.exp (-t) ^ n) ∧
    Summable (fun n ↦ n75_d_beta180 ζ c e t n * n75_d_I178 ζ a b d t n) ∧
    Summable (fun k ↦ n75_d_beta180 ζ c e t (N * k)) ∧
    Summable (fun k ↦ n75_d_beta180 ζ c e t (N * k) * n75_d_W180 N ζ a b c d e t k) ∧
    n75_d_f180 ζ a b c d e t = ∑' k, n75_d_beta180 ζ c e t (N * k) * n75_d_W180 N ζ a b c d e t k +
      ∑' n, n75_d_beta180 ζ c e t n * (n75_d_I178 ζ a b d t n - n75_d_L178 N ζ a b d t n) := by
  have hc : 0 < c := by nlinarith [sq_nonneg b]
  obtain ⟨CL, C₁, hCL, hC₁, hL0, -⟩ := n75_d_thm178 (b := b) hN hζ ha had
  obtain ⟨A₁, hA₁, hs1⟩ := n75_d_beta180_sum hN hζ hc hce hvc0 hvc C₁
  obtain ⟨A₂, hA₂, hs2⟩ := n75_d_beta180_sum hN hζ hc hce hvc0 hvc 0
  obtain ⟨AT, hAT, hTpt⟩ := n75_d_T180_pt hN hζ ha had hce hD
  refine ⟨CL * A₁ + A₂, by positivity, fun t ht ht1 ↦ ?_⟩
  have htt : t ≤ 1 := by
    have : (1 : ℝ) ≤ N ^ 2 := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN.pos
      nlinarith
    nlinarith
  obtain ⟨hg, -⟩ := n75_d_geom ht htt
  set E := Real.exp (n75_d_k c vc / (N ^ 2 * t)) with hE
  have hbL : ∀ n : ℕ, ‖n75_d_beta180 ζ c e t n * n75_d_L178 N ζ a b d t n‖ ≤
      (CL * A₁ + A₂) * E * Real.exp (-t) ^ n := by
    intro n
    rw [norm_mul]
    have h1 := (hL0 t ht ht1 n).2.1
    calc ‖n75_d_beta180 ζ c e t n‖ * ‖n75_d_L178 N ζ a b d t n‖ ≤
        ‖n75_d_beta180 ζ c e t n‖ * (CL * Real.exp (C₁ * (n * t))) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = CL * (‖n75_d_beta180 ζ c e t n‖ * Real.exp (C₁ * (n * t))) := by ring
      _ ≤ CL * (A₁ * E * Real.exp (-t) ^ n) := mul_le_mul_of_nonneg_left (hs1 t ht htt n) hCL.le
      _ ≤ _ := by
          have : 0 ≤ A₂ * E * Real.exp (-t) ^ n := by positivity
          nlinarith
  have hb : ∀ n : ℕ, ‖n75_d_beta180 ζ c e t n‖ ≤ (CL * A₁ + A₂) * E * Real.exp (-t) ^ n := by
    intro n
    have h := hs2 t ht htt n
    simp only [zero_mul, Real.exp_zero, mul_one] at h
    refine h.trans ?_
    have : 0 ≤ CL * A₁ * E * Real.exp (-t) ^ n := by positivity
    nlinarith
  have hsL : Summable (fun n ↦ n75_d_beta180 ζ c e t n * n75_d_L178 N ζ a b d t n) :=
    Summable.of_norm_bounded (hg.mul_left _) hbL
  have hsT : Summable (fun n ↦ n75_d_beta180 ζ c e t n *
      (n75_d_I178 ζ a b d t n - n75_d_L178 N ζ a b d t n)) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (by linarith))).mul_left _) (hTpt t ht ht1)
  have hsβ : Summable (fun n ↦ n75_d_beta180 ζ c e t n) :=
    Summable.of_norm_bounded (hg.mul_left _) hb
  have hinj : Function.Injective (fun k : ℕ ↦ N * k) := fun x y h ↦
    Nat.eq_of_mul_eq_mul_left hN.pos h
  have hsI : Summable (fun n ↦ n75_d_beta180 ζ c e t n * n75_d_I178 ζ a b d t n) :=
    (hsL.add hsT).congr fun n ↦ by ring
  -- the blocks
  have hblock : ∀ k : ℕ, ∑ j : ZMod N, n75_d_beta180 ζ c e t (j.val + N * k) *
      n75_d_L178 N ζ a b d t (j.val + N * k) =
      n75_d_beta180 ζ c e t (N * k) * n75_d_W180 N ζ a b c d e t k := by
    intro k
    rw [n75_d_W180, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_comm j.val, n75_d_beta180_block hN hζ hce t k j.val]
    ring
  have hres : ∀ j : ZMod N, Summable (fun k : ℕ ↦ n75_d_beta180 ζ c e t (j.val + N * k) *
      n75_d_L178 N ζ a b d t (j.val + N * k)) := fun j ↦
    hsL.comp_injective (i := fun k : ℕ ↦ j.val + N * k) fun x y h ↦
      Nat.eq_of_mul_eq_mul_left hN.pos (Nat.add_left_cancel h)
  have hsW : Summable (fun k ↦ n75_d_beta180 ζ c e t (N * k) * n75_d_W180 N ζ a b c d e t k) := by
    refine (summable_sum (s := Finset.univ) fun j _ ↦ hres j).congr fun k ↦ ?_
    exact hblock k
  refine ⟨hbL, hb, hsI, hsβ.comp_injective hinj, hsW, ?_⟩
  rw [n75_d_f180, show (fun n ↦ n75_d_beta180 ζ c e t n * n75_d_I178 ζ a b d t n) =
    fun n ↦ n75_d_beta180 ζ c e t n * n75_d_L178 N ζ a b d t n + n75_d_beta180 ζ c e t n *
      (n75_d_I178 ζ a b d t n - n75_d_L178 N ζ a b d t n) by funext n; ring,
    hsL.tsum_add hsT, Nat.sumByResidueClasses hsL N, ← Summable.tsum_finsetSum fun j _ ↦ hres j]
  congr 1
  exact tsum_congr hblock

end Blocks

end MockTheta.N75
