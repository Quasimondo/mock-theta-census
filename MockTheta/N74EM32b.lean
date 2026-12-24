module

public import MockTheta.N74EM32c
import Mathlib.Tactic

/-!
# Observation M32 (b) of v147 (the dual sequence of the lattice values), and all of M32

The lattice values of `k = 1` satisfy `u_{−κ−2} = Q^{κ+2}(u_{−κ} − 1) + Q·u_{−κ−1}` with
`u₀ = −P₁`, `u₋₁ = −Q·P₃`; here `u₀` and `P₃` are arbitrary power series (`n74_e_useq`). The dual
sequence of power series (`n74_e_dualS`) is linear, and `u_{−κ} = c_κ + u₀a_κ + u₋₁b_κ` with the
solutions `a, b` of the homogeneous recursion, so `û_r = ĉ_r + u₀â_r + u₋₁b̂_r`
(`n74_e_dualS_useq`). For `12 ≤ r ≤ 40` the kernel checks that `Q^{⌊r/2⌋}â_r` vanishes below
`Q^{⌈r/2⌉−1+b_r(J+1)+⌊r/2⌋}` and `Q^{⌊r/2⌋}b̂_r` one power lower (`n74_e_checkU_true`), so the
congruence of (a) passes from `ĉ_r` to `û_r`.
-/

@[expose] public section

open Polynomial Finset QSeries.KronInt
open scoped QTheory PowerSeries PowerSeries.DiscreteTopology

namespace MockTheta.N74

/-! ### The dual sequence of a sequence of power series -/

/-- `y_n = x_n − Σ_{1≤m≤n/2} Qᵐ[n; m]y_{n−2m}` for a sequence of power series. -/
noncomputable def n74_e_yS (x : ℕ → ℤ⟦X⟧) (n : ℕ) : ℤ⟦X⟧ :=
  x n - ∑ m ∈ (range (n / 2)).attach, PowerSeries.X ^ (m.1 + 1) *
    ((qChoose X n (m.1 + 1) : ℤ[X]) : ℤ⟦X⟧) * n74_e_yS x (n - 2 * (m.1 + 1))
termination_by n
decreasing_by have := mem_range.1 m.2; omega

/-- The dual sequence `x̂_r = Q^{−⌊r/2⌋}y_r` of a sequence of power series (v147 §1). -/
noncomputable def n74_e_dualS (x : ℕ → ℤ⟦X⟧) (r : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun i ↦ PowerSeries.coeff (i + r / 2) (n74_e_yS x r)

lemma n74_e_yS_eq (x : ℕ → ℤ⟦X⟧) (n : ℕ) : n74_e_yS x n = x n - ∑ m ∈ range (n / 2),
    PowerSeries.X ^ (m + 1) * ((qChoose X n (m + 1) : ℤ[X]) : ℤ⟦X⟧) *
      n74_e_yS x (n - 2 * (m + 1)) := by
  rw [n74_e_yS]
  congr 1
  exact sum_attach (range (n / 2)) fun m ↦ PowerSeries.X ^ (m + 1) *
    ((qChoose X n (m + 1) : ℤ[X]) : ℤ⟦X⟧) * n74_e_yS x (n - 2 * (m + 1))

/-- Linearity: for polynomial sequences `x₁, x₂, x₃` and power series `α, β`. -/
lemma n74_e_yS_lin (x₁ x₂ x₃ : ℕ → ℤ[X]) (α β : ℤ⟦X⟧) (n : ℕ) :
    n74_e_yS (fun κ ↦ (x₁ κ : ℤ⟦X⟧) + α * (x₂ κ : ℤ⟦X⟧) + β * (x₃ κ : ℤ⟦X⟧)) n =
      (n74_e_y x₁ n : ℤ⟦X⟧) + α * (n74_e_y x₂ n : ℤ⟦X⟧) + β * (n74_e_y x₃ n : ℤ⟦X⟧) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [n74_e_yS_eq, n74_e_y_eq x₁, n74_e_y_eq x₂, n74_e_y_eq x₃]
    have h : ∀ m ∈ range (n / 2), PowerSeries.X ^ (m + 1) *
        ((qChoose X n (m + 1) : ℤ[X]) : ℤ⟦X⟧) * n74_e_yS (fun κ ↦ (x₁ κ : ℤ⟦X⟧) +
          α * (x₂ κ : ℤ⟦X⟧) + β * (x₃ κ : ℤ⟦X⟧)) (n - 2 * (m + 1)) =
        ((X ^ (m + 1) * qChoose X n (m + 1) * n74_e_y x₁ (n - 2 * (m + 1)) : ℤ[X]) : ℤ⟦X⟧) +
        α * ((X ^ (m + 1) * qChoose X n (m + 1) * n74_e_y x₂ (n - 2 * (m + 1)) : ℤ[X]) : ℤ⟦X⟧) +
        β * ((X ^ (m + 1) * qChoose X n (m + 1) * n74_e_y x₃ (n - 2 * (m + 1)) : ℤ[X]) : ℤ⟦X⟧) :=
      fun m hm ↦ by
        rw [ih _ (by have := mem_range.1 hm; omega)]
        simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
        ring
    rw [sum_congr rfl h, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    simp only [← Polynomial.coeToPowerSeries.ringHom_apply, map_sub, map_sum]
    ring

/-! ### The lattice values -/

/-- `a_κ`: `a₀ = 1`, `a₁ = 0`, `a_{κ+2} = Q^{κ+2}a_κ + Q·a_{κ+1}`. -/
noncomputable def n74_e_ua : ℕ → ℤ[X] := n74_e_seq (fun _ ↦ 0) 1 0

/-- `b_κ`: `b₀ = 0`, `b₁ = 1`, `b_{κ+2} = Q^{κ+2}b_κ + Q·b_{κ+1}`. -/
noncomputable def n74_e_ub : ℕ → ℤ[X] := n74_e_seq (fun _ ↦ 0) 0 1

/-- The lattice values `u_{−κ}` of `k = 1` as a sequence in `κ`: `u_{−0} = u₀`, `u_{−1} = −Q·P₃`,
`u_{−κ−2} = Q^{κ+2}(u_{−κ} − 1) + Q·u_{−κ−1}` (`u₀ = −P₁` and `P₃` are arbitrary here). -/
noncomputable def n74_e_useq (u0 P3 : ℤ⟦X⟧) : ℕ → ℤ⟦X⟧
  | 0 => u0
  | 1 => -(PowerSeries.X * P3)
  | n + 2 => PowerSeries.X ^ (n + 2) * (n74_e_useq u0 P3 n - 1) +
      PowerSeries.X * n74_e_useq u0 P3 (n + 1)

/-- `u_{−κ} = a_κu₀ + b_κu₋₁ + c_κ` (v147, notation). -/
lemma n74_e_useq_eq (u0 P3 : ℤ⟦X⟧) : ∀ n, n74_e_useq u0 P3 n = (n74_e_c n : ℤ⟦X⟧) +
    u0 * (n74_e_ua n : ℤ⟦X⟧) + -(PowerSeries.X * P3) * (n74_e_ub n : ℤ⟦X⟧)
  | 0 => by simp [n74_e_useq, n74_e_c, n74_e_ua, n74_e_ub, n74_e_seq]
  | 1 => by simp [n74_e_useq, n74_e_c, n74_e_ua, n74_e_ub, n74_e_seq]
  | n + 2 => by
    rw [n74_e_useq, n74_e_useq_eq u0 P3 n, n74_e_useq_eq u0 P3 (n + 1)]
    simp only [n74_e_c, n74_e_ua, n74_e_ub, n74_e_seq, Polynomial.coe_add, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_neg, Polynomial.coe_one,
      Polynomial.coe_zero]
    ring

/-- `û_r = ĉ_r + u₀·â_r + u₋₁·b̂_r` at the level of `y_r = Q^{⌊r/2⌋}x̂_r`. -/
lemma n74_e_yS_useq (u0 P3 : ℤ⟦X⟧) (r : ℕ) : n74_e_yS (n74_e_useq u0 P3) r =
    (n74_e_y n74_e_c r : ℤ⟦X⟧) + u0 * (n74_e_y n74_e_ua r : ℤ⟦X⟧) +
      -(PowerSeries.X * P3) * (n74_e_y n74_e_ub r : ℤ⟦X⟧) := by
  rw [← n74_e_yS_lin]
  congr 1
  funext κ
  exact n74_e_useq_eq u0 P3 κ

lemma n74_e_dvd_ua (n : ℕ) : X ^ (n / 2) ∣ n74_e_ua n := n74_e_dvd_seq _ _ _ n

lemma n74_e_dvd_ub (n : ℕ) : X ^ (n / 2) ∣ n74_e_ub n := n74_e_dvd_seq _ _ _ n

/-- `û_r = ĉ_r + u₀·â_r + u₋₁·b̂_r`. -/
theorem n74_e_dualS_useq (u0 P3 : ℤ⟦X⟧) (r : ℕ) : n74_e_dualS (n74_e_useq u0 P3) r =
    (n74_e_dual n74_e_c r : ℤ⟦X⟧) + u0 * (n74_e_dual n74_e_ua r : ℤ⟦X⟧) +
      -(PowerSeries.X * P3) * (n74_e_dual n74_e_ub r : ℤ⟦X⟧) := by
  have hX : ∀ (x : ℕ → ℤ[X]), (∀ n, X ^ (n / 2) ∣ x n) →
      (n74_e_y x r : ℤ⟦X⟧) = PowerSeries.X ^ (r / 2) * (n74_e_dual x r : ℤ⟦X⟧) := fun x hx ↦ by
    rw [← n74_e_X_pow_mul_dual hx, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
  ext i
  rw [n74_e_dualS, PowerSeries.coeff_mk, n74_e_yS_useq, hX _ n74_e_dvd_c, hX _ n74_e_dvd_ua,
    hX _ n74_e_dvd_ub, mul_left_comm u0, mul_left_comm (-(PowerSeries.X * P3)), ← mul_add,
    ← mul_add, PowerSeries.coeff_X_pow_mul]

/-- The defining relation of `û_r`: `u_{−κ} = Q^{⌊κ/2⌋}·Σ_m û_{κ−2m}[κ; m]`. -/
theorem n74_e_dualS_useq_spec (u0 P3 : ℤ⟦X⟧) (κ : ℕ) : n74_e_useq u0 P3 κ =
    PowerSeries.X ^ (κ / 2) * ∑ m ∈ range (κ / 2 + 1),
      n74_e_dualS (n74_e_useq u0 P3) (κ - 2 * m) * ((qChoose X κ m : ℤ[X]) : ℤ⟦X⟧) := by
  have hc := congrArg (fun p : ℤ[X] ↦ (p : ℤ⟦X⟧)) (n74_e_dual_spec n74_e_dvd_c κ)
  have ha := congrArg (fun p : ℤ[X] ↦ (p : ℤ⟦X⟧)) (n74_e_dual_spec n74_e_dvd_ua κ)
  have hb := congrArg (fun p : ℤ[X] ↦ (p : ℤ⟦X⟧)) (n74_e_dual_spec n74_e_dvd_ub κ)
  simp only [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, map_mul] at hc ha hb
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_pow,
    Polynomial.coe_X] at hc ha hb
  rw [n74_e_useq_eq, hc, ha, hb]
  simp only [n74_e_dualS_useq, add_mul, sum_add_distrib, mul_add, mul_sum]
  congr 1
  · congr 1
    refine sum_congr rfl fun m _ ↦ ?_
    ring
  · refine sum_congr rfl fun m _ ↦ ?_
    ring

/-! ### The certificate: `â_r`, `b̂_r` vanish to high order for `12 ≤ r ≤ 40` -/

/-- `y_n` of `a` (`x1 = 0`) or `b` (`x1 = 1`), `n ≤ 40` (as `y₄₀, …, y₀`), at `Q = 2^{170}`
modulo `2^{170·180}`. -/
def n74_e_histU (x1 : ℕ) : List ℕ :=
  (n74_e_st 170 (2 ^ (170 * 180)) (fun _ _ ↦ 0) (1 - x1) x1 41).2.1

/-- The order `⌈r/2⌉ − 1 + b_r(J_max + 1) + ⌊r/2⌋` below which `y_r(a)` must vanish. -/
def n74_e_NU (r : ℕ) : ℕ := (r + 1) / 2 - 1 + n74_e_b r (n74_e_Jm r + 1) + r / 2

/-- One case: `y_r` vanishes at `2^{170}` modulo `2^{170·(N − off)}`. -/
def n74_e_caseU (hist : List ℕ) (off r : ℕ) : Bool :=
  decide (n74_e_NU r ≤ 180) &&
  ((((hist.getD (40 - r) 0 : ℕ) : ℤ) - 2 ^ (170 * 0) * 0) % 2 ^ (170 * (n74_e_NU r - off)) == 0)

/-- The 29 cases `12 ≤ r ≤ 40` for `a` (offset 0) and for `b` (offset 1). -/
def n74_e_checkU : Bool := (List.range' 12 29).all fun r ↦
  n74_e_caseU (n74_e_histU 0) 0 r && n74_e_caseU (n74_e_histU 1) 1 r

set_option maxRecDepth 100000 in
theorem n74_e_checkU_true : n74_e_checkU = true := by decide +kernel

set_option exponentiation.threshold 600 in
lemma n74_e_histU_spec (x1 : ℕ) (r : ℕ) (hr : r ≤ 40) :
    (((n74_e_histU x1).getD (40 - r) 0 : ℕ) : ℤ) ≡ (n74_e_y (n74_e_seq (fun _ ↦ 0)
      (C ((1 - x1 : ℕ) : ℤ)) (C (x1 : ℤ))) r).eval (2 ^ 170) [ZMOD (2 : ℤ) ^ (170 * 180)] := by
  have := (n74_e_st_spec 170 (2 ^ (170 * 180)) (Nat.pos_of_ne_zero (by positivity))
    (fun _ ↦ 0) (C ((1 - x1 : ℕ) : ℤ)) (C (x1 : ℤ)) (fun _ _ ↦ 0) (1 - x1) x1
    (by rw [eval_C]) (by rw [eval_C]) (fun n row _ ↦ by simp only [Nat.cast_zero, eval_zero]; rfl)
    41).2.2.1 (40 - r) (by omega)
  rw [show 41 - 1 - (40 - r) = r by omega] at this
  rwa [Nat.cast_pow, Nat.cast_ofNat] at this

lemma n74_e_ua_eq : n74_e_ua = n74_e_seq (fun _ ↦ 0) (C ((1 - 0 : ℕ) : ℤ)) (C ((0 : ℕ) : ℤ)) := by
  simp [n74_e_ua]

lemma n74_e_ub_eq : n74_e_ub = n74_e_seq (fun _ ↦ 0) (C ((1 - 1 : ℕ) : ℤ)) (C ((1 : ℕ) : ℤ)) := by
  simp [n74_e_ub]

set_option exponentiation.threshold 600 in
/-- `y_r(a)` vanishes below `N_r` and `y_r(b)` below `N_r − 1`, `12 ≤ r ≤ 40`. -/
lemma n74_e_y_ab_vanish (r : ℕ) (hr1 : 12 ≤ r) (hr2 : r ≤ 40) :
    X ^ n74_e_NU r ∣ n74_e_y n74_e_ua r ∧ X ^ (n74_e_NU r - 1) ∣ n74_e_y n74_e_ub r := by
  have hc := n74_e_checkU_true
  simp only [n74_e_checkU, List.all_eq_true, List.mem_range'] at hc
  have hcase := hc r ⟨r - 12, by omega, by omega⟩
  simp only [n74_e_caseU, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcase
  obtain ⟨⟨hLa, hma⟩, ⟨-, hmb⟩⟩ := hcase
  have htl : ∀ (x1 : ℕ), x1 ≤ 1 → ∀ L, tl L (n74_e_y (n74_e_seq (fun _ ↦ 0)
      (C ((1 - x1 : ℕ) : ℤ)) (C (x1 : ℤ))) r) ≤ 16 ^ 40 := fun x1 hx L ↦
    (n74_e_tl_y _ 121 (n74_e_tl_seq L (by
        rw [← mul_one (C ((1 - x1 : ℕ) : ℤ)), tl_C_mul, Int.natAbs_natCast]
        exact (Nat.mul_le_mul (show 1 - x1 ≤ 1 by omega) (tl_one L)).trans (by norm_num))
      (by
        rw [← mul_one (C ((x1 : ℕ) : ℤ)), tl_C_mul, Int.natAbs_natCast]
        exact (Nat.mul_le_mul hx (tl_one L)).trans (by norm_num))
      (fun n ↦ by simp)) n74_e_hG r (by omega)).trans (Nat.pow_le_pow_right (by norm_num) hr2)
  have key : ∀ (x1 off : ℕ), x1 ≤ 1 → off ≤ 1 →
      ((((n74_e_histU x1).getD (40 - r) 0 : ℕ) : ℤ) - 2 ^ (170 * 0) * 0) %
        2 ^ (170 * (n74_e_NU r - off)) = 0 → X ^ (n74_e_NU r - off) ∣
        n74_e_y (n74_e_seq (fun _ ↦ 0) (C ((1 - x1 : ℕ) : ℤ)) (C (x1 : ℤ))) r := by
    intro x1 off hx hoff hm
    rw [X_pow_dvd_iff]
    intro d hd
    have := n74_e_decode (B := 170) (L := 180) (L' := n74_e_NU r - off) (k := 0) (by omega)
      _ 0 _ 0 (n74_e_histU_spec x1 r hr2) eval_zero (by
        have := htl x1 hx (n74_e_NU r - off)
        have : 2 * (16 ^ 40 + 0) < 2 ^ 170 := by norm_num
        simp only [tl_zero]
        omega) hm d hd
    simpa using this
  refine ⟨?_, ?_⟩
  · rw [n74_e_ua_eq]; exact key 0 0 (Nat.zero_le _) (Nat.zero_le _) hma
  · rw [n74_e_ub_eq]; exact key 1 1 le_rfl le_rfl hmb

/-- **Observation M32 (b)** (v147): for `12 ≤ r ≤ 40` and `0 ≤ J ≤ ⌊(2r − 7)/10⌋ − 1`,
`û_r ≡ A_r(J)` modulo `Q^{⌈r/2⌉−1+b_r(J+1)}`.

Scope: in `ℤ[[Q]]`; `u_{−κ}` is `n74_e_useq u0 P3 κ` (`u₀ = u0`, `u₋₁ = −Q·P3`, the recursion of
v147) for arbitrary power series `u0`, `P3`, which contains the lattice values `u₀ = −P₁`,
`u₋₁ = −QP₃` of `k = 1`; `û_r` is the dual sequence `n74_e_dualS` (defining relation
`n74_e_dualS_useq_spec`). Kernel-checked for `12 ≤ r ≤ 40` (`n74_e_checkU_true`) on top of (a).

[formalises: v147 Observation M32 (b)] -/
theorem n74_e_observationM32_b (u0 P3 : ℤ⟦X⟧) (r : ℕ) (hr1 : 12 ≤ r) (hr2 : r ≤ 40) (J : ℕ)
    (hJ : J ≤ (2 * r - 7) / 10 - 1) (i : ℕ) (hi : i < (r + 1) / 2 - 1 + n74_e_b r (J + 1)) :
    PowerSeries.coeff i (n74_e_dualS (n74_e_useq u0 P3) r) =
      PowerSeries.coeff i (n74_e_A r J) := by
  have hm : 10 * (n74_e_Jm r + 1) + 7 ≤ 2 * r := by unfold n74_e_Jm; omega
  have hb := n74_e_b_mono (r := r) (j := J + 1) (j' := n74_e_Jm r + 1) (by unfold n74_e_Jm; omega)
    hm
  have hN : i + r / 2 < n74_e_NU r := by unfold n74_e_NU; omega
  obtain ⟨⟨ga, hga⟩, ⟨gb, hgb⟩⟩ := n74_e_y_ab_vanish r hr1 hr2
  have hza : PowerSeries.coeff (i + r / 2) (u0 * (n74_e_y n74_e_ua r : ℤ⟦X⟧)) = 0 := by
    rw [hga, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, mul_left_comm,
      PowerSeries.coeff_X_pow_mul']
    simp only [show ¬ n74_e_NU r ≤ i + r / 2 by omega, ↓reduceIte]
  have hzb : PowerSeries.coeff (i + r / 2) (-(PowerSeries.X * P3) *
      (n74_e_y n74_e_ub r : ℤ⟦X⟧)) = 0 := by
    have e : -(PowerSeries.X * P3) * (n74_e_y n74_e_ub r : ℤ⟦X⟧) =
        PowerSeries.X ^ n74_e_NU r * (-(P3 * (gb : ℤ⟦X⟧))) := by
      rw [hgb, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
      rw [show PowerSeries.X ^ n74_e_NU r = PowerSeries.X * PowerSeries.X ^ (n74_e_NU r - 1) by
        rw [← pow_succ']; congr 1; unfold n74_e_NU; omega]
      ring
    rw [e, PowerSeries.coeff_X_pow_mul']
    simp only [show ¬ n74_e_NU r ≤ i + r / 2 by omega, ↓reduceIte]
  have h := congrArg (PowerSeries.coeff (i + r / 2)) (n74_e_yS_useq u0 P3 r)
  rw [map_add, map_add, hza, hzb, add_zero, add_zero, Polynomial.coeff_coe,
    ← n74_e_coeff_dual n74_e_dvd_c] at h
  rw [n74_e_dualS, PowerSeries.coeff_mk, h, n74_e_observationM32_a r hr1 (by omega) J hJ i hi]

/-- **Observation M32** (v147), all three parts: (a) for `ĉ_r`, `12 ≤ r ≤ 121`, (b) for `û_r`,
`12 ≤ r ≤ 40`, (c) degree and leading coefficient of `ĉ_r` for `r ≡ 0 mod 6`, `6 ≤ r ≤ 120`.

Scope: the conjunction of `n74_e_observationM32_a`, `n74_e_observationM32_b`,
`n74_e_observationM32_c`, with their scopes (`u₀`, `P₃` arbitrary power series in (b)).

[formalises: v147 Observation M32] -/
theorem n74_e_observationM32 :
    (∀ r, 12 ≤ r → r ≤ 121 → ∀ J ≤ (2 * r - 7) / 10 - 1, ∀ i < (r + 1) / 2 - 1 + n74_e_b r (J + 1),
      (n74_e_dual n74_e_c r).coeff i = PowerSeries.coeff i (n74_e_A r J)) ∧
    (∀ (u0 P3 : ℤ⟦X⟧) r, 12 ≤ r → r ≤ 40 → ∀ J ≤ (2 * r - 7) / 10 - 1,
      ∀ i < (r + 1) / 2 - 1 + n74_e_b r (J + 1),
      PowerSeries.coeff i (n74_e_dualS (n74_e_useq u0 P3) r) =
        PowerSeries.coeff i (n74_e_A r J)) ∧
    (∀ r, r % 6 = 0 → 6 ≤ r → r ≤ 120 →
      (n74_e_dual n74_e_c r).natDegree = r / 2 + (r / 3 - 1) * (3 * (r / 3 - 1) + 1) / 2 ∧
      (n74_e_dual n74_e_c r).leadingCoeff = 2 * (-1) ^ (r / 3 - 1 + 1)) :=
  ⟨fun r h1 h2 J hJ i hi ↦ n74_e_observationM32_a r h1 h2 J hJ i hi,
    fun u0 P3 r h1 h2 J hJ i hi ↦ n74_e_observationM32_b u0 P3 r h1 h2 J hJ i hi,
    fun r h6 h1 h2 ↦ n74_e_observationM32_c r h6 h1 h2⟩

end MockTheta.N74
