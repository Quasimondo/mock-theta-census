module

public import MockTheta.N77AB1P401
public import MockTheta.N77AB1P403a
public import MockTheta.N71DT230a
import Mathlib.Tactic

/-!
# v285 Lemma P403 (2), (3) and the whole lemma

(2) The six functions `G^ξ_{−iξ^k}` (`ξ = ω, ω²`, `c³ = i`) are bounded by the bound (★₃)
(`N48.n48_bStar`) with `Re Φ⁽³⁾_i ≤ 0` and `|Im Φ⁽³⁾_i| ≤ V/18` (Lemma P262 (a) of v216), which
give `Re + σ·Im ≤ (V/36)(1 + σ²)`; the functions `G^ω_{iω^k}` are their conjugates. The three
functions `G^{ω²}_{−ω^k}` (`c³ = −1`) have the phase `Φ⁽³⁾_{−1}(x) = Φ_{−1}(3x)/9`, bounded by
Lemma P401 (1). With the identities of Lemma P403 (2) (`MockTheta/N77AB1P403a.lean`) this gives
`|G(−1; ζ₆e^{−τ})| ≤ C·t^{−C}·e^{V/(36t)}` and `|G(−1; ωe^{−τ})| ≤ C·t^{−C}·e^{0.006/t}`.
(3) The proof of Theorem 230 (a) of v217 (`N71.n71_d_T230a`) with `c = −1`: the bound
`|g_{−1}(t − iθ)| ≤ 2t^{−1/2}e^{S(t, 2θ)}` (Lemma P185 (a) depends only on `|c| = 1`) and part (2)
near the roots of the orders 3 and 6.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Finset
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.V215 MockTheta.V216 MockTheta.V224 MockTheta.N44 MockTheta.N48
  MockTheta.N71 V210

/-! ### The bounds at the orders 6 and 3 -/

/-- `|G^ξ_{−iξ^k}(τ)| ≤ C·t^{−C}·e^{V/(36t)}` for `|σ| ≤ λ`, `ξ` a primitive cube root of `1`. -/
lemma n77_ab1_b6 {ξ : ℂ} (hP : n48_Prim 3 ξ) (hξ : ξ ^ 3 = 1) (hξn : ‖ξ‖ = 1) :
    ∃ t₀ C : ℝ, 0 < t₀ ∧ t₀ ≤ 1 / 2 ∧ 0 ≤ C ∧ ∀ k : ℕ, ∀ t σ : ℝ, 0 < t → t ≤ t₀ →
    |σ| ≤ √15 →
    ‖Gx ξ (-I * ξ ^ k) (n44_tau t σ)‖ ≤ C * t ^ (-C) * Real.exp (Vcl / (36 * t)) := by
  obtain ⟨t₀, C, p, ht₀, ht₀2, hC, hS⟩ := n48_bStar (N := 3) three_pos hP hξ
    (κ := 3 / 128) (K := 1 / 8) (by norm_num)
  refine ⟨t₀, max C p, ht₀, ht₀2, hC.trans (le_max_left _ _), fun k t σ ht htt hσ ↦ ?_⟩
  have hσ2 := n48_bsigma hσ
  have hV := Vcl_ge
  have hV2 := Vcl_le
  have hsq := sqrt15_le
  have hp := Real.pi_lt_d4
  obtain ⟨hre, -, hIm, -⟩ := n48_P262a
  rw [show Vcl / (36 * t) = Vcl / 36 / t by ring]
  refine (hS _ t σ (Vcl / 36) (n48_bc_norm hξn k) ht htt hσ fun x ↦ ?_).trans
    (n48_bConv ht (by linarith) hC (le_max_left _ _) (le_max_right _ _) (by positivity))
  rw [n48_bc_cube hξ k, n48_bre_div _ ht]
  have hl := abs_le.1 (hIm x).2
  have hr := hre x
  have hσa := abs_le.1 hσ
  have hsi : σ * (n48_Phi 3 I x).im ≤ |σ| * (Vcl / 18) :=
    (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hIm x).2 (abs_nonneg _))
  have hX : (n48_Phi 3 I x).re + σ * (n48_Phi 3 I x).im ≤ -(3 / 16) * x ^ 2 + 1 := by
    have e1 : -(3 / 8) * (x + π / 18) ^ 2 ≤ -(3 / 16) * x ^ 2 + (3 / 8) * (π / 18) ^ 2 := by
      nlinarith [sq_nonneg (x + 2 * (π / 18))]
    have e3 : |σ| * (Vcl / 18) ≤ 0.5 := by
      have : |σ| ≤ 3.873 := hσ.trans hsq
      nlinarith [abs_nonneg σ]
    have e4 : (3 / 8) * (π / 18) ^ 2 ≤ 0.1 := by nlinarith [Real.pi_pos]
    linarith
  have hE : (n48_Phi 3 I x).re + σ * (n48_Phi 3 I x).im ≤ (1 + σ ^ 2) * (Vcl / 36) := by
    have h0 : (n48_Phi 3 I x).re ≤ 0 := hr.trans (by nlinarith [sq_nonneg (x + π / 18)])
    have h1 : |σ| * (Vcl / 18) ≤ (1 + σ ^ 2) * (Vcl / 36) := by
      rw [← sq_abs σ]; nlinarith [sq_nonneg (|σ| - 1)]
    linarith
  have := n48_bExpo (x := x) (E := Vcl / 36) ht (by linarith) hσ2 (by positivity) hE hX
  linarith

lemma n77_ab1_cube_neg {k : ℕ} : (-om ^ k) ^ 3 = -1 := by
  rw [neg_pow, ← pow_mul, mul_comm k 3, pow_mul, om_cube]; norm_num

lemma n77_ab1_Phi3 (x : ℝ) : n48_Phi 3 (-1) x = n77_ab1_Phim (3 * x) / 9 := by
  unfold n48_Phi n77_ab1_Phim
  push_cast
  rw [show I * 3 * (x : ℂ) = I * (3 * x) by ring]
  ring

/-- `|G^{ω²}_{−ω^k}(τ)| ≤ C·t^{−C}·e^{0.006/t}` for `|σ| ≤ λ`. -/
lemma n77_ab1_b3 : ∃ t₀ C : ℝ, 0 < t₀ ∧ t₀ ≤ 1 / 2 ∧ 0 ≤ C ∧ ∀ k : ℕ, ∀ t σ : ℝ, 0 < t →
    t ≤ t₀ → |σ| ≤ √15 →
    ‖Gx (om ^ 2) (-om ^ k) (n44_tau t σ)‖ ≤ C * t ^ (-C) * Real.exp (0.006 / t) := by
  obtain ⟨t₀, C, p, ht₀, ht₀2, hC, hS⟩ := n48_bStar (N := 3) three_pos n48_prim_om2
    n48_bom2_cube (κ := 1 / 16) (K := 1 / 8) (by norm_num)
  refine ⟨t₀, max C p, ht₀, ht₀2, hC.trans (le_max_left _ _), fun k t σ ht htt hσ ↦ ?_⟩
  have hσ2 := n48_bsigma hσ
  have hV := n71_c_V_bounds
  have hsq := sqrt15_le
  have hp := Real.pi_lt_d4
  have hn : ‖-om ^ k‖ = 1 := by rw [norm_neg, norm_om_pow]
  have hmono : Real.exp ((0.053 / 9) / t) ≤ Real.exp (0.006 / t) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by norm_num) ht.le)
  refine (hS _ t σ (0.053 / 9) hn ht htt hσ fun x ↦ ?_).trans
    ((n48_bConv ht (by linarith) hC (le_max_left _ _) (le_max_right _ _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hmono (by
        have := Real.rpow_nonneg ht.le (-max C ↑p); positivity)))
  rw [n77_ab1_cube_neg, n48_bre_div _ ht, n77_ab1_Phi3]
  rw [Complex.div_ofNat_re, Complex.div_ofNat_im]
  obtain ⟨hre, him⟩ := n77_ab1_Phim_re_im (3 * x)
  have hCc := Cc2_le (3 * x + π)
  have hCV := n77_ab1_abs_Cl2_le_V (3 * x + π)
  have hP := n77_ab1_P401a.1 (3 * x) σ
  have hK := n77_ab1_P401a.2.1
  have hd : (0 : ℝ) < 1 + σ ^ 2 := by positivity
  rw [div_le_iff₀ hd] at hP
  set X := (n77_ab1_Phim (3 * x)).re / 9 + σ * ((n77_ab1_Phim (3 * x)).im / 9)
  have hE : X ≤ (1 + σ ^ 2) * (0.053 / 9) := by simp only [X]; nlinarith
  have hsi : σ * (n77_ab1_Phim (3 * x)).im ≤ |σ| * (Vcl / 2) :=
    (le_abs_self _).trans (by
      rw [abs_mul, him, abs_div, abs_two]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
  have hX : X ≤ -(1 / 2) * x ^ 2 + 1 := by
    have e3 : |σ| * (Vcl / 2) ≤ 2 := by
      have : |σ| ≤ 3.873 := hσ.trans hsq
      nlinarith [abs_nonneg σ]
    have hp2 : π ^ 2 ≤ 9.87 := by nlinarith [Real.pi_pos]
    have e5 : (-(3 * x) ^ 2 / 2 + Cc2 (3 * x + π) / 2) / 9 =
        -(1 / 2) * x ^ 2 + Cc2 (3 * x + π) / 18 := by ring
    simp only [X]; rw [hre, e5]; nlinarith
  have := n48_bExpo (x := x) (E := 0.053 / 9) ht (by linarith) hσ2 (by norm_num) hE hX
  have e : X / (t * (1 + σ ^ 2)) = ((n77_ab1_Phim (3 * x)).re / 9 +
      σ * ((n77_ab1_Phim (3 * x)).im / 9)) / (t * (1 + σ ^ 2)) := rfl
  linarith

/-! ### Lemma P403 (2) -/

lemma n77_ab1_sum3 {a G : Fin 3 → ℂ} {B : ℝ} (ha : ∀ k, ‖a k‖ ≤ 1) (hG : ∀ k, ‖G k‖ ≤ B) :
    ‖∑ k, a k * G k‖ ≤ 3 * B := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k, ‖a k * G k‖ ≤ ∑ _k : Fin 3, B := Finset.sum_le_sum fun k _ ↦ by
        rw [norm_mul]
        have := (norm_nonneg _).trans (hG k)
        nlinarith [ha k, hG k, norm_nonneg (a k), norm_nonneg (G k)]
    _ = 3 * B := by simp

lemma n77_ab1_n3 {x : ℂ} (hx : ‖x‖ = 1) (a b : ℕ) (h : a + b = 3) :
    ‖((a : ℂ) + b * x) / 3‖ ≤ 1 := by
  rw [norm_div, RCLike.norm_ofNat, div_le_one (by norm_num)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, hx, mul_one, Complex.norm_natCast, Complex.norm_natCast]
  exact_mod_cast h.le

lemma n77_ab1_a6_le (k : Fin 3) : ‖a6 k‖ ≤ 1 := by
  have h2 : ‖om ^ 2‖ = 1 := norm_om_pow 2
  fin_cases k
  · have := n77_ab1_n3 h2 2 1 rfl; simpa [a6] using this
  · have := n77_ab1_n3 norm_om 1 2 rfl; simpa [a6] using this
  · have := n77_ab1_n3 h2 2 1 rfl; simpa [a6] using this

lemma n77_ab1_a3_le (k : Fin 3) : ‖a3 k‖ ≤ 1 := by
  have h2 : ‖om ^ 2‖ = 1 := norm_om_pow 2
  fin_cases k
  · have := n77_ab1_n3 norm_om 2 1 rfl; simpa [a3] using this
  · have := n77_ab1_n3 norm_om 2 1 rfl; simpa [a3] using this
  · have := n77_ab1_n3 h2 1 2 rfl; simpa [a3] using this

lemma n77_ab1_half_le (s : ℂ) (hs : ‖s‖ = 1) : ‖(1 + s) / 2‖ ≤ 1 := by
  rw [norm_div, RCLike.norm_ofNat, div_le_one (by norm_num)]
  exact (norm_add_le _ _).trans (by rw [norm_one, hs]; norm_num)

lemma n77_ab1_conj_om2 : starRingEnd ℂ (om ^ 2) = om := by
  rw [map_pow, n44_conj_om, ← pow_mul]
  rw [show 2 * 2 = 3 + 1 from rfl, pow_succ, om_cube, one_mul]

/-- `G^ω_{iω^k}(τ) = conj G^{ω²}_{−i(ω²)^k}(τ̄)`. -/
lemma n77_ab1_conj6 (k : ℕ) (t σ : ℝ) :
    Gx om (I * om ^ k) (n44_tau t σ) =
      starRingEnd ℂ (Gx (om ^ 2) (-I * (om ^ 2) ^ k) (n44_tau t (-σ))) := by
  have h := (lemmaP261_d (om ^ 2) (-I * (om ^ 2) ^ k) (n44_tau t (-σ)) 0).1
  rw [n77_ab1_conj_om2, map_mul, map_neg, Complex.conj_I, map_pow, n77_ab1_conj_om2,
    n44_conj_tau, neg_neg, neg_neg] at h
  exact h

lemma n77_ab1_mono6 {t D e : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hD : 0 ≤ D) :
    6 * (D * t ^ (-D) * Real.exp e) ≤ (6 * D) * t ^ (-(6 * D)) * Real.exp e := by
  have h1 : t ^ (-D) ≤ t ^ (-(6 * D)) := Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
  have : D * t ^ (-D) * Real.exp e ≤ D * t ^ (-(6 * D)) * Real.exp e := by gcongr
  linarith

/-- The bounds of Lemma P403 (2): `|G(−1; ζe^{−τ})| ≤ C·t^{−C}·e^{V/(36t)}` for `ζ = e^{±iπ/3}`
and `≤ C·t^{−C}·e^{0.006/t}` for `ζ = ω, ω²`, `|σ| ≤ λ`. -/
theorem n77_ab1_P403b_bounds : ∃ t₀ C : ℝ, 0 < t₀ ∧ t₀ ≤ 1 / 2 ∧ 0 ≤ C ∧
    ∀ t σ : ℝ, 0 < t → t ≤ t₀ → |σ| ≤ √15 →
      ‖Gs (-1) (n44_z6 * cexp (-n44_tau t σ))‖ ≤ C * t ^ (-C) * Real.exp (Vcl / (36 * t)) ∧
      ‖Gs (-1) (starRingEnd ℂ n44_z6 * cexp (-n44_tau t σ))‖ ≤
        C * t ^ (-C) * Real.exp (Vcl / (36 * t)) ∧
      ‖Gs (-1) (om * cexp (-n44_tau t σ))‖ ≤ C * t ^ (-C) * Real.exp (0.006 / t) ∧
      ‖Gs (-1) (om ^ 2 * cexp (-n44_tau t σ))‖ ≤ C * t ^ (-C) * Real.exp (0.006 / t) := by
  obtain ⟨t₁, C₁, ht₁, ht₁2, hC₁, h1⟩ := n77_ab1_b6 n48_prim_om om_cube norm_om
  obtain ⟨t₂, C₂, ht₂, ht₂2, hC₂, h2⟩ := n77_ab1_b6 n48_prim_om2 n48_bom2_cube n48_bnorm_om2
  obtain ⟨t₃, C₃, ht₃, ht₃2, hC₃, h3⟩ := n77_ab1_b3
  set D := C₁ + C₂ + C₃
  have hD : 0 ≤ D := by positivity
  refine ⟨min (min t₁ t₂) t₃, 6 * D, lt_min (lt_min ht₁ ht₂) ht₃,
    (min_le_right _ _).trans ht₃2, by positivity, fun t σ ht htt hσ ↦ ?_⟩
  have htt₁ : t ≤ t₁ := htt.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htt₂ : t ≤ t₂ := htt.trans ((min_le_left _ _).trans (min_le_right _ _))
  have htt₃ : t ≤ t₃ := htt.trans (min_le_right _ _)
  have ht1 : t ≤ 1 := by linarith
  have hτ : 0 < (n44_tau t σ).re := by rw [n44_tau_re]; exact ht
  have hσ' : |(-σ)| ≤ √15 := by rwa [abs_neg]
  have mono : ∀ (C e : ℝ), |C| ≤ D → C * t ^ (-C) * Real.exp e ≤ D * t ^ (-D) * Real.exp e :=
    fun C e h ↦ n77_ab1_exp_mono ht ht1 h
  have hC1 : |C₁| ≤ D := by rw [abs_of_nonneg hC₁]; simp only [D]; linarith
  have hC2 : |C₂| ≤ D := by rw [abs_of_nonneg hC₂]; simp only [D]; linarith
  have hC3 : |C₃| ≤ D := by rw [abs_of_nonneg hC₃]; simp only [D]; linarith
  -- the order 6 at `σ`
  have b6 : ∀ s : ℝ, |s| ≤ √15 →
      ‖Gs (-1) (cexp (π * I / 3) * cexp (-n44_tau t s))‖ ≤
        6 * D * t ^ (-(6 * D)) * Real.exp (Vcl / (36 * t)) := fun s hs ↦ by
    have hτs : 0 < (n44_tau t s).re := by rw [n44_tau_re]; exact ht
    have hs' : |(-s)| ≤ √15 := by rwa [abs_neg]
    rw [n77_ab1_id_6 hτs]
    have hA : ‖∑ k : Fin 3, a6 k * Gx om (-I * om ^ (k : ℕ)) (n44_tau t s)‖ ≤
        3 * (D * t ^ (-D) * Real.exp (Vcl / (36 * t))) :=
      n77_ab1_sum3 n77_ab1_a6_le fun k ↦ (h1 k t s ht htt₁ hs).trans (mono _ _ hC1)
    have hB : ‖∑ k : Fin 3, a6 k * Gx om (I * om ^ (k : ℕ)) (n44_tau t s)‖ ≤
        3 * (D * t ^ (-D) * Real.exp (Vcl / (36 * t))) :=
      n77_ab1_sum3 n77_ab1_a6_le fun k ↦ by
        rw [n77_ab1_conj6, Complex.norm_conj]
        exact (h2 k t (-s) ht htt₂ hs').trans (mono _ _ hC2)
    have hp : ‖(1 + I) / 2‖ ≤ 1 := n77_ab1_half_le I Complex.norm_I
    have hm : ‖(1 - I) / 2‖ ≤ 1 := by
      rw [sub_eq_add_neg]; exact n77_ab1_half_le (-I) (by rw [norm_neg, Complex.norm_I])
    have hX : 0 ≤ D * t ^ (-D) * Real.exp (Vcl / (36 * t)) := by
      have := Real.rpow_nonneg ht.le (-D); positivity
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have e1 : ‖(1 + I) / 2‖ * ‖∑ k : Fin 3, a6 k * Gx om (-I * om ^ (k : ℕ)) (n44_tau t s)‖ ≤
        3 * (D * t ^ (-D) * Real.exp (Vcl / (36 * t))) := by
      nlinarith [norm_nonneg ((1 + I) / 2),
        norm_nonneg (∑ k : Fin 3, a6 k * Gx om (-I * om ^ (k : ℕ)) (n44_tau t s))]
    have e2 : ‖(1 - I) / 2‖ * ‖∑ k : Fin 3, a6 k * Gx om (I * om ^ (k : ℕ)) (n44_tau t s)‖ ≤
        3 * (D * t ^ (-D) * Real.exp (Vcl / (36 * t))) := by
      nlinarith [norm_nonneg ((1 - I) / 2),
        norm_nonneg (∑ k : Fin 3, a6 k * Gx om (I * om ^ (k : ℕ)) (n44_tau t s))]
    have := n77_ab1_mono6 (e := Vcl / (36 * t)) ht ht1 hD
    linarith
  have b3 : ∀ s : ℝ, |s| ≤ √15 → ‖Gs (-1) (om * cexp (-n44_tau t s))‖ ≤
      6 * D * t ^ (-(6 * D)) * Real.exp (0.006 / t) := fun s hs ↦ by
    have hτs : 0 < (n44_tau t s).re := by rw [n44_tau_re]; exact ht
    rw [n77_ab1_id_3 hτs]
    have hA := n77_ab1_sum3 (a := a3) (G := fun k ↦ Gx (om ^ 2) (-om ^ (k : ℕ)) (n44_tau t s))
      n77_ab1_a3_le fun k ↦ (h3 k t s ht htt₃ hs).trans (mono _ _ hC3)
    have hX : 0 ≤ D * t ^ (-D) * Real.exp (0.006 / t) := by
      have := Real.rpow_nonneg ht.le (-D); positivity
    have := n77_ab1_mono6 (e := 0.006 / t) ht ht1 hD
    linarith
  have hz6 : n44_z6 = cexp (π * I / 3) := rfl
  have hcj : ∀ (ζ : ℂ) (s : ℝ), Gs (-1) (starRingEnd ℂ ζ * cexp (-n44_tau t s)) =
      starRingEnd ℂ (Gs (-1) (ζ * cexp (-n44_tau t (-s)))) := fun ζ s ↦ by
    rw [← n77_ab1_Gs_conj _ _ (by simp), map_mul, ← Complex.exp_conj, map_neg, n44_conj_tau,
      neg_neg]
  refine ⟨by rw [hz6]; exact b6 σ hσ, ?_, b3 σ hσ, ?_⟩
  · rw [hcj, Complex.norm_conj, hz6]; exact b6 (-σ) hσ'
  · rw [← n44_conj_om, hcj, Complex.norm_conj]; exact b3 (-σ) hσ'

/-- **Lemma P403 (2)** of v285 (near the orders 3 and 6).

Scope: `G(−1; q) = V224.Gs (−1) q`, `G^ξ_c = V215.Gx ξ c`, `ω = om`, `ζ₆ = e^{iπ/3}` (`n44_z6`),
`a_k = a3 k`, `a′_k = a6 k` of v216 Lemma P261, `τ = t(1 + iσ)` (`n44_tau`), `λ = √15`,
`V = Cl₂(π/3)` (`Vcl`); the identities for `Re τ > 0`, the bounds with one pair `t₀, C` and the
power `t^{−C}`, also at `ζ̄₆` and `ω̄ = ω²` (the parenthesis of the text).
[formalises: v285 Lemma P403 (2)] -/
theorem n77_ab1_P403b :
    (∀ τ : ℂ, 0 < τ.re → Gs (-1) (n44_z6 * cexp (-τ)) =
      (1 + I) / 2 * ∑ k : Fin 3, a6 k * Gx om (-I * om ^ (k : ℕ)) τ +
        (1 - I) / 2 * ∑ k : Fin 3, a6 k * Gx om (I * om ^ (k : ℕ)) τ) ∧
    (∀ τ : ℂ, 0 < τ.re →
      Gs (-1) (om * cexp (-τ)) = ∑ k : Fin 3, a3 k * Gx (om ^ 2) (-om ^ (k : ℕ)) τ) ∧
    ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ → |σ| ≤ √15 →
      ‖Gs (-1) (n44_z6 * cexp (-n44_tau t σ))‖ ≤ C * t ^ (-C) * Real.exp (Vcl / (36 * t)) ∧
      ‖Gs (-1) (starRingEnd ℂ n44_z6 * cexp (-n44_tau t σ))‖ ≤
        C * t ^ (-C) * Real.exp (Vcl / (36 * t)) ∧
      ‖Gs (-1) (om * cexp (-n44_tau t σ))‖ ≤ C * t ^ (-C) * Real.exp (0.006 / t) ∧
      ‖Gs (-1) (om ^ 2 * cexp (-n44_tau t σ))‖ ≤ C * t ^ (-C) * Real.exp (0.006 / t) := by
  obtain ⟨t₀, C, ht₀, -, -, h⟩ := n77_ab1_P403b_bounds
  exact ⟨fun τ hτ ↦ n77_ab1_id_6 hτ, fun τ hτ ↦ n77_ab1_id_3 hτ, t₀, C, ht₀, h⟩

/-! ### Lemma P403 (3) -/

lemma n77_ab1_Gs_eq_gc {τ : ℂ} (hτ : 0 < τ.re) : Gs (-1) (cexp (-τ)) = gc (-1) τ := by
  have h := n77_ab1_Gs_split (ι := Unit) (s := -1) (ζ := 1) (τ := τ) (by simp) hτ (fun _ ↦ 1)
    (fun _ ↦ -1) (fun _ ↦ by simp) (fun m ↦ by simp)
  simpa [Gx_one] using h

lemma n77_ab1_near3 : ∃ t₁ D : ℝ, 0 < t₁ ∧ 0 < D ∧ ∀ (t θ : ℝ) (h : ℤ), 0 < t → t ≤ t₁ →
    ¬ (3 : ℤ) ∣ h → |θ - π * h / 3| ≤ √15 * t →
    ‖gc (-1) ((t : ℂ) - θ * I)‖ ≤ D * t ^ (-D) * Real.exp (π ^ 2 / (180 * t)) := by
  obtain ⟨t₀, C, ht₀, ht₀2, hC, hb⟩ := n77_ab1_P403b_bounds
  refine ⟨t₀, C + 1, ht₀, by positivity, fun t θ h ht htt h3 hθ ↦ ?_⟩
  have ht1 : t ≤ 1 := by linarith
  set σ : ℝ := (π * h / 3 - θ) / t
  have hσ : |σ| ≤ √15 := by
    simp only [σ]; rw [abs_div, abs_of_pos ht, div_le_iff₀ ht, abs_sub_comm]; exact hθ
  have hq : cexp (-((t : ℂ) - θ * I)) = cexp (π * h * I / 3) * cexp (-n44_tau t σ) := by
    rw [← Complex.exp_add]; congr 1
    simp only [n44_tau, σ]
    have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    push_cast; field_simp; ring
  rw [← n77_ab1_Gs_eq_gc (by simpa using ht), hq]
  obtain ⟨b1, b2, b3, b4⟩ := hb t σ ht htt hσ
  have hmono : ∀ e : ℝ, C * t ^ (-C) * Real.exp e ≤ (C + 1) * t ^ (-(C + 1)) *
      Real.exp e := fun e ↦ n77_ab1_exp_mono ht ht1 (by rw [abs_of_nonneg hC]; linarith)
  have hX : 0 ≤ (C + 1) * t ^ (-(C + 1)) := by
    have := Real.rpow_nonneg ht.le (-(C + 1)); positivity
  have hV : Real.exp (Vcl / (36 * t)) ≤ Real.exp (π ^ 2 / (180 * t)) := by
    refine Real.exp_le_exp.2 ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := Vcl_le
    have h2 := Real.pi_gt_d2
    have h5 : 5 * Vcl ≤ π ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h5 (by positivity : (0 : ℝ) ≤ 36 * t)]
  have h6 : Real.exp (0.006 / t) ≤ Real.exp (π ^ 2 / (180 * t)) := by
    refine Real.exp_le_exp.2 ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 1.08 ≤ π ^ 2 := by nlinarith [Real.pi_gt_d2]
    nlinarith [mul_le_mul_of_nonneg_right this ht.le]
  rcases n71_d_root6 h3 with e | e | e | e <;> rw [e]
  · exact b1.trans ((hmono _).trans (mul_le_mul_of_nonneg_left hV hX))
  · exact b3.trans ((hmono _).trans (mul_le_mul_of_nonneg_left h6 hX))
  · exact b4.trans ((hmono _).trans (mul_le_mul_of_nonneg_left h6 hX))
  · exact b2.trans ((hmono _).trans (mul_le_mul_of_nonneg_left hV hX))

/-- The bound of the proof of Lemma P186 (c) of v189 for every `|θ| ≤ π`:
`|g_{−1}(t − iθ)| ≤ 2t^{−1/2}·e^{S(t, 2θ)}`. -/
theorem n77_ab1_gcm_le_Smaj {t θ : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) (hθπ : |θ| ≤ π) :
    ‖gc (-1) ((t : ℂ) - θ * I)‖ ≤ 2 * (√t)⁻¹ * Real.exp (Smaj t (2 * θ)) := by
  set τ : ℂ := (t : ℂ) - θ * I with hτdef
  have hre : τ.re = t := by simp [τ]
  have him : τ.im = -θ := by simp [τ]
  have hτ : 0 < τ.re := by rw [hre]; exact ht
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ; simp at hτ
  set S := Smaj t (2 * θ)
  set T := ‖τ‖
  have hT0 : 0 < T := norm_pos_iff.2 hτ0
  have hT2 : T ^ 2 = t ^ 2 + θ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
  set b := t / (2 * T ^ 2)
  have hb : 0 < b := by positivity
  have hint : ∀ u : ℝ, ‖cexp (-(u : ℂ) ^ 2 / (2 * τ)) *
      (∏' k : ℕ, (1 - (-1) * cexp (-τ / 2 + I * u) * cexp (-2 * τ) ^ k))⁻¹‖ ≤
      Real.exp S * Real.exp (-b * u ^ 2) := by
    intro u
    set z := (-1) * cexp (-τ / 2 + I * u)
    set Q := cexp (-2 * τ)
    have hzn : ‖z‖ = Real.exp (-(t / 2)) := by
      simp only [z, norm_mul, norm_neg, norm_one, one_mul, Complex.norm_exp]
      congr 1; simp [hre]; ring
    have hz : ‖z‖ < 1 := by
      rw [hzn, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
    have hQe : Q = cexp (-2 * t + (2 * θ : ℝ) * I) := by
      simp only [Q, τ]; congr 1; push_cast; ring
    have hQ : ‖Q‖ < 1 := by
      rw [hQe, Complex.norm_exp, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by simp; linarith)
    obtain ⟨hP, hS⟩ := lemmaP185_a hz hQ
    have hS' := hS t (2 * θ) hzn hQe
    rw [norm_mul, hP.tprod_eq]
    have hpos : 0 < ‖(cexp (-∑' m, lqT z Q m))⁻¹‖ := by
      rw [norm_inv]; exact inv_pos.2 (norm_pos_iff.2 (Complex.exp_ne_zero _))
    have hE : ‖(cexp (-∑' m, lqT z Q m))⁻¹‖ ≤ Real.exp S := by
      rw [← Real.exp_log hpos]; exact Real.exp_le_exp.2 hS'
    have hG : ‖cexp (-(u : ℂ) ^ 2 / (2 * τ))‖ = Real.exp (-b * u ^ 2) := by
      rw [Complex.norm_exp]; congr 1
      have : -(u : ℂ) ^ 2 / (2 * τ) = ((-(u ^ 2) / 2 : ℝ) : ℂ) * τ⁻¹ := by
        push_cast; field_simp
      rw [this, Complex.re_ofReal_mul, Complex.inv_re, Complex.normSq_eq_norm_sq, hre]
      simp only [b, T]; field_simp
    rw [hG, mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le
  have hI : ‖∫ u : ℝ, cexp (-(u : ℂ) ^ 2 / (2 * τ)) *
      (∏' k : ℕ, (1 - (-1) * cexp (-τ / 2 + I * u) * cexp (-2 * τ) ^ k))⁻¹‖ ≤
      Real.exp S * √(π / b) := by
    refine (norm_integral_le_of_norm_le ((integrable_exp_neg_mul_sq hb).const_mul _)
      (Eventually.of_forall hint)).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_gaussian]
  have hroot : ‖(2 * π * τ) ^ (-(1 / 2 : ℂ))‖ * √(π / b) ≤ 2 * (√t)⁻¹ := by
    have h2πτ : (2 * π * τ : ℂ) ≠ 0 := by
      have : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
      exact mul_ne_zero this hτ0
    rw [Complex.norm_cpow_of_ne_zero h2πτ]
    simp only [neg_re, neg_im, div_re, div_im, one_re, one_im]
    have hn : ‖(2 * π * τ : ℂ)‖ = 2 * π * T := by
      rw [norm_mul, norm_mul]; simp [abs_of_pos Real.pi_pos]; rfl
    rw [hn]
    have hsq : (2 * π * T) ^ (-(1 / 2 : ℝ)) = (√(2 * π * T))⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
    norm_num at hsq ⊢
    rw [hsq, ← div_eq_inv_mul, ← Real.sqrt_div' _ (by positivity)]
    have he : π / b / (2 * π * T) = T / t := by
      simp only [b]; field_simp
    rw [he, Real.sqrt_div' _ ht.le, div_eq_mul_inv]
    have hT4 : T ≤ 4 := by
      have : θ ^ 2 ≤ π ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg θ]
      nlinarith [Real.pi_lt_d4, Real.pi_pos]
    have : √T ≤ 2 := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hT4
    exact mul_le_mul_of_nonneg_right this (by positivity)
  rw [(lemmaP184 (c := -1) (by simp) hτ).1, norm_mul]
  calc ‖(2 * π * τ) ^ (-(1 / 2 : ℂ))‖ * ‖∫ u : ℝ, cexp (-(u : ℂ) ^ 2 / (2 * τ)) *
        (∏' k : ℕ, (1 - (-1) * cexp (-τ / 2 + I * u) * cexp (-2 * τ) ^ k))⁻¹‖ ≤
        ‖(2 * π * τ) ^ (-(1 / 2 : ℂ))‖ * (Real.exp S * √(π / b)) :=
      mul_le_mul_of_nonneg_left hI (norm_nonneg _)
    _ = (‖(2 * π * τ) ^ (-(1 / 2 : ℂ))‖ * √(π / b)) * Real.exp S := by ring
    _ ≤ 2 * (√t)⁻¹ * Real.exp S := mul_le_mul_of_nonneg_right hroot (Real.exp_pos _).le


/-- Theorem 230 (a) of v217 with `c = −1` (`N71.n71_d_T230a`, the same proof). -/
theorem n77_ab1_rest : ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ C : ℝ, ∀ t θ : ℝ, 0 < t → t ≤ t₀ →
    (∀ k : ℤ, √224 * t ≤ |θ - 2 * π * k|) → (∀ k : ℤ, √224 * t ≤ |θ - π - 2 * π * k|) →
    (∀ k : ℤ, √15 * t ≤ |θ - π / 2 - π * k|) →
    ‖gc (-1) ((t : ℂ) - θ * I)‖ ≤ Real.exp (π ^ 2 / (180 * t) + C * (√t)⁻¹ * Real.log (1 / t)) := by
  obtain ⟨t₁, D, ht₁, hD, hnear⟩ := n77_ab1_near3
  refine ⟨min t₁ (1 / 4), lt_min ht₁ (by norm_num), 22 + |Real.log D| + D,
    fun t θ ht htt h0 hπ hi ↦ ?_⟩
  have ht4 : t ≤ 1 / 4 := htt.trans (min_le_right _ _)
  have hs := two_le_s ht ht4
  have hL := log_inv_t_ge ht ht4
  have hsL : 0 ≤ (√t)⁻¹ * Real.log (1 / t) := by positivity
  -- reduce `θ` to `[−π, π)`
  set m : ℤ := ⌊(θ + π) / (2 * π)⌋
  set θ' : ℝ := θ - 2 * π * m
  have hm1 := Int.floor_le ((θ + π) / (2 * π))
  have hm2 := Int.lt_floor_add_one ((θ + π) / (2 * π))
  have hπ0 := Real.pi_pos
  have hθ' : |θ'| ≤ π := by
    have a1 : (m : ℝ) * (2 * π) ≤ θ + π := by rwa [le_div_iff₀ (by positivity)] at hm1
    have a2 : θ + π < ((m : ℝ) + 1) * (2 * π) := by rwa [div_lt_iff₀ (by positivity)] at hm2
    rw [abs_le]; constructor <;> simp only [θ'] <;> nlinarith
  have hg : gc (-1) ((t : ℂ) - θ * I) = gc (-1) ((t : ℂ) - θ' * I) := by
    rw [← n71_d_gc_add (-1) ((t : ℂ) - θ' * I) (-m)]; congr 1; simp only [θ']; push_cast; ring
  rw [hg]
  have h0' : ∀ k : ℤ, √224 * t ≤ |θ' - 2 * π * k| := fun k ↦ by
    have := h0 (k + m); simp only [θ']; push_cast at this ⊢; convert this using 2; ring
  have hπ' : ∀ k : ℤ, √224 * t ≤ |θ' - π - 2 * π * k| := fun k ↦ by
    have := hπ (k + m); simp only [θ']; push_cast at this ⊢; convert this using 2; ring
  have hi' : ∀ k : ℤ, √15 * t ≤ |θ' - π / 2 - π * k| := fun k ↦ by
    have := hi (k + 2 * m); simp only [θ']; push_cast at this ⊢; convert this using 2; ring
  rcases n71_d_S_case ht ht4 h0' hπ' hi' with hS | ⟨h, h3, hθh⟩
  · have hb := n77_ab1_gcm_le_Smaj ht ht4 hθ'
    have hpoly := n71_d_poly_le ht ht4 (A := 2) two_pos (k := 1 / 2) (by norm_num)
    rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow] at hpoly
    have hl2 : |Real.log 2| ≤ 1 := by
      rw [abs_of_pos (Real.log_pos one_lt_two)]; linarith [Real.log_two_lt_d9]
    calc _ ≤ 2 * (√t)⁻¹ * Real.exp (Smaj t (2 * θ')) := hb
      _ ≤ Real.exp ((|Real.log 2| + 1 / 2) * (√t)⁻¹ * Real.log (1 / t)) *
          Real.exp (π ^ 2 / (180 * t) + 20 * (√t)⁻¹ * Real.log (1 / t)) := by
        gcongr
      _ = Real.exp (π ^ 2 / (180 * t) + (20 + |Real.log 2| + 1 / 2) *
          ((√t)⁻¹ * Real.log (1 / t))) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have : (20 + |Real.log 2| + 1 / 2) * ((√t)⁻¹ * Real.log (1 / t)) ≤
            (22 + |Real.log D| + D) * ((√t)⁻¹ * Real.log (1 / t)) :=
          mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (Real.log D)]) hsL
        nlinarith
  · have hb := hnear t θ' h ht (htt.trans (min_le_left _ _)) h3 hθh
    have hpoly := n71_d_poly_le ht ht4 hD hD.le
    calc _ ≤ D * t ^ (-D) * Real.exp (π ^ 2 / (180 * t)) := hb
      _ ≤ Real.exp ((|Real.log D| + D) * (√t)⁻¹ * Real.log (1 / t)) *
          Real.exp (π ^ 2 / (180 * t)) := by gcongr
      _ = Real.exp (π ^ 2 / (180 * t) + (|Real.log D| + D) * ((√t)⁻¹ * Real.log (1 / t))) := by
        rw [← Real.exp_add]; ring_nf
      _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have : (|Real.log D| + D) * ((√t)⁻¹ * Real.log (1 / t)) ≤
            (22 + |Real.log D| + D) * ((√t)⁻¹ * Real.log (1 / t)) :=
          mul_le_mul_of_nonneg_right (by linarith) hsL
        nlinarith


/-- **Lemma P403 (3)** of v285 (the rest of the circle).

Scope: `G(−1; q) = V224.Gs (−1) q` at `q = e^{−t+iθ}`, `Λ = √224`, `λ = √15`; the distances are
the hypotheses `Λt ≤ |θ − 2πk|`, `Λt ≤ |θ − π − 2πk|`, `λt ≤ |θ − π/2 − πk|` for all integers
`k`, as in the formalised Theorem 230 (a) of v217; `t^{−1/2}` is `(√t)⁻¹`.
[formalises: v285 Lemma P403 (3)] -/
theorem n77_ab1_P403c : ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ C : ℝ, ∀ t θ : ℝ, 0 < t → t ≤ t₀ →
    (∀ k : ℤ, √224 * t ≤ |θ - 2 * π * k|) → (∀ k : ℤ, √224 * t ≤ |θ - π - 2 * π * k|) →
    (∀ k : ℤ, √15 * t ≤ |θ - π / 2 - π * k|) →
    ‖Gs (-1) (cexp (-(t : ℂ) + θ * I))‖ ≤
      Real.exp (π ^ 2 / (180 * t) + C * (√t)⁻¹ * Real.log (1 / t)) := by
  obtain ⟨t₀, ht₀, C, h⟩ := n77_ab1_rest
  refine ⟨t₀, ht₀, C, fun t θ ht htt h0 hπ hi ↦ ?_⟩
  rw [show -(t : ℂ) + θ * I = -((t : ℂ) - θ * I) by ring, n77_ab1_Gs_eq_gc (by simpa using ht)]
  exact h t θ ht htt h0 hπ hi

/-- **Lemma P403** of v285, whole: the conjunction of parts (1), (2), (3); see their scope lines.
[formalises: v285 Lemma P403] -/
theorem n77_ab1_P403 : type_of% n77_ab1_P403a ∧ type_of% n77_ab1_P403b ∧
    type_of% n77_ab1_P403c :=
  ⟨n77_ab1_P403a, n77_ab1_P403b, n77_ab1_P403c⟩

end MockTheta.N77
