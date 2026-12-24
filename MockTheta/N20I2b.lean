module

public import MockTheta.N20Pair
public import MockTheta.N20I2bLev
import Mathlib.Tactic

/-!
# The identity (I2) of v59 over `ℂ` (Theorem 44 of v61)

For `0 < |t| < 1`, `p = −t`, `Q = t²`, `Π = (p; p²)∞`, with `n_i = ν^{(t)}_i`, `Ψ_i = Ψ^{(t)}_i`
(`n20_nu`, `n20_Psi` at `B = t²`, `s = t`):

* (I2−): `n₀Ψ₁ − n₁Ψ₀ = Π·Σ_k p^{2k²+3k}/((Q; Q)_k(1 − p^{2k+1}))` (`n20_I2_minus`);
* (I2+): `N₀[θ_j]Ψ₁ − N₁[θ_{j+1}]Ψ₀ = Π·Σ_k p^{2k²+3k}θ_k/((Q; Q)_k(1 − p^{2k+1}))`, the right
  side being `−Π·S[θ]/p` (`n20_I2_plus`).

Proof: the identities of `MockTheta.V61` in `ℂ⸨X⸩` (`theorem44_minus`, `theorem44_plus`) are
evaluated at `X = p = −t` with `QSeries.Analytic.LEv` (tools in `MockTheta.N20I2bLev`): each
series is an `X`-adic sum of terms `X^e·(Laurent polynomial)/(X²; X²)_j` without negative powers
and with summable bounds, so it evaluates to the analytic sum (`n20b_lev_nu`, `n20b_lev_Psi`,
`n20b_lev_N0`, `n20b_lev_N1`, `n20b_lev_D`, `n20b_lev_S`); `Π` through Euler's expansion on both
sides (`n20b_lev_Pi`). For (I2+) the formal identity is multiplied by `p`, since `N₁[θ_{j+1}]`
has the term `−2p⁻¹`.
-/

@[expose] public section

namespace MockTheta.N20

open Finset WithZero QSeries.AppellLerch QSeries.Identities QSeries.Analytic MockTheta.N14
  MockTheta.N18 MockTheta.V61 MockTheta.Theorem31
open scoped QTheory LaurentSeries

variable {t : ℂ} {p : ℂ}

/-! ### The values -/

lemma n20b_tri (m : ℕ) : m * (m + 1) = 2 * (m + 1).choose 2 := by
  have h := two_mul_choose_two (m + 1)
  have : m * (m + 1) + (m + 1) = (m + 1) ^ 2 := by ring
  linarith

/-- `α_{n−1}` at `q = t²` is `ψ_{n−1}` at `p = −t`. -/
lemma n20b_alpha_eq (t : ℂ) (n : ℕ) : n14_alpha (t ^ 2) ((n : ℤ) - 1) = n20b_psi (-t) n := by
  rcases n with _ | n
  · simp [n14_alpha, n20b_psi]
  · rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℕ) by push_cast; ring, n14_alpha_nat, n20b_psi]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [zTri_natCast, zpow_neg, zpow_natCast, ← neg_sq t, ← pow_mul, n20b_tri]

lemma n20b_theta_eq (p : ℂ) (j : ℕ) : n14_theta p j = n20b_theta p j := by
  rw [n14_theta_eq, n20b_theta, sub_eq_add_neg, ← mul_neg, ← sum_neg_distrib]
  congr 2
  refine sum_congr rfl fun m _ ↦ ?_
  rw [pow_succ]
  ring

lemma n20b_pow_eq (t : ℂ) (i j : ℕ) :
    (-t) ^ j * (t ^ 2) ^ ((j : ℤ) ^ 2 + (i : ℤ) * j) = (-t) ^ (2 * j ^ 2 + (2 * i + 1) * j) := by
  rw [show (j : ℤ) ^ 2 + (i : ℤ) * j = ((j ^ 2 + i * j : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, ← neg_sq t, ← pow_mul, ← pow_add]
  congr 1
  ring

/-! ### Evaluation of the formal series at `p = −t` -/

lemma n20b_lev_congr {f f' : ℂ⸨X⸩} {v v' : ℂ} {B : ℝ} (h : LEv f p v B) (hf : f = f')
    (hv : v = v') : LEv f' p v' B := hf ▸ hv ▸ h

/-- `N_i[g]` at a complex point, for Laurent-polynomial weights. -/
lemma n20b_lev_NN (hp : ‖p‖ < 1) {i : ℕ} {g : ℕ → ℂ⸨X⸩} {gv : ℕ → ℂ} {d : ℕ → ℕ} {c : ℕ → ℝ}
    {a b : ℝ} {C : ℤ} (hG : Growth i g C) (hg : ∀ j, n20b_LP (g j) p (gv j) (d j) (c j))
    (hE : ∀ j, d j + j ≤ 2 * j ^ 2 + (2 * i + 1) * j) (hc : ∀ j, c j ≤ a * j + b) :
    ∃ B, LEv (NN i g) p
      (∑' j, p ^ (2 * j ^ 2 + (2 * i + 1) * j) * gv j * ((p ^ 2; p ^ 2)_j)⁻¹) B := by
  obtain ⟨C', hC'⟩ := n20b_lev_inv_poch hp
  exact n20b_lev_sum hp (hasSum_NN hG) (fun j ↦ by rw [NNt, div_eq_mul_inv]) hg hE hc hC'

lemma n20b_norm_neg (ht : ‖t‖ < 1) : ‖-t‖ < 1 := by rwa [norm_neg]

/-- The formal `n_i` evaluates at `p = −t` to `ν^{(t)}_i`. -/
lemma n20b_lev_nu (ht : ‖t‖ < 1) (i : ℕ) :
    ∃ B, LEv (nI i : ℂ⸨X⸩) (-t) (n20_nu (t ^ 2) t i) B := by
  obtain ⟨B, h⟩ := n20b_lev_NN (n20b_norm_neg ht) (growth_one i) (fun _ ↦ n20b_LP_one (-t))
    (d := fun _ ↦ 0) (c := fun _ ↦ 1) (a := 0) (b := 1) (fun j ↦ by nlinarith [sq_nonneg j])
    (fun j ↦ by simp)
  refine ⟨B, n20b_lev_congr h rfl ?_⟩
  refine tsum_congr fun j ↦ ?_
  rw [n20b_pow_eq, neg_sq, mul_one, div_eq_mul_inv]

/-- The formal `Ψ_i` (`i ≤ 1`) evaluates at `p = −t` to `Ψ^{(t)}_i`. -/
lemma n20b_lev_Psi (ht0 : t ≠ 0) (ht : ‖t‖ < 1) {i : ℕ} (hi : i ≤ 1) :
    ∃ B, LEv (PsiI i : ℂ⸨X⸩) (-t) (n20_Psi (t ^ 2) t i) B := by
  have hp := n20b_norm_neg ht
  obtain ⟨B, h⟩ := n20b_lev_NN hp (growth_psi i i le_rfl)
    (fun j ↦ n20b_LP_psi (neg_ne_zero.mpr ht0) hp.le (j + i)) (a := 1) (b := i)
    (fun j ↦ by
      interval_cases i
      · have : j * (j - 1) ≤ j * j := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        simp only [add_zero]
        nlinarith
      · simp only [Nat.add_sub_cancel]
        nlinarith)
    (fun j ↦ by push_cast; linarith)
  refine ⟨B, n20b_lev_congr h rfl ?_⟩
  refine tsum_congr fun j ↦ ?_
  rw [show (j : ℤ) + (i : ℤ) - 1 = ((j + i : ℕ) : ℤ) - 1 by push_cast; ring, n20b_alpha_eq,
    n20b_pow_eq, neg_sq, div_eq_mul_inv]

/-- The formal `N₀[θ_j]` evaluates at `p = −t` to `n20_N0 t`. -/
lemma n20b_lev_N0 (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    ∃ B, LEv (NN 0 (thetaJ (K := ℂ))) (-t) (n20_N0 t) B := by
  have hp := n20b_norm_neg ht
  obtain ⟨B, h⟩ := n20b_lev_NN hp (growth_theta 0)
    (fun j ↦ n20b_LP_theta (neg_ne_zero.mpr ht0) hp.le j) (a := 2) (b := 1)
    (fun j ↦ by nlinarith [sq_nonneg j]) (fun j ↦ by linarith)
  refine ⟨B, n20b_lev_congr h rfl ?_⟩
  refine tsum_congr fun j ↦ ?_
  rw [n20b_theta_eq, neg_sq, div_eq_mul_inv]
  ring_nf

/-- `p·N₁[θ_{j+1}]` (formal) evaluates at `p = −t` to `−t·n20_N1 t`. -/
lemma n20b_lev_N1 (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    ∃ B, LEv ((pp : ℂ⸨X⸩) * NN 1 (fun j ↦ thetaJ (K := ℂ) (j + 1))) (-t) (-t * n20_N1 t) B := by
  have hp := n20b_norm_neg ht
  have hG : Growth (K := ℂ) 1 (fun j ↦ thetaJ (j + 1)) 1 := fun j ↦ (v_thetaJ (j + 1)).trans
    (exp_le_exp.mpr (by push_cast; nlinarith))
  obtain ⟨C', hC'⟩ := n20b_lev_inv_poch hp
  obtain ⟨B, h⟩ := n20b_lev_sum hp ((hasSum_NN hG).mul_left (pp : ℂ⸨X⸩))
    (E := fun j ↦ 2 * j ^ 2 + 3 * j + 1) (g := fun j ↦ thetaJ (j + 1))
    (fun j ↦ by rw [NNt, div_eq_mul_inv, pow_succ]; ring)
    (fun j ↦ n20b_LP_theta (neg_ne_zero.mpr ht0) hp.le (j + 1)) (a := 2) (b := 3)
    (fun j ↦ by nlinarith [sq_nonneg j]) (fun j ↦ by push_cast; linarith) hC'
  refine ⟨B, n20b_lev_congr h rfl ?_⟩
  rw [n20_N1, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  rw [n20b_theta_eq, neg_sq, div_eq_mul_inv, pow_succ]
  ring

/-- The formal `Σ_k p^{2k²+3k}/((Q; Q)_k(1 − p^{2k+1}))` evaluates at `p = −t` to `n20_D t`. -/
lemma n20b_lev_D (ht : ‖t‖ < 1) :
    ∃ B, LEv (∑' k : ℕ, (pp : ℂ⸨X⸩) ^ (2 * k ^ 2 + 3 * k) /
      (((pp : ℂ⸨X⸩) ^ 2; pp ^ 2)_k * (1 - pp ^ (2 * k + 1)))) (-t) (n20_D t) B := by
  have hp := n20b_norm_neg ht
  obtain ⟨C', hC'⟩ := n20b_lev_inv_poch hp
  have hs := n20b_summable_rhs (g := fun _ ↦ 1) fun k ↦ by
    rw [map_one, ← exp_zero, exp_le_exp]; positivity
  simp only [mul_one] at hs
  obtain ⟨B, h⟩ := n20b_lev_sum hp hs.hasSum (E := fun k ↦ 2 * k ^ 2 + 3 * k) (g := fun _ ↦ 1)
    (fun k ↦ by rw [mul_one, div_eq_mul_inv, mul_inv])
    (fun _ ↦ n20b_LP_one (-t)) (c := fun _ ↦ 1) (a := 0) (b := 1)
    (fun k ↦ by nlinarith [sq_nonneg k]) (fun k ↦ by simp)
    (fun k ↦ (hC' k).mul (n20b_lev_inv_one_sub hp (2 * k)))
  refine ⟨B, n20b_lev_congr h rfl ?_⟩
  refine tsum_congr fun k ↦ ?_
  rw [neg_sq, mul_one, div_eq_mul_inv, mul_inv]

/-- The formal `Σ_k p^{2k²+3k}θ_k/((Q; Q)_k(1 − p^{2k+1}))` at `p = −t`. -/
lemma n20b_lev_S (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    ∃ B, LEv (∑' k : ℕ, (pp : ℂ⸨X⸩) ^ (2 * k ^ 2 + 3 * k) * thetaJ k /
      (((pp : ℂ⸨X⸩) ^ 2; pp ^ 2)_k * (1 - pp ^ (2 * k + 1)))) (-t)
      (∑' k : ℕ, (-t) ^ (2 * k ^ 2 + 3 * k) * n14_theta (-t) k /
        (qPochhammer (t ^ 2) (t ^ 2) k * (1 - (-t) ^ (2 * k + 1)))) B := by
  have hp := n20b_norm_neg ht
  obtain ⟨C', hC'⟩ := n20b_lev_inv_poch hp
  obtain ⟨B, h⟩ := n20b_lev_sum hp (n20b_summable_rhs (v_thetaJ (K := ℂ))).hasSum
    (E := fun k ↦ 2 * k ^ 2 + 3 * k) (g := thetaJ)
    (fun k ↦ by rw [div_eq_mul_inv, mul_inv])
    (fun k ↦ n20b_LP_theta (neg_ne_zero.mpr ht0) hp.le k) (a := 2) (b := 1)
    (fun k ↦ by nlinarith [sq_nonneg k]) (fun k ↦ by linarith)
    (fun k ↦ (hC' k).mul (n20b_lev_inv_one_sub hp (2 * k)))
  refine ⟨B, n20b_lev_congr h rfl ?_⟩
  refine tsum_congr fun k ↦ ?_
  rw [n20b_theta_eq, neg_sq, div_eq_mul_inv, mul_inv]

/-- The formal `Π = (p; p²)∞` evaluates at `p = −t` to `(−t; t²)∞` (Euler's expansion on both
sides). -/
lemma n20b_lev_Pi (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    ∃ B, LEv (PiP : ℂ⸨X⸩) (-t) (qPochhammerInf (-t) (t ^ 2)) B := by
  have hp := n20b_norm_neg ht
  have hQ0 : t ^ 2 ≠ 0 := pow_ne_zero _ ht0
  have hQ : ‖t ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg t]
  obtain ⟨C', hC'⟩ := n20b_lev_inv_poch hp
  obtain ⟨B, h⟩ := n20b_lev_sum hp (euler_Q (pp : ℂ⸨X⸩)) (E := fun j ↦ j ^ 2)
    (g := fun j ↦ (-1) ^ j * 1)
    (fun j ↦ by
      rw [neg_pow, ← pow_mul, ← two_mul_choose_two j, pow_add]
      ring)
    (fun j ↦ n20b_LP_sign (n20b_LP_one (-t)) j) (a := 0) (b := 1)
    (fun j ↦ by nlinarith [sq_nonneg j]) (fun j ↦ by simp) hC'
  refine ⟨B, n20b_lev_congr h rfl ?_⟩
  rw [← (hasSum_qPochhammerInf_euler hQ0 hQ (-t)).tsum_eq]
  refine tsum_congr fun j ↦ ?_
  rw [eulerCoeff, neg_sq, ← two_mul_choose_two j, pow_add, pow_mul, neg_sq]
  ring

lemma n20b_lev_pp (p : ℂ) : LEv (pp : ℂ⸨X⸩) p p ‖p‖ := by
  simpa [pp] using LEv.X_pow p 1

/-! ### Theorem 44 over `ℂ` -/


/-- (I2−) over `ℂ` (Theorem 44 of v61). -/
theorem n20_I2_minus (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    n20_nu (t ^ 2) t 0 * n20_Psi (t ^ 2) t 1 - n20_nu (t ^ 2) t 1 * n20_Psi (t ^ 2) t 0 =
      qPochhammerInf (-t) (t ^ 2) * n20_D t := by
  obtain ⟨_, hn0⟩ := n20b_lev_nu ht 0
  obtain ⟨_, hn1⟩ := n20b_lev_nu ht 1
  obtain ⟨_, hΨ0⟩ := n20b_lev_Psi ht0 ht (Nat.zero_le 1)
  obtain ⟨_, hΨ1⟩ := n20b_lev_Psi ht0 ht le_rfl
  obtain ⟨_, hD⟩ := n20b_lev_D ht
  obtain ⟨_, hPi⟩ := n20b_lev_Pi ht0 ht
  have h1 := (hn0.mul hΨ1).sub (hn1.mul hΨ0)
  rw [theorem44_minus] at h1
  simpa using h1.unique (hPi.mul hD)

/-- (I2+) over `ℂ` (Theorem 44 of v61), with `S[θ] = −p·Σ_k p^{2k²+3k}θ_k/(…)`
(`n18_Stheta`). -/
theorem n20_I2_plus (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    t * (n20_N0 t * n20_Psi (t ^ 2) t 1 - n20_N1 t * n20_Psi (t ^ 2) t 0) =
      qPochhammerInf (-t) (t ^ 2) * n18_Stheta (-t) := by
  obtain ⟨_, hN0⟩ := n20b_lev_N0 ht0 ht
  obtain ⟨_, hN1⟩ := n20b_lev_N1 ht0 ht
  obtain ⟨_, hΨ0⟩ := n20b_lev_Psi ht0 ht (Nat.zero_le 1)
  obtain ⟨_, hΨ1⟩ := n20b_lev_Psi ht0 ht le_rfl
  obtain ⟨_, hS⟩ := n20b_lev_S ht0 ht
  obtain ⟨_, hPi⟩ := n20b_lev_Pi ht0 ht
  have hX := n20b_lev_pp (-t)
  have h1 := ((hX.mul hN0).mul hΨ1).sub (hN1.mul hΨ0)
  rw [show (pp : ℂ⸨X⸩) * NN 0 thetaJ * PsiI 1 - pp * NN 1 (fun j ↦ thetaJ (j + 1)) * PsiI 0 =
    PiP * (pp * ∑' k : ℕ, (pp : ℂ⸨X⸩) ^ (2 * k ^ 2 + 3 * k) * thetaJ k /
      (((pp : ℂ⸨X⸩) ^ 2; pp ^ 2)_k * (1 - pp ^ (2 * k + 1)))) by
    linear_combination (pp : ℂ⸨X⸩) * theorem44_plus (K := ℂ)] at h1
  have key := h1.unique (hPi.mul (hX.mul hS))
  have hSt : n18_Stheta (-t) = t * ∑' k : ℕ, (-t) ^ (2 * k ^ 2 + 3 * k) * n14_theta (-t) k /
      (qPochhammer (t ^ 2) (t ^ 2) k * (1 - (-t) ^ (2 * k + 1))) := by
    rw [n18_Stheta, ← tsum_mul_left, ← tsum_neg]
    refine tsum_congr fun k ↦ ?_
    rw [neg_sq, pow_succ]
    ring
  push_cast at key
  rw [hSt]
  linear_combination -key

end MockTheta.N20
