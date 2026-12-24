module

public import MockTheta.N73BT39
public import MockTheta.N60ALemmaP3
public import MockTheta.N60ELemmaP11
public import MockTheta.N20Pair
import Mathlib.Tactic

/-!
# v58 Corollary H: the continued law of order 2 on both sides of the axis

Notation of v57, v58: `g₂(w) = Σ_{m odd > 0} m·(−2/m)·e^{πim²w/8}` (`N60.n60e_g2`),
`k₂ = e^{−πi/4}/(2√2)` (`N60.n60e_k2`), `χ(n) = (−2/n)` (`N60.n60e_chi`), and the law
`Ĝ(u) + c(u)·Ĝ(−1/u) = N₂(u)`.

* `n73b_g2_hyp`: `g₂` (as a vector of length one) satisfies the hypotheses of Proposition P7 of
  v53 with `ρ = −1`;
* `n73b_F_series`: `F(u) = k₂·∫_{−u}^{−u+i∞} g₂(w)(w + u)^{−1/2} dw = Σ_n χ(n)e^{−πin²u/8}
  = Q^{1/8}·Σ_n ε_n·Q^{n(n+1)/2}`, `Q = e^{−πiu}` (termwise `Γ(1/2)`-integrals);
* `n73b_corollaryH`: Corollary H.
-/

@[expose] public section

open Complex Set MeasureTheory QSeries.Modular
open scoped Real

noncomputable section

namespace MockTheta.N73

open MockTheta.N20 MockTheta.N55 MockTheta.N60

/-- `g₂` as a vector of length one. -/
def n73b_h2 (w : ℂ) : Fin 1 → ℂ := ![n60e_g2 w]

/-- `ρ = −1`. -/
def n73b_rho : Matrix (Fin 1) (Fin 1) ℂ := -1

lemma n73b_chi_norm (n : ℤ) : ‖n60e_chi n‖ ≤ 1 := by
  unfold n60e_chi n60e_chiZ; split_ifs <;> simp

lemma n73b_chi_zero : n60e_chi ((0 : ℕ) : ℤ) = 0 := by
  simp [n60e_chi, n60e_chiZ]

/-- `g₂` satisfies the hypotheses of Proposition P7 with `ρ = −1`. -/
theorem n73b_g2_hyp : EichlerHyp n73b_h2 n73b_rho where
  holo := by
    rw [differentiableOn_pi]
    intro i
    have := differentiableOn_theta (M := 8) (by norm_num)
      (a := fun n : ℕ ↦ n60e_chi n) (fun n ↦ n73b_chi_norm n)
    simp only [Nat.cast_ofNat] at this
    fin_cases i
    simpa [n73b_h2, n60e_g2, oddCharTheta] using this
  law := fun w hw ↦ by
    have h := n60e_g2_S hw
    have hw0 : -I * w ≠ 0 := mul_ne_zero (by simp) (fun h0 ↦ by simp [h0] at hw)
    have hc : (-I * w) ^ ((3 : ℂ) / 2) * (-I * w) ^ (-(3 : ℂ) / 2) = 1 := by
      rw [neg_div, Complex.cpow_neg, mul_inv_cancel₀ (Complex.cpow_ne_zero_iff.2 (Or.inl hw0))]
    ext i
    fin_cases i
    simp only [n73b_h2, n73b_rho, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.neg_mulVec, Matrix.one_mulVec]
    rw [h]
    linear_combination (-(n60e_g2 (-1 / w))) * hc
  decay := by
    obtain ⟨C, hC, hb⟩ := oddCharTheta_norm_le (M := 8) (by norm_num) n73b_chi_norm one_pos
    refine ⟨C, π / 8, by positivity, fun w hw ↦ ?_⟩
    have a := hb w hw
    rw [Nat.cast_ofNat, show -π * w.im / 8 = -(π / 8) * w.im by ring] at a
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    fin_cases i
    simpa [n73b_h2, n60e_g2] using a

lemma n73b_k2_mul : n60e_k2 * (cexp (π * I / 4) * ((√8 : ℝ) : ℂ)) = 1 := by
  have h8 : ((√8 : ℝ) : ℂ) = 2 * ((√2 : ℝ) : ℂ) := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
    push_cast; ring
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  have he : cexp (-(π * I / 4)) * cexp (π * I / 4) = 1 := by rw [← Complex.exp_add]; simp
  rw [h8, n60e_k2]
  field_simp
  linear_combination he

/-- `F(u) = k₂·∫_{−u}^{−u+i∞} g₂(w)(w + u)^{−1/2} dw` (`Im u < 0`, vertical path). -/
def n73b_F (u : ℂ) : ℂ := eichlerQ n73b_h2 n60e_k2 (-u) u 0

/-- The period integral `N₂(u) = k₂·∫₀^{−u∞} g₂(w)(w + u)^{−1/2} dw` below the axis (along the
ray from `0` through `−u`). -/
def n73b_N2below (u : ℂ) : ℂ := eichlerN n73b_h2 n60e_k2 u (-u) 0

/-- The termwise evaluation: `F(u) = Σ_n χ(n)·e^{−πin²u/8}`. -/
theorem n73b_F_eq {u : ℂ} (hu : u.im < 0) :
    n73b_F u = ∑' n : ℕ, n60e_chi n * cexp (-(π * I * (n : ℂ) ^ 2 * u / 8)) := by
  have hint := integrableOn_vert n73b_g2_hyp (a := -u) (u := u) (by simpa using hu) (by simp)
  unfold n73b_F eichlerQ
  rw [Pi.smul_apply, eval_integral (fun j ↦ (Integrable.eval hint) j)]
  simp only [Pi.smul_apply, smul_eq_mul, n73b_h2, Matrix.cons_val_zero, n60e_g2, oddCharTheta,
    Nat.cast_ofNat]
  have := integral_theta_vert (M := 8) (by norm_num) (a := fun n : ℕ ↦ n60e_chi n)
    (fun n ↦ n73b_chi_norm n) n73b_chi_zero hu
  simp only [Nat.cast_ofNat] at this
  rw [this, ← mul_assoc, n73b_k2_mul, one_mul]

lemma n73b_chi_odd (k : ℕ) : n60e_chi ((2 * k + 1 : ℕ) : ℤ) = n20_eps k := by
  have h4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  simp only [n60e_chi, n60e_chiZ, n20_eps]
  rcases h4 with h | h | h | h
  · have e : (2 * (k : ℤ) + 1) % 8 = 1 := by omega
    simp [e, h]
  · have e : (2 * (k : ℤ) + 1) % 8 = 3 := by omega
    simp [e, h]
  · have e : (2 * (k : ℤ) + 1) % 8 = 5 := by omega
    simp [e, h]
  · have e : (2 * (k : ℤ) + 1) % 8 = 7 := by omega
    simp [e, h]

lemma n73b_chi_even (k : ℕ) : n60e_chi ((2 * k : ℕ) : ℤ) = 0 := by
  have e1 : ¬ (((2 * k : ℕ) : ℤ) % 8 = 1 ∨ ((2 * k : ℕ) : ℤ) % 8 = 3) := by omega
  have e2 : ¬ (((2 * k : ℕ) : ℤ) % 8 = 5 ∨ ((2 * k : ℕ) : ℤ) % 8 = 7) := by omega
  simp only [n60e_chi, n60e_chiZ, e1, e2, if_false, Int.cast_zero]

lemma n73b_series_summable {u : ℂ} (hu : u.im < 0) :
    Summable fun n : ℕ ↦ n60e_chi n * cexp (-(π * I * (n : ℂ) ^ 2 * u / 8)) := by
  set r := Real.exp (π * u.im / 8)
  have hr : r < 1 := by
    rw [Real.exp_lt_one_iff]; have := Real.pi_pos; nlinarith
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (Real.exp_pos _).le hr)
    fun n ↦ ?_
  rw [norm_mul, Complex.norm_exp]
  have hre : (-(π * I * (n : ℂ) ^ 2 * u / 8)).re = π * u.im / 8 * (n : ℝ) ^ 2 := by
    simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, sq, Complex.natCast_re,
      Complex.natCast_im]
    ring
  rw [hre]
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith
  have hneg : π * u.im / 8 ≤ 0 := by have := Real.pi_pos; nlinarith
  calc ‖n60e_chi n‖ * Real.exp (π * u.im / 8 * (n : ℝ) ^ 2)
      ≤ 1 * Real.exp (π * u.im / 8 * n) :=
        mul_le_mul (n73b_chi_norm n) (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hn hneg))
          (Real.exp_pos _).le zero_le_one
    _ = r ^ n := by rw [one_mul, ← Real.exp_nat_mul]; ring_nf

/-- `Σ_n χ(n)e^{−πin²u/8} = Q^{1/8}·Σ_n ε_n·Q^{n(n+1)/2}`, `Q = e^{−πiu}`. -/
theorem n73b_series_Q {u : ℂ} (hu : u.im < 0) :
    ∑' n : ℕ, n60e_chi n * cexp (-(π * I * (n : ℂ) ^ 2 * u / 8)) =
      cexp (-(π * I * u / 8)) *
        ∑' k : ℕ, n20_eps k * cexp (-(π * I * u)) ^ (k + 1).choose 2 := by
  have h := (n73b_series_summable hu).hasSum
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun a b h ↦ by simpa using h
  rw [← hinj.hasSum_iff] at h
  · rw [← h.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    simp only [Function.comp]
    rw [n73b_chi_odd, ← Complex.exp_nat_mul, Nat.cast_choose_two]
    rw [show cexp (-(π * I * u / 8)) * (n20_eps k * cexp (((k + 1 : ℕ) : ℂ) * ((k + 1 : ℕ) - 1) /
        2 * -(π * I * u))) = n20_eps k * (cexp (-(π * I * u / 8)) *
        cexp (((k + 1 : ℕ) : ℂ) * ((k + 1 : ℕ) - 1) / 2 * -(π * I * u))) by ring,
      ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · intro n hn
    have : ¬ Odd n := fun ho ↦ by
      obtain ⟨r, hr⟩ := ho
      exact hn ⟨r, by simp only; omega⟩
    obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.1 this
    rw [show n = 2 * r by omega, n73b_chi_even, zero_mul]

/-- **Corollary H** (v58). In the continued law `Ĝ(u) + c(u)·Ĝ(−1/u) = N₂(u)`: above the axis
the solutions are `Ŷ` plus the solutions of the homogeneous law; below the axis the only
solution is `F(u) = k₂·∫_{−u}^{i∞} g₂(w)(w + u)^{−1/2} dw = Σ_{m odd > 0} (−2/m)e^{−πim²u/8}
= Q^{1/8}·Σ_{n≥0} ε_n·Q^{n(n+1)/2}`, `Q = e^{−πiu} = 1/R`.

Scope: above the axis `c(u) = (−iu)^{−1/2}`, `N₂` is the integral `n55b_N2`, `Ŷ = m − a` as in
`n73b_theorem39` (where it is proved to solve the law), and `Ĝ` is any function; below the axis
`c(u) = e^{πi/4}u^{−1/2}` (`eichlerC`, the continuation of `(−iu)^{−1/2}` across the positive
real axis, as in the text's check) and `N₂(u) = k₂·∫₀^{−u∞} g₂(w)(w + u)^{−1/2} dw` along the
ray through `−u` (`n73b_N2below`); `F` is `n73b_F` (vertical path from `−u`); the sum over odd
`m` is written over all `n ≥ 0` with `χ(n) = (−2/n)` (`n60e_chi`, zero for even `n`) and
`ε = (+, +, −, −)` is `n20_eps`. Proof: Proposition P7 of v53 (`N60.n60_propP7`) with
`h = g₂`, `ρ = −1`, `k = k₂`, and the termwise integral (`integral_theta_vert`).
[formalises: v58 Corollary H] -/
theorem n73b_corollaryH :
    (∀ Ĝ : ℂ → ℂ, ∀ u : ℂ, 0 < u.im →
      (Ĝ u + n73b_c u * Ĝ (-1 / u) = n55b_N2 u ↔
        (Ĝ u - (n73b_m u - n73b_a u)) +
          n73b_c u * (Ĝ (-1 / u) - (n73b_m (-1 / u) - n73b_a (-1 / u))) = 0)) ∧
    (∀ u : ℂ, u.im < 0 → n73b_F u + eichlerC u * n73b_F (-1 / u) = n73b_N2below u) ∧
    (∀ Ĝ : ℂ → ℂ, (∀ u : ℂ, u.im < 0 → Ĝ u + eichlerC u * Ĝ (-1 / u) = n73b_N2below u) →
      ∀ u : ℂ, u.im < 0 → Ĝ u = n73b_F u) ∧
    (∀ u : ℂ, u.im < 0 →
      n73b_F u = ∑' n : ℕ, n60e_chi n * cexp (-(π * I * (n : ℂ) ^ 2 * u / 8)) ∧
      n73b_F u = cexp (-(π * I * u / 8)) *
        ∑' k : ℕ, n20_eps k * cexp (-(π * I * u)) ^ (k + 1).choose 2) := by
  have P7 := n60_propP7 n73b_g2_hyp n60e_k2
  have hρ : n73b_rho * n73b_rho = 1 := by simp [n73b_rho]
  refine ⟨fun Ĝ u hu ↦ ?_, fun u hu ↦ ?_, fun Ĝ hG u hu ↦ ?_, fun u hu ↦ ?_⟩
  · have h3 := n73b_T39_III hu
    constructor
    · intro h; linear_combination h - h3
    · intro h; linear_combination h + h3
  · have h := congrFun (P7.1.1 u hu) 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, n73b_rho, Matrix.neg_mulVec,
      Matrix.one_mulVec, Pi.neg_apply] at h
    rw [n73b_F, n73b_F, n73b_N2below, h]
    ring
  · have hH := P7.1.2 hρ (fun v ↦ ![Ĝ v]) (fun v hv ↦ by
      ext i
      fin_cases i
      have := hG v hv
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, n73b_rho, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply]
      rw [n73b_N2below] at this
      linear_combination this) u hu
    have := congrFun hH 0
    simpa [n73b_F] using this
  · exact ⟨n73b_F_eq hu, (n73b_F_eq hu).trans (n73b_series_Q hu)⟩

end MockTheta.N73
