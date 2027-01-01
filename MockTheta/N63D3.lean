module

public import MockTheta.N53VVol
import Mathlib.Tactic

/-!
# The constant `K(a)` of v252 Theorem 279 (3): end values and the bound `|K| ≤ 1.633`

Notation of v252 §3: `0 < a < 1`, `W = W(a)` (`N46.n46_W`), and

  `K(a) = −πi(W + 1)(20W² + 9W + 2)/(6(2W + 1)³)`  (`n63_d_K`).

With `u = 1 + 2W` (so `u² − 1 = 4e^{−2πia}`, `|u − 1|·|u + 1| = 4`),
`K = −πi(u + 1)(5u² − 11u/2 + 5/2)/(12u³)`.

* `n63_d_core`: for real `A`, `B` with `((A + 1)² + B²)((A − 1)² + B²) = 16`,
  `π²|u + 1|²|5u² − 11u/2 + 5/2|² ≤ 1.633²·144|u|⁶` at `u = A + iB`. With `p = |u + 1|²`
  one has `4pA = p² − 16`, `2p|u|² = p² − 2p + 16`, and the inequality becomes a polynomial
  inequality of degree 6 in `p`, proved by an explicit sum of squares (with `π² ≤ 9.8697`);
* `n63_d_K_norm_le`: `|K(a)| ≤ 1.633` for all real `a`;
* `n63_d_K_tendsto_zero`, `n63_d_K_tendsto_one`: `K(a) → −11πi/30` as `a → 0⁺` and as `a → 1⁻`
  (`W → −φ`, resp. `W → 1/φ`, where `2W + 1 = ∓√5`).
-/

@[expose] public section

open Complex Filter Topology
open scoped Real goldenRatio

noncomputable section

namespace MockTheta.N63

open MockTheta.N46 MockTheta.N53

/-- `K(a) = −πi(W + 1)(20W² + 9W + 2)/(6(2W + 1)³)` (v252 Theorem 279 (3), v248 Cor. 112). -/
def n63_d_K (a : ℝ) : ℂ :=
  -(π * I * (n46_W a + 1) * (20 * n46_W a ^ 2 + 9 * n46_W a + 2)) / (6 * (2 * n46_W a + 1) ^ 3)

/-- The polynomial inequality behind `|K| ≤ 1.633`, as a sum of squares. -/
lemma n63_d_sos (p : ℝ) :
    0 ≤ 144 * (1633 / 1000) ^ 2 * (p ^ 2 - 2 * p + 16) ^ 3 -
      4 * (98697 / 10000) * p ^ 2 * (5 * p ^ 4 - 31 * p ^ 3 + 252 * p ^ 2 - 936 * p + 8320) := by
  have e : 144 * (1633 / 1000 : ℝ) ^ 2 * (p ^ 2 - 2 * p + 16) ^ 3 -
      4 * (98697 / 10000) * p ^ 2 * (5 * p ^ 4 - 31 * p ^ 3 + 252 * p ^ 2 - 936 * p + 8320) =
      (24576205824 / 15625) * (-789728375 * p ^ 3 / 98304823296 -
        744856375 * p ^ 2 / 65536548864 - 3 * p / 16 + 1) ^ 2 +
      (1289757141 / 62500) * (441238625 * p ^ 3 / 6878704752 -
        21280885775 * p ^ 2 / 41272228512 + p) ^ 2 +
      (11345134277842306130506447 / 704385265781995315200000) *
        (-4090187250443356543547598 * p ^ 3 / 56725671389211530652532235 + p ^ 2) ^ 2 +
      (13636966776872792563307285189401 / 127632760625725943968197528750000) *
        (p ^ 3) ^ 2 := by
    ring
  rw [e]; positivity

lemma n63_d_pi_sq_le : π ^ 2 ≤ 98697 / 10000 := by
  have h1 := Real.pi_lt_d6
  have h0 := Real.pi_pos
  nlinarith

/-- The real form of `|K| ≤ 1.633`: `u = A + iB` with `|u − 1|²|u + 1|² = 16`. -/
theorem n63_d_core (A B : ℝ) (hpq : ((A + 1) ^ 2 + B ^ 2) * ((A - 1) ^ 2 + B ^ 2) = 16) :
    π ^ 2 * ((A + 1) ^ 2 + B ^ 2) *
        ((5 * (A ^ 2 - B ^ 2) - 11 / 2 * A + 5 / 2) ^ 2 + (B * (10 * A - 11 / 2)) ^ 2) ≤
      (1633 / 1000) ^ 2 * 144 * (A ^ 2 + B ^ 2) ^ 3 := by
  set p : ℝ := (A + 1) ^ 2 + B ^ 2 with hpdef
  set m : ℝ := A ^ 2 + B ^ 2 with hmdef
  set Q : ℝ := (5 * (A ^ 2 - B ^ 2) - 11 / 2 * A + 5 / 2) ^ 2 + (B * (10 * A - 11 / 2)) ^ 2
    with hQdef
  have hp0 : 0 ≤ p := by positivity
  have hp : 0 < p := by
    rcases hp0.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hpq; norm_num at hpq
  have hA : p * A = (p ^ 2 - 16) / 4 := by linear_combination (-1 / 4 : ℝ) * hpq
  have hm : p * m = (p ^ 2 - 2 * p + 16) / 2 := by linear_combination (1 / 2 : ℝ) * hpq
  have hQ0 : 0 ≤ Q := by positivity
  have key : p ^ 4 * Q = p ^ 2 * (5 * p ^ 4 - 31 * p ^ 3 + 252 * p ^ 2 - 936 * p + 8320) / 2 := by
    have e1 : p ^ 4 * Q = (10 * (p * A) ^ 2 - 5 * (p * m) * p - 11 / 2 * (p * A) * p +
        5 / 2 * p ^ 2) ^ 2 + ((p * m) * p - (p * A) ^ 2) * (10 * (p * A) - 11 / 2 * p) ^ 2 := by
      simp only [hQdef, hmdef]; ring
    rw [e1, hA, hm]; ring
  have hpi := n63_d_pi_sq_le
  have hsos := n63_d_sos p
  have hG : 0 ≤ p ^ 2 * (5 * p ^ 4 - 31 * p ^ 3 + 252 * p ^ 2 - 936 * p + 8320) := by
    have : 0 ≤ p ^ 4 * Q := by positivity
    linarith
  -- multiply the goal by `8p⁷ > 0`
  have h8 : 8 * p ^ 7 * ((1633 / 1000) ^ 2 * 144 * m ^ 3 - π ^ 2 * p * Q) =
      p ^ 4 * (144 * (1633 / 1000) ^ 2 * (2 * (p * m)) ^ 3 - 8 * π ^ 2 * (p ^ 4 * Q)) := by ring
  rw [hm, key] at h8
  have hpos : 0 ≤ 8 * p ^ 7 * ((1633 / 1000) ^ 2 * 144 * m ^ 3 - π ^ 2 * p * Q) := by
    rw [h8]
    apply mul_nonneg (by positivity)
    have : 4 * π ^ 2 * (p ^ 2 * (5 * p ^ 4 - 31 * p ^ 3 + 252 * p ^ 2 - 936 * p + 8320)) ≤
        4 * (98697 / 10000) * (p ^ 2 * (5 * p ^ 4 - 31 * p ^ 3 + 252 * p ^ 2 - 936 * p +
          8320)) := by gcongr
    have e2 : 2 * ((p ^ 2 - 2 * p + 16) / 2) = p ^ 2 - 2 * p + 16 := by ring
    have e3 : 8 * π ^ 2 * (p ^ 2 * (5 * p ^ 4 - 31 * p ^ 3 + 252 * p ^ 2 - 936 * p + 8320) / 2) =
        4 * π ^ 2 * (p ^ 2 * (5 * p ^ 4 - 31 * p ^ 3 + 252 * p ^ 2 - 936 * p + 8320)) := by ring
    have e4 : 4 * (98697 / 10000 : ℝ) * p ^ 2 *
        (5 * p ^ 4 - 31 * p ^ 3 + 252 * p ^ 2 - 936 * p + 8320) = 4 * (98697 / 10000) *
          (p ^ 2 * (5 * p ^ 4 - 31 * p ^ 3 + 252 * p ^ 2 - 936 * p + 8320)) := by ring
    rw [e2, e3]
    rw [e4] at hsos
    linarith
  have h7 : 0 < 8 * p ^ 7 := by positivity
  have := (mul_nonneg_iff_of_pos_left h7).1 hpos
  linarith

/-- `K = −πi(u + 1)(5u² − 11u/2 + 5/2)/(12u³)` with `u = 1 + 2W`. -/
lemma n63_d_K_eq (a : ℝ) : n63_d_K a = -(π * I * ((1 + 2 * n46_W a) + 1) *
    (5 * (1 + 2 * n46_W a) ^ 2 - 11 / 2 * (1 + 2 * n46_W a) + 5 / 2)) /
      (12 * (1 + 2 * n46_W a) ^ 3) := by
  rw [n63_d_K]
  have hu : (1 + 2 * n46_W a) ≠ 0 := n46_one_add_two_W_ne a
  have hu' : (2 * n46_W a + 1) ≠ 0 := by rw [add_comm]; exact hu
  field_simp
  ring

/-- **`|K(a)| ≤ 1.633`** for every real `a`. -/
theorem n63_d_K_norm_le (a : ℝ) : ‖n63_d_K a‖ ≤ 1.633 := by
  set u : ℂ := 1 + 2 * n46_W a with hu
  have hu0 : u ≠ 0 := n46_one_add_two_W_ne a
  have hsq : u ^ 2 - 1 = 4 * cexp (-(2 * π * a * I)) := by
    rw [hu, n46_one_add_two_W_sq]; ring
  have hnorm : ‖u - 1‖ * ‖u + 1‖ = 4 := by
    rw [← norm_mul, show (u - 1) * (u + 1) = u ^ 2 - 1 by ring, hsq, norm_mul,
      show -(2 * π * a * I) = ((-(2 * π * a) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
    norm_num
  -- squared norms in coordinates
  set A := u.re
  set B := u.im
  have hn1 : ‖u + 1‖ ^ 2 = (A + 1) ^ 2 + B ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [A, B]; ring
  have hn2 : ‖u - 1‖ ^ 2 = (A - 1) ^ 2 + B ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [A, B]; ring
  have hn0 : ‖u‖ ^ 2 = A ^ 2 + B ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hn3 : ‖5 * u ^ 2 - 11 / 2 * u + 5 / 2‖ ^ 2 =
      (5 * (A ^ 2 - B ^ 2) - 11 / 2 * A + 5 / 2) ^ 2 + (B * (10 * A - 11 / 2)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [A, B, pow_two]; ring
  have hpq : ((A + 1) ^ 2 + B ^ 2) * ((A - 1) ^ 2 + B ^ 2) = 16 := by
    rw [← hn1, ← hn2, ← mul_pow, mul_comm, hnorm]; norm_num
  have hcore := n63_d_core A B hpq
  rw [← hn1, ← hn3, ← hn0] at hcore
  -- `‖K‖² ≤ 1.633²`
  have hK : ‖n63_d_K a‖ = π * ‖u + 1‖ * ‖5 * u ^ 2 - 11 / 2 * u + 5 / 2‖ / (12 * ‖u‖ ^ 3) := by
    rw [n63_d_K_eq, ← hu, norm_div, norm_neg, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow,
      Complex.norm_real, Complex.norm_I, Real.norm_of_nonneg Real.pi_pos.le]
    norm_num
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu0
  rw [hK, div_le_iff₀ (by positivity)]
  have hsq2 : (π * ‖u + 1‖ * ‖5 * u ^ 2 - 11 / 2 * u + 5 / 2‖) ^ 2 ≤
      (1.633 * (12 * ‖u‖ ^ 3)) ^ 2 := by
    have : (π * ‖u + 1‖ * ‖5 * u ^ 2 - 11 / 2 * u + 5 / 2‖) ^ 2 =
        π ^ 2 * ‖u + 1‖ ^ 2 * ‖5 * u ^ 2 - 11 / 2 * u + 5 / 2‖ ^ 2 := by ring
    rw [this]
    calc _ ≤ (1633 / 1000) ^ 2 * 144 * (‖u‖ ^ 2) ^ 3 := hcore
      _ = _ := by norm_num; ring
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq2

/-- The value at the ends: `K = −11πi/30` when `2W + 1 = ∓√5`, `W² + W = 1`. -/
lemma n63_d_Kval {W : ℂ} (hW : W ^ 2 + W = 1) (hu : (2 * W + 1) ^ 2 = 5) :
    -(π * I * (W + 1) * (20 * W ^ 2 + 9 * W + 2)) / (6 * (2 * W + 1) ^ 3) =
      -(11 * π * I / 30) := by
  have hu0 : (2 * W + 1) ≠ 0 := by
    intro h; rw [h] at hu; norm_num at hu
  rw [div_eq_iff (by simpa using pow_ne_zero 3 hu0)]
  linear_combination (-(π * I * (12 / 5 * W + 1 / 5))) * hW

lemma n63_d_K_cont {W₀ : ℂ} (h : 2 * W₀ + 1 ≠ 0) :
    ContinuousAt (fun W : ℂ ↦ -(π * I * (W + 1) * (20 * W ^ 2 + 9 * W + 2)) /
      (6 * (2 * W + 1) ^ 3)) W₀ := by
  apply ContinuousAt.div (by fun_prop) (by fun_prop)
  simpa using h

lemma n63_d_W_tendsto_zero : Tendsto n46_W (𝓝[>] 0) (𝓝 (-(φ : ℂ))) := by
  have h := (Complex.continuous_exp.tendsto _).comp n53_vv_tendsto_w0_zero
  have e : cexp ((Real.log φ : ℂ) + π * I) = -(φ : ℂ) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp,
      Real.exp_log Real.goldenRatio_pos]; ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with a ha
  exact n53_exp_w0 ha.1 ha.2

lemma n63_d_W_tendsto_one : Tendsto n46_W (𝓝[<] 1) (𝓝 ((φ : ℂ)⁻¹)) := by
  have h := (Complex.continuous_exp.tendsto _).comp n53_vv_tendsto_w0_one
  have e : cexp (-(Real.log φ : ℂ)) = (φ : ℂ)⁻¹ := by
    rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log Real.goldenRatio_pos]
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with a ha
  exact n53_exp_w0 ha.1 ha.2

/-- `K(a) → −11πi/30` as `a → 0⁺`. -/
theorem n63_d_K_tendsto_zero : Tendsto n63_d_K (𝓝[>] 0) (𝓝 (-(11 * π * I / 30))) := by
  have hg := Real.goldenRatio_sq
  have hs : (2 * (-(φ : ℂ)) + 1) ^ 2 = 5 := by
    have : ((2 * (-φ) + 1) ^ 2 : ℝ) = 5 := by
      rw [show (2 * (-φ) + 1) ^ 2 = 4 * φ ^ 2 - 4 * φ + 1 by ring, hg]; ring
    exact_mod_cast this
  have hW : (-(φ : ℂ)) ^ 2 + -(φ : ℂ) = 1 := by
    have : ((-φ) ^ 2 + -φ : ℝ) = 1 := by rw [neg_sq, hg]; ring
    exact_mod_cast this
  have hne : 2 * (-(φ : ℂ)) + 1 ≠ 0 := by
    intro h; rw [h] at hs; norm_num at hs
  have := (n63_d_K_cont hne).tendsto.comp n63_d_W_tendsto_zero
  rw [n63_d_Kval hW hs] at this
  exact this

/-- `K(a) → −11πi/30` as `a → 1⁻`. -/
theorem n63_d_K_tendsto_one : Tendsto n63_d_K (𝓝[<] 1) (𝓝 (-(11 * π * I / 30))) := by
  have hg := Real.goldenRatio_sq
  have hφ0 : (φ : ℝ) ≠ 0 := Real.goldenRatio_ne_zero
  have hinv : φ⁻¹ = φ - 1 := inv_eq_of_mul_eq_one_right (by nlinarith [hg])
  have hs : (2 * ((φ : ℂ)⁻¹) + 1) ^ 2 = 5 := by
    have : ((2 * φ⁻¹ + 1) ^ 2 : ℝ) = 5 := by
      rw [hinv, show (2 * (φ - 1) + 1) ^ 2 = 4 * φ ^ 2 - 4 * φ + 1 by ring, hg]; ring
    exact_mod_cast this
  have hW : ((φ : ℂ)⁻¹) ^ 2 + (φ : ℂ)⁻¹ = 1 := by
    have : ((φ⁻¹) ^ 2 + φ⁻¹ : ℝ) = 1 := by
      rw [hinv, show (φ - 1) ^ 2 + (φ - 1) = φ ^ 2 - φ by ring, hg]; ring
    exact_mod_cast this
  have hne : 2 * ((φ : ℂ)⁻¹) + 1 ≠ 0 := by
    intro h; rw [h] at hs; norm_num at hs
  have := (n63_d_K_cont hne).tendsto.comp n63_d_W_tendsto_one
  rw [n63_d_Kval hW hs] at this
  exact this

end MockTheta.N63
