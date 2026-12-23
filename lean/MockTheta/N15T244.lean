module

public import MockTheta.N15P315
public import MockTheta.N11Radial
import Mathlib.Tactic

/-!
# v233 Theorem 244: the fifth-order functions `ψ₁`, `ψ₀` at the roots of unity of odd order

For odd `m`, `md + hc = 1` with `c` even, `γ = (−h −d; m −c)`, `ζ = e(h/m)`,
`x = h/m + it/(2π)` and `Ψ̃(x) = (q^{11/60}ψ₁(q), q^{−1/60}ψ₀(q))` (`n15_Psi`):

* `n15_asymp`: `Ψ̃(x) = E(t)·ϱ(γ)(1, 0)ᵀ + O(1)` as `t → 0⁺`, with
  `|E(t)| = (π/(mt))^{1/2}e^{π²/(60m²t)}`;
* `n15_table`: the absolute values of `ϱ(γ)₁₁`, `ϱ(γ)₂₁` by the classes of `m`, `h` modulo `5`;
* `n15_t244`: the whole theorem, with the two equivalences "`ψ₁` (`ψ₀`) is bounded on the
  radius at `ζ` if and only if `5 ∣ m` and `h ≡ ±2` (`±1`) `(mod 5)`".

The proof does not use Lemma P306 of v233 (Theorems 16, 17 of v24, the Mordell integrals):
`2Ψ̃ = B − (q^{11/60}f₁, q^{−1/60}f₀)`, the bilateral vector `B` has the exact descent
`B(x) = λ·ϱ(γ)·D(y_n)` (Lemma P315 (b) of v236, `n15_p315_b`), `D(y_n)` is
`2p^{−1/120}(1, 0)ᵀ` up to exponentially small terms, and `f₁`, `f₀` are bounded on the radius
(Lemma P314 (b) of v236).
-/

@[expose] public section

open Complex Finset Filter Topology Matrix ModularGroup
open scoped QTheory Real MatrixGroups

noncomputable section

namespace MockTheta.N15

open N6 N9 N11 QSeries.Analytic QSeries.Modular

/-- `Ψ̃(x) = (q^{11/60}ψ₁(q), q^{−1/60}ψ₀(q))`, `q = e(x)`. -/
def n15_Psi (x : ℂ) : Fin 2 → ℂ :=
  ![qOf (11 * x / 60) * n6_c101_psi1 (qOf x), qOf (-x / 60) * n6_c101_psi0 (qOf x)]

/-! ### The first entry of `D` near `p = 0` -/

lemma n15_tail_le {f : ℕ → ℂ} {A r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (hA : 0 ≤ A)
    (hf : ∀ n, ‖f (n + 1)‖ ≤ A * r ^ (n + 1)) : ‖∑' n, f n - f 0‖ ≤ 2 * A * r := by
  have hg : HasSum (fun n : ℕ ↦ A * r * r ^ n) (A * r * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 (by linarith)).mul_left _
  have hb : ∀ n, ‖f (n + 1)‖ ≤ A * r * r ^ n := fun n ↦ by
    rw [mul_assoc, ← pow_succ']; exact hf n
  have hs : Summable fun n ↦ f (n + 1) := Summable.of_norm_bounded hg.summable hb
  rw [((summable_nat_add_iff 1).1 hs).tsum_eq_zero_add, add_sub_cancel_left]
  refine (tsum_of_norm_bounded hg hb).trans ?_
  have h1 : (1 - r)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h2 : 0 ≤ A * r := by positivity
  nlinarith

/-- `|φ₀(−p) + F₀(p) − 2| ≤ 14|p|` for `|p| ≤ 1/4`. -/
theorem n15_D0_le {p : ℂ} (hp : ‖p‖ ≤ 1 / 4) :
    ‖n6_c101_phi0 (-p) + n6_c101_F0 p - 1 - 1‖ ≤ 14 * ‖p‖ := by
  have hpos : 0 ≤ ‖p‖ := norm_nonneg p
  have hpow : ∀ {a b : ℕ}, a ≤ b → ‖p‖ ^ b ≤ ‖p‖ ^ a := fun hab ↦
    pow_le_pow_of_le_one hpos (by linarith) hab
  have h1 : ‖n6_c101_phi0 (-p) - 1‖ ≤ 2 * Real.exp 1 * ‖p‖ := by
    have := n15_tail_le (f := fun n ↦ (-p) ^ (n ^ 2) * (-(-p); (-p) ^ 2)_n)
      (A := Real.exp 1) (r := ‖p‖) hpos (by linarith) (by positivity) fun n ↦ by
        rw [norm_mul, norm_pow, norm_neg, mul_comm]
        have hq2 : ‖(-p) ^ 2‖ < 1 := by
          rw [norm_pow, norm_neg]; nlinarith
        have hb := norm_qPochhammer_le (-(-p)) hq2 (n + 1)
        have he : ‖-(-p)‖ / (1 - ‖(-p) ^ 2‖) ≤ 1 := by
          rw [norm_neg, norm_neg, norm_pow, norm_neg, div_le_one (by nlinarith)]
          nlinarith
        refine mul_le_mul (hb.trans (Real.exp_le_exp.2 he)) (hpow (by nlinarith))
          (by positivity) (by positivity)
    simpa [n6_c101_phi0] using this
  have h2 : ‖n6_c101_F0 p - 1‖ ≤ 2 * 4 * ‖p‖ := by
    have := n15_tail_le (f := fun n ↦ p ^ (2 * n ^ 2) / (p; p ^ 2)_n)
      (A := 4) (r := ‖p‖) hpos (by linarith) (by norm_num) fun n ↦ by
        have hge := QSeries.Identities.norm_qPochhammer_ge (c := p) (Q := p ^ 2) (by linarith)
          (by rw [norm_pow]; nlinarith) (n + 1)
        rw [norm_div, norm_pow, div_le_iff₀ (by linarith)]
        calc ‖p‖ ^ (2 * (n + 1) ^ 2) ≤ ‖p‖ ^ (n + 1) := hpow (by nlinarith)
          _ = 4 * ‖p‖ ^ (n + 1) * (1 / 4) := by ring
          _ ≤ 4 * ‖p‖ ^ (n + 1) * ‖(p; p ^ 2)_(n + 1)‖ := by gcongr
    simpa [n6_c101_F0] using this
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have e : n6_c101_phi0 (-p) + n6_c101_F0 p - 1 - 1 =
      (n6_c101_phi0 (-p) - 1) + (n6_c101_F0 p - 1) := by ring
  rw [e]
  have t1 := norm_add_le (n6_c101_phi0 (-p) - 1) (n6_c101_F0 p - 1)
  nlinarith

/-! ### The asymptotic -/

lemma n15_norm_entry_le (M : unitaryGroup (Fin 2) ℂ) (i j : Fin 2) : ‖M i j‖ ≤ 1 := by
  have h := unitary_fin_two_rows M i
  have h0 : ‖M i j‖ ^ 2 ≤ 1 := by
    fin_cases j
    · simp only [Fin.zero_eta]; nlinarith [sq_nonneg ‖M i 1‖]
    · simp only [Fin.mk_one]; nlinarith [sq_nonneg ‖M i 0‖]
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 h0

lemma n15_sqrt_mul_exp_le {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    Real.sqrt (π / (m * t)) * Real.exp (-(π ^ 2 / (m ^ 2 * t))) ≤ m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = π ^ 2 / (m ^ 2 * t) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  rw [← hu]
  have hR : Real.sqrt (π / (m * t)) ^ 2 = u * m / π := by
    rw [Real.sq_sqrt (by positivity), hu]; field_simp
  have he : Real.exp (-u) * (1 + u) ≤ 1 := by
    have h1 := Real.add_one_le_exp u
    have h2 : Real.exp (-u) * Real.exp u = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-u)]
  have he0 := Real.exp_pos (-u)
  have he1 : Real.exp (-u) ≤ 1 := by nlinarith
  have hue : u * Real.exp (-u) ≤ 1 := by nlinarith
  have hsq : (Real.sqrt (π / (m * t)) * Real.exp (-u)) ^ 2 ≤ (m : ℝ) ^ 2 := by
    rw [mul_pow, hR]
    have h3 : u * m / π ≤ u * m := div_le_self (by positivity) (by linarith [Real.pi_gt_three])
    calc u * m / π * Real.exp (-u) ^ 2 ≤ u * m * Real.exp (-u) ^ 2 := by gcongr
      _ = m * (u * Real.exp (-u)) * Real.exp (-u) := by ring
      _ ≤ m * 1 * 1 := by gcongr
      _ ≤ (m : ℝ) ^ 2 := by nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) hm'.le two_ne_zero).1 hsq

/-- The descent at one `t`: `½B(x) = E·ϱ(γ)(1, 0)ᵀ + O(1)` with `E = λ·p^{−1/120}`. -/
lemma n15_core {m h : ℕ} {c d : ℤ} (hm : Odd m) (hdet : (m : ℤ) * d + h * c = 1) (hc : Even c)
    {γ : SL(2, ℤ)} (hγ : (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![-(h : ℤ), -d; m, -c]) {t : ℝ}
    (ht : 0 < t) :
    ∃ E : ℂ, ‖E‖ = Real.sqrt (π / (m * t)) * Real.exp (π ^ 2 / (60 * m ^ 2 * t)) ∧
      ((m : ℝ) ^ 2 * t ≤ 1 → ∀ i : Fin 2,
        ‖n11_B ((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) i / 2 - E * rrRho γ i 0‖ ≤ 19 * m) := by
  have hm0 := hm.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hpi := Real.pi_pos
  obtain ⟨lam, hlam, hB⟩ := n15_descent hm hdet hc hγ ht
  obtain ⟨Y, hY⟩ : ∃ Y : ℂ, Y = 2 * π * I / (m ^ 2 * t) - c / m := ⟨_, rfl⟩
  rw [← hY] at hB
  have hYim : Y.im = 2 * π / (m ^ 2 * t) := by
    have : Y = ((-(c : ℝ) / m : ℝ) : ℂ) + ((2 * π / (m ^ 2 * t) : ℝ) : ℂ) * I := by
      rw [hY]; push_cast; ring
    rw [this, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = π ^ 2 / (m ^ 2 * t) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have e1 : ‖qOf (-Y / 240)‖ = Real.exp (u / 60) := by
    rw [show -Y / 240 = ((-(1 / 240) : ℝ) : ℂ) * Y by push_cast; ring, n11_norm_qOf_mul, hYim, hu]
    congr 1; field_simp; ring
  have e2 : ‖qOf (71 * Y / 240)‖ = Real.exp (-(71 * u / 60)) := by
    rw [show 71 * Y / 240 = ((71 / 240 : ℝ) : ℂ) * Y by push_cast; ring, n11_norm_qOf_mul, hYim,
      hu]
    congr 1; field_simp; ring
  have ep : ‖qOf (Y / 2)‖ = Real.exp (-(2 * u)) := by
    rw [show Y / 2 = ((1 / 2 : ℝ) : ℂ) * Y by push_cast; ring, n11_norm_qOf_mul, hYim, hu]
    congr 1; field_simp
  refine ⟨lam * qOf (-Y / 240), ?_, fun ht1 i ↦ ?_⟩
  · rw [norm_mul, hlam, e1, hu]; congr 2; field_simp
  have hu9 : 9 ≤ u := by
    have hmt : 0 < (m : ℝ) ^ 2 * t := by positivity
    rw [hu, le_div_iff₀ hmt]
    nlinarith [Real.pi_gt_three]
  have hp4 : ‖qOf (Y / 2)‖ ≤ 1 / 4 := by
    rw [ep]
    have h1 := Real.add_one_le_exp (2 * u)
    have h2 : Real.exp (-(2 * u)) * Real.exp (2 * u) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-(2 * u))]
  have hr := n15_D0_le hp4
  have hg : ‖n11_g (qOf (Y / 2))‖ ≤ 5 := by
    have h1 := n11_g_add_two_le (qOf_ne_zero (Y / 2)) hp4
    have h2 : ‖n11_g (qOf (Y / 2))‖ ≤ ‖n11_g (qOf (Y / 2)) + 2‖ + ‖(2 : ℂ)‖ := by
      have := norm_sub_le (n11_g (qOf (Y / 2)) + 2) 2
      rwa [add_sub_cancel_right] at this
    rw [show ‖(2 : ℂ)‖ = 2 by norm_num] at h2
    linarith
  have hBi : n11_B ((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) i =
      lam * (rrRho γ i 0 * n11_D Y 0 + rrRho γ i 1 * n11_D Y 1) := by
    rw [hB]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have key : n11_B ((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) i / 2 -
      lam * qOf (-Y / 240) * rrRho γ i 0 =
      lam * (rrRho γ i 0 * (qOf (-Y / 240) *
        (n6_c101_phi0 (-qOf (Y / 2)) + n6_c101_F0 (qOf (Y / 2)) - 1 - 1)) +
        rrRho γ i 1 * (qOf (71 * Y / 240) * n11_g (qOf (Y / 2)))) := by
    rw [hBi]
    simp only [n11_D, Fin.isValue, cons_val_zero, cons_val_one]
    ring
  rw [key, norm_mul, hlam]
  have b1 : ‖rrRho γ i 0 * (qOf (-Y / 240) *
      (n6_c101_phi0 (-qOf (Y / 2)) + n6_c101_F0 (qOf (Y / 2)) - 1 - 1))‖ ≤
      14 * Real.exp (-u) := by
    rw [norm_mul, norm_mul, e1]
    calc ‖rrRho γ i 0‖ * (Real.exp (u / 60) *
          ‖n6_c101_phi0 (-qOf (Y / 2)) + n6_c101_F0 (qOf (Y / 2)) - 1 - 1‖)
        ≤ 1 * (Real.exp (u / 60) * (14 * Real.exp (-(2 * u)))) := by
          gcongr
          · exact n15_norm_entry_le _ _ _
          · rw [← ep]; exact hr
      _ = 14 * Real.exp (u / 60 + -(2 * u)) := by rw [Real.exp_add]; ring
      _ ≤ 14 * Real.exp (-u) := by gcongr; linarith
  have b2 : ‖rrRho γ i 1 * (qOf (71 * Y / 240) * n11_g (qOf (Y / 2)))‖ ≤
      5 * Real.exp (-u) := by
    rw [norm_mul, norm_mul, e2]
    calc ‖rrRho γ i 1‖ * (Real.exp (-(71 * u / 60)) * ‖n11_g (qOf (Y / 2))‖)
        ≤ 1 * (Real.exp (-u) * 5) := by
          gcongr
          · exact n15_norm_entry_le _ _ _
          · linarith
      _ = 5 * Real.exp (-u) := by ring
  have b3 := n15_sqrt_mul_exp_le hm0 ht
  rw [← hu] at b3
  calc Real.sqrt (π / (m * t)) * ‖rrRho γ i 0 * (qOf (-Y / 240) *
        (n6_c101_phi0 (-qOf (Y / 2)) + n6_c101_F0 (qOf (Y / 2)) - 1 - 1)) +
        rrRho γ i 1 * (qOf (71 * Y / 240) * n11_g (qOf (Y / 2)))‖
      ≤ Real.sqrt (π / (m * t)) * (14 * Real.exp (-u) + 5 * Real.exp (-u)) := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add b1 b2)
    _ = 19 * (Real.sqrt (π / (m * t)) * Real.exp (-u)) := by ring
    _ ≤ 19 * m := by gcongr

lemma n15_coprime {m h : ℕ} {c d : ℤ} (hdet : (m : ℤ) * d + h * c = 1) : h.Coprime m :=
  Nat.isCoprime_iff_coprime.1 ⟨c, d, by linear_combination hdet⟩

lemma n15_qOf_neg_mul (w : ℂ) : qOf (-w) * qOf w = 1 := by
  rw [← qOf_add, neg_add_cancel, qOf, mul_zero, Complex.exp_zero]

/-- **The asymptotic of `Ψ̃`**: `Ψ̃(x) = E(t)·ϱ(γ)(1, 0)ᵀ + O(1)` at `x = h/m + it/(2π)`,
`|E(t)| = (π/(mt))^{1/2}e^{π²/(60m²t)}`, entry by entry. -/
theorem n15_asymp {m h : ℕ} {c d : ℤ} (hm : Odd m) (hdet : (m : ℤ) * d + h * c = 1)
    (hc : Even c) {γ : SL(2, ℤ)}
    (hγ : (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![-(h : ℤ), -d; m, -c]) :
    ∃ (E : ℝ → ℂ) (C t₀ : ℝ), 0 < t₀ ∧ (m : ℝ) ^ 2 * t₀ ≤ 1 ∧ 0 ≤ C ∧
      (∀ t : ℝ, 0 < t →
        ‖E t‖ = Real.sqrt (π / (m * t)) * Real.exp (π ^ 2 / (60 * m ^ 2 * t))) ∧
      ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ i : Fin 2,
        ‖n15_Psi ((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) i - E t * rrRho γ i 0‖ ≤ C := by
  have hm0 := hm.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hpi := Real.pi_pos
  have hh := n15_coprime hdet
  obtain ⟨-, -, -, -, ⟨hf1, -⟩, ⟨hf0, -⟩⟩ :=
    n9_p314_b hm hh (ζ := cexp (2 * π * I * (h / m))) rfl
  obtain ⟨C1, t1, ht1, hb1⟩ := n11_bdd_of_tendsto hf1
  obtain ⟨C0, t0, ht0, hb0⟩ := n11_bdd_of_tendsto hf0
  choose E hE hbnd using fun (t : ℝ) (ht : 0 < t) ↦ n15_core hm hdet hc hγ ht
  refine ⟨fun t ↦ if ht : 0 < t then E t ht else 0, 19 * m + |C1| + 3 * |C0|,
    min (1 / (m : ℝ) ^ 2) (min t1 (min t0 1)), ?_, ?_, by positivity,
    fun t ht ↦ by simp only [ht, ↓reduceDIte]; exact hE t ht, fun t ht htt i ↦ ?_⟩
  · exact lt_min (by positivity) (lt_min ht1 (lt_min ht0 one_pos))
  · have := min_le_left (1 / (m : ℝ) ^ 2) (min t1 (min t0 1))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  simp only [ht, ↓reduceDIte]
  have htm : (m : ℝ) ^ 2 * t ≤ 1 := by
    have := htt.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have htt1 : t ≤ t1 := htt.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htt0 : t ≤ t0 :=
    htt.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ht01 : t ≤ 1 :=
    htt.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have b := hbnd t ht htm
  obtain ⟨x, hx⟩ : ∃ x : ℂ, x = (h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I := ⟨_, rfl⟩
  have hq : qOf x = cexp (2 * π * I * (h / m)) * cexp (-(t : ℂ)) := by
    rw [hx, n11_qOf_radius, Complex.ofReal_exp, Complex.ofReal_neg]
  have hxim : x.im = t / (2 * π) := by rw [hx]; exact n11_im_radius h m _
  rw [← hx] at b ⊢
  have f1 := hb1 t ht htt1
  have f0 := hb0 t ht htt0
  rw [← hq] at f1 f0
  have n1 : ‖qOf (11 * x / 60)‖ ≤ 1 := by
    rw [show 11 * x / 60 = ((11 / 60 : ℝ) : ℂ) * x by push_cast; ring, n11_norm_qOf_mul, hxim,
      Real.exp_le_one_iff]
    have : 0 ≤ 2 * π * (11 / 60) * (t / (2 * π)) := by positivity
    linarith
  have n0 : ‖qOf (-x / 60)‖ ≤ 3 := by
    rw [show -x / 60 = ((-(1 / 60) : ℝ) : ℂ) * x by push_cast; ring, n11_norm_qOf_mul, hxim]
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    refine le_trans (Real.exp_le_exp.2 ?_) he3.le
    rw [show -(2 * π * -(1 / 60) * (t / (2 * π))) = t / 60 by field_simp]
    linarith
  have h0 : ‖n15_Psi x 0 - E t ht * rrRho γ 0 0‖ ≤ 19 * m + |C1| + 3 * |C0| := by
    have e : n15_Psi x 0 - E t ht * rrRho γ 0 0 = (n11_B x 0 / 2 - E t ht * rrRho γ 0 0) -
        qOf (11 * x / 60) * n6_c101_f1 (qOf x) / 2 := by
      simp only [n15_Psi, n11_B, Fin.isValue, cons_val_zero]; ring
    have e2 : ‖qOf (11 * x / 60) * n6_c101_f1 (qOf x) / 2‖ ≤ |C1| := by
      rw [norm_div, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have := mul_le_mul n1 (f1.trans (le_abs_self C1)) (norm_nonneg _) zero_le_one
      linarith [abs_nonneg C1]
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith [b 0, abs_nonneg C0]
  have h1 : ‖n15_Psi x 1 - E t ht * rrRho γ 1 0‖ ≤ 19 * m + |C1| + 3 * |C0| := by
    have e : n15_Psi x 1 - E t ht * rrRho γ 1 0 = (n11_B x 1 / 2 - E t ht * rrRho γ 1 0) -
        qOf (-x / 60) * n6_c101_f0 (qOf x) / 2 := by
      simp only [n15_Psi, n11_B, Fin.isValue, cons_val_one, cons_val_zero]; ring
    have e2 : ‖qOf (-x / 60) * n6_c101_f0 (qOf x) / 2‖ ≤ 3 * |C0| := by
      rw [norm_div, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have := mul_le_mul n0 (f0.trans (le_abs_self C0)) (norm_nonneg _) (by norm_num)
      linarith [abs_nonneg C0]
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith [b 1, abs_nonneg C1]
  fin_cases i
  exacts [h0, h1]

/-! ### The table -/

lemma n15_mod_aux {h : ℕ} {c : ℤ} (hhc : ((h : ℤ) * c) % 5 = 1) :
    (h % 5 = 1 ∨ h % 5 = 4 → -c % 5 = 1 ∨ -c % 5 = 4) ∧
    (h % 5 = 2 ∨ h % 5 = 3 → -c % 5 = 2 ∨ -c % 5 = 3) ∧ h % 5 ≠ 0 := by
  rw [Int.mul_emod] at hhc
  have hc0 := Int.emod_nonneg c (by norm_num : (5 : ℤ) ≠ 0)
  have hc5 := Int.emod_lt_of_pos c (by norm_num : (0 : ℤ) < 5)
  have hcases : h % 5 = 0 ∨ h % 5 = 1 ∨ h % 5 = 2 ∨ h % 5 = 3 ∨ h % 5 = 4 := by omega
  rcases hcases with h0 | h0 | h0 | h0 | h0
  · have e : (h : ℤ) % 5 = 0 := by omega
    rw [e] at hhc; omega
  · have e : (h : ℤ) % 5 = 1 := by omega
    rw [e] at hhc; omega
  · have e : (h : ℤ) % 5 = 2 := by omega
    rw [e] at hhc; omega
  · have e : (h : ℤ) % 5 = 3 := by omega
    rw [e] at hhc; omega
  · have e : (h : ℤ) % 5 = 4 := by omega
    rw [e] at hhc; omega

lemma n15_mul_emod {m h : ℕ} {c d : ℤ} (hdet : (m : ℤ) * d + h * c = 1) (h5 : 5 ∣ m) :
    ((h : ℤ) * c) % 5 = 1 := by
  obtain ⟨k, rfl⟩ := h5
  have : (h : ℤ) * c = 1 - 5 * (k * d) := by push_cast at hdet; linarith
  rw [this]; omega

/-- **The table of Theorem 244**: `|ϱ(γ)₁₁|`, `|ϱ(γ)₂₁|` for `γ = (−h −d; m −c)`,
`md + hc = 1`. -/
theorem n15_table {m h : ℕ} {c d : ℤ} (hdet : (m : ℤ) * d + h * c = 1) {γ : SL(2, ℤ)}
    (hγ : (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![-(h : ℤ), -d; m, -c]) :
    (m % 5 = 1 ∨ m % 5 = 4 → ‖rrRho γ 0 0‖ = 2 / √5 * Real.sin (2 * π / 5) ∧
      ‖rrRho γ 1 0‖ = 2 / √5 * Real.sin (π / 5)) ∧
    (m % 5 = 2 ∨ m % 5 = 3 → ‖rrRho γ 0 0‖ = 2 / √5 * Real.sin (π / 5) ∧
      ‖rrRho γ 1 0‖ = 2 / √5 * Real.sin (2 * π / 5)) ∧
    (5 ∣ m → (h % 5 = 1 ∨ h % 5 = 4 → ‖rrRho γ 0 0‖ = 1 ∧ rrRho γ 1 0 = 0) ∧
      (h % 5 = 2 ∨ h % 5 = 3 → rrRho γ 0 0 = 0 ∧ ‖rrRho γ 1 0‖ = 1)) := by
  have h10 : γ 1 0 = m := by
    have := congrFun (congrFun hγ 1) 0; simpa using this
  have h11 : γ 1 1 = -c := by
    have := congrFun (congrFun hγ 1) 1; simpa using this
  obtain ⟨p0, p1, p2⟩ := n15_p307_c γ
  rw [h10] at p0 p1 p2
  rw [h11] at p0
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_, fun h5 ↦ ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩⟩
  · obtain ⟨a, -, b, -⟩ := p1 (by omega)
    exact ⟨a, b⟩
  · obtain ⟨a, -, b, -⟩ := p2 (by omega)
    exact ⟨a, b⟩
  · obtain ⟨-, a, b, -⟩ := (p0 (by exact_mod_cast h5)).1
      ((n15_mod_aux (n15_mul_emod hdet h5)).1 hc)
    exact ⟨b, a⟩
  · obtain ⟨a, -, -, b⟩ := (p0 (by exact_mod_cast h5)).2
      ((n15_mod_aux (n15_mul_emod hdet h5)).2.1 hc)
    exact ⟨a, b⟩

/-! ### The asymptotic in the form of the text -/

/-- `Ψ̃(x) = E(t)·ϱ(γ)(1, 0)ᵀ + O(1)`, `ψ₁(ζe^{−t}) = E₁(t)ϱ(γ)₁₁ + O(1)`,
`ψ₀(ζe^{−t}) = E₀(t)ϱ(γ)₂₁ + O(1)` with `E₁ = q^{−11/60}E`, `E₀ = q^{1/60}E`, for
`0 < t ≤ t₀`, `m²t₀ ≤ 1`. -/
theorem n15_asymp_full {m h : ℕ} {c d : ℤ} (hm : Odd m) (hdet : (m : ℤ) * d + h * c = 1)
    (hc : Even c) {γ : SL(2, ℤ)}
    (hγ : (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![-(h : ℤ), -d; m, -c]) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m))) :
    ∃ (E : ℝ → ℂ) (C t₀ : ℝ), 0 < t₀ ∧ (m : ℝ) ^ 2 * t₀ ≤ 1 ∧
      (∀ t : ℝ, 0 < t →
        ‖E t‖ = Real.sqrt (π / (m * t)) * Real.exp (π ^ 2 / (60 * m ^ 2 * t)) ∧
        ‖qOf (-11 * ((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) / 60) * E t‖ =
          Real.exp (11 * t / 60) *
            (Real.sqrt (π / (m * t)) * Real.exp (π ^ 2 / (60 * m ^ 2 * t))) ∧
        ‖qOf (((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) / 60) * E t‖ =
          Real.exp (-t / 60) *
            (Real.sqrt (π / (m * t)) * Real.exp (π ^ 2 / (60 * m ^ 2 * t)))) ∧
      ∀ t : ℝ, 0 < t → t ≤ t₀ →
        (∀ i : Fin 2, ‖(n15_Psi ((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) -
          E t • ((rrRho γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![1, 0])) i‖ ≤ C) ∧
        ‖n6_c101_psi1 (ζ * (Real.exp (-t) : ℂ)) -
          qOf (-11 * ((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) / 60) * E t *
            rrRho γ 0 0‖ ≤ C ∧
        ‖n6_c101_psi0 (ζ * (Real.exp (-t) : ℂ)) -
          qOf (((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) / 60) * E t * rrRho γ 1 0‖ ≤ C := by
  have hm0 := hm.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have hpi := Real.pi_pos
  obtain ⟨E, C, t₀, ht₀, hmt, hC, hE, hb⟩ := n15_asymp hm hdet hc hγ
  have ht₀1 : t₀ ≤ 1 := by
    have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hm2 ht₀.le]
  have hn1 : ∀ t : ℝ, ‖qOf (-11 * ((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) / 60)‖ =
      Real.exp (11 * t / 60) := fun t ↦ by
    rw [show -11 * ((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) / 60 = ((-(11 / 60) : ℝ) : ℂ) *
      ((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) by push_cast; ring, n11_norm_qOf_mul,
      n11_im_radius]
    congr 1; field_simp
  have hn0 : ∀ t : ℝ, ‖qOf (((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) / 60)‖ =
      Real.exp (-t / 60) := fun t ↦ by
    rw [show ((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) / 60 = ((1 / 60 : ℝ) : ℂ) *
      ((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) by push_cast; ring, n11_norm_qOf_mul,
      n11_im_radius]
    congr 1; field_simp
  refine ⟨E, 3 * C, t₀, ht₀, hmt, fun t ht ↦ ⟨hE t ht, ?_, ?_⟩, fun t ht htt ↦ ?_⟩
  · rw [norm_mul, hn1, hE t ht]
  · rw [norm_mul, hn0, hE t ht]
  have hq : qOf ((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) = ζ * (Real.exp (-t) : ℂ) := by
    rw [n11_qOf_radius, hζ]
  have b := hb t ht htt
  have hn1t := hn1 t
  have hn0t := hn0 t
  obtain ⟨x, hx⟩ : ∃ x : ℂ, x = (h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I := ⟨_, rfl⟩
  rw [← hx] at b hq hn1t hn0t ⊢
  rw [← hq]
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · have e : (n15_Psi x - E t • ((rrRho γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![1, 0])) i =
        n15_Psi x i - E t * rrRho γ i 0 := by
      fin_cases i <;> simp
    rw [e]
    linarith [b i]
  · have e : n6_c101_psi1 (qOf x) - qOf (-11 * x / 60) * E t * rrRho γ 0 0 =
        qOf (-11 * x / 60) * (n15_Psi x 0 - E t * rrRho γ 0 0) := by
      have h1 := n15_qOf_neg_mul (11 * x / 60)
      rw [show -(11 * x / 60) = -11 * x / 60 by ring] at h1
      simp only [n15_Psi, Fin.isValue, cons_val_zero]
      linear_combination (-n6_c101_psi1 (qOf x)) * h1
    rw [e, norm_mul, hn1t]
    have h2 : Real.exp (11 * t / 60) ≤ 3 :=
      (Real.exp_le_exp.2 (by linarith)).trans he3.le
    exact mul_le_mul h2 (b 0) (norm_nonneg _) (by norm_num)
  · have e : n6_c101_psi0 (qOf x) - qOf (x / 60) * E t * rrRho γ 1 0 =
        qOf (x / 60) * (n15_Psi x 1 - E t * rrRho γ 1 0) := by
      have h1 := n15_qOf_neg_mul (-x / 60)
      rw [show -(-x / 60) = x / 60 by ring] at h1
      simp only [n15_Psi, Fin.isValue, cons_val_one, cons_val_zero]
      linear_combination (-n6_c101_psi0 (qOf x)) * h1
    rw [e, norm_mul, hn0t]
    have h2 : Real.exp (-t / 60) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    calc Real.exp (-t / 60) * ‖n15_Psi x 1 - E t * rrRho γ 1 0‖ ≤ 1 * C :=
        mul_le_mul h2 (b 1) (norm_nonneg _) (by norm_num)
      _ ≤ 3 * C := by linarith

/-! ### Growth -/

lemma n15_not_bdd {a v K t₂ : ℝ} (ha : 0 < a) (hv : 0 < v) (ht₂ : 0 < t₂)
    (h : ∀ t : ℝ, 0 < t → t ≤ t₂ → Real.sqrt (a / t) * v ≤ K) : False := by
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = min t₂ (a * v ^ 2 / (K ^ 2 + 1)) := ⟨_, rfl⟩
  have hK : 0 < K ^ 2 + 1 := by positivity
  have ht : 0 < t := by rw [htdef]; exact lt_min ht₂ (by positivity)
  have h1 := h t ht (by rw [htdef]; exact min_le_left _ _)
  have h2 : t ≤ a * v ^ 2 / (K ^ 2 + 1) := by rw [htdef]; exact min_le_right _ _
  have h3 : K ^ 2 + 1 ≤ a / t * v ^ 2 := by
    rw [le_div_iff₀ hK] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ ht]; linarith
  have h4 : 0 ≤ Real.sqrt (a / t) * v := by positivity
  have h5 : (Real.sqrt (a / t) * v) ^ 2 = a / t * v ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h6 : (Real.sqrt (a / t) * v) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ h4 h1 2
  linarith

/-- A function `ψ(t) = E₁(t)·v₀ + O(1)` with `|E₁(t)| ≥ (π/(mt))^{1/2}` and `v₀ ≠ 0` is not
bounded as `t → 0⁺`. -/
lemma n15_growth {m : ℕ} (hm : 0 < m) {E₁ ψ : ℝ → ℂ} {v₀ : ℂ} {C t₀ : ℝ} (ht₀ : 0 < t₀)
    (hE : ∀ t : ℝ, 0 < t → t ≤ t₀ → Real.sqrt (π / (m * t)) ≤ ‖E₁ t‖)
    (hb : ∀ t : ℝ, 0 < t → t ≤ t₀ → ‖ψ t - E₁ t * v₀‖ ≤ C) (hv : v₀ ≠ 0)
    (hbd : ∃ C₁ t₁ : ℝ, 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ → ‖ψ t‖ ≤ C₁) : False := by
  obtain ⟨C₁, t₁, ht₁, h1⟩ := hbd
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hpi := Real.pi_pos
  refine n15_not_bdd (a := π / m) (v := ‖v₀‖) (K := C₁ + C) (t₂ := min t₀ t₁) (by positivity)
    (norm_pos_iff.2 hv) (lt_min ht₀ ht₁) fun t ht htt ↦ ?_
  have ha := hE t ht (htt.trans (min_le_left _ _))
  have hb' := hb t ht (htt.trans (min_le_left _ _))
  have h1' := h1 t ht (htt.trans (min_le_right _ _))
  rw [div_div]
  calc Real.sqrt (π / (m * t)) * ‖v₀‖ ≤ ‖E₁ t‖ * ‖v₀‖ := by gcongr
    _ = ‖E₁ t * v₀‖ := (norm_mul _ _).symm
    _ ≤ ‖ψ t‖ + ‖ψ t - E₁ t * v₀‖ := by
        have := norm_sub_le (ψ t) (ψ t - E₁ t * v₀)
        rwa [sub_sub_cancel] at this
    _ ≤ C₁ + C := add_le_add h1' hb'

/-! ### The theorem -/

lemma n15_sinA_pos : 0 < 2 / √5 * Real.sin (2 * π / 5) := by
  rw [← rrCosA_eq]; exact rrCosA_pos

lemma n15_sinB_pos : 0 < 2 / √5 * Real.sin (π / 5) := by
  rw [← rrCosB_eq]; exact rrCosB_pos

/-- **Theorem 244** (v233). Let `m ≥ 1` be odd, `gcd(h, m) = 1`, `ζ = e(h/m)`, `c` an even
integer and `d` an integer with `md + hc = 1`, `γ = (−h −d; m −c)`. Then for
`x = h/m + it/(2π)`, `t → 0⁺`: `Ψ̃(x) = E(t)·ϱ(γ)·(1, 0)ᵀ + O(1)` with
`|E(t)| = (π/(mt))^{1/2}e^{π²/(60m²t)}`, that is `ψ₁(ζe^{−t}) = E₁(t)ϱ(γ)₁₁ + O(1)` and
`ψ₀(ζe^{−t}) = E₀(t)ϱ(γ)₂₁ + O(1)` with `E₁ = q^{−11/60}E`, `E₀ = q^{1/60}E`,
`|E₁(t)| = e^{11t/60}(π/(mt))^{1/2}e^{π²/(60m²t)}`,
`|E₀(t)| = e^{−t/60}(π/(mt))^{1/2}e^{π²/(60m²t)}`. The table: `(|ϱ(γ)₁₁|, |ϱ(γ)₂₁|)` is
`((2/√5)s₂, (2/√5)s₁)` for `m ≡ ±1 (mod 5)`, `((2/√5)s₁, (2/√5)s₂)` for `m ≡ ±2 (mod 5)`,
`(1, 0)` for `5 ∣ m`, `h ≡ ±1 (mod 5)` and `(0, 1)` for `5 ∣ m`, `h ≡ ±2 (mod 5)`
(`s₁ = sin(π/5)`, `s₂ = sin(2π/5)`). In particular `ψ₁` is bounded on the radius at `ζ` if and
only if `5 ∣ m` and `h ≡ ±2 (mod 5)`, and `ψ₀` if and only if `5 ∣ m` and `h ≡ ±1 (mod 5)`.

Scope: `ϱ` is `QSeries.Modular.rrRho` (Lemma P307 of v233, `n15_p307`), `Ψ̃` is `n15_Psi`, the
powers of `q = e(x)` are `qOf` of the multiples of `x`. `O(1)` is a bound `≤ C` for
`0 < t ≤ t₀`, entry by entry, with one constant for the three statements; `E` is a function
`ℝ → ℂ` with the stated absolute value for every `t > 0` (the text does not write out its
phase). Bounded on the radius means `|ψ_j(ζe^{−t})| ≤ C` for `0 < t ≤ t₁`. `gcd(h, m) = 1`
follows from `md + hc = 1`; `h` is a natural number. The proof is not the one of the text:
Lemma P306 of v233 (Theorems 16, 17 of v24, the Mordell integrals) is not used;
`2Ψ̃ = B − (q^{11/60}f₁, q^{−1/60}f₀)` with the bilateral vector `B` of v236, whose descent is
exact (Lemma P315 (b), `n15_p315_b`), and `f₁`, `f₀` are bounded on the radius (Lemma P314 (b)
of v236).

[formalises: v233 Theorem 244] -/
theorem n15_t244 {m h : ℕ} {c d : ℤ} (hm : Odd m) (hdet : (m : ℤ) * d + h * c = 1)
    (hc : Even c) {γ : SL(2, ℤ)}
    (hγ : (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![-(h : ℤ), -d; m, -c]) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m))) :
    (∃ (E : ℝ → ℂ) (C t₀ : ℝ), 0 < t₀ ∧
      (∀ t : ℝ, 0 < t →
        ‖E t‖ = Real.sqrt (π / (m * t)) * Real.exp (π ^ 2 / (60 * m ^ 2 * t)) ∧
        ‖qOf (-11 * ((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) / 60) * E t‖ =
          Real.exp (11 * t / 60) *
            (Real.sqrt (π / (m * t)) * Real.exp (π ^ 2 / (60 * m ^ 2 * t))) ∧
        ‖qOf (((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) / 60) * E t‖ =
          Real.exp (-t / 60) *
            (Real.sqrt (π / (m * t)) * Real.exp (π ^ 2 / (60 * m ^ 2 * t)))) ∧
      ∀ t : ℝ, 0 < t → t ≤ t₀ →
        (∀ i : Fin 2, ‖(n15_Psi ((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) -
          E t • ((rrRho γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![1, 0])) i‖ ≤ C) ∧
        ‖n6_c101_psi1 (ζ * (Real.exp (-t) : ℂ)) -
          qOf (-11 * ((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) / 60) * E t *
            rrRho γ 0 0‖ ≤ C ∧
        ‖n6_c101_psi0 (ζ * (Real.exp (-t) : ℂ)) -
          qOf (((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) / 60) * E t * rrRho γ 1 0‖ ≤ C) ∧
    ((m % 5 = 1 ∨ m % 5 = 4 → ‖rrRho γ 0 0‖ = 2 / √5 * Real.sin (2 * π / 5) ∧
        ‖rrRho γ 1 0‖ = 2 / √5 * Real.sin (π / 5)) ∧
      (m % 5 = 2 ∨ m % 5 = 3 → ‖rrRho γ 0 0‖ = 2 / √5 * Real.sin (π / 5) ∧
        ‖rrRho γ 1 0‖ = 2 / √5 * Real.sin (2 * π / 5)) ∧
      (5 ∣ m → (h % 5 = 1 ∨ h % 5 = 4 → ‖rrRho γ 0 0‖ = 1 ∧ rrRho γ 1 0 = 0) ∧
        (h % 5 = 2 ∨ h % 5 = 3 → rrRho γ 0 0 = 0 ∧ ‖rrRho γ 1 0‖ = 1))) ∧
    ((∃ C t₁ : ℝ, 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ →
        ‖n6_c101_psi1 (ζ * (Real.exp (-t) : ℂ))‖ ≤ C) ↔ 5 ∣ m ∧ (h % 5 = 2 ∨ h % 5 = 3)) ∧
    ((∃ C t₁ : ℝ, 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ →
        ‖n6_c101_psi0 (ζ * (Real.exp (-t) : ℂ))‖ ≤ C) ↔ 5 ∣ m ∧ (h % 5 = 1 ∨ h % 5 = 4)) := by
  have hm0 := hm.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have hpi := Real.pi_pos
  have hh := n15_coprime hdet
  have htab := n15_table hdet hγ
  obtain ⟨tb1, tb2, tb5⟩ := htab
  have hfull := n15_asymp_full hm hdet hc hγ hζ
  refine ⟨?_, ⟨tb1, tb2, tb5⟩, ⟨fun hbd ↦ ?_, fun h5 ↦ ?_⟩, ⟨fun hbd ↦ ?_, fun h5 ↦ ?_⟩⟩
  · obtain ⟨E, C, t₀, ht₀, -, hE, hb⟩ := hfull
    exact ⟨E, C, t₀, ht₀, hE, hb⟩
  · -- `ψ₁` bounded: `ϱ(γ)₁₁ = 0`
    by_contra hneg
    obtain ⟨E, C, t₀, ht₀, hmt, hE, hb⟩ := hfull
    have hv : rrRho γ 0 0 ≠ 0 := by
      rw [← norm_pos_iff]
      by_cases h5 : 5 ∣ m
      · have h0 := (n15_mod_aux (n15_mul_emod hdet h5)).2.2
        have hc' : h % 5 = 1 ∨ h % 5 = 4 := by
          have : ¬(h % 5 = 2 ∨ h % 5 = 3) := fun hc' ↦ hneg ⟨h5, hc'⟩
          omega
        rw [((tb5 h5).1 hc').1]; exact one_pos
      · have hc' : (m % 5 = 1 ∨ m % 5 = 4) ∨ (m % 5 = 2 ∨ m % 5 = 3) := by omega
        rcases hc' with hc' | hc'
        · rw [(tb1 hc').1]; exact n15_sinA_pos
        · rw [(tb2 hc').1]; exact n15_sinB_pos
    refine n15_growth hm0 (E₁ := fun t ↦
      qOf (-11 * ((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) / 60) * E t)
      (ψ := fun t ↦ n6_c101_psi1 (ζ * (Real.exp (-t) : ℂ))) ht₀ (fun t ht htt ↦ ?_)
      (fun t ht htt ↦ (hb t ht htt).2.1) hv hbd
    rw [(hE t ht).2.1]
    have h1 : 1 ≤ Real.exp (11 * t / 60) := Real.one_le_exp (by positivity)
    have h2 : 1 ≤ Real.exp (π ^ 2 / (60 * m ^ 2 * t)) := Real.one_le_exp (by positivity)
    have h3 : 0 ≤ Real.sqrt (π / (m * t)) := Real.sqrt_nonneg _
    nlinarith [mul_le_mul h1 (le_mul_of_one_le_right h3 h2) h3 (by positivity)]
  · have := (n11_t244_bdd hm h5.1 hh hζ).1 h5.2
    simpa only [Complex.ofReal_exp, Complex.ofReal_neg] using this
  · -- `ψ₀` bounded: `ϱ(γ)₂₁ = 0`
    by_contra hneg
    obtain ⟨E, C, t₀, ht₀, hmt, hE, hb⟩ := hfull
    have hv : rrRho γ 1 0 ≠ 0 := by
      rw [← norm_pos_iff]
      by_cases h5 : 5 ∣ m
      · have h0 := (n15_mod_aux (n15_mul_emod hdet h5)).2.2
        have hc' : h % 5 = 2 ∨ h % 5 = 3 := by
          have : ¬(h % 5 = 1 ∨ h % 5 = 4) := fun hc' ↦ hneg ⟨h5, hc'⟩
          omega
        rw [((tb5 h5).2 hc').2]; exact one_pos
      · have hc' : (m % 5 = 1 ∨ m % 5 = 4) ∨ (m % 5 = 2 ∨ m % 5 = 3) := by omega
        rcases hc' with hc' | hc'
        · rw [(tb1 hc').2]; exact n15_sinB_pos
        · rw [(tb2 hc').2]; exact n15_sinA_pos
    refine n15_growth hm0 (E₁ := fun t ↦
      qOf (((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) / 60) * E t)
      (ψ := fun t ↦ n6_c101_psi0 (ζ * (Real.exp (-t) : ℂ))) ht₀ (fun t ht htt ↦ ?_)
      (fun t ht htt ↦ (hb t ht htt).2.2) hv hbd
    rw [(hE t ht).2.2, ← mul_assoc, mul_comm (Real.exp (-t / 60)), mul_assoc, ← Real.exp_add]
    have hmt' : (m : ℝ) ^ 2 * t ≤ 1 := (mul_le_mul_of_nonneg_left htt (by positivity)).trans hmt
    have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    have ht1 : t ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hm2 ht.le]
    have h0 : 0 ≤ -t / 60 + π ^ 2 / (60 * m ^ 2 * t) := by
      have h4 : 1 / 60 ≤ π ^ 2 / (60 * m ^ 2 * t) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [Real.pi_gt_three]
      linarith
    exact le_mul_of_one_le_right (Real.sqrt_nonneg _) (Real.one_le_exp h0)
  · have := (n11_t244_bdd hm h5.1 hh hζ).2 h5.2
    simpa only [Complex.ofReal_exp, Complex.ofReal_neg] using this

end MockTheta.N15
