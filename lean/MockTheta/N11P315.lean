module

public import MockTheta.N11Vector
public import MockTheta.N9T248
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# v236 Lemma P315 (b), (c): the `Γ₀(2)` descent and the decay of the bilateral series

For odd `m`, `gcd(h, m) = 1`, `ζ = e(h/m)`, `x = h/m + it/(2π)` (so `e(x) = ζe^{−t}`) and the
vectors `B`, `D` of `MockTheta/N11Vector.lean`:

* `n11_p315_b`: the period laws of `B`, `D` and the descent
  `B(x) = λ·M·D(2πi/(m²t) − c/m)`, `|λ| = (π/(mt))^{1/2}`, for all integers `c` (even), `d`
  with `md + hc = 1`, with a unitary matrix `M` that is the word in `𝒮`,
  `diag(e(−11/60), e(1/60))` of a word in `S`, `T` for `±(−h −d; m −c)`;
* `n11_p315_c`: for `5 ∣ m`, the four decay laws, e.g.
  `|2ψ₀(ζe^{−t}) + f₀(ζe^{−t})| = 4(π/(mt))^{1/2}e^{−71π²/(60m²t)}(1 + O(t))` for `h ≡ ±1 (mod 5)`;
* `n11_decay_psi1`, `n11_decay_psi0`, `n11_decay_phi0`, `n11_decay_phi1`: the same in the
  `O`-form `N9.n9_decay` (the hypotheses of `N9.n9_t248`, `N9.n9_c101`);
* `n11_p315`: the whole lemma.

The matrix `M` is the word in `𝒮`, `Δ` given by the Euclidean descent
(`QSeries.Modular.exists_cuspLaw_word`); its entries are not computed. Which of its entries
vanish at `5 ∣ m` is read off from the Rogers–Ramanujan vector `(h, −g)`, which has the same
matrices
(`QSeries.Modular.rr_cusp_shape`): at such a cusp one of `g`, `h` is bounded, so `M` is diagonal
or antidiagonal, and `B₁` or `B₂` is a multiple of absolute value `(π/(mt))^{1/2}` of the
second entry `2p^{71/120}(φ₁(−p)/p − F₁(p)) = −4p^{71/120}(1 + O(p))` of `D`.
-/

@[expose] public section

open Complex Finset Filter Topology Matrix
open scoped QTheory Real MatrixGroups

noncomputable section

namespace MockTheta.N11

open N6 N9 N12 QSeries.Analytic QSeries.Modular

/-! ### The radius -/

lemma n11_qOf_radius (h m : ℕ) (t : ℝ) :
    qOf ((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) =
      cexp (2 * π * I * (h / m)) * (Real.exp (-t) : ℂ) := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [qOf, mul_add, Complex.exp_add, ofReal_exp]
  congr 2
  push_cast
  field_simp
  linear_combination (t : ℂ) * I_sq

lemma n11_sqrt_eq {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    Real.sqrt (π / (m * t)) = Real.sqrt (π / m) * t ^ (-(1 / 2 : ℝ)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [show π / (m * t) = π / m * t⁻¹ by field_simp, Real.sqrt_mul (by positivity),
    Real.sqrt_inv, Real.rpow_neg ht.le, Real.sqrt_eq_rpow t]

lemma n11_norm_of_sq {lam : ℂ} {r : ℝ} (h : ‖lam‖ ^ 2 = r) : ‖lam‖ = Real.sqrt r := by
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

/-- The law of `B` at `x = h/m + it/(2π)` for `5 ∣ m`: the entry of `B` that belongs to the
class of `h` is `λ·c·D₂(Y)` with `|λ|² = π/(mt)`, `|c| = 1`, `Im Y = 2π/(m²t)`. -/
theorem n11_B_radius {m h : ℕ} (hm : Odd m) (h5 : 5 ∣ m) (hh : h.Coprime m) {t : ℝ}
    (ht : 0 < t) : ∃ lam Y c0 c1 : ℂ, ‖lam‖ ^ 2 = π / (m * t) ∧ Y.im = 2 * π / (m ^ 2 * t) ∧
      (h % 5 = 2 ∨ h % 5 = 3 → ‖c0‖ = 1 ∧
        n11_B ((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) 0 = lam * (c0 * n11_D Y 1)) ∧
      (h % 5 = 1 ∨ h % 5 = 4 → ‖c1‖ = 1 ∧
        n11_B ((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) 1 = lam * (c1 * n11_D Y 1)) := by
  have hm0 : (0 : ℤ) < m := by exact_mod_cast hm.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm.pos
  have hcop : IsCoprime (h : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.2 hh
  have h5' : (5 : ℤ) ∣ (m : ℤ) := by exact_mod_cast h5
  obtain ⟨M, c, d, hdet, -, hall⟩ := exists_cuspLaw rrS rrT (rrT * rrT) (m : ℤ) (h : ℤ)
    (by exact_mod_cast hm) hcop
  have hsh := rr_cusp_shape (M : Matrix (Fin 2) (Fin 2) ℂ) hm0 h5' hcop hdet fun x hx ↦ by
    obtain ⟨lam, hlam, hV⟩ := hall 0 rrVec rrVec oddCuspData_rrVec x hx
    rw [pow_zero, mul_one] at hlam
    exact ⟨lam, norm_sq_eq_one_iff.1 hlam, hV⟩
  have hε : 0 < t / (2 * π) := by positivity
  obtain ⟨lam, hlam, hV⟩ := hall 1 n11_B n11_D n11_oddCuspData
    (((h : ℤ) : ℂ) / ((m : ℤ) : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I) (by rw [im_cusp]; exact hε)
  obtain ⟨hmx, hY⟩ := cusp_image hm0 hdet hε
  rw [hY] at hV
  rw [hmx, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_intCast, Complex.norm_real,
    Real.norm_of_nonneg hε.le, pow_one] at hlam
  simp only [Int.cast_natCast] at hV hlam
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℂ, Y = ((-c / m : ℝ) : ℂ) +
      ((1 / ((m : ℝ) ^ 2 * (t / (2 * π))) : ℝ) : ℂ) * I := ⟨_, rfl⟩
  rw [← hYdef] at hV
  have hYim : Y.im = 2 * π / (m ^ 2 * t) := by
    rw [hYdef, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
    field_simp
  have hlam' : ‖lam‖ ^ 2 = π / (m * t) := by
    rw [abs_of_pos (by exact_mod_cast hm0)] at hlam
    rw [show 2 * ((m : ℝ) * (t / (2 * π))) = m * t / π by field_simp] at hlam
    rw [eq_div_iff (by positivity)]
    field_simp at hlam
    linarith
  refine ⟨lam, Y, M 0 1, M 1 1, hlam', hYim, fun hc ↦ ?_, fun hc ↦ ?_⟩
  · obtain ⟨h00, h01, -⟩ := unitary_fin_two_of_diag_eq_zero M (hsh.1 (by omega))
    refine ⟨h01, ?_⟩
    have := congrFun hV 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00] using this
  · have h01 := hsh.2 (by omega)
    obtain ⟨h10, -, h11⟩ := unitary_fin_two_of_offDiag_eq_zero M h01
    refine ⟨h11, ?_⟩
    have := congrFun hV 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10] using this

/-- The law of `D` at `y = 2x + 1 = (2h + m)/m + it/π` for `5 ∣ m`: the entry of `D` that
belongs to the class of `h` is `λ·c·D₂(Y)` with `|λ|² = π/(mt)`, `|c| = 1`,
`Im Y = π/(m²t)`. -/
theorem n11_D_radius {m h : ℕ} (hm : Odd m) (h5 : 5 ∣ m) (hh : h.Coprime m) {t : ℝ}
    (ht : 0 < t) : ∃ lam Y c0 c1 : ℂ, ‖lam‖ ^ 2 = π / (m * t) ∧ Y.im = π / (m ^ 2 * t) ∧
      (h % 5 = 1 ∨ h % 5 = 4 → ‖c0‖ = 1 ∧
        n11_D (((2 * h + m : ℕ) : ℂ) / m + ((t / π : ℝ) : ℂ) * I) 0 =
          lam * (c0 * n11_D Y 1)) ∧
      (h % 5 = 2 ∨ h % 5 = 3 → ‖c1‖ = 1 ∧
        n11_D (((2 * h + m : ℕ) : ℂ) / m + ((t / π : ℝ) : ℂ) * I) 1 =
          lam * (c1 * n11_D Y 1)) := by
  have hm0 : (0 : ℤ) < m := by exact_mod_cast hm.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm.pos
  have h5' : (5 : ℤ) ∣ (m : ℤ) := by exact_mod_cast h5
  have hcopN : (2 * h + m).Coprime m := by
    rw [Nat.coprime_add_self_left]
    exact Nat.Coprime.mul_left (Nat.coprime_two_left.2 hm) hh
  have hcop : IsCoprime ((2 * h + m : ℕ) : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.2 hcopN
  have hoddH : Odd ((2 * h + m : ℕ) : ℤ) := by
    have : Odd (2 * h + m) := by
      rw [Nat.odd_add']; simp [hm]
    exact_mod_cast this
  obtain ⟨M, c, d, hdet, -, hall⟩ := exists_cuspLaw rrS rrT (rrT * rrT) ((2 * h + m : ℕ) : ℤ)
    (-(m : ℤ)) hoddH (by rw [IsCoprime.neg_left_iff]; exact hcop.symm)
  have hdet' : (m : ℤ) * -c + ((2 * h + m : ℕ) : ℤ) * d = 1 := by linarith
  have hD := cuspLaw_dual n11_oddCuspData (hall 1 n11_B n11_D n11_oddCuspData)
  have hR := cuspLaw_dual oddCuspData_rrVec (hall 0 rrVec rrVec oddCuspData_rrVec)
  generalize (rrS⁻¹ * M : unitaryGroup (Fin 2) ℂ) = N at hD hR
  have harg : ∀ y : ℂ, -((d : ℂ) * y - c) = -((d : ℂ) * y + ((-c : ℤ) : ℂ)) := fun y ↦ by
    push_cast; ring
  have hsh := rr_cusp_shape (N : Matrix (Fin 2) (Fin 2) ℂ)
    hm0 h5' hcop hdet' fun y hy ↦ by
      obtain ⟨lam, hlam, hV⟩ := hR y hy
      rw [pow_zero, mul_one] at hlam
      rw [harg] at hV
      exact ⟨lam, norm_sq_eq_one_iff.1 hlam, hV⟩
  have hε : 0 < t / π := by positivity
  obtain ⟨lam, hlam, hV⟩ := hD
    ((((2 * h + m : ℕ) : ℤ) : ℂ) / ((m : ℤ) : ℂ) + ((t / π : ℝ) : ℂ) * I)
    (by rw [im_cusp]; exact hε)
  obtain ⟨hmx, hY⟩ := cusp_image hm0 hdet' hε
  rw [harg, hY] at hV
  rw [hmx, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_intCast, Complex.norm_real,
    Real.norm_of_nonneg hε.le, pow_one] at hlam
  simp only [Int.cast_natCast] at hV hlam
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℂ, Y = ((-d / m : ℝ) : ℂ) +
      ((1 / ((m : ℝ) ^ 2 * (t / π)) : ℝ) : ℂ) * I := ⟨_, rfl⟩
  rw [← hYdef] at hV
  have hYim : Y.im = π / (m ^ 2 * t) := by
    rw [hYdef, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
    field_simp
  have hlam' : ‖lam‖ ^ 2 = π / (m * t) := by
    rw [abs_of_pos (by exact_mod_cast hm0)] at hlam
    rw [show (m : ℝ) * (t / π) = m * t / π by field_simp] at hlam
    rw [eq_div_iff (by positivity)]
    field_simp at hlam
    linarith
  obtain ⟨k, rfl⟩ := h5
  refine ⟨lam, Y, N 0 1, N 1 1, hlam', hYim, fun hc ↦ ?_, fun hc ↦ ?_⟩
  · obtain ⟨h00, h01, -⟩ := unitary_fin_two_of_diag_eq_zero N (hsh.1 (by push_cast; omega))
    refine ⟨h01, ?_⟩
    have := congrFun hV 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00] using this
  · have h01 := hsh.2 (by push_cast; omega)
    obtain ⟨h10, -, h11⟩ := unitary_fin_two_of_offDiag_eq_zero N h01
    refine ⟨h11, ?_⟩
    have := congrFun hV 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10] using this

/-! ### Lemma P315 (b) -/

lemma n11_B_add_int (x : ℂ) (l : ℤ) : n11_B (x + l) =
    ![qOf (11 * l / 60) * n11_B x 0, qOf (-l / 60) * n11_B x 1] := by
  have e1 : qOf (11 * (x + l) / 60) = qOf (11 * l / 60) * qOf (11 * x / 60) := by
    rw [← qOf_add]; congr 1; ring
  have e2 : qOf (-(x + l) / 60) = qOf (-l / 60) * qOf (-x / 60) := by
    rw [← qOf_add]; congr 1; ring
  ext i
  fin_cases i
  · simp only [n11_B, Fin.zero_eta, Fin.isValue, cons_val_zero]
    rw [qOf_add_intCast, e1, mul_assoc]
  · simp only [n11_B, Fin.mk_one, Fin.isValue, cons_val_one, cons_val_zero]
    rw [qOf_add_intCast, e2, mul_assoc]

lemma n11_D_add_int (y : ℂ) (k : ℤ) : n11_D (y + 2 * k) =
    ![qOf (-k / 120) * n11_D y 0, qOf (71 * k / 120) * n11_D y 1] := by
  have ep : qOf ((y + 2 * k) / 2) = qOf (y / 2) := by
    rw [show (y + 2 * k) / 2 = y / 2 + k by ring, qOf_add_intCast]
  have e1 : qOf (-(y + 2 * k) / 240) = qOf (-k / 120) * qOf (-y / 240) := by
    rw [← qOf_add]; congr 1; ring
  have e2 : qOf (71 * (y + 2 * k) / 240) = qOf (71 * k / 120) * qOf (71 * y / 240) := by
    rw [← qOf_add]; congr 1; ring
  ext i
  fin_cases i
  · simp only [n11_D, Fin.zero_eta, Fin.isValue, cons_val_zero]
    rw [ep, e1]; ring
  · simp only [n11_D, Fin.mk_one, Fin.isValue, cons_val_one, cons_val_zero]
    rw [ep, e2]; ring

/-- **Lemma P315 (b)** (v236): the periods of `B`, `D` and the `Γ₀(2)` descent. For `l, k ∈ ℤ`,
`B(x + l) = diag(e(11l/60), e(−l/60))·B(x)`, `D(y + 2k) = diag(e(−k/120), e(71k/120))·D(y)`;
and for odd `m ≥ 1`, integers `c` (even), `d` with `md + hc = 1`, `γ = (−h −d; m −c)` and
`x = h/m + it/(2π)`, `t > 0`: `B(x) = λ·ϱ(γ)·D(2πi/(m²t) − c/m)` with `|λ| = (π/(mt))^{1/2}`.

Scope: the period matrices `e(l/6)ϱ(T^{−l})`, `e(−k/24)ϱ(T^{−2k})` are written out as the
diagonal matrices above. The representation `ϱ` (Lemma P307 of v233: `ϱ(S) = 𝒮`,
`ϱ(T) = e(1/6)·diag(e(−11/60), e(1/60))`, a homomorphism of `PSL₂(ℤ)` modulo `±1`) is not
constructed; `ϱ(γ)` is a unitary matrix `M` with an element `g = ±γ` of `SL₂(ℤ)` such that
`(M, g)` lies in the subgroup of `U(2) × SL₂(ℤ)` generated by `(𝒮, S)` and
`(diag(e(−11/60), e(1/60)), T)`: `M` is `ϱ` evaluated along a word in `S`, `T` for `±γ`, up to
the scalars `e(1/6)`, which go into `λ`. `M`, `g` depend on `m, h, c, d` only. The scalar
`μ_n(x)^{−1}(π/t_n)^{1/2}` is a complex number `λ` of the stated absolute value. `gcd(h, m) = 1`
follows from `md + hc = 1`.

The form of the text, with the representation `ϱ` constructed, is `MockTheta.N15.n15_p315_b`
(`MockTheta/N15P315.lean`), which carries the tag. -/
theorem n11_p315_b :
    (∀ (x : ℂ) (l : ℤ), n11_B (x + l) =
      ![qOf (11 * l / 60) * n11_B x 0, qOf (-l / 60) * n11_B x 1]) ∧
    (∀ (y : ℂ) (k : ℤ), n11_D (y + 2 * k) =
      ![qOf (-k / 120) * n11_D y 0, qOf (71 * k / 120) * n11_D y 1]) ∧
    ∀ (m h : ℕ) (c d : ℤ), Odd m → (m : ℤ) * d + h * c = 1 → Even c →
      ∃ (M : unitaryGroup (Fin 2) ℂ) (g : SL(2, ℤ)),
        ((g : Matrix (Fin 2) (Fin 2) ℤ) = !![-(h : ℤ), -d; m, -c] ∨
          (g : Matrix (Fin 2) (Fin 2) ℤ) = !![(h : ℤ), d; -m, c]) ∧
        (M, g) ∈ Subgroup.closure ({(rrS, ModularGroup.S), (rrT⁻¹, ModularGroup.T)} :
          Set (unitaryGroup (Fin 2) ℂ × SL(2, ℤ))) ∧
        ∀ t : ℝ, 0 < t → ∃ lam : ℂ, ‖lam‖ = Real.sqrt (π / (m * t)) ∧
          n11_B ((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) = lam •
            ((M : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
              n11_D (2 * π * I / (m ^ 2 * t) - c / m)) := by
  refine ⟨n11_B_add_int, n11_D_add_int, fun m h c d hm hdet hc ↦ ?_⟩
  have hm0 : (0 : ℤ) < m := by exact_mod_cast hm.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm.pos
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.pos.ne'
  obtain ⟨M, g, hw, hg, hall⟩ := exists_cuspLaw_of_det rrS rrT (rrT * rrT)
    (m := (m : ℤ)) (h := (h : ℤ)) (by exact_mod_cast hm) hdet hc
  refine ⟨M, g, hg, hw.mem_closure, fun t ht ↦ ?_⟩
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hε : 0 < t / (2 * π) := by positivity
  obtain ⟨lam, hlam, hV⟩ := hall 1 n11_B n11_D n11_oddCuspData
    (((h : ℤ) : ℂ) / ((m : ℤ) : ℂ) + ((t / (2 * π) : ℝ) : ℂ) * I) (by rw [im_cusp]; exact hε)
  obtain ⟨hmx, hY⟩ := cusp_image hm0 hdet hε
  rw [hY] at hV
  rw [hmx, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_intCast, Complex.norm_real,
    Real.norm_of_nonneg hε.le, pow_one] at hlam
  simp only [Int.cast_natCast] at hV hlam
  refine ⟨lam, n11_norm_of_sq ?_, ?_⟩
  · rw [abs_of_pos (by exact_mod_cast hm0)] at hlam
    rw [show 2 * ((m : ℝ) * (t / (2 * π))) = m * t / π by field_simp] at hlam
    rw [eq_div_iff (by positivity)]
    field_simp at hlam
    linarith
  · rw [hV]
    congr 3
    push_cast
    field_simp
    ring

/-! ### Lemma P315 (c) -/

lemma n11_im_radius (h m : ℕ) (ε : ℝ) : ((h : ℂ) / m + (ε : ℂ) * I).im = ε := by
  simp

lemma n11_norm_qOf_mul (a : ℝ) (w : ℂ) :
    ‖qOf ((a : ℂ) * w)‖ = Real.exp (-(2 * π * a * w.im)) := by
  rw [norm_qOf]; congr 1; simp; ring

lemma n11_qOf_add_half (x : ℂ) : qOf (x + 1 / 2) = -qOf x := by
  rw [qOf_add, show qOf (1 / 2) = -1 by
    rw [qOf, show 2 * π * I * (1 / 2 : ℂ) = π * I by ring, Complex.exp_pi_mul_I]]
  ring

lemma n11_half_y {m : ℕ} (hm : 0 < m) (h : ℕ) (t : ℝ) :
    (((2 * h + m : ℕ) : ℂ) / m + ((t / π : ℝ) : ℂ) * I) / 2 =
      ((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) + 1 / 2 := by
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp
  ring

lemma n11_g_neg {Q : ℂ} (hQ : Q ≠ 0) :
    n11_g (-Q) = -(n6_c101_phi1 Q + Q * n6_c101_F1 (-Q)) / Q := by
  rw [n11_g, neg_neg]; field_simp; ring

/-- From `X = λ·c·D₂(Y)` to the absolute value of `X`. -/
lemma n11_case {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) {lam Y c : ℂ} {s κ : ℝ} (hs : 1 ≤ s)
    (hκ : κ = 71 * s / 120) (hlam : ‖lam‖ ^ 2 = π / (m * t))
    (hYim : Y.im = s * π / (m ^ 2 * t)) (hc : ‖c‖ = 1) {X : ℂ}
    (hX : X = lam * (c * n11_D Y 1)) :
    ∃ p : ℂ, p ≠ 0 ∧ ‖p‖ ≤ Real.exp (-(π ^ 2 / (m ^ 2 * t))) ∧
      ‖X‖ = 2 * (Real.sqrt (π / (m * t)) * Real.exp (-(κ * π ^ 2 / (m ^ 2 * t)))) *
        ‖n11_g p‖ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨qOf (Y / 2), qOf_ne_zero _, ?_, ?_⟩
  · rw [show Y / 2 = ((1 / 2 : ℝ) : ℂ) * Y by push_cast; ring, n11_norm_qOf_mul, hYim,
      Real.exp_le_exp, neg_le_neg_iff]
    rw [show 2 * π * (1 / 2) * (s * π / (m ^ 2 * t)) = s * (π ^ 2 / (m ^ 2 * t)) by ring]
    have : 0 ≤ π ^ 2 / ((m : ℝ) ^ 2 * t) := by positivity
    nlinarith
  · rw [hX, norm_mul, norm_mul, hc, one_mul, n11_norm_of_sq hlam]
    simp only [n11_D, Fin.isValue, cons_val_one, cons_val_zero]
    rw [norm_mul, norm_mul, show (71 : ℂ) * Y / 240 = ((71 / 240 : ℝ) : ℂ) * Y by
      push_cast; ring, n11_norm_qOf_mul, hYim, hκ]
    rw [show -(2 * π * (71 / 240) * (s * π / (m ^ 2 * t))) =
      -(71 * s / 120 * π ^ 2 / (m ^ 2 * t)) by ring]
    norm_num
    ring

/-- The remainder: `c₀e^{at}R(t)|g(p)| = 2c₀R(t)(1 + O(t))` for `|p| ≤ e^{−π²/(m²t)}`. -/
lemma n11_finish {m : ℕ} (hm : 0 < m) {κ a c₀ : ℝ} (ha : |a| ≤ 1) (hc₀ : 0 ≤ c₀) {F : ℝ → ℝ}
    (h : ∀ t : ℝ, 0 < t → ∃ p : ℂ, p ≠ 0 ∧ ‖p‖ ≤ Real.exp (-(π ^ 2 / (m ^ 2 * t))) ∧
      F t = c₀ * Real.exp (a * t) * (Real.sqrt (π / (m * t)) *
        Real.exp (-(κ * π ^ 2 / (m ^ 2 * t)))) * ‖n11_g p‖) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      |F t - 2 * c₀ * (Real.sqrt (π / (m * t)) * Real.exp (-(κ * π ^ 2 / (m ^ 2 * t))))| ≤
        C * t * (Real.sqrt (π / (m * t)) * Real.exp (-(κ * π ^ 2 / (m ^ 2 * t)))) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨c₀ * (28 + 12 * m ^ 2), 1 / (m : ℝ) ^ 2, by positivity, fun t ht ht0 ↦ ?_⟩
  obtain ⟨p, hp0, hp, hF⟩ := h t ht
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Real.sqrt (π / (m * t)) *
      Real.exp (-(κ * π ^ 2 / (m ^ 2 * t))) := ⟨_, rfl⟩
  rw [← hR] at hF ⊢
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hmt : (m : ℝ) ^ 2 * t ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at ht0; linarith
  have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have ht1 : t ≤ 1 := by nlinarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = π ^ 2 / (m ^ 2 * t) := ⟨_, rfl⟩
  have hmu : (m : ℝ) ^ 2 * t * u = π ^ 2 := by rw [hu]; field_simp
  have hu9 : 9 ≤ u := by nlinarith [Real.pi_gt_three, mul_pos (pow_pos hm' 2) ht]
  have hpu : ‖p‖ ≤ 1 / (1 + u) := by
    rw [← hu] at hp
    refine hp.trans ?_
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp u])
  have hp4 : ‖p‖ ≤ 1 / 4 :=
    hpu.trans (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hpt : ‖p‖ ≤ m ^ 2 * t := by
    refine hpu.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [Real.pi_gt_three, mul_pos (pow_pos hm' 2) ht]
  have hg := n11_g_add_two_le hp0 hp4
  have hg2 : |‖n11_g p‖ - 2| ≤ 12 * (m ^ 2 * t) := by
    have := abs_norm_sub_norm_le (n11_g p) (-2 : ℂ)
    rw [norm_neg, sub_neg_eq_add, show ‖(2 : ℂ)‖ = 2 by norm_num] at this
    linarith
  have he : |Real.exp (a * t) - 1| ≤ 2 * t := by
    have h1 : |a * t| ≤ t := by
      rw [abs_mul, abs_of_pos ht]; nlinarith [abs_nonneg a]
    refine (Real.abs_exp_sub_one_le (h1.trans ht1)).trans (by linarith)
  have hgn : ‖n11_g p‖ ≤ 14 := by
    have := (abs_le.1 hg2).2; linarith
  rw [hF, show c₀ * Real.exp (a * t) * R * ‖n11_g p‖ - 2 * c₀ * R =
    c₀ * R * ((Real.exp (a * t) - 1) * ‖n11_g p‖ + (‖n11_g p‖ - 2)) by ring,
    abs_mul, abs_of_nonneg (mul_nonneg hc₀ hR0)]
  have key : |(Real.exp (a * t) - 1) * ‖n11_g p‖ + (‖n11_g p‖ - 2)| ≤
      (28 + 12 * m ^ 2) * t := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
    nlinarith [abs_nonneg (Real.exp (a * t) - 1), norm_nonneg (n11_g p)]
  calc c₀ * R * |(Real.exp (a * t) - 1) * ‖n11_g p‖ + (‖n11_g p‖ - 2)|
      ≤ c₀ * R * ((28 + 12 * m ^ 2) * t) := by gcongr
    _ = c₀ * (28 + 12 * m ^ 2) * t * R := by ring

/-- **Lemma P315 (c)** (v236), exponential decay at `5 ∣ m`: for odd `m` with `5 ∣ m`,
`gcd(h, m) = 1`, `ζ = e(h/m)`, as `t → 0⁺`:
`|2ψ₁(ζe^{−t}) + f₁(ζe^{−t})| = 4(π/(mt))^{1/2}e^{−71π²/(60m²t)}(1 + O(t))` if `h ≡ ±2 (mod 5)`,
`|2ψ₀(ζe^{−t}) + f₀(ζe^{−t})| = 4(π/(mt))^{1/2}e^{−71π²/(60m²t)}(1 + O(t))` if `h ≡ ±1 (mod 5)`,
`|φ₀(ζe^{−t}) + F₀(−ζe^{−t}) − 1| = 2(π/(mt))^{1/2}e^{−71π²/(120m²t)}(1 + O(t))` if `h ≡ ±1`,
`|φ₁(ζe^{−t}) + ζe^{−t}F₁(−ζe^{−t})| = 2(π/(mt))^{1/2}e^{−71π²/(120m²t)}(1 + O(t))` if `h ≡ ±2`.

Scope: `X = P(1 + O(t))` is read as: there are `C`, `t₀ > 0` with `|X − P| ≤ C·t·P` for
`0 < t ≤ t₀`; `(π/(mt))^{1/2}` is `Real.sqrt (π / (m * t))`. The functions are those of
`MockTheta/N6C101.lean`.

[formalises: v236 Lemma P315 (c)] -/
theorem n11_p315_c {m h : ℕ} (hm : Odd m) (h5 : 5 ∣ m) (hh : h.Coprime m) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m))) :
    (h % 5 = 2 ∨ h % 5 = 3 → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      |‖2 * n6_c101_psi1 (ζ * (Real.exp (-t) : ℂ)) + n6_c101_f1 (ζ * (Real.exp (-t) : ℂ))‖ -
        2 * 2 * (Real.sqrt (π / (m * t)) * Real.exp (-(71 / 60 * π ^ 2 / (m ^ 2 * t))))| ≤
      C * t * (Real.sqrt (π / (m * t)) * Real.exp (-(71 / 60 * π ^ 2 / (m ^ 2 * t))))) ∧
    (h % 5 = 1 ∨ h % 5 = 4 → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      |‖2 * n6_c101_psi0 (ζ * (Real.exp (-t) : ℂ)) + n6_c101_f0 (ζ * (Real.exp (-t) : ℂ))‖ -
        2 * 2 * (Real.sqrt (π / (m * t)) * Real.exp (-(71 / 60 * π ^ 2 / (m ^ 2 * t))))| ≤
      C * t * (Real.sqrt (π / (m * t)) * Real.exp (-(71 / 60 * π ^ 2 / (m ^ 2 * t))))) ∧
    (h % 5 = 1 ∨ h % 5 = 4 → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      |‖n6_c101_phi0 (ζ * (Real.exp (-t) : ℂ)) + n6_c101_F0 (-(ζ * (Real.exp (-t) : ℂ))) - 1‖ -
        2 * 1 * (Real.sqrt (π / (m * t)) * Real.exp (-(71 / 120 * π ^ 2 / (m ^ 2 * t))))| ≤
      C * t * (Real.sqrt (π / (m * t)) * Real.exp (-(71 / 120 * π ^ 2 / (m ^ 2 * t))))) ∧
    (h % 5 = 2 ∨ h % 5 = 3 → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      |‖n6_c101_phi1 (ζ * (Real.exp (-t) : ℂ)) +
          ζ * (Real.exp (-t) : ℂ) * n6_c101_F1 (-(ζ * (Real.exp (-t) : ℂ)))‖ -
        2 * 1 * (Real.sqrt (π / (m * t)) * Real.exp (-(71 / 120 * π ^ 2 / (m ^ 2 * t))))| ≤
      C * t * (Real.sqrt (π / (m * t)) * Real.exp (-(71 / 120 * π ^ 2 / (m ^ 2 * t))))) := by
  have hm0 := hm.pos
  have hq : ∀ t : ℝ, qOf ((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) =
      ζ * (Real.exp (-t) : ℂ) := fun t ↦ by rw [n11_qOf_radius, hζ]
  have hxim : ∀ t : ℝ, ((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I).im = t / (2 * π) :=
    fun t ↦ n11_im_radius h m _
  have hyim : ∀ t : ℝ, (((2 * h + m : ℕ) : ℂ) / m + ((t / π : ℝ) : ℂ) * I).im = t / π :=
    fun t ↦ n11_im_radius (2 * h + m) m _
  have hqy : ∀ t : ℝ, qOf ((((2 * h + m : ℕ) : ℂ) / m + ((t / π : ℝ) : ℂ) * I) / 2) =
      -(ζ * (Real.exp (-t) : ℂ)) := fun t ↦ by
    rw [n11_half_y hm0, n11_qOf_add_half, hq]
  have hpi := Real.pi_pos
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_, fun hc ↦ ?_, fun hc ↦ ?_⟩
  · refine n11_finish hm0 (κ := 71 / 60) (a := 11 / 60) (c₀ := 2)
      (by rw [abs_of_pos (by norm_num)]; norm_num) (by norm_num) (F := fun t ↦
      ‖2 * n6_c101_psi1 (ζ * (Real.exp (-t) : ℂ)) + n6_c101_f1 (ζ * (Real.exp (-t) : ℂ))‖)
      fun t ht ↦ ?_
    obtain ⟨lam, Y, c0, c1, hlam, hYim, h0, -⟩ := n11_B_radius hm h5 hh ht
    obtain ⟨hc0, hB⟩ := h0 hc
    obtain ⟨p, hp0, hp, hn⟩ := n11_case hm0 ht (s := 2) (κ := 71 / 60) (by norm_num)
      (by norm_num) hlam hYim hc0 hB
    refine ⟨p, hp0, hp, ?_⟩
    simp only [n11_B, Fin.isValue, cons_val_zero] at hn
    rw [norm_mul, show (11 : ℂ) * ((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) / 60 =
      ((11 / 60 : ℝ) : ℂ) * ((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) by push_cast; ring,
      n11_norm_qOf_mul, hxim, hq,
      show -(2 * π * (11 / 60) * (t / (2 * π))) = -(11 / 60 * t) by field_simp] at hn
    have e : Real.exp (11 / 60 * t) * Real.exp (-(11 / 60 * t)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination Real.exp (11 / 60 * t) * hn - ‖2 * n6_c101_psi1 (ζ *
      (Real.exp (-t) : ℂ)) + n6_c101_f1 (ζ * (Real.exp (-t) : ℂ))‖ * e
  · refine n11_finish hm0 (κ := 71 / 60) (a := -(1 / 60)) (c₀ := 2)
      (by rw [abs_neg, abs_of_pos (by norm_num)]; norm_num) (by norm_num) (F := fun t ↦
      ‖2 * n6_c101_psi0 (ζ * (Real.exp (-t) : ℂ)) + n6_c101_f0 (ζ * (Real.exp (-t) : ℂ))‖)
      fun t ht ↦ ?_
    obtain ⟨lam, Y, c0, c1, hlam, hYim, -, h1⟩ := n11_B_radius hm h5 hh ht
    obtain ⟨hc1, hB⟩ := h1 hc
    obtain ⟨p, hp0, hp, hn⟩ := n11_case hm0 ht (s := 2) (κ := 71 / 60) (by norm_num)
      (by norm_num) hlam hYim hc1 hB
    refine ⟨p, hp0, hp, ?_⟩
    simp only [n11_B, Fin.isValue, cons_val_one, cons_val_zero] at hn
    rw [norm_mul, show -((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) / 60 =
      ((-(1 / 60) : ℝ) : ℂ) * ((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) by push_cast; ring,
      n11_norm_qOf_mul, hxim, hq,
      show -(2 * π * -(1 / 60) * (t / (2 * π))) = 1 / 60 * t by field_simp] at hn
    have e : Real.exp (-(1 / 60) * t) * Real.exp (1 / 60 * t) = 1 := by
      rw [← Real.exp_add, show -(1 / 60) * t + 1 / 60 * t = 0 by ring, Real.exp_zero]
    linear_combination Real.exp (-(1 / 60) * t) * hn - ‖2 * n6_c101_psi0 (ζ *
      (Real.exp (-t) : ℂ)) + n6_c101_f0 (ζ * (Real.exp (-t) : ℂ))‖ * e
  · refine n11_finish hm0 (κ := 71 / 120) (a := -(1 / 120)) (c₀ := 1)
      (by rw [abs_neg, abs_of_pos (by norm_num)]; norm_num) (by norm_num) (F := fun t ↦
      ‖n6_c101_phi0 (ζ * (Real.exp (-t) : ℂ)) + n6_c101_F0 (-(ζ * (Real.exp (-t) : ℂ))) - 1‖)
      fun t ht ↦ ?_
    obtain ⟨lam, Y, c0, c1, hlam, hYim, h0, -⟩ := n11_D_radius hm h5 hh ht
    obtain ⟨hc0, hD⟩ := h0 hc
    obtain ⟨p, hp0, hp, hn⟩ := n11_case hm0 ht (s := 1) (κ := 71 / 120) le_rfl
      (by norm_num) hlam (by rw [hYim, one_mul]) hc0 hD
    refine ⟨p, hp0, hp, ?_⟩
    simp only [n11_D, Fin.isValue, cons_val_zero] at hn
    rw [hqy, neg_neg, norm_mul, norm_mul,
      show -(((2 * h + m : ℕ) : ℂ) / m + ((t / π : ℝ) : ℂ) * I) / 240 = ((-(1 / 240) : ℝ) : ℂ) *
        (((2 * h + m : ℕ) : ℂ) / m + ((t / π : ℝ) : ℂ) * I) by push_cast; ring,
      n11_norm_qOf_mul, hyim,
      show -(2 * π * -(1 / 240) * (t / π)) = 1 / 120 * t by field_simp; ring,
      show ‖(2 : ℂ)‖ = 2 by norm_num] at hn
    have e : Real.exp (-(1 / 120) * t) * Real.exp (1 / 120 * t) = 1 := by
      rw [← Real.exp_add, show -(1 / 120) * t + 1 / 120 * t = 0 by ring, Real.exp_zero]
    linear_combination Real.exp (-(1 / 120) * t) / 2 * hn - ‖n6_c101_phi0 (ζ *
      (Real.exp (-t) : ℂ)) + n6_c101_F0 (-(ζ * (Real.exp (-t) : ℂ))) - 1‖ * e
  · refine n11_finish hm0 (κ := 71 / 120) (a := -(49 / 120)) (c₀ := 1)
      (by rw [abs_neg, abs_of_pos (by norm_num)]; norm_num) (by norm_num) (F := fun t ↦
      ‖n6_c101_phi1 (ζ * (Real.exp (-t) : ℂ)) +
        ζ * (Real.exp (-t) : ℂ) * n6_c101_F1 (-(ζ * (Real.exp (-t) : ℂ)))‖)
      fun t ht ↦ ?_
    obtain ⟨lam, Y, c0, c1, hlam, hYim, -, h1⟩ := n11_D_radius hm h5 hh ht
    obtain ⟨hc1, hD⟩ := h1 hc
    obtain ⟨p, hp0, hp, hn⟩ := n11_case hm0 ht (s := 1) (κ := 71 / 120) le_rfl
      (by norm_num) hlam (by rw [hYim, one_mul]) hc1 hD
    refine ⟨p, hp0, hp, ?_⟩
    have hqn : ‖ζ * (Real.exp (-t) : ℂ)‖ = Real.exp (-t) := by
      rw [← hq, norm_qOf, hxim]; congr 1; field_simp
    have hq0 : ζ * (Real.exp (-t) : ℂ) ≠ 0 := by rw [← hq]; exact qOf_ne_zero _
    have hg : n11_g (-(ζ * (Real.exp (-t) : ℂ))) = -(n6_c101_phi1 (ζ * (Real.exp (-t) : ℂ)) +
        ζ * (Real.exp (-t) : ℂ) * n6_c101_F1 (-(ζ * (Real.exp (-t) : ℂ)))) /
        (ζ * (Real.exp (-t) : ℂ)) := by
      exact n11_g_neg hq0
    simp only [n11_D, Fin.isValue, cons_val_one, cons_val_zero] at hn
    rw [hqy, hg, norm_mul, norm_mul, norm_div, norm_neg, hqn,
      show (71 : ℂ) * (((2 * h + m : ℕ) : ℂ) / m + ((t / π : ℝ) : ℂ) * I) / 240 =
        ((71 / 240 : ℝ) : ℂ) * (((2 * h + m : ℕ) : ℂ) / m + ((t / π : ℝ) : ℂ) * I) by
        push_cast; ring,
      n11_norm_qOf_mul, hyim,
      show -(2 * π * (71 / 240) * (t / π)) = -(71 / 120 * t) by field_simp; ring,
      show ‖(2 : ℂ)‖ = 2 by norm_num] at hn
    have e : Real.exp (-(49 / 120) * t) * (Real.exp (-(71 / 120 * t)) / Real.exp (-t)) = 1 := by
      rw [← Real.exp_sub, ← Real.exp_add,
        show -(49 / 120) * t + (-(71 / 120 * t) - -t) = 0 by ring, Real.exp_zero]
    linear_combination Real.exp (-(49 / 120) * t) / 2 * hn - ‖n6_c101_phi1 (ζ *
      (Real.exp (-t) : ℂ)) + ζ * (Real.exp (-t) : ℂ) *
      n6_c101_F1 (-(ζ * (Real.exp (-t) : ℂ)))‖ * e

/-! ### The `O`-form -/

lemma n11_decay_of_exact {m : ℕ} (hm : 0 < m) {κ c₀ : ℝ} {ζ : ℂ} {g : ℂ → ℂ}
    (h : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      |‖g (ζ * (Real.exp (-t) : ℂ))‖ -
        2 * c₀ * (Real.sqrt (π / (m * t)) * Real.exp (-(κ * π ^ 2 / (m ^ 2 * t))))| ≤
      C * t * (Real.sqrt (π / (m * t)) * Real.exp (-(κ * π ^ 2 / (m ^ 2 * t))))) :
    n9_decay m κ ζ g := by
  obtain ⟨C, t₀, ht₀, hb⟩ := h
  refine ⟨(2 * |c₀| + |C| * t₀) * Real.sqrt (π / m), t₀, ht₀, fun t ht htt ↦ ?_⟩
  have h1 := (abs_le.1 (hb t ht htt)).2
  rw [n11_sqrt_eq hm ht] at h1
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.sqrt (π / m) * t ^ (-(1 / 2 : ℝ)) *
      Real.exp (-(κ * π ^ 2 / (m ^ 2 * t))) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have h2 : 2 * c₀ + C * t ≤ 2 * |c₀| + |C| * t₀ := by
    nlinarith [le_abs_self c₀, le_abs_self C, abs_nonneg C]
  calc ‖g (ζ * (Real.exp (-t) : ℂ))‖ ≤ (2 * c₀ + C * t) * X := by rw [hX]; linarith
    _ ≤ (2 * |c₀| + |C| * t₀) * X := by gcongr
    _ = _ := by rw [hX]; ring

/-- The decay of `2ψ₁ + f₁` (hypothesis `hP1` of `N9.n9_t248_a`). -/
theorem n11_decay_psi1 {m h : ℕ} (hm : Odd m) (h5 : 5 ∣ m) (hh : h.Coprime m) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m))) (hc : h % 5 = 2 ∨ h % 5 = 3) :
    n9_decay m (71 / 60) ζ (fun q ↦ 2 * n6_c101_psi1 q + n6_c101_f1 q) :=
  n11_decay_of_exact hm.pos ((n11_p315_c hm h5 hh hζ).1 hc)

/-- The decay of `2ψ₀ + f₀` (hypothesis `hP0` of `N9.n9_t248_a`). -/
theorem n11_decay_psi0 {m h : ℕ} (hm : Odd m) (h5 : 5 ∣ m) (hh : h.Coprime m) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m))) (hc : h % 5 = 1 ∨ h % 5 = 4) :
    n9_decay m (71 / 60) ζ (fun q ↦ 2 * n6_c101_psi0 q + n6_c101_f0 q) :=
  n11_decay_of_exact hm.pos ((n11_p315_c hm h5 hh hζ).2.1 hc)

/-- The decay of `φ₀(q) + F₀(−q) − 1` (hypothesis `hQ0` of `N9.n9_t248_b`). -/
theorem n11_decay_phi0 {m h : ℕ} (hm : Odd m) (h5 : 5 ∣ m) (hh : h.Coprime m) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m))) (hc : h % 5 = 1 ∨ h % 5 = 4) :
    n9_decay m (71 / 120) ζ (fun q ↦ n6_c101_phi0 q + n6_c101_F0 (-q) - 1) :=
  n11_decay_of_exact hm.pos ((n11_p315_c hm h5 hh hζ).2.2.1 hc)

/-- The decay of `φ₁(q) + qF₁(−q)` (hypothesis `hQ1` of `N9.n9_t248_b`). -/
theorem n11_decay_phi1 {m h : ℕ} (hm : Odd m) (h5 : 5 ∣ m) (hh : h.Coprime m) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m))) (hc : h % 5 = 2 ∨ h % 5 = 3) :
    n9_decay m (71 / 120) ζ (fun q ↦ n6_c101_phi1 q + q * n6_c101_F1 (-q)) :=
  n11_decay_of_exact hm.pos ((n11_p315_c hm h5 hh hζ).2.2.2 hc)

/-! ### The whole lemma -/

/-- **Lemma P315** (v236), (a)–(c): the exact `S`-law `B(x) = (−2ix)^{−1/2}·𝒮·D(−1/x)` of the
bilateral vector, its periods and `Γ₀(2)` descent `B(x) = λ·ϱ(γ)·D(2πi/(m²t) − c/m)`,
`|λ| = (π/(mt))^{1/2}`, and the four decay laws at `5 ∣ m`: the statements of `n11_p315_a`,
`n11_p315_b`, `n11_p315_c`.

Scope: as in `n11_p315_a`, `n11_p315_b`, `n11_p315_c`: `(π/t)^{1/2}` is `1/(−2ix)^{1/2}`; `ϱ(γ)`
is a unitary matrix `M` with `g = ±γ` in `SL₂(ℤ)` such that `(M, g)` lies in the subgroup of
`U(2) × SL₂(ℤ)` generated by `(𝒮, S)` and `(diag(e(−11/60), e(1/60)), T)` (the representation
of Lemma P307 of v233 is not constructed), and the scalar of (b) is a complex `λ` of the stated
absolute value; `X = P(1 + O(t))` is `|X − P| ≤ C·t·P` for `0 < t ≤ t₀`. The proof of (a) is by
Watson's relations and two Lost Notebook relations, not by Theorem 16 of v24.

The whole lemma with `ϱ(γ)` in (b) is `MockTheta.N15.n15_p315` (`MockTheta/N15P315.lean`),
which carries the tag. -/
theorem n11_p315 :
    (∀ x : ℂ, 0 < x.im → n11_B x = (1 / (-I * (2 * x)) ^ (1 / 2 : ℂ)) •
      ((rrS : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ n11_D (-1 / x))) ∧
    ((∀ (x : ℂ) (l : ℤ), n11_B (x + l) =
      ![qOf (11 * l / 60) * n11_B x 0, qOf (-l / 60) * n11_B x 1]) ∧
    (∀ (y : ℂ) (k : ℤ), n11_D (y + 2 * k) =
      ![qOf (-k / 120) * n11_D y 0, qOf (71 * k / 120) * n11_D y 1]) ∧
    ∀ (m h : ℕ) (c d : ℤ), Odd m → (m : ℤ) * d + h * c = 1 → Even c →
      ∃ (M : unitaryGroup (Fin 2) ℂ) (g : SL(2, ℤ)),
        ((g : Matrix (Fin 2) (Fin 2) ℤ) = !![-(h : ℤ), -d; m, -c] ∨
          (g : Matrix (Fin 2) (Fin 2) ℤ) = !![(h : ℤ), d; -m, c]) ∧
        (M, g) ∈ Subgroup.closure ({(rrS, ModularGroup.S), (rrT⁻¹, ModularGroup.T)} :
          Set (unitaryGroup (Fin 2) ℂ × SL(2, ℤ))) ∧
        ∀ t : ℝ, 0 < t → ∃ lam : ℂ, ‖lam‖ = Real.sqrt (π / (m * t)) ∧
          n11_B ((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) = lam •
            ((M : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
              n11_D (2 * π * I / (m ^ 2 * t) - c / m))) ∧
    ∀ (m h : ℕ), Odd m → 5 ∣ m → h.Coprime m → ∀ ζ : ℂ, ζ = cexp (2 * π * I * (h / m)) →
      (h % 5 = 2 ∨ h % 5 = 3 → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        |‖2 * n6_c101_psi1 (ζ * (Real.exp (-t) : ℂ)) + n6_c101_f1 (ζ * (Real.exp (-t) : ℂ))‖ -
          2 * 2 * (Real.sqrt (π / (m * t)) * Real.exp (-(71 / 60 * π ^ 2 / (m ^ 2 * t))))| ≤
        C * t * (Real.sqrt (π / (m * t)) * Real.exp (-(71 / 60 * π ^ 2 / (m ^ 2 * t))))) ∧
      (h % 5 = 1 ∨ h % 5 = 4 → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        |‖2 * n6_c101_psi0 (ζ * (Real.exp (-t) : ℂ)) + n6_c101_f0 (ζ * (Real.exp (-t) : ℂ))‖ -
          2 * 2 * (Real.sqrt (π / (m * t)) * Real.exp (-(71 / 60 * π ^ 2 / (m ^ 2 * t))))| ≤
        C * t * (Real.sqrt (π / (m * t)) * Real.exp (-(71 / 60 * π ^ 2 / (m ^ 2 * t))))) ∧
      (h % 5 = 1 ∨ h % 5 = 4 → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        |‖n6_c101_phi0 (ζ * (Real.exp (-t) : ℂ)) + n6_c101_F0 (-(ζ * (Real.exp (-t) : ℂ))) - 1‖ -
          2 * 1 * (Real.sqrt (π / (m * t)) * Real.exp (-(71 / 120 * π ^ 2 / (m ^ 2 * t))))| ≤
        C * t * (Real.sqrt (π / (m * t)) * Real.exp (-(71 / 120 * π ^ 2 / (m ^ 2 * t))))) ∧
      (h % 5 = 2 ∨ h % 5 = 3 → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        |‖n6_c101_phi1 (ζ * (Real.exp (-t) : ℂ)) +
            ζ * (Real.exp (-t) : ℂ) * n6_c101_F1 (-(ζ * (Real.exp (-t) : ℂ)))‖ -
          2 * 1 * (Real.sqrt (π / (m * t)) * Real.exp (-(71 / 120 * π ^ 2 / (m ^ 2 * t))))| ≤
        C * t * (Real.sqrt (π / (m * t)) * Real.exp (-(71 / 120 * π ^ 2 / (m ^ 2 * t))))) :=
  ⟨fun _ hx ↦ n11_p315_a hx, n11_p315_b, fun _ _ hm h5 hh _ hζ ↦ n11_p315_c hm h5 hh hζ⟩

end MockTheta.N11
