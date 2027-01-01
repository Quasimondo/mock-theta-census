module

public import MockTheta.N68GC122Cert
import Mathlib.Tactic

/-!
# v259 Corollary 122: the computed table, and the whole corollary

The table: for odd `X ≤ 75` and `0 ≤ k < X`, `φ·j_k − ℓ_k` vanishes exactly for `k = 1` with
`5 ∣ X`, and otherwise `‖φ·j_k − ℓ_k‖ ≥ 0.43·(φ‖j_k‖ + ‖ℓ_k‖)` (`n68_g_c122_table`). The case
`k = 1` by hand: `φ·j₁ − ℓ₁ = e^{−3πi/(5X)}(1 + e^{−3πiX/5})` (`n68_g_c122_k1`), which is `0` for
odd `X` with `5 ∣ X`; all other pairs `(X, k)` by the kernel-checked ball arithmetic of
`MockTheta.N68GC122Cert` (`n68_g_c122_chk_all`, `decide +kernel`, about 40 s). With
`N50.n50_cor122` this is the whole corollary (`n68_g_cor122`).

Numerically (mpmath, 50 digits) the smallest ratio `‖φj_k − ℓ_k‖/(φ‖j_k‖ + ‖ℓ_k‖)` is
`0.43391…`, at `X = 7`, `k = 2`, as in the text (`0.4339`).
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N68

open MockTheta.N50 MockTheta.Z9 MockTheta.N29 MockTheta.N46

set_option maxRecDepth 100000 in
/-- The certificate: the check `n68_g_c122_chk X` passes for every odd `X ≤ 75`. -/
theorem n68_g_c122_chk_all :
    ((List.range 38).all fun i ↦ n68_g_c122_chk (2 * i + 1)) = true := by
  decide +kernel

/-- `φ·j₁ − ℓ₁ = e^{−3πi/(5X)}(1 + e^{−3πiX/5})` for `X ≥ 1`. -/
lemma n68_g_c122_k1 {X : ℕ} (hX : 0 < X) :
    (Real.goldenRatio : ℂ) * n50_c122_jseq X 1 - n50_c122_lseq X 1 =
      cexp (-(3 * π * I / (5 * X))) * (1 + cexp (-(3 * π * I * X / 5))) := by
  have hX' : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have hg : (Real.goldenRatio : ℂ) ≠ 0 := by exact_mod_cast Real.goldenRatio_pos.ne'
  simp only [n50_c122_jseq, n50_c122_lseq, n50_c122_yseq]
  have e0 : -(3 * π * I * (X + 1 / X) / 5 : ℂ) = -(3 * π * I * X / 5) + -(3 * π * I / (5 * X)) := by
    field_simp; ring
  rw [e0, Complex.exp_add]
  field_simp
  ring

/-- For odd `X` with `5 ∣ X`, `e^{−3πiX/5} = −1`. -/
lemma n68_g_c122_exp_odd5 {X : ℕ} (hX : Odd X) (h5 : 5 ∣ X) : cexp (-(3 * π * I * X / 5)) = -1 := by
  obtain ⟨m, rfl⟩ := h5
  have hm : Odd m := (Nat.odd_mul.1 hX).2
  obtain ⟨t, rfl⟩ := hm
  have : -(3 * π * I * ((5 * (2 * t + 1) : ℕ) : ℂ) / 5) =
      π * I + ((-3 * t - 2 : ℤ) : ℂ) * (2 * π * I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
  ring

/-- **v259 Corollary 122, the computed table.** For every odd `X ≤ 75` and `0 ≤ k < X`,
`φ·j_k − ℓ_k` vanishes if and only if `k = 1` and `5 ∣ X`, and otherwise
`|φ·j_k − ℓ_k| ≥ 0.43·(φ|j_k| + |ℓ_k|)`.

Scope: `j_k`, `ℓ_k` are `N50.n50_c122_jseq X k`, `N50.n50_c122_lseq X k` (the sequences of the
text). Hypotheses as in the text. Nothing is left out: the case `k = 1`, `5 ∣ X` is proved by
hand and all other pairs by a kernel-checked ball-arithmetic certificate (`n68_g_c122_chk_all`)
in place of the text's floating-point computation.
[formalises: v259 Corollary 122 (the computed table)] -/
theorem n68_g_c122_table {X : ℕ} (hX : Odd X) (hX75 : X ≤ 75) {k : ℕ} (hk : k < X) :
    ((Real.goldenRatio : ℂ) * n50_c122_jseq X k - n50_c122_lseq X k = 0 ↔ k = 1 ∧ 5 ∣ X) ∧
      (¬(k = 1 ∧ 5 ∣ X) →
        (43 / 100 : ℝ) * (Real.goldenRatio * ‖n50_c122_jseq X k‖ + ‖n50_c122_lseq X k‖) ≤
          ‖(Real.goldenRatio : ℂ) * n50_c122_jseq X k - n50_c122_lseq X k‖) := by
  obtain ⟨i, rfl⟩ := hX
  have hi : i < 38 := by omega
  have hc : n68_g_c122_chk (2 * i + 1) = true := by
    have := n68_g_c122_chk_all
    rw [List.all_eq_true] at this
    exact this i (List.mem_range.2 hi)
  have hG := n68_g_c122_chk_sound (by omega) hc k hk
  refine ⟨⟨fun h0 ↦ ?_, fun ⟨h1, h5⟩ ↦ ?_⟩, fun hn ↦ (hG hn).1⟩
  · by_contra hn
    exact (hG hn).2 h0
  · subst h1
    rw [n68_g_c122_k1 (by omega), n68_g_c122_exp_odd5 ⟨i, rfl⟩ h5]
    ring

/-- **v259 Corollary 122.** For odd `X`, `ζ = e^{2πi/X}`, the sequences `j_k`, `ℓ_k` defined by
`y_{m+2} = ζ^{−1/2}(ζ^{−m−1/2}y_m − y_{m+1})` with `j₀ = 1`, `j₁ = φ⁻¹e^{−3πi/(5X)}`,
`ℓ₀ = φ⁻¹e^{−3πiX/5}`, `ℓ₁ = −e^{−3πi(X + 1/X)/5}` give, for every integer `k ≥ 0`,
`I(k·b) = j_k·I(0)`, `I(k·b + 1/b) = ℓ_k·I(0)` and `c_X(k/X) = (φ·j_k − ℓ_k)·I(0)`;
`c_X(a + 1) = −c_X(a)/Y₊` for every `a`; and for `X ≤ 75`, `0 ≤ k < X`, `c_X(k/X)` (that is,
`φ·j_k − ℓ_k`) vanishes only at `k = 1` with `5 ∣ X`, otherwise
`|φ·j_k − ℓ_k| ≥ 0.43·(φ|j_k| + |ℓ_k|)`.

Scope: as in `N50.n50_cor122` (`x = 1/X` is `N46.n46_xX X`, `I = n29_FI δ x` with
`0 < δ < π/2`, `c_X = n50_cX δ X`) and `n68_g_c122_table`. Hypotheses: `a` is real (the text:
every `a`), and the table is stated for `φ·j_k − ℓ_k`, which is `c_X(k/X)/I(0)` with
`I(0) ≠ 0` by `N50.n50_cor121_two`. Nothing is left out.
[formalises: v259 Corollary 122] -/
theorem n68_g_cor122 {X : ℕ} (hX : Odd X) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < π / 2) :
    ((∀ k : ℕ, n29_FI δ (n46_xX X) (k * z9_b (n46_xX X)) =
        n50_c122_jseq X k * n29_FI δ (n46_xX X) 0 ∧
      n29_FI δ (n46_xX X) (k * z9_b (n46_xX X) + 1 / z9_b (n46_xX X)) =
        n50_c122_lseq X k * n29_FI δ (n46_xX X) 0 ∧
      n50_cX δ X (k / X) = (Real.goldenRatio * n50_c122_jseq X k - n50_c122_lseq X k) *
        n29_FI δ (n46_xX X) 0) ∧
    ∀ a : ℝ, n50_cX δ X (a + 1) =
      -n50_cX δ X a / N45.n45_Yp (arg (cexp (2 * π * a * X * I)))) ∧
    (X ≤ 75 → ∀ k < X,
      ((Real.goldenRatio : ℂ) * n50_c122_jseq X k - n50_c122_lseq X k = 0 ↔ k = 1 ∧ 5 ∣ X) ∧
      (¬(k = 1 ∧ 5 ∣ X) →
        (43 / 100 : ℝ) * (Real.goldenRatio * ‖n50_c122_jseq X k‖ + ‖n50_c122_lseq X k‖) ≤
          ‖(Real.goldenRatio : ℂ) * n50_c122_jseq X k - n50_c122_lseq X k‖)) :=
  ⟨n50_cor122 hX hδ0 hδ, fun h75 _ hk ↦ n68_g_c122_table hX h75 hk⟩

end MockTheta.N68
