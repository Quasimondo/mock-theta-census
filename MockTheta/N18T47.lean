module

public import MockTheta.N18A
import Mathlib.Tactic

/-!
# Theorem 47 (v64): `s₀ − Δ` as two Appell–Lerch sums plus an eta quotient

Notation of v64 §3–4 in the base `p` (`t = −p`), `0 < |p| < 1`, `Q = p²`, `Π = (p; Q)∞`:
`s₀ = −Σ_{M≥1} (−1)^M p^{M²}σ_M/(Q; Q)_M` (`n18_s0`), `Δ = S[θ]/(Π(Q; Q)∞)` (`n18_Delta`),
`a(ζ) = −ζ·𝒜(ζ)/j(ζ; Q)` (`n18_a`, in `MockTheta.N18A`).

* `n18_hasSum_double`: the double series of Step A, summed over `r` first and over `M` first
  (`n = r + M`, Euler's identity (E1));
* `n18_F_even`, `n18_F_odd`: the terms `n = 2s` and `n = 2s − 1` are terms of `𝒜(−1/p)` and of
  the Appell–Lerch series of `m(−1/p, Q, p)`;
* `n18_stepA`: Step A, `Σ_M b_M·m(Q^M, Q, z)` in closed form at `z = −1`;
* `n18_s0_eq`: the series of `s₀` converges, and `s₀` by Lemma P17;
* `n18_theorem47`: Theorem 47, in the variables `p` and `t = −p`.

Step B and the value `a(−1/p) − a(−1)` are in `MockTheta.N18A`; Lemmas P18, P19 are in
`MockTheta.N18P19`.
-/

@[expose] public section

namespace MockTheta.N18

open Finset QSeries.AppellLerch QSeries.Identities QSeries.Analytic MockTheta.N14

variable {p : ℂ}

/-- `s₀ = −Σ_{M≥1} (−1)^M p^{M²}σ_M/(Q; Q)_M` (v57, in the base `p` of v64; the term `M = 0`
is `0` because `σ₀ = 0`). -/
noncomputable def n18_s0 (p : ℂ) : ℂ :=
  -∑' M : ℕ, (-1) ^ M * p ^ (M ^ 2) * n14_sigma p M / qPochhammer (p ^ 2) (p ^ 2) M

/-- `b_M = p^{M(M+1)/2}/(Q; Q)_M`. -/
noncomputable def n18_b (p : ℂ) (M : ℕ) : ℂ :=
  p ^ (M + 1).choose 2 / qPochhammer (p ^ 2) (p ^ 2) M

/-- The summand over `n` in Step A after Euler's identity:
`(−1)ⁿp^{n(n+1)/2}zⁿ(p^{1−n}/z; Q)∞/(1 − zpⁿ)`. -/
noncomputable def n18_F (p z : ℂ) (n : ℤ) : ℂ :=
  (-1) ^ n * p ^ zTri n * z ^ n / (1 - z * p ^ n) * qPochhammerInf (p ^ (1 - n) / z) (p ^ 2)

theorem n18_sq_zpow (p : ℂ) (s : ℤ) : (p ^ 2) ^ s = p ^ (2 * s) := by
  rw [← zpow_natCast p 2, ← zpow_mul]; norm_cast

theorem n18_sq_pow (p : ℂ) (i : ℕ) : (p ^ 2) ^ i = p ^ (2 * (i : ℤ)) := by
  rw [← n18_sq_zpow, zpow_natCast]

/-- `z·p^m ≠ 1` for `z ∉ p^ℤ`. -/
theorem n18_mul_zpow_ne_one {z : ℂ} (hz : ∀ k : ℤ, z ≠ p ^ k) (m : ℤ) :
    z * p ^ m ≠ 1 := fun h ↦ hz (-m) (by
  rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left h)

/-- `Σ_M |b_M| < ∞`. -/
theorem n18_summable_norm_b (hp0 : p ≠ 0) (hp : ‖p‖ < 1) :
    Summable fun M : ℕ ↦ ‖n18_b p M‖ := by
  have hQ := n18_norm_sq_lt hp
  have hδ := qPochhammerInf_norm_pos hQ
  have h := (summable_pow_choose_two_mul_pow (norm_pos_iff.mpr hp0) hp ‖p‖).div_const
    (qPochhammerInf ‖p ^ 2‖ ‖p ^ 2‖)
  refine h.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun M ↦ ?_
  rw [n18_b, norm_div, norm_pow, choose_two_succ', pow_add]
  have h2 := qPochhammerInf_norm_le_norm_qPochhammer hQ M
  gcongr

/-- The exponent identity of the substitution `n = r + M` in Step A. -/
theorem n18_exp_col (n : ℤ) (M : ℕ) :
    zTri (n - M) + ((M + 1).choose 2 : ℕ) = zTri n + 2 * (M.choose 2 : ℕ) + (1 - n) * M := by
  have h1 := zTri_mul_two (n - M)
  have h2 := zTri_mul_two n
  have h3 : (((M + 1).choose 2 : ℕ) : ℤ) = (M.choose 2 : ℕ) + M := by
    rw [choose_two_succ']; push_cast; ring
  have h4 : (M : ℤ) + 2 * (M.choose 2 : ℕ) = (M : ℤ) ^ 2 := by
    have := add_two_mul_choose_two M
    exact_mod_cast this
  have h5 : (zTri (n - M) + ((M + 1).choose 2 : ℕ)) * 2 =
      (zTri n + 2 * (M.choose 2 : ℕ) + (1 - n) * M) * 2 := by
    rw [h3]; linear_combination h1 - h2 - h4
  exact mul_right_cancel₀ two_ne_zero h5

/-- **The double series of Step A** (v64 §4): for `z ∉ p^ℤ`, the sums over `r` first and over
`M` first (with `n = r + M`, by Euler's identity) of
`p^{M(M+1)/2}(−1)ʳp^{r(r+1)/2}zʳ/((Q; Q)_M(1 − zp^{r+M}))`. -/
theorem n18_hasSum_double (hp0 : p ≠ 0) (hp : ‖p‖ < 1) {z : ℂ} (hz0 : z ≠ 0)
    (hz : ∀ k : ℤ, z ≠ p ^ k) :
    ∃ S : ℂ, HasSum (fun M : ℕ ↦ n18_b p M *
        (-z⁻¹ * (jTheta p z * appellLerch (p ^ M) p z))) S ∧ HasSum (n18_F p z) S := by
  have hQ0 := n18_sq_ne_zero hp0
  have hQ := n18_norm_sq_lt hp
  set τ : ℤ → ℂ := fun r ↦ (-1) ^ r * p ^ zTri r * z ^ r with hτ
  set g : ℕ × ℤ → ℂ := fun x ↦ n18_b p x.1 * (τ x.2 / (1 - p ^ x.1 * z * p ^ x.2)) with hg
  obtain ⟨δ, hδ, hδle⟩ := exists_le_norm_one_sub_zpow_mul hp0 hp hz0 hz
  have hgs : Summable g := by
    have hs := (n18_summable_norm_b hp0 hp).mul_of_nonneg
      ((n18_summable_norm_tri hp0 hp hz0).div_const δ) (fun _ ↦ norm_nonneg _)
      (fun _ ↦ div_nonneg (norm_nonneg _) hδ.le)
    refine Summable.of_norm_bounded hs fun x ↦ ?_
    have e : p ^ x.1 * z * p ^ x.2 = p ^ ((x.1 : ℤ) + x.2) * z := by
      rw [zpow_add₀ hp0, zpow_natCast]; ring
    rw [hg, norm_mul, norm_div, e]
    gcongr
    exact hδle _
  refine ⟨∑' x, g x, ?_, ?_⟩
  · refine hgs.hasSum.prod_fiberwise fun M ↦ ?_
    have hxz : ∀ k : ℤ, p ^ M * z ≠ p ^ k := fun k h ↦ hz (k - M) (by
      rw [zpow_sub₀ hp0, ← h, zpow_natCast]; field_simp)
    have h := (hasSum_alTri hp0 hp (pow_ne_zero M hp0) hz0 hxz).mul_left (n18_b p M)
    rwa [alSum_eq hp0 hp hz0 hz] at h
  · have hsh := ((Equiv.refl ℕ).prodShear fun M : ℕ ↦ Equiv.subRight (M : ℤ)).hasSum_iff.mpr
      hgs.hasSum
    refine ((Equiv.prodComm ℤ ℕ).hasSum_iff.mpr hsh).prod_fiberwise fun n ↦ ?_
    have h := (hasSum_qPochhammerInf_euler hQ0 hQ (p ^ (1 - n) / z)).mul_left
      ((-1) ^ n * p ^ zTri n * z ^ n / (1 - z * p ^ n))
    refine h.congr_fun fun M ↦ ?_
    have hpp : p ^ zTri (n - M) * p ^ (M + 1).choose 2 =
        p ^ zTri n * (p ^ 2) ^ M.choose 2 * (p ^ (1 - n)) ^ M := by
      rw [← zpow_natCast p ((M + 1).choose 2), ← zpow_add₀ hp0, n18_sq_pow, ← zpow_natCast _ M,
        ← zpow_mul, ← zpow_add₀ hp0, ← zpow_add₀ hp0, n18_exp_col]
    have hinv : ((-1 : ℂ) ^ M)⁻¹ = (-1) ^ M := by
      rw [← inv_pow]; norm_num
    have e1 : p ^ M * z * p ^ (n - M) = z * p ^ n := by
      rw [zpow_sub₀ hp0, zpow_natCast]; field_simp
    simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Equiv.prodShear_apply,
      Equiv.refl_apply, Equiv.subRight_apply, hg, hτ]
    rw [e1, zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast, div_eq_mul_inv ((-1 : ℂ) ^ n),
      hinv, zpow_sub₀ hz0,
      zpow_natCast, n18_b, eulerCoeff, div_pow]
    linear_combination ((-1) ^ n * (-1) ^ M * z ^ n / z ^ M /
      qPochhammer (p ^ 2) (p ^ 2) M / (1 - z * p ^ n)) * hpp

/-- `(q/w; q)∞ = j(w; q)/((w; q)∞(q; q)∞)`. -/
theorem n18_qPochhammerInf_div {q w : ℂ} (hq : ‖q‖ < 1) (hw : qPochhammerInf w q ≠ 0) :
    qPochhammerInf (q / w) q = jTheta q w / (qPochhammerInf w q * qPochhammerInf q q) := by
  have hJ := qPochhammerInf_self_ne_zero hq
  rw [jTheta]; field_simp

/-- `2·T(2s) = 2·(2T(s) + 2C(s) + s)` for the triangular numbers. -/
theorem n18_zTri_two_mul (s : ℤ) : zTri (2 * s) = 2 * zTri s + 2 * zChoose2 s + s := by
  have h1 := zTri_mul_two (2 * s)
  have h2 := zTri_mul_two s
  have h3 := zChoose2_mul_two s
  have : zTri (2 * s) * 2 = (2 * zTri s + 2 * zChoose2 s + s) * 2 := by
    linear_combination h1 - 2 * h2 - 2 * h3
  exact mul_right_cancel₀ two_ne_zero this

theorem n18_zTri_two_mul_sub (s : ℤ) :
    zTri (2 * s - 1) + s = 2 * zTri s + 2 * zChoose2 s := by
  have h1 := zTri_mul_two (2 * s - 1)
  have h2 := zTri_mul_two s
  have h3 := zChoose2_mul_two s
  have : (zTri (2 * s - 1) + s) * 2 = (2 * zTri s + 2 * zChoose2 s) * 2 := by
    linear_combination h1 - 2 * h2 - 2 * h3
  exact mul_right_cancel₀ two_ne_zero this

/-- The terms `n = 2s` of Step A are those of `𝒜(z)`. -/
theorem n18_F_even (hp0 : p ≠ 0) (hp : ‖p‖ < 1) {z : ℂ} (hz0 : z ≠ 0)
    (hz : ∀ k : ℤ, z ≠ p ^ k) (s : ℤ) :
    n18_F p z (2 * s) =
      jTheta (p ^ 2) (z * p) / qPochhammerInf (p ^ 2) (p ^ 2) * n18_Aterm p z s := by
  have hQ0 := n18_sq_ne_zero hp0
  have hQ := n18_norm_sq_lt hp
  have hJ : qPochhammerInf (p ^ 2) (p ^ 2) ≠ 0 := qPochhammerInf_self_ne_zero hQ
  have hX0 : (p ^ 2) ^ s ≠ 0 := zpow_ne_zero _ hQ0
  have hX : p ^ (2 * s) = (p ^ 2) ^ s := (n18_sq_zpow p s).symm
  have hw : qPochhammerInf (z * p * (p ^ 2) ^ s) (p ^ 2) ≠ 0 :=
    qPochhammerInf_ne_zero _ hQ fun i ↦ by
      have e : z * p * (p ^ 2) ^ s * (p ^ 2) ^ i = z * p ^ (1 + 2 * s + 2 * (i : ℤ)) := by
        rw [n18_sq_zpow, n18_sq_pow, zpow_add₀ hp0, zpow_add₀ hp0, zpow_one]; ring
      rw [e]; exact n18_mul_zpow_ne_one hz _
  have hd : 1 - z * (p ^ 2) ^ s ≠ 0 := by
    rw [← hX]; exact sub_ne_zero.mpr (n18_mul_zpow_ne_one hz _).symm
  have harg : p ^ (1 - 2 * s) / z = p ^ 2 / (z * p * (p ^ 2) ^ s) := by
    rw [zpow_sub₀ hp0, zpow_one, hX]; field_simp
  have hθ := jTheta_zpow_mul hQ0 hQ (mul_ne_zero hz0 hp0) s
  have hpe : p ^ zTri (2 * s) = (p ^ 2) ^ zTri s * (p ^ 2) ^ zChoose2 s * p ^ s := by
    rw [n18_sq_zpow, n18_sq_zpow, ← zpow_add₀ hp0, ← zpow_add₀ hp0, n18_zTri_two_mul]
  have h1 : (-1 : ℂ) ^ (2 * s) = 1 := by
    rw [zpow_mul]; norm_num
  have hC0 : (p ^ 2) ^ zChoose2 s ≠ 0 := zpow_ne_zero _ hQ0
  have hps : p ^ s ≠ 0 := zpow_ne_zero _ hp0
  have hzs : z ^ s ≠ 0 := zpow_ne_zero _ hz0
  have hθ2 : jTheta (p ^ 2) (z * p * (p ^ 2) ^ s) =
      (-1) ^ s * (p ^ 2) ^ (-zChoose2 s) * (z * p) ^ (-s) * jTheta (p ^ 2) (z * p) := by
    rw [show z * p * (p ^ 2) ^ s = (p ^ 2) ^ s * (z * p) by ring]; exact hθ
  rw [n18_F, n18_Aterm, h1, hpe, two_mul, zpow_add₀ hz0, ← two_mul, hX, harg,
    n18_qPochhammerInf_div hQ hw, hθ2, mul_zpow, zpow_neg, zpow_neg, zpow_neg]
  field_simp

/-- The terms `n = 2s − 1` of Step A are those of `𝒜(z/p)`. -/
theorem n18_F_odd (hp0 : p ≠ 0) (hp : ‖p‖ < 1) {z : ℂ} (hz0 : z ≠ 0)
    (hz : ∀ k : ℤ, z ≠ p ^ k) (s : ℤ) :
    n18_F p z (2 * s - 1) =
      -(jTheta (p ^ 2) z / (z * qPochhammerInf (p ^ 2) (p ^ 2))) * n18_Aterm p (z / p) s := by
  have hQ0 := n18_sq_ne_zero hp0
  have hQ := n18_norm_sq_lt hp
  have hJ : qPochhammerInf (p ^ 2) (p ^ 2) ≠ 0 := qPochhammerInf_self_ne_zero hQ
  have hX0 : (p ^ 2) ^ s ≠ 0 := zpow_ne_zero _ hQ0
  have hX : p ^ (2 * s - 1) = (p ^ 2) ^ s / p := by
    rw [zpow_sub₀ hp0, zpow_one, n18_sq_zpow]
  have hX2 : p ^ (1 - (2 * s - 1)) = p ^ 2 / (p ^ 2) ^ s := by
    rw [show (1 - (2 * s - 1) : ℤ) = 2 - 2 * s by ring, zpow_sub₀ hp0, n18_sq_zpow]; norm_cast
  have hw : qPochhammerInf (z * (p ^ 2) ^ s) (p ^ 2) ≠ 0 :=
    qPochhammerInf_ne_zero _ hQ fun i ↦ by
      have e : z * (p ^ 2) ^ s * (p ^ 2) ^ i = z * p ^ (2 * s + 2 * (i : ℤ)) := by
        rw [n18_sq_zpow, n18_sq_pow, zpow_add₀ hp0]; ring
      rw [e]; exact n18_mul_zpow_ne_one hz _
  have hd : 1 - z * ((p ^ 2) ^ s / p) ≠ 0 := by
    rw [← hX]; exact sub_ne_zero.mpr (n18_mul_zpow_ne_one hz _).symm
  have harg : p ^ 2 / (p ^ 2) ^ s / z = p ^ 2 / (z * (p ^ 2) ^ s) := by field_simp
  have hθ := jTheta_zpow_mul hQ0 hQ hz0 s
  have hC0 : (p ^ 2) ^ zChoose2 s ≠ 0 := zpow_ne_zero _ hQ0
  have hps : p ^ s ≠ 0 := zpow_ne_zero _ hp0
  have hzs : z ^ s ≠ 0 := zpow_ne_zero _ hz0
  have hpo : p ^ zTri (2 * s - 1) = (p ^ 2) ^ zTri s * (p ^ 2) ^ zChoose2 s / p ^ s := by
    rw [eq_div_iff hps, n18_sq_zpow, n18_sq_zpow, ← zpow_add₀ hp0, ← zpow_add₀ hp0,
      n18_zTri_two_mul_sub]
  have h1 : (-1 : ℂ) ^ (2 * s - 1) = -1 := by
    rw [zpow_sub₀ (by norm_num), zpow_mul]; norm_num
  have hzz : z ^ (2 * s - 1) = z ^ s * z ^ s / z := by
    rw [zpow_sub₀ hz0, two_mul, zpow_add₀ hz0, zpow_one]
  have hθ2 : jTheta (p ^ 2) (z * (p ^ 2) ^ s) =
      (-1) ^ s * (p ^ 2) ^ (-zChoose2 s) * z ^ (-s) * jTheta (p ^ 2) z := by
    rw [mul_comm]; exact hθ
  rw [n18_F, n18_Aterm, h1, hpo, hzz, hX, hX2, harg, n18_qPochhammerInf_div hQ hw, hθ2,
    zpow_neg, zpow_neg, div_zpow, div_mul_cancel₀ z hp0,
    show z / p * (p ^ 2) ^ s = z * ((p ^ 2) ^ s / p) by ring]
  field_simp

/-- `j(z; p) = j(z; Q)·j(zp; Q)·Π/(Q; Q)∞` (the last relation of (J) in v64 §1, with
`(p; p)∞ = Π·(Q; Q)∞`). -/
theorem n18_jTheta_split (hp0 : p ≠ 0) (hp : ‖p‖ < 1) {z : ℂ} (hz0 : z ≠ 0) :
    jTheta p z = jTheta (p ^ 2) z * jTheta (p ^ 2) (z * p) * qPochhammerInf p (p ^ 2) /
      qPochhammerInf (p ^ 2) (p ^ 2) := by
  have hJ : qPochhammerInf (p ^ 2) (p ^ 2) ≠ 0 := qPochhammerInf_self_ne_zero (n18_norm_sq_lt hp)
  rw [jTheta, jTheta, jTheta, qPochhammerInf_even_mul_odd hp z,
    qPochhammerInf_even_mul_odd hp (p / z), n18_e1_eq hp, show p / z * p = p ^ 2 / z by ring,
    show p ^ 2 / (z * p) = p / z by field_simp]
  field_simp

/-- **Step A** of the proof of Theorem 47 (v64 §4): for every `z ∉ p^ℤ` the series of `s₀`
converges and `s₀ = −Π·m(1, p, z) + [a(z) + a(z/p)]/Π`. -/
theorem n18_stepA (hp0 : p ≠ 0) (hp : ‖p‖ < 1) {z : ℂ} (hz0 : z ≠ 0)
    (hz : ∀ k : ℤ, z ≠ p ^ k) :
    Summable (fun M : ℕ ↦ (-1) ^ M * p ^ (M ^ 2) * n14_sigma p M /
      qPochhammer (p ^ 2) (p ^ 2) M) ∧
    n18_s0 p = -qPochhammerInf p (p ^ 2) * n14_m 1 p z +
      (n18_a p z + n18_a p (z / p)) / qPochhammerInf p (p ^ 2) := by
  have hQ0 := n18_sq_ne_zero hp0
  have hQ := n18_norm_sq_lt hp
  have hJ : qPochhammerInf (p ^ 2) (p ^ 2) ≠ 0 := qPochhammerInf_self_ne_zero hQ
  have hPi : qPochhammerInf p (p ^ 2) ≠ 0 :=
    qPochhammerInf_ne_zero _ hQ (n18_mul_pow_ne_one hp)
  have hzQ : ∀ k : ℤ, z ≠ (p ^ 2) ^ k := fun k ↦ by rw [n18_sq_zpow]; exact hz _
  have hzpQ : ∀ k : ℤ, z * p ≠ (p ^ 2) ^ k := fun k h ↦ hz (2 * k - 1) (by
    rw [zpow_sub₀ hp0, zpow_one, ← n18_sq_zpow, ← h]; field_simp)
  have hj := jTheta_ne_zero hp0 hp hz0 hz
  have hjQ := jTheta_ne_zero hQ0 hQ hz0 hzQ
  have hjpQ := jTheta_ne_zero hQ0 hQ (mul_ne_zero hz0 hp0) hzpQ
  obtain ⟨S, hT, hF⟩ := n18_hasSum_double hp0 hp hz0 hz
  -- the sum over `n`, split into even and odd `n`
  have hi1 : Function.Injective (fun m : ℤ ↦ 2 * m) := fun x y h ↦ by simp only at h; omega
  have hi2 : Function.Injective (fun m : ℤ ↦ 2 * m + 1) := fun x y h ↦ by simp only at h; omega
  have he := (hF.summable.comp_injective hi1).hasSum
  have ho := (hF.summable.comp_injective hi2).hasSum
  have hS := hF.unique (HasSum.int_even_odd he ho)
  have e1 : ∑' m : ℤ, (n18_F p z ∘ fun m : ℤ ↦ 2 * m) m =
      jTheta (p ^ 2) (z * p) / qPochhammerInf (p ^ 2) (p ^ 2) * n18_A p z := by
    rw [n18_A, ← tsum_mul_left]
    exact tsum_congr fun m ↦ n18_F_even hp0 hp hz0 hz m
  have e2 : ∑' m : ℤ, (n18_F p z ∘ fun m : ℤ ↦ 2 * m + 1) m =
      -(jTheta (p ^ 2) z / (z * qPochhammerInf (p ^ 2) (p ^ 2))) * n18_A p (z / p) := by
    rw [n18_A, ← (Equiv.addRight (1 : ℤ)).tsum_eq (n18_Aterm p (z / p)), ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [Function.comp_apply, show 2 * m + 1 = 2 * (m + 1) - 1 by ring,
      n18_F_odd hp0 hp hz0 hz (m + 1)]
    rfl
  rw [e1, e2] at hS
  -- the series of `s₀`
  have hE := (hasSum_qPochhammerInf_euler hQ0 hQ p).mul_right (n14_m 1 p z)
  have hs0 : HasSum (fun M : ℕ ↦ (-1) ^ M * p ^ (M ^ 2) * n14_sigma p M /
      qPochhammer (p ^ 2) (p ^ 2) M)
      (qPochhammerInf p (p ^ 2) * n14_m 1 p z - -z / jTheta p z * S) := by
    refine (hE.sub (hT.mul_left (-z / jTheta p z))).congr_fun fun M ↦ ?_
    have hP := qPochhammer_self_ne_zero hQ M
    have h17 := (n14_lemmaP17 hp0 hp).1 M z hz0 hz
    have hb : p ^ (M + 1).choose 2 * p ^ (M * (M - 1) / 2) = p ^ (M ^ 2) := by
      rw [← pow_add, ← Nat.choose_two_right, choose_two_succ']; congr 1
      have := add_two_mul_choose_two M
      omega
    have hc : (p ^ 2) ^ M.choose 2 * p ^ M = p ^ (M ^ 2) := by
      rw [← pow_mul, ← pow_add]; congr 1
      have := add_two_mul_choose_two M
      omega
    have hE2 : eulerCoeff (p ^ 2) M * p ^ M =
        (-1) ^ M * p ^ (M ^ 2) / qPochhammer (p ^ 2) (p ^ 2) M := by
      rw [eulerCoeff, ← hc]; ring
    have hB2 : n18_b p M * ((-1) ^ M * p ^ (M * (M - 1) / 2)) =
        (-1) ^ M * p ^ (M ^ 2) / qPochhammer (p ^ 2) (p ^ 2) M := by
      rw [n18_b, ← hb]; ring
    have hcancel : ∀ X : ℂ, -z / jTheta p z * (n18_b p M * (-z⁻¹ * (jTheta p z * X))) =
        n18_b p M * X := fun X ↦ by field_simp
    change _ = _ - -z / jTheta p z * (n18_b p M * (-z⁻¹ * (jTheta p z * n14_m (p ^ M) p z)))
    rw [hcancel, h17]
    linear_combination (-(n14_m 1 p z)) * hE2 + (n14_m 1 p z - n14_sigma p M) * hB2
  refine ⟨hs0.summable, ?_⟩
  have ha : n18_a p (z / p) = n18_A p (z / p) / jTheta (p ^ 2) (z * p) := by
    have h := jTheta_mul_q hQ0 hQ (div_ne_zero hz0 hp0)
    rw [show p ^ 2 * (z / p) = z * p by field_simp] at h
    rw [n18_a, show n14_j (z / p) (p ^ 2) = jTheta (p ^ 2) (z / p) from rfl]
    have hne : jTheta (p ^ 2) (z / p) ≠ 0 := fun h0 ↦ hjpQ (by rw [h, h0]; simp)
    rw [h]
    field_simp
  rw [n18_s0, hs0.tsum_eq, hS, ha, n18_a, show n14_j z (p ^ 2) = jTheta (p ^ 2) z from rfl,
    n18_jTheta_split hp0 hp hz0]
  generalize jTheta (p ^ 2) (z * p) = j2 at hjpQ ⊢
  generalize jTheta (p ^ 2) z = j1 at hjQ ⊢
  generalize n18_A p (z / p) = A2
  generalize n18_A p z = A1
  field_simp
  ring

/-- The series of `s₀` converges, and it is the sum over `M ≥ 1` of v64. -/
theorem n18_s0_eq (hp0 : p ≠ 0) (hp : ‖p‖ < 1) :
    Summable (fun M : ℕ ↦ (-1) ^ M * p ^ (M ^ 2) * n14_sigma p M /
      qPochhammer (p ^ 2) (p ^ 2) M) ∧
    n18_s0 p = -∑' M : ℕ, (-1) ^ (M + 1) * p ^ ((M + 1) ^ 2) * n14_sigma p (M + 1) /
      qPochhammer (p ^ 2) (p ^ 2) (M + 1) := by
  have hs := (n18_stepA hp0 hp (by norm_num : (-1 : ℂ) ≠ 0)
    (neg_one_ne_zpow two_ne_zero hp)).1
  refine ⟨hs, ?_⟩
  rw [n18_s0, hs.tsum_eq_zero_add]
  simp [n14_sigma]

/-- **Theorem 47** (v64): `s₀ − Δ = −Π·𝔪(p) + 2·𝔪(p²)/Π² − e₁⁶/(4e₂⁵)`, and in the variable
`t = −p`: `s₀ − Δ = −Π·𝔪(−t) + 2·𝔪(t²)/Π² − ¼·Π⁶·(t²; t²)∞`.

Scope: `p ∈ ℂ`, `0 < |p| < 1`, `Q = p²`, `Π = (p; Q)∞ = (−t; t²)∞`, `e_k = (p^k; p^k)∞`;
`s₀ = −Σ_{M≥1} (−1)^M p^{M²}σ_M/(Q; Q)_M` (`n18_s0`, `n18_s0_eq`) and
`Δ = S[θ]/(Π(Q; Q)∞)`, `S[θ] = −Σ_j p^{2j²+3j+1}θ_j/((Q; Q)_j(1 − p^{2j+1}))` (`n18_Delta`,
`n18_Stheta`) are the series of v64 in the base `p`, with `σ_M`, `θ_j` of Lemma P17
(`n14_sigma`, `n14_theta`); both converge (`n18_s0_eq`, `n18_stepB`); `𝔪(q) = m(1, q, −1)`
(`n14_frakm`, with its Lambert series `n14_frakm_eq`). The second clause is the first at
`p = −t`, written with `(−t)² = t²` and `e₁⁶/e₂⁵ = Π⁶(t²; t²)∞`. The definitions of `s₀`, `Δ`
in the variable `t` (v57, v59) are not restated. The proof is that of the text (Steps A, B:
`n18_stepA`, `n18_stepB`), except that the value `a(−1/p) − a(−1)` of Lemma P19 comes from Step B
at a general point (`n18_a_sub`) and the change of `z` in `m`, not from the residue argument.
[formalises: v64 Theorem 47] -/
theorem n18_theorem47 :
    (∀ p : ℂ, p ≠ 0 → ‖p‖ < 1 →
      n18_s0 p - n18_Delta p =
        -qPochhammerInf p (p ^ 2) * n14_frakm p +
          2 * n14_frakm (p ^ 2) / qPochhammerInf p (p ^ 2) ^ 2 -
            qPochhammerInf p p ^ 6 / (4 * qPochhammerInf (p ^ 2) (p ^ 2) ^ 5)) ∧
    ∀ t : ℂ, t ≠ 0 → ‖t‖ < 1 →
      n18_s0 (-t) - n18_Delta (-t) =
        -qPochhammerInf (-t) (t ^ 2) * n14_frakm (-t) +
          2 * n14_frakm (t ^ 2) / qPochhammerInf (-t) (t ^ 2) ^ 2 -
            qPochhammerInf (-t) (t ^ 2) ^ 6 * qPochhammerInf (t ^ 2) (t ^ 2) / 4 := by
  have key : ∀ p : ℂ, p ≠ 0 → ‖p‖ < 1 →
      n18_s0 p - n18_Delta p =
        -qPochhammerInf p (p ^ 2) * n14_frakm p +
          2 * n14_frakm (p ^ 2) / qPochhammerInf p (p ^ 2) ^ 2 -
            qPochhammerInf p p ^ 6 / (4 * qPochhammerInf (p ^ 2) (p ^ 2) ^ 5) := by
    intro p hp0 hp
    have hQ := n18_norm_sq_lt hp
    have hJ : qPochhammerInf (p ^ 2) (p ^ 2) ≠ 0 := qPochhammerInf_self_ne_zero hQ
    have hPi : qPochhammerInf p (p ^ 2) ≠ 0 :=
      qPochhammerInf_ne_zero _ hQ (n18_mul_pow_ne_one hp)
    have hA := (n18_stepA hp0 hp (by norm_num : (-1 : ℂ) ≠ 0)
      (neg_one_ne_zpow two_ne_zero hp)).2
    rw [show (-1 : ℂ) / p = -p⁻¹ by ring] at hA
    have hB := (n18_stepB hp0 hp).2
    have hv := n18_a_neg_inv_sub_eta hp0 hp
    have e : n18_a p (-p⁻¹) = n18_a p (-1) -
        qPochhammerInf p p ^ 7 / (4 * qPochhammerInf (p ^ 2) (p ^ 2) ^ 6) := by
      linear_combination hv
    rw [hA, hB, e, n18_e1_eq hp]
    change _ = -qPochhammerInf p (p ^ 2) * n14_m 1 p (-1) + _ - _
    field_simp
    ring
  refine ⟨key, fun t ht0 ht ↦ ?_⟩
  have hp : ‖-t‖ < 1 := by rwa [norm_neg]
  have hQ := n18_norm_sq_lt ht
  have hJ : qPochhammerInf (t ^ 2) (t ^ 2) ≠ 0 := qPochhammerInf_self_ne_zero hQ
  have h := key (-t) (neg_ne_zero.mpr ht0) hp
  have e := n18_e1_eq hp
  rw [neg_sq] at h e
  rw [h, e]
  field_simp

end MockTheta.N18
