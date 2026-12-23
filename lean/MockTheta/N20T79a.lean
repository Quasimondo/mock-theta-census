module

public import MockTheta.N20T79
import Mathlib.Tactic

/-!
# Theorem 79 (a) (v82): the generating function of the lattice values of `g_ν`

For `|B| < |z| < 1` and `ν ∉ B^ℤ`,

`Σ_n zⁿ·(−1)ⁿ(−s; B)∞·H_ν(−Bⁿ) = ν·(sB/z; B)∞·J_B³·j(−zν)·j(−z/ν)/(j(−z)·j(ν)²)
  = (sB/z; B)∞·j(−z)·[m(1, B, −z) − m(1, B, ν)]`.

* `n20_hasSum_nu_gen`: `Σ_n zⁿB^{n(n−1)/2}ν^{(s)}_n = (sB/z; B)∞·j(−z)` for `z ≠ 0`;
* `n20_hasSum_Psi_gen`: `Σ_n zⁿB^{n(n−1)/2}Ψ^{(s)}_n = (sB/z; B)∞·j(−z)·m(1, B, −z)` in the
  annulus (Theorem 74 (a) of v77 with `(−s)ʲ` in place of `(−1)ʲ`);
* `n20_theorem79_a`, `n20_theorem79`.

Here the generating function follows from the lattice values (`n20_g_lattice`, which come from
Theorem 79 (b)) and the two series above; the text goes the other way, through Kronecker's
formula.
-/

@[expose] public section

namespace MockTheta.N20

open Finset QSeries.AppellLerch QSeries.Identities QSeries.Analytic MockTheta.N14

variable {B s ν : ℂ}

/-- The term of `Ψ^{(s)}_n` is `sʲ` times the term of `Ψ_n` (v77). -/
theorem n20_Psi_term (B s : ℂ) (n : ℤ) (j : ℕ) :
    (-s) ^ j * B ^ ((j : ℤ) ^ 2 + n * j) * n14_alpha B (j + n - 1) / qPochhammer B B j =
      s ^ j * n14_Psit B n j := by
  rw [n14_Psit, neg_pow]
  ring

/-- `Σ_n zⁿB^{n(n−1)/2}ν^{(s)}_n = (sB/z; B)∞·j(−z; B)` for `z ≠ 0`. -/
theorem n20_hasSum_nu_gen (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (s : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun n : ℤ ↦ z ^ n * B ^ zChoose2 n * n20_nu B s n)
      (qPochhammerInf (s * B / z) B * jTheta B (-z)) := by
  set θt : ℤ → ℂ := fun i ↦ z ^ i * B ^ zChoose2 i with hθt
  set E : ℕ → ℂ := fun j ↦ eulerCoeff B j * (s * B / z) ^ j with hE
  have hθ : HasSum θt (jTheta B (-z)) := by
    refine (hasSum_jTheta hB0 hB (neg_ne_zero.mpr hz)).congr_fun fun i ↦ ?_
    have e : (-1 : ℂ) ^ i * (-z) ^ i = z ^ i := by rw [← mul_zpow]; congr 1; ring
    simp only [hθt]
    rw [← e]; ring
  have hθn : Summable fun i ↦ ‖θt i‖ := by
    refine (summable_norm_theta hB0 hB hz).congr fun i ↦ ?_
    simp only [hθt]
    rw [norm_mul, norm_zpow, norm_zpow, mul_comm]
  have hEs := hasSum_qPochhammerInf_euler hB0 hB (s * B / z)
  have hEn : Summable fun j ↦ ‖E j‖ := summable_norm_eulerCoeff_mul_pow hB0 hB _
  have hprod : Summable fun x : ℤ × ℕ ↦ θt x.1 * E x.2 :=
    Summable.of_norm ((hθn.mul_of_nonneg hEn (fun _ ↦ norm_nonneg _)
      fun _ ↦ norm_nonneg _).congr fun x ↦ (norm_mul _ _).symm)
  have hU := hθ.mul hEs hprod
  set e : ℤ × ℕ ≃ ℤ × ℕ :=
    { toFun := fun x ↦ (x.1 + x.2, x.2)
      invFun := fun x ↦ (x.1 - x.2, x.2)
      left_inv := fun x ↦ Prod.ext (by simp only; ring) rfl
      right_inv := fun x ↦ Prod.ext (by simp only; ring) rfl }
  have hT : HasSum (fun x : ℤ × ℕ ↦ z ^ x.1 * B ^ zChoose2 x.1 *
      ((-s) ^ x.2 * B ^ ((x.2 : ℤ) ^ 2 + x.1 * x.2) / qPochhammer B B x.2))
      (jTheta B (-z) * qPochhammerInf (s * B / z) B) := by
    rw [← e.hasSum_iff] at hU
    refine hU.congr_fun fun x ↦ ?_
    obtain ⟨n, j⟩ := x
    simp only [Function.comp_apply, e, Equiv.coe_fn_mk, hθt]
    have h1 : zChoose2 (n + j) + ((j.choose 2 : ℕ) : ℤ) + j =
        zChoose2 n + ((j : ℤ) ^ 2 + n * j) := by
      have a1 := zChoose2_mul_two (n + j)
      have a2 := zChoose2_mul_two n
      have a3 := zChoose2_mul_two (j : ℤ)
      rw [zChoose2_natCast] at a3
      nlinarith
    have h2 : B ^ zChoose2 n * B ^ ((j : ℤ) ^ 2 + n * j) =
        B ^ zChoose2 (n + j) * B ^ j.choose 2 * B ^ j := by
      rw [← zpow_natCast B (j.choose 2), ← zpow_natCast B j, ← zpow_add₀ hB0, ← zpow_add₀ hB0,
        ← zpow_add₀ hB0, h1]
    have hzj : z ^ j ≠ 0 := pow_ne_zero _ hz
    rw [eulerCoeff, zpow_add₀ hz, zpow_natCast, div_pow, mul_pow, neg_pow s,
      show z ^ n * B ^ zChoose2 n *
          ((-1) ^ j * s ^ j * B ^ ((j : ℤ) ^ 2 + n * j) / qPochhammer B B j) =
        z ^ n * ((-1) ^ j * s ^ j / qPochhammer B B j) *
          (B ^ zChoose2 n * B ^ ((j : ℤ) ^ 2 + n * j)) by ring, h2]
    field_simp
  have hrow := hT.prod_fiberwise fun i ↦ (hT.summable.prod_factor i).hasSum
  rw [mul_comm] at hrow
  refine hrow.congr_fun fun i ↦ ?_
  simp only [n20_nu]
  rw [tsum_mul_left]

/-- `Σ_n zⁿB^{n(n−1)/2}Ψ^{(s)}_n = (sB/z; B)∞·j(−z; B)·m(1, B, −z)` for `|B| < |z| < 1`. -/
theorem n20_hasSum_Psi_gen (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (s : ℂ) {z : ℂ} (hBz : ‖B‖ < ‖z‖)
    (hz : ‖z‖ < 1) :
    HasSum (fun n : ℤ ↦ z ^ n * B ^ zChoose2 n * n20_Psi B s n)
      (qPochhammerInf (s * B / z) B * jTheta B (-z) * n14_m 1 B (-z)) := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp ((norm_nonneg B).trans_lt hBz)
  set E : ℕ → ℂ := fun j ↦ eulerCoeff B j * (s * B / z) ^ j with hE
  have hEs : Summable fun j ↦ ‖E j‖ := (summable_eulerCoeff_mul hB0 hB (s * B / z)).norm
  have hAs := n14_summable_norm_sA hB0 hB hBz hz
  have hprod : Summable fun x : ℤ × ℕ ↦ n14_sA B z x.1 * E x.2 :=
    Summable.of_norm ((hAs.mul_of_nonneg hEs (fun _ ↦ norm_nonneg _)
      fun _ ↦ norm_nonneg _).congr fun x ↦ (norm_mul _ _).symm)
  have hU : HasSum (fun x : ℤ × ℕ ↦ z * (n14_sA B z x.1 * E x.2))
      (z * ((∑' r : ℤ, n14_sLt B z r) * qPochhammerInf (s * B / z) B)) :=
    ((n14_hasSum_sA hB0 hB hBz hz).1.mul (hasSum_qPochhammerInf_euler' hB (s * B / z))
      hprod).mul_left z
  set e : ℤ × ℕ ≃ ℤ × ℕ :=
    { toFun := fun x ↦ (x.1 + x.2 - 1, x.2)
      invFun := fun x ↦ (x.1 - x.2 + 1, x.2)
      left_inv := fun x ↦ Prod.ext (by simp only; ring) rfl
      right_inv := fun x ↦ Prod.ext (by simp only; ring) rfl }
  have hT : HasSum (fun x : ℤ × ℕ ↦ z ^ x.1 * B ^ zChoose2 x.1 *
      ((-s) ^ x.2 * B ^ ((x.2 : ℤ) ^ 2 + x.1 * x.2) * n14_alpha B (x.2 + x.1 - 1) /
        qPochhammer B B x.2))
      (z * ((∑' r : ℤ, n14_sLt B z r) * qPochhammerInf (s * B / z) B)) := by
    rw [← e.hasSum_iff] at hU
    refine hU.congr_fun fun x ↦ ?_
    simp only [Function.comp_apply, e, Equiv.coe_fn_mk, hE]
    have h := n14_Psit_eq hB0 hz0 x.1 x.2
    rw [n20_Psi_term, show s * B / z = s * (B / z) by ring, mul_pow]
    linear_combination (s ^ x.2) * h
  have hrow := hT.prod_fiberwise fun i ↦ (hT.summable.prod_factor i).hasSum
  have h74 := (n14_theorem74_a hB0 hB hBz hz).2.2
  have hP : qPochhammerInf (B / z) B ≠ 0 := qPochhammerInf_ne_zero _ hB fun i h ↦ by
    have hlt : ‖B / z * B ^ i‖ < 1 := by
      rw [norm_mul, norm_div, norm_pow]
      have h1 : ‖B‖ / ‖z‖ < 1 := (div_lt_one (norm_pos_iff.mpr hz0)).mpr hBz
      exact (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (norm_nonneg _) hB.le)).trans_lt h1
    rw [h, norm_one] at hlt
    exact lt_irrefl _ hlt
  have hval : z * ((∑' r : ℤ, n14_sLt B z r) * qPochhammerInf (s * B / z) B) =
      qPochhammerInf (s * B / z) B * jTheta B (-z) * n14_m 1 B (-z) := by
    have h1 : z * ∑' r : ℤ, n14_sLt B z r = jTheta B (-z) * n14_m 1 B (-z) := by
      have h2 : qPochhammerInf (B / z) B * (z * ∑' r : ℤ, n14_sLt B z r) =
          qPochhammerInf (B / z) B * (jTheta B (-z) * n14_m 1 B (-z)) := by
        simp only [n14_sLt]
        linear_combination h74
      exact mul_left_cancel₀ hP h2
    linear_combination (qPochhammerInf (s * B / z) B) * h1
  rw [hval] at hrow
  refine hrow.congr_fun fun i ↦ ?_
  simp only [n20_Psi]
  rw [tsum_mul_left]

/-- `(−1)ⁿ(−s; B)∞·H_ν(−Bⁿ) = B^{n(n−1)/2}·[Ψ^{(s)}_n − m(1, B, ν)·ν^{(s)}_n]`. -/
theorem n20_H_lattice (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hs : qPochhammerInf (-s) B ≠ 0)
    (hν0 : ν ≠ 0) (hν : ∀ k : ℤ, ν ≠ B ^ k) (n : ℤ) :
    (-1) ^ n * qPochhammerInf (-s) B * n20_H B s ν (-B ^ n) =
      B ^ zChoose2 n * (n20_Psi B s n - n14_m 1 B ν * n20_nu B s n) := by
  have hg := (n20_g_lattice hB0 hB hs hν0 hν n).2
  have hBn : B ^ n ≠ 0 := zpow_ne_zero _ hB0
  have hH : n20_H B s ν (-B ^ n) = -B ^ (-n) * n20_g B s ν (-B ^ (-n)) := by
    rw [n20_g, show (1 : ℂ) / -B ^ (-n) = -B ^ n by rw [zpow_neg]; field_simp, ← mul_assoc,
      mul_inv_cancel₀ (neg_ne_zero.mpr (zpow_ne_zero _ hB0)), one_mul]
  have e1 : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_zpow]; norm_num
  have e2 : B ^ (-n) * B ^ zTri n = B ^ zChoose2 n := by
    rw [← zpow_add₀ hB0, zTri_eq_zChoose2, zChoose2_add_one]; congr 1; ring
  rw [hH, hg, ← e2]
  field_simp
  linear_combination (n20_Psi B s n - n14_m 1 B ν * n20_nu B s n) * e1

/-- **Theorem 79 (a)** (v82): for `ν ∉ B^ℤ` and `|B| < |z| < 1`,
`Σ_n zⁿ·(−1)ⁿ(−s; B)∞·H_ν(−Bⁿ) = ν·(sB/z; B)∞·J_B³·j(−zν)·j(−z/ν)/(j(−z)·j(ν)²)
  = (sB/z; B)∞·j(−z)·[m(1, B, −z) − m(1, B, ν)]`; hence for `n ∈ ℤ`
`g_ν(−B^{−n}) = −(−1)ⁿB^{n(n+1)/2}·[Ψ^{(s)}_n − m(1, B, ν)·ν^{(s)}_n]/(−s; B)∞`.

Scope: `B, s, ν ∈ ℂ`, `0 < |B| < 1`, `1 + sBⁿ ≠ 0` for `n ≥ 0`, `ν ≠ 0`; `H_ν`, `g_ν` are
`n20_H`, `n20_g` (v81), `j(x) = j(x; B)` is `n14_j`, `m` is `n14_m`, `J_B = (B; B)∞`;
`ν^{(s)}_n = Σ_j (−s)ʲB^{j²+nj}/(B; B)_j` (`n20_nu`) and
`Ψ^{(s)}_n = Σ_j (−s)ʲB^{j²+nj}α_{j+n−1}/(B; B)_j` (`n20_Psi`, with `α` of v76, `n14_alpha`);
both series converge (`n20_summable_nu`, `n20_g_lattice`). `n(n+1)/2` is `zTri n`. The order of
the proof is reversed: the lattice values come from Theorem 79 (b), the generating function
from them.
[formalises: v82 Theorem 79 (a)] -/
theorem n20_theorem79_a (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hs : ∀ n : ℕ, 1 + s * B ^ n ≠ 0)
    (hν0 : ν ≠ 0) (hν : ∀ k : ℤ, ν ≠ B ^ k) :
    (∀ z : ℂ, ‖B‖ < ‖z‖ → ‖z‖ < 1 →
      HasSum (fun n : ℤ ↦ z ^ n * ((-1) ^ n * qPochhammerInf (-s) B * n20_H B s ν (-B ^ n)))
        (ν * qPochhammerInf (s * B / z) B * qPochhammerInf B B ^ 3 * n14_j (-(z * ν)) B *
          n14_j (-(z / ν)) B / (n14_j (-z) B * n14_j ν B ^ 2)) ∧
      ν * qPochhammerInf (s * B / z) B * qPochhammerInf B B ^ 3 * n14_j (-(z * ν)) B *
          n14_j (-(z / ν)) B / (n14_j (-z) B * n14_j ν B ^ 2) =
        qPochhammerInf (s * B / z) B * n14_j (-z) B * (n14_m 1 B (-z) - n14_m 1 B ν)) ∧
    ∀ n : ℤ, n20_g B s ν (-B ^ (-n)) = -(-1) ^ n * B ^ zTri n *
      (n20_Psi B s n - n14_m 1 B ν * n20_nu B s n) / qPochhammerInf (-s) B := by
  have hP := n20_Pinf_ne_zero hB hs
  refine ⟨fun z hBz hz ↦ ?_, fun n ↦ (n20_g_lattice hB0 hB hP hν0 hν n).2⟩
  have hz0 : z ≠ 0 := norm_pos_iff.mp ((norm_nonneg B).trans_lt hBz)
  have hnz := n14_neg_ne_zpow hB0 hB hBz hz
  have hjz := jTheta_ne_zero hB0 hB (neg_ne_zero.mpr hz0) hnz
  have hjν := jTheta_ne_zero hB0 hB hν0 hν
  have hsub := appellLerch_sub hB0 hB one_ne_zero hν0 (neg_ne_zero.mpr hz0) hν hnz
    (by simpa using hν) (by simpa using hnz)
  have hval : ν * qPochhammerInf (s * B / z) B * qPochhammerInf B B ^ 3 * n14_j (-(z * ν)) B *
      n14_j (-(z / ν)) B / (n14_j (-z) B * n14_j ν B ^ 2) =
      qPochhammerInf (s * B / z) B * n14_j (-z) B * (n14_m 1 B (-z) - n14_m 1 B ν) := by
    change _ = _ * jTheta B (-z) * (appellLerch 1 B (-z) - appellLerch 1 B ν)
    rw [hsub, show -z / ν = -(z / ν) by ring, show 1 * ν * -z = -(z * ν) by ring, one_mul,
      one_mul]
    change _ * jTheta B _ * jTheta B _ / (jTheta B _ * jTheta B _ ^ 2) = _
    field_simp
  refine ⟨?_, hval⟩
  rw [hval]
  have h1 := n20_hasSum_Psi_gen hB0 hB s hBz hz
  have h2 := (n20_hasSum_nu_gen hB0 hB s hz0).mul_left (n14_m 1 B ν)
  convert h1.sub h2 using 1
  · funext n
    rw [n20_H_lattice hB0 hB hP hν0 hν]
    ring
  · ring

/-- **Theorem 79** (v82; any `B`, `s`). For `ν ∉ B^ℤ`:
(a) for `|B| < |z| < 1`,
`Σ_n zⁿ·(−1)ⁿ(−s; B)∞·H_ν(−Bⁿ) = ν·(sB/z; B)∞·J_B³·j(−zν)·j(−z/ν)/(j(−z)·j(ν)²)
  = (sB/z; B)∞·j(−z)·[m(1, B, −z) − m(1, B, ν)]`, hence
`g_ν(−B^{−n}) = −(−1)ⁿB^{n(n+1)/2}·[Ψ^{(s)}_n − m(1, B, ν)·ν^{(s)}_n]/(−s; B)∞` (`n ∈ ℤ`);
(b) for all `z`:
`g_ν(z) = −(1/(z·(−s; B)∞))·Σ_{j≥0} [B^{j(j+1)/2}sʲ/(B; B)_j]·m(−Bʲ/z, B, −νz)`.

Scope: as in `n20_theorem79_a` and `n20_theorem79_b`: `B, s, ν ∈ ℂ`, `0 < |B| < 1`,
`1 + sBⁿ ≠ 0` for `n ≥ 0`, `ν ≠ 0`; in (b) `z ≠ 0` off the poles of `g_ν` (`θ₁(νz) ≠ 0`), with
the convergence of the series; the sum over `n ∈ ℤ` in (a) is a `HasSum`; `ν^{(s)}_n`,
`Ψ^{(s)}_n` are `n20_nu`, `n20_Psi`.
[formalises: v82 Theorem 79] -/
theorem n20_theorem79 (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hs : ∀ n : ℕ, 1 + s * B ^ n ≠ 0)
    (hν0 : ν ≠ 0) (hν : ∀ k : ℤ, ν ≠ B ^ k) :
    ((∀ z : ℂ, ‖B‖ < ‖z‖ → ‖z‖ < 1 →
      HasSum (fun n : ℤ ↦ z ^ n * ((-1) ^ n * qPochhammerInf (-s) B * n20_H B s ν (-B ^ n)))
        (ν * qPochhammerInf (s * B / z) B * qPochhammerInf B B ^ 3 * n14_j (-(z * ν)) B *
          n14_j (-(z / ν)) B / (n14_j (-z) B * n14_j ν B ^ 2)) ∧
      ν * qPochhammerInf (s * B / z) B * qPochhammerInf B B ^ 3 * n14_j (-(z * ν)) B *
          n14_j (-(z / ν)) B / (n14_j (-z) B * n14_j ν B ^ 2) =
        qPochhammerInf (s * B / z) B * n14_j (-z) B * (n14_m 1 B (-z) - n14_m 1 B ν)) ∧
    ∀ n : ℤ, n20_g B s ν (-B ^ (-n)) = -(-1) ^ n * B ^ zTri n *
      (n20_Psi B s n - n14_m 1 B ν * n20_nu B s n) / qPochhammerInf (-s) B) ∧
    ∀ z : ℂ, z ≠ 0 → n20_theta B (ν * z) ≠ 0 →
      Summable (fun j : ℕ ↦ B ^ (j + 1).choose 2 * s ^ j / qPochhammer B B j *
        n14_m (-B ^ j / z) B (-(ν * z))) ∧
      n20_g B s ν z = -(1 / (z * qPochhammerInf (-s) B)) *
        ∑' j : ℕ, B ^ (j + 1).choose 2 * s ^ j / qPochhammer B B j *
          n14_m (-B ^ j / z) B (-(ν * z)) :=
  ⟨n20_theorem79_a hB0 hB hs hν0 hν, fun _ hz hθ ↦ n20_theorem79_b hB0 hB hs hν0 hν hz hθ⟩

end MockTheta.N20
