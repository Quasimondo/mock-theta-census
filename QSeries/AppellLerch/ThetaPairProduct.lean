module

public import QSeries.AppellLerch.HalfPeriod
public import QSeries.AppellLerch.Theta
import Mathlib.Tactic

/-!
# Products of two theta functions `j(·; q)`

For `0 < ‖q‖ < 1`:

* `jTheta_mul_jTheta_neg`: `j(z; q)·j(−z; q) = (q; q)∞(q; q²)∞·j(z²; q²)`;
* `hasSum_jTheta_neg_mul_jTheta_mul` (over `ℂ`, `q = t²`): the Laurent expansion
  `j(−z; t²)·j(tz; t²) = j(t; t⁴)·Σ_{N∈ℤ} ε_N·t^{N(N−1)/2}·z^N`, `ε_N = (−1)^{⌊N/2⌋}`;
* `hasSum_jTheta_mul_jTheta_neg_mul`:
  `j(z; t²)·j(−tz; t²) = j(t; t⁴)·Σ_N (−1)^N ε_N·t^{N(N−1)/2}z^N`;
* `summable_norm_jTheta_term`: absolute convergence of the series `Σ_n q^{n(n−1)/2}wⁿ`.
-/

@[expose] public section

namespace QSeries.AppellLerch

open Finset QSeries.Identities QSeries.Analytic

/-- `j(z; q)·j(−z; q) = (q; q)∞·(q; q²)∞·j(z²; q²)`. -/
theorem jTheta_mul_jTheta_neg {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (z : 𝕜) :
    jTheta q z * jTheta q (-z) =
      qPochhammerInf q q * qPochhammerInf q (q ^ 2) * jTheta (q ^ 2) (z ^ 2) := by
  have h1 := qPochhammerInf_mul_neg hq z
  have h2 := qPochhammerInf_mul_neg hq (q / z)
  have h3 := qPochhammerInf_even_mul_odd hq q
  rw [show q * q = q ^ 2 by ring] at h3
  have e1 : q / -z = -(q / z) := by rw [div_neg]
  have e2 : (q / z) ^ 2 = q ^ 2 / z ^ 2 := by rw [div_pow]
  simp only [jTheta, e1]
  rw [e2] at h2
  rw [show qPochhammerInf z q * qPochhammerInf (q / z) q * qPochhammerInf q q *
      (qPochhammerInf (-z) q * qPochhammerInf (-(q / z)) q * qPochhammerInf q q) =
      (qPochhammerInf z q * qPochhammerInf (-z) q) *
        (qPochhammerInf (q / z) q * qPochhammerInf (-(q / z)) q) *
        qPochhammerInf q q * qPochhammerInf q q by ring, h1, h2]
  nth_rewrite 2 [h3]
  ring

/-- `Σ_{n∈ℤ} ‖q^{n(n−1)/2}wⁿ‖ < ∞` for `0 < ‖q‖ < 1`, `w ≠ 0`. -/
theorem summable_norm_jTheta_term {q w : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hw : w ≠ 0) :
    Summable fun n : ℤ ↦ ‖q ^ zChoose2 n * w ^ n‖ := by
  have hr := norm_pos_iff.mpr hq0
  have hwn := norm_pos_iff.mpr hw
  refine Summable.of_nat_of_neg ?_ ?_
  · refine (summable_pow_choose_two_mul_pow hr hq ‖w‖).congr fun n ↦ ?_
    rw [zChoose2_natCast, norm_mul, norm_zpow, norm_zpow]
    simp
  · refine (summable_pow_choose_two_mul_pow hr hq (‖q‖ / ‖w‖)).congr fun n ↦ ?_
    rw [zChoose2_neg_natCast, norm_mul, norm_zpow, norm_zpow, zpow_neg, zpow_natCast,
      zpow_add₀ hr.ne', zpow_natCast, zpow_natCast, div_pow]
    field_simp

lemma neg_one_zpow_eq_of_even {a b : ℤ} (h : Even (a - b)) :
    (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := by
  have : a = (a - b) + b := by ring
  rw [this, zpow_add₀ (by norm_num), h.neg_one_zpow, one_mul]

/-- The sign `ε_N = (−1)^{⌊N/2⌋}`: `ε_{2M} = ε_{2M+1} = (−1)^M`. -/
noncomputable def thetaPairSign (N : ℤ) : ℂ := (-1 : ℂ) ^ (N / 2)

/-- Over `ℂ`, `q = t²`:
`j(−z; t²)·j(tz; t²) = j(t; t⁴)·Σ_{N∈ℤ} ε_N·t^{N(N−1)/2}·z^N`, `ε_N = (−1)^{⌊N/2⌋}`.
Here `j(t; t⁴) = (t; t⁴)∞(t³; t⁴)∞(t⁴; t⁴)∞ = Σ_b (−1)ᵇt^{2b²+b}`. -/
theorem hasSum_jTheta_neg_mul_jTheta_mul {t z : ℂ} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (hz : z ≠ 0) :
    HasSum (fun N : ℤ ↦ jTheta (t ^ 4) t * (thetaPairSign N * t ^ zChoose2 N * z ^ N))
      (jTheta (t ^ 2) (-z) * jTheta (t ^ 2) (t * z)) := by
  have hq0 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
  have hq : ‖t ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ht (by norm_num)
  have hq40 : t ^ 4 ≠ 0 := pow_ne_zero 4 ht0
  have hq4 : ‖t ^ 4‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ht (by norm_num)
  set f : ℤ → ℂ := fun n ↦ (-1) ^ n * (t ^ 2) ^ zChoose2 n * (-z) ^ n
  set g : ℤ → ℂ := fun n ↦ (-1) ^ n * (t ^ 2) ^ zChoose2 n * (t * z) ^ n
  have hf := hasSum_jTheta hq0 hq (neg_ne_zero.mpr hz)
  have hg := hasSum_jTheta hq0 hq (mul_ne_zero ht0 hz)
  have hfn : Summable fun n ↦ ‖f n‖ := by
    refine (summable_norm_jTheta_term hq0 hq (neg_ne_zero.mpr hz)).congr fun n ↦ ?_
    simp [f, norm_zpow]
  have hgn : Summable fun n ↦ ‖g n‖ := by
    refine (summable_norm_jTheta_term hq0 hq (mul_ne_zero ht0 hz)).congr fun n ↦ ?_
    simp [g, norm_zpow]
  have hfg := hf.mul hg (summable_mul_of_summable_norm hfn hgn)
  let σ : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.1 - p.2, p.2), invFun := fun p ↦ (p.1 + p.2, p.2),
      left_inv := fun p ↦ by simp, right_inv := fun p ↦ by simp }
  have hfg' := (σ.hasSum_iff (f := fun p : ℤ × ℤ ↦ f p.1 * g p.2)).mpr hfg
  refine hfg'.prod_fiberwise fun N ↦ ?_
  -- the theta series `Σ_n (−1)ⁿ t^{2n²−n}`
  have hθ := hasSum_jTheta hq40 hq4 ht0
  -- the fibre: `f(N − k)·g(k) = (−1)^k t^{(N−k)(N−k−1)+k²} z^N`
  have hterm : ∀ k : ℤ, f (N - k) * g k =
      (-1) ^ k * t ^ ((N - k) * (N - k - 1) + k ^ 2) * z ^ N := by
    intro k
    simp only [f, g]
    have e1 : (t ^ 2) ^ zChoose2 (N - k) = t ^ ((N - k) * (N - k - 1)) := by
      rw [← zpow_natCast, ← zpow_mul, ← zChoose2_mul_two]; push_cast; ring_nf
    have e2 : (t ^ 2) ^ zChoose2 k * t ^ k = t ^ (k ^ 2) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ ht0]
      congr 1; have := zChoose2_mul_two k; push_cast; nlinarith
    have e3 : (-z) ^ (N - k) = (-1) ^ (N - k) * z ^ (N - k) := by
      rw [neg_eq_neg_one_mul, mul_zpow]
    have e4 : (-1 : ℂ) ^ (N - k) * (-1) ^ (N - k) = 1 := by
      rw [← mul_zpow]; norm_num
    have e5 : z ^ (N - k) * z ^ k = z ^ N := by rw [← zpow_add₀ hz]; ring_nf
    rw [e1, e3, mul_zpow, show ∀ a b c d e : ℂ, (-1) ^ (N - k) * a * ((-1) ^ (N - k) * b) *
      ((-1) ^ k * c * (d * e)) = ((-1) ^ (N - k) * (-1) ^ (N - k)) * (-1) ^ k * a * (c * d) *
        (b * e) from fun a b c d e ↦ by ring, e4, e2, e5, zpow_add₀ ht0]
    ring
  change HasSum (fun k : ℤ ↦ f (N - k) * g k) _
  simp only [hterm]
  have hθ' : HasSum (fun n : ℤ ↦ (-1) ^ n * t ^ (2 * n ^ 2 - n)) (jTheta (t ^ 4) t) := by
    refine hθ.congr_fun fun n ↦ ?_
    rw [← zpow_natCast t 4, ← zpow_mul, mul_assoc, ← zpow_add₀ ht0]
    congr 2
    have := zChoose2_mul_two n
    push_cast; nlinarith
  have aux : ∀ s1 s2 s3 e1 e2 e3 : ℤ, Even (s1 - s2 - s3) → e1 = e2 + e3 →
      (-1 : ℂ) ^ s1 * t ^ e1 * z ^ N =
        (-1) ^ s2 * t ^ e2 * z ^ N * ((-1) ^ s3 * t ^ e3) := by
    intro s1 s2 s3 e1 e2 e3 hs he
    rw [he, zpow_add₀ ht0, neg_one_zpow_eq_of_even (a := s1) (b := s2 + s3)
      (by convert hs using 1; ring), zpow_add₀ (by norm_num)]
    ring
  have hN2 : zChoose2 N * 2 = N * (N - 1) := zChoose2_mul_two N
  obtain ⟨M, hM | hM⟩ := Int.even_or_odd' N
  · -- `N = 2M`: `k = M − n`
    have hb : Function.Bijective (fun k : ℤ ↦ M - k) :=
      ⟨fun a b h ↦ by simpa using h, fun b ↦ ⟨M - b, by ring⟩⟩
    have hs' := (Equiv.ofBijective _ hb).hasSum_iff.mpr
      (hθ'.mul_left ((-1) ^ M * t ^ zChoose2 N * z ^ N))
    convert hs' using 1
    · funext k
      simp only [Function.comp_apply, Equiv.ofBijective_apply]
      refine aux _ _ _ _ _ _ ⟨k - M, by ring⟩ ?_
      have : zChoose2 N = M * (2 * M - 1) := by rw [hM] at hN2 ⊢; linarith
      rw [this, hM]; ring
    · rw [thetaPairSign, hM, show 2 * M / 2 = M by omega]; ring
  · -- `N = 2M + 1`: `k = n + M`
    have hb : Function.Bijective (fun k : ℤ ↦ k - M) :=
      ⟨fun a b h ↦ by simpa using h, fun b ↦ ⟨b + M, by ring⟩⟩
    have hs' := (Equiv.ofBijective _ hb).hasSum_iff.mpr
      (hθ'.mul_left ((-1) ^ M * t ^ zChoose2 N * z ^ N))
    convert hs' using 1
    · funext k
      simp only [Function.comp_apply, Equiv.ofBijective_apply]
      refine aux _ _ _ _ _ _ ⟨0, by ring⟩ ?_
      have : zChoose2 N = M * (2 * M + 1) := by rw [hM] at hN2 ⊢; linarith
      rw [this, hM]; ring
    · rw [thetaPairSign, hM, show (2 * M + 1) / 2 = M by omega]; ring

/-- Over `ℂ`, `q = t²`: `j(z; t²)·j(−tz; t²) = j(t; t⁴)·Σ_{N∈ℤ} ε′_N·t^{N(N−1)/2}·z^N` with
`ε′_N = (−1)^N·ε_N`. -/
theorem hasSum_jTheta_mul_jTheta_neg_mul {t z : ℂ} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (hz : z ≠ 0) :
    HasSum (fun N : ℤ ↦
        jTheta (t ^ 4) t * ((-1) ^ N * thetaPairSign N * t ^ zChoose2 N * z ^ N))
      (jTheta (t ^ 2) z * jTheta (t ^ 2) (-(t * z))) := by
  have h := hasSum_jTheta_neg_mul_jTheta_mul ht0 ht (neg_ne_zero.mpr hz)
  rw [neg_neg, mul_neg] at h
  convert h using 2 with N
  rw [neg_eq_neg_one_mul z, mul_zpow]
  ring

end QSeries.AppellLerch
