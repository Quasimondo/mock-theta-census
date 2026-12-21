module

public import MockTheta.Theorem210
import Mathlib.Tactic

/-!
# Theorem 209 of v199: the recurrence of `ỹ_κ`

`ỹ_{κ+2} = (Q² + Q^{κ+2})·ỹ_κ + 2Q^{κ+2}`. As for the first family (Lemmas P127–P129 of v149,
`MomentsK1.lean`, `ThetaE.lean`, `LemmaP129.lean`), through the moments
`x̃_m = s^m·CT[Θ·H_m·L̃(sz)]` (Lemma P212), the sums `G̃_i = Σ_l x̃_{i+l}/(Q)_l` (Lemma P213) and
the operators `D`, `T` in a second variable `w`.

Lemma P212 is proved by one telescoping identity for each `j` (`P212_term`):
`D_j = W_j − W_{j+1}` with `W_j = Q^m·t_j·(Q^j; Q)_m·(1 + Q^j − Q^{m+2j})·γ̃_{m+2j}`,
`t_j = (−1)ʲQ^{j(j+1)/2}`; it is v199's `Φ_j(g_j − 1)`, and it covers `m = 0` and `m ≥ 1`
together.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.ZS

variable {K : Type*} [Field K]

/-! ## The moments `x̃_m` -/

/-- `x_m = s^m·CT[Θ·H_m·Σ c_n sⁿzⁿ]`; `xmG γt m` is the `x̃_m` of v199. -/
noncomputable def xmG (c : ℕ → K⟦X⟧) (m : ℕ) : K⟦X⟧ := X ^ m * CT (Θ * (H m * LszG c))

/-- Lemma P127 (i) of v149 for any coefficients with `c 0 = 0`. -/
theorem hasSum_xmG (c : ℕ → K⟦X⟧) (hc : c 0 = 0) (m : ℕ) :
    HasSum (fun j : ℕ ↦ X ^ (2 * m) * ((-1) ^ j * X ^ (j * (j + 1)) *
    eC m j * c (m + 2 * j))) (xmG c m : K⟦X⟧) := by
  have h := (hasSum_CT (((hasSum_LszG (K := K) c).mul_left (H m)).mul_left Θ)).mul_left
    ((X : K⟦X⟧) ^ m)
  have ea : ∀ n : ℕ, (X : K⟦X⟧) ^ m * CT (Θ * (H m * (ι (c n) * z n * X ^ n))) =
      X ^ m * (c n * X ^ n * CT (Θ (K := K) * (H m * z n))) := fun n ↦ by
    rw [show ι (c n) * z n * X ^ n = ι (c n * X ^ n) * (z n : ZR K) by
      rw [map_mul, map_pow, ι_X]; ring, CT_Θ_H_ι]
  simp_rw [ea] at h
  have hg : Function.Injective (fun j : ℕ ↦ m + 2 * j) := fun a b hab ↦ by
    simp only at hab; omega
  have h2 := (hg.hasSum_iff (f := fun n : ℕ ↦ (X : K⟦X⟧) ^ m *
    (c n * X ^ n * CT (Θ (K := K) * (H m * z n)))) (fun n hn ↦ by
      simp only [Set.mem_range, not_exists] at hn
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp [hc]
      · rw [CT_Θ_H_zero m n hpos (fun j h ↦ hn j h.symm)]
        ring)).mpr h
  rw [xmG]
  convert h2 using 1
  funext j
  have := CT_Θ_H (K := K) m j
  simp only [Function.comp_apply]
  rw [show ((m + 2 * j : ℕ) : ℤ) = (m : ℤ) + 2 * j by push_cast; ring, this]
  have hc := choose_two_mul_two j
  have e : 2 * j.choose 2 + 2 * j = j * (j + 1) := by zify; linear_combination hc
  rw [show (X : K⟦X⟧) ^ (j * (j + 1)) = X ^ (2 * j.choose 2) * X ^ (2 * j) by
    rw [← pow_add, e], pow_add, show 2 * m = m + m by ring, pow_add]
  ring

/-! ## Lemma P212 -/

/-- `t_j = (−1)ʲQ^{j(j+1)/2}`. -/
noncomputable def tj (j : ℕ) : K⟦X⟧ := (-1) ^ j * X ^ (j * (j + 1))

/-- `W_j = Q^m·t_j·(Q^j; Q)_m·(1 + Q^j − Q^{m+2j})·γ̃_{m+2j}`. -/
noncomputable def W212 (m j : ℕ) : K⟦X⟧ :=
  X ^ (2 * m) * tj j * ((X : K⟦X⟧) ^ (2 * j); X ^ 2)_m *
    (1 + X ^ (2 * j) - X ^ (2 * m) * X ^ (4 * j)) * γt (m + 2 * j)

/-- The terms of `x̃_m − Q^{−m−1}x̃_{m+1} − Q^{−m−2}x̃_{m+2} + 2(Q)_mφ_m(1)` telescope. -/
lemma P212_term (m j : ℕ) :
    X ^ (2 * m) * (tj j * eC m j * γt (m + 2 * j)) - tj j * eC (m + 1) j * γt (m + 1 + 2 * j) -
      tj j * eC (m + 2) j * γt (m + 2 + 2 * j) +
      2 * (tj j * ((X : K⟦X⟧) ^ (2 * j + 2); X ^ 2)_m) =
    W212 m j - W212 m (j + 1) := by
  set a := ((X : K⟦X⟧) ^ (2 * j); X ^ 2)_m with ha
  set B := ((X : K⟦X⟧) ^ (2 * j + 2); X ^ 2)_m with hB
  set G := (γt (m + 2 * j) : K⟦X⟧) with hG
  have R : a * (1 - X ^ (2 * j) * X ^ (2 * m)) = (1 - X ^ (2 * j)) * B := by
    have h1 := qPochhammer_succ' (a := (X : K⟦X⟧) ^ (2 * j)) (q := X ^ 2) (n := m)
    have h2 := qPochhammer_succ (a := (X : K⟦X⟧) ^ (2 * j)) (q := X ^ 2) (n := m)
    rw [show (X : K⟦X⟧) ^ (2 * j) * X ^ 2 = X ^ (2 * j + 2) by ring] at h2
    rw [show ((X : K⟦X⟧) ^ 2) ^ m = X ^ (2 * m) by ring] at h1
    rw [ha, hB]; linear_combination h2 - h1
  have pa1 : ((X : K⟦X⟧) ^ (2 * j); X ^ 2)_(m + 1) = (1 - X ^ (2 * j)) * B := by
    rw [qPochhammer_succ, hB]; ring_nf
  have pa2 : ((X : K⟦X⟧) ^ (2 * j); X ^ 2)_(m + 2) =
      (1 - X ^ (2 * j)) * (B * (1 - X ^ (2 * j + 2) * X ^ (2 * m))) := by
    rw [qPochhammer_succ, qPochhammer_succ', hB]; ring_nf
  have pb1 : ((X : K⟦X⟧) ^ (2 * j + 2); X ^ 2)_(m + 1) =
      B * (1 - X ^ (2 * j + 2) * X ^ (2 * m)) := by
    rw [qPochhammer_succ', hB]; ring_nf
  have pb2 : ((X : K⟦X⟧) ^ (2 * j + 2); X ^ 2)_(m + 2) = B * (1 - X ^ (2 * j + 2) * X ^ (2 * m)) *
      (1 - X ^ (2 * j + 2) * X ^ (2 * m + 2)) := by
    rw [qPochhammer_succ', qPochhammer_succ', hB]; ring_nf
  have pc : ((X : K⟦X⟧) ^ (2 * (j + 1)); X ^ 2)_m = B := by rw [hB]; ring_nf
  have g1 : (γt (m + 1 + 2 * j) : K⟦X⟧) = 1 + X ^ (2 * m) * X ^ (4 * j) * G := by
    rw [show m + 1 + 2 * j = m + 2 * j + 1 by ring, γt_succ, hG]; ring_nf
  have g2 : (γt (m + 2 + 2 * j) : K⟦X⟧) =
      1 + X ^ 2 * X ^ (2 * m) * X ^ (4 * j) * (1 + X ^ (2 * m) * X ^ (4 * j) * G) := by
    rw [show m + 2 + 2 * j = m + 1 + 2 * j + 1 by ring, γt_succ, g1]; ring_nf
  have g3 : (γt (m + 2 * (j + 1)) : K⟦X⟧) = γt (m + 2 + 2 * j) := by ring_nf
  have et : (tj (j + 1) : K⟦X⟧) = -(X ^ (2 * j + 2) * tj j) := by
    simp only [tj]; ring
  simp only [eC, W212]
  rw [pa1, pa2, pb1, pb2, pc, g1, g3, g2, et, ← hG, ← ha]
  linear_combination (-(G * X ^ (2 * m) * X ^ (2 * j) * tj j)) * R

lemma poch_mul_qChoose (m j : ℕ) : ((X : K⟦X⟧) ^ 2; X ^ 2)_m * qChoose (X ^ 2 : K⟦X⟧) (m + j) j =
    ((X : K⟦X⟧) ^ (2 * j + 2); X ^ 2)_m := by
  have h1 := qPochhammer_add' (a := (X : K⟦X⟧) ^ 2) (q := X ^ 2) j m
  have h2 := qcp (K := K) (show m + j = m + j by rfl)
  have hj := poch_X_ne (K := K) j
  rw [show (X : K⟦X⟧) ^ 2 * (X ^ 2) ^ j = X ^ (2 * j + 2) by ring,
    show j + m = m + j by ring, ← h2] at h1
  apply mul_right_cancel₀ hj
  linear_combination h1

lemma W212_zero (m : ℕ) : (W212 m 0 : K⟦X⟧) = 0 := by
  rcases m with _ | m
  · simp [W212, γt_zero]
  · simp [W212, qPochhammer_succ]

/-- **Lemma P212** (v199): `x̃_{m+2} = Q^{m+2}x̃_m − Q·x̃_{m+1} + 2Q^{m+2}(Q)_mφ_m(1)`.

Scope: in `K[[s]]` (`K` any field), `Q = s²`, `x̃_m = s^m·CT[Θ·H_m·L̃(sz)]` (`xmG γt m`),
`φ_m(1)` as `φ1 m`; every `m ≥ 0`. The proof telescopes, as v199's, but with one identity for
each `j` (`P212_term`) in place of the polynomials (P1), (P2), and without the case split
`m = 0`, `m ≥ 1`.

[formalises: v199 Lemma P212] -/
theorem lemmaP212 (m : ℕ) : (xmG γt (m + 2) : K⟦X⟧) =
    X ^ (2 * (m + 2)) * xmG γt m - X ^ 2 * xmG γt (m + 1) +
      2 * X ^ (2 * (m + 2)) * (X ^ 2; X ^ 2)_m * φ1 m := by
  have ha := hasSum_xmG (K := K) γt γt_zero m
  have hb := hasSum_xmG (K := K) γt γt_zero (m + 1)
  have hc := hasSum_xmG (K := K) γt γt_zero (m + 2)
  have hd : HasSum (fun j ↦ tj j * ((X : K⟦X⟧) ^ (2 * j + 2); X ^ 2)_m)
      ((X ^ 2; X ^ 2)_m * φ1 m) := by
    convert (hasSum_φ1 (K := K) m).mul_left ((X ^ 2; X ^ 2)_m) using 1
    funext j
    rw [← poch_mul_qChoose, tj, φmj]; ring
  have hW : Summable (W212 (K := K) m) := summable_of_dvd fun j ↦ by
    simp only [W212, tj]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow _ (by nlinarith)) _) _) _) _) _
  have hW1 := (hasSum_nat_add_iff' (f := W212 (K := K) m) 1).mpr hW.hasSum
  simp only [range_one, sum_singleton, W212_zero, sub_zero] at hW1
  have htel := (hW.hasSum.sub hW1).mul_left ((X : K⟦X⟧) ^ (2 * (m + 2)))
  rw [sub_self, mul_zero] at htel
  have hall := (((ha.mul_left ((X : K⟦X⟧) ^ (2 * (m + 2)))).sub (hb.mul_left (X ^ 2))).sub
    hc).add (hd.mul_left (2 * X ^ (2 * (m + 2))))
  have e := hall.unique (by
    convert htel using 1
    funext j
    have := P212_term (K := K) m j
    simp only [tj] at this
    have e2 : (X : K⟦X⟧) ^ 2 * X ^ (2 * (m + 1)) = X ^ (2 * (m + 2)) := by
      rw [← pow_add]; ring_nf
    simp only [tj]
    linear_combination X ^ (2 * (m + 2)) * this +
      ((-1) ^ j * X ^ (j * (j + 1)) * eC (m + 1) j * γt (m + 1 + 2 * j)) * e2)
  linear_combination -e

/-! ## `G̃_i` and Lemma P213 -/

/-- `G_i = Σ_{l≥0} x_{i+l}/(Q)_l`; `GpG γt i` is the `G̃_i` of v199. -/
noncomputable def GpG (c : ℕ → K⟦X⟧) (i : ℕ) : K⟦X⟧ := ∑' l, Pinv l * xmG c (i + l)

lemma hasSum_GpG_CT (c : ℕ → K⟦X⟧) (i : ℕ) :
    HasSum (fun l ↦ Pinv l * xmG c (i + l)) (CT (Θ * (A i * LszG c)) : K⟦X⟧) := by
  have h := hasSum_CT (((hasSum_A (K := K) i).mul_right (LszG c)).mul_left Θ)
  convert h using 1
  funext l
  rw [aT, xmG, show (Θ * (ι (Pinv l) * X ^ (i + l) * H (i + l) * LszG c) : ZR K) =
    ι (Pinv l * X ^ (i + l)) * (Θ * (H (i + l) * LszG c)) by rw [map_mul, map_pow, ι_X]; ring,
    CT_ι_mul]
  ring

lemma GpG_eq (c : ℕ → K⟦X⟧) (i : ℕ) : (GpG c i : K⟦X⟧) = CT (Θ * (A i * LszG c)) :=
  (hasSum_GpG_CT c i).tsum_eq

lemma hasSum_GpG (c : ℕ → K⟦X⟧) (i : ℕ) :
    HasSum (fun l ↦ Pinv l * xmG c (i + l)) (GpG c i : K⟦X⟧) := by
  rw [GpG_eq]; exact hasSum_GpG_CT c i

/-- `ỹ_κ = Σ_{i≤κ} [κ; i]Q^{κ−i}G_i` (Lemma P128 (ii) of v149, for any coefficients). -/
theorem ytG_eq (c : ℕ → K⟦X⟧) (κ : ℕ) :
    (ytG c κ : K⟦X⟧) = ∑ i ∈ range (κ + 1), cc κ i * GpG c i := by
  have e : (ι (X ^ κ) * (Θ * (E * (H κ * LszG c))) : ZR K) =
      ∑ i ∈ range (κ + 1), ι (cc κ i) * (Θ * (A i * LszG c)) := by
    have := E_mul_H (K := K) κ
    rw [map_pow, ι_X]
    calc _ = Θ * (E * (X ^ κ * H κ)) * LszG c := by ring
      _ = _ := by rw [this, mul_sum, sum_mul]; exact sum_congr rfl fun i _ ↦ by ring
  rw [ytG, ← CT_ι_mul, e, map_sum]
  exact sum_congr rfl fun i _ ↦ by rw [CT_ι_mul, GpG_eq]

/-- **Lemma P213** (v199): `G̃_{i+2} + (Q + Q^{i+2})·G̃_{i+1} − Q^{i+2}·G̃_i = 2Q^{i+2}(Q)_i`.

Scope: in `K[[s]]` (`K` any field), `Q = s²`, `G̃_i = Σ_l x̃_{i+l}/(Q)_l` (`GpG γt i`, the sum in
the coefficientwise topology); every `i ≥ 0`. The proof of v199 (Lemma P212 and Lemma P127 (iii)
of v149).

[formalises: v199 Lemma P213] -/
theorem lemmaP213 (i : ℕ) : (GpG γt (i + 2) : K⟦X⟧) + (X ^ 2 + X ^ (2 * (i + 2))) *
    GpG γt (i + 1) - X ^ (2 * (i + 2)) * GpG γt i = 2 * X ^ (2 * (i + 2)) * (X ^ 2; X ^ 2)_i := by
  have S1 : HasSum (fun l ↦ Pinv l * X ^ (2 * l) * xmG γt (i + l))
      (GpG γt i - GpG γt (i + 1) : K⟦X⟧) := by
    convert (hasSum_GpG (K := K) γt i).sub
      (hasSum_shift (c := 1) (hasSum_GpG (K := K) γt (i + 1))) using 1
    · funext l
      rcases l with _ | l
      · simp [Pinv]
      · simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, one_mul]
        have hp := Pinv_succ (K := K) l
        rw [show i + 1 + l = i + (l + 1) by ring]
        linear_combination (-xmG γt (i + (l + 1))) * hp
    · ring
  have S2 : HasSum (fun l ↦ Pinv l * X ^ (2 * l) * ((X ^ 2; X ^ 2)_(i + l) * φ1 (i + l)))
      ((X ^ 2; X ^ 2)_i : K⟦X⟧) := by
    convert (hasSum_P127_iii' (K := K) i).mul_left ((X ^ 2; X ^ 2)_i) using 1
    · funext l
      linear_combination (X ^ (2 * l) * φ1 (i + l)) * Pinv_mul_poch (K := K) i l
    · ring
  have S3 := hasSum_GpG (K := K) γt (i + 1)
  have h := ((S1.mul_left (X ^ (2 * (i + 2)))).add (S2.mul_left (2 * X ^ (2 * (i + 2))))).sub
    (S3.mul_left (X ^ 2))
  have e := (hasSum_GpG (K := K) γt (i + 2)).unique (by
    convert h using 1
    funext l
    rw [show i + 2 + l = i + l + 2 by ring, lemmaP212, show i + 1 + l = i + l + 1 by ring]
    ring)
  linear_combination e

/-! ## The operator `D² − Q² − Q²T` -/

/-- `U ↦ D²U − Q²U − Q²·TU − 2Q²·e`, the recurrence of Theorem 209 as an operator. -/
noncomputable def Lop2 (U : K⟦X⟧⟦X⟧) : K⟦X⟧⟦X⟧ :=
  Dw (Dw U) - C (X ^ 4) * U - C (X ^ 4) * Tw U - C (2 * X ^ 4) * ee

/-- `𝔇V − 2Q²`, `𝔇 = M² − Q² − Q²(1 − Qw)T` (v199 §2). -/
noncomputable def Wop2 (V : K⟦X⟧⟦X⟧) : K⟦X⟧⟦X⟧ :=
  Mop (Mop V) - C (X ^ 4) * V - C (X ^ 4) * (Tw V - C (X ^ 2) * (wX * Tw V)) - C (2 * X ^ 4)

lemma Lop2_ee_mul (V : K⟦X⟧⟦X⟧) : Lop2 (ee * V) = ee * Wop2 V := by
  rw [Lop2, Wop2, Dw_ee_mul, Dw_ee_mul, Tw_mul, Tw_ee]
  simp only [Mop, map_mul, map_ofNat]
  ring

lemma Lop2_mkP (v : ℕ → K⟦X⟧) : Lop2 (mkP v) = mkP (fun κ ↦
    v (κ + 2) - X ^ 4 * v κ - X ^ 4 * (X ^ (2 * κ) * v κ) - 2 * X ^ 4 * X ^ (2 * κ)) := by
  rw [Lop2, Dw_mkP, Dw_mkP, Tw_mkP, C_mul_mkP, C_mul_mkP, ee, C_mul_mkP, mkP_sub, mkP_sub,
    mkP_sub]

/-- The coefficients of `𝔇V − 2Q²`, times `(Q)_n`. -/
noncomputable def ωF2 (B : ℕ → K⟦X⟧) (n : ℕ) : K⟦X⟧ :=
  (B (n + 2) + X ^ (2 * (n + 2)) * B (n + 1)) +
    X ^ (2 * (n + 1)) * (B (n + 1) + X ^ (2 * (n + 1)) * B n) -
    X ^ 4 * B n - X ^ 4 * (X ^ (2 * n) * B n) +
    (if n = 0 then -(2 * X ^ 4) else X ^ 6 * X ^ (2 * (n - 1)) * B (n - 1) * (1 - X ^ (2 * n)))

lemma Wop2_mkP (B : ℕ → K⟦X⟧) : Wop2 (mkP B) = mkP (ωF2 B) := by
  rw [Wop2, Mop_mkP, Mop_mkP, Tw_mkP, wX_mul_mkP]
  refine PowerSeries.ext fun n ↦ ?_
  have hc : (C (2 * X ^ 4) : K⟦X⟧⟦X⟧) = C (2 * X ^ 4) * 1 := (mul_one _).symm
  rw [hc, one_eq_mkP]
  simp only [map_sub, coeff_C_mul, coeff_mkP, ωF2]
  rcases n with _ | n
  · simp
    ring
  · simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, show n + 1 + 1 = n + 2 by ring]
    ring

/-- `Δ_i = G_{i+2} + (Q + Q^{i+2})G_{i+1} − Q^{i+2}G_i − 2Q^{i+2}(Q)_i`. -/
noncomputable def Δ2 (B : ℕ → K⟦X⟧) (i : ℕ) : K⟦X⟧ :=
  B (i + 2) + (X ^ 2 + X ^ (2 * (i + 2))) * B (i + 1) - X ^ (2 * (i + 2)) * B i -
    2 * X ^ (2 * (i + 2)) * (X ^ 2; X ^ 2)_i

lemma ωF2_zero (B : ℕ → K⟦X⟧) : ωF2 B 0 = Δ2 B 0 := by
  simp [ωF2, Δ2]; ring

/-- (G4)_i `= Δ_i + (Q^{i+1} − Q)Δ_{i−1}` (v199 §2). -/
lemma ωF2_succ (B : ℕ → K⟦X⟧) (m : ℕ) :
    ωF2 B (m + 1) = Δ2 B (m + 1) + (X ^ (2 * (m + 2)) - X ^ 2) * Δ2 B m := by
  have hP : ((X : K⟦X⟧) ^ 2; X ^ 2)_(m + 1) = (X ^ 2; X ^ 2)_m * (1 - X ^ (2 * (m + 1))) := by
    rw [qPochhammer_succ', ← pow_succ', ← pow_mul]
  simp only [ωF2, Δ2, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel,
    show m + 1 + 2 = m + 3 by ring, show m + 1 + 1 = m + 2 by ring]
  linear_combination (2 * X ^ (2 * (m + 3))) * hP

/-- **Theorem 209** (v199): `ỹ_{κ+2} = (Q² + Q^{κ+2})·ỹ_κ + 2Q^{κ+2}` for every `κ ≥ 0`.

Scope: in `K[[s]]` (`K` any field), `Q = s²`, `ỹ_κ = s^κ·CT[Θ·E·H_κ·L̃(sz)]` (`ytG γt κ`) with
the constant terms in `K[z, z⁻¹][[s]]`. The proof of v199: Lemma P128 (ii) of v149 for `L̃`
(`ytG_eq`), Lemma P213, and the operators `D`, `T` on `K[[s]][[w]]` (`Lop2`, `Wop2`).

[formalises: v199 Theorem 209] -/
theorem theorem209 (κ : ℕ) : (ytG γt (κ + 2) : K⟦X⟧) =
    (X ^ 4 + X ^ (2 * (κ + 2))) * ytG γt κ + 2 * X ^ (2 * (κ + 2)) := by
  set v : ℕ → K⟦X⟧ := ytG γt with hv
  have hU : mkP v = mkP (GpG γt) * ee := (cc_expand _ _).mp (ytG_eq γt)
  have hΔ : ∀ i, Δ2 (GpG (K := K) γt) i = 0 := fun i ↦ by
    rw [Δ2]; linear_combination lemmaP213 (K := K) i
  have hω : ∀ n, ωF2 (GpG (K := K) γt) n = 0 := fun n ↦ by
    rcases n with _ | m
    · rw [ωF2_zero, hΔ]
    · rw [ωF2_succ, hΔ, hΔ, mul_zero, add_zero]
  have hL : Lop2 (mkP v) = 0 := by
    rw [hU, mul_comm, Lop2_ee_mul, Wop2_mkP, (mkP_eq_zero).mpr hω, mul_zero]
  rw [Lop2_mkP, mkP_eq_zero] at hL
  linear_combination hL κ

/-- **Lemma P215** of v200, (a) and (b).

Scope: as in its parts: in `K[z, z⁻¹][[s]]` and `K[[s]]` (`K` any field), `Q = s²`; (a) with v200's
`γ̃` (`γt`), for every `κ ≥ 1`, divided by `(Q)∞²` and multiplied by `Q^κ` (`lemmaP215_aG`);
(b) whole (`lemmaP215_b`).

[formalises: v200 Lemma P215] -/
theorem lemmaP215 :
    (∀ κ : ℕ, 1 ≤ κ → HasSum (fun j : ℕ ↦ X ^ (2 * κ) *
      ((-1 : K⟦X⟧) ^ j * X ^ (2 * j + 2 * j.choose 2) * eC κ j *
        (ΦG γt (κ + 2 * j) + ΨG γt (κ + 2 * j)))) (ytG γt κ)) ∧
    (HasSum (fun k : ℕ ↦ (-1 : K⟦X⟧) ^ k * X ^ (2 * k + 2 * k.choose 2) * Pinv k) PQ ∧
      HasSum (fun k : ℕ ↦
        (k : K⟦X⟧) * (-1) ^ k * X ^ (2 * k + 2 * k.choose 2) * Pinv k) (-(PQ * frakD))) :=
  ⟨fun κ hκ ↦ lemmaP215_aG γt κ hκ, lemmaP215_b⟩

end MockTheta.ZS
