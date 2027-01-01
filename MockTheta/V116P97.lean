module

public import MockTheta.V113P94
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
# v116 Lemma P97: `a_n` at `p = −p₀` and `G(ε)` as a single sum over `a_{−r−1}`

Formal setting: `p₀ = X` (`pp`) in `K⸨X⸩`; `i` is a constant `I ∈ K` with `I² = −1`
(and `2 ≠ 0` in `K`). `ω₀` at the nome `q`: `Σ_s q^{s(s+1)/2}Y^s/(q²; q²)_s`;
`a_n(q) = ω₀(q^{n+1})` for `n ∈ ℤ`; `W = ω₀` at the nome `p₀`.
-/

open Finset Filter WithZero
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.V116

open MockTheta.Theorem31 QSeries.Identities

variable {K : Type*} [Field K]

/-- `ω₀(Y)` at the nome `q`. -/
noncomputable def ve_ωq (q Y : K⸨X⸩) : K⸨X⸩ :=
  ∑' s : ℕ, q ^ (s * (s + 1) / 2) * Y ^ s / ((q ^ 2; q ^ 2)_s)

/-- `a_n(q) = ω₀(q^{n+1})`, `n ∈ ℤ`. -/
noncomputable def ve_a (q : K⸨X⸩) (n : ℤ) : K⸨X⸩ := ve_ωq q (q ^ (n + 1))

lemma ve_hasSum_W {Y : K⸨X⸩} {m : ℕ} (hY : Valued.v Y ≤ exp (m : ℤ)) :
    HasSum (fun s : ℕ ↦ (pp : K⸨X⸩) ^ (s * (s + 1) / 2) * Y ^ s / ((pp ^ 2; pp ^ 2)_s))
      (ve_ωq pp Y) :=
  (LaurentSeries.summable_of_valuation_le ((m : ℤ) ^ 2 + m + 1) fun s ↦ by
    rw [map_div₀, V115.ve_v_c2, div_one, map_mul, v_pp_pow, map_pow]
    calc _ ≤ exp (-((s * (s + 1) / 2 : ℕ) : ℤ)) * exp (m : ℤ) ^ s := by gcongr
      _ ≤ _ := by
        rw [← exp_nsmul, ← exp_add, exp_le_exp, nsmul_eq_mul]
        have h := V113.ve_tri2 s
        generalize s * (s + 1) / 2 = T at h ⊢
        have h' : ((T * 2 : ℕ) : ℤ) = ((s * (s + 1) : ℕ) : ℤ) := by rw [h]
        push_cast at h' ⊢; nlinarith [sq_nonneg (2 * (s : ℤ) - 2 * m - 1)]).hasSum

/-- The sign pattern: `2·(−1)^{s(s+1)/2}(−e)^s = (1 − Je)J^s + (1 + Je)(−J)^s`. -/
lemma ve_sign {J e : K⸨X⸩} (hJ : J ^ 2 = -1) (he : e ^ 2 = 1) (s : ℕ) :
    2 * ((-1) ^ (s * (s + 1) / 2) * (-e) ^ s) = (1 - J * e) * J ^ s + (1 + J * e) * (-J) ^ s := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    rcases lt_or_ge s 4 with hs | hs
    · interval_cases s <;> norm_num
      · linear_combination 2 * e * hJ
      · linear_combination (-2) * he + (-2) * hJ
      · linear_combination (2 * e * (J ^ 2 - 1)) * hJ - 2 * e * he
    · obtain ⟨t, rfl⟩ : ∃ t, s = t + 4 := ⟨s - 4, by omega⟩
      have h := ih t (by omega)
      have hT : (t + 4) * (t + 4 + 1) / 2 = t * (t + 1) / 2 + 2 * (2 * t + 5) := by
        rw [show (t + 4) * (t + 4 + 1) = t * (t + 1) + (2 * t + 5) * 2 * 2 by ring,
          Nat.add_mul_div_right _ _ two_pos]; ring
      rw [hT, pow_add, pow_mul, neg_one_sq, one_pow, mul_one, pow_add, pow_add, pow_add]
      have e4 : (-e) ^ 4 = 1 := by linear_combination (e ^ 2 + 1) * he
      have j4 : J ^ 4 = 1 := by linear_combination (J ^ 2 - 1) * hJ
      have mj4 : (-J) ^ 4 = 1 := by linear_combination (J ^ 2 - 1) * hJ
      rw [e4, j4, mj4]
      linear_combination h

lemma ve_two_ne (h2 : (2 : K) ≠ 0) : (2 : K⸨X⸩) ≠ 0 := by
  intro h
  have : (HahnSeries.C (2 : K) : K⸨X⸩) = 0 := by rw [map_ofNat]; exact h
  exact h2 (by simpa using this)

lemma ve_v_I {J : K⸨X⸩} (hJ : J ^ 2 = -1) : Valued.v J ≤ 1 := by
  have : Valued.v J ^ 2 = 1 := by rw [← map_pow, hJ, Valuation.map_neg, map_one]
  exact (pow_le_one_iff two_ne_zero).mp this.le

/-- Lemma P97 (i): `a_n(−p₀) = ½·Σ_{σ=±1} (1 − σi(−1)ⁿ)·W(σi·p₀^{n+1})` for every `n ∈ ℤ`.

Scope: formal, in `K⸨X⸩` with `p₀ = X`; `i = I ∈ K` with `I² = −1`, `2 ≠ 0` in `K`.
[formalises: v116 Lemma P97 (i)] -/
theorem lemmaP97_i (I : K) (hI : I ^ 2 = -1) (h2 : (2 : K) ≠ 0) (n : ℤ) :
    ve_a (-pp) n = (2 : K⸨X⸩)⁻¹ *
      ((1 - HahnSeries.C I * (-1) ^ n) * ve_ωq pp (HahnSeries.C I * pp ^ (n + 1)) +
        (1 + HahnSeries.C I * (-1) ^ n) * ve_ωq pp (-HahnSeries.C I * pp ^ (n + 1))) := by
  set J : K⸨X⸩ := HahnSeries.C I with hJd
  have hJ : J ^ 2 = -1 := by rw [hJd, ← map_pow, hI, map_neg, map_one]
  have hJv := ve_v_I hJ
  set e : K⸨X⸩ := (-1) ^ n with hed
  have he : e ^ 2 = 1 := by
    rcases Int.even_or_odd n with hn | hn
    · rw [hed, hn.neg_one_zpow]; ring
    · rw [hed, hn.neg_one_zpow]; ring
  have h2' := ve_two_ne h2
  set Y : K⸨X⸩ := pp ^ (n + 1) with hYd
  have hY : (-(pp : K⸨X⸩)) ^ (n + 1) = -e * Y := by
    rw [neg_eq_neg_one_mul (pp : K⸨X⸩), mul_zpow, zpow_add_one₀ (by norm_num), hed, hYd]; ring
  obtain ⟨m, hm⟩ := V113.ve_exists_bound Y
  have hb : ∀ c : K⸨X⸩, Valued.v c ≤ 1 → Valued.v (c * Y) ≤ exp (m : ℤ) := fun c hc ↦ by
    rw [map_mul]; exact (mul_le_of_le_one_left' hc).trans hm
  have hJn : Valued.v (-J) ≤ 1 := by rw [Valuation.map_neg]; exact hJv
  have hs := ((ve_hasSum_W (hb J hJv)).mul_left (1 - J * e)).add
    ((ve_hasSum_W (hb (-J) hJn)).mul_left (1 + J * e)) |>.mul_left (2 : K⸨X⸩)⁻¹
  rw [ve_a, hY, ve_ωq]
  refine (hs.congr_fun fun s ↦ ?_).tsum_eq
  have hk := ve_sign hJ he s
  rw [neg_sq, mul_pow, mul_pow, mul_pow, neg_pow (pp : K⸨X⸩), eq_inv_mul_iff_mul_eq₀ h2']
  linear_combination ((pp : K⸨X⸩) ^ (s * (s + 1) / 2) * Y ^ s / ((pp ^ 2; pp ^ 2)_s)) * hk

lemma ve_a_neg (r : ℕ) : ve_a (pp : K⸨X⸩) (-(r : ℤ) - 1) = V113.ve_ωA (r + 1) := by
  have hp := pp_ne_zero (K := K)
  rw [ve_a, ve_ωq, V113.ve_ωA, show -(r : ℤ) - 1 + 1 = -(r : ℤ) by ring, zpow_neg,
    zpow_natCast]
  refine tsum_congr fun s ↦ ?_
  rw [V115.ve_tri3, pow_add, inv_pow, inv_pow, ← pow_mul, ← pow_mul,
    show (r + 1) * s = r * s + s by ring, pow_add]
  field_simp

/-- Lemma P97 (ii): `G(ε) = Σ_{r≥0} ε^r c_r a_{−r−1}`, `c_r = p^{r²+r}/(p³; p²)_r`; at `p = −p₀`,
`c_r = p₀^{r²+r}/(−p₀³; Q)_r`, which tends to `2^{−r}` as `p₀ → 1`.

Scope: the identity formal, in `K⸨X⸩` with `p = X`, `ε = ±1`; the substitution `p = −p₀`
formal in `p₀ = X`; the limit for real `p₀ → 1`. [formalises: v116 Lemma P97 (ii)] -/
theorem lemmaP97_ii :
    (∀ ε : K⸨X⸩, ε = 1 ∨ ε = -1 →
      HasSum (fun r : ℕ ↦ ε ^ r * ((pp : K⸨X⸩) ^ (r ^ 2 + r) / ((pp ^ 3; pp ^ 2)_r)) *
        ve_a pp (-(r : ℤ) - 1)) (V113.ve_G ε)) ∧
    (∀ r : ℕ, (-(pp : K⸨X⸩)) ^ (r ^ 2 + r) / (((-pp) ^ 3; (-(pp : K⸨X⸩)) ^ 2)_r) =
      (pp : K⸨X⸩) ^ (r ^ 2 + r) / ((-pp ^ 3; (pp : K⸨X⸩) ^ 2)_r)) ∧
    ∀ r : ℕ, Tendsto (fun x : ℝ ↦ x ^ (r ^ 2 + r) / ((-x ^ 3; x ^ 2)_r)) (nhds 1)
      (nhds ((2 : ℝ) ^ r)⁻¹) := by
  refine ⟨fun ε hε ↦ ?_, fun r ↦ ?_, fun r ↦ ?_⟩
  · refine (V113.ve_A_rows (V113.ve_v_eps hε).le).congr_fun fun r ↦ ?_
    rw [ve_a_neg, V113.ve_A, show (r + 1) ^ 2 - (r + 1) = r ^ 2 + r by
      rw [show (r + 1) ^ 2 = r ^ 2 + r + (r + 1) by ring, Nat.add_sub_cancel],
      Nat.add_sub_cancel]
    ring
  · have hev : (-(pp : K⸨X⸩)) ^ (r ^ 2 + r) = pp ^ (r ^ 2 + r) := by
      rw [show r ^ 2 + r = r * (r + 1) by ring]; exact Even.neg_pow (Nat.even_mul_succ_self r) _
    rw [hev, neg_sq, Odd.neg_pow (by decide)]
  · have hnum : Tendsto (fun x : ℝ ↦ x ^ (r ^ 2 + r)) (nhds 1) (nhds 1) := by
      simpa using ((continuous_pow (r ^ 2 + r)).tendsto (1 : ℝ))
    have hden : Tendsto (fun x : ℝ ↦ (-x ^ 3; x ^ 2)_r) (nhds 1) (nhds ((2 : ℝ) ^ r)) := by
      have h := ((show Continuous (fun x : ℝ ↦ (-x ^ 3; x ^ 2)_r) by
        unfold qPochhammer; fun_prop).tendsto (1 : ℝ))
      convert h using 2
      simp [qPochhammer]; norm_num
    simpa [div_eq_mul_inv] using hnum.mul (hden.inv₀ (by positivity))

/-- Lemma P97, (i) and (ii).

Scope: formal, in `K⸨X⸩` with `p₀ = X` (resp. `p = X`); `i = I ∈ K` with `I² = −1` and
`2 ≠ 0` in `K`; `ε = ±1`; the limit `c_r → 2^{−r}` for real `p₀ → 1`.
[formalises: v116 Lemma P97] -/
theorem lemmaP97 (I : K) (hI : I ^ 2 = -1) (h2 : (2 : K) ≠ 0) :
    (∀ n : ℤ, ve_a (-pp) n = (2 : K⸨X⸩)⁻¹ *
      ((1 - HahnSeries.C I * (-1) ^ n) * ve_ωq pp (HahnSeries.C I * pp ^ (n + 1)) +
        (1 + HahnSeries.C I * (-1) ^ n) * ve_ωq pp (-HahnSeries.C I * pp ^ (n + 1)))) ∧
    (∀ ε : K⸨X⸩, ε = 1 ∨ ε = -1 →
      HasSum (fun r : ℕ ↦ ε ^ r * ((pp : K⸨X⸩) ^ (r ^ 2 + r) / ((pp ^ 3; pp ^ 2)_r)) *
        ve_a pp (-(r : ℤ) - 1)) (V113.ve_G ε)) ∧
    (∀ r : ℕ, (-(pp : K⸨X⸩)) ^ (r ^ 2 + r) / (((-pp) ^ 3; (-(pp : K⸨X⸩)) ^ 2)_r) =
      (pp : K⸨X⸩) ^ (r ^ 2 + r) / ((-pp ^ 3; (pp : K⸨X⸩) ^ 2)_r)) ∧
    ∀ r : ℕ, Tendsto (fun x : ℝ ↦ x ^ (r ^ 2 + r) / ((-x ^ 3; x ^ 2)_r)) (nhds 1)
      (nhds ((2 : ℝ) ^ r)⁻¹) :=
  ⟨lemmaP97_i I hI h2, lemmaP97_ii⟩

end MockTheta.V116
