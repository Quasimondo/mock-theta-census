module

public import MockTheta.V116P97
public import QSeries.Identities.QPochhammerSplit
import Mathlib.Tactic

/-!
# v117 Lemma P98: the two-variable function `F(T, Y)` behind `G′(±1)`

Formal setting: `p = X` (`pp`) in `K⸨X⸩`, `q = p²`. `ω₀(Y) = Σ_s p^{s(s+1)/2}Y^s/(q; q)_s`
(`V115.ve_ω`), `f(z) = Σ_n (p; q)_n zⁿ` (`V115.ve_f`), `G′(ε)` as in v114 (`V115.ve_G'`), and
`F(T, Y) = Σ_{n≥0} (−T)ⁿpⁿ(p; q)_n·ω₀(Ypⁿ)`. The analytic condition `|Tp| < 1` becomes
`v(T) ≤ 1`.
-/

open Finset Filter WithZero
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.V117

open MockTheta.Theorem31 QSeries.Identities MockTheta.V115

variable {K : Type*} [Field K]

/-! ### `ω₀` for every `Y` -/

lemma ve_v_ωt {Y : K⸨X⸩} {m : ℕ} (hY : Valued.v Y ≤ exp (m : ℤ)) (s : ℕ) :
    Valued.v (ve_ωt Y s) ≤ exp (-(s : ℤ) + (m + 1) ^ 2) := by
  rw [ve_ωt, map_div₀, ve_v_c2, div_one, map_mul, v_pp_pow, map_pow]
  have h2 := Nat.div_mul_cancel (Nat.even_mul_succ_self s).two_dvd
  calc _ ≤ exp (-((s * (s + 1) / 2 : ℕ) : ℤ)) * exp (m : ℤ) ^ s := by gcongr
    _ ≤ _ := by
      rw [← exp_nsmul, ← exp_add, exp_le_exp, nsmul_eq_mul]
      generalize s * (s + 1) / 2 = a at h2
      have h3 : ((a : ℤ)) * 2 = s * (s + 1) := by exact_mod_cast h2
      nlinarith [sq_nonneg ((s : ℤ) - m - 1)]

lemma ve_hasSum_ω' (Y : K⸨X⸩) : HasSum (ve_ωt Y) (ve_ω Y) := by
  obtain ⟨m, hm⟩ := V113.ve_exists_bound Y
  exact (LaurentSeries.summable_of_valuation_le _ (ve_v_ωt hm)).hasSum

lemma ve_v_ω {Y : K⸨X⸩} {m : ℕ} (hY : Valued.v Y ≤ exp (m : ℤ)) :
    Valued.v (ve_ω Y) ≤ exp (((m : ℤ) + 1) ^ 2) :=
  LaurentSeries.valuation_le_of_hasSum (ve_hasSum_ω' Y) _ fun s ↦
    (ve_v_ωt hY s).trans (exp_le_exp.mpr (by have := (Nat.cast_nonneg s : (0 : ℤ) ≤ s); omega))

/-- `ω₀(Y) = ω₀(qY) + pY·ω₀(pY)` for every `Y`. -/
lemma ve_ω_rec' (Y : K⸨X⸩) : ve_ω Y = ve_ω (Y * pp ^ 2) + pp * Y * ve_ω (Y * pp) := by
  have hd := (ve_hasSum_ω' Y).sub (ve_hasSum_ω' (Y * pp ^ 2))
  rw [← hasSum_nat_add_iff' 1] at hd
  have he := (ve_hasSum_ω' (Y * pp)).mul_left (pp * Y)
  have e : ∀ k : ℕ, ve_ωt Y (k + 1) - ve_ωt (Y * pp ^ 2) (k + 1) =
      pp * Y * ve_ωt (Y * pp) k := fun k ↦ by
    have hne : (1 : K⸨X⸩) - pp ^ 2 * (pp ^ 2) ^ k ≠ 0 := by
      intro h
      have := v_one_sub (K := K) (k := 2 * k + 2) (by omega)
      rw [show (pp : K⸨X⸩) ^ (2 * k + 2) = pp ^ 2 * (pp ^ 2) ^ k by ring, h, map_zero] at this
      exact zero_ne_one this
    have hc := ve_c2_ne (K := K) k
    rw [ve_ωt, ve_ωt, ve_ωt, ve_tri_succ, qPochhammer_succ', pow_add]
    field_simp
    ring
  have h0 : ve_ωt Y 0 - ve_ωt (Y * pp ^ 2) 0 = 0 := by simp [ve_ωt]
  simp only [Finset.sum_range_one, h0, sub_zero] at hd
  have := hd.unique (he.congr_fun fun k ↦ e k)
  linear_combination this

/-! ### (i): `F(T, Y)` -/

/-- The terms `(−T)ⁿpⁿ(p; q)_n·ω₀(Ypⁿ)` of `F(T, Y)`. -/
noncomputable def ve_Ft (T Y : K⸨X⸩) (n : ℕ) : K⸨X⸩ :=
  (-T) ^ n * (pp : K⸨X⸩) ^ n * ((pp : K⸨X⸩); pp ^ 2)_n * ve_ω (Y * pp ^ n)

/-- `F(T, Y) = Σ_{n≥0} (−T)ⁿpⁿ(p; q)_n·ω₀(Ypⁿ)`. -/
noncomputable def ve_F (T Y : K⸨X⸩) : K⸨X⸩ := ∑' n : ℕ, ve_Ft T Y n

lemma ve_v_Ypn {Y : K⸨X⸩} {m : ℕ} (hY : Valued.v Y ≤ exp (m : ℤ)) (n : ℕ) :
    Valued.v (Y * (pp : K⸨X⸩) ^ n) ≤ exp (m : ℤ) := by
  rw [map_mul]; exact mul_le_of_le_of_le_one hY (ve_v_ppn n)

lemma ve_v_Ft {T Y : K⸨X⸩} (hT : Valued.v T ≤ 1) {m : ℕ} (hY : Valued.v Y ≤ exp (m : ℤ))
    (n : ℕ) : Valued.v (ve_Ft T Y n) ≤ exp (-(n : ℤ) + ((m : ℤ) + 1) ^ 2) := by
  rw [ve_Ft, map_mul, map_mul, map_mul, ve_v_c, mul_one, map_pow, Valuation.map_neg, v_pp_pow,
    exp_add]
  calc _ ≤ 1 ^ n * exp (-(n : ℤ)) * exp (((m : ℤ) + 1) ^ 2) := by
        gcongr; exact ve_v_ω (ve_v_Ypn hY n)
    _ = _ := by rw [one_pow, one_mul]

lemma ve_hasSum_F {T : K⸨X⸩} (hT : Valued.v T ≤ 1) (Y : K⸨X⸩) :
    HasSum (ve_Ft T Y) (ve_F T Y) := by
  obtain ⟨m, hm⟩ := V113.ve_exists_bound Y
  exact (LaurentSeries.summable_of_valuation_le _ (ve_v_Ft hT hm)).hasSum

lemma ve_vpT {T : K⸨X⸩} (hT : Valued.v T ≤ 1) (k : ℕ) : Valued.v ((pp : K⸨X⸩) ^ k * T) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' (ve_v_ppn k) hT

/-- (A): `F(T, Y) = F(T, qY) + pY·F(pT, pY)`. -/
lemma ve_A {T : K⸨X⸩} (hT : Valued.v T ≤ 1) (Y : K⸨X⸩) :
    ve_F T Y = ve_F T (pp ^ 2 * Y) + pp * Y * ve_F (pp * T) (pp * Y) := by
  have h1 := ve_hasSum_F hT Y
  have h2 := (ve_hasSum_F hT (pp ^ 2 * Y)).add
    ((ve_hasSum_F (T := pp * T) (by simpa using ve_vpT hT 1) (pp * Y)).mul_left (pp * Y))
  refine h1.unique (h2.congr_fun fun n ↦ ?_)
  rw [ve_Ft, ve_Ft, ve_Ft, ve_ω_rec' (Y * pp ^ n)]
  have e1 : Y * (pp : K⸨X⸩) ^ n * pp ^ 2 = pp ^ 2 * Y * pp ^ n := by ring
  have e2 : Y * (pp : K⸨X⸩) ^ n * pp = pp * Y * pp ^ n := by ring
  rw [e1, e2]
  ring

/-- (B): `F(T, Y) = ω₀(Y) − pT·F(T, pY) + p²T·F(p²T, pY)`. -/
lemma ve_B {T : K⸨X⸩} (hT : Valued.v T ≤ 1) (Y : K⸨X⸩) :
    ve_F T Y = ve_ω Y - pp * T * ve_F T (pp * Y) + pp ^ 2 * T * ve_F (pp ^ 2 * T) (pp * Y) := by
  have h1 := ve_hasSum_F hT Y
  rw [← hasSum_nat_add_iff' 1] at h1
  have h2 := ((ve_hasSum_F hT (pp * Y)).mul_left (-(pp * T))).add
    ((ve_hasSum_F (ve_vpT hT 2) (pp * Y)).mul_left (pp ^ 2 * T))
  have h3 := h1.unique (h2.congr_fun fun n ↦ ?_)
  · simp only [Finset.range_one, Finset.sum_singleton, ve_Ft, pow_zero, mul_one,
      qPochhammer_zero] at h3
    linear_combination h3
  · rw [ve_Ft, ve_Ft, ve_Ft, qPochhammer_succ']
    have e : Y * (pp : K⸨X⸩) ^ (n + 1) = pp * Y * pp ^ n := by ring
    rw [e]
    ring

lemma ve_summable_prod' {f : ℕ × ℕ → K⸨X⸩} (c : ℕ)
    (h : ∀ x, Valued.v (f x) ≤ exp (-((x.1 + x.2 : ℕ) : ℤ) + c)) : Summable f := by
  have hp := pp_ne_zero (K := K)
  have hs := ve_summable_prod (f := fun x ↦ (pp : K⸨X⸩) ^ c * f x) fun x ↦ by
    rw [map_mul, v_pp_pow]
    calc _ ≤ exp (-(c : ℤ)) * exp (-((x.1 + x.2 : ℕ) : ℤ) + c) := by gcongr; exact h x
      _ = _ := by rw [← exp_add]; ring_nf
  exact (hs.mul_left ((pp : K⸨X⸩) ^ c)⁻¹).congr fun x ↦ by field_simp

/-- (i), the second form: `F(T, Y) = Σ_s p^{s(s+1)/2}Y^s/(q; q)_s·f(−Tp^{s+1})`. -/
lemma ve_F_second {T : K⸨X⸩} (hT : Valued.v T ≤ 1) (Y : K⸨X⸩) :
    HasSum (fun s : ℕ ↦ ve_ωt Y s * ve_f (-T * pp ^ (s + 1))) (ve_F T Y) := by
  obtain ⟨m, hm⟩ := V113.ve_exists_bound Y
  set g : ℕ × ℕ → K⸨X⸩ := fun x ↦ (-T) ^ x.1 * (pp : K⸨X⸩) ^ x.1 * ((pp : K⸨X⸩); pp ^ 2)_x.1 *
    ve_ωt (Y * pp ^ x.1) x.2 with hg
  have hsum : Summable g := ve_summable_prod' ((m + 1) ^ 2) fun x ↦ by
    rw [hg, map_mul, map_mul, map_mul, ve_v_c, mul_one, map_pow, Valuation.map_neg, v_pp_pow]
    calc _ ≤ 1 ^ x.1 * exp (-(x.1 : ℤ)) * exp (-(x.2 : ℤ) + ((m + 1) ^ 2 : ℕ)) := by
          gcongr; exact_mod_cast ve_v_ωt (ve_v_Ypn hm x.1) x.2
      _ = _ := by rw [one_pow, one_mul, ← exp_add]; push_cast; ring_nf
  have h0 := hsum.hasSum.prod_fiberwise fun n ↦ (ve_hasSum_ω' (Y * pp ^ n)).mul_left
    ((-T) ^ n * (pp : K⸨X⸩) ^ n * ((pp : K⸨X⸩); pp ^ 2)_n)
  have e0 : ∑' x, g x = ve_F T Y := h0.unique (ve_hasSum_F hT Y)
  have h1 : HasSum g (ve_F T Y) := e0 ▸ hsum.hasSum
  have h2 : HasSum (fun x : ℕ × ℕ ↦ g x.swap) (ve_F T Y) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr h1
  have hfib : ∀ s : ℕ, HasSum (fun n : ℕ ↦ g (n, s)) (ve_ωt Y s * ve_f (-T * pp ^ (s + 1))) := by
    intro s
    have hz : Valued.v (-T * (pp : K⸨X⸩) ^ (s + 1)) ≤ exp (-1) := by
      rw [map_mul, Valuation.map_neg, v_pp_pow]
      calc _ ≤ 1 * exp (-((s + 1 : ℕ) : ℤ)) := by gcongr
        _ ≤ _ := by rw [one_mul, exp_le_exp]; omega
    refine ((ve_hasSum_f hz).mul_left (ve_ωt Y s)).congr_fun fun n ↦ ?_
    simp only [hg, ve_ωt]
    ring
  exact h2.prod_fiberwise fun s ↦ hfib s

/-- (i): `G′(ε) = −ε(1 − p)·F(ε, p)`. -/
lemma ve_G'_eq {ε : K⸨X⸩} (hε : ε = 1 ∨ ε = -1) : ve_G' ε = -ε * (1 - pp) * ve_F ε pp := by
  have hv : Valued.v ε ≤ 1 := (ve_eps hε).2.le
  refine (lemmaP96_iv hε).1.unique (((ve_hasSum_F hv pp).mul_left (-ε * (1 - pp))).congr_fun
    fun n ↦ ?_)
  rw [ve_Ft, ve_an, show (pp : K⸨X⸩) * pp ^ n = pp ^ (n + 1) by ring]
  ring

/-- (i), uniqueness: a power series in `T` satisfying (B) has the coefficients of `F`. -/
lemma ve_B_unique (C : K⸨X⸩ → PowerSeries K⸨X⸩)
    (hC : ∀ Y, C Y = PowerSeries.C (ve_ω Y) - PowerSeries.C (pp : K⸨X⸩) * PowerSeries.X *
      C (pp * Y) + PowerSeries.C ((pp : K⸨X⸩) ^ 2) * PowerSeries.X *
        PowerSeries.rescale ((pp : K⸨X⸩) ^ 2) (C (pp * Y))) (n : ℕ) (Y : K⸨X⸩) :
    PowerSeries.coeff n (C Y) =
      (-1) ^ n * (pp : K⸨X⸩) ^ n * ((pp : K⸨X⸩); pp ^ 2)_n * ve_ω (pp ^ n * Y) := by
  induction n generalizing Y with
  | zero =>
    rw [hC]
    simp [mul_assoc]
  | succ n ih =>
    rw [hC, map_add, map_sub, PowerSeries.coeff_C]
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    rw [mul_assoc, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale, ih,
      qPochhammer_succ']
    rw [show (pp : K⸨X⸩) ^ n * (pp * Y) = pp ^ (n + 1) * Y by ring]
    ring

/-! ### (ii): one variable -/

/-- `F_m(T) = F(T, p^m)`. -/
noncomputable def ve_Fm (m : ℕ) (T : K⸨X⸩) : K⸨X⸩ := ve_F T ((pp : K⸨X⸩) ^ m)

/-- `Ω_m = ω₀(p^m)`. -/
noncomputable def ve_Om (m : ℕ) : K⸨X⸩ := ve_ω ((pp : K⸨X⸩) ^ m)

lemma ve_vpT' {T : K⸨X⸩} (hT : Valued.v T ≤ 1) (k : ℕ) :
    Valued.v ((pp : K⸨X⸩) ^ k * T) ≤ 1 := ve_vpT hT k

/-- (C): `F_m(T) = F_{m+2}(T) + p^{m+1}F_{m+1}(pT)`. -/
lemma ve_C {T : K⸨X⸩} (hT : Valued.v T ≤ 1) (m : ℕ) :
    ve_Fm m T = ve_Fm (m + 2) T + pp ^ (m + 1) * ve_Fm (m + 1) (pp * T) := by
  rw [ve_Fm, ve_A hT, ve_Fm, ve_Fm, show (pp : K⸨X⸩) ^ (m + 2) = pp ^ 2 * pp ^ m by ring,
    show (pp : K⸨X⸩) ^ (m + 1) = pp * pp ^ m by ring]

/-- (C) for every `m ∈ ℤ`: `F(T, p^m) = F(T, p^{m+2}) + p^{m+1}F(pT, p^{m+1})`. -/
lemma ve_C_int {T : K⸨X⸩} (hT : Valued.v T ≤ 1) (m : ℤ) :
    ve_F T ((pp : K⸨X⸩) ^ m) = ve_F T ((pp : K⸨X⸩) ^ (m + 2)) +
      pp ^ (m + 1) * ve_F (pp * T) ((pp : K⸨X⸩) ^ (m + 1)) := by
  rw [ve_A hT, zpow_add₀ pp_ne_zero, zpow_add₀ pp_ne_zero, zpow_one, zpow_two]
  ring_nf

/-- (D): `F₀(T) = Ω₀ − pT·F₁(T) + p²T·F₁(p²T)`. -/
lemma ve_D {T : K⸨X⸩} (hT : Valued.v T ≤ 1) :
    ve_Fm 0 T = ve_Om 0 - pp * T * ve_Fm 1 T + pp ^ 2 * T * ve_Fm 1 (pp ^ 2 * T) := by
  rw [ve_Fm, ve_B hT, ve_Om, ve_Fm, ve_Fm, pow_zero, mul_one, pow_one]

/-- (E): `F₁(T) = Ω₁ − pT·F₀(T) + p²T·F₁(pT) + p²T·F₀(p²T) − p³T·F₁(p³T)`. -/
lemma ve_E {T : K⸨X⸩} (hT : Valued.v T ≤ 1) :
    ve_Fm 1 T = ve_Om 1 - pp * T * ve_Fm 0 T + pp ^ 2 * T * ve_Fm 1 (pp * T) +
      pp ^ 2 * T * ve_Fm 0 (pp ^ 2 * T) - pp ^ 3 * T * ve_Fm 1 (pp ^ 3 * T) := by
  have h1 : ve_Fm 1 T = ve_Om 1 - pp * T * ve_Fm 2 T + pp ^ 2 * T * ve_Fm 2 (pp ^ 2 * T) := by
    rw [ve_Fm, ve_B hT, ve_Om, ve_Fm, ve_Fm, pow_one, ← pow_two]
  have h2 := ve_C hT 0
  have h3 := ve_C (ve_vpT hT 2) 0
  rw [zero_add, pow_one] at h2 h3
  rw [show (pp : K⸨X⸩) * (pp ^ 2 * T) = pp ^ 3 * T by ring] at h3
  rw [h1]
  linear_combination (pp * T) * h2 - (pp ^ 2 * T) * h3

/-- (F): the equation of order four for `F₁`. -/
lemma ve_Feq {T : K⸨X⸩} (hT : Valued.v T ≤ 1) :
    (1 - pp ^ 2 * T ^ 2) * ve_Fm 1 T - pp ^ 2 * T * ve_Fm 1 (pp * T) +
      pp ^ 3 * (1 + pp ^ 2) * T ^ 2 * ve_Fm 1 (pp ^ 2 * T) + pp ^ 3 * T * ve_Fm 1 (pp ^ 3 * T) -
        pp ^ 6 * T ^ 2 * ve_Fm 1 (pp ^ 4 * T) = ve_Om 1 + (pp ^ 2 - pp) * T * ve_Om 0 := by
  have hE := ve_E hT
  have hD := ve_D hT
  have hD2 := ve_D (ve_vpT hT 2)
  rw [show (pp : K⸨X⸩) ^ 2 * (pp ^ 2 * T) = pp ^ 4 * T by ring] at hD2
  linear_combination hE - (pp * T) * hD + (pp ^ 2 * T) * hD2

/-! ### (ii): `F₁ = Ω₁U + Ω₀V` as power series in `T` -/

/-- The solution of `a_{k+2} = a_k − p^{k+1}a_{k+1}` with `a₀ = A0`, `a₁ = A1` (index shifted
by one against v117: `ve_seq A0 A1 k = a_{k−1}`). -/
noncomputable def ve_seq (A0 A1 : K⸨X⸩) : ℕ → K⸨X⸩
  | 0 => A0
  | 1 => A1
  | k + 2 => ve_seq A0 A1 k - (pp : K⸨X⸩) ^ (k + 1) * ve_seq A0 A1 (k + 1)

/-- `Σ_n (−T)ⁿpⁿ(p; q)_n·A_{n+1}` as a power series in `T`. -/
noncomputable def ve_S (A : ℕ → K⸨X⸩) : PowerSeries K⸨X⸩ :=
  PowerSeries.mk fun n ↦ (-1) ^ n * (pp : K⸨X⸩) ^ n * ((pp : K⸨X⸩); pp ^ 2)_n * A (n + 1)

/-- The operator `L` on the left of (F). -/
noncomputable def ve_L (g : PowerSeries K⸨X⸩) : PowerSeries K⸨X⸩ :=
  g - PowerSeries.C ((pp : K⸨X⸩) ^ 2) * (PowerSeries.X ^ 2 * g) -
    PowerSeries.C ((pp : K⸨X⸩) ^ 2) * (PowerSeries.X * PowerSeries.rescale (pp : K⸨X⸩) g) +
    PowerSeries.C ((pp : K⸨X⸩) ^ 3 * (1 + pp ^ 2)) *
      (PowerSeries.X ^ 2 * PowerSeries.rescale ((pp : K⸨X⸩) ^ 2) g) +
    PowerSeries.C ((pp : K⸨X⸩) ^ 3) * (PowerSeries.X * PowerSeries.rescale ((pp : K⸨X⸩) ^ 3) g) -
    PowerSeries.C ((pp : K⸨X⸩) ^ 6) * (PowerSeries.X ^ 2 * PowerSeries.rescale ((pp : K⸨X⸩) ^ 4) g)

/-- (F) holds for `Σ (−T)ⁿpⁿ(p; q)_n A_{n+1}` with any solution `A` of the recurrence. -/
lemma ve_L_S (A : ℕ → K⸨X⸩) (hA : ∀ k, A (k + 2) = A k - (pp : K⸨X⸩) ^ (k + 1) * A (k + 1)) :
    ve_L (ve_S A) = PowerSeries.C (A 1) +
      PowerSeries.C ((pp : K⸨X⸩) ^ 2 - pp) * PowerSeries.X * PowerSeries.C (A 0) := by
  have e : PowerSeries.C (A 1) + PowerSeries.C ((pp : K⸨X⸩) ^ 2 - pp) * PowerSeries.X *
      PowerSeries.C (A 0) = PowerSeries.C (A 1) +
        PowerSeries.C (((pp : K⸨X⸩) ^ 2 - pp) * A 0) * PowerSeries.X ^ 1 := by
    rw [pow_one, map_mul]; ring
  rw [e]
  refine PowerSeries.ext fun n ↦ ?_
  simp only [ve_L, ve_S, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_rescale, PowerSeries.coeff_mk, PowerSeries.coeff_C,
    PowerSeries.coeff_X_pow]
  rcases n with _ | _ | n
  · simp
  · simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_mk]
    norm_num
    rw [hA 0]
    ring
  · simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_mk,
      show 2 ≤ n + 2 by omega, ↓reduceIte, Nat.add_one_ne_zero,
      show n + 1 + 1 - 2 = n by omega, show n + 1 + 1 ≠ 1 by omega, mul_zero, add_zero]
    rw [hA (n + 1), qPochhammer_succ', qPochhammer_succ']
    ring

lemma ve_Om_rec (k : ℕ) : ve_Om (K := K) (k + 2) = ve_Om k - pp ^ (k + 1) * ve_Om (k + 1) := by
  have h := ve_ω_rec' (K := K) ((pp : K⸨X⸩) ^ k)
  rw [ve_Om, ve_Om, ve_Om, show (pp : K⸨X⸩) ^ (k + 2) = pp ^ k * pp ^ 2 by ring,
    show (pp : K⸨X⸩) ^ (k + 1) = pp ^ k * pp by ring]
  linear_combination -h

lemma ve_seq_rec (A0 A1 : K⸨X⸩) (k : ℕ) : ve_seq A0 A1 (k + 2) =
    ve_seq A0 A1 k - (pp : K⸨X⸩) ^ (k + 1) * ve_seq A0 A1 (k + 1) := rfl

/-- `Ω_k = X_{k−1}·Ω₁ + Y_{k−1}·Ω₀`. -/
lemma ve_Om_split (k : ℕ) :
    ve_Om (K := K) k = ve_Om 1 * ve_seq 0 1 k + ve_Om 0 * ve_seq 1 0 k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | k
    · simp [ve_seq]
    · simp [ve_seq]
    · rw [ve_Om_rec, ve_seq_rec, ve_seq_rec, ih k (by omega), ih (k + 1) (by omega)]
      ring

/-- `F₁(T) = Σ_n coeff_n(S_Ω)·Tⁿ`: `ve_S ve_Om` is the power series of `F₁`. -/
lemma ve_F1_series {T : K⸨X⸩} (hT : Valued.v T ≤ 1) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n (ve_S ve_Om) * T ^ n) (ve_Fm 1 T) :=
  (ve_hasSum_F hT _).congr_fun fun n ↦ by
    rw [ve_S, PowerSeries.coeff_mk, ve_Ft, ve_Om, pow_one, ← pow_succ', neg_pow]
    ring

/-- (ii), the power series part: with `U = ve_S (X_n)`, `V = ve_S (Y_n)`:
`F₁ = Ω₁U + Ω₀V`, `L·F₁ = Ω₁ + (p² − p)T·Ω₀`, `L·U = 1`, `L·V = (p² − p)T`. -/
lemma ve_ii_series :
    ve_S ve_Om = PowerSeries.C (ve_Om (K := K) 1) * ve_S (ve_seq 0 1) +
      PowerSeries.C (ve_Om 0) * ve_S (ve_seq 1 0) ∧
    ve_L (ve_S ve_Om) = PowerSeries.C (ve_Om (K := K) 1) +
      PowerSeries.C ((pp : K⸨X⸩) ^ 2 - pp) * PowerSeries.X * PowerSeries.C (ve_Om 0) ∧
    ve_L (ve_S (ve_seq (K := K) 0 1)) = 1 ∧
    ve_L (ve_S (ve_seq (K := K) 1 0)) = PowerSeries.C ((pp : K⸨X⸩) ^ 2 - pp) * PowerSeries.X := by
  refine ⟨PowerSeries.ext fun n ↦ ?_, ve_L_S _ ve_Om_rec, ?_, ?_⟩
  · simp only [ve_S, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    rw [ve_Om_split (n + 1)]
    ring
  · rw [ve_L_S _ (ve_seq_rec 0 1)]; simp [ve_seq]
  · rw [ve_L_S _ (ve_seq_rec 1 0)]; simp [ve_seq]

/-- Lemma P98 (i): for `|Tp| < 1` (here `v(T) ≤ 1`) and every `Y`, the series
`F(T, Y) = Σ_{n≥0} (−T)ⁿpⁿ(p; q)_n·ω₀(Ypⁿ) = Σ_{s≥0} p^{s(s+1)/2}Y^s/(q; q)_s·f(−Tp^{s+1})`
converges, `G′(ε) = −ε(1 − p)·F(ε, p)`, and `F` satisfies (A) and (B). A power series
`Σ_n c_n(Y)Tⁿ` satisfying (B) has `c_n(Y) = (−1)ⁿpⁿ(p; q)_n·ω₀(pⁿY)`.

Scope: formal, in `K⸨X⸩` with `p = X`; `T` with `v(T) ≤ 1` in place of `|Tp| < 1`, `Y` any
element; `ε = ±1`; in the uniqueness clause `T` is the variable of `K⸨X⸩⟦T⟧`.
[formalises: v117 Lemma P98 (i)] -/
theorem lemmaP98_i {T : K⸨X⸩} (hT : Valued.v T ≤ 1) (Y : K⸨X⸩) :
    HasSum (ve_Ft T Y) (ve_F T Y) ∧
    HasSum (fun s : ℕ ↦ ve_ωt Y s * ve_f (-T * pp ^ (s + 1))) (ve_F T Y) ∧
    (∀ ε : K⸨X⸩, ε = 1 ∨ ε = -1 → ve_G' ε = -ε * (1 - pp) * ve_F ε pp) ∧
    ve_F T Y = ve_F T (pp ^ 2 * Y) + pp * Y * ve_F (pp * T) (pp * Y) ∧
    ve_F T Y = ve_ω Y - pp * T * ve_F T (pp * Y) + pp ^ 2 * T * ve_F (pp ^ 2 * T) (pp * Y) ∧
    ∀ C : K⸨X⸩ → PowerSeries K⸨X⸩, (∀ Y, C Y = PowerSeries.C (ve_ω Y) -
      PowerSeries.C (pp : K⸨X⸩) * PowerSeries.X * C (pp * Y) +
        PowerSeries.C ((pp : K⸨X⸩) ^ 2) * PowerSeries.X *
          PowerSeries.rescale ((pp : K⸨X⸩) ^ 2) (C (pp * Y))) →
      ∀ n Y, PowerSeries.coeff n (C Y) =
        (-1) ^ n * (pp : K⸨X⸩) ^ n * ((pp : K⸨X⸩); pp ^ 2)_n * ve_ω (pp ^ n * Y) :=
  ⟨ve_hasSum_F hT Y, ve_F_second hT Y, fun _ hε ↦ ve_G'_eq hε, ve_A hT Y, ve_B hT Y,
    fun C hC n Y ↦ ve_B_unique C hC n Y⟩

/-- Lemma P98 (ii): (C), (D), (E) and (F) for `F_m(T) = F(T, p^m)`; with
`a_n = X_n·a₀ + Y_n·a_{−1}`, `F₁ = Ω₁·U + Ω₀·V`, `L·U = 1` and `L·V = (p² − p)T`.

Scope: formal, in `K⸨X⸩` with `p = X`; (C)–(F) as identities at every `T` with `v(T) ≤ 1`
(for (C) at every `m ∈ ℤ`); `U`, `V`, `L` and `F₁ = Ω₁U + Ω₀V` as power series in `T`
(`ve_S`, `ve_L`; `ve_F1_series` says that `ve_S ve_Om` is the series of `F₁`). The sequences
are indexed from `−1`: `ve_seq 0 1 k = X_{k−1}`, `ve_seq 1 0 k = Y_{k−1}`, `ve_Om k = a_{k−1}`.
[formalises: v117 Lemma P98 (ii)] -/
theorem lemmaP98_ii {T : K⸨X⸩} (hT : Valued.v T ≤ 1) :
    (∀ m : ℤ, ve_F T ((pp : K⸨X⸩) ^ m) = ve_F T ((pp : K⸨X⸩) ^ (m + 2)) +
      pp ^ (m + 1) * ve_F (pp * T) ((pp : K⸨X⸩) ^ (m + 1))) ∧
    ve_Fm 0 T = ve_Om 0 - pp * T * ve_Fm 1 T + pp ^ 2 * T * ve_Fm 1 (pp ^ 2 * T) ∧
    ve_Fm 1 T = ve_Om 1 - pp * T * ve_Fm 0 T + pp ^ 2 * T * ve_Fm 1 (pp * T) +
      pp ^ 2 * T * ve_Fm 0 (pp ^ 2 * T) - pp ^ 3 * T * ve_Fm 1 (pp ^ 3 * T) ∧
    (1 - pp ^ 2 * T ^ 2) * ve_Fm 1 T - pp ^ 2 * T * ve_Fm 1 (pp * T) +
      pp ^ 3 * (1 + pp ^ 2) * T ^ 2 * ve_Fm 1 (pp ^ 2 * T) + pp ^ 3 * T * ve_Fm 1 (pp ^ 3 * T) -
        pp ^ 6 * T ^ 2 * ve_Fm 1 (pp ^ 4 * T) = ve_Om 1 + (pp ^ 2 - pp) * T * ve_Om 0 ∧
    (∀ k, ve_Om (K := K) k = ve_Om 1 * ve_seq 0 1 k + ve_Om 0 * ve_seq 1 0 k) ∧
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n (ve_S ve_Om) * T ^ n) (ve_Fm 1 T) ∧
    ve_S ve_Om = PowerSeries.C (ve_Om (K := K) 1) * ve_S (ve_seq 0 1) +
      PowerSeries.C (ve_Om 0) * ve_S (ve_seq 1 0) ∧
    ve_L (ve_S ve_Om) = PowerSeries.C (ve_Om (K := K) 1) +
      PowerSeries.C ((pp : K⸨X⸩) ^ 2 - pp) * PowerSeries.X * PowerSeries.C (ve_Om 0) ∧
    ve_L (ve_S (ve_seq (K := K) 0 1)) = 1 ∧
    ve_L (ve_S (ve_seq (K := K) 1 0)) = PowerSeries.C ((pp : K⸨X⸩) ^ 2 - pp) * PowerSeries.X :=
  ⟨ve_C_int hT, ve_D hT, ve_E hT, ve_Feq hT, ve_Om_split, ve_F1_series hT, ve_ii_series⟩

/-! ### (iii): partial fractions in `T` -/

/-- `(p; q)∞`. -/
noncomputable abbrev ve_P : K⸨X⸩ := ((pp : K⸨X⸩); pp ^ 2)_∞

/-- The terms of (G) without the factor `(p; q)∞`. -/
noncomputable def ve_g (T Y : K⸨X⸩) (x : ℕ × ℕ) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ (x.1 * (x.1 + 1) / 2 + x.2) * Y ^ x.1 /
    (((pp : K⸨X⸩) ^ 2; pp ^ 2)_x.1 * ((pp : K⸨X⸩) ^ 2; pp ^ 2)_x.2 *
      (1 + T * pp ^ (x.1 + 2 * x.2 + 1)))

lemma ve_v_1T {T : K⸨X⸩} (hT : Valued.v T ≤ 1) (r : ℕ) :
    Valued.v (1 + T * (pp : K⸨X⸩) ^ (r + 1)) = 1 := by
  refine Valuation.map_one_add_of_lt _ ?_
  rw [map_mul, v_pp_pow]
  calc _ ≤ 1 * exp (-((r + 1 : ℕ) : ℤ)) := by gcongr
    _ < 1 := by rw [one_mul, ← exp_zero, exp_lt_exp]; omega

lemma ve_v_g {T Y : K⸨X⸩} (hT : Valued.v T ≤ 1) {m : ℕ} (hY : Valued.v Y ≤ exp (m : ℤ))
    (x : ℕ × ℕ) : Valued.v (ve_g T Y x) ≤ exp (-((x.1 + x.2 : ℕ) : ℤ) + ((m + 1) ^ 2 : ℕ)) := by
  simp only [ve_g, map_div₀, map_mul, ve_v_c2, ve_v_1T hT, mul_one, div_one]
  rw [v_pp_pow, map_pow]
  have h2 := Nat.div_mul_cancel (Nat.even_mul_succ_self x.1).two_dvd
  calc _ ≤ exp (-((x.1 * (x.1 + 1) / 2 + x.2 : ℕ) : ℤ)) * exp (m : ℤ) ^ x.1 := by gcongr
    _ ≤ _ := by
      rw [← exp_nsmul, ← exp_add, exp_le_exp, nsmul_eq_mul]
      generalize x.1 * (x.1 + 1) / 2 = a at h2
      have h3 : ((a : ℤ)) * 2 = x.1 * (x.1 + 1) := by exact_mod_cast h2
      push_cast
      nlinarith [sq_nonneg ((x.1 : ℤ) - m - 1)]

/-- (G): `F(T, Y) = (p; q)∞·Σ_{s,j≥0} p^{s(s+1)/2+j}Y^s/((q; q)_s(q; q)_j(1 + Tp^{s+2j+1}))`. -/
lemma ve_G {T : K⸨X⸩} (hT : Valued.v T ≤ 1) (Y : K⸨X⸩) :
    HasSum (fun x ↦ ve_P * ve_g T Y x) (ve_F T Y) := by
  obtain ⟨m, hm⟩ := V113.ve_exists_bound Y
  have hs : Summable (ve_g T Y) := ve_summable_prod' _ (ve_v_g hT hm)
  have h := hs.hasSum.mul_left (ve_P (K := K))
  have hfib : ∀ s : ℕ, HasSum (fun j ↦ ve_P * ve_g T Y (s, j))
      (ve_ωt Y s * ve_f (-T * pp ^ (s + 1))) := by
    intro s
    have hz : Valued.v (-T * (pp : K⸨X⸩) ^ (s + 1)) ≤ exp (-1) := by
      rw [map_mul, Valuation.map_neg, v_pp_pow]
      calc _ ≤ 1 * exp (-((s + 1 : ℕ) : ℤ)) := by gcongr
        _ ≤ _ := by rw [one_mul, exp_le_exp]; omega
    refine ((lemmaP96_i hz).2.mul_left (ve_ωt Y s)).congr_fun fun j ↦ ?_
    have e : 1 - -T * (pp : K⸨X⸩) ^ (s + 1) * pp ^ (2 * j) = 1 + T * pp ^ (s + 2 * j + 1) := by
      ring
    rw [ve_g, ve_ωt, e, pow_add]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have h0 := h.prod_fiberwise hfib
  have e0 := h0.unique (ve_F_second hT Y)
  rw [e0] at h
  exact h

/-- `C_{k+1}(Y) = (p; q)∞·Σ_{s+2j=k} p^{s(s+1)/2+j}Y^s/((q; q)_s(q; q)_j)`. -/
noncomputable def ve_Cr (Y : K⸨X⸩) (k : ℕ) : K⸨X⸩ :=
  ve_P * ∑ j ∈ Finset.range (k / 2 + 1), (pp : K⸨X⸩) ^ ((k - 2 * j) * (k - 2 * j + 1) / 2 + j) *
    Y ^ (k - 2 * j) / (((pp : K⸨X⸩) ^ 2; pp ^ 2)_(k - 2 * j) * ((pp : K⸨X⸩) ^ 2; pp ^ 2)_j)

/-- Regrouping a family on `ℕ × ℕ` along `k = s + c·j`. -/
lemma ve_regroup' (c : ℕ) (hc : 0 < c) {f : ℕ × ℕ → K⸨X⸩} {a : K⸨X⸩} (hf : HasSum f a) :
    HasSum (fun k : ℕ ↦ ∑ j ∈ Finset.range (k / c + 1), f (k - c * j, j)) a := by
  set F' : ℕ × ℕ → K⸨X⸩ := fun y ↦ if c * y.2 ≤ y.1 then f (y.1 - c * y.2, y.2) else 0
    with hF'
  set ψ : ℕ × ℕ → ℕ × ℕ := fun x ↦ (x.1 + c * x.2, x.2) with hψ
  have hinj : Function.Injective ψ := fun x y h ↦ by
    simp only [hψ, Prod.mk.injEq] at h
    exact Prod.ext (by rw [h.2] at h; omega) h.2
  have hzero : ∀ y ∉ Set.range ψ, F' y = 0 := fun y hy ↦ by
    simp only [hF']
    split_ifs with h
    · exact absurd ⟨(y.1 - c * y.2, y.2), by simp only [hψ]; ext <;> simp; omega⟩ hy
    · rfl
  have hc' : F' ∘ ψ = f := funext fun x ↦ by
    simp only [Function.comp_apply, hF', hψ, show c * x.2 ≤ x.1 + c * x.2 by omega, ↓reduceIte,
      Nat.add_sub_cancel]
  have h1 : HasSum F' a := (hinj.hasSum_iff hzero).mp (hc' ▸ hf)
  refine h1.prod_fiberwise fun k ↦ ?_
  have hk : ∀ j, c * j ≤ k ↔ j < k / c + 1 := fun j ↦ by
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hc, mul_comm]
  convert hasSum_sum_of_ne_finset_zero (s := Finset.range (k / c + 1)) (f := fun j ↦ F' (k, j))
    fun j hj ↦ ?_ using 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_range, ← hk] at hj
    rw [hF']
    dsimp only
    simp only [hj, ↓reduceIte]
  · simp only [Finset.mem_range, ← hk] at hj
    rw [hF']
    dsimp only
    simp only [hj, ↓reduceIte]
  · infer_instance

lemma ve_regroup {f : ℕ × ℕ → K⸨X⸩} {a : K⸨X⸩} (hf : HasSum f a) :
    HasSum (fun k : ℕ ↦ ∑ j ∈ Finset.range (k / 2 + 1), f (k - 2 * j, j)) a :=
  ve_regroup' 2 two_pos hf

/-- (H): `F(T, Y) = Σ_{r≥1} C_r(Y)/(1 + Tp^r)`. -/
lemma ve_H {T : K⸨X⸩} (hT : Valued.v T ≤ 1) (Y : K⸨X⸩) :
    HasSum (fun k : ℕ ↦ ve_Cr Y k / (1 + T * pp ^ (k + 1))) (ve_F T Y) := by
  refine (ve_regroup (ve_G hT Y)).congr_fun fun k ↦ ?_
  rw [ve_Cr, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_range] at hj
  rw [ve_g, show k - 2 * j + 2 * j + 1 = k + 1 by omega]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- (I): `Σ_{r≥1} C_r(Y)u^{r−1} = (p; q)∞·ω₀(Yu)/(pu²; q)∞` for `|u| < |p|^{−1/2}`
(here `v(u) ≤ 1`). -/
lemma ve_I {u : K⸨X⸩} (hu : Valued.v u ≤ 1) (Y : K⸨X⸩) :
    HasSum (fun k : ℕ ↦ ve_Cr Y k * u ^ k)
      (ve_P * ve_ω (Y * u) / ((pp : K⸨X⸩) * u ^ 2; pp ^ 2)_∞) := by
  have hx : Valued.v ((pp : K⸨X⸩) * u ^ 2) ≤ exp (-1) := by
    rw [map_mul, v_pp, map_pow]
    calc _ ≤ exp (-1) * 1 ^ 2 := by gcongr
      _ = _ := by rw [one_pow, mul_one]
  obtain ⟨m, hm⟩ := V113.ve_exists_bound (Y * u)
  have h1 := ve_hasSum_ω' (Y * u)
  have h2 := ve_inv_euler hx
  have hs : Summable fun x : ℕ × ℕ ↦ ve_ωt (Y * u) x.1 *
      (((pp : K⸨X⸩) * u ^ 2) ^ x.2 / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_x.2) :=
    ve_summable_prod' ((m + 1) ^ 2) fun x ↦ by
      rw [map_mul, map_div₀, ve_v_c2, div_one]
      calc _ ≤ exp (-(x.1 : ℤ) + ((m : ℤ) + 1) ^ 2) * exp (-(x.2 : ℤ)) :=
            mul_le_mul' (ve_v_ωt hm x.1) (by
              rw [map_pow]
              calc _ ≤ exp (-1) ^ x.2 := pow_le_pow_left₀ zero_le hx _
                _ = _ := by rw [← exp_nsmul]; simp)
        _ = _ := by rw [← exp_add]; push_cast; ring_nf
  have h3 := ((h1.mul h2 hs).mul_left (ve_P (K := K)))
  rw [← mul_assoc, ← div_eq_mul_inv] at h3
  refine (ve_regroup h3).congr_fun fun k ↦ ?_
  rw [ve_Cr, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_range] at hj
  have hk : u ^ k = u ^ (k - 2 * j) * (u ^ 2) ^ j := by
    rw [← pow_mul, ← pow_add, show k - 2 * j + 2 * j = k by omega]
  rw [ve_ωt, hk, pow_add]
  simp only [div_eq_mul_inv, mul_pow, mul_inv]
  ring

/-- The bound `v(C_{k+1}(Y)) ≤ v((p; q)∞)·e^{−(k − m²)/2}` for `v(Y) ≤ e^m`. -/
lemma ve_v_Cr {Y : K⸨X⸩} {m : ℕ} (hY : Valued.v Y ≤ exp (m : ℤ)) (k : ℕ) :
    Valued.v (ve_Cr Y k) * Valued.v (ve_Cr Y k) ≤
      Valued.v (ve_P (K := K)) * Valued.v (ve_P (K := K)) * exp (-(k : ℤ) + (m : ℤ) ^ 2) := by
  rw [ve_Cr, map_mul]
  have hs : Valued.v (∑ j ∈ Finset.range (k / 2 + 1), (pp : K⸨X⸩) ^ ((k - 2 * j) *
      (k - 2 * j + 1) / 2 + j) * Y ^ (k - 2 * j) / (((pp : K⸨X⸩) ^ 2; pp ^ 2)_(k - 2 * j) *
        ((pp : K⸨X⸩) ^ 2; pp ^ 2)_j)) * Valued.v (∑ j ∈ Finset.range (k / 2 + 1),
          (pp : K⸨X⸩) ^ ((k - 2 * j) * (k - 2 * j + 1) / 2 + j) * Y ^ (k - 2 * j) /
            (((pp : K⸨X⸩) ^ 2; pp ^ 2)_(k - 2 * j) * ((pp : K⸨X⸩) ^ 2; pp ^ 2)_j)) ≤
        exp (-(k : ℤ) + (m : ℤ) ^ 2) := by
    obtain ⟨g, hg⟩ : ∃ g : ℤ, 2 * g ≥ k - (m : ℤ) ^ 2 ∧ 2 * g ≤ k - (m : ℤ) ^ 2 + 1 :=
      ⟨(k - (m : ℤ) ^ 2 + 1) / 2, by omega, by omega⟩
    have hb : Valued.v (∑ j ∈ Finset.range (k / 2 + 1), (pp : K⸨X⸩) ^ ((k - 2 * j) *
        (k - 2 * j + 1) / 2 + j) * Y ^ (k - 2 * j) / (((pp : K⸨X⸩) ^ 2; pp ^ 2)_(k - 2 * j) *
          ((pp : K⸨X⸩) ^ 2; pp ^ 2)_j)) ≤ exp (-g) := by
      refine Valuation.map_sum_le _ fun j hj ↦ ?_
      simp only [Finset.mem_range] at hj
      simp only [map_div₀, map_mul, ve_v_c2, mul_one, div_one]
      rw [v_pp_pow, map_pow]
      have h2 := Nat.div_mul_cancel (Nat.even_mul_succ_self (k - 2 * j)).two_dvd
      have hk : k - 2 * j + 2 * j = k := by omega
      calc _ ≤ exp (-(((k - 2 * j) * (k - 2 * j + 1) / 2 + j : ℕ) : ℤ)) *
            exp (m : ℤ) ^ (k - 2 * j) := by gcongr
        _ ≤ _ := by
          rw [← exp_nsmul, ← exp_add, exp_le_exp, nsmul_eq_mul]
          generalize k - 2 * j = t at h2 hk
          generalize t * (t + 1) / 2 = a at h2
          have h3 : ((a : ℤ)) * 2 = t * (t + 1) := by exact_mod_cast h2
          have h4 : (t : ℤ) + 2 * j = k := by exact_mod_cast hk
          push_cast
          nlinarith [sq_nonneg ((t : ℤ) - m)]
    calc _ ≤ exp (-g) * exp (-g) := mul_le_mul' hb hb
      _ ≤ _ := by rw [← exp_add, exp_le_exp]; omega
  calc _ = Valued.v (ve_P (K := K)) * Valued.v (ve_P (K := K)) * (Valued.v (∑ j ∈
      Finset.range (k / 2 + 1), (pp : K⸨X⸩) ^ ((k - 2 * j) * (k - 2 * j + 1) / 2 + j) *
        Y ^ (k - 2 * j) / (((pp : K⸨X⸩) ^ 2; pp ^ 2)_(k - 2 * j) *
          ((pp : K⸨X⸩) ^ 2; pp ^ 2)_j)) * Valued.v (∑ j ∈ Finset.range (k / 2 + 1),
            (pp : K⸨X⸩) ^ ((k - 2 * j) * (k - 2 * j + 1) / 2 + j) * Y ^ (k - 2 * j) /
              (((pp : K⸨X⸩) ^ 2; pp ^ 2)_(k - 2 * j) * ((pp : K⸨X⸩) ^ 2; pp ^ 2)_j))) :=
      mul_mul_mul_comm _ _ _ _
    _ ≤ _ := by gcongr

/-- (H) converges at every `T` that is not of the form `−p^{−r}`: the formal counterpart of the
meromorphic continuation of `F` in `T`. (Stated for every `T`; at `T = −p^{−r}` the `r`-th term
is `C_r/0 = 0` in Lean.) -/
lemma ve_H_conv (T Y : K⸨X⸩) :
    Summable fun k : ℕ ↦ ve_Cr Y k / (1 + T * pp ^ (k + 1)) := by
  obtain ⟨m, hm⟩ := V113.ve_exists_bound Y
  obtain ⟨t, ht⟩ := V113.ve_exists_bound T
  obtain ⟨c, hc⟩ := V113.ve_exists_bound (ve_P (K := K))
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  refine tendsto_zero_of_valuation_le fun D ↦ ?_
  filter_upwards [eventually_ge_atTop (2 * D.toNat + 2 * c + m ^ 2 + t)] with k hk
  have h1 : Valued.v (1 + T * (pp : K⸨X⸩) ^ (k + 1)) = 1 := by
    refine Valuation.map_one_add_of_lt _ ?_
    rw [map_mul, v_pp_pow]
    calc _ ≤ exp (t : ℤ) * exp (-((k + 1 : ℕ) : ℤ)) := by gcongr
      _ < 1 := by rw [← exp_add, ← exp_zero, exp_lt_exp]; push_cast; omega
  rw [map_div₀, h1, div_one]
  have h2 := ve_v_Cr hm k
  have h3 : Valued.v (ve_Cr Y k) * Valued.v (ve_Cr Y k) ≤ exp (-D) * exp (-D) := by
    refine h2.trans ?_
    calc _ ≤ exp (c : ℤ) * exp (c : ℤ) * exp (-(k : ℤ) + (m : ℤ) ^ 2) := by gcongr
      _ ≤ _ := by
        rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]
        have := Int.self_le_toNat D
        have hk' : ((2 * D.toNat + 2 * c + m ^ 2 + t : ℕ) : ℤ) ≤ k := by exact_mod_cast hk
        push_cast at hk'
        omega
  exact le_of_not_gt fun hcon ↦ absurd h3 (not_le.mpr (mul_lt_mul'' hcon hcon zero_le zero_le))

/-! ### (iii): the entire normalisation `ℋ = (−Tp; p)∞·F` -/

/-- `ℋ(T, Y) = (−Tp; p)∞·F(T, Y)`. -/
noncomputable def ve_HH (T Y : K⸨X⸩) : K⸨X⸩ := (-T * pp; (pp : K⸨X⸩))_∞ * ve_F T Y

lemma ve_E_shift (T : K⸨X⸩) :
    (-T * pp; (pp : K⸨X⸩))_∞ = (1 + T * pp) * (-(pp * T) * pp; (pp : K⸨X⸩))_∞ := by
  rw [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf 1 ve_tn1, qPochhammer_one, pow_one]
  congr 1
  · ring
  · ring_nf

/-- (J): `ℋ(T, Y) = ℋ(T, qY) + pY(1 + Tp)·ℋ(pT, pY)`. -/
lemma ve_J {T : K⸨X⸩} (hT : Valued.v T ≤ 1) (Y : K⸨X⸩) :
    ve_HH T Y = ve_HH T (pp ^ 2 * Y) + pp * Y * (1 + T * pp) * ve_HH (pp * T) (pp * Y) := by
  have e1 := ve_E_shift T
  rw [ve_HH, ve_HH, ve_HH, ve_A hT Y]
  linear_combination (pp * Y * ve_F (pp * T) (pp * Y)) * e1

/-- (K): `ℋ(T, Y) = (−Tp; p)∞·ω₀(Y) − pT·ℋ(T, pY) + p²T(1 + Tp)(1 + Tp²)·ℋ(p²T, pY)`. -/
lemma ve_K {T : K⸨X⸩} (hT : Valued.v T ≤ 1) (Y : K⸨X⸩) :
    ve_HH T Y = (-T * pp; (pp : K⸨X⸩))_∞ * ve_ω Y - pp * T * ve_HH T (pp * Y) +
      pp ^ 2 * T * (1 + T * pp) * (1 + T * pp ^ 2) * ve_HH (pp ^ 2 * T) (pp * Y) := by
  have e := ve_E_shift (pp * T)
  rw [show pp * (pp * T) = (pp : K⸨X⸩) ^ 2 * T by ring] at e
  have e1 := ve_E_shift T
  rw [ve_HH, ve_HH, ve_HH, ve_B hT Y]
  linear_combination (pp ^ 2 * T * ve_F (pp ^ 2 * T) (pp * Y)) * (e1 + (1 + T * pp) * e)

/-- `p^{k(k+1)/2}/(p; p)_k`, the coefficients of `(−Tp; p)∞`. -/
noncomputable def ve_eE (k : ℕ) : K⸨X⸩ := (pp : K⸨X⸩) ^ (k * (k + 1) / 2) / ((pp : K⸨X⸩); pp)_k

lemma ve_v_pp1 (k : ℕ) : Valued.v (((pp : K⸨X⸩); pp)_k) = 1 :=
  valuation_qPochhammer ve_vp ve_vp.le k

lemma ve_pp1_ne (k : ℕ) : (((pp : K⸨X⸩); pp)_k) ≠ 0 := fun h ↦ by
  have := ve_v_pp1 (K := K) k; rw [h, map_zero] at this; exact zero_ne_one this

lemma ve_tri_ch (k : ℕ) : k * (k + 1) / 2 = k.choose 2 + k := by
  have h := V115.ve_two_choose_add k
  have h2 := Nat.div_mul_cancel (Nat.even_mul_succ_self k).two_dvd
  generalize k * (k + 1) / 2 = a at h2 ⊢
  nlinarith

/-- Euler: `(−Tp; p)∞ = Σ_k p^{k(k+1)/2}T^k/(p; p)_k`. -/
lemma ve_hasSum_E (T : K⸨X⸩) : HasSum (fun k ↦ ve_eE k * T ^ k) ((-T * pp; (pp : K⸨X⸩))_∞) := by
  refine (hasSum_qPochhammerInf (-T * pp) ve_tn1).congr_fun fun k ↦ ?_
  rw [qPochhammerInfInner, (isUnit_iff_ne_zero.mpr (ve_pp1_ne (K := K) k)).bInv_eq_inv_unit]
  simp only [IsUnit.unit_spec, Units.val_inv_eq_inv_val]
  rw [ve_eE, ve_tri_ch, pow_add, neg_mul, neg_neg, mul_pow]
  ring

/-- `(Q^{−N}; Q)_b·(Q; Q)_{N−b}·Q^{N(N+1)/2} = (−1)^b Q^{(N−b)(N−b+1)/2}(Q; Q)_N`, with
`N = M + b`, for any `Q ≠ 0`. -/
lemma ve_qneg_gen {Q : K⸨X⸩} (hQ : Q ≠ 0) (b : ℕ) : ∀ M : ℕ, ((Q ^ (-((M + b : ℕ) : ℤ))); Q)_b *
    (Q; Q)_M * Q ^ ((M + b) * (M + b + 1) / 2) =
      (-1) ^ b * Q ^ (M * (M + 1) / 2) * (Q; Q)_(M + b) := by
  induction b with
  | zero => intro M; simp only [pow_zero, one_mul, add_zero, qPochhammer_zero]; ring
  | succ b ih =>
    intro M
    have h := ih (M + 1)
    rw [show M + 1 + b = M + (b + 1) by ring, ve_tri_succ M, qPochhammer_succ' (n := M)] at h
    rw [qPochhammer_succ', show M + (b + 1) = M + b + 1 by ring] at *
    have e : (Q ^ (-((M + b + 1 : ℕ) : ℤ))) * Q ^ b = (Q ^ (M + 1))⁻¹ := by
      rw [← zpow_natCast Q b, ← zpow_add₀ hQ, ← zpow_natCast, ← zpow_neg]; congr 1; push_cast; ring
    rw [e]
    have hM : Q ^ (M + 1) ≠ 0 := pow_ne_zero _ hQ
    have e2 : (1 - (Q ^ (M + 1))⁻¹) = -(Q ^ (M + 1))⁻¹ * (1 - Q * Q ^ M) := by field_simp; ring
    rw [e2]
    have e3 : Q ^ (M * (M + 1) / 2 + (M + 1)) = Q ^ (M * (M + 1) / 2) * Q ^ (M + 1) :=
      pow_add _ _ _
    rw [e3] at h
    field_simp
    linear_combination (-1 : K⸨X⸩) * h

lemma ve_qneg (b M : ℕ) : (((pp : K⸨X⸩) ^ (-((M + b : ℕ) : ℤ))); (pp : K⸨X⸩))_b *
    ((pp : K⸨X⸩); pp)_M * (pp : K⸨X⸩) ^ ((M + b) * (M + b + 1) / 2) =
      (-1) ^ b * (pp : K⸨X⸩) ^ (M * (M + 1) / 2) * ((pp : K⸨X⸩); pp)_(M + b) :=
  ve_qneg_gen pp_ne_zero b M

/-- The Taylor coefficients of `ℋ`:
`h_N(Y) = p^{N(N+1)/2}/(p; p)_N·Σ_{n=0}^{N} (p^{−N}; p)_n(p; q)_n pⁿ·ω₀(Ypⁿ)`. -/
noncomputable def ve_hN (Y : K⸨X⸩) (N : ℕ) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ (N * (N + 1) / 2) / ((pp : K⸨X⸩); pp)_N *
    ∑ n ∈ Finset.range (N + 1), (((pp : K⸨X⸩) ^ (-(N : ℤ))); (pp : K⸨X⸩))_n *
      ((pp : K⸨X⸩); pp ^ 2)_n * (pp : K⸨X⸩) ^ n * ve_ω (Y * pp ^ n)

lemma ve_v_eE (k : ℕ) : Valued.v (ve_eE (K := K) k) ≤ exp (-(k : ℤ)) := by
  rw [ve_eE, map_div₀, ve_v_pp1, div_one, v_pp_pow, exp_le_exp, neg_le_neg_iff, Nat.cast_le]
  exact ve_le_tri k

/-- `ℋ(T, Y) = Σ_N h_N(Y)T^N`. -/
lemma ve_HH_taylor {T : K⸨X⸩} (hT : Valued.v T ≤ 1) (Y : K⸨X⸩) :
    HasSum (fun N ↦ ve_hN Y N * T ^ N) (ve_HH T Y) := by
  obtain ⟨m, hm⟩ := V113.ve_exists_bound Y
  have hs : Summable fun x : ℕ × ℕ ↦ ve_eE x.1 * T ^ x.1 * ve_Ft T Y x.2 :=
    ve_summable_prod' ((m + 1) ^ 2) fun x ↦ by
      rw [map_mul, map_mul, map_pow]
      calc _ ≤ exp (-(x.1 : ℤ)) * 1 ^ x.1 * exp (-(x.2 : ℤ) + ((m : ℤ) + 1) ^ 2) := by
            gcongr
            · exact ve_v_eE x.1
            · exact ve_v_Ft hT hm x.2
        _ = _ := by rw [one_pow, mul_one, ← exp_add]; push_cast; ring_nf
  have h := ve_regroup' 1 one_pos ((ve_hasSum_E T).mul (ve_hasSum_F hT Y) hs)
  refine h.congr_fun fun N ↦ ?_
  simp only [Nat.div_one, one_mul]
  rw [ve_hN, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  simp only [Finset.mem_range] at hb
  obtain ⟨M, hM⟩ : ∃ M, N = M + b := ⟨N - b, by omega⟩
  have hq := ve_qneg (K := K) b M
  rw [← hM, show M = N - b by omega] at hq
  have h1 := ve_pp1_ne (K := K) (N - b)
  have h2 := ve_pp1_ne (K := K) N
  have hT' : T ^ N = T ^ (N - b) * T ^ b := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [ve_eE, ve_Ft, hT', neg_pow]
  have hs2 : ((-1 : K⸨X⸩) ^ b) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  generalize ve_ω (Y * pp ^ b) = w
  generalize (-1 : K⸨X⸩) ^ b = sg at hq hs2 ⊢
  field_simp
  linear_combination ((pp : K⸨X⸩); pp ^ 2)_b * pp ^ b * w * T ^ (N - b) * T ^ b * hq

/-- Lemma P98 (iii): (G), (H) with
`C_r(Y) = (p; q)∞·Σ_{s+2j+1=r} p^{s(s+1)/2+j}Y^s/((q; q)_s(q; q)_j)`, (I), the convergence of
(H) away from `T = −p^{−r}`, and for `ℋ = (−Tp; p)∞·F`: (J), (K) and the Taylor coefficients
`h_N(Y) = p^{N(N+1)/2}/(p; p)_N·Σ_{n=0}^{N} (p^{−N}; p)_n(p; q)_n pⁿ·ω₀(Ypⁿ)`.

Scope: formal, in `K⸨X⸩` with `p = X`; (G), (H), (J), (K) and the Taylor series of `ℋ` at every
`T` with `v(T) ≤ 1`, (I) at every `u` with `v(u) ≤ 1` (for `|u| < |p|^{−1/2}`), every `Y`;
`ve_Cr Y k = C_{k+1}(Y)`. Not included: that `F` is meromorphic with at most simple poles and
that `ℋ` is entire in `T` and `Y` (analytic statements; the formal counterpart proved here is
that (H) converges at every `T`, and `ℋ = Σ h_N T^N` where `F` converges).
[formalises: v117 Lemma P98 (iii, identities and convergence of (H))] -/
theorem lemmaP98_iii (Y : K⸨X⸩) :
    (∀ T : K⸨X⸩, Valued.v T ≤ 1 → HasSum (fun x ↦ ve_P * ve_g T Y x) (ve_F T Y)) ∧
    (∀ T : K⸨X⸩, Valued.v T ≤ 1 →
      HasSum (fun k : ℕ ↦ ve_Cr Y k / (1 + T * pp ^ (k + 1))) (ve_F T Y)) ∧
    (∀ u : K⸨X⸩, Valued.v u ≤ 1 → HasSum (fun k : ℕ ↦ ve_Cr Y k * u ^ k)
      (ve_P * ve_ω (Y * u) / ((pp : K⸨X⸩) * u ^ 2; pp ^ 2)_∞)) ∧
    (∀ T : K⸨X⸩, Summable fun k : ℕ ↦ ve_Cr Y k / (1 + T * pp ^ (k + 1))) ∧
    (∀ T : K⸨X⸩, Valued.v T ≤ 1 →
      ve_HH T Y = ve_HH T (pp ^ 2 * Y) + pp * Y * (1 + T * pp) * ve_HH (pp * T) (pp * Y)) ∧
    (∀ T : K⸨X⸩, Valued.v T ≤ 1 →
      ve_HH T Y = (-T * pp; (pp : K⸨X⸩))_∞ * ve_ω Y - pp * T * ve_HH T (pp * Y) +
        pp ^ 2 * T * (1 + T * pp) * (1 + T * pp ^ 2) * ve_HH (pp ^ 2 * T) (pp * Y)) ∧
    (∀ T : K⸨X⸩, Valued.v T ≤ 1 → HasSum (fun N ↦ ve_hN Y N * T ^ N) (ve_HH T Y)) :=
  ⟨fun _ hT ↦ ve_G hT Y, fun _ hT ↦ ve_H hT Y, fun _ hu ↦ ve_I hu Y, fun T ↦ ve_H_conv T Y,
    fun _ hT ↦ ve_J hT Y, fun _ hT ↦ ve_K hT Y, fun _ hT ↦ ve_HH_taylor hT Y⟩

/-! ### (iv): parity -/

/-- The even part `ω_e(Y)` of `ω₀` in `Y`. -/
noncomputable def ve_ωe (Y : K⸨X⸩) : K⸨X⸩ := ∑' i : ℕ, ve_ωt Y (2 * i)

/-- The odd part `ω_o(Y)` of `ω₀` in `Y`. -/
noncomputable def ve_ωo (Y : K⸨X⸩) : K⸨X⸩ := ∑' i : ℕ, ve_ωt Y (2 * i + 1)

lemma ve_hasSum_ωe (Y : K⸨X⸩) : HasSum (fun i ↦ ve_ωt Y (2 * i)) (ve_ωe Y) :=
  ((ve_hasSum_ω' Y).summable.comp_injective fun _ _ h ↦ by simpa using h).hasSum

lemma ve_hasSum_ωo (Y : K⸨X⸩) : HasSum (fun i ↦ ve_ωt Y (2 * i + 1)) (ve_ωo Y) :=
  ((ve_hasSum_ω' Y).summable.comp_injective fun _ _ h ↦ by simpa using h).hasSum

lemma ve_ω_eo (Y : K⸨X⸩) : ve_ω Y = ve_ωe Y + ve_ωo Y :=
  (ve_hasSum_ω' Y).unique ((ve_hasSum_ωe Y).even_add_odd (ve_hasSum_ωo Y))

lemma ve_ωt_diff (Y : K⸨X⸩) (k : ℕ) :
    ve_ωt Y (k + 1) - ve_ωt (pp ^ 2 * Y) (k + 1) = pp * Y * ve_ωt (pp * Y) k := by
  have hne : (1 : K⸨X⸩) - pp ^ 2 * (pp ^ 2) ^ k ≠ 0 := by
    intro h
    have := v_one_sub (K := K) (k := 2 * k + 2) (by omega)
    rw [show (pp : K⸨X⸩) ^ (2 * k + 2) = pp ^ 2 * (pp ^ 2) ^ k by ring, h, map_zero] at this
    exact zero_ne_one this
  have hc := ve_c2_ne (K := K) k
  rw [ve_ωt, ve_ωt, ve_ωt, ve_tri_succ, qPochhammer_succ', pow_add]
  field_simp
  ring

lemma ve_ωe_rec (Y : K⸨X⸩) : ve_ωe Y = ve_ωe (pp ^ 2 * Y) + pp * Y * ve_ωo (pp * Y) := by
  have hd := (ve_hasSum_ωe Y).sub (ve_hasSum_ωe (pp ^ 2 * Y))
  rw [← hasSum_nat_add_iff' 1] at hd
  simp only [Finset.range_one, Finset.sum_singleton, mul_zero, ve_ωt, pow_zero, mul_one,
    qPochhammer_zero, div_one, sub_self, sub_zero] at hd
  have := hd.unique (((ve_hasSum_ωo (pp * Y)).mul_left (pp * Y)).congr_fun fun i ↦ by
    have e := ve_ωt_diff Y (2 * i + 1)
    simp only [ve_ωt] at e
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, e]; rfl)
  linear_combination this

lemma ve_ωo_rec (Y : K⸨X⸩) : ve_ωo Y = ve_ωo (pp ^ 2 * Y) + pp * Y * ve_ωe (pp * Y) := by
  have hd := (ve_hasSum_ωo Y).sub (ve_hasSum_ωo (pp ^ 2 * Y))
  have := hd.unique (((ve_hasSum_ωe (pp * Y)).mul_left (pp * Y)).congr_fun fun i ↦
    ve_ωt_diff Y (2 * i))
  linear_combination this

/-- `ω₀` with the terms weighted by `χ`: `Σ_s χ(s)·p^{s(s+1)/2}Y^s/(q; q)_s`. -/
noncomputable def ve_ωχ (χ : ℕ → K⸨X⸩) (Y : K⸨X⸩) : K⸨X⸩ := ∑' s : ℕ, χ s * ve_ωt Y s

/-- `F` with `ω₀` replaced by `ω_χ`. -/
noncomputable def ve_Fχ (χ : ℕ → K⸨X⸩) (T Y : K⸨X⸩) : K⸨X⸩ :=
  ∑' n : ℕ, (-T) ^ n * (pp : K⸨X⸩) ^ n * ((pp : K⸨X⸩); pp ^ 2)_n * ve_ωχ χ (Y * pp ^ n)

section Chi

variable {χ : ℕ → K⸨X⸩} (hχ : ∀ s, Valued.v (χ s) ≤ 1)
include hχ

lemma ve_v_χωt {Y : K⸨X⸩} {m : ℕ} (hY : Valued.v Y ≤ exp (m : ℤ)) (s : ℕ) :
    Valued.v (χ s * ve_ωt Y s) ≤ exp (-(s : ℤ) + (m + 1) ^ 2) := by
  rw [map_mul]
  calc _ ≤ 1 * exp (-(s : ℤ) + (m + 1) ^ 2) := mul_le_mul' (hχ s) (ve_v_ωt hY s)
    _ = _ := one_mul _

lemma ve_hasSum_ωχ (Y : K⸨X⸩) : HasSum (fun s ↦ χ s * ve_ωt Y s) (ve_ωχ χ Y) := by
  obtain ⟨m, hm⟩ := V113.ve_exists_bound Y
  exact (LaurentSeries.summable_of_valuation_le _ (ve_v_χωt hχ hm)).hasSum

lemma ve_v_ωχ {Y : K⸨X⸩} {m : ℕ} (hY : Valued.v Y ≤ exp (m : ℤ)) :
    Valued.v (ve_ωχ χ Y) ≤ exp (((m : ℤ) + 1) ^ 2) :=
  LaurentSeries.valuation_le_of_hasSum (ve_hasSum_ωχ hχ Y) _ fun s ↦
    (ve_v_χωt hχ hY s).trans (exp_le_exp.mpr (by have := (Nat.cast_nonneg s : (0 : ℤ) ≤ s); omega))

lemma ve_hasSum_Fχ {T : K⸨X⸩} (hT : Valued.v T ≤ 1) (Y : K⸨X⸩) :
    HasSum (fun n : ℕ ↦ (-T) ^ n * (pp : K⸨X⸩) ^ n * ((pp : K⸨X⸩); pp ^ 2)_n *
      ve_ωχ χ (Y * pp ^ n)) (ve_Fχ χ T Y) := by
  obtain ⟨m, hm⟩ := V113.ve_exists_bound Y
  refine (LaurentSeries.summable_of_valuation_le (((m : ℤ) + 1) ^ 2) fun n ↦ ?_).hasSum
  rw [map_mul, map_mul, map_mul, ve_v_c, mul_one, map_pow, Valuation.map_neg, v_pp_pow,
    exp_add]
  calc _ ≤ 1 ^ n * exp (-(n : ℤ)) * exp (((m : ℤ) + 1) ^ 2) := by
        gcongr; exact ve_v_ωχ hχ (ve_v_Ypn hm n)
    _ = _ := by rw [one_pow, one_mul]

/-- (G) with the weight `χ`. -/
lemma ve_Gχ {T : K⸨X⸩} (hT : Valued.v T ≤ 1) (Y : K⸨X⸩) :
    HasSum (fun x ↦ ve_P * (χ x.1 * ve_g T Y x)) (ve_Fχ χ T Y) := by
  obtain ⟨m, hm⟩ := V113.ve_exists_bound Y
  set g : ℕ × ℕ → K⸨X⸩ := fun x ↦ (-T) ^ x.1 * (pp : K⸨X⸩) ^ x.1 * ((pp : K⸨X⸩); pp ^ 2)_x.1 *
    (χ x.2 * ve_ωt (Y * pp ^ x.1) x.2) with hg
  have hsum : Summable g := ve_summable_prod' ((m + 1) ^ 2) fun x ↦ by
    rw [hg, map_mul, map_mul, map_mul, ve_v_c, mul_one, map_pow, Valuation.map_neg, v_pp_pow]
    calc _ ≤ 1 ^ x.1 * exp (-(x.1 : ℤ)) * exp (-(x.2 : ℤ) + ((m + 1) ^ 2 : ℕ)) := by
          gcongr; exact_mod_cast ve_v_χωt hχ (ve_v_Ypn hm x.1) x.2
      _ = _ := by rw [one_pow, one_mul, ← exp_add]; push_cast; ring_nf
  have h0 := hsum.hasSum.prod_fiberwise fun n ↦ (ve_hasSum_ωχ hχ (Y * pp ^ n)).mul_left
    ((-T) ^ n * (pp : K⸨X⸩) ^ n * ((pp : K⸨X⸩); pp ^ 2)_n)
  have e0 : ∑' x, g x = ve_Fχ χ T Y := h0.unique (ve_hasSum_Fχ hχ hT Y)
  have h1 : HasSum g (ve_Fχ χ T Y) := e0 ▸ hsum.hasSum
  have h2 : HasSum (fun x : ℕ × ℕ ↦ g x.swap) (ve_Fχ χ T Y) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr h1
  have hfib : ∀ s : ℕ, HasSum (fun n : ℕ ↦ g (n, s))
      (χ s * ve_ωt Y s * ve_f (-T * pp ^ (s + 1))) := by
    intro s
    have hz : Valued.v (-T * (pp : K⸨X⸩) ^ (s + 1)) ≤ exp (-1) := by
      rw [map_mul, Valuation.map_neg, v_pp_pow]
      calc _ ≤ 1 * exp (-((s + 1 : ℕ) : ℤ)) := by gcongr
        _ ≤ _ := by rw [one_mul, exp_le_exp]; omega
    refine ((ve_hasSum_f hz).mul_left (χ s * ve_ωt Y s)).congr_fun fun n ↦ ?_
    simp only [hg, ve_ωt]
    ring
  have h3 := h2.prod_fiberwise fun s ↦ hfib s
  have hs2 : Summable fun x ↦ χ x.1 * ve_g T Y x :=
    ve_summable_prod' ((m + 1) ^ 2) fun x ↦ by
      rw [map_mul]
      calc _ ≤ 1 * exp (-((x.1 + x.2 : ℕ) : ℤ) + ((m + 1) ^ 2 : ℕ)) :=
            mul_le_mul' (hχ _) (ve_v_g hT hm x)
        _ = _ := one_mul _
  have h := hs2.hasSum.mul_left (ve_P (K := K))
  have hfib2 : ∀ s : ℕ, HasSum (fun j ↦ ve_P * (χ s * ve_g T Y (s, j)))
      (χ s * ve_ωt Y s * ve_f (-T * pp ^ (s + 1))) := by
    intro s
    have hz : Valued.v (-T * (pp : K⸨X⸩) ^ (s + 1)) ≤ exp (-1) := by
      rw [map_mul, Valuation.map_neg, v_pp_pow]
      calc _ ≤ 1 * exp (-((s + 1 : ℕ) : ℤ)) := by gcongr
        _ ≤ _ := by rw [one_mul, exp_le_exp]; omega
    refine ((lemmaP96_i hz).2.mul_left (χ s * ve_ωt Y s)).congr_fun fun j ↦ ?_
    have e : 1 - -T * (pp : K⸨X⸩) ^ (s + 1) * pp ^ (2 * j) = 1 + T * pp ^ (s + 2 * j + 1) := by
      ring
    rw [ve_g, ve_ωt, e, pow_add]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have e1 := (h.prod_fiberwise hfib2).unique h3
  rw [e1] at h
  exact h

end Chi

/-- The indicator of even `s`. -/
noncomputable def ve_χe (s : ℕ) : K⸨X⸩ := if Even s then 1 else 0

/-- The indicator of odd `s`. -/
noncomputable def ve_χo (s : ℕ) : K⸨X⸩ := if Even s then 0 else 1

lemma ve_v_χe (s : ℕ) : Valued.v (ve_χe (K := K) s) ≤ 1 := by
  unfold ve_χe; split_ifs <;> simp

lemma ve_v_χo (s : ℕ) : Valued.v (ve_χo (K := K) s) ≤ 1 := by
  unfold ve_χo; split_ifs <;> simp

lemma ve_ωχe (Y : K⸨X⸩) : ve_ωχ ve_χe Y = ve_ωe Y := by
  refine (ve_hasSum_ωχ ve_v_χe Y).unique ?_
  have hinj : Function.Injective fun i : ℕ ↦ 2 * i := fun a b h ↦ by simpa using h
  refine (hinj.hasSum_iff fun s hs ↦ ?_).mp ((ve_hasSum_ωe Y).congr_fun fun i ↦ ?_)
  · have : ¬Even s := fun ⟨r, hr⟩ ↦ hs ⟨r, by simp only; omega⟩
    simp [ve_χe, this]
  · simp [ve_χe]

lemma ve_ωχo (Y : K⸨X⸩) : ve_ωχ ve_χo Y = ve_ωo Y := by
  refine (ve_hasSum_ωχ ve_v_χo Y).unique ?_
  have hinj : Function.Injective fun i : ℕ ↦ 2 * i + 1 := fun a b h ↦ by simpa using h
  refine (hinj.hasSum_iff fun s hs ↦ ?_).mp ((ve_hasSum_ωo Y).congr_fun fun i ↦ ?_)
  · have : Even s := by
      rcases Nat.even_or_odd s with h | ⟨r, hr⟩
      · exact h
      · exact absurd ⟨r, by simp only; omega⟩ hs
    simp [ve_χo, this]
  · simp [ve_χo]

/-- `F_e(T, Y) = Σ (−T)ⁿpⁿ(p; q)_n·ω_e(Ypⁿ)`. -/
noncomputable def ve_Fe (T Y : K⸨X⸩) : K⸨X⸩ := ve_Fχ ve_χe T Y

/-- `F_o(T, Y) = Σ (−T)ⁿpⁿ(p; q)_n·ω_o(Ypⁿ)`. -/
noncomputable def ve_Fo (T Y : K⸨X⸩) : K⸨X⸩ := ve_Fχ ve_χo T Y

lemma ve_hasSum_Fe {T : K⸨X⸩} (hT : Valued.v T ≤ 1) (Y : K⸨X⸩) :
    HasSum (fun n : ℕ ↦ (-T) ^ n * (pp : K⸨X⸩) ^ n * ((pp : K⸨X⸩); pp ^ 2)_n *
      ve_ωe (Y * pp ^ n)) (ve_Fe T Y) := by
  have h := ve_hasSum_Fχ ve_v_χe hT Y
  simp only [ve_ωχe] at h
  exact h

lemma ve_hasSum_Fo {T : K⸨X⸩} (hT : Valued.v T ≤ 1) (Y : K⸨X⸩) :
    HasSum (fun n : ℕ ↦ (-T) ^ n * (pp : K⸨X⸩) ^ n * ((pp : K⸨X⸩); pp ^ 2)_n *
      ve_ωo (Y * pp ^ n)) (ve_Fo T Y) := by
  have h := ve_hasSum_Fχ ve_v_χo hT Y
  simp only [ve_ωχo] at h
  exact h

lemma ve_F_eo {T : K⸨X⸩} (hT : Valued.v T ≤ 1) (Y : K⸨X⸩) :
    ve_F T Y = ve_Fe T Y + ve_Fo T Y :=
  (ve_hasSum_F hT Y).unique (((ve_hasSum_Fe hT Y).add (ve_hasSum_Fo hT Y)).congr_fun fun n ↦ by
    rw [ve_Ft, ve_ω_eo]; ring)

/-- The poles of `F_χ` for a weight of constant parity. -/
lemma ve_Hχ {χ : ℕ → K⸨X⸩} (hχ : ∀ s, Valued.v (χ s) ≤ 1)
    (hpar : ∀ k j, 2 * j ≤ k → χ (k - 2 * j) = χ k) {T : K⸨X⸩} (hT : Valued.v T ≤ 1)
    (Y : K⸨X⸩) : HasSum (fun k : ℕ ↦ χ k * (ve_Cr Y k / (1 + T * pp ^ (k + 1))))
      (ve_Fχ χ T Y) := by
  refine (ve_regroup (ve_Gχ hχ hT Y)).congr_fun fun k ↦ ?_
  rw [ve_Cr, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_range] at hj
  rw [ve_g, show k - 2 * j + 2 * j + 1 = k + 1 by omega, hpar k j (by omega)]
  simp only [div_eq_mul_inv, mul_inv]
  ring

lemma ve_χe_par (k j : ℕ) (h : 2 * j ≤ k) : ve_χe (K := K) (k - 2 * j) = ve_χe k := by
  unfold ve_χe
  have : Even (k - 2 * j) ↔ Even k := by
    rw [Nat.even_sub h]; simp
  simp only [this]

lemma ve_χo_par (k j : ℕ) (h : 2 * j ≤ k) : ve_χo (K := K) (k - 2 * j) = ve_χo k := by
  unfold ve_χo
  have : Even (k - 2 * j) ↔ Even k := by
    rw [Nat.even_sub h]; simp
  simp only [this]

/-- `F_e` has its poles only at `T = −p^{−r}` with `r = k + 1` odd. -/
lemma ve_Fe_poles {T : K⸨X⸩} (hT : Valued.v T ≤ 1) (Y : K⸨X⸩) :
    HasSum (fun k : ℕ ↦ ve_χe k * (ve_Cr Y k / (1 + T * pp ^ (k + 1)))) (ve_Fe T Y) :=
  ve_Hχ ve_v_χe ve_χe_par hT Y

/-- `F_o` has its poles only at `T = −p^{−r}` with `r = k + 1` even. -/
lemma ve_Fo_poles {T : K⸨X⸩} (hT : Valued.v T ≤ 1) (Y : K⸨X⸩) :
    HasSum (fun k : ℕ ↦ ve_χo k * (ve_Cr Y k / (1 + T * pp ^ (k + 1)))) (ve_Fo T Y) :=
  ve_Hχ ve_v_χo ve_χo_par hT Y

/-- The parity parts of (A): `F_e(T, Y) = F_e(T, qY) + pY·F_o(pT, pY)`. -/
lemma ve_Ae {T : K⸨X⸩} (hT : Valued.v T ≤ 1) (Y : K⸨X⸩) :
    ve_Fe T Y = ve_Fe T (pp ^ 2 * Y) + pp * Y * ve_Fo (pp * T) (pp * Y) := by
  refine (ve_hasSum_Fe hT Y).unique (((ve_hasSum_Fe hT (pp ^ 2 * Y)).add
    ((ve_hasSum_Fo (T := pp * T) (by simpa using ve_vpT hT 1) (pp * Y)).mul_left
      (pp * Y))).congr_fun fun n ↦ ?_)
  rw [ve_ωe_rec (Y * pp ^ n)]
  rw [show (pp : K⸨X⸩) ^ 2 * (Y * pp ^ n) = pp ^ 2 * Y * pp ^ n by ring,
    show (pp : K⸨X⸩) * (Y * pp ^ n) = pp * Y * pp ^ n by ring]
  ring

/-- The parity parts of (A): `F_o(T, Y) = F_o(T, qY) + pY·F_e(pT, pY)`. -/
lemma ve_Ao {T : K⸨X⸩} (hT : Valued.v T ≤ 1) (Y : K⸨X⸩) :
    ve_Fo T Y = ve_Fo T (pp ^ 2 * Y) + pp * Y * ve_Fe (pp * T) (pp * Y) := by
  refine (ve_hasSum_Fo hT Y).unique (((ve_hasSum_Fo hT (pp ^ 2 * Y)).add
    ((ve_hasSum_Fe (T := pp * T) (by simpa using ve_vpT hT 1) (pp * Y)).mul_left
      (pp * Y))).congr_fun fun n ↦ ?_)
  rw [ve_ωo_rec (Y * pp ^ n)]
  rw [show (pp : K⸨X⸩) ^ 2 * (Y * pp ^ n) = pp ^ 2 * Y * pp ^ n by ring,
    show (pp : K⸨X⸩) * (Y * pp ^ n) = pp * Y * pp ^ n by ring]
  ring

/-- `ℋ_e = (−pT; q)∞·F_e`. -/
noncomputable def ve_He (T Y : K⸨X⸩) : K⸨X⸩ := (-T * pp; (pp : K⸨X⸩) ^ 2)_∞ * ve_Fe T Y

/-- `ℋ_o = (−qT; q)∞·F_o`. -/
noncomputable def ve_Ho (T Y : K⸨X⸩) : K⸨X⸩ := (-T * pp ^ 2; (pp : K⸨X⸩) ^ 2)_∞ * ve_Fo T Y

/-- `ℋ = (−qT; q)∞·ℋ_e + (−pT; q)∞·ℋ_o`. -/
lemma ve_HH_eo {T : K⸨X⸩} (hT : Valued.v T ≤ 1) (Y : K⸨X⸩) :
    ve_HH T Y = (-T * pp ^ 2; (pp : K⸨X⸩) ^ 2)_∞ * ve_He T Y +
      (-T * pp; (pp : K⸨X⸩) ^ 2)_∞ * ve_Ho T Y := by
  have h := qPochhammerInf_eq_mul_sq (-T * pp) ve_tn1
  rw [show -T * pp * pp = -T * (pp : K⸨X⸩) ^ 2 by ring] at h
  rw [ve_HH, ve_He, ve_Ho, ve_F_eo hT, h]
  ring

/-- The system: `ℋ_e(T, Y) = ℋ_e(T, qY) + pY(1 + pT)·ℋ_o(pT, pY)`. -/
lemma ve_He_rec {T : K⸨X⸩} (hT : Valued.v T ≤ 1) (Y : K⸨X⸩) :
    ve_He T Y = ve_He T (pp ^ 2 * Y) + pp * Y * (1 + pp * T) * ve_Ho (pp * T) (pp * Y) := by
  have h := qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (a := -T * pp) 1 ve_tn2
  rw [qPochhammer_one, pow_one, show -T * pp * pp ^ 2 = -(pp * T) * (pp : K⸨X⸩) ^ 2 by ring] at h
  rw [ve_He, ve_He, ve_Ho, ve_Ae hT Y]
  linear_combination (pp * Y * ve_Fo (pp * T) (pp * Y)) * h

/-- The system: `ℋ_o(T, Y) = ℋ_o(T, qY) + pY·ℋ_e(pT, pY)`. -/
lemma ve_Ho_rec {T : K⸨X⸩} (hT : Valued.v T ≤ 1) (Y : K⸨X⸩) :
    ve_Ho T Y = ve_Ho T (pp ^ 2 * Y) + pp * Y * ve_He (pp * T) (pp * Y) := by
  rw [ve_Ho, ve_Ho, ve_He, ve_Ao hT Y, show -(pp * T) * pp = -T * (pp : K⸨X⸩) ^ 2 by ring]
  ring

/-! ### (iv): Taylor coefficients of `ℋ_e`, `ℋ_o` -/

lemma ve_cauchy {a u : ℕ → K⸨X⸩} {T A B : K⸨X⸩} (hT : Valued.v T ≤ 1)
    (ha : ∀ k, Valued.v (a k) ≤ exp (-(k : ℤ))) {c : ℕ}
    (hu : ∀ n, Valued.v (u n) ≤ exp (-(n : ℤ) + (c : ℤ)))
    (hA : HasSum (fun k ↦ a k * T ^ k) A) (hB : HasSum u B) :
    HasSum (fun N ↦ ∑ b ∈ Finset.range (N + 1), a (N - b) * T ^ (N - b) * u b) (A * B) := by
  have hs : Summable fun x : ℕ × ℕ ↦ a x.1 * T ^ x.1 * u x.2 :=
    ve_summable_prod' c fun x ↦ by
      rw [map_mul, map_mul, map_pow]
      calc _ ≤ exp (-(x.1 : ℤ)) * 1 ^ x.1 * exp (-(x.2 : ℤ) + (c : ℤ)) := by
            gcongr
            · exact ha x.1
            · exact hu x.2
        _ = _ := by rw [one_pow, mul_one, ← exp_add]; push_cast; ring_nf
  have h := ve_regroup' 1 one_pos (hA.mul hB hs)
  simpa only [Nat.div_one, one_mul] using h

/-- Euler at the nome `q = p²`: `(−Tp^c; q)∞ = Σ_k p^{ck}q^{k(k−1)/2}T^k/(q; q)_k`. -/
lemma ve_hasSum_Eq (c : ℕ) (T : K⸨X⸩) : HasSum (fun k ↦ (pp : K⸨X⸩) ^ (c * k) *
    ((pp : K⸨X⸩) ^ 2) ^ (k.choose 2) / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_k * T ^ k)
      ((-T * pp ^ c; (pp : K⸨X⸩) ^ 2)_∞) := by
  refine (hasSum_qPochhammerInf (-T * pp ^ c) ve_tn2).congr_fun fun k ↦ ?_
  rw [qPochhammerInfInner, (isUnit_iff_ne_zero.mpr (ve_c2_ne (K := K) k)).bInv_eq_inv_unit]
  simp only [IsUnit.unit_spec, Units.val_inv_eq_inv_val]
  rw [neg_mul, neg_neg, mul_pow, ← pow_mul, mul_comm c k]
  ring

lemma ve_v_Eq (c k : ℕ) : Valued.v ((pp : K⸨X⸩) ^ (c * k) * ((pp : K⸨X⸩) ^ 2) ^ (k.choose 2) /
    ((pp : K⸨X⸩) ^ 2; pp ^ 2)_k) ≤ exp (-((c * k + 2 * k.choose 2 : ℕ) : ℤ)) := by
  rw [map_div₀, ve_v_c2, div_one, ← pow_mul, ← pow_add, v_pp_pow]

lemma ve_choose_le (k : ℕ) : k ≤ 1 * k + 2 * k.choose 2 ∧ k ≤ 2 * k + 2 * k.choose 2 := by
  constructor <;> omega

/-- `e_N(Y) = p^{N²}/(q; q)_N·Σ_{n=0}^{N} (q^{−N}; q)_n(p; q)_n qⁿ·ω_e(Ypⁿ)`. -/
noncomputable def ve_eN (Y : K⸨X⸩) (N : ℕ) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ (N ^ 2) / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_N *
    ∑ n ∈ Finset.range (N + 1), ((((pp : K⸨X⸩) ^ 2) ^ (-(N : ℤ))); (pp : K⸨X⸩) ^ 2)_n *
      ((pp : K⸨X⸩); pp ^ 2)_n * ((pp : K⸨X⸩) ^ 2) ^ n * ve_ωe (Y * pp ^ n)

/-- `o_N(Y) = p^{N(N+1)}/(q; q)_N·Σ_{n=0}^{N} (q^{−N}; q)_n(p; q)_n pⁿ·ω_o(Ypⁿ)`. -/
noncomputable def ve_oN (Y : K⸨X⸩) (N : ℕ) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ (N * (N + 1)) / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_N *
    ∑ n ∈ Finset.range (N + 1), ((((pp : K⸨X⸩) ^ 2) ^ (-(N : ℤ))); (pp : K⸨X⸩) ^ 2)_n *
      ((pp : K⸨X⸩); pp ^ 2)_n * (pp : K⸨X⸩) ^ n * ve_ωo (Y * pp ^ n)

lemma ve_v_ωe' {Y : K⸨X⸩} {m : ℕ} (hY : Valued.v Y ≤ exp (m : ℤ)) :
    Valued.v (ve_ωe Y) ≤ exp (((m : ℤ) + 1) ^ 2) := by
  rw [← ve_ωχe]; exact ve_v_ωχ ve_v_χe hY

lemma ve_v_ωo' {Y : K⸨X⸩} {m : ℕ} (hY : Valued.v Y ≤ exp (m : ℤ)) :
    Valued.v (ve_ωo Y) ≤ exp (((m : ℤ) + 1) ^ 2) := by
  rw [← ve_ωχo]; exact ve_v_ωχ ve_v_χo hY

lemma ve_v_Fw {T Y : K⸨X⸩} (hT : Valued.v T ≤ 1) {m : ℕ} (hY : Valued.v Y ≤ exp (m : ℤ))
    {w : K⸨X⸩ → K⸨X⸩}
    (hw : ∀ Z, Valued.v Z ≤ exp (m : ℤ) → Valued.v (w Z) ≤ exp (((m : ℤ) + 1) ^ 2))
    (n : ℕ) : Valued.v ((-T) ^ n * (pp : K⸨X⸩) ^ n * ((pp : K⸨X⸩); pp ^ 2)_n * w (Y * pp ^ n)) ≤
      exp (-(n : ℤ) + (((m + 1) ^ 2 : ℕ) : ℤ)) := by
  rw [map_mul, map_mul, map_mul, ve_v_c, mul_one, map_pow, Valuation.map_neg, v_pp_pow]
  calc _ ≤ 1 ^ n * exp (-(n : ℤ)) * exp (((m : ℤ) + 1) ^ 2) := by
        gcongr; exact hw _ (ve_v_Ypn hY n)
    _ = _ := by rw [one_pow, one_mul, ← exp_add]; push_cast; rfl

lemma ve_half (N : ℕ) : 2 * (N * (N + 1) / 2) = N * (N + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self N).two_dvd

/-- `ℋ_e(T, Y) = Σ_N e_N(Y)T^N`. -/
lemma ve_He_taylor {T : K⸨X⸩} (hT : Valued.v T ≤ 1) (Y : K⸨X⸩) :
    HasSum (fun N ↦ ve_eN Y N * T ^ N) (ve_He T Y) := by
  obtain ⟨m, hm⟩ := V113.ve_exists_bound Y
  have hA := ve_hasSum_Eq 1 T
  simp only [pow_one] at hA
  have h := ve_cauchy hT (fun k ↦ (ve_v_Eq 1 k).trans (exp_le_exp.mpr (by
    have := (ve_choose_le k).1; omega))) (ve_v_Fw hT hm (fun _ h ↦ ve_v_ωe' h)) hA
    (ve_hasSum_Fe hT Y)
  refine h.congr_fun fun N ↦ ?_
  rw [ve_eN, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  simp only [Finset.mem_range] at hb
  obtain ⟨M, hM⟩ : ∃ M, N = M + b := ⟨N - b, by omega⟩
  have hq := ve_qneg_gen (pow_ne_zero 2 (pp_ne_zero (K := K))) b M
  rw [← hM, show M = N - b by omega] at hq
  have h1 := ve_c2_ne (K := K) (N - b)
  have h2 := ve_c2_ne (K := K) N
  have hT' : T ^ N = T ^ (N - b) * T ^ b := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hexp : (pp : K⸨X⸩) ^ (1 * (N - b)) * ((pp : K⸨X⸩) ^ 2) ^ ((N - b).choose 2) *
      ((pp : K⸨X⸩) ^ 2) ^ (N * (N + 1) / 2) * pp ^ b =
        pp ^ (N ^ 2) * ((pp : K⸨X⸩) ^ 2) ^ b * ((pp : K⸨X⸩) ^ 2) ^ ((N - b) * (N - b + 1) / 2) := by
    simp only [← pow_mul, ← pow_add]
    congr 1
    have e1 := V115.ve_two_choose_add (N - b)
    have e2 := ve_half N
    have e3 := ve_half (N - b)
    have e4 : N - b + b = N := by omega
    generalize N - b = M' at e1 e3 e4 ⊢
    generalize (M').choose 2 = C at e1 ⊢
    generalize N * (N + 1) / 2 = A at e2 ⊢
    generalize M' * (M' + 1) / 2 = B at e3 ⊢
    subst e4
    nlinarith
  rw [hT', neg_pow]
  have hs2 : ((-1 : K⸨X⸩) ^ b) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  generalize ve_ωe (Y * pp ^ b) = w
  generalize (-1 : K⸨X⸩) ^ b = sg at hq hs2 ⊢
  field_simp
  refine mul_right_cancel₀ (pow_ne_zero (N * (N + 1) / 2) (pow_ne_zero 2 (pp_ne_zero (K := K))))
    ?_
  linear_combination (pp : K⸨X⸩) ^ (N ^ 2) * pp ^ (b * 2) * ((pp : K⸨X⸩); pp ^ 2)_b * w *
      T ^ b * T ^ (N - b) * hq -
    ((pp : K⸨X⸩); pp ^ 2)_b * w * T ^ b * T ^ (N - b) * sg * ((pp : K⸨X⸩) ^ 2; pp ^ 2)_N * hexp

/-- `ℋ_o(T, Y) = Σ_N o_N(Y)T^N`. -/
lemma ve_Ho_taylor {T : K⸨X⸩} (hT : Valued.v T ≤ 1) (Y : K⸨X⸩) :
    HasSum (fun N ↦ ve_oN Y N * T ^ N) (ve_Ho T Y) := by
  obtain ⟨m, hm⟩ := V113.ve_exists_bound Y
  have h := ve_cauchy hT (fun k ↦ (ve_v_Eq 2 k).trans (exp_le_exp.mpr (by
    have := (ve_choose_le k).2; omega))) (ve_v_Fw hT hm (fun _ h ↦ ve_v_ωo' h))
    (ve_hasSum_Eq 2 T) (ve_hasSum_Fo hT Y)
  refine h.congr_fun fun N ↦ ?_
  rw [ve_oN, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  simp only [Finset.mem_range] at hb
  obtain ⟨M, hM⟩ : ∃ M, N = M + b := ⟨N - b, by omega⟩
  have hq := ve_qneg_gen (pow_ne_zero 2 (pp_ne_zero (K := K))) b M
  rw [← hM, show M = N - b by omega] at hq
  have h1 := ve_c2_ne (K := K) (N - b)
  have h2 := ve_c2_ne (K := K) N
  have hT' : T ^ N = T ^ (N - b) * T ^ b := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hexp : (pp : K⸨X⸩) ^ (2 * (N - b)) * ((pp : K⸨X⸩) ^ 2) ^ ((N - b).choose 2) *
      ((pp : K⸨X⸩) ^ 2) ^ (N * (N + 1) / 2) =
        pp ^ (N * (N + 1)) * ((pp : K⸨X⸩) ^ 2) ^ ((N - b) * (N - b + 1) / 2) := by
    simp only [← pow_mul, ← pow_add]
    congr 1
    have e1 := V115.ve_two_choose_add (N - b)
    have e2 := ve_half N
    have e3 := ve_half (N - b)
    have e4 : N - b + b = N := by omega
    generalize N - b = M' at e1 e3 e4 ⊢
    generalize (M').choose 2 = C at e1 ⊢
    generalize N * (N + 1) / 2 = A at e2 ⊢
    generalize M' * (M' + 1) / 2 = B at e3 ⊢
    subst e4
    nlinarith
  rw [hT', neg_pow]
  generalize ve_ωo (Y * pp ^ b) = w
  generalize (-1 : K⸨X⸩) ^ b = sg at hq ⊢
  field_simp
  refine mul_right_cancel₀ (pow_ne_zero (N * (N + 1) / 2) (pow_ne_zero 2 (pp_ne_zero (K := K))))
    ?_
  linear_combination (pp : K⸨X⸩) ^ N * pp ^ (N ^ 2) * pp ^ b * ((pp : K⸨X⸩); pp ^ 2)_b * w *
      T ^ b * T ^ (N - b) * hq -
    (pp : K⸨X⸩) ^ b * ((pp : K⸨X⸩); pp ^ 2)_b * w * T ^ b * T ^ (N - b) * sg *
      ((pp : K⸨X⸩) ^ 2; pp ^ 2)_N * hexp

/-- Taylor coefficients in `T` are unique: if `Σ a_N T^N` and `Σ b_N T^N` have the same sum at
every `T` with `v(T) ≤ 1`, then `a = b`. -/
lemma ve_coeff_eq {a b : ℕ → K⸨X⸩} {F : K⸨X⸩ → K⸨X⸩}
    (ha : ∀ T : K⸨X⸩, Valued.v T ≤ 1 → HasSum (fun N ↦ a N * T ^ N) (F T))
    (hb : ∀ T : K⸨X⸩, Valued.v T ≤ 1 → HasSum (fun N ↦ b N * T ^ N) (F T)) : a = b := by
  set g := fun N ↦ a N - b N with hg
  have h : ∀ T : K⸨X⸩, Valued.v T ≤ 1 → HasSum (fun N ↦ g N * T ^ N) 0 := fun T hT ↦ by
    have := (ha T hT).sub (hb T hT)
    rw [sub_self] at this
    exact this.congr_fun fun N ↦ by simp only [hg]; ring
  -- a uniform bound `v(g_N) ≤ e^M`
  have ht : Tendsto g atTop (nhds 0) := by
    have := (h 1 (by simp)).summable.tendsto_atTop_zero
    simpa using this
  obtain ⟨L, hL⟩ := eventually_atTop.mp
    (ht ((Valued.isOpen_integer K⸨X⸩).mem_nhds (by simp)))
  choose m hm using fun N ↦ V113.ve_exists_bound (g N)
  set M := ∑ N ∈ Finset.range L, m N with hM
  have hbd : ∀ N, Valued.v (g N) ≤ exp (M : ℤ) := fun N ↦ by
    by_cases hN : N < L
    · refine (hm N).trans (exp_le_exp.mpr ?_)
      exact_mod_cast Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hN)
    · have h1 : Valued.v (g N) ≤ 1 := (Valuation.mem_integer_iff _ _).mp (hL N (by omega))
      refine h1.trans ?_
      rw [← exp_zero, exp_le_exp]; positivity
  -- the first nonzero coefficient
  classical
  by_contra hne
  have hex : ∃ N, g N ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hne (funext fun N ↦ sub_eq_zero.mp (h0 N))
  set N0 := Nat.find hex
  have hN0 : g N0 ≠ 0 := Nat.find_spec hex
  have hlt : ∀ N < N0, g N = 0 := fun N hN ↦ by
    exact not_not.mp (Nat.find_min hex hN)
  set z := WithZero.log (Valued.v (g N0))
  have hz : Valued.v (g N0) = exp z := (exp_log ((Valuation.ne_zero_iff _).mpr hN0)).symm
  set k := (M - z + 1).toNat
  have hk : (M : ℤ) - z + 1 ≤ k := Int.self_le_toNat _
  have hT : Valued.v ((pp : K⸨X⸩) ^ k) ≤ 1 := by
    rw [v_pp_pow, ← exp_zero, exp_le_exp]; omega
  have h2 := h _ hT
  rw [← hasSum_nat_add_iff' N0] at h2
  have hs0 : ∑ i ∈ Finset.range N0, g i * ((pp : K⸨X⸩) ^ k) ^ i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [hlt i (Finset.mem_range.mp hi), zero_mul]
  rw [hs0, sub_zero, ← hasSum_nat_add_iff' 1] at h2
  simp only [Finset.range_one, Finset.sum_singleton, zero_add] at h2
  have h3 := LaurentSeries.valuation_le_of_hasSum h2.neg (M - k * (N0 + 1)) fun N ↦ by
    rw [Valuation.map_neg, map_mul, ← pow_mul, v_pp_pow]
    calc _ ≤ exp (M : ℤ) * exp (-((k * (N + 1 + N0) : ℕ) : ℤ)) := by gcongr; exact hbd _
      _ ≤ _ := by
        rw [← exp_add, exp_le_exp]; push_cast
        nlinarith [(Nat.cast_nonneg k : (0 : ℤ) ≤ k), (Nat.cast_nonneg N : (0 : ℤ) ≤ N)]
  rw [zero_sub, neg_neg, map_mul, ← pow_mul, v_pp_pow, hz, ← exp_add,
    exp_le_exp] at h3
  push_cast at h3
  nlinarith [(Nat.cast_nonneg k : (0 : ℤ) ≤ k)]

/-- `o_{N−1}`, with `o_{−1} = 0`. -/
noncomputable def ve_oprev (Y : K⸨X⸩) : ℕ → K⸨X⸩
  | 0 => 0
  | n + 1 => ve_oN Y n

lemma ve_vpT1 {T : K⸨X⸩} (hT : Valued.v T ≤ 1) : Valued.v (pp * T) ≤ 1 := by
  simpa using ve_vpT hT 1

/-- `o_N(Y) − o_N(qY) = p^{N+1}Y·e_N(pY)`. -/
lemma ve_oN_rel (Y : K⸨X⸩) (N : ℕ) :
    ve_oN Y N - ve_oN (pp ^ 2 * Y) N = pp ^ (N + 1) * Y * ve_eN (pp * Y) N := by
  have := congrFun (ve_coeff_eq (F := fun T ↦ ve_Ho T Y - ve_Ho T (pp ^ 2 * Y))
    (a := fun N ↦ ve_oN Y N - ve_oN (pp ^ 2 * Y) N)
    (b := fun N ↦ pp ^ (N + 1) * Y * ve_eN (pp * Y) N)
    (fun T hT ↦ ((ve_Ho_taylor hT Y).sub (ve_Ho_taylor hT (pp ^ 2 * Y))).congr_fun
      fun N ↦ by ring)
    (fun T hT ↦ by
      rw [ve_Ho_rec hT Y, add_sub_cancel_left]
      exact ((ve_He_taylor (ve_vpT1 hT) (pp * Y)).mul_left (pp * Y)).congr_fun
        fun N ↦ by ring)) N
  exact this

/-- `e_N(Y) − e_N(qY) = p^{N+1}Y·[o_N(pY) + o_{N−1}(pY)]`, with `o_{−1} = 0`. -/
lemma ve_eN_rel (Y : K⸨X⸩) (N : ℕ) :
    ve_eN Y N - ve_eN (pp ^ 2 * Y) N =
      pp ^ (N + 1) * Y * (ve_oN (pp * Y) N + ve_oprev (pp * Y) N) := by
  have := congrFun (ve_coeff_eq (F := fun T ↦ ve_He T Y - ve_He T (pp ^ 2 * Y))
    (a := fun N ↦ ve_eN Y N - ve_eN (pp ^ 2 * Y) N)
    (b := fun N ↦ pp ^ (N + 1) * Y * (ve_oN (pp * Y) N + ve_oprev (pp * Y) N))
    (fun T hT ↦ ((ve_He_taylor hT Y).sub (ve_He_taylor hT (pp ^ 2 * Y))).congr_fun
      fun N ↦ by ring)
    (fun T hT ↦ by
      rw [ve_He_rec hT Y, add_sub_cancel_left]
      have h1 := ve_Ho_taylor (ve_vpT1 hT) (pp * Y)
      have h2 : HasSum (fun N ↦ pp ^ (N + 1) * Y * ve_oprev (pp * Y) N * T ^ N)
          (pp * Y * (pp * T) * ve_Ho (pp * T) (pp * Y)) := by
        rw [← hasSum_nat_add_iff' 1]
        simp only [Finset.range_one, Finset.sum_singleton, ve_oprev, mul_zero, zero_mul,
          sub_zero]
        exact (h1.mul_left (pp * Y * (pp * T))).congr_fun fun N ↦ by ring
      have h3 := ((h1.mul_left (pp * Y)).add h2).congr_fun (g := fun N ↦ pp ^ (N + 1) * Y *
        (ve_oN (pp * Y) N + ve_oprev (pp * Y) N) * T ^ N) fun N ↦ by ring
      convert h3 using 1
      ring)) N
  exact this

/-- Lemma P98 (iv): with `ω_e`, `ω_o` the even and odd parts of `ω₀` in `Y` and `F_e`, `F_o` the
sums of (i) with `ω_e`, `ω_o`: `F = F_e + F_o`; `F_e = Σ_k χ_e(k)·C_{k+1}/(1 + Tp^{k+1})` and
`F_o = Σ_k χ_o(k)·C_{k+1}/(1 + Tp^{k+1})` (so `F_e` has only the terms `1/(1 + Tp^r)` with `r`
odd and `F_o` only those with `r` even); for `ℋ_e = (−pT; q)∞F_e`, `ℋ_o = (−qT; q)∞F_o`:
`ℋ = (−qT; q)∞ℋ_e + (−pT; q)∞ℋ_o`, the system of two equations, the Taylor coefficients
`e_N`, `o_N`, and `e_N(Y) − e_N(qY) = p^{N+1}Y·[o_N(pY) + o_{N−1}(pY)]`,
`o_N(Y) − o_N(qY) = p^{N+1}Y·e_N(pY)`.

Scope: formal, in `K⸨X⸩` with `p = X`; identities at every `T` with `v(T) ≤ 1`, every `Y`;
`ve_χe`, `ve_χo` are the indicators of even and odd `k` (`r = k + 1`); `o_{−1} = 0`
(`ve_oprev`). Not included: that `ℋ_e`, `ℋ_o` are entire and that the poles of `F_e`, `F_o`
are actual poles (analytic statements); the formal counterpart is the pole expansion above.
[formalises: v117 Lemma P98 (iv, identities and pole expansions)] -/
theorem lemmaP98_iv (Y : K⸨X⸩) :
    (∀ T : K⸨X⸩, Valued.v T ≤ 1 → ve_F T Y = ve_Fe T Y + ve_Fo T Y) ∧
    (∀ T : K⸨X⸩, Valued.v T ≤ 1 →
      HasSum (fun k : ℕ ↦ ve_χe k * (ve_Cr Y k / (1 + T * pp ^ (k + 1)))) (ve_Fe T Y)) ∧
    (∀ T : K⸨X⸩, Valued.v T ≤ 1 →
      HasSum (fun k : ℕ ↦ ve_χo k * (ve_Cr Y k / (1 + T * pp ^ (k + 1)))) (ve_Fo T Y)) ∧
    (∀ T : K⸨X⸩, Valued.v T ≤ 1 → ve_HH T Y = (-T * pp ^ 2; (pp : K⸨X⸩) ^ 2)_∞ * ve_He T Y +
      (-T * pp; (pp : K⸨X⸩) ^ 2)_∞ * ve_Ho T Y) ∧
    (∀ T : K⸨X⸩, Valued.v T ≤ 1 →
      ve_He T Y = ve_He T (pp ^ 2 * Y) + pp * Y * (1 + pp * T) * ve_Ho (pp * T) (pp * Y)) ∧
    (∀ T : K⸨X⸩, Valued.v T ≤ 1 →
      ve_Ho T Y = ve_Ho T (pp ^ 2 * Y) + pp * Y * ve_He (pp * T) (pp * Y)) ∧
    (∀ T : K⸨X⸩, Valued.v T ≤ 1 → HasSum (fun N ↦ ve_eN Y N * T ^ N) (ve_He T Y)) ∧
    (∀ T : K⸨X⸩, Valued.v T ≤ 1 → HasSum (fun N ↦ ve_oN Y N * T ^ N) (ve_Ho T Y)) ∧
    (∀ N : ℕ, ve_eN Y N - ve_eN (pp ^ 2 * Y) N =
      pp ^ (N + 1) * Y * (ve_oN (pp * Y) N + ve_oprev (pp * Y) N)) ∧
    (∀ N : ℕ, ve_oN Y N - ve_oN (pp ^ 2 * Y) N = pp ^ (N + 1) * Y * ve_eN (pp * Y) N) :=
  ⟨fun _ hT ↦ ve_F_eo hT Y, fun _ hT ↦ ve_Fe_poles hT Y, fun _ hT ↦ ve_Fo_poles hT Y,
    fun _ hT ↦ ve_HH_eo hT Y, fun _ hT ↦ ve_He_rec hT Y, fun _ hT ↦ ve_Ho_rec hT Y,
    fun _ hT ↦ ve_He_taylor hT Y, fun _ hT ↦ ve_Ho_taylor hT Y, ve_eN_rel Y, ve_oN_rel Y⟩

/-- Lemma P98: parts (i)–(iv) (see `lemmaP98_i` … `lemmaP98_iv`).

Scope: as in the parts; formal, in `K⸨X⸩` with `p = X`. Not included: meromorphy of `F` in
`T`, and that `ℋ`, `ℋ_e`, `ℋ_o` are entire (analytic statements); their formal counterparts
(convergence of (H) at every `T`, the pole expansions of `F_e`, `F_o`, and the Taylor series of
`ℋ`, `ℋ_e`, `ℋ_o`) are included.
[formalises: v117 Lemma P98 (formal identities)] -/
theorem lemmaP98 :
    (∀ T : K⸨X⸩, Valued.v T ≤ 1 → ∀ Y : K⸨X⸩,
      HasSum (ve_Ft T Y) (ve_F T Y) ∧
      HasSum (fun s : ℕ ↦ ve_ωt Y s * ve_f (-T * pp ^ (s + 1))) (ve_F T Y) ∧
      (∀ ε : K⸨X⸩, ε = 1 ∨ ε = -1 → ve_G' ε = -ε * (1 - pp) * ve_F ε pp) ∧
      ve_F T Y = ve_F T (pp ^ 2 * Y) + pp * Y * ve_F (pp * T) (pp * Y) ∧
      ve_F T Y = ve_ω Y - pp * T * ve_F T (pp * Y) + pp ^ 2 * T * ve_F (pp ^ 2 * T) (pp * Y) ∧
      ∀ C : K⸨X⸩ → PowerSeries K⸨X⸩, (∀ Y, C Y = PowerSeries.C (ve_ω Y) -
        PowerSeries.C (pp : K⸨X⸩) * PowerSeries.X * C (pp * Y) +
          PowerSeries.C ((pp : K⸨X⸩) ^ 2) * PowerSeries.X *
            PowerSeries.rescale ((pp : K⸨X⸩) ^ 2) (C (pp * Y))) →
        ∀ n Y, PowerSeries.coeff n (C Y) =
          (-1) ^ n * (pp : K⸨X⸩) ^ n * ((pp : K⸨X⸩); pp ^ 2)_n * ve_ω (pp ^ n * Y)) ∧
    (∀ T : K⸨X⸩, Valued.v T ≤ 1 →
      (∀ m : ℤ, ve_F T ((pp : K⸨X⸩) ^ m) = ve_F T ((pp : K⸨X⸩) ^ (m + 2)) +
        pp ^ (m + 1) * ve_F (pp * T) ((pp : K⸨X⸩) ^ (m + 1))) ∧
      ve_Fm 0 T = ve_Om 0 - pp * T * ve_Fm 1 T + pp ^ 2 * T * ve_Fm 1 (pp ^ 2 * T) ∧
      ve_Fm 1 T = ve_Om 1 - pp * T * ve_Fm 0 T + pp ^ 2 * T * ve_Fm 1 (pp * T) +
        pp ^ 2 * T * ve_Fm 0 (pp ^ 2 * T) - pp ^ 3 * T * ve_Fm 1 (pp ^ 3 * T) ∧
      (1 - pp ^ 2 * T ^ 2) * ve_Fm 1 T - pp ^ 2 * T * ve_Fm 1 (pp * T) +
        pp ^ 3 * (1 + pp ^ 2) * T ^ 2 * ve_Fm 1 (pp ^ 2 * T) + pp ^ 3 * T * ve_Fm 1 (pp ^ 3 * T) -
          pp ^ 6 * T ^ 2 * ve_Fm 1 (pp ^ 4 * T) = ve_Om 1 + (pp ^ 2 - pp) * T * ve_Om 0 ∧
      (∀ k, ve_Om (K := K) k = ve_Om 1 * ve_seq 0 1 k + ve_Om 0 * ve_seq 1 0 k) ∧
      HasSum (fun n : ℕ ↦ PowerSeries.coeff n (ve_S ve_Om) * T ^ n) (ve_Fm 1 T) ∧
      ve_S ve_Om = PowerSeries.C (ve_Om (K := K) 1) * ve_S (ve_seq 0 1) +
        PowerSeries.C (ve_Om 0) * ve_S (ve_seq 1 0) ∧
      ve_L (ve_S ve_Om) = PowerSeries.C (ve_Om (K := K) 1) +
        PowerSeries.C ((pp : K⸨X⸩) ^ 2 - pp) * PowerSeries.X * PowerSeries.C (ve_Om 0) ∧
      ve_L (ve_S (ve_seq (K := K) 0 1)) = 1 ∧
      ve_L (ve_S (ve_seq (K := K) 1 0)) = PowerSeries.C ((pp : K⸨X⸩) ^ 2 - pp) * PowerSeries.X) ∧
    (∀ Y : K⸨X⸩,
      (∀ T : K⸨X⸩, Valued.v T ≤ 1 → HasSum (fun x ↦ ve_P * ve_g T Y x) (ve_F T Y)) ∧
      (∀ T : K⸨X⸩, Valued.v T ≤ 1 →
        HasSum (fun k : ℕ ↦ ve_Cr Y k / (1 + T * pp ^ (k + 1))) (ve_F T Y)) ∧
      (∀ u : K⸨X⸩, Valued.v u ≤ 1 → HasSum (fun k : ℕ ↦ ve_Cr Y k * u ^ k)
        (ve_P * ve_ω (Y * u) / ((pp : K⸨X⸩) * u ^ 2; pp ^ 2)_∞)) ∧
      (∀ T : K⸨X⸩, Summable fun k : ℕ ↦ ve_Cr Y k / (1 + T * pp ^ (k + 1))) ∧
      (∀ T : K⸨X⸩, Valued.v T ≤ 1 →
        ve_HH T Y = ve_HH T (pp ^ 2 * Y) + pp * Y * (1 + T * pp) * ve_HH (pp * T) (pp * Y)) ∧
      (∀ T : K⸨X⸩, Valued.v T ≤ 1 →
        ve_HH T Y = (-T * pp; (pp : K⸨X⸩))_∞ * ve_ω Y - pp * T * ve_HH T (pp * Y) +
          pp ^ 2 * T * (1 + T * pp) * (1 + T * pp ^ 2) * ve_HH (pp ^ 2 * T) (pp * Y)) ∧
      (∀ T : K⸨X⸩, Valued.v T ≤ 1 → HasSum (fun N ↦ ve_hN Y N * T ^ N) (ve_HH T Y))) ∧
    (∀ Y : K⸨X⸩,
      (∀ T : K⸨X⸩, Valued.v T ≤ 1 → ve_F T Y = ve_Fe T Y + ve_Fo T Y) ∧
      (∀ T : K⸨X⸩, Valued.v T ≤ 1 →
        HasSum (fun k : ℕ ↦ ve_χe k * (ve_Cr Y k / (1 + T * pp ^ (k + 1)))) (ve_Fe T Y)) ∧
      (∀ T : K⸨X⸩, Valued.v T ≤ 1 →
        HasSum (fun k : ℕ ↦ ve_χo k * (ve_Cr Y k / (1 + T * pp ^ (k + 1)))) (ve_Fo T Y)) ∧
      (∀ T : K⸨X⸩, Valued.v T ≤ 1 → ve_HH T Y = (-T * pp ^ 2; (pp : K⸨X⸩) ^ 2)_∞ * ve_He T Y +
        (-T * pp; (pp : K⸨X⸩) ^ 2)_∞ * ve_Ho T Y) ∧
      (∀ T : K⸨X⸩, Valued.v T ≤ 1 →
        ve_He T Y = ve_He T (pp ^ 2 * Y) + pp * Y * (1 + pp * T) * ve_Ho (pp * T) (pp * Y)) ∧
      (∀ T : K⸨X⸩, Valued.v T ≤ 1 →
        ve_Ho T Y = ve_Ho T (pp ^ 2 * Y) + pp * Y * ve_He (pp * T) (pp * Y)) ∧
      (∀ T : K⸨X⸩, Valued.v T ≤ 1 → HasSum (fun N ↦ ve_eN Y N * T ^ N) (ve_He T Y)) ∧
      (∀ T : K⸨X⸩, Valued.v T ≤ 1 → HasSum (fun N ↦ ve_oN Y N * T ^ N) (ve_Ho T Y)) ∧
      (∀ N : ℕ, ve_eN Y N - ve_eN (pp ^ 2 * Y) N =
        pp ^ (N + 1) * Y * (ve_oN (pp * Y) N + ve_oprev (pp * Y) N)) ∧
      (∀ N : ℕ, ve_oN Y N - ve_oN (pp ^ 2 * Y) N = pp ^ (N + 1) * Y * ve_eN (pp * Y) N)) :=
  ⟨fun _ hT Y ↦ lemmaP98_i hT Y, fun _ hT ↦ lemmaP98_ii hT, lemmaP98_iii, lemmaP98_iv⟩

end MockTheta.V117
