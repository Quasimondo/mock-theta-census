module

public import MockTheta.N77R11CA
public import MockTheta.N77R11CB
public import MockTheta.N77R11CC
public import MockTheta.N77R11CD
public import MockTheta.N77R11CE
public import MockTheta.N77R11CF
public import MockTheta.N77R11CG
public import MockTheta.N77R11CH
import Mathlib.Tactic

/-!
# `C_{h,k,ε} ≠ 0` at all odd cusps with `k ≤ 45`

`A₀(h, k) ≠ 0` for odd `k`, `gcd(h, k) = 1` (each factor `1 − ζ^{2b}u₀`, `1 − ζ^{2b}` is nonzero),
and `A_ε(h, k) ≠ 0` for `3 ≤ k ≤ 45` by the ball certificates `N77R11C*` (all `0 < h < k`
coprime to `k`, `ε = ±1`); `k = 1` is `n77_r10_C_one_ne`. Hence `C_{h,k,ε} ≠ 0` at all 423 odd
cusps `1 ≤ k ≤ 45` (`n77_r11_C_ne`), the certified clause of v281 Theorem 322 (2).
-/

open Complex Finset QSeries.Modular
open scoped Real

@[expose] public section

noncomputable section

namespace MockTheta.N77

/-- `A_ε(h, k) ≠ 0` for natural `h < k` coprime to odd `k`, `3 ≤ k ≤ 45`. -/
lemma n77_r11_Aeps_ne_nat {k h : ℕ} (hk : Odd k) (hk3 : 3 ≤ k) (hk45 : k ≤ 45) (hh : h < k)
    (hc : Nat.Coprime h k) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) : n77_r10_Aeps ε h k ≠ 0 := by
  interval_cases k
  all_goals first
    | (exfalso; revert hk; decide)
    | skip
  · exact n77_r11_Aeps_ne hk hk3 n77_r11_ok_3.1 (n77_r11_ok_3.2 h hh hc) hε
  · exact n77_r11_Aeps_ne hk hk3 n77_r11_ok_5.1 (n77_r11_ok_5.2 h hh hc) hε
  · exact n77_r11_Aeps_ne hk hk3 n77_r11_ok_7.1 (n77_r11_ok_7.2 h hh hc) hε
  · exact n77_r11_Aeps_ne hk hk3 n77_r11_ok_9.1 (n77_r11_ok_9.2 h hh hc) hε
  · exact n77_r11_Aeps_ne hk hk3 n77_r11_ok_11.1 (n77_r11_ok_11.2 h hh hc) hε
  · exact n77_r11_Aeps_ne hk hk3 n77_r11_ok_13.1 (n77_r11_ok_13.2 h hh hc) hε
  · exact n77_r11_Aeps_ne hk hk3 n77_r11_ok_15.1 (n77_r11_ok_15.2 h hh hc) hε
  · exact n77_r11_Aeps_ne hk hk3 n77_r11_ok_17.1 (n77_r11_ok_17.2 h hh hc) hε
  · exact n77_r11_Aeps_ne hk hk3 n77_r11_ok_19.1 (n77_r11_ok_19.2 h hh hc) hε
  · exact n77_r11_Aeps_ne hk hk3 n77_r11_ok_21.1 (n77_r11_ok_21.2 h hh hc) hε
  · exact n77_r11_Aeps_ne hk hk3 n77_r11_ok_23.1 (n77_r11_ok_23.2 h hh hc) hε
  · exact n77_r11_Aeps_ne hk hk3 n77_r11_ok_25.1 (n77_r11_ok_25.2 h hh hc) hε
  · exact n77_r11_Aeps_ne hk hk3 n77_r11_ok_27.1 (n77_r11_ok_27.2 h hh hc) hε
  · exact n77_r11_Aeps_ne hk hk3 n77_r11_ok_29.1 (n77_r11_ok_29.2 h hh hc) hε
  · exact n77_r11_Aeps_ne hk hk3 n77_r11_ok_31.1 (n77_r11_ok_31.2 h hh hc) hε
  · exact n77_r11_Aeps_ne hk hk3 n77_r11_ok_33.1 (n77_r11_ok_33.2 h hh hc) hε
  · exact n77_r11_Aeps_ne hk hk3 n77_r11_ok_35.1 (n77_r11_ok_35.2 h hh hc) hε
  · exact n77_r11_Aeps_ne hk hk3 n77_r11_ok_37.1 (n77_r11_ok_37.2 h hh hc) hε
  · exact n77_r11_Aeps_ne hk hk3 n77_r11_ok_39.1 (n77_r11_ok_39.2 h hh hc) hε
  · exact n77_r11_Aeps_ne hk hk3 n77_r11_ok_41.1 (n77_r11_ok_41.2 h hh hc) hε
  · exact n77_r11_Aeps_ne hk hk3 n77_r11_ok_43.1 (n77_r11_ok_43.2 h hh hc) hε
  · exact n77_r11_Aeps_ne hk hk3 n77_r11_ok_45.1 (n77_r11_ok_45.2 h hh hc) hε

/-- `ζ^{2b} ≠ 1` for `0 < b < k`, `ζ = e(h/k)`, `k` odd, `gcd(h, k) = 1`. -/
lemma n77_r11_zeta_two_ne {k h : ℕ} (hk : Odd k) (hc : Nat.Coprime h k) {b : ℕ} (hb0 : 0 < b)
    (hbk : b < k) : qOf (((h : ℤ) : ℂ) / k) ^ (2 * b) ≠ 1 := by
  have hk0 : k ≠ 0 := by obtain ⟨m, rfl⟩ := hk; omega
  have hp := Complex.isPrimitiveRoot_exp_of_coprime h k hk0 hc
  have e : qOf (((h : ℤ) : ℂ) / k) = cexp (2 * π * I * (h / k)) := by rw [qOf]; push_cast; rfl
  rw [e]
  intro h1
  have hd := hp.dvd_of_pow_eq_one _ h1
  have h2 : Nat.Coprime k 2 := Nat.Coprime.symm ((Nat.coprime_two_left).2 hk)
  have := (h2.dvd_of_dvd_mul_left hd)
  exact absurd (Nat.le_of_dvd hb0 this) (by omega)

/-- `A₀(h, k) ≠ 0` for natural `h` coprime to odd `k`. -/
lemma n77_r11_A0_ne {k h : ℕ} (hk : Odd k) (hc : Nat.Coprime h k) : n77_r10_A0 h k ≠ 0 := by
  have hk0 : k ≠ 0 := by obtain ⟨m, rfl⟩ := hk; omega
  rw [n77_r10_A0]
  refine mul_ne_zero ?_ (prod_ne_zero_iff.2 fun b hb ↦ ?_)
  · rw [Complex.ofReal_ne_zero]
    have := Real.goldenRatio_pos
    positivity
  · rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
    left
    have hb' := Finset.mem_Ico.1 hb
    refine div_ne_zero (n77_r11_fac_ne k hk0 h b) ?_
    exact sub_ne_zero.2 (n77_r11_zeta_two_ne hk hc (by omega) hb'.2).symm

/-- The constants only depend on `h mod k`. -/
lemma n77_r11_qOf_mod (h : ℤ) {k : ℕ} (hk : k ≠ 0) :
    qOf ((h : ℂ) / k) = qOf ((((h % k).toNat : ℤ) : ℂ) / k) := by
  have hk' : (k : ℤ) ≠ 0 := by exact_mod_cast hk
  rw [Int.toNat_of_nonneg (Int.emod_nonneg h hk')]
  conv_lhs => rw [← Int.emod_add_mul_ediv h k]
  rw [show (((h % k + k * (h / k) : ℤ)) : ℂ) / k = (((h % k : ℤ)) : ℂ) / k + ((h / k : ℤ) : ℂ) by
    push_cast; field_simp, qOf_add, qOf_int, mul_one]

lemma n77_r11_C_mod (ε : ℂ) (h : ℤ) {k : ℕ} (hk : k ≠ 0) :
    n77_r10_C ε h k = n77_r10_C ε ((h % k).toNat : ℤ) k := by
  simp only [n77_r10_C, n77_r10_A0, n77_r10_Aeps, n77_r10_B, n77_r11_qOf_mod h hk]

/-- **`C_{h,k,ε} ≠ 0` at all odd cusps `1 ≤ k ≤ 45`** (`gcd(h, k) = 1`, `ε = ±1`). -/
theorem n77_r11_C_ne {k : ℕ} (hk : Odd k) (hk45 : k ≤ 45) {h : ℤ} (hc : Int.gcd h k = 1)
    {ε : ℂ} (hε : ε = 1 ∨ ε = -1) : n77_r10_C ε h k ≠ 0 := by
  have hk0 : k ≠ 0 := by obtain ⟨m, rfl⟩ := hk; omega
  by_cases hk1 : k = 1
  · subst hk1; exact n77_r10_C_one_ne hε h
  rw [n77_r11_C_mod ε h hk0]
  set m := (h % k).toNat with hm
  have hk' : (k : ℤ) ≠ 0 := by exact_mod_cast hk0
  have hmk : m < k := by
    have := Int.emod_lt_of_pos h (by omega : (0 : ℤ) < k)
    omega
  have hmc : Nat.Coprime m k := by
    have e : Int.gcd (m : ℤ) k = 1 := by
      rw [hm, Int.toNat_of_nonneg (Int.emod_nonneg h hk'), Int.gcd_emod, hc]
    rwa [Int.gcd_natCast_natCast] at e
  have hk3 : 3 ≤ k := by obtain ⟨j, rfl⟩ := hk; omega
  exact mul_ne_zero (n77_r11_A0_ne hk hmc) (n77_r11_Aeps_ne_nat hk hk3 hk45 hmk hmc hε)

end MockTheta.N77
