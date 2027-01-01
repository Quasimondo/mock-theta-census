module

public import MockTheta.LemmaP186
import Mathlib.Tactic

/-!
# v217 Lemma P265: the majorant `S(t, β)` near every root of unity

Lemma P186 (a), (b) of v189 combined: for `h/k` a Dirichlet approximation of `β/(2π)`
(`1 ≤ k ≤ N = ⌊t^{−1/2}⌋`, `|β/(2π) − h/k| ≤ 1/(kN)`), `β₀ = β − 2πh/k`, `y = 2t − iβ₀`:
`S(t, β) ≤ π²/(6k²|y|) + 20·t^{−1/2}·log(1/t)`. The terms with `k ∤ m` are bounded by `k/m`
(`V189.Tm_le_a`), those with `m = kj` by `1/(m²|y|) + 10/m` (`n44_Tm_le_k`, from
`1/|1 − e^{−w}| ≤ 1/|w| + 10`, `V189.inv_norm_one_sub_exp_le`, with `w = my`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N44

open MockTheta.V189

/-- Case `k ∣ m`, `m ≤ N/2`: `T_m ≤ 1/(m²|y|) + 10/m`, `y = 2t − iβ₀`, `β₀ = β − 2πh/k`. -/
lemma n44_Tm_le_k {t β : ℝ} (ht : 0 < t) {N : ℕ} (hN : 0 < N) {h : ℤ} {k : ℕ} (hk : 1 ≤ k)
    (hα : |β / (2 * π) - h / k| ≤ 1 / (k * N)) {m : ℕ} (hm : 1 ≤ m) (hmN : 2 * m ≤ N)
    (hdvd : k ∣ m) :
    Tm t β m ≤
      1 / ((m : ℝ) ^ 2 * ‖(2 * t : ℂ) - ((β - 2 * π * h / k : ℝ) : ℂ) * I‖) + 10 / m := by
  obtain ⟨j, rfl⟩ := hdvd
  have hm0 : (0 : ℝ) < (k * j : ℕ) := by exact_mod_cast hm
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set m := k * j with hmd
  set y : ℂ := (2 * t : ℂ) - ((β - 2 * π * h / k : ℝ) : ℂ) * I
  have hQ : cexp ((m : ℂ) * (-2 * t + β * I)) = cexp (-((m : ℂ) * y)) := by
    have : (m : ℂ) * (-2 * t + β * I) = -((m : ℂ) * y) + ((j * h : ℤ) : ℂ) * (2 * π * I) := by
      have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
      simp only [y, hmd]; push_cast; field_simp; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hre : ((m : ℂ) * y).re = 2 * m * t := by simp [y]; ring
  have him : ((m : ℂ) * y).im = -(m * (β - 2 * π * h / k)) := by simp [y]; ring
  have hb : |β - 2 * π * h / k| ≤ 2 * π / (k * N) := by
    have : β - 2 * π * h / k = 2 * π * (β / (2 * π) - h / k) := by field_simp
    rw [this, abs_mul, abs_of_pos (by positivity)]
    calc 2 * π * |β / (2 * π) - h / k| ≤ 2 * π * (1 / (k * N)) :=
          mul_le_mul_of_nonneg_left hα (by positivity)
      _ = 2 * π / (k * N) := by ring
  have hw := inv_norm_one_sub_exp_le (w := (m : ℂ) * y) (by rw [hre]; positivity) (by
    rw [him, abs_neg, abs_mul, abs_of_pos hm0]
    have hmN' : (2 * m : ℝ) ≤ N := by exact_mod_cast hmN
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    calc (m : ℝ) * |β - 2 * π * h / k| ≤ m * (2 * π / (k * N)) :=
          mul_le_mul_of_nonneg_left hb hm0.le
      _ ≤ π := by
        have hkN : (N : ℝ) ≤ k * N := by nlinarith
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos])
  rw [norm_mul, Complex.norm_natCast] at hw
  have hE1 : Real.exp (-((m : ℝ) * t / 2)) ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by nlinarith)
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 fun h0 ↦ by
    have := congrArg Complex.re h0; simp [y] at this; linarith
  calc Tm t β m = Real.exp (-((m : ℝ) * t / 2)) / (m * ‖1 - cexp ((m : ℂ) * (-2 * t + β * I))‖) :=
        rfl
    _ ≤ 1 / (m * ‖1 - cexp ((m : ℂ) * (-2 * t + β * I))‖) :=
      div_le_div_of_nonneg_right hE1 (by positivity)
    _ = 1 / m * (1 / ‖1 - cexp (-((m : ℂ) * y))‖) := by rw [hQ, one_div_mul_one_div]
    _ ≤ 1 / m * (1 / (m * ‖y‖) + 10) := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by field_simp

/-- **Lemma P265** of v217: for `0 < t ≤ 1/4`, `N = ⌊t^{−1/2}⌋`, coprime `h`, `k` with
`1 ≤ k ≤ N` and `|β/(2π) − h/k| ≤ 1/(kN)`, `β₀ = β − 2πh/k`, `y = 2t − iβ₀`:
`S(t, β) ≤ π²/(6k²|y|) + C·t^{−1/2}·log(1/t)`.

[formalises: v217 Lemma P265]

Scope: `S(t, β) = Σ_{m≥1} e^{−mt/2}/(m|1 − e^{−2mt+imβ}|)` is `V189.Smaj`; the constant is
explicit, `C = 20`. -/
theorem n44_P265 {t β : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) {h k : ℤ} (hco : IsCoprime h k)
    (hk : 1 ≤ k) (hkN : k ≤ ⌊(√t)⁻¹⌋₊) (hα : |β / (2 * π) - h / k| ≤ 1 / (k * ⌊(√t)⁻¹⌋₊)) :
    Smaj t β ≤ π ^ 2 / (6 * k ^ 2 * ‖(2 * t : ℂ) - ((β - 2 * π * h / k : ℝ) : ℂ) * I‖) +
      20 * (√t)⁻¹ * Real.log (1 / t) := by
  obtain ⟨kn, rfl⟩ : ∃ kn : ℕ, k = kn := ⟨k.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  have hkn : 1 ≤ kn := by exact_mod_cast hk
  have hs := two_le_s ht ht4
  obtain ⟨hN2, hNs, hM1, hM, hlogM⟩ := NM_facts ht ht4
  set s := (√t)⁻¹
  set N := ⌊s⌋₊
  set M := N / 2
  have hkN' : (kn : ℝ) ≤ N := by exact_mod_cast hkN
  have hkn0 : (0 : ℝ) < kn := by exact_mod_cast (by omega : 0 < kn)
  set Y := ‖(2 * t : ℂ) - ((β - 2 * π * h / (kn : ℤ) : ℝ) : ℂ) * I‖ with hYd
  have hY : 0 < Y := norm_pos_iff.2 fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this; linarith
  set A : ℕ → ℝ := fun m ↦ if kn ∣ m then 1 / ((m : ℝ) ^ 2 * Y) else 0
  have hA : HasSum A (π ^ 2 / (6 * (kn : ℝ) ^ 2 * Y)) := by
    have hg : Function.Injective (fun j : ℕ ↦ kn * j) :=
      fun a b hab ↦ Nat.eq_of_mul_eq_mul_left (by omega) hab
    rw [← hg.hasSum_iff (fun x hx ↦ by
      simp only [A]
      split_ifs with hd
      · obtain ⟨j, rfl⟩ := hd; exact absurd ⟨j, rfl⟩ hx
      · rfl)]
    have h2 := hasSum_zeta_two.mul_left (1 / ((kn : ℝ) ^ 2 * Y))
    convert h2 using 1
    · funext j; simp only [A, Function.comp_apply, dvd_mul_right, ↓reduceIte]; push_cast; ring
    · field_simp
  have hA0 : ∀ m, 0 ≤ A m := fun m ↦ by simp only [A]; split_ifs <;> positivity
  have hc0 : (0 : ℝ) ≤ kn + 10 := by positivity
  have hb := Smaj_le_of (β := β) ht ht4 (M := M) (c := kn + 10) hA hA0 hc0 (fun m hm ↦ by
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hgen := Tm_le_gen (β := β) ht hm
    have e1 := tailT_nonneg t ht M m
    have e2 := harmT_nonneg hc0 M m
    have e3 : 0 ≤ expT t m := by unfold expT; positivity
    by_cases hmM : M < m
    · have : tailT t M m = 1 / (2 * (m : ℝ) ^ 2 * t) := by simp [tailT, hmM]
      have := hA0 m
      simp only [expT] at e3 ⊢
      linarith
    · have hmN : 2 * m ≤ N := by omega
      have hharm : harmT (kn + 10) M m = (kn + 10) / m := by
        have hmem : m ∈ Finset.Icc 1 M := Finset.mem_Icc.2 ⟨hm, by omega⟩
        simp [harmT, hmem]
      have h10 : (kn : ℝ) / m ≤ (kn + 10) / m := by gcongr; linarith
      have h10' : (10 : ℝ) / m ≤ (kn + 10) / m := by gcongr; linarith
      by_cases hd : kn ∣ m
      · have hkb := n44_Tm_le_k (β := β) ht (by omega : 0 < N) (h := h) hkn
          (by simpa using hα) hm hmN hd
        have : A m = 1 / ((m : ℝ) ^ 2 * Y) := by simp [A, hd]
        have hYe : Y = ‖(2 * t : ℂ) - ((β - 2 * π * h / kn : ℝ) : ℂ) * I‖ := by
          simp only [hYd]; push_cast; rfl
        rw [← hYe] at hkb
        linarith
      · have hmt : (m : ℝ) * t ≤ 1 / 4 := by
          have h1 : (2 * m : ℝ) ≤ N := by exact_mod_cast hmN
          have h2 := t_mul_s ht
          have h3 : √t ≤ 1 / 2 := by
            have := two_le_s ht ht4
            have h0 : 0 < √t := Real.sqrt_pos.2 ht
            rw [le_inv_comm₀ (by norm_num) h0] at this; linarith
          nlinarith
        have ha := Tm_le_a (β := β) ht (by omega : 0 < N) hco (by exact_mod_cast hkn) hα hm hmN
          hmt (by exact_mod_cast hd)
        have := hA0 m
        push_cast at ha
        linarith)
  have hL := log_inv_t_ge ht ht4
  have h4 := log_four_le
  have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM1)
  have hk1 : ((kn : ℝ) + 10) * (1 + Real.log M) ≤ (s + 10) * (1 + Real.log (1 / t) / 2) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  push_cast
  have e1 : s ≤ s * Real.log (1 / t) := by nlinarith
  have e2 : Real.log (1 / t) ≤ s * Real.log (1 / t) / 2 := by nlinarith
  have e3 : 2.76 ≤ s * Real.log (1 / t) := by nlinarith
  nlinarith

end MockTheta.N44
