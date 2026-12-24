module

public import MockTheta.N25JDefs
public import MockTheta.N25P311
public import MockTheta.N12Watson
import Mathlib.Tactic

/-!
# v235 Lemma P311 (b): the mock halves of `ψ₀`, `ψ₁`

`docs/addendum-v235.md` §1, the first sentence of Lemma P311 (b): "on the mock halves
`ψ₀(2m) = c(F₀ − 1; m)` and `ψ₁(2m + 1) = c(F₁; m)`". With the integer power series `n25_gpsi0`,
`n25_gpsi1` (`MockTheta/N25GFifth.lean`) and `n25_jgF0 = F₀ − 1`, `n25_jgF1 = F₁`
(`MockTheta/N25JDefs.lean`), `F₀(q) = Σ_{n≥0} q^{2n²}/(q; q²)_n`,
`F₁(q) = Σ_{n≥0} q^{2n(n+1)}/(q; q²)_{n+1}`:

* `n25_j_psi0_even`: `Σ_m c(ψ₀; 2m) q^m = F₀(q) − 1` in `ℤ⟦X⟧`;
* `n25_j_psi1_odd`: `Σ_m c(ψ₁; 2m + 1) q^m = F₁(q)` in `ℤ⟦X⟧`;
* `n25_j_mock_halves`: `c(ψ₀; 2m) = c(F₀ − 1; m)` and `c(ψ₁; 2m + 1) = c(F₁; m)` for all `m ≥ 0`.

## Proof

From the identities `ψ₀(q) + ψ₀(−q) = 2F₀(q²) − 2`, `ψ₁(q) − ψ₁(−q) = 2qF₁(q²)` for `|q| < 1`
(`n12_psi0_even`, `n12_psi1_odd`, `MockTheta/N12Watson.lean`). The integer power series converge
for `|Q| < 1` to the analytic functions of `MockTheta/N6C101.lean` (`n25_gpsi0_ev`, `n25_gpsi1_ev`
and, here, `n25_je_ev_F0`, `n25_je_ev_F1`: the terms are `X^{e(n)}` times a product of the
geometric series `n25_geom (2i + 1) = 1/(1 − q^{2i+1})`, `n25_je_lev_geom`, and the sum over `n`
is `n25_gEv_sum`), and two power series with the same values on the circle `|z| = 1/4` are equal
(`n25_gEv_ext`, with `z = q²`, `n25_gsqrt`, and the even and odd parts `n25_gEv_even`,
`n25_gEv_odd`).
-/

@[expose] public section

open Finset PowerSeries QSeries.Analytic QSeries.AppellLerch
open scoped QTheory LaurentSeries

namespace MockTheta.N25

open MockTheta.N6 MockTheta.N11 MockTheta.N12 QSeries.Modular

/-! ## Evaluation of `F₀ − 1` and `F₁` for `|Q| < 1` -/

variable {Q : ℂ}

/-- `1/(1 − q^{2i+1}) = Σ_j q^{(2i+1)j}` evaluates to `1/(1 − Q^{2i+1})`, with norm sum at most
`1/(1 − |Q|^{i+1})`. -/
lemma n25_je_lev_geom (hQ : ‖Q‖ < 1) (i : ℕ) :
    LEv (n25_gL (n25_geom (2 * i + 1))) Q (1 - Q ^ (2 * i + 1))⁻¹ (1 - ‖Q‖ ^ (i + 1))⁻¹ := by
  have hρ0 := norm_nonneg Q
  have h1 : ‖Q‖ ^ (2 * i + 1) < 1 := pow_lt_one₀ hρ0 hQ (Nat.succ_ne_zero _)
  have h2 : ‖Q‖ ^ (2 * i + 1) ≤ ‖Q‖ ^ (i + 1) := pow_le_pow_of_le_one hρ0 hQ.le (by omega)
  have h3 : ‖Q‖ ^ (i + 1) < 1 := pow_lt_one₀ hρ0 hQ (Nat.succ_ne_zero i)
  have hx : ((HahnSeries.single 1 1 : ℂ⸨X⸩) ^ (2 * i + 1)).coeff 0 = 0 := by
    rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one,
      HahnSeries.coeff_single_of_ne (by push_cast; omega)]
  have h := LEv.inv_one_sub (LEv.X_pow Q (2 * i + 1)) hx h1
  have e : n25_gL (n25_geom (2 * i + 1)) =
      (1 - (HahnSeries.single 1 1 : ℂ⸨X⸩) ^ (2 * i + 1))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← n25_gL_X, ← map_pow, ← map_one n25_gL, ← map_sub, ← map_mul,
      n25_a_geom_mul _ (Nat.succ_pos _)]
  rw [e]
  exact h.mono (inv_anti₀ (by linarith) (by linarith))

/-- **`q`-series with `1/(q; q²)_{n+1}`.** For `|Q| < 1` and exponents `e(n) ≥ n`: the series with
`[X^m]F = Σ_{n≤m} [X^m](X^{e(n)}/(q; q²)_{n+1})` evaluates to
`Σ_n Q^{e(n)} ∏_{i≤n} 1/(1 − Q^{2i+1})`, and this sum converges. -/
theorem n25_je_ev_series (hQ : ‖Q‖ < 1) {F : ℤ⟦X⟧} {e : ℕ → ℕ} (he : ∀ n, n ≤ e n)
    (hF : ∀ m, coeff m F = ∑ n ∈ range (m + 1), coeff m (X ^ e n * n25_invOdd n)) :
    n25_gEv F Q (∑' n, Q ^ e n * ∏ i ∈ range (n + 1), (1 - Q ^ (2 * i + 1))⁻¹) ∧
      Summable fun n ↦ Q ^ e n * ∏ i ∈ range (n + 1), (1 - Q ^ (2 * i + 1))⁻¹ := by
  have hρ0 := norm_nonneg Q
  have ht := fun n ↦ n25_glev_term (n25_je_lev_geom hQ) (e n) (n + 1)
  have hB : Summable fun n ↦
      ‖Q‖ ^ e n * ∏ i ∈ range (n + 1), (1 - ‖Q‖ ^ (i + 1))⁻¹ := by
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (pow_nonneg hρ0 _)
      (prod_inv_one_sub_pow_nonneg hρ0 hQ _)) (fun n ↦ ?_)
      ((summable_prod_inv_mul_pow hρ0 hQ).mul_left (1 - ‖Q‖)⁻¹)
    have hP := prod_inv_one_sub_pow_nonneg hρ0 hQ n
    have h1 : ‖Q‖ ^ e n ≤ ‖Q‖ ^ n := pow_le_pow_of_le_one hρ0 hQ.le (he n)
    have h4 : ‖Q‖ ^ (n + 1) ≤ ‖Q‖ := pow_le_of_le_one hρ0 hQ.le (Nat.succ_ne_zero n)
    have h2 : (1 - ‖Q‖ ^ (n + 1))⁻¹ ≤ (1 - ‖Q‖)⁻¹ := inv_anti₀ (by linarith) (by linarith)
    have h3 : 0 ≤ (1 - ‖Q‖ ^ (n + 1))⁻¹ := inv_nonneg.2 (by linarith)
    rw [prod_range_succ]
    calc ‖Q‖ ^ e n * ((∏ i ∈ range n, (1 - ‖Q‖ ^ (i + 1))⁻¹) * (1 - ‖Q‖ ^ (n + 1))⁻¹)
        ≤ ‖Q‖ ^ n * ((∏ i ∈ range n, (1 - ‖Q‖ ^ (i + 1))⁻¹) * (1 - ‖Q‖)⁻¹) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 hP) (mul_nonneg hP h3) (pow_nonneg hρ0 n)
      _ = _ := by ring
  refine ⟨n25_gEv_sum (fun k ↦ ?_) ht hB, Summable.of_norm_bounded hB fun n ↦ (ht n).norm_le⟩
  rw [hF k]
  refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
  rw [coeff_X_pow_mul', ite_eq_right]
  have := he n
  simp only [mem_range, not_lt] at hn
  omega

/-- `F₁` in `ℤ⟦X⟧` evaluates to the analytic `F₁(Q)` for `|Q| < 1`. -/
theorem n25_je_ev_F1 (hQ : ‖Q‖ < 1) : n25_gEv n25_jgF1 Q (n6_c101_F1 Q) := by
  refine (n25_je_ev_series hQ (F := n25_jgF1) (e := fun n ↦ 2 * n * (n + 1))
    (fun n ↦ by nlinarith) fun m ↦ ?_).1.congr ?_
  · rw [n25_jgF1, coeff_mk]
  · rw [n6_c101_F1]
    refine tsum_congr fun n ↦ ?_
    rw [prod_inv_distrib, div_eq_mul_inv, qPochhammer]
    congr 2
    · ring
    · exact prod_congr rfl fun i _ ↦ by ring

/-- `F₀ − 1` in `ℤ⟦X⟧` evaluates to the analytic `F₀(Q) − 1` for `|Q| < 1`. -/
theorem n25_je_ev_F0 (hQ : ‖Q‖ < 1) : n25_gEv n25_jgF0 Q (n6_c101_F0 Q - 1) := by
  obtain ⟨h, hs⟩ := n25_je_ev_series hQ (F := n25_jgF0) (e := fun n ↦ 2 * (n + 1) ^ 2)
    (fun n ↦ by nlinarith) fun m ↦ by rw [n25_jgF0, coeff_mk]
  have hf : ∀ n : ℕ, Q ^ (2 * (n + 1) ^ 2) * ∏ i ∈ range (n + 1), (1 - Q ^ (2 * i + 1))⁻¹ =
      Q ^ (2 * (n + 1) ^ 2) / (Q; Q ^ 2)_(n + 1) := fun n ↦ by
    rw [prod_inv_distrib, div_eq_mul_inv, qPochhammer]
    congr 2
    exact prod_congr rfl fun i _ ↦ by ring
  have hs1 : Summable fun n : ℕ ↦ Q ^ (2 * n ^ 2) / (Q; Q ^ 2)_n :=
    (summable_nat_add_iff 1).1 (hs.congr hf)
  refine h.congr ?_
  rw [n6_c101_F0, hs1.tsum_eq_zero_add, tsum_congr hf]
  simp

/-! ## The mock halves -/

/-- `Σ_m c(ψ₀; 2m) q^m = F₀(q) − 1`, as an identity of power series. -/
theorem n25_j_psi0_even : n25_geven n25_gpsi0 = n25_jgF0 := by
  refine n25_gEv_ext (r := 1 / 4) (by norm_num) fun z hz ↦ ?_
  obtain ⟨q, rfl, -, hq⟩ := n25_gsqrt hz
  have hq' : ‖-q‖ < 1 := by rwa [norm_neg]
  refine ⟨_, n25_gEv_even (n25_gpsi0_ev hq) (n25_gpsi0_ev hq'),
    (n25_je_ev_F0 (norm_sq_lt_one hq)).congr ?_⟩
  rw [n12_psi0_even hq]
  ring

/-- `Σ_m c(ψ₁; 2m + 1) q^m = F₁(q)`, as an identity of power series. -/
theorem n25_j_psi1_odd : n25_godd n25_gpsi1 = n25_jgF1 := by
  refine n25_gEv_ext (r := 1 / 4) (by norm_num) fun z hz ↦ ?_
  obtain ⟨q, rfl, hq0, hq⟩ := n25_gsqrt hz
  have hq' : ‖-q‖ < 1 := by rwa [norm_neg]
  refine ⟨_, n25_gEv_odd hq0 (n25_gpsi1_ev hq) (n25_gpsi1_ev hq'),
    (n25_je_ev_F1 (norm_sq_lt_one hq)).congr ?_⟩
  rw [n12_psi1_odd hq]
  field_simp

/-- **The mock halves of `ψ₀`, `ψ₁`** (the first sentence of v235 Lemma P311 (b)): for all
`m ≥ 0`, `c(ψ₀; 2m) = c(F₀ − 1; m)` and `c(ψ₁; 2m + 1) = c(F₁; m)` in `ℤ`. Here `ψ₀`, `ψ₁` are the
integer power series `n25_gpsi0`, `n25_gpsi1` of `MockTheta/N25GFifth.lean` and `n25_jcF0`,
`n25_jcF1` are the coefficients of `n25_jgF0 = F₀ − 1`, `n25_jgF1 = F₁`
(`MockTheta/N25JDefs.lean`). -/
theorem n25_j_mock_halves :
    (∀ m : ℕ, PowerSeries.coeff (2 * m) n25_gpsi0 = n25_jcF0 m) ∧
    ∀ m : ℕ, PowerSeries.coeff (2 * m + 1) n25_gpsi1 = n25_jcF1 m := by
  refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
  · rw [n25_jcF0, ← n25_j_psi0_even, n25_geven, coeff_mk]
  · rw [n25_jcF1, ← n25_j_psi1_odd, n25_godd, coeff_mk]

end MockTheta.N25
