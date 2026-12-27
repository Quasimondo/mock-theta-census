module

public import MockTheta.LemmaP284
public import MockTheta.LemmaP261
public import MockTheta.N71DT230b
import Mathlib.Tactic

/-!
# v285 Lemma P403, the identities and the expansions near `q = ±i`

Multiplying the character decompositions of `v215` Lemma P256 (a) and `v216` Lemma P261 (a),
(b) by `(−1)^m` gives `G(−1; i·e^{−τ}) = ½[−z·G_z + G_{z³} + z·G_{−z} + G_{−z³}]`,
`G(−1; ζ₆e^{−τ}) = ½(1 + i)Σ a′_k G^ω_{−iω^k} + ½(1 − i)Σ a′_k G^ω_{iω^k}` and
`G(−1; ωe^{−τ}) = Σ a_k G^{ω²}_{−ω^k}` (`n77_ab1_Gs_split`). Comparing with Lemma P256 (b):
`G(−1; ie^{−τ}) = −𝒪(ie^{−τ}) + G_{z³} + G_{−z³} = 𝒪(ie^{−τ}) − z·G_z + z·G_{−z}`, so the
expansions of Theorem 230 (b) of v217 (`N71.n71_d_T230b`) and the bounds of Lemma P259 (b)
(`N71.n71_d_P259b`) give the expansions of Lemma P403 (1): the dominant pair `±z` carries the
negated sign for `σ ≥ 0`, the pair `±z³` is unchanged for `σ ≤ 0`.
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.V215 MockTheta.V216 MockTheta.V224 MockTheta.N44 MockTheta.N48
  MockTheta.N71 V210

/-- `G(s; ζe^{−τ}) = Σ_j a_j·G^{ζ²}_{c_j}(τ)` when `s^m·ζ^{m(m+1)/2} = Σ_j a_j·c_j^m`. -/
theorem n77_ab1_Gs_split {ι : Type*} [Fintype ι] {s ζ τ : ℂ} (hζ : ‖ζ‖ = 1)
    (hτ : 0 < τ.re) (a c : ι → ℂ) (hc : ∀ j, ‖c j‖ ≤ 1)
    (hch : ∀ m : ℕ, s ^ m * ζ ^ (m * (m + 1) / 2) = ∑ j, a j * c j ^ m) :
    Gs s (ζ * cexp (-τ)) = ∑ j, a j * Gx (ζ ^ 2) (c j) τ := by
  have hζ2 : ‖ζ ^ 2‖ ≤ 1 := by rw [norm_pow, hζ, one_pow]
  simp only [Gx, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun j _ ↦ (summable_Gx hζ2 (hc j) hτ).mul_left (a j), Gs]
  refine tsum_congr fun k ↦ ?_
  have e2 : (ζ * cexp (-τ)) ^ 2 = ζ ^ 2 * cexp (-2 * τ) := by
    rw [mul_pow, ← Complex.exp_nat_mul]; ring_nf
  rw [e2, mul_pow, ← cexp_tri,
    show s ^ k * (ζ ^ (k * (k + 1) / 2) * cexp (-τ * ((k : ℂ) * (k + 1) / 2))) *
      (pochQ (ζ ^ 2 * cexp (-2 * τ)) k)⁻¹ = (s ^ k * ζ ^ (k * (k + 1) / 2)) *
      (cexp (-τ * ((k : ℂ) * (k + 1) / 2)) * (pochQ (ζ ^ 2 * cexp (-2 * τ)) k)⁻¹) by ring,
    hch, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

lemma n77_ab1_Gs_conj (s q : ℂ) (hs : starRingEnd ℂ s = s) :
    Gs s (starRingEnd ℂ q) = starRingEnd ℂ (Gs s q) := by
  rw [Gs, Gs, Complex.conj_tsum]
  refine tsum_congr fun k ↦ ?_
  simp [pochQ, map_prod, hs]

/-- The identity of Lemma P403 (1) at `q = i·e^{−τ}`. -/
theorem n77_ab1_id_i {τ : ℂ} (hτ : 0 < τ.re) :
    Gs (-1) (I * cexp (-τ)) = (-zq * Gx (-1) zq τ + Gx (-1) (zq ^ 3) τ +
      zq * Gx (-1) (-zq) τ + Gx (-1) (-zq ^ 3) τ) / 2 := by
  have hc : ∀ j, ‖(![zq, zq ^ 3, -zq, -zq ^ 3] : Fin 4 → ℂ) j‖ ≤ 1 := by
    intro j; fin_cases j <;> simp [norm_pow, norm_zq]
  have h := n77_ab1_Gs_split (s := -1) Complex.norm_I hτ
    ![-zq / 2, 1 / 2, zq / 2, 1 / 2] _ hc (fun m ↦ by
      rw [lemmaP256_a]
      simp only [Fin.sum_univ_four, Matrix.cons_val]
      split_ifs with hm
      · simp only [hm.neg_pow, one_pow, one_mul, ← pow_mul, mul_comm 3 m]; ring
      · have ho : Odd m := Nat.not_even_iff_odd.1 hm
        simp only [ho.neg_pow, one_pow, pow_succ]; ring)
  rw [h, I_sq]
  simp only [Fin.sum_univ_four, Matrix.cons_val]
  ring

/-- `G(−1; −i·e^{−τ}) = conj G(−1; i·e^{−τ̄})` (real coefficients). -/
theorem n77_ab1_conj_i (τ : ℂ) :
    Gs (-1) (-I * cexp (-τ)) = starRingEnd ℂ (Gs (-1) (I * cexp (-starRingEnd ℂ τ))) := by
  rw [← n77_ab1_Gs_conj _ _ (by simp)]
  congr 1
  rw [map_mul, ← Complex.exp_conj, map_neg, Complex.conj_conj, Complex.conj_I]

/-- The identity of Lemma P403 (2) at `q = ζ₆·e^{−τ}`, `ζ₆ = e^{iπ/3}`. -/
theorem n77_ab1_id_6 {τ : ℂ} (hτ : 0 < τ.re) :
    Gs (-1) (cexp (π * I / 3) * cexp (-τ)) =
      (1 + I) / 2 * ∑ k : Fin 3, a6 k * Gx om (-I * om ^ (k : ℕ)) τ +
        (1 - I) / 2 * ∑ k : Fin 3, a6 k * Gx om (I * om ^ (k : ℕ)) τ := by
  obtain ⟨-, hch0, -⟩ := lemmaP261_b
  have hz : ‖cexp (π * I / 3)‖ = 1 := by rw [Complex.norm_exp]; simp
  have hz2 : cexp (π * I / 3) ^ 2 = om := by
    rw [zeta6_eq]; linear_combination om * om_cube
  set w : Fin 2 → ℂ := ![(1 + I) / 2, (1 - I) / 2]
  set sg : Fin 2 → ℂ := ![-I, I]
  have hc : ∀ p : Fin 2 × Fin 3, ‖sg p.1 * om ^ (p.2 : ℕ)‖ ≤ 1 := fun p ↦ by
    rw [norm_mul, norm_om_pow, mul_one]
    fin_cases p <;> simp [sg]
  have h := n77_ab1_Gs_split (s := -1) hz hτ (fun p : Fin 2 × Fin 3 ↦ w p.1 * a6 p.2)
    _ hc (fun m ↦ by
      rw [hch0 m]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, w, sg,
        Matrix.cons_val, mul_pow]
      rcases Nat.even_or_odd m with hm | hm
      · simp only [hm.neg_pow]; ring
      · simp only [hm.neg_pow]; ring)
  rw [h, hz2]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, w, sg, Matrix.cons_val]
  ring

/-- The identity of Lemma P403 (2) at `q = ω·e^{−τ}`. -/
theorem n77_ab1_id_3 {τ : ℂ} (hτ : 0 < τ.re) :
    Gs (-1) (om * cexp (-τ)) = ∑ k : Fin 3, a3 k * Gx (om ^ 2) (-om ^ (k : ℕ)) τ := by
  refine n77_ab1_Gs_split (s := -1) norm_om hτ a3 _
    (fun k ↦ by rw [norm_neg, norm_om_pow]) (fun m ↦ ?_)
  rw [lemmaP261_a.1 m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [neg_pow, show (-1 : ℂ) ^ m = (-1) ^ m from rfl]; ring

/-- `G(−1; ie^{−τ}) + 𝒪(ie^{−τ}) = G_{z³} + G_{−z³}` and
`G(−1; ie^{−τ}) − 𝒪(ie^{−τ}) = −z·G_z + z·G_{−z}`. -/
lemma n77_ab1_rel_i {τ : ℂ} (hτ : 0 < τ.re) :
    Gs (-1) (I * cexp (-τ)) = -oeF (I * cexp (-τ)) + Gx (-1) (zq ^ 3) τ + Gx (-1) (-zq ^ 3) τ ∧
    Gs (-1) (I * cexp (-τ)) = oeF (I * cexp (-τ)) - zq * Gx (-1) zq τ + zq * Gx (-1) (-zq) τ := by
  rw [n77_ab1_id_i hτ, lemmaP256_b hτ]
  constructor <;> ring

lemma n77_ab1_exp_mono {t C D e : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hCD : |C| ≤ D) :
    C * t ^ (-C) * Real.exp e ≤ D * t ^ (-D) * Real.exp e :=
  mul_le_mul_of_nonneg_right (n44_rpow_mono ht ht1 hCD) (Real.exp_pos _).le

lemma n77_ab1_three {t D e : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hD : 0 ≤ D) {x y z : ℂ}
    (hx : ‖x‖ ≤ D * t ^ (-D) * Real.exp e) (hy : ‖y‖ ≤ D * t ^ (-D) * Real.exp e)
    (hz : ‖z‖ ≤ D * t ^ (-D) * Real.exp e) :
    ‖x + y + z‖ ≤ (3 * D) * t ^ (-(3 * D)) * Real.exp e := by
  have h1 : t ^ (-D) ≤ t ^ (-(3 * D)) := Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
  have h2 : D * t ^ (-D) * Real.exp e ≤ D * t ^ (-(3 * D)) * Real.exp e := by gcongr
  calc ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := norm_add₃_le
    _ ≤ 3 * (D * t ^ (-(3 * D)) * Real.exp e) := by linarith
    _ = _ := by ring

/-- **Lemma P403 (1)** of v285 (near `q = ±i`).

Scope: `G(−1; q) = V224.Gs (−1) q`, `G_c(τ) = V215.Gx (−1) c τ`, `z = e^{iπ/4}` (`zq`),
`τ = t(1 + iσ)` (`n44_tau`), `λ = √15`, `V = Cl₂(π/3)` (`Vcl`); `d^±_j` are the coefficients
`N48.n48_dp227`, `N48.n48_dm227` of the formalised Theorem 227 of v215 (`d⁺₀ = ia₊`, `d⁻₀ = a₋`).
The identity for `Re τ > 0`, the conjugation for every `τ`; the expansions for every `J ≥ 1` with
`O(t^{−C}e^{0.00875/t})`, `C` the same constant as in the expansion.
[formalises: v285 Lemma P403 (1)] -/
theorem n77_ab1_P403a :
    (∀ τ : ℂ, 0 < τ.re → Gs (-1) (I * cexp (-τ)) = (-zq * Gx (-1) zq τ + Gx (-1) (zq ^ 3) τ +
      zq * Gx (-1) (-zq) τ + Gx (-1) (-zq ^ 3) τ) / 2) ∧
    (∀ τ : ℂ, Gs (-1) (-I * cexp (-τ)) = starRingEnd ℂ (Gs (-1) (I * cexp (-starRingEnd ℂ τ)))) ∧
    ∀ J : ℕ, 1 ≤ J → ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ →
      (0 ≤ σ → σ ≤ √15 → ∃ ε E : ℂ, Gs (-1) (I * cexp (-n44_tau t σ)) =
        -cexp (I * Vcl / (8 * n44_tau t σ)) * (∑ j ∈ range J, n48_dp227 j * n44_tau t σ ^ j + ε) +
          E ∧ ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (0.00875 / t)) ∧
      (-√15 ≤ σ → σ ≤ 0 → ∃ ε E : ℂ, Gs (-1) (I * cexp (-n44_tau t σ)) =
        cexp (-(I * Vcl) / (8 * n44_tau t σ)) *
          (∑ j ∈ range J, n48_dm227 j * n44_tau t σ ^ j + ε) + E ∧
          ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (0.00875 / t)) := by
  refine ⟨fun τ hτ ↦ n77_ab1_id_i hτ, n77_ab1_conj_i, fun J hJ ↦ ?_⟩
  obtain ⟨t₁, C₁, ht₁, h₁⟩ := n71_d_T230b.1 J hJ
  obtain ⟨t₂, C₂, ht₂, h₂⟩ := n71_d_P259b
  set D := |C₁| + |C₂|
  have hD0 : 0 ≤ D := by positivity
  refine ⟨min (min t₁ t₂) 1, 3 * D, lt_min (lt_min ht₁ ht₂) one_pos, fun t σ ht htt ↦ ?_⟩
  have ht1 : t ≤ 1 := htt.trans (min_le_right _ _)
  have htt₁ : t ≤ t₁ := htt.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htt₂ : t ≤ t₂ := htt.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hτ : 0 < (n44_tau t σ).re := by rw [n44_tau_re]; exact ht
  have m1 : ∀ e : ℝ, C₁ * t ^ (-C₁) * Real.exp e ≤ D * t ^ (-D) * Real.exp e :=
    fun e ↦ n77_ab1_exp_mono ht ht1 (by simp only [D]; linarith [abs_nonneg C₂])
  have m2 : ∀ e : ℝ, C₂ * t ^ (-C₂) * Real.exp e ≤ D * t ^ (-D) * Real.exp e :=
    fun e ↦ n77_ab1_exp_mono ht ht1 (by simp only [D]; linarith [abs_nonneg C₁])
  have hε : ∀ ε : ℂ, ‖ε‖ ≤ C₁ * ‖n44_tau t σ‖ ^ J → ‖ε‖ ≤ 3 * D * ‖n44_tau t σ‖ ^ J :=
    fun ε h ↦ by
      have hC : C₁ ≤ 3 * D := by simp only [D]; linarith [le_abs_self C₁, abs_nonneg C₂]
      exact h.trans (mul_le_mul_of_nonneg_right hC (by positivity))
  constructor
  · intro h0 hl
    obtain ⟨ε, E, he, hεb, hE⟩ := (h₁ t σ ht htt₁).1 h0 hl
    obtain ⟨b1, b2⟩ := h₂ t (-σ) ht htt₂ (by linarith) (by linarith)
    refine ⟨ε, -E + Gx (-1) (zq ^ 3) (n44_tau t σ) + Gx (-1) (-zq ^ 3) (n44_tau t σ), ?_,
      hε ε hεb, ?_⟩
    · rw [(n77_ab1_rel_i hτ).1, he]; ring
    · have e3 : Gx (-1) (zq ^ 3) (n44_tau t σ) =
          starRingEnd ℂ (Gx (-1) (-zq) (n44_tau t (-σ))) := by
        rw [(lemmaP256_d zq _).2.2.2.1, n44_conj_tau]
      have e4 : Gx (-1) (-zq ^ 3) (n44_tau t σ) =
          starRingEnd ℂ (Gx (-1) zq (n44_tau t (-σ))) := by
        rw [(lemmaP256_d zq _).2.2.2.2.1, n44_conj_tau]
      rw [e3, e4]
      refine n77_ab1_three ht ht1 hD0 ?_ ?_ ?_
      · rw [norm_neg]; exact hE.trans (m1 _)
      · rw [Complex.norm_conj]; exact b2.trans (m2 _)
      · rw [Complex.norm_conj]; exact b1.trans (m2 _)
  · intro hl h0
    obtain ⟨ε, E, he, hεb, hE⟩ := (h₁ t σ ht htt₁).2 hl h0
    obtain ⟨b1, b2⟩ := h₂ t σ ht htt₂ hl h0
    refine ⟨ε, E + -zq * Gx (-1) zq (n44_tau t σ) + zq * Gx (-1) (-zq) (n44_tau t σ), ?_,
      hε ε hεb, ?_⟩
    · rw [(n77_ab1_rel_i hτ).2, he]; ring
    · refine n77_ab1_three ht ht1 hD0 (hE.trans (m1 _)) ?_ ?_
      · rw [norm_mul, norm_neg, norm_zq, one_mul]; exact b1.trans (m2 _)
      · rw [norm_mul, norm_zq, one_mul]; exact b2.trans (m2 _)

end MockTheta.N77
