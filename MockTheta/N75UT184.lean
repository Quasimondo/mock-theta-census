module

public import MockTheta.N75PJ
public import QSeries.Analytic.EntireApproxCoeff
import Mathlib.Tactic

/-!
# v179 Theorem 184, whole: the coefficients of the expansion are those of the formal series

At `q = ζe^{−t}`, `ζ` a primitive root of unity of even order `N = 2M`, every term
`c_{j,j′}(ζe^{−t})` is an entire function of `t`; its power series in `ℂ[[t]]` is
`n75_u_ccSer`. Its `t^n` coefficient vanishes when `j > N(n + 1)` or `j′ > N(n + 1)` (the bound
`|c_{j,j′}| ≤ C·t^{⌊(j−1+M)/N⌋+⌊(j′−1+M)/N⌋}` of Theorem 183 and `taylor_coeff_eq_zero_of_bound`),
so `Σ_{j,j′≥1} c_{j,j′}(ζe^{−t})` is a formal series `n75_u_fSer`, whose `t^n` coefficient is that
of the finite sum over `j, j′ ≤ L` for any `L ≥ N(n + 1)`. The asymptotic expansion of `f` has
these coefficients (`expansion_coeff_eq_taylor`). The same for one variable (`n75_u_iSer`).
-/

@[expose] public section

open Complex Finset Filter Topology QSeries.Analytic

noncomputable section

namespace MockTheta.N75

open MockTheta.N57

variable {M : ℕ} {ζ : ℂ}

/-- The term `c_{j,j′}(ζe^{−z})` as an entire function of `z` (the summand of `n75_PH`). -/
def n75_u_gH (α δ b γ ε : ℤ) (σ σ' ζ : ℂ) (j j' : ℕ) (z : ℂ) : ℂ :=
  4 * σ ^ j * σ' ^ j' *
    (ζ ^ (n75_E0 α δ j + b * j * j' + n75_E0 γ ε j') *
      cexp (-(((n75_E0 α δ j + b * j * j' + n75_E0 γ ε j' : ℤ) : ℂ) * z))) *
    qPochhammer (-(ζ * cexp (-z))) (ζ * cexp (-z)) (j - 1) *
    qPochhammer (-(ζ * cexp (-z))) (ζ * cexp (-z)) (j' - 1)

/-- The term `c_j(ζe^{−z})` of one variable as an entire function of `z` (the summand of
`n75_P1`, without the sign). -/
def n75_u_g1 (α δ : ℤ) (σ ζ : ℂ) (j : ℕ) (z : ℂ) : ℂ :=
  2 * σ ^ j *
    (ζ ^ (n75_E0 α δ j - 0 * j * (0 : ℕ)) *
      cexp (-(((n75_E0 α δ j - 0 * j * (0 : ℕ) : ℤ) : ℂ) * z))) *
    qPochhammer (-(ζ * cexp (-z))) (ζ * cexp (-z)) (j - 1)

/-- The power series of `c_{j,j′}(ζe^{−t})` in `ℂ[[t]]` (its Taylor series at `t = 0`). -/
def n75_u_ccSer (α δ b γ ε : ℤ) (σ σ' ζ : ℂ) (j j' : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ iteratedDeriv n (n75_u_gH α δ b γ ε σ σ' ζ j j') 0 / n.factorial

/-- The power series of `c_j(ζe^{−t})` in `ℂ[[t]]`. -/
def n75_u_cSer (α δ : ℤ) (σ ζ : ℂ) (j : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ iteratedDeriv n (n75_u_g1 α δ σ ζ j) 0 / n.factorial

/-- The formal series `Σ_{j,j′≥1} c_{j,j′}(ζe^{−t})` in `ℂ[[t]]`: its `t^n` coefficient is that of
the finite sum over `j, j′ ≤ N(n + 1)` (`n75_u_fSer_coeff` for any larger bound). -/
def n75_u_fSer (α δ b γ ε : ℤ) (σ σ' ζ : ℂ) (M : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ ∑ p ∈ Icc 1 (2 * M * (n + 1)) ×ˢ Icc 1 (2 * M * (n + 1)),
    PowerSeries.coeff n (n75_u_ccSer α δ b γ ε σ σ' ζ p.1 p.2)

/-- The formal series `−Σ_{j≥1} c_j(ζe^{−t})` in `ℂ[[t]]` (one variable). -/
def n75_u_iSer (α δ : ℤ) (σ ζ : ℂ) (M : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ -∑ j ∈ Icc 1 (2 * M * (n + 1)), PowerSeries.coeff n (n75_u_cSer α δ σ ζ j)

lemma n75_u_gH_diff (α δ b γ ε : ℤ) (σ σ' ζ : ℂ) (j j' : ℕ) :
    Differentiable ℂ (n75_u_gH α δ b γ ε σ σ' ζ j j') := by
  unfold n75_u_gH qPochhammer
  fun_prop

lemma n75_u_g1_diff (α δ : ℤ) (σ ζ : ℂ) (j : ℕ) : Differentiable ℂ (n75_u_g1 α δ σ ζ j) := by
  unfold n75_u_g1 qPochhammer
  fun_prop

lemma n75_u_PH_eq (α δ b γ ε : ℤ) (σ σ' ζ : ℂ) (L : ℕ) :
    n75_PH α δ b γ ε σ σ' ζ L =
      fun z ↦ ∑ p ∈ Icc 1 L ×ˢ Icc 1 L, n75_u_gH α δ b γ ε σ σ' ζ p.1 p.2 z := rfl

lemma n75_u_P1_eq (α δ : ℤ) (σ ζ : ℂ) (L : ℕ) :
    n75_P1 α δ σ ζ L = fun z ↦ -∑ j ∈ Icc 1 L, n75_u_g1 α δ σ ζ j z := rfl

lemma n75_u_exp_ge {n j : ℕ} (hM : 0 < M) (h : 2 * M * (n + 1) < j) :
    n + 1 ≤ (j - 1 + M) / (2 * M) := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  have e : (n + 1) * (2 * M) = 2 * M * (n + 1) := by ring
  rw [e]
  omega

lemma n75_u_pow_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {C : ℝ} {k e : ℕ} (hk : k ≤ e) :
    C * t ^ e ≤ |C| * t ^ k :=
  calc C * t ^ e ≤ |C| * t ^ e := by gcongr; exact le_abs_self _
    _ ≤ |C| * t ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht1 hk) (abs_nonneg _)

/-- **The terms of high index do not enter the coefficient of `t^n`**: the `t^n` coefficient of
`c_{j,j′}(ζe^{−t})` is `0` when `j > N(n + 1)` or `j′ > N(n + 1)`. -/
theorem n75_u_ccSer_coeff_eq_zero (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    (α δ b γ ε : ℤ) {σ σ' : ℂ} (hσ : ‖σ‖ = 1) (hσ' : ‖σ'‖ = 1) {n j j' : ℕ}
    (h : 2 * M * (n + 1) < j ∨ 2 * M * (n + 1) < j') :
    PowerSeries.coeff n (n75_u_ccSer α δ b γ ε σ σ' ζ j j') = 0 := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  obtain ⟨C, hC⟩ := (n75_thm183_bounds hζ hM α δ b γ ε hσ hσ').2 j j'
  have hk : n + 1 ≤ (j - 1 + M) / (2 * M) + (j' - 1 + M) / (2 * M) := by
    rcases h with h | h
    · exact (n75_u_exp_ge hM h).trans (Nat.le_add_right _ _)
    · exact (n75_u_exp_ge hM h).trans (Nat.le_add_left _ _)
  have hb : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖n75_u_gH α δ b γ ε σ σ' ζ j j' t‖ ≤ |C| * t ^ (n + 1) := by
    intro t ht ht1
    have e : n75_u_gH α δ b γ ε σ σ' ζ j j' t =
        n75_cc α δ b γ ε σ σ' (ζ * cexp (-(t : ℂ))) j j' := by
      unfold n75_u_gH n75_cc; rw [n75_zpow_eq hζ0]
    rw [e]
    exact (hC t ht ht1).trans (n75_u_pow_le ht ht1 hk)
  rw [n75_u_ccSer, PowerSeries.coeff_mk,
    taylor_coeff_eq_zero_of_bound (n75_u_gH_diff _ _ _ _ _ _ _ _ _ _) hb n (by omega), zero_div]

/-- One variable: the `t^n` coefficient of `c_j(ζe^{−t})` is `0` when `j > N(n + 1)`. -/
theorem n75_u_cSer_coeff_eq_zero (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    (α δ : ℤ) {σ : ℂ} (hσ : ‖σ‖ = 1) {n j : ℕ} (h : 2 * M * (n + 1) < j) :
    PowerSeries.coeff n (n75_u_cSer α δ σ ζ j) = 0 := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  obtain ⟨C, hC⟩ := (n75_thm183_bounds hζ hM α δ 0 1 1 hσ hσ).1 j
  have hk := n75_u_exp_ge hM h
  have hb : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖n75_u_g1 α δ σ ζ j t‖ ≤ |C| * t ^ (n + 1) := by
    intro t ht ht1
    have e : n75_u_g1 α δ σ ζ j t = n75_c α δ 0 σ (ζ * cexp (-(t : ℂ))) 0 j := by
      unfold n75_u_g1 n75_c; rw [n75_zpow_eq hζ0]
    rw [e]
    exact (hC t ht ht1).trans (n75_u_pow_le ht ht1 hk)
  rw [n75_u_cSer, PowerSeries.coeff_mk,
    taylor_coeff_eq_zero_of_bound (n75_u_g1_diff _ _ _ _ _) hb n (by omega), zero_div]

/-- The `t^n` coefficient of `Σ_{j,j′≥1} c_{j,j′}(ζe^{−t})` is that of the finite sum over
`j, j′ ≤ L`, for every `L ≥ N(n + 1)`. -/
theorem n75_u_fSer_coeff (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    (α δ b γ ε : ℤ) {σ σ' : ℂ} (hσ : ‖σ‖ = 1) (hσ' : ‖σ'‖ = 1) {n L : ℕ}
    (hL : 2 * M * (n + 1) ≤ L) :
    PowerSeries.coeff n (n75_u_fSer α δ b γ ε σ σ' ζ M) =
      ∑ p ∈ Icc 1 L ×ˢ Icc 1 L, PowerSeries.coeff n (n75_u_ccSer α δ b γ ε σ σ' ζ p.1 p.2) := by
  rw [n75_u_fSer, PowerSeries.coeff_mk]
  refine sum_subset (product_subset_product (Icc_subset_Icc le_rfl hL)
    (Icc_subset_Icc le_rfl hL)) (fun x hx hx' ↦ ?_)
  simp only [mem_product, mem_Icc, not_and_or, not_le] at hx hx'
  refine n75_u_ccSer_coeff_eq_zero hζ hM α δ b γ ε hσ hσ' ?_
  rcases hx' with (h | h) | (h | h)
  · exact absurd h (by omega)
  · exact Or.inl h
  · exact absurd h (by omega)
  · exact Or.inr h

/-- One variable: the `t^n` coefficient of `−Σ_{j≥1} c_j(ζe^{−t})` is that of the finite sum
over `j ≤ L`, for every `L ≥ N(n + 1)`. -/
theorem n75_u_iSer_coeff (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    (α δ : ℤ) {σ : ℂ} (hσ : ‖σ‖ = 1) {n L : ℕ} (hL : 2 * M * (n + 1) ≤ L) :
    PowerSeries.coeff n (n75_u_iSer α δ σ ζ M) =
      -∑ j ∈ Icc 1 L, PowerSeries.coeff n (n75_u_cSer α δ σ ζ j) := by
  rw [n75_u_iSer, PowerSeries.coeff_mk]
  congr 1
  refine sum_subset (Icc_subset_Icc le_rfl hL) (fun x hx hx' ↦ ?_)
  simp only [mem_Icc, not_and_or, not_le] at hx hx'
  rcases hx' with h | h
  · exact absurd h (by omega)
  · exact n75_u_cSer_coeff_eq_zero hζ hM α δ hσ h

lemma n75_u_coeff_PH (α δ b γ ε : ℤ) (σ σ' ζ : ℂ) (n L : ℕ) :
    iteratedDeriv n (n75_PH α δ b γ ε σ σ' ζ L) 0 / n.factorial =
      ∑ p ∈ Icc 1 L ×ˢ Icc 1 L, PowerSeries.coeff n (n75_u_ccSer α δ b γ ε σ σ' ζ p.1 p.2) := by
  rw [n75_u_PH_eq, iteratedDeriv_finset_sum _ (fun p _ ↦ n75_u_gH_diff _ _ _ _ _ _ _ _ _ _),
    sum_div]
  simp [n75_u_ccSer, PowerSeries.coeff_mk]

lemma n75_u_coeff_P1 (α δ : ℤ) (σ ζ : ℂ) (n L : ℕ) :
    iteratedDeriv n (n75_P1 α δ σ ζ L) 0 / n.factorial =
      -∑ j ∈ Icc 1 L, PowerSeries.coeff n (n75_u_cSer α δ σ ζ j) := by
  have e : n75_P1 α δ σ ζ L = fun z ↦ ∑ j ∈ Icc 1 L, (-n75_u_g1 α δ σ ζ j z) := by
    rw [n75_u_P1_eq]; funext z; rw [sum_neg_distrib]
  rw [e, iteratedDeriv_finset_sum (g := fun j z ↦ -n75_u_g1 α δ σ ζ j z) _
    (fun j _ ↦ (n75_u_g1_diff _ _ _ _ _).neg), sum_div, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [show (fun z ↦ -n75_u_g1 α δ σ ζ j z) = -n75_u_g1 α δ σ ζ j from rfl, iteratedDeriv_neg]
  simp [n75_u_cSer, PowerSeries.coeff_mk, neg_div]

/-- **The expansion of `f` has the coefficients of the formal series `Σ c_{j,j′}(ζe^{−t})`**,
given Theorem 183 (b) (`n75_H183b`): `‖f(ζe^{−t}) − Σ_{k<J} a_k t^k‖ ≤ C·t^J` with `a_k` the `t^k`
coefficient of `n75_u_fSer`. -/
theorem n75_u_expansion_fSer (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    {α δ b γ ε : ℤ} {σ σ' : ℂ} (h183 : n75_H183b M ζ α δ b γ ε σ σ') (J : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖n75_fH α δ b γ ε σ σ' (ζ * cexp (-(t : ℂ))) - ∑ k ∈ range J,
        PowerSeries.coeff k (n75_u_fSer α δ b γ ε σ σ' ζ M) * (t : ℂ) ^ k‖ ≤ C * t ^ J := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have happ : ∀ J : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖n75_fH α δ b γ ε σ σ' (ζ * cexp (-(t : ℂ))) -
        n75_PH α δ b γ ε σ σ' ζ (2 * M * J) t‖ ≤ C * t ^ J := by
    intro J
    obtain ⟨C, hC⟩ := h183 J
    exact ⟨C, fun t ht ht1 ↦ by rw [n75_PH_eq α δ b γ ε σ σ' hζ0]; exact hC t ht ht1⟩
  obtain ⟨A, hA⟩ := expansion_of_entire_approx (fun J ↦ n75_PH_diff _ _ _ _ _ _ _ _ _) happ
  have hAk : ∀ k, A k = PowerSeries.coeff k (n75_u_fSer α δ b γ ε σ σ' ζ M) := by
    intro k
    have h := expansion_coeff_eq_taylor (n75_PH_diff α δ b γ ε σ σ' ζ (2 * M * (k + 1)))
      (hA (k + 1)) (happ (k + 1)) k (Nat.lt_succ_self k)
    rw [h, n75_u_coeff_PH, n75_u_fSer, PowerSeries.coeff_mk]
  obtain ⟨C, hC⟩ := hA J
  exact ⟨C, fun t ht ht1 ↦ by simpa only [hAk] using hC t ht ht1⟩

/-- One variable, given Theorem 183 (a) (`n75_H183a`): the expansion of `I` has the coefficients
of the formal series `−Σ_j c_j(ζe^{−t})`. -/
theorem n75_u_expansion_iSer (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    {α δ : ℤ} {σ : ℂ} (h183a : n75_H183a M ζ α δ σ) (J : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖n75_I α δ 0 σ (ζ * cexp (-(t : ℂ))) 0 - ∑ k ∈ range J,
        PowerSeries.coeff k (n75_u_iSer α δ σ ζ M) * (t : ℂ) ^ k‖ ≤ C * t ^ J := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have happ1 : ∀ J : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖n75_I α δ 0 σ (ζ * cexp (-(t : ℂ))) 0 - n75_P1 α δ σ ζ (2 * M * J) t‖ ≤ C * t ^ J := by
    intro J
    obtain ⟨C, hC⟩ := h183a J
    exact ⟨C, fun t ht ht1 ↦ by
      rw [n75_P1_eq α δ σ hζ0, sub_neg_eq_add]; exact hC t ht ht1⟩
  obtain ⟨A, hA⟩ := expansion_of_entire_approx (fun J ↦ n75_P1_diff _ _ _ _ _) happ1
  have hAk : ∀ k, A k = PowerSeries.coeff k (n75_u_iSer α δ σ ζ M) := by
    intro k
    have h := expansion_coeff_eq_taylor (n75_P1_diff α δ σ ζ (2 * M * (k + 1)))
      (hA (k + 1)) (happ1 (k + 1)) k (Nat.lt_succ_self k)
    rw [h, n75_u_coeff_P1, n75_u_iSer, PowerSeries.coeff_mk]
  obtain ⟨C, hC⟩ := hA J
  exact ⟨C, fun t ht ht1 ↦ by simpa only [hAk] using hC t ht ht1⟩

/-- **v179 Theorem 184** (radial limits and expansions), at `q = ζe^{−t}`, `ζ` a primitive root of
unity of even order `N = 2M`. If `S° < 0`: (1) `f` is bounded on the radius; (2) `f(ζe^{−t}) →
f^♭(ζ) = Σ_{j,j′=1}^{M} c_{j,j′}(ζ)`; (3) `f(ζe^{−t}) = Σ_{k<J} a_k t^k + O(t^J)` for every `J`,
with `a_k` the `t^k` coefficient of the formal series `Σ_{j,j′≥1} c_{j,j′}(ζe^{−t})` in `ℂ[[t]]`
(`n75_u_fSer`); only `j, j′ ≤ N(n + 1)` enter `a_n`; (4) at `ζ = −1`:
`f^♭(−1) = 4σσ′(−1)^{(α−δ)/2+b+(γ−ε)/2}`. One variable, if `W(α) < 0`:
`I → −2·Σ_{j=1}^{M} σ^j ζ^{((α−1)j²−(δ−1)j)/2}(−ζ; ζ)_{j−1}`, with the expansion to all orders
whose coefficients are those of `−Σ_{j≥1} c_j(ζe^{−t})` (`n75_u_iSer`), only `j ≤ N(n + 1)`
entering the `t^n` coefficient.

Scope: setting of v179 as in `n75_p_thm184` (`α, γ ≥ 1` odd, `δ, ε` odd, `αγ > b²`, signs `±1`
stated as squares equal to `1`); `S°` is `n75_p_Sdeg`; the power series of `c_{j,j′}(ζe^{−t})` is
its Taylor series at `t = 0` (`n75_u_ccSer`). Nothing of the statement is left out.
[formalises: v179 Theorem 184] -/
theorem n75_u_thm184 (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    (∀ (α δ b γ ε : ℤ) (σ σ' : ℂ), 1 ≤ α → 1 ≤ γ → b ^ 2 < α * γ → Odd α → Odd δ → Odd γ →
      Odd ε → σ ^ 2 = 1 → σ' ^ 2 = 1 → n75_p_Sdeg α b γ < 0 →
      (∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → ‖n75_fH α δ b γ ε σ σ' (ζ * cexp (-(t : ℂ)))‖ ≤ C) ∧
      Tendsto (fun t : ℝ ↦ n75_fH α δ b γ ε σ σ' (ζ * cexp (-(t : ℂ)))) (𝓝[>] 0)
        (𝓝 (n75_fflat α δ b γ ε σ σ' ζ M)) ∧
      (∀ J : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖n75_fH α δ b γ ε σ σ' (ζ * cexp (-(t : ℂ))) - ∑ k ∈ range J,
          PowerSeries.coeff k (n75_u_fSer α δ b γ ε σ σ' ζ M) * (t : ℂ) ^ k‖ ≤ C * t ^ J) ∧
      (∀ n j j' : ℕ, 2 * M * (n + 1) < j ∨ 2 * M * (n + 1) < j' →
        PowerSeries.coeff n (n75_u_ccSer α δ b γ ε σ σ' ζ j j') = 0) ∧
      (∀ n L : ℕ, 2 * M * (n + 1) ≤ L → PowerSeries.coeff n (n75_u_fSer α δ b γ ε σ σ' ζ M) =
        ∑ p ∈ Icc 1 L ×ˢ Icc 1 L, PowerSeries.coeff n (n75_u_ccSer α δ b γ ε σ σ' ζ p.1 p.2)) ∧
      (ζ = -1 → n75_fflat α δ b γ ε σ σ' ζ M =
        4 * σ * σ' * (-1) ^ ((α - δ) / 2 + b + (γ - ε) / 2)) ∧
      Tendsto (fun t : ℝ ↦ n75_I α δ 0 σ (ζ * cexp (-(t : ℂ))) 0) (𝓝[>] 0)
        (𝓝 (-2 * ∑ j ∈ Icc 1 M, σ ^ j * ζ ^ n75_E0 α δ j * qPochhammer (-ζ) ζ (j - 1))) ∧
      (∀ J : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖n75_I α δ 0 σ (ζ * cexp (-(t : ℂ))) 0 - ∑ k ∈ range J,
          PowerSeries.coeff k (n75_u_iSer α δ σ ζ M) * (t : ℂ) ^ k‖ ≤ C * t ^ J)) ∧
    (∀ (α δ : ℤ) (σ : ℂ), 1 ≤ α → Odd α → Odd δ → σ ^ 2 = 1 → n75_Walpha α < 0 →
      Tendsto (fun t : ℝ ↦ n75_I α δ 0 σ (ζ * cexp (-(t : ℂ))) 0) (𝓝[>] 0)
        (𝓝 (-2 * ∑ j ∈ Icc 1 M, σ ^ j * ζ ^ n75_E0 α δ j * qPochhammer (-ζ) ζ (j - 1))) ∧
      (∀ J : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖n75_I α δ 0 σ (ζ * cexp (-(t : ℂ))) 0 - ∑ k ∈ range J,
          PowerSeries.coeff k (n75_u_iSer α δ σ ζ M) * (t : ℂ) ^ k‖ ≤ C * t ^ J) ∧
      (∀ n j : ℕ, 2 * M * (n + 1) < j → PowerSeries.coeff n (n75_u_cSer α δ σ ζ j) = 0) ∧
      (∀ n L : ℕ, 2 * M * (n + 1) ≤ L → PowerSeries.coeff n (n75_u_iSer α δ σ ζ M) =
        -∑ j ∈ Icc 1 L, PowerSeries.coeff n (n75_u_cSer α δ σ ζ j))) := by
  refine ⟨fun α δ b γ ε σ σ' hα1 hγ1 hb hα hδ hγ hε hσ hσ' hS ↦ ?_,
    fun α δ σ hα1 hα hδ hσ hW ↦ ?_⟩
  · obtain ⟨h1, h2, -, h4, h5, -⟩ :=
      (n75_p_thm184 hζ hM).1 α δ b γ ε σ σ' hα1 hγ1 hb hα hδ hγ hε hσ hσ' hS
    have h183 := n75_p_thm183b hζ hM hα1 hγ1 hb hα hδ hγ hε hσ hσ' hS
    have h183a := n75_m_thm183a hζ hM hα1 hα hδ hσ ((n75_p_Walpha_le_Sdeg α b γ).trans_lt hS)
    have nσ := n75_p_norm_sign hσ
    have nσ' := n75_p_norm_sign hσ'
    exact ⟨h1, h2, n75_u_expansion_fSer hζ hM h183,
      fun n j j' h ↦ n75_u_ccSer_coeff_eq_zero hζ hM α δ b γ ε nσ nσ' h,
      fun n L hL ↦ n75_u_fSer_coeff hζ hM α δ b γ ε nσ nσ' hL, h4, h5,
      n75_u_expansion_iSer hζ hM h183a⟩
  · obtain ⟨h1, -⟩ := (n75_p_thm184 hζ hM).2 α δ σ hα1 hα hδ hσ hW
    have h183a := n75_m_thm183a hζ hM hα1 hα hδ hσ hW
    have nσ := n75_p_norm_sign hσ
    exact ⟨h1, n75_u_expansion_iSer hζ hM h183a,
      fun n j h ↦ n75_u_cSer_coeff_eq_zero hζ hM α δ nσ h,
      fun n L hL ↦ n75_u_iSer_coeff hζ hM α δ nσ hL⟩

end MockTheta.N75
