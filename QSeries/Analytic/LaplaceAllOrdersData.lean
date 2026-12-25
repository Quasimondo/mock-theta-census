module

public import QSeries.Analytic.LaplaceAllOrders
public import QSeries.Analytic.TaylorBall
public import QSeries.Analytic.BoundaryTaylor
import Mathlib.Tactic

/-!
# Data for the all-orders Laplace method: Taylor coefficients, rotation, exponential amplitudes

Three generic inputs for `lao_laplace_all_orders` (`QSeries.Analytic.LaplaceAllOrders`):

* `n63_g_taylor_dir`: for `g` holomorphic on `|w − w₀| ≤ R` with `|g| ≤ M` there, a unit `d` and
  real `|s| ≤ R/2`: `|g(w₀ + sd) − Σ_{j<n} g⁽ʲ⁾(w₀)dʲ/j!·sʲ| ≤ 2M(|s|/R)ⁿ`, and
  `n63_g_coef_le`: `|g⁽ʲ⁾(w₀)dʲ/j!| ≤ M/Rʲ` (Cauchy's estimates);
* `n63_g_lao_coeff_rotate`: the coefficients `lao_coeff N A₂ A B k` do not change under
  `A₂ ↦ A₂d²`, `A_j ↦ A_j dʲ`, `B_{m,l} ↦ B_{m,l}dˡ` (`d ≠ 0`): only even total degrees enter;
* the exponential of a odd power series `S(τ) = Σ_{j<N} c_j τ^{2j+1}` (`n63_g_ser`): the
  coefficients `n63_g_ampc N c m` (the sum over `g : Fin p → Fin N`, `p < N`, with
  `Σ(2gᵢ + 1) = m` of `∏ c_{gᵢ}/p!`) satisfy (`n63_g_exp_ampc`)
  `|e^{S(τ) + ρ} − Σ_{m<N} a_m τ^m| ≤ C(|τ|^N + |ρ|)` for `|τ|, |ρ| ≤ 1`, uniformly in `c` with
  `|c_j| ≤ L`; `a₀ = 1`, `a₁ = c₀` (`n63_g_ampc_zero`, `n63_g_ampc_one`), and `a_m` is
  holomorphic in a parameter if the `c_j` are (`n63_g_ampc_differentiableAt`).
-/

@[expose] public section

open Complex Set Filter Metric

noncomputable section

namespace QSeries.Analytic

/-! ### Taylor polynomials along a direction -/

/-- **Taylor along a direction**: `g` holomorphic on the closed disc `|w − w₀| ≤ R` with
`|g| ≤ M` there, `|d| = 1`, `|s| ≤ R/2`. -/
theorem n63_g_taylor_dir {g : ℂ → ℂ} {w₀ d : ℂ} {R M : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (closedBall w₀ R)) (hM : ∀ z ∈ closedBall w₀ R, ‖g z‖ ≤ M)
    (hd : ‖d‖ = 1) (n : ℕ) {s : ℝ} (hs : |s| ≤ R / 2) :
    ‖g (w₀ + s * d) - ∑ j ∈ Finset.range n,
        iteratedDeriv j g w₀ * d ^ j / (j.factorial : ℂ) * (s : ℂ) ^ j‖ ≤
      2 * M * (|s| / R) ^ n := by
  set f : ℂ → ℂ := fun z ↦ g (w₀ + z) with hf
  have hfd : DifferentiableOn ℂ f (closedBall 0 R) := by
    refine hg.comp (by fun_prop) fun z hz ↦ ?_
    rw [mem_closedBall, dist_eq_norm] at hz ⊢
    simpa using hz
  have hfB : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ M := fun z hz ↦ by
    refine hM _ ?_
    rw [mem_closedBall, dist_eq_norm]
    rw [mem_sphere, dist_eq_norm, sub_zero] at hz
    simp [hz]
  have hz : ‖(s : ℂ) * d‖ ≤ R / 2 := by
    rw [norm_mul, hd, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hs
  have h := norm_sub_taylor_le_of_sphere hR hfd hfB n hz
  have hit : ∀ j, iteratedDeriv j f 0 = iteratedDeriv j g w₀ := fun j ↦ by
    have := congrFun (iteratedDeriv_comp_const_add j g w₀) 0
    simpa [hf] using this
  simp only [hit] at h
  rw [norm_mul, hd, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
  convert h using 3
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_pow]; ring

/-- **Cauchy's estimate for the Taylor coefficients**: `|g⁽ʲ⁾(w₀)dʲ/j!| ≤ M/Rʲ`. -/
theorem n63_g_coef_le {g : ℂ → ℂ} {w₀ d : ℂ} {R M : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (closedBall w₀ R)) (hM : ∀ z ∈ closedBall w₀ R, ‖g z‖ ≤ M)
    (hd : ‖d‖ = 1) (j : ℕ) :
    ‖iteratedDeriv j g w₀ * d ^ j / (j.factorial : ℂ)‖ ≤ M / R ^ j := by
  have h := norm_iteratedDeriv_le_of_closedBall hg hR subset_rfl hM j
  have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  rw [norm_div, norm_mul, norm_pow, hd, one_pow, mul_one, Complex.norm_natCast,
    div_le_iff₀ hf]
  calc ‖iteratedDeriv j g w₀‖ ≤ j.factorial * M / R ^ j := h
    _ = M / R ^ j * j.factorial := by ring

/-! ### Rotation invariance of the Laplace coefficients -/

/-- **Rotation**: `lao_coeff` is unchanged under `A₂ ↦ A₂d²`, `A_j ↦ A_j dʲ`,
`B_{m,l} ↦ B_{m,l}dˡ`. -/
theorem n63_g_lao_coeff_rotate (N : ℕ) (A2 : ℂ) (A : ℕ → ℂ) (B : ℕ → ℕ → ℂ) {d : ℂ}
    (hd : d ≠ 0) (k : ℕ) :
    lao_coeff N (A2 * d ^ 2) (fun j ↦ A j * d ^ j) (fun m l ↦ B m l * d ^ l) k =
      lao_coeff N A2 A B k := by
  unfold lao_coeff
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
  by_cases hc : Even (l + lao_jsum f) ∧ lao_kidx m l p f = k
  · rw [if_pos hc, if_pos hc]
    obtain ⟨q, hq⟩ := hc.1
    have hq2 : (l + lao_jsum f) / 2 = q := by omega
    have hprod : ∏ i, A ((f i : ℕ) + 3) * d ^ ((f i : ℕ) + 3) =
        (∏ i, A ((f i : ℕ) + 3)) * d ^ lao_jsum f := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, lao_jsum]
    unfold lao_term
    rw [hprod, hq2]
    have hdq : d ^ l * d ^ lao_jsum f = (d ^ 2) ^ q := by
      rw [← pow_add, ← pow_mul, hq]; ring_nf
    have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
    have e : (-1 / (A2 * d ^ 2)) ^ q = (-1 / A2) ^ q * ((d ^ 2) ^ q)⁻¹ := by
      rw [← inv_pow, ← mul_pow]; congr 1; field_simp
    rw [e]
    have hdq0 : (d ^ 2) ^ q ≠ 0 := pow_ne_zero _ hd2
    calc B m l * d ^ l / (p.factorial : ℂ) * ((∏ i, A ((f i : ℕ) + 3)) * d ^ lao_jsum f) *
          ((l + lao_jsum f - 1).doubleFactorial : ℂ) * ((-1 / A2) ^ q * ((d ^ 2) ^ q)⁻¹)
        = B m l / (p.factorial : ℂ) * (∏ i, A ((f i : ℕ) + 3)) *
          ((l + lao_jsum f - 1).doubleFactorial : ℂ) * (-1 / A2) ^ q *
          ((d ^ l * d ^ lao_jsum f) * ((d ^ 2) ^ q)⁻¹) := by ring
      _ = _ := by rw [hdq, mul_inv_cancel₀ hdq0]; ring
  · rw [if_neg hc, if_neg hc]

/-! ### The exponential of an odd power series -/

/-- The degree `Σᵢ (2gᵢ + 1)` of the monomial `∏ c_{gᵢ}τ^{2gᵢ+1}`. -/
def n63_g_deg {p n : ℕ} (g : Fin p → Fin n) : ℕ := ∑ i, (2 * (g i : ℕ) + 1)

/-- The odd power series `S(τ) = Σ_{j<N} c_j τ^{2j+1}`. -/
def n63_g_ser (N : ℕ) (c : ℕ → ℂ) (τ : ℂ) : ℂ :=
  ∑ j ∈ Finset.range N, c j * τ ^ (2 * j + 1)

/-- The coefficient of `τ^m` in `Σ_{p<N} S(τ)^p/p!`, `S = n63_g_ser N c`. -/
def n63_g_ampc (N : ℕ) (c : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ p ∈ Finset.range N, ∑ g : Fin p → Fin N,
    if n63_g_deg g = m then (∏ i, c (g i)) / (p.factorial : ℂ) else 0

lemma n63_g_deg_ge {p n : ℕ} (g : Fin p → Fin n) : p ≤ n63_g_deg g := by
  unfold n63_g_deg
  calc p = ∑ _i : Fin p, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by omega

lemma n63_g_ser_pow (N : ℕ) (c : ℕ → ℂ) (τ : ℂ) (p : ℕ) :
    n63_g_ser N c τ ^ p = ∑ g : Fin p → Fin N, (∏ i, c (g i)) * τ ^ n63_g_deg g := by
  have e : n63_g_ser N c τ = ∑ j : Fin N, c j * τ ^ (2 * (j : ℕ) + 1) := by
    rw [n63_g_ser, ← Fin.sum_univ_eq_sum_range (fun j ↦ c j * τ ^ (2 * j + 1))]
  rw [e, Finset.sum_pow', Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, n63_g_deg]

lemma n63_g_norm_ser_le {N : ℕ} {L : ℝ} {c : ℕ → ℂ} (hc : ∀ j < N, ‖c j‖ ≤ L) {τ : ℂ}
    (hτ : ‖τ‖ ≤ 1) : ‖n63_g_ser N c τ‖ ≤ N * L * ‖τ‖ := by
  unfold n63_g_ser
  refine (norm_sum_le _ _).trans ?_
  have : ∀ j ∈ Finset.range N, ‖c j * τ ^ (2 * j + 1)‖ ≤ L * ‖τ‖ := fun j hj ↦ by
    rw [norm_mul, norm_pow, pow_succ]
    have h1 : ‖τ‖ ^ (2 * j) ≤ 1 := pow_le_one₀ (norm_nonneg _) hτ
    have := hc j (Finset.mem_range.1 hj)
    have hL : 0 ≤ L := (norm_nonneg _).trans this
    calc ‖c j‖ * (‖τ‖ ^ (2 * j) * ‖τ‖) ≤ L * (1 * ‖τ‖) := by gcongr
      _ = L * ‖τ‖ := by ring
  refine (Finset.sum_le_sum this).trans ?_
  simp [mul_assoc]

/-- `Σ_{m<N} a_m τ^m = Σ_{p<N} Σ_g [deg g < N]·∏c/p!·τ^{deg g}`. -/
lemma n63_g_sum_ampc (N : ℕ) (c : ℕ → ℂ) (τ : ℂ) :
    ∑ m ∈ Finset.range N, n63_g_ampc N c m * τ ^ m =
      ∑ p ∈ Finset.range N, ∑ g : Fin p → Fin N,
        if n63_g_deg g < N then (∏ i, c (g i)) / (p.factorial : ℂ) * τ ^ n63_g_deg g
        else 0 := by
  simp only [n63_g_ampc, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq (Finset.range N) (n63_g_deg g)
    (fun m ↦ (∏ i, c (g i)) / (p.factorial : ℂ) * τ ^ m)]
  simp only [Finset.mem_range]

/-- **The exponential of an odd power series to order `N`**: uniformly in `c` with
`|c_j| ≤ L`, `|e^{S(τ) + ρ} − Σ_{m<N} a_m τ^m| ≤ C(|τ|^N + |ρ|)` for `|τ|, |ρ| ≤ 1`. -/
theorem n63_g_exp_ampc (N : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℕ → ℂ, (∀ j < N, ‖c j‖ ≤ L) → ∀ τ ρ : ℂ, ‖τ‖ ≤ 1 → ‖ρ‖ ≤ 1 →
      ‖cexp (n63_g_ser N c τ + ρ) - ∑ m ∈ Finset.range N, n63_g_ampc N c m * τ ^ m‖ ≤
        C * (‖τ‖ ^ N + ‖ρ‖) := by
  set Λ : ℝ := N * L with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  set C3 : ℝ := ∑ p ∈ Finset.range N, ((N : ℝ) * L) ^ p with hC3
  have hC30 : 0 ≤ C3 := Finset.sum_nonneg fun p _ ↦ by positivity
  refine ⟨Real.exp Λ * Real.exp 1 + Λ ^ N * Real.exp Λ + C3, by positivity,
    fun c hc τ ρ hτ hρ ↦ ?_⟩
  set S := n63_g_ser N c τ with hS
  have hSn : ‖S‖ ≤ Λ * ‖τ‖ := n63_g_norm_ser_le hc hτ
  have hSΛ : ‖S‖ ≤ Λ := hSn.trans (by nlinarith [norm_nonneg τ])
  have hτN : 0 ≤ ‖τ‖ ^ N := by positivity
  have hρ0 : 0 ≤ ‖ρ‖ := norm_nonneg _
  have split : cexp (S + ρ) - ∑ m ∈ Finset.range N, n63_g_ampc N c m * τ ^ m =
      cexp S * (cexp ρ - 1) +
      (cexp S - ∑ p ∈ Finset.range N, S ^ p / (p.factorial : ℂ)) +
      (∑ p ∈ Finset.range N, S ^ p / (p.factorial : ℂ) -
        ∑ m ∈ Finset.range N, n63_g_ampc N c m * τ ^ m) := by
    rw [Complex.exp_add]; ring
  -- the three pieces
  have h1 : ‖cexp S * (cexp ρ - 1)‖ ≤ Real.exp Λ * Real.exp 1 * ‖ρ‖ := by
    rw [norm_mul]
    have e1 : ‖cexp S‖ ≤ Real.exp Λ :=
      (Complex.norm_exp_le_exp_norm S).trans (Real.exp_le_exp.2 hSΛ)
    have e2 : ‖cexp ρ - 1‖ ≤ ‖ρ‖ * Real.exp 1 := by
      have := Complex.norm_exp_sub_sum_le_norm_mul_exp ρ 1
      simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, pow_one] at this
      exact this.trans (by gcongr)
    calc ‖cexp S‖ * ‖cexp ρ - 1‖ ≤ Real.exp Λ * (‖ρ‖ * Real.exp 1) := by gcongr
      _ = _ := by ring
  have h2 : ‖cexp S - ∑ p ∈ Finset.range N, S ^ p / (p.factorial : ℂ)‖ ≤
      Λ ^ N * Real.exp Λ * ‖τ‖ ^ N := by
    refine (Complex.norm_exp_sub_sum_le_norm_mul_exp S N).trans ?_
    calc ‖S‖ ^ N * Real.exp ‖S‖ ≤ (Λ * ‖τ‖) ^ N * Real.exp Λ := by
          gcongr
      _ = _ := by rw [mul_pow]; ring
  have h3 : ‖∑ p ∈ Finset.range N, S ^ p / (p.factorial : ℂ) -
      ∑ m ∈ Finset.range N, n63_g_ampc N c m * τ ^ m‖ ≤ C3 * ‖τ‖ ^ N := by
    rw [n63_g_sum_ampc, ← Finset.sum_sub_distrib]
    have e : ∀ p ∈ Finset.range N, S ^ p / (p.factorial : ℂ) -
        (∑ g : Fin p → Fin N, if n63_g_deg g < N then
          (∏ i, c (g i)) / (p.factorial : ℂ) * τ ^ n63_g_deg g else 0) =
        ∑ g : Fin p → Fin N, if n63_g_deg g < N then 0 else
          (∏ i, c (g i)) / (p.factorial : ℂ) * τ ^ n63_g_deg g := by
      intro p _
      rw [hS, n63_g_ser_pow, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl e]
    refine (norm_sum_le _ _).trans ?_
    rw [hC3, Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ g : Fin p → Fin N, ‖if n63_g_deg g < N then (0 : ℂ) else
        (∏ i, c (g i)) / (p.factorial : ℂ) * τ ^ n63_g_deg g‖ ≤ L ^ p * ‖τ‖ ^ N := by
      intro g
      split_ifs with hg
      · rw [norm_zero]; positivity
      · rw [norm_mul, norm_div, Complex.norm_natCast, norm_pow]
        have hf : (1 : ℝ) ≤ p.factorial := by exact_mod_cast Nat.factorial_pos p
        have hpr : ‖∏ i, c (g i)‖ ≤ L ^ p := by
          rw [norm_prod]
          calc ∏ i, ‖c (g i)‖ ≤ ∏ _i : Fin p, L :=
                Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) (fun i _ ↦ hc _ (g i).2)
            _ = L ^ p := by simp
        have hτp : ‖τ‖ ^ n63_g_deg g ≤ ‖τ‖ ^ N :=
          pow_le_pow_of_le_one (norm_nonneg _) hτ (by omega)
        calc ‖∏ i, c (g i)‖ / (p.factorial : ℝ) * ‖τ‖ ^ n63_g_deg g ≤ L ^ p / 1 * ‖τ‖ ^ N := by
              gcongr
          _ = L ^ p * ‖τ‖ ^ N := by ring
    refine (Finset.sum_le_sum fun g _ ↦ hterm g).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul, mul_pow]
    push_cast; ring_nf; exact le_rfl
  rw [split]
  calc _ ≤ ‖cexp S * (cexp ρ - 1)‖ +
        ‖cexp S - ∑ p ∈ Finset.range N, S ^ p / (p.factorial : ℂ)‖ +
        ‖∑ p ∈ Finset.range N, S ^ p / (p.factorial : ℂ) -
          ∑ m ∈ Finset.range N, n63_g_ampc N c m * τ ^ m‖ := norm_add₃_le
    _ ≤ Real.exp Λ * Real.exp 1 * ‖ρ‖ + Λ ^ N * Real.exp Λ * ‖τ‖ ^ N + C3 * ‖τ‖ ^ N := by
        gcongr
    _ ≤ _ := by
        have : 0 ≤ Real.exp Λ * Real.exp 1 * ‖τ‖ ^ N := by positivity
        have : 0 ≤ (Λ ^ N * Real.exp Λ + C3) * ‖ρ‖ := by positivity
        nlinarith

/-- `a₀ = 1` (`N ≥ 1`). -/
theorem n63_g_ampc_zero {N : ℕ} (hN : 1 ≤ N) (c : ℕ → ℂ) : n63_g_ampc N c 0 = 1 := by
  rw [n63_g_ampc, Finset.sum_eq_single 0]
  · rw [Fintype.sum_unique]; simp [n63_g_deg]
  · intro p _ hp
    refine Finset.sum_eq_zero fun g _ ↦ if_neg ?_
    have := n63_g_deg_ge g; omega
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- `a₁ = c₀` (`N ≥ 2`). -/
theorem n63_g_ampc_one {N : ℕ} (hN : 2 ≤ N) (c : ℕ → ℂ) : n63_g_ampc N c 1 = c 0 := by
  rw [n63_g_ampc, Finset.sum_eq_single 1]
  · rw [Finset.sum_eq_single (fun _ ↦ ⟨0, by omega⟩)]
    · simp [n63_g_deg]
    · intro g _ hg
      refine if_neg fun h ↦ hg ?_
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      simp only [n63_g_deg, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h
      exact Fin.ext (by simp; omega)
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro p _ hp
    refine Finset.sum_eq_zero fun g _ ↦ if_neg fun h ↦ ?_
    have hge := n63_g_deg_ge g
    rcases Nat.lt_or_ge p 1 with h0 | h0
    · have : p = 0 := by omega
      subst this; simp [n63_g_deg] at h
    · have : 2 ≤ p := by omega
      have : n63_g_deg g ≥ 2 := le_trans this hge
      omega
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- `a_m` is holomorphic in a parameter if the `c_j` are. -/
theorem n63_g_ampc_differentiableAt (N : ℕ) {c : ℕ → ℂ → ℂ} {w : ℂ}
    (hc : ∀ j, DifferentiableAt ℂ (c j) w) (m : ℕ) :
    DifferentiableAt ℂ (fun v ↦ n63_g_ampc N (fun j ↦ c j v) m) w := by
  unfold n63_g_ampc
  refine DifferentiableAt.fun_sum fun p _ ↦ DifferentiableAt.fun_sum fun g _ ↦ ?_
  split_ifs
  · exact (DifferentiableAt.fun_finsetProd fun i _ ↦ hc (g i)).div_const _
  · exact differentiableAt_const _

end QSeries.Analytic
