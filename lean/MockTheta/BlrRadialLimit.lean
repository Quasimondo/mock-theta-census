module

public import MockTheta.BlrRadialInt
import Mathlib

/-!
# BLR `k = 1` paper, Theorem 1.6 (v250 Theorem 275 (2), (3)): radial limits of the double sums

For a primitive `m`-th root of unity `ζ` and `Q = ζ e^{−t}`, `t → 0⁺`:

* `T_δ(1; Q) → 2 Λ_δ(1)` (the rows `a ≤ m` give `Λ_δ`, the columns `b ≤ m` a second copy by the
  symmetry `a ↔ b`, the rest tends to `0`);
* `T_δ(x; Q) → Λ_δ(x)` for `‖x‖ < 1` (the columns tend to `0`);

where `Λ_δ(x) = Σ_{a=1}^m x^{a−1+δ} ζ^{−a(a−1+δ)} (ζ; ζ)_{a−1}`. Hence for the double sums
`P₁ = −T₀/2` and `P₃ = ((Q; Q)_∞ − T₁)/2` of the paper's Theorem 1.2:
`P₁(ζ e^{−t}) → −F₁(ζ⁻¹)` and `P₃(ζ e^{−t}) → F₃(ζ⁻¹)`.
-/

@[expose] public section

namespace MockTheta.BlrRadial

open Filter Topology Finset

/-- `λ_i = ζ^{−(i+1)(i+δ)} (ζ; ζ)_i`, the limit of the row `a = i + 1`. -/
noncomputable def bld_lam (δ : ℕ) (ζ : ℂ) (i : ℕ) : ℂ :=
  (ζ ^ ((i + 1) * (i + δ)))⁻¹ * ∏ k ∈ range i, (1 - ζ ^ (k + 1))

/-- `Λ_δ(x) = Σ_{a=1}^m x^{a−1+δ} ζ^{−a(a−1+δ)} (ζ; ζ)_{a−1}` (here `a = i + 1`). -/
noncomputable def bld_Lam (δ m : ℕ) (ζ x : ℂ) : ℂ := ∑ i ∈ range m, x ^ (i + δ) * bld_lam δ ζ i

/-- `F₁(ζ⁻¹) = Σ_{n<m} ζ^{−n(n+1)} (ζ; ζ)_n`: the terms of `F₁(q) = Σ_n q^{n+1} (q⁻¹; q⁻¹)_n`
at `q = ζ⁻¹` are `ζ^{−n(n+1)} (ζ; ζ)_n`, which vanish for `n ≥ m`. -/
noncomputable def bld_F1inv (m : ℕ) (ζ : ℂ) : ℂ :=
  ∑ n ∈ range m, (ζ ^ (n * (n + 1)))⁻¹ * ∏ k ∈ range n, (1 - ζ ^ (k + 1))

/-- `F₃(ζ⁻¹) = −Σ_{n=1}^m ζ^{−n²} (ζ; ζ)_{n−1}` (the terms of `F₃` at `q = ζ⁻¹`). -/
noncomputable def bld_F3inv (m : ℕ) (ζ : ℂ) : ℂ :=
  -∑ n ∈ range m, (ζ ^ ((n + 1) ^ 2))⁻¹ * ∏ k ∈ range n, (1 - ζ ^ (k + 1))

variable {m : ℕ} {ζ : ℂ}

lemma bld_tendsto_eps (hm : 0 < m) (K : ℕ) : Tendsto (bld_eps K m) (𝓝[>] 0) (𝓝 0) := by
  have h := (bld_tendsto_pow_exp K (show (0 : ℝ) < (1 / 2) ^ m / m ^ 2 by positivity)).const_mul
    (2 ^ K)
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have : (0 : ℝ) < t := ht
    unfold bld_eps; positivity
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have h1t : 1 ≤ 1 / t := by rw [le_div_iff₀ ht.1]; linarith [ht.2]
    unfold bld_eps
    calc (1 + 1 / t) ^ K * Real.exp (-((1 / 2) ^ m / (m ^ 2 * t)))
        ≤ (2 * (1 / t)) ^ K * Real.exp (-((1 / 2) ^ m / (m ^ 2 * t))) := by
          gcongr; linarith
      _ = _ := by rw [div_div, mul_pow]; ring

lemma bld_tendsto_pinf (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun t ↦ bld_pinf (bld_Q ζ t) n) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K, hK⟩ := bld_pinf_split hm hζ
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := (bld_tendsto_pow_exp 0 (show (0 : ℝ) < Real.exp (-1) / m ^ 2 by positivity)).const_mul
    (2 ^ K)
  have h := h1.add (bld_tendsto_eps hm K)
  rw [mul_zero, zero_add] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (m * n) by positivity)] with t ht
  refine (hK t ht.1 n hn).trans (add_le_add ?_ le_rfl)
  have : t * (m * n) < 1 := by have := ht.2; rwa [lt_div_iff₀ (by positivity)] at this
  have hle : Real.exp (-1) / m ^ 2 / t ≤ Real.exp (-(m * n * t)) / (m ^ 2 * t) := by
    rw [div_div]
    have := ht.1
    gcongr
    nlinarith
  rw [pow_zero, one_mul]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hle)) (by positivity)

lemma bld_tendsto_g (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) (δ i j : ℕ) :
    Tendsto (fun t ↦ bld_g δ (bld_Q ζ t) i j) (𝓝[>] 0) (𝓝 0) := by
  have := ((bld_tendsto_Q (ζ := ζ)).pow ((i + 1) * (j + 1))).mul
    (bld_tendsto_pinf hm hζ (n := i + j + 2 + δ) (by omega))
  rw [mul_zero] at this
  exact this

lemma bld_Q_ne_zero (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) (t : ℝ) : bld_Q ζ t ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [bld_norm_Q hm hζ]; exact (Real.exp_pos _).ne')

/-- The rows: `ρ_a(ζ e^{−t}) → ζ^{−a(a−1+δ)} (ζ; ζ)_{a−1}`. -/
lemma bld_tendsto_row (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) (δ i : ℕ) :
    Tendsto (fun t ↦ bld_row δ (bld_Q ζ t) i) (𝓝[>] 0) (𝓝 (bld_lam δ ζ i)) := by
  have hQ := bld_tendsto_Q (ζ := ζ)
  have hz : ζ ≠ 0 := hζ.ne_zero hm.ne'
  have hP : Tendsto (fun t ↦ ∏ k ∈ range i, (1 - bld_Q ζ t ^ (k + 1))) (𝓝[>] 0)
      (𝓝 (∏ k ∈ range i, (1 - ζ ^ (k + 1)))) :=
    tendsto_finsetProd (range i) fun k _ ↦ tendsto_const_nhds.sub (hQ.pow (k + 1))
  have hS : Tendsto (fun t ↦ ∑ r ∈ range (i + 1 + δ),
      bld_Q ζ t ^ ((i + 1) * r) * bld_pinf (bld_Q ζ t) (r + 1)) (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_finsetSum (range (i + 1 + δ)) fun r _ ↦
      (hQ.pow ((i + 1) * r)).mul (bld_tendsto_pinf hm hζ (n := r + 1) (by omega))
    simpa using this
  have hlim := ((hQ.pow ((i + 1) * (i + δ))).inv₀ (pow_ne_zero _ hz)).mul (hP.sub hS)
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [← bld_row_eq (bld_norm_Q_lt hm hζ ht) δ i, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ (bld_Q_ne_zero hm hζ t)), one_mul]

/-- The columns tend to `0` when `‖x‖ < 1`. -/
lemma bld_V_small (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) (δ : ℕ) {x : ℂ} (hx : ‖x‖ < 1) :
    Tendsto (fun t ↦ ∑' i : ℕ, x ^ (i + m + δ) * ∑ j ∈ range m, bld_g δ (bld_Q ζ t) (i + m) j)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K, hK⟩ := bld_pinf_split hm hζ
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] (0 : ℝ))
    (f := fun t i ↦ x ^ (i + m + δ) * ∑ j ∈ range m, bld_g δ (bld_Q ζ t) (i + m) j)
    (g := fun _ : ℕ ↦ (0 : ℂ)) (bound := fun i : ℕ ↦ ‖x‖ ^ i * (m * (2 ^ K + 1)))
    ((summable_geometric_of_lt_one (norm_nonneg _) hx).mul_right _) (fun i ↦ ?_) ?_
  · simpa using h
  · have := tendsto_const_nhds (x := x ^ (i + m + δ)) |>.mul
      (tendsto_finsetSum (range m) fun j _ ↦ bld_tendsto_g hm hζ δ (i + m) j)
    simpa using this
  · filter_upwards [self_mem_nhdsWithin, (bld_tendsto_eps hm K).eventually (Iic_mem_nhds one_pos)]
      with t ht he i
    have ht' : (0 : ℝ) < t := ht
    have hQ1 := bld_norm_Q_lt hm hζ ht'
    have hg : ∀ j, ‖bld_g δ (bld_Q ζ t) (i + m) j‖ ≤ 2 ^ K + 1 := fun j ↦ by
      rw [bld_g, norm_mul, norm_pow]
      refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hQ1.le)).trans ?_
      refine (hK t ht' _ (by omega)).trans (add_le_add ?_ he)
      have : Real.exp (-(Real.exp (-(m * ((i + m + j + 2 + δ : ℕ) : ℝ) * t)) / (m ^ 2 * t))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have : 0 ≤ Real.exp (-(m * ((i + m + j + 2 + δ : ℕ) : ℝ) * t)) / (m ^ 2 * t) := by
            positivity
          linarith)
      calc 2 ^ K * Real.exp (-(Real.exp (-(m * ((i + m + j + 2 + δ : ℕ) : ℝ) * t)) / (m ^ 2 * t)))
          ≤ 2 ^ K * 1 := by gcongr
        _ = 2 ^ K := mul_one _
    rw [norm_mul, norm_pow]
    have hs : ‖∑ j ∈ range m, bld_g δ (bld_Q ζ t) (i + m) j‖ ≤ m * (2 ^ K + 1) := by
      refine (norm_sum_le _ _).trans ?_
      have := sum_le_card_nsmul (range m) _ _ fun j _ ↦ hg j
      simp only [card_range, nsmul_eq_mul] at this
      exact this
    have hxp : ‖x‖ ^ (i + m + δ) ≤ ‖x‖ ^ i :=
      pow_le_pow_of_le_one (norm_nonneg _) hx.le (by omega)
    exact mul_le_mul hxp hs (norm_nonneg _) (by positivity)

lemma bld_I_tendsto (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) (δ : ℕ) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    Tendsto (fun t ↦ ∑' p : ℕ × ℕ, x ^ (p.1 + m + δ) * bld_g δ (bld_Q ζ t) (p.1 + m) (p.2 + m))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨F, hF, hFb⟩ := bld_interior hm hζ δ
  refine squeeze_zero_norm' ?_ hF
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
  exact hFb t ht.1 ht.2 x hx

lemma bld_H_tendsto (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) (δ : ℕ) (x : ℂ) :
    Tendsto (fun t ↦ ∑ i ∈ range m, x ^ (i + δ) * bld_row δ (bld_Q ζ t) i) (𝓝[>] 0)
      (𝓝 (bld_Lam δ m ζ x)) :=
  tendsto_finsetSum _ fun i _ ↦ tendsto_const_nhds.mul (bld_tendsto_row hm hζ δ i)

/-- **The radial limit at `x = 1`**: `T_δ(1; ζ e^{−t}) → 2 Λ_δ(1)`. -/
theorem bld_T_tendsto_one (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) (δ : ℕ) :
    Tendsto (fun t ↦ bld_T δ 1 (bld_Q ζ t)) (𝓝[>] 0) (𝓝 (2 * bld_Lam δ m ζ 1)) := by
  have hR : Tendsto (fun t ↦ ∑ j ∈ range m, bld_row δ (bld_Q ζ t) j) (𝓝[>] 0)
      (𝓝 (bld_Lam δ m ζ 1)) := by
    have := tendsto_finsetSum (range m) fun j _ ↦ bld_tendsto_row hm hζ δ j
    simpa [bld_Lam] using this
  have hC : Tendsto (fun t ↦ ∑ j ∈ range m, ∑ i ∈ range m, bld_g δ (bld_Q ζ t) j i) (𝓝[>] 0)
      (𝓝 0) := by
    have := tendsto_finsetSum (range m) fun j _ ↦
      tendsto_finsetSum (range m) fun i _ ↦ bld_tendsto_g hm hζ δ j i
    simpa using this
  have h := ((bld_H_tendsto hm hζ δ 1).add (hR.sub hC)).add
    (bld_I_tendsto hm hζ δ (x := 1) (by simp))
  rw [sub_zero, add_zero, ← two_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hQ1 := bld_norm_Q_lt hm hζ ht
  rw [bld_T_split hQ1 (by simp) m, bld_V_one hQ1 m]

/-- **The radial limit for `‖x‖ < 1`**: `T_δ(x; ζ e^{−t}) → Λ_δ(x)`. -/
theorem bld_T_tendsto_small (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) (δ : ℕ) {x : ℂ}
    (hx : ‖x‖ < 1) :
    Tendsto (fun t ↦ bld_T δ x (bld_Q ζ t)) (𝓝[>] 0) (𝓝 (bld_Lam δ m ζ x)) := by
  have h := ((bld_H_tendsto hm hζ δ x).add (bld_V_small hm hζ δ hx)).add
    (bld_I_tendsto hm hζ δ hx.le)
  rw [add_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [bld_T_split (bld_norm_Q_lt hm hζ ht) hx.le m]

lemma bld_Lam0_one : bld_Lam 0 m ζ 1 = bld_F1inv m ζ := by
  unfold bld_Lam bld_lam bld_F1inv
  refine sum_congr rfl fun i _ ↦ ?_
  rw [one_pow, one_mul, add_zero, mul_comm (i + 1) i]

lemma bld_Lam1_one : bld_Lam 1 m ζ 1 = -bld_F3inv m ζ := by
  unfold bld_Lam bld_lam bld_F3inv
  rw [neg_neg]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [one_pow, one_mul, sq]

/-- The double sum `P₁ = −T₀(1; Q)/2` of the paper's Theorem 1.2 (paper (8.1)). -/
noncomputable def bld_P1 (Q : ℂ) : ℂ := -bld_T 0 1 Q / 2

/-- The double sum `P₃ = ((Q; Q)_∞ − T₁(1; Q))/2` of the paper's Theorem 1.2 (paper (8.1)). -/
noncomputable def bld_P3 (Q : ℂ) : ℂ := (bld_pinf Q 1 - bld_T 1 1 Q) / 2

/-- **Theorem 275 (1)**, the closed form of the row sums (paper (8.2)): for `‖Q‖ < 1`, `a ≥ 1`,
`Q^{a(a−1+δ)} Σ_{b ≥ 1} Q^{ab} (Q^{a+b+δ}; Q)_∞ =
(Q; Q)_{a−1} − Σ_{r=0}^{a−1+δ} Q^{ar} (Q^{r+1}; Q)_∞`.

Scope: `Q ∈ ℂ`, `‖Q‖ < 1`, any `δ ≥ 0` (the addendum's `R^{(1)}`, `R^{(3)}` are `δ = 0, 1`);
`(Q)_∞/(Q)_r` is written `(Q^{r+1}; Q)_∞`, and the identity is multiplied by `Q^{a(a−1+δ)}`.
Euler's sum `Σ_r Q^{ar} (Q^{r+1}; Q)_∞ = (Q; Q)_{a−1}` is proved from `U_{a+1} = (1 − Q^a) U_a`.
The single-sum forms `Σ_n (Q)_n Q^{n+1} [n; a−1]` and the identities for `G₁`, `G₃` of part (1)
are not formalised.

[formalises: v250 Theorem 275 (1, row sums, closed form)] -/
theorem theorem275_rows {Q : ℂ} (hQ : ‖Q‖ < 1) (δ a : ℕ) (ha : 1 ≤ a) :
    Q ^ (a * (a - 1 + δ)) * ∑' b : ℕ, Q ^ (a * (b + 1)) * bld_pinf Q (a + b + 1 + δ) =
      ∏ k ∈ range (a - 1), (1 - Q ^ (k + 1)) -
        ∑ r ∈ range (a + δ), Q ^ (a * r) * bld_pinf Q (r + 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
  rw [Nat.add_sub_cancel, ← bld_row_eq hQ δ i, bld_row]
  congr 2
  ext b
  congr 2
  ring

/-- **Theorem 275 (2)** (v250) for the double sums: for `‖x‖ < 1` and a primitive `m`-th root of
unity `ζ`, as `t → 0⁺`, `G₁(x; ζ e^{−t}) → Σ_{i<m} (ζ)_i ζ^{−i(i+1)} x^i` and
`G₃(x; ζ e^{−t}) → 1 + Σ_{i=1}^m (ζ)_{i−1} ζ^{−i²} x^i`.

Scope: `ζ, x ∈ ℂ`; `G₁`, `G₃` are taken in their double-sum forms of part (1),
`G₁ = T₀(x; Q) = Σ_{a,b ≥ 1} x^{a−1} Q^{ab} (Q^{a+b}; Q)_∞` and
`G₃ = 1 − (Q; Q)_∞ + T₁(x; Q)`; the single-sum definitions and their equality with these (part
(1)) are not formalised, nor the second forms `Σ_n (ζ)_n ζ^{n+1} H_n(x; ζ)` of the limits.

[formalises: v250 Theorem 275 (2, double sums)] -/
theorem theorem275_2 (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) {x : ℂ} (hx : ‖x‖ < 1) :
    Tendsto (fun t ↦ bld_T 0 x (bld_Q ζ t)) (𝓝[>] 0)
        (𝓝 (∑ i ∈ range m, (∏ k ∈ range i, (1 - ζ ^ (k + 1))) * (ζ ^ (i * (i + 1)))⁻¹ * x ^ i)) ∧
      Tendsto (fun t ↦ 1 - bld_pinf (bld_Q ζ t) 1 + bld_T 1 x (bld_Q ζ t)) (𝓝[>] 0)
        (𝓝 (1 + ∑ i ∈ range m,
          (∏ k ∈ range i, (1 - ζ ^ (k + 1))) * (ζ ^ ((i + 1) ^ 2))⁻¹ * x ^ (i + 1))) := by
  constructor
  · convert bld_T_tendsto_small hm hζ 0 hx using 2
    unfold bld_Lam bld_lam
    refine sum_congr rfl fun i _ ↦ ?_
    rw [add_zero, mul_comm (i + 1) i]; ring
  · have h := (tendsto_const_nhds (x := (1 : ℂ)).sub (bld_tendsto_pinf hm hζ le_rfl)).add
      (bld_T_tendsto_small hm hζ 1 hx)
    convert h using 2
    unfold bld_Lam bld_lam
    rw [sub_zero]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sq]; ring

/-- **Theorem 275 (3)** (v250; the paper's Theorem 1.6): for a primitive `m`-th root of unity
`ζ`, as `t → 0⁺`, `G₁(1; ζ e^{−t}) → 2 F₁(ζ⁻¹)`, `1 − G₃(1; ζ e^{−t}) → 2 F₃(ζ⁻¹)`, and hence
`P₁(ζ e^{−t}) → −F₁(ζ⁻¹)`, `P₃(ζ e^{−t}) → F₃(ζ⁻¹)`.

Scope: `ζ ∈ ℂ`; `F₁(ζ⁻¹)`, `F₃(ζ⁻¹)` are the terminating sums `bld_F1inv`, `bld_F3inv`;
`G₁(1; Q) = T₀(1; Q)`, `1 − G₃(1; Q) = (Q; Q)_∞ − T₁(1; Q)`, and `P₁`, `P₃` are taken in the
double-sum forms `−T₀/2`, `((Q; Q)_∞ − T₁)/2` of the paper's Theorem 1.2 (paper (8.1); formal
version Theorem 103). Not formalised: the equality of these double sums with the analytic series
of negative coefficients, the identification `F₁(ζ⁻¹) = 2 P₁^term(ζ)`, `F₃(ζ⁻¹) = 2 P₃^term(ζ)`
(Theorem 274), and the limits of the single-sum tails.

[formalises: v250 Theorem 275 (3, double sums)] -/
theorem theorem275_3 (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) :
    Tendsto (fun t ↦ bld_T 0 1 (bld_Q ζ t)) (𝓝[>] 0) (𝓝 (2 * bld_F1inv m ζ)) ∧
      Tendsto (fun t ↦ bld_pinf (bld_Q ζ t) 1 - bld_T 1 1 (bld_Q ζ t)) (𝓝[>] 0)
        (𝓝 (2 * bld_F3inv m ζ)) ∧
      Tendsto (fun t ↦ bld_P1 (bld_Q ζ t)) (𝓝[>] 0) (𝓝 (-bld_F1inv m ζ)) ∧
      Tendsto (fun t ↦ bld_P3 (bld_Q ζ t)) (𝓝[>] 0) (𝓝 (bld_F3inv m ζ)) := by
  have h0 := bld_T_tendsto_one hm hζ 0
  have h1 := bld_T_tendsto_one hm hζ 1
  rw [bld_Lam0_one] at h0
  rw [bld_Lam1_one] at h1
  have h3 := (bld_tendsto_pinf hm hζ (n := 1) le_rfl).sub h1
  rw [zero_sub, ← mul_neg, neg_neg] at h3
  refine ⟨h0, h3, ?_, ?_⟩
  · have := (h0.neg).div_const 2
    rw [show -(2 * bld_F1inv m ζ) / 2 = -bld_F1inv m ζ by ring] at this
    exact this.congr fun t ↦ by unfold bld_P1; ring
  · have := h3.div_const 2
    rw [show 2 * bld_F3inv m ζ / 2 = bld_F3inv m ζ by ring] at this
    exact this.congr fun t ↦ by unfold bld_P3; ring

end MockTheta.BlrRadial
