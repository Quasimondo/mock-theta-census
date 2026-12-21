module

public import MockTheta.LemmaP83
import Mathlib.Tactic

/-!
# Theorem 111 and Corollary 8 (v104): the collapse of the double sums for `k = 2`

For a sequence `u` (`u κ` standing for the lattice value `u_{−κ}`) with `v(u κ) ≤ 1`, the double
sums of v101 §1 for `k = 2`, in the form used in the proof of Theorem 111,

* `R_{2,ℓ} = Σ_{m≥0} Q^{m²+(χ−1)m}/(Q)_c·Σ_{j=0}^{c} (−1)ʲ[c; j]Q^{j(j+1)/2−mj}u_{j−c}`,
  `c = 2m + χ`, `χ = ℓ − 1` (`R1`);
* `R^{(3)}_{2,ℓ} = −Σ_m Q^{mc−m²}/(Q)_c·Σ_{j=0}^{c} (−1)ʲ[c; j]Q^{j(j−1)/2+(2−m)j−c−1}u_{j−c−1}`,
  `c = 2m + χ − 1 ≥ 0` (`R3`; for `χ = 0` the index is `m + 1`, `m ≥ 0`),

collapse to `z₀₀𝔲₊ − z₀₁𝔲₋`, `z₁₀𝔲₋ − Q·z₁₁𝔲₊`, `−Q⁻²(z₀₀𝔳₊ − z₀₁𝔳₋)`,
`Q⁻²(Q·z₁₁𝔳₊ − z₁₀𝔳₋)` (Theorem 111). The proof: the double sum is an unordered sum over
`ℕ × ℕ`; its support is the union of the images of `(t, i)` for `j = 2t` and `j = 2t + 1`, and on
each image the term is a product of a term of Rogers' series in `t` and a term of `𝔲_±` or
`𝔳_±` in `i` (`[c; j]/(Q)_c = 1/((Q)_j(Q)_{c−j})`).

Corollary 8: with `u = a`, `u = b` and Theorem 112, the table of `(Q)∞𝒜*`, `(Q)∞ℬ*`.
-/

open Finset Filter WithZero Function
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.V104

open Theorem31 PropN V107

variable {K : Type*} [Field K]

/-! ## Generic tools -/

/-- A double sum supported on two injective images on which it factors. -/
lemma hasSum_collapse {T : ℕ × ℕ → K⸨X⸩} (hT : Summable T) {gE gO : ℕ × ℕ → ℕ × ℕ}
    (hE : Injective gE) (hO : Injective gO) (hd : ∀ a b, gE a ≠ gO b)
    (hc : ∀ x, T x ≠ 0 → x ∈ Set.range gE ∨ x ∈ Set.range gO)
    {f₁ g₁ f₂ g₂ : ℕ → K⸨X⸩} (h₁ : ∀ x, T (gE x) = f₁ x.1 * g₁ x.2)
    (h₂ : ∀ x, T (gO x) = f₂ x.1 * g₂ x.2) (hf₁ : Summable f₁) (hg₁ : Summable g₁)
    (hf₂ : Summable f₂) (hg₂ : Summable g₂) :
    HasSum T ((∑' t, f₁ t) * (∑' i, g₁ i) + (∑' t, f₂ t) * (∑' i, g₂ i)) := by
  classical
  set TE : ℕ × ℕ → K⸨X⸩ := fun x ↦ if x ∈ Set.range gE then T x else 0 with hTE
  set TO : ℕ × ℕ → K⸨X⸩ := fun x ↦ if x ∈ Set.range gO then T x else 0 with hTO
  have hsplit : T = fun x ↦ TE x + TO x := by
    funext x
    simp only [hTE, hTO]
    by_cases h1 : x ∈ Set.range gE
    · have h2 : x ∉ Set.range gO := by
        rintro ⟨b, rfl⟩; obtain ⟨a, ha⟩ := h1; exact hd a b ha
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
        add_zero]
    · by_cases h2 : x ∈ Set.range gO
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
          zero_add]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
          ite_eq_right_of_eq_false _ _ (eq_false h2), add_zero]
        by_contra h
        rcases hc x h with h' | h' <;> contradiction
  have hp₁ : Summable fun x : ℕ × ℕ ↦ f₁ x.1 * g₁ x.2 :=
    (hT.comp_injective hE).congr fun x ↦ h₁ x
  have hp₂ : Summable fun x : ℕ × ℕ ↦ f₂ x.1 * g₂ x.2 :=
    (hT.comp_injective hO).congr fun x ↦ h₂ x
  have hE' : HasSum TE ((∑' t, f₁ t) * (∑' i, g₁ i)) := by
    refine (hE.hasSum_iff fun x hx ↦ by
      simp only [hTE]; rw [ite_eq_right_of_eq_false _ _ (eq_false hx)]).mp ?_
    convert hf₁.hasSum.mul hg₁.hasSum hp₁ using 1
    funext x
    simp only [hTE, comp_apply]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (Set.mem_range_self x)), h₁]
  have hO' : HasSum TO ((∑' t, f₂ t) * (∑' i, g₂ i)) := by
    refine (hO.hasSum_iff fun x hx ↦ by
      simp only [hTO]; rw [ite_eq_right_of_eq_false _ _ (eq_false hx)]).mp ?_
    convert hf₂.hasSum.mul hg₂.hasSum hp₂ using 1
    funext x
    simp only [hTO, comp_apply]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (Set.mem_range_self x)), h₂]
  rw [hsplit]
  exact hE'.add hO'

/-- Summing a double sum by rows with finitely many terms. -/
lemma tsum_rows {T : ℕ × ℕ → K⸨X⸩} (hT : Summable T) (L : ℕ → ℕ)
    (hz : ∀ m j, L m < j → T (m, j) = 0) :
    ∑' m, ∑ j ∈ range (L m + 1), T (m, j) = ∑' x, T x :=
  (hT.hasSum.prod_fiberwise fun m ↦ hasSum_sum_of_ne_finset_zero fun j hj ↦
    hz m j (by simp only [mem_range, not_lt] at hj; omega)).tsum_eq

/-- Summability from a valuation bound `v(T x) ≤ exp(−E x)` with `m + j ≤ 8E + 32`. -/
lemma summable_of_E {T : ℕ × ℕ → K⸨X⸩} (E : ℕ × ℕ → ℤ)
    (hv : ∀ x, Valued.v (T x) ≤ exp (-E x)) (hE : ∀ x, ((x.1 + x.2 : ℕ) : ℤ) ≤ 8 * E x + 32) :
    Summable T := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  have hfin : {x : ℕ × ℕ | E x < D}.Finite :=
    ((Set.finite_Iio (8 * D + 32).toNat).prod (Set.finite_Iio (8 * D + 32).toNat)).subset
      fun x hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx
        have := hE x
        simp only [Set.mem_prod, Set.mem_Iio]
        push_cast at this
        omega
  filter_upwards [hfin.eventually_cofinite_notMem] with x hx
  simp only [not_lt] at hx
  exact (hv x).trans (exp_le_exp.mpr (by omega))

lemma v_term (a b : ℤ) (c j : ℕ) {w : K⸨X⸩} (hw : Valued.v w ≤ 1) :
    Valued.v ((pp : K⸨X⸩) ^ a / (pp; pp)_c *
      ((-1) ^ j * qChoose (pp : K⸨X⸩) c j * (pp : K⸨X⸩) ^ b * w)) ≤ exp (-(a + b)) := by
  rw [map_mul, map_div₀, map_mul, map_mul, map_mul, V61.v_pp_zpow, V61.v_pp_zpow, v_poch_pp,
    div_one, map_pow, Valuation.map_neg, map_one, one_pow, one_mul]
  calc exp (-a) * (Valued.v (qChoose (pp : K⸨X⸩) c j) * exp (-b) * Valued.v w)
      ≤ exp (-a) * (1 * exp (-b) * 1) := by
        gcongr
        · exact v_qChoose_le c j
    _ = exp (-(a + b)) := by rw [one_mul, mul_one, ← exp_add]; ring_nf

/-- `[j+b; j]/(Q)_{j+b} = 1/((Q)_j(Q)_b)`, with the exponents rearranged. -/
lemma fact_aux (j b : ℕ) (σ : K⸨X⸩) (hσ : (-1 : K⸨X⸩) ^ j = σ) (e₁ e₂ E₁ E₂ : ℤ)
    (he : e₁ + e₂ = E₁ + E₂) (w : K⸨X⸩) :
    (pp : K⸨X⸩) ^ e₁ / (pp; pp)_(j + b) *
      ((-1) ^ j * qChoose (pp : K⸨X⸩) (j + b) j * (pp : K⸨X⸩) ^ e₂ * w) =
    σ * (pp : K⸨X⸩) ^ E₁ / (pp; pp)_j * ((pp : K⸨X⸩) ^ E₂ * w / (pp; pp)_b) := by
  have hP := qChoose_mul_qPochhammer_mul_qPochhammer (q := (pp : K⸨X⸩)) (Nat.le_add_right j b)
  rw [show j + b - j = b by omega] at hP
  have hc : qChoose (pp : K⸨X⸩) (j + b) j ≠ 0 := fun h ↦ poch_ne (j + b) (by rw [← hP, h]; ring)
  rw [← hP, hσ, show e₁ = E₁ + E₂ - e₂ by omega, zpow_sub₀ pp_ne_zero, zpow_add₀ pp_ne_zero]
  field_simp [poch_ne, hc, zpow_ne_zero _ pp_ne_zero]

lemma two_choose (n : ℕ) : ((n.choose 2 : ℕ) : ℤ) * 2 = (n : ℤ) ^ 2 - n := V73.choose_two_cast n

/-- `Σ_t σ·Q^{t²+at+bt+k}/(Q)_{2t+b} = σ·Q^k·z_{ab}`. -/
lemma tsum_zR (a b : ℕ) (σ : K⸨X⸩) (k : ℤ) :
    ∑' t : ℕ, σ * (pp : K⸨X⸩) ^ ((t : ℤ) ^ 2 + a * t + b * t + k) / (pp; pp)_(2 * t + b) =
      σ * (pp : K⸨X⸩) ^ k * zR a b := by
  rw [zR, ← tsum_mul_left]
  refine tsum_congr fun t ↦ ?_
  rw [zpow_add₀ pp_ne_zero, show (t : ℤ) ^ 2 + a * t + b * t = ((t ^ 2 + a * t + b * t : ℕ) : ℤ)
    by push_cast; ring, zpow_natCast]
  ring

lemma summable_f (a b : ℕ) (σ : K⸨X⸩) (hσ : Valued.v σ ≤ 1) (k : ℤ) :
    Summable fun t : ℕ ↦ σ * (pp : K⸨X⸩) ^ ((t : ℤ) ^ 2 + a * t + b * t + k) /
      (pp; pp)_(2 * t + b) :=
  (isBase_pp (K := K)).summable (-k) fun t ↦ by
    rw [map_div₀, map_mul, V61.v_pp_zpow, v_poch_pp, div_one]
    calc Valued.v σ * exp (-((t : ℤ) ^ 2 + a * t + b * t + k))
        ≤ 1 * exp (-((t : ℤ) ^ 2 + a * t + b * t + k)) := mul_le_mul_left hσ _
      _ ≤ exp (-(1 * ((t : ℤ) - -k))) := by
          rw [one_mul, exp_le_exp]; nlinarith [sq_nonneg ((t : ℤ) - 1)]

lemma summable_g (u : ℕ → K⸨X⸩) (hu : ∀ κ, Valued.v (u κ) ≤ 1) (E : ℕ → ℤ) (r : ℕ → ℕ)
    (s : ℕ → ℕ) (C : ℤ) (hE : ∀ i : ℕ, (i : ℤ) - C ≤ E i) :
    Summable fun i : ℕ ↦ (pp : K⸨X⸩) ^ (E i) * u (r i) / (pp; pp)_(s i) :=
  (isBase_pp (K := K)).summable C fun i ↦ by
    rw [map_div₀, map_mul, V61.v_pp_zpow, v_poch_pp, div_one]
    calc exp (-E i) * Valued.v (u (r i)) ≤ exp (-E i) * 1 := mul_le_mul_right (hu _) _
      _ ≤ exp (-(1 * ((i : ℤ) - C))) := by rw [mul_one, exp_le_exp]; linarith [hE i]

/-! ## The double sums -/

variable (u : ℕ → K⸨X⸩)

/-- The terms of `R_{2,ℓ}` (`χ = ℓ − 1`, `c = 2m + χ`). -/
noncomputable def TR1 (χ : ℕ) (x : ℕ × ℕ) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ ((x.1 : ℤ) ^ 2 + ((χ : ℤ) - 1) * x.1) / (pp; pp)_(2 * x.1 + χ) *
    ((-1) ^ x.2 * qChoose (pp : K⸨X⸩) (2 * x.1 + χ) x.2 *
      (pp : K⸨X⸩) ^ ((((x.2 + 1).choose 2 : ℕ) : ℤ) - x.1 * x.2) * u (2 * x.1 + χ - x.2))

/-- `R_{2,ℓ}` of v101 §1 (in the form of the proof of Theorem 111 of v104), `χ = ℓ − 1`. -/
noncomputable def R1 (χ : ℕ) : K⸨X⸩ :=
  ∑' m : ℕ, ∑ j ∈ range (2 * m + χ + 1), TR1 u χ (m, j)

/-- The terms of `R^{(3)}_{2,ℓ}`, with `M = m + 1 − χ` and `c = 2m + 1 − χ`. -/
noncomputable def TR3 (χ : ℕ) (x : ℕ × ℕ) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ (((x.1 : ℤ) + 1 - χ) * (2 * x.1 + 1 - χ) - ((x.1 : ℤ) + 1 - χ) ^ 2) /
    (pp; pp)_(2 * x.1 + 1 - χ) *
    ((-1) ^ x.2 * qChoose (pp : K⸨X⸩) (2 * x.1 + 1 - χ) x.2 *
      (pp : K⸨X⸩) ^ (((x.2.choose 2 : ℕ) : ℤ) + (2 - ((x.1 : ℤ) + 1 - χ)) * x.2 -
        (2 * x.1 + 1 - χ) - 1) * u (2 * x.1 + 1 - χ + 1 - x.2))

/-- `R^{(3)}_{2,ℓ}` of v101 §1 (in the form of the proof of Theorem 111 of v104), `χ = ℓ − 1`;
the outer index is `m + 1 − χ`. -/
noncomputable def R3 (χ : ℕ) : K⸨X⸩ :=
  -∑' m : ℕ, ∑ j ∈ range (2 * m + 1 - χ + 1), TR3 u χ (m, j)

/-- `𝔲₊ = Σ_i Q^{i²−i}u_{−2i}/(Q)_{2i}`. -/
noncomputable def uP : K⸨X⸩ :=
  ∑' i : ℕ, (pp : K⸨X⸩) ^ ((i : ℤ) ^ 2 - i) * u (2 * i) / (pp; pp)_(2 * i)

/-- `𝔲₋ = Σ_i Q^{i²}u_{−2i−1}/(Q)_{2i+1}`. -/
noncomputable def uM : K⸨X⸩ :=
  ∑' i : ℕ, (pp : K⸨X⸩) ^ ((i : ℤ) ^ 2) * u (2 * i + 1) / (pp; pp)_(2 * i + 1)

/-- `𝔳₊ = Σ_{i≥1} Q^{(i−1)(i−2)}u_{−2i}/(Q)_{2i−1}`, written with `i + 1` for `i`. -/
noncomputable def vP : K⸨X⸩ :=
  ∑' i : ℕ, (pp : K⸨X⸩) ^ ((i : ℤ) * (i - 1)) * u (2 * i + 2) / (pp; pp)_(2 * i + 1)

/-- `𝔳₋ = Σ_i Q^{(i−1)²}u_{−2i−1}/(Q)_{2i}`. -/
noncomputable def vM : K⸨X⸩ :=
  ∑' i : ℕ, (pp : K⸨X⸩) ^ (((i : ℤ) - 1) ^ 2) * u (2 * i + 1) / (pp; pp)_(2 * i)

variable {u}

lemma summable_TR1 (hu : ∀ κ, Valued.v (u κ) ≤ 1) (χ : ℕ) (hχ : χ ≤ 1) :
    Summable (TR1 u χ) :=
  summable_of_E (fun x ↦ (x.1 : ℤ) ^ 2 + ((χ : ℤ) - 1) * x.1 +
      ((((x.2 + 1).choose 2 : ℕ) : ℤ) - x.1 * x.2))
    (fun x ↦ v_term _ _ _ _ (hu _)) fun x ↦ by
      have h := two_choose (x.2 + 1)
      have hχ' : (χ : ℤ) ≤ 1 := by exact_mod_cast hχ
      have hχ0 : (0 : ℤ) ≤ χ := by positivity
      push_cast at h ⊢
      nlinarith [sq_nonneg ((x.1 : ℤ) - x.2), sq_nonneg (2 * (x.1 : ℤ) - 3),
        mul_nonneg hχ0 (by positivity : (0 : ℤ) ≤ x.1)]

lemma TR1_zero_of_lt (χ : ℕ) (m j : ℕ) (h : 2 * m + χ < j) : TR1 u χ (m, j) = 0 := by
  simp only [TR1]
  rw [qChoose_eq_zero_of_lt (q := (pp : K⸨X⸩)) h]
  ring

/-- Theorem 111, first formula: `R_{2,1} = z₀₀𝔲₊ − z₀₁𝔲₋`. -/
theorem R1_zero (hu : ∀ κ, Valued.v (u κ) ≤ 1) : R1 u 0 = zR 0 0 * uP u - zR 0 1 * uM u := by
  have hT := summable_TR1 hu 0 (by norm_num)
  have hS := hasSum_collapse hT (gE := fun x ↦ (x.1 + x.2, 2 * x.1))
    (gO := fun x ↦ (x.1 + x.2 + 1, 2 * x.1 + 1))
    (fun a b h ↦ by simp only [Prod.mk.injEq] at h; ext <;> omega)
    (fun a b h ↦ by simp only [Prod.mk.injEq] at h; ext <;> omega)
    (fun a b h ↦ by simp only [Prod.mk.injEq] at h; omega)
    (fun ⟨m, j⟩ h ↦ by
      by_cases hj : j ≤ 2 * m + 0
      · obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' j
        · exact Or.inl ⟨(t, m - t), Prod.ext (by dsimp only; omega) rfl⟩
        · exact Or.inr ⟨(t, m - t - 1), Prod.ext (by dsimp only; omega) rfl⟩
      · exact absurd (TR1_zero_of_lt 0 m j (by omega)) h)
    (f₁ := fun t ↦ 1 * (pp : K⸨X⸩) ^ ((t : ℤ) ^ 2 + (0 : ℕ) * t + (0 : ℕ) * t + 0) /
      (pp; pp)_(2 * t + 0))
    (g₁ := fun i ↦ (pp : K⸨X⸩) ^ ((i : ℤ) ^ 2 - i) * u (2 * i) / (pp; pp)_(2 * i))
    (f₂ := fun t ↦ -1 * (pp : K⸨X⸩) ^ ((t : ℤ) ^ 2 + (0 : ℕ) * t + (1 : ℕ) * t + 0) /
      (pp; pp)_(2 * t + 1))
    (g₂ := fun i ↦ (pp : K⸨X⸩) ^ ((i : ℤ) ^ 2) * u (2 * i + 1) / (pp; pp)_(2 * i + 1))
    (fun ⟨t, i⟩ ↦ by
      have h := two_choose (2 * t + 1)
      have := fact_aux (K := K) (2 * t) (2 * i) 1 (by rw [pow_mul]; simp)
        (((t + i : ℕ) : ℤ) ^ 2 + (((0 : ℕ) : ℤ) - 1) * (t + i : ℕ))
        ((((2 * t + 1).choose 2 : ℕ) : ℤ) - (t + i : ℕ) * (2 * t : ℕ))
        ((t : ℤ) ^ 2 + (0 : ℕ) * t + (0 : ℕ) * t + 0) ((i : ℤ) ^ 2 - i)
        (by push_cast at h ⊢; linarith) (u (2 * i))
      simp only [TR1]
      rw [show 2 * (t + i) + 0 = 2 * t + 2 * i by ring, show 2 * t + 2 * i - 2 * t = 2 * i by omega,
        this]
      ring)
    (fun ⟨t, i⟩ ↦ by
      have h := two_choose (2 * t + 1 + 1)
      have := fact_aux (K := K) (2 * t + 1) (2 * i + 1) (-1) (by rw [pow_succ, pow_mul]; simp)
        (((t + i + 1 : ℕ) : ℤ) ^ 2 + (((0 : ℕ) : ℤ) - 1) * (t + i + 1 : ℕ))
        ((((2 * t + 1 + 1).choose 2 : ℕ) : ℤ) - (t + i + 1 : ℕ) * (2 * t + 1 : ℕ))
        ((t : ℤ) ^ 2 + (0 : ℕ) * t + (1 : ℕ) * t + 0) ((i : ℤ) ^ 2)
        (by push_cast at h ⊢; linarith) (u (2 * i + 1))
      simp only [TR1]
      rw [show 2 * (t + i + 1) + 0 = 2 * t + 1 + (2 * i + 1) by ring,
        show 2 * t + 1 + (2 * i + 1) - (2 * t + 1) = 2 * i + 1 by omega, this])
    (summable_f 0 0 1 (by simp) 0)
    (summable_g u hu _ _ _ 1 fun i ↦ by nlinarith)
    (summable_f 0 1 (-1) (by simp) 0)
    (summable_g u hu _ _ _ 0 fun i ↦ by nlinarith)
  rw [R1, tsum_rows hT (fun m ↦ 2 * m + 0) (fun m j h ↦ TR1_zero_of_lt 0 m j h), hS.tsum_eq,
    tsum_zR, tsum_zR, uP, uM, zpow_zero]
  ring

/-- Theorem 111, second formula: `R_{2,2} = z₁₀𝔲₋ − Q·z₁₁𝔲₊`. -/
theorem R1_one (hu : ∀ κ, Valued.v (u κ) ≤ 1) : R1 u 1 = zR 1 0 * uM u - pp * zR 1 1 * uP u := by
  have hT := summable_TR1 hu 1 le_rfl
  have hS := hasSum_collapse hT (gE := fun x ↦ (x.1 + x.2, 2 * x.1))
    (gO := fun x ↦ (x.1 + x.2, 2 * x.1 + 1))
    (fun a b h ↦ by simp only [Prod.mk.injEq] at h; ext <;> omega)
    (fun a b h ↦ by simp only [Prod.mk.injEq] at h; ext <;> omega)
    (fun a b h ↦ by simp only [Prod.mk.injEq] at h; omega)
    (fun ⟨m, j⟩ h ↦ by
      by_cases hj : j ≤ 2 * m + 1
      · obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' j
        · exact Or.inl ⟨(t, m - t), Prod.ext (by dsimp only; omega) rfl⟩
        · exact Or.inr ⟨(t, m - t), Prod.ext (by dsimp only; omega) rfl⟩
      · exact absurd (TR1_zero_of_lt 1 m j (by omega)) h)
    (f₁ := fun t ↦ 1 * (pp : K⸨X⸩) ^ ((t : ℤ) ^ 2 + (1 : ℕ) * t + (0 : ℕ) * t + 0) /
      (pp; pp)_(2 * t + 0))
    (g₁ := fun i ↦ (pp : K⸨X⸩) ^ ((i : ℤ) ^ 2) * u (2 * i + 1) / (pp; pp)_(2 * i + 1))
    (f₂ := fun t ↦ -1 * (pp : K⸨X⸩) ^ ((t : ℤ) ^ 2 + (1 : ℕ) * t + (1 : ℕ) * t + 1) /
      (pp; pp)_(2 * t + 1))
    (g₂ := fun i ↦ (pp : K⸨X⸩) ^ ((i : ℤ) ^ 2 - i) * u (2 * i) / (pp; pp)_(2 * i))
    (fun ⟨t, i⟩ ↦ by
      have h := two_choose (2 * t + 1)
      have := fact_aux (K := K) (2 * t) (2 * i + 1) 1 (by rw [pow_mul]; simp)
        (((t + i : ℕ) : ℤ) ^ 2 + (((1 : ℕ) : ℤ) - 1) * (t + i : ℕ))
        ((((2 * t + 1).choose 2 : ℕ) : ℤ) - (t + i : ℕ) * (2 * t : ℕ))
        ((t : ℤ) ^ 2 + (1 : ℕ) * t + (0 : ℕ) * t + 0) ((i : ℤ) ^ 2)
        (by push_cast at h ⊢; linarith) (u (2 * i + 1))
      simp only [TR1]
      rw [show 2 * (t + i) + 1 = 2 * t + (2 * i + 1) by ring,
        show 2 * t + (2 * i + 1) - 2 * t = 2 * i + 1 by omega, this]
      rfl)
    (fun ⟨t, i⟩ ↦ by
      have h := two_choose (2 * t + 1 + 1)
      have := fact_aux (K := K) (2 * t + 1) (2 * i) (-1) (by rw [pow_succ, pow_mul]; simp)
        (((t + i : ℕ) : ℤ) ^ 2 + (((1 : ℕ) : ℤ) - 1) * (t + i : ℕ))
        ((((2 * t + 1 + 1).choose 2 : ℕ) : ℤ) - (t + i : ℕ) * (2 * t + 1 : ℕ))
        ((t : ℤ) ^ 2 + (1 : ℕ) * t + (1 : ℕ) * t + 1) ((i : ℤ) ^ 2 - i)
        (by push_cast at h ⊢; linarith) (u (2 * i))
      simp only [TR1]
      rw [show 2 * (t + i) + 1 = 2 * t + 1 + 2 * i by ring,
        show 2 * t + 1 + 2 * i - (2 * t + 1) = 2 * i by omega, this])
    (summable_f 1 0 1 (by simp) 0)
    (summable_g u hu _ _ _ 0 fun i ↦ by nlinarith)
    (summable_f 1 1 (-1) (by simp) 1)
    (summable_g u hu _ _ _ 1 fun i ↦ by nlinarith)
  rw [R1, tsum_rows hT (fun m ↦ 2 * m + 1) (fun m j h ↦ TR1_zero_of_lt 1 m j h), hS.tsum_eq,
    tsum_zR, tsum_zR, uP, uM, zpow_zero, zpow_one]
  ring

lemma summable_TR3 (hu : ∀ κ, Valued.v (u κ) ≤ 1) (χ : ℕ) (hχ : χ ≤ 1) :
    Summable (TR3 u χ) :=
  summable_of_E (fun x ↦ ((x.1 : ℤ) + 1 - χ) * (2 * x.1 + 1 - χ) - ((x.1 : ℤ) + 1 - χ) ^ 2 +
      ((((x.2.choose 2 : ℕ) : ℤ) + (2 - ((x.1 : ℤ) + 1 - χ)) * x.2 - (2 * x.1 + 1 - χ) - 1)))
    (fun x ↦ v_term _ _ _ _ (hu _)) fun x ↦ by
      have h := two_choose x.2
      have hχ' : (χ : ℤ) ≤ 1 := by exact_mod_cast hχ
      have hχ0 : (0 : ℤ) ≤ χ := by positivity
      push_cast at h ⊢
      nlinarith [sq_nonneg ((x.1 : ℤ) - x.2), sq_nonneg (2 * (x.1 : ℤ) - 3),
        sq_nonneg (2 * (x.1 : ℤ) - x.2 - 3), sq_nonneg ((x.2 : ℤ) - 4),
        mul_nonneg hχ0 (by positivity : (0 : ℤ) ≤ x.1),
        mul_nonneg hχ0 (by positivity : (0 : ℤ) ≤ x.2)]

lemma TR3_zero_of_lt (χ : ℕ) (m j : ℕ) (h : 2 * m + 1 - χ < j) : TR3 u χ (m, j) = 0 := by
  simp only [TR3]
  rw [qChoose_eq_zero_of_lt (q := (pp : K⸨X⸩)) h]
  ring

/-- Theorem 111, third formula: `R^{(3)}_{2,1} = −Q⁻²(z₀₀𝔳₊ − z₀₁𝔳₋)`. -/
theorem R3_zero (hu : ∀ κ, Valued.v (u κ) ≤ 1) :
    R3 u 0 = -((pp : K⸨X⸩) ^ (-2 : ℤ) * (zR 0 0 * vP u - zR 0 1 * vM u)) := by
  have hT := summable_TR3 hu 0 (by norm_num)
  have hS := hasSum_collapse hT (gE := fun x ↦ (x.1 + x.2, 2 * x.1))
    (gO := fun x ↦ (x.1 + x.2, 2 * x.1 + 1))
    (fun a b h ↦ by simp only [Prod.mk.injEq] at h; ext <;> omega)
    (fun a b h ↦ by simp only [Prod.mk.injEq] at h; ext <;> omega)
    (fun a b h ↦ by simp only [Prod.mk.injEq] at h; omega)
    (fun ⟨m, j⟩ h ↦ by
      by_cases hj : j ≤ 2 * m + 1 - 0
      · obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' j
        · exact Or.inl ⟨(t, m - t), Prod.ext (by dsimp only; omega) rfl⟩
        · exact Or.inr ⟨(t, m - t), Prod.ext (by dsimp only; omega) rfl⟩
      · exact absurd (TR3_zero_of_lt 0 m j (by omega)) h)
    (f₁ := fun t ↦ 1 * (pp : K⸨X⸩) ^ ((t : ℤ) ^ 2 + (0 : ℕ) * t + (0 : ℕ) * t + -2) /
      (pp; pp)_(2 * t + 0))
    (g₁ := fun i ↦ (pp : K⸨X⸩) ^ ((i : ℤ) * (i - 1)) * u (2 * i + 2) / (pp; pp)_(2 * i + 1))
    (f₂ := fun t ↦ -1 * (pp : K⸨X⸩) ^ ((t : ℤ) ^ 2 + (0 : ℕ) * t + (1 : ℕ) * t + -2) /
      (pp; pp)_(2 * t + 1))
    (g₂ := fun i ↦ (pp : K⸨X⸩) ^ (((i : ℤ) - 1) ^ 2) * u (2 * i + 1) / (pp; pp)_(2 * i))
    (fun ⟨t, i⟩ ↦ by
      have h := two_choose (2 * t)
      have := fact_aux (K := K) (2 * t) (2 * i + 1) 1 (by rw [pow_mul]; simp)
        ((((t + i : ℕ) : ℤ) + 1 - ((0 : ℕ) : ℤ)) * (2 * ((t + i : ℕ) : ℤ) + 1 - ((0 : ℕ) : ℤ)) -
          (((t + i : ℕ) : ℤ) + 1 - ((0 : ℕ) : ℤ)) ^ 2)
        ((((2 * t).choose 2 : ℕ) : ℤ) + (2 - (((t + i : ℕ) : ℤ) + 1 - ((0 : ℕ) : ℤ))) *
          ((2 * t : ℕ) : ℤ) - (2 * ((t + i : ℕ) : ℤ) + 1 - ((0 : ℕ) : ℤ)) - 1)
        ((t : ℤ) ^ 2 + (0 : ℕ) * t + (0 : ℕ) * t + -2) ((i : ℤ) * (i - 1))
        (by push_cast at h ⊢; linarith) (u (2 * i + 2))
      simp only [TR3]
      rw [show 2 * (t + i) + 1 - 0 = 2 * t + (2 * i + 1) by omega,
        show 2 * t + (2 * i + 1) + 1 - 2 * t = 2 * i + 2 by omega, this]
      rfl)
    (fun ⟨t, i⟩ ↦ by
      have h := two_choose (2 * t + 1)
      have := fact_aux (K := K) (2 * t + 1) (2 * i) (-1) (by rw [pow_succ, pow_mul]; simp)
        ((((t + i : ℕ) : ℤ) + 1 - ((0 : ℕ) : ℤ)) * (2 * ((t + i : ℕ) : ℤ) + 1 - ((0 : ℕ) : ℤ)) -
          (((t + i : ℕ) : ℤ) + 1 - ((0 : ℕ) : ℤ)) ^ 2)
        ((((2 * t + 1).choose 2 : ℕ) : ℤ) + (2 - (((t + i : ℕ) : ℤ) + 1 - ((0 : ℕ) : ℤ))) *
          ((2 * t + 1 : ℕ) : ℤ) - (2 * ((t + i : ℕ) : ℤ) + 1 - ((0 : ℕ) : ℤ)) - 1)
        ((t : ℤ) ^ 2 + (0 : ℕ) * t + (1 : ℕ) * t + -2) (((i : ℤ) - 1) ^ 2)
        (by push_cast at h ⊢; linarith) (u (2 * i + 1))
      simp only [TR3]
      rw [show 2 * (t + i) + 1 - 0 = 2 * t + 1 + 2 * i by omega,
        show 2 * t + 1 + 2 * i + 1 - (2 * t + 1) = 2 * i + 1 by omega, this])
    (summable_f 0 0 1 (by simp) (-2))
    (summable_g u hu _ _ _ 1 fun i ↦ by nlinarith [sq_nonneg ((i : ℤ) - 1)])
    (summable_f 0 1 (-1) (by simp) (-2))
    (summable_g u hu _ _ _ 2 fun i ↦ by nlinarith)
  rw [R3, tsum_rows hT (fun m ↦ 2 * m + 1 - 0) (fun m j h ↦ TR3_zero_of_lt 0 m j h), hS.tsum_eq,
    tsum_zR, tsum_zR, vP, vM]
  ring

/-- Theorem 111, fourth formula: `R^{(3)}_{2,2} = Q⁻²(Q·z₁₁𝔳₊ − z₁₀𝔳₋)`. -/
theorem R3_one (hu : ∀ κ, Valued.v (u κ) ≤ 1) :
    R3 u 1 = (pp : K⸨X⸩) ^ (-2 : ℤ) * (pp * zR 1 1 * vP u - zR 1 0 * vM u) := by
  have hT := summable_TR3 hu 1 le_rfl
  have hS := hasSum_collapse hT (gE := fun x ↦ (x.1 + x.2, 2 * x.1))
    (gO := fun x ↦ (x.1 + x.2 + 1, 2 * x.1 + 1))
    (fun a b h ↦ by simp only [Prod.mk.injEq] at h; ext <;> omega)
    (fun a b h ↦ by simp only [Prod.mk.injEq] at h; ext <;> omega)
    (fun a b h ↦ by simp only [Prod.mk.injEq] at h; omega)
    (fun ⟨m, j⟩ h ↦ by
      by_cases hj : j ≤ 2 * m + 1 - 1
      · obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' j
        · exact Or.inl ⟨(t, m - t), Prod.ext (by dsimp only; omega) rfl⟩
        · exact Or.inr ⟨(t, m - t - 1), Prod.ext (by dsimp only; omega) rfl⟩
      · exact absurd (TR3_zero_of_lt 1 m j (by omega)) h)
    (f₁ := fun t ↦ 1 * (pp : K⸨X⸩) ^ ((t : ℤ) ^ 2 + (1 : ℕ) * t + (0 : ℕ) * t + -2) /
      (pp; pp)_(2 * t + 0))
    (g₁ := fun i ↦ (pp : K⸨X⸩) ^ (((i : ℤ) - 1) ^ 2) * u (2 * i + 1) / (pp; pp)_(2 * i))
    (f₂ := fun t ↦ -1 * (pp : K⸨X⸩) ^ ((t : ℤ) ^ 2 + (1 : ℕ) * t + (1 : ℕ) * t + -1) /
      (pp; pp)_(2 * t + 1))
    (g₂ := fun i ↦ (pp : K⸨X⸩) ^ ((i : ℤ) * (i - 1)) * u (2 * i + 2) / (pp; pp)_(2 * i + 1))
    (fun ⟨t, i⟩ ↦ by
      have h := two_choose (2 * t)
      have := fact_aux (K := K) (2 * t) (2 * i) 1 (by rw [pow_mul]; simp)
        ((((t + i : ℕ) : ℤ) + 1 - ((1 : ℕ) : ℤ)) * (2 * ((t + i : ℕ) : ℤ) + 1 - ((1 : ℕ) : ℤ)) -
          (((t + i : ℕ) : ℤ) + 1 - ((1 : ℕ) : ℤ)) ^ 2)
        ((((2 * t).choose 2 : ℕ) : ℤ) + (2 - (((t + i : ℕ) : ℤ) + 1 - ((1 : ℕ) : ℤ))) *
          ((2 * t : ℕ) : ℤ) - (2 * ((t + i : ℕ) : ℤ) + 1 - ((1 : ℕ) : ℤ)) - 1)
        ((t : ℤ) ^ 2 + (1 : ℕ) * t + (0 : ℕ) * t + -2) (((i : ℤ) - 1) ^ 2)
        (by push_cast at h ⊢; linarith) (u (2 * i + 1))
      simp only [TR3]
      rw [show 2 * (t + i) + 1 - 1 = 2 * t + 2 * i by omega,
        show 2 * t + 2 * i + 1 - 2 * t = 2 * i + 1 by omega, this]
      rfl)
    (fun ⟨t, i⟩ ↦ by
      have h := two_choose (2 * t + 1)
      have := fact_aux (K := K) (2 * t + 1) (2 * i + 1) (-1) (by rw [pow_succ, pow_mul]; simp)
        ((((t + i + 1 : ℕ) : ℤ) + 1 - ((1 : ℕ) : ℤ)) *
          (2 * ((t + i + 1 : ℕ) : ℤ) + 1 - ((1 : ℕ) : ℤ)) -
          (((t + i + 1 : ℕ) : ℤ) + 1 - ((1 : ℕ) : ℤ)) ^ 2)
        ((((2 * t + 1).choose 2 : ℕ) : ℤ) + (2 - (((t + i + 1 : ℕ) : ℤ) + 1 - ((1 : ℕ) : ℤ))) *
          ((2 * t + 1 : ℕ) : ℤ) - (2 * ((t + i + 1 : ℕ) : ℤ) + 1 - ((1 : ℕ) : ℤ)) - 1)
        ((t : ℤ) ^ 2 + (1 : ℕ) * t + (1 : ℕ) * t + -1) ((i : ℤ) * (i - 1))
        (by push_cast at h ⊢; linarith) (u (2 * i + 2))
      simp only [TR3]
      rw [show 2 * (t + i + 1) + 1 - 1 = 2 * t + 1 + (2 * i + 1) by omega,
        show 2 * t + 1 + (2 * i + 1) + 1 - (2 * t + 1) = 2 * i + 2 by omega, this])
    (summable_f 1 0 1 (by simp) (-2))
    (summable_g u hu _ _ _ 2 fun i ↦ by nlinarith)
    (summable_f 1 1 (-1) (by simp) (-1))
    (summable_g u hu _ _ _ 1 fun i ↦ by nlinarith [sq_nonneg ((i : ℤ) - 1)])
  rw [R3, tsum_rows hT (fun m ↦ 2 * m + 1 - 1) (fun m j h ↦ TR3_zero_of_lt 1 m j h), hS.tsum_eq,
    tsum_zR, tsum_zR, vP, vM,
    show (pp : K⸨X⸩) ^ (-1 : ℤ) = pp ^ (-2 : ℤ) * pp by
      rw [← zpow_add_one₀ pp_ne_zero]; norm_num]
  ring

/-- **Theorem 111** (v104): the double sums of v101 §1 for `k = 2` collapse to single sums,

* `R_{2,1} = z₀₀𝔲₊ − z₀₁𝔲₋`, `R_{2,2} = z₁₀𝔲₋ − Q·z₁₁𝔲₊`,
* `R^{(3)}_{2,1} = −Q⁻²(z₀₀𝔳₊ − z₀₁𝔳₋)`, `R^{(3)}_{2,2} = Q⁻²(Q·z₁₁𝔳₊ − z₁₀𝔳₋)`,

with `𝔲₊ = Σ Q^{i²−i}u_{−2i}/(Q)_{2i}`, `𝔲₋ = Σ Q^{i²}u_{−2i−1}/(Q)_{2i+1}`,
`𝔳₊ = Σ_{i≥1} Q^{(i−1)(i−2)}u_{−2i}/(Q)_{2i−1}`, `𝔳₋ = Σ Q^{(i−1)²}u_{−2i−1}/(Q)_{2i}`.

Scope: in `K⸨X⸩` (`K` any field) with `Q = X` (`pp`), for any sequence `u` (`u κ` in place of
`u_{−κ}`) with `v(u κ) ≤ 1` (power series), sums in the `X`-adic topology; `R_{2,ℓ}` and
`R^{(3)}_{2,ℓ}` are the double sums `R1 u (ℓ−1)`, `R3 u (ℓ−1)` as quoted in the proof of Theorem
111 (from v101 §1), summed over the outer index first; `zR a b` are Rogers' series and the third
sum is written with `i + 1` in place of `i`. That the `u_j` are the lattice values `Ĝ(−Qʲ)`, and
the identity of the double sums with the negative halves (Observation M11), are not part of this
statement.

[formalises: v104 Theorem 111] -/
theorem theorem111 (hu : ∀ κ, Valued.v (u κ) ≤ 1) :
    R1 u 0 = zR 0 0 * uP u - zR 0 1 * uM u ∧
    R1 u 1 = zR 1 0 * uM u - pp * zR 1 1 * uP u ∧
    R3 u 0 = -((pp : K⸨X⸩) ^ (-2 : ℤ) * (zR 0 0 * vP u - zR 0 1 * vM u)) ∧
    R3 u 1 = (pp : K⸨X⸩) ^ (-2 : ℤ) * (pp * zR 1 1 * vP u - zR 1 0 * vM u) :=
  ⟨R1_zero hu, R1_one hu, R3_zero hu, R3_one hu⟩

/-! ## Corollary 8 -/

lemma v_ySeq {y₀ y₁ : K⸨X⸩} (h₀ : Valued.v y₀ ≤ 1) (h₁ : Valued.v y₁ ≤ 1) :
    ∀ κ, Valued.v (ySeq (pp : K⸨X⸩) y₀ y₁ κ) ≤ 1
  | 0 => h₀
  | 1 => h₁
  | κ + 2 => by
    rw [ySeq]
    refine (Valuation.map_add _ _ _).trans (max_le (v_ySeq h₀ h₁ (κ + 1)) ?_)
    rw [map_mul, v_pp_pow]
    exact mul_le_one' (exp_le_one_iff.mpr (by omega)) (v_ySeq h₀ h₁ κ)

lemma v_aSeq (κ : ℕ) : Valued.v (aSeq (pp : K⸨X⸩) κ) ≤ 1 := by
  rw [aSeq, map_mul, v_pp_pow]
  exact mul_le_one' (exp_le_one_iff.mpr (by omega)) (v_ySeq (by simp) (by simp) κ)

lemma v_bSeq (κ : ℕ) : Valued.v (bSeq (pp : K⸨X⸩) κ) ≤ 1 := by
  rcases κ with _ | κ
  · simp [bSeq, ySeq]
  rw [bSeq, map_mul, V61.v_pp_zpow]
  exact mul_le_one' (exp_le_one_iff.mpr (by push_cast; omega)) (v_ySeq (by simp) (by simp) _)

/-- **Corollary 8** (v104): with `𝒜* = R(a)`, `ℬ* = R(b)` (the double sums `R_{2,ℓ}`,
`R^{(3)}_{2,ℓ}` with `a_κ`, `b_κ` in place of `u_{−κ}`, as in v103):

| | `(Q)∞·𝒜*` | `(Q)∞·ℬ*` |
|---|---|---|
| `F₁, ℓ = 1` | `z₀₀N(1,1) − Q⁴z₀₁N(4,1)` | `Q·z₀₀N(3,1) − z₀₁N(2,1)` |
| `F₁, ℓ = 2` | `Q⁴z₁₀N(4,1) − Q·z₁₁N(1,1)` | `z₁₀N(2,1) − Q²z₁₁N(3,1)` |
| `F₃, ℓ = 1` | `−z₀₀N(1,3) + Q·z₀₁N(1,4)` | `Q⁻¹(−z₀₀N(2,4) + z₀₁N(2,3))` |
| `F₃, ℓ = 2` | `Q·z₁₁N(1,3) − Q·z₁₀N(1,4)` | `z₁₁N(2,4) − Q⁻¹z₁₀N(2,3)` |

Scope: in `K⸨X⸩` (`K` any field) with `Q = X` (`pp`); `a_κ = aSeq`, `b_κ = bSeq`,
`N(r, s) = NRS r s`, `z_{ab} = zR a b`; `𝒜*`, `ℬ*` are `R1`, `R3` (the double sums of Theorem
111) at `u = a`, `u = b`. The proof is Theorem 111 and Theorem 112. The last sentence of the
corollary (products of theta series over `(Q)∞²`) is `corollary8_products`; "modular functions"
and the theta identities (M14) are not formalised.

[formalises: v104 Corollary 8 (table)] -/
theorem corollary8 :
    ((pp : K⸨X⸩); pp)_∞ * R1 (aSeq pp) 0 = zR 0 0 * NRS 1 1 - pp ^ 4 * zR 0 1 * NRS 4 1 ∧
    ((pp : K⸨X⸩); pp)_∞ * R1 (bSeq pp) 0 = pp * zR 0 0 * NRS 3 1 - zR 0 1 * NRS 2 1 ∧
    ((pp : K⸨X⸩); pp)_∞ * R1 (aSeq pp) 1 = pp ^ 4 * zR 1 0 * NRS 4 1 - pp * zR 1 1 * NRS 1 1 ∧
    ((pp : K⸨X⸩); pp)_∞ * R1 (bSeq pp) 1 = zR 1 0 * NRS 2 1 - pp ^ 2 * zR 1 1 * NRS 3 1 ∧
    ((pp : K⸨X⸩); pp)_∞ * R3 (aSeq pp) 0 = -(zR 0 0 * NRS 1 3) + pp * zR 0 1 * NRS 1 4 ∧
    ((pp : K⸨X⸩); pp)_∞ * R3 (bSeq pp) 0 =
      (pp : K⸨X⸩)⁻¹ * (-(zR 0 0 * NRS 2 4) + zR 0 1 * NRS 2 3) ∧
    ((pp : K⸨X⸩); pp)_∞ * R3 (aSeq pp) 1 = pp * zR 1 1 * NRS 1 3 - pp * zR 1 0 * NRS 1 4 ∧
    ((pp : K⸨X⸩); pp)_∞ * R3 (bSeq pp) 1 = zR 1 1 * NRS 2 4 - (pp : K⸨X⸩)⁻¹ * zR 1 0 * NRS 2 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := theorem112 (K := K)
  have hP := pochInf_ne (K := K)
  have hp := pp_ne_zero (K := K)
  have hz : (pp : K⸨X⸩) ^ (-2 : ℤ) = (pp ^ 2)⁻¹ := by rw [zpow_neg, zpow_ofNat]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [R1_zero v_aSeq, uP, uM, h1.tsum_eq, h3.tsum_eq]; field_simp
  · rw [R1_zero v_bSeq, uP, uM, h2.tsum_eq, h4.tsum_eq]; field_simp
  · rw [R1_one v_aSeq, uP, uM, h1.tsum_eq, h3.tsum_eq]; field_simp
  · rw [R1_one v_bSeq, uP, uM, h2.tsum_eq, h4.tsum_eq]; field_simp
  · rw [R3_zero v_aSeq, vP, vM, h5.tsum_eq, h7.tsum_eq, hz]; field_simp; ring
  · rw [R3_zero v_bSeq, vP, vM, h6.tsum_eq, h8.tsum_eq, hz]; field_simp; ring
  · rw [R3_one v_aSeq, vP, vM, h5.tsum_eq, h7.tsum_eq, hz]; field_simp
  · rw [R3_one v_bSeq, vP, vM, h6.tsum_eq, h8.tsum_eq, hz]; field_simp

/-- **Corollary 8** (v104), the products: `(Q)∞²·𝒜*` and `(Q)∞²·ℬ*` are sums of two products
`T_a·N(r, s)` of theta series, by the table and Rogers' identities `(Q)∞z₀₀ = T₂`,
`(Q)∞z₀₁ = T₃`, `(Q)∞z₁₀ = T₁`, `(Q)∞z₁₁ = T₄` (Theorem 118):

| | `(Q)∞²·𝒜*` | `(Q)∞²·ℬ*` |
|---|---|---|
| `F₁, ℓ = 1` | `T₂N(1,1) − Q⁴T₃N(4,1)` | `Q·T₂N(3,1) − T₃N(2,1)` |
| `F₁, ℓ = 2` | `Q⁴T₁N(4,1) − Q·T₄N(1,1)` | `T₁N(2,1) − Q²T₄N(3,1)` |
| `F₃, ℓ = 1` | `−T₂N(1,3) + Q·T₃N(1,4)` | `Q⁻¹(−T₂N(2,4) + T₃N(2,3))` |
| `F₃, ℓ = 2` | `Q·T₄N(1,3) − Q·T₁N(1,4)` | `T₄N(2,4) − Q⁻¹T₁N(2,3)` |

Scope: as `corollary8`; `T_a = Tser a` (the theta series of Theorem 118, as sums over `ℤ`). That
these are modular functions (they are quotients of theta functions) needs modular forms and is
not formalised.

[formalises: v104 Corollary 8 (products)] -/
theorem corollary8_products :
    ((pp : K⸨X⸩); pp)_∞ ^ 2 * R1 (aSeq pp) 0 = Tser 2 * NRS 1 1 - pp ^ 4 * Tser 3 * NRS 4 1 ∧
    ((pp : K⸨X⸩); pp)_∞ ^ 2 * R1 (bSeq pp) 0 = pp * Tser 2 * NRS 3 1 - Tser 3 * NRS 2 1 ∧
    ((pp : K⸨X⸩); pp)_∞ ^ 2 * R1 (aSeq pp) 1 = pp ^ 4 * Tser 1 * NRS 4 1 - pp * Tser 4 * NRS 1 1 ∧
    ((pp : K⸨X⸩); pp)_∞ ^ 2 * R1 (bSeq pp) 1 = Tser 1 * NRS 2 1 - pp ^ 2 * Tser 4 * NRS 3 1 ∧
    ((pp : K⸨X⸩); pp)_∞ ^ 2 * R3 (aSeq pp) 0 = -(Tser 2 * NRS 1 3) + pp * Tser 3 * NRS 1 4 ∧
    ((pp : K⸨X⸩); pp)_∞ ^ 2 * R3 (bSeq pp) 0 =
      (pp : K⸨X⸩)⁻¹ * (-(Tser 2 * NRS 2 4) + Tser 3 * NRS 2 3) ∧
    ((pp : K⸨X⸩); pp)_∞ ^ 2 * R3 (aSeq pp) 1 = pp * Tser 4 * NRS 1 3 - pp * Tser 1 * NRS 1 4 ∧
    ((pp : K⸨X⸩); pp)_∞ ^ 2 * R3 (bSeq pp) 1 =
      Tser 4 * NRS 2 4 - (pp : K⸨X⸩)⁻¹ * Tser 1 * NRS 2 3 := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := corollary8 (K := K)
  obtain ⟨t00, t01, t10, t11⟩ := theorem118 (K := K)
  rw [← t00, ← t01, ← t10, ← t11]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  [rw [sq, mul_assoc, c1]; rw [sq, mul_assoc, c2]; rw [sq, mul_assoc, c3]; rw [sq, mul_assoc, c4];
    rw [sq, mul_assoc, c5]; rw [sq, mul_assoc, c6]; rw [sq, mul_assoc, c7];
    rw [sq, mul_assoc, c8]] <;> ring

end MockTheta.V104
