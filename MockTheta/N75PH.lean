module

public import MockTheta.N75PG
import Mathlib.Tactic

/-!
# v179 Theorem 183 (b): the decomposition of the quadrant and the limits `K → ∞`

`n75_p_decomp`: the sum of the blocks over `0 ≤ k, l ≤ J + K′` is the sum of `τ(m, n)` over the
quadrant `m, n ≥ −NJ` cut at `N(K′ + 1)`, split into the corner `Σ c_{j,j′}`, the two strips
`Σ_j c_j Σ_n (term of I(γ, ε − 2bj))` and the positive quadrant. `n75_p_tH_summable`,
`n75_p_tI_tendsto`, `n75_p_fH_tendsto`: the limits of the parts.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.V189

variable {M : ℕ} {ζ : ℂ}

/-- The term `σ^n q^{(αn² + δn)/2}/(−q)_n` of `I(α, δ, σ)`. -/
def n75_p_tI (α δ : ℤ) (σ q : ℂ) (n : ℕ) : ℂ :=
  σ ^ n * q ^ ((α * n ^ 2 + δ * n) / 2) / qPochhammer (-q) q n

lemma n75_p_sum_shift (f : ℤ → ℂ) (n L : ℕ) :
    ∑ i ∈ range (n + L), f ((i : ℤ) - n) = ∑ j ∈ Icc 1 n, f (-(j : ℤ)) + ∑ m ∈ range L, f m := by
  rw [Finset.sum_range_add]
  congr 1
  · refine Finset.sum_nbij' (fun i ↦ n - i) (fun j ↦ n - j) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [mem_range, mem_Icc] at hi ⊢; omega
    · intro j hj; simp only [mem_range, mem_Icc] at hj ⊢; omega
    · intro i hi; simp only [mem_range, mem_Icc] at hi ⊢; omega
    · intro j hj; simp only [mem_range, mem_Icc] at hj ⊢; omega
    · intro i hi
      simp only [mem_range] at hi
      congr 1
      push_cast [hi.le]
      ring
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    push_cast
    ring

/-- **The decomposition.** -/
theorem n75_p_decomp (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {α δ γ ε : ℤ} (b : ℤ)
    (hα : Odd α) (hδ : Odd δ) (hγ : Odd γ) (hε : Odd ε) {σ σ' : ℂ} (hσ : σ ^ 2 = 1)
    (hσ' : σ' ^ 2 = 1) {t : ℝ} (ht : 0 < t) (J K : ℕ) :
    ∑ r ∈ range (2 * M), ∑ r' ∈ range (2 * M), ∑ k ∈ range (J + K + 1), ∑ l ∈ range (J + K + 1),
        (-1 : ℂ) ^ k * (-1) ^ l * n75_p_G M ζ α δ b γ ε σ σ' t r r' ((k : ℂ) - J) ((l : ℂ) - J) =
      ∑ p ∈ Icc 1 (2 * M * J) ×ˢ Icc 1 (2 * M * J),
          n75_cc α δ b γ ε σ σ' (ζ * cexp (-(t : ℂ))) p.1 p.2 +
        ∑ j ∈ Icc 1 (2 * M * J), n75_c α δ 0 σ (ζ * cexp (-(t : ℂ))) 0 j *
          ∑ n ∈ range (2 * M * (K + 1)), n75_p_tI γ (ε - 2 * b * j) σ' (ζ * cexp (-(t : ℂ))) n +
        ∑ j' ∈ Icc 1 (2 * M * J), n75_c γ ε 0 σ' (ζ * cexp (-(t : ℂ))) 0 j' *
          ∑ m ∈ range (2 * M * (K + 1)), n75_p_tI α (δ - 2 * b * j') σ (ζ * cexp (-(t : ℂ))) m +
        ∑ m ∈ range (2 * M * (K + 1)), ∑ n ∈ range (2 * M * (K + 1)),
          n75_tH α δ b γ ε σ σ' (ζ * cexp (-(t : ℂ))) m n := by
  set q := ζ * cexp (-(t : ℂ)) with hq
  have hq0 : q ≠ 0 := mul_ne_zero (hζ.ne_zero (by omega)) (Complex.exp_ne_zero _)
  set N := 2 * M with hNd
  set τ := n75_p_tau α δ b γ ε σ σ' q
  -- step 1: the blocks are the `τ` on the quadrant
  have h1 : ∑ r ∈ range N, ∑ r' ∈ range N, ∑ k ∈ range (J + K + 1), ∑ l ∈ range (J + K + 1),
        (-1 : ℂ) ^ k * (-1) ^ l * n75_p_G M ζ α δ b γ ε σ σ' t r r' ((k : ℂ) - J) ((l : ℂ) - J) =
      ∑ i ∈ range (N * (J + K + 1)), ∑ i' ∈ range (N * (J + K + 1)),
        τ ((i : ℤ) - (N * J : ℕ)) ((i' : ℤ) - (N * J : ℕ)) := by
    set X : ℕ → ℕ → ℕ → ℕ → ℂ := fun r r' k l ↦
      τ (2 * M * ((k : ℤ) - J) + r) (2 * M * ((l : ℤ) - J) + r') with hX
    have h0 : ∑ r ∈ range N, ∑ r' ∈ range N, ∑ k ∈ range (J + K + 1),
        ∑ l ∈ range (J + K + 1), (-1 : ℂ) ^ k * (-1) ^ l *
          n75_p_G M ζ α δ b γ ε σ σ' t r r' ((k : ℂ) - J) ((l : ℂ) - J) =
        ∑ r ∈ range N, ∑ r' ∈ range N, ∑ k ∈ range (J + K + 1),
          ∑ l ∈ range (J + K + 1), X r r' k l := by
      refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun r' hr' ↦ ?_
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      exact n75_p_G_int hζ hM b hα hδ hγ hε hσ hσ' ht (mem_range.1 hr) (mem_range.1 hr') k l J
    have hc : ∑ r ∈ range N, ∑ r' ∈ range N, ∑ k ∈ range (J + K + 1),
          ∑ l ∈ range (J + K + 1), X r r' k l =
        ∑ k ∈ range (J + K + 1), ∑ r ∈ range N, ∑ l ∈ range (J + K + 1),
          ∑ r' ∈ range N, X r r' k l := by
      calc _ = ∑ r ∈ range N, ∑ k ∈ range (J + K + 1), ∑ r' ∈ range N,
              ∑ l ∈ range (J + K + 1), X r r' k l :=
            Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
        _ = ∑ r ∈ range N, ∑ k ∈ range (J + K + 1), ∑ l ∈ range (J + K + 1),
              ∑ r' ∈ range N, X r r' k l :=
            Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [h0, hc, n75_m_sum_range_mul (fun i ↦ ∑ i' ∈ range (N * (J + K + 1)),
      τ ((i : ℤ) - (N * J : ℕ)) ((i' : ℤ) - (N * J : ℕ))) N (J + K + 1)]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [n75_m_sum_range_mul (fun i' ↦ τ (((N * k + r : ℕ) : ℤ) - (N * J : ℕ))
      ((i' : ℤ) - (N * J : ℕ))) N (J + K + 1)]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r' _ ↦ ?_
    have e1 : (((N * k + r : ℕ) : ℤ) - (N * J : ℕ)) = 2 * M * ((k : ℤ) - J) + r := by
      simp only [hNd]; push_cast; ring
    have e2 : (((N * l + r' : ℕ) : ℤ) - (N * J : ℕ)) = 2 * M * ((l : ℤ) - J) + r' := by
      simp only [hNd]; push_cast; ring
    show X r r' k l = τ (((N * k + r : ℕ) : ℤ) - (N * J : ℕ)) (((N * l + r' : ℕ) : ℤ) - (N * J : ℕ))
    rw [e1, e2]
  rw [h1]
  have hNK : N * (J + K + 1) = N * J + N * (K + 1) := by ring
  rw [hNK]
  set L := N * (K + 1)
  -- step 2: split each variable
  have hsplit := fun (g : ℤ → ℂ) ↦ n75_p_sum_shift g (N * J) L
  rw [hsplit (fun a ↦ ∑ i' ∈ range (N * J + L), τ a ((i' : ℤ) - (N * J : ℕ)))]
  beta_reduce
  have hs2 : ∀ a : ℤ, ∑ i' ∈ range (N * J + L), τ a ((i' : ℤ) - (N * J : ℕ)) =
      ∑ j' ∈ Icc 1 (N * J), τ a (-(j' : ℤ)) + ∑ n ∈ range L, τ a (n : ℤ) :=
    fun a ↦ hsplit (τ a)
  simp_rw [hs2]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  -- the four parts
  have hA : ∑ j ∈ Icc 1 (N * J), ∑ j' ∈ Icc 1 (N * J), τ (-(j : ℤ)) (-(j' : ℤ)) =
      ∑ p ∈ Icc 1 (2 * M * J) ×ˢ Icc 1 (2 * M * J), n75_cc α δ b γ ε σ σ' q p.1 p.2 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun j' hj' ↦ ?_
    rw [mem_Icc] at hj hj'
    exact n75_p_tau_negneg hα hδ hγ hε hq0 (by omega) (by omega)
  have hB : ∑ j ∈ Icc 1 (N * J), ∑ n ∈ range L, τ (-(j : ℤ)) (n : ℤ) =
      ∑ j ∈ Icc 1 (2 * M * J), n75_c α δ 0 σ q 0 j *
        ∑ n ∈ range (2 * M * (K + 1)), n75_p_tI γ (ε - 2 * b * j) σ' q n := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [mem_Icc] at hj
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    exact n75_p_tau_negnn hγ hε hq0 (by omega) n
  have hC : ∑ m ∈ range L, ∑ j' ∈ Icc 1 (N * J), τ (m : ℤ) (-(j' : ℤ)) =
      ∑ j' ∈ Icc 1 (2 * M * J), n75_c γ ε 0 σ' q 0 j' *
        ∑ m ∈ range (2 * M * (K + 1)), n75_p_tI α (δ - 2 * b * j') σ q m := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' hj' ↦ ?_
    rw [mem_Icc] at hj'
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    exact n75_p_tau_nnneg hα hδ hq0 (by omega) m
  have hD : ∑ m ∈ range L, ∑ n ∈ range L, τ (m : ℤ) (n : ℤ) =
      ∑ m ∈ range (2 * M * (K + 1)), ∑ n ∈ range (2 * M * (K + 1)),
        n75_tH α δ b γ ε σ σ' q m n :=
    Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦
      n75_p_tau_nn hα hδ hγ hε hq0 m n
  rw [hA, hB, hC, hD]
  ring

/-- **The partial sums of `I`** along `n < N(K + 1)` tend to `I(α, δ, σ)`. -/
theorem n75_p_tI_tendsto (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {α δ : ℤ} (hα1 : 1 ≤ α)
    (hα : Odd α) (hδ : Odd δ) {σ : ℂ} (hσ : σ ^ 2 = 1) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    Tendsto (fun K : ℕ ↦ ∑ n ∈ range (2 * M * (K + 1)), n75_p_tI α δ σ (ζ * cexp (-(t : ℂ))) n)
      atTop (𝓝 (n75_I α δ 0 σ (ζ * cexp (-(t : ℂ))) 0)) := by
  rw [n75_m_I_eq (b := 0) hζ hM hα1 hα hδ hσ ht ht1 0]
  have e : ∀ K : ℕ, ∑ n ∈ range (2 * M * (K + 1)), n75_p_tI α δ σ (ζ * cexp (-(t : ℂ))) n =
      ∑ r ∈ range (2 * M), ∑ k ∈ range (K + 1),
        (-1) ^ k * n75_m_G M ζ α δ 0 σ t 0 r k := by
    intro K
    rw [n75_m_sum_range_mul _ (2 * M) (K + 1), Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [n75_m_G_nonneg hζ hM hα hδ hσ ht 0 r k]
    unfold n75_p_tI
    simp
  simp_rw [e]
  refine tendsto_finsetSum _ fun r hr ↦ ?_
  have := (n75_m_summable (δ := δ) (b := 0) hζ hM hα1 hσ ht ht1 0 r
    (mem_range.1 hr)).hasSum.tendsto_sum_nat
  exact this.comp (tendsto_add_atTop_nat 1)

/-- **The double series converges absolutely.** -/
theorem n75_p_tH_summable (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {α δ b γ ε : ℤ}
    (hα1 : 1 ≤ α) (hγ1 : 1 ≤ γ) (hb : b ^ 2 < α * γ) (hα : Odd α) (hδ : Odd δ) (hγ : Odd γ)
    (hε : Odd ε) {σ σ' : ℂ} (hσ : σ ^ 2 = 1) (hσ' : σ' ^ 2 = 1) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) :
    Summable (fun p : ℕ × ℕ ↦ n75_tH α δ b γ ε σ σ' (ζ * cexp (-(t : ℂ))) p.1 p.2) := by
  obtain ⟨C, hC, hcr⟩ := n75_p_crude (δ := δ) (ε := ε) hζ hM hα1 hγ1 hb hσ hσ' 0 ht ht1
  have hq0 : ζ * cexp (-(t : ℂ)) ≠ 0 := mul_ne_zero (hζ.ne_zero (by omega)) (Complex.exp_ne_zero _)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set N := 2 * M with hNd
  have hN : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set T : ℝ := (2 * M : ℝ) ^ 2 * t with hT
  have hT0 : 0 < T := by positivity
  set ρ := Real.exp (-(T / N))
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.2 (by have : 0 < T / N := by positivity
                                                linarith)
  have hgeo : Summable (fun n : ℕ ↦ ρ ^ n) := summable_geometric_of_lt_one hρ0 hρ1
  -- the bound on one variable
  have hw : ∀ m : ℕ, n75_p_w M 0 t ((m / N : ℕ) : ℂ) ^ 2 ≤ Real.exp T * ρ ^ m := by
    intro m
    have h1 : n75_p_w M 0 t ((m / N : ℕ) : ℂ) ≤ 1 := n75_p_w_le_one _ _ _ _
    have h0 : 0 ≤ n75_p_w M 0 t ((m / N : ℕ) : ℂ) := (n75_p_w_pos _ _ _ _).le
    have hsq : n75_p_w M 0 t ((m / N : ℕ) : ℂ) ^ 2 ≤ n75_p_w M 0 t ((m / N : ℕ) : ℂ) := by
      nlinarith
    refine hsq.trans ?_
    unfold n75_p_w
    simp only [natCast_re, CharP.cast_eq_zero, sub_zero]
    have hk : (m : ℝ) < N * ((m / N : ℕ) + 1) := by
      have := Nat.lt_mul_div_succ m hN
      exact_mod_cast this
    have hk0 : (0 : ℝ) ≤ (m / N : ℕ) := Nat.cast_nonneg _
    rw [max_eq_left (by positivity), show ρ ^ m = Real.exp (m * -(T / N)) by
      rw [Real.exp_nat_mul], ← Real.exp_add]
    apply Real.exp_le_exp.2
    have : T * (m : ℝ) / N < T * ((m / N : ℕ) + 1) := by
      rw [div_lt_iff₀ hNr]; nlinarith
    have e : (m : ℝ) * -(T / N) = -(T * m / N) := by ring
    rw [hT] at this ⊢
    rw [e]
    nlinarith
  have hbound : ∀ p : ℕ × ℕ, ‖n75_tH α δ b γ ε σ σ' (ζ * cexp (-(t : ℂ))) p.1 p.2‖ ≤
      (C * Real.exp T * Real.exp T) * (ρ ^ p.1 * ρ ^ p.2) := by
    rintro ⟨m, n⟩
    have hm := Nat.mod_lt m hN
    have hn := Nat.mod_lt n hN
    have hG := n75_p_G_int hζ hM b hα hδ hγ hε hσ hσ' ht hm hn (m / N) (n / N) 0
    have e1 : (2 * M * (((m / N : ℕ) : ℤ) - (0 : ℕ)) + (m % N : ℕ) : ℤ) = ((m : ℕ) : ℤ) := by
      have := Nat.div_add_mod m N
      rw [Nat.cast_zero, sub_zero]
      exact_mod_cast this
    have e2 : (2 * M * (((n / N : ℕ) : ℤ) - (0 : ℕ)) + (n % N : ℕ) : ℤ) = ((n : ℕ) : ℤ) := by
      have := Nat.div_add_mod n N
      rw [Nat.cast_zero, sub_zero]
      exact_mod_cast this
    rw [e1, e2, n75_p_tau_nn hα hδ hγ hε hq0] at hG
    simp only
    rw [← hG, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_pow,
      one_mul, one_mul]
    have := hcr (m % N) (n % N) hm hn ((m / N : ℕ) : ℂ) ((n / N : ℕ) : ℂ)
      (by simp; linarith) (by simp; linarith)
      (by simp; exact div_nonneg (n75_m_Θ0_pos hα1).le (by positivity))
      (by simp; exact div_nonneg (n75_m_Θ0_pos hγ1).le (by positivity))
    refine this.trans ?_
    have h1 := hw m
    have h2 := hw n
    have h3 : 0 ≤ n75_p_w M 0 t ((m / N : ℕ) : ℂ) ^ 2 := by positivity
    have h4 : 0 ≤ n75_p_w M 0 t ((n / N : ℕ) : ℂ) ^ 2 := by positivity
    calc C * (n75_p_w M 0 t ((m / N : ℕ) : ℂ) ^ 2 * n75_p_w M 0 t ((n / N : ℕ) : ℂ) ^ 2)
        ≤ C * ((Real.exp T * ρ ^ m) * (Real.exp T * ρ ^ n)) := by gcongr
      _ = _ := by ring
  refine Summable.of_norm_bounded ?_ hbound
  exact (Summable.mul_of_nonneg hgeo hgeo (fun _ ↦ by positivity)
    (fun _ ↦ by positivity)).mul_left _

/-- **The square partial sums of `f`** tend to `f`. -/
theorem n75_p_fH_tendsto {α δ b γ ε : ℤ} {σ σ' q : ℂ}
    (hs : Summable (fun p : ℕ × ℕ ↦ n75_tH α δ b γ ε σ σ' q p.1 p.2)) (N : ℕ) (hN : 0 < N) :
    Tendsto (fun K : ℕ ↦ ∑ m ∈ range (N * (K + 1)), ∑ n ∈ range (N * (K + 1)),
      n75_tH α δ b γ ε σ σ' q m n) atTop (𝓝 (n75_fH α δ b γ ε σ σ' q)) := by
  have hmono : Monotone (fun K : ℕ ↦ range (N * (K + 1)) ×ˢ range (N * (K + 1))) := by
    intro K K' h
    apply Finset.product_subset_product <;>
      exact Finset.range_subset_range.2 (Nat.mul_le_mul_left _ (by omega))
  have hcov : Tendsto (fun K : ℕ ↦ range (N * (K + 1)) ×ˢ range (N * (K + 1))) atTop atTop := by
    refine Filter.tendsto_atTop_finset_of_monotone hmono fun p ↦ ⟨p.1 + p.2, ?_⟩
    simp only [mem_product, mem_range]
    constructor <;> nlinarith
  have := hs.hasSum.comp hcov
  refine this.congr fun K ↦ ?_
  simp only [Function.comp_apply]
  rw [Finset.sum_product]

end MockTheta.N75
