module

public import MockTheta.Bailey135
public import MockTheta.SchurForms
import Mathlib.Tactic

/-!
# v135 Theorem 130: the eight pairings

In formal Laurent series `K⸨X⸩` with `r = X`, `Q = X²`: the sums `𝔘`, `𝔘°`, `𝔙`, `𝔙°` of v125
applied to `a_κ = Q^κ e_κ` and `b_κ = Q^{κ−1} D_κ` (`aSeq`, `bSeq` of Lemma P82 at `q = Q`). Each
pairing expands `x_κ` by Lemma P82 into a finite sum over `j ∈ ℤ`, swaps the two sums (the double
family is summable) and evaluates the columns by the sums (D), (S), (H), (K) of Lemma P108.
-/

open Finset Filter WithZero Function
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.Bailey13

open MockTheta.V73 MockTheta.V152 MockTheta.Theorem31 MockTheta.PropN MockTheta.V107

variable {K : Type*} [Field K]

/-! ### Theorem 130: the double sums -/

lemma bp_v_qChoose {q : K⸨X⸩} (hq : Valued.v q ≤ 1) (n k : ℕ) :
    Valued.v (qChoose q n k) ≤ 1 := by
  induction n generalizing k with
  | zero => rcases k with _ | k <;> simp
  | succ n ih =>
    rcases k with _ | k
    · simp
    · rw [qChoose_succ_succ]
      exact Valuation.map_add_le _ (ih k) (by
        rw [map_mul, map_pow]; exact mul_le_one' (pow_le_one' hq _) (ih _))

lemma bp_v_gb (L : ℕ) (c : ℤ) : Valued.v (gb ((pp : K⸨X⸩) ^ 2) L c) ≤ 1 := by
  unfold gb; split_ifs
  · exact bp_v_qChoose (bp_v_pow_le 2) _ _
  · simp

/-- The double family of Theorem 130:
`w_m·Q^{e(j)}([L_m; s_m − 5j − c₁] − [L_m; s_m − 5j − c₂])`. -/
noncomputable def bp_F2 (w : ℕ → K⸨X⸩) (L : ℕ → ℕ) (s : ℕ → ℤ) (e : ℤ → ℤ) (c₁ c₂ : ℤ)
    (x : ℕ × ℤ) : K⸨X⸩ :=
  w x.1 * (((pp : K⸨X⸩) ^ 2) ^ (e x.2) *
    (gb ((pp : K⸨X⸩) ^ 2) (L x.1) (s x.1 - 5 * x.2 - c₁) -
      gb ((pp : K⸨X⸩) ^ 2) (L x.1) (s x.1 - 5 * x.2 - c₂)))

lemma bp_F2_zero {w : ℕ → K⸨X⸩} {L : ℕ → ℕ} {s : ℕ → ℤ} {e : ℤ → ℤ} {c₁ c₂ : ℤ}
    (hL : ∀ m, (L m : ℤ) ≤ 2 * s m + 1) (hs : ∀ m, 0 ≤ s m ∧ s m ≤ m + 1)
    (hc : 0 ≤ c₁ ∧ c₁ ≤ 2 ∧ 0 ≤ c₂ ∧ c₂ ≤ 2) (m : ℕ) (j : ℤ) (hj : (m : ℤ) + 1 < |j|) :
    bp_F2 w L s e c₁ c₂ (m, j) = 0 := by
  have h1 := hL m; have h2 := hs m
  have hj' : (m : ℤ) + 1 < j ∨ (m : ℤ) + 1 < -j := lt_abs.mp hj
  simp only [bp_F2]
  rw [gb_of_lt _ _ (by omega), gb_of_lt _ _ (by omega), sub_self, mul_zero, mul_zero]

lemma bp_summable_F2 {w : ℕ → K⸨X⸩} {L : ℕ → ℕ} {s : ℕ → ℤ} {e : ℤ → ℤ} {c₁ c₂ : ℤ}
    (hL : ∀ m, (L m : ℤ) ≤ 2 * s m + 1) (hs : ∀ m, 0 ≤ s m ∧ s m ≤ m + 1)
    (hc : 0 ≤ c₁ ∧ c₁ ≤ 2 ∧ 0 ≤ c₂ ∧ c₂ ≤ 2) (he : ∀ j, 0 ≤ e j)
    (hw : ∀ m, Valued.v (w m) ≤ exp (-((m : ℤ) ^ 2 - 3 * m - 2))) :
    Summable (bp_F2 w L s e c₁ c₂) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  set N : ℕ := D.toNat + 10
  have hfin : ((Set.Iio N) ×ˢ (Set.Icc (-(N : ℤ)) N)).Finite :=
    (Set.finite_Iio N).prod (Set.finite_Icc _ _)
  filter_upwards [hfin.eventually_cofinite_notMem] with x hx
  obtain ⟨m, j⟩ := x
  by_cases hj : (m : ℤ) + 1 < |j|
  · rw [bp_F2_zero hL hs hc m j hj, map_zero]; exact zero_le
  · have hm : N ≤ m := by
      by_contra h
      apply hx
      simp only [Set.mem_prod, Set.mem_Iio, Set.mem_Icc]
      refine ⟨by omega, ?_⟩
      rw [not_lt, abs_le] at hj
      omega
    simp only [bp_F2, map_mul, map_zpow₀]
    calc Valued.v (w m) * (Valued.v ((pp : K⸨X⸩) ^ 2) ^ e j *
          Valued.v (gb ((pp : K⸨X⸩) ^ 2) (L m) (s m - 5 * j - c₁) -
            gb ((pp : K⸨X⸩) ^ 2) (L m) (s m - 5 * j - c₂)))
        ≤ exp (-((m : ℤ) ^ 2 - 3 * m - 2)) * (1 * 1) := by
          refine mul_le_mul' (hw m) (mul_le_mul' ?_ ?_)
          · rw [v_pp_pow, ← exp_zsmul, ← exp_zero, exp_le_exp]
            have := he j; simp only [smul_eq_mul]; nlinarith
          · exact Valuation.map_sub_le _ (bp_v_gb _ _) (bp_v_gb _ _)
      _ ≤ exp (-D) := by
          rw [mul_one, mul_one, exp_le_exp]
          have : (N : ℤ) ≤ m := by exact_mod_cast hm
          have h1 : D ≤ (D.toNat : ℤ) := Int.self_le_toNat D
          have h2 : (N : ℤ) = D.toNat + 10 := by simp [N]
          nlinarith

lemma bp_row {g : ℤ → K⸨X⸩} (hg : (support g).Finite) : HasSum g (∑ᶠ j, g j) := by
  rw [finsum_eq_sum _ hg]
  exact hasSum_sum_of_ne_finset_zero fun b hb ↦ by simpa using hb

lemma bp_F2_row {w : ℕ → K⸨X⸩} {L : ℕ → ℕ} {s : ℕ → ℤ} {e : ℤ → ℤ} {c₁ c₂ : ℤ}
    (hL : ∀ m, (L m : ℤ) ≤ 2 * s m + 1) (hs : ∀ m, 0 ≤ s m ∧ s m ≤ m + 1)
    (hc : 0 ≤ c₁ ∧ c₁ ≤ 2 ∧ 0 ≤ c₂ ∧ c₂ ≤ 2) (m : ℕ) :
    HasSum (fun j ↦ bp_F2 w L s e c₁ c₂ (m, j)) (w m * ∑ᶠ j : ℤ, ((pp : K⸨X⸩) ^ 2) ^ (e j) *
      (gb ((pp : K⸨X⸩) ^ 2) (L m) (s m - 5 * j - c₁) -
        gb ((pp : K⸨X⸩) ^ 2) (L m) (s m - 5 * j - c₂))) := by
  refine (bp_row ?_).mul_left (w m)
  refine (Set.finite_Icc (-(m : ℤ) - 1) (m + 1)).subset fun j hj ↦ ?_
  simp only [Set.mem_Icc]
  by_contra h
  apply hj
  have := bp_F2_zero (w := fun _ ↦ (1 : K⸨X⸩)) (e := e) hL hs hc m j (by rw [lt_abs]; omega)
  simpa [bp_F2] using this

/-- The interchange: rows and columns of a summable family on `ℕ × ℤ` have the same sum. -/
lemma bp_pair {f : ℕ × ℤ → K⸨X⸩} (hf : Summable f) {row : ℕ → K⸨X⸩} {n : ℤ → K⸨X⸩}
    {P : K⸨X⸩} (hP : P ≠ 0) (hr : ∀ i, HasSum (fun j ↦ f (i, j)) (row i))
    (hc : ∀ j, HasSum (fun i ↦ f (i, j)) (P * n j)) : ∑' i, row i = P * ∑' j, n j := by
  have h1 := hf.hasSum.prod_fiberwise hr
  have hf' : HasSum (f ∘ Equiv.prodComm ℤ ℕ) (∑' x, f x) :=
    (Equiv.prodComm ℤ ℕ).hasSum_iff.mpr hf.hasSum
  have h2 := hf'.prod_fiberwise fun j ↦ hc j
  have h3 : HasSum n ((∑' x, f x) / P) :=
    (h2.div_const P).congr_fun fun j ↦ by rw [mul_div_cancel_left₀ _ hP]
  rw [h1.tsum_eq, h3.tsum_eq]
  field_simp

lemma bp_gb_div (L : ℕ) (c : ℤ) :
    gb ((pp : K⸨X⸩) ^ 2) L c * (((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_L)⁻¹ =
      bp_ι c * bp_ι ((L : ℤ) - c) := by
  rcases lt_or_ge c 0 with h | h
  · rw [gb_of_lt _ _ (Or.inl h), bp_ι_neg h]; ring
  rcases lt_or_ge (L : ℤ) c with h' | h'
  · rw [gb_of_lt _ _ (Or.inr h'), bp_ι_neg (m := (L : ℤ) - c) (by omega)]; ring
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, c = k := ⟨c.toNat, by omega⟩
  have hk : k ≤ L := by omega
  rw [show (L : ℤ) - k = ((L - k : ℕ) : ℤ) by omega, bp_ι_nat, bp_ι_nat]
  simp only [gb, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
  have hc := qChoose_mul_qPochhammer_mul_qPochhammer (q := (pp : K⸨X⸩) ^ 2) hk
  have := bp_isBase2.poch_ne_zero (K := K) k
  have := bp_isBase2.poch_ne_zero (K := K) (L - k)
  have hL := bp_isBase2.poch_ne_zero (K := K) L
  have : qChoose ((pp : K⸨X⸩) ^ 2) L k ≠ 0 := fun h0 ↦ hL (by rw [← hc, h0]; ring)
  rw [← hc]
  field_simp

lemma bp_Qz' (e : ℤ) : ((pp : K⸨X⸩) ^ 2) ^ e = pp ^ (2 * e) := by
  rw [zpow_mul, zpow_ofNat]

lemma bp_ee {a b c : ℤ} (h : a + b = c) : (pp : K⸨X⸩) ^ a * pp ^ b = pp ^ c := by
  rw [← zpow_add₀ pp_ne_zero, h]

/-- `N(ρ, σ) = Σ_{n∈ℤ} (r^{45n²+(9ρ−5σ)n} − r^{45n²+(9ρ+5σ)n+ρσ})`. -/
noncomputable def bp_N (ρ σ : ℤ) : K⸨X⸩ :=
  ∑' n : ℤ, ((pp : K⸨X⸩) ^ (45 * n ^ 2 + (9 * ρ - 5 * σ) * n) -
    pp ^ (45 * n ^ 2 + (9 * ρ + 5 * σ) * n + ρ * σ))

/-! #### `𝔘` -/

/-- `𝔘[x] = Σ_{i≥0} r^{i²−2i}(−r; Q)_i x_{2i}/(Q)_{2i}`. -/
noncomputable def bp_U (x : ℕ → K⸨X⸩) : K⸨X⸩ :=
  ∑' i : ℕ, (pp : K⸨X⸩) ^ ((i : ℤ) ^ 2 - 2 * i) * (-pp; (pp : K⸨X⸩) ^ 2)_i * x (2 * i) /
    ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_(2 * i)

/-- The weight of `𝔘` times `Qⁱ`. -/
noncomputable def bp_wU (i : ℕ) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ ((i : ℤ) ^ 2 - 2 * i) * (-pp; (pp : K⸨X⸩) ^ 2)_i /
    ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_(2 * i) * ((pp : K⸨X⸩) ^ 2) ^ i

lemma bp_v_wU (i : ℕ) : Valued.v (bp_wU (K := K) i) ≤ exp (-((i : ℤ) ^ 2 - 3 * i - 2)) := by
  have h1 := bp_v_pochNeg (K := K) i
  simp only [bp_wU, map_mul, map_div₀, bp_v_zpow, bp_isBase2.v_poch, div_one]
  rw [← pow_mul, v_pp_pow]
  calc _ ≤ exp (-((i : ℤ) ^ 2 - 2 * i)) * 1 * exp (-(((2 * i : ℕ)) : ℤ)) := by gcongr
    _ ≤ _ := by rw [mul_one, ← exp_add, exp_le_exp]; push_cast; nlinarith

lemma bp_wU_gb (i : ℕ) (m : ℤ) :
    bp_wU i * gb ((pp : K⸨X⸩) ^ 2) (2 * i) ((i : ℤ) - m) = bp_sD m i := by
  have h := bp_gb_div (K := K) (2 * i) ((i : ℤ) - m)
  rw [show ((2 * i : ℕ) : ℤ) - ((i : ℤ) - m) = i + m by push_cast; ring] at h
  simp only [bp_wU, bp_sD]
  rw [mul_assoc _ (bp_ι _), ← h, bp_zsplit (i ^ 2) (2 * i) (by push_cast; ring), pow_mul]
  have := bp_isBase2.poch_ne_zero (K := K) (2 * i)
  have := pow_ne_zero i (pow_ne_zero 2 (pp_ne_zero (K := K)))
  field_simp

lemma bp_colU (e : ℤ → ℤ) (c₁ c₂ : ℤ) (j : ℤ) :
    HasSum (fun i ↦ bp_F2 bp_wU (fun i ↦ 2 * i) (fun i ↦ (i : ℤ)) e c₁ c₂ (i, j))
      (((pp : K⸨X⸩) ^ 2) ^ (e j) * ((pp : K⸨X⸩) ^ ((5 * j + c₁) ^ 2) * bp_Pr -
        (pp : K⸨X⸩) ^ ((5 * j + c₂) ^ 2) * bp_Pr)) := by
  have h := ((bp_sumD (K := K) (5 * j + c₁)).sub (bp_sumD (5 * j + c₂))).mul_left
    (((pp : K⸨X⸩) ^ 2) ^ (e j))
  refine h.congr_fun fun i ↦ ?_
  simp only [bp_F2]
  rw [show (i : ℤ) - 5 * j - c₁ = i - (5 * j + c₁) by ring,
    show (i : ℤ) - 5 * j - c₂ = i - (5 * j + c₂) by ring, ← bp_wU_gb, ← bp_wU_gb]
  ring

lemma bp_Pr_ne : (bp_Pr : K⸨X⸩) ≠ 0 :=
  div_ne_zero (isUnit_qPochhammerInf (isTopNil_of_v (by rw [Valuation.map_neg, v_pp]))
    bp_isBase2.isTopNil).ne_zero bp_pochInf_ne

lemma bp_PQ_ne : (bp_PQ : K⸨X⸩) ≠ 0 :=
  div_ne_zero (isUnit_qPochhammerInf (isTopNil_of_v (by
    rw [Valuation.map_neg, v_pp_pow, exp_le_exp]; norm_num))
    bp_isBase2.isTopNil).ne_zero bp_pochInf_ne

/-- Merge the powers of `r` in a column value and compare exponents. -/
macro "bp_zfin" : tactic => `(tactic| (
  simp only [bp_Qz', mul_sub, sub_mul, ← mul_assoc, ← zpow_add₀ pp_ne_zero]
  ring_nf))

/-! #### `𝔘°` -/

/-- `𝔘°[x] = Σ_{i≥0} Q^{i(i−1)/2}(−Q; Q)_i x_{2i+1}/(Q)_{2i+1}`. -/
noncomputable def bp_Uo (x : ℕ → K⸨X⸩) : K⸨X⸩ :=
  ∑' i : ℕ, (pp : K⸨X⸩) ^ (i ^ 2 - i) * (-(pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_i * x (2 * i + 1) /
    ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_(2 * i + 1)

/-- The weight of `𝔘°` times `Qⁱ`. -/
noncomputable def bp_wUo (i : ℕ) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ (i ^ 2 - i) * (-(pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_i /
    ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_(2 * i + 1) * ((pp : K⸨X⸩) ^ 2) ^ i

lemma bp_v_wUo (κ : ℕ) (i : ℕ) :
    Valued.v (((pp : K⸨X⸩) ^ 2) ^ κ * bp_wUo (K := K) i) ≤ exp (-((i : ℤ) ^ 2 - 3 * i - 2)) := by
  have h1 := bp_v_pochNegQ (K := K) i
  have hi : i ≤ i ^ 2 := by nlinarith
  simp only [bp_wUo, map_mul, map_div₀, bp_isBase2.v_poch, div_one]
  rw [← pow_mul, ← pow_mul, v_pp_pow, v_pp_pow, v_pp_pow]
  calc _ ≤ exp (-(((2 * κ : ℕ)) : ℤ)) * (exp (-(((i ^ 2 - i : ℕ)) : ℤ)) * 1 *
        exp (-(((2 * i : ℕ)) : ℤ))) := by gcongr
    _ ≤ _ := by
        rw [mul_one, ← exp_add, ← exp_add, exp_le_exp]; push_cast [hi]; nlinarith

lemma bp_wUo_gb (i : ℕ) (m : ℤ) :
    bp_wUo i * gb ((pp : K⸨X⸩) ^ 2) (2 * i + 1) ((i : ℤ) - m) = bp_sS m i := by
  have h := bp_gb_div (K := K) (2 * i + 1) ((i : ℤ) - m)
  rw [show ((2 * i + 1 : ℕ) : ℤ) - ((i : ℤ) - m) = i + m + 1 by push_cast; ring] at h
  simp only [bp_wUo, bp_sS]
  have hi : i ≤ i ^ 2 := by nlinarith
  rw [mul_assoc _ (bp_ι _), ← h, show i ^ 2 + i = (i ^ 2 - i) + 2 * i by omega, pow_add,
    pow_mul]
  have := bp_isBase2.poch_ne_zero (K := K) (2 * i + 1)
  field_simp

lemma bp_colUo (κ : ℕ) (e : ℤ → ℤ) (c₁ c₂ : ℤ) (j : ℤ) :
    HasSum (fun i ↦ bp_F2 (fun i ↦ ((pp : K⸨X⸩) ^ 2) ^ κ * bp_wUo i) (fun i ↦ 2 * i + 1)
      (fun i ↦ (i : ℤ)) e c₁ c₂ (i, j))
      (((pp : K⸨X⸩) ^ 2) ^ (e j) * (((pp : K⸨X⸩) ^ 2) ^ κ *
        ((pp : K⸨X⸩) ^ ((5 * j + c₁) * (5 * j + c₁ + 1)) * bp_PQ -
          (pp : K⸨X⸩) ^ ((5 * j + c₂) * (5 * j + c₂ + 1)) * bp_PQ))) := by
  have h := (((bp_sumS (K := K) (5 * j + c₁)).sub (bp_sumS (5 * j + c₂))).mul_left
    (((pp : K⸨X⸩) ^ 2) ^ κ)).mul_left (((pp : K⸨X⸩) ^ 2) ^ (e j))
  refine h.congr_fun fun i ↦ ?_
  simp only [bp_F2]
  rw [show (i : ℤ) - 5 * j - c₁ = i - (5 * j + c₁) by ring,
    show (i : ℤ) - 5 * j - c₂ = i - (5 * j + c₂) by ring, ← bp_wUo_gb, ← bp_wUo_gb]
  ring

/-! #### `𝔙` -/

/-- `𝔙[x] = Σ_{i≥0} r^{i²−4i}(−r; Q)_i x_{2i+1}/(Q)_{2i}`. -/
noncomputable def bp_Vs (x : ℕ → K⸨X⸩) : K⸨X⸩ :=
  ∑' i : ℕ, (pp : K⸨X⸩) ^ ((i : ℤ) ^ 2 - 4 * i) * (-pp; (pp : K⸨X⸩) ^ 2)_i * x (2 * i + 1) /
    ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_(2 * i)

/-- The weight of `𝔙` times `Qⁱ`. -/
noncomputable def bp_wV (i : ℕ) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ ((i : ℤ) ^ 2 - 4 * i) * (-pp; (pp : K⸨X⸩) ^ 2)_i /
    ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_(2 * i) * ((pp : K⸨X⸩) ^ 2) ^ i

lemma bp_v_wV (κ : ℕ) (i : ℕ) :
    Valued.v (((pp : K⸨X⸩) ^ 2) ^ κ * bp_wV (K := K) i) ≤ exp (-((i : ℤ) ^ 2 - 3 * i - 2)) := by
  have h1 := bp_v_pochNeg (K := K) i
  simp only [bp_wV, map_mul, map_div₀, bp_v_zpow, bp_isBase2.v_poch, div_one]
  rw [← pow_mul, ← pow_mul, v_pp_pow, v_pp_pow]
  calc _ ≤ exp (-(((2 * κ : ℕ)) : ℤ)) * (exp (-((i : ℤ) ^ 2 - 4 * i)) * 1 *
        exp (-(((2 * i : ℕ)) : ℤ))) := by gcongr
    _ ≤ _ := by
        rw [mul_one, ← exp_add, ← exp_add, exp_le_exp]; push_cast; nlinarith

lemma bp_wV_gb (i : ℕ) (m : ℤ) :
    bp_wV i * gb ((pp : K⸨X⸩) ^ 2) (2 * i + 1) ((i : ℤ) - m) = bp_sH m i := by
  have h := bp_gb_div (K := K) (2 * i + 1) ((i : ℤ) - m)
  rw [show ((2 * i + 1 : ℕ) : ℤ) - ((i : ℤ) - m) = i + m + 1 by push_cast; ring] at h
  simp only [bp_wV, bp_sH]
  rw [mul_assoc _ (bp_ι _), ← h, bp_zsplit (i ^ 2) (4 * i) (by push_cast; ring),
    bp_zsplit (i ^ 2) (2 * i) (by push_cast; ring), bp_poch_succQ, pow_mul]
  have := bp_isBase2.poch_ne_zero (K := K) (2 * i)
  have := bp_one_sub_ne (K := K) (k := 2 * i + 1) (by omega)
  have := pp_ne_zero (K := K)
  field_simp
  ring

lemma bp_colV (κ : ℕ) (e : ℤ → ℤ) (c₁ c₂ : ℤ) (hc : c₂ = c₁ + 1) (j : ℤ) :
    HasSum (fun i ↦ bp_F2 (fun i ↦ ((pp : K⸨X⸩) ^ 2) ^ κ * bp_wV i) (fun i ↦ 2 * i + 1)
      (fun i ↦ (i : ℤ)) e c₁ c₂ (i, j))
      (((pp : K⸨X⸩) ^ 2) ^ (e j) * (((pp : K⸨X⸩) ^ 2) ^ κ * ((pp : K⸨X⸩) ^ (-1 : ℤ) *
        ((pp : K⸨X⸩) ^ ((5 * j + c₁ - 1) ^ 2) - pp ^ ((5 * j + c₁ + 3) ^ 2)) * bp_Pr))) := by
  subst hc
  have hd := (lemmaP108 (K := K) (5 * j + c₁)).2.2.2.2.2.2.1
  have h := ((((bp_sumH (K := K) (5 * j + c₁)).summable.hasSum.sub
    (bp_sumH (5 * j + c₁ + 1)).summable.hasSum)).mul_left
    (((pp : K⸨X⸩) ^ 2) ^ κ)).mul_left (((pp : K⸨X⸩) ^ 2) ^ (e j))
  rw [hd] at h
  refine h.congr_fun fun i ↦ ?_
  simp only [bp_F2]
  rw [show (i : ℤ) - 5 * j - c₁ = i - (5 * j + c₁) by ring,
    show (i : ℤ) - 5 * j - (c₁ + 1) = i - (5 * j + c₁ + 1) by ring, ← bp_wV_gb, ← bp_wV_gb]
  ring

/-! #### `𝔙°` -/

/-- `𝔙°[x] = Σ_{i≥1} Q^{(i²−5i)/2}(−Q; Q)_{i−1} x_{2i}/(Q)_{2i−1}`, written with `i = m + 1`. -/
noncomputable def bp_Vo (x : ℕ → K⸨X⸩) : K⸨X⸩ :=
  ∑' m : ℕ, (pp : K⸨X⸩) ^ (((m + 1 : ℕ) : ℤ) ^ 2 - 5 * ((m + 1 : ℕ) : ℤ)) *
    (-(pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_m * x (2 * (m + 1)) /
      ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_(2 * m + 1)

/-- The weight of `𝔙°` times `Q^{m+1}`. -/
noncomputable def bp_wVo (m : ℕ) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ (((m + 1 : ℕ) : ℤ) ^ 2 - 5 * ((m + 1 : ℕ) : ℤ)) *
    (-(pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_m / ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_(2 * m + 1) *
      ((pp : K⸨X⸩) ^ 2) ^ (m + 1)

lemma bp_v_wVo (m : ℕ) :
    Valued.v (((pp : K⸨X⸩) ^ 2) ^ 0 * bp_wVo (K := K) m) ≤ exp (-((m : ℤ) ^ 2 - 3 * m - 2)) := by
  have h1 := bp_v_pochNegQ (K := K) m
  simp only [pow_zero, one_mul, bp_wVo, map_mul, map_div₀, bp_v_zpow, bp_isBase2.v_poch, div_one]
  rw [← pow_mul, v_pp_pow]
  calc _ ≤ exp (-(((m + 1 : ℕ) : ℤ) ^ 2 - 5 * ((m + 1 : ℕ) : ℤ))) * 1 *
        exp (-(((2 * (m + 1) : ℕ)) : ℤ)) := by gcongr
    _ ≤ _ := by
        rw [mul_one, ← exp_add, exp_le_exp]; push_cast; nlinarith

lemma bp_wVo_gb (m : ℕ) (a : ℤ) :
    bp_wVo m * gb ((pp : K⸨X⸩) ^ 2) (2 * (m + 1)) (((m + 1 : ℕ) : ℤ) - a) = bp_sK a (m + 1) := by
  have h := bp_gb_div (K := K) (2 * (m + 1)) (((m + 1 : ℕ) : ℤ) - a)
  rw [show ((2 * (m + 1) : ℕ) : ℤ) - (((m + 1 : ℕ) : ℤ) - a) = ((m + 1 : ℕ) : ℤ) + a by
    push_cast; ring] at h
  simp only [bp_wVo, bp_sK]
  have hN : (-(pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_(m + 1) * (1 - ((pp : K⸨X⸩) ^ 2) ^ (m + 1)) =
      (-(pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_m * (1 - ((pp : K⸨X⸩) ^ 2) ^ (2 * m + 1 + 1)) := by
    rw [qPochhammer_succ']; ring
  have hD := bp_poch_succQ (K := K) (2 * m + 1)
  rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring] at hD hN
  rw [mul_assoc _ (bp_ι _), ← h,
    bp_zsplit ((m + 1) ^ 2) (5 * (m + 1)) (by push_cast; ring),
    bp_zsplit ((m + 1) ^ 2) (3 * (m + 1)) (by push_cast; ring),
    mul_assoc _ (1 - _), mul_comm (1 - _), hN, hD, pow_mul]
  have := bp_isBase2.poch_ne_zero (K := K) (2 * m + 1)
  have := bp_one_sub_ne (K := K) (k := 2 * (m + 1)) (by omega)
  have := pp_ne_zero (K := K)
  field_simp
  ring

lemma bp_sK_zero (a : ℤ) : bp_sK a 0 = (0 : K⸨X⸩) := by simp [bp_sK]

lemma bp_colVo (e : ℤ → ℤ) (c₁ c₂ : ℤ) (hc : c₂ = c₁ + 1) (j : ℤ) :
    HasSum (fun m ↦ bp_F2 (fun m ↦ ((pp : K⸨X⸩) ^ 2) ^ 0 * bp_wVo m) (fun m ↦ 2 * (m + 1))
      (fun m ↦ ((m + 1 : ℕ) : ℤ)) e c₁ c₂ (m, j))
      (((pp : K⸨X⸩) ^ 2) ^ (e j) * ((pp : K⸨X⸩) ^ (-2 : ℤ) *
        ((pp : K⸨X⸩) ^ ((5 * j + c₁ - 1) * (5 * j + c₁ - 2)) -
          pp ^ ((5 * j + c₁ + 2) * (5 * j + c₁ + 3))) * bp_PQ)) := by
  subst hc
  have hd := (lemmaP108 (K := K) (5 * j + c₁)).2.2.2.2.2.2.2
  have h0 := (bp_sumK (K := K) (5 * j + c₁)).summable.hasSum.sub
    (bp_sumK (5 * j + c₁ + 1)).summable.hasSum
  rw [hd, ← hasSum_nat_add_iff' 1] at h0
  simp only [range_one, sum_singleton, bp_sK_zero, sub_zero] at h0
  refine (h0.mul_left (((pp : K⸨X⸩) ^ 2) ^ (e j))).congr_fun fun m ↦ ?_
  simp only [bp_F2, pow_zero, one_mul]
  rw [show ((m + 1 : ℕ) : ℤ) - 5 * j - c₁ = ((m + 1 : ℕ) : ℤ) - (5 * j + c₁) by ring,
    show ((m + 1 : ℕ) : ℤ) - 5 * j - (c₁ + 1) = ((m + 1 : ℕ) : ℤ) - (5 * j + c₁ + 1) by ring,
    ← bp_wVo_gb, ← bp_wVo_gb]
  ring

/-! #### The eight pairings -/

lemma bp_fin {P : K⸨X⸩} {e t C D k A B : ℤ} {κ : ℕ} (h1 : 2 * e + 2 * κ + t + C = k + A)
    (h2 : 2 * e + 2 * κ + t + D = k + B) :
    P * ((pp : K⸨X⸩) ^ k * ((pp : K⸨X⸩) ^ A - pp ^ B)) =
      ((pp : K⸨X⸩) ^ 2) ^ e * (((pp : K⸨X⸩) ^ 2) ^ κ * ((pp : K⸨X⸩) ^ t *
        ((pp : K⸨X⸩) ^ C - pp ^ D) * P)) := by
  have e1 : (pp : K⸨X⸩) ^ k * pp ^ A = pp ^ (2 * e) * pp ^ (2 * (κ : ℤ)) * pp ^ t * pp ^ C := by
    simp only [← zpow_add₀ pp_ne_zero]; rw [h1]
  have e2 : (pp : K⸨X⸩) ^ k * pp ^ B = pp ^ (2 * e) * pp ^ (2 * (κ : ℤ)) * pp ^ t * pp ^ D := by
    simp only [← zpow_add₀ pp_ne_zero]; rw [h2]
  rw [bp_Qz', ← pow_mul, ← zpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
  linear_combination P * e1 - P * e2

lemma bp_T130_Ua :
    bp_U (aSeq ((pp : K⸨X⸩) ^ 2)) = bp_Pr * ((pp : K⸨X⸩) ^ (0 : ℤ) * bp_N 1 1) := by
  rw [bp_N, ← tsum_mul_left]
  refine bp_pair (f := bp_F2 bp_wU
    (fun i ↦ 2 * i) (fun i ↦ (i : ℤ)) (fun j ↦ 10 * j ^ 2 + 2 * j) 0 1)
    (bp_summable_F2 (fun m ↦ by omega) (fun m ↦ by omega) (by norm_num)
      (fun j ↦ by rcases le_or_gt 0 j with h | h <;> nlinarith)
      bp_v_wU) bp_Pr_ne (fun i ↦ ?_) (fun j ↦ ?_)
  · convert bp_F2_row (w := bp_wU)
      (e := fun j ↦ 10 * j ^ 2 + 2 * j) (c₁ := 0) (c₂ := 1) (L := fun i ↦ 2 * i)
      (s := fun i ↦ (i : ℤ)) (fun m ↦ by omega) (fun m ↦ by omega) (by norm_num) i using 1
    rw [(lemmaP82 _ (pow_ne_zero 2 pp_ne_zero) i).1, bp_wU]
    simp only [sub_zero]
    have := pp_ne_zero (K := K)
    field_simp
  · convert bp_colU (K := K) (fun j ↦ 10 * j ^ 2 + 2 * j) 0 1 j using 1
    rw [bp_fin (e := 10 * j ^ 2 + 2 * j) (C := (5 * j + 0) ^ 2) (D := (5 * j + 1) ^ 2)
      (κ := 0) (t := 0) (by ring) (by ring)]
    simp only [zpow_zero, pow_zero, one_mul]
    ring

lemma bp_T130_Ub :
    bp_U (bSeq ((pp : K⸨X⸩) ^ 2)) = bp_Pr * ((pp : K⸨X⸩) ^ (1 : ℤ) * bp_N 3 1) := by
  rw [bp_N, ← tsum_mul_left]
  refine bp_pair (f := bp_F2 bp_wU
    (fun i ↦ 2 * i) (fun i ↦ (i : ℤ)) (fun j ↦ 10 * j ^ 2 + 6 * j) 1 2)
    (bp_summable_F2 (fun m ↦ by omega) (fun m ↦ by omega) (by norm_num)
      (fun j ↦ by rcases le_or_gt 0 j with h | h <;> nlinarith)
      bp_v_wU) bp_Pr_ne (fun i ↦ ?_) (fun j ↦ ?_)
  · convert bp_F2_row (w := bp_wU)
      (e := fun j ↦ 10 * j ^ 2 + 6 * j) (c₁ := 1) (c₂ := 2) (L := fun i ↦ 2 * i)
      (s := fun i ↦ (i : ℤ)) (fun m ↦ by omega) (fun m ↦ by omega) (by norm_num) i using 1
    rw [(lemmaP82 _ (pow_ne_zero 2 pp_ne_zero) i).2.1, bp_wU]
    have := pp_ne_zero (K := K)
    field_simp
  · convert bp_colU (K := K) (fun j ↦ 10 * j ^ 2 + 6 * j) 1 2 j using 1
    rw [bp_fin (e := 10 * j ^ 2 + 6 * j) (C := (5 * j + 1) ^ 2) (D := (5 * j + 2) ^ 2)
      (κ := 0) (t := 0) (by ring) (by ring)]
    simp only [zpow_zero, pow_zero, one_mul]
    ring

lemma bp_T130_Uoa :
    bp_Uo (aSeq ((pp : K⸨X⸩) ^ 2)) = bp_PQ * ((pp : K⸨X⸩) ^ (6 : ℤ) * bp_N 4 1) := by
  rw [bp_N, ← tsum_mul_left]
  refine bp_pair (f := bp_F2 (fun i ↦ ((pp : K⸨X⸩) ^ 2) ^ 2 * bp_wUo i)
    (fun i ↦ 2 * i + 1) (fun i ↦ (i : ℤ)) (fun j ↦ 10 * j ^ 2 + 8 * j) 1 2)
    (bp_summable_F2 (fun m ↦ by omega) (fun m ↦ by omega) (by norm_num)
      (fun j ↦ by rcases le_or_gt 0 j with h | h <;> nlinarith)
      (bp_v_wUo 2)) bp_PQ_ne (fun i ↦ ?_) (fun j ↦ ?_)
  · convert bp_F2_row (w := (fun i ↦ ((pp : K⸨X⸩) ^ 2) ^ 2 * bp_wUo i))
      (e := fun j ↦ 10 * j ^ 2 + 8 * j) (c₁ := 1) (c₂ := 2) (L := fun i ↦ 2 * i + 1)
      (s := fun i ↦ (i : ℤ)) (fun m ↦ by omega) (fun m ↦ by omega) (by norm_num) i using 1
    rw [(lemmaP82 _ (pow_ne_zero 2 pp_ne_zero) i).2.2.1, bp_wUo]
    have := pp_ne_zero (K := K)
    field_simp
    ring
  · convert bp_colUo (K := K) 2 (fun j ↦ 10 * j ^ 2 + 8 * j) 1 2 j using 1
    rw [bp_fin (e := 10 * j ^ 2 + 8 * j) (C := (5 * j + 1) * (5 * j + 1 + 1))
      (D := (5 * j + 2) * (5 * j + 2 + 1))
      (κ := 2) (t := 0) (by ring) (by ring)]
    simp only [zpow_zero, one_mul]
    ring

lemma bp_T130_Uob :
    bp_Uo (bSeq ((pp : K⸨X⸩) ^ 2)) = bp_PQ * ((pp : K⸨X⸩) ^ (0 : ℤ) * bp_N 2 1) := by
  rw [bp_N, ← tsum_mul_left]
  refine bp_pair (f := bp_F2 (fun i ↦ ((pp : K⸨X⸩) ^ 2) ^ 0 * bp_wUo i)
    (fun i ↦ 2 * i + 1) (fun i ↦ (i : ℤ)) (fun j ↦ 10 * j ^ 2 + 4 * j) 0 1)
    (bp_summable_F2 (fun m ↦ by omega) (fun m ↦ by omega) (by norm_num)
      (fun j ↦ by rcases le_or_gt 0 j with h | h <;> nlinarith)
      (bp_v_wUo 0)) bp_PQ_ne (fun i ↦ ?_) (fun j ↦ ?_)
  · convert bp_F2_row (w := (fun i ↦ ((pp : K⸨X⸩) ^ 2) ^ 0 * bp_wUo i))
      (e := fun j ↦ 10 * j ^ 2 + 4 * j) (c₁ := 0) (c₂ := 1) (L := fun i ↦ 2 * i + 1)
      (s := fun i ↦ (i : ℤ)) (fun m ↦ by omega) (fun m ↦ by omega) (by norm_num) i using 1
    rw [(lemmaP82 _ (pow_ne_zero 2 pp_ne_zero) i).2.2.2, bp_wUo]
    simp only [sub_zero]
    have := pp_ne_zero (K := K)
    field_simp
  · convert bp_colUo (K := K) 0 (fun j ↦ 10 * j ^ 2 + 4 * j) 0 1 j using 1
    rw [bp_fin (e := 10 * j ^ 2 + 4 * j) (C := (5 * j + 0) * (5 * j + 0 + 1))
      (D := (5 * j + 1) * (5 * j + 1 + 1))
      (κ := 0) (t := 0) (by ring) (by ring)]
    simp only [zpow_zero, pow_zero, one_mul]
    ring

lemma bp_T130_Va :
    bp_Vs (aSeq ((pp : K⸨X⸩) ^ 2)) = bp_Pr * ((pp : K⸨X⸩) ^ (3 : ℤ) * bp_N 4 4) := by
  rw [bp_N, ← tsum_mul_left]
  refine bp_pair (f := bp_F2 (fun i ↦ ((pp : K⸨X⸩) ^ 2) ^ 2 * bp_wV i)
    (fun i ↦ 2 * i + 1) (fun i ↦ (i : ℤ)) (fun j ↦ 10 * j ^ 2 + 8 * j) 1 2)
    (bp_summable_F2 (fun m ↦ by omega) (fun m ↦ by omega) (by norm_num)
      (fun j ↦ by rcases le_or_gt 0 j with h | h <;> nlinarith)
      (bp_v_wV 2)) bp_Pr_ne (fun i ↦ ?_) (fun j ↦ ?_)
  · convert bp_F2_row (w := (fun i ↦ ((pp : K⸨X⸩) ^ 2) ^ 2 * bp_wV i))
      (e := fun j ↦ 10 * j ^ 2 + 8 * j) (c₁ := 1) (c₂ := 2) (L := fun i ↦ 2 * i + 1)
      (s := fun i ↦ (i : ℤ)) (fun m ↦ by omega) (fun m ↦ by omega) (by norm_num) i using 1
    rw [(lemmaP82 _ (pow_ne_zero 2 pp_ne_zero) i).2.2.1, bp_wV]
    have := pp_ne_zero (K := K)
    field_simp
    ring
  · convert bp_colV (K := K) 2 (fun j ↦ 10 * j ^ 2 + 8 * j) 1 2 (by norm_num) j using 1
    rw [bp_fin (e := 10 * j ^ 2 + 8 * j) (C := (5 * j + 1 - 1) ^ 2) (D := (5 * j + 1 + 3) ^ 2)
      (κ := 2) (t := -1) (by ring) (by ring)]

lemma bp_T130_Vb :
    bp_Vs (bSeq ((pp : K⸨X⸩) ^ 2)) = bp_Pr * ((pp : K⸨X⸩) ^ (0 : ℤ) * bp_N 2 4) := by
  rw [bp_N, ← tsum_mul_left]
  refine bp_pair (f := bp_F2 (fun i ↦ ((pp : K⸨X⸩) ^ 2) ^ 0 * bp_wV i)
    (fun i ↦ 2 * i + 1) (fun i ↦ (i : ℤ)) (fun j ↦ 10 * j ^ 2 + 4 * j) 0 1)
    (bp_summable_F2 (fun m ↦ by omega) (fun m ↦ by omega) (by norm_num)
      (fun j ↦ by rcases le_or_gt 0 j with h | h <;> nlinarith)
      (bp_v_wV 0)) bp_Pr_ne (fun i ↦ ?_) (fun j ↦ ?_)
  · convert bp_F2_row (w := (fun i ↦ ((pp : K⸨X⸩) ^ 2) ^ 0 * bp_wV i))
      (e := fun j ↦ 10 * j ^ 2 + 4 * j) (c₁ := 0) (c₂ := 1) (L := fun i ↦ 2 * i + 1)
      (s := fun i ↦ (i : ℤ)) (fun m ↦ by omega) (fun m ↦ by omega) (by norm_num) i using 1
    rw [(lemmaP82 _ (pow_ne_zero 2 pp_ne_zero) i).2.2.2, bp_wV]
    simp only [sub_zero]
    have := pp_ne_zero (K := K)
    field_simp
  · convert bp_colV (K := K) 0 (fun j ↦ 10 * j ^ 2 + 4 * j) 0 1 (by norm_num) j using 1
    rw [bp_fin (e := 10 * j ^ 2 + 4 * j) (C := (5 * j + 0 - 1) ^ 2) (D := (5 * j + 0 + 3) ^ 2)
      (κ := 0) (t := -1) (by ring) (by ring)]

lemma bp_T130_Voa :
    bp_Vo (aSeq ((pp : K⸨X⸩) ^ 2)) = bp_PQ * ((pp : K⸨X⸩) ^ (0 : ℤ) * bp_N 1 4) := by
  rw [bp_N, ← tsum_mul_left]
  refine bp_pair (f := bp_F2 (fun m ↦ ((pp : K⸨X⸩) ^ 2) ^ 0 * bp_wVo m)
    (fun m ↦ 2 * (m + 1)) (fun m ↦ ((m + 1 : ℕ) : ℤ)) (fun j ↦ 10 * j ^ 2 + 2 * j) 0 1)
    (bp_summable_F2 (fun m ↦ by omega) (fun m ↦ by omega) (by norm_num)
      (fun j ↦ by rcases le_or_gt 0 j with h | h <;> nlinarith)
      bp_v_wVo) bp_PQ_ne (fun m ↦ ?_) (fun j ↦ ?_)
  · convert bp_F2_row (w := (fun m ↦ ((pp : K⸨X⸩) ^ 2) ^ 0 * bp_wVo m))
      (e := fun j ↦ 10 * j ^ 2 + 2 * j) (c₁ := 0) (c₂ := 1) (L := fun m ↦ 2 * (m + 1))
      (s := fun m ↦ ((m + 1 : ℕ) : ℤ)) (fun m ↦ by omega) (fun m ↦ by omega) (by norm_num) m using 1
    rw [(lemmaP82 _ (pow_ne_zero 2 pp_ne_zero) (m + 1)).1, bp_wVo]
    simp only [sub_zero]
    have := pp_ne_zero (K := K)
    field_simp
  · convert bp_colVo (K := K) (fun j ↦ 10 * j ^ 2 + 2 * j) 0 1 (by norm_num) j using 1
    rw [bp_fin (e := 10 * j ^ 2 + 2 * j) (C := (5 * j + 0 - 1) * (5 * j + 0 - 2))
      (D := (5 * j + 0 + 2) * (5 * j + 0 + 3))
      (κ := 0) (t := -2) (by ring) (by ring)]
    simp only [pow_zero, one_mul]

lemma bp_T130_Vob :
    bp_Vo (bSeq ((pp : K⸨X⸩) ^ 2)) = bp_PQ * ((pp : K⸨X⸩) ^ (-2 : ℤ) * bp_N 3 4) := by
  rw [bp_N, ← tsum_mul_left]
  refine bp_pair (f := bp_F2 (fun m ↦ ((pp : K⸨X⸩) ^ 2) ^ 0 * bp_wVo m)
    (fun m ↦ 2 * (m + 1)) (fun m ↦ ((m + 1 : ℕ) : ℤ)) (fun j ↦ 10 * j ^ 2 + 6 * j) 1 2)
    (bp_summable_F2 (fun m ↦ by omega) (fun m ↦ by omega) (by norm_num)
      (fun j ↦ by rcases le_or_gt 0 j with h | h <;> nlinarith)
      bp_v_wVo) bp_PQ_ne (fun m ↦ ?_) (fun j ↦ ?_)
  · convert bp_F2_row (w := (fun m ↦ ((pp : K⸨X⸩) ^ 2) ^ 0 * bp_wVo m))
      (e := fun j ↦ 10 * j ^ 2 + 6 * j) (c₁ := 1) (c₂ := 2) (L := fun m ↦ 2 * (m + 1))
      (s := fun m ↦ ((m + 1 : ℕ) : ℤ)) (fun m ↦ by omega) (fun m ↦ by omega) (by norm_num) m using 1
    rw [(lemmaP82 _ (pow_ne_zero 2 pp_ne_zero) (m + 1)).2.1, bp_wVo]
    have := pp_ne_zero (K := K)
    field_simp
  · convert bp_colVo (K := K) (fun j ↦ 10 * j ^ 2 + 6 * j) 1 2 (by norm_num) j using 1
    rw [bp_fin (e := 10 * j ^ 2 + 6 * j) (C := (5 * j + 1 - 1) * (5 * j + 1 - 2))
      (D := (5 * j + 1 + 2) * (5 * j + 1 + 3))
      (κ := 0) (t := -2) (by ring) (by ring)]
    simp only [pow_zero, one_mul]

/-- **Theorem 130** (v135): the table of Observation M26 (c),
`𝔘[a] = Π_r·N(1,1)`, `𝔘[b] = Π_r·r·N(3,1)`, `𝔘°[a] = Π_Q·Q³·N(4,1)`, `𝔘°[b] = Π_Q·N(2,1)`,
`𝔙[a] = Π_r·r³·N(4,4)`, `𝔙[b] = Π_r·N(2,4)`, `𝔙°[a] = Π_Q·N(1,4)`, `𝔙°[b] = Π_Q·Q⁻¹·N(3,4)`.

Scope: in `K⸨X⸩` over any field `K`, with `r = X` (`pp`), `Q = X²`; `Π_r = (−r; Q)∞/(Q)∞`
(`bp_Pr`), `Π_Q = (−Q; Q)∞/(Q)∞` (`bp_PQ`); `a`, `b` are `aSeq`, `bSeq` at `q = Q`; `𝔘`, `𝔘°`,
`𝔙`, `𝔙°` are `bp_U`, `bp_Uo`, `bp_Vs`, `bp_Vo` (the sum of `𝔙°` written from `i = m + 1`);
`N(ρ, σ)` is `bp_N` and all infinite sums are `tsum`s in the `X`-adic topology. The inputs
Lemma P82 (`lemmaP82`) and the q-Gauss sum (`bp_phi11`, through `lemmaP108`) are formalised, so
the statement carries no hypotheses.

[formalises: v135 Theorem 130] -/
theorem theorem130 :
    bp_U (aSeq ((pp : K⸨X⸩) ^ 2)) = bp_Pr * bp_N 1 1 ∧
    bp_U (bSeq ((pp : K⸨X⸩) ^ 2)) = bp_Pr * pp * bp_N 3 1 ∧
    bp_Uo (aSeq ((pp : K⸨X⸩) ^ 2)) = bp_PQ * ((pp : K⸨X⸩) ^ 2) ^ 3 * bp_N 4 1 ∧
    bp_Uo (bSeq ((pp : K⸨X⸩) ^ 2)) = bp_PQ * bp_N 2 1 ∧
    bp_Vs (aSeq ((pp : K⸨X⸩) ^ 2)) = bp_Pr * pp ^ 3 * bp_N 4 4 ∧
    bp_Vs (bSeq ((pp : K⸨X⸩) ^ 2)) = bp_Pr * bp_N 2 4 ∧
    bp_Vo (aSeq ((pp : K⸨X⸩) ^ 2)) = bp_PQ * bp_N 1 4 ∧
    bp_Vo (bSeq ((pp : K⸨X⸩) ^ 2)) = bp_PQ * ((pp : K⸨X⸩) ^ 2)⁻¹ * bp_N 3 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bp_T130_Ua, zpow_zero, one_mul]
  · rw [bp_T130_Ub, zpow_one, mul_assoc]
  · rw [bp_T130_Uoa, ← pow_mul, ← zpow_natCast, mul_assoc]; rfl
  · rw [bp_T130_Uob, zpow_zero, one_mul]
  · rw [bp_T130_Va, ← zpow_natCast, mul_assoc]; rfl
  · rw [bp_T130_Vb, zpow_zero, one_mul]
  · rw [bp_T130_Voa, zpow_zero, one_mul]
  · rw [bp_T130_Vob, ← zpow_natCast, ← zpow_neg, mul_assoc]; rfl

end MockTheta.Bailey13
