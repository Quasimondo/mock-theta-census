module

public import MockTheta.LemmaP83
import Mathlib.Tactic

/-!
# v111 Lemma P92 (i), (ii): identities of `ω(Y) = Σ_s Q^{s²/4}Y^s/(Q)_s`

As in `MockTheta.V104` (Lemma P83) the quarter powers are avoided by the even and odd parts
`ω = E + O`, `E(Y) = e(Y²)`, `O(Y) = Q^{1/4}Y·o(Y²)`, with
`e(y) = Σ_j Q^{j²}y^j/(Q)_{2j}` and `o(y) = Σ_j Q^{j²+j}y^j/(Q)_{2j+1}` (coefficients
`V104.fe`, `V104.fo`), in `K⸨X⸩` with `Q = X`. The functional equation (i) of `ω` is the pair
`e(y) = e(Q²y) + Qy·o(Qy)`, `o(y) = Q·o(Q²y) + e(Qy)`; here it is evaluated at `y = Qᵏ`
(`k ∈ ℤ`, the points `Y = ±Q^{k/2}`), where the series converge in `K⸨X⸩`.
-/

open Finset Filter WithZero Function
open scoped QTheory LaurentSeries

@[expose] public section

noncomputable section

namespace MockTheta.N55

open Theorem31 PropN V107 V104

variable {K : Type*} [Field K]

/-- The value `Σ_j f_j·wʲ` of a series in `y` at `y = w`. -/
def n55e_ev (f : ℕ → K⸨X⸩) (w : K⸨X⸩) : K⸨X⸩ := ∑' j : ℕ, f j * w ^ j

theorem n55e_v_zpow (k : ℤ) : Valued.v ((pp : K⸨X⸩) ^ k) = exp (-k) := by
  rw [map_zpow₀, v_pp, ← exp_zsmul]; simp

theorem n55e_summable_ev {f : ℕ → K⸨X⸩} (hf : ∀ j, Valued.v (f j) ≤ exp (-((j ^ 2 : ℕ) : ℤ)))
    (k : ℤ) : Summable fun j ↦ f j * ((pp : K⸨X⸩) ^ k) ^ j := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  have hfin : {j : ℕ | (j : ℤ) < max D 0 + |k| + 1}.Finite :=
    (Set.finite_Iio (max D 0 + |k| + 1).toNat).subset fun j hj ↦ by
      simp only [Set.mem_ofPred_eq] at hj
      simp only [Set.mem_Iio]
      omega
  filter_upwards [hfin.eventually_cofinite_notMem] with j hj
  simp only [not_lt] at hj
  rw [map_mul, map_pow, n55e_v_zpow, ← exp_nsmul]
  calc Valued.v (f j) * exp (j • -k) ≤ exp (-((j ^ 2 : ℕ) : ℤ)) * exp (j • -k) := by
        gcongr; exact hf j
    _ = exp (-((j : ℤ) * (j + k))) := by rw [← exp_add]; congr 1; push_cast; simp; ring
    _ ≤ exp (-D) := by
        rw [exp_le_exp]
        have h0 := abs_nonneg k
        have h1 : 1 ≤ (j : ℤ) + k := by have := neg_abs_le k; omega
        have h2 : D ≤ (j : ℤ) := by omega
        nlinarith

theorem n55e_v_fe (j : ℕ) : Valued.v (fe (K := K) j) ≤ exp (-((j ^ 2 : ℕ) : ℤ)) := by
  rw [fe, map_div₀, Theorem31.v_pp_pow, v_poch_pp, div_one]

theorem n55e_v_fo (j : ℕ) : Valued.v (fo (K := K) j) ≤ exp (-((j ^ 2 : ℕ) : ℤ)) := by
  rw [fo, map_div₀, Theorem31.v_pp_pow, v_poch_pp, div_one, exp_le_exp]
  push_cast; omega

/-- `e(Qᵏ)`. -/
def n55e_E (k : ℤ) : K⸨X⸩ := n55e_ev fe ((pp : K⸨X⸩) ^ k)

/-- `o(Qᵏ)`. -/
def n55e_O (k : ℤ) : K⸨X⸩ := n55e_ev fo ((pp : K⸨X⸩) ^ k)

theorem n55e_poch_succ_ne (n : ℕ) : (1 : K⸨X⸩) - pp ^ (n + 1) ≠ 0 := by
  have := poch_ne (K := K) (n + 1)
  rw [poch_succ_pp] at this
  exact right_ne_zero_of_mul this

/-- The functional equation of `e` at `y = Qᵏ`: `e(Qᵏ) = e(Q^{k+2}) + Q^{k+1}·o(Q^{k+1})`. -/
theorem n55e_E_rec (k : ℤ) :
    n55e_E (K := K) k = n55e_E (k + 2) + (pp : K⸨X⸩) ^ (k + 1) * n55e_O (k + 1) := by
  have hpp : (pp : K⸨X⸩) ≠ 0 := pp_ne_zero
  have s0 := n55e_summable_ev (n55e_v_fe (K := K)) k
  have s2 := n55e_summable_ev (n55e_v_fe (K := K)) (k + 2)
  have s1 := n55e_summable_ev (n55e_v_fo (K := K)) (k + 1)
  have H : HasSum (fun j ↦ fe (K := K) j * ((pp : K⸨X⸩) ^ k) ^ j -
      fe j * ((pp : K⸨X⸩) ^ (k + 2)) ^ j) ((pp : K⸨X⸩) ^ (k + 1) * n55e_O (k + 1)) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, sub_self, sub_zero]
    convert (s1.hasSum).mul_left ((pp : K⸨X⸩) ^ (k + 1)) using 1
    · funext i
      rw [fe, fo, show 2 * (i + 1) = 2 * i + 1 + 1 by ring, poch_succ_pp]
      have h1 := poch_ne (K := K) (2 * i + 1)
      have h2 := n55e_poch_succ_ne (K := K) (2 * i + 1)
      rw [zpow_add₀ hpp, zpow_add₀ hpp]
      simp only [zpow_ofNat]
      field_simp
      ring
    · rfl
  have := (s0.hasSum.sub s2.hasSum).unique H
  rw [n55e_E, n55e_E, n55e_ev, n55e_ev]
  linear_combination this

/-- The functional equation of `o` at `y = Qᵏ`: `o(Qᵏ) = Q·o(Q^{k+2}) + e(Q^{k+1})`. -/
theorem n55e_O_rec (k : ℤ) :
    n55e_O (K := K) k = (pp : K⸨X⸩) * n55e_O (k + 2) + n55e_E (k + 1) := by
  have hpp : (pp : K⸨X⸩) ≠ 0 := pp_ne_zero
  have s0 := n55e_summable_ev (n55e_v_fo (K := K)) k
  have s2 := n55e_summable_ev (n55e_v_fo (K := K)) (k + 2)
  have s1 := n55e_summable_ev (n55e_v_fe (K := K)) (k + 1)
  have H : HasSum (fun j ↦ fo (K := K) j * ((pp : K⸨X⸩) ^ k) ^ j -
      (pp : K⸨X⸩) * (fo j * ((pp : K⸨X⸩) ^ (k + 2)) ^ j)) (n55e_E (k + 1)) := by
    convert s1.hasSum using 1
    · funext j
      rw [fe, fo, poch_succ_pp]
      have h1 := poch_ne (K := K) (2 * j)
      have h2 := n55e_poch_succ_ne (K := K) (2 * j)
      rw [zpow_add₀ hpp, zpow_add₀ hpp]
      simp only [zpow_ofNat]
      field_simp
      ring
    · rfl
  have := (s0.hasSum.sub (s2.hasSum.mul_left (pp : K⸨X⸩))).unique H
  rw [n55e_O, n55e_O, n55e_ev, n55e_ev]
  linear_combination this

theorem n55e_E_zero : n55e_E (K := K) 0 = zR 0 0 := by
  rw [zR00, n55e_E, n55e_ev]; simp

theorem n55e_E_one : n55e_E (K := K) 1 = zR 1 0 := by
  rw [zR10, n55e_E, n55e_ev]; simp [mul_comm]

theorem n55e_O_zero : n55e_O (K := K) 0 = zR 0 1 := by
  rw [zR01, n55e_O, n55e_ev]; simp

theorem n55e_O_one : n55e_O (K := K) 1 = zR 1 1 := by
  rw [zR11, n55e_O, n55e_ev]; simp [mul_comm]

/-- The ring `ℤ[Q, Q⁻¹]` inside `K⸨X⸩`. -/
def n55e_ZQ : Subring K⸨X⸩ := Subring.closure {(pp : K⸨X⸩), (pp : K⸨X⸩)⁻¹}

theorem n55e_zpow_mem (m : ℤ) : (pp : K⸨X⸩) ^ m ∈ n55e_ZQ (K := K) := by
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast]
    exact pow_mem (Subring.subset_closure (by simp)) n
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_mem (Subring.subset_closure (by simp)) n

/-- **Lemma P92 (i)** (v111): the functional equation `ω(Y) = ω(YQ) + Q^{1/4}Y·ω(YQ^{1/2})`,
and the consequence that all `ω(±Q^{k/2})` are combinations of `ω(±1)`, `ω(±Q^{1/2})` with
coefficients in `ℤ[Q^{±1/4}]`.

Scope: in `K⸨X⸩` (`K` any field) with `Q = X`, in the variable `y = Y²` of the even and odd
parts `E(Y) = e(Y²)`, `O(Y) = Q^{1/4}Y·o(Y²)` of `ω = E + O` (no quarter powers): the functional
equation of `ω` is, split into even and odd parts, the pair `e(y) = e(Q²y) + Qy·o(Qy)`,
`o(y) = Q·o(Q²y) + e(Qy)`, stated as identities of formal power series in `y` (`V104.eS_eq`,
`V104.oS_eq`) and at the points `y = Qᵏ`, `k ∈ ℤ` (`n55e_E k = e(Qᵏ)`, `n55e_O k = o(Qᵏ)`). The
consequence is stated for `e(Qᵏ)`, `o(Qᵏ)`: they lie in the `ℤ[Q, Q⁻¹]`-span of
`e(1) = z₀₀`, `e(Q) = z₁₀`, `o(1) = z₀₁`, `o(Q) = z₁₁` (`ω(±Q^{k/2}) = e(Qᵏ) ± Q^{1/4+k/2}o(Qᵏ)`
then gives the statement with coefficients in `ℤ[Q^{±1/4}]`).
[formalises: v111 Lemma P92 (i)] -/
theorem n55e_lemmaP92_i :
    (eS (K := K) = PowerSeries.rescale ((pp : K⸨X⸩) ^ 2) eS +
      PowerSeries.C (pp : K⸨X⸩) * PowerSeries.X * PowerSeries.rescale (pp : K⸨X⸩) oS) ∧
    (oS (K := K) = PowerSeries.C (pp : K⸨X⸩) * PowerSeries.rescale ((pp : K⸨X⸩) ^ 2) oS +
      PowerSeries.rescale (pp : K⸨X⸩) eS) ∧
    (∀ k : ℤ, n55e_E (K := K) k = n55e_E (k + 2) + (pp : K⸨X⸩) ^ (k + 1) * n55e_O (k + 1)) ∧
    (∀ k : ℤ, n55e_O (K := K) k = (pp : K⸨X⸩) * n55e_O (k + 2) + n55e_E (k + 1)) ∧
    ∀ k : ℤ, n55e_E (K := K) k ∈ Submodule.span (n55e_ZQ (K := K))
        {zR 0 0, zR 1 0, zR 0 1, zR 1 1} ∧
      n55e_O (K := K) k ∈ Submodule.span (n55e_ZQ (K := K)) {zR 0 0, zR 1 0, zR 0 1, zR 1 1} := by
  refine ⟨eS_eq, oS_eq, n55e_E_rec, n55e_O_rec, fun k ↦ ?_⟩
  set S := Submodule.span (n55e_ZQ (K := K)) {zR (K := K) 0 0, zR 1 0, zR 0 1, zR 1 1}
  have hsm : ∀ m : ℤ, ∀ x ∈ S, (pp : K⸨X⸩) ^ m * x ∈ S := fun m x hx ↦
    Submodule.smul_mem S (⟨_, n55e_zpow_mem m⟩ : n55e_ZQ (K := K)) hx
  have hpp : (pp : K⸨X⸩) ≠ 0 := pp_ne_zero
  have P : ∀ k : ℤ, (n55e_E (K := K) k ∈ S ∧ n55e_O k ∈ S) ∧
      (n55e_E (K := K) (k + 1) ∈ S ∧ n55e_O (k + 1) ∈ S) := by
    intro k
    induction k using Int.induction_on with
    | zero =>
      rw [zero_add, n55e_E_zero, n55e_E_one, n55e_O_zero, n55e_O_one]
      exact ⟨⟨Submodule.subset_span (by simp), Submodule.subset_span (by simp)⟩,
        ⟨Submodule.subset_span (by simp), Submodule.subset_span (by simp)⟩⟩
    | succ k ih =>
      have e2 : (k : ℤ) + 1 + 1 = k + 2 := by ring
      have hE : n55e_E (K := K) (k + 2) = n55e_E k - pp ^ ((k : ℤ) + 1) * n55e_O (k + 1) := by
        linear_combination -(n55e_E_rec (K := K) k)
      have hO : n55e_O (K := K) (k + 2) = pp ^ (-1 : ℤ) * (n55e_O k - n55e_E (k + 1)) := by
        have h := n55e_O_rec (K := K) k
        rw [zpow_neg_one, h]
        field_simp
        ring
      refine ⟨ih.2, ?_, ?_⟩
      · rw [e2, hE]
        exact S.sub_mem ih.1.1 (hsm _ _ ih.2.2)
      · rw [e2, hO]
        exact hsm _ _ (S.sub_mem ih.1.2 ih.2.1)
    | pred k ih =>
      have e1 : -(k : ℤ) - 1 + 2 = -k + 1 := by ring
      have e0 : -(k : ℤ) - 1 + 1 = -k := by ring
      have hE := n55e_E_rec (K := K) (-k - 1)
      have hO := n55e_O_rec (K := K) (-k - 1)
      rw [e1, e0] at hE hO
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hE]
        exact S.add_mem ih.2.1 (hsm _ _ ih.1.2)
      · rw [hO]
        have := hsm 1 _ ih.2.2
        rw [zpow_one] at this
        exact S.add_mem this ih.1.1
      · rw [e0]
        exact ih.1
  exact (P k).1

/-- **Lemma P92 (ii)** (v111): for `a₀ = εQ^{1/2}`, `a₁ = εQ^{−1/2}`:
`ω(a₀)ω(−a₁) − ω(−a₀)ω(a₁) = −2εQ^{−1/4}`.

Scope: `Q = X` in `K⸨X⸩` (`K` any field); the quarter power is an element `t` with `t⁴ = Q` of
any field `A` containing `K⸨X⸩` (an algebra over it), and `ε ∈ A` is arbitrary (the text:
`ε = ±1`). The values of `ω = E + O` are written out by the definitions `E(Y) = e(Y²)`,
`O(Y) = Q^{1/4}Y·o(Y²)`: `ω(±a₀) = e(Q) ± εt³·o(Q)`, `ω(±a₁) = e(Q⁻¹) ± εt⁻¹·o(Q⁻¹)`, with
`e(Q^{±1}) = n55e_E (±1)`, `o(Q^{±1}) = n55e_O (±1)`. The proof is that of the text (part (i) at
`y = Q⁻¹` and Lemma P83, `V104.lemmaP83`).
[formalises: v111 Lemma P92 (ii)] -/
theorem n55e_lemmaP92_ii {A : Type*} [Field A] [Algebra K⸨X⸩ A] (t ε : A)
    (ht : t ^ 4 = algebraMap K⸨X⸩ A pp) :
    (algebraMap K⸨X⸩ A (n55e_E 1) + ε * t ^ 3 * algebraMap K⸨X⸩ A (n55e_O 1)) *
        (algebraMap K⸨X⸩ A (n55e_E (-1)) - ε * t⁻¹ * algebraMap K⸨X⸩ A (n55e_O (-1))) -
      (algebraMap K⸨X⸩ A (n55e_E 1) - ε * t ^ 3 * algebraMap K⸨X⸩ A (n55e_O 1)) *
        (algebraMap K⸨X⸩ A (n55e_E (-1)) + ε * t⁻¹ * algebraMap K⸨X⸩ A (n55e_O (-1))) =
      -2 * ε * t⁻¹ := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    have : algebraMap K⸨X⸩ A pp = 0 := by rw [← ht]; ring
    exact pp_ne_zero ((map_eq_zero_iff _ (algebraMap K⸨X⸩ A).injective).mp this)
  have hEm := n55e_E_rec (K := K) (-1)
  have hOm := n55e_O_rec (K := K) (-1)
  norm_num at hEm hOm
  have hP := congrArg (algebraMap K⸨X⸩ A) (lemmaP83 (K := K))
  rw [← n55e_E_zero, ← n55e_E_one, ← n55e_O_zero, ← n55e_O_one] at hP
  simp only [map_sub, map_mul, map_one] at hP
  rw [hEm, hOm]
  simp only [map_add, map_mul]
  have hu := mul_inv_cancel₀ ht0
  set a := algebraMap K⸨X⸩ A (n55e_E 0)
  set b := algebraMap K⸨X⸩ A (n55e_E 1)
  set c := algebraMap K⸨X⸩ A (n55e_O 0)
  set d := algebraMap K⸨X⸩ A (n55e_O 1)
  set p := algebraMap K⸨X⸩ A pp
  have key : t * ((b + ε * t ^ 3 * d) * (b + c - ε * t⁻¹ * (p * d + a)) -
      (b - ε * t ^ 3 * d) * (b + c + ε * t⁻¹ * (p * d + a))) = t * (-2 * ε * t⁻¹) := by
    linear_combination (2 * ε * d * (b + c)) * ht + (-2 * ε) * hP
      + (-2 * ε * b * (p * d + a) + 2 * ε) * hu
  exact mul_left_cancel₀ ht0 key

end MockTheta.N55
