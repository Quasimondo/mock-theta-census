module

public import MockTheta.N75HT188e
import Mathlib.Tactic

/-!
# v181 Theorem 188, part 6: the decomposition for `b < 0`

The double series converges absolutely (Lemma P167 of v174, `N74.n74_b_norm_f_le`), and for a
finite set `S` of blocks, `f − Σ_{k∈S} β_{Nk}W_k` is at most the sum of the moduli of the terms
`(m, n)` with `⌊n/N⌋ ∉ S` (`n75_h_decomp_neg`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.N60 MockTheta.N74 MockTheta.N55 MockTheta.K159

/-- `A/t⁴·e^{−δ/t} → 0`. -/
lemma n75_h_tendsto_exp_div4 (A : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t : ℝ ↦ A / t ^ 4 * Real.exp (-(δ / t))) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ δ / t) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hδ
  have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp h1).const_mul (A / δ ^ 4)
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : (t : ℝ) ≠ 0 := (show (0 : ℝ) < t from ht).ne'
  simp only [Function.comp_def]
  field_simp

section Decomp

variable {N : ℕ} [NeZero N] (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {a b c d e : ℤ}
  {s : ℂ} (ha : 0 < a) (had : Even (a + d)) (hce : Even (c + e)) (hc : 0 < c)
  (hD : b ^ 2 < a * c) (hs : s = 1 ∨ s = -1)
include hN hζ ha had hce hc hD hs

/-- The decomposition `f = Σ_{k∈S} β_{Nk}W_k + rest` with the rest bounded by the terms of the
other blocks. -/
lemma n75_h_decomp_neg {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    Summable (fun p ↦ ‖n74_b_term ζ t s 1 a b c d e 1 (-1) p‖) ∧
    Summable (fun n ↦ n75_d_beta180 ζ c e t n * n75_h_I188 ζ a b d s t n) ∧
    ∀ S : Finset ℕ, ‖n75_h_f188 ζ s a b c d e t -
      ∑ k ∈ S, n75_d_beta180 ζ c e t (N * k) * n75_h_W188 N ζ s a b c d e t k‖ ≤
      ∑' p : ℕ × ℕ, {p : ℕ × ℕ | p.2 / N ∉ S}.indicator
        (fun p ↦ ‖n74_b_term ζ t s 1 a b c d e 1 (-1) p‖) p := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hN.pos.ne'
  obtain ⟨_CT, _, hT⟩ := n74_b_norm_f_le (N := N) hN.pos hζ hs (Or.inl rfl) d e ha hc hD
    (Or.inl rfl) (Or.inr rfl)
  set T : ℕ × ℕ → ℂ := fun p ↦ n74_b_term ζ t s 1 a b c d e 1 (-1) p with hTdef
  have hsT : Summable (fun p ↦ ‖T p‖) := (hT t ht ht1).1
  have hsT' : Summable (fun q : ℕ × ℕ ↦ ‖T q.swap‖) := hsT.prod_symm
  have hTe : ∀ m n : ℕ, T (m, n) = n75_d_beta180 ζ c e t n * n75_h_tm ζ a b d s t n m :=
    fun m n ↦ n75_h_term_eq hζ0 had hce s t m n
  have hβ0 : ∀ n, n75_d_beta180 ζ c e t n ≠ 0 := fun n ↦ n75_d_beta180_ne hN hζ c e ht n
  -- the fibres
  have hfib : ∀ n : ℕ, Summable (fun m ↦ T (m, n)) := fun n ↦
    (hsT'.prod_factor n).of_norm
  have hstm : ∀ n : ℕ, Summable (n75_h_tm ζ a b d s t n) := by
    intro n
    refine ((hfib n).mul_left (n75_d_beta180 ζ c e t n)⁻¹).congr fun m ↦ ?_
    rw [hTe, ← mul_assoc, inv_mul_cancel₀ (hβ0 n), one_mul]
  set F : ℕ → ℂ := fun n ↦ n75_d_beta180 ζ c e t n * n75_h_I188 ζ a b d s t n with hF
  have hFe : ∀ n, F n = ∑' m, T (m, n) := by
    intro n
    simp only [hF]
    rw [n75_h_I188, ← tsum_mul_left]
    exact tsum_congr fun m ↦ (hTe m n).symm
  set g : ℕ → ℝ := fun n ↦ ∑' m, ‖T (m, n)‖ with hg
  have hFg : ∀ n, ‖F n‖ ≤ g n := fun n ↦ by
    rw [hFe]; exact norm_tsum_le_tsum_norm (hsT'.prod_factor n)
  have hsg : Summable g := hsT'.prod
  have hsF : Summable F := Summable.of_norm_bounded hsg hFg
  refine ⟨hsT, hsF, fun S ↦ ?_⟩
  -- the blocks
  have hblock : ∀ k : ℕ, ∑ j : ZMod N, F (j.val + N * k) =
      n75_d_beta180 ζ c e t (N * k) * n75_h_W188 N ζ s a b c d e t k := by
    intro k
    rw [n75_h_W188, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hF]
    simp only
    rw [add_comm j.val, n75_d_beta180_block hN hζ hce t k j.val]
    ring
  have hres : ∀ j : ZMod N, Summable (fun k : ℕ ↦ F (j.val + N * k)) := fun j ↦
    hsF.comp_injective (i := fun k : ℕ ↦ j.val + N * k) fun x y h ↦
      Nat.eq_of_mul_eq_mul_left hN.pos (Nat.add_left_cancel h)
  have hdiv : ∀ (j : ZMod N) (k : ℕ), (j.val + N * k) / N = k := by
    intro j k
    rw [Nat.add_mul_div_left _ _ hN.pos, Nat.div_eq_of_lt (ZMod.val_lt j), zero_add]
  set G : ℕ → ℂ := fun n ↦ if n / N ∈ S then 0 else F n with hG
  have hGb : ∀ n, ‖G n‖ ≤ ‖F n‖ := fun n ↦ by
    simp only [hG]; split_ifs <;> simp
  have hsG : Summable G := Summable.of_norm_bounded hsF.norm hGb
  have hGres : ∀ j : ZMod N, Summable (fun k : ℕ ↦ G (j.val + N * k)) := fun j ↦
    hsG.comp_injective (i := fun k : ℕ ↦ j.val + N * k) fun x y h ↦
      Nat.eq_of_mul_eq_mul_left hN.pos (Nat.add_left_cancel h)
  have hsplit : n75_h_f188 ζ s a b c d e t =
      ∑ k ∈ S, n75_d_beta180 ζ c e t (N * k) * n75_h_W188 N ζ s a b c d e t k + ∑' n, G n := by
    rw [n75_h_f188, show (fun n ↦ n75_d_beta180 ζ c e t n * n75_h_I188 ζ a b d s t n) = F from
      rfl, Nat.sumByResidueClasses hsF N, Nat.sumByResidueClasses hsG N]
    have h1 : ∀ j : ZMod N, ∑' k, F (j.val + N * k) =
        ∑ k ∈ S, F (j.val + N * k) + ∑' k, G (j.val + N * k) := by
      intro j
      rw [n75_d_tsum_split (hres j) S]
      congr 1
      refine tsum_congr fun k ↦ ?_
      simp only [hG, hdiv]
    simp only [h1, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ hblock k
  rw [hsplit, add_sub_cancel_left]
  -- the rest
  set h : ℕ × ℕ → ℝ := fun p ↦ {p : ℕ × ℕ | p.2 / N ∉ S}.indicator (fun p ↦ ‖T p‖) p with hh
  have hhb : ∀ p, h p ≤ ‖T p‖ := fun p ↦ by
    simp only [hh, Set.indicator]; split_ifs <;> simp
  have hh0 : ∀ p, 0 ≤ h p := fun p ↦ by
    simp only [hh, Set.indicator]; split_ifs <;> simp
  set H : ℕ × ℕ → ℝ := fun q ↦ h q.swap with hHd
  have hsH : Summable H := Summable.of_nonneg_of_le (fun q ↦ hh0 _) (fun q ↦ hhb _) hsT'
  have hHeq : ∑' q, H q = ∑' p, h p := (Equiv.prodComm ℕ ℕ).tsum_eq h
  have hGH : ∀ n, ‖G n‖ ≤ ∑' m, H (n, m) := by
    intro n
    by_cases hn : n / N ∈ S
    · simp only [hG, hn, ite_true, norm_zero]
      exact tsum_nonneg fun m ↦ hh0 _
    · have e : (fun m ↦ H (n, m)) = fun m ↦ ‖T (m, n)‖ := by
        funext m
        simp only [hHd, hh, Prod.swap_prod_mk]
        rw [Set.indicator_of_mem (by simpa using hn)]
      simp only [hG, hn, ite_false, e]
      exact hFg n
  calc ‖∑' n, G n‖ ≤ ∑' n, ‖G n‖ := norm_tsum_le_tsum_norm hsG.norm
    _ ≤ ∑' n, ∑' m, H (n, m) := hsG.norm.tsum_le_tsum hGH hsH.prod
    _ = ∑' q, H q := (hsH.tsum_prod).symm
    _ = _ := hHeq

end Decomp

end MockTheta.N75
