module

public import MockTheta.N77TC41
import Mathlib.Tactic

/-!
# v159 Observation M39 for the census functions bounded at the roots of odd order

The functions `((−q), 1/(−q); −, s₂)`: the double sum `f(ζe^{−t}) = Σ_{m,n} (−1)^m s₂^n
q^{E(m,n)} (−q)_m/(−q)_n` (`N74.n74_b_f` with `ε₁ = −1`, `ε₂ = 1`) is absolutely summable, so it
is the iterated sum `Σ_n γ_n I_n` of Theorem 179 (`N75.n75_d_f179`), and Theorem 179 gives the
radial limit `f°(ζ)` (the regularised value). With Theorem 156 for two factors `1/(−q)` this is
Observation M39 for the 494 census functions that are bounded at the roots of odd order
(300 with two factors `1/(−q)`, 194 of the family `((−q), 1/(−q); −, +)`, among them d900).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N74 MockTheta.N75 MockTheta.K159

lemma n77_uu_two_dvd {a d : ℤ} (had : Even (a + d)) (m : ℤ) : 2 ∣ a * m ^ 2 + d * m := by
  obtain ⟨x, hx⟩ := Int.even_mul_pred_self m
  obtain ⟨u, hu⟩ := had
  exact ⟨a * x + u * m, by linear_combination a * hx + m * hu⟩

/-- `E(m, n) = E₁(m) + bmn + E₂(n)` when `a + d`, `c + e` are even. -/
lemma n77_uu_kfE {a b c d e : ℤ} (had : Even (a + d)) (hce : Even (c + e)) (m n : ℕ) :
    kf_E a b c d e m n = n75_d_E1 a d m + b * m * n + n75_d_E1 c e n := by
  obtain ⟨x, hx⟩ := n77_uu_two_dvd had (m : ℤ)
  obtain ⟨y, hy⟩ := n77_uu_two_dvd hce (n : ℤ)
  unfold kf_E n75_d_E1
  rw [hx, hy, show a * (m : ℤ) ^ 2 + 2 * b * m * n + c * n ^ 2 + d * m + e * n =
    2 * (x + y + b * m * n) by linear_combination hx + hy]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, Int.mul_ediv_cancel_left]
  ring

/-- The term of the double sum is `γ_n` times the term of `I_n`. -/
lemma n77_uu_term_eq (ζ : ℂ) (t : ℝ) {a b c d e : ℤ} (had : Even (a + d)) (hce : Even (c + e))
    {s : ℂ} (hζ : ζ ≠ 0) (m n : ℕ) :
    n74_b_term ζ t (-1) s a b c d e (-1) 1 (m, n) =
      n75_d_gam179 ζ c e s t n * n75_d_F178 ζ a b d t n m := by
  have hq : ζ * cexp (-(t : ℂ)) ≠ 0 := mul_ne_zero hζ (Complex.exp_ne_zero _)
  unfold n74_b_term n74_b_F n75_d_gam179 n75_d_F178
  simp only [neg_neg, zpow_one, zpow_neg, Complex.ofReal_exp, Complex.ofReal_neg]
  rw [n77_uu_kfE had hce, zpow_add₀ hq]
  ring

/-- The double sum is the iterated sum of Theorem 179. -/
lemma n77_uu_f_eq {N : ℕ} {ζ : ℂ} (hN : 0 < N) (hζ : IsPrimitiveRoot ζ N) {a b c d e : ℤ}
    (ha : 0 < a) (hc : 0 < c) (hb : b ^ 2 < a * c) (had : Even (a + d)) (hce : Even (c + e))
    {s : ℂ} (hs : s = 1 ∨ s = -1) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    n74_b_f ζ t (-1) s a b c d e (-1) 1 = n75_d_f179 ζ a b c d e s t := by
  obtain ⟨C, -, hP⟩ := n74_b_P167 hN hζ (Or.inr rfl) hs d e ha hc hb (Or.inr rfl) (Or.inl rfl)
    one_pos
  have hsum := (hP Set.univ (n74_b_Hmax N a b c (-1) 1) (fun _ _ hU hV _ ↦
    n74_b_H_le_Hmax ha hc hb (Or.inr rfl) (Or.inl rfl) hU hV) t ht ht1).1
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hN.ne'
  set f := n74_b_term ζ t (-1) s a b c d e (-1) 1
  have hs : Summable f := hsum.of_norm
  set g : ℕ × ℕ → ℂ := fun p ↦ f p.swap
  have hg : Summable g := (Equiv.prodComm ℕ ℕ).summable_iff.2 hs
  have e1 : ∑' p, f p = ∑' p, g p := ((Equiv.prodComm ℕ ℕ).tsum_eq f).symm
  rw [n74_b_f, e1, hg.tsum_prod' fun n ↦ hg.prod_factor n, n75_d_f179]
  refine tsum_congr fun n ↦ ?_
  simp only [g, f, Prod.swap_prod_mk, n77_uu_term_eq ζ t had hce hζ0, n75_d_I178]
  exact tsum_mul_left

/-- Theorem 179 for the double sum `f(ζe^{−t})`, with boundedness near `t = 0`. -/
lemma n77_uu_lim179 {N : ℕ} [NeZero N] (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    {a b c d e : ℤ} (ha : 1 ≤ a) (hb : b ^ 2 < a * c) (had : Even (a + d)) (hce : Even (c + e))
    {s : ℂ} (hs : s = 1 ∨ s = -1)
    (hyp : Real.log 2 ^ 2 * c / (2 * (a * c - b ^ 2)) < π ^ 2 / (2 * a + 1)) :
    (∃ t₀ B : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖n74_b_f ζ t (-1) s a b c d e (-1) 1‖ ≤ B) ∧
    Tendsto (fun t ↦ n74_b_f ζ t (-1) s a b c d e (-1) 1) (𝓝[>] 0)
      (𝓝 (n75_d_fcirc179 N ζ a b c d e s)) := by
  have hc : 0 < c := by nlinarith [sq_nonneg b]
  have hlim := (n75_d_thm179 hN hζ ha had hce (by linarith) hs hyp).2
  have hev : (fun t ↦ n75_d_f179 ζ a b c d e s t) =ᶠ[𝓝[>] 0]
      fun t ↦ n74_b_f ζ t (-1) s a b c d e (-1) 1 := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact (n77_uu_f_eq hN.pos hζ (by omega) hc hb had hce hs ht.1 ht.2).symm
  have hlim2 := hlim.congr' hev
  refine ⟨?_, hlim2⟩
  have h1 := hlim2.norm.eventually (gt_mem_nhds (lt_add_one ‖n75_d_fcirc179 N ζ a b c d e s‖))
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h1)
  refine ⟨ε / 2, _, by positivity, fun t ht htε ↦ (hP ?_ ht).le⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos ht]
  linarith

/-- **v159 Observation M39 for the census.** For every census function that is bounded at the
roots of odd order (the 494 functions: 300 with two factors `1/(−q)`, 194 of the family
`((−q), 1/(−q); −, +)`, among them d1151, d429, d2613, d3711 and d900) and every primitive root
`ζ` of odd order `N`: `f` is bounded on the radius at `ζ` and `lim f(ρζ) = f°(ζ)` (`ρ = e^{−t}`
for the second family), where `f°(ζ)` is the value of Lemma P155 (`kf_fcirc`), regularised for
the factor `(−q)_m` (`n75_d_fcirc179`, with the factor `1/3 = 1/(1 + 2)`).

Scope: the census is the table `n77_tt_census`; the functions with two factors `1/(−q)` are the
sums of `n74_a_ft` at `q = ρζ`, those of the family `((−q), 1/(−q); −, +)` the double sums
`n74_b_f ζ t (−1) 1 a b c d e (−1) 1` at `q = ζe^{−t}`; "bounded at the roots of odd order" is
the set of the census report (the 494 functions, `n77_tt_counts42`), and for these boundedness
is proved, not assumed. Not formalised: the numerical comparisons of §2.
[formalises: v159 Observation M39 (given the census table)] -/
theorem n77_uu_M39 :
    n77_tt_cnt (fun x ↦ n77_tt_inv2 x || n77_tt_f177 x) = 494 ∧
    (∀ x ∈ n77_tt_census, n77_tt_inv2 x = true →
      ∀ (N : ℕ) (ζ : ℂ), Odd N → IsPrimitiveRoot ζ N →
      (∃ ρ₀ B : ℝ, ρ₀ < 1 ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ < 1 →
        ‖∑' p, n74_a_ft (ρ * ζ) x.s₁ x.s₂ x.a x.b x.c x.d x.e p‖ ≤ B) ∧
      Tendsto (fun ρ : ℝ ↦ ∑' p, n74_a_ft (ρ * ζ) x.s₁ x.s₂ x.a x.b x.c x.d x.e p) (𝓝[<] 1)
        (𝓝 (kf_fcirc N ζ x.s₁ x.s₂ x.a x.b x.c x.d x.e))) ∧
    (∀ x ∈ n77_tt_census, n77_tt_f177 x = true →
      ∀ (N : ℕ) [NeZero N], Odd N → ∀ ζ : ℂ, IsPrimitiveRoot ζ N →
      (∃ t₀ B : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        ‖n74_b_f ζ t (-1) 1 x.a x.b x.c x.d x.e (-1) 1‖ ≤ B) ∧
      Tendsto (fun t ↦ n74_b_f ζ t (-1) 1 x.a x.b x.c x.d x.e (-1) 1) (𝓝[>] 0)
        (𝓝 (n75_d_fcirc179 N ζ x.a x.b x.c x.d x.e 1))) := by
  refine ⟨n77_tt_counts42.2.2.2.2, fun x hx h ↦ (n77_tt_cor42.2.2.2.1 x hx h), ?_⟩
  intro x hx h N _ hN ζ hζ
  have hf := n77_tt_mem_forms hx (by simp [h])
  obtain ⟨-, -, had, hce, -, -, hb⟩ := n77_tt_parpd hx
  obtain ⟨ha, -, -, hyp⟩ := n77_hh_cor41.1.2 _ _ _ hf
  exact n77_uu_lim179 hN hζ ha hb had hce (Or.inl rfl) hyp

end MockTheta.N77
