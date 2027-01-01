module

public import MockTheta.N75QK0
public import MockTheta.LemmaP237c
import Mathlib.Tactic

/-!
# v209: the vector `(u, 𝔳 + 𝔴, 𝔳 − 𝔴)` as general `K₀`-series

The 6k(k + 1) functions of v209 (`MockTheta.V209.uK`, `vK`, `wK`, the `K₀`-series of Zwegers'
`Φ`), in the basis `u_{α,β}`, `𝔳_{j,l} + 𝔴_{j,l}`, `𝔳_{j,l} − 𝔴_{j,l}`, written as general
`K₀`-series `n75_q_ser` over `J = ℤ² ⊕ ℤ²` (the two cosets `y₁ = (j/(4p), l/(4p′))`,
`y₂ = (j/(4p), (2p′ − l)/(4p′))`; for `u` the second summand is `0`):

* `𝔳 ± 𝔴`: the terms of `V_{y₁} ± U_{y₁}` with `n + ν` of the wrong parity cancel, and those of
  `V_{y₂} ± (−1)^{(p′−l)/2}U_{y₂}` likewise, so all frequencies lie in one coset `κ + ℤ`,
  `κ = Q(y₁)` resp. `Q(y₁) + ½`; for `u_{α,β}`, `κ = Q(a)`;
* all frequencies have `|Q| ≥ μ = 1/(16pp′)` (Theorem 219 (e)), the sums
  `Σ|c|e^{−ε|Q|}` converge (Gaussian majorant, `|Q(r)| ≥ |r|²/8` on the support of `w`), and a
  frequency `q` carries at most `O(√|q|)` lattice points (`freqSet_card`);
* `n75_q_hyp`: the hypotheses `n75_q_Hyp` for every component; `n75_q_G_eq`: the components are
  these series on the upper half-plane.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic MockTheta.N65 MockTheta.N73 MockTheta.V209
  MockTheta.ZwegersS
open scoped Real

noncomputable section

namespace MockTheta.N75

variable {k : ℕ}

/-! ### One lattice coset -/

/-- The weight `w(r) = ρ_A(r) + ρ_A^⊥(r)` at `r = x + n`. -/
abbrev n75_q_w (k : ℕ) (x : ℝ × ℝ) (n : ℤ × ℤ) : ℝ := rhoA k (pt x n) + rhoP k (pt x n)

lemma n75_q_norm_ws (x : ℝ × ℝ) {s : ℂ} (hs : ‖s‖ ≤ 2) (n : ℤ × ℤ) :
    ‖(n75_q_w k x n : ℂ) * s‖ ≤ 4 := by
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (w_nonneg _)]
  nlinarith [w_le_two (k := k) (pt x n), w_nonneg (k := k) (pt x n), norm_nonneg s]

lemma n75_q_lat_sum (x : ℝ × ℝ) (s : ℤ × ℤ → ℂ) (hs : ∀ n, ‖s n‖ ≤ 2) {ε : ℝ} (hε : 0 < ε) :
    Summable fun n ↦ ‖(n75_q_w k x n : ℂ) * s n‖ * Real.exp (-(ε * |QQ k (pt x n)|)) := by
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    ((summable_gauss2 (δ := ε / (8 * π)) (by positivity) one_ne_zero one_ne_zero
      x.1 x.2).mul_left 4)
  by_cases hw : n75_q_w k x n = 0
  · rw [hw]; simp only [ofReal_zero, zero_mul, norm_zero]; positivity
  have hQ := QQ_ge_of_w (pt x n) hw
  rw [pt_sq] at hQ
  have h2 : Real.exp (-(ε * |QQ k (pt x n)|)) ≤ Real.exp (-π * (ε / (8 * π)) *
      ((1 * (n.1 : ℝ) + x.1) ^ 2 + (1 * (n.2 : ℝ) + x.2) ^ 2)) := by
    refine Real.exp_le_exp.2 ?_
    have e : -π * (ε / (8 * π)) = -(ε / 8) := by field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_left hQ hε.le
    nlinarith
  exact mul_le_mul (n75_q_norm_ws x (hs n) n) h2 (Real.exp_pos _).le (by norm_num)

lemma n75_q_lat_fib (x : ℝ × ℝ) (s : ℤ × ℤ → ℂ) (hs : ∀ n, ‖s n‖ ≤ 2) (q : ℝ)
    (F : Finset (ℤ × ℤ)) (hF : ∀ n ∈ F, QQ k (pt x n) = q) :
    ∑ n ∈ F, ‖(n75_q_w k x n : ℂ) * s n‖ ≤ 16 * √(8 * |q|) + 8 := by
  have h := freqSet_card (k := k) x q
  set F' := F.filter fun n ↦ n75_q_w k x n ≠ 0
  have hF' : (F' : Set (ℤ × ℤ)) ⊆ freqSet k x q := by
    intro n hn
    simp only [F', Finset.coe_filter, Set.mem_setOf_eq] at hn
    exact ⟨hn.2, hF n hn.1⟩
  have hc : (F'.card : ℝ) ≤ (freqSet k x q).ncard := by
    rw [← Set.ncard_coe_finset]; exact_mod_cast Set.ncard_le_ncard hF' h.1
  have e : ∑ n ∈ F, ‖(n75_q_w k x n : ℂ) * s n‖ = ∑ n ∈ F', ‖(n75_q_w k x n : ℂ) * s n‖ := by
    rw [Finset.sum_filter_of_ne]
    intro n _ hn hw
    apply hn; rw [hw]; simp
  rw [e]
  calc ∑ n ∈ F', ‖(n75_q_w k x n : ℂ) * s n‖ ≤ ∑ _n ∈ F', (4 : ℝ) :=
        Finset.sum_le_sum fun n _ ↦ n75_q_norm_ws x (hs n) n
    _ = 4 * F'.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 16 * √(8 * |q|) + 8 := by linarith [h.2]

/-! ### The frequencies -/

lemma n75_q_QQ_od (X Y : ℤ) (n : ℤ × ℤ) : QQ k (pt (od k X Y) n) = QQ k (od k X Y) +
    ((X : ℝ) * n.1 - Y * n.2) / 2 +
      ((2 * k + 2) * (n.1 : ℝ) ^ 2 - (2 * k + 1) * (n.2 : ℝ) ^ 2) := by
  simp only [Qf, pt, od, Prod.fst_add, Prod.snd_add, N1_eq, N2_eq]
  field_simp
  ring

lemma n75_q_QQ_ev (α β : ℤ) (n : ℤ × ℤ) : QQ k (pt (ev k α β) n) = QQ k (ev k α β) +
    ((α * n.1 - β * n.2 + (2 * k + 2) * n.1 ^ 2 - (2 * k + 1) * n.2 ^ 2 : ℤ) : ℝ) := by
  simp only [Qf, pt, ev, Prod.fst_add, Prod.snd_add, N1_eq, N2_eq]
  push_cast
  field_simp
  ring

lemma n75_q_QQ_l2 (j : ℤ) (t : ℕ) (ht : t ≤ 2 * k) :
    QQ k (od k j (2 * ((2 * k - t : ℕ) : ℤ) + 1)) = QQ k (od k j (2 * (t : ℤ) + 1)) +
      ((t : ℝ) - k) / 2 := by
  simp only [Qf, od, N1_eq, N2_eq]
  push_cast [Nat.cast_sub ht]
  field_simp
  ring

/-- `μ = 1/(16pp′)`. -/
abbrev n75_q_mu (k : ℕ) : ℝ := 1 / (16 * (2 * k + 2) * (2 * k + 1))

lemma n75_q_mu_pos : 0 < n75_q_mu k := by positivity

lemma n75_q_low_of {q : ℝ} {z : ℤ} (hz : z ≠ 0) (h : 16 * (2 * k + 2) * (2 * k + 1) * q = z) :
    n75_q_mu k ≤ |q| := by
  have hD : (0 : ℝ) < 16 * (2 * k + 2) * (2 * k + 1) := by positivity
  have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  have e : |q| = |(z : ℝ)| / (16 * (2 * k + 2) * (2 * k + 1)) := by
    rw [← h, abs_mul, abs_of_pos hD]; field_simp
  rw [e, n75_q_mu]
  exact div_le_div_of_nonneg_right h1 hD.le

lemma n75_q_low_od (j l : ℤ) (hj : Odd j) (n : ℤ × ℤ) :
    n75_q_mu k ≤ |QQ k (pt (od k j l) n)| := by
  obtain ⟨z, hz, he⟩ := freq_odd (k := k) j l hj n
  exact n75_q_low_of (by rintro rfl; exact (Int.not_odd_zero hz).elim) he

lemma n75_q_low_ev (α β : ℤ) (hβ0 : 0 < β) (hβ1 : β < 4 * k + 2) (n : ℤ × ℤ) :
    n75_q_mu k ≤ |QQ k (pt (ev k α β) n)| := by
  obtain ⟨z, he⟩ := freq_even (k := k) α β n
  have hne : QQ k (pt (ev k α β) n) ≠ 0 := by
    rw [ev_eq_od]
    refine QQ_ne_cls _ _ (fun h ↦ ?_) n
    have := Int.le_of_dvd (by omega) h.2
    omega
  refine n75_q_low_of (z := 4 * z) ?_ (by rw [he]; push_cast; ring)
  rintro h0
  apply hne
  have hD : (16 * (2 * k + 2) * (2 * k + 1) : ℝ) ≠ 0 := by positivity
  have : (4 * z : ℝ) = 0 := by exact_mod_cast h0
  rw [this] at he
  exact (mul_eq_zero.1 he).resolve_left hD

/-! ### Parities -/

lemma n75_q_even_of {m : ℤ} (h : (1 : ℂ) + (-1) ^ m ≠ 0) : Even m := by
  by_contra ho
  rw [Int.not_even_iff_odd] at ho
  exact h (by rw [ho.neg_one_zpow]; ring)

lemma n75_q_negpow_mul (e : ℕ) (a b : ℤ) :
    (-1 : ℂ) ^ e * (-1 : ℂ) ^ a * (-1 : ℂ) ^ b = (-1 : ℂ) ^ ((e : ℤ) + a + b) := by
  rw [zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_natCast]

lemma n75_q_norm_sgn (e : ℕ) (a b : ℤ) :
    ‖(1 : ℂ) + (-1) ^ e * (-1 : ℂ) ^ a * (-1 : ℂ) ^ b‖ ≤ 2 := by
  refine (norm_add_le _ _).trans ?_
  simp only [norm_one, norm_mul, norm_pow, norm_zpow, norm_neg, one_pow, one_zpow, mul_one]
  norm_num

/-! ### The components -/

/-- The index set `ℤ² ⊕ ℤ²` of the two cosets. -/
abbrev n75_q_J : Type := (ℤ × ℤ) ⊕ (ℤ × ℤ)

/-- The index `(α, b)` resp. `(i, t)` of a component in one block. -/
abbrev n75_q_Ix (k : ℕ) : Type := Fin (2 * k + 2) × Fin k

/-- The class `a = (α/(2p), β/(2p′))`, `β = 2b + 1`, of `u_{α,β}`. -/
abbrev n75_q_aE (k : ℕ) (x : n75_q_Ix k) : ℝ × ℝ := ev k (x.1 : ℕ) (2 * (x.2 : ℕ) + 1)

/-- The odd class `y₁ = (j/(4p), l/(4p′))`, `j = 2i + 1`, `l = 2t + 1`. -/
abbrev n75_q_y1 (k : ℕ) (x : n75_q_Ix k) : ℝ × ℝ := od k (2 * (x.1 : ℕ) + 1) (2 * (x.2 : ℕ) + 1)

/-- The odd class `y₂ = (j/(4p), (2p′ − l)/(4p′))`. -/
abbrev n75_q_y2 (k : ℕ) (x : n75_q_Ix k) : ℝ × ℝ :=
  od k (2 * (x.1 : ℕ) + 1) (2 * ((2 * k - (x.2 : ℕ) : ℕ) : ℤ) + 1)

/-- The coefficients of `u_{α,β}`: `w(r)(−1)^{n+ν}` on `a + ℤ²`, `0` on the second copy. -/
def n75_q_cU (k : ℕ) (x : n75_q_Ix k) : n75_q_J → ℂ :=
  Sum.elim (fun n ↦ (n75_q_w k (n75_q_aE k x) n : ℂ) * (-1 : ℂ) ^ (n.1 + n.2)) fun _ ↦ 0

/-- The frequencies of `u_{α,β}`. -/
def n75_q_QU (k : ℕ) (x : n75_q_Ix k) : n75_q_J → ℝ :=
  Sum.elim (fun n ↦ QQ k (pt (n75_q_aE k x) n)) fun _ ↦ 0

/-- The coefficients of `𝔳 + (−1)^e𝔴`: `w(r)(1 + (−1)^e(−1)^{n+ν})` on `y₁ + ℤ²` and
`−w(r)(1 + (−1)^e(−1)^{k−t}(−1)^{n+ν})` on `y₂ + ℤ²`. -/
def n75_q_cS (k e : ℕ) (x : n75_q_Ix k) : n75_q_J → ℂ :=
  Sum.elim (fun n ↦ (n75_q_w k (n75_q_y1 k x) n : ℂ) *
      (1 + (-1) ^ e * (-1 : ℂ) ^ (0 : ℤ) * (-1 : ℂ) ^ (n.1 + n.2)))
    fun n ↦ (n75_q_w k (n75_q_y2 k x) n : ℂ) *
      (-(1 + (-1) ^ e * (-1 : ℂ) ^ ((k : ℤ) - (x.2 : ℕ)) * (-1 : ℂ) ^ (n.1 + n.2)))

/-- The frequencies of `𝔳 ± 𝔴`. -/
def n75_q_QS (k : ℕ) (x : n75_q_Ix k) : n75_q_J → ℝ :=
  Sum.elim (fun n ↦ QQ k (pt (n75_q_y1 k x) n)) fun n ↦ QQ k (pt (n75_q_y2 k x) n)

/-! ### The hypotheses of `n75_q_Hyp` -/

lemma n75_q_hyp_U (x : n75_q_Ix k) :
    n75_q_Hyp (n75_q_cU k x) (n75_q_QU k x) (QQ k (n75_q_aE k x)) (n75_q_mu k) where
  hμ := n75_q_mu_pos
  hlow j hj := by
    rcases j with n | n
    · exact n75_q_low_ev _ _ (by omega) (by have := x.2.2; omega) n
    · exact (hj rfl).elim
  hcos j hj := by
    rcases j with n | n
    · exact ⟨_, n75_q_QQ_ev _ _ n⟩
    · exact (hj rfl).elim
  hsum ε hε := by
    refine Summable.sum _ ?_ ?_
    · exact n75_q_lat_sum (k := k) _ _ (fun n ↦ by simp) hε
    · simp only [Function.comp_def, n75_q_cU, Sum.elim_inr, norm_zero, zero_mul]
      exact summable_zero
  hfib := by
    refine n75_q_hfib_of (n75_q_mu_pos (k := k)) (fun j hj ↦ ?_) (D := 1) zero_le_one
      fun m F hF ↦ ?_
    · rcases j with n | n
      · exact n75_q_low_ev _ _ (by omega) (by have := x.2.2; omega) n
      · exact (hj rfl).elim
    rw [← Finset.toLeft_disjSum_toRight (u := F), Finset.sum_disjSum, one_mul]
    simp only [n75_q_cU, Sum.elim_inl, Sum.elim_inr, norm_zero, Finset.sum_const_zero, add_zero]
    exact n75_q_lat_fib (k := k) _ _ (fun n ↦ by simp) _ _
      fun n hn ↦ hF _ (Finset.mem_toLeft.1 hn)

lemma n75_q_hyp_S (e : ℕ) (x : n75_q_Ix k) :
    n75_q_Hyp (n75_q_cS k e x) (n75_q_QS k x) (QQ k (n75_q_y1 k x) + e / 2) (n75_q_mu k) where
  hμ := n75_q_mu_pos
  hlow j _ := by
    rcases j with n | n
    · exact n75_q_low_od _ _ (by simp) n
    · exact n75_q_low_od _ _ (by simp) n
  hcos j hj := by
    rcases j with n | n
    · simp only [n75_q_cS, Sum.elim_inl, ne_eq, mul_eq_zero, ofReal_eq_zero, not_or] at hj
      rw [n75_q_negpow_mul] at hj
      obtain ⟨m, hm⟩ := n75_q_even_of hj.2
      simp only [n75_q_QS, Sum.elim_inl]
      rw [n75_q_QQ_od]
      refine ⟨(x.1 : ℕ) * n.1 - (x.2 : ℕ) * n.2 + m - n.2 - e +
        (2 * k + 2) * n.1 ^ 2 - (2 * k + 1) * n.2 ^ 2, ?_⟩
      have hm' : ((e : ℤ) : ℝ) + 0 + (n.1 + n.2) = m + m := by exact_mod_cast hm
      push_cast at hm' ⊢
      linear_combination (1 / 2 : ℝ) * hm'
    · simp only [n75_q_cS, Sum.elim_inr, ne_eq, mul_eq_zero, ofReal_eq_zero, neg_eq_zero,
        not_or] at hj
      rw [n75_q_negpow_mul] at hj
      obtain ⟨m, hm⟩ := n75_q_even_of hj.2
      have ht : (x.2 : ℕ) ≤ 2 * k := by have := x.2.2; omega
      simp only [n75_q_QS, Sum.elim_inr]
      rw [n75_q_QQ_od, n75_q_QQ_l2 _ _ ht]
      refine ⟨(x.1 : ℕ) * n.1 - (2 * k - (x.2 : ℕ)) * n.2 + m - n.2 - e - k + (x.2 : ℕ) +
        (2 * k + 2) * n.1 ^ 2 - (2 * k + 1) * n.2 ^ 2, ?_⟩
      have hm' : ((e : ℤ) : ℝ) + ((k : ℝ) - (x.2 : ℕ)) + (n.1 + n.2) = m + m := by
        exact_mod_cast hm
      push_cast [Nat.cast_sub ht] at hm' ⊢
      linear_combination (1 / 2 : ℝ) * hm'
  hsum ε hε := by
    refine Summable.sum _ ?_ ?_
    · exact n75_q_lat_sum (k := k) _ _ (fun n ↦ n75_q_norm_sgn _ _ _) hε
    · exact n75_q_lat_sum (k := k) _ _ (fun n ↦ by rw [norm_neg]; exact n75_q_norm_sgn _ _ _) hε
  hfib := by
    refine n75_q_hfib_of (n75_q_mu_pos (k := k)) (fun j _ ↦ ?_) (D := 2) zero_le_two fun m F hF ↦ ?_
    · rcases j with n | n
      · exact n75_q_low_od _ _ (by simp) n
      · exact n75_q_low_od _ _ (by simp) n
    rw [← Finset.toLeft_disjSum_toRight (u := F), Finset.sum_disjSum, two_mul]
    gcongr
    · exact n75_q_lat_fib (k := k) _ _ (fun n ↦ n75_q_norm_sgn _ _ _) _ _
        fun n hn ↦ hF _ (Finset.mem_toLeft.1 hn)
    · exact n75_q_lat_fib (k := k) _ _ (fun n ↦ by rw [norm_neg]; exact n75_q_norm_sgn _ _ _) _ _
        fun n hn ↦ hF _ (Finset.mem_toRight.1 hn)

end MockTheta.N75
