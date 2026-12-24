module

public import MockTheta.N74BP166b
public import MockTheta.N74BT170c
public import MockTheta.N74BP165c
import Mathlib.Tactic

/-!
# v172 Theorem 166, part 1: blocks, inner sums and their continuity

At `q = ζe^{−t}`, `ζ` primitive of odd order `N`, `y = e^{−Nbt}`:
`b_{Nb+c} = b_{Nb}·R_c(y, t)` with `R_c(y, t) = y^c q^{c(c+d)/2}(−yq; q)_c`, and
`Φ(e + 2m) = Ψ(t, q^m)` with `Ψ(t, w) = Σ_n T_n(e)wⁿ`, `q^{Nb+c} = y·q^c`. The block sum
`G(y, t) = Σ_{c<N} R_c(y, t)Ψ(t, yq^c)` is continuous at `(x, 0)` within `[0, 1]²`, with the
value `Ω_{d,e}(ζ)`.
-/

@[expose] public section

open Finset Complex Real Filter Topology Set

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.V189 MockTheta.K159 QSeries.Analytic

/-- `R_c(y, t) = y^c q^{c(c+d)/2}(−yq; q)_c`. -/
def n74_b_Rc (ζ : ℂ) (d : ℕ) (c : ℕ) (y t : ℝ) : ℂ :=
  (y : ℂ) ^ c * (ζ * cexp (-t)) ^ (c * (c + d) / 2) *
    qPochhammer (-((y : ℂ) * (ζ * cexp (-t)))) (ζ * cexp (-t)) c

/-- `Ψ(t, w) = Σ_n T_n(e)wⁿ`, `e = 2k`. -/
def n74_b_Psi (ζ : ℂ) (k : ℕ) (t : ℝ) (w : ℂ) : ℂ := ∑' n : ℕ, n57c_T ζ t k n * w ^ n

/-- The block sum `G(y, t) = Σ_{c<N} R_c(y, t)Ψ(t, yq^c)`. -/
def n74_b_G (N : ℕ) (ζ : ℂ) (d k : ℕ) (y t : ℝ) : ℂ :=
  ∑ c ∈ range N, n74_b_Rc ζ d c y t * n74_b_Psi ζ k t ((y : ℂ) * (ζ * cexp (-t)) ^ c)

/-- `Ω_{d,e}(ζ) = Σ_{c<N} x^c ζ^{c(c+d)/2}(−ζx; ζ)_c P_e(xζ^c)`. -/
def n74_b_Om (N : ℕ) (ζ : ℂ) (d k : ℕ) : ℂ :=
  ∑ c ∈ range N, (n74_b_x N : ℂ) ^ c * ζ ^ (c * (c + d) / 2) *
    qPochhammer (-(ζ * (n74_b_x N : ℂ))) ζ c * n74_b_Pe ζ k ((n74_b_x N : ℂ) * ζ ^ c)

/-- `E_C = Σ_b b_{Nb}`. -/
def n74_b_EC (N : ℕ) (ζ : ℂ) (d : ℕ) (t : ℝ) : ℂ := ∑' b : ℕ, n74_b_bm ζ d t (N * b)

lemma n74_b_qNb {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (t : ℝ) (b : ℕ) :
    (ζ * cexp (-t)) ^ (N * b) = ((Real.exp (-(N * b * t)) : ℝ) : ℂ) := by
  rw [mul_pow, pow_mul, hζ.pow_eq_one, one_pow, one_mul, ← Complex.exp_nat_mul,
    Complex.ofReal_exp]
  congr 1; push_cast; ring

/-- The block identity `b_{Nb+c} = b_{Nb}·R_c(y_b, t)`. -/
lemma n74_b_bm_block {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {d : ℕ} (hd : Odd d) (t : ℝ)
    (b c : ℕ) :
    n74_b_bm ζ d t (N * b + c) =
      n74_b_bm ζ d t (N * b) * n74_b_Rc ζ d c (Real.exp (-(N * b * t))) t := by
  set q := ζ * cexp (-t)
  have hy := n74_b_qNb hζ t b
  have hE : (N * b + c) * (N * b + c + d) / 2 = N * b * (N * b + d) / 2 + (N * b) * c +
      c * (c + d) / 2 := by
    have h1 := n74_b_two_dvd hd (N * b + c)
    have h2 := n74_b_two_dvd hd (N * b)
    have h3 := n74_b_two_dvd hd c
    have : 2 * ((N * b + c) * (N * b + c + d) / 2) =
        2 * (N * b * (N * b + d) / 2 + (N * b) * c + c * (c + d) / 2) := by
      rw [h1, show 2 * (N * b * (N * b + d) / 2 + (N * b) * c + c * (c + d) / 2) =
        2 * (N * b * (N * b + d) / 2) + 2 * ((N * b) * c) + 2 * (c * (c + d) / 2) by ring, h2, h3]
      ring
    exact Nat.eq_of_mul_eq_mul_left two_pos this
  unfold n74_b_bm n74_b_Rc
  rw [hE, pow_add, pow_add, pow_mul q (N * b) c, hy]
  unfold qPochhammer
  rw [prod_range_add]
  have hP : ∏ x ∈ range c, (1 - -q * q ^ (N * b + x)) =
      ∏ x ∈ range c, (1 - -(((Real.exp (-(N * b * t)) : ℝ) : ℂ) * q) * q ^ x) := by
    refine prod_congr rfl fun i _ ↦ ?_
    rw [pow_add, hy]; ring
  rw [hP]
  ring

/-- `T_n(e + 2m) = T_n(e)·(q^m)ⁿ`. -/
lemma n74_b_T_shift (ζ : ℂ) (t : ℝ) (k m n : ℕ) :
    n57c_T ζ t (k + m) n = n57c_T ζ t k n * ((ζ * cexp (-t)) ^ m) ^ n := by
  unfold n57c_T
  rw [← pow_mul, div_mul_eq_mul_div, ← pow_add]
  congr 2; ring

/-- `q^{Nb+c} = y_b·q^c`. -/
lemma n74_b_q_block {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (t : ℝ) (b c : ℕ) :
    (ζ * cexp (-t)) ^ (N * b + c) =
      ((Real.exp (-(N * b * t)) : ℝ) : ℂ) * (ζ * cexp (-t)) ^ c := by
  rw [pow_add, n74_b_qNb hζ t b]

/-- The term `(m, n)` of `𝔉_C(d, e)` is `b_m·T_n(e + 2m)`. -/
lemma n74_b_termC {ζ : ℂ} (hζ0 : ζ ≠ 0) {d : ℕ} (hd : Odd d) (t : ℝ) (k m n : ℕ) :
    n74_b_term ζ t 1 1 1 1 2 d (2 * k) (-1) 1 (m, n) = n74_b_bm ζ d t m * n57c_T ζ t (k + m) n := by
  have hq : ζ * cexp (-t) ≠ 0 := mul_ne_zero hζ0 (Complex.exp_ne_zero _)
  have had : Even ((1 : ℤ) - d) := by
    obtain ⟨r, hr⟩ := hd; exact ⟨-r, by push_cast [hr]; ring⟩
  have h1 := kf_two_E (b := 1) (c := 2) (e := 2 * k) had (by simp [Int.even_sub]) m n
  have h2 := n74_b_two_dvd hd m
  have hE : kf_E 1 1 2 d (2 * k) m n = ((m * (m + d) / 2 + (n ^ 2 + (k + m) * n) : ℕ) : ℤ) := by
    have : (2 : ℤ) * ((m * (m + d) / 2 : ℕ) : ℤ) = (m : ℤ) * (m + d) := by exact_mod_cast h2
    push_cast at h1 ⊢
    linarith
  unfold n74_b_term n74_b_F n74_b_bm n57c_T
  rw [hE, zpow_natCast, pow_add, one_pow, one_pow, one_mul, one_mul]
  simp only [neg_neg, zpow_one, zpow_neg]
  ring

/-! ### The inner sums -/

lemma n74_b_T_cont {N : ℕ} {ζ : ℂ} (hodd : Odd N) (hζ : IsPrimitiveRoot ζ N) (k n : ℕ) :
    Continuous (fun t : ℝ ↦ n57c_T ζ t k n) := by
  unfold n57c_T
  refine Continuous.div (by fun_prop) ?_ fun t ↦ n74_b_poch_ne hodd hζ t n
  unfold qPochhammer
  exact continuous_finsetProd _ fun i _ ↦ by fun_prop

lemma n74_b_T_bound0 {N : ℕ} {ζ : ℂ} (hodd : Odd N) (hζ : IsPrimitiveRoot ζ N) {C θ₀ : ℝ}
    (hb : ∀ t : ℝ, 0 < t → ∀ k n : ℕ, ‖n57c_T ζ t k n‖ ≤ C * θ₀ ^ n) {t : ℝ} (ht : 0 ≤ t)
    (k n : ℕ) : ‖n57c_T ζ t k n‖ ≤ C * θ₀ ^ n := by
  rcases eq_or_lt_of_le ht with h | h
  · subst h
    have hc := ((n74_b_T_cont hodd hζ k n).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    exact le_of_tendsto hc.norm (eventually_nhdsWithin_of_forall fun t ht ↦ hb t ht k n)
  · exact hb t h k n

/-- `Ψ` is continuous on `[0, 1] × {|w| ≤ 1}` and bounded there. -/
lemma n74_b_Psi_cont {N : ℕ} {ζ : ℂ} (hodd : Odd N) (hζ : IsPrimitiveRoot ζ N) (k : ℕ) :
    ∃ CΨ : ℝ, 0 < CΨ ∧
      ContinuousOn (fun p : ℝ × ℂ ↦ n74_b_Psi ζ k p.1 p.2)
        (Set.Icc 0 1 ×ˢ Metric.closedBall 0 1) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ w : ℂ, ‖w‖ ≤ 1 →
        Summable (fun n : ℕ ↦ n57c_T ζ t k n * w ^ n) ∧ ‖n74_b_Psi ζ k t w‖ ≤ CΨ := by
  obtain ⟨C, θ₀, hC, hθ0, hθ1, hb⟩ := n74_b_P166c_bound hodd hζ
  have hgeo : Summable (fun n : ℕ ↦ C * θ₀ ^ n) :=
    (summable_geometric_of_lt_one hθ0.le hθ1).mul_left C
  have hnorm : ∀ t : ℝ, 0 ≤ t → ∀ w : ℂ, ‖w‖ ≤ 1 → ∀ n : ℕ,
      ‖n57c_T ζ t k n * w ^ n‖ ≤ C * θ₀ ^ n := by
    intro t ht w hw n
    rw [norm_mul, norm_pow]
    calc ‖n57c_T ζ t k n‖ * ‖w‖ ^ n ≤ C * θ₀ ^ n * 1 :=
          mul_le_mul (n74_b_T_bound0 hodd hζ hb ht k n) (pow_le_one₀ (norm_nonneg _) hw)
            (by positivity) (by positivity)
      _ = C * θ₀ ^ n := mul_one _
  refine ⟨C * (1 - θ₀)⁻¹, mul_pos hC (inv_pos.2 (by linarith)), ?_, fun t ht w hw ↦ ?_⟩
  · refine continuousOn_tsum (u := fun n ↦ C * θ₀ ^ n) (fun n ↦ ?_) hgeo ?_
    · exact (((n74_b_T_cont hodd hζ k n).comp continuous_fst).mul
        (continuous_snd.pow n)).continuousOn
    · rintro n ⟨t, w⟩ ⟨⟨ht, -⟩, hw⟩
      exact hnorm t ht w (by simpa using hw) n
  · have hs := Summable.of_norm_bounded hgeo (hnorm t ht w hw)
    refine ⟨hs, ?_⟩
    rw [n74_b_Psi]
    refine (tsum_of_norm_bounded hgeo.hasSum (hnorm t ht w hw)).trans (le_of_eq ?_)
    rw [tsum_mul_left, tsum_geometric_of_lt_one hθ0.le hθ1]

lemma n74_b_Psi_zero (ζ : ℂ) (k : ℕ) (w : ℂ) : n74_b_Psi ζ k 0 w = n74_b_Pe ζ k w := by
  unfold n74_b_Psi n74_b_Pe n57c_T
  refine tsum_congr fun n ↦ ?_
  simp only [Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one]
  ring

/-- `G` is continuous at `(x, 0)` within `[0, 1]²`, with the value `Ω_{d,e}(ζ)`. -/
lemma n74_b_G_cont {N : ℕ} {ζ : ℂ} (hodd : Odd N) (hζ : IsPrimitiveRoot ζ N) (d k : ℕ) :
    ContinuousWithinAt (fun p : ℝ × ℝ ↦ n74_b_G N ζ d k p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1)
      (n74_b_x N, 0) ∧ n74_b_G N ζ d k (n74_b_x N) 0 = n74_b_Om N ζ d k := by
  obtain ⟨CΨ, -, hcont, -⟩ := n74_b_Psi_cont hodd hζ k
  have hN := hodd.pos
  have hx0 : 0 < n74_b_x N := Real.exp_pos _
  have hx1 : n74_b_x N ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ n74_b_u1 N := div_nonneg (Real.log_nonneg one_lt_goldenRatio.le) (Nat.cast_nonneg _)
    unfold n74_b_u1 at this ⊢; linarith)
  refine ⟨?_, ?_⟩
  · unfold n74_b_G ContinuousWithinAt
    refine tendsto_finsetSum _ fun c _ ↦ ?_
    refine ContinuousWithinAt.mul (f := fun p : ℝ × ℝ ↦ n74_b_Rc ζ d c p.1 p.2)
      (g := fun p : ℝ × ℝ ↦ n74_b_Psi ζ k p.2 ((p.1 : ℂ) * (ζ * cexp (-p.2)) ^ c)) ?_ ?_
    · unfold n74_b_Rc qPochhammer
      exact (Continuous.continuousWithinAt (by
        exact (by fun_prop : Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ c *
          (ζ * cexp (-p.2)) ^ (c * (c + d) / 2))).mul
          (continuous_finsetProd _ fun i _ ↦ by fun_prop)))
    · have hmap : Set.MapsTo (fun p : ℝ × ℝ ↦ (p.2, (p.1 : ℂ) * (ζ * cexp (-p.2)) ^ c))
          (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (Set.Icc 0 1 ×ˢ Metric.closedBall 0 1) := by
        rintro ⟨y, t⟩ ⟨⟨hy0, hy1⟩, ⟨ht0, ht1⟩⟩
        refine ⟨⟨ht0, ht1⟩, ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hy0, n74_b_norm_q hN hζ]
        exact mul_le_one₀ hy1 (by positivity) (pow_le_one₀ (by positivity)
          (Real.exp_le_one_iff.2 (by linarith)))
      have hin : ((0 : ℝ), ((n74_b_x N : ℝ) : ℂ) * (ζ * cexp (-((0 : ℝ) : ℂ))) ^ c) ∈
          Set.Icc 0 1 ×ˢ Metric.closedBall (0 : ℂ) 1 :=
        hmap (x := (n74_b_x N, 0)) ⟨⟨hx0.le, hx1⟩, ⟨le_rfl, zero_le_one⟩⟩
      exact ContinuousWithinAt.comp
        (f := fun p : ℝ × ℝ ↦ (p.2, (p.1 : ℂ) * (ζ * cexp (-p.2)) ^ c)) (hcont _ hin)
        (Continuous.continuousWithinAt (by fun_prop)) hmap
  · unfold n74_b_G n74_b_Om
    refine sum_congr rfl fun c _ ↦ ?_
    simp only [n74_b_Rc, Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one,
      n74_b_Psi_zero]
    rw [mul_comm ζ (n74_b_x N : ℂ)]

end MockTheta.N74
