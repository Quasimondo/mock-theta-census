module

public import MockTheta.N74AT161
import Mathlib.Tactic

/-!
# v178 Lemma P172 (a), part 1: the signed fifth-order sums `Φ^s(e)`, `s = ±1`

`Φ^s(2k) = Σ_n s^n T_n(2k)` at `q = ζe^{−t}`, `ζ` primitive of even order `N = 2M`. The sign
enters only inside a block, since `s^{Nb+c} = s^c`, so the window argument of Theorem 161
(`n74_a_core`) goes through verbatim with `A_{2k}` replaced by `Σ_{c<N} s^c A_{c,2k}` and
`Λ_{2k}` by `Λ^s_{2k} = Σ_{c<N} s^c ζ^{c²+kc} x_N^{2c+k}/(−ζx_N; ζ)_c`.
-/

@[expose] public section

open Finset Complex QSeries.Analytic Filter Topology

noncomputable section

namespace MockTheta.N75

open MockTheta.N55 MockTheta.N57 MockTheta.N69 MockTheta.N74

/-- `Φ^s(2k) = Σ_n s^n T_n(2k)` at `q = ζe^{−t}`. -/
def n75_j_PhiS (ζ : ℂ) (t : ℝ) (s : ℂ) (k : ℤ) : ℂ := ∑' n : ℕ, s ^ n * n74_a_T ζ t k n

/-- `Λ^s_{2k}(ζ) = Σ_{c<N} s^c ζ^{c²+kc} x_N^{2c+k}/(−ζx_N; ζ)_c`, `k ≥ 0`. -/
def n75_j_LamS (M : ℕ) (ζ : ℂ) (s : ℂ) (k : ℕ) : ℂ :=
  ∑ c ∈ range (2 * M), s ^ c * (ζ ^ (c ^ 2 + k * c) * ((n74_a_x M : ℝ) : ℂ) ^ (2 * c + k) /
    qPochhammer (-(ζ * (n74_a_x M : ℝ))) ζ c)

/-- `A^s_{2k}(y, t) = Σ_{c<N} s^c A_{c,2k}(y, t)`. -/
def n75_j_AS (M : ℕ) (ζ : ℂ) (s : ℂ) (k : ℕ) (p : ℝ × ℝ) : ℂ :=
  ∑ c ∈ range (2 * M), s ^ c * n74_a_Ablk ζ k c p.1 p.2

section Signs

variable {M : ℕ} {ζ : ℂ}

lemma n75_j_norm_spow {s : ℂ} (hs : s = 1 ∨ s = -1) (n : ℕ) : ‖s ^ n‖ = 1 := by
  rcases hs with rfl | rfl <;> simp

lemma n75_j_spow_block {s : ℂ} (hs : s = 1 ∨ s = -1) (b c : ℕ) :
    s ^ (2 * M * b + c) = s ^ c := by
  have h2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [pow_add, show 2 * M * b = 2 * (M * b) by ring, pow_mul, h2, one_pow, one_mul]

lemma n75_j_summable_norm_T {C : ℝ}
    (hC : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ n : ℕ,
      Real.exp (-C) * t * Real.exp (n57c_h (2 * M) (n * t) / t) ≤ ‖n57c_T ζ t 0 n‖ ∧
      ‖n57c_T ζ t 0 n‖ ≤ Real.exp C / t * Real.exp (n74_a_H M / t) *
        Real.exp (-((n * t - n57c_uN (2 * M)) ^ 2 / t)))
    (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (k : ℤ) :
    Summable (fun n : ℕ ↦ ‖n74_a_T ζ t k n‖) :=
  summable_norm_iff.2 (n74_a_summable_T hC hζ hM ht ht1 k)

lemma n75_j_summable_S {C : ℝ}
    (hC : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ n : ℕ,
      Real.exp (-C) * t * Real.exp (n57c_h (2 * M) (n * t) / t) ≤ ‖n57c_T ζ t 0 n‖ ∧
      ‖n57c_T ζ t 0 n‖ ≤ Real.exp C / t * Real.exp (n74_a_H M / t) *
        Real.exp (-((n * t - n57c_uN (2 * M)) ^ 2 / t)))
    (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (k : ℤ)
    {s : ℂ} (hs : s = 1 ∨ s = -1) :
    Summable (fun n : ℕ ↦ s ^ n * n74_a_T ζ t k n) :=
  Summable.of_norm_bounded (n75_j_summable_norm_T hC hζ hM ht ht1 k) fun n ↦ by
    rw [norm_mul, n75_j_norm_spow hs, one_mul]

/-- `A^s_{2k}` is continuous at `(x_N, 0)`, where it takes the value `Λ^s_{2k}(ζ)`. -/
lemma n75_j_AS_cont (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (s : ℂ) (k : ℕ) :
    ContinuousAt (n75_j_AS M ζ s k) (n74_a_x M, 0) ∧
      n75_j_AS M ζ s k (n74_a_x M, 0) = n75_j_LamS M ζ s k := by
  have hden : ∀ c : ℕ, ∏ j ∈ range c, (1 + ((n74_a_x M : ℝ) : ℂ) * (ζ * cexp (-((0 : ℝ) : ℂ))) ^
      (j + 1)) ≠ 0 := by
    intro c
    rw [prod_ne_zero_iff]; intro j _
    refine n74_a_one_add_ne ?_
    rw [Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one, norm_mul, Complex.norm_real,
      norm_pow, hζ.norm'_eq_one (by omega), one_pow, mul_one,
      Real.norm_of_nonneg (n74_a_x_pos M).le]
    exact n74_a_x_lt_one hM
  constructor
  · unfold n75_j_AS
    refine tendsto_finsetSum _ fun c _ ↦ ?_
    unfold n74_a_Ablk
    exact continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) (hden c))
  · unfold n75_j_AS n75_j_LamS
    refine sum_congr rfl fun c _ ↦ ?_
    congr 1
    unfold n74_a_Ablk
    simp only [Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one]
    rw [mul_comm (((n74_a_x M : ℝ) : ℂ) ^ (2 * c + k))]
    congr 1
    unfold qPochhammer
    refine prod_congr rfl fun j _ ↦ ?_
    ring

end Signs

/-! ### The window estimate with a sign -/

section Core

variable {M : ℕ} {ζ : ℂ}

/-- The window estimate of Theorem 161 for `Φ^s(2k)`, `s = ±1`, `k ≥ 0`. -/
theorem n75_j_coreS (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {s : ℂ} (hs : s = 1 ∨ s = -1)
    (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ η : ℝ, 0 < η → ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t < t₁ →
      c * t * Real.exp (n74_a_H M / t) ≤ ‖n74_a_E M ζ t‖ ∧
      ‖n75_j_PhiS ζ t s k - n75_j_LamS M ζ s k * n74_a_E M ζ t‖ ≤ η * ‖n74_a_E M ζ t‖ := by
  have hN : 0 < 2 * M := by omega
  set N : ℝ := ((2 * M : ℕ) : ℝ) with hNdef
  have hNr : 0 < N := Nat.cast_pos.2 hN
  set u := n57c_uN (2 * M) with hudef
  have hu : 0 < u := n57c_uN_pos hN
  obtain ⟨C, hC⟩ := n74_a_bounds hζ hM
  set d := 1 - Real.exp (-(N * (u / 2))) with hddef
  have hexp1 : Real.exp (-(N * (u / 2))) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hd : 0 < d := by rw [hddef]; linarith
  set L := -Real.log d / N with hLdef
  set Ec := n69_c_E (2 * M) + 1 with hEcdef
  have hE0 := n69_c_E_nonneg (N := 2 * M) hN
  have hEc : 0 < Ec := by rw [hEcdef]; linarith
  set H := n74_a_H M with hHdef
  set Λ := n75_j_LamS M ζ s k with hΛdef
  refine ⟨Real.exp (-C - L * N) / 4, by positivity, fun η hη ↦ ?_⟩
  obtain ⟨hcont, hval⟩ := n75_j_AS_cont hζ hM s k
  obtain ⟨δ, hδ, hδA⟩ := Metric.continuousAt_iff.1 hcont (η / 8) (by positivity)
  set θ := min (1 / 4 : ℝ) (η / 8) with hθdef
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ ≤ 1 / 4 := min_le_left _ _
  have hθ2 : θ ≤ η / 8 := min_le_right _ _
  set ε := min (u / 2) (min (δ / 2) (N * d / (16 * Ec))) with hεdef
  have hε0 : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hεu : ε ≤ u / 2 := min_le_left _ _
  have hεδ : ε ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεd : ε ≤ N * d / (16 * Ec) := (min_le_right _ _).trans (min_le_right _ _)
  set tθ := θ * Real.exp (-(2 * C + L * N + 2)) / (2 * (N + ‖Λ‖ + 1)) * (ε ^ 2 / 8) ^ 4 / 24
    with htθdef
  have htθ0 : 0 < tθ := by positivity
  refine ⟨min (min (1 / 2) (ε / (2 * N))) (min (min (u / (2 * N)) (d / (2 * Ec))) (min δ tθ)),
    by positivity, fun t ht htt ↦ ?_⟩
  have ht2 : t < 1 / 2 := htt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ht1 : t ≤ 1 := by linarith
  have htε : t < ε / (2 * N) := htt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have htu : t < u / (2 * N) :=
    htt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have htd : t < d / (2 * Ec) :=
    htt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have htδ : t < δ :=
    htt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have httθ : t < tθ :=
    htt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hNtε : N * t < ε / 2 := by
    rw [lt_div_iff₀ (by positivity)] at htε; linarith
  have hNtu : N * t < u / 2 := by
    rw [lt_div_iff₀ (by positivity)] at htu; linarith
  have hEct : 2 * Ec * t < d := by
    rw [lt_div_iff₀ (by positivity)] at htd; linarith
  -- the blocks
  set Eb : ℕ → ℂ := fun b ↦ n57c_T ζ t 0 (2 * M * b) with hEbdef
  set y : ℕ → ℝ := fun b ↦ n74_a_y M t b with hydef
  have hT0 : ∀ n : ℕ, n74_a_T ζ t 0 n = n57c_T ζ t 0 n := fun n ↦ by
    have := n74_a_T_nat ζ t 0 n; simpa using this
  have hs0 : Summable (fun n : ℕ ↦ n57c_T ζ t 0 n) := by
    have := n74_a_summable_T hC hζ hM ht ht1 0
    simpa only [hT0] using this
  have hsk : Summable (fun n : ℕ ↦ s ^ n * n57c_T ζ t k n) := by
    have := n75_j_summable_S hC hζ hM ht ht1 k hs
    simpa only [n74_a_T_nat] using this
  have hEs : Summable Eb := by
    have hinj : Function.Injective (fun b : ℕ ↦ 2 * M * b) := fun b b' h ↦
      Nat.eq_of_mul_eq_mul_left hN h
    have := hs0.comp_injective hinj
    simpa [Function.comp_def] using this
  have hE : n74_a_E M ζ t = ∑' b, Eb b := by
    unfold n74_a_E; simp only [hT0, hEbdef]
  have hblk : ∀ b, Eb b * n75_j_AS M ζ s k (y b, t) =
      ∑ c ∈ range (2 * M), s ^ (2 * M * b + c) * n57c_T ζ t k (2 * M * b + c) := fun b ↦ by
    simp only [hEbdef, hydef, n75_j_AS, mul_sum]
    refine (sum_congr rfl fun c _ ↦ ?_).symm
    rw [n75_j_spow_block hs, n74_a_T_block hζ t k b c]; ring
  have hPhi : HasSum (fun b ↦ Eb b * n75_j_AS M ζ s k (y b, t)) (n75_j_PhiS ζ t s k) := by
    have h := n74_a_hasSum_blocks hsk hN
    have e : n75_j_PhiS ζ t s k = ∑' n, s ^ n * n57c_T ζ t k n := by
      unfold n75_j_PhiS; simp only [n74_a_T_nat]
    rw [e, funext hblk]
    exact h
  set X : ℕ → ℂ := fun b ↦ Eb b * (n75_j_AS M ζ s k (y b, t) - Λ) with hXdef
  have hX : HasSum X (n75_j_PhiS ζ t s k - Λ * n74_a_E M ζ t) := by
    rw [hE]
    have := hPhi.sub (hEs.hasSum.mul_left Λ)
    convert this using 1
    funext b; simp only [hXdef]; ring
  -- the window
  set W : Finset ℕ := (range (⌊(u + ε) / (N * t)⌋₊ + 1)).filter
    (fun b ↦ |N * b * t - u| ≤ ε) with hWdef
  have hmemW : ∀ b : ℕ, b ∈ W ↔ |N * b * t - u| ≤ ε := by
    intro b
    rw [hWdef, mem_filter, mem_range]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.lt_succ_of_le (Nat.le_floor ?_), h⟩⟩
    rw [le_div_iff₀ (by positivity)]
    have := (abs_le.1 h).2
    linarith
  have hcastb : ∀ b : ℕ, ((2 * M * b : ℕ) : ℝ) * t = N * b * t := fun b ↦ by
    rw [hNdef]; push_cast; ring
  -- the largest term
  obtain ⟨hbs1, hbs2, hlow⟩ := n74_a_largest hC hM ht ht1 hNtu
  simp only [← hNdef, ← hudef] at hbs1 hbs2 hlow
  simp only [← hddef] at hlow
  simp only [← hLdef, ← hHdef] at hlow
  set bs := ⌊u / (N * t)⌋₊ with hbsdef
  have hbsW : bs ∈ W := by
    rw [hmemW, abs_le]; constructor <;> linarith
  -- phases
  set U : ℕ → ℂ := fun b ↦ Eb b / (‖Eb b‖ : ℂ) with hUdef
  have hEb_ne : ∀ b, Eb b ≠ 0 := fun b ↦ n74_a_T_ne hζ hM ht 0 _
  have hstep : ∀ b : ℕ, u / 2 ≤ N * b * t → ‖U (b + 1) - U b‖ ≤ 4 * (Ec * t) / d :=
    fun b hb ↦ n74_a_step hζ hM ht b hb hEct
  have hpair : ∀ b ∈ W, ∀ b' ∈ W, b ≤ b' → ‖U b' - U b‖ ≤ 1 / 2 := by
    intro b hb b' hb' hbb'
    rw [hmemW] at hb hb'
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hbb'
    have hb1 := (abs_le.1 hb).1
    have hstep' : ∀ i < j, ‖U (b + i + 1) - U (b + i)‖ ≤ 4 * (Ec * t) / d := fun i _ ↦ by
      refine hstep (b + i) ?_
      have : N * b * t ≤ N * ((b + i : ℕ) : ℝ) * t := by
        have : (b : ℝ) ≤ ((b + i : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right b i
        gcongr
      linarith
    refine (n74_a_telescope U b j hstep').trans ?_
    have hjN : (j : ℝ) * N * t ≤ 2 * ε := by
      have h2 := (abs_le.1 hb').2
      have e : N * ((b + j : ℕ) : ℝ) * t = N * b * t + j * N * t := by push_cast; ring
      rw [e] at h2
      linarith
    calc (j : ℝ) * (4 * (Ec * t) / d) = ((j : ℝ) * N * t) * (4 * Ec / (N * d)) := by
          field_simp
      _ ≤ (2 * ε) * (4 * Ec / (N * d)) := by gcongr
      _ ≤ (2 * (N * d / (16 * Ec))) * (4 * Ec / (N * d)) := by gcongr
      _ = 1 / 2 := by field_simp; ring
  set v := U bs with hvdef
  have hv : ‖v‖ = 1 := by
    rw [hvdef, hUdef]; simp only
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.2 (hEb_ne bs))]
  have halign : ∀ b ∈ W, Eb b ≠ 0 → ‖Eb b / (‖Eb b‖ : ℂ) - v‖ ≤ 1 / 2 := by
    intro b hb _
    rcases le_total b bs with h | h
    · rw [norm_sub_rev]; exact hpair b hb bs hbsW h
    · exact hpair bs hbsW b hb h
  set Sw := ∑ b ∈ W, ‖Eb b‖ with hSwdef
  have hSw0 : 0 ≤ Sw := sum_nonneg fun b _ ↦ norm_nonneg _
  have hEw : Sw / 2 ≤ ‖∑ b ∈ W, Eb b‖ := n74_a_aligned_sum W Eb hv halign
  have hSw : ‖Eb bs‖ ≤ Sw := single_le_sum (fun b _ ↦ norm_nonneg (Eb b)) hbsW
  -- inside the window
  have hin : ‖∑ b ∈ W, X b‖ ≤ η / 8 * Sw := by
    rw [hSwdef, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun b hb ↦ ?_)
    rw [hXdef]; simp only
    rw [norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hd' : dist (y b, t) (n74_a_x M, 0) < δ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos ht]
      refine ⟨?_, htδ⟩
      have h1 := n74_a_abs_exp_sub (a := N * b * t) (b := u) (by positivity) hu.le
      rw [hmemW] at hb
      have : y b = Real.exp (-(N * b * t)) := by
        rw [hydef]; simp only [n74_a_y]; rw [hcastb]
      rw [this, n74_a_x, ← hudef]
      linarith
    have := hδA hd'
    rw [hval, dist_eq_norm] at this
    exact this.le
  -- the tail
  set K := Real.exp C / t * Real.exp (H / t) * Real.exp (-((ε / 2) ^ 2 / (2 * t))) *
    Real.exp 1 with hKdef
  have hK0 : 0 ≤ K := by positivity
  set G : ℕ → ℝ := fun n ↦ K * Real.exp (-(2 * |n * t - u|)) with hGdef
  have hG0 : ∀ n, 0 ≤ G n := fun n ↦ by positivity
  have hGs : Summable G := (n74_a_abs_summable two_pos ht u).mul_left K
  have hGsum : ∑' n, G n ≤ K * (2 * Real.exp 1 / t) := by
    rw [hGdef, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (n74_a_abs_sum ht ht2.le u) hK0
  have hGle : ∀ n : ℕ, ε / 2 ≤ |n * t - u| → ‖n57c_T ζ t 0 n‖ ≤ G n := fun n hn ↦
    n74_a_T_tail hC ht ht2.le (by positivity) hn
  have hTk : ∀ n : ℕ, ‖n57c_T ζ t k n‖ ≤ ‖n57c_T ζ t 0 n‖ := fun n ↦ by
    rw [← n74_a_T_nat, n74_a_norm_T hζ hM]
    have h1 : Real.exp (-(((k : ℤ) : ℝ) * (n : ℝ) * t)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; push_cast
      have : (0 : ℝ) ≤ k * n * t := by positivity
      linarith
    calc ‖n57c_T ζ t 0 n‖ * Real.exp (-(((k : ℤ) : ℝ) * (n : ℝ) * t))
        ≤ ‖n57c_T ζ t 0 n‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = _ := mul_one _
  have hout : ∀ b : ℕ, b ∉ W → ∀ c < 2 * M, ε / 2 ≤ |((2 * M * b + c : ℕ) : ℝ) * t - u| := by
    intro b hb c hc
    rw [hmemW, not_le] at hb
    have hc' : (c : ℝ) * t ≤ N * t := by
      have : (c : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hc.le
      exact mul_le_mul_of_nonneg_right this ht.le
    have hc0 : 0 ≤ (c : ℝ) * t := by positivity
    have e : ((2 * M * b + c : ℕ) : ℝ) * t - u = (N * b * t - u) + c * t := by
      rw [hNdef]; push_cast; ring
    rw [e]
    rcases lt_abs.1 hb with h | h
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
  have hEG : ∀ b : ℕ, b ∉ W → ‖Eb b‖ ≤ G (2 * M * b) := fun b hb ↦ by
    have := hGle (2 * M * b) (by simpa using hout b hb 0 hN)
    simpa [hEbdef] using this
  have hXZ : ∀ b : ℕ, b ∉ W →
      ‖X b‖ ≤ ∑ c ∈ range (2 * M), G (2 * M * b + c) + ‖Λ‖ * G (2 * M * b) := by
    intro b hb
    have e : X b = ∑ c ∈ range (2 * M), s ^ (2 * M * b + c) * n57c_T ζ t k (2 * M * b + c) -
        Λ * Eb b := by
      rw [← hblk]; simp only [hXdef]; ring
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (sum_le_sum fun c hc ↦ ?_)
      rw [norm_mul, n75_j_norm_spow hs, one_mul]
      exact (hTk _).trans (hGle _ (hout b hb c (mem_range.1 hc)))
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hEG b hb) (norm_nonneg _)
  obtain ⟨htailX, htailE⟩ := n74_a_tail_blocks hN W X Eb G ‖Λ‖ (norm_nonneg _) hG0 hGs
    hXZ hEG
  have hsplitX : n75_j_PhiS ζ t s k - Λ * n74_a_E M ζ t =
      ∑ b ∈ W, X b + ∑' b : ↑((W : Set ℕ)ᶜ), X b := by
    rw [← hX.tsum_eq, hX.summable.sum_add_tsum_compl]
  have hsplitE : n74_a_E M ζ t = ∑ b ∈ W, Eb b + ∑' b : ↑((W : Set ℕ)ᶜ), Eb b := by
    rw [hE, hEs.sum_add_tsum_compl]
  -- the tail is small
  have hsmall : (N + ‖Λ‖ + 1) * ∑' n, G n ≤ θ * Sw := by
    have h1 := n74_a_tail_small (C := C) (L := L) (H := H) (Λn := ‖Λ‖) hNr (norm_nonneg _) hθ0
      hε0 ht httθ
    have hlow' := hlow.trans hSw
    calc (N + ‖Λ‖ + 1) * ∑' n, G n ≤ (N + ‖Λ‖ + 1) * (K * (2 * Real.exp 1 / t)) :=
          mul_le_mul_of_nonneg_left hGsum (by positivity)
      _ ≤ θ * (Real.exp (-C - L * N) * t * Real.exp (H / t)) := by rw [hKdef]; exact h1
      _ ≤ θ * Sw := mul_le_mul_of_nonneg_left hlow' hθ0.le
  have heN : ‖∑ b ∈ W, Eb b‖ - ‖∑' b : ↑((W : Set ℕ)ᶜ), Eb b‖ ≤ ‖n74_a_E M ζ t‖ := by
    rw [hsplitE]
    have := norm_sub_norm_le (∑ b ∈ W, Eb b) (-∑' b : ↑((W : Set ℕ)ᶜ), Eb b)
    rw [sub_neg_eq_add, norm_neg] at this
    exact this
  have hpN : ‖n75_j_PhiS ζ t s k - Λ * n74_a_E M ζ t‖ ≤
      ‖∑ b ∈ W, X b‖ + ‖∑' b : ↑((W : Set ℕ)ᶜ), X b‖ := by
    rw [hsplitX]; exact norm_add_le _ _
  obtain ⟨hfin1, hfin2⟩ := n74_a_final hSw0 (tsum_nonneg hG0) hNr.le (norm_nonneg Λ) hη hEw
    htailE heN hin htailX hpN hsmall hθ1 hθ2
  refine ⟨?_, hfin2⟩
  calc Real.exp (-C - L * N) / 4 * t * Real.exp (H / t)
      = (Real.exp (-C - L * N) * t * Real.exp (H / t)) / 4 := by ring
    _ ≤ Sw / 4 := by linarith [hlow.trans hSw]
    _ ≤ _ := hfin1


end Core

end MockTheta.N75
