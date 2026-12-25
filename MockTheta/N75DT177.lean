module

public import MockTheta.N75DT175b
import Mathlib.Tactic

/-!
# v176 Theorem 177: the functions with `(−q)_m`, `1/(−q)_n` and a sign tend to `2/3`

With `q = e^{−t}`, `γ_n = s^n·q^{(cn²+en)/2}/(−q)_n` (`n75_d_gam`) and `I_n` the alternating
sum over `m` of Theorem 175 (`n75_d_I`), `f = Σ_n γ_n·I_n` (`n75_d_f177`). If
`log²2·c/(2(ac − b²)) < π²/(2a + 1)`, then `f(e^{−t}) → (1/3)·1/(1 − s/2)` (`n75_d_thm177`).

Proof as in the text: `I_n = L_n + T_n` (Theorem 175). The part `Σ γ_n T_n` is at most
`(C/t²)·e^{−δ/t}` with `δ = π²/(2a + 1) − log²2·c/(2(ac − b²))`, by `B(u) ≤ u·log 2` and the
maximum of a concave quadratic. In `Σ γ_n L_n` the terms are at most `C·ϑ^n` uniformly in
`t ≤ 1` (`n75_d_gam_dom`), and `γ_n → (s/2)^n`, `L_n → 1/3` (dominated convergence).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open MockTheta.N57 MockTheta.N60

/-- `(−q)_n = ∏_{j=1}^{n} (1 + e^{−tj})` at `q = e^{−t}`. -/
def n75_d_poch (t : ℝ) (n : ℕ) : ℝ := ∏ j ∈ Finset.range n, (1 + Real.exp (-(t * (j + 1))))

/-- `γ_n = s^n·q^{(cn²+en)/2}/(−q)_n` at `q = e^{−t}`. -/
def n75_d_gam (c e s t : ℝ) (n : ℕ) : ℝ :=
  s ^ n * Real.exp (-(t * (c * n ^ 2 + e * n) / 2)) / n75_d_poch t n

/-- `f(e^{−t}) = Σ_n γ_n·I_n = Σ_n s^n q^{(cn²+en)/2}/(−q)_n·Σ_m (−1)^m q^{(am²+dm)/2+bmn}(−q)_m`
(the double sum of the text, summed over `m` first). -/
def n75_d_f177 (a b c d e s t : ℝ) : ℂ := ∑' n : ℕ, (n75_d_gam c e s t n : ℂ) * n75_d_I a b d t n

lemma n75_d_poch_pos (t : ℝ) (n : ℕ) : 0 < n75_d_poch t n :=
  Finset.prod_pos fun _ _ ↦ by positivity

lemma n75_d_pow_le_poch {t x : ℝ} {n : ℕ} (hx : 0 ≤ x)
    (h : ∀ j : ℕ, j < n → x ≤ 1 + Real.exp (-(t * (j + 1)))) : x ^ n ≤ n75_d_poch t n := by
  have := Finset.prod_le_prod₀ (s := Finset.range n) (f := fun _ ↦ x) (fun _ _ ↦ hx)
    (fun j hj ↦ h j (Finset.mem_range.1 hj))
  simpa [n75_d_poch] using this

lemma n75_d_one_le_poch (t : ℝ) (n : ℕ) : 1 ≤ n75_d_poch t n := by
  simpa using n75_d_pow_le_poch (t := t) (n := n) zero_le_one
    (fun j _ ↦ by linarith [Real.exp_pos (-(t * (j + 1)))])

lemma n75_d_abs_gam_le {c e s : ℝ} (hs : |s| ≤ 1) (t : ℝ) (n : ℕ) :
    |n75_d_gam c e s t n| ≤ Real.exp (-(t * (c * n ^ 2 + e * n) / 2)) / n75_d_poch t n := by
  have hP := n75_d_poch_pos t n
  rw [n75_d_gam, abs_div, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _), abs_of_pos hP]
  gcongr
  exact mul_le_of_le_one_left (Real.exp_pos _).le (pow_le_one₀ (abs_nonneg s) hs)

/-- The domination: `|γ_n|·e^{Knt} ≤ C·ϑ^n` for `0 < t ≤ 1`. -/
lemma n75_d_gam_dom {c e s : ℝ} (hc : 0 < c) (hs : |s| ≤ 1) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C ϑ : ℝ, 0 < C ∧ 0 ≤ ϑ ∧ ϑ < 1 ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ n : ℕ,
      |n75_d_gam c e s t n| * Real.exp (K * (n * t)) ≤ C * ϑ ^ n := by
  set K' := K + |e| / 2 with hK'
  have hK'0 : 0 ≤ K' := by positivity
  set T := max 1 (4 * K' / c) with hT
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT2 : 4 * K' / c ≤ T := le_max_right _ _
  set ϑ₁ := 1 / (1 + Real.exp (-T)) with hϑ₁
  set ϑ₂ := Real.exp (-(T * c / 4)) with hϑ₂
  have hϑ₁0 : 0 ≤ ϑ₁ := by positivity
  have hϑ₁1 : ϑ₁ < 1 := by
    rw [hϑ₁, div_lt_one (by positivity)]; linarith [Real.exp_pos (-T)]
  have hϑ₂1 : ϑ₂ < 1 := Real.exp_lt_one_iff.2 (by
    have := mul_pos (by linarith : (0 : ℝ) < T) hc; linarith)
  refine ⟨Real.exp (K' * T), max ϑ₁ ϑ₂, Real.exp_pos _, le_max_of_le_left hϑ₁0,
    max_lt hϑ₁1 hϑ₂1, fun t ht ht1 n ↦ ?_⟩
  have hP := n75_d_poch_pos t n
  have hnt : 0 ≤ (n : ℝ) * t := by positivity
  have key : |n75_d_gam c e s t n| * Real.exp (K * (n * t)) ≤
      Real.exp (-(t * c * n ^ 2 / 2) + K' * (n * t)) / n75_d_poch t n := by
    calc _ ≤ Real.exp (-(t * (c * n ^ 2 + e * n) / 2)) / n75_d_poch t n *
          Real.exp (K * (n * t)) := by gcongr; exact n75_d_abs_gam_le hs t n
      _ = Real.exp (-(t * (c * n ^ 2 + e * n) / 2) + K * (n * t)) / n75_d_poch t n := by
          rw [Real.exp_add]; ring
      _ ≤ _ := by
          refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) hP.le
          have h1 : 0 ≤ |e| + e := by linarith [neg_abs_le e]
          rw [hK']
          nlinarith [mul_nonneg h1 hnt]
  have hC1 : 1 ≤ Real.exp (K' * T) := Real.one_le_exp (by positivity)
  refine key.trans ?_
  rcases le_or_gt ((n : ℝ) * t) T with h | h
  · have hp : (1 + Real.exp (-T)) ^ n ≤ n75_d_poch t n := by
      refine n75_d_pow_le_poch (by positivity) fun j hj ↦ ?_
      have : t * (j + 1) ≤ T := by
        have : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
        nlinarith
      linarith [Real.exp_le_exp.2 (neg_le_neg this)]
    have he : Real.exp (-(t * c * n ^ 2 / 2) + K' * (n * t)) ≤ Real.exp (K' * T) := by
      refine Real.exp_le_exp.2 ?_
      have : 0 ≤ t * c * n ^ 2 / 2 := by positivity
      nlinarith
    calc _ ≤ Real.exp (K' * T) / (1 + Real.exp (-T)) ^ n := by
          gcongr
      _ = Real.exp (K' * T) * ϑ₁ ^ n := by rw [hϑ₁, one_div_pow]; ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · have hn : T < n := by nlinarith
    have hcn : 4 * K' ≤ c * n := by
      rw [div_le_iff₀ hc] at hT2; nlinarith
    have hex : -(t * c * n ^ 2 / 2) + K' * (n * t) ≤ -(T * c / 4) * n := by
      have h1 : -(t * c * n ^ 2 / 2) + K' * (n * t) ≤ -((n * t) * (c * n / 4)) := by
        nlinarith
      have h2 : T * (c * n / 4) ≤ (n * t) * (c * n / 4) :=
        mul_le_mul_of_nonneg_right h.le (by positivity)
      nlinarith
    calc _ ≤ Real.exp (-(t * c * n ^ 2 / 2) + K' * (n * t)) / 1 := by
          gcongr; exact n75_d_one_le_poch t n
      _ ≤ ϑ₂ ^ n := by
          rw [div_one, hϑ₂, ← Real.exp_nat_mul]
          exact Real.exp_le_exp.2 (by linarith)
      _ ≤ Real.exp (K' * T) * max ϑ₁ ϑ₂ ^ n := by
          calc ϑ₂ ^ n ≤ max ϑ₁ ϑ₂ ^ n :=
                pow_le_pow_left₀ (Real.exp_pos _).le (le_max_right _ _) n
            _ ≤ _ := le_mul_of_one_le_left (by positivity) hC1

/-- `M(v) − cv²/2 ≤ log²2/(2a) − (b·log 2/a)·v − ((ac − b²)/(2a))·v²` (by `B(u) ≤ u·log 2`). -/
lemma n75_d_M_sub_le {a b : ℝ} (c : ℝ) (ha : 0 < a) {v : ℝ} :
    n75_d_M a b v - c * v ^ 2 / 2 ≤ Real.log 2 ^ 2 / (2 * a) - b * Real.log 2 / a * v -
      (a * c - b ^ 2) / (2 * a) * v ^ 2 := by
  have : Nonempty (Ici (0 : ℝ)) := ⟨⟨0, le_rfl⟩⟩
  have hM : n75_d_M a b v ≤ (Real.log 2 - b * v) ^ 2 / (2 * a) := by
    refine ciSup_le fun u ↦ ?_
    have hB := n75_d_B_le u.2
    rw [n75_d_G, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (a * u - (Real.log 2 - b * v))]
  have e : (Real.log 2 - b * v) ^ 2 / (2 * a) - c * v ^ 2 / 2 = Real.log 2 ^ 2 / (2 * a) -
      b * Real.log 2 / a * v - (a * c - b ^ 2) / (2 * a) * v ^ 2 := by
    field_simp; ring
  linarith

/-- The part `Σ γ_n T_n`: pointwise bound. -/
lemma n75_d_T177_pt (a b c d e s : ℝ) (ha : 1 ≤ a) (hD : 0 < a * c - b ^ 2) (hs : |s| ≤ 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ n : ℕ,
      ‖(n75_d_gam c e s t n : ℂ) * (n75_d_I a b d t n - n75_d_L a b d t n)‖ ≤
        A / t * Real.exp (-((π ^ 2 / (2 * a + 1) -
          Real.log 2 ^ 2 * c / (2 * (a * c - b ^ 2))) / t)) * Real.exp (-t) ^ n := by
  obtain ⟨C, C₁, hC, hC₁, hT0, -⟩ := n75_d_thm175 a b d ha
  have hT := fun t ht ht1 n ↦ (hT0 t ht ht1 n).2.2
  have ha0 : 0 < a := by linarith
  set l := Real.log 2 with hl
  set D := a * c - b ^ 2 with hDdef
  set Q := l ^ 2 * c / (2 * D) with hQ
  set P := π ^ 2 / (2 * a + 1) with hP
  set K := C₁ + |e| / 2 with hK
  set α := D / (2 * a) with hα
  have hα0 : 0 < α := by positivity
  set β := K + 1 - b * l / a with hβ
  set K₂ := β ^ 2 / (4 * α) + l ^ 2 / (2 * a) - Q with hK₂
  refine ⟨C * Real.exp K₂, by positivity, fun t ht ht1 n ↦ ?_⟩
  set v : ℝ := n * t with hv
  have hv0 : 0 ≤ v := by positivity
  set R := l ^ 2 / (2 * a) - b * l / a * v - α * v ^ 2 with hR
  have hMR : n75_d_M a b v - c * v ^ 2 / 2 ≤ R := n75_d_M_sub_le c ha0
  have hRQ : R - Q ≤ 0 := by
    have e : Q - R = (l * b + D * v) ^ 2 / (2 * a * D) := by
      rw [hQ, hR, hα]; field_simp; ring
    have : 0 ≤ Q - R := by rw [e]; positivity
    linarith
  have hRQt : (R - Q) / t ≤ R - Q := by
    rw [div_le_iff₀ ht]; nlinarith
  have hquad : K * v + (R - Q) ≤ K₂ - v := by
    have e : K₂ - v - (K * v + (R - Q)) = (2 * α * v - β) ^ 2 / (4 * α) := by
      rw [hK₂, hR, hβ]; field_simp; ring
    have : 0 ≤ (2 * α * v - β) ^ 2 / (4 * α) := by positivity
    linarith
  have hgam := n75_d_abs_gam_le (c := c) (e := e) hs t n
  have hP1 := n75_d_one_le_poch t n
  have hgam1 : |n75_d_gam c e s t n| ≤ Real.exp (-(t * (c * n ^ 2 + e * n) / 2)) :=
    hgam.trans (div_le_self (Real.exp_pos _).le hP1)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hTn := hT t ht ht1 n
  -- the exponents
  have hexp : -(t * (c * n ^ 2 + e * n) / 2) + C₁ * v + (n75_d_M a b v - P) / t ≤
      -((P - Q) / t) + K₂ + -t * n := by
    have h1 : t * (c * n ^ 2) / 2 = c * v ^ 2 / 2 / t := by rw [hv]; field_simp
    have h2 : -(t * e * n / 2) ≤ |e| / 2 * v := by
      have : 0 ≤ |e| + e := by linarith [neg_abs_le e]
      rw [hv]; nlinarith [mul_nonneg this (by positivity : (0 : ℝ) ≤ n * t)]
    have h3 : (n75_d_M a b v - P) / t =
        (n75_d_M a b v - c * v ^ 2 / 2 - R) / t + c * v ^ 2 / 2 / t + (R - Q) / t -
          (P - Q) / t := by
      field_simp; ring
    have h4 : (n75_d_M a b v - c * v ^ 2 / 2 - R) / t ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) ht.le
    have h5 : -(t * (c * n ^ 2 + e * n) / 2) = -(t * (c * n ^ 2) / 2) - t * e * n / 2 := by ring
    rw [h3, h5, h1]
    have : -t * n = -v := by rw [hv]; ring
    rw [this]
    have hKv : K * v = C₁ * v + |e| / 2 * v := by rw [hK]; ring
    linarith
  calc |n75_d_gam c e s t n| * ‖n75_d_I a b d t n - n75_d_L a b d t n‖ ≤
      Real.exp (-(t * (c * n ^ 2 + e * n) / 2)) *
        (C / t * Real.exp (C₁ * v) * Real.exp ((n75_d_M a b v - P) / t)) :=
        mul_le_mul hgam1 hTn (norm_nonneg _) (Real.exp_pos _).le
    _ = C / t * Real.exp (-(t * (c * n ^ 2 + e * n) / 2) + C₁ * v +
          (n75_d_M a b v - P) / t) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ C / t * Real.exp (-((P - Q) / t) + K₂ + -t * n) := by gcongr
    _ = _ := by
        rw [Real.exp_add, Real.exp_add, ← Real.exp_nat_mul]
        rw [show (n : ℝ) * -t = -t * n by ring]
        ring

lemma n75_d_one_sub_exp_ge {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) : t / 2 ≤ 1 - Real.exp (-t) := by
  have h1 : Real.exp (-t) * (1 + t) ≤ 1 := by
    calc Real.exp (-t) * (1 + t) ≤ Real.exp (-t) * Real.exp t := by
          gcongr; linarith [Real.add_one_le_exp t]
      _ = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-t)]

/-- `Σ γ_n T_n`: summable, and at most `(2A/t²)·e^{−δ/t}`, which tends to `0`. -/
lemma n75_d_T177 (a b c d e s : ℝ) (ha : 1 ≤ a) (hD : 0 < a * c - b ^ 2) (hs : |s| ≤ 1)
    (hyp : Real.log 2 ^ 2 * c / (2 * (a * c - b ^ 2)) < π ^ 2 / (2 * a + 1)) :
    (∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (fun n : ℕ ↦ (n75_d_gam c e s t n : ℂ) * (n75_d_I a b d t n - n75_d_L a b d t n)))
    ∧ Tendsto (fun t ↦ ∑' n : ℕ, (n75_d_gam c e s t n : ℂ) *
        (n75_d_I a b d t n - n75_d_L a b d t n)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨A, hA, hpt⟩ := n75_d_T177_pt a b c d e s ha hD hs
  set δ := π ^ 2 / (2 * a + 1) - Real.log 2 ^ 2 * c / (2 * (a * c - b ^ 2)) with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hgeo : ∀ t : ℝ, 0 < t → Summable (fun n : ℕ ↦ Real.exp (-t) ^ n) := fun t ht ↦
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith))
  have hsum : ∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (fun n : ℕ ↦ (n75_d_gam c e s t n : ℂ) * (n75_d_I a b d t n - n75_d_L a b d t n)) :=
    fun t ht ht1 ↦ Summable.of_norm_bounded ((hgeo t ht).mul_left _) (hpt t ht ht1)
  refine ⟨hsum, ?_⟩
  -- the bound `(2A/t²)·e^{−δ/t}`
  have hbd : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖∑' n : ℕ, (n75_d_gam c e s t n : ℂ) *
      (n75_d_I a b d t n - n75_d_L a b d t n)‖ ≤
        2 * A / δ ^ 2 * ((δ / t) ^ 2 * Real.exp (-(δ / t))) := by
    intro t ht ht1
    refine (norm_tsum_le_tsum_norm (Summable.of_norm_bounded
      ((hgeo t ht).mul_left _) (hpt t ht ht1)).norm).trans ?_
    refine (Summable.tsum_le_tsum (hpt t ht ht1) (Summable.of_norm_bounded
      ((hgeo t ht).mul_left _) (hpt t ht ht1)).norm ((hgeo t ht).mul_left _)).trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (by linarith))]
    have hge := n75_d_one_sub_exp_ge ht ht1
    have hpos : 0 < 1 - Real.exp (-t) := by linarith
    calc A / t * Real.exp (-(δ / t)) * (1 - Real.exp (-t))⁻¹ ≤
        A / t * Real.exp (-(δ / t)) * (2 / t) := by
          gcongr
          rw [inv_le_comm₀ hpos (by positivity), inv_div]; exact hge
      _ = _ := by field_simp
  have hlim : Tendsto (fun t : ℝ ↦ 2 * A / δ ^ 2 * ((δ / t) ^ 2 * Real.exp (-(δ / t))))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ δ / t) (𝓝[>] 0) atTop := by
      simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hδ0
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp h1).const_mul
      (2 * A / δ ^ 2)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with t ht
  exact hbd t ht.1 ht.2.le

/-- `γ_n(t) → (s/2)^n` as `t → 0⁺`. -/
lemma n75_d_gam_tendsto (c e s : ℝ) (n : ℕ) :
    Tendsto (fun t ↦ n75_d_gam c e s t n) (𝓝[>] 0) (𝓝 ((s / 2) ^ n)) := by
  have hc : Continuous (fun t ↦ n75_d_gam c e s t n) := by
    unfold n75_d_gam n75_d_poch
    refine Continuous.div (by fun_prop) (continuous_finsetProd _ fun j _ ↦ by fun_prop)
      fun t ↦ (n75_d_poch_pos t n).ne'
  have h0 : n75_d_gam c e s 0 n = (s / 2) ^ n := by
    simp only [n75_d_gam, n75_d_poch, zero_mul, neg_zero, zero_div, Real.exp_zero]
    norm_num [div_pow]
  rw [← h0]
  exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- `L_n(t) → 1/3` as `t → 0⁺`, for fixed `n`. -/
lemma n75_d_L_tendsto (a b d : ℝ) (ha : 1 ≤ a) (n : ℕ) :
    Tendsto (fun t ↦ n75_d_L a b d t n) (𝓝[>] 0) (𝓝 (1 / 3)) := by
  set r : ℝ → ℂ := fun t ↦ 1 / (1 + 2 * (Real.exp (-(b * (n * t))) : ℂ)) with hr
  have hr0 : Tendsto r (𝓝[>] 0) (𝓝 (1 / 3)) := by
    have hc : ContinuousAt r 0 := by
      refine ContinuousAt.div continuousAt_const (by fun_prop) ?_
      simp only [mul_zero, neg_zero, Real.exp_zero, ofReal_one]; norm_num
    have e : r 0 = 1 / 3 := by
      simp only [hr, mul_zero, neg_zero, Real.exp_zero, ofReal_one]; norm_num
    rw [← e]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hd : Tendsto (fun t ↦ n75_d_L a b d t n - r t) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨t₁, ht₁, h⟩ := n75_d_L_unif b d ha 1 zero_le_one
      (ε / 2) (by positivity)
    refine ⟨min t₁ (1 / (n + 1)), lt_min ht₁ (by positivity), fun t ht hdt ↦ ?_⟩
    have ht0 : 0 < t := ht
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0] at hdt
    have hnt : (n : ℝ) * t ≤ 1 := by
      have : t ≤ 1 / (n + 1) := (hdt.trans_le (min_le_right _ _)).le
      rw [le_div_iff₀ (by positivity)] at this; nlinarith
    rw [dist_zero_right]
    exact (h t ht0 (hdt.trans_le (min_le_left _ _)).le n hnt).trans_lt (by linarith)
  simpa using hd.add hr0

/-- **Theorem 177** of v176: if `log²2·c/(2(ac − b²)) < π²/(2a + 1)`, then
`f(e^{−t}) → (1/3)·1/(1 − s₂/2)`, i.e. `2/3` for `s₂ = +1`.

Scope: `q = e^{−t}`, real `a ≥ 1`, `b, c, d, e` with `ac − b² > 0`, a real sign `|s₂| ≤ 1`;
`f = Σ_n γ_n·I_n` (`n75_d_f177`) with `γ_n = s₂^n q^{(cn²+en)/2}/(−q)_n` and
`I_n = Σ_m (−1)^m q^{(am²+dm)/2+bmn}(−q)_m` (Theorem 175). Hypotheses that differ: the double sum
is summed over `m` first (the text's `f = Σ_n γ_n I_n`), `s₂` may be any real with `|s₂| ≤ 1`.
Not formalised: nothing.
[formalises: v176 Theorem 177] -/
theorem n75_d_thm177 (a b c d e s : ℝ) (ha : 1 ≤ a) (hD : 0 < a * c - b ^ 2) (hs : |s| ≤ 1)
    (hyp : Real.log 2 ^ 2 * c / (2 * (a * c - b ^ 2)) < π ^ 2 / (2 * a + 1)) :
    (∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (fun n : ℕ ↦ (n75_d_gam c e s t n : ℂ) * n75_d_I a b d t n)) ∧
    Tendsto (fun t ↦ n75_d_f177 a b c d e s t) (𝓝[>] 0) (𝓝 ((1 / 3) * (1 / (1 - s / 2)))) := by
  have ha0 : 0 < a := by linarith
  have hc : 0 < c := by nlinarith [sq_nonneg b]
  obtain ⟨hTs, hTl⟩ := n75_d_T177 a b c d e s ha hD hs hyp
  obtain ⟨CL, hCL, hL⟩ := n75_d_L_bound b d ha
  obtain ⟨C, ϑ, hC, hϑ0, hϑ1, hdom⟩ := n75_d_gam_dom (c := c) (e := e) hc hs
    (K := |b| / 2) (by positivity)
  -- the bound for `γ_n L_n`
  have hbd : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ n : ℕ,
      ‖(n75_d_gam c e s t n : ℂ) * n75_d_L a b d t n‖ ≤ CL * C * ϑ ^ n := by
    intro t ht ht1 n
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := hL t ht ht1 n
    have h2 : Real.exp (b * (n * t) / 2) ≤ Real.exp (|b| / 2 * (n * t)) := by
      refine Real.exp_le_exp.2 ?_
      have : 0 ≤ (n : ℝ) * t := by positivity
      nlinarith [le_abs_self b]
    calc |n75_d_gam c e s t n| * ‖n75_d_L a b d t n‖ ≤
        |n75_d_gam c e s t n| * (CL * Real.exp (|b| / 2 * (n * t))) := by
          gcongr; exact h1.trans (by gcongr)
      _ = CL * (|n75_d_gam c e s t n| * Real.exp (|b| / 2 * (n * t))) := by ring
      _ ≤ CL * (C * ϑ ^ n) := mul_le_mul_of_nonneg_left (hdom t ht ht1 n) hCL.le
      _ = _ := by ring
  have hgeo : Summable (fun n : ℕ ↦ CL * C * ϑ ^ n) :=
    (summable_geometric_of_lt_one hϑ0 hϑ1).mul_left _
  have hLs : ∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (fun n : ℕ ↦ (n75_d_gam c e s t n : ℂ) * n75_d_L a b d t n) :=
    fun t ht ht1 ↦ Summable.of_norm_bounded hgeo (hbd t ht ht1)
  have hsplit : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ n : ℕ,
      (n75_d_gam c e s t n : ℂ) * n75_d_I a b d t n = (n75_d_gam c e s t n : ℂ) *
        n75_d_L a b d t n + (n75_d_gam c e s t n : ℂ) * (n75_d_I a b d t n - n75_d_L a b d t n) :=
    fun _ _ _ _ ↦ by ring
  refine ⟨fun t ht ht1 ↦ by
    simpa only [← hsplit t ht ht1] using (hLs t ht ht1).add (hTs t ht ht1), ?_⟩
  -- the limit of `Σ γ_n L_n`
  have hmain : Tendsto (fun t ↦ ∑' n : ℕ, (n75_d_gam c e s t n : ℂ) * n75_d_L a b d t n)
      (𝓝[>] 0) (𝓝 (∑' n : ℕ, ((s / 2 : ℝ) : ℂ) ^ n * (1 / 3))) := by
    refine tendsto_tsum_of_dominated_convergence hgeo (fun n ↦ ?_) ?_
    · have h1 := (continuous_ofReal.tendsto _).comp (n75_d_gam_tendsto c e s n)
      have h2 := n75_d_L_tendsto a b d ha n
      simpa [Function.comp_def] using h1.mul h2
    · filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with t ht
      exact hbd t ht.1 ht.2.le
  have hgeo2 : ∑' n : ℕ, ((s / 2 : ℝ) : ℂ) ^ n * (1 / 3) = (1 / 3) * (1 / (1 - s / 2)) := by
    have hn : ‖((s / 2 : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]; linarith
    rw [tsum_mul_right, tsum_geometric_of_norm_lt_one hn]
    push_cast; ring
  rw [hgeo2] at hmain
  have hfe : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (∑' n : ℕ, (n75_d_gam c e s t n : ℂ) * n75_d_L a b d t n) +
        (∑' n : ℕ, (n75_d_gam c e s t n : ℂ) * (n75_d_I a b d t n - n75_d_L a b d t n)) =
      n75_d_f177 a b c d e s t := by
    filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with t ht
    rw [n75_d_f177, ← (hLs t ht.1 ht.2.le).tsum_add (hTs t ht.1 ht.2.le)]
    exact tsum_congr fun n ↦ (hsplit t ht.1 ht.2.le n).symm
  simpa using (hmain.add hTl).congr' hfe

end MockTheta.N75
