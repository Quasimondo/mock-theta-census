module

public import QSeries.Analytic.QDifferenceVanish
public import Mathlib.Analysis.Complex.TaylorSeries
public import QSeries.Analytic.LaurentUnique
import Mathlib.Tactic

/-!
# v88 Lemma P60: no solution without poles

Let `0 < |Q| < 1`, `−E ∉ Q^ℤ`, `γ ∈ ℂ`. If `u` is holomorphic on `ℂ ∖ {0}` and
`u(z) − (z/Q)·u(z/Q) − E·(z/Q²)·u(z/Q²) = γ`, then `γ = 0` and `u = 0`.

Proof here: inwards the equation reads `u(Q²w) = Qw·u(Qw) + Ew·u(w) + γ`, so `u` is bounded near
`0` (`n55e_P60_in_bdd`) and extends to an entire function. Its Taylor coefficients satisfy
`c₀ = γ`, `cₙ = Q^{−n}(1 + E·Q^{−n})·cₙ₋₁` (the recursion of the text with `c₋₁ = 0`), and the
factors have modulus `≥ 1` for large `n`, so `cₙ → 0` forces `γ = 0` and then `u = 0`.
-/

@[expose] public section

noncomputable section

namespace MockTheta.N55

open Filter Topology Set Function QSeries.Analytic

/-- Inwards: a solution of the inhomogeneous equation is bounded near `0`. -/
theorem n55e_P60_in_bdd {Q E γ : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) {u : ℂ → ℂ}
    (hu : ContinuousOn u {0}ᶜ)
    (hfe : ∀ w : ℂ, w ≠ 0 → u (Q ^ 2 * w) = Q * w * u (Q * w) + E * w * u w + γ) :
    ∃ ρ > 0, ∃ M : ℝ, ∀ d : ℂ, d ≠ 0 → ‖d‖ ≤ ρ → ‖u d‖ ≤ M := by
  have ht0 : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
  set t := ‖Q‖ with ht
  set ρ : ℝ := 1 / (2 * (1 + t + ‖E‖)) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ * (t + ‖E‖) ≤ 1 / 2 := by
    rw [hρ, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨M₀, hM₀0, hM₀⟩ := exists_norm_le_on_annulus hu (a := t ^ 2 * ρ) (by positivity) ρ
  set M := max M₀ (2 * ‖γ‖) with hM
  refine ⟨ρ, hρ0, M, ?_⟩
  have step : ∀ e : ℂ, e ≠ 0 → ‖e‖ ≤ ρ → ‖u e‖ ≤ M → ‖u (Q * e)‖ ≤ M →
      ‖u (Q ^ 2 * e)‖ ≤ M := by
    intro e he0 he1 b1 b2
    rw [hfe e he0]
    calc ‖Q * e * u (Q * e) + E * e * u e + γ‖
        ≤ t * ‖e‖ * ‖u (Q * e)‖ + ‖E‖ * ‖e‖ * ‖u e‖ + ‖γ‖ := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          refine (norm_add_le _ _).trans ?_
          simp only [norm_mul, ht, le_refl]
      _ ≤ t * ρ * M + ‖E‖ * ρ * M + M / 2 := by
          have hγ : ‖γ‖ ≤ M / 2 := by have := le_max_right M₀ (2 * ‖γ‖); linarith
          gcongr
      _ = ρ * (t + ‖E‖) * M + M / 2 := by ring
      _ ≤ 1 / 2 * M + M / 2 := by
          gcongr
      _ = M := by ring
  have key : ∀ n : ℕ, ∀ d : ℂ, t ^ (n + 2) * ρ ≤ ‖d‖ → ‖d‖ ≤ ρ → ‖u d‖ ≤ M := by
    intro n
    induction n with
    | zero => intro d h1 h2; exact (hM₀ d (by simpa using h1) h2).trans (le_max_left _ _)
    | succ n ih =>
      intro d h1 h2
      rcases le_or_gt (t ^ (n + 2) * ρ) ‖d‖ with h3 | h3
      · exact ih d h3 h2
      have hd : d = Q ^ 2 * (d / Q ^ 2) := by field_simp
      have he : ‖d / Q ^ 2‖ = ‖d‖ / t ^ 2 := by rw [norm_div, norm_pow]
      have tn1 : t ^ n ≤ 1 := pow_le_one₀ ht0.le hQ.le
      have he1 : t ^ (n + 1) * ρ ≤ ‖d / Q ^ 2‖ := by
        rw [he, le_div_iff₀ (by positivity)]
        calc t ^ (n + 1) * ρ * t ^ 2 = t ^ (n + 1 + 2) * ρ := by ring
          _ ≤ ‖d‖ := h1
      have he2 : ‖d / Q ^ 2‖ ≤ t ^ n * ρ := by
        rw [he, div_le_iff₀ (by positivity)]
        calc ‖d‖ ≤ t ^ (n + 2) * ρ := h3.le
          _ = t ^ n * ρ * t ^ 2 := by ring
      have he3 : ‖d / Q ^ 2‖ ≤ ρ := he2.trans (by nlinarith)
      have he0 : d / Q ^ 2 ≠ 0 := by
        rw [← norm_pos_iff]
        exact lt_of_lt_of_le (by positivity) he1
      have e1 : ‖Q * (d / Q ^ 2)‖ = t * ‖d / Q ^ 2‖ := norm_mul _ _
      rw [hd]
      refine step _ he0 he3 (ih _ ?_ he3) (ih _ ?_ ?_)
      · calc t ^ (n + 2) * ρ = t ^ (n + 1) * ρ * t := by ring
          _ ≤ t ^ (n + 1) * ρ * 1 := by gcongr
          _ = t ^ (n + 1) * ρ := mul_one _
          _ ≤ _ := he1
      · rw [e1]
        calc t ^ (n + 2) * ρ = t * (t ^ (n + 1) * ρ) := by ring
          _ ≤ t * ‖d / Q ^ 2‖ := by gcongr
      · rw [e1]
        nlinarith [norm_nonneg (d / Q ^ 2)]
  intro d hd0 hd1
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (norm_pos_iff.mpr hd0) hρ0) hQ
  rw [lt_div_iff₀ hρ0] at hn
  refine key n d ?_ hd1
  calc t ^ (n + 2) * ρ = t ^ n * ρ * t ^ 2 := by ring
    _ ≤ t ^ n * ρ * 1 := by gcongr; exact pow_le_one₀ ht0.le hQ.le
    _ = t ^ n * ρ := mul_one _
    _ ≤ ‖d‖ := hn.le

/-- A function holomorphic on `ℂ ∖ {0}` and bounded near `0` agrees off `0` with an entire
function. -/
theorem n55e_entire_of_bdd {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u {0}ᶜ) {ρ M : ℝ}
    (hρ : 0 < ρ) (hM : ∀ d : ℂ, d ≠ 0 → ‖d‖ ≤ ρ → ‖u d‖ ≤ M) :
    ∃ v : ℂ → ℂ, Differentiable ℂ v ∧ ∀ d : ℂ, d ≠ 0 → v d = u d := by
  set v : ℂ → ℂ := update u 0 (limUnder (𝓝[≠] 0) u) with hv
  have hball : DifferentiableOn ℂ v (Metric.ball 0 ρ) := by
    refine Complex.differentiableOn_update_limUnder_of_bddAbove (Metric.ball_mem_nhds 0 hρ)
      (hu.mono fun d hd ↦ hd.2) ⟨M, ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    exact hM d hd.2 (by simpa using (Metric.mem_ball.mp hd.1).le)
  have hne : ∀ d : ℂ, d ≠ 0 → v d = u d := fun d hd ↦ update_of_ne hd _ _
  refine ⟨v, fun d ↦ ?_, hne⟩
  rcases eq_or_ne d 0 with rfl | hd
  · exact (hball 0 (Metric.mem_ball_self hρ)).differentiableAt (Metric.ball_mem_nhds 0 hρ)
  · refine (hu.differentiableAt (isOpen_compl_singleton.mem_nhds hd)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hd] with x hx using hne x hx

/-- Absolute convergence at radius `r` from convergence at `2r`. -/
theorem n55e_summable_norm_of_summable {a : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (h : Summable fun n ↦ a n * ((2 * r : ℝ) : ℂ) ^ n) :
    Summable fun n ↦ ‖a n‖ * r ^ n := by
  obtain ⟨B, hB⟩ := h.tendsto_atTop_zero.norm.bddAbove_range
  · refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      ((summable_geometric_two).mul_left B)
    have h1 := hB ⟨n, rfl⟩
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_two, abs_of_pos hr] at h1
    calc ‖a n‖ * r ^ n = ‖a n‖ * (2 * r) ^ n * (1 / 2) ^ n := by
          rw [mul_assoc, ← mul_pow]; congr 2; ring
      _ ≤ B * (1 / 2) ^ n := by gcongr

/-- The factors of the recursion have modulus `≥ 1` for large `n`. -/
theorem n55e_fac_ge_one {Q E : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) :
    ∃ N : ℕ, ∀ n, N ≤ n → 1 ≤ ‖Q⁻¹ ^ n + E * (Q⁻¹ ^ n) ^ 2‖ := by
  have h1 : 1 < ‖Q⁻¹‖ := by
    rw [norm_inv]; exact one_lt_inv₀ (norm_pos_iff.mpr hQ0) |>.mpr hQ
  have ht := tendsto_pow_atTop_atTop_of_one_lt h1
  obtain ⟨N, hN⟩ := (ht.eventually_ge_atTop (1 + 2 / (‖E‖ + 1) * (if E = 0 then 0 else 1)
    + 2 / ‖E‖)).exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ ?_⟩
  have hs := hN n hn
  set s := ‖Q⁻¹‖ ^ n with hsdef
  have hs1 : 1 ≤ s := by
    have : 0 ≤ 2 / (‖E‖ + 1) * (if E = 0 then 0 else 1) := by split_ifs <;> positivity
    have : 0 ≤ 2 / ‖E‖ := by positivity
    linarith
  rcases eq_or_ne E 0 with rfl | hE
  · simp only [zero_mul, add_zero, norm_pow]; exact hs1
  · have hE0 : 0 < ‖E‖ := norm_pos_iff.mpr hE
    have hs2 : 2 ≤ ‖E‖ * s := by
      have : 0 ≤ 2 / (‖E‖ + 1) * (if E = 0 then 0 else 1) := by split_ifs <;> positivity
      have h3 : 2 / ‖E‖ ≤ s := by linarith
      rw [div_le_iff₀ hE0] at h3; linarith
    have := norm_sub_norm_le (E * (Q⁻¹ ^ n) ^ 2) (-(Q⁻¹ ^ n))
    rw [sub_neg_eq_add, add_comm, norm_neg, norm_mul, norm_pow, norm_pow] at this
    rw [← hsdef] at this
    nlinarith

/-- **Lemma P60** (v88): no solution without poles. Let `0 < |Q| < 1`, `−E ∉ Q^ℤ`, `γ ∈ ℂ`. If
`u` is holomorphic on `ℂ ∖ {0}` and `u(z) − (z/Q)·u(z/Q) − E·(z/Q²)·u(z/Q²) = γ` for all
`z ≠ 0`, then `γ = 0` and `u = 0` on `ℂ ∖ {0}`.

Scope: as in the text; the hypothesis `−E ∉ Q^ℤ` is `∀ k : ℤ, −E ≠ Q^k` (the proof uses only
`k ≥ 1`), `E = 0` is allowed, and "holomorphic on `ℂ ∖ {0}`" is `DifferentiableOn ℂ u {0}ᶜ`.
The proof is not the Laurent coefficient argument of the text: the equation read inwards bounds
`u` near `0`, so `u` extends to an entire function, and the comparison of Taylor coefficients
(`c₀ = γ`, `cₙ = Q^{−n}(1 + E·Q^{−n})·cₙ₋₁`) gives the conclusion. The remarks after the proof
(the case `−E = Q^N`, Proposition Q of v30) are not formalised.
[formalises: v88 Lemma P60] -/
theorem n55e_lemmaP60 {Q E γ : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hE : ∀ k : ℤ, -E ≠ Q ^ k)
    {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u {0}ᶜ)
    (hfe : ∀ z : ℂ, z ≠ 0 → u z - z / Q * u (z / Q) - E * (z / Q ^ 2) * u (z / Q ^ 2) = γ) :
    γ = 0 ∧ ∀ z : ℂ, z ≠ 0 → u z = 0 := by
  have hin : ∀ w : ℂ, w ≠ 0 → u (Q ^ 2 * w) = Q * w * u (Q * w) + E * w * u w + γ := by
    intro w hw
    have h := hfe (Q ^ 2 * w) (mul_ne_zero (pow_ne_zero 2 hQ0) hw)
    have e1 : Q ^ 2 * w / Q = Q * w := by field_simp
    have e2 : Q ^ 2 * w / Q ^ 2 = w := by field_simp
    rw [e1, e2] at h
    linear_combination h
  obtain ⟨ρ, hρ, M, hM⟩ := n55e_P60_in_bdd hQ0 hQ hu.continuousOn hin
  obtain ⟨v, hv, hvu⟩ := n55e_entire_of_bdd hu hρ hM
  set c : ℕ → ℂ := fun n ↦ (Nat.factorial n : ℂ)⁻¹ * iteratedDeriv n v 0 with hc
  have Hv : ∀ z : ℂ, HasSum (fun n ↦ c n * z ^ n) (v z) := by
    intro z
    have := Complex.hasSum_taylorSeries_of_entire hv 0 z
    convert this using 2 with n
    simp only [hc, sub_zero, smul_eq_mul]; ring
  set fac : ℕ → ℂ := fun n ↦ Q⁻¹ ^ n + E * (Q⁻¹ ^ n) ^ 2 with hfac
  set d : ℕ → ℂ := fun n ↦ Nat.casesOn n 0 fun m ↦ fac (m + 1) * c m with hd
  have Hd : ∀ z : ℂ, HasSum (fun n ↦ d n * z ^ n)
      (z / Q * v (z / Q) + E * (z / Q ^ 2) * v (z / Q ^ 2)) := by
    intro z
    refine (hasSum_nat_add_iff' 1).mp ?_
    have hd0 : d 0 = 0 := rfl
    rw [Finset.range_one, Finset.sum_singleton, hd0, zero_mul, sub_zero]
    convert ((Hv (z / Q)).mul_left (z / Q)).add ((Hv (z / Q ^ 2)).mul_left (E * (z / Q ^ 2)))
      using 2 with n
    change (Q⁻¹ ^ (n + 1) + E * (Q⁻¹ ^ (n + 1)) ^ 2) * c n * z ^ (n + 1) =
      z / Q * (c n * (z / Q) ^ n) + E * (z / Q ^ 2) * (c n * (z / Q ^ 2) ^ n)
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  set a : ℕ → ℂ := fun n ↦ c n - d n with ha
  have Ha : ∀ z : ℂ, z ≠ 0 → HasSum (fun n ↦ a n * z ^ n) γ := by
    intro z hz
    have := (Hv z).sub (Hd z)
    rw [← hfe z hz, ← hvu z hz, ← hvu _ (div_ne_zero hz hQ0),
      ← hvu _ (div_ne_zero hz (pow_ne_zero 2 hQ0)), sub_sub]
    convert this using 2 with n
    simp only [ha]; ring
  set b : ℕ → ℂ := fun n ↦ if n = 0 then γ else 0 with hb
  have Hb : ∀ z : ℂ, HasSum (fun n ↦ b n * z ^ n) γ := by
    intro z
    convert hasSum_single (f := fun n ↦ b n * z ^ n) 0 (fun n hn ↦ by simp [hb, hn]) using 1
    simp [hb]
  have h2 : ((2 * 1 : ℝ) : ℂ) ≠ 0 := by norm_num
  have hab : ∀ n, a n = b n := powerSeries_coeff_eq_of_punctured one_pos
    (n55e_summable_norm_of_summable one_pos (Ha _ h2).summable)
    (n55e_summable_norm_of_summable one_pos (Hb _).summable)
    (fun z hz _ ↦ by rw [(Ha z (norm_pos_iff.mp hz)).tsum_eq, (Hb z).tsum_eq])
  have hc0 : c 0 = γ := by simpa [ha, hd, hb] using hab 0
  have hcs : ∀ n, c (n + 1) = fac (n + 1) * c n := by
    intro n
    have := hab (n + 1)
    simp only [ha, hd, hb, add_eq_zero, one_ne_zero, and_false, ite_false] at this
    linear_combination this
  have hfac0 : ∀ n, fac (n + 1) ≠ 0 := by
    intro n h
    simp only [hfac] at h
    have hq : Q⁻¹ ^ (n + 1) ≠ 0 := pow_ne_zero _ (inv_ne_zero hQ0)
    have h3 : 1 + E * Q⁻¹ ^ (n + 1) = 0 := by
      have : Q⁻¹ ^ (n + 1) * (1 + E * Q⁻¹ ^ (n + 1)) = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).resolve_left hq
    apply hE ((n + 1 : ℕ) : ℤ)
    rw [zpow_natCast]
    have hQn : Q ^ (n + 1) ≠ 0 := pow_ne_zero _ hQ0
    rw [inv_pow] at h3
    linear_combination (-(Q ^ (n + 1))) * h3 + E * mul_inv_cancel₀ hQn
  have hct : Tendsto c atTop (𝓝 0) := by
    have := (Hv 1).summable.tendsto_atTop_zero
    simpa using this
  have hγ : γ = 0 := by
    by_contra hγ
    have hcn : ∀ n, c n ≠ 0 := by
      intro n
      induction n with
      | zero => rwa [hc0]
      | succ n ih => rw [hcs]; exact mul_ne_zero (hfac0 n) ih
    obtain ⟨N, hN⟩ := n55e_fac_ge_one (E := E) hQ0 hQ
    have hge : ∀ k, ‖c N‖ ≤ ‖c (N + k)‖ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← add_assoc, hcs]
        have h1 : 1 ≤ ‖fac (N + k + 1)‖ := hN (N + k + 1) (by omega)
        calc ‖c N‖ ≤ ‖c (N + k)‖ := ih
          _ = 1 * ‖c (N + k)‖ := (one_mul _).symm
          _ ≤ ‖fac (N + k + 1)‖ * ‖c (N + k)‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ = _ := (norm_mul _ _).symm
    have hpos : 0 < ‖c N‖ := norm_pos_iff.mpr (hcn N)
    obtain ⟨K, hK⟩ := (hct.norm.eventually (gt_mem_nhds
      (show ‖(0 : ℂ)‖ < ‖c N‖ by rw [norm_zero]; exact hpos)))
      |>.exists_forall_of_atTop
    have := hK (N + K) (by omega)
    linarith [hge K]
  refine ⟨hγ, fun z hz ↦ ?_⟩
  have hc0' : ∀ n, c n = 0 := by
    intro n
    induction n with
    | zero => rw [hc0, hγ]
    | succ n ih => rw [hcs, ih, mul_zero]
  rw [← hvu z hz, ← (Hv z).tsum_eq]
  simp [hc0']

end MockTheta.N55
