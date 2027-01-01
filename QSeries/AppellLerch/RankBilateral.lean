module

public import QSeries.AppellLerch.Basic
public import QSeries.Analytic.DilationVanishZpow
public import QSeries.Analytic.QPochhammerHolo
import Mathlib.Tactic

/-!
# Entry 3.4.7 of Ramanujan's lost notebook (Andrews–Berndt, Part II)

Over `ℂ`, `0 < ‖q‖ < 1`, `a ≠ 0` with `1 + aqᵏ ≠ 0` for all `k ∈ ℤ`, and `b ≠ 0`:

`Σ_{n≥0} a^{−n−1}b^{−n}q^{n²}/((−1/a)_{n+1}(−q/b)_n) + Σ_{n≥1} (−aq)_{n−1}(−b)_n qⁿ
  = (−aq)_∞/((q)_∞ b (−q/b)_∞) · Σ_{r∈ℤ} q^{r(r−1)/2} bʳ/(1 + aq^{r−1})`,

the right side being `(−aq)_∞ j(−b; q)/(b (q, −q/b)_∞) · m(a/b, q, −b)`. It is stated here
multiplied by `b(−q/b)_∞`, so that both series are holomorphic in `b ∈ ℂ ∖ {0}`
(`hasSum_rankBil`): with `e_n = ∏_{i<n}(a + qⁱ)⁻¹`,

`Σ_{n≥0} e_{n+1} b·b^{−n} q^{n²} (−q^{n+1}/b)_∞
  + Σ_{n≥0} b(−q/b)_∞ (−aq)_n (−b)_{n+1} q^{n+1}
  = (−aq)_∞/(q)_∞ · Σ_{r∈ℤ} q^{r(r−1)/2} bʳ/(1 + aq^{r−1})`.

Proof: each of the three series `F` satisfies `F(b) + (a/q)F(qb) = φ(b)` with an explicit `φ`
(by telescoping for the first two, termwise for the third, and Jacobi's triple product), and the
two sides have the same `φ`; their difference `D` satisfies `(−a/q)D(qb) = D(b)` with
`−a/q ∉ q^ℤ`, so `D = 0` (`eq_zero_of_mul_dilation_eq_of_ne_zpow`).

With `a = −1/x`, `b = −x` this is the bilateral identity of Jang–Löbrich (arXiv:1504.05365, (5))
for the rank-type series `g̃(x, q)` and its tail.
-/

@[expose] public section

namespace QSeries.AppellLerch

open Filter Topology Finset QSeries.Identities QSeries.Analytic

/-- `e_n = ∏_{i<n} (a + qⁱ)⁻¹`. -/
noncomputable def rankBilCoef (a q : ℂ) (n : ℕ) : ℂ := (∏ i ∈ range n, (a + q ^ i))⁻¹

/-- The first series: `e_{n+1} b·b^{−n} q^{n²} (−q^{n+1}/b; q)_∞`. -/
noncomputable def rankBilT1 (a q b : ℂ) (n : ℕ) : ℂ :=
  rankBilCoef a q (n + 1) * b * b⁻¹ ^ n * q ^ (n ^ 2) * qPochhammerInf (-(q ^ (n + 1) * b⁻¹)) q

/-- The second series: `b(−q/b; q)_∞ (−aq; q)_n (−b; q)_{n+1} q^{n+1}`. -/
noncomputable def rankBilT2 (a q b : ℂ) (n : ℕ) : ℂ :=
  b * qPochhammerInf (-(q * b⁻¹)) q * qPochhammer (-(a * q)) q n * qPochhammer (-b) q (n + 1) *
    q ^ (n + 1)

/-- The Appell–Lerch series: `q^{r(r−1)/2} bʳ/(1 + aq^{r−1})`. -/
noncomputable def rankBilT3 (a q b : ℂ) (r : ℤ) : ℂ :=
  q ^ zChoose2 r * b ^ r / (1 + a * q ^ (r - 1))

variable {a q b : ℂ}

/-- `Σ Aⁿ tⁿ²` converges for `0 ≤ t < 1`. -/
theorem summable_pow_mul_pow_sq {A t : ℝ} (hA : 0 ≤ A) (ht0 : 0 ≤ t) (ht : t < 1) :
    Summable fun n : ℕ ↦ A ^ n * t ^ (n ^ 2) := by
  have hlim : Tendsto (fun n : ℕ ↦ A * t ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ht0 ht).const_mul A
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine summable_of_isBigO_nat (summable_geometric_two) ?_
  refine Asymptotics.IsBigO.of_bound 1 (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
  have h1 : A ^ n * t ^ (n ^ 2) = (A * t ^ n) ^ n := by rw [mul_pow, ← pow_mul, sq]
  rw [h1, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), one_mul]
  exact pow_le_pow_left₀ (by positivity) (hN n hn) n |>.trans_eq (by rw [one_div_pow])

/-- `‖a + qⁱ‖ ≥ δ > 0` for `a ≠ 0` with `1 + aqᵏ ≠ 0`. -/
theorem exists_le_norm_add_pow (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (ha0 : a ≠ 0)
    (ha : ∀ k : ℤ, 1 + a * q ^ k ≠ 0) : ∃ δ : ℝ, 0 < δ ∧ ∀ i : ℕ, δ ≤ ‖a + q ^ i‖ := by
  have hw : ∀ k : ℤ, -a⁻¹ ≠ q ^ k := fun k hk ↦ ha k (by rw [← hk]; field_simp; ring)
  obtain ⟨c, hc, h⟩ :=
    exists_le_norm_one_sub_zpow_mul hq0 hq (neg_ne_zero.mpr (inv_ne_zero ha0)) hw
  refine ⟨‖a‖ * c, mul_pos (norm_pos_iff.mpr ha0) hc, fun i ↦ ?_⟩
  have e : a + q ^ i = a * (1 - q ^ (i : ℤ) * -a⁻¹) := by rw [zpow_natCast]; field_simp; ring
  rw [e, norm_mul]
  exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)

theorem norm_rankBilCoef_le {δ : ℝ} (hδ : 0 < δ) (h : ∀ i : ℕ, δ ≤ ‖a + q ^ i‖) (n : ℕ) :
    ‖rankBilCoef a q n‖ ≤ (δ⁻¹) ^ n := by
  rw [rankBilCoef, norm_inv, norm_prod, inv_pow]
  refine inv_anti₀ (pow_pos hδ n) ?_
  calc δ ^ n = ∏ _i ∈ range n, δ := by rw [prod_const, card_range]
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ hδ.le) fun i _ ↦ h i

theorem rankBilCoef_succ (n : ℕ) :
    rankBilCoef a q (n + 1) = rankBilCoef a q n * (a + q ^ n)⁻¹ := by
  rw [rankBilCoef, rankBilCoef, prod_range_succ, mul_inv]

/-! ### Bounds on annuli and holomorphy -/

theorem norm_rankBilT1_le (hq : ‖q‖ < 1) {δ : ℝ} (hδ : 0 < δ) (hδa : ∀ i : ℕ, δ ≤ ‖a + q ^ i‖)
    {r R : ℝ} (hr : 0 < r) (hb1 : r < ‖b‖) (hb2 : ‖b‖ < R) (n : ℕ) :
    ‖rankBilT1 a q b n‖ ≤
      δ⁻¹ * R * Real.exp (r⁻¹ / (1 - ‖q‖)) * ((δ⁻¹ * r⁻¹) ^ n * ‖q‖ ^ (n ^ 2)) := by
  have hb0 : 0 < ‖b‖ := hr.trans hb1
  have h1 := norm_rankBilCoef_le hδ hδa (n + 1)
  have h2 : ‖b‖⁻¹ ≤ r⁻¹ := inv_anti₀ hr hb1.le
  have h3 : ‖qPochhammerInf (-(q ^ (n + 1) * b⁻¹)) q‖ ≤ Real.exp (r⁻¹ / (1 - ‖q‖)) := by
    refine (norm_qPochhammerInf_le _ hq).trans (Real.exp_le_exp.mpr ?_)
    gcongr
    rw [norm_neg, norm_mul, norm_pow, norm_inv]
    exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hq.le)).trans h2
  have hR : 0 ≤ R := hb0.le.trans hb2.le
  rw [rankBilT1, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_inv, norm_pow]
  calc _ ≤ δ⁻¹ ^ (n + 1) * R * r⁻¹ ^ n * ‖q‖ ^ (n ^ 2) * Real.exp (r⁻¹ / (1 - ‖q‖)) := by
        gcongr
    _ = _ := by ring

theorem norm_rankBilT2_le (hq : ‖q‖ < 1) {r R : ℝ} (hr : 0 < r) (hb1 : r < ‖b‖)
    (hb2 : ‖b‖ < R) (n : ℕ) :
    ‖rankBilT2 a q b n‖ ≤ R * Real.exp (‖q‖ * r⁻¹ / (1 - ‖q‖)) *
      Real.exp (‖a * q‖ / (1 - ‖q‖)) * Real.exp (R / (1 - ‖q‖)) * ‖q‖ * ‖q‖ ^ n := by
  have hb0 : 0 < ‖b‖ := hr.trans hb1
  have hq1 : 0 < 1 - ‖q‖ := by linarith
  have h2 : ‖b‖⁻¹ ≤ r⁻¹ := inv_anti₀ hr hb1.le
  have h3 : ‖qPochhammerInf (-(q * b⁻¹)) q‖ ≤ Real.exp (‖q‖ * r⁻¹ / (1 - ‖q‖)) := by
    refine (norm_qPochhammerInf_le _ hq).trans (Real.exp_le_exp.mpr ?_)
    gcongr
    rw [norm_neg, norm_mul, norm_inv]
    gcongr
  have h4 : ‖qPochhammer (-(a * q)) q n‖ ≤ Real.exp (‖a * q‖ / (1 - ‖q‖)) := by
    simpa using norm_qPochhammer_le (-(a * q)) hq n
  have h5 : ‖qPochhammer (-b) q (n + 1)‖ ≤ Real.exp (R / (1 - ‖q‖)) := by
    refine (norm_qPochhammer_le (-b) hq (n + 1)).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_neg]; gcongr
  have hR : 0 ≤ R := hb0.le.trans hb2.le
  rw [rankBilT2, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow]
  calc _ ≤ R * Real.exp (‖q‖ * r⁻¹ / (1 - ‖q‖)) * Real.exp (‖a * q‖ / (1 - ‖q‖)) *
        Real.exp (R / (1 - ‖q‖)) * ‖q‖ ^ (n + 1) := by gcongr
    _ = _ := by ring

theorem norm_rankBilT3_le {c : ℝ} (hc : 0 < c) (h : ∀ k : ℤ, c ≤ ‖1 + a * q ^ (k - 1)‖)
    {r R : ℝ} (hr : 0 < r) (hb1 : r < ‖b‖) (hb2 : ‖b‖ < R) (k : ℤ) :
    ‖rankBilT3 a q b k‖ ≤ (‖q‖ ^ zChoose2 k * R ^ k + ‖q‖ ^ zChoose2 k * r ^ k) / c := by
  have hb0 : 0 < ‖b‖ := hr.trans hb1
  have hbk : ‖b‖ ^ k ≤ R ^ k + r ^ k := by
    rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
    · simp only [zpow_natCast]
      have := pow_le_pow_left₀ hb0.le hb2.le m
      have : 0 ≤ r ^ m := by positivity
      linarith
    · simp only [zpow_neg, zpow_natCast]
      have := inv_anti₀ (pow_pos hr m) (pow_le_pow_left₀ hr.le hb1.le m)
      have hR : 0 < R := hb0.trans hb2
      have : 0 ≤ (R ^ m)⁻¹ := by positivity
      linarith
  have hR : 0 < R := hb0.trans hb2
  rw [rankBilT3, norm_div, norm_mul, norm_zpow, norm_zpow, ← mul_add]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hbk (by positivity)) hc (h k)

/-- For `a ≠ 0` with `1 + aqᵏ ≠ 0`, the numbers `1 + aq^{k−1}` stay away from `0`. -/
theorem exists_le_norm_one_add_zpow (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (ha0 : a ≠ 0)
    (ha : ∀ k : ℤ, 1 + a * q ^ k ≠ 0) : ∃ c : ℝ, 0 < c ∧ ∀ k : ℤ, c ≤ ‖1 + a * q ^ (k - 1)‖ := by
  have hw : ∀ k : ℤ, -a / q ≠ q ^ k := fun k hk ↦ ha (-k - 1) (by
    rw [zpow_sub₀ hq0, zpow_neg, zpow_one, ← hk]; field_simp; ring)
  obtain ⟨c, hc, h⟩ := exists_le_norm_one_sub_zpow_mul hq0 hq
    (div_ne_zero (neg_ne_zero.mpr ha0) hq0) hw
  refine ⟨c, hc, fun k ↦ (h k).trans_eq ?_⟩
  rw [zpow_sub₀ hq0, zpow_one]
  congr 1
  field_simp
  ring

/-- The open annulus `r < ‖b‖ < R`. -/
theorem isOpen_annulus (r R : ℝ) : IsOpen {b : ℂ | r < ‖b‖ ∧ ‖b‖ < R} :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- Holomorphy on `ℂ ∖ {0}` from holomorphy on the annuli `‖b‖/2 < ‖·‖ < 2‖b‖`. -/
theorem differentiableOn_compl_zero_of_annulus {f : ℂ → ℂ}
    (h : ∀ r R : ℝ, 0 < r → DifferentiableOn ℂ f {b : ℂ | r < ‖b‖ ∧ ‖b‖ < R}) :
    DifferentiableOn ℂ f {0}ᶜ := fun b hb ↦ by
  have hb0 : 0 < ‖b‖ := norm_pos_iff.mpr hb
  refine ((h (‖b‖ / 2) (2 * ‖b‖) (by positivity)).differentiableAt
    ((isOpen_annulus _ _).mem_nhds ⟨by linarith, by linarith⟩)).differentiableWithinAt

theorem differentiable_qPochhammer_neg (q : ℂ) (m : ℕ) :
    Differentiable ℂ fun b : ℂ ↦ qPochhammer (-b) q m := by
  induction m with
  | zero => simp [qPochhammer]
  | succ m ih =>
    simp only [qPochhammer, prod_range_succ] at ih ⊢
    exact ih.mul (by fun_prop)

theorem differentiableAt_rankBilT1 (hq : ‖q‖ < 1) (hb : b ≠ 0) (n : ℕ) :
    DifferentiableAt ℂ (fun b ↦ rankBilT1 a q b n) b := by
  unfold rankBilT1
  have hP : DifferentiableAt ℂ (fun b : ℂ ↦ qPochhammerInf (-(q ^ (n + 1) * b⁻¹)) q) b :=
    (differentiable_qPochhammerInf hq _).comp b (by fun_prop (disch := exact hb))
  fun_prop (disch := exact hb)

theorem differentiableAt_rankBilT2 (hq : ‖q‖ < 1) (hb : b ≠ 0) (n : ℕ) :
    DifferentiableAt ℂ (fun b ↦ rankBilT2 a q b n) b := by
  unfold rankBilT2
  have hP : DifferentiableAt ℂ (fun b : ℂ ↦ qPochhammerInf (-(q * b⁻¹)) q) b :=
    (differentiable_qPochhammerInf hq _).comp b (by fun_prop (disch := exact hb))
  have hP2 := differentiable_qPochhammer_neg q (n + 1) b
  fun_prop (disch := exact hb)

theorem differentiableAt_rankBilT3 (hb : b ≠ 0) (k : ℤ) :
    DifferentiableAt ℂ (fun b ↦ rankBilT3 a q b k) b := by
  unfold rankBilT3
  have h := (differentiableAt_zpow (m := k) (x := b)).mpr (Or.inl hb)
  fun_prop

theorem summable_rankBilT1 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (ha0 : a ≠ 0)
    (ha : ∀ k : ℤ, 1 + a * q ^ k ≠ 0) (hb : b ≠ 0) : Summable (rankBilT1 a q b) := by
  obtain ⟨δ, hδ, hδa⟩ := exists_le_norm_add_pow hq0 hq ha0 ha
  have hb0 : 0 < ‖b‖ := norm_pos_iff.mpr hb
  refine Summable.of_norm_bounded (((summable_pow_mul_pow_sq (by positivity) (norm_nonneg q)
    hq).mul_left _)) (norm_rankBilT1_le hq hδ hδa (r := ‖b‖ / 2) (R := 2 * ‖b‖) (by positivity)
      (by linarith) (by linarith))

theorem summable_rankBilT2 (hq : ‖q‖ < 1) (hb : b ≠ 0) : Summable (rankBilT2 a q b) := by
  have hb0 : 0 < ‖b‖ := norm_pos_iff.mpr hb
  exact Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _)
    fun n ↦ norm_rankBilT2_le hq (r := ‖b‖ / 2) (R := 2 * ‖b‖) (by positivity)
      (by linarith) (by linarith) n

theorem summable_norm_theta_real (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {R : ℝ} (hR : 0 < R) :
    Summable fun k : ℤ ↦ ‖q‖ ^ zChoose2 k * R ^ k := by
  have := summable_norm_theta hq0 hq (z := (R : ℂ)) (by exact_mod_cast hR.ne')
  simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR] using this

theorem summable_rankBilT3 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (ha0 : a ≠ 0)
    (ha : ∀ k : ℤ, 1 + a * q ^ k ≠ 0) (hb : b ≠ 0) : Summable (rankBilT3 a q b) := by
  obtain ⟨c, hc, h⟩ := exists_le_norm_one_add_zpow hq0 hq ha0 ha
  have hb0 : 0 < ‖b‖ := norm_pos_iff.mpr hb
  refine Summable.of_norm_bounded ((((summable_norm_theta_real hq0 hq (R := 2 * ‖b‖)
    (by positivity)).add (summable_norm_theta_real hq0 hq (R := ‖b‖ / 2)
      (by positivity)))).div_const c)
    (norm_rankBilT3_le hc h (r := ‖b‖ / 2) (R := 2 * ‖b‖) (by positivity) (by linarith)
      (by linarith))

theorem differentiableOn_rankBil1 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (ha0 : a ≠ 0)
    (ha : ∀ k : ℤ, 1 + a * q ^ k ≠ 0) :
    DifferentiableOn ℂ (fun b ↦ ∑' n, rankBilT1 a q b n) {0}ᶜ := by
  obtain ⟨δ, hδ, hδa⟩ := exists_le_norm_add_pow hq0 hq ha0 ha
  refine differentiableOn_compl_zero_of_annulus fun r R hr ↦ ?_
  refine Complex.differentiableOn_tsum_of_summable_norm (((summable_pow_mul_pow_sq (by positivity)
    (norm_nonneg q) hq).mul_left _)) (fun n b hb ↦ ?_) (isOpen_annulus r R)
    (fun n b hb ↦ norm_rankBilT1_le hq hδ hδa hr hb.1 hb.2 n)
  exact (differentiableAt_rankBilT1 hq (norm_pos_iff.mp (hr.trans hb.1)) n).differentiableWithinAt

theorem differentiableOn_rankBil2 (hq : ‖q‖ < 1) :
    DifferentiableOn ℂ (fun b ↦ ∑' n, rankBilT2 a q b n) {0}ᶜ := by
  refine differentiableOn_compl_zero_of_annulus fun r R hr ↦ ?_
  refine Complex.differentiableOn_tsum_of_summable_norm ((summable_geometric_of_lt_one
    (norm_nonneg q) hq).mul_left _) (fun n b hb ↦ ?_) (isOpen_annulus r R)
    (fun n b hb ↦ norm_rankBilT2_le hq hr hb.1 hb.2 n)
  exact (differentiableAt_rankBilT2 hq (norm_pos_iff.mp (hr.trans hb.1)) n).differentiableWithinAt

theorem differentiableOn_rankBil3 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (ha0 : a ≠ 0)
    (ha : ∀ k : ℤ, 1 + a * q ^ k ≠ 0) :
    DifferentiableOn ℂ (fun b ↦ ∑' k, rankBilT3 a q b k) {0}ᶜ := by
  obtain ⟨c, hc, h⟩ := exists_le_norm_one_add_zpow hq0 hq ha0 ha
  refine differentiableOn_compl_zero_of_annulus fun r R hr ↦ ?_
  rcases le_or_gt R r with hRr | hRr
  · intro b hb; exact absurd (hb.1.trans hb.2) (not_lt.mpr hRr)
  refine Complex.differentiableOn_tsum_of_summable_norm ((((summable_norm_theta_real hq0 hq
    (hr.trans hRr)).add (summable_norm_theta_real hq0 hq hr))).div_const c) (fun k b hb ↦ ?_)
    (isOpen_annulus r R) (fun k b hb ↦ norm_rankBilT3_le hc h hr hb.1 hb.2 k)
  exact (differentiableAt_rankBilT3 (norm_pos_iff.mp (hr.trans hb.1)) k).differentiableWithinAt

/-! ### The three functional equations -/

/-- Telescoping: `Σ (W_n − W_{n+1}) = W₀ − lim W`. -/
theorem hasSum_sub_succ_of_tendsto {W : ℕ → ℂ} {L : ℂ} (hW : Tendsto W atTop (𝓝 L))
    (hs : Summable fun n ↦ W n - W (n + 1)) : HasSum (fun n ↦ W n - W (n + 1)) (W 0 - L) := by
  convert hs.hasSum
  refine tendsto_nhds_unique ?_ hs.hasSum.tendsto_sum_nat
  have : Tendsto (fun N ↦ W 0 - W N) atTop (𝓝 (W 0 - L)) := tendsto_const_nhds.sub hW
  refine this.congr fun N ↦ ?_
  rw [Finset.sum_range_sub']

/-- The telescoping terms of the first series. -/
noncomputable def rankBilW (a q b : ℂ) (n : ℕ) : ℂ :=
  rankBilCoef a q n * b * b⁻¹ ^ n * q ^ (n * (n - 1)) * qPochhammerInf (-(q ^ n * b⁻¹)) q

theorem rankBilT1_add (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hb : b ≠ 0) (han : a + q ^ n ≠ 0) :
    rankBilT1 a q b n + a / q * rankBilT1 a q (q * b) n =
      rankBilW a q b n - rankBilW a q b (n + 1) := by
  have he : rankBilCoef a q n = rankBilCoef a q (n + 1) * (a + q ^ n) := by
    rw [rankBilCoef_succ]; field_simp
  have hP : qPochhammerInf (-(q ^ n * b⁻¹)) q =
      (1 + q ^ n * b⁻¹) * qPochhammerInf (-(q ^ (n + 1) * b⁻¹)) q := by
    rw [qPochhammerInf_eq_one_sub_mul _ hq, pow_succ]; ring_nf
  have hP' : qPochhammerInf (-(q ^ (n + 1) * (q * b)⁻¹)) q = qPochhammerInf (-(q ^ n * b⁻¹)) q := by
    congr 2; rw [pow_succ]; field_simp
  have hx1 : q ^ (n ^ 2) = q ^ (n * (n - 1)) * q ^ n := by
    rw [← pow_add]; congr 1; cases n; · simp
    simp [sq]; ring
  have hx2 : q ^ ((n + 1) * (n + 1 - 1)) = q ^ (n * (n - 1)) * q ^ n * q ^ n := by
    rw [← pow_add, ← pow_add]; congr 1; cases n; · simp
    simp; ring
  unfold rankBilT1 rankBilW
  rw [hP', he, hP, hx1, hx2, mul_inv, mul_pow, inv_pow q]
  have hqn : q ^ n ≠ 0 := pow_ne_zero n hq0
  set P := qPochhammerInf (-(q ^ (n + 1) * b⁻¹)) q
  set E := rankBilCoef a q (n + 1)
  set X := q ^ (n * (n - 1))
  set Y := q ^ n
  set B := b⁻¹ ^ n
  field_simp
  linear_combination (E * B * Y ^ 2 * P * X) * mul_inv_cancel₀ hb

theorem tendsto_rankBilW (hq : ‖q‖ < 1) (hs : Summable (rankBilT1 a q b)) :
    Tendsto (rankBilW a q b) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h1 := hs.tendsto_atTop_zero
  have h2 : Tendsto (fun n : ℕ ↦ b⁻¹ * q ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul b⁻¹
  have h3 : Tendsto (fun n ↦ rankBilT1 a q b n * (b⁻¹ * q ^ n)) atTop (𝓝 0) := by
    simpa using h1.mul h2
  refine h3.congr fun n ↦ ?_
  unfold rankBilT1 rankBilW
  have : (n + 1) * (n + 1 - 1) = n ^ 2 + n := by simp; ring
  rw [this, pow_add, pow_succ]
  ring

/-- `F₁(b) + (a/q)F₁(qb) = (1 + b)(−q/b)_∞` for the first series. -/
theorem rankBil1_feq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (ha0 : a ≠ 0)
    (ha : ∀ k : ℤ, 1 + a * q ^ k ≠ 0) (hb : b ≠ 0) :
    ∑' n, rankBilT1 a q b n + a / q * ∑' n, rankBilT1 a q (q * b) n =
      (1 + b) * qPochhammerInf (-(q * b⁻¹)) q := by
  obtain ⟨δ, hδ, hδa⟩ := exists_le_norm_add_pow hq0 hq ha0 ha
  have han : ∀ n : ℕ, a + q ^ n ≠ 0 := fun n h ↦ by
    have := hδa n; rw [h, norm_zero] at this; linarith
  have hs := summable_rankBilT1 hq0 hq ha0 ha hb
  have hs' := summable_rankBilT1 hq0 hq ha0 ha (mul_ne_zero hq0 hb)
  rw [← tsum_mul_left, ← hs.tsum_add (hs'.mul_left _)]
  have hsum : Summable fun n ↦ rankBilW a q b n - rankBilW a q b (n + 1) :=
    (hs.add (hs'.mul_left (a / q))).congr fun n ↦ rankBilT1_add hq0 hq hb (han n)
  have h := hasSum_sub_succ_of_tendsto (tendsto_rankBilW hq hs) hsum
  rw [sub_zero] at h
  rw [tsum_congr fun n ↦ rankBilT1_add hq0 hq hb (han n), h.tsum_eq, rankBilW]
  simp only [one_mul, pow_zero, mul_one, zero_mul]
  rw [qPochhammerInf_eq_one_sub_mul _ hq, rankBilCoef]
  simp only [range_zero, prod_empty, inv_one, one_mul]
  field_simp
  ring_nf

/-- The telescoping terms of the second series. -/
noncomputable def rankBilT (a q b : ℂ) (n : ℕ) : ℂ :=
  qPochhammer (-(a * q)) q n * qPochhammer (-b) q (n + 1)

theorem qPochhammer_succ_eq_one_sub_mul (c : ℂ) (m : ℕ) :
    qPochhammer c q (m + 1) = (1 - c) * qPochhammer (c * q) q m := by
  rw [qPochhammer, qPochhammer, prod_range_succ']
  simp only [pow_zero, mul_one]
  rw [mul_comm]
  congr 1
  refine prod_congr rfl fun i _ ↦ ?_
  ring

theorem rankBilT2_add (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hb : b ≠ 0) (n : ℕ) :
    rankBilT2 a q b n + a / q * rankBilT2 a q (q * b) n =
      qPochhammerInf (-(q * b⁻¹)) q * (rankBilT a q b (n + 1) - rankBilT a q b n) := by
  have hP : qPochhammerInf (-(q * (q * b)⁻¹)) q = (1 + b⁻¹) * qPochhammerInf (-(q * b⁻¹)) q := by
    rw [show q * (q * b)⁻¹ = b⁻¹ by field_simp, qPochhammerInf_eq_one_sub_mul _ hq]
    ring_nf
  have h2 : (1 + b) * qPochhammer (-(q * b)) q (n + 1) = qPochhammer (-b) q (n + 2) := by
    rw [qPochhammer_succ_eq_one_sub_mul (-b) (n + 1)]; ring_nf
  have h3 : qPochhammer (-b) q (n + 2) = qPochhammer (-b) q (n + 1) * (1 + b * q ^ (n + 1)) := by
    simp only [qPochhammer, prod_range_succ]; ring
  have h4 : qPochhammer (-(a * q)) q (n + 1) =
      qPochhammer (-(a * q)) q n * (1 + a * q ^ (n + 1)) := by
    simp only [qPochhammer, prod_range_succ, pow_succ]; ring
  unfold rankBilT2 rankBilT
  rw [hP, h4, show n + 1 + 1 = n + 2 by ring, h3]
  rw [h3] at h2
  have e : a / q * (q * b) * (1 + b⁻¹) = a * (b + 1) := by field_simp
  linear_combination (a * qPochhammerInf (-(q * b⁻¹)) q * qPochhammer (-(a * q)) q n *
    q ^ (n + 1)) * h2 + (qPochhammerInf (-(q * b⁻¹)) q * qPochhammer (-(a * q)) q n *
    qPochhammer (-(q * b)) q (n + 1) * q ^ (n + 1)) * e

theorem tsum_eq_of_tendsto_sum {f : ℕ → ℂ} {L : ℂ} (hs : Summable f)
    (h : Tendsto (fun N ↦ ∑ n ∈ range N, f n) atTop (𝓝 L)) : ∑' n, f n = L :=
  tendsto_nhds_unique hs.hasSum.tendsto_sum_nat h

/-- `F₂(b) + (a/q)F₂(qb) = (−q/b)_∞ ((−aq)_∞(−b)_∞ − (1 + b))` for the second series. -/
theorem rankBil2_feq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hb : b ≠ 0) :
    ∑' n, rankBilT2 a q b n + a / q * ∑' n, rankBilT2 a q (q * b) n =
      qPochhammerInf (-(q * b⁻¹)) q *
        (qPochhammerInf (-(a * q)) q * qPochhammerInf (-b) q - (1 + b)) := by
  have hs := summable_rankBilT2 (a := a) hq hb
  have hs' := summable_rankBilT2 (a := a) hq (mul_ne_zero hq0 hb)
  rw [← tsum_mul_left, ← hs.tsum_add (hs'.mul_left _)]
  refine tsum_eq_of_tendsto_sum (hs.add (hs'.mul_left _)) ?_
  simp only [rankBilT2_add hq0 hq hb, ← mul_sum, sum_range_sub (rankBilT a q b)]
  have hT : Tendsto (rankBilT a q b) atTop
      (𝓝 (qPochhammerInf (-(a * q)) q * qPochhammerInf (-b) q)) :=
    (tendsto_qPochhammer_qPochhammerInf _ hq).mul
      ((tendsto_qPochhammer_qPochhammerInf _ hq).comp (tendsto_add_atTop_nat 1))
  have h0 : rankBilT a q b 0 = 1 + b := by simp [rankBilT, qPochhammer]
  rw [h0]
  exact (hT.sub tendsto_const_nhds).const_mul _

/-- `F₃(b) + (a/q)F₃(qb) = j(−b; q)` for the Appell–Lerch series. -/
theorem rankBil3_feq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (ha0 : a ≠ 0)
    (ha : ∀ k : ℤ, 1 + a * q ^ k ≠ 0) (hb : b ≠ 0) :
    ∑' k, rankBilT3 a q b k + a / q * ∑' k, rankBilT3 a q (q * b) k = jTheta q (-b) := by
  have hs := summable_rankBilT3 hq0 hq ha0 ha hb
  have hs' := summable_rankBilT3 hq0 hq ha0 ha (mul_ne_zero hq0 hb)
  rw [← tsum_mul_left, ← hs.tsum_add (hs'.mul_left _)]
  refine HasSum.tsum_eq ((hasSum_jTheta hq0 hq (neg_ne_zero.mpr hb)).congr_fun fun k ↦ ?_)
  have hk := ha (k - 1)
  rw [rankBilT3, rankBilT3, mul_zpow, zpow_sub_one₀ hq0, neg_eq_neg_one_mul b, mul_zpow]
  have h1 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_zpow]; norm_num
  rw [zpow_sub_one₀ hq0] at hk
  have e : (-1) ^ k * q ^ zChoose2 k * ((-1) ^ k * b ^ k) = q ^ zChoose2 k * b ^ k := by
    linear_combination (q ^ zChoose2 k * b ^ k) * h1
  have hk' : q + a * q ^ k ≠ 0 := fun h ↦ hk (by field_simp; linear_combination h)
  rw [e]
  field_simp

/-- **Entry 3.4.7 of Ramanujan's lost notebook**, multiplied by `b(−q/b)_∞`: for
`0 < ‖q‖ < 1`, `a ≠ 0` with `1 + aqᵏ ≠ 0` (`k ∈ ℤ`) and `b ≠ 0`,
`Σ_{n≥0} e_{n+1} b·b^{−n} q^{n²}(−q^{n+1}/b)_∞ + Σ_{n≥0} b(−q/b)_∞(−aq)_n(−b)_{n+1}q^{n+1}
  = (−aq)_∞/(q)_∞ · Σ_{r∈ℤ} q^{r(r−1)/2} bʳ/(1 + aq^{r−1})`, `e_n = ∏_{i<n}(a + qⁱ)⁻¹`. -/
theorem rankBil_eq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (ha0 : a ≠ 0)
    (ha : ∀ k : ℤ, 1 + a * q ^ k ≠ 0) (hb : b ≠ 0) :
    ∑' n, rankBilT1 a q b n + ∑' n, rankBilT2 a q b n =
      qPochhammerInf (-(a * q)) q / qPochhammerInf q q * ∑' k, rankBilT3 a q b k := by
  set C := qPochhammerInf (-(a * q)) q / qPochhammerInf q q
  set D : ℂ → ℂ := fun b ↦ ∑' n, rankBilT1 a q b n + ∑' n, rankBilT2 a q b n -
    C * ∑' k, rankBilT3 a q b k with hD
  have hDd : DifferentiableOn ℂ D {0}ᶜ :=
    ((differentiableOn_rankBil1 hq0 hq ha0 ha).add (differentiableOn_rankBil2 hq)).sub
      ((differentiableOn_rankBil3 hq0 hq ha0 ha).const_mul C)
  have hq3 := qPochhammerInf_self_ne_zero hq
  have hfe : ∀ d : ℂ, d ≠ 0 → (-a / q) * D (q * d) = D d := fun d hd ↦ by
    have h1 := rankBil1_feq hq0 hq ha0 ha hd
    have h2 := rankBil2_feq (a := a) hq0 hq hd
    have h3 := rankBil3_feq hq0 hq ha0 ha hd
    have hj : jTheta q (-d) = qPochhammerInf (-d) q * qPochhammerInf (-(q * d⁻¹)) q *
        qPochhammerInf q q := by
      rw [jTheta, div_neg, div_eq_mul_inv]
    simp only [hD]
    rw [hj] at h3
    have e : C * qPochhammerInf q q = qPochhammerInf (-(a * q)) q := by
      simp only [C]; field_simp
    linear_combination -h1 - h2 + C * h3 + qPochhammerInf (-d) q * qPochhammerInf (-(q * d⁻¹)) q * e
  have hcq : ∀ n : ℤ, -a / q ≠ q ^ n := fun n h ↦ ha (-(n + 1)) (by
    rw [zpow_neg, zpow_add_one₀ hq0, ← h]; field_simp; ring)
  have := eq_zero_of_mul_dilation_eq_of_ne_zpow hq0 hq hcq hDd hfe b hb
  simp only [hD] at this
  linear_combination this

end QSeries.AppellLerch
