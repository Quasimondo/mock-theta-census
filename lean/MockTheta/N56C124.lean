module

public import MockTheta.N56T292
public import MockTheta.N45C124
import Mathlib.Tactic

/-!
# v260 Corollary 124: the rate `(1/k)·log|F_k(z)| → Vol(z)/(2πh)`

Notation of v260 §0 and `N56T292.lean`: `h` odd, `0 < a < 1`, `z = e^{2πia}`, `k` even prime
to `h`, `F_k = n50_t291_Fk h k z`, `𝒲_k = 𝒲_{[h]}(T₀; p₀) = zf_W h p₀ T₀`,
`Π_k = n53_Pi a (k/h)`, `L = Vol(z)/(2πh)`.

* `n56_logPi_tendsto`: `(1/k)·log|Π_k| → L`;
* `n56_cor124_one`: (1), `limsup (1/k)·log|F_k| ≤ L`, written with `ε`;
* `n56_cor124_two`: (2), along every sequence of even `k` prime to `h` with
  `|𝒲_k| ≥ e^{−o(k)}`, `(1/k)·log|F_k| → L`; and `F_k = 𝒲_kΠ_k(1 + O(h/(dk)))` where `|𝒲_k| ≥ d`;
* `n56_cor124_three`: (3), for `h = 3` and every `0 < a < 1`;
* `n56_cor124`: **v260 Corollary 124**, (1), (2), (3) together (with the amplitude bounds of (3)
  from `N45.n45_corollary124_three`).

Text note: (2) does not follow from the statement of Theorem 292 alone (an error `C(h/k)|Π|`
can exceed `|𝒲_kΠ_k|` when `|𝒲_k|` is only `e^{−o(k)}`); it follows from the finer form of the
error in the proof of Theorem 292, `K₂(h/k)|𝒲||Π| + O(1) + O(e^{−Vol·k/(πh)}|Π|)`
(`n56_thm292_both`), which is what is used here.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N56

open MockTheta.Z2 MockTheta.N45 MockTheta.N46 MockTheta.N50 MockTheta.N53

/-- `(1/k)·log|Π(a, k/h)| → Vol(a)/(2πh)` as `k → ∞`. -/
lemma n56_logPi_tendsto {h : ℕ} (hh : 0 < h) {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    Tendsto (fun k : ℕ ↦ Real.log ‖n53_Pi a (k / h)‖ / k) atTop
      (𝓝 (n53_Vol a / (2 * π * h))) := by
  have hpi := Real.pi_pos
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  set A := ‖1 + n46_W a‖ * Real.sqrt ‖n46_W a‖ with hA
  set D := ‖1 + 2 * n46_W a‖ with hD
  have hD0 : 0 < D := norm_pos_iff.2 (n46_one_add_two_W_ne a)
  have hA0 : 0 < A := by
    have hm := n46_norm_W_mul a
    have hW0 : 0 < ‖n46_W a‖ := norm_pos_iff.2 (n46_W_ne h0 h1)
    have h1W : 0 < ‖1 + n46_W a‖ := by
      rcases (norm_nonneg (1 + n46_W a)).lt_or_eq with h | h
      · exact h
      · rw [← h, mul_zero] at hm; norm_num at hm
    positivity
  set L := n53_Vol a / (2 * π * h)
  have heq : ∀ k : ℕ, 0 < k → Real.log ‖n53_Pi a (k / h)‖ / k =
      (Real.log A + Real.log (1 / (2 * D * h)) / 2) * (1 / k) +
        Real.log k / k / 2 + L := by
    intro k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    rw [n53_norm_Pi a (by positivity), n53_kappa, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_sqrt (by positivity)]
    have : Real.log ((k : ℝ) / h / (2 * D)) = Real.log (1 / (2 * D * h)) + Real.log k := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
    rw [this]
    simp only [L]
    field_simp
    ring
  have hk : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun k : ℕ ↦ Real.log k / k) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hk
  have hinv : Tendsto (fun k : ℕ ↦ 1 / (k : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hk
  have hlim := ((hinv.const_mul (Real.log A + Real.log (1 / (2 * D * h)) / 2)).add
    (hlog.div_const 2)).add (tendsto_const_nhds (x := L))
  rw [mul_zero, zero_div, zero_add, zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact (heq k hk).symm

/-- `|Π(a, k/h)| ≥ 1` for large `k`. -/
lemma n56_Pi_ge_one {h : ℕ} (hh : 0 < h) {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    ∀ᶠ k : ℕ in atTop, 1 ≤ ‖n53_Pi a (k / h)‖ := by
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  have hk : Tendsto (fun k : ℕ ↦ (k : ℝ) / h) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hhr
  filter_upwards [hk.eventually_ge_atTop 160, eventually_gt_atTop 0] with k hk1 hk0
  have hX : (0 : ℝ) < k / h := by positivity
  refine le_trans ?_ (n56_norm_Pi_low h0 h1 hX)
  have h4 : 4 ≤ Real.sqrt ((k : ℝ) / h / 10) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hE : 1 ≤ Real.exp ((k : ℝ) / h * n53_Vol a / (2 * π)) := by
    apply Real.one_le_exp
    have := n53_vv_Vol_pos h0 h1
    positivity
  nlinarith

/-- [formalises: v260 Corollary 124 (1)]

Scope: `limsup_{k→∞} (1/k)·log|F_k(z)| ≤ Vol(z)/(2πh)` is written as: for every `ε > 0`,
`(1/k)·log|F_k(z)| ≤ Vol/(2πh) + ε` for all even `k ≥ k₁` prime to `h` (with `log 0 = 0`).
`F_k = n50_t291_Fk h k`, `Vol = n53_Vol a`. -/
theorem n56_cor124_one {h : ℕ} (hodd : Odd h) {a : ℝ} (h0 : 0 < a) (h1 : a < 1) {ε : ℝ}
    (hε : 0 < ε) : ∃ k₁ : ℕ, ∀ k : ℕ, Even k → h.Coprime k → k₁ ≤ k →
      Real.log ‖n50_t291_Fk h k (cexp (2 * π * I * a))‖ / k ≤ n53_Vol a / (2 * π * h) + ε := by
  have hpi := Real.pi_pos
  have hh := hodd.pos
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  obtain ⟨k₀, C, hC⟩ := n56_thm292 hodd h0 h1
  set L := n53_Vol a / (2 * π * h)
  have hL0 : 0 < L := div_pos (n53_vv_Vol_pos h0 h1) (by positivity)
  set B : ℝ := 2 ^ ((h - 1) / 2 + 1) + |C| * h + 1 with hB
  have hB1 : 1 ≤ B := by
    have h1' := mul_nonneg (abs_nonneg C) hhr.le
    have h2' : (0 : ℝ) ≤ 2 ^ ((h - 1) / 2 + 1) := by positivity
    simp only [hB]; linarith
  have hk : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlB : Tendsto (fun k : ℕ ↦ Real.log B / k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hk
  have hev := ((hlB.add (n56_logPi_tendsto hh h0 h1)).eventually
    (gt_mem_nhds (show 0 + L < L + ε by linarith)))
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop (max k₀ 1)))
  refine ⟨k₁, fun k hk hhk hkk ↦ ?_⟩
  obtain ⟨hb, hkm⟩ := hk₁ k hkk
  have hk0 : 0 < k := lt_of_lt_of_le (by omega) ((le_max_right _ _).trans hkm)
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk0
  have hb2 := hC k hk hhk ((le_max_left _ _).trans hkm) a ⟨le_rfl, le_rfl⟩
  set F := n50_t291_Fk h k (cexp (2 * π * I * a))
  set Wk := zf_W h (n50_t291_p0 h k) (n50_t291_T0 h k a)
  set Pm := n53_Pi a (k / h)
  have hWk : ‖Wk‖ ≤ 2 ^ ((h - 1) / 2 + 1) := by
    refine n56_norm_zfW_le h ?_ ?_
    · rw [n50_t291_p0, show -((π : ℂ) * I * k / h) = ((-(π * k / h)) : ℝ) * I by push_cast; ring]
      exact n56_norm_exp_imag _
    · rw [n50_t291_T0, show (π : ℂ) * I * (2 * a - 1) * k / h =
        ((π * (2 * a - 1) * k / h) : ℝ) * I by push_cast; ring]
      exact n56_norm_exp_imag _
  have hFB : ‖F‖ ≤ B * ‖Pm‖ := by
    have h1' := norm_le_insert' F (Wk * Pm)
    rw [norm_mul] at h1'
    have hxh : (h : ℝ) / k ≤ h := div_le_self hhr.le (by exact_mod_cast hk0)
    have : C * (h / k) * ‖Pm‖ ≤ |C| * h * ‖Pm‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc C * (h / k) ≤ |C| * (h / k) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        _ ≤ |C| * h := mul_le_mul_of_nonneg_left hxh (abs_nonneg C)
    have hP0 := norm_nonneg Pm
    calc ‖F‖ ≤ ‖Wk‖ * ‖Pm‖ + C * (h / k) * ‖Pm‖ := by linarith
      _ ≤ 2 ^ ((h - 1) / 2 + 1) * ‖Pm‖ + |C| * h * ‖Pm‖ := by gcongr
      _ ≤ B * ‖Pm‖ := by rw [hB]; nlinarith
  rcases eq_or_ne F 0 with hF | hF
  · rw [hF, norm_zero, Real.log_zero, zero_div]; linarith
  have hFp : 0 < ‖F‖ := norm_pos_iff.2 hF
  have hPp : 0 < ‖Pm‖ := by
    by_contra hc; push Not at hc
    have : ‖Pm‖ = 0 := le_antisymm hc (norm_nonneg _)
    rw [this, mul_zero] at hFB; linarith
  have hlog := Real.log_le_log hFp hFB
  rw [Real.log_mul (by positivity) hPp.ne'] at hlog
  rw [div_le_iff₀ hkr]
  have : Real.log B / k + Real.log ‖Pm‖ / k < L + ε := hb
  rw [← add_div, div_lt_iff₀ hkr] at this
  linarith

/-- [formalises: v260 Corollary 124 (2)]

Scope: "along any sequence of even `k` prime to `h` with `|𝒲_{[h]}(T₀; p₀)| ≥ e^{−o(k)}`" is a
sequence `kₙ → ∞` of such `k` with `|𝒲_{kₙ}| ≥ e^{−ε·kₙ}` eventually, for every `ε > 0`; the
second statement: for every `d > 0` there are `k₀`, `C` with
`|F_k − 𝒲_kΠ_k| ≤ C·h/(dk)·|𝒲_kΠ_k|` for all even `k ≥ k₀` prime to `h` with `|𝒲_k| ≥ d`.
`F_k = n50_t291_Fk h k`, `𝒲_k = zf_W h (n50_t291_p0 h k) (n50_t291_T0 h k a)`,
`Π_k = n53_Pi a (k/h)`, `Vol = n53_Vol a`. The first statement uses the finer error of the proof
of Theorem 292 (`n56_thm292_both`), see the module note. -/
theorem n56_cor124_two {h : ℕ} (hodd : Odd h) {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    (∀ ks : ℕ → ℕ, (∀ n, Even (ks n) ∧ h.Coprime (ks n)) → Tendsto ks atTop atTop →
      (∀ ε > 0, ∀ᶠ n in atTop, Real.exp (-(ε * ks n)) ≤
        ‖zf_W h (n50_t291_p0 h (ks n)) (n50_t291_T0 h (ks n) a)‖) →
      Tendsto (fun n ↦ Real.log ‖n50_t291_Fk h (ks n) (cexp (2 * π * I * a))‖ / ks n) atTop
        (𝓝 (n53_Vol a / (2 * π * h)))) ∧
    (∀ d > 0, ∃ k₀ : ℕ, ∃ C : ℝ, ∀ k : ℕ, Even k → h.Coprime k → k₀ ≤ k →
      d ≤ ‖zf_W h (n50_t291_p0 h k) (n50_t291_T0 h k a)‖ →
      ‖n50_t291_Fk h k (cexp (2 * π * I * a)) -
          zf_W h (n50_t291_p0 h k) (n50_t291_T0 h k a) * n53_Pi a (k / h)‖ ≤
        C * (h / (d * k)) * ‖zf_W h (n50_t291_p0 h k) (n50_t291_T0 h k a) * n53_Pi a (k / h)‖) := by
  have hpi := Real.pi_pos
  have hh := hodd.pos
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  set L := n53_Vol a / (2 * π * h) with hLdef
  have hV0 := n53_vv_Vol_pos h0 h1
  have hL0 : 0 < L := div_pos hV0 (by positivity)
  refine ⟨fun ks hks hkt hW ↦ ?_, fun d hd ↦ ?_⟩
  · obtain ⟨k₀, C, K₂, hC⟩ := n56_thm292_both hodd h0 h1
    have hkr : Tendsto (fun n ↦ (ks n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hkt
    have hPi := (n56_logPi_tendsto hh h0 h1).comp hkt
    refine tendsto_order.2 ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
    · -- the lower bound
      set ε := min ((L - l) / 2) (L / 2) with hε
      have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
      have hεL : ε ≤ L / 2 := min_le_right _ _
      have hεl : ε ≤ (L - l) / 2 := min_le_left _ _
      set BW : ℝ := 2 ^ ((h - 1) / 2 + 1)
      set DJ : ℝ := 1 / (2 * Real.sqrt 2 * Real.sin (π * a))
      have hDJ : 0 < DJ := by
        have : 0 < Real.sin (π * a) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
          (by nlinarith)
        positivity
      have hc1 : Tendsto (fun n ↦ (Real.log 4 + Real.log DJ) / (ks n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hkr
      have hc2 : Tendsto (fun n ↦ Real.log (32 * BW) / (ks n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hkr
      have hc3 : Tendsto (fun n ↦ Real.log 4 / (ks n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hkr
      have hc4 : Tendsto (fun n ↦ |K₂| * h / (ks n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hkr
      filter_upwards [hW ε hε0, hkt.eventually_ge_atTop (max k₀ 1),
        hPi.eventually (lt_mem_nhds (show L - ε / 2 < L by linarith)),
        hc1.eventually (gt_mem_nhds (show (0 : ℝ) < L / 4 by linarith)),
        hc2.eventually (gt_mem_nhds (show (0 : ℝ) < L / 2 by linarith)),
        hc3.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by linarith)),
        hc4.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))]
        with n hWn hkn hPn h1n h2n h3n h4n
      set k := ks n
      have hk0 : 0 < k := lt_of_lt_of_le (by omega) ((le_max_right _ _).trans hkn)
      have hkr0 : (0 : ℝ) < k := by exact_mod_cast hk0
      obtain ⟨-, hfine⟩ := hC k (hks n).1 (hks n).2 ((le_max_left _ _).trans hkn) a
        ⟨le_rfl, le_rfl⟩
      set F := n50_t291_Fk h k (cexp (2 * π * I * a))
      set Wk := zf_W h (n50_t291_p0 h k) (n50_t291_T0 h k a)
      set Pm := n53_Pi a (k / h)
      simp only [Function.comp] at hPn
      -- sizes
      have hlP : (L - ε / 2) * k < Real.log ‖Pm‖ := by
        rw [lt_div_iff₀ hkr0] at hPn; exact hPn
      have hPpos : 0 < ‖Pm‖ := by
        by_contra hc; push Not at hc
        have : ‖Pm‖ = 0 := le_antisymm hc (norm_nonneg _)
        rw [this, Real.log_zero] at hlP
        have : 0 < (L - ε / 2) * k := by
          apply mul_pos _ hkr0; linarith
        linarith
      have hWe : Real.exp (-(ε * k)) ≤ ‖Wk‖ := hWn
      have hWpos : 0 < ‖Wk‖ := lt_of_lt_of_le (Real.exp_pos _) hWe
      have hεk := mul_le_mul_of_nonneg_right hεL hkr0.le
      have hεk2 := mul_le_mul_of_nonneg_right hεl hkr0.le
      have hPe : Real.exp ((L - ε / 2) * k) ≤ ‖Pm‖ := by
        rw [← Real.exp_log hPpos]; exact Real.exp_le_exp.2 hlP.le
      -- (a) `K₂(h/k) ≤ 1/4`
      have hK2 : K₂ * (h / k) ≤ 1 / 4 := by
        have : |K₂| * h / k < 1 / 4 := h4n
        calc K₂ * (h / k) ≤ |K₂| * (h / k) := by gcongr; exact le_abs_self K₂
          _ = |K₂| * h / k := by ring
          _ ≤ 1 / 4 := this.le
      -- (b) `DJ ≤ |W||Π|/4`
      have hJb : DJ ≤ ‖Wk‖ * ‖Pm‖ / 4 := by
        have e1 : (Real.log 4 + Real.log DJ) < L / 4 * k := by
          rw [div_lt_iff₀ hkr0] at h1n; exact h1n
        have : Real.log (4 * DJ) ≤ -(ε * k) + (L - ε / 2) * k := by
          rw [Real.log_mul (by norm_num) hDJ.ne']
          linarith
        have h4 : 4 * DJ ≤ Real.exp (-(ε * k)) * Real.exp ((L - ε / 2) * k) := by
          rw [← Real.exp_add, ← Real.exp_log (show 0 < 4 * DJ by positivity)]
          exact Real.exp_le_exp.2 this
        have := mul_le_mul hWe hPe (by positivity) hWpos.le
        linarith
      -- (c) `8·BW·e^{−Vol·X/π}|Π| ≤ |W||Π|/4`
      have hDb : 8 * BW * Real.exp (-(n53_Vol a * (k / h) / π)) * ‖Pm‖ ≤ ‖Wk‖ * ‖Pm‖ / 4 := by
        have hVX : n53_Vol a * (k / h) / π = 2 * L * k := by
          rw [hLdef]; field_simp
        rw [hVX]
        have e2 : Real.log (32 * BW) < L / 2 * k := by
          rw [div_lt_iff₀ hkr0] at h2n; exact h2n
        have h32 : 0 < 32 * BW := by positivity
        have : 32 * BW * Real.exp (-(2 * L * k)) ≤ Real.exp (-(ε * k)) := by
          rw [← Real.exp_log h32, ← Real.exp_add]
          apply Real.exp_le_exp.2
          have := mul_pos hL0 hkr0
          linarith
        have := mul_le_mul_of_nonneg_right (this.trans hWe) hPpos.le
        nlinarith
      -- the lower bound for `|F|`
      have hF : ‖Wk‖ * ‖Pm‖ / 4 ≤ ‖F‖ := by
        have h1' := norm_sub_norm_le (Wk * Pm) F
        rw [norm_mul, norm_sub_rev] at h1'
        have : K₂ * (h / k) * ‖Wk‖ * ‖Pm‖ ≤ ‖Wk‖ * ‖Pm‖ / 4 := by
          have := mul_le_mul_of_nonneg_right hK2 (mul_nonneg hWpos.le hPpos.le)
          nlinarith
        linarith
      have hFpos : 0 < ‖F‖ := lt_of_lt_of_le (by positivity) hF
      have hlog := Real.log_le_log (by positivity) hF
      rw [Real.log_div (by positivity) (by norm_num), Real.log_mul hWpos.ne' hPpos.ne'] at hlog
      have e3 : Real.log 4 < ε / 2 * k := by
        rw [div_lt_iff₀ hkr0] at h3n; exact h3n
      rw [lt_div_iff₀ hkr0]
      have hWl : -(ε * k) ≤ Real.log ‖Wk‖ := by
        rw [← Real.log_exp (-(ε * k))]; exact Real.log_le_log (Real.exp_pos _) hWe
      linarith
    · -- the upper bound
      obtain ⟨k₁, hk₁⟩ := n56_cor124_one hodd h0 h1 (show 0 < (u - L) / 2 by linarith)
      filter_upwards [hkt.eventually_ge_atTop k₁] with n hn
      have := hk₁ (ks n) (hks n).1 (hks n).2 hn
      linarith
  · obtain ⟨k₀, C, hC⟩ := n56_thm292 hodd h0 h1
    refine ⟨k₀, |C|, fun k hk hhk hkk hdW ↦ ?_⟩
    refine (hC k hk hhk hkk a ⟨le_rfl, le_rfl⟩).trans ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    have hkr : (0 : ℝ) < k := by exact_mod_cast hk0
    rw [norm_mul]
    set P := ‖n53_Pi a (k / h)‖
    set Wn := ‖zf_W h (n50_t291_p0 h k) (n50_t291_T0 h k a)‖
    have hP : 0 ≤ P := norm_nonneg _
    have hq : 0 ≤ |C| * (h / (d * k)) := by positivity
    calc C * (h / k) * P ≤ |C| * (h / k) * P := by
          gcongr; exact le_abs_self C
      _ = |C| * (h / (d * k)) * (d * P) := by field_simp
      _ ≤ |C| * (h / (d * k)) * (Wn * P) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdW hP) hq

/-- [formalises: v260 Corollary 124 (3)]

Scope: `h = 3`, `0 < a < 1` (`z ≠ 1` on the circle), `k` even prime to 3. "`F_k = 𝒲Π(1 + O(1/k))`"
is `|F_k − 𝒲_kΠ_k| ≤ (C/k)|𝒲_kΠ_k|` for `k ≥ k₀`; the limit is along every sequence of even
`k → ∞` prime to 3. The amplitude bounds `√3 − 1 ≤ |𝒲_{[3]}| ≤ √3 + 1` are
`N45.n45_corollary124_three`. -/
theorem n56_cor124_three {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    (∃ k₀ : ℕ, ∃ C : ℝ, ∀ k : ℕ, Even k → (3 : ℕ).Coprime k → k₀ ≤ k →
      ‖n50_t291_Fk 3 k (cexp (2 * π * I * a)) -
          zf_W 3 (n50_t291_p0 3 k) (n50_t291_T0 3 k a) * n53_Pi a (k / 3)‖ ≤
        C / k * ‖zf_W 3 (n50_t291_p0 3 k) (n50_t291_T0 3 k a) * n53_Pi a (k / 3)‖) ∧
    (∀ ks : ℕ → ℕ, (∀ n, Even (ks n) ∧ (3 : ℕ).Coprime (ks n)) → Tendsto ks atTop atTop →
      Tendsto (fun n ↦ Real.log ‖n50_t291_Fk 3 (ks n) (cexp (2 * π * I * a))‖ / ks n) atTop
        (𝓝 (n53_Vol a / (6 * π)))) := by
  have hodd : Odd 3 := by decide
  have hs3 : 0 < Real.sqrt 3 - 1 := by
    have : (1 : ℝ) < Real.sqrt 3 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hamp : ∀ k : ℕ, Even k → (3 : ℕ).Coprime k →
      Real.sqrt 3 - 1 ≤ ‖zf_W 3 (n50_t291_p0 3 k) (n50_t291_T0 3 k a)‖ := by
    intro k hk hhk
    have hT : ‖n50_t291_T0 3 k a‖ = 1 := by
      rw [n50_t291_T0, show (π : ℂ) * I * (2 * a - 1) * k / (3 : ℕ) =
        ((π * (2 * a - 1) * k / 3) : ℝ) * I by push_cast; ring]
      exact n56_norm_exp_imag _
    exact (n45_corollary124_three (n50_t291_p0_prim hodd hk hhk) hT).2.2.1
  obtain ⟨h2a, h2b⟩ := n56_cor124_two hodd h0 h1
  refine ⟨?_, fun ks hks hkt ↦ ?_⟩
  · obtain ⟨k₀, C, hC⟩ := h2b (Real.sqrt 3 - 1) hs3
    refine ⟨k₀, C * (3 / (Real.sqrt 3 - 1)), fun k hk hhk hkk ↦ ?_⟩
    refine (hC k hk hhk hkk (hamp k hk hhk)).trans (le_of_eq ?_)
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    have hkr : (0 : ℝ) < k := by exact_mod_cast hk0
    push_cast
    field_simp
  · have h := h2a ks hks hkt fun ε hε ↦ ?_
    · convert h using 2; push_cast; ring
    have hkr : Tendsto (fun n ↦ (ks n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hkt
    filter_upwards [hkr.eventually_ge_atTop (-(Real.log (Real.sqrt 3 - 1)) / ε)] with n hn
    refine le_trans ?_ (hamp (ks n) (hks n).1 (hks n).2)
    rw [div_le_iff₀ hε] at hn
    rw [← Real.exp_log hs3]
    exact Real.exp_le_exp.2 (by linarith)

/-- [formalises: v260 Corollary 124]

Scope: as in `n56_cor124_one`, `n56_cor124_two`, `n56_cor124_three` (the amplitude bounds of (3)
are `N45.n45_corollary124_three`, the case `h = 3` of `|𝒲_{[3]}|` for both primitive cube roots
and `|T| = 1`); `0 < a < 1`, `h` odd, `k` even prime to `h`. -/
theorem n56_cor124 {h : ℕ} (hodd : Odd h) {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    (∀ ε > 0, ∃ k₁ : ℕ, ∀ k : ℕ, Even k → h.Coprime k → k₁ ≤ k →
      Real.log ‖n50_t291_Fk h k (cexp (2 * π * I * a))‖ / k ≤ n53_Vol a / (2 * π * h) + ε) ∧
    ((∀ ks : ℕ → ℕ, (∀ n, Even (ks n) ∧ h.Coprime (ks n)) → Tendsto ks atTop atTop →
      (∀ ε > 0, ∀ᶠ n in atTop, Real.exp (-(ε * ks n)) ≤
        ‖zf_W h (n50_t291_p0 h (ks n)) (n50_t291_T0 h (ks n) a)‖) →
      Tendsto (fun n ↦ Real.log ‖n50_t291_Fk h (ks n) (cexp (2 * π * I * a))‖ / ks n) atTop
        (𝓝 (n53_Vol a / (2 * π * h)))) ∧
    (∀ d > 0, ∃ k₀ : ℕ, ∃ C : ℝ, ∀ k : ℕ, Even k → h.Coprime k → k₀ ≤ k →
      d ≤ ‖zf_W h (n50_t291_p0 h k) (n50_t291_T0 h k a)‖ →
      ‖n50_t291_Fk h k (cexp (2 * π * I * a)) -
          zf_W h (n50_t291_p0 h k) (n50_t291_T0 h k a) * n53_Pi a (k / h)‖ ≤
        C * (h / (d * k)) *
          ‖zf_W h (n50_t291_p0 h k) (n50_t291_T0 h k a) * n53_Pi a (k / h)‖)) ∧
    (∀ p T : ℂ, IsPrimitiveRoot p 3 → ‖T‖ = 1 →
      zf_W 3 p T = 1 - T * (p ^ 2 * (1 - p)) ∧ ‖p ^ 2 * (1 - p)‖ = √3 ∧
      √3 - 1 ≤ ‖zf_W 3 p T‖ ∧ ‖zf_W 3 p T‖ ≤ √3 + 1) ∧
    (∃ k₀ : ℕ, ∃ C : ℝ, ∀ k : ℕ, Even k → (3 : ℕ).Coprime k → k₀ ≤ k →
      ‖n50_t291_Fk 3 k (cexp (2 * π * I * a)) -
          zf_W 3 (n50_t291_p0 3 k) (n50_t291_T0 3 k a) * n53_Pi a (k / 3)‖ ≤
        C / k * ‖zf_W 3 (n50_t291_p0 3 k) (n50_t291_T0 3 k a) * n53_Pi a (k / 3)‖) ∧
    (∀ ks : ℕ → ℕ, (∀ n, Even (ks n) ∧ (3 : ℕ).Coprime (ks n)) → Tendsto ks atTop atTop →
      Tendsto (fun n ↦ Real.log ‖n50_t291_Fk 3 (ks n) (cexp (2 * π * I * a))‖ / ks n) atTop
        (𝓝 (n53_Vol a / (6 * π)))) :=
  ⟨fun _ hε ↦ n56_cor124_one hodd h0 h1 hε, n56_cor124_two hodd h0 h1,
    fun _ _ hp hT ↦ n45_corollary124_three hp hT,
    (n56_cor124_three h0 h1).1, (n56_cor124_three h0 h1).2⟩

end MockTheta.N56
