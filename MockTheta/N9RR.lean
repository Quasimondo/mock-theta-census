module

public import MockTheta.N9Theta
public import QSeries.Analytic.RogersRamanujanEval
public import QSeries.Analytic.RootOfUnityLower
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# v236 Corollary 101: the Rogers–Ramanujan functions near a root of unity

`G(q) = Σ q^{n²}/(q; q)_n`, `H(q) = Σ q^{n²+n}/(q; q)_n`, `ζ` a primitive `m`-th root of unity,
`Q = ζe^{−t}`.

* `n9_rr_GH_gen`: for every `κ > π²/(6m²)` there is `C` with
  `|G(Q)|, |H(Q)| ≤ C e^{κ/t}` for `0 < t ≤ 1`;
* `n9_rr_G_bound`, `n9_rr_H_bound`: `|G(Q)|, |H(Q)| ≤ C e^{π²/(5m²t)}`;
* `n9_rr_decay_G`, `n9_rr_decay_H`: `θ₄(rζ)G(rζ) → 0`, `θ₄(rζ)H(rζ) → 0` as `r → 1⁻` for `m` odd
  (the two limits that the proof of Corollary 101 takes from the bounds for `θ₄`, `G`, `H`);
* `n9_rr_hG_false`: the bound `|G(e^{−t})| ≤ C e^{π²/(60t)}` (the hypothesis `hG` of
  `N6.n6_c101_a` at `m = 1`) is false.

The proof of the bounds: by Bailey's lemma `G(Q) = (Q; Q)_∞⁻¹ Σ_r Q^{r²} αt₁ Q r` and
`H(Q) = (1 − Q)(Q; Q)_∞⁻¹ Σ_r Q^{r+r²} αt₂ Q r` (`QSeries.Analytic.hasSum_rr_first_bailey`,
`hasSum_rr_second_bailey`), the sums are `O(1/(1 − |Q|)²)`, and
`|(Q; Q)_∞| ≥ e^{−π²/(6m²t)}(1 − e^{−t})^{C_m}` (`norm_qPochhammerInf_self_ge`).

The exponent `π²/(60m²t)` of the text of Corollary 101 is not correct: the true order is
`e^{π²/(15m²t)}` (in the modular variable `q₁ = e^{−4π²/(m²t)}` it is `q₁^{−1/60}`); for `m = 1`
this is `n9_rr_hG_false`. Any exponent below `π²/(4m²t)` suffices for the corollary.
-/

@[expose] public section

open Complex Filter Topology Finset
open scoped QTheory Real

noncomputable section

namespace MockTheta.N9

open N6 QSeries.Analytic

/-! ### Real estimates -/

/-- For `0 < t ≤ 1`: `1/(1 − e^{−t}) ≤ 2/t` and
`exp(A − c·log(1 − e^{−t})) ≤ e^A (2/t)^{⌈c⌉}`. -/
lemma n9_rr_real {c t : ℝ} (hc : 0 ≤ c) (ht : 0 < t) (ht1 : t ≤ 1) (A : ℝ) :
    1 / (1 - Real.exp (-t)) ≤ 2 / t ∧
      Real.exp (A - c * Real.log (1 - Real.exp (-t))) ≤ Real.exp A * (2 / t) ^ ⌈c⌉₊ := by
  set u := 1 - Real.exp (-t) with hu
  have hu0 : 0 < u := by
    have : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have h1 : 1 / u ≤ 2 / t := by
    refine (one_div_one_sub_exp_neg_le ht).trans ?_
    rw [show (2 : ℝ) / t = 1 / t + 1 / t by ring]
    have : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
    linarith
  refine ⟨h1, ?_⟩
  have h2 : t / 2 ≤ u := by
    have := (div_le_div_iff₀ hu0 ht).1 h1
    linarith
  set L := Real.log (2 / t) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ ht]; linarith)
  have h3 : -L ≤ Real.log u := by
    have h4 : Real.log (t / 2) = -L := by
      rw [hL, ← Real.log_inv, inv_div]
    rw [← h4]
    exact Real.log_le_log (by positivity) h2
  have hN : c ≤ (⌈c⌉₊ : ℝ) := Nat.le_ceil c
  have h5 : A - c * Real.log u ≤ A + (⌈c⌉₊ : ℝ) * L := by
    nlinarith [mul_le_mul_of_nonneg_left h3 hc, mul_le_mul_of_nonneg_right hN hL0]
  refine (Real.exp_le_exp.2 h5).trans (le_of_eq ?_)
  rw [Real.exp_add, Real.exp_nat_mul, hL, Real.exp_log (by positivity)]

/-- `(2/t)^K ≤ K!(2/δ)^K e^{δ/t}` for `t, δ > 0`. -/
lemma n9_rr_absorb (K : ℕ) {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) :
    (2 / t) ^ K ≤ (K.factorial : ℝ) * (2 / δ) ^ K * Real.exp (δ / t) := by
  have h := Real.pow_div_factorial_le_exp (x := δ / t) (by positivity) K
  have hK : (0 : ℝ) < K.factorial := by exact_mod_cast K.factorial_pos
  rw [div_le_iff₀ hK] at h
  have e : (2 / t) ^ K = (2 / δ) ^ K * (δ / t) ^ K := by
    rw [← mul_pow]
    congr 1
    field_simp
  rw [e]
  have h2 : (0 : ℝ) ≤ (2 / δ) ^ K := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h h2]

/-! ### The bounds for `G`, `H` -/

/-- `|G(Q)|, |H(Q)| ≤ 2e^{π²/(6m²t)}(2/t)^{⌈C_m⌉+2}` for `Q = ζe^{−t}`, `0 < t ≤ 1`. -/
lemma n9_rr_GH_raw {m : ℕ} (hm0 : 0 < m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖n6_c101_G (ζ * (Real.exp (-t) : ℂ))‖ ≤
        2 * Real.exp (π ^ 2 / (6 * m ^ 2 * t)) * (2 / t) ^ (⌈rootGapConst m⌉₊ + 2) ∧
      ‖n6_c101_H (ζ * (Real.exp (-t) : ℂ))‖ ≤
        2 * Real.exp (π ^ 2 / (6 * m ^ 2 * t)) * (2 / t) ^ (⌈rootGapConst m⌉₊ + 2) := by
  set r := Real.exp (-t) with hr
  set Q : ℂ := ζ * (r : ℂ) with hQdef
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hQn : ‖Q‖ = r := by
    rw [hQdef, norm_mul, hζ.norm'_eq_one hm0.ne', one_mul, Complex.norm_real,
      Real.norm_of_nonneg hr0.le]
  have hQ : ‖Q‖ < 1 := hQn ▸ hr1
  set A := π ^ 2 / (6 * m ^ 2 * t) with hA
  set N := ⌈rootGapConst m⌉₊ with hN
  obtain ⟨h1, h2⟩ := n9_rr_real (rootGapConst_nonneg m) ht ht1 A
  have hP := norm_qPochhammerInf_self_ge hm0 hζ ht
  have hP0 : 0 < ‖qPochhammerInf Q Q‖ := (Real.exp_pos _).trans_le hP
  have hPinv : ‖qPochhammerInf Q Q‖⁻¹ ≤ Real.exp A * (2 / t) ^ N := by
    refine (inv_anti₀ (Real.exp_pos _) hP).trans ?_
    rw [← Real.exp_neg]
    refine le_trans (le_of_eq ?_) h2
    congr 1
    ring
  have hx1 : (1 : ℝ) ≤ 2 / t := by rw [le_div_iff₀ ht]; linarith
  have hx0 : (0 : ℝ) ≤ 2 / t := by positivity
  have hpN : (0 : ℝ) ≤ Real.exp A * (2 / t) ^ N := by positivity
  have hu0 : 0 < 1 - r := by linarith
  have hinv : (1 - r)⁻¹ ≤ 2 / t := by rwa [one_div] at h1
  have hinv0 : 0 ≤ (1 - r)⁻¹ := inv_nonneg.2 hu0.le
  constructor
  · have hG := norm_rr_first_le hQ
    rw [hQn] at hG
    have e : n6_c101_G Q = ∑' j : ℕ, Q ^ j ^ 2 / (Q; Q)_j := rfl
    rw [e]
    refine hG.trans ?_
    calc ‖qPochhammerInf Q Q‖⁻¹ * (2 / (1 - r))
        ≤ (Real.exp A * (2 / t) ^ N) * (2 * (2 / t)) := by
          refine mul_le_mul hPinv ?_ (by positivity) hpN
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hinv (by norm_num)
      _ = 2 * Real.exp A * (2 / t) ^ (N + 1) := by ring
      _ ≤ 2 * Real.exp A * (2 / t) ^ (N + 2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (by omega)) (by positivity)
  · have hH := norm_rr_second_le hQ
    rw [hQn] at hH
    have e : n6_c101_H Q = ∑' j : ℕ, Q ^ (j ^ 2 + j) / (Q; Q)_j := rfl
    rw [e]
    refine hH.trans ?_
    calc ‖qPochhammerInf Q Q‖⁻¹ * (2 * ((1 - r)⁻¹ * (1 - r)⁻¹))
        ≤ (Real.exp A * (2 / t) ^ N) * (2 * ((2 / t) * (2 / t))) := by
          refine mul_le_mul hPinv ?_ (by positivity) hpN
          exact mul_le_mul_of_nonneg_left (mul_le_mul hinv hinv hinv0 hx0) (by norm_num)
      _ = 2 * Real.exp A * (2 / t) ^ (N + 2) := by ring

/-- **The Rogers–Ramanujan functions near a root of unity**: for a primitive `m`-th root of
unity `ζ` and every `κ > π²/(6m²)` there is `C` with `|G(ζe^{−t})|, |H(ζe^{−t})| ≤ C e^{κ/t}`
for `0 < t ≤ 1`. -/
theorem n9_rr_GH_gen {m : ℕ} (hm0 : 0 < m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {κ : ℝ}
    (hκ : π ^ 2 / (6 * m ^ 2) < κ) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖n6_c101_G (ζ * (Real.exp (-t) : ℂ))‖ ≤ C * Real.exp (κ / t) ∧
      ‖n6_c101_H (ζ * (Real.exp (-t) : ℂ))‖ ≤ C * Real.exp (κ / t) := by
  set δ := κ - π ^ 2 / (6 * m ^ 2) with hδ
  have hδ0 : 0 < δ := sub_pos.2 hκ
  set K := ⌈rootGapConst m⌉₊ + 2 with hK
  refine ⟨2 * ((K.factorial : ℝ) * (2 / δ) ^ K), fun t ht ht1 ↦ ?_⟩
  obtain ⟨hG, hH⟩ := n9_rr_GH_raw hm0 hζ ht ht1
  have hab := n9_rr_absorb K hδ0 ht
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hexp : Real.exp (π ^ 2 / (6 * m ^ 2 * t)) * Real.exp (δ / t) = Real.exp (κ / t) := by
    rw [← Real.exp_add]
    congr 1
    rw [hδ]
    field_simp
    ring
  have hbound : 2 * Real.exp (π ^ 2 / (6 * m ^ 2 * t)) * (2 / t) ^ K ≤
      2 * ((K.factorial : ℝ) * (2 / δ) ^ K) * Real.exp (κ / t) := by
    rw [← hexp]
    have h0 : 0 ≤ 2 * Real.exp (π ^ 2 / (6 * m ^ 2 * t)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hab h0]
  exact ⟨hG.trans hbound, hH.trans hbound⟩

lemma n9_rr_isPrimitiveRoot {m h : ℕ} (hm0 : 0 < m) (hh : h.Coprime m) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m))) : IsPrimitiveRoot ζ m :=
  hζ ▸ Complex.isPrimitiveRoot_exp_of_coprime h m hm0.ne' hh

/-- `|G(ζe^{−t})|, |H(ζe^{−t})| ≤ C e^{π²/(5m²t)}` for `0 < t ≤ 1`. -/
lemma n9_rr_GH_fifth {m h : ℕ} (hm0 : 0 < m) (hh : h.Coprime m) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m))) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖n6_c101_G (ζ * (Real.exp (-t) : ℂ))‖ ≤ C * Real.exp (π ^ 2 / (5 * m ^ 2 * t)) ∧
      ‖n6_c101_H (ζ * (Real.exp (-t) : ℂ))‖ ≤ C * Real.exp (π ^ 2 / (5 * m ^ 2 * t)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hκ : π ^ 2 / (6 * (m : ℝ) ^ 2) < π ^ 2 / (5 * (m : ℝ) ^ 2) := by
    apply div_lt_div_of_pos_left (by positivity) (by positivity)
    nlinarith [sq_pos_of_pos hm']
  obtain ⟨C, hC⟩ := n9_rr_GH_gen hm0 (n9_rr_isPrimitiveRoot hm0 hh hζ) hκ
  refine ⟨C, fun t ht ht1 ↦ ?_⟩
  have e : π ^ 2 / (5 * (m : ℝ) ^ 2 * t) = π ^ 2 / (5 * (m : ℝ) ^ 2) / t := by
    rw [div_div]
  rw [e]
  exact hC t ht ht1

/-- **The bound for `G` near a root of unity** (in place of the hypothesis `hG` of
`N6.n6_c101_a`, whose exponent `π²/(60m²t)` is too small, see `n9_rr_hG_false`):
`|G(ζe^{−t})| ≤ C e^{π²/(5m²t)}` for `0 < t < 1`, `ζ = e^{2πih/m}`, `gcd(h, m) = 1`. -/
theorem n9_rr_G_bound {m h : ℕ} (hm0 : 0 < m) (hh : h.Coprime m) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m))) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      ‖n6_c101_G (ζ * (Real.exp (-t) : ℂ))‖ ≤ C * Real.exp (π ^ 2 / (5 * m ^ 2 * t)) := by
  obtain ⟨C, hC⟩ := n9_rr_GH_fifth hm0 hh hζ
  exact ⟨C, 1, one_pos, fun t ht ht1 ↦ (hC t ht ht1.le).1⟩

/-- **The bound for `H` near a root of unity** (in place of the hypothesis `hH` of
`N6.n6_c101_a`): `|H(ζe^{−t})| ≤ C e^{π²/(5m²t)}` for `0 < t < 1`. -/
theorem n9_rr_H_bound {m h : ℕ} (hm0 : 0 < m) (hh : h.Coprime m) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m))) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      ‖n6_c101_H (ζ * (Real.exp (-t) : ℂ))‖ ≤ C * Real.exp (π ^ 2 / (5 * m ^ 2 * t)) := by
  obtain ⟨C, hC⟩ := n9_rr_GH_fifth hm0 hh hζ
  exact ⟨C, 1, one_pos, fun t ht ht1 ↦ (hC t ht ht1.le).2⟩

/-! ### Exponential decay of `θ₄·G`, `θ₄·H` -/

/-- From `|A(ζe^{−t})| ≤ C t^{−1/2} e^{−π²/(4m²t)}` and `|B(ζe^{−t})| ≤ C e^{π²/(5m²t)}`:
`A(rζ)B(rζ) → 0` as `r → 1⁻` (`N6.n6_c101_decay` with the exponent `1/5` in place of `1/60`). -/
lemma n9_rr_decay {m : ℕ} (hm0 : 0 < m) (ζ : ℂ) (A B : ℂ → ℂ)
    (hA : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      ‖A (ζ * (Real.exp (-t) : ℂ))‖ ≤
        C * t ^ (-(1 / 2 : ℝ)) * Real.exp (-(π ^ 2 / (4 * m ^ 2 * t))))
    (hB : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      ‖B (ζ * (Real.exp (-t) : ℂ))‖ ≤ C * Real.exp (π ^ 2 / (5 * m ^ 2 * t))) :
    Tendsto (fun r : ℝ ↦ A (r * ζ) * B (r * ζ)) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨C₁, t₁, ht₁, h₁⟩ := hA
  obtain ⟨C₂, t₂, ht₂, h₂⟩ := hB
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  set b : ℝ := π ^ 2 / (20 * m ^ 2) with hbdef
  have hb : 0 < b := by positivity
  have hx : Tendsto (fun t : ℝ ↦ t⁻¹ ^ (1 / 2 : ℝ) * Real.exp (-b * t⁻¹)) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) b hb).comp tendsto_inv_nhdsGT_zero
  have hg : Tendsto (fun t : ℝ ↦ A (ζ * (Real.exp (-t) : ℂ)) * B (ζ * (Real.exp (-t) : ℂ)))
      (𝓝[>] 0) (𝓝 0) := by
    have hlim := hx.const_mul (|C₁| * |C₂|)
    rw [mul_zero] at hlim
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Ioo_mem_nhdsGT (lt_min ht₁ ht₂)] with t ht
    have ht0 : 0 < t := ht.1
    have hta := h₁ t ht0 (ht.2.trans_le (min_le_left _ _))
    have htb := h₂ t ht0 (ht.2.trans_le (min_le_right _ _))
    set E₁ := Real.exp (-(π ^ 2 / (4 * m ^ 2 * t)))
    set E₂ := Real.exp (π ^ 2 / (5 * m ^ 2 * t))
    have hT : t ^ (-(1 / 2 : ℝ)) = t⁻¹ ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_neg ht0.le, Real.inv_rpow ht0.le]
    have hE : E₁ * E₂ = Real.exp (-b * t⁻¹) := by
      rw [← Real.exp_add]
      congr 1
      rw [hbdef]
      field_simp
      ring
    have hA' : ‖A (ζ * (Real.exp (-t) : ℂ))‖ ≤ |C₁| * t ^ (-(1 / 2 : ℝ)) * E₁ := by
      refine hta.trans ?_
      gcongr
      exact le_abs_self _
    have hB' : ‖B (ζ * (Real.exp (-t) : ℂ))‖ ≤ |C₂| * E₂ := by
      refine htb.trans ?_
      gcongr
      exact le_abs_self _
    rw [norm_mul]
    calc ‖A (ζ * (Real.exp (-t) : ℂ))‖ * ‖B (ζ * (Real.exp (-t) : ℂ))‖
        ≤ (|C₁| * t ^ (-(1 / 2 : ℝ)) * E₁) * (|C₂| * E₂) :=
          mul_le_mul hA' hB' (norm_nonneg _) (by positivity)
      _ = |C₁| * |C₂| * (t⁻¹ ^ (1 / 2 : ℝ) * Real.exp (-b * t⁻¹)) := by
          rw [← hE, hT]; ring
  have hlog : Tendsto (fun r : ℝ ↦ -Real.log r) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Tendsto (fun r : ℝ ↦ -Real.log r) (𝓝 1) (𝓝 0) := by
        simpa using (Real.continuousAt_log one_ne_zero).tendsto.neg
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT one_pos] with r hr
      exact neg_pos.2 (Real.log_neg hr.1 hr.2)
  refine (hg.comp hlog).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with r hr
  simp only [Function.comp, neg_neg, Real.exp_log hr.1, mul_comm ζ]

/-- **`θ₄(rζ)G(rζ) → 0` as `r → 1⁻`** for `ζ = e^{2πih/m}`, `m` odd, `gcd(h, m) = 1`: the
limit that the proof of Corollary 101 (a) uses for `φ₀`, `f₀` (in `N6.n6_c101_a` it is
`n6_c101_decay … hθ hG`). -/
theorem n9_rr_decay_G {m h : ℕ} (hm : Odd m) (hh : h.Coprime m) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m))) :
    Tendsto (fun r : ℝ ↦ n6_c101_theta4 (r * ζ) * n6_c101_G (r * ζ)) (𝓝[<] 1) (𝓝 0) :=
  n9_rr_decay hm.pos ζ _ _ (n9_th4_bound hm hh hζ) (n9_rr_G_bound hm.pos hh hζ)

/-- **`θ₄(rζ)H(rζ) → 0` as `r → 1⁻`** for `ζ = e^{2πih/m}`, `m` odd, `gcd(h, m) = 1`: the
limit that the proof of Corollary 101 (a) uses for `φ₁`, `f₁`. -/
theorem n9_rr_decay_H {m h : ℕ} (hm : Odd m) (hh : h.Coprime m) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m))) :
    Tendsto (fun r : ℝ ↦ n6_c101_theta4 (r * ζ) * n6_c101_H (r * ζ)) (𝓝[<] 1) (𝓝 0) :=
  n9_rr_decay hm.pos ζ _ _ (n9_th4_bound hm hh hζ) (n9_rr_H_bound hm.pos hh hζ)

/-! ### The exponent `π²/(60m²t)` is too small -/

lemma n9_rr_qPochhammer_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) : 0 < (q; q)_n := by
  rw [qPochhammer]
  refine prod_pos fun i _ ↦ sub_pos.2 ?_
  rw [← pow_succ']
  exact pow_lt_one₀ hq0.le hq1 (by omega)

/-- For real `0 < q < 1`: `G(q) ≥ q^{n²}/(q; q)_n` for every `n`. -/
lemma n9_rr_G_real_ge {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    q ^ n ^ 2 / (q; q)_n ≤ ‖n6_c101_G (q : ℂ)‖ := by
  have hqn : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have hs : Summable fun j : ℕ ↦ q ^ j ^ 2 / (q; q)_j := (hasSum_rr_first_bailey hqn).1.summable
  have hnn : ∀ j : ℕ, 0 ≤ q ^ j ^ 2 / (q; q)_j := fun j ↦
    div_nonneg (pow_nonneg hq0.le _) (n9_rr_qPochhammer_pos hq0 hq1 j).le
  have e : n6_c101_G (q : ℂ) = ((∑' j : ℕ, q ^ j ^ 2 / (q; q)_j : ℝ) : ℂ) := by
    rw [n6_c101_G, Complex.ofReal_tsum]
    refine tsum_congr fun j ↦ ?_
    simp [qPochhammer]
  rw [e, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg hnn)]
  exact hs.le_tsum n fun j _ ↦ hnn j

/-- **The hypothesis `hG` of `N6.n6_c101_a` is false for `m = 1`**: there are no `C`, `t₀` with
`|G(e^{−t})| ≤ C e^{π²/(60t)}` for `0 < t < t₀` (in fact `G(e^{−t}) ≥ e^{3/(16t)}` at
`t = 1/(4n)`, and `3/16 > π²/60`). -/
theorem n9_rr_hG_false (h : ℕ) {ζ : ℂ} (hζ : ζ = cexp (2 * π * I * (h / (1 : ℕ)))) :
    ¬ ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      ‖n6_c101_G (ζ * (Real.exp (-t) : ℂ))‖ ≤
        C * Real.exp (π ^ 2 / (60 * ((1 : ℕ) : ℝ) ^ 2 * t)) := by
  rintro ⟨C, t₀, ht₀, hC⟩
  have hζ1 : ζ = 1 := by
    rw [hζ, Nat.cast_one, div_one, mul_comm]
    exact Complex.exp_nat_mul_two_pi_mul_I h
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / t₀) (12 * |C|))
  have hn1 : 1 / t₀ < n := (le_max_left _ _).trans_lt hn
  have hn2 : 12 * |C| < n := (le_max_right _ _).trans_lt hn
  have hn0 : (0 : ℝ) < n := (by positivity : (0 : ℝ) < 1 / t₀).trans hn1
  set t : ℝ := 1 / (4 * n) with ht
  have ht0 : 0 < t := by positivity
  have htn : (n : ℝ) * t = 1 / 4 := by rw [ht]; field_simp
  have htt : t < t₀ := by
    rw [div_lt_iff₀ ht₀] at hn1
    have : t₀ * t < t₀ * t₀ := by nlinarith
    exact lt_of_mul_lt_mul_left this ht₀.le
  have hb := hC t ht0 htt
  rw [hζ1, one_mul, Nat.cast_one, one_pow, mul_one] at hb
  set q := Real.exp (-t) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hlow := n9_rr_G_real_ge hq0 hq1 n
  have hPpos := n9_rr_qPochhammer_pos hq0 hq1 n
  have hP : (q; q)_n ≤ (1 / 4 : ℝ) ^ n := by
    rw [qPochhammer]
    calc ∏ i ∈ range n, (1 - q * q ^ i) ≤ ∏ _i ∈ range n, (1 / 4 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) fun i hi ↦ ?_
          · rw [← pow_succ']
            exact sub_nonneg.2 (pow_le_one₀ hq0.le hq1.le)
          · rw [← pow_succ', hq, ← Real.exp_nat_mul]
            have hi' : ((i + 1 : ℕ) : ℝ) ≤ n := by
              exact_mod_cast Nat.succ_le_of_lt (mem_range.1 hi)
            have h1 := Real.add_one_le_exp (((i + 1 : ℕ) : ℝ) * -t)
            have h2 : ((i + 1 : ℕ) : ℝ) * t ≤ 1 / 4 := by
              rw [← htn]
              exact mul_le_mul_of_nonneg_right hi' ht0.le
            linarith
      _ = (1 / 4 : ℝ) ^ n := by rw [prod_const, card_range]
  have hqn : q ^ n ^ 2 = Real.exp (-(n / 4 : ℝ)) := by
    rw [hq, ← Real.exp_nat_mul]
    congr 1
    push_cast
    nlinarith
  have h4 : (1 / 4 : ℝ) ^ n ≤ Real.exp (-(n : ℝ)) := by
    rw [show -(n : ℝ) = (n : ℝ) * (-1) by ring, Real.exp_nat_mul]
    refine pow_le_pow_left₀ (by norm_num) ?_ n
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_three])
  have h3 : Real.exp (3 * n / 4) ≤ q ^ n ^ 2 / (q; q)_n := by
    rw [le_div_iff₀ hPpos, hqn]
    calc Real.exp (3 * n / 4) * (q; q)_n ≤ Real.exp (3 * n / 4) * Real.exp (-(n : ℝ)) :=
          mul_le_mul_of_nonneg_left (hP.trans h4) (Real.exp_pos _).le
      _ = Real.exp (-(n / 4 : ℝ)) := by
          rw [← Real.exp_add]
          congr 1
          ring
  have hpi : π ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have h5 : π ^ 2 / (60 * t) ≤ 2 * n / 3 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h6 : C * Real.exp (π ^ 2 / (60 * t)) ≤ |C| * Real.exp (2 * n / 3) :=
    mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 h5) (Real.exp_pos _).le (abs_nonneg C)
  have h7 : Real.exp (3 * n / 4) ≤ |C| * Real.exp (2 * n / 3) :=
    h3.trans (hlow.trans (hb.trans h6))
  have h8 : Real.exp ((n : ℝ) / 12) ≤ |C| := by
    have e : Real.exp (3 * n / 4) = Real.exp ((n : ℝ) / 12) * Real.exp (2 * n / 3) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e] at h7
    exact le_of_mul_le_mul_right h7 (Real.exp_pos _)
  have h9 := Real.add_one_le_exp ((n : ℝ) / 12)
  linarith

end MockTheta.N9
