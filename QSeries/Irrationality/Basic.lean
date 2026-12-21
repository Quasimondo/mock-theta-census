module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
public import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic

/-!
# Irrationality exponents: definition and the basic criterion

`ExponentLE ξ m` says that the irrationality exponent of the real number `ξ` is at most `m`: for
every `ε > 0`, `|ξ − p/q| ≥ q^{−(m+ε)}` for all large `q` and all integers `p`. Mathlib has no
irrationality exponent; `ExponentLE.not_liouvilleWith` relates the notion to Mathlib's
`LiouvilleWith`.

The criterion (`irrational_and_exponentLE_of_approx`): let `𝒪 ⊆ ℂ` be a subring whose nonzero
elements have norm at least `1` (for example `ℤ`, or the Eisenstein integers, see
`QSeries.Irrationality.Eisenstein`), and let `p_M, q_M ∈ 𝒪` with, for every `ε > 0` and all large
`M`,

* `|q_M| ≤ e^{(α+ε) a_M}`,
* `e^{−(β+ε) a_M} ≤ |q_M ξ − p_M| ≤ e^{−(β−ε) a_M}`,
* `a_{M+1} ≤ (1 + ε) a_M`,

for a scale `a_M → ∞`, `α ≥ 0`, `β > 0`. Then `ξ` is irrational and `μ(ξ) ≤ 1 + α/β`.

The proof is the classical one: for a rational `p/q` take the least `M` with `q|q_Mξ − p_M| < 1/2`
and compare `p/q` with `p_M/q_M`; the integrality of `q p_M − p q_M ∈ 𝒪` gives the lower bound.
`irrational_and_exponentLE_of_approx_int` is the case `𝒪 = ℤ`.

Source: the mock theta census formalisation (`MockTheta/IrrCriterion.lean`,
`MockTheta/IrrV243Crit.lean`), after v239 Lemma P321 (c) and v243 Lemma P328 (a1) there.
-/

@[expose] public section

open Filter Topology Real

namespace QSeries.Irrationality

/-- `μ(ξ) ≤ m`: for every `ε > 0`, `|ξ − p/q| ≥ q^{−(m+ε)}` for all large `q` and all `p`. -/
def ExponentLE (ξ m : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, (q : ℝ) ^ (-(m + ε)) ≤ |ξ - p / q|

/-- `ExponentLE` is monotone in the exponent. -/
lemma ExponentLE.mono {ξ m m' : ℝ} (h : ExponentLE ξ m) (hm : m ≤ m') : ExponentLE ξ m' := by
  intro ε hε
  filter_upwards [h ε hε, eventually_ge_atTop 1] with q hq hq1 p
  refine le_trans ?_ (hq p)
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq1) (by linarith)

/-- If `μ(ξ) ≤ m` then `ξ` is not Liouville with any exponent `p > m` (Mathlib's
`LiouvilleWith p ξ`). -/
theorem ExponentLE.not_liouvilleWith {ξ m p : ℝ} (h : ExponentLE ξ m) (hp : m < p) :
    ¬ LiouvilleWith p ξ := by
  rintro ⟨C, hC⟩
  have hε : 0 < (p - m) / 2 := by linarith
  have ht : Tendsto (fun q : ℕ ↦ (q : ℝ) ^ ((p - m) / 2)) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨q, ⟨hq1, hqC, hq⟩, r, -, hr⟩ := ((eventually_ge_atTop 1).and
    ((ht.eventually_ge_atTop C).and (h _ hε))).and_frequently hC |>.exists
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have h1 := hq r
  have e : (q : ℝ) ^ (-(m + (p - m) / 2)) = (q : ℝ) ^ ((p - m) / 2) / (q : ℝ) ^ p := by
    rw [← Real.rpow_sub hq0]; congr 1; ring
  rw [e] at h1
  have h2 : C / (q : ℝ) ^ p ≤ (q : ℝ) ^ ((p - m) / 2) / (q : ℝ) ^ p :=
    div_le_div_of_nonneg_right hqC (by positivity)
  linarith

/-- Small parameters `η` for which the two exponents of the proof are within `ε/2`. -/
private lemma exists_eta {α β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ η < β / 2 ∧
    (α + η) * (1 + η) / (β - η) ≤ α / β + ε / 2 ∧
    (α + β + 2 * η) * (1 + η) / (β - η) ≤ 1 + α / β + ε / 2 := by
  have c1 : ContinuousAt (fun η : ℝ ↦ (α + η) * (1 + η) / (β - η)) 0 :=
    ((continuousAt_const.add continuousAt_id).mul (continuousAt_const.add continuousAt_id)).div
      (continuousAt_const.sub continuousAt_id) (by simp only [sub_zero]; exact hβ.ne')
  have c2 : ContinuousAt (fun η : ℝ ↦ (α + β + 2 * η) * (1 + η) / (β - η)) 0 :=
    ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).mul
      (continuousAt_const.add continuousAt_id)).div
      (continuousAt_const.sub continuousAt_id) (by simp only [sub_zero]; exact hβ.ne')
  have e1 : (α + 0) * (1 + 0) / (β - 0) < α / β + ε / 2 := by simp; linarith
  have e2 : (α + β + 2 * 0) * (1 + 0) / (β - 0) < 1 + α / β + ε / 2 := by
    simp only [mul_zero, add_zero, sub_zero, mul_one]
    rw [add_div, div_self hβ.ne']; linarith
  have h1 := c1.eventually (gt_mem_nhds e1)
  have h2 := c2.eventually (gt_mem_nhds e2)
  have h3 : ∀ᶠ η in 𝓝 (0 : ℝ), η < β / 2 := gt_mem_nhds (by linarith)
  have h4 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Set.Ioi 0 := self_mem_nhdsWithin
  obtain ⟨η, ⟨g1, g2, g3⟩, hη⟩ := (((h1.and (h2.and h3)).filter_mono nhdsWithin_le_nhds).and
    h4).exists
  exact ⟨η, hη, g3, g1.le, g2.le⟩

/-- `(2q)^{−c} ≥ q^{−c'}` for `c < c'` and large `q`. -/
private lemma eventually_two_mul_rpow {c c' : ℝ} (hc : c < c') :
    ∀ᶠ q : ℕ in atTop, (q : ℝ) ^ (-c') ≤ (2 * q) ^ (-c) := by
  have ht : Tendsto (fun q : ℕ ↦ (q : ℝ) ^ (c' - c)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop ((2 : ℝ) ^ c), eventually_ge_atTop 1] with q hq hq1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  rw [Real.mul_rpow (by norm_num) hq0.le, show -c' = -(c' - c) + -c by ring,
    Real.rpow_add hq0, Real.rpow_neg hq0.le (c' - c), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hq) (by positivity)

/-- **The criterion** over a subring `𝒪 ⊆ ℂ` whose nonzero elements have norm `≥ 1`, for real
`ξ` and a general scale `a_M → ∞` with `a_{M+1} ≤ (1 + ε)a_M` (see the module docstring). -/
theorem irrational_and_exponentLE_of_approx (O : Subring ℂ) (hO : ∀ x ∈ O, x ≠ 0 → 1 ≤ ‖x‖)
    {ξ α β : ℝ} {a : ℕ → ℝ} {P Q : ℕ → ℂ} (hPO : ∀ M, P M ∈ O) (hQO : ∀ M, Q M ∈ O)
    (ha : Tendsto a atTop atTop) (hα : 0 ≤ α) (hβ : 0 < β)
    (hrat : ∀ ε > 0, ∀ᶠ M in atTop, a (M + 1) ≤ (1 + ε) * a M)
    (hQ : ∀ ε > 0, ∀ᶠ M in atTop, ‖Q M‖ ≤ Real.exp ((α + ε) * a M))
    (hLu : ∀ ε > 0, ∀ᶠ M in atTop, ‖Q M * ξ - P M‖ ≤ Real.exp (-((β - ε) * a M)))
    (hLl : ∀ ε > 0, ∀ᶠ M in atTop, Real.exp (-((β + ε) * a M)) ≤ ‖Q M * ξ - P M‖) :
    Irrational ξ ∧ ExponentLE ξ (1 + α / β) := by
  set L : ℕ → ℂ := fun M ↦ Q M * ξ - P M with hLdef
  have hL0 : ∀ᶠ M in atTop, L M ≠ 0 := by
    filter_upwards [hLl 1 one_pos] with M hM h0
    have : ‖L M‖ = 0 := by rw [h0, norm_zero]
    have := Real.exp_pos (-((β + 1) * a M))
    simp only [L] at *
    linarith
  -- `L_M → 0`
  have hLt : Tendsto (fun M ↦ ‖L M‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M ↦ Real.exp (-((β - β / 2) * a M))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (ha.const_mul_atTop (by linarith)))
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (hLu _ (by linarith)) h1
  constructor
  · -- irrationality
    rintro ⟨r, hr⟩
    have hd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
    have hev : ∀ᶠ M in atTop, (1 : ℝ) / r.den ≤ ‖L M‖ := by
      filter_upwards [hL0] with M hM
      set Δ : ℂ := Q M * r.num - P M * r.den with hΔ
      have hΔO : Δ ∈ O := O.sub_mem (O.mul_mem (hQO M) (intCast_mem O _))
        (O.mul_mem (hPO M) (natCast_mem O _))
      have hdC : (r.den : ℂ) ≠ 0 := by exact_mod_cast r.pos.ne'
      have e : L M = Δ / r.den := by
        simp only [L, hΔ, ← hr]
        rw [Rat.cast_def]; push_cast; field_simp
      have hne : Δ ≠ 0 := by
        intro h0; apply hM; rw [e, h0, zero_div]
      rw [e, norm_div, Complex.norm_natCast]
      gcongr
      exact hO _ hΔO hne
    have := (hLt.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / r.den by positivity))).and hev
    obtain ⟨M, h1, h2⟩ := this.exists
    linarith
  -- the exponent
  intro ε hε
  obtain ⟨η, hη, hηβ, hγ1, hγ2⟩ := exists_eta (α := α) hβ hε
  have hb : 0 < β - η := by linarith
  obtain ⟨M0, hM0⟩ := eventually_atTop.1 ((ha.eventually_gt_atTop 0).and ((hL0.and
    (hrat η hη)).and ((hQ η hη).and ((hLu η hη).and (hLl η hη)))))
  have hL00 : L M0 ≠ 0 := (hM0 M0 le_rfl).2.1.1
  have hLM0 : 0 < ‖L M0‖ := norm_pos_iff.2 hL00
  set γ := 1 + α / β + ε / 2 with hγ
  filter_upwards [eventually_two_mul_rpow (show γ < 1 + α / β + ε by linarith),
    eventually_gt_atTop (⌈1 / (2 * ‖L M0‖)⌉₊)] with q hqγ hq p
  have hq1 : (1 : ℝ) / (2 * ‖L M0‖) < q := by
    exact (Nat.le_ceil _).trans_lt (by exact_mod_cast hq)
  have hq0 : (0 : ℝ) < q := lt_of_le_of_lt (by positivity) hq1
  have hqL0 : 1 / 2 ≤ q * ‖L M0‖ := by
    rw [div_lt_iff₀ (by positivity)] at hq1; linarith
  -- the least `M > M0` with `q‖L_M‖ < 1/2`
  have hex : ∃ M, M0 < M ∧ q * ‖L M‖ < 1 / 2 := by
    have := hLt.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * q) by positivity))
    obtain ⟨M, hM⟩ := (this.and (eventually_gt_atTop M0)).exists
    refine ⟨M, hM.2, ?_⟩
    have := hM.1
    rw [lt_div_iff₀ (by positivity)] at this; linarith
  classical
  set M := Nat.find hex
  have hMs : M0 < M ∧ q * ‖L M‖ < 1 / 2 := Nat.find_spec hex
  have hMm : 1 / 2 ≤ q * ‖L (M - 1)‖ := by
    rcases Nat.lt_or_ge M0 (M - 1) with h | h
    · have := Nat.find_min hex (show M - 1 < M by omega)
      exact not_lt.mp fun h' ↦ this ⟨h, h'⟩
    · have : M - 1 = M0 := by omega
      rw [this]; exact hqL0
  obtain ⟨ha0, ⟨hLne, -⟩, hQb, hLub, hLlb⟩ := hM0 M hMs.1.le
  obtain ⟨-, -, -, hLu1, -⟩ := hM0 (M - 1) (by omega)
  have hrM : a M ≤ (1 + η) * a (M - 1) := by
    have := (hM0 (M - 1) (by omega)).2.1.2
    rwa [show M - 1 + 1 = M by omega] at this
  have h2q : 1 ≤ 2 * (q : ℝ) := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · rw [h0] at hq0; simp at hq0
      · exact h0)
    linarith
  have hlog : (β - η) * a (M - 1) ≤ Real.log (2 * q) := by
    have h1 : 1 / (2 * q) ≤ ‖L (M - 1)‖ := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h2 := h1.trans hLu1
    rw [← Real.exp_log (show (0 : ℝ) < 1 / (2 * q) by positivity), Real.exp_le_exp,
      Real.log_div (by norm_num) (by positivity), Real.log_one] at h2
    linarith
  have haM : a M ≤ (1 + η) / (β - η) * Real.log (2 * q) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hb]
    nlinarith
  have hlog0 : 0 ≤ Real.log (2 * q) := Real.log_nonneg h2q
  have hexp : ∀ c : ℝ, 0 ≤ c →
      (2 * (q : ℝ)) ^ (-(c * (1 + η) / (β - η))) ≤ Real.exp (-(c * a M)) := by
    intro c hc
    rw [Real.rpow_def_of_pos (by linarith), Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left haM hc
    have e : Real.log (2 * q) * -(c * (1 + η) / (β - η)) =
        -(c * ((1 + η) / (β - η) * Real.log (2 * q))) := by ring
    rw [e]; linarith
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  -- `|ξ − p/q| = ‖ξ − p/q‖` in `ℂ`
  have hnorm : |ξ - p / q| = ‖(ξ : ℂ) - p / q‖ := by
    have e : (((ξ - p / q : ℝ)) : ℂ) = (ξ : ℂ) - p / q := by push_cast; rfl
    rw [← e, Complex.norm_real, Real.norm_eq_abs]
  have hfin : (2 * (q : ℝ)) ^ (-γ) ≤ |ξ - p / q| := by
    set Δ : ℂ := (q : ℂ) * P M - p * Q M with hΔ
    have hΔO : Δ ∈ O := O.sub_mem (O.mul_mem (natCast_mem O _) (hPO M))
      (O.mul_mem (intCast_mem O _) (hQO M))
    by_cases hc : Δ = 0
    · -- case 2: `p/q = p_M/q_M`
      have hQ0 : Q M ≠ 0 := by
        intro h0
        rw [hΔ, h0, mul_zero, sub_zero, mul_eq_zero] at hc
        rcases hc with hc | hc
        · exact hqC hc
        · apply hLne; simp [L, h0, hc]
      have hQr : 0 < ‖Q M‖ := norm_pos_iff.2 hQ0
      have e : (ξ : ℂ) - p / q = L M / Q M := by
        have hc' : (q : ℂ) * P M = p * Q M := by rw [← sub_eq_zero]; exact hc
        have h' : (p : ℂ) / q * Q M = P M := by
          rw [div_mul_eq_mul_div, div_eq_iff hqC]; linear_combination -hc'
        simp only [L]; rw [eq_div_iff hQ0, sub_mul, h']; ring
      rw [hnorm, e, norm_div]
      have h1 : Real.exp (-((α + β + 2 * η) * a M)) ≤ ‖L M‖ / ‖Q M‖ := by
        rw [le_div_iff₀ hQr]
        calc Real.exp (-((α + β + 2 * η) * a M)) * ‖Q M‖
            ≤ Real.exp (-((α + β + 2 * η) * a M)) * Real.exp ((α + η) * a M) := by gcongr
          _ = Real.exp (-((β + η) * a M)) := by rw [← Real.exp_add]; ring_nf
          _ ≤ ‖L M‖ := hLlb
      refine le_trans ?_ h1
      refine le_trans ?_ (hexp _ (by linarith))
      exact Real.rpow_le_rpow_of_exponent_le h2q (by linarith)
    · -- case 1: `Δ_M ≠ 0`
      have h1 : (1 : ℝ) ≤ ‖Δ‖ := hO _ hΔO hc
      have e : Δ = -(q * L M) + Q M * (q * ((ξ : ℂ) - p / q)) := by
        simp only [hΔ, L]; field_simp; ring
      rw [e] at h1
      have h2 : 1 ≤ q * ‖L M‖ + ‖Q M‖ * (q * |ξ - p / q|) := by
        refine h1.trans ((norm_add_le _ _).trans (le_of_eq ?_))
        rw [norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_natCast, hnorm]
      have h3 : 1 / 2 ≤ ‖Q M‖ * (q * |ξ - p / q|) := by linarith [hMs.2]
      have hQpos : 0 < ‖Q M‖ := by
        by_contra h0
        have : ‖Q M‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
        rw [this, zero_mul] at h3; linarith
      have h4 : 1 / (2 * q * ‖Q M‖) ≤ |ξ - p / q| := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      refine le_trans ?_ h4
      have h5 : (2 * (q : ℝ)) ^ (-((α + η) * (1 + η) / (β - η))) ≤ 1 / ‖Q M‖ := by
        refine (hexp _ (by linarith)).trans ?_
        rw [le_div_iff₀ hQpos, ← Real.exp_log hQpos]
        rw [← Real.exp_add, Real.exp_le_one_iff]
        have := Real.log_le_log hQpos hQb
        rw [Real.log_exp] at this
        linarith
      have e2 : (2 * (q : ℝ)) ^ (-γ) = (2 * q) ^ (-1 : ℝ) *
          (2 * q) ^ (-(α / β + ε / 2)) := by
        rw [← Real.rpow_add (by linarith)]; congr 1; rw [hγ]; ring
      rw [e2, Real.rpow_neg_one, show 1 / (2 * (q : ℝ) * ‖Q M‖) =
        (2 * (q : ℝ))⁻¹ * (1 / ‖Q M‖) by field_simp]
      gcongr
      refine le_trans ?_ h5
      exact Real.rpow_le_rpow_of_exponent_le h2q (by linarith)
  exact hqγ.trans hfin


/-- Nonzero integers have norm `≥ 1` in `ℂ`. -/
lemma bot_norm_ge_one : ∀ x ∈ (⊥ : Subring ℂ), x ≠ 0 → 1 ≤ ‖x‖ := by
  rintro x hx hx0
  obtain ⟨n, rfl⟩ := Subring.mem_bot.1 hx
  rw [Complex.norm_intCast]
  have : n ≠ 0 := by rintro rfl; exact hx0 (by simp)
  exact_mod_cast Int.one_le_abs this


/-- **The criterion over `ℤ`**: integers `p_M, q_M` with `|q_M| ≤ e^{(α+ε)a_M}` and
`e^{−(β+ε)a_M} ≤ |q_M ξ − p_M| ≤ e^{−(β−ε)a_M}` eventually, for every `ε > 0`, give `ξ ∉ ℚ` and
`μ(ξ) ≤ 1 + α/β`. -/
theorem irrational_and_exponentLE_of_approx_int {ξ α β : ℝ} {a : ℕ → ℝ} {P Q : ℕ → ℤ}
    (ha : Tendsto a atTop atTop) (hα : 0 ≤ α) (hβ : 0 < β)
    (hrat : ∀ ε > 0, ∀ᶠ M in atTop, a (M + 1) ≤ (1 + ε) * a M)
    (hQ : ∀ ε > 0, ∀ᶠ M in atTop, |(Q M : ℝ)| ≤ Real.exp ((α + ε) * a M))
    (hLu : ∀ ε > 0, ∀ᶠ M in atTop, |(Q M : ℝ) * ξ - P M| ≤ Real.exp (-((β - ε) * a M)))
    (hLl : ∀ ε > 0, ∀ᶠ M in atTop, Real.exp (-((β + ε) * a M)) ≤ |(Q M : ℝ) * ξ - P M|) :
    Irrational ξ ∧ ExponentLE ξ (1 + α / β) := by
  have hn : ∀ M, ‖(Q M : ℂ) * (ξ : ℂ) - (P M : ℂ)‖ = |(Q M : ℝ) * ξ - P M| := by
    intro M
    have e : (((Q M * ξ - P M : ℝ)) : ℂ) = (Q M : ℂ) * (ξ : ℂ) - (P M : ℂ) := by push_cast; rfl
    rw [← e, Complex.norm_real, Real.norm_eq_abs]
  refine irrational_and_exponentLE_of_approx ⊥ bot_norm_ge_one
    (P := fun M ↦ (P M : ℂ)) (Q := fun M ↦ (Q M : ℂ))
    (fun M ↦ Subring.mem_bot.2 ⟨P M, rfl⟩) (fun M ↦ Subring.mem_bot.2 ⟨Q M, rfl⟩) ha hα hβ hrat
    ?_ ?_ ?_
  · intro ε hε; filter_upwards [hQ ε hε] with M h; simpa [Complex.norm_intCast] using h
  · intro ε hε; filter_upwards [hLu ε hε] with M h; simpa only [hn] using h
  · intro ε hε; filter_upwards [hLl ε hε] with M h; simpa only [hn] using h

end QSeries.Irrationality
