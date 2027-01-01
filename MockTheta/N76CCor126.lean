module

public import MockTheta.N56C124
public import MockTheta.N17Cor125
import Mathlib.Tactic

/-!
# v261 Corollary 126 and v260 Observation M105

For odd `h` such that `𝒲_{[h]}(T; p) ≠ 0` on `|T| = 1` for every primitive `h`-th root `p`
(the `h` of v261 Corollary 125, `N17.n17_corollary125`), the minimum `m_h` of `|𝒲_{[h]}(T; p)|`
over `|T| = 1` and the primitive `p` is attained and positive (`n76_mh_pos`), and v260
Corollary 124 (2) with `d = m_h` gives the volume rule at every `0 < a < 1` along all even `k`
prime to `h` (`n76_cor126_of`). `n76_cor126`: the `h` of Corollary 125; `n76_obsM105`: the
range `3 ≤ h ≤ 31` of Observation M105 (Corollary 125 (4) covers `h ≤ 9999`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.Z2 MockTheta.N50 MockTheta.N53 MockTheta.N56

lemma n76_c126_cont (h : ℕ) (p : ℂ) : Continuous fun T : ℂ ↦ ‖zf_W h p T‖ := by
  unfold zf_W
  fun_prop

/-- The minimum of `|𝒲_{[h]}(T; p)|` over `|T| = 1` and the primitive `h`-th roots `p` is
attained, and it is positive when `𝒲_{[h]}` has no zero on the circle. -/
theorem n76_mh_pos {h : ℕ} (hh : 0 < h)
    (hW : ∀ p : ℂ, IsPrimitiveRoot p h → ∀ T : ℂ, ‖T‖ = 1 → zf_W h p T ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ (∃ p T : ℂ, IsPrimitiveRoot p h ∧ ‖T‖ = 1 ∧ ‖zf_W h p T‖ = m) ∧
      ∀ p : ℂ, IsPrimitiveRoot p h → ∀ T : ℂ, ‖T‖ = 1 → m ≤ ‖zf_W h p T‖ := by
  have hS : IsCompact (Metric.sphere (0 : ℂ) 1) := isCompact_sphere 0 1
  have hSne : (Metric.sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  have hmin : ∀ p : ℂ, ∃ T ∈ Metric.sphere (0 : ℂ) 1,
      IsMinOn (fun T ↦ ‖zf_W h p T‖) (Metric.sphere (0 : ℂ) 1) T := fun p ↦
    hS.exists_isMinOn hSne (n76_c126_cont h p).continuousOn
  choose Tm hTm hTmin using hmin
  have hne : (primitiveRoots h ℂ).Nonempty :=
    ⟨_, (mem_primitiveRoots hh).2 (Complex.isPrimitiveRoot_exp h hh.ne')⟩
  obtain ⟨p0, hp0, hpmin⟩ := (primitiveRoots h ℂ).exists_min_image
    (fun p ↦ ‖zf_W h p (Tm p)‖) hne
  have hp0' := (mem_primitiveRoots hh).1 hp0
  have hT0 : ‖Tm p0‖ = 1 := by simpa using hTm p0
  refine ⟨‖zf_W h p0 (Tm p0)‖, norm_pos_iff.2 (hW p0 hp0' _ hT0), ⟨p0, Tm p0, hp0', hT0, rfl⟩,
    fun p hp T hT ↦ ?_⟩
  refine (hpmin p ((mem_primitiveRoots hh).2 hp)).trans ?_
  exact hTmin p (show T ∈ Metric.sphere (0 : ℂ) 1 by simpa using hT)

lemma n76_c126_T0_norm (h k : ℕ) (a : ℝ) : ‖n50_t291_T0 h k a‖ = 1 := by
  rw [n50_t291_T0, show π * I * (2 * a - 1) * k / h = ((π * (2 * a - 1) * k / h : ℝ) : ℂ) * I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- **Corollary 126**, for any odd `h` without zeros of `𝒲_{[h]}` on the circle: `m_h > 0`, and
as `k → ∞` through the even numbers prime to `h`, `F_k = 𝒲_{[h]}(T₀; p₀)·Π(z; h/k)·(1 + O(h/k))`
and `(1/k)·log|F_k(z)| → Vol(z)/(2πh)`. -/
theorem n76_cor126_of {h : ℕ} (hodd : Odd h)
    (hW : ∀ p : ℂ, IsPrimitiveRoot p h → ∀ T : ℂ, ‖T‖ = 1 → zf_W h p T ≠ 0)
    {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    (∃ m : ℝ, 0 < m ∧ (∃ p T : ℂ, IsPrimitiveRoot p h ∧ ‖T‖ = 1 ∧ ‖zf_W h p T‖ = m) ∧
      ∀ p : ℂ, IsPrimitiveRoot p h → ∀ T : ℂ, ‖T‖ = 1 → m ≤ ‖zf_W h p T‖) ∧
    (∃ k₀ : ℕ, ∃ C : ℝ, ∀ k : ℕ, Even k → h.Coprime k → k₀ ≤ k →
      ‖n50_t291_Fk h k (cexp (2 * π * I * a)) -
          zf_W h (n50_t291_p0 h k) (n50_t291_T0 h k a) * n53_Pi a (k / h)‖ ≤
        C * (h / k) * ‖zf_W h (n50_t291_p0 h k) (n50_t291_T0 h k a) * n53_Pi a (k / h)‖) ∧
    (∀ ks : ℕ → ℕ, (∀ n, Even (ks n) ∧ h.Coprime (ks n)) → Tendsto ks atTop atTop →
      Tendsto (fun n ↦ Real.log ‖n50_t291_Fk h (ks n) (cexp (2 * π * I * a))‖ / ks n) atTop
        (𝓝 (n53_Vol a / (2 * π * h)))) := by
  obtain ⟨m, hm0, hmat, hm⟩ := n76_mh_pos hodd.pos hW
  have hamp : ∀ k : ℕ, Even k → h.Coprime k →
      m ≤ ‖zf_W h (n50_t291_p0 h k) (n50_t291_T0 h k a)‖ := fun k hk hhk ↦
    hm _ (n50_t291_p0_prim hodd hk hhk) _ (n76_c126_T0_norm h k a)
  obtain ⟨h2a, h2b⟩ := n56_cor124_two hodd h0 h1
  refine ⟨⟨m, hm0, hmat, hm⟩, ?_, fun ks hks hkt ↦ h2a ks hks hkt fun ε hε ↦ ?_⟩
  · obtain ⟨k₀, C, hC⟩ := h2b m hm0
    refine ⟨k₀, C / m, fun k hk hhk hkk ↦ (hC k hk hhk hkk (hamp k hk hhk)).trans_eq ?_⟩
    have : m ≠ 0 := hm0.ne'
    by_cases hk0 : (k : ℝ) = 0
    · simp [hk0]
    · field_simp
  · have hkr : Tendsto (fun n ↦ (ks n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hkt
    have hexp : Tendsto (fun n ↦ Real.exp (-(ε * ks n))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hkr.const_mul_atTop hε))
    filter_upwards [hexp.eventually (gt_mem_nhds hm0)] with n hn
    exact hn.le.trans (hamp _ (hks n).1 (hks n).2)

/-- **v261 Corollary 126.** Let `h` be as in Corollary 125 (an odd prime power `ℓ^a`; `3ℓ^a`
with `ℓ ≥ 5`; `5ℓ^a` with `ℓ ≠ 29`; `7ℓ^a` with `ℓ ∉ {2, 338687}`; or odd `3 ≤ h ≤ 9999`),
`0 < a < 1`, `z = e^{2πia}`. Then `m_h = min |𝒲_{[h]}(T; p)|` over `|T| = 1` and the primitive
`h`-th roots `p` is positive (and attained), and as `k → ∞` through the even numbers prime to `h`:
`F(z; e^{2πih/k}) = 𝒲_{[h]}(T₀; p₀)·Π(z; h/k)·(1 + O_{a,h}(h/k))` and
`(1/k)·log|F(z; e^{2πih/k})| → Vol(z)/(2πh)`.

Scope: `F(z; e^{2πih/k}) = N50.n50_t291_Fk h k z` (the sum `F_k` of v260), `T₀ = n50_t291_T0`,
`p₀ = n50_t291_p0`, `Π(z; h/k) = N53.n53_Pi a (k/h)`, `Vol = N53.n53_Vol`, `𝒲_{[h]} = Z2.zf_W`;
the `O(h/k)` is `|F − 𝒲Π| ≤ C·(h/k)·|𝒲Π|` for `k ≥ k₀`, and the limit is along every sequence
of even `k` prime to `h` tending to infinity. The cases of `h` are those of
`N17.n17_corollary127` (`ℓ` prime, `ℓ ≠ 2`, `a ≥ 1` in the first two cases).
[formalises: v261 Corollary 126] -/
theorem n76_cor126 {h : ℕ}
    (hh : (∃ ℓ a : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧ 1 ≤ a ∧ h = ℓ ^ a) ∨
      (∃ ℓ a : ℕ, ℓ.Prime ∧ 5 ≤ ℓ ∧ 1 ≤ a ∧ h = 3 * ℓ ^ a) ∨
      (∃ ℓ a : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧ ℓ ≠ 29 ∧ h = 5 * ℓ ^ a) ∨
      (∃ ℓ a : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧ ℓ ≠ 338687 ∧ h = 7 * ℓ ^ a) ∨
      (Odd h ∧ 3 ≤ h ∧ h ≤ 9999))
    {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    (∃ m : ℝ, 0 < m ∧ (∃ p T : ℂ, IsPrimitiveRoot p h ∧ ‖T‖ = 1 ∧ ‖zf_W h p T‖ = m) ∧
      ∀ p : ℂ, IsPrimitiveRoot p h → ∀ T : ℂ, ‖T‖ = 1 → m ≤ ‖zf_W h p T‖) ∧
    (∃ k₀ : ℕ, ∃ C : ℝ, ∀ k : ℕ, Even k → h.Coprime k → k₀ ≤ k →
      ‖n50_t291_Fk h k (cexp (2 * π * I * a)) -
          zf_W h (n50_t291_p0 h k) (n50_t291_T0 h k a) * n53_Pi a (k / h)‖ ≤
        C * (h / k) * ‖zf_W h (n50_t291_p0 h k) (n50_t291_T0 h k a) * n53_Pi a (k / h)‖) ∧
    (∀ ks : ℕ → ℕ, (∀ n, Even (ks n) ∧ h.Coprime (ks n)) → Tendsto ks atTop atTop →
      Tendsto (fun n ↦ Real.log ‖n50_t291_Fk h (ks n) (cexp (2 * π * I * a))‖ / ks n) atTop
        (𝓝 (n53_Vol a / (2 * π * h)))) := by
  have hodd : Odd h := by
    rcases hh with ⟨ℓ, b, hl, h2, -, rfl⟩ | ⟨ℓ, b, hl, h5, -, rfl⟩ | ⟨ℓ, b, hl, h2, -, rfl⟩ |
      ⟨ℓ, b, hl, h2, -, rfl⟩ | ⟨hodd, -⟩
    · exact (hl.odd_of_ne_two h2).pow
    · exact Nat.odd_mul.2 ⟨by decide, (hl.odd_of_ne_two (by omega)).pow⟩
    · exact Nat.odd_mul.2 ⟨by decide, (hl.odd_of_ne_two h2).pow⟩
    · exact Nat.odd_mul.2 ⟨by decide, (hl.odd_of_ne_two h2).pow⟩
    · exact hodd
  refine n76_cor126_of hodd (fun p hp T hT ↦ ?_) h0 h1
  rcases hh with ⟨ℓ, b, hl, h2, hb, rfl⟩ | ⟨ℓ, b, hl, h5, hb, rfl⟩ | ⟨ℓ, b, hl, h2, h29, rfl⟩ |
    ⟨ℓ, b, hl, h2, h3, rfl⟩ | ⟨-, h3, h9⟩
  · exact (N17.n17_corollary125 hT).1 ℓ b hl h2 hb p hp
  · exact (N17.n17_corollary125 hT).2.1 ℓ b hl h5 hb p hp
  · exact (N17.n17_corollary125 hT).2.2.1 ℓ b hl h29 p hp
  · exact (N17.n17_corollary125 hT).2.2.2.1 ℓ b hl h2 h3 p hp
  · exact (N17.n17_corollary125 hT).2.2.2.2 h hodd h3 h9 p hp

/-- **v260 Observation M105** (proved by v261 Corollary 125 (4)). For every odd `3 ≤ h ≤ 31` and
every primitive `h`-th root of unity `p`, no root of `T ↦ 𝒲_{[h]}(T; p)` lies on the unit circle;
so the amplitude is bounded away from `0` on the circle (by `m_h > 0`), and by Corollary 124 (2)
the volume rule `(1/k)·log|F_k(z)| → Vol(z)/(2πh)` holds at every `z = e^{2πia}`, `0 < a < 1`,
with relative error `O(h/k)`.

Scope: `𝒲_{[h]} = Z2.zf_W`, `F_k`, `T₀`, `p₀`, `Π`, `Vol` as in `n76_cor126`. The printed
distances of the closest roots from the circle (`0.42, 0.034, …, 0.0024`, computed with mpmath)
are numerical and are not formalised; only their positivity is (as `m_h > 0`). The remarks
after the observation are not formalised.
[formalises: v260 Observation M105] -/
theorem n76_obsM105 {h : ℕ} (hodd : Odd h) (h3 : 3 ≤ h) (h31 : h ≤ 31) :
    (∀ p : ℂ, IsPrimitiveRoot p h → ∀ T : ℂ, ‖T‖ = 1 → zf_W h p T ≠ 0) ∧
    (∃ m : ℝ, 0 < m ∧ ∀ p : ℂ, IsPrimitiveRoot p h → ∀ T : ℂ, ‖T‖ = 1 → m ≤ ‖zf_W h p T‖) ∧
    ∀ a : ℝ, 0 < a → a < 1 →
      (∃ k₀ : ℕ, ∃ C : ℝ, ∀ k : ℕ, Even k → h.Coprime k → k₀ ≤ k →
        ‖n50_t291_Fk h k (cexp (2 * π * I * a)) -
            zf_W h (n50_t291_p0 h k) (n50_t291_T0 h k a) * n53_Pi a (k / h)‖ ≤
          C * (h / k) * ‖zf_W h (n50_t291_p0 h k) (n50_t291_T0 h k a) * n53_Pi a (k / h)‖) ∧
      (∀ ks : ℕ → ℕ, (∀ n, Even (ks n) ∧ h.Coprime (ks n)) → Tendsto ks atTop atTop →
        Tendsto (fun n ↦ Real.log ‖n50_t291_Fk h (ks n) (cexp (2 * π * I * a))‖ / ks n) atTop
          (𝓝 (n53_Vol a / (2 * π * h)))) := by
  have hW : ∀ p : ℂ, IsPrimitiveRoot p h → ∀ T : ℂ, ‖T‖ = 1 → zf_W h p T ≠ 0 :=
    fun p hp T hT ↦ N17.n17_corollary125_4 hodd h3 (by omega) hp hT
  obtain ⟨m, hm0, -, hm⟩ := n76_mh_pos hodd.pos hW
  exact ⟨hW, ⟨m, hm0, hm⟩, fun a h0 h1 ↦ ((n76_cor126_of hodd hW h0 h1).2)⟩

end MockTheta.N76
