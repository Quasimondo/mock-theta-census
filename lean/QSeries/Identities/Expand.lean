module

public import QSeries.Identities.QGauss
public import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic

/-!
# The substitution `X ↦ X^N` on Laurent series

For `N ≥ 1`, `expandL N : K⸨X⸩ →+* K⸨X⸩` sends `Σ aₙXⁿ` to `Σ aₙX^{Nn}` (Mathlib's
`HahnSeries.embDomainRingHom` for `n ↦ Nn`). It is

* a ring hom with `X ↦ X^N` and `C a ↦ C a` (`expandL_single`, `expandL_X`, `expandL_C`);
* given coefficientwise by `coeff_expandL` (`aₘ` at `Nm`, `0` off the multiples of `N`);
* of valuation `v(expandL N f) = v(f)^N` (`valuation_expandL`);
* continuous for the `X`-adic topology (`continuous_expandL`), so it preserves `HasSum`
  (`hasSum_expandL`, `expandL_tsum`) and infinite `q`-Pochhammer symbols (`expandL_qPochhammerInf`).

It is the Laurent-series analogue of Mathlib's `PowerSeries.expand`, and agrees with it on power
series (`expandL_ofPowerSeries`).
-/

@[expose] public section

open Filter Topology WithZero HahnSeries
open scoped QTheory LaurentSeries

namespace QSeries.Identities

variable {K : Type*} [Field K] (N : ℕ) [NeZero N]

lemma natCast_pos_of_neZero : (0 : ℤ) < N := by
  exact_mod_cast Nat.pos_of_neZero N

/-- The substitution `X ↦ X^N` on `K⸨X⸩`. -/
noncomputable def expandL : K⸨X⸩ →+* K⸨X⸩ :=
  embDomainRingHom (AddMonoidHom.mulLeft (N : ℤ))
    (fun _ _ h ↦ mul_left_cancel₀ (natCast_pos_of_neZero N).ne' h)
    (fun _ _ ↦ ⟨fun h ↦ le_of_mul_le_mul_left h (natCast_pos_of_neZero N),
      fun h ↦ mul_le_mul_of_nonneg_left h (natCast_pos_of_neZero N).le⟩)

variable {N}

lemma expandL_apply (f : K⸨X⸩) : expandL N f = embDomain ⟨⟨fun n : ℤ ↦ (N : ℤ) * n,
    fun _ _ h ↦ mul_left_cancel₀ (natCast_pos_of_neZero N).ne' h⟩,
    fun {_ _} ↦ ⟨fun h ↦ le_of_mul_le_mul_left h (natCast_pos_of_neZero N),
      fun h ↦ mul_le_mul_of_nonneg_left h (natCast_pos_of_neZero N).le⟩⟩ f := rfl

/-- The coefficient of `X^{Nm}` in `f(X^N)` is that of `X^m` in `f`. -/
theorem coeff_expandL_mul (f : K⸨X⸩) (m : ℤ) : (expandL N f).coeff ((N : ℤ) * m) = f.coeff m := by
  rw [expandL_apply]
  exact embDomain_coeff (a := m)

/-- The coefficients of `f(X^N)` off the multiples of `N` vanish. -/
theorem coeff_expandL_of_not_dvd (f : K⸨X⸩) {m : ℤ} (hm : ¬ (N : ℤ) ∣ m) :
    (expandL N f).coeff m = 0 := by
  rw [expandL_apply]
  refine embDomain_notin_image_support ?_
  rintro ⟨n, -, rfl⟩
  exact hm ⟨n, rfl⟩

/-- `f(X^N) = Σ aₘX^{Nm}`, coefficientwise. -/
theorem coeff_expandL (f : K⸨X⸩) (m : ℤ) :
    (expandL N f).coeff m = if (N : ℤ) ∣ m then f.coeff (m / N) else 0 := by
  split_ifs with h
  · obtain ⟨n, rfl⟩ := h
    rw [coeff_expandL_mul, Int.mul_ediv_cancel_left _ (natCast_pos_of_neZero N).ne']
  · exact coeff_expandL_of_not_dvd f h

theorem expandL_single (n : ℤ) (a : K) : expandL N (single n a) = single ((N : ℤ) * n) a := by
  rw [expandL_apply, embDomain_single]
  rfl

/-- `X ↦ X^N`. -/
theorem expandL_X : expandL N (single (1 : ℤ) (1 : K)) = single (1 : ℤ) (1 : K) ^ N := by
  rw [expandL_single, single_pow, one_pow, mul_one, nsmul_eq_mul, mul_one]

theorem expandL_C (a : K) : expandL N (HahnSeries.C a : K⸨X⸩) = HahnSeries.C a := by
  rw [C_apply, expandL_single, mul_zero]

theorem expandL_injective : Function.Injective (expandL N : K⸨X⸩ → K⸨X⸩) := by
  intro f g h
  ext m
  rw [← coeff_expandL_mul (N := N), h, coeff_expandL_mul]

/-- `v(f(X^N)) ≤ e^{−ND}` iff `v(f) ≤ e^{−D}`. -/
theorem valuation_expandL_le_iff (f : K⸨X⸩) (D : ℤ) :
    Valued.v (expandL N f) ≤ exp (-((N : ℤ) * D)) ↔ Valued.v f ≤ exp (-D) := by
  rw [LaurentSeries.valuation_le_iff_coeff_lt_eq_zero,
    LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
  have hN := natCast_pos_of_neZero N
  constructor
  · intro h n hn
    rw [← coeff_expandL_mul (N := N)]
    exact h _ (by nlinarith)
  · intro h m hm
    rw [coeff_expandL]
    split_ifs with hd
    · obtain ⟨n, rfl⟩ := hd
      rw [Int.mul_ediv_cancel_left _ hN.ne']
      exact h n (by nlinarith)
    · rfl

/-- `v(f(X^N)) = v(f)^N`. -/
theorem valuation_expandL (f : K⸨X⸩) : Valued.v (expandL N f) = Valued.v f ^ N := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [map_zero, map_zero, zero_pow (NeZero.ne (n := N))]
  have hN := natCast_pos_of_neZero N
  have hv : Valued.v f ≠ 0 := (map_ne_zero _).2 hf
  have hv' : Valued.v (expandL N f) ≠ 0 :=
    (map_ne_zero _).2 fun h ↦ hf (expandL_injective (N := N) (by rw [h, map_zero]))
  set a := log (Valued.v f)
  have ha : Valued.v f = exp a := (exp_log hv).symm
  have h1 : Valued.v (expandL N f) ≤ exp ((N : ℤ) * a) := by
    have := (valuation_expandL_le_iff (N := N) f (-a)).2 (by rw [neg_neg, ha])
    rwa [mul_neg, neg_neg] at this
  have h2 : ¬ Valued.v (expandL N f) ≤ exp (-(-((N : ℤ) * a) + 1)) := by
    intro h
    rw [LaurentSeries.valuation_le_iff_coeff_lt_eq_zero] at h
    have : Valued.v f ≤ exp (-(-a + 1)) := by
      rw [LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
      intro n hn
      rw [← coeff_expandL_mul (N := N)]
      exact h _ (by nlinarith)
    rw [ha, exp_le_exp] at this
    omega
  rw [← exp_log hv', exp_le_exp] at h1 h2
  rw [ha, ← exp_nsmul, nsmul_eq_mul, ← exp_log hv']
  congr 1
  omega

/-- `f ↦ f(X^N)` is continuous for the `X`-adic topology. -/
theorem continuous_expandL : Continuous (expandL N : K⸨X⸩ → K⸨X⸩) := by
  refine continuous_of_continuousAt_zero (expandL N : K⸨X⸩ →+* K⸨X⸩) ?_
  rw [ContinuousAt, map_zero, (Valued.hasBasis_nhds_zero K⸨X⸩ ℤᵐ⁰).tendsto_iff
    (Valued.hasBasis_nhds_zero K⸨X⸩ ℤᵐ⁰)]
  intro γ _
  refine ⟨if (γ : _) ≤ 1 then γ else 1, trivial, fun x hx ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hx ⊢
  have hγ : Valued.v.restrict x < γ := by
    split_ifs at hx with h
    · exact hx
    · exact hx.trans (not_le.1 h)
  have h1 : Valued.v.restrict x < 1 := by
    split_ifs at hx with h
    · exact hx.trans_le h
    · exact hx
  rw [Valuation.restrict_lt_iff_lt_embedding] at hγ ⊢
  have h1' : Valued.v x < 1 := by
    have := (Valuation.restrict_lt_iff_lt_embedding (g := 1)).1 h1
    simpa using this
  rw [valuation_expandL]
  exact (pow_le_of_le_one zero_le h1'.le (NeZero.ne N)).trans_lt hγ

/-- `f ↦ f(X^N)` preserves sums. -/
theorem hasSum_expandL {ι : Type*} {f : ι → K⸨X⸩} {a : K⸨X⸩} (h : HasSum f a) :
    HasSum (fun i ↦ expandL N (f i)) (expandL N a) :=
  h.map (expandL N : K⸨X⸩ →+* K⸨X⸩) continuous_expandL

/-- `(Σ fᵢ)(X^N) = Σ fᵢ(X^N)` for a summable family. -/
theorem expandL_tsum {ι : Type*} {f : ι → K⸨X⸩} (h : Summable f) :
    expandL N (∑' i, f i) = ∑' i, expandL N (f i) :=
  (hasSum_expandL h.hasSum).tsum_eq.symm

attribute [local instance] nonarchimedeanRing_of_valued strongNonarchimedeanRing_of_valued

/-- `(a; q)_∞ ↦ (a(X^N); q(X^N))_∞`, for `q` topologically nilpotent (`v(q) < 1`). -/
theorem expandL_qPochhammerInf (a : K⸨X⸩) {q : K⸨X⸩} (hq : IsTopologicallyNilpotent q) :
    expandL N (qPochhammerInf a q) = qPochhammerInf (expandL N a) (expandL N q) :=
  map_qPochhammerInf (expandL N : K⸨X⸩ →+* K⸨X⸩) continuous_expandL a hq

/-- On power series, `expandL` is Mathlib's `PowerSeries.expand`. -/
theorem expandL_ofPowerSeries (f : PowerSeries K) :
    expandL N (HahnSeries.ofPowerSeries ℤ K f) =
      HahnSeries.ofPowerSeries ℤ K (PowerSeries.expand N (NeZero.ne N) f) := by
  ext m
  rw [coeff_expandL, PowerSeries.coeff_coe, PowerSeries.coeff_coe, PowerSeries.coeff_expand]
  have hN := natCast_pos_of_neZero N
  rcases lt_or_ge m 0 with hm | hm
  · by_cases h : (N : ℤ) ∣ m
    · obtain ⟨n, rfl⟩ := h
      have hn : n < 0 := by nlinarith
      simp [hn, hm, Int.mul_ediv_cancel_left _ hN.ne']
    · simp [h, hm]
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    by_cases h : N ∣ k
    · obtain ⟨n, rfl⟩ := h
      have e : ((N : ℤ) * n).natAbs = N * n := by rw [Int.natAbs_mul]; simp
      push_cast
      simp only [Int.mul_ediv_cancel_left _ hN.ne', e, dvd_mul_right, ↓reduceIte,
        Nat.mul_div_cancel_left _ (Nat.pos_of_neZero N), Int.natCast_nonneg, not_lt.2,
        (by positivity : (0 : ℤ) ≤ N * n), Int.natAbs_natCast]
    · have h' : ¬ (N : ℤ) ∣ (k : ℤ) := by exact_mod_cast h
      simp [h, h']

end QSeries.Identities
