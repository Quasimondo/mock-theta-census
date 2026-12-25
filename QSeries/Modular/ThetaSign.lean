module

public import QSeries.Modular.EtaTransform
import Mathlib.Tactic

/-!
# Signed theta series of residue classes and their `S`-law

`thetaSgn N a z = ϑ_{N,a}(z) = Σ_{s∈ℤ} (−1)^s e^{πiz(Ns + a)²/(2N)}` (for `N = 70` these are the
series `ϑ_a(z) = Σ_s (−1)^s e(z(70s + a)²/280)` of v108). We prove

* `thetaSgn_neg`, `thetaSgn_add`: `ϑ_{N,−a} = ϑ_{N,a}`, `ϑ_{N,a+N} = −ϑ_{N,a}`;
* `thetaSgn_S`: for `N = 2L` and odd `a`, by Poisson summation (Mathlib's
  `jacobiTheta₂_functional_equation`) and a split of the dual sum into residue classes mod `L`,
  `ϑ_{2L,a}(−1/t) = (−it/L)^{1/2} Σ_{j<L} e^{πia(2j+1)/(2L)} ϑ_{2L,2j+1}(t)`;
* `thetaSgn_S_cos`: for `L = 2M + 1`, `ϑ_{2L,a}(−1/t) = 2(−it/L)^{1/2} Σ_{j<M} cos(πa(2j+1)/(2L))
  ϑ_{2L,2j+1}(t)` (the classes `c` and `2L − c` paired, `ϑ_{2L,L} = 0`);
* `eta_neg_inv`: `η(−1/t) = (−it)^{1/2} η(t)` (from Mathlib's `eta_comp_eq_csqrt_I_inv`);
* `thetaSgn_div_eta_S`: `ϑ_{2L,a}(−1/t)/η(−1/t) = (2/√L) Σ_{j<M} cos(πa(2j+1)/(2L))
  ϑ_{2L,2j+1}(t)/η(t)`.
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace QSeries.Modular

/-- `ϑ_{N,a}(z) = Σ_{s∈ℤ} (−1)^s e^{πiz(Ns + a)²/(2N)}`. -/
def thetaSgn (N : ℕ) (a : ℤ) (z : ℂ) : ℂ :=
  ∑' s : ℤ, (-1 : ℂ) ^ s * cexp (π * I * ((N * s + a : ℤ) : ℂ) ^ 2 * z / (2 * N))

lemma neg_one_zpow_eq_cexp (s : ℤ) : (-1 : ℂ) ^ s = cexp (π * I * s) := by
  rw [show π * I * (s : ℂ) = s * (π * I) by ring, Complex.exp_int_mul, Complex.exp_pi_mul_I]

lemma neg_one_zpow_neg (s : ℤ) : (-1 : ℂ) ^ (-s) = (-1 : ℂ) ^ s := by
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

lemma cexp_odd_mul {a : ℤ} (ha : Odd a) (s : ℤ) : cexp (π * I * a * s) = (-1 : ℂ) ^ s := by
  rw [show π * I * (a : ℂ) * s = ((a * s : ℤ) : ℂ) * (π * I) by push_cast; ring,
    Complex.exp_int_mul, Complex.exp_pi_mul_I, zpow_mul, ha.neg_one_zpow]

/-- `ϑ_{N,−a} = ϑ_{N,a}`. -/
lemma thetaSgn_neg (N : ℕ) (a : ℤ) (z : ℂ) : thetaSgn N (-a) z = thetaSgn N a z := by
  rw [thetaSgn, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun s ↦ ?_
  simp only [Equiv.neg_apply, neg_one_zpow_neg]
  congr 3
  push_cast; ring

/-- `ϑ_{N,a+N} = −ϑ_{N,a}`. -/
lemma thetaSgn_add (N : ℕ) (a : ℤ) (z : ℂ) : thetaSgn N (a + N) z = -thetaSgn N a z := by
  symm
  rw [thetaSgn, thetaSgn, ← (Equiv.addRight (1 : ℤ)).tsum_eq, ← tsum_neg]
  refine tsum_congr fun s ↦ ?_
  simp only [Equiv.coe_addRight]
  rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]
  have : ((N * (s + 1) + a : ℤ) : ℂ) = ((N * s + (a + N) : ℤ) : ℂ) := by push_cast; ring
  rw [this]; ring

/-- `ϑ_{N,a}(w) = e^{πia²w/(2N)} ϑ₂(aw/2 + 1/2, Nw/2)`. -/
lemma thetaSgn_eq {N : ℕ} (hN : 0 < N) (a : ℤ) (w : ℂ) :
    thetaSgn N a w =
      cexp (π * I * a ^ 2 * w / (2 * N)) * jacobiTheta₂ (a * w / 2 + 1 / 2) (N * w / 2) := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [thetaSgn, jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun s ↦ ?_
  rw [neg_one_zpow_eq_cexp, jacobiTheta₂_term, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-- `(x⁻¹)^{−1/2}`-type prefactor: `1/(L/u)^{1/2} = (u/L)^{1/2}` for `Re u > 0`. -/
lemma one_div_cpow_half_inv {x : ℂ} (hx : 0 < x.re) :
    1 / (x⁻¹) ^ (1 / 2 : ℂ) = x ^ (1 / 2 : ℂ) := by
  have harg : x.arg ≠ π := fun h ↦ by
    have := (Complex.arg_eq_pi_iff.1 h).1; linarith
  rw [inv_cpow _ _ harg, one_div, inv_inv]

/-- **`S`-law of `ϑ_{2L,a}`** (`a` odd): `ϑ_{2L,a}(−1/t) = (−it/L)^{1/2} Σ_{j<L} e^{πia(2j+1)/(2L)}
ϑ_{2L,2j+1}(t)`. -/
theorem thetaSgn_S {L : ℕ} (hL : 0 < L) {a : ℤ} (ha : Odd a) {t : ℂ} (ht : 0 < t.im) :
    thetaSgn (2 * L) a (-1 / t) = (-I * t / L) ^ (1 / 2 : ℂ) *
      ∑ j ∈ Finset.range L, cexp (π * I * a * (2 * j + 1) / (2 * L)) *
        thetaSgn (2 * L) (2 * j + 1) t := by
  have : NeZero L := ⟨hL.ne'⟩
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have ht0 : t ≠ 0 := fun h ↦ by rw [h, zero_im] at ht; exact lt_irrefl _ ht
  have hN : 0 < 2 * L := by omega
  rw [thetaSgn_eq hN, jacobiTheta₂_functional_equation]
  set z₀ : ℂ := a * (-1 / t) / 2 + 1 / 2 with hz₀
  set τ₀ : ℂ := ((2 * L : ℕ) : ℂ) * (-1 / t) / 2 with hτ₀
  have e1 : z₀ / τ₀ = a / (2 * L) - t / (2 * L) := by
    rw [hz₀, hτ₀]; push_cast; field_simp; ring
  have e2 : -1 / τ₀ = t / L := by rw [hτ₀]; push_cast; field_simp
  have e3 : -I * τ₀ = (-I * t / L)⁻¹ := by
    rw [hτ₀]; push_cast; field_simp; ring_nf; exact I_sq
  have hre : 0 < (-I * t / L).re := by
    rw [show -I * t / L = ((1 / L : ℝ) : ℂ) * (-I * t) by push_cast; ring, re_ofReal_mul]
    simp only [neg_mul, neg_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, neg_neg]
    exact mul_pos (by positivity) ht
  rw [e1, e2, e3, one_div_cpow_half_inv hre]
  -- the dual series, split into residue classes mod `L`
  have hτim : 0 < (t / L).im := by
    rw [show t / L = ((1 / L : ℝ) : ℂ) * t by push_cast; ring, im_ofReal_mul]
    exact mul_pos (by positivity) ht
  set g : ℤ → ℂ := fun n ↦ jacobiTheta₂_term (n + 1) (a / (2 * L) - t / (2 * L)) (t / L) with hg
  have hgs : Summable g := by
    have h := (summable_jacobiTheta₂_term_iff (a / (2 * L) - t / (2 * L)) (t / L)).2 hτim
    exact (Equiv.addRight (1 : ℤ)).summable_iff.2 h
  have hθ : jacobiTheta₂ (a / (2 * L) - t / (2 * L)) (t / L) = ∑' n : ℤ, g n := by
    rw [jacobiTheta₂, ← (Equiv.addRight (1 : ℤ)).tsum_eq]; rfl
  let e : ℤ ≃ Fin L × ℤ := (Int.divModEquiv L).trans (Equiv.prodComm _ _)
  have hge : Summable (g ∘ e.symm) := (e.symm.summable_iff).2 hgs
  have hsplit : ∑' n : ℤ, g n = ∑ r : Fin L, ∑' s : ℤ, g (s * L + ((r : ℕ) : ℤ)) := by
    have h1 : HasSum (g ∘ e.symm) (∑' n : ℤ, g n) := (e.symm.hasSum_iff).2 hgs.hasSum
    have h2 := h1.prod_fiberwise fun r ↦ (hge.prod_factor r).hasSum
    rw [h2.unique (hasSum_fintype _)]
    rfl
  have hr : ∀ r : Fin L, cexp (π * I * a ^ 2 * (-1 / t) / (2 * ((2 * L : ℕ) : ℂ))) *
      cexp (-π * I * z₀ ^ 2 / τ₀) * ∑' s : ℤ, g (s * L + ((r : ℕ) : ℤ)) =
      cexp (π * I * a * (2 * ((r : ℕ) : ℂ) + 1) / (2 * L)) *
        thetaSgn (2 * L) (2 * ((r : ℕ) : ℤ) + 1) t := by
    intro r
    rw [thetaSgn, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun s ↦ ?_
    rw [← cexp_odd_mul ha s, hg]
    simp only [jacobiTheta₂_term]
    simp only [← Complex.exp_add]
    congr 1
    rw [hz₀, hτ₀]
    push_cast
    field_simp
    ring
  rw [hθ, hsplit, ← Fin.sum_univ_eq_sum_range (fun j ↦ cexp (π * I * a * (2 * (j : ℂ) + 1) /
    (2 * L)) * thetaSgn (2 * L) (2 * (j : ℤ) + 1) t) L, ← Finset.sum_congr rfl fun r _ ↦ hr r,
    ← Finset.mul_sum]
  ring

/-- **`S`-law of `ϑ_{2L,a}` with cosines** (`L = 2M + 1`, `a` odd):
`ϑ_{2L,a}(−1/t) = 2(−it/L)^{1/2} Σ_{j<M} cos(πa(2j+1)/(2L)) ϑ_{2L,2j+1}(t)`. -/
theorem thetaSgn_S_cos {M : ℕ} {a : ℤ} (ha : Odd a) {t : ℂ} (ht : 0 < t.im) :
    thetaSgn (2 * (2 * M + 1)) a (-1 / t) = 2 * (-I * t / ((2 * M + 1 : ℕ) : ℂ)) ^ (1 / 2 : ℂ) *
      ∑ j ∈ Finset.range M, (Real.cos (π * a * (2 * j + 1) / (2 * (2 * M + 1))) : ℂ) *
        thetaSgn (2 * (2 * M + 1)) (2 * j + 1) t := by
  set L := 2 * M + 1 with hLdef
  have hL : 0 < L := by omega
  rw [thetaSgn_S hL ha ht]
  set ϑ : ℤ → ℂ := fun c ↦ thetaSgn (2 * L) c t with hϑ
  have hrefl : ∀ c : ℤ, ϑ (2 * L - c) = -ϑ c := fun c ↦ by
    simp only [hϑ]
    rw [show (2 * L - c : ℤ) = -c + ((2 * L : ℕ) : ℤ) by push_cast; ring, thetaSgn_add,
      thetaSgn_neg]
  have hmid : ϑ L = 0 := by
    have h := hrefl L
    rw [show (2 * L - L : ℤ) = L by ring] at h
    have : (2 : ℂ) * ϑ L = 0 := by linear_combination h
    simpa using this
  set f : ℕ → ℂ := fun j ↦ cexp (π * I * a * (2 * j + 1) / (2 * L)) * ϑ (2 * j + 1) with hf
  set h : ℕ → ℂ := fun j ↦ (Real.cos (π * a * (2 * j + 1) / (2 * L)) : ℂ) * ϑ (2 * j + 1) with hh
  have hfL : ∀ j ∈ Finset.range L, f j + f (L - 1 - j) = 2 * h j := by
    intro j hj
    have hj' : j < L := Finset.mem_range.1 hj
    have hc : ((2 * (L - 1 - j) + 1 : ℕ) : ℤ) = 2 * L - (2 * j + 1) := by omega
    simp only [hf, hh]
    rw [show ((2 * ((L - 1 - j : ℕ) : ℂ) + 1)) = (((2 * (L - 1 - j) + 1 : ℕ) : ℤ) : ℂ) by
      push_cast; ring, show (2 * ((L - 1 - j : ℕ) : ℤ) + 1) = ((2 * (L - 1 - j) + 1 : ℕ) : ℤ) by
      push_cast; ring, hc, hrefl]
    have hcos : (Real.cos (π * a * (2 * j + 1) / (2 * L)) : ℂ) =
        (cexp (π * I * a * (2 * j + 1) / (2 * L)) +
          cexp (-(π * I * a * (2 * j + 1) / (2 * L)))) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]
      push_cast
      congr 3 <;> ring
    have hodd : cexp (π * I * a * ((2 * L - (2 * j + 1) : ℤ) : ℂ) / (2 * L)) =
        -cexp (-(π * I * a * (2 * j + 1) / (2 * L))) := by
      have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
      have h1 := cexp_odd_mul ha 1
      rw [zpow_one, Int.cast_one, mul_one] at h1
      rw [← neg_one_mul, ← h1, ← Complex.exp_add]
      congr 1; push_cast; field_simp; ring
    rw [hodd, hcos]
    ring
  have hsum : ∑ j ∈ Finset.range L, f j = ∑ j ∈ Finset.range L, h j := by
    have h2 : ∑ j ∈ Finset.range L, f (L - 1 - j) = ∑ j ∈ Finset.range L, f j :=
      Finset.sum_range_reflect f L
    have : 2 * ∑ j ∈ Finset.range L, f j = 2 * ∑ j ∈ Finset.range L, h j := by
      calc 2 * ∑ j ∈ Finset.range L, f j
          = ∑ j ∈ Finset.range L, f j + ∑ j ∈ Finset.range L, f (L - 1 - j) := by rw [h2]; ring
        _ = ∑ j ∈ Finset.range L, (f j + f (L - 1 - j)) := Finset.sum_add_distrib.symm
        _ = ∑ j ∈ Finset.range L, 2 * h j := Finset.sum_congr rfl hfL
        _ = 2 * ∑ j ∈ Finset.range L, h j := (Finset.mul_sum ..).symm
    exact mul_left_cancel₀ two_ne_zero this
  have hhsym : ∀ j < L, h (L - 1 - j) = h j := by
    intro j hj
    simp only [hh]
    have hc : ((2 * (L - 1 - j) + 1 : ℕ) : ℤ) = 2 * L - (2 * j + 1) := by omega
    rw [show ((2 * ((L - 1 - j : ℕ) : ℝ) + 1)) = (((2 * (L - 1 - j) + 1 : ℕ) : ℤ) : ℝ) by
      push_cast; ring, show (2 * ((L - 1 - j : ℕ) : ℤ) + 1) = ((2 * (L - 1 - j) + 1 : ℕ) : ℤ) by
      push_cast; ring, hc, hrefl]
    have hLr : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    have hcos : Real.cos (π * a * ((2 * L - (2 * j + 1) : ℤ) : ℝ) / (2 * L)) =
        -Real.cos (π * a * (2 * j + 1) / (2 * L)) := by
      obtain ⟨b, rfl⟩ := ha
      rw [show π * ((2 * b + 1 : ℤ) : ℝ) * ((2 * L - (2 * j + 1) : ℤ) : ℝ) / (2 * L) =
          -(π * ((2 * b + 1 : ℤ) : ℝ) * (2 * j + 1) / (2 * L) - π) + (b : ℝ) * (2 * π) by
          push_cast; field_simp; ring]
      rw [Real.cos_add_int_mul_two_pi, Real.cos_neg, Real.cos_sub_pi]
    rw [hcos]; push_cast; ring
  rw [hsum]
  -- the classes `j` and `L − 1 − j` coincide; the middle one is `ϑ_L = 0`
  have hsplit : ∑ j ∈ Finset.range L, h j = 2 * ∑ j ∈ Finset.range M, h j := by
    rw [hLdef, show 2 * M + 1 = M + 1 + M by ring, Finset.sum_range_add, Finset.sum_range_succ]
    have hm : h M = 0 := by
      simp only [hh]
      rw [show (2 * (M : ℤ) + 1) = (L : ℤ) by push_cast [hLdef]; ring, hmid, mul_zero]
    have hr : ∑ j ∈ Finset.range M, h (M + 1 + j) = ∑ j ∈ Finset.range M, h j := by
      rw [← Finset.sum_range_reflect h M]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_range.1 hj
      rw [← hhsym (M + 1 + j) (by omega)]
      congr 1; omega
    rw [hm, hr]; ring
  rw [hsplit, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [hh, hϑ, hLdef]
  push_cast
  ring

/-- `η(−1/t) = (−it)^{1/2} η(t)`. -/
lemma eta_neg_inv {t : ℂ} (ht : 0 < t.im) :
    ModularForm.eta (-1 / t) = (-I * t) ^ (1 / 2 : ℂ) * ModularForm.eta t := by
  have h := ModularForm.eta_comp_eq_csqrt_I_inv (show t ∈ UpperHalfPlane.upperHalfPlaneSet from ht)
  simp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at h
  rw [h, ← mul_assoc]
  congr 1
  have ht0 : t ≠ 0 := fun h ↦ by rw [h, zero_im] at ht; exact lt_irrefl _ ht
  have hargI : (I⁻¹).arg + t.arg ∈ Set.Ioc (-π) π := by
    rw [inv_I, arg_neg_I]
    have h1 : 0 ≤ t.arg := Complex.arg_nonneg_iff.2 ht.le
    have h2 := Complex.arg_le_pi t
    constructor <;> linarith [Real.pi_pos]
  rw [show -I * t = I⁻¹ * t by rw [inv_I], mul_cpow hargI,
    inv_cpow _ _ (by rw [arg_I]; linarith [Real.pi_pos])]
  simp [Complex.sqrt, one_div]

/-- `(−it/L)^{1/2} = (−it)^{1/2}/√L`. -/
lemma cpow_half_div_natCast (u : ℂ) {L : ℕ} (hL : 0 < L) :
    (u / L) ^ (1 / 2 : ℂ) = u ^ (1 / 2 : ℂ) / (Real.sqrt L : ℂ) := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have harg : u.arg + ((L : ℂ)⁻¹).arg ∈ Set.Ioc (-π) π := by
    rw [show ((L : ℂ)⁻¹) = (((L : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.arg_ofReal_of_nonneg (by positivity), add_zero]
    exact ⟨Complex.neg_pi_lt_arg u, Complex.arg_le_pi u⟩
  rw [div_eq_mul_inv u, mul_cpow harg, div_eq_mul_inv (u ^ _)]
  congr 1
  rw [show ((L : ℂ)⁻¹) = (((L : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow (by positivity), Real.inv_rpow hLr.le, ← Real.sqrt_eq_rpow]
  push_cast; rfl

/-- **`S`-law of `ϑ_{2L,a}/η`** (`L = 2M + 1`, `a` odd): `ϑ_{2L,a}(−1/t)/η(−1/t)
= (2/√L) Σ_{j<M} cos(πa(2j+1)/(2L)) ϑ_{2L,2j+1}(t)/η(t)`. -/
theorem thetaSgn_div_eta_S {M : ℕ} {a : ℤ} (ha : Odd a) {t : ℂ} (ht : 0 < t.im) :
    thetaSgn (2 * (2 * M + 1)) a (-1 / t) / ModularForm.eta (-1 / t) =
      2 / (Real.sqrt (2 * M + 1 : ℕ) : ℂ) *
        ∑ j ∈ Finset.range M, (Real.cos (π * a * (2 * j + 1) / (2 * (2 * M + 1))) : ℂ) *
          (thetaSgn (2 * (2 * M + 1)) (2 * j + 1) t / ModularForm.eta t) := by
  have hη : ModularForm.eta t ≠ 0 := ModularForm.eta_ne_zero ht
  have hs : (-I * t) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    have ht0 : t ≠ 0 := fun h ↦ by rw [h, zero_im] at ht; exact lt_irrefl _ ht
    exact fun h ↦ (mul_ne_zero (neg_ne_zero.2 I_ne_zero) ht0) h.1
  have hsq : (Real.sqrt (2 * M + 1 : ℕ) : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero, Real.sqrt_ne_zero']; positivity
  rw [thetaSgn_S_cos ha ht, eta_neg_inv ht, cpow_half_div_natCast _ (by omega), Finset.mul_sum,
    Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [neg_mul] at hs
  field_simp

end QSeries.Modular
