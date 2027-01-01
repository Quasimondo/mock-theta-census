module

public import MockTheta.N73FT106W
import Mathlib.Tactic

/-!
# v98 Theorem 107: the expansions of the lattice values `Ĝ(−Qᵏ)` at the roots of unity

The formal power series of `𝒢(−q^{−k}; q)` at `q = ξe(v)` (`ξ` a primitive `m`-th root of unity,
`k ∈ ℤ`) is `n73f_Sk k m ξ`: by Lemma P78 the `n`-th term vanishes to the order `⌊n/m⌋` at
`v = 0`, so its coefficient of `vᶜ` is that of every partial sum `𝒢_N`, `N ≥ (c + 1)m`
(`n73f_coeff_Sk`). The identity `𝒢_{N+1}(z) = 1 + zq𝒢_N(zq) − zq²𝒢_N(zq²)` gives the recursion
`S_k = 1 − q^{1−k}S_{k−1} + q^{2−k}S_{k−2}` of formal series (`n73f_Sk_rec`), the same as that of
`u_k = Ĝ(−Qᵏ)` with `Q = 1/q`. Starting from Theorem 106 (c) for `u₀ = −P₁`, `u₋₁ = −QP₃`, the
expansions follow for every `k` (`n73f_theorem107`).
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic MockTheta.N60 PowerSeries Finset
open scoped Real

noncomputable section

namespace MockTheta.N73

/-- `q = ξe(v)`. -/
abbrev n73f_qv (ξ v : ℂ) : ℂ := ξ * cexp (2 * π * I * v)

/-- The power series in `v` of `qʲ`, `q = ξe(v)`, `j ∈ ℤ`. -/
def n73f_Tq (ξ : ℂ) (j : ℤ) : PowerSeries ℂ := taylorSer fun v ↦ n73f_qv ξ v ^ j

/-- The `n`-th term `(−q^{−k})ⁿq^{n(n+1)/2}(q; q)ₙ` of `𝒢(−q^{−k}; q)` at `q = ξe(v)`. -/
def n73f_tk (k : ℤ) (ξ : ℂ) (n : ℕ) (v : ℂ) : ℂ :=
  (-n73f_qv ξ v ^ (-k)) ^ n * n73f_qv ξ v ^ (n * (n + 1) / 2) *
    qPochhammer (n73f_qv ξ v) (n73f_qv ξ v) n

/-- The formal power series in `v` of `𝒢(−q^{−k}; q)` at `q = ξe(v)`: the coefficient of `vᶜ`
is the sum of the Taylor coefficients of the terms `n < (c + 1)m`. -/
def n73f_Sk (k : ℤ) (m : ℕ) (ξ : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun c ↦ ∑ n ∈ range ((c + 1) * m), taylorCoeff (n73f_tk k ξ n) c

lemma n73f_qv_ne {ξ : ℂ} (hξ : ξ ≠ 0) (v : ℂ) : n73f_qv ξ v ≠ 0 :=
  mul_ne_zero hξ (Complex.exp_ne_zero _)

lemma n73f_qzpow_diff {ξ : ℂ} (hξ : ξ ≠ 0) (j : ℤ) :
    Differentiable ℂ fun v ↦ n73f_qv ξ v ^ j := fun v ↦
  DifferentiableAt.zpow (by fun_prop) (Or.inl (n73f_qv_ne hξ v))

lemma n73f_tk_eq (k : ℤ) (ξ : ℂ) (n : ℕ) :
    n73f_tk k ξ n = fun v ↦ n73f_qv ξ v ^ (-k * n) * N69.n69_c_f 0 ξ n v := by
  funext v
  simp only [n73f_tk, N69.n69_c_f, N55.n55d_t, pow_zero]
  rw [neg_pow (n73f_qv ξ v ^ (-k)), ← zpow_natCast (n73f_qv ξ v ^ (-k)), ← zpow_mul]
  ring

lemma n73f_tk_diff {ξ : ℂ} {m : ℕ} (hξ : IsPrimitiveRoot ξ m) (hm : 0 < m) (k : ℤ) (n : ℕ) :
    Differentiable ℂ (n73f_tk k ξ n) := by
  rw [n73f_tk_eq]
  exact (n73f_qzpow_diff (hξ.ne_zero hm.ne') _).mul (N69.n69_c_f_differentiable hξ hm 0 n)

lemma n73f_tk_dvd {ξ : ℂ} {m : ℕ} (hξ : IsPrimitiveRoot ξ m) (hm : 0 < m) (k : ℤ) (n : ℕ) :
    (X : PowerSeries ℂ) ^ (n / m) ∣ taylorSer (n73f_tk k ξ n) := by
  rw [n73f_tk_eq, taylorSer_mul ((n73f_qzpow_diff (hξ.ne_zero hm.ne') _).analyticAt 0)
    ((N69.n69_c_f_differentiable hξ hm 0 n).analyticAt 0)]
  exact Dvd.dvd.mul_left (N69.n69_c_X_pow_dvd hξ hm 0 n) _

lemma n73f_G_sum (k : ℤ) (ξ : ℂ) (N : ℕ) :
    (fun v ↦ n73fG (-n73f_qv ξ v ^ (-k)) (n73f_qv ξ v) N) =
      fun v ↦ ∑ n ∈ range N, n73f_tk k ξ n v := rfl

lemma n73f_G_diff {ξ : ℂ} {m : ℕ} (hξ : IsPrimitiveRoot ξ m) (hm : 0 < m) (k : ℤ) (N : ℕ) :
    Differentiable ℂ fun v ↦ n73fG (-n73f_qv ξ v ^ (-k)) (n73f_qv ξ v) N := by
  rw [n73f_G_sum]
  exact Differentiable.fun_sum fun n _ ↦ n73f_tk_diff hξ hm k n

/-- The coefficients of `n73f_Sk` are those of the partial sums `𝒢_N(−q^{−k}; q)` as soon as
`N ≥ (c + 1)m`. -/
theorem n73f_coeff_Sk {ξ : ℂ} {m : ℕ} (hξ : IsPrimitiveRoot ξ m) (hm : 0 < m) (k : ℤ)
    {c N : ℕ} (hN : (c + 1) * m ≤ N) :
    coeff c (n73f_Sk k m ξ) =
      coeff c (taylorSer fun v ↦ n73fG (-n73f_qv ξ v ^ (-k)) (n73f_qv ξ v) N) := by
  rw [n73f_Sk, coeff_mk, n73f_G_sum,
    taylorSer_sum _ fun n _ ↦ (n73f_tk_diff hξ hm k n).analyticAt 0, map_sum]
  simp only [coeff_taylorSer]
  refine sum_subset (range_subset_range.2 hN) fun n _ hn ↦ ?_
  rw [← coeff_taylorSer]
  refine X_pow_dvd_iff.1 (n73f_tk_dvd hξ hm k n) c ?_
  rw [Finset.mem_range, not_lt] at hn
  exact (Nat.le_div_iff_mul_le hm).2 hn

lemma n73f_Gk_rec {q : ℂ} (hq : q ≠ 0) (k : ℤ) (M : ℕ) :
    n73fG (-q ^ (-k)) q (M + 1) = 1 - q ^ (-(k - 1)) * n73fG (-q ^ (-(k - 1))) q M +
      q ^ (-(k - 2)) * n73fG (-q ^ (-(k - 2))) q M := by
  have e1 : -q ^ (-k) * q = -q ^ (-(k - 1)) := by
    rw [show -(k - 1) = -k + 1 by ring, zpow_add_one₀ hq]; ring
  have e2 : -q ^ (-k) * q ^ 2 = -q ^ (-(k - 2)) := by
    rw [show -(k - 2) = -k + 2 by ring, zpow_add₀ hq]; norm_cast; ring
  rw [n73f_G_rec, e1, e2]; ring

lemma n73f_ts3 {a A b B : ℂ → ℂ} (ha : AnalyticAt ℂ a 0) (hA : AnalyticAt ℂ A 0)
    (hb : AnalyticAt ℂ b 0) (hB : AnalyticAt ℂ B 0) :
    taylorSer (fun v ↦ 1 - a v * A v + b v * B v) =
      1 - taylorSer a * taylorSer A + taylorSer b * taylorSer B := by
  rw [taylorSer_add (f := fun v ↦ 1 - a v * A v) (g := fun v ↦ b v * B v)
    (analyticAt_const.sub (ha.mul hA)) (hb.mul hB),
    taylorSer_sub (f := fun _ ↦ (1 : ℂ)) (g := fun v ↦ a v * A v) analyticAt_const (ha.mul hA),
    taylorSer_mul ha hA, taylorSer_mul hb hB, taylorSer_const, map_one]

/-- The formal recursion `S_k = 1 − q^{1−k}S_{k−1} + q^{2−k}S_{k−2}`. -/
theorem n73f_Sk_rec {ξ : ℂ} {m : ℕ} (hξ : IsPrimitiveRoot ξ m) (hm : 0 < m) (k : ℤ) :
    n73f_Sk k m ξ = 1 - n73f_Tq ξ (-(k - 1)) * n73f_Sk (k - 1) m ξ +
      n73f_Tq ξ (-(k - 2)) * n73f_Sk (k - 2) m ξ := by
  have hξ0 : ξ ≠ 0 := hξ.ne_zero hm.ne'
  ext c
  set N := (c + 1) * m
  rw [n73f_coeff_Sk hξ hm k (N := N + 1) (by omega)]
  have hf : (fun v ↦ n73fG (-n73f_qv ξ v ^ (-k)) (n73f_qv ξ v) (N + 1)) = fun v ↦
      1 - n73f_qv ξ v ^ (-(k - 1)) * n73fG (-n73f_qv ξ v ^ (-(k - 1))) (n73f_qv ξ v) N +
      n73f_qv ξ v ^ (-(k - 2)) * n73fG (-n73f_qv ξ v ^ (-(k - 2))) (n73f_qv ξ v) N := by
    funext v; exact n73f_Gk_rec (n73f_qv_ne hξ0 v) k N
  have hd := fun j : ℤ ↦ (n73f_qzpow_diff hξ0 j).analyticAt 0
  have hg := fun j : ℤ ↦ (n73f_G_diff hξ hm j N).analyticAt 0
  rw [hf, n73f_ts3 (hd _) (hg _) (hd _) (hg _)]
  simp only [map_add, map_sub, coeff_mul, n73f_Tq]
  have hco : ∀ (j : ℤ) (i : ℕ), i ≤ c →
      coeff i (taylorSer fun v ↦ n73fG (-n73f_qv ξ v ^ (-j)) (n73f_qv ξ v) N) =
        coeff i (n73f_Sk j m ξ) := fun j i hi ↦
    (n73f_coeff_Sk hξ hm j (Nat.mul_le_mul_right m (by omega))).symm
  have hs : ∀ j : ℤ, ∑ p ∈ antidiagonal c, coeff p.1 (taylorSer fun v ↦ n73f_qv ξ v ^ (-j)) *
      coeff p.2 (taylorSer fun v ↦ n73fG (-n73f_qv ξ v ^ (-j)) (n73f_qv ξ v) N) =
      ∑ p ∈ antidiagonal c, coeff p.1 (taylorSer fun v ↦ n73f_qv ξ v ^ (-j)) *
        coeff p.2 (n73f_Sk j m ξ) := fun j ↦
    sum_congr rfl fun p hp ↦ by
      rw [hco j p.2 (by rw [HasAntidiagonal.mem_antidiagonal] at hp; omega)]
  rw [hs, hs]

lemma n73f_Tq_mul {ξ : ℂ} (hξ : ξ ≠ 0) (a b : ℤ) :
    n73f_Tq ξ a * n73f_Tq ξ b = n73f_Tq ξ (a + b) := by
  rw [n73f_Tq, n73f_Tq, ← taylorSer_mul ((n73f_qzpow_diff hξ a).analyticAt 0)
    ((n73f_qzpow_diff hξ b).analyticAt 0), n73f_Tq]
  congr 1; funext v; rw [zpow_add₀ (n73f_qv_ne hξ v)]

lemma n73f_Tq_zero (ξ : ℂ) : n73f_Tq ξ 0 = 1 := by
  simp only [n73f_Tq, zpow_zero]; rw [taylorSer_const, map_one]

lemma n73f_Sk_zero {ξ : ℂ} (m : ℕ) : n73f_Sk 0 m ξ = N69.n69_c_ser 0 m ξ := by
  ext c
  simp only [n73f_Sk, N69.n69_c_ser, coeff_mk]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [n73f_tk_eq]; simp

lemma n73f_Sk_neg_one {ξ : ℂ} (m : ℕ) : n73f_Sk (-1) m ξ = N69.n69_c_ser 1 m ξ := by
  ext c
  simp only [n73f_Sk, N69.n69_c_ser, coeff_mk]
  refine sum_congr rfl fun n _ ↦ ?_
  congr 1

/-- The expansion of `Qʲ = e(w)ʲ` at `w₀` (`ξ = e(w₀)⁻¹`), in the variable `w − w₀`. -/
lemma n73f_Q_ser (w₀ : ℚ) {l : Filter ℂ} (hl : l ≤ 𝓝 ((w₀ : ℝ) : ℂ)) (j : ℤ) :
    HasSerExp (fun w ↦ cexp (2 * π * I * w) ^ j) l ((w₀ : ℝ) : ℂ)
      (PowerSeries.rescale (-1) (n73f_Tq (cexp (2 * π * I * (w₀ : ℂ)))⁻¹ (-j))) := by
  have hd : Differentiable ℂ fun w : ℂ ↦ cexp (2 * π * I * w) ^ j := fun w ↦
    DifferentiableAt.zpow (by fun_prop) (Or.inl (Complex.exp_ne_zero _))
  have h := hasSerExp_of_differentiable hd hl
  convert h using 1
  rw [n73f_Tq, ← taylorSer_comp_neg]
  congr 1; funext t
  rw [n73f_qv, ← Complex.exp_neg, ← Complex.exp_add, zpow_neg, ← inv_zpow, ← Complex.exp_neg,
    ofReal_ratCast]
  congr 2; ring

/-- **v98 Theorem 107**, given Theorem 103 in analytic form (as in `n73f_theorem105_full`). Let
`ζ = e(w₀)` be a root of unity of order `m` (`w₀` rational), `K ≥ 0`, `w → w₀` inside the cone
`|Re w − w₀| ≤ K Im w` in the upper half-plane (`Q = e(w) → ζ` non-tangentially inside the disc),
and `u_k` (`k ∈ ℤ`) with `u_k = 1 − Q^{k−1}u_{k−1} + Q^{k−2}u_{k−2}` near `w₀` in the cone,
`u₀ = −P₁`, `u₋₁ = −Q·P₃` (Theorem 103: `Ĝ(−1) = −P₁`, `Ĝ(−1/Q) = −QP₃`). Then for every `k ∈ ℤ`,
`u_k` has to all orders the expansion given by the formal power series `n73f_Sk k m ζ⁻¹` of
`𝒢(−q^{−k}; q)` at `q = 1/Q = ζ⁻¹e(v)`, `v = −(w − w₀)`; the coefficients of that series are
those of the partial sums `𝒢_N`, `N ≥ (c + 1)m`, and they satisfy the recursion of the `u_k`.

Scope: Theorem 103 (in the repository a statement about formal power series,
`MockTheta.ZS.theorem103_v96`) and the recursion of `u_k = Ĝ(−Qᵏ)` enter as hypotheses on the
cone; the expansions are `HasSerExp` in the variable `w − w₀`, so the series appear as
`rescale (−1)` of the series in `v`.
[formalises: v98 Theorem 107 (given Theorem 103)] -/
theorem n73f_theorem107 (w₀ : ℚ) (K : ℝ) (u : ℤ → ℂ → ℂ)
    (hrec : ∀ k : ℤ, ∀ᶠ w in 𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ),
      u k w = 1 - cexp (2 * π * I * w) ^ (k - 1) * u (k - 1) w +
        cexp (2 * π * I * w) ^ (k - 2) * u (k - 2) w)
    (h103 : ∀ᶠ w in 𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ),
      u 0 w = -n60f_P1 w ∧ u (-1) w = -(cexp (2 * π * I * w) * n60f_P3 w)) :
    (∀ k : ℤ, HasSerExp (u k) (𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ)) ((w₀ : ℝ) : ℂ)
      (PowerSeries.rescale (-1) (n73f_Sk k w₀.den (cexp (2 * π * I * (w₀ : ℂ)))⁻¹))) ∧
    (∀ (k : ℤ) (c N : ℕ), (c + 1) * w₀.den ≤ N →
      coeff c (n73f_Sk k w₀.den (cexp (2 * π * I * (w₀ : ℂ)))⁻¹) =
        coeff c (taylorSer fun v ↦ n73fG (-n73f_qv (cexp (2 * π * I * (w₀ : ℂ)))⁻¹ v ^ (-k))
          (n73f_qv (cexp (2 * π * I * (w₀ : ℂ)))⁻¹ v) N)) ∧
    ∀ k : ℤ, n73f_Sk k w₀.den (cexp (2 * π * I * (w₀ : ℂ)))⁻¹ =
      1 - n73f_Tq (cexp (2 * π * I * (w₀ : ℂ)))⁻¹ (-(k - 1)) *
        n73f_Sk (k - 1) w₀.den (cexp (2 * π * I * (w₀ : ℂ)))⁻¹ +
      n73f_Tq (cexp (2 * π * I * (w₀ : ℂ)))⁻¹ (-(k - 2)) *
        n73f_Sk (k - 2) w₀.den (cexp (2 * π * I * (w₀ : ℂ)))⁻¹ := by
  set l := 𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ)
  set ξ := (cexp (2 * π * I * (w₀ : ℂ)))⁻¹ with hξdef
  set m := w₀.den
  have hξ : IsPrimitiveRoot ξ m := (n73f_xi_prim w₀).inv
  have hm : 0 < m := w₀.den_pos
  have hξ0 : ξ ≠ 0 := hξ.ne_zero hm.ne'
  have hl : l ≤ 𝓝 ((w₀ : ℝ) : ℂ) := nhdsWithin_le_nhds
  refine ⟨?_, fun k c N hN ↦ n73f_coeff_Sk hξ hm k hN, n73f_Sk_rec hξ hm⟩
  set P : ℤ → Prop := fun k ↦ HasSerExp (u k) l ((w₀ : ℝ) : ℂ)
    (PowerSeries.rescale (-1) (n73f_Sk k m ξ))
  have h1 : HasSerExp (fun _ ↦ (1 : ℂ)) l ((w₀ : ℝ) : ℂ) 1 := by
    have := hasSerExp_of_differentiable (differentiable_const (1 : ℂ)) hl
    rwa [taylorSer_const, map_one] at this
  have hQ := n73f_Q_ser w₀ hl
  have up : ∀ k, P k → P (k - 1) → P (k + 1) := by
    intro k hk hk1
    have h := (h1.add ((hQ k).mul hl hk).neg).add ((hQ (k - 1)).mul hl hk1)
    have e : PowerSeries.rescale (-1) (n73f_Sk (k + 1) m ξ) =
        1 + -(PowerSeries.rescale (-1) (n73f_Tq ξ (-k)) *
          PowerSeries.rescale (-1) (n73f_Sk k m ξ)) +
        PowerSeries.rescale (-1) (n73f_Tq ξ (-(k - 1))) *
          PowerSeries.rescale (-1) (n73f_Sk (k - 1) m ξ) := by
      rw [n73f_Sk_rec hξ hm]
      simp only [map_add, map_sub, map_mul, map_one, add_sub_cancel_right,
        show k + 1 - 2 = k - 1 by ring]
      ring
    change HasSerExp (u (k + 1)) l _ _
    rw [e]
    refine h.congr' ?_
    filter_upwards [hrec (k + 1)] with w hw
    rw [hw]; simp only [add_sub_cancel_right, show k + 1 - 2 = k - 1 by ring]; ring
  have down : ∀ k, P k → P (k - 1) → P (k - 2) := by
    intro k hk hk1
    have h := (hQ (-(k - 2))).mul hl ((hk.add h1.neg).add ((hQ (k - 1)).mul hl hk1))
    have e : PowerSeries.rescale (-1) (n73f_Sk (k - 2) m ξ) =
        PowerSeries.rescale (-1) (n73f_Tq ξ (-(-(k - 2)))) *
          (PowerSeries.rescale (-1) (n73f_Sk k m ξ) + -1 +
            PowerSeries.rescale (-1) (n73f_Tq ξ (-(k - 1))) *
              PowerSeries.rescale (-1) (n73f_Sk (k - 1) m ξ)) := by
      have hT : n73f_Tq ξ (-(-(k - 2))) * n73f_Tq ξ (-(k - 2)) = 1 := by
        rw [n73f_Tq_mul hξ0, show -(-(k - 2)) + -(k - 2) = 0 by ring, n73f_Tq_zero]
      have hr := n73f_Sk_rec hξ hm k
      have : n73f_Sk (k - 2) m ξ = n73f_Tq ξ (-(-(k - 2))) *
          (n73f_Sk k m ξ + -1 + n73f_Tq ξ (-(k - 1)) * n73f_Sk (k - 1) m ξ) := by
        rw [hr]
        linear_combination (-(n73f_Sk (k - 2) m ξ)) * hT
      rw [this]
      simp only [map_add, map_mul, map_neg, map_one]
    change HasSerExp (u (k - 2)) l _ _
    rw [e]
    refine h.congr' ?_
    filter_upwards [hrec k] with w hw
    have hz : cexp (2 * π * I * w) ^ (k - 2) ≠ 0 := zpow_ne_zero _ (Complex.exp_ne_zero _)
    rw [hw, zpow_neg]; field_simp; ring
  have hc : (cexp (2 * π * I * (w₀ : ℂ)))⁻¹ = ξ := rfl
  obtain ⟨p1, p3⟩ := n73f_P_ser w₀ K
  have base0 : P 0 := by
    change HasSerExp (u 0) l _ _
    rw [n73f_Sk_zero, ← neg_neg (PowerSeries.rescale (-1) (N69.n69_c_ser 0 m ξ))]
    refine p1.neg.congr' ?_
    filter_upwards [h103] with w hw; rw [hw.1]
  have base1 : P (-1) := by
    change HasSerExp (u (-1)) l _ _
    have h := ((hQ 1).mul hl p3).neg
    have hT1 : taylorSer (fun v ↦ (cexp (2 * π * I * (w₀ : ℂ)))⁻¹ * cexp (2 * π * I * v)) =
        n73f_Tq ξ 1 := by
      rw [n73f_Tq]; congr 1; funext v; rw [zpow_one]
    rw [hT1] at h
    have e : PowerSeries.rescale (-1) (n73f_Sk (-1) m ξ) =
        -(PowerSeries.rescale (-1) (n73f_Tq ξ (-1)) *
          -PowerSeries.rescale (-1) (n73f_Tq ξ 1 * N69.n69_c_ser 1 m ξ)) := by
      rw [n73f_Sk_neg_one, mul_neg, neg_neg, ← map_mul, ← mul_assoc, n73f_Tq_mul hξ0,
        show (-1 : ℤ) + 1 = 0 by norm_num, n73f_Tq_zero, one_mul]
    rw [e]
    refine h.congr' ?_
    filter_upwards [h103] with w hw; rw [hw.2, zpow_one]
  have all : ∀ k : ℤ, P k ∧ P (k - 1) := by
    intro k
    induction k using Int.induction_on with
    | zero => simpa using ⟨base0, base1⟩
    | succ n ih => exact ⟨up n ih.1 ih.2, by simpa using ih.1⟩
    | pred n ih =>
      refine ⟨by simpa using ih.2, ?_⟩
      have := down (-(n : ℤ)) ih.1 ih.2
      simpa [show -(n : ℤ) - 2 = -(n : ℤ) - 1 - 1 by ring] using this
  exact fun k ↦ (all k).1

end MockTheta.N73
