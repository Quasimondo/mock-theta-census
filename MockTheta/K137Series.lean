module

public import MockTheta.K139
public import MockTheta.ForMathlib.ValuedNonarchimedean
import Mathlib.Tactic

/-!
# The infinite sums over `d` of Lemmas P109, P111, P112 (v137–v139)

The generating functions `F_m`, `H_m` (Lemma P109), `ℱ_m`, `ℋ_m` (Lemma P111) and `ℋ₋₁`
(Lemma P112) are sums over `d ≥ 0` of Laurent series in `z`. The files `K137P109`, `K138`, `K139`
treat their truncations `kf_FD`, `kf_HD`. Here the sums themselves are formed, as `X`-adic sums
(`HasSum` in `K⸨X⸩`, `z = X`): the coefficient of `zᴺ` of the truncation at `D` does not depend on
`D` once `D > N + j` (`kf_hasSum_stable`), so the terms tend to `0`. The truncated identities pass
to the limit, and the boundary terms of the certificates tend to `0`.
-/

open Finset Filter Topology WithZero
open scoped LaurentSeries

@[expose] public section

namespace MockTheta.K4

variable {K : Type*} [Field K]

/-! ## A series whose partial sums have stable coefficients -/

/-- If the coefficient of `zⁱ` of `Σ_{d<D} t_d` is `g i` for all `D > i + m`, then `t` is summable
and its sum has the coefficients `g`. -/
lemma kf_hasSum_stable {t : ℕ → K⸨X⸩} {g : ℤ → K} (m : ℕ)
    (h : ∀ (i : ℤ) (D : ℕ), (i + m).toNat + 1 ≤ D → (∑ d ∈ range D, t d).coeff i = g i) :
    HasSum t (∑' d, t d) ∧ ∀ i, (∑' d, t d).coeff i = g i := by
  have hz : ∀ d : ℕ, ∀ n : ℤ, n < (d : ℤ) + 1 - m → (t (d + 1)).coeff n = 0 := by
    intro d n hn
    have h1 := h n (d + 2) (by omega)
    have h2 := h n (d + 1) (by omega)
    rw [sum_range_succ, HahnSeries.coeff_add, h2] at h1
    linear_combination h1
  have hv : ∀ d : ℕ, Valued.v (t (d + 1)) ≤ exp (-(d : ℤ) + (m - 1)) := by
    intro d
    rw [show -(d : ℤ) + (m - 1) = -((d : ℤ) + 1 - m) by ring]
    exact (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero K).2 (hz d)
  have hS : Summable t :=
    (summable_nat_add_iff 1).1 (LaurentSeries.summable_of_valuation_le _ hv)
  refine ⟨hS.hasSum, fun i ↦ ?_⟩
  set D := (i + m).toNat + 1 with hD
  have hT := (hasSum_nat_add_iff' D).2 hS.hasSum
  have hv' : ∀ d, Valued.v (t (d + D)) ≤ exp (-((D : ℤ) - m)) := by
    intro d
    obtain ⟨e, he⟩ : ∃ e, d + D = e + 1 := ⟨d + D - 1, by omega⟩
    rw [he]; exact (hv e).trans (exp_le_exp.2 (by omega))
  have hc := (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero K).1
    (LaurentSeries.valuation_le_of_hasSum hT _ hv') i (by omega)
  rw [HahnSeries.coeff_sub, h i D le_rfl, sub_eq_zero] at hc
  exact hc

/-- A sequence of Laurent series whose coefficients below `zᴰ` vanish tends to `0`. -/
lemma kf_tendsto_zero {g : ℕ → K⸨X⸩} (h : ∀ (D : ℕ) (N : ℤ), N < D → (g D).coeff N = 0) :
    Tendsto g atTop (𝓝 0) :=
  LaurentSeries.tendsto_zero_of_valuation_le fun D' ↦ by
    filter_upwards [eventually_ge_atTop D'.toNat] with D hD
    exact (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero K).2 fun n hn ↦ h D n (by omega)

/-! ## The sums `Σ_d Q^{cd}wʲR_d/(Qw; Q)_{2d}` and `Σ_d Q^{cd}wʲS_d/(Qw; Q)_{2d}` -/

/-- `Σ_{d≥0} Q^{cd}wʲR_d/((Qw; Q)_{2d}(1 − z))`: `F_m/(1 − z)` for `(j, c) = (m, 2m+1)`,
`ℱ_m/(1 − z)` for `(m+1, 2m+2)`. -/
noncomputable def kf_Fs (Q : K) (j c : ℕ) : K⸨X⸩ := ∑' d, kf_Ft Q j c d

/-- `Σ_{d≥0} Q^{cd}wʲS_d/((Qw; Q)_{2d}(1 − z))`: `H_m/(1 − z)` for `(j, c) = (m, 2m+2)`,
`ℋ_m/(1 − z)` for `(m+1, 2m+3)`, `ℋ₋₁/(1 − z)` for `(0, 1)`. -/
noncomputable def kf_Hs (Q : K) (j c : ℕ) : K⸨X⸩ := ∑' d, kf_Ht Q j c d

theorem kf_Fs_spec (Q : K) (hQ : Q ≠ 0) (j c : ℕ) :
    HasSum (kf_Ft Q j c) (kf_Fs Q j c) ∧
      ∀ N : ℤ, (kf_Fs Q j c).coeff N = kf_P Q 0 0 (N + j) (2 * N + 2 * j + 1 - c) :=
  kf_hasSum_stable j fun _ _ hD ↦ kf_FD_coeff Q hQ rfl rfl hD

theorem kf_Hs_spec (Q : K) (hQ : Q ≠ 0) (j c : ℕ) :
    HasSum (kf_Ht Q j (c + 1)) (kf_Hs Q j (c + 1)) ∧
      ∀ N : ℤ, (kf_Hs Q j (c + 1)).coeff N = kf_J Q (N + j) (2 * N + 2 * j + 1 - c) :=
  kf_hasSum_stable j fun _ _ hD ↦ kf_HD_coeff Q hQ rfl rfl hD

lemma kf_FD_tendsto (Q : K) (hQ : Q ≠ 0) (j c : ℕ) :
    Tendsto (fun D ↦ kf_FD Q j c D) atTop (𝓝 (kf_Fs Q j c)) :=
  (kf_Fs_spec Q hQ j c).1.tendsto_sum_nat

lemma kf_HD_tendsto (Q : K) (hQ : Q ≠ 0) (j c : ℕ) (hc : 1 ≤ c) :
    Tendsto (fun D ↦ kf_HD Q j c D) atTop (𝓝 (kf_Hs Q j c)) := by
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  exact (kf_Hs_spec Q hQ j c).1.tendsto_sum_nat

lemma kf_FD_tendsto' (Q : K) (hQ : Q ≠ 0) (j c : ℕ) :
    Tendsto (fun D ↦ kf_FD Q j c (D + 1)) atTop (𝓝 (kf_Fs Q j c)) :=
  (kf_FD_tendsto Q hQ j c).comp (tendsto_add_atTop_nat 1)

lemma kf_HD_tendsto' (Q : K) (hQ : Q ≠ 0) (j c : ℕ) (hc : 1 ≤ c) :
    Tendsto (fun D ↦ kf_HD Q j c (D + 1)) atTop (𝓝 (kf_Hs Q j c)) :=
  (kf_HD_tendsto Q hQ j c hc).comp (tendsto_add_atTop_nat 1)

/-! ## Lemma P109 -/

/-- **Lemma P109 (a)** (v137): `Σ_i zⁱ·K(i, m) = F_m/(1 − z)` and `Σ_i zⁱ·J(i, m) = H_m/(1 − z)`,
with `F_m/(1 − z) = Σ_{d≥0} Q^{(2m+1)d}wᵐR_d/((Qw; Q)_{2d}(1 − z))` and `H_m/(1 − z)` likewise
(`S_d`, `Q^{(2m+2)d}`) as `X`-adically convergent sums.

Scope: Laurent series in `z` (`K⸨X⸩`, `w = z⁻¹`) over a field `K` with `Q ≠ 0`; the sums over `d`
are `kf_Fs`, `kf_Hs`, with `HasSum`; "Σ_{i≥−m}" is the statement for all `i` (`K(i, m)`, `J(i, m)`
vanish for `i < −m`).

[formalises: v137 Lemma P109 (a)] -/
theorem kf_lemmaP109a_sum (Q : K) (hQ : Q ≠ 0) (m : ℕ) :
    (HasSum (kf_Ft Q m (2 * m + 1)) (kf_Fs Q m (2 * m + 1)) ∧
      ∀ i : ℤ, (kf_Fs Q m (2 * m + 1)).coeff i = kf_K Q i m) ∧
    (HasSum (kf_Ht Q m (2 * m + 2)) (kf_Hs Q m (2 * m + 2)) ∧
      ∀ i : ℤ, (kf_Hs Q m (2 * m + 2)).coeff i = kf_Jm Q i m) := by
  obtain ⟨hF, hFc⟩ := kf_Fs_spec Q hQ m (2 * m + 1)
  obtain ⟨hH, hHc⟩ := kf_Hs_spec Q hQ m (2 * m + 1)
  refine ⟨⟨hF, fun i ↦ ?_⟩, ⟨hH, fun i ↦ ?_⟩⟩
  · rw [hFc, kf_K]; congr 1; push_cast; ring
  · rw [hHc, kf_Jm]; congr 1; push_cast; ring

/-- **Lemma P109 (c)** (v137), for the sums: the system in `m`,
`Q·F_m − (1 + Q)F_{m+1} + F_{m+2} = wᵐ(Q − w)(1 − w) + Q^{2m+2}(F_m − H_m)` and
`Q·H_m − (1 + Q)H_{m+1} + H_{m+2} = Q^{2m+3}(H_m − Q·F_{m+1})`, all divided by `1 − z`.

Scope: Laurent series in `z` over a field `K` with `Q ≠ 0`; `F_m/(1 − z)`, `H_m/(1 − z)` are the
`X`-adic sums `kf_Fs`, `kf_Hs` (Lemma P109 (a)); the identities are the limits of the truncated
ones (`kf_lemmaP109c`). This is the addendum's (a), (b) rearranged.

[formalises: v137 Lemma P109 (c)] -/
theorem kf_lemmaP109c_sum (Q : K) (hQ : Q ≠ 0) (m : ℕ) :
    kf_q Q * kf_Fs Q m (2 * m + 1) - (1 + kf_q Q) * kf_Fs Q (m + 1) (2 * m + 1 + 2) +
        kf_Fs Q (m + 2) (2 * m + 1 + 4) =
      kf_w ^ m * (kf_q Q - kf_w) * (1 - kf_w) * kf_psi Q 0 +
        kf_q Q ^ (2 * m + 1 + 1) * (kf_Fs Q m (2 * m + 1) - kf_Hs Q m (2 * m + 1 + 1)) ∧
    kf_q Q * kf_Hs Q m (2 * m + 2) - (1 + kf_q Q) * kf_Hs Q (m + 1) (2 * m + 2 + 2) +
        kf_Hs Q (m + 2) (2 * m + 2 + 4) =
      kf_q Q ^ (2 * m + 2 + 1) *
        (kf_Hs Q m (2 * m + 2) - kf_q Q * kf_Fs Q (m + 1) (2 * m + 2 + 1)) := by
  constructor
  · have hL := (((tendsto_const_nhds (x := kf_q Q)).mul (kf_FD_tendsto' Q hQ m (2 * m + 1))).sub
      ((tendsto_const_nhds (x := 1 + kf_q Q)).mul
        (kf_FD_tendsto' Q hQ (m + 1) (2 * m + 1 + 2)))).add
      (kf_FD_tendsto' Q hQ (m + 2) (2 * m + 1 + 4))
    have hR := (tendsto_const_nhds (x := kf_w ^ m * (kf_q Q - kf_w) * (1 - kf_w) *
      kf_psi Q 0)).add ((tendsto_const_nhds (x := kf_q Q ^ (2 * m + 1 + 1))).mul
        ((kf_FD_tendsto Q hQ m (2 * m + 1)).sub (kf_HD_tendsto Q hQ m (2 * m + 1 + 1) (by omega))))
    exact tendsto_nhds_unique hL (hR.congr fun D ↦ ((kf_lemmaP109c Q hQ m D).1).symm)
  · have hL := (((tendsto_const_nhds (x := kf_q Q)).mul
      (kf_HD_tendsto' Q hQ m (2 * m + 2) (by omega))).sub
      ((tendsto_const_nhds (x := 1 + kf_q Q)).mul
        (kf_HD_tendsto' Q hQ (m + 1) (2 * m + 2 + 2) (by omega)))).add
      (kf_HD_tendsto' Q hQ (m + 2) (2 * m + 2 + 4) (by omega))
    have hR := (tendsto_const_nhds (x := kf_q Q ^ (2 * m + 2 + 1))).mul
        ((kf_HD_tendsto Q hQ m (2 * m + 2) (by omega)).sub
          ((tendsto_const_nhds (x := kf_q Q)).mul (kf_FD_tendsto Q hQ (m + 1) (2 * m + 2 + 1))))
    exact tendsto_nhds_unique hL (hR.congr fun D ↦ ((kf_lemmaP109c Q hQ m D).2).symm)

/-- **Lemma P109 (d)** (v137), for the sums: (A) `F₁ = F₀ − H₀ − (1 − w)` and
(B) `H₁ = (1 + Q)H₀ − Q²F₀`, all divided by `1 − z`.

Scope: Laurent series in `z` over a field `K` with `Q ≠ 0`; `F_m/(1 − z)`, `H_m/(1 − z)` are the
`X`-adic sums `kf_Fs`, `kf_Hs`; the identities are the limits of the truncated ones
(`kf_lemmaP109d`), whose boundary terms tend to `0`.

[formalises: v137 Lemma P109 (d)] -/
theorem kf_lemmaP109d_sum (Q : K) (hQ : Q ≠ 0) :
    kf_Fs Q 1 3 = kf_Fs Q 0 1 - kf_Hs Q 0 2 - (1 - kf_w) * kf_psi Q 0 ∧
    kf_Hs Q 1 4 = (1 + kf_q Q) * kf_Hs Q 0 2 - kf_q Q ^ 2 * kf_Fs Q 0 1 := by
  constructor
  · have hL := (((kf_FD_tendsto' Q hQ 0 1).sub (kf_FD_tendsto' Q hQ 1 3)).sub
      (kf_HD_tendsto' Q hQ 0 2 (by omega))).sub
      (tendsto_const_nhds (x := (1 - kf_w) * kf_psi Q 0))
    have hG : Tendsto (fun D ↦ kf_GA Q D) atTop (𝓝 0) :=
      kf_tendsto_zero fun _ _ hN ↦ kf_GA_coeff Q hN
    have h := tendsto_nhds_unique (hL.congr fun D ↦ (kf_lemmaP109d Q hQ D).1) hG
    linear_combination -h
  · have hL := (((kf_HD_tendsto' Q hQ 1 4 (by omega)).sub
      ((tendsto_const_nhds (x := 1 + kf_q Q)).mul (kf_HD_tendsto' Q hQ 0 2 (by omega)))).add
      ((tendsto_const_nhds (x := kf_q Q ^ 2)).mul (kf_FD_tendsto' Q hQ 0 1)))
    have hG : Tendsto (fun D ↦ kf_GB Q D) atTop (𝓝 0) :=
      kf_tendsto_zero fun _ _ hN ↦ kf_GB_coeff Q hN
    have h := tendsto_nhds_unique (hL.congr fun D ↦ (kf_lemmaP109d Q hQ D).2.1) hG
    linear_combination h

/-- **Lemma P109** (v137), all four parts: (a) the generating functions `F_m/(1 − z)`,
`H_m/(1 − z)` as sums over `d` with the coefficients `K(i, m)`, `J(i, m)`; (b) the polynomials
`R_d`, `S_d` and the recurrence (R); (c) the system in `m`; (d) the initial relations (A), (B).

Scope: Laurent series in `z` (`K⸨X⸩`, `w = z⁻¹`) over a field `K` with `Q ≠ 0`; the sums over `d`
are `X`-adic (`kf_Fs`, `kf_Hs`), all divided by `1 − z`; (b) with the index shifted by one as in
`kf_lemmaP109b`.

[formalises: v137 Lemma P109] -/
theorem kf_lemmaP109 (Q : K) (hQ : Q ≠ 0) :
    (∀ m : ℕ, (HasSum (kf_Ft Q m (2 * m + 1)) (kf_Fs Q m (2 * m + 1)) ∧
      ∀ i : ℤ, (kf_Fs Q m (2 * m + 1)).coeff i = kf_K Q i m) ∧
      (HasSum (kf_Ht Q m (2 * m + 2)) (kf_Hs Q m (2 * m + 2)) ∧
      ∀ i : ℤ, (kf_Hs Q m (2 * m + 2)).coeff i = kf_Jm Q i m)) ∧
    (kf_R Q 0 = 1 ∧ kf_S Q 0 = 0 ∧
      (∀ d, kf_R Q (d + 1) = kf_R Q d - kf_q Q ^ d * kf_S Q d) ∧
      (∀ d, kf_S Q (d + 1) = kf_S Q d - kf_q Q ^ (d + 1) * kf_w * kf_R Q d) ∧
      (∀ d, kf_q Q ^ d * kf_S Q d = kf_R Q d - kf_R Q (d + 1)) ∧
      (∀ d, kf_R Q (d + 2) = (1 + kf_q Q) * kf_R Q (d + 1) -
        kf_q Q * (1 - kf_q Q ^ (2 * d + 1) * kf_w) * kf_R Q d)) ∧
    (∀ m : ℕ, kf_q Q * kf_Fs Q m (2 * m + 1) - (1 + kf_q Q) * kf_Fs Q (m + 1) (2 * m + 1 + 2) +
        kf_Fs Q (m + 2) (2 * m + 1 + 4) =
      kf_w ^ m * (kf_q Q - kf_w) * (1 - kf_w) * kf_psi Q 0 +
        kf_q Q ^ (2 * m + 1 + 1) * (kf_Fs Q m (2 * m + 1) - kf_Hs Q m (2 * m + 1 + 1)) ∧
      kf_q Q * kf_Hs Q m (2 * m + 2) - (1 + kf_q Q) * kf_Hs Q (m + 1) (2 * m + 2 + 2) +
        kf_Hs Q (m + 2) (2 * m + 2 + 4) =
      kf_q Q ^ (2 * m + 2 + 1) *
        (kf_Hs Q m (2 * m + 2) - kf_q Q * kf_Fs Q (m + 1) (2 * m + 2 + 1))) ∧
    (kf_Fs Q 1 3 = kf_Fs Q 0 1 - kf_Hs Q 0 2 - (1 - kf_w) * kf_psi Q 0 ∧
      kf_Hs Q 1 4 = (1 + kf_q Q) * kf_Hs Q 0 2 - kf_q Q ^ 2 * kf_Fs Q 0 1) :=
  ⟨kf_lemmaP109a_sum Q hQ, kf_lemmaP109b Q hQ, kf_lemmaP109c_sum Q hQ, kf_lemmaP109d_sum Q hQ⟩

/-! ## Lemma P111 -/

/-- **Lemma P111 (a)** (v138): `Σ_i zⁱ·K°(i, m) = ℱ_m/(1 − z)` and `Σ_i zⁱ·J°(i, m) = ℋ_m/(1 − z)`,
with `ℱ_m/(1 − z) = Σ_{d≥0} Q^{(2m+2)d}w^{m+1}R_d/((Qw; Q)_{2d}(1 − z))` and `ℋ_m/(1 − z)`
likewise (`S_d`, `Q^{(2m+3)d}`) as `X`-adically convergent sums.

Scope: Laurent series in `z` (`K⸨X⸩`, `w = z⁻¹`) over a field `K` with `Q ≠ 0`; the sums over `d`
are `kf_Fs`, `kf_Hs`, with `HasSum`; "Σ_{i≥−m−1}" is the statement for all `i`.

[formalises: v138 Lemma P111 (a)] -/
theorem kf_lemmaP111a_sum (Q : K) (hQ : Q ≠ 0) (m : ℕ) :
    (HasSum (kf_Ft Q (m + 1) (2 * m + 2)) (kf_Fs Q (m + 1) (2 * m + 2)) ∧
      ∀ i : ℤ, (kf_Fs Q (m + 1) (2 * m + 2)).coeff i = kf_Ko Q i m) ∧
    (HasSum (kf_Ht Q (m + 1) (2 * m + 3)) (kf_Hs Q (m + 1) (2 * m + 3)) ∧
      ∀ i : ℤ, (kf_Hs Q (m + 1) (2 * m + 3)).coeff i = kf_Jo Q i m) := by
  obtain ⟨hF, hFc⟩ := kf_Fs_spec Q hQ (m + 1) (2 * m + 2)
  obtain ⟨hH, hHc⟩ := kf_Hs_spec Q hQ (m + 1) (2 * m + 2)
  refine ⟨⟨hF, fun i ↦ ?_⟩, ⟨hH, fun i ↦ ?_⟩⟩
  · rw [hFc, kf_Ko]; congr 1 <;> push_cast <;> ring
  · rw [hHc, kf_Jo]; congr 1 <;> push_cast <;> ring

/-- **Lemma P111 (b)** (v138), for the sums: the system in `m`,
`Q·ℱ_m − (1 + Q)ℱ_{m+1} + ℱ_{m+2} = w^{m+1}(Q − w)(1 − w) + Q^{2m+3}(ℱ_m − ℋ_m)` and
`Q·ℋ_m − (1 + Q)ℋ_{m+1} + ℋ_{m+2} = Q^{2m+4}(ℋ_m − Q·ℱ_{m+1})`, all divided by `1 − z`.

Scope: Laurent series in `z` over a field `K` with `Q ≠ 0`; `ℱ_m/(1 − z)`, `ℋ_m/(1 − z)` are the
`X`-adic sums `kf_Fs`, `kf_Hs` (Lemma P111 (a)); the identities are the limits of the truncated
ones (`kf_lemmaP111b`); the addendum's two equations rearranged.

[formalises: v138 Lemma P111 (b)] -/
theorem kf_lemmaP111b_sum (Q : K) (hQ : Q ≠ 0) (m : ℕ) :
    kf_q Q * kf_Fs Q (m + 1) (2 * m + 2) -
        (1 + kf_q Q) * kf_Fs Q (m + 1 + 1) (2 * m + 2 + 2) +
        kf_Fs Q (m + 1 + 2) (2 * m + 2 + 4) =
      kf_w ^ (m + 1) * (kf_q Q - kf_w) * (1 - kf_w) * kf_psi Q 0 +
        kf_q Q ^ (2 * m + 2 + 1) *
          (kf_Fs Q (m + 1) (2 * m + 2) - kf_Hs Q (m + 1) (2 * m + 2 + 1)) ∧
    kf_q Q * kf_Hs Q (m + 1) (2 * m + 3) -
        (1 + kf_q Q) * kf_Hs Q (m + 1 + 1) (2 * m + 3 + 2) +
        kf_Hs Q (m + 1 + 2) (2 * m + 3 + 4) =
      kf_q Q ^ (2 * m + 3 + 1) *
        (kf_Hs Q (m + 1) (2 * m + 3) - kf_q Q * kf_Fs Q (m + 1 + 1) (2 * m + 3 + 1)) := by
  constructor
  · have hL := (((tendsto_const_nhds (x := kf_q Q)).mul
      (kf_FD_tendsto' Q hQ (m + 1) (2 * m + 2))).sub
      ((tendsto_const_nhds (x := 1 + kf_q Q)).mul
        (kf_FD_tendsto' Q hQ (m + 1 + 1) (2 * m + 2 + 2)))).add
      (kf_FD_tendsto' Q hQ (m + 1 + 2) (2 * m + 2 + 4))
    have hR := (tendsto_const_nhds (x := kf_w ^ (m + 1) * (kf_q Q - kf_w) * (1 - kf_w) *
      kf_psi Q 0)).add ((tendsto_const_nhds (x := kf_q Q ^ (2 * m + 2 + 1))).mul
        ((kf_FD_tendsto Q hQ (m + 1) (2 * m + 2)).sub
          (kf_HD_tendsto Q hQ (m + 1) (2 * m + 2 + 1) (by omega))))
    exact tendsto_nhds_unique hL (hR.congr fun D ↦ ((kf_lemmaP111b Q hQ m D).1).symm)
  · have hL := (((tendsto_const_nhds (x := kf_q Q)).mul
      (kf_HD_tendsto' Q hQ (m + 1) (2 * m + 3) (by omega))).sub
      ((tendsto_const_nhds (x := 1 + kf_q Q)).mul
        (kf_HD_tendsto' Q hQ (m + 1 + 1) (2 * m + 3 + 2) (by omega)))).add
      (kf_HD_tendsto' Q hQ (m + 1 + 2) (2 * m + 3 + 4) (by omega))
    have hR := (tendsto_const_nhds (x := kf_q Q ^ (2 * m + 3 + 1))).mul
        ((kf_HD_tendsto Q hQ (m + 1) (2 * m + 3) (by omega)).sub
          ((tendsto_const_nhds (x := kf_q Q)).mul
            (kf_FD_tendsto Q hQ (m + 1 + 1) (2 * m + 3 + 1))))
    exact tendsto_nhds_unique hL (hR.congr fun D ↦ ((kf_lemmaP111b Q hQ m D).2).symm)

lemma kf_TO_sum (Q c₃ c₄ : K) (D : ℕ) :
    ∑ d ∈ range D, kf_TO Q c₃ c₄ d =
      kf_mon 0 (kf_c₁ Q c₃ c₄) * kf_FD Q 0 2 D + kf_mon 0 (kf_c₂ Q c₃ c₄) * kf_FD Q 1 4 D +
        kf_mon 0 c₃ * kf_HD Q 0 3 D + kf_mon 0 c₄ * kf_HD Q 1 5 D := by
  unfold kf_TO kf_FD kf_HD
  simp only [sum_add_distrib, mul_sum]

/-- The telescoped certificate of Lemma P111 (c), summed: for all `c₃, c₄`,
`(c₁ℱ₀ + c₂ℱ₁ + c₃ℋ₀ + c₄ℋ₁)/w = c₁ + c₂w − G₁`, divided by `1 − z`. -/
lemma kf_certO_sum (Q : K) (hQ : Q ≠ 0) (c₃ c₄ : K) :
    kf_mon 0 (kf_c₁ Q c₃ c₄) * kf_Fs Q 0 2 + kf_mon 0 (kf_c₂ Q c₃ c₄) * kf_Fs Q 1 4 +
        kf_mon 0 c₃ * kf_Hs Q 0 3 + kf_mon 0 c₄ * kf_Hs Q 1 5 =
      (kf_mon 0 (kf_c₁ Q c₃ c₄) + kf_mon 1 (kf_c₂ Q c₃ c₄)) * kf_psi Q 0 - kf_GO Q c₃ c₄ 0 := by
  have hL := ((((tendsto_const_nhds (x := kf_mon 0 (kf_c₁ Q c₃ c₄))).mul
      (kf_FD_tendsto' Q hQ 0 2)).add ((tendsto_const_nhds (x := kf_mon 0 (kf_c₂ Q c₃ c₄))).mul
      (kf_FD_tendsto' Q hQ 1 4))).add ((tendsto_const_nhds (x := kf_mon 0 c₃)).mul
      (kf_HD_tendsto' Q hQ 0 3 (by omega)))).add ((tendsto_const_nhds (x := kf_mon 0 c₄)).mul
      (kf_HD_tendsto' Q hQ 1 5 (by omega)))
  have hG : Tendsto (fun D ↦ kf_GO Q c₃ c₄ D) atTop (𝓝 0) :=
    kf_tendsto_zero fun _ _ hN ↦ kf_GO_coeff Q c₃ c₄ hN
  have hR := (tendsto_const_nhds (x := (kf_mon 0 (kf_c₁ Q c₃ c₄) + kf_mon 1 (kf_c₂ Q c₃ c₄)) *
    kf_psi Q 0 - kf_GO Q c₃ c₄ 0)).add hG
  rw [add_zero] at hR
  exact tendsto_nhds_unique hL (hR.congr fun D ↦ by
    rw [← kf_TO_sum, kf_certO Q hQ c₃ c₄ D])

lemma kf_Fs_succ (Q : K) (hQ : Q ≠ 0) (j c : ℕ) : kf_Fs Q (j + 1) c = kf_w * kf_Fs Q j c := by
  refine ((kf_Fs_spec Q hQ (j + 1) c).1.unique ?_)
  refine ((kf_Fs_spec Q hQ j c).1.mul_left kf_w).congr_fun fun d ↦ ?_
  simp only [kf_Ft, pow_succ]; ring

lemma kf_Hs_succ (Q : K) (hQ : Q ≠ 0) (j c : ℕ) (hc : 1 ≤ c) :
    kf_Hs Q (j + 1) c = kf_w * kf_Hs Q j c := by
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  refine ((kf_Hs_spec Q hQ (j + 1) c).1.unique ?_)
  refine ((kf_Hs_spec Q hQ j c).1.mul_left kf_w).congr_fun fun d ↦ ?_
  simp only [kf_Ht, pow_succ]; ring

/-- **Lemma P111 (d)** (v138): the two initial relations
(A°) `Q·ℋ₀ = (1 + Q − Q²)ℱ₀ − ℱ₁ + (w − 1)(w + Q² − Q)` and
(B°) `Q·ℋ₁ = (1 + Q − Q⁴)ℱ₀ − (1 + Q²)ℱ₁ + (w − 1)((1 + Q²)w + Q² − Q)`, all divided by `1 − z`.

Scope: Laurent series in `z` over a field `K` with `Q ≠ 0`; `ℱ_m/(1 − z)`, `ℋ_m/(1 − z)` are the
`X`-adic sums `kf_Fs`, `kf_Hs` (Lemma P111 (a)); proved from the telescoped certificate of (c),
whose boundary term tends to `0`, at `(c₃, c₄) = (Q, 0)` and `(0, Q)`.

[formalises: v138 Lemma P111 (d)] -/
theorem kf_lemmaP111d_sum (Q : K) (hQ : Q ≠ 0) :
    kf_q Q * kf_Hs Q 1 3 = (1 + kf_q Q - kf_q Q ^ 2) * kf_Fs Q 1 2 - kf_Fs Q 2 4 +
      (kf_w - 1) * (kf_w + kf_q Q ^ 2 - kf_q Q) * kf_psi Q 0 ∧
    kf_q Q * kf_Hs Q 2 5 = (1 + kf_q Q - kf_q Q ^ 4) * kf_Fs Q 1 2 -
      (1 + kf_q Q ^ 2) * kf_Fs Q 2 4 +
      (kf_w - 1) * ((1 + kf_q Q ^ 2) * kf_w + kf_q Q ^ 2 - kf_q Q) * kf_psi Q 0 := by
  have hq : (kf_q Q : K⸨X⸩) ≠ 0 := kf_q_ne_zero hQ
  have hw : (kf_w : K⸨X⸩) ≠ 0 := kf_w_ne_zero
  have hR1 : kf_R Q 1 = 1 := by rw [kf_R_succ Q hQ 0, kf_R_zero, kf_S_zero, mul_zero, sub_zero]
  rw [kf_Fs_succ Q hQ 0 2, kf_Fs_succ Q hQ 1 4, kf_Hs_succ Q hQ 0 3 (by omega),
    kf_Hs_succ Q hQ 1 5 (by omega)]
  have gA := kf_certO_sum Q hQ Q 0
  have gB := kf_certO_sum Q hQ 0 Q
  rw [kf_mon_eq_C_mul 1 (kf_c₂ Q Q 0), kf_GO] at gA
  rw [kf_mon_eq_C_mul 1 (kf_c₂ Q 0 Q), kf_GO] at gB
  simp only [hR1, kf_R_zero, kf_c₁, kf_c₂, kf_mon_zero_left, map_add, map_mul, map_sub,
    map_inv₀, map_one, map_zero, map_pow, kf_z_eq] at gA gB
  simp only [kf_mon_zero_left] at hq ⊢
  constructor
  · linear_combination (norm := skip) kf_w * gA
    field_simp
    ring
  · linear_combination (norm := skip) kf_w * gB
    field_simp
    ring

/-- **Lemma P111** (v138), all four parts: (a) the generating functions `ℱ_m/(1 − z)`,
`ℋ_m/(1 − z)` as sums over `d` with the coefficients `K°(i, m)`, `J°(i, m)`; (b) the system in
`m`; (c) the certificate `T_{d+1} = G_{d+2} − G_{d+1}`; (d) the initial relations (A°), (B°).

Scope: Laurent series in `z` (`K⸨X⸩`, `w = z⁻¹`) over a field `K` with `Q ≠ 0`; the sums over `d`
are `X`-adic (`kf_Fs`, `kf_Hs`), all divided by `1 − z`; (c) for all `c₃, c₄ ∈ K`, with `T_d`,
`G_d` as `kf_TO`, `kf_GO` (index `e = d − 1`).

[formalises: v138 Lemma P111] -/
theorem kf_lemmaP111 (Q : K) (hQ : Q ≠ 0) :
    (∀ m : ℕ, (HasSum (kf_Ft Q (m + 1) (2 * m + 2)) (kf_Fs Q (m + 1) (2 * m + 2)) ∧
      ∀ i : ℤ, (kf_Fs Q (m + 1) (2 * m + 2)).coeff i = kf_Ko Q i m) ∧
      (HasSum (kf_Ht Q (m + 1) (2 * m + 3)) (kf_Hs Q (m + 1) (2 * m + 3)) ∧
      ∀ i : ℤ, (kf_Hs Q (m + 1) (2 * m + 3)).coeff i = kf_Jo Q i m)) ∧
    (∀ m : ℕ, kf_q Q * kf_Fs Q (m + 1) (2 * m + 2) -
        (1 + kf_q Q) * kf_Fs Q (m + 1 + 1) (2 * m + 2 + 2) +
        kf_Fs Q (m + 1 + 2) (2 * m + 2 + 4) =
      kf_w ^ (m + 1) * (kf_q Q - kf_w) * (1 - kf_w) * kf_psi Q 0 +
        kf_q Q ^ (2 * m + 2 + 1) *
          (kf_Fs Q (m + 1) (2 * m + 2) - kf_Hs Q (m + 1) (2 * m + 2 + 1)) ∧
      kf_q Q * kf_Hs Q (m + 1) (2 * m + 3) -
        (1 + kf_q Q) * kf_Hs Q (m + 1 + 1) (2 * m + 3 + 2) +
        kf_Hs Q (m + 1 + 2) (2 * m + 3 + 4) =
      kf_q Q ^ (2 * m + 3 + 1) *
        (kf_Hs Q (m + 1) (2 * m + 3) - kf_q Q * kf_Fs Q (m + 1 + 1) (2 * m + 3 + 1))) ∧
    (∀ (c₃ c₄ : K) (d : ℕ),
      kf_TO Q c₃ c₄ (d + 1) = kf_GO Q c₃ c₄ (d + 1) - kf_GO Q c₃ c₄ d) ∧
    (kf_q Q * kf_Hs Q 1 3 = (1 + kf_q Q - kf_q Q ^ 2) * kf_Fs Q 1 2 - kf_Fs Q 2 4 +
      (kf_w - 1) * (kf_w + kf_q Q ^ 2 - kf_q Q) * kf_psi Q 0 ∧
    kf_q Q * kf_Hs Q 2 5 = (1 + kf_q Q - kf_q Q ^ 4) * kf_Fs Q 1 2 -
      (1 + kf_q Q ^ 2) * kf_Fs Q 2 4 +
      (kf_w - 1) * ((1 + kf_q Q ^ 2) * kf_w + kf_q Q ^ 2 - kf_q Q) * kf_psi Q 0) :=
  ⟨kf_lemmaP111a_sum Q hQ, kf_lemmaP111b_sum Q hQ, kf_certO_step Q hQ, kf_lemmaP111d_sum Q hQ⟩

/-! ## Lemma P112 -/

/-- **Lemma P112** (v139), the whole statement: with `ℋ₋₁ = Σ_{d≥0} Q^d·S_d/(Qw; Q)_{2d}`,
`Σ_{i≥0} zⁱ·J°(i, −1) = ℋ₋₁/(1 − z)`, `ℋ₋₁ − ℋ₀ = Q·ℱ₀ + Q(1 − w)`, and hence
`J°(i, −1) = J°(i, 0) + Q·U_i` for all `i ≥ 0`.

Scope: Laurent series in `z` (`K⸨X⸩`, `w = z⁻¹`) over a field `K` with `Q ≠ 0`; the sums over `d`
are `X`-adic (`kf_Hs Q 0 1` for `ℋ₋₁/(1 − z)`, `kf_Hs Q 1 3`, `kf_Fs Q 1 2` for `ℋ₀/(1 − z)`,
`ℱ₀/(1 − z)`), so the relation is stated divided by `1 − z`; `J°(i, −1)` is `kf_Jom`; added
hypothesis `Q ≠ 1` (the proof divides by `Q(1 − Q)`, as the addendum's does).

[formalises: v139 Lemma P112] -/
theorem kf_lemmaP112_whole (Q : K) (hQ : Q ≠ 0) (hQ1 : Q ≠ 1) :
    (HasSum (kf_Ht Q 0 1) (kf_Hs Q 0 1) ∧ (∀ N : ℤ, (kf_Hs Q 0 1).coeff N = kf_Jom Q N) ∧
      ∀ N : ℤ, N < 0 → kf_Jom Q N = 0) ∧
    kf_Hs Q 0 1 - kf_Hs Q 1 3 = kf_q Q * kf_Fs Q 1 2 + kf_q Q * (1 - kf_w) * kf_psi Q 0 ∧
    ∀ i : ℤ, 0 ≤ i → kf_Jom Q i = kf_Jo Q i 0 + Q * kf_Ko Q i 0 := by
  obtain ⟨hH, hHc⟩ := kf_Hs_spec Q hQ 0 0
  have hc : ∀ N : ℤ, (kf_Hs Q 0 1).coeff N = kf_Jom Q N := fun N ↦ by
    rw [hHc, kf_Jom]; congr 1 <;> push_cast <;> ring
  have h0 := (kf_lemmaP111a_sum Q hQ 0).2.2
  have h1 := (kf_lemmaP111a_sum Q hQ 0).1.2
  simp only [zero_add, mul_zero] at h0 h1
  refine ⟨⟨hH, hc, fun N hN ↦ kf_J_neg Q _ hN⟩, ?_, fun i hi ↦ kf_P112 Q hQ hQ1 hi⟩
  ext N
  rw [show kf_q Q * kf_Fs Q 1 2 + kf_q Q * (1 - kf_w) * kf_psi Q 0 =
    kf_q Q * kf_Fs Q 1 2 + kf_q Q * kf_psi Q 0 - kf_q Q * (kf_w * kf_psi Q 0) by ring]
  simp only [HahnSeries.coeff_sub, HahnSeries.coeff_add, hc, h0, h1,
    kf_mon_mul_coeff, one_mul, kf_psi_coeff, kf_e_zero]
  rw [kf_P112_series Q hQ hQ1 N, add_zero]
  ring

end MockTheta.K4
