module

public import MockTheta.Corollary57
import Mathlib.Tactic
import RogersRamanujan.NumberTheory.QTheory.BinomialTheorem
import RogersRamanujan.NumberTheory.QTheory.Nonarchimedean
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import RogersRamanujan.Topology.Algebra.TopologicallyNilpotent

/-!
# Theorem 216 of v206 and the companions of σ in ℚ(√2)

In `K[[Q]]` (`Q = X`, `K` a field). `S_N` by `S₀ = 0`, `S_{N+1} = Q^{N+1}(S_N + 1)` (Lemma P202 of
v195), `T_l = Σ_N (Q^{N+1})∞Q^{Nl}S_N`, `Φ(a) = Σ_N ((Q^{N+1})∞/(aQ^N)∞)S_N`,
`R(a) = Σ_n Q^{n+1}(Q²; Q²)_n/(aQ; Q²)_{n+1}`, for `a` in `K[[Q]]`. Theorem 205 (b) of v195
(`T₀ = −σ*(Q)/2`) is Theorem 206 (a) of v196 (`theorem206_a`) pulled back along `s ↦ s⁴`.
Theorem 216 is proved for every `a` (not for a formal `a`): `Φ(a) = Σ_l Φ_l a^l` with
`Φ_l = T_l/(Q)_l`, and `D(a) = Σ_l Φ_l a^l − R(a)` satisfies `(1 − a)D(a) = D(aQ²)` (Lemma P227
and Lemma P228), `D(0) = 0` and `D(a) ≡ D(a′) mod Q^k` if `a ≡ a′ mod Q^k`; so `D = 0`.
Then the sum-of-tails form, Lemma P229 (`W₂ = −2R(−1)`), the lattice `A_j`, `B_j` of ℚ(√2) with
Lemma P230, and Corollary 69 (`A₀ = −2W₂`, `B₀ = 2L`). Observation M83 (ℚ(√3)) is not here.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.V206

open MockTheta.ZS

variable {K : Type*} [Field K]

/-! ## Generalities -/

lemma tn_of_cc {f : K⟦X⟧} (h : constantCoeff f = 0) : IsTopologicallyNilpotent f := by
  rw [PowerSeries.DiscreteTopology.isTopologicallyNilpotent_iff_isNilpotent_constantCoeff, h]
  exact IsNilpotent.zero

lemma tn_mul_X_pow (a : K⟦X⟧) {n : ℕ} (hn : 0 < n) : IsTopologicallyNilpotent (a * X ^ n) :=
  tn_of_cc (by simp [zero_pow hn.ne'])

lemma tn_X_pow {n : ℕ} (hn : 0 < n) : IsTopologicallyNilpotent ((X : K⟦X⟧) ^ n) :=
  tn_of_cc (by simp [zero_pow hn.ne'])

lemma tn_X : IsTopologicallyNilpotent (X : K⟦X⟧) := tn_of_cc (by simp)

lemma eq_of_X_pow_dvd {f g : K⟦X⟧} (h : ∀ n, (X : K⟦X⟧) ^ n ∣ f - g) : f = g :=
  sub_eq_zero.1 (eq_zero_of_X_pow_dvd h)

/-- `X^m ∣ c ⇒ X^m ∣ 1 − (c; q)∞`. -/
lemma X_pow_dvd_one_sub_pochInf (m : ℕ) (c q : K⟦X⟧) (hq : IsTopologicallyNilpotent q) :
    (X : K⟦X⟧) ^ m ∣ (X ^ m * c; q)_∞ - 1 := by
  have h := hasSum_qPochhammerInf (X ^ m * c : K⟦X⟧) hq
  rw [← hasSum_nat_add_iff' 1, sum_range_one] at h
  have h0 : qPochhammerInfInner (-(X ^ m * c) : K⟦X⟧) q 0 = 1 := by simp [qPochhammerInfInner]
  rw [h0] at h
  refine X_pow_dvd_of_hasSum h fun k ↦ ⟨bInv (q; q)_(k + 1) *
    ((-(X ^ m * c)) ^ k * (-c) * q ^ (k + 1).choose 2), ?_⟩
  rw [qPochhammerInfInner]; ring

lemma X_pow_dvd_one_sub_poch (m : ℕ) (c q : K⟦X⟧) (n : ℕ) :
    (X : K⟦X⟧) ^ m ∣ (X ^ m * c; q)_n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨d, hd⟩ := ih
    rw [qPochhammer_succ', show (X ^ m * c; q)_n = 1 + X ^ m * d by rw [← hd]; ring]
    exact ⟨d - c * q ^ n - X ^ m * d * c * q ^ n, by ring⟩

/-! ## `S_N` and Theorem 205 (b) of v195 -/

/-- `S_N = Σ_{d=1}^{N} Q^{(N+1−d)(2d−1)}`, by `S₀ = 0`, `S_{N+1} = Q^{N+1}(S_N + 1)`
(Lemma P202 of v195). -/
noncomputable def Sv : ℕ → K⟦X⟧
  | 0 => 0
  | N + 1 => X ^ (N + 1) * (Sv N + 1)

lemma X_pow_dvd_Sv (N : ℕ) : (X : K⟦X⟧) ^ N ∣ Sv N := by
  cases N with
  | zero => simp
  | succ N => exact dvd_mul_right _ _

/-- `s ↦ s⁴`. -/
noncomputable abbrev ex4 : K⟦X⟧ →ₐ[K] K⟦X⟧ := PowerSeries.expand 4 (by norm_num)

lemma continuous_ex4 : Continuous (ex4 (K := K)) := by
  refine continuous_iff_continuousAt.2 fun g ↦ ?_
  have h := (PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const id (𝓝 g) g).1
    tendsto_id
  refine (PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const _ _ _).2 fun d ↦ ?_
  simp only [ex4, coeff_expand]
  split_ifs
  · exact (h (d / 4)).mono fun x hx ↦ by simpa using hx
  · exact Eventually.of_forall fun _ ↦ rfl

lemma ex4_injective : Function.Injective (ex4 (K := K)) := fun f g h ↦ by
  ext n
  have := congrArg (coeff (4 * n)) h
  simpa [ex4, coeff_expand] using this

lemma ex4_X_pow (n : ℕ) : ex4 ((X : K⟦X⟧) ^ n) = X ^ (4 * n) := by
  rw [map_pow, ex4, expand_X, ← pow_mul]

lemma ex4_X : ex4 (X : K⟦X⟧) = X ^ 4 := by rw [ex4, expand_X]

lemma ex4_Sv (N : ℕ) : ex4 (Sv N : K⟦X⟧) = ∑ k ∈ range N, X ^ (2 * ((k + 1) * (2 * N - k))) := by
  induction N with
  | zero => simp [Sv]
  | succ N ih =>
    rw [Sv, map_mul, map_add, ih, map_one, ex4_X_pow, sum_range_succ', mul_add, mul_sum]
    congr 1
    · refine sum_congr rfl fun k hk ↦ ?_
      have := mem_range.1 hk
      rw [← pow_add]; congr 1
      rw [show 2 * (N + 1) - (k + 1) = 2 * N - k + 1 by omega]
      have h2 : 2 * N - k + 1 + 0 = (2 * N - k) + 1 := rfl
      zify [show k ≤ 2 * N by omega, show k + 1 ≤ 2 * (N + 1) by omega]
      ring
    · rw [mul_one]; congr 1; omega

/-- `(Q^{N+1})∞`. -/
noncomputable abbrev Pt (N : ℕ) : K⟦X⟧ := (X ^ (N + 1); X)_∞

lemma ex4_Pt (N : ℕ) : ex4 (Pt N : K⟦X⟧) = PQ2 * P2 N := by
  rw [Pt, map_qPochhammerInf (ex4 (K := K)) continuous_ex4 _ tn_X, ex4_X_pow, ex4_X, PQ2_eq,
    qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (a := (X : K⟦X⟧) ^ 4) N
      (tn_X_pow (by norm_num : 0 < 4)), mul_right_comm, poch_mul_P2, one_mul, ← pow_mul,
    ← pow_add]
  congr 2; ring

lemma summable_PtSv (l : ℕ) : Summable fun N : ℕ ↦ (Pt N * X ^ (N * l) * Sv N : K⟦X⟧) :=
  summable_of_dvd fun N ↦ Dvd.dvd.mul_left (X_pow_dvd_Sv N) _

/-- **Theorem 205 (b)** of v195: `Σ_{N≥1} (Q^{N+1})∞·S_N = Σ_{n≥0} Q^{n+1}(Q²; Q²)_n`
(`= −σ*(Q)/2`). Theorem 206 (a) of v196 at `x = 1` in the variable `Q⁴`, pulled back. -/
theorem hasSum_T0 : HasSum (fun N : ℕ ↦ (Pt N * Sv N : K⟦X⟧))
    (∑' n : ℕ, X ^ (n + 1) * ((X : K⟦X⟧) ^ 2; X ^ 2)_n) := by
  obtain ⟨S, h1, h2⟩ := theorem206_a (K := K)
  have hs : Summable fun N : ℕ ↦ (Pt N * Sv N : K⟦X⟧) := by
    simpa using summable_PtSv (K := K) 0
  have hr : Summable fun n : ℕ ↦ ((X : K⟦X⟧) ^ (n + 1) * ((X : K⟦X⟧) ^ 2; X ^ 2)_n) :=
    summable_of_dvd fun n ↦ Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
  convert hs.hasSum using 1
  refine ex4_injective ?_
  have e1 : HasSum (fun N ↦ ex4 (Pt N * Sv N : K⟦X⟧)) S := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [range_one, sum_singleton, show (Sv 0 : K⟦X⟧) = 0 from rfl, mul_zero, map_zero,
      sub_zero]
    convert h1 using 2 with m
    rw [map_mul, ex4_Pt, ex4_Sv]
  have e2 : HasSum (fun n ↦ ex4 ((X : K⟦X⟧) ^ (n + 1) * ((X : K⟦X⟧) ^ 2; X ^ 2)_n)) S := by
    convert h2 using 2 with n
    rw [map_mul, ex4_X_pow, map_qPochhammer, map_pow, ex4_X, ← pow_mul]
  rw [((hr.hasSum).map ex4 continuous_ex4).unique e2,
    ((hs.hasSum).map ex4 continuous_ex4).unique e1]

/-! ## Lemma P227 -/

/-- `T_l = Σ_N (Q^{N+1})∞·Q^{Nl}·S_N`. -/
noncomputable def Tl (l : ℕ) : K⟦X⟧ := ∑' N : ℕ, Pt N * X ^ (N * l) * Sv N

lemma hasSum_Tl (l : ℕ) : HasSum (fun N : ℕ ↦ (Pt N * X ^ (N * l) * Sv N : K⟦X⟧)) (Tl l) :=
  (summable_PtSv l).hasSum

lemma Tl_zero : (Tl 0 : K⟦X⟧) = ∑' n : ℕ, X ^ (n + 1) * ((X : K⟦X⟧) ^ 2; X ^ 2)_n :=
  (hasSum_Tl 0).unique (by simpa using hasSum_T0 (K := K))

lemma isUnit_PX (n : ℕ) : IsUnit ((X : K⟦X⟧); X)_n := isUnit_qPochhammer tn_X tn_X n

lemma PX_mul_Pt (M : ℕ) : ((X : K⟦X⟧); X)_M * Pt M = ((X : K⟦X⟧); X)_∞ := by
  rw [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf M tn_X, Pt, pow_succ']

/-- `Σ_M (Q^{M+1})∞·Q^{Mk} = (Q)∞/(Q^k)∞ = (Q)_{k−1}`, at `k = l + 1`. -/
lemma hasSum_Pt_pow (l : ℕ) :
    HasSum (fun M : ℕ ↦ (Pt M * X ^ (M * (l + 1)) : K⟦X⟧)) ((X : K⟦X⟧); X)_l := by
  have h := (hasSum_bInv_qPochhammerInf ((X : K⟦X⟧) ^ (l + 1)) X (tn_X_pow (by omega))
    tn_X).mul_left ((X : K⟦X⟧); X)_∞
  have hu := (isUnit_qPochhammerInf (tn_X_pow (K := K) (n := l + 1) (by omega)) tn_X)
  convert h using 1
  · funext M
    rw [← PX_mul_Pt M, ← pow_mul, mul_comm M]
    have := (isUnit_PX (K := K) M).mul_bInv_cancel
    linear_combination (-(Pt M * X ^ ((l + 1) * M))) * this
  · rw [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf l tn_X, ← pow_succ', mul_assoc,
      hu.mul_bInv_cancel, mul_one]

/-- **Lemma P227** (v206): `(1 + Q^l)·T_l = T_{l−1} − Q^l·(Q)_{l−1}` for `l ≥ 1`, and
`T₀ = −σ*(Q)/2`.

Scope: in `K[[Q]]` (`Q = X`), `K` any field; `l` written as `l + 1`; `T₀ = −σ*(Q)/2` as
`σ*(Q) = −2T₀` (`sigmaStar`), which needs no `2 ≠ 0`.

[formalises: v206 Lemma P227] -/
theorem lemmaP227 :
    (∀ l : ℕ, (1 + X ^ (l + 1)) * Tl (l + 1) = Tl l - X ^ (l + 1) * ((X : K⟦X⟧); X)_l) ∧
    sigmaStar (X : K⟦X⟧) = -2 * Tl 0 := by
  refine ⟨fun l ↦ ?_, by rw [sigmaStar, Tl_zero]⟩
  have hf := hasSum_Tl (K := K) l
  have hg := hasSum_Tl (K := K) (l + 1)
  set h : ℕ → K⟦X⟧ := fun N ↦ (X ^ N; X)_∞ * X ^ (N * l) * Sv N with hh
  have h1 : HasSum h (Tl l - Tl (l + 1)) := by
    convert hf.sub hg using 1
    funext N
    simp only [hh]
    rw [qPochhammerInf_eq_one_sub_mul_qPochhammerInf tn_X, ← pow_succ, Pt]
    ring
  have h2 : HasSum (fun M ↦ h (M + 1)) (Tl l - Tl (l + 1)) := by
    rw [← hasSum_nat_add_iff' 1] at h1
    simpa [hh, show (Sv 0 : K⟦X⟧) = 0 from rfl] using h1
  have h3 : HasSum (fun M ↦ h (M + 1))
      (X ^ (l + 1) * (Tl (l + 1) + ((X : K⟦X⟧); X)_l)) := by
    convert (hg.add (hasSum_Pt_pow l)).mul_left (X ^ (l + 1)) using 1
    funext M
    simp only [hh, Sv, Pt]
    ring
  have := h2.unique h3
  linear_combination -this

/-- `Φ_l = T_l/(Q)_l`, the coefficient of `a^l` in `Φ(a)`. -/
noncomputable def Φl (l : ℕ) : K⟦X⟧ := Tl l * bInv ((X : K⟦X⟧); X)_l

/-- `(1 − Q^{2l})Φ_l = Φ_{l−1} − Q^l` (the proof of Theorem 216). -/
lemma Φl_rec (l : ℕ) : (1 - X ^ (2 * (l + 1))) * Φl (l + 1) = (Φl l : K⟦X⟧) - X ^ (l + 1) := by
  have P := (lemmaP227 (K := K)).1 l
  have e : ((X : K⟦X⟧); X)_(l + 1) = (X; X)_l * (1 - X ^ (l + 1)) := by
    rw [qPochhammer_succ', pow_succ']
  rw [Φl, Φl]
  set bv := bInv ((X : K⟦X⟧); X)_(l + 1)
  set bu := bInv ((X : K⟦X⟧); X)_l
  have hv : ((X : K⟦X⟧); X)_l * (1 - X ^ (l + 1)) * bv = 1 := by
    rw [← e]; exact (isUnit_PX (l + 1)).mul_bInv_cancel
  have hu : ((X : K⟦X⟧); X)_l * bu = 1 := (isUnit_PX l).mul_bInv_cancel
  linear_combination (1 - X ^ (l + 1)) * bv * P + (Tl l * bu - X ^ (l + 1)) * hv -
    Tl l * (1 - X ^ (l + 1)) * bv * hu

lemma X_pow_dvd_Tl (l : ℕ) : (X : K⟦X⟧) ^ (l + 1) ∣ Tl l := by
  refine X_pow_dvd_of_hasSum (hasSum_Tl l) fun N ↦ ?_
  cases N with
  | zero => simp [show (Sv 0 : K⟦X⟧) = 0 from rfl]
  | succ N =>
    rw [Sv, show Pt (N + 1) * X ^ ((N + 1) * l) * (X ^ (N + 1) * (Sv N + 1)) =
      X ^ ((N + 1) * l + (N + 1)) * (Pt (N + 1) * (Sv N + 1) : K⟦X⟧) by ring]
    exact (pow_dvd_pow _ (by nlinarith)).mul_right _

lemma X_pow_dvd_Φl (l : ℕ) : (X : K⟦X⟧) ^ (l + 1) ∣ Φl l :=
  (X_pow_dvd_Tl l).mul_right _

/-! ## `Φ(a)`, `R(a)` and Lemma P228 -/

/-- `Φ(a) = Σ_N ((Q^{N+1})∞/(aQ^N)∞)·S_N`. -/
noncomputable def PhiA (a : K⟦X⟧) : K⟦X⟧ := ∑' N : ℕ, Pt N * bInv (a * X ^ N; X)_∞ * Sv N

lemma hasSum_PhiA (a : K⟦X⟧) :
    HasSum (fun N : ℕ ↦ Pt N * bInv (a * X ^ N; X)_∞ * Sv N) (PhiA a) :=
  (summable_of_dvd fun N ↦ Dvd.dvd.mul_left (X_pow_dvd_Sv N) _).hasSum

/-- `Σ_l Φ_l a^l`. -/
noncomputable def Fa (a : K⟦X⟧) : K⟦X⟧ := ∑' l : ℕ, Φl l * a ^ l

lemma hasSum_Fa (a : K⟦X⟧) : HasSum (fun l ↦ Φl l * a ^ l) (Fa a) :=
  (summable_of_dvd fun l ↦ ((pow_dvd_pow _ (Nat.le_succ l)).trans (X_pow_dvd_Φl l)).mul_right
    _).hasSum

/-- `Φ(a) = Σ_l Φ_l·a^l`: Euler's `1/(aQ^N)∞ = Σ_l a^lQ^{Nl}/(Q)_l` and the sum over `N` first. -/
lemma PhiA_eq_Fa (a : K⟦X⟧) : PhiA a = Fa a := by
  set f : ℕ × ℕ → K⟦X⟧ := fun p ↦ Pt p.1 * (bInv ((X : K⟦X⟧); X)_p.2 * (a * X ^ p.1) ^ p.2) *
    Sv p.1 with hf
  have hs : Summable f := by
    refine summable_of_dvd' tendsto_add_cofinite fun p ↦ ?_
    obtain ⟨N, l⟩ := p
    cases N with
    | zero => simp [hf, show (Sv 0 : K⟦X⟧) = 0 from rfl]
    | succ N =>
      simp only [hf]
      obtain ⟨c, hc⟩ := X_pow_dvd_Sv (K := K) (N + 1)
      rw [hc, mul_pow, ← pow_mul]
      exact ⟨Pt (N + 1) * bInv ((X : K⟦X⟧); X)_l * a ^ l * X ^ (N * l) * c, by ring⟩
  have h1 : HasSum (fun N : ℕ ↦ Pt N * bInv (a * X ^ N; X)_∞ * Sv N) (∑' p, f p) := by
    refine hs.hasSum.prod_fiberwise fun N ↦ ?_
    cases N with
    | zero => simp [hf, show (Sv 0 : K⟦X⟧) = 0 from rfl]
    | succ N =>
      have := ((hasSum_bInv_qPochhammerInf (a * X ^ (N + 1)) X (tn_mul_X_pow a (by omega))
        tn_X).mul_left (Pt (N + 1))).mul_right (Sv (N + 1))
      simpa [hf] using this
  have h2 : HasSum (fun l ↦ Φl l * a ^ l) (∑' p, f p) := by
    refine ((Equiv.prodComm ℕ ℕ).hasSum_iff.2 hs.hasSum).prod_fiberwise fun l ↦ ?_
    convert (hasSum_Tl l).mul_right (bInv ((X : K⟦X⟧); X)_l * a ^ l) using 1
    · funext N
      simp only [hf, Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
      rw [mul_pow, ← pow_mul]; ring
    · rw [Φl]; ring
  rw [PhiA, h1.tsum_eq, Fa, h2.tsum_eq]

lemma tn_mul_X (a : K⟦X⟧) : IsTopologicallyNilpotent (a * X) := tn_of_cc (by simp)

lemma isUnit_PaX (a : K⟦X⟧) (n : ℕ) : IsUnit (a * X; (X : K⟦X⟧) ^ 2)_n :=
  isUnit_qPochhammer (tn_mul_X a) (tn_X_pow (by norm_num)) n

/-- `R(a) = Σ_n Q^{n+1}(Q²; Q²)_n/(aQ; Q²)_{n+1}`. -/
noncomputable def Ra (a : K⟦X⟧) : K⟦X⟧ :=
  ∑' n : ℕ, X ^ (n + 1) * ((X : K⟦X⟧) ^ 2; X ^ 2)_n * bInv (a * X; (X : K⟦X⟧) ^ 2)_(n + 1)

lemma hasSum_Ra (a : K⟦X⟧) : HasSum (fun n : ℕ ↦ X ^ (n + 1) * ((X : K⟦X⟧) ^ 2; X ^ 2)_n *
    bInv (a * X; (X : K⟦X⟧) ^ 2)_(n + 1)) (Ra a) :=
  (summable_of_dvd fun n ↦ ((pow_dvd_pow _ (Nat.le_succ n)).mul_right _).mul_right _).hasSum

lemma bInv_of_eq {v w c : K⟦X⟧} (hv : IsUnit v) (h : v = c * w) : bInv w = c * bInv v :=
  bInv_eq_of_mul_eq_one (by rw [← mul_assoc, mul_comm w, ← h, hv.mul_bInv_cancel])

/-- **Lemma P228** (v206): `(1 − a)·R(a) = R(aQ²) − aQ/(1 − aQ)`.

Scope: in `K[[Q]]` (`Q = X`), `K` any field, for every `a` in `K[[Q]]`; `1/(1 − aQ)` as `bInv`.

[formalises: v206 Lemma P228] -/
theorem lemmaP228 (a : K⟦X⟧) :
    (1 - a) * Ra a = Ra (a * X ^ 2) - a * X * bInv (1 - a * X) := by
  set ρ : ℕ → K⟦X⟧ := fun n ↦ ((X : K⟦X⟧) ^ 2; X ^ 2)_n * bInv (a * X; (X : K⟦X⟧) ^ 2)_(n + 2)
    with hρ
  have hsX : Summable fun n : ℕ ↦ (X : K⟦X⟧) ^ (n + 1) * ρ n :=
    summable_of_dvd fun n ↦ (pow_dvd_pow _ (Nat.le_succ n)).mul_right _
  have hsY : Summable fun n : ℕ ↦ (X : K⟦X⟧) ^ (3 * n + 4) * ρ n :=
    summable_of_dvd fun n ↦ (pow_dvd_pow _ (by omega)).mul_right _
  set Xs := ∑' n, (X : K⟦X⟧) ^ (n + 1) * ρ n
  set Y := ∑' n, (X : K⟦X⟧) ^ (3 * n + 4) * ρ n
  have E1 : Ra (a * X ^ 2) = (1 - a * X) * Xs := by
    refine (hasSum_Ra (a * X ^ 2)).unique ?_
    convert hsX.hasSum.mul_left (1 - a * X) using 1
    funext n
    rw [bInv_of_eq (c := 1 - a * X) (isUnit_PaX a (n + 2)) (by
      rw [qPochhammer_succ]; ring_nf)]
    simp only [hρ]; ring
  have E2 : Ra a = Xs - a * Y := by
    refine (hasSum_Ra a).unique ?_
    convert hsX.hasSum.sub (hsY.hasSum.mul_left a) using 1
    funext n
    rw [bInv_of_eq (c := 1 - a * X * (X ^ 2) ^ (n + 1)) (isUnit_PaX a (n + 2)) (by
      rw [qPochhammer_succ' (n := n + 1)]; ring)]
    simp only [hρ]; ring
  have E3 : Ra a - X * bInv (1 - a * X) = X * Xs - Y := by
    have h := hasSum_Ra a
    rw [← hasSum_nat_add_iff' 1] at h
    have h0 : ((a * X; (X : K⟦X⟧) ^ 2)_1) = 1 - a * X := by simp [qPochhammer_succ']
    simp only [range_one, sum_singleton, zero_add, pow_one, qPochhammer_zero, mul_one, h0] at h
    refine h.unique ?_
    convert (hsX.hasSum.mul_left X).sub hsY.hasSum using 1
    funext n
    simp only [hρ]
    rw [qPochhammer_succ' (n := n)]
    ring
  linear_combination -E1 + E2 - a * E3

/-! ## Theorem 216 -/

lemma hasSum_geom (t : K⟦X⟧) (ht : constantCoeff t = 0) :
    HasSum (fun l : ℕ ↦ t ^ l) (bInv (1 - t)) := by
  obtain ⟨c, hc⟩ : X ∣ t := PowerSeries.X_dvd_iff.2 ht
  have hs : Summable fun l : ℕ ↦ t ^ l :=
    summable_of_dvd fun l ↦ ⟨c ^ l, by rw [hc, mul_pow]⟩
  have h1 := hs.hasSum
  have h2 := hs.hasSum
  rw [← hasSum_nat_add_iff' 1, sum_range_one, pow_zero] at h2
  have e := h2.unique ((h1.mul_left t).congr_fun fun l ↦ by rw [pow_succ'])
  rw [bInv_eq_of_mul_eq_one (x := 1 - t) (y := ∑' l, t ^ l) (by linear_combination e)]
  exact h1

/-- `(1 − a)·Σ_l Φ_l a^l = Σ_l Φ_l (aQ²)^l − aQ/(1 − aQ)`, from `Φl_rec`. -/
lemma Fa_rec (a : K⟦X⟧) : (1 - a) * Fa a = Fa (a * X ^ 2) - a * X * bInv (1 - a * X) := by
  have h1 := hasSum_Fa a
  rw [← hasSum_nat_add_iff' 1, sum_range_one] at h1
  have h2 := hasSum_Fa (a * X ^ 2)
  rw [← hasSum_nat_add_iff' 1, sum_range_one] at h2
  have hg := (hasSum_geom (K := K) (a * X) (by simp)).mul_left (a * X)
  have h3 := (h2.add ((hasSum_Fa a).mul_left a)).sub hg
  have ht : ∀ l : ℕ, Φl (l + 1) * a ^ (l + 1) =
      Φl (l + 1) * (a * X ^ 2) ^ (l + 1) + a * (Φl l * a ^ l) - a * X * (a * X) ^ l := by
    intro l
    have := Φl_rec (K := K) l
    rw [mul_pow, ← pow_mul]
    linear_combination (a ^ (l + 1)) * this
  have e := h1.unique (h3.congr_fun ht)
  simp only [pow_zero, mul_one] at e
  linear_combination e

/-- `D(a) = Σ_l Φ_l a^l − R(a)`. -/
noncomputable def Dd (a : K⟦X⟧) : K⟦X⟧ := Fa a - Ra a

lemma Dd_rec (a : K⟦X⟧) : (1 - a) * Dd a = Dd (a * X ^ 2) := by
  rw [Dd, Dd, mul_sub, Fa_rec, lemmaP228]; ring

/-- `R(0) = Σ_n Q^{n+1}(Q²; Q²)_n = −σ*(Q)/2`. -/
lemma Ra_zero : Ra (0 : K⟦X⟧) = ∑' n : ℕ, X ^ (n + 1) * ((X : K⟦X⟧) ^ 2; X ^ 2)_n := by
  rw [Ra]; congr 1; funext n; simp [bInv_eq_of_mul_eq_one (one_mul (1 : K⟦X⟧))]

lemma Dd_zero : (Dd 0 : K⟦X⟧) = 0 := by
  have hF : Fa (0 : K⟦X⟧) = Φl 0 := by
    rw [(hasSum_Fa (0 : K⟦X⟧)).unique (hasSum_single 0 fun l hl ↦ by simp [zero_pow hl]),
      pow_zero, mul_one]
  rw [Dd, hF, Ra_zero, Φl, ← Tl_zero, qPochhammer_zero,
    bInv_eq_of_mul_eq_one (one_mul (1 : K⟦X⟧)), mul_one, sub_self]

lemma sub_dvd_poch (a a' c q : K⟦X⟧) (n : ℕ) : a - a' ∣ (a * c; q)_n - (a' * c; q)_n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨d, hd⟩ := ih
    rw [qPochhammer_succ', qPochhammer_succ',
      show (a * c; q)_n = (a' * c; q)_n + (a - a') * d by rw [← hd]; ring]
    exact ⟨d * (1 - a * c * q ^ n) - (a' * c; q)_n * c * q ^ n, by ring⟩

/-- `R(a) ≡ R(a′) mod Q^k` if `a ≡ a′ mod Q^k`. -/
lemma Ra_cong (k : ℕ) {a a' : K⟦X⟧} (h : (X : K⟦X⟧) ^ k ∣ a - a') :
    (X : K⟦X⟧) ^ k ∣ Ra a - Ra a' :=
  X_pow_dvd_of_hasSum ((hasSum_Ra a).sub (hasSum_Ra a')) fun n ↦ by
    have hu := (isUnit_PaX a (n + 1)).mul_bInv_cancel
    have hu' := (isUnit_PaX a' (n + 1)).mul_bInv_cancel
    obtain ⟨d, hd⟩ := h.trans (sub_dvd_poch a a' X (X ^ 2) (n + 1))
    refine ⟨-(X ^ (n + 1) * ((X : K⟦X⟧) ^ 2; X ^ 2)_n * bInv (a * X; (X : K⟦X⟧) ^ 2)_(n + 1) *
      bInv (a' * X; (X : K⟦X⟧) ^ 2)_(n + 1) * d), ?_⟩
    set u := bInv (a * X; (X : K⟦X⟧) ^ 2)_(n + 1)
    set u' := bInv (a' * X; (X : K⟦X⟧) ^ 2)_(n + 1)
    linear_combination (X ^ (n + 1) * ((X : K⟦X⟧) ^ 2; X ^ 2)_n) *
      (u' * hu - u * hu' - u * u' * hd)

/-- `D(a) ≡ D(a′) mod Q^k` if `a ≡ a′ mod Q^k`. -/
lemma Dd_cong (k : ℕ) {a a' : K⟦X⟧} (h : (X : K⟦X⟧) ^ k ∣ a - a') :
    (X : K⟦X⟧) ^ k ∣ Dd a - Dd a' := by
  have hF : (X : K⟦X⟧) ^ k ∣ Fa a - Fa a' :=
    X_pow_dvd_of_hasSum ((hasSum_Fa a).sub (hasSum_Fa a')) fun l ↦ by
      rw [← mul_sub]; exact (h.trans (sub_dvd_pow_sub_pow a a' l)).mul_left _
  have hR := Ra_cong k h
  rw [Dd, Dd, show Fa a - Ra a - (Fa a' - Ra a') = (Fa a - Fa a') - (Ra a - Ra a') by ring]
  exact dvd_sub hF hR

lemma Dd_eq_zero_of_cc {b : K⟦X⟧} (hb : constantCoeff b = 0) : Dd b = 0 := by
  have hI : ∀ I : ℕ, Dd b * (b; (X : K⟦X⟧) ^ 2)_I = Dd (b * X ^ (2 * I)) := by
    intro I
    induction I with
    | zero => simp
    | succ I ih =>
      rw [qPochhammer_succ', ← mul_assoc, ih, mul_comm, ← pow_mul, Dd_rec, mul_assoc, ← pow_add]
      congr 3
  refine eq_zero_of_X_pow_dvd fun n ↦ ?_
  have hu : IsUnit (b; (X : K⟦X⟧) ^ 2)_n :=
    isUnit_qPochhammer (tn_of_cc hb) (tn_X_pow (by norm_num)) n
  have h := Dd_cong (2 * n) (a := b * X ^ (2 * n)) (a' := 0) ⟨b, by ring⟩
  rw [Dd_zero, sub_zero, ← hI] at h
  have h' := h.mul_right (bInv (b; (X : K⟦X⟧) ^ 2)_n)
  rw [mul_assoc, hu.mul_bInv_cancel, mul_one] at h'
  exact (pow_dvd_pow _ (by omega)).trans h'

lemma Dd_eq_zero (a : K⟦X⟧) : Dd a = 0 := by
  have h0 : ∀ a : K⟦X⟧, a ≠ 1 → Dd a = 0 := fun a ha ↦ by
    have := Dd_rec a
    rw [Dd_eq_zero_of_cc (b := a * X ^ 2) (by simp)] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm ha))
  by_cases ha : a = 1
  · subst ha
    refine eq_zero_of_X_pow_dvd fun k ↦ ?_
    have hk : (1 + X ^ (k + 1) : K⟦X⟧) ≠ 1 := by
      simp [pow_ne_zero _ (X_ne_zero (R := K))]
    have h := Dd_cong (K := K) (k + 1) (a := 1) (a' := 1 + X ^ (k + 1))
      ⟨-1, by rw [mul_neg_one, sub_add_cancel_left]⟩
    rw [h0 _ hk, sub_zero] at h
    exact (pow_dvd_pow _ (by omega)).trans h
  · exact h0 a ha

/-- **Theorem 216** (v206), first part: `Φ(a) = R(a)`, and `R(a) = Σ_l Φ_l·a^l` with
`Φ_l = T_l/(Q)_l`.

Scope: in `K[[Q]]` (`Q = X`), `K` any field, for every `a` in `K[[Q]]`; not as power series in a
formal `a` over `K[[Q]]` (the coefficients `Φ_l` are given, but `R` is not expanded in `a`). The
proof is not v206's (equal coefficient recurrences); it uses Lemmas P227 and P228 as v206 does, and
the uniqueness of the solution of `(1 − a)D(a) = D(aQ²)` with `D(0) = 0`.

[formalises: v206 Theorem 216 (Φ(a) = R(a), for every a)] -/
theorem theorem216 (a : K⟦X⟧) :
    PhiA a = Ra a ∧ HasSum (fun l ↦ Φl l * a ^ l) (Ra a) := by
  have h := Dd_eq_zero a
  rw [Dd, sub_eq_zero] at h
  exact ⟨(PhiA_eq_Fa a).trans h, h ▸ hasSum_Fa a⟩

/-! ## Theorem 216, the sum of tails -/

/-- `Σ_n Q^{n+1}(Q²; Q²)_n = −σ*(Q)/2`. -/
noncomputable def sH : K⟦X⟧ := ∑' n : ℕ, X ^ (n + 1) * ((X : K⟦X⟧) ^ 2; X ^ 2)_n

lemma sigmaStar_eq : sigmaStar (X : K⟦X⟧) = -2 * sH := rfl

lemma isUnit_Pa2 {a : K⟦X⟧} (ha : IsUnit (1 - a)) (n : ℕ) : IsUnit (a; (X : K⟦X⟧) ^ 2)_n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [qPochhammer_succ]
    exact ha.mul (isUnit_qPochhammer (tn_mul_X_pow a two_pos) (tn_X_pow two_pos) n)

lemma isUnit_Pa2Inf {a : K⟦X⟧} (ha : IsUnit (1 - a)) : IsUnit (a; (X : K⟦X⟧) ^ 2)_∞ := by
  rw [qPochhammerInf_eq_one_sub_mul_qPochhammerInf (tn_X_pow two_pos)]
  exact ha.mul (isUnit_qPochhammerInf (tn_mul_X_pow a two_pos) (tn_X_pow two_pos))

/-- The terms `aQ^{2i+1}/((1 − aQ^{2i+1})(a; Q²)_{i+1})`. -/
noncomputable def cT (a : K⟦X⟧) (i : ℕ) : K⟦X⟧ :=
  a * X ^ (2 * i + 1) * bInv (1 - a * X ^ (2 * i + 1)) * bInv (a; (X : K⟦X⟧) ^ 2)_(i + 1)

lemma X_pow_dvd_cT (a : K⟦X⟧) (i : ℕ) : (X : K⟦X⟧) ^ (2 * i + 1) ∣ cT a i :=
  ⟨a * bInv (1 - a * X ^ (2 * i + 1)) * bInv (a; (X : K⟦X⟧) ^ 2)_(i + 1), by rw [cT]; ring⟩

/-- **Theorem 216** (v206), the sum-of-tails form:
`R(a) = −σ*(Q)/(2(a; Q²)∞) − Σ_{i≥0} aQ^{2i+1}/((1 − aQ^{2i+1})(a; Q²)_{i+1})`.

Scope: in `K[[Q]]` (`Q = X`), `K` any field, for every `a` with `1 − a` invertible (that is,
`(a; Q²)∞` invertible); `−σ*(Q)/2` as `sH` (`σ*(Q) = −2·sH`, `sigmaStar_eq`), the quotients with
`bInv`. Lemma P228 iterated, as in v206.

[formalises: v206 Theorem 216 (sum of tails)] -/
theorem theorem216_tails (a : K⟦X⟧) (ha : IsUnit (1 - a)) :
    Ra a = sH * bInv (a; (X : K⟦X⟧) ^ 2)_∞ - ∑' i, cT a i := by
  set U : ℕ → K⟦X⟧ := fun i ↦ bInv (a; (X : K⟦X⟧) ^ 2)_i with hU
  have hUu : ∀ i, (a; (X : K⟦X⟧) ^ 2)_i * U i = 1 := fun i ↦ (isUnit_Pa2 ha i).mul_bInv_cancel
  have step : ∀ i : ℕ, U i * Ra (a * X ^ (2 * i)) =
      U (i + 1) * Ra (a * X ^ (2 * (i + 1))) - cT a i := by
    intro i
    have P := lemmaP228 (a * X ^ (2 * i))
    rw [show a * X ^ (2 * i) * X ^ 2 = a * X ^ (2 * (i + 1)) by ring,
      show a * X ^ (2 * i) * X = a * X ^ (2 * i + 1) by ring] at P
    have h1 := hUu i
    have h2 := hUu (i + 1)
    rw [qPochhammer_succ', ← pow_mul] at h2
    rw [cT]
    linear_combination U (i + 1) * P +
      (1 - a * X ^ (2 * i)) * Ra (a * X ^ (2 * i)) * U (i + 1) * h1 -
      U i * Ra (a * X ^ (2 * i)) * h2
  have tele : ∀ I : ℕ, Ra a = U I * Ra (a * X ^ (2 * I)) - ∑ i ∈ range I, cT a i := by
    intro I
    induction I with
    | zero => simp [hU, bInv_eq_of_mul_eq_one (one_mul (1 : K⟦X⟧))]
    | succ I ih => rw [ih, step I, sum_range_succ]; ring
  have hs : Summable (cT a) :=
    summable_of_dvd fun i ↦ (pow_dvd_pow _ (by omega)).trans (X_pow_dvd_cT a i)
  have hV := (isUnit_Pa2Inf ha).mul_bInv_cancel
  refine eq_of_X_pow_dvd fun n ↦ (pow_dvd_pow _ (by omega : n ≤ 2 * n)).trans ?_
  rw [tele n, ← hs.sum_add_tsum_nat_add n]
  have hR := Ra_cong (2 * n) (a := a * X ^ (2 * n)) (a' := 0) ⟨a, by ring⟩
  rw [Ra_zero, ← sH] at hR
  have hP : (X : K⟦X⟧) ^ (2 * n) ∣ (a; (X : K⟦X⟧) ^ 2)_∞ - (a; (X : K⟦X⟧) ^ 2)_n := by
    obtain ⟨d, hd⟩ := X_pow_dvd_one_sub_pochInf (2 * n) a ((X : K⟦X⟧) ^ 2) (tn_X_pow two_pos)
    refine ⟨(a; (X : K⟦X⟧) ^ 2)_n * d, ?_⟩
    rw [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf n (tn_X_pow two_pos), ← pow_mul,
      show a * X ^ (2 * n) = X ^ (2 * n) * a by ring]
    linear_combination (a; (X : K⟦X⟧) ^ 2)_n * hd
  have hT : (X : K⟦X⟧) ^ (2 * n) ∣ ∑' i, cT a (i + n) :=
    X_pow_dvd_of_hasSum ((summable_nat_add_iff n).2 hs).hasSum fun i ↦
      (pow_dvd_pow _ (by omega)).trans (X_pow_dvd_cT a (i + n))
  obtain ⟨r, hr⟩ := hR
  obtain ⟨p, hp⟩ := hP
  obtain ⟨t, ht⟩ := hT
  refine ⟨U n * r + sH * U n * bInv (a; (X : K⟦X⟧) ^ 2)_∞ * p + t, ?_⟩
  linear_combination U n * hr + ht + sH * U n * bInv (a; (X : K⟦X⟧) ^ 2)_∞ * hp -
    sH * U n * hV + sH * bInv (a; (X : K⟦X⟧) ^ 2)_∞ * hUu n

/-! ## Lemma P229 -/

/-- `W₂(Q) = Σ_{n≥1} (−1; Q²)_n(−Q)ⁿ/(Q; Q²)_n` (Corson, Favero, Liesinger, Zubairy). -/
noncomputable def W2 : K⟦X⟧ :=
  ∑' n : ℕ, (-1; (X : K⟦X⟧) ^ 2)_(n + 1) * (-X) ^ (n + 1) * bInv ((X : K⟦X⟧); X ^ 2)_(n + 1)

lemma isUnit_PX2 (n : ℕ) : IsUnit ((X : K⟦X⟧); X ^ 2)_n :=
  isUnit_qPochhammer tn_X (tn_X_pow two_pos) n

lemma isUnit_PnX2 (n : ℕ) : IsUnit ((-X : K⟦X⟧); X ^ 2)_n :=
  isUnit_qPochhammer (tn_of_cc (f := (-X : K⟦X⟧)) (by simp)) (tn_X_pow (K := K) two_pos) n

/-- `c_n = (−1; Q²)_n/(Q; Q²)_n`. -/
noncomputable def cn (n : ℕ) : K⟦X⟧ := (-1; (X : K⟦X⟧) ^ 2)_n * bInv ((X : K⟦X⟧); X ^ 2)_n

lemma cn_rec (n : ℕ) : cn (n + 1) * (1 - X ^ (2 * n + 1)) = (cn n : K⟦X⟧) * (1 + X ^ (2 * n)) := by
  rw [cn, cn, bInv_of_eq (c := 1 - X ^ (2 * n + 1)) (w := ((X : K⟦X⟧); X ^ 2)_n)
    (isUnit_PX2 (K := K) (n + 1)) (by rw [qPochhammer_succ', ← pow_mul]; ring),
    qPochhammer_succ', ← pow_mul]
  ring

/-- `V°(z) = Σ_{n≥1} c_n zⁿ`. -/
noncomputable def Vz (z : K⟦X⟧) : K⟦X⟧ := ∑' n : ℕ, cn (n + 1) * z ^ (n + 1)

lemma hasSum_cn {z : K⟦X⟧} (hz : (X : K⟦X⟧) ∣ z) :
    HasSum (fun n : ℕ ↦ cn n * z ^ n) (1 + Vz z) := by
  obtain ⟨w, rfl⟩ := hz
  have hs : Summable fun n : ℕ ↦ cn n * (X * w) ^ n :=
    summable_of_dvd fun n ↦ ⟨cn n * w ^ n, by ring⟩
  have h := hs.hasSum
  rw [← hasSum_nat_add_iff' 1, sum_range_one] at h
  have h0 : (cn 0 : K⟦X⟧) = 1 := by
    simp [cn, bInv_eq_of_mul_eq_one (one_mul (1 : K⟦X⟧))]
  rw [h0, pow_zero, mul_one] at h
  have e : Vz (X * w) = ∑' n, cn n * (X * w) ^ n - 1 := h.tsum_eq
  rw [e]; convert hs.hasSum using 1; ring

/-- `Q(1 − z)V°(z) = (1 + Qz)V°(Q²z) + 2Qz` for `Q ∣ z` (v206 §2, times `Q`). -/
lemma Vz_rec {z : K⟦X⟧} (hz : (X : K⟦X⟧) ∣ z) :
    X * (1 - z) * Vz z = (1 + X * z) * Vz (X ^ 2 * z) + 2 * X * z := by
  have hz2 : (X : K⟦X⟧) ∣ X ^ 2 * z := hz.mul_left _
  have h1 := hasSum_cn hz
  have h2 := hasSum_cn hz2
  have hA := h1
  rw [← hasSum_nat_add_iff' 1, sum_range_one] at hA
  have hB := h2
  rw [← hasSum_nat_add_iff' 1, sum_range_one] at hB
  have e := ((hA.mul_left X).sub hB).unique
    (((h1.mul_left (X * z)).add (h2.mul_left (X * z))).congr_fun fun n ↦ ?_)
  · simp only [pow_zero, mul_one] at e
    have h0 : (cn 0 : K⟦X⟧) = 1 := by
      simp [cn, bInv_eq_of_mul_eq_one (one_mul (1 : K⟦X⟧))]
    rw [h0] at e
    linear_combination e
  · have := cn_rec (K := K) n
    rw [mul_pow, ← pow_mul]
    linear_combination (X * z ^ (n + 1)) * this

/-- **Lemma P229** (v206): `W₂(Q) = −2R(−1)`, that is
`Σ_{n≥1} (−1; Q²)_n(−Q)ⁿ/(Q; Q²)_n = −2Σ_{n≥0} Q^{n+1}(Q²; Q²)_n/(−Q; Q²)_{n+1}`.

Scope: in `K[[Q]]` (`Q = X`), `K` any field. As in v206: the q-difference equation of `V°` at
`z_i = −Q^{2i+1}` and the telescoping with `(Q²; Q²)_i/(−Q; Q²)_i`, written without `Q^{−i}`.

[formalises: v206 Lemma P229] -/
theorem lemmaP229 : (W2 : K⟦X⟧) = -2 * Ra (-1) := by
  set z : ℕ → K⟦X⟧ := fun i ↦ -X ^ (2 * i + 1) with hz
  have hzd : ∀ i, (X : K⟦X⟧) ∣ z i := fun i ↦ ⟨-X ^ (2 * i), by rw [hz]; ring⟩
  set g : ℕ → K⟦X⟧ := fun i ↦ ((X : K⟦X⟧) ^ 2; X ^ 2)_i * bInv ((-X : K⟦X⟧); X ^ 2)_(i + 1)
    with hg
  set u : ℕ → K⟦X⟧ := fun i ↦ ((X : K⟦X⟧) ^ 2; X ^ 2)_i * bInv ((-X : K⟦X⟧); X ^ 2)_i *
    Vz (z i) with hu
  have hrel : ∀ i : ℕ, X * u i = u (i + 1) - 2 * X ^ (2 * i + 2) * g i := by
    intro i
    have h := Vz_rec (hzd i)
    rw [show (X : K⟦X⟧) ^ 2 * z i = z (i + 1) by rw [hz]; ring] at h
    have e1 := bInv_of_eq (c := 1 + X ^ (2 * i + 1)) (w := ((-X : K⟦X⟧); X ^ 2)_i)
      (isUnit_PnX2 (K := K) (i + 1)) (by rw [qPochhammer_succ', ← pow_mul]; ring)
    have e2 : ((X : K⟦X⟧) ^ 2; X ^ 2)_(i + 1) =
        ((X : K⟦X⟧) ^ 2; X ^ 2)_i * (1 - X ^ (2 * i + 2)) := by
      rw [qPochhammer_succ', ← pow_mul]; ring
    simp only [hu, hg]
    rw [e1, e2]
    simp only [hz] at h
    linear_combination ((X : K⟦X⟧) ^ 2; X ^ 2)_i * bInv ((-X : K⟦X⟧); X ^ 2)_(i + 1) * h
  have hI : ∀ I : ℕ, X ^ I * (u 0 + 2 * ∑ i ∈ range I, X ^ (i + 1) * g i) = u I := by
    intro I
    induction I with
    | zero => simp
    | succ I ih =>
      rw [sum_range_succ]
      linear_combination X * ih + hrel I
  have hVd : ∀ I, (X : K⟦X⟧) ^ (2 * I + 1) ∣ Vz (z I) := fun I ↦ by
    have hzI : (X : K⟦X⟧) ^ (2 * I + 1) ∣ z I := ⟨-1, by rw [hz]; ring⟩
    exact X_pow_dvd_of_hasSum (summable_of_dvd fun n ↦ Dvd.dvd.mul_left
      ((pow_dvd_pow_of_dvd (hzd I) n).trans (pow_dvd_pow _ (Nat.le_succ n))) _).hasSum
      fun n ↦ Dvd.dvd.mul_left (hzI.trans (dvd_pow_self _ (Nat.succ_ne_zero n))) _
  have hRm : HasSum (fun i : ℕ ↦ (X : K⟦X⟧) ^ (i + 1) * g i) (Ra (-1)) := by
    convert hasSum_Ra (K := K) (-1) using 2 with i
    rw [hg, neg_one_mul]; ring
  have hW : (W2 : K⟦X⟧) = u 0 := by
    simp only [hu, hz, qPochhammer_zero, bInv_eq_of_mul_eq_one (one_mul (1 : K⟦X⟧)), one_mul,
      mul_zero, zero_add, pow_one, W2, Vz, cn]
    congr 1; funext n; ring
  refine eq_of_X_pow_dvd fun n ↦ (pow_dvd_pow _ (by omega : n ≤ n + 1)).trans ?_
  obtain ⟨d, hd⟩ := hVd n
  have h2 : (X : K⟦X⟧) ^ (n + 1) ∣ u 0 + 2 * ∑ i ∈ range n, X ^ (i + 1) * g i := by
    refine ⟨((X : K⟦X⟧) ^ 2; X ^ 2)_n * bInv ((-X : K⟦X⟧); X ^ 2)_n * d,
      mul_left_cancel₀ (pow_ne_zero n (X_ne_zero (R := K))) ?_⟩
    rw [hI n]
    simp only [hu]
    rw [hd]; ring
  have hs := hRm.summable
  have h3 : (X : K⟦X⟧) ^ (n + 1) ∣ ∑' i, (X : K⟦X⟧) ^ (i + n + 1) * g (i + n) :=
    X_pow_dvd_of_hasSum ((summable_nat_add_iff n).2 hs).hasSum fun i ↦
      (pow_dvd_pow _ (by omega)).mul_right _
  rw [hW, ← hRm.tsum_eq, ← hs.sum_add_tsum_nat_add n]
  obtain ⟨y, hy⟩ := h2
  obtain ⟨t, ht⟩ := h3
  exact ⟨y + 2 * t, by linear_combination hy + 2 * ht⟩

/-! ## The lattice of ℚ(√2) -/

/-- `Ω(−m)` for `m ≥ 0`: `Ω(0) = 0`, `Ω(−m−1) = Q^mΩ(−m) − 2`. -/
noncomputable def Ωneg : ℕ → K⟦X⟧
  | 0 => 0
  | m + 1 => X ^ m * Ωneg m - 2

/-- `Ω(M) = Σ_{m=1}^{2M} Q^{m(2M+1−m)/2}`, oriented for `M < 0`: `Ω(N) = 2S_N` for `N ≥ 0`, and
`Ω(M + 1) = Q^{M+1}(Ω(M) + 2)` for `M < 0`. -/
noncomputable def Ωo : ℤ → K⟦X⟧
  | Int.ofNat n => 2 * Sv n
  | Int.negSucc n => Ωneg (n + 1)

lemma Ωo_nat (n : ℕ) : (Ωo (n : ℤ) : K⟦X⟧) = 2 * Sv n := rfl

lemma Ωo_neg (m : ℕ) : (Ωo (-(m : ℤ)) : K⟦X⟧) = Ωneg m := by
  cases m with
  | zero => rw [Nat.cast_zero, neg_zero]; exact mul_zero (2 : K⟦X⟧)
  | succ m => rfl

lemma Ωo_rel_nat (n : ℕ) :
    X ^ ((-((n : ℤ) + 1)).toNat) * Ωo ((n : ℤ) + 1) =
      (X : K⟦X⟧) ^ (((n : ℤ) + 1).toNat) * (Ωo n + 2) := by
  rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, Ωo_nat, Ωo_nat, Int.toNat_natCast,
    show (-((n + 1 : ℕ) : ℤ)).toNat = 0 by omega, pow_zero, one_mul, Sv]
  ring

/-- `Ω(M + 1) = Q^{M+1}(Ω(M) + 2)` for every integer `M`, with the powers of `Q` cleared. -/
lemma Ωo_rel (M : ℤ) :
    X ^ ((-(M + 1)).toNat) * Ωo (M + 1) = (X : K⟦X⟧) ^ ((M + 1).toNat) * (Ωo M + 2) := by
  rcases Int.eq_nat_or_neg M with ⟨n, rfl | rfl⟩
  · exact Ωo_rel_nat n
  · cases n with
    | zero => simpa using Ωo_rel_nat (K := K) 0
    | succ m =>
      rw [show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by push_cast; ring, Ωo_neg, Ωo_neg,
        show (-(-(m : ℤ))).toNat = m by omega, show (-(m : ℤ)).toNat = 0 by omega, Ωneg]
      ring

lemma X_pow_dvd_Ωo (M : ℤ) : (X : K⟦X⟧) ^ M.toNat ∣ Ωo M := by
  rcases Int.eq_nat_or_neg M with ⟨n, rfl | rfl⟩
  · rw [Int.toNat_natCast, Ωo_nat]; exact (X_pow_dvd_Sv n).mul_left 2
  · rw [show (-(n : ℤ)).toNat = 0 by omega, pow_zero]; exact one_dvd _

lemma tendsto_toNat_add (j : ℤ) :
    Tendsto (fun N : ℕ ↦ ((N : ℤ) + j).toNat) cofinite atTop := by
  refine Filter.tendsto_atTop.2 fun b ↦ Filter.eventually_cofinite.2 ?_
  refine (Set.finite_Iic (b + j.natAbs)).subset fun N hN ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le, Set.mem_Iic] at hN ⊢
  omega

/-- `τ_N = (Q^{N+1})∞/(−Q^{N+1})∞`. -/
noncomputable def τ (N : ℕ) : K⟦X⟧ := Pt N * bInv ((-(X ^ (N + 1)) : K⟦X⟧); X)_∞

/-- `w_N = ((Q)∞/(−Q)∞)·(−1)_N/(Q)_N`. -/
noncomputable def wN (N : ℕ) : K⟦X⟧ :=
  ((X : K⟦X⟧); X)_∞ * bInv ((-X : K⟦X⟧); X)_∞ * (-1; (X : K⟦X⟧))_N * bInv ((X : K⟦X⟧); X)_N

/-- `A_j = Σ_N w_N·Ω(N + j)`. -/
noncomputable def Aj (j : ℤ) : K⟦X⟧ := ∑' N : ℕ, wN N * Ωo (N + j)

/-- `B_j = Σ_N τ_N·Ω(N + j)`. -/
noncomputable def Bj (j : ℤ) : K⟦X⟧ := ∑' N : ℕ, τ N * Ωo (N + j)

lemma hasSum_Aj (j : ℤ) : HasSum (fun N : ℕ ↦ (wN N * Ωo (N + j) : K⟦X⟧)) (Aj j) :=
  (summable_of_dvd' (tendsto_toNat_add j) fun _ ↦ (X_pow_dvd_Ωo _).mul_left _).hasSum

lemma hasSum_Bj (j : ℤ) : HasSum (fun N : ℕ ↦ (τ N * Ωo (N + j) : K⟦X⟧)) (Bj j) :=
  (summable_of_dvd' (tendsto_toNat_add j) fun _ ↦ (X_pow_dvd_Ωo _).mul_left _).hasSum

lemma isUnit_nPt (c : K⟦X⟧) (hc : constantCoeff c = 0) : IsUnit (c; (X : K⟦X⟧))_∞ :=
  isUnit_qPochhammerInf (tn_of_cc hc) (tn_X (K := K))

lemma one_add_X_pow_ne (n : ℕ) : (1 + X ^ (n + 1) : K⟦X⟧) ≠ 0 := fun h ↦ by
  simpa using congrArg constantCoeff h

lemma bInv_nPt_succ (N : ℕ) : bInv ((-(X ^ (N + 1 + 1)) : K⟦X⟧); X)_∞ =
    (1 + X ^ (N + 1)) * bInv ((-(X ^ (N + 1)) : K⟦X⟧); X)_∞ :=
  bInv_of_eq (isUnit_nPt _ (by simp)) (by
    rw [qPochhammerInf_eq_one_sub_mul_qPochhammerInf (tn_X (K := K)), neg_mul, ← pow_succ,
      sub_neg_eq_add])

lemma τ_rel (N : ℕ) : τ N * (1 + X ^ (N + 1)) = τ (N + 1) * (1 - X ^ (N + 1) : K⟦X⟧) := by
  rw [τ, τ, bInv_nPt_succ, Pt, Pt,
    qPochhammerInf_eq_one_sub_mul_qPochhammerInf (a := (X : K⟦X⟧) ^ (N + 1)) (tn_X (K := K)),
    ← pow_succ]
  ring

lemma wN_zero : (wN 0 : K⟦X⟧) = τ 0 := by
  simp [wN, τ, Pt, bInv_eq_of_mul_eq_one (one_mul (1 : K⟦X⟧))]

lemma wN_succ (N : ℕ) : wN (N + 1) * (1 + X ^ (N + 1)) = 2 * (τ (N + 1) : K⟦X⟧) := by
  have hPX := (isUnit_PX (K := K) (N + 1)).mul_bInv_cancel
  have e := PX_mul_Pt (K := K) (N + 1)
  have f : (-1; (X : K⟦X⟧))_(N + 1) = 2 * ((-X : K⟦X⟧); X)_N := by
    rw [qPochhammer_succ]; ring_nf
  have gg : bInv ((-(X ^ (N + 1 + 1)) : K⟦X⟧); X)_∞ =
      ((-X : K⟦X⟧); X)_N * (1 + X ^ (N + 1)) * bInv ((-X : K⟦X⟧); X)_∞ :=
    bInv_of_eq (isUnit_nPt _ (by simp)) (by
      rw [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf N (tn_X (K := K)),
        qPochhammerInf_eq_one_sub_mul_qPochhammerInf (tn_X (K := K))]
      ring_nf)
  rw [wN, τ, gg, ← e, f]
  linear_combination 2 * Pt (N + 1) * bInv ((-X : K⟦X⟧); X)_∞ * ((-X : K⟦X⟧); X)_N *
    (1 + X ^ (N + 1)) * hPX

lemma wN_sub (N : ℕ) : wN (N + 1) - τ (N + 1) = (τ N : K⟦X⟧) := by
  refine mul_right_cancel₀ (one_add_X_pow_ne (K := K) N) ?_
  linear_combination wN_succ (K := K) N - τ_rel (K := K) N

lemma X_pow_wN (N : ℕ) : X ^ (N + 1) * wN (N + 1) = τ (N + 1) - (τ N : K⟦X⟧) := by
  refine mul_right_cancel₀ (one_add_X_pow_ne (K := K) N) ?_
  linear_combination X ^ (N + 1) * wN_succ (K := K) N + τ_rel (K := K) N

/-- `Σ_N Q^N w_N = 1` (`τ_N → 1`). -/
lemma hasSum_X_pow_wN : HasSum (fun N : ℕ ↦ X ^ N * (wN N : K⟦X⟧)) 1 := by
  have hs : Summable fun N : ℕ ↦ X ^ N * (wN N : K⟦X⟧) :=
    summable_of_dvd fun N ↦ dvd_mul_right _ _
  have hpart : ∀ M : ℕ, ∑ N ∈ range (M + 1), X ^ N * (wN N : K⟦X⟧) = τ M := by
    intro M
    induction M with
    | zero => simp [wN_zero]
    | succ M ih => rw [sum_range_succ, ih, X_pow_wN]; ring
  have hτ : ∀ M : ℕ, (X : K⟦X⟧) ^ (M + 1) ∣ τ M - 1 := fun M ↦ by
    obtain ⟨p, hp⟩ := X_pow_dvd_one_sub_pochInf (M + 1) (1 : K⟦X⟧) X (tn_X (K := K))
    obtain ⟨q, hq⟩ := X_pow_dvd_one_sub_pochInf (M + 1) (-1 : K⟦X⟧) X (tn_X (K := K))
    rw [mul_one] at hp
    rw [mul_neg_one] at hq
    have hB := (isUnit_nPt (K := K) (-(X ^ (M + 1))) (by simp)).mul_bInv_cancel
    refine ⟨bInv ((-(X ^ (M + 1)) : K⟦X⟧); X)_∞ * (p - q), ?_⟩
    rw [τ, Pt]
    linear_combination bInv ((-(X ^ (M + 1)) : K⟦X⟧); X)_∞ * hp -
      bInv ((-(X ^ (M + 1)) : K⟦X⟧); X)_∞ * hq + hB
  convert hs.hasSum using 1
  refine (eq_of_X_pow_dvd fun n ↦ ?_).symm
  rw [← hs.sum_add_tsum_nat_add (n + 1), hpart n]
  have ht : (X : K⟦X⟧) ^ (n + 1) ∣ ∑' i, X ^ (i + (n + 1)) * wN (i + (n + 1)) :=
    X_pow_dvd_of_hasSum ((summable_nat_add_iff (n + 1)).2 hs).hasSum fun i ↦
      (pow_dvd_pow _ (by omega)).mul_right _
  refine (pow_dvd_pow _ (by omega : n ≤ n + 1)).trans ?_
  have := dvd_add (hτ n) ht
  convert this using 1; ring

/-- **Lemma P230** (v206): for every integer `j`, (I) `B_j + B_{j+1} = A_j`; (II)
`A_{j+1} = Q^{j+1}·(2 + B_j − B_{j+1})`.

Scope: in `K[[Q]]` (`Q = X`), `K` any field; `Ω(M)` for `M < 0` as `Ωo`, defined by the relation
`Ω(M + 1) = Q^{M+1}(Ω(M) + 2)` (the orientation of v206); (II) multiplied by `Q^{max(0, −j−1)}`
so that no negative powers of `Q` occur. The proof as in v206: `w_N − τ_N = τ_{N−1}`,
`Q^Nw_N = τ_N − τ_{N−1}` and summation by parts, with `Σ_N Q^Nw_N = 1` (`τ_N → 1`).

[formalises: v206 Lemma P230] -/
theorem lemmaP230 (j : ℤ) :
    Bj j + Bj (j + 1) = (Aj j : K⟦X⟧) ∧
    X ^ ((-(j + 1)).toNat) * Aj (j + 1) =
      (X : K⟦X⟧) ^ ((j + 1).toNat) * (2 + Bj j - Bj (j + 1)) := by
  have hB1 : HasSum (fun N : ℕ ↦ τ N * Ωo (((N + 1 : ℕ) : ℤ) + j)) (Bj (j + 1) : K⟦X⟧) := by
    refine (hasSum_Bj (K := K) (j + 1)).congr_fun fun N ↦ ?_
    rw [show ((N + 1 : ℕ) : ℤ) + j = (N : ℤ) + (j + 1) by push_cast; ring]
  have hBs : HasSum (fun N : ℕ ↦ τ (N + 1) * Ωo (((N + 1 : ℕ) : ℤ) + j))
      (Bj j - τ 0 * Ωo ((0 : ℕ) + j) : K⟦X⟧) := by
    have h := hasSum_Bj (K := K) j
    rw [← hasSum_nat_add_iff' 1, sum_range_one] at h
    exact h
  refine ⟨?_, ?_⟩
  · have h := (hasSum_Aj (K := K) j).sub (hasSum_Bj j)
    rw [← hasSum_nat_add_iff' 1, sum_range_one, wN_zero, sub_self, sub_zero] at h
    have := h.unique (hB1.congr_fun fun N ↦ by rw [← sub_mul, wN_sub])
    linear_combination -this
  · have hT : HasSum (fun N : ℕ ↦ X ^ N * wN N * Ωo ((N : ℤ) + j)) (Bj j - Bj (j + 1) : K⟦X⟧) := by
      rw [← hasSum_nat_add_iff' 1, sum_range_one]
      have e : Bj j - Bj (j + 1) - X ^ 0 * wN 0 * Ωo (((0 : ℕ) : ℤ) + j) =
          Bj j - τ 0 * Ωo (((0 : ℕ) : ℤ) + j) - (Bj (j + 1) : K⟦X⟧) := by
        rw [wN_zero]; ring
      rw [e]
      exact (hBs.sub hB1).congr_fun fun N ↦ by rw [X_pow_wN]; ring
    have hS := (hT.add ((hasSum_X_pow_wN (K := K)).mul_left 2)).mul_left
      ((X : K⟦X⟧) ^ ((j + 1).toNat))
    have hA := (hasSum_Aj (K := K) (j + 1)).mul_left (X ^ ((-(j + 1)).toNat))
    refine hA.unique (hS.congr_fun fun N ↦ ?_) |>.trans (by ring)
    have hr := Ωo_rel (K := K) ((N : ℤ) + j)
    rw [show (N : ℤ) + j + 1 = (N : ℤ) + (j + 1) by ring] at hr
    refine mul_left_cancel₀ (pow_ne_zero ((-((N : ℤ) + (j + 1))).toNat) (X_ne_zero (R := K))) ?_
    calc (X : K⟦X⟧) ^ ((-((N : ℤ) + (j + 1))).toNat) *
          (X ^ ((-(j + 1)).toNat) * (wN N * Ωo (N + (j + 1))))
        = (X : K⟦X⟧) ^ ((-(j + 1)).toNat) * wN N * (X ^ ((-((N : ℤ) + (j + 1))).toNat) *
          Ωo (N + (j + 1))) := by ring
      _ = (X : K⟦X⟧) ^ ((-(j + 1)).toNat) * wN N * (X ^ (((N : ℤ) + (j + 1)).toNat) *
          (Ωo ((N : ℤ) + j) + 2)) := by rw [hr]
      _ = (X : K⟦X⟧) ^ ((-(j + 1)).toNat + ((N : ℤ) + (j + 1)).toNat) * wN N *
          (Ωo ((N : ℤ) + j) + 2) := by ring
      _ = (X : K⟦X⟧) ^ ((-((N : ℤ) + (j + 1))).toNat + (j + 1).toNat + N) * wN N *
          (Ωo ((N : ℤ) + j) + 2) := by congr 3; omega
      _ = _ := by ring

/-- `L(Q) = Σ_{n≥1} (Q²; Q²)_{n−1}Qⁿ/(−Q²; Q²)_n` (Li, Ngo, Rhoades). -/
noncomputable def Lq : K⟦X⟧ :=
  ∑' n : ℕ, ((X : K⟦X⟧) ^ 2; X ^ 2)_n * X ^ (n + 1) * bInv ((-(X ^ 2) : K⟦X⟧); X ^ 2)_(n + 1)

lemma Lq_eq : (Lq : K⟦X⟧) = Ra (-X) := by
  rw [Lq, Ra]; congr 1; funext n
  rw [show (-X : K⟦X⟧) * X = -(X ^ 2) by ring]; ring

lemma wN_succ' (N : ℕ) :
    wN (N + 1) = 2 * (Pt (N + 1) * bInv ((-(X ^ (N + 1)) : K⟦X⟧); X)_∞) := by
  refine mul_right_cancel₀ (one_add_X_pow_ne (K := K) N) ?_
  rw [wN_succ, τ, bInv_nPt_succ]; ring

/-- **Corollary 69** (v206): `A₀ = −2W₂(Q)` and `B₀ = 2L(Q)`; and `B₁ = −2W₂ − 2L`,
`A₁ = Q(2 + 2W₂ + 4L)`.

Scope: in `K[[Q]]` (`Q = X`), `K` any field; `W₂` and `L` as their q-series (`W2`, `Lq`). The
reading as `rule(W₁) = −W₂(Q)`, `rule(LL) = −L(Q)` (the rule of v101) is not formalised: only the
identities for the lattice values. By Theorem 216 at `a = −Q` and `a = −1`, Lemma P229 and Lemma
P230, as in v206.

[formalises: v206 Corollary 69] -/
theorem corollary69 :
    (Aj 0 : K⟦X⟧) = -2 * W2 ∧ (Bj 0 : K⟦X⟧) = 2 * Lq ∧ (Bj 1 : K⟦X⟧) = -2 * W2 - 2 * Lq ∧
    (Aj 1 : K⟦X⟧) = X * (2 + 2 * W2 + 4 * Lq) := by
  have hB0 : (Bj 0 : K⟦X⟧) = 2 * Lq := by
    rw [Lq_eq, ← (theorem216 (K := K) (-X)).1]
    refine (hasSum_Bj (K := K) 0).unique
      (((hasSum_PhiA (K := K) (-X)).mul_left 2).congr_fun fun N ↦ ?_)
    rw [add_zero, Ωo_nat, τ, show (-X : K⟦X⟧) * X ^ N = -(X ^ (N + 1)) by ring]; ring
  have hA0 : (Aj 0 : K⟦X⟧) = -2 * W2 := by
    rw [lemmaP229 (K := K), ← (theorem216 (K := K) (-1)).1,
      show (-2 : K⟦X⟧) * (-2 * PhiA (-1)) = 4 * PhiA (-1) by ring]
    refine (hasSum_Aj (K := K) 0).unique
      (((hasSum_PhiA (K := K) (-1)).mul_left 4).congr_fun fun N ↦ ?_)
    rw [add_zero, Ωo_nat]
    cases N with
    | zero => simp [show (Sv 0 : K⟦X⟧) = 0 from rfl]
    | succ N => rw [wN_succ', neg_one_mul]; ring
  have h1 := (lemmaP230 (K := K) 0).1
  have h2 := (lemmaP230 (K := K) 0).2
  rw [zero_add] at h1 h2
  rw [show (-(1 : ℤ)).toNat = 0 from rfl, show (1 : ℤ).toNat = 1 from rfl, pow_zero, one_mul,
    pow_one] at h2
  refine ⟨hA0, hB0, ?_, ?_⟩
  · linear_combination h1 - hB0 + hA0
  · rw [h2]; linear_combination X * (hB0 - h1 + hB0 - hA0)

/-! ## The two sums of tails -/

lemma isUnit_of_cc {f : K⟦X⟧} (h : constantCoeff f ≠ 0) : IsUnit f :=
  PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 h)

/-- The terms `Q^{2i+2}(−Q^{2i+3}; Q²)∞/(1 + Q^{2i+2})`. -/
noncomputable def tL (i : ℕ) : K⟦X⟧ :=
  X ^ (2 * i + 2) * bInv (1 + X ^ (2 * i + 2)) * ((-(X ^ (2 * i + 3)) : K⟦X⟧); X ^ 2)_∞

/-- The terms `Q^{2i+1}(−Q^{2i+2}; Q²)∞/(1 + Q^{2i+1})`. -/
noncomputable def tW (i : ℕ) : K⟦X⟧ :=
  X ^ (2 * i + 1) * bInv (1 + X ^ (2 * i + 1)) * ((-(X ^ (2 * i + 2)) : K⟦X⟧); X ^ 2)_∞

/-- **Theorem 216** (v206), the two sums of tails (§0 item 5):
`L(Q)·(−Q; Q²)∞ = −σ*(Q)/2 + Σ_i Q^{2i+2}(−Q^{2i+3}; Q²)∞/(1 + Q^{2i+2})` and
`W₂(Q)·(−Q²; Q²)∞ = σ*(Q)/2 − Σ_i Q^{2i+1}(−Q^{2i+2}; Q²)∞/(1 + Q^{2i+1})`.

Scope: in `K[[Q]]` (`Q = X`), `K` a field, with `2 ≠ 0` for the second (`(−1; Q²)∞ = 2(−Q²; Q²)∞`
must be invertible); `−σ*(Q)/2` as `sH`. From `theorem216_tails` at `a = −Q` and `a = −1` and
Lemma P229, as in v206.

[formalises: v206 Theorem 216 (the two sums of tails)] -/
theorem theorem216_two_tails (h2 : (2 : K) ≠ 0) :
    (Lq : K⟦X⟧) * ((-X : K⟦X⟧); X ^ 2)_∞ = sH + ∑' i, tL i ∧
    (W2 : K⟦X⟧) * ((-(X ^ 2) : K⟦X⟧); X ^ 2)_∞ = -sH - ∑' i, tW i := by
  refine ⟨?_, ?_⟩
  · have hu : IsUnit (1 - (-X : K⟦X⟧)) := isUnit_of_cc (by simp)
    have hs : Summable (cT (-X : K⟦X⟧)) :=
      summable_of_dvd fun i ↦ (pow_dvd_pow _ (by omega)).trans (X_pow_dvd_cT _ i)
    have hP := (isUnit_Pa2Inf hu).mul_bInv_cancel
    rw [Lq_eq, theorem216_tails _ hu, sub_mul, ← hs.tsum_mul_right]
    have e : ∀ i, cT (-X : K⟦X⟧) i * ((-X : K⟦X⟧); X ^ 2)_∞ = -tL i := fun i ↦ by
      have hi := (isUnit_Pa2 hu (i + 1)).mul_bInv_cancel
      rw [cT, tL, qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (a := (-X : K⟦X⟧)) (i + 1)
          (tn_X_pow (K := K) two_pos),
        show (-X : K⟦X⟧) * X ^ (2 * i + 1) = -X ^ (2 * i + 2) by ring,
        show (-X : K⟦X⟧) * (X ^ 2) ^ (i + 1) = -X ^ (2 * i + 3) by ring,
        show (1 : K⟦X⟧) - -X ^ (2 * i + 2) = 1 + X ^ (2 * i + 2) by ring]
      linear_combination (-(X ^ (2 * i + 2) * bInv (1 + X ^ (2 * i + 2)) *
        ((-(X ^ (2 * i + 3)) : K⟦X⟧); X ^ 2)_∞)) * hi
    simp_rw [e, tsum_neg]
    linear_combination sH * hP
  · have h2u : IsUnit (2 : K⟦X⟧) := isUnit_of_cc (by rw [map_ofNat]; exact h2)
    have hu : IsUnit (1 - (-1 : K⟦X⟧)) := by norm_num; exact h2u
    have hs : Summable (cT (-1 : K⟦X⟧)) :=
      summable_of_dvd fun i ↦ (pow_dvd_pow _ (by omega)).trans (X_pow_dvd_cT _ i)
    have hP := (isUnit_Pa2Inf hu).mul_bInv_cancel
    have hPm : ((-1 : K⟦X⟧); X ^ 2)_∞ = 2 * ((-(X ^ 2) : K⟦X⟧); X ^ 2)_∞ := by
      rw [qPochhammerInf_eq_one_sub_mul_qPochhammerInf (tn_X_pow (K := K) two_pos)]; ring_nf
    rw [lemmaP229, theorem216_tails _ hu]
    have e : ∀ i, -2 * cT (-1 : K⟦X⟧) i * ((-(X ^ 2) : K⟦X⟧); X ^ 2)_∞ = tW i := fun i ↦ by
      have hi := (isUnit_Pa2 hu (i + 1)).mul_bInv_cancel
      have hm : ((-1 : K⟦X⟧); X ^ 2)_(i + 1) = 2 * ((-(X ^ 2) : K⟦X⟧); X ^ 2)_i := by
        rw [qPochhammer_succ]; ring_nf
      rw [hm] at hi
      rw [cT, tW, hm, qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (a := (-(X ^ 2) : K⟦X⟧)) i
          (tn_X_pow (K := K) two_pos),
        show (-1 : K⟦X⟧) * X ^ (2 * i + 1) = -X ^ (2 * i + 1) by ring,
        show (-(X ^ 2) : K⟦X⟧) * (X ^ 2) ^ i = -X ^ (2 * i + 2) by ring,
        show (1 : K⟦X⟧) - -X ^ (2 * i + 1) = 1 + X ^ (2 * i + 1) by ring]
      linear_combination (X ^ (2 * i + 1) * bInv (1 + X ^ (2 * i + 1)) *
        ((-(X ^ (2 * i + 2)) : K⟦X⟧); X ^ 2)_∞) * hi
    have hsum : ∑' i, tW i =
        -2 * (∑' i, cT (-1 : K⟦X⟧) i) * ((-(X ^ 2) : K⟦X⟧); X ^ 2)_∞ := by
      rw [← hs.tsum_mul_left, ← (hs.mul_left (-2)).tsum_mul_right]
      exact tsum_congr fun i ↦ (e i).symm
    have hP' : 2 * ((-(X ^ 2) : K⟦X⟧); X ^ 2)_∞ * bInv ((-1 : K⟦X⟧); X ^ 2)_∞ = 1 := by
      rw [← hPm]; exact hP
    rw [hsum]
    linear_combination -sH * hP'

end MockTheta.V206
