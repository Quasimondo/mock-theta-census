module

public import MockTheta.Theorem213
public import MockTheta.LemmaP207iii
import Mathlib.Tactic
import RogersRamanujan.NumberTheory.QTheory.BinomialTheorem
import RogersRamanujan.Topology.Algebra.InfiniteSum.Nonarchimedean
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# Lemma P207 of v195, whole

(i) the recurrence of the window sums `Ω′`; (ii) the three-term relation
`A′_{j+1} = Q^{j+1}(A′_{j−1} − A′_j + 2)` for every integer `j`; (iii) is `lemmaP207_iii`
(`MockTheta/LemmaP207iii.lean`); (iv) `Ĝ(−Q^k) = ½Q^{−k}A′_k` for every integer `k`, with
`Ĝ(−Q^k)` the double sums of Theorem 94 (b) of v92, and `A′₀ = 𝔐`.

The proof of (iv) is that of v195: with `B = b + k` the summand of Theorem 94 (b) is
`Q^{−k}·Q^{aB}/(Q)_{a+B−k−1}`, symmetric in `a, B`; the weights of Theorem 94 (b) plus their
reflections `(a, B) → (B, a)` are twice the oriented window `[a, B ≥ 1] − [a, B ≤ 0]` (a check
of integer inequalities), and the oriented window summed along `a + B = N + k + 1` is `Ω′(N + k)`.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.ZS

variable {K : Type*} [Field K]

/-! ## (i) -/

/-- **Lemma P207 (i)** (v195): `Ω′(M + 1) = Q^{M+1}·(Ω′(M − 1) + 2)` for every integer `M`,
`Ω′(−1) = −1` and `Ω′(−r) = −2 − Ω′(r − 2)` for `r ≥ 2`.

Scope: in `K[[s]]` (`K` any field), `Q = s²`, `Ω′` as `Ωp`; the recurrence is multiplied by
`Q^κ`, with `M + 1 = N − κ` (`N, κ ≥ 0`), so that no negative power of `Q` occurs. -/
theorem blb_P207_i :
    (∀ (M : ℤ) (N κ : ℕ), M + 1 = (N : ℤ) - κ →
      (X : K⟦X⟧) ^ (2 * κ) * Ωp (M + 1) = X ^ (2 * N) * (Ωp (M - 1) + 2)) ∧
    (Ωp (-1) : K⟦X⟧) = -1 ∧
    ∀ r : ℕ, 2 ≤ r → (Ωp (-(r : ℤ)) : K⟦X⟧) = -2 - Ωp ((r : ℤ) - 2) := by
  obtain ⟨γ1, -, γr⟩ := lemmaP124_i (K := K)
  refine ⟨fun M N κ h ↦ ?_, ?_, fun r hr ↦ ?_⟩
  · have := Ωp_rec (K := K) N κ
    rw [h, show M - 1 = (N : ℤ) - κ - 2 by omega]
    exact this
  · have := Ωp_neg (K := K) 1 le_rfl
    rw [γ1] at this
    simpa using this
  · obtain ⟨t, rfl⟩ : ∃ t, r = t + 2 := ⟨r - 2, by omega⟩
    rw [Ωp_neg _ (by omega), show ((t + 2 : ℕ) : ℤ) - 2 = (t : ℕ) by push_cast; ring, Ωp_nat,
      γr]
    ring

/-! ## (ii) -/

/-- **Lemma P207 (ii)** (v195): `A′_{j+1} = Q^{j+1}·(A′_{j−1} − A′_j + 2)` for every integer `j`.

Scope: in `K[[s]]` (`K` any field), `Q = s²`, `A′` as `Ap`; multiplied by `Q^{max(0, −j−1)}`, so
that the power `Q^{j+1}` becomes `Q^{max(0, j+1)}` and no negative power occurs. For `j ≤ −1` this
is `lemmaP207_ii` (`MockTheta/Theorem213.lean`). Summation by parts, as there. -/
theorem blb_P207_ii (j : ℤ) :
    (X : K⟦X⟧) ^ (2 * (-(j + 1)).toNat) * Ap (j + 1) =
      X ^ (2 * (j + 1).toNat) * (Ap (j - 1) - Ap j + 2) := by
  set κ := (-(j + 1)).toNat with hκ
  set e := (j + 1).toNat with he
  set Y : ℕ → K⟦X⟧ := fun N ↦ Ωp ((N : ℤ) + (j - 1)) with hY
  have hrec : ∀ N : ℕ, (X : K⟦X⟧) ^ (2 * κ) * (Pinv N * Ωp ((N : ℤ) + (j + 1))) =
      X ^ (2 * e) * (Pinv N * Y N - (if N = 0 then 0 else Pinv (N - 1) * Y N) +
        2 * (Pinv N * X ^ (2 * N))) := by
    intro N
    have h := Ωp_rec (K := K) (N + e) κ
    rw [show ((N + e : ℕ) : ℤ) - κ - 2 = (N : ℤ) + (j - 1) by push_cast; omega,
      show ((N + e : ℕ) : ℤ) - κ = (N : ℤ) + (j + 1) by push_cast; omega] at h
    simp only [hY]
    rcases N with _ | N
    · have hP0 : (Pinv 0 : K⟦X⟧) = 1 := by simp [Pinv]
      simp only [ite_true, hP0, one_mul, mul_zero, pow_zero, zero_add, sub_zero, mul_one] at h ⊢
      linear_combination h
    · have hP := Pinv_succ_ps (K := K) N
      simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      linear_combination Pinv (N + 1) * h - X ^ (2 * e) * Ωp (((N + 1 : ℕ) : ℤ) + (j - 1)) * hP
  have hS2 : HasSum (fun N : ℕ ↦ if N = 0 then (0 : K⟦X⟧) else Pinv (N - 1) * Y N)
      (∑' N : ℕ, Pinv N * Ωp ((N : ℤ) + j)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, range_one, sum_singleton,
      ite_true, sub_zero, hY]
    convert hasSum_Ap (K := K) j using 2 with N
    congr 2; push_cast; ring
  have H2 := (((hasSum_Ap (K := K) (j - 1)).sub hS2).add
    ((hasSum_Pinv_pow (K := K)).mul_left (2 : K⟦X⟧))).mul_left (X ^ (2 * e))
  have H1 := (hasSum_Ap (K := K) (j + 1)).mul_left (X ^ (2 * κ))
  have H2' : HasSum (fun N : ℕ ↦ (X : K⟦X⟧) ^ (2 * κ) * (Pinv N * Ωp ((N : ℤ) + (j + 1))))
      (X ^ (2 * e) * ((∑' N : ℕ, Pinv N * Ωp ((N : ℤ) + (j - 1))) -
        (∑' N : ℕ, Pinv N * Ωp ((N : ℤ) + j)) + 2 * bInv PQ)) := by
    rw [funext hrec]; exact H2
  have := congrArg (fun t ↦ (PQ : K⟦X⟧) * t) (H1.unique H2')
  rw [Ap, Ap, Ap]
  linear_combination this + 2 * X ^ (2 * e) * PQ_mul_bInv (K := K)

/-! ## (iv): the sums of Theorem 94 (b) of v92 -/

/-- The extra power `c_k` of `Q`: `k²` for `k < 0` (the summands of Theorem 94 (b) have exponents
`≥ −k²/4 − k` there), `0` for `k ≥ 0`. -/
def blb_c (k : ℤ) : ℕ := if k < 0 then k.natAbs ^ 2 else 0

/-- The weights of Theorem 94 (b) of v92 in its variables `(a, b)`: for `k ≥ 0`,
`[a ≥ 1, b ≥ a] + [a ≥ 1, b ≥ a + 1 − 2k]`; for `k < 0`, `2·[a ≥ 1, b ≥ a] − [a ≤ b ≤ a − 2k]`
(the sum over `a ∈ ℤ`). -/
def blb_wG (k a b : ℤ) : ℤ :=
  if 0 ≤ k then (if 1 ≤ a ∧ a ≤ b then 1 else 0) + (if 1 ≤ a ∧ a + 1 - 2 * k ≤ b then 1 else 0)
  else 2 * (if 1 ≤ a ∧ a ≤ b then 1 else 0) - (if a ≤ b ∧ b ≤ a - 2 * k then 1 else 0)

/-- The summand `Q^{k(a−1)+ab}/(Q)_{a+b−1}` of Theorem 94 (b) of v92, times `Q^{k + c_k}`, with
`1/(Q)_n = 0` for `n < 0`. The exponent is `≥ 0` wherever the weight is not `0`
(`blb_tG_exp_nonneg`). -/
noncomputable def blb_tG (k a b : ℤ) : K⟦X⟧ :=
  if 0 ≤ a + b - 1 then
    X ^ (2 * (k * (a - 1) + a * b + k + blb_c k).toNat) * Pinv (a + b - 1).toNat
  else 0

/-- `Q^{k + c_k}·Ĝ(−Q^k)`, with `Ĝ(−Q^k)` the sums of Theorem 94 (b) of v92:
`½(Q)∞·Σ_{a,b} w(a, b)·Q^{k(a−1)+ab}/(Q)_{a+b−1}`, the weights `w` as `blb_wG`. -/
noncomputable def blb_Ghat (k : ℤ) : K⟦X⟧ :=
  (2⁻¹ : K) • (PQ * ∑' p : ℤ × ℤ, (blb_wG k p.1 p.2 : K⟦X⟧) * blb_tG k p.1 p.2)

lemma blb_tG_exp_nonneg (k a b : ℤ) (hw : blb_wG k a b ≠ 0) (h : 0 ≤ a + b - 1) :
    0 ≤ k * (a - 1) + a * b + k + blb_c k := by
  have e : k * (a - 1) + a * b + k = a * (b + k) := by ring
  rw [e]
  unfold blb_wG at hw
  unfold blb_c
  rcases lt_or_ge k 0 with hk | hk
  · rw [ite_eq_left hk]
    have hk2 : ((k.natAbs ^ 2 : ℕ) : ℤ) = k ^ 2 := by
      rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs]
    rw [hk2]
    rw [ite_eq_right (by omega)] at hw
    by_cases hR : 1 ≤ a ∧ a ≤ b
    · nlinarith [sq_nonneg (2 * a + k), mul_nonneg (by omega : (0 : ℤ) ≤ a)
        (by omega : (0 : ℤ) ≤ b - a)]
    · rw [ite_eq_right hR] at hw
      have hW : a ≤ b ∧ b ≤ a - 2 * k := by
        by_contra hW; rw [ite_eq_right hW] at hw; simp at hw
      rcases le_or_gt 0 a with ha | ha
      · nlinarith [sq_nonneg (2 * a + k), mul_nonneg ha (by omega : (0 : ℤ) ≤ b - a)]
      · nlinarith [sq_nonneg (2 * a - k), mul_nonneg (by omega : (0 : ℤ) ≤ -a)
          (by omega : (0 : ℤ) ≤ a - 2 * k - b)]
  · rw [ite_eq_right (by omega)]
    rw [ite_eq_left hk] at hw
    have : 1 ≤ a ∧ 1 ≤ b + k := by split_ifs at hw <;> omega
    push_cast
    nlinarith

/-! ### The sums in the variables `(a, B)`, `B = b + k` -/

/-- `Q^{aB + c_k}/(Q)_{a+B−k−1}` (`0` if `a + B − k − 1 < 0`), symmetric in `a, B`. -/
noncomputable def blb_F (k a B : ℤ) : K⟦X⟧ :=
  if 0 ≤ a + B - k - 1 then X ^ (2 * (a * B + blb_c k).toNat) * Pinv (a + B - k - 1).toNat
  else 0

/-- The oriented window `[a, B ≥ 1] − [a, B ≤ 0]` of Lemma P80 of v102. -/
def blb_wv (a B : ℤ) : ℤ := (if 1 ≤ a ∧ 1 ≤ B then 1 else 0) - (if a ≤ 0 ∧ B ≤ 0 then 1 else 0)

lemma blb_F_comm (k a B : ℤ) : (blb_F k a B : K⟦X⟧) = blb_F k B a := by
  unfold blb_F
  rw [mul_comm a B, show B + a - k - 1 = a + B - k - 1 by ring]

lemma blb_F_zero (k a B : ℤ) (h : a + B - k - 1 < 0) : (blb_F k a B : K⟦X⟧) = 0 := by
  unfold blb_F; rw [ite_eq_right (by omega)]

/-- The weights plus their reflections are twice the oriented window. -/
lemma blb_w_sym (k a B : ℤ) (h : 0 ≤ a + B - k - 1) :
    blb_wG k a (B - k) + blb_wG k B (a - k) = 2 * blb_wv a B := by
  unfold blb_wG blb_wv
  split_ifs <;> omega

lemma blb_summable (k : ℤ) (w : ℤ × ℤ → ℤ)
    (hw : ∀ a B : ℤ, w (a, B) ≠ 0 → 0 ≤ a + B - k - 1 →
      (1 ≤ a ∧ 1 ≤ B) ∨ (a.natAbs ≤ k.natAbs + 1 ∧ B.natAbs ≤ k.natAbs + 1)) :
    Summable (fun p : ℤ × ℤ ↦ (w p : K⟦X⟧) * blb_F k p.1 p.2) := by
  classical
  let n : ℤ × ℤ → ℕ := fun p ↦ if 1 ≤ p.1 ∧ 1 ≤ p.2 then 2 * (p.1 * p.2).toNat
    else if p.1.natAbs ≤ k.natAbs + 1 ∧ p.2.natAbs ≤ k.natAbs + 1 then 0
    else p.1.natAbs + p.2.natAbs
  refine summable_of_dvd' (n := n) ?_ fun p ↦ ?_
  · refine Filter.tendsto_atTop.2 fun m ↦ Filter.eventually_cofinite.2 ?_
    set M : ℤ := m + k.natAbs + 1
    refine ((Set.finite_Icc (-M) M).prod (Set.finite_Icc (-M) M)).subset fun p hp ↦ ?_
    obtain ⟨a, B⟩ := p
    simp only [Set.mem_ofPred_eq, not_le, n] at hp
    simp only [Set.mem_prod, Set.mem_Icc]
    split_ifs at hp with h1 h2
    · have h3 : a * B < (m : ℤ) := by omega
      have : a ≤ a * B := by nlinarith
      have : B ≤ a * B := by nlinarith
      omega
    · omega
    · omega
  · obtain ⟨a, B⟩ := p
    by_cases hz : (w (a, B) : K⟦X⟧) * blb_F k a B = 0
    · rw [hz]; exact dvd_zero _
    have hF : blb_F k a B ≠ (0 : K⟦X⟧) := right_ne_zero_of_mul hz
    have hw0 : w (a, B) ≠ 0 := by rintro h; apply hz; simp [h]
    have hab : 0 ≤ a + B - k - 1 := by
      by_contra h; exact hF (blb_F_zero k a B (by omega))
    simp only [n]
    split_ifs with h1 h2
    · apply Dvd.dvd.mul_left
      unfold blb_F; rw [ite_eq_left hab]
      apply Dvd.dvd.mul_right
      apply pow_dvd_pow
      omega
    · simp
    · exfalso; rcases hw a B hw0 hab with h | h <;> tauto

lemma blb_summable_wG (k : ℤ) :
    Summable (fun p : ℤ × ℤ ↦ (blb_wG k p.1 (p.2 - k) : K⟦X⟧) * blb_F k p.1 p.2) :=
  blb_summable k (fun p ↦ blb_wG k p.1 (p.2 - k)) fun a B hw h ↦ by
    unfold blb_wG at hw; split_ifs at hw <;> omega

lemma blb_summable_wv (k : ℤ) :
    Summable (fun p : ℤ × ℤ ↦ (blb_wv p.1 p.2 : K⟦X⟧) * blb_F k p.1 p.2) :=
  blb_summable k (fun p ↦ blb_wv p.1 p.2) fun a B hw h ↦ by
    unfold blb_wv at hw; split_ifs at hw <;> omega

lemma blb_tsum_reindex (k : ℤ) :
    ∑' p : ℤ × ℤ, (blb_wG k p.1 p.2 : K⟦X⟧) * blb_tG k p.1 p.2 =
      ∑' p : ℤ × ℤ, (blb_wG k p.1 (p.2 - k) : K⟦X⟧) * blb_F k p.1 p.2 := by
  conv_rhs => rw [← (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.addRight k)).tsum_eq]
  congr 1; funext p
  obtain ⟨a, b⟩ := p
  simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id, Equiv.coe_addRight,
    add_sub_cancel_right]
  unfold blb_tG blb_F
  rw [show a + (b + k) - k - 1 = a + b - 1 by ring,
    show k * (a - 1) + a * b + k + (blb_c k : ℤ) = a * (b + k) + blb_c k by ring]

lemma blb_sum_sym (k : ℤ) (h2 : (2 : K) ≠ 0) :
    ∑' p : ℤ × ℤ, (blb_wG k p.1 (p.2 - k) : K⟦X⟧) * blb_F k p.1 p.2 =
      ∑' p : ℤ × ℤ, (blb_wv p.1 p.2 : K⟦X⟧) * blb_F k p.1 p.2 := by
  have hs1 := blb_summable_wG (K := K) k
  have hsw : ∀ p : ℤ × ℤ, (blb_wG k p.2 (p.1 - k) : K⟦X⟧) * blb_F k p.1 p.2 =
      (fun p : ℤ × ℤ ↦ (blb_wG k p.1 (p.2 - k) : K⟦X⟧) * blb_F k p.1 p.2)
        ((Equiv.prodComm ℤ ℤ) p) := fun p ↦ by
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [blb_F_comm]
  have hs2 : Summable (fun p : ℤ × ℤ ↦ (blb_wG k p.2 (p.1 - k) : K⟦X⟧) * blb_F k p.1 p.2) := by
    rw [funext hsw]
    exact (Equiv.summable_iff (Equiv.prodComm ℤ ℤ) (f := fun p : ℤ × ℤ ↦
      (blb_wG k p.1 (p.2 - k) : K⟦X⟧) * blb_F k p.1 p.2)).mpr hs1
  have e1 : ∑' p : ℤ × ℤ, (blb_wG k p.2 (p.1 - k) : K⟦X⟧) * blb_F k p.1 p.2 =
      ∑' p : ℤ × ℤ, (blb_wG k p.1 (p.2 - k) : K⟦X⟧) * blb_F k p.1 p.2 := by
    rw [funext hsw]
    exact Equiv.tsum_eq (Equiv.prodComm ℤ ℤ) (fun p : ℤ × ℤ ↦
      (blb_wG k p.1 (p.2 - k) : K⟦X⟧) * blb_F k p.1 p.2)
  have e3 : (fun p : ℤ × ℤ ↦ (blb_wG k p.1 (p.2 - k) : K⟦X⟧) * blb_F k p.1 p.2 +
      (blb_wG k p.2 (p.1 - k) : K⟦X⟧) * blb_F k p.1 p.2) =
      fun p ↦ 2 * ((blb_wv p.1 p.2 : K⟦X⟧) * blb_F k p.1 p.2) := by
    funext p
    obtain ⟨a, B⟩ := p
    by_cases hab : 0 ≤ a + B - k - 1
    · rw [← add_mul, ← Int.cast_add, blb_w_sym k a B hab]; push_cast; ring
    · simp [blb_F_zero k a B (by omega)]
  have e2 := hs1.tsum_add hs2
  rw [e3, e1, (blb_summable_wv (K := K) k).tsum_mul_left] at e2
  have h2' : (2 : K⟦X⟧) ≠ 0 := fun h ↦ h2 (by
    have := congrArg (constantCoeff (R := K)) h
    rwa [map_ofNat, map_zero] at this)
  apply mul_left_cancel₀ h2'
  linear_combination -e2

/-- The oriented window summed along `a + B = M + 1` is `Ω′(M)`, for `M ≥ 0`. -/
lemma blb_fiber_nat (m c : ℕ) :
    HasSum (fun a : ℤ ↦ (blb_wv a ((m : ℤ) + 1 - a) : K⟦X⟧) *
      X ^ (2 * (a * ((m : ℤ) + 1 - a) + c).toNat)) (X ^ (2 * c) * Ωp m) := by
  classical
  let s : Finset ℤ := (range m).map
    ⟨fun i : ℕ ↦ (i : ℤ) + 1, (add_left_injective 1).comp Nat.cast_injective⟩
  have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ)
    (s := s) (f := fun a : ℤ ↦
    (blb_wv a ((m : ℤ) + 1 - a) : K⟦X⟧) * X ^ (2 * (a * ((m : ℤ) + 1 - a) + c).toNat))
    (fun a ha ↦ by
      have hw : blb_wv a ((m : ℤ) + 1 - a) = 0 := by
        have h1 : ¬ (1 ≤ a ∧ 1 ≤ (m : ℤ) + 1 - a) := by
          rintro ⟨h1, h2⟩
          exact ha (mem_map.2 ⟨(a - 1).toNat, mem_range.2 (by omega), by simp; omega⟩)
        unfold blb_wv
        rw [ite_eq_right h1, ite_eq_right (by omega)]; rfl
      simp [hw])
  convert h using 1
  change _ = ∑ x ∈ s, _
  rw [sum_map]
  change X ^ (2 * c) * ∑ a ∈ range m, (X : K⟦X⟧) ^ (2 * ((a + 1) * (m - a))) = _
  rw [mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi := mem_range.mp hi
  simp only [Function.Embedding.coeFn_mk]
  have hw : blb_wv ((i : ℤ) + 1) ((m : ℤ) + 1 - ((i : ℤ) + 1)) = 1 := by
    unfold blb_wv; rw [ite_eq_left (by omega), ite_eq_right (by omega)]; rfl
  rw [hw, show ((i : ℤ) + 1) * ((m : ℤ) + 1 - ((i : ℤ) + 1)) + (c : ℤ) =
    (((i + 1) * (m - i) + c : ℕ) : ℤ) by push_cast [Nat.cast_sub hi.le]; ring,
    Int.toNat_natCast, Int.cast_one, one_mul, ← pow_add]
  ring_nf

/-- The oriented window summed along `a + B = M + 1` is `Ω′(M)`, for `M = −r − 1 < 0`. -/
lemma blb_fiber_neg (r c : ℕ) :
    HasSum (fun a : ℤ ↦ (blb_wv a (Int.negSucc r + 1 - a) : K⟦X⟧) *
      X ^ (2 * (a * (Int.negSucc r + 1 - a) + c).toNat)) (X ^ (2 * c) * Ωp (Int.negSucc r)) := by
  classical
  let s : Finset ℤ := (range (r + 1)).map
    ⟨fun b : ℕ ↦ -(b : ℤ), neg_injective.comp Nat.cast_injective⟩
  have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ)
    (s := s) (f := fun a : ℤ ↦
    (blb_wv a (Int.negSucc r + 1 - a) : K⟦X⟧) * X ^ (2 * (a * (Int.negSucc r + 1 - a) + c).toNat))
    (fun a ha ↦ by
      have hw : blb_wv a (Int.negSucc r + 1 - a) = 0 := by
        have h1 : ¬ (a ≤ 0 ∧ -((r : ℤ) + 1) + 1 - a ≤ 0) := by
          rintro ⟨h1, h2⟩
          exact ha (mem_map.2 ⟨(-a).toNat, mem_range.2 (by omega), by simp; omega⟩)
        unfold blb_wv
        rw [Int.negSucc_eq, ite_eq_right (by omega), ite_eq_right h1]; rfl
      simp [hw])
  convert h using 1
  change _ = ∑ x ∈ s, _
  rw [sum_map]
  change X ^ (2 * c) * -∑ b ∈ range (r + 1), (X : K⟦X⟧) ^ (2 * (b * (r - b))) = _
  rw [mul_neg, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun b hb ↦ ?_
  have hb := mem_range.mp hb
  simp only [Function.Embedding.coeFn_mk]
  have hw : blb_wv (-(b : ℤ)) (Int.negSucc r + 1 - -(b : ℤ)) = -1 := by
    unfold blb_wv; rw [Int.negSucc_eq, ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
  rw [hw, show -(b : ℤ) * (Int.negSucc r + 1 - -(b : ℤ)) + (c : ℤ) =
    ((b * (r - b) + c : ℕ) : ℤ) by
      rw [Int.negSucc_eq]; push_cast [Nat.cast_sub (show b ≤ r by omega)]; ring,
    Int.toNat_natCast, Int.cast_neg, Int.cast_one, neg_one_mul, ← pow_add]
  ring_nf

lemma blb_fiber (M : ℤ) (c : ℕ) :
    HasSum (fun a : ℤ ↦ (blb_wv a (M + 1 - a) : K⟦X⟧) * X ^ (2 * (a * (M + 1 - a) + c).toNat))
      (X ^ (2 * c) * Ωp M) := by
  rcases M with m | r
  · exact blb_fiber_nat m c
  · exact blb_fiber_neg r c

/-- Lemma P80 of v102 in the notation of v195: the oriented window sum is `Q^{c_k}·A′_k/(Q)∞`. -/
lemma blb_hasSum_wv (k : ℤ) :
    HasSum (fun p : ℤ × ℤ ↦ (blb_wv p.1 p.2 : K⟦X⟧) * blb_F k p.1 p.2)
      (X ^ (2 * blb_c k) * ∑' N : ℕ, Pinv N * Ωp ((N : ℤ) + k)) := by
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun q ↦ (q.2, q.1 + k + 1 - q.2)
      invFun := fun p ↦ (p.1 + p.2 - k - 1, p.1)
      left_inv := fun q ↦ Prod.ext (by dsimp only; ring) rfl
      right_inv := fun p ↦ Prod.ext rfl (by dsimp only; ring) }
  have h1 := (e.hasSum_iff).mpr (blb_summable_wv (K := K) k).hasSum
  let fib : ℤ → K⟦X⟧ := fun N ↦
    if 0 ≤ N then X ^ (2 * blb_c k) * Ωp (N + k) * Pinv N.toNat else 0
  have hfib : ∀ N : ℤ, HasSum (fun a : ℤ ↦ ((fun p : ℤ × ℤ ↦ (blb_wv p.1 p.2 : K⟦X⟧) *
      blb_F k p.1 p.2) ∘ e) (N, a)) (fib N) := fun N ↦ by
    by_cases hN : 0 ≤ N
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hN
      simp only [fib, ite_eq_left hN, Int.toNat_natCast]
      convert (blb_fiber (K := K) ((n : ℤ) + k) (blb_c k)).mul_right (Pinv n) using 1
      funext a
      simp only [Function.comp, e, Equiv.coe_fn_mk, blb_F]
      rw [ite_eq_left (by omega), show a + ((n : ℤ) + k + 1 - a) - k - 1 = (n : ℕ) by ring,
        Int.toNat_natCast, show (n : ℤ) + k + 1 - a = (n : ℤ) + k + 1 - a from rfl]
      ring_nf
    · simp only [fib, ite_eq_right hN]
      convert hasSum_zero with a
      simp only [Function.comp, e, Equiv.coe_fn_mk]
      rw [blb_F_zero k _ _ (by omega), mul_zero]
  have h2 := h1.prod_fiberwise hfib
  have h3 : HasSum fib (X ^ (2 * blb_c k) * ∑' N : ℕ, Pinv N * Ωp ((N : ℤ) + k) + 0) := by
    refine HasSum.of_nat_of_neg_add_one ?_ ?_
    · convert (hasSum_Ap (K := K) k).mul_left (X ^ (2 * blb_c k)) using 1
      funext n
      simp only [fib, ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast]
      ring
    · convert hasSum_zero with n
      simp only [fib]
      rw [ite_eq_right (by omega)]
  rw [add_zero] at h3
  rw [← h2.unique h3]
  exact (blb_summable_wv (K := K) k).hasSum

/-- **Lemma P207 (iv)** (v195): `Ĝ(−Q^k) = ½·Q^{−k}·A′_k` for every integer `k`, with `Ĝ(−Q^k)`
the double sums of Theorem 94 (b) of v92.

Scope: in `K[[s]]` (`K` any field; for `2 = 0` both sides are `0`), `Q = s²`; both sides
multiplied by `Q^{k + c_k}` (`c_k = k²` for `k < 0`, `0` for `k ≥ 0`), so that every summand is
a power series: `blb_Ghat k` is `Q^{k + c_k}·Ĝ(−Q^k)`, the sums of Theorem 94 (b) with the
convention `1/(Q)_n = 0` for `n < 0`; `A′` as `Ap`. -/
theorem blb_P207_iv (k : ℤ) :
    blb_Ghat (K := K) k = (2⁻¹ : K) • (X ^ (2 * blb_c k) * Ap k) := by
  by_cases h2 : (2 : K) = 0
  · simp [blb_Ghat, h2]
  rw [blb_Ghat, blb_tsum_reindex, blb_sum_sym k h2, (blb_hasSum_wv k).tsum_eq, Ap]
  congr 1; ring

/-- `𝔐 = Σ_{a,b≥1} Q^{ab}(Q^{a+b})∞` (v92), written with `(Q^{a+b})∞ = (Q)∞/(Q)_{a+b−1}`. -/
noncomputable def blb_frakM : K⟦X⟧ :=
  PQ * ∑' p : ℕ × ℕ, X ^ (2 * ((p.1 + 1) * (p.2 + 1))) * Pinv (p.1 + p.2 + 1)

/-- `A′₀ = 𝔐` (Lemma P207 (iv) of v195 at `k = 0`, "in particular"). -/
theorem blb_Ap_zero : (Ap 0 : K⟦X⟧) = blb_frakM := by
  have h := (blb_hasSum_wv (K := K) 0).tsum_eq
  have hc : blb_c 0 = 0 := by simp [blb_c]
  rw [hc, mul_zero, pow_zero, one_mul] at h
  rw [Ap, blb_frakM, ← h]
  congr 1
  have hg : Function.Injective (fun p : ℕ × ℕ ↦ ((p.1 : ℤ) + 1, (p.2 : ℤ) + 1)) :=
    fun p q hpq ↦ by
      simp only [Prod.mk.injEq, add_left_inj, Nat.cast_inj] at hpq
      exact Prod.ext hpq.1 hpq.2
  rw [← hg.tsum_eq (f := fun p : ℤ × ℤ ↦ (blb_wv p.1 p.2 : K⟦X⟧) * blb_F 0 p.1 p.2)]
  · congr 1; funext p
    obtain ⟨i, j⟩ := p
    have hw : blb_wv ((i : ℤ) + 1) ((j : ℤ) + 1) = 1 := by
      unfold blb_wv; rw [ite_eq_left (by omega), ite_eq_right (by omega)]; rfl
    simp only [hw, Int.cast_one, one_mul, blb_F, hc]
    rw [ite_eq_left (by omega), show ((i : ℤ) + 1) * ((j : ℤ) + 1) + ((0 : ℕ) : ℤ) =
      (((i + 1) * (j + 1) : ℕ) : ℤ) by push_cast; ring,
      show (i : ℤ) + 1 + ((j : ℤ) + 1) - 0 - 1 = ((i + j + 1 : ℕ) : ℤ) by push_cast; ring,
      Int.toNat_natCast, Int.toNat_natCast]
  · intro p hp
    obtain ⟨a, B⟩ := p
    have hF : blb_F 0 a B ≠ (0 : K⟦X⟧) := right_ne_zero_of_mul hp
    have hw : blb_wv a B ≠ 0 := by rintro h; apply hp; simp [h]
    have hab : 0 ≤ a + B - 0 - 1 := by
      by_contra h; exact hF (blb_F_zero 0 a B (by omega))
    unfold blb_wv at hw
    refine ⟨((a - 1).toNat, (B - 1).toNat), ?_⟩
    split_ifs at hw <;> simp_all <;> omega

/-- **Lemma P207** (v195), all four parts: (i) the recurrence of `Ω′`; (ii) the three-term relation
of `A′_j` for every integer `j`; (iii) `A′_{−κ} = −2κ + 1 + 2𝔇 + O(Q^{κ−1})`; (iv)
`Ĝ(−Q^k) = ½·Q^{−k}·A′_k` for every integer `k`, and `A′₀ = 𝔐`.

Scope: in `K[[s]]` (`K` any field), `Q = s²`; `Ω′`, `A′`, `𝔇`, `𝔐` as `Ωp`, `Ap`, `frakD`,
`blb_frakM`. Negative powers of `Q` are cleared: in (i) the recurrence is multiplied by `Q^κ`
(`M + 1 = N − κ`), in (ii) by `Q^{max(0, −j−1)}`, in (iii) `κ = k + 1` and `O(Q^{κ−1})` is an
explicit multiple of `Q^{κ−1}`, in (iv) both sides by `Q^{k + c_k}` (`blb_Ghat k` is
`Q^{k + c_k}·Ĝ(−Q^k)`, the sums of Theorem 94 (b) of v92 with `1/(Q)_n = 0` for `n < 0`).
Nothing of the statement is left out.

[formalises: v195 Lemma P207] -/
theorem lemmaP207 :
    ((∀ (M : ℤ) (N κ : ℕ), M + 1 = (N : ℤ) - κ →
      (X : K⟦X⟧) ^ (2 * κ) * Ωp (M + 1) = X ^ (2 * N) * (Ωp (M - 1) + 2)) ∧
      (Ωp (-1) : K⟦X⟧) = -1 ∧
      ∀ r : ℕ, 2 ≤ r → (Ωp (-(r : ℤ)) : K⟦X⟧) = -2 - Ωp ((r : ℤ) - 2)) ∧
    (∀ j : ℤ, (X : K⟦X⟧) ^ (2 * (-(j + 1)).toNat) * Ap (j + 1) =
      X ^ (2 * (j + 1).toNat) * (Ap (j - 1) - Ap j + 2)) ∧
    (∀ k : ℕ, ∃ c : K⟦X⟧, -(Ap (-((k + 1 : ℕ) : ℤ)) : K⟦X⟧) =
      2 * ((k + 1 : ℕ) : K⟦X⟧) - 1 - 2 * frakD + X ^ (2 * k) * c) ∧
    (∀ k : ℤ, blb_Ghat (K := K) k = (2⁻¹ : K) • (X ^ (2 * blb_c k) * Ap k)) ∧
    (Ap 0 : K⟦X⟧) = blb_frakM :=
  ⟨blb_P207_i, blb_P207_ii, lemmaP207_iii, blb_P207_iv, blb_Ap_zero⟩

end MockTheta.ZS
