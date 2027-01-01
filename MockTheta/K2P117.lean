module

public import MockTheta.Theorem141c
import Mathlib.Tactic

/-!
# Lemma P117 (v143) for all integers `r, s`

For every `k ≥ 1` and all integers `r, s`,

  `Σ_{L≥0, L≡r−s mod 2} Q^{L²/4}·X^{(k)}_L(r, s)/(Q)_L = Q^{(r−s)²/4}·N^{(k)}(s, 2r)/(Q)∞`,

with `X^{(k)}_L(r, s) = Σ_j {Q^{j(k(k+1)j+(k+1)r−ks)}[L; (L−r+s)/2 − (k+1)j] −
Q^{(kj+r)((k+1)j+s)}[L; (L−r−s)/2 − (k+1)j]}` (`Xq`) and
`N^{(k)}(ρ, σ) = Σ_n [Q^{n(pp′n+p′ρ−pσ)} − Q^{(pn+ρ)(p′n+σ)}]`, `p = k + 1`, `p′ = 2k + 1`
(`k2_N`). `Theorem141c.lean` has the case `1 ≤ r, s ≤ k` (`lemmaP117`, in the form with the
signs used for Theorem 141 (c)); here the restriction is removed.

The proof is that of v143 (Lemma P115 of v142): the double sum over `L` and `j` is summable (the
exponents in `j` are bounded below for fixed `r, s`), each column is the Durfee rectangle
identity (`cauchyQ`, Cauchy's summation) and the columns are the terms of `N^{(k)}(s, 2r)`.
The powers `Q^{L²/4}` and `Q^{(r−s)²/4}` are fractional; the statement is divided by
`Q^{(r−s)²/4}`, which leaves the integral exponents `(L² − (r−s)²)/4` (exact where
`X_L(r, s) ≠ 0`).
-/

@[expose] public section

open Finset Filter WithZero
open scoped QTheory LaurentSeries

namespace MockTheta.K2P117

open MockTheta.V152 MockTheta.RS MockTheta.ZS MockTheta.V73

variable {K : Type*} [Field K]

/-- `N^{(k)}(ρ, σ) = Σ_n [Q^{n(pp′n+p′ρ−pσ)} − Q^{(pn+ρ)(p′n+σ)}]`, `p = k + 1`, `p′ = 2k + 1`,
at `Q` in `K((s))`. -/
noncomputable def k2_N (k : ℕ) (ρ σ : ℤ) : K⸨X⸩ :=
  ∑' n : ℤ, ((Qt : K⸨X⸩) ^ (n * ((k + 1) * (2 * k + 1) * n + (2 * k + 1) * ρ - (k + 1) * σ)) -
    (Qt : K⸨X⸩) ^ (((k + 1) * n + ρ) * ((2 * k + 1) * n + σ)))

lemma k2_hB : IsBase (Qt : K⸨X⸩) 2 := isBase_Qt

/-! ## Summability of theta series -/

lemma k2_summable_theta (a b c : ℤ) (ha : 1 ≤ a) :
    Summable fun n : ℤ ↦ (Qt : K⸨X⸩) ^ (a * n ^ 2 + b * n + c) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  have hfin : {n : ℤ | |n| ≤ |b| + |c| + |D|}.Finite :=
    (Set.finite_Icc (-(|b| + |c| + |D|)) (|b| + |c| + |D|)).subset fun n hn ↦ by
      simpa [abs_le] using hn
  filter_upwards [hfin.eventually_cofinite_notMem] with n hn
  simp only [not_le] at hn
  rw [k2_hB.v_zpow, exp_le_exp]
  have h1 : |b * n| = |b| * |n| := abs_mul _ _
  have h2 : n ^ 2 = |n| * |n| := by rw [← sq_abs, sq]
  have h3 := neg_abs_le (b * n)
  have h4 := neg_abs_le c
  have h5 := le_abs_self D
  have h6 : 0 ≤ |b| := abs_nonneg b
  have h8 : 0 ≤ |c| := abs_nonneg c
  have h9 : 0 ≤ |D| := abs_nonneg D
  have h7 : |b| * |n| + |n| ≤ |n| * |n| := by nlinarith [abs_nonneg n]
  have h10 : n ^ 2 ≤ a * n ^ 2 := by nlinarith [sq_nonneg n]
  nlinarith

/-! ## The Durfee sum without signs -/

/-- `Σ_L Q^{(L²−t²)/4}[L; (L+t)/2]/(Q)_L = 1/(Q)∞` (Cauchy's summation, `L = 2n + |t|`). -/
lemma k2_hasSum_inner (t : ℤ) :
    HasSum (fun L : ℕ ↦ (Qt : K⸨X⸩) ^ (((L : ℤ) ^ 2 - t ^ 2) / 4) * ((Qt; Qt)_L)⁻¹ *
      gbq Qt L t) (((Qt : K⸨X⸩); Qt)_∞)⁻¹ := by
  set N := t.natAbs with hN
  have hB := k2_hB (K := K)
  have hNt : |t| = (N : ℤ) := Int.abs_eq_natAbs t
  have hg : Function.Injective (fun n : ℕ ↦ 2 * n + N) := fun a b h ↦ by simp at h; omega
  have hf : ∀ L ∉ Set.range (fun n : ℕ ↦ 2 * n + N), (Qt : K⸨X⸩) ^ (((L : ℤ) ^ 2 - t ^ 2) / 4) *
      ((Qt; Qt)_L)⁻¹ * gbq Qt L t = 0 := by
    intro L hL
    have : gbq (Qt : K⸨X⸩) L t = 0 := by
      rw [gbq, ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      rw [hNt] at h2
      have := Int.natAbs_eq t
      exact absurd ⟨(L - N) / 2, show 2 * ((L - N) / 2) + N = L by omega⟩ hL
    rw [this, mul_zero]
  rw [← hg.hasSum_iff hf, ← one_div]
  convert cauchyQ hB N using 1
  funext n
  simp only [Function.comp_apply]
  have hE : (((2 * n + N : ℕ) : ℤ) ^ 2 - t ^ 2) / 4 = ((n ^ 2 + n * N : ℕ) : ℤ) := by
    rw [show ((2 * n + N : ℕ) : ℤ) ^ 2 - t ^ 2 = 4 * ((n ^ 2 + n * N : ℕ) : ℤ) by
      rw [← Int.natAbs_sq t, ← hN]; push_cast; ring, Int.mul_ediv_cancel_left _ four_ne_zero]
  obtain ⟨a, ha, hab, hq⟩ : ∃ a, a ≤ 2 * n + N ∧
      ((a = n + N ∧ 2 * n + N - a = n) ∨ (a = n ∧ 2 * n + N - a = n + N)) ∧
      gbq (Qt : K⸨X⸩) (2 * n + N) t = qChoose Qt (2 * n + N) a := by
    have hc : (((2 * n + N : ℕ) : ℤ) + t) % 2 = 0 ∧ |t| ≤ ((2 * n + N : ℕ) : ℤ) := by
      constructor <;> push_cast <;> omega
    rw [gbq, ite_eq_left_of_eq_true _ _ (eq_true hc)]
    rcases le_or_gt 0 t with ht | ht
    · refine ⟨n + N, by omega, Or.inl ⟨rfl, by omega⟩, ?_⟩
      rw [show (((2 * n + N : ℕ) : ℤ) + t) / 2 = ((n + N : ℕ) : ℤ) by push_cast; omega,
        Int.toNat_natCast]
    · refine ⟨n, by omega, Or.inr ⟨rfl, by omega⟩, ?_⟩
      rw [show (((2 * n + N : ℕ) : ℤ) + t) / 2 = ((n : ℕ) : ℤ) by push_cast; omega,
        Int.toNat_natCast]
  have hP := qChoose_mul_qPochhammer_mul_qPochhammer (q := (Qt : K⸨X⸩)) ha
  rw [hE, hq, zpow_natCast, ← hP]
  have h1 := hB.poch_ne_zero n
  have h2 := hB.poch_ne_zero (n + N)
  have h3 : qChoose (Qt : K⸨X⸩) (2 * n + N) a ≠ 0 := fun h ↦
    hB.poch_ne_zero (2 * n + N) (by rw [← hP, h]; ring)
  rcases hab with ⟨rfl, h4⟩ | ⟨rfl, h4⟩ <;> rw [h4] <;> field_simp

/-- `Q^{(L²−t₀²)/4}[L; (L+t)/2] = Q^{(t²−t₀²)/4}·Q^{(L²−t²)/4}[L; (L+t)/2]` for `t ≡ t₀`. -/
lemma k2_split (L : ℕ) (t t₀ : ℤ) (ht : (2 : ℤ) ∣ t - t₀) :
    (Qt : K⸨X⸩) ^ (((L : ℤ) ^ 2 - t₀ ^ 2) / 4) * gbq Qt L t =
      Qt ^ ((t ^ 2 - t₀ ^ 2) / 4) * (Qt ^ (((L : ℤ) ^ 2 - t ^ 2) / 4) * gbq Qt L t) := by
  by_cases hd : (2 : ℤ) ∣ L + t
  · obtain ⟨w, hw⟩ := hd
    obtain ⟨u, hu⟩ := ht
    have h1 : (4 : ℤ) ∣ (L : ℤ) ^ 2 - t ^ 2 :=
      ⟨w * (w - t), by linear_combination ((L : ℤ) - t + 2 * w) * hw⟩
    have h2 : (4 : ℤ) ∣ t ^ 2 - t₀ ^ 2 :=
      ⟨u * (t - u), by linear_combination (t + t₀ - 2 * u) * hu⟩
    rw [← mul_assoc, ← zpow_add₀ Qt_ne_zero, ← Int.add_ediv_of_dvd_left h2,
      show t ^ 2 - t₀ ^ 2 + ((L : ℤ) ^ 2 - t ^ 2) = (L : ℤ) ^ 2 - t₀ ^ 2 by ring]
  · rw [gbq_eq_zero_of_not_dvd _ _ _ hd]; ring

/-! ## The double family -/

/-- The term `(L, j)`: `Q^{(L²−(r−s)²)/4}/(Q)_L` times the term `j` of `X_L(r, s)`. -/
noncomputable def k2_dG (k : ℕ) (r s : ℤ) (p : ℕ × ℤ) : K⸨X⸩ :=
  (Qt : K⸨X⸩) ^ (((p.1 : ℤ) ^ 2 - (r - s) ^ 2) / 4) * ((Qt; Qt)_p.1)⁻¹ * xT k p.1 r s p.2

lemma k2_dG_out (k : ℕ) (r s : ℤ) (L : ℕ) (j : ℤ) (h : j ∉ win (L + r.natAbs + s.natAbs)) :
    k2_dG (K := K) k r s (L, j) = 0 := by
  have hj := win_far h
  rw [k2_dG, xT, gbq_out _ _ _ (far_t k L r s j hj s (Or.inl rfl)),
    gbq_out _ _ _ (far_t k L r s j hj (-s) (Or.inr rfl))]
  ring

lemma k2_hasSum_row (k : ℕ) (r s : ℤ) (L : ℕ) :
    HasSum (fun j ↦ k2_dG (K := K) k r s (L, j))
      ((Qt : K⸨X⸩) ^ (((L : ℤ) ^ 2 - (r - s) ^ 2) / 4) * ((Qt; Qt)_L)⁻¹ * Xq k L r s) := by
  rw [Xq, mul_sum]
  exact hasSum_sum_of_ne_finset_zero fun j hj ↦ k2_dG_out k r s L j hj

/-- The bound `B` with both exponents of `xT` at least `−B`. -/
def k2_B (k : ℕ) (r s : ℤ) : ℤ :=
  ((k + 1) * r - k * s) ^ 2 + (k * s + (k + 1) * r) ^ 2 + |r * s|

lemma k2_B_nonneg (k : ℕ) (r s : ℤ) : 0 ≤ k2_B k r s := by
  unfold k2_B; positivity

lemma k2_v_xT (k : ℕ) (hk : 1 ≤ k) (r s : ℤ) (L : ℕ) (j : ℤ) :
    Valued.v (xT (K := K) k L r s j) ≤ exp (2 * k2_B k r s) := by
  have hB := k2_hB (K := K)
  have hkk : (1 : ℤ) ≤ k * (k + 1) := by
    have : (1 : ℤ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hj2 : 0 ≤ j ^ 2 := sq_nonneg j
  have hrs := neg_abs_le (r * s)
  refine Valuation.map_sub_le _ ?_ ?_ <;> rw [map_mul]
  · refine mul_le_one'' ?_ (v_gbq_Qt _ _)
    rw [hB.v_zpow, exp_le_exp, k2_B]
    nlinarith [sq_nonneg (2 * j + ((k + 1) * r - k * s)), sq_nonneg (k * s + (k + 1) * r),
      mul_le_mul_of_nonneg_right hkk hj2]
  · refine mul_le_one'' ?_ (v_gbq_Qt _ _)
    rw [hB.v_zpow, exp_le_exp, k2_B]
    nlinarith [sq_nonneg (2 * j + (k * s + (k + 1) * r)), sq_nonneg ((k + 1) * r - k * s),
      mul_le_mul_of_nonneg_right hkk hj2]
where
  mul_le_one'' {a b c : WithZero (Multiplicative ℤ)} (ha : a ≤ c) (hb : b ≤ 1) : a * b ≤ c := by
    simpa using mul_le_mul' ha hb

lemma k2_summable_dG (k : ℕ) (hk : 1 ≤ k) (r s : ℤ) : Summable (k2_dG (K := K) k r s) := by
  have hB := k2_hB (K := K)
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  set T : ℤ := (r - s) ^ 2
  set M : ℕ := (T + 4 * |D| + 8 * k2_B k r s + 4).toNat with hM
  set Bw : ℕ := M + r.natAbs + s.natAbs with hBw
  have hfin : {p : ℕ × ℤ | p.1 < M ∧ |p.2| ≤ Bw}.Finite := by
    refine ((Set.finite_Iio M).prod (Set.finite_Icc (-(Bw : ℤ)) Bw)).subset fun p hp ↦ ?_
    simp only [Set.mem_ofPred_eq, abs_le] at hp
    simp only [Set.mem_prod, Set.mem_Iio, Set.mem_Icc]
    omega
  filter_upwards [hfin.eventually_cofinite_notMem] with p hp
  simp only [not_and, not_le] at hp
  have hD0 : 0 ≤ |D| := abs_nonneg D
  by_cases hs : M ≤ p.1
  · rw [k2_dG, map_mul, map_mul, hB.v_zpow, map_inv₀, hB.v_poch, inv_one, mul_one]
    refine (mul_le_mul_right (k2_v_xT k hk r s p.1 p.2) _).trans ?_
    rw [← exp_add, exp_le_exp]
    have hS : (p.1 : ℤ) ≤ (p.1 : ℤ) ^ 2 := by nlinarith
    have h1 := le_abs_self D
    have h3 : T + 4 * |D| + 8 * k2_B k r s + 4 ≤ (M : ℤ) := Int.self_le_toNat _
    have h4 : (M : ℤ) ≤ p.1 := by exact_mod_cast hs
    have h5 := k2_B_nonneg k r s
    have h6 : 0 ≤ T := sq_nonneg _
    generalize (p.1 : ℤ) ^ 2 = S at hS ⊢
    generalize k2_B k r s = B at h3 h5 ⊢
    omega
  · obtain ⟨L, j⟩ := p
    have hj := hp (by omega)
    dsimp only at hj
    rw [k2_dG_out k r s L j ?_, map_zero]
    · exact zero_le
    simp only [win, mem_Icc, not_and_or, not_le]
    rw [lt_abs] at hj
    have e1 := Int.natCast_natAbs r
    have e2 := Int.natCast_natAbs s
    have e3 := abs_nonneg r
    have e4 := abs_nonneg s
    have e5 := sq_nonneg (r - s)
    have e6 := k2_B_nonneg k r s
    push_cast at hj ⊢
    omega

/-! ## The columns -/

lemma k2_hasSum_col (k : ℕ) (r s j : ℤ) :
    HasSum (fun L : ℕ ↦ k2_dG (K := K) k r s (L, j))
      (((Qt : K⸨X⸩) ^ ((k + 1) * (2 * k + 1) * j ^ 2 + 2 * (k + 1) * r * j - (2 * k + 1) * s * j) -
        Qt ^ ((k + 1) * (2 * k + 1) * j ^ 2 + 2 * (k + 1) * r * j + (2 * k + 1) * s * j +
          2 * r * s)) * ((Qt; Qt)_∞)⁻¹) := by
  set t₁ := s - r - 2 * (k + 1) * j
  set t₂ := -s - r - 2 * (k + 1) * j
  have h := ((k2_hasSum_inner (K := K) t₁).mul_left
    (Qt ^ (j * (k * (k + 1) * j + (k + 1) * r - k * s)) * Qt ^ ((t₁ ^ 2 - (r - s) ^ 2) / 4))).sub
    ((k2_hasSum_inner (K := K) t₂).mul_left
    (Qt ^ ((k * j + r) * ((k + 1) * j + s)) * Qt ^ ((t₂ ^ 2 - (r - s) ^ 2) / 4)))
  have d1 : (2 : ℤ) ∣ t₁ - (r - s) := ⟨s - r - (k + 1) * j, by ring⟩
  have d2 : (2 : ℤ) ∣ t₂ - (r - s) := ⟨-r - (k + 1) * j, by ring⟩
  convert h using 1
  · funext L
    have e1 := k2_split (K := K) L t₁ (r - s) d1
    have e2 := k2_split (K := K) L t₂ (r - s) d2
    simp only [k2_dG, xT]
    linear_combination (((Qt : K⸨X⸩); Qt)_L)⁻¹ *
      (Qt ^ (j * (k * (k + 1) * j + (k + 1) * r - k * s)) * e1 -
        Qt ^ ((k * j + r) * ((k + 1) * j + s)) * e2)
  · have f1 : (t₁ ^ 2 - (r - s) ^ 2) / 4 = (k + 1) ^ 2 * j ^ 2 - (k + 1) * (s - r) * j := by
      rw [show t₁ ^ 2 - (r - s) ^ 2 = 4 * ((k + 1) ^ 2 * j ^ 2 - (k + 1) * (s - r) * j) by ring,
        Int.mul_ediv_cancel_left _ four_ne_zero]
    have f2 : (t₂ ^ 2 - (r - s) ^ 2) / 4 = r * s + (k + 1) * (r + s) * j + (k + 1) ^ 2 * j ^ 2 := by
      rw [show t₂ ^ 2 - (r - s) ^ 2 = 4 * (r * s + (k + 1) * (r + s) * j + (k + 1) ^ 2 * j ^ 2) by
        ring, Int.mul_ediv_cancel_left _ four_ne_zero]
    rw [f1, f2, ← zpow_add₀ Qt_ne_zero, ← zpow_add₀ Qt_ne_zero]
    ring_nf

/-! ## Lemma P117 -/

lemma k2_hasSum_N (k : ℕ) (r s : ℤ) :
    HasSum (fun j : ℤ ↦ (Qt : K⸨X⸩) ^ ((k + 1) * (2 * k + 1) * j ^ 2 + 2 * (k + 1) * r * j -
        (2 * k + 1) * s * j) - Qt ^ ((k + 1) * (2 * k + 1) * j ^ 2 + 2 * (k + 1) * r * j +
          (2 * k + 1) * s * j + 2 * r * s)) (k2_N k s (2 * r)) := by
  have ha : (1 : ℤ) ≤ (k + 1) * (2 * k + 1) := by nlinarith
  have h1 := (k2_summable_theta (K := K) ((k + 1) * (2 * k + 1))
    (2 * (k + 1) * r - (2 * k + 1) * s) 0 ha).hasSum
  have h2 := (k2_summable_theta (K := K) ((k + 1) * (2 * k + 1))
    (2 * (k + 1) * r + (2 * k + 1) * s) (2 * r * s) ha).hasSum
  have H := ((Equiv.neg ℤ).hasSum_iff.2 h1).sub h2
  have hN : k2_N (K := K) k s (2 * r) = ∑' n : ℤ, (((fun n : ℤ ↦ (Qt : K⸨X⸩) ^
      ((k + 1) * (2 * k + 1) * n ^ 2 + (2 * (k + 1) * r - (2 * k + 1) * s) * n + 0)) ∘
        Equiv.neg ℤ) n - (Qt : K⸨X⸩) ^ ((k + 1) * (2 * k + 1) * n ^ 2 +
          (2 * (k + 1) * r + (2 * k + 1) * s) * n + 2 * r * s)) := by
    rw [k2_N]
    refine tsum_congr fun n ↦ ?_
    simp only [Function.comp_apply, Equiv.neg_apply]
    congr 2 <;> ring
  rw [hN, H.tsum_eq]
  convert h1.sub h2 using 1
  funext j
  congr 2 <;> ring

/-- `X_L(r, s) = 0` unless `L ≡ r − s mod 2`. -/
lemma k2_Xq_parity (k L : ℕ) (r s : ℤ) (h : ¬ (2 : ℤ) ∣ L + r - s) :
    Xq (K := K) k L r s = 0 := by
  refine sum_eq_zero fun j _ ↦ ?_
  rw [xT, gbq_eq_zero_of_not_dvd _ _ _ fun h' ↦ h ?_, gbq_eq_zero_of_not_dvd _ _ _ fun h' ↦ h ?_]
  · ring
  · have : (L : ℤ) + r - s = (L + (-s - r - 2 * (k + 1) * j)) + 2 * (r + (k + 1) * j) := by ring
    rw [this]; exact dvd_add h' (dvd_mul_right _ _)
  · have : (L : ℤ) + r - s = (L + (s - r - 2 * (k + 1) * j)) + 2 * (r - s + (k + 1) * j) := by
      ring
    rw [this]; exact dvd_add h' (dvd_mul_right _ _)

/-- **Lemma P117** (v143), for every `k ≥ 1` and all integers `r, s`:
`Σ_{L≥0, L≡r−s mod 2} Q^{L²/4}·X^{(k)}_L(r, s)/(Q)_L = Q^{(r−s)²/4}·N^{(k)}(s, 2r)/(Q)∞`, in the
form `Σ_L Q^{(L²−(r−s)²)/4}·X_L(r, s)/(Q)_L = N^{(k)}(s, 2r)/(Q)∞` (both sides divided by
`Q^{(r−s)²/4}`), together with `X_L(r, s) = 0` for `L ≢ r − s mod 2` (so the sum over all `L` is
the sum of the statement).

Scope: in `K((s))`, `Q = s²` (`Qt`), over any field `K`; `X_L(r, s)` is `Xq k L r s`,
`N^{(k)}(ρ, σ)` is `k2_N k ρ σ` (a `tsum` over `ℤ`), sums in the `X`-adic topology. The Durfee
rectangle identity is proved (`cauchyQ`, Cauchy's summation), so the statement has no hypotheses.
The case `1 ≤ r, s ≤ k` in the signed form used for Theorem 141 (c) is `V152.lemmaP117`.

[formalises: v143 Lemma P117] -/
theorem lemmaP117_all (k : ℕ) (hk : 1 ≤ k) (r s : ℤ) :
    HasSum (fun L : ℕ ↦ (Qt : K⸨X⸩) ^ (((L : ℤ) ^ 2 - (r - s) ^ 2) / 4) * Xq k L r s /
      ((Qt; Qt)_L)) (k2_N k s (2 * r) / ((Qt; Qt)_∞)) ∧
    ∀ L : ℕ, ¬ (2 : ℤ) ∣ L + r - s → Xq (K := K) k L r s = 0 := by
  refine ⟨?_, fun L h ↦ k2_Xq_parity k L r s h⟩
  have hS := k2_summable_dG (K := K) k hk r s
  have hrow := hS.hasSum.prod_fiberwise (k2_hasSum_row k r s)
  have hcol := ((Equiv.prodComm ℤ ℕ).hasSum_iff.2 hS.hasSum).prod_fiberwise
    (fun j ↦ k2_hasSum_col (K := K) k r s j)
  have hN := (k2_hasSum_N (K := K) k r s).mul_right ((((Qt : K⸨X⸩); Qt)_∞)⁻¹)
  have htot := hcol.unique hN
  simp only [div_eq_mul_inv]
  convert hrow using 1
  · funext L; ring
  · rw [← htot]

end MockTheta.K2P117
