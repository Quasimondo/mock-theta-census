module

public import MockTheta.N25T269
import Mathlib.Tactic

/-!
# v247 Theorem 269: the coefficient checks for `m ≤ 288`

The two identities `a_φ(m) = n25_cone10φ m`, `a_ψ(m) = n25_cone10ψ m` of v247 Theorem 269
(`MockTheta.N25C110`, `MockTheta.N25T269`) for `m ≤ 288`, by a kernel computation
(`decide +kernel`), extending `n25_hfin269φ`, `n25_hfin269ψ` (`m ≤ 36`). Two changes against the
list model of `MockTheta.N25T269` keep the kernel time low:

* `n35_coneL X T χ`: the cone sum with one pass over `1 ≤ x ≤ X`; for fixed `x` the points of
  `x² − 10y² = T` are `y = ±s`, `s = √((x² − T)/10)` (`n35_g`, with `Nat.sqrt`);
  `n35_inner`: this is the inner sum over `y` of the box sum `n25_hcone10L`;
  `n35_coneL_eq`: it is the cone sum over `n25_cone10Set T` if `10T ≤ (X + 1)²`;
* `n35_smul`: the product of coefficient lists that skips the zero coefficients of the first
  factor (`θ₄` is supported on the squares), `n35_hPS_smul`;
* `n35_evens l`: the entries `l[0], l[2], l[4], …` (`n35_evens_getD`).

`n35_hcheckφ`, `n35_hcheckψ`: the `2 × 289` coefficient checks; `n35_hfin288φ`, `n35_hfin288ψ`:
the two identities for `m ≤ 288`.
-/

@[expose] public section

open Finset PowerSeries MockTheta.N25

namespace MockTheta.N35

/-! ## Even-indexed entries and sparse products -/

/-- The entries `l[0], l[2], l[4], …` of a list. -/
def n35_evens : List ℤ → List ℤ
  | a :: _ :: l => a :: n35_evens l
  | l => l.take 1

theorem n35_evens_getD : ∀ (l : List ℤ) (k : ℕ), (n35_evens l).getD k 0 = l.getD (2 * k) 0
  | [], k => by simp [n35_evens]
  | [a], 0 => by simp [n35_evens]
  | [a], k + 1 => by simp [n35_evens]
  | a :: b :: l, 0 => by simp [n35_evens]
  | a :: b :: l, k + 1 => by
    rw [n35_evens, List.getD_cons_succ, n35_evens_getD l k,
      show 2 * (k + 1) = 2 * k + 1 + 1 by ring, List.getD_cons_succ, List.getD_cons_succ]

/-- The product of two coefficient lists, skipping the zero entries of the first one. -/
def n35_smul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: l, l' =>
    if a = 0 then 0 :: n35_smul l l' else n25_hadd (l'.map (a * ·)) (0 :: n35_smul l l')

theorem n35_hPS_smul (l l' : List ℤ) : n25_hPS (n35_smul l l') = n25_hPS l * n25_hPS l' := by
  induction l with
  | nil => simp [n35_smul, n25_hPS_nil]
  | cons a l ih =>
    rw [n35_smul]
    split_ifs with ha
    · rw [n25_hPS_cons 0, n25_hPS_cons a, ih, ha, map_zero]
      ring
    · rw [n25_hPS_hadd, n25_hPS_map, n25_hPS_cons 0, n25_hPS_cons a, ih, map_zero]
      ring

/-! ## The cone sums with one pass over `x` -/

/-- The candidate `s = √((x² − T)/10)` for `|y|`. -/
def n35_s (T x : ℤ) : ℤ := (Nat.sqrt ((x * x - T) / 10).toNat : ℤ)

/-- The contribution `(−1)^s c` of `y = ±s` (once if `s = 0`), if `x² − 10s² = T`, `10s < 3x`. -/
def n35_gs (s T c x : ℤ) : ℤ :=
  if 10 * s * s = x * x - T ∧ 10 * s < 3 * x then
    (if s = 0 then 1 else 2) * (-1) ^ s.natAbs * c
  else 0

/-- The contribution of the column `x` to the cone sum, with `c = χ(x)`. -/
def n35_g (T c x : ℤ) : ℤ := if c = 0 then 0 else n35_gs (n35_s T x) T c x

/-- The cone sum `Σ (−1)^y χ(x)` over `x² − 10y² = T`, `|10y| < 3x`, `1 ≤ x ≤ X`. -/
def n35_coneL (X : ℕ) (T : ℤ) (χ : ℤ → ℤ) : ℤ :=
  ((List.range X).map fun i : ℕ ↦ n35_g T (χ (1 + (i : ℤ))) (1 + (i : ℤ))).sum

/-- The column `x` of the box sum `n25_hcone10L` is `n35_g`. -/
theorem n35_inner (T c x : ℤ) (Y : ℕ) (hx : 0 < x) (hY : 3 * x ≤ 10 * Y + 10) :
    ((List.range (2 * Y + 1)).map fun j : ℕ ↦
      if x ^ 2 - 10 * (-(Y : ℤ) + j) ^ 2 = T ∧ |10 * (-(Y : ℤ) + j)| < 3 * x then
        (-1) ^ (-(Y : ℤ) + j).natAbs * c
      else 0).sum = n35_g T c x := by
  refine (n25_hsum_Icc (-(Y : ℤ)) (2 * Y + 1) fun y ↦
    if x ^ 2 - 10 * y ^ 2 = T ∧ |10 * y| < 3 * x then (-1) ^ y.natAbs * c else 0).symm.trans ?_
  unfold n35_g n35_gs
  by_cases hc : c = 0
  · simp [hc]
  rw [ite_eq_right hc]
  by_cases hsol : ∃ y, x ^ 2 - 10 * y ^ 2 = T
  · obtain ⟨y0, hy0⟩ := hsol
    have hs : n35_s T x = |y0| := by
      have h1 : (x * x - T) / 10 = ((y0.natAbs ^ 2 : ℕ) : ℤ) := by
        rw [← hy0, show x * x - (x ^ 2 - 10 * y0 ^ 2) = 10 * y0 ^ 2 by ring,
          Int.mul_ediv_cancel_left _ (by norm_num), Nat.cast_pow, Int.natCast_natAbs, sq_abs]
      rw [n35_s, h1, Int.toNat_natCast, Nat.sqrt_eq', Int.natCast_natAbs]
    rw [hs]
    have hg : 10 * |y0| * |y0| = x * x - T := by
      rw [← hy0, mul_assoc, ← sq, sq_abs]
      ring
    have hiff : ∀ y : ℤ, x ^ 2 - 10 * y ^ 2 = T ↔ y = |y0| ∨ y = -|y0| := by
      intro y
      rw [← hy0, ← abs_eq (abs_nonneg y0), ← sq_eq_sq₀ (abs_nonneg y) (abs_nonneg y0), sq_abs,
        sq_abs]
      constructor <;> intro h <;> linarith
    by_cases hcone : 10 * |y0| < 3 * x
    · rw [ite_eq_left ⟨hg, hcone⟩]
      have hmem : |y0| ∈ Icc (-(Y : ℤ)) (-(Y : ℤ) + (2 * Y + 1 : ℕ) - 1) := by
        rw [mem_Icc]; push_cast; constructor <;> linarith [abs_nonneg y0]
      have hmem' : -|y0| ∈ Icc (-(Y : ℤ)) (-(Y : ℤ) + (2 * Y + 1 : ℕ) - 1) := by
        rw [mem_Icc]; push_cast; constructor <;> linarith [abs_nonneg y0]
      have hval : ∀ y : ℤ, y = |y0| ∨ y = -|y0| →
          (-1) ^ y.natAbs * c = (-1) ^ (|y0|).natAbs * c := by
        rintro y (rfl | rfl)
        · rfl
        · rw [Int.natAbs_neg]
      have habs : ∀ y : ℤ, y = |y0| ∨ y = -|y0| → |10 * y| < 3 * x := by
        rintro y (rfl | rfl)
        · rw [abs_mul, abs_abs]; norm_num; exact hcone
        · rw [abs_mul, abs_neg, abs_abs]; norm_num; exact hcone
      split_ifs with h0
      · rw [Finset.sum_eq_single (0 : ℤ)]
        · rw [ite_eq_left ⟨by rw [hiff, h0]; simp, by simp; omega⟩, h0]
          simp
        · intro y _ hy
          rw [ite_eq_right]
          rw [hiff, h0]
          simp [hy]
        · intro h
          exact absurd (h0 ▸ hmem) h
      · have hne : |y0| ≠ -|y0| := by omega
        have hsplit : ∀ y : ℤ, (if x ^ 2 - 10 * y ^ 2 = T ∧ |10 * y| < 3 * x then
            (-1) ^ y.natAbs * c else 0) = (if y = |y0| then (-1) ^ (|y0|).natAbs * c else 0) +
            (if y = -|y0| then (-1) ^ (|y0|).natAbs * c else 0) := by
          intro y
          by_cases h1 : y = |y0|
          · rw [ite_eq_left ⟨(hiff y).2 (Or.inl h1), habs y (Or.inl h1)⟩, hval y (Or.inl h1),
              ite_eq_left h1, ite_eq_right (h1 ▸ hne), add_zero]
          by_cases h2 : y = -|y0|
          · rw [ite_eq_left ⟨(hiff y).2 (Or.inr h2), habs y (Or.inr h2)⟩, hval y (Or.inr h2),
              ite_eq_right h1, ite_eq_left h2, zero_add]
          · rw [ite_eq_right (fun h ↦ by rcases (hiff y).1 h.1 with h | h <;> contradiction),
              ite_eq_right h1, ite_eq_right h2, add_zero]
        rw [Finset.sum_congr rfl fun y _ ↦ hsplit y, Finset.sum_add_distrib,
          Finset.sum_ite_eq' _ _ _, Finset.sum_ite_eq' _ _ _, ite_eq_left hmem, ite_eq_left hmem']
        ring
    · rw [ite_eq_right (fun h ↦ hcone h.2)]
      refine Finset.sum_eq_zero fun y _ ↦ ite_eq_right fun h ↦ hcone ?_
      rcases (hiff y).1 h.1 with rfl | rfl
      · simpa [abs_mul] using h.2
      · simpa [abs_mul] using h.2
  · rw [ite_eq_right]
    · exact Finset.sum_eq_zero fun y _ ↦ ite_eq_right fun h ↦ hsol ⟨y, h.1⟩
    · intro h
      exact hsol ⟨n35_s T x, by linarith [h.1]⟩

/-- `n35_coneL X T χ` is the cone sum over `n25_cone10Set T` if `10T ≤ (X + 1)²`. -/
theorem n35_coneL_eq {X : ℕ} {T : ℤ} (hX : 10 * T ≤ ((X : ℤ) + 1) ^ 2) (χ : ℤ → ℤ) :
    ∑ p ∈ n25_cone10Set T, (-1) ^ p.2.natAbs * χ p.1 = n35_coneL X T χ := by
  rw [n25_hcone10L_eq (Y := X) hX (by omega) χ, n25_hcone10L, n35_coneL]
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  have := List.mem_range.mp hi
  exact n35_inner _ _ _ X (by omega) (by omega)

/-! ## The finite checks -/

/-- The list of the `c(φ₁₀; 2k)`, `k < 289`. -/
def n35_φE : List ℤ := (n35_evens (n25_hphiL 577 33)).take 289

/-- The list of the `c(ψ₁₀; 2k)`, `k < 289`. -/
def n35_ψE : List ℤ := (n35_evens (n25_hpsiL 577 32)).take 289

/-- The kernel computation for `θ₄φ₁₀,even`: the coefficients of `q^m`, `m ≤ 288`. -/
theorem n35_hcheckφ : (n35_smul (n25_hθ4L 289) n35_φE).take 289 =
    ((List.range 289).map fun m : ℕ ↦ n35_coneL 169 (10 * m + 1) n25_fχφ).take 289 := by
  decide +kernel

/-- The kernel computation for `θ₄ψ₁₀,even`: the coefficients of `q^m`, `m ≤ 288`. -/
theorem n35_hcheckψ : (n35_smul (n25_hθ4L 289) n35_ψE).take 289 =
    ((List.range 289).map fun m : ℕ ↦ n35_coneL 169 (10 * m - 1) n25_fχψ).take 289 := by
  decide +kernel

/-- v247 Theorem 269 for `φ₁₀` and `m ≤ 288`. -/
theorem n35_hfin288φ : ∀ m ≤ 288, n25_faφ m = n25_cone10φ m := by
  have h1 : n25_hEqTo 289 (PowerSeries.mk fun k ↦ n25_cφ (2 * k)) (n25_hPS n35_φE) := by
    intro k hk
    rw [coeff_mk, n25_hPS_coeff, n35_φE, n25_hgetD_take _ hk, n35_evens_getD]
    exact n25_hcφ_eq (N := 577) (J := 33) (by norm_num) (by omega)
  have h2 : n25_hEqTo 289 (PowerSeries.mk n25_cone10φ) (n25_hPS
      ((List.range 289).map fun m : ℕ ↦ n35_coneL 169 (10 * m + 1) n25_fχφ)) :=
    n25_hEqTo_mk fun m hm ↦ n35_coneL_eq (by push_cast; omega) _
  have h3 := n25_hEqTo_mul (n25_hθ4L_spec 289) h1
  rw [← n35_hPS_smul] at h3
  intro m hm
  have h4 := n25_hEqTo_check h3 h2 n35_hcheckφ m (by omega)
  rw [coeff_mk, ← n25_hconv_eq] at h4
  exact h4

/-- v247 Theorem 269 for `ψ₁₀` and `m ≤ 288`. -/
theorem n35_hfin288ψ : ∀ m ≤ 288, n25_faψ m = n25_cone10ψ m := by
  have h1 : n25_hEqTo 289 (PowerSeries.mk fun k ↦ n25_cψ (2 * k)) (n25_hPS n35_ψE) := by
    intro k hk
    rw [coeff_mk, n25_hPS_coeff, n35_ψE, n25_hgetD_take _ hk, n35_evens_getD]
    exact n25_hcψ_eq (N := 577) (J := 32) (by norm_num) (by omega)
  have h2 : n25_hEqTo 289 (PowerSeries.mk n25_cone10ψ) (n25_hPS
      ((List.range 289).map fun m : ℕ ↦ n35_coneL 169 (10 * m - 1) n25_fχψ)) :=
    n25_hEqTo_mk fun m hm ↦ n35_coneL_eq (by push_cast; omega) _
  have h3 := n25_hEqTo_mul (n25_hθ4L_spec 289) h1
  rw [← n35_hPS_smul] at h3
  intro m hm
  have h4 := n25_hEqTo_check h3 h2 n35_hcheckψ m (by omega)
  rw [coeff_mk, ← n25_hconv_eq] at h4
  exact h4

end MockTheta.N35
