module

public import MockTheta.LemmaP130
import Mathlib.Tactic
import RogersRamanujan.NumberTheory.QTheory.BinomialTheorem
import RogersRamanujan.Topology.Algebra.InfiniteSum.Nonarchimedean
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# Theorem 213 (v201): Theorem 103 of v96 by power series alone

The negative cone sums of the first family at `k = 1` are the double sums:
`y_κ = −Q^κ·A′_{−κ}` for every `κ ≥ 0` (`y_κ` is `yt κ`), so `P₁ = −½A′₀`, `P₃ = −½A′₋₁`.

The proof of v201 §4: `y_κ` and `a_κ = −Q^κA′_{−κ}` satisfy the same three-term recurrence
(`theorem144_γ`, Lemma P207 (ii) of v195), so `δ_κ = Q^{−κ}(y_κ − a_κ)` is a combination
`δ₀h_κ + δ₁g_κ` of the Schur polynomials; the size of both sequences at large `κ` gives
`H·δ₀ + G·δ₁ = 0`, the two vanishing sums of Lemma P217 give `h*·δ₀ + g*·δ₁ = 0`, and the
determinant `H·g* − G·h*` has constant term `−1`.

This file: the double sums `A′_j` (v195) and Lemma P207 (i), (ii).
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.ZS

variable {K : Type*} [Field K]

/-! ## The double sums `A′_j` (v195) -/

/-- The oriented window sum `Ω′(M) = Σ_{a=1}^{M} Q^{a(M+1−a)}` of v195 Lemma P207 (`Q = s²`): for
`M = n ≥ 0` the terms `a = 1, …, n`; for `M = −r < 0` the oriented sum `−Σ_{a=1−r}^{0}`, written
with `b = −a`. -/
noncomputable def Ωp : ℤ → K⟦X⟧
  | (n : ℕ) => ∑ a ∈ range n, (X : K⟦X⟧) ^ (2 * ((a + 1) * (n - a)))
  | Int.negSucc r => -∑ b ∈ range (r + 1), (X : K⟦X⟧) ^ (2 * (b * (r - b)))

/-- `Ω′(n) = Qⁿγ_n` (the proof of Lemma P217 (b) of v201, `a = b + 1`). -/
lemma Ωp_nat (n : ℕ) : (Ωp n : K⟦X⟧) = X ^ (2 * n) * γ n := by
  change ∑ a ∈ range n, (X : K⟦X⟧) ^ (2 * ((a + 1) * (n - a))) = _
  rw [γ, mul_sum]
  refine sum_congr rfl fun a ha ↦ ?_
  have := mem_range.mp ha
  rw [← pow_add]
  congr 1
  obtain ⟨d, rfl⟩ : ∃ d, n = a + 1 + d := ⟨n - a - 1, by omega⟩
  rw [show a + 1 + d - a = d + 1 by omega, show a + 1 + d - 1 - a = d by omega]
  ring

/-- `Ω′(−r) = −γ_r` for `r ≥ 1` (the proof of Lemma P217 (b) of v201, `a = −b`). -/
lemma Ωp_negSucc (r : ℕ) : (Ωp (Int.negSucc r) : K⟦X⟧) = -γ (r + 1) := by
  change -∑ b ∈ range (r + 1), (X : K⟦X⟧) ^ (2 * (b * (r - b))) = _
  rw [γ]
  congr 1

lemma Ωp_neg (r : ℕ) (hr : 1 ≤ r) : (Ωp (-(r : ℤ)) : K⟦X⟧) = -γ r := by
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
  rw [show -((t + 1 : ℕ) : ℤ) = Int.negSucc t by push_cast; omega, Ωp_negSucc]

/-- **Lemma P207 (i)** (v195), multiplied by `Q^κ` so that no negative power of `Q` occurs:
`Q^κ·Ω′(N − κ) = Q^N·(Ω′(N − κ − 2) + 2)` for all `N, κ ≥ 0`, that is
`Ω′(M + 1) = Q^{M+1}·(Ω′(M − 1) + 2)` at `M = N − κ − 1`. -/
lemma Ωp_rec (N κ : ℕ) : (X : K⟦X⟧) ^ (2 * κ) * Ωp ((N : ℤ) - κ) =
    X ^ (2 * N) * (Ωp ((N : ℤ) - κ - 2) + 2) := by
  obtain ⟨γ1, γ2, γr⟩ := lemmaP124_i (K := K)
  rcases le_or_gt κ N with h | h
  · -- `N − κ = r ≥ 0`
    obtain ⟨r, rfl⟩ : ∃ r, N = κ + r := ⟨N - κ, by omega⟩
    rw [show ((κ + r : ℕ) : ℤ) - κ - 2 = (r : ℤ) - 2 by push_cast; ring,
      show ((κ + r : ℕ) : ℤ) - κ = (r : ℕ) by push_cast; ring, Ωp_nat]
    rcases r with _ | _ | r
    · rw [show ((0 : ℕ) : ℤ) - 2 = -((2 : ℕ) : ℤ) by norm_num, Ωp_neg 2 (by norm_num), γ2]
      simp [γ]
    · rw [show ((0 + 1 : ℕ) : ℤ) - 2 = -((1 : ℕ) : ℤ) by norm_num, Ωp_neg 1 le_rfl, γ1]
      ring
    · rw [show ((r + 1 + 1 : ℕ) : ℤ) - 2 = (r : ℕ) by push_cast; ring, Ωp_nat,
        show r + 1 + 1 = r + 2 by ring, γr r]
      ring
  · -- `N − κ = −t < 0`
    obtain ⟨t, rfl⟩ : ∃ t, κ = N + t + 1 := ⟨κ - N - 1, by omega⟩
    rw [show (N : ℤ) - ((N + t + 1 : ℕ) : ℤ) - 2 = -((t + 3 : ℕ) : ℤ) by push_cast; ring,
      show (N : ℤ) - ((N + t + 1 : ℕ) : ℤ) = -((t + 1 : ℕ) : ℤ) by push_cast; ring,
      Ωp_neg _ (by omega), Ωp_neg _ (by omega), show t + 3 = (t + 1) + 2 by ring, γr]
    ring

/-- `Q^{2·(M)₊} ∣ Ω′(M)`. -/
lemma X_pow_dvd_Ωp (M : ℤ) : (X : K⟦X⟧) ^ (2 * M.toNat) ∣ Ωp M := by
  rcases M with n | r
  · rw [Int.ofNat_eq_natCast, Int.toNat_natCast, Ωp_nat]; exact dvd_mul_right _ _
  · simp

/-- `(Q)∞` in `K[[s]]`. -/
noncomputable def PQ : K⟦X⟧ := ((X ^ 2 : K⟦X⟧); X ^ 2)_∞

lemma summable_Ap (j : ℤ) : Summable (fun N : ℕ ↦ (Pinv N * Ωp ((N : ℤ) + j) : K⟦X⟧)) := by
  refine summable_of_dvd' (n := fun N : ℕ ↦ 2 * ((N : ℤ) + j).toNat) ?_ fun N ↦
    Dvd.dvd.mul_left (X_pow_dvd_Ωp _) _
  refine Filter.tendsto_atTop.2 fun b ↦ Filter.eventually_cofinite.2 ?_
  refine (Set.finite_Iic (b + j.natAbs)).subset fun N hN ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le, Set.mem_Iic] at hN ⊢
  omega

/-- The double sums of v195: `A′_j = Σ_{N≥0} (Q^{N+1})∞·Ω′(N + j)`, written with
`(Q^{N+1})∞ = (Q)∞/(Q)_N`. So `A′₀ = (Q)∞·Σ_{a,b≥1} Q^{ab}/(Q)_{a+b−1}`. -/
noncomputable def Ap (j : ℤ) : K⟦X⟧ := PQ * ∑' N : ℕ, Pinv N * Ωp ((N : ℤ) + j)

lemma hasSum_Ap (j : ℤ) : HasSum (fun N : ℕ ↦ (Pinv N * Ωp ((N : ℤ) + j) : K⟦X⟧))
    (∑' N : ℕ, Pinv N * Ωp ((N : ℤ) + j)) := (summable_Ap j).hasSum

lemma bInv_poch_X (n : ℕ) : bInv ((X ^ 2 : K⟦X⟧); X ^ 2)_n = Pinv n :=
  bInv_eq_of_mul_eq_one (poch_mul_Pinv n)

/-- Euler: `Σ_N Q^N/(Q)_N = 1/(Q)∞`. -/
lemma hasSum_Pinv_pow : HasSum (fun N : ℕ ↦ (Pinv N * X ^ (2 * N) : K⟦X⟧)) (bInv PQ) := by
  have h := hasSum_bInv_qPochhammerInf (R := K⟦X⟧) (X ^ 2) (X ^ 2)
  simp_rw [bInv_poch_X, ← pow_mul] at h
  exact h

lemma PQ_mul_bInv : (PQ : K⟦X⟧) * bInv PQ = 1 :=
  (isUnit_qPochhammerInf (R := K⟦X⟧)).mul_bInv_cancel

/-- **Lemma P207 (ii)** (v195) at `j = −κ − 1`, the form the proof of Theorem 213 uses:
`A′_{−κ−2} = A′_{−κ−1} + Q^κ·A′_{−κ} − 2` for every `κ ≥ 0`. By summation by parts and Euler's
`Σ_N Q^N/(Q)_N = 1/(Q)∞`, as in v195 (Lemma P203 there).

Scope: in `K[[s]]` (`K` any field), `Q = s²`; the relation `A′_{j+1} = Q^{j+1}(A′_{j−1} − A′_j + 2)`
for `j ≤ −1`, multiplied by `Q^{−j−1}` (for `j ≥ 0` it is not stated).

[formalises: v195 Lemma P207 (ii, j ≤ −1)] -/
theorem lemmaP207_ii (κ : ℕ) : (Ap (-(κ : ℤ) - 2) : K⟦X⟧) =
    Ap (-(κ : ℤ) - 1) + X ^ (2 * κ) * Ap (-(κ : ℤ)) - 2 := by
  set Y : ℕ → K⟦X⟧ := fun N ↦ Ωp ((N : ℤ) + (-(κ : ℤ) - 2)) with hY
  -- `Q^κ·Ω′(N − κ) = Q^N·(Y_N + 2)`
  have hrec : ∀ N : ℕ, (X : K⟦X⟧) ^ (2 * κ) * (Pinv N * Ωp ((N : ℤ) + -(κ : ℤ))) =
      Pinv N * Y N - (if N = 0 then 0 else Pinv (N - 1) * Y N) + 2 * (Pinv N * X ^ (2 * N)) := by
    intro N
    have h := Ωp_rec (K := K) N κ
    rw [show (N : ℤ) + -(κ : ℤ) = (N : ℤ) - κ by ring, hY]
    simp only
    rw [show (N : ℤ) + (-(κ : ℤ) - 2) = (N : ℤ) - κ - 2 by ring]
    rcases N with _ | N
    · simp only [ite_true, Pinv, qPochhammer_zero, inv_one, one_mul] at h ⊢
      simp only [mul_zero, pow_zero] at h ⊢
      linear_combination h
    · have hP := Pinv_succ (K := K) N
      simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [mul_left_comm, h, ← hP]
      ring
  -- the shifted sum
  have hS2 : HasSum (fun N : ℕ ↦ if N = 0 then (0 : K⟦X⟧) else Pinv (N - 1) * Y N)
      (∑' N : ℕ, Pinv N * Ωp ((N : ℤ) + (-(κ : ℤ) - 1))) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, range_one, sum_singleton,
      ite_true, sub_zero, hY]
    convert hasSum_Ap (K := K) (-(κ : ℤ) - 1) using 2 with N
    congr 2; push_cast; ring
  have H2a := (hasSum_Ap (K := K) (-(κ : ℤ) - 2)).sub hS2
  have H2b := (hasSum_Pinv_pow (K := K)).mul_left (2 : K⟦X⟧)
  have H2 := H2a.add H2b
  have H1 := (hasSum_Ap (K := K) (-(κ : ℤ))).mul_left (X ^ (2 * κ))
  have H2' : HasSum (fun N : ℕ ↦ (X : K⟦X⟧) ^ (2 * κ) * (Pinv N * Ωp ((N : ℤ) + -(κ : ℤ))))
      ((∑' N : ℕ, Pinv N * Ωp ((N : ℤ) + (-(κ : ℤ) - 2))) -
        (∑' N : ℕ, Pinv N * Ωp ((N : ℤ) + (-(κ : ℤ) - 1))) + 2 * bInv PQ) := by
    rw [funext hrec]
    exact H2
  have e := H1.unique H2'
  have := congrArg (fun t ↦ (PQ : K⟦X⟧) * t) e
  rw [Ap, Ap, Ap]
  linear_combination -this - 2 * PQ_mul_bInv (K := K)

/-! ## The Schur polynomials and their limits -/

/-- The sequence with `x_{κ+2} = x_{κ+1} + Q^κ·x_κ` and starting values `x₀, x₁`: `h_κ = sch 1 0 κ`,
`g_κ = sch 0 1 κ` (v195 §5, v201). -/
noncomputable def sch (x₀ x₁ : K⟦X⟧) : ℕ → K⟦X⟧
  | 0 => x₀
  | 1 => x₁
  | κ + 2 => sch x₀ x₁ (κ + 1) + X ^ (2 * κ) * sch x₀ x₁ κ

/-- The limit `x₁ + Σ_κ Q^κ·x_κ` of `x_κ`: `H = schL 1 0`, `G = schL 0 1`. -/
noncomputable def schL (x₀ x₁ : K⟦X⟧) : K⟦X⟧ := x₁ + ∑' κ : ℕ, X ^ (2 * κ) * sch x₀ x₁ κ

lemma summable_sch (x₀ x₁ : K⟦X⟧) (c : ℕ → K⟦X⟧) :
    Summable (fun κ : ℕ ↦ (X : K⟦X⟧) ^ (2 * κ) * sch x₀ x₁ κ * c κ) :=
  summable_of_dvd fun κ ↦ Dvd.dvd.mul_right (Dvd.dvd.mul_right
    (pow_dvd_pow _ (by omega)) _) _

lemma sch_succ_eq (x₀ x₁ : K⟦X⟧) (κ : ℕ) :
    sch x₀ x₁ (κ + 1) = x₁ + ∑ i ∈ range κ, X ^ (2 * i) * sch x₀ x₁ i := by
  induction κ with
  | zero => simp [sch]
  | succ κ ih => rw [sch, ih, sum_range_succ]; ring

/-- `schL x₀ x₁ − x_{κ+1}` is divisible by `Q^κ`. -/
lemma schL_sub_dvd (x₀ x₁ : K⟦X⟧) (κ : ℕ) :
    (X : K⟦X⟧) ^ (2 * κ) ∣ schL x₀ x₁ - sch x₀ x₁ (κ + 1) := by
  have hs := (summable_sch x₀ x₁ (fun _ ↦ 1)).hasSum
  simp only [mul_one] at hs
  rw [schL, sch_succ_eq, ← (hs.summable.sum_add_tsum_nat_add κ), add_sub_add_left_eq_sub,
    add_sub_cancel_left]
  have hS : Summable (fun i : ℕ ↦ (X : K⟦X⟧) ^ (2 * i) * sch x₀ x₁ (i + κ)) :=
    summable_of_dvd fun i ↦ Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
  refine ⟨∑' i : ℕ, X ^ (2 * i) * sch x₀ x₁ (i + κ), ?_⟩
  rw [← hS.tsum_mul_left]
  congr 1; funext i; ring

lemma sch_lin (a b : K⟦X⟧) (κ : ℕ) : sch a b κ = a * sch 1 0 κ + b * sch 0 1 κ := by
  induction κ using Nat.strong_induction_on with
  | _ κ ih =>
    rcases κ with _ | _ | κ
    · simp [sch]
    · simp [sch]
    · rw [sch, sch, sch, ih (κ + 1) (by omega), ih κ (by omega)]; ring

lemma schL_lin (a b : K⟦X⟧) : schL a b = a * schL 1 0 + b * schL 0 1 := by
  have h1 := (summable_sch (1 : K⟦X⟧) 0 (fun _ ↦ 1)).hasSum
  have h2 := (summable_sch (0 : K⟦X⟧) 1 (fun _ ↦ 1)).hasSum
  simp only [mul_one] at h1 h2
  have h := (h1.mul_left a).add (h2.mul_left b)
  rw [schL, schL, schL, (show (fun κ : ℕ ↦ (X : K⟦X⟧) ^ (2 * κ) * sch a b κ) =
    fun κ ↦ a * (X ^ (2 * κ) * sch 1 0 κ) + b * (X ^ (2 * κ) * sch 0 1 κ) from funext fun κ ↦ by
      rw [sch_lin]; ring), h.tsum_eq]
  ring

/-- Constant terms: `H, G ≡ 1 mod Q`. -/
lemma schL_dvd (x₀ x₁ : K⟦X⟧) : (X : K⟦X⟧) ^ 2 ∣ schL x₀ x₁ - (x₁ + x₀) := by
  have := schL_sub_dvd x₀ x₁ 1
  simpa [sch] using this

/-- The weighted sums `Σ_κ Q^κ·x_κ/(Q)_κ` (`h*`, `g*` of v201). -/
noncomputable def schS (x₀ x₁ : K⟦X⟧) : K⟦X⟧ := ∑' κ : ℕ, X ^ (2 * κ) * sch x₀ x₁ κ * Pinv κ

lemma schS_dvd (x₀ x₁ : K⟦X⟧) : (X : K⟦X⟧) ^ 2 ∣ schS x₀ x₁ - x₀ := by
  have hs := (summable_sch x₀ x₁ Pinv)
  rw [schS, ← hs.sum_add_tsum_nat_add 1]
  have P0 : (Pinv 0 : K⟦X⟧) = 1 := by simp [Pinv]
  simp only [range_one, sum_singleton, mul_zero, pow_zero, one_mul, sch, P0, mul_one,
    add_sub_cancel_left]
  have hS : Summable (fun i : ℕ ↦ (X : K⟦X⟧) ^ (2 * i) * (sch x₀ x₁ (i + 1) * Pinv (i + 1))) :=
    summable_of_dvd fun i ↦ Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
  refine ⟨∑' i : ℕ, X ^ (2 * i) * (sch x₀ x₁ (i + 1) * Pinv (i + 1)), ?_⟩
  rw [← hS.tsum_mul_left]
  congr 1; funext i; ring

/-! ## Theorem 213, given the sizes and the vanishing sums -/

lemma eq_zero_of_X_pow_dvd {f : K⟦X⟧} (h : ∀ n, (X : K⟦X⟧) ^ n ∣ f) : f = 0 := by
  ext n
  simpa using (PowerSeries.X_pow_dvd_iff.mp (h (n + 1))) n (by omega)

/-- `a_κ = −Q^κ·A′_{−κ}`. -/
noncomputable def aK (κ : ℕ) : K⟦X⟧ := -(X ^ (2 * κ) * Ap (-(κ : ℤ)))

/-- `a_κ` satisfies the recurrence of `y_κ` (`theorem144_γ`): Lemma P207 (ii). -/
lemma aK_rec (κ : ℕ) : (aK (κ + 2) : K⟦X⟧) =
    X ^ (2 * (κ + 2)) * (aK κ + 2) + X ^ 2 * aK (κ + 1) := by
  have h := lemmaP207_ii (K := K) κ
  rw [aK, aK, aK, show -((κ + 2 : ℕ) : ℤ) = -(κ : ℤ) - 2 by push_cast; ring,
    show -((κ + 1 : ℕ) : ℤ) = -(κ : ℤ) - 1 by push_cast; ring, h]
  ring

/-- `𝔇 = Σ_{n≥1} Qⁿ/(1 − Qⁿ) = Σ_{b,c≥1} Q^{bc}`. -/
noncomputable def frakD : K⟦X⟧ := ∑' p : ℕ × ℕ, X ^ (2 * ((p.1 + 1) * (p.2 + 1)))

/-- **Theorem 213** (v201), with the sizes of Theorem 212 and Lemma P207 (iii) and the vanishing
sums of Lemma P217 as hypotheses: `y_κ = −Q^κ·A′_{−κ}` for every `κ ≥ 0`. -/
theorem theorem213_of (h2 : (2 : K) ≠ 0)
    (T212 : ∀ κ : ℕ, 1 ≤ κ → ∃ c : K⟦X⟧,
      (yt κ : K⟦X⟧) = X ^ (2 * κ) * (2 * (κ : K⟦X⟧) - 1 - 2 * frakD + X ^ (2 * (κ - 1)) * c))
    (P207iii : ∀ κ : ℕ, 1 ≤ κ → ∃ c : K⟦X⟧,
      -(Ap (-(κ : ℤ)) : K⟦X⟧) = 2 * (κ : K⟦X⟧) - 1 - 2 * frakD + X ^ (2 * (κ - 1)) * c)
    (P217a : HasSum (fun κ : ℕ ↦ (yt κ * Pinv κ : K⟦X⟧)) 0)
    (P217b : HasSum (fun κ : ℕ ↦ (X ^ (2 * κ) * Ap (-(κ : ℤ)) * Pinv κ : K⟦X⟧)) 0)
    (κ : ℕ) : (yt κ : K⟦X⟧) = -(X ^ (2 * κ) * Ap (-(κ : ℤ))) := by
  -- the differences `d_κ = y_κ − a_κ` and their recurrence
  set d : ℕ → K⟦X⟧ := fun κ ↦ yt κ - aK κ with hd
  have drec : ∀ κ, d (κ + 2) = X ^ (2 * (κ + 2)) * d κ + X ^ 2 * d (κ + 1) := fun κ ↦ by
    simp only [hd, theorem144_γ, aK_rec]; ring
  have hX : ∀ n, (X : K⟦X⟧) ^ n ≠ 0 := fun n ↦ pow_ne_zero _ X_ne_zero
  -- `Q^κ ∣ d_κ`
  have ddvd : ∀ κ, (X : K⟦X⟧) ^ (2 * κ) ∣ d κ ∧ (X : K⟦X⟧) ^ (2 * (κ + 1)) ∣ d (κ + 1) := by
    intro κ
    induction κ with
    | zero =>
      refine ⟨by simp, ?_⟩
      simp only [hd, (lemmaP130_β h2).2, aK]
      exact ⟨2 * Nminus 1 1 + Ap (-((0 + 1 : ℕ) : ℤ)), by ring⟩
    | succ κ ih =>
      refine ⟨ih.2, ?_⟩
      rw [drec]
      obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := ih
      exact ⟨X ^ (2 * κ) * u + v, by rw [hu, hv]; ring⟩
  choose δ hδ using fun κ ↦ (ddvd κ).1
  have δrec : ∀ κ, δ (κ + 2) = δ (κ + 1) + X ^ (2 * κ) * δ κ := fun κ ↦ by
    have h := drec κ
    rw [hδ, hδ, hδ] at h
    refine mul_left_cancel₀ (hX (2 * (κ + 2))) ?_
    linear_combination h
  have δsch : ∀ κ, δ κ = sch (δ 0) (δ 1) κ := by
    intro κ
    induction κ using Nat.strong_induction_on with
    | _ κ ih =>
      rcases κ with _ | _ | κ
      · rfl
      · rfl
      · rw [δrec, sch, ih (κ + 1) (by omega), ih κ (by omega)]
  -- the first condition: `H·δ₀ + G·δ₁ = 0`
  have δsmall : ∀ κ, 1 ≤ κ → (X : K⟦X⟧) ^ (2 * (κ - 1)) ∣ δ κ := by
    intro κ hκ
    obtain ⟨c, hc⟩ := T212 κ hκ
    obtain ⟨c', hc'⟩ := P207iii κ hκ
    refine ⟨c - c', mul_left_cancel₀ (hX (2 * κ)) ?_⟩
    rw [← hδ, hd]
    simp only [aK]
    rw [hc]
    linear_combination (-(X : K⟦X⟧) ^ (2 * κ)) * hc'
  have C1 : δ 0 * schL 1 0 + δ 1 * schL 0 1 = 0 := by
    rw [← schL_lin]
    refine eq_zero_of_X_pow_dvd fun n ↦ ?_
    have a := schL_sub_dvd (δ 0) (δ 1) n
    have b := δsmall (n + 1) (by omega)
    rw [← δsch, show n + 1 - 1 = n by omega] at *
    have := dvd_add a b
    rw [sub_add_cancel] at this
    exact (pow_dvd_pow _ (by omega)).trans this
  -- the second condition: `h*·δ₀ + g*·δ₁ = 0`
  have C2 : δ 0 * schS 1 0 + δ 1 * schS 0 1 = 0 := by
    have h := P217a.add P217b
    rw [add_zero] at h
    have e : (fun κ : ℕ ↦ (yt κ * Pinv κ : K⟦X⟧) + X ^ (2 * κ) * Ap (-(κ : ℤ)) * Pinv κ) =
        fun κ ↦ δ 0 * (X ^ (2 * κ) * sch 1 0 κ * Pinv κ) +
          δ 1 * (X ^ (2 * κ) * sch 0 1 κ * Pinv κ) := funext fun κ ↦ by
      have := hδ κ
      simp only [hd, aK] at this
      rw [show (yt κ : K⟦X⟧) = X ^ (2 * κ) * δ κ - X ^ (2 * κ) * Ap (-(κ : ℤ)) by
        linear_combination this, δsch, sch_lin]
      ring
    rw [e] at h
    have h' := ((summable_sch (1 : K⟦X⟧) 0 Pinv).hasSum.mul_left (δ 0)).add
      ((summable_sch (0 : K⟦X⟧) 1 Pinv).hasSum.mul_left (δ 1))
    rw [schS, schS]
    exact h'.unique h
  -- the determinant `H·g* − G·h*` is `−1 mod Q`
  have hdet : schL (1 : K⟦X⟧) 0 * schS 0 1 - schL 0 1 * schS 1 0 ≠ 0 := by
    intro h0
    obtain ⟨u, hu⟩ := schL_dvd (1 : K⟦X⟧) 0
    obtain ⟨v, hv⟩ := schL_dvd (0 : K⟦X⟧) 1
    obtain ⟨w, hw⟩ := schS_dvd (1 : K⟦X⟧) 0
    obtain ⟨t, ht⟩ := schS_dvd (0 : K⟦X⟧) 1
    have := congrArg constantCoeff h0
    rw [show schL (1 : K⟦X⟧) 0 = 1 + X ^ 2 * u by linear_combination hu,
      show schL (0 : K⟦X⟧) 1 = 1 + X ^ 2 * v by linear_combination hv,
      show schS (1 : K⟦X⟧) 0 = 1 + X ^ 2 * w by linear_combination hw,
      show schS (0 : K⟦X⟧) 1 = X ^ 2 * t by linear_combination ht] at this
    simp at this
  have δ0 : δ 0 = 0 := by
    have : δ 0 * (schL (1 : K⟦X⟧) 0 * schS 0 1 - schL 0 1 * schS 1 0) = 0 := by
      linear_combination schS 0 1 * C1 - schL 0 1 * C2
    exact (mul_eq_zero.mp this).resolve_right hdet
  have δ1 : δ 1 = 0 := by
    have : δ 1 * (schL (1 : K⟦X⟧) 0 * schS 0 1 - schL 0 1 * schS 1 0) = 0 := by
      linear_combination schL 1 0 * C2 - schS 1 0 * C1
    exact (mul_eq_zero.mp this).resolve_right hdet
  have := hδ κ
  rw [δsch, δ0, δ1, sch_lin] at this
  simp only [hd, aK, zero_mul, add_zero, mul_zero] at this
  linear_combination this

end MockTheta.ZS
