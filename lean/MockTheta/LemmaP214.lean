module

public import MockTheta.LemmaP215a
import Mathlib.Tactic

/-!
# Lemma P214 (ii), (iii) of v200 by the termwise cancellation

`f(z) = E(z)·L̃(sz)` with `L̃(x) = Σ_n γ̃_n xⁿ`, `γ̃_n = Σ_{b<n} Q^{b(2n−1−b)/2}`. As for Lemma P218
of v201 (`lemmaP218`), `S(i) = 1 − Q^{i+1}S(i+1)` (`Sth_rec`) cancels the two sums of `φ(N)` term
by term, so the expansion of `S` over `j` and the sum `Σ_d Q^dS(d)` of v200 are not needed.
The Laurent coefficients are taken for any coefficient sequence `c` (`FcoG`, `hasSum_ELG`).
(iv), `R = 𝔇(Q) − 𝔇(Q²)`, by the bijection of v200 (`eSyl`).
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.ZS

variable {K : Type*} [Field K]

/-! ## `E(z)·Σ_n c_n sⁿzⁿ` for any coefficients `c_n` -/

/-- `Σ_n c_n sⁿzⁿ`. -/
noncomputable def LszG (c : ℕ → K⟦X⟧) : ZR K := ∑' n : ℕ, ι (c n) * z n * X ^ n

lemma hasSum_LszG (c : ℕ → K⟦X⟧) :
    HasSum (fun n : ℕ ↦ ι (c n) * z n * X ^ n) (LszG c) :=
  (PowerSeries.DiscreteTopology.summable_mul_pow (f := fun n ↦ ι (c n) * z n)).hasSum

/-- `s^{−M}·[z^{−M}](E(z)·Σ c_n sⁿzⁿ) = Σ_n c_n Qⁿ·Eco(M + n)`. -/
noncomputable def ΨG (c : ℕ → K⟦X⟧) (M : ℕ) : K⟦X⟧ := ∑' n : ℕ, c n * X ^ (2 * n) * Eco (M + n)

lemma hasSum_ΨG (c : ℕ → K⟦X⟧) (M : ℕ) :
    HasSum (fun n : ℕ ↦ c n * X ^ (2 * n) * Eco (M + n)) (ΨG c M) :=
  (summable_of_dvd fun n ↦ dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _).hasSum

/-- `s^{−N}·[z^N](E(z)·Σ c_n sⁿzⁿ) = Σ_{n≤N} c_n·Eco(N − n) + Σ_{d≥1} c_{N+d}Q^d·Eco(d)`. -/
noncomputable def ΦG (c : ℕ → K⟦X⟧) (N : ℕ) : K⟦X⟧ := ∑ n ∈ range (N + 1), c n * Eco (N - n) +
  ∑' d : ℕ, c (N + d + 1) * X ^ (2 * (d + 1)) * Eco (d + 1)

lemma hasSum_ΦG_tail (c : ℕ → K⟦X⟧) (N : ℕ) : HasSum (fun d : ℕ ↦
    c (N + d + 1) * X ^ (2 * (d + 1)) * Eco (d + 1))
    (∑' d : ℕ, c (N + d + 1) * X ^ (2 * (d + 1)) * Eco (d + 1)) :=
  (summable_of_dvd fun d ↦ dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _).hasSum

/-- The Laurent coefficients: `s^N·ΦG N` at `z^N` (`N ≥ 0`), `s^M·ΨG M` at `z^{−M}` (`M ≥ 1`). -/
noncomputable def FcoG (c : ℕ → K⟦X⟧) : ℤ → K⟦X⟧
  | (n : ℕ) => X ^ n * ΦG c n
  | Int.negSucc m => X ^ (m + 1) * ΨG c (m + 1)

lemma hasSum_FcoG (c : ℕ → K⟦X⟧) (N : ℤ) : HasSum (fun n : ℕ ↦
    (X : K⟦X⟧) ^ (N - n).natAbs * Eco (N - n).natAbs * (c n * X ^ n)) (FcoG c N) := by
  rcases N with k | m
  · rw [← hasSum_nat_add_iff' (k + 1)]
    have ht := (hasSum_ΦG_tail c k).mul_left ((X : K⟦X⟧) ^ k)
    convert ht using 1
    · funext d
      rw [show ((Int.ofNat k : ℤ) - ((d + (k + 1) : ℕ) : ℤ)).natAbs = d + 1 by
        simp only [Int.ofNat_eq_natCast]; omega,
        show k + d + 1 = d + (k + 1) by ring]
      have : (X : K⟦X⟧) ^ (d + 1) * X ^ (d + (k + 1)) = X ^ k * X ^ (2 * (d + 1)) := by
        rw [← pow_add, ← pow_add]; congr 1; ring
      linear_combination (Eco (d + 1) * c (d + (k + 1))) * this
    · change X ^ k * ΦG c k - _ = _
      rw [ΦG, mul_add, mul_sum]
      have hs : ∑ i ∈ range (k + 1), (X : K⟦X⟧) ^ k * (c i * Eco (k - i)) =
          ∑ i ∈ range (k + 1), X ^ (Int.ofNat k - (i : ℤ)).natAbs *
            Eco (Int.ofNat k - (i : ℤ)).natAbs * (c i * X ^ i) := by
        refine sum_congr rfl fun n hn ↦ ?_
        rw [mem_range] at hn
        rw [show ((Int.ofNat k : ℤ) - (n : ℤ)).natAbs = k - n by
          simp only [Int.ofNat_eq_natCast]; omega]
        have : (X : K⟦X⟧) ^ (k - n) * X ^ n = X ^ k := by rw [← pow_add]; congr 1; omega
        linear_combination (-(Eco (k - n) * c n)) * this
      rw [hs, add_sub_cancel_left]
  · have h := (hasSum_ΨG c (m + 1)).mul_left ((X : K⟦X⟧) ^ (m + 1))
    convert h using 1
    · funext n
      rw [show (Int.negSucc m - (n : ℤ)).natAbs = m + 1 + n by omega]
      have : (X : K⟦X⟧) ^ (m + 1 + n) * X ^ n = X ^ (m + 1) * X ^ (2 * n) := by
        rw [← pow_add, ← pow_add]; congr 1; ring
      linear_combination (Eco (m + 1 + n) * c n) * this
    · rfl

/-- `E(z)·Σ_n c_n sⁿzⁿ = Σ_{N∈ℤ} FcoG c N·z^N`. -/
theorem hasSum_ELG (c : ℕ → K⟦X⟧) :
    HasSum (fun N : ℤ ↦ ι (FcoG c N) * z N) ((E : ZR K) * LszG c) := by
  have h := (hasSum_E_coeff (K := K)).mul_of_nonarchimedean' (hasSum_LszG c)
  rw [← eShift.symm.hasSum_iff] at h
  refine h.prod_fiberwise fun N ↦ ?_
  have hF := ((hasSum_FcoG c N).map ι continuous_ι).mul_right (z N)
  convert hF using 1
  funext n
  simp only [Function.comp_apply, eShift, Equiv.coe_fn_symm_mk, map_mul, map_pow, ι_X]
  have ez : (z (N - n) * z n : ZR K) = z N := by rw [← z_add]; congr 1; ring
  linear_combination (X ^ (N - n).natAbs * ι (Eco (N - n).natAbs) * ι (c n) * X ^ n) * ez

/-! ## The half window `γ̃` and `R = L̃(Q)` -/

/-- `γ̃_n = Σ_{b<n} Q^{b(2n−1−b)/2}`. -/
noncomputable def γt (n : ℕ) : K⟦X⟧ := ∑ b ∈ range n, (X : K⟦X⟧) ^ (b * (2 * n - 1 - b))

lemma γt_zero : (γt 0 : K⟦X⟧) = 0 := by simp [γt]

/-- `γ̃_{n+1} = 1 + Qⁿγ̃_n`. -/
lemma γt_succ (n : ℕ) : (γt (n + 1) : K⟦X⟧) = 1 + X ^ (2 * n) * γt n := by
  rw [γt, sum_range_succ', γt, mul_sum]
  simp only [zero_mul, pow_zero, add_comm (1 : K⟦X⟧)]
  congr 1
  refine sum_congr rfl fun b hb ↦ ?_
  rw [mem_range] at hb
  rw [← pow_add]; congr 1
  obtain ⟨e, rfl⟩ : ∃ e, n = b + 1 + e := ⟨n - b - 1, by omega⟩
  rw [show 2 * (b + 1 + e + 1) - 1 - (b + 1) = b + 2 * e + 2 by omega,
    show 2 * (b + 1 + e) - 1 - b = b + 2 * e + 1 by omega]
  ring

/-- `R = Σ_{i≥1} Q^{i(i+1)/2}/(1 − Qⁱ)`, expanded as `Σ_{i≥1, m≥0} Q^{i(i+1)/2 + im}` over
`(i − 1, m)`. -/
noncomputable def Rv : K⟦X⟧ :=
  ∑' p : ℕ × ℕ, (X : K⟦X⟧) ^ ((p.1 + 1) * (p.1 + 2) + 2 * ((p.1 + 1) * p.2))

/-- `L̃(Q) = Σ_n γ̃_n Qⁿ = R`. -/
lemma hasSum_LtQ : HasSum (fun n : ℕ ↦ (X : K⟦X⟧) ^ (2 * n) * γt n) Rv := by
  have hs : Summable (fun p : ℕ × ℕ ↦
      (X : K⟦X⟧) ^ ((p.1 + 1) * (p.1 + 2) + 2 * ((p.1 + 1) * p.2))) :=
    summable_of_dvd' tendsto_add_cofinite fun p ↦ pow_dvd_pow _ (by nlinarith)
  have h := hasSum_antidiag hs.hasSum
  have e : ∀ n, ∑ p ∈ antidiagonal n,
      (X : K⟦X⟧) ^ ((p.1 + 1) * (p.1 + 2) + 2 * ((p.1 + 1) * p.2)) =
      X ^ (2 * (n + 1)) * γt (n + 1) := fun n ↦ by
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, γt, mul_sum]
    refine sum_congr rfl fun b hb ↦ ?_
    rw [mem_range] at hb
    rw [← pow_add]; congr 1
    obtain ⟨d, rfl⟩ : ∃ d, n = b + d := ⟨n - b, by omega⟩
    rw [show b + d - b = d by omega, show 2 * (b + d + 1) - 1 - b = b + 2 * d + 1 by omega]
    ring
  simp_rw [e] at h
  rw [← hasSum_nat_add_iff' 1]
  simp only [range_one, sum_singleton, γt_zero, mul_zero, sub_zero]
  exact h.congr_fun fun n ↦ rfl

lemma sum_γt (k : ℕ) : ∑ n ∈ range (k + 1), (γt n : K⟦X⟧) =
    (k : K⟦X⟧) + ∑ m ∈ range k, X ^ (2 * m) * γt m := by
  induction k with
  | zero => simp [γt_zero]
  | succ k ih =>
    rw [sum_range_succ, ih, sum_range_succ, γt_succ]; push_cast; ring

lemma X_pow_dvd_LtQ_tail (k : ℕ) :
    (X : K⟦X⟧) ^ (2 * k) ∣ Rv - ∑ m ∈ range k, X ^ (2 * m) * γt m := by
  have h := (hasSum_nat_add_iff' k).mpr (hasSum_LtQ (K := K))
  exact X_pow_dvd_of_hasSum h fun m ↦ dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

/-! ## The sizes of `φ` and `ψ` -/

lemma Ψt_size (M : ℕ) : (X : K⟦X⟧) ^ (2 * (M + 2)) ∣ PQ * PQ * ΨG γt M - Rv := by
  have h := ((hasSum_ΨG (K := K) γt M).mul_left (PQ * PQ)).sub (hasSum_LtQ (K := K))
  refine X_pow_dvd_of_hasSum h fun n ↦ ?_
  rcases n with _ | n
  · simp [γt_zero]
  obtain ⟨v, hv⟩ := Sth_cong (K := K) (M + (n + 1))
  refine ⟨γt (n + 1) * X ^ (2 * (2 * n + 1)) * v, ?_⟩
  have e : (X : K⟦X⟧) ^ (2 * (n + 1)) * X ^ (2 * (M + (n + 1) + 1)) =
      X ^ (2 * (M + 2)) * X ^ (2 * (2 * n + 1)) := by
    rw [← pow_add, ← pow_add]; congr 1; ring
  rw [Sth] at hv
  linear_combination (γt (n + 1) * X ^ (2 * (n + 1))) * hv + (γt (n + 1) * v) * e

lemma Φt_size (k : ℕ) : (X : K⟦X⟧) ^ (2 * (k + 1)) ∣
    PQ * PQ * ΦG γt (k + 1) - (((k + 1 : ℕ) : K⟦X⟧) + Rv) := by
  set T := ∑' d : ℕ, (γt (k + 1 + d + 1) : K⟦X⟧) * X ^ (2 * (d + 1)) * Eco (d + 1) with hT
  set R := ∑ d ∈ range (k + 1), (γt (k + 1 - d) : K⟦X⟧) * X ^ (2 * (d + 1)) * Sth (d + 1)
    with hR
  -- the finite part, with `S(i) = 1 − Q^{i+1}S(i+1)`
  have hfin : PQ * PQ * ∑ n ∈ range (k + 1 + 1), (γt n : K⟦X⟧) * Eco (k + 1 - n) =
      ∑ n ∈ range (k + 2), γt n - R := by
    have e1 : ∀ m ∈ range (k + 1), PQ * PQ * ((γt (m + 1) : K⟦X⟧) * Eco (k + 1 - (m + 1))) =
        γt (m + 1) - γt (m + 1) * X ^ (2 * (k - m + 1)) * Sth (k - m + 1) := fun m hm ↦ by
      rw [show k + 1 - (m + 1) = k - m by omega]
      have := Sth_rec (K := K) (k - m)
      rw [Sth] at this
      linear_combination (γt (m + 1) : K⟦X⟧) * this
    have a : ∑ n ∈ range (k + 2), (γt n : K⟦X⟧) = ∑ m ∈ range (k + 1), γt (m + 1) := by
      rw [sum_range_succ', γt_zero, add_zero]
    have b : R = ∑ m ∈ range (k + 1),
        (γt (m + 1) : K⟦X⟧) * X ^ (2 * (k - m + 1)) * Sth (k - m + 1) := by
      rw [hR, ← sum_range_reflect (fun m ↦ (γt (m + 1) : K⟦X⟧) * X ^ (2 * (k - m + 1)) *
        Sth (k - m + 1)) (k + 1)]
      refine sum_congr rfl fun d hd ↦ ?_
      rw [mem_range] at hd
      rw [show k + 1 - 1 - d + 1 = k + 1 - d by omega,
        show k - (k + 1 - 1 - d) + 1 = d + 1 by omega]
    rw [mul_sum, sum_range_succ', γt_zero, zero_mul, mul_zero, add_zero,
      sum_congr rfl e1, sum_sub_distrib, a, b]
  -- the tail minus the finite sum, term by term
  have htail : HasSum (fun d : ℕ ↦ (γt (k + 1 + d + 1) : K⟦X⟧) * X ^ (2 * (d + 1)) *
      Sth (d + 1)) (PQ * PQ * T) := by
    convert (hasSum_ΦG_tail (K := K) γt (k + 1)).mul_left (PQ * PQ) using 1
    funext d; rw [Sth]; ring
  have hRs : HasSum (fun d : ℕ ↦ (if d < k + 1 then (γt (k + 1 - d) : K⟦X⟧) else 0) *
      X ^ (2 * (d + 1)) * Sth (d + 1)) R := by
    have h : HasSum (fun d : ℕ ↦ (if d < k + 1 then (γt (k + 1 - d) : K⟦X⟧) else 0) *
        X ^ (2 * (d + 1)) * Sth (d + 1)) (∑ d ∈ range (k + 1),
          (if d < k + 1 then (γt (k + 1 - d) : K⟦X⟧) else 0) * X ^ (2 * (d + 1)) *
            Sth (d + 1)) :=
      hasSum_sum_of_ne_finset_zero fun d hd ↦ by rw [mem_range] at hd; simp [hd]
    convert h using 1
    exact sum_congr rfl fun d hd ↦ by rw [mem_range] at hd; simp [hd]
  obtain ⟨c₁, hc₁⟩ : (X : K⟦X⟧) ^ (2 * (k + 1)) ∣ PQ * PQ * T - R := by
    refine X_pow_dvd_of_hasSum (htail.sub hRs) fun d ↦ ?_
    rw [← sub_mul, ← sub_mul]
    rcases lt_or_ge d (k + 1) with hd | hd
    · simp only [hd, ↓reduceIte]
      obtain ⟨e, rfl⟩ : ∃ e, k = d + e := ⟨k - d, by omega⟩
      rw [show d + e + 1 + d + 1 = (2 * d + e + 1) + 1 by ring,
        show d + e + 1 - d = e + 1 by omega, γt_succ (2 * d + e + 1), γt_succ e]
      refine ⟨(X ^ (2 * (2 * d + 1)) * γt (2 * d + e + 1) - γt e) * Sth (d + 1), ?_⟩
      have h1 : (X : K⟦X⟧) ^ (2 * (2 * d + e + 1)) * X ^ (2 * (d + 1)) =
          X ^ (2 * (d + e + 1)) * X ^ (2 * (2 * d + 1)) := by
        rw [← pow_add, ← pow_add]; congr 1; ring
      have h2 : (X : K⟦X⟧) ^ (2 * e) * X ^ (2 * (d + 1)) = X ^ (2 * (d + e + 1)) := by
        rw [← pow_add]; congr 1; ring
      linear_combination γt (2 * d + e + 1) * Sth (d + 1) * h1 - γt e * Sth (d + 1) * h2
    · simp only [show ¬d < k + 1 by omega, ↓reduceIte, sub_zero]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _
  obtain ⟨c₂, hc₂⟩ := X_pow_dvd_LtQ_tail (K := K) (k + 1)
  refine ⟨c₁ - c₂, ?_⟩
  have hs := sum_γt (K := K) (k + 1)
  rw [ΦG, mul_add, hfin, hs]
  linear_combination hc₁ - hc₂

/-- At `N = 0` the two forms agree: `ΦG γt 0 = ΨG γt 0`, the coefficient at `z^0`. -/
lemma ΦG_zero_eq : (ΦG γt 0 : K⟦X⟧) = ΨG γt 0 := by
  have h := hasSum_ΨG (K := K) γt 0
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [range_one, sum_singleton, γt_zero, zero_mul, sub_zero] at h
  rw [← h.tsum_eq, ΦG]
  simp only [zero_add, range_one, sum_singleton, γt_zero, zero_mul]

/-- **Lemma P214 (ii), (iii)** (v200): with `f(z) = E(z)·L̃(sz) = Σ_N f_N z^N`, `φ(N) =
(Q)∞²·s^{−N}f_N` and `ψ(N) = (Q)∞²·s^{−N}f_{−N}`: `φ(N) = N + R + O(Q^N)` for `N ≥ 1` (here
`N = k + 1`) and `ψ(N) = R + O(Q^{N+2})` for `N ≥ 0`, with `R = Σ_{i≥1} Q^{i(i+1)/2}/(1 − Qⁱ)`.

Scope: in `K[z, z⁻¹][[s]]` (`K` any field), `Q = s²`; `L̃(sz)` is `LszG γt`, its Laurent
coefficients `FcoG γt N` (`s^N·ΦG γt N` at `z^N`, `s^M·ΨG γt M` at `z^{−M}`, `M ≥ 1`; at
`z^0` both, `ΦG_zero_eq`); errors as explicit multiples, `R` as
`Rv`, a double sum. The proof is the termwise cancellation (`S(i) = 1 − Q^{i+1}S(i+1)`), not
that of v200; `L̃(Q) = R` (in (iii)) is `hasSum_LtQ`. (iv) is `lemmaP214_iv`.

[formalises: v200 Lemma P214 (ii, iii)] -/
theorem lemmaP214_ii_iii :
    HasSum (fun N : ℤ ↦ ι (FcoG γt N) * z N) ((E : ZR K) * LszG γt) ∧
    (∀ k : ℕ, (X : K⟦X⟧) ^ (2 * (k + 1)) ∣
      PQ * PQ * ΦG γt (k + 1) - (((k + 1 : ℕ) : K⟦X⟧) + Rv)) ∧
    ∀ M : ℕ, (X : K⟦X⟧) ^ (2 * (M + 2)) ∣ PQ * PQ * ΨG γt M - Rv :=
  ⟨hasSum_ELG γt, Φt_size, Ψt_size⟩

/-! ## (iv): `R = 𝔇(Q) − 𝔇(Q²)` -/

/-- `𝔇(Q²) = Σ_{n,k≥1} Q^{2nk}`, over `(n − 1, k − 1)`. -/
noncomputable def frakD2 : K⟦X⟧ := ∑' p : ℕ × ℕ, X ^ (4 * ((p.1 + 1) * (p.2 + 1)))

/-- `Σ_{n≥1, k≥1 odd} Q^{nk}`, over `(n − 1, (k − 1)/2)`. -/
noncomputable def Dodd : K⟦X⟧ := ∑' p : ℕ × ℕ, X ^ (2 * ((p.1 + 1) * (2 * p.2 + 1)))

/-- The bijection of v200: `(i − 1, m) ↦ (n − 1, (k − 1)/2)` with `k = i`, `n = (i + 1 + 2m)/2`
for odd `i` and `n = i/2`, `k = i + 1 + 2m` for even `i`. -/
def eSyl : ℕ × ℕ ≃ ℕ × ℕ where
  toFun p := if p.1 % 2 = 0 then (p.1 / 2 + p.2, p.1 / 2) else (p.1 / 2, p.1 / 2 + 1 + p.2)
  invFun q := if q.2 ≤ q.1 then (2 * q.2, q.1 - q.2) else (2 * q.1 + 1, q.2 - q.1 - 1)
  left_inv p := by
    obtain ⟨a, m⟩ := p
    by_cases h : a % 2 = 0
    · simp only [h, ↓reduceIte, show a / 2 ≤ a / 2 + m by omega, Prod.mk.injEq]; omega
    · simp only [h, ↓reduceIte, show ¬a / 2 + 1 + m ≤ a / 2 by omega, Prod.mk.injEq]; omega
  right_inv q := by
    obtain ⟨u, j⟩ := q
    by_cases h : j ≤ u
    · simp only [h, ↓reduceIte, show 2 * j % 2 = 0 by omega, Prod.mk.injEq]; omega
    · simp only [h, ↓reduceIte, show ¬(2 * u + 1) % 2 = 0 by omega, Prod.mk.injEq]; omega

lemma hasSum_Dodd : HasSum (fun p : ℕ × ℕ ↦ (X : K⟦X⟧) ^ (2 * ((p.1 + 1) * (2 * p.2 + 1))))
    Dodd :=
  (summable_of_dvd' tendsto_add_cofinite fun p ↦ pow_dvd_pow _ (by nlinarith)).hasSum

lemma hasSum_frakD2 : HasSum (fun p : ℕ × ℕ ↦ (X : K⟦X⟧) ^ (4 * ((p.1 + 1) * (p.2 + 1))))
    frakD2 :=
  (summable_of_dvd' tendsto_add_cofinite fun p ↦ pow_dvd_pow _ (by nlinarith)).hasSum

/-- `R = Σ_{n≥1, k≥1 odd} Q^{nk}`, by the bijection `eSyl`. -/
lemma Rv_eq_Dodd : (Rv : K⟦X⟧) = Dodd := by
  have h := (eSyl.hasSum_iff).mpr (hasSum_Dodd (K := K))
  refine (h.congr_fun fun p ↦ ?_).tsum_eq.symm.trans rfl |>.symm.trans ?_
  · obtain ⟨a, m⟩ := p
    simp only [Function.comp_apply, eSyl, Equiv.coe_fn_mk]
    rcases Nat.even_or_odd' a with ⟨t, rfl | rfl⟩
    · simp only [show 2 * t % 2 = 0 by omega, ↓reduceIte, show 2 * t / 2 = t by omega]
      congr 1; ring
    · simp only [show ¬(2 * t + 1) % 2 = 0 by omega, ↓reduceIte,
        show (2 * t + 1) / 2 = t by omega]
      congr 1; ring
  · rfl

/-- `𝔇(Q) = Σ_{k odd} + Σ_{k even} = Dodd + 𝔇(Q²)`. -/
lemma frakD_eq_Dodd_add : (frakD : K⟦X⟧) = Dodd + frakD2 := by
  set e : ℕ × ℕ ≃ (ℕ × ℕ) ⊕ (ℕ × ℕ) :=
    (Equiv.prodCongr (Equiv.refl ℕ) Equiv.natSumNatEquivNat.symm).trans
      (Equiv.prodSumDistrib ℕ ℕ ℕ)
  have hs : HasSum ((fun p : ℕ × ℕ ↦ (X : K⟦X⟧) ^ (2 * ((p.1 + 1) * (p.2 + 1)))) ∘ e.symm)
      (Dodd + frakD2) := by
    refine HasSum.sum ?_ ?_
    · convert hasSum_Dodd (K := K) using 1
      funext p
      simp [e, Equiv.natSumNatEquivNat]
    · convert hasSum_frakD2 (K := K) using 1
      funext p
      simp [e, Equiv.natSumNatEquivNat]
      congr 1; ring
  rw [frakD]; exact ((e.symm.hasSum_iff).mp hs).tsum_eq

/-- **Lemma P214 (iv)** (v200, classical): `R = 𝔇(Q) − 𝔇(Q²) = Σ_{n≥1} Qⁿ/(1 − Q^{2n})`.

Scope: in `K[[s]]` (`K` any field), `Q = s²`; `R = Σ_{i≥1} Q^{i(i+1)/2}/(1 − Qⁱ)` as the double
sum `Rv`, `𝔇(Q) = frakD` and `𝔇(Q²) = frakD2` as double sums `Σ_{n,k≥1} Q^{nk}`,
`Σ Q^{2nk}`; the middle form is `Dodd = Σ_{n≥1, k odd} Q^{nk}`. The proof is the bijection of
v200 (`eSyl`); the step `Qⁿ/(1 − Q^{2n}) = Qⁿ/(1 − Qⁿ) − Q^{2n}/(1 − Q^{2n})` is the split of
`k` by parity (`frakD_eq_Dodd_add`).

[formalises: v200 Lemma P214 (iv)] -/
theorem lemmaP214_iv : (Rv : K⟦X⟧) = frakD - frakD2 ∧ (Rv : K⟦X⟧) = Dodd := by
  refine ⟨?_, Rv_eq_Dodd⟩
  rw [frakD_eq_Dodd_add, Rv_eq_Dodd]; ring

/-- **Lemma P214** (v200), the whole: (i) `E_i = E_{−i} = s^{|i|}S(|i|)/(Q)∞²`; (ii)
`φ(N) = N + R + O(Q^N)` for `N ≥ 1`; (iii) `ψ(N) = R + O(Q^{N+2})` for `N ≥ 0`; (iv)
`R = 𝔇(Q) − 𝔇(Q²)`.

Scope: in `K[z, z⁻¹][[s]]` (`K` any field), `Q = s²`; the conjunction of `lemmaP214_i`,
`lemmaP214_ii_iii` and `lemmaP214_iv`, with their conventions.

[formalises: v200 Lemma P214] -/
theorem lemmaP214 :
    (HasSum (fun i : ℤ ↦ ι (X ^ i.natAbs * Eco i.natAbs) * z i) (E : ZR K) ∧
      ∀ i : ℕ, HasSum (fun j : ℕ ↦
        (-1 : K⟦X⟧) ^ j * X ^ (2 * j.choose 2 + 2 * (i + 1) * j)) (PQ * PQ * Eco i)) ∧
    (HasSum (fun N : ℤ ↦ ι (FcoG γt N) * z N) ((E : ZR K) * LszG γt) ∧
      (∀ k : ℕ, (X : K⟦X⟧) ^ (2 * (k + 1)) ∣
        PQ * PQ * ΦG γt (k + 1) - (((k + 1 : ℕ) : K⟦X⟧) + Rv)) ∧
      ∀ M : ℕ, (X : K⟦X⟧) ^ (2 * (M + 2)) ∣ PQ * PQ * ΨG γt M - Rv) ∧
    (Rv : K⟦X⟧) = frakD - frakD2 :=
  ⟨lemmaP214_i, lemmaP214_ii_iii, lemmaP214_iv.1⟩

end MockTheta.ZS
