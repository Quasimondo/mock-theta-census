module

public import MockTheta.S195e
import Mathlib.Tactic
import RogersRamanujan.NumberTheory.QTheory.BinomialTheorem
import RogersRamanujan.NumberTheory.QTheory.Nonarchimedean
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import RogersRamanujan.Topology.Algebra.TopologicallyNilpotent

/-!
# v195 Corollary 55 (b)

In `K[[Q]]` (`Q = X`): `−σ*(Q)/2 = C(Q) = (Q; Q²)∞·𝔇(Q²) + Σ_{i≥0} [(Q; Q²)_i − (Q; Q²)∞]`, by
the proof of v195. With `G_d = (Q^{2d+2}; Q²)∞ = (Q²; Q²)∞/(Q²; Q²)_d` and
`φ(k) = Q^k/(1 − Q^k)` for odd `k ∈ ℤ` (for `k < 0` the power series `−1/(1 − Q^{−k})`),
`ĉ_μ = Ĉ(Q^{1−2μ}) = Σ_d G_d·φ(2d + 1 − 2μ)`. Then `ĉ₀ = C(Q)` (Euler and the geometric series),
`ĉ_μ = 1 + (1 − Q^{2μ+1})·ĉ_{μ+1}` (the functional equation of `Ĉ`, termwise), and
`ĉ_μ = −Σ_{d<μ} G_d + O(Q^{2μ})`; the limit `μ → ∞` gives (b).
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.RK

open MockTheta.V206 MockTheta.ZS

variable {K : Type*} [Field K]

/-- `G_d = (Q^{2d+2}; Q²)∞`. -/
noncomputable abbrev rk_G55 (d : ℕ) : K⟦X⟧ := ex2 (Pt d)

lemma rk_G55_succ (d : ℕ) : (rk_G55 d : K⟦X⟧) = (1 - X ^ (2 * (d + 1))) * rk_G55 (d + 1) := by
  rw [rk_G55, rk_Pt_succ, map_mul, map_sub, map_one, ex2_X_pow]

lemma rk_X_pow_dvd_one_sub_G55 (d : ℕ) : (X : K⟦X⟧) ^ (2 * (d + 1)) ∣ 1 - rk_G55 d := by
  obtain ⟨c, hc⟩ := rk_X_pow_dvd_one_sub_Pt (K := K) d
  exact ⟨ex2 c, by rw [rk_G55, ← map_one ex2, ← map_sub, hc, map_mul, ex2_X_pow]⟩

/-- `Σ_d G_d·Q^{2d(l+1)} = (Q²; Q²)_l`. -/
lemma rk_hasSum_G55_pow (l : ℕ) : HasSum (fun d : ℕ ↦ (rk_G55 d * X ^ (2 * (d * (l + 1))) : K⟦X⟧))
    ((X : K⟦X⟧) ^ 2; X ^ 2)_l := by
  have h := hasSum_ex2 (hasSum_Pt_pow (K := K) l)
  simp only [map_mul, ex2_X_pow, map_qPochhammer] at h
  have hX : ex2 (X : K⟦X⟧) = X ^ 2 := by simp
  rwa [hX] at h

/-- `φ(k) = Q^k/(1 − Q^k)`. -/
noncomputable def rk_φ55 (k : ℤ) : K⟦X⟧ :=
  if 0 < k then X ^ k.toNat * (1 - X ^ k.toNat)⁻¹ else -(1 - X ^ (-k).toNat)⁻¹

lemma rk_one_sub_inv (n : ℕ) (hn : 0 < n) : (1 - (X : K⟦X⟧) ^ n) * (1 - X ^ n)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [zero_pow hn.ne'])

/-- `(Q^a − Q^b)·φ(b − a) = Q^b` for `a ≠ b`. -/
lemma rk_φ55_key (a b : ℕ) (h : a ≠ b) :
    ((X : K⟦X⟧) ^ a - X ^ b) * rk_φ55 ((b : ℤ) - a) = X ^ b := by
  rcases lt_or_gt_of_ne h with h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
    have hk : (0 : ℤ) < ((a + m + 1 : ℕ) : ℤ) - a := by omega
    simp only [rk_φ55, hk, ↓reduceIte, show (((a + m + 1 : ℕ) : ℤ) - a).toNat = m + 1 by omega]
    have := rk_one_sub_inv (K := K) (m + 1) (by omega)
    rw [show a + m + 1 = a + (m + 1) by ring, pow_add]
    linear_combination X ^ a * X ^ (m + 1) * this
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
    have hk : ¬ (0 : ℤ) < (b : ℤ) - ((b + m + 1 : ℕ) : ℤ) := by omega
    simp only [rk_φ55, hk, ↓reduceIte,
      show (-((b : ℤ) - ((b + m + 1 : ℕ) : ℤ))).toNat = m + 1 by omega]
    have := rk_one_sub_inv (K := K) (m + 1) (by omega)
    rw [show b + m + 1 = b + (m + 1) by ring, pow_add]
    linear_combination X ^ b * this

lemma rk_X_pow_dvd_φ55 (k : ℤ) : (X : K⟦X⟧) ^ k.toNat ∣ rk_φ55 k := by
  unfold rk_φ55
  split_ifs with h
  · exact dvd_mul_right _ _
  · rw [show k.toNat = 0 by omega, pow_zero]; exact one_dvd _

lemma rk_summable_c55 (μ : ℕ) :
    Summable (fun d : ℕ ↦ (rk_G55 d * rk_φ55 (2 * (d : ℤ) + 1 - 2 * μ) : K⟦X⟧)) := by
  refine summable_of_dvd' (n := fun d : ℕ ↦ (2 * (d : ℤ) + 1 - 2 * μ).toNat) ?_ fun d ↦
    Dvd.dvd.mul_left (rk_X_pow_dvd_φ55 _) _
  refine Filter.tendsto_atTop.2 fun b ↦ Filter.eventually_cofinite.2 ?_
  refine (Set.finite_Iic (b + 2 * μ)).subset fun N hN ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le, Set.mem_Iic] at hN ⊢
  omega

/-- `ĉ_μ = Ĉ(Q^{1−2μ})`. -/
noncomputable def rk_c55 (μ : ℕ) : K⟦X⟧ := ∑' d : ℕ, rk_G55 d * rk_φ55 (2 * (d : ℤ) + 1 - 2 * μ)

/-- `ĉ_μ = 1 + (1 − Q^{2μ+1})·ĉ_{μ+1}`. -/
lemma rk_c55_rec (μ : ℕ) : (rk_c55 μ : K⟦X⟧) = 1 + (1 - X ^ (2 * μ + 1)) * rk_c55 (μ + 1) := by
  set k : ℕ → ℤ := fun e ↦ 2 * (e : ℤ) + 1 - 2 * ((μ + 1 : ℕ) : ℤ) with hk
  -- `ĉ_μ = Σ_e (1 − Q^{2e})·G_e·φ(k_e)`
  have h1 : HasSum (fun e : ℕ ↦ (1 - X ^ (2 * e)) * rk_G55 e * rk_φ55 (k e) : ℕ → K⟦X⟧)
      (rk_c55 μ) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [range_one, sum_singleton, mul_zero, pow_zero, sub_self, zero_mul, sub_zero]
    refine (rk_summable_c55 (K := K) μ).hasSum.congr_fun fun e ↦ ?_
    rw [rk_G55_succ e, hk]
    simp only
    rw [show 2 * ((e + 1 : ℕ) : ℤ) + 1 - 2 * ((μ + 1 : ℕ) : ℤ) = 2 * (e : ℤ) + 1 - 2 * μ by
      push_cast; ring]
  have h2 := ((rk_summable_c55 (K := K) (μ + 1)).hasSum.mul_left (X ^ (2 * μ + 1) - 1))
  have h3 := h1.add h2
  have hE := (rk_hasSum_G55_pow (K := K) 0)
  have e : ∀ d : ℕ, (1 - X ^ (2 * d)) * rk_G55 d * rk_φ55 (k d) +
      (X ^ (2 * μ + 1) - 1) * (rk_G55 d * rk_φ55 (2 * (d : ℤ) + 1 - 2 * ((μ + 1 : ℕ) : ℤ))) =
      (rk_G55 d * X ^ (2 * (d * (0 + 1))) : K⟦X⟧) := fun d ↦ by
    have := rk_φ55_key (K := K) (2 * μ + 1) (2 * d) (by omega)
    rw [show ((2 * d : ℕ) : ℤ) - ((2 * μ + 1 : ℕ) : ℤ) = k d by rw [hk]; push_cast; ring] at this
    rw [hk] at this ⊢
    simp only at this ⊢
    rw [zero_add, mul_one]
    linear_combination rk_G55 d * this
  rw [funext e] at h3
  have := h3.unique hE
  rw [qPochhammer_zero] at this
  change rk_c55 μ + (X ^ (2 * μ + 1) - 1) * rk_c55 (μ + 1) = 1 at this
  linear_combination this

/-- `Σ_{n≥0} y^{n+1} = y/(1 − y)` for `y = Q^k`, `k ≥ 1`. -/
lemma rk_hasSum_geom (k : ℕ) (hk : 0 < k) :
    HasSum (fun n : ℕ ↦ ((X : K⟦X⟧) ^ k) ^ (n + 1)) (X ^ k * (1 - X ^ k)⁻¹) := by
  have hs : Summable (fun n : ℕ ↦ ((X : K⟦X⟧) ^ k) ^ (n + 1)) :=
    summable_of_dvd fun n ↦ by rw [← pow_mul]; exact pow_dvd_pow _ (by nlinarith)
  set S := ∑' n : ℕ, ((X : K⟦X⟧) ^ k) ^ (n + 1) with hS
  have h1 := (hasSum_nat_add_iff' 1).2 hs.hasSum
  simp only [range_one, sum_singleton, zero_add, pow_one] at h1
  have h2 : HasSum (fun n : ℕ ↦ ((X : K⟦X⟧) ^ k) ^ (n + 1 + 1)) (X ^ k * S) :=
    (hs.hasSum.mul_left (X ^ k)).congr_fun fun n ↦ by ring
  have e := h1.unique h2
  have hinv := rk_one_sub_inv (K := K) k hk
  convert hs.hasSum using 1
  linear_combination (-(1 - X ^ k)⁻¹) * e + S * hinv

/-- `ĉ₀ = C(Q)`. -/
lemma rk_c55_zero : (rk_c55 0 : K⟦X⟧) = rk_CQ := by
  set U : ℕ × ℕ → K⟦X⟧ := fun p ↦ rk_G55 p.1 * X ^ ((p.2 + 1) * (2 * p.1 + 1)) with hU
  have hT : Summable U := summable_of_dvd' (n := fun p ↦ p.1 + p.2) tendsto_add_cofinite
    fun p ↦ Dvd.dvd.mul_left (pow_dvd_pow _ (by nlinarith)) _
  have hrow : ∀ d : ℕ, HasSum (fun n ↦ U (d, n))
      (rk_G55 d * rk_φ55 (2 * (d : ℤ) + 1 - 2 * ((0 : ℕ) : ℤ))) := fun d ↦ by
    have hk : (0 : ℤ) < 2 * (d : ℤ) + 1 - 2 * ((0 : ℕ) : ℤ) := by omega
    simp only [rk_φ55, hk, ↓reduceIte,
      show (2 * (d : ℤ) + 1 - 2 * ((0 : ℕ) : ℤ)).toNat = 2 * d + 1 by omega]
    refine ((rk_hasSum_geom (K := K) (2 * d + 1) (by omega)).mul_left (rk_G55 d)).congr_fun
      fun n ↦ ?_
    simp only [hU, ← pow_mul, mul_comm (2 * d + 1)]
  have hcol : ∀ n : ℕ, HasSum (fun d ↦ U (d, n))
      (X ^ (n + 1) * ((X : K⟦X⟧) ^ 2; X ^ 2)_n) := fun n ↦ by
    refine ((rk_hasSum_G55_pow (K := K) n).mul_left (X ^ (n + 1))).congr_fun fun d ↦ ?_
    simp only [hU]
    rw [show (n + 1) * (2 * d + 1) = n + 1 + 2 * (d * (n + 1)) by ring, pow_add]
    ring
  have h1 := hT.hasSum.prod_fiberwise hrow
  have hsw : HasSum (fun p : ℕ × ℕ ↦ U p.swap) (∑' p, U p) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.2 hT.hasSum
  have h2 := hsw.prod_fiberwise fun n ↦ hcol n
  have hC : HasSum (fun n : ℕ ↦ X ^ (n + 1) * ((X : K⟦X⟧) ^ 2; X ^ 2)_n) rk_CQ :=
    (summable_of_dvd fun n ↦ Dvd.dvd.mul_right (pow_dvd_pow _ (Nat.le_succ n)) _).hasSum
  rw [h2.unique hC] at h1
  exact ((rk_summable_c55 (K := K) 0).hasSum.unique h1)

/-- `C(Q) = Σ_{i<μ} (Q; Q²)_i + (Q; Q²)_μ·ĉ_μ`. -/
lemma rk_CQ_tele (μ : ℕ) : (rk_CQ : K⟦X⟧) =
    ∑ i ∈ range μ, ((X : K⟦X⟧); X ^ 2)_i + ((X : K⟦X⟧); X ^ 2)_μ * rk_c55 μ := by
  induction μ with
  | zero => simp [rk_c55_zero]
  | succ μ ih =>
    rw [ih, rk_c55_rec μ, sum_range_succ, qPochhammer_succ', ← pow_mul, ← pow_succ']
    ring

/-- `w_r = Q^{2r+1}/(1 − Q^{2r+1})`. -/
noncomputable abbrev rk_w55 (r : ℕ) : K⟦X⟧ := X ^ (2 * r + 1) * (1 - X ^ (2 * r + 1))⁻¹

lemma rk_summable_w55 : Summable (rk_w55 (K := K)) :=
  summable_of_dvd fun r ↦ dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

lemma rk_head55 (μ d : ℕ) (hd : d < μ) : (rk_G55 d * rk_φ55 (2 * (d : ℤ) + 1 - 2 * μ) +
    rk_G55 d : K⟦X⟧) = -(rk_G55 d * rk_w55 (μ - 1 - d)) := by
  obtain ⟨r, rfl⟩ : ∃ r, μ = d + r + 1 := ⟨μ - d - 1, by omega⟩
  have hk : ¬ (0 : ℤ) < 2 * (d : ℤ) + 1 - 2 * ((d + r + 1 : ℕ) : ℤ) := by omega
  simp only [rk_φ55, hk, ↓reduceIte, rk_w55,
    show (-(2 * (d : ℤ) + 1 - 2 * ((d + r + 1 : ℕ) : ℤ))).toNat = 2 * r + 1 by omega,
    show d + r + 1 - 1 - d = r by omega]
  have hinv := rk_one_sub_inv (K := K) (2 * r + 1) (by omega)
  linear_combination -(rk_G55 d) * hinv

/-- `ĉ_μ = −Σ_{d<μ} G_d + O(Q^{2μ})`. -/
lemma rk_c55_size (μ : ℕ) : (X : K⟦X⟧) ^ (2 * μ) ∣ rk_c55 μ + ∑ d ∈ range μ, rk_G55 d := by
  have hs := rk_summable_c55 (K := K) μ
  have hw := rk_summable_w55 (K := K)
  rw [rk_c55, ← hs.sum_add_tsum_nat_add μ, add_right_comm, ← sum_add_distrib,
    sum_congr rfl fun d hd ↦ rk_head55 μ d (mem_range.1 hd), sum_neg_distrib,
    ← sum_range_reflect (fun d ↦ (rk_G55 d * rk_w55 (μ - 1 - d) : K⟦X⟧)) μ]
  have e1 : ∀ r ∈ range μ, (rk_G55 (μ - 1 - r) * rk_w55 (μ - 1 - (μ - 1 - r)) : K⟦X⟧) =
      (rk_G55 (μ - 1 - r) - 1) * rk_w55 r + rk_w55 r := fun r hr ↦ by
    rw [show μ - 1 - (μ - 1 - r) = r by have := mem_range.1 hr; omega]; ring
  have e2 : ∀ r : ℕ, (rk_G55 (r + μ) * rk_φ55 (2 * ((r + μ : ℕ) : ℤ) + 1 - 2 * μ) : K⟦X⟧) =
      (rk_G55 (r + μ) - 1) * rk_w55 r + rk_w55 r := fun r ↦ by
    have hk : (0 : ℤ) < 2 * ((r + μ : ℕ) : ℤ) + 1 - 2 * μ := by omega
    simp only [rk_φ55, hk, ↓reduceIte,
      show (2 * ((r + μ : ℕ) : ℤ) + 1 - 2 * μ).toNat = 2 * r + 1 by omega]
    ring
  rw [sum_congr rfl e1, sum_add_distrib, funext e2]
  have hA : Summable (fun r : ℕ ↦ ((rk_G55 (r + μ) - 1) * rk_w55 r : K⟦X⟧)) :=
    summable_of_dvd fun r ↦ dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (pow_dvd_pow _ (by omega)) _) _
  rw [hA.tsum_add hw, ← hw.sum_add_tsum_nat_add μ]
  have d1 : (X : K⟦X⟧) ^ (2 * μ) ∣ ∑' r : ℕ, (rk_G55 (r + μ) - 1) * rk_w55 r :=
    X_pow_dvd_of_hasSum hA.hasSum fun r ↦ by
      obtain ⟨g, hg⟩ := rk_X_pow_dvd_one_sub_G55 (K := K) (r + μ)
      exact ⟨-(g * X ^ (2 * r + 2)) * rk_w55 r, by
        rw [show (rk_G55 (r + μ) - 1 : K⟦X⟧) = -(1 - rk_G55 (r + μ)) by ring, hg,
          show 2 * (r + μ + 1) = 2 * μ + (2 * r + 2) by ring, pow_add]; ring⟩
  have d2 : (X : K⟦X⟧) ^ (2 * μ) ∣ ∑' r : ℕ, rk_w55 (r + μ) :=
    X_pow_dvd_of_hasSum ((summable_nat_add_iff μ).2 hw).hasSum fun r ↦
      dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have d3 : (X : K⟦X⟧) ^ (2 * μ) ∣ ∑ r ∈ range μ, (rk_G55 (μ - 1 - r) - 1) * rk_w55 r :=
    dvd_sum fun r hr ↦ by
      have := mem_range.1 hr
      obtain ⟨g, hg⟩ := rk_X_pow_dvd_one_sub_G55 (K := K) (μ - 1 - r)
      refine ⟨-(g * X ^ 1 * (1 - X ^ (2 * r + 1))⁻¹), ?_⟩
      rw [rk_w55, show (rk_G55 (μ - 1 - r) - 1 : K⟦X⟧) = -(1 - rk_G55 (μ - 1 - r)) by ring, hg]
      rw [show 2 * μ = 2 * (μ - 1 - r + 1) + 2 * r by omega]
      ring
  obtain ⟨a, ha⟩ := d1
  obtain ⟨b, hb⟩ := d2
  obtain ⟨c, hc⟩ := d3
  exact ⟨a + b - c, by rw [ha, hb, hc]; ring⟩

lemma rk_X_pow_dvd_oddPoch (i : ℕ) :
    (X : K⟦X⟧) ^ (2 * i + 1) ∣ ((X : K⟦X⟧); X ^ 2)_i - ((X : K⟦X⟧); X ^ 2)_∞ := by
  have hq : IsTopologicallyNilpotent ((X : K⟦X⟧) ^ 2) := tn_X_pow (by omega)
  rw [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf i hq, ← pow_mul, ← pow_succ']
  have h := X_pow_dvd_one_sub_pochInf (K := K) (2 * i + 1) 1 (X ^ 2) hq
  rw [mul_one] at h
  obtain ⟨c, hc⟩ := h
  exact ⟨-(((X : K⟦X⟧); X ^ 2)_i * c), by
    linear_combination -(((X : K⟦X⟧); X ^ 2)_i) * hc⟩

/-- **Corollary 55 (b)** (v195):
`−σ*(Q)/2 = (Q; Q²)∞·𝔇(Q²) + Σ_{i≥0} [(Q; Q²)_i − (Q; Q²)∞]`.

[formalises: v195 Corollary 55 (b)]

Scope: in `K[[Q]]` (`Q = X`), `K` any field; `−σ*/2` is `C(Q) = rk_CQ` with
`σ* = −2·C(Q)` (`ZS.sigmaStar`, by definition); `𝔇(Q²) = ex2 𝔇` with
`𝔇 = Σ_{b,c≥1} Q^{bc}` (`rk_frakD`); the sum over `i` as a `HasSum`. -/
theorem corollary55_b :
    HasSum (fun i : ℕ ↦ ((X : K⟦X⟧); X ^ 2)_i - ((X : K⟦X⟧); X ^ 2)_∞)
      (rk_CQ - ((X : K⟦X⟧); X ^ 2)_∞ * ex2 rk_frakD) ∧
    sigmaStar (X : K⟦X⟧) = -2 * rk_CQ := by
  refine ⟨?_, rfl⟩
  have hs : Summable (fun i : ℕ ↦ ((X : K⟦X⟧); X ^ 2)_i - ((X : K⟦X⟧); X ^ 2)_∞) :=
    summable_of_dvd fun i ↦ (pow_dvd_pow _ (by omega)).trans (rk_X_pow_dvd_oddPoch i)
  convert hs.hasSum using 1
  refine eq_of_X_pow_dvd fun m ↦ (pow_dvd_pow _ (by omega : m ≤ 2 * m)).trans ?_
  set P : ℕ → K⟦X⟧ := fun i ↦ ((X : K⟦X⟧); X ^ 2)_i with hP
  set Pinf : K⟦X⟧ := ((X : K⟦X⟧); X ^ 2)_∞ with hPinf
  -- the pieces modulo `Q^{2m}`
  obtain ⟨a, ha⟩ := rk_c55_size (K := K) m
  obtain ⟨b, hb⟩ : (X : K⟦X⟧) ^ (2 * m) ∣ (∑' i, (P i - Pinf)) - ∑ i ∈ range m, (P i - Pinf) :=
    X_pow_dvd_of_hasSum ((hasSum_nat_add_iff' m).2 hs.hasSum) fun i ↦
      (pow_dvd_pow _ (by omega)).trans (rk_X_pow_dvd_oddPoch (i + m))
  obtain ⟨c, hc⟩ : (X : K⟦X⟧) ^ (2 * m) ∣ P m - Pinf :=
    (pow_dvd_pow _ (by omega)).trans (rk_X_pow_dvd_oddPoch m)
  -- `Σ_{d<m} (1 − G_d) = 𝔇(Q²) + O(Q^{2m})`
  obtain ⟨d, hd⟩ := rk_D_partial (K := K) m
  have hd' := congrArg ex2 hd
  rw [map_sub, map_sum, map_mul, ex2_X_pow, rk_D195_eq] at hd'
  simp only [map_sub, map_one] at hd'
  have hG : ∑ d ∈ range m, (rk_G55 d : K⟦X⟧) = m - ∑ d ∈ range m, (1 - ex2 (Pt d)) := by
    rw [sum_sub_distrib]; simp
  have hT := rk_CQ_tele (K := K) m
  have hsumP : ∑ i ∈ range m, (P i - Pinf) = ∑ i ∈ range m, P i - m * Pinf := by
    rw [sum_sub_distrib]; simp
  refine ⟨-b + P m * a + c * (ex2 rk_frakD - (m : K⟦X⟧)) - P m * ex2 d, ?_⟩
  rw [hP] at hb hc hsumP ⊢
  simp only at hb hc hsumP ⊢
  linear_combination hT - hb + ((X : K⟦X⟧); X ^ 2)_m * ha - hsumP -
    ((X : K⟦X⟧); X ^ 2)_m * hG + (ex2 rk_frakD - (m : K⟦X⟧)) * hc - ((X : K⟦X⟧); X ^ 2)_m * hd'

/-- **Corollary 55** (v195), (a), (b) and (c) together.

[formalises: v195 Corollary 55]

Scope: as for `corollary55_a`, `corollary55_b`, `corollary55_c`: `K[[Q]]`, `2 ≠ 0`. -/
theorem corollary55 (h2 : (2 : K) ≠ 0) :
    (HasSum (fun n : ℕ ↦ (((-(X : K⟦X⟧); X)_n)⁻¹ - ((-(X : K⟦X⟧); X)_∞)⁻¹))
      (((-(X : K⟦X⟧); X)_∞)⁻¹ * (rk_R195 - rk_D195)) ∧
    (-(X : K⟦X⟧); X)_∞ * (((-(X : K⟦X⟧); X)_∞)⁻¹ * (rk_R195 - rk_D195)) =
      -((-(X : K⟦X⟧); X)_∞ * sigmaStar X) - rk_frakD) ∧
    (HasSum (fun i : ℕ ↦ ((X : K⟦X⟧); X ^ 2)_i - ((X : K⟦X⟧); X ^ 2)_∞)
      (rk_CQ - ((X : K⟦X⟧); X ^ 2)_∞ * ex2 rk_frakD) ∧
    sigmaStar (X : K⟦X⟧) = -2 * rk_CQ) ∧
    2 * (rk_Y : K⟦X⟧) = -((-(X : K⟦X⟧); X)_∞ * sigmaStar X) :=
  ⟨corollary55_a h2, corollary55_b, corollary55_c h2⟩

end MockTheta.RK
