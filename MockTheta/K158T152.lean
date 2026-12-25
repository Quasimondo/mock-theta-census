module

public import MockTheta.K158X
public import QSeries.Identities.QPochhammerSplit
import Mathlib.Tactic
import RogersRamanujan.NumberTheory.QTheory.JacobiTripleProduct.Basic
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# v158 Theorem 152 for `k = 3`: the first row of the kernel in closed form

With `Θ″ = Θ₀`, `𝒳_{1,ρ}` is determined by `Θ″·𝒳_{1,ρ} = z⁻¹(ϑ_ρ − ϑ_{−ρ})` (`km_Θ₀_Xk`) since
`Θ″ ≠ 0` in the domain `K[z, z⁻¹][[s]]`. The closed forms are checked by the Jacobi triple
product with `q = ±s` and with `q = Q²`, and the parities of `c(c+1)/2`.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.KM

open MockTheta.ZS MockTheta.RS QSeries.Identities

variable {K : Type*} [Field K]

/-! ## Triangular numbers -/

/-- `c(c+1)/2` as a natural number. -/
def km_tri (c : ℤ) : ℕ := (c * (c + 1) / 2).toNat

lemma km_tri_two (c : ℤ) : 2 * (km_tri c : ℤ) = c * (c + 1) := by
  have he : (2 : ℤ) ∣ c * (c + 1) := (Int.even_mul_succ_self c).two_dvd
  have hn : 0 ≤ c * (c + 1) := by
    rcases le_or_gt 0 c with h | h
    · positivity
    · nlinarith
  rw [km_tri, Int.toNat_of_nonneg (Int.ediv_nonneg hn (by norm_num)), Int.mul_ediv_cancel' he]

lemma km_choose_two (m : ℕ) : 2 * (m.choose 2 : ℤ) = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.choose_succ_succ', Nat.choose_one_right]; push_cast; nlinarith

lemma km_tri_nat (m : ℕ) : km_tri m = m + m.choose 2 := by
  have h1 := km_tri_two m
  have h2 := km_choose_two m
  zify; nlinarith

lemma km_tri_neg_nat (m : ℕ) : km_tri (-m) = m.choose 2 := by
  have h1 := km_tri_two (-m)
  have h2 := km_choose_two m
  zify; nlinarith

/-! ## The triple products -/

/-- The term `(−1)^c ε^{c(c+1)/2} z^{ec}` of `Σ_c (−1)^c ε^{c(c+1)/2} z^{ec}`. -/
noncomputable def km_Jf (ε : ZR K) (e c : ℤ) : ZR K :=
  (c.negOnePow : ZR K) * ε ^ km_tri c * z (e * c)

/-- Jacobi's triple product with `q = ε`, `x = z^e`:
`Σ_c (−1)^c ε^{c(c+1)/2} z^{ec} = (ε; ε)_∞ (εz^e; ε)_∞ (z^{−e}; ε)_∞`. -/
lemma km_hasSum_Jf {ε : ZR K} (hε : IsTopologicallyNilpotent ε) (e : ℤ) :
    HasSum (km_Jf ε e) ((ε; ε)_∞ * (ε * z e; ε)_∞ * (z (-e); ε)_∞) := by
  have hab : (ε * z e : ZR K) * z (-e) = ε := by rw [mul_assoc, ← z_add, add_neg_cancel, z_zero,
    mul_one]
  convert jacobi_triple_product_hasSum' hε hab using 1
  funext n
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [abPow_nat, Int.natAbs_natCast, km_Jf, km_tri_nat, neg_pow, mul_pow, z_pow, pow_add,
      Int.cast_negOnePow_natCast]
    ring_nf
  · rw [abPow_neg_nat, Int.natAbs_neg, Int.natAbs_natCast, km_Jf, km_tri_neg_nat, neg_pow, z_pow,
      Int.negOnePow_neg, Int.cast_negOnePow_natCast]
    ring_nf

/-- The term `(−1)^c ε^{c²} z^{2c}`. -/
noncomputable def km_Vf (ε : ZR K) (c : ℤ) : ZR K :=
  (c.negOnePow : ZR K) * ε ^ (c.natAbs ^ 2) * z (2 * c)

/-- `Σ_c (−1)^c ε^{c²} z^{2c} = (ε²; ε²)_∞ (εz²; ε²)_∞ (εz^{−2}; ε²)_∞`. -/
lemma km_hasSum_Vf {ε : ZR K} (hε : IsTopologicallyNilpotent ε) :
    HasSum (km_Vf ε) ((ε ^ 2; ε ^ 2)_∞ * (ε * z 2; ε ^ 2)_∞ * (ε * z (-2); ε ^ 2)_∞) := by
  have hab : (ε * z 2 : ZR K) * (ε * z (-2)) = ε ^ 2 := by
    rw [mul_mul_mul_comm, ← z_add, show (2 : ℤ) + -2 = 0 by norm_num, z_zero, mul_one, sq]
  convert jacobi_triple_product_hasSum' (isTopologicallyNilpotent_sq hε) hab using 1
  funext n
  have key : ∀ (m : ℕ) (e : ℤ), (-(ε * z e : ZR K)) ^ m * (ε ^ 2) ^ m.choose 2 =
      ((-1) ^ m : ZR K) * ε ^ (m ^ 2) * z (m * e) := by
    intro m e
    rw [neg_pow, mul_pow, z_pow, ← pow_mul, ← add_two_choose m, pow_add]
    ring
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [abPow_nat, Int.natAbs_natCast, key, km_Vf, Int.natAbs_natCast, Int.cast_negOnePow_natCast]
    ring_nf
  · rw [abPow_neg_nat, Int.natAbs_neg, Int.natAbs_natCast, key, km_Vf, Int.natAbs_neg,
      Int.natAbs_natCast, Int.negOnePow_neg, Int.cast_negOnePow_natCast]
    ring_nf

/-- The term `Q^{c(c+1)/2} z^{2c}`. -/
noncomputable def km_Tf (c : ℤ) : ZR K := Q ^ km_tri c * z (2 * c)

/-- `Σ_c Q^{c(c+1)/2} z^{2c} = (Q; Q)_∞ (−Qz²; Q)_∞ (−z^{−2}; Q)_∞`. -/
lemma km_hasSum_Tf :
    HasSum (km_Tf (K := K)) ((Q; Q)_∞ * (-(Q * z 2); Q)_∞ * (-z (-2); Q)_∞) := by
  have hab : (Q * z 2 : ZR K) * z (-2) = Q := by
    rw [mul_assoc, ← z_add, show (2 : ℤ) + -2 = 0 by norm_num, z_zero, mul_one]
  convert jacobi_triple_product_hasSum isTopNil_Q hab using 1
  funext n
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [abPow_nat, Int.natAbs_natCast, km_Tf, km_tri_nat, mul_pow, z_pow, pow_add]
    ring_nf
  · rw [abPow_neg_nat, Int.natAbs_neg, Int.natAbs_natCast, km_Tf, km_tri_neg_nat, z_pow]
    ring_nf

/-- `(ε; Q)_∞·Θ″·(Σ_c (−1)^c ε^{c²} z^{2c}) = (Q)_∞·Σ_c (−1)^c ε^{c(c+1)/2} z^{2c}` for
`ε² = Q`. -/
lemma km_key_odd {ε : ZR K} (hε : IsTopologicallyNilpotent ε) (h2 : ε ^ 2 = Q) :
    (ε; Q)_∞ * Θ₀ * ∑' c, km_Vf ε c = (Q; Q)_∞ * ∑' c, km_Jf ε 2 c := by
  rw [(km_hasSum_Vf hε).tsum_eq, (km_hasSum_Jf hε 2).tsum_eq, h2, Θ₀,
    qPochhammerInf_eq_mul_sq ε hε, qPochhammerInf_eq_mul_sq (ε * z 2) hε,
    qPochhammerInf_eq_mul_sq (z (-2)) hε, h2, show ε * ε = Q by rw [← h2, sq],
    show ε * z 2 * ε = z 2 * Q by rw [← h2]; ring, mul_comm (z (-2)) ε]
  ring

/-- `(−Q; Q)_∞·Θ″·(Σ_c Q^{c(c+1)/2} z^{2c}) = (Q)_∞·Σ_c (−1)^c Q^{c(c+1)} z^{4c}`. -/
lemma km_key_even :
    (-Q; Q)_∞ * Θ₀ * ∑' c, km_Tf (K := K) c = (Q; Q)_∞ * ∑' c, km_Jf (Q ^ 2) 4 c := by
  have hQ2 : IsTopologicallyNilpotent (Q ^ 2 : ZR K) := isTopologicallyNilpotent_sq isTopNil_Q
  rw [km_hasSum_Tf.tsum_eq, (km_hasSum_Jf hQ2 4).tsum_eq, Θ₀]
  have e1 := qPochhammerInf_mul_neg (Q : ZR K) isTopNil_Q
  have e2 := qPochhammerInf_mul_neg (z 2 * Q : ZR K) isTopNil_Q
  have e3 := qPochhammerInf_mul_neg (z (-2) : ZR K) isTopNil_Q
  rw [mul_pow, z_pow, show ((2 : ℕ) : ℤ) * 2 = 4 by norm_num, mul_comm (z 4)] at e2
  rw [z_pow, show ((2 : ℕ) : ℤ) * -2 = -4 by norm_num] at e3
  rw [show (-(Q * z 2) : ZR K) = -(z 2 * Q) by ring]
  linear_combination ((Q; Q)_∞ * (-(z 2 * Q); Q)_∞ * (-z (-2); Q)_∞ * (z (-2); Q)_∞ *
    (z 2 * Q; Q)_∞) * e1 + (Q; Q)_∞ * (Q ^ 2; Q ^ 2)_∞ * (-z (-2); Q)_∞ * (z (-2); Q)_∞ * e2 +
    (Q; Q)_∞ * (Q ^ 2; Q ^ 2)_∞ * (Q ^ 2 * z 4; Q ^ 2)_∞ * e3

/-! ## Matching with `z⁻¹(ϑ_ρ − ϑ_{−ρ})` for `k = 3` -/

lemma km_resid {g F : ℤ → ZR K} {a : ZR K} (e : ℤ → ℤ) (he : Function.Injective e)
    (p : ℤ → Prop) [DecidablePred p] (hp : ∀ c, p c → ∃ j, e j = c) (hpe : ∀ j, p (e j))
    (hF : HasSum F a) (hg : ∀ j, g (e j) = F j) :
    HasSum (fun c ↦ if p c then g c else 0) a := by
  rw [← he.hasSum_iff fun c hc ↦ ?_]
  · convert hF using 1
    funext j
    simp only [Function.comp_apply, hpe, ↓reduceIte, hg]
  · refine ite_eq_right_iff.2 fun hpc ↦ ?_
    obtain ⟨j, hj⟩ := hp c hpc
    exact absurd ⟨j, hj⟩ hc

lemma km_tri_parity (c : ℤ) : ((c % 4 = 0 ∨ c % 4 = 3) → Even (km_tri c)) ∧
    ((c % 4 = 1 ∨ c % 4 = 2) → Odd (km_tri c)) := by
  have h := km_tri_two c
  obtain ⟨j, hj⟩ : ∃ j, c = 4 * j + c % 4 := ⟨c / 4, by omega⟩
  have h4 : c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3 := by omega
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · rw [← Int.even_natCast]
    rcases hc with hc | hc <;> rw [hc] at hj <;> subst hj
    · exact ⟨4 * j ^ 2 + j, by linarith⟩
    · exact ⟨(4 * j + 3) * (j + 1), by linarith⟩
  · rw [← Int.odd_natCast]
    rcases hc with hc | hc <;> rw [hc] at hj <;> subst hj
    · exact ⟨4 * j ^ 2 + 3 * j, by linarith⟩
    · exact ⟨4 * j ^ 2 + 5 * j + 1, by linarith⟩

lemma km_ι_X_pow (n : ℕ) : ι ((X : K⟦X⟧) ^ n) = (X : ZR K) ^ n := by rw [map_pow, ι_X]

lemma km_aE_cast (k : ℕ) (ρ j : ℤ) (hρ : |ρ| ≤ k) : ((aE k ρ j).toNat : ℤ) = aE k ρ j :=
  Int.toNat_of_nonneg ((abs_nonneg j).trans (aE_nonneg k ρ j hρ))

/-- The sum of the two series with `ε = s` and `ε = −s`. -/
lemma km_hasSum_I1 : HasSum (fun c ↦ km_Jf (X : ZR K) 2 c + km_Jf (-X) 2 c)
    (2 * (z (-1) * (ϑ 3 1 - ϑ 3 (-1)))) := by
  set g : ℤ → ZR K := fun c ↦ km_Jf (X : ZR K) 2 c + km_Jf (-X) 2 c
  have hA := (hasSum_ϑ (K := K) 3 1 (by norm_num)).mul_left (2 * z (-1))
  have hB := (hasSum_ϑ (K := K) 3 (-1) (by norm_num)).mul_left (-2 * z (-1))
  have hev : ∀ c, Even (km_tri c) → g c = 2 * (c.negOnePow : ZR K) * X ^ km_tri c * z (2 * c) :=
    fun c hc ↦ by simp only [g, km_Jf, hc.neg_pow]; ring
  have h1 := km_resid (g := g) (fun j ↦ -4 * j) (fun a b h ↦ by simpa using h)
    (fun c ↦ c % 4 = 0) (fun c hc ↦ ⟨-(c / 4), by omega⟩) (fun j ↦ by omega) hA fun j ↦ by
      have ht : km_tri (-4 * j) = 2 * (aE 3 1 j).toNat := by
        have := km_tri_two (-4 * j); have := km_aE_cast 3 1 j (by norm_num); rw [aE] at *
        push_cast at *; ring_nf at *; omega
      rw [hev _ ((km_tri_parity _).1 (Or.inl (by omega))), ht, km_ι_X_pow,
        Int.negOnePow_even _ ⟨-2 * j, by ring⟩]
      push_cast; simp only [mul_assoc, mul_left_comm (z (-1) : ZR K), ← z_add]; ring_nf
  have h2 := km_resid (g := g) (fun j ↦ -4 * j - 1) (fun a b h ↦ by simpa using h)
    (fun c ↦ c % 4 = 3) (fun c hc ↦ ⟨-((c + 1) / 4), by omega⟩) (fun j ↦ by omega) hB fun j ↦ by
      have ht : km_tri (-4 * j - 1) = 2 * (aE 3 (-1) j).toNat := by
        have := km_tri_two (-4 * j - 1); have := km_aE_cast 3 (-1) j (by norm_num); rw [aE] at *
        push_cast at *; ring_nf at *; omega
      rw [hev _ ((km_tri_parity _).1 (Or.inr (by omega))), ht, km_ι_X_pow,
        Int.negOnePow_odd _ ⟨-2 * j - 1, by ring⟩]
      push_cast; simp only [mul_assoc, mul_left_comm (z (-1) : ZR K), ← z_add]; ring_nf
  convert h1.add h2 using 1
  · funext c
    have h4 : c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3 := by omega
    rcases h4 with h | h | h | h
    · simp [h]
    · have ho := (km_tri_parity c).2 (Or.inl h)
      simp only [h, g, km_Jf, ho.neg_pow]; norm_num
    · have ho := (km_tri_parity c).2 (Or.inr h)
      simp only [h, g, km_Jf, ho.neg_pow]; norm_num
    · simp [h]
  · ring

/-- The difference of the two series with `ε = −s` and `ε = s`. -/
lemma km_hasSum_I3 : HasSum (fun c ↦ km_Jf (-X : ZR K) 2 c - km_Jf X 2 c)
    (2 * X * (z (-1) * (ϑ 3 3 - ϑ 3 (-3)))) := by
  set g : ℤ → ZR K := fun c ↦ km_Jf (-X : ZR K) 2 c - km_Jf X 2 c
  have hA := (hasSum_ϑ (K := K) 3 3 (by norm_num)).mul_left (2 * X * z (-1))
  have hB := (hasSum_ϑ (K := K) 3 (-3) (by norm_num)).mul_left (-2 * X * z (-1))
  have hod : ∀ c, Odd (km_tri c) →
      g c = -2 * (c.negOnePow : ZR K) * X ^ km_tri c * z (2 * c) :=
    fun c hc ↦ by simp only [g, km_Jf, hc.neg_pow]; ring
  have h1 := km_resid (g := g) (fun j ↦ 1 - 4 * j) (fun a b h ↦ by simpa using h)
    (fun c ↦ c % 4 = 1) (fun c hc ↦ ⟨(1 - c) / 4, by omega⟩) (fun j ↦ by omega) hA fun j ↦ by
      have ht : km_tri (1 - 4 * j) = 2 * (aE 3 3 j).toNat + 1 := by
        have := km_tri_two (1 - 4 * j); have := km_aE_cast 3 3 j (by norm_num); rw [aE] at *
        push_cast at *; ring_nf at *; omega
      rw [hod _ ((km_tri_parity _).2 (Or.inl (by omega))), ht, km_ι_X_pow,
        Int.negOnePow_odd _ ⟨-2 * j, by ring⟩, pow_succ, mul_assoc]
      push_cast; simp only [mul_assoc, mul_left_comm (z (-1) : ZR K), ← z_add]; ring_nf
  have h2 := km_resid (g := g) (fun j ↦ -2 - 4 * j) (fun a b h ↦ by simpa using h)
    (fun c ↦ c % 4 = 2) (fun c hc ↦ ⟨(-2 - c) / 4, by omega⟩) (fun j ↦ by omega) hB fun j ↦ by
      have ht : km_tri (-2 - 4 * j) = 2 * (aE 3 (-3) j).toNat + 1 := by
        have := km_tri_two (-2 - 4 * j); have := km_aE_cast 3 (-3) j (by norm_num); rw [aE] at *
        push_cast at *; ring_nf at *; omega
      rw [hod _ ((km_tri_parity _).2 (Or.inr (by omega))), ht, km_ι_X_pow,
        Int.negOnePow_even _ ⟨-1 - 2 * j, by ring⟩, pow_succ, mul_assoc]
      push_cast; simp only [mul_assoc, mul_left_comm (z (-1) : ZR K), ← z_add]; ring_nf
  convert h1.add h2 using 1
  · funext c
    have h4 : c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3 := by omega
    rcases h4 with h | h | h | h
    · have he := (km_tri_parity c).1 (Or.inl h)
      simp only [h, g, km_Jf, he.neg_pow]; norm_num
    · simp [h]
    · simp [h]
    · have he := (km_tri_parity c).1 (Or.inr h)
      simp only [h, g, km_Jf, he.neg_pow]; norm_num
  · ring

/-- The series with `q = Q²`, times `z`. -/
lemma km_hasSum_I2 : HasSum (fun c ↦ z 1 * km_Jf ((Q : ZR K) ^ 2) 4 c)
    (z (-1) * (ϑ 3 2 - ϑ 3 (-2))) := by
  set g : ℤ → ZR K := fun c ↦ z 1 * km_Jf ((Q : ZR K) ^ 2) 4 c
  have hA := (hasSum_ϑ (K := K) 3 2 (by norm_num)).mul_left (z (-1))
  have hB := (hasSum_ϑ (K := K) 3 (-2) (by norm_num)).mul_left (-z (-1))
  have hg : ∀ c, g c = (c.negOnePow : ZR K) * X ^ (4 * km_tri c) * z (4 * c + 1) := fun c ↦ by
    simp only [g, km_Jf, Q, ← pow_mul, z_add]; ring_nf
  have h1 := km_resid (g := g) (fun j ↦ -2 * j) (fun a b h ↦ by simpa using h)
    (fun c ↦ c % 2 = 0) (fun c hc ↦ ⟨-(c / 2), by omega⟩) (fun j ↦ by omega) hA fun j ↦ by
      have ht : 4 * km_tri (-2 * j) = 2 * (aE 3 2 j).toNat := by
        have := km_tri_two (-2 * j); have := km_aE_cast 3 2 j (by norm_num); rw [aE] at *
        push_cast at *; ring_nf at *; omega
      rw [hg, ht, km_ι_X_pow, Int.negOnePow_even _ ⟨-j, by ring⟩]
      push_cast; simp only [mul_assoc, mul_left_comm (z (-1) : ZR K), ← z_add]; ring_nf
  have h2 := km_resid (g := g) (fun j ↦ -2 * j - 1) (fun a b h ↦ by simpa using h)
    (fun c ↦ c % 2 = 1) (fun c hc ↦ ⟨-((c + 1) / 2), by omega⟩) (fun j ↦ by omega) hB fun j ↦ by
      have ht : 4 * km_tri (-2 * j - 1) = 2 * (aE 3 (-2) j).toNat := by
        have := km_tri_two (-2 * j - 1); have := km_aE_cast 3 (-2) j (by norm_num); rw [aE] at *
        push_cast at *; ring_nf at *; omega
      rw [hg, ht, km_ι_X_pow, Int.negOnePow_odd _ ⟨-j - 1, by ring⟩]
      push_cast; simp only [neg_mul, mul_assoc, mul_left_comm (z (-1) : ZR K), ← z_add]; ring_nf
  convert h1.add h2 using 1
  · funext c
    rcases Int.emod_two_eq_zero_or_one c with h | h <;> simp [h]
  · ring

/-! ## Theorem 152 for `k = 3` -/

/-- `ϑ₊(z) = Σ_m Q^{m²/2} z^{2m}` (`Q^{m²/2} = s^{m²}`). -/
noncomputable def km_thp : ZR K := ∑' m : ℤ, (X : ZR K) ^ (m.natAbs ^ 2) * z (2 * m)

/-- `ϑ₋(z) = Σ_m (−1)^m Q^{m²/2} z^{2m}`. -/
noncomputable def km_thm : ZR K := ∑' m : ℤ, (m.negOnePow : ZR K) * X ^ (m.natAbs ^ 2) * z (2 * m)

/-- `Σ_m Q^{m(m+1)/2} z^{2m+1}`. -/
noncomputable def km_tht : ZR K := ∑' m : ℤ, Q ^ km_tri m * z (2 * m + 1)

lemma km_Vf_negX (c : ℤ) : km_Vf (-X : ZR K) c = X ^ (c.natAbs ^ 2) * z (2 * c) := by
  have key : ∀ m : ℕ, ((-1 : ZR K) ^ m) * (-X) ^ (m ^ 2) = X ^ (m ^ 2) := fun m ↦ by
    have he : Even (m + m ^ 2) := by
      rw [show m + m ^ 2 = m * (m + 1) by ring]; exact Nat.even_mul_succ_self m
    rw [neg_pow (X : ZR K), ← mul_assoc, ← pow_add, he.neg_one_pow, one_mul]
  obtain ⟨m, rfl | rfl⟩ := c.eq_nat_or_neg
  · rw [km_Vf, Int.cast_negOnePow_natCast, Int.natAbs_natCast, key]
  · rw [km_Vf, Int.negOnePow_neg, Int.cast_negOnePow_natCast, Int.natAbs_neg,
      Int.natAbs_natCast, key]

lemma km_thp_eq : (km_thp : ZR K) = ∑' c, km_Vf (-X) c := by
  simp only [km_thp, km_Vf_negX]

lemma km_tht_eq : (km_tht : ZR K) = z 1 * ∑' c, km_Tf c := by
  rw [km_hasSum_Tf.tsum_eq, ← (km_hasSum_Tf.mul_left (z 1)).tsum_eq, km_tht]
  congr 1; funext c; rw [km_Tf, z_add]; ring

lemma km_negX_sq : (-X : ZR K) ^ 2 = Q := by rw [neg_sq]; rfl

/-- **Theorem 152 (k = 3)** (v158). The first row of the kernel for `k = 3`:
`𝒳_{1,1} = ((−s; Q)∞·ϑ₊ + (s; Q)∞·ϑ₋)/(2(Q)∞)`, `𝒳_{1,3} = ((−s; Q)∞·ϑ₊ − (s; Q)∞·ϑ₋)/(2s(Q)∞)`,
`𝒳_{1,2} = ((−Q; Q)∞/(Q)∞)·Σ_m Q^{m(m+1)/2} z^{2m+1}`.

Scope: in `K[z, z⁻¹][[s]]`, `K` a field with `2 ≠ 0`, `Q = s²`; `𝒳_{1,ρ} = Σ_κ Y_κ(1, ρ)H_κ/(Q)_κ`
is `km_Xk 3 1 ρ` (v151), `ϑ₊`, `ϑ₋` are `km_thp`, `km_thm`, the last sum `km_tht`; the formulas
are stated multiplied by the denominators. From `Θ″·𝒳_{1,ρ} = z⁻¹(ϑ_ρ − ϑ_{−ρ})` (Lemma P135,
`km_Θ₀_Xk`), Jacobi's triple product with `q = ±s` and `q = Q²`, and `Θ″ ≠ 0`, as in the
addendum (which uses (L1) of v156 for the last step).

[formalises: v158 Theorem 152 (k = 3)] -/
theorem theorem152_k3 (h2 : (2 : K) ≠ 0) :
    2 * (Q; Q)_∞ * km_Xk 3 1 1 = (-X; Q)_∞ * km_thp + (X; Q)_∞ * (km_thm : ZR K) ∧
    2 * X * (Q; Q)_∞ * km_Xk 3 1 3 = (-X; Q)_∞ * km_thp - (X; Q)_∞ * (km_thm : ZR K) ∧
    (Q; Q)_∞ * km_Xk 3 1 2 = (-Q; Q)_∞ * (km_tht : ZR K) := by
  have hX : IsTopologicallyNilpotent (X : ZR K) := isTopNil_X
  have hnX : IsTopologicallyNilpotent (-X : ZR K) := by
    simp
  have kp := km_key_odd hnX km_negX_sq
  have km := km_key_odd hX (rfl : (X : ZR K) ^ 2 = Q)
  rw [← show (km_thm : ZR K) = ∑' c, km_Vf X c from rfl] at km
  have hJ := (km_hasSum_Jf hX 2).summable.hasSum.add (km_hasSum_Jf hnX 2).summable.hasSum
  have hJ' := (km_hasSum_Jf hnX 2).summable.hasSum.sub (km_hasSum_Jf hX 2).summable.hasSum
  have I1 := km_hasSum_I1.unique hJ
  have I3 := km_hasSum_I3.unique hJ'
  rw [← km_thp_eq] at kp
  refine ⟨?_, ?_, ?_⟩ <;> refine mul_left_cancel₀ (km_Θ₀_ne_zero h2) ?_
  · rw [show Θ₀ * (2 * (Q; Q)_∞ * km_Xk 3 1 1) = 2 * (Q; Q)_∞ * (Θ₀ * km_Xk 3 1 1) by ring,
      km_Θ₀_Xk h2 3 1 le_rfl (by norm_num)]
    linear_combination (Q; Q)_∞ * I1 - kp - km
  · rw [show Θ₀ * (2 * X * (Q; Q)_∞ * km_Xk 3 1 3) = 2 * X * (Q; Q)_∞ * (Θ₀ * km_Xk 3 1 3) by
      ring, km_Θ₀_Xk h2 3 3 (by norm_num) (by norm_num)]
    linear_combination (Q; Q)_∞ * I3 - kp + km
  · have ke := km_key_even (K := K)
    have I2 := (km_hasSum_I2 (K := K)).unique ((km_hasSum_Jf
      (isTopologicallyNilpotent_sq isTopNil_Q) 4).summable.hasSum.mul_left (z 1))
    rw [show Θ₀ * ((Q; Q)_∞ * km_Xk 3 1 2) = (Q; Q)_∞ * (Θ₀ * km_Xk 3 1 2) by ring,
      km_Θ₀_Xk h2 3 2 (by norm_num) (by norm_num), km_tht_eq]
    linear_combination (Q; Q)_∞ * I2 - z 1 * ke

end MockTheta.KM
