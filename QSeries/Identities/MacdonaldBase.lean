module

public import QSeries.Identities.MacdonaldEval
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic

/-!
# The Macdonald identity of type `Cₙ`

Base change along a ring homomorphism `φ : K →+* L` commutes with both sides, so the identity
`(p; p)∞^{n(n−1)} Lc = Wc` (proved in `MacdonaldEval` when `K` contains a primitive `(2n+2)`-th
root of unity) holds over every field of characteristic zero (`macdonald_Cn`), by passing to the
algebraic closure.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped PowerSeries.DiscreteTopology QTheory

namespace QSeries.Macdonald

variable {n : ℕ} {K L : Type*} [Field K] [Field L]

/-- Base change of the coefficients along `φ`. -/
noncomputable def bc (φ : K →+* L) : MS n K →+* MS n L :=
  PowerSeries.map (AddMonoidAlgebra.mapRingHom (Fin n → ℤ) φ)

lemma ac_bc (φ : K →+* L) (l : Fin n → ℤ) (F : MS n K) :
    ac l (bc φ F) = PowerSeries.map φ (ac l F) := by
  ext d
  simp [coeff_ac, bc]

lemma bc_xm (φ : K →+* L) (m : Fin n → ℤ) : bc φ (xm m : MS n K) = xm m := by
  simp [bc, xm]

lemma bc_sc (φ : K →+* L) (c : K⟦X⟧) : bc φ (sc c : MS n K) = sc (PowerSeries.map φ c) := by
  refine ac_ext fun l ↦ ?_
  rw [ac_bc, ac_sc, ac_sc]
  split_ifs <;> simp

lemma bc_X (φ : K →+* L) : bc φ (X : MS n K) = X := PowerSeries.map_X _

lemma continuous_bc (φ : K →+* L) : Continuous (bc φ : MS n K → MS n L) :=
  PowerSeries.DiscreteTopology.continuous_map

lemma bc_thq (φ : K →+* L) {r : ℕ} (hr : 0 < r) (j : ℕ) (ε : Kˣ) (v : Fin n → ℤ) :
    bc φ (thq r j ε v : MS n K) = thq r j (Units.map φ.toMonoidHom ε) v := by
  have hq : IsTopologicallyNilpotent ((X : MS n K) ^ r) :=
    (PowerSeries.DiscreteTopology.isTopologicallyNilpotent_X_pow r).2 hr.ne'
  rw [thq, thq, map_mul, map_mul, map_qPochhammerInf _ (continuous_bc φ) _ hq,
    map_qPochhammerInf _ (continuous_bc φ) _ hq, map_qPochhammerInf _ (continuous_bc φ) _ hq,
    map_pow, bc_X]
  simp [ta, tb, bc_sc, bc_xm]

lemma units_map_neg_one (φ : K →+* L) : Units.map φ.toMonoidHom (-1 : Kˣ) = -1 := by
  ext; simp

lemma bc_th (φ : K →+* L) (v : Fin n → ℤ) : bc φ (th v : MS n K) = th v := by
  rw [th, th, bc_thq φ one_pos, map_one]

lemma bc_fc (φ : K →+* L) (j : ℕ) (i : Fin n) : bc φ (fc j i : MS n K) = fc j i := by
  rw [fc, fc, map_sub, map_mul, map_mul, bc_xm, bc_xm, bc_thq φ (Nat.succ_pos _),
    bc_thq φ (Nat.succ_pos _), units_map_neg_one]

lemma bc_Lc (φ : K →+* L) : bc φ (Lc n K) = Lc n L := by
  rw [Lc, Lc, RingHom.map_det]
  congr 1
  ext i j
  simp [bc_fc]

lemma bc_Wc (φ : K →+* L) : bc φ (Wc n K) = Wc n L := by
  simp [Wc, Af, Bf, map_prod, bc_xm, bc_th]

lemma map_qp_X (φ : K →+* L) : PowerSeries.map φ ((X : K⟦X⟧); X)_∞ = ((X : L⟦X⟧); X)_∞ := by
  have hq : IsTopologicallyNilpotent (X : K⟦X⟧) :=
    PowerSeries.DiscreteTopology.isTopologicallyNilpotent_X
  rw [map_qPochhammerInf (PowerSeries.map φ) PowerSeries.DiscreteTopology.continuous_map _ hq,
    map_X]

/-- **The Macdonald identity of type `Cₙ`** (Rosengren–Schlosser, Prop. 6.1, case `Cₙ`):
`(p; p)∞^{n(n−1)} det(fc) = ∏ᵢ xᵢ⁻¹ Θ(xᵢ²) ∏_{i<k} xᵢ⁻¹ Θ(xᵢx_k) Θ(xᵢ/x_k)`. -/
theorem macdonald_Cn [CharZero K] : sc (((X : K⟦X⟧); X)_∞ ^ (n * (n - 1))) * Lc n K = Wc n K := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Lc, Wc]
  set M := AlgebraicClosure K
  have : NeZero ((2 * n + 2 : ℕ) : K) := ⟨Nat.cast_ne_zero.2 (by omega)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot M (2 * n + 2)
  have hu : IsPrimitiveRoot ((hζ.isUnit (by omega)).unit : M) (2 * n + 2) := by simpa using hζ
  have h := macdonald_Cn_of_root hn _ hu
  set φ := algebraMap K M
  rw [← bc_Lc φ, ← bc_Wc φ, ← map_qp_X φ, ← map_pow, ← bc_sc, ← map_mul] at h
  refine ac_ext fun l ↦ ?_
  have := congrArg (ac l) h
  rw [ac_bc, ac_bc] at this
  ext d
  have := congrArg (coeff d) this
  exact φ.injective (by simpa [coeff_map] using this)

/-! ### The form of Rosengren–Schlosser -/

/-- `θ(a; p^r) = (a; p^r)∞ (p^r/a; p^r)∞` with `a = ε p^j x^v`. -/
noncomputable def thr (r j : ℕ) (ε : Kˣ) (v : Fin n → ℤ) : MS n K :=
  (ta j ε v; (X : MS n K) ^ r)_∞ * (tb r j ε v; X ^ r)_∞

lemma sc_qp_X_pow (r : ℕ) (hr : 0 < r) :
    (sc ((X : K⟦X⟧) ^ r; X ^ r)_∞ : MS n K) = ((X : MS n K) ^ r; X ^ r)_∞ := by
  have hq : IsTopologicallyNilpotent ((X : K⟦X⟧) ^ r) :=
    (PowerSeries.DiscreteTopology.isTopologicallyNilpotent_X_pow r).2 hr.ne'
  rw [map_qPochhammerInf (sc : K⟦X⟧ →+* MS n K) PowerSeries.DiscreteTopology.continuous_map _ hq,
    map_pow, sc_X]

lemma thq_eq (r j : ℕ) (hr : 0 < r) (ε : Kˣ) (v : Fin n → ℤ) :
    (thq r j ε v : MS n K) = sc ((X : K⟦X⟧) ^ r; X ^ r)_∞ * thr r j ε v := by
  rw [thq, thr, sc_qp_X_pow r hr, mul_assoc]

/-- The entry `x_i^{j−n−1} θ(−p^j x_i^N; p^N) − x_i^{n+1−j} θ(−p^j x_i^{−N}; p^N)`. -/
noncomputable def fcR (j : ℕ) (i : Fin n) : MS n K :=
  xm (((j : ℤ) - n - 1) • Pi.single i 1) * thr (NN n) j (-1) ((NN n : ℤ) • Pi.single i 1) -
    xm (((n : ℤ) + 1 - j) • Pi.single i 1) * thr (NN n) j (-1) (-((NN n : ℤ) • Pi.single i 1))

variable (n K) in
/-- `W_{Cₙ}(x) = ∏ᵢ xᵢ⁻¹ θ(xᵢ²; p) ∏_{i<k} xᵢ⁻¹ θ(xᵢx_k; p) θ(xᵢ/x_k; p)`. -/
noncomputable def WR : MS n K :=
  (∏ i, xm (-Pi.single i 1) * thr 1 0 1 ((2 : ℤ) • Pi.single i 1)) *
    ∏ i, ∏ k ∈ Ioi i, xm (-Pi.single i 1) * thr 1 0 1 (Pi.single i 1 + Pi.single k 1) *
      thr 1 0 1 (Pi.single i 1 - Pi.single k 1)

lemma Lc_eq : Lc n K = sc (((X : K⟦X⟧) ^ NN n; X ^ NN n)_∞ ^ n) *
    (Matrix.of fun i j : Fin n ↦ (fcR ((j : ℕ) + 1) i : MS n K)).det := by
  have e : (Matrix.of fun i j : Fin n ↦ (fc ((j : ℕ) + 1) i : MS n K)) =
      Matrix.of fun i j : Fin n ↦ sc ((X : K⟦X⟧) ^ NN n; X ^ NN n)_∞ *
        (Matrix.of fun i j : Fin n ↦ (fcR ((j : ℕ) + 1) i : MS n K)) i j := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.of_apply, fc, fcR, thq_eq _ _ (Nat.succ_pos _)]
    ring
  rw [Lc, e, Matrix.det_mul_row, Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_pow]

lemma Wc_eq : Wc n K = sc (((X : K⟦X⟧); X)_∞ ^ (n * n)) * WR n K := by
  have hp : ((X : K⟦X⟧); X)_∞ = ((X : K⟦X⟧) ^ 1; X ^ 1)_∞ := by rw [pow_one]
  have h2 : ∑ i : Fin n, 2 * #(Ioi i) = n * (n - 1) := by rw [← Finset.mul_sum, sum_card_Ioi]
  have hn : n * n = n + ∑ i : Fin n, 2 * #(Ioi i) := by
    rw [h2]; rcases n with _ | n <;> simp; ring
  set c : MS n K := sc ((X : K⟦X⟧); X)_∞
  have hA : ∏ i : Fin n, Af i = c ^ n * ∏ i, xm (-Pi.single i 1) *
      thr 1 0 1 ((2 : ℤ) • Pi.single i 1) := by
    rw [show c ^ n = ∏ _i : Fin n, c by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Af, th, thq_eq 1 0 one_pos, ← hp]; ring
  have hB : ∀ i : Fin n, ∏ k ∈ Ioi i, Bf i k = c ^ (2 * #(Ioi i)) * ∏ k ∈ Ioi i,
      xm (-Pi.single i 1) * thr 1 0 1 (Pi.single i 1 + Pi.single k 1) *
        thr 1 0 1 (Pi.single i 1 - Pi.single k 1) := by
    intro i
    rw [pow_mul, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [Bf, th, th, thq_eq 1 0 one_pos, thq_eq 1 0 one_pos, ← hp]; ring
  rw [Wc, WR, hA, Finset.prod_congr rfl fun i _ ↦ hB i,
    Finset.prod_mul_distrib (f := fun i ↦ c ^ (2 * #(Ioi i))), Finset.prod_pow_eq_pow_sum,
    map_pow, hn, pow_add]
  ring

/-- **The Macdonald identity of type `Cₙ`** in the form of Rosengren–Schlosser, Prop. 6.1:
`(p^N; p^N)∞ⁿ det(x_i^{j−n−1} θ(−p^j x_i^N; p^N) − x_i^{n+1−j} θ(−p^j x_i^{−N}; p^N))
= (p; p)∞ⁿ ∏ᵢ xᵢ⁻¹ θ(xᵢ²; p) ∏_{i<k} xᵢ⁻¹ θ(xᵢx_k; p) θ(xᵢ/x_k; p)`, `N = 2n + 2`. -/
theorem macdonald_Cn_RS [CharZero K] :
    sc (((X : K⟦X⟧) ^ NN n; X ^ NN n)_∞ ^ n) *
        (Matrix.of fun i j : Fin n ↦ (fcR ((j : ℕ) + 1) i : MS n K)).det =
      sc (((X : K⟦X⟧); X)_∞ ^ n) * WR n K := by
  have h := macdonald_Cn (n := n) (K := K)
  rw [Lc_eq, Wc_eq] at h
  have hq : (((X : K⟦X⟧); X)_∞ ^ (n * (n - 1))) ≠ 0 := by
    refine pow_ne_zero _ fun h0 ↦ ?_
    have := congrArg constantCoeff h0
    rw [← qk_one, constantCoeff_qk one_pos one_pos, map_zero] at this
    exact one_ne_zero this
  have hnn : n * n = n * (n - 1) + n := by rcases n with _ | n <;> simp; ring
  refine ac_ext fun l ↦ mul_left_cancel₀ hq ?_
  have := congrArg (ac l) h
  rw [← mul_assoc, ← map_mul, ac_sc_mul, ac_sc_mul, hnn, pow_add ((X : K⟦X⟧); X)_∞] at this
  rw [ac_sc_mul, ac_sc_mul]
  linear_combination this

end QSeries.Macdonald
