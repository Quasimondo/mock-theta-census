module

public import MockTheta.Theorem213
public import Mathlib.Algebra.DualNumber
import Mathlib.Tactic
import RogersRamanujan.NumberTheory.QTheory.BinomialTheorem
import RogersRamanujan.Topology.Algebra.InfiniteSum.Nonarchimedean
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# Euler's identities differentiated: two classical sums with `𝔇`

With `Q = s²` and `𝔇′ = Σ_{i≥1} Qⁱ/(1 − Qⁱ)`:

* `Σ_j (−1)ʲ·j·Q^{j(j+1)/2}/(Q)_j = −(Q)∞·𝔇′` (Lemma P215 (b) of v200, second part), and
* `Σ_n n·Qⁿ/(Q)_n = 𝔇′/(Q)∞`.

They are the derivatives at `x = 1` of Euler's `(xQ; Q)∞ = Σ_j (−1)ʲQ^{j(j+1)/2}xʲ/(Q)_j` and
`1/(xQ; Q)∞ = Σ_n Qⁿxⁿ/(Q)_n`. Instead of a derivative, both identities of the library are
evaluated over the dual numbers `K[ε]/(ε²)` at `x = 1 + ε`, where `(1 + ε)ʲ = 1 + jε`, and the
coefficients of `ε` are compared.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.ZS

variable {K : Type*} [Field K]

/-! ## Dual numbers over `K[[s]]` -/

/-- `K[[s]] → (K[ε])[[s]]`. -/
noncomputable def ιD : K⟦X⟧ →+* (DualNumber K)⟦X⟧ :=
  PowerSeries.map (algebraMap K (DualNumber K))

/-- `ε` in `(K[ε])[[s]]`. -/
noncomputable def εD : (DualNumber K)⟦X⟧ := C DualNumber.eps

/-- The part without `ε`, coefficientwise. -/
noncomputable def fstD : (DualNumber K)⟦X⟧ →+* K⟦X⟧ :=
  PowerSeries.map (TrivSqZeroExt.fstHom K K K).toRingHom

/-- The coefficient of `ε`, coefficientwise. -/
noncomputable def sndD : (DualNumber K)⟦X⟧ →+ K⟦X⟧ where
  toFun f := mk fun n ↦ (coeff n f).snd
  map_zero' := by ext; simp
  map_add' f g := by ext; simp

lemma coeff_sndD (f : (DualNumber K)⟦X⟧) (n : ℕ) : coeff n (sndD f) = (coeff n f).snd := by
  simp [sndD]

lemma coeff_fstD (f : (DualNumber K)⟦X⟧) (n : ℕ) : coeff n (fstD f) = (coeff n f).fst := by
  simp [fstD]

lemma continuous_sndD : Continuous (sndD (K := K)) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  rw [ContinuousAt, PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const]
  intro d
  have := (PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const id (𝓝 x) x).mp
    tendsto_id d
  filter_upwards [this] with y hy
  simp only [id] at hy
  rw [coeff_sndD, coeff_sndD, hy]

lemma continuous_fstD : Continuous (fstD (K := K)) :=
  PowerSeries.DiscreteTopology.continuous_map

lemma εD_mul_εD : (εD : (DualNumber K)⟦X⟧) * εD = 0 := by
  rw [εD, ← map_mul, DualNumber.eps_mul_eps, map_zero]

@[simp] lemma coeff_ιD (a : K⟦X⟧) (n : ℕ) :
    coeff n (ιD a) = TrivSqZeroExt.inl (coeff n a) := by
  rw [ιD, coeff_map]; rfl

lemma ιD_X : (ιD (X : K⟦X⟧)) = X := by rw [ιD, map_X]

@[simp] lemma coeff_εD_mul (f : (DualNumber K)⟦X⟧) (n : ℕ) :
    coeff n (εD * f) = DualNumber.eps * coeff n f := by
  rw [εD, coeff_C_mul]

@[simp] lemma fstD_εD : fstD (εD : (DualNumber K)⟦X⟧) = 0 := by
  ext n; simp [coeff_fstD, εD, coeff_C]; split_ifs <;> rfl

/-- Every element is `a + ε·b`. -/
lemma decomp (f : (DualNumber K)⟦X⟧) : f = ιD (fstD f) + εD * ιD (sndD f) := by
  ext n <;> simp [coeff_fstD, coeff_sndD]

lemma fstD_decomp (a b : K⟦X⟧) : fstD (ιD a + εD * ιD b) = a := by
  ext n; simp [coeff_fstD]

lemma sndD_decomp (a b : K⟦X⟧) : sndD (ιD a + εD * ιD b) = b := by
  ext n; simp [coeff_sndD]

lemma fstD_ιD (a : K⟦X⟧) : fstD (ιD a) = a := by
  ext n; simp [coeff_fstD]

@[simp] lemma fstD_X : fstD (X : (DualNumber K)⟦X⟧) = X := by simp [fstD]

lemma continuous_ιD : Continuous (ιD (K := K)) := PowerSeries.DiscreteTopology.continuous_map

/-! ## `𝔇` as a sum of geometric series -/

/-- `Q^i/(1 − Q^i)` at `i + 1`, as the sum `Σ_{c≥1} Q^{(i+1)c}`. -/
noncomputable def gD (i : ℕ) : K⟦X⟧ := ∑' c : ℕ, X ^ (2 * ((i + 1) * (c + 1)))

lemma hasSum_gD (i : ℕ) :
    HasSum (fun c : ℕ ↦ (X : K⟦X⟧) ^ (2 * ((i + 1) * (c + 1)))) (gD i) :=
  (summable_of_dvd fun c ↦ pow_dvd_pow _ (by nlinarith)).hasSum

lemma gD_mul (i : ℕ) : (1 - (X : K⟦X⟧) ^ (2 * (i + 1))) * gD i = X ^ (2 * (i + 1)) := by
  have h := hasSum_gD (K := K) i
  have h1 := (hasSum_nat_add_iff' 1).mpr h
  have h2 := h.mul_left ((X : K⟦X⟧) ^ (2 * (i + 1)))
  have he : (fun c : ℕ ↦ (X : K⟦X⟧) ^ (2 * (i + 1)) * X ^ (2 * ((i + 1) * (c + 1)))) =
      fun c ↦ X ^ (2 * ((i + 1) * (c + 1 + 1))) :=
    funext fun c ↦ by rw [← pow_add]; congr 1; ring
  rw [he] at h2
  have := h2.unique h1
  simp only [range_one, sum_singleton, zero_add] at this
  linear_combination -this

lemma hasSum_frakD : HasSum (gD (K := K)) frakD := by
  have hs : Summable (fun p : ℕ × ℕ ↦ (X : K⟦X⟧) ^ (2 * ((p.1 + 1) * (p.2 + 1)))) :=
    summable_of_dvd' tendsto_add_cofinite fun p ↦ pow_dvd_pow _ (by nlinarith)
  exact hs.hasSum.prod_fiberwise fun i ↦ hasSum_gD i

/-- `Σ_{i<n} Q^{i+1}/(1 − Q^{i+1})`. -/
noncomputable def Dn (n : ℕ) : K⟦X⟧ := ∑ i ∈ range n, gD i

/-! ## Euler's product at `x = 1 + ε` -/

/-- `(1 + ε)·Q`. -/
noncomputable def aε : (DualNumber K)⟦X⟧ := (1 + εD) * X ^ 2

lemma ιD_poch (n : ℕ) :
    ιD (((X : K⟦X⟧) ^ 2; X ^ 2)_n) = ((X : (DualNumber K)⟦X⟧) ^ 2; X ^ 2)_n := by
  rw [map_qPochhammer, map_pow, ιD_X]

lemma poch_aε (n : ℕ) : ((aε : (DualNumber K)⟦X⟧); X ^ 2)_n =
    ιD (((X : K⟦X⟧) ^ 2; X ^ 2)_n) - εD * ιD (((X : K⟦X⟧) ^ 2; X ^ 2)_n * Dn n) := by
  induction n with
  | zero => simp [Dn]
  | succ n ih =>
    rw [qPochhammer_succ', qPochhammer_succ', ih]
    simp only [Dn, sum_range_succ]
    have hg := congrArg ιD (gD_mul (K := K) n)
    simp only [map_mul, map_sub, map_add, map_one, map_pow, ιD_X] at hg ⊢
    set P := ιD (((X : K⟦X⟧) ^ 2; X ^ 2)_n)
    set D := ιD (∑ i ∈ range n, gD (K := K) i)
    unfold aε
    linear_combination (εD * P) * hg + (P * D * X ^ (2 * (n + 1))) * εD_mul_εD (K := K)

lemma isTN_X2 : IsTopologicallyNilpotent ((X : (DualNumber K)⟦X⟧) ^ 2) := by simp

lemma sndD_poch_aε_inf :
    sndD (((aε : (DualNumber K)⟦X⟧); X ^ 2)_∞) = -(PQ * frakD) := by
  have h1 := tendsto_qPochhammer_qPochhammerInf (a := (aε : (DualNumber K)⟦X⟧)) isTN_X2
  have h2 := (continuous_sndD.tendsto _).comp h1
  have h3 : Tendsto (fun n ↦ sndD (((aε : (DualNumber K)⟦X⟧); X ^ 2)_n)) atTop
      (𝓝 (-(PQ * frakD))) := by
    have e : ∀ n, sndD (((aε : (DualNumber K)⟦X⟧); X ^ 2)_n) =
        -(((X : K⟦X⟧) ^ 2; X ^ 2)_n * Dn n) := fun n ↦ by
      have : ∀ a b : K⟦X⟧, ιD a - εD * ιD b = ιD a + εD * ιD (-b) := fun a b ↦ by
        rw [map_neg]; ring
      rw [poch_aε, this, sndD_decomp]
    simp_rw [e]
    refine Tendsto.neg (Tendsto.mul ?_ hasSum_frakD.tendsto_sum_nat)
    exact tendsto_qPochhammer_qPochhammerInf (by simp)
  exact tendsto_nhds_unique h2 h3

lemma fstD_poch_aε_inf : fstD (((aε : (DualNumber K)⟦X⟧); X ^ 2)_∞) = PQ := by
  rw [map_qPochhammerInf (fstD (K := K)) continuous_fstD _ isTN_X2, aε]
  simp [PQ]

/-- `((1 + ε)Q; Q)∞ = (Q)∞ − ε·(Q)∞·𝔇`. -/
lemma poch_aε_inf : ((aε : (DualNumber K)⟦X⟧); X ^ 2)_∞ =
    ιD PQ + εD * ιD (-(PQ * frakD)) := by
  conv_lhs => rw [decomp (((aε : (DualNumber K)⟦X⟧); X ^ 2)_∞)]
  rw [fstD_poch_aε_inf, sndD_poch_aε_inf]

lemma one_add_εD_pow (k : ℕ) :
    ((1 + εD : (DualNumber K)⟦X⟧)) ^ k = 1 + (k : (DualNumber K)⟦X⟧) * εD := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]; push_cast
    linear_combination (k : (DualNumber K)⟦X⟧) * εD_mul_εD (K := K)

lemma bInv_ιD_poch (k : ℕ) :
    bInv (((X : (DualNumber K)⟦X⟧) ^ 2; X ^ 2)_k) = ιD (Pinv k) := by
  rw [← ιD_poch]
  exact bInv_eq_of_mul_eq_one (by rw [← map_mul, poch_mul_Pinv, map_one])

/-! ## The two identities -/

/-- Euler: `Σ_j (−1)ʲ·Q^{j(j+1)/2}/(Q)_j = (Q)∞`, with `Q^{j(j+1)/2} = s^{2j + 2·C(j, 2)}`. -/
theorem hasSum_euler : HasSum (fun k : ℕ ↦
    (-1 : K⟦X⟧) ^ k * X ^ (2 * k + 2 * k.choose 2) * Pinv k) PQ := by
  have h := hasSum_qPochhammerInf (R := K⟦X⟧) (X ^ 2) (q := X ^ 2) (by simp)
  rw [← PQ] at h
  convert h using 1
  funext k
  rw [qPochhammerInfInner, bInv_poch_X, neg_pow, pow_add, pow_mul, pow_mul, ← pow_mul]
  ring

/-- `Σ_j (−1)ʲ·j·Q^{j(j+1)/2}/(Q)_j = −(Q)∞·𝔇`, with `Q^{j(j+1)/2} = s^{2j + 2·C(j, 2)}`. -/
theorem hasSum_euler_deriv : HasSum (fun k : ℕ ↦
    (k : K⟦X⟧) * (-1) ^ k * X ^ (2 * k + 2 * k.choose 2) * Pinv k) (-(PQ * frakD)) := by
  have h := (hasSum_qPochhammerInf (aε : (DualNumber K)⟦X⟧) isTN_X2).map sndD continuous_sndD
  rw [sndD_poch_aε_inf] at h
  convert h using 1
  funext k
  simp only [Function.comp_apply, qPochhammerInfInner, bInv_ιD_poch]
  have e : ιD (Pinv k) * ((-aε) ^ k * ((X : (DualNumber K)⟦X⟧) ^ 2) ^ k.choose 2) =
      ιD (Pinv k * (-1) ^ k * X ^ (2 * k + 2 * k.choose 2)) +
      εD * ιD ((k : K⟦X⟧) * (-1) ^ k * X ^ (2 * k + 2 * k.choose 2) * Pinv k) := by
    rw [aε, show -((1 + εD) * (X : (DualNumber K)⟦X⟧) ^ 2) = (-1) * (1 + εD) * X ^ 2 by ring,
      mul_pow, mul_pow, one_add_εD_pow]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, ιD_X]
    ring
  rw [e, sndD_decomp]

/-- Euler's `Σ_n Qⁿ/(Q)_n = 1/(Q)∞` differentiated: `Σ_n n·Qⁿ/(Q)_n = 𝔇/(Q)∞`. -/
theorem hasSum_euler_inv_deriv : HasSum (fun n : ℕ ↦
    (n : K⟦X⟧) * X ^ (2 * n) * Pinv n) (frakD * bInv PQ) := by
  have h := (hasSum_bInv_qPochhammerInf (aε : (DualNumber K)⟦X⟧) (X ^ 2) (by simp [aε])
    isTN_X2).map sndD continuous_sndD
  have hb : bInv (((aε : (DualNumber K)⟦X⟧); X ^ 2)_∞) =
      ιD (bInv PQ) + εD * ιD (frakD * bInv PQ) := by
    rw [poch_aε_inf]
    apply bInv_eq_of_mul_eq_one
    have h1 := congrArg ιD (PQ_mul_bInv (K := K))
    simp only [map_mul, map_neg, map_one] at h1 ⊢
    linear_combination (1 + εD * ιD frakD - εD * ιD frakD) * h1 -
      (ιD PQ * ιD frakD * ιD frakD * ιD (bInv PQ)) * εD_mul_εD (K := K)
  rw [hb, sndD_decomp] at h
  convert h using 1
  funext n
  simp only [Function.comp_apply, bInv_ιD_poch]
  have e : ιD (Pinv n) * (aε : (DualNumber K)⟦X⟧) ^ n =
      ιD (Pinv n * X ^ (2 * n)) + εD * ιD ((n : K⟦X⟧) * X ^ (2 * n) * Pinv n) := by
    rw [aε, mul_pow, one_add_εD_pow]
    simp only [map_mul, map_pow, map_natCast, ιD_X]
    ring
  rw [e, sndD_decomp]

/-- **Lemma P215 (b)** of v200: `Σ_j (−1)ʲQ^{j(j+1)/2}/(Q)_j = (Q)∞` and
`Σ_j (−1)ʲ·j·Q^{j(j+1)/2}/(Q)_j = −(Q)∞·𝔇(Q)`. The second is the derivative of Euler's
`(xQ; Q)∞ = Σ_j (−1)ʲQ^{j(j+1)/2}xʲ/(Q)_j` at `x = 1`, taken over the dual numbers.

Scope: in `K[[s]]` (`K` any field), `Q = s²`, `Q^{j(j+1)/2}` written `s^{2j + 2·C(j, 2)}`,
`1/(Q)_j` as `Pinv j`, `𝔇 = frakD`; the whole of (b).

[formalises: v200 Lemma P215 (b)] -/
theorem lemmaP215_b :
    HasSum (fun k : ℕ ↦ (-1 : K⟦X⟧) ^ k * X ^ (2 * k + 2 * k.choose 2) * Pinv k) PQ ∧
    HasSum (fun k : ℕ ↦
      (k : K⟦X⟧) * (-1) ^ k * X ^ (2 * k + 2 * k.choose 2) * Pinv k) (-(PQ * frakD)) :=
  ⟨hasSum_euler, hasSum_euler_deriv⟩

end MockTheta.ZS
