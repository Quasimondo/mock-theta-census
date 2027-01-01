module

public import QSeries.Identities.RogersSzego
public import RogersRamanujan.NumberTheory.QTheory.BinomialTheorem
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import RogersRamanujan.Topology.Algebra.InfiniteSum.Nonarchimedean
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import RogersRamanujan.NumberTheory.QTheory.Nonarchimedean

/-!
# The quotient `(βtz)∞(βt/z)∞/((tz)∞(t/z)∞)` in the continuous q-Hermite basis

For a unit `z = ζ` and the continuous q-Hermite polynomials `H_κ = qHermite Q ζ κ`:

`(βtz; Q)∞(βt/z; Q)∞/((tz; Q)∞(t/z; Q)∞)`
`  = Σ_κ (H_κ/(Q)_κ)·t^κ·Σ_k (−β)ᵏQ^{k(k−1)/2}(β; Q)_{κ+k}t^{2k}/(Q)_k`,

the limit of Rogers' connection formula between continuous q-ultraspherical polynomials in which
the second parameter is `0`.

* `sum_antidiagonal_qBinomial_mul`: the identity for the coefficient of `t^N`, in any commutative
  ring in which every `(Q; Q)_n` is a unit, for every `β`:
  `Σ_{a+b=N} (β)_a(β)_b zᵃz^{−b}/((Q)_a(Q)_b)`
  `= Σ_{κ+2k=N} (H_κ/(Q)_κ)(−β)ᵏQ^{k(k−1)/2}(β)_{κ+k}/(Q)_k`.
* `hasSum_qHermite_connection`: the product form, in a complete strongly nonarchimedean ring with
  `Q`, `tz`, `t/z` topologically nilpotent, as a sum over the powers `t^N`.

The proof of the coefficient identity: for a polynomial variable `β`, both sides `F` of the
identity (as power series in `t`) satisfy `F(β) = (1 − βt(z + z⁻¹) + β²t²)F(Qβ)` (for the right
side by a five-term identity and the recurrence of `H_κ`) and agree at `β = 0`; a polynomial with
`p(β) = p(Qβ)`, `p(0) = 0` vanishes since `1 − Qᵐ` is a unit. The product form follows from the
q-binomial theorem of RogersRamanujan applied twice.

Not covered: the statement as a double sum over `(κ, k)` (it is grouped by the power of `t`).
-/

@[expose] public section

open Finset
open scoped QTheory Polynomial

namespace QSeries.Identities.QHermiteConnection

variable {S : Type*} [CommRing S]

/-- `Q` as a constant polynomial. -/
noncomputable def cq (Q : S) : S[X] := Polynomial.C Q

/-- `β ↦ Qβ`. -/
noncomputable def sg (Q : S) : S[X] →+* S[X] := Polynomial.compRingHom (cq Q * Polynomial.X)

/-- `1/(Q)_n`. -/
noncomputable def iq (Q : S) (n : ℕ) : S[X] := Polynomial.C (bInv (Q; Q)_n)

/-- `(β)_a/(Q)_a`. -/
noncomputable def ee (Q : S) (a : ℕ) : S[X] := iq Q a * (Polynomial.X; cq Q)_a

/-- `A(κ, k) = (−β)ᵏQ^{k(k−1)/2}(β)_{κ+k}/(Q)_k`. -/
noncomputable def Ak (Q : S) (κ k : ℕ) : S[X] :=
  (-Polynomial.X) ^ k * cq Q ^ (k.choose 2) * (Polynomial.X; cq Q)_(κ + k) * iq Q k

variable {Q : S}

lemma sg_C (c : S) : sg Q (Polynomial.C c) = Polynomial.C c := by simp [sg]

lemma sg_q : sg Q (cq Q) = cq Q := sg_C _

lemma sg_iq (n : ℕ) : sg Q (iq Q n) = iq Q n := sg_C _

lemma sg_X : sg Q Polynomial.X = cq Q * Polynomial.X := by simp [sg]

lemma sg_poch (n : ℕ) : sg Q (Polynomial.X; cq Q)_n = (cq Q * Polynomial.X; cq Q)_n := by
  rw [map_qPochhammer, sg_X, sg_q]

lemma bInv_succ (hQ : ∀ n, IsUnit (Q; Q)_n) (n : ℕ) :
    bInv (Q; Q)_(n + 1) * (1 - Q ^ (n + 1)) = bInv (Q; Q)_n := by
  have e : (Q; Q)_(n + 1) = (Q; Q)_n * (1 - Q ^ (n + 1)) := by
    rw [qPochhammer_succ', ← pow_succ']
  calc bInv (Q; Q)_(n + 1) * (1 - Q ^ (n + 1))
      = bInv (Q; Q)_(n + 1) * (1 - Q ^ (n + 1)) * ((Q; Q)_n * bInv (Q; Q)_n) := by
        rw [(hQ n).mul_bInv_cancel, mul_one]
    _ = bInv (Q; Q)_(n + 1) * (Q; Q)_(n + 1) * bInv (Q; Q)_n := by rw [e]; ring
    _ = _ := by rw [(hQ _).bInv_mul_cancel, one_mul]

lemma iq_succ (hQ : ∀ n, IsUnit (Q; Q)_n) (n : ℕ) :
    iq Q (n + 1) * (1 - cq Q ^ (n + 1)) = iq Q n := by
  rw [iq, iq, cq, ← map_pow, ← map_one Polynomial.C, ← map_sub, ← map_mul, bInv_succ hQ]

lemma iq_zero : iq Q 0 = 1 := by simp [iq]

lemma poch_succ (a : ℕ) : (Polynomial.X; cq Q)_(a + 1) =
    (1 - Polynomial.X) * (cq Q * Polynomial.X; cq Q)_a := by
  rw [qPochhammer_succ, mul_comm Polynomial.X]

lemma poch_succ' (a : ℕ) : (cq Q * Polynomial.X; cq Q)_(a + 1) =
    (cq Q * Polynomial.X; cq Q)_a * (1 - Polynomial.X * cq Q ^ (a + 1)) := by
  rw [qPochhammer_succ']; ring

lemma ee_succ (hQ : ∀ n, IsUnit (Q; Q)_n) (a : ℕ) :
    ee Q (a + 1) = sg Q (ee Q (a + 1)) - Polynomial.X * sg Q (ee Q a) := by
  simp only [ee, map_mul, sg_iq, sg_poch]
  rw [poch_succ, poch_succ', ← iq_succ hQ a]
  ring

/-- The five-term identity, `k + 1`. -/
lemma five (hQ : ∀ n, IsUnit (Q; Q)_n) (κ k : ℕ) : Ak Q κ (k + 1) =
    sg Q (Ak Q κ (k + 1)) + Polynomial.X ^ 2 * sg Q (Ak Q κ k)
    - Polynomial.X * (1 - cq Q ^ κ) * sg Q (Ak Q (κ - 1) (k + 1))
    - Polynomial.X * sg Q (Ak Q (κ + 1) k) := by
  simp only [Ak, map_mul, map_pow, map_neg, sg_iq, sg_poch, sg_q, sg_X]
  have hc : (k + 1).choose 2 = k.choose 2 + k := by
    rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring
  have hi := iq_succ hQ k
  rcases κ with _ | κ
  · simp only [pow_zero, sub_self, mul_zero, zero_mul, sub_zero, zero_add]
    rw [hc, show 0 + 1 + k = k + 1 by ring, poch_succ, poch_succ', ← hi]
    ring
  · rw [show κ + 1 - 1 = κ by omega, hc, show κ + 1 + (k + 1) = (κ + 1 + k) + 1 by ring,
      show κ + (k + 1) = κ + 1 + k by ring, show κ + 1 + 1 + k = (κ + 1 + k) + 1 by ring,
      poch_succ, poch_succ', ← hi]
    ring

/-- The five-term identity, `k = 0`. -/
lemma five0 (κ : ℕ) : Ak Q κ 0 = sg Q (Ak Q κ 0) -
    Polynomial.X * (1 - cq Q ^ κ) * sg Q (Ak Q (κ - 1) 0) := by
  simp only [Ak, map_mul, sg_iq, sg_poch, pow_zero, one_mul, add_zero, Nat.choose_zero_succ]
  rcases κ with _ | κ
  · simp
  · rw [show κ + 1 - 1 = κ by omega, poch_succ, poch_succ']
    ring

/-! ## The left side -/

/-- `ζ + ζ⁻¹`. -/
noncomputable def zeta (ζ : Sˣ) : S[X] := Polynomial.C ((ζ : S) + ↑ζ⁻¹)

/-- `Σ_a (β)_a wᵃtᵃ/(Q)_a`. -/
noncomputable def uu (Q : S) (w : Sˣ) : PowerSeries S[X] :=
  PowerSeries.mk fun a ↦ ee Q a * Polynomial.C ((w : S) ^ a)

lemma coeff_one_sub (c : S[X]) (g : PowerSeries S[X]) (n : ℕ) :
    PowerSeries.coeff (n + 1) ((1 - PowerSeries.C c * PowerSeries.X) * g) =
      PowerSeries.coeff (n + 1) g - c * PowerSeries.coeff n g := by
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]

lemma coeff_one_sub0 (c : S[X]) (g : PowerSeries S[X]) :
    PowerSeries.coeff 0 ((1 - PowerSeries.C c * PowerSeries.X) * g) = PowerSeries.coeff 0 g := by
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
    mul_zero, sub_zero]

variable {ζ : Sˣ}

lemma uu_rec (hQ : ∀ n, IsUnit (Q; Q)_n) (w : Sˣ) : uu Q w =
    (1 - PowerSeries.C (Polynomial.X * Polynomial.C (w : S)) * PowerSeries.X) *
      PowerSeries.map (sg Q) (uu Q w) := by
  refine PowerSeries.ext fun n ↦ ?_
  rcases n with _ | a
  · rw [coeff_one_sub0, PowerSeries.coeff_map]
    simp [uu, ee, iq_zero]
  · rw [coeff_one_sub, PowerSeries.coeff_map, PowerSeries.coeff_map]
    simp only [uu, PowerSeries.coeff_mk, map_mul, sg_C, pow_succ', map_mul]
    linear_combination Polynomial.C (w : S) * Polynomial.C ((w : S) ^ a) * ee_succ hQ a

/-- The left side `L = u(tζ)u(t/ζ)`. -/
noncomputable def LL (Q : S) (ζ : Sˣ) : PowerSeries S[X] := uu Q ζ * uu Q ζ⁻¹

/-- `1 − β(ζ + ζ⁻¹)t + β²t²`. -/
noncomputable def op (ζ : Sˣ) : PowerSeries S[X] :=
  1 - PowerSeries.C (Polynomial.X * zeta ζ) * PowerSeries.X +
    PowerSeries.C (Polynomial.X ^ 2) * PowerSeries.X ^ 2

lemma LL_rec (hQ : ∀ n, IsUnit (Q; Q)_n) : LL Q ζ = op ζ * PowerSeries.map (sg Q) (LL Q ζ) := by
  have e : (1 - PowerSeries.C (Polynomial.X * Polynomial.C (ζ : S)) * PowerSeries.X) *
      (1 - PowerSeries.C (Polynomial.X * Polynomial.C ((ζ⁻¹ : Sˣ) : S)) * PowerSeries.X) =
      (op ζ : PowerSeries S[X]) := by
    have hz : Polynomial.C (ζ : S) * Polynomial.C ((ζ⁻¹ : Sˣ) : S) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hzC : PowerSeries.C (Polynomial.C (ζ : S)) *
        PowerSeries.C (Polynomial.C ((ζ⁻¹ : Sˣ) : S)) = 1 := by
      rw [← map_mul, hz, map_one]
    have hζ : zeta ζ = Polynomial.C (ζ : S) + Polynomial.C ((ζ⁻¹ : Sˣ) : S) := map_add _ _ _
    rw [op, hζ]
    simp only [map_mul, map_add, map_pow]
    linear_combination (PowerSeries.C Polynomial.X) ^ 2 * PowerSeries.X ^ 2 * hzC
  rw [LL, map_mul, ← mul_assoc, ← e]
  conv_lhs => rw [uu_rec hQ ζ, uu_rec hQ ζ⁻¹]
  ring

/-! ## The right side -/

/-- `h_κ = H_κ/(Q)_κ`. -/
noncomputable def hh (Q : S) (ζ : Sˣ) (κ : ℕ) : S[X] := iq Q κ * Polynomial.C (qHermite Q ζ κ)

/-- `h_{κ−1}`, `0` for `κ = 0`. -/
noncomputable def hm (Q : S) (ζ : Sˣ) : ℕ → S[X]
  | 0 => 0
  | κ + 1 => hh Q ζ κ

lemma sg_hh (κ : ℕ) : sg Q (hh Q ζ κ) = hh Q ζ κ := by
  rw [hh, map_mul, sg_iq, sg_C]

lemma hh_rec (hQ : ∀ n, IsUnit (Q; Q)_n) (κ : ℕ) :
    zeta ζ * hh Q ζ κ = (1 - cq Q ^ (κ + 1)) * hh Q ζ (κ + 1) + hm Q ζ κ := by
  rcases κ with _ | n
  · have h1 := iq_succ hQ 0
    simp only [zero_add, pow_one, iq_zero] at h1
    simp only [hm, hh, qHermite_zero, qHermite_one, iq_zero, zeta, map_one, zero_add, pow_one,
      add_zero, mul_one]
    linear_combination (-Polynomial.C ((ζ : S) + ↑ζ⁻¹)) * h1
  · have hr := congrArg Polynomial.C (qHermite_rec Q ζ (n + 1))
    have h1 := iq_succ hQ (n + 1)
    have h2 := iq_succ hQ n
    simp only [map_mul, map_add, map_sub, map_one, map_pow, Nat.add_sub_cancel] at hr
    simp only [hm, hh, zeta, cq, map_add] at h1 h2 ⊢
    linear_combination iq Q (n + 1) * hr - Polynomial.C (qHermite Q ζ (n + 2)) * h1 +
      Polynomial.C (qHermite Q ζ n) * h2

/-- The coefficient of `t^N` in `c_κ`: `A(κ, k)` if `N = κ + 2k`. -/
noncomputable def cc (Q : S) (κ N : ℕ) : S[X] :=
  if κ ≤ N ∧ (N - κ) % 2 = 0 then Ak Q κ ((N - κ) / 2) else 0

lemma cc_gt {κ N : ℕ} (h : N < κ) : cc Q κ N = 0 := by
  have : ¬ (κ ≤ N ∧ (N - κ) % 2 = 0) := fun h' ↦ by omega
  simp only [cc, this, ite_false]

lemma cc_eq (κ k : ℕ) : cc Q κ (κ + 2 * k) = Ak Q κ k := by
  have : κ ≤ κ + 2 * k ∧ (κ + 2 * k - κ) % 2 = 0 := ⟨by omega, by omega⟩
  simp only [cc, this, and_self, ite_true]
  congr 1; omega

lemma cc_odd {κ N : ℕ} (h : (N - κ) % 2 = 1) : cc Q κ N = 0 := by
  have : ¬ (κ ≤ N ∧ (N - κ) % 2 = 0) := fun h' ↦ by omega
  simp only [cc, this, ite_false]

lemma cc2 (hQ : ∀ n, IsUnit (Q; Q)_n) (κ N : ℕ) : cc Q κ (N + 2) = sg Q (cc Q κ (N + 2)) +
    Polynomial.X ^ 2 * sg Q (cc Q κ N) -
    Polynomial.X * (1 - cq Q ^ κ) * sg Q (cc Q (κ - 1) (N + 1)) -
    Polynomial.X * sg Q (cc Q (κ + 1) (N + 1)) := by
  by_cases hk : κ ≤ N + 2 ∧ (N + 2 - κ) % 2 = 0
  · obtain ⟨k, hk'⟩ : ∃ k, N + 2 = κ + 2 * k := ⟨(N + 2 - κ) / 2, by omega⟩
    rcases k with _ | k
    · obtain rfl : κ = N + 2 := by omega
      have c1 : cc Q (N + 2) (N + 2) = Ak Q (N + 2) 0 := by
        simpa using cc_eq (Q := Q) (N + 2) 0
      have c2 : cc Q (N + 2 - 1) (N + 1) = Ak Q (N + 1) 0 := by
        rw [show N + 2 - 1 = N + 1 by omega]; simpa using cc_eq (Q := Q) (N + 1) 0
      rw [cc_gt (by omega : N < N + 2), cc_gt (by omega : N + 1 < N + 2 + 1), c1, c2]
      have := five0 (Q := Q) (N + 2)
      rw [show N + 2 - 1 = N + 1 by omega] at this
      simpa using this
    · have c1 : cc Q κ (N + 2) = Ak Q κ (k + 1) := by rw [hk', cc_eq]
      have c2 : cc Q κ N = Ak Q κ k := by
        rw [show N = κ + 2 * k by omega, cc_eq]
      have c4 : cc Q (κ + 1) (N + 1) = Ak Q (κ + 1) k := by
        rw [show N + 1 = (κ + 1) + 2 * k by omega, cc_eq]
      rw [c1, c2, c4]
      rcases κ with _ | κ
      · have := five hQ 0 k
        simp only [pow_zero, sub_self, mul_zero, zero_mul, sub_zero] at this ⊢
        exact this
      · have c3 : cc Q (κ + 1 - 1) (N + 1) = Ak Q κ (k + 1) := by
          rw [show κ + 1 - 1 = κ by omega, show N + 1 = κ + 2 * (k + 1) by omega, cc_eq]
        rw [c3]
        have := five hQ (κ + 1) k
        rw [show κ + 1 - 1 = κ by omega] at this
        exact this
  · have h1 : cc Q κ (N + 2) = 0 := by
      simp only [cc, hk, ite_false]
    have h2 : cc Q κ N = 0 := by
      have : ¬ (κ ≤ N ∧ (N - κ) % 2 = 0) := fun h' ↦ hk ⟨by omega, by omega⟩
      simp only [cc, this, ite_false]
    have h4 : cc Q (κ + 1) (N + 1) = 0 := by
      have : ¬ (κ + 1 ≤ N + 1 ∧ (N + 1 - (κ + 1)) % 2 = 0) := fun h' ↦ hk ⟨by omega, by omega⟩
      simp only [cc, this, ite_false]
    rw [h1, h2, h4]
    rcases κ with _ | κ
    · simp
    · have h3 : cc Q κ (N + 1) = 0 := by
        have : ¬ (κ ≤ N + 1 ∧ (N + 1 - κ) % 2 = 0) := fun h' ↦ hk ⟨by omega, by omega⟩
        simp only [cc, this, ite_false]
      rw [show κ + 1 - 1 = κ by omega, h3]
      simp

/-- The coefficient of `t^N` on the right side. -/
noncomputable def RN (Q : S) (ζ : Sˣ) (N : ℕ) : S[X] := ∑ κ ∈ range (N + 1), hh Q ζ κ * cc Q κ N

/-- The right side `R = Σ_κ h_κ c_κ`. -/
noncomputable def RR (Q : S) (ζ : Sˣ) : PowerSeries S[X] := PowerSeries.mk (RN Q ζ)

lemma sum_ext (F : ℕ → S[X]) {m M : ℕ} (hM : m ≤ M) (hF : ∀ κ, m ≤ κ → F κ = 0) :
    ∑ κ ∈ range M, F κ = ∑ κ ∈ range m, F κ := by
  refine (sum_subset (range_subset_range.2 hM) fun κ _ h ↦ hF κ ?_).symm
  simpa using h

lemma coeff_op (g : PowerSeries S[X]) (N : ℕ) :
    PowerSeries.coeff (N + 2) (op ζ * g) = PowerSeries.coeff (N + 2) g -
      Polynomial.X * zeta ζ * PowerSeries.coeff (N + 1) g +
      Polynomial.X ^ 2 * PowerSeries.coeff N g := by
  rw [op, add_mul, sub_mul, one_mul, map_add, map_sub, mul_assoc, mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    show (PowerSeries.X : PowerSeries S[X]) ^ 2 * g = PowerSeries.X * (PowerSeries.X * g) by ring,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]

lemma RN_rec2 (hQ : ∀ n, IsUnit (Q; Q)_n) (N : ℕ) : RN Q ζ (N + 2) = sg Q (RN Q ζ (N + 2)) -
    Polynomial.X * zeta ζ * sg Q (RN Q ζ (N + 1)) + Polynomial.X ^ 2 * sg Q (RN Q ζ N) := by
  simp only [RN, map_sum, map_mul, sg_hh]
  rw [sum_congr rfl fun κ _ ↦ by rw [cc2 hQ κ N]]
  have S1 : ∑ κ ∈ range (N + 2 + 1), hh Q ζ κ * sg Q (cc Q κ N) =
      ∑ κ ∈ range (N + 1), hh Q ζ κ * sg Q (cc Q κ N) :=
    sum_ext _ (by omega) fun κ hκ ↦ by rw [cc_gt (by omega), map_zero, mul_zero]
  have S2 : ∑ κ ∈ range (N + 2 + 1),
      hh Q ζ κ * ((1 - cq Q ^ κ) * sg Q (cc Q (κ - 1) (N + 1))) =
      ∑ κ ∈ range (N + 1 + 1),
        (1 - cq Q ^ (κ + 1)) * hh Q ζ (κ + 1) * sg Q (cc Q κ (N + 1)) := by
    rw [sum_range_succ' _ (N + 2)]
    simp only [pow_zero, sub_self, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
    exact sum_congr rfl fun κ _ ↦ by ring
  have S3 : ∑ κ ∈ range (N + 1 + 1), hm Q ζ κ * sg Q (cc Q κ (N + 1)) =
      ∑ κ ∈ range (N + 2 + 1), hh Q ζ κ * sg Q (cc Q (κ + 1) (N + 1)) := by
    rw [sum_range_succ' _ (N + 1)]
    simp only [hm, zero_mul, add_zero]
    exact (sum_ext _ (by omega) fun κ hκ ↦ by
      rw [cc_gt (by omega), map_zero, mul_zero]).symm
  have S4 : zeta ζ * ∑ κ ∈ range (N + 1 + 1), hh Q ζ κ * sg Q (cc Q κ (N + 1)) =
      ∑ κ ∈ range (N + 1 + 1),
        (1 - cq Q ^ (κ + 1)) * hh Q ζ (κ + 1) * sg Q (cc Q κ (N + 1)) +
      ∑ κ ∈ range (N + 1 + 1), hm Q ζ κ * sg Q (cc Q κ (N + 1)) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun κ _ ↦ by rw [← mul_assoc, hh_rec hQ]; ring
  have E : ∑ κ ∈ range (N + 2 + 1), hh Q ζ κ * (sg Q (cc Q κ (N + 2)) +
      Polynomial.X ^ 2 * sg Q (cc Q κ N) -
      Polynomial.X * (1 - cq Q ^ κ) * sg Q (cc Q (κ - 1) (N + 1)) -
      Polynomial.X * sg Q (cc Q (κ + 1) (N + 1))) =
      ∑ κ ∈ range (N + 2 + 1), hh Q ζ κ * sg Q (cc Q κ (N + 2)) +
      Polynomial.X ^ 2 * ∑ κ ∈ range (N + 2 + 1), hh Q ζ κ * sg Q (cc Q κ N) -
      Polynomial.X * ∑ κ ∈ range (N + 2 + 1),
        hh Q ζ κ * ((1 - cq Q ^ κ) * sg Q (cc Q (κ - 1) (N + 1))) -
      Polynomial.X * ∑ κ ∈ range (N + 2 + 1), hh Q ζ κ * sg Q (cc Q (κ + 1) (N + 1)) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun κ _ ↦ by ring
  rw [E, S1, S2, ← S3]
  linear_combination Polynomial.X * S4

lemma coeff_op0 (g : PowerSeries S[X]) :
    PowerSeries.coeff 0 (op ζ * g) = PowerSeries.coeff 0 g := by
  rw [op, add_mul, sub_mul, one_mul, map_add, map_sub, mul_assoc, mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
    show (PowerSeries.X : PowerSeries S[X]) ^ 2 * g = PowerSeries.X * (PowerSeries.X * g) by ring,
    PowerSeries.coeff_zero_X_mul]
  ring

lemma coeff_op1 (g : PowerSeries S[X]) :
    PowerSeries.coeff 1 (op ζ * g) = PowerSeries.coeff 1 g -
      Polynomial.X * zeta ζ * PowerSeries.coeff 0 g := by
  rw [op, add_mul, sub_mul, one_mul, map_add, map_sub, mul_assoc, mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul,
    show (PowerSeries.X : PowerSeries S[X]) ^ 2 * g = PowerSeries.X * (PowerSeries.X * g) by ring,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
  ring

lemma hh0 : hh Q ζ 0 = 1 := by simp [hh, iq_zero]

lemma RN0 : RN Q ζ 0 = 1 := by
  have := cc_eq (Q := Q) 0 0
  simp only [mul_zero, add_zero] at this
  simp [RN, this, hh0, Ak, iq_zero]

lemma RN1 : RN Q ζ 1 = hh Q ζ 1 * (1 - Polynomial.X) := by
  have h1 := cc_eq (Q := Q) 1 0
  simp only [mul_zero, add_zero] at h1
  rw [RN, sum_range_succ, sum_range_one, cc_odd (by norm_num), h1]
  simp [Ak, iq_zero, qPochhammer_succ, qPochhammer_zero]

lemma RR_rec (hQ : ∀ n, IsUnit (Q; Q)_n) : RR Q ζ = op ζ * PowerSeries.map (sg Q) (RR Q ζ) := by
  refine PowerSeries.ext fun n ↦ ?_
  rcases n with _ | _ | N
  · rw [coeff_op0, PowerSeries.coeff_map]
    simp only [RR, PowerSeries.coeff_mk, RN0, map_one]
  · rw [coeff_op1, PowerSeries.coeff_map, PowerSeries.coeff_map]
    simp only [RR, PowerSeries.coeff_mk, zero_add, RN0, RN1, map_one, map_mul, map_sub,
      sg_hh, sg_X]
    have e := hh_rec (ζ := ζ) hQ 0
    simp only [hh0, zero_add, pow_one, hm, add_zero, mul_one] at e
    linear_combination Polynomial.X * e
  · rw [show N + 1 + 1 = N + 2 by ring, coeff_op, PowerSeries.coeff_map,
      PowerSeries.coeff_map, PowerSeries.coeff_map]
    simp only [RR, PowerSeries.coeff_mk]
    exact RN_rec2 hQ N

/-! ## Uniqueness -/

lemma isUnit_one_sub (hQ : ∀ n, IsUnit (Q; Q)_n) (m : ℕ) (hm : m ≠ 0) : IsUnit (1 - Q ^ m) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have e : (Q; Q)_(n + 1) = (Q; Q)_n * (1 - Q ^ (n + 1)) := by
    rw [qPochhammer_succ', ← pow_succ']
  exact isUnit_of_mul_isUnit_right (e ▸ hQ (n + 1))

lemma eq_zero_of_fix (hQ : ∀ n, IsUnit (Q; Q)_n) (p : S[X]) (h : sg Q p = p)
    (h0 : p.coeff 0 = 0) : p = 0 := by
  suffices hc : ∀ m, p.coeff m = 0 by
    rw [← Polynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro m; simp [Polynomial.mem_support_iff, hc m]
  intro m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact h0
  have e := congrArg (fun r : S[X] ↦ r.coeff m) h
  simp only [sg, Polynomial.coe_compRingHom_apply, cq, Polynomial.comp_C_mul_X_coeff] at e
  have hu := isUnit_one_sub hQ m hm.ne'
  have : p.coeff m * (1 - Q ^ m) = 0 := by linear_combination -e
  simpa using (hu.mul_left_eq_zero).1 this

/-! ## The constant terms -/

lemma cpoch (a : ℕ) : Polynomial.constantCoeff (Polynomial.X; cq Q)_a = 1 := by
  rw [map_qPochhammer]; simp [qPochhammer, Polynomial.constantCoeff_apply]

lemma cc0 (κ N : ℕ) : (cc Q κ N).coeff 0 = if κ = N then 1 else 0 := by
  by_cases hk : κ ≤ N ∧ (N - κ) % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, N = κ + 2 * k := ⟨(N - κ) / 2, by omega⟩
    rw [cc_eq, ← Polynomial.constantCoeff_apply]
    rcases k with _ | k
    · simp only [Ak, map_mul, cpoch, pow_zero, add_zero, iq_zero, mul_one, map_one]
      simp
    · have : κ ≠ κ + 2 * (k + 1) := by omega
      have cX : Polynomial.constantCoeff (Polynomial.X : S[X]) = 0 := by
        simp [Polynomial.constantCoeff_apply]
      simp only [Ak, map_mul, map_pow, map_neg, cX, neg_zero,
        zero_pow (Nat.succ_ne_zero k), zero_mul, this, ite_false]
  · have : κ ≠ N := fun h ↦ hk ⟨h.le, by omega⟩
    simp only [cc, hk, ite_false, this, Polynomial.coeff_zero]

lemma RN_coeff0 (N : ℕ) : (RN Q ζ N).coeff 0 = bInv (Q; Q)_N * qHermite Q ζ N := by
  rw [RN, ← Polynomial.constantCoeff_apply, map_sum]
  simp only [map_mul, Polynomial.constantCoeff_apply, cc0, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq' (range (N + 1)) N]
  simp only [self_mem_range_succ, ite_true]
  simp [hh, iq]

lemma LN_coeff0 (hQ : ∀ n, IsUnit (Q; Q)_n) (N : ℕ) :
    (PowerSeries.coeff N (LL Q ζ)).coeff 0 = bInv (Q; Q)_N * qHermite Q ζ N := by
  have c1 : ∀ a, ((Polynomial.X; cq Q)_a).coeff 0 = 1 := fun a ↦ by
    rw [← Polynomial.constantCoeff_apply, cpoch]
  rw [LL, PowerSeries.coeff_mul, ← Polynomial.constantCoeff_apply, map_sum,
    ← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun b a ↦ Polynomial.constantCoeff
      (PowerSeries.coeff a (uu Q ζ) * PowerSeries.coeff b (uu Q ζ⁻¹)))]
  simp only [uu, PowerSeries.coeff_mk, map_mul, ee, iq, Polynomial.constantCoeff_apply,
    Polynomial.coeff_C_zero, qHermite, mul_sum, c1]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ N := by simp at hk; omega
  have ez : (ζ : S) ^ (N - k) * ((ζ⁻¹ : Sˣ) : S) ^ k = ((ζ ^ ((N : ℤ) - 2 * k) : Sˣ) : S) := by
    simp only [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_neg_one,
      ← zpow_mul, ← zpow_add]
    congr 2; push_cast [hk']; ring
  have ep := bInv_qPochhammer_mul_bInv_qPochhammer (q := Q) (m := N - k) (n := k)
    (by rw [Nat.sub_add_cancel hk']; exact hQ N)
  rw [Nat.sub_add_cancel hk', qChoose_symm hk'] at ep
  rw [← ez]
  linear_combination ((ζ : S) ^ (N - k) * ((ζ⁻¹ : Sˣ) : S) ^ k) * ep

/-! ## The identity -/

lemma LL_eq_RR (hQ : ∀ n, IsUnit (Q; Q)_n) : LL Q ζ = RR Q ζ := by
  set D : PowerSeries S[X] := LL Q ζ - RR Q ζ with hD
  have hrec : D = op ζ * PowerSeries.map (sg Q) D := by
    rw [hD, map_sub, mul_sub, ← LL_rec hQ, ← RR_rec hQ]
  have h0 : ∀ N, (PowerSeries.coeff N D).coeff 0 = 0 := fun N ↦ by
    rw [hD, map_sub, Polynomial.coeff_sub, LN_coeff0 hQ, RR, PowerSeries.coeff_mk,
      RN_coeff0, sub_self]
  have key : ∀ N, PowerSeries.coeff N D = 0 ∧ PowerSeries.coeff (N + 1) D = 0 := by
    intro N
    induction N with
    | zero =>
      have a : PowerSeries.coeff 0 D = 0 := by
        refine eq_zero_of_fix hQ _ ?_ (h0 0)
        conv_rhs => rw [hrec, coeff_op0, PowerSeries.coeff_map]
      refine ⟨a, eq_zero_of_fix hQ _ ?_ (h0 1)⟩
      conv_rhs => rw [hrec, coeff_op1, PowerSeries.coeff_map, PowerSeries.coeff_map, a,
        map_zero, mul_zero, sub_zero]
    | succ n ih =>
      refine ⟨ih.2, eq_zero_of_fix hQ _ ?_ (h0 (n + 2))⟩
      conv_rhs => rw [hrec, coeff_op, PowerSeries.coeff_map, PowerSeries.coeff_map,
        PowerSeries.coeff_map, ih.1, ih.2, map_zero, mul_zero, mul_zero, sub_zero, add_zero]
  exact sub_eq_zero.1 (PowerSeries.ext fun N ↦ by rw [(key N).1, map_zero])

lemma cc_sum (κ N : ℕ) :
    ∑ k ∈ range (N + 1), (if κ + 2 * k = N then Ak Q κ k else 0) = cc Q κ N := by
  by_cases hk : κ ≤ N ∧ (N - κ) % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, N = κ + 2 * k := ⟨(N - κ) / 2, by omega⟩
    rw [cc_eq, sum_eq_single k]
    · simp
    · intro b _ hb; simp only [show κ + 2 * b ≠ κ + 2 * k by omega, ite_false]
    · intro hk'; simp at hk'; omega
  · rw [show cc Q κ N = 0 by simp only [cc, hk, ite_false]]
    exact sum_eq_zero fun k _ ↦ by simp only [show κ + 2 * k ≠ N by omega, ite_false]

end QHermiteConnection

open QHermiteConnection

variable {S : Type*} [CommRing S] {Q : S}

/-- The coefficient of `t^N` in `(βtz)∞(βt/z)∞/((tz)∞(t/z)∞) = Σ_κ (H_κ/(Q)_κ)·c_κ(β)`: in any
commutative ring in which every `(Q; Q)_n` is a unit, for a unit `ζ = z` and any `β`,
`Σ_{a+b=N} ((β)_a zᵃ/(Q)_a)((β)_b z^{−b}/(Q)_b)`
`= Σ_{κ+2k=N} (H_κ(z)/(Q)_κ)·(−β)ᵏQ^{k(k−1)/2}(β)_{κ+k}/(Q)_k`. -/
theorem sum_antidiagonal_qBinomial_mul (hQ : ∀ n, IsUnit (Q; Q)_n) (ζ : Sˣ) (β : S) (N : ℕ) :
    ∑ p ∈ antidiagonal N, bInv (Q; Q)_p.1 * (β; Q)_p.1 * (ζ : S) ^ p.1 *
      (bInv (Q; Q)_p.2 * (β; Q)_p.2 * ((ζ⁻¹ : Sˣ) : S) ^ p.2) =
    ∑ κ ∈ range (N + 1), ∑ k ∈ range (N + 1), if κ + 2 * k = N then
      bInv (Q; Q)_κ * qHermite Q ζ κ *
        ((-β) ^ k * Q ^ (k.choose 2) * (β; Q)_(κ + k) * bInv (Q; Q)_k) else 0 := by
  have hp : ∀ n, Polynomial.eval β (Polynomial.X; Polynomial.C Q)_n = (β; Q)_n := fun n ↦ by
    rw [← Polynomial.coe_evalRingHom, map_qPochhammer]; simp
  have e := congrArg (fun F ↦ Polynomial.evalRingHom β (PowerSeries.coeff N F))
    (LL_eq_RR (ζ := ζ) hQ)
  simp only [LL, RR, PowerSeries.coeff_mul, PowerSeries.coeff_mk, RN, ← cc_sum, mul_sum,
    mul_zero, map_sum, apply_ite, map_zero, uu, ee, hh, Ak, map_mul, map_pow, map_neg, iq, cq,
    Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X, hp] at e
  convert e using 4

section topological

variable {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
  [StrongNonarchimedeanRing R] [CompleteSpace R] [T2Space R]

/-- The **q-binomial theorem** as a `HasSum`: `Σ_n (β; Q)_n zⁿ/(Q; Q)_n = (βz; Q)∞/(z; Q)∞` for
`z`, `Q` topologically nilpotent (RogersRamanujan's `qPochhammerInf_div_qPochhammerInf_eq_tsum`). -/
theorem hasSum_qBinomial_mul_pow (β : R) {z Q : R} (hz : IsTopologicallyNilpotent z)
    (hQ : IsTopologicallyNilpotent Q) :
    HasSum (fun n ↦ (β; Q)_n * bInv (Q; Q)_n * z ^ n) ((β * z; Q)_∞ * bInv (z; Q)_∞) := by
  have h0 : Filter.Tendsto (fun n ↦ (β; Q)_n * bInv (Q; Q)_n * z ^ n) Filter.atTop
      (nhds 0) := by
    have := ((tendsto_qPochhammer_qPochhammerInf (a := β) hQ).mul
      (tendsto_bInv_qPochhammer_bInv_qPochhammerInf hQ)).mul hz
    simpa using this
  rw [qPochhammerInf_div_qPochhammerInf_eq_tsum hz hQ]
  exact (NonarchimedeanAddGroup.summable_of_tendsto_atTop_zero h0).hasSum

/-- **The quotient `(βtz)∞(βt/z)∞/((tz)∞(t/z)∞)` in the q-Hermite basis.** In a complete strongly
nonarchimedean ring, for `Q`, `tz`, `t/z` topologically nilpotent (`z = ζ` a unit) and any `β`:
`(βtz; Q)∞(βt/z; Q)∞/((tz; Q)∞(t/z; Q)∞) = Σ_N t^N Σ_{κ+2k=N} (H_κ(z)/(Q)_κ)·(−β)ᵏQ^{k(k−1)/2}`
`·(β; Q)_{κ+k}/(Q)_k`, i.e. `Σ_κ (H_κ(z)/(Q)_κ)·t^κ·Σ_k (−β)ᵏQ^{k(k−1)/2}(β)_{κ+k}t^{2k}/(Q)_k`
grouped by the power of `t`. This is the limit of Rogers' connection formula for the continuous
q-ultraspherical polynomials (Gasper–Rahman, *Basic Hypergeometric Series*, §7.6) in which the
second parameter tends to `0`. -/
theorem hasSum_qHermite_connection (ζ : Rˣ) (β : R) {Q t : R} (hQ : IsTopologicallyNilpotent Q)
    (h₁ : IsTopologicallyNilpotent (t * ζ)) (h₂ : IsTopologicallyNilpotent (t * ↑ζ⁻¹)) :
    HasSum (fun N ↦ t ^ N * ∑ κ ∈ range (N + 1), ∑ k ∈ range (N + 1), if κ + 2 * k = N then
        bInv (Q; Q)_κ * qHermite Q ζ κ *
          ((-β) ^ k * Q ^ (k.choose 2) * (β; Q)_(κ + k) * bInv (Q; Q)_k) else 0)
      ((β * (t * ζ); Q)_∞ * bInv (t * ζ; Q)_∞ *
        ((β * (t * ↑ζ⁻¹); Q)_∞ * bInv (t * ↑ζ⁻¹; Q)_∞)) := by
  have hu : ∀ n, IsUnit (Q; Q)_n := isUnit_qPochhammer hQ hQ
  have h := (hasSum_qBinomial_mul_pow β h₁ hQ).mul_antidiagonal (hasSum_qBinomial_mul_pow β h₂ hQ)
  convert h using 1
  funext N
  rw [← sum_antidiagonal_qBinomial_mul hu ζ β N, mul_sum]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [← mem_antidiagonal.1 hp, mul_pow, mul_pow, pow_add]
  ring

end topological

end QSeries.Identities
