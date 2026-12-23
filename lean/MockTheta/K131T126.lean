module

public import MockTheta.Bailey13Series
public import MockTheta.Characters
public import QSeries.Identities.Expand
import Mathlib.Tactic

/-!
# v131 Theorem 126 and v125 Observation M26 (a): `det 𝐙 = −1`

In `K⸨X⸩` with `Q = X` (`pp`), over any field. `(−r; Q)_n = e_n + r·o_n` with `r² = Q` defines
`e_n`, `o_n` (series in `Q`, `kf_e`, `kf_o`), and with them the even and odd parts in `r` of
`A₊(x) = Σ_n Q^{n²}(−r; Q)_n xⁿ/(Q)_{2n}`: `E(x) = Σ Q^{n²}e_n xⁿ/(Q)_{2n}`,
`O(x) = Σ Q^{n²}o_n xⁿ/(Q)_{2n}`; and `C(x) = Σ Q^{n²}(−Q; Q)_n xⁿ/(Q)_{2n+1}`. All three are
taken at `x = Q^j`, `j ∈ ℤ` (`kf_E j`, `kf_O j`, `kf_C j`). The proof is that of v131: three
`q`-difference equations (`kf_e1`, `kf_e2`, `kf_e3`), the Casoratian `D(Q^j)` is independent
of `j` (`kf_D_succ`), and it tends to `−1` as `j → ∞`.
-/

open Finset Filter WithZero Function Topology
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.K131

open MockTheta.V104 MockTheta.Theorem31 MockTheta.V73 MockTheta.PropN

variable {K : Type*} [Field K]

lemma kf_hp : (pp : K⸨X⸩) ≠ 0 := pp_ne_zero

/-- `(e_n, o_n)` with `(−r; Q)_n = e_n + r·o_n`, `r² = Q`. -/
noncomputable def kf_eo : ℕ → K⸨X⸩ × K⸨X⸩
  | 0 => (1, 0)
  | n + 1 => ((kf_eo n).1 + (pp : K⸨X⸩) ^ (n + 1) * (kf_eo n).2,
      (kf_eo n).2 + (pp : K⸨X⸩) ^ n * (kf_eo n).1)

/-- The even part `e_n` of `(−r; Q)_n`. -/
noncomputable def kf_e (n : ℕ) : K⸨X⸩ := (kf_eo n).1

/-- The odd part `o_n` of `(−r; Q)_n` (divided by `r`). -/
noncomputable def kf_o (n : ℕ) : K⸨X⸩ := (kf_eo n).2

lemma kf_e_zero : kf_e (K := K) 0 = 1 := rfl
lemma kf_o_zero : kf_o (K := K) 0 = 0 := rfl
lemma kf_e_succ (n : ℕ) : kf_e (K := K) (n + 1) = kf_e n + (pp : K⸨X⸩) ^ (n + 1) * kf_o n := rfl
lemma kf_o_succ (n : ℕ) : kf_o (K := K) (n + 1) = kf_o n + (pp : K⸨X⸩) ^ n * kf_e n := rfl

lemma kf_v_pp_pow_le (n : ℕ) : Valued.v ((pp : K⸨X⸩) ^ n) ≤ 1 := by
  rw [V104.v_pp_pow, ← exp_zero, exp_le_exp]; omega

lemma kf_v_eo (n : ℕ) : Valued.v (kf_e (K := K) n) ≤ 1 ∧ Valued.v (kf_o (K := K) n) ≤ 1 := by
  induction n with
  | zero => simp [kf_e_zero, kf_o_zero]
  | succ n ih =>
    rw [kf_e_succ, kf_o_succ]
    refine ⟨Valuation.map_add_le _ ih.1 ?_, Valuation.map_add_le _ ih.2 ?_⟩
    · rw [map_mul]; exact mul_le_one' (kf_v_pp_pow_le _) ih.2
    · rw [map_mul]; exact mul_le_one' (kf_v_pp_pow_le _) ih.1

lemma kf_v_negpoch (n : ℕ) : Valued.v (qPochhammer (-(pp : K⸨X⸩)) pp n) ≤ 1 := by
  rw [v_qPoch (by rw [Valuation.map_neg]; exact v_pp_lt_one) v_pp_lt_one.le n]

/-- The general term `Q^{n²+jn}·f/(Q)_m`. -/
noncomputable def kf_t (j : ℤ) (n m : ℕ) (f : K⸨X⸩) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ ((n : ℤ) ^ 2 + j * n) * f / ((pp : K⸨X⸩); pp)_m

lemma kf_v_t (j : ℤ) (n m : ℕ) {f : K⸨X⸩} (hf : Valued.v f ≤ 1) :
    Valued.v (kf_t j n m f) ≤ exp (-((n : ℤ) ^ 2 + j * n)) := by
  rw [kf_t, map_div₀, map_mul, V61.v_pp_zpow, v_poch_pp, div_one]
  calc _ ≤ exp (-((n : ℤ) ^ 2 + j * n)) * 1 := by gcongr
    _ = _ := mul_one _

lemma kf_summable_t (j : ℤ) (m : ℕ → ℕ) {f : ℕ → K⸨X⸩} (hf : ∀ n, Valued.v (f n) ≤ 1) :
    Summable (fun n ↦ kf_t (K := K) j n (m n) (f n)) :=
  (isBase_pp (K := K)).summable (j ^ 2 + 1) fun n ↦ (kf_v_t j n (m n) (hf n)).trans (by
    rw [exp_le_exp]; nlinarith [sq_nonneg ((n : ℤ) + j), sq_nonneg ((n : ℤ) - 1)])

/-- `E(Q^j) = Σ_n Q^{n²+jn}e_n/(Q)_{2n}`. -/
noncomputable def kf_E (j : ℤ) : K⸨X⸩ := ∑' n : ℕ, kf_t j n (2 * n) (kf_e n)

/-- `O(Q^j) = Σ_n Q^{n²+jn}o_n/(Q)_{2n}`. -/
noncomputable def kf_O (j : ℤ) : K⸨X⸩ := ∑' n : ℕ, kf_t j n (2 * n) (kf_o n)

/-- `C(Q^j) = Σ_n Q^{n²+jn}(−Q; Q)_n/(Q)_{2n+1}`. -/
noncomputable def kf_C (j : ℤ) : K⸨X⸩ :=
  ∑' n : ℕ, kf_t j n (2 * n + 1) (qPochhammer (-(pp : K⸨X⸩)) pp n)

lemma kf_sE (j : ℤ) : Summable (fun n : ℕ ↦ kf_t (K := K) j n (2 * n) (kf_e n)) :=
  kf_summable_t j _ fun n ↦ (kf_v_eo n).1

lemma kf_sO (j : ℤ) : Summable (fun n : ℕ ↦ kf_t (K := K) j n (2 * n) (kf_o n)) :=
  kf_summable_t j _ fun n ↦ (kf_v_eo n).2

lemma kf_sC (j : ℤ) :
    Summable (fun n : ℕ ↦ kf_t (K := K) j n (2 * n + 1) (qPochhammer (-(pp : K⸨X⸩)) pp n)) :=
  kf_summable_t j _ fun n ↦ kf_v_negpoch n

/-- Splitting `Q^{(n+1)²+j(n+1)} = Q^{n²+jn}·Q^j·Q^{2n+1}`. -/
lemma kf_zsplit (j : ℤ) (n : ℕ) (d : ℤ) :
    (pp : K⸨X⸩) ^ (((n + 1 : ℕ) : ℤ) ^ 2 + (j + d) * (n + 1 : ℕ)) =
      (pp : K⸨X⸩) ^ ((n : ℤ) ^ 2 + j * n) * (pp : K⸨X⸩) ^ j * (pp : K⸨X⸩) ^ (2 * n + 1) *
        (pp : K⸨X⸩) ^ (d * (n + 1 : ℕ)) := by
  rw [← zpow_natCast, ← zpow_add₀ kf_hp, ← zpow_add₀ kf_hp, ← zpow_add₀ kf_hp]
  congr 1
  push_cast
  ring

lemma kf_poch2 (n : ℕ) : ((pp : K⸨X⸩); pp)_(2 * (n + 1)) =
    ((pp : K⸨X⸩); pp)_(2 * n) * (1 - pp ^ (2 * n + 1)) * (1 - pp ^ (2 * n + 2)) := by
  rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, qPochhammer_succ', qPochhammer_succ']
  ring

lemma kf_ne1 (m : ℕ) : (1 : K⸨X⸩) - pp ^ (m + 1) ≠ 0 := by
  intro h
  have := poch_ne (K := K) (m + 1)
  rw [qPochhammer_succ', show (pp : K⸨X⸩) * pp ^ m = pp ^ (m + 1) by ring, h, mul_zero] at this
  exact this rfl

lemma kf_zp (a c : ℤ) (k : ℕ) (h : a = c + k) :
    (pp : K⸨X⸩) ^ a = (pp : K⸨X⸩) ^ c * (pp : K⸨X⸩) ^ k := by
  rw [h, zpow_add₀ kf_hp, zpow_natCast]

lemma kf_assemble {F g : ℕ → K⸨X⸩} {a : K⸨X⸩} (hF : HasSum F a) (h0 : F 0 = 0)
    (hg : ∀ n, F (n + 1) = g n) : a = ∑' n, g n := by
  rw [← hF.tsum_eq, hF.summable.tsum_eq_zero_add, h0, zero_add]
  exact tsum_congr hg

lemma kf_ne2 (n : ℕ) : (1 : K⸨X⸩) - pp ^ (2 * n + 2) ≠ 0 := kf_ne1 (2 * n + 1)

lemma kf_ne3 (n : ℕ) : (1 : K⸨X⸩) - pp ^ (2 * n + 3) ≠ 0 := kf_ne1 (2 * n + 2)

lemma kf_zp2 (a b j : ℤ) (k : ℕ) (h : a = b + j + k) :
    (pp : K⸨X⸩) ^ a = (pp : K⸨X⸩) ^ b * (pp : K⸨X⸩) ^ j * (pp : K⸨X⸩) ^ k := by
  rw [h, zpow_add₀ kf_hp, zpow_add₀ kf_hp, zpow_natCast]

/-- The exponent `(n+1)² + (j+d)(n+1) = (n² + jn) + j + ((2+d)n + 1 + d)`. -/
lemma kf_zs (j : ℤ) (n d : ℕ) :
    (pp : K⸨X⸩) ^ (((n + 1 : ℕ) : ℤ) ^ 2 + (j + d) * ((n + 1 : ℕ) : ℤ)) =
      (pp : K⸨X⸩) ^ ((n : ℤ) ^ 2 + j * n) * (pp : K⸨X⸩) ^ j *
        (pp : K⸨X⸩) ^ ((2 + d) * n + 1 + d) :=
  kf_zp2 _ _ _ _ (by push_cast; ring)

lemma kf_zs0 (j : ℤ) (n : ℕ) :
    (pp : K⸨X⸩) ^ (((n + 1 : ℕ) : ℤ) ^ 2 + j * ((n + 1 : ℕ) : ℤ)) =
      (pp : K⸨X⸩) ^ ((n : ℤ) ^ 2 + j * n) * (pp : K⸨X⸩) ^ j * (pp : K⸨X⸩) ^ (2 * n + 1) :=
  kf_zp2 _ _ _ _ (by push_cast; ring)

lemma kf_zs1 (j : ℤ) (n : ℕ) (d : ℕ) :
    (pp : K⸨X⸩) ^ ((n : ℤ) ^ 2 + (j + d) * n) =
      (pp : K⸨X⸩) ^ ((n : ℤ) ^ 2 + j * n) * (pp : K⸨X⸩) ^ (d * n) := by
  rw [← zpow_natCast, ← zpow_add₀ kf_hp]; congr 1; push_cast; ring

lemma kf_pj (j : ℤ) (d : ℕ) : (pp : K⸨X⸩) ^ (j + d) = (pp : K⸨X⸩) ^ j * (pp : K⸨X⸩) ^ d := by
  rw [zpow_add₀ kf_hp, zpow_natCast]

/-- The term `n + 1` of (e1). -/
lemma kf_core1 (j : ℤ) (n : ℕ) :
    kf_t (K := K) j (n + 1) (2 * (n + 1)) (kf_e (n + 1)) -
        kf_t (j + (1 : ℕ)) (n + 1) (2 * (n + 1)) (kf_o (n + 1)) -
        kf_t (j + (2 : ℕ)) (n + 1) (2 * (n + 1)) (kf_e (n + 1)) +
        kf_t (j + (3 : ℕ)) (n + 1) (2 * (n + 1)) (kf_o (n + 1)) =
      (pp : K⸨X⸩) ^ (j + (1 : ℕ)) * kf_t (j + (2 : ℕ)) n (2 * n) (kf_e n) := by
  simp only [kf_t]
  rw [kf_zs0, kf_zs, kf_zs, kf_zs, kf_zs1, kf_pj, kf_e_succ, kf_o_succ, kf_poch2]
  have h1 := kf_ne1 (K := K) (2 * n)
  have h2 := kf_ne2 (K := K) n
  have h3 := poch_ne (K := K) (2 * n)
  field_simp
  ring

/-- The term `n + 1` of (e2). -/
lemma kf_core2 (j : ℤ) (n : ℕ) :
    pp * kf_t (K := K) j (n + 1) (2 * (n + 1)) (kf_o (n + 1)) -
        kf_t (j + (1 : ℕ)) (n + 1) (2 * (n + 1)) (kf_e (n + 1)) -
        pp * kf_t (j + (2 : ℕ)) (n + 1) (2 * (n + 1)) (kf_o (n + 1)) +
        kf_t (j + (3 : ℕ)) (n + 1) (2 * (n + 1)) (kf_e (n + 1)) =
      (pp : K⸨X⸩) ^ (j + (2 : ℕ)) * kf_t (j + (2 : ℕ)) n (2 * n) (kf_o n) := by
  simp only [kf_t]
  rw [kf_zs0, kf_zs, kf_zs, kf_zs, kf_zs1, kf_pj, kf_e_succ, kf_o_succ, kf_poch2]
  have h1 := kf_ne1 (K := K) (2 * n)
  have h2 := kf_ne2 (K := K) n
  have h3 := poch_ne (K := K) (2 * n)
  field_simp
  ring

lemma kf_poch3 (n : ℕ) : ((pp : K⸨X⸩); pp)_(2 * (n + 1) + 1) =
    ((pp : K⸨X⸩); pp)_(2 * n + 1) * (1 - pp ^ (2 * n + 2)) * (1 - pp ^ (2 * n + 3)) := by
  rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, qPochhammer_succ', qPochhammer_succ']
  ring

/-- The term `n + 1` of (e3). -/
lemma kf_core3 (j : ℤ) (n : ℕ) :
    kf_t (K := K) j (n + 1) (2 * (n + 1) + 1) (qPochhammer (-(pp : K⸨X⸩)) pp (n + 1)) -
        kf_t (j + (1 : ℕ)) (n + 1) (2 * (n + 1) + 1) (qPochhammer (-(pp : K⸨X⸩)) pp (n + 1)) -
        pp * kf_t (j + (2 : ℕ)) (n + 1) (2 * (n + 1) + 1)
          (qPochhammer (-(pp : K⸨X⸩)) pp (n + 1)) +
        pp * kf_t (j + (3 : ℕ)) (n + 1) (2 * (n + 1) + 1)
          (qPochhammer (-(pp : K⸨X⸩)) pp (n + 1)) =
      (pp : K⸨X⸩) ^ (j + (1 : ℕ)) *
        kf_t (j + (2 : ℕ)) n (2 * n + 1) (qPochhammer (-(pp : K⸨X⸩)) pp n) := by
  simp only [kf_t]
  rw [kf_zs0, kf_zs, kf_zs, kf_zs, kf_zs1, kf_pj, qPochhammer_succ' (n := n), kf_poch3]
  have h1 := kf_ne2 (K := K) n
  have h2 := kf_ne3 (K := K) n
  have h3 := poch_ne (K := K) (2 * n + 1)
  field_simp
  ring

/-- (e1) at `x = Q^j`: `E(x) − O(Qx) − (1 + Qx)·E(Q²x) + O(Q³x) = 0`. -/
lemma kf_e1 (j : ℤ) :
    kf_E (K := K) j - kf_O (j + 1) - (1 + (pp : K⸨X⸩) ^ (j + 1)) * kf_E (j + 2) +
      kf_O (j + 3) = 0 := by
  have H := ((((kf_sE (K := K) j).hasSum.sub (kf_sO (K := K) (j + (1 : ℕ))).hasSum).sub
    (kf_sE (K := K) (j + (2 : ℕ))).hasSum).add (kf_sO (K := K) (j + (3 : ℕ))).hasSum)
  have h := kf_assemble H (by simp [kf_t, kf_e_zero, kf_o_zero]) (kf_core1 j)
  rw [tsum_mul_left] at h
  simp only [kf_E, kf_O] at h ⊢
  push_cast at h
  linear_combination h

/-- (e2) at `x = Q^j`: `Q·O(x) − E(Qx) − Q(1 + Qx)·O(Q²x) + E(Q³x) = 0`. -/
lemma kf_e2 (j : ℤ) :
    pp * kf_O (K := K) j - kf_E (j + 1) - pp * (1 + (pp : K⸨X⸩) ^ (j + 1)) * kf_O (j + 2) +
      kf_E (j + 3) = 0 := by
  have H := (((((kf_sO (K := K) j).hasSum.mul_left pp).sub
    (kf_sE (K := K) (j + (1 : ℕ))).hasSum).sub
    ((kf_sO (K := K) (j + (2 : ℕ))).hasSum.mul_left pp)).add (kf_sE (K := K) (j + (3 : ℕ))).hasSum)
  have h := kf_assemble H (by simp [kf_t, kf_e_zero, kf_o_zero]) (kf_core2 j)
  rw [tsum_mul_left] at h
  simp only [kf_E, kf_O] at h ⊢
  push_cast at h
  rw [zpow_add₀ kf_hp] at h ⊢
  simp only [zpow_one, zpow_two] at h ⊢
  linear_combination h

/-- (e3) at `x = Q^j`: `C(x) − C(Qx) − Q(1 + x)·C(Q²x) + Q·C(Q³x) = 0`. -/
lemma kf_e3 (j : ℤ) :
    kf_C (K := K) j - kf_C (j + 1) - pp * (1 + (pp : K⸨X⸩) ^ j) * kf_C (j + 2) +
      pp * kf_C (j + 3) = 0 := by
  have H := ((((kf_sC (K := K) j).hasSum.sub (kf_sC (K := K) (j + (1 : ℕ))).hasSum).sub
    ((kf_sC (K := K) (j + (2 : ℕ))).hasSum.mul_left pp)).add
    ((kf_sC (K := K) (j + (3 : ℕ))).hasSum.mul_left pp))
  have h := kf_assemble H (by simp [kf_t]) (kf_core3 j)
  rw [tsum_mul_left] at h
  simp only [kf_C] at h ⊢
  push_cast at h
  rw [zpow_add₀ kf_hp] at h
  simp only [zpow_one] at h
  linear_combination h

/-- The `3 × 3` determinant, expanded along the first row. -/
def kf_det3 {R : Type*} [CommRing R] (a b c d e f g h i : R) : R :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

/-- `D(x) = det [E₀, O₀, C₁; Q·O₋₁, E₋₁, C₀; Q·O₁, E₁, Q·C₂]` at `x = Q^j` (subscripts: the
argument `Q^i x`). -/
noncomputable def kf_D (j : ℤ) : K⸨X⸩ :=
  kf_det3 (kf_E j) (kf_O j) (kf_C (j + 1)) (pp * kf_O (j - 1)) (kf_E (j - 1)) (kf_C j)
    (pp * kf_O (j + 1)) (kf_E (j + 1)) (pp * kf_C (j + 2))

/-- `D(Qx) = D(x)`. -/
lemma kf_D_succ (j : ℤ) : kf_D (K := K) (j + 1) = kf_D j := by
  have e1 := kf_e1 (K := K) (j - 1)
  have e2 := kf_e2 (K := K) (j - 1)
  have e3 := kf_e3 (K := K) j
  rw [show j - 1 + 1 = j by ring, show j - 1 + 2 = j + 1 by ring,
    show j - 1 + 3 = j + 2 by ring] at e1 e2
  rw [kf_D, kf_D, kf_det3, kf_det3, show j + 1 - 1 = j by ring, show j + 1 + 1 = j + 2 by ring,
    show j + 1 + 2 = j + 3 by ring]
  linear_combination
    (pp * (kf_O (j + 1) * kf_C (j + 1) - kf_C (j + 2) * kf_E j)) * e1 -
    (kf_E (j + 1) * kf_C (j + 1) - kf_C (j + 2) * (pp * kf_O j)) * e2 +
    (kf_E (j + 1) * kf_E j - kf_O (j + 1) * (pp * kf_O j)) * e3

lemma kf_D_const (j : ℤ) : kf_D (K := K) j = kf_D 0 := by
  induction j using Int.induction_on with
  | zero => rfl
  | succ i ih => rw [kf_D_succ, ih]
  | pred i ih => rw [← ih, ← kf_D_succ, sub_add_cancel]

/-! ## The limit `j → ∞` -/

lemma kf_v_tail (k : ℤ) (hk : 0 ≤ k) (M : ℕ → ℕ) {F : ℕ → K⸨X⸩} (hF : ∀ n, Valued.v (F n) ≤ 1) :
    Valued.v (∑' n : ℕ, kf_t k (n + 1) (M (n + 1)) (F (n + 1))) ≤ exp (-(1 + k)) :=
  LaurentSeries.valuation_le_of_hasSum
    ((kf_summable_t k M hF).comp_injective (add_left_injective 1)).hasSum _ fun n ↦
      (kf_v_t k (n + 1) _ (hF _)).trans (exp_le_exp.2 (by push_cast; nlinarith))

/-- `C(0) = 1/(1 − Q)`. -/
noncomputable def kf_c0 : K⸨X⸩ := (((pp : K⸨X⸩); pp)_1)⁻¹

lemma kf_E_tail (k : ℤ) : kf_E (K := K) k - 1 =
    ∑' n : ℕ, kf_t k (n + 1) (2 * (n + 1)) (kf_e (n + 1)) := by
  have h0 : kf_t (K := K) k 0 (2 * 0) (kf_e 0) = 1 := by simp [kf_t, kf_e_zero]
  rw [kf_E, (kf_sE (K := K) k).tsum_eq_zero_add]
  rw [h0, add_sub_cancel_left]

lemma kf_O_tail (k : ℤ) : kf_O (K := K) k - 0 =
    ∑' n : ℕ, kf_t k (n + 1) (2 * (n + 1)) (kf_o (n + 1)) := by
  have h0 : kf_t (K := K) k 0 (2 * 0) (kf_o 0) = 0 := by simp [kf_t, kf_o_zero]
  rw [kf_O, (kf_sO (K := K) k).tsum_eq_zero_add]
  rw [h0, zero_add, sub_zero]

lemma kf_C_tail (k : ℤ) : kf_C (K := K) k - kf_c0 =
    ∑' n : ℕ, kf_t k (n + 1) (2 * (n + 1) + 1) (qPochhammer (-(pp : K⸨X⸩)) pp (n + 1)) := by
  have h0 : kf_t (K := K) k 0 (2 * 0 + 1) (qPochhammer (-(pp : K⸨X⸩)) pp 0) = kf_c0 := by
    simp [kf_t, kf_c0]
  rw [kf_C, (kf_sC (K := K) k).tsum_eq_zero_add]
  rw [h0, add_sub_cancel_left]

lemma kf_tend {F : ℤ → K⸨X⸩} {L : K⸨X⸩}
    (h : ∀ k : ℤ, 0 ≤ k → Valued.v (F k - L) ≤ exp (-(1 + k))) (c : ℤ) :
    Tendsto (fun j : ℕ ↦ F ((j : ℤ) + c)) atTop (𝓝 L) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine QSeries.Identities.tendsto_zero_of_valuation_le fun D ↦ ?_
  filter_upwards [eventually_ge_atTop (D.toNat + c.natAbs)] with j hj
  exact (h _ (by omega)).trans (exp_le_exp.2 (by omega))

lemma kf_tE (c : ℤ) : Tendsto (fun j : ℕ ↦ kf_E (K := K) ((j : ℤ) + c)) atTop (𝓝 1) :=
  kf_tend (fun k hk ↦ by
    rw [kf_E_tail]; exact kf_v_tail k hk (fun n ↦ 2 * n) fun n ↦ (kf_v_eo n).1) c

lemma kf_tO (c : ℤ) : Tendsto (fun j : ℕ ↦ kf_O (K := K) ((j : ℤ) + c)) atTop (𝓝 0) :=
  kf_tend (fun k hk ↦ by
    rw [kf_O_tail]; exact kf_v_tail k hk (fun n ↦ 2 * n) fun n ↦ (kf_v_eo n).2) c

lemma kf_tC (c : ℤ) : Tendsto (fun j : ℕ ↦ kf_C (K := K) ((j : ℤ) + c)) atTop (𝓝 kf_c0) :=
  kf_tend (fun k hk ↦ by
    rw [kf_C_tail]; exact kf_v_tail k hk (fun n ↦ 2 * n + 1) fun n ↦ kf_v_negpoch n) c

/-- `D(Q^j) = −1` for every `j`. -/
lemma kf_D_eq (j : ℤ) : kf_D (K := K) j = -1 := by
  rw [kf_D_const]
  have tE0 : Tendsto (fun j : ℕ ↦ kf_E (K := K) (j : ℤ)) atTop (𝓝 1) := by simpa using kf_tE 0
  have tO0 : Tendsto (fun j : ℕ ↦ kf_O (K := K) (j : ℤ)) atTop (𝓝 0) := by simpa using kf_tO 0
  have tC0 : Tendsto (fun j : ℕ ↦ kf_C (K := K) (j : ℤ)) atTop (𝓝 kf_c0) := by
    simpa using kf_tC 0
  have tE' : Tendsto (fun j : ℕ ↦ kf_E (K := K) ((j : ℤ) - 1)) atTop (𝓝 1) := by
    simpa [sub_eq_add_neg] using kf_tE (-1)
  have tO' : Tendsto (fun j : ℕ ↦ kf_O (K := K) ((j : ℤ) - 1)) atTop (𝓝 0) := by
    simpa [sub_eq_add_neg] using kf_tO (-1)
  have tD := tO'.const_mul (pp : K⸨X⸩)
  have tG := (kf_tO (K := K) 1).const_mul (pp : K⸨X⸩)
  have tI := (kf_tC (K := K) 2).const_mul (pp : K⸨X⸩)
  have tE1 := kf_tE (K := K) 1
  have tC1 := kf_tC (K := K) 1
  have hlim := ((tE0.mul ((tE'.mul tI).sub (tC0.mul tE1))).sub
    (tO0.mul ((tD.mul tI).sub (tC0.mul tG)))).add (tC1.mul ((tD.mul tE1).sub (tE'.mul tG)))
  have hconst : Tendsto (fun j : ℕ ↦ kf_D (K := K) (j : ℤ)) atTop (𝓝 (kf_D 0)) := by
    simp only [kf_D_const]; exact tendsto_const_nhds
  have h := tendsto_nhds_unique hconst hlim
  rw [h]
  have hc : ((pp : K⸨X⸩); pp)_1 = 1 - pp := by simp [qPochhammer]
  have hne : (1 : K⸨X⸩) - pp ≠ 0 := by rw [← hc]; exact poch_ne 1
  rw [kf_c0, hc]
  field_simp
  ring

/-! ## The matrix `𝐙` -/

open MockTheta.Bailey13

lemma kf_tC_eq (j : ℤ) (a : ℕ) (e : ℕ) (h : (a : ℤ) ^ 2 + j * a = e) :
    kf_t (K := K) j a (2 * a + 1) (qPochhammer (-(pp : K⸨X⸩)) pp a) =
      (pp : K⸨X⸩) ^ e * qPochhammer (-pp) (pp : K⸨X⸩) a / ((pp : K⸨X⸩); pp)_(2 * a + 1) := by
  rw [kf_t, h, zpow_natCast]

lemma kf_ζ₁ : bp_ζ₁ (K := K) = kf_C 1 := by
  rw [bp_ζ₁, kf_C]
  exact tsum_congr fun a ↦ (kf_tC_eq 1 a _ (by push_cast; ring)).symm

lemma kf_ζ₃ : bp_ζ₃ (K := K) = pp * kf_C 2 := by
  rw [bp_ζ₃, kf_C]
  congr 1

lemma kf_ζ₂ : bp_ζ₂ (K := K) = kf_C 0 - pp * kf_C 2 := by
  have H := (kf_sC (K := K) 0).hasSum.sub ((kf_sC (K := K) 2).hasSum.mul_left pp)
  rw [bp_ζ₂, kf_C, kf_C, ← H.tsum_eq]
  refine tsum_congr fun a ↦ ?_
  rw [kf_tC_eq 0 a (a ^ 2) (by push_cast; ring), kf_tC_eq 2 a (a ^ 2 + 2 * a) (by push_cast; ring),
    qPochhammer_succ']
  have h1 := poch_ne (K := K) (2 * a)
  have h2 := kf_ne1 (K := K) (2 * a)
  rw [show (pp : K⸨X⸩) * pp ^ (2 * a) = pp ^ (2 * a + 1) by ring]
  field_simp
  ring

/-- The matrix `𝐙 = (Z_{ℓ,e}, Z_{ℓ,o}, ζ_ℓ)_{ℓ=1,2,3}` of v125 (entries series in `Q`): the even
and odd parts `Z₁ = E(1) + r·O(1)`, `Z₂ = Q·[O(1/Q) − O(Q)] + r·[E(1/Q) − E(Q)]`,
`Z₃ = Q·O(Q) + r·E(Q)` (`kf_Z_parts`) and Rogers' series `ζ_ℓ` of modulus 14. -/
noncomputable def kf_Z : Matrix (Fin 3) (Fin 3) K⸨X⸩ :=
  !![kf_E 0, kf_O 0, bp_ζ₁; pp * (kf_O (-1) - kf_O 1), kf_E (-1) - kf_E 1, bp_ζ₂;
    pp * kf_O 1, kf_E 1, bp_ζ₃]

lemma kf_det_Z : (kf_Z (K := K)).det = -1 := by
  have h := kf_D_eq (K := K) 0
  rw [kf_D, kf_det3] at h
  norm_num at h
  rw [kf_Z, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
    Matrix.tail_cons, Matrix.head_fin_const]
  rw [kf_ζ₁, kf_ζ₂, kf_ζ₃]
  linear_combination h

/-! ## `Z_ℓ = Z_{ℓ,e} + r·Z_{ℓ,o}`, with `r = X` and `Q = r²` -/

open QSeries.Identities

local notation "σ₂" => expandL (K := K) 2

lemma kf_σpp : σ₂ (pp : K⸨X⸩) = pp ^ 2 := expandL_X

lemma kf_σzpow (z : ℤ) : σ₂ ((pp : K⸨X⸩) ^ z) = pp ^ (2 * z) := by
  rw [map_zpow₀, kf_σpp, ← zpow_natCast, ← zpow_mul]; norm_num

lemma kf_σpoch (m : ℕ) : σ₂ (((pp : K⸨X⸩); pp)_m) = ((pp : K⸨X⸩) ^ 2; pp ^ 2)_m := by
  rw [map_qPochhammer, kf_σpp]

/-- `(−r; Q)_n = e_n(r²) + r·o_n(r²)`. -/
lemma kf_eo_split (n : ℕ) :
    σ₂ (kf_e n) + pp * σ₂ (kf_o n) = qPochhammer (-(pp : K⸨X⸩)) (pp ^ 2) n := by
  induction n with
  | zero => simp [kf_e_zero, kf_o_zero]
  | succ n ih =>
    rw [kf_e_succ, kf_o_succ, qPochhammer_succ', ← ih]
    simp only [map_add, map_mul, map_pow, kf_σpp]
    ring

/-- `A₊(Q^j) = E(Q^j) + r·O(Q^j)` (at `Q = r²`). -/
lemma kf_hasSum_A (j : ℤ) :
    HasSum (fun n : ℕ ↦ (pp : K⸨X⸩) ^ (2 * ((n : ℤ) ^ 2 + j * n)) *
        qPochhammer (-(pp : K⸨X⸩)) (pp ^ 2) n / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_(2 * n))
      (σ₂ (kf_E j) + pp * σ₂ (kf_O j)) := by
  have H := (hasSum_expandL (N := 2) (kf_sE (K := K) j).hasSum).add
    ((hasSum_expandL (N := 2) (kf_sO (K := K) j).hasSum).mul_left pp)
  refine H.congr_fun fun n ↦ ?_
  simp only [kf_t, map_div₀, map_mul, kf_σzpow, kf_σpoch, ← kf_eo_split]
  ring

lemma kf_Z_parts :
    bp_Z₁ (K := K) = σ₂ (kf_E 0) + pp * σ₂ (kf_O 0) ∧
    bp_Z₂ (K := K) = σ₂ (pp * (kf_O (-1) - kf_O 1)) + pp * σ₂ (kf_E (-1) - kf_E 1) ∧
    bp_Z₃ (K := K) = σ₂ (pp * kf_O 1) + pp * σ₂ (kf_E 1) := by
  have hp := kf_hp (K := K)
  refine ⟨?_, ?_, ?_⟩
  · rw [bp_Z₁, ← (kf_hasSum_A (K := K) 0).tsum_eq]
    refine tsum_congr fun t ↦ ?_
    rw [show (2 * ((t : ℤ) ^ 2 + 0 * t)) = ((2 * t ^ 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  · have H := (kf_hasSum_A (K := K) (-1)).sub (kf_hasSum_A (K := K) 1)
    have e : σ₂ (pp * (kf_O (-1) - kf_O 1)) + pp * σ₂ (kf_E (-1) - kf_E 1) =
        pp * ((σ₂ (kf_E (-1)) + pp * σ₂ (kf_O (-1))) - (σ₂ (kf_E 1) + pp * σ₂ (kf_O 1))) := by
      simp only [map_mul, map_sub, kf_σpp]; ring
    rw [e, ← H.tsum_eq, H.summable.tsum_eq_zero_add, bp_Z₂]
    simp only [Nat.cast_zero, mul_zero, add_zero, zero_pow two_ne_zero, zpow_zero, sub_self,
      zero_add]
    congr 1
    refine tsum_congr fun t ↦ ?_
    rw [show 2 * (t + 1) ^ 2 - 2 * (t + 1) = 2 * t ^ 2 + 2 * t from
        Nat.sub_eq_of_eq_add (by ring),
      show 2 * (t + 1) = 2 * t + 1 + 1 by ring, qPochhammer_succ' (n := 2 * t + 1)]
    have h1 : (1 : K⸨X⸩) - pp ^ 2 * (pp ^ 2) ^ (2 * t + 1) ≠ 0 := by
      have e1 : (1 : K⸨X⸩) - pp ^ 2 * (pp ^ 2) ^ (2 * t + 1) = σ₂ (1 - pp ^ (2 * t + 1 + 1)) := by
        simp only [map_sub, map_one, map_pow, kf_σpp]; ring
      rw [e1]
      intro h
      exact kf_ne1 (K := K) (2 * t + 1) ((expandL_injective (N := 2)) (by rw [h, map_zero]))
    have h2 := (show ((pp : K⸨X⸩) ^ 2; pp ^ 2)_(2 * t + 1) ≠ 0 by
      rw [← kf_σpoch]; intro h; exact poch_ne (K := K) (2 * t + 1)
        ((expandL_injective (N := 2)) (by rw [h, map_zero])))
    rw [show ((2 * (((t + 1 : ℕ) : ℤ) ^ 2 + -1 * ((t + 1 : ℕ) : ℤ))) : ℤ) =
        ((2 * t ^ 2 + 2 * t : ℕ) : ℤ) by push_cast; ring,
      show ((2 * (((t + 1 : ℕ) : ℤ) ^ 2 + 1 * ((t + 1 : ℕ) : ℤ))) : ℤ) =
        ((2 * t ^ 2 + 2 * t : ℕ) : ℤ) + ((4 * (t + 1) : ℕ) : ℤ) by push_cast; ring,
      zpow_add₀ hp, zpow_natCast, zpow_natCast]
    field_simp
    ring
  · have e : σ₂ (pp * kf_O 1) + pp * σ₂ (kf_E 1) =
        pp * (σ₂ (kf_E 1) + pp * σ₂ (kf_O (K := K) 1)) := by
      simp only [map_mul, kf_σpp]; ring
    rw [bp_Z₃, e, ← (kf_hasSum_A (K := K) 1).tsum_eq]
    congr 1
    refine tsum_congr fun t ↦ ?_
    rw [show (2 * ((t : ℤ) ^ 2 + 1 * t)) = ((2 * t ^ 2 + 2 * t : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast]

/-! ## Theorem 126 and Observation M26 (a) -/

/-- **Theorem 126 (i)** (v131), at `x = Q^j`: (e1) `E(x) − O(Qx) − (1 + Qx)·E(Q²x) + O(Q³x) = 0`,
(e2) `Q·O(x) − E(Qx) − Q(1 + Qx)·O(Q²x) + E(Q³x) = 0`,
(e3) `C(x) − C(Qx) − Q(1 + x)·C(Q²x) + Q·C(Q³x) = 0`.

Scope: formal Laurent series `K⸨X⸩`, `Q = X`, over any field; `E`, `O`, `C` as in v131 §2
(`kf_E`, `kf_O`, `kf_C`: `E`, `O` the parts of `A₊` even and odd in `r = Q^{1/2}`, through
`(−r; Q)_n = e_n + r·o_n`), evaluated at `x = Q^j` for every `j ∈ ℤ`. The statement for every
`x` is `theorem126_i_all` in `K131T126x.lean`, which carries the tag. -/
theorem theorem126_i (j : ℤ) :
    kf_E (K := K) j - kf_O (j + 1) - (1 + (pp : K⸨X⸩) ^ (j + 1)) * kf_E (j + 2) +
        kf_O (j + 3) = 0 ∧
      pp * kf_O (K := K) j - kf_E (j + 1) - pp * (1 + (pp : K⸨X⸩) ^ (j + 1)) * kf_O (j + 2) +
        kf_E (j + 3) = 0 ∧
      kf_C (K := K) j - kf_C (j + 1) - pp * (1 + (pp : K⸨X⸩) ^ j) * kf_C (j + 2) +
        pp * kf_C (j + 3) = 0 :=
  ⟨kf_e1 j, kf_e2 j, kf_e3 j⟩

/-- **Theorem 126 (ii)** (v131), at `x = Q^j`: `D(x) = −1`, with
`D(x) = det [E₀, O₀, C₁; Q·O₋₁, E₋₁, C₀; Q·O₁, E₁, Q·C₂]` (subscript `i`: the argument `Qⁱx`).

Scope: as `theorem126_i`; `D(Q^j)` is `kf_D j` (the determinant expanded along the first row),
for every `j ∈ ℤ`. The proof is that of the text: `D(Qx) = D(x)` from (e1)–(e3)
(`kf_D_succ`), and `D(Q^j) → −1` as `j → ∞` in the `X`-adic topology (Step 4 with `x → 0`
replaced by `x = Q^j`, `j → ∞`). The statement for every `x` is `theorem126_ii_all` in
`K131T126x.lean`, which carries the tag. -/
theorem theorem126_ii (j : ℤ) : kf_D (K := K) j = -1 := kf_D_eq j

/-- **Theorem 126 (iii)** (v131): `det 𝐙 = −1`, hence `𝐙⁻¹ = −adj 𝐙`.

Scope: in `K⸨X⸩`, `Q = X`, over any field; `𝐙 = (Z_{ℓ,e}, Z_{ℓ,o}, ζ_ℓ)_{ℓ=1,2,3}` is `kf_Z`,
with the even and odd parts of `Z_ℓ` (`bp_Z₁`, `bp_Z₂`, `bp_Z₃` of `Bailey13Series.lean`, series
in `r = X` there) given by `Z_ℓ = Z_{ℓ,e}(r²) + r·Z_{ℓ,o}(r²)` (`X ↦ X²` is `expandL 2`; this is
the first clause) and `ζ_ℓ` = `bp_ζ₁`, `bp_ζ₂`, `bp_ζ₃`. The determinant is `D(1)` (Step 2).

[formalises: v131 Theorem 126 (iii)] -/
theorem theorem126_iii :
    (bp_Z₁ (K := K) = σ₂ (kf_Z 0 0) + pp * σ₂ (kf_Z 0 1) ∧
      bp_Z₂ (K := K) = σ₂ (kf_Z 1 0) + pp * σ₂ (kf_Z 1 1) ∧
      bp_Z₃ (K := K) = σ₂ (kf_Z 2 0) + pp * σ₂ (kf_Z 2 1)) ∧
    (kf_Z (K := K)).det = -1 ∧ (kf_Z (K := K))⁻¹ = -(kf_Z (K := K)).adjugate := by
  refine ⟨?_, kf_det_Z, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := kf_Z_parts (K := K)
    exact ⟨h1, h2, h3⟩
  · rw [Matrix.inv_def, kf_det_Z, Ring.inverse_eq_inv', inv_neg, inv_one, neg_one_smul]

/-- **Observation M26 (a)** (v125): `det 𝐙 = −1`.

Scope: as `theorem126_iii` (`𝐙 = kf_Z`, in `K⸨X⸩` with `Q = X`, over any field, with
`Z_ℓ = Z_{ℓ,e} + r·Z_{ℓ,o}` for the series `Z_ℓ` of v125 in `r = Q^{1/2}`); proved as
Theorem 126 of v131.

[formalises: v125 Observation M26 (a)] -/
theorem observationM26_a :
    (bp_Z₁ (K := K) = σ₂ (kf_Z 0 0) + pp * σ₂ (kf_Z 0 1) ∧
      bp_Z₂ (K := K) = σ₂ (kf_Z 1 0) + pp * σ₂ (kf_Z 1 1) ∧
      bp_Z₃ (K := K) = σ₂ (kf_Z 2 0) + pp * σ₂ (kf_Z 2 1)) ∧ (kf_Z (K := K)).det = -1 :=
  ⟨theorem126_iii.1, kf_det_Z⟩

end MockTheta.K131
