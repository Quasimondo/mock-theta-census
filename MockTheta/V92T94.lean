module

public import MockTheta.V85T86
public import MockTheta.Stage3Finite
import Mathlib.Tactic

/-!
# v92 Theorem 94 (a): the triple sum of v85 is a double sum

In the setting of `MockTheta/V85T86.lean` (`Q = X⁴` in `K⸨X⸩`, power series in `ζ`):
`C(ζ) = ½[Hi(−ζ)·Tt(ζ) + Hi(ζ)·Tt(−ζ)] = −(Q)∞·Σ_{b≥a≥1} ζ^{2(a−1)} Q^{ab}/(Q)_{a+b−1}`.
The proof is Lemma P68 (`MockTheta.lemmaP68`) and Euler's two series.
-/

open Finset PowerSeries Filter WithZero
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.V92

open MockTheta.Theorem31 MockTheta.V85

variable {K : Type*} [Field K]

/-- `2C(ζ) = Hi(−ζ)·Tt(ζ) + Hi(ζ)·Tt(−ζ)`, formal in `ζ`. -/
noncomputable def ve_C2 : K⸨X⸩⟦X⟧ := rescale (-1) ve_Hi * ve_Tt + ve_Hi * rescale (-1) ve_Tt

/-- `a_m = Q^{m(N+1)}/(Q)_m`, the terms of Euler's series for `1/(Q^{N+1};Q)∞`. -/
noncomputable def ve_a (N m : ℕ) : K⸨X⸩ := ve_Q ^ (m * (N + 1)) / (ve_Q; ve_Q)_m

lemma ve_tn : IsTopologicallyNilpotent (ve_Q : K⸨X⸩) :=
  QSeries.Identities.isTopologicallyNilpotent_of_valuation_le
    (by rw [v_pp_pow, exp_le_exp]; norm_num)

/-- `(Q)_N = (Q)∞·Σ_m Q^{m(N+1)}/(Q)_m`. -/
lemma ve_hasSum_a (N : ℕ) : HasSum (ve_a (K := K) N) ((ve_Q; ve_Q)_N / ve_E) := by
  have hq := ve_tn (K := K)
  have hQN : IsTopologicallyNilpotent ((ve_Q : K⸨X⸩) ^ (N + 1)) :=
    QSeries.Identities.isTopologicallyNilpotent_of_valuation_le
      (by rw [← pow_mul, v_pp_pow, exp_le_exp]; push_cast; nlinarith)
  have h := hasSum_bInv_qPochhammerInf ((ve_Q : K⸨X⸩) ^ (N + 1)) ve_Q hQN hq
  have hsplit := qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (a := (ve_Q : K⸨X⸩)) N hq
  have hu := isUnit_qPochhammerInf hQN hq
  rw [show (ve_Q : K⸨X⸩) * ve_Q ^ N = ve_Q ^ (N + 1) by ring] at hsplit
  have hne : ((ve_Q : K⸨X⸩) ^ (N + 1); ve_Q)_∞ ≠ 0 := hu.ne_zero
  have hN := qPoch_ne_zero (K := K) N
  rw [hu.bInv_eq_inv_unit] at h
  simp only [IsUnit.unit_spec, Units.val_inv_eq_inv_val] at h
  rw [show (ve_E : K⸨X⸩) = (ve_Q; ve_Q)_∞ from rfl, hsplit]
  convert h using 1
  · funext m
    have hm := qPoch_ne_zero (K := K) m
    rw [ve_a, (isUnit_iff_ne_zero.mpr hm).bInv_eq_inv_unit]
    simp only [IsUnit.unit_spec, Units.val_inv_eq_inv_val]
    rw [div_eq_inv_mul]
    congr 1
    simp only [ve_Q, ← pow_mul]
    ring_nf
  · field_simp

lemma ve_key {N m k : ℕ} (h : m + k = 2 * N) :
    (pp : K⸨X⸩) ^ (m ^ 2 + 2 * m) * ve_Q ^ (N * (N + 1)) =
      ve_Q ^ (m * (N + 1)) * pp ^ (k * (k + 2)) := by
  simp only [ve_Q, ← pow_mul, ← pow_add]
  congr 1
  have h4 : 4 * (N * (N + 1)) = (m + k) * (m + k + 2) := by rw [h]; ring
  have h5 : 4 * (m * (N + 1)) = 2 * m * (m + k + 2) := by rw [h]; ring
  rw [mul_comm 4 (N * (N + 1)), mul_comm 4 (m * (N + 1))] at *
  nlinarith [h4, h5]

/-- The coefficient of `ζ^{2N}` of `2C` before Euler's identity. -/
lemma ve_coeff_C2_even (N : ℕ) : coeff (2 * N) (ve_C2 : K⸨X⸩⟦X⟧) =
    2 * (ve_Q ^ (N * (N + 1)))⁻¹ * ∑ m ∈ range (2 * N + 1), ve_a N m * ve_t (2 * N - m) := by
  rw [ve_C2, map_add, coeff_mul, coeff_mul, ← sum_add_distrib,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [mem_range] at hm
  set k := 2 * N - m
  have hmk : m + k = 2 * N := by omega
  simp only [coeff_rescale, ve_Hi, ve_Tt, coeff_mk, ve_a]
  have key := ve_key (K := K) hmk
  have hs : ((-1 : K⸨X⸩) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have hk : ((-1 : K⸨X⸩)) ^ k = (-1) ^ m := by
    have : ((-1 : K⸨X⸩)) ^ (m + k) = 1 := by rw [hmk, pow_mul]; simp
    rw [pow_add] at this
    calc ((-1 : K⸨X⸩)) ^ k = (-1) ^ m * ((-1) ^ m * (-1) ^ k) := by
          rw [← mul_assoc, ← sq, hs, one_mul]
      _ = _ := by rw [this, mul_one]
  rw [hk]
  have hD := qPoch_ne_zero (K := K) m
  have hp := pp_ne_zero (K := K)
  have hC : (ve_Q : K⸨X⸩) ^ (N * (N + 1)) ≠ 0 := pow_ne_zero _ ve_pp4_ne
  linear_combination (norm := (field_simp; ring))
    (2 * pp ^ (m ^ 2 + 2 * m) * ve_t k / ((ve_Q; ve_Q)_m * pp ^ (k * (k + 2))) : K⸨X⸩) * hs +
    (2 * ve_t k / ((ve_Q; ve_Q)_m * pp ^ (k * (k + 2)) * ve_Q ^ (N * (N + 1))) : K⸨X⸩) * key

/-- Lemma P68 at `L = 2N`, in the form `Σ_{m≤2N} Σ_{j≤2N−m} a_m·(Euler term)_j = (Q)_N`. -/
lemma ve_P68 (N : ℕ) : ∑ m ∈ range (2 * N + 1), ∑ j ∈ range (2 * N - m + 1),
    ve_a N m * ve_eu j = ((ve_Q : K⸨X⸩); ve_Q)_N := by
  have h := MockTheta.lemmaP68 (Q := (ve_Q : K⸨X⸩)) ve_pp4_ne qPoch_ne_zero
    (show N ≤ 2 * N by omega)
  simp only [Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one] at h
  rw [sum_range_diag_flip (2 * N + 1) (fun a b ↦ (-1) ^ b * (ve_Q : K⸨X⸩) ^
    (a * (N + 1) + (b + 1).choose 2) / ((ve_Q; ve_Q)_a * (ve_Q; ve_Q)_b))] at h
  rw [← h]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [mem_range] at hm
  rw [show 2 * N + 1 - m = 2 * N - m + 1 by omega]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [ve_a, ve_eu, pow_add]
  ring

/-- `Σ_{m≤2N} a_m t_{2N−m} = −(Q)∞·Σ_{m>2N} a_m`. -/
lemma ve_sum_at (N : ℕ) : ∑ m ∈ range (2 * N + 1), ve_a N m * ve_t (2 * N - m) =
    -(ve_E * ∑' i : ℕ, ve_a (K := K) N (i + (2 * N + 1))) := by
  have hE : (ve_E : K⸨X⸩) ≠ 0 := by
    simpa using (isUnit_qPochhammerInf (ve_tn (K := K)) ve_tn).ne_zero
  have h1 := (hasSum_nat_add_iff' (2 * N + 1)).mpr (ve_hasSum_a (K := K) N)
  rw [h1.tsum_eq]
  have e : ∀ m ∈ range (2 * N + 1), ve_a N m * ve_t (2 * N - m) =
      ve_E * ve_a N m - ∑ j ∈ range (2 * N - m + 1), ve_a (K := K) N m * ve_eu j := by
    intro m _
    rw [← mul_sum, ← ve_E_sub_t]
    ring
  rw [sum_congr rfl e, sum_sub_distrib, ve_P68, ← mul_sum]
  field_simp
  ring

lemma ve_coeff_C2_odd (N : ℕ) : coeff (2 * N + 1) (ve_C2 : K⸨X⸩⟦X⟧) = 0 := by
  rw [ve_C2, map_add, coeff_mul, coeff_mul, ← sum_add_distrib]
  refine sum_eq_zero fun x hx ↦ ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  simp only [coeff_rescale]
  have h1 : ((-1 : K⸨X⸩)) ^ x.1 * (-1) ^ x.2 = -1 := by
    rw [← pow_add, hx, pow_succ, pow_mul]; simp
  have h2 : ((-1 : K⸨X⸩)) ^ x.1 * (-1) ^ x.1 = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  have hx2 : ((-1 : K⸨X⸩)) ^ x.2 = -(-1) ^ x.1 := by
    linear_combination (-1) ^ x.1 * h1 - (-1) ^ x.2 * h2
  rw [hx2]
  ring

/-- The right side of Theorem 94 (a): `−(Q)∞·Σ_{b≥a≥1} ζ^{2(a−1)} Q^{ab}/(Q)_{a+b−1}`; the
coefficient of `ζ^{2N}` is the sum over `a = N + 1`, `b = N + 1 + i`. -/
noncomputable def ve_Cd : K⸨X⸩⟦X⟧ :=
  PowerSeries.mk fun M ↦ if Even M then
    -(ve_E * ∑' i : ℕ, ve_Q ^ ((M / 2 + 1) * (M / 2 + 1 + i)) / (ve_Q; ve_Q)_(M + 1 + i))
  else 0

/-- **Theorem 94 (a)** (v92): `C(ζ) = −(Q)∞·Σ_{b≥a≥1} ζ^{2(a−1)}·Q^{ab}/(Q)_{a+b−1}`, with
`2C(ζ) = Hi(−ζ)·Tt(ζ) + Hi(ζ)·Tt(−ζ)` (`ve_C2`).

Scope: identity of power series in `ζ` over `K⸨X⸩`, `Q = X⁴` (both sides converge for every
`ζ ∈ K⸨X⸩`, so the identity holds for the values as well); `Hi`, `Tt` as in
`MockTheta/V85T86.lean`. Lemma P68 is `MockTheta.lemmaP68`.

[formalises: v92 Theorem 94 (a)] -/
theorem theorem94_a : (ve_C2 : K⸨X⸩⟦X⟧) = C 2 * ve_Cd := by
  refine PowerSeries.ext fun M ↦ ?_
  rw [coeff_C_mul, ve_Cd, coeff_mk]
  obtain ⟨N, rfl | rfl⟩ := Nat.even_or_odd' M
  · simp only [even_two_mul, ↓reduceIte, Nat.mul_div_cancel_left _ two_pos]
    rw [ve_coeff_C2_even, ve_sum_at]
    have hC : (ve_Q : K⸨X⸩) ^ (N * (N + 1)) ≠ 0 := pow_ne_zero _ ve_pp4_ne
    have hsum : (ve_Q ^ (N * (N + 1)))⁻¹ * ∑' i : ℕ, ve_a (K := K) N (i + (2 * N + 1)) =
        ∑' i : ℕ, ve_Q ^ ((N + 1) * (N + 1 + i)) / (ve_Q; ve_Q)_(2 * N + 1 + i) := by
      rw [← tsum_mul_left]
      congr 1
      funext i
      rw [ve_a, show i + (2 * N + 1) = 2 * N + 1 + i by ring,
        show (2 * N + 1 + i) * (N + 1) = N * (N + 1) + (N + 1) * (N + 1 + i) by ring, pow_add]
      field_simp
    linear_combination (-2 * ve_E : K⸨X⸩) * hsum
  · simp only [Nat.not_even_bit1, ↓reduceIte, mul_zero]
    exact ve_coeff_C2_odd N

/-! ### Theorem 94 (c), first half: `C(1) = −½(𝔐 + 𝔇)` -/

/-- `g(a−1, b−1) = Q^{ab}/(Q)_{a+b−1}` for `a, b ≥ 1`. -/
noncomputable def ve_g (p : ℕ × ℕ) : K⸨X⸩ :=
  ve_Q ^ ((p.1 + 1) * (p.2 + 1)) / (ve_Q; ve_Q)_(p.1 + p.2 + 1)

lemma ve_g_symm (a b : ℕ) : ve_g (K := K) (a, b) = ve_g (b, a) := by
  simp only [ve_g]; rw [mul_comm (a + 1), add_comm a b]

lemma ve_v_g (p : ℕ × ℕ) : Valued.v (ve_g (K := K) p) ≤ exp (-((p.1 + p.2 : ℕ) : ℤ)) := by
  rw [ve_g, map_div₀, v_qPoch, div_one, ← pow_mul, v_pp_pow, exp_le_exp]
  push_cast; nlinarith

lemma ve_summable_prod {f : ℕ × ℕ → K⸨X⸩}
    (h : ∀ p, Valued.v (f p) ≤ exp (-((p.1 + p.2 : ℕ) : ℤ))) : Summable f := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  have hfin : {p : ℕ × ℕ | ¬ (D.toNat ≤ p.1 + p.2)}.Finite := by
    refine (Set.finite_Iio D.toNat |>.prod (Set.finite_Iio D.toNat)).subset fun p hp ↦ ?_
    simp only [Set.mem_ofPred_eq, not_le] at hp
    exact ⟨by simp; omega, by simp; omega⟩
  filter_upwards [hfin.eventually_cofinite_notMem] with p hp
  simp only [not_not] at hp
  exact (h p).trans (exp_le_exp.mpr (by omega))

lemma ve_summable_g : Summable (ve_g (K := K)) := ve_summable_prod ve_v_g

/-- `𝔐 = (Q)∞·Σ_{a,b≥1} Q^{ab}/(Q)_{a+b−1}`. -/
noncomputable def ve_M : K⸨X⸩ := ve_E * ∑' p : ℕ × ℕ, ve_g p

/-- `𝔇 = (Q)∞·Σ_{a≥1} Q^{a²}/(Q)_{2a−1}`. -/
noncomputable def ve_D : K⸨X⸩ := ve_E * ∑' a : ℕ, ve_g (a, a)

/-- `u(N, i) = g(N, N+i)`, the part `b ≥ a`. -/
noncomputable def ve_u (p : ℕ × ℕ) : K⸨X⸩ := ve_g (p.1, p.1 + p.2)

lemma ve_summable_u : Summable (ve_u (K := K)) :=
  ve_summable_prod fun p ↦ (ve_v_g _).trans (exp_le_exp.mpr (by simp))

lemma ve_summable_u1 : Summable (fun p : ℕ × ℕ ↦ ve_u (K := K) (p.1, p.2 + 1)) :=
  ve_summable_prod fun p ↦ (ve_v_g _).trans (exp_le_exp.mpr (by simp))

lemma ve_summable_diag : Summable (fun a : ℕ ↦ ve_g (K := K) (a, a)) := by
  refine LaurentSeries.summable_of_valuation_le 0 fun a ↦ (ve_v_g _).trans ?_
  rw [exp_le_exp]; simp

/-- The part `b ≥ a`: `2·Σ_{N,i} g(N, N+i) = Σ g + Σ_{a=b} g`. -/
lemma ve_upper : 2 * ∑' p : ℕ × ℕ, ve_u (K := K) p =
    ∑' p : ℕ × ℕ, ve_g p + ∑' a : ℕ, ve_g (a, a) := by
  -- `u` splits into `i = 0` and `i ≥ 1`
  have h3 : HasSum (fun p : ℕ × ℕ ↦ if p.2 = 0 then ve_u (K := K) p else 0)
      (∑' a : ℕ, ve_g (a, a)) := by
    have e : Function.Injective (fun N : ℕ ↦ (N, 0)) := fun a b h ↦ by simpa using h
    refine (e.hasSum_iff fun x hx ↦ ?_).mp ?_
    · split_ifs with h
      · exact absurd ⟨x.1, by ext <;> simp [h]⟩ hx
      · rfl
    · convert ve_summable_diag.hasSum using 1
      funext N; simp [ve_u]
  have h4 : HasSum (fun p : ℕ × ℕ ↦ if p.2 = 0 then 0 else ve_u (K := K) p)
      (∑' p : ℕ × ℕ, ve_u (K := K) (p.1, p.2 + 1)) := by
    have e : Function.Injective (fun p : ℕ × ℕ ↦ (p.1, p.2 + 1)) := fun a b h ↦ by
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (by omega)
    refine (e.hasSum_iff fun x hx ↦ ?_).mp ?_
    · split_ifs with h
      · rfl
      · exact absurd ⟨(x.1, x.2 - 1), by ext <;> simp; omega⟩ hx
    · convert ve_summable_u1.hasSum using 1
      funext p; simp
  have hA := (h3.add h4).unique (by
    convert (ve_summable_u (K := K)).hasSum using 1; funext p; split_ifs <;> simp)
  -- `g` splits into `a ≤ b` and `a > b`
  have h1 : HasSum (fun p : ℕ × ℕ ↦ if p.1 ≤ p.2 then ve_g (K := K) p else 0)
      (∑' p : ℕ × ℕ, ve_u (K := K) p) := by
    have e : Function.Injective (fun p : ℕ × ℕ ↦ (p.1, p.1 + p.2)) := fun a b h ↦ by
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (by omega)
    refine (e.hasSum_iff fun x hx ↦ ?_).mp ?_
    · split_ifs with h
      · exact absurd ⟨(x.1, x.2 - x.1), by ext <;> simp; omega⟩ hx
      · rfl
    · convert ve_summable_u.hasSum using 1
      funext p; simp [ve_u]
  have h2 : HasSum (fun p : ℕ × ℕ ↦ if p.1 ≤ p.2 then 0 else ve_g (K := K) p)
      (∑' p : ℕ × ℕ, ve_u (K := K) (p.1, p.2 + 1)) := by
    have e : Function.Injective (fun p : ℕ × ℕ ↦ (p.1 + p.2 + 1, p.1)) := fun a b h ↦ by
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 (by omega)
    refine (e.hasSum_iff fun x hx ↦ ?_).mp ?_
    · split_ifs with h
      · rfl
      · exact absurd ⟨(x.2, x.1 - x.2 - 1), by ext <;> simp; omega⟩ hx
    · convert ve_summable_u1.hasSum using 1
      funext p
      simp only [Function.comp_apply, show ¬ (p.1 + p.2 + 1 ≤ p.1) by omega, ↓reduceIte, ve_u]
      rw [ve_g_symm]; congr 2
  have hT := (h1.add h2).unique (by
    convert (ve_summable_g (K := K)).hasSum using 1; funext p; split_ifs <;> simp)
  rw [← hT, ← hA]
  ring

lemma ve_hasSum_Cd_one :
    HasSum (fun n ↦ coeff n (ve_Cd : K⸨X⸩⟦X⟧) * 1 ^ n) (-(ve_E * ∑' p : ℕ × ℕ, ve_u p)) := by
  have hfib : ∀ N : ℕ, HasSum (fun i ↦ ve_u (K := K) (N, i)) (∑' i, ve_u (N, i)) := fun N ↦
    (LaurentSeries.summable_of_valuation_le (N : ℤ) fun i ↦ (ve_v_g _).trans
      (exp_le_exp.mpr (by simp; omega))).hasSum
  have hN := ((ve_summable_u (K := K)).hasSum.prod_fiberwise hfib).mul_left (-ve_E)
  have hinj : Function.Injective fun k : ℕ ↦ 2 * k := fun a b h ↦ by simpa using h
  rw [← hinj.hasSum_iff]
  · convert hN using 1
    · funext N
      simp only [Function.comp_apply, one_pow, mul_one, ve_Cd, coeff_mk, even_two_mul,
        ↓reduceIte, Nat.mul_div_cancel_left _ two_pos, ve_u, ve_g]
      rw [neg_mul]
      congr 2
      refine tsum_congr fun i ↦ ?_
      congr 2 <;> ring
    · ring
  · intro n hn
    have : ¬ Even n := fun ⟨k, hk⟩ ↦ hn ⟨k, by simp only; omega⟩
    simp [ve_Cd, this]

/-- **Theorem 94 (c)** (v92), first half: `C(1) = −½(𝔐 + 𝔇)`, stated as
`Hi(−1)·Tt(1) + Hi(1)·Tt(−1) = −(𝔐 + 𝔇)`.

Scope: in `K⸨X⸩`, `Q = X⁴`; `Hi`, `Tt` evaluated at `ζ = ±1` (`ve_HiE`, `ve_TtE` of
`MockTheta/V85T86.lean`); `𝔐`, `𝔇` as `ve_M`, `ve_D`.

[formalises: v92 Theorem 94 (c, first half)] -/
theorem theorem94_c1 :
    ve_HiE (-1) * ve_TtE 1 + ve_HiE 1 * ve_TtE (-1) = -((ve_M : K⸨X⸩) + ve_D) := by
  have e1 := (hasSum_coeff_rescale_mul_pow_iff (f := (ve_Hi : K⸨X⸩⟦X⟧)) (a := 1)
    (b := -1)).mpr (by rw [mul_one]; exact ve_hasSum_Hi (K := K) (-1))
  have e2 := ve_hasSum_Tt (K := K) 1
  have e3 := ve_hasSum_Hi (K := K) 1
  have e4 := (hasSum_coeff_rescale_mul_pow_iff (f := (ve_Tt : K⸨X⸩⟦X⟧)) (a := 1)
    (b := -1)).mpr (by rw [mul_one]; exact ve_hasSum_Tt (K := K) (-1))
  have lhs := hasSum_coeff_mul_pow_add (hasSum_coeff_mul_pow_mul e1 e2)
    (hasSum_coeff_mul_pow_mul e3 e4)
  simp only [one_pow, mul_one] at lhs
  have rhs := hasSum_coeff_mul_pow_C_mul 2 (ve_hasSum_Cd_one (K := K))
  rw [← theorem94_a] at rhs
  simp only [one_pow, mul_one] at rhs
  rw [lhs.unique (by simpa [ve_C2] using rhs), ve_M, ve_D]
  linear_combination (-ve_E : K⸨X⸩) * ve_upper (K := K)

/-! ### Theorem 94 (c), second half: `Ĝ(−1) = ½𝔐` -/

/-- `Hi(−1) − Hi(1) = 2Q^{−1/4}·Σ_{a≥1} Q^{a²}/(Q)_{2a−1}`. -/
lemma ve_Hi_diff : ve_HiE (-1) - ve_HiE (1 : K⸨X⸩) =
    2 * (pp : K⸨X⸩)⁻¹ * ∑' a : ℕ, ve_g (K := K) (a, a) := by
  have h := (ve_hasSum_Hi (K := K) (-1)).sub (ve_hasSum_Hi 1)
  have hinj : Function.Injective fun a : ℕ ↦ 2 * a + 1 := fun a b h ↦ by simp at h; omega
  rw [← hinj.hasSum_iff] at h
  · refine h.unique ?_
    have := (ve_summable_diag (K := K)).hasSum.mul_left (2 * (pp : K⸨X⸩)⁻¹)
    convert this using 1
    funext a
    have hp := pp_ne_zero (K := K)
    have hq := qPoch_ne_zero (K := K) (2 * a + 1)
    simp only [Function.comp_apply, ve_Hi, coeff_mk, one_pow, mul_one, ve_g]
    rw [show a + a + 1 = 2 * a + 1 by ring, pow_succ (-1 : K⸨X⸩), pow_mul, neg_one_sq,
      one_pow, one_mul, ← pow_mul]
    have e : (pp : K⸨X⸩) ^ ((2 * a + 1) ^ 2 + 2 * (2 * a + 1)) * pp =
        pp ^ (4 * ((a + 1) * (a + 1))) := by
      rw [← pow_succ]; congr 1; ring
    field_simp
    linear_combination (-2 : K⸨X⸩) * e
  · intro n hn
    have : Even n := by
      rcases Nat.even_or_odd n with h | ⟨k, hk⟩
      · exact h
      · exact absurd ⟨k, by simp only; omega⟩ hn
    simp only [ve_Hi, coeff_mk, one_pow, mul_one, this.neg_one_pow]
    ring

/-- **Theorem 94 (c)** (v92), second half: `Ĝ(−1) = ½·𝔐` for the rule `Θr(±1) = ∓½Q^{1/4}`.

Scope: in `K⸨X⸩`, `Q = X⁴`, `2 ≠ 0` in `K`; `Ĝ` is `ve_Ghat` of `MockTheta/V85T86.lean`
(Theorem 86 (c)) at `ζ = 1` (`z = −ζ² = −1`) for any `Θr` with the values of the rule at `±1`
(the values at the other lattice points do not enter).

[formalises: v92 Theorem 94 (c, second half)] -/
theorem theorem94_c2 (hK : (2 : K) ≠ 0) (Θr : K⸨X⸩ → K⸨X⸩) (h1 : Θr 1 = -(pp / 2))
    (hm1 : Θr (-1) = pp / 2) : ve_Ghat Θr 1 = ve_M / 2 := by
  have h2 : (2 : K⸨X⸩) ≠ 0 := by
    intro h; apply hK; apply HahnSeries.C_injective (Γ := ℤ); rw [map_ofNat, map_zero]; exact h
  have hp := pp_ne_zero (K := K)
  have c1 := theorem94_c1 (K := K)
  have hd := ve_Hi_diff (K := K)
  simp only [ve_Ghat, ve_That, h1, hm1]
  rw [ve_D] at c1
  field_simp
  linear_combination (norm := (field_simp; ring)) (-2 : K⸨X⸩) * c1 - ve_E * pp * hd

/-- **Theorem 94 (c)** (v92): `C(1) = −½(𝔐 + 𝔇)` and `Ĝ(−1) = ½·𝔐`.

Scope: as `theorem94_c1` and `theorem94_c2`.

[formalises: v92 Theorem 94 (c)] -/
theorem theorem94_c (hK : (2 : K) ≠ 0) (Θr : K⸨X⸩ → K⸨X⸩) (h1 : Θr 1 = -(pp / 2))
    (hm1 : Θr (-1) = pp / 2) :
    ve_HiE (-1) * ve_TtE 1 + ve_HiE 1 * ve_TtE (-1) = -((ve_M : K⸨X⸩) + ve_D) ∧
      ve_Ghat Θr 1 = ve_M / 2 :=
  ⟨theorem94_c1, theorem94_c2 hK Θr h1 hm1⟩

/-! ### Corollary 1 -/

/-- The exponent `(3ν²+ν)/2 − (5n²+3n)/2` of the cone sums. -/
def ve_e (n ν : ℤ) : ℤ := (3 * ν ^ 2 + ν - 5 * n ^ 2 - 3 * n) / 2

/-- The terms `(−1)^{n+ν} Q^{(3ν²+ν)/2 − (5n²+3n)/2}`. -/
noncomputable def ve_ct (p : ℤ × ℤ) : K⸨X⸩ := (-1) ^ (p.1 + p.2) * ve_Q ^ ve_e p.1 p.2

/-- The sum over the open cone `|10n + 3| < |6ν + 1|`. -/
noncomputable def ve_O : K⸨X⸩ :=
  ∑' p : ℤ × ℤ, if |10 * p.1 + 3| < |6 * p.2 + 1| then ve_ct p else 0

/-- The sum over the boundary `|10n + 3| = |6ν + 1|`. -/
noncomputable def ve_Bd : K⸨X⸩ :=
  ∑' p : ℤ × ℤ, if |10 * p.1 + 3| = |6 * p.2 + 1| then ve_ct p else 0

/-- **Corollary 1** (v92): Observation M2 (i) of v85, `C(1) =` (open cone sum), is equivalent
to (open cone sum) `= −½(𝔐 + 𝔇)`; and if the boundary sum is `𝔇` (M2 (ii)), then M2 is
equivalent to `P = −½𝔐`, `P` = open cone + ½·boundary.

Scope: in `K⸨X⸩`, `Q = X⁴`, `2 ≠ 0` in `K`; the cone sums are the `X`-adic sums `ve_O`,
`ve_Bd`; `2C(1) = Hi(−1)Tt(1) + Hi(1)Tt(−1)`. The second statement takes the boundary identity
`𝔇 = ` boundary sum (Theorem 118 of v107, M2 (ii) of v85) as its hypothesis, as v92 does.

[formalises: v92 Corollary 1] -/
theorem corollary1 (hK : (2 : K) ≠ 0) :
    ((ve_HiE (-1) * ve_TtE 1 + ve_HiE 1 * ve_TtE (-1) = 2 * (ve_O : K⸨X⸩)) ↔
        (ve_O : K⸨X⸩) = -((ve_M + ve_D) / 2)) ∧
      (ve_Bd = (ve_D : K⸨X⸩) →
        ((ve_HiE (-1) * ve_TtE 1 + ve_HiE 1 * ve_TtE (-1) = 2 * (ve_O : K⸨X⸩) ∧
          (ve_D : K⸨X⸩) = ve_Bd) ↔
          (ve_O : K⸨X⸩) + ve_Bd / 2 = -((ve_M : K⸨X⸩) / 2))) := by
  have h2 : (2 : K⸨X⸩) ≠ 0 := by
    intro h; apply hK; apply HahnSeries.C_injective (Γ := ℤ); rw [map_ofNat, map_zero]; exact h
  have c1 := theorem94_c1 (K := K)
  have key : (ve_HiE (-1) * ve_TtE 1 + ve_HiE 1 * ve_TtE (-1) = 2 * (ve_O : K⸨X⸩)) ↔
      (ve_O : K⸨X⸩) = -((ve_M + ve_D) / 2) := by
    rw [c1]
    constructor <;> intro h
    · field_simp; linear_combination -h
    · field_simp at h; linear_combination -h
  refine ⟨key, fun hB ↦ ?_⟩
  rw [hB, key]
  simp only [and_true]
  constructor <;> intro h
  · field_simp at h ⊢; linear_combination h
  · field_simp at h ⊢; linear_combination h

/-! ### Theorem 95 (i) -/

/-- **Theorem 95 (i)** (v92):
`𝔐 = Σ_{n≥0} Q^{−n(n+1)}·[(Q)ₙ − (Q)∞·Σ_{N=0}^{n} Q^{(n+1)N}/(Q)_N]`.

Scope: in `K⸨X⸩`, `Q = X⁴` (the series converges `X`-adically); `𝔐` as `ve_M`.

[formalises: v92 Theorem 95 (i)] -/
theorem theorem95_i : HasSum (fun n : ℕ ↦ (ve_Q ^ (n * (n + 1)))⁻¹ *
    (((ve_Q : K⸨X⸩); ve_Q)_n - ve_E * ∑ N ∈ range (n + 1), ve_Q ^ ((n + 1) * N) / (ve_Q; ve_Q)_N))
    ve_M := by
  have hE : (ve_E : K⸨X⸩) ≠ 0 := by
    simpa using (isUnit_qPochhammerInf (ve_tn (K := K)) ve_tn).ne_zero
  have hfib : ∀ n : ℕ, HasSum (fun j ↦ ve_g (K := K) (n, j)) (∑' j, ve_g (n, j)) := fun n ↦
    (LaurentSeries.summable_of_valuation_le (n : ℤ) fun j ↦ (ve_v_g _).trans
      (exp_le_exp.mpr (by simp))).hasSum
  have hN := ((ve_summable_g (K := K)).hasSum.prod_fiberwise hfib).mul_left ve_E
  rw [ve_M]
  convert hN using 1
  funext n
  have h1 := (hasSum_nat_add_iff' (n + 1)).mpr (ve_hasSum_a (K := K) n)
  have hC : (ve_Q : K⸨X⸩) ^ (n * (n + 1)) ≠ 0 := pow_ne_zero _ ve_pp4_ne
  have e : ((ve_Q : K⸨X⸩); ve_Q)_n - ve_E * ∑ N ∈ range (n + 1),
      ve_Q ^ ((n + 1) * N) / (ve_Q; ve_Q)_N = ve_E * ∑' i, ve_a n (i + (n + 1)) := by
    rw [h1.tsum_eq]
    simp only [ve_a, mul_comm (n + 1)]
    field_simp
  rw [e, mul_left_comm, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun j ↦ ?_
  rw [ve_a, ve_g, show (j + (n + 1)) * (n + 1) = n * (n + 1) + (n + 1) * (j + 1) by ring,
    pow_add, show j + (n + 1) = n + j + 1 by ring]
  field_simp

end MockTheta.V92
