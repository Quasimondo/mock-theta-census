module

public import MockTheta.K158T152
import Mathlib.Tactic
import Mathlib.Combinatorics.Enumerative.Pentagonal.Basic
import RogersRamanujan.NumberTheory.QTheory.Pentagonal
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# v158 Theorem 152 for `k = 2`

`𝒳_{1,ρ} = (1/(Q)∞)·Σ_n Q^{n² + (ρ−1)n} z^{ρ−1+2n}` for `ρ = 1, 2`. With `p = ρ − 1` and
`θ_p = Σ_n Q^{n² + pn} z^{2n+p}`, the coefficient `a_N` of `z^{2N+p}` in `Θ″·θ_p` is
`Σ_c (−1)^c Q^{c(c+1)/2 + (N−c)² + p(N−c)}`. It satisfies `a_{N+3} = Q^{2N+4+p}·a_N` (shift
`c → c + 2`), `a_0 = (Q)∞` (Euler's pentagonal number theorem), and two of `a_{−2}, a_{−1}, a_1`
are `−a_0` and `0` by an involution of the summation index. So `a_N = (Q)∞·b_N` with the
coefficients `b_N` of `z⁻¹(ϑ_ρ − ϑ_{−ρ})`, and `Θ″ ≠ 0` gives the claim. This replaces the use of
Theorem 150 / Corollary 30 of v156 in the addendum's proof (only the uniqueness and the
pentagonal number theorem are needed); it amounts to two cases of the quintuple product identity.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.KM

open MockTheta.ZS MockTheta.RS QSeries.Identities

variable {K : Type*} [Field K]

/-! ## The coefficients `a_N` -/

/-- The exponent of `Q` in the term `c` of `a_N`: `c(c+1)/2 + (N−c)² + p(N−c)`. -/
def km_e (p N c : ℤ) : ℤ := (km_tri c : ℤ) + ((N - c) ^ 2 + p * (N - c))

lemma km_quad_nonneg {p : ℤ} (hp : p = 0 ∨ p = 1) (m : ℤ) : 0 ≤ m ^ 2 + p * m := by
  rcases hp with rfl | rfl
  · nlinarith [sq_nonneg m]
  · nlinarith [sq_nonneg (2 * m + 1)]

lemma km_quad_ge {p : ℤ} (hp : p = 0 ∨ p = 1) (m : ℤ) : |m| - 1 ≤ m ^ 2 + p * m := by
  rcases hp with rfl | rfl <;> rcases abs_cases m with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
    nlinarith [sq_nonneg (m - 1), sq_nonneg (m + 1)]

lemma km_e_nonneg {p : ℤ} (hp : p = 0 ∨ p = 1) (N c : ℤ) : 0 ≤ km_e p N c := by
  have := km_quad_nonneg hp (N - c); rw [km_e]; positivity

lemma km_e_ge {p : ℤ} (hp : p = 0 ∨ p = 1) (N c : ℤ) : |c| - 1 ≤ 2 * km_e p N c := by
  have h1 := km_tri_two c
  have h2 := km_quad_nonneg hp (N - c)
  have h3 := km_quad_ge (Or.inr rfl : (1 : ℤ) = 0 ∨ (1 : ℤ) = 1) c
  rw [km_e]; nlinarith

/-- The term `c` of `a_N`. -/
noncomputable def km_te (p N c : ℤ) : K⟦X⟧ := (c.negOnePow : K⟦X⟧) * X ^ (2 * (km_e p N c).toNat)

lemma km_tendsto_e {p : ℤ} (hp : p = 0 ∨ p = 1) (N : ℤ) :
    Tendsto (fun c : ℤ ↦ 2 * (km_e p N c).toNat) cofinite atTop := by
  refine tendsto_atTop.2 fun b ↦ eventually_cofinite.2 ?_
  refine (Set.finite_Icc (-(b : ℤ) - 1) (b + 1)).subset fun c hc ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le] at hc
  have h1 := km_e_ge hp N c
  have h2 := km_e_nonneg hp N c
  have h3 := Int.toNat_of_nonneg h2
  rw [Set.mem_Icc]
  rcases abs_cases c with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at h1 <;> omega

lemma km_hasSum_te {p : ℤ} (hp : p = 0 ∨ p = 1) (N : ℤ) :
    HasSum (km_te (K := K) p N) (∑' c, km_te p N c) :=
  (km_summable (km_tendsto_e hp N) fun _ ↦ dvd_mul_left _ _).hasSum

/-- `a_N = Σ_c (−1)^c Q^{c(c+1)/2 + (N−c)² + p(N−c)}`. -/
noncomputable def km_a (p N : ℤ) : K⟦X⟧ := ∑' c, km_te p N c

lemma km_tri_add_two (c : ℤ) : (km_tri (c + 2) : ℤ) = km_tri c + 2 * c + 3 := by
  have h1 := km_tri_two c
  have h2 := km_tri_two (c + 2)
  linarith

/-- `Q^{m₁}·a_{N+3} = Q^{m₂}·a_N` with `m₂ − m₁ = 2N + 4 + p`. -/
lemma km_a_rec {p : ℤ} (hp : p = 0 ∨ p = 1) (N : ℤ) :
    (X : K⟦X⟧) ^ (2 * (-(2 * N + 4 + p)).toNat) * km_a p (N + 3) =
      X ^ (2 * (2 * N + 4 + p).toNat) * km_a p N := by
  have h1 := ((Equiv.addRight (2 : ℤ)).hasSum_iff.2 (km_hasSum_te (K := K) hp (N + 3))).mul_left
    ((X : K⟦X⟧) ^ (2 * (-(2 * N + 4 + p)).toNat))
  have h2 := (km_hasSum_te (K := K) hp N).mul_left ((X : K⟦X⟧) ^ (2 * (2 * N + 4 + p).toNat))
  refine h1.unique (h2.congr_fun fun c ↦ ?_)
  have he : km_e p (N + 3) (c + 2) = km_e p N c + (2 * N + 4 + p) := by
    rw [km_e, km_e, km_tri_add_two]; ring
  have n1 := km_e_nonneg hp (N + 3) (c + 2)
  have n2 := km_e_nonneg hp N c
  simp only [Function.comp_apply, Equiv.coe_addRight, km_te]
  rw [Int.negOnePow_add, show (2 : ℤ).negOnePow = 1 from rfl, mul_one, mul_left_comm,
    ← pow_add, mul_left_comm (X ^ _), ← pow_add]
  congr 2
  omega

/-! ## The target coefficients `b_N` -/

/-- `b_N`: `Q^{N(N+1+p)/3}` for `N ≡ 0`, `−Q^{N(N+1+p)/3}` for `N ≡ 2 − p` (mod 3), else `0`. -/
noncomputable def km_b (p N : ℤ) : K⟦X⟧ :=
  if N % 3 = 0 then X ^ (2 * (N * (N + 1 + p) / 3).toNat)
  else if N % 3 = 2 - p then -X ^ (2 * (N * (N + 1 + p) / 3).toNat) else 0

lemma km_b_exp {p : ℤ} (hp : p = 0 ∨ p = 1) (N : ℤ) (h : N % 3 = 0 ∨ N % 3 = 2 - p) :
    3 * (N * (N + 1 + p) / 3) = N * (N + 1 + p) ∧ 0 ≤ N * (N + 1 + p) := by
  obtain ⟨j, hj⟩ : ∃ j, N = 3 * j + N % 3 := ⟨N / 3, by omega⟩
  rcases h with h | h <;> rw [h] at hj <;> subst hj
  · refine ⟨Int.mul_ediv_cancel' ⟨j * (3 * j + 1 + p), by ring⟩, ?_⟩
    rcases le_or_gt 0 j with hj | hj
    · rcases hp with rfl | rfl <;> positivity
    · rcases hp with rfl | rfl <;> nlinarith
  · refine ⟨Int.mul_ediv_cancel' ⟨(3 * j + 2 - p) * (j + 1), by ring⟩, ?_⟩
    rcases le_or_gt 0 j with hj | hj
    · rcases hp with rfl | rfl <;> nlinarith
    · rcases hp with rfl | rfl <;> nlinarith

lemma km_b_rec {p : ℤ} (hp : p = 0 ∨ p = 1) (N : ℤ) :
    (X : K⟦X⟧) ^ (2 * (-(2 * N + 4 + p)).toNat) * km_b p (N + 3) =
      X ^ (2 * (2 * N + 4 + p).toNat) * km_b p N := by
  have hr : (N + 3) % 3 = N % 3 := by omega
  by_cases h : N % 3 = 0 ∨ N % 3 = 2 - p
  · obtain ⟨e1, n1⟩ := km_b_exp hp N h
    obtain ⟨e2, n2⟩ := km_b_exp hp (N + 3) (by rw [hr]; exact h)
    have key : (-(2 * N + 4 + p)).toNat + ((N + 3) * (N + 3 + 1 + p) / 3).toNat =
        (2 * N + 4 + p).toNat + (N * (N + 1 + p) / 3).toNat := by
      have : (N + 3) * (N + 3 + 1 + p) = N * (N + 1 + p) + 3 * (2 * N + 4 + p) := by ring
      omega
    have hx : ∀ a b : ℕ, (X : K⟦X⟧) ^ (2 * a) * X ^ (2 * b) = X ^ (2 * (a + b)) := fun a b ↦ by
      rw [← pow_add, mul_add]
    rcases h with h | h
    · have c1 : (N + 3) % 3 = 0 := by omega
      simp only [km_b, c1, h, ↓reduceIte]
      rw [hx, hx, key]
    · have hp2 : ¬ (2 - p = 0) := by omega
      have c1 : (N + 3) % 3 = 2 - p := by omega
      simp only [km_b, c1, h, hp2, ↓reduceIte]
      rw [mul_neg, mul_neg, hx, hx, key]
  · obtain ⟨h1, h2⟩ := not_or.1 h
    have c0 : ¬ (N + 3) % 3 = 0 := by omega
    have c1 : ¬ (N + 3) % 3 = 2 - p := by omega
    simp only [km_b, c0, c1, h1, h2, ↓reduceIte, mul_zero]

/-! ## `a_N = (Q)∞·b_N` -/

lemma km_rel {f g : ℤ → K⟦X⟧} {a b : K⟦X⟧} (σ : ℤ ≃ ℤ) (hf : HasSum f a) (hg : HasSum g b)
    (h : ∀ c, f (σ c) = -g c) : a = -b :=
  ((σ.hasSum_iff.2 hf).congr_fun fun c ↦ (h c).symm).unique hg.neg

lemma km_te_flip {p p' N N' c c' : ℤ} (he : km_e p N c' = km_e p' N' c)
    (hs : c'.negOnePow = -c.negOnePow) : (km_te p N c' : K⟦X⟧) = -km_te p' N' c := by
  rw [km_te, km_te, he, hs, Units.val_neg, Int.cast_neg]; ring

lemma km_negOnePow_flip (a c : ℤ) (ha : Odd a) : (a - c).negOnePow = -c.negOnePow := by
  rw [Int.negOnePow_sub, Int.negOnePow_odd _ ha, neg_one_mul]

lemma km_a_zero {p : ℤ} (hp : p = 0 ∨ p = 1) :
    (km_a p 0 : K⟦X⟧) = ((X : K⟦X⟧) ^ 2; X ^ 2)_∞ := by
  have hP := hasSum_qPochhammerInf_self (R := K⟦X⟧) (q := X ^ 2) isTopNil_X2
  have ht : ∀ k : ℤ, (k.negOnePow • ((X : K⟦X⟧) ^ 2) ^ pentagonal k) =
      (k.negOnePow : K⟦X⟧) * X ^ (2 * pentagonal k) := fun k ↦ by
    rw [Units.smul_def, zsmul_eq_mul, ← pow_mul]
  simp_rw [ht] at hP
  rcases hp with rfl | rfl
  · refine (km_hasSum_te (Or.inl rfl) 0).unique
      (((Equiv.neg ℤ).hasSum_iff.2 hP).congr_fun fun c ↦ ?_)
    have h1 := km_tri_two c
    have h2 := two_mul_natCast_pentagonal_neg c
    have e : km_e 0 0 c = (pentagonal (-c) : ℤ) := by rw [km_e]; ring_nf at *; linarith
    simp only [Function.comp_apply, Equiv.neg_apply, km_te, Int.negOnePow_neg, e, Int.toNat_natCast]
  · refine (km_hasSum_te (Or.inr rfl) 0).unique (hP.congr_fun fun c ↦ ?_)
    have h1 := km_tri_two c
    have h2 := two_mul_natCast_pentagonal c
    have e : km_e 1 0 c = (pentagonal c : ℤ) := by rw [km_e]; ring_nf at *; linarith
    simp only [km_te, e, Int.toNat_natCast]

lemma km_a_vanish {p N : ℤ} (hp : p = 0 ∨ p = 1) (h2 : (2 : K) ≠ 0) (a : ℤ) (ha : Odd a)
    (he : ∀ c, km_e p N (a - c) = km_e p N c) : (km_a p N : K⟦X⟧) = 0 := by
  have h := km_rel (Equiv.subLeft a) (km_hasSum_te (K := K) hp N) (km_hasSum_te hp N)
    fun c ↦ km_te_flip (he c) (km_negOnePow_flip a c ha)
  have h2' : (2 : K⟦X⟧) ≠ 0 := by
    intro h0; apply h2
    have h' := congrArg (constantCoeff (R := K)) h0
    rwa [map_zero, map_ofNat] at h'
  rw [km_a]
  have : (2 : K⟦X⟧) * ∑' c, km_te p N c = 0 := by rw [two_mul]; nth_rw 1 [h]; ring
  exact (mul_eq_zero.1 this).resolve_left h2'

lemma km_a_neg {p N N' : ℤ} (hp : p = 0 ∨ p = 1) (a : ℤ) (ha : Odd a)
    (he : ∀ c, km_e p N (a - c) = km_e p N' c) : (km_a p N : K⟦X⟧) = -km_a p N' :=
  km_rel (Equiv.subLeft a) (km_hasSum_te (K := K) hp N) (km_hasSum_te hp N')
    fun c ↦ km_te_flip (he c) (km_negOnePow_flip a c ha)

lemma km_ind3 {P : ℤ → Prop} (N₀ : ℤ) (h0 : P N₀) (h1 : P (N₀ + 1)) (h2 : P (N₀ + 2))
    (hs : ∀ N, P N ↔ P (N + 3)) (N : ℤ) : P N := by
  have base : ∀ r : ℤ, 0 ≤ r → r < 3 → P (N₀ + r) := fun r hr0 hr3 ↦ by
    obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    · simpa using h0
    · exact h1
    · exact h2
  have step : ∀ M : ℤ, P M → ∀ j : ℤ, P (M + 3 * j) := fun M hM j ↦ by
    induction j using Int.induction_on with
    | zero => simpa using hM
    | succ i ih => rw [show M + 3 * (i + 1) = M + 3 * i + 3 by ring]; exact (hs _).1 ih
    | pred i ih =>
      rw [show M + 3 * (-i - 1) = M + 3 * -i - 3 by ring]
      exact (hs _).2 (by rw [sub_add_cancel]; exact ih)
  have := step _ (base ((N - N₀) % 3) (Int.emod_nonneg _ (by norm_num))
    (Int.emod_lt_of_pos _ (by norm_num))) ((N - N₀) / 3)
  rwa [show N₀ + (N - N₀) % 3 + 3 * ((N - N₀) / 3) = N by omega] at this

/-- `a_N = (Q)∞·b_N` for every `N`. -/
lemma km_a_eq {p : ℤ} (hp : p = 0 ∨ p = 1) (h2 : (2 : K) ≠ 0) (N : ℤ) :
    (km_a p N : K⟦X⟧) = ((X : K⟦X⟧) ^ 2; X ^ 2)_∞ * km_b p N := by
  set Pq : K⟦X⟧ := ((X : K⟦X⟧) ^ 2; X ^ 2)_∞
  have hs : ∀ N, (km_a p N : K⟦X⟧) = Pq * km_b p N ↔ km_a p (N + 3) = Pq * km_b p (N + 3) := by
    intro N
    have ha := km_a_rec (K := K) hp N
    have hb := km_b_rec (K := K) hp N
    have n1 : (X : K⟦X⟧) ^ (2 * (-(2 * N + 4 + p)).toNat) ≠ 0 := pow_ne_zero _ X_ne_zero
    have n2 : (X : K⟦X⟧) ^ (2 * (2 * N + 4 + p).toNat) ≠ 0 := pow_ne_zero _ X_ne_zero
    constructor
    · intro h
      refine mul_left_cancel₀ n1 ?_
      rw [ha, h]; linear_combination -Pq * hb
    · intro h
      refine mul_left_cancel₀ n2 ?_
      rw [← ha, h]; linear_combination Pq * hb
  have hb0 : (km_b p 0 : K⟦X⟧) = 1 := by simp [km_b]
  have h0 : (km_a p 0 : K⟦X⟧) = Pq * km_b p 0 := by rw [hb0, mul_one, km_a_zero hp]
  rcases hp with rfl | rfl
  · refine km_ind3 (-1) ?_ (by simpa using h0) ?_ hs N
    · have e := km_a_neg (K := K) (N := -1) (N' := 0) (Or.inl rfl) (-1) ⟨-1, by ring⟩
        fun c ↦ by
          have := km_tri_two c; have := km_tri_two (-1 - c); rw [km_e, km_e]; ring_nf at *
          linarith
      rw [e, h0, hb0]; simp [km_b]
    · have e := km_a_vanish (K := K) (N := 1) (Or.inl rfl) h2 1 odd_one fun c ↦ by
        have := km_tri_two c; have := km_tri_two (1 - c); rw [km_e, km_e]; ring_nf at *
        linarith
      rw [show (-1 : ℤ) + 2 = 1 by norm_num, e]; simp [km_b]
  · refine km_ind3 (-2) ?_ ?_ (by simpa using h0) hs N
    · have e := km_a_neg (K := K) (N := -2) (N' := 0) (Or.inr rfl) (-1) ⟨-1, by ring⟩
        fun c ↦ by
          have := km_tri_two c; have := km_tri_two (-1 - c); rw [km_e, km_e]; ring_nf at *
          linarith
      rw [e, h0, hb0]; simp [km_b]
    · have e := km_a_vanish (K := K) (N := -1) (Or.inr rfl) h2 (-1) ⟨-1, by ring⟩ fun c ↦ by
        have := km_tri_two c; have := km_tri_two (-1 - c); rw [km_e, km_e]; ring_nf at *
        linarith
      rw [show (-2 : ℤ) + 1 = -1 by norm_num, e]; simp [km_b]

/-! ## The series in `K[z, z⁻¹][[s]]` -/

lemma km_continuous_ι : Continuous (ι (K := K)) := PowerSeries.DiscreteTopology.continuous_map

lemma km_ι_te (p N c : ℤ) : ι (km_te p N c : K⟦X⟧) =
    (c.negOnePow : ZR K) * X ^ (2 * (km_e p N c).toNat) := by
  rw [km_te, map_mul, map_intCast, map_pow, ι_X]

/-- The term `n` of `θ_p = Σ_n Q^{n² + pn} z^{2n+p}`. -/
noncomputable def km_thf (p n : ℤ) : ZR K := Q ^ (n ^ 2 + p * n).toNat * z (2 * n + p)

lemma km_hasSum_thf {p : ℤ} (hp : p = 0 ∨ p = 1) :
    HasSum (km_thf (K := K) p) (∑' n, km_thf p n) := by
  refine (km_summable (n := fun n : ℤ ↦ 2 * (n ^ 2 + p * n).toNat) ?_ fun n ↦
    ⟨z (2 * n + p), by rw [km_thf, Q, ← pow_mul]⟩).hasSum
  refine tendsto_atTop.2 fun b ↦ eventually_cofinite.2 ?_
  refine (Set.finite_Icc (-(b : ℤ) - 1) (b + 1)).subset fun c hc ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le] at hc
  have h1 := km_quad_ge hp c
  have h2 := km_quad_nonneg hp c
  have h3 := Int.toNat_of_nonneg h2
  rw [Set.mem_Icc]
  generalize c ^ 2 + p * c = u at *
  rcases abs_cases c with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at h1 <;> omega

lemma km_Θ₀_hasSum : HasSum (km_Jf (Q : ZR K) 2) Θ₀ := by
  convert km_hasSum_Jf (isTopNil_Q (K := K)) 2 using 1
  rw [Θ₀, mul_comm (Q : ZR K) (z 2)]; ring

/-- `Θ″·θ_p = Σ_N a_N z^{2N+p}`. -/
lemma km_hasSum_lhs {p : ℤ} (hp : p = 0 ∨ p = 1) :
    HasSum (fun N ↦ ι (km_a p N) * z (2 * N + p)) (Θ₀ * ∑' n, km_thf (K := K) p n) := by
  have hprod := (km_Θ₀_hasSum (K := K)).mul_of_nonarchimedean (km_hasSum_thf (K := K) hp)
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun x ↦ (x.2, x.1 - x.2), invFun := fun y ↦ (y.1 + y.2, y.1),
      left_inv := fun x ↦ by simp, right_inv := fun y ↦ by simp }
  refine (e.hasSum_iff.2 hprod).prod_fiberwise fun N ↦ ?_
  refine (((km_hasSum_te (K := K) hp N).map ι km_continuous_ι).mul_right (z (2 * N + p))).congr_fun
    fun c ↦ ?_
  have hq := km_quad_nonneg hp (N - c)
  have ht : (km_e p N c).toNat = km_tri c + ((N - c) ^ 2 + p * (N - c)).toNat := by
    rw [km_e]; generalize (N - c) ^ 2 + p * (N - c) = u at hq ⊢; omega
  simp only [Function.comp_apply, e, Equiv.coe_fn_mk, km_Jf, km_thf, km_ι_te, ht, Q]
  rw [mul_add, pow_add, ← pow_mul, ← pow_mul]
  simp only [mul_assoc, mul_left_comm (z _ : ZR K), ← z_add]
  ring_nf

/-- `z⁻¹(ϑ_ρ − ϑ_{−ρ}) = Σ_N b_N z^{2N+p}` for `k = 2`, `ρ = p + 1`. -/
lemma km_hasSum_rhs {p : ℤ} (hp : p = 0 ∨ p = 1) :
    HasSum (fun N ↦ ι (km_b p N) * z (2 * N + p))
      (z (-1) * (ϑ (K := K) 2 (p + 1) - ϑ 2 (-(p + 1)))) := by
  set g : ℤ → ZR K := fun N ↦ ι (km_b p N) * z (2 * N + p)
  have hA := (hasSum_ϑ (K := K) 2 (p + 1) (by rcases hp with rfl | rfl <;> norm_num)).mul_left
    (z (-1))
  have hB := (hasSum_ϑ (K := K) 2 (-(p + 1)) (by rcases hp with rfl | rfl <;> norm_num)).mul_left
    (-z (-1))
  have h1 := km_resid (g := g) (fun j ↦ -3 * j) (fun a b h ↦ by simpa using h)
    (fun N ↦ N % 3 = 0) (fun c hc ↦ ⟨-(c / 3), by omega⟩) (fun j ↦ by omega) hA fun j ↦ by
      have hd : -3 * j * (-3 * j + 1 + p) / 3 = aE 2 (p + 1) j := by
        rw [show -3 * j * (-3 * j + 1 + p) = 3 * aE 2 (p + 1) j by rw [aE]; push_cast; ring,
          Int.mul_ediv_cancel_left _ (by norm_num)]
      simp only [g, km_b, show -3 * j % 3 = 0 by omega, ↓reduceIte, hd, map_pow, ι_X]
      simp only [mul_left_comm (z (-1) : ZR K), ← z_add]
      ring_nf
  have h2 := km_resid (g := g) (fun j ↦ -1 - p - 3 * j) (fun a b h ↦ by simpa using h)
    (fun N ↦ N % 3 = 2 - p) (fun c hc ↦ ⟨(-1 - p - c) / 3, by omega⟩)
    (fun j ↦ by rcases hp with rfl | rfl <;> omega) hB fun j ↦ by
      have hd : (-1 - p - 3 * j) * (-1 - p - 3 * j + 1 + p) / 3 = aE 2 (-(p + 1)) j := by
        rw [show (-1 - p - 3 * j) * (-1 - p - 3 * j + 1 + p) = 3 * aE 2 (-(p + 1)) j by
          rw [aE]; push_cast; ring, Int.mul_ediv_cancel_left _ (by norm_num)]
      have h0 : ¬ (-1 - p - 3 * j) % 3 = 0 := by rcases hp with rfl | rfl <;> omega
      have h3 : (-1 - p - 3 * j) % 3 = 2 - p := by rcases hp with rfl | rfl <;> omega
      have hp2 : ¬ (2 - p = 0) := by omega
      simp only [g, km_b, h3, hp2, ↓reduceIte, hd, map_neg, map_pow, ι_X]
      simp only [neg_mul, mul_left_comm (z (-1) : ZR K), ← z_add]
      ring_nf
  convert h1.add h2 using 1
  · funext N
    have hp2 : ¬ (2 - p = 0) := by omega
    by_cases h0 : N % 3 = 0
    · have : ¬ (0 : ℤ) = 2 - p := by omega
      simp only [h0, this, ↓reduceIte, add_zero]
    · by_cases h3 : N % 3 = 2 - p
      · simp only [h3, hp2, ↓reduceIte, zero_add]
      · simp only [g, km_b, h0, h3, ↓reduceIte, map_zero, zero_mul, add_zero]
  · ring

/-- **Theorem 152 (k = 2)** (v158). For `ρ = 1, 2`:
`𝒳_{1,ρ}(z) = (1/(Q)∞)·Σ_n Q^{n² + (ρ−1)n}·z^{ρ−1+2n}`.

Scope: in `K[z, z⁻¹][[s]]`, `K` a field with `2 ≠ 0`, `Q = s²`; `𝒳_{1,ρ} = Σ_κ Y_κ(1, ρ)H_κ/(Q)_κ`
is `km_Xk 2 1 ρ` (v151); stated multiplied by `(Q)∞`. The proof is not the addendum's (which uses
Corollary 30 of v156): the coefficients of `Θ″·Σ_n Q^{n²+(ρ−1)n} z^{ρ−1+2n}` satisfy a three-step
recurrence, the starting values come from Euler's pentagonal number theorem and two involutions,
and `Θ″·𝒳_{1,ρ} = z⁻¹(ϑ_ρ − ϑ_{−ρ})` (Lemma P135) with `Θ″ ≠ 0` gives the claim.

[formalises: v158 Theorem 152 (k = 2)] -/
theorem theorem152_k2 (h2 : (2 : K) ≠ 0) (ρ : ℤ) (hρ : ρ = 1 ∨ ρ = 2) :
    (Q; Q)_∞ * km_Xk 2 1 ρ = ∑' n : ℤ, (Q : ZR K) ^ (n ^ 2 + (ρ - 1) * n).toNat *
      z (2 * n + (ρ - 1)) := by
  set p := ρ - 1 with hpdef
  have hp : p = 0 ∨ p = 1 := by omega
  have hρp : ρ = p + 1 := by omega
  have hι : ι (((X : K⟦X⟧) ^ 2; X ^ 2)_∞) = (Q; Q)_∞ := by
    rw [map_qPochhammerInf (ι (K := K)) km_continuous_ι _ isTopNil_X2, map_pow, ι_X, ← Q]
  have hL := km_hasSum_lhs (K := K) hp
  have hR := (km_hasSum_rhs (K := K) hp).mul_left (ι (((X : K⟦X⟧) ^ 2; X ^ 2)_∞))
  have hE : Θ₀ * ∑' n, km_thf (K := K) p n =
      ι (((X : K⟦X⟧) ^ 2; X ^ 2)_∞) * (z (-1) * (ϑ 2 (p + 1) - ϑ 2 (-(p + 1)))) := by
    refine hL.unique (hR.congr_fun fun N ↦ ?_)
    rw [km_a_eq hp h2, map_mul]; ring
  refine mul_left_cancel₀ (km_Θ₀_ne_zero h2) ?_
  rw [show Θ₀ * ((Q; Q)_∞ * km_Xk 2 1 ρ) = (Q; Q)_∞ * (Θ₀ * km_Xk 2 1 ρ) by ring,
    km_Θ₀_Xk h2 2 ρ (by omega) (by omega)]
  change _ = Θ₀ * ∑' n, km_thf (K := K) p n
  rw [hE, hι, hρp]

/-- **Theorem 152** (v158), both parts: `k = 2` (`theorem152_k2`) and `k = 3` (`theorem152_k3`).

Scope: in `K[z, z⁻¹][[s]]`, `K` a field with `2 ≠ 0`, `Q = s²`; as in the parts (the formulas
multiplied by their denominators).

[formalises: v158 Theorem 152] -/
theorem theorem152 (h2 : (2 : K) ≠ 0) :
    (∀ ρ : ℤ, ρ = 1 ∨ ρ = 2 → (Q; Q)_∞ * km_Xk 2 1 ρ = ∑' n : ℤ, (Q : ZR K) ^
      (n ^ 2 + (ρ - 1) * n).toNat * z (2 * n + (ρ - 1))) ∧
    (2 * (Q; Q)_∞ * km_Xk 3 1 1 = (-X; Q)_∞ * km_thp + (X; Q)_∞ * (km_thm : ZR K) ∧
    2 * X * (Q; Q)_∞ * km_Xk 3 1 3 = (-X; Q)_∞ * km_thp - (X; Q)_∞ * (km_thm : ZR K) ∧
    (Q; Q)_∞ * km_Xk 3 1 2 = (-Q; Q)_∞ * (km_tht : ZR K)) :=
  ⟨fun ρ hρ ↦ theorem152_k2 h2 ρ hρ, theorem152_k3 h2⟩

end MockTheta.KM
