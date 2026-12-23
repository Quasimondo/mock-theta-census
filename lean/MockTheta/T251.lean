module

public import MockTheta.S251
public import MockTheta.K154Thm
import Mathlib.Tactic

/-!
# v251 Lemma P340 (2): `π_κ(1; q)` is the `π_κ` of v154

The polynomials `π_κ(x; q)` of Lemma P340 (`rk_π340`, `π₀ = 0`,
`π_{κ+1}(x) = q π_κ(qx) + qx π_κ(x) + q^{κ+1}x^κ`) at `x = 1` are the polynomials of v154
(`π₀ = 0`, `π₁ = q`, `π_{κ+2} = q^{κ+2}π_κ + q π_{κ+1} + q^{κ+2}(1 + h_κ)`, `h_κ = H_κ(q; q)`).

The proof of v251: Lemma P340 (1) at `x = 1` gives `π_κ(1) ≡ v_κ^{(M)}(1) − 𝒢_κ^{(M)}` modulo
`(q)_M`; the exact finite identities for the three-term combinations of `v^{(M)}` and `𝒢^{(M)}`
then give the recurrence of v154 for `π_κ(1)` modulo `(q)_M`, for every `M`. In place of the
degree of `(q)_M` we use the ring `ℤ[q]/(q^M − 1)`, where `(q)_M = 0` and `q` is a unit: the
defect of the recurrence, a polynomial in `ℤ[q]`, is divisible by `q^M − 1` for every `M ≥ 1`,
hence zero.
-/

@[expose] public section

open Finset Polynomial
open scoped QTheory PowerSeries

namespace MockTheta.T2

open MockTheta.BlrRoots

variable {R : Type*} [CommRing R]

/-- The polynomials `π_κ` of v154 in the variable `q`: `π₀ = 0`, `π₁ = q`,
`π_{κ+2} = q^{κ+2}π_κ + q π_{κ+1} + q^{κ+2}(1 + h_κ)` with `h_κ = H_κ(q; q)`. -/
def t2_πv (q : R) : ℕ → R
  | 0 => 0
  | 1 => q
  | κ + 2 => q ^ (κ + 2) * t2_πv q κ + q * t2_πv q (κ + 1) + q ^ (κ + 2) * (1 + blc_H q κ q)

/-- `H_{m+1}(q) = H_m(q) + q^{m+1} H_m(1)` (the second `q`-Pascal rule). -/
lemma t2_H_q_succ (q : R) (m : ℕ) :
    blc_H q (m + 1) q = blc_H q m q + q ^ (m + 1) * blc_H q m 1 := by
  rw [blc_H, sum_qChoose_succ_mul', blc_H, blc_H, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk' : m - k + (k + 1) = m + 1 := by have := mem_range.1 hk; omega
  rw [← pow_add, hk']
  ring

/-- `H_{m+1}(1) = H_m(q) + H_m(1)`. -/
lemma t2_H_one_succ (q : R) (m : ℕ) : blc_H q (m + 1) 1 = blc_H q m q + blc_H q m 1 := by
  rw [rk_H_succ, mul_one, one_mul]

/-- The three-term combination of `v^{(M)}(1)`, exactly:
`v_{κ+2} − q v_{κ+1} − q^{κ+2} v_κ = q^{κ+2}(H_κ(q) − (q)_M H_{κ+M}(q))`. -/
lemma t2_v_rec (q : R) (κ M : ℕ) :
    rk_v340 q (κ + 2) M 1 - q * rk_v340 q (κ + 1) M 1 - q ^ (κ + 2) * rk_v340 q κ M 1 =
      q ^ (κ + 2) * (blc_H q κ q - (q; q)_M * blc_H q (κ + M) q) := by
  induction M with
  | zero => simp [rk_v340]
  | succ M ih =>
    simp only [rk_v340, sum_range_succ, mul_add] at ih ⊢
    have h1 := t2_H_one_succ q (κ + M + 1)
    have h2 := t2_H_q_succ q (κ + M)
    have hP : (q; q)_(M + 1) = (q; q)_M * (1 - q * q ^ M) := qPochhammer_succ'
    rw [show κ + 2 + M = κ + M + 1 + 1 by ring, show κ + 1 + M = κ + M + 1 by ring,
      show κ + (M + 1) = κ + M + 1 by ring, hP] at *
    linear_combination ih + q ^ (κ + 2) * (q; q)_M * q ^ (M + 1) * h1 + q ^ (κ + 2) * (q; q)_M * h2

section unit

variable {q qi : R} (hq : q * qi = 1)
include hq

/-- The three-term combination of `𝒢^{(M+1)} = 𝒢^{(M+1)}_κ(q)` (`rk_G340` at `x = 1`), exactly:
`𝒢_{κ+2} − q𝒢_{κ+1} − q^{κ+2}𝒢_κ = −q^{κ+2} + (q)_{M+1} q^{κ+2} q^{−(M+1)(M+κ+2)}`. -/
lemma t2_G_rec (κ M : ℕ) :
    rk_G340 q qi (κ + 2) (M + 1) 1 - q * rk_G340 q qi (κ + 1) (M + 1) 1 -
        q ^ (κ + 2) * rk_G340 q qi κ (M + 1) 1 =
      -q ^ (κ + 2) + (q; q)_(M + 1) * q ^ (κ + 2) * qi ^ ((M + 1) * (M + κ + 2)) := by
  induction M with
  | zero =>
    have e : q ^ (κ + 2) * qi ^ (κ + 2) = 1 := by rw [← mul_pow, hq, one_pow]
    simp only [rk_G340, one_pow, one_mul, mul_one, zero_add, range_one, sum_singleton,
      qPochhammer_zero, qPochhammer_one, show (1 : ℕ) * (κ + 2) = κ + 2 by ring]
    linear_combination (q - 1) * e
  | succ M ih =>
    simp only [rk_G340, one_pow, one_mul, mul_one] at ih ⊢
    rw [sum_range_succ _ (M + 1), sum_range_succ _ (M + 1), sum_range_succ _ (M + 1),
      qPochhammer_succ' (n := M + 1)]
    have f1 : q ^ (κ + 2) * qi ^ ((M + 1 + 1) * (M + 1 + κ + 2)) =
        qi ^ ((M + 1) * (M + 1 + 1) + (κ + 2) * (M + 1)) := by
      rw [show (M + 1 + 1) * (M + 1 + κ + 2) =
        (κ + 2) + ((M + 1) * (M + 1 + 1) + (κ + 2) * (M + 1)) by ring, rk_pow_cancel hq]
    have f2 : q ^ (κ + 2 + (M + 1)) * qi ^ ((M + 1 + 1) * (M + 1 + κ + 2)) =
        qi ^ ((M + 1) * (M + 1 + 1) + (κ + 1) * (M + 1)) := by
      rw [show (M + 1 + 1) * (M + 1 + κ + 2) =
        (κ + 2 + (M + 1)) + ((M + 1) * (M + 1 + 1) + (κ + 1) * (M + 1)) by ring,
        rk_pow_cancel hq]
    linear_combination ih - (q; q)_(M + 1) * f1 + q * (q; q)_(M + 1) * f2

/-- Where `(q)_M = 0` (`M ≥ 1`), `π_κ(1)` satisfies the recurrence of v154. -/
lemma t2_rec_of_poch (M : ℕ) (hM : (q; q)_(M + 1) = 0) (κ : ℕ) :
    rk_π340 q (κ + 2) 1 - q * rk_π340 q (κ + 1) 1 - q ^ (κ + 2) * rk_π340 q κ 1 =
      q ^ (κ + 2) * (1 + blc_H q κ q) := by
  have e : ∀ k, rk_π340 q k 1 = rk_v340 q k (M + 1) 1 - rk_G340 q qi k (M + 1) 1 := fun k ↦ by
    obtain ⟨c, hc⟩ := lemmaP340_1 hq k (M + 1) 1
    rw [hc, hM]; ring
  have hv := t2_v_rec q κ (M + 1)
  have hG := t2_G_rec hq κ M
  rw [hM] at hv hG
  rw [e, e, e]
  linear_combination hv - hG

end unit

/-- `π_κ` commutes with ring homomorphisms. -/
lemma t2_map_π {S : Type*} [CommRing S] (f : R →+* S) (q : R) (κ : ℕ) (x : R) :
    f (rk_π340 q κ x) = rk_π340 (f q) κ (f x) := by
  induction κ generalizing x with
  | zero => simp [rk_π340]
  | succ κ ih => simp [rk_π340, ih]

/-- `H_m` commutes with ring homomorphisms. -/
lemma t2_map_H {S : Type*} [CommRing S] (f : R →+* S) (q : R) (m : ℕ) (x : R) :
    f (blc_H q m x) = blc_H (f q) m (f x) := by
  simp [blc_H, map_qChoose]

/-- The defect of the recurrence of v154 for `π_κ(1; q)`, a polynomial in `ℤ[q]`. -/
noncomputable def t2_D (κ : ℕ) : ℤ[X] :=
  rk_π340 X (κ + 2) 1 - X * rk_π340 X (κ + 1) 1 - X ^ (κ + 2) * rk_π340 X κ 1 -
    X ^ (κ + 2) * (1 + blc_H X κ X)

lemma t2_D_dvd (κ M : ℕ) : (X ^ (M + 1) - 1 : ℤ[X]) ∣ t2_D κ := by
  set f := X ^ (M + 1) - (1 : ℤ[X])
  rw [← AdjoinRoot.mk_eq_zero]
  have hr : AdjoinRoot.root f ^ (M + 1) = 1 := by
    have := AdjoinRoot.eval₂_root f
    simp only [f, eval₂_sub, eval₂_X_pow, eval₂_one] at this
    exact sub_eq_zero.1 this
  have hq : AdjoinRoot.root f * AdjoinRoot.root f ^ M = 1 := by rw [← pow_succ']; exact hr
  have hM : (AdjoinRoot.root f; AdjoinRoot.root f)_(M + 1) = 0 := by
    rw [qPochhammer_succ', ← pow_succ', hr, sub_self, mul_zero]
  have h := t2_rec_of_poch hq M hM κ
  simp only [t2_D, map_sub, map_mul, map_add, map_pow, map_one, t2_map_π, t2_map_H,
    AdjoinRoot.mk_X]
  rw [h, sub_self]

lemma t2_D_eq_zero (κ : ℕ) : t2_D κ = 0 := by
  by_contra h
  have hd := natDegree_le_of_dvd (t2_D_dvd κ (t2_D κ).natDegree) h
  rw [natDegree_sub_eq_left_of_natDegree_lt (by simp), natDegree_X_pow] at hd
  omega

/-- The recurrence of v154 for `π_κ(1; q)`, in any commutative ring. -/
lemma t2_rec (q : R) (κ : ℕ) :
    rk_π340 q (κ + 2) 1 = q ^ (κ + 2) * rk_π340 q κ 1 + q * rk_π340 q (κ + 1) 1 +
      q ^ (κ + 2) * (1 + blc_H q κ q) := by
  have h := congrArg (eval₂RingHom (Int.castRingHom R) q) (t2_D_eq_zero κ)
  simp only [t2_D, map_sub, map_mul, map_add, map_pow, map_one, map_zero, t2_map_π, t2_map_H,
    coe_eval₂RingHom, eval₂_X] at h
  linear_combination h

/-- **Lemma P340** (v251), part 2: at `x = 1`, `π_κ(1; q) = π_κ^{v154}(q)` for every `κ ≥ 0`.

[formalises: v251 Lemma P340 (2)]

Scope: in any commutative ring `R` and for any `q : R` (so identically in `ℤ[q]`); `π_κ(x; q)` is
`rk_π340` (the polynomials of part 1, `MockTheta/S251.lean`), `π_κ^{v154}` is `t2_πv`, defined by
the recurrence of v154 with `h_κ = H_κ(q; q)` (`blc_H q κ q`); `lemmaP340_2_km` identifies it with
`km_π` of `MockTheta/K154Thm.lean` at `q = Q = X²`. The proof is that of v251: part 1 at `x = 1`
(`lemmaP340_1`) and the exact identities for `v^{(M)}` and `𝒢^{(M)}` (`t2_v_rec`, `t2_G_rec`); the
degree argument "choose `M` with `deg (q)_M` large" is replaced by reduction modulo `q^M − 1`, where
`(q)_M = 0` (`t2_D_dvd`, `t2_D_eq_zero`). -/
theorem lemmaP340_2 (q : R) (κ : ℕ) : rk_π340 q κ 1 = t2_πv q κ := by
  induction κ using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [rk_π340, t2_πv]
  | more κ ih0 ih1 => rw [t2_rec, ih0, ih1, t2_πv]

/-- `t2_πv` at `q = X²` in `K⟦X⟧` is `km_π` of v154 (`MockTheta/K154Thm.lean`). -/
lemma t2_πv_km {K : Type*} [Field K] (κ : ℕ) :
    t2_πv ((PowerSeries.X : K⟦X⟧) ^ 2) κ = MockTheta.KM.km_π κ := by
  have hh : ∀ k, blc_H ((PowerSeries.X : K⟦X⟧) ^ 2) k (PowerSeries.X ^ 2) = MockTheta.KM.km_h k :=
    fun k ↦ by simp only [blc_H, MockTheta.KM.km_h, ← pow_mul]
  induction κ using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more κ ih0 ih1 => rw [t2_πv, MockTheta.KM.km_π, ih0, ih1, hh, ← pow_mul]

/-- Lemma P340 (2) in the setting of v154: `π_κ(1; Q) = km_π κ` in `K⟦X⟧`, `Q = X²`. -/
theorem lemmaP340_2_km {K : Type*} [Field K] (κ : ℕ) :
    rk_π340 ((PowerSeries.X : K⟦X⟧) ^ 2) κ 1 = MockTheta.KM.km_π κ := by
  rw [lemmaP340_2, t2_πv_km]

/-- **Lemma P340** (v251), both parts: (1) `v_κ^{(M)}(x) ≡ π_κ(x) + x^κ Σ_{n<M} (q)_n
q^{−n(n+1)−κn} xⁿ (mod (q)_M)` for every `κ`, `M`; (2) `π_κ(1; q) = π_κ^{v154}(q)`.

[formalises: v251 Lemma P340]

Scope: (1) is `lemmaP340_1` (`MockTheta/S251.lean`): any commutative ring with `q·qi = 1`, the
congruence as `∃ c, v = π + 𝒢 + (q)_M·c`; (2) is `lemmaP340_2`: any commutative ring, `π^{v154}` as
`t2_πv` (equal to `km_π` of v154 at `q = X²`, `lemmaP340_2_km`). -/
theorem lemmaP340.{u} :
    (∀ (S : Type u) [CommRing S] (q qi : S), q * qi = 1 → ∀ (κ M : ℕ) (x : S), ∃ c : S,
      rk_v340 q κ M x = rk_π340 q κ x + rk_G340 q qi κ M x + (q; q)_M * c) ∧
    ∀ (S : Type u) [CommRing S] (q : S) (κ : ℕ), rk_π340 q κ 1 = t2_πv q κ :=
  ⟨fun _ _ _ _ hq κ M x ↦ lemmaP340_1 hq κ M x, fun _ _ q κ ↦ lemmaP340_2 q κ⟩

end MockTheta.T2
