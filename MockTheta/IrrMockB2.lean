module

public import MockTheta.IrrMockDiv
public import MockTheta.IrrMockPade
import Mathlib.Tactic

/-!
# v240 Lemma P323 (b2): quasi-periodic cyclotomic divisibility

Over any commutative ring `S` with an element `ε`, `ε^N = 0`, `ε ∣ Q^p − 1` and
`ε ∣ (z₀; Q)_p` (`u`, `z₀` units), `A_{M,M}` and `B_{M,M}` vanish for `N ≤ ⌊M/p⌋`
(`AH_BH_eq_zero_quasi`). The proof is algebraic: `V_M(z₀) = 0` because `(z₀; Q)_M` has `N`
blocks `≡ (z₀; Q)_p ≡ 0 (mod ε)`; for `A`, the series `H = H_u(z; Q)` is a rational function
`T/D` in `S⟦z⟧` with `D(z₀)` a unit, by induction on the power of `ε` (the `p`-fold iteration
of the `q`-difference equation and `H(Q^p z) − H(z) ≡ 0 (mod ε)`), while `B H = A` in `S⟦z⟧`
because every remainder coefficient `r_m` vanishes. Then `D A = B T`, evaluated at `z₀`.

The specialisation `S = ℤ[X] ⧸ (Φ_d^N)`, `ε = Φ_d`, gives `cyc_pow_dvd_AH_BH_quasi`, and the
three classes of Theorem 255 give the divisors `gZp`, `gZm`, `gZ2`.
-/

@[expose] public section

open Finset Polynomial

namespace MockTheta.V239

section abstract

variable {S : Type*} [CommRing S]

/-! ### Blocks of Pochhammer symbols -/

lemma qb_blocks {I : Ideal S} (a Q : S) {p s : ℕ} (h : ∀ k, apoch a Q (s + p * k) p ∈ I) :
    ∀ N, apoch a Q s (p * N) ∈ I ^ N
  | 0 => by simp [apoch]
  | N + 1 => by
    rw [mul_add, mul_one, apoch_add, pow_succ]
    exact Ideal.mul_mem_mul (qb_blocks a Q h N) (h N)

lemma qb_apoch_mem_pow {I : Ideal S} (a Q : S) {p s N M : ℕ} (hp : 1 ≤ p) (hN : N ≤ M / p)
    (h : ∀ k, apoch a Q (s + p * k) p ∈ I) : apoch a Q s M ∈ I ^ N := by
  have h1 : N * p ≤ M := (Nat.le_div_iff_mul_le (by omega)).1 hN
  rw [show M = p * N + (M - p * N) by rw [mul_comm]; omega, apoch_add]
  exact Ideal.mul_mem_right _ _ (qb_blocks a Q h N)

lemma qb_bot {ε : S} {N : ℕ} (hε : ε ^ N = 0) : Ideal.span {ε} ^ N = ⊥ := by
  rw [Ideal.span_singleton_pow, hε, Ideal.span_singleton_eq_bot]

lemma qb_dvd_pow_sub_one {ε Q : S} {p : ℕ} (hQ : ε ∣ Q ^ p - 1) (k : ℕ) :
    ε ∣ Q ^ (p * k) - 1 := by
  refine hQ.trans ?_
  have := sub_dvd_pow_sub_pow (Q ^ p) 1 k
  rwa [one_pow, ← pow_mul] at this

/-- Every block `(Q^{s+1}; Q)_p` contains a factor `1 − Q^{p k}`. -/
lemma qb_Qblock {ε Q : S} {p : ℕ} (hp : 1 ≤ p) (hQ : ε ∣ Q ^ p - 1) (s : ℕ) :
    apoch Q Q s p ∈ Ideal.span {ε} := by
  rw [Ideal.mem_span_singleton]
  have hs := Nat.div_add_mod s p
  have hlt := Nat.mod_lt s (show p > 0 by omega)
  set i := p - 1 - s % p with hidef
  have hi : i ∈ range p := mem_range.2 (by omega)
  refine (dvd_neg.2 (qb_dvd_pow_sub_one hQ (s / p + 1))).trans
    ((?_ : _ ∣ _).trans (dvd_prod_of_mem _ hi))
  rw [← pow_succ', show s + i + 1 = p * (s / p + 1) by rw [mul_add, mul_one]; omega, neg_sub]

lemma qb_mk_Qp {ε Q : S} {p : ℕ} (hQ : ε ∣ Q ^ p - 1) :
    Ideal.Quotient.mk (Ideal.span {ε}) Q ^ p = 1 := by
  rw [← map_pow, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact hQ

/-- The blocks `(z₀ Q^{pk}; Q)_p ≡ (z₀; Q)_p ≡ 0 (mod ε)`. -/
lemma qb_zblock {ε Q z0 : S} {p : ℕ} (hQ : ε ∣ Q ^ p - 1) (hz : ε ∣ apoch z0 Q 0 p) (k : ℕ) :
    apoch z0 Q (0 + p * k) p ∈ Ideal.span {ε} := by
  set π := Ideal.Quotient.mk (Ideal.span {ε})
  have h1 := qb_mk_Qp hQ
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_apoch]
  have h2 : π (apoch z0 Q 0 p) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 hz)
  rw [map_apoch] at h2
  rw [← h2]
  unfold apoch
  refine prod_congr rfl fun i _ ↦ ?_
  rw [zero_add, zero_add, pow_add, pow_mul, h1, one_pow, one_mul]

lemma qb_VH_eq_apoch (Q z : S) (k : ℕ) : VH Q z k = (-1) ^ k * apoch z Q 0 k := by
  rw [VH_eq]
  congr 1
  refine prod_congr rfl fun i _ ↦ ?_
  rw [zero_add, mul_comm]

/-- An element whose image modulo a nilpotent `ε` is a unit is a unit. -/
lemma qb_isUnit_lift {ε x : S} {N : ℕ} (hε : ε ^ N = 0)
    (hx : IsUnit (Ideal.Quotient.mk (Ideal.span {ε}) x)) : IsUnit x := by
  obtain ⟨y', hy⟩ := hx.exists_right_inv
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y'
  rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq,
    Ideal.mem_span_singleton] at hy
  obtain ⟨t, ht⟩ := hy
  have hn : IsNilpotent (ε * t) := ⟨N, by rw [mul_pow, hε, zero_mul]⟩
  have : x * y = 1 + ε * t := by rw [← ht]; ring
  exact isUnit_of_mul_isUnit_left (this ▸ hn.isUnit_one_add)

/-! ### Power series -/

lemma qb_rescale_C (a c : S) : PowerSeries.rescale a (PowerSeries.C c) = PowerSeries.C c := by
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split_ifs with h
  · rw [h, pow_zero, one_mul]
  · rw [mul_zero]

/-- `(1 − Qⁱ z) H(Qⁱ z) = 1 − u Qⁱ z H(Q^{i+1} z)`. -/
lemma qb_hg (Q u : S) (i : ℕ) :
    (1 - PowerSeries.C Q ^ i * PowerSeries.X) * PowerSeries.rescale (Q ^ i) (Hser Q u) =
      1 - PowerSeries.C u * (PowerSeries.C Q ^ i * PowerSeries.X) *
        PowerSeries.rescale (Q ^ (i + 1)) (Hser Q u) := by
  have h := congrArg (PowerSeries.rescale (Q ^ i)) (Hser_func Q u)
  simp only [map_sub, map_mul, map_one, PowerSeries.rescale_X, qb_rescale_C,
    PowerSeries.rescale_rescale] at h
  simpa only [map_pow, pow_succ'] using h

/-- `Q_M(z) H(z) = P_M(z)` in `S⟦z⟧` once every remainder coefficient vanishes. -/
lemma qb_QH_mul_H {Q u : S} {M : ℕ} (hS : ∀ m, M < m → rH Q u M m = 0) :
    QH (PowerSeries.C Q) (PowerSeries.C u) M PowerSeries.X * Hser Q u =
      PH (PowerSeries.C Q) (PowerSeries.C u) M PowerSeries.X := by
  have he : ∀ j, eH (PowerSeries.C Q) (PowerSeries.C u) M j = PowerSeries.C (eH Q u M j) :=
    fun j ↦ (map_eH _ Q u M j).symm
  have hp : ∀ j, pH (PowerSeries.C Q) (PowerSeries.C u) M j = PowerSeries.C (pH Q u M j) :=
    fun j ↦ (map_pH _ Q u M j).symm
  ext m
  simp only [QH, PH, he, hp, sum_mul, map_sum, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul', Hser, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow,
    mul_ite, mul_zero, mul_one]
  rw [sum_ite_eq, ← sum_filter]
  split_ifs with hm <;> rw [mem_range] at hm
  · rw [show (range (M + 1)).filter (· ≤ m) = range (m + 1) by
      ext i; simp only [mem_filter, mem_range]; omega, pH]
  · rw [show (range (M + 1)).filter (· ≤ m) = range (M + 1) by
      ext i; simp only [mem_filter, mem_range]; omega]
    exact hS m (by omega)

/-- `B(z) H(z) = A(z)` in `S⟦z⟧` once every remainder coefficient vanishes. -/
lemma qb_BH_mul_H {Q u : S} {M : ℕ} (hS : ∀ m, M < m → rH Q u M m = 0) :
    BH (PowerSeries.C Q) (PowerSeries.C u) PowerSeries.X M M * Hser Q u =
      AH (PowerSeries.C Q) (PowerSeries.C u) PowerSeries.X M M := by
  set g : ℕ → PowerSeries S := fun i ↦ PowerSeries.rescale (Q ^ i) (Hser Q u)
  have hit := iterateH (PowerSeries.C Q) (PowerSeries.C u) PowerSeries.X g (qb_hg Q u) M
  have hg0 : g 0 = Hser Q u := by simp [g, PowerSeries.rescale_one]
  rw [hg0] at hit
  have hk := congrArg (PowerSeries.rescale (Q ^ M)) (qb_QH_mul_H hS)
  rw [map_mul, map_QH, map_PH, qb_rescale_C, qb_rescale_C, PowerSeries.rescale_X,
    map_pow] at hk
  unfold BH AH
  linear_combination (-QH (PowerSeries.C Q) (PowerSeries.C u) M
    (PowerSeries.C Q ^ M * PowerSeries.X)) * hit +
    WH (PowerSeries.C Q) (PowerSeries.C u) PowerSeries.X M * hk

/-! ### `H` is rational modulo every power of `ε` -/

lemma qb_coe_comp (a : S) (D : S[X]) :
    ((D.comp (C a * X) : S[X]) : PowerSeries S) = PowerSeries.rescale a (D : PowerSeries S) := by
  have h : (Polynomial.coeToPowerSeries.ringHom (R := S)).comp (Polynomial.compRingHom (C a * X))
      = (PowerSeries.rescale a).comp Polynomial.coeToPowerSeries.ringHom := by
    refine Polynomial.ringHom_ext (fun c ↦ ?_) ?_
    · simp [qb_rescale_C]
    · simp [PowerSeries.rescale_X]
  exact RingHom.congr_fun h D

lemma qb_cp_mul_left {J : Ideal S} {f : PowerSeries S} (hf : ∀ m, PowerSeries.coeff m f ∈ J)
    (g : PowerSeries S) (m : ℕ) : PowerSeries.coeff m (g * f) ∈ J := by
  rw [PowerSeries.coeff_mul]
  exact sum_mem fun x _ ↦ J.mul_mem_left _ (hf _)

lemma qb_cp_mul {I J : Ideal S} {f g : PowerSeries S} (hg : ∀ m, PowerSeries.coeff m g ∈ I)
    (hf : ∀ m, PowerSeries.coeff m f ∈ J) (m : ℕ) : PowerSeries.coeff m (g * f) ∈ I * J := by
  rw [PowerSeries.coeff_mul]
  exact sum_mem fun x _ ↦ Ideal.mul_mem_mul (hg _) (hf _)

lemma qb_cp_resc {ε Q : S} {p : ℕ} (hQ : ε ∣ Q ^ p - 1) {J : Ideal S} {f : PowerSeries S}
    (hf : ∀ m, PowerSeries.coeff m f ∈ J) (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.rescale (Q ^ p) f - f) ∈ Ideal.span {ε} * J := by
  rw [map_sub, PowerSeries.coeff_rescale, ← pow_mul, ← sub_one_mul]
  exact Ideal.mul_mem_mul (Ideal.mem_span_singleton.2 (qb_dvd_pow_sub_one hQ m)) (hf m)

lemma qb_WH_isUnit {Q u z : S} (hQ : IsUnit Q) (hu : IsUnit u) (hz : IsUnit z) :
    ∀ k, IsUnit (WH Q u z k)
  | 0 => by simp [WH]
  | k + 1 => ((hu.mul (hQ.pow k)).mul hz).mul (qb_WH_isUnit hQ hu hz k)

/-- `H_u(z; Q) ≡ T/D (mod ε^n)` with `D(z₀)` a unit modulo `ε`. -/
lemma qb_rational {Q u z0 ε : S} {p : ℕ} (hp : 1 ≤ p) (hQ : ε ∣ Q ^ p - 1)
    (hz : ε ∣ apoch z0 Q 0 p) (hu : IsUnit u) (hz0 : IsUnit z0) : ∀ n, ∃ D T : S[X],
      IsUnit (Ideal.Quotient.mk (Ideal.span {ε}) (D.eval z0)) ∧
      ∀ m, PowerSeries.coeff m ((D : PowerSeries S) * Hser Q u - (T : PowerSeries S)) ∈
        Ideal.span {ε} ^ n := by
  set π := Ideal.Quotient.mk (Ideal.span {ε})
  set H := Hser Q u
  set ρ := PowerSeries.rescale (Q ^ p)
  set Wp : S[X] := WH (C Q) (C u) X p
  set Up : S[X] := UH (C Q) (C u) X p
  set Vp : S[X] := VH (C Q) X p
  have hcW : (Wp : PowerSeries S) = WH (PowerSeries.C Q) (PowerSeries.C u) PowerSeries.X p := by
    have := map_WH (Polynomial.coeToPowerSeries.ringHom (R := S)) (C Q) (C u) X p
    simpa using this
  have hcU : (Up : PowerSeries S) = UH (PowerSeries.C Q) (PowerSeries.C u) PowerSeries.X p := by
    have := map_UH (Polynomial.coeToPowerSeries.ringHom (R := S)) (C Q) (C u) X p
    simpa using this
  have hcV : (Vp : PowerSeries S) = VH (PowerSeries.C Q) PowerSeries.X p := by
    have := map_VH (Polynomial.coeToPowerSeries.ringHom (R := S)) (C Q) X p
    simpa using this
  have heW : Wp.eval z0 = WH Q u z0 p := by
    have := map_WH (Polynomial.evalRingHom z0) (C Q) (C u) X p
    simpa using this
  have heV : Vp.eval z0 = VH Q z0 p := by
    have := map_VH (Polynomial.evalRingHom z0) (C Q) X p
    simpa using this
  set g : ℕ → PowerSeries S := fun i ↦ PowerSeries.rescale (Q ^ i) H
  have hit := iterateH (PowerSeries.C Q) (PowerSeries.C u) PowerSeries.X g (qb_hg Q u) p
  have hg0 : g 0 = H := by simp [g, PowerSeries.rescale_one]
  rw [hg0] at hit
  change _ * ρ H = _ at hit
  rw [← hcW, ← hcU, ← hcV] at hit
  have hπQ : IsUnit (π Q) := IsUnit.of_mul_eq_one (π Q ^ (p - 1)) (by
    rw [← pow_succ', Nat.sub_add_cancel hp, qb_mk_Qp hQ])
  have hπV : π (VH Q z0 p) = 0 := by
    rw [qb_VH_eq_apoch, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 hz), mul_zero]
  have hπW : IsUnit (π (WH Q u z0 p)) := by
    rw [map_WH]; exact qb_WH_isUnit hπQ (hu.map π) (hz0.map π) p
  intro n
  induction n with
  | zero => exact ⟨1, 0, by simp, fun m ↦ by simp⟩
  | succ n ih =>
    obtain ⟨D, T, hD, hFm⟩ := ih
    set F := (D : PowerSeries S) * H - (T : PowerSeries S) with hFdef
    have hF : (D : PowerSeries S) * H = (T : PowerSeries S) + F := by rw [hFdef]; ring
    have hρF : ρ (D : PowerSeries S) * ρ H = ρ (T : PowerSeries S) + ρ F := by
      rw [← map_mul, ← map_add, hF]
    refine ⟨D * D.comp (C (Q ^ p) * X) * (Vp - Wp),
      Wp * (D * T.comp (C (Q ^ p) * X) - D.comp (C (Q ^ p) * X) * T) -
        D * D.comp (C (Q ^ p) * X) * Up, ?_, ?_⟩
    · have hDQ : π (D.eval (Q ^ p * z0)) = π (D.eval z0) := by
        refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ?_)
        refine (?_ : ε ∣ Q ^ p * z0 - z0).trans (sub_dvd_eval_sub _ _ D)
        rw [← sub_one_mul]; exact hQ.mul_right z0
      simp only [eval_mul, eval_sub, eval_comp, eval_C, eval_X, map_mul, map_sub, hDQ, heV,
        heW, hπV, zero_sub]
      exact (hD.mul hD).mul hπW.neg
    · have key : ((D * D.comp (C (Q ^ p) * X) * (Vp - Wp) : S[X]) : PowerSeries S) * H -
          ((Wp * (D * T.comp (C (Q ^ p) * X) - D.comp (C (Q ^ p) * X) * T) -
            D * D.comp (C (Q ^ p) * X) * Up : S[X]) : PowerSeries S) =
          (Wp : PowerSeries S) * ((D : PowerSeries S) * (ρ F - F) +
            ((D : PowerSeries S) - ρ D) * F) := by
        simp only [Polynomial.coe_mul, Polynomial.coe_sub, qb_coe_comp]
        linear_combination (-((D : PowerSeries S) * ρ D)) * hit +
          ((Wp : PowerSeries S) * D) * hρF - ((Wp : PowerSeries S) * ρ D) * hF
      have hDD : ∀ m, PowerSeries.coeff m ((D : PowerSeries S) - ρ D) ∈ Ideal.span {ε} := by
        intro m
        have := qb_cp_resc hQ (J := ⊤) (f := (D : PowerSeries S)) (fun _ ↦ Submodule.mem_top) m
        rw [Ideal.mul_top] at this
        rw [← neg_sub, map_neg]
        exact neg_mem this
      have hsum : ∀ m, PowerSeries.coeff m ((D : PowerSeries S) * (ρ F - F) +
          ((D : PowerSeries S) - ρ D) * F) ∈ Ideal.span {ε} * Ideal.span {ε} ^ n := fun m ↦ by
        rw [map_add]
        exact add_mem (qb_cp_mul_left (qb_cp_resc hQ hFm) _ _) (qb_cp_mul hDD hFm m)
      intro m
      rw [key, pow_succ']
      exact qb_cp_mul_left hsum _ m

/-- **Lemma P323 (b2)** of v240 over any commutative ring: if `ε^N = 0`, `ε ∣ Q^p − 1`,
`ε ∣ (z₀; Q)_p` and `u`, `z₀` are units, then `A_{M,M} = B_{M,M} = 0` for `N ≤ ⌊M/p⌋`.

[formalises: v240 Lemma P323 (b2)]

The paper's statement, `Φ_d^N ∣ A_{M,M}, B_{M,M}` in `ℤ[q]`, is the case `S = ℤ[q] ⧸ (Φ_d^N)`,
`ε = Φ_d` (`cyc_pow_dvd_AH_BH_quasi`). The proof replaces the Taylor expansion of the paper by
the rationality of `H` modulo `ε^n` (`qb_rational`). -/
theorem AH_BH_eq_zero_quasi {Q u z0 ε : S} {p N M : ℕ}
    (hp : 1 ≤ p) (hε : ε ^ N = 0) (hQ : ε ∣ Q ^ p - 1) (hz : ε ∣ apoch z0 Q 0 p)
    (hu : IsUnit u) (hz0 : IsUnit z0) (hN : N ≤ M / p) :
    AH Q u z0 M M = 0 ∧ BH Q u z0 M M = 0 := by
  have hI := qb_bot hε
  have hr : ∀ m, M < m → rH Q u M m = 0 := by
    intro m hm
    rw [rH_eq Q u hm]
    split_ifs
    · rfl
    · have := qb_apoch_mem_pow Q Q (s := m - 2 * M - 1) hp hN fun k ↦ qb_Qblock hp hQ _
      rw [hI, Ideal.mem_bot] at this
      rw [this, mul_zero, zero_mul]
  have hB : BH Q u z0 M M = 0 := by
    have := qb_apoch_mem_pow z0 Q (s := 0) hp hN fun k ↦ qb_zblock hQ hz k
    rw [hI, Ideal.mem_bot] at this
    rw [BH, qb_VH_eq_apoch, this, mul_zero, mul_zero]
  obtain ⟨D, T, hD, hF⟩ := qb_rational hp hQ hz hu hz0 N
  rw [hI] at hF
  have hDH : (D : PowerSeries S) * Hser Q u = T :=
    sub_eq_zero.1 (PowerSeries.ext fun m ↦ by simpa using hF m)
  have hBA := qb_BH_mul_H hr
  have hcA : ((AH (C Q) (C u) X M M : S[X]) : PowerSeries S) =
      AH (PowerSeries.C Q) (PowerSeries.C u) PowerSeries.X M M := by
    have := map_AH (Polynomial.coeToPowerSeries.ringHom (R := S)) (C Q) (C u) X M M
    simpa using this
  have hcB : ((BH (C Q) (C u) X M M : S[X]) : PowerSeries S) =
      BH (PowerSeries.C Q) (PowerSeries.C u) PowerSeries.X M M := by
    have := map_BH (Polynomial.coeToPowerSeries.ringHom (R := S)) (C Q) (C u) X M M
    simpa using this
  have heA : (AH (C Q) (C u) X M M : S[X]).eval z0 = AH Q u z0 M M := by
    have := map_AH (Polynomial.evalRingHom z0) (C Q) (C u) X M M
    simpa using this
  have heB : (BH (C Q) (C u) X M M : S[X]).eval z0 = BH Q u z0 M M := by
    have := map_BH (Polynomial.evalRingHom z0) (C Q) (C u) X M M
    simpa using this
  have hpoly : D * AH (C Q) (C u) X M M = BH (C Q) (C u) X M M * T := by
    refine Polynomial.coe_injective (R := S) ?_
    rw [Polynomial.coe_mul, Polynomial.coe_mul, hcA, hcB, ← hBA, ← hDH]
    ring
  have h := congrArg (eval z0) hpoly
  rw [eval_mul, eval_mul, heA, heB, hB, zero_mul] at h
  exact ⟨(qb_isUnit_lift hε hD).mul_right_eq_zero.1 h, hB⟩

end abstract

/-! ### The specialisation `S = ℤ[q] ⧸ (Φ_d^N)` -/

lemma qb_cyc_dvd_X_pow_sub_one {d n : ℕ} (h : d ∣ n) :
    cyclotomic d ℤ ∣ (X : ℤ[X]) ^ n - 1 := by
  refine (cyclotomic.dvd_X_pow_sub_one d ℤ).trans ?_
  obtain ⟨k, rfl⟩ := h
  have := sub_dvd_pow_sub_pow ((X : ℤ[X]) ^ d) 1 k
  rwa [one_pow, ← pow_mul] at this

/-- `Φ_{2p} ∣ X^p + 1`. -/
lemma qb_cyc_dvd_X_pow_add_one {p : ℕ} (hp : 1 ≤ p) :
    cyclotomic (2 * p) ℤ ∣ (X : ℤ[X]) ^ p + 1 := by
  have h2 := prod_cyclotomic_eq_X_pow_sub_one (show 0 < 2 * p by omega) ℤ
  have h1 := prod_cyclotomic_eq_X_pow_sub_one (show 0 < p by omega) ℤ
  have hsub : p.divisors ⊆ (2 * p).divisors :=
    Nat.divisors_subset_of_dvd (by omega) (dvd_mul_left p 2)
  rw [← prod_sdiff hsub, h1] at h2
  have hne : ((X : ℤ[X]) ^ p - 1) ≠ 0 := by
    have := (monic_X_pow_sub_C (1 : ℤ) (show p ≠ 0 by omega)).ne_zero
    simpa using this
  have heq : ∏ x ∈ (2 * p).divisors \ p.divisors, cyclotomic x ℤ = X ^ p + 1 :=
    mul_right_cancel₀ hne (h2.trans (by ring))
  rw [← heq]
  refine dvd_prod_of_mem _ (mem_sdiff.2 ⟨Nat.mem_divisors_self _ (by omega), fun h ↦ ?_⟩)
  have := Nat.divisor_le h
  omega

/-- **Lemma P323 (b2)** in `ℤ[q]`: if `d ∣ 2p` and `Φ_d ∣ (z₀; q²)_p`, then `Φ_d^N` divides
`A_{M,M}` and `B_{M,M}` for `N ≤ ⌊M/p⌋` (`u₀ = ±q^{u_p}`, `z₀ = ±q^{z_p}`). -/
theorem cyc_pow_dvd_AH_BH_quasi {d p N M : ℕ} (hp : 1 ≤ p) (hd : d ∣ 2 * p) (us zs : ℤ)
    (hus : us = 1 ∨ us = -1) (hzs : zs = 1 ∨ zs = -1) {up zp : ℕ}
    (hz : cyclotomic d ℤ ∣ apoch (C zs * X ^ zp) ((X : ℤ[X]) ^ 2) 0 p) (hN : N ≤ M / p) :
    cyclotomic d ℤ ^ N ∣ AH ((X : ℤ[X]) ^ 2) (C us * X ^ up) (C zs * X ^ zp) M M ∧
      cyclotomic d ℤ ^ N ∣ BH ((X : ℤ[X]) ^ 2) (C us * X ^ up) (C zs * X ^ zp) M M := by
  set ψ := Ideal.Quotient.mk (Ideal.span {cyclotomic d ℤ ^ N})
  have hψ : ∀ P : ℤ[X], ψ P = 0 ↔ cyclotomic d ℤ ^ N ∣ P := fun P ↦ by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  set ε := ψ (cyclotomic d ℤ)
  have hε : ε ^ N = 0 := by rw [← map_pow]; exact (hψ _).2 dvd_rfl
  have hQ : ε ∣ ψ (X ^ 2) ^ p - 1 := by
    rw [← map_pow, ← map_one ψ, ← map_sub, ← pow_mul]
    exact map_dvd ψ (qb_cyc_dvd_X_pow_sub_one hd)
  have hzε : ε ∣ apoch (ψ (C zs * X ^ zp)) (ψ (X ^ 2)) 0 p := by
    rw [← map_apoch]; exact map_dvd ψ hz
  set π := Ideal.Quotient.mk (Ideal.span {ε})
  have hX : IsUnit (ψ X) := by
    refine qb_isUnit_lift hε ?_
    have h1 := qb_mk_Qp hQ
    rw [map_pow ψ, map_pow π] at h1
    refine IsUnit.of_mul_eq_one (π (ψ X) * (π (ψ X) ^ 2) ^ (p - 1)) ?_
    rw [← mul_assoc, ← sq, ← pow_succ', Nat.sub_add_cancel hp, h1]
  have hC : ∀ s : ℤ, s = 1 ∨ s = -1 → IsUnit (ψ (C s)) := by
    rintro s (rfl | rfl)
    · simp
    · rw [map_neg, map_one]; exact ⟨-1, by simp⟩
  have hu : IsUnit (ψ (C us * X ^ up)) := by
    rw [map_mul, map_pow]; exact (hC us hus).mul (hX.pow up)
  have hz0 : IsUnit (ψ (C zs * X ^ zp)) := by
    rw [map_mul, map_pow]; exact (hC zs hzs).mul (hX.pow zp)
  obtain ⟨hA, hB⟩ := AH_BH_eq_zero_quasi hp hε hQ hzε hu hz0 hN
  exact ⟨(hψ _).1 (by rw [map_AH]; exact hA), (hψ _).1 (by rw [map_BH]; exact hB)⟩

/-- `Φ_p ∣ (q; q²)_p` for odd `p`. -/
lemma qb_hz_p {p : ℕ} (hp : Odd p) :
    cyclotomic p ℤ ∣ apoch (C 1 * X ^ 1) ((X : ℤ[X]) ^ 2) 0 p := by
  obtain ⟨k, hk⟩ := hp
  refine (dvd_neg.2 (cyclotomic.dvd_X_pow_sub_one p ℤ)).trans
    ((?_ : _ ∣ 1 - C 1 * X ^ 1 * ((X : ℤ[X]) ^ 2) ^ (0 + k)).trans
      (dvd_prod_of_mem _ (mem_range.2 (by omega : k < p))))
  rw [hk]; apply dvd_of_eq; simp only [map_one, one_mul, zero_add]; ring

/-- `Φ_{2p} ∣ (−q; q²)_p` for odd `p`. -/
lemma qb_hz_m {p : ℕ} (hp : Odd p) :
    cyclotomic (2 * p) ℤ ∣ apoch (C (-1) * X ^ 1) ((X : ℤ[X]) ^ 2) 0 p := by
  obtain ⟨k, hk⟩ := hp
  refine (qb_cyc_dvd_X_pow_add_one (by omega)).trans
    ((?_ : _ ∣ 1 - C (-1) * X ^ 1 * ((X : ℤ[X]) ^ 2) ^ (0 + k)).trans
      (dvd_prod_of_mem _ (mem_range.2 (by omega : k < p))))
  rw [hk]; apply dvd_of_eq; simp only [map_neg, map_one, zero_add]; ring

/-- `Φ_{2p} ∣ (−q²; q²)_p` for even `p ≥ 2`. -/
lemma qb_hz_2 {p : ℕ} (hp : Even p) (hp1 : 1 ≤ p) :
    cyclotomic (2 * p) ℤ ∣ apoch (C (-1) * X ^ 2) ((X : ℤ[X]) ^ 2) 0 p := by
  obtain ⟨k, hk⟩ := hp
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  refine (qb_cyc_dvd_X_pow_add_one hp1).trans
    ((?_ : _ ∣ 1 - C (-1) * X ^ 2 * ((X : ℤ[X]) ^ 2) ^ (0 + j)).trans
      (dvd_prod_of_mem _ (mem_range.2 (by omega : j < p))))
  rw [hk]; apply dvd_of_eq; simp only [map_neg, map_one, zero_add]; ring

/-- A product of powers of distinct cyclotomic polynomials divides `P` if each power does. -/
lemma qb_prod_dvd {s : Finset ℕ} {e n : ℕ → ℕ} (he : Set.InjOn e s) {P : ℤ[X]}
    (h : ∀ p ∈ s, cyclotomic (e p) ℤ ^ n p ∣ P) : ∏ p ∈ s, cyclotomic (e p) ℤ ^ n p ∣ P := by
  have hm : (∏ p ∈ s, cyclotomic (e p) ℤ ^ n p).Monic :=
    monic_prod_of_monic _ _ fun _ _ ↦ (cyclotomic.monic _ ℤ).pow _
  have hcop : (↑s : Set ℕ).Pairwise
      (Function.onFun IsCoprime fun p ↦ (cyclotomic (e p) ℤ ^ n p).map (Int.castRingHom ℚ)) := by
    intro a ha b hb hab
    simp only [Function.onFun, Polynomial.map_pow, map_cyclotomic]
    exact (cyclotomic.isCoprime_rat fun h ↦ hab (he ha hb h)).pow
  rw [← map_dvd_map (Int.castRingHom ℚ) (RingHom.injective_int _) hm, Polynomial.map_prod]
  exact prod_dvd_of_coprime hcop fun p hp ↦ Polynomial.map_dvd _ (h p hp)

/-- Theorem 255, `z₀ = q` (`ψ(1/b)`, `ν(−1/b)`): `g_M = ∏_{p odd} Φ_p^{⌊M/p⌋}` divides
`A_{M,M}` and `B_{M,M}`. -/
theorem gZp_dvd (us : ℤ) (hus : us = 1 ∨ us = -1) {up : ℕ} (M : ℕ) :
    gZp M ∣ AH ((X : ℤ[X]) ^ 2) (C us * X ^ up) (C 1 * X ^ 1) M M ∧
      gZp M ∣ BH ((X : ℤ[X]) ^ 2) (C us * X ^ up) (C 1 * X ^ 1) M M := by
  have h : ∀ p ∈ (Icc 1 M).filter Odd, cyclotomic p ℤ ^ (M / p) ∣
      AH ((X : ℤ[X]) ^ 2) (C us * X ^ up) (C 1 * X ^ 1) M M ∧
      cyclotomic p ℤ ^ (M / p) ∣ BH ((X : ℤ[X]) ^ 2) (C us * X ^ up) (C 1 * X ^ 1) M M :=
    fun p hp ↦ cyc_pow_dvd_AH_BH_quasi (mem_Icc.1 (mem_filter.1 hp).1).1 (dvd_mul_left p 2)
      us 1 hus (Or.inl rfl) (qb_hz_p (mem_filter.1 hp).2) le_rfl
  exact ⟨qb_prod_dvd (e := id) (Set.injOn_id _) fun p hp ↦ (h p hp).1,
    qb_prod_dvd (e := id) (Set.injOn_id _) fun p hp ↦ (h p hp).2⟩

/-- Theorem 255, `z₀ = −q` (`ψ(−1/b)`, `ν(1/b)`): `g_M = ∏_{p odd} Φ_{2p}^{⌊M/p⌋}` divides
`A_{M,M}` and `B_{M,M}`. -/
theorem gZm_dvd (us : ℤ) (hus : us = 1 ∨ us = -1) {up : ℕ} (M : ℕ) :
    gZm M ∣ AH ((X : ℤ[X]) ^ 2) (C us * X ^ up) (C (-1) * X ^ 1) M M ∧
      gZm M ∣ BH ((X : ℤ[X]) ^ 2) (C us * X ^ up) (C (-1) * X ^ 1) M M := by
  have h : ∀ p ∈ (Icc 1 M).filter Odd, cyclotomic (2 * p) ℤ ^ (M / p) ∣
      AH ((X : ℤ[X]) ^ 2) (C us * X ^ up) (C (-1) * X ^ 1) M M ∧
      cyclotomic (2 * p) ℤ ^ (M / p) ∣
        BH ((X : ℤ[X]) ^ 2) (C us * X ^ up) (C (-1) * X ^ 1) M M :=
    fun p hp ↦ cyc_pow_dvd_AH_BH_quasi (mem_Icc.1 (mem_filter.1 hp).1).1 dvd_rfl
      us (-1) hus (Or.inr rfl) (qb_hz_m (mem_filter.1 hp).2) le_rfl
  have he : Set.InjOn (fun p : ℕ ↦ 2 * p) ↑((Icc 1 M).filter Odd) :=
    fun a _ b _ hab ↦ by simp only at hab; omega
  exact ⟨qb_prod_dvd he fun p hp ↦ (h p hp).1, qb_prod_dvd he fun p hp ↦ (h p hp).2⟩

/-- Theorem 255, `z₀ = −q²` (`φ(±1/b)`): `g_M = ∏_{p even} Φ_{2p}^{⌊M/p⌋}` divides
`A_{M,M}` and `B_{M,M}`. -/
theorem gZ2_dvd (us : ℤ) (hus : us = 1 ∨ us = -1) {up : ℕ} (M : ℕ) :
    gZ2 M ∣ AH ((X : ℤ[X]) ^ 2) (C us * X ^ up) (C (-1) * X ^ 2) M M ∧
      gZ2 M ∣ BH ((X : ℤ[X]) ^ 2) (C us * X ^ up) (C (-1) * X ^ 2) M M := by
  have h : ∀ p ∈ (Icc 1 M).filter Even, cyclotomic (2 * p) ℤ ^ (M / p) ∣
      AH ((X : ℤ[X]) ^ 2) (C us * X ^ up) (C (-1) * X ^ 2) M M ∧
      cyclotomic (2 * p) ℤ ^ (M / p) ∣
        BH ((X : ℤ[X]) ^ 2) (C us * X ^ up) (C (-1) * X ^ 2) M M := fun p hp ↦ by
    have hp1 := (mem_Icc.1 (mem_filter.1 hp).1).1
    exact cyc_pow_dvd_AH_BH_quasi hp1 dvd_rfl us (-1) hus (Or.inr rfl)
      (qb_hz_2 (mem_filter.1 hp).2 hp1) le_rfl
  have he : Set.InjOn (fun p : ℕ ↦ 2 * p) ↑((Icc 1 M).filter Even) :=
    fun a _ b _ hab ↦ by simp only at hab; omega
  exact ⟨qb_prod_dvd he fun p hp ↦ (h p hp).1, qb_prod_dvd he fun p hp ↦ (h p hp).2⟩

end MockTheta.V239
