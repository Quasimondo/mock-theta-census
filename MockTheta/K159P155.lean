module

public import RogersRamanujan.NumberTheory.QTheory.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# v159 Lemma P155: `(−ζ; ζ)_n` and `ζ^{E(m,n)}` at a root of unity of odd order
-/

open Finset Polynomial

@[expose] public section

namespace MockTheta.K159

variable {N : ℕ} {ζ : ℂ}

lemma kf_prod_roots (hN : 0 < N) (h : IsPrimitiveRoot ζ N) :
    ∏ i ∈ range N, (X - C (ζ ^ i)) = (X ^ N - 1 : ℂ[X]) := by
  have : NeZero N := ⟨hN.ne'⟩
  rw [X_pow_sub_one_eq_prod hN h]
  have : nthRootsFinset N (1 : ℂ) = (range N).image (ζ ^ ·) := by
    ext ξ
    rw [Polynomial.mem_nthRootsFinset hN, mem_image]
    constructor
    · intro hξ
      obtain ⟨i, hi, rfl⟩ := h.eq_pow_of_pow_eq_one hξ
      exact ⟨i, mem_range.2 hi, rfl⟩
    · rintro ⟨i, -, rfl⟩
      rw [← pow_mul, mul_comm, pow_mul, h.pow_eq_one, one_pow]
  rw [this, prod_image (fun i hi j hj hij ↦ h.injOn_pow hi hj hij)]

lemma kf_prod_two (hodd : Odd N) (h : IsPrimitiveRoot ζ N) :
    ∏ i ∈ range N, (1 + ζ ^ i) = 2 := by
  have e := congrArg (eval (-1)) (kf_prod_roots hodd.pos h)
  simp only [eval_prod, eval_sub, eval_X, eval_C, eval_pow, eval_one] at e
  have h1 : ∏ i ∈ range N, (-1 - ζ ^ i) = (-1) ^ N * ∏ i ∈ range N, (1 + ζ ^ i) := by
    rw [show ((-1 : ℂ)) ^ N = ∏ _i ∈ range N, (-1 : ℂ) by simp, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ ↦ by ring
  rw [h1, hodd.neg_one_pow] at e
  linear_combination -e

lemma kf_one_add_ne (hodd : Odd N) (h : IsPrimitiveRoot ζ N) (j : ℕ) : 1 + ζ ^ j ≠ 0 := by
  intro hj
  have h1 : (ζ ^ j) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, h.pow_eq_one, one_pow]
  rw [show ζ ^ j = -1 by linear_combination hj, hodd.neg_one_pow] at h1
  norm_num at h1

lemma kf_poch_eq (n : ℕ) : qPochhammer (-ζ) ζ n = ∏ i ∈ range n, (1 + ζ ^ (i + 1)) :=
  prod_congr rfl fun i _ ↦ by ring

lemma kf_poch_N (hodd : Odd N) (h : IsPrimitiveRoot ζ N) : qPochhammer (-ζ) ζ N = 2 := by
  have h1 := prod_range_succ' (fun i ↦ 1 + ζ ^ i) N
  rw [prod_range_succ, kf_prod_two hodd h, h.pow_eq_one, pow_zero] at h1
  rw [kf_poch_eq]
  linear_combination -h1 / 2

lemma kf_poch_period (hodd : Odd N) (h : IsPrimitiveRoot ζ N) (k r : ℕ) :
    qPochhammer (-ζ) ζ (N * k + r) = 2 ^ k * qPochhammer (-ζ) ζ r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show N * (k + 1) + r = N + (N * k + r) by ring, qPochhammer_add', kf_poch_N hodd h,
      h.pow_eq_one, mul_one, ih, pow_succ]
    ring

lemma kf_poch_ne (hodd : Odd N) (h : IsPrimitiveRoot ζ N) (n : ℕ) : qPochhammer (-ζ) ζ n ≠ 0 := by
  rw [kf_poch_eq]
  exact prod_ne_zero_iff.2 fun i _ ↦ kf_one_add_ne hodd h (i + 1)

/-- `E(m, n) = (am² + 2bmn + cn² + dm + en)/2`. -/
def kf_E (a b c d e m n : ℤ) : ℤ := (a * m ^ 2 + 2 * b * m * n + c * n ^ 2 + d * m + e * n) / 2

lemma kf_two_E {a b c d e : ℤ} (had : Even (a - d)) (hce : Even (c - e)) (m n : ℤ) :
    2 * kf_E a b c d e m n = a * m ^ 2 + 2 * b * m * n + c * n ^ 2 + d * m + e * n := by
  obtain ⟨x, hx⟩ := Int.even_mul_pred_self m
  obtain ⟨y, hy⟩ := Int.even_mul_pred_self n
  obtain ⟨u, hu⟩ := had
  obtain ⟨v, hv⟩ := hce
  refine Int.mul_ediv_cancel' ⟨a * x + u * m + d * m + b * m * n + c * y + v * n + e * n, ?_⟩
  linear_combination a * hx + m * hu + c * hy + n * hv

lemma kf_zeta_E (hodd : Odd N) (h : IsPrimitiveRoot ζ N) {a b c d e : ℤ} (had : Even (a - d))
    (hce : Even (c - e)) (k l r s : ℤ) :
    ζ ^ kf_E a b c d e (N * k + r) (N * l + s) = ζ ^ kf_E a b c d e r s := by
  set D := kf_E a b c d e (N * k + r) (N * l + s) - kf_E a b c d e r s
  have h2D : 2 * D = N * (a * (N * k ^ 2 + 2 * k * r) + 2 * b * (N * k * l + k * s + l * r) +
      c * (N * l ^ 2 + 2 * l * s) + d * k + e * l) := by
    rw [mul_sub, kf_two_E had hce, kf_two_E had hce]; ring
  obtain ⟨t, ht⟩ := hodd
  have hcop : IsCoprime (N : ℤ) 2 := ⟨1, -t, by rw [ht]; push_cast; ring⟩
  obtain ⟨j, hj⟩ := hcop.dvd_of_dvd_mul_left (⟨_, h2D⟩ : (N : ℤ) ∣ 2 * D)
  have hz : ζ ≠ 0 := h.ne_zero (by omega)
  rw [show kf_E a b c d e (N * k + r) (N * l + s) = kf_E a b c d e r s + N * j by
    rw [← hj]; ring, zpow_add₀ hz, zpow_mul, zpow_natCast, h.pow_eq_one, one_zpow, mul_one]

lemma kf_sign (hodd : Odd N) {s : ℂ} (hs : s = 1 ∨ s = -1) (k r : ℕ) :
    s ^ (N * k + r) = s ^ k * s ^ r := by
  have : s ^ N = s := by rcases hs with rfl | rfl <;> simp [hodd.neg_one_pow]
  rw [pow_add, pow_mul, this]

/-- The terms `s₁^m s₂^n ζ^{E(m,n)}/((−ζ; ζ)_m(−ζ; ζ)_n)` of `f(ζ)` with `F₁ = 1/(−q)_m`,
`F₂ = 1/(−q)_n`. -/
noncomputable def kf_term (ζ s₁ s₂ : ℂ) (a b c d e : ℤ) (p : ℕ × ℕ) : ℂ :=
  s₁ ^ p.1 * s₂ ^ p.2 * ζ ^ kf_E a b c d e p.1 p.2 /
    (qPochhammer (-ζ) ζ p.1 * qPochhammer (-ζ) ζ p.2)

/-- `f°(ζ) = g₁g₂Σ_{0≤r,s<N} s₁^r s₂^s ζ^{E(r,s)}F₁(r)F₂(s)` with `g = 1/(1 − s/2)`. -/
noncomputable def kf_fcirc (N : ℕ) (ζ s₁ s₂ : ℂ) (a b c d e : ℤ) : ℂ :=
  (1 - s₁ / 2)⁻¹ * (1 - s₂ / 2)⁻¹ * ∑ r ∈ range N, ∑ s ∈ range N, kf_term ζ s₁ s₂ a b c d e (r, s)

lemma kf_term_period (hodd : Odd N) (h : IsPrimitiveRoot ζ N) {s₁ s₂ : ℂ} (hs₁ : s₁ = 1 ∨ s₁ = -1)
    (hs₂ : s₂ = 1 ∨ s₂ = -1) {a b c d e : ℤ} (had : Even (a - d)) (hce : Even (c - e))
    (k l r s : ℕ) :
    kf_term ζ s₁ s₂ a b c d e (N * k + r, N * l + s) =
      (s₁ / 2) ^ k * (s₂ / 2) ^ l * kf_term ζ s₁ s₂ a b c d e (r, s) := by
  have hE := kf_zeta_E hodd h (b := b) had hce k l r s
  simp only [kf_term]
  push_cast
  rw [hE, kf_sign hodd hs₁, kf_sign hodd hs₂, kf_poch_period hodd h, kf_poch_period hodd h]
  have := kf_poch_ne hodd h r
  have := kf_poch_ne hodd h s
  rw [div_pow, div_pow]
  field_simp

lemma kf_norm_half {s : ℂ} (hs : s = 1 ∨ s = -1) : ‖s / 2‖ < 1 := by
  rcases hs with rfl | rfl <;> norm_num

lemma kf_geom {s : ℂ} (hs : s = 1 ∨ s = -1) :
    HasSum (fun k : ℕ ↦ (s / 2) ^ k) (1 - s / 2)⁻¹ ∧ Summable (fun k : ℕ ↦ ‖(s / 2) ^ k‖) :=
  ⟨hasSum_geometric_of_norm_lt_one (kf_norm_half hs), by
    simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) (kf_norm_half hs)⟩

/-- **Lemma P155** (v159). Let `N` be odd, `ζ` a primitive `N`-th root of unity, `a ≡ d`,
`c ≡ e mod 2`. (i) `(−ζ; ζ)_{Nk+r} = 2ᵏ(−ζ; ζ)_r` and `(−ζ; ζ)_r ≠ 0`. (ii) `ζ^{E(m+N,n)} =
ζ^{E(m,n+N)} = ζ^{E(m,n)}`, and `s^{Nk+r} = sᵏsʳ` for `s = ±1`. (iii) For `F₁ = 1/(−q)_m`,
`F₂ = 1/(−q)_n` the series `f(ζ)` converges absolutely and equals `f°(ζ)`.

Scope: over `ℂ`; `E(m, n)` is `kf_E` (integer division by `2`, exact under the parity conditions:
`kf_two_E`), `f(ζ)` is the sum over `ℕ × ℕ` of `kf_term`, `f°(ζ)` is `kf_fcirc`; (i) for all
`r ≥ 0` (the text: `0 ≤ r < N`); (ii) for all integers `m, n`.

[formalises: v159 Lemma P155] -/
theorem lemmaP155 (hodd : Odd N) (h : IsPrimitiveRoot ζ N) :
    (∀ k r : ℕ, qPochhammer (-ζ) ζ (N * k + r) = 2 ^ k * qPochhammer (-ζ) ζ r ∧
      qPochhammer (-ζ) ζ r ≠ 0) ∧
    (∀ a b c d e : ℤ, Even (a - d) → Even (c - e) → ∀ m n : ℤ,
      ζ ^ kf_E a b c d e (m + N) n = ζ ^ kf_E a b c d e m n ∧
      ζ ^ kf_E a b c d e m (n + N) = ζ ^ kf_E a b c d e m n) ∧
    (∀ s : ℂ, s = 1 ∨ s = -1 → ∀ k r : ℕ, s ^ (N * k + r) = s ^ k * s ^ r) ∧
    (∀ s₁ s₂ : ℂ, s₁ = 1 ∨ s₁ = -1 → s₂ = 1 ∨ s₂ = -1 → ∀ a b c d e : ℤ, Even (a - d) →
      Even (c - e) → Summable (fun p ↦ ‖kf_term ζ s₁ s₂ a b c d e p‖) ∧
        HasSum (kf_term ζ s₁ s₂ a b c d e) (kf_fcirc N ζ s₁ s₂ a b c d e)) := by
  refine ⟨fun k r ↦ ⟨kf_poch_period hodd h k r, kf_poch_ne hodd h r⟩,
    fun a b c d e had hce m n ↦ ⟨?_, ?_⟩, fun s hs k r ↦ kf_sign hodd hs k r, ?_⟩
  · have := kf_zeta_E hodd h (b := b) had hce 1 0 m n
    simpa [add_comm] using this
  · have := kf_zeta_E hodd h (b := b) had hce 0 1 m n
    simpa [add_comm] using this
  intro s₁ s₂ hs₁ hs₂ a b c d e had hce
  have : NeZero N := ⟨hodd.pos.ne'⟩
  set T := kf_term ζ s₁ s₂ a b c d e
  set G : ℕ × ℕ → ℂ := fun x ↦ (s₁ / 2) ^ x.1 * (s₂ / 2) ^ x.2
  set T' : Fin N × Fin N → ℂ := fun y ↦ T ((y.1 : ℕ), (y.2 : ℕ)) with hT'
  set H : (ℕ × ℕ) × (Fin N × Fin N) → ℂ := fun x ↦ G x.1 * T' x.2 with hH_def
  obtain ⟨g1, n1⟩ := kf_geom hs₁
  obtain ⟨g2, n2⟩ := kf_geom hs₂
  have hGn : Summable fun x : ℕ × ℕ ↦ ‖G x‖ := by
    simpa [G, norm_mul] using n1.mul_of_nonneg n2 (fun _ ↦ norm_nonneg _) fun _ ↦ norm_nonneg _
  have hG : HasSum G ((1 - s₁ / 2)⁻¹ * (1 - s₂ / 2)⁻¹) :=
    g1.mul g2 (summable_mul_of_summable_norm n1 n2)
  have hT'n : Summable fun y ↦ ‖T' y‖ := Summable.of_finite
  have hH : HasSum H ((1 - s₁ / 2)⁻¹ * (1 - s₂ / 2)⁻¹ * ∑ y, T' y) :=
    HasSum.mul (f := G) (g := T') hG (hasSum_fintype T')
      (summable_mul_of_summable_norm (f := G) (g := T') hGn hT'n)
  have hHn : Summable fun x ↦ ‖H x‖ := by
    have := Summable.mul_of_nonneg (f := fun x ↦ ‖G x‖) (g := fun y ↦ ‖T' y‖) hGn hT'n
      (fun _ ↦ norm_nonneg _) fun _ ↦ norm_nonneg _
    simpa only [hH_def, norm_mul] using this
  set e := (Equiv.prodCongr (Nat.divModEquiv N) (Nat.divModEquiv N)).trans
    (Equiv.prodProdProdComm ℕ (Fin N) ℕ (Fin N))
  have hT : ∀ p, T p = H (e p) := by
    rintro ⟨m, n⟩
    simp only [H, G, e, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
      Equiv.prodProdProdComm_apply, Nat.divModEquiv_apply]
    conv_lhs => rw [← Nat.div_add_mod m N, ← Nat.div_add_mod n N]
    exact kf_term_period hodd h hs₁ hs₂ had hce _ _ _ _
  have hTe : T = H ∘ e := funext hT
  refine ⟨?_, ?_⟩
  · rw [hTe]
    exact (e.summable_iff (f := fun x ↦ ‖H x‖)).2 hHn
  · rw [hTe, e.hasSum_iff, kf_fcirc]
    convert hH using 2
    rw [hT', Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (fun r ↦ ∑ s ∈ range N, T (r, s))]
    exact sum_congr rfl fun r _ ↦ (Fin.sum_univ_eq_sum_range (fun s ↦ T ((r : ℕ), s)) N).symm

end MockTheta.K159
