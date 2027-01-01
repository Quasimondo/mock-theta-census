module

public import MockTheta.BlrRadialCone
import Mathlib.Tactic

/-!
# BLR `k = 1` paper, Theorem 1.6: v250 Theorem 275 for the single sums `G₁`, `G₃`

Parts (2) and (3) for the series themselves, from the double-sum versions
(`theorem275_2_double`, `theorem275_3_double` of `BlrRadialLimit.lean`) and part (1)
(`G₁ = T₀`, `G₃ = 1 − (Q)_∞ + T₁`); the terminating values through Theorem 274 (1)
(`MockTheta.BlrRoots.blc_274a`, `blc_274b`) and v249 Corollary 113
(`MockTheta.BlrRoots.corollary113`).
-/

@[expose] public section

namespace MockTheta.BlrRadial

open Filter Topology Finset
open scoped QTheory
open MockTheta.BlrRoots

variable {m : ℕ} {ζ : ℂ}

/-- The head `Σ_{n<m} (Q)_n Q^{n+1} H_{n+c}(x; Q)` is continuous in `Q`. -/
lemma bld_continuous_head (c m : ℕ) (x : ℂ) :
    Continuous fun Q : ℂ ↦ ∑ n ∈ range m, (Q; Q)_n * Q ^ (n + 1) * blc_H Q (n + c) x := by
  have e : ∀ Q : ℂ, ∑ n ∈ range m, (Q; Q)_n * Q ^ (n + 1) * blc_H Q (n + c) x =
      (∑ n ∈ range m, ((Polynomial.X : Polynomial ℂ); Polynomial.X)_n * Polynomial.X ^ (n + 1) *
        blc_H Polynomial.X (n + c) (Polynomial.C x)).eval Q := by
    intro Q
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [map_mul, map_mul, map_pow, map_qPochhammer, bld_map_blc_H]
    simp
  simp_rw [e]
  exact Polynomial.continuous _

lemma bld_eventually_lt (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖bld_Q ζ t‖ < 1 :=
  eventually_nhdsWithin_of_forall fun _ ht ↦ bld_norm_Q_lt hm hζ ht

lemma bld_poch_root_eq (n : ℕ) : ∏ k ∈ range n, (1 - ζ ^ (k + 1)) = (ζ; ζ)_n :=
  (bld_poch_eq n).symm

/-- The terminating sums of Theorem 275 (2), both forms (Theorem 274 (1) at `q = ζ`). -/
lemma bld_term_sums (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) (x : ℂ) :
    ∑ i ∈ range m, (ζ; ζ)_i * ζ⁻¹ ^ (i * (i + 1)) * x ^ i =
        ∑ n ∈ range m, (ζ; ζ)_n * ζ ^ (n + 1) * blc_H ζ n x ∧
      1 + ∑ i ∈ range m, (ζ; ζ)_i * ζ⁻¹ ^ ((i + 1) ^ 2) * x ^ (i + 1) =
        ∑ n ∈ range m, (ζ; ζ)_n * ζ ^ (n + 1) * blc_H ζ (n + 1) x := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hm.ne'
  have hq : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ0
  have h0 : (ζ; ζ)_m = 0 := blc_poch_root hm hζ.pow_eq_one le_rfl
  constructor
  · rw [blc_274a hq m x, h0, zero_mul, sub_zero]
  · rw [blc_274b hq m x, h0, zero_mul, sub_zero]

lemma bld_F1inv_eq (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) : bld_F1inv m ζ = blc_F1 ζ⁻¹ m := by
  have hq : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ (hζ.ne_zero hm.ne')
  rw [bld_F1inv, blc_F1]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [blc_F1_term hq n, bld_poch_root_eq, inv_pow]

lemma bld_F3inv_eq (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) : bld_F3inv m ζ = blc_F3 ζ⁻¹ m := by
  have hq : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ (hζ.ne_zero hm.ne')
  rw [bld_F3inv, blc_F3, ← sum_neg_distrib]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [blc_F3_term hq n, bld_poch_root_eq, inv_pow]

lemma bld_G_tendsto_small (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) {x : ℂ} (hx : ‖x‖ < 1) :
    Tendsto (fun t ↦ bld_G1 x (bld_Q ζ t)) (𝓝[>] 0)
        (𝓝 (∑ i ∈ range m, (ζ; ζ)_i * ζ⁻¹ ^ (i * (i + 1)) * x ^ i)) ∧
      Tendsto (fun t ↦ bld_G3 x (bld_Q ζ t)) (𝓝[>] 0)
        (𝓝 (1 + ∑ i ∈ range m, (ζ; ζ)_i * ζ⁻¹ ^ ((i + 1) ^ 2) * x ^ (i + 1))) := by
  obtain ⟨h1, h3⟩ := theorem275_2_double hm hζ hx
  simp_rw [bld_poch_root_eq, ← inv_pow] at h1 h3
  constructor
  · refine h1.congr' ?_
    filter_upwards [bld_eventually_lt hm hζ] with t ht
    rw [bld_G1_eq_T ht hx.le]
  · refine h3.congr' ?_
    filter_upwards [bld_eventually_lt hm hζ] with t ht
    rw [bld_G3_eq_T ht hx.le]

lemma bld_G_tendsto_one (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) :
    Tendsto (fun t ↦ bld_G1 1 (bld_Q ζ t)) (𝓝[>] 0) (𝓝 (2 * blc_F1 ζ⁻¹ m)) ∧
      Tendsto (fun t ↦ 1 - bld_G3 1 (bld_Q ζ t)) (𝓝[>] 0) (𝓝 (2 * blc_F3 ζ⁻¹ m)) := by
  obtain ⟨h1, h3, -, -⟩ := theorem275_3_double hm hζ
  rw [bld_F1inv_eq hm hζ] at h1
  rw [bld_F3inv_eq hm hζ] at h3
  constructor
  · refine h1.congr' ?_
    filter_upwards [bld_eventually_lt hm hζ] with t ht
    rw [bld_G1_eq_T ht (by simp)]
  · refine h3.congr' ?_
    filter_upwards [bld_eventually_lt hm hζ] with t ht
    rw [bld_G3_eq_T ht (by simp)]; ring

/-- `F₁(ζ⁻¹) = −2P₁^term(ζ) = Σ_{n<m} (ζ)_n ζ^{n+1} h_n(ζ)` and
`F₃(ζ⁻¹) = 2P₃^term(ζ) = 1 − Σ_{n<m} (ζ)_n ζ^{n+1} h_{n+1}(ζ)` (Corollary 113). -/
lemma bld_cor113 (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) :
    (blc_F1 ζ⁻¹ m = -2 * blc_P1 ζ m ∧ blc_F3 ζ⁻¹ m = 2 * blc_P3 ζ m) ∧
      ∑ n ∈ range m, (ζ; ζ)_n * ζ ^ (n + 1) * blc_H ζ (n + 0) 1 = blc_F1 ζ⁻¹ m ∧
      ∑ n ∈ range m, (ζ; ζ)_n * ζ ^ (n + 1) * blc_H ζ (n + 1) 1 = 1 - blc_F3 ζ⁻¹ m := by
  obtain ⟨⟨h1, h3⟩, -⟩ := (corollary113 (F := ℂ)).1 ζ m hm hζ.pow_eq_one two_ne_zero m le_rfl
  refine ⟨⟨h1, h3⟩, ?_, ?_⟩
  · rw [h1, blc_P1]; simp only [add_zero, blc_h]; ring
  · rw [h3, blc_P3]; simp only [blc_h]; ring

/-- `P₁(Q) = −½ Σ_k c_k Q^k`, `c_k` the coefficients of the formal `G₁(1; X) ∈ ℤ⟦X⟧`. -/
noncomputable def bld_P1an (Q : ℂ) : ℂ :=
  -(1 / 2) * ∑' k : ℕ, ((PowerSeries.coeff k (bld_Gf 0) : ℤ) : ℂ) * Q ^ k

/-- `P₃(Q) = ½(1 − Σ_k c'_k Q^k)`, `c'_k` the coefficients of the formal `G₃(1; X) ∈ ℤ⟦X⟧`. -/
noncomputable def bld_P3an (Q : ℂ) : ℂ :=
  1 / 2 * (1 - ∑' k : ℕ, ((PowerSeries.coeff k (bld_Gf 1) : ℤ) : ℂ) * Q ^ k)

lemma bld_P1an_eq {Q : ℂ} (hQ : ‖Q‖ < 1) : bld_P1an Q = -(1 / 2) * bld_G1 1 Q := by
  rw [bld_P1an, (bld_bridge hQ (zero_le_one)).tsum_eq, bld_G1]
  simp only [add_zero]

lemma bld_P3an_eq {Q : ℂ} (hQ : ‖Q‖ < 1) : bld_P3an Q = 1 / 2 * (1 - bld_G3 1 Q) := by
  rw [bld_P3an, (bld_bridge hQ le_rfl).tsum_eq, bld_G3]

lemma bld_even_ext {f : ℕ → ℂ} {g : ℕ → ℂ} {a : ℂ} (h : HasSum g a)
    (he : ∀ k, f (2 * k) = g k) (ho : ∀ m, ¬ Even m → f m = 0) : HasSum f a := by
  rw [← (mul_right_injective₀ (two_ne_zero (α := ℕ))).hasSum_iff fun m hm ↦ ho m fun ⟨r, hr⟩ ↦
    hm ⟨r, by simp only; omega⟩]
  exact h.congr_fun fun k ↦ he k

/-- The cone sums `P₁ = Nminus 3 1`, `P₃ = Nminus 1 1` of Theorem 103 (in `ℂ[[s]]`, `Q = s²`),
evaluated at `s` with `‖s²‖ < 1`: `Σ_m [s^m]P₁ · s^m = P₁(s²)`, likewise `P₃`. -/
lemma bld_hasSum_cone {s : ℂ} (hs : ‖s ^ 2‖ < 1) :
    HasSum (fun m : ℕ ↦ PowerSeries.coeff m (MockTheta.ZS.Nminus 3 1 : PowerSeries ℂ) * s ^ m)
        (bld_P1an (s ^ 2)) ∧
      HasSum (fun m : ℕ ↦ PowerSeries.coeff m (MockTheta.ZS.Nminus 1 1 : PowerSeries ℂ) * s ^ m)
        (bld_P3an (s ^ 2)) := by
  have hb0 := (bld_bridge hs (c := 0) zero_le_one).summable.hasSum
  have hb1 := (bld_bridge hs le_rfl).summable.hasSum
  have hodd : ∀ c m, ¬ Even m → bld_e c m = 0 := fun c m hm ↦ by simp [bld_e, hm]
  have hev : ∀ c k, bld_e c (2 * k) = PowerSeries.coeff k (bld_Gf c) := fun c k ↦ by simp [bld_e]
  constructor
  · refine bld_even_ext (hb0.mul_left (-(1 / 2))) (fun k ↦ ?_) fun m hm ↦ ?_
    · rw [(bld_coeff_Nminus two_ne_zero (2 * k)).1, hev, pow_mul]; ring
    · rw [(bld_coeff_Nminus two_ne_zero m).1, hodd 0 m hm]; simp
  · have h := ((hasSum_ite_eq 0 (1 : ℂ)).sub hb1).mul_left (1 / 2)
    rw [bld_P3an]
    refine bld_even_ext h (fun k ↦ ?_) fun m hm ↦ ?_
    · rw [(bld_coeff_Nminus two_ne_zero (2 * k)).2, hev, pow_mul]
      rcases k with _ | k <;> simp <;> ring
    · have hm0 : m ≠ 0 := by rintro rfl; exact hm ⟨0, rfl⟩
      rw [(bld_coeff_Nminus two_ne_zero m).2, hodd 1 m hm]; simp [hm0]

/-- The tails `Σ_{n ≥ m} (Q)_n Q^{n+1} h_{n+c}(Q)` converge to `G(1; ζ) − head(ζ)`. -/
lemma bld_tail_tendsto (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) {c : ℕ} (hc : c ≤ 1) {L : ℂ}
    (hL : Tendsto (fun t ↦ ∑' n : ℕ, (bld_Q ζ t; bld_Q ζ t)_n * bld_Q ζ t ^ (n + 1) *
      blc_H (bld_Q ζ t) (n + c) 1) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun t ↦ ∑' n : ℕ, (bld_Q ζ t; bld_Q ζ t)_(n + m) * bld_Q ζ t ^ (n + m + 1) *
      blc_H (bld_Q ζ t) (n + m + c) 1) (𝓝[>] 0)
      (𝓝 (L - ∑ n ∈ range m, (ζ; ζ)_n * ζ ^ (n + 1) * blc_H ζ (n + c) 1)) := by
  have hhead : Tendsto (fun t ↦ ∑ n ∈ range m, (bld_Q ζ t; bld_Q ζ t)_n * bld_Q ζ t ^ (n + 1) *
      blc_H (bld_Q ζ t) (n + c) 1) (𝓝[>] 0)
      (𝓝 (∑ n ∈ range m, (ζ; ζ)_n * ζ ^ (n + 1) * blc_H ζ (n + c) 1)) :=
    ((bld_continuous_head c m 1).tendsto ζ).comp (bld_tendsto_Q (ζ := ζ))
  refine (hL.sub hhead).congr' ?_
  filter_upwards [bld_eventually_lt hm hζ] with t ht
  have hs := (bld_summable_G ht hc (x := 1) (by simp)).of_norm
  rw [← hs.sum_add_tsum_nat_add m, add_sub_cancel_left]

/-- **Theorem 275 (1)** (v250; paper (8.1)–(8.2)). For `‖Q‖ < 1`, `‖x‖ ≤ 1`, the single sums
`G₁(x; Q) = Σ_n (Q)_n Q^{n+1} H_n(x; Q)`, `G₃(x; Q) = Σ_{n≥1} (Q)_{n−1} Qⁿ H_n(x; Q)` converge
absolutely and
`G₁ = Σ_{a,b≥1} x^{a−1} Q^{ab} (Q^{a+b})_∞ = (Q)_∞ Σ_{a,b≥1} x^{a−1} Q^{ab}/(Q)_{a+b−1}`,
`G₃ = 1 − (Q)_∞ + Σ_{a,b≥1} x^a Q^{ab} (Q^{a+b+1})_∞ = 1 − (Q)_∞ + (Q)_∞ Σ x^a Q^{ab}/(Q)_{a+b}`,
`G₃(x) = G₁(Qx) + x G₁(x)`; for `a ≥ 1` the row sums
`R_a^{(1)} = Σ_{b≥1} Q^{ab} (Q^{a+b})_∞ = Σ_{n≥a−1} (Q)_n Q^{n+1} [n; a−1]
  = (Q)_{a−1} Q^{−a(a−1)} − (Q)_∞ Q^{−a(a−1)} Σ_{r<a} Q^{ar}/(Q)_r` and
`R_a^{(3)} = Σ_{b≥1} Q^{ab} (Q^{a+b+1})_∞ = Σ_{n≥a} (Q)_{n−1} Qⁿ [n; a]
  = (Q)_{a−1} Q^{−a²} − (Q)_∞ Q^{−a²} Σ_{r≤a} Q^{ar}/(Q)_r`.

Scope: `Q, x ∈ ℂ`; `(Q)_n = (Q; Q)_n`, `[n; i] = qChoose Q n i`, `H_n = blc_H`,
`(Qⁿ)_∞ = bld_pinf Q n`; `G₁ = bld_G1`, `G₃ = bld_G3` (the latter with `n ↦ n + 1`); double sums
over `(a − 1, b − 1) ∈ ℕ²` as `tsum`s, rows over `b − 1 ∈ ℕ`, and the single sums over all
`n ∈ ℕ` (the terms below `a − 1`, resp. `a`, vanish), `R_a^{(3)}` also with `n ↦ n + 1`; the
closed forms need `Q ≠ 0`. The proof replaces Euler's identity and the `q`-binomial theorem by a
common recursion of the single and the row sums (`bld_S_eq_row`). Nothing omitted.

[formalises: v250 Theorem 275 (1)] -/
theorem theorem275_1 {Q : ℂ} (hQ : ‖Q‖ < 1) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    (Summable (fun n : ℕ ↦ ‖(Q; Q)_n * Q ^ (n + 1) * blc_H Q n x‖) ∧
      Summable (fun n : ℕ ↦ ‖(Q; Q)_n * Q ^ (n + 1) * blc_H Q (n + 1) x‖)) ∧
    (bld_G1 x Q = ∑' p : ℕ × ℕ, x ^ p.1 * Q ^ ((p.1 + 1) * (p.2 + 1)) *
        bld_pinf Q (p.1 + p.2 + 2) ∧
      bld_G1 x Q = bld_pinf Q 1 * ∑' p : ℕ × ℕ, x ^ p.1 * Q ^ ((p.1 + 1) * (p.2 + 1)) /
        (Q; Q)_(p.1 + p.2 + 1)) ∧
    (bld_G3 x Q = 1 - bld_pinf Q 1 + ∑' p : ℕ × ℕ, x ^ (p.1 + 1) *
        Q ^ ((p.1 + 1) * (p.2 + 1)) * bld_pinf Q (p.1 + p.2 + 3) ∧
      bld_G3 x Q = 1 - bld_pinf Q 1 + bld_pinf Q 1 * ∑' p : ℕ × ℕ, x ^ (p.1 + 1) *
        Q ^ ((p.1 + 1) * (p.2 + 1)) / (Q; Q)_(p.1 + p.2 + 2)) ∧
    bld_G3 x Q = bld_G1 (Q * x) Q + x * bld_G1 x Q ∧
    ∀ a : ℕ, 1 ≤ a →
      (∑' b : ℕ, Q ^ (a * (b + 1)) * bld_pinf Q (a + b + 1) =
          ∑' n : ℕ, (Q; Q)_n * Q ^ (n + 1) * qChoose Q n (a - 1) ∧
        ∑' b : ℕ, Q ^ (a * (b + 1)) * bld_pinf Q (a + b + 2) =
          ∑' n : ℕ, (Q; Q)_n * Q ^ (n + 1) * qChoose Q (n + 1) a) ∧
      (Q ≠ 0 →
        ∑' b : ℕ, Q ^ (a * (b + 1)) * bld_pinf Q (a + b + 1) =
          (Q; Q)_(a - 1) * (Q ^ (a * (a - 1)))⁻¹ - bld_pinf Q 1 * (Q ^ (a * (a - 1)))⁻¹ *
            ∑ r ∈ range a, Q ^ (a * r) / (Q; Q)_r ∧
        ∑' b : ℕ, Q ^ (a * (b + 1)) * bld_pinf Q (a + b + 2) =
          (Q; Q)_(a - 1) * (Q ^ (a ^ 2))⁻¹ - bld_pinf Q 1 * (Q ^ (a ^ 2))⁻¹ *
            ∑ r ∈ range (a + 1), Q ^ (a * r) / (Q; Q)_r) := by
  refine ⟨⟨by simpa using bld_summable_G hQ (zero_le_one) hx, bld_summable_G hQ le_rfl hx⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, bld_G3_eq_G1 hQ hx, fun a ha ↦ ?_⟩
  · rw [bld_G1_eq_T hQ hx, bld_T]
    exact tsum_congr fun p ↦ by simp only [bld_g, add_zero]; ring
  · rw [bld_G1_eq_T hQ hx, bld_T_div hQ]
    simp only [add_zero]
  · rw [bld_G3_eq_T hQ hx, bld_T]
    congr 1
    exact tsum_congr fun p ↦ by simp only [bld_g]; ring
  · rw [bld_G3_eq_T hQ hx, bld_T_div hQ]
  obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have r0 : ∑' b : ℕ, Q ^ ((i + 1) * (b + 1)) * bld_pinf Q (i + 1 + b + 1) = bld_row 0 Q i :=
    tsum_congr fun b ↦ by congr 2; ring
  have r1 : ∑' b : ℕ, Q ^ ((i + 1) * (b + 1)) * bld_pinf Q (i + 1 + b + 2) = bld_row 1 Q i :=
    tsum_congr fun b ↦ by congr 2; ring
  rw [r0, r1]
  refine ⟨⟨?_, ?_⟩, fun hQ0 ↦ ⟨?_, ?_⟩⟩
  · rw [← bld_S_eq_row hQ, bld_S]; simp only [add_zero]
  · rw [← bld_S_one_succ i hQ, bld_S]
  · rw [bld_row_closed hQ hQ0, add_zero, mul_comm (i + 1) i]
  · rw [bld_row_closed hQ hQ0, sq, show i + 1 + 1 = i + 2 by ring]

/-- **Theorem 275 (2)** (v250). For a primitive `m`-th root of unity `ζ` and `‖x‖ < 1`, as
`t → 0⁺`, `G₁(x; ζe^{−t}) → Σ_{i<m} (ζ)_i ζ^{−i(i+1)} xⁱ = Σ_{n<m} (ζ)_n ζ^{n+1} H_n(x; ζ)` and
`G₃(x; ζe^{−t}) → 1 + Σ_{i=1}^m (ζ)_{i−1} ζ^{−i²} xⁱ = Σ_{n=1}^m (ζ)_{n−1} ζⁿ H_n(x; ζ)`.

Scope: `ζ, x ∈ ℂ`, `m ≥ 1`; `G₁`, `G₃` the single sums `bld_G1`, `bld_G3` of part (1); `ζ^{−k}`
written `ζ⁻¹ ^ k`; the sums over `1 ≤ i ≤ m` with `i ↦ i + 1`; the limit along `𝓝[>] 0`.
Nothing omitted.

[formalises: v250 Theorem 275 (2)] -/
theorem theorem275_2 (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) {x : ℂ} (hx : ‖x‖ < 1) :
    (Tendsto (fun t ↦ bld_G1 x (bld_Q ζ t)) (𝓝[>] 0)
        (𝓝 (∑ i ∈ range m, (ζ; ζ)_i * ζ⁻¹ ^ (i * (i + 1)) * x ^ i)) ∧
      ∑ i ∈ range m, (ζ; ζ)_i * ζ⁻¹ ^ (i * (i + 1)) * x ^ i =
        ∑ n ∈ range m, (ζ; ζ)_n * ζ ^ (n + 1) * blc_H ζ n x) ∧
    (Tendsto (fun t ↦ bld_G3 x (bld_Q ζ t)) (𝓝[>] 0)
        (𝓝 (1 + ∑ i ∈ range m, (ζ; ζ)_i * ζ⁻¹ ^ ((i + 1) ^ 2) * x ^ (i + 1))) ∧
      1 + ∑ i ∈ range m, (ζ; ζ)_i * ζ⁻¹ ^ ((i + 1) ^ 2) * x ^ (i + 1) =
        ∑ n ∈ range m, (ζ; ζ)_n * ζ ^ (n + 1) * blc_H ζ (n + 1) x) :=
  ⟨⟨(bld_G_tendsto_small hm hζ hx).1, (bld_term_sums hm hζ x).1⟩,
    ⟨(bld_G_tendsto_small hm hζ hx).2, (bld_term_sums hm hζ x).2⟩⟩

/-- **Theorem 275 (3)** (v250; the paper's Theorem 1.6). For a primitive `m`-th root of unity
`ζ`, as `t → 0⁺`: `G₁(1; ζe^{−t}) → 2F₁(ζ⁻¹)`, `1 − G₃(1; ζe^{−t}) → 2F₃(ζ⁻¹)`;
`P₁(ζe^{−t}) → −F₁(ζ⁻¹) = 2P₁^term(ζ)`, `P₃(ζe^{−t}) → F₃(ζ⁻¹) = 2P₃^term(ζ)`; and the single-sum
tails `Σ_{n≥m} (Q)_n Q^{n+1} h_n(Q) → F₁(ζ⁻¹)`, `Σ_{n≥m+1} (Q)_{n−1} Qⁿ h_n(Q) → −F₃(ζ⁻¹)`.

Scope: `ζ ∈ ℂ`, `m ≥ 1`, `Q = ζe^{−t}` (`bld_Q ζ t`), limits along `𝓝[>] 0`. `F₁(ζ⁻¹)`,
`F₃(ζ⁻¹)` are the terminating sums `blc_F1 ζ⁻¹ m`, `blc_F3 ζ⁻¹ m` and `P_j^term(ζ)` are
`blc_P1 ζ m`, `blc_P3 ζ m` of v249 Corollary 113 (`MockTheta.BlrRoots`). `P₁`, `P₃` are the
`q`-series `P₁(Q) = −½ Σ_k c_k Q^k`, `P₃(Q) = ½(1 − Σ_k c'_k Q^k)`, where `c_k`, `c'_k` are the
coefficients of the formal series `G₁(1; X) = Σ_n (X)_n X^{n+1} h_n(X)` and
`G₃(1; X) = Σ_n (X)_n X^{n+1} h_{n+1}(X)` in `ℤ⟦X⟧` (`bld_Gf`, with `bld_hasSum_Gf`); these
series are shown to converge absolutely to `−½G₁(1; Q)`, `½(1 − G₃(1; Q))` for `‖Q‖ < 1`. These
are the cone sums `P₁ = Nminus 3 1`, `P₃ = Nminus 1 1` of Theorem 103 (`MockTheta.ZS.theorem103`,
in `ℂ[[s]]`, `Q = s²`) evaluated analytically: for `‖s²‖ < 1`, `Σ_m [s^m]P₁ · s^m` sums to
`P₁(s²)` and likewise `P₃` (via `corollary58_b`, v197 Corollary 58). The tails are over
`n ↦ n + m`.

[formalises: v250 Theorem 275 (3)] -/
theorem theorem275_3 (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) :
    Tendsto (fun t ↦ bld_G1 1 (bld_Q ζ t)) (𝓝[>] 0) (𝓝 (2 * blc_F1 ζ⁻¹ m)) ∧
    Tendsto (fun t ↦ 1 - bld_G3 1 (bld_Q ζ t)) (𝓝[>] 0) (𝓝 (2 * blc_F3 ζ⁻¹ m)) ∧
    (∀ Q : ℂ, ‖Q‖ < 1 →
      HasSum (fun k ↦ ((PowerSeries.coeff k (bld_Gf 0) : ℤ) : ℂ) * Q ^ k) (bld_G1 1 Q) ∧
      HasSum (fun k ↦ ((PowerSeries.coeff k (bld_Gf 1) : ℤ) : ℂ) * Q ^ k) (bld_G3 1 Q)) ∧
    (∀ s : ℂ, ‖s ^ 2‖ < 1 →
      HasSum (fun m : ℕ ↦ PowerSeries.coeff m (MockTheta.ZS.Nminus 3 1 : PowerSeries ℂ) * s ^ m)
        (bld_P1an (s ^ 2)) ∧
      HasSum (fun m : ℕ ↦ PowerSeries.coeff m (MockTheta.ZS.Nminus 1 1 : PowerSeries ℂ) * s ^ m)
        (bld_P3an (s ^ 2))) ∧
    Tendsto (fun t ↦ bld_P1an (bld_Q ζ t)) (𝓝[>] 0) (𝓝 (-blc_F1 ζ⁻¹ m)) ∧
    -blc_F1 ζ⁻¹ m = 2 * blc_P1 ζ m ∧
    Tendsto (fun t ↦ bld_P3an (bld_Q ζ t)) (𝓝[>] 0) (𝓝 (blc_F3 ζ⁻¹ m)) ∧
    blc_F3 ζ⁻¹ m = 2 * blc_P3 ζ m ∧
    Tendsto (fun t ↦ ∑' n : ℕ, (bld_Q ζ t; bld_Q ζ t)_(n + m) * bld_Q ζ t ^ (n + m + 1) *
      blc_h (bld_Q ζ t) (n + m)) (𝓝[>] 0) (𝓝 (blc_F1 ζ⁻¹ m)) ∧
    Tendsto (fun t ↦ ∑' n : ℕ, (bld_Q ζ t; bld_Q ζ t)_(n + m) * bld_Q ζ t ^ (n + m + 1) *
      blc_h (bld_Q ζ t) (n + m + 1)) (𝓝[>] 0) (𝓝 (-blc_F3 ζ⁻¹ m)) := by
  obtain ⟨h1, h3⟩ := bld_G_tendsto_one hm hζ
  obtain ⟨⟨c1, c3⟩, e1, e3⟩ := bld_cor113 hm hζ
  have hbr : ∀ Q : ℂ, ‖Q‖ < 1 →
      HasSum (fun k ↦ ((PowerSeries.coeff k (bld_Gf 0) : ℤ) : ℂ) * Q ^ k) (bld_G1 1 Q) ∧
      HasSum (fun k ↦ ((PowerSeries.coeff k (bld_Gf 1) : ℤ) : ℂ) * Q ^ k) (bld_G3 1 Q) := by
    intro Q hQ
    refine ⟨?_, bld_bridge hQ le_rfl⟩
    have := bld_bridge hQ (c := 0) zero_le_one
    simp only [add_zero] at this
    exact this
  refine ⟨h1, h3, hbr, fun s hs ↦ bld_hasSum_cone hs, ?_, by rw [c1]; ring, ?_, c3, ?_, ?_⟩
  · have := h1.const_mul (-(1 / 2) : ℂ)
    rw [show -(1 / 2 : ℂ) * (2 * blc_F1 ζ⁻¹ m) = -blc_F1 ζ⁻¹ m by ring] at this
    refine this.congr' ?_
    filter_upwards [bld_eventually_lt hm hζ] with t ht
    rw [bld_P1an_eq ht]
  · have := h3.const_mul (1 / 2 : ℂ)
    rw [show (1 / 2 : ℂ) * (2 * blc_F3 ζ⁻¹ m) = blc_F3 ζ⁻¹ m by ring] at this
    refine this.congr' ?_
    filter_upwards [bld_eventually_lt hm hζ] with t ht
    rw [bld_P3an_eq ht]
  · have hL : Tendsto (fun t ↦ ∑' n : ℕ, (bld_Q ζ t; bld_Q ζ t)_n * bld_Q ζ t ^ (n + 1) *
        blc_H (bld_Q ζ t) (n + 0) 1) (𝓝[>] 0) (𝓝 (2 * blc_F1 ζ⁻¹ m)) := by
      simp only [add_zero]; exact h1
    have := bld_tail_tendsto hm hζ zero_le_one hL
    rw [e1, show 2 * blc_F1 ζ⁻¹ m - blc_F1 ζ⁻¹ m = blc_F1 ζ⁻¹ m by ring] at this
    simpa only [add_zero, blc_h] using this
  · have hL : Tendsto (fun t ↦ ∑' n : ℕ, (bld_Q ζ t; bld_Q ζ t)_n * bld_Q ζ t ^ (n + 1) *
        blc_H (bld_Q ζ t) (n + 1) 1) (𝓝[>] 0) (𝓝 (1 - 2 * blc_F3 ζ⁻¹ m)) := by
      have := (tendsto_const_nhds (x := (1 : ℂ))).sub h3
      simp only [sub_sub_cancel] at this
      exact this
    have := bld_tail_tendsto hm hζ le_rfl hL
    rw [e3, show 1 - 2 * blc_F3 ζ⁻¹ m - (1 - blc_F3 ζ⁻¹ m) = -blc_F3 ζ⁻¹ m by ring] at this
    simpa only [blc_h] using this

/-- **v250 Theorem 275**, all three parts: (1) the single-sum, double-sum and row forms of
`G₁`, `G₃` (`theorem275_1`), (2) their radial limits at a primitive `m`-th root of unity for
`‖x‖ < 1` (`theorem275_2`), and (3) the limits at `x = 1`, those of the cone sums `P₁`, `P₃` of
Theorem 103, `−F₁(ζ⁻¹) = 2P₁^term(ζ)` and `F₃(ζ⁻¹) = 2P₃^term(ζ)`, and of the single-sum tails
(`theorem275_3`).

Scope: as in the three parts (`Q, x, ζ ∈ ℂ`, `‖Q‖ < 1`, `Q = ζe^{−t}` with `t → 0⁺`); the
statements are those of `theorem275_1`, `theorem275_2`, `theorem275_3`, quantified over all their
arguments. Nothing omitted.

[formalises: v250 Theorem 275] -/
theorem theorem275 :
    type_of% @theorem275_1 ∧ type_of% @theorem275_2 ∧ type_of% @theorem275_3 :=
  ⟨@theorem275_1, @theorem275_2, @theorem275_3⟩

end MockTheta.BlrRadial
