module

public import MockTheta.N6V251B
public import MockTheta.K154Cor29
public import MockTheta.BlrRadialCone
public import QSeries.Analytic.SqEval
import Mathlib.Tactic

/-!
# The lattice values `u_{−κ}(Q)` of `k = 1` as functions on `‖Q‖ < 1`; v251 Theorem 276 (3)

The lattice values `u_{−κ}` of v149/v154 are formal series in `s = Q^{1/2}` with even powers only
(`MockTheta.ZS.uK`: `u₀ = −P₁`, `u₋₁ = −Q·P₃` from the cone sums and the three-term relation).
Here they are evaluated: `n8_u κ Q = Σ_k [s^{2k}]u_{−κ} · Q^k`, convergent for `‖Q‖ < 1`
(`n8_sqEv_uK`, with the predicate `QSeries.Analytic.SqEv`), and

* `n8_u_zero`, `n8_u_one`, `n8_u_rec`: `u₀ = −P₁`, `u₋₁ = −Q·P₃` (`bld_P1an`, `bld_P3an` of
  v250 Theorem 275 (3)) and `u_{−κ−2} = Q^{κ+2}(u_{−κ} − 1) + Q·u_{−κ−1}` for the functions;
* `n8_theorem276_3`: v251 Theorem 276 (3), `u_{−κ}(ζe^{−t}) → 𝒢(−ζ^{−κ}; ζ^{−1})`, from
  `MockTheta.N6.n6_theorem276_3`, whose three hypotheses are the three lemmas above;
* the analytic form of v154 Lemma P146 (ii) and Corollary 29 (b), as v251 uses them: for
  `v_κ(1; Q) = Q^κ Σ_l (Q)_l Q^{l+1} H_{κ+l}(1; Q)` (`n8_v`, absolutely convergent, `n8_hasSum_W`),
  `2u_{−κ}(Q) = v_κ(1; Q) − π_κ(Q)` (`n8_two_u_eq`), the truncations
  `2u_{−κ}^{(M)}(Q) = v_κ^{(M)}(1; Q) − π_κ(Q)` of v251 tend to `2u_{−κ}(Q)` (`n8_tendsto_trunc`),
  and `v_{κ+2} = Q^{κ+2}(v_κ + h_κ − 1) + Q·v_{κ+1}` (`n8_v_rec`). These come from the formal
  identities (`MockTheta.KM.km_v_eq`, `km_P146_ii`) by `SqEv`; the step from the formal sum
  `Σ_l (Q)_l Q^{l+1} H_{κ+l}(1)` to its value is the majorant argument of `BlrRadialBridge.lean`
  for every shift `κ` (`n8_summable_coeff`, `n8_bridge`).

v154 states Lemma P146 and Corollary 29 for formal series, so the analytic forms carry no tag.
-/

@[expose] public section

open Finset Filter Topology PowerSeries
open scoped QTheory

namespace MockTheta.N8

open MockTheta.BlrRadial MockTheta.BlrRoots MockTheta.T2 MockTheta.N6 MockTheta.ZS MockTheta.KM
open QSeries.Analytic

variable {m : ℕ} {ζ Q : ℂ}

/-! ### The cone sums `P₁`, `P₃` as series in `Q = s²` -/

/-- `P₁ = 𝒩⁻_{(3,1)}` is a series in `Q = s²` with the value `bld_P1an Q` on `‖Q‖ < 1`. -/
lemma n8_sqEv_P1 (hQ : ‖Q‖ < 1) : SqEv (Nminus 3 1 : ℂ⟦X⟧) Q (bld_P1an Q) := by
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [(bld_coeff_Nminus two_ne_zero k).1]; simp [bld_e, hk]
  · have hb := (bld_bridge hQ (c := 0) zero_le_one).summable.hasSum.mul_left (-(1 / 2) : ℂ)
    rw [bld_P1an]
    refine hb.congr_fun fun k ↦ ?_
    have hev : bld_e 0 (2 * k) = coeff k (bld_Gf 0) := by simp [bld_e]
    rw [(bld_coeff_Nminus two_ne_zero (2 * k)).1, hev]; ring

/-- `P₃ = 𝒩⁻_{(1,1)}` is a series in `Q = s²` with the value `bld_P3an Q` on `‖Q‖ < 1`. -/
lemma n8_sqEv_P3 (hQ : ‖Q‖ < 1) : SqEv (Nminus 1 1 : ℂ⟦X⟧) Q (bld_P3an Q) := by
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · have hk0 : k ≠ 0 := by rintro rfl; exact hk ⟨0, rfl⟩
    rw [(bld_coeff_Nminus two_ne_zero k).2]; simp [bld_e, hk, hk0]
  · have hb := ((hasSum_ite_eq 0 (1 : ℂ)).sub
      (bld_bridge hQ (c := 1) le_rfl).summable.hasSum).mul_left (1 / 2 : ℂ)
    rw [bld_P3an]
    refine hb.congr_fun fun k ↦ ?_
    have hev : bld_e 1 (2 * k) = coeff k (bld_Gf 1) := by simp [bld_e]
    rw [(bld_coeff_Nminus two_ne_zero (2 * k)).2, hev]
    rcases k with _ | k <;> simp <;> ring

/-! ### The lattice values -/

/-- The lattice value `u_{−κ}(Q)` of `k = 1` (v149, v154) as a function: the formal series
`uK κ ∈ ℂ⟦s⟧` has even powers of `s` only (`n8_sqEv_uK`), and `n8_u κ Q` is its sum
`Σ_k [s^{2k}]u_{−κ} · Q^k` as a series in `Q = s²`; it converges for `‖Q‖ < 1`. -/
noncomputable def n8_u (κ : ℕ) (Q : ℂ) : ℂ := ∑' k : ℕ, coeff (2 * k) (uK κ : ℂ⟦X⟧) * Q ^ k

lemma n8_exists_sqEv_uK (hQ : ‖Q‖ < 1) (κ : ℕ) : ∃ v, SqEv (uK κ : ℂ⟦X⟧) Q v := by
  induction κ using Nat.twoStepInduction with
  | zero => exact ⟨_, by rw [uK]; exact (n8_sqEv_P1 hQ).neg⟩
  | one => exact ⟨_, by rw [uK]; exact ((n8_sqEv_P3 hQ).X_pow_mul 1).neg⟩
  | more κ h0 h1 =>
    obtain ⟨v0, h0⟩ := h0
    obtain ⟨v1, h1⟩ := h1
    exact ⟨_, by rw [uK]; exact ((h0.sub (SqEv.one Q)).X_pow_mul (κ + 2)).add (h1.X_pow_mul 1)⟩

/-- **Convergence.** For `‖Q‖ < 1` the formal lattice value `uK κ` has only even powers of `s`,
and `Σ_k [s^{2k}]u_{−κ} · Q^k` converges to `n8_u κ Q`. -/
theorem n8_sqEv_uK (hQ : ‖Q‖ < 1) (κ : ℕ) : SqEv (uK κ : ℂ⟦X⟧) Q (n8_u κ Q) := by
  obtain ⟨v, h⟩ := n8_exists_sqEv_uK hQ κ
  exact h.congr h.tsum_eq.symm

/-- The series converges absolutely. -/
lemma n8_summable_norm_u (hQ : ‖Q‖ < 1) (κ : ℕ) :
    Summable fun k : ℕ ↦ ‖coeff (2 * k) (uK κ : ℂ⟦X⟧) * Q ^ k‖ :=
  (n8_sqEv_uK hQ κ).2.summable.norm

/-- Evaluation in `s = Q^{1/2}`: for `‖s‖ < 1`, `Σ_j [s^j]u_{−κ} · s^j = u_{−κ}(s²)`. -/
lemma n8_hasSum_u_sq {s : ℂ} (hs : ‖s‖ < 1) (κ : ℕ) :
    HasSum (fun j : ℕ ↦ coeff j (uK κ : ℂ⟦X⟧) * s ^ j) (n8_u κ (s ^ 2)) :=
  (n8_sqEv_uK (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hs two_ne_zero) κ).hasSum_sq

/-- `u₀(Q) = −P₁(Q)` on `‖Q‖ < 1`. -/
theorem n8_u_zero (hQ : ‖Q‖ < 1) : n8_u 0 Q = -bld_P1an Q :=
  (n8_sqEv_uK hQ 0).unique (by rw [uK]; exact (n8_sqEv_P1 hQ).neg)

/-- `u₋₁(Q) = −Q·P₃(Q)` on `‖Q‖ < 1`. -/
theorem n8_u_one (hQ : ‖Q‖ < 1) : n8_u 1 Q = -(Q * bld_P3an Q) := by
  have h : SqEv (uK 1 : ℂ⟦X⟧) Q (-(Q ^ 1 * bld_P3an Q)) := by
    rw [uK]; exact ((n8_sqEv_P3 hQ).X_pow_mul 1).neg
  rw [pow_one] at h
  exact (n8_sqEv_uK hQ 1).unique h

/-- The three-term relation `u_{−κ−2}(Q) = Q^{κ+2}(u_{−κ}(Q) − 1) + Q·u_{−κ−1}(Q)` on
`‖Q‖ < 1`. -/
theorem n8_u_rec (hQ : ‖Q‖ < 1) (κ : ℕ) :
    n8_u (κ + 2) Q = Q ^ (κ + 2) * (n8_u κ Q - 1) + Q * n8_u (κ + 1) Q := by
  have h : SqEv (uK (κ + 2) : ℂ⟦X⟧) Q
      (Q ^ (κ + 2) * (n8_u κ Q - 1) + Q ^ 1 * n8_u (κ + 1) Q) := by
    rw [uK]
    exact (((n8_sqEv_uK hQ κ).sub (SqEv.one Q)).X_pow_mul (κ + 2)).add
      ((n8_sqEv_uK hQ (κ + 1)).X_pow_mul 1)
  rw [pow_one] at h
  exact (n8_sqEv_uK hQ (κ + 2)).unique h

/-- The three hypotheses of `MockTheta.N6.n6_theorem276_3` for `U κ Q = 2u_{−κ}(Q)`. -/
lemma n8_two_u_hyp :
    (∀ Q : ℂ, ‖Q‖ < 1 → 2 * n8_u 0 Q = -2 * bld_P1an Q) ∧
    (∀ Q : ℂ, ‖Q‖ < 1 → 2 * n8_u 1 Q = -2 * Q * bld_P3an Q) ∧
    ∀ (κ : ℕ) (Q : ℂ), ‖Q‖ < 1 →
      2 * n8_u (κ + 2) Q = Q ^ (κ + 2) * (2 * n8_u κ Q - 2) + Q * (2 * n8_u (κ + 1) Q) :=
  ⟨fun Q hQ ↦ by rw [n8_u_zero hQ]; ring, fun Q hQ ↦ by rw [n8_u_one hQ]; ring,
    fun κ Q hQ ↦ by rw [n8_u_rec hQ]; ring⟩

/-- **Theorem 276 (3)** (v251): for every `κ ≥ 0` and every primitive `m`-th root of unity `ζ`,
`lim_{t → 0⁺} u_{−κ}(ζe^{−t}) = 𝒢(−ζ^{−κ}; ζ^{−1}) = 2u_{−κ}^{term}(ζ)`.

Scope: `u_{−κ}(Q)` is `n8_u κ Q`, the lattice value of `k = 1` (the formal series
`MockTheta.ZS.uK κ` of v149/v154, defined from the cone sums `P₁`, `P₃` and the three-term
relation) summed as a power series in `Q`; it converges on `‖Q‖ < 1` (`n8_sqEv_uK`) and equals
`½(v_κ(1; Q) − π_κ(Q))` there (`n8_two_u_eq`, the analytic form of v154 Corollary 29 (b)).
`𝒢(−ζ^{−κ}; ζ^{−1})` is the terminating sum `n6_GM ζ ζ⁻¹ κ m = Σ_{n<m} (ζ)_n ζ^{−n(n+1)−κn}`, and
`2u_{−κ}^{term}(ζ) = v_κ^{(m)}(1; ζ) − π_κ(ζ)` (`rk_v340`, `t2_πv`); `Q = ζe^{−t}` is `bld_Q ζ t`
and `t → 0⁺` is `𝓝[>] 0`. No hypotheses beyond `0 < m` and `ζ` primitive.
[formalises: v251 Theorem 276 (3)] -/
theorem n8_theorem276_3 (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) (κ : ℕ) :
    Tendsto (fun t ↦ n8_u κ (bld_Q ζ t)) (𝓝[>] 0) (𝓝 (n6_GM ζ ζ⁻¹ κ m)) ∧
      n6_GM ζ ζ⁻¹ κ m = rk_v340 ζ κ m 1 - t2_πv ζ κ := by
  obtain ⟨h0, h1, hrec⟩ := n8_two_u_hyp
  obtain ⟨h, e⟩ := n6_theorem276_3 hm hζ (fun κ Q ↦ 2 * n8_u κ Q) h0 h1 hrec κ
  refine ⟨?_, e⟩
  have h2 := h.const_mul (1 / 2 : ℂ)
  simp only [one_div, ← mul_assoc, inv_mul_cancel₀ (two_ne_zero (α := ℂ)), one_mul] at h2
  exact h2

/-! ### The analytic form of v154 Corollary 29 (b) and Lemma P146 (ii) -/

/-- The majorant at `r = ‖Q‖` for every shift `c` (`bld_eval_P_le` has `c ≤ 1`). -/
lemma n8_eval_P_le (hQ : ‖Q‖ < 1) (c n : ℕ) :
    (bld_P c n).eval₂ (Int.castRingHom ℝ) ‖Q‖ ≤ Real.exp (1 / (1 - ‖Q‖)) *
      ((n + c + 1) * (Real.exp (1 / (1 - ‖(‖Q‖ : ℂ)‖)) /
        (‖bld_pinf (‖Q‖ : ℂ) 1‖ / Real.exp (1 / (1 - ‖(‖Q‖ : ℂ)‖))) ^ 2)) * ‖Q‖ ^ (n + 1) := by
  set r := ‖Q‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hrC : ‖(r : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hr0]; exact hQ
  set B := Real.exp (1 / (1 - ‖(r : ℂ)‖)) /
    (‖bld_pinf (r : ℂ) 1‖ / Real.exp (1 / (1 - ‖(r : ℂ)‖))) ^ 2
  have hq : ∀ N i, qChoose r N i ≤ B := fun N i ↦ by
    have h1 := bld_norm_qChoose_le hrC N i
    have e : (qChoose (r : ℂ) N i) = ((qChoose r N i : ℝ) : ℂ) := by
      exact (map_qChoose (f := Complex.ofRealHom)).symm
    rw [e, Complex.norm_real] at h1
    exact (le_abs_self _).trans h1
  have hh : blc_H r (n + c) 1 ≤ (n + c + 1) * B := by
    rw [blc_H]
    calc ∑ i ∈ range (n + c + 1), qChoose r (n + c) i * 1 ^ i ≤ ∑ i ∈ range (n + c + 1), B :=
          sum_le_sum fun i _ ↦ by rw [one_pow, mul_one]; exact hq _ _
      _ = (n + c + 1) * B := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have hh0 : 0 ≤ blc_H r (n + c) 1 := by
    rw [blc_H]
    refine sum_nonneg fun i _ ↦ ?_
    rw [one_pow, mul_one]
    have := bld_Nonneg_qChoose (n + c) i
    have e : qChoose r (n + c) i = (qChoose (Polynomial.X : Polynomial ℤ) (n + c) i).eval₂
        (Int.castRingHom ℝ) r := by
      rw [← Polynomial.coe_eval₂RingHom, map_qChoose]; simp
    rw [e, Polynomial.eval₂_eq_sum_range]
    exact sum_nonneg fun k _ ↦ mul_nonneg (by simpa using this k) (pow_nonneg hr0 _)
  rw [bld_eval_P]
  calc (∏ j ∈ range n, (1 + r ^ (j + 1))) * r ^ (n + 1) * blc_H r (n + c) 1
      = (∏ j ∈ range n, (1 + r ^ (j + 1))) * blc_H r (n + c) 1 * r ^ (n + 1) := by ring
    _ ≤ Real.exp (1 / (1 - r)) * ((n + c + 1) * B) * r ^ (n + 1) := by
        gcongr
        · exact bld_prod_le hr0 hQ n

/-- Absolute convergence of the double family `(n, k) ↦ [X^k] p_n · Q^k`, `p_n = bld_p c n`, for
every shift `c`. -/
lemma n8_summable_coeff (hQ : ‖Q‖ < 1) (c : ℕ) :
    Summable fun p : ℕ × ℕ ↦ ‖(((bld_p c p.1).coeff p.2 : ℤ) : ℂ)‖ * ‖Q‖ ^ p.2 := by
  set r := ‖Q‖
  have hr0 : 0 ≤ r := norm_nonneg _
  rw [summable_prod_of_nonneg (fun _ ↦ by positivity)]
  have hfin : ∀ n, ∀ k ∉ range ((bld_P c n).natDegree + 1),
      ‖(((bld_p c n).coeff k : ℤ) : ℂ)‖ * r ^ k = 0 := fun n k hk ↦ by
    rw [bld_coeff_p_eq_zero_of_P c n (by simp at hk; omega)]; simp
  refine ⟨fun n ↦ summable_of_ne_finset_zero (hfin n), ?_⟩
  set C := Real.exp (1 / (1 - r)) * (Real.exp (1 / (1 - ‖(r : ℂ)‖)) /
    (‖bld_pinf (r : ℂ) 1‖ / Real.exp (1 / (1 - ‖(r : ℂ)‖))) ^ 2)
  have hC : 0 ≤ C := by positivity
  have hg : Summable fun n : ℕ ↦ C * ((n + c + 1) * r ^ (n + 1)) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hr0])
    have h2 := summable_geometric_of_lt_one hr0 hQ
    refine ((h1.add (h2.mul_left (c + 1 : ℝ))).mul_left (C * r)).congr fun n ↦ ?_
    simp only [pow_succ]; ring
  refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) (fun n ↦ ?_) hg
  rw [tsum_eq_sum (hfin n)]
  calc ∑ k ∈ range ((bld_P c n).natDegree + 1), ‖(((bld_p c n).coeff k : ℤ) : ℂ)‖ * r ^ k
      ≤ ∑ k ∈ range ((bld_P c n).natDegree + 1), ((bld_P c n).coeff k : ℝ) * r ^ k := by
        refine sum_le_sum fun k _ ↦ ?_
        rw [Complex.norm_intCast]
        gcongr
        exact_mod_cast bld_Maj_p c n k
    _ = (bld_P c n).eval₂ (Int.castRingHom ℝ) r := by
        rw [Polynomial.eval₂_eq_sum_range]; simp
    _ ≤ _ := (n8_eval_P_le hQ c n).trans_eq (by ring)

/-- `Σ_{l≥0} (Q)_l Q^{l+1} H_{κ+l}(1; Q)`, so that `v_κ(1; Q) = Q^κ · n8_W κ Q`. -/
noncomputable def n8_W (κ : ℕ) (Q : ℂ) : ℂ :=
  ∑' l : ℕ, (Q; Q)_l * Q ^ (l + 1) * blc_H Q (κ + l) 1

/-- `v_κ(1; Q) = Q^κ Σ_{l≥0} (Q)_l Q^{l+1} H_{κ+l}(1; Q)` (v154, v251). -/
noncomputable def n8_v (κ : ℕ) (Q : ℂ) : ℂ := Q ^ κ * n8_W κ Q

/-- The bridge for every shift `c`: `Σ_k c_k Q^k = Σ_l (Q)_l Q^{l+1} H_{c+l}(1; Q)`, `c_k` the
coefficients of `bld_Gf c`; both sums converge absolutely. -/
lemma n8_bridge (hQ : ‖Q‖ < 1) (c : ℕ) :
    HasSum (fun k ↦ ((coeff k (bld_Gf c) : ℤ) : ℂ) * Q ^ k) (n8_W c Q) ∧
      HasSum (fun l : ℕ ↦ (Q; Q)_l * Q ^ (l + 1) * blc_H Q (c + l) 1) (n8_W c Q) ∧
      Summable fun l : ℕ ↦ ‖(Q; Q)_l * Q ^ (l + 1) * blc_H Q (c + l) 1‖ := by
  have hf : ∀ k, HasSum (fun n ↦ (bld_p c n).coeff k) (coeff k (bld_Gf c)) := fun k ↦ by
    rw [bld_Gf, coeff_mk]
    exact hasSum_sum_of_ne_finset_zero fun n hn ↦
      bld_coeff_p_eq_zero c (by simp at hn; omega)
  obtain ⟨h1, h2, -⟩ := hasSum_coeff_mul_pow_int hf (n8_summable_coeff hQ c)
  have e : ∀ l : ℕ, (bld_p c l).eval₂ (Int.castRingHom ℂ) Q =
      (Q; Q)_l * Q ^ (l + 1) * blc_H Q (c + l) 1 := fun l ↦ by rw [bld_eval_p, add_comm l c]
  simp only [e] at h1 h2
  exact ⟨h1, h2, h2.summable.norm⟩

/-- The series of `v_κ(1; Q)` converges for `‖Q‖ < 1`. -/
lemma n8_hasSum_W (hQ : ‖Q‖ < 1) (κ : ℕ) :
    HasSum (fun l : ℕ ↦ (Q; Q)_l * Q ^ (l + 1) * blc_H Q (κ + l) 1) (n8_W κ Q) :=
  (n8_bridge hQ κ).2.1

open scoped PowerSeries.DiscreteTopology in
lemma n8_w_eq_Sf (κ : ℕ) : (km_w κ : ℂ⟦X⟧) = bld_Sf ℂ κ := by
  rw [km_w, bld_Sf]
  refine tsum_congr fun l ↦ ?_
  have e : (km_Hn (κ + l) : ℂ⟦X⟧) = blc_h (X ^ 2) (l + κ) := by
    simp [km_Hn, blc_h, blc_H, add_comm]
  rw [e]; ring

/-- The formal `Σ_l (Q)_l Q^{l+1} H_{κ+l}(1)` of v154 has the value `n8_W κ Q`. -/
lemma n8_sqEv_w (hQ : ‖Q‖ < 1) (κ : ℕ) : SqEv (km_w κ : ℂ⟦X⟧) Q (n8_W κ Q) := by
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [n8_w_eq_Sf, bld_coeff_Sf]; simp [bld_e, hk]
  · refine (n8_bridge hQ κ).1.congr_fun fun k ↦ ?_
    rw [n8_w_eq_Sf, bld_coeff_Sf]; simp [bld_e]

/-- `h_κ = Σ_j [κ; j] Q^j` has the value `H_κ(Q; Q)`. -/
lemma n8_sqEv_h (κ : ℕ) (Q : ℂ) : SqEv (km_h κ : ℂ⟦X⟧) Q (blc_H Q κ Q) := by
  have h := SqEv.eval₂ (Int.castRingHom ℂ)
    (blc_H (Polynomial.X : Polynomial ℤ) κ Polynomial.X) Q
  rw [← Polynomial.coe_eval₂RingHom, ← Polynomial.coe_eval₂RingHom, bld_map_blc_H,
    bld_map_blc_H] at h
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] at h
  refine h.of_eq ?_
  rw [blc_H, km_h]
  exact sum_congr rfl fun j _ ↦ by rw [pow_mul]

/-- The polynomials `π_κ` of v154 have the values `t2_πv Q κ`. -/
lemma n8_sqEv_π (Q : ℂ) (κ : ℕ) : SqEv (km_π κ : ℂ⟦X⟧) Q (t2_πv Q κ) := by
  induction κ using Nat.twoStepInduction with
  | zero => rw [km_π, t2_πv]; exact SqEv.zero Q
  | one =>
    have h := (SqEv.one Q).X_pow_mul 1
    rw [km_π, t2_πv]
    simpa using h
  | more κ h0 h1 =>
    rw [km_π, t2_πv]
    have h := ((h0.X_pow_mul (κ + 2)).add (h1.X_pow_mul 1)).add
      (((SqEv.one Q).add (n8_sqEv_h κ Q)).X_pow_mul (κ + 2))
    rw [pow_one] at h
    exact h

/-- **The analytic form of v154 Corollary 29 (b)**: on `‖Q‖ < 1`,
`2u_{−κ}(Q) = Q^κ Σ_{l≥0} (Q)_l Q^{l+1} H_{κ+l}(1; Q) − π_κ(Q)`, the series converging absolutely
(`n8_hasSum_W`). This is the function `2u_{−κ}(Q) = v_κ(1; Q) − π_κ(1; Q)` of v251. -/
theorem n8_two_u_eq (hQ : ‖Q‖ < 1) (κ : ℕ) : 2 * n8_u κ Q = n8_v κ Q - t2_πv Q κ := by
  have h1 : SqEv (km_v κ : ℂ⟦X⟧) Q (n8_v κ Q) := (n8_sqEv_w hQ κ).X_pow_mul κ
  have h2 : SqEv (km_v κ : ℂ⟦X⟧) Q (2 * n8_u κ Q + t2_πv Q κ) := by
    rw [km_v_eq two_ne_zero, show (2 : ℂ⟦X⟧) = PowerSeries.C (2 : ℂ) from (map_ofNat _ 2).symm]
    exact ((n8_sqEv_uK hQ κ).C_mul 2).add (n8_sqEv_π Q κ)
  rw [h1.unique h2]; ring

/-- The truncations `2u_{−κ}^{(M)}(Q) = v_κ^{(M)}(1; Q) − π_κ(Q)` of v251 Theorem 276 tend to
`2u_{−κ}(Q)` as `M → ∞`, for `‖Q‖ < 1`. -/
theorem n8_tendsto_trunc (hQ : ‖Q‖ < 1) (κ : ℕ) :
    Tendsto (fun M ↦ rk_v340 Q κ M 1 - t2_πv Q κ) atTop (𝓝 (2 * n8_u κ Q)) := by
  rw [n8_two_u_eq hQ, n8_v]
  exact (((n8_hasSum_W hQ κ).tendsto_sum_nat).const_mul (Q ^ κ)).sub_const _

/-- **The analytic form of v154 Lemma P146 (ii)**: on `‖Q‖ < 1`,
`v_{κ+2}(1; Q) = Q^{κ+2}(v_κ(1; Q) + h_κ(Q) − 1) + Q·v_{κ+1}(1; Q)`, `h_κ(Q) = H_κ(Q; Q)`. -/
theorem n8_v_rec (hQ : ‖Q‖ < 1) (κ : ℕ) :
    n8_v (κ + 2) Q = Q ^ (κ + 2) * (n8_v κ Q + blc_H Q κ Q - 1) + Q * n8_v (κ + 1) Q := by
  have hv : ∀ κ, SqEv (km_v κ : ℂ⟦X⟧) Q (n8_v κ Q) := fun κ ↦ (n8_sqEv_w hQ κ).X_pow_mul κ
  have h : SqEv (km_v (κ + 2) : ℂ⟦X⟧) Q
      (Q ^ (κ + 2) * (n8_v κ Q + blc_H Q κ Q - 1) + Q ^ 1 * n8_v (κ + 1) Q) := by
    rw [km_P146_ii]
    exact ((((hv κ).add (n8_sqEv_h κ Q)).sub (SqEv.one Q)).X_pow_mul (κ + 2)).add
      ((hv (κ + 1)).X_pow_mul 1)
  rw [pow_one] at h
  exact (hv (κ + 2)).unique h

end MockTheta.N8
