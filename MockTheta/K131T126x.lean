module

public import MockTheta.K131T126
import Mathlib.Tactic

/-!
# v131 Theorem 126 (i), (ii) for every `x`

The equations (e1)–(e3) and `D(x) = −1` of Theorem 126, for every `x ∈ K⸨X⸩` (`Q = X`, any
field `K`): the series `E(x)`, `O(x)`, `C(x)` converge for every Laurent series `x`, since their
terms carry `Q^{n²}`. Over the field `K = K₀(x)` of rational functions, with `x` the constant
`HahnSeries.C x`, this is the statement as identities of formal series in `Q` and `x`.
-/

open Finset Filter WithZero Function Topology
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.K131

open MockTheta.V104 MockTheta.Theorem31 MockTheta.V73 MockTheta.PropN MockTheta.Bailey13
open QSeries.Identities

variable {K : Type*} [Field K]

/-- The term `Q^{n²}·xⁿ·f/(Q)_m`. -/
noncomputable def kf_u (x : K⸨X⸩) (n m : ℕ) (f : K⸨X⸩) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ (n ^ 2) * x ^ n * f / ((pp : K⸨X⸩); pp)_m

lemma kf_exists_v (x : K⸨X⸩) : ∃ k : ℤ, Valued.v x ≤ exp k := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  · exact ⟨log (Valued.v x), (exp_log ((map_ne_zero _).2 hx)).ge⟩

lemma kf_v_u {x : K⸨X⸩} {k : ℤ} (hx : Valued.v x ≤ exp k) (n m : ℕ) {f : K⸨X⸩}
    (hf : Valued.v f ≤ 1) : Valued.v (kf_u x n m f) ≤ exp (-(n : ℤ) ^ 2 + k * n) := by
  rw [kf_u, map_div₀, map_mul, map_mul, V104.v_pp_pow, map_pow, v_poch_pp, div_one]
  calc _ ≤ exp (-((n ^ 2 : ℕ) : ℤ)) * exp k ^ n * 1 := by gcongr
    _ = _ := by rw [mul_one, ← exp_nsmul, ← exp_add]; congr 1; push_cast; simp; ring

lemma kf_summable_u (x : K⸨X⸩) (M : ℕ → ℕ) {F : ℕ → K⸨X⸩} (hF : ∀ n, Valued.v (F n) ≤ 1) :
    Summable (fun n ↦ kf_u x n (M n) (F n)) := by
  obtain ⟨k, hk⟩ := kf_exists_v x
  exact (isBase_pp (K := K)).summable ((k + 1) ^ 2) fun n ↦ (kf_v_u hk n (M n) (hF n)).trans
    (by rw [exp_le_exp]; nlinarith [sq_nonneg ((n : ℤ) - k - 1)])

/-- `E(x) = Σ_n Q^{n²}e_n xⁿ/(Q)_{2n}`. -/
noncomputable def kf_Ex (x : K⸨X⸩) : K⸨X⸩ := ∑' n : ℕ, kf_u x n (2 * n) (kf_e n)

/-- `O(x) = Σ_n Q^{n²}o_n xⁿ/(Q)_{2n}`. -/
noncomputable def kf_Ox (x : K⸨X⸩) : K⸨X⸩ := ∑' n : ℕ, kf_u x n (2 * n) (kf_o n)

/-- `C(x) = Σ_n Q^{n²}(−Q; Q)_n xⁿ/(Q)_{2n+1}`. -/
noncomputable def kf_Cx (x : K⸨X⸩) : K⸨X⸩ :=
  ∑' n : ℕ, kf_u x n (2 * n + 1) (qPochhammer (-(pp : K⸨X⸩)) pp n)

lemma kf_sEx (x : K⸨X⸩) : Summable (fun n : ℕ ↦ kf_u x n (2 * n) (kf_e n)) :=
  kf_summable_u x _ fun n ↦ (kf_v_eo n).1

lemma kf_sOx (x : K⸨X⸩) : Summable (fun n : ℕ ↦ kf_u x n (2 * n) (kf_o n)) :=
  kf_summable_u x _ fun n ↦ (kf_v_eo n).2

lemma kf_sCx (x : K⸨X⸩) :
    Summable (fun n : ℕ ↦ kf_u x n (2 * n + 1) (qPochhammer (-(pp : K⸨X⸩)) pp n)) :=
  kf_summable_u x _ fun n ↦ kf_v_negpoch n

lemma kf_cx1 (x : K⸨X⸩) (n : ℕ) :
    kf_u x (n + 1) (2 * (n + 1)) (kf_e (n + 1)) -
        kf_u (pp * x) (n + 1) (2 * (n + 1)) (kf_o (n + 1)) -
        kf_u (pp ^ 2 * x) (n + 1) (2 * (n + 1)) (kf_e (n + 1)) +
        kf_u (pp ^ 3 * x) (n + 1) (2 * (n + 1)) (kf_o (n + 1)) =
      pp * x * kf_u (pp ^ 2 * x) n (2 * n) (kf_e n) := by
  simp only [kf_u]
  rw [kf_e_succ, kf_o_succ, kf_poch2]
  have h1 := kf_ne1 (K := K) (2 * n)
  have h2 := kf_ne2 (K := K) n
  have h3 := poch_ne (K := K) (2 * n)
  field_simp
  ring

lemma kf_cx2 (x : K⸨X⸩) (n : ℕ) :
    pp * kf_u x (n + 1) (2 * (n + 1)) (kf_o (n + 1)) -
        kf_u (pp * x) (n + 1) (2 * (n + 1)) (kf_e (n + 1)) -
        pp * kf_u (pp ^ 2 * x) (n + 1) (2 * (n + 1)) (kf_o (n + 1)) +
        kf_u (pp ^ 3 * x) (n + 1) (2 * (n + 1)) (kf_e (n + 1)) =
      pp ^ 2 * x * kf_u (pp ^ 2 * x) n (2 * n) (kf_o n) := by
  simp only [kf_u]
  rw [kf_e_succ, kf_o_succ, kf_poch2]
  have h1 := kf_ne1 (K := K) (2 * n)
  have h2 := kf_ne2 (K := K) n
  have h3 := poch_ne (K := K) (2 * n)
  field_simp
  ring

lemma kf_cx3 (x : K⸨X⸩) (n : ℕ) :
    kf_u x (n + 1) (2 * (n + 1) + 1) (qPochhammer (-(pp : K⸨X⸩)) pp (n + 1)) -
        kf_u (pp * x) (n + 1) (2 * (n + 1) + 1) (qPochhammer (-(pp : K⸨X⸩)) pp (n + 1)) -
        pp * kf_u (pp ^ 2 * x) (n + 1) (2 * (n + 1) + 1)
          (qPochhammer (-(pp : K⸨X⸩)) pp (n + 1)) +
        pp * kf_u (pp ^ 3 * x) (n + 1) (2 * (n + 1) + 1)
          (qPochhammer (-(pp : K⸨X⸩)) pp (n + 1)) =
      pp * x * kf_u (pp ^ 2 * x) n (2 * n + 1) (qPochhammer (-(pp : K⸨X⸩)) pp n) := by
  simp only [kf_u]
  rw [qPochhammer_succ' (n := n), kf_poch3]
  have h1 := kf_ne2 (K := K) n
  have h2 := kf_ne3 (K := K) n
  have h3 := poch_ne (K := K) (2 * n + 1)
  field_simp
  ring

/-- (e1): `E(x) − O(Qx) − (1 + Qx)·E(Q²x) + O(Q³x) = 0`. -/
lemma kf_e1x (x : K⸨X⸩) :
    kf_Ex x - kf_Ox (pp * x) - (1 + pp * x) * kf_Ex (pp ^ 2 * x) + kf_Ox (pp ^ 3 * x) = 0 := by
  have H := ((((kf_sEx x).hasSum.sub (kf_sOx (pp * x)).hasSum).sub
    (kf_sEx (pp ^ 2 * x)).hasSum).add (kf_sOx (pp ^ 3 * x)).hasSum)
  have h := kf_assemble H (by simp [kf_u, kf_e_zero, kf_o_zero]) (kf_cx1 x)
  rw [tsum_mul_left] at h
  simp only [kf_Ex, kf_Ox] at h ⊢
  linear_combination h

/-- (e2): `Q·O(x) − E(Qx) − Q(1 + Qx)·O(Q²x) + E(Q³x) = 0`. -/
lemma kf_e2x (x : K⸨X⸩) :
    pp * kf_Ox x - kf_Ex (pp * x) - pp * (1 + pp * x) * kf_Ox (pp ^ 2 * x) +
      kf_Ex (pp ^ 3 * x) = 0 := by
  have H := (((((kf_sOx x).hasSum.mul_left pp).sub (kf_sEx (pp * x)).hasSum).sub
    ((kf_sOx (pp ^ 2 * x)).hasSum.mul_left pp)).add (kf_sEx (pp ^ 3 * x)).hasSum)
  have h := kf_assemble H (by simp [kf_u, kf_e_zero, kf_o_zero]) (kf_cx2 x)
  rw [tsum_mul_left] at h
  simp only [kf_Ex, kf_Ox] at h ⊢
  linear_combination h

/-- (e3): `C(x) − C(Qx) − Q(1 + x)·C(Q²x) + Q·C(Q³x) = 0`. -/
lemma kf_e3x (x : K⸨X⸩) :
    kf_Cx x - kf_Cx (pp * x) - pp * (1 + x) * kf_Cx (pp ^ 2 * x) + pp * kf_Cx (pp ^ 3 * x) = 0 := by
  have H := ((((kf_sCx x).hasSum.sub (kf_sCx (pp * x)).hasSum).sub
    ((kf_sCx (pp ^ 2 * x)).hasSum.mul_left pp)).add ((kf_sCx (pp ^ 3 * x)).hasSum.mul_left pp))
  have h := kf_assemble H (by simp [kf_u]) (kf_cx3 x)
  rw [tsum_mul_left] at h
  simp only [kf_Cx] at h ⊢
  linear_combination h

/-- `D(x) = det [E₀, O₀, C₁; Q·O₋₁, E₋₁, C₀; Q·O₁, E₁, Q·C₂]`, subscript `i`: the argument
`Qⁱx`. -/
noncomputable def kf_Dx (x : K⸨X⸩) : K⸨X⸩ :=
  kf_det3 (kf_Ex x) (kf_Ox x) (kf_Cx (pp * x)) (pp * kf_Ox (x / pp)) (kf_Ex (x / pp)) (kf_Cx x)
    (pp * kf_Ox (pp * x)) (kf_Ex (pp * x)) (pp * kf_Cx (pp ^ 2 * x))

/-- `D(Qy) = D(y)`. -/
lemma kf_Dx_mul (y : K⸨X⸩) : kf_Dx (pp * y) = kf_Dx y := by
  have hp := kf_hp (K := K)
  have e1 := kf_e1x (y / pp)
  have e2 := kf_e2x (y / pp)
  have e3 := kf_e3x y
  have w1 : (pp : K⸨X⸩) * (y / pp) = y := by field_simp
  have w2 : (pp : K⸨X⸩) ^ 2 * (y / pp) = pp * y := by field_simp
  have w3 : (pp : K⸨X⸩) ^ 3 * (y / pp) = pp ^ 2 * y := by field_simp
  rw [w1, w2, w3] at e1 e2
  rw [kf_Dx, kf_Dx, kf_det3, kf_det3, mul_div_cancel_left₀ y hp,
    show (pp : K⸨X⸩) * (pp * y) = pp ^ 2 * y by ring,
    show (pp : K⸨X⸩) ^ 2 * (pp * y) = pp ^ 3 * y by ring]
  linear_combination
    (pp * (kf_Ox (pp * y) * kf_Cx (pp * y) - kf_Cx (pp ^ 2 * y) * kf_Ex y)) * e1 -
    (kf_Ex (pp * y) * kf_Cx (pp * y) - kf_Cx (pp ^ 2 * y) * (pp * kf_Ox y)) * e2 +
    (kf_Ex (pp * y) * kf_Ex y - kf_Ox (pp * y) * (pp * kf_Ox y)) * e3

lemma kf_Dx_pow (x : K⸨X⸩) (m : ℕ) : kf_Dx ((pp : K⸨X⸩) ^ m * x) = kf_Dx x := by
  induction m with
  | zero => rw [pow_zero, one_mul]
  | succ m ih => rw [pow_succ, mul_comm _ pp, mul_assoc, kf_Dx_mul, ih]

lemma kf_v_tailx {y : K⸨X⸩} {k : ℤ} (hk : k ≤ 0) (hy : Valued.v y ≤ exp k) (M : ℕ → ℕ)
    {F : ℕ → K⸨X⸩} (hF : ∀ n, Valued.v (F n) ≤ 1) :
    Valued.v (∑' n : ℕ, kf_u y (n + 1) (M (n + 1)) (F (n + 1))) ≤ exp k :=
  LaurentSeries.valuation_le_of_hasSum
    ((kf_summable_u y M hF).comp_injective (add_left_injective 1)).hasSum _ fun n ↦
      (kf_v_u hy (n + 1) _ (hF _)).trans (exp_le_exp.2 (by push_cast; nlinarith))

lemma kf_Ex_tail (y : K⸨X⸩) : kf_Ex y - 1 =
    ∑' n : ℕ, kf_u y (n + 1) (2 * (n + 1)) (kf_e (n + 1)) := by
  have h0 : kf_u y 0 (2 * 0) (kf_e 0) = 1 := by simp [kf_u, kf_e_zero]
  rw [kf_Ex, (kf_sEx y).tsum_eq_zero_add, h0, add_sub_cancel_left]

lemma kf_Ox_tail (y : K⸨X⸩) : kf_Ox y - 0 =
    ∑' n : ℕ, kf_u y (n + 1) (2 * (n + 1)) (kf_o (n + 1)) := by
  have h0 : kf_u y 0 (2 * 0) (kf_o 0) = 0 := by simp [kf_u, kf_o_zero]
  rw [kf_Ox, (kf_sOx y).tsum_eq_zero_add, h0, zero_add, sub_zero]

lemma kf_Cx_tail (y : K⸨X⸩) : kf_Cx y - kf_c0 =
    ∑' n : ℕ, kf_u y (n + 1) (2 * (n + 1) + 1) (qPochhammer (-(pp : K⸨X⸩)) pp (n + 1)) := by
  have h0 : kf_u y 0 (2 * 0 + 1) (qPochhammer (-(pp : K⸨X⸩)) pp 0) = kf_c0 := by
    simp [kf_u, kf_c0]
  rw [kf_Cx, (kf_sCx y).tsum_eq_zero_add, h0, add_sub_cancel_left]

lemma kf_tendx {F : K⸨X⸩ → K⸨X⸩} {L : K⸨X⸩}
    (h : ∀ (y : K⸨X⸩) (k : ℤ), k ≤ 0 → Valued.v y ≤ exp k → Valued.v (F y - L) ≤ exp k)
    (z : K⸨X⸩) : Tendsto (fun m : ℕ ↦ F ((pp : K⸨X⸩) ^ m * z)) atTop (𝓝 L) := by
  obtain ⟨c, hc⟩ := kf_exists_v z
  rw [← tendsto_sub_nhds_zero_iff]
  refine QSeries.Identities.tendsto_zero_of_valuation_le fun D ↦ ?_
  filter_upwards [eventually_ge_atTop (D.toNat + c.natAbs)] with m hm
  have hv : Valued.v ((pp : K⸨X⸩) ^ m * z) ≤ exp (c - m) := by
    rw [map_mul, V104.v_pp_pow]
    calc _ ≤ exp (-(m : ℤ)) * exp c := by gcongr
      _ = _ := by rw [← exp_add]; congr 1; ring
  exact (h _ _ (by omega) hv).trans (exp_le_exp.2 (by omega))

lemma kf_tEx (z : K⸨X⸩) : Tendsto (fun m : ℕ ↦ kf_Ex ((pp : K⸨X⸩) ^ m * z)) atTop (𝓝 1) :=
  kf_tendx (fun y k hk hy ↦ by
    rw [kf_Ex_tail]; exact kf_v_tailx hk hy (fun n ↦ 2 * n) fun n ↦ (kf_v_eo n).1) z

lemma kf_tOx (z : K⸨X⸩) : Tendsto (fun m : ℕ ↦ kf_Ox ((pp : K⸨X⸩) ^ m * z)) atTop (𝓝 0) :=
  kf_tendx (fun y k hk hy ↦ by
    rw [kf_Ox_tail]; exact kf_v_tailx hk hy (fun n ↦ 2 * n) fun n ↦ (kf_v_eo n).2) z

lemma kf_tCx (z : K⸨X⸩) : Tendsto (fun m : ℕ ↦ kf_Cx ((pp : K⸨X⸩) ^ m * z)) atTop (𝓝 kf_c0) :=
  kf_tendx (fun y k hk hy ↦ by
    rw [kf_Cx_tail]; exact kf_v_tailx hk hy (fun n ↦ 2 * n + 1) fun n ↦ kf_v_negpoch n) z

/-- `D(x) = −1` for every `x`. -/
lemma kf_Dx_eq (x : K⸨X⸩) : kf_Dx x = -1 := by
  have sh : ∀ (F : K⸨X⸩ → K⸨X⸩) (L : K⸨X⸩) (a : K⸨X⸩),
      Tendsto (fun m : ℕ ↦ F ((pp : K⸨X⸩) ^ m * (a * x))) atTop (𝓝 L) →
      Tendsto (fun m : ℕ ↦ F (a * ((pp : K⸨X⸩) ^ m * x))) atTop (𝓝 L) := fun F L a h ↦
    h.congr fun m ↦ by rw [mul_left_comm]
  have tE0 := kf_tEx (K := K) x
  have tO0 := kf_tOx (K := K) x
  have tC0 := kf_tCx (K := K) x
  have tE' : Tendsto (fun m : ℕ ↦ kf_Ex ((pp : K⸨X⸩) ^ m * x / pp)) atTop (𝓝 1) :=
    (kf_tEx (K := K) (x / pp)).congr fun m ↦ by rw [mul_div_assoc]
  have tO' : Tendsto (fun m : ℕ ↦ kf_Ox ((pp : K⸨X⸩) ^ m * x / pp)) atTop (𝓝 0) :=
    (kf_tOx (K := K) (x / pp)).congr fun m ↦ by rw [mul_div_assoc]
  have tE1 := sh _ _ _ (kf_tEx (K := K) (pp * x))
  have tC1 := sh _ _ _ (kf_tCx (K := K) (pp * x))
  have tD := tO'.const_mul (pp : K⸨X⸩)
  have tG := (sh _ _ _ (kf_tOx (K := K) (pp * x))).const_mul (pp : K⸨X⸩)
  have tI := (sh _ _ _ (kf_tCx (K := K) (pp ^ 2 * x))).const_mul (pp : K⸨X⸩)
  have hlim := ((tE0.mul ((tE'.mul tI).sub (tC0.mul tE1))).sub
    (tO0.mul ((tD.mul tI).sub (tC0.mul tG)))).add (tC1.mul ((tD.mul tE1).sub (tE'.mul tG)))
  have hconst : Tendsto (fun m : ℕ ↦ kf_Dx ((pp : K⸨X⸩) ^ m * x)) atTop (𝓝 (kf_Dx x)) := by
    simp only [kf_Dx_pow]; exact tendsto_const_nhds
  have h := tendsto_nhds_unique hconst hlim
  rw [h]
  have hc : ((pp : K⸨X⸩); pp)_1 = 1 - pp := by simp [qPochhammer]
  have hne : (1 : K⸨X⸩) - pp ≠ 0 := by rw [← hc]; exact poch_ne 1
  rw [kf_c0, hc]
  field_simp
  ring

/-- **Theorem 126 (i)** (v131): for all `x`, (e1) `E(x) − O(Qx) − (1 + Qx)·E(Q²x) + O(Q³x) = 0`,
(e2) `Q·O(x) − E(Qx) − Q(1 + Qx)·O(Q²x) + E(Q³x) = 0`,
(e3) `C(x) − C(Qx) − Q(1 + x)·C(Q²x) + Q·C(Q³x) = 0`.

Scope: in `K⸨X⸩`, `Q = X`, over any field `K`, for every `x ∈ K⸨X⸩`; `E`, `O`, `C` as in v131 §2
(`kf_Ex`, `kf_Ox`, `kf_Cx`; `E`, `O` the parts of `A₊` even and odd in `r = Q^{1/2}`, through
`(−r; Q)_n = e_n + r·o_n`). With `K = K₀(x)` and `x` the constant `C x` this is the statement as
formal series in `Q` and `x`.

[formalises: v131 Theorem 126 (i)] -/
theorem theorem126_i_all (x : K⸨X⸩) :
    kf_Ex x - kf_Ox (pp * x) - (1 + pp * x) * kf_Ex (pp ^ 2 * x) + kf_Ox (pp ^ 3 * x) = 0 ∧
      pp * kf_Ox x - kf_Ex (pp * x) - pp * (1 + pp * x) * kf_Ox (pp ^ 2 * x) +
        kf_Ex (pp ^ 3 * x) = 0 ∧
      kf_Cx x - kf_Cx (pp * x) - pp * (1 + x) * kf_Cx (pp ^ 2 * x) +
        pp * kf_Cx (pp ^ 3 * x) = 0 :=
  ⟨kf_e1x x, kf_e2x x, kf_e3x x⟩

/-- **Theorem 126 (ii)** (v131): `D(x) = −1` for all `x`, with
`D(x) = det [E₀, O₀, C₁; Q·O₋₁, E₋₁, C₀; Q·O₁, E₁, Q·C₂]` (subscript `i`: the argument `Qⁱx`).

Scope: as `theorem126_i_all`, for every `x ∈ K⸨X⸩`; `D(x)` is `kf_Dx x` (expanded along the
first row). The proof is the text's: `D(Qx) = D(x)` (`kf_Dx_mul`) and `D(Qᵐx) → −1` as
`m → ∞` in the `X`-adic topology (Step 4).

[formalises: v131 Theorem 126 (ii)] -/
theorem theorem126_ii_all (x : K⸨X⸩) : kf_Dx x = -1 := kf_Dx_eq x

/-- **Theorem 126** (v131): (i) `theorem126_i_all`, (ii) `theorem126_ii_all`, (iii)
`theorem126_iii`.

Scope: as the three parts: in `K⸨X⸩`, `Q = X`, over any field, (i) and (ii) for every
`x ∈ K⸨X⸩`.

[formalises: v131 Theorem 126] -/
theorem theorem126 :
    (∀ x : K⸨X⸩,
      kf_Ex x - kf_Ox (pp * x) - (1 + pp * x) * kf_Ex (pp ^ 2 * x) + kf_Ox (pp ^ 3 * x) = 0 ∧
      pp * kf_Ox x - kf_Ex (pp * x) - pp * (1 + pp * x) * kf_Ox (pp ^ 2 * x) +
        kf_Ex (pp ^ 3 * x) = 0 ∧
      kf_Cx x - kf_Cx (pp * x) - pp * (1 + x) * kf_Cx (pp ^ 2 * x) +
        pp * kf_Cx (pp ^ 3 * x) = 0) ∧
    (∀ x : K⸨X⸩, kf_Dx x = -1) ∧
    ((bp_Z₁ (K := K) = expandL 2 (kf_Z 0 0) + pp * expandL 2 (kf_Z 0 1) ∧
      bp_Z₂ (K := K) = expandL 2 (kf_Z 1 0) + pp * expandL 2 (kf_Z 1 1) ∧
      bp_Z₃ (K := K) = expandL 2 (kf_Z 2 0) + pp * expandL 2 (kf_Z 2 1)) ∧
    (kf_Z (K := K)).det = -1 ∧ (kf_Z (K := K))⁻¹ = -(kf_Z (K := K)).adjugate) :=
  ⟨theorem126_i_all, theorem126_ii_all, theorem126_iii⟩

end MockTheta.K131
