module

public import MockTheta.N25Bailey
public import MockTheta.N25Defs
public import MockTheta.T4244
public import MockTheta.PropN45
import Mathlib.Tactic

/-!
# v245 Lemma P332: `θ₄φ₁₀`, `θ₄ψ₁₀` as Hecke–Rogers double sums

In `K⸨X⸩` (`q = X`, any field `K`), with `θ₄ = (q; q)∞/(−q; q)∞` (`PropN.theta4`),
`φ₁₀ = Σ_{n≥0} q^{n(n+1)/2}/(q; q²)_{n+1}` (`n25_aφ`) and
`ψ₁₀ = Σ_{n≥0} q^{(n+1)(n+2)/2}/(q; q²)_{n+1}` (`n25_aψ`):

  `θ₄φ₁₀ = (Σ_{a,b≥0} − Σ_{a,b<0}) (−1)^{a+b} q^{a²+3ab+b²+a+b}`
  `      = Σ_{x²−5y²=4(5n+1), x>0, |5y|<x} (−1)^{⌊x/5⌋} qⁿ`,
  `θ₄ψ₁₀ = q(Σ_{a,b≥0} − Σ_{a,b<0}) (−1)^{a+b} q^{a²+3ab+b²+2a+2b}`
  `      = Σ_{x²−5y²=4(5n−1), x>0, |5y|<x} (−1)^{⌊x/5⌋} qⁿ`

(`n25_a_lemmaP332`, `n25_a_lemmaP332_tsum`), and for the integer coefficient sequences of
`MockTheta.N25Defs` (`n25_a_conv_phi`, `n25_a_conv_psi`)

  `n25_conv n25_θ4c n25_cφ n = n25_cone5 (5n + 1)`,
  `n25_conv n25_θ4c n25_cψ n = n25_cone5 (5n − 1)`.

Proof. Bailey's lemma with `a = q`, `ρ₁ → ∞`, `ρ₂ = −q` (`V105.transfer` with
`δ_n = q^{n(n+1)/2}(−q; q)_n` and `γ_r` from `T4.t4_gamma_ψ1`) for the two Bailey pairs of
`MockTheta.N25Bailey` gives `θ₄φ₁₀ = Σ_r (−1)^r q^{r²+r}(U_r + q^r U_{r−1})` and
`θ₄ψ₁₀ = Σ_r (−1)^r q^{r²+r}(q^{r+1}U_r + U_{r−1})`, `U_r = Σ_{a+b=r} q^{ab}`
(`n25_a_rsum_phi`, `n25_a_rsum_psi`). Both double sums are sums over two copies of `ℕ × ℕ`
(`n25_a_core`): for Choi's sums by `(a, b)` and `(−1 − a, −1 − b)` (`n25_aiC`), for the norm
cone by `x = 5(a + b) + c₁`, `y = a − b` and `x = 5(a + b) + c₂`, `y = b − a` (`n25_aiN`;
`(c₁, c₂) = (2, 8)` for `φ₁₀`, `(4, 6)` for `ψ₁₀`), which is the substitution `u = a + b`,
`y = a − b`, `x = ±(5u + 2)`, resp. `±(5u + 4)` of the text. The coefficients are read off with
the continuity of the coefficient maps (`n25_a_coeff_hasSum`), and `θ₄`, `φ₁₀`, `ψ₁₀` are the
images of the integer power series `Σ n25_θ4c(n)qⁿ`, `n25_phi10`, `n25_psi10`
(`n25_a_theta4_eq`, `n25_a_phi_bridge`, `n25_a_psi_bridge`).
-/

@[expose] public section

open Finset Filter WithZero Function
open scoped QTheory LaurentSeries

namespace MockTheta.N25

open MockTheta.Theorem31 MockTheta.PropN MockTheta.V104 MockTheta.V105 MockTheta.T2 MockTheta.T4

variable {K : Type*} [Field K]

/-! ## The series `φ₁₀`, `ψ₁₀` in `K⸨X⸩` -/

/-- `φ₁₀(q) = Σ_{n≥0} q^{n(n+1)/2}/(q; q²)_{n+1}`. -/
noncomputable def n25_aφ : K⸨X⸩ :=
  ∑' n : ℕ, (pp : K⸨X⸩) ^ (n + 1).choose 2 / (pp; pp ^ 2)_(n + 1)

/-- `ψ₁₀(q) = Σ_{n≥0} q^{(n+1)(n+2)/2}/(q; q²)_{n+1}`. -/
noncomputable def n25_aψ : K⸨X⸩ :=
  ∑' n : ℕ, (pp : K⸨X⸩) ^ (n + 2).choose 2 / (pp; pp ^ 2)_(n + 1)

/-- `(q; q)_{2n+1} = (q; q²)_{n+1}(q; q)_n(−q; q)_n`. -/
lemma n25_a_poch_odd {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    (q; q)_(2 * n + 1) = (q; q ^ 2)_(n + 1) * (q; q)_n * (-q; q)_n := by
  induction n with
  | zero => simp [qPochhammer_succ']
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, qPochhammer_succ', qPochhammer_succ',
      ih, qPochhammer_succ' (q := q ^ 2) (n := n + 1), qPochhammer_succ' (a := q) (q := q) (n := n),
      qPochhammer_succ' (a := -q) (n := n)]
    ring

lemma n25_a_poch_odd_ne (n : ℕ) : ((pp : K⸨X⸩); pp ^ 2)_(n + 1) ≠ 0 := fun h ↦
  poch_ne (K := K) (2 * n + 1) (by rw [n25_a_poch_odd, h, zero_mul, zero_mul])

lemma n25_a_two_choose (r : ℕ) : (r + 1).choose 2 + (r + 1).choose 2 = r ^ 2 + r := by
  induction r with
  | zero => simp
  | succ r ih => rw [t2_choose_succ (r + 1)]; linarith

/-- The two Bailey pairs of `MockTheta.N25Bailey` at `q = X` in `K⸨X⸩`, relative to `a = q`. -/
theorem n25_a_baileyPairs_pp :
    Bailey.IsBaileyPair pp pp (n25_aαφ (pp : K⸨X⸩)) (n25_aβφ pp) ∧
    Bailey.IsBaileyPair pp pp (n25_aαψ (pp : K⸨X⸩)) (n25_aβψ pp) :=
  n25_a_baileyPairs Lovejoy.gen_pp

/-! ## Valuations -/

lemma n25_a_v_U (r : ℕ) : Valued.v (n25_aU (pp : K⸨X⸩) r) ≤ 1 :=
  Valuation.map_sum_le _ fun k _ ↦ by rw [V104.v_pp_pow, ← exp_zero, exp_le_exp]; omega

lemma n25_a_v_Up (r : ℕ) : Valued.v (n25_aUp (pp : K⸨X⸩) r) ≤ 1 :=
  Valuation.map_sum_le _ fun k _ ↦ by rw [V104.v_pp_pow, ← exp_zero, exp_le_exp]; omega

lemma n25_a_v_α (r : ℕ) (A : K⸨X⸩) (C : ℤ) (hA : Valued.v A ≤ exp C) :
    Valued.v ((-1) ^ r * (pp : K⸨X⸩) ^ (r + 1).choose 2 * A / (1 - pp)) ≤ exp C := by
  rw [map_div₀, v_one_sub_pp, div_one, map_mul, map_mul, map_pow, Valuation.map_neg, map_one,
    one_pow, one_mul, V104.v_pp_pow]
  calc exp (-(((r + 1).choose 2 : ℕ) : ℤ)) * Valued.v A ≤ 1 * exp C := by
        gcongr
        rw [← exp_zero, exp_le_exp]; omega
    _ = exp C := one_mul _

lemma n25_a_v_αφ (r : ℕ) : Valued.v (n25_aαφ (pp : K⸨X⸩) r) ≤ exp 0 := by
  refine n25_a_v_α r _ 0 (Valuation.map_add_le _ ?_ ?_)
  · rw [exp_zero]; exact n25_a_v_U r
  · rw [map_mul, V104.v_pp_pow, exp_zero]
    calc exp (-(r : ℤ)) * Valued.v (n25_aUp (pp : K⸨X⸩) r) ≤ 1 * 1 := by
          gcongr
          · rw [← exp_zero, exp_le_exp]; omega
          · exact n25_a_v_Up r
      _ = 1 := one_mul 1

lemma n25_a_v_αψ (r : ℕ) : Valued.v (n25_aαψ (pp : K⸨X⸩) r) ≤ exp 1 := by
  refine n25_a_v_α r _ 1 (Valuation.map_add_le _ ?_ ?_)
  · rw [map_mul, V104.v_pp_pow]
    calc exp (-(r : ℤ)) * Valued.v (n25_aU (pp : K⸨X⸩) r) ≤ exp 1 * 1 := by
          gcongr
          · rw [exp_le_exp]; omega
          · exact n25_a_v_U r
      _ = exp 1 := mul_one _
  · rw [map_mul, map_inv₀, v_pp, ← exp_neg, neg_neg]
    calc exp 1 * Valued.v (n25_aUp (pp : K⸨X⸩) r) ≤ exp 1 * 1 := by
          gcongr
          exact n25_a_v_Up r
      _ = exp 1 := mul_one _

/-! ## Bailey's lemma: the sums over `r` -/

/-- `θ₄φ₁₀ = Σ_{r≥0} (−1)^r q^{r²+r}(U_r + q^r U_{r−1})`. -/
theorem n25_a_rsum_phi :
    HasSum (fun r : ℕ ↦ (-1) ^ r * (pp : K⸨X⸩) ^ (r ^ 2 + r) * n25_aU pp r +
      (-1) ^ r * (pp : K⸨X⸩) ^ (r ^ 2 + 2 * r) * n25_aUp pp r) (theta4 * n25_aφ (K := K)) := by
  obtain ⟨S, hβ, hα⟩ := transfer (α := n25_aαφ (pp : K⸨X⸩))
    (δ := fun n ↦ (pp : K⸨X⸩) ^ (n + 1).choose 2 * (-pp; pp)_n)
    (u := fun s ↦ 1 / (pp; pp)_s) (w := fun s ↦ (1 - pp) / (pp; pp)_(s + 1))
    (γ := fun r ↦ (pp : K⸨X⸩) ^ (r + 1).choose 2 * (-pp; pp)_∞ * (1 - pp) / (pp; pp)_∞)
    v_inv_poch v_w2 0 0 (fun n ↦ (((n + 1).choose 2 : ℕ) : ℤ))
    n25_a_v_αφ (fun n ↦ t4_v_δψ n n)
    (fun n ↦ by rw [t2_choose_succ]; push_cast; omega) (fun r _ ↦ t4_gamma_ψ1 r)
  simp only [n25_a_pair_phi pp_ne_zero poch_ne] at hβ
  have e1 : n25_aφ (K := K) = S := by
    rw [← hβ.tsum_eq, n25_aφ]
    refine tsum_congr fun n ↦ ?_
    have h1 := n25_a_poch_odd_ne (K := K) n
    have h2 := poch_ne (K := K) n
    have h3 : (-(pp : K⸨X⸩); pp)_n ≠ 0 := fun h ↦
      poch_ne (K := K) (2 * n + 1) (by rw [n25_a_poch_odd, h, mul_zero])
    rw [n25_aβφ, n25_a_poch_odd]
    field_simp
  rw [e1]
  convert hα.mul_left theta4 using 1
  funext r
  have hp1 : (1 : K⸨X⸩) - pp ≠ 0 := by simpa using one_sub_ne (K := K) 1 one_pos
  have hM : (-(pp : K⸨X⸩); pp)_∞ ≠ 0 := by simpa [Mq] using Mq_ne_zero (K := K)
  have e2 : (pp : K⸨X⸩) ^ (r ^ 2 + r) = pp ^ (r + 1).choose 2 * pp ^ (r + 1).choose 2 := by
    rw [← pow_add, n25_a_two_choose]
  have e3 : (pp : K⸨X⸩) ^ (r ^ 2 + 2 * r) =
      pp ^ (r + 1).choose 2 * pp ^ (r + 1).choose 2 * pp ^ r := by
    rw [← pow_add, ← pow_add, n25_a_two_choose]
    congr 1
    ring
  rw [n25_aαφ, theta4, Mq, e2, e3]
  field_simp [pochInf_ne, hM]

/-- `θ₄ψ₁₀ = Σ_{r≥0} (−1)^r q^{r²+r}(q^{r+1}U_r + U_{r−1})`. -/
theorem n25_a_rsum_psi :
    HasSum (fun r : ℕ ↦ (-1) ^ r * (pp : K⸨X⸩) ^ (r ^ 2 + 2 * r + 1) * n25_aU pp r +
      (-1) ^ r * (pp : K⸨X⸩) ^ (r ^ 2 + r) * n25_aUp pp r) (theta4 * n25_aψ (K := K)) := by
  obtain ⟨S, hβ, hα⟩ := transfer (α := n25_aαψ (pp : K⸨X⸩))
    (δ := fun n ↦ (pp : K⸨X⸩) ^ (n + 1).choose 2 * (-pp; pp)_n)
    (u := fun s ↦ 1 / (pp; pp)_s) (w := fun s ↦ (1 - pp) / (pp; pp)_(s + 1))
    (γ := fun r ↦ (pp : K⸨X⸩) ^ (r + 1).choose 2 * (-pp; pp)_∞ * (1 - pp) / (pp; pp)_∞)
    v_inv_poch v_w2 1 0 (fun n ↦ (((n + 1).choose 2 : ℕ) : ℤ))
    n25_a_v_αψ (fun n ↦ t4_v_δψ n n)
    (fun n ↦ by rw [t2_choose_succ]; push_cast; omega) (fun r _ ↦ t4_gamma_ψ1 r)
  simp only [n25_a_pair_psi pp_ne_zero poch_ne] at hβ
  have e1 : n25_aψ (K := K) = pp * S := by
    rw [← hβ.tsum_eq, ← tsum_mul_left, n25_aψ]
    refine tsum_congr fun n ↦ ?_
    have h1 := n25_a_poch_odd_ne (K := K) n
    have h2 := poch_ne (K := K) n
    have h3 : (-(pp : K⸨X⸩); pp)_n ≠ 0 := fun h ↦
      poch_ne (K := K) (2 * n + 1) (by rw [n25_a_poch_odd, h, mul_zero])
    rw [n25_aβψ, n25_a_poch_odd, show n + 2 = n + 1 + 1 from rfl, t2_choose_succ (n + 1), pow_add,
      pow_succ]
    field_simp
  rw [e1]
  convert hα.mul_left (theta4 * pp) using 1
  · funext r
    have hp1 : (1 : K⸨X⸩) - pp ≠ 0 := by simpa using one_sub_ne (K := K) 1 one_pos
    have hM : (-(pp : K⸨X⸩); pp)_∞ ≠ 0 := by simpa [Mq] using Mq_ne_zero (K := K)
    have hp := pp_ne_zero (K := K)
    have e2 : (pp : K⸨X⸩) ^ (r ^ 2 + r) = pp ^ (r + 1).choose 2 * pp ^ (r + 1).choose 2 := by
      rw [← pow_add, n25_a_two_choose]
    have e3 : (pp : K⸨X⸩) ^ (r ^ 2 + 2 * r + 1) =
        pp ^ (r + 1).choose 2 * pp ^ (r + 1).choose 2 * pp ^ r * pp := by
      rw [← pow_add, ← pow_add, ← pow_succ, n25_a_two_choose]
      congr 1
      ring
    rw [n25_aαψ, theta4, Mq, e2, e3]
    field_simp [pochInf_ne, hM]
  · ring

/-! ## Sums over the quadrant `a, b ≥ 0` -/

/-- `Σ_{a,b≥0} w(a + b) q^{ab} = Σ_{r≥0} w(r) U_r`. -/
lemma n25_a_cone_nat (w : ℕ → K⸨X⸩) (hw : ∀ r, Valued.v (w r) ≤ exp (-(r : ℤ))) :
    ∃ S, HasSum (fun x : ℕ × ℕ ↦ w (x.1 + x.2) * (pp : K⸨X⸩) ^ (x.1 * x.2)) S ∧
      HasSum (fun r ↦ w r * n25_aU (pp : K⸨X⸩) r) S := by
  set G : ℕ × ℕ → K⸨X⸩ := fun x ↦ w (x.1 + x.2) * (pp : K⸨X⸩) ^ (x.1 * x.2) with hG
  have hGs : Summable G := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
    have hfin : {x : ℕ × ℕ | ((x.1 + x.2 : ℕ) : ℤ) < D}.Finite := by
      refine ((Set.finite_Iio D.toNat).prod (Set.finite_Iio D.toNat)).subset fun x hx ↦ ?_
      have hx' : ((x.1 + x.2 : ℕ) : ℤ) < D := hx
      simp only [Set.mem_prod, Set.mem_Iio]
      omega
    filter_upwards [hfin.eventually_cofinite_notMem] with x hx
    have hx' : D ≤ ((x.1 + x.2 : ℕ) : ℤ) := not_lt.1 hx
    simp only [hG, map_mul, V104.v_pp_pow]
    calc Valued.v (w (x.1 + x.2)) * exp (-((x.1 * x.2 : ℕ) : ℤ))
        ≤ exp (-((x.1 + x.2 : ℕ) : ℤ)) * 1 := by
          gcongr
          · exact hw _
          · rw [← exp_zero, exp_le_exp]; omega
      _ ≤ exp (-D) := by rw [mul_one, exp_le_exp]; omega
  refine ⟨_, hGs.hasSum, ?_⟩
  have hsig :=
    ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr hGs.hasSum).sigma
    fun m ↦ (hasSum_fintype _).congr_fun fun _ ↦ rfl
  convert hsig using 1
  funext N
  refine Eq.trans ?_ (Finset.sum_coe_sort (antidiagonal N) G).symm
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ G (i, j)), n25_aU, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi
  simp only [hG]
  rw [show i + (N - i) = N by omega]

/-- The two quadrants together: a family `g` that is `w₊(a + b)q^{ab}` on the image of the first
copy of `ℕ × ℕ`, `w₋(a + b)q^{ab}` on the image of the second and `0` elsewhere has the sum
`Σ_r (w₊(r)U_r + v(r)U_{r−1})`, `v(r + 1) = w₋(r)`. -/
lemma n25_a_core {ι : Type*} (g : ι → K⸨X⸩) (i : (ℕ × ℕ) ⊕ (ℕ × ℕ) → ι)
    (hi : Function.Injective i) (hz : ∀ x, x ∉ Set.range i → g x = 0) (wp wm v : ℕ → K⸨X⸩)
    (hp : ∀ r, Valued.v (wp r) ≤ exp (-(r : ℤ))) (hm : ∀ r, Valued.v (wm r) ≤ exp (-(r : ℤ)))
    (hv : ∀ r, v (r + 1) = wm r)
    (gp : ∀ a b, g (i (Sum.inl (a, b))) = wp (a + b) * (pp : K⸨X⸩) ^ (a * b))
    (gm : ∀ a b, g (i (Sum.inr (a, b))) = wm (a + b) * (pp : K⸨X⸩) ^ (a * b)) {L : K⸨X⸩}
    (h : HasSum (fun r ↦ wp r * n25_aU (pp : K⸨X⸩) r + v r * n25_aUp (pp : K⸨X⸩) r) L) :
    HasSum g L := by
  obtain ⟨Sp, hp1, hp2⟩ := n25_a_cone_nat wp hp
  obtain ⟨Sm, hm1, hm2⟩ := n25_a_cone_nat wm hm
  have hm3 : HasSum (fun r ↦ v r * n25_aUp (pp : K⸨X⸩) r) Sm := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [range_one, sum_singleton, n25_aUp_zero, mul_zero, sub_zero, hv, n25_aUp_succ]
    exact hm2
  have hL : L = Sp + Sm := h.unique (hp2.add hm3)
  rw [hL, ← hi.hasSum_iff hz]
  refine HasSum.sum ?_ ?_
  · convert hp1 using 1
    funext x
    exact gp x.1 x.2
  · convert hm1 using 1
    funext x
    exact gm x.1 x.2

lemma n25_a_v_w (r e : ℕ) (h : r ≤ e) :
    Valued.v ((-1) ^ r * (pp : K⸨X⸩) ^ e) ≤ exp (-(r : ℤ)) := by
  rw [map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul, V104.v_pp_pow, exp_le_exp]
  omega

lemma n25_a_v_w_neg (r e : ℕ) (h : r ≤ e) :
    Valued.v (-((-1) ^ r * (pp : K⸨X⸩) ^ e)) ≤ exp (-(r : ℤ)) := by
  rw [Valuation.map_neg]; exact n25_a_v_w r e h

/-! ## Choi's double sums -/

/-- The exponent `a² + 3ab + b² + c(a + b)`. -/
def n25_aE (c : ℤ) (x : ℤ × ℤ) : ℤ := x.1 ^ 2 + 3 * x.1 * x.2 + x.2 ^ 2 + c * (x.1 + x.2)

/-- The term of `(Σ_{a,b≥0} − Σ_{a,b<0}) (−1)^{a+b} q^{a²+3ab+b²+c(a+b)}`: `0` unless `a, b ≥ 0`
or `a, b < 0`. -/
noncomputable def n25_aC (c : ℤ) (x : ℤ × ℤ) : K⸨X⸩ :=
  if 0 ≤ x.1 ∧ 0 ≤ x.2 then (-1) ^ (x.1 + x.2) * (pp : K⸨X⸩) ^ n25_aE c x
  else if x.1 < 0 ∧ x.2 < 0 then -((-1) ^ (x.1 + x.2) * (pp : K⸨X⸩) ^ n25_aE c x) else 0

/-- The two quadrants `a, b ≥ 0` and `a, b < 0` (the second as `(−1 − a, −1 − b)`). -/
def n25_aiC : (ℕ × ℕ) ⊕ (ℕ × ℕ) → ℤ × ℤ
  | Sum.inl (a, b) => (a, b)
  | Sum.inr (a, b) => (-1 - a, -1 - b)

lemma n25_aiC_inj : Function.Injective n25_aiC := by
  rintro (⟨a, b⟩ | ⟨a, b⟩) (⟨a', b'⟩ | ⟨a', b'⟩) h <;>
    simp only [n25_aiC, Prod.mk.injEq] at h <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] <;> omega

lemma n25_aC_zero (c : ℤ) (x : ℤ × ℤ) (h : x ∉ Set.range n25_aiC) : n25_aC (K := K) c x = 0 := by
  have h1 : ¬ (0 ≤ x.1 ∧ 0 ≤ x.2) := fun ⟨h1, h2⟩ ↦
    h ⟨Sum.inl (x.1.toNat, x.2.toNat), Prod.ext (Int.toNat_of_nonneg h1) (Int.toNat_of_nonneg h2)⟩
  have h2 : ¬ (x.1 < 0 ∧ x.2 < 0) := fun ⟨h1, h2⟩ ↦
    h ⟨Sum.inr ((-1 - x.1).toNat, (-1 - x.2).toNat), Prod.ext
      (show -1 - (((-1 - x.1).toNat : ℕ) : ℤ) = x.1 by omega)
      (show -1 - (((-1 - x.2).toNat : ℕ) : ℤ) = x.2 by omega)⟩
  rw [n25_aC, ite_eq_right h1, ite_eq_right h2]

lemma n25_aC_inl (c a b : ℕ) : n25_aC (K := K) c (n25_aiC (Sum.inl (a, b))) =
    (-1) ^ (a + b) * (pp : K⸨X⸩) ^ ((a + b) ^ 2 + c * (a + b)) * pp ^ (a * b) := by
  have h : (0 : ℤ) ≤ (a : ℤ) ∧ (0 : ℤ) ≤ (b : ℤ) := ⟨by positivity, by positivity⟩
  have e : n25_aE c ((a : ℤ), (b : ℤ)) = (((a + b) ^ 2 + c * (a + b) + a * b : ℕ) : ℤ) := by
    simp only [n25_aE]; push_cast; ring
  rw [n25_aiC, n25_aC, ite_eq_left h, e, zpow_natCast, ← Nat.cast_add, zpow_natCast]
  ring

lemma n25_aC_inr (c d e : ℕ) (hd : c + d = 5) (he : 2 * c + e = 5) (a b : ℕ) :
    n25_aC (K := K) c (n25_aiC (Sum.inr (a, b))) =
    -((-1) ^ (a + b) * (pp : K⸨X⸩) ^ ((a + b) ^ 2 + d * (a + b) + e)) * pp ^ (a * b) := by
  have h1 : ¬ ((0 : ℤ) ≤ -1 - (a : ℤ) ∧ (0 : ℤ) ≤ -1 - (b : ℤ)) := by omega
  have h2 : -1 - (a : ℤ) < 0 ∧ -1 - (b : ℤ) < 0 := by omega
  have hc : (c : ℤ) = 5 - d := by omega
  have he' : (e : ℤ) = 2 * d - 5 := by omega
  have e1 : n25_aE c (-1 - (a : ℤ), -1 - (b : ℤ)) =
      (((a + b) ^ 2 + d * (a + b) + e + a * b : ℕ) : ℤ) := by
    simp only [n25_aE]; push_cast; rw [hc, he']; ring
  have e2 : (-1 : K⸨X⸩) ^ (-1 - (a : ℤ) + (-1 - (b : ℤ))) = (-1) ^ (a + b) := by
    rw [show -1 - (a : ℤ) + (-1 - (b : ℤ)) = -((a + b + 2 : ℕ) : ℤ) by push_cast; ring,
      n25_a_neg_one_zpow_neg, zpow_natCast, pow_add, neg_one_sq, mul_one]
  rw [n25_aiC, n25_aC, ite_eq_right h1, ite_eq_left h2, e1, e2, zpow_natCast, pow_add]
  ring

/-- `θ₄φ₁₀ = (Σ_{a,b≥0} − Σ_{a,b<0}) (−1)^{a+b} q^{a²+3ab+b²+a+b}`. -/
theorem n25_a_choi_phi : HasSum (n25_aC (K := K) 1) (theta4 * n25_aφ) := by
  refine n25_a_core _ n25_aiC n25_aiC_inj (n25_aC_zero 1)
    (fun r ↦ (-1) ^ r * (pp : K⸨X⸩) ^ (r ^ 2 + r))
    (fun r ↦ -((-1) ^ r * (pp : K⸨X⸩) ^ (r ^ 2 + 4 * r + 3)))
    (fun r ↦ (-1) ^ r * (pp : K⸨X⸩) ^ (r ^ 2 + 2 * r))
    (fun r ↦ n25_a_v_w r _ (by nlinarith)) (fun r ↦ n25_a_v_w_neg r _ (by nlinarith))
    (fun r ↦ ?_) (fun a b ↦ ?_) (fun a b ↦ ?_) n25_a_rsum_phi
  · rw [pow_succ, show (r + 1) ^ 2 + 2 * (r + 1) = r ^ 2 + 4 * r + 3 by ring]; ring
  · have h := n25_aC_inl (K := K) 1 a b
    rwa [Nat.cast_one, one_mul] at h
  · have h := n25_aC_inr (K := K) 1 4 3 rfl rfl a b
    rwa [Nat.cast_one] at h

/-- `θ₄ψ₁₀ = q(Σ_{a,b≥0} − Σ_{a,b<0}) (−1)^{a+b} q^{a²+3ab+b²+2a+2b}`. -/
theorem n25_a_choi_psi :
    HasSum (fun x ↦ (pp : K⸨X⸩) * n25_aC (K := K) 2 x) (theta4 * n25_aψ) := by
  refine n25_a_core _ n25_aiC n25_aiC_inj (fun x hx ↦ by rw [n25_aC_zero 2 x hx, mul_zero])
    (fun r ↦ (-1) ^ r * (pp : K⸨X⸩) ^ (r ^ 2 + 2 * r + 1))
    (fun r ↦ -((-1) ^ r * (pp : K⸨X⸩) ^ (r ^ 2 + 3 * r + 2)))
    (fun r ↦ (-1) ^ r * (pp : K⸨X⸩) ^ (r ^ 2 + r))
    (fun r ↦ n25_a_v_w r _ (by nlinarith)) (fun r ↦ n25_a_v_w_neg r _ (by nlinarith))
    (fun r ↦ ?_) (fun a b ↦ ?_) (fun a b ↦ ?_) n25_a_rsum_psi
  · rw [pow_succ, show (r + 1) ^ 2 + (r + 1) = r ^ 2 + 3 * r + 2 by ring]; ring
  · have h := n25_aC_inl (K := K) 2 a b
    rw [Nat.cast_ofNat] at h
    rw [h]; ring
  · have h := n25_aC_inr (K := K) 2 3 1 rfl rfl a b
    rw [Nat.cast_ofNat] at h
    rw [h]; ring

/-! ## The norm-cone form -/

/-- The cone `x > 0`, `|5y| < x` on the classes `x² − 5y² ≡ 4m (mod 20)`, i.e.
`x² − 5y² = 4(5n + m)` for some `n`. -/
abbrev n25_aCone (m : ℤ) (p : ℤ × ℤ) : Prop :=
  0 < p.1 ∧ |5 * p.2| < p.1 ∧ (p.1 ^ 2 - 5 * p.2 ^ 2 - 4 * m) % 20 = 0

/-- The exponent `n = (x² − 5y² − 4m)/20`, i.e. `x² − 5y² = 4(5n + m)`. -/
def n25_aNe (m : ℤ) (p : ℤ × ℤ) : ℤ := (p.1 ^ 2 - 5 * p.2 ^ 2 - 4 * m) / 20

/-- The term `(−1)^{⌊x/5⌋} qⁿ` of the norm-cone sum over `x² − 5y² = 4(5n + m)`, `x > 0`,
`|5y| < x` (`0` off the cone). -/
noncomputable def n25_aN (m : ℤ) (p : ℤ × ℤ) : K⸨X⸩ :=
  if n25_aCone m p then (-1) ^ (p.1 / 5) * (pp : K⸨X⸩) ^ n25_aNe m p else 0

/-- The substitution `x = 5(a + b) + c₁`, `y = a − b` on the first quadrant and
`x = 5(a + b) + c₂`, `y = b − a` on the second. -/
def n25_aiN (c₁ c₂ : ℤ) : (ℕ × ℕ) ⊕ (ℕ × ℕ) → ℤ × ℤ
  | Sum.inl (a, b) => (5 * ((a : ℤ) + b) + c₁, (a : ℤ) - b)
  | Sum.inr (a, b) => (5 * ((a : ℤ) + b) + c₂, (b : ℤ) - a)

lemma n25_aiN_inj {c₁ c₂ : ℤ} (hc : (c₁ - c₂) % 5 ≠ 0) : Function.Injective (n25_aiN c₁ c₂) := by
  rintro (⟨a, b⟩ | ⟨a, b⟩) (⟨a', b'⟩ | ⟨a', b'⟩) h <;>
    simp only [n25_aiN, Prod.mk.injEq] at h <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] <;> omega

lemma n25_aN_val (m x y s e : ℤ) (hx : 0 < x) (hy : |5 * y| < x) (hs : x / 5 = s)
    (he : x ^ 2 - 5 * y ^ 2 - 4 * m = 20 * e) :
    n25_aN (K := K) m (x, y) = (-1) ^ s * (pp : K⸨X⸩) ^ e := by
  have hc : n25_aCone m (x, y) := ⟨hx, hy, by
    change (x ^ 2 - 5 * y ^ 2 - 4 * m) % 20 = 0
    rw [he]; exact Int.mul_emod_right 20 e⟩
  rw [n25_aN, ite_eq_left hc]
  change (-1) ^ (x / 5) * (pp : K⸨X⸩) ^ ((x ^ 2 - 5 * y ^ 2 - 4 * m) / 20) = _
  rw [he, Int.mul_ediv_cancel_left _ (by norm_num), hs]

/-- The classes modulo `20`: `x ≡ y (mod 2)` and `x ≡ ±2`, resp. `±1 (mod 5)`. -/
lemma n25_a_mod (m x y : ℤ) (hm : m = 1 ∨ m = -1) (h : (x ^ 2 - 5 * y ^ 2 - 4 * m) % 20 = 0) :
    (x - y) % 2 = 0 ∧ ((m = 1 ∧ (x % 5 = 2 ∨ x % 5 = 3)) ∨ (m = -1 ∧ (x % 5 = 4 ∨ x % 5 = 1))) := by
  obtain ⟨X, ρ, rfl, h1, h2⟩ : ∃ X ρ : ℤ, x = 10 * X + ρ ∧ 0 ≤ ρ ∧ ρ < 10 :=
    ⟨x / 10, x % 10, by omega, by omega, by omega⟩
  obtain ⟨Y, τ, rfl, h3, h4⟩ : ∃ Y τ : ℤ, y = 2 * Y + τ ∧ 0 ≤ τ ∧ τ < 2 :=
    ⟨y / 2, y % 2, by omega, by omega, by omega⟩
  have e : (10 * X + ρ) ^ 2 - 5 * (2 * Y + τ) ^ 2 - 4 * m =
      20 * (5 * X ^ 2 + X * ρ - Y ^ 2 - Y * τ) + (ρ ^ 2 - 5 * τ ^ 2 - 4 * m) := by ring
  rw [e] at h
  generalize 5 * X ^ 2 + X * ρ - Y ^ 2 - Y * τ = k at h
  interval_cases ρ <;> interval_cases τ <;> rcases hm with rfl | rfl <;> omega

lemma n25_aN_zero {m c₁ c₂ : ℤ} (hc : (m = 1 ∧ c₁ = 2 ∧ c₂ = 8) ∨ (m = -1 ∧ c₁ = 4 ∧ c₂ = 6))
    (p : ℤ × ℤ) (h : p ∉ Set.range (n25_aiN c₁ c₂)) : n25_aN (K := K) m p = 0 := by
  obtain ⟨x, y⟩ := p
  rw [n25_aN, ite_eq_right]
  rintro ⟨hx, hy, h20⟩
  change 0 < x at hx
  change |5 * y| < x at hy
  change (x ^ 2 - 5 * y ^ 2 - 4 * m) % 20 = 0 at h20
  obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
  have hm : m = 1 ∨ m = -1 := by omega
  obtain ⟨hpar, h5⟩ := n25_a_mod m x y hm h20
  have inl : ∀ c : ℤ, x % 5 = c → c₁ = c → (x, y) ∈ Set.range (n25_aiN c₁ c₂) := fun c h1 h2 ↦
    ⟨Sum.inl (((x / 5 + y) / 2).toNat, ((x / 5 - y) / 2).toNat), Prod.ext
      (show 5 * ((((x / 5 + y) / 2).toNat : ℤ) + (((x / 5 - y) / 2).toNat : ℤ)) + c₁ = x by omega)
      (show (((x / 5 + y) / 2).toNat : ℤ) - (((x / 5 - y) / 2).toNat : ℤ) = y by omega)⟩
  have inr : ∀ c : ℤ, x % 5 = c → c₂ = c + 5 → 5 ≤ x → (x, y) ∈ Set.range (n25_aiN c₁ c₂) :=
    fun c h1 h2 h3 ↦
    ⟨Sum.inr (((x / 5 - 1 - y) / 2).toNat, ((x / 5 - 1 + y) / 2).toNat), Prod.ext
      (show 5 * ((((x / 5 - 1 - y) / 2).toNat : ℤ) + (((x / 5 - 1 + y) / 2).toNat : ℤ)) + c₂ = x
        by omega)
      (show (((x / 5 - 1 + y) / 2).toNat : ℤ) - (((x / 5 - 1 - y) / 2).toNat : ℤ) = y by omega)⟩
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rcases h5 with ⟨-, h5 | h5⟩ | ⟨h5, -⟩
    · exact h (inl 2 h5 rfl)
    · rcases lt_or_ge x 5 with h6 | h6
      · obtain rfl : x = 3 := by omega
        obtain rfl : y = 0 := by omega
        norm_num at h20
      · exact h (inr 3 h5 rfl h6)
    · norm_num at h5
  · rcases h5 with ⟨h5, -⟩ | ⟨-, h5 | h5⟩
    · norm_num at h5
    · exact h (inl 4 h5 rfl)
    · rcases lt_or_ge x 5 with h6 | h6
      · obtain rfl : x = 1 := by omega
        obtain rfl : y = 0 := by omega
        norm_num at h20
      · exact h (inr 1 h5 rfl h6)

/-- `θ₄φ₁₀ = Σ_{x² − 5y² = 4(5n+1), x > 0, |5y| < x} (−1)^{⌊x/5⌋} qⁿ`. -/
theorem n25_a_norm_phi : HasSum (n25_aN (K := K) 1) (theta4 * n25_aφ) := by
  refine n25_a_core _ (n25_aiN 2 8) (n25_aiN_inj (by norm_num))
    (n25_aN_zero (Or.inl ⟨rfl, rfl, rfl⟩))
    (fun r ↦ (-1) ^ r * (pp : K⸨X⸩) ^ (r ^ 2 + r))
    (fun r ↦ -((-1) ^ r * (pp : K⸨X⸩) ^ (r ^ 2 + 4 * r + 3)))
    (fun r ↦ (-1) ^ r * (pp : K⸨X⸩) ^ (r ^ 2 + 2 * r))
    (fun r ↦ n25_a_v_w r _ (by nlinarith)) (fun r ↦ n25_a_v_w_neg r _ (by nlinarith))
    (fun r ↦ ?_) (fun a b ↦ ?_) (fun a b ↦ ?_) n25_a_rsum_phi
  · rw [pow_succ, show (r + 1) ^ 2 + 2 * (r + 1) = r ^ 2 + 4 * r + 3 by ring]; ring
  · rw [n25_aiN, n25_aN_val 1 _ _ ((a + b : ℕ) : ℤ) (((a + b) ^ 2 + (a + b) + a * b : ℕ) : ℤ)
      (by positivity) (abs_lt.2 ⟨by omega, by omega⟩) (by push_cast; omega) (by push_cast; ring),
      zpow_natCast, zpow_natCast]
    ring
  · rw [n25_aiN, n25_aN_val 1 _ _ ((a + b + 1 : ℕ) : ℤ)
      (((a + b) ^ 2 + 4 * (a + b) + 3 + a * b : ℕ) : ℤ)
      (by positivity) (abs_lt.2 ⟨by omega, by omega⟩) (by push_cast; omega) (by push_cast; ring),
      zpow_natCast, zpow_natCast]
    ring

/-- `θ₄ψ₁₀ = Σ_{x² − 5y² = 4(5n−1), x > 0, |5y| < x} (−1)^{⌊x/5⌋} qⁿ`. -/
theorem n25_a_norm_psi : HasSum (n25_aN (K := K) (-1)) (theta4 * n25_aψ) := by
  refine n25_a_core _ (n25_aiN 4 6) (n25_aiN_inj (by norm_num))
    (n25_aN_zero (Or.inr ⟨rfl, rfl, rfl⟩))
    (fun r ↦ (-1) ^ r * (pp : K⸨X⸩) ^ (r ^ 2 + 2 * r + 1))
    (fun r ↦ -((-1) ^ r * (pp : K⸨X⸩) ^ (r ^ 2 + 3 * r + 2)))
    (fun r ↦ (-1) ^ r * (pp : K⸨X⸩) ^ (r ^ 2 + r))
    (fun r ↦ n25_a_v_w r _ (by nlinarith)) (fun r ↦ n25_a_v_w_neg r _ (by nlinarith))
    (fun r ↦ ?_) (fun a b ↦ ?_) (fun a b ↦ ?_) n25_a_rsum_psi
  · rw [pow_succ, show (r + 1) ^ 2 + (r + 1) = r ^ 2 + 3 * r + 2 by ring]; ring
  · rw [n25_aiN, n25_aN_val (-1) _ _ ((a + b : ℕ) : ℤ)
      (((a + b) ^ 2 + 2 * (a + b) + 1 + a * b : ℕ) : ℤ)
      (by positivity) (abs_lt.2 ⟨by omega, by omega⟩) (by push_cast; omega) (by push_cast; ring),
      zpow_natCast, zpow_natCast]
    ring
  · rw [n25_aiN, n25_aN_val (-1) _ _ ((a + b + 1 : ℕ) : ℤ)
      (((a + b) ^ 2 + 3 * (a + b) + 2 + a * b : ℕ) : ℤ)
      (by positivity) (abs_lt.2 ⟨by omega, by omega⟩) (by push_cast; omega) (by push_cast; ring),
      zpow_natCast, zpow_natCast]
    ring

/-! ## Coefficients -/

/-- The coefficient of `X^d` of an `X`-adic sum whose terms have coefficient `0` there off a
finite set. -/
lemma n25_a_coeff_hasSum {ι : Type*} {g : ι → K⸨X⸩} {L : K⸨X⸩} (h : HasSum g L) (d : ℤ)
    (s : Finset ι) (hs : ∀ i ∉ s, (g i).coeff d = 0) : L.coeff d = ∑ i ∈ s, (g i).coeff d := by
  let _ : UniformSpace K := ⊥
  have : DiscreteTopology K := ⟨rfl⟩
  have h1 : HasSum (fun i ↦ (g i).coeff d) (L.coeff d) :=
    h.map (HahnSeries.coeff.addMonoidHom d) (LaurentSeries.uniformContinuous_coeff d).continuous
  exact h1.unique (hasSum_sum_of_ne_finset_zero hs)

lemma n25_a_coeff_term (z e d : ℤ) :
    ((-1 : K⸨X⸩) ^ z * (pp : K⸨X⸩) ^ e).coeff d = if e = d then (-1 : K) ^ z else 0 := by
  have h : (-1 : K⸨X⸩) ^ z = HahnSeries.C ((-1 : K) ^ z) := by
    rw [map_zpow₀, map_neg, map_one]
  rw [h, pp, ← RatFunc.single_zpow, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add,
    mul_one, HahnSeries.coeff_single]
  simp only [eq_comm]

lemma n25_a_cone_iff (m : ℤ) (n M : ℕ) (hM : (M : ℤ) = 5 * n + m) (p : ℤ × ℤ) :
    p ∈ n25_coneSet M ↔ n25_aCone m p ∧ n25_aNe m p = n := by
  obtain ⟨x, y⟩ := p
  simp only [n25_coneSet, mem_filter, mem_product, mem_Icc, n25_aCone, n25_aNe]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩
    have e : x ^ 2 - 5 * y ^ 2 - 4 * m = 20 * n := by rw [h5, hM]; ring
    exact ⟨⟨by omega, h6, by rw [e]; exact Int.mul_emod_right _ _⟩, by
      rw [e]; exact Int.mul_ediv_cancel_left _ (by norm_num)⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    have e : x ^ 2 - 5 * y ^ 2 = 4 * M := by omega
    obtain ⟨h5, h6⟩ := abs_lt.1 h2
    have h7 : x ^ 2 < 5 * M := by
      nlinarith [mul_pos (sub_pos.2 h6) (by linarith : 0 < x + 5 * y)]
    have h8 : x ≤ 5 * M := by nlinarith
    exact ⟨⟨⟨by omega, h8⟩, by omega, by omega⟩, e, h2⟩

/-- The coefficient of `qⁿ` of the norm-cone sum is `n25_cone5 (5n + m)`. -/
lemma n25_a_coeff_norm (m : ℤ) (n M : ℕ) (hM : (M : ℤ) = 5 * n + m) {L : K⸨X⸩}
    (h : HasSum (n25_aN (K := K) m) L) : L.coeff n = ((n25_cone5 M : ℤ) : K) := by
  rw [n25_a_coeff_hasSum h n (n25_coneSet M) fun p hp ↦ ?_, n25_cone5, Int.cast_sum]
  · refine sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hc, he⟩ := (n25_a_cone_iff m n M hM p).1 hp
    rw [n25_aN, ite_eq_left hc, n25_a_coeff_term, ite_eq_left he, Int.cast_pow, Int.cast_neg,
      Int.cast_one, ← zpow_natCast, Int.natAbs_of_nonneg (Int.ediv_nonneg hc.1.le (by norm_num))]
  · rw [n25_aN]
    split_ifs with hc
    · rw [n25_a_coeff_term,
        ite_eq_right fun he ↦ hp ((n25_a_cone_iff m n M hM p).2 ⟨hc, he⟩)]
    · exact HahnSeries.coeff_zero

lemma n25_a_coeff_norm_zero {L : K⸨X⸩} (h : HasSum (n25_aN (K := K) (-1)) L) :
    L.coeff ((0 : ℕ) : ℤ) = 0 := by
  rw [n25_a_coeff_hasSum h _ ∅ fun p _ ↦ ?_, sum_empty]
  rw [n25_aN]
  split_ifs with hc
  · rw [n25_a_coeff_term, ite_eq_right]
    intro he
    obtain ⟨h1, h2, h3⟩ := hc
    obtain ⟨h5, h6⟩ := abs_lt.1 h2
    have e : p.1 ^ 2 - 5 * p.2 ^ 2 - 4 * (-1) = 0 := by
      rw [n25_aNe] at he
      omega
    nlinarith [mul_pos (sub_pos.2 h6) (by linarith : 0 < p.1 + 5 * p.2), sq_nonneg p.2]
  · exact HahnSeries.coeff_zero

/-! ## The integer power series -/

open scoped PowerSeries

/-- The embedding `ℤ⟦X⟧ → K⸨X⸩`. -/
noncomputable def n25_aι : ℤ⟦X⟧ →+* K⸨X⸩ :=
  (HahnSeries.ofPowerSeries ℤ K).comp (PowerSeries.map (Int.castRingHom K))

lemma n25_aι_coeff (P : ℤ⟦X⟧) (n : ℕ) :
    (n25_aι (K := K) P).coeff n = ((PowerSeries.coeff n P : ℤ) : K) := by
  have h := PowerSeries.coeff_coe (R := K) (PowerSeries.map (Int.castRingHom K) P) (n : ℤ)
  rw [n25_aι, RingHom.comp_apply]
  refine h.trans ?_
  rw [ite_eq_right (by omega), Int.natAbs_natCast, PowerSeries.coeff_map]
  rfl

lemma n25_aι_coeff_neg (P : ℤ⟦X⟧) {d : ℤ} (hd : d < 0) : (n25_aι (K := K) P).coeff d = 0 := by
  have h := PowerSeries.coeff_coe (R := K) (PowerSeries.map (Int.castRingHom K) P) d
  rw [n25_aι, RingHom.comp_apply]
  exact h.trans (ite_eq_left hd)

lemma n25_aι_X : n25_aι (K := K) PowerSeries.X = pp := by
  rw [n25_aι, RingHom.comp_apply, PowerSeries.map_X, pp]
  exact HahnSeries.ofPowerSeries_X

lemma n25_a_geom_mul (k : ℕ) (hk : 0 < k) :
    n25_geom k * (1 - (PowerSeries.X : ℤ⟦X⟧) ^ k) = 1 := by
  ext j
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', n25_geom, PowerSeries.coeff_mk,
    PowerSeries.coeff_one]
  by_cases hkj : k ≤ j
  · have h1 : k ∣ j ↔ k ∣ j - k := by
      conv_lhs => rw [← Nat.sub_add_cancel hkj]
      exact Nat.dvd_add_self_right
    rw [ite_eq_left hkj, PowerSeries.coeff_mk, ite_eq_right (by omega : ¬ j = 0)]
    by_cases h2 : k ∣ j
    · rw [ite_eq_left h2, ite_eq_left (h1.1 h2), sub_self]
    · rw [ite_eq_right h2, ite_eq_right (fun h ↦ h2 (h1.2 h)), sub_self]
  · rw [ite_eq_right hkj, sub_zero]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · rw [ite_eq_right (fun h ↦ hkj (Nat.le_of_dvd hj h)), ite_eq_right (by omega : ¬ j = 0)]

lemma n25_aι_invOdd (n : ℕ) :
    n25_aι (K := K) (n25_invOdd n) * ((pp : K⸨X⸩); pp ^ 2)_(n + 1) = 1 := by
  rw [n25_invOdd, map_prod, qPochhammer, ← prod_mul_distrib]
  refine prod_eq_one fun i _ ↦ ?_
  have h := congrArg (n25_aι (K := K)) (n25_a_geom_mul (2 * i + 1) (by omega))
  rw [map_mul, map_sub, map_one, map_pow, n25_aι_X] at h
  rw [← pow_mul, mul_comm (pp : K⸨X⸩), ← pow_succ]
  exact h

lemma n25_a_summable_nat (f : ℕ → K⸨X⸩) (h : ∀ n, Valued.v (f n) ≤ exp (-(n : ℤ))) :
    Summable f := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  refine QSeries.Identities.tendsto_zero_of_valuation_le fun D ↦ ?_
  filter_upwards [eventually_ge_atTop D.toNat] with n hn
  refine (h n).trans ?_
  rw [exp_le_exp]
  omega

/-- A series `Σ_n q^{e(n)}/(q; q²)_{n+1}` with `e(n) ≥ n` is the image of the integer power
series with the coefficients `Σ_{n≤m} [q^m] q^{e(n)}/(q; q²)_{n+1}`. -/
lemma n25_a_bridge (e : ℕ → ℕ) (he : ∀ n, n ≤ e n) (P : ℤ⟦X⟧)
    (hP : ∀ m, PowerSeries.coeff m P = ∑ n ∈ range (m + 1),
      PowerSeries.coeff m ((PowerSeries.X : ℤ⟦X⟧) ^ e n * n25_invOdd n)) :
    HasSum (fun n ↦ (pp : K⸨X⸩) ^ e n / (pp; pp ^ 2)_(n + 1)) (n25_aι P) := by
  have hterm : ∀ n, (pp : K⸨X⸩) ^ e n / (pp; pp ^ 2)_(n + 1) =
      n25_aι (PowerSeries.X ^ e n * n25_invOdd n) := fun n ↦ by
    rw [map_mul, map_pow, n25_aι_X, div_eq_iff (n25_a_poch_odd_ne n), mul_assoc, n25_aι_invOdd,
      mul_one]
  have hs : Summable (fun n ↦ (pp : K⸨X⸩) ^ e n / (pp; pp ^ 2)_(n + 1)) :=
    n25_a_summable_nat _ fun n ↦ by
      rw [map_div₀, V104.v_pp_pow, QSeries.Identities.valuation_qPochhammer v_pp_lt_one
        (by rw [V104.v_pp_pow, ← exp_zero, exp_le_exp]; omega), div_one, exp_le_exp]
      have := he n
      omega
  have h := hs.hasSum
  convert h using 1
  ext d
  rcases lt_or_ge d 0 with hd | hd
  · rw [n25_aι_coeff_neg _ hd, n25_a_coeff_hasSum h d ∅ fun n _ ↦ by
      rw [hterm, n25_aι_coeff_neg _ hd], sum_empty]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hd
    rw [n25_aι_coeff, hP, n25_a_coeff_hasSum h m (range (m + 1)) fun n hn ↦ ?_, Int.cast_sum]
    · exact sum_congr rfl fun n _ ↦ by rw [hterm, n25_aι_coeff]
    · have := he n
      rw [hterm, n25_aι_coeff, PowerSeries.coeff_X_pow_mul',
        ite_eq_right (by rw [mem_range] at hn; omega), Int.cast_zero]

/-- `φ₁₀ ∈ K⸨X⸩` is the image of `n25_phi10 ∈ ℤ⟦X⟧`. -/
theorem n25_a_phi_bridge : (n25_aφ : K⸨X⸩) = n25_aι n25_phi10 :=
  (n25_a_bridge (fun n ↦ (n + 1).choose 2) (fun n ↦ by rw [t2_choose_succ]; omega) n25_phi10
    fun m ↦ by rw [n25_phi10, PowerSeries.coeff_mk]).tsum_eq

/-- `ψ₁₀ ∈ K⸨X⸩` is the image of `n25_psi10 ∈ ℤ⟦X⟧`. -/
theorem n25_a_psi_bridge : (n25_aψ : K⸨X⸩) = n25_aι n25_psi10 :=
  (n25_a_bridge (fun n ↦ (n + 2).choose 2) (fun n ↦ by
    rw [show n + 2 = n + 1 + 1 from rfl, t2_choose_succ]; omega) n25_psi10
    fun m ↦ by rw [n25_psi10, PowerSeries.coeff_mk]).tsum_eq

/-! ## `θ₄` as an integer power series -/

lemma n25_a_theta4_coeff (n : ℕ) : (theta4 : K⸨X⸩).coeff n = ((n25_θ4c n : ℤ) : K) := by
  have h := hasSum_gauss (K := K)
  have key : ∀ k : ℤ, ((-1 : K⸨X⸩) ^ k * (pp : K⸨X⸩) ^ (k ^ 2)).coeff (n : ℤ) =
      if k ^ 2 = (n : ℤ) then (-1 : K) ^ k else 0 := fun k ↦ n25_a_coeff_term k (k ^ 2) n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [n25_a_coeff_hasSum h _ {0} fun k hk ↦ ?_, sum_singleton, key]
    · simp [n25_θ4c]
    · rw [key, ite_eq_right]
      intro hk2
      exact hk (mem_singleton.2 (by simpa using hk2))
  · by_cases hsq : IsSquare n
    · obtain ⟨t, rfl⟩ := hsq
      have ht : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
      rw [n25_a_coeff_hasSum h _ {(t : ℤ), -(t : ℤ)} fun k hk ↦ ?_, sum_pair (by omega), key, key]
      · have e1 : (t : ℤ) ^ 2 = ((t * t : ℕ) : ℤ) := by push_cast; ring
        have e2 : (-(t : ℤ)) ^ 2 = ((t * t : ℕ) : ℤ) := by push_cast; ring
        rw [ite_eq_left e1, ite_eq_left e2, n25_a_neg_one_zpow_neg, zpow_natCast, n25_θ4c,
          ite_eq_right (by positivity : ¬ t * t = 0), ite_eq_left ⟨t, rfl⟩, Nat.sqrt_eq]
        push_cast
        ring
      · rw [key, ite_eq_right]
        intro hk2
        apply hk
        have h0 : (k - t) * (k + t) = 0 := by push_cast at hk2; linear_combination hk2
        rw [mem_insert, mem_singleton]
        rcases mul_eq_zero.1 h0 with h1 | h1
        · left; omega
        · right; omega
    · rw [n25_a_coeff_hasSum h _ ∅ fun k _ ↦ ?_, sum_empty, n25_θ4c, ite_eq_right hn.ne',
        ite_eq_right hsq, Int.cast_zero]
      rw [key, ite_eq_right]
      intro hk2
      exact hsq ⟨k.natAbs, by zify; rw [abs_mul_abs_self, ← sq, hk2]⟩

lemma n25_a_theta4_coeff_neg {d : ℤ} (hd : d < 0) : (theta4 : K⸨X⸩).coeff d = 0 := by
  rw [n25_a_coeff_hasSum (hasSum_gauss (K := K)) d ∅ fun k _ ↦ ?_, sum_empty]
  rw [n25_a_coeff_term, ite_eq_right]
  intro h
  nlinarith [sq_nonneg k]

/-- `θ₄ = (q; q)∞/(−q; q)∞ ∈ K⸨X⸩` is the image of `Σ_n n25_θ4c(n) qⁿ ∈ ℤ⟦X⟧`. -/
theorem n25_a_theta4_eq : (theta4 : K⸨X⸩) = n25_aι (PowerSeries.mk n25_θ4c) := by
  ext d
  rcases lt_or_ge d 0 with hd | hd
  · rw [n25_a_theta4_coeff_neg hd, n25_aι_coeff_neg _ hd]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hd
    rw [n25_a_theta4_coeff, n25_aι_coeff, PowerSeries.coeff_mk]

/-- `[qⁿ](θ₄·P) = Σ_{i+j=n} n25_θ4c(i) p_j` for `P = Σ_j p_j q^j ∈ ℤ⟦X⟧`. -/
lemma n25_a_coeff_conv (P : ℤ⟦X⟧) (n : ℕ) : (theta4 * n25_aι (K := K) P).coeff n =
    ((n25_conv n25_θ4c (fun j ↦ PowerSeries.coeff j P) n : ℤ) : K) := by
  rw [n25_a_theta4_eq, ← map_mul, n25_aι_coeff, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, n25_conv]
  congr 1
  exact sum_congr rfl fun i _ ↦ by rw [PowerSeries.coeff_mk]

/-! ## The statements in `ℤ[[q]]` -/

/-- `[qⁿ](θ₄φ₁₀) = n25_cone5 (5n + 1)` in `K`. -/
theorem n25_a_coeff_phi (n : ℕ) :
    (theta4 * n25_aφ (K := K)).coeff n = ((n25_cone5 (5 * n + 1) : ℤ) : K) :=
  n25_a_coeff_norm 1 n _ (by push_cast; ring) n25_a_norm_phi

/-- `[qⁿ](θ₄ψ₁₀) = n25_cone5 (5n − 1)` in `K` (both sides are `0` for `n = 0`). -/
theorem n25_a_coeff_psi (n : ℕ) :
    (theta4 * n25_aψ (K := K)).coeff n = ((n25_cone5 (5 * n - 1) : ℤ) : K) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [n25_a_coeff_norm_zero n25_a_norm_psi]
    simp [n25_cone5, n25_coneSet]
  · exact n25_a_coeff_norm (-1) n _ (by omega) n25_a_norm_psi

/-- `(θ₄φ₁₀)[n] = Σ_{x² − 5y² = 4(5n+1), x > 0, |5y| < x} (−1)^{⌊x/5⌋}`, for the integer
coefficient sequences of `MockTheta.N25Defs`. -/
theorem n25_a_conv_phi (n : ℕ) : n25_conv n25_θ4c n25_cφ n = n25_cone5 (5 * n + 1) := by
  have h := n25_a_coeff_phi (K := ℚ) n
  rw [n25_a_phi_bridge, n25_a_coeff_conv] at h
  exact Int.cast_injective h

/-- `(θ₄ψ₁₀)[n] = Σ_{x² − 5y² = 4(5n−1), x > 0, |5y| < x} (−1)^{⌊x/5⌋}`, for the integer
coefficient sequences of `MockTheta.N25Defs` (`5n − 1` in `ℕ`; both sides are `0` at `n = 0`). -/
theorem n25_a_conv_psi (n : ℕ) : n25_conv n25_θ4c n25_cψ n = n25_cone5 (5 * n - 1) := by
  have h := n25_a_coeff_psi (K := ℚ) n
  rw [n25_a_psi_bridge, n25_a_coeff_conv] at h
  exact Int.cast_injective h

/-! ## Lemma P332 -/

/-- The series `φ₁₀` converges in `K⸨X⸩`. -/
theorem n25_a_hasSum_phi :
    HasSum (fun n : ℕ ↦ (pp : K⸨X⸩) ^ (n + 1).choose 2 / (pp; pp ^ 2)_(n + 1)) n25_aφ := by
  have h := n25_a_bridge (K := K) (fun n ↦ (n + 1).choose 2)
    (fun n ↦ by rw [t2_choose_succ]; omega) n25_phi10
    fun m ↦ by rw [n25_phi10, PowerSeries.coeff_mk]
  rwa [← n25_a_phi_bridge] at h

/-- The series `ψ₁₀` converges in `K⸨X⸩`. -/
theorem n25_a_hasSum_psi :
    HasSum (fun n : ℕ ↦ (pp : K⸨X⸩) ^ (n + 2).choose 2 / (pp; pp ^ 2)_(n + 1)) n25_aψ := by
  have h := n25_a_bridge (K := K) (fun n ↦ (n + 2).choose 2)
    (fun n ↦ by rw [show n + 2 = n + 1 + 1 from rfl, t2_choose_succ]; omega) n25_psi10
    fun m ↦ by rw [n25_psi10, PowerSeries.coeff_mk]
  rwa [← n25_a_psi_bridge] at h

/-- **Lemma P332** (v245): in `ℤ[[q]]`,

  `θ₄φ₁₀ = (Σ_{a,b≥0} − Σ_{a,b<0}) (−1)^{a+b} q^{a²+3ab+b²+a+b}`
  `      = Σ_{x²−5y²=4(5n+1), x>0, |5y|<x} (−1)^{⌊x/5⌋} qⁿ`,
  `θ₄ψ₁₀ = q(Σ_{a,b≥0} − Σ_{a,b<0}) (−1)^{a+b} q^{a²+3ab+b²+2a+2b}`
  `      = Σ_{x²−5y²=4(5n−1), x>0, |5y|<x} (−1)^{⌊x/5⌋} qⁿ`.

Scope: the four identities are `HasSum` statements in `K⸨X⸩` (`q = X`) for every field `K`:
`n25_aC c` is the term of Choi's double sum over `(a, b) ∈ ℤ × ℤ`
(`(−1)^{a+b}q^{a²+3ab+b²+c(a+b)}` for `a, b ≥ 0`, its negative for `a, b < 0`, `0` otherwise), and
`n25_aN m` the term of the norm-cone sum over `(x, y) ∈ ℤ × ℤ` (`(−1)^{⌊x/5⌋}q^{(x²−5y²−4m)/20}`
if `x > 0`, `|5y| < x` and `x² − 5y² ≡ 4m (mod 20)`, i.e. `x² − 5y² = 4(5n + m)`; `0`
otherwise; `m = 1, −1`); `θ₄ = (q; q)∞/(−q; q)∞` (`PropN.theta4`, which is `Σ (−1)ⁿq^{n²}` by
`PropN.hasSum_gauss`), and `φ₁₀`, `ψ₁₀` are the series `n25_aφ`, `n25_aψ` (convergent:
`n25_a_hasSum_phi`, `n25_a_hasSum_psi`). The statement in `ℤ[[q]]` is the content of the last
three clauses: `θ₄`, `φ₁₀`, `ψ₁₀` are the images in `K⸨X⸩` of the integer power series
`Σ n25_θ4c(n)qⁿ`, `n25_phi10`, `n25_psi10` of `MockTheta.N25Defs`, and the coefficient of `qⁿ` of
`θ₄φ₁₀`, `θ₄ψ₁₀` (the Cauchy product `n25_conv`) is the norm-cone sum `n25_cone5 (5n + 1)`,
`n25_cone5 (5n − 1)` (`5n − 1` in `ℕ`: both sides are `0` at `n = 0`). The first equalities,
which the text takes from Choi (1999), are proved here from the Bailey pairs
(`n25_a_baileyPairs`) by Bailey's lemma with `ρ₁ → ∞`, `ρ₂ = −q` (`V105.transfer`,
`T4.t4_gamma_ψ1`).

[formalises: v245 Lemma P332] -/
theorem n25_a_lemmaP332 (K : Type*) [Field K] :
    (HasSum (n25_aC (K := K) 1) (theta4 * n25_aφ) ∧
      HasSum (n25_aN (K := K) 1) (theta4 * n25_aφ)) ∧
    (HasSum (fun x ↦ (pp : K⸨X⸩) * n25_aC 2 x) (theta4 * n25_aψ) ∧
      HasSum (n25_aN (K := K) (-1)) (theta4 * n25_aψ)) ∧
    ((theta4 : K⸨X⸩) = n25_aι (PowerSeries.mk n25_θ4c) ∧
      (n25_aφ : K⸨X⸩) = n25_aι n25_phi10 ∧ (n25_aψ : K⸨X⸩) = n25_aι n25_psi10) ∧
    (∀ n, n25_conv n25_θ4c n25_cφ n = n25_cone5 (5 * n + 1)) ∧
    ∀ n, n25_conv n25_θ4c n25_cψ n = n25_cone5 (5 * n - 1) :=
  ⟨⟨n25_a_choi_phi, n25_a_norm_phi⟩, ⟨n25_a_choi_psi, n25_a_norm_psi⟩,
    ⟨n25_a_theta4_eq, n25_a_phi_bridge, n25_a_psi_bridge⟩, n25_a_conv_phi, n25_a_conv_psi⟩

/-- The identities of Lemma P332 with the sums as `tsum`s over `ℤ × ℤ`. -/
theorem n25_a_lemmaP332_tsum :
    (theta4 * n25_aφ (K := K) = ∑' x : ℤ × ℤ, n25_aC 1 x ∧
      theta4 * n25_aφ (K := K) = ∑' p : ℤ × ℤ, n25_aN 1 p) ∧
    (theta4 * n25_aψ (K := K) = pp * ∑' x : ℤ × ℤ, n25_aC 2 x ∧
      theta4 * n25_aψ (K := K) = ∑' p : ℤ × ℤ, n25_aN (-1) p) := by
  refine ⟨⟨n25_a_choi_phi.tsum_eq.symm, n25_a_norm_phi.tsum_eq.symm⟩, ?_,
    n25_a_norm_psi.tsum_eq.symm⟩
  rw [← tsum_mul_left]
  exact n25_a_choi_psi.tsum_eq.symm

end MockTheta.N25
