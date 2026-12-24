module

public import MockTheta.V113P94
import Mathlib.Tactic

/-!
# v114 Lemma P95 (iv): the series `G(ε)` in the normalisation `ℋ = ℱ − ℱ̃`

Formal setting of `MockTheta.V113` / `MockTheta.V115` (`p = X` in `K⸨X⸩`, `ε = ±1`):
`ℱ = V113.ve_F`, `ℱ̃ = V115.ve_Ftil`, `G = V113.ve_G`, `α_ε, β_ε = V113.ve_α, ve_β`,
`G′(ε) = Σ_s w_s·ℱ̃(εp^{−s}) = V115.ve_G'`.

* `n60e_f_rec`: `f(z) = 1 + z·f(z) − pz·f(p²z)` for `f(z) = Σ (p; p²)ₙzⁿ`;
* `n60e_Vt_rec`: `ℱ̃(εp^{−s−2}) = (1 − p) + (p + εp^{−s})·ℱ̃(εp^{−s})` (the recurrence of `ℱ̃` on
  the orbit, from `ℱ̃(y) = −(1 − p)y⁻¹f(−p/y)`, Lemma P96 (ii));
* `n60e_Gp_split`: `G′(ε) = α_ε·ℱ̃(ε) + β_ε·ℱ̃(ε/p) + γ_ε` (as Lemma P94 (iii) for `ℱ`);
* `n60_lemmaP95_iv`: `G(ε) = α_ε·ℋ(ε) + β_ε·ℋ(ε/p) + G′(ε)` and the double-sum form of `G′`.
-/

open Finset Filter WithZero
open scoped QTheory LaurentSeries

@[expose] public section

noncomputable section

namespace MockTheta.N60

open MockTheta.Theorem31 QSeries.Identities MockTheta.V115 MockTheta.V113

variable {K : Type*} [Field K]

/-- `f(z) = 1 + z·f(z) − pz·f(p²z)` for `v(z) ≤ e^{−1}`. -/
lemma n60e_f_rec {z : K⸨X⸩} (hz : Valued.v z ≤ exp (-1)) :
    ve_f z = 1 + z * ve_f z - pp * z * ve_f (pp ^ 2 * z) := by
  have h1 := ve_hasSum_f hz
  have h2 := ve_hasSum_f (ve_v_mul_pp hz 2)
  have hs := (hasSum_nat_add_iff' 1).mpr h1
  have ht := (h1.mul_left z).sub (h2.mul_left (pp * z))
  have e : (fun n : ℕ ↦ ((pp : K⸨X⸩); pp ^ 2)_(n + 1) * z ^ (n + 1)) =
      fun n ↦ z * (((pp : K⸨X⸩); pp ^ 2)_n * z ^ n) -
        pp * z * (((pp : K⸨X⸩); pp ^ 2)_n * (pp ^ 2 * z) ^ n) := by
    funext n; rw [qPochhammer_succ']; ring
  rw [e] at hs
  have := hs.unique ht
  simp only [range_one, sum_singleton, qPochhammer_zero, pow_zero, mul_one] at this
  linear_combination this

/-- `ℱ̃(εp^{−s}) = −(1 − p)·ε·p^s·f(−εp^{s+1})`. -/
lemma n60e_Vt_eq {ε : K⸨X⸩} (hε : ε = 1 ∨ ε = -1) (s : ℕ) :
    ve_Ftil (ε * ((pp : K⸨X⸩) ^ s)⁻¹) =
      -(1 - pp) * (ε * pp ^ s) * ve_f (-ε * pp ^ (s + 1)) := by
  obtain ⟨h1, h2⟩ := ve_ys hε s
  rw [(lemmaP96_ii h1).1, h2, div_eq_mul_inv, h2]
  congr 2; ring

lemma n60e_v_arg {ε : K⸨X⸩} (hε : ε = 1 ∨ ε = -1) (s : ℕ) :
    Valued.v (-ε * (pp : K⸨X⸩) ^ (s + 1)) ≤ exp (-1) := by
  rw [map_mul, Valuation.map_neg, (ve_eps hε).2, one_mul, v_pp_pow, exp_le_exp]; omega

/-- The recurrence of `ℱ̃` on the orbit of `ε`. -/
lemma n60e_Vt_rec {ε : K⸨X⸩} (hε : ε = 1 ∨ ε = -1) (s : ℕ) :
    ve_Ftil (ε * ((pp : K⸨X⸩) ^ (s + 2))⁻¹) =
      (1 - pp) + (pp + ε * ((pp : K⸨X⸩) ^ s)⁻¹) * ve_Ftil (ε * ((pp : K⸨X⸩) ^ s)⁻¹) := by
  rw [n60e_Vt_eq hε, n60e_Vt_eq hε]
  have e1 := n60e_f_rec (n60e_v_arg hε s)
  rw [show (pp : K⸨X⸩) ^ 2 * (-ε * pp ^ (s + 1)) = -ε * pp ^ (s + 2 + 1) by ring] at e1
  have h1 := (ve_eps hε).1
  have h2 : (pp : K⸨X⸩) ^ s * ((pp : K⸨X⸩) ^ s)⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero _ pp_ne_zero)
  linear_combination (1 - pp) * e1 +
    (1 - pp) * ve_f (-ε * pp ^ (s + 1)) * ε ^ 2 * h2 + (1 - pp) * ve_f (-ε * pp ^ (s + 1)) * h1

/-- `Ṽ_s = ℱ̃(εp^{−s})`. -/
noncomputable def n60e_Vt (ε : K⸨X⸩) (s : ℕ) : K⸨X⸩ := ve_Ftil (ε * ((pp : K⸨X⸩) ^ s)⁻¹)

lemma n60e_Vt_even {ε : K⸨X⸩} (hε : ε = 1 ∨ ε = -1) (l : ℕ) :
    n60e_Vt ε (2 * l) =
      (∏ i ∈ range l, (pp + ε * ((pp : K⸨X⸩) ^ (2 * i))⁻¹)) * n60e_Vt ε 0 + ve_c ε (2 * l) := by
  induction l with
  | zero => simp [ve_c]
  | succ l ih =>
    rw [show 2 * (l + 1) = 2 * l + 2 by ring, n60e_Vt, n60e_Vt_rec hε, ← n60e_Vt, ih,
      prod_range_succ, ve_c]
    ring

lemma n60e_Vt_odd {ε : K⸨X⸩} (hε : ε = 1 ∨ ε = -1) (l : ℕ) :
    n60e_Vt ε (2 * l + 1) =
      (∏ i ∈ range l, (pp + ε * ((pp : K⸨X⸩) ^ (2 * i + 1))⁻¹)) * n60e_Vt ε 1 +
      ve_c ε (2 * l + 1) := by
  induction l with
  | zero => simp [ve_c]
  | succ l ih =>
    rw [show 2 * (l + 1) + 1 = 2 * l + 1 + 2 by ring, n60e_Vt, n60e_Vt_rec hε, ← n60e_Vt, ih,
      prod_range_succ, ve_c]
    ring

/-- `Σ_s w_s·ℱ̃(εp^{−s})` converges to `G′(ε)` (rows of the double sum of Lemma P96 (iii)). -/
lemma n60e_hasSum_Gp {ε : K⸨X⸩} (hε : ε = 1 ∨ ε = -1) :
    HasSum (fun s ↦ ve_w s * n60e_Vt ε s) (ve_G' ε) := by
  obtain ⟨-, hεv⟩ := ve_eps hε
  set T : ℕ × ℕ → K⸨X⸩ := fun x ↦ (1 - pp) * (-ε) ^ (x.1 + 1) *
      (pp : K⸨X⸩) ^ (x.1 + x.2 * x.1 + x.2 * (x.2 + 3) / 2) * ((pp : K⸨X⸩); pp ^ 2)_x.1 /
        ((pp : K⸨X⸩) ^ 2; pp ^ 2)_x.2 with hT
  have hs : Summable T := ve_summable_prod fun x ↦ by
    simp only [hT]
    rw [map_div₀, ve_v_c2, div_one, map_mul, map_mul, map_mul, ve_v_c, map_pow,
      Valuation.map_neg, hεv, one_pow, ve_v_one_sub]
    simp only [one_mul, mul_one]
    rw [v_pp_pow, exp_le_exp, neg_le_neg_iff, Nat.cast_le]
    have := ve_le_tri3 x.2
    omega
  have hsw := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hs.hasSum
  have hB := hsw.prod_fiberwise fun s ↦
    ((lemmaP96_ii (ve_ys hε s).1).2.mul_left (ve_w s)).congr_fun fun n ↦ by
      simp only [hT, Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
      rw [(ve_ys hε s).2, ve_w, ve_tri3, mul_pow, ← pow_mul]
      ring
  have e : ve_G' ε = ∑' s, ve_w s * n60e_Vt ε s := rfl
  rw [e]
  exact hB.summable.hasSum

/-- `G′(ε) = α_ε·ℱ̃(ε) + β_ε·ℱ̃(ε/p) + γ_ε` (the split of Lemma P94 (iii), for `ℱ̃`). -/
lemma n60e_Gp_split {ε : K⸨X⸩} (hε : ε = 1 ∨ ε = -1) :
    ve_G' ε = ve_α ε * ve_Ftil ε + ve_β ε * ve_Ftil (ε / pp) + ve_γ ε := by
  have hG := n60e_hasSum_Gp hε
  have hE := (hG.summable.comp_injective (mul_right_injective₀ two_ne_zero)).hasSum
  have hO := (hG.summable.comp_injective (fun a b h ↦ by simpa using h :
    Function.Injective fun l : ℕ ↦ 2 * l + 1)).hasSum
  have hα := (ve_summable_α hε).hasSum
  have hβ := (ve_summable_β hε).hasSum
  have hcE : HasSum (fun l ↦ ve_w (2 * l) * ve_c ε (2 * l))
      (∑' l, ve_w (2 * l) * n60e_Vt ε (2 * l) - ve_α ε * n60e_Vt ε 0) :=
    (hE.sub (hα.mul_right (n60e_Vt ε 0))).congr_fun fun l ↦ by
      simp only [Function.comp_apply]
      rw [n60e_Vt_even hε l, ← ve_wa hε l]; ring
  have hcO : HasSum (fun l ↦ ve_w (2 * l + 1) * ve_c ε (2 * l + 1))
      (∑' l, ve_w (2 * l + 1) * n60e_Vt ε (2 * l + 1) - ve_β ε * n60e_Vt ε 1) :=
    (hO.sub (hβ.mul_right (n60e_Vt ε 1))).congr_fun fun l ↦ by
      simp only [Function.comp_apply]
      rw [n60e_Vt_odd hε l, ← ve_wb hε l]; ring
  have hc := HasSum.even_add_odd (f := fun s ↦ ve_w s * ve_c ε s) hcE hcO
  have hGG := hG.unique (HasSum.even_add_odd hE hO)
  simp only [Function.comp_def] at hGG
  have e0 : n60e_Vt ε 0 = ve_Ftil ε := by simp [n60e_Vt]
  have e1 : n60e_Vt ε 1 = ve_Ftil (ε / pp) := by simp [n60e_Vt, div_eq_mul_inv]
  rw [ve_γ, hc.tsum_eq, hGG, ve_α, ve_β, ← e0, ← e1]
  ring

/-- **Lemma P95 (iv)** of v114: for `ε = ±1`, with `ℋ = ℱ − ℱ̃`,
`G(ε) = α_ε·ℋ(ε) + β_ε·ℋ(ε/p) + G′(ε)` as formal power series in `p`, where
`G′(ε) = Σ_s w_s·ℱ̃(εp^{−s})`
`= −(1 − p)·Σ_{s≥0,k≥1} ε^k p^{s(s+1)/2+sk+k(k−1)}/((p²; p²)_s(−εp^{s+1}; p²)_k)`.

Scope: formal, in `K⸨X⸩` with `p = X`, `ε = ±1`; `ℱ = V113.ve_F`, `ℱ̃ = V115.ve_Ftil`,
`G = V113.ve_G`, `α_ε`, `β_ε` as in Lemma P94 (`V113.ve_α`, `ve_β`), `G′ = V115.ve_G'`; the double
sum is written with `k + 1` for `k` and as iterated sums `Σ_s Σ_k`.
[formalises: v114 Lemma P95 (iv)] -/
theorem n60_lemmaP95_iv {ε : K⸨X⸩} (hε : ε = 1 ∨ ε = -1) :
    ve_G ε = ve_α ε * (ve_F ε - ve_Ftil ε) + ve_β ε * (ve_F (ε / pp) - ve_Ftil (ε / pp)) +
      ve_G' ε ∧
    ve_G' ε = -(1 - pp) * ∑' s : ℕ, ∑' k : ℕ, ε ^ (k + 1) *
      (pp : K⸨X⸩) ^ (s * (s + 1) / 2 + s * (k + 1) + (k + 1) * k) /
        (((pp : K⸨X⸩) ^ 2; pp ^ 2)_s * (-ε * pp ^ (s + 1); (pp : K⸨X⸩) ^ 2)_(k + 1)) := by
  refine ⟨?_, ?_⟩
  · rw [(lemmaP94_iii hε).2.2.2, n60e_Gp_split hε]; ring
  · rw [← tsum_mul_left]
    refine tsum_congr fun s ↦ ?_
    obtain ⟨-, h2⟩ := ve_ys hε s
    rw [ve_w, ve_Ftil, h2, show -(pp : K⸨X⸩) / (ε * ((pp : K⸨X⸩) ^ s)⁻¹) = -ε * pp ^ (s + 1) by
      rw [div_eq_mul_inv, h2]; ring, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [pow_add, pow_add, mul_pow, ← pow_mul]
    ring

end MockTheta.N60
