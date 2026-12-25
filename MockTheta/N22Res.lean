module

public import MockTheta.N22Defs
public import MockTheta.Z9C120
import Mathlib.Tactic

/-!
# v110 §0 item 5, §3: the residues of `G₂` in the plane of `y`

Notation of v110: `Im x > 0`, `b = x^{1/2}`, `Q = e(x)`, `r = Q^{1/4} = e^{πix/2}` (`z7_r x`),
`c_b = i(b + 1/b)/2`; points `i(Mb + N/b)` are `z9_pt x M N`, so `c_b = (½, ½)` and the point
`c_b + i((m + ½)b + n/b)` is `(m + 1, n + ½)`.

* `n22_G2 x y = G₂(y) = Ĝ^{(2)}(z(y))`, `z(y) = −e^{−2πb(y − c_b)}`, with `Ĝ^{(2)} = Ĝ_{−1}`
  (`n22_Ghat r (−1)`, a function of `ζ` with `z = −ζ²`; here `ζ = e^{−πb(y − c_b)}`).
* `n22_res f p = lim_{y→p} (y − p)f(y)`: the residue at a pole that is at most simple.
* `n22_rho x m = (Q)∞·Q^{t(t+1)/4}·ω(Q^{3/4−t/2}; Q)/(2πb·j(−1; Q^{1/2}))`, `t = m + 1`.
* `n22_tendsto_G2`, `n22_res_G2`: `Res_{y=p} G₂ = n22_rho x m` at
  `p = c_b + i((m + ½)b + n/b)`, `m, n ≥ 0`: the formula of v110 §0 item 5.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic QSeries.AppellLerch QSeries.Identities

noncomputable section

namespace MockTheta.N22

open MockTheta.V118C MockTheta.Z7 MockTheta.Z9
open scoped Real

variable {x : ℂ}

/-- `G₂(y) = Ĝ^{(2)}(z(y))`, `z(y) = −e^{−2πb(y − c_b)}` (v110 §2), with `Ĝ^{(2)} = Ĝ_{−1}` and
`ζ = e^{−πb(y − c_b)}`, `−ζ² = z(y)`. -/
def n22_G2 (x y : ℂ) : ℂ := n22_Ghat (z7_r x) (-1) (cexp (-(π * z9_b x * (y - z7_cb x))))

/-- The residue at a pole that is at most simple: `lim_{y→p} (y − p)·f(y)`. -/
def n22_res (f : ℂ → ℂ) (p : ℂ) : ℂ := limUnder (𝓝[≠] p) fun y ↦ (y - p) * f y

/-- `(Q)∞·Q^{t(t+1)/4}·ω(Q^{3/4−t/2}; Q)/(2πb·j(−1; Q^{1/2}))` with `t = m + 1`: the residue
of `G₂` at `c_b + i((m + ½)b + n/b)` (v110 §0 item 5). -/
def n22_rho (x : ℂ) (m : ℕ) : ℂ :=
  qPochhammerInf (z7_r x ^ 4) (z7_r x ^ 4) * z7_r x ^ ((m + 1) * (m + 2)) *
    cωq (z7_r x) (z7_r x ^ (1 - 2 * (m : ℤ))) / (2 * π * z9_b x * jTheta (z7_r x ^ 2) (-1))

lemma n22_r_ne_zero (x : ℂ) : z7_r x ≠ 0 := exp_ne_zero _

/-- `c_b` is the point `(½, ½)`. -/
lemma n22_cb_eq (x : ℂ) : z7_cb x = z9_pt x (1 / 2) (1 / 2) := by
  rw [z7_cb, z9_pt, z9_b]; push_cast; ring

/-- Near `p = c_b + i((m + ½)b + n/b)`: `e^{−πb(y − c_b)} = (−1)ⁿ·Q^{−(2m+1)/4}·e^{−πb(y − p)}`. -/
lemma n22_zeta_pt (hx : 0 < x.im) (m n : ℕ) (y : ℂ) :
    cexp (-(π * z9_b x * (y - z7_cb x))) = (-1) ^ n * (z7_r x ^ (1 - 2 * ((m : ℤ) + 1)) *
      cexp (-(π * z9_b x * (y - z9_pt x (m + 1) (n + 1 / 2))))) := by
  have e1 : π * z9_b x * z7_cb x = π * (I * (((1 / 2 : ℝ) : ℂ) * x + ((1 / 2 : ℝ) : ℂ))) := by
    rw [mul_assoc, n22_cb_eq, z9_b_mul_pt hx]
  have e2 : π * z9_b x * z9_pt x (m + 1) (n + 1 / 2) =
      π * (I * (((m + 1 : ℝ) : ℂ) * x + ((n + 1 / 2 : ℝ) : ℂ))) := by
    rw [mul_assoc, z9_b_mul_pt hx]
  rw [mul_sub, mul_sub, e1, e2, z9_pow_neg_one, z7_r, ← Complex.exp_int_mul, ← Complex.exp_add,
    ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-n, by push_cast; ring⟩

/-- **The residues of `G₂`** (v110 §0 item 5, §3): at `p = c_b + i((m + ½)b + n/b)`,
`(y − p)·G₂(y) → (Q)∞·Q^{t(t+1)/4}·ω(Q^{3/4−t/2}; Q)/(2πb·j(−1; Q^{1/2}))`, `t = m + 1`. -/
theorem n22_tendsto_G2 (hx : 0 < x.im) (m n : ℕ) :
    Tendsto (fun y ↦ (y - z9_pt x (m + 1) (n + 1 / 2)) * n22_G2 x y)
      (𝓝[≠] (z9_pt x (m + 1) (n + 1 / 2))) (𝓝 (n22_rho x m)) := by
  set p := z9_pt x (m + 1) (n + 1 / 2) with hp
  set r := z7_r x with hrd
  have hr0 : r ≠ 0 := n22_r_ne_zero x
  have hr : ‖r‖ < 1 := z9_norm_r_lt_one hx
  have hb := z9_b_ne_zero hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hpole : n22_pole r (-1) ((m : ℤ) + 1) = r ^ (1 - 2 * ((m : ℤ) + 1)) := by
    rw [n22_pole]; ring
  set ζ₀ := r ^ (1 - 2 * ((m : ℤ) + 1)) with hζ₀d
  have hζ₀ : ζ₀ ≠ 0 := zpow_ne_zero _ hr0
  -- the local coordinate
  set Z : ℂ → ℂ := fun y ↦ ζ₀ * cexp (-(π * z9_b x * (y - p))) with hZ
  have hZp : Z p = ζ₀ := by simp [hZ]
  have hd : HasDerivAt Z (ζ₀ * -(π * z9_b x)) p := by
    have h1 : HasDerivAt (fun y : ℂ ↦ -(π * z9_b x * (y - p))) (-(π * z9_b x * 1)) p :=
      (((hasDerivAt_id p).sub_const p).const_mul (π * z9_b x)).neg
    have h2 := (h1.cexp).const_mul ζ₀
    convert h2 using 1
    simp
  have hf' : ζ₀ * -(π * z9_b x) ≠ 0 := mul_ne_zero hζ₀ (neg_ne_zero.mpr (mul_ne_zero hpi hb))
  have hne : ∀ᶠ y in 𝓝[≠] p, Z y ≠ ζ₀ := hd.eventually_ne hf'
  have hZt : Tendsto Z (𝓝[≠] p) (𝓝[≠] ζ₀) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ hne
    have := hd.continuousAt.tendsto
    rw [hZp] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hd).inv₀ hf'
  have hG := (n22_tendsto_Ghat hr0 hr (d := -1) (by norm_num) ((m : ℤ) + 1))
  rw [hpole] at hG
  have hall := hslope.mul (hG.comp hZt)
  -- the value of the limit
  have hval : (ζ₀ * -(π * z9_b x))⁻¹ * (n22_Hi r (-ζ₀) * (qPochhammerInf (r ^ 4) (r ^ 4) *
      n22_resTheta r (-1) ((m : ℤ) + 1)) / 2) = n22_rho x m := by
    have hs : ((-1 : ℂ)) ^ ((m : ℤ) + 1 + 1) * (-1) ^ ((m : ℤ) + 1 + 1) = 1 := by
      rw [← mul_zpow]; norm_num
    have hz : (r ^ 2) ^ zChoose2 ((m : ℤ) + 1 + 1) = r ^ ((m + 1) * (m + 2)) := by
      rw [n22_sq_zpow, mul_comm, zChoose2_mul_two, ← zpow_natCast]
      congr 1; push_cast; ring
    have hω : n22_Hi r (-ζ₀) = cωq r (r ^ (1 - 2 * (m : ℤ))) := by
      rw [n22_Hi_eq, neg_neg, hζ₀d, ← zpow_natCast r 2, ← zpow_add₀ hr0]
      congr 2; push_cast; ring
    rw [n22_rho, n22_resTheta, hz, hω, ← hrd, ← hζ₀d]
    have hj : jTheta (r ^ 2) (-1) ≠ 0 ∨ jTheta (r ^ 2) (-1) = 0 := (ne_or_eq _ _)
    rcases hj with hj | hj
    · field_simp
      linear_combination (qPochhammerInf (r ^ 4) (r ^ 4) *
        cωq r (r ^ (1 - 2 * (m : ℤ)))) * hs
    · rw [hj]; simp
  rw [hval] at hall
  refine hall.congr' ?_
  filter_upwards [hne, self_mem_nhdsWithin] with y hy hyp
  have hyp' : y - p ≠ 0 := sub_ne_zero.mpr hyp
  have hZ' : Z y - ζ₀ ≠ 0 := sub_ne_zero.mpr hy
  have hG2 : n22_G2 x y = n22_Ghat r (-1) (Z y) := by
    rw [n22_G2, n22_zeta_pt hx m n y]
    rcases neg_one_pow_eq_or ℂ n with h | h
    · rw [h, one_mul]
    · rw [h, neg_one_mul, n22_Ghat_neg]
  simp only [Function.comp_apply]
  rw [hG2, slope_def_field, hZp]
  field_simp

/-- `Res_{y=p} G₂ = (Q)∞·Q^{t(t+1)/4}·ω(Q^{3/4−t/2}; Q)/(2πb·j(−1; Q^{1/2}))` at
`p = c_b + i((m + ½)b + n/b)`, `t = m + 1` (v110 §0 item 5). -/
theorem n22_res_G2 (hx : 0 < x.im) (m n : ℕ) :
    n22_res (n22_G2 x) (z9_pt x (m + 1) (n + 1 / 2)) = n22_rho x m :=
  (n22_tendsto_G2 hx m n).limUnder_eq

end MockTheta.N22
