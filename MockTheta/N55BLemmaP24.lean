module

public import MockTheta.N27EBasic
import Mathlib.Tactic

/-!
# v66 Lemma P24: the Appell-type sum `a(v; q)`

For `q = e^{2πis}`, `Im s > 0`, `q^{1/2} = e^{πis}` (v66 §2):

  `a(v) = a(v; q) = e^{πiv}·Σ_{n∈ℤ} q^{n(n+1)/2}/(1 + e^{2πiv}qⁿ)`   (`n55b_a s v`),

with poles at `½ + ℤ + ℤs`. It is `−i·A(v + ½)` for the `A` of v65 (`n55b_a_eq`,
`MockTheta.N27.n27_e_A`), so Lemma P24 (`n55b_lemmaP24`) follows from Lemma P21 of v65
(`MockTheta.N27.n27_lemmaP21`): the shift relations (i)–(iii) and the residues (iv), stated
as limits of `(v − v₀)·a(v)`.
-/

@[expose] public section

open Complex Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N55

open QSeries.AppellLerch MockTheta.N27

variable {s v : ℂ}

/-- `a(v; q) = e^{πiv}·Σ_{n∈ℤ} q^{n(n+1)/2}/(1 + e^{2πiv}qⁿ)`, `q = e^{2πis}` (v66 §2). -/
def n55b_a (s v : ℂ) : ℂ :=
  cexp (π * I * v) * ∑' n : ℤ, n27_e_qp s (n * (n + 1) / 2) /
    (1 + cexp (2 * π * I * v) * n27_e_qp s n)

lemma n55b_cexp_half (v : ℂ) : cexp (π * I * (v + 1 / 2)) = I * cexp (π * I * v) := by
  rw [show π * I * (v + 1 / 2) = π * I / 2 + π * I * v by ring, Complex.exp_add,
    cexp_pi_I_div_two]

lemma n55b_cexp_two_half (v : ℂ) :
    cexp (2 * π * I * (v + 1 / 2)) = -cexp (2 * π * I * v) :=
  cexp_eq_neg (by ring)

/-- `a(v) = −i·A(v + ½)`. -/
theorem n55b_a_eq (s v : ℂ) : n55b_a s v = -I * n27_e_A s (v + 1 / 2) := by
  rw [n27_e_A, n55b_cexp_half, n55b_cexp_two_half, n55b_a]
  have e : ∀ n : ℤ, (1 - -cexp (2 * π * I * v) * n27_e_qp s n) =
      1 + cexp (2 * π * I * v) * n27_e_qp s n := fun n ↦ by ring
  simp_rw [e]
  rw [← mul_assoc, ← mul_assoc, show -I * I = 1 by rw [neg_mul, I_mul_I, neg_neg], one_mul]

/-- The pole condition: `v + ½ ∉ ℤ + ℤs`. -/
def n55b_off (s v : ℂ) : Prop := ∀ m n : ℤ, v + 1 / 2 ≠ m + n * s

lemma n55b_off_add_s (h : n55b_off s v) : n55b_off s (v + s) := fun m n e ↦
  h m (n - 1) (by push_cast; linear_combination e)

lemma n55b_off_sub_s (h : n55b_off s v) : n55b_off s (v - s) := fun m n e ↦
  h m (n + 1) (by push_cast; linear_combination e)

lemma n55b_off_add_one (h : n55b_off s v) : n55b_off s (v + 1) := fun m n e ↦
  h (m - 1) n (by push_cast; linear_combination e)

lemma n55b_off_sub_one (h : n55b_off s v) : n55b_off s (v - 1) := fun m n e ↦
  h (m + 1) n (by push_cast; linear_combination e)

/-! ### (i)–(iii) -/

theorem n55b_a_add_one (s v : ℂ) : n55b_a s (v + 1) = -n55b_a s v := by
  rw [n55b_a_eq, n55b_a_eq, show v + 1 + 1 / 2 = v + 1 / 2 + 1 by ring, n27_e_A_add_one]
  ring

theorem n55b_a_add_s (hs : 0 < s.im) (hv : n55b_off s v) :
    n55b_a s (v + s) = n27_e_qp s (1 / 2) * cexp (π * I * v) * n27_e_Th0 s -
      n27_e_qp s (1 / 2) * cexp (2 * π * I * v) * n55b_a s v := by
  rw [n55b_a_eq, n55b_a_eq, show v + s + 1 / 2 = v + 1 / 2 + s by ring,
    n27_e_A_add_sigma hs hv, n55b_cexp_half, n55b_cexp_two_half]
  ring_nf
  rw [I_sq]
  ring

theorem n55b_a_add_two_s (hs : 0 < s.im) (hv : n55b_off s v) :
    n55b_a s (v + 2 * s) = n27_e_qp s 1 * cexp (π * I * v) * n27_e_Th0 s -
      n27_e_qp s 2 * cexp (3 * π * I * v) * n27_e_Th0 s +
      n27_e_qp s 2 * cexp (4 * π * I * v) * n55b_a s v := by
  rw [show v + 2 * s = v + s + s by ring, n55b_a_add_s hs (n55b_off_add_s hv),
    n55b_a_add_s hs hv]
  have e1 : n27_e_qp s (1 / 2) * cexp (π * I * (v + s)) = n27_e_qp s 1 * cexp (π * I * v) := by
    rw [n27_e_qp, n27_e_qp, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have e2 : n27_e_qp s (1 / 2) * cexp (2 * π * I * (v + s)) * n27_e_qp s (1 / 2) *
      cexp (π * I * v) = n27_e_qp s 2 * cexp (3 * π * I * v) := by
    rw [n27_e_qp, n27_e_qp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]; congr 1; ring
  have e3 : n27_e_qp s (1 / 2) * cexp (2 * π * I * (v + s)) * n27_e_qp s (1 / 2) *
      cexp (2 * π * I * v) = n27_e_qp s 2 * cexp (4 * π * I * v) := by
    rw [n27_e_qp, n27_e_qp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]; congr 1; ring
  linear_combination e1 * n27_e_Th0 s - e2 * n27_e_Th0 s + e3 * n55b_a s v

theorem n55b_a_sub_two_s (hs : 0 < s.im) (hv : n55b_off s v) :
    n55b_a s (v - 2 * s) = n27_e_qp s 2 * cexp (-(4 * π * I * v)) * n55b_a s v -
      n27_e_qp s 2 * cexp (-(3 * π * I * v)) * n27_e_Th0 s +
      n27_e_qp s 1 * cexp (-(π * I * v)) * n27_e_Th0 s := by
  have h := n55b_a_add_two_s hs (n55b_off_sub_s (n55b_off_sub_s hv))
  rw [show v - s - s + 2 * s = v by ring] at h
  have f1 : n27_e_qp s 2 * cexp (4 * π * I * (v - s - s)) * (n27_e_qp s 2 *
      cexp (-(4 * π * I * v))) = 1 := by
    simp only [n27_e_qp, ← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring
  have f2 : n27_e_qp s 1 * cexp (π * I * (v - s - s)) * (n27_e_qp s 2 *
      cexp (-(4 * π * I * v))) = n27_e_qp s 2 * cexp (-(3 * π * I * v)) := by
    simp only [n27_e_qp, ← Complex.exp_add]; congr 1; ring
  have f3 : n27_e_qp s 2 * cexp (3 * π * I * (v - s - s)) * (n27_e_qp s 2 *
      cexp (-(4 * π * I * v))) = n27_e_qp s 1 * cexp (-(π * I * v)) := by
    simp only [n27_e_qp, ← Complex.exp_add]; congr 1; ring
  rw [show v - 2 * s = v - s - s by ring]
  linear_combination (-(n27_e_qp s 2 * cexp (-(4 * π * I * v)))) * h +
    -n55b_a s (v - s - s) * f1 - n27_e_Th0 s * f2 + n27_e_Th0 s * f3

/-! ### (iv) the residues -/

lemma n55b_tendsto_sub (c : ℂ) : Tendsto (fun v ↦ v - c) (𝓝[≠] c) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have : Continuous (fun v : ℂ ↦ v - c) := by fun_prop
    simpa using (this.tendsto c).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with v hv
    exact sub_ne_zero.mpr hv

lemma n55b_tendsto_add (c d : ℂ) : Tendsto (fun v ↦ v + d) (𝓝[≠] c) (𝓝[≠] (c + d)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have : Continuous (fun v : ℂ ↦ v + d) := by fun_prop
    exact (this.tendsto c).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with v hv
    exact fun h ↦ hv (add_right_cancel h)

lemma n55b_eventually_off (hs : 0 < s.im) (v₀ : ℂ) : ∀ᶠ v in 𝓝[≠] v₀, n55b_off s v :=
  (n55b_tendsto_add v₀ (1 / 2)).eventually (n27_e_eventually_lat hs (v₀ + 1 / 2))

/-- `Res_{v=½} a = −i/(2πi)`. -/
theorem n55b_a_res_half (hs : 0 < s.im) :
    Tendsto (fun v ↦ (v - 1 / 2) * n55b_a s v) (𝓝[≠] (1 / 2)) (𝓝 (-I / (2 * π * I))) := by
  have h := ((n27_e_A_residue hs).comp (n55b_tendsto_sub (1 / 2 : ℂ))).const_mul I
  rw [show I * (-1 / (2 * π * I)) = -I / (2 * π * I) by ring] at h
  refine h.congr' (Eventually.of_forall fun v ↦ ?_)
  simp only [Function.comp_apply]
  rw [n55b_a_eq, show v + 1 / 2 = v - 1 / 2 + 1 by ring, n27_e_A_add_one]
  ring

lemma n55b_tendsto_cont {f : ℂ → ℂ} (hf : Continuous f) (c : ℂ) :
    Tendsto f (𝓝[≠] c) (𝓝 (f c)) := (hf.tendsto c).mono_left nhdsWithin_le_nhds

/-- `Res_{v=½+s} a = −i·q^{1/2}/(2πi)`. -/
theorem n55b_a_res_half_add (hs : 0 < s.im) :
    Tendsto (fun v ↦ (v - (1 / 2 + s)) * n55b_a s v) (𝓝[≠] (1 / 2 + s))
      (𝓝 (-I * n27_e_qp s (1 / 2) / (2 * π * I))) := by
  have hy : Tendsto (fun v ↦ v + -s) (𝓝[≠] (1 / 2 + s)) (𝓝[≠] (1 / 2)) := by
    simpa using n55b_tendsto_add (1 / 2 + s) (-s)
  have r := (n55b_a_res_half hs).comp hy
  have c1 : Tendsto (fun v ↦ (v + -s - 1 / 2) * (n27_e_qp s (1 / 2) * cexp (π * I * (v + -s)) *
      n27_e_Th0 s)) (𝓝[≠] (1 / 2 + s)) (𝓝 0) := by
    have hc : Continuous (fun v ↦ (v + -s - 1 / 2) * (n27_e_qp s (1 / 2) *
        cexp (π * I * (v + -s)) * n27_e_Th0 s)) := by fun_prop
    convert n55b_tendsto_cont hc (1 / 2 + s) using 2
    ring
  have c2 : Tendsto (fun v ↦ n27_e_qp s (1 / 2) * cexp (2 * π * I * (v + -s)))
      (𝓝[≠] (1 / 2 + s)) (𝓝 (-n27_e_qp s (1 / 2))) := by
    have hc : Continuous (fun v ↦ n27_e_qp s (1 / 2) * cexp (2 * π * I * (v + -s))) := by
      fun_prop
    convert n55b_tendsto_cont hc (1 / 2 + s) using 2
    rw [show 2 * π * I * (1 / 2 + s + -s) = π * I by ring, Complex.exp_pi_mul_I]
    ring
  have hlim := c1.sub (c2.mul r)
  rw [show (0 : ℂ) - -n27_e_qp s (1 / 2) * (-I / (2 * π * I)) =
    -I * n27_e_qp s (1 / 2) / (2 * π * I) by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [hy.eventually (n55b_eventually_off hs (1 / 2))] with v hv
  have e := n55b_a_add_s hs hv
  rw [neg_add_cancel_right] at e
  simp only [Function.comp_apply]
  rw [e]
  ring

/-- `Res_{v=½−s} a = −i·q^{1/2}/(2πi)`. -/
theorem n55b_a_res_half_sub (hs : 0 < s.im) :
    Tendsto (fun v ↦ (v - (1 / 2 - s)) * n55b_a s v) (𝓝[≠] (1 / 2 - s))
      (𝓝 (-I * n27_e_qp s (1 / 2) / (2 * π * I))) := by
  have hy : Tendsto (fun v ↦ v + s) (𝓝[≠] (1 / 2 - s)) (𝓝[≠] (1 / 2)) := by
    simpa using n55b_tendsto_add (1 / 2 - s) s
  have r := (n55b_a_res_half hs).comp hy
  have c1 : Tendsto (fun v ↦ (v + s - 1 / 2) * (n27_e_qp s (1 / 2) * cexp (π * I * v) *
      n27_e_Th0 s)) (𝓝[≠] (1 / 2 - s)) (𝓝 0) := by
    have hc : Continuous (fun v ↦ (v + s - 1 / 2) * (n27_e_qp s (1 / 2) *
        cexp (π * I * v) * n27_e_Th0 s)) := by fun_prop
    convert n55b_tendsto_cont hc (1 / 2 - s) using 2
    ring
  set L := n27_e_qp s (1 / 2) * cexp (2 * π * I * (1 / 2 - s)) with hL
  have hL1 : L * n27_e_qp s (1 / 2) = -1 := by
    rw [hL, n27_e_qp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_pi_mul_I]
    congr 1; ring
  have hL0 : L ≠ 0 := fun h ↦ by rw [h, zero_mul] at hL1; norm_num at hL1
  have hq0 : n27_e_qp s (1 / 2) ≠ 0 := Complex.exp_ne_zero _
  have c2 : Tendsto (fun v ↦ n27_e_qp s (1 / 2) * cexp (2 * π * I * v))
      (𝓝[≠] (1 / 2 - s)) (𝓝 L) := by
    have hc : Continuous (fun v ↦ n27_e_qp s (1 / 2) * cexp (2 * π * I * v)) := by fun_prop
    exact n55b_tendsto_cont hc (1 / 2 - s)
  have hlim := (c1.sub r).div c2 hL0
  have hpi : (2 * π * I : ℂ) ≠ 0 := n27_e_two_pi_I_ne_zero
  have hLe : L = -(n27_e_qp s (1 / 2))⁻¹ := by
    field_simp; linear_combination hL1
  rw [show ((0 : ℂ) - -I / (2 * π * I)) / L = -I * n27_e_qp s (1 / 2) / (2 * π * I) by
    rw [hLe]; field_simp; ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [n55b_eventually_off hs (1 / 2 - s)] with v hv
  have e := n55b_a_add_s hs hv
  have hx : n27_e_qp s (1 / 2) * cexp (2 * π * I * v) ≠ 0 :=
    mul_ne_zero hq0 (Complex.exp_ne_zero _)
  simp only [Function.comp_apply, Pi.div_apply]
  rw [e]
  field_simp
  ring

/-- **Lemma P24** (v66 §2): for `q = e^{2πis}`, `Im s > 0`, `Θ(q) = Σ_{n∈ℤ} q^{n(n−1)/2}`,
(i) `a(v + 1) = −a(v)`, `a(v + s) = q^{1/2}e^{πiv}·Θ(q) − q^{1/2}e^{2πiv}·a(v)`;
(ii) `a(v + 2s) = q·e^{πiv}·Θ(q) − q²e^{3πiv}·Θ(q) + q²e^{4πiv}·a(v)`;
(iii) `a(v − 2s) = q²e^{−4πiv}·a(v) − q²e^{−3πiv}·Θ(q) + q·e^{−πiv}·Θ(q)`;
(iv) `Res_{v=½} a = −i/(2πi)`, `Res_{v=½+s} a = Res_{v=½−s} a = −i·q^{1/2}/(2πi)`.

Scope: `a = n55b_a s` is the series of the text (`tsum` over `ℤ`), `q^a = e^{2πias}`
(`n27_e_qp s a`), `Θ(q) = n27_e_Th0 s`. The relations (i) second, (ii), (iii) are stated for
`v + ½ ∉ ℤ + ℤs` (`n55b_off`), where the series converge (the relations of the meromorphic
function); (i) first holds for all `v`. The residues (iv) are stated as the limits of
`(v − v₀)·a(v)` as `v → v₀`, `v ≠ v₀`. Proof: `a(v) = −i·A(v + ½)` with the `A` of v65
(the text's remark) and Lemma P21 of v65 for `A`.
[formalises: v66 Lemma P24] -/
theorem n55b_lemmaP24 (hs : 0 < s.im) :
    (∀ v, n55b_a s (v + 1) = -n55b_a s v) ∧
    (∀ v, n55b_off s v → n55b_a s (v + s) = n27_e_qp s (1 / 2) * cexp (π * I * v) *
      n27_e_Th0 s - n27_e_qp s (1 / 2) * cexp (2 * π * I * v) * n55b_a s v) ∧
    (∀ v, n55b_off s v → n55b_a s (v + 2 * s) = n27_e_qp s 1 * cexp (π * I * v) * n27_e_Th0 s -
      n27_e_qp s 2 * cexp (3 * π * I * v) * n27_e_Th0 s +
      n27_e_qp s 2 * cexp (4 * π * I * v) * n55b_a s v) ∧
    (∀ v, n55b_off s v → n55b_a s (v - 2 * s) =
      n27_e_qp s 2 * cexp (-(4 * π * I * v)) * n55b_a s v -
      n27_e_qp s 2 * cexp (-(3 * π * I * v)) * n27_e_Th0 s +
      n27_e_qp s 1 * cexp (-(π * I * v)) * n27_e_Th0 s) ∧
    Tendsto (fun v ↦ (v - 1 / 2) * n55b_a s v) (𝓝[≠] (1 / 2)) (𝓝 (-I / (2 * π * I))) ∧
    Tendsto (fun v ↦ (v - (1 / 2 + s)) * n55b_a s v) (𝓝[≠] (1 / 2 + s))
      (𝓝 (-I * n27_e_qp s (1 / 2) / (2 * π * I))) ∧
    Tendsto (fun v ↦ (v - (1 / 2 - s)) * n55b_a s v) (𝓝[≠] (1 / 2 - s))
      (𝓝 (-I * n27_e_qp s (1 / 2) / (2 * π * I))) :=
  ⟨n55b_a_add_one s, fun _ hv ↦ n55b_a_add_s hs hv, fun _ hv ↦ n55b_a_add_two_s hs hv,
    fun _ hv ↦ n55b_a_sub_two_s hs hv, n55b_a_res_half hs, n55b_a_res_half_add hs,
    n55b_a_res_half_sub hs⟩

end MockTheta.N55
