module

public import MockTheta.N76QRay
import Mathlib.Tactic

/-!
# v229 Lemma P296 (c): the ray inequality on `Γ_±`

`Re[e^{−iφ}(f(u) − v₀)] ≥ 0.01r` on `Γ₊ = P₊ + ωℝ₊` and `Γ₋ = P₋ − ωℝ₊` for `ψ₀ ≤ φ ≤ π/2`:

* the two directions `φ = ψ₀` and `φ = π/2` (`n76_q_ray_all`): on `[0, 6]` by the interval checks of
  `N76QRay` (four kernel-checked chains, 5, 5, 16 and 13 intervals), for `r ≥ 6` by convexity
  (`g″ ≥ 0` for `r ≥ 5`, where `|Im û| ≥ 4`, `n76_q_g2_tail`) from `g(6) ≥ 0.06`,
  `g(6) − g(5) ≥ 0.01`;
* every `φ ∈ [ψ₀, π/2]`: `e^{−iφ} = A e^{−iψ₀} + B e^{−iπ/2}` with `A, B ≥ 0`, `A + B ≥ 1`
  (`n76_q_dir_comb`).
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V189 MockTheta.N69 MockTheta.N71 MockTheta.N75 MockTheta.N52 QSeries.Ball
  QSeries.Ball.CBall

/-! ### The tail -/

lemma n76_q_exp4 : 54 ≤ Real.exp 4 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  nlinarith [pow_le_pow_left₀ (by norm_num) h.le 4]

/-- `Re[c(1 − S(w)/2)] ≥ 0` for `|c| = 1`, `Re c ≥ 0.36` and `|Im w| ≥ 4`. -/
lemma n76_q_g2_tail {c w : ℂ} (hcn : ‖c‖ = 1) (hc : 0.36 ≤ c.re) (hw : 4 ≤ |w.im|) :
    0 ≤ (c * (1 - n69_f_S w / 2)).re := by
  set z := cexp (I * w)
  have hzn : ‖z‖ = Real.exp (-w.im) := n69_f_norm_eI w
  have he4 := n76_q_exp4
  rcases le_or_gt 0 w.im with h0 | h0
  · rw [abs_of_nonneg h0] at hw
    have hz : ‖z‖ ≤ 1 / 54 := by
      rw [hzn]
      have h1 : Real.exp (-w.im) ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
      have h2 : Real.exp (-4) ≤ 1 / 54 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
      linarith
    have h1z : 53 / 54 ≤ ‖1 - z‖ := by
      have := norm_sub_norm_le (1 : ℂ) z; rw [norm_one] at this; linarith
    have hne : 1 - z ≠ 0 := fun h ↦ by rw [h, norm_zero] at h1z; linarith
    have key : c * (1 - n69_f_S w / 2) = c + c * z / (2 * (1 - z)) := by
      have : n69_f_S w = -z / (1 - z) := rfl
      rw [this]; field_simp; ring
    have hb : ‖c * z / (2 * (1 - z))‖ ≤ 1 / 100 := by
      rw [norm_div, norm_mul, norm_mul, hcn, one_mul,
        div_le_iff₀ (mul_pos (by norm_num) (by linarith))]
      norm_num; linarith
    have hre := (Complex.abs_re_le_norm (c * z / (2 * (1 - z)))).trans hb
    rw [abs_le] at hre
    rw [key, add_re]
    linarith [hre.1]
  · rw [abs_of_neg h0] at hw
    have hz : 54 ≤ ‖z‖ := by
      rw [hzn]; exact he4.trans (Real.exp_le_exp.2 (by linarith))
    have h1z : 53 ≤ ‖1 - z‖ := by
      have := norm_sub_norm_le z (1 : ℂ); rw [norm_one, norm_sub_rev] at this; linarith
    have hne : 1 - z ≠ 0 := fun h ↦ by rw [h, norm_zero] at h1z; linarith
    have key : c * (1 - n69_f_S w / 2) = c / 2 + c / (2 * (1 - z)) := by
      have : n69_f_S w = -z / (1 - z) := rfl
      rw [this]; field_simp; ring
    have hb : ‖c / (2 * (1 - z))‖ ≤ 1 / 100 := by
      rw [norm_div, norm_mul, hcn, div_le_iff₀ (mul_pos (by norm_num) (by linarith))]
      norm_num; linarith
    have hre := (Complex.abs_re_le_norm (c / (2 * (1 - z)))).trans hb
    rw [abs_le] at hre
    rw [key, add_re, div_ofNat_re]
    linarith [hre.1]

/-- Convexity beyond `6`. -/
lemma n76_q_ray_tail {e P d : ℂ} (him : ∀ r : ℝ, 0 ≤ r → (P + r * d).im ≠ 0)
    (h2 : ∀ r : ℝ, 5 ≤ r → 0 ≤ n76_q_g2 e P d r) (h6 : 0.06 ≤ n76_q_g e P d 6)
    (h56 : 0.01 ≤ n76_q_g e P d 6 - n76_q_g e P d 5) (r : ℝ) (hr : 6 ≤ r) :
    0.01 * r ≤ n76_q_g e P d r := by
  have hg : ∀ x : ℝ, 5 ≤ x → HasDerivAt (n76_q_g e P d) (n76_q_g1 e P d x) x :=
    fun x hx ↦ n76_q_hasDerivAt_g (him x (by linarith))
  have hg1 : ∀ x : ℝ, 5 ≤ x → HasDerivAt (n76_q_g1 e P d) (n76_q_g2 e P d x) x :=
    fun x hx ↦ n76_q_hasDerivAt_g1 (him x (by linarith))
  -- `g′` is monotone on `[5, ∞)`
  have hmono : MonotoneOn (n76_q_g1 e P d) (Ici 5) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := n76_q_g2 e P d) (convex_Ici 5)
      (fun x hx ↦ (hg1 x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Ici] at hx
      exact (hg1 x (le_of_lt hx)).hasDerivWithinAt
    · rw [interior_Ici] at hx
      exact h2 x (le_of_lt hx)
  obtain ⟨ξ, hξ, hξd⟩ := exists_hasDerivAt_eq_slope (n76_q_g e P d) (n76_q_g1 e P d)
    (by norm_num : (5 : ℝ) < 6)
    (fun x hx ↦ (hg x hx.1).continuousAt.continuousWithinAt) (fun x hx ↦ hg x (le_of_lt hx.1))
  have hξ1 : 0.01 ≤ n76_q_g1 e P d ξ := by rw [hξd]; norm_num; linarith
  -- `g − 0.01r` is monotone on `[6, ∞)`
  have hk : MonotoneOn (fun x ↦ n76_q_g e P d x - 0.01 * x) (Ici 6) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x ↦ n76_q_g1 e P d x - 0.01)
      (convex_Ici 6)
      (fun x hx ↦ ((hg x (by simp at hx; linarith)).fun_sub
        ((hasDerivAt_id' x).const_mul 0.01)).continuousAt.continuousWithinAt)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Ici] at hx
      have hx' : (6 : ℝ) < x := hx
      have := ((hg x (by linarith)).fun_sub ((hasDerivAt_id' x).const_mul 0.01)).hasDerivWithinAt
        (s := Ioi 6)
      convert this using 1 <;> first | exact interior_Ici | ring
    · rw [interior_Ici] at hx
      have hx' : (6 : ℝ) < x := hx
      have := hmono (show ξ ∈ Ici 5 from le_of_lt hξ.1) (show x ∈ Ici 5 by simp; linarith)
        (by linarith [hξ.2])
      change 0 ≤ n76_q_g1 e P d x - 0.01
      linarith
  have := hk (show (6 : ℝ) ∈ Ici 6 from le_rfl) (show r ∈ Ici 6 from hr) hr
  simp only at this
  linarith

/-! ### The two directions -/

/-- `g(r) ≥ 0.01r` for all `r ≥ 0` from the checks on `[0, 6]` and the tail. -/
theorem n76_q_ray_all {e P d : ℂ} {eB PB dB d2B : CBall} (he : Mem e eB) (hP : Mem P PB)
    (hd : Mem d dB) (hd2 : Mem (d ^ 2) d2B) (him : ∀ r : ℝ, 0 ≤ r → (P + r * d).im ≠ 0)
    (hfP : n76_o_fc P = n76_o_v0) (hen : ‖e‖ = 1) (hdn : ‖d‖ = 1) (hc : 0.36 ≤ (e * d ^ 2).re)
    (htail : ∀ r : ℝ, 5 ≤ r → 4 ≤ |(P + r * d + π / 2).im|)
    {b0 ρ0 : ℤ} {N0 : ℕ} (h1 : n76_q_rayFirst eB PB dB d2B n76_q_DR b0 ρ0 N0 = true)
    {L : List (ℤ × ℤ × ℕ)} (hL : L ≠ [])
    (h2 : n76_q_chain (n76_q_rayBox eB PB dB d2B n76_q_DR) b0 L = true)
    (hlast : n76_q_last b0 L = 6 * n76_q_DR)
    {ρ : ℤ} {N : ℕ} (h3 : n76_q_rayTwo eB PB dB n76_q_DR ρ N = true) (r : ℝ) (hr : 0 ≤ r) :
    0.01 * r ≤ n76_q_g e P d r := by
  have hD : (0 : ℤ) < n76_q_DR := by norm_num [n76_q_DR]
  have hD' : (0 : ℝ) < (n76_q_DR : ℝ) := by exact_mod_cast hD
  obtain ⟨t6, t56⟩ := n76_q_rayTwo_sound he hP hd hD h3
  rcases le_or_gt 6 r with h6 | h6
  · refine n76_q_ray_tail him (fun x hx ↦ ?_) t6 t56 r h6
    have hcn : ‖e * d ^ 2‖ = 1 := by rw [norm_mul, norm_pow, hen, hdn]; norm_num
    have := n76_q_g2_tail hcn hc (htail x hx)
    simp only [n76_q_g2, n76_q_F2]
    convert this using 2; ring
  rcases le_or_gt r ((b0 : ℝ) / n76_q_DR) with hb | hb
  · exact n76_q_rayFirst_sound he hP hd hd2 him hfP hD h1 r hr hb
  · refine n76_q_chain_sound' (P := fun x ↦ 0.01 * x ≤ n76_q_g e P d x)
      (fun a b p hh x hx1 hx2 ↦ n76_q_rayBox_sound he hP hd hd2 him hD hh x hx1 hx2) hL h2
      hb.le ?_
    rw [hlast]; push_cast; rw [mul_div_assoc, div_self hD'.ne']; linarith

/-! ### The certificates -/

/-- `ω²`. -/
def n76_q_om2B : CBall := mulH n76_q_omB n76_q_omB

lemma n76_q_mem_om2 : Mem (n76_nl_om ^ 2) n76_q_om2B := by
  rw [pow_two]; exact mem_mulH n76_q_mem_om n76_q_mem_om

lemma n76_q_mem_om2m : Mem ((-n76_nl_om) ^ 2) n76_q_om2B := by
  rw [neg_sq]; exact n76_q_mem_om2

/-- The chain on `Γ₊` (both directions). -/
def n76_q_LP : List (ℤ × ℤ × ℕ) := [(786432, 10056085952966830080, 56),
  (1835008, 6321393499765981184, 32), (3932160, 2497931496291000320, 18),
  (6291456, 390046095225587328, 10)]

/-- The chain on `Γ₋`, `φ = ψ₀`. -/
def n76_q_LMa : List (ℤ × ℤ × ℕ) := [(393216, 13886060686709030912, 120),
  (655360, 11009585872856989696, 66), (917504, 8728968124042572800, 45),
  (1179648, 6920776621318405120, 35), (1441792, 5487149038518276096, 28),
  (1966080, 4350495070689698304, 24), (2490368, 2734780850952891392, 18),
  (3014656, 1719120741957763584, 15), (3538944, 1080662873355211776, 13),
  (4063232, 679319504278906368, 11), (4587520, 427029560301738560, 10),
  (5111808, 268436642774549952, 9), (5636096, 168742960603603808, 8),
  (5963776, 106074145250624480, 8), (6291456, 79359600244568576, 8)]

/-- The chain on `Γ₋`, `φ = π/2`. -/
def n76_q_LMb : List (ℤ × ℤ × ℕ) := [(786432, 12364456217842778112, 85),
  (1310720, 7772466694632663040, 39), (1835008, 4885879126932849664, 26),
  (2359296, 3071330608500206080, 20), (2883584, 1930680533446428416, 16),
  (3407872, 1213652258642274816, 13), (3932160, 762918455074707200, 12),
  (4456448, 479581006863230528, 10), (4980736, 301471202531776832, 9),
  (5505024, 189508937750909216, 9), (5898240, 119127923174457040, 8),
  (6291456, 84101062931454960, 8)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- kernel evaluations of the ball arithmetic
lemma n76_q_certPa :
    n76_q_rayFirst n76_q_omcB n76_q_PpB n76_q_omB n76_q_om2B n76_q_DR 262144
      10056085952966830080 56 = true ∧
    n76_q_chain (n76_q_rayBox n76_q_omcB n76_q_PpB n76_q_omB n76_q_om2B n76_q_DR) 262144
      n76_q_LP = true ∧
    n76_q_rayTwo n76_q_omcB n76_q_PpB n76_q_omB n76_q_DR 122201236467598704 8 = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- kernel evaluations of the ball arithmetic
lemma n76_q_certPb :
    n76_q_rayFirst n76_gp_embB n76_q_PpB n76_q_omB n76_q_om2B n76_q_DR 262144
      10056085952966830080 56 = true ∧
    n76_q_chain (n76_q_rayBox n76_gp_embB n76_q_PpB n76_q_omB n76_q_om2B n76_q_DR) 262144
      n76_q_LP = true ∧
    n76_q_rayTwo n76_gp_embB n76_q_PpB n76_q_omB n76_q_DR 122201236467598704 8 = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- kernel evaluations of the ball arithmetic
lemma n76_q_certMa :
    n76_q_rayFirst n76_q_omcB n76_q_PmB (neg n76_q_omB) n76_q_om2B n76_q_DR 131072
      13886060686709030912 120 = true ∧
    n76_q_chain (n76_q_rayBox n76_q_omcB n76_q_PmB (neg n76_q_omB) n76_q_om2B n76_q_DR) 131072
      n76_q_LMa = true ∧
    n76_q_rayTwo n76_q_omcB n76_q_PmB (neg n76_q_omB) n76_q_DR 150252474279979712 8 = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- kernel evaluations of the ball arithmetic
lemma n76_q_certMb :
    n76_q_rayFirst n76_gp_embB n76_q_PmB (neg n76_q_omB) n76_q_om2B n76_q_DR 262144
      12364456217842778112 85 = true ∧
    n76_q_chain (n76_q_rayBox n76_gp_embB n76_q_PmB (neg n76_q_omB) n76_q_om2B n76_q_DR) 262144
      n76_q_LMb = true ∧
    n76_q_rayTwo n76_gp_embB n76_q_PmB (neg n76_q_omB) n76_q_DR 150252474279979712 8 = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

lemma n76_q_lastP : n76_q_last 262144 n76_q_LP = 6 * n76_q_DR := by decide +kernel
lemma n76_q_lastMa : n76_q_last 131072 n76_q_LMa = 6 * n76_q_DR := by decide +kernel
lemma n76_q_lastMb : n76_q_last 262144 n76_q_LMb = 6 * n76_q_DR := by decide +kernel

/-! ### The geometry of the rays -/

lemma n76_q_om_norm : ‖n76_nl_om‖ = 1 := by
  rw [n76_nl_om]; exact norm_exp_ofReal_mul_I _

lemma n76_q_om_im_sin : n76_nl_om.im = Real.sin n76_nl_psi := by
  rw [n76_nl_om, Complex.exp_ofReal_mul_I_im]

lemma n76_q_imP (r : ℝ) :
    (n76_o_Pp + r * n76_nl_om).im = n76_o_Pp.im + r * Real.sin n76_nl_psi := by
  simp [n76_q_om_im_sin]

lemma n76_q_imM (r : ℝ) :
    (n76_o_Pm + r * -n76_nl_om).im = n76_o_Pm.im - r * Real.sin n76_nl_psi := by
  simp [n76_q_om_im_sin]; ring

/-- `Re(e^{−iψ₀}ω²) = cos ψ₀` and `Re(e^{−iπ/2}ω²) = sin 2ψ₀`. -/
lemma n76_q_c_a : 0.36 ≤ (cexp (-((n76_nl_psi : ℂ) * I)) * n76_nl_om ^ 2).re := by
  have e : cexp (-((n76_nl_psi : ℂ) * I)) * n76_nl_om ^ 2 = n76_nl_om := by
    rw [n76_nl_om, pow_two, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  rw [e, n76_nl_om, Complex.exp_ofReal_mul_I_re]
  linarith [n76_q_cs_bounds.1]

lemma n76_q_c_b : 0.36 ≤ (cexp (-(((π / 2 : ℝ) : ℂ) * I)) * n76_nl_om ^ 2).re := by
  have e : cexp (-(((π / 2 : ℝ) : ℂ) * I)) * n76_nl_om ^ 2 =
      cexp (((2 * n76_nl_psi - π / 2 : ℝ) : ℂ) * I) := by
    rw [n76_nl_om, pow_two, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]; congr 1
    push_cast; ring
  rw [e, Complex.exp_ofReal_mul_I_re, Real.cos_sub_pi_div_two, Real.sin_two_mul]
  obtain ⟨c1, -, s1, -⟩ := n76_q_cs_bounds
  nlinarith

lemma n76_q_emn {x : ℝ} : ‖cexp (-((x : ℂ) * I))‖ = 1 := by
  rw [← neg_mul, ← ofReal_neg]; exact norm_exp_ofReal_mul_I _

end MockTheta.N76
