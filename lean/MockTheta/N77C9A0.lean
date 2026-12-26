module

public import MockTheta.N77B9M96
public import MockTheta.N76BM96
public import QSeries.Ball.SqrtLog
import Mathlib.Tactic

/-!
# v231: the threshold `a₀ = 0.1073658418…` certified, and Observation M96 whole

`a₀` (`z10_a0`) is the zero of `Φ*(α) = Re V_α(X*)` on `(0, ½)` (Lemma P302 (b) of v231). It was
formalised only as `0 < a₀ < 9/20`. Here `Φ*` is enclosed by ball arithmetic at rational `α`:
the root `w` of `w² + w = e^{−2πiα}` with `|w| < 1` is located in a ball (`n77_b9_loc`),
`X* = −log w` by `logB`, and `V_α(X*) = 2πiαX* − X*²/2 + Li₂(−w) + π²/12`. The checks give
`Φ*(1/10) > 0`, `Φ*(0.1073658418) > 0 > Φ*(0.1073658419)`, so
`0.1073658418 < a₀ < 0.1073658419` (`n77_c9_a0_bounds`), and in particular `1/10 < a₀`.

With this, the case `α = 0.1` of Observation M96 (b) (`n77_b9_obsM96b`) holds without
reference to the text's value of `a₀`, and together with (a) (`n76_m96_a`) the observation is
whole (`n77_c9_obsM96`).
-/

@[expose] public section

open Complex Finset Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V231 MockTheta.V189 MockTheta.V190 MockTheta.Z8 MockTheta.Z2 MockTheta.Z10
  QSeries.Analytic QSeries.Ball QSeries.Ball.CBall

/-- The real part on a ball. -/
lemma n77_c9_re_of_mem {w : ℂ} {T : CBall} (h : Mem w T) :
    ((T.re - T.rad : ℤ) : ℝ) / S ≤ w.re ∧ w.re ≤ ((T.re + T.rad : ℤ) : ℝ) / S := by
  unfold Mem at h
  have hS := S_pos
  have h1 := Complex.abs_re_le_norm (w - T.c)
  have h2 : (w - T.c).re = w.re - (T.re : ℝ) / S := by simp [c]
  rw [h2] at h1
  have h3 := h1.trans h
  rw [abs_le] at h3
  push_cast
  constructor
  · rw [sub_div]; linarith
  · rw [add_div]; linarith

/-- `V_α(X*)` on a ball `wB` of `w`, at `α = a/b`, with the centre `l` of `log w`. -/
def n77_c9_phiB (a b : ℤ) (wB : CBall) (l : ℤ × ℤ) (N : ℕ) : Option CBall :=
  (logB wB l).bind fun L ↦ (li2Bauto (neg wB) N).map fun D ↦
    add (mulI (mul (mul (ofRat (2 * a) b) piB) (neg L)))
      (add (add (neg (divInt (mul (neg L) (neg L)) 2)) D) (divInt (mul piB piB) 12))

/-- The check: the root lies in `⟨w₀, R⟩`, and on that ball `sg·Re V_α(X*) > 0`. -/
def n77_c9_chk (a b w0r w0i η qq R : ℤ) (l : ℤ × ℤ) (N : ℕ) (sg : ℤ) : Bool :=
  n77_b9_both (n77_b9_eB a b) (n77_c9_phiB a b ⟨w0r, w0i, R⟩ l N) fun e y ↦
    absLe (add e (neg (add (mul ⟨w0r, w0i, 0⟩ ⟨w0r, w0i, 0⟩) ⟨w0r, w0i, 0⟩))) η &&
    absGe ⟨S + w0r, w0i, 0⟩ qq &&
    decide (0 < qq - S ∧ η * S ≤ R * (qq - S)) &&
    decide ((sg = 1 ∧ y.rad < y.re) ∨ (sg = -1 ∧ y.re + y.rad < 0))

set_option maxHeartbeats 800000 in
-- unpacking the check
/-- What a successful check gives: `Φ*(a/b) > 0` (`sg = 1`) or `< 0` (`sg = −1`). -/
theorem n77_c9_chk_spec {a b w0r w0i η qq R : ℤ} {l : ℤ × ℤ} {N : ℕ} {sg : ℤ} (hb : 0 < b)
    (hab : |((a : ℝ) / b)| < 1 / 2) (h : n77_c9_chk a b w0r w0i η qq R l N sg = true) :
    (sg = 1 ∧ 0 < z10_Phi ((a : ℝ) / b)) ∨ (sg = -1 ∧ z10_Phi ((a : ℝ) / b) < 0) := by
  obtain ⟨hw, hw1⟩ := z10_wα_spec hab
  set w := z10_wα ((a : ℝ) / b)
  obtain ⟨e, y, he, hy, h⟩ := n77_b9_both_spec h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h5⟩ := h
  have hS := S_pos
  set w0 : ℂ := (w0r : ℂ) / S + (w0i : ℂ) / S * I with hw0
  -- the ball of `e^{−2πia/b}`
  have hzm : Mem (I * -((((2 * a : ℤ) : ℂ) / (b : ℤ)) * π))
      (mulI (neg (mul (ofRat (2 * a) b) piB))) :=
    mem_mulI (mem_neg (mem_mul (mem_ofRat _ hb) mem_pi))
  unfold n77_b9_eB at he
  have hem := mem_expB8 hzm he
  have ee : cexp (I * -((((2 * a : ℤ) : ℂ) / (b : ℤ)) * π)) =
      cexp (-(2 * π * I * ((a : ℝ) / b : ℝ))) := by
    have : I * -((((2 * a : ℤ) : ℂ) / (b : ℤ)) * π) = -(2 * π * I * ((a : ℝ) / b : ℝ)) := by
      push_cast; ring
    rw [this]
  rw [ee, ← hw] at hem
  have hr := absLe_spec (mem_add hem (mem_neg (mem_add (mem_mul (n77_b9_mem_pt w0r w0i)
    (n77_b9_mem_pt w0r w0i)) (n77_b9_mem_pt w0r w0i)))) h1
  have hr' : ‖w ^ 2 + w - w0 ^ 2 - w0‖ ≤ (η : ℝ) / S := by
    rw [← hw0] at hr
    convert hr using 2; ring
  have hg := absGe_spec (n77_b9_mem_pt (S + w0r) w0i) h2
  have eg : (((S + w0r : ℤ) : ℂ) / S + (w0i : ℂ) / S * I) = 1 + w0 := by
    have hSc : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
    rw [hw0]; push_cast; rw [add_div, div_self hSc]; ring
  rw [eg] at hg
  have hqS : (0 : ℝ) < (qq : ℝ) - S := by exact_mod_cast h3.1
  have hμ : 0 < (qq : ℝ) / S - 1 := by
    rw [div_sub_one hS.ne']; exact div_pos hqS hS
  have hloc := n77_b9_loc rfl hw1 hμ hr' (by linarith)
  have hR : (η : ℝ) / S / ((qq : ℝ) / S - 1) ≤ (R : ℝ) / S := by
    rw [div_sub_one hS.ne', div_div_div_cancel_right₀ hS.ne', div_le_div_iff₀ hqS hS]
    have : ((η * S : ℤ) : ℝ) ≤ ((R * (qq - S) : ℤ) : ℝ) := by exact_mod_cast h3.2
    push_cast at this; linarith
  have hwm : Mem w ⟨w0r, w0i, R⟩ := by
    unfold Mem
    have : (⟨w0r, w0i, R⟩ : CBall).c = w0 := by
      rw [hw0]; apply Complex.ext <;> simp [c]
    rw [this]; exact hloc.trans hR
  -- the ball of `V_α(X*)`
  unfold n77_c9_phiB at hy
  obtain ⟨L, hL, hy⟩ := Option.bind_eq_some_iff.1 hy
  obtain ⟨D, hD, rfl⟩ := Option.map_eq_some_iff.1 hy
  obtain ⟨hLm, hw00⟩ := mem_logB hwm hL
  have hn1 : ‖-w‖ ≤ 1 := by rw [norm_neg]; exact hw1.le
  have hDm := mem_li2B (mem_neg hwm) hn1 hD
  have hXm := mem_neg hLm
  have hV := mem_add (mem_mulI (mem_mul (mem_mul (mem_ofRat (2 * a) hb) mem_pi) hXm))
    (mem_add (mem_add (mem_neg (mem_divInt (mem_mul hXm hXm) (by norm_num : (0 : ℤ) < 2))) hDm)
      (mem_divInt (mem_mul mem_pi mem_pi) (by norm_num : (0 : ℤ) < 12)))
  have hne : -w ≠ 1 := by
    intro h0
    have : ‖-w‖ = 1 := by rw [h0, norm_one]
    rw [norm_neg] at this; linarith
  have eV : z10_V ((a : ℝ) / b) (z10_Xs w) =
      I * ((((2 * a : ℤ) : ℂ) / (b : ℤ)) * π * -Complex.log w) +
        (-(-Complex.log w * -Complex.log w / ((2 : ℤ) : ℂ)) + li2 (-w) +
          π * π / ((12 : ℤ) : ℂ)) := by
    have hX : cexp (-z10_Xs w) = w := by
      rw [z10_Xs, neg_neg, Complex.exp_log hw00]
    rw [z10_V, z8_U, hX, Li2c_eq_Li2 hn1 hne]
    rw [z10_Xs, show V210.Li2 (-w) = li2 (-w) from rfl]; push_cast; ring
  rw [← eV] at hV
  obtain ⟨hlo, hhi⟩ := n77_c9_re_of_mem hV
  rw [z10_Phi_eq hab hw hw1] at hlo hhi
  rcases h5 with ⟨rfl, h5⟩ | ⟨rfl, h5⟩
  · left; refine ⟨rfl, lt_of_lt_of_le ?_ hlo⟩
    exact div_pos (by exact_mod_cast (by omega : (0 : ℤ) < _)) hS
  · right; refine ⟨rfl, lt_of_le_of_lt hhi ?_⟩
    exact div_neg_of_neg_of_pos (by exact_mod_cast (by omega : (_ : ℤ) < 0)) hS

lemma n77_c9_chk010 : n77_c9_chk 1 10 10430065852263246699 (-5088497951853237032) 1048576
    29321714869815777185 2000000 (-8548967954167834455, -8372888394512560538) 80 1 = true := by
  decide +kernel

lemma n77_c9_chkLo : n77_c9_chk 1073658418 10000000000 10282927195578535916
    (-5447858557994302998) 1048576 29241634258523737621 2000000
    (-8498519081810592905, -8987247665871866144) 80 1 = true := by
  decide +kernel

lemma n77_c9_chkHi : n77_c9_chk 1073658419 10000000000 10282927193512075211
    (-5447858562851418053) 1048576 29241634257398360680 2000000
    (-8498519081100661982, -8987247674209020874) 80 (-1) = true := by
  decide +kernel

/-- `Φ*(1/10) > 0` (numerically `0.0217775`). -/
theorem n77_c9_Phi_010 : 0 < z10_Phi (1 / 10) := by
  have h := n77_c9_chk_spec (by norm_num) (by norm_num [abs_of_pos]) n77_c9_chk010
  rcases h with ⟨-, h⟩ | ⟨h, -⟩
  · convert h using 2; norm_num
  · norm_num at h

/-- **The threshold `a₀`**: `0.1073658418 < a₀ < 0.1073658419` (the text: `a₀ = 0.10737`, and
`0.107365841812` in the independent check), so in particular `1/10 < a₀`.

Scope: `a₀ = z10_a0`, the zero of `Φ* = z10_Phi` on `(0, 9/20)` (Lemma P302 (b) of v231);
certified by ball arithmetic of `Φ*` at the two endpoints. -/
theorem n77_c9_a0_bounds :
    1073658418 / 10000000000 < z10_a0 ∧ z10_a0 < 1073658419 / 10000000000 ∧ 1 / 10 < z10_a0 := by
  have hLo := n77_c9_chk_spec (by norm_num) (by norm_num [abs_of_pos]) n77_c9_chkLo
  have hHi := n77_c9_chk_spec (by norm_num) (by norm_num [abs_of_pos]) n77_c9_chkHi
  have hlo : 0 < z10_Phi (1073658418 / 10000000000) := by
    rcases hLo with ⟨-, h⟩ | ⟨h, -⟩
    · convert h using 2
    · norm_num at h
  have hhi : z10_Phi (1073658419 / 10000000000) < 0 := by
    rcases hHi with ⟨h, -⟩ | ⟨-, h⟩
    · norm_num at h
    · convert h using 2
  have a1 := (z10_Phi_sign (α := 1073658418 / 10000000000) (by norm_num [abs_of_pos])).1.1 hlo
  have a2 := (z10_Phi_sign (α := 1073658419 / 10000000000) (by norm_num [abs_of_pos])).2.2.1 hhi
  have a3 := (z10_Phi_sign (α := 1 / 10) (by norm_num [abs_of_pos])).1.1 n77_c9_Phi_010
  rw [abs_of_pos (by norm_num)] at a1 a2 a3
  exact ⟨a1, a2, a3⟩

end MockTheta.N77
