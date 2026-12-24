module

public import MockTheta.N71BVcl
public import MockTheta.N49Li2
import Mathlib.Tactic

/-!
# Ball arithmetic for `f_i(u) = A₁ − Φ_i(u)` on all of `G_i` (v212, v218)

With `û = u + π/2`, `i·e^{iu} = e^{iû}` and `f_i(u) = A₁ + u²/2 − ½Li₂(e^{iû})` (`Li₂ = Li2c`, the
continuation to `ℂ ∖ [1, ∞)`). On `G_i` the point `e^{iû}` lies outside the unit disc when
`Im u < 0`; there the reflection `Li₂(e^{iû}) = −Li₂(e^{−iû}) − π²/6 + (û − π)²/2`
(`N49.n49_Li2c_reflect`, valid for `0 < Re û < 2π`) is used. The power series is cut after `N`
terms with one of two tails:

* geometric, `ρ^{N+1}/((N + 1)²(1 − ρ))` for `|z| ≤ ρ < 1` (`Z6.z6_li2B`);
* summation by parts, `2/((N + 1)²|1 − z|)` for `|z| ≤ 1`, `z ≠ 1` (`n71_b_li2_tail_abel`), which
  works on the unit circle (the real axis of `u`).

`n71_b_fB uB mode N par` evaluates `f_i` on a ball (`mode` 0/1: direct with geometric/Abel tail,
`mode` 2/3: reflected), and `n71_b_cellOK` checks `|f_i| ≥ q/S` on a rectangle of the grid.
-/

@[expose] public section

open Complex Finset Metric Filter Topology

noncomputable section

namespace MockTheta.N71

open MockTheta.Ball MockTheta.Ball.B

/-! ### The tail of `Li₂` by summation by parts -/

lemma n71_b_abel_partial {z : ℂ} (hz : ‖z‖ ≤ 1) {c : ℕ → ℝ} (hc : Antitone c)
    (hc0 : ∀ k, 0 ≤ c k) (p K : ℕ) :
    ‖(1 - z) * ∑ k ∈ range (K + 1), z ^ (k + p) * c k‖ ≤ 2 * c 0 := by
  have key : ∀ K : ℕ, ‖(1 - z) * ∑ k ∈ range (K + 1), z ^ (k + p) * c k +
      z ^ (K + 1 + p) * c K‖ ≤ 2 * c 0 - c K := by
    intro K
    induction K with
    | zero =>
      have e : (1 - z) * ∑ k ∈ range (0 + 1), z ^ (k + p) * (c k : ℂ) +
          z ^ (0 + 1 + p) * c 0 = z ^ p * c 0 := by simp; ring
      rw [e, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hc0 0)]
      have := pow_le_one₀ (norm_nonneg z) hz (n := p)
      nlinarith [hc0 0]
    | succ K ih =>
      have e : (1 - z) * ∑ k ∈ range (K + 1 + 1), z ^ (k + p) * (c k : ℂ) +
          z ^ (K + 1 + 1 + p) * c (K + 1) = ((1 - z) * ∑ k ∈ range (K + 1), z ^ (k + p) * c k +
          z ^ (K + 1 + p) * c K) + z ^ (K + 1 + p) * ((c (K + 1) - c K : ℝ) : ℂ) := by
        rw [sum_range_succ]; push_cast; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by linarith [hc (Nat.le_succ K)])]
      have := pow_le_one₀ (norm_nonneg z) hz (n := K + 1 + p)
      have hd : 0 ≤ c K - c (K + 1) := by linarith [hc (Nat.le_succ K)]
      nlinarith
  have h1 := key K
  have h2 : ‖z ^ (K + 1 + p) * (c K : ℂ)‖ ≤ c K := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hc0 K)]
    have := pow_le_one₀ (norm_nonneg z) hz (n := K + 1 + p)
    nlinarith [hc0 K]
  have := norm_sub_le ((1 - z) * ∑ k ∈ range (K + 1), z ^ (k + p) * (c k : ℂ) +
    z ^ (K + 1 + p) * c K) (z ^ (K + 1 + p) * c K)
  rw [add_sub_cancel_right] at this
  linarith

lemma n71_b_summable_li2 {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable fun m : ℕ ↦ z ^ (m + 1) / ((m : ℂ) + 1) ^ 2 := by
  refine V189.summable_inv_sq1.of_norm_bounded fun m ↦ ?_
  rw [norm_div, norm_pow, norm_pow]
  have h1 : ‖(m : ℂ) + 1‖ = (m : ℝ) + 1 := by
    rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast; ring
  rw [h1]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hz) (by positivity)

/-- **Summation by parts**: `|Li₂(z) − Σ_{m<N} z^{m+1}/(m+1)²| ≤ 2/((N + 1)²|1 − z|)` for
`|z| ≤ 1`, `z ≠ 1`. -/
theorem n71_b_li2_tail_abel {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) (N : ℕ) :
    ‖V210.Li2 z - ∑ m ∈ range N, z ^ (m + 1) / ((m : ℂ) + 1) ^ 2‖ ≤
      2 / (((N : ℝ) + 1) ^ 2 * ‖1 - z‖) := by
  have hs := n71_b_summable_li2 hz
  set c : ℕ → ℝ := fun k ↦ 1 / (((k + N : ℕ) : ℝ) + 1) ^ 2 with hcdef
  have hc : Antitone c := fun a b hab ↦ by
    simp only [c]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hc0 : ∀ k, 0 ≤ c k := fun k ↦ by positivity
  have hterm : ∀ k, z ^ (k + N + 1) / (((k + N : ℕ) : ℂ) + 1) ^ 2 = z ^ (k + (N + 1)) * c k := by
    intro k; simp only [c]; push_cast; ring_nf
  rw [V210.Li2, ← hs.sum_add_tsum_nat_add N, add_sub_cancel_left]
  have hz1' : 0 < ‖1 - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hz1))
  have hc00 : c 0 = 1 / ((N : ℝ) + 1) ^ 2 := by simp [c]
  have aux : ∀ T : ℂ, HasSum (fun k : ℕ ↦ z ^ (k + (N + 1)) * (c k : ℂ)) T →
      ‖T‖ ≤ 2 / (((N : ℝ) + 1) ^ 2 * ‖1 - z‖) := by
    intro T hT
    have hlim : Tendsto (fun K : ℕ ↦ (1 - z) * ∑ k ∈ range (K + 1), z ^ (k + (N + 1)) *
        (c k : ℂ)) atTop (𝓝 ((1 - z) * T)) :=
      (hT.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul _
    have hb : ‖(1 - z) * T‖ ≤ 2 * c 0 :=
      le_of_tendsto' (continuous_norm.tendsto _ |>.comp hlim) fun K ↦
        n71_b_abel_partial hz hc hc0 (N + 1) K
    rw [norm_mul, hc00] at hb
    rw [le_div_iff₀ (by positivity)]
    calc ‖T‖ * (((N : ℝ) + 1) ^ 2 * ‖1 - z‖) = (‖1 - z‖ * ‖T‖) * ((N : ℝ) + 1) ^ 2 := by ring
      _ ≤ 2 * (1 / ((N : ℝ) + 1) ^ 2) * ((N : ℝ) + 1) ^ 2 := by gcongr
      _ = 2 := by field_simp
  exact aux _ ((((summable_nat_add_iff N).2 hs).hasSum).congr_fun fun k ↦ by
    rw [← hterm k])

/-- `Li₂(z)` on a ball with the tail of summation by parts; needs `|z| ≤ 1` (not checked) and
`|1 − z| ≥ m/S` (checked). -/
def n71_b_li2A (x : B) (N : ℕ) (m : ℤ) : Option B :=
  if 0 < m ∧ absGe (add one (neg x)) m = true then
    some ⟨(li2T x (nab x.re + nab x.im) N).2.re, (li2T x (nab x.re + nab x.im) N).2.im,
      (li2T x (nab x.re + nab x.im) N).2.rad + 2 * S * S / (((N : ℤ) + 1) ^ 2 * m) + 1⟩
  else none

lemma n71_b_mem_li2A {z : ℂ} {x y : B} (hz : Mem z x) (hz1 : ‖z‖ ≤ 1) {N : ℕ} {m : ℤ}
    (h : n71_b_li2A x N m = some y) : Mem (V210.Li2 z) y ∧ z ≠ 1 := by
  unfold n71_b_li2A at h
  split_ifs at h with hc
  cases h
  obtain ⟨hm, ha⟩ := hc
  have hS := S_pos
  have h1z := absGe_spec (mem_add mem_one (mem_neg hz)) ha
  rw [← sub_eq_add_neg] at h1z
  have hm' : (0 : ℝ) < (m : ℝ) / S := div_pos (by exact_mod_cast hm) hS
  have hne : z ≠ 1 := fun h ↦ by rw [h, sub_self, norm_zero] at h1z; linarith
  refine ⟨?_, hne⟩
  have ht := n71_b_li2_tail_abel hz1 hne N
  have hT := (mem_li2T hz (norm_c_le x) N).2
  have hN : (0 : ℤ) < ((N : ℤ) + 1) ^ 2 * m := by positivity
  obtain ⟨-, hq⟩ := fdiv_bounds (2 * S * S) (((N : ℤ) + 1) ^ 2 * m) hN
  have htail : 2 / (((N : ℝ) + 1) ^ 2 * ‖1 - z‖) ≤
      (((2 * S * S / (((N : ℤ) + 1) ^ 2 * m) : ℤ) : ℝ) + 1) / S := by
    have hN' : (0 : ℝ) < ((N : ℝ) + 1) ^ 2 := by positivity
    calc 2 / (((N : ℝ) + 1) ^ 2 * ‖1 - z‖) ≤ 2 / (((N : ℝ) + 1) ^ 2 * ((m : ℝ) / S)) := by
          gcongr
      _ = ((2 * S * S : ℤ) : ℝ) / ((((N : ℤ) + 1) ^ 2 * m : ℤ) : ℝ) / S := by
          push_cast; field_simp
      _ ≤ _ := by gcongr
  unfold Mem at hT ⊢
  rw [c_rad]
  calc ‖V210.Li2 z - (li2T x (nab x.re + nab x.im) N).2.c‖ ≤
        ‖V210.Li2 z - ∑ m ∈ range N, z ^ (m + 1) / ((m : ℂ) + 1) ^ 2‖ +
        ‖∑ m ∈ range N, z ^ (m + 1) / ((m : ℂ) + 1) ^ 2 -
          (li2T x (nab x.re + nab x.im) N).2.c‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (((2 * S * S / (((N : ℤ) + 1) ^ 2 * m) : ℤ) : ℝ) + 1) / S +
          ((li2T x (nab x.re + nab x.im) N).2.rad : ℝ) / S := add_le_add (ht.trans htail) hT
    _ = _ := by push_cast; ring

/-- A successful `z6_li2B` forces `|z| < 1`. -/
lemma n71_b_norm_of_li2B {z : ℂ} {x y : B} (hz : Mem z x) {ρ : ℤ} {N : ℕ}
    (h : Z6.z6_li2B x ρ N = some y) : ‖z‖ < 1 := by
  unfold Z6.z6_li2B at h
  split_ifs at h with hc
  obtain ⟨hr0, hr1, hr2, hr3⟩ := hc
  have hS := S_pos
  have hρS : (ρ : ℝ) < S := by exact_mod_cast hr2
  have hcn : ‖x.c‖ ≤ ((ρ - x.rad : ℤ) : ℝ) / S := by
    have hsq : ‖x.c‖ ^ 2 ≤ (((ρ - x.rad : ℤ) : ℝ) / S) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, div_pow]
      have : ((x.re ^ 2 + x.im ^ 2 : ℤ) : ℝ) ≤ ((ρ - x.rad) ^ 2 : ℤ) := by exact_mod_cast hr3
      push_cast at this
      simp only [c]
      rw [le_div_iff₀ (by positivity)]
      field_simp
      push_cast
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (div_nonneg (by
      exact_mod_cast sub_nonneg.2 hr1) hS.le) (by norm_num)).1 hsq
  have := norm_add_le (z - x.c) x.c
  rw [sub_add_cancel] at this
  unfold Mem at hz
  have e : ((ρ - x.rad : ℤ) : ℝ) / S + (x.rad : ℝ) / S = (ρ : ℝ) / S := by push_cast; ring
  have : (ρ : ℝ) / S < 1 := by rw [div_lt_one hS]; exact hρS
  linarith

/-! ### `f_i` on a ball -/

/-- `π/2`. -/
def n71_b_hpB : B := divInt piB 2

/-- `π²/12`. -/
def n71_b_p12B : B := divInt (mul piB piB) 12

lemma n71_b_mem_hp : Mem ((Real.pi / 2 : ℝ) : ℂ) n71_b_hpB := by
  have := mem_divInt mem_pi (d := 2) (by norm_num)
  have e : ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / ((2 : ℤ) : ℂ) := by push_cast; ring
  rw [e]; exact this

lemma n71_b_mem_p12 : Mem ((Real.pi : ℂ) ^ 2 / 12) n71_b_p12B := by
  have := mem_divInt (mem_mul mem_pi mem_pi) (d := 12) (by norm_num)
  have e : (Real.pi : ℂ) ^ 2 / 12 = (Real.pi : ℂ) * Real.pi / ((12 : ℤ) : ℂ) := by push_cast; ring
  rw [e]; exact this

/-- `Li₂` with the tail chosen by the parity of `mode`. -/
def n71_b_L (e : B) (mode N : ℕ) (par : ℤ) : Option B :=
  if mode % 2 = 0 then Z6.z6_li2B e par N else n71_b_li2A e N par

/-- `f_i` on the ball `uB`: modes `0, 1` direct, `2, 3` reflected. -/
def n71_b_fB (uB : B) (mode N : ℕ) (par : ℤ) : Option B :=
  let uh := add uB n71_b_hpB
  let base := add (mulI (divInt n71_b_VB 2)) (divInt (mul uB uB) 2)
  if mode < 2 then
    (expB8 (mulI uh)).bind fun e ↦ (n71_b_L e mode N par).map fun L ↦ add base (neg (divInt L 2))
  else
    (expB8 (neg (mulI uh))).bind fun e ↦ (n71_b_L e mode N par).map fun L ↦
      add (add (add base (divInt L 2)) n71_b_p12B)
        (neg (divInt (mul (add uh (neg piB)) (add uh (neg piB))) 4))

lemma n71_b_mem_L {z : ℂ} {e y : B} (hz : Mem z e) {mode N : ℕ} {par : ℤ}
    (h : n71_b_L e mode N par = some y) (h1 : mode % 2 = 1 → ‖z‖ ≤ 1) :
    Mem (V210.Li2 z) y ∧ ‖z‖ ≤ 1 ∧ z ≠ 1 := by
  unfold n71_b_L at h
  split_ifs at h with hm
  · have hn := n71_b_norm_of_li2B hz h
    exact ⟨Z6.z6_mem_li2B hz h, hn.le, fun h1 ↦ by rw [h1, norm_one] at hn; exact lt_irrefl _ hn⟩
  · have hz1 := h1 (by omega)
    obtain ⟨hm, hne⟩ := n71_b_mem_li2A hz hz1 h
    exact ⟨hm, hz1, hne⟩

/-- The reflection for `e^{iû}`, `0 < Re û < 2π`. -/
lemma n71_b_reflect {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 2 * Real.pi) :
    V189.Li2c (cexp (I * w)) = -V189.Li2c (cexp (-(I * w))) - (Real.pi : ℂ) ^ 2 / 6 +
      (w - Real.pi) ^ 2 / 2 := by
  have hw : |(I * (w - Real.pi)).im| < Real.pi := by
    simp only [mul_im, I_re, I_im, sub_re, ofReal_re, sub_im, ofReal_im, zero_mul, one_mul,
      zero_add, sub_zero]
    rw [abs_lt]; constructor <;> linarith
  have h := N49.n49_Li2c_reflect hw
  have e1 : -cexp (I * (w - Real.pi)) = cexp (I * w) := by
    rw [show I * (w - Real.pi) = I * w - Real.pi * I by ring, Complex.exp_sub,
      Complex.exp_pi_mul_I]; field_simp
  have e2 : -cexp (-(I * (w - Real.pi))) = cexp (-(I * w)) := by
    rw [show -(I * (w - Real.pi)) = -(I * w) + Real.pi * I by ring, Complex.exp_add,
      Complex.exp_pi_mul_I]; ring
  rw [e1, e2] at h
  linear_combination h + (-(w - Real.pi) ^ 2 / 2) * I_sq

theorem n71_b_mem_fB {u : ℂ} {uB y : B} (hu : Mem u uB) {mode N : ℕ} {par : ℤ}
    (h : n71_b_fB uB mode N par = some y) (h1 : mode = 1 → 0 ≤ u.im)
    (h3 : mode = 3 → u.im ≤ 0) (hm3 : mode ≤ 3)
    (hs : 2 ≤ mode → -(Real.pi / 2) < u.re ∧ u.re < 3 * Real.pi / 2) :
    Mem (n71_fi u) y := by
  set w := u + ((Real.pi / 2 : ℝ) : ℂ) with hw
  have hwB : Mem w (add uB n71_b_hpB) := mem_add hu n71_b_mem_hp
  have hIu : I * cexp (I * u) = cexp (I * w) := by
    rw [V211.I_mul_cexp, hw]; push_cast; ring
  have hA : Mem (V211.A1 + u ^ 2 / 2)
      (add (mulI (divInt n71_b_VB 2)) (divInt (mul uB uB) 2)) := by
    have := mem_add (mem_mulI (mem_divInt n71_b_mem_VB (d := 2) (by norm_num)))
      (mem_divInt (mem_mul hu hu) (d := 2) (by norm_num))
    convert this using 1
    simp only [V211.A1]; push_cast; ring
  unfold n71_b_fB at h
  simp only at h
  split_ifs at h with hm
  · obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 h
    have hE := mem_expB8 (mem_mulI hwB) he
    have hn : mode % 2 = 1 → ‖cexp (I * w)‖ ≤ 1 := fun hm1 ↦ by
      have : mode = 1 := by omega
      rw [Complex.norm_exp]
      simp only [mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, hw, add_im, ofReal_im,
        add_zero]
      exact Real.exp_le_one_iff.2 (by linarith [h1 this])
    obtain ⟨hLm, hz1, hne⟩ := n71_b_mem_L hE hL hn
    have hc := V189.Li2c_eq_Li2 hz1 hne
    have := mem_add hA (mem_neg (mem_divInt hLm (d := 2) (by norm_num)))
    convert this using 1
    simp only [n71_fi, V189.PhiIc, hIu, hc]
    push_cast; ring
  · obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 h
    have hE := mem_expB8 (mem_neg (mem_mulI hwB)) he
    have hn : mode % 2 = 1 → ‖cexp (-(I * w))‖ ≤ 1 := fun hm1 ↦ by
      have : mode = 3 ∨ 4 ≤ mode := by omega
      rcases this with h3' | h4
      · rw [Complex.norm_exp]
        simp only [neg_re, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, hw, add_im,
          ofReal_im, add_zero, neg_neg]
        exact Real.exp_le_one_iff.2 (h3 h3')
      · omega
    obtain ⟨hLm, hz1, hne⟩ := n71_b_mem_L hE hL hn
    have hc := V189.Li2c_eq_Li2 hz1 hne
    obtain ⟨hs1, hs2⟩ := hs (by omega)
    have hr := n71_b_reflect (w := w) (by simp [hw]; linarith) (by simp [hw]; linarith)
    have hwπ : Mem (w - Real.pi) (add (add uB n71_b_hpB) (neg piB)) := by
      have := mem_add hwB (mem_neg mem_pi); rwa [← sub_eq_add_neg] at this
    have := mem_add (mem_add (mem_add hA (mem_divInt hLm (d := 2) (by norm_num)))
      n71_b_mem_p12) (mem_neg (mem_divInt (mem_mul hwπ hwπ) (d := 4) (by norm_num)))
    convert this using 1
    simp only [n71_fi, V189.PhiIc, hIu, hr, hc]
    ring

end MockTheta.N71
