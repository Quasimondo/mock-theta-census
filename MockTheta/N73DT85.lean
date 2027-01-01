module

public import MockTheta.N27T84
public import MockTheta.N20T80
public import MockTheta.N26P53
import Mathlib.Tactic

/-!
# v84 Theorem 85: which combinations of the three sums solve the law; the cusp 1

For `Im u > 0`, `R = e^{πiu}`, `R̃ = e^{−πi/u}`, the lattice vectors
`𝐠_ν(t) = (g_ν(−1), g_ν(−1/t²))` of the sums of v81 (`MockTheta.N26.n26_t84_gvec`) and the
combination `λ₁𝐠₋₁ + λ₂𝐠_t + λ₃𝐠_{−t}` (`n73d_gcomb`):

* `n73d_theorem85_a`: for `λ₁ + λ₂ + λ₃ = 1` the combination solves the law of the pair,
  `N = 𝐠(R) − M·𝐠(R̃)`, iff `λ₁ = λ₂`, and then its free component is `W − ¼λ₃s^h`;
* `n73d_theorem85_b_ident`: `W_{[½]} − W = ¼Π⁶J_B = −(W_{[u/2]} − W)`, `W_{[½+u/2]} − W = −¼s^h`;
* `n73d_theorem85_b_cusp`: at the cusp `1` (`u = 1 − 1/w`, `p = e^{πiw}`) the first is
  `2p·s^h·(1 + O(p²))`.

Proof of (a) as in v84, but with the laws `e(R) = −ρ₊e(R̃)`, `s^h(R) = ρ₊s^h(R̃)` read off from
the law of `ε` (Theorem 84 of v84 at `β = ½`, `½ + u/2`), so Theorem 53 of v67 is not needed.
-/

@[expose] public section

open Complex Filter Topology
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

open MockTheta.N14 MockTheta.N18 MockTheta.N20 MockTheta.N26 MockTheta.N27 QSeries.Modular

/-- The combination `λ₁𝐠₋₁ + λ₂𝐠_t + λ₃𝐠_{−t}` of the lattice vectors at the nome `t`. -/
def n73d_gcomb (l1 l2 l3 t : ℂ) : ℂ × ℂ :=
  l1 • n26_t84_gvec t (-1) + l2 • n26_t84_gvec t t + l3 • n26_t84_gvec t (-t)

/-- `e(t) = ⅛Π⁶J`. -/
def n73d_e (t : ℂ) : ℂ := qPochhammerInf (-t) (t ^ 2) ^ 6 * qPochhammerInf (t ^ 2) (t ^ 2) / 8

variable {t : ℂ}

lemma n73d_dir_ne (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    (∀ k : ℤ, (-1 : ℂ) ≠ (t ^ 2) ^ k) ∧ (∀ k : ℤ, t ≠ (t ^ 2) ^ k) ∧
      ∀ k : ℤ, -t ≠ (t ^ 2) ^ k := by
  have hn0 : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have hn1 : ‖t‖ ≠ 1 := ht.ne
  have hinj := zpow_right_injective₀ hn0 hn1
  have hnorm : ∀ k : ℤ, ‖(t ^ 2) ^ k‖ = ‖t‖ ^ (2 * k) := fun k ↦ by
    rw [norm_zpow, norm_pow, ← zpow_natCast, ← zpow_mul]; norm_cast
  refine ⟨fun k h ↦ ?_, fun k h ↦ ?_, fun k h ↦ ?_⟩
  · have h1 := congrArg norm h
    rw [hnorm, norm_neg, norm_one, ← zpow_zero ‖t‖] at h1
    have hk : 0 = 2 * k := hinj h1
    have : k = 0 := by omega
    rw [this, zpow_zero] at h; norm_num at h
  · have h1 := congrArg norm h
    rw [hnorm, ← zpow_one ‖t‖, ← zpow_mul, one_mul] at h1
    have := hinj h1; omega
  · have h1 := congrArg norm h
    rw [hnorm, norm_neg, ← zpow_one ‖t‖, ← zpow_mul, one_mul] at h1
    have := hinj h1; omega

lemma n73d_Vp_ne (ht0 : t ≠ 0) (ht : ‖t‖ < 1) : n20_Vp t ≠ 0 := by
  intro h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [n20_Vp, Prod.fst_zero, Prod.snd_zero, mul_eq_zero, ht0, false_or] at h1 h2
  have hw := n20_wronskian ht0 ht
  rw [h1, h2] at hw
  norm_num at hw

lemma n73d_e_ne (ht : ‖t‖ < 1) : n73d_e t ≠ 0 := by
  have hq := n18_norm_sq_lt ht
  have hJ : qPochhammerInf (t ^ 2) (t ^ 2) ≠ 0 := V76C.qinf_ne hq hq
  unfold n73d_e
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (n18_Pi_ne_zero ht)) hJ) (by norm_num)

/-- The three lattice vectors: `𝐠₋₁ = G + e·V₊`, `𝐠_t = G − e·V₊`, `𝐠_{−t} = G − ⅛s^h·V₊`. -/
lemma n73d_gvecs (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    n26_t84_gvec t (-1) = n20_G t + n73d_e t • n20_Vp t ∧
      n26_t84_gvec t t = n20_G t + (-n73d_e t) • n20_Vp t ∧
      n26_t84_gvec t (-t) = n20_G t + (-(n18_sh t / 8)) • n20_Vp t := by
  obtain ⟨d1, d2, d3⟩ := n73d_dir_ne ht0 ht
  obtain ⟨-, ⟨e1, e2, e3⟩, -, -⟩ := n20_theorem80 ht0 ht
  refine ⟨?_, ?_, ?_⟩
  · rw [n26_t84_gvec, n20_g_pair_eq ht0 ht (by norm_num) d1, e1, n73d_e]
  · rw [n26_t84_gvec, n20_g_pair_eq ht0 ht ht0 d2, e2, n73d_e]
  · rw [n26_t84_gvec, n20_g_pair_eq ht0 ht (neg_ne_zero.mpr ht0) d3, e3]

/-- The combination is `G + σ·V₊`, `σ = (λ₁ − λ₂)e − ⅛λ₃s^h`, if `λ₁ + λ₂ + λ₃ = 1`. -/
lemma n73d_gcomb_eq (ht0 : t ≠ 0) (ht : ‖t‖ < 1) {l1 l2 l3 : ℂ} (hl : l1 + l2 + l3 = 1) :
    n73d_gcomb l1 l2 l3 t =
      n20_G t + ((l1 - l2) * n73d_e t - l3 * (n18_sh t / 8)) • n20_Vp t := by
  obtain ⟨g1, g2, g3⟩ := n73d_gvecs ht0 ht
  rw [n73d_gcomb, g1, g2, g3]
  have hG : n20_G t = (l1 + l2 + l3) • n20_G t := by rw [hl, one_smul]
  conv_rhs => rw [hG]
  module

lemma n73d_beta_half {u : ℂ} (hu : 0 < u.im) : ∀ m k : ℤ, (1 / 2 : ℂ) ≠ m + k * u := by
  intro m k h
  have him := congrArg Complex.im h
  simp at him
  rcases him with h0 | h0
  · subst h0
    have hre := congrArg Complex.re h
    simp at hre
    have : (2 : ℝ) * m = 1 := by linarith
    have h2 : (2 : ℤ) * m = 1 := by exact_mod_cast this
    omega
  · linarith

lemma n73d_beta_half_add {u : ℂ} (hu : 0 < u.im) :
    ∀ m k : ℤ, (1 / 2 + u / 2 : ℂ) ≠ m + k * u := by
  intro m k h
  have him := congrArg Complex.im h
  simp at him
  have : ((1 : ℝ) / 2 - k) * u.im = 0 := by linarith
  rcases mul_eq_zero.mp this with h0 | h0
  · have h2 : (2 : ℝ) * k = 1 := by linarith
    have h3 : (2 : ℤ) * k = 1 := by exact_mod_cast h2
    omega
  · linarith

/-- The laws `e(R) = −ρ₊·e(R̃)` and `s^h(R) = ρ₊·s^h(R̃)`, from the law of `ε`. -/
lemma n73d_e_sh_law {u : ℂ} (hu : 0 < u.im) :
    n73d_e (cexp (π * I * u)) = -(n26_t84_rho u * n73d_e (cexp (-(π * I) / u))) ∧
      n18_sh (cexp (π * I * u)) = n26_t84_rho u * n18_sh (cexp (-(π * I) / u)) := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hR : ‖cexp (π * I * u)‖ < 1 := by
    rw [n26_t84_exp_eq]; exact norm_qOf_lt_one (im_half_pos hu)
  have hRt : ‖cexp (-(π * I) / u)‖ < 1 := by
    rw [n26_t84_exp_inv_eq]; exact norm_qOf_lt_one (im_half_pos (im_neg_inv_pos hu))
  set R := cexp (π * I * u)
  set Rt := cexp (-(π * I) / u)
  have hR0 : R ≠ 0 := Complex.exp_ne_zero _
  have hRt0 : Rt ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨-, ⟨a1, a2, a3⟩, -, -⟩ := n20_theorem80 hR0 hR
  obtain ⟨-, ⟨b1, b2, b3⟩, -, -⟩ := n20_theorem80 hRt0 hRt
  have h1 := n26_theorem84_eps hu (n73d_beta_half hu)
  have h2 := n26_theorem84_eps hu (n73d_beta_half_add hu)
  have c1 : cexp (2 * π * I * (1 / 2)) = -1 := by
    rw [show 2 * π * I * (1 / 2 : ℂ) = π * I by ring, Complex.exp_pi_mul_I]
  have c2 : cexp (-(2 * π * I * (1 / 2)) / u) = Rt := by congr 1; field_simp
  have c3 : cexp (2 * π * I * (1 / 2 + u / 2)) = -R := by
    rw [show 2 * π * I * (1 / 2 + u / 2 : ℂ) = π * I + π * I * u by ring, Complex.exp_add,
      Complex.exp_pi_mul_I]; ring
  have c4 : cexp (-(2 * π * I * (1 / 2 + u / 2)) / u) = -Rt := by
    rw [show -(2 * π * I * (1 / 2 + u / 2 : ℂ)) / u = -(π * I) / u + -(π * I) by field_simp; ring,
      Complex.exp_add, Complex.exp_neg (π * I), Complex.exp_pi_mul_I]; ring
  rw [c1, c2, a1, b2] at h1
  rw [c3, c4, a3, b3] at h2
  refine ⟨?_, ?_⟩
  · rw [n73d_e, n73d_e]; linear_combination h1
  · linear_combination (-8) * h2

/-- **Theorem 85 (a)** (v84): let `Im u > 0`, `R = e^{πiu}`, `R̃ = e^{−πi/u}` and
`λ₁ + λ₂ + λ₃ = 1`. Then `λ₁𝐠₋₁ + λ₂𝐠_R + λ₃𝐠_{−R}` solves the law of the pair iff `λ₁ = λ₂`,
and then its free component is `W − ¼λ₃·s^h`.

Scope: `𝐠_ν(t) = (g_ν(−1), g_ν(−1/t²))` is `n26_t84_gvec t ν`, the combination at the nome `t`
is `n73d_gcomb λ₁ λ₂ λ₃ t` (directions `−1`, `t`, `−t`); "solves the law" is
`N = 𝐠(R) − M·𝐠(R̃)` with `N`, `M` the kernel integrals and the matrix of state integrals
at `τ = −u` (`n27_N (−u)`, `n27_M (−u)`, as in `n27_theorem84`). "Free component `W₁`" is the
decomposition `𝐠(t) = ½𝔱·V₋ + ½W₁·V₊`, stated for every `0 < |t| < 1`. Theorem 53 of v67 is
not used: the laws of `⅛Π⁶J_B` and `s^h` come from the law of `ε` (Theorem 84).
[formalises: v84 Theorem 85 (a)] -/
theorem n73d_theorem85_a {u : ℂ} (hu : 0 < u.im) {l1 l2 l3 : ℂ} (hl : l1 + l2 + l3 = 1) :
    (n27_N (-u) = n73d_gcomb l1 l2 l3 (cexp (π * I * u)) -
        n27_M (-u) (n73d_gcomb l1 l2 l3 (cexp (-(π * I) / u))) ↔ l1 = l2) ∧
    (l1 = l2 → ∀ t : ℂ, t ≠ 0 → ‖t‖ < 1 →
      n73d_gcomb l1 l2 l3 t =
        (1 / 2 * n20_frt t) • n20_Vm t + (1 / 2 * (n18_W t - l3 / 4 * n18_sh t)) • n20_Vp t) := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hR : ‖cexp (π * I * u)‖ < 1 := by
    rw [n26_t84_exp_eq]; exact norm_qOf_lt_one (im_half_pos hu)
  have hRt : ‖cexp (-(π * I) / u)‖ < 1 := by
    rw [n26_t84_exp_inv_eq]; exact norm_qOf_lt_one (im_half_pos (im_neg_inv_pos hu))
  set R := cexp (π * I * u)
  set Rt := cexp (-(π * I) / u)
  have hR0 : R ≠ 0 := Complex.exp_ne_zero _
  have hRt0 : Rt ≠ 0 := Complex.exp_ne_zero _
  refine ⟨?_, fun h12 t ht0 ht ↦ ?_⟩
  · obtain ⟨he, hs⟩ := n73d_e_sh_law hu
    rw [n73d_gcomb_eq hR0 hR hl, n73d_gcomb_eq hRt0 hRt hl, map_add, map_smul, n27_Vp_neg hu,
      n27_law_neg hu]
    set ρ := n26_t84_rho u
    have hσ : ((l1 - l2) * n73d_e R - l3 * (n18_sh R / 8)) -
        ρ * ((l1 - l2) * n73d_e Rt - l3 * (n18_sh Rt / 8)) = 2 * (l1 - l2) * n73d_e R := by
      rw [he, hs]; ring
    have key : n20_G R - n27_M (-u) (n20_G Rt) = n20_G R +
          ((l1 - l2) * n73d_e R - l3 * (n18_sh R / 8)) • n20_Vp R -
        (n27_M (-u) (n20_G Rt) +
          ((l1 - l2) * n73d_e Rt - l3 * (n18_sh Rt / 8)) • ρ • n20_Vp R) ↔
        (2 * (l1 - l2) * n73d_e R) • n20_Vp R = 0 := by
      have hYX : n20_G R + ((l1 - l2) * n73d_e R - l3 * (n18_sh R / 8)) • n20_Vp R -
          (n27_M (-u) (n20_G Rt) +
            ((l1 - l2) * n73d_e Rt - l3 * (n18_sh Rt / 8)) • ρ • n20_Vp R) -
          (n20_G R - n27_M (-u) (n20_G Rt)) =
          (((l1 - l2) * n73d_e R - l3 * (n18_sh R / 8)) -
            ρ * ((l1 - l2) * n73d_e Rt - l3 * (n18_sh Rt / 8))) • n20_Vp R := by module
      rw [eq_comm, ← sub_eq_zero, hYX, hσ]
    rw [key, smul_eq_zero, or_iff_left (n73d_Vp_ne hR0 hR)]
    have hE := n73d_e_ne hR
    constructor
    · intro h
      have : l1 - l2 = 0 := by
        rcases mul_eq_zero.mp h with h' | h'
        · rcases mul_eq_zero.mp h' with h'' | h''
          · norm_num at h''
          · exact h''
        · exact absurd h' hE
      exact sub_eq_zero.mp this
    · intro h; rw [h]; ring
  · rw [n73d_gcomb_eq ht0 ht hl, h12, n20_G]
    module

/-- **Theorem 85 (b)**, the identities (v84): `W_{[½]} − W = ¼Π⁶J_B = −(W_{[u/2]} − W)` and
`W_{[½+u/2]} − W = −¼s^h`, at every nome `0 < |t| < 1`.

Scope: `W_{[β]} = W + 2ε(ν)` is `n26_t84_Wdir t ν` with `ν = e^{2πiβ}`, i.e. `ν = −1` (`β = ½`),
`ν = t` (`β = u/2`), `ν = −t` (`β = ½ + u/2`); `Π = (−t; t²)∞`, `J_B = (t²; t²)∞`, `s^h` is
`n18_sh`. From Theorem 80 of v82.
[formalises: v84 Theorem 85 (b, the identities)] -/
theorem n73d_theorem85_b_ident (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    n26_t84_Wdir t (-1) - n18_W t =
        qPochhammerInf (-t) (t ^ 2) ^ 6 * qPochhammerInf (t ^ 2) (t ^ 2) / 4 ∧
      n26_t84_Wdir t t - n18_W t =
        -(qPochhammerInf (-t) (t ^ 2) ^ 6 * qPochhammerInf (t ^ 2) (t ^ 2) / 4) ∧
      n26_t84_Wdir t (-t) - n18_W t = -(n18_sh t / 4) := by
  obtain ⟨-, ⟨e1, e2, e3⟩, -, -⟩ := n20_theorem80 ht0 ht
  refine ⟨?_, ?_, ?_⟩ <;> rw [n26_t84_Wdir] <;> [rw [e1]; rw [e2]; rw [e3]] <;> ring

/-- `|R^{1/6}| = e^{−π·Im u/6} ∈ [e^{−π/6}, 1]` for `u = 1 − 1/w`, `Im w ≥ 1`. -/
lemma n73d_cusp_R6 {w : ℂ} (hw : 1 ≤ w.im) :
    Real.exp (-(π / 6)) ≤ ‖cexp (π * I * (1 - 1 / w) / 6)‖ ∧
      ‖cexp (π * I * (1 - 1 / w) / 6)‖ ≤ 1 := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw; linarith
  have hns : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw0
  have him : (1 - 1 / w).im = w.im / Complex.normSq w := by
    rw [Complex.sub_im, Complex.one_im, one_div, Complex.inv_im]; ring
  have hle : w.im ≤ Complex.normSq w := by
    rw [Complex.normSq_apply]; nlinarith [sq_nonneg w.re]
  have h1 : (1 - 1 / w).im ≤ 1 := by rw [him, div_le_one hns]; exact hle
  have h0 : 0 ≤ (1 - 1 / w).im := by rw [him]; positivity
  rw [Complex.norm_exp]
  have : (π * I * (1 - 1 / w) / 6).re = -(π * (1 - 1 / w).im / 6) := by
    simp; ring
  rw [this]
  constructor
  · apply Real.exp_le_exp.mpr
    have := Real.pi_pos
    nlinarith
  · apply Real.exp_le_one_iff.mpr
    have := Real.pi_pos
    nlinarith

/-- **Theorem 85 (b)**, the cusp `1` (v84): let `u = 1 − 1/w`, `p = e^{πiw}`, `R = e^{πiu}`.
There is `Y₀` such that for `Im w ≥ Y₀`: `W_{[½]} − W = ¼Π⁶J_B = 2p·s^h·A(p)` with
`A(p) = 1 + O(p²)`, and `|W_{[½]} − W|`, `|W_{[½+u/2]} − W| = ¼|s^h|` are of the sizes
`|w|^{1/2}e^{−(7π/12)Im w}` and `|w|^{1/2}e^{(5π/12)Im w}`.

Scope: `W_{[β]}` is `n26_t84_Wdir R ν` with `ν = −1` (`β = ½`) and `ν = −R` (`β = ½ + u/2`);
`A` is `n26_p53_A` of Lemma P53 (`A − 1 = O(p²)` is stated); "of the size" is stated as explicit
two-sided bounds `e^{−π/6}/2·|w|^{1/2}e^{−7πIm w/12} ≤ |W_{[½]} − W| ≤ 5|w|^{1/2}e^{−7πIm w/12}`
and `e^{−π/6}/8·|w|^{1/2}e^{5πIm w/12} ≤ |W_{[½+u/2]} − W| ≤ ½|w|^{1/2}e^{5πIm w/12}`, uniformly
in `Re w`. From Theorem 80 of v82 and Lemma P53 of v84.
[formalises: v84 Theorem 85 (b, the cusp 1)] -/
theorem n73d_theorem85_b_cusp :
    (fun p ↦ n26_p53_A p - 1) =O[𝓝 0] (fun p : ℂ ↦ p ^ 2) ∧
    ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ w : ℂ, Y₀ ≤ w.im →
      n26_t84_Wdir (cexp (π * I * (1 - 1 / w))) (-1) - n18_W (cexp (π * I * (1 - 1 / w))) =
          2 * cexp (π * I * w) * n18_sh (cexp (π * I * (1 - 1 / w))) *
            n26_p53_A (cexp (π * I * w)) ∧
      Real.exp (-(π / 6)) / 2 * ‖w‖ ^ (1 / 2 : ℝ) * Real.exp (-(7 * π * w.im / 12)) ≤
          ‖n26_t84_Wdir (cexp (π * I * (1 - 1 / w))) (-1) -
            n18_W (cexp (π * I * (1 - 1 / w)))‖ ∧
      ‖n26_t84_Wdir (cexp (π * I * (1 - 1 / w))) (-1) - n18_W (cexp (π * I * (1 - 1 / w)))‖ ≤
          5 * ‖w‖ ^ (1 / 2 : ℝ) * Real.exp (-(7 * π * w.im / 12)) ∧
      Real.exp (-(π / 6)) / 8 * ‖w‖ ^ (1 / 2 : ℝ) * Real.exp (5 * π * w.im / 12) ≤
          ‖n26_t84_Wdir (cexp (π * I * (1 - 1 / w))) (-cexp (π * I * (1 - 1 / w))) -
            n18_W (cexp (π * I * (1 - 1 / w)))‖ ∧
      ‖n26_t84_Wdir (cexp (π * I * (1 - 1 / w))) (-cexp (π * I * (1 - 1 / w))) -
            n18_W (cexp (π * I * (1 - 1 / w)))‖ ≤
          1 / 2 * ‖w‖ ^ (1 / 2 : ℝ) * Real.exp (5 * π * w.im / 12) := by
  obtain ⟨hP, ⟨-, -, hCan, hAan⟩, -, ⟨-, hD0, hA0, hC0⟩, hO⟩ := n26_lemmaP53
  refine ⟨?_, ?_⟩
  · have h2 : (fun p : ℂ ↦ 1 - 20 * p ^ 2 - 1) =O[𝓝 0] (fun p : ℂ ↦ p ^ 2) :=
      Asymptotics.IsBigO.of_bound 20 (Eventually.of_forall fun p ↦ by
        rw [show 1 - 20 * p ^ 2 - 1 = -20 * p ^ 2 by ring, norm_mul]; norm_num)
    have h4 : (fun p : ℂ ↦ p ^ 4) =O[𝓝 0] (fun p : ℂ ↦ p ^ 2) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with p hp
      rw [Metric.mem_ball, dist_zero_right] at hp
      rw [norm_pow, norm_pow, one_mul]
      exact pow_le_pow_of_le_one (norm_nonneg _) hp.le (by norm_num)
    have := (hO.trans h4).add h2
    refine this.congr_left fun p ↦ ?_
    ring
  -- continuity of `A`, `C` at `0`
  have hAc : ContinuousAt n26_p53_A 0 :=
    (hAan 0 (by simp) (by rw [hD0]; norm_num)).continuousAt
  have hCc : ContinuousAt n26_p53_C 0 :=
    (hCan 0 (by simp)).continuousAt
  rw [Metric.continuousAt_iff] at hAc hCc
  obtain ⟨δ1, hδ1, hA⟩ := hAc (1 / 2) (by norm_num)
  obtain ⟨δ2, hδ2, hC⟩ := hCc (1 / 2) (by norm_num)
  set δ := min δ1 δ2
  have hδ : 0 < δ := lt_min hδ1 hδ2
  refine ⟨max 1 (|Real.log δ| / π + 1), by positivity, fun w hw ↦ ?_⟩
  have hw1 : 1 ≤ w.im := le_trans (le_max_left _ _) hw
  have hwl : |Real.log δ| / π + 1 ≤ w.im := le_trans (le_max_right _ _) hw
  have hwpos : 0 < w.im := by linarith
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hwpos
  set p := cexp (π * I * w) with hp_def
  have hpn : ‖p‖ = Real.exp (-(π * w.im)) := by
    rw [hp_def, Complex.norm_exp]; congr 1; simp
  have hpδ : ‖p‖ < δ := by
    rw [hpn]
    have hpi := Real.pi_pos
    calc Real.exp (-(π * w.im)) < Real.exp (Real.log δ) := by
          apply Real.exp_lt_exp.mpr
          have h1 : |Real.log δ| < π * w.im := by
            have := mul_le_mul_of_nonneg_left hwl hpi.le
            rw [mul_add, mul_div_cancel₀ _ hpi.ne'] at this
            linarith
          linarith [neg_abs_le (Real.log δ)]
      _ = δ := Real.exp_log hδ
  have hpA : dist p 0 < δ1 := by rw [dist_zero_right]; exact lt_of_lt_of_le hpδ (min_le_left _ _)
  have hpC : dist p 0 < δ2 := by rw [dist_zero_right]; exact lt_of_lt_of_le hpδ (min_le_right _ _)
  have hAb := hA hpA
  have hCb := hC hpC
  rw [hA0, dist_eq_norm] at hAb
  rw [hC0, dist_eq_norm] at hCb
  have hAl : 1 / 2 ≤ ‖n26_p53_A p‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - n26_p53_A p)
    simp only [sub_sub_cancel, norm_one] at this
    rw [norm_sub_rev] at hAb; linarith
  have hAu : ‖n26_p53_A p‖ ≤ 3 / 2 := by
    have := norm_le_insert' (n26_p53_A p) 1
    have h3 : ‖n26_p53_A p‖ ≤ ‖n26_p53_A p - 1‖ + ‖(1 : ℂ)‖ := by
      calc ‖n26_p53_A p‖ = ‖(n26_p53_A p - 1) + 1‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    rw [norm_one] at h3; linarith
  have hCl : 1 / 2 ≤ ‖n26_p53_C p‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - n26_p53_C p)
    simp only [sub_sub_cancel, norm_one] at this
    rw [norm_sub_rev] at hCb; linarith
  have hCu : ‖n26_p53_C p‖ ≤ 3 / 2 := by
    have h3 : ‖n26_p53_C p‖ ≤ ‖n26_p53_C p - 1‖ + ‖(1 : ℂ)‖ := by
      calc ‖n26_p53_C p‖ = ‖(n26_p53_C p - 1) + 1‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    rw [norm_one] at h3; linarith
  obtain ⟨q1, q2, q3, q4⟩ := hP w (1 - 1 / w) hwpos rfl
  have hu : 0 < (1 - 1 / w).im := by
    have : (1 - 1 / w).im = w.im / Complex.normSq w := by
      rw [Complex.sub_im, Complex.one_im, one_div, Complex.inv_im]; ring
    rw [this]; exact div_pos hwpos (Complex.normSq_pos.mpr hw0)
  have hR : ‖cexp (π * I * (1 - 1 / w))‖ < 1 := by
    rw [n26_t84_exp_eq]; exact norm_qOf_lt_one (im_half_pos hu)
  set R := cexp (π * I * (1 - 1 / w))
  have hR0 : R ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨-, ⟨e1, -, e3⟩, -, -⟩ := n20_theorem80 hR0 hR
  -- the norm of `s^h`
  obtain ⟨r6l, r6u⟩ := n73d_cusp_R6 hw1
  have hsq : ‖(-I * w) ^ (1 / 2 : ℂ)‖ = ‖w‖ ^ (1 / 2 : ℝ) := by
    have := Complex.norm_cpow_real (-I * w) (1 / 2)
    push_cast at this
    rw [this, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have he6 : ‖cexp (-(π * I / 6))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have he12 : ‖cexp (-(5 * π * I * w / 12))‖ = Real.exp (5 * π * w.im / 12) := by
    rw [Complex.norm_exp]; congr 1; simp; ring
  have hsn : ‖n18_sh R‖ = ‖cexp (π * I * (1 - 1 / w) / 6)‖ * ‖w‖ ^ (1 / 2 : ℝ) *
      Real.exp (5 * π * w.im / 12) * ‖n26_p53_C p‖ := by
    rw [q4, norm_mul, norm_mul, norm_mul, norm_mul, he6, hsq, he12]; ring
  have hsh0 : n18_sh R ≠ 0 := by
    intro h; rw [h, norm_zero] at hsn
    have : 0 < ‖cexp (π * I * (1 - 1 / w) / 6)‖ * ‖w‖ ^ (1 / 2 : ℝ) *
        Real.exp (5 * π * w.im / 12) * ‖n26_p53_C p‖ := by
      have : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have : 0 < Real.exp (-(π / 6)) := Real.exp_pos _
      apply mul_pos (mul_pos (mul_pos (by linarith) (by positivity)) (Real.exp_pos _))
      linarith
    linarith
  have hfirst : n26_t84_Wdir R (-1) - n18_W R = 2 * p * n18_sh R * n26_p53_A p := by
    rw [n26_t84_Wdir, e1]
    have h := q1.trans (q2.trans q3)
    rw [div_eq_iff hsh0] at h
    rw [show qPochhammerInf (-R) (R ^ 2) ^ 6 * qPochhammerInf (R ^ 2) (R ^ 2) = _ from h]
    ring
  have hsecond : n26_t84_Wdir R (-R) - n18_W R = -(n18_sh R / 4) := by
    rw [n26_t84_Wdir, e3]; ring
  have hexp : Real.exp (-(π * w.im)) * Real.exp (5 * π * w.im / 12) =
      Real.exp (-(7 * π * w.im / 12)) := by rw [← Real.exp_add]; congr 1; ring
  have hwn : 0 ≤ ‖w‖ ^ (1 / 2 : ℝ) := by positivity
  set E1 := Real.exp (-(7 * π * w.im / 12))
  set E2 := Real.exp (5 * π * w.im / 12)
  set ρ6 := ‖cexp (π * I * (1 - 1 / w) / 6)‖
  have hn1 : ‖n26_t84_Wdir R (-1) - n18_W R‖ =
      2 * ‖n26_p53_A p‖ * ‖n26_p53_C p‖ * ρ6 * ‖w‖ ^ (1 / 2 : ℝ) * E1 := by
    rw [hfirst, norm_mul, norm_mul, norm_mul, hsn, hpn, ← hexp]; norm_num; ring
  have hn2 : ‖n26_t84_Wdir R (-R) - n18_W R‖ = ρ6 * ‖w‖ ^ (1 / 2 : ℝ) * E2 * ‖n26_p53_C p‖ / 4 := by
    rw [hsecond, norm_neg, norm_div, hsn]; norm_num
  have hE1 : 0 < E1 := Real.exp_pos _
  have hE2 : 0 < E2 := Real.exp_pos _
  have hρ0 : 0 < Real.exp (-(π / 6)) := Real.exp_pos _
  set a := ‖w‖ ^ (1 / 2 : ℝ)
  set e := Real.exp (-(π / 6))
  set A := ‖n26_p53_A p‖
  set C := ‖n26_p53_C p‖
  have hAC1 : 1 / 2 * (1 / 2) ≤ A * C := mul_le_mul hAl hCl (by norm_num) (by linarith)
  have hAC2 : A * C ≤ 3 / 2 * (3 / 2) := mul_le_mul hAu hCu (norm_nonneg _) (by norm_num)
  have hACρ1 : 1 / 2 * (1 / 2) * e ≤ A * C * ρ6 := mul_le_mul hAC1 r6l hρ0.le (by positivity)
  have hACρ2 : A * C * ρ6 ≤ 3 / 2 * (3 / 2) * 1 := mul_le_mul hAC2 r6u (norm_nonneg _) (by norm_num)
  have hCρ1 : e * (1 / 2) ≤ ρ6 * C := mul_le_mul r6l hCl (by norm_num) (norm_nonneg _)
  have hCρ2 : ρ6 * C ≤ 1 * (3 / 2) := mul_le_mul r6u hCu (norm_nonneg _) (by norm_num)
  have haE1 : 0 ≤ a * E1 := mul_nonneg hwn hE1.le
  have haE2 : 0 ≤ a * E2 := mul_nonneg hwn hE2.le
  refine ⟨hfirst, ?_, ?_, ?_, ?_⟩
  · rw [hn1]
    have h := mul_le_mul_of_nonneg_right (show e / 2 ≤ 2 * (A * C * ρ6) by linarith) haE1
    calc e / 2 * a * E1 = e / 2 * (a * E1) := by ring
      _ ≤ 2 * (A * C * ρ6) * (a * E1) := h
      _ = 2 * A * C * ρ6 * a * E1 := by ring
  · rw [hn1]
    have h := mul_le_mul_of_nonneg_right (show 2 * (A * C * ρ6) ≤ 5 by linarith) haE1
    calc 2 * A * C * ρ6 * a * E1 = 2 * (A * C * ρ6) * (a * E1) := by ring
      _ ≤ 5 * (a * E1) := h
      _ = 5 * a * E1 := by ring
  · rw [hn2]
    have h := mul_le_mul_of_nonneg_right (show e / 8 ≤ ρ6 * C / 4 by linarith) haE2
    calc e / 8 * a * E2 = e / 8 * (a * E2) := by ring
      _ ≤ ρ6 * C / 4 * (a * E2) := h
      _ = ρ6 * a * E2 * C / 4 := by ring
  · rw [hn2]
    have h := mul_le_mul_of_nonneg_right (show ρ6 * C / 4 ≤ 1 / 2 by linarith) haE2
    calc ρ6 * a * E2 * C / 4 = ρ6 * C / 4 * (a * E2) := by ring
      _ ≤ 1 / 2 * (a * E2) := h
      _ = 1 / 2 * a * E2 := by ring

end MockTheta.N73
