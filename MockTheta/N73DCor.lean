module

public import MockTheta.N73DP50
public import MockTheta.N73EP54
import Mathlib.Tactic

/-!
# The members `c₀ = 0`, `−x/2`, `½ − x/2` of Theorem 89 (v83, v84, v87, v88)

Theorem 89 of v88 (`n73d_theorem89_full`) at three members, for `Im x < 0` and a line
admissible for the strip `0` (one exists: `n73e_adm_of_kh`, `n73e_adm_half`):

* `c₀ = 0` (`y = −q`, the member `(Q, 1)` with dual `(P², −P)`): Theorem 83 of v84
  (`n73d_theorem83`) and Theorem 82 of v83 (`n73d_theorem82`), with `ν_{−q}(a)` in place of
  `c_a` (`ν_{−q} = Φ_b(s₀)/(b·e^{2πix/8}·P₀)·c_a`, `n73d_nu_eq`; v88 identifies the constant
  as `1`, which is not formalised here);
* `c₀ = −x/2` (`y = −q^{1/2}`, the pair `(Q, R)`, `R = e^{−πix}`, with dual `(P², P)`):
  Theorem 88 of v87 and Corollary 2 of v88 (`n73d_theorem88`, `n73d_corollary2`); the right side
  is `n73e_Phi` at `c₀ = −x/2`, which is `Φ♮` of v87 (`n73e_i0_half`, `n73e_i1_half`);
* `c₀ = ½ − x/2` (`y = q^{1/2}`, the member `(Q, −R)`, with dual `(P², P²)`): Corollary 3 of v88
  (`n73d_corollary3`).

In all statements the points `a ∈ ½ − α + ℤ + xℤ`, where both sides have poles, are left out.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

open MockTheta.N20 MockTheta.N23 MockTheta.N27 MockTheta.N28 MockTheta.N33 MockTheta.N34
  MockTheta.N39 MockTheta.Z9 QSeries.AppellLerch

variable {x : ℂ}

/-- `y ∉ q^ℕ` from `c₀ ∉ ℕx + ℤ + ½`. -/
lemma n73d_hy_of {c₀ : ℂ} (h : ∀ k : ℕ, ∀ n : ℤ, c₀ ≠ k * x + n + 1 / 2) (k : ℕ) :
    -n73e_E c₀ ≠ cexp (2 * π * I * x) ^ k := by
  intro he
  rw [← Complex.exp_nat_mul, show (k : ℂ) * (2 * π * I * x) = 2 * π * I * (k * x) by ring] at he
  obtain ⟨n, hn⟩ := n73d_c0_of he
  exact h k n hn

lemma n73d_hy_zero (hx : x.im < 0) (k : ℕ) : -n73e_E 0 ≠ cexp (2 * π * I * x) ^ k := by
  refine n73d_hy_of (fun k n h ↦ ?_) k
  have him := congrArg Complex.im h
  simp at him
  rcases him with h1 | h1
  · subst h1
    have hre := congrArg Complex.re h
    simp at hre
    have : (2 * n + 1 : ℤ) = 0 := by
      have : (2 : ℝ) * n + 1 = 0 := by linarith
      exact_mod_cast this
    omega
  · exact hx.ne h1

lemma n73d_hy_half {c₀ : ℂ} (hx : x.im < 0) (hc : c₀.im = -(x.im / 2)) (k : ℕ) :
    -n73e_E c₀ ≠ cexp (2 * π * I * x) ^ k := by
  refine n73d_hy_of (fun k n h ↦ ?_) k
  have him := congrArg Complex.im h
  simp only [add_im, mul_im, natCast_re, natCast_im, zero_mul, add_zero, intCast_im,
    div_ofNat_im, one_im, zero_div] at him
  rw [hc] at him
  have : ((k : ℝ) + 1 / 2) * x.im = 0 := by linarith
  rcases mul_eq_zero.1 this with h1 | h1
  · have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  · exact hx.ne h1

lemma n73d_kh_half {c₀ : ℂ} (hx : x.im < 0) (hc : c₀.im = -(x.im / 2)) : n28_kh x c₀ = 0 := by
  unfold n28_kh; rw [hc]; field_simp [hx.ne]; ring

/-- `α ∉ ℤ + xℤ` for `α = −x/2 + m/2`. -/
lemma n73d_notMem_L_half (hx : x.im < 0) (m : ℤ) : -x / 2 + m / 2 ∉ n73d_L x 0 := by
  rintro ⟨m', n', h⟩
  have him := congrArg Complex.im h
  simp at him
  have : ((n' : ℝ) + 1 / 2) * x.im = 0 := by linarith
  rcases mul_eq_zero.1 this with h1 | h1
  · have : (2 * n' + 1 : ℤ) = 0 := by
      have : (2 : ℝ) * n' + 1 = 0 := by linarith
      exact_mod_cast this
    omega
  · exact hx.ne h1

lemma n73d_half_notMem_L (hx : x.im < 0) : (1 / 2 : ℂ) ∉ n73d_L x 0 := by
  rintro ⟨m', n', h⟩
  have him := congrArg Complex.im h
  simp at him
  rcases him with h1 | h1
  · subst h1
    have hre := congrArg Complex.re h
    simp at hre
    have : (2 * m' : ℤ) = 1 := by
      have : (2 : ℝ) * m' = 1 := by linarith
      exact_mod_cast this
    omega
  · exact hx.ne h1

/-! ### `y = −q` -/

/-- **Theorem 83** (v84), the case `y = −q` of Theorem 89: for `Im x < 0`, a line admissible for
the strip `0` at `c₀ = 0`, every `α ∉ ℤ + xℤ`, `μ = e^{2πiα}`, `ν = e^{2πiα/x}` and every
`a ∉ ½ − α + ℤ + xℤ`:
`f_μ(e^{2πia}) = ν(a)·[J(a/b) − I((a−1)/b)·g_ν(−T) + P⁻¹T·I(a/b)·g_ν(−T/P²)]`, with `f_μ` the
sums of `(E_{Q,1})` and `g_ν` those of `(E_{P²,−P})` (`n20_g`).
Scope: `ν(a) = ν_{−q}(a) = n39_nu x a 0` in place of `c_a`; they differ by the constant factor
`Φ_b(s₀)/(b·e^{2πix/8}·P₀)` (`n73d_nu_eq`), which v88 identifies as `1` (not formalised);
`I = n33_FI` (`= n27_I x 0`, `n73d_FI_eq`), `J` along the given line; the pole points are left out.
[formalises: v84 Theorem 83 (with ν_{−q} in place of c_a)] -/
theorem n73d_theorem83 (hx : x.im < 0) {δ h₀ : ℝ} (ha : n34_l_adm x 0 0 δ h₀) {α : ℂ}
    (hα : α ∉ n73d_L x 0) (a : ℂ) (haα : a ∉ n73d_L x (1 / 2 - α)) :
    n20_g (n73e_Q x) 1 (cexp (2 * π * I * α)) (cexp (2 * π * I * a)) =
      n73e_Phi x 0 δ h₀ (n20_g (n73e_P x ^ 2) (-n73e_P x) (cexp (2 * π * I * α / x))) a := by
  have h := n73d_theorem89_full hx (c₀ := 0) (by rw [n73d_kh_zero]; norm_num)
    (n73d_hy_zero hx) ha hα a haα
  unfold n73d_f n73d_g at h
  rwa [n73d_E_zero, n73d_wt_zero, one_mul] at h

/-- **Theorem 82** (v83): the three pairs `(μ_k, ν_k) = (Q^{1/2}, −1), (−Q^{1/2}, −P), (−1, P)`
(`α = −x/2, ½ − x/2, ½`) and the means `F° = ½(f_{μ₁} + f_{μ₂})`, `U° = ½(g_{ν₁} + g_{ν₂})`:
for `Im x < 0`, `k = 1, 2, 3` and all `a` off the poles, `f_{μ_k}(e^{2πia}) = Φ[g_{ν_k}](a)`,
and `F°(z) = Φ[U°](a)` off the poles of both pairs.
Scope: as in `n73d_theorem83` (`ν_{−q}` in place of `c_a`; the pole points are left out).
[formalises: v83 Theorem 82 (with ν_{−q} in place of c_a)] -/
theorem n73d_theorem82 (hx : x.im < 0) {δ h₀ : ℝ} (ha : n34_l_adm x 0 0 δ h₀) :
    (∀ α ∈ ({-x / 2, -x / 2 + 1 / 2, 1 / 2} : Set ℂ), ∀ a, a ∉ n73d_L x (1 / 2 - α) →
      n20_g (n73e_Q x) 1 (cexp (2 * π * I * α)) (cexp (2 * π * I * a)) =
        n73e_Phi x 0 δ h₀ (n20_g (n73e_P x ^ 2) (-n73e_P x) (cexp (2 * π * I * α / x))) a) ∧
    ∀ a, a ∉ n73d_L x (1 / 2 - -x / 2) → a ∉ n73d_L x (1 / 2 - (-x / 2 + 1 / 2)) →
      (n20_g (n73e_Q x) 1 (cexp (2 * π * I * (-x / 2))) (cexp (2 * π * I * a)) +
        n20_g (n73e_Q x) 1 (cexp (2 * π * I * (-x / 2 + 1 / 2))) (cexp (2 * π * I * a))) / 2 =
      n73e_Phi x 0 δ h₀ (fun w ↦
        (n20_g (n73e_P x ^ 2) (-n73e_P x) (cexp (2 * π * I * (-x / 2) / x)) w +
          n20_g (n73e_P x ^ 2) (-n73e_P x) (cexp (2 * π * I * (-x / 2 + 1 / 2) / x)) w) / 2)
        a := by
  have h1 : -x / 2 ∉ n73d_L x 0 := by simpa using n73d_notMem_L_half hx 0
  have h2 : -x / 2 + 1 / 2 ∉ n73d_L x 0 := by simpa using n73d_notMem_L_half hx 1
  have h3 := n73d_half_notMem_L hx
  refine ⟨fun α hα a haα ↦ ?_, fun a ha1 ha2 ↦ ?_⟩
  · have hα' : α ∉ n73d_L x 0 := by
      rcases hα with rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
    exact n73d_theorem83 hx ha hα' a haα
  · rw [n73d_theorem83 hx ha h1 a ha1, n73d_theorem83 hx ha h2 a ha2]
    unfold n73e_Phi
    ring

/-- **Observation D2** (v81, the duality at the three points of order two): the statement of
Theorem 82 of v83 (`n73d_theorem82`), for general `a` off the poles. Same scope.
[formalises: v81 Observation D2 (with ν_{−q} in place of c_a)] -/
theorem n73d_observationD2 (hx : x.im < 0) {δ h₀ : ℝ} (ha : n34_l_adm x 0 0 δ h₀) :
    (∀ α ∈ ({-x / 2, -x / 2 + 1 / 2, 1 / 2} : Set ℂ), ∀ a, a ∉ n73d_L x (1 / 2 - α) →
      n20_g (n73e_Q x) 1 (cexp (2 * π * I * α)) (cexp (2 * π * I * a)) =
        n73e_Phi x 0 δ h₀ (n20_g (n73e_P x ^ 2) (-n73e_P x) (cexp (2 * π * I * α / x))) a) ∧
    ∀ a, a ∉ n73d_L x (1 / 2 - -x / 2) → a ∉ n73d_L x (1 / 2 - (-x / 2 + 1 / 2)) →
      (n20_g (n73e_Q x) 1 (cexp (2 * π * I * (-x / 2))) (cexp (2 * π * I * a)) +
        n20_g (n73e_Q x) 1 (cexp (2 * π * I * (-x / 2 + 1 / 2))) (cexp (2 * π * I * a))) / 2 =
      n73e_Phi x 0 δ h₀ (fun w ↦
        (n20_g (n73e_P x ^ 2) (-n73e_P x) (cexp (2 * π * I * (-x / 2) / x)) w +
          n20_g (n73e_P x ^ 2) (-n73e_P x) (cexp (2 * π * I * (-x / 2 + 1 / 2) / x)) w) / 2)
        a :=
  n73d_theorem82 hx ha

/-- **Theorem 81** (v82): Observation D2 at `z = −1`, `z = −q` (`a = ½`, `½ + x`, where `T = 1`,
`n73d_T_half`, `n73d_T_halfx`) for the three pairs `α = −x/2, ½ − x/2, ½`.
Scope: as in `n73d_theorem83` (`ν_{−q}` in place of `c_a`); the right side is `n73e_Phi` at
`c₀ = 0`, whose arguments `−T`, `−T/P²` are `−1`, `−1/P²` at these points.
[formalises: v82 Theorem 81 (with ν_{−q} in place of c_a)] -/
theorem n73d_theorem81 (hx : x.im < 0) {δ h₀ : ℝ} (ha : n34_l_adm x 0 0 δ h₀) :
    ∀ α ∈ ({-x / 2, -x / 2 + 1 / 2, 1 / 2} : Set ℂ), ∀ a ∈ ({1 / 2, 1 / 2 + x} : Set ℂ),
      n20_g (n73e_Q x) 1 (cexp (2 * π * I * α)) (cexp (2 * π * I * a)) =
        n73e_Phi x 0 δ h₀ (n20_g (n73e_P x ^ 2) (-n73e_P x) (cexp (2 * π * I * α / x))) a := by
  intro α hα a ha'
  refine (n73d_theorem82 hx ha).1 α hα a ?_
  have hx' := hx.ne
  rintro ⟨m, n, h⟩
  have him := congrArg Complex.im h
  rcases hα with rfl | rfl | rfl <;> rcases ha' with rfl | rfl <;>
    simp at him
  all_goals first
    | (have : ((n : ℝ) + 1 / 2) * x.im = 0 := by linarith
       rcases mul_eq_zero.1 this with h1 | h1
       · have : (2 * n + 1 : ℤ) = 0 := by
           have : (2 : ℝ) * n + 1 = 0 := by linarith
           exact_mod_cast this
         omega
       · exact hx' h1)
    | (have : ((n : ℝ) - 1 / 2) * x.im = 0 := by linarith
       rcases mul_eq_zero.1 this with h1 | h1
       · have : (2 * n - 1 : ℤ) = 0 := by
           have : (2 : ℝ) * n - 1 = 0 := by linarith
           exact_mod_cast this
         omega
       · exact hx' h1)
    | (have : ((n : ℝ) - 1) * x.im = 0 := by linarith
       rcases mul_eq_zero.1 this with h1 | h1
       · have hn : n = 1 := by
           have : (n : ℝ) = 1 := by linarith
           exact_mod_cast this
         subst hn
         have hre := congrArg Complex.re h
         simp at hre
         have : (2 * m : ℤ) = 1 := by
           have : (2 : ℝ) * m = 1 := by linarith
           exact_mod_cast this
         omega
       · exact hx' h1)
    | (rcases him with h1 | h1
       · subst h1
         have hre := congrArg Complex.re h
         simp at hre
         have : (2 * m : ℤ) = 1 := by
           have : (2 : ℝ) * m = 1 := by linarith
           exact_mod_cast this
         omega
       · exact hx' h1)

/-! ### `y = −q^{1/2}` -/

lemma n73d_E_halfR (x : ℂ) : n73e_E (-x / 2) = cexp (-(π * I * x)) := n73e_E_half

/-- **Theorem 88** (v87): for `Im x < 0`, a line admissible for the strip `0` at `c₀ = −x/2`,
every `α ∉ ℤ + xℤ`, `μ = e^{2πiα}`, `ν = e^{2πiα/x}` and every `a ∉ ½ − α + ℤ + xℤ`:
`g^R_μ(e^{2πia}) = ν_c·[J(a₁/b; −1) + I((a₁−1)/b)·g^P_ν(−T) − P⁻¹T·I(a₁/b)·g^P_ν(−T/P²)]`, with
`g^R_μ` the sums of the pair `(Q, R)`, `R = e^{−πix}`, and `g^P_ν` those of `(P², P)`.
Scope: the right side is `n73e_Phi` at `c₀ = −x/2` (`Φ♮` of v87, `n73e_i0_half`,
`n73e_i1_half`); `I = n33_FI`, `J` along the given line; the pole points are left out. The proof
is Theorem 89 of v88 (no lattice points, no Theorems 50, 80, 84).
[formalises: v87 Theorem 88] -/
theorem n73d_theorem88 (hx : x.im < 0) {δ h₀ : ℝ} (ha : n34_l_adm x (-x / 2) 0 δ h₀) {α : ℂ}
    (hα : α ∉ n73d_L x 0) (a : ℂ) (haα : a ∉ n73d_L x (1 / 2 - α)) :
    n20_g (n73e_Q x) (cexp (-(π * I * x))) (cexp (2 * π * I * α)) (cexp (2 * π * I * a)) =
      n73e_Phi x (-x / 2) δ h₀
        (n20_g (n73e_P x ^ 2) (n73e_P x) (cexp (2 * π * I * α / x))) a := by
  have hc : (-x / 2).im = -(x.im / 2) := by simp [neg_div]
  have h := n73d_theorem89_full hx (c₀ := -x / 2) (by rw [n73d_kh_half hx hc]; norm_num)
    (n73d_hy_half hx hc) ha hα a haα
  unfold n73d_f n73d_g at h
  rwa [n73e_E_half, n73e_wt_half (n27_x_ne_zero hx), neg_one_mul, neg_neg] at h

/-- **Corollary 2** (v88): Theorem 89 at `c₀ = −x/2` (`y = −q^{1/2}`) is Theorem 88 of v87
(`n73d_theorem88`), here without Theorems 50, 80, 84. Same statement and scope.
[formalises: v88 Corollary 2] -/
theorem n73d_corollary2 (hx : x.im < 0) {δ h₀ : ℝ} (ha : n34_l_adm x (-x / 2) 0 δ h₀) {α : ℂ}
    (hα : α ∉ n73d_L x 0) (a : ℂ) (haα : a ∉ n73d_L x (1 / 2 - α)) :
    n20_g (n73e_Q x) (cexp (-(π * I * x))) (cexp (2 * π * I * α)) (cexp (2 * π * I * a)) =
      n73e_Phi x (-x / 2) δ h₀
        (n20_g (n73e_P x ^ 2) (n73e_P x) (cexp (2 * π * I * α / x))) a :=
  n73d_theorem88 hx ha hα a haα

/-! ### `y = q^{1/2}` -/

lemma n73d_E_third (x : ℂ) : n73e_E (1 / 2 - x / 2) = -cexp (-(π * I * x)) := by
  rw [n73e_E, show 2 * π * I * (1 / 2 - x / 2) = π * I + -(π * I * x) by ring, Complex.exp_add,
    Complex.exp_pi_mul_I]
  ring

lemma n73d_wt_third (hx0 : x ≠ 0) : n73e_wt x (1 / 2 - x / 2) = -n73e_P x := by
  rw [n73e_wt, n73e_P, show 2 * π * I * (1 / 2 - x / 2) / x = π * I / x + -(π * I) by
    field_simp; ring, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
  ring

/-- **Corollary 3** (v88, the third point of order two): at `c₀ = ½ − x/2` (`y = q^{1/2}`, the
member `(Q, −Q^{1/2})`, `κ̂ = 0`, `w̃ = −P`, dual member `(P², P²)`), for `Im x < 0`, a line
admissible for the strip `0`, every `α ∉ ℤ + xℤ`, `μ = e^{2πiα}`, `ν = e^{2πiα/x}` and every
`a ∉ ½ − α + ℤ + xℤ`: `f_μ(e^{2πia}) = Φ_y[g_ν](a)` with `f_μ` the sums of `(Q, −Q^{1/2})` and
`g_ν` those of `(P², P²)`.
Scope: `Q^{1/2} = e^{−πix}`; the right side is `n73e_Phi` at `c₀ = ½ − x/2`; the pole points are
left out.
[formalises: v88 Corollary 3] -/
theorem n73d_corollary3 (hx : x.im < 0) {δ h₀ : ℝ} (ha : n34_l_adm x (1 / 2 - x / 2) 0 δ h₀)
    {α : ℂ} (hα : α ∉ n73d_L x 0) (a : ℂ) (haα : a ∉ n73d_L x (1 / 2 - α)) :
    n20_g (n73e_Q x) (-cexp (-(π * I * x))) (cexp (2 * π * I * α)) (cexp (2 * π * I * a)) =
      n73e_Phi x (1 / 2 - x / 2) δ h₀
        (n20_g (n73e_P x ^ 2) (n73e_P x ^ 2) (cexp (2 * π * I * α / x))) a := by
  have hc : (1 / 2 - x / 2 : ℂ).im = -(x.im / 2) := by simp
  have h := n73d_theorem89_full hx (c₀ := 1 / 2 - x / 2) (by rw [n73d_kh_half hx hc]; norm_num)
    (n73d_hy_half hx hc) ha hα a haα
  unfold n73d_f n73d_g at h
  rwa [n73d_E_third, n73d_wt_third (n27_x_ne_zero hx), neg_mul, neg_neg, ← pow_two] at h

/-- Lemma P59 without the second excluded coset: `𝒦_y[n_P] = κ_y·n_Q` off `½ + ℤ + xℤ`, by
continuity of both sides at the points of `c₀ + ½ + ℤ + xℤ` off `½ + ℤ + xℤ`. -/
theorem n73d_K_nQ (hx : x.im < 0) (c₀ : ℂ) :
    ∃ κ : ℂ, ∀ a, a ∉ n73d_L x (1 / 2) →
      n73e_K x c₀ (n73d_nP x c₀) a = κ * n73d_nQ x c₀ (cexp (2 * π * I * a)) := by
  obtain ⟨κ, h⟩ := n73d_lemmaP59_full hx (c₀ := c₀)
  refine ⟨κ, fun a ha ↦ ?_⟩
  have hs := n33_lower_slit hx
  have hx' : x.im ≠ 0 := hx.ne
  have hP2 := n73d_P2_ne x
  have hnP2 := n73d_norm_P2 hx
  have hrho := n20c_differentiable_rho hP2 hnP2
  have hrhoQ := n20c_differentiable_rho (n73d_eQ_ne x) (n73d_norm_Q hx)
  have hT := (n73d_T_diff x).continuous
  have hj1 : jTheta (n73e_P x ^ 2) (-(-n73e_T x a)) ≠ 0 := by
    rw [neg_neg, n73d_h_eq hx a]
    exact mul_ne_zero (mul_ne_zero (n73d_r_ne hx) (Complex.exp_ne_zero _)) (n73d_JA_ne hx ha)
  have hj2 : jTheta (n73e_P x ^ 2) (-(-n73e_T x a / n73e_P x ^ 2)) ≠ 0 := by
    rw [show -(-n73e_T x a / n73e_P x ^ 2) = n73e_T x a / n73e_P x ^ 2 by ring,
      n73d_j_div hP2 hnP2 (n73e_T_ne a)]
    refine mul_ne_zero (neg_ne_zero.2 (div_ne_zero (n73e_T_ne a) hP2)) ?_
    rw [← neg_neg (n73e_T x a)]; exact hj1
  have cj1 : ContinuousAt (fun b ↦ jTheta (n73e_P x ^ 2) (-(-n73e_T x b))) a :=
    ContinuousAt.comp (g := jTheta (n73e_P x ^ 2)) (f := fun b ↦ -(-n73e_T x b))
      (differentiableAt_jTheta hnP2 (by rw [neg_neg]; exact n73e_T_ne a)).continuousAt
      (by fun_prop)
  have cj2 : ContinuousAt (fun b ↦ jTheta (n73e_P x ^ 2) (-(-n73e_T x b / n73e_P x ^ 2))) a :=
    ContinuousAt.comp (g := jTheta (n73e_P x ^ 2)) (f := fun b ↦ -(-n73e_T x b / n73e_P x ^ 2))
      (differentiableAt_jTheta hnP2 (by
        rw [show -(-n73e_T x a / n73e_P x ^ 2) = n73e_T x a / n73e_P x ^ 2 by ring]
        exact div_ne_zero (n73e_T_ne a) hP2)).continuousAt (by fun_prop)
  have cr1 : ContinuousAt (fun b ↦ n20_rho (n73e_P x ^ 2)
      (n73e_wt x c₀ * n73e_P x / -n73e_T x b)) a :=
    ContinuousAt.comp (g := n20_rho (n73e_P x ^ 2)) (hrho _).continuousAt
      (continuousAt_const.div (hT.continuousAt.neg) (neg_ne_zero.2 (n73e_T_ne a)))
  have cr2 : ContinuousAt (fun b ↦ n20_rho (n73e_P x ^ 2)
      (n73e_wt x c₀ * n73e_P x / (-n73e_T x b / n73e_P x ^ 2))) a :=
    ContinuousAt.comp (g := n20_rho (n73e_P x ^ 2)) (hrho _).continuousAt
      (continuousAt_const.div (hT.continuousAt.neg.div_const _)
        (div_ne_zero (neg_ne_zero.2 (n73e_T_ne a)) hP2))
  have hc1 : ContinuousAt (fun b ↦ n73e_K x c₀ (n73d_nP x c₀) b) a := by
    unfold n73e_K n73d_nP
    exact ((n73d_i0_diff hs c₀).continuous.continuousAt.mul (cr1.div cj1 hj1)).add
      ((n73d_i1_diff hs c₀).continuous.continuousAt.mul (cr2.div cj2 hj2))
  have hc2 : ContinuousAt (fun b ↦ κ * n73d_nQ x c₀ (cexp (2 * π * I * b))) a := by
    unfold n73d_nQ
    refine continuousAt_const.mul (ContinuousAt.div ?_ ((n73d_JA_diff hx).continuous.continuousAt)
      (n73d_JA_ne hx ha))
    exact ContinuousAt.comp (g := n20_rho (n73e_Q x)) (hrhoQ _).continuousAt
      (continuousAt_const.div (by fun_prop) (Complex.exp_ne_zero _))
  have hev : (fun b ↦ n73e_K x c₀ (n73d_nP x c₀) b) =ᶠ[𝓝[≠] a]
      fun b ↦ κ * n73d_nQ x c₀ (cexp (2 * π * I * b)) := by
    filter_upwards [n73d_L_eventually hx' (1 / 2) a, n73d_L_eventually hx' (c₀ + 1 / 2) a]
      with b h1 h2 using h b h1 h2
  have t1 := (hc1.tendsto.mono_left nhdsWithin_le_nhds).congr' hev
  exact tendsto_nhds_unique t1 (hc2.tendsto.mono_left nhdsWithin_le_nhds)

/-- **Lemma P59** (v88), the image of the flat solution: for `Im x < 0` and every `c₀`, `n_Q`
solves `L_E·n_Q = 0` (in `a`), `n_P` solves `(E_{P², −w̃P})` without the `1`, and
`𝒦_y[n_P] = κ_y·n_Q` off `½ + ℤ + xℤ` for a constant `κ_y`.
Scope: the value of `κ_y` (through `κ₀` of Lemma P50) is not stated; `n_Q = n73d_nQ`,
`n_P = n73d_nP`, `𝒦_y = n73e_K`; the conditions `κ̂ > −½`, `y ∉ q^ℕ` of v88 are not needed.
[formalises: v88 Lemma P59 (proportionality)] -/
theorem n73d_lemmaP59_main (hx : x.im < 0) (c₀ : ℂ) :
    (∀ a, n73e_LE x c₀ (fun a ↦ n73d_nQ x c₀ (cexp (2 * π * I * a))) a = 0) ∧
    (∀ w, w ≠ 0 → n73d_nP x c₀ w = 0 + w / n73e_P x ^ 2 * n73d_nP x c₀ (w / n73e_P x ^ 2) +
      -(n73e_wt x c₀ * n73e_P x) * (w / (n73e_P x ^ 2) ^ 2) *
        n73d_nP x c₀ (w / (n73e_P x ^ 2) ^ 2)) ∧
    ∃ κ : ℂ, ∀ a, a ∉ n73d_L x (1 / 2) →
      n73e_K x c₀ (n73d_nP x c₀) a = κ * n73d_nQ x c₀ (cexp (2 * π * I * a)) :=
  ⟨fun a ↦ n73d_LE_nQ hx a, fun _ hw ↦ n73d_nP_eq hx hw, n73d_K_nQ hx c₀⟩

/-- **Lemma P55** (v87), the proportionality: for `Im x < 0`, with
`n_R(z) = ρ_R(1/z)/j(−z; Q)`, `ρ_R(y) = Σ_j RʲQ^{j²}yʲ/(Q;Q)_j` (`n73d_nQ x (−x/2)`) and
`n_P(w) = ρ_P(1/w)/j(−w; P²)` (`n73d_nP x (−x/2)`): `n_R` solves `L_R·n_R = 0` (in `a`), `n_P`
solves `(E_{P², P})` without the `1`, and `𝒦♮[n_P] = κ♮·n_R` off `½ + ℤ + xℤ` for a constant
`κ♮`. Scope: `𝒦♮ = n73e_K x (−x/2)`; the value of `κ♮` is not stated; the proof is Lemma P59 of
v88 at `c₀ = −x/2` (from Lemma P50 of v83), not the proof of v87 through `M·V₊(P) = ρ₊·V₊(R)`.
[formalises: v87 Lemma P55 (proportionality)] -/
theorem n73d_lemmaP55 (hx : x.im < 0) :
    (∀ a, n73e_LE x (-x / 2) (fun a ↦ n73d_nQ x (-x / 2) (cexp (2 * π * I * a))) a = 0) ∧
    (∀ w, w ≠ 0 → n73d_nP x (-x / 2) w = 0 + w / n73e_P x ^ 2 * n73d_nP x (-x / 2)
      (w / n73e_P x ^ 2) + -(n73e_wt x (-x / 2) * n73e_P x) * (w / (n73e_P x ^ 2) ^ 2) *
        n73d_nP x (-x / 2) (w / (n73e_P x ^ 2) ^ 2)) ∧
    ∃ κ : ℂ, ∀ a, a ∉ n73d_L x (1 / 2) →
      n73e_K x (-x / 2) (n73d_nP x (-x / 2)) a = κ * n73d_nQ x (-x / 2) (cexp (2 * π * I * a)) := by
  refine ⟨fun a ↦ n73d_LE_nQ hx a, fun w hw ↦ n73d_nP_eq hx hw, ?_⟩
  exact n73d_K_nQ hx (-x / 2)

end MockTheta.N73
