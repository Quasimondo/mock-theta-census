module

public import MockTheta.N39Phi
public import MockTheta.N39Adm
public import QSeries.Analytic.IdentityPreconnected
import Mathlib.Tactic

/-!
# `ν`, the residues and `ν·2πi·Res_{s_n} = t_n` on the whole cut plane

For `x ∈ ℂ \ (−∞, 0]`, `b = √x`, `κ = c₀ + x/2`, `s_n = i(κ + nx)/b` (`n34_l_s`):

* `n39_Phi x y = K₀e^{πiy²}·(1/Φ_b(−y))`: `Φ_b(y)` by the inversion relation, holomorphic off the
  poles of `Φ_b`;
* `n39_nu x a c₀ = i·Φ_b(s₀)·e^{−πia}·e^{πic₀²/x − 2πiac₀/x}/(b·q^{1/8})`, the factor `ν(a)`;
* `n39_R x c₀ v n = −(b/2π)·e^{−πis_n² + 2πvs_n}/Φ_b(s_n)`, the residue of the integrand of `J`;
* `n39_nu_upper`, `n39_R_upper`: for `Im x > 0` these are `n34_l_nu`, `n34_l_R`;
* `n39_nu_diff`, `n39_R_diff`, `n39_t_diff`: holomorphy in all variables;
* `n39_nu_res`: `ν(a)·2πi·Res_{s_n} = t_n` (`v = (a − c₀)/b`, `n ≥ 0`) wherever `s_n` is not a
  zero and `s₀` not a pole of `Φ_b`: for `Im x > 0` and generic `x` this is `n34_l_nu_res`; the
  bad `x` for fixed `(a, c₀)` form a countable set, the cut plane minus a countable set is
  preconnected (`isPreconnected_slitPlane_diff_countable`), and the identity theorem in `x`
  gives the rest.
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N39

open MockTheta.Z9 MockTheta.N28 MockTheta.N29 MockTheta.N33 MockTheta.N34 QSeries.Analytic

variable {x a c₀ : ℂ}

/-! ### Definitions -/

/-- `Φ_b(y) = K₀e^{πiy²}·(1/Φ_b(−y))` on the cut plane (inversion relation). -/
def n39_Phi (x y : ℂ) : ℂ := n39_K0 x * cexp (π * I * y ^ 2) * n34_e_iPhi x (-y)

/-- `ν(a) = i·Φ_b(s₀)·e^{−πia}·e^{πic₀²/x − 2πiac₀/x}/(b·q^{1/8})` on the cut plane. -/
def n39_nu (x a c₀ : ℂ) : ℂ :=
  I * n39_Phi x (n34_l_s x c₀ 0) * cexp (-(π * I * a)) *
    cexp (π * I * c₀ ^ 2 / x - 2 * π * I * a * c₀ / x) / (z9_b x * cexp (2 * π * I * x / 8))

/-- The residue `−(b/2π)·e^{−πis_n² + 2πvs_n}/Φ_b(s_n)` on the cut plane. -/
def n39_R (x c₀ v : ℂ) (n : ℤ) : ℂ :=
  -(z9_b x / (2 * π)) * (cexp (-(π * I * n34_l_s x c₀ n ^ 2) + 2 * π * v * n34_l_s x c₀ n) *
    n34_e_iPhi x (n34_l_s x c₀ n))

/-! ### The upper half plane -/

lemma n39_K0_upper (hx : 0 < x.im) : n39_K0 x = z9_K0 x := by
  rw [n39_K0, n34_K0 hx]

theorem n39_nu_upper (hx : 0 < x.im) (a c₀ : ℂ) : n39_nu x a c₀ = n34_l_nu x a c₀ := by
  simp only [n39_nu, n34_l_nu, n39_Phi, n34_l_Phi, n39_K0_upper hx, n39_iPhi_upper hx]

theorem n39_R_upper (hx : 0 < x.im) (c₀ v : ℂ) (n : ℤ) : n39_R x c₀ v n = n34_l_R x c₀ v n := by
  simp only [n39_R, n34_l_R, n39_iPhi_upper hx]

/-! ### Holomorphy -/

lemma n39_s_diff (n : ℤ) {p : ℂ × ℂ} (hx : p.1 ∈ slitPlane) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ n34_l_s q.1 q.2 n) p := by
  have hb := (n33_differentiableAt_b hx).comp p differentiableAt_fst
  have hx0 := slitPlane_ne_zero hx
  unfold n34_l_s
  refine hb.mul ((differentiableAt_const _).add ?_)
  simp only [div_eq_mul_inv]
  exact ((differentiableAt_const _).mul differentiableAt_snd).mul
    ((differentiableAt_fst (p := p)).inv hx0)

lemma n39_K0_diff (hx : x ∈ slitPlane) : DifferentiableAt ℂ n39_K0 x := by
  have hx0 := slitPlane_ne_zero hx
  unfold n39_K0
  fun_prop (disch := exact hx0)

/-- `ν` is holomorphic in `(x, a, c₀)` where `−s₀` is not a zero of `Φ_b` (`κ ∉ P`). -/
theorem n39_nu_diff {p : ℂ × ℂ × ℂ} (hx : p.1 ∈ slitPlane)
    (hg : n29_good p.1 (-n34_l_s p.1 p.2.2 0)) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ n39_nu q.1 q.2.1 q.2.2) p := by
  have hx0 := slitPlane_ne_zero hx
  have hb0 := n33_b_ne hx
  have hpr : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ (q.1, q.2.2)) p := by fun_prop
  have hs : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ n34_l_s q.1 q.2.2 0) p := by
    have h := (n39_s_diff 0 (p := (p.1, p.2.2)) hx).comp p hpr
    exact h
  have hiP : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ n34_e_iPhi q.1 (-n34_l_s q.1 q.2.2 0)) p :=
    (n39_iPhi_diff hx hg).comp p ((differentiableAt_fst).prodMk hs.neg)
  have hK : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ n39_K0 q.1) p :=
    (n39_K0_diff hx).comp p differentiableAt_fst
  have hb : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ z9_b q.1) p :=
    (n33_differentiableAt_b hx).comp p differentiableAt_fst
  have hxi : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ q.1⁻¹) p :=
    (differentiableAt_fst (p := p)).inv hx0
  unfold n39_nu n39_Phi
  simp only [div_eq_mul_inv]
  refine (((((differentiableAt_const _).mul ((hK.mul (by fun_prop)).mul hiP)).mul
    (by fun_prop)).mul ?_).mul ((hb.mul (by fun_prop)).inv
      (mul_ne_zero hb0 (Complex.exp_ne_zero _))))
  have h1 : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦
      π * I * q.2.2 ^ 2 * q.1⁻¹ - 2 * π * I * q.2.1 * q.2.2 * q.1⁻¹) p :=
    ((by fun_prop : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ π * I * q.2.2 ^ 2) p).mul hxi).sub
      ((by fun_prop : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ 2 * π * I * q.2.1 * q.2.2) p).mul
        hxi)
  exact h1.cexp

/-- The residue is holomorphic in `((x, c₀), v)` where `s_n` is not a zero of `Φ_b`. -/
theorem n39_R_diff (n : ℤ) {q : (ℂ × ℂ) × ℂ} (hx : q.1.1 ∈ slitPlane)
    (hg : n29_good q.1.1 (n34_l_s q.1.1 q.1.2 n)) :
    DifferentiableAt ℂ (fun q : (ℂ × ℂ) × ℂ ↦ n39_R q.1.1 q.1.2 q.2 n) q := by
  have hs : DifferentiableAt ℂ (fun q : (ℂ × ℂ) × ℂ ↦ n34_l_s q.1.1 q.1.2 n) q := by
    have h := (n39_s_diff n (p := q.1) hx).comp q differentiableAt_fst
    exact h
  have hiP : DifferentiableAt ℂ (fun q : (ℂ × ℂ) × ℂ ↦ n34_e_iPhi q.1.1 (n34_l_s q.1.1 q.1.2 n))
      q :=
    (n39_iPhi_diff hx hg).comp q ((differentiableAt_fst.comp q differentiableAt_fst).prodMk hs)
  have hb : DifferentiableAt ℂ (fun q : (ℂ × ℂ) × ℂ ↦ z9_b q.1.1) q :=
    (n33_differentiableAt_b hx).comp q (differentiableAt_fst.comp q differentiableAt_fst)
  have hE : DifferentiableAt ℂ (fun q : (ℂ × ℂ) × ℂ ↦
      cexp (-(π * I * n34_l_s q.1.1 q.1.2 n ^ 2) + 2 * π * q.2 * n34_l_s q.1.1 q.1.2 n)) q := by
    have h1 : DifferentiableAt ℂ (fun q : (ℂ × ℂ) × ℂ ↦
        -(π * I * n34_l_s q.1.1 q.1.2 n ^ 2) + 2 * π * q.2 * n34_l_s q.1.1 q.1.2 n) q :=
      ((hs.pow 2).const_mul _).neg.add
        (((differentiableAt_const _).mul differentiableAt_snd).mul hs)
    exact h1.cexp
  have h2 : DifferentiableAt ℂ (fun q : (ℂ × ℂ) × ℂ ↦ -(z9_b q.1.1 / (2 * π))) q := by
    simp only [div_eq_mul_inv]; exact (hb.mul_const _).neg
  unfold n39_R
  exact h2.mul (hE.mul hiP)

/-- `t_n`, `n ≥ 0`, is entire in `(x, a, c₀)`. -/
theorem n39_t_diff {n : ℤ} (hn : 0 ≤ n) :
    Differentiable ℂ (fun q : ℂ × ℂ × ℂ ↦ n34_l_t q.1 q.2.1 q.2.2 n) := by
  have h1 : ∀ m : ℕ, Differentiable ℂ (fun q : ℂ × ℂ × ℂ ↦
      qPochhammer (n34_l_yv q.1 q.2.2) (z9_Q q.1) m) := by
    intro m
    induction m with
    | zero =>
      simp only [qPochhammer, Finset.range_zero, Finset.prod_empty]
      exact differentiable_const _
    | succ m ih =>
      simp only [qPochhammer, Finset.prod_range_succ] at ih ⊢
      exact ih.mul (by unfold n34_l_yv z9_Q; fun_prop)
  have h2 : Differentiable ℂ (fun q : ℂ × ℂ × ℂ ↦
      cexp (2 * π * I * q.2.1 * n + π * I * q.1 * n * (n + 1))) := by fun_prop
  intro q
  unfold n34_l_t n34_l_poch
  simp only [hn, ↓reduceIte]
  exact (h2 q).mul (h1 _ q)

/-! ### Countably many bad moduli -/

lemma n39_b_mul_s (hx : x ∈ slitPlane) (c₀ : ℂ) (n : ℤ) :
    z9_b x * n34_l_s x c₀ n = I * (c₀ + (n + 1 / 2) * x) := by
  have hb2 := n33_b_sq hx
  have hx0 := slitPlane_ne_zero hx
  unfold n34_l_s
  rw [← mul_assoc, ← sq, hb2]
  field_simp
  ring

/-- `s_n` is a zero of `Φ_b` only for countably many `x` (`n ≥ 0`). -/
lemma n39_bad_s (hx : x ∈ slitPlane) {n : ℤ} (hn : 0 ≤ n) (hg : ¬ n29_good x (n34_l_s x c₀ n)) :
    ∃ m m' : ℕ, x = -((m : ℂ) + 1 / 2 + c₀) / ((n : ℂ) + m' + 1) := by
  unfold n29_good at hg
  push Not at hg
  obtain ⟨m, m', h⟩ := hg
  refine ⟨m, m', ?_⟩
  have hb := n33_b_ne hx
  have hb2 := n33_b_sq hx
  have hd : (n : ℂ) + m' + 1 ≠ 0 := by
    have : (0 : ℝ) < n + m' + 1 := by
      have : (0 : ℝ) ≤ n := by exact_mod_cast hn
      positivity
    exact_mod_cast this.ne'
  have hq : z9_b x * ((m + 1 / 2) / z9_b x + (m' + 1 / 2) * z9_b x) =
      (m + 1 / 2) + (m' + 1 / 2) * x := by
    rw [mul_add, mul_div_cancel₀ _ hb]; linear_combination (↑m' + 1 / 2) * hb2
  have e3 : c₀ + (n + 1 / 2) * x = -((m + 1 / 2) + (m' + 1 / 2) * x) := by
    apply mul_left_cancel₀ I_ne_zero
    rw [← n39_b_mul_s hx c₀ n, h]
    linear_combination (-I) * hq
  rw [eq_div_iff hd]
  linear_combination e3

/-- `−s₀` is a zero of `Φ_b` only for countably many `x`, unless `c₀ ∈ ½ + ℕ`. -/
lemma n39_bad_s0 (hx : x ∈ slitPlane) (hc : ∀ m : ℕ, c₀ ≠ m + 1 / 2)
    (hg : ¬ n29_good x (-n34_l_s x c₀ 0)) :
    ∃ m m' : ℕ, x = (c₀ - m - 1 / 2) / ((m' : ℂ) + 1) := by
  unfold n29_good at hg
  push Not at hg
  obtain ⟨m, m', h⟩ := hg
  have hb := n33_b_ne hx
  have hb2 := n33_b_sq hx
  have h' : n34_l_s x c₀ 0 = I * ((m + 1 / 2) / z9_b x + (m' + 1 / 2) * z9_b x) := by
    linear_combination -h
  have hq : z9_b x * ((m + 1 / 2) / z9_b x + (m' + 1 / 2) * z9_b x) =
      (m + 1 / 2) + (m' + 1 / 2) * x := by
    rw [mul_add, mul_div_cancel₀ _ hb]; linear_combination (↑m' + 1 / 2) * hb2
  have e3 : (m + 1 / 2) + (m' + 1 / 2) * x = c₀ + ((0 : ℤ) + 1 / 2) * x := by
    apply mul_left_cancel₀ I_ne_zero
    rw [← n39_b_mul_s hx c₀ 0, h']
    linear_combination (-I) * hq
  push_cast at e3
  rcases Nat.eq_zero_or_pos m' with h0 | h0
  · subst h0
    exact absurd (by push_cast at e3; linear_combination -e3) (hc m)
  · obtain ⟨j, rfl⟩ : ∃ j, m' = j + 1 := ⟨m' - 1, by omega⟩
    refine ⟨m, j, ?_⟩
    have hd : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero j)
    rw [eq_div_iff hd]
    push_cast at e3
    linear_combination e3

/-- For `Im x > 0`, `D(s₀) = 0` only for countably many `x`, unless `c₀ ∈ ½ + ℕ`. -/
lemma n39_bad_D (hx : 0 < x.im) (hc : ∀ m : ℕ, c₀ ≠ m + 1 / 2)
    (hD : z9_D x (n34_l_s x c₀ 0) = 0) :
    ∃ (i : ℕ) (l : ℤ), x = (c₀ - i - 1 / 2) / l := by
  rw [n34_l_D_s0 hx] at hD
  by_contra hne
  push Not at hne
  refine qPochhammerInf_ne_zero _ (z9_norm_Qt_lt_one hx) (fun i hi ↦ ?_) hD
  have hx0 := z9_ne_zero hx
  have e : cexp (-(π * I / x)) * cexp (2 * π * I * c₀ / x) * z9_Qt x ^ i =
      cexp ((2 * π * I) * ((c₀ - i - 1 / 2) / x)) := by
    rw [z9_Qt, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; field_simp; ring
  rw [e] at hi
  obtain ⟨l, hl⟩ := Complex.exp_eq_one_iff.1 hi
  have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hl' : (c₀ - i - 1 / 2) / x = l := by
    have := congrArg (fun z ↦ z / (2 * π * I)) hl
    rw [mul_div_cancel_left₀ _ hpi, mul_div_cancel_right₀ _ hpi] at this
    exact this
  by_cases hl0 : (l : ℂ) = 0
  · rw [hl0, div_eq_zero_iff] at hl'
    rcases hl' with h | h
    · exact hc i (by linear_combination h)
    · exact hx0 h
  · have h3 : c₀ - i - 1 / 2 = l * x := by rw [← hl']; field_simp
    exact hne i l (by rw [eq_div_iff hl0]; linear_combination -h3)

/-- For `Im x > 0`, `N(s_n) = 0` only for countably many `x` (`n ≥ 0`). -/
lemma n39_bad_N (hx : 0 < x.im) {n : ℤ} (hn : 0 ≤ n) (hN : z9_N x (n34_l_s x c₀ n) = 0) :
    ∃ (j : ℕ) (l : ℤ), x = (l + 1 / 2 - c₀) / ((n : ℂ) + 1 + j) := by
  rw [n34_l_N_s hx] at hN
  by_contra hne
  push Not at hne
  refine qPochhammerInf_ne_zero _ (z9_norm_Q_lt_one hx) (fun j hj ↦ ?_) hN
  have hd : (n : ℂ) + 1 + j ≠ 0 := by
    have : (0 : ℝ) < n + 1 + j := by
      have : (0 : ℝ) ≤ n := by exact_mod_cast hn
      positivity
    exact_mod_cast this.ne'
  have e : n34_l_yv x c₀ * z9_Q x ^ n * z9_Q x ^ j =
      cexp ((2 * π * I) * (x * (n + 1 + j) + c₀ - 1 / 2)) := by
    unfold n34_l_yv z9_Q
    rw [← Complex.exp_int_mul, ← Complex.exp_nat_mul]
    have : (-1 : ℂ) = cexp (-(π * I)) := by rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    rw [show -cexp (2 * π * I * x) = cexp (-(π * I)) * cexp (2 * π * I * x) by rw [← this]; ring]
    simp only [← Complex.exp_add]
    congr 1; ring
  rw [e] at hj
  obtain ⟨l, hl⟩ := Complex.exp_eq_one_iff.1 hj
  have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hl' : x * (n + 1 + j) + c₀ - 1 / 2 = l := by
    have := congrArg (fun z ↦ z / (2 * π * I)) hl
    rw [mul_div_cancel_left₀ _ hpi, mul_div_cancel_right₀ _ hpi] at this
    exact this
  exact hne j l (by rw [eq_div_iff hd]; linear_combination hl')

/-! ### `ν·2πi·Res = t_n` -/

/-- The countable set of moduli excluded below. -/
def n39_badSet (c₀ : ℂ) (n : ℤ) : Set ℂ :=
  range (fun q : ℕ × ℕ ↦ -((q.1 : ℂ) + 1 / 2 + c₀) / ((n : ℂ) + q.2 + 1)) ∪
    range (fun q : ℕ × ℕ ↦ (c₀ - q.1 - 1 / 2) / ((q.2 : ℂ) + 1)) ∪
    range (fun q : ℕ × ℤ ↦ (c₀ - q.1 - 1 / 2) / (q.2 : ℂ)) ∪
    range (fun q : ℕ × ℤ ↦ ((q.2 : ℂ) + 1 / 2 - c₀) / ((n : ℂ) + 1 + q.1))

lemma n39_badSet_countable (c₀ : ℂ) (n : ℤ) : (n39_badSet c₀ n).Countable :=
  (((countable_range _).union (countable_range _)).union (countable_range _)).union
    (countable_range _)

/-- **`ν(a)·2πi·Res_{s_n} = t_n` on the cut plane** (`n ≥ 0`, `v = (a − c₀)/b`), wherever `s_n`
is not a zero and `s₀` not a pole of `Φ_b`. -/
theorem n39_nu_res (hx : x ∈ slitPlane) {n : ℤ} (hn : 0 ≤ n)
    (hgn : n29_good x (n34_l_s x c₀ n)) (hg0 : n29_good x (-n34_l_s x c₀ 0)) :
    n39_nu x a c₀ * (2 * π * I * n39_R x c₀ ((a - c₀) / z9_b x) n) = n34_l_t x a c₀ n := by
  -- `c₀ ∉ ½ + ℕ`
  have hc : ∀ m : ℕ, c₀ ≠ m + 1 / 2 := by
    intro m hm
    apply hg0 m 0
    have hb := n33_b_ne hx
    have hb2 := n33_b_sq hx
    have e := n39_b_mul_s hx c₀ 0
    have e2 : z9_b x * (I * ((m + 1 / 2) / z9_b x + (((0 : ℕ) : ℂ) + 1 / 2) * z9_b x)) =
        I * ((m + 1 / 2) + (1 / 2) * z9_b x ^ 2) := by
      rw [mul_left_comm, mul_add, mul_div_cancel₀ _ hb]; push_cast; ring
    have e3 : n34_l_s x c₀ 0 = I * ((m + 1 / 2) / z9_b x + (((0 : ℕ) : ℂ) + 1 / 2) * z9_b x) := by
      apply mul_left_cancel₀ hb
      rw [e, e2, hm, hb2]; push_cast; ring
    rw [e3]
  set V : Set ℂ := {x' | x' ∈ slitPlane ∧ n29_good x' (n34_l_s x' c₀ n) ∧
    n29_good x' (-n34_l_s x' c₀ 0)}
  set f : ℂ → ℂ := fun x' ↦ n39_nu x' a c₀ * (2 * π * I * n39_R x' c₀ ((a - c₀) / z9_b x') n)
  set g : ℂ → ℂ := fun x' ↦ n34_l_t x' a c₀ n
  -- `V` is open
  have hgo : ∀ (m : ℤ) (σ : ℂ),
      IsOpen {x' : ℂ | x' ∈ slitPlane ∧ n29_good x' (σ * n34_l_s x' c₀ m)} := by
    intro m σ
    refine isOpen_iff_mem_nhds.2 fun x' hx' ↦ ?_
    have hc' : ContinuousAt (fun z : ℂ ↦ (z, σ * n34_l_s z c₀ m)) x' :=
      continuousAt_id.prodMk (continuousAt_const.mul
        ((n39_s_diff m (p := (x', c₀)) hx'.1).continuousAt.comp
          (f := fun z : ℂ ↦ (z, c₀)) (by fun_prop)))
    filter_upwards [isOpen_slitPlane.mem_nhds hx'.1, hc'.eventually
      (n34_e_good_eventually hx'.1 hx'.2)] with z h1 h2
    exact ⟨h1, h2⟩
  have hVo : IsOpen V := by
    have e : V = {x' : ℂ | x' ∈ slitPlane ∧ n29_good x' (1 * n34_l_s x' c₀ n)} ∩
        {x' : ℂ | x' ∈ slitPlane ∧ n29_good x' ((-1) * n34_l_s x' c₀ 0)} := by
      ext z; simp only [V, mem_ofPred_eq, mem_inter_iff, one_mul, neg_one_mul]; tauto
    rw [e]; exact (hgo n 1).inter (hgo 0 (-1))
  -- `V` is the cut plane minus a countable set
  have hVc : V = slitPlane \ (slitPlane \ V) := by
    ext z; simp only [Set.mem_sdiff, not_and, not_not]; constructor
    · intro h; exact ⟨h.1, fun _ ↦ h⟩
    · intro h; exact h.2 h.1
  have hBc : (slitPlane \ V).Countable := by
    refine (n39_badSet_countable c₀ n).mono fun z hz ↦ ?_
    obtain ⟨hz1, hz2⟩ := hz
    simp only [V, mem_ofPred_eq, not_and_or] at hz2
    rcases hz2 with h | h | h
    · exact absurd hz1 h
    · obtain ⟨m, m', e⟩ := n39_bad_s hz1 hn h
      exact Or.inl (Or.inl (Or.inl ⟨(m, m'), e.symm⟩))
    · obtain ⟨m, m', e⟩ := n39_bad_s0 hz1 hc h
      exact Or.inl (Or.inl (Or.inr ⟨(m, m'), e.symm⟩))
  have hVp : IsPreconnected V := by
    rw [hVc]; exact isPreconnected_slitPlane_diff_countable hBc
  -- holomorphy on `V`
  have hfd : DifferentiableOn ℂ f V := by
    intro z hz
    have hz0 := slitPlane_ne_zero hz.1
    have h1 := (n39_nu_diff (p := (z, a, c₀)) hz.1 hz.2.2).comp z
      (f := fun z : ℂ ↦ (z, a, c₀)) (by fun_prop)
    have hv : DifferentiableAt ℂ (fun z : ℂ ↦ ((z, c₀), (a - c₀) / z9_b z)) z := by
      refine (by fun_prop : DifferentiableAt ℂ (fun z : ℂ ↦ (z, c₀)) z).prodMk ?_
      exact (differentiableAt_const _).div (n33_differentiableAt_b hz.1) (n33_b_ne hz.1)
    have h2 := (n39_R_diff n (q := ((z, c₀), (a - c₀) / z9_b z)) hz.1 hz.2.1).comp z hv
    exact (h1.mul (h2.const_mul _)).differentiableWithinAt
  have hgd : DifferentiableOn ℂ g V := fun z _ ↦
    ((n39_t_diff hn).differentiableAt.comp z
      (by fun_prop : DifferentiableAt ℂ (fun z : ℂ ↦ (z, a, c₀)) z)).differentiableWithinAt
  -- a point of the upper half plane where the products do not vanish
  obtain ⟨x₁, hx₁, hx₁c⟩ : ∃ x₁ : ℂ, 0 < x₁.im ∧ x₁ ∉ n39_badSet c₀ n := by
    have hd := (n39_badSet_countable c₀ n).dense_compl ℂ
    obtain ⟨z, hz1, hz2⟩ := hd.inter_open_nonempty {z : ℂ | 0 < z.im}
      (isOpen_lt continuous_const continuous_im) ⟨I, by simp⟩
    exact ⟨z, hz1, hz2⟩
  have hx₁s : x₁ ∈ slitPlane := Or.inr hx₁.ne'
  have hx₁V : x₁ ∈ V := by
    refine ⟨hx₁s, fun m m' e ↦ hx₁c ?_, fun m m' e ↦ hx₁c ?_⟩
    · obtain ⟨m₁, m₂, e'⟩ := n39_bad_s hx₁s hn (fun h ↦ h m m' e)
      exact Or.inl (Or.inl (Or.inl ⟨(m₁, m₂), e'.symm⟩))
    · obtain ⟨m₁, m₂, e'⟩ := n39_bad_s0 hx₁s hc (fun h ↦ h m m' e)
      exact Or.inl (Or.inl (Or.inr ⟨(m₁, m₂), e'.symm⟩))
  have hD₁ : z9_D x₁ (n34_l_s x₁ c₀ 0) ≠ 0 := fun h ↦ by
    obtain ⟨i, l, e⟩ := n39_bad_D hx₁ hc h
    exact hx₁c (Or.inl (Or.inr ⟨(i, l), e.symm⟩))
  have hN₁ : z9_N x₁ (n34_l_s x₁ c₀ n) ≠ 0 := fun h ↦ by
    obtain ⟨j, l, e⟩ := n39_bad_N hx₁ hn h
    exact hx₁c (Or.inr ⟨(j, l), e.symm⟩)
  -- `f = g` near `x₁`
  have hev : f =ᶠ[𝓝 x₁] g := by
    have hcs : ∀ m : ℤ, ContinuousAt (fun z : ℂ ↦ n34_l_s z c₀ m) x₁ := fun m ↦
      (n39_s_diff m (p := (x₁, c₀)) hx₁s).continuousAt.comp
        (f := fun z : ℂ ↦ (z, c₀)) (by fun_prop)
    have hcD : ContinuousAt (fun z : ℂ ↦ z9_D z (n34_l_s z c₀ 0)) x₁ :=
      (n34_e_continuousAt_D hx₁ _).comp (f := fun z : ℂ ↦ (z, n34_l_s z c₀ 0))
        (continuousAt_id.prodMk (hcs 0))
    have hcN : ContinuousAt (fun z : ℂ ↦ z9_N z (n34_l_s z c₀ n)) x₁ :=
      (n34_e_continuousAt_N hx₁ _).comp (f := fun z : ℂ ↦ (z, n34_l_s z c₀ n))
        (continuousAt_id.prodMk (hcs n))
    filter_upwards [hcD.eventually_ne hD₁, hcN.eventually_ne hN₁,
      (isOpen_lt continuous_const continuous_im).mem_nhds hx₁] with z h1 h2 h3
    simp only [f, g]
    rw [n39_nu_upper h3, n39_R_upper h3]
    exact n34_l_nu_res h3 a c₀ n h1 h2
  have hxV : x ∈ V := ⟨hx, hgn, hg0⟩
  exact (hfd.analyticOnNhd hVo).eqOn_of_preconnected_of_eventuallyEq (hgd.analyticOnNhd hVo)
    hVp hx₁V hev hxV

end MockTheta.N39
