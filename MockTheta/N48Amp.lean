module

public import MockTheta.N48Base
public import MockTheta.LemmaP252d
public import QSeries.Analytic.TaylorBall
import Mathlib.Tactic

/-!
# The uniform amplitude expansion (v216 Lemma P260 (c), (d))

For `ξ^N = 1`, `δ > 0` and every `K`: uniformly for `|w| ≤ 1` with `|1 − wξ^r| ≥ δ` (`r < N`) and
`τ ∈ 𝒮` small, `e^{τ/8 + LA} = e^{q₀(w)}·Σ_{k<K} e_k(w)τ^k + O(|τ|^K)` (`n48_amp_hyp`).

With `x = wξ^r` and `ε = 2rτ`, `z_r = x·e^{−ε}`. The functions `F₀ = Li₂` (the continuation
`Li2c`), `F₁ = −log(1 − ·)`, `F_{n+2} = Li_{−n}` (`n48_aF`) satisfy
`d/dε F_n(xe^{−ε}) = −F_{n+1}(xe^{−ε})` (`n48_aHasDeriv`). On the compact set `|x| ≤ 1`,
`|1 − x| ≥ δ`, and `|ε| ≤ R = min(1, δ/4)`, `xe^{−ε}` stays in `ℂ ∖ [1, ∞)` with
`|1 − xe^{−ε}| ≥ δ/2` (`n48_aMem`), so `|F_n(xe^{−ε})|` is bounded there (compactness), and the
Taylor remainders in `ε` are uniform (`n48_aTaylor`, from `QSeries.Analytic.TaylorBall`).
Together with Lemma P191 for `R(z_r, Nτ)` this gives `LA = Σ_{m<M} q_m(w)τ^m + O(|τ|^M)`
(`n48_aLA`); the exponential is handled as in `amp_boundI` of v190 (`n48_aExp`).
-/

@[expose] public section

open Complex Finset Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N48

open MockTheta.V189 MockTheta.V190

/-! ### The chain `Li₂ → Li₁ → Li₀ → Li₋₁ → …` -/

/-- `F₀ = Li₂` (continued to `ℂ ∖ [1, ∞)`), `F_{n+1} = Li_{1−n}` (`n48_Lc n`). -/
def n48_aF : ℕ → ℂ → ℂ
  | 0, z => Li2c z
  | n + 1, z => n48_Lc n z

lemma n48_aF_succ (n : ℕ) (z : ℂ) : n48_aF (n + 1) z = n48_Lc n z := rfl

lemma n48_aF_diff (n : ℕ) {z : ℂ} (hz : z ∈ Uslit) : DifferentiableAt ℂ (n48_aF n) z := by
  rcases n with _ | n
  · exact (hasDerivAt_Li2c hz).differentiableAt
  · exact n48_differentiableAt_Lc hz n

lemma n48_aHasDeriv (x : ℂ) (n : ℕ) {e : ℂ} (h : x * cexp (-e) ∈ Uslit) :
    HasDerivAt (fun e ↦ n48_aF n (x * cexp (-e))) (-n48_aF (n + 1) (x * cexp (-e))) e := by
  have hz : HasDerivAt (fun e ↦ x * cexp (-e)) (-(x * cexp (-e))) e := by
    have := ((hasDerivAt_neg e).cexp).const_mul x
    convert this using 1; ring
  rcases n with _ | _ | n
  · have h1 := (hasDerivAt_Li2c h).comp e hz
    have h2 : HasDerivAt (fun e ↦ n48_aF 0 (x * cexp (-e)))
        (fL (x * cexp (-e)) * -(x * cexp (-e))) e := h1
    convert h2 using 1
    change -n48_Lc 0 (x * cexp (-e)) = _
    simp only [n48_Lc]
    by_cases h0 : x * cexp (-e) = 0
    · rw [h0]; simp
    · generalize x * cexp (-e) = z at h0 ⊢
      rw [fL_eq h0]; field_simp
  · exact (V213.P252.hasDerivAt_logE h).neg
  · have hne : x * cexp (-e) ≠ 1 := fun h1 ↦ by
      have := slitPlane_ne_zero h
      rw [h1, sub_self] at this; exact this rfl
    exact V213.P252.hasDerivAt_LE x n hne

lemma n48_aOpen (x : ℂ) : IsOpen {e : ℂ | x * cexp (-e) ∈ Uslit} :=
  isOpen_Ud.preimage (by fun_prop)

lemma n48_aIter (x : ℂ) (m : ℕ) : ∀ n : ℕ,
    Set.EqOn (iteratedDeriv m (fun e ↦ n48_aF n (x * cexp (-e))))
      (fun e ↦ (-1) ^ m * n48_aF (n + m) (x * cexp (-e))) {e : ℂ | x * cexp (-e) ∈ Uslit} := by
  induction m with
  | zero => intro n e _; simp
  | succ m ih =>
    intro n e he
    have hd : Set.EqOn (deriv (fun e ↦ n48_aF n (x * cexp (-e))))
        (fun e ↦ (-1) * n48_aF (n + 1) (x * cexp (-e))) {e : ℂ | x * cexp (-e) ∈ Uslit} :=
      fun y hy ↦ by rw [(n48_aHasDeriv x n hy).deriv]; ring
    rw [iteratedDeriv_succ', hd.iteratedDeriv_of_isOpen (n48_aOpen x) m he,
      iteratedDeriv_const_mul_field, ih (n + 1) he]
    simp only
    rw [show n + 1 + m = n + (m + 1) by ring, pow_succ]
    ring

/-! ### Uniform bounds -/

/-- The compact set `|x| ≤ 1`, `|1 − x| ≥ δ`. -/
def n48_aS (δ : ℝ) : Set ℂ := closedBall 0 1 ∩ {x | δ ≤ ‖1 - x‖}

/-- The radius `R = min(1, δ/4)` in the variable `ε`. -/
def n48_aR (δ : ℝ) : ℝ := min 1 (δ / 4)

lemma n48_aR_pos {δ : ℝ} (hδ : 0 < δ) : 0 < n48_aR δ := lt_min one_pos (by linarith)

lemma n48_aS_compact (δ : ℝ) : IsCompact (n48_aS δ) :=
  (isCompact_closedBall 0 1).inter_right (isClosed_le continuous_const (by fun_prop))

lemma n48_aMem {δ : ℝ} (hδ : 0 < δ) {x e : ℂ} (hx : x ∈ n48_aS δ) (he : ‖e‖ ≤ n48_aR δ) :
    x * cexp (-e) ∈ Uslit ∧ δ / 2 ≤ ‖1 - x * cexp (-e)‖ := by
  have hx1 : ‖x‖ ≤ 1 := by simpa using hx.1
  have hxd : δ ≤ ‖1 - x‖ := hx.2
  have hR1 : n48_aR δ ≤ 1 := min_le_left _ _
  have hR2 : n48_aR δ ≤ δ / 4 := min_le_right _ _
  have hd : ‖x * cexp (-e) - x‖ ≤ δ / 2 := by
    rw [show x * cexp (-e) - x = x * (cexp (-e) - 1) by ring, norm_mul]
    have h2 := Complex.norm_exp_sub_one_le (x := -e) (by rw [norm_neg]; linarith)
    rw [norm_neg] at h2
    calc ‖x‖ * ‖cexp (-e) - 1‖ ≤ 1 * (2 * ‖e‖) := by gcongr
      _ ≤ δ / 2 := by linarith
  refine ⟨?_, ?_⟩
  · rw [mem_Ud]
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    set z := x * cexp (-e)
    have hre : x.re ≤ 1 := (Complex.re_le_norm x).trans hx1
    have hsq : ‖1 - x‖ ^ 2 ≤ ‖z - x‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [sub_re, one_re, sub_im, one_im, h2]
      nlinarith
    have := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
    linarith
  · have := norm_sub_norm_le (1 - x) (x * cexp (-e) - x)
    rw [show 1 - x - (x * cexp (-e) - x) = 1 - x * cexp (-e) by ring] at this
    linarith

/-- `|F_n(xe^{−ε})| ≤ B` on `|x| ≤ 1`, `|1 − x| ≥ δ`, `|ε| ≤ R`. -/
lemma n48_aBound {δ : ℝ} (hδ : 0 < δ) (n : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ n48_aS δ, ∀ e : ℂ,
    ‖e‖ ≤ n48_aR δ → ‖n48_aF n (x * cexp (-e))‖ ≤ B := by
  have hK : IsCompact (n48_aS δ ×ˢ closedBall (0 : ℂ) (n48_aR δ)) :=
    (n48_aS_compact δ).prod (isCompact_closedBall _ _)
  have hc : ContinuousOn (fun p : ℂ × ℂ ↦ n48_aF n (p.1 * cexp (-p.2)))
      (n48_aS δ ×ˢ closedBall (0 : ℂ) (n48_aR δ)) := by
    intro p hp
    have hp2 : ‖p.2‖ ≤ n48_aR δ := by simpa using hp.2
    have hm := (n48_aMem hδ hp.1 hp2).1
    exact ((n48_aF_diff n hm).continuousAt.comp
      (f := fun p : ℂ × ℂ ↦ p.1 * cexp (-p.2)) (by fun_prop)).continuousWithinAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max B 0, le_max_right _ _, fun x hx e he ↦ ?_⟩
  exact (hB (x, e) ⟨hx, by simpa using he⟩).trans (le_max_left _ _)

/-- **Uniform Taylor expansion in `ε`**: `|F_n(xe^{−ε}) − Σ_{j<L}(−1)^jF_{n+j}(x)ε^j/j!| ≤
2B(|ε|/R)^L` for `|ε| ≤ R/2`. -/
lemma n48_aTaylor {δ : ℝ} (hδ : 0 < δ) (n : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ n48_aS δ, ∀ e : ℂ,
    ‖e‖ ≤ n48_aR δ / 2 → ∀ L : ℕ,
    ‖n48_aF n (x * cexp (-e)) -
      ∑ j ∈ range L, (-1) ^ j * n48_aF (n + j) x / j.factorial * e ^ j‖ ≤
      2 * B * (‖e‖ / n48_aR δ) ^ L := by
  obtain ⟨B, hB0, hB⟩ := n48_aBound hδ n
  have hR := n48_aR_pos hδ
  refine ⟨B, hB0, fun x hx e he L ↦ ?_⟩
  have hdiff : DifferentiableOn ℂ (fun e ↦ n48_aF n (x * cexp (-e)))
      (closedBall 0 (n48_aR δ)) := fun y hy ↦
    (n48_aHasDeriv x n (n48_aMem hδ hx (by simpa using hy)).1).differentiableAt
      |>.differentiableWithinAt
  have h := QSeries.Analytic.norm_sub_taylor_le_of_sphere hR hdiff
    (fun y hy ↦ hB x hx y (by simp at hy; linarith)) L he
  have h0 : (0 : ℂ) ∈ {e : ℂ | x * cexp (-e) ∈ Uslit} :=
    (n48_aMem hδ hx (by simp; linarith)).1
  have hs : ∑ j ∈ range L, iteratedDeriv j (fun e ↦ n48_aF n (x * cexp (-e))) 0 /
      j.factorial * e ^ j =
      ∑ j ∈ range L, (-1) ^ j * n48_aF (n + j) x / j.factorial * e ^ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [n48_aIter x j n h0]
    simp
  rw [← hs]; exact h

/-! ### One term of the amplitude exponent -/

/-- The `r`-th term of `LA` with `x = wξ^r`: `(Li₂(z) − Li₂(x))/(2Nτ) − ½log(1 − z) + R(z, Nτ)`,
`z = x·e^{−2rτ}`. -/
def n48_aT (N : ℕ) (x : ℂ) (r : ℕ) (τ : ℂ) : ℂ :=
  (V210.Li2 (x * cexp (-(2 * r * τ))) - V210.Li2 x) / (2 * N * τ) -
    Complex.log (1 - x * cexp (-(2 * r * τ))) / 2 + Rrem (x * cexp (-(2 * r * τ))) (N * τ)

/-- Its expansion `Σ_{m<M} γ(N, r, m)·Li_{1−m}(x)·τ^m`. -/
def n48_aP (N : ℕ) (x : ℂ) (r M : ℕ) (τ : ℂ) : ℂ :=
  ∑ m ∈ range M, n48_gam N r m * n48_Lc m x * τ ^ m

/-- The Taylor polynomial `Σ_{j<L}(−1)^jF_{n+j}(x)ε^j/j!` of `ε ↦ F_n(xe^{−ε})`. -/
def n48_aTP (n L : ℕ) (x e : ℂ) : ℂ :=
  ∑ j ∈ range L, (-1) ^ j * n48_aF (n + j) x / j.factorial * e ^ j

/-- The expansion collects the Taylor polynomials of the three parts of the `r`-th term. -/
lemma n48_aP_eq (N : ℕ) (hN : (N : ℂ) ≠ 0) (x : ℂ) (r M : ℕ) {τ : ℂ} (hτ : τ ≠ 0) :
    n48_aP N x r M τ =
      (n48_aTP 0 (M + 1) x (2 * r * τ) - n48_aF 0 x) / (2 * N * τ) +
      n48_aTP 1 M x (2 * r * τ) / 2 +
      ∑ k ∈ range M, bc (k + 1) * (2 * (N * τ)) ^ (2 * k + 1) *
        n48_aTP (2 * k + 2) (M - (2 * k + 1)) x (2 * r * τ) := by
  unfold n48_aP n48_gam
  simp only [add_mul, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · rw [n48_aTP, Finset.sum_range_succ']
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, add_zero, mul_one, div_one, one_mul]
      rw [add_sub_cancel_right, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [zero_add, n48_aF_succ]
      have hf : ((m + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      field_simp
      ring
    · rw [n48_aTP, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [add_comm 1 m, n48_aF_succ]
      have hf : ((m).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      field_simp
      ring
  · simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm' (t' := range M) (s' := fun k ↦ Ico (2 * k + 1) M) (fun m k ↦ by
      simp only [mem_range, mem_Ico]; omega)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_Ico_eq_sum_range, n48_aTP, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : 2 * k + 1 + j - 2 * k - 1 = j := by omega
    rw [hj, show 2 * k + 2 + j = (2 * k + 1 + j) + 1 by ring, n48_aF_succ]
    ring

/-- **One term, uniformly**: `|T_r − Σ_{m<M} γ(N, r, m)Li_{1−m}(x)τ^m| ≤ C|τ|^M` for `τ ∈ 𝒮`
small, `r < N`, `|x| ≤ 1`, `|1 − x| ≥ δ`. -/
lemma n48_aTerm {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ) (M : ℕ) :
    ∃ ρ > 0, ∃ C : ℝ, ∀ τ ∈ Sec, ‖τ‖ ≤ ρ → ∀ r < N, ∀ x ∈ n48_aS δ,
      ‖n48_aT N x r τ - n48_aP N x r M τ‖ ≤ C * ‖τ‖ ^ M := by
  choose B hB0 hB using fun n ↦ n48_aTaylor hδ n
  set R := n48_aR δ with hRdef
  have hR : 0 < R := n48_aR_pos hδ
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set c : ℝ := 2 * N / R with hc
  have hc0 : 0 ≤ c := by positivity
  set CA : ℝ := 2 * B 0 * c ^ (M + 1) / (2 * N)
  set CB : ℝ := B 1 * c ^ M
  set CC : ℝ := ∑ k ∈ range M, ‖bc (k + 1)‖ * (2 * N) ^ (2 * k + 1) *
    (2 * B (2 * k + 2) * c ^ (M - (2 * k + 1)))
  set CR : ℝ := CP191 (M + 1) * N ^ (2 * M + 1) / (δ / 2) ^ (2 * M + 1)
  refine ⟨min 1 (R / (4 * N)), lt_min one_pos (by positivity), CA + CB + CC + CR,
    fun τ hτ hτρ r hr x hx ↦ ?_⟩
  have hτ0 : τ ≠ 0 := Sec_ne hτ
  have hτn : 0 < ‖τ‖ := norm_pos_iff.2 hτ0
  have hτ1 : ‖τ‖ ≤ 1 := hτρ.trans (min_le_left _ _)
  have hτR : ‖τ‖ ≤ R / (4 * N) := hτρ.trans (min_le_right _ _)
  have hpow : ∀ a, M ≤ a → ‖τ‖ ^ a ≤ ‖τ‖ ^ M := fun a ha ↦
    pow_le_pow_of_le_one (norm_nonneg _) hτ1 ha
  set e : ℂ := 2 * r * τ with he
  have hen : ‖e‖ = 2 * r * ‖τ‖ := by
    simp only [e, norm_mul, Complex.norm_natCast]; norm_num
  have hrN : (r : ℝ) ≤ N := by exact_mod_cast hr.le
  have he1 : ‖e‖ ≤ 2 * N * ‖τ‖ := by rw [hen]; gcongr
  have he2 : ‖e‖ ≤ R / 2 := by
    calc ‖e‖ ≤ 2 * N * ‖τ‖ := he1
      _ ≤ 2 * N * (R / (4 * N)) := by gcongr
      _ = R / 2 := by field_simp; ring
  have heR : ‖e‖ / R ≤ c * ‖τ‖ := by
    calc ‖e‖ / R ≤ 2 * N * ‖τ‖ / R := by gcongr
      _ = c * ‖τ‖ := by rw [hc]; ring
  have heRL : ∀ L, (‖e‖ / R) ^ L ≤ (c * ‖τ‖) ^ L := fun L ↦
    pow_le_pow_left₀ (by positivity) heR L
  set z := x * cexp (-e) with hz
  obtain ⟨hzU, hzd⟩ := n48_aMem hδ hx (by linarith : ‖e‖ ≤ R)
  have hx1 : ‖x‖ ≤ 1 := by simpa using hx.1
  have hxne : x ≠ 1 := fun h ↦ by
    have h2 : δ ≤ ‖1 - x‖ := hx.2
    rw [h, sub_self, norm_zero] at h2; linarith
  have hzn : ‖z‖ ≤ 1 := by
    rw [hz, norm_mul, Complex.norm_exp]
    have hre : (-e).re = -(2 * r * τ.re) := by simp [e]
    have h2 : Real.exp (-e).re ≤ 1 := by
      rw [hre, Real.exp_le_one_iff]
      have := hτ.1
      have : (0 : ℝ) ≤ r := r.cast_nonneg
      nlinarith
    calc ‖x‖ * Real.exp (-e).re ≤ 1 * 1 := by gcongr
      _ = 1 := by ring
  have hzne : z ≠ 1 := fun h ↦ slitPlane_ne_zero hzU (by rw [← hz, h, sub_self])
  -- the term in the variables `F_n`
  have hSN := n48_Sec_nat hN hτ
  have hRK := (lemmaP191 (K := M + 1) (by omega) hSN).2.2.2 (δ / 2) (by positivity) z hzn hzd
  have hK1 : 2 * (M + 1) - 1 = 2 * M + 1 := by omega
  rw [hK1] at hRK
  have hRrem : Rrem z (N * τ) = ∑ k ∈ range M, bc (k + 1) * (2 * (N * τ)) ^ (2 * k + 1) *
      n48_aF (2 * k + 2) z + RK (M + 1) z (N * τ) := by
    have h2 : ∀ k, n48_aF (2 * k + 2) z = Lneg (2 * k) z := fun k ↦ rfl
    rw [RK, Nat.add_sub_cancel]; simp only [h2]; ring
  have hT : n48_aT N x r τ = (n48_aF 0 z - n48_aF 0 x) / (2 * N * τ) + n48_aF 1 z / 2 +
      (∑ k ∈ range M, bc (k + 1) * (2 * (N * τ)) ^ (2 * k + 1) * n48_aF (2 * k + 2) z +
        RK (M + 1) z (N * τ)) := by
    rw [n48_aT, ← hRrem]
    change (V210.Li2 z - V210.Li2 x) / (2 * N * τ) - Complex.log (1 - z) / 2 + Rrem z (N * τ) =
      (Li2c z - Li2c x) / (2 * N * τ) + n48_Lc 0 z / 2 + Rrem z (N * τ)
    rw [Li2c_eq_Li2 hzn hzne, Li2c_eq_Li2 hx1 hxne, n48_Lc]
    ring
  rw [n48_aP_eq N hNc x r M hτ0] at *
  set TA := n48_aTP 0 (M + 1) x e
  set TB := n48_aTP 1 M x e
  have hdiff : n48_aT N x r τ - ((TA - n48_aF 0 x) / (2 * N * τ) + TB / 2 +
      ∑ k ∈ range M, bc (k + 1) * (2 * (N * τ)) ^ (2 * k + 1) *
        n48_aTP (2 * k + 2) (M - (2 * k + 1)) x e) =
      (n48_aF 0 z - TA) / (2 * N * τ) + (n48_aF 1 z - TB) / 2 +
      ∑ k ∈ range M, bc (k + 1) * (2 * (N * τ)) ^ (2 * k + 1) *
        (n48_aF (2 * k + 2) z - n48_aTP (2 * k + 2) (M - (2 * k + 1)) x e) +
      RK (M + 1) z (N * τ) := by
    rw [hT]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hdiff]
  -- the four bounds
  have hA : ‖(n48_aF 0 z - TA) / (2 * N * τ)‖ ≤ CA * ‖τ‖ ^ M := by
    have h : ‖n48_aF 0 z - TA‖ ≤ 2 * B 0 * (‖e‖ / R) ^ (M + 1) := hB 0 x hx e he2 (M + 1)
    rw [norm_div]
    have h2 : ‖(2 : ℂ) * N * τ‖ = 2 * N * ‖τ‖ := by
      simp only [norm_mul, Complex.norm_natCast]; norm_num
    rw [h2, div_le_iff₀ (by positivity)]
    calc ‖n48_aF 0 z - TA‖ ≤ 2 * B 0 * (‖e‖ / R) ^ (M + 1) := h
      _ ≤ 2 * B 0 * (c * ‖τ‖) ^ (M + 1) :=
          mul_le_mul_of_nonneg_left (heRL _) (by have := hB0 0; positivity)
      _ = CA * ‖τ‖ ^ M * (2 * N * ‖τ‖) := by simp only [CA]; field_simp; ring
  have hBb : ‖(n48_aF 1 z - TB) / 2‖ ≤ CB * ‖τ‖ ^ M := by
    have h : ‖n48_aF 1 z - TB‖ ≤ 2 * B 1 * (‖e‖ / R) ^ M := hB 1 x hx e he2 M
    rw [norm_div, Complex.norm_two, div_le_iff₀ two_pos]
    calc ‖n48_aF 1 z - TB‖ ≤ 2 * B 1 * (‖e‖ / R) ^ M := h
      _ ≤ 2 * B 1 * (c * ‖τ‖) ^ M :=
          mul_le_mul_of_nonneg_left (heRL _) (by have := hB0 1; positivity)
      _ = CB * ‖τ‖ ^ M * 2 := by simp only [CB]; ring
  have hC : ‖∑ k ∈ range M, bc (k + 1) * (2 * (N * τ)) ^ (2 * k + 1) *
      (n48_aF (2 * k + 2) z - n48_aTP (2 * k + 2) (M - (2 * k + 1)) x e)‖ ≤ CC * ‖τ‖ ^ M := by
    refine (norm_sum_le _ _).trans ?_
    simp only [CC, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have h : ‖n48_aF (2 * k + 2) z - n48_aTP (2 * k + 2) (M - (2 * k + 1)) x e‖ ≤
        2 * B (2 * k + 2) * (‖e‖ / R) ^ (M - (2 * k + 1)) :=
      hB (2 * k + 2) x hx e he2 (M - (2 * k + 1))
    rw [norm_mul, norm_mul, norm_pow]
    have h2 : ‖(2 : ℂ) * (N * τ)‖ = 2 * N * ‖τ‖ := by
      simp only [norm_mul, Complex.norm_natCast]; norm_num; ring
    rw [h2]
    have hp := hpow (2 * k + 1 + (M - (2 * k + 1))) (by omega)
    calc ‖bc (k + 1)‖ * (2 * N * ‖τ‖) ^ (2 * k + 1) *
          ‖n48_aF (2 * k + 2) z - n48_aTP (2 * k + 2) (M - (2 * k + 1)) x e‖
        ≤ ‖bc (k + 1)‖ * (2 * N * ‖τ‖) ^ (2 * k + 1) *
          (2 * B (2 * k + 2) * (c * ‖τ‖) ^ (M - (2 * k + 1))) := by
          gcongr
          exact h.trans (mul_le_mul_of_nonneg_left (heRL _)
            (by have := hB0 (2 * k + 2); positivity))
      _ = ‖bc (k + 1)‖ * (2 * N) ^ (2 * k + 1) * (2 * B (2 * k + 2) * c ^ (M - (2 * k + 1))) *
          ‖τ‖ ^ (2 * k + 1 + (M - (2 * k + 1))) := by ring
      _ ≤ ‖bc (k + 1)‖ * (2 * N) ^ (2 * k + 1) * (2 * B (2 * k + 2) * c ^ (M - (2 * k + 1))) *
          ‖τ‖ ^ M := by
          have := hB0 (2 * k + 2)
          exact mul_le_mul_of_nonneg_left hp (by positivity)
  have hD : ‖RK (M + 1) z (N * τ)‖ ≤ CR * ‖τ‖ ^ M := by
    refine hRK.trans ?_
    have h2 : ‖(N : ℂ) * τ‖ = N * ‖τ‖ := by simp only [norm_mul, Complex.norm_natCast]
    rw [h2, mul_pow]
    have hCP : 0 ≤ CP191 (M + 1) := by unfold CP191 EN; positivity
    calc CP191 (M + 1) * ((N : ℝ) ^ (2 * M + 1) * ‖τ‖ ^ (2 * M + 1)) / (δ / 2) ^ (2 * M + 1)
        = CR * ‖τ‖ ^ (2 * M + 1) := by simp only [CR]; ring
      _ ≤ CR * ‖τ‖ ^ M := by
          exact mul_le_mul_of_nonneg_left (hpow _ (by omega))
            (div_nonneg (mul_nonneg hCP (by positivity)) (by positivity))
  calc _ ≤ ‖(n48_aF 0 z - TA) / (2 * N * τ) + (n48_aF 1 z - TB) / 2 +
        ∑ k ∈ range M, bc (k + 1) * (2 * (N * τ)) ^ (2 * k + 1) *
          (n48_aF (2 * k + 2) z - n48_aTP (2 * k + 2) (M - (2 * k + 1)) x e)‖ +
        ‖RK (M + 1) z (N * τ)‖ := norm_add_le _ _
    _ ≤ ‖(n48_aF 0 z - TA) / (2 * N * τ)‖ + ‖(n48_aF 1 z - TB) / 2‖ +
        ‖∑ k ∈ range M, bc (k + 1) * (2 * (N * τ)) ^ (2 * k + 1) *
          (n48_aF (2 * k + 2) z - n48_aTP (2 * k + 2) (M - (2 * k + 1)) x e)‖ +
        ‖RK (M + 1) z (N * τ)‖ := by gcongr; exact norm_add₃_le
    _ ≤ CA * ‖τ‖ ^ M + CB * ‖τ‖ ^ M + CC * ‖τ‖ ^ M + CR * ‖τ‖ ^ M := by gcongr
    _ = (CA + CB + CC + CR) * ‖τ‖ ^ M := by ring

/-! ### The amplitude exponent -/

lemma n48_aZ (ξ w τ : ℂ) (r : ℕ) :
    n48_z ξ (1 * w) τ r = w * ξ ^ r * cexp (-(2 * r * τ)) := by
  rw [n48_z, n48_q, mul_pow, ← Complex.exp_nat_mul, one_mul]
  ring_nf

lemma n48_aMemS {N : ℕ} (hN : 0 < N) {ξ : ℂ} (hξ : ξ ^ N = 1) {δ : ℝ} {w : ℂ} (hw : ‖w‖ ≤ 1)
    (hδw : ∀ r < N, δ ≤ ‖1 - w * ξ ^ r‖) {r : ℕ} (hr : r < N) : w * ξ ^ r ∈ n48_aS δ := by
  refine ⟨?_, hδw r hr⟩
  rw [mem_closedBall_zero_iff, norm_mul, norm_pow, n48_norm_xi hN hξ, one_pow, mul_one]
  exact hw

/-- **The amplitude exponent** (v216 Lemma P260 (c), (d)): `LA = Σ_{m<M} q_m(w)τ^m + O(|τ|^M)`
uniformly for `|w| ≤ 1`, `|1 − wξ^r| ≥ δ`. -/
theorem n48_aLA {N : ℕ} (hN : 0 < N) {ξ : ℂ} (hξ : ξ ^ N = 1) {δ : ℝ} (hδ : 0 < δ) (M : ℕ) :
    ∃ ρ > 0, ∃ C : ℝ, ∀ τ ∈ Sec, ‖τ‖ ≤ ρ → ∀ w : ℂ, ‖w‖ ≤ 1 →
      (∀ r < N, δ ≤ ‖1 - w * ξ ^ r‖) →
      ‖n48_LA N ξ w 1 τ - ∑ m ∈ range M, n48_qc N ξ w m * τ ^ m‖ ≤ C * ‖τ‖ ^ M := by
  obtain ⟨ρ, hρ, C, hC⟩ := n48_aTerm hN hδ M
  refine ⟨ρ, hρ, N * C, fun τ hτ hτρ w hw hδw ↦ ?_⟩
  have hLA : n48_LA N ξ w 1 τ = ∑ r ∈ range N, n48_aT N (w * ξ ^ r) r τ := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [n48_aZ, n48_aT]
  have hQ : ∑ m ∈ range M, n48_qc N ξ w m * τ ^ m =
      ∑ r ∈ range N, n48_aP N (w * ξ ^ r) r M τ := by
    simp only [n48_qc, n48_aP, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hLA, hQ, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ r ∈ range N, ‖n48_aT N (w * ξ ^ r) r τ - n48_aP N (w * ξ ^ r) r M τ‖
      ≤ ∑ r ∈ range N, C * ‖τ‖ ^ M := Finset.sum_le_sum fun r hr ↦
        hC τ hτ hτρ r (mem_range.1 hr) _ (n48_aMemS hN hξ hw hδw (mem_range.1 hr))
    _ = N * C * ‖τ‖ ^ M := by rw [Finset.sum_const, card_range, nsmul_eq_mul]; ring

/-! ### The exponential -/

/-- `e^{q₀ + Σ_{m<M} q_mτ^m + D} = e^{q₀}(Σ_{k<K} e_kτ^k + O(|τ|^K))` for `|D| ≤ C_D|τ|^K`, with
a constant depending only on the bounds for `q₀`, `q_m` and on `C_D`. -/
lemma n48_aExp {M K : ℕ} (hKM : K ≤ M) {A0 CD : ℝ} (hCD : 0 ≤ CD) {Q : ℕ → ℝ} {q0 D τ : ℂ}
    {q : ℕ → ℂ} (hq0 : q 0 = 0) (hA : ‖q0‖ ≤ A0) (hQ : ∀ m, ‖q m‖ ≤ Q m)
    (hD : ‖D‖ ≤ CD * ‖τ‖ ^ K) (hτ : ‖τ‖ ≤ 1) :
    ‖cexp (q0 + ∑ m ∈ range M, q m * τ ^ m + D) -
      cexp q0 * ∑ k ∈ range K, eRec q k * τ ^ k‖ ≤
      Real.exp A0 * (Real.exp (∑ m ∈ range M, Q m) * (CD * Real.exp CD) +
        2 * Real.exp (∑ m ∈ range M, Q m * 2 ^ m)) * ‖τ‖ ^ K := by
  set f : ℂ → ℂ := fun t ↦ cexp (∑ m ∈ range M, q m * t ^ m) with hf
  have hfd : Differentiable ℂ (fun t : ℂ ↦ ∑ m ∈ range M, q m * t ^ m) := by fun_prop
  have hPb : ∀ t : ℂ, ‖∑ m ∈ range M, q m * t ^ m‖ ≤ ∑ m ∈ range M, Q m * ‖t‖ ^ m := fun t ↦ by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hQ m) (by positivity)
  have hB : ∀ t : ℂ, ‖t‖ = 2 → ‖f t‖ ≤ Real.exp (∑ m ∈ range M, Q m * 2 ^ m) := fun t ht ↦ by
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    simpa [ht] using hPb t
  have hT := taylor_unif (hfd.cexp) hB K hτ
  have hcoef : ∀ n < K, iteratedDeriv n f 0 / n.factorial = eRec q n := fun n hn ↦ by
    have h := iteratedDeriv_exp hfd (q := fun k ↦ if k < M then q k else 0)
      (fun k ↦ iteratedDeriv_poly q M k) (by simp [hq0]) n
    rw [h, eRec_congr n (fun m hm ↦ ite_eq_left (by omega))]
    have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    field_simp
  have hS : ∑ n ∈ range K, iteratedDeriv n f 0 / n.factorial * τ ^ n =
      ∑ k ∈ range K, eRec q k * τ ^ k :=
    Finset.sum_congr rfl fun n hn ↦ by rw [hcoef n (mem_range.1 hn)]
  rw [hS] at hT
  set S := ∑ k ∈ range K, eRec q k * τ ^ k
  have hfτ : ‖f τ‖ ≤ Real.exp (∑ m ∈ range M, Q m) := by
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ((hPb τ).trans ?_))
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hQ0 : 0 ≤ Q m := (norm_nonneg _).trans (hQ m)
    exact mul_le_of_le_one_right hQ0 (pow_le_one₀ (norm_nonneg _) hτ)
  have hτK : ‖τ‖ ^ K ≤ 1 := pow_le_one₀ (norm_nonneg _) hτ
  have hD1 : ‖D‖ ≤ CD := hD.trans (mul_le_of_le_one_right hCD hτK)
  have hE : ‖cexp D - 1‖ ≤ CD * ‖τ‖ ^ K * Real.exp CD := by
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp D 1
    simp only [range_one, sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, pow_one] at h
    exact h.trans (mul_le_mul hD (Real.exp_le_exp.2 hD1) (by positivity) (by positivity))
  have he : cexp (q0 + ∑ m ∈ range M, q m * τ ^ m + D) - cexp q0 * S =
      cexp q0 * (f τ * (cexp D - 1) + (f τ - S)) := by
    rw [Complex.exp_add, Complex.exp_add]; simp only [f]; ring
  rw [he, norm_mul]
  have hq0n : ‖cexp q0‖ ≤ Real.exp A0 :=
    (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 hA)
  calc ‖cexp q0‖ * ‖f τ * (cexp D - 1) + (f τ - S)‖
      ≤ Real.exp A0 * (‖f τ‖ * ‖cexp D - 1‖ + ‖f τ - S‖) := by
        gcongr
        exact (norm_add_le _ _).trans (by rw [norm_mul])
    _ ≤ Real.exp A0 * (Real.exp (∑ m ∈ range M, Q m) * (CD * ‖τ‖ ^ K * Real.exp CD) +
        2 * Real.exp (∑ m ∈ range M, Q m * 2 ^ m) * ‖τ‖ ^ K) := by gcongr
    _ = _ := by ring

/-! ### The amplitude expansion -/

lemma n48_aQc {N : ℕ} (hN : 0 < N) {ξ : ℂ} (hξ : ξ ^ N = 1) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∃ A : ℝ, ∀ w : ℂ, ‖w‖ ≤ 1 → (∀ r < N, δ ≤ ‖1 - w * ξ ^ r‖) → ‖n48_qc N ξ w m‖ ≤ A := by
  obtain ⟨B, -, hB⟩ := n48_aBound hδ (m + 1)
  refine ⟨∑ r ∈ range N, ‖n48_gam N r m‖ * B, fun w hw hδw ↦ ?_⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
  rw [norm_mul]
  have h := hB _ (n48_aMemS hN hξ hw hδw (mem_range.1 hr)) 0
    (by rw [norm_zero]; exact (n48_aR_pos hδ).le)
  rw [neg_zero, Complex.exp_zero, mul_one, n48_aF_succ] at h
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

lemma n48_aQe (N : ℕ) (ξ w τ : ℂ) {M : ℕ} (hM : 2 ≤ M) :
    τ / 8 + ∑ m ∈ range M, n48_qc N ξ w m * τ ^ m =
      n48_qc N ξ w 0 + ∑ m ∈ range M, n48_qe N ξ w m * τ ^ m := by
  have hterm : ∀ m, n48_qe N ξ w m * τ ^ m = n48_qc N ξ w m * τ ^ m -
      (if m = 0 then n48_qc N ξ w 0 else 0) + (if m = 1 then τ / 8 else 0) := fun m ↦ by
    unfold n48_qe
    rcases m with _ | _ | m <;> simp; ring
  rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left (mem_range.2 (by omega)),
    ite_eq_left (mem_range.2 (by omega))]
  ring

/-- **The uniform amplitude expansion** (v216 Lemma P260 (c), (d) with the exponential). -/
theorem n48_amp_hyp {N : ℕ} (hN : 0 < N) {ξ : ℂ} (hξ : ξ ^ N = 1) {δ : ℝ} (hδ : 0 < δ) :
    n48_AmpHyp N ξ δ := by
  intro K
  obtain ⟨ρ1, hρ1, C1, hC1⟩ := n48_aLA hN hξ hδ (K + 2)
  choose A hA using fun m ↦ n48_aQc hN hξ hδ m
  set Q : ℕ → ℝ := fun m ↦ |A m| + 1 / 8
  set CD := max C1 0
  refine ⟨min ρ1 1, lt_min hρ1 one_pos, Real.exp (Q 0) * (Real.exp (∑ m ∈ range (K + 2), Q m) *
    (CD * Real.exp CD) + 2 * Real.exp (∑ m ∈ range (K + 2), Q m * 2 ^ m)),
    fun τ hτ hτρ w hw hδw ↦ ?_⟩
  have hτ1 : ‖τ‖ ≤ 1 := hτρ.trans (min_le_right _ _)
  have hqc : ∀ m, ‖n48_qc N ξ w m‖ ≤ |A m| := fun m ↦ (hA m w hw hδw).trans (le_abs_self _)
  have hqe : ∀ m, ‖n48_qe N ξ w m‖ ≤ Q m := fun m ↦ by
    unfold n48_qe
    split_ifs
    · simp only [norm_zero, Q]; positivity
    · refine (norm_add_le _ _).trans ?_
      simp only [Q]; gcongr
      · exact hqc m
      · norm_num
    · refine (norm_add_le _ _).trans ?_
      simp only [Q, norm_zero]; linarith [hqc m]
  set D := n48_LA N ξ w 1 τ - ∑ m ∈ range (K + 2), n48_qc N ξ w m * τ ^ m
  have hsplit : τ / 8 + n48_LA N ξ w 1 τ =
      n48_qc N ξ w 0 + ∑ m ∈ range (K + 2), n48_qe N ξ w m * τ ^ m + D := by
    rw [← n48_aQe N ξ w τ (by omega)]; simp only [D]; ring
  have hD : ‖D‖ ≤ CD * ‖τ‖ ^ K := by
    refine (hC1 τ hτ (hτρ.trans (min_le_left _ _)) w hw hδw).trans ?_
    calc C1 * ‖τ‖ ^ (K + 2) ≤ CD * ‖τ‖ ^ (K + 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ CD * ‖τ‖ ^ K := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (norm_nonneg _) hτ1 (by omega)) (le_max_right _ _)
  rw [hsplit]
  exact n48_aExp (by omega) (le_max_right _ _) (by simp [n48_qe])
    ((hqc 0).trans (by simp [Q])) hqe hD hτ1

end MockTheta.N48
