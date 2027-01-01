module

public import MockTheta.N75DT180
import Mathlib.Tactic

/-!
# v181 Theorem 188, part 1: the inner sums over the variable with `1/(−q)`

`ζ` a primitive root of unity of odd order `N`, `q = ζe^{−t}`, `γ_m = s^m q^{E₁(m)}/(−q)_m`
(`N75.n75_d_gam179` with `(a, d)`), `I_n = Σ_m γ_m q^{bmn}` (`n75_h_I188`), and
`f = Σ_n β_n I_n` (`n75_h_f188`) with `β_n = q^{E₂(n)}(−q)_n` (`n75_d_beta180`).

The limit of `I_n`: `J_n(v) = Σ_m γ_m(0)ζ^{bmn}e^{−bvm}`, which is the geometric series over the
blocks `(Σ_{r<N} s^r ζ^{E₁(r)+brn}e^{−bvr}/(−ζ; ζ)_r)/(1 − s·e^{−bNv}/2)` (`n75_h_J_hasSum`), and
for `b ≥ 0`, `I_n(t) − J_n(nt) → 0` uniformly in `n` (`n75_h_IJ`). The function `G(u, t)` of
the blocks is continuous at `(v_c, 0)` with the value `Ω⁺(ζ)` (`n75_h_G188_vc`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.N60

/-- The term `γ_m(t)·q^{bmn}` of `I_n`. -/
def n75_h_tm (ζ : ℂ) (a b d : ℤ) (s : ℂ) (t : ℝ) (n m : ℕ) : ℂ :=
  n75_d_gam179 ζ a d s t m * (ζ * (Real.exp (-t) : ℂ)) ^ (b * m * n)

/-- `I_n = Σ_m s^m q^{E₁(m)+bmn}/(−q)_m` at `q = ζe^{−t}`. -/
def n75_h_I188 (ζ : ℂ) (a b d : ℤ) (s : ℂ) (t : ℝ) (n : ℕ) : ℂ :=
  ∑' m : ℕ, n75_h_tm ζ a b d s t n m

/-- `f(ζe^{−t}) = Σ_n β_n I_n` (the double sum of the text, summed over `m` first). -/
def n75_h_f188 (ζ : ℂ) (s : ℂ) (a b c d e : ℤ) (t : ℝ) : ℂ :=
  ∑' n : ℕ, n75_d_beta180 ζ c e t n * n75_h_I188 ζ a b d s t n

/-- The term `γ_m(0)ζ^{bmn}e^{−bvm}` of `J_n(v)`. -/
def n75_h_jt (ζ : ℂ) (a b d : ℤ) (s : ℂ) (n : ℕ) (v : ℝ) (m : ℕ) : ℂ :=
  n75_d_gam179 ζ a d s 0 m * ζ ^ (b * m * n) * (Real.exp (-(b * v * m)) : ℂ)

/-- `J_n(v) = (Σ_{r<N} s^r ζ^{E₁(r)+brn}e^{−bvr}/(−ζ; ζ)_r)/(1 − s·e^{−bNv}/2)`. -/
def n75_h_J (N : ℕ) [NeZero N] (ζ : ℂ) (a b d : ℤ) (s : ℂ) (n : ℕ) (v : ℝ) : ℂ :=
  (∑ r : ZMod N, s ^ r.val * ζ ^ (n75_d_E1 a d r.val + b * r.val * n) *
      (Real.exp (-(b * v * r.val)) : ℂ) / qPochhammer (-ζ) ζ r.val) /
    (1 - s * (Real.exp (-(b * N * v)) : ℂ) / 2)

/-- `G(u, t) = Σ_j R_j(u, t)·J_j(u/N + jt)`. -/
def n75_h_G188 (N : ℕ) [NeZero N] (ζ : ℂ) (s : ℂ) (a b c d e : ℤ) (u t : ℝ) : ℂ :=
  ∑ j : ZMod N, n75_d_R180 N ζ c e j.val u t * n75_h_J N ζ a b d s j.val (u / N + j.val * t)

/-- `Ω⁺(ζ) = (1/(1 − s·y_c^b/2))·Σ_{ν<N} ζ^{E₂(ν)}x^{cν}(−ζx; ζ)_ν·
Σ_{r<N} s^r ζ^{E₁(r)+brν}x^{br}/(−ζ; ζ)_r` with `x = e^{−v_c/N}`, `y_c = e^{−v_c}`. -/
def n75_h_Omega188 (N : ℕ) [NeZero N] (ζ : ℂ) (s : ℂ) (a b c d e : ℤ) (vc : ℝ) : ℂ :=
  1 / (1 - s * (Real.exp (-(b * vc)) : ℂ) / 2) * ∑ ν : ZMod N, ζ ^ n75_d_E1 c e ν.val *
    (Real.exp (-(c * vc * ν.val / N)) : ℂ) *
    qPochhammer (-ζ * (Real.exp (-(vc / N)) : ℂ)) ζ ν.val *
    ∑ r : ZMod N, s ^ r.val * ζ ^ (n75_d_E1 a d r.val + b * r.val * ν.val) *
      (Real.exp (-(b * vc * r.val / N)) : ℂ) / qPochhammer (-ζ) ζ r.val

lemma n75_h_norm_s {s : ℂ} (hs : s = 1 ∨ s = -1) : ‖s‖ = 1 := by
  rcases hs with rfl | rfl <;> simp

/-- `1 − s·X/2 ≠ 0` for `0 ≤ X < 2`. -/
lemma n75_h_den_ne {s : ℂ} (hs : s = 1 ∨ s = -1) {X : ℝ} (hX0 : 0 ≤ X) (hX : X < 2) :
    (1 - s * (X : ℂ) / 2) ≠ 0 := by
  intro h
  have h1 : s * (X : ℂ) / 2 = 1 := by linear_combination -h
  have h2 := congrArg norm h1
  rw [norm_div, norm_mul, Complex.norm_ofNat, n75_h_norm_s hs, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hX0, norm_one] at h2
  linarith

/-- `(ζe^{−t})^E = ζ^E·e^{−tE}`. -/
lemma n75_h_qpow (ζ : ℂ) (t : ℝ) (E : ℤ) :
    (ζ * (Real.exp (-t) : ℂ)) ^ E = ζ ^ E * (Real.exp (-(t * E)) : ℂ) := by
  rw [mul_zpow, ← Complex.ofReal_zpow, ← Real.rpow_intCast, ← Real.exp_mul]
  congr 3
  ring

section Inner

variable {N : ℕ} [NeZero N] (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {a b d : ℤ}
  {s : ℂ} (had : Even (a + d)) (hs : s = 1 ∨ s = -1)
include hN hζ had hs

omit [NeZero N] in
/-- `γ_{r+Nk}(0) = (s/2)^k·γ_r(0)`. -/
lemma n75_h_gam0_block (r k : ℕ) :
    n75_d_gam179 ζ a d s 0 (r + N * k) = (s / 2) ^ k * n75_d_gam179 ζ a d s 0 r := by
  have hP := MockTheta.K159.lemmaP155 hN hζ
  rw [n75_d_gam179_zero, n75_d_gam179_zero]
  obtain ⟨m, hm⟩ := n75_d_E1_block hN had r k
  have hE : ζ ^ n75_d_E1 a d (r + N * k) = ζ ^ n75_d_E1 a d r := by
    rw [show n75_d_E1 a d (r + N * k) = n75_d_E1 a d r + N * m by linarith,
      n75_d_zpow_N hN.pos hζ]
  have hpo : qPochhammer (-ζ) ζ (r + N * k) = 2 ^ k * qPochhammer (-ζ) ζ r := by
    rw [add_comm]; exact (hP.1 k r).1
  have hsg : s ^ (r + N * k) = s ^ k * s ^ r := by rw [add_comm]; exact hP.2.2.1 s hs k r
  have h0 := (hP.1 0 r).2
  rw [hE, hpo, hsg, div_pow]
  field_simp

omit [NeZero N] in
/-- The blocks of `J`: the term `r + Nk` is `(s·e^{−bNv}/2)^k` times the term `r`. -/
lemma n75_h_jt_block (n : ℕ) (v : ℝ) (r k : ℕ) :
    n75_h_jt ζ a b d s n v (r + N * k) =
      (s * (Real.exp (-(b * N * v)) : ℂ) / 2) ^ k * n75_h_jt ζ a b d s n v r := by
  rw [n75_h_jt, n75_h_jt, n75_h_gam0_block hN hζ had hs]
  have hz : ζ ^ (b * ((r + N * k : ℕ) : ℤ) * n) = ζ ^ (b * r * n) := by
    rw [show b * ((r + N * k : ℕ) : ℤ) * n = b * r * n + N * (b * k * n) by push_cast; ring,
      n75_d_zpow_N hN.pos hζ]
  have he : (Real.exp (-(b * v * ((r + N * k : ℕ) : ℝ))) : ℂ) =
      (Real.exp (-(b * v * r)) : ℂ) * (Real.exp (-(b * N * v)) : ℂ) ^ k := by
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; push_cast; ring
  rw [hz, he]
  ring

/-- `J_n(v)` is the sum of its series when `e^{−bNv} < 2`. -/
lemma n75_h_J_hasSum (n : ℕ) {v : ℝ} (hv : Real.exp (-(b * N * v)) < 2) :
    HasSum (n75_h_jt ζ a b d s n v) (n75_h_J N ζ a b d s n v) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hN.pos.ne'
  set X : ℝ := Real.exp (-(b * N * v)) with hX
  set ρ : ℂ := s * (X : ℂ) / 2 with hρdef
  have hρ : ‖ρ‖ < 1 := by
    rw [hρdef, norm_div, norm_mul, n75_h_norm_s hs, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_ofNat]
    linarith
  have hρ1 : (1 : ℂ) - ρ ≠ 0 := n75_h_den_ne hs (Real.exp_pos _).le hv
  set F := n75_h_jt ζ a b d s n v with hF
  have hblk : ∀ r : ZMod N, (fun k : ℕ ↦ F (r.val + N * k)) = fun k ↦ ρ ^ k * F r.val :=
    fun r ↦ funext fun k ↦ n75_h_jt_block hN hζ had hs n v r.val k
  have hsum : Summable F := by
    refine n75_d_summable_res (N := N) fun r ↦ ?_
    have h := congrFun (hblk r)
    simp only [h, norm_mul, norm_pow]
    exact (summable_geometric_of_lt_one (norm_nonneg _) hρ).mul_right _
  convert hsum.hasSum using 1
  rw [Nat.sumByResidueClasses hsum N]
  simp only [hblk, tsum_mul_right, tsum_geometric_of_norm_lt_one hρ]
  rw [n75_h_J, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hP0 := ((MockTheta.K159.lemmaP155 hN hζ).1 0 r.val).2
  rw [hF, n75_h_jt, n75_d_gam179_zero, zpow_add₀ hζ0]
  rw [← hρdef] at *
  field_simp

end Inner

section Dom

variable {N : ℕ} [NeZero N] (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {a b d : ℤ}
  {s : ℂ} (ha : 0 < a) (had : Even (a + d)) (hs : s = 1 ∨ s = -1)
include hN hζ ha had hs

omit [NeZero N] in
/-- The domination `|γ_m(t)| ≤ C·ϑ^m` for `0 ≤ t ≤ 1`. -/
lemma n75_h_dom : ∃ C ϑ : ℝ, 0 < C ∧ 0 ≤ ϑ ∧ ϑ < 1 ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ m : ℕ, ‖n75_d_gam179 ζ a d s t m‖ ≤ C * ϑ ^ m := by
  obtain ⟨C, ϑ, hC, hϑ0, hϑ1, hd⟩ := n75_d_gam179_dom hN hζ ha had hs le_rfl
  have hb : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ m : ℕ, ‖n75_d_gam179 ζ a d s t m‖ ≤ C * ϑ ^ m := by
    intro t ht ht1 m
    simpa using hd t ht ht1 m
  refine ⟨C, ϑ, hC, hϑ0, hϑ1, fun t ht ht1 m ↦ ?_⟩
  rcases ht.lt_or_eq with ht | rfl
  · exact hb t ht ht1 m
  · refine le_of_tendsto (n75_d_gam179_tendsto hN hζ a d s m).norm ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t h
    exact hb t h.1 h.2.le m

omit [NeZero N] in
/-- For `b ≥ 0`: `|γ_m(t)q^{bmn}| ≤ C·ϑ^m`, so `|I_n| ≤ C/(1 − ϑ)`. -/
lemma n75_h_I_bd (hb : 0 ≤ b) : ∃ C ϑ : ℝ, 0 < C ∧ 0 ≤ ϑ ∧ ϑ < 1 ∧
    ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ n : ℕ,
      (∀ m : ℕ, ‖n75_h_tm ζ a b d s t n m‖ ≤ C * ϑ ^ m) ∧
      Summable (n75_h_tm ζ a b d s t n) ∧ ‖n75_h_I188 ζ a b d s t n‖ ≤ C / (1 - ϑ) := by
  obtain ⟨C, ϑ, hC, hϑ0, hϑ1, hd⟩ := n75_h_dom hN hζ ha had hs
  refine ⟨C, ϑ, hC, hϑ0, hϑ1, fun t ht ht1 n ↦ ?_⟩
  have hbd : ∀ m : ℕ, ‖n75_h_tm ζ a b d s t n m‖ ≤ C * ϑ ^ m := by
    intro m
    rw [n75_h_tm, norm_mul, n75_d_norm_qpow hN.pos hζ]
    have h1 : Real.exp (-(t * ((b * m * n : ℤ) : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.2 (by
        rw [neg_nonpos]; push_cast; exact mul_nonneg ht.le (by positivity))
    calc _ ≤ C * ϑ ^ m * 1 := mul_le_mul (hd t ht.le ht1 m) h1 (by positivity) (by positivity)
      _ = _ := mul_one _
  have hg := (summable_geometric_of_lt_one hϑ0 hϑ1).mul_left C
  have hs' := Summable.of_norm_bounded hg hbd
  refine ⟨hbd, hs', ?_⟩
  refine (norm_tsum_le_tsum_norm hs'.norm).trans ?_
  refine (hs'.norm.tsum_le_tsum hbd hg).trans ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hϑ0 hϑ1, div_eq_mul_inv]

/-- For `b ≥ 0`: `I_n(t) − J_n(nt) → 0` as `t → 0⁺`, uniformly in `n`. -/
lemma n75_h_IJ (hb : 0 ≤ b) {ε : ℝ} (hε : 0 < ε) : ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ →
    ∀ n : ℕ, ‖n75_h_I188 ζ a b d s t n - n75_h_J N ζ a b d s n (n * t)‖ ≤ ε := by
  obtain ⟨C, ϑ, hC, hϑ0, hϑ1, hd⟩ := n75_h_dom hN hζ ha had hs
  obtain ⟨_C', _ϑ', _, _, _, hI⟩ := n75_h_I_bd hN hζ ha had hs hb
  -- `D(t) = Σ_m |γ_m(t) − γ_m(0)| → 0`
  have hD : Tendsto (fun t : ℝ ↦ ∑' m : ℕ, ‖n75_d_gam179 ζ a d s t m - n75_d_gam179 ζ a d s 0 m‖)
      (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] (0 : ℝ))
      (f := fun t m ↦ ‖n75_d_gam179 ζ a d s t m - n75_d_gam179 ζ a d s 0 m‖)
      (g := fun _ ↦ (0 : ℝ)) (bound := fun m ↦ 2 * C * ϑ ^ m)
      ((summable_geometric_of_lt_one hϑ0 hϑ1).mul_left _) (fun m ↦ ?_) ?_
    · simpa using h
    · have := ((n75_d_gam179_tendsto hN hζ a d s m).sub_const
        (n75_d_gam179 ζ a d s 0 m)).norm
      simpa using this
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with t h m
      rw [norm_norm]
      refine (norm_sub_le _ _).trans ?_
      have h1 := hd t h.1.le h.2.le m
      have h2 := hd 0 le_rfl zero_le_one m
      linarith
  obtain ⟨t₁, ht₁, h⟩ := Metric.tendsto_nhdsWithin_nhds.1 hD ε hε
  refine ⟨min (t₁ / 2) 1, by positivity, fun t ht htt n ↦ ?_⟩
  have htt₁ : t < t₁ := by linarith [min_le_left (t₁ / 2) 1]
  have ht1 : t ≤ 1 := htt.trans (min_le_right _ _)
  have hDt := h (x := t) ht (by rw [Real.dist_eq, sub_zero, abs_of_pos ht]; exact htt₁)
  rw [Real.dist_eq, sub_zero] at hDt
  obtain ⟨-, hsI, -⟩ := hI t ht ht1 n
  have hv : Real.exp (-(b * N * (n * t))) < 2 := by
    have : Real.exp (-(b * N * (n * t))) ≤ 1 :=
      Real.exp_le_one_iff.2 (by rw [neg_nonpos]; positivity)
    linarith
  have hJ := n75_h_J_hasSum hN hζ had hs n hv
  have hdiff : ∀ m : ℕ, ‖n75_h_tm ζ a b d s t n m - n75_h_jt ζ a b d s n (n * t) m‖ ≤
      ‖n75_d_gam179 ζ a d s t m - n75_d_gam179 ζ a d s 0 m‖ := by
    intro m
    rw [n75_h_tm, n75_h_jt, n75_h_qpow]
    have e : (Real.exp (-(t * ((b * m * n : ℤ) : ℝ))) : ℂ) =
        (Real.exp (-(b * (n * t) * m)) : ℂ) := by congr 2; push_cast; ring
    rw [e, show n75_d_gam179 ζ a d s t m * (ζ ^ (b * m * n) * (Real.exp (-(b * (n * t) * m)) : ℂ))
      - n75_d_gam179 ζ a d s 0 m * ζ ^ (b * m * n) * (Real.exp (-(b * (n * t) * m)) : ℂ) =
      (n75_d_gam179 ζ a d s t m - n75_d_gam179 ζ a d s 0 m) *
        (ζ ^ (b * m * n) * (Real.exp (-(b * (n * t) * m)) : ℂ)) by ring, norm_mul]
    have h1 : ‖ζ ^ (b * m * n) * (Real.exp (-(b * (n * t) * m)) : ℂ)‖ ≤ 1 := by
      rw [norm_mul, norm_zpow, hζ.norm'_eq_one hN.pos.ne', one_zpow, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.2 (by rw [neg_nonpos]; positivity)
    exact mul_le_of_le_one_right (norm_nonneg _) h1
  have hsD : Summable (fun m ↦ ‖n75_d_gam179 ζ a d s t m - n75_d_gam179 ζ a d s 0 m‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((summable_geometric_of_lt_one hϑ0 hϑ1).mul_left (2 * C))
    refine (norm_sub_le _ _).trans ?_
    have h1 := hd t ht.le ht1 m
    have h2 := hd 0 le_rfl zero_le_one m
    linarith
  have hsub := (hsI.hasSum.sub hJ)
  rw [n75_h_I188, ← hsub.tsum_eq]
  refine (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdiff
    hsD)).trans ?_
  refine ((Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdiff hsD).tsum_le_tsum hdiff
    hsD).trans ?_
  exact (le_abs_self _).trans hDt.le

end Dom

/-! ### The function `G` of the blocks -/

/-- `J_{j+Nk}(v) = J_j(v)`. -/
lemma n75_h_J_period {N : ℕ} [NeZero N] (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (a b d : ℤ) (s : ℂ) (j k : ℕ) (v : ℝ) :
    n75_h_J N ζ a b d s (j + N * k) v = n75_h_J N ζ a b d s j v := by
  unfold n75_h_J
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have : n75_d_E1 a d r.val + b * r.val * ((j + N * k : ℕ) : ℤ) =
      n75_d_E1 a d r.val + b * r.val * j + N * (b * r.val * k) := by push_cast; ring
  rw [this, n75_d_zpow_N hN hζ]

/-- `G(v_c, 0) = Ω⁺(ζ)`. -/
lemma n75_h_G188_vc {N : ℕ} [NeZero N] (hN : 0 < N) (ζ s : ℂ) (a b c d e : ℤ) (vc : ℝ) :
    n75_h_G188 N ζ s a b c d e vc 0 = n75_h_Omega188 N ζ s a b c d e vc := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hden : (1 - s * (Real.exp (-(b * N * (vc / N + 0))) : ℂ) / 2) =
      1 - s * (Real.exp (-(b * vc)) : ℂ) / 2 := by
    rw [show (b : ℝ) * N * (vc / N + 0) = b * vc by rw [add_zero]; field_simp]
  unfold n75_h_G188 n75_h_Omega188
  simp only [mul_zero, add_zero]
  rw [show (vc / N + 0 : ℝ) = vc / N by ring] at hden
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  unfold n75_d_R180 n75_h_J
  rw [hden]
  simp only [neg_zero, Real.exp_zero, ofReal_one, mul_one, zero_mul]
  have hx : ∀ r : ℕ, (Real.exp (-(b * (vc / N) * r)) : ℂ) = (Real.exp (-(b * vc * r / N)) : ℂ) :=
    fun r ↦ by congr 3; ring
  simp only [hx]
  ring

/-- `G` is continuous at `(v_c, 0)` when `e^{−bv_c} < 2`. -/
lemma n75_h_G188_cont {N : ℕ} [NeZero N] (ζ : ℂ) {s : ℂ} (hs : s = 1 ∨ s = -1) (a b c d e : ℤ)
    {vc : ℝ} (hv : Real.exp (-(b * vc)) < 2) :
    ContinuousAt (fun p : ℝ × ℝ ↦ n75_h_G188 N ζ s a b c d e p.1 p.2) (vc, 0) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  unfold n75_h_G188
  refine tendsto_finsetSum _ fun j _ ↦ ?_
  refine ContinuousAt.mul (f := fun p : ℝ × ℝ ↦ n75_d_R180 N ζ c e j.val p.1 p.2) ?_ ?_
  · unfold n75_d_R180 qPochhammer
    exact (Continuous.mul (by fun_prop)
      (continuous_finsetProd _ fun i _ ↦ by fun_prop)).continuousAt
  · unfold n75_h_J
    refine ContinuousAt.div ?_ (by fun_prop) ?_
    · exact (continuous_finsetSum _ fun i _ ↦ by fun_prop).continuousAt
    · have e : (b : ℝ) * N * (vc / N + j.val * 0) = b * vc := by field_simp; ring
      simp only [e]
      exact n75_h_den_ne hs (Real.exp_pos _).le hv

end MockTheta.N75
