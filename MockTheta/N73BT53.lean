module

public import MockTheta.N65ACorollaryI
public import MockTheta.N27T84
public import MockTheta.N27Pair
public import MockTheta.N55BLemmaP11
import Mathlib.Tactic

/-!
# v67 Theorem 53: the free component of the continued law

Notation of v67 (as in `MockTheta.N27Pair`): below the axis `Im τ < 0`, `R = e^{−πiτ}`,
`P = e^{πi/τ}`; `W(t) = s₀(−t) + (−t; t²)∞·𝔪(−t)` (`n18_W`), `s^h` (`n18_sh`), `Z = R/(−R; R²)²⁴∞`
(`weberZR`). First `W` is shown to be holomorphic in the whole disc `|R| < 1` (`n73b_WR`, equal
to `W` for `R ≠ 0`), then Theorem 53 is Theorem 50 of v65 plus Theorem 55 (b) of v68 with
`λ = −1/6`, `σ = −1` (where `y_{λ,σ} = R^{−1/6}s^h`).
-/

@[expose] public section

open Complex Finset Filter Topology Metric QSeries.Analytic QSeries.Modular
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

open MockTheta.N14 MockTheta.N18 MockTheta.N20 MockTheta.N26 MockTheta.N27 MockTheta.N55
  MockTheta.N60 MockTheta.N65

/-! ### `s₀` and `W` are holomorphic in the disc -/

/-- The `M`-th term of `s₀` with the powers of `p` collected (no negative powers). -/
def n73b_s0term (M : ℕ) (p : ℂ) : ℂ :=
  (-1) ^ M * (∑ n ∈ range M, (-1) ^ n * p ^ (M ^ 2 - n * (n + 1) / 2)) /
    qPochhammer (p ^ 2) (p ^ 2) M

/-- `s₀(p)` as a function holomorphic in `|p| < 1`, including `p = 0`. -/
def n73b_s0R (p : ℂ) : ℂ := -∑' M : ℕ, n73b_s0term M p

lemma n73b_tri_le {n M : ℕ} (h : n < M) : n * (n + 1) / 2 ≤ M.choose 2 := by
  have h1 : n * (n + 1) / 2 = (n + 1).choose 2 := by
    rw [Nat.choose_two_right, mul_comm, Nat.add_sub_cancel]
  rw [h1]; exact Nat.choose_le_choose 2 h

lemma n73b_choose_le (M : ℕ) : M.choose 2 ≤ M ^ 2 := by
  have := n60b_sq_eq M; omega

lemma n73b_s0term_eq {p : ℂ} (hp0 : p ≠ 0) (M : ℕ) :
    n73b_s0term M p = (-1) ^ M * p ^ (M ^ 2) * n14_sigma p M / qPochhammer (p ^ 2) (p ^ 2) M := by
  have h : p ^ (M ^ 2) * n14_sigma p M =
      ∑ n ∈ range M, (-1) ^ n * p ^ (M ^ 2 - n * (n + 1) / 2) := by
    rw [n14_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hle : n * (n + 1) / 2 ≤ M ^ 2 :=
      (n73b_tri_le (Finset.mem_range.1 hn)).trans (n73b_choose_le M)
    rw [pow_sub₀ _ hp0 hle]; ring
  rw [n73b_s0term, ← h]; ring

lemma n73b_s0R_eq {p : ℂ} (hp0 : p ≠ 0) : n73b_s0R p = n18_s0 p := by
  rw [n73b_s0R, n18_s0]
  congr 1
  exact tsum_congr fun M ↦ n73b_s0term_eq hp0 M

lemma n73b_qPoch_pos {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (M : ℕ) : 0 < qPochhammer ρ ρ M := by
  rw [qPochhammer]
  refine prod_pos fun i _ ↦ ?_
  have : ρ * ρ ^ i < 1 := by
    have := pow_le_one₀ (n := i) h0 h1.le
    nlinarith
  linarith

lemma n73b_qPoch_anti {ρ σ : ℝ} (h0 : 0 ≤ ρ) (hρσ : ρ ≤ σ) (h1 : σ < 1) (M : ℕ) :
    qPochhammer σ σ M ≤ qPochhammer ρ ρ M := by
  rw [qPochhammer, qPochhammer]
  refine prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_
  · have : σ * σ ^ i ≤ 1 := mul_pow_le_one' h1.le (h0.trans hρσ) h1.le i
    linarith
  · have : ρ * ρ ^ i ≤ σ * σ ^ i := by
      have := h0.trans hρσ
      gcongr
    linarith

lemma n73b_s0term_le {p : ℂ} {σ : ℝ} (hp : ‖p‖ ≤ σ) (hσ : σ < 1) (M : ℕ) :
    ‖n73b_s0term M p‖ ≤ eulerCoeff σ M * (-2 * σ) ^ M := by
  have h0 := norm_nonneg p
  have hσ0 : 0 ≤ σ := h0.trans hp
  have hp1 : ‖p‖ < 1 := lt_of_le_of_lt hp hσ
  have hq := n60b_qPoch_ge hp1 M
  have hq0 := n73b_qPoch_pos hσ0 hσ M
  have hqa := n73b_qPoch_anti h0 hp hσ M
  have hM : (M : ℝ) ≤ 2 ^ M := by exact_mod_cast (Nat.lt_two_pow_self).le
  have e1 : eulerCoeff σ M * (-2 * σ) ^ M = 2 ^ M * (σ ^ M * σ ^ M.choose 2) /
      qPochhammer σ σ M := by
    rw [eulerCoeff, show (-2 * σ) = (-1) * (2 * σ) by ring, mul_pow, mul_pow]
    have : ((-1 : ℝ) ^ M * (-1) ^ M) = 1 := by rw [← mul_pow]; norm_num
    linear_combination (2 ^ M * σ ^ M * σ ^ M.choose 2 / qPochhammer σ σ M) * this
  have hnum : ‖∑ n ∈ range M, (-1 : ℂ) ^ n * p ^ (M ^ 2 - n * (n + 1) / 2)‖ ≤
      M * (σ ^ M * σ ^ M.choose 2) := by
    refine (norm_sum_le _ _).trans ?_
    have h : ∀ n ∈ range M, ‖(-1 : ℂ) ^ n * p ^ (M ^ 2 - n * (n + 1) / 2)‖ ≤
        σ ^ M * σ ^ M.choose 2 := by
      intro n hn
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, ← pow_add]
      have hle : M + M.choose 2 ≤ M ^ 2 - n * (n + 1) / 2 := by
        have := n73b_tri_le (Finset.mem_range.1 hn)
        have := n60b_sq_eq M
        omega
      calc ‖p‖ ^ (M ^ 2 - n * (n + 1) / 2) ≤ ‖p‖ ^ (M + M.choose 2) :=
            pow_le_pow_of_le_one h0 hp1.le hle
        _ ≤ σ ^ (M + M.choose 2) := by gcongr
    refine (sum_le_sum h).trans ?_
    simp
  have hden : qPochhammer σ σ M ≤ ‖qPochhammer (p ^ 2) (p ^ 2) M‖ := hqa.trans hq
  rw [e1, n73b_s0term, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hA : 0 ≤ σ ^ M * σ ^ M.choose 2 := by positivity
  calc ‖∑ n ∈ range M, (-1 : ℂ) ^ n * p ^ (M ^ 2 - n * (n + 1) / 2)‖ /
        ‖qPochhammer (p ^ 2) (p ^ 2) M‖ ≤ M * (σ ^ M * σ ^ M.choose 2) / qPochhammer σ σ M :=
        div_le_div₀ (by positivity) hnum hq0 hden
    _ ≤ 2 ^ M * (σ ^ M * σ ^ M.choose 2) / qPochhammer σ σ M := by gcongr

lemma n73b_qPoch_ne {p : ℂ} (hp : ‖p‖ < 1) (M : ℕ) : qPochhammer (p ^ 2) (p ^ 2) M ≠ 0 := by
  intro h
  have := (n73b_qPoch_pos (norm_nonneg p) hp M).trans_le (n60b_qPoch_ge hp M)
  rw [h, norm_zero] at this
  exact lt_irrefl _ this

lemma n73b_differentiableOn_s0R : DifferentiableOn ℂ n73b_s0R (ball 0 1) := by
  have h : DifferentiableOn ℂ (fun p ↦ ∑' M : ℕ, n73b_s0term M p) (ball 0 1) := by
    refine differentiableOn_tsum_of_locally_bounded fun x hx ↦ ?_
    have hx1 : ‖x‖ < 1 := by simpa using hx
    set σ := (1 + ‖x‖) / 2
    have hσ : σ < 1 := by simp only [σ]; linarith
    have hσ0 : 0 < σ := by positivity
    have hσn : ‖σ‖ < 1 := by rwa [Real.norm_of_nonneg hσ0.le]
    refine ⟨(1 - ‖x‖) / 2, by linarith, fun M ↦ eulerCoeff σ M * (-2 * σ) ^ M,
      (hasSum_qPochhammerInf_euler hσ0.ne' hσn (-2 * σ)).summable, fun M y hy ↦ ?_,
      fun M y hy ↦ ?_⟩
    · have hyσ : ‖y‖ ≤ σ := by
        have := norm_le_norm_add_norm_sub' y x
        rw [mem_ball, dist_eq_norm] at hy; simp only [σ]; linarith
      have hy1 : ‖y‖ < 1 := lt_of_le_of_lt hyσ hσ
      have hd : DifferentiableAt ℂ (fun p : ℂ ↦ qPochhammer (p ^ 2) (p ^ 2) M) y := by
        simp only [qPochhammer]
        fun_prop
      have : DifferentiableAt ℂ (n73b_s0term M) y := by
        unfold n73b_s0term
        exact ((differentiableAt_const _).mul (by fun_prop)).div hd (n73b_qPoch_ne hy1 M)
      exact this.differentiableWithinAt
    · have hyσ : ‖y‖ ≤ σ := by
        have := norm_le_norm_add_norm_sub' y x
        rw [mem_ball, dist_eq_norm] at hy; simp only [σ]; linarith
      exact n73b_s0term_le hyσ hσ M
  intro p hp
  exact (h p hp).neg

/-- `W(t) = s₀(−t) + (−t; t²)∞·𝔪(−t)` as a function holomorphic in `|t| < 1`. -/
def n73b_WR (t : ℂ) : ℂ := n73b_s0R (-t) + qPochhammerInf (-t) (t ^ 2) * n65a_frakmR (-t)

lemma n73b_WR_eq {t : ℂ} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) : n73b_WR t = n18_W t := by
  have h0 : -t ≠ 0 := neg_ne_zero.2 ht0
  have h1 : ‖-t‖ < 1 := by rwa [norm_neg]
  rw [n73b_WR, n18_W, n73b_s0R_eq h0, n14_frakm_eq h0 h1, n65a_frakmR]

lemma n73b_differentiableOn_WR : DifferentiableOn ℂ n73b_WR (ball 0 1) := by
  intro t ht
  have ht' : -t ∈ ball (0 : ℂ) 1 := by simpa using ht
  have ht1 : ‖t‖ < 1 := by simpa using ht
  have h1 : DifferentiableAt ℂ (fun t ↦ n73b_s0R (-t)) t :=
    (n73b_differentiableOn_s0R.differentiableAt (isOpen_ball.mem_nhds ht')).comp t
      differentiableAt_id.neg
  have h2 : DifferentiableAt ℂ (fun t ↦ n65a_frakmR (-t)) t :=
    (n65a_differentiableOn_frakmR.differentiableAt (isOpen_ball.mem_nhds ht')).comp t
      differentiableAt_id.neg
  exact (h1.add ((differentiableAt_qPochhammerInf_neg_sq ht1).mul h2)).differentiableWithinAt

/-! ### `s^h` and `y_{−1/6, −1}` -/

lemma n73b_norm_cexp {u : ℂ} (hu : 0 < u.im) : ‖cexp (π * I * u)‖ < 1 := by
  simpa using cexp_pi_mem_ball hu

lemma n73b_sh_eq {u : ℂ} (hu : 0 < u.im) : n18_sh (cexp (π * I * u)) = n65a_sh u := by
  rw [n18_sh, n65a_sh, n18_phi_eq_prod (Complex.exp_ne_zero _) (n73b_norm_cexp hu),
    n65a_jacobiTheta_eq hu, n65a_phiR]
  ring

/-- `y_{−1/6, −1} = R^{−1/6}·s^h`. -/
lemma n73b_y_eq {u : ℂ} (hu : 0 < u.im) :
    n65a_y (-1 / 6) 1 u = cexp (π * I * ((-1 / 6 : ℝ) : ℂ) * u) * n18_sh (cexp (π * I * u)) := by
  have h4 : weberFpow (-24 * (-1 / 6 : ℝ)) u = weberF u ^ 4 := by
    rw [show (-24 * (-1 / 6 : ℝ)) = ((4 : ℤ) : ℝ) by norm_num, weberFpow_intCast 4 hu]
    rfl
  have hF := weberF_ne_zero hu
  have he : cexp (π * I * ((-1 / 6 : ℝ) : ℂ) * u) * cexp (π * I * u / 6) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
  rw [n65a_y, h4, n73b_sh_eq hu, n65a_sh_eq_weber, n65a_chi0, pow_one, ← mul_assoc, he, one_mul]
  field_simp

/-- `R(1/u) = e^{πi(−1/u)}` for the `R = e^{−πiτ}` of the lower half-plane. -/
lemma n73b_R_inv (u : ℂ) : n27_R (1 / u) = cexp (π * I * (-1 / u)) := by
  rw [n27_R]; congr 1; ring

lemma n73b_R_neg (τ : ℂ) : n27_R τ = cexp (π * I * (-τ)) := by
  rw [n27_R]; congr 1; ring

lemma n73b_exp_rho {u : ℂ} (hu : u ≠ 0) :
    cexp (π * I * ((-1 / 6 : ℝ) : ℂ) * u) * cexp (π * I * (u + 1 / u) / 6) =
      cexp (π * I * ((-1 / 6 : ℝ) : ℂ) * (-1 / u)) := by
  rw [← Complex.exp_add]; congr 1; push_cast; field_simp; ring

/-- The law of `s^h` in the variable `R`: `s^h(R) = ρ₊·s^h(R′)`, `R = e^{πiu}`, `R′ = e^{−πi/u}`,
`ρ₊ = −(−iu)^{−1/2}e^{πi(u + 1/u)/6}`. -/
lemma n73b_sh_law {u : ℂ} (hu : 0 < u.im) :
    n18_sh (cexp (π * I * u)) = n26_t84_rho u * n18_sh (cexp (π * I * (-1 / u))) := by
  have hu' := n55b_neg_inv_im hu
  have hu0 := n55b_u_ne_zero hu
  have hl := (n65a_theorem55_a (-1 / 6) 1).2.2.2.2 u hu
  rw [n73b_y_eq hu, n73b_y_eq hu'] at hl
  have he := n73b_exp_rho hu0
  have h0 : cexp (π * I * ((-1 / 6 : ℝ) : ℂ) * u) ≠ 0 := Complex.exp_ne_zero _
  apply mul_left_cancel₀ h0
  rw [hl, n26_t84_rho, ← he]
  ring

lemma n73b_Z_inv {u : ℂ} (hu : 0 < u.im) :
    weberZR (cexp (π * I * (-1 / u))) = weberZR (cexp (π * I * u)) := by
  have hZ := (n65a_lemmaP25).2.2.2.1
  rw [← hZ, ← hZ, weberZ, weberZ, weberF_neg_inv hu]

/-! ### Theorem 53 -/

/-- The pair `½𝔱(R)·V₋(R) + ½W₁(R)·V₊(R)`, `R = e^{−πiτ}`. -/
def n73b_G1 (W₁ : ℂ → ℂ) (τ : ℂ) : ℂ × ℂ :=
  (1 / 2 * n20_frt (n27_R τ)) • n20_Vm (n27_R τ) + (1 / 2 * W₁ (n27_R τ)) • n20_Vp (n27_R τ)

lemma n73b_G1_iff (W₁ : ℂ → ℂ) {τ : ℂ} (hτ : τ.im < 0) (s : ℂ) :
    n73b_G1 W₁ τ = n20_G (n27_R τ) + s • n20_Vp (n27_R τ) ↔
      s = 1 / 2 * (W₁ (n27_R τ) - n18_W (n27_R τ)) := by
  rw [n73b_G1, n20_G]
  constructor
  · intro h
    have h' : (1 / 2 * W₁ (n27_R τ)) • n20_Vp (n27_R τ) +
        (1 / 2 * n20_frt (n27_R τ)) • n20_Vm (n27_R τ) =
        (1 / 2 * n18_W (n27_R τ) + s) • n20_Vp (n27_R τ) +
        (1 / 2 * n20_frt (n27_R τ)) • n20_Vm (n27_R τ) := by
      rw [add_smul]; linear_combination (norm := module) h
    have := (n27_g_coord_unique (n27_g_R_ne τ) (n27_g_norm_R hτ) h').1
    linear_combination -this
  · intro h
    rw [h]
    module

/-- **Theorem 53** (v67). Let `W₁` be holomorphic in `|R| < 1`. Then `½𝔱·V₋ + ½W₁·V₊` solves
the continued law if and only if `W₁ = W + E(Z)·s^h` with `E` entire.

Scope: below the axis, `Im τ < 0`, `R = e^{−πiτ}`, `P = e^{πi/τ}` (the text's `u` is `−τ`);
the continued law is `𝒢(τ) = N(τ) + M(τ)·𝒢(−1/τ)` for all such `τ` with `N`, `M` as in
`n27_theorem50`, here for `𝒢(τ) = ½𝔱(R)·V₋(R) + ½W₁(R)·V₊(R)` (`n73b_G1`); `W` is `n18_W`,
`s^h` is `n18_sh`, `Z = R/(−R; R²)²⁴∞` (`weberZR`, `= 𝔣^{−24}` by Lemma P25); "holomorphic in
`|R| < 1`" is `DifferentiableOn` on the unit ball. The identity `W₁ = W + E(Z)·s^h` is stated
for `0 < |R| < 1` (all `R = e^{−πiτ}`); `W` is not defined by its series at `R = 0`, but it agrees
there with a function holomorphic in the whole disc (`n73b_WR`, `n73b_differentiableOn_WR`).
Theorems 20, 37, 38 of the text's "given" are proved (`n27_theorem50` has no hypotheses); (W),
(Γ) enter through Lemmas P25, P26 and Theorem 55 (b) of v68 (`n65a_theorem55_b`), all proved.
The Corollary after the theorem is not included.
[formalises: v67 Theorem 53] -/
theorem n73b_theorem53 (W₁ : ℂ → ℂ) (hW : DifferentiableOn ℂ W₁ (ball 0 1)) :
    (∀ τ : ℂ, τ.im < 0 → n73b_G1 W₁ τ = n27_N τ + n27_M τ (n73b_G1 W₁ (-1 / τ))) ↔
      ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ ∀ τ : ℂ, τ.im < 0 →
        W₁ (n27_R τ) = n18_W (n27_R τ) + E (weberZR (n27_R τ)) * n18_sh (n27_R τ) := by
  rw [n27_theorem50.2 (n73b_G1 W₁)]
  constructor
  · rintro ⟨s, hs, hG⟩
    have hsτ : ∀ τ : ℂ, τ.im < 0 → s τ = 1 / 2 * (W₁ (n27_R τ) - n18_W (n27_R τ)) :=
      fun τ hτ ↦ (n73b_G1_iff W₁ hτ (s τ)).1 (hG τ hτ)
    set y : ℂ → ℂ := fun u ↦ cexp (π * I * ((-1 / 6 : ℝ) : ℂ) * u) *
      (W₁ (cexp (π * I * u)) - n73b_WR (cexp (π * I * u))) with hy
    have hlaw : ∀ u : ℂ, 0 < u.im → y u = (-1) ^ 1 * (-I * u) ^ (-(1 / 2) : ℂ) * y (-1 / u) := by
      intro u hu
      have hu' := n55b_neg_inv_im hu
      have hu0 := n55b_u_ne_zero hu
      have hτ : (-u).im < 0 := by simpa using hu
      have hτ' : (1 / u).im < 0 := by
        have : 1 / u = -(-1 / u) := by ring
        rw [this, neg_im]; linarith
      have h1 := hs (-u) hτ
      rw [n27_rhoP_neg hu, show -1 / -u = 1 / u by ring, hsτ (-u) hτ, hsτ (1 / u) hτ',
        n27_R_neg, n73b_R_inv] at h1
      simp only [hy]
      rw [n73b_WR_eq (Complex.exp_ne_zero _) (n73b_norm_cexp hu),
        n73b_WR_eq (Complex.exp_ne_zero _) (n73b_norm_cexp hu')]
      have he := n73b_exp_rho hu0
      rw [n26_t84_rho] at h1
      rw [← he]
      linear_combination 2 * cexp (π * I * ((-1 / 6 : ℝ) : ℂ) * u) * h1
    obtain ⟨E, hE, hyE⟩ := (n65a_theorem55_b (-1 / 6) (le_refl 1) y).1
      ⟨⟨fun r ↦ W₁ r - n73b_WR r, hW.sub n73b_differentiableOn_WR, fun τ hτ ↦ rfl⟩, hlaw⟩
    refine ⟨E, hE, fun τ hτ ↦ ?_⟩
    have hu : 0 < (-τ).im := by simpa using hτ
    have h := hyE (-τ) hu
    rw [n73b_y_eq hu, (n65a_lemmaP25).2.2.2.1] at h
    simp only [hy] at h
    rw [n73b_WR_eq (Complex.exp_ne_zero _) (n73b_norm_cexp hu)] at h
    rw [n73b_R_neg]
    have h0 : cexp (π * I * ((-1 / 6 : ℝ) : ℂ) * -τ) ≠ 0 := Complex.exp_ne_zero _
    apply mul_left_cancel₀ h0
    linear_combination h
  · rintro ⟨E, hE, hWE⟩
    refine ⟨fun τ ↦ 1 / 2 * (W₁ (n27_R τ) - n18_W (n27_R τ)), fun τ hτ ↦ ?_,
      fun τ hτ ↦ (n73b_G1_iff W₁ hτ _).2 rfl⟩
    have hu : 0 < (-τ).im := by simpa using hτ
    have hτ' := n27_g_neg_inv_im hτ
    have h1 := hWE τ hτ
    have h2 := hWE (-1 / τ) hτ'
    have hl := n73b_sh_law hu
    have hZ := n73b_Z_inv hu
    have hP : n27_R (-1 / τ) = cexp (π * I * (-1 / -τ)) := by
      rw [n27_R]; congr 1; field_simp
    rw [n73b_R_neg] at h1
    rw [hP] at h2
    simp only
    rw [n73b_R_neg, hP, h1, h2, hZ, hl, ← n27_rhoP_neg hu, neg_neg]
    ring

end MockTheta.N73
