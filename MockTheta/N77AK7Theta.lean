module

public import QSeries.Indefinite.GaussPoisson
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

/-!
# Theta functions of `ℚ(√3)` for Cohen's Maass form

`f(V, u, a, b) = exp(−(πV/24)(a²e^{2u} + b²e^{−2u}))` (`n77_ak7_f`). Three theta functions with
a weight `h(N)` on the norm (`|h(n)| ≤ H(1 + |n|)`, `n77_ak7_HW`):

* `Θ₀`: `λ = (6ν+1) + 4√3m`, weight `χ(ν)(−1)^m`, `χ(ν) = 1, −1, −1, 1` for `ν ≡ 0, 1, 2, 3 (4)`;
* `Θ₁`: `λ = (6ν+1) + 2√3(2m+1)`, weight `χ(ν + 2m + 1)`;
* `Θ_D`: `Λ = ((6ν+1) + √3(2j+1))/√2`, weight `χ(ν)`.

All are invariant under `u ↦ u + L`, `L = 2 log η`, `η = 2 + √3` (multiplication by `η²`).
The lattice of `Θ_D` is `(1 ± √3)` times the union of those of `Θ₀` and `Θ₁`, so
`Θ_D[h](u) = Θ₀[h̃](u + c) + Θ₀[h̃](u − c) + Θ₁[h̃](u + c) − Θ₁[h̃](u − c)`, `c = (log η)/2`,
`h̃(n) = h(−n)` (`n77_ak7_ThD_split`), and `∫₀^L Θ_D[h] = 2∫₀^L Θ₀[h̃]` (`n77_ak7_int_ThD`).
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory

noncomputable section

namespace MockTheta.N77

open QSeries.Indefinite

/-! ### Constants -/

/-- `η = 2 + √3`. -/
def n77_ak7_eta : ℝ := 2 + √3

lemma n77_ak7_s3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma n77_ak7_s3_pos : 0 < √3 := Real.sqrt_pos.2 (by norm_num)

lemma n77_ak7_eta_pos : 0 < n77_ak7_eta := by unfold n77_ak7_eta; positivity

lemma n77_ak7_eta_mul : n77_ak7_eta * (2 - √3) = 1 := by
  unfold n77_ak7_eta; nlinarith [n77_ak7_s3]

/-- The half shift `c = (log η)/2`, `e^{2c} = η`. -/
def n77_ak7_c : ℝ := Real.log n77_ak7_eta / 2

/-- The period `L = 2 log η`, `e^L = η² = 7 + 4√3`. -/
def n77_ak7_L : ℝ := 2 * Real.log n77_ak7_eta

lemma n77_ak7_exp_2c : rexp (2 * n77_ak7_c) = n77_ak7_eta := by
  rw [n77_ak7_c, show 2 * (Real.log n77_ak7_eta / 2) = Real.log n77_ak7_eta by ring,
    Real.exp_log n77_ak7_eta_pos]

lemma n77_ak7_exp_neg_2c : rexp (-(2 * n77_ak7_c)) = 2 - √3 := by
  rw [Real.exp_neg, n77_ak7_exp_2c]
  exact inv_eq_of_mul_eq_one_right n77_ak7_eta_mul

lemma n77_ak7_exp_L : rexp n77_ak7_L = 7 + 4 * √3 := by
  rw [n77_ak7_L, show 2 * Real.log n77_ak7_eta = Real.log n77_ak7_eta + Real.log n77_ak7_eta by
    ring, Real.exp_add, Real.exp_log n77_ak7_eta_pos, n77_ak7_eta]
  nlinarith [n77_ak7_s3]

lemma n77_ak7_exp_neg_L : rexp (-n77_ak7_L) = 7 - 4 * √3 := by
  rw [Real.exp_neg, n77_ak7_exp_L]
  refine inv_eq_of_mul_eq_one_right ?_
  nlinarith [n77_ak7_s3]

lemma n77_ak7_L_pos : 0 < n77_ak7_L := by
  have : 1 < n77_ak7_eta := by unfold n77_ak7_eta; linarith [n77_ak7_s3_pos]
  unfold n77_ak7_L; have := Real.log_pos this; linarith

/-! ### The Gaussian `f` -/

/-- `f(V, u, a, b) = exp(−(πV/24)(a²e^{2u} + b²e^{−2u}))`. -/
def n77_ak7_f (V u a b : ℝ) : ℝ :=
  rexp (-(π * V / 24) * (a ^ 2 * rexp (2 * u) + b ^ 2 * rexp (-(2 * u))))

lemma n77_ak7_f_sq {V u a b a' b' : ℝ} (ha : a ^ 2 = a' ^ 2) (hb : b ^ 2 = b' ^ 2) :
    n77_ak7_f V u a b = n77_ak7_f V u a' b' := by
  rw [n77_ak7_f, n77_ak7_f, ha, hb]

lemma n77_ak7_f_shift (V u c a b : ℝ) :
    n77_ak7_f V (u + c) a b = n77_ak7_f V u (a * rexp c) (b * rexp (-c)) := by
  unfold n77_ak7_f
  congr 2
  rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_assoc, mul_assoc,
    ← Real.exp_add, ← Real.exp_add]
  push_cast
  ring_nf

lemma n77_ak7_f_pos (V u a b : ℝ) : 0 < n77_ak7_f V u a b := Real.exp_pos _

lemma n77_ak7_continuous_f (V a b : ℝ) : Continuous fun u ↦ n77_ak7_f V u a b := by
  unfold n77_ak7_f; fun_prop

lemma n77_ak7_f_le {V M u : ℝ} (hV : 0 < V) (hu : |u| ≤ M) (a b : ℝ) :
    n77_ak7_f V u a b ≤ rexp (-(π * V / 24 * rexp (-(2 * M))) * (a ^ 2 + b ^ 2)) := by
  unfold n77_ak7_f
  refine Real.exp_le_exp.2 ?_
  have h1 : rexp (-(2 * M)) ≤ rexp (2 * u) := Real.exp_le_exp.2 (by
    linarith [neg_abs_le u])
  have h2 : rexp (-(2 * M)) ≤ rexp (-(2 * u)) := Real.exp_le_exp.2 (by linarith [le_abs_self u])
  have hc : 0 < π * V / 24 := by positivity
  have : rexp (-(2 * M)) * (a ^ 2 + b ^ 2) ≤ a ^ 2 * rexp (2 * u) + b ^ 2 * rexp (-(2 * u)) := by
    nlinarith [sq_nonneg a, sq_nonneg b]
  nlinarith

/-- `(1 + X)e^{−cX} ≤ (1 + 2/c)e^{−cX/2}` for `X ≥ 0`. -/
lemma n77_ak7_poly_exp_le {c X : ℝ} (hc : 0 < c) (hX : 0 ≤ X) :
    (1 + X) * rexp (-c * X) ≤ (1 + 2 / c) * rexp (-(c / 2) * X) := by
  have e : rexp (-c * X) = rexp (-(c / 2) * X) * rexp (-(c / 2) * X) := by
    rw [← Real.exp_add]; ring_nf
  have hb : X * rexp (-(c / 2) * X) ≤ 2 / c := by
    have h1 : 1 + c / 2 * X ≤ rexp (c / 2 * X) := by
      have := Real.add_one_le_exp (c / 2 * X); linarith
    have h2 : rexp (-(c / 2) * X) * rexp (c / 2 * X) = 1 := by
      rw [← Real.exp_add]; ring_nf; simp
    have h3 : 0 < rexp (-(c / 2) * X) := Real.exp_pos _
    rw [le_div_iff₀ hc]
    nlinarith
  have h4 : rexp (-(c / 2) * X) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h5 : 0 < rexp (-(c / 2) * X) := Real.exp_pos _
  rw [e]
  nlinarith

/-- A summable majorant, uniform for `|u| ≤ M`, of `w(p)f(V, u, a(p), b(p))`. -/
lemma n77_ak7_maj {V M H κ s₁ s₂ o₁ o₂ : ℝ} (hV : 0 < V) (hκ : 0 < κ) (h₁ : s₁ ≠ 0)
    (h₂ : s₂ ≠ 0) {w a b : ℤ × ℤ → ℝ} (hw : ∀ p, |w p| ≤ H * (1 + (a p ^ 2 + b p ^ 2)))
    (hab : ∀ p, κ * ((s₁ * p.1 + o₁) ^ 2 + (s₂ * p.2 + o₂) ^ 2) ≤ a p ^ 2 + b p ^ 2) :
    ∃ g : ℤ × ℤ → ℝ, Summable g ∧
      ∀ p u, |u| ≤ M → |w p * n77_ak7_f V u (a p) (b p)| ≤ g p := by
  set c := π * V / 24 * rexp (-(2 * M)) with hc_def
  have hc : 0 < c := by positivity
  have hδ : 0 < c * κ / 2 / π := by positivity
  refine ⟨fun p ↦ |H| * (1 + 2 / c) *
    rexp (-π * (c * κ / 2 / π) * ((s₁ * p.1 + o₁) ^ 2 + (s₂ * p.2 + o₂) ^ 2)),
    (summable_gauss2 hδ h₁ h₂ o₁ o₂).mul_left _, fun p u hu ↦ ?_⟩
  set X := a p ^ 2 + b p ^ 2
  have hX : 0 ≤ X := by positivity
  rw [abs_mul, abs_of_pos (n77_ak7_f_pos _ _ _ _)]
  have hf := n77_ak7_f_le hV hu (a p) (b p)
  have hw' : |w p| ≤ |H| * (1 + X) := (hw p).trans (by
    gcongr; exact le_abs_self H)
  have hpe := n77_ak7_poly_exp_le hc hX
  have hq : rexp (-(c / 2) * X) ≤
      rexp (-π * (c * κ / 2 / π) * ((s₁ * p.1 + o₁) ^ 2 + (s₂ * p.2 + o₂) ^ 2)) := by
    refine Real.exp_le_exp.2 ?_
    have := hab p
    have hπ : π ≠ 0 := Real.pi_ne_zero
    have e : -π * (c * κ / 2 / π) * ((s₁ * p.1 + o₁) ^ 2 + (s₂ * p.2 + o₂) ^ 2) =
        -(c / 2) * (κ * ((s₁ * p.1 + o₁) ^ 2 + (s₂ * p.2 + o₂) ^ 2)) := by
      field_simp
    rw [e]
    nlinarith
  calc |w p| * n77_ak7_f V u (a p) (b p) ≤ |H| * (1 + X) * rexp (-c * X) := by
        refine mul_le_mul hw' (by simpa [neg_mul, X] using hf) (n77_ak7_f_pos _ _ _ _).le
          (by positivity)
    _ = |H| * ((1 + X) * rexp (-c * X)) := by ring
    _ ≤ |H| * ((1 + 2 / c) * rexp (-(c / 2) * X)) := by gcongr
    _ ≤ _ := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hq (by positivity)

/-- Consequences of a majorant: summability, continuity on `[−M, M]`. -/
lemma n77_ak7_maj_summable {u : ℝ} {F : ℤ × ℤ → ℝ → ℝ}
    (hg : ∃ g : ℤ × ℤ → ℝ, Summable g ∧ ∀ p v, |v| ≤ |u| → |F p v| ≤ g p) :
    Summable fun p ↦ F p u := by
  obtain ⟨g, hg, hb⟩ := hg
  exact Summable.of_norm_bounded hg fun p ↦ by
    rw [Real.norm_eq_abs]; exact hb p u le_rfl

lemma n77_ak7_maj_cont {M : ℝ} {F : ℤ × ℤ → ℝ → ℝ} (hF : ∀ p, Continuous (F p))
    (hg : ∃ g : ℤ × ℤ → ℝ, Summable g ∧ ∀ p v, |v| ≤ M → |F p v| ≤ g p) :
    ContinuousOn (fun v ↦ ∑' p, F p v) (Icc (-M) M) := by
  obtain ⟨g, hg, hb⟩ := hg
  refine continuousOn_tsum (fun p ↦ (hF p).continuousOn) hg fun p v hv ↦ ?_
  rw [Real.norm_eq_abs]
  exact hb p v (abs_le.2 ⟨hv.1, hv.2⟩)

/-! ### The weight `χ` and the lattices -/

/-- `χ(ν) = 1, −1, −1, 1` for `ν ≡ 0, 1, 2, 3 (mod 4)`. -/
def n77_ak7_chi (ν : ℤ) : ℝ := if ν % 4 = 0 ∨ ν % 4 = 3 then 1 else -1

/-- `(−1)^k`. -/
def n77_ak7_par (k : ℤ) : ℝ := if k % 2 = 0 then 1 else -1

lemma n77_ak7_abs_chi (ν : ℤ) : |n77_ak7_chi ν| = 1 := by
  unfold n77_ak7_chi; split_ifs <;> simp

lemma n77_ak7_abs_par (k : ℤ) : |n77_ak7_par k| = 1 := by
  unfold n77_ak7_par; split_ifs <;> simp

lemma n77_ak7_chi_mod {a b : ℤ} (h : a % 4 = b % 4) : n77_ak7_chi a = n77_ak7_chi b := by
  unfold n77_ak7_chi; rw [h]

lemma n77_ak7_chi_add_two (ν : ℤ) : n77_ak7_chi (ν + 2) = -n77_ak7_chi ν := by
  unfold n77_ak7_chi; split_ifs <;> first | omega | norm_num

lemma n77_ak7_chi_add_two_mul (ν k : ℤ) :
    n77_ak7_chi (ν + 2 * k) = n77_ak7_chi ν * n77_ak7_par k := by
  unfold n77_ak7_chi n77_ak7_par; split_ifs <;> first | omega | norm_num

/-- The weight `χ(ν)(−1)^m` of `Θ₀`. -/
def n77_ak7_phi0 (p : ℤ × ℤ) : ℝ := n77_ak7_chi p.1 * n77_ak7_par p.2

/-- The weight `χ(ν + 2m + 1)` of `Θ₁`. -/
def n77_ak7_phi1 (p : ℤ × ℤ) : ℝ := n77_ak7_chi (p.1 + 2 * p.2 + 1)

lemma n77_ak7_abs_phi0 (p : ℤ × ℤ) : |n77_ak7_phi0 p| = 1 := by
  rw [n77_ak7_phi0, abs_mul, n77_ak7_abs_chi, n77_ak7_abs_par, one_mul]

/-- `λ = (6ν + 1) + 4√3m`, `λ′ = (6ν + 1) − 4√3m`, `N = λλ′ = (6ν + 1)² − 48m²`. -/
def n77_ak7_l0 (p : ℤ × ℤ) : ℝ := (6 * p.1 + 1 : ℤ) + 4 * √3 * p.2
def n77_ak7_l0c (p : ℤ × ℤ) : ℝ := (6 * p.1 + 1 : ℤ) - 4 * √3 * p.2
def n77_ak7_N0 (p : ℤ × ℤ) : ℤ := (6 * p.1 + 1) ^ 2 - 48 * p.2 ^ 2

/-- `λ = (6ν + 1) + 2√3(2m + 1)`, `N = (6ν + 1)² − 12(2m + 1)²`. -/
def n77_ak7_l1 (p : ℤ × ℤ) : ℝ := (6 * p.1 + 1 : ℤ) + 2 * √3 * (2 * p.2 + 1 : ℤ)
def n77_ak7_l1c (p : ℤ × ℤ) : ℝ := (6 * p.1 + 1 : ℤ) - 2 * √3 * (2 * p.2 + 1 : ℤ)
def n77_ak7_N1 (p : ℤ × ℤ) : ℤ := (6 * p.1 + 1) ^ 2 - 12 * (2 * p.2 + 1) ^ 2

/-- `Λ = ((6ν + 1) + √3(2j + 1))/√2`, `N = ΛΛ′ = ((6ν + 1)² − 3(2j + 1)²)/2`. -/
def n77_ak7_lD (q : ℤ × ℤ) : ℝ := ((6 * q.1 + 1 : ℤ) + √3 * (2 * q.2 + 1 : ℤ)) / √2
def n77_ak7_lDc (q : ℤ × ℤ) : ℝ := ((6 * q.1 + 1 : ℤ) - √3 * (2 * q.2 + 1 : ℤ)) / √2
def n77_ak7_ND (q : ℤ × ℤ) : ℤ := 18 * q.1 ^ 2 + 6 * q.1 - 6 * q.2 ^ 2 - 6 * q.2 - 1

lemma n77_ak7_l0_mul (p : ℤ × ℤ) : n77_ak7_l0 p * n77_ak7_l0c p = n77_ak7_N0 p := by
  simp only [n77_ak7_l0, n77_ak7_l0c, n77_ak7_N0]; push_cast
  linear_combination (-16 * (p.2 : ℝ) ^ 2) * n77_ak7_s3

lemma n77_ak7_l1_mul (p : ℤ × ℤ) : n77_ak7_l1 p * n77_ak7_l1c p = n77_ak7_N1 p := by
  simp only [n77_ak7_l1, n77_ak7_l1c, n77_ak7_N1]; push_cast
  linear_combination (-4 * (2 * (p.2 : ℝ) + 1) ^ 2) * n77_ak7_s3

lemma n77_ak7_s2sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma n77_ak7_lD_mul (q : ℤ × ℤ) : n77_ak7_lD q * n77_ak7_lDc q = n77_ak7_ND q := by
  simp only [n77_ak7_lD, n77_ak7_lDc, n77_ak7_ND]; push_cast
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  field_simp
  rw [n77_ak7_s2sq]
  linear_combination (-(2 * (q.2 : ℝ) + 1) ^ 2) * n77_ak7_s3

lemma n77_ak7_l0_sq (p : ℤ × ℤ) : n77_ak7_l0 p ^ 2 + n77_ak7_l0c p ^ 2 =
    2 * ((6 * p.1 + 1 : ℝ) ^ 2 + 48 * (p.2 : ℝ) ^ 2) := by
  simp only [n77_ak7_l0, n77_ak7_l0c]; push_cast
  linear_combination (32 * (p.2 : ℝ) ^ 2) * n77_ak7_s3

lemma n77_ak7_l1_sq (p : ℤ × ℤ) : n77_ak7_l1 p ^ 2 + n77_ak7_l1c p ^ 2 =
    2 * ((6 * p.1 + 1 : ℝ) ^ 2 + 12 * (2 * (p.2 : ℝ) + 1) ^ 2) := by
  simp only [n77_ak7_l1, n77_ak7_l1c]; push_cast
  linear_combination (8 * (2 * (p.2 : ℝ) + 1) ^ 2) * n77_ak7_s3

lemma n77_ak7_lD_sq (q : ℤ × ℤ) : n77_ak7_lD q ^ 2 + n77_ak7_lDc q ^ 2 =
    (6 * q.1 + 1 : ℝ) ^ 2 + 3 * (2 * (q.2 : ℝ) + 1) ^ 2 := by
  simp only [n77_ak7_lD, n77_ak7_lDc]; push_cast
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  field_simp
  rw [n77_ak7_s2sq]
  linear_combination (2 * (2 * (q.2 : ℝ) + 1) ^ 2) * n77_ak7_s3

/-- `|ab| ≤ a² + b²`. -/
lemma n77_ak7_abs_mul_le (a b : ℝ) : |a * b| ≤ a ^ 2 + b ^ 2 := by
  rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b, sq_abs a, sq_abs b,
    sq_nonneg (|a| - |b|)]

/-! ### Weights and the three theta functions -/

/-- Admissible weights: `|h(n)| ≤ H(1 + |n|)`. -/
def n77_ak7_HW (h : ℤ → ℝ) : Prop := ∃ H : ℝ, ∀ n, |h n| ≤ H * (1 + |(n : ℝ)|)

lemma n77_ak7_HW_neg {h : ℤ → ℝ} (hh : n77_ak7_HW h) : n77_ak7_HW fun n ↦ h (-n) := by
  obtain ⟨H, hH⟩ := hh
  exact ⟨H, fun n ↦ by simpa using hH (-n)⟩

/-- `Θ₀[h](V, u) = Σ χ(ν)(−1)^m h(N) f(V, u, λ, λ′)`. -/
def n77_ak7_Th0 (h : ℤ → ℝ) (V u : ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, n77_ak7_phi0 p * h (n77_ak7_N0 p) * n77_ak7_f V u (n77_ak7_l0 p) (n77_ak7_l0c p)

/-- `Θ₁[h](V, u) = Σ χ(ν + 2m + 1) h(N) f(V, u, λ, λ′)`. -/
def n77_ak7_Th1 (h : ℤ → ℝ) (V u : ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, n77_ak7_phi1 p * h (n77_ak7_N1 p) * n77_ak7_f V u (n77_ak7_l1 p) (n77_ak7_l1c p)

/-- `Θ_D[h](V, u) = Σ χ(ν) h(N) f(V, u, Λ, Λ′)`. -/
def n77_ak7_ThD (h : ℤ → ℝ) (V u : ℝ) : ℝ :=
  ∑' q : ℤ × ℤ, n77_ak7_chi q.1 * h (n77_ak7_ND q) * n77_ak7_f V u (n77_ak7_lD q) (n77_ak7_lDc q)

/-- The weight bound in the form used by `n77_ak7_maj`. -/
lemma n77_ak7_wbound {h : ℤ → ℝ} {H : ℝ} (hH : ∀ n, |h n| ≤ H * (1 + |(n : ℝ)|)) {c : ℝ}
    (hc : |c| = 1) {a b : ℝ} {N : ℤ} (hN : a * b = N) :
    |c * h N| ≤ H * (1 + (a ^ 2 + b ^ 2)) := by
  rw [abs_mul, hc, one_mul]
  refine (hH N).trans ?_
  have hH0 : 0 ≤ H := by
    have := (abs_nonneg _).trans (hH 0); simp at this; linarith
  gcongr
  rw [← hN]; exact n77_ak7_abs_mul_le a b

lemma n77_ak7_maj0 {h : ℤ → ℝ} (hh : n77_ak7_HW h) {V : ℝ} (hV : 0 < V) (M : ℝ) :
    ∃ g : ℤ × ℤ → ℝ, Summable g ∧ ∀ p u, |u| ≤ M →
      |n77_ak7_phi0 p * h (n77_ak7_N0 p) * n77_ak7_f V u (n77_ak7_l0 p) (n77_ak7_l0c p)| ≤
        g p := by
  obtain ⟨H, hH⟩ := hh
  exact n77_ak7_maj (κ := 1) (s₁ := 6) (s₂ := 4) (o₁ := 1) (o₂ := 0) hV one_pos
    (by norm_num) (by norm_num)
    (fun p ↦ n77_ak7_wbound hH (n77_ak7_abs_phi0 p) (n77_ak7_l0_mul p))
    (fun p ↦ by rw [n77_ak7_l0_sq]; nlinarith [sq_nonneg (p.2 : ℝ)])

lemma n77_ak7_maj1 {h : ℤ → ℝ} (hh : n77_ak7_HW h) {V : ℝ} (hV : 0 < V) (M : ℝ) :
    ∃ g : ℤ × ℤ → ℝ, Summable g ∧ ∀ p u, |u| ≤ M →
      |n77_ak7_phi1 p * h (n77_ak7_N1 p) * n77_ak7_f V u (n77_ak7_l1 p) (n77_ak7_l1c p)| ≤
        g p := by
  obtain ⟨H, hH⟩ := hh
  exact n77_ak7_maj (κ := 1) (s₁ := 6) (s₂ := 2) (o₁ := 1) (o₂ := 1) hV one_pos
    (by norm_num) (by norm_num)
    (fun p ↦ n77_ak7_wbound hH (n77_ak7_abs_chi _) (n77_ak7_l1_mul p))
    (fun p ↦ by rw [n77_ak7_l1_sq]; nlinarith [sq_nonneg (2 * (p.2 : ℝ) + 1)])

lemma n77_ak7_majD {h : ℤ → ℝ} (hh : n77_ak7_HW h) {V : ℝ} (hV : 0 < V) (M : ℝ) :
    ∃ g : ℤ × ℤ → ℝ, Summable g ∧ ∀ q u, |u| ≤ M →
      |n77_ak7_chi q.1 * h (n77_ak7_ND q) * n77_ak7_f V u (n77_ak7_lD q) (n77_ak7_lDc q)| ≤
        g q := by
  obtain ⟨H, hH⟩ := hh
  exact n77_ak7_maj (κ := 1) (s₁ := 6) (s₂ := 2) (o₁ := 1) (o₂ := 1) hV one_pos
    (by norm_num) (by norm_num)
    (fun q ↦ n77_ak7_wbound hH (n77_ak7_abs_chi _) (n77_ak7_lD_mul q))
    (fun q ↦ by rw [n77_ak7_lD_sq]; nlinarith [sq_nonneg (2 * (q.2 : ℝ) + 1)])

lemma n77_ak7_summable0 {h : ℤ → ℝ} (hh : n77_ak7_HW h) {V : ℝ} (hV : 0 < V) (u : ℝ) :
    Summable fun p ↦ n77_ak7_phi0 p * h (n77_ak7_N0 p) *
      n77_ak7_f V u (n77_ak7_l0 p) (n77_ak7_l0c p) :=
  n77_ak7_maj_summable (n77_ak7_maj0 hh hV |u|)

lemma n77_ak7_summable1 {h : ℤ → ℝ} (hh : n77_ak7_HW h) {V : ℝ} (hV : 0 < V) (u : ℝ) :
    Summable fun p ↦ n77_ak7_phi1 p * h (n77_ak7_N1 p) *
      n77_ak7_f V u (n77_ak7_l1 p) (n77_ak7_l1c p) :=
  n77_ak7_maj_summable (n77_ak7_maj1 hh hV |u|)

lemma n77_ak7_summableD {h : ℤ → ℝ} (hh : n77_ak7_HW h) {V : ℝ} (hV : 0 < V) (u : ℝ) :
    Summable fun q ↦ n77_ak7_chi q.1 * h (n77_ak7_ND q) *
      n77_ak7_f V u (n77_ak7_lD q) (n77_ak7_lDc q) :=
  n77_ak7_maj_summable (n77_ak7_majD hh hV |u|)

lemma n77_ak7_cont0 {h : ℤ → ℝ} (hh : n77_ak7_HW h) {V : ℝ} (hV : 0 < V) (M : ℝ) :
    ContinuousOn (n77_ak7_Th0 h V) (Icc (-M) M) :=
  n77_ak7_maj_cont (fun _ ↦ (n77_ak7_continuous_f _ _ _).const_mul _) (n77_ak7_maj0 hh hV M)

lemma n77_ak7_cont1 {h : ℤ → ℝ} (hh : n77_ak7_HW h) {V : ℝ} (hV : 0 < V) (M : ℝ) :
    ContinuousOn (n77_ak7_Th1 h V) (Icc (-M) M) :=
  n77_ak7_maj_cont (fun _ ↦ (n77_ak7_continuous_f _ _ _).const_mul _) (n77_ak7_maj1 hh hV M)

lemma n77_ak7_contD {h : ℤ → ℝ} (hh : n77_ak7_HW h) {V : ℝ} (hV : 0 < V) (M : ℝ) :
    ContinuousOn (n77_ak7_ThD h V) (Icc (-M) M) :=
  n77_ak7_maj_cont (fun _ ↦ (n77_ak7_continuous_f _ _ _).const_mul _) (n77_ak7_majD hh hV M)

/-- A function continuous on every `[−M, M]` is interval integrable. -/
lemma n77_ak7_ii {F : ℝ → ℝ} (hF : ∀ M, ContinuousOn F (Icc (-M) M)) (a b : ℝ) :
    IntervalIntegrable F volume a b := by
  refine ContinuousOn.intervalIntegrable ((hF (max |a| |b|)).mono ?_)
  intro x hx
  rw [Set.mem_uIcc] at hx
  constructor <;> rcases hx with hx | hx <;>
    linarith [le_abs_self a, le_abs_self b, neg_abs_le a, neg_abs_le b,
      le_max_left |a| |b|, le_max_right |a| |b|, hx.1, hx.2]

end MockTheta.N77
