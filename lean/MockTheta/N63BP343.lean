module

public import MockTheta.N53P343
public import QSeries.Analytic.SinBernoulli
import Mathlib.Tactic

/-!
# v252 Lemma P343 for every `K ≥ 1`

Notation of v16 §1 at real `x = 1/X`, `X ≥ 2` (real), `t = −2πix`, `b = √x`: `Λ(u)` is Faddeev's
integral `fadInt x u (1/2)` on the strip `|Im u| ≤ π`; outside the strip the text's `−Λ(u) = S + E`
is read, as in `N53P343`, as `Ψ(u/(2πb)) = e^{S + E}` with `Ψ = n29_Psi x (1/2)` (the continuation
of `1/Φ_b = e^{−Λ}` by the functional equation). `B_n(x)` is Mathlib's `Polynomial.bernoulli n`
evaluated at `x`.

* `n63_b_Li j z = Σ_{n≥1} n^{2j−2}zⁿ` (`Li_{2−2j}(z)`), with `n63_b_Li 0 = V210.Li2` and
  `n63_b_Li 1 z = z/(1 − z)` (`n63_b_Li_zero`, `n63_b_Li_one`);
* `n63_b_S K t z = Σ_{j<K} B_{2j}(½)/(2j)!·t^{2j}/t·Li_{2−2j}(z)`, the main term; `n63_b_S_one`,
  `n63_b_S_two` give the main terms of `N53.n53_p343` for `K = 1, 2`;
* `n63_b_strip`: on `Re u ≤ −δ`, `|Im u| ≤ π`: `‖−Λ(u) − S_K(t, −e^u)‖ ≤ C‖t‖^{2K−1}`
  (residues at `σ = in`, `1 ≤ n ≤ ⌊X/2⌋`, as in `N50.n50_p343_setup`, and the Bernoulli expansion
  of `θ/sin θ`, `QSeries.Analytic.sb_theta_div_sin_pos`);
* `n63_b_p343_one` (tagged): part (1) on `Re u ≤ −δ`, `|Im u| ≤ 3π` (the factors `P_N` of the
  functional equation as in `N53.n53_p343_one`);
* `n63_b_p343_two` (tagged): part (2) on `Re w ≥ δ`, `|Im w| ≤ 3π`, by inversion
  (`n63_b_inv`, from the proof of `N53.n53_p343_two`);
* `n63_b_p343` (tagged): the whole Lemma.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic Finset
open scoped Real Nat

noncomputable section

namespace MockTheta.N63

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N34 MockTheta.N39 MockTheta.N46
  MockTheta.N49 MockTheta.N50 MockTheta.N53

/-! ### Negative-index polylogarithms and the main term -/

/-- `Li_{2−2j}(z) = Σ_{n≥1} n^{2j−2}zⁿ` (for `‖z‖ < 1`). -/
def n63_b_Li (j : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ (n + 1) * ((n : ℂ) + 1) ^ (2 * j) / ((n : ℂ) + 1) ^ 2

/-- The coefficient `B_{2j}(½)/(2j)!`. -/
def n63_b_coef (j : ℕ) : ℂ :=
  (Rat.cast ((Polynomial.bernoulli (2 * j)).eval (1 / 2)) : ℂ) / ((2 * j)! : ℂ)

/-- The main term `S_K(t, z) = Σ_{j<K} B_{2j}(½)/(2j)!·t^{2j}/t·Li_{2−2j}(z)`. -/
def n63_b_S (K : ℕ) (t z : ℂ) : ℂ :=
  ∑ j ∈ range K, n63_b_coef j * t ^ (2 * j) / t * n63_b_Li j z

lemma n63_b_Li_zero (z : ℂ) : n63_b_Li 0 z = V210.Li2 z := by
  simp [n63_b_Li, V210.Li2]

lemma n63_b_Li_one {z : ℂ} (hz : ‖z‖ < 1) : n63_b_Li 1 z = z / (1 - z) := by
  have e : ∀ n : ℕ, z ^ (n + 1) * ((n : ℂ) + 1) ^ (2 * 1) / ((n : ℂ) + 1) ^ 2 = z * z ^ n := by
    intro n
    have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp
    ring
  simp only [n63_b_Li, e]
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hz, div_eq_mul_inv]

lemma n63_b_coef_zero : n63_b_coef 0 = 1 := by
  simp [n63_b_coef]

lemma n63_b_coef_one : n63_b_coef 1 = -(1 / 24) := by
  simp [n63_b_coef, Polynomial.bernoulli, Finset.sum_range_succ, bernoulli_two]
  norm_num

lemma n63_b_S_one (t z : ℂ) : n63_b_S 1 t z = V210.Li2 z / t := by
  simp [n63_b_S, n63_b_coef_zero, n63_b_Li_zero]
  ring

lemma n63_b_S_two {t z : ℂ} (ht : t ≠ 0) (hz : ‖z‖ < 1) :
    n63_b_S 2 t z = V210.Li2 z / t + -(1 / 24) * t * (z / (1 - z)) := by
  simp only [n63_b_S, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, n63_b_coef_zero,
    n63_b_coef_one, n63_b_Li_zero, n63_b_Li_one hz]
  field_simp
  ring

/-! ### Elementary bounds -/

/-- `m^p·e^{−δm} ≤ p!(2/δ)^p·e^{−δm/2}`. -/
lemma n63_b_pow_mul_exp {δ : ℝ} (hδ : 0 < δ) (p m : ℕ) :
    (m : ℝ) ^ p * Real.exp (-δ) ^ m ≤ p ! * (2 / δ) ^ p * Real.exp (-(δ / 2)) ^ m := by
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  have h := Real.pow_div_factorial_le_exp (δ * m / 2) (by positivity) p
  have hf : (0 : ℝ) < p ! := by exact_mod_cast Nat.factorial_pos p
  rw [div_le_iff₀ hf] at h
  have e1 : (m : ℝ) ^ p = (δ * m / 2) ^ p * (2 / δ) ^ p := by
    rw [← mul_pow]; congr 1; field_simp
  have e2 : Real.exp (δ * m / 2) * Real.exp (m * -δ) = Real.exp (m * -(δ / 2)) := by
    rw [← Real.exp_add]; ring_nf
  rw [e1]
  calc (δ * m / 2) ^ p * (2 / δ) ^ p * Real.exp (m * -δ)
      ≤ Real.exp (δ * m / 2) * p ! * (2 / δ) ^ p * Real.exp (m * -δ) := by gcongr
    _ = p ! * (2 / δ) ^ p * (Real.exp (δ * m / 2) * Real.exp (m * -δ)) := by ring
    _ = _ := by rw [e2]

/-- `e^{−δX/4}·X ≤ (2K)!(4/δ)^{2K}·X^{−(2K−1)}` for `K ≥ 1`. -/
lemma n63_b_exp_mul_le {δ X : ℝ} (hδ : 0 < δ) (hX : 0 < X) {K : ℕ} (hK : 1 ≤ K) :
    Real.exp (-(δ * X / 4)) * X ≤ (2 * K)! * (4 / δ) ^ (2 * K) * X⁻¹ ^ (2 * K - 1) := by
  have h := Real.pow_div_factorial_le_exp (δ * X / 4) (by positivity) (2 * K)
  have hf : (0 : ℝ) < (2 * K)! := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_iff₀ hf] at h
  have e1 : X ^ (2 * K) = (δ * X / 4) ^ (2 * K) * (4 / δ) ^ (2 * K) := by
    rw [← mul_pow]; congr 1; field_simp
  have h2 : Real.exp (-(δ * X / 4)) * X ^ (2 * K) ≤ (2 * K)! * (4 / δ) ^ (2 * K) := by
    rw [e1, Real.exp_neg]
    have he := Real.exp_pos (δ * X / 4)
    rw [inv_mul_le_iff₀ he]
    calc (δ * X / 4) ^ (2 * K) * (4 / δ) ^ (2 * K) ≤ Real.exp (δ * X / 4) * (2 * K)! *
        (4 / δ) ^ (2 * K) := by gcongr
      _ = _ := by ring
  have e2 : X ^ (2 * K) = X ^ (2 * K - 1) * X := by
    rw [← pow_succ]; congr 1; omega
  rw [e2] at h2
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith

/-! ### One residue -/

/-- `−2πi·Res_{σ = im} = zᵐ/(m²t)·(θ/sin θ)`, `θ = πmx`, `z = −e^u`. -/
lemma n63_b_res {x : ℝ} (hx0 : 0 < x) (u : ℂ) (n : ℕ) :
    -fadRes x u (n + 1) = (-cexp u) ^ (n + 1) / (((n : ℂ) + 1) ^ 2 * (-2 * π * I * x)) *
      ((π * ((n + 1 : ℕ) : ℝ) * x / Real.sin (π * ((n + 1 : ℕ) : ℝ) * x) : ℝ) : ℂ) := by
  have hpi := Real.pi_pos
  rw [fadRes]
  set θ : ℝ := π * ((n + 1 : ℕ) : ℝ) * x with hθ
  by_cases hs : Real.sin θ = 0
  · rw [hs]; simp
  have hs' : (Real.sin θ : ℂ) ≠ 0 := by exact_mod_cast hs
  have hθc : (θ : ℂ) = π * ((n : ℂ) + 1) * x := by rw [hθ]; push_cast; ring
  have hpc : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  push_cast
  rw [hθc]
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- `c_jθ^{2j} = B_{2j}(½)/(2j)!·(mt)^{2j}` for `θ = πmx`, `t = −2πix`. -/
lemma n63_b_coef_eq (x : ℝ) (n j : ℕ) :
    ((sb_c j * (π * ((n + 1 : ℕ) : ℝ) * x) ^ (2 * j) : ℝ) : ℂ) =
      n63_b_coef j * (((n : ℂ) + 1) * (-2 * π * I * x)) ^ (2 * j) := by
  have e : (((n : ℂ) + 1) * (-2 * π * I * x)) ^ 2 = -4 * ((π * ((n : ℂ) + 1) * x)) ^ 2 := by
    ring_nf; rw [I_sq]; ring
  rw [show (((n : ℂ) + 1) * (-2 * π * I * x)) ^ (2 * j) =
    ((((n : ℂ) + 1) * (-2 * π * I * x)) ^ 2) ^ j from pow_mul _ _ _, e]
  simp only [sb_c, n63_b_coef]
  push_cast
  rw [mul_pow (-4 : ℂ) (((π : ℂ) * ((n : ℂ) + 1) * x) ^ 2) j, ← pow_mul]
  ring

/-! ### Part (1) on the strip `|Im u| ≤ π` -/

set_option maxHeartbeats 1000000 in
-- The strip proof is one long chain of estimates with many local definitions.
/-- **Lemma P343 (1) on the strip**: `‖−Λ(u) − S_K(t, −e^u)‖ ≤ C‖t‖^{2K−1}` for `Re u ≤ −δ`,
`|Im u| ≤ π`, real `X ≥ 2`, with `Λ(u) = fadInt x u (1/2)`. -/
theorem n63_b_strip {K : ℕ} (hK : 1 ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ u : ℂ, u.re ≤ -δ → |u.im| ≤ π →
      ‖-fadInt ((X⁻¹ : ℝ) : ℂ) u (1 / 2) -
          n63_b_S K (-2 * π * I * ((X⁻¹ : ℝ) : ℂ)) (-cexp u)‖ ≤
        C * ‖-2 * π * I * ((X⁻¹ : ℝ) : ℂ)‖ ^ (2 * K - 1) := by
  have hpi := Real.pi_pos
  obtain ⟨k, hk⟩ : ∃ k, 2 * K = k + 1 := ⟨2 * K - 1, by omega⟩
  have hk' : 2 * K - 1 = k := by omega
  rw [hk']
  obtain ⟨A, hA0, hA⟩ := sb_theta_div_sin_pos K
  set q : ℝ := Real.exp (-δ) with hq
  set r : ℝ := Real.exp (-(δ / 2)) with hr
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hr1' : 0 < 1 - r := by linarith
  set D : ℝ := (2 * K)! * (2 / δ) ^ (2 * K) with hD
  set E0 : ℝ := (2 * K)! * (4 / δ) ^ (2 * K) with hE0
  have hD0 : 0 ≤ D := by positivity
  have hE00 : 0 ≤ E0 := by positivity
  set G : ℝ := D / (1 - r) with hG
  have hG0 : 0 ≤ G := by positivity
  set Bs : ℝ := ∑ j ∈ range K, ‖n63_b_coef j‖ * π ^ (2 * j) / (2 * π) with hBs
  have hBs0 : 0 ≤ Bs := sum_nonneg fun j _ ↦ by positivity
  refine ⟨4 / π * E0 + A * π ^ k / 2 * G + Bs * G * E0 + 1, by positivity,
    fun X hX u hre him ↦ ?_⟩
  have hX0 : 0 < X := by linarith
  set x : ℝ := X⁻¹ with hxdef
  have hx0 : 0 < x := inv_pos.2 hX0
  have hx : x ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hX
  have hxX : x * X = 1 := inv_mul_cancel₀ hX0.ne'
  obtain ⟨M, hMx, hM2, hsum, htop⟩ := n50_p343_setup hδ hx0 hx hre him
  set t : ℂ := -2 * π * I * x with ht
  have htn : ‖t‖ = 2 * π * x := by
    rw [ht, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_two, norm_I, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpi, abs_of_pos hx0]
    ring
  have ht0 : t ≠ 0 := by
    intro h0; rw [h0, norm_zero] at htn; nlinarith
  have htpi : ‖t‖ ≤ π := by rw [htn]; nlinarith
  set z : ℂ := -cexp u with hz
  have hzq : ‖z‖ ≤ q := by rw [hz, norm_neg, Complex.norm_exp]; exact Real.exp_le_exp.2 hre
  have hzn : ∀ m : ℕ, ‖z‖ ^ m ≤ q ^ m := fun m ↦ pow_le_pow_left₀ (norm_nonneg _) hzq m
  have hn1 : ∀ n : ℕ, ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    intro n
    rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  -- `(n+1)^{2K}·q^{n+1} ≤ D·r^{n+1}`
  have hL : ∀ n : ℕ, ((n : ℝ) + 1) ^ (2 * K) * q ^ (n + 1) ≤ D * r ^ (n + 1) := by
    intro n
    have := n63_b_pow_mul_exp hδ (2 * K) (n + 1)
    push_cast at this
    exact this
  -- the series `Li_{2−2j}(z) = Σ f j n`
  set f : ℕ → ℕ → ℂ := fun j n ↦ z ^ (n + 1) * ((n : ℂ) + 1) ^ (2 * j) / ((n : ℂ) + 1) ^ 2
    with hf
  have hfb : ∀ j, j ≤ K → ∀ n, ‖f j n‖ ≤ D * r ^ (n + 1) := by
    intro j hj n
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
    simp only [hf]
    rw [norm_div, norm_mul, norm_pow, norm_pow, norm_pow, hn1]
    refine le_trans ?_ (hL n)
    rw [div_le_iff₀ (by positivity)]
    have h2 : ((n : ℝ) + 1) ^ (2 * j) ≤ ((n : ℝ) + 1) ^ (2 * K) :=
      pow_le_pow_right₀ h1 (by omega)
    have h3 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := one_le_pow₀ h1
    have h4 := hzn (n + 1)
    have h5 : 0 ≤ ((n : ℝ) + 1) ^ (2 * j) := by positivity
    calc ‖z‖ ^ (n + 1) * ((n : ℝ) + 1) ^ (2 * j) ≤ q ^ (n + 1) * ((n : ℝ) + 1) ^ (2 * K) :=
          mul_le_mul h4 h2 h5 (pow_nonneg hq0 _)
      _ ≤ ((n : ℝ) + 1) ^ (2 * K) * q ^ (n + 1) * ((n : ℝ) + 1) ^ 2 := by
          have : 0 ≤ ((n : ℝ) + 1) ^ (2 * K) * q ^ (n + 1) := by positivity
          nlinarith
  have hgs : Summable (fun n : ℕ ↦ D * r ^ (n + 1)) := by
    simpa [pow_succ, mul_assoc] using
      ((summable_geometric_of_lt_one hr0 hr1).mul_right r).mul_left D
  have hfs : ∀ j, j ≤ K → Summable (f j) := fun j hj ↦
    Summable.of_norm_bounded hgs (hfb j hj)
  have hsplit : ∀ j, j ≤ K → n63_b_Li j z = ∑ n ∈ range M, f j n + ∑' m, f j (m + M) :=
    fun j hj ↦ ((hfs j hj).sum_add_tsum_nat_add M).symm
  -- `r^{M+1} ≤ e^{−δX/4}`
  have hrM : r ^ (M + 1) ≤ Real.exp (-(δ * X / 4)) := by
    rw [hr, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have h1 : X / 2 < (M : ℝ) + 1 := by
      have : 1 / (2 * x) = X / 2 := by rw [hxdef]; field_simp
      rw [this] at hM2; exact hM2
    push_cast
    nlinarith
  have hEX := n63_b_exp_mul_le hδ hX0 hK
  rw [hk', ← hxdef, ← hE0] at hEX
  -- the tails
  have hT : ∀ j, j ≤ K → ‖∑' m, f j (m + M)‖ ≤ G * Real.exp (-(δ * X / 4)) := by
    intro j hj
    have hgs2 := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (D * r ^ (M + 1))
    have h1 : ‖∑' m, f j (m + M)‖ ≤ D * r ^ (M + 1) * (1 - r)⁻¹ :=
      tsum_of_norm_bounded hgs2 fun m ↦ (hfb j hj (m + M)).trans_eq (by ring)
    refine h1.trans ?_
    rw [hG, div_eq_mul_inv]
    calc D * r ^ (M + 1) * (1 - r)⁻¹ = D * (1 - r)⁻¹ * r ^ (M + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrM (by positivity)
  -- the residues
  set R : ℕ → ℝ := fun n ↦ π * ((n + 1 : ℕ) : ℝ) * x / Real.sin (π * ((n + 1 : ℕ) : ℝ) * x) -
    ∑ j ∈ range K, sb_c j * (π * ((n + 1 : ℕ) : ℝ) * x) ^ (2 * j) with hR
  have hF : ∀ n, -fadRes x u (n + 1) = ∑ j ∈ range K, n63_b_coef j * t ^ (2 * j) / t * f j n +
      z ^ (n + 1) / (((n : ℂ) + 1) ^ 2 * t) * (R n : ℂ) := by
    intro n
    rw [n63_b_res hx0 u n]
    have e : ((π * ((n + 1 : ℕ) : ℝ) * x / Real.sin (π * ((n + 1 : ℕ) : ℝ) * x) : ℝ) : ℂ) =
        ∑ j ∈ range K, n63_b_coef j * (((n : ℂ) + 1) * t) ^ (2 * j) + (R n : ℂ) := by
      simp only [hR]
      push_cast
      rw [← sum_congr rfl fun j _ ↦ n63_b_coef_eq x n j]
      push_cast
      ring
    rw [e, mul_add, mul_sum]
    congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [hf]
    have hn0 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [mul_pow, ht, hz]
    field_simp
  have key : -fadInt x u (1 / 2) - n63_b_S K t z = -fadInt x u ((M : ℝ) + 1 / 2) +
      ∑ n ∈ range M, z ^ (n + 1) / (((n : ℂ) + 1) ^ 2 * t) * (R n : ℂ) -
      ∑ j ∈ range K, n63_b_coef j * t ^ (2 * j) / t * ∑' m, f j (m + M) := by
    have h1 : -∑ n ∈ range M, fadRes x u (n + 1) =
        ∑ j ∈ range K, n63_b_coef j * t ^ (2 * j) / t * ∑ n ∈ range M, f j n +
          ∑ n ∈ range M, z ^ (n + 1) / (((n : ℂ) + 1) ^ 2 * t) * (R n : ℂ) := by
      rw [← sum_neg_distrib, sum_congr rfl fun n _ ↦ hF n, sum_add_distrib, sum_comm]
      congr 1
      exact sum_congr rfl fun j _ ↦ (mul_sum _ _ _).symm
    have h2 : n63_b_S K t z =
        ∑ j ∈ range K, n63_b_coef j * t ^ (2 * j) / t * ∑ n ∈ range M, f j n +
          ∑ j ∈ range K, n63_b_coef j * t ^ (2 * j) / t * ∑' m, f j (m + M) := by
      rw [n63_b_S, ← sum_add_distrib]
      refine sum_congr rfl fun j hj ↦ ?_
      rw [hsplit j (by have := mem_range.1 hj; omega)]
      ring
    rw [hsum, h2]
    linear_combination h1
  rw [key]
  -- the three bounds
  have hb1 : ‖fadInt x u ((M : ℝ) + 1 / 2)‖ ≤ 4 / π * E0 * x ^ k := by
    refine htop.trans ?_
    have e : Real.exp (-(δ / (4 * x))) * (4 / (π * x)) =
        4 / π * (Real.exp (-(δ * X / 4)) * X) := by
      rw [hxdef]; field_simp
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_left hEX (by positivity)
  have hb2 : ‖∑ n ∈ range M, z ^ (n + 1) / (((n : ℂ) + 1) ^ 2 * t) * (R n : ℂ)‖ ≤
      A * π ^ k / 2 * G * x ^ k := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ n ∈ range M, ‖z ^ (n + 1) / (((n : ℂ) + 1) ^ 2 * t) * (R n : ℂ)‖ ≤
        A * π ^ k / 2 * x ^ k * (D * r ^ (n + 1)) := by
      intro n hn
      have hnM : ((n + 1 : ℕ) : ℝ) ≤ M := by
        have := mem_range.1 hn; exact_mod_cast this
      have hθ0 : 0 < π * ((n + 1 : ℕ) : ℝ) * x := by positivity
      have hθ1 : π * ((n + 1 : ℕ) : ℝ) * x ≤ π / 2 := by
        have h' : ((n + 1 : ℕ) : ℝ) * x ≤ 1 / 2 :=
          le_trans (mul_le_mul_of_nonneg_right hnM hx0.le) hMx
        calc π * ((n + 1 : ℕ) : ℝ) * x = π * (((n + 1 : ℕ) : ℝ) * x) := by ring
          _ ≤ π * (1 / 2) := mul_le_mul_of_nonneg_left h' hpi.le
          _ = π / 2 := by ring
      have hRn : |R n| ≤ A * (π * ((n + 1 : ℕ) : ℝ) * x) ^ (2 * K) := hA _ hθ0 hθ1
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
      rw [norm_mul, norm_div, norm_mul, norm_pow, norm_pow, hn1, htn, Complex.norm_real,
        Real.norm_eq_abs]
      have hθ : (π * ((n + 1 : ℕ) : ℝ) * x) ^ (2 * K) =
          π ^ k * x ^ k * (π * x) * ((n : ℝ) + 1) ^ (2 * K) := by
        push_cast; rw [mul_pow, mul_pow, hk, pow_succ, pow_succ]; ring
      rw [hθ] at hRn
      have h3 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := one_le_pow₀ h1
      calc ‖z‖ ^ (n + 1) / (((n : ℝ) + 1) ^ 2 * (2 * π * x)) * |R n|
          ≤ q ^ (n + 1) / (1 * (2 * π * x)) *
              (A * (π ^ k * x ^ k * (π * x) * ((n : ℝ) + 1) ^ (2 * K))) := by
            gcongr
        _ = A * π ^ k / 2 * x ^ k * (((n : ℝ) + 1) ^ (2 * K) * q ^ (n + 1)) := by
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (hL n) (by positivity)
    refine (sum_le_sum hterm).trans ?_
    rw [← mul_sum]
    have hgeo : ∑ n ∈ range M, D * r ^ (n + 1) ≤ G := by
      rw [← mul_sum, hG, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (n50_p343_geom_le hr0 hr1 M) hD0
    calc A * π ^ k / 2 * x ^ k * ∑ n ∈ range M, D * r ^ (n + 1) ≤ A * π ^ k / 2 * x ^ k * G :=
          mul_le_mul_of_nonneg_left hgeo (by positivity)
      _ = _ := by ring
  have hb3 : ‖∑ j ∈ range K, n63_b_coef j * t ^ (2 * j) / t * ∑' m, f j (m + M)‖ ≤
      Bs * G * E0 * x ^ k := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ j ∈ range K, ‖n63_b_coef j * t ^ (2 * j) / t * ∑' m, f j (m + M)‖ ≤
        ‖n63_b_coef j‖ * π ^ (2 * j) / (2 * π) * (G * (Real.exp (-(δ * X / 4)) * X)) := by
      intro j hj
      have hjK : j ≤ K := by have := mem_range.1 hj; omega
      rw [norm_mul, norm_div, norm_mul, norm_pow]
      have h1 := hT j hjK
      have h2 : ‖t‖ ^ (2 * j) ≤ π ^ (2 * j) := pow_le_pow_left₀ (norm_nonneg _) htpi _
      have h3 : 1 / ‖t‖ = X / (2 * π) := by rw [htn, hxdef]; field_simp
      calc ‖n63_b_coef j‖ * ‖t‖ ^ (2 * j) / ‖t‖ * ‖∑' m, f j (m + M)‖
          = ‖n63_b_coef j‖ * ‖t‖ ^ (2 * j) * (1 / ‖t‖) * ‖∑' m, f j (m + M)‖ := by ring
        _ ≤ ‖n63_b_coef j‖ * π ^ (2 * j) * (X / (2 * π)) * (G * Real.exp (-(δ * X / 4))) := by
            rw [h3]; gcongr
        _ = _ := by ring
    refine (sum_le_sum hterm).trans ?_
    rw [← sum_mul, ← hBs]
    have : G * (Real.exp (-(δ * X / 4)) * X) ≤ G * (E0 * x ^ k) :=
      mul_le_mul_of_nonneg_left hEX hG0
    calc Bs * (G * (Real.exp (-(δ * X / 4)) * X)) ≤ Bs * (G * (E0 * x ^ k)) :=
          mul_le_mul_of_nonneg_left this hBs0
      _ = _ := by ring
  have hxk : x ^ k ≤ ‖t‖ ^ k := by
    rw [htn]
    exact pow_le_pow_left₀ hx0.le
      (le_mul_of_one_le_left hx0.le (by linarith [Real.pi_gt_three])) k
  have htk : 0 ≤ ‖t‖ ^ k := by positivity
  calc ‖-fadInt x u ((M : ℝ) + 1 / 2) +
        ∑ n ∈ range M, z ^ (n + 1) / (((n : ℂ) + 1) ^ 2 * t) * (R n : ℂ) -
        ∑ j ∈ range K, n63_b_coef j * t ^ (2 * j) / t * ∑' m, f j (m + M)‖
      ≤ ‖fadInt x u ((M : ℝ) + 1 / 2)‖ +
        ‖∑ n ∈ range M, z ^ (n + 1) / (((n : ℂ) + 1) ^ 2 * t) * (R n : ℂ)‖ +
        ‖∑ j ∈ range K, n63_b_coef j * t ^ (2 * j) / t * ∑' m, f j (m + M)‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact (norm_add_le _ _).trans (by rw [norm_neg])
    _ ≤ 4 / π * E0 * x ^ k + A * π ^ k / 2 * G * x ^ k + Bs * G * E0 * x ^ k := by
        gcongr
    _ ≤ (4 / π * E0 + A * π ^ k / 2 * G + Bs * G * E0 + 1) * ‖t‖ ^ k := by
        have : 0 ≤ 4 / π * E0 + A * π ^ k / 2 * G + Bs * G * E0 := by positivity
        nlinarith

/-! ### Part (1) on the whole range `|Im u| ≤ 3π` -/

/-- **v252 Lemma P343 (1)** for every `K ≥ 1`: for every `δ > 0` there is `C_{K,δ} > 0` such that
for every real `X ≥ 2`, `x = 1/X`, `t = −2πix`, `b = √x`, and every `u` with `Re u ≤ −δ`,
`|Im u| ≤ 3π`: `Ψ(u/(2πb)) = exp(Σ_{j<K} B_{2j}(½)/(2j)!·t^{2j−1}·Li_{2−2j}(−e^u) + E_K)` with
`|E_K| ≤ C_{K,δ}|t|^{2K−1}`; i.e. `−Λ(u) = Σ_{j<K} B_{2j}(½)/(2j)!·t^{2j−1}Li_{2−2j}(−e^u) + E_K`.

Scope: `Ψ = n29_Psi x (1/2)` (Faddeev's integral on the strip, continued by the functional
equation); the text's `−Λ(u) = S + E` is the statement `Ψ = e^{S + E}` (on the strip see
`n63_b_strip` for `Λ = fadInt x u (1/2)` itself). `X ≥ 2` is real (the text: an integer).
`S = n63_b_S K t (−e^u)`, `B_n(½)` from Mathlib's `Polynomial.bernoulli`, `Li_{2−2j} = n63_b_Li j`
(`n63_b_S_one`, `n63_b_S_two`: the main terms of `N53.n53_p343_one` for `K = 1, 2`).
[formalises: v252 Lemma P343 (1)] -/
theorem n63_b_p343_one {K : ℕ} (hK : 1 ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ u : ℂ, u.re ≤ -δ → |u.im| ≤ 3 * π →
      ∃ E : ℂ, ‖E‖ ≤ C * ‖-2 * π * I * ((X⁻¹ : ℝ) : ℂ)‖ ^ (2 * K - 1) ∧
        n29_Psi ((X⁻¹ : ℝ) : ℂ) (1 / 2) (u / (2 * π * z9_b ((X⁻¹ : ℝ) : ℂ))) =
          cexp (n63_b_S K (-2 * π * I * ((X⁻¹ : ℝ) : ℂ)) (-cexp u) + E) := by
  have hpi := Real.pi_pos
  obtain ⟨C, hC, hCb⟩ := n63_b_strip hK hδ
  set r := Real.exp (-(2 * δ)) with hr
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set B := 2 * (1 + (1 - r)⁻¹) with hB
  have hB0 : 0 ≤ B := by
    have : 0 < 1 - r := by linarith
    positivity
  set m := 2 * K - 1 with hm
  have hf : (0 : ℝ) < (m + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  refine ⟨C + B * ((m + 1).factorial / δ ^ (m + 1)) * π ^ (m + 1), by positivity,
    fun X hX u hre him ↦ ?_⟩
  have hX0 : 0 < X := by linarith
  have hx0 : 0 < X⁻¹ := inv_pos.2 hX0
  set x : ℝ := X⁻¹ with hxdef
  set t : ℂ := -2 * π * I * ((x : ℝ) : ℂ) with ht
  have htn : ‖t‖ = 2 * π / X := n53_p343_norm_t hX0
  set N := n29_N u with hNdef
  set u' := u - 2 * π * I * N with hu'
  have hre' : u'.re ≤ -δ := by simp [u', hre]
  have him' : |u'.im| ≤ π := n53_p343_im_shift u
  have h1 := hCb X hX u' hre' him'
  have hexp : cexp u' = cexp u := n53_p343_exp_shift u N
  rw [hexp] at h1
  have hux : u.re / x = u.re * X := by rw [hxdef, div_inv_eq_mul]
  have hu_le : Real.exp (u.re / x) ≤ Real.exp (-(δ * X)) := by
    rw [hux]; exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_right hre hX0.le])
  have hur : Real.exp (u.re / x) ≤ r := by
    refine hu_le.trans (Real.exp_le_exp.2 ?_); nlinarith [mul_le_mul_of_nonneg_left hX hδ.le]
  obtain ⟨L, hL, hP⟩ := n53_p343_P_exp hr1 hur (n53_p343_N_le him)
  -- `e^{−δX} ≤ (m+1)!/(δX)^{m+1}`
  have hexpb : Real.exp (-(δ * X)) ≤ (m + 1).factorial / δ ^ (m + 1) * (1 / X ^ (m + 1)) := by
    have h := Real.pow_div_factorial_le_exp (δ * X) (by positivity) (m + 1)
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    calc ((m + 1).factorial / δ ^ (m + 1) * (1 / X ^ (m + 1)))⁻¹ =
        (δ * X) ^ (m + 1) / (m + 1).factorial := by rw [mul_pow]; field_simp
      _ ≤ _ := h
  have hLb : ‖L‖ ≤ B * ((m + 1).factorial / δ ^ (m + 1)) * (1 / X ^ (m + 1)) := by
    calc ‖L‖ ≤ 2 * ((1 + (1 - r)⁻¹) * Real.exp (u.re / x)) := hL
      _ = B * Real.exp (u.re / x) := by ring
      _ ≤ B * ((m + 1).factorial / δ ^ (m + 1) * (1 / X ^ (m + 1))) :=
          mul_le_mul_of_nonneg_left (hu_le.trans hexpb) hB0
      _ = _ := by ring
  have hXm : 1 / X ^ (m + 1) ≤ π ^ (m + 1) * ‖t‖ ^ m := by
    rw [htn, div_pow, pow_succ X]
    have hXm0 : 0 < X ^ m := by positivity
    rw [div_le_iff₀ (by positivity)]
    have : π ^ (m + 1) * ((2 * π) ^ m / X ^ m) * (X ^ m * X) = π ^ (m + 1) * (2 * π) ^ m * X := by
      field_simp
    rw [this]
    have h1 : (1 : ℝ) ≤ π ^ (m + 1) := one_le_pow₀ (by linarith [Real.pi_gt_three])
    have h2 : (1 : ℝ) ≤ (2 * π) ^ m := one_le_pow₀ (by linarith [Real.pi_gt_three])
    have h3 : (1 : ℝ) ≤ X := by linarith
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have hK0 : 0 ≤ B * ((m + 1).factorial / δ ^ (m + 1)) := by positivity
  have hPsi := n53_p343_Psi_eq hx0 u
  refine ⟨(-fadInt x u' (1 / 2) - n63_b_S K t (-cexp u)) + L, ?_, ?_⟩
  · calc _ ≤ ‖-fadInt x u' (1 / 2) - n63_b_S K t (-cexp u)‖ + ‖L‖ := norm_add_le _ _
      _ ≤ C * ‖t‖ ^ m + B * ((m + 1).factorial / δ ^ (m + 1)) * (π ^ (m + 1) * ‖t‖ ^ m) := by
          refine add_le_add h1 (hLb.trans ?_)
          exact mul_le_mul_of_nonneg_left hXm hK0
      _ = _ := by ring
  · rw [hPsi, hP, ← Complex.exp_add]
    congr 1
    ring

/-! ### Part (2): inversion -/

/-- The inversion step of `N53.n53_p343_two`: if `Ψ(−w/(2πb)) = e^S` then
`Ψ(w/(2πb)) = exp(t/24 − π²/(6t) − w²/(2t) − S)` (real `X ≥ 2`, `Re w ≠ 0`). -/
lemma n63_b_inv {X : ℝ} (hX : 2 ≤ X) {w : ℂ} (hw : w.re ≠ 0) {S : ℂ}
    (h : n29_Psi ((X⁻¹ : ℝ) : ℂ) (1 / 2) (-w / (2 * π * z9_b ((X⁻¹ : ℝ) : ℂ))) = cexp S) :
    n29_Psi ((X⁻¹ : ℝ) : ℂ) (1 / 2) (w / (2 * π * z9_b ((X⁻¹ : ℝ) : ℂ))) =
      cexp (-2 * π * I * ((X⁻¹ : ℝ) : ℂ) / 24 - π ^ 2 / (6 * (-2 * π * I * ((X⁻¹ : ℝ) : ℂ)))
        - w ^ 2 / (2 * (-2 * π * I * ((X⁻¹ : ℝ) : ℂ))) - S) := by
  have hX0 : 0 < X := by linarith
  have hx0 : 0 < X⁻¹ := inv_pos.2 hX0
  set x : ℝ := X⁻¹ with hxdef
  set y := w / (2 * π * z9_b (x : ℂ)) with hy
  have hyn : -w / (2 * π * z9_b (x : ℂ)) = -y := by rw [hy, neg_div]
  rw [hyn] at h
  have hb := n29_b_real hx0
  have hyre : y.re ≠ 0 := by
    rw [hy, hb]
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
    rw [show (2 * (π : ℂ) * (Real.sqrt x : ℂ)) = ((2 * π * Real.sqrt x : ℝ) : ℂ) by
      push_cast; ring, Complex.div_ofReal_re]
    have : 0 < 2 * π * Real.sqrt x := by positivity
    exact div_ne_zero hw this.ne'
  have hg : n29_good x y := n46_good hx0 (Or.inl hyre)
  have hg' : n29_good x (-y) := n46_good hx0 (Or.inl (by simpa using hyre))
  have hslit : ((x : ℝ) : ℂ) ∈ slitPlane := by
    rw [mem_slitPlane_iff]; left; simpa using hx0
  have hinv := n39_inversion hslit hg hg'
  have hc : n29_c (x : ℂ) = 1 / 2 := by
    rw [n29_c]
    have : (((x : ℝ) : ℂ)⁻¹).re = X := by
      rw [← Complex.ofReal_inv, Complex.ofReal_re, hxdef, inv_inv]
    rw [this, min_eq_left (by linarith)]
  have he : ∀ z, n34_e_iPhi (x : ℂ) z = n29_Psi (x : ℂ) (1 / 2) z := by
    intro z; simp [n34_e_iPhi, hc]
  rw [he, he, n39_K0] at hinv
  have hne : n29_Psi (x : ℂ) (1 / 2) (-y) * (cexp (π * I * ((x : ℂ) + (x : ℂ)⁻¹) / 12) *
      cexp (π * I * y ^ 2)) ≠ 0 := by
    intro h0; rw [mul_assoc, h0, mul_zero] at hinv; exact one_ne_zero hinv.symm
  have hPsi : n29_Psi (x : ℂ) (1 / 2) y = (n29_Psi (x : ℂ) (1 / 2) (-y) *
      (cexp (π * I * ((x : ℂ) + (x : ℂ)⁻¹) / 12) * cexp (π * I * y ^ 2)))⁻¹ := by
    exact eq_inv_of_mul_eq_one_left (by rw [← mul_assoc]; exact hinv)
  have hc2 := n53_p343_inv_const hx0 w
  rw [hPsi, h, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_neg]
  congr 1
  rw [← hy] at hc2
  linear_combination hc2

/-- **v252 Lemma P343 (2)** for every `K ≥ 1`: for every `δ > 0` there is `C_{K,δ} > 0` such that
for every real `X ≥ 2`, `x = 1/X`, `t = −2πix`, `b = √x`, and every `w` with `Re w ≥ δ`,
`|Im w| ≤ 3π`: `Ψ(w/(2πb)) = exp(t/24 − π²/(6t) − w²/(2t) −
Σ_{j<K} B_{2j}(½)/(2j)!·t^{2j−1}Li_{2−2j}(−e^{−w}) − E_K)`, `|E_K| ≤ C_{K,δ}|t|^{2K−1}`
(the `E_K(−w; x)` of (1)).

Scope: as for `n63_b_p343_one` (`−Λ(w) = S` read as `Ψ(w/(2πb)) = e^S`, real `X ≥ 2`); the
inversion relation with the value of `Φ_b(0)²` is `N39.n39_inversion`.
[formalises: v252 Lemma P343 (2)] -/
theorem n63_b_p343_two {K : ℕ} (hK : 1 ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ w : ℂ, δ ≤ w.re → |w.im| ≤ 3 * π →
      ∃ E : ℂ, ‖E‖ ≤ C * ‖-2 * π * I * ((X⁻¹ : ℝ) : ℂ)‖ ^ (2 * K - 1) ∧
        n29_Psi ((X⁻¹ : ℝ) : ℂ) (1 / 2) (w / (2 * π * z9_b ((X⁻¹ : ℝ) : ℂ))) =
          cexp (-2 * π * I * ((X⁻¹ : ℝ) : ℂ) / 24 - π ^ 2 / (6 * (-2 * π * I * ((X⁻¹ : ℝ) : ℂ)))
            - w ^ 2 / (2 * (-2 * π * I * ((X⁻¹ : ℝ) : ℂ))) -
            n63_b_S K (-2 * π * I * ((X⁻¹ : ℝ) : ℂ)) (-cexp (-w)) - E) := by
  obtain ⟨C, hC, hCb⟩ := n63_b_p343_one hK hδ
  refine ⟨C, hC, fun X hX w hre him ↦ ?_⟩
  have hre' : (-w).re ≤ -δ := by simp; linarith
  have him' : |(-w).im| ≤ 3 * π := by rwa [neg_im, abs_neg]
  obtain ⟨E, hE, h1⟩ := hCb X hX (-w) hre' him'
  refine ⟨E, hE, ?_⟩
  rw [n63_b_inv hX (by linarith) h1]
  congr 1
  ring

/-- **v252 Lemma P343** for every `K ≥ 1` and `δ > 0`, both parts with one constant `C_{K,δ}`:
(1) `n63_b_p343_one` on `Re u ≤ −δ`, `|Im u| ≤ 3π`; (2) `n63_b_p343_two` on `Re w ≥ δ`,
`|Im w| ≤ 3π`.

Scope: as for `n63_b_p343_one`, `n63_b_p343_two` (`Ψ = n29_Psi x (1/2)` for `e^{−Λ}`, real
`X ≥ 2`, the main term `n63_b_S K t z` with Mathlib's Bernoulli polynomials).
[formalises: v252 Lemma P343] -/
theorem n63_b_p343 {K : ℕ} (hK : 1 ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      (∀ u : ℂ, u.re ≤ -δ → |u.im| ≤ 3 * π →
        ∃ E : ℂ, ‖E‖ ≤ C * ‖-2 * π * I * ((X⁻¹ : ℝ) : ℂ)‖ ^ (2 * K - 1) ∧
          n29_Psi ((X⁻¹ : ℝ) : ℂ) (1 / 2) (u / (2 * π * z9_b ((X⁻¹ : ℝ) : ℂ))) =
            cexp (n63_b_S K (-2 * π * I * ((X⁻¹ : ℝ) : ℂ)) (-cexp u) + E)) ∧
      (∀ w : ℂ, δ ≤ w.re → |w.im| ≤ 3 * π →
        ∃ E : ℂ, ‖E‖ ≤ C * ‖-2 * π * I * ((X⁻¹ : ℝ) : ℂ)‖ ^ (2 * K - 1) ∧
          n29_Psi ((X⁻¹ : ℝ) : ℂ) (1 / 2) (w / (2 * π * z9_b ((X⁻¹ : ℝ) : ℂ))) =
            cexp (-2 * π * I * ((X⁻¹ : ℝ) : ℂ) / 24 -
              π ^ 2 / (6 * (-2 * π * I * ((X⁻¹ : ℝ) : ℂ))) -
              w ^ 2 / (2 * (-2 * π * I * ((X⁻¹ : ℝ) : ℂ))) -
              n63_b_S K (-2 * π * I * ((X⁻¹ : ℝ) : ℂ)) (-cexp (-w)) - E)) := by
  obtain ⟨C, hC, hCb⟩ := n63_b_p343_one hK hδ
  refine ⟨C, hC, fun X hX ↦ ⟨fun u hu him ↦ hCb X hX u hu him, fun w hre him ↦ ?_⟩⟩
  have hre' : (-w).re ≤ -δ := by simp; linarith
  have him' : |(-w).im| ≤ 3 * π := by rwa [neg_im, abs_neg]
  obtain ⟨E, hE, h1⟩ := hCb X hX (-w) hre' him'
  refine ⟨E, hE, ?_⟩
  rw [n63_b_inv hX (by linarith) h1]
  congr 1
  ring

end MockTheta.N63
