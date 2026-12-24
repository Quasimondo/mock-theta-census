module

public import MockTheta.N74LT121b
import Mathlib.Tactic

/-!
# v110 Theorem 121: the integral of `F·G_k` over `Γ(δ₁, δ₂)`

Notation of v110 and of `MockTheta.N74LP91`, `MockTheta.N74LT121b`.

* `n74_l_IGamma x u k δ₁ δ₂ = ∫_{Γ(δ₁,δ₂)} F(y)·G_k(y) dy` (as `z9_IGamma` with the integrand
  `F·G_k`).
* `n74_l_Lw x Y = Σ_m Q^{m²/4}Y^m u_{−m}/(Q)_m`, so that `𝔈 = Λ[E(Yx)]`, `𝔒 = Λ[O(Yx)]` are its
  even and odd parts (`n74_l_E`, `n74_l_O`).
* `n74_l_R x u = ℛ(u) = −ib·e^{−πic_b²/2 + 2πiuc_b}·((Q)∞/(Q̃)∞)·[𝔈Ẽ + 𝔈Õ + 𝔒Ẽ − 𝔒Õ]`.
* `n74_l_C x u k = 𝒞_k(u) = 2πi·Σ_{p ∈ c_b + ω_k + Λ₊} F(p)·Res_p G_k`.
* `n74_l_theorem121`: Theorem 121.
-/

@[expose] public section

open Complex Set Filter Topology Metric MeasureTheory QSeries.Analytic

noncomputable section

namespace MockTheta.N74

open MockTheta.V118C MockTheta.Z7 MockTheta.Z9 MockTheta.N22
open scoped Real

variable {x : ℂ}

/-! ### Definitions -/

/-- `∫_{Γ(δ₁,δ₂)} F(y)G_k(y) dy`: in along `y₀ + ibℝ₊`, out along `y₀ + (i/b)ℝ₊`. -/
def n74_l_IGamma (x u : ℂ) (k : ℕ) (δ₁ δ₂ : ℝ) : ℂ :=
  (∫ σ in Ioi (0 : ℝ), n74_l_FG x u k (z9_y0 x δ₁ δ₂ + σ * z9_e1 x) * z9_e1 x) -
    ∫ τ in Ioi (0 : ℝ), n74_l_FG x u k (z9_y0 x δ₁ δ₂ + τ * z9_e2 x) * z9_e2 x

/-- The terms `Q^{m²/4}Y^m u_{−m}/(Q)_m` of `Λ[ω(Yx)]`. -/
def n74_l_Lterm (x Y : ℂ) (m : ℕ) : ℂ :=
  z7_r x ^ (m ^ 2) * Y ^ m * n74_l_u (z7_r x) (-(m : ℤ)) / qPochhammer (z7_r x ^ 4) (z7_r x ^ 4) m

/-- `Λ[ω(Yx)] = Σ_{m≥0} Q^{m²/4}Y^m u_{−m}/(Q)_m`. -/
def n74_l_Lw (x Y : ℂ) : ℂ := ∑' m : ℕ, n74_l_Lterm x Y m

/-- `𝔈 = Λ[E(Yx)]`, the sum over even `m`. -/
def n74_l_E (x Y : ℂ) : ℂ := (n74_l_Lw x Y + n74_l_Lw x (-Y)) / 2

/-- `𝔒 = Λ[O(Yx)]`, the sum over odd `m`. -/
def n74_l_O (x Y : ℂ) : ℂ := (n74_l_Lw x Y - n74_l_Lw x (-Y)) / 2

/-- `ℛ(u)`: the right side of Theorem 120 with the rule applied to its first factor. -/
def n74_l_R (x u : ℂ) : ℂ :=
  -I * Complex.sqrt x * cexp (-(π * I * z7_cb x ^ 2 / 2) + 2 * π * I * u * z7_cb x) *
    (z7_Pq x / z7_Pq (-1 / x)) *
    (n74_l_E x (z7_Y x u) * cE (crt x) (z7_Yt x u) +
      n74_l_E x (z7_Y x u) * cO (crt x) (z7_Yt x u) +
      n74_l_O x (z7_Y x u) * cE (crt x) (z7_Yt x u) -
      n74_l_O x (z7_Y x u) * cO (crt x) (z7_Yt x u))

/-- `𝒞_k(u) = 2πi·Σ_{m,n≥0} F(p)·Res_p G_k`, `p = c_b + ω_k + i(mb + n/b)`. -/
def n74_l_C (x u : ℂ) (k : ℕ) : ℂ := ∑' p : ℕ × ℕ, n74_l_cterm x u k p.1 p.2

/-! ### The series -/

lemma n74_l_summable_Lterm (hx : 0 < x.im) (Y : ℂ) :
    Summable fun m ↦ ‖n74_l_Lterm x Y m‖ := by
  obtain ⟨C, hC, hu⟩ := n74_l_u_bound hx
  have hr0 : z7_r x ≠ 0 := exp_ne_zero _
  have hr := z9_norm_r_lt_one hx
  have hs := summable_norm_iff.2 (hasSum_cωq hr0 hr (3 * Y)).summable
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) (hs.mul_left C)
  rw [n74_l_Lterm, norm_div, norm_mul, norm_mul, norm_div, norm_mul, mul_pow, norm_mul,
    norm_pow (3 : ℂ), show ‖(3 : ℂ)‖ = 3 by norm_num]
  have h0 : 0 ≤ ‖z7_r x ^ m ^ 2‖ * ‖Y ^ m‖ / ‖qPochhammer (z7_r x ^ 4) (z7_r x ^ 4) m‖ := by
    positivity
  calc ‖z7_r x ^ m ^ 2‖ * ‖Y ^ m‖ * ‖n74_l_u (z7_r x) (-(m : ℤ))‖ /
        ‖qPochhammer (z7_r x ^ 4) (z7_r x ^ 4) m‖
      = ‖z7_r x ^ m ^ 2‖ * ‖Y ^ m‖ / ‖qPochhammer (z7_r x ^ 4) (z7_r x ^ 4) m‖ *
        ‖n74_l_u (z7_r x) (-(m : ℤ))‖ := by ring
    _ ≤ ‖z7_r x ^ m ^ 2‖ * ‖Y ^ m‖ / ‖qPochhammer (z7_r x ^ 4) (z7_r x ^ 4) m‖ *
        (C * 3 ^ m) := mul_le_mul_of_nonneg_left (hu m) h0
    _ = C * (‖z7_r x ^ m ^ 2‖ * (3 ^ m * ‖Y ^ m‖) /
        ‖qPochhammer (z7_r x ^ 4) (z7_r x ^ 4) m‖) := by ring

lemma n74_l_hasSum_Lw (hx : 0 < x.im) (Y : ℂ) : HasSum (n74_l_Lterm x Y) (n74_l_Lw x Y) :=
  (n74_l_summable_Lterm hx Y).of_norm.hasSum

/-- The square partial sums of the residue terms at the poles of `F` tend to `ℛ(u)`. -/
lemma n74_l_tendsto_R (hx : 0 < x.im) (u : ℂ) :
    Tendsto (fun K : ℕ ↦ ∑ m ∈ Finset.range (K + 1), ∑ n ∈ Finset.range (K + 1),
      z9_term x u m n * n74_l_u (z7_r x) (-(m : ℤ))) atTop (𝓝 (n74_l_R x u)) := by
  have ht0 : crt x ≠ 0 := crt_ne_zero x
  have ht := norm_crt_lt_one hx
  set c : ℕ → ℂ := fun n ↦ crt x ^ (n ^ 2) * z7_Yt x u ^ n / qPochhammer (crt x ^ 4)
    (crt x ^ 4) n
  have ha := n74_l_hasSum_Lw hx (z7_Y x u)
  have ha' : HasSum (fun m ↦ (-1) ^ m * n74_l_Lterm x (z7_Y x u) m)
      (n74_l_Lw x (-z7_Y x u)) := by
    convert n74_l_hasSum_Lw hx (-z7_Y x u) using 1
    ext m; simp only [n74_l_Lterm]; rw [neg_pow]; ring
  have hc := hasSum_cωq ht0 ht (z7_Yt x u)
  have hc' : HasSum (fun n ↦ (-1) ^ n * c n) (cωq (crt x) (-z7_Yt x u)) := by
    convert hasSum_cωq ht0 ht (-z7_Yt x u) using 1
    ext n; simp only [c]; rw [neg_pow]; ring
  have h := (z9_tendsto_double ha ha' hc hc').const_mul
    (-I * z9_b x * cexp (-(π * I * z7_cb x ^ 2 / 2) + 2 * π * I * u * z7_cb x) *
      (z7_Pq x / z7_Pq (-1 / x)))
  convert h using 1
  · ext K
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [z9_term, n74_l_Lterm, c]
    ring
  · rw [n74_l_R, z9_b]
    simp only [n74_l_E, n74_l_O, cE, cO]
    ring_nf

/-- `exp(−a(m + c)²) ≤ exp(−a)^m` for `m ∈ ℕ`, `a, c ≥ 0`. -/
lemma n74_l_exp_le_geom {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (m : ℕ) :
    Real.exp (-(a * ((m : ℝ) + c) ^ 2)) ≤ Real.exp (-a) ^ m := by
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  have h1 : (m : ℝ) ≤ ((m : ℝ) + c) ^ 2 := by
    have hm : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos m with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ m := by exact_mod_cast h
        nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  nlinarith

lemma n74_l_summable_exp {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    Summable fun m : ℕ ↦ Real.exp (-(a * ((m : ℝ) + c) ^ 2)) :=
  Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (n74_l_exp_le_geom ha.le hc)
    (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith)))

/-- The residue terms at the points of `P_k` in the cone are absolutely summable. -/
lemma n74_l_summable_cterm (hx : 0 < x.im) (u : ℂ) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    Summable fun p : ℕ × ℕ ↦ ‖n74_l_cterm x u k p.1 p.2‖ := by
  obtain ⟨δ, hδ0, hδ1, hL1, hL2⟩ := z9_line_lower hx (δ₁ := 1 / 2) (δ₂ := 1 / 2)
    (by norm_num) le_rfl (by norm_num) le_rfl
  obtain ⟨CF, hCF, hFb⟩ := z9_norm_F_le_gauss hx u hδ0 hδ1
  obtain ⟨CR, hCR, hR⟩ := n74_l_res_G hx hk
  set A := π / 4 * x.im with hA_def
  set B := z9_lam x / 8 with hB_def
  have hA : 0 < A := by have := Real.pi_pos; positivity
  have hB : 0 < B := by have := z9_lam_pos hx; positivity
  have hal := n74_l_al_lt k
  have hbe := n74_l_be_lt k
  set KA := Real.exp (Real.log 3 / 2 + Real.log 3 ^ 2 / (2 * A))
  have hF : ∀ m n : ℕ, ‖z9_F x u (n74_l_pk x k m n)‖ ≤
      CF * Real.exp (-(A * ((m : ℝ) + (1 / 2 + n74_l_al k)) ^ 2) -
        B * ((n : ℝ) + (1 / 2 + n74_l_be k)) ^ 2) := by
    intro m n
    have e : ∀ m n : ℕ, n74_l_pk x k m n =
        z9_pt x ((m : ℝ) + (1 / 2 + n74_l_al k)) ((n : ℝ) + (1 / 2 + n74_l_be k)) := by
      intro m n; rw [n74_l_pk]; congr 1 <;> ring
    rw [e]
    refine hFb _ _ (by linarith [Nat.cast_nonneg (α := ℝ) m])
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) ?_
    rcases hk with rfl | rfl | rfl
    · have := hL1 (m + 1) ((n : ℝ) + 1)
      convert this using 4 <;> norm_num [n74_l_al, n74_l_be] <;> ring
    · have := hL1 (m + 1) ((n : ℝ) + 1 / 2)
      convert this using 4 <;> norm_num [n74_l_al, n74_l_be] <;> ring
    · have := hL2 (n + 1) ((m : ℝ) + 1 / 2)
      convert this using 4 <;> norm_num [n74_l_al, n74_l_be] <;> ring
  have hbound : ∀ p : ℕ × ℕ, ‖n74_l_cterm x u k p.1 p.2‖ ≤
      2 * π * CF * CR * KA * (Real.exp (-(A / 2 * ((p.1 : ℝ) + (1 / 2 + n74_l_al k)) ^ 2)) *
        Real.exp (-(B * ((p.2 : ℝ) + (1 / 2 + n74_l_be k)) ^ 2))) := by
    rintro ⟨m, n⟩
    set M := (m : ℝ) + (1 / 2 + n74_l_al k) with hMdef
    set N := (n : ℝ) + (1 / 2 + n74_l_be k)
    have hM : 0 ≤ M := by rw [hMdef]; linarith [hal.1, Nat.cast_nonneg (α := ℝ) m]
    have hr := (hR M N (by
      have := n74_l_pk_mem (x := x) hk m n; rw [n74_l_pk] at this
      convert this using 2 <;> ring)).2
    have epk : n74_l_pk x k m n = z9_pt x M N := by rw [n74_l_pk]; congr 1 <;> ring
    have h2pi : ‖2 * (π : ℂ) * I‖ = 2 * π := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg
        Real.pi_pos.le, Complex.norm_two]
    rw [n74_l_cterm, epk, norm_mul, h2pi, norm_mul]
    have hF' := hF m n
    rw [epk] at hF'
    have hg := n74_l_gauss_three hA hM
    calc 2 * π * (‖z9_F x u (z9_pt x M N)‖ * ‖n22_res (n74_l_G x k) (z9_pt x M N)‖)
        ≤ 2 * π * ((CF * Real.exp (-(A * M ^ 2) - B * N ^ 2)) *
          (CR * (3 : ℝ) ^ |M - 1 / 2|)) := by
          gcongr
      _ = 2 * π * CF * CR * (Real.exp (-(A * M ^ 2)) * (3 : ℝ) ^ |M - 1 / 2|) *
          Real.exp (-(B * N ^ 2)) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ 2 * π * CF * CR * (KA * Real.exp (-(A / 2 * M ^ 2))) * Real.exp (-(B * N ^ 2)) := by
          gcongr
      _ = _ := by ring
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound (Summable.mul_left _ ?_)
  exact Summable.mul_of_nonneg (n74_l_summable_exp (by linarith) (by linarith))
    (n74_l_summable_exp hB (by linarith)) (fun _ ↦ (Real.exp_pos _).le)
    (fun _ ↦ (Real.exp_pos _).le)

/-- The square partial sums of the residue terms at `P_k` tend to `𝒞_k(u)`. -/
lemma n74_l_tendsto_C (hx : 0 < x.im) (u : ℂ) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    Tendsto (fun K : ℕ ↦ ∑ m ∈ Finset.range (K + 1), ∑ n ∈ Finset.range (K + 1),
      n74_l_cterm x u k m n) atTop (𝓝 (n74_l_C x u k)) := by
  have hs := (n74_l_summable_cterm hx u hk).of_norm.hasSum
  have hmono : Tendsto (fun K : ℕ ↦ Finset.range (K + 1) ×ˢ Finset.range (K + 1)) atTop atTop := by
    refine tendsto_atTop_finset_of_monotone (fun a b hab ↦ ?_) (fun p ↦ ?_)
    · exact Finset.product_subset_product (Finset.range_subset_range.2 (by omega))
        (Finset.range_subset_range.2 (by omega))
    · refine ⟨max p.1 p.2, ?_⟩
      simp only [Finset.mem_product, Finset.mem_range]
      omega
  refine (hs.comp hmono).congr fun K ↦ ?_
  simp only [Function.comp, Finset.sum_product]

/-! ### Theorem 121 -/

/-- A point with first coordinate in `θ + ℤ`, `0 < θ < ½`, is not in `P_k`. -/
lemma n74_l_not_mem_M (hx : 0 < x.im) {k : ℕ} {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1 / 2) (t : ℤ)
    (N : ℝ) : z9_pt x (θ + t) N ∉ n74_l_P x k := by
  rintro ⟨m, n, h⟩
  obtain ⟨e1, -⟩ := n74_l_pt_inj hx h
  obtain ⟨j, hj⟩ := n74_l_a_half k m
  have := n74_l_half_dist h0 h1 (2 * t - j)
  have hη : 0 < min θ (1 / 2 - θ) := lt_min h0 (by linarith)
  rw [show θ + (((2 * t - j : ℤ)) : ℝ) / 2 = 0 by push_cast; linarith, abs_zero] at this
  linarith

/-- A point with second coordinate in `θ + ℤ`, `0 < θ < ½`, is not in `P_k`. -/
lemma n74_l_not_mem_N (hx : 0 < x.im) {k : ℕ} {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1 / 2) (M : ℝ)
    (t : ℤ) : z9_pt x M (θ + t) ∉ n74_l_P x k := by
  rintro ⟨m, n, h⟩
  obtain ⟨-, e2⟩ := n74_l_pt_inj hx h
  obtain ⟨j, hj⟩ := n74_l_c_half k n
  have := n74_l_half_dist h0 h1 (2 * t - j)
  have hη : 0 < min θ (1 / 2 - θ) := lt_min h0 (by linarith)
  rw [show θ + (((2 * t - j : ℤ)) : ℝ) / 2 = 0 by push_cast; linarith, abs_zero] at this
  linarith

/-- **Theorem 121 of v110**: for `k = 1, 2, 3` and `0 < δ₁, δ₂ < ½`,
`∫_{Γ(δ₁,δ₂)} F(y)·G_k(y) dy = ℛ(u) + 𝒞_k(u)`; the integral and both sums converge absolutely.

Scope: `Im x > 0`, every `u ∈ ℂ`, `b = x^{1/2}` principal; `F = z9_F` (Φ_b by its product
formula), `G_k = n74_l_G x k` (Lemma P91), `u_{−m} = n74_l_u (z7_r x) (−m)` (the lattice values
of v85, Lemma P91 (iii)); `∫_Γ` as in `z9_theorem120_Gamma` (`n74_l_IGamma`; both ray integrals
are shown integrable); `ℛ(u) = n74_l_R x u` with `𝔈`, `𝔒` the even and odd parts of
`Λ[ω(Yx)] = Σ Q^{m²/4}Y^m u_{−m}/(Q)_m` (absolutely convergent for every `Y`);
`𝒞_k(u) = n74_l_C x u k`, the sum over `c_b + ω_k + Λ₊` (`n74_l_pk`) of `2πi·F(p)·Res_p G_k`,
`Res_p = lim (y − p)G_k(y)` (`n22_res`), absolutely summable. As for Theorem 120 the proof uses
parallelograms instead of circular arcs, and needs neither the inversion relation of `Φ_b` nor
any input beyond Theorem 87 (through Lemma P91).
[formalises: v110 Theorem 121] -/
theorem n74_l_theorem121 (hx : 0 < x.im) (u : ℂ) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3)
    {δ₁ δ₂ : ℝ} (h1 : 0 < δ₁) (h1' : δ₁ < 1 / 2) (h2 : 0 < δ₂) (h2' : δ₂ < 1 / 2) :
    (∀ Y : ℂ, Summable fun m ↦ ‖n74_l_Lterm x Y m‖) ∧
    Summable (fun p : ℕ × ℕ ↦ ‖n74_l_cterm x u k p.1 p.2‖) ∧
    IntegrableOn (fun σ : ℝ ↦ n74_l_FG x u k (z9_y0 x δ₁ δ₂ + σ * z9_e1 x) * z9_e1 x)
      (Ioi 0) ∧
    IntegrableOn (fun τ : ℝ ↦ n74_l_FG x u k (z9_y0 x δ₁ δ₂ + τ * z9_e2 x) * z9_e2 x)
      (Ioi 0) ∧
    n74_l_IGamma x u k δ₁ δ₂ = n74_l_R x u + n74_l_C x u k := by
  obtain ⟨δ, hδ0, hδ1, hL1, hL2⟩ := z9_line_lower hx h1 h1'.le h2 h2'.le
  obtain ⟨CF, hCF, hFb⟩ := z9_norm_F_le_gauss hx u hδ0 hδ1
  obtain ⟨CG1, hCG1, hG1⟩ := n74_l_G_line_M hx hk (θ := 1 / 2 - δ₁) (by linarith) (by linarith)
  obtain ⟨CG2, hCG2, hG2⟩ := n74_l_G_line_N hx hk (θ := 1 / 2 - δ₂) (by linarith) (by linarith)
  set A0 := π / 4 * x.im with hA0_def
  have hA0 : 0 < A0 := by have := Real.pi_pos; positivity
  set A := A0 / 2 with hA_def
  set B := z9_lam x / 8 with hB_def
  have hA : 0 < A := by positivity
  have hB : 0 < B := by have := z9_lam_pos hx; positivity
  set KA := Real.exp (Real.log 3 / 2 + Real.log 3 ^ 2 / (2 * A0))
  set C := CF * max CG1 CG2 * KA with hC_def
  have hC : 0 < C := by
    have : 0 < max CG1 CG2 := lt_max_of_lt_left hCG1
    positivity
  set y₀ := z9_y0 x δ₁ δ₂
  set e₁ := z9_e1 x
  set e₂ := z9_e2 x
  -- the product bound
  have hprod : ∀ M N : ℝ, 0 ≤ M → ‖z9_F x u (z9_pt x M N)‖ ≤
      CF * Real.exp (-(A0 * M ^ 2) - B * N ^ 2) →
      ‖n74_l_G x k (z9_pt x M N)‖ ≤ max CG1 CG2 * (3 : ℝ) ^ |M - 1 / 2| →
      ‖n74_l_FG x u k (z9_pt x M N)‖ ≤ C * Real.exp (-(A * M ^ 2) - B * N ^ 2) := by
    intro M N hM hF hG
    rw [n74_l_FG, norm_mul]
    have hg := n74_l_gauss_three hA0 hM
    calc ‖z9_F x u (z9_pt x M N)‖ * ‖n74_l_G x k (z9_pt x M N)‖
        ≤ (CF * Real.exp (-(A0 * M ^ 2) - B * N ^ 2)) *
          (max CG1 CG2 * (3 : ℝ) ^ |M - 1 / 2|) := by gcongr
      _ = CF * max CG1 CG2 * (Real.exp (-(A0 * M ^ 2)) * (3 : ℝ) ^ |M - 1 / 2|) *
          Real.exp (-(B * N ^ 2)) := by rw [sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ CF * max CG1 CG2 * (KA * Real.exp (-(A0 / 2 * M ^ 2))) *
          Real.exp (-(B * N ^ 2)) := by
          have : 0 ≤ CF * max CG1 CG2 := by
            have : 0 < max CG1 CG2 := lt_max_of_lt_left hCG1
            positivity
          gcongr
      _ = C * Real.exp (-(A * M ^ 2) - B * N ^ 2) := by
          rw [hC_def, hA_def, sub_eq_add_neg (-(A0 / 2 * M ^ 2)), Real.exp_add]; ring
  -- `F·G_k` on the lines `τ = t₀ ∈ ℕ` and `σ = s₀ ∈ ℕ`
  have hb1 : ∀ (t₀ : ℕ) (σ : ℝ), 0 ≤ σ → ‖n74_l_FG x u k (y₀ + σ * e₁ + (t₀ : ℝ) * e₂)‖ ≤
      C * Real.exp (-(A * (1 / 2 - δ₁ + t₀) ^ 2) - B * (1 / 2 - δ₂ + σ) ^ 2) := by
    intro t₀ σ hσ
    rw [z9_y0_add hx]
    refine hprod _ _ (by positivity) (hFb _ _ (by positivity) (by linarith) (hL1 t₀ σ)) ?_
    have := hG1 t₀ (1 / 2 - δ₂ + σ)
    push_cast at this
    refine this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hb2 : ∀ (s₀ : ℕ) (τ : ℝ), 0 ≤ τ → ‖n74_l_FG x u k (y₀ + (s₀ : ℝ) * e₁ + τ * e₂)‖ ≤
      C * Real.exp (-(A * (1 / 2 - δ₁ + τ) ^ 2) - B * (1 / 2 - δ₂ + s₀) ^ 2) := by
    intro s₀ τ hτ
    rw [z9_y0_add hx]
    refine hprod _ _ (by linarith) (hFb _ _ (by linarith) (by positivity) (hL2 s₀ τ)) ?_
    have := hG2 (1 / 2 - δ₁ + τ) s₀
    push_cast at this
    refine this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hc1 : ∀ (t₀ : ℕ) (σ : ℝ), ContinuousAt (n74_l_FG x u k) (y₀ + σ * e₁ + (t₀ : ℝ) * e₂) :=
    fun t₀ σ ↦ by
      rw [z9_y0_add hx]
      refine (z9_continuousAt_F hx u fun i ↦ z9_ne_one_of_le hδ0 (hL1 t₀ σ i)).mul ?_
      have := n74_l_not_mem_M hx (k := k) (θ := 1 / 2 - δ₁) (by linarith) (by linarith) t₀
        (1 / 2 - δ₂ + σ)
      push_cast at this
      exact (n74_l_analyticAt_G hx hk this).continuousAt
  have hc2 : ∀ (s₀ : ℕ) (τ : ℝ), ContinuousAt (n74_l_FG x u k) (y₀ + (s₀ : ℝ) * e₁ + τ * e₂) :=
    fun s₀ τ ↦ by
      rw [z9_y0_add hx]
      refine (z9_continuousAt_F hx u fun i ↦ z9_ne_one_of_le hδ0 (hL2 s₀ τ i)).mul ?_
      have := n74_l_not_mem_N hx (k := k) (θ := 1 / 2 - δ₂) (by linarith) (by linarith)
        (1 / 2 - δ₁ + τ) s₀
      push_cast at this
      exact (n74_l_analyticAt_G hx hk this).continuousAt
  -- the two rays
  set f₁ : ℝ → ℂ := fun σ ↦ n74_l_FG x u k (y₀ + σ * e₁) * e₁ with hf₁
  set f₂ : ℝ → ℂ := fun τ ↦ n74_l_FG x u k (y₀ + τ * e₂) * e₂ with hf₂
  have hr1 : ∀ σ : ℝ, y₀ + σ * e₁ = y₀ + σ * e₁ + ((0 : ℕ) : ℝ) * e₂ := fun σ ↦ by simp
  have hr2 : ∀ τ : ℝ, y₀ + τ * e₂ = y₀ + ((0 : ℕ) : ℝ) * e₁ + τ * e₂ := fun τ ↦ by simp
  have hint1 : IntegrableOn f₁ (Ioi 0) := by
    refine Integrable.mono' (((integrable_exp_neg_mul_sq hB).const_mul (C * ‖e₁‖)).integrableOn)
      ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun σ hσ ↦ ?_))
    · refine ContinuousOn.aestronglyMeasurable (fun σ _ ↦ ?_) measurableSet_Ioi
      refine (ContinuousAt.mul ?_ continuousAt_const).continuousWithinAt
      have := hc1 0 σ
      rw [← hr1] at this
      exact this.comp (f := fun σ : ℝ ↦ y₀ + σ * e₁) (by fun_prop)
    · simp only [hf₁, norm_mul]
      have h := hb1 0 σ (le_of_lt hσ)
      rw [← hr1] at h
      have : Real.exp (-(A * (1 / 2 - δ₁ + ((0 : ℕ) : ℝ)) ^ 2) - B * (1 / 2 - δ₂ + σ) ^ 2) ≤
          Real.exp (-B * σ ^ 2) := Real.exp_le_exp.2 (by
            have : σ ^ 2 ≤ (1 / 2 - δ₂ + σ) ^ 2 := by nlinarith [mem_Ioi.1 hσ]
            nlinarith [sq_nonneg (1 / 2 - δ₁ + ((0 : ℕ) : ℝ))])
      calc ‖n74_l_FG x u k (y₀ + σ * e₁)‖ * ‖e₁‖ ≤ C * Real.exp (-B * σ ^ 2) * ‖e₁‖ := by
            gcongr; linarith [mul_le_mul_of_nonneg_left this hC.le]
        _ = C * ‖e₁‖ * Real.exp (-B * σ ^ 2) := by ring
  have hint2 : IntegrableOn f₂ (Ioi 0) := by
    refine Integrable.mono' (((integrable_exp_neg_mul_sq hA).const_mul (C * ‖e₂‖)).integrableOn)
      ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun τ hτ ↦ ?_))
    · refine ContinuousOn.aestronglyMeasurable (fun τ _ ↦ ?_) measurableSet_Ioi
      refine (ContinuousAt.mul ?_ continuousAt_const).continuousWithinAt
      have := hc2 0 τ
      rw [← hr2] at this
      exact this.comp (f := fun τ : ℝ ↦ y₀ + τ * e₂) (by fun_prop)
    · simp only [hf₂, norm_mul]
      have h := hb2 0 τ (le_of_lt hτ)
      rw [← hr2] at h
      have : Real.exp (-(A * (1 / 2 - δ₁ + τ) ^ 2) - B * (1 / 2 - δ₂ + ((0 : ℕ) : ℝ)) ^ 2) ≤
          Real.exp (-A * τ ^ 2) := Real.exp_le_exp.2 (by
            have : τ ^ 2 ≤ (1 / 2 - δ₁ + τ) ^ 2 := by nlinarith [mem_Ioi.1 hτ]
            nlinarith [sq_nonneg (1 / 2 - δ₂ + ((0 : ℕ) : ℝ))])
      calc ‖n74_l_FG x u k (y₀ + τ * e₂)‖ * ‖e₂‖ ≤ C * Real.exp (-A * τ ^ 2) * ‖e₂‖ := by
            gcongr; linarith [mul_le_mul_of_nonneg_left this hC.le]
        _ = C * ‖e₂‖ * Real.exp (-A * τ ^ 2) := by ring
  -- the far sides
  have hK1 : ∀ K : ℕ, (0 : ℝ) ≤ (K : ℝ) + 1 := fun K ↦ by positivity
  have hfar1 : Tendsto (fun K : ℕ ↦ segInt (n74_l_FG x u k) (y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₁)
      (y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₁ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₂)) atTop (𝓝 0) := by
    have hl := (z9_tendsto_mul_exp hB).const_mul (C * ‖e₂‖)
    rw [mul_zero] at hl
    refine squeeze_zero_norm (fun K ↦ ?_) hl
    have hle := norm_segInt_le (h := n74_l_FG x u k) (a := y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₁)
      (c := y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₁ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₂)
      (B := C * Real.exp (-(B * ((K : ℝ) + 1) ^ 2))) fun t ht ↦ by
        have e : y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₁ + t * (y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₁ +
            (((K : ℝ) + 1 : ℝ) : ℂ) * e₂ - (y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₁)) =
            y₀ + (((K + 1 : ℕ) : ℝ) : ℂ) * e₁ + ((t * ((K : ℝ) + 1) : ℝ) : ℂ) * e₂ := by
          push_cast; ring
        rw [e]
        refine (hb2 (K + 1) _ (mul_nonneg ht.1 (hK1 K))).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le)
        push_cast
        nlinarith [mul_nonneg hA.le (sq_nonneg (1 / 2 - δ₁ + t * ((K : ℝ) + 1))),
          mul_nonneg hB.le (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - δ₂)
            (by linarith [hK1 K] : (0 : ℝ) ≤ 1 / 2 - δ₂ + 2 * ((K : ℝ) + 1)))]
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hK1 K)] at hle
    calc _ ≤ _ := hle
      _ = _ := by ring
  have hfar2 : Tendsto (fun K : ℕ ↦ segInt (n74_l_FG x u k) (y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₂)
      (y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₁ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₂)) atTop (𝓝 0) := by
    have hl := (z9_tendsto_mul_exp hA).const_mul (C * ‖e₁‖)
    rw [mul_zero] at hl
    refine squeeze_zero_norm (fun K ↦ ?_) hl
    have hle := norm_segInt_le (h := n74_l_FG x u k) (a := y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₂)
      (c := y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₁ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₂)
      (B := C * Real.exp (-(A * ((K : ℝ) + 1) ^ 2))) fun t ht ↦ by
        have e : y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₂ + t * (y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₁ +
            (((K : ℝ) + 1 : ℝ) : ℂ) * e₂ - (y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₂)) =
            y₀ + ((t * ((K : ℝ) + 1) : ℝ) : ℂ) * e₁ + (((K + 1 : ℕ) : ℝ) : ℂ) * e₂ := by
          push_cast; ring
        rw [e]
        refine (hb1 (K + 1) _ (mul_nonneg ht.1 (hK1 K))).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le)
        push_cast
        nlinarith [mul_nonneg hB.le (sq_nonneg (1 / 2 - δ₂ + t * ((K : ℝ) + 1))),
          mul_nonneg hA.le (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - δ₁)
            (by linarith [hK1 K] : (0 : ℝ) ≤ 1 / 2 - δ₁ + 2 * ((K : ℝ) + 1)))]
    have hc : y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₁ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₂ -
        (y₀ + (((K : ℝ) + 1 : ℝ) : ℂ) * e₂) = (((K : ℝ) + 1 : ℝ) : ℂ) * e₁ := by ring
    rw [hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hK1 K)] at hle
    calc _ ≤ _ := hle
      _ = _ := by ring
  -- the limit of the parallelogram integrals
  have hlim : Tendsto (fun K : ℕ ↦ pgramInt (n74_l_FG x u k) y₀ e₁ e₂ ((K : ℝ) + 1)
      ((K : ℝ) + 1)) atTop (𝓝 (n74_l_IGamma x u k δ₁ δ₂)) := by
    have hK : Tendsto (fun K : ℕ ↦ (K : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have t1 := intervalIntegral_tendsto_integral_Ioi 0 hint1 hK
    have t2 := intervalIntegral_tendsto_integral_Ioi 0 hint2 hK
    have hI : n74_l_IGamma x u k δ₁ δ₂ = (∫ σ in Ioi (0 : ℝ), f₁ σ) - ∫ τ in Ioi (0 : ℝ), f₂ τ :=
      rfl
    have := (t1.add hfar1).sub (t2.add hfar2)
    rw [add_zero, add_zero, ← hI] at this
    refine this.congr fun K ↦ ?_
    rw [pgramInt, segInt_add_mul _ y₀ e₁, segInt_add_mul _ y₀ e₂]
  refine ⟨n74_l_summable_Lterm hx, n74_l_summable_cterm hx u hk, hint1, hint2, ?_⟩
  refine tendsto_nhds_unique hlim (((n74_l_tendsto_R hx u).add (n74_l_tendsto_C hx u hk)).congr
    fun K ↦ ?_)
  rw [n74_l_pgram_eq_sum hx u hk h1 h1' h2 h2' K]
  simp only [Finset.sum_add_distrib]

end MockTheta.N74
