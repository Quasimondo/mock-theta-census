module

public import MockTheta.N74LT121a
import Mathlib.Tactic

/-!
# v110 Theorem 121, part 2: the residue theorem on the parallelograms

Notation of `MockTheta.N74LT121a`. The integrand is `F·G_k` (`n74_l_FG`). Its poles in the cone
`y₀ + i(bℝ₊ + b⁻¹ℝ₊)` are the poles `c_b + i(mb + n/b)` of `F` (`m, n ≥ 0`, where `G_k` is finite
and equals `u_{−m}`) and the points `c_b + ω_k + i(mb + n/b)` of `P_k` (`m, n ≥ 0`,
`n74_l_pk x k m n`, where `F` is finite). `n74_l_pgram_eq_sum`: the boundary integral over the
parallelogram `y₀ + [0, K+1](i/b) + [0, K+1](ib)` is the sum of `z9_term·u_{−m}` and
`2πi·F(p)·Res_p G_k` over `m, n ≤ K`.
-/

@[expose] public section

open Complex Set Filter Topology Metric QSeries.Analytic

noncomputable section

namespace MockTheta.N74

open MockTheta.Z7 MockTheta.Z9 MockTheta.N22
open scoped Real

variable {x : ℂ}

/-- First offset of `c_b + ω_k` from the corner of the lattice of poles of `F`: `½, ½, 0`. -/
def n74_l_al (k : ℕ) : ℝ := if k = 3 then 0 else 1 / 2

/-- Second offset: `½, 0, ½`. -/
def n74_l_be (k : ℕ) : ℝ := if k = 2 then 0 else 1 / 2

/-- The point `c_b + ω_k + i(mb + n/b)` of `P_k`, `m, n ≥ 0`. -/
def n74_l_pk (x : ℂ) (k m n : ℕ) : ℂ :=
  z9_pt x (m + 1 / 2 + n74_l_al k) (n + 1 / 2 + n74_l_be k)

/-- The integrand `F·G_k`. -/
def n74_l_FG (x u : ℂ) (k : ℕ) (y : ℂ) : ℂ := z9_F x u y * n74_l_G x k y

/-- The term `2πi·F(p)·Res_p G_k` at `p = c_b + ω_k + i(mb + n/b)`. -/
def n74_l_cterm (x u : ℂ) (k m n : ℕ) : ℂ :=
  2 * π * I * (z9_F x u (n74_l_pk x k m n) * n22_res (n74_l_G x k) (n74_l_pk x k m n))

lemma n74_l_al_lt (k : ℕ) : 0 ≤ n74_l_al k ∧ n74_l_al k ≤ 1 / 2 := by
  unfold n74_l_al; split_ifs <;> norm_num

lemma n74_l_be_lt (k : ℕ) : 0 ≤ n74_l_be k ∧ n74_l_be k ≤ 1 / 2 := by
  unfold n74_l_be; split_ifs <;> norm_num

lemma n74_l_a_eq {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    ∃ i : ℤ, n74_l_a k = i + 1 / 2 + n74_l_al k := by
  rcases hk with rfl | rfl | rfl
  · exact ⟨-1, by norm_num [n74_l_a, n74_l_al]⟩
  · exact ⟨-1, by norm_num [n74_l_a, n74_l_al]⟩
  · exact ⟨0, by norm_num [n74_l_a, n74_l_al]⟩

lemma n74_l_c_eq {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    ∃ j : ℤ, n74_l_c k = j + 1 / 2 + n74_l_be k := by
  rcases hk with rfl | rfl | rfl
  · exact ⟨-1, by norm_num [n74_l_c, n74_l_be]⟩
  · exact ⟨0, by norm_num [n74_l_c, n74_l_be]⟩
  · exact ⟨-1, by norm_num [n74_l_c, n74_l_be]⟩

lemma n74_l_pk_mem {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) (m n : ℕ) :
    n74_l_pk x k m n ∈ n74_l_P x k := by
  obtain ⟨i, hi⟩ := n74_l_a_eq hk
  obtain ⟨j, hj⟩ := n74_l_c_eq hk
  refine ⟨m - i, n - j, ?_⟩
  rw [n74_l_pk, hi, hj]; push_cast; ring_nf

lemma n74_l_pt_inj (hx : 0 < x.im) {M N M' N' : ℝ} (h : z9_pt x M N = z9_pt x M' N') :
    M = M' ∧ N = N' := by
  have h0 : z9_pt x (M - M') (N - N') = 0 := by rw [← n74_l_pt_sub, h, sub_self]
  have h1 := n74_l_norm_pt_ge1 hx (M - M') (N - N')
  have h2 := n74_l_norm_pt_ge2 hx (M - M') (N - N')
  rw [h0, norm_zero] at h1 h2
  have hb := norm_pos_iff.2 (z9_b_ne_zero hx)
  have hn := normSq_pos.2 (z9_ne_zero hx)
  have e1 : |M - M'| * x.im ≤ 0 := by
    have := (div_le_iff₀ hb).1 h1; rwa [zero_mul] at this
  have a1 : |M - M'| = 0 := le_antisymm (by nlinarith [abs_nonneg (M - M')]) (abs_nonneg _)
  have a2 : |N - N'| = 0 := le_antisymm
    (by nlinarith [abs_nonneg (N - N'), mul_pos (div_pos hx hn) hb]) (abs_nonneg _)
  exact ⟨by linarith [abs_eq_zero.1 a1], by linarith [abs_eq_zero.1 a2]⟩

lemma n74_l_int_ne_half (a b : ℤ) : (a : ℝ) ≠ b + 1 / 2 := fun h ↦ by
  have : ((2 * a : ℤ) : ℝ) = ((2 * b + 1 : ℤ) : ℝ) := by push_cast; linarith
  have := Int.cast_injective this
  omega

/-- The poles of `F` are not in `P_k`. -/
lemma n74_l_lat_not_mem (hx : 0 < x.im) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) (m n : ℤ) :
    z9_pt x (m + 1 / 2) (n + 1 / 2) ∉ n74_l_P x k := by
  rintro ⟨m', n', h⟩
  obtain ⟨h1, h2⟩ := n74_l_pt_inj hx h
  rcases hk with rfl | rfl | rfl
  · simp only [n74_l_a, show (1 : ℕ) ≠ 3 by norm_num, ite_false, add_zero] at h1
    exact n74_l_int_ne_half m' m h1.symm
  · simp only [n74_l_a, show (2 : ℕ) ≠ 3 by norm_num, ite_false, add_zero] at h1
    exact n74_l_int_ne_half m' m h1.symm
  · simp only [n74_l_c, show (3 : ℕ) ≠ 2 by norm_num, ite_false, add_zero] at h2
    exact n74_l_int_ne_half n' n h2.symm

/-- `D ≠ 0` at the points of `P_k`. -/
lemma n74_l_D_ne_pk (hx : 0 < x.im) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) (m n : ℕ) :
    z9_D x (n74_l_pk x k m n) ≠ 0 := by
  intro h
  obtain ⟨n', k', hN, hM⟩ := z9_D_eq_zero hx h
  rcases hk with rfl | rfl | rfl
  · simp only [n74_l_al, show (1 : ℕ) ≠ 3 by norm_num, ite_false] at hM
    exact n74_l_int_ne_half (m + 1) (k' - 1) (by push_cast; linarith)
  · simp only [n74_l_al, show (2 : ℕ) ≠ 3 by norm_num, ite_false] at hM
    exact n74_l_int_ne_half (m + 1) (k' - 1) (by push_cast; linarith)
  · simp only [n74_l_be, show (3 : ℕ) ≠ 2 by norm_num, ite_false] at hN
    exact n74_l_int_ne_half (n + 1) n' (by push_cast; linarith)

lemma n74_l_D_ne_of (hx : 0 < x.im) {M N : ℝ} (h : z9_D x (z9_pt x M N) ≠ 0) (u : ℂ) :
    DifferentiableAt ℂ (z9_F x u) (z9_pt x M N) := by
  rw [z9_F_eq]
  exact (((z9_differentiable_N hx) _).mul ((z9_differentiable_gauss u) _)).div
    ((z9_differentiable_D hx) _) h

/-- At a pole `p = c_b + i(mb + n/b)` of `F`: `(y − p)F(y)G_k(y) → (N·g/D′)(p)·u_{−m}`. -/
lemma n74_l_tendsto_lat (hx : 0 < x.im) (u : ℂ) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3)
    (m n : ℕ) :
    Tendsto (fun y ↦ (y - z9_pt x (m + 1 / 2) (n + 1 / 2)) * n74_l_FG x u k y)
      (𝓝[≠] (z9_pt x (m + 1 / 2) (n + 1 / 2)))
      (𝓝 (z9_N x (z9_pt x (m + 1 / 2) (n + 1 / 2)) *
        z9_gauss u (z9_pt x (m + 1 / 2) (n + 1 / 2)) /
        (-(2 * π / z9_b x) * (qPochhammer (z9_Qt x ^ n)⁻¹ (z9_Qt x) n *
          qPochhammerInf (z9_Qt x) (z9_Qt x))) * n74_l_u (z7_r x) (-(m : ℤ)))) := by
  set p := z9_pt x (m + 1 / 2) (n + 1 / 2) with hp
  set D' := -(2 * π / z9_b x) * (qPochhammer (z9_Qt x ^ n)⁻¹ (z9_Qt x) n *
    qPochhammerInf (z9_Qt x) (z9_Qt x)) with hD'
  have hder := z9_hasDerivAt_D_pole hx m n
  have hD0 : z9_D x p = 0 := by
    rw [hp, z9_D, qPochhammerInf_eq_zero_iff _ (z9_norm_Qt_lt_one hx)]
    exact ⟨n, by rw [z9_aD_pole hx]; exact inv_mul_cancel₀ (pow_ne_zero _ (z9_Qt_ne_zero x))⟩
  have hD'0 : D' ≠ 0 := by
    have hb := z9_b_ne_zero hx
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hq := qPochhammer_inv_pow (z9_Qt_ne_zero x) n
    have hq' : qPochhammer (z9_Qt x ^ n)⁻¹ (z9_Qt x) n ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hq
      exact mul_ne_zero (pow_ne_zero _ (by norm_num))
        (qPochhammer_self_ne_zero (z9_norm_Qt_lt_one hx) n) hq.symm
    exact mul_ne_zero (neg_ne_zero.2 (div_ne_zero (by simp [hpi]) hb))
      (mul_ne_zero hq' (z9_Qt_inf_ne_zero hx))
  have hG : ContinuousAt (n74_l_G x k) p :=
    (n74_l_analyticAt_G hx hk (n74_l_lat_not_mem hx hk m n)).continuousAt
  have hGp : n74_l_G x k p = n74_l_u (z7_r x) (-(m : ℤ)) := by
    have := n74_l_G_lattice hx hk m n; push_cast at this; exact this
  have hsl := hasDerivAt_iff_tendsto_slope.1 hder
  have hinv : Tendsto (fun y ↦ (slope (z9_D x) p y)⁻¹) (𝓝[≠] p) (𝓝 D'⁻¹) := hsl.inv₀ hD'0
  have hNg : ContinuousAt (fun y ↦ z9_N x y * z9_gauss u y) p :=
    ((z9_differentiable_N hx) p).continuousAt.mul ((z9_differentiable_gauss u) p).continuousAt
  have hlim := ((hNg.tendsto.mono_left nhdsWithin_le_nhds).mul hinv).mul
    (hG.tendsto.mono_left nhdsWithin_le_nhds)
  rw [hGp] at hlim
  refine (hlim.congr' ?_).trans (by rw [div_eq_mul_inv])
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : y - p ≠ 0 := sub_ne_zero.2 hy
  simp only [n74_l_FG, z9_F_eq, slope_def_field, hD0, sub_zero]
  by_cases hDy : z9_D x y = 0
  · simp [hDy]
  · field_simp

/-- At `p ∈ P_k` in the cone: `(y − p)F(y)G_k(y) → F(p)·Res_p G_k`. -/
lemma n74_l_tendsto_pk (hx : 0 < x.im) (u : ℂ) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3)
    (m n : ℕ) :
    Tendsto (fun y ↦ (y - n74_l_pk x k m n) * n74_l_FG x u k y) (𝓝[≠] (n74_l_pk x k m n))
      (𝓝 (z9_F x u (n74_l_pk x k m n) * n22_res (n74_l_G x k) (n74_l_pk x k m n))) := by
  obtain ⟨C, -, hC⟩ := n74_l_res_G hx hk
  have h1 := (hC _ _ (n74_l_pk_mem hk m n)).1
  have hF : ContinuousAt (z9_F x u) (n74_l_pk x k m n) :=
    (n74_l_D_ne_of hx (n74_l_D_ne_pk hx hk m n) u).continuousAt
  refine ((hF.tendsto.mono_left nhdsWithin_le_nhds).mul h1).congr' ?_
  filter_upwards with y
  simp only [n74_l_FG, n74_l_pk]; ring

lemma n74_l_tendsto_res {f : ℂ → ℂ} {p L : ℂ}
    (h : Tendsto (fun y ↦ (y - p) * f y) (𝓝[≠] p) (𝓝 L)) :
    Tendsto (fun y ↦ (y - p) * f y) (𝓝[≠] p) (𝓝 (n22_res f p)) := by
  rwa [n22_res, h.limUnder_eq]

/-- An integer `i` with `j + θ ∈ [0, K + 1]`, `0 < θ < 1`, is in `[0, K]`. -/
lemma n74_l_nat_of {K : ℕ} {i : ℤ} {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hl : 0 ≤ (i : ℝ) + θ)
    (hu : (i : ℝ) + θ ≤ K + 1) : ∃ n : ℕ, n < K + 1 ∧ (n : ℤ) = i := by
  have a : (-1 : ℝ) < i := by linarith
  have b : (i : ℝ) < K + 1 := by linarith
  have a' : (0 : ℤ) ≤ i := by
    have : (-1 : ℤ) < i := by exact_mod_cast a
    omega
  have b' : i < (K : ℤ) + 1 := by exact_mod_cast b
  exact ⟨i.toNat, by omega, Int.toNat_of_nonneg a'⟩

/-- **The residue theorem on the parallelograms** `y₀ + [0, K+1](i/b) + [0, K+1](ib)`. -/
theorem n74_l_pgram_eq_sum (hx : 0 < x.im) (u : ℂ) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3)
    {δ₁ δ₂ : ℝ} (h1 : 0 < δ₁) (h1' : δ₁ < 1 / 2) (h2 : 0 < δ₂) (h2' : δ₂ < 1 / 2) (K : ℕ) :
    pgramInt (n74_l_FG x u k) (z9_y0 x δ₁ δ₂) (z9_e1 x) (z9_e2 x) (K + 1) (K + 1) =
      ∑ m ∈ Finset.range (K + 1), ∑ n ∈ Finset.range (K + 1),
        (z9_term x u m n * n74_l_u (z7_r x) (-(m : ℤ)) + n74_l_cterm x u k m n) := by
  have hal := n74_l_al_lt k
  have hbe := n74_l_be_lt k
  set fp : ℕ × ℕ → ℝ × ℝ := fun p ↦ ((p.1 : ℝ) + δ₂, (p.2 : ℝ) + δ₁) with hfp
  set fk : ℕ × ℕ → ℝ × ℝ := fun p ↦
    ((p.1 : ℝ) + n74_l_be k + δ₂, (p.2 : ℝ) + n74_l_al k + δ₁) with hfk
  set S := Finset.range (K + 1) ×ˢ Finset.range (K + 1) with hS
  set y₀ := z9_y0 x δ₁ δ₂
  have hptp : ∀ p : ℕ × ℕ, y₀ + ((fp p).1 : ℂ) * z9_e1 x + ((fp p).2 : ℂ) * z9_e2 x =
      z9_pt x (p.2 + 1 / 2) (p.1 + 1 / 2) := fun p ↦ by
    rw [z9_y0_add hx]; congr 1 <;> simp only [hfp] <;> ring
  have hptk : ∀ p : ℕ × ℕ, y₀ + ((fk p).1 : ℂ) * z9_e1 x + ((fk p).2 : ℂ) * z9_e2 x =
      n74_l_pk x k p.2 p.1 := fun p ↦ by
    rw [z9_y0_add hx, n74_l_pk]; congr 1 <;> simp only [hfk] <;> ring
  have hinjp : Set.InjOn fp ↑S := by
    rintro ⟨a, b⟩ - ⟨c, d⟩ - h
    simp only [hfp, Prod.mk.injEq, add_left_inj, Nat.cast_inj] at h
    rw [h.1, h.2]
  have hinjk : Set.InjOn fk ↑S := by
    rintro ⟨a, b⟩ - ⟨c, d⟩ - h
    simp only [hfk, Prod.mk.injEq, add_left_inj, Nat.cast_inj] at h
    rw [h.1, h.2]
  have hdisj : Disjoint (S.image fp) (S.image fk) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨⟨a, b⟩, -, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨⟨c, d⟩, -, he⟩ := Finset.mem_image.1 hz'
    simp only [hfp, hfk, Prod.mk.injEq] at he
    rcases hk with rfl | rfl | rfl
    · simp only [n74_l_be, show (1 : ℕ) ≠ 2 by norm_num, ite_false] at he
      exact n74_l_int_ne_half a c (by push_cast; linarith [he.1])
    · simp only [n74_l_al, show (2 : ℕ) ≠ 3 by norm_num, ite_false] at he
      exact n74_l_int_ne_half b d (by push_cast; linarith [he.2])
    · simp only [n74_l_be, show (3 : ℕ) ≠ 2 by norm_num, ite_false] at he
      exact n74_l_int_ne_half a c (by push_cast; linarith [he.1])
  have hK1 : (0 : ℝ) ≤ (K : ℝ) + 1 := by positivity
  have he : 0 < (z9_e2 x / z9_e1 x).im := by rw [z9_e_div hx]; exact hx
  rw [pgramInt_eq_sum_residues_of_tendsto (R := n22_res (n74_l_FG x u k)) he hK1 hK1
    (S.image fp ∪ S.image fk)]
  · rw [Finset.sum_union hdisj, Finset.sum_image hinjp, Finset.sum_image hinjk, mul_add,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, hS, Finset.sum_product,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hptp (n, m), hptk (n, m)]
    dsimp only
    rw [n22_res, n22_res, (n74_l_tendsto_lat hx u hk m n).limUnder_eq,
      (n74_l_tendsto_pk hx u hk m n).limUnder_eq, ← z9_residue hx u m n, n74_l_cterm]
    ring
  · intro z hz
    rcases Finset.mem_union.1 hz with hz | hz
    · obtain ⟨⟨n, m⟩, hp, rfl⟩ := Finset.mem_image.1 hz
      simp only [hS, Finset.mem_product, Finset.mem_range] at hp
      have hn : (n : ℝ) + 1 ≤ K + 1 := by exact_mod_cast hp.1
      have hm : (m : ℝ) + 1 ≤ K + 1 := by exact_mod_cast hp.2
      simp only [hfp]
      refine ⟨by positivity, by linarith, by positivity, by linarith⟩
    · obtain ⟨⟨n, m⟩, hp, rfl⟩ := Finset.mem_image.1 hz
      simp only [hS, Finset.mem_product, Finset.mem_range] at hp
      have hn : (n : ℝ) + 1 ≤ K + 1 := by exact_mod_cast hp.1
      have hm : (m : ℝ) + 1 ≤ K + 1 := by exact_mod_cast hp.2
      simp only [hfk]
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro s hs t ht hnot
    rw [z9_y0_add hx]
    have hD : z9_D x (z9_pt x (1 / 2 - δ₁ + t) (1 / 2 - δ₂ + s)) ≠ 0 := by
      intro h0
      obtain ⟨n, k', hn, hk'⟩ := z9_D_eq_zero hx h0
      obtain ⟨m, hm, hmk⟩ := n74_l_nat_of (K := K) (i := k' - 1) h1 (by linarith)
        (by push_cast; linarith [ht.1]) (by push_cast; linarith [ht.2])
      obtain ⟨n₀, hn₀, hn₀e⟩ := n74_l_nat_of (K := K) (i := (n : ℤ)) h2 (by linarith)
        (by push_cast; linarith [hs.1]) (by push_cast; linarith [hs.2])
      refine hnot (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(n, m), ?_, ?_⟩))
      · simp only [hS, Finset.mem_product, Finset.mem_range]
        exact ⟨by omega, hm⟩
      · have : (m : ℝ) = k' - 1 := by rw [← Int.cast_natCast, hmk]; push_cast; ring
        simp only [hfp, Prod.mk.injEq]
        constructor <;> linarith
    have hG : z9_pt x (1 / 2 - δ₁ + t) (1 / 2 - δ₂ + s) ∉ n74_l_P x k := by
      rintro ⟨m', n', h⟩
      obtain ⟨e1, e2⟩ := n74_l_pt_inj hx h
      obtain ⟨i, hi⟩ := n74_l_a_eq hk
      obtain ⟨j, hj⟩ := n74_l_c_eq hk
      obtain ⟨m, hm, hme⟩ := n74_l_nat_of (K := K) (i := m' + i) (θ := n74_l_al k + δ₁)
        (by linarith) (by linarith) (by push_cast; linarith [ht.1]) (by push_cast; linarith [ht.2])
      obtain ⟨n, hn, hne⟩ := n74_l_nat_of (K := K) (i := n' + j) (θ := n74_l_be k + δ₂)
        (by linarith) (by linarith) (by push_cast; linarith [hs.1]) (by push_cast; linarith [hs.2])
      refine hnot (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(n, m), ?_, ?_⟩))
      · simp only [hS, Finset.mem_product, Finset.mem_range]; exact ⟨hn, hm⟩
      · have a1 : (m : ℝ) = m' + i := by rw [← Int.cast_natCast, hme]; push_cast; ring
        have a2 : (n : ℝ) = n' + j := by rw [← Int.cast_natCast, hne]; push_cast; ring
        simp only [hfk, Prod.mk.injEq]
        constructor <;> linarith
    exact (n74_l_D_ne_of hx hD u).mul (n74_l_analyticAt_G hx hk hG).differentiableAt
  · intro z hz
    rcases Finset.mem_union.1 hz with hz | hz
    · obtain ⟨⟨n, m⟩, -, rfl⟩ := Finset.mem_image.1 hz
      rw [hptp]; exact n74_l_tendsto_res (n74_l_tendsto_lat hx u hk m n)
    · obtain ⟨⟨n, m⟩, -, rfl⟩ := Finset.mem_image.1 hz
      rw [hptk]; exact n74_l_tendsto_res (n74_l_tendsto_pk hx u hk m n)

end MockTheta.N74
