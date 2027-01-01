module

public import MockTheta.N69CP162
import Mathlib.Tactic

/-!
# Blocks of length `N = 2M` at `q = ζe^{−t}` (copied from the Theorem 161 file of helper N74A)

Generic lemmas for the window arguments of v171 Theorem 165 and v174 Theorem 170, copied with the
prefix `n74_b_a_` from `N74AT161.lean` (to keep the B files independent of that file): the norm of
`q`, `(−q)_n ≠ 0`, the sum of a series by blocks, the phase of a quotient, telescoping, a sum of
aligned numbers, `D_b = Π_{j=1}^{N}(1 + q^{Nb+j})` within `O(t)` of a positive number, and one step
of the phase drift of `T_{Nb}(0) = q^{(Nb)²}/(−q)_{Nb}`.
-/

@[expose] public section

open Finset Complex Filter Topology

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.N69

section Blk

variable {M : ℕ} {ζ : ℂ}

lemma n74_b_a_norm_q (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (t : ℝ) :
    ‖ζ * cexp (-t)‖ = Real.exp (-t) := by
  rw [n55d_q_eq, ← pow_one (((Real.exp (-t) : ℝ) : ℂ) * ζ),
    n55d_norm_rho_zeta_pow hζ (by omega) (Real.exp_pos _).le, pow_one]

lemma n74_b_a_q_ne (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (t : ℝ) : ζ * cexp (-t) ≠ 0 := by
  intro h
  have := n74_b_a_norm_q hζ hM t
  rw [h, norm_zero] at this
  exact (Real.exp_pos _).ne' this.symm

lemma n74_b_a_one_add_ne {w : ℂ} (hw : ‖w‖ < 1) : 1 + w ≠ 0 := by
  intro h
  rw [show w = -1 by linear_combination h, norm_neg, norm_one] at hw
  exact lt_irrefl _ hw

lemma n74_b_a_norm_q_pow_lt (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ} (ht : 0 < t)
    {j : ℕ} (hj : 0 < j) : ‖(ζ * cexp (-t)) ^ j‖ < 1 := by
  rw [norm_pow, n74_b_a_norm_q hζ hM]
  exact pow_lt_one₀ (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith)) hj.ne'

lemma n74_b_a_negPoch_ne (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ} (ht : 0 < t)
    (n : ℕ) : qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) n ≠ 0 := by
  rw [n55d_negPoch_eq, prod_ne_zero_iff]
  intro i _
  exact n74_b_a_one_add_ne (n74_b_a_norm_q_pow_lt hζ hM ht (Nat.succ_pos i))

/-- A summable series over `ℕ` is the sum of its blocks of length `N`. -/
lemma n74_b_a_hasSum_blocks {f : ℕ → ℂ} (hf : Summable f) {N : ℕ} (hN : 0 < N) :
    HasSum (fun b ↦ ∑ c ∈ range N, f (N * b + c)) (∑' n, f n) := by
  have : NeZero N := ⟨hN.ne'⟩
  have h1 : HasSum (fun p : ℕ × Fin N ↦ f (p.1 * N + p.2)) (∑' n, f n) := by
    have := (Nat.divModEquiv N).symm.hasSum_iff.2 hf.hasSum
    simpa [Function.comp_def, Nat.divModEquiv_symm_apply] using this
  refine h1.prod_fiberwise fun b ↦ ?_
  have := hasSum_fintype (fun c : Fin N ↦ f (b * N + c))
  rw [Fin.sum_univ_eq_sum_range (fun c ↦ f (b * N + c)) N] at this
  simpa [mul_comm] using this

lemma n74_b_a_negPoch_succ (q : ℂ) (n : ℕ) :
    qPochhammer (-q) q (n + 1) = qPochhammer (-q) q n * (1 + q ^ (n + 1)) := by
  rw [n55d_negPoch_eq, n55d_negPoch_eq, prod_range_succ]


/-- The phase of `E′ = Eρ/D` differs from that of `E` by at most `4ε₁/r` if `|D − r| ≤ ε₁ ≤ r/2`
for a real `r > 0`. -/
lemma n74_b_a_phase {E E' D : ℂ} {ρ r ε₁ : ℝ} (hE : E ≠ 0) (hD : D ≠ 0) (hρ : 0 < ρ)
    (h : E' * D = E * ρ) (hr : 0 < r) (hDr : ‖D - r‖ ≤ ε₁) (hε : 2 * ε₁ ≤ r) :
    ‖E' / (‖E'‖ : ℂ) - E / (‖E‖ : ℂ)‖ ≤ 4 * ε₁ / r := by
  have hE' : E' = E * ρ / D := by field_simp; linear_combination h
  have hEn : ‖E‖ ≠ 0 := norm_ne_zero_iff.2 hE
  have hDn : ‖D‖ ≠ 0 := norm_ne_zero_iff.2 hD
  have hnE' : ‖E'‖ = ‖E‖ * ρ / ‖D‖ := by
    rw [hE', norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have e : E' / (‖E'‖ : ℂ) - E / (‖E‖ : ℂ) = E / (‖E‖ : ℂ) * (((‖D‖ : ℂ) - D) / D) := by
    rw [hnE', hE']
    have : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    have : (‖E‖ : ℂ) ≠ 0 := by exact_mod_cast hEn
    have : (‖D‖ : ℂ) ≠ 0 := by exact_mod_cast hDn
    push_cast
    field_simp
  have hu : ‖E / (‖E‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hEn]
  have hnum : ‖(‖D‖ : ℂ) - D‖ ≤ 2 * ε₁ := by
    have h1 : ‖(‖D‖ : ℂ) - (r : ℂ)‖ ≤ ε₁ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have := abs_norm_sub_norm_le D (r : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg hr.le] at this
      exact this.trans hDr
    have h2 : ‖(r : ℂ) - D‖ ≤ ε₁ := by rwa [norm_sub_rev]
    calc ‖(‖D‖ : ℂ) - D‖ = ‖((‖D‖ : ℂ) - (r : ℂ)) + ((r : ℂ) - D)‖ := by ring_nf
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have hDlow : r / 2 ≤ ‖D‖ := by
    have := norm_sub_norm_le (r : ℂ) D
    rw [Complex.norm_real, Real.norm_of_nonneg hr.le, norm_sub_rev] at this
    linarith
  rw [e, norm_mul, hu, one_mul, norm_div]
  calc ‖(‖D‖ : ℂ) - D‖ / ‖D‖ ≤ (2 * ε₁) / (r / 2) := by
        apply div_le_div₀ (by linarith [norm_nonneg ((‖D‖ : ℂ) - D)]) hnum (by positivity) hDlow
    _ = 4 * ε₁ / r := by field_simp; ring

/-- Telescoping of steps of size `≤ κ`. -/
lemma n74_b_a_telescope (v : ℕ → ℂ) {κ : ℝ} (b₀ : ℕ) :
    ∀ j : ℕ, (∀ i < j, ‖v (b₀ + i + 1) - v (b₀ + i)‖ ≤ κ) → ‖v (b₀ + j) - v b₀‖ ≤ j * κ
  | 0, _ => by simp
  | j + 1, h => by
      have ih := n74_b_a_telescope v b₀ j fun i hi ↦ h i (by omega)
      have hj := h j (by omega)
      calc ‖v (b₀ + (j + 1)) - v b₀‖ = ‖(v (b₀ + j + 1) - v (b₀ + j)) + (v (b₀ + j) - v b₀)‖ := by
            ring_nf
        _ ≤ κ + j * κ := (norm_add_le _ _).trans (by linarith)
        _ = ((j + 1 : ℕ) : ℝ) * κ := by push_cast; ring

/-- A sum of numbers whose phases are within `1/2` of a unit `v` has norm at least half the sum
of the norms. -/
lemma n74_b_a_aligned_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) {v : ℂ} (hv : ‖v‖ = 1)
    (hf : ∀ i ∈ s, f i ≠ 0 → ‖f i / (‖f i‖ : ℂ) - v‖ ≤ 1 / 2) :
    (∑ i ∈ s, ‖f i‖) / 2 ≤ ‖∑ i ∈ s, f i‖ := by
  have hre : ∀ i ∈ s, ‖f i‖ / 2 ≤ (starRingEnd ℂ v * f i).re := by
    intro i hi
    by_cases h0 : f i = 0
    · simp [h0]
    have hn : ‖f i‖ ≠ 0 := norm_ne_zero_iff.2 h0
    set w := f i / (‖f i‖ : ℂ)
    have hnc : (‖f i‖ : ℂ) ≠ 0 := by exact_mod_cast hn
    have hfw : f i = (‖f i‖ : ℂ) * w := by
      simp only [w]; field_simp
    have hw := hf i hi h0
    have h1 : (starRingEnd ℂ v * w).re ≥ 1 / 2 := by
      have e : starRingEnd ℂ v * w = starRingEnd ℂ v * v + starRingEnd ℂ v * (w - v) := by ring
      have hvv : (starRingEnd ℂ v * v).re = 1 := by
        rw [Complex.conj_mul', hv]; simp
      have h2 : -(1 / 2 : ℝ) ≤ (starRingEnd ℂ v * (w - v)).re := by
        have := Complex.abs_re_le_norm (starRingEnd ℂ v * (w - v))
        rw [norm_mul, Complex.norm_conj, hv, one_mul] at this
        have := neg_abs_le (starRingEnd ℂ v * (w - v)).re
        linarith
      rw [e, Complex.add_re, hvv]; linarith
    calc ‖f i‖ / 2 ≤ ‖f i‖ * (starRingEnd ℂ v * w).re := by nlinarith [norm_nonneg (f i)]
      _ = (starRingEnd ℂ v * f i).re := by
          conv_rhs => rw [hfw]
          rw [mul_left_comm, Complex.re_ofReal_mul]
  calc (∑ i ∈ s, ‖f i‖) / 2 = ∑ i ∈ s, ‖f i‖ / 2 := by rw [sum_div]
    _ ≤ ∑ i ∈ s, (starRingEnd ℂ v * f i).re := sum_le_sum hre
    _ = (starRingEnd ℂ v * ∑ i ∈ s, f i).re := by rw [mul_sum, Complex.re_sum]
    _ ≤ ‖starRingEnd ℂ v * ∑ i ∈ s, f i‖ := Complex.re_le_norm _
    _ = ‖∑ i ∈ s, f i‖ := by rw [norm_mul, Complex.norm_conj, hv, one_mul]

/-- `y_b = e^{−Nbt} = q^{Nb}`. -/
def n74_b_a_y (M : ℕ) (t : ℝ) (b : ℕ) : ℝ := Real.exp (-(((2 * M * b : ℕ) : ℝ) * t))

/-- `D_b = Π_{j=1}^{N}(1 + q^{Nb+j})`. -/
def n74_b_a_D (M : ℕ) (ζ : ℂ) (t : ℝ) (b : ℕ) : ℂ :=
  ∏ j ∈ range (2 * M), (1 + (ζ * cexp (-t)) ^ (2 * M * b + j + 1))

lemma n74_b_a_q_pow_Nb (hζ : IsPrimitiveRoot ζ (2 * M)) (t : ℝ) (b : ℕ) :
    (ζ * cexp (-t)) ^ (2 * M * b) = ((n74_b_a_y M t b : ℝ) : ℂ) := by
  rw [n57c_q_pow, pow_mul, hζ.pow_eq_one, one_pow, one_mul, n74_b_a_y]

lemma n74_b_a_negPoch_add (q : ℂ) (a c : ℕ) :
    qPochhammer (-q) q (a + c) = qPochhammer (-q) q a * ∏ j ∈ range c, (1 + q ^ (a + j + 1)) := by
  rw [n55d_negPoch_eq, n55d_negPoch_eq, prod_range_add]


/-- The ratio of consecutive blocks: `T_{N(b+1)}(0)·D_b = T_{Nb}(0)·e^{−N²(2b+1)t}`. -/
lemma n74_b_a_T_succ (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ} (ht : 0 < t) (b : ℕ) :
    n57c_T ζ t 0 (2 * M * (b + 1)) * n74_b_a_D M ζ t b =
      n57c_T ζ t 0 (2 * M * b) *
        ((Real.exp (-((((2 * M) * (2 * M) * (2 * b + 1) : ℕ) : ℝ) * t)) : ℝ) : ℂ) := by
  unfold n57c_T n74_b_a_D
  set q := ζ * cexp (-t)
  have hD : ∏ j ∈ range (2 * M), (1 + q ^ (2 * M * b + j + 1)) ≠ 0 := by
    rw [prod_ne_zero_iff]; intro j _
    exact n74_b_a_one_add_ne (n74_b_a_norm_q_pow_lt hζ hM ht (by omega))
  have hP := n74_b_a_negPoch_ne hζ hM ht (2 * M * b)
  have hs : q ^ ((2 * M) * (2 * M) * (2 * b + 1)) =
      ((Real.exp (-((((2 * M) * (2 * M) * (2 * b + 1) : ℕ) : ℝ) * t)) : ℝ) : ℂ) := by
    rw [n57c_q_pow, mul_assoc, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  rw [show 2 * M * (b + 1) = 2 * M * b + 2 * M by ring, n74_b_a_negPoch_add, ← hs]
  have hnum : q ^ ((2 * M * b + 2 * M) ^ 2 + 0 * (2 * M * b + 2 * M)) =
      q ^ ((2 * M * b) ^ 2 + 0 * (2 * M * b)) * q ^ ((2 * M) * (2 * M) * (2 * b + 1)) := by
    rw [← pow_add]; congr 1; ring
  rw [hnum]
  field_simp

/-- `|D_b − (1 − e^{−(Nb+1)Nt})| ≤ E_N·t`. -/
lemma n74_b_a_D_approx (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ} (ht : 0 < t)
    (b : ℕ) :
    ‖n74_b_a_D M ζ t b - ((1 - Real.exp (-t) ^ ((2 * M * b + 1) * (2 * M)) : ℝ) : ℂ)‖ ≤
      n69_c_E (2 * M) * t := by
  set ρ := Real.exp (-t)
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  set w : ℂ := ((ρ : ℂ) * ζ) ^ (2 * M * b + 1)
  have hw : ‖w‖ = ρ ^ (2 * M * b + 1) := n55d_norm_rho_zeta_pow hζ (by omega) hρ0 _
  have hw1 : ‖w‖ ≤ 1 := by rw [hw]; exact pow_le_one₀ hρ0 hρ1
  have h := n69_c_block_sub hζ (by omega) hρ0 hρ1 hw1
  have e1 : n74_b_a_D M ζ t b = ∏ l ∈ range (2 * M), (1 + w * ((ρ : ℂ) * ζ) ^ l) := by
    unfold n74_b_a_D
    refine prod_congr rfl fun l _ ↦ ?_
    rw [n55d_q_eq, ← pow_add]; congr 2; ring
  have e2 : (1 : ℂ) - (-w) ^ (2 * M) = ((1 - ρ ^ ((2 * M * b + 1) * (2 * M)) : ℝ) : ℂ) := by
    rw [n55d_tail_pow hζ ρ (2 * M * b)]; push_cast; ring
  rw [e1, ← e2]
  refine h.trans ?_
  have hE := n69_c_E_nonneg (N := 2 * M) (by omega)
  have h1ρ : 1 - ρ ≤ t := n55d_one_sub_exp_le
  have : (1 - ρ) * ‖w‖ ≤ t := by
    have : 0 ≤ 1 - ρ := by linarith
    nlinarith [norm_nonneg w]
  calc n69_c_E (2 * M) * (1 - ρ) * ‖w‖ = n69_c_E (2 * M) * ((1 - ρ) * ‖w‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this hE

lemma n74_b_a_T_ne (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ} (ht : 0 < t) (k n : ℕ) :
    n57c_T ζ t k n ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (n74_b_a_q_ne hζ hM t)) (n74_b_a_negPoch_ne hζ hM ht n)


/-- One step of the phase drift of the blocks: for `Nbt ≥ u/2`. -/
lemma n74_b_a_step (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ} (ht : 0 < t) {u : ℝ}
    (b : ℕ) (hb : u / 2 ≤ ((2 * M : ℕ) : ℝ) * b * t)
    (hEct : 2 * (n69_c_E (2 * M) + 1) * t <
      1 - Real.exp (-(((2 * M : ℕ) : ℝ) * (u / 2)))) :
    ‖n57c_T ζ t 0 (2 * M * (b + 1)) / (‖n57c_T ζ t 0 (2 * M * (b + 1))‖ : ℂ) -
      n57c_T ζ t 0 (2 * M * b) / (‖n57c_T ζ t 0 (2 * M * b)‖ : ℂ)‖ ≤
      4 * ((n69_c_E (2 * M) + 1) * t) / (1 - Real.exp (-(((2 * M : ℕ) : ℝ) * (u / 2)))) := by
  set N : ℝ := ((2 * M : ℕ) : ℝ) with hNdef
  set d := 1 - Real.exp (-(N * (u / 2))) with hddef
  set Ec := n69_c_E (2 * M) + 1 with hEcdef
  have hE0 := n69_c_E_nonneg (N := 2 * M) (by omega)
  have hd : 0 < d := lt_of_le_of_lt (by positivity) hEct
  set r := 1 - Real.exp (-t) ^ ((2 * M * b + 1) * (2 * M)) with hrdef
  have hrd : d ≤ r := by
    rw [hrdef, ← Real.exp_nat_mul]
    have hle : ((((2 * M * b + 1) * (2 * M) : ℕ) : ℝ) * -t) ≤ -(N * (u / 2)) := by
      have e : ((((2 * M * b + 1) * (2 * M) : ℕ) : ℝ) * -t) = -(N * (N * b * t) + N * t) := by
        rw [hNdef]; push_cast; ring
      rw [e]
      have hN0 : 0 ≤ N := by positivity
      have h1 : N * (u / 2) ≤ N * (N * b * t) := mul_le_mul_of_nonneg_left hb hN0
      have h2 : 0 ≤ N * t := by positivity
      linarith
    have := Real.exp_le_exp.2 hle
    rw [hddef]; linarith
  have hr : 0 < r := lt_of_lt_of_le hd hrd
  have hDa := n74_b_a_D_approx hζ hM ht b
  have hD0 : n74_b_a_D M ζ t b ≠ 0 := by
    rw [n74_b_a_D, prod_ne_zero_iff]; intro j _
    exact n74_b_a_one_add_ne (n74_b_a_norm_q_pow_lt hζ hM ht (by omega))
  have hph := n74_b_a_phase (E := n57c_T ζ t 0 (2 * M * b)) (E' := n57c_T ζ t 0 (2 * M * (b + 1)))
    (D := n74_b_a_D M ζ t b)
    (ρ := Real.exp (-((((2 * M) * (2 * M) * (2 * b + 1) : ℕ) : ℝ) * t))) (r := r)
    (ε₁ := Ec * t) (n74_b_a_T_ne hζ hM ht 0 _) hD0 (Real.exp_pos _) (n74_b_a_T_succ hζ hM ht b) hr
    (hDa.trans (mul_le_mul_of_nonneg_right (by rw [hEcdef]; linarith) ht.le))
    (by linarith)
  exact hph.trans (div_le_div_of_nonneg_left (by positivity) hd hrd)


end Blk

end MockTheta.N74
