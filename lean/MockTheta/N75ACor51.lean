module

public import MockTheta.N75AThm193
public import MockTheta.N60CP197
import Mathlib.Tactic

/-!
# v187 Theorem 193, v186 Observation M70, v191 Corollary 51, v187 Observation M72 (in part)

At a primitive root `ζ` of odd order `N`: the series `Σ_m a_m V_e^{(m)}` of Theorem 192 converges
at `ζ` with the sum `2·Σ_{m<N} a_m V_e^{(m)} − 2Ψ°V_e°` (the algebra of Observation M70); given
the radial limit `f_e(ζe^{−t}) → f°(ζ)` of Theorem 156 of v165, the radial limit of `f_e` is
this number (Theorem 193), and `= Σ_{−N≤m<0} a_m V_e^{(m)} + 4·(lim Ψ)·(lim V_e)`
(Corollary 51 (b)). Corollary 51 (a): the radial limit of `Ψ` is minus the (regularised) sum of
the `a_m` over the negative indices.
-/

@[expose] public section

open Filter Topology Finset Complex

noncomputable section

namespace MockTheta.N75

open MockTheta.N55 MockTheta.RK MockTheta.N60

variable {N : ℕ} {ζ : ℂ}

/-- `Ψ°(ζ) = n75_Psi ζ = (2/3)·Σ_{m<N} a_m(ζ)` in the notation of `n75_aZ`. -/
lemma n75_Psi_eq_aZ (hN : Odd N) (hζ : IsPrimitiveRoot ζ N) :
    n75_Psi ζ = 2 / 3 * ∑ m ∈ range N, n75_aZ ζ m :=
  n75_Psi_zeta_block hN hζ

/-- **Theorem 193** (v187): for a primitive root `ζ` of odd order `N` and `e = 2k − 1`,
`φ(ζ) = 2·Σ_{0≤m<N} a_m V_e^{(m)} − 2Ψ°V_e° = Σ_{−N≤m<0} a_m V_e^{(m)} + 4Ψ°V_e°` (all at
`q = ζ`), where `φ(ζ) = lim_{t→0+} f_e(ζe^{−t})`; the sum in the second form is
`2·Σ_{0≤i<N} (−1)^i (−ζ; ζ)_i·(V_{−e}^{(i)} − 1)`.

Scope: `f_e = n75_fe k` (the double series over `ℕ × ℕ`), `a_m = n75_aZ ζ m` and
`V_e^{(m)} = n75_VZ ζ k m` on `ℤ` (the continuations of Lemma P183), `Ψ° = n75_Psi ζ`,
`V_e° = RK.rk_Vo ζ N k`, `V_{−e} = n75_VZ ζ (1 − k)`; every odd `e`. Hypothesis: the
consequence of Theorem 156 of v165 used by the text, `f_e(ζe^{−t}) → f°(ζ) = n75_fo k ζ N`
(not formalised). The finite identities for `f°(ζ)` are proved without hypotheses
(`n75_fo_first`, `n75_neg_sum`).
[formalises: v187 Theorem 193 (given Theorem 156)] -/
theorem n75_thm193 (hN : Odd N) (hζ : IsPrimitiveRoot ζ N) (k : ℤ)
    (h156 : Tendsto (fun t : ℝ ↦ n75_fe k (ζ * cexp (-t))) (𝓝[>] 0) (𝓝 (n75_fo k ζ N))) :
    Tendsto (fun t : ℝ ↦ n75_fe k (ζ * cexp (-t))) (𝓝[>] 0)
      (𝓝 (2 * ∑ m ∈ range N, n75_aZ ζ m * n75_VZ ζ k m - 2 * n75_Psi ζ * rk_Vo ζ N k)) ∧
    2 * ∑ m ∈ range N, n75_aZ ζ m * n75_VZ ζ k m - 2 * n75_Psi ζ * rk_Vo ζ N k =
      ∑ i ∈ range N, n75_aZ ζ (-1 - i) * n75_VZ ζ k (-1 - i) +
        4 * n75_Psi ζ * rk_Vo ζ N k ∧
    ∑ i ∈ range N, n75_aZ ζ (-1 - i) * n75_VZ ζ k (-1 - i) =
      ∑ i ∈ range N, 2 * (-1) ^ i * qPochhammer (-ζ) ζ i * (n75_VZ ζ (1 - k) i - 1) := by
  have h1 := n75_fo_first hN hζ k
  obtain ⟨h2, h3⟩ := n75_neg_sum hN hζ k
  rw [← n75_Psi_eq_aZ hN hζ] at h1 h2
  refine ⟨h1 ▸ h156, ?_, sum_congr rfl fun i _ ↦ h3 i⟩
  rw [h2]
  ring

/-- The terms `d_m = a_m(V^{(m)} − V°)` at `ζ` satisfy `d_{m+N} = d_m/2`. -/
lemma n75_d_period (hN : Odd N) (hζ : IsPrimitiveRoot ζ N) (k : ℤ) (m : ℕ) :
    n75_aZ ζ (m + N : ℕ) * (n75_VZ ζ k (m + N : ℕ) - rk_Vo ζ N k) =
      n75_aZ ζ m * (n75_VZ ζ k m - rk_Vo ζ N k) / 2 := by
  have ha := n75_am_period hN hζ m
  have hV := rk_P183b_V hζ hN (n75_VZ_zero ζ k) (n75_VZ_rec ζ k) m
  rw [n75_am_eq_aZ, n75_am_eq_aZ] at ha
  rw [ha, show ((m + N : ℕ) : ℤ) = (m : ℤ) + N by push_cast; ring]
  linear_combination (-(n75_aZ ζ m) / 2) * hV

lemma n75_d_block (hN : Odd N) (hζ : IsPrimitiveRoot ζ N) (k : ℤ) (r j : ℕ) :
    n75_aZ ζ (r + N * j : ℕ) * (n75_VZ ζ k (r + N * j : ℕ) - rk_Vo ζ N k) =
      n75_aZ ζ r * (n75_VZ ζ k r - rk_Vo ζ N k) / 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show r + N * (j + 1) = (r + N * j) + N by ring, n75_d_period hN hζ k, ih, pow_succ]
    field_simp

/-- **Observation M70 (the algebra)** of v186: for `N` odd, `ζ` a primitive `N`-th root of unity
and `e = 2k − 1`, the series `Σ_m a_m V_e^{(m)}` of Theorem 192 converges absolutely at `q = ζ`,
and its sum is `−2Ψ°(ζ)V_e°(ζ) + 2·Σ_{m<N} a_m(ζ)V_e^{(m)}(ζ)`, `Ψ°(ζ) = (2/3)·Σ_{m<N} a_m(ζ)`,
`V_e°(ζ) = 1 + Σ_{r=1}^{N} c_r(ζ)`.

Scope: `a_m = N55.n55d_am ζ m`, `V_e^{(m)} = n75_VZ ζ k m` (`= 1 + 2·Σ_{r=1}^{m} c_r`),
`V_e° = RK.rk_Vo ζ N k`; the absolute convergence as summability of the norms. Not
formalised here: the equality with `φ` and the radial limits (see `n75_obsM70`).
[formalises: v186 Observation M70 (the algebra)] -/
theorem n75_obsM70_algebra (hN : Odd N) (hζ : IsPrimitiveRoot ζ N) (k : ℤ) :
    Summable (fun m : ℕ ↦ ‖n55d_am ζ m * n75_VZ ζ k m‖) ∧
    HasSum (fun m : ℕ ↦ n55d_am ζ m * n75_VZ ζ k m)
      (-2 * (2 / 3 * ∑ m ∈ range N, n55d_am ζ m) * rk_Vo ζ N k +
        2 * ∑ m ∈ range N, n55d_am ζ m * n75_VZ ζ k m) := by
  set Vo := rk_Vo ζ N k
  set d : ℕ → ℂ := fun m ↦ n75_aZ ζ m * (n75_VZ ζ k m - Vo) with hd
  set D := ∑ r ∈ range N, ‖d r‖
  have hN0 := hN.pos
  have hdb : ∀ m, ‖d m‖ ≤ D * ((1 : ℝ) / 2) ^ (m / N) := by
    intro m
    have hm : m = m % N + N * (m / N) := (Nat.mod_add_div m N).symm
    have e := n75_d_block hN hζ k (m % N) (m / N)
    rw [← hm] at e
    have hle : ‖d (m % N)‖ ≤ D :=
      single_le_sum (f := fun r ↦ ‖d r‖) (fun _ _ ↦ norm_nonneg _)
        (mem_range.2 (Nat.mod_lt m hN0))
    simp only [d]
    rw [e, norm_div, norm_pow, Complex.norm_ofNat, one_div, inv_pow, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  have hsd : Summable fun m ↦ ‖d m‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdb
      ((QSeries.Analytic.summable_pow_natDiv (by norm_num) (by norm_num) hN0).mul_left D)
  obtain ⟨_, _, C, _, hC⟩ := n75_am_bound hN hζ
  have hsa : Summable fun m ↦ ‖n55d_am ζ m‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hC (n75_summable_bound hN C)
  have hb : ∀ m, n55d_am ζ m * n75_VZ ζ k m = Vo * n55d_am ζ m + d m := fun m ↦ by
    simp only [d, n75_am_eq_aZ]; ring
  have hsb : Summable fun m : ℕ ↦ ‖n55d_am ζ m * n75_VZ ζ k m‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((hsa.mul_left ‖Vo‖).add hsd)
    rw [hb, ← norm_mul]
    exact norm_add_le _ _
  refine ⟨hsb, ?_⟩
  -- the value
  have hsd' : Summable d := hsd.of_norm
  have hdN := hsd'.sum_add_tsum_nat_add N
  have hdshift : ∀ m, d (m + N) = d m / 2 := fun m ↦ by
    simp only [d]; exact n75_d_period hN hζ k m
  simp_rw [hdshift] at hdN
  rw [tsum_div_const] at hdN
  have hval_d : ∑' m, d m = 2 * ∑ m ∈ range N, d m := by linear_combination -2 * hdN
  have hPsi := n75_Psi_zeta_block hN hζ
  have hsum : ∑' m, (Vo * n55d_am ζ m + d m) = Vo * n75_Psi ζ + ∑' m, d m := by
    rw [Summable.tsum_add (hsa.of_norm.mul_left Vo) hsd', tsum_mul_left]; rfl
  convert (hsb.of_norm).hasSum using 1
  rw [tsum_congr hb, hsum, hval_d, hPsi]
  simp only [d, n75_am_eq_aZ, mul_sub, sum_sub_distrib, ← sum_mul]
  ring

/-- **Observation M70** of v186, given Theorem 156 of v165: for `N` odd, `ζ` a primitive `N`-th
root of unity and `e = 2k − 1`, the series `Σ_m a_m V_e^{(m)}` converges at `q = ζ` with the sum
`−2Ψ°V_e° + 2·Σ_{m<N} a_m V_e^{(m)}`, it equals `φ = lim f_e(ζe^{−t})`, and `Ψ°(ζ)`, `V_e°(ζ)`
are the radial limits of `Ψ` and `V_e`.

Scope: as in `n75_obsM70_algebra` and `n75_thm193`; the hypothesis is the consequence
`f_e(ζe^{−t}) → f°(ζ)` of Theorem 156 of v165 (not formalised); `V_e(q) = 1 + 2·Σ_{n≥1} c_n(q)`
as in `N60.n60_lemmaP197`.
[formalises: v186 Observation M70 (given Theorem 156)] -/
theorem n75_obsM70 (hN : Odd N) (hζ : IsPrimitiveRoot ζ N) (k : ℤ)
    (h156 : Tendsto (fun t : ℝ ↦ n75_fe k (ζ * cexp (-t))) (𝓝[>] 0) (𝓝 (n75_fo k ζ N))) :
    HasSum (fun m : ℕ ↦ n55d_am ζ m * n75_VZ ζ k m)
      (-2 * (2 / 3 * ∑ m ∈ range N, n55d_am ζ m) * rk_Vo ζ N k +
        2 * ∑ m ∈ range N, n55d_am ζ m * n75_VZ ζ k m) ∧
    Tendsto (fun t : ℝ ↦ n75_fe k (ζ * cexp (-t))) (𝓝[>] 0)
      (𝓝 (∑' m : ℕ, n55d_am ζ m * n75_VZ ζ k m)) ∧
    Tendsto (fun t : ℝ ↦ n75_Psi (ζ * cexp (-t))) (𝓝[>] 0)
      (𝓝 (2 / 3 * ∑ m ∈ range N, n55d_am ζ m)) ∧
    Tendsto (fun t : ℝ ↦ 1 + 2 * ∑' n : ℕ, rk_cz (ζ * (Real.exp (-t) : ℂ)) k ((n : ℤ) + 1))
      (𝓝[>] 0) (𝓝 (rk_Vo ζ N k)) := by
  have hA := (n75_obsM70_algebra hN hζ k).2
  have hT := (n75_thm193 hN hζ k h156).1
  have hPsi := n75_Psi_zeta_block hN hζ
  refine ⟨hA, ?_, ?_, n60_lemmaP197 hN hζ k⟩
  · rw [hA.tsum_eq]
    convert hT using 2
    rw [hPsi]
    simp only [n75_am_eq_aZ]
    ring
  · rw [← hPsi]; exact n75_Psi_tendsto_odd hN hζ

/-- **Corollary 51 (a)** of v191: at every root of unity the radial limit of `Ψ` is minus the sum
of the `a_m` over the negative indices. At even order `N = 2M` the sum is finite
(`a_m(ζ) = 0` for `m < −M`); at odd order `a_{m−N} = −2a_m` and the sum over the periods is
summed as `1/(1 + 2)`: `Ψ(ζ) = −(1/3)·Σ_{−N≤m<0} a_m(ζ)`.

Scope: `a_m = n75_aZ ζ m` (the continuation to `m < 0` of Lemma P183); the regularised sum at odd
order is written as `−(1/3)` times the sum over one period, with the period relation.
[formalises: v191 Corollary 51 (a)] -/
theorem n75_cor51a :
    (∀ {M : ℕ} {ζ : ℂ}, IsPrimitiveRoot ζ (2 * M) → 0 < M →
      Tendsto (fun t : ℝ ↦ n75_Psi (ζ * cexp (-t))) (𝓝[>] 0)
        (𝓝 (-∑ i ∈ range M, n75_aZ ζ (-1 - i))) ∧ ∀ i : ℕ, M ≤ i → n75_aZ ζ (-1 - i) = 0) ∧
    (∀ {N : ℕ} {ζ : ℂ}, Odd N → IsPrimitiveRoot ζ N →
      Tendsto (fun t : ℝ ↦ n75_Psi (ζ * cexp (-t))) (𝓝[>] 0)
        (𝓝 (-(1 / 3) * ∑ i ∈ range N, n75_aZ ζ (-1 - i))) ∧
      ∀ m : ℤ, n75_aZ ζ (m - N) = -2 * n75_aZ ζ m) := by
  refine ⟨fun {M ζ} hζ hM ↦ ⟨?_, fun i hi ↦ ?_⟩, fun {N ζ} hN hζ ↦ ⟨?_, fun m ↦ ?_⟩⟩
  · convert n75_thm199_limit hζ hM using 2
    simp only [n75_aZ_neg, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  · rw [n75_aZ_neg, (n55d_negPoch_zeta_eq_zero_iff hζ hM i).2 hi, mul_zero]
  · have h := (n75_thm200 hN hζ).2.1
    convert h using 2
    rw [(n75_thm200 hN hζ).2.2.2.2.1]
    simp only [n75_aZ_neg, mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  · have ha := rk_P183b_a hζ hN two_ne_zero (n75_aZ_zero ζ) (n75_aZ_rec_zeta hN hζ) (m - N)
    rw [sub_add_cancel] at ha
    linear_combination ha

/-- **Corollary 51 (b)** of v191, given Theorem 156 of v165: for `N` odd the radial limits satisfy
`lim f_e = Σ_{−N≤m<0} a_m(ζ)V_e^{(m)}(ζ) + 4·(lim Ψ)·(lim V_e)`.

Scope: notation of `n75_thm193`; the limits of `Ψ` and `V_e` are Theorem 200 and Lemma P197
(`N60.n60_lemmaP197`); hypothesis as in `n75_thm193` (the consequence of Theorem 156).
[formalises: v191 Corollary 51 (b, given Theorem 156)] -/
theorem n75_cor51b (hN : Odd N) (hζ : IsPrimitiveRoot ζ N) (k : ℤ)
    (h156 : Tendsto (fun t : ℝ ↦ n75_fe k (ζ * cexp (-t))) (𝓝[>] 0) (𝓝 (n75_fo k ζ N))) :
    ∃ LΨ LV : ℂ, Tendsto (fun t : ℝ ↦ n75_Psi (ζ * cexp (-t))) (𝓝[>] 0) (𝓝 LΨ) ∧
      Tendsto (fun t : ℝ ↦ 1 + 2 * ∑' n : ℕ, rk_cz (ζ * (Real.exp (-t) : ℂ)) k ((n : ℤ) + 1))
        (𝓝[>] 0) (𝓝 LV) ∧
      Tendsto (fun t : ℝ ↦ n75_fe k (ζ * cexp (-t))) (𝓝[>] 0)
        (𝓝 (∑ i ∈ range N, n75_aZ ζ (-1 - i) * n75_VZ ζ k (-1 - i) + 4 * LΨ * LV)) := by
  obtain ⟨hT, hT2, -⟩ := n75_thm193 hN hζ k h156
  exact ⟨n75_Psi ζ, rk_Vo ζ N k, n75_Psi_tendsto_odd hN hζ, n60_lemmaP197 hN hζ k, hT2 ▸ hT⟩

/-- **Corollary 51** of v191, both parts, given Theorem 156 of v165 (through Theorem 193 of
v187).

Scope: as in `n75_cor51a` and `n75_cor51b`.
[formalises: v191 Corollary 51 (given Theorem 156)] -/
theorem n75_cor51 :
    ((∀ {M : ℕ} {ζ : ℂ}, IsPrimitiveRoot ζ (2 * M) → 0 < M →
      Tendsto (fun t : ℝ ↦ n75_Psi (ζ * cexp (-t))) (𝓝[>] 0)
        (𝓝 (-∑ i ∈ range M, n75_aZ ζ (-1 - i))) ∧ ∀ i : ℕ, M ≤ i → n75_aZ ζ (-1 - i) = 0) ∧
    (∀ {N : ℕ} {ζ : ℂ}, Odd N → IsPrimitiveRoot ζ N →
      Tendsto (fun t : ℝ ↦ n75_Psi (ζ * cexp (-t))) (𝓝[>] 0)
        (𝓝 (-(1 / 3) * ∑ i ∈ range N, n75_aZ ζ (-1 - i))) ∧
      ∀ m : ℤ, n75_aZ ζ (m - N) = -2 * n75_aZ ζ m)) ∧
    (∀ {N : ℕ} {ζ : ℂ}, Odd N → IsPrimitiveRoot ζ N → ∀ k : ℤ,
      Tendsto (fun t : ℝ ↦ n75_fe k (ζ * cexp (-t))) (𝓝[>] 0) (𝓝 (n75_fo k ζ N)) →
      ∃ LΨ LV : ℂ, Tendsto (fun t : ℝ ↦ n75_Psi (ζ * cexp (-t))) (𝓝[>] 0) (𝓝 LΨ) ∧
        Tendsto (fun t : ℝ ↦ 1 + 2 * ∑' n : ℕ, rk_cz (ζ * (Real.exp (-t) : ℂ)) k ((n : ℤ) + 1))
          (𝓝[>] 0) (𝓝 LV) ∧
        Tendsto (fun t : ℝ ↦ n75_fe k (ζ * cexp (-t))) (𝓝[>] 0)
          (𝓝 (∑ i ∈ range N, n75_aZ ζ (-1 - i) * n75_VZ ζ k (-1 - i) + 4 * LΨ * LV))) :=
  ⟨n75_cor51a, fun hN hζ k h ↦ n75_cor51b hN hζ k h⟩

/-- **Observation M72**, the value of `Ψ` (proved by Theorem 199 of v191): at a primitive root
`ζ` of even order `N = 2M` the radial limit of `Ψ` is `2·Σ_{i<M} (−1)^i (−ζ; ζ)_i`.

Scope: `Ψ = n75_Psi`; the size of `Δ_e` and of `Ψ(ζ)` (the numerical tables, and Corollary 54 of
v193) are not formalised here.
[formalises: v187 Observation M72 (the value of Ψ)] -/
theorem n75_obsM72_value {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    Tendsto (fun t : ℝ ↦ n75_Psi (ζ * cexp (-t))) (𝓝[>] 0)
      (𝓝 (2 * ∑ i ∈ range M, (-1) ^ i * qPochhammer (-ζ) ζ i)) :=
  n75_thm199_limit hζ hM

end MockTheta.N75
