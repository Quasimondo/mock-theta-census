module

public import MockTheta.LemmaP192a
public import MockTheta.LemmaP189bd
public import MockTheta.LemmaP261
import Mathlib.Tactic

/-!
# The product in the base `ξQ` and the integrand of `G^ξ_c` (v216 Lemma P260 (a), (b))

For `ξ^N = 1` and `Q = e^{−2τ}`: `(w; ξQ)_∞ = Π_{r<N} (z_r; Q^N)_∞`, `z_r = w·(ξQ)^r`, so by
Lemma P185 (b) of v189 for the pairs `(z_r, Nτ)`:
`1/(w; ξQ)_∞ = exp Σ_{r<N} [Li₂(z_r)/(2Nτ) − ½log(1 − z_r) + R(z_r, Nτ)]` (`n48_hasProd`).
For a primitive `ξ` (`n48_Prim`), `Σ_r Li₂(wξ^r) = Li₂(w^N)/N` (`n48_Li2_dist`), which splits
off the main term `Li₂(w^N)/(2N²τ)` (`n48_LP_eq`). The integrand
`G(u) = e^{−(u − iτ/2)²/(2τ)}/(c·e^{iu}; ξQ)_∞` of Lemma P261 (c) on any line `ℝ + iL`
(`n48_Gx_line`) is then `e^{Φ(u)/τ}` times an amplitude, `Φ(u) = −u²/2 + Li₂(c^N e^{iNu})/(2N²)`
(`n48_GN_eq`, and `n48_GN_line` on the line `ℝ + iτ/2`).
-/

@[expose] public section

open Complex Finset Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N48

open MockTheta.V189 MockTheta.V190 MockTheta.V215

/-! ### Definitions -/

/-- The base `ξQ = ξ·e^{−2τ}`. -/
def n48_q (ξ τ : ℂ) : ℂ := ξ * cexp (-2 * τ)

/-- `z_r = w·(ξQ)^r`. -/
def n48_z (ξ w τ : ℂ) (r : ℕ) : ℂ := w * n48_q ξ τ ^ r

/-- `log 1/(w; ξQ)_∞ = Σ_{r<N} [Li₂(z_r)/(2Nτ) − ½log(1 − z_r) + R(z_r, Nτ)]`. -/
def n48_LP (N : ℕ) (ξ w τ : ℂ) : ℂ := ∑ r ∈ range N,
  (V210.Li2 (n48_z ξ w τ r) / (2 * N * τ) - Complex.log (1 - n48_z ξ w τ r) / 2 +
    Rrem (n48_z ξ w τ r) (N * τ))

/-- The amplitude exponent `Σ_{r<N} [(Li₂(z_r) − Li₂(wξ^r))/(2Nτ) − ½log(1 − z_r) + R(z_r, Nτ)]`
with `z_r = y·w·(ξQ)^r` (`y = 1` on the real line, `y = e^{−τ/2}` on the line `ℝ + iτ/2`). -/
def n48_LA (N : ℕ) (ξ w y τ : ℂ) : ℂ := ∑ r ∈ range N,
  ((V210.Li2 (n48_z ξ (y * w) τ r) - V210.Li2 (w * ξ ^ r)) / (2 * N * τ) -
    Complex.log (1 - n48_z ξ (y * w) τ r) / 2 + Rrem (n48_z ξ (y * w) τ r) (N * τ))

/-- `Φ^{(N)}_κ(u) = −u²/2 + Li₂(κ·e^{iNu})/(2N²)`. -/
def n48_Phi (N : ℕ) (κ u : ℂ) : ℂ := -u ^ 2 / 2 + V210.Li2 (κ * cexp (I * N * u)) / (2 * N ^ 2)

/-- The integrand `G(u) = e^{−(u − iτ/2)²/(2τ)}/(c·e^{iu}; ξQ)_∞`. -/
def n48_GN (ξ c τ u : ℂ) : ℂ :=
  cexp (-(u - I * τ / 2) ^ 2 / (2 * τ)) * (∏' k : ℕ, (1 - c * cexp (I * u) * n48_q ξ τ ^ k))⁻¹

/-- `ξ` is a primitive `N`-th root of unity: `Σ_{r<N} ξ^{rk}` is `N` for `N ∣ k` and `0` else. -/
def n48_Prim (N : ℕ) (ξ : ℂ) : Prop :=
  ∀ k : ℕ, ∑ r ∈ range N, ξ ^ (r * k) = if N ∣ k then (N : ℂ) else 0

/-! ### Elementary facts -/

lemma n48_norm_xi {N : ℕ} (hN : 0 < N) {ξ : ℂ} (hξ : ξ ^ N = 1) : ‖ξ‖ = 1 := by
  have := congrArg norm hξ
  rw [norm_pow, norm_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').1 this

lemma n48_norm_q {ξ τ : ℂ} (hξ : ‖ξ‖ = 1) : ‖n48_q ξ τ‖ = ‖cexp (-2 * τ)‖ := by
  rw [n48_q, norm_mul, hξ, one_mul]

lemma n48_norm_q_lt {ξ τ : ℂ} (hξ : ‖ξ‖ ≤ 1) (hτ : 0 < τ.re) : ‖n48_q ξ τ‖ < 1 := by
  rw [n48_q, norm_mul]
  calc ‖ξ‖ * ‖cexp (-2 * τ)‖ ≤ 1 * ‖cexp (-2 * τ)‖ := by gcongr
    _ < 1 := by rw [one_mul]; exact norm_Q_lt hτ

lemma n48_Sec_nat {N : ℕ} (hN : 0 < N) {τ : ℂ} (hτ : τ ∈ Sec) : (N : ℂ) * τ ∈ Sec := by
  have := Sec_smul hτ (c := (N : ℝ)) (by exact_mod_cast hN)
  simpa using this

lemma n48_z_zero (ξ w τ : ℂ) : n48_z ξ w τ 0 = w := by simp [n48_z]

lemma n48_norm_z_lt {ξ w τ : ℂ} (hξ : ‖ξ‖ ≤ 1) (hτ : 0 < τ.re) (hw : ‖w‖ ≤ 1) {r : ℕ}
    (hr : r ≠ 0) : ‖n48_z ξ w τ r‖ < 1 := by
  rw [n48_z, norm_mul, norm_pow]
  have hq := n48_norm_q_lt hξ hτ
  calc ‖w‖ * ‖n48_q ξ τ‖ ^ r ≤ 1 * ‖n48_q ξ τ‖ ^ r := by gcongr
    _ < 1 := by rw [one_mul]; exact pow_lt_one₀ (norm_nonneg _) hq hr

lemma n48_norm_z_le {ξ w τ : ℂ} (hξ : ‖ξ‖ ≤ 1) (hτ : 0 < τ.re) (hw : ‖w‖ ≤ 1) (r : ℕ) :
    ‖n48_z ξ w τ r‖ ≤ 1 := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [n48_z_zero]; exact hw
  · exact (n48_norm_z_lt hξ hτ hw hr).le

lemma n48_z_ne_one {ξ w τ : ℂ} (hξ : ‖ξ‖ ≤ 1) (hτ : 0 < τ.re) (hw : ‖w‖ ≤ 1) (hw1 : w ≠ 1)
    (r : ℕ) : n48_z ξ w τ r ≠ 1 := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [n48_z_zero]; exact hw1
  · intro h
    have := n48_norm_z_lt hξ hτ hw hr
    rw [h, norm_one] at this; exact lt_irrefl _ this

/-- `|1 − x^N| ≤ N·|1 − x|` for `|x| ≤ 1`. -/
lemma n48_norm_one_sub_pow_le {x : ℂ} (hx : ‖x‖ ≤ 1) (N : ℕ) :
    ‖1 - x ^ N‖ ≤ N * ‖1 - x‖ := by
  induction N with
  | zero => simp
  | succ n ih =>
    have e : 1 - x ^ (n + 1) = (1 - x ^ n) + x ^ n * (1 - x) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow]
    have h1 : ‖x‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
    have h2 : ‖x‖ ^ n * ‖1 - x‖ ≤ ‖1 - x‖ := mul_le_of_le_one_left (norm_nonneg _) h1
    push_cast; linarith

/-! ### Lemma P260 (a), (b): the product -/

/-- **The product in the base `ξQ`** (v216 Lemma P260 (a), (b)): for `ξ^N = 1`, `τ ∈ 𝒮`,
`|w| ≤ 1`, `w ≠ 1`: `Π_k (1 − w(ξQ)^k) = exp(−Σ_{r<N} [Li₂(z_r)/(2Nτ) − ½log(1 − z_r) +
R(z_r, Nτ)])`. -/
theorem n48_hasProd {N : ℕ} (hN : 0 < N) {ξ τ w : ℂ} (hξ : ξ ^ N = 1) (hτ : τ ∈ Sec)
    (hw : ‖w‖ ≤ 1) (hw1 : w ≠ 1) :
    HasProd (fun k : ℕ ↦ 1 - w * n48_q ξ τ ^ k) (cexp (-n48_LP N ξ w τ)) := by
  have : NeZero N := ⟨hN.ne'⟩
  have hξn : ‖ξ‖ = 1 := n48_norm_xi hN hξ
  have hSN := n48_Sec_nat hN hτ
  have hqN : n48_q ξ τ ^ N = cexp (-2 * ((N : ℂ) * τ)) := by
    rw [n48_q, mul_pow, hξ, one_mul, ← Complex.exp_nat_mul]; ring_nf
  set g : Fin N → ℕ → ℂ := fun r j ↦ 1 - n48_z ξ w τ r * cexp (-2 * ((N : ℂ) * τ)) ^ j
  set b : Fin N → ℂ := fun r ↦ cexp (-(V210.Li2 (n48_z ξ w τ r) / (2 * ((N : ℂ) * τ)) -
    Complex.log (1 - n48_z ξ w τ r) / 2 + Rrem (n48_z ξ w τ r) ((N : ℂ) * τ)))
  have hg : ∀ r : Fin N, HasProd (g r) (b r) := fun r ↦
    ((lemmaP185_b hSN).2.1 _ (n48_norm_z_le hξn.le hτ.1 hw r)
      (n48_z_ne_one hξn.le hτ.1 hw hw1 r)).2
  set F : Fin N → ℕ × Fin N → ℂ := fun r p ↦ if p.2 = r then g r p.1 else 1
  have hF : ∀ r, HasProd (F r) (b r) := fun r ↦ by
    have hinj : Function.Injective (fun j : ℕ ↦ (j, r)) := fun a b h ↦ by simpa using h
    refine (hinj.hasProd_iff (fun p hp ↦ ?_)).1 ?_
    · simp only [F]
      rw [ite_eq_right]
      rintro h
      exact hp ⟨p.1, by rw [← h]⟩
    · convert hg r using 1
      funext j; simp [F]
  have hP := hasProd_prod (s := Finset.univ) fun r _ ↦ hF r
  have hP' : HasProd (fun p : ℕ × Fin N ↦ g p.2 p.1) (∏ r, b r) := by
    convert hP using 1
    funext p
    simp only [F]
    rw [Finset.prod_ite_eq]
    simp
  have he := (Nat.divModEquiv N).symm.hasProd_iff (f := fun k : ℕ ↦ 1 - w * n48_q ξ τ ^ k)
    (a := ∏ r, b r)
  have hcomp : (fun k : ℕ ↦ 1 - w * n48_q ξ τ ^ k) ∘ (Nat.divModEquiv N).symm =
      fun p : ℕ × Fin N ↦ g p.2 p.1 := by
    funext p
    simp only [Function.comp, Nat.divModEquiv, Equiv.coe_fn_symm_mk, g, n48_z]
    rw [← hqN, ← pow_mul, pow_add, mul_comm (N : ℕ) p.1]
    ring
  rw [hcomp] at he
  have hb : ∏ r, b r = cexp (-n48_LP N ξ w τ) := by
    simp only [b]
    rw [← Complex.exp_sum, n48_LP, ← Finset.sum_neg_distrib,
      Fin.sum_univ_eq_sum_range (fun r ↦ -(V210.Li2 (n48_z ξ w τ r) / (2 * ((N : ℂ) * τ)) -
        Complex.log (1 - n48_z ξ w τ r) / 2 + Rrem (n48_z ξ w τ r) ((N : ℂ) * τ)))]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring_nf
  rw [← hb]
  exact he.1 hP'

lemma n48_tprod_inv {N : ℕ} (hN : 0 < N) {ξ τ w : ℂ} (hξ : ξ ^ N = 1) (hτ : τ ∈ Sec)
    (hw : ‖w‖ ≤ 1) (hw1 : w ≠ 1) :
    (∏' k : ℕ, (1 - w * n48_q ξ τ ^ k))⁻¹ = cexp (n48_LP N ξ w τ) := by
  rw [(n48_hasProd hN hξ hτ hw hw1).tprod_eq, ← Complex.exp_neg, neg_neg]

/-! ### The distribution relation of `Li₂` -/

lemma n48_summable_Li2 {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable fun m : ℕ ↦ z ^ (m + 1) / ((m : ℂ) + 1) ^ 2 := summable_Li2_circle hz

/-- `Σ_{r<N} Li₂(wξ^r) = Li₂(w^N)/N` for a primitive `N`-th root of unity `ξ` and `|w| ≤ 1`. -/
theorem n48_Li2_dist {N : ℕ} (hN : 0 < N) {ξ w : ℂ} (hP : n48_Prim N ξ) (hξ : ξ ^ N = 1)
    (hw : ‖w‖ ≤ 1) : ∑ r ∈ range N, V210.Li2 (w * ξ ^ r) = V210.Li2 (w ^ N) / N := by
  have hξn : ‖ξ‖ = 1 := n48_norm_xi hN hξ
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hs : ∀ r ∈ range N, Summable fun m : ℕ ↦ (w * ξ ^ r) ^ (m + 1) / ((m : ℂ) + 1) ^ 2 :=
    fun r _ ↦ n48_summable_Li2 (by rw [norm_mul, norm_pow, hξn, one_pow, mul_one]; exact hw)
  simp only [V210.Li2]
  rw [← Summable.tsum_finsetSum hs]
  have hterm : ∀ m : ℕ, ∑ r ∈ range N, (w * ξ ^ r) ^ (m + 1) / ((m : ℂ) + 1) ^ 2 =
      (if N ∣ (m + 1) then (N : ℂ) else 0) * (w ^ (m + 1) / ((m : ℂ) + 1) ^ 2) := fun m ↦ by
    rw [← hP (m + 1), Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_pow, ← pow_mul]; ring
  simp_rw [hterm]
  set f : ℕ → ℂ := fun m ↦ (if N ∣ (m + 1) then (N : ℂ) else 0) * (w ^ (m + 1) / ((m : ℂ) + 1) ^ 2)
  set i : ℕ → ℕ := fun j ↦ N * (j + 1) - 1
  have hi : Function.Injective i := fun a b h ↦ by
    simp only [i] at h
    have h1 : 1 ≤ N * (a + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h2 : 1 ≤ N * (b + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    have : N * (a + 1) = N * (b + 1) := by omega
    have := Nat.eq_of_mul_eq_mul_left hN this
    omega
  have hsupp : Function.support f ⊆ Set.range i := fun m hm ↦ by
    simp only [Function.mem_support, f] at hm
    by_cases hd : N ∣ (m + 1)
    · obtain ⟨k, hk⟩ := hd
      have hk0 : k ≠ 0 := by rintro rfl; omega
      exact ⟨k - 1, by simp only [i]; rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hk0)]; omega⟩
    · simp [hd] at hm
  rw [← hi.tsum_eq hsupp, ← tsum_div_const]
  refine tsum_congr fun j ↦ ?_
  simp only [f, i]
  have h1 : 1 ≤ N * (j + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hc : ((N * (j + 1) - 1 : ℕ) : ℂ) + 1 = N * ((j : ℂ) + 1) := by
    rw [Nat.cast_sub h1]; push_cast; ring
  rw [ite_eq_left (by rw [Nat.sub_add_cancel h1]; exact Dvd.intro _ rfl), Nat.sub_add_cancel h1, hc,
    ← pow_mul]
  have hj : (j : ℂ) + 1 ≠ 0 := V210.succ_ne j
  field_simp

lemma n48_prim_neg_one : n48_Prim 2 (-1) := fun k ↦ by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, zero_mul,
    pow_zero, one_mul]
  rcases Nat.even_or_odd k with hk | hk
  · rw [ite_eq_left (even_iff_two_dvd.1 hk), hk.neg_one_pow]; norm_num
  · rw [ite_eq_right (by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.2 hk), hk.neg_one_pow]
    norm_num

lemma n48_prim3 {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) : n48_Prim 3 ω := fun k ↦ by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, zero_mul,
    pow_zero, one_mul]
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 3 ∧ k = 3 * q + r :=
    ⟨k / 3, k % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod k 3).symm⟩
  have e : ∀ n : ℕ, ω ^ (n * (3 * q + r)) = ω ^ (n * r) := fun n ↦ by
    rw [show n * (3 * q + r) = 3 * (n * q) + n * r by ring, pow_add, pow_mul, hω3, one_pow,
      one_mul]
  have e1 : ω ^ (3 * q + r) = ω ^ r := by simpa using e 1
  rw [e 2, e1]
  interval_cases r
  · rw [ite_eq_left (Dvd.intro q (by ring))]; norm_num
  · rw [ite_eq_right (by omega)]; linear_combination hω
  · rw [ite_eq_right (by omega)]; linear_combination hω + ω * hω3

lemma n48_prim_om : n48_Prim 3 V216.om := n48_prim3 V216.om_sq_add

lemma n48_prim_om2 : n48_Prim 3 (V216.om ^ 2) := n48_prim3 (by
  linear_combination V216.om_sq_add + V216.om * V216.om_cube)

/-- The main term splits off: `log 1/(yw; ξQ)_∞ = Li₂(w^N)/(2N²τ) + LA`. -/
lemma n48_LP_eq {N : ℕ} (hN : 0 < N) {ξ w y τ : ℂ} (hP : n48_Prim N ξ) (hξ : ξ ^ N = 1)
    (hw : ‖w‖ ≤ 1) : n48_LP N ξ (y * w) τ = V210.Li2 (w ^ N) / (2 * N ^ 2 * τ) +
      n48_LA N ξ w y τ := by
  have hd := n48_Li2_dist hN hP hξ hw
  by_cases hτ : τ = 0
  · simp [n48_LP, n48_LA, hτ]
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have e : V210.Li2 (w ^ N) / (2 * N ^ 2 * τ) =
      ∑ r ∈ range N, V210.Li2 (w * ξ ^ r) / (2 * N * τ) := by
    rw [← Finset.sum_div, hd]; field_simp
  rw [e, n48_LP, n48_LA, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-! ### The integral on a line -/

/-- Lemma P261 (c) on the line `ℝ + iL`, `L > 0`, with the integrand
`e^{iũ/2}e^{−ũ²/(2τ)}/(c·e^{iũ}; ξQ)_∞` (the proof of `V189.gc_eq_integral_line'` in the base
`ξQ`). -/
theorem n48_Gx_line_aux {ξ c τ : ℂ} {L : ℝ} (hξ : ‖ξ‖ ≤ 1) (hc : ‖c‖ * Real.exp (-L) < 1)
    (hτ : 0 < τ.re) :
    V215.Gx ξ c τ = (2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) *
      ∫ v : ℝ, cexp (I * (v + L * I) / 2) * cexp (-(v + L * I) ^ 2 / (2 * τ)) *
        (∏' k : ℕ, (1 - c * cexp (I * (v + L * I)) * n48_q ξ τ ^ k))⁻¹ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  set Q := n48_q ξ τ
  set z := c * Real.exp (-L)
  have hQ : ‖Q‖ < 1 := n48_norm_q_lt hξ hτ
  have hz : ‖z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hc
  set B := Real.exp (‖Q‖ / (1 - ‖Q‖) ^ 2)
  have hw : ∀ v : ℝ, c * cexp (I * (v + L * I)) = z * cexp (I * v) := fun v ↦ by
    simp only [z]
    rw [Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
    congr 2; ring_nf; rw [I_sq]; push_cast; ring
  have hwn : ∀ v : ℝ, ‖z * cexp (I * v)‖ = ‖z‖ := fun v ↦ by
    rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hin : ∀ v : ℝ, (∏' k : ℕ, (1 - c * cexp (I * (v + L * I)) * Q ^ k))⁻¹ =
      ∑' n : ℕ, (z * cexp (I * v)) ^ n / pochQ Q n := fun v ↦ by
    have hz' : ‖z * cexp (I * v)‖ < 1 := by rw [hwn]; exact hz
    have hp := MockTheta.V210.hasProd_q hz' hQ
    simp_rw [hw v]
    rw [hp.tprod_eq]
    exact (hasSum_euler hQ hz' hp).tsum_eq.symm
  simp_rw [hin]
  set a : ℕ → ℂ := fun n ↦ c ^ n / pochQ Q n
  set F : ℕ → ℝ → ℂ := fun n v ↦ a n * cexp (-(1 / (2 * τ)) * v ^ 2 +
    (I * ((n : ℂ) + 1 / 2) - I * L / τ) * v + ((L : ℂ) ^ 2 / (2 * τ) - ((n : ℂ) + 1 / 2) * L))
  have hF : ∀ v : ℝ, cexp (I * (v + L * I) / 2) * cexp (-(v + L * I) ^ 2 / (2 * τ)) *
      ∑' n : ℕ, (z * cexp (I * v)) ^ n / pochQ Q n = ∑' n, F n v := fun v ↦ by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [F, a, z]
    rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, Complex.ofReal_exp, ← Complex.exp_nat_mul]
    rw [show ∀ x y w p : ℂ, cexp x * cexp y * (c ^ n * cexp w * cexp p / pochQ Q n) =
        c ^ n / pochQ Q n * cexp (x + y + w + p) from fun x y w p ↦ by
          simp only [Complex.exp_add]; ring]
    congr 2
    field_simp
    ring_nf
    rw [I_sq]; push_cast; ring
  simp_rw [hF]
  have hb : (-(1 / (2 * τ))).re < 0 := by
    have := MockTheta.V210.inv_re_pos hτ
    rw [neg_re, show 1 / (2 * τ) = (1 / 2 : ℂ) * (1 / τ) by field_simp, mul_re]
    simp only [div_ofNat_re, one_re, div_ofNat_im, one_im, zero_div, zero_mul, sub_zero]
    linarith
  have hFi : ∀ n, Integrable (F n) := fun n ↦
    (integrable_cexp_quadratic' hb _ _).const_mul (a n)
  set G : ℝ → ℂ := fun v ↦ cexp (-(1 / (2 * τ)) * v ^ 2 + (-(I * L / τ)) * v +
    (L : ℂ) ^ 2 / (2 * τ))
  have hnF : ∀ n v, ‖F n v‖ = ‖a n‖ * Real.exp (-((n + 1 / 2) * L)) * ‖G v‖ := fun n v ↦ by
    have e : F n v = a n * cexp (I * ((n : ℂ) + 1 / 2) * v - ((n : ℂ) + 1 / 2) * L) * G v := by
      simp only [F, G, mul_assoc, ← Complex.exp_add]; congr 2; ring
    rw [e, norm_mul, norm_mul, Complex.norm_exp]
    congr 3
    simp
  have ha : ∀ n, ‖a n‖ * Real.exp (-((n + 1 / 2) * L)) ≤
      B * Real.exp (-L / 2) * (‖c‖ * Real.exp (-L)) ^ n := fun n ↦ by
    simp only [a]; rw [div_eq_mul_inv, norm_mul, norm_pow]
    have h1 : Real.exp (-((n + 1 / 2) * L)) = Real.exp (-L / 2) * Real.exp (-L) ^ n := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    rw [h1]
    calc ‖c‖ ^ n * ‖(pochQ Q n)⁻¹‖ * (Real.exp (-L / 2) * Real.exp (-L) ^ n)
        ≤ ‖c‖ ^ n * B * (Real.exp (-L / 2) * Real.exp (-L) ^ n) := by
          gcongr; exact norm_inv_pochQ_le hQ n
      _ = B * Real.exp (-L / 2) * (‖c‖ * Real.exp (-L)) ^ n := by rw [mul_pow]; ring
  have hsa : Summable fun n ↦ ‖a n‖ * Real.exp (-((n + 1 / 2) * L)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) ha
      ((summable_geometric_of_lt_one (by positivity) hc).mul_left _)
  have hsum : Summable fun n ↦ ∫ v, ‖F n v‖ := by
    simp_rw [hnF, integral_const_mul]
    exact hsa.mul_right _
  rw [← integral_tsum_of_summable_integral_norm hFi hsum, V215.Gx, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [F]
  rw [integral_const_mul, mul_left_comm, gauss_line hτ n L]
  simp only [a, Q, n48_q]
  ring

/-- `e^{τ/8}e^{iu/2}e^{−u²/(2τ)} = e^{−(u − iτ/2)²/(2τ)}`. -/
lemma n48_exp_shift {τ : ℂ} (hτ : τ ≠ 0) (u : ℂ) :
    cexp (τ / 8) * (cexp (I * u / 2) * cexp (-u ^ 2 / (2 * τ))) =
      cexp (-(u - I * τ / 2) ^ 2 / (2 * τ)) := by
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  field_simp
  ring_nf
  rw [I_sq]; ring

/-- **Lemma P261 (c) on a line**: `G^ξ_c(τ) = (2πτ)^{−1/2}∫_ℝ G(s + iL) ds` for `L > 0`,
`|ξ|, |c| ≤ 1`, `Re τ > 0`, `G = n48_GN`. -/
theorem n48_Gx_line {ξ c τ : ℂ} {L : ℝ} (hξ : ‖ξ‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hτ : 0 < τ.re)
    (hL : 0 < L) :
    V215.Gx ξ c τ = (2 * π * τ) ^ (-(1 / 2 : ℂ)) * ∫ s : ℝ, n48_GN ξ c τ (s + L * I) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  rw [n48_Gx_line_aux hξ (calc ‖c‖ * Real.exp (-L) ≤ 1 * Real.exp (-L) := by gcongr
    _ < 1 := by rw [one_mul]; exact Real.exp_lt_one_iff.2 (by linarith)) hτ, mul_assoc,
    ← integral_const_mul]
  congr 2
  funext s
  rw [n48_GN, ← n48_exp_shift hτ0]
  ring

/-! ### The integrand as `e^{Φ/τ}` times an amplitude -/

/-- `G(u) = e^{Φ(u)/τ}·e^{τ/8 + iu/2 + LA}` where `|c·e^{iu}| ≤ 1`, `c·e^{iu} ≠ 1`. -/
theorem n48_GN_eq {N : ℕ} (hN : 0 < N) {ξ c τ u : ℂ} (hP : n48_Prim N ξ) (hξ : ξ ^ N = 1)
    (hτ : τ ∈ Sec) (hw : ‖c * cexp (I * u)‖ ≤ 1) (hw1 : c * cexp (I * u) ≠ 1) :
    n48_GN ξ c τ u = cexp (n48_Phi N (c ^ N) u / τ) *
      cexp (τ / 8 + I * u / 2 + n48_LA N ξ (c * cexp (I * u)) 1 τ) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by have := hτ.1; rw [h, Complex.zero_re] at this; linarith
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [n48_GN, n48_tprod_inv hN hξ hτ hw hw1, show c * cexp (I * u) = 1 * (c * cexp (I * u)) by
    ring, n48_LP_eq hN hP hξ hw, one_mul, mul_pow, ← Complex.exp_nat_mul,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [n48_Phi]
  field_simp
  ring_nf
  rw [I_sq]; ring

/-- On the line `ℝ + iτ/2`: `G(x + iτ/2) = e^{Φ(x)/τ}·e^{LA}` with `y = e^{−τ/2}`, `x` real. -/
theorem n48_GN_line {N : ℕ} (hN : 0 < N) {ξ c τ : ℂ} (hP : n48_Prim N ξ) (hξ : ξ ^ N = 1)
    (hτ : τ ∈ Sec) (hc : ‖c‖ = 1) (x : ℝ) :
    n48_GN ξ c τ (x + I * τ / 2) = cexp (n48_Phi N (c ^ N) x / τ) *
      cexp (n48_LA N ξ (c * cexp (I * x)) (cexp (-τ / 2)) τ) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by have := hτ.1; rw [h, Complex.zero_re] at this; linarith
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hwx : ‖c * cexp (I * x)‖ = 1 := by
    rw [norm_mul, hc, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hy : c * cexp (I * (x + I * τ / 2)) = cexp (-τ / 2) * (c * cexp (I * x)) := by
    rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring_nf; rw [I_sq]; ring
  have hyn : ‖cexp (-τ / 2) * (c * cexp (I * x))‖ < 1 := by
    rw [norm_mul, hwx, mul_one, Complex.norm_exp]
    exact Real.exp_lt_one_iff.2 (by simp; linarith [hτ.1])
  have hy1 : cexp (-τ / 2) * (c * cexp (I * x)) ≠ 1 := fun h ↦ by
    rw [h, norm_one] at hyn; exact lt_irrefl _ hyn
  rw [n48_GN, hy, n48_tprod_inv hN hξ hτ hyn.le hy1, n48_LP_eq hN hP hξ hwx.le, mul_pow,
    ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [n48_Phi]
  field_simp
  ring_nf

/-! ### Holomorphy of the integrand -/

lemma n48_differentiableOn_lq {Q : ℂ} (hQ : ‖Q‖ < 1) :
    DifferentiableOn ℂ (fun z ↦ ∑' m : ℕ, lqT z Q m) (Metric.ball 0 1) := by
  intro z0 hz0
  have hz0' : ‖z0‖ < 1 := by simpa using hz0
  set r := (‖z0‖ + 1) / 2
  have hr1 : r < 1 := by simp only [r]; linarith
  have hr0 : 0 ≤ r := by positivity
  have hd : DifferentiableOn ℂ (fun z ↦ ∑' m : ℕ, lqT z Q m) (Metric.ball 0 r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun m : ℕ ↦ r ^ (m + 1) / (1 - ‖Q‖))
      (((summable_geometric_of_lt_one hr0 hr1).mul_left (r / (1 - ‖Q‖))).congr
        fun m ↦ by rw [pow_succ]; ring) (fun m ↦ by
          have : ((m : ℂ) + 1) * (1 - Q ^ (m + 1)) ≠ 0 := mul_ne_zero
            (V210.succ_ne m) (fun h ↦ by
              have := norm_one_sub_pow_ge' hQ m; rw [h, norm_zero] at this; linarith)
          unfold lqT
          fun_prop (disch := exact this)) Metric.isOpen_ball fun m z hz ↦ ?_
    have hz' : ‖z‖ ≤ r := by simpa using (mem_ball_zero_iff.1 hz).le
    rw [lqT, norm_div, norm_pow, norm_mul]
    have h1 : (1 : ℝ) ≤ ‖(m : ℂ) + 1‖ := by
      rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      exact_mod_cast Nat.succ_pos m
    have h2 := norm_one_sub_pow_ge' hQ m
    have h3 : 0 < 1 - ‖Q‖ := by linarith
    rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) h3]
    calc ‖z‖ ^ (m + 1) * (1 - ‖Q‖) ≤ r ^ (m + 1) * (1 - ‖Q‖) := by gcongr
      _ ≤ r ^ (m + 1) * (‖(m : ℂ) + 1‖ * ‖1 - Q ^ (m + 1)‖) := by gcongr; nlinarith
  exact (hd z0 (by rw [mem_ball_zero_iff]; simp only [r]; linarith)).mono_of_mem_nhdsWithin
    (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (by
      rw [mem_ball_zero_iff]; simp only [r]; linarith)))

/-- `(w; q)_∞ = (1 − w)·exp(−Σ_m lqT(wq, q, m))` for `|wq| < 1`, `|q| < 1`. -/
lemma n48_tprod_eq {w q : ℂ} (hwq : ‖w * q‖ < 1) (hq : ‖q‖ < 1) :
    ∏' k : ℕ, (1 - w * q ^ k) = (1 - w) * cexp (-∑' m : ℕ, lqT (w * q) q m) := by
  have h := V210.hasProd_q hwq hq
  have h' : HasProd (fun k : ℕ ↦ 1 - w * q ^ k) ((1 - w * q ^ 0) *
      cexp (-∑' m : ℕ, (w * q) ^ (m + 1) / (((m : ℂ) + 1) * (1 - q ^ (m + 1))))) :=
    HasProd.zero_mul (f := fun k : ℕ ↦ 1 - w * q ^ k) (by
      convert h using 2; ring)
  rw [h'.tprod_eq, pow_zero, mul_one]
  rfl

/-- `G` is holomorphic where `|c·e^{iu}·ξQ| < 1` and `c·e^{iu} ≠ 1`. -/
theorem n48_differentiableAt_GN {ξ c τ u : ℂ} (hξ : ‖ξ‖ ≤ 1) (hτ : 0 < τ.re)
    (h1 : ‖c * cexp (I * u) * n48_q ξ τ‖ < 1) (h2 : c * cexp (I * u) ≠ 1) :
    DifferentiableAt ℂ (n48_GN ξ c τ) u := by
  have hq := n48_norm_q_lt hξ hτ
  have hτ0 : (2 : ℂ) * τ ≠ 0 := mul_ne_zero two_ne_zero fun h ↦ by simp [h] at hτ
  set q := n48_q ξ τ
  have hU : IsOpen {u : ℂ | ‖c * cexp (I * u) * q‖ < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have heq : ∀ᶠ u' in 𝓝 u, n48_GN ξ c τ u' = cexp (-(u' - I * τ / 2) ^ 2 / (2 * τ)) *
      ((1 - c * cexp (I * u')) * cexp (-∑' m : ℕ, lqT (c * cexp (I * u') * q) q m))⁻¹ := by
    filter_upwards [hU.mem_nhds h1] with u' hu'
    rw [n48_GN, n48_tprod_eq hu' hq]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
  have hb : c * cexp (I * u) * q ∈ Metric.ball (0 : ℂ) 1 := by rwa [mem_ball_zero_iff]
  have hL : DifferentiableAt ℂ (fun z ↦ ∑' m : ℕ, lqT z q m) (c * cexp (I * u) * q) :=
    (n48_differentiableOn_lq hq _ hb).differentiableAt (Metric.isOpen_ball.mem_nhds hb)
  have hL' : DifferentiableAt ℂ (fun u' ↦ ∑' m : ℕ, lqT (c * cexp (I * u') * q) q m) u :=
    DifferentiableAt.comp (g := fun z ↦ ∑' m : ℕ, lqT z q m) u hL (by fun_prop)
  have hne : (1 - c * cexp (I * u)) * cexp (-∑' m : ℕ, lqT (c * cexp (I * u) * q) q m) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.2 (Ne.symm h2)) (Complex.exp_ne_zero _)
  exact (by fun_prop : DifferentiableAt ℂ (fun u' ↦ cexp (-(u' - I * τ / 2) ^ 2 / (2 * τ))) u).mul
    (((differentiableAt_const _).sub (by fun_prop)).mul hL'.neg.cexp |>.inv hne)

/-! ### The amplitude coefficients and the two analytic inputs -/

/-- `Li_{1−n}`: `n48_Lc 0 x = −log(1 − x) = Li₁(x)` and `n48_Lc (n + 1) = Li_{−n}` (`Lneg n`). -/
def n48_Lc : ℕ → ℂ → ℂ
  | 0, x => -Complex.log (1 - x)
  | n + 1, x => Lneg n x

/-- The coefficient `γ(N, r, m)` of `Li_{1−m}(wξ^r)·τ^m` in the amplitude exponent `n48_LA`:
from `(Li₂(z_r) − Li₂(x))/(2Nτ)`, from `−½log(1 − z_r)` and from the Bernoulli terms
`B_{2k}(2Nτ)^{2k−1}Li_{2−2k}(z_r)/(2k)!`, with `z_r = x·e^{−2rτ}`, `x = wξ^r`. -/
def n48_gam (N r m : ℕ) : ℂ :=
  (-1) ^ (m + 1) * (2 * (r : ℂ)) ^ (m + 1) / (((m + 1).factorial : ℂ) * (2 * N)) +
    (-1) ^ m * (2 * (r : ℂ)) ^ m / (2 * (m.factorial : ℂ)) +
    ∑ k ∈ range ((m + 1) / 2), bc (k + 1) * (2 * (N : ℂ)) ^ (2 * k + 1) *
      ((-1) ^ (m - 2 * k - 1) * (2 * (r : ℂ)) ^ (m - 2 * k - 1) /
        ((m - 2 * k - 1).factorial : ℂ))

/-- `q_m(w) = Σ_{r<N} γ(N, r, m)·Li_{1−m}(wξ^r)`: the amplitude exponent is
`Σ_m q_m(w)τ^m + O(|τ|^M)`; `q₀(w) = Σ_r (r/N − ½)·log(1 − wξ^r)`. -/
def n48_qc (N : ℕ) (ξ w : ℂ) (m : ℕ) : ℂ := ∑ r ∈ range N, n48_gam N r m * n48_Lc m (w * ξ ^ r)

/-- The coefficients of `τ/8 + Σ_{m≥1} q_m(w)τ^m` (`0` at `m = 0`). -/
def n48_qe (N : ℕ) (ξ w : ℂ) (m : ℕ) : ℂ :=
  if m = 0 then 0 else n48_qc N ξ w m + if m = 1 then 1 / 8 else 0

/-- **The amplitude expansion** (v216 Lemma P260 (c), (d) with the exponential): uniformly for
`|w| ≤ 1` with `|1 − wξ^r| ≥ δ`, `e^{τ/8 + LA} = e^{q₀(w)}·Σ_{k<K} e_k(w)τ^k + O(|τ|^K)`,
`e_k = eRec q`, `q = n48_qe`. -/
def n48_AmpHyp (N : ℕ) (ξ : ℂ) (δ : ℝ) : Prop :=
  ∀ K : ℕ, ∃ ρ > 0, ∃ CK : ℝ, ∀ τ ∈ Sec, ‖τ‖ ≤ ρ → ∀ w : ℂ, ‖w‖ ≤ 1 →
    (∀ r < N, δ ≤ ‖1 - w * ξ ^ r‖) →
    ‖cexp (τ / 8 + n48_LA N ξ w 1 τ) -
      cexp (n48_qc N ξ w 0) * ∑ k ∈ range K, eRec (n48_qe N ξ w) k * τ ^ k‖ ≤ CK * ‖τ‖ ^ K

/-- **The amplitude on the line `ℝ + iτ/2`** is at most `B₀/|τ|^p` (the bound behind (★)). -/
def n48_AAHyp (N : ℕ) (ξ : ℂ) : Prop :=
  ∃ ρ > 0, ∃ B0 : ℝ, ∃ p : ℕ, ∀ τ ∈ Sec, ‖τ‖ ≤ ρ → ∀ c : ℂ, ‖c‖ = 1 → ∀ x : ℝ,
    ‖cexp (n48_LA N ξ (c * cexp (I * x)) (cexp (-τ / 2)) τ)‖ ≤ B0 / ‖τ‖ ^ p

lemma n48_differentiableAt_Lc {x : ℂ} (hx : 1 - x ∈ slitPlane) (n : ℕ) :
    DifferentiableAt ℂ (n48_Lc n) x := by
  have h1 : 1 - x ≠ 0 := slitPlane_ne_zero hx
  rcases n with _ | n
  · exact (((differentiableAt_const _).sub differentiableAt_id).clog hx).neg
  · change DifferentiableAt ℂ (Lneg n) x
    unfold Lneg
    fun_prop (disch := exact h1)

lemma n48_differentiableAt_qc (N : ℕ) {ξ w : ℂ} (hw : ∀ r < N, 1 - w * ξ ^ r ∈ slitPlane)
    (m : ℕ) : DifferentiableAt ℂ (fun w ↦ n48_qc N ξ w m) w := by
  unfold n48_qc
  refine DifferentiableAt.fun_sum fun r hr ↦ ?_
  have hm : DifferentiableAt ℂ (fun w : ℂ ↦ w * ξ ^ r) w := by fun_prop
  exact (differentiableAt_const _).mul
    (DifferentiableAt.comp (g := n48_Lc m) w
      (n48_differentiableAt_Lc (hw r (Finset.mem_range.1 hr)) m) hm)

lemma n48_differentiableAt_qe (N : ℕ) {ξ w : ℂ} (hw : ∀ r < N, 1 - w * ξ ^ r ∈ slitPlane)
    (m : ℕ) : DifferentiableAt ℂ (fun w ↦ n48_qe N ξ w m) w := by
  unfold n48_qe
  split_ifs
  · exact differentiableAt_const _
  · exact (n48_differentiableAt_qc N hw m).add (differentiableAt_const _)
  · exact (n48_differentiableAt_qc N hw m).add (differentiableAt_const _)

lemma n48_differentiableAt_eRec (N : ℕ) {ξ w : ℂ} (hw : ∀ r < N, 1 - w * ξ ^ r ∈ slitPlane)
    (k : ℕ) : DifferentiableAt ℂ (fun w ↦ eRec (n48_qe N ξ w) k) w :=
  differentiableAt_eRec (fun m ↦ n48_differentiableAt_qe N hw m) k

end MockTheta.N48
