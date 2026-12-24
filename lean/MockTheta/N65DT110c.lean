module

public import MockTheta.N65DT110b
import Mathlib.Tactic

/-!
# v102 Theorem 110 (c), `k = 2`: the residues of the integrand are the terms of `F₁(2, ℓ; 1/Q)`

The integrand `−½(Q)∞³θ(t²)/θ(t)²·𝒦_{2,ℓ}(t)` has at `t = Q^{n+1}` the residue
`Q^{−n(n+1)}(Q)ₙ·H_n(2, ℓ; 0; 1/Q)`, `H_n(2, ℓ; 0; q) = Σ_{m≤n} q^{m²+m}[n − m + c₁; n − m]_q`,
`c₁ = 2m + χ` (`n65d_H2`, `n65d_residue`): the terms `m > n` of `𝒦_{2,ℓ}` vanish at `Q^{n+1}`
(the factor `(Q/t; Q)_m`), the series converges uniformly near `Q^{n+1}` (`n65d_Kt_bound`), and the
residue of `θ(t²)/θ(t)²` comes from that of `Φ₀` (`n60g_residue`).
-/

@[expose] public section

open Complex Filter Topology Finset Metric QSeries.Analytic QSeries.AppellLerch MockTheta.N60
open scoped Real

noncomputable section

namespace MockTheta.N65

variable {q : ℂ}

/-- `H_n(2, ℓ; 0; x) = Σ_{m≤n} x^{m²+m}[n + m + χ; n − m]_x`, the Gaussian binomial written as
`(x; x)_{n+m+χ}/((x; x)_{n−m}(x; x)_{2m+χ})` (used at `x = 1/Q`). -/
def n65d_H2 (x : ℂ) (χ n : ℕ) : ℂ :=
  ∑ m ∈ range (n + 1), x ^ (m ^ 2 + m) * qPochhammer x x (n + m + χ) /
    (qPochhammer x x (n - m) * qPochhammer x x (2 * m + χ))

lemma n65d_choose_add (a b : ℕ) :
    (a + b + 1).choose 2 = (a + 1).choose 2 + (b + 1).choose 2 + a * b := by
  have h1 := QSeries.Identities.two_mul_choose_succ_two (a + b)
  have h2 := QSeries.Identities.two_mul_choose_succ_two a
  have h3 := QSeries.Identities.two_mul_choose_succ_two b
  nlinarith [h1, h2, h3]

lemma n65d_neg_one_sq (m : ℕ) : (-1 : ℂ) ^ m * (-1) ^ m = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

/-- `(Q⁻¹; Q⁻¹)_N·Q^{N(N+1)/2} = (−1)^N(Q; Q)_N`. -/
lemma n65d_poch_inv (hq0 : q ≠ 0) (N : ℕ) :
    qPochhammer q⁻¹ q⁻¹ N * q ^ (N + 1).choose 2 = (-1) ^ N * qPochhammer q q N := by
  induction N with
  | zero => simp [qPochhammer]
  | succ N ih =>
    have hc : (N + 1 + 1).choose 2 = (N + 1).choose 2 + (N + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
    rw [qPochhammer_succ', qPochhammer_succ' (a := q), hc, pow_add]
    have : q ^ (N + 1) ≠ 0 := pow_ne_zero _ hq0
    calc qPochhammer q⁻¹ q⁻¹ N * (1 - q⁻¹ * q⁻¹ ^ N) * (q ^ (N + 1).choose 2 * q ^ (N + 1))
        = (qPochhammer q⁻¹ q⁻¹ N * q ^ (N + 1).choose 2) * ((1 - q⁻¹ * q⁻¹ ^ N) * q ^ (N + 1)) := by
          ring
      _ = (-1) ^ N * qPochhammer q q N * (-(1 - q * q ^ N)) := by
          rw [ih]; congr 1; rw [inv_pow]; field_simp; ring
      _ = _ := by ring

/-- `[k + B; k]_{1/Q} = Q^{−kB}[k + B; k]_Q`. -/
lemma n65d_gauss_inv (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (k B : ℕ) :
    qPochhammer q⁻¹ q⁻¹ (k + B) / (qPochhammer q⁻¹ q⁻¹ k * qPochhammer q⁻¹ q⁻¹ B) =
      (q ^ (k * B))⁻¹ * (qPochhammer q q (k + B) / (qPochhammer q q k * qPochhammer q q B)) := by
  have hP : ∀ N, qPochhammer q q N ≠ 0 := fun N ↦ by
    have := n65d_norm_poch_ge hq N
    intro h0; rw [h0, norm_zero] at this
    exact absurd this (not_le.mpr (n65d_rpos hq0 hq))
  have hI : ∀ N, qPochhammer q⁻¹ q⁻¹ N = (-1) ^ N * qPochhammer q q N / q ^ (N + 1).choose 2 :=
    fun N ↦ by rw [← n65d_poch_inv hq0 N]; field_simp
  rw [hI, hI, hI, n65d_choose_add, pow_add, pow_add, pow_add]
  have := hP k; have := hP B; have := hP (k + B)
  have h1 : (-1 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2 : (-1 : ℂ) ^ B ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

/-- `(Q^{−(m+k)}; Q)_m(Q; Q)_k·Q^{C(m+k+1,2)} = (−1)ᵐ(Q; Q)_{m+k}·Q^{C(k+1,2)}`. -/
lemma n65d_poch_neg (hq0 : q ≠ 0) (k m : ℕ) :
    qPochhammer ((q ^ (m + k))⁻¹) q m * qPochhammer q q k * q ^ (m + k + 1).choose 2 =
      (-1) ^ m * qPochhammer q q (m + k) * q ^ (k + 1).choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hc : (m + 1 + k + 1).choose 2 = (m + k + 1).choose 2 + (m + k + 1) := by
      rw [show m + 1 + k + 1 = m + k + 1 + 1 by ring, Nat.choose_succ_succ, Nat.choose_one_right]
      ring
    have hs : (q ^ (m + 1 + k))⁻¹ * q = (q ^ (m + k))⁻¹ := by
      rw [show m + 1 + k = m + k + 1 by ring, pow_succ]; field_simp
    rw [show m + 1 + k = m + k + 1 by ring] at hs hc ⊢
    rw [qPochhammer_succ, hs, hc, pow_add q ((m + k + 1).choose 2) (m + k + 1),
      qPochhammer_succ' (a := q) (n := m + k)]
    have : q ^ (m + k + 1) ≠ 0 := pow_ne_zero _ hq0
    calc (1 - (q ^ (m + k + 1))⁻¹) * qPochhammer (q ^ (m + k))⁻¹ q m * qPochhammer q q k *
          (q ^ (m + k + 1).choose 2 * q ^ (m + k + 1))
        = (qPochhammer (q ^ (m + k))⁻¹ q m * qPochhammer q q k * q ^ (m + k + 1).choose 2) *
          ((1 - (q ^ (m + k + 1))⁻¹) * q ^ (m + k + 1)) := by ring
      _ = (-1) ^ m * qPochhammer q q (m + k) * q ^ (k + 1).choose 2 *
          (-(1 - q * q ^ (m + k))) := by
          rw [ih]; congr 1; rw [← pow_succ']; field_simp; ring
      _ = _ := by ring

lemma n65d_poch_ne (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) : qPochhammer q q N ≠ 0 := by
  have := n65d_norm_poch_ge hq N
  intro h0; rw [h0, norm_zero] at this
  exact absurd this (not_le.mpr (n65d_rpos hq0 hq))

/-- At `t₀ = Q^{n+1}`, `m ≤ n`: `(t₀; Q)∞·𝒦_m(t₀) = Q^{−m²−m}[n + m + χ; n − m]_{1/Q}`. -/
lemma n65d_term_at (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (χ m k : ℕ) :
    qPochhammerInf (q ^ (m + k + 1)) q * n65d_Kt q χ m (q ^ (m + k + 1)) =
      q⁻¹ ^ (m ^ 2 + m) * qPochhammer q⁻¹ q⁻¹ (m + k + m + χ) /
        (qPochhammer q⁻¹ q⁻¹ (m + k - m) * qPochhammer q⁻¹ q⁻¹ (2 * m + χ)) := by
  have hn : ‖q ^ (m + k + 1) * q ^ (m + χ)‖ < 1 := by
    rw [norm_mul, norm_pow, norm_pow, ← pow_add]
    exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
  have hD := n65d_tinf_ne hq hn
  have hP : ∀ N, qPochhammer q q N ≠ 0 := n65d_poch_ne hq0 hq
  have h1 := qPochhammerInf_eq_qPochhammer_mul (q ^ (m + k + 1)) hq (m + χ)
  have hT : qPochhammer (q ^ (m + k + 1)) q (m + χ) =
      qPochhammer q q (m + k + m + χ) / qPochhammer q q (m + k) := by
    have := qPochhammer_add' (a := q) (q := q) (m + k) (m + χ)
    rw [eq_div_iff (hP _), show m + k + m + χ = m + k + (m + χ) by ring, this,
      show q * q ^ (m + k) = q ^ (m + k + 1) by rw [← pow_succ']]
    ring
  have hX : qPochhammer (q / q ^ (m + k + 1)) q m = (-1) ^ m * qPochhammer q q (m + k) /
      (qPochhammer q q k * q ^ (m + 1).choose 2 * q ^ (m * k)) := by
    have h := n65d_poch_neg hq0 k m
    rw [n65d_choose_add m k, pow_add q ((m + 1).choose 2 + (k + 1).choose 2) (m * k),
      pow_add q ((m + 1).choose 2) ((k + 1).choose 2)] at h
    have hq1 : q / q ^ (m + k + 1) = (q ^ (m + k))⁻¹ := by
      rw [pow_succ]; field_simp
    rw [hq1, eq_div_iff (by have := hP k; positivity)]
    have : q ^ (k + 1).choose 2 ≠ 0 := pow_ne_zero _ hq0
    apply mul_right_cancel₀ this
    linear_combination h
  have ht : (q ^ (m + k + 1)) ^ (-((m : ℤ) + χ)) = (q ^ ((m + k + 1) * (m + χ)))⁻¹ := by
    rw [show -((m : ℤ) + χ) = -((m + χ : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      ← pow_mul]
  rw [show m + k - m = k by omega, show m + k + m + χ = k + (2 * m + χ) by ring,
    mul_div_assoc, n65d_gauss_inv hq0 hq, ← show m + k + m + χ = k + (2 * m + χ) by ring]
  simp only [n65d_Kt]
  rw [h1, hT, hX, ht]
  have := hP (m + k); have := hP k; have := hP (2 * m + χ)
  have hs := n65d_neg_one_sq m
  rw [inv_pow]
  field_simp
  ring_nf
  have hs2 : (-1 : ℂ) ^ (m * 2) = 1 := by rw [pow_mul']; norm_num
  rw [hs2]
  ring
/-- `𝒦_m(Q^{n+1}) = 0` for `m > n`. -/
lemma n65d_Kt_zero {χ m n : ℕ} (hmn : n < m) (hq0 : q ≠ 0) :
    n65d_Kt q χ m (q ^ (n + 1)) = 0 := by
  have h : qPochhammer (q / q ^ (n + 1)) q m = 0 := by
    rw [qPochhammer]
    refine prod_eq_zero (i := n) (mem_range.mpr hmn) ?_
    have : q ^ (n + 1) ≠ 0 := pow_ne_zero _ hq0
    rw [pow_succ]; field_simp; ring
  simp [n65d_Kt, h]

/-- `𝒦_{2,ℓ}` is continuous at every `t₀` with `0 < |t₀| < 1`. -/
lemma n65d_K_contAt (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (χ : ℕ) {t₀ : ℂ} (h0 : t₀ ≠ 0)
    (h1 : ‖t₀‖ < 1) : ContinuousAt (n65d_K q χ) t₀ := by
  have hp := norm_pos_iff.mpr h0
  set δ := min (‖t₀‖ / 2) ((1 - ‖t₀‖) / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by linarith)
  have hρ₁ : 0 < ‖t₀‖ / 2 := by positivity
  have hρ₂ : (1 + ‖t₀‖) / 2 < 1 := by linarith
  have hball : ∀ t ∈ closedBall t₀ δ, ‖t₀‖ / 2 ≤ ‖t‖ ∧ ‖t‖ ≤ (1 + ‖t₀‖) / 2 := by
    intro t ht
    have hd : ‖t - t₀‖ ≤ δ := by rwa [mem_closedBall, dist_eq_norm] at ht
    have hδ1 : δ ≤ ‖t₀‖ / 2 := min_le_left _ _
    have hδ2 : δ ≤ (1 - ‖t₀‖) / 2 := min_le_right _ _
    have a1 := norm_sub_norm_le t₀ t
    have a2 := norm_sub_norm_le t t₀
    rw [norm_sub_rev] at a1
    constructor <;> linarith
  have hc : ContinuousOn (n65d_K q χ) (closedBall t₀ δ) := by
    refine continuousOn_tsum (fun m t ht ↦ ?_) (n65d_summable_KB hq0 hq hρ₁ χ ((1 + ‖t₀‖) / 2))
      fun m t ht ↦ n65d_Kt_bound hq0 hq hρ₁ hρ₂ χ m (hball t ht).1 (hball t ht).2
    have := hball t ht
    have ht0 : t ≠ 0 := norm_pos_iff.mp (hρ₁.trans_le this.1)
    exact (n65d_Kt_contAt hq χ m ht0 (this.2.trans_lt hρ₂)).continuousWithinAt
  exact hc.continuousAt (closedBall_mem_nhds t₀ hδ)

/-- `(t₀; Q)∞·𝒦_{2,ℓ}(t₀) = H_n(2, ℓ; 0; 1/Q)` at `t₀ = Q^{n+1}`. -/
lemma n65d_K_at (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (χ n : ℕ) :
    qPochhammerInf (q ^ (n + 1)) q * n65d_K q χ (q ^ (n + 1)) = n65d_H2 q⁻¹ χ n := by
  rw [n65d_K, tsum_eq_sum (s := range (n + 1)) fun m hm ↦
    n65d_Kt_zero (by simpa using hm) hq0, mul_sum, n65d_H2]
  refine sum_congr rfl fun m hm ↦ ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (mem_range.mp hm))
  exact n65d_term_at hq0 hq χ m k

/-- **Theorem 110 (c), the residues**: the integrand `−½(Q)∞³θ(t²)/θ(t)²·𝒦_{2,ℓ}(t)` has at
`t = Q^{n+1}` the residue `Q^{−n(n+1)}(Q)ₙ·H_n(2, ℓ; 0; 1/Q)`, the `n`-th term of
`F₁(2, ℓ; 1/Q)`. -/
theorem n65d_residue (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (χ n : ℕ) :
    Tendsto (fun t ↦ (t - q ^ (n + 1)) *
        (-(1 / 2) * qPochhammerInf q q ^ 3 * (n65d_kq q t * n65d_K q χ t)))
      (𝓝[≠] (q ^ (n + 1)))
      (𝓝 (q ^ (-((n : ℤ) * (n + 1))) * qPochhammer q q n * n65d_H2 q⁻¹ χ n)) := by
  set t₀ := q ^ (n + 1)
  have hQ := n65d_qinf_ne hq
  have ht₀ : ‖t₀‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
  have ht₀0 : t₀ ≠ 0 := pow_ne_zero _ hq0
  have hres := n60g_residue hq0 hq 0 n
  have hcont : Tendsto (fun t ↦ qPochhammerInf t q) (𝓝[≠] t₀) (𝓝 (qPochhammerInf t₀ q)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((differentiable_qPochhammerInf hq).continuous.tendsto t₀)
  have hK : Tendsto (n65d_K q χ) (𝓝[≠] t₀) (𝓝 (n65d_K q χ t₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (n65d_K_contAt hq0 hq χ ht₀0 ht₀).tendsto
  have hev : ∀ᶠ t in 𝓝[≠] t₀, ‖t‖ < 1 :=
    eventually_nhdsWithin_of_eventually_nhds
      ((isOpen_lt continuous_norm continuous_const).mem_nhds ht₀)
  have hlim := ((hres.mul hcont).mul hK).const_mul (-(1 / 2) * qPochhammerInf q q ^ 3 *
    (-2 / qPochhammerInf q q ^ 3))
  have hval : -(1 / 2) * qPochhammerInf q q ^ 3 * (-2 / qPochhammerInf q q ^ 3) *
      (q ^ ((0 : ℤ) * n) * q ^ (-((n : ℤ) * (n + 1))) * qPochhammer q q n *
        qPochhammerInf t₀ q * n65d_K q χ t₀) =
      q ^ (-((n : ℤ) * (n + 1))) * qPochhammer q q n * n65d_H2 q⁻¹ χ n := by
    rw [← n65d_K_at hq0 hq χ n]
    simp only [zero_mul, zpow_zero, one_mul]
    field_simp
    rfl
  rw [← hval]
  refine Tendsto.congr' ?_ hlim
  filter_upwards [hev] with t ht
  have hT := n65d_tinf_ne hq ht
  simp only [n60g_Phi, n65d_kq, neg_zero, zpow_zero, mul_one]
  field_simp
  rw [show t₀ = q ^ (n + 1) from rfl]
  ring

end MockTheta.N65
