module

public import MockTheta.N48Amp
import Mathlib.Tactic

/-!
# v216 Lemma P260: the product in the base `ξQ`, whole

For a primitive `N`-th root of unity `ξ`, `τ ∈ 𝒮`, `Q = e^{−2τ}` and `z_r = w·(ξQ)^r`:

* (a) `(w; ξQ)_∞ = Π_{r<N} (z_r; Q^N)_∞` (`n52_p260_a`, from `N48.n48_hasProd` and the product
  form of Lemma P185 (b) of v189 for each pair `(z_r, Nτ)`);
* (b) `1/(w; ξQ)_∞ = exp Σ_r [Li₂(z_r)/(2Nτ) − ½log(1 − z_r) + R(z_r, Nτ)]` (`N48.n48_tprod_inv`)
  and `|R(z_r, Nτ)| ≤ 256N/3` for `|w| ≤ e^{−t/2}`, `t ≤ 2` (`n52_p260_Rbound`, from the bound
  `|R(z, τ)| ≤ (16/3)|τ|/|1 − z|` of Lemma P185 (b) and `|1 − z_r| ≥ 1 − e^{−t/2} ≥ t/4`);
* (c) the Bernoulli expansion of `R(z_r, Nτ)` (Lemma P191 of v190 for `(z_r, Nτ)`);
* (d) the uniform Taylor expansion of `Li_n(z_r)` in `ε = 2rτ` (`N48.n48_aTaylor`), and the
  main term `Σ_r Li₂(z_r)/(2Nτ) = Li₂(w^N)/(2N²τ) + Σ_r (r/N)log(1 − wξ^r) + O(|τ|)`
  (`n52_p260_main`, with `N48.n48_Li2_dist`).
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section

namespace MockTheta.N52

open MockTheta.V189 MockTheta.V190 MockTheta.N48

/-! ### (a) -/

/-- (a) `(w; ξQ)_∞ = Π_{r<N} (z_r; Q^N)_∞`. -/
theorem n52_p260_a {N : ℕ} (hN : 0 < N) {ξ τ w : ℂ} (hξ : ξ ^ N = 1) (hτ : τ ∈ Sec)
    (hw : ‖w‖ ≤ 1) (hw1 : w ≠ 1) :
    ∏' k : ℕ, (1 - w * n48_q ξ τ ^ k) =
      ∏ r ∈ range N, ∏' j : ℕ, (1 - n48_z ξ w τ r * cexp (-2 * ((N : ℂ) * τ)) ^ j) := by
  have hξn : ‖ξ‖ = 1 := n48_norm_xi hN hξ
  have hSN := n48_Sec_nat hN hτ
  rw [(n48_hasProd hN hξ hτ hw hw1).tprod_eq, n48_LP, ← Finset.sum_neg_distrib,
    Complex.exp_sum]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [((lemmaP185_b hSN).2.1 _ (n48_norm_z_le hξn.le hτ.1 hw r)
    (n48_z_ne_one hξn.le hτ.1 hw hw1 r)).2.tprod_eq]
  congr 1
  ring

/-! ### (b): the bound for `R` -/

/-- (b) `|R(z_r, Nτ)| ≤ 256N/3` for `|w| ≤ e^{−t/2}`, `t = Re τ ≤ 2`. -/
theorem n52_p260_Rbound {N : ℕ} (hN : 0 < N) {ξ τ w : ℂ} (hξ : ξ ^ N = 1) (hτ : τ ∈ Sec)
    (ht2 : τ.re ≤ 2) (hw : ‖w‖ ≤ Real.exp (-(τ.re / 2))) (r : ℕ) :
    ‖Rrem (n48_z ξ w τ r) ((N : ℂ) * τ)‖ ≤ 256 / 3 * N := by
  have hξn : ‖ξ‖ = 1 := n48_norm_xi hN hξ
  set t := τ.re with htdef
  have ht : 0 < t := hτ.1
  have hw1 : ‖w‖ ≤ 1 := hw.trans (Real.exp_le_one_iff.2 (by linarith))
  set z := n48_z ξ w τ r with hzdef
  have hz : ‖z‖ ≤ Real.exp (-(t / 2)) := by
    simp only [z, n48_z, norm_mul, norm_pow]
    have hq : ‖n48_q ξ τ‖ ^ r ≤ 1 := pow_le_one₀ (norm_nonneg _) (n48_norm_q_lt hξn.le ht).le
    calc ‖w‖ * ‖n48_q ξ τ‖ ^ r ≤ Real.exp (-(t / 2)) * 1 := by gcongr
      _ = _ := mul_one _
  have h1z : t / 4 ≤ ‖1 - z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one] at h
    have := one_sub_exp_neg_ge (L := t / 2) (by linarith) (by linarith)
    linarith
  have h1z0 : 0 < ‖1 - z‖ := lt_of_lt_of_le (by positivity) h1z
  have hz1 : z ≠ 1 := fun h ↦ by rw [h, sub_self, norm_zero] at h1z0; exact lt_irrefl _ h1z0
  have hR := (lemmaP185_b (n48_Sec_nat hN hτ)).2.2.2 z (hz.trans
    (Real.exp_le_one_iff.2 (by linarith))) hz1
  have hNt : ‖(N : ℂ) * τ‖ ≤ N * (4 * t) := by
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_le_four_re hτ) (Nat.cast_nonneg _)
  calc ‖Rrem z ((N : ℂ) * τ)‖ ≤ 16 / 3 * ‖(N : ℂ) * τ‖ / ‖1 - z‖ := hR
    _ ≤ 16 / 3 * (N * (4 * t)) / (t / 4) := by gcongr
    _ = 256 / 3 * N := by field_simp; ring

/-! ### (c) -/

/-- (c) `R(z_r, Nτ) = Σ_{k=1}^{K−1} B_{2k}(2Nτ)^{2k−1}Li_{2−2k}(z_r)/(2k)! + R_K(z_r, Nτ)` with
`|R_K(z_r, Nτ)| ≤ C|τ|^{2K−1}/δ₀^{2K−1}`, `C = CP191 K·N^{2K−1}`. -/
theorem n52_p260_c {N : ℕ} (hN : 0 < N) {ξ τ w : ℂ} (hξ : ξ ^ N = 1) (hτ : τ ∈ Sec)
    {K : ℕ} (hK : 1 ≤ K) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hw : ‖w‖ ≤ 1) {r : ℕ}
    (hr : δ₀ ≤ ‖1 - n48_z ξ w τ r‖) :
    Rrem (n48_z ξ w τ r) ((N : ℂ) * τ) =
        ∑ j ∈ range (K - 1), bc (j + 1) * (2 * ((N : ℂ) * τ)) ^ (2 * j + 1) *
          Lneg (2 * j) (n48_z ξ w τ r) + RK K (n48_z ξ w τ r) ((N : ℂ) * τ) ∧
      ‖RK K (n48_z ξ w τ r) ((N : ℂ) * τ)‖ ≤
        CP191 K * (N : ℝ) ^ (2 * K - 1) * ‖τ‖ ^ (2 * K - 1) / δ₀ ^ (2 * K - 1) := by
  have hξn : ‖ξ‖ = 1 := n48_norm_xi hN hξ
  refine ⟨by rw [RK]; ring, ?_⟩
  have h := (lemmaP191 hK (n48_Sec_nat hN hτ)).2.2.2 δ₀ hδ₀ _
    (n48_norm_z_le hξn.le hτ.1 hw r) hr
  rw [norm_mul, Complex.norm_natCast, mul_pow] at h
  calc _ ≤ _ := h
    _ = _ := by ring

/-! ### (d) -/

/-- (d) Uniformly for `|w| ≤ 1` with `|1 − wξ^r| ≥ 2δ₀` (`r < N`) and `|τ| ≤ δ₀/(8N)`:
`|1 − z_r| ≥ δ₀` and `Li_n(z_r) = Σ_{j<J} Li_{n−j}(wξ^r)(−2rτ)^j/j! + O(|τ|^J)`, where
`Li_{2−m} = n48_aF m` (`Li₂` continued to `ℂ ∖ [1, ∞)`, `Li₁ = −log(1 − ·)`, `Li_{−n}`). -/
theorem n52_p260_d {N : ℕ} (hN : 0 < N) {ξ : ℂ} (hξ : ξ ^ N = 1) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hδ₁ : δ₀ ≤ 1) (m J : ℕ) :
    ∃ C : ℝ, ∀ τ : ℂ, ‖τ‖ ≤ δ₀ / (8 * N) → ∀ w : ℂ, ‖w‖ ≤ 1 →
      (∀ r < N, 2 * δ₀ ≤ ‖1 - w * ξ ^ r‖) → ∀ r < N,
        δ₀ ≤ ‖1 - n48_z ξ w τ r‖ ∧
        ‖n48_aF m (n48_z ξ w τ r) - ∑ j ∈ range J,
          n48_aF (m + j) (w * ξ ^ r) * (-(2 * r * τ)) ^ j / j.factorial‖ ≤ C * ‖τ‖ ^ J := by
  have hδ : 0 < 2 * δ₀ := by linarith
  obtain ⟨B, hB0, hB⟩ := n48_aTaylor hδ m
  have hR : n48_aR (2 * δ₀) = δ₀ / 2 := by
    rw [n48_aR, min_eq_right (by linarith)]; ring
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨2 * B * (4 * N / δ₀) ^ J, fun τ hτ w hw hδw r hr ↦ ?_⟩
  have hx := n48_aMemS hN hξ hw hδw hr
  have hrN : (r : ℝ) ≤ N := by exact_mod_cast hr.le
  have he : ‖2 * (r : ℂ) * τ‖ ≤ 2 * N * ‖τ‖ := by
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_ofNat]
    gcongr
  have he2 : 2 * N * ‖τ‖ ≤ δ₀ / 4 := by
    rw [le_div_iff₀ (by positivity)] at hτ
    nlinarith
  have hz : n48_z ξ w τ r = w * ξ ^ r * cexp (-(2 * r * τ)) := by
    rw [← n48_aZ, one_mul]
  have hmem := n48_aMem hδ hx (e := 2 * r * τ) (by rw [hR]; linarith)
  refine ⟨by rw [hz]; linarith [hmem.2], ?_⟩
  have h := hB _ hx (2 * r * τ) (by rw [hR]; linarith) J
  rw [hR] at h
  have hs : ∑ j ∈ range J, n48_aF (m + j) (w * ξ ^ r) * (-(2 * r * τ)) ^ j / j.factorial =
      ∑ j ∈ range J, (-1) ^ j * n48_aF (m + j) (w * ξ ^ r) / j.factorial *
        (2 * r * τ) ^ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [neg_pow]; ring
  rw [hz, hs]
  refine h.trans ?_
  have hq : ‖2 * (r : ℂ) * τ‖ / (δ₀ / 2) ≤ 4 * N / δ₀ * ‖τ‖ := by
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ 2 * N * ‖τ‖ := he
      _ = _ := by field_simp; ring
  calc 2 * B * (‖2 * (r : ℂ) * τ‖ / (δ₀ / 2)) ^ J ≤ 2 * B * (4 * N / δ₀ * ‖τ‖) ^ J := by
        gcongr
    _ = _ := by rw [mul_pow]; ring

/-- (d), the main term: `Σ_r Li₂(z_r)/(2Nτ) = Li₂(w^N)/(2N²τ) + Σ_r (r/N)·log(1 − wξ^r) +
O(|τ|)` for a primitive `ξ`, `τ ∈ 𝒮`, `|τ| ≤ δ₀/(8N)`, `|w| ≤ 1`, `|1 − wξ^r| ≥ 2δ₀`. -/
theorem n52_p260_main {N : ℕ} (hN : 0 < N) {ξ : ℂ} (hP : n48_Prim N ξ) (hξ : ξ ^ N = 1)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : δ₀ ≤ 1) :
    ∃ C : ℝ, ∀ τ ∈ Sec, ‖τ‖ ≤ δ₀ / (8 * N) → ∀ w : ℂ, ‖w‖ ≤ 1 →
      (∀ r < N, 2 * δ₀ ≤ ‖1 - w * ξ ^ r‖) →
      ‖∑ r ∈ range N, V210.Li2 (n48_z ξ w τ r) / (2 * N * τ) -
        (V210.Li2 (w ^ N) / (2 * N ^ 2 * τ) +
          ∑ r ∈ range N, (r / N : ℂ) * Complex.log (1 - w * ξ ^ r))‖ ≤ C * ‖τ‖ := by
  obtain ⟨C, hC⟩ := n52_p260_d hN hξ hδ₀ hδ₁ 0 2
  have hξn : ‖ξ‖ = 1 := n48_norm_xi hN hξ
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨C / 2, fun τ hτ hτs w hw hδw ↦ ?_⟩
  have hτ0 : τ ≠ 0 := fun h ↦ by have := hτ.1; rw [h, zero_re] at this; exact lt_irrefl _ this
  have hτn : 0 < ‖τ‖ := norm_pos_iff.2 hτ0
  have hx1 : ∀ r < N, ‖w * ξ ^ r‖ ≤ 1 := fun r _ ↦ by
    rw [norm_mul, norm_pow, hξn, one_pow, mul_one]; exact hw
  have hxne : ∀ r < N, w * ξ ^ r ≠ 1 := fun r hr h ↦ by
    have := hδw r hr; rw [h, sub_self, norm_zero] at this; linarith
  have hdist := n48_Li2_dist hN hP hξ hw
  -- each term
  have hterm : ∀ r ∈ range N,
      ‖V210.Li2 (n48_z ξ w τ r) / (2 * N * τ) -
        (V210.Li2 (w * ξ ^ r) / (2 * N * τ) + (r / N : ℂ) * Complex.log (1 - w * ξ ^ r))‖ ≤
        C * ‖τ‖ ^ 2 / (2 * N * ‖τ‖) := fun r hr ↦ by
    have hr' := mem_range.1 hr
    obtain ⟨h1, h2⟩ := hC τ hτs w hw hδw r hr'
    have hz1 : n48_z ξ w τ r ≠ 1 := fun h ↦ by
      rw [h, sub_self, norm_zero] at h1; linarith
    have hzn := n48_norm_z_le hξn.le hτ.1 hw r
    rw [n48_aF, Li2c_eq_Li2 hzn hz1] at h2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h2
    rw [n48_aF, Li2c_eq_Li2 (hx1 r hr') (hxne r hr'), n48_aF_succ, n48_Lc] at h2
    have e : V210.Li2 (n48_z ξ w τ r) / (2 * N * τ) -
        (V210.Li2 (w * ξ ^ r) / (2 * N * τ) + (r / N : ℂ) * Complex.log (1 - w * ξ ^ r)) =
        (V210.Li2 (n48_z ξ w τ r) -
          (V210.Li2 (w * ξ ^ r) * (-(2 * r * τ)) ^ 0 / (Nat.factorial 0 : ℕ) +
            -Complex.log (1 - w * ξ ^ r) * (-(2 * r * τ)) ^ 1 / (Nat.factorial 1 : ℕ))) /
          (2 * N * τ) := by
      field_simp; ring
    rw [e, norm_div]
    have hden : ‖(2 : ℂ) * N * τ‖ = 2 * N * ‖τ‖ := by
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_ofNat]
    rw [hden]
    gcongr
  have hsum : ∑ r ∈ range N, V210.Li2 (n48_z ξ w τ r) / (2 * N * τ) -
      (V210.Li2 (w ^ N) / (2 * N ^ 2 * τ) +
        ∑ r ∈ range N, (r / N : ℂ) * Complex.log (1 - w * ξ ^ r)) =
      ∑ r ∈ range N, (V210.Li2 (n48_z ξ w τ r) / (2 * N * τ) -
        (V210.Li2 (w * ξ ^ r) / (2 * N * τ) + (r / N : ℂ) * Complex.log (1 - w * ξ ^ r))) := by
    have hd : ∑ r ∈ range N, V210.Li2 (w * ξ ^ r) / (2 * N * τ) =
        V210.Li2 (w ^ N) / (2 * N ^ 2 * τ) := by
      rw [← Finset.sum_div, hdist]; field_simp
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hd]
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, card_range, nsmul_eq_mul]
  apply le_of_eq
  field_simp

/-! ### The whole lemma -/

/-- **Lemma P260** of v216 (the product in the base `ξQ`), whole.

[formalises: v216 Lemma P260]

Scope: `ξ` a primitive `N`-th root of unity (`ξ^N = 1` and `n48_Prim N ξ`; primitivity is only
used for the main term of (d)), `τ ∈ 𝒮` (`Sec`, `λ = √15`), `Q = e^{−2τ}`,
`z_r = w·(ξQ)^r` (`n48_z`), `R` = `Rrem` (Lemma P185 (b) of v189), `R_K` = `RK`, `B_{2k}/(2k)!` =
`bc k`, `Li_{2−2k}` = `Lneg (2k − 2)` (Lemma P191 of v190). (a) and (b) are stated for `|w| ≤ 1`,
`w ≠ 1` (for `|w| ≤ 1` this is the text's `z_r ≠ 1` for all `r`). (b): the logarithm is stated in
exponential form, `1/(w; ξQ)_∞ = exp(Σ_r [Li₂(z_r)/(2Nτ) − ½log(1 − z_r) + R(z_r, Nτ)])`
(principal `log(1 − z_r)`); the bound `|R(z_r, Nτ)| ≤ C` for `|w| ≤ e^{−t/2}` is proved with
`C = 256N/3` under the extra restriction `t = Re τ ≤ 2` (the text's `τ` are small). (c): for every
`τ ∈ 𝒮` (the restriction `|τ| ≤ 1/(4KN)` is not needed, as in Lemma P191), with
`C = CP191 K·N^{2K−1}`. (d): `Li_n(z_r)` for `n ≤ 2` is `n48_aF (2 − n)` (`Li₂` continued to
`ℂ ∖ [1, ∞)`, equal to the series on the closed disc), stated for every complex `τ` with
`|τ| ≤ δ₀/(8N)` and `0 < δ₀ ≤ 1`, the constant depending on `N, ξ, n, J, δ₀`; the identity
`Σ_r Li₂(wξ^r) = Li₂(w^N)/N` is `n48_Li2_dist`, and the main term is stated for `τ ∈ 𝒮`. -/
theorem n52_p260_whole {N : ℕ} (hN : 0 < N) {ξ : ℂ} (hP : n48_Prim N ξ) (hξ : ξ ^ N = 1) :
    (∀ τ ∈ Sec, ∀ w : ℂ, ‖w‖ ≤ 1 → w ≠ 1 →
      ∏' k : ℕ, (1 - w * n48_q ξ τ ^ k) =
        ∏ r ∈ range N, ∏' j : ℕ, (1 - n48_z ξ w τ r * cexp (-2 * ((N : ℂ) * τ)) ^ j)) ∧
    (∀ τ ∈ Sec, (∀ w : ℂ, ‖w‖ ≤ 1 → w ≠ 1 →
        (∏' k : ℕ, (1 - w * n48_q ξ τ ^ k))⁻¹ = cexp (∑ r ∈ range N,
          (V210.Li2 (n48_z ξ w τ r) / (2 * N * τ) - Complex.log (1 - n48_z ξ w τ r) / 2 +
            Rrem (n48_z ξ w τ r) (N * τ)))) ∧
      (τ.re ≤ 2 → ∀ w : ℂ, ‖w‖ ≤ Real.exp (-(τ.re / 2)) → ∀ r : ℕ,
        ‖Rrem (n48_z ξ w τ r) ((N : ℂ) * τ)‖ ≤ 256 / 3 * N)) ∧
    (∀ K : ℕ, 1 ≤ K → ∀ δ₀ : ℝ, 0 < δ₀ → ∀ τ ∈ Sec, ∀ w : ℂ, ‖w‖ ≤ 1 → ∀ r : ℕ,
      δ₀ ≤ ‖1 - n48_z ξ w τ r‖ →
      Rrem (n48_z ξ w τ r) ((N : ℂ) * τ) =
          ∑ j ∈ range (K - 1), bc (j + 1) * (2 * ((N : ℂ) * τ)) ^ (2 * j + 1) *
            Lneg (2 * j) (n48_z ξ w τ r) + RK K (n48_z ξ w τ r) ((N : ℂ) * τ) ∧
        ‖RK K (n48_z ξ w τ r) ((N : ℂ) * τ)‖ ≤
          CP191 K * (N : ℝ) ^ (2 * K - 1) * ‖τ‖ ^ (2 * K - 1) / δ₀ ^ (2 * K - 1)) ∧
    (∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ 1 →
      (∀ m J : ℕ, ∃ C : ℝ, ∀ τ : ℂ, ‖τ‖ ≤ δ₀ / (8 * N) → ∀ w : ℂ, ‖w‖ ≤ 1 →
        (∀ r < N, 2 * δ₀ ≤ ‖1 - w * ξ ^ r‖) → ∀ r < N,
          δ₀ ≤ ‖1 - n48_z ξ w τ r‖ ∧
          ‖n48_aF m (n48_z ξ w τ r) - ∑ j ∈ range J,
            n48_aF (m + j) (w * ξ ^ r) * (-(2 * r * τ)) ^ j / j.factorial‖ ≤
            C * ‖τ‖ ^ J) ∧
      ∃ C : ℝ, ∀ τ ∈ Sec, ‖τ‖ ≤ δ₀ / (8 * N) → ∀ w : ℂ, ‖w‖ ≤ 1 →
        (∀ r < N, 2 * δ₀ ≤ ‖1 - w * ξ ^ r‖) →
        ‖∑ r ∈ range N, V210.Li2 (n48_z ξ w τ r) / (2 * N * τ) -
          (V210.Li2 (w ^ N) / (2 * N ^ 2 * τ) +
            ∑ r ∈ range N, (r / N : ℂ) * Complex.log (1 - w * ξ ^ r))‖ ≤ C * ‖τ‖) :=
  ⟨fun _ hτ _ hw hw1 ↦ n52_p260_a hN hξ hτ hw hw1,
    fun _ hτ ↦ ⟨fun _ hw hw1 ↦ n48_tprod_inv hN hξ hτ hw hw1,
      fun ht2 _ hw r ↦ n52_p260_Rbound hN hξ hτ ht2 hw r⟩,
    fun _ hK _ hδ₀ _ hτ _ hw _ hr ↦ n52_p260_c hN hξ hτ hK hδ₀ hw hr,
    fun _ hδ₀ hδ₁ ↦ ⟨fun m J ↦ n52_p260_d hN hξ hδ₀ hδ₁ m J,
      n52_p260_main hN hP hξ hδ₀ hδ₁⟩⟩

end MockTheta.N52
