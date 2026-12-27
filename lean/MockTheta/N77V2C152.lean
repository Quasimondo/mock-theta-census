module

public import MockTheta.N77V2T326
public import MockTheta.N77V2Gev
public import MockTheta.N77V1C152
public import QSeries.Analytic.AsymptoticPolyUnique
import Mathlib.Tactic

/-!
# v283 Corollary 152 (2): the formal trivial series `𝓕(1; t)` in closed form

`c_k(1) = n77_m9_c k 1` (the coefficients of `𝓕(1; t)`, v276 Lemma P376), `μ₁,ₖ = n77_v3_mu1 k`
(the coefficients of `−2e^{−11t/60}𝓕(1; t)`, Lemma P397), `μ₀,ₖ = n77_v3_mu0 k` (those of
`e^{t/60}Σₙ qⁿ²/(−q; q)ₙ`).

* `n77_v2_coeff_unique`: a function equal to `B̃_j(−2πix)` at small `x > 0` with a Gevrey-1
  expansion on the Patch D sector has the coefficients `2^m b_{j,m}` (uniqueness of asymptotic
  expansions, `QSeries.Analytic.apu_coeff_eq`, against Lemma P396 (3));
* `n77_v2_mu_eq`: `μ₁,ₘ = 2^m b_{1,m}` and `μ₀,ₘ = 2^m b_{0,m}` (step 2 of the proof of
  Theorem 326);
* `n77_v2_c152_two`: **Corollary 152 (2)**;
* `n77_v2_c152_three`: Corollary 152 (3), Theorem 326 at real `x > 0` (`t = −i|t|`);
* `n77_v2_c152`: **Corollary 152** (with `n77_v1_c152_one` for (1)).
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic MockTheta.N16 MockTheta.N62
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

/-- Uniqueness of the coefficients: a function `F` with `F(x) = B̃_j(t)` at small real `x > 0`
(`t = −2πix`) and a Gevrey-1 expansion `Σ μₖtᵏ` on the Patch D sector has `μₘ = 2^m b_{j,m}`. -/
theorem n77_v2_coeff_unique (j : Fin 2) {F : ℂ → ℂ} {μ : ℕ → ℂ}
    (hF : ∀ x : ℝ, 0 < x → F x = n77_v2_Bc j (n16_t x))
    (hG : ∃ A B t₁ : ℝ, 0 < A ∧ 0 < B ∧ 0 < t₁ ∧ ∀ x : ℂ, x ≠ 0 → n77_m9_deg (-72) ≤ arg x →
      arg x ≤ n77_m9_deg 138 → ‖n62_s_t x‖ ≤ t₁ → ∀ K : ℕ,
        ‖F x - ∑ k ∈ Finset.range K, μ k * n62_s_t x ^ k‖ ≤ A * K ! * (B * ‖n62_s_t x‖) ^ K)
    (m : ℕ) : μ m = 2 ^ m * (n77_v2_b j m : ℂ) := by
  have hπ := Real.pi_pos
  obtain ⟨A, B, t₁, hA, hB, ht₁, hG⟩ := hG
  obtain ⟨M, hM0, hM⟩ := n77_v2_p396_three (θ₀ := π / 2) (by positivity) (by linarith)
  set r := π / 12 * Real.sin ((π - π / 2) / 2)
  set u : ℂ := -2 * π * I
  have hu : u ≠ 0 := by simp [u, Real.pi_ne_zero, I_ne_zero]
  have hnt : ∀ x : ℝ, 0 < x → ‖((u * x : ℂ))‖ = 2 * π * x := fun x hx ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le]
    simp [u, abs_of_pos hπ]
  have hdeg1 : n77_m9_deg (-72) ≤ 0 := by unfold n77_m9_deg; push_cast; linarith
  have hdeg2 : 0 ≤ n77_m9_deg 138 := by unfold n77_m9_deg; positivity
  have key := apu_coeff_eq (F := fun x : ℝ ↦ F x) (d := μ) (e := fun k ↦ 2 ^ k * (n77_v2_b j k : ℂ))
    (L := m + 1) (L' := m + 1) (n := m + 1) le_rfl le_rfl hu (x₁ := t₁ / (2 * π)) (x₁' := 1)
    (C := A * (m + 1)! * (B * (2 * π)) ^ (m + 1))
    (C' := M * (m + 1)! * (20 * (2 * π) / (3 * r ^ 2)) ^ (m + 1)) (by positivity) one_pos
    (fun x hx hx1 ↦ by
      have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
      have harg : arg (x : ℂ) = 0 := arg_ofReal_of_nonneg hx.le
      have hts : n62_s_t x = u * x := by simp [n62_s_t, u]
      have hn : ‖n62_s_t x‖ = 2 * π * x := by rw [hts, hnt x hx]
      have h := hG x hx0 (by rw [harg]; exact hdeg1) (by rw [harg]; exact hdeg2)
        (by rw [hn]; rw [le_div_iff₀ (by positivity)] at hx1; linarith) (m + 1)
      rw [hts] at h
      rw [hts] at hn
      calc _ ≤ _ := h
        _ = _ := by rw [hn]; ring)
    (fun x hx _ ↦ by
      have hts : n16_t x = u * x := by simp [n16_t, u]
      have hsl : n16_t x ∈ slitPlane := by
        rw [hts]; right; simp [u, hx.ne']
      have hre : 0 ≤ (n16_t x).re := by rw [hts]; simp [u]
      have h := hM j _ hsl (abs_arg_le_pi_div_two_iff.2 hre) (m + 1)
      rw [hF x hx, ← hts]
      calc _ ≤ _ := h
        _ = _ := by rw [hts, hnt x hx, mul_assoc _ _ (x ^ (m + 1)), ← mul_pow]; congr 2; ring)
  exact key m (Nat.lt_succ_self m)

/-- `μ₁,ₘ = 2^m b_{1,m}` and `μ₀,ₘ = 2^m b_{0,m}`: the expansion coefficients of `M₁`, `M₀` on
`S_D` (Lemma P397) are those of `B₁`, `B₀` (Lemma P396). -/
theorem n77_v2_mu_eq (m : ℕ) :
    n77_v3_mu1 m = 2 ^ m * (n77_v2_b 1 m : ℂ) ∧ n77_v3_mu0 m = 2 ^ m * (n77_v2_b 0 m : ℂ) := by
  obtain ⟨-, -, A, B, t₁, hA, hB, ht₁, h⟩ := n77_v3_p397
  constructor
  · exact n77_v2_coeff_unique 1 (fun x hx ↦ (n77_v2_t326 (Or.inl (by simpa using hx))).2)
      ⟨A, B, t₁, hA, hB, ht₁, fun x h0 h1 h2 ht K ↦ (h x h0 h1 h2 ht K).1⟩ m
  · exact n77_v2_coeff_unique 0 (fun x hx ↦ (n77_v2_t326 (Or.inl (by simpa using hx))).1)
      ⟨A, B, t₁, hA, hB, ht₁, fun x h0 h1 h2 ht K ↦ (h x h0 h1 h2 ht K).2⟩ m

/-- **v283 Corollary 152 (2)**: the formal trivial series `𝓕(1; t) = Σ_k c_k(1)tᵏ` of v33 §4 and
v276 satisfies, coefficientwise in `t`,
`−2e^{−11t/60}𝓕(1; t) = Σ_m (−60^m/(m!(2m + 1))·Σ_{a=1}^{59} χ_B(a)B_{2m+1}(a/60))t^m
= Σ_m K₁^{(2m)}(0)/m!·(5t/3)^m`.

Scope: `c_k(1) = n77_m9_c k 1` (v276 Lemma P376); the identity of formal power series is stated
for the coefficient of `t^m`, `−2Σ_{k≤m} (−11/60)^{m−k}/(m−k)!·c_k(1)`. Proof as in the text:
Lemma P397 (`n77_v3_p397`, the expansion of `M₁ = −2e^{−11t/60}·iPe^{−πi}J(1/b)` on `S_D`),
Theorem 326 at real `x > 0` (`n77_v2_t326`), Lemma P396 (2), (3) and uniqueness of asymptotic
expansions. The analogue for `M₀` is `n77_v2_mu_eq`.
[formalises: v283 Corollary 152 (2)] -/
theorem n77_v2_c152_two (m : ℕ) :
    -2 * ∑ k ∈ Finset.range (m + 1), (-11 / 60 : ℂ) ^ (m - k) / ((m - k)! : ℂ) * n77_m9_c k 1 =
      -(60 ^ m / (m ! * (2 * m + 1))) * ∑ a ∈ Finset.range 60, (n77_v2_chi 1 a : ℂ) *
        (((Polynomial.bernoulli (2 * m + 1)).eval ((a : ℚ) / 60) : ℚ) : ℂ) ∧
    -2 * ∑ k ∈ Finset.range (m + 1), (-11 / 60 : ℂ) ^ (m - k) / ((m - k)! : ℂ) * n77_m9_c k 1 =
      iteratedDeriv (2 * m) (n77_v2_K 1) 0 / m ! * (5 / 3) ^ m := by
  have h := (n77_v2_mu_eq m).1
  have h2 := n77_v2_p396_two 1 m
  rw [n77_v3_mu1, gevreyExpMul] at h
  exact ⟨h.trans h2.2, h.trans h2.1.symm⟩

/-- **v283 Corollary 152 (3)**: on the negative imaginary `t`-axis `t = −i|t|` (real `x > 0`),
`M₀ = B₀` and `M₁ = B₁`, with `M_j` the cut-plane kernel integrals `2iq^{29/60}PJ(b + 1/b)`,
`2iq^{11/60}PJ(1/b)` (`n77_v3_M0`, `n77_v3_M1`) and `B_j` the Mordell integrals continued in the
Gaussian form (`n77_v2_Bc`, Lemma P396 (1)): the unit-circle Theorem 17 of v24/v27 §5.

Scope: the unit-circle identity is stated with the cut-plane `J` of v30 Proposition E (which on
`x > 0` is `J` over `L`) and with `B_j` for `L(r, 10t)` on the turned ray. Proof as in the text:
Theorem 326 (`n77_v2_t326`, valid on `−180° < arg t < 90°`, which contains `arg t = −90°`).
[formalises: v283 Corollary 152 (3)] -/
theorem n77_v2_c152_three {x : ℝ} (hx : 0 < x) :
    n77_v3_M0 x = n77_v2_Bc 0 (n16_t x) ∧ n77_v3_M1 x = n77_v2_Bc 1 (n16_t x) :=
  n77_v2_t326 (Or.inl (by simpa using hx))

open MockTheta.Z9 QSeries.Modular MockTheta.N6 MockTheta.N21 in
open scoped QTheory in
/-- **v283 Corollary 152**: (1) the fifth-order transformation laws of `f₀`, `f₁`, `ψ₀`, `ψ₁`
and (Q2) of `χ₀`, `χ₁` for `Im x > 0` (`n77_v1_c152_one`), (2) the closed form of
`−2e^{−11t/60}𝓕(1; t)` coefficientwise (`n77_v2_c152_two`), (3) `M_j = B_j` on `t = −i|t|`
(`n77_v2_c152_three`).

Scope: as in the three parts; (1) uses Theorem 326 on `Re t > 0` in the form v24 Theorem 17
(`N21.n21_Mk_eq`), (2) and (3) use Theorem 326 as proved here without the laws.
[formalises: v283 Corollary 152] -/
theorem n77_v2_c152 :
    (∀ x : ℂ, 0 < x.im →
      (qOf (11 * x / 60) * n6_c101_f1 (qOf x) = n16_M x 0 +
        2 * n16_cP x * (qOf (-(-1 / x) / 240) * (n6_c101_F0 (qOf (-1 / x / 2)) - 1)) -
        2 * n16_cM x * (qOf (71 * (-1 / x) / 240) * n6_c101_F1 (qOf (-1 / x / 2))) ∧
      2 * (qOf (11 * x / 60) * n6_c101_psi1 (qOf x)) = -n16_M x 0 +
        2 * n16_cP x * (qOf (-(-1 / x) / 240) * n6_c101_phi0 (-qOf (-1 / x / 2))) +
        2 * n16_cM x * (qOf (-49 * (-1 / x) / 240) * n6_c101_phi1 (-qOf (-1 / x / 2))) ∧
      qOf (-x / 60) * n6_c101_f0 (qOf x) = n16_M x 1 +
        2 * n16_cM x * (qOf (-(-1 / x) / 240) * (n6_c101_F0 (qOf (-1 / x / 2)) - 1)) +
        2 * n16_cP x * (qOf (71 * (-1 / x) / 240) * n6_c101_F1 (qOf (-1 / x / 2))) ∧
      2 * (qOf (-x / 60) * n6_c101_psi0 (qOf x)) = -n16_M x 1 +
        2 * n16_cM x * (qOf (-(-1 / x) / 240) * n6_c101_phi0 (-qOf (-1 / x / 2))) -
        2 * n16_cP x * (qOf (-49 * (-1 / x) / 240) * n6_c101_phi1 (-qOf (-1 / x / 2)))) ∧
      qOf (-x / 60) * (n6_c101_chi0 (qOf (2 * x)) - 2) =
        -n16_cM x * (qOf (-(-1 / x) / 240) * (n6_c101_chi0 (qOf (-1 / x / 2)) - 2)) -
        n16_cP x * (qOf (71 * (-1 / x) / 240) * n6_c101_chi1 (qOf (-1 / x / 2))) -
        (135 * n16_t x / π) ^ (1 / 2 : ℂ) * n16_L (1 / 5) (10 * n16_t x) ∧
      qOf (71 * x / 60) * n6_c101_chi1 (qOf (2 * x)) =
        -n16_cP x * (qOf (-(-1 / x) / 240) * (n6_c101_chi0 (qOf (-1 / x / 2)) - 2)) +
        n16_cM x * (qOf (71 * (-1 / x) / 240) * n6_c101_chi1 (qOf (-1 / x / 2))) -
        (135 * n16_t x / π) ^ (1 / 2 : ℂ) * n16_L (2 / 5) (10 * n16_t x)) ∧
    (∀ m : ℕ,
      -2 * ∑ k ∈ Finset.range (m + 1), (-11 / 60 : ℂ) ^ (m - k) / ((m - k)! : ℂ) * n77_m9_c k 1 =
        -(60 ^ m / (m ! * (2 * m + 1))) * ∑ a ∈ Finset.range 60, (n77_v2_chi 1 a : ℂ) *
          (((Polynomial.bernoulli (2 * m + 1)).eval ((a : ℚ) / 60) : ℚ) : ℂ) ∧
      -2 * ∑ k ∈ Finset.range (m + 1), (-11 / 60 : ℂ) ^ (m - k) / ((m - k)! : ℂ) * n77_m9_c k 1 =
        iteratedDeriv (2 * m) (n77_v2_K 1) 0 / m ! * (5 / 3) ^ m) ∧
    ∀ x : ℝ, 0 < x →
      n77_v3_M0 x = n77_v2_Bc 0 (n16_t x) ∧ n77_v3_M1 x = n77_v2_Bc 1 (n16_t x) :=
  ⟨fun _ hx ↦ n77_v1_c152_one hx, n77_v2_c152_two, fun _ hx ↦ n77_v2_c152_three hx⟩

end MockTheta.N77
