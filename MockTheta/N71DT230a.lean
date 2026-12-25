module

public import MockTheta.N71DPer
public import MockTheta.N44P265
public import MockTheta.N48T229
import Mathlib.Tactic

/-!
# v217 Theorem 230 (a): `𝒪` on the rest of the circle

For `q = e^{−t+iθ}` at the distance at least `Λt` (`Λ = √224`) from `0` and `π` and at least `λt`
(`λ = √15`) from `±π/2` (mod `2π`): `|𝒪(q)| ≤ exp(π²/(180t) + C·t^{−1/2}·log(1/t))`.
Reduce `θ` to `[−π, π]` (`n71_d_gc_add`), take the Dirichlet approximation `h/k` of `θ/π`
(`n71_d_dirichlet`), and bound `S(t, 2θ)` by Lemma P265 (`N44.n44_P265`) in the cases
`k = 1, 2, 3, ≥ 4` (`n71_d_S_case`); near the roots of the orders 3 and 6 Corollary 80 of v216
(`N48.n48_C80`) is used (`n71_d_near3`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N71

open MockTheta.V189 MockTheta.V215

/-- Dirichlet's theorem for `2θ/(2π)` with `N = ⌊t^{−1/2}⌋`, in lowest terms. -/
lemma n71_d_dirichlet {t : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) (θ : ℝ) :
    ∃ h k : ℤ, IsCoprime h k ∧ 1 ≤ k ∧ k ≤ ⌊(√t)⁻¹⌋₊ ∧
      |2 * θ / (2 * π) - h / k| ≤ 1 / (k * ⌊(√t)⁻¹⌋₊) := by
  obtain ⟨hN2, -, -, -, -⟩ := NM_facts ht ht4
  set N := ⌊(√t)⁻¹⌋₊
  have hN0 : 0 < N := by omega
  obtain ⟨j, k, hk0, hkN, hjk⟩ := Real.exists_int_int_abs_mul_sub_le (2 * θ / (2 * π)) hN0
  set g := GCDMonoid.gcd j k
  have hk0' : k ≠ 0 := by omega
  have hco : IsCoprime (j / g) (k / g) := isCoprime_div_gcd_div_gcd hk0'
  have hj : j / g * g = j := Int.ediv_mul_cancel (gcd_dvd_left j k)
  have hk : k / g * g = k := Int.ediv_mul_cancel (gcd_dvd_right j k)
  have hgpos : 0 < g := by
    have : 0 ≤ g := by simp only [g, ← Int.coe_gcd]; positivity
    have : g ≠ 0 := gcd_ne_zero_of_right hk0'
    omega
  have hk'pos : 0 < k / g := by
    by_contra hc; push Not at hc; nlinarith
  have hk'k : k / g ≤ k := by nlinarith
  refine ⟨j / g, k / g, hco, hk'pos, by
    have : (k : ℤ) ≤ N := hkN
    omega, ?_⟩
  set j' := j / g
  set k' := k / g
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk0
  have hk'r : (0 : ℝ) < k' := by exact_mod_cast hk'pos
  have hk'kr : (k' : ℝ) ≤ k := by exact_mod_cast hk'k
  have hgr : (0 : ℝ) < g := by exact_mod_cast hgpos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hfrac : (j' : ℝ) / k' = j / k := by
    rw [← hj, ← hk]; push_cast; field_simp
  rw [hfrac]
  have : 2 * θ / (2 * π) - j / k = (k * (2 * θ / (2 * π)) - j) / k := by field_simp
  rw [this, abs_div, abs_of_pos hkr, div_le_iff₀ hkr]
  calc |(k : ℝ) * (2 * θ / (2 * π)) - j| ≤ 1 / (N + 1) := hjk
    _ ≤ 1 / (k' * N) * k := by
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith

/-- `a·t ≤ |2t − ix|` if `a²t² ≤ 4t² + x²`. -/
lemma n71_d_Y_ge {t x a : ℝ} (h : a ^ 2 * t ^ 2 ≤ 4 * t ^ 2 + x ^ 2) :
    a * t ≤ ‖(2 * t : ℂ) - (x : ℂ) * I‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  norm_num
  nlinarith

lemma n71_d_not_dvd {h k : ℤ} (hco : IsCoprime h k) (hk : 2 ≤ k) : ¬ k ∣ h := fun hd ↦ by
  have := Int.isUnit_iff.1 (hco.isUnit_of_dvd' hd dvd_rfl)
  omega

lemma n71_d_sq_ge {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ |b|) : a ^ 2 ≤ b ^ 2 := by
  exact (pow_le_pow_left₀ ha h 2).trans_eq (sq_abs b)

/-- The cases of the proof of Theorem 230 (a): either `S(t, 2θ) ≤ π²/(180t) + 20t^{−1/2}log(1/t)`,
or `θ` is within `λt` of `πh/3` with `3 ∤ h`. -/
lemma n71_d_S_case {t θ : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4)
    (h0 : ∀ k : ℤ, √224 * t ≤ |θ - 2 * π * k|) (hπ : ∀ k : ℤ, √224 * t ≤ |θ - π - 2 * π * k|)
    (hi : ∀ k : ℤ, √15 * t ≤ |θ - π / 2 - π * k|) :
    Smaj t (2 * θ) ≤ π ^ 2 / (180 * t) + 20 * (√t)⁻¹ * Real.log (1 / t) ∨
      ∃ h : ℤ, ¬ (3 : ℤ) ∣ h ∧ |θ - π * h / 3| ≤ √15 * t := by
  obtain ⟨h, k, hco, hk1, hkN, hα⟩ := n71_d_dirichlet ht ht4 θ
  have hP := N44.n44_P265 ht ht4 hco hk1 hkN hα
  set Y := ‖(2 * t : ℂ) - ((2 * θ - 2 * π * h / k : ℝ) : ℂ) * I‖ with hY
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have h224 : (√224) ^ 2 = 224 := Real.sq_sqrt (by norm_num)
  have h15 : (√15) ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  -- the main inequality: `180t ≤ 6k²Y` suffices
  have key : 180 * t ≤ 6 * (k : ℝ) ^ 2 * Y →
      Smaj t (2 * θ) ≤ π ^ 2 / (180 * t) + 20 * (√t)⁻¹ * Real.log (1 / t) := fun hY' ↦ by
    have : π ^ 2 / (6 * (k : ℝ) ^ 2 * Y) ≤ π ^ 2 / (180 * t) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hY'
    linarith
  have hdist : ∀ a : ℝ, 0 ≤ a → a * t ≤ |θ - π * h / k| → 2 * √(1 + a ^ 2) * t ≤ Y := by
    intro a ha hd
    refine n71_d_Y_ge ?_
    have := n71_d_sq_ge (by positivity) hd
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have e : (2 * θ - 2 * π * h / k) ^ 2 = 4 * (θ - π * h / k) ^ 2 := by ring
    rw [e]; nlinarith
  have hY2 : 2 * t ≤ Y := by
    have := hdist 0 le_rfl (by simp)
    simpa using this
  by_cases hk1' : k = 1
  · left; subst hk1'
    refine key ?_
    obtain ⟨m, hm | hm⟩ := Int.even_or_odd' h
    · have hd := h0 m
      have e : θ - 2 * π * m = θ - π * h / ((1 : ℤ) : ℝ) := by rw [hm]; push_cast; ring
      rw [e] at hd
      have := hdist _ (Real.sqrt_nonneg _) hd
      rw [h224, show (1 : ℝ) + 224 = 15 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
      push_cast; nlinarith
    · have hd := hπ m
      have e : θ - π - 2 * π * m = θ - π * h / ((1 : ℤ) : ℝ) := by rw [hm]; push_cast; ring
      rw [e] at hd
      have := hdist _ (Real.sqrt_nonneg _) hd
      rw [h224, show (1 : ℝ) + 224 = 15 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
      push_cast; nlinarith
  by_cases hk2 : k = 2
  · left; subst hk2
    refine key ?_
    have hodd : ¬ (2 : ℤ) ∣ h := n71_d_not_dvd hco le_rfl
    obtain ⟨m, hm⟩ : ∃ m, h = 2 * m + 1 := by
      obtain ⟨m, hm | hm⟩ := Int.even_or_odd' h
      · exact absurd ⟨m, hm⟩ hodd
      · exact ⟨m, hm⟩
    have hd := hi m
    have e : θ - π / 2 - π * m = θ - π * h / ((2 : ℤ) : ℝ) := by rw [hm]; push_cast; ring
    rw [e] at hd
    have := hdist _ (Real.sqrt_nonneg _) hd
    rw [h15, show (1 : ℝ) + 15 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    push_cast; nlinarith
  by_cases hk3 : k = 3
  · subst hk3
    by_cases hnear : |θ - π * h / 3| ≤ √15 * t
    · exact Or.inr ⟨h, n71_d_not_dvd hco (by norm_num), hnear⟩
    · left
      refine key ?_
      push Not at hnear
      have := hdist _ (Real.sqrt_nonneg _) (by push_cast; exact hnear.le)
      rw [h15, show (1 : ℝ) + 15 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
      push_cast; nlinarith
  · left
    refine key ?_
    have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast (by omega : (4 : ℤ) ≤ k)
    have : (16 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    nlinarith

/-- `e^{iπh/3}` for `3 ∤ h` is one of `ζ = e^{iπ/3}`, `ω`, `ω²`, `ζ̄`. -/
lemma n71_d_root6 {h : ℤ} (h3 : ¬ (3 : ℤ) ∣ h) :
    cexp (π * h * I / 3) = N44.n44_z6 ∨ cexp (π * h * I / 3) = V216.om ∨
      cexp (π * h * I / 3) = V216.om ^ 2 ∨ cexp (π * h * I / 3) = starRingEnd ℂ N44.n44_z6 := by
  have hr : cexp (π * h * I / 3) = cexp (π * ((h % 6 : ℤ) : ℂ) * I / 3) := by
    rw [show π * (h : ℂ) * I / 3 = π * ((h % 6 : ℤ) : ℂ) * I / 3 + ((h / 6 : ℤ) : ℂ) * (2 * π * I)
      by rw [show (h : ℂ) = ((h % 6 + 6 * (h / 6) : ℤ) : ℂ) by congr 1; omega]
         push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hr]
  have hcases : h % 6 = 1 ∨ h % 6 = 2 ∨ h % 6 = 4 ∨ h % 6 = 5 := by omega
  rcases hcases with e | e | e | e <;> rw [e]
  · left; rw [N44.n44_z6]; congr 1; push_cast; ring
  · right; left; rw [V216.om]; congr 1; push_cast; ring
  · right; right; left; rw [V216.om, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  · right; right; right
    rw [N44.n44_z6, ← Complex.exp_conj]
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    rw [show π * (((5 : ℤ) : ℂ)) * I / 3 = π * -I / 3 + ((1 : ℤ) : ℂ) * (2 * π * I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Near the roots of the orders 3 and 6 (Corollary 80 of v216):
`|𝒪(e^{−t+iθ})| ≤ D·t^{−D}·e^{π²/(180t)}` for `|θ − πh/3| ≤ λt`, `3 ∤ h`. -/
lemma n71_d_near3 : ∃ t₁ D : ℝ, 0 < t₁ ∧ 0 < D ∧ ∀ (t θ : ℝ) (h : ℤ), 0 < t → t ≤ t₁ →
    ¬ (3 : ℤ) ∣ h → |θ - π * h / 3| ≤ √15 * t →
    ‖gc 1 ((t : ℂ) - θ * I)‖ ≤ D * t ^ (-D) * Real.exp (π ^ 2 / (180 * t)) := by
  obtain ⟨t₀, C, ht₀, hC⟩ := N48.n48_C80
  refine ⟨min t₀ 1, |C| + 1, lt_min ht₀ one_pos, by positivity, fun t θ h ht htt h3 hθ ↦ ?_⟩
  have ht1 : t ≤ 1 := htt.trans (min_le_right _ _)
  set σ : ℝ := (π * h / 3 - θ) / t
  have hσ : |σ| ≤ √15 := by
    simp only [σ]; rw [abs_div, abs_of_pos ht, div_le_iff₀ ht, abs_sub_comm]; exact hθ
  have hq : cexp (-((t : ℂ) - θ * I)) = cexp (π * h * I / 3) * cexp (-N44.n44_tau t σ) := by
    rw [← Complex.exp_add]; congr 1
    simp only [N44.n44_tau, σ]
    have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    push_cast; field_simp; ring
  rw [← n71_d_oeF_eq_gc (by simpa using ht), hq]
  obtain ⟨b1, b2, b3, b4⟩ := hC t σ ht (htt.trans (min_le_left _ _)) hσ
  have hmono : ∀ e : ℝ, C * t ^ (-C) * Real.exp e ≤ (|C| + 1) * t ^ (-(|C| + 1)) *
      Real.exp e := fun e ↦ by
    refine mul_le_mul_of_nonneg_right ((N44.n44_rpow_abs ht ht1).trans ?_) (Real.exp_pos _).le
    exact N44.n44_rpow_mono ht ht1 (by rw [abs_abs]; linarith)
  have hV : Real.exp (V210.Vcl / (36 * t)) ≤ Real.exp (π ^ 2 / (180 * t)) := by
    refine Real.exp_le_exp.2 ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := V210.Vcl_le
    have h2 := Real.pi_gt_d2
    have h5 : 5 * V210.Vcl ≤ π ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h5 (by positivity : (0 : ℝ) ≤ 36 * t)]
  have hV' : ∀ x : ℝ, 0 ≤ x → x * Real.exp (V210.Vcl / (36 * t)) ≤
      x * Real.exp (π ^ 2 / (180 * t)) := fun x hx ↦ mul_le_mul_of_nonneg_left hV hx
  rcases n71_d_root6 h3 with e | e | e | e <;> rw [e]
  · exact b3.trans ((hmono _).trans (hV' _ (by positivity)))
  · exact b1.trans (hmono _)
  · exact b2.trans (hmono _)
  · exact b4.trans ((hmono _).trans (hV' _ (by positivity)))

/-- **Theorem 230 (a)** of v217 (the rest of the circle): there are `t₀`, `C` such that for
`0 < t ≤ t₀` and `q = e^{−t+iθ}` with `θ` at the distance at least `Λt` from `0` and from `π`
and at least `λt` from `±π/2` (modulo `2π`):
`|𝒪(q)| ≤ exp(π²/(180t) + C·t^{−1/2}·log(1/t))`.

Scope: `Λ = √224`, `λ = √15`, `𝒪(e^{−t+iθ}) = g₁(t − iθ)` (`V189.gc 1`, Lemma P184 of v189);
the distances are the hypotheses `Λt ≤ |θ − 2πk|`, `Λt ≤ |θ − π − 2πk|`, `λt ≤ |θ − π/2 − πk|`
for all integers `k`; `t^{−1/2}` is `(√t)⁻¹`.
[formalises: v217 Theorem 230 (a)] -/
theorem n71_d_T230a : ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ C : ℝ, ∀ t θ : ℝ, 0 < t → t ≤ t₀ →
    (∀ k : ℤ, √224 * t ≤ |θ - 2 * π * k|) → (∀ k : ℤ, √224 * t ≤ |θ - π - 2 * π * k|) →
    (∀ k : ℤ, √15 * t ≤ |θ - π / 2 - π * k|) →
    ‖gc 1 ((t : ℂ) - θ * I)‖ ≤ Real.exp (π ^ 2 / (180 * t) + C * (√t)⁻¹ * Real.log (1 / t)) := by
  obtain ⟨t₁, D, ht₁, hD, hnear⟩ := n71_d_near3
  refine ⟨min t₁ (1 / 4), lt_min ht₁ (by norm_num), 22 + |Real.log D| + D,
    fun t θ ht htt h0 hπ hi ↦ ?_⟩
  have ht4 : t ≤ 1 / 4 := htt.trans (min_le_right _ _)
  have hs := two_le_s ht ht4
  have hL := log_inv_t_ge ht ht4
  have hsL : 0 ≤ (√t)⁻¹ * Real.log (1 / t) := by positivity
  -- reduce `θ` to `[−π, π)`
  set m : ℤ := ⌊(θ + π) / (2 * π)⌋
  set θ' : ℝ := θ - 2 * π * m
  have hm1 := Int.floor_le ((θ + π) / (2 * π))
  have hm2 := Int.lt_floor_add_one ((θ + π) / (2 * π))
  have hπ0 := Real.pi_pos
  have hθ' : |θ'| ≤ π := by
    have a1 : (m : ℝ) * (2 * π) ≤ θ + π := by rwa [le_div_iff₀ (by positivity)] at hm1
    have a2 : θ + π < ((m : ℝ) + 1) * (2 * π) := by rwa [div_lt_iff₀ (by positivity)] at hm2
    rw [abs_le]; constructor <;> simp only [θ'] <;> nlinarith
  have hg : gc 1 ((t : ℂ) - θ * I) = gc 1 ((t : ℂ) - θ' * I) := by
    rw [← n71_d_gc_add 1 ((t : ℂ) - θ' * I) (-m)]; congr 1; simp only [θ']; push_cast; ring
  rw [hg]
  have h0' : ∀ k : ℤ, √224 * t ≤ |θ' - 2 * π * k| := fun k ↦ by
    have := h0 (k + m); simp only [θ']; push_cast at this ⊢; convert this using 2; ring
  have hπ' : ∀ k : ℤ, √224 * t ≤ |θ' - π - 2 * π * k| := fun k ↦ by
    have := hπ (k + m); simp only [θ']; push_cast at this ⊢; convert this using 2; ring
  have hi' : ∀ k : ℤ, √15 * t ≤ |θ' - π / 2 - π * k| := fun k ↦ by
    have := hi (k + 2 * m); simp only [θ']; push_cast at this ⊢; convert this using 2; ring
  rcases n71_d_S_case ht ht4 h0' hπ' hi' with hS | ⟨h, h3, hθh⟩
  · have hb := n71_d_gc_le_Smaj ht ht4 hθ'
    have hpoly := n71_d_poly_le ht ht4 (A := 2) two_pos (k := 1 / 2) (by norm_num)
    rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow] at hpoly
    have hl2 : |Real.log 2| ≤ 1 := by
      rw [abs_of_pos (Real.log_pos one_lt_two)]; linarith [Real.log_two_lt_d9]
    calc _ ≤ 2 * (√t)⁻¹ * Real.exp (Smaj t (2 * θ')) := hb
      _ ≤ Real.exp ((|Real.log 2| + 1 / 2) * (√t)⁻¹ * Real.log (1 / t)) *
          Real.exp (π ^ 2 / (180 * t) + 20 * (√t)⁻¹ * Real.log (1 / t)) := by
        gcongr
      _ = Real.exp (π ^ 2 / (180 * t) + (20 + |Real.log 2| + 1 / 2) *
          ((√t)⁻¹ * Real.log (1 / t))) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have : (20 + |Real.log 2| + 1 / 2) * ((√t)⁻¹ * Real.log (1 / t)) ≤
            (22 + |Real.log D| + D) * ((√t)⁻¹ * Real.log (1 / t)) :=
          mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (Real.log D)]) hsL
        nlinarith
  · have hb := hnear t θ' h ht (htt.trans (min_le_left _ _)) h3 hθh
    have hpoly := n71_d_poly_le ht ht4 hD hD.le
    calc _ ≤ D * t ^ (-D) * Real.exp (π ^ 2 / (180 * t)) := hb
      _ ≤ Real.exp ((|Real.log D| + D) * (√t)⁻¹ * Real.log (1 / t)) *
          Real.exp (π ^ 2 / (180 * t)) := by gcongr
      _ = Real.exp (π ^ 2 / (180 * t) + (|Real.log D| + D) * ((√t)⁻¹ * Real.log (1 / t))) := by
        rw [← Real.exp_add]; ring_nf
      _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have : (|Real.log D| + D) * ((√t)⁻¹ * Real.log (1 / t)) ≤
            (22 + |Real.log D| + D) * ((√t)⁻¹ * Real.log (1 / t)) :=
          mul_le_mul_of_nonneg_right (by linarith) hsL
        nlinarith

end MockTheta.N71
