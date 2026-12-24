module

public import MockTheta.N75B1Defs
public import MockTheta.N71DT230a
import Mathlib.Tactic

/-!
# v220, v221: `P` on the circle, the frame of Lemmas P276 (b) and P279 (b)

The proof of Lemma P276 (b) of v220 (and of P279 (b) of v221): for `q = e^{−t+iθ}` take the
Dirichlet approximation `h/k` of `θ/π` (`N71.n71_d_dirichlet`), `σ = (πh/k − θ)/t`.

* *The crude bound* (`n75_b1_crude`): `−Σ_{k<M} log|1 + q^{2k+1}| ≤ 2S(t, 2θ)` (the Taylor series
  of `log(1 + w)` and the geometric sum), so with Lemma P265 of v217 (`N44.n44_P265`)
  `|P(q)| ≤ (2t)^{−1}·exp(π²/(6k²t(1 + σ²)^{1/2}) + 40t^{−1/2}log(1/t))`.
* *The sharp bound* for `k ≤ K`, `|σ| ≤ σ_max` is an input (`n75_b1_circle`, hypothesis `hsharp`),
  proved from `n75_b1_sharpP` for the finitely many `ζ = e^{iπh/k}`; `n75_b1_unif_hk` makes the
  constant uniform (`h` modulo `2k`).
-/

@[expose] public section

open Complex Set Filter Topology Finset
open scoped Real

noncomputable section

namespace MockTheta.N75

open MockTheta.V210 MockTheta.V189

/-! ### The crude bound -/

/-- The terms of `S(t, β)` are summable. -/
lemma n75_b1_hasSum_Smaj {t : ℝ} (ht : 0 < t) (β : ℝ) :
    HasSum (fun m : ℕ ↦ Real.exp (-(((m : ℝ) + 1) * t / 2)) /
      (((m : ℝ) + 1) * ‖1 - cexp (((m : ℂ) + 1) * (-2 * t + β * I))‖)) (Smaj t β) := by
  refine Summable.hasSum ?_
  have hr : Real.exp (-(t / 2)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hd : 0 < 1 - Real.exp (-2 * t) := by
    have := Real.exp_lt_one_iff.2 (by linarith : -2 * t < 0); linarith
  refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
    ((summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left
      (1 / (1 - Real.exp (-2 * t))))
  have hm : (1 : ℝ) ≤ (m : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) m; linarith
  have hQ : ‖cexp (((m : ℂ) + 1) * (-2 * t + β * I))‖ ≤ Real.exp (-2 * t) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ?_
    have : (((m : ℂ) + 1) * (-2 * t + β * I)).re = ((m : ℝ) + 1) * (-2 * t) := by simp
    rw [this]; nlinarith
  have h1 : 1 - Real.exp (-2 * t) ≤ ‖1 - cexp (((m : ℂ) + 1) * (-2 * t + β * I))‖ := by
    have := norm_sub_norm_le (1 : ℂ) (cexp (((m : ℂ) + 1) * (-2 * t + β * I)))
    rw [norm_one] at this; linarith
  have h2 : 1 - Real.exp (-2 * t) ≤
      ((m : ℝ) + 1) * ‖1 - cexp (((m : ℂ) + 1) * (-2 * t + β * I))‖ := by nlinarith
  have h3 : Real.exp (-(((m : ℝ) + 1) * t / 2)) ≤ Real.exp (-(t / 2)) ^ m := by
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by nlinarith)
  rw [div_le_iff₀ (hd.trans_le h2)]
  calc Real.exp (-(((m : ℝ) + 1) * t / 2)) ≤ Real.exp (-(t / 2)) ^ m := h3
    _ = 1 / (1 - Real.exp (-2 * t)) * Real.exp (-(t / 2)) ^ m * (1 - Real.exp (-2 * t)) := by
        rw [mul_right_comm, one_div_mul_cancel hd.ne', one_mul]
    _ ≤ _ := by gcongr

/-- **The crude bound**: `−Σ_{k<M} log|1 + q^{2k+1}| ≤ 2S(t, 2θ)` for `q = e^{−t+iθ}`. -/
lemma n75_b1_crude {t θ : ℝ} (ht : 0 < t) (M : ℕ) :
    -∑ k ∈ range M, Real.log ‖1 + cexp (-t + θ * I) ^ (2 * k + 1)‖ ≤ 2 * Smaj t (2 * θ) := by
  set q := cexp (-t + θ * I) with hqdef
  have hqn : ‖q‖ = Real.exp (-t) := by rw [hqdef, Complex.norm_exp]; simp
  have hq1 : ‖q‖ < 1 := by rw [hqn]; exact Real.exp_lt_one_iff.2 (by linarith)
  have hqk : ∀ m : ℕ, 0 < m → ‖q ^ m‖ < 1 := fun m hm ↦ by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq1 hm.ne'
  set A : ℕ → ℂ := fun n ↦ ∑ k ∈ range M, (-(q ^ (2 * k + 1))) ^ (n + 1) / ((n : ℂ) + 1)
  set L : ℂ := ∑ k ∈ range M, -Complex.log (1 - -(q ^ (2 * k + 1)))
  have hA : HasSum A L := hasSum_sum fun k _ ↦
    Complex.hasSum_taylorSeries_neg_log' (by rw [norm_neg]; exact hqk _ (by omega))
  have hLre : L.re = -(∑ k ∈ range M, Real.log ‖1 + q ^ (2 * k + 1)‖) := by
    simp only [L, Complex.re_sum, neg_re, Complex.log_re, sub_neg_eq_add, Finset.sum_neg_distrib]
  rw [← hLre]
  refine (Complex.re_le_norm L).trans ?_
  rw [← hA.tsum_eq]
  refine tsum_of_norm_bounded ((n75_b1_hasSum_Smaj ht (2 * θ)).mul_left 2) fun n ↦ ?_
  set Q := q ^ (2 * (n + 1)) with hQdef
  have hQ : Q = cexp (((n : ℂ) + 1) * (-2 * t + ((2 * θ : ℝ) : ℂ) * I)) := by
    rw [hQdef, hqdef, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hQn : ‖Q‖ < 1 := hqk _ (by omega)
  have hQ1 : Q ≠ 1 := fun h ↦ by rw [h, norm_one] at hQn; exact lt_irrefl _ hQn
  have hA' : A n = (-1) ^ (n + 1) * q ^ (n + 1) / ((n : ℂ) + 1) * ∑ k ∈ range M, Q ^ k := by
    simp only [A, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hQdef]; ring
  have hgeom : ‖∑ k ∈ range M, Q ^ k‖ ≤ 2 / ‖1 - Q‖ := by
    rw [geom_sum_eq hQ1, norm_div, norm_sub_rev Q 1]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_one]
    have := pow_le_one₀ (n := M) (norm_nonneg Q) hQn.le
    linarith
  have hn1 : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    rw [show (n : ℂ) + 1 = ((n + 1 : ℝ) : ℂ) by push_cast; ring, norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hqp : ‖q ^ (n + 1)‖ ≤ Real.exp (-(((n : ℝ) + 1) * t / 2)) := by
    rw [norm_pow, hqn, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast; nlinarith
  have hQpos : 0 < ‖1 - Q‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hQ1))
  rw [hA', norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hn1]
  rw [← hQ]
  calc ‖q ^ (n + 1)‖ / ((n : ℝ) + 1) * ‖∑ k ∈ range M, Q ^ k‖
      ≤ Real.exp (-(((n : ℝ) + 1) * t / 2)) / ((n : ℝ) + 1) * (2 / ‖1 - Q‖) := by
        gcongr
    _ = 2 * (Real.exp (-(((n : ℝ) + 1) * t / 2)) / (((n : ℝ) + 1) * ‖1 - Q‖)) := by
        field_simp

/-- `|P(e^{−t+iθ})| ≤ (2t)^{−1}·e^{2S(t, 2θ)}`. -/
lemma n75_b1_P_crude {t θ : ℝ} (ht : 0 < t) :
    ‖n75_b1_P (cexp (-t + θ * I))‖ ≤ 1 / (2 * t) * Real.exp (2 * Smaj t (2 * θ)) := by
  set q := cexp (-t + θ * I) with hqdef
  have hqn : ‖q‖ = Real.exp (-t) := by rw [hqdef, Complex.norm_exp]; simp
  have hq1 : ‖q‖ < 1 := by rw [hqn]; exact Real.exp_lt_one_iff.2 (by linarith)
  set r := Real.exp (-2 * t)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hg : HasSum (fun m : ℕ ↦ Real.exp (2 * Smaj t (2 * θ)) * (r * r ^ m))
      (Real.exp (2 * Smaj t (2 * θ)) * (r * (1 - r)⁻¹)) :=
    ((hasSum_geometric_of_lt_one hr0 hr1).mul_left r).mul_left _
  refine (tsum_of_norm_bounded hg fun m ↦ ?_).trans ?_
  · have hprod := n75_b1_norm_inv_prod (range (2 * (m + 1))) (fun k ↦ 1 + q ^ (2 * k + 1))
      (fun k _ ↦ n75_b1_one_add_pow_ne hq1 (by omega))
    rw [norm_mul, norm_mul, hprod, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      mul_comm]
    have h1 := n75_b1_crude (θ := θ) ht (2 * (m + 1))
    have h2 : ‖q‖ ^ (2 * (m + 1) ^ 2) ≤ r * r ^ m := by
      rw [hqn, ← pow_succ', ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      push_cast; nlinarith [sq_nonneg (m : ℝ)]
    exact mul_le_mul (Real.exp_le_exp.2 h1) h2 (by positivity) (Real.exp_pos _).le
  · rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h1 : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
    have h2 : r * Real.exp (2 * t) = 1 := by rw [← Real.exp_add]; simp
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith

/-! ### Uniformity over the finitely many roots -/

lemma n75_b1_unif_fin {α : Type*} [DecidableEq α] (Q : α → ℝ → Prop)
    (hQ : ∀ a C C', 0 ≤ C → C ≤ C' → Q a C → Q a C') (s : Finset α)
    (h : ∀ a ∈ s, ∃ C, 0 ≤ C ∧ Q a C) : ∃ C, 0 ≤ C ∧ ∀ a ∈ s, Q a C := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp⟩
  | insert a s ha ih =>
    obtain ⟨C₁, hC₁, h₁⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨C₂, hC₂, h₂⟩ := ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)
    refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), fun b hb ↦ ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact hQ _ _ _ hC₁ (le_max_left _ _) h₁
    · exact hQ _ _ _ hC₂ (le_max_right _ _) (h₂ b hb)

lemma n75_b1_coprime_emod {h : ℤ} {k : ℕ} (hc : IsCoprime h k) : IsCoprime (h % (2 * k)) k := by
  have e : h % (2 * k) = h + k * (-(2 * (h / (2 * k)))) := by
    have := Int.emod_add_ediv_mul h (2 * k); linear_combination this
  rw [e]; exact (IsCoprime.add_mul_left_left_iff).2 hc

lemma n75_b1_root_emod (h : ℤ) {k : ℕ} (hk : 0 < k) :
    cexp (π * I * h / k) = cexp (π * I * ((h % (2 * k) : ℤ) : ℂ) / k) := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have e : π * I * (h : ℂ) / k = π * I * ((h % (2 * k) : ℤ) : ℂ) / k +
      ((h / (2 * k) : ℤ) : ℂ) * (2 * π * I) := by
    have h2 : ((h % (2 * k) + h / (2 * k) * (2 * k) : ℤ) : ℂ) = h := by
      rw [Int.emod_add_ediv_mul]
    rw [← h2]; push_cast; field_simp
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma n75_b1_odd_emod {h : ℤ} {k : ℕ} : Odd (h % (2 * k)) ↔ Odd h := by
  rw [Int.odd_iff, Int.odd_iff, Int.emod_emod_of_dvd _ (by exact ⟨k, by ring⟩)]

/-- Uniform constants over `1 ≤ k ≤ K`, all `h` coprime to `k`, from the constants for each pair,
when the property depends on `h` only modulo `2k`. -/
lemma n75_b1_unif_hk (K : ℕ) (Q : ℤ → ℕ → ℝ → Prop)
    (hQ : ∀ h k C C', 0 ≤ C → C ≤ C' → Q h k C → Q h k C')
    (hper : ∀ (h : ℤ) (k : ℕ), 1 ≤ k → k ≤ K → IsCoprime h k → ∃ C, 0 ≤ C ∧ Q h k C)
    (hred : ∀ (h : ℤ) (k : ℕ) C, 1 ≤ k → Q (h % (2 * k)) k C → Q h k C) :
    ∃ C, 0 ≤ C ∧ ∀ (h : ℤ) (k : ℕ), 1 ≤ k → k ≤ K → IsCoprime h k → Q h k C := by
  obtain ⟨C, hC, hall⟩ := n75_b1_unif_fin
    (fun p : ℕ × ℕ ↦ fun C ↦ 1 ≤ p.1 → IsCoprime (p.2 : ℤ) p.1 → Q p.2 p.1 C)
    (fun p C C' h0 h1 hp hk hc ↦ hQ _ _ _ _ h0 h1 (hp hk hc))
    (Finset.Icc 1 K ×ˢ Finset.range (2 * K)) (fun p hp ↦ by
      obtain ⟨h1, -⟩ := Finset.mem_product.1 hp
      obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.1 h1
      by_cases hc : IsCoprime (p.2 : ℤ) p.1
      · obtain ⟨C, hC, hq⟩ := hper p.2 p.1 hk1 hkK hc
        exact ⟨C, hC, fun _ _ ↦ hq⟩
      · exact ⟨0, le_rfl, fun _ h ↦ absurd h hc⟩)
  refine ⟨C, hC, fun h k hk1 hkK hc ↦ hred h k C hk1 ?_⟩
  have hk2 : (0 : ℤ) < 2 * k := by omega
  have h0 : 0 ≤ h % (2 * k) := Int.emod_nonneg _ hk2.ne'
  have h1 : h % (2 * k) < 2 * k := Int.emod_lt_of_pos _ hk2
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = h % (2 * k) := ⟨(h % (2 * k)).toNat, Int.toNat_of_nonneg h0⟩
  have hmem : (k, n) ∈ Finset.Icc 1 K ×ˢ Finset.range (2 * K) := by
    refine Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨hk1, hkK⟩, Finset.mem_range.2 ?_⟩
    have : (n : ℤ) < 2 * K := by rw [hn]; omega
    omega
  have := hall _ hmem hk1 (by simp only; rw [hn]; exact n75_b1_coprime_emod hc)
  simpa only [← hn] using this

/-! ### The frame -/

/-- **`P` on the circle**: if the sharp bound `|P(ζe^{−τ})| ≤ C·t^{−C}·e^{B/t}` holds for
`ζ = e^{iπh/k}`, `1 ≤ k ≤ K`, `|σ| ≤ σ_max` and a condition `good h k σ`, and if
`π²/(6(K + 1)²) ≤ B`, `π²/(6σ_max) ≤ B`, then `|P(e^{−t+iθ})| ≤ exp(B/t + C·t^{−1/2}log(1/t))`
whenever the Dirichlet data `h/k` of `θ/π` with `k ≤ K` and `|σ| ≤ σ_max` are good. -/
theorem n75_b1_circle (K : ℕ) (σm B : ℝ) (hσm : 0 < σm) (hB0 : 0 ≤ B)
    (hBK : π ^ 2 / (6 * ((K : ℝ) + 1) ^ 2) ≤ B) (hBσ : π ^ 2 / (6 * σm) ≤ B)
    (good : ℤ → ℕ → ℝ → Prop)
    (hsharp : ∃ C, ∀ (h : ℤ) (k : ℕ), 1 ≤ k → k ≤ K → IsCoprime h k → ∀ t σ : ℝ, 0 < t →
      t ≤ 1 / 2 → |σ| ≤ σm → good h k σ →
      ‖n75_b1_P (cexp (π * I * h / k) * cexp (-(t * (1 + σ * I))))‖ ≤
        C * t ^ (-C) * Real.exp (B / t)) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ C : ℝ, ∀ t θ : ℝ, 0 < t → t ≤ t₀ →
      (∀ (h : ℤ) (k : ℕ), 1 ≤ k → k ≤ K → IsCoprime h k → |(π * h / k - θ) / t| ≤ σm →
        good h k ((π * h / k - θ) / t)) →
      ‖n75_b1_P (cexp (-t + θ * I))‖ ≤ Real.exp (B / t + C * (√t)⁻¹ * Real.log (1 / t)) := by
  obtain ⟨C₁, hC₁⟩ := hsharp
  set D := |C₁| + 1
  refine ⟨1 / 4, by norm_num, |Real.log D| + D + 41 + |Real.log (1 / 2)|,
    fun t θ ht ht4 hgood ↦ ?_⟩
  have ht1 : t ≤ 1 := by linarith
  have hs := two_le_s ht ht4
  have hL := log_inv_t_ge ht ht4
  have hsL : 0 ≤ (√t)⁻¹ * Real.log (1 / t) := by positivity
  have hBt : 0 ≤ B / t := by positivity
  obtain ⟨h, k, hco, hk1, hkN, hα⟩ := N71.n71_d_dirichlet ht ht4 θ
  obtain ⟨kn, rfl⟩ : ∃ kn : ℕ, k = kn := ⟨k.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  have hkn1 : 1 ≤ kn := by exact_mod_cast hk1
  have hkr : (1 : ℝ) ≤ kn := by exact_mod_cast hkn1
  set σ := (π * h / kn - θ) / t with hσdef
  have hq : cexp (-t + θ * I) = cexp (π * I * h / kn) * cexp (-(t * (1 + σ * I))) := by
    rw [← Complex.exp_add]; congr 1
    simp only [hσdef]
    have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have : (kn : ℂ) ≠ 0 := by exact_mod_cast (by omega : kn ≠ 0)
    push_cast; field_simp; ring
  by_cases hsh : kn ≤ K ∧ |σ| ≤ σm
  · -- the sharp bound
    have hb := hC₁ h kn hkn1 hsh.1 (by exact_mod_cast hco) t σ ht (by linarith) hsh.2
      (hgood h kn hkn1 hsh.1 (by exact_mod_cast hco) hsh.2)
    rw [hq]
    have hpoly := N71.n71_d_poly_le ht ht4 (by positivity : (0 : ℝ) < D)
      (by positivity : (0 : ℝ) ≤ D)
    calc _ ≤ C₁ * t ^ (-C₁) * Real.exp (B / t) := hb
      _ ≤ D * t ^ (-D) * Real.exp (B / t) := by
          exact mul_le_mul_of_nonneg_right (N44.n44_rpow_mono (C := C₁) (D := D) ht ht1
            (le_add_of_nonneg_right zero_le_one)) (Real.exp_pos _).le
      _ ≤ Real.exp ((|Real.log D| + D) * (√t)⁻¹ * Real.log (1 / t)) * Real.exp (B / t) := by
          gcongr
      _ = Real.exp (B / t + (|Real.log D| + D) * ((√t)⁻¹ * Real.log (1 / t))) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ _ := by
          refine Real.exp_le_exp.2 ?_
          have : (|Real.log D| + D) * ((√t)⁻¹ * Real.log (1 / t)) ≤
              (|Real.log D| + D + 41 + |Real.log (1 / 2)|) * ((√t)⁻¹ * Real.log (1 / t)) :=
            mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (Real.log (1 / 2))]) hsL
          nlinarith
  · -- the crude bound
    have hP := N44.n44_P265 (β := 2 * θ) ht ht4 hco hk1 hkN (by simpa using hα)
    set Y := ‖(2 * t : ℂ) - ((2 * θ - 2 * π * h / (kn : ℤ) : ℝ) : ℂ) * I‖ with hY
    have hYa : ∀ a : ℝ, 0 ≤ a → a ≤ |σ| ∨ a ≤ 1 → 2 * a * t ≤ Y := fun a ha hai ↦ by
      refine N71.n71_d_Y_ge ?_
      have e : (2 * θ - 2 * π * h / ((kn : ℤ) : ℝ)) = -(2 * t * σ) := by
        simp only [hσdef]; push_cast; field_simp; ring
      rw [e]
      rcases hai with h1 | h1
      · have : a ^ 2 ≤ σ ^ 2 := by
          rw [← sq_abs σ]; exact pow_le_pow_left₀ ha h1 2
        nlinarith [sq_nonneg t]
      · have : a ^ 2 ≤ 1 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg t), sq_nonneg (t * σ)]
    have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) (hYa 1 zero_le_one (Or.inr le_rfl))
    have hmain : π ^ 2 / (6 * (kn : ℝ) ^ 2 * Y) ≤ B / (2 * t) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hp := Real.pi_pos
      rcases not_and_or.1 hsh with hk | hσ
      · push Not at hk
        have hkK : (K : ℝ) + 1 ≤ kn := by exact_mod_cast hk
        have h1 : π ^ 2 ≤ B * (6 * ((K : ℝ) + 1) ^ 2) := by
          rwa [div_le_iff₀ (by positivity)] at hBK
        have h2 : 2 * t ≤ Y := by simpa using hYa 1 zero_le_one (Or.inr le_rfl)
        have h3 : ((K : ℝ) + 1) ^ 2 ≤ (kn : ℝ) ^ 2 := by gcongr
        have h4 : ((K : ℝ) + 1) ^ 2 * (2 * t) ≤ (kn : ℝ) ^ 2 * Y :=
          mul_le_mul h3 h2 (by positivity) (by positivity)
        have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 6 * B)
        nlinarith
      · push Not at hσ
        have h1 : π ^ 2 ≤ B * (6 * σm) := by rwa [div_le_iff₀ (by positivity)] at hBσ
        have h2 : 2 * σm * t ≤ Y := hYa σm hσm.le (Or.inl hσ.le)
        have h3 : (1 : ℝ) ≤ (kn : ℝ) ^ 2 := by nlinarith
        have h4 : 2 * σm * t ≤ (kn : ℝ) ^ 2 * Y := by nlinarith
        have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 6 * B)
        nlinarith
    have hS : 2 * Smaj t (2 * θ) ≤ B / t + 40 * (√t)⁻¹ * Real.log (1 / t) := by
      have e : (B / t) = 2 * (B / (2 * t)) := by field_simp
      push_cast at hP hmain
      linarith
    refine (n75_b1_P_crude ht).trans ?_
    have hpoly := N71.n71_d_poly_le ht ht4 (A := 1 / 2) (k := 1) (by norm_num) (by norm_num)
    rw [Real.rpow_neg_one] at hpoly
    calc 1 / (2 * t) * Real.exp (2 * Smaj t (2 * θ))
        ≤ Real.exp ((|Real.log (1 / 2)| + 1) * (√t)⁻¹ * Real.log (1 / t)) *
          Real.exp (B / t + 40 * (√t)⁻¹ * Real.log (1 / t)) := by
          gcongr
          · rw [show 1 / (2 * t) = 1 / 2 * t⁻¹ by field_simp]; exact hpoly
      _ = Real.exp (B / t + (|Real.log (1 / 2)| + 41) * ((√t)⁻¹ * Real.log (1 / t))) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ _ := by
          refine Real.exp_le_exp.2 ?_
          have : (|Real.log (1 / 2)| + 41) * ((√t)⁻¹ * Real.log (1 / t)) ≤
              (|Real.log D| + D + 41 + |Real.log (1 / 2)|) * ((√t)⁻¹ * Real.log (1 / t)) :=
            mul_le_mul_of_nonneg_right (by
              have : 0 < D := by positivity
              linarith [abs_nonneg (Real.log D)]) hsL
          nlinarith

end MockTheta.N75
