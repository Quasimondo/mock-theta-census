module

public import MockTheta.Theorem242
public import MockTheta.N9T249d
import Mathlib.Tactic

/-!
# v241 Theorem 259 (b): `ψ₀` at the roots of unity of even order

For even `m`, `gcd(h, m) = 1`, `ζ = e(h/m)`:
`|ψ₀(ζe^{−t}) − Σ_{n<m/2} ζ^{(n+1)(n+2)/2}(−ζ; ζ)_n| ≤ Ct` for `0 < t ≤ t₀` (`n76_thm259_b`),
and the finite sum is `ψ₀(ζ)`, the series terminating at `n = m/2` (`n76_psi0_root_even`).
The proof is the text's: `ψ₀(q) = Σ_n q^{(n+1)(n+2)/2}(−q; q)_n`, the terms `n ≥ m/2` bounded by
those of `F(1; q)` (`|q| ≤ 1`, the tail bound of Theorem 242 of v231, `tail_term_le`), the
terms `n < m/2` moving by `O(t)`.
-/

@[expose] public section

open Complex Finset
open scoped Real QTheory

noncomputable section

namespace MockTheta.N76

open MockTheta.V231 MockTheta.N6

lemma n76_qpoch_eq (q : ℂ) (n : ℕ) : (-q; q)_n = pochN q n := by
  unfold qPochhammer pochN
  refine prod_congr rfl fun k _ ↦ ?_
  rw [pow_succ]; ring

lemma n76_tri_succ (n : ℕ) : (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
  rw [show (n + 1) * (n + 2) = n * (n + 1) + (n + 1) * 2 by ring,
    Nat.add_mul_div_right _ _ (by norm_num)]

/-- A head term moves by at most `(k + n²)·2ⁿ·t`. -/
lemma n76_head_le {ζ : ℂ} (hζ : ‖ζ‖ = 1) {t : ℝ} (ht : 0 < t) (k n : ℕ) :
    ‖(ζ * (Real.exp (-t) : ℂ)) ^ k * pochN (ζ * (Real.exp (-t) : ℂ)) n -
        ζ ^ k * pochN ζ n‖ ≤ (k + n ^ 2) * 2 ^ n * t := by
  set e := Real.exp (-t)
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := by
    have := Real.exp_le_exp.2 (show -t ≤ 0 by linarith); rwa [Real.exp_zero] at this
  have hdiff : ∀ k : ℕ, ‖(ζ * (e : ℂ)) ^ k - ζ ^ k‖ ≤ k * t := fun k ↦ by
    rw [mul_pow,
      show ζ ^ k * (e : ℂ) ^ k - ζ ^ k = ζ ^ k * ((e ^ k - 1 : ℝ) : ℂ) by push_cast; ring,
      norm_mul, norm_pow, hζ, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith [pow_le_one₀ he0.le he1 (n := k)])]
    have := one_sub_exp_le (k * t)
    rw [show e ^ k = Real.exp (-(k * t)) by rw [← Real.exp_nat_mul]; ring_nf]
    linarith
  have hA : ‖pochN (ζ * (e : ℂ)) n‖ ≤ 2 ^ n := by
    rw [pochN, norm_prod]
    calc _ ≤ ∏ _k ∈ range n, (2 : ℝ) := prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          fun k _ ↦ norm_one_add_pow_le _ hζ he0.le he1 _
      _ = 2 ^ n := by rw [prod_const, card_range]
  have hAB : ‖pochN (ζ * (e : ℂ)) n - pochN ζ n‖ ≤ n * 2 ^ n * (n * t) :=
    norm_prod_sub_le _ _ (by positivity) n fun k hk ↦ ⟨norm_one_add_pow_le _ hζ he0.le he1 _,
      by simpa using norm_one_add_pow_le ζ hζ zero_le_one le_rfl (k + 1),
      by
        rw [add_sub_add_left_eq_sub]
        refine (hdiff (k + 1)).trans ?_
        gcongr; exact_mod_cast hk⟩
  rw [show (ζ * (e : ℂ)) ^ k * pochN (ζ * (e : ℂ)) n - ζ ^ k * pochN ζ n =
      ((ζ * (e : ℂ)) ^ k - ζ ^ k) * pochN (ζ * (e : ℂ)) n +
        ζ ^ k * (pochN (ζ * (e : ℂ)) n - pochN ζ n) by ring]
  calc _ ≤ ‖(ζ * (e : ℂ)) ^ k - ζ ^ k‖ * ‖pochN (ζ * (e : ℂ)) n‖ +
        ‖ζ ^ k‖ * ‖pochN (ζ * (e : ℂ)) n - pochN ζ n‖ := by
        rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
    _ ≤ (k * t) * 2 ^ n + 1 * (n * 2 ^ n * (n * t)) := by
        rw [norm_pow, hζ, one_pow]
        gcongr
        exact hdiff k
    _ = _ := by ring

/-- **Theorem 259 (b)** of v241: let `m` be even, `gcd(h, m) = 1`, `ζ = e(h/m)`. There are
`t₀ > 0` and `C` depending on `m` only such that for `0 < t ≤ t₀`
`|ψ₀(ζe^{−t}) − Σ_{n=0}^{m/2−1} ζ^{(n+1)(n+2)/2}(−ζ; ζ)_n| ≤ Ct`; the finite sum is `ψ₀(ζ)`
(`n76_psi0_root_even`); combined in `n76_thm259_b_lim`. -/
theorem n76_thm259_b (m : ℕ) (hm0 : 0 < m) (hm : Even m) :
    ∃ t₀ > 0, ∃ C : ℝ, ∀ h : ℕ, h.Coprime m → ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖n6_c101_psi0 (zeta h m * cexp (-t)) -
        ∑ n ∈ range (m / 2), zeta h m ^ ((n + 1) * (n + 2) / 2) * (-zeta h m; zeta h m)_n‖ ≤
        C * t := by
  obtain ⟨δ, hδ, hδm⟩ := exists_delta hm0
  obtain ⟨s, hs0, hs1, hsn⟩ := floor_geom hm0
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  set K₁ : ℝ := m / 2 * 4 ^ m * (5 / 2) * (10 / 9)
  refine ⟨δ / (16 * m ^ 2), by positivity,
    ∑ n ∈ range (m / 2), (((n + 1) * (n + 2) / 2 : ℕ) + (n : ℝ) ^ 2) * 2 ^ n + K₁ / (1 - s),
    fun h hh t ht htt ↦ ?_⟩
  have hζ := zeta_prim hm0 hh
  have hn1 : ‖zeta h m‖ = 1 := norm_eq_one_of_pow_eq_one hζ.pow_eq_one hm0.ne'
  -- `(1 + mt/δ)^{m−1} ≤ 16/15`
  have ht16 : (1 + m * t / δ) ^ (m - 1) ≤ 16 / 15 := by
    have hx : m * t / δ ≤ 1 / (16 * m) := by
      rw [div_le_div_iff₀ hδ (by positivity)]
      have := mul_le_mul_of_nonneg_left htt (by positivity : (0 : ℝ) ≤ 16 * m ^ 2)
      field_simp at this
      nlinarith
    have h1 : (1 + m * t / δ) ^ (m - 1) ≤ (1 + m * t / δ) ^ m :=
      pow_le_pow_right₀ (by have : 0 ≤ m * t / δ := by positivity
                            linarith) (Nat.sub_le m 1)
    have h2 : (1 + m * t / δ) ^ m ≤ Real.exp (m * (m * t / δ)) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (m * t / δ)]) m
    have h3 : Real.exp (m * (m * t / δ)) ≤ Real.exp (1 / 16) := by
      refine Real.exp_le_exp.2 ?_
      calc (m : ℝ) * (m * t / δ) ≤ m * (1 / (16 * m)) := by gcongr
        _ = 1 / 16 := by field_simp
    have h4 : Real.exp (1 / 16) ≤ 16 / 15 := by
      have := Real.add_one_le_exp (-(1 / 16))
      have hx : Real.exp (1 / 16) * Real.exp (-(1 / 16)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos (1 / 16)]
    linarith
  have hq : zeta h m * cexp (-t) = zeta h m * (Real.exp (-t) : ℂ) := by
    rw [ofReal_exp]; push_cast; ring_nf
  rw [hq]
  set q := zeta h m * (Real.exp (-t) : ℂ)
  have hqn : ‖q‖ ≤ 1 := by
    rw [norm_mul, hn1, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (by linarith)
  set f : ℕ → ℂ := fun n ↦ q ^ ((n + 1) * (n + 2) / 2) * (-q; q)_n
  have hterm : ∀ n : ℕ, ‖f n‖ ≤
      ‖(1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) * pochN q n‖ := fun n ↦ by
    simp only [f]
    rw [n76_qpoch_eq, n76_tri_succ, pow_add, one_pow, one_mul, norm_mul, norm_mul, norm_mul]
    have h0 : 0 ≤ ‖q ^ (n * (n + 1) / 2)‖ * ‖pochN q n‖ := by positivity
    have h1 : ‖q ^ (n + 1)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hqn
    calc ‖q ^ (n * (n + 1) / 2)‖ * ‖q ^ (n + 1)‖ * ‖pochN q n‖ =
        ‖q ^ (n * (n + 1) / 2)‖ * ‖pochN q n‖ * ‖q ^ (n + 1)‖ := by ring
      _ ≤ ‖q ^ (n * (n + 1) / 2)‖ * ‖pochN q n‖ * 1 := mul_le_mul_of_nonneg_left h1 h0
      _ = _ := mul_one _
  have htail : ∀ n : ℕ, ‖f (n + m / 2)‖ ≤ t * K₁ * s ^ n := fun n ↦
    (hterm _).trans ((tail_term_le hm0 hm hh hδ hδm ht ht16 hsn (z := 1) (by simp)
      (by omega)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs0 hs1.le (Nat.le_add_right n (m / 2)))
        (by positivity)))
  have hg : HasSum (fun n : ℕ ↦ t * K₁ * s ^ n) (t * K₁ / (1 - s)) := by
    have := (hasSum_geometric_of_lt_one hs0 hs1).mul_left (t * K₁)
    simpa [div_eq_mul_inv] using this
  have hsf : Summable f :=
    (summable_nat_add_iff (m / 2)).1 (Summable.of_norm_bounded hg.summable htail)
  rw [n6_c101_psi0, ← hsf.sum_add_tsum_nat_add (m / 2), add_sub_right_comm, ← sum_sub_distrib]
  calc _ ≤ ‖∑ n ∈ range (m / 2), (f n -
          zeta h m ^ ((n + 1) * (n + 2) / 2) * (-zeta h m; zeta h m)_n)‖
        + ‖∑' n : ℕ, f (n + m / 2)‖ := norm_add_le _ _
    _ ≤ ∑ n ∈ range (m / 2), (((n + 1) * (n + 2) / 2 : ℕ) + (n : ℝ) ^ 2) * 2 ^ n * t +
        t * K₁ / (1 - s) := by
        gcongr
        · refine (norm_sum_le _ _).trans (sum_le_sum fun n _ ↦ ?_)
          simp only [f, n76_qpoch_eq]
          exact n76_head_le hn1 ht _ n
        · exact tsum_of_norm_bounded hg htail
    _ = _ := by rw [← sum_mul]; field_simp

/-- For even `m` the series `ψ₀(ζ)` terminates: `(−ζ; ζ)_n = 0` for `n ≥ m/2`. -/
theorem n76_psi0_root_even {m h : ℕ} (hm0 : 0 < m) (hm : Even m) (hh : h.Coprime m) :
    n6_c101_psi0 (zeta h m) =
      ∑ n ∈ range (m / 2), zeta h m ^ ((n + 1) * (n + 2) / 2) * (-zeta h m; zeta h m)_n := by
  rw [n6_c101_psi0]
  refine tsum_eq_sum fun n hn ↦ ?_
  rw [mem_range, not_lt] at hn
  have h2 : 2 ≤ m := by obtain ⟨k, hk⟩ := hm; omega
  have h0 : pochN (zeta h m) n = 0 := by
    rw [pochN]
    refine prod_eq_zero (i := m / 2 - 1) (mem_range.2 (by omega)) ?_
    rw [show m / 2 - 1 + 1 = m / 2 by omega, zeta_half hm0 hm hh]; ring
  rw [n76_qpoch_eq, h0, mul_zero]

/-- **Theorem 259 (b)** of v241 with the limit: for even `m` there are `t₀ > 0`, `C` with
`|ψ₀(ζe^{−t}) − ψ₀(ζ)| ≤ Ct` for `0 < t ≤ t₀` and every `ζ = e(h/m)`, `gcd(h, m) = 1`, and
`ψ₀(ζ) = Σ_{n<m/2} ζ^{(n+1)(n+2)/2}(−ζ; ζ)_n`.

Scope: `ψ₀` is `n6_c101_psi0` (the `tsum`), `ζ = zeta h m`, `h` a natural number; the
statement is uniform in `h` (`t₀`, `C` are chosen first).

[formalises: v241 Theorem 259 (b)] -/
theorem n76_thm259_b_lim (m : ℕ) (hm0 : 0 < m) (hm : Even m) :
    ∃ t₀ > 0, ∃ C : ℝ, ∀ h : ℕ, h.Coprime m →
      n6_c101_psi0 (zeta h m) =
        ∑ n ∈ range (m / 2), zeta h m ^ ((n + 1) * (n + 2) / 2) * (-zeta h m; zeta h m)_n ∧
      ∀ t : ℝ, 0 < t → t ≤ t₀ →
        ‖n6_c101_psi0 (zeta h m * cexp (-t)) - n6_c101_psi0 (zeta h m)‖ ≤ C * t := by
  obtain ⟨t₀, ht₀, C, hC⟩ := n76_thm259_b m hm0 hm
  refine ⟨t₀, ht₀, C, fun h hh ↦ ⟨n76_psi0_root_even hm0 hm hh, fun t ht htt ↦ ?_⟩⟩
  rw [n76_psi0_root_even hm0 hm hh]
  exact hC h hh t ht htt

end MockTheta.N76
