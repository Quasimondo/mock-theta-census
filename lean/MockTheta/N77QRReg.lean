module

public import MockTheta.N77QRMid
import Mathlib.Tactic

/-!
# Small and large `u = εν`

Without an interval certificate (`k = r + 2`):

* `n77_qr_small`: for `u ≤ 2^{−k²}` the real majorant of the `n`-th term is at most
  `K^k·C·(n + 2)^{k−1}·2^{−ν}`: `(Q; Q)_ν ≤ u^ν` (`QSeries.Analytic.qPoch_le_small`) and every
  Gaussian binomial is at most `2^{a + c}` (exponent `ν·(k − 1)k·log 2` for the chain sum);
* `n77_qr_large`: for `u ≥ U` with `−U/2 + (k − 1)π²/(6U) ≤ −δ` it is at most
  `K^k·(n + 2)^{k−1}·e^{−δν}`: every Gaussian binomial is at most `e^{π²/(6ε)}`
  (`QSeries.Analytic.qChoose_le_exp_pi`) and `ρ^M ≤ e^{−uν/2}`.
-/

@[expose] public section

open Finset Real QSeries.Analytic
open scoped QTheory

noncomputable section

namespace MockTheta.N77

/-- The coefficients for small `u`: every binomial at most `2^{a + c}`. -/
def n77_qr_kapS : n77_qr_Coef where
  t _ := 0
  a _ := log 2
  γ _ := log 2
  w _ := 0
  tg := 0
  ag := log 2
  γg := log 2

lemma n77_qr_kapS_Mf : ∀ r i, n77_qr_kapS.Mf r i = (r + 1) * log 2
  | 0, _ => by simp [n77_qr_Coef.Mf, n77_qr_kapS]
  | r + 1, i => by
    rw [n77_qr_Coef.Mf, n77_qr_kapS_Mf r (i + 1)]; simp [n77_qr_kapS]; ring

lemma n77_qr_kapS_Af : ∀ r i, n77_qr_kapS.Af r i = log 2
  | 0, _ => rfl
  | _ + 1, _ => rfl

lemma n77_qr_kapS_Ev : ∀ r i, n77_qr_kapS.Ev r i = (1 + r * (r + 1)) * log 2
  | 0, _ => by simp [n77_qr_Coef.Ev, n77_qr_kapS]
  | r + 1, i => by
    have hl := log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    have hs : n77_qr_kapS.sv r i = 2 * (r + 1) * log 2 := by
      rw [n77_qr_Coef.sv, n77_qr_kapS_Af, n77_qr_kapS_Mf]; simp [n77_qr_kapS]; ring
    rw [n77_qr_Coef.Ev, hs, n77_qr_kapS_Ev r (i + 1), max_eq_left (by positivity)]
    simp [n77_qr_kapS]; ring

/-- `exp(−1/2) ≥ 1/2`. -/
lemma n77_qr_half_le : (1 / 2 : ℝ) ≤ exp (-(1 / 2)) := by
  have := add_one_le_exp (-(1 / 2)); linarith

/-- **Small `u`.** -/
theorem n77_qr_small {r m : ℕ} (hm : 0 < m) {K : ℝ} (hK : 0 ≤ K) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) {δ : ℝ} (hδ : δ ≤ 1 / 2) {n N M ν b ℓ : ℕ} (hX : (N : ℝ) / m ≤ ν + 1)
    (hNn : N ≤ n + 1) (hu : -log (ρ ^ (m * m)) * ν ≤ (1 / 2) ^ ((r + 2) ^ 2)) :
    ρ ^ M * (∏ l ∈ range ν, (1 - (ρ ^ (m * m)) ^ (l + 1))) *
      N6.n6_t278_cs (n77_qr_fac K ρ m) b ℓ N (n77_qr_g K ρ m N) (r + 1) 0 0 0 ≤
      K ^ (r + 2) * exp (n77_qr_kapS.E1 r 1 + n77_qr_kapS.Mf r 1 +
        max (-0 - n77_qr_kapS.Af r 1 + 2 * n77_qr_kapS.Mf r 1) 0) *
        ((n : ℝ) + 2) ^ (r + 1) * exp (-δ) ^ ν := by
  set Q := ρ ^ (m * m) with hQ
  have hQ0 : 0 < Q := by positivity
  have hQ1 : Q < 1 := pow_lt_one₀ hρ0.le hρ1 (by positivity)
  have hl := log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  set κ := n77_qr_kapS
  have hf : ∀ i p p' c, 1 ≤ i → i ≤ r → p ≤ p' → p' ≤ N → 0 ≤ n77_qr_fac K ρ m p p' c ∧
      n77_qr_fac K ρ m p p' c ≤ K * exp (ν * κ.t i + κ.a i * ((p' : ℝ) / m - p / m) +
        κ.γ i * ((c : ℝ) / m) - κ.w i * ((p' : ℝ) / m)) := by
    intro i p p' c _ _ hpp' _
    have hb := qChoose_real_le_choose hQ0.le hQ1.le ((p' - p) / m + c / m) ((p' - p) / m)
    refine ⟨by unfold n77_qr_fac; have := hb.1; positivity, ?_⟩
    have h2 := qChoose_le_two_pow hQ0.le hQ1.le ((p' - p) / m) (c / m)
    have hA := n77_qr_div_sub_le (m := m) hpp'
    have hC : (((c / m : ℕ)) : ℝ) ≤ (c : ℝ) / m := Nat.cast_div_le
    have h3 : (2 : ℝ) ^ ((p' - p) / m + c / m) ≤
        exp (log 2 * ((p' : ℝ) / m - p / m) + log 2 * ((c : ℝ) / m)) := by
      rw [← rpow_natCast, rpow_def_of_pos (by norm_num)]
      apply exp_le_exp.2; push_cast; nlinarith
    have hρp : ρ ^ (p' ^ 2) ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
    unfold n77_qr_fac
    calc K * ρ ^ (p' ^ 2) * qChoose Q ((p' - p) / m + c / m) ((p' - p) / m)
        ≤ K * 1 * exp (log 2 * ((p' : ℝ) / m - p / m) + log 2 * ((c : ℝ) / m)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hρp hK) (h2.trans h3) hb.1 (by positivity)
      _ = _ := by simp [κ, n77_qr_kapS]
  have hg : ∀ p c, p ≤ N → 0 ≤ n77_qr_g K ρ m N p c ∧
      n77_qr_g K ρ m N p c ≤ K * exp (ν * κ.tg + κ.ag * ((N : ℝ) / m - p / m) +
        κ.γg * ((c : ℝ) / m)) := by
    intro p c hp
    have hb := qChoose_real_le_choose hQ0.le hQ1.le ((N - p) / m + c / m) ((N - p) / m)
    refine ⟨by unfold n77_qr_g; have := hb.1; positivity, ?_⟩
    have h2 := qChoose_le_two_pow hQ0.le hQ1.le ((N - p) / m) (c / m)
    have hA := n77_qr_div_sub_le (m := m) hp
    have hC : (((c / m : ℕ)) : ℝ) ≤ (c : ℝ) / m := Nat.cast_div_le
    have h3 : (2 : ℝ) ^ ((N - p) / m + c / m) ≤
        exp (log 2 * ((N : ℝ) / m - p / m) + log 2 * ((c : ℝ) / m)) := by
      rw [← rpow_natCast, rpow_def_of_pos (by norm_num)]
      apply exp_le_exp.2; push_cast; nlinarith
    unfold n77_qr_g
    calc K * qChoose Q ((N - p) / m + c / m) ((N - p) / m)
        ≤ K * exp (log 2 * ((N : ℝ) / m - p / m) + log 2 * ((c : ℝ) / m)) :=
          mul_le_mul_of_nonneg_left (h2.trans h3) hK
      _ = _ := by simp [κ, n77_qr_kapS]
  have htop : ∀ p, p ≤ N → 0 ≤ n77_qr_fac K ρ m 0 p 0 ∧ n77_qr_fac K ρ m 0 p 0 ≤
      K * exp (ν * 0 - 0 * ((p : ℝ) / m)) := by
    intro p _
    have e : n77_qr_fac K ρ m 0 p 0 = K * ρ ^ (p ^ 2) := by
      simp [n77_qr_fac, qChoose_self]
    rw [e]
    refine ⟨by positivity, ?_⟩
    simp only [mul_zero, zero_mul, sub_zero, exp_zero, mul_one]
    exact mul_le_of_le_one_right hK (pow_le_one₀ hρ0.le hρ1.le)
  obtain ⟨hcs0, hcs⟩ := n77_qr_top b ℓ N m hm (n77_qr_fac K ρ m) (n77_qr_g K ρ m N) κ r ν K K
    0 0 hK hK hX (fun _ _ _ ↦ hl) hl hl hf hg htop
  have hP0 : 0 ≤ ∏ l ∈ range ν, (1 - Q ^ (l + 1)) :=
    prod_nonneg fun l _ ↦ by rw [sub_nonneg]; exact pow_le_one₀ hQ0.le hQ1.le
  have hP := (qPoch_le_small hQ0 hQ1.le ν).trans
    (pow_le_pow_left₀ (mul_nonneg (neg_nonneg.2 (log_nonpos hQ0.le hQ1.le)) (Nat.cast_nonneg _))
      hu ν)
  have hR : ρ ^ M ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
  -- the exponent
  have hEv : ν * (0 + κ.Ev r 1 + max (-0 - κ.Af r 1 + 2 * κ.Mf r 1) 0) =
      ν * ((r + 1) * (r + 2) * log 2) := by
    rw [n77_qr_kapS_Ev, n77_qr_kapS_Af, n77_qr_kapS_Mf, max_eq_left (by
      have : (0 : ℝ) ≤ 2 * r + 1 := by positivity
      nlinarith)]
    ring
  have hrate : ((1 / 2 : ℝ) ^ ((r + 2) ^ 2)) ^ ν * exp (ν * ((r + 1) * (r + 2) * log 2)) ≤
      exp (-δ) ^ ν := by
    have e : exp (ν * ((r + 1) * (r + 2) * log 2)) = ((2 : ℝ) ^ ((r + 1) * (r + 2))) ^ ν := by
      rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul (by norm_num), rpow_def_of_pos
        (by norm_num)]
      congr 1; push_cast; ring
    rw [e, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have h1 : (1 / 2 : ℝ) ^ ((r + 2) ^ 2) * 2 ^ ((r + 1) * (r + 2)) = (1 / 2) ^ (r + 2) := by
      rw [show (r + 2) ^ 2 = (r + 2) + (r + 1) * (r + 2) by ring, pow_add, mul_assoc,
        ← mul_pow]
      norm_num
    rw [h1]
    calc (1 / 2 : ℝ) ^ (r + 2) ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num)
          (by omega)
      _ ≤ exp (-(1 / 2)) := n77_qr_half_le
      _ ≤ exp (-δ) := exp_le_exp.2 (by linarith)
  have hN1 : ((N : ℝ) + 1) ≤ n + 2 := by
    have : (N : ℝ) ≤ n + 1 := by exact_mod_cast hNn
    linarith
  rw [hEv] at hcs
  set E := κ.E1 r 1 + κ.Mf r 1 + max (-0 - κ.Af r 1 + 2 * κ.Mf r 1) 0
  calc ρ ^ M * (∏ l ∈ range ν, (1 - Q ^ (l + 1))) *
        N6.n6_t278_cs (n77_qr_fac K ρ m) b ℓ N (n77_qr_g K ρ m N) (r + 1) 0 0 0
      ≤ 1 * ((1 / 2 : ℝ) ^ ((r + 2) ^ 2)) ^ ν * ((K * (N + 1)) ^ r * K * K * (N + 1) *
          exp (ν * ((r + 1) * (r + 2) * log 2) + κ.E1 r 1 + κ.Mf r 1 +
            max (-0 - κ.Af r 1 + 2 * κ.Mf r 1) 0)) :=
        mul_le_mul (mul_le_mul hR hP hP0 zero_le_one) hcs hcs0 (by positivity)
    _ = K ^ (r + 2) * exp E * ((N + 1) ^ (r + 1)) *
        (((1 / 2 : ℝ) ^ ((r + 2) ^ 2)) ^ ν * exp (ν * ((r + 1) * (r + 2) * log 2))) := by
        rw [mul_pow]; simp only [E, exp_add]; ring
    _ ≤ K ^ (r + 2) * exp E * (((n : ℝ) + 2) ^ (r + 1)) * exp (-δ) ^ ν := by gcongr

/-- The coefficients for large `u`: every binomial at most `e^{ντ}`, `τ = π²/(6u)`. -/
def n77_qr_kapL (τ : ℝ) : n77_qr_Coef where
  t _ := τ
  a _ := 0
  γ _ := 0
  w _ := 0
  tg := τ
  ag := 0
  γg := 0

lemma n77_qr_kapL_Mf (τ : ℝ) : ∀ r i, (n77_qr_kapL τ).Mf r i = 0
  | 0, _ => rfl
  | r + 1, i => by rw [n77_qr_Coef.Mf, n77_qr_kapL_Mf τ r (i + 1)]; simp [n77_qr_kapL]

lemma n77_qr_kapL_Af (τ : ℝ) : ∀ r i, (n77_qr_kapL τ).Af r i = 0
  | 0, _ => rfl
  | _ + 1, _ => rfl

lemma n77_qr_kapL_Ev (τ : ℝ) : ∀ r i, (n77_qr_kapL τ).Ev r i = (r + 1) * τ
  | 0, _ => by simp [n77_qr_Coef.Ev, n77_qr_kapL]
  | r + 1, i => by
    have hs : (n77_qr_kapL τ).sv r i = 0 := by
      rw [n77_qr_Coef.sv, n77_qr_kapL_Af, n77_qr_kapL_Mf]; simp [n77_qr_kapL]
    rw [n77_qr_Coef.Ev, hs, n77_qr_kapL_Ev τ r (i + 1)]
    simp [n77_qr_kapL]; ring

lemma n77_qr_kapL_E1 (τ : ℝ) : ∀ r i, (n77_qr_kapL τ).E1 r i = 0
  | 0, _ => rfl
  | r + 1, i => by
    have hs : (n77_qr_kapL τ).sv r i = 0 := by
      rw [n77_qr_Coef.sv, n77_qr_kapL_Af, n77_qr_kapL_Mf]; simp [n77_qr_kapL]
    rw [n77_qr_Coef.E1, hs, n77_qr_kapL_E1 τ r (i + 1), n77_qr_kapL_Mf]; simp

/-- **Large `u`.** -/
theorem n77_qr_large {r m : ℕ} (hm : 0 < m) {K : ℝ} (hK : 0 ≤ K) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) {δ U : ℝ} (hU0 : 0 < U)
    (hU : -(U / 2) + (r + 1) * (π ^ 2 / 6 / U) ≤ -δ) {n N M ν b ℓ : ℕ}
    (hM : ((m : ℝ) * ν) ^ 2 ≤ 2 * M) (hX : (N : ℝ) / m ≤ ν + 1) (hNn : N ≤ n + 1)
    (hu : U ≤ -log (ρ ^ (m * m)) * ν) :
    ρ ^ M * (∏ l ∈ range ν, (1 - (ρ ^ (m * m)) ^ (l + 1))) *
      N6.n6_t278_cs (n77_qr_fac K ρ m) b ℓ N (n77_qr_g K ρ m N) (r + 1) 0 0 0 ≤
      K ^ (r + 2) * ((n : ℝ) + 2) ^ (r + 1) * exp (-δ) ^ ν := by
  set Q := ρ ^ (m * m) with hQ
  have hQ0 : 0 < Q := by positivity
  have hQ1 : Q < 1 := pow_lt_one₀ hρ0.le hρ1 (by positivity)
  set ε := -log Q with hε
  have hε0 : 0 < ε := neg_pos.2 (log_neg hQ0 hQ1)
  have hν1 : 1 ≤ ν := by
    rcases Nat.eq_zero_or_pos ν with h | h
    · subst h; simp at hu; linarith
    · exact h
  have hν' : (0 : ℝ) < ν := by exact_mod_cast hν1
  set u := ε * ν with hu_def
  have hu0 : 0 < u := by positivity
  set τ := π ^ 2 / 6 / u with hτ
  have hντ : π ^ 2 / 6 / ε = ν * τ := by rw [hτ, hu_def]; field_simp
  set κ := n77_qr_kapL τ
  have hf : ∀ i p p' c, 1 ≤ i → i ≤ r → p ≤ p' → p' ≤ N → 0 ≤ n77_qr_fac K ρ m p p' c ∧
      n77_qr_fac K ρ m p p' c ≤ K * exp (ν * κ.t i + κ.a i * ((p' : ℝ) / m - p / m) +
        κ.γ i * ((c : ℝ) / m) - κ.w i * ((p' : ℝ) / m)) := by
    intro i p p' c _ _ _ _
    have hb := qChoose_real_le_choose hQ0.le hQ1.le ((p' - p) / m + c / m) ((p' - p) / m)
    refine ⟨by unfold n77_qr_fac; have := hb.1; positivity, ?_⟩
    have h2 := qChoose_le_exp_pi hQ0 hQ1 ((p' - p) / m) (c / m)
    rw [← hε, hντ] at h2
    have hρp : ρ ^ (p' ^ 2) ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
    unfold n77_qr_fac
    calc K * ρ ^ (p' ^ 2) * qChoose Q ((p' - p) / m + c / m) ((p' - p) / m)
        ≤ K * 1 * exp (ν * τ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hρp hK) h2 hb.1 (by positivity)
      _ = _ := by simp [κ, n77_qr_kapL]
  have hg : ∀ p c, p ≤ N → 0 ≤ n77_qr_g K ρ m N p c ∧
      n77_qr_g K ρ m N p c ≤ K * exp (ν * κ.tg + κ.ag * ((N : ℝ) / m - p / m) +
        κ.γg * ((c : ℝ) / m)) := by
    intro p c _
    have hb := qChoose_real_le_choose hQ0.le hQ1.le ((N - p) / m + c / m) ((N - p) / m)
    refine ⟨by unfold n77_qr_g; have := hb.1; positivity, ?_⟩
    have h2 := qChoose_le_exp_pi hQ0 hQ1 ((N - p) / m) (c / m)
    rw [← hε, hντ] at h2
    unfold n77_qr_g
    calc K * qChoose Q ((N - p) / m + c / m) ((N - p) / m) ≤ K * exp (ν * τ) :=
          mul_le_mul_of_nonneg_left h2 hK
      _ = _ := by simp [κ, n77_qr_kapL]
  have htop : ∀ p, p ≤ N → 0 ≤ n77_qr_fac K ρ m 0 p 0 ∧ n77_qr_fac K ρ m 0 p 0 ≤
      K * exp (ν * 0 - 0 * ((p : ℝ) / m)) := by
    intro p _
    have e : n77_qr_fac K ρ m 0 p 0 = K * ρ ^ (p ^ 2) := by
      simp [n77_qr_fac, qChoose_self]
    rw [e]
    refine ⟨by positivity, ?_⟩
    simp only [mul_zero, zero_mul, sub_zero, exp_zero, mul_one]
    exact mul_le_of_le_one_right hK (pow_le_one₀ hρ0.le hρ1.le)
  obtain ⟨hcs0, hcs⟩ := n77_qr_top b ℓ N m hm (n77_qr_fac K ρ m) (n77_qr_g K ρ m N) κ r ν K K
    0 0 hK hK hX (fun _ _ _ ↦ le_rfl) le_rfl le_rfl hf hg htop
  simp only [κ, n77_qr_kapL_Ev, n77_qr_kapL_Af, n77_qr_kapL_Mf, n77_qr_kapL_E1] at hcs
  have hP0 : 0 ≤ ∏ l ∈ range ν, (1 - Q ^ (l + 1)) :=
    prod_nonneg fun l _ ↦ by rw [sub_nonneg]; exact pow_le_one₀ hQ0.le hQ1.le
  have hP : ∏ l ∈ range ν, (1 - Q ^ (l + 1)) ≤ 1 :=
    Finset.prod_le_one₀ (fun l _ ↦ by rw [sub_nonneg]; exact pow_le_one₀ hQ0.le hQ1.le)
      fun l _ ↦ by have := pow_nonneg hQ0.le (l + 1); linarith
  have hR := n77_qr_rho_main hρ0 hρ1 hm hM (le_refl u)
  -- the rate
  have hrate : -(u * ν / 2) + ν * ((r + 1) * τ) ≤ ν * (-δ) := by
    have h1 : τ ≤ π ^ 2 / 6 / U := div_le_div_of_nonneg_left (by positivity) hU0
      (by rw [hu_def]; exact hu)
    have h2 : -(u / 2) + (r + 1) * τ ≤ -δ := by
      have : (r + 1 : ℝ) * τ ≤ (r + 1) * (π ^ 2 / 6 / U) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have : U ≤ u := hu
      linarith
    nlinarith
  have hN1 : ((N : ℝ) + 1) ≤ n + 2 := by
    have : (N : ℝ) ≤ n + 1 := by exact_mod_cast hNn
    linarith
  calc ρ ^ M * (∏ l ∈ range ν, (1 - Q ^ (l + 1))) *
        N6.n6_t278_cs (n77_qr_fac K ρ m) b ℓ N (n77_qr_g K ρ m N) (r + 1) 0 0 0
      ≤ exp (-(u * ν / 2)) * 1 * ((K * (N + 1)) ^ r * K * K * (N + 1) *
          exp (ν * (0 + (r + 1) * τ + max (-0 - 0 + 2 * 0) 0) + 0 + 0 +
            max (-0 - 0 + 2 * 0) 0)) :=
        mul_le_mul (mul_le_mul hR hP hP0 (by positivity)) hcs hcs0 (by positivity)
    _ = K ^ (r + 2) * ((N + 1) ^ (r + 1)) * exp (-(u * ν / 2) + ν * ((r + 1) * τ)) := by
        have hz : ν * (0 + (r + 1) * τ + max (-0 - 0 + 2 * 0) 0) + 0 + 0 +
            max (-0 - 0 + 2 * 0) (0 : ℝ) = ν * ((r + 1) * τ) := by simp
        rw [hz, mul_pow, show exp (-(u * ν / 2) + ν * ((r + 1) * τ)) =
          exp (-(u * ν / 2)) * exp (ν * ((r + 1) * τ)) from exp_add _ _]
        ring
    _ ≤ K ^ (r + 2) * (((n : ℝ) + 2) ^ (r + 1)) * exp (ν * (-δ)) := by gcongr
    _ = _ := by rw [← exp_nat_mul]

end MockTheta.N77
