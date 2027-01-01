module

public import MockTheta.PropN
public import MockTheta.ForMathlib.ValuedNonarchimedean
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# v161: the rank-2 classes with two factors `1/(−q)`; Lemma P156, Corollary 32, Lemma P157

For a positive definite form `(a, b, c)` and signs (here any `s₁, s₂ ∈ K`), in `K((q))`:
`𝔉(d, e) = Σ_{m,n≥0} s₁^m s₂^n q^{(am² + 2bmn + cn² + dm + en)/2}/((−q; q)_m (−q; q)_n)` and
`Φ_{c,s}(e) = Σ_{n≥0} sⁿ q^{(cn² + en)/2}/(−q; q)_n`.
-/

@[expose] public section

open Filter Topology WithZero Finset
open scoped QTheory LaurentSeries

namespace MockTheta.RK

open MockTheta.Theorem31 MockTheta.PropN

variable {K : Type*} [Field K]

/-- The exponent `(am² + 2bmn + cn² + dm + en)/2`. -/
def rk_E (a b c d e : ℤ) (m n : ℕ) : ℤ :=
  (a * m ^ 2 + 2 * b * m * n + c * n ^ 2 + d * m + e * n) / 2

lemma rk_two_E {a b c d e : ℤ} (hd : Even (d - a)) (he : Even (e - c)) (m n : ℕ) :
    2 * rk_E a b c d e m n = a * m ^ 2 + 2 * b * m * n + c * n ^ 2 + d * m + e * n := by
  refine Int.two_mul_ediv_two_of_even ?_
  obtain ⟨k1, hk1⟩ := hd
  obtain ⟨k2, hk2⟩ := he
  obtain ⟨u, hu⟩ := Int.even_mul_pred_self (m : ℤ)
  obtain ⟨w, hw⟩ := Int.even_mul_pred_self (n : ℤ)
  exact ⟨a * u + b * m * n + c * w + (a + k1) * m + (c + k2) * n, by
    linear_combination a * hu + c * hw + (m : ℤ) * hk1 + (n : ℤ) * hk2⟩

/-- The terms of `𝔉(d, e)`. -/
noncomputable def rk_t (a b c : ℤ) (s₁ s₂ : K) (d e : ℤ) (p : ℕ × ℕ) : K⸨X⸩ :=
  HahnSeries.C s₁ ^ p.1 * HahnSeries.C s₂ ^ p.2 * (pp : K⸨X⸩) ^ rk_E a b c d e p.1 p.2 /
    ((-pp; pp)_p.1 * (-pp; pp)_p.2)

/-- `𝔉(d, e)`. -/
noncomputable def rk_F (a b c : ℤ) (s₁ s₂ : K) (d e : ℤ) : K⸨X⸩ := ∑' p, rk_t a b c s₁ s₂ d e p

/-- The terms of `Φ_{c,s}(e)`. -/
noncomputable def rk_φ (c : ℤ) (s : K) (e : ℤ) (n : ℕ) : K⸨X⸩ :=
  HahnSeries.C s ^ n * (pp : K⸨X⸩) ^ ((c * n ^ 2 + e * n) / 2) / (-pp; pp)_n

/-- `Φ_{c,s}(e)`. -/
noncomputable def rk_Φ (c : ℤ) (s : K) (e : ℤ) : K⸨X⸩ := ∑' n, rk_φ c s e n

lemma rk_v_negpp : Valued.v (-pp : K⸨X⸩) < 1 := by rw [Valuation.map_neg]; exact v_pp_lt_one

lemma rk_v_poch (n : ℕ) : Valued.v ((-pp; pp)_n : K⸨X⸩) = 1 :=
  v_qPoch rk_v_negpp v_pp_lt_one.le n

lemma rk_poch_ne (n : ℕ) : ((-pp; pp)_n : K⸨X⸩) ≠ 0 :=
  qPoch_ne_zero' rk_v_negpp v_pp_lt_one.le n

lemma rk_v_C (s : K) : Valued.v (HahnSeries.C s : K⸨X⸩) ≤ 1 :=
  (LaurentSeries.val_le_one_iff_eq_coe K _).2 ⟨PowerSeries.C s, by simp⟩

lemma rk_v_pp_zpow (z : ℤ) : Valued.v ((pp : K⸨X⸩) ^ z) = exp (-z) := by
  rw [map_zpow₀, v_pp, ← exp_zsmul]; simp

lemma rk_v_t (a b c : ℤ) (s₁ s₂ : K) (d e : ℤ) (p : ℕ × ℕ) :
    Valued.v (rk_t a b c s₁ s₂ d e p) ≤ exp (-rk_E a b c d e p.1 p.2) := by
  rw [rk_t, map_div₀, map_mul, map_mul, map_mul, rk_v_poch, rk_v_poch, mul_one, div_one,
    rk_v_pp_zpow, map_pow, map_pow]
  calc _ ≤ 1 * 1 * exp (-rk_E a b c d e p.1 p.2) := by
        gcongr <;> exact pow_le_one₀ zero_le (rk_v_C _)
    _ = _ := by simp

/-- The bound that makes `𝔉` converge: `m, n` are bounded where the exponent is `< D`. -/
lemma rk_bound {a b c d e : ℤ} (ha : 0 < a) (hdisc : 0 < a * c - b ^ 2) (D : ℤ) (m n : ℕ)
    (h : a * m ^ 2 + 2 * b * m * n + c * n ^ 2 + d * m + e * n < 2 * D) :
    (m : ℤ) < (a + c) * |d| + 2 * (a + c) * |D| + ((a + c) * |e|) ^ 2 + 1 ∧
    (n : ℤ) < (a + c) * |e| + 2 * (a + c) * |D| + ((a + c) * |d|) ^ 2 + 1 := by
  have hc : 0 < c := by nlinarith [sq_nonneg b]
  set N := a * m ^ 2 + 2 * b * m * n + c * n ^ 2
  have h1 : (n : ℤ) ^ 2 ≤ a * N := by
    nlinarith [sq_nonneg (a * m + b * n), sq_nonneg (n : ℤ)]
  have h2 : (m : ℤ) ^ 2 ≤ c * N := by
    nlinarith [sq_nonneg (b * m + c * n), sq_nonneg (m : ℤ)]
  have hm0 : (0 : ℤ) ≤ m := by positivity
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hdm : -(|d| * m) ≤ d * m := by nlinarith [neg_abs_le d]
  have hen : -(|e| * n) ≤ e * n := by nlinarith [neg_abs_le e]
  have hN : N < 2 * |D| + |d| * m + |e| * n := by
    have := le_abs_self D; linarith
  have hS : (m : ℤ) ^ 2 + n ^ 2 ≤ (a + c) * (2 * |D| + |d| * m + |e| * n) := by nlinarith
  set A := a + c
  have hA : 0 < A := by omega
  have hDa : 0 ≤ |D| := abs_nonneg D
  have hda : 0 ≤ |d| := abs_nonneg d
  have hea : 0 ≤ |e| := abs_nonneg e
  have hS' : (m : ℤ) ^ 2 + n ^ 2 ≤ 2 * A * |D| + A * |d| * m + A * |e| * n := by
    linarith [hS]
  constructor
  · by_contra hc'
    rw [not_lt] at hc'
    have hq : -(A * |e|) ^ 2 ≤ (n : ℤ) ^ 2 - A * |e| * n := by
      nlinarith [sq_nonneg ((n : ℤ) - A * |e|)]
    have h3 : 1 ≤ (m : ℤ) - A * |d| := by nlinarith [sq_nonneg (A * |e|)]
    have h4 := mul_le_mul_of_nonneg_left h3 hm0
    nlinarith
  · by_contra hc'
    rw [not_lt] at hc'
    have hq : -(A * |d|) ^ 2 ≤ (m : ℤ) ^ 2 - A * |d| * m := by
      nlinarith [sq_nonneg ((m : ℤ) - A * |d|)]
    have h3 : 1 ≤ (n : ℤ) - A * |e| := by nlinarith [sq_nonneg (A * |d|)]
    have h4 := mul_le_mul_of_nonneg_left h3 hn0
    nlinarith

lemma rk_summable {a b c : ℤ} (ha : 0 < a) (hdisc : 0 < a * c - b ^ 2) (s₁ s₂ : K)
    {d e : ℤ} (hd : Even (d - a)) (he : Even (e - c)) :
    Summable (rk_t a b c s₁ s₂ d e) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  set B := ((a + c) * |d| + 2 * (a + c) * |D| + ((a + c) * |e|) ^ 2 + 1).toNat +
    ((a + c) * |e| + 2 * (a + c) * |D| + ((a + c) * |d|) ^ 2 + 1).toNat
  have hfin : {p : ℕ × ℕ | rk_E a b c d e p.1 p.2 < D}.Finite := by
    refine ((Set.finite_Iio B).prod (Set.finite_Iio B)).subset fun p hp ↦ ?_
    simp only [Set.mem_ofPred_eq] at hp
    have h2 := rk_two_E (b := b) hd he p.1 p.2
    obtain ⟨b1, b2⟩ := rk_bound (d := d) (e := e) ha hdisc D p.1 p.2 (by linarith)
    simp only [Set.mem_prod, Set.mem_Iio, B]
    generalize ((a + c) * |d| + 2 * (a + c) * |D| + ((a + c) * |e|) ^ 2 + 1) = X at *
    generalize ((a + c) * |e| + 2 * (a + c) * |D| + ((a + c) * |d|) ^ 2 + 1) = Y at *
    omega
  filter_upwards [hfin.eventually_cofinite_notMem] with p hp
  simp only [not_lt] at hp
  exact (rk_v_t a b c s₁ s₂ d e p).trans (exp_le_exp.2 (neg_le_neg hp))

lemma rk_ev_d2 {a d : ℤ} (hd : Even (d - a)) : Even (d + 2 - a) := by
  rw [show d + 2 - a = (d - a) + 2 by ring]; exact hd.add even_two

lemma rk_ev_2 {a d x : ℤ} (hd : Even (d - a)) : Even (d + 2 * x - a) := by
  rw [show d + 2 * x - a = (d - a) + 2 * x by ring]; exact hd.add (even_two_mul x)

lemma rk_E_d2 {a b c d e : ℤ} (hd : Even (d - a)) (he : Even (e - c)) (m n : ℕ) :
    rk_E a b c (d + 2) e m n = rk_E a b c d e m n + m := by
  have h1 := rk_two_E (a := a) (b := b) (c := c) hd he m n
  have h2 := rk_two_E (a := a) (b := b) (c := c) (rk_ev_d2 hd) he m n
  linarith

lemma rk_E_succ {a b c d e : ℤ} (hd : Even (d - a)) (he : Even (e - c)) (m n : ℕ) :
    rk_E a b c d e (m + 1) n = (a + d) / 2 + rk_E a b c (d + 2 * a) (e + 2 * b) m n := by
  have h1 := rk_two_E (a := a) (b := b) (c := c) hd he (m + 1) n
  have h2 := rk_two_E (a := a) (b := b) (c := c) (rk_ev_2 (x := a) hd) (rk_ev_2 (x := b) he) m n
  have hev : Even (a + d) := by
    rw [show a + d = (d - a) + 2 * a by ring]; exact hd.add (even_two_mul a)
  have h3 : 2 * ((a + d) / 2) = a + d := Int.two_mul_ediv_two_of_even hev
  push_cast at h1
  linarith

lemma rk_t_zero (a b c : ℤ) (s₁ s₂ : K) (d e : ℤ) (n : ℕ) :
    rk_t a b c s₁ s₂ d e (0, n) = rk_φ c s₂ e n := by
  rw [rk_t, rk_φ, rk_E]
  simp only [pow_zero, qPochhammer_zero, one_mul, Nat.cast_zero]
  congr 3; ring

lemma rk_t_add_zero (a b c : ℤ) (s₁ s₂ : K) {d e : ℤ} (hd : Even (d - a)) (he : Even (e - c))
    (n : ℕ) : rk_t a b c s₁ s₂ d e (0, n) + rk_t a b c s₁ s₂ (d + 2) e (0, n) =
      2 * rk_φ c s₂ e n := by
  rw [← rk_t_zero a b c s₁ s₂ d e n, rk_t, rk_t, rk_E_d2 hd he]
  push_cast; ring

lemma rk_t_add_succ (a b c : ℤ) (s₁ s₂ : K) {d e : ℤ} (hd : Even (d - a)) (he : Even (e - c))
    (m n : ℕ) : rk_t a b c s₁ s₂ d e (m + 1, n) + rk_t a b c s₁ s₂ (d + 2) e (m + 1, n) =
      HahnSeries.C s₁ * (pp : K⸨X⸩) ^ ((a + d) / 2) *
        rk_t a b c s₁ s₂ (d + 2 * a) (e + 2 * b) (m, n) := by
  have hu := rk_poch_ne (K := K) (m + 1)
  rw [qPochhammer_succ'] at hu
  have hu' : (1 - -pp * pp ^ m : K⸨X⸩) ≠ 0 := right_ne_zero_of_mul hu
  have hP := rk_poch_ne (K := K) m
  have hPn := rk_poch_ne (K := K) n
  simp only [rk_t]
  rw [rk_E_d2 hd he, rk_E_succ hd he, qPochhammer_succ', zpow_add₀ pp_ne_zero,
    zpow_add₀ pp_ne_zero, show ((m + 1 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) from rfl, zpow_natCast]
  rw [show (1 - -pp * pp ^ m : K⸨X⸩) = 1 + pp ^ (m + 1) by ring] at hu' ⊢
  field_simp
  rw [zpow_add₀ pp_ne_zero]
  ring

lemma rk_summable_φ {a b c : ℤ} (ha : 0 < a) (hdisc : 0 < a * c - b ^ 2) (s₂ : K)
    {e : ℤ} (he : Even (e - c)) : Summable (rk_φ c s₂ e) := by
  have hs := (rk_summable (K := K) ha hdisc 1 s₂ (d := a) (by simp) he).comp_injective
    (i := fun n : ℕ ↦ ((0 : ℕ), n)) fun x y h ↦ by simpa using h
  exact hs.congr fun n ↦ rk_t_zero a b c 1 s₂ a e n

/-- (R1): `𝔉(d, e) + 𝔉(d + 2, e) = 2Φ_{c,s₂}(e) + s₁q^{(a+d)/2}𝔉(d + 2a, e + 2b)`. -/
lemma rk_R1 {a b c : ℤ} (ha : 0 < a) (hdisc : 0 < a * c - b ^ 2) (s₁ s₂ : K) {d e : ℤ}
    (hd : Even (d - a)) (he : Even (e - c)) :
    rk_F a b c s₁ s₂ d e + rk_F a b c s₁ s₂ (d + 2) e = 2 * rk_Φ c s₂ e +
      HahnSeries.C s₁ * (pp : K⸨X⸩) ^ ((a + d) / 2) * rk_F a b c s₁ s₂ (d + 2 * a) (e + 2 * b) := by
  classical
  have hd2 : Even (d + 2 - a) := rk_ev_d2 hd
  have hd' : Even (d + 2 * a - a) := rk_ev_2 hd
  have he' : Even (e + 2 * b - c) := rk_ev_2 he
  have hL := (rk_summable ha hdisc s₁ s₂ hd he).hasSum.add
    (rk_summable ha hdisc s₁ s₂ hd2 he).hasSum
  set g0 : ℕ × ℕ → K⸨X⸩ := fun p ↦ if p.1 = 0 then 2 * rk_φ c s₂ e p.2 else 0
  set g1 : ℕ × ℕ → K⸨X⸩ := fun p ↦ if p.1 = 0 then 0 else HahnSeries.C s₁ *
    (pp : K⸨X⸩) ^ ((a + d) / 2) * rk_t a b c s₁ s₂ (d + 2 * a) (e + 2 * b) (p.1 - 1, p.2)
  have i0 : Function.Injective (fun n : ℕ ↦ ((0 : ℕ), n)) := fun x y h ↦ by simpa using h
  have i1 : Function.Injective (fun p : ℕ × ℕ ↦ (p.1 + 1, p.2)) := fun x y h ↦ by
    simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) h.2
  have h0 : HasSum g0 (2 * rk_Φ c s₂ e) := by
    rw [← i0.hasSum_iff]
    · exact ((rk_summable_φ ha hdisc s₂ he).hasSum.mul_left 2).congr_fun fun n ↦ by simp [g0]
    · intro p hp
      simp only [Set.mem_range, not_exists] at hp
      simp only [g0]
      split_ifs with h
      · exact absurd (Prod.ext h.symm rfl : ((0 : ℕ), p.2) = p) (hp p.2)
      · rfl
  have h1 : HasSum g1 (HahnSeries.C s₁ * (pp : K⸨X⸩) ^ ((a + d) / 2) *
      rk_F a b c s₁ s₂ (d + 2 * a) (e + 2 * b)) := by
    rw [← i1.hasSum_iff]
    · exact ((rk_summable ha hdisc s₁ s₂ hd' he').hasSum.mul_left _).congr_fun fun p ↦ by
        simp [g1]
    · intro p hp
      simp only [Set.mem_range, not_exists] at hp
      by_cases h : p.1 = 0
      · simp [g1, h]
      · exact absurd (Prod.ext (by simp only; omega) rfl : (p.1 - 1 + 1, p.2) = p)
          (hp (p.1 - 1, p.2))
  refine hL.unique ((h0.add h1).congr_fun fun p ↦ ?_)
  obtain ⟨m, n⟩ := p
  rcases m with _ | m
  · simp [g0, g1, rk_t_add_zero a b c s₁ s₂ hd he n]
  · simp only [g0, g1, Nat.add_one_ne_zero, ↓reduceIte, zero_add, Nat.add_sub_cancel]
    exact rk_t_add_succ a b c s₁ s₂ hd he m n

lemma rk_F_swap (a b c : ℤ) (s₁ s₂ : K) (d e : ℤ) :
    rk_F a b c s₁ s₂ d e = rk_F c b a s₂ s₁ e d := by
  rw [rk_F, rk_F, ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  refine tsum_congr fun p ↦ ?_
  simp only [rk_t, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, rk_E]
  rw [show a * (p.2 : ℤ) ^ 2 + 2 * b * p.2 * p.1 + c * p.1 ^ 2 + d * p.2 + e * p.1 =
    c * (p.1 : ℤ) ^ 2 + 2 * b * p.1 * p.2 + a * p.2 ^ 2 + e * p.1 + d * p.2 by ring]
  ring

/-- (R2): `𝔉(d, e) + 𝔉(d, e + 2) = 2Φ_{a,s₁}(d) + s₂q^{(c+e)/2}𝔉(d + 2b, e + 2c)`. -/
lemma rk_R2 {a b c : ℤ} (ha : 0 < a) (hdisc : 0 < a * c - b ^ 2) (s₁ s₂ : K) {d e : ℤ}
    (hd : Even (d - a)) (he : Even (e - c)) :
    rk_F a b c s₁ s₂ d e + rk_F a b c s₁ s₂ d (e + 2) = 2 * rk_Φ a s₁ d +
      HahnSeries.C s₂ * (pp : K⸨X⸩) ^ ((c + e) / 2) * rk_F a b c s₁ s₂ (d + 2 * b) (e + 2 * c) := by
  have hc : 0 < c := by nlinarith [sq_nonneg b]
  rw [rk_F_swap, rk_F_swap a b c s₁ s₂ d (e + 2), rk_F_swap a b c s₁ s₂ (d + 2 * b)]
  exact rk_R1 hc (by linarith) s₂ s₁ he hd

lemma rk_two_φ {c e : ℤ} (he : Even (e - c)) (n : ℕ) :
    2 * ((c * n ^ 2 + e * n) / 2) = c * n ^ 2 + e * n := by
  have := rk_two_E (a := 0) (b := 0) (c := c) (d := 0) (e := e) (by simp) he 0 n
  simp only [rk_E] at this
  simpa using this

/-- `Φ_{c,s}(e) + Φ_{c,s}(e + 2) = 2 + s·q^{(c+e)/2}·Φ_{c,s}(e + 2c)`. -/
lemma rk_RΦ {c : ℤ} (hc : 0 < c) (s : K) {e : ℤ} (he : Even (e - c)) :
    rk_Φ c s e + rk_Φ c s (e + 2) = 2 + HahnSeries.C s * (pp : K⸨X⸩) ^ ((c + e) / 2) *
      rk_Φ c s (e + 2 * c) := by
  have hS := fun e (he : Even (e - c)) ↦
    rk_summable_φ (K := K) (a := 1) (b := 0) one_pos (by simpa using hc) s he
  rw [rk_Φ, rk_Φ, rk_Φ, ← (hS e he).tsum_add (hS _ (rk_ev_d2 he)),
    ((hS e he).add (hS _ (rk_ev_d2 he))).tsum_eq_zero_add, ← tsum_mul_left]
  congr 1
  · simp only [rk_φ, pow_zero, qPochhammer_zero, Nat.cast_zero]
    simp
    norm_num
  · refine tsum_congr fun n ↦ ?_
    have hn := rk_poch_ne (K := K) n
    have hu := rk_poch_ne (K := K) (n + 1)
    rw [qPochhammer_succ'] at hu
    have hu' : (1 - -pp * pp ^ n : K⸨X⸩) ≠ 0 := right_ne_zero_of_mul hu
    rw [show (1 - -pp * pp ^ n : K⸨X⸩) = 1 + pp ^ (n + 1) by ring] at hu'
    have h1 := rk_two_φ he (n + 1)
    have h2 := rk_two_φ (rk_ev_d2 he) (n + 1)
    have h3 := rk_two_φ (rk_ev_2 (x := c) he) n
    have hev : Even (c + e) := by
      rw [show c + e = (e - c) + 2 * c by ring]; exact he.add (even_two_mul c)
    have h4 : 2 * ((c + e) / 2) = c + e := Int.two_mul_ediv_two_of_even hev
    have e1 : (c * ((n + 1 : ℕ) : ℤ) ^ 2 + (e + 2) * ((n + 1 : ℕ) : ℤ)) / 2 =
        (c * ((n + 1 : ℕ) : ℤ) ^ 2 + e * ((n + 1 : ℕ) : ℤ)) / 2 + ((n + 1 : ℕ) : ℤ) := by
      push_cast at h1 h2 ⊢; linarith
    have e2 : (c * ((n + 1 : ℕ) : ℤ) ^ 2 + e * ((n + 1 : ℕ) : ℤ)) / 2 =
        (c + e) / 2 + (c * (n : ℤ) ^ 2 + (e + 2 * c) * n) / 2 := by
      push_cast at h1 h3 ⊢; linarith
    simp only [rk_φ]
    rw [e1, e2, qPochhammer_succ', zpow_add₀ pp_ne_zero, zpow_add₀ pp_ne_zero, zpow_natCast,
      show (1 - -pp * pp ^ n : K⸨X⸩) = 1 + pp ^ (n + 1) by ring]
    field_simp
    rw [zpow_add₀ pp_ne_zero]
    ring

/-- **Lemma P156** (v161): for a positive definite form `(a, b, c)` and `d ≡ a`, `e ≡ c mod 2`,
(R1) `𝔉(d, e) + 𝔉(d + 2, e) = 2Φ_{c,s₂}(e) + s₁q^{(a+d)/2}𝔉(d + 2a, e + 2b)`,
(R2) `𝔉(d, e) + 𝔉(d, e + 2) = 2Φ_{a,s₁}(d) + s₂q^{(c+e)/2}𝔉(d + 2b, e + 2c)`, and
`Φ_{c,s}(e) + Φ_{c,s}(e + 2) = 2 + s·q^{(c+e)/2}·Φ_{c,s}(e + 2c)` (`c > 0`, `e ≡ c`).

Scope: in `K((q))`, `K` any field (the text: integer coefficients and signs `s₁, s₂ = ±1`;
here any `s₁, s₂ ∈ K`); positive definite as `a > 0`, `ac − b² > 0`; the sums are `rk_F`,
`rk_Φ` (convergent `tsum`s, `rk_summable`); `q^{(a+d)/2}` as a `zpow`.

[formalises: v161 Lemma P156] -/
theorem lemmaP156 {a b c : ℤ} (ha : 0 < a) (hdisc : 0 < a * c - b ^ 2) (s₁ s₂ : K) {d e : ℤ}
    (hd : Even (d - a)) (he : Even (e - c)) :
    rk_F a b c s₁ s₂ d e + rk_F a b c s₁ s₂ (d + 2) e = 2 * rk_Φ c s₂ e +
      HahnSeries.C s₁ * (pp : K⸨X⸩) ^ ((a + d) / 2) * rk_F a b c s₁ s₂ (d + 2 * a) (e + 2 * b) ∧
    rk_F a b c s₁ s₂ d e + rk_F a b c s₁ s₂ d (e + 2) = 2 * rk_Φ a s₁ d +
      HahnSeries.C s₂ * (pp : K⸨X⸩) ^ ((c + e) / 2) * rk_F a b c s₁ s₂ (d + 2 * b) (e + 2 * c) ∧
    ∀ (c' : ℤ), 0 < c' → ∀ (s : K) (e' : ℤ), Even (e' - c') →
      rk_Φ c' s e' + rk_Φ c' s (e' + 2) = 2 + HahnSeries.C s * (pp : K⸨X⸩) ^ ((c' + e') / 2) *
        rk_Φ c' s (e' + 2 * c') :=
  ⟨rk_R1 ha hdisc s₁ s₂ hd he, rk_R2 ha hdisc s₁ s₂ hd he, fun _ hc s _ he ↦ rk_RΦ hc s he⟩

/-! ## The class of d1151: `(a, b, c; s₁, s₂) = (2, −1, 2; +, +)` -/

/-- `𝔉(d, e)` in the class of d1151. -/
noncomputable abbrev rk_G (d e : ℤ) : K⸨X⸩ := rk_F 2 (-1) 2 1 1 d e

/-- `Φ(e) = Φ_{2,+}(e)`; `Φ(0) = f₀`, `Φ(2) = f₁`. -/
noncomputable abbrev rk_P (e : ℤ) : K⸨X⸩ := rk_Φ 2 1 e

lemma rk_G_symm (d e : ℤ) : (rk_G d e : K⸨X⸩) = rk_G e d := rk_F_swap _ _ _ _ _ _ _

lemma rk_G_R1 {d e : ℤ} (hd : Even d) (he : Even e) :
    (rk_G d e : K⸨X⸩) + rk_G (d + 2) e =
      2 * rk_P e + pp ^ ((2 + d) / 2) * rk_G (d + 4) (e - 2) := by
  have h := rk_R1 (K := K) (a := 2) (b := -1) (c := 2) (by norm_num) (by norm_num) 1 1
    (d := d) (e := e) (by simpa using hd.sub even_two) (by simpa using he.sub even_two)
  rw [map_one, one_mul, show d + 2 * 2 = d + 4 by ring, show e + 2 * -1 = e - 2 by ring] at h
  exact h

lemma rk_G_R2 {d e : ℤ} (hd : Even d) (he : Even e) :
    (rk_G d e : K⸨X⸩) + rk_G d (e + 2) =
      2 * rk_P d + pp ^ ((2 + e) / 2) * rk_G (d - 2) (e + 4) := by
  have h := rk_R2 (K := K) (a := 2) (b := -1) (c := 2) (by norm_num) (by norm_num) 1 1
    (d := d) (e := e) (by simpa using hd.sub even_two) (by simpa using he.sub even_two)
  rw [map_one, one_mul, show e + 2 * 2 = e + 4 by ring, show d + 2 * -1 = d - 2 by ring] at h
  exact h

lemma rk_P_R {e : ℤ} (he : Even e) :
    (rk_P e : K⸨X⸩) + rk_P (e + 2) = 2 + pp ^ ((2 + e) / 2) * rk_P (e + 4) := by
  have h := rk_RΦ (K := K) (c := 2) (by norm_num) 1 (e := e) (by simpa using he.sub even_two)
  rw [map_one, one_mul, show e + 2 * 2 = e + 4 by ring] at h
  exact h

/-- **Corollary 32** (v161): in the class of d1151, with `D = 𝔉(0, 0)` (d1151), `X = 𝔉(2, 2)`
(d1243), `f₀ = Φ(0)`, `f₁ = Φ(2)`:
`𝔉(−2, 2) = 2f₁`, `𝔉(−2, 0) = 2f₀ + 2f₁ − D`, `2𝔉(0, 2) = 4f₀ + 4f₁ − 4 − D − (1 − q)X`,
`q𝔉(0, 4) = 𝔉(0, 2) + X − 2f₁`, `(1 − q)q𝔉(2, 4) = 2f₀ + 2f₁ − 4 − q𝔉(0, 4)`,
`(1 − q³)𝔉(4, 4) = 4Φ(4) + 4f₁ − 4 − X − 2𝔉(2, 4)`, `qΦ(4) = f₀ + f₁ − 2`, and (f)
`D = (1 + q)X + 2q(1 − q)𝔉(2, 4) − 4(f₁ − 1)`.

Scope: in `K((q))`, `K` any field; `𝔉 = rk_G`, `Φ = rk_P` (`rk_F`, `rk_Φ` of the class
`(2, −1, 2; +, +)`); the census names d1176, d1201, d1268, d1328 of `𝔉(0, 2)`, `𝔉(0, 4)`,
`𝔉(2, 4)`, `𝔉(4, 4)` are not formalised (they identify census entries), nor that `Φ(0)`, `Φ(2)`
are Ramanujan's `f₀`, `f₁` (true by definition: `Σ q^{n²}/(−q)_n`, `Σ q^{n²+n}/(−q)_n`).

[formalises: v161 Corollary 32] -/
theorem corollary32 :
    (rk_G (-2) 2 : K⸨X⸩) = 2 * rk_P 2 ∧
    (rk_G (-2) 0 : K⸨X⸩) = 2 * rk_P 0 + 2 * rk_P 2 - rk_G 0 0 ∧
    2 * (rk_G 0 2 : K⸨X⸩) = 4 * rk_P 0 + 4 * rk_P 2 - 4 - rk_G 0 0 - (1 - pp) * rk_G 2 2 ∧
    pp * (rk_G 0 4 : K⸨X⸩) = rk_G 0 2 + rk_G 2 2 - 2 * rk_P 2 ∧
    (1 - pp) * pp * (rk_G 2 4 : K⸨X⸩) = 2 * rk_P 0 + 2 * rk_P 2 - 4 - pp * rk_G 0 4 ∧
    (1 - pp ^ 3) * (rk_G 4 4 : K⸨X⸩) =
      4 * rk_P 4 + 4 * rk_P 2 - 4 - rk_G 2 2 - 2 * rk_G 2 4 ∧
    pp * (rk_P 4 : K⸨X⸩) = rk_P 0 + rk_P 2 - 2 ∧
    (rk_G 0 0 : K⸨X⸩) = (1 + pp) * rk_G 2 2 + 2 * pp * (1 - pp) * rk_G 2 4 - 4 * (rk_P 2 - 1) := by
  have r1 := rk_G_R1 (K := K) (d := -2) (e := 2) ⟨-1, by norm_num⟩ ⟨1, by norm_num⟩
  have r2 := rk_G_R1 (K := K) (d := -2) (e := 0) ⟨-1, by norm_num⟩ ⟨0, by norm_num⟩
  have r3 := rk_G_R1 (K := K) (d := 0) (e := 2) ⟨0, by norm_num⟩ ⟨1, by norm_num⟩
  have r4 := rk_G_R2 (K := K) (d := 4) (e := -2) ⟨2, by norm_num⟩ ⟨-1, by norm_num⟩
  have r5 := rk_G_R1 (K := K) (d := 0) (e := 0) ⟨0, by norm_num⟩ ⟨0, by norm_num⟩
  have r6 := rk_G_R1 (K := K) (d := 0) (e := 4) ⟨0, by norm_num⟩ ⟨2, by norm_num⟩
  have r7 := rk_G_R1 (K := K) (d := 2) (e := 2) ⟨1, by norm_num⟩ ⟨1, by norm_num⟩
  have r8 := rk_G_R2 (K := K) (d := 6) (e := 0) ⟨3, by norm_num⟩ ⟨0, by norm_num⟩
  have r9 := rk_G_R1 (K := K) (d := 2) (e := 4) ⟨1, by norm_num⟩ ⟨2, by norm_num⟩
  have p0 := rk_P_R (K := K) (e := 0) ⟨0, by norm_num⟩
  have p2 := rk_P_R (K := K) (e := 2) ⟨1, by norm_num⟩
  norm_num at r1 r2 r3 r4 r5 r6 r7 r8 r9 p0 p2
  rw [rk_G_symm 2 0] at r1 r5
  rw [rk_G_symm 4 0] at r3 r4
  rw [rk_G_symm 2 (-2)] at r2
  rw [rk_G_symm 4 2] at r6 r7
  have a1 : (rk_G (-2) 2 : K⸨X⸩) = 2 * rk_P 2 := by linear_combination r1
  have hP4 : pp * (rk_P 4 : K⸨X⸩) = rk_P 0 + rk_P 2 - 2 := by linear_combination -p0
  have hd : pp * (rk_G 0 4 : K⸨X⸩) = rk_G 0 2 + rk_G 2 2 - 2 * rk_P 2 := by
    linear_combination -r3
  have he : (1 - pp) * pp * (rk_G 2 4 : K⸨X⸩) = 2 * rk_P 0 + 2 * rk_P 2 - 4 - pp * rk_G 0 4 := by
    linear_combination pp * r6 + 2 * hP4
  refine ⟨a1, by linear_combination r2 + a1, ?_, hd, he, ?_, hP4, ?_⟩
  · linear_combination r5 + pp * r4 + 2 * hP4 - hd
  · linear_combination r7 + r9 + pp ^ 2 * r8 - 2 * p2
  · linear_combination r5 + pp * r4 + 2 * hP4 + hd - 2 * he

/-! ## Lemma P157: the saddle-point equations of the class of d1151 -/

lemma rk_P157_i (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    (x ^ 2 / y = 1 + x ∧ y ^ 2 / x = 1 + y) ↔
      (x = (-1 + Complex.I) / 2 ∧ y = (-1 - Complex.I) / 2) ∨
      (x = (-1 - Complex.I) / 2 ∧ y = (-1 + Complex.I) / 2) := by
  have hI := Complex.I_sq
  constructor
  · rintro ⟨h1, h2⟩
    rw [div_eq_iff hy] at h1
    rw [div_eq_iff hx] at h2
    have hxy : x * y * (x * y - (1 + x) * (1 + y)) = 0 := by
      linear_combination y ^ 2 * h1 + (1 + x) * y * h2
    have hs : x + y + 1 = 0 := by
      have := (mul_eq_zero.1 hxy).resolve_left (mul_ne_zero hx hy)
      linear_combination -this
    have hyx : y = -1 - x := by linear_combination hs
    subst hyx
    have hq : (2 * x + 1 - Complex.I) * (2 * x + 1 + Complex.I) = 0 := by
      linear_combination 2 * h1 - hI
    rcases mul_eq_zero.1 hq with h | h
    · exact Or.inl ⟨by linear_combination h / 2, by linear_combination -h / 2⟩
    · exact Or.inr ⟨by linear_combination h / 2, by linear_combination -h / 2⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    refine ⟨?_, ?_⟩ <;> rw [div_eq_iff (by
      intro h; have := congrArg Complex.im h; simp at this)] <;> ring_nf <;> rw [hI] <;> ring

lemma rk_P157_ii (x : ℂ) (h : x ^ 2 = 1 + x) : x.im = 0 := by
  have hw : (2 * x - 1) ^ 2 = 5 := by linear_combination 4 * h
  have hre := congrArg Complex.re hw
  have him := congrArg Complex.im hw
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im] at hre him
  norm_num at hre him
  have hp : (2 * x.re - 1) * x.im = 0 := by nlinarith [him]
  rcases mul_eq_zero.1 hp with h1 | h1
  · nlinarith [sq_nonneg x.im, sq_nonneg (2 * x.re - 1)]
  · exact h1

/-- **Lemma P157** (v161), the algebraic part: for `a = c = 2`, `b = −1`, `s₁ = s₂ = 1`:
(i) the solutions of `x²/y = 1 + x`, `y²/x = 1 + y` with `xy ≠ 0` are exactly
`x = (−1 ± i)/2`, `y = x̄`; (ii) the solutions of `x² = 1 + x` are real.

Scope: in `ℂ`. The statements about the Bloch–Wigner dilogarithm (`D(−x) + D(−y) = 0` and
`D = 0` on the real line, so every saddle volume is `0`) are not formalised.

[formalises: v161 Lemma P157 (algebraic part)] -/
theorem lemmaP157_alg :
    (∀ x y : ℂ, x ≠ 0 → y ≠ 0 → ((x ^ 2 / y = 1 + x ∧ y ^ 2 / x = 1 + y) ↔
      (x = (-1 + Complex.I) / 2 ∧ y = (-1 - Complex.I) / 2) ∨
      (x = (-1 - Complex.I) / 2 ∧ y = (-1 + Complex.I) / 2))) ∧
    (∀ x y : ℂ, x ≠ 0 → y ≠ 0 → x ^ 2 / y = 1 + x → y ^ 2 / x = 1 + y → y = (starRingEnd ℂ) x) ∧
    (∀ x : ℂ, x ^ 2 = 1 + x → x.im = 0) := by
  refine ⟨rk_P157_i, fun x y hx hy h1 h2 ↦ ?_, rk_P157_ii⟩
  rcases (rk_P157_i x y hx hy).1 ⟨h1, h2⟩ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [map_div₀, map_add, map_neg, map_one, Complex.conj_I, map_ofNat]; ring
  · rw [map_div₀, map_sub, map_neg, map_one, Complex.conj_I, map_ofNat]; ring

end MockTheta.RK
