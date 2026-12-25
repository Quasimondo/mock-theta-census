module

public import MockTheta.N74BT169a
public import MockTheta.N74BP165c
public import MockTheta.N55CT163
import Mathlib.Tactic

/-!
# v174 Theorem 169, part 2: `ψ^{(c,e)}` and the factorisation of the terms

At `q = e^{−t}`: `β_n = q^{(cn²+en)/2}(−q)_n` satisfies
`½e^{k_c(nt)/t − ent/2} ≤ β_n ≤ e^{k_c(nt)/t − ent/2}`, so
`c₁e^{k_c(v_c)/t} ≤ ψ^{(c,e)} = Σ_n β_n ≤ (C/√t)e^{k_c(v_c)/t}`; and the term `(m, n)` of `f` with
`F₁ = 1/(−q)_m`, `F₂ = (−q)_n`, `s₂ = 1` is `s₁^m·β_n·q^{(am²+dm)/2}e^{wm}/(−q)_m`, `w = −bnt`.
-/

@[expose] public section

open Finset Complex Real Filter Topology Set

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.V189 MockTheta.K159 QSeries.Analytic

/-- `(−q)_n = Π_{i<n}(1 + q^{i+1})` at `q = e^{−t}`. -/
def n74_b_P (t : ℝ) (n : ℕ) : ℝ := ∏ i ∈ range n, (1 + Real.exp (-t) ^ (i + 1))

/-- `β_n = q^{(cn²+en)/2}(−q)_n`. -/
def n74_b_beta (c e : ℤ) (t : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(t * (c * n ^ 2 + e * n)) / 2) * n74_b_P t n

/-- `ψ^{(c,e)}(e^{−t}) = Σ_n β_n`. -/
def n74_b_psi (c e : ℤ) (t : ℝ) : ℝ := ∑' n : ℕ, n74_b_beta c e t n

/-- The inner factor `q^{(am²+dm)/2}e^{wm}/(−q)_m`. -/
def n74_b_J (a d : ℤ) (t w : ℝ) (m : ℕ) : ℝ :=
  Real.exp (-(t * (a * m ^ 2 + d * m)) / 2 + w * m) / n74_b_P t m

lemma n74_b_P_pos (t : ℝ) (n : ℕ) : 0 < n74_b_P t n := prod_pos fun i _ ↦ by positivity

lemma n74_b_beta_pos (c e : ℤ) (t : ℝ) (n : ℕ) : 0 < n74_b_beta c e t n :=
  mul_pos (Real.exp_pos _) (n74_b_P_pos t n)

lemma n74_b_P_eq (t : ℝ) (n : ℕ) :
    n74_b_P t n = Real.exp (∑ j ∈ range n, n55c_g 1 ((j + 1) * t)) := by
  rw [Real.exp_sum, n74_b_P]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [n55c_g_one, Real.exp_log (by positivity), ← Real.exp_nat_mul]
  congr 2; push_cast; ring

/-- `½e^{k_c(nt)/t − ent/2} ≤ β_n ≤ e^{k_c(nt)/t − ent/2}`. -/
lemma n74_b_beta_bounds (c e : ℤ) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Real.exp (n74_b_kc c (n * t) / t - e * n * t / 2) / 2 ≤ n74_b_beta c e t n ∧
      n74_b_beta c e t n ≤ Real.exp (n74_b_kc c (n * t) / t - e * n * t / 2) := by
  obtain ⟨h1, h2⟩ := n55c_sum_g ht.le n
  set S := ∑ j ∈ range n, n55c_g 1 ((j + 1) * t)
  have hk : n74_b_kc c (n * t) / t - e * n * t / 2 =
      -(t * (c * n ^ 2 + e * n)) / 2 + (n55c_G (n * t) - n55c_G 0) / t := by
    simp only [n74_b_kc, n74_b_B]; field_simp; ring
  rw [n74_b_beta, n74_b_P_eq, ← Real.exp_add, hk]
  constructor
  · rw [div_le_iff₀ two_pos, ← Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : (n55c_G (n * t) - n55c_G 0) / t ≤ S + Real.log 2 := by
      rw [div_le_iff₀ ht]; linarith
    linarith
  · refine Real.exp_le_exp.2 ?_
    have : S ≤ (n55c_G (n * t) - n55c_G 0) / t := by rw [le_div_iff₀ ht]; linarith
    linarith

/-- The Gaussian sum: `Σ_n e^{−α(nt − v)²/t} ≤ 2e^{2α}(1 + 1/α)/√t`. -/
lemma n74_b_gauss_sqrt {α t v : ℝ} (hα : 0 < α) (ht : 0 < t) (ht1 : t ≤ 1) :
    Summable (fun n : ℕ ↦ Real.exp (-(α * (n * t - v) ^ 2 / t))) ∧
      ∑' n : ℕ, Real.exp (-(α * (n * t - v) ^ 2 / t)) ≤
        2 * Real.exp (2 * α) * (1 + 1 / α) / √t := by
  have hs : 0 < √t := Real.sqrt_pos.2 ht
  have hs1 : √t ≤ 1 := Real.sqrt_le_one.2 ht1 |>.trans_eq' rfl |> le_of_eq_of_le rfl
  have hst : √t * √t = t := Real.mul_self_sqrt ht.le
  obtain ⟨sA, hA⟩ := n74_b_two_sided (mul_pos hα hs) (v / t)
  have hpt : ∀ n : ℕ, Real.exp (-(α * (n * t - v) ^ 2 / t)) ≤
      Real.exp α * Real.exp (-(α * √t * |(n : ℝ) - v / t|)) := by
    intro n
    rw [← Real.exp_add, Real.exp_le_exp]
    set y := √t * ((n : ℝ) - v / t)
    have hy : (n * t - v) ^ 2 / t = y ^ 2 := by
      simp only [y]; rw [mul_pow, Real.sq_sqrt ht.le]; field_simp
    have hy2 : √t * |(n : ℝ) - v / t| = |y| := by
      simp only [y]; rw [abs_mul, abs_of_pos hs]
    rw [mul_div_assoc, hy, mul_assoc, hy2]
    have : |y| ≤ y ^ 2 + 1 := by nlinarith [sq_abs y, abs_nonneg y, sq_nonneg (|y| - 1)]
    nlinarith
  have sB : Summable (fun n : ℕ ↦ Real.exp α * Real.exp (-(α * √t * |(n : ℝ) - v / t|))) :=
    sA.mul_left _
  have sG := Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hpt sB
  refine ⟨sG, (sG.tsum_le_tsum hpt sB).trans ?_⟩
  rw [tsum_mul_left]
  have h1 : Real.exp (α * √t) ≤ Real.exp α :=
    Real.exp_le_exp.2 (mul_le_of_le_one_right hα.le hs1)
  have h2 : 1 + 1 / (α * √t) ≤ (1 + 1 / α) / √t := by
    rw [add_div]
    have : 1 ≤ 1 / √t := by rw [le_div_iff₀ hs]; linarith
    have : 1 / α / √t = 1 / (α * √t) := by rw [div_div]
    linarith
  calc Real.exp α * ∑' n : ℕ, Real.exp (-(α * √t * |(n : ℝ) - v / t|))
      ≤ Real.exp α * (2 * Real.exp (α * √t) * (1 + 1 / (α * √t))) :=
        mul_le_mul_of_nonneg_left hA (Real.exp_pos _).le
    _ ≤ Real.exp α * (2 * Real.exp α * ((1 + 1 / α) / √t)) := by gcongr
    _ = 2 * Real.exp (2 * α) * (1 + 1 / α) / √t := by
        rw [show 2 * α = α + α by ring, Real.exp_add]; ring

/-- `c₁e^{k_c(v_c)/t} ≤ ψ^{(c,e)} ≤ (C/√t)e^{k_c(v_c)/t}` for `0 < t ≤ 1`. -/
lemma n74_b_psi_bounds {c : ℤ} (e : ℤ) (hc : 0 < c) :
    ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (n74_b_beta c e t) ∧
      c₁ * Real.exp (n74_b_kc c (n74_b_vc c) / t) ≤ n74_b_psi c e t ∧
      n74_b_psi c e t ≤ C / √t * Real.exp (n74_b_kc c (n74_b_vc c) / t) := by
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  obtain ⟨hv0, -⟩ := n74_b_vc_spec hc
  set v := n74_b_vc c
  set k := n74_b_kc c v
  set α := (c : ℝ) / 4
  have hα : 0 < α := by positivity
  set K₀ := Real.exp (|(e : ℝ)| * v / 2 + (e : ℝ) ^ 2 / (4 * c))
  refine ⟨Real.exp (-((c + 1) / 2) - |(e : ℝ)| * (v + 1) / 2) / 2,
    K₀ * (2 * Real.exp (2 * α) * (1 + 1 / α)), by positivity, by positivity,
    fun t ht ht1 ↦ ?_⟩
  obtain ⟨sG, hG⟩ := n74_b_gauss_sqrt (v := v) hα ht ht1
  have hup : ∀ n : ℕ, n74_b_beta c e t n ≤
      Real.exp (k / t) * K₀ * Real.exp (-(α * (n * t - v) ^ 2 / t)) := by
    intro n
    refine (n74_b_beta_bounds c e ht n).2.trans ?_
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hk := n74_b_kc_le hc (n * t)
    set y := (n : ℝ) * t - v
    have h1 : n74_b_kc c (n * t) / t ≤ k / t - c * y ^ 2 / (2 * t) := by
      rw [div_le_iff₀ ht]
      have : (k / t - c * y ^ 2 / (2 * t)) * t = k - c * y ^ 2 / 2 := by field_simp
      rw [this]; exact hk
    have h2 : -(e * n * t / 2) ≤ |(e : ℝ)| * v / 2 + |(e : ℝ)| * |y| / 2 := by
      have : (n : ℝ) * t ≤ v + |y| := by simp only [y]; linarith [le_abs_self ((n : ℝ) * t - v)]
      have : -(e * n * t) ≤ |(e : ℝ)| * (n * t) := by
        have : (0 : ℝ) ≤ n * t := by positivity
        nlinarith [neg_abs_le (e : ℝ)]
      nlinarith [abs_nonneg (e : ℝ)]
    have h3 : |(e : ℝ)| * |y| / 2 ≤ c * y ^ 2 / (4 * t) + (e : ℝ) ^ 2 / (4 * c) := by
      have key : 2 * t * c * |(e : ℝ)| * |y| ≤ c ^ 2 * y ^ 2 + (e : ℝ) ^ 2 * t ^ 2 := by
        rw [← sq_abs y, ← sq_abs (e : ℝ)]
        nlinarith [sq_nonneg (c * |y| - |(e : ℝ)| * t)]
      have : |(e : ℝ)| * |y| / 2 ≤ c * y ^ 2 / (4 * t) + (e : ℝ) ^ 2 * t / (4 * c) := by
        rw [div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
        linarith
      have : (e : ℝ) ^ 2 * t / (4 * c) ≤ (e : ℝ) ^ 2 / (4 * c) := by
        gcongr; exact mul_le_of_le_one_right (sq_nonneg _) ht1
      linarith
    have : α * y ^ 2 / t = c * y ^ 2 / (4 * t) := by simp only [α]; field_simp
    rw [this]
    have : c * y ^ 2 / (2 * t) = 2 * (c * y ^ 2 / (4 * t)) := by field_simp; ring
    linarith
  have sB : Summable (fun n : ℕ ↦ Real.exp (k / t) * K₀ * Real.exp (-(α * (n * t - v) ^ 2 / t))) :=
    sG.mul_left _
  have sβ : Summable (n74_b_beta c e t) :=
    Summable.of_nonneg_of_le (fun n ↦ (n74_b_beta_pos c e t n).le) hup sB
  refine ⟨sβ, ?_, ?_⟩
  · set n₀ := ⌈v / t⌉₊
    have hm1 : v ≤ n₀ * t := by rw [← div_le_iff₀ ht]; exact Nat.le_ceil _
    have hm2 : (n₀ : ℝ) * t < v + t := by
      have := Nat.ceil_lt_add_one (show 0 ≤ v / t from div_nonneg hv0.le ht.le)
      have := mul_lt_mul_of_pos_right this ht
      rwa [add_mul, div_mul_cancel₀ _ ht.ne', one_mul] at this
    refine le_trans ?_ (sβ.le_tsum n₀ fun j _ ↦ (n74_b_beta_pos c e t j).le)
    refine le_trans ?_ (n74_b_beta_bounds c e ht n₀).1
    rw [mul_comm, mul_div_assoc', ← Real.exp_add]
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) two_pos.le
    have hk := n74_b_kc_ge hc (n₀ * t)
    have hsq : ((n₀ : ℝ) * t - v) ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have h1 : k / t - (c + 1) / 2 ≤ n74_b_kc c (n₀ * t) / t := by
      rw [le_div_iff₀ ht, sub_mul]
      have : k / t * t = k := div_mul_cancel₀ _ ht.ne'
      rw [this]
      have : (c + 1) * ((n₀ : ℝ) * t - v) ^ 2 / 2 ≤ (c + 1) / 2 * t := by
        have : (c + 1) * ((n₀ : ℝ) * t - v) ^ 2 / 2 ≤ (c + 1) * t ^ 2 / 2 := by gcongr
        have htt : t ^ 2 ≤ t := by nlinarith
        have := mul_le_mul_of_nonneg_left htt (show (0 : ℝ) ≤ ((c : ℝ) + 1) / 2 by positivity)
        linarith
      linarith
    have h2 : e * n₀ * t / 2 ≤ |(e : ℝ)| * (v + 1) / 2 := by
      have : (0 : ℝ) ≤ n₀ * t := by positivity
      have : (e : ℝ) * (n₀ * t) ≤ |(e : ℝ)| * (v + 1) := by
        calc (e : ℝ) * (n₀ * t) ≤ |(e : ℝ)| * (n₀ * t) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) this
          _ ≤ |(e : ℝ)| * (v + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      linarith [show (e : ℝ) * n₀ * t = e * (n₀ * t) by ring]
    linarith
  · refine (sβ.tsum_le_tsum hup sB).trans ?_
    rw [tsum_mul_left]
    calc Real.exp (k / t) * K₀ * ∑' n : ℕ, Real.exp (-(α * (n * t - v) ^ 2 / t))
        ≤ Real.exp (k / t) * K₀ * (2 * Real.exp (2 * α) * (1 + 1 / α) / √t) :=
          mul_le_mul_of_nonneg_left hG (by positivity)
      _ = K₀ * (2 * Real.exp (2 * α) * (1 + 1 / α)) / √t * Real.exp (k / t) := by ring

/-- The factorisation of the terms of `f` at `ζ = 1`. -/
lemma n74_b_term169 {a b c d e : ℤ} (had : Even (a - d)) (hce : Even (c - e)) (s₁ : ℂ) (t : ℝ)
    (m n : ℕ) :
    n74_b_term 1 t s₁ 1 a b c d e 1 (-1) (m, n) =
      s₁ ^ m * ((n74_b_beta c e t n * n74_b_J a d t (-(b * n * t)) m : ℝ) : ℂ) := by
  set r := Real.exp (-t)
  have hq : (1 : ℂ) * cexp (-t) = (r : ℂ) := by simp [r, Complex.ofReal_exp]
  have hP : ∀ n, qPochhammer (-((1 : ℂ) * cexp (-t))) ((1 : ℂ) * cexp (-t)) n =
      (n74_b_P t n : ℂ) := by
    intro n; rw [hq, n55d_negPoch_eq]; simp [n74_b_P, r]
  have hE := kf_two_E (b := b) had hce m n
  have hr : r ^ kf_E a b c d e m n = Real.exp (-(t * (a * m ^ 2 + d * m)) / 2 + -(b * n * t) * m) *
      Real.exp (-(t * (c * n ^ 2 + e * n)) / 2) := by
    rw [← Real.exp_add, ← Real.rpow_intCast, ← Real.exp_mul]
    congr 1
    have : ((kf_E a b c d e m n : ℤ) : ℝ) =
        ((a : ℝ) * m ^ 2 + 2 * b * m * n + c * n ^ 2 + d * m + e * n) / 2 := by
      rw [eq_div_iff two_ne_zero]; exact_mod_cast (by rw [mul_comm]; exact hE)
    rw [this]; ring
  unfold n74_b_term n74_b_F
  rw [hP, hP, hq, one_pow, mul_one]
  have hPm := (n74_b_P_pos t m).ne'
  rw [show ((r : ℂ)) ^ kf_E a b c d e m n = ((r ^ kf_E a b c d e m n : ℝ) : ℂ) by push_cast; rfl,
    hr]
  simp only [n74_b_beta, n74_b_J, neg_neg, zpow_neg, zpow_one]
  push_cast
  field_simp

end MockTheta.N74
