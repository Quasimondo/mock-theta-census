module

public import MockTheta.Z2RogersInt
import Mathlib.Tactic

/-!
# v236 Corollary 101 (a): radial continuity of `φ₀(−q²)`, `φ₁(−q²)` at an odd-order root

`ω` a primitive `m`-th root of unity, `m` odd, `u = ρω` with `0 ≤ ρ < 1`. The factors of
`(u; u²)_n` are `1 − ρ^{2j+1}ω^{2j+1}`; in the block `j = mi + l` (`l < m`) they are compared with
`1 − ȳ_i ω^{2l+1}`, `ȳ_i = ρ^{m(2i+1)}`, whose product over `l < m` is `1 − ȳ_i^m`
(`n6_c101_prod_odd`). This gives `|(u; u²)_n| ≤ C(1 − ρ)` for all `n > (m − 1)/2`
(`n6_c101_poch_le`), and with `(1 − ρ)Σ_n ρ^{n²} → 0` the series
`Σ_n (−u)^{e(n)} (u; u²)_n` (`e(n) ≥ n²`) tends to its terminating value at `ρ = 1`
(`n6_c101_radial`). This is the "block domination" of the proof of Corollary 101 (a).
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped QTheory

noncomputable section

namespace MockTheta.N6

/-- `Π_{l<m}(1 − x η^l) = 1 − x^m` for a primitive `m`-th root of unity `η`. -/
lemma n6_c101_prod_one_sub {η : ℂ} {m : ℕ} (hη : IsPrimitiveRoot η m) (hm0 : 0 < m) (x : ℂ) :
    ∏ l ∈ range m, (1 - x * η ^ l) = 1 - x ^ m := by
  classical
  have hinj : Set.InjOn (fun l : ℕ ↦ η ^ l) (range m) := fun i hi j hj hij ↦
    hη.pow_inj (mem_range.1 hi) (mem_range.1 hj) hij
  have hset : Polynomial.nthRootsFinset m (1 : ℂ) = (range m).image (fun l : ℕ ↦ η ^ l) := by
    refine (eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_).symm
    · obtain ⟨l, -, rfl⟩ := mem_image.1 hy
      rw [Polynomial.mem_nthRootsFinset hm0, ← pow_mul, mul_comm, pow_mul, hη.pow_eq_one,
        one_pow]
    · rw [hη.card_nthRootsFinset, card_image_of_injOn hinj, card_range]
  have h := hη.pow_sub_pow_eq_prod_sub_mul (1 : ℂ) x hm0
  rw [hset, prod_image hinj, one_pow] at h
  rw [h]
  exact prod_congr rfl fun l _ ↦ by ring

/-- For odd `m` and a primitive `m`-th root `ω`: `Π_{l<m}(1 − x ω^{2l+1}) = 1 − x^m`. -/
lemma n6_c101_prod_odd {ω : ℂ} {m : ℕ} (hω : IsPrimitiveRoot ω m) (hm : Odd m) (x : ℂ) :
    ∏ l ∈ range m, (1 - x * ω ^ (2 * l + 1)) = 1 - x ^ m := by
  have h2 : IsPrimitiveRoot (ω ^ 2) m := hω.pow_of_coprime 2 (Nat.coprime_two_left.2 hm)
  have h := n6_c101_prod_one_sub h2 hm.pos (x * ω)
  rw [mul_pow, hω.pow_eq_one, mul_one] at h
  rw [← h]
  exact prod_congr rfl fun l _ ↦ by ring

/-- `|Im w| ≤ |1 − y w|` for `|w| = 1` and real `y`. -/
lemma n6_c101_im_le {w : ℂ} (hw : ‖w‖ = 1) (y : ℝ) : |w.im| ≤ ‖1 - (y : ℂ) * w‖ := by
  have hn : w.re ^ 2 + w.im ^ 2 = 1 := by
    have h := Complex.sq_norm w
    rw [hw, Complex.normSq_apply] at h
    nlinarith
  have h : w.im ^ 2 ≤ ‖1 - (y : ℂ) * w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, sub_im, one_im, mul_im]
    nlinarith [sq_nonneg (y - w.re)]
  exact (sq_le_sq.1 h).trans_eq (abs_norm _)

/-- For odd `m` there is `c > 0` with `c ≤ |1 − y w|` for all `m`-th roots `w ≠ 1`, `y ∈ ℝ`. -/
lemma n6_c101_exists_c {m : ℕ} (hm : Odd m) :
    ∃ c > 0, ∀ w : ℂ, w ^ m = 1 → w ≠ 1 → ∀ y : ℝ, c ≤ ‖1 - (y : ℂ) * w‖ := by
  classical
  have hm0 := hm.pos
  set S := (Polynomial.nthRootsFinset m (1 : ℂ)).filter (· ≠ 1)
  have hpos : ∀ w ∈ S, 0 < |w.im| := by
    intro w hwS
    obtain ⟨hwr, hw1⟩ := mem_filter.1 hwS
    have hwm : w ^ m = 1 := (Polynomial.mem_nthRootsFinset hm0 _).1 hwr
    refine abs_pos.2 fun him ↦ ?_
    have hn : ‖w‖ = 1 := norm_eq_one_of_pow_eq_one hwm hm0.ne'
    have hre : (w.re - 1) * (w.re + 1) = 0 := by
      have h := Complex.sq_norm w
      rw [hn, Complex.normSq_apply, him] at h
      nlinarith
    rcases mul_eq_zero.1 hre with h | h
    · exact hw1 (Complex.ext (by simp; linarith) (by simp [him]))
    · have : w = -1 := Complex.ext (by simp; linarith) (by simp [him])
      rw [this, hm.neg_one_pow] at hwm
      norm_num at hwm
  obtain ⟨c, hc0, hc⟩ : ∃ c > 0, ∀ w ∈ S, c ≤ |w.im| := by
    rcases S.eq_empty_or_nonempty with hS | hS
    · exact ⟨1, one_pos, by simp [hS]⟩
    · obtain ⟨w0, hw0, hmin⟩ := S.exists_min_image (fun w ↦ |w.im|) hS
      exact ⟨_, hpos w0 hw0, hmin⟩
  refine ⟨c, hc0, fun w hwm hw1 y ↦ ?_⟩
  have hwS : w ∈ S := mem_filter.2 ⟨(Polynomial.mem_nthRootsFinset hm0 _).2 hwm, hw1⟩
  exact (hc w hwS).trans (n6_c101_im_le (norm_eq_one_of_pow_eq_one hwm hm0.ne') y)

/-- The factor `1 − ρ^{2j+1}ω^{2j+1}` of `(ρω; ρ²ω²)_n`. -/
def n6_c101_fac (ρ : ℝ) (ω : ℂ) (j : ℕ) : ℂ := 1 - ((ρ ^ (2 * j + 1) : ℝ) : ℂ) * ω ^ (2 * j + 1)

lemma n6_c101_poch_eq (ρ : ℝ) (ω : ℂ) (n : ℕ) :
    ((ρ : ℂ) * ω; ((ρ : ℂ) * ω) ^ 2)_n = ∏ j ∈ range n, n6_c101_fac ρ ω j := by
  unfold qPochhammer
  refine prod_congr rfl fun j _ ↦ ?_
  simp only [n6_c101_fac]
  push_cast
  ring

/-- Bernoulli: `1 − ρⁿ ≤ n(1 − ρ)` for `ρ ≥ 0`. -/
lemma n6_c101_bern {ρ : ℝ} (h0 : 0 ≤ ρ) (n : ℕ) : 1 - ρ ^ n ≤ n * (1 - ρ) := by
  have h := one_add_mul_le_pow (a := ρ - 1) (by linarith) n
  rw [add_sub_cancel] at h
  linarith

lemma n6_c101_fac_norm_le {ω : ℂ} (hω : ‖ω‖ = 1) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (j : ℕ) :
    ‖n6_c101_fac ρ ω j‖ ≤ 2 := by
  unfold n6_c101_fac
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_mul, norm_pow, hω, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg h0 _)]
  linarith [pow_le_one₀ (n := 2 * j + 1) h0 h1]

/-- The factor estimate in a block. -/
lemma n6_c101_fac_le {ω : ℂ} {m : ℕ} (hω : IsPrimitiveRoot ω m) (hm : Odd m) {c : ℝ}
    (hc : 0 < c) (hcw : ∀ w : ℂ, w ^ m = 1 → w ≠ 1 → ∀ y : ℝ, c ≤ ‖1 - (y : ℂ) * w‖)
    {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (i l : ℕ) (hl : l < m) :
    ‖n6_c101_fac ρ ω (m * i + l)‖ ≤
      ‖1 - ((ρ ^ (m * (2 * i + 1)) : ℝ) : ℂ) * ω ^ (2 * l + 1)‖ *
        (1 + 2 * m * ρ ^ (2 * m * i) * (1 - ρ) / c) := by
  have hm0 := hm.pos
  set w := ω ^ (2 * l + 1) with hw
  have hwm : w ^ m = 1 := by rw [hw, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  have hwn : ‖w‖ = 1 := norm_eq_one_of_pow_eq_one hwm hm0.ne'
  have hfw : ω ^ (2 * (m * i + l) + 1) = w := by
    rw [hw, show 2 * (m * i + l) + 1 = m * (2 * i) + (2 * l + 1) by ring, pow_add, pow_mul,
      hω.pow_eq_one, one_pow, one_mul]
  set y := ρ ^ (2 * (m * i + l) + 1) with hy
  set yb := ρ ^ (m * (2 * i + 1)) with hyb
  set e := 2 * m * ρ ^ (2 * m * i) * (1 - ρ) / c with he
  have he0 : 0 ≤ e := by
    rw [he]; have : 0 ≤ 1 - ρ := by linarith
    positivity
  have hfac : n6_c101_fac ρ ω (m * i + l) = 1 - (y : ℂ) * w := by
    rw [n6_c101_fac, hfw]
  rw [hfac]
  by_cases hw1 : w = 1
  · have hdvd : m ∣ 2 * l + 1 := hω.dvd_of_pow_eq_one _ (by rw [← hw]; exact hw1)
    obtain ⟨k, hk⟩ := hdvd
    have hk1 : k = 1 := by
      rcases k with _ | _ | k
      · simp at hk
      · rfl
      · nlinarith
    subst hk1
    have hyy : y = yb := by
      rw [hy, hyb]; congr 1; rw [mul_one] at hk; rw [← hk]; ring
    rw [hyy]
    exact le_mul_of_one_le_right (norm_nonneg _) (by linarith)
  · have hdiff : |y - yb| ≤ 2 * m * ρ ^ (2 * m * i) * (1 - ρ) := by
      have hA : y = ρ ^ (2 * m * i) * ρ ^ (2 * l + 1) := by
        rw [hy, ← pow_add]; congr 1; ring
      have hB : yb = ρ ^ (2 * m * i) * ρ ^ m := by
        rw [hyb, ← pow_add]; congr 1; ring
      have hP : 0 ≤ ρ ^ (2 * m * i) := pow_nonneg h0 _
      have hP1 : ρ ^ (2 * m * i) ≤ 1 := pow_le_one₀ h0 h1
      have ha1 : ρ ^ (2 * l + 1) ≤ 1 := pow_le_one₀ h0 h1
      have hb1 : ρ ^ m ≤ 1 := pow_le_one₀ h0 h1
      have ha2 : ρ ^ (2 * m) ≤ ρ ^ (2 * l + 1) := pow_le_pow_of_le_one h0 h1 (by omega)
      have hb2 : ρ ^ (2 * m) ≤ ρ ^ m := pow_le_pow_of_le_one h0 h1 (by omega)
      have hbern := n6_c101_bern h0 (2 * m)
      push_cast at hbern
      rw [hA, hB, ← mul_sub, abs_mul, abs_of_nonneg hP]
      have : |ρ ^ (2 * l + 1) - ρ ^ m| ≤ 2 * m * (1 - ρ) := by
        rw [abs_le]; constructor <;> linarith
      calc ρ ^ (2 * m * i) * |ρ ^ (2 * l + 1) - ρ ^ m|
          ≤ ρ ^ (2 * m * i) * (2 * m * (1 - ρ)) := mul_le_mul_of_nonneg_left this hP
        _ = _ := by ring
    have hcb := hcw w hwm hw1 yb
    have hsplit : (1 : ℂ) - y * w = (1 - (yb : ℂ) * w) + ((yb : ℂ) - y) * w := by ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hwn, mul_one, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    have hce : c * e = 2 * m * ρ ^ (2 * m * i) * (1 - ρ) := by
      rw [he]; field_simp
    have : |y - yb| ≤ ‖1 - (yb : ℂ) * w‖ * e := by
      calc |y - yb| ≤ c * e := by rw [hce]; exact hdiff
        _ ≤ _ := mul_le_mul_of_nonneg_right hcb he0
    linarith

/-- The block estimate `|Π_{l<m} fac(mi + l)| ≤ (1 − ρ^{m(2i+1)m})(1 + e_i)^m`. -/
lemma n6_c101_block_le {ω : ℂ} {m : ℕ} (hω : IsPrimitiveRoot ω m) (hm : Odd m) {c : ℝ}
    (hc : 0 < c) (hcw : ∀ w : ℂ, w ^ m = 1 → w ≠ 1 → ∀ y : ℝ, c ≤ ‖1 - (y : ℂ) * w‖)
    {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (i : ℕ) :
    ‖∏ l ∈ range m, n6_c101_fac ρ ω (m * i + l)‖ ≤
      (1 - ρ ^ (m * (2 * i + 1) * m)) * (1 + 2 * m * ρ ^ (2 * m * i) * (1 - ρ) / c) ^ m := by
  rw [norm_prod]
  calc ∏ l ∈ range m, ‖n6_c101_fac ρ ω (m * i + l)‖
      ≤ ∏ l ∈ range m, (‖1 - ((ρ ^ (m * (2 * i + 1)) : ℝ) : ℂ) * ω ^ (2 * l + 1)‖ *
          (1 + 2 * m * ρ ^ (2 * m * i) * (1 - ρ) / c)) :=
        prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun l hl ↦
          n6_c101_fac_le hω hm hc hcw h0 h1 i l (mem_range.1 hl)
    _ = ‖∏ l ∈ range m, (1 - ((ρ ^ (m * (2 * i + 1)) : ℝ) : ℂ) * ω ^ (2 * l + 1))‖ *
          (1 + 2 * m * ρ ^ (2 * m * i) * (1 - ρ) / c) ^ m := by
        rw [prod_mul_distrib, prod_const, card_range, norm_prod]
    _ = _ := by
        rw [n6_c101_prod_odd hω hm, ← ofReal_pow, ← ofReal_one, ← ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, ← pow_mul,
          abs_of_nonneg (by linarith [pow_le_one₀ (n := m * (2 * i + 1) * m) h0 h1])]

lemma n6_c101_prod_blocks (f : ℕ → ℂ) (m I : ℕ) :
    ∏ j ∈ range (m * I), f j = ∏ i ∈ range I, ∏ l ∈ range m, f (m * i + l) := by
  induction I with
  | zero => simp
  | succ I ih => rw [mul_add, mul_one, prod_range_add, ih, prod_range_succ]

/-- `Π_{i<I}(1 − ρ^{m(2i+1)m})(1 + e_i)^m ≤ m²(1 − ρ)·exp(2m²/c)` for `I ≥ 1`. -/
lemma n6_c101_blocks_le {m : ℕ} (hm0 : 0 < m) {c : ℝ} (hc : 0 < c) {ρ : ℝ} (h0 : 0 ≤ ρ)
    (h1 : ρ ≤ 1) {I : ℕ} (hI : 1 ≤ I) :
    ∏ i ∈ range I, ((1 - ρ ^ (m * (2 * i + 1) * m)) *
        (1 + 2 * m * ρ ^ (2 * m * i) * (1 - ρ) / c) ^ m) ≤
      (m * m) * (1 - ρ) * Real.exp (m * (2 * m / c)) := by
  have h1ρ : 0 ≤ 1 - ρ := by linarith
  rw [prod_mul_distrib]
  have hA : ∏ i ∈ range I, (1 - ρ ^ (m * (2 * i + 1) * m)) ≤ (m * m) * (1 - ρ) := by
    obtain ⟨J, rfl⟩ : ∃ J, I = J + 1 := ⟨I - 1, by omega⟩
    rw [prod_range_succ']
    have hJ : ∏ i ∈ range J, (1 - ρ ^ (m * (2 * (i + 1) + 1) * m)) ≤ 1 :=
      prod_le_one₀ (fun i _ ↦ by linarith [pow_le_one₀ (n := m * (2 * (i + 1) + 1) * m) h0 h1])
        fun i _ ↦ by linarith [pow_nonneg h0 (m * (2 * (i + 1) + 1) * m)]
    have h0' : 0 ≤ 1 - ρ ^ (m * (2 * 0 + 1) * m) := by
      linarith [pow_le_one₀ (n := m * (2 * 0 + 1) * m) h0 h1]
    have hb := n6_c101_bern h0 (m * m)
    simp only [mul_zero, zero_add, mul_one] at h0' ⊢
    push_cast at hb
    calc (∏ i ∈ range J, (1 - ρ ^ (m * (2 * (i + 1) + 1) * m))) * (1 - ρ ^ (m * m))
        ≤ 1 * (1 - ρ ^ (m * m)) := mul_le_mul_of_nonneg_right hJ h0'
      _ ≤ _ := by linarith
  have hB : ∏ i ∈ range I, (1 + 2 * m * ρ ^ (2 * m * i) * (1 - ρ) / c) ^ m ≤
      Real.exp (m * (2 * m / c)) := by
    have hle : ∀ i ∈ range I, (1 + 2 * m * ρ ^ (2 * m * i) * (1 - ρ) / c) ^ m ≤
        Real.exp (m * (2 * m * ρ ^ (2 * m * i) * (1 - ρ) / c)) := fun i _ ↦ by
      rw [Real.exp_nat_mul]
      have := Real.add_one_le_exp (2 * m * ρ ^ (2 * m * i) * (1 - ρ) / c)
      exact pow_le_pow_left₀ (by positivity) (by linarith) m
    refine (prod_le_prod₀ (fun i _ ↦ by positivity) hle).trans ?_
    rw [← Real.exp_sum, Real.exp_le_exp, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
    have hgeom := geom_sum_mul_of_le_one (x := ρ ^ (2 * m)) (pow_le_one₀ h0 h1) I
    have hx : ρ ^ (2 * m) ≤ ρ := by
      simpa using pow_le_pow_of_le_one h0 h1 (show 1 ≤ 2 * m by omega)
    have hS : 0 ≤ ∑ i ∈ range I, (ρ ^ (2 * m)) ^ i := sum_nonneg fun i _ ↦ by positivity
    have hsum : ∑ i ∈ range I, 2 * m * ρ ^ (2 * m * i) * (1 - ρ) / c =
        2 * m / c * ((∑ i ∈ range I, (ρ ^ (2 * m)) ^ i) * (1 - ρ)) := by
      rw [sum_mul, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← pow_mul]; ring
    rw [hsum]
    have : (∑ i ∈ range I, (ρ ^ (2 * m)) ^ i) * (1 - ρ) ≤ 1 := by
      calc (∑ i ∈ range I, (ρ ^ (2 * m)) ^ i) * (1 - ρ)
          ≤ (∑ i ∈ range I, (ρ ^ (2 * m)) ^ i) * (1 - ρ ^ (2 * m)) :=
            mul_le_mul_of_nonneg_left (by linarith) hS
        _ = 1 - (ρ ^ (2 * m)) ^ I := hgeom
        _ ≤ 1 := by linarith [pow_nonneg (pow_nonneg h0 (2 * m)) I]
    calc 2 * m / c * ((∑ i ∈ range I, (ρ ^ (2 * m)) ^ i) * (1 - ρ)) ≤ 2 * m / c * 1 :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hA0 : 0 ≤ ∏ i ∈ range I, (1 - ρ ^ (m * (2 * i + 1) * m)) :=
    prod_nonneg fun i _ ↦ by linarith [pow_le_one₀ (n := m * (2 * i + 1) * m) h0 h1]
  calc _ ≤ (m * m) * (1 - ρ) * ∏ i ∈ range I, (1 + 2 * m * ρ ^ (2 * m * i) * (1 - ρ) / c) ^ m :=
        mul_le_mul_of_nonneg_right hA (prod_nonneg fun i _ ↦ by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hB (by positivity)

/-- `|(ρω; ρ²ω²)_n| ≤ C(1 − ρ)` for all `0 ≤ ρ ≤ 1` and `n > (m − 1)/2`. -/
lemma n6_c101_poch_le {ω : ℂ} {m : ℕ} (hω : IsPrimitiveRoot ω m) (hm : Odd m) :
    ∃ C, ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 → ∀ n, (m - 1) / 2 < n →
      ‖∏ j ∈ range n, n6_c101_fac ρ ω j‖ ≤ C * (1 - ρ) := by
  have hm0 := hm.pos
  have hωn : ‖ω‖ = 1 := hω.norm'_eq_one hm0.ne'
  obtain ⟨c, hc, hcw⟩ := n6_c101_exists_c hm
  set K := Real.exp (m * (2 * m / c))
  have hK : 1 ≤ K := Real.one_le_exp (by positivity)
  refine ⟨2 ^ m * (m * m) * K, fun ρ h0 h1 n hn ↦ ?_⟩
  have h1ρ : 0 ≤ 1 - ρ := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  rcases lt_or_ge n m with hnm | hnm
  · -- the factor `j = (m − 1)/2` is `1 − ρ^m`
    set c0 := (m - 1) / 2
    have hc0 : c0 ∈ range n := mem_range.2 hn
    have h2c : 2 * c0 + 1 = m := by obtain ⟨k, hk⟩ := hm; omega
    rw [← mul_prod_erase _ _ hc0, norm_mul, norm_prod]
    have hf0 : ‖n6_c101_fac ρ ω c0‖ ≤ m * (1 - ρ) := by
      rw [n6_c101_fac, h2c, hω.pow_eq_one, mul_one, ← ofReal_one, ← ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [pow_le_one₀ (n := m) h0 h1])]
      exact n6_c101_bern h0 m
    have hrest : ∏ j ∈ (range n).erase c0, ‖n6_c101_fac ρ ω j‖ ≤ 2 ^ m := by
      calc ∏ j ∈ (range n).erase c0, ‖n6_c101_fac ρ ω j‖ ≤ ∏ _j ∈ (range n).erase c0, (2 : ℝ) :=
            prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ n6_c101_fac_norm_le hωn h0 h1 j
        _ = 2 ^ (n - 1) := by rw [prod_const, card_erase_of_mem hc0, card_range]
        _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
    calc ‖n6_c101_fac ρ ω c0‖ * ∏ j ∈ (range n).erase c0, ‖n6_c101_fac ρ ω j‖
        ≤ (m * (1 - ρ)) * 2 ^ m := mul_le_mul hf0 hrest (prod_nonneg fun _ _ ↦ norm_nonneg _)
          (by positivity)
      _ ≤ _ := by
        have : (m : ℝ) ≤ m * m * K := by nlinarith
        have h2 : (0 : ℝ) ≤ 2 ^ m * (1 - ρ) := by positivity
        nlinarith
  · set I := n / m
    have hI : 1 ≤ I := (Nat.one_le_div_iff hm0).2 hnm
    have hn' : n = m * I + n % m := (Nat.div_add_mod n m).symm
    rw [hn', prod_range_add, norm_mul, n6_c101_prod_blocks, norm_prod]
    have hB : ∏ i ∈ range I, ‖∏ l ∈ range m, n6_c101_fac ρ ω (m * i + l)‖ ≤
        (m * m) * (1 - ρ) * K :=
      (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
        n6_c101_block_le hω hm hc hcw h0 h1 i).trans (n6_c101_blocks_le hm0 hc h0 h1 hI)
    have hR : ‖∏ x ∈ range (n % m), n6_c101_fac ρ ω (m * I + x)‖ ≤ 2 ^ m := by
      rw [norm_prod]
      calc ∏ x ∈ range (n % m), ‖n6_c101_fac ρ ω (m * I + x)‖ ≤ ∏ _x ∈ range (n % m), (2 : ℝ) :=
            prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ n6_c101_fac_norm_le hωn h0 h1 _
        _ = 2 ^ (n % m) := by rw [prod_const, card_range]
        _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (Nat.mod_lt n hm0).le
    calc (∏ i ∈ range I, ‖∏ l ∈ range m, n6_c101_fac ρ ω (m * i + l)‖) *
          ‖∏ x ∈ range (n % m), n6_c101_fac ρ ω (m * I + x)‖
        ≤ ((m * m) * (1 - ρ) * K) * 2 ^ m :=
          mul_le_mul hB hR (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- `(1 − ρ)·Σ_n ρ^{n²} ≤ 1/(N ρ^{N²+N})` for `0 < ρ < 1`, `N ≥ 1`. -/
lemma n6_c101_sq_sum_le {N : ℕ} (hN : 0 < N) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    (1 - ρ) * ∑' i : ℕ, ρ ^ (i ^ 2) ≤ 1 / (N * ρ ^ (N ^ 2 + N)) := by
  have hρN : ρ ^ N < 1 := pow_lt_one₀ h0.le h1 hN.ne'
  have hpN : 0 < ρ ^ (N ^ 2) := pow_pos h0 _
  have hterm : ∀ i : ℕ, ρ ^ (i ^ 2) ≤ (ρ ^ (N ^ 2))⁻¹ * (ρ ^ N) ^ i := fun i ↦ by
    rw [le_inv_mul_iff₀ hpN, ← pow_add, ← pow_mul]
    exact pow_le_pow_of_le_one h0.le h1.le (by nlinarith)
  have hgeo : Summable fun i : ℕ ↦ (ρ ^ N) ^ i :=
    summable_geometric_of_lt_one (pow_nonneg h0.le _) hρN
  have hs : Summable fun i : ℕ ↦ ρ ^ (i ^ 2) :=
    (hgeo.mul_left _).of_nonneg_of_le (fun i ↦ pow_nonneg h0.le _) hterm
  have hle : ∑' i : ℕ, ρ ^ (i ^ 2) ≤ (ρ ^ (N ^ 2))⁻¹ * (1 - ρ ^ N)⁻¹ := by
    rw [← tsum_geometric_of_lt_one (pow_nonneg h0.le _) hρN, ← tsum_mul_left]
    exact hs.tsum_le_tsum hterm (hgeo.mul_left _)
  have hgeom : (1 - ρ) * (N * ρ ^ N) ≤ 1 - ρ ^ N := by
    have h := geom_sum_mul_of_le_one h1.le N
    have : (N : ℝ) * ρ ^ N ≤ ∑ i ∈ range N, ρ ^ i := by
      calc (N : ℝ) * ρ ^ N = ∑ _i ∈ range N, ρ ^ N := by rw [sum_const, card_range, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum fun i hi ↦
          pow_le_pow_of_le_one h0.le h1.le (mem_range.1 hi).le
    nlinarith
  have h1ρ : 0 < 1 - ρ := by linarith
  have hNp : (0 : ℝ) < N * ρ ^ N := by positivity
  calc (1 - ρ) * ∑' i : ℕ, ρ ^ (i ^ 2) ≤ (1 - ρ) * ((ρ ^ (N ^ 2))⁻¹ * (1 - ρ ^ N)⁻¹) :=
        mul_le_mul_of_nonneg_left hle h1ρ.le
    _ = (ρ ^ (N ^ 2))⁻¹ * ((1 - ρ) / (1 - ρ ^ N)) := by ring
    _ ≤ (ρ ^ (N ^ 2))⁻¹ * ((1 - ρ) / ((1 - ρ) * (N * ρ ^ N))) := by
        gcongr
    _ = 1 / (N * ρ ^ (N ^ 2 + N)) := by
        rw [pow_add]; field_simp

/-- `(1 − ρ)·Σ_n ρ^{n²} → 0` as `ρ → 1⁻`. -/
lemma n6_c101_sq_sum_tendsto :
    Tendsto (fun ρ : ℝ ↦ (1 - ρ) * ∑' i : ℕ, ρ ^ (i ^ 2)) (𝓝[<] 1) (𝓝 0) := by
  have hev : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ρ ∈ Set.Ioo 0 1 := Ioo_mem_nhdsLT one_pos
  refine tendsto_order.2 ⟨fun a ha ↦ hev.mono fun ρ hρ ↦ ?_, fun ε hε ↦ ?_⟩
  · exact ha.trans_le (mul_nonneg (by linarith [hρ.2]) (tsum_nonneg fun i ↦
      pow_nonneg hρ.1.le _))
  · obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    have hN0 : 0 < N := by
      have : (0 : ℝ) < N := lt_trans (by positivity) hN
      exact_mod_cast this
    have hc : Tendsto (fun ρ : ℝ ↦ ρ ^ (N ^ 2 + N)) (𝓝[<] 1) (𝓝 1) := by
      have := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio (1 : ℝ))
        ((continuous_pow (N ^ 2 + N)).tendsto (1 : ℝ))
      simpa using this
    have hhalf := (tendsto_order.1 hc).1 (1 / 2) (by norm_num)
    filter_upwards [hev, hhalf] with ρ hρ hρh
    refine (n6_c101_sq_sum_le hN0 hρ.1 hρ.2).trans_lt ?_
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
    rw [div_lt_iff₀ (by positivity)]
    have : 2 < ε * N := by rwa [div_lt_iff₀ hε, mul_comm] at hN
    nlinarith

/-- **Radial continuity at an odd-order root.** For `e(n) ≥ n²`,
`Σ_n (−ρω)^{e(n)} (ρω; ρ²ω²)_n → Σ_{n ≤ (m−1)/2} (−ω)^{e(n)} (ω; ω²)_n` as `ρ → 1⁻`. -/
theorem n6_c101_radial {ω : ℂ} {m : ℕ} (hω : IsPrimitiveRoot ω m) (hm : Odd m) (e : ℕ → ℕ)
    (he : ∀ n, n ^ 2 ≤ e n) :
    Tendsto (fun ρ : ℝ ↦ ∑' n, (-((ρ : ℂ) * ω)) ^ e n * ∏ j ∈ range n, n6_c101_fac ρ ω j)
      (𝓝[<] 1)
      (𝓝 (∑ n ∈ range ((m - 1) / 2 + 1), (-ω) ^ e n * ∏ j ∈ range n, n6_c101_fac 1 ω j)) := by
  have hm0 := hm.pos
  have hωn : ‖ω‖ = 1 := hω.norm'_eq_one hm0.ne'
  obtain ⟨C, hC⟩ := n6_c101_poch_le hω hm
  set k := (m - 1) / 2 + 1
  set T : ℝ → ℕ → ℂ := fun ρ n ↦ (-((ρ : ℂ) * ω)) ^ e n * ∏ j ∈ range n, n6_c101_fac ρ ω j
  have hnormT : ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 → ∀ n, k ≤ n → ‖T ρ n‖ ≤ C * (1 - ρ) * ρ ^ (n ^ 2) := by
    intro ρ h0 h1 n hn
    simp only [T]
    rw [norm_mul, norm_pow, norm_neg, norm_mul, hωn, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg h0]
    have hp : ρ ^ e n ≤ ρ ^ (n ^ 2) := pow_le_pow_of_le_one h0 h1 (he n)
    have hP := hC ρ h0 h1 n (by omega)
    have hP0 : 0 ≤ C * (1 - ρ) := (norm_nonneg _).trans hP
    calc ρ ^ e n * ‖∏ j ∈ range n, n6_c101_fac ρ ω j‖ ≤ ρ ^ (n ^ 2) * (C * (1 - ρ)) :=
          mul_le_mul hp hP (norm_nonneg _) (pow_nonneg h0 _)
      _ = _ := by ring
  have hev : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ρ ∈ Set.Ioo 0 1 := Ioo_mem_nhdsLT one_pos
  have hsq : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → Summable fun i : ℕ ↦ ρ ^ (i ^ 2) := fun ρ h0 h1 ↦
    (summable_geometric_of_lt_one h0.le h1).of_nonneg_of_le (fun i ↦ pow_nonneg h0.le _)
      fun i ↦ pow_le_pow_of_le_one h0.le h1.le (by nlinarith)
  -- split off the head
  have hsplit : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ∑' n, T ρ n =
      ∑ n ∈ range k, T ρ n + ∑' n, T ρ (n + k) := hev.mono fun ρ hρ ↦ by
    have hs : Summable (T ρ) := by
      refine Summable.of_norm_bounded_eventually_nat ((hsq ρ hρ.1 hρ.2).mul_left (C * (1 - ρ)))
        ?_
      filter_upwards [eventually_ge_atTop k] with n hn
      exact hnormT ρ hρ.1.le hρ.2.le n hn
    exact (hs.sum_add_tsum_nat_add k).symm
  have hhead : Tendsto (fun ρ : ℝ ↦ ∑ n ∈ range k, T ρ n) (𝓝[<] 1)
      (𝓝 (∑ n ∈ range k, (-ω) ^ e n * ∏ j ∈ range n, n6_c101_fac 1 ω j)) := by
    have hcont : Continuous fun ρ : ℝ ↦ ∑ n ∈ range k, T ρ n := by
      simp only [T, n6_c101_fac]
      fun_prop
    have := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio (1 : ℝ)) (hcont.tendsto 1)
    simpa [T] using this
  have htail : Tendsto (fun ρ : ℝ ↦ ∑' n, T ρ (n + k)) (𝓝[<] 1) (𝓝 0) := by
    have hlim : Tendsto (fun ρ : ℝ ↦ C * ((1 - ρ) * ∑' i : ℕ, ρ ^ (i ^ 2))) (𝓝[<] 1)
        (𝓝 0) := by
      simpa using n6_c101_sq_sum_tendsto.const_mul C
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hev] with ρ hρ
    have hg : HasSum (fun i : ℕ ↦ C * (1 - ρ) * ρ ^ (i ^ 2))
        (C * ((1 - ρ) * ∑' i : ℕ, ρ ^ (i ^ 2))) := by
      have := ((hsq ρ hρ.1 hρ.2).hasSum).mul_left (C * (1 - ρ))
      rwa [mul_assoc] at this
    refine tsum_of_norm_bounded hg fun i ↦ ?_
    refine (hnormT ρ hρ.1.le hρ.2.le (i + k) (by omega)).trans ?_
    have hP0 : 0 ≤ C * (1 - ρ) :=
      (norm_nonneg _).trans (hC ρ hρ.1.le hρ.2.le ((m - 1) / 2 + 1) (by omega))
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hρ.1.le hρ.2.le (Nat.pow_le_pow_left (by omega) 2)) hP0
  have := hhead.add htail
  rw [add_zero] at this
  exact this.congr' (hsplit.mono fun ρ h ↦ h.symm)

end MockTheta.N6

end
