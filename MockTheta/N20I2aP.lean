module

public import MockTheta.N20Pair
public import MockTheta.V60P14C
public import MockTheta.Theorem42
import Mathlib.Tactic

/-!
# (P) and (I3) of v59 over `ℂ`, in the base `p`

For `0 < |p| < 1` (the base `p = −t` of v60), from Lemma P14 over `ℂ` (`V60C.lemmaP14`):

* `n20a_hasSum_A1`: `(−p; p)∞·Σ_m (−1)^m p^{m(m+1)/2}/(p²; p²)_m = Σ_j p^{2j²+j}/(p²; p²)_j`
  (Gauss's identity);
* `n20a_hasSum_A0`: `(−p; p)∞·Σ_m (−1)^m p^{m(m−1)/2}/(p²; p²)_m = Σ_j p^{2j²+3j+1}/(p²; p²)_j`
  (the companion of Gauss's identity, `n20a_G_spec`);
* `n20a_hasSum_frt`: `(−p; p)∞·Σ_M (−1)^{M−1} w_M p^{M(M+1)/2}/(p²; p²)_M
  = Σ_k p^{2k²+3k+1}/((p²; p²)_k(1 − p^{2k+1}))` (the finite identity of Theorem 42 of v60).

The signs of period 4 (`n20a_signs`) turn the series of v57 in the variable `t` into these.
-/

@[expose] public section

namespace MockTheta.N20

open Finset QSeries.AppellLerch QSeries.Identities QSeries.Analytic MockTheta.N14 MockTheta.N18

/-! ## Signs and exponents -/

lemma n20a_four_induction {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h : ∀ m, P m → P (m + 4)) : ∀ m, P m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.lt_or_ge m 4 with hm | hm
    · interval_cases m <;> assumption
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
      exact h k (ih k (by omega))

lemma n20a_choose_add_four (m : ℕ) : (m + 4).choose 2 = m.choose 2 + 2 * (2 * m + 3) := by
  have h1 : (m + 4).choose 2 = (m + 3).choose 2 + (m + 3) := PropN.choose_two_succ (m + 3)
  have h2 : (m + 3).choose 2 = (m + 2).choose 2 + (m + 2) := PropN.choose_two_succ (m + 2)
  have h3 : (m + 2).choose 2 = (m + 1).choose 2 + (m + 1) := PropN.choose_two_succ (m + 1)
  have h4 := PropN.choose_two_succ m
  omega

/-- The signs of period 4 in the base `p = −t` (v60 §1): `ε_m(−1)^{m(m+1)/2} = (−1)^m`,
`ε′_m(−1)^{m(m+1)/2} = 1`, `ε′_m(−1)^{m(m−1)/2} = (−1)^m`, `ε_m(−1)^{m(m−1)/2} = 1`. -/
lemma n20a_signs (m : ℕ) :
    n20_eps m * (-1) ^ (m + 1).choose 2 = (-1) ^ m ∧ n20_epsp m * (-1) ^ (m + 1).choose 2 = 1 ∧
      n20_epsp m * (-1) ^ m.choose 2 = (-1) ^ m ∧ n20_eps m * (-1) ^ m.choose 2 = 1 := by
  induction m using n20a_four_induction with
  | h0 => simp [n20_eps, n20_epsp]
  | h1 => simp [n20_eps, n20_epsp]
  | h2 => norm_num [n20_eps, n20_epsp, Nat.choose]
  | h3 => norm_num [n20_eps, n20_epsp, Nat.choose]
  | h m ih =>
    have e1 : n20_eps (m + 4) = n20_eps m := by simp [n20_eps]
    have e2 : n20_epsp (m + 4) = n20_epsp m := by simp [n20_epsp]
    have e3 : ((-1 : ℂ)) ^ (m + 4 + 1).choose 2 = (-1) ^ (m + 1).choose 2 := by
      rw [show m + 4 + 1 = m + 1 + 4 by ring, n20a_choose_add_four, pow_add, pow_mul]
      norm_num
    have e4 : ((-1 : ℂ)) ^ (m + 4).choose 2 = (-1) ^ m.choose 2 := by
      rw [n20a_choose_add_four, pow_add, pow_mul]
      norm_num
    have e5 : ((-1 : ℂ)) ^ (m + 4) = (-1) ^ m := by rw [pow_add]; norm_num
    rw [e1, e2, e3, e4, e5]
    exact ih

lemma n20a_choose_double (j : ℕ) : (2 * j).choose 2 + j = 2 * j ^ 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := PropN.choose_two_succ (2 * j + 1)
    have h2 := PropN.choose_two_succ (2 * j)
    have h3 : 2 * (j + 1) ^ 2 = 2 * j ^ 2 + 4 * j + 2 := by ring
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
    omega

lemma n20a_choose_odd (j : ℕ) : (2 * j + 1).choose 2 = 2 * j ^ 2 + j := by
  have h1 := PropN.choose_two_succ (2 * j)
  have h2 := n20a_choose_double j
  omega

lemma n20a_choose_even_succ (j : ℕ) : (2 * j + 1 + 1).choose 2 = 2 * j ^ 2 + 3 * j + 1 := by
  have h1 := PropN.choose_two_succ (2 * j + 1)
  have h2 := n20a_choose_odd j
  omega

lemma n20a_neg_one_pow_sq (M : ℕ) : (-1 : ℂ) ^ M ^ 2 = (-1) ^ M := by
  rcases Nat.even_or_odd M with h | h
  · rw [h.neg_one_pow, (h.pow_of_ne_zero two_ne_zero).neg_one_pow]
  · rw [h.neg_one_pow, h.pow.neg_one_pow]

/-! ## The `q`-Pochhammer symbols -/

variable {p : ℂ}

lemma n20a_qPoch_even (p : ℂ) (j : ℕ) :
    qPochhammer p p (2 * j) = qPochhammer p (p ^ 2) j * qPochhammer (p ^ 2) (p ^ 2) j := by
  induction j with
  | zero => simp [qPochhammer]
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
    simp only [qPochhammer, prod_range_succ] at ih ⊢
    rw [ih]
    ring

lemma n20a_qPoch_odd (p : ℂ) (j : ℕ) :
    qPochhammer p p (2 * j + 1) =
      qPochhammer p (p ^ 2) j * (1 - p ^ (2 * j + 1)) * qPochhammer (p ^ 2) (p ^ 2) j := by
  rw [qPochhammer_succ', n20a_qPoch_even]
  ring

lemma n20a_qPoch_odd_succ (p : ℂ) (j : ℕ) :
    qPochhammer p (p ^ 2) (j + 1) = qPochhammer p (p ^ 2) j * (1 - p ^ (2 * j + 1)) := by
  rw [qPochhammer_succ']
  ring

lemma n20a_qPoch_ne (hp : ‖p‖ < 1) (j : ℕ) :
    qPochhammer p (p ^ 2) j ≠ 0 ∧ qPochhammer (p ^ 2) (p ^ 2) j ≠ 0 ∧ 1 - p ^ (2 * j + 1) ≠ 0 := by
  have h := qPochhammer_self_ne_zero hp (2 * j + 1)
  rw [n20a_qPoch_odd] at h
  exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).1).1, (mul_ne_zero_iff.mp h).2,
    (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).1).2⟩

/-! ## (P), first formula -/

/-- `(−p; p)∞·Σ_m (−1)^m p^{m(m+1)/2}/(p²; p²)_m = Σ_j p^{2j²+j}/(p²; p²)_j` (v60, (P) for
`A₁ = h(−1)`). -/
theorem n20a_hasSum_A1 (hp : ‖p‖ < 1) :
    HasSum (fun j : ℕ ↦ p ^ (2 * j ^ 2 + j) / qPochhammer (p ^ 2) (p ^ 2) j)
      (qPochhammerInf (-p) p *
        ∑' m : ℕ, (-1) ^ m * p ^ (m + 1).choose 2 / qPochhammer (p ^ 2) (p ^ 2) m) := by
  have hP := (V60C.lemmaP14 hp (fun m ↦ (-1) ^ m) (C := 1) (R := 1) (fun m ↦ by simp)).2
  have hinj : Function.Injective fun j : ℕ ↦ 2 * j := fun a b h ↦ by
    simp only at h; omega
  have hz : ∀ N ∉ Set.range (fun j : ℕ ↦ 2 * j), p ^ ((N + 1).choose 2) *
      (∑ m ∈ range (N + 1), qChoose p N m * (-1) ^ m) / qPochhammer p p N = 0 := by
    intro N hN
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' N
    · exact absurd ⟨j, rfl⟩ hN
    · have h := qChooseAltSum_odd p j
      rw [qChooseAltSum] at h
      rw [h, mul_zero, zero_div]
  have hP' := (hinj.hasSum_iff hz).mpr hP
  convert hP' using 2 with j
  simp only [Function.comp_apply]
  have hG := qChooseAltSum_even p j
  rw [qChooseAltSum] at hG
  rw [hG, n20a_qPoch_even, n20a_choose_odd]
  obtain ⟨h1, h2, -⟩ := n20a_qPoch_ne hp j
  field_simp

/-! ## (P), second formula -/

/-- `G_N = Σ_m [N; m](−1/p)^m`. -/
noncomputable def n20a_G (p : ℂ) (N : ℕ) : ℂ :=
  ∑ m ∈ range (N + 1), qChoose p N m * ((-1) ^ m * p⁻¹ ^ m)

lemma n20a_G_succ (hp0 : p ≠ 0) (N : ℕ) :
    n20a_G p (N + 1) = -p⁻¹ * n20a_G p N + qChooseAltSum p N := by
  rw [n20a_G, sum_qChoose_succ_mul, n20a_G, qChooseAltSum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  have e : p ^ k * p⁻¹ ^ k = 1 := by rw [← mul_pow, mul_inv_cancel₀ hp0, one_pow]
  rw [pow_succ, pow_succ]
  linear_combination (qChoose p N k * (-1) ^ k) * e

/-- The companion of Gauss's identity (v60 §1): `p^{2j}G_{2j} = (p; p²)_j` and
`p^{2j+1}G_{2j+1} = −(p; p²)_{j+1}` for `G_N = Σ_m [N; m](−1/p)^m`. -/
lemma n20a_G_spec (hp0 : p ≠ 0) (j : ℕ) :
    n20a_G p (2 * j) * p ^ (2 * j) = qPochhammer p (p ^ 2) j ∧
      n20a_G p (2 * j + 1) * p ^ (2 * j + 1) = -qPochhammer p (p ^ 2) (j + 1) := by
  have hodd : ∀ j, n20a_G p (2 * j) * p ^ (2 * j) = qPochhammer p (p ^ 2) j →
      n20a_G p (2 * j + 1) * p ^ (2 * j + 1) = -qPochhammer p (p ^ 2) (j + 1) := by
    intro j h
    have e : p⁻¹ * p ^ (2 * j + 1) = p ^ (2 * j) := by rw [pow_succ]; field_simp
    rw [n20a_G_succ hp0, qChooseAltSum_even, n20a_qPoch_odd_succ]
    linear_combination (-n20a_G p (2 * j)) * e - h
  have heven : ∀ j, n20a_G p (2 * j) * p ^ (2 * j) = qPochhammer p (p ^ 2) j := by
    intro j
    induction j with
    | zero => simp [n20a_G, qPochhammer]
    | succ j ih =>
      have ho := hodd j ih
      have e : p⁻¹ * p ^ (2 * j + 1 + 1) = p ^ (2 * j + 1) := by
        rw [pow_succ (n := 2 * j + 1)]; field_simp
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, n20a_G_succ hp0, qChooseAltSum_odd]
      linear_combination (-n20a_G p (2 * j + 1)) * e - ho
  exact ⟨heven j, hodd j (heven j)⟩

/-- `(−p; p)∞·Σ_m (−1)^m p^{m(m−1)/2}/(p²; p²)_m = Σ_j p^{2j²+3j+1}/(p²; p²)_j` (v60, (P) for
`A₀ = h(−1/p)`). -/
theorem n20a_hasSum_A0 (hp0 : p ≠ 0) (hp : ‖p‖ < 1) :
    HasSum (fun j : ℕ ↦ p ^ (2 * j ^ 2 + 3 * j + 1) / qPochhammer (p ^ 2) (p ^ 2) j)
      (qPochhammerInf (-p) p *
        ∑' m : ℕ, (-1) ^ m * p ^ m.choose 2 / qPochhammer (p ^ 2) (p ^ 2) m) := by
  have hc : ∀ m : ℕ, ‖(-1 : ℂ) ^ m * p⁻¹ ^ m‖ ≤ 1 * ‖p‖⁻¹ ^ m := fun m ↦ by simp
  have hT : ∑' m : ℕ, (-1) ^ m * p⁻¹ ^ m * p ^ (m + 1).choose 2 /
      qPochhammer (p ^ 2) (p ^ 2) m =
      ∑' m : ℕ, (-1) ^ m * p ^ m.choose 2 / qPochhammer (p ^ 2) (p ^ 2) m :=
    tsum_congr fun m ↦ by
      have e : p ^ m * p⁻¹ ^ m = 1 := by rw [← mul_pow, mul_inv_cancel₀ hp0, one_pow]
      rw [PropN.choose_two_succ, pow_add]
      congr 1
      linear_combination ((-1) ^ m * p ^ m.choose 2) * e
  set f : ℕ → ℂ := fun N ↦ p ^ (N + 1).choose 2 * n20a_G p N / qPochhammer p p N with hf
  have hP : HasSum f (qPochhammerInf (-p) p *
      ∑' m : ℕ, (-1) ^ m * p ^ m.choose 2 / qPochhammer (p ^ 2) (p ^ 2) m) := by
    rw [← hT]
    exact (V60C.lemmaP14 hp (fun m ↦ (-1) ^ m * p⁻¹ ^ m) hc).2
  have hf0 : ∀ j, f (2 * j) = p ^ (2 * j).choose 2 / qPochhammer (p ^ 2) (p ^ 2) j := by
    intro j
    obtain ⟨h1, h2, -⟩ := n20a_qPoch_ne hp j
    have hG := (n20a_G_spec hp0 j).1
    rw [hf]
    dsimp only
    rw [n20a_qPoch_even, PropN.choose_two_succ, pow_add, div_eq_div_iff (mul_ne_zero h1 h2) h2]
    linear_combination (p ^ (2 * j).choose 2 * qPochhammer (p ^ 2) (p ^ 2) j) * hG
  have hf1 : ∀ j, f (2 * j + 1) =
      -p ^ (2 * j + 1).choose 2 / qPochhammer (p ^ 2) (p ^ 2) j := by
    intro j
    obtain ⟨h1, h2, h3⟩ := n20a_qPoch_ne hp j
    have hG := (n20a_G_spec hp0 j).2
    rw [n20a_qPoch_odd_succ] at hG
    rw [hf]
    dsimp only
    rw [n20a_qPoch_odd, PropN.choose_two_succ (2 * j + 1), pow_add,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero h1 h3) h2) h2]
    linear_combination (p ^ (2 * j + 1).choose 2 * qPochhammer (p ^ 2) (p ^ 2) j) * hG
  have hie : Function.Injective fun j : ℕ ↦ 2 * j := fun a b h ↦ by
    simp only at h; omega
  have hio : Function.Injective fun j : ℕ ↦ 2 * j + 1 := fun a b h ↦ by
    simp only at h; omega
  have he : HasSum (fun j ↦ f (2 * j)) (∑' j, f (2 * j)) :=
    (hP.summable.comp_injective hie).hasSum
  have ho : HasSum (fun j ↦ f (2 * j + 1)) (∑' j, f (2 * j + 1)) :=
    (hP.summable.comp_injective hio).hasSum
  have hS := (he.even_add_odd ho).unique hP
  have h2 := he.add ho
  rw [hS] at h2
  have h3 := (hasSum_nat_add_iff' 1).mpr h2
  simp only [hf0, hf1] at h3
  have h0 : ∑ i ∈ range 1, (p ^ (2 * i).choose 2 / qPochhammer (p ^ 2) (p ^ 2) i +
      -p ^ (2 * i + 1).choose 2 / qPochhammer (p ^ 2) (p ^ 2) i) = 0 := by
    simp [qPochhammer]
  rw [h0, sub_zero] at h3
  refine h3.congr_fun fun j ↦ ?_
  obtain ⟨-, h2, -⟩ := n20a_qPoch_ne hp j
  obtain ⟨-, h2', -⟩ := n20a_qPoch_ne hp (j + 1)
  have hq : qPochhammer (p ^ 2) (p ^ 2) (j + 1) =
      qPochhammer (p ^ 2) (p ^ 2) j * (1 - p ^ (2 * j + 2)) := by
    rw [qPochhammer_succ']; ring
  rw [hq] at h2'
  have h4 := (mul_ne_zero_iff.mp h2').2
  rw [hq, show 2 * (j + 1) = 2 * j + 1 + 1 by ring, PropN.choose_two_succ (2 * j + 1 + 1),
    n20a_choose_even_succ, pow_add _ _ (2 * j + 1 + 1)]
  field_simp
  ring

/-! ## (I3) -/

lemma n20a_norm_wT_le (hp : ‖p‖ < 1) (m : ℕ) : ‖PropN.wT p m‖ ≤ 2 ^ m := by
  rw [PropN.wT]
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ n ∈ range m, ‖p ^ (m.choose 2 - (n + 1).choose 2)‖ ≤ 1 := fun n _ ↦ by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hp.le
  refine (sum_le_sum h1).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul, mul_one]
  exact_mod_cast Nat.lt_two_pow_self.le

/-- `(−p; p)∞·Σ_M (−1)^{M−1}w_M p^{M(M+1)/2}/(p²; p²)_M
= Σ_k p^{2k²+3k+1}/((p²; p²)_k(1 − p^{2k+1}))` (Theorem 42 of v60 after summing over `n`),
`w_M = Σ_{n<M} p^{M(M−1)/2 − n(n+1)/2}` (`PropN.wT`). -/
theorem n20a_hasSum_frt (hp : ‖p‖ < 1) :
    HasSum (fun k : ℕ ↦ p ^ (2 * k ^ 2 + 3 * k + 1) /
        (qPochhammer (p ^ 2) (p ^ 2) k * (1 - p ^ (2 * k + 1))))
      (qPochhammerInf (-p) p * ∑' M : ℕ, -(-1) ^ M * PropN.wT p M * p ^ (M + 1).choose 2 /
          qPochhammer (p ^ 2) (p ^ 2) M) := by
  have hc : ∀ m : ℕ, ‖-(-1) ^ m * PropN.wT p m‖ ≤ 1 * 2 ^ m := fun m ↦ by
    rw [norm_mul, norm_neg, norm_pow, norm_neg, norm_one, one_pow]
    exact mul_le_mul_of_nonneg_left (n20a_norm_wT_le hp m) zero_le_one
  have hP := (V60C.lemmaP14 hp (fun m ↦ -(-1) ^ m * PropN.wT p m) hc).2
  have hinj : Function.Injective fun j : ℕ ↦ 2 * j + 1 := fun a b h ↦ by
    simp only at h; omega
  have hz : ∀ N ∉ Set.range (fun j : ℕ ↦ 2 * j + 1), p ^ ((N + 1).choose 2) *
      (∑ m ∈ range (N + 1), qChoose p N m * (-(-1) ^ m * PropN.wT p m)) /
        qPochhammer p p N = 0 := by
    intro N hN
    have hG : ∑ m ∈ range (N + 1), qChoose p N m * (-(-1) ^ m * PropN.wT p m) = 0 := by
      change PropN.GT p N = 0
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' N
      · rcases j with _ | j
        · exact PropN.GT_zero _
        · rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, PropN.GT_succ, qChooseAltSum_odd]
      · exact absurd ⟨j, rfl⟩ hN
    rw [hG, mul_zero, zero_div]
  have hP' := (hinj.hasSum_iff hz).mpr hP
  convert hP' using 2 with j
  simp only [Function.comp_apply]
  have hG : ∑ m ∈ range (2 * j + 1 + 1), qChoose p (2 * j + 1) m *
      (-(-1) ^ m * PropN.wT p m) = qPochhammer p (p ^ 2) j := by
    change PropN.GT p (2 * j + 1) = _
    rw [PropN.GT_succ, qChooseAltSum_even]
  obtain ⟨h1, h2, h3⟩ := n20a_qPoch_ne hp j
  rw [hG, n20a_qPoch_odd, n20a_choose_even_succ]
  field_simp

/-- The terms of `𝔱` in the base `p = −t`. -/
lemma n20a_frt_term (hp0 : p ≠ 0) {n M : ℕ} (h : n < M) :
    (-p) ^ M ^ 2 * (n20_epsp n * ((-p) ^ (n + 1).choose 2)⁻¹) =
      (-1) ^ M * p ^ (M.choose 2 - (n + 1).choose 2) * p ^ (M + 1).choose 2 := by
  have hc : (n + 1).choose 2 ≤ M.choose 2 := Nat.choose_le_choose 2 h
  have hM : M ^ 2 = M.choose 2 - (n + 1).choose 2 + (n + 1).choose 2 + (M + 1).choose 2 := by
    have := PropN.choose_two_add_choose_two_succ M
    omega
  have hs := (n20a_signs n).2.1
  have hs2 : ((-1 : ℂ) ^ (n + 1).choose 2) * (-1) ^ (n + 1).choose 2 = 1 := by
    rw [← mul_pow]; norm_num
  rw [← mul_assoc, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ (neg_ne_zero.mpr hp0)), neg_pow p (M ^ 2),
    neg_pow p ((n + 1).choose 2), n20a_neg_one_pow_sq, hM, pow_add, pow_add]
  linear_combination ((-1) ^ M * p ^ (M.choose 2 - (n + 1).choose 2) * p ^ (n + 1).choose 2 *
    p ^ (M + 1).choose 2) * (((-1 : ℂ) ^ (n + 1).choose 2) * hs - n20_epsp n * hs2)

end MockTheta.N20
