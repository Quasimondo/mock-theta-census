module

public import MockTheta.N60FLemmaP74
public import MockTheta.T4244C
import Mathlib.Tactic

/-!
# v95 Lemma P74 (iii): the positive halves of `u₁`, `u₃`

For `A = diag(5, −3)`, `a₁ = (3/10, 1/6)`, `a₃ = (−1/10, 1/6)` (`MockTheta.N60FLemmaP74`): the
terms of `u_j` with `Q(r) > 0` lie on the cone `3|X| > 5|Y|` with weight `1`, and
`Q(r) = (3X² − 5Y²)/120` is `11/60 + e(3; n, ν)` resp. `−1/60 + e(1; −n, ν)` with the exponents
`e(c; r, s) = (5r² + cr)/2 − s(3s + 1)/2` of the cone sums of v244 Lemma P329 (b)
(`MockTheta.T4244C`). Those cone sums are `F₁(1, 1; q) = 𝒢(−1; q)` and
`−F₃(1, 1; q) = q·𝒢(−q; q)` for `|q| < 1` (`t4_P329_b_complex`, by Bailey's lemma), which gives
Lemma P74 (iii).
-/

@[expose] public section

open Complex Set
open scoped Real QTheory

noncomputable section
namespace MockTheta.N64
open MockTheta.ZwegersS MockTheta.N60 MockTheta.T4

/-- `𝒢(z; q) = Σ_{n≥0} zⁿq^{n(n+1)/2}(q; q)ₙ` (v85). -/
def n64_G (z q : ℂ) : ℂ := ∑' n : ℕ, z ^ n * q ^ (n + 1).choose 2 * (q; q)_n

/-- `Σ_{Q(r)>0} w(r)(−1)^{n+ν}q^{Q(r)}` with `q = e(z)`, `q^s = e(sz)`. -/
def n64_Nplus74 (a : ℝ × ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℤ × ℤ, ((if 0 < n60f_Q 1 (n60f_pt a n) then
      n60f_rhoA 1 (n60f_pt a n) + n60f_rhoP 1 (n60f_pt a n) else 0 : ℝ) : ℂ) *
    (-1 : ℂ) ^ (n.1 + n.2) * cexp (2 * π * I * z * n60f_Q 1 (n60f_pt a n))

lemma n64_G_neg_one (q : ℂ) : n64_G (-1) q = t4_cF1 q := rfl

lemma n64_G_neg_q (q : ℂ) : q * n64_G (-q) q = -t4_cF3 q := by
  rw [n64_G, t4_cF3, ← tsum_mul_left, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  rw [show (n + 2).choose 2 = (n + 1).choose 2 + n + 1 by
    have h := Nat.choose_succ_succ' (n + 1) 1
    rw [Nat.choose_one_right] at h
    exact h.trans (by ring)]
  rw [neg_pow]
  ring

/-- The cone sum of a class with `X = 10n + c₀`, `Y = 6ν + 1`: the weight of `Q(r) > 0`. -/
lemma n64_pos_term (a : ℝ × ℝ) (c₀ : ℤ) (ha : a = ((c₀ : ℝ) / 10, 1 / 6)) (hc : ¬ (5 : ℤ) ∣ c₀)
    (n : ℤ × ℤ) (z sg : ℂ) :
    ((if 0 < n60f_Q 1 (n60f_pt a n) then
      n60f_rhoA 1 (n60f_pt a n) + n60f_rhoP 1 (n60f_pt a n) else 0 : ℝ) : ℂ) * sg *
      cexp (2 * π * I * z * n60f_Q 1 (n60f_pt a n)) =
    if 5 * |6 * n.2 + 1| < 3 * |10 * n.1 + c₀| then
      sg * cexp (2 * π * I * z * ((3 * (10 * n.1 + c₀) ^ 2 - 5 * (6 * n.2 + 1) ^ 2 : ℤ) / 120 : ℝ))
    else 0 := by
  set r := n60f_pt a n
  have h1 : r.1 = ((10 * n.1 + c₀ : ℤ) : ℝ) / 10 := by
    simp only [r, n60f_pt, ha, Prod.fst_add]; push_cast; ring
  have h2 : r.2 = ((6 * n.2 + 1 : ℤ) : ℝ) / 6 := by
    simp only [r, n60f_pt, ha, Prod.snd_add]; push_cast; ring
  set X : ℤ := 10 * n.1 + c₀
  set Y : ℤ := 6 * n.2 + 1
  have hQ : n60f_Q 1 r = ((3 * X ^ 2 - 5 * Y ^ 2 : ℤ) / 120 : ℝ) := by
    rw [n60f_Q_eq, h1, h2]; push_cast; ring
  have hA : n60f_rhoA 1 r = V209.half3 (5 * |(Y : ℝ)|) (3 * |(X : ℝ)|) := by
    rw [n60f_rhoA_eq, h1, h2, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10),
      abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    exact V209.half3_congr (by constructor <;> intro h <;> linarith)
      (by constructor <;> intro h <;> linarith)
  have hne : 5 * |Y| ≠ 3 * |X| := by
    intro h
    have h5 : (5 : ℤ) ∣ 3 * |X| := ⟨|Y|, h.symm⟩
    have h5' : (5 : ℤ) ∣ |X| := (Int.Prime.dvd_mul' (by norm_num) h5).resolve_left (by norm_num)
    rw [dvd_abs] at h5'
    exact hc (by simpa [X] using (Int.dvd_add_right ⟨2 * n.1, by ring⟩).1 h5')
  by_cases hcone : 5 * |Y| < 3 * |X|
  · have hc' : 5 * |(Y : ℝ)| < 3 * |(X : ℝ)| := by
      rw [← Int.cast_abs, ← Int.cast_abs]; exact_mod_cast hcone
    have hpos : 0 < n60f_Q 1 r := by
      rw [hQ]
      have hy := abs_nonneg (Y : ℝ)
      have hs := mul_self_lt_mul_self (by positivity) hc'
      have e1 : ((X : ℝ)) ^ 2 = |(X : ℝ)| ^ 2 := (sq_abs _).symm
      have e2 : ((Y : ℝ)) ^ 2 = |(Y : ℝ)| ^ 2 := (sq_abs _).symm
      push_cast
      rw [e1, e2]
      nlinarith
    have hP : n60f_rhoP 1 r = 0 := by
      by_contra hP; exact absurd (n60f_Q_nonpos_of_rhoP r hP) (not_le.2 hpos)
    rw [ite_eq_left hpos, ite_eq_left hcone, hA, hP, add_zero, hQ]
    unfold V209.half3
    rw [ite_eq_left hc']
    push_cast; ring
  · rw [ite_eq_right hcone]
    split_ifs with hpos
    · have hP : n60f_rhoP 1 r = 0 := by
        by_contra hP; exact absurd (n60f_Q_nonpos_of_rhoP r hP) (not_le.2 hpos)
      have hA0 : n60f_rhoA 1 r = 0 := by
        rw [hA]
        unfold V209.half3
        have h1' : ¬ 5 * |(Y : ℝ)| < 3 * |(X : ℝ)| := by
          rw [← Int.cast_abs, ← Int.cast_abs]; exact_mod_cast hcone
        have h2' : ¬ 5 * |(Y : ℝ)| = 3 * |(X : ℝ)| := by
          rw [← Int.cast_abs, ← Int.cast_abs]; exact_mod_cast hne
        rw [ite_eq_right h1', ite_eq_right h2']
      rw [hA0, hP]; simp
    · simp

lemma n64_cexp_zpow (z : ℂ) (e : ℤ) (c : ℝ) :
    cexp (2 * π * I * z * ((c + e : ℝ) : ℂ)) = cexp (2 * π * I * z * c) * cexp (2 * π * I * z) ^ e
    := by
  rw [← Complex.exp_int_mul, ← Complex.exp_add]; congr 1; push_cast; ring

/-- **Lemma P74 (iii)** (v95): `Σ_{Q(r)>0} w(r)(−1)^{n+ν}q^{Q(r)} = q^{11/60}·𝒢(−1; q)` for
`j = 1` and `q^{59/60}·𝒢(−q; q)` for `j = 3`.

Scope: `q = e(z)` with `Im z > 0` and `q^s = e(sz)`, `𝒢(z; q) = Σ zⁿq^{n(n+1)/2}(q; q)ₙ`
(`n64_G`); the classes `a₁ = (3/10, 1/6)`, `a₃ = (−1/10, 1/6)` and the weights `ρ_A + ρ_A^⊥` of
`MockTheta.N60FLemmaP74`. The literature step (Proposition 3.2 of Bringmann–Lovejoy–Rolen at
`k = ℓ = 1`, Bailey's lemma) is v244 Lemma P329 (b) (`t4_P329_b_complex`), so nothing is assumed.
[formalises: v95 Lemma P74 (iii)] -/
theorem n64_lemmaP74_iii {z : ℂ} (hz : 0 < z.im) :
    n64_Nplus74 n60f_a1 z = cexp (2 * π * I * z * (11 / 60)) * n64_G (-1) (cexp (2 * π * I * z)) ∧
    n64_Nplus74 n60f_a3 z =
      cexp (2 * π * I * z * (59 / 60)) * n64_G (-cexp (2 * π * I * z)) (cexp (2 * π * I * z)) := by
  set q := cexp (2 * π * I * z)
  have hq : ‖q‖ < 1 := by
    rw [Complex.norm_exp]
    have : (2 * π * I * z).re = -(2 * π * z.im) := by simp [Complex.mul_re]
    rw [this, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  obtain ⟨-, -, ⟨h3, -⟩, ⟨h1, -⟩, -⟩ := t4_P329_b_complex hq
  have ha1 : n60f_a1 = (((3 : ℤ) : ℝ) / 10, 1 / 6) := by rw [n60f_a1_eq]; norm_num
  have ha3 : n60f_a3 = (((-1 : ℤ) : ℝ) / 10, 1 / 6) := by rw [n60f_a3_eq]; norm_num
  constructor
  · rw [n64_G_neg_one, ← h1.tsum_eq, n64_Nplus74, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [n64_pos_term _ 3 ha1 (by decide) n z, t4_cg]
    split_ifs with hc
    · rw [show (((3 * (10 * n.1 + 3) ^ 2 - 5 * (6 * n.2 + 1) ^ 2 : ℤ) : ℝ) / 120) =
          11 / 60 + (t4_e 3 n.1 n.2 : ℝ) by
        have := t4_two_e 3 n.1 n.2 (by decide)
        have h' : (2 * (t4_e 3 n.1 n.2 : ℝ)) = 5 * n.1 ^ 2 + 3 * n.1 - n.2 * (3 * n.2 + 1) := by
          exact_mod_cast this
        push_cast; linarith]
      rw [n64_cexp_zpow, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      push_cast; ring
    · simp
  · have hF3 := n64_G_neg_q q
    have hq0 : q ≠ 0 := Complex.exp_ne_zero _
    have hG : n64_G (-q) q = q⁻¹ * -t4_cF3 q := by
      rw [← hF3, ← mul_assoc, inv_mul_cancel₀ hq0, one_mul]
    rw [hG, ← h3.tsum_eq, n64_Nplus74, ← tsum_mul_left, ← tsum_mul_left]
    rw [← (Equiv.prodCongr (Equiv.neg ℤ) (Equiv.refl ℤ)).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp only [Equiv.prodCongr_apply, Equiv.neg_apply, Equiv.refl_apply, Prod.map]
    rw [n64_pos_term _ (-1) ha3 (by decide) _ z, t4_cg]
    simp only
    have hab : |10 * -n.1 + -1| = |10 * n.1 + 1| := by
      rw [show 10 * -n.1 + -1 = -(10 * n.1 + 1) by ring, abs_neg]
    rw [hab]
    split_ifs with hc
    · rw [show (((3 * (10 * -n.1 + -1) ^ 2 - 5 * (6 * n.2 + 1) ^ 2 : ℤ) : ℝ) / 120) =
          -(1 / 60) + (t4_e 1 n.1 n.2 : ℝ) by
        have := t4_two_e 1 n.1 n.2 (by decide)
        have h' : (2 * (t4_e 1 n.1 n.2 : ℝ)) = 5 * n.1 ^ 2 + 1 * n.1 - n.2 * (3 * n.2 + 1) := by
          exact_mod_cast this
        push_cast; linarith]
      rw [n64_cexp_zpow, show (-n.1 + n.2) = (n.1 + n.2) - 2 * n.1 by ring,
        zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      have e : cexp (2 * π * I * z * (59 / 60 : ℂ)) * q⁻¹ = cexp (2 * π * I * z * (-(1 / 60) : ℝ))
          := by
        rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [show ((-1 : ℂ) ^ (2 : ℤ)) = 1 by norm_num, one_zpow, div_one]
      linear_combination -((-1 : ℂ) ^ n.1 * (-1) ^ n.2 * q ^ t4_e 1 n.1 n.2) * e
    · simp

/-- **Lemma P74** (v95), parts (i)–(iv), and (v) without the eigenvalue equation.

Scope: as in `N60.n60_lemmaP74` and `n64_lemmaP74_iii`; not formalised: that `u_j` is an
eigenfunction of `Δ` with eigenvalue `¼` (in (v)).
[formalises: v95 Lemma P74 (i, ii, iii, iv and v without the eigenvalue equation)] -/
theorem n64_lemmaP74 :
    type_of% n60_lemmaP74 ∧ ∀ z : ℂ, type_of% (n64_lemmaP74_iii (z := z)) :=
  ⟨n60_lemmaP74, fun _ ↦ n64_lemmaP74_iii⟩

end MockTheta.N64
