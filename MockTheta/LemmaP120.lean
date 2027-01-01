module

public import MockTheta.Theorem143
import Mathlib.Tactic

/-!
# Lemma P120 of v146: the finitized characters as path sums (Andrews, Baxter and Forrester)

`XX q k L r ρ` is `X_L(r, ρ)` of v143 at the base `q` (the character of `M(k, k+1)`); at `q = Q`
it is `Xq`, at `q = 1/Q` it is `Xt` (both by definition). Of Lemma P116 of v143, (b) is
`XX_succ`, (c) is `XX_zero_L`, and `X_L(0, ρ) = 0` of (a) is `XX_zero_r` (the rest in
`LemmaP116.lean`). Lemma P120 is
`lemmaP120_paths`: the sum of `t^{S(g)}` over the paths `g` of `L` steps in `[1, k]` from `ρ`
to `r`, `S(g)` the sum of the straight vertices `u ∈ [1, L]` with the tail `g_{L+1} = U`, is
`t^{(r−ρ)(r−ρ+1)/2}·X_L(r, ρ)` at `q = t²`.
-/

@[expose] public section

open Finset MockTheta.RS

namespace MockTheta.Paths

variable {F : Type*} [Field F]

/-! ## Gaussian binomials `[L; (L+T)/2]` -/

lemma gbq_nat (q : F) (κ : ℕ) (T : ℤ) (n : ℕ) (h : (κ : ℤ) + T = 2 * n) :
    gbq q κ T = qChoose q κ n := by
  rw [gbq]
  split_ifs with hc
  · congr 1; omega
  · rw [qChoose_eq_zero_of_lt]
    by_contra hn
    exact hc ⟨by omega, by rw [abs_le]; constructor <;> omega⟩

lemma gbq_neg_lt (q : F) (κ : ℕ) (T : ℤ) (h : (κ : ℤ) + T < 0) : gbq q κ T = 0 := by
  rw [gbq, ite_eq_right_iff]
  intro hc; have := hc.2; rw [abs_le] at this; omega

lemma gbq_odd (q : F) (κ : ℕ) (T : ℤ) (h : ((κ : ℤ) + T) % 2 = 1) : gbq q κ T = 0 := by
  rw [gbq, ite_eq_right_iff]
  intro hc; omega

lemma gbq_neg (q : F) (κ : ℕ) (T : ℤ) : gbq q κ (-T) = gbq q κ T := by
  by_cases hc : ((κ : ℤ) + T) % 2 = 0 ∧ |T| ≤ κ
  · have hT := hc.2; rw [abs_le] at hT
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (κ : ℤ) + T = 2 * n := ⟨(((κ : ℤ) + T) / 2).toNat, by omega⟩
    have hnk : n ≤ κ := by omega
    rw [gbq_nat q κ T n hn, gbq_nat q κ (-T) (κ - n) (by push_cast [hnk]; omega),
      qChoose_symm hnk]
  · have hc' : ¬(((κ : ℤ) + -T) % 2 = 0 ∧ |-T| ≤ κ) := fun h ↦ hc ⟨by omega, by simpa using h.2⟩
    simp only [gbq, hc, hc', ↓reduceIte]

lemma sq_zpow (t : F) (e : ℤ) : (t ^ 2) ^ e = t ^ (2 * e) := by
  rw [← zpow_natCast, ← zpow_mul]; norm_num

/-- The q-Pascal rule for `[L; (L+T)/2]` at `q = t²`. -/
lemma gbq_pascal (t : F) (L : ℕ) (T : ℤ) :
    gbq (t ^ 2) (L + 1) T =
      gbq (t ^ 2) L (T - 1) + t ^ ((L : ℤ) + 1 + T) * gbq (t ^ 2) L (T + 1) := by
  rcases Int.emod_two_eq_zero_or_one ((L : ℤ) + 1 + T) with h | h
  · obtain ⟨m, hm⟩ : ∃ m : ℤ, (L : ℤ) + 1 + T = 2 * m := ⟨((L : ℤ) + 1 + T) / 2, by omega⟩
    rcases lt_or_ge m 0 with hm0 | hm0
    · rw [gbq_neg_lt _ _ _ (by push_cast; omega), gbq_neg_lt _ _ _ (by omega),
        gbq_neg_lt _ _ _ (by omega)]; ring
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n := ⟨m.toNat, by omega⟩
    rcases n with _ | n
    · rw [gbq_nat _ _ _ 0 (by push_cast; omega), gbq_neg_lt _ _ _ (by omega),
        gbq_nat _ _ _ 0 (by omega), hm]
      simp [qChoose_zero]
    · rw [gbq_nat _ _ _ (n + 1) (by push_cast; omega), gbq_nat _ _ _ n (by omega),
        gbq_nat _ _ _ (n + 1) (by push_cast; omega), hm,
        show (2 : ℤ) * ((n + 1 : ℕ) : ℤ) = ((2 * (n + 1) : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, pow_mul, qChoose_succ_succ]
  · rw [gbq_odd _ _ _ (by push_cast; omega), gbq_odd _ _ _ (by omega), gbq_odd _ _ _ (by omega)]
    ring

lemma gbq_zero (q : F) (T : ℤ) : gbq q 0 T = if T = 0 then 1 else 0 := by
  rw [gbq]
  split_ifs with h1 h2 h2
  · subst h2; simp
  · exfalso; rw [abs_le] at h1; omega
  · exfalso; exact h1 ⟨by omega, by simp [h2]⟩
  · rfl

/-! ## The finitized characters -/

/-- The first term of `X_L(r, ρ)`. -/
noncomputable def xxA (q : F) (k L : ℕ) (r ρ j : ℤ) : F :=
  q ^ (j * (k * (k + 1) * j + (k + 1) * r - k * ρ)) * gbq q L (ρ - r - 2 * (k + 1) * j)

/-- The second term of `X_L(r, ρ)`. -/
noncomputable def xxB (q : F) (k L : ℕ) (r ρ j : ℤ) : F :=
  q ^ ((k * j + r) * ((k + 1) * j + ρ)) * gbq q L (-ρ - r - 2 * (k + 1) * j)

/-- `X_L(r, ρ) = Σ_j (q^{j(k(k+1)j+(k+1)r−kρ)}[L; (L+ρ−r)/2 − (k+1)j]
− q^{(kj+r)((k+1)j+ρ)}[L; (L−ρ−r)/2 − (k+1)j])` (v143), at the base `q`; the sum is written over
`|j| ≤ L + |r| + |ρ|` (the other terms vanish). -/
noncomputable def XX (q : F) (k L : ℕ) (r ρ : ℤ) : F :=
  ∑ j ∈ win (L + r.natAbs + ρ.natAbs), (xxA q k L r ρ j - xxB q k L r ρ j)

lemma xx_far (q : F) (k L : ℕ) (r ρ j : ℤ) (h : ((L + r.natAbs + ρ.natAbs : ℕ) : ℤ) < |j|) :
    xxA q k L r ρ j = 0 ∧ xxB q k L r ρ j = 0 := by
  constructor
  · rw [xxA, gbq_out _ _ _ (far_t k L r ρ j h ρ (Or.inl rfl)), mul_zero]
  · rw [xxB, gbq_out _ _ _ (far_t k L r ρ j h (-ρ) (Or.inr rfl)), mul_zero]

lemma XX_win (q : F) (k L : ℕ) (r ρ : ℤ) (B : ℕ) (hB : L + r.natAbs + ρ.natAbs ≤ B) :
    XX q k L r ρ = ∑ j ∈ win B, (xxA q k L r ρ j - xxB q k L r ρ j) := by
  rw [XX]
  refine sum_subset (Icc_subset_Icc (by omega) (by omega)) fun j _ hj ↦ ?_
  obtain ⟨h1, h2⟩ := xx_far q k L r ρ j (win_far hj)
  rw [h1, h2, sub_zero]

lemma sum_win_neg (f : ℤ → F) (B : ℕ) : ∑ j ∈ win B, f (-j) = ∑ j ∈ win B, f j :=
  sum_nbij' (fun j ↦ -j) (fun j ↦ -j) (fun j hj ↦ by simp only [win, mem_Icc] at hj ⊢; omega)
    (fun j hj ↦ by simp only [win, mem_Icc] at hj ⊢; omega) (fun j _ ↦ by simp)
    (fun j _ ↦ by simp) (fun j _ ↦ rfl)

lemma sum_win_negsub (f : ℤ → F) (B : ℕ) (h1 : f B = 0) (h2 : f (-B - 1) = 0) :
    ∑ j ∈ win B, f (-j - 1) = ∑ j ∈ win B, f j := by
  have e1 : ∑ j ∈ win B, f (-j - 1) = ∑ j ∈ Icc (-(B : ℤ) - 1) (B - 1), f j :=
    sum_nbij' (fun j ↦ -j - 1) (fun j ↦ -j - 1)
      (fun j hj ↦ by simp only [win, mem_Icc] at hj ⊢; omega)
      (fun j hj ↦ by simp only [win, mem_Icc] at hj ⊢; omega) (fun j _ ↦ by ring)
      (fun j _ ↦ by ring) (fun j _ ↦ rfl)
  have e2 : ∑ j ∈ Icc (-(B : ℤ) - 1) (B - 1), f j = ∑ j ∈ Icc (-(B : ℤ) - 1) B, f j :=
    sum_subset (Icc_subset_Icc le_rfl (by omega)) fun j hj hj' ↦ by
      simp only [mem_Icc] at hj hj'
      rw [show j = B by omega, h1]
  have e3 : ∑ j ∈ win B, f j = ∑ j ∈ Icc (-(B : ℤ) - 1) B, f j :=
    sum_subset (Icc_subset_Icc (by omega) le_rfl) fun j hj hj' ↦ by
      simp only [win, mem_Icc] at hj hj'
      rw [show j = -B - 1 by omega, h2]
  rw [e1, e2, e3]

lemma xxA_succ (t : F) (ht : t ≠ 0) (k L : ℕ) (r ρ j : ℤ) :
    xxA (t ^ 2) k (L + 1) r ρ j = xxA (t ^ 2) k L (k - r) (k + 1 - ρ) (-j) +
      t ^ ((L : ℤ) + 1 - r + ρ) * xxA (t ^ 2) k L (r - 1) ρ j := by
  simp only [xxA]
  have h1 : gbq (t ^ 2) L ((k : ℤ) + 1 - ρ - (k - r) - 2 * (k + 1) * -j) =
      gbq (t ^ 2) L (ρ - r - 2 * (k + 1) * j - 1) := by
    rw [← gbq_neg]; congr 1; ring
  have h2 : gbq (t ^ 2) L (ρ - (r - 1) - 2 * (k + 1) * j) =
      gbq (t ^ 2) L (ρ - r - 2 * (k + 1) * j + 1) := by congr 1; ring
  have h3 : -j * (k * (k + 1) * -j + (k + 1) * ((k : ℤ) - r) - k * (k + 1 - ρ)) =
      j * (k * (k + 1) * j + (k + 1) * r - k * ρ) := by ring
  rw [h1, h2, h3, gbq_pascal t L]
  have key : t ^ ((L : ℤ) + 1 - r + ρ) * (t ^ 2) ^ (j * (k * (k + 1) * j + (k + 1) * (r - 1) -
      k * ρ)) = (t ^ 2) ^ (j * (k * (k + 1) * j + (k + 1) * r - k * ρ)) *
      t ^ ((L : ℤ) + 1 + (ρ - r - 2 * (k + 1) * j)) := by
    rw [sq_zpow, sq_zpow, ← zpow_add₀ ht, ← zpow_add₀ ht]; congr 1; ring
  linear_combination (-gbq (t ^ 2) L (ρ - r - 2 * (k + 1) * j + 1)) * key

lemma xxB_succ (t : F) (ht : t ≠ 0) (k L : ℕ) (r ρ j : ℤ) :
    xxB (t ^ 2) k (L + 1) r ρ j = xxB (t ^ 2) k L (k - r) (k + 1 - ρ) (-j - 1) +
      t ^ ((L : ℤ) + 1 - r + ρ) * xxB (t ^ 2) k L (r - 1) ρ j := by
  simp only [xxB]
  have h1 : gbq (t ^ 2) L (-((k : ℤ) + 1 - ρ) - (k - r) - 2 * (k + 1) * (-j - 1)) =
      gbq (t ^ 2) L (-ρ - r - 2 * (k + 1) * j - 1) := by
    rw [← gbq_neg]; congr 1; ring
  have h2 : gbq (t ^ 2) L (-ρ - (r - 1) - 2 * (k + 1) * j) =
      gbq (t ^ 2) L (-ρ - r - 2 * (k + 1) * j + 1) := by congr 1; ring
  have h3 : (k * (-j - 1) + ((k : ℤ) - r)) * ((k + 1) * (-j - 1) + (k + 1 - ρ)) =
      (k * j + r) * ((k + 1) * j + ρ) := by ring
  rw [h1, h2, h3, gbq_pascal t L]
  have key : t ^ ((L : ℤ) + 1 - r + ρ) * (t ^ 2) ^ ((k * j + (r - 1)) * ((k + 1) * j + ρ)) =
      (t ^ 2) ^ ((k * j + r) * ((k + 1) * j + ρ)) *
      t ^ ((L : ℤ) + 1 + (-ρ - r - 2 * (k + 1) * j)) := by
    rw [sq_zpow, sq_zpow, ← zpow_add₀ ht, ← zpow_add₀ ht]; congr 1; ring
  linear_combination (-gbq (t ^ 2) L (-ρ - r - 2 * (k + 1) * j + 1)) * key

/-- **Lemma P116 (b)** of v143:
`X_L(r, ρ) = X_{L−1}(k − r, k + 1 − ρ) + Q^{(L−r+ρ)/2}X_{L−1}(r − 1, ρ)` (here at `L + 1`).

Scope: over any field, `Q = t²` with `t ≠ 0`; all integers `r, ρ`, every `L` (also of the other
parity). `X_L(r, ρ)` is `XX` (the sum of v143 over `|j| ≤ L + |r| + |ρ|`). Of (a) only
`X_L(0, ρ) = 0` is formalised (`XX_zero_r`).

[formalises: v143 Lemma P116 (b)] -/
theorem XX_succ (t : F) (ht : t ≠ 0) (k L : ℕ) (r ρ : ℤ) :
    XX (t ^ 2) k (L + 1) r ρ = XX (t ^ 2) k L (k - r) (k + 1 - ρ) +
      t ^ ((L : ℤ) + 1 - r + ρ) * XX (t ^ 2) k L (r - 1) ρ := by
  set B := L + 1 + r.natAbs + ρ.natAbs + 2 * k + 4 with hB
  rw [XX_win _ _ _ _ _ B (by omega), XX_win _ _ _ _ _ B (by omega),
    XX_win _ _ _ _ _ B (by omega), mul_sum, ← sum_add_distrib]
  have hA : ∑ j ∈ win B, xxA (t ^ 2) k L (k - r) (k + 1 - ρ) (-j) =
      ∑ j ∈ win B, xxA (t ^ 2) k L (k - r) (k + 1 - ρ) j :=
    sum_win_neg (fun j ↦ xxA (t ^ 2) k L (k - r) (k + 1 - ρ) j) B
  have hBB : ∑ j ∈ win B, xxB (t ^ 2) k L (k - r) (k + 1 - ρ) (-j - 1) =
      ∑ j ∈ win B, xxB (t ^ 2) k L (k - r) (k + 1 - ρ) j := by
    have hfar : ∀ j : ℤ, (B : ℤ) ≤ |j| → xxB (t ^ 2) k L (k - r) (k + 1 - ρ) j = 0 := by
      intro j hj
      refine (xx_far _ k L _ _ j (lt_of_lt_of_le ?_ hj)).2
      have h1 : |(k : ℤ) - r| ≤ k + |r| :=
        (abs_sub _ _).trans (by rw [abs_of_nonneg (Nat.cast_nonneg k)])
      have h2 : |(k : ℤ) + 1 - ρ| ≤ k + 1 + |ρ| :=
        (abs_sub _ _).trans (by rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ k + 1)])
      rw [hB]; push_cast; omega
    exact sum_win_negsub (fun j ↦ xxB (t ^ 2) k L (k - r) (k + 1 - ρ) j) B
      (hfar _ (by simp)) (hfar _ (by rw [abs_of_neg (by omega)]; omega))
  have e : ∀ j ∈ win B, xxA (t ^ 2) k (L + 1) r ρ j - xxB (t ^ 2) k (L + 1) r ρ j =
      (xxA (t ^ 2) k L (k - r) (k + 1 - ρ) (-j) - xxB (t ^ 2) k L (k - r) (k + 1 - ρ) (-j - 1)) +
      t ^ ((L : ℤ) + 1 - r + ρ) * (xxA (t ^ 2) k L (r - 1) ρ j - xxB (t ^ 2) k L (r - 1) ρ j) :=
    fun j _ ↦ by rw [xxA_succ t ht, xxB_succ t ht]; ring
  rw [sum_congr rfl e, sum_add_distrib, sum_sub_distrib, hA, hBB, ← sum_sub_distrib,
    ← sum_add_distrib]

/-- `X_L(0, ρ) = 0`, part of Lemma P116 (a) of v143. -/
theorem XX_zero_r (q : F) (k L : ℕ) (ρ : ℤ) : XX q k L 0 ρ = 0 := by
  rw [XX, sum_sub_distrib, sub_eq_zero, ← sum_win_neg (fun j ↦ xxB q k L 0 ρ j)]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [xxA, xxB]
  rw [← gbq_neg]
  congr 1
  · congr 1; ring
  · congr 1; ring

/-- **Lemma P116 (c)** of v143: `X₀(r, ρ) = δ_{r,ρ}` for `1 ≤ r, ρ ≤ k`.

Scope: over any field, for any base `q`; `X_L(r, ρ)` is `XX`.

[formalises: v143 Lemma P116 (c)] -/
theorem XX_zero_L (q : F) (k : ℕ) (r ρ : ℤ) (hr : 1 ≤ r ∧ r ≤ k) (hρ : 1 ≤ ρ ∧ ρ ≤ k) :
    XX q k 0 r ρ = if r = ρ then 1 else 0 := by
  rw [XX, sum_eq_single (0 : ℤ)]
  · simp only [xxA, xxB, gbq_zero]
    by_cases h : r = ρ
    · subst h; simp only [mul_zero, zero_mul, sub_zero, zpow_zero, sub_self, ↓reduceIte]
      rw [ite_eq_right (by omega)]; ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h]; ring
  · intro j _ hj
    simp only [xxA, xxB, gbq_zero]
    have hk : (0 : ℤ) ≤ k := by positivity
    rw [ite_eq_right, ite_eq_right]
    · ring
    · intro h
      rcases lt_or_gt_of_ne hj with hj | hj
      · nlinarith
      · nlinarith
    · intro h
      rcases lt_or_gt_of_ne hj with hj | hj
      · nlinarith
      · nlinarith
  · intro h; exact absurd (by simp only [win, mem_Icc]; omega) h

/-! ## Paths with the straight-vertex weight -/

/-- `S(g)` with the tail `g_{L+1} = τ`: the sum of the positions (the first `v`) of the vertices
`u` with `g_u = g_{u+1}`. -/
def sWt (τ : Bool) : ℕ → List Bool → ℕ
  | _, [] => 0
  | v, [x] => if x = τ then v else 0
  | v, x :: y :: g => (if x = y then v else 0) + sWt τ (v + 1) (y :: g)

lemma sWt_append (τ x : Bool) (g : List Bool) : ∀ v : ℕ,
    sWt τ v (g ++ [x]) = sWt x v g + (if x = τ then v + g.length else 0) := by
  induction g with
  | nil => intro v; simp [sWt]
  | cons y g ih =>
    intro v
    cases g with
    | nil => simp only [List.cons_append, List.nil_append, sWt, List.length_cons,
        List.length_nil]
    | cons z g =>
      simp only [List.cons_append, sWt] at ih ⊢
      rw [ih (v + 1)]
      simp only [List.length_cons]
      split_ifs <;> ring

lemma sWt_map_not (τ : Bool) (g : List Bool) : ∀ v : ℕ,
    sWt τ v (g.map not) = sWt (!τ) v g := by
  induction g with
  | nil => intro v; rfl
  | cons x g ih =>
    intro v
    cases g with
    | nil => simp [sWt]
    | cons y g =>
      simp only [List.map_cons, sWt] at ih ⊢
      rw [ih (v + 1)]
      simp

lemma okW_map_not (w : ℤ) (g : List Bool) : ∀ a : ℤ,
    okW w a (g.map not) ↔ okW w (w + 1 - a) g := by
  induction g with
  | nil => intro a; simp only [List.map_nil, okW]; constructor <;> intro h <;> omega
  | cons x g ih =>
    intro a
    simp only [List.map_cons, okW, ih]
    rw [show w + 1 - (a + stp (!x)) = w + 1 - a + stp x by cases x <;> simp [stp] <;> ring]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

lemma hEnd_map_not (w : ℤ) (g : List Bool) : ∀ a : ℤ,
    hEnd a (g.map not) = w + 1 - hEnd (w + 1 - a) g := by
  induction g with
  | nil => intro a; simp [hEnd]
  | cons x g ih =>
    intro a
    simp only [List.map_cons, hEnd, ih]
    congr 2
    cases x <;> simp [stp] <;> ring

lemma okW_end {w : ℤ} (g : List Bool) : ∀ a : ℤ, okW w a g → 1 ≤ hEnd a g ∧ hEnd a g ≤ w := by
  induction g with
  | nil => intro a h; exact h
  | cons x g ih => intro a h; exact ih _ h.2

lemma wsum_map_not (n : ℕ) (f : List Bool → F) : wsum n f = wsum n (fun g ↦ f (g.map not)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [wsum]
    rw [ih (fun g ↦ f (true :: g)), ih (fun g ↦ f (false :: g)), add_comm]
    simp

/-- `Y_L(r, ρ)`: the sum of `t^{S(g)}` over the paths `g` of `L` steps in `[1, w]` from `ρ` to
`r`, the tail `U`. -/
noncomputable def Ypath (t : F) (w : ℤ) (L : ℕ) (r ρ : ℤ) : F :=
  wsum L (fun g ↦ if isP w ρ r g then t ^ sWt true 1 g else 0)

lemma Ypath_zero_r (t : F) (w : ℤ) (L : ℕ) (ρ : ℤ) : Ypath t w L 0 ρ = 0 := by
  rw [Ypath, wsum_congr _ (f' := fun _ ↦ 0) fun g _ ↦ ?_, wsum_zero]
  rw [ite_eq_right_iff]
  intro h; have := okW_end g ρ h.1; rw [h.2] at this; omega

lemma Ypath_zero_L (t : F) (w r ρ : ℤ) :
    Ypath t w 0 r ρ = if r = ρ ∧ 1 ≤ ρ ∧ ρ ≤ w then 1 else 0 := by
  simp only [Ypath, wsum, isP, okW, hEnd, sWt, pow_zero]
  by_cases h : r = ρ
  · subst h; simp
  · simp [h, Ne.symm h]

/-- The recursion of Lemma P120:
`Y_L(r, ρ) = Y_{L−1}(k − r, k + 1 − ρ) + Q^{L/2}·Y_{L−1}(r − 1, ρ)`. -/
lemma Ypath_succ (t : F) (w : ℤ) (L : ℕ) (r ρ : ℤ) (hr : 1 ≤ r ∧ r ≤ w) :
    Ypath t w (L + 1) r ρ =
      Ypath t w L (w - r) (w + 1 - ρ) + t ^ (L + 1) * Ypath t w L (r - 1) ρ := by
  rw [Ypath, wsum_succ_right, wsum_add, add_comm]
  congr 1
  · rw [wsum_map_not]
    refine wsum_congr L fun g _ ↦ ?_
    have hiff : isP w ρ r (g.map not ++ [false]) ↔ isP w (w + 1 - ρ) (w - r) g := by
      simp only [isP, okW_append, hEnd_append, okW, hEnd, stp, Bool.false_eq_true, ↓reduceIte,
        okW_map_not, hEnd_map_not w g]
      constructor
      · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, by omega⟩
      · rintro ⟨h1, h3⟩
        have := okW_end g _ h1
        exact ⟨⟨h1, ⟨by omega, by omega⟩, by omega, by omega⟩, by omega⟩
    simp only [hiff, sWt_append, sWt_map_not, Bool.false_eq_true, ↓reduceIte, add_zero,
      Bool.not_false]
  · rw [Ypath, ← wsum_mul_left]
    refine wsum_congr L fun g hg ↦ ?_
    have hiff : isP w ρ r (g ++ [true]) ↔ isP w ρ (r - 1) g := by
      simp only [isP, okW_append, hEnd_append, okW, hEnd, stp, ↓reduceIte]
      constructor
      · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, by omega⟩
      · rintro ⟨h1, h3⟩
        have := okW_end g _ h1
        exact ⟨⟨h1, ⟨by omega, by omega⟩, by omega, by omega⟩, by omega⟩
    simp only [hiff, sWt_append, hg, ↓reduceIte, mul_ite, mul_zero]
    split_ifs
    · rw [pow_add]; ring
    · rfl

/-- **Lemma P120** (v146): `Y_L(r, ρ) = Q^{(r−ρ)(r−ρ+1)/4}·X_L(r, ρ)`, the sum over the paths of
`L` steps in `[1, k]` from `ρ` to `r` with the tail `U` and the straight vertices as weight.

Scope: over any field, `Q = t²` with `t ≠ 0`; `0 ≤ r ≤ k`, `1 ≤ ρ ≤ k` and every `L` (for
`L ≢ r − ρ mod 2` and for `r = 0` both sides are `0`). `S(g)` is `sWt true 1 g`, `Y` is `Ypath`,
`X_L(r, ρ)` is `XX` (the sum of v143 over `|j| ≤ L + |r| + |ρ|`). The forms (F), (B), (B′) are
`tW_rev`, `formB`, `formB'` in `Theorem143b.lean`.

[formalises: v146 Lemma P120] -/
theorem lemmaP120_paths (t : F) (ht : t ≠ 0) (k : ℕ) (L : ℕ) : ∀ (r ρ : ℤ), 0 ≤ r → r ≤ k →
    1 ≤ ρ → ρ ≤ k → Ypath t k L r ρ = t ^ ((r - ρ) * (r - ρ + 1) / 2) * XX (t ^ 2) k L r ρ := by
  induction L with
  | zero =>
    intro r ρ hr0 hrk hρ1 hρk
    rcases eq_or_lt_of_le hr0 with rfl | hr
    · rw [Ypath_zero_r, XX_zero_r, mul_zero]
    · rw [Ypath_zero_L, XX_zero_L _ _ _ _ ⟨by omega, hrk⟩ ⟨hρ1, hρk⟩]
      by_cases h : r = ρ
      · subst h; simp [hρ1, hρk]
      · simp [h]
  | succ L ih =>
    intro r ρ hr0 hrk hρ1 hρk
    rcases eq_or_lt_of_le hr0 with rfl | hr
    · rw [Ypath_zero_r, XX_zero_r, mul_zero]
    · rw [Ypath_succ t k L r ρ ⟨by omega, hrk⟩, XX_succ t ht,
        ih (k - r) (k + 1 - ρ) (by omega) (by omega) (by omega) (by omega),
        ih (r - 1) ρ (by omega) (by omega) hρ1 hρk]
      have e1 : ((k : ℤ) - r - (k + 1 - ρ)) * ((k : ℤ) - r - (k + 1 - ρ) + 1) / 2 =
          (r - ρ) * (r - ρ + 1) / 2 := by congr 1; ring
      have e2 : (r - 1 - ρ) * (r - 1 - ρ + 1) / 2 + ((L : ℤ) + 1) =
          (r - ρ) * (r - ρ + 1) / 2 + ((L : ℤ) + 1 - r + ρ) := by
        rw [show (r - 1 - ρ) * (r - 1 - ρ + 1) = (r - ρ) * (r - ρ + 1) + (-(r - ρ)) * 2 by ring,
          Int.add_mul_ediv_right _ _ two_ne_zero]
        ring
      have e3 : t ^ (L + 1) * t ^ ((r - 1 - ρ) * (r - 1 - ρ + 1) / 2) =
          t ^ ((r - ρ) * (r - ρ + 1) / 2) * t ^ ((L : ℤ) + 1 - r + ρ) := by
        rw [← zpow_natCast, ← zpow_add₀ ht, ← zpow_add₀ ht, add_comm]; push_cast; rw [e2]
      rw [e1]
      linear_combination XX (t ^ 2) k L (r - 1) ρ * e3

end MockTheta.Paths
