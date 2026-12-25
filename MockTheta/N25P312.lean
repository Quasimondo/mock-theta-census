module

public import MockTheta.N25DBridge
import Mathlib.Tactic

/-!
# v235 Lemma P312 (a): `F₃(1, 1; q)`, `F₁(1, 1; q)` and the fundamental domain of `ℤ[√15]`

For `n ≥ 1`, `−c(F₃(1, 1); n) = A₀(60n − 1) − B₀(60n − 1)`, and for `n ≥ 0`,
`c(F₁(1, 1); n) = A₁(60n + 11) − B₁(60n + 11)` (`n25_lemmaP312_a`), from the cone sums of v244
Lemma P329 (b) (`T4.lemmaP329_b`) and the bijection of the text

  `(X, Y) = (10r + c, 6s + 1) ↦ (x, y) = ((3|X| − 5|Y|)/2, (|X| − |Y|)/2)`

between the points of the cone `3|X| > 5|Y|` with `(5r² + cr − 3s² − s)/2 = n` and
`𝓕(D) = {15y² − x² = D, y > 0, 0 < x < 3y}`, `D = 60n − 1` (`c = 1`), `D = 60n + 11` (`c = 3`).
Here the inverse map is explicit: `n25_dΦ c (x, y) = (r, s)` with `10r + c = ±(5y − x)`,
`6s + 1 = ±(3y − x)`, the signs fixed by the residues mod `10` and mod `6`.

* `n25_d_coeff_N_FD`: the coefficient of `qⁿ` of a cone sum `T4.t4_N c w` with constant weights
  is the sum over `𝓕(D)` of `w(r)(−1)^s` (used again for v244 Theorem 263);
* `n25_d_res30_1`, `n25_d_table1` (and `…3`): the residues of `x` mod `30` on `𝓕(D)`, and the
  residues of `5y − x` mod `10`, `3y − x` mod `6` (which fix the two signs) in terms of them;
* `n25_d_sign1`, `n25_d_sign3`: `(−1)^{r+s}` depends only on `x mod 30`;
* `n25_lemmaP312_c_parity`: `c(ψ₀; n) ≡ R₀(60n − 1)`, `c(ψ₁; n) ≡ R₁(60n + 11) (mod 2)`, the
  first congruences of part (c), from `ψ₀ ≡ −F₃(1, 1)`, `ψ₁ ≡ F₁(1, 1) (mod 2)` term by term.
-/

@[expose] public section

open Finset PowerSeries
open scoped LaurentSeries

namespace MockTheta.N25

open MockTheta.T4 MockTheta.T2

/-! ## Residues -/

lemma n25_d_sq_emod (x m : ℤ) : x ^ 2 % m = (x % m) ^ 2 % m := by
  rw [pow_two, Int.mul_emod, ← pow_two]

/-- `c = 1` with `D = 60n − 1`, or `c = 3` with `D = 60n + 11`. -/
abbrev n25_dcd (c dc : ℤ) : Prop := (c = 1 ∧ dc = -1) ∨ (c = 3 ∧ dc = 11)

/-- On `15y² − x² = 60n − 1` resp. `60n + 11`: `x ≢ y (mod 2)`, `3 ∤ x`, and `x ≡ ±1 (mod 5)`
resp. `x ≡ ±2 (mod 5)`. -/
lemma n25_d_res {c dc x y n : ℤ} (hcd : n25_dcd c dc) (h : 15 * y ^ 2 - x ^ 2 = 60 * n + dc) :
    (x + y) % 2 = 1 ∧ x % 3 ≠ 0 ∧ (c = 1 → x % 5 = 1 ∨ x % 5 = 4) ∧
      (c = 3 → x % 5 = 2 ∨ x % 5 = 3) := by
  have x2 := n25_d_sq_emod x 2
  have y2 := n25_d_sq_emod y 2
  have x3 := n25_d_sq_emod x 3
  have x5 := n25_d_sq_emod x 5
  have hx2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy2 : y % 2 = 0 ∨ y % 2 = 1 := by omega
  have hx3 : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hx5 : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hx2 with hx | hx <;>
      rcases hy2 with hy | hy <;> rw [hx] at x2 <;> rw [hy] at y2 <;> omega
  · rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hx3 with hx | hx | hx <;>
      rw [hx] at x3 <;> omega
  · rintro rfl
    have hdc : dc = -1 := by rcases hcd with ⟨-, h⟩ | ⟨h, -⟩ <;> omega
    subst hdc
    rcases hx5 with hx | hx | hx | hx | hx <;> rw [hx] at x5 <;> omega
  · rintro rfl
    have hdc : dc = 11 := by rcases hcd with ⟨h, -⟩ | ⟨-, h⟩ <;> omega
    subst hdc
    rcases hx5 with hx | hx | hx | hx | hx <;> rw [hx] at x5 <;> omega

/-! ## The bijection between the cone and `𝓕(D)` -/

/-- The point `(r, s)` of the cone that belongs to `(x, y) ∈ 𝓕(D)`: `10r + c = ±(5y − x)`,
`6s + 1 = ±(3y − x)`. -/
def n25_dΦ (c : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (if (5 * p.2 - p.1) % 10 = c then (5 * p.2 - p.1 - c) / 10 else (-(5 * p.2 - p.1) - c) / 10,
    if (3 * p.2 - p.1) % 6 = 1 then (3 * p.2 - p.1 - 1) / 6 else (-(3 * p.2 - p.1) - 1) / 6)

/-- `10r + c = ±(5y − x)` and `6s + 1 = ±(3y − x)` for `(r, s) = n25_dΦ c (x, y)`. -/
lemma n25_dΦ_XY {c dc x y n : ℤ} (hcd : n25_dcd c dc)
    (h : 15 * y ^ 2 - x ^ 2 = 60 * n + dc) :
    (10 * (n25_dΦ c (x, y)).1 + c = 5 * y - x ∨ 10 * (n25_dΦ c (x, y)).1 + c = -(5 * y - x)) ∧
    (6 * (n25_dΦ c (x, y)).2 + 1 = 3 * y - x ∨ 6 * (n25_dΦ c (x, y)).2 + 1 = -(3 * y - x)) := by
  obtain ⟨h2, h3, h51, h53⟩ := n25_d_res hcd h
  simp only [n25_dΦ]
  constructor
  · rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := h51 rfl
      split_ifs <;> omega
    · have := h53 rfl
      split_ifs <;> omega
  · clear h h51 h53
    obtain ⟨a, i, hi0, hi1, rfl⟩ : ∃ a i : ℤ, 0 ≤ i ∧ i < 6 ∧ x = 6 * a + i :=
      ⟨x / 6, x % 6, by omega, by omega, by omega⟩
    obtain ⟨b, j, hj0, hj1, rfl⟩ : ∃ b j : ℤ, 0 ≤ j ∧ j < 2 ∧ y = 2 * b + j :=
      ⟨y / 2, y % 2, by omega, by omega, by omega⟩
    interval_cases i <;> interval_cases j <;> omega

/-- A point `(r, s)` with `10r + c = ±(5y − x)`, `6s + 1 = ±(3y − x)` lies in the cone and has
exponent `n`. -/
lemma n25_d_cone_of {c dc x y n r s : ℤ} (hcd : n25_dcd c dc)
    (h : 15 * y ^ 2 - x ^ 2 = 60 * n + dc) (hx : 0 < x) (hxy : x < 3 * y)
    (hX : 10 * r + c = 5 * y - x ∨ 10 * r + c = -(5 * y - x))
    (hY : 6 * s + 1 = 3 * y - x ∨ 6 * s + 1 = -(3 * y - x)) :
    |10 * r + c| = 5 * y - x ∧ |6 * s + 1| = 3 * y - x ∧ t4_cone c r s ∧ t4_e c r s = n := by
  have hc : Odd c := by rcases hcd with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have h2e := t4_two_e c r s hc
  have aX : |10 * r + c| = 5 * y - x := by
    rcases hX with hX | hX <;> rw [hX]
    · exact abs_of_pos (by omega)
    · rw [abs_neg]; exact abs_of_pos (by omega)
  have aY : |6 * s + 1| = 3 * y - x := by
    rcases hY with hY | hY <;> rw [hY]
    · exact abs_of_pos (by omega)
    · rw [abs_neg]; exact abs_of_pos (by omega)
  have sX : (10 * r + c) ^ 2 = (5 * y - x) ^ 2 := by rcases hX with hX | hX <;> rw [hX]; ring
  have sY : (6 * s + 1) ^ 2 = (3 * y - x) ^ 2 := by rcases hY with hY | hY <;> rw [hY]; ring
  refine ⟨aX, aY, ?_, ?_⟩
  · rw [t4_cone, aX, aY]; omega
  · have : 120 * t4_e c r s = 120 * n := by
      rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        linear_combination 60 * h2e + 3 * sX - 5 * sY + 2 * h
    omega

/-- The points of `𝓕(D)` go to points of the cone with exponent `n`. -/
lemma n25_dΦ_spec {c dc x y n : ℤ} (hcd : n25_dcd c dc)
    (h : 15 * y ^ 2 - x ^ 2 = 60 * n + dc) (hx : 0 < x) (hxy : x < 3 * y) :
    |10 * (n25_dΦ c (x, y)).1 + c| = 5 * y - x ∧ |6 * (n25_dΦ c (x, y)).2 + 1| = 3 * y - x ∧
      t4_cone c (n25_dΦ c (x, y)).1 (n25_dΦ c (x, y)).2 ∧
      t4_e c (n25_dΦ c (x, y)).1 (n25_dΦ c (x, y)).2 = n := by
  obtain ⟨hX, hY⟩ := n25_dΦ_XY hcd h
  exact n25_d_cone_of hcd h hx hxy hX hY

/-- Every point of the cone with exponent `n` comes from a point of `𝓕(D)`. -/
lemma n25_dΦ_surj {c dc n r s : ℤ} (hcd : n25_dcd c dc) (hcone : t4_cone c r s)
    (he : t4_e c r s = n) : ∃ x y : ℤ, 15 * y ^ 2 - x ^ 2 = 60 * n + dc ∧ 0 < y ∧ 0 < x ∧
      x < 3 * y ∧ n25_dΦ c (x, y) = (r, s) := by
  have hc : Odd c := by rcases hcd with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have h2e := t4_two_e c r s hc
  rw [he] at h2e
  obtain ⟨X, hXa, hX⟩ : ∃ X : ℤ, |10 * r + c| = X ∧ (X = 10 * r + c ∨ X = -(10 * r + c)) :=
    ⟨_, rfl, by rcases abs_cases (10 * r + c) with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]⟩
  obtain ⟨Y, hYa, hY⟩ : ∃ Y : ℤ, |6 * s + 1| = Y ∧ (Y = 6 * s + 1 ∨ Y = -(6 * s + 1)) :=
    ⟨_, rfl, by rcases abs_cases (6 * s + 1) with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]⟩
  have hY0 : 0 ≤ Y := hYa ▸ abs_nonneg _
  rw [t4_cone, hXa, hYa] at hcone
  have sX : X ^ 2 = (10 * r + c) ^ 2 := by rcases hX with hX | hX <;> rw [hX]; ring
  have sY : Y ^ 2 = (6 * s + 1) ^ 2 := by rcases hY with hY | hY <;> rw [hY]; ring
  have hx2 : 2 * ((3 * X - 5 * Y) / 2) = 3 * X - 5 * Y := by
    rcases hcd with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  have hy2 : 2 * ((X - Y) / 2) = X - Y := by
    rcases hcd with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  refine ⟨(3 * X - 5 * Y) / 2, (X - Y) / 2, ?_, by omega, by omega, by omega, ?_⟩
  · have : 4 * (15 * ((X - Y) / 2) ^ 2 - ((3 * X - 5 * Y) / 2) ^ 2) = 4 * (60 * n + dc) := by
      rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        linear_combination 15 * (2 * ((X - Y) / 2) + (X - Y)) * hy2 -
          (2 * ((3 * X - 5 * Y) / 2) + (3 * X - 5 * Y)) * hx2 + 6 * sX - 10 * sY - 120 * h2e
    omega
  · simp only [n25_dΦ]
    rw [show 5 * ((X - Y) / 2) - (3 * X - 5 * Y) / 2 = X by omega,
      show 3 * ((X - Y) / 2) - (3 * X - 5 * Y) / 2 = Y by omega]
    refine Prod.ext ?_ ?_
    · simp only
      rcases hcd with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> split_ifs <;> omega
    · simp only
      split_ifs <;> omega

/-- The coefficient of `qⁿ` of a cone sum with constant weights, as a sum over `𝓕(D)`,
`D = 60n − 1` (`c = 1`) or `D = 60n + 11` (`c = 3`). -/
lemma n25_d_coeff_N_FD {c dc : ℤ} (hcd : n25_dcd c dc) (w : ℤ → ℚ⸨X⸩) (w₀ : ℤ → ℤ)
    (hw : ∀ r, w r = HahnSeries.C ((w₀ r : ℤ) : ℚ)) (hv : ∀ r, Valued.v (w r) ≤ 1) (n D : ℕ)
    (hD : (D : ℤ) = 60 * n + dc) :
    (t4_N c w).coeff (n : ℤ) = ((∑ p ∈ n25_dFD D,
      w₀ (n25_dΦ c p).1 * (-1) ^ (n25_dΦ c p).2.natAbs : ℤ) : ℚ) := by
  have hc : c = 1 ∨ c = 3 := by rcases hcd with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have h := n25_d_hasSum_coeff_N c hc w w₀ hw hv (n : ℤ)
  refine h.unique ?_
  have hinj : Set.InjOn (n25_dΦ c) (n25_dFD D : Set (ℤ × ℤ)) := by
    rintro ⟨x, y⟩ hp ⟨x', y'⟩ hp' heq
    rw [mem_coe, n25_d_mem_FD, hD] at hp hp'
    obtain ⟨a1, a2, -, -⟩ := n25_dΦ_spec hcd hp.1 hp.2.2.1 hp.2.2.2
    obtain ⟨b1, b2, -, -⟩ := n25_dΦ_spec hcd hp'.1 hp'.2.2.1 hp'.2.2.2
    rw [heq] at a1 a2
    rw [a1] at b1
    rw [a2] at b2
    refine Prod.ext ?_ ?_ <;> simp only <;> omega
  push_cast
  convert n25_d_hasSum_finset ((n25_dFD D).image (n25_dΦ c)) ?_ using 1
  · rw [sum_image hinj]
    refine sum_congr rfl fun p hp ↦ ?_
    obtain ⟨x, y⟩ := p
    rw [n25_d_mem_FD, hD] at hp
    obtain ⟨-, -, a3, a4⟩ := n25_dΦ_spec hcd hp.1 hp.2.2.1 hp.2.2.2
    rw [ite_eq_left ⟨a3, a4⟩]
  · rintro ⟨r, s⟩ hrs
    refine ite_eq_right fun hh ↦ hrs ?_
    obtain ⟨x, y, e1, e2, e3, e4, e5⟩ := n25_dΦ_surj hcd hh.1 hh.2
    exact mem_image.2 ⟨(x, y), (n25_d_mem_FD D x y).2 ⟨by rw [hD]; exact e1, e2, e3, e4⟩, e5⟩

/-! ## The sign `(−1)^{r+s}` on `𝓕(D)` -/

/-- `(−1)^k` as an integer, by the residue of `k` mod `2`. -/
lemma n25_d_neg_one_pow_natAbs (k : ℤ) :
    (-1 : ℤ) ^ k.natAbs = if k % 2 = 0 then 1 else -1 := by
  split_ifs with h
  · exact Even.neg_one_pow (Int.natAbs_even.2 (Int.even_iff.2 h))
  · exact Odd.neg_one_pow (Int.natAbs_odd.2 (Int.odd_iff.2 (by omega)))

/-- The residues of `x` mod `30` on `15y² − x² = 60n − 1`. -/
lemma n25_d_res30_1 {x : ℤ} (h3 : x % 3 ≠ 0) (h5 : x % 5 = 1 ∨ x % 5 = 4) :
    x % 30 = 1 ∨ x % 30 = 4 ∨ x % 30 = 11 ∨ x % 30 = 14 ∨
      x % 30 = 16 ∨ x % 30 = 19 ∨ x % 30 = 26 ∨ x % 30 = 29 := by
  rw [← Int.emod_emod_of_dvd x (by norm_num : (3 : ℤ) ∣ 30)] at h3
  rw [← Int.emod_emod_of_dvd x (by norm_num : (5 : ℤ) ∣ 30)] at h5
  have h0 : 0 ≤ x % 30 := Int.emod_nonneg _ (by norm_num)
  have h1 : x % 30 < 30 := Int.emod_lt_of_pos _ (by norm_num)
  generalize x % 30 = i at h0 h1 h3 h5 ⊢
  interval_cases i <;> omega

/-- For `x ≢ y (mod 2)`: the residues of `y` mod `2`, of `5y − x` mod `10` and of `3y − x` mod
`6` in terms of `x` mod `30`. -/
lemma n25_d_table1 {x y : ℤ} (h2 : (x + y) % 2 = 1) :
    (x % 30 = 1 → y % 2 = 0 ∧ (5 * y - x) % 10 = 9 ∧ (3 * y - x) % 6 = 5) ∧
      (x % 30 = 4 → y % 2 = 1 ∧ (5 * y - x) % 10 = 1 ∧ (3 * y - x) % 6 = 5) ∧
      (x % 30 = 11 → y % 2 = 0 ∧ (5 * y - x) % 10 = 9 ∧ (3 * y - x) % 6 = 1) ∧
      (x % 30 = 14 → y % 2 = 1 ∧ (5 * y - x) % 10 = 1 ∧ (3 * y - x) % 6 = 1) ∧
      (x % 30 = 16 → y % 2 = 1 ∧ (5 * y - x) % 10 = 9 ∧ (3 * y - x) % 6 = 5) ∧
      (x % 30 = 19 → y % 2 = 0 ∧ (5 * y - x) % 10 = 1 ∧ (3 * y - x) % 6 = 5) ∧
      (x % 30 = 26 → y % 2 = 1 ∧ (5 * y - x) % 10 = 9 ∧ (3 * y - x) % 6 = 1) ∧
      (x % 30 = 29 → y % 2 = 0 ∧ (5 * y - x) % 10 = 1 ∧ (3 * y - x) % 6 = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hx <;> omega

/-- The residues of `x` mod `30` on `15y² − x² = 60n + 11`. -/
lemma n25_d_res30_3 {x : ℤ} (h3 : x % 3 ≠ 0) (h5 : x % 5 = 2 ∨ x % 5 = 3) :
    x % 30 = 2 ∨ x % 30 = 7 ∨ x % 30 = 8 ∨ x % 30 = 13 ∨
      x % 30 = 17 ∨ x % 30 = 22 ∨ x % 30 = 23 ∨ x % 30 = 28 := by
  rw [← Int.emod_emod_of_dvd x (by norm_num : (3 : ℤ) ∣ 30)] at h3
  rw [← Int.emod_emod_of_dvd x (by norm_num : (5 : ℤ) ∣ 30)] at h5
  have h0 : 0 ≤ x % 30 := Int.emod_nonneg _ (by norm_num)
  have h1 : x % 30 < 30 := Int.emod_lt_of_pos _ (by norm_num)
  generalize x % 30 = i at h0 h1 h3 h5 ⊢
  interval_cases i <;> omega

/-- For `x ≢ y (mod 2)`: the residues of `y` mod `2`, of `5y − x` mod `10` and of `3y − x` mod
`6` in terms of `x` mod `30`. -/
lemma n25_d_table3 {x y : ℤ} (h2 : (x + y) % 2 = 1) :
    (x % 30 = 2 → y % 2 = 1 ∧ (5 * y - x) % 10 = 3 ∧ (3 * y - x) % 6 = 1) ∧
      (x % 30 = 7 → y % 2 = 0 ∧ (5 * y - x) % 10 = 3 ∧ (3 * y - x) % 6 = 5) ∧
      (x % 30 = 8 → y % 2 = 1 ∧ (5 * y - x) % 10 = 7 ∧ (3 * y - x) % 6 = 1) ∧
      (x % 30 = 13 → y % 2 = 0 ∧ (5 * y - x) % 10 = 7 ∧ (3 * y - x) % 6 = 5) ∧
      (x % 30 = 17 → y % 2 = 0 ∧ (5 * y - x) % 10 = 3 ∧ (3 * y - x) % 6 = 1) ∧
      (x % 30 = 22 → y % 2 = 1 ∧ (5 * y - x) % 10 = 3 ∧ (3 * y - x) % 6 = 5) ∧
      (x % 30 = 23 → y % 2 = 0 ∧ (5 * y - x) % 10 = 7 ∧ (3 * y - x) % 6 = 1) ∧
      (x % 30 = 28 → y % 2 = 1 ∧ (5 * y - x) % 10 = 7 ∧ (3 * y - x) % 6 = 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hx <;> omega

/-- For `D = 60n − 1`: `(−1)^{r+s} = +1` for `x ≡ ±1, ±4 (mod 30)` and `−1` for
`x ≡ ±11, ±14 (mod 30)`, and there are no other residues. -/
lemma n25_d_sign1 {x y n : ℤ} (h : 15 * y ^ 2 - x ^ 2 = 60 * n + -1) :
    ((x % 30 = 1 ∨ x % 30 = 4 ∨ x % 30 = 26 ∨ x % 30 = 29) ∧
        ((n25_dΦ 1 (x, y)).1 + (n25_dΦ 1 (x, y)).2) % 2 = 0) ∨
      ((x % 30 = 11 ∨ x % 30 = 14 ∨ x % 30 = 16 ∨ x % 30 = 19) ∧
        ((n25_dΦ 1 (x, y)).1 + (n25_dΦ 1 (x, y)).2) % 2 = 1) := by
  obtain ⟨h2, h3, h51, -⟩ := n25_d_res (Or.inl ⟨rfl, rfl⟩) h
  have hR := n25_d_res30_1 h3 (h51 rfl)
  have hT := n25_d_table1 h2
  obtain ⟨hX, hY⟩ := n25_dΦ_XY (Or.inl ⟨rfl, rfl⟩) h
  generalize (n25_dΦ 1 (x, y)).1 = r at hX ⊢
  generalize (n25_dΦ 1 (x, y)).2 = s at hY ⊢
  rcases hR with hR | hR | hR | hR | hR | hR | hR | hR <;> omega

/-- For `D = 60n + 11`: `(−1)^{r+s} = +1` for `x ≡ ±2, ±7 (mod 30)` and `−1` for
`x ≡ ±8, ±13 (mod 30)`, and there are no other residues. -/
lemma n25_d_sign3 {x y n : ℤ} (h : 15 * y ^ 2 - x ^ 2 = 60 * n + 11) :
    ((x % 30 = 2 ∨ x % 30 = 7 ∨ x % 30 = 23 ∨ x % 30 = 28) ∧
        ((n25_dΦ 3 (x, y)).1 + (n25_dΦ 3 (x, y)).2) % 2 = 0) ∨
      ((x % 30 = 8 ∨ x % 30 = 13 ∨ x % 30 = 17 ∨ x % 30 = 22) ∧
        ((n25_dΦ 3 (x, y)).1 + (n25_dΦ 3 (x, y)).2) % 2 = 1) := by
  obtain ⟨h2, h3, -, h53⟩ := n25_d_res (Or.inr ⟨rfl, rfl⟩) h
  have hR := n25_d_res30_3 h3 (h53 rfl)
  have hT := n25_d_table3 h2
  obtain ⟨hX, hY⟩ := n25_dΦ_XY (Or.inr ⟨rfl, rfl⟩) h
  generalize (n25_dΦ 3 (x, y)).1 = r at hX ⊢
  generalize (n25_dΦ 3 (x, y)).2 = s at hY ⊢
  rcases hR with hR | hR | hR | hR | hR | hR | hR | hR <;> omega

/-- `Σ_{p∈S} (±1) = #{P} − #{Q}` when the sign is `+1` on `P` and `−1` on `Q` and every point
satisfies exactly one of the two. -/
lemma n25_d_sum_signs (S : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℤ) (P Q : ℤ × ℤ → Prop)
    [DecidablePred P] [DecidablePred Q]
    (h : ∀ p ∈ S, (P p ∧ ¬ Q p ∧ f p = 1) ∨ (Q p ∧ ¬ P p ∧ f p = -1)) :
    ∑ p ∈ S, f p = ((S.filter P).card : ℤ) - (S.filter Q).card := by
  rw [card_filter, card_filter, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  rcases h p hp with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp [h1, h2, h3]

/-- The weights `(−1)^r` of the cone sums for `F₁(1, 1)`, `F₃(1, 1)`. -/
lemma n25_d_coeff_N_alt {c dc : ℤ} (hcd : n25_dcd c dc) (n D : ℕ)
    (hD : (D : ℤ) = 60 * n + dc) :
    (t4_N c (fun r ↦ (-1 : ℚ⸨X⸩) ^ r)).coeff (n : ℤ) = ((∑ p ∈ n25_dFD D,
      (-1) ^ (n25_dΦ c p).1.natAbs * (-1) ^ (n25_dΦ c p).2.natAbs : ℤ) : ℚ) :=
  n25_d_coeff_N_FD hcd _ (fun r ↦ (-1) ^ r.natAbs)
    (fun r ↦ by rw [n25_d_neg_one_zpow]; push_cast; rfl)
    (fun r ↦ (V105.v_neg_one_zpow r).le) n D hD

/-- `Σ_{𝓕(60n−1)} (−1)^{r+s} = A₀ − B₀`. -/
lemma n25_d_sum_alt1 (n D : ℕ) (hD : (D : ℤ) = 60 * n + -1) :
    ∑ p ∈ n25_dFD D, (-1 : ℤ) ^ (n25_dΦ 1 p).1.natAbs * (-1) ^ (n25_dΦ 1 p).2.natAbs =
      (n25_dA0 D : ℤ) - n25_dB0 D := by
  refine n25_d_sum_signs _ _ _ _ fun p hp ↦ ?_
  obtain ⟨x, y⟩ := p
  rw [n25_d_mem_FD, hD] at hp
  have hs := n25_d_sign1 hp.1
  rw [n25_d_neg_one_pow_natAbs, n25_d_neg_one_pow_natAbs]
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨h1, by omega, ?_⟩
    split_ifs <;> omega
  · refine Or.inr ⟨h1, by omega, ?_⟩
    split_ifs <;> omega

/-- `Σ_{𝓕(60n+11)} (−1)^{r+s} = A₁ − B₁`. -/
lemma n25_d_sum_alt3 (n D : ℕ) (hD : (D : ℤ) = 60 * n + 11) :
    ∑ p ∈ n25_dFD D, (-1 : ℤ) ^ (n25_dΦ 3 p).1.natAbs * (-1) ^ (n25_dΦ 3 p).2.natAbs =
      (n25_dA1 D : ℤ) - n25_dB1 D := by
  refine n25_d_sum_signs _ _ _ _ fun p hp ↦ ?_
  obtain ⟨x, y⟩ := p
  rw [n25_d_mem_FD, hD] at hp
  have hs := n25_d_sign3 hp.1
  rw [n25_d_neg_one_pow_natAbs, n25_d_neg_one_pow_natAbs]
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨h1, by omega, ?_⟩
    split_ifs <;> omega
  · refine Or.inr ⟨h1, by omega, ?_⟩
    split_ifs <;> omega

/-! ## Lemma P312 (a) -/

/-- **Lemma P312 (a)** (v235): as power series in `ℤ[[q]]`,
`−F₃(1, 1; q) = Σ_{n≥1} (A₀(60n − 1) − B₀(60n − 1))qⁿ` and
`F₁(1, 1; q) = Σ_{n≥0} (A₁(60n + 11) − B₁(60n + 11))qⁿ`.

Scope: coefficientwise, for the integer coefficient sequences `n25_dcF3`, `n25_dcF1` of the
series `n25_dF3`, `n25_dF1 : ℤ⟦X⟧` (`F₃(1, 1; q)` indexed from `n − 1 = 0`); the first identity
is the vanishing of the constant term together with the coefficients for `n ≥ 1`, with `60n − 1`
as a natural number. `A₀, B₀, A₁, B₁` are the counts `n25_dA0, …` on
`𝓕(D) = {15y² − x² = D, y > 0, 0 < x < 3y}` (`n25_dFD`). The middle members `𝒩⁺_{(1,1)}`,
`𝒩⁺_{(3,1)}` of the text are the cone sums of v244 Lemma P329 (b) (`T4.lemmaP329_b`, in
`K⸨X⸩`), from which the proof starts, as the text notes; Corollary 9 of v105 is not used. Parts
(b), (c) are not formalised here.
[formalises: v235 Lemma P312 (a)] -/
theorem n25_lemmaP312_a :
    (n25_dcF3 0 = 0 ∧
      ∀ n : ℕ, 1 ≤ n → -n25_dcF3 n = (n25_dA0 (60 * n - 1) : ℤ) - n25_dB0 (60 * n - 1)) ∧
    ∀ n : ℕ, n25_dcF1 n = (n25_dA1 (60 * n + 11) : ℤ) - n25_dB1 (60 * n + 11) := by
  obtain ⟨-, -, h3, h1⟩ := lemmaP329_b (K := ℚ)
  refine ⟨⟨?_, fun n hn ↦ ?_⟩, fun n ↦ ?_⟩
  · simp [n25_dcF3, n25_dF3, n25_dnegPoch]
  · have e := congrArg (fun f : ℚ⸨X⸩ ↦ f.coeff (n : ℤ)) h3
    simp only [HahnSeries.coeff_neg] at e
    rw [n25_d_coeff_F3, n25_dext_natCast,
      n25_d_coeff_N_alt (Or.inl ⟨rfl, rfl⟩) n (60 * n - 1) (by omega),
      n25_d_sum_alt1 n (60 * n - 1) (by omega)] at e
    exact_mod_cast e
  · have e := congrArg (fun f : ℚ⸨X⸩ ↦ f.coeff (n : ℤ)) h1
    beta_reduce at e
    rw [n25_d_coeff_F1, n25_dext_natCast,
      n25_d_coeff_N_alt (Or.inr ⟨rfl, rfl⟩) n (60 * n + 11) (by omega),
      n25_d_sum_alt3 n (60 * n + 11) (by omega)] at e
    exact_mod_cast e

/-! ## Parity: `ψ₀ ≡ −F₃(1, 1)`, `ψ₁ ≡ F₁(1, 1) (mod 2)` term by term -/

lemma n25_d_two_dvd_poch (n : ℕ) : (2 : ℤ⟦X⟧) ∣ n25_dposPoch n - n25_dnegPoch n := by
  induction n with
  | zero => simp [n25_dposPoch, n25_dnegPoch]
  | succ n ih =>
    obtain ⟨Q, hQ⟩ := ih
    have e1 : n25_dposPoch (n + 1) = n25_dposPoch n * (1 + (X : ℤ⟦X⟧) ^ (n + 1)) :=
      prod_range_succ _ n
    have e2 : n25_dnegPoch (n + 1) = n25_dnegPoch n * (1 - (X : ℤ⟦X⟧) ^ (n + 1)) :=
      prod_range_succ _ n
    refine ⟨Q * (1 + X ^ (n + 1)) + n25_dnegPoch n * X ^ (n + 1), ?_⟩
    rw [e1, e2]
    linear_combination (1 + (X : ℤ⟦X⟧) ^ (n + 1)) * hQ

/-- `q^e(−q; q)_n ≡ ±q^e(q; q)_n (mod 2)`, coefficientwise. -/
lemma n25_d_two_dvd_term (m e k n : ℕ) :
    (2 : ℤ) ∣ coeff m ((X : ℤ⟦X⟧) ^ e * n25_dposPoch n) -
      coeff m ((-1) ^ k * (X : ℤ⟦X⟧) ^ e * n25_dnegPoch n) := by
  obtain ⟨Q, hQ⟩ := n25_d_two_dvd_poch n
  obtain ⟨R, hR⟩ : (2 : ℤ⟦X⟧) ∣ (X : ℤ⟦X⟧) ^ e * n25_dposPoch n -
      (-1) ^ k * (X : ℤ⟦X⟧) ^ e * n25_dnegPoch n := by
    rcases neg_one_pow_eq_or ℤ⟦X⟧ k with h | h <;> rw [h]
    · exact ⟨X ^ e * Q, by linear_combination (X : ℤ⟦X⟧) ^ e * hQ⟩
    · exact ⟨X ^ e * Q + X ^ e * n25_dnegPoch n, by linear_combination (X : ℤ⟦X⟧) ^ e * hQ⟩
  rw [← map_sub, hR, two_mul, map_add]
  exact ⟨coeff m R, by ring⟩

lemma n25_d_ψ0_F3_parity (m : ℕ) : (2 : ℤ) ∣ n25_dcψ0 m - n25_dcF3 m := by
  rw [n25_dcψ0, n25_dcF3, n25_dpsi0, n25_dF3, coeff_mk, coeff_mk, ← sum_sub_distrib]
  exact dvd_sum fun n _ ↦ n25_d_two_dvd_term m _ _ n

lemma n25_d_ψ1_F1_parity (m : ℕ) : (2 : ℤ) ∣ n25_dcψ1 m - n25_dcF1 m := by
  rw [n25_dcψ1, n25_dcF1, n25_dpsi1, n25_dF1, coeff_mk, coeff_mk, ← sum_sub_distrib]
  exact dvd_sum fun n _ ↦ n25_d_two_dvd_term m _ _ n

/-- **Lemma P312 (c)** (v235), the congruences with `R₀`, `R₁`: `c(ψ₀; n) ≡ R₀(60n − 1) (mod 2)`
for `n ≥ 1` and `c(ψ₁; n) ≡ R₁(60n + 11) (mod 2)` for `n ≥ 0`, where `R₀ = A₀ + B₀`,
`R₁ = A₁ + B₁`.

Scope: only the first congruence of each chain of (c); `R ≡ H (mod 2)` and the criterion for odd
coefficients need part (b) (the ideal theory of `ℤ[√15]`) and are not formalised here. `R₀`, `R₁`
are written as `A₀ + B₀`, `A₁ + B₁` (the text's definition); coefficients of `n25_dpsi0`,
`n25_dpsi1 : ℤ⟦X⟧`; `60n − 1` as a natural number. Proof as in the text: `ψ₀ ≡ −F₃(1, 1)`,
`ψ₁ ≡ F₁(1, 1) (mod 2)` term by term, and part (a).
[formalises: v235 Lemma P312 (c, the congruences with R₀ and R₁)] -/
theorem n25_lemmaP312_c_parity :
    (∀ n : ℕ, 1 ≤ n →
      n25_dcψ0 n ≡ (n25_dA0 (60 * n - 1) : ℤ) + n25_dB0 (60 * n - 1) [ZMOD 2]) ∧
    ∀ n : ℕ, n25_dcψ1 n ≡ (n25_dA1 (60 * n + 11) : ℤ) + n25_dB1 (60 * n + 11) [ZMOD 2] := by
  obtain ⟨⟨-, h3⟩, h1⟩ := n25_lemmaP312_a
  refine ⟨fun n hn ↦ ?_, fun n ↦ ?_⟩
  · have a := h3 n hn
    have b := n25_d_ψ0_F3_parity n
    unfold Int.ModEq
    omega
  · have a := h1 n
    have b := n25_d_ψ1_F1_parity n
    unfold Int.ModEq
    omega

end MockTheta.N25
