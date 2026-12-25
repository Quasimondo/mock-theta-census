module

public import MockTheta.N10P368
import Mathlib.Tactic

/-!
# v271 Observation M113: the paths in a strip with the weight of the peaks

A Bressoud path without horizontal steps is a path with steps `±1` and heights in `[0, ν]`
(here `[1, k]`, `k = ν + 1`, as in `Paths.lean`). Its weight is the sum of the `x`-coordinates
of its peaks (`n10_pk 1`), and `D_{0,L}(h, a; q)` is the sum of `q^{weight}` over the paths from
`(0, h)` to `(L, a)` (`n10_D q k L (h + 1) (a + 1)`).

* `n10_pk_eq`: `4·(peaks) + 2·(straight vertices, tail U) = L² + (end − start)` for every word;
  this is the exchange of the two weights (Lemma 2.1 of Foda and Welsh);
* `n10_D_eq`, Observation M113 (a): `D_{0,L}(h, a; 1/Q) = Q^{−(L²−(a−h)²)/4}·X_L(a + 1, h + 1)`,
  from Lemma P120 of v146;
* `n10_M113b`, Observation M113 (b), from (a) and Observation M29 (a);
* `n10_M112_zero`: the summands with `m_ν = 0` of `F_{ν,k−ℓ}(c, κ; 1/Q)` as paths.
-/

@[expose] public section

open Finset PowerSeries
open scoped QTheory LaurentSeries

namespace MockTheta.N10

open MockTheta.ZS MockTheta.RS MockTheta.Paths MockTheta.V152

/-- The sum of the positions of the peaks (`U` followed by `D`); the vertex after the first step
is at position `v`. -/
def n10_pk : ℕ → List Bool → ℕ
  | _, [] => 0
  | _, [_] => 0
  | v, x :: y :: g => (if x = true ∧ y = false then v else 0) + n10_pk (v + 1) (y :: g)

/-- `D_{0,L}(a − 1, b − 1; q)`: the sum of `q^{Σ peaks}` over the paths of `L` steps in `[1, w]`
from `a` to `b`. -/
noncomputable def n10_D {F : Type*} [Field F] (q : F) (w : ℤ) (L : ℕ) (a b : ℤ) : F :=
  wsum L (fun g ↦ if isP w a b g then q ^ n10_pk 1 g else 0)

lemma n10_hEnd_count (g : List Bool) : ∀ a : ℤ,
    hEnd a g = a + 2 * (g.count true : ℤ) - g.length := by
  induction g with
  | nil => intro a; simp [hEnd]
  | cons x g ih =>
    intro a
    rw [hEnd, ih]
    cases x <;> simp [stp] <;> ring

lemma n10_pk_sWt (g : List Bool) : ∀ (v : ℕ) (x : Bool),
    4 * (n10_pk v (x :: g) : ℤ) + 2 * (sWt true v (x :: g) : ℤ) =
      2 * v * ((g.length : ℤ) + 1) + ((g.length : ℤ) + 1) * g.length +
        2 * ((v : ℤ) - 1) * (if x then 1 else 0) + 2 * ((x :: g).count true : ℤ) - 2 * v -
        2 * ((g.length : ℤ) + 1) + 2 := by
  induction g with
  | nil =>
    intro v x
    cases x <;> simp [n10_pk, sWt]
    ring
  | cons y g ih =>
    intro v x
    have h := ih (v + 1) y
    rw [n10_pk, sWt]
    cases x <;> cases y <;> simp at h ⊢ <;> linarith

/-- **The exchange of the weights**: `4·(peaks) + 2·(straight vertices) = L² + (end − start)`,
the straight vertices with the tail `U`. -/
lemma n10_pk_eq (a : ℤ) (g : List Bool) :
    4 * (n10_pk 1 g : ℤ) + 2 * (sWt true 1 g : ℤ) = (g.length : ℤ) ^ 2 + (hEnd a g - a) := by
  cases g with
  | nil => simp [n10_pk, sWt, hEnd]
  | cons x g =>
    rw [n10_pk_sWt g 1 x, n10_hEnd_count, List.length_cons]
    push_cast
    ring

variable {F : Type*} [Field F]

/-- **Observation M113 (a)**: `D_{0,L}(h, a; 1/Q) = Q^{−(L²−(a−h)²)/4}·X_L(a + 1, h + 1)`. -/
theorem n10_D_eq (t : F) (ht : t ≠ 0) (k L : ℕ) (h a : ℤ) (hh : 0 ≤ h ∧ h < k)
    (ha : 0 ≤ a ∧ a < k) :
    n10_D (t ^ 2)⁻¹ k L (h + 1) (a + 1) =
      t ^ (-(((L : ℤ) ^ 2 - (a - h) ^ 2) / 2)) * XX (t ^ 2) k L (a + 1) (h + 1) := by
  by_cases hpar : (2 : ℤ) ∣ (L : ℤ) + h - a
  · obtain ⟨u, hu⟩ := hpar
    obtain ⟨p, hp⟩ := Int.even_mul_succ_self ((L : ℤ) - 1)
    obtain ⟨p', hp'⟩ := Int.even_mul_succ_self (a - h)
    have hm : (L : ℤ) ^ 2 + (a - h) = 2 * (p + u - h + a) := by linear_combination hp + hu
    have hm' : (a + 1 - (h + 1)) * (a + 1 - (h + 1) + 1) = 2 * p' := by
      linear_combination hp'
    have hm'' : (L : ℤ) ^ 2 - (a - h) ^ 2 = 2 * (p + u - h + a - p') := by
      linear_combination hp + hu - hp'
    have key : ∀ g : List Bool, g.length = L →
        (if isP k (h + 1) (a + 1) g then ((t ^ 2)⁻¹) ^ n10_pk 1 g else 0) =
        t ^ (-(p + u - h + a)) * (if isP k (h + 1) (a + 1) g then t ^ sWt true 1 g else 0) := by
      intro g hg
      split_ifs with hP
      · have e := n10_pk_eq (h + 1) g
        rw [hP.2, hg] at e
        rw [← zpow_natCast t (sWt true 1 g), ← zpow_add₀ ht, inv_pow, ← pow_mul, ← zpow_natCast,
          ← zpow_neg]
        congr 1
        push_cast
        linarith
      · rw [mul_zero]
    rw [n10_D, wsum_congr _ key, wsum_mul_left, ← Ypath,
      lemmaP120_paths t ht k L (a + 1) (h + 1) (by omega) (by omega) (by omega) (by omega),
      ← mul_assoc, ← zpow_add₀ ht, hm', hm'', Int.mul_ediv_cancel_left _ two_ne_zero,
      Int.mul_ediv_cancel_left _ two_ne_zero]
    congr 2
    ring
  · rw [XX_odd _ _ _ _ _ (fun hd ↦ hpar (by omega)), mul_zero, n10_D]
    refine (wsum_congr _ fun g hg ↦ ?_).trans (wsum_zero L)
    rw [ite_eq_right]
    intro hP
    apply hpar
    have e := n10_hEnd_count g (h + 1)
    rw [hP.2, hg] at e
    exact ⟨(L : ℤ) - g.count true, by linarith⟩

variable {K : Type*} [Field K]

lemma n10_sum_Icc_range (N : ℕ) (f : ℤ → K⸨X⸩) :
    ∑ ρ ∈ Icc (1 : ℤ) N, f ρ = ∑ h ∈ range N, f ((h : ℤ) + 1) := by
  refine sum_nbij' (fun ρ ↦ (ρ - 1).toNat) (fun h ↦ (h : ℤ) + 1) ?_ ?_ ?_ ?_ ?_
  · intro ρ hρ; rw [mem_Icc] at hρ; exact mem_range.2 (by omega)
  · intro h hh; rw [mem_range] at hh; exact mem_Icc.2 (by omega)
  · intro ρ hρ; rw [mem_Icc] at hρ; omega
  · intro h _; omega
  · intro ρ hρ
    rw [mem_Icc] at hρ
    congr 1
    omega

/-- **Observation M113 (b)**:
`(−1)ˢ(Q)_s(Q)_κ·T_ℓ[s, κ] = Q^{s(s+1)/2−(c−ℓ+1)/2}·Σ_{h=0}^{ν} D_{0,κ}(h, 0; Q)·
D_{0,s}(h, ℓ − 1; 1/Q)`, `c = s + κ`. -/
theorem n10_M113b (K' ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ K' + 2) (s κ : ℕ) :
    (-1 : K⸨X⸩) ^ s * HahnSeries.ofPowerSeries ℤ K (((X : K⟦X⟧) ^ 2; X ^ 2)_s) *
        HahnSeries.ofPowerSeries ℤ K (((X : K⟦X⟧) ^ 2; X ^ 2)_κ) *
        Tgen (K := K) ℓ 0 K' ((s : ℤ) + κ) κ =
      sL ^ ((s : ℤ) * (s + 1) - ((s : ℤ) + κ - ℓ + 1)) * ∑ h ∈ range (K' + 2),
        n10_D ((sL : K⸨X⸩) ^ 2) ((K' + 2 : ℕ) : ℤ) κ ((h : ℤ) + 1) 1 *
          n10_D (((sL : K⸨X⸩) ^ 2)⁻¹) ((K' + 2 : ℕ) : ℤ) s ((h : ℤ) + 1) ℓ := by
  have hs := sL_ne_zero (K := K)
  have hm := m29a (K := K) K' ℓ hℓ hℓk s κ
  rw [hm, show ((K' : ℤ) + 2) = ((K' + 2 : ℕ) : ℤ) by push_cast; ring, n10_sum_Icc_range,
    mul_sum]
  refine sum_congr rfl fun h hh ↦ ?_
  rw [mem_range] at hh
  have hD1 := n10_D_eq (sL : K⸨X⸩)⁻¹ (inv_ne_zero hs) (K' + 2) κ h 0 (by omega) (by omega)
  have hD2 := n10_D_eq (sL : K⸨X⸩) hs (K' + 2) s h ((ℓ : ℤ) - 1) (by omega) (by omega)
  rw [inv_pow, inv_inv, ← inv_pow, zero_add] at hD1
  rw [sub_add_cancel] at hD2
  rw [hD1, hD2, Xq_eq, Xt_eq, inv_zpow', neg_neg]
  by_cases h1 : (2 : ℤ) ∣ (s : ℤ) + ((h : ℤ) + 1) - ℓ
  · by_cases h2 : (2 : ℤ) ∣ (κ : ℤ) + ((h : ℤ) + 1) - 1
    · obtain ⟨u, hu⟩ := h1
      obtain ⟨v, hv⟩ := h2
      have hA : (κ : ℤ) ^ 2 - (0 - (h : ℤ)) ^ 2 = 2 * (2 * v ^ 2 - 2 * v * h) := by
        linear_combination ((κ : ℤ) - h + 2 * v) * hv
      have hB : (s : ℤ) ^ 2 - ((ℓ : ℤ) - 1 - h) ^ 2 =
          2 * (2 * u ^ 2 + 2 * u * ((ℓ : ℤ) - 1 - h)) := by
        linear_combination ((s : ℤ) + ((ℓ : ℤ) - 1 - h) + 2 * u) * hu
      have hE : (s : ℤ) ^ 2 + (κ : ℤ) ^ 2 - 2 * κ + ((ℓ : ℤ) - 1) * (ℓ + 3 - 2 * ((h : ℤ) + 1)) =
          2 * ((s : ℤ) * (s + 1) - ((s : ℤ) + κ - ℓ + 1) + (2 * v ^ 2 - 2 * v * h) -
            (2 * u ^ 2 + 2 * u * ((ℓ : ℤ) - 1 - h))) := by
        linear_combination hA - hB
      rw [hA, hB, hE, Int.mul_ediv_cancel_left _ two_ne_zero,
        Int.mul_ediv_cancel_left _ two_ne_zero, Int.mul_ediv_cancel_left _ two_ne_zero]
      have key : (sL : K⸨X⸩) ^ ((s : ℤ) * (s + 1) - ((s : ℤ) + κ - ℓ + 1) +
          (2 * v ^ 2 - 2 * v * h) - (2 * u ^ 2 + 2 * u * ((ℓ : ℤ) - 1 - h))) =
          sL ^ ((s : ℤ) * (s + 1) - ((s : ℤ) + κ - ℓ + 1)) * sL ^ (2 * v ^ 2 - 2 * v * h) *
            sL ^ (-(2 * u ^ 2 + 2 * u * ((ℓ : ℤ) - 1 - h))) := by
        rw [← zpow_add₀ hs, ← zpow_add₀ hs]
        rfl
      rw [key]
      ring
    · rw [XX_odd _ _ _ _ _ h2]; ring
  · rw [XX_odd _ _ _ _ _ h1]; ring

/-- **Observation M113** (v271), (a) and (b): for the paths with steps `±1` in a strip of `k`
heights and the weight `w(p)` = sum of the `x`-coordinates of the peaks, `D_{0,L}(h, a; q)` the
sum of `q^{w(p)}` over the paths from `(0, h)` to `(L, a)`:

(a) `D_{0,L}(h, a; 1/Q) = Q^{−(L²−(a−h)²)/4}·X_L(a + 1, h + 1)`;

(b) `(−1)ˢ(Q)_s(Q)_κ·T_ℓ[s, κ] = Q^{s(s+1)/2−(c−ℓ+1)/2}·Σ_{h=0}^{ν} D_{0,κ}(h, 0; Q)·
D_{0,s}(h, ℓ − 1; 1/Q)`, `c = s + κ`, `ν = k − 1`.

Scope: the text only verifies these (k ≤ 4); here they are proved for all `k`. (a) over any
field at `Q = t²`, `t ≠ 0`, every `k ≥ 1`, `L ≥ 0` and `0 ≤ h, a ≤ k − 1`
(`Q^{−(L²−(a−h)²)/4}` is `t^{−(L²−(a−h)²)/2}`; for `L ≢ a − h` mod `2` both sides are `0`);
(b) in `K((s))`, `Q = s²`, `K` any field, `k = K' + 2`, `1 ≤ ℓ ≤ k`, all `s, κ ≥ 0`. The heights
are `1, …, k` instead of `0, …, ν`: `D_{0,L}(h, a; q)` is `n10_D q k L (h + 1) (a + 1)`, `X_L` is
`XX`, `T_ℓ[s, κ]` is `Tgen ℓ 0 K' (s + κ) κ`. (a) is Lemma P120 of v146 with the weights
exchanged (`n10_pk_eq`), (b) is (a) at `Q` and `1/Q` and Observation M29 (a) (`m29a`).

[formalises: v271 Observation M113] -/
theorem n10_observationM113 (K' ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ K' + 2) :
    (∀ {F : Type*} [Field F] (t : F), t ≠ 0 → ∀ (k L : ℕ) (h a : ℤ), 0 ≤ h ∧ h < k →
      0 ≤ a ∧ a < k → n10_D (t ^ 2)⁻¹ k L (h + 1) (a + 1) =
        t ^ (-(((L : ℤ) ^ 2 - (a - h) ^ 2) / 2)) * XX (t ^ 2) k L (a + 1) (h + 1)) ∧
    ∀ s κ : ℕ,
      (-1 : K⸨X⸩) ^ s * HahnSeries.ofPowerSeries ℤ K (((X : K⟦X⟧) ^ 2; X ^ 2)_s) *
          HahnSeries.ofPowerSeries ℤ K (((X : K⟦X⟧) ^ 2; X ^ 2)_κ) *
          Tgen (K := K) ℓ 0 K' ((s : ℤ) + κ) κ =
        sL ^ ((s : ℤ) * (s + 1) - ((s : ℤ) + κ - ℓ + 1)) * ∑ h ∈ range (K' + 2),
          n10_D ((sL : K⸨X⸩) ^ 2) ((K' + 2 : ℕ) : ℤ) κ ((h : ℤ) + 1) 1 *
            n10_D (((sL : K⸨X⸩) ^ 2)⁻¹) ((K' + 2 : ℕ) : ℤ) s ((h : ℤ) + 1) ℓ :=
  ⟨fun t ht k L h a hh ha ↦ n10_D_eq t ht k L h a hh ha,
    fun s κ ↦ n10_M113b K' ℓ hℓ hℓk s κ⟩

/-- **Observation M112 (a) for the first index `ν` and `h = 0`** (v271): the summands of
`F̃_{ν,b}(L; q)` of Berkovich and Paule with `m_ν = 0` add up to the generating function of the
Bressoud paths from `(0, 0)` to `(L, ν − b)` without horizontal steps, that is of the paths with
steps `±1` and heights in `[0, ν]`, by the sum of the `x`-coordinates of the peaks.

Scope: only this case of (a) (start on the axis, no horizontal step); the other cases of (a)
and (b) are not formalised. At `q = 1/Q` in `K((s))`, `Q = s²`, `K` any field; `ν = K' + 1`,
`b = k − ℓ = ν + 1 − ℓ` with `1 ≤ ℓ ≤ ν + 1`, all `L ≥ 0`. `F̃_{s,b}(L) = F_{s,b}(L, 0)`, the
summand is `n10_bpTerm` with `M = 0` and the sum is over the `n` with all `n_i < B`, any `B > L`
(all summands with `m_ν = 0`); the paths are those of `n10_D`, heights `1, …, ν + 1`, from `1`
to `ℓ = ν − b + 1`. From Lemma P368 and Observation M113 (b) at `κ = 0`.

[formalises: v271 Observation M112 (a, for s = ν and h = 0)] -/
theorem n10_M112_zero (K' ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ K' + 2) (L B : ℕ) (hB : L < B) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin (K' + 1) ↦ range B),
        (if n10_bpM (K' + 1) (K' + 1) (K' + 2 - ℓ) (L : ℤ) (extDn x) K' = 0 then
          n10_bpTerm (qi : K⸨X⸩) (K' + 1) (K' + 1) (K' + 2 - ℓ) (L : ℤ) 0 (extDn x) else 0) =
      n10_D (((sL : K⸨X⸩) ^ 2)⁻¹) ((K' + 2 : ℕ) : ℤ) L 1 ℓ := by
  have h1 := (n10_lemmaP368 (K := K) K' ℓ hℓ hℓk L 0 B (by omega)).1
  have h2 := n10_M113b (K := K) K' ℓ hℓ hℓk L 0
  rw [h1] at h2
  have h3 := mul_left_cancel₀ (zpow_ne_zero _ (sL_ne_zero (K := K))) h2
  simp only [Nat.cast_zero, add_zero] at h3
  rw [h3, sum_eq_single 0]
  · have e : n10_D ((sL : K⸨X⸩) ^ 2) ((K' + 2 : ℕ) : ℤ) 0 (((0 : ℕ) : ℤ) + 1) 1 = 1 := by
      rw [n10_D, wsum, ite_eq_left ⟨⟨by norm_num, by push_cast; omega⟩, by simp [hEnd]⟩]
      simp [n10_pk]
    rw [e, one_mul]
    simp
  · intro h _ hne
    have e : n10_D ((sL : K⸨X⸩) ^ 2) ((K' + 2 : ℕ) : ℤ) 0 ((h : ℤ) + 1) 1 = 0 := by
      rw [n10_D, wsum, ite_eq_right]
      rintro ⟨-, h4⟩
      simp only [hEnd] at h4
      omega
    rw [e, zero_mul]
  · intro hn
    exact absurd (mem_range.2 (by omega)) hn

end MockTheta.N10
