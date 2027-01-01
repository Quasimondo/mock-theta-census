module

public import MockTheta.N77RT270
public import MockTheta.N72T270Law
import Mathlib.Tactic

/-!
# v247 Theorem 270: the Sturm coefficients of `G₁₀` for every `D`, and the Vignéras completion

For every `D ≥ 1` (not only `D ≡ 3 (mod 8)`), Sturm's coefficient
`c_D = holProjCoeff G₁₀ D` of `G₁₀ = ½θ₂(20τ)Ĥ(2τ)` is half the `D`-th coefficient
`A(D) − C(D)/480` of the holomorphic function `Φ = θ₂(20τ)Ĥ(2τ) − N̂/480` of `MockTheta.N72Vig10`
(`n77_rr_coeff_all`). Hence `Σ_{D≥1} c_D q^D = Φ/2` (`n77_rr_hasSum_proj`), and this function
has the law `F(γτ) = (10/d)(cτ + d)²F(τ)` on `Γ₀(160)` (`n77_rr_proj_moebius`).

Steps, with `E(D) = {(j, m) : 5j² − 2m² = D, j > 0 odd, |2m| < 3j}` (`n77_rr_E`):

* `n77_rr_hasSum_gTo`: `Σ_{5j² − 2m² = D, j odd} (D/(4√2))·J(m) = (1/6)Σ_{E(D)} (5j − 3|m|)`
  (orbits of `19 + 6√10`, `QSeries.HolProj.PellData.hasSum_indicator`);
* `n77_rr_taC_eq`: the cone sum `C(D) = −80·Σ_{E(D)} (5j − 3|m|)` (the points with `m = 0` and
  their images on the boundary ray `19x = 30y` included);
* `n77_rr_sum_inl_all`: the holomorphic part gives `A(D)/2`.
-/

@[expose] public section

open Complex Real MeasureTheory Set Finset QSeries.HolProj QSeries.ClassNumber

noncomputable section

namespace MockTheta.N77

open MockTheta.N25 MockTheta.N72 QSeries.IndefTwo

/-! ### The fundamental set `E(D)` -/

/-- `E(D) = {(j, m) : 5j² − 2m² = D, j > 0 odd, |2m| < 3j}`. -/
def n77_rr_E (D : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (1 : ℤ) (2 * D)) ×ˢ (Finset.Icc (-(3 * D : ℤ)) (3 * D))).filter fun p ↦
    5 * p.1 ^ 2 - 2 * p.2 ^ 2 = (D : ℤ) ∧ p.1 % 2 = 1 ∧ 2 * p.2 < 3 * p.1 ∧
      -(3 * p.1) < 2 * p.2

lemma n77_rr_mem_E {D : ℕ} (j m : ℤ) : (j, m) ∈ n77_rr_E D ↔
    5 * j ^ 2 - 2 * m ^ 2 = D ∧ 0 < j ∧ j % 2 = 1 ∧ 2 * m < 3 * j ∧ -(3 * j) < 2 * m := by
  simp only [n77_rr_E, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, -⟩, -⟩, h2, h3, h4, h5⟩
    exact ⟨h2, by omega, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have h4m : 4 * m ^ 2 < 9 * j ^ 2 := by nlinarith
    have hj2 : j ^ 2 < 2 * (D : ℤ) := by nlinarith
    have hjj : j ≤ j ^ 2 := by nlinarith
    exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, h1, h3, h4, h5⟩

/-! ### The Pell sum over all odd `j` -/

/-- The points `(x, y) = (2m, j)` of `10y² − x² = 2D` with `x` even and `y` odd. -/
def n77_rr_S (D : ℕ) : Set (ℤ × ℤ) :=
  {p | 10 * p.2 ^ 2 - p.1 ^ 2 = 2 * (D : ℤ) ∧ p.1 % 2 = 0 ∧ p.2 % 2 = 1}

/-- The points of `5j² − 2m² = D` with `j` odd. -/
def n77_rr_To (D : ℕ) : Set (ℤ × ℤ) := {p | 5 * p.1 ^ 2 - 2 * p.2 ^ 2 = (D : ℤ) ∧ p.1 % 2 = 1}

/-- `[5j² − 2m² = D, j odd]·(D/(4√2))·J(m)` on `ℤ²`. -/
def n77_rr_gTo (D : ℕ) : ℤ × ℤ → ℝ :=
  (n77_rr_To D).indicator fun p ↦ (D : ℝ) / (4 * √2) * n77_rr_J D p.2

lemma n77_rr_odd_sq {y : ℤ} (hy : y % 2 = 1) : ∃ t, y ^ 2 = 8 * t + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, y = 2 * k + 1 := ⟨y / 2, by omega⟩
  obtain ⟨w, hw⟩ := Int.even_mul_succ_self k
  exact ⟨w, by linear_combination 4 * hw⟩

/-- **The Pell sum for every `D`**: `Σ_{5j² − 2m² = D, j odd} (D/(4√2))·J(m) =
(1/6)·Σ_{E(D)} (5j − 3|m|)`. -/
theorem n77_rr_hasSum_gTo {D : ℕ} (hD0 : 0 < D) :
    HasSum (n77_rr_gTo D) (1 / 6 * ∑ p ∈ n77_rr_E D, ((5 * p.1 - 3 * |p.2| : ℤ) : ℝ)) := by
  have hD : (0 : ℝ) < D := by exact_mod_cast hD0
  have hDz : (0 : ℤ) < 2 * D := by omega
  set F0 := (n77_rr_E D).image fun p ↦ (2 * p.2, p.1) with hF0
  have hF0mem : ∀ x y : ℤ, (x, y) ∈ F0 ↔ x % 2 = 0 ∧ (y, x / 2) ∈ n77_rr_E D := fun x y ↦ by
    rw [hF0, Finset.mem_image]
    constructor
    · rintro ⟨q, hq, h⟩
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by omega, ?_⟩
      rw [show 2 * q.2 / 2 = q.2 by omega]
      exact hq
    · rintro ⟨hx, h⟩
      exact ⟨_, h, Prod.ext (by dsimp only; omega) rfl⟩
  have hG := n72_P10.hasSum_indicator (S := n77_rr_S D) hDz
    (fun p hp ↦ by simp only [n72_P10, Nat.cast_ofNat]; exact hp.1)
    (fun p ↦ by
      simp only [n77_rr_S, Set.mem_ofPred_eq, n72_P10_perm]
      constructor
      · rintro ⟨h, h2, h3⟩; exact ⟨by linear_combination h, by omega, by omega⟩
      · rintro ⟨h, h2, h3⟩; exact ⟨by linear_combination h, by omega, by omega⟩)
    (fun p hp ↦ by
      obtain ⟨h1, h2, h3⟩ := hp
      exact ⟨by simp only [Prod.fst_neg, Prod.snd_neg]; linear_combination h1, by simp; omega,
        by simp; omega⟩)
    (fun p hp ↦ by
      obtain ⟨hp', -, hy⟩ := hp
      obtain ⟨t, ht⟩ := n77_rr_odd_sq hy
      simp only [n72_P10, Nat.cast_ofNat]
      constructor <;> intro h <;> rw [h] at hp'
      · have : (p.2 ^ 2 : ℤ) = 2 * D := by linear_combination hp'
        omega
      · have : (p.2 ^ 2 : ℤ) = 2 * D := by linear_combination hp'
        omega)
    (Or.inl rfl) (fun _ ↦ 1) (fun _ _ ↦ by ring) (fun _ _ ↦ rfl) F0
    (fun p ↦ by
      obtain ⟨x, y⟩ := p
      simp only [hF0mem, n77_rr_mem_E, n77_rr_S, Set.mem_ofPred_eq, n72_P10, Nat.cast_ofNat,
        abs_lt]
      constructor
      · rintro ⟨hx, h1, h2, h3, h4, h5⟩
        obtain ⟨m, rfl⟩ : ∃ m, x = 2 * m := ⟨x / 2, by omega⟩
        rw [show 2 * m / 2 = m by omega] at *
        exact ⟨⟨by linear_combination 2 * h1, by omega, h3⟩, h2, by omega, by omega⟩
      · rintro ⟨⟨h1, hx, hy⟩, h2, h3, h4⟩
        obtain ⟨m, rfl⟩ : ∃ m, x = 2 * m := ⟨x / 2, by omega⟩
        rw [show 2 * m / 2 = m by omega]
        exact ⟨by omega, mul_left_cancel₀ (two_ne_zero' ℤ) (by linear_combination h1), h2, hy,
          by omega, by omega⟩)
  rw [n72_P10.kappa_one] at hG
  have hinj : Function.Injective fun p : ℤ × ℤ ↦ (2 * p.2, p.1) := by
    intro p q h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 (by omega)
  have h := (hinj.hasSum_iff (f := fun p ↦ 1 / 8 * (n77_rr_S D).indicator
    (fun p ↦ (fun _ ↦ (1 : ℝ)) p * (√(n72_P10.d : ℝ) * |(p.2 : ℝ)| - |(p.1 : ℝ)|)) p)
    ?_).2 (hG.mul_left (1 / 8))
  · convert h using 1
    · funext p
      simp only [Function.comp_apply]
      have hmem : (2 * p.2, p.1) ∈ n77_rr_S D ↔ p ∈ n77_rr_To D := by
        simp only [n77_rr_S, n77_rr_To, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨h1, -, h3⟩
          exact ⟨mul_left_cancel₀ (two_ne_zero' ℤ) (by linear_combination h1), h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨by linear_combination 2 * h1, by omega, h3⟩
      by_cases hp : p ∈ n77_rr_To D
      · have hp' : 5 * (p.1 : ℝ) ^ 2 - 2 * (p.2 : ℝ) ^ 2 = D := by
          have : 5 * p.1 ^ 2 - 2 * p.2 ^ 2 = (D : ℤ) := hp.1
          exact_mod_cast this
        rw [n77_rr_gTo, Set.indicator_of_mem hp, Set.indicator_of_mem (hmem.2 hp), n77_rr_J,
          n72_integral_T hD hp']
        have h2 : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
        have h20 : √(2 : ℝ) ≠ 0 := by positivity
        simp only [n72_P10, Nat.cast_ofNat]
        push_cast
        rw [abs_mul, abs_two, div_mul_div_comm,
          show 4 * √2 * (√2 * (D : ℝ)) = 8 * D by linear_combination 4 * (D : ℝ) * h2]
        field_simp
      · rw [n77_rr_gTo, Set.indicator_of_notMem hp,
          Set.indicator_of_notMem (fun h ↦ hp (hmem.1 h)), mul_zero]
    · rw [hF0, sum_image, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [n72_P10, Nat.cast_ofNat]
        push_cast
        rw [abs_mul, abs_two]
        ring
      · intro p _ q _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 (by omega)
  · intro q hq
    rw [Set.indicator_of_notMem, mul_zero]
    intro hq10
    apply hq
    obtain ⟨-, hx, -⟩ := hq10
    exact ⟨(q.2, q.1 / 2), Prod.ext (by dsimp only; omega) rfl⟩

/-! ### The cone sum `C(D)` for every `D` -/

lemma n77_rr_E_box {D : ℕ} {p : ℤ × ℤ} (hp : p ∈ n77_rr_E D) :
    1 ≤ p.1 ∧ p.1 ≤ 2 * D ∧ -(3 * D : ℤ) ≤ p.2 ∧ p.2 ≤ 3 * D := by
  simp only [n77_rr_E, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
  omega

/-- The weight of `N̂` at a point with `y > 0`. -/
lemma n77_rr_W_pos (y x : ℤ) (hy : 0 < y) :
    n72_taW (y, x) = if 0 < x ∧ 19 * x < 30 * y then -20 * (19 * y - 12 * x)
      else if x = 0 then -190 * y else if 19 * x = 30 * y then -(190 * y - 120 * x) else 0 := by
  simp only [n72_taW]
  rcases n72_sign_tri (-4 * x) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases n72_sign_tri (120 * y - 76 * x) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
    rw [h1, h2] <;> split_ifs <;>
    first | ring1 | (exfalso; omega) | (obtain rfl : x = 0 := by omega
                                        ring1)

/-- The weight on `E(D)` of the map `n77_rr_iota`. -/
def n77_rr_vw (p : ℤ × ℤ) : ℤ :=
  if p.2 < 0 then -20 * p.1 else if 0 < p.2 then -20 * (19 * p.1 - 12 * p.2) else -190 * p.1

/-- `(j, m) ↦ (j, m)` for `m ≥ 0`, `(j, m) ↦ ε(j, −m) = (19j + 12m, 30j + 19m)` for `m < 0`. -/
def n77_rr_iota (p : ℤ × ℤ) : ℤ × ℤ :=
  if p.2 < 0 then (19 * p.1 + 12 * p.2, 30 * p.1 + 19 * p.2) else p

set_option maxHeartbeats 2000000 in
/-- **The cone sum of `N̂` for every `D`**: `C(D) = −80·Σ_{E(D)} (5j − 3|m|)`. -/
theorem n77_rr_taC_eq (D : ℕ) :
    n72_taC D = -80 * ∑ p ∈ n77_rr_E D, (5 * p.1 - 3 * |p.2|) := by
  rw [n72_taC, ← sum_filter, ← sum_filter_add_sum_filter_not _ (fun n ↦ 0 < n.1)]
  have hneg : ∑ n ∈ ((n72_taT D).filter fun n ↦ n.1 % 2 = 1).filter (fun n ↦ ¬ 0 < n.1),
      n72_taW n =
      ∑ n ∈ ((n72_taT D).filter fun n ↦ n.1 % 2 = 1).filter (fun n ↦ 0 < n.1), n72_taW n := by
    refine sum_nbij' (fun n ↦ -n) (fun n ↦ -n) (fun n hn ↦ ?_) (fun n hn ↦ ?_)
      (fun n _ ↦ neg_neg n) (fun n _ ↦ neg_neg n) (fun n _ ↦ (n72_taW_neg n).symm)
    · simp only [Finset.mem_filter, n72_mem_taT, Prod.fst_neg, Prod.snd_neg, neg_sq] at hn ⊢
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, hQ⟩, hod⟩, hy⟩ := hn
      have hy0 : n.1 ≠ 0 := by omega
      refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, hQ⟩, ?_⟩, ?_⟩ <;> omega
    · simp only [Finset.mem_filter, n72_mem_taT, Prod.fst_neg, Prod.snd_neg, neg_sq] at hn ⊢
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, hQ⟩, hod⟩, hy⟩ := hn
      refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, hQ⟩, ?_⟩, ?_⟩ <;> omega
  rw [hneg]
  set P := ((n72_taT D).filter fun n ↦ n.1 % 2 = 1).filter (fun n ↦ 0 < n.1) with hP
  rw [← sum_filter_add_sum_filter_not P (fun n ↦ 19 * n.2 = 30 * n.1)]
  -- the boundary ray `19x = 30y`: the images `(19j, 30j)` of the points `(j, 0)`
  have hB : ∑ n ∈ P.filter (fun n ↦ 19 * n.2 = 30 * n.1), n72_taW n =
      ∑ p ∈ n77_rr_E D, if p.2 = 0 then -10 * p.1 else 0 := by
    rw [← sum_filter]
    refine sum_nbij' (fun n ↦ (n.1 / 19, 0)) (fun p ↦ (19 * p.1, 30 * p.1)) (fun n hn ↦ ?_)
      (fun p hp ↦ ?_) (fun n hn ↦ ?_) (fun p hp ↦ ?_) (fun n hn ↦ ?_)
    · simp only [hP, Finset.mem_filter, n72_mem_taT] at hn
      obtain ⟨⟨⟨⟨-, hQ⟩, hod⟩, hy⟩, hb⟩ := hn
      obtain ⟨t, ht, hx⟩ : ∃ t, n.1 = 19 * t ∧ n.2 = 30 * t := ⟨n.1 / 19, by omega, by omega⟩
      rw [ht, hx] at hQ
      have h19 : n.1 / 19 = t := by clear hQ; omega
      have ht0 : 0 < t := by clear hQ; omega
      have hto : t % 2 = 1 := by clear hQ; omega
      rw [h19]
      refine Finset.mem_filter.2 ⟨(n77_rr_mem_E _ _).2 ⟨by linear_combination hQ, ht0, hto,
        by clear hQ; omega, by clear hQ; omega⟩, rfl⟩
    · obtain ⟨hp, h0⟩ := Finset.mem_filter.1 hp
      have hb := n77_rr_E_box hp
      obtain ⟨j, m⟩ := p
      dsimp only at h0 hb
      subst h0
      obtain ⟨hQ, hj, hod, -, -⟩ := (n77_rr_mem_E j 0).1 hp
      refine Finset.mem_filter.2 ⟨?_, by dsimp only; ring⟩
      rw [hP]
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(n72_mem_taT _).2
        ⟨⟨⟨by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega,
          by dsimp only; omega⟩, by dsimp only; linear_combination hQ⟩,
        by dsimp only; omega⟩, by dsimp only; omega⟩
    · simp only [hP, Finset.mem_filter, n72_mem_taT] at hn
      obtain ⟨-, hb⟩ := hn
      obtain ⟨y, x⟩ := n
      dsimp only at hb ⊢
      ext <;> dsimp only <;> omega
    · simp only [Finset.mem_filter] at hp
      obtain ⟨-, h0⟩ := hp
      ext <;> simp [h0]
    · simp only [hP, Finset.mem_filter, n72_mem_taT] at hn
      obtain ⟨⟨-, hy⟩, hb⟩ := hn
      obtain ⟨y, x⟩ := n
      dsimp only at hy hb ⊢
      rw [n77_rr_W_pos _ _ hy]
      have h1 : ¬ (0 < x ∧ 19 * x < 30 * y) := by omega
      have h2 : x ≠ 0 := by omega
      rw [if_neg h1, if_neg h2, if_pos hb]
      omega
  -- the other points: the images of `E(D)` under `n77_rr_iota`
  have hI : ∑ n ∈ P.filter (fun n ↦ ¬ 19 * n.2 = 30 * n.1), n72_taW n =
      ∑ p ∈ n77_rr_E D, n77_rr_vw p := by
    symm
    refine sum_bij_ne_zero (fun p _ _ ↦ n77_rr_iota p) (fun p hp _ ↦ ?_) (fun p hp _ q hq _ h ↦ ?_)
      (fun n hn hW ↦ ?_) (fun p hp _ ↦ ?_)
    · have hb := n77_rr_E_box hp
      obtain ⟨j, m⟩ := p
      obtain ⟨hQ, hj, hod, h1, h2⟩ := (n77_rr_mem_E j m).1 hp
      simp only at hb
      simp only [n77_rr_iota, hP, Finset.mem_filter, n72_mem_taT]
      split_ifs with hm
      · refine ⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by linear_combination hQ⟩,
          by omega⟩, by omega⟩, by omega⟩
      · refine ⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, hQ⟩, hod⟩, hj⟩, by omega⟩
    · obtain ⟨j, m⟩ := p
      obtain ⟨j', m'⟩ := q
      obtain ⟨-, hj, -, h1, h2⟩ := (n77_rr_mem_E j m).1 hp
      obtain ⟨-, hj', -, h1', h2'⟩ := (n77_rr_mem_E j' m').1 hq
      simp only [n77_rr_iota] at h
      split_ifs at h with ha hb hb <;> simp only [Prod.mk.injEq] at h <;>
        (ext <;> simp only <;> omega)
    · simp only [hP, Finset.mem_filter, n72_mem_taT] at hn
      obtain ⟨⟨⟨⟨-, hQ⟩, hod⟩, hy⟩, hb⟩ := hn
      obtain ⟨y, x⟩ := n
      simp only at hQ hod hy hb
      rw [n77_rr_W_pos _ _ hy] at hW
      by_cases hx0 : x = 0
      · subst hx0
        refine ⟨(y, 0), (n77_rr_mem_E y 0).2 ⟨hQ, hy, hod, by omega, by omega⟩, ?_, ?_⟩
        · simp [n77_rr_vw]; omega
        · simp [n77_rr_iota]
      have hc : 0 < x ∧ 19 * x < 30 * y := by
        by_contra hc; simp only [hc, hx0, hb, if_false, ne_eq, not_true_eq_false] at hW
      rcases lt_or_gt_of_ne (show 2 * x ≠ 3 * y by omega) with h23 | h23
      · refine ⟨(y, x), (n77_rr_mem_E y x).2 ⟨hQ, hy, hod, by omega, by omega⟩, ?_, ?_⟩
        · simp only [n77_rr_vw]; split_ifs <;> omega
        · simp only [n77_rr_iota]; rw [if_neg (by omega)]
      · refine ⟨(19 * y - 12 * x, 19 * x - 30 * y),
          (n77_rr_mem_E _ _).2 ⟨by linear_combination hQ, by omega, by omega, by omega, by omega⟩,
          ?_, ?_⟩
        · simp only [n77_rr_vw]; split_ifs <;> omega
        · simp only [n77_rr_iota]; rw [if_pos (by omega)]; ext <;> simp only <;> ring
    · obtain ⟨j, m⟩ := p
      obtain ⟨-, hj, -, h1, h2⟩ := (n77_rr_mem_E j m).1 hp
      simp only [n77_rr_iota, n77_rr_vw]
      split_ifs with hm hm'
      · rw [n77_rr_W_pos _ _ (by omega)]
        rw [if_pos ⟨by omega, by omega⟩]; ring
      · rw [n77_rr_W_pos _ _ hj, if_pos ⟨hm', by omega⟩]
      · have : m = 0 := by omega
        subst this
        rw [n77_rr_W_pos _ _ hj]; simp
  rw [hI, hB, ← sum_add_distrib]
  -- symmetrise under `m ↦ −m`
  have hsym : ∑ p ∈ n77_rr_E D, (n77_rr_vw p + if p.2 = 0 then -10 * p.1 else 0) =
      ∑ p ∈ n77_rr_E D, (n77_rr_vw (p.1, -p.2) + if -p.2 = 0 then -10 * p.1 else 0) := by
    refine sum_nbij' (fun p ↦ (p.1, -p.2)) (fun p ↦ (p.1, -p.2)) (fun p hp ↦ ?_)
      (fun p hp ↦ ?_) (fun p _ ↦ by simp) (fun p _ ↦ by simp) (fun p _ ↦ by simp)
    · obtain ⟨j, m⟩ := p
      obtain ⟨hQ, hj, hod, h1, h2⟩ := (n77_rr_mem_E j m).1 hp
      exact (n77_rr_mem_E j (-m)).2 ⟨by linear_combination hQ, hj, hod, by omega, by omega⟩
    · obtain ⟨j, m⟩ := p
      obtain ⟨hQ, hj, hod, h1, h2⟩ := (n77_rr_mem_E j m).1 hp
      exact (n77_rr_mem_E j (-m)).2 ⟨by linear_combination hQ, hj, hod, by omega, by omega⟩
  have h2 : 2 * ∑ p ∈ n77_rr_E D, (n77_rr_vw p + if p.2 = 0 then -10 * p.1 else 0) =
      -80 * ∑ p ∈ n77_rr_E D, (5 * p.1 - 3 * |p.2|) := by
    rw [two_mul]
    nth_rewrite 2 [hsym]
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    simp only [n77_rr_vw, neg_neg, neg_lt_zero, Left.neg_pos_iff, neg_eq_zero]
    rcases lt_trichotomy p.2 0 with h | h | h
    · rw [abs_of_neg h]; simp only [h, ite_true, not_lt_of_gt h, ite_false, h.ne]; ring
    · rw [h]; simp; ring
    · rw [abs_of_pos h]; simp only [h, ite_true, not_lt_of_gt h, ite_false, h.ne']; ring
  rw [← h2, sum_congr rfl fun p _ ↦ add_comm (if p.2 = 0 then -10 * p.1 else 0) (n77_rr_vw p)]
  ring

/-! ### The Sturm coefficients for every `D` -/

lemma n77_rr_gTo_nonneg (D : ℕ) (p : ℤ × ℤ) : 0 ≤ n77_rr_gTo D p := by
  unfold n77_rr_gTo
  refine Set.indicator_nonneg (fun p _ ↦ mul_nonneg (by positivity) ?_) p
  refine setIntegral_nonneg measurableSet_Ioi fun v hv ↦ ?_
  have := QSeries.HolProj.betaInt_nonneg (8 * π * (p.2 : ℝ) ^ 2 * v)
  have : 0 ≤ v ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (le_of_lt hv) _
  positivity

lemma n77_rr_gTo_neg (D : ℕ) (j x : ℤ) : n77_rr_gTo D (-j, x) = n77_rr_gTo D (j, x) := by
  unfold n77_rr_gTo
  have h : ((-j, x) ∈ n77_rr_To D) ↔ ((j, x) ∈ n77_rr_To D) := by
    simp only [n77_rr_To, Set.mem_ofPred_eq, neg_sq]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  by_cases hj : (j, x) ∈ n77_rr_To D
  · rw [Set.indicator_of_mem hj, Set.indicator_of_mem (h.2 hj)]
  · rw [Set.indicator_of_notMem hj, Set.indicator_of_notMem (fun h' ↦ hj (h.1 h'))]

lemma n77_rr_val_inr_all (D : ℕ) (p : ℕ × ℤ) :
    n77_rr_val D (Sum.inr p) = ((n77_rr_gTo D (n77_rr_phi1 p) : ℝ) : ℂ) := by
  obtain ⟨k, x⟩ := p
  have ho : (2 * (k : ℤ) + 1) % 2 = 1 := by omega
  by_cases h : n77_rr_N (Sum.inr (k, x)) = D
  · have hm : n77_rr_phi1 (k, x) ∈ n77_rr_To D := by
      simp only [n77_rr_N] at h
      exact ⟨by simpa [n77_rr_phi1] using h, by simpa [n77_rr_phi1] using ho⟩
    rw [n77_rr_gTo, Set.indicator_of_mem hm]
    simp only [n77_rr_val, h, ite_true, n77_rr_phi1]
  · have hm : n77_rr_phi1 (k, x) ∉ n77_rr_To D := by
      rintro ⟨h1, -⟩
      exact h (by simpa [n77_rr_N, n77_rr_phi1] using h1)
    rw [n77_rr_gTo, Set.indicator_of_notMem hm]
    simp [n77_rr_val, h]

/-- `Σ_{j>0}` is half of `Σ_{j∈ℤ}`, for every `D`. -/
lemma n77_rr_hasSum_half_all {D : ℕ} (hD : 0 < D) :
    HasSum (n77_rr_gTo D ∘ n77_rr_phi1)
      (1 / 12 * ∑ p ∈ n77_rr_E D, ((5 * p.1 - 3 * |p.2| : ℤ) : ℝ)) := by
  have hS := n77_rr_hasSum_gTo hD
  set Ψ : (ℕ × ℤ) ⊕ (ℕ × ℤ) → ℤ × ℤ := fun i ↦ match i with
    | Sum.inl p => (2 * (p.1 : ℤ) + 1, p.2)
    | Sum.inr p => (-(2 * (p.1 : ℤ) + 1), p.2) with hΨ
  have hinj : Function.Injective Ψ := by
    rintro (⟨k, x⟩ | ⟨k, x⟩) (⟨k', x'⟩ | ⟨k', x'⟩) h <;>
      simp only [hΨ, Prod.mk.injEq] at h <;> first
        | (congr 1; ext <;> simp <;> omega)
        | omega
  have hsupp : ∀ p, p ∉ Set.range Ψ → n77_rr_gTo D p = 0 := by
    intro p hp
    by_contra hne
    have hmem : p ∈ n77_rr_To D := by
      by_contra hn; exact hne (by simp [n77_rr_gTo, hn])
    have hodd := hmem.2
    rcases le_or_gt 0 p.1 with h0 | h0
    · exact hp ⟨Sum.inl ((p.1 / 2).toNat, p.2), by
        simp only [hΨ]; (ext <;> simp); omega⟩
    · exact hp ⟨Sum.inr (((-p.1) / 2).toNat, p.2), by
        simp only [hΨ]; (ext <;> simp); omega⟩
  have hT : Summable (n77_rr_gTo D ∘ n77_rr_phi1) :=
    hS.summable.comp_injective n77_rr_phi1_inj
  have h1 := (hinj.hasSum_iff hsupp).2 hS
  have h2 : HasSum (n77_rr_gTo D ∘ Ψ) (∑' p, (n77_rr_gTo D ∘ n77_rr_phi1) p +
      ∑' p, (n77_rr_gTo D ∘ n77_rr_phi1) p) := by
    refine HasSum.sum ?_ ?_
    · exact hT.hasSum.congr_fun fun p ↦ rfl
    · refine hT.hasSum.congr_fun fun p ↦ ?_
      simp only [Function.comp_apply, hΨ, n77_rr_phi1]
      exact n77_rr_gTo_neg D _ _
  have := h1.unique h2
  have e : ∑' p, (n77_rr_gTo D ∘ n77_rr_phi1) p =
      1 / 12 * ∑ p ∈ n77_rr_E D, ((5 * p.1 - 3 * |p.2| : ℤ) : ℝ) := by linarith
  rw [← e]; exact hT.hasSum

lemma n77_rr_N_inl_le {D : ℕ} {k n : ℕ} (h : n77_rr_N (Sum.inl (k, n)) = D) :
    5 * (2 * k + 1) ^ 2 + 2 * n = D := by
  simp only [n77_rr_N] at h
  exact_mod_cast h

lemma n77_rr_summable_val_all {D : ℕ} (hD : 0 < D) : Summable fun i ↦ ‖n77_rr_val D i‖ := by
  refine Summable.sum _ ?_ ?_
  · refine summable_of_ne_finset_zero (s := range (D + 1) ×ˢ range (D + 1)) fun p hp ↦ ?_
    by_contra hne
    have hN : n77_rr_N (Sum.inl p) = D := by
      by_contra h; exact hne (by simp [n77_rr_val, h])
    obtain ⟨k, n⟩ := p
    have h := n77_rr_N_inl_le hN
    have hk : k ≤ (2 * k + 1) ^ 2 := by nlinarith
    exact hp (by simp only [Finset.mem_product, Finset.mem_range]; omega)
  · refine ((n77_rr_hasSum_gTo hD).summable.comp_injective n77_rr_phi1_inj).congr fun p ↦ ?_
    simp only [Function.comp_apply, n77_rr_val_inr_all, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (n77_rr_gTo_nonneg D _)]

/-- The `k` with `5(2k + 1)² ≤ D` and `D − 5(2k + 1)²` even. -/
def n77_rr_K (D : ℕ) : Finset ℕ :=
  (range (D + 1)).filter fun k ↦ 5 * (2 * k + 1) ^ 2 ≤ D ∧ (D - 5 * (2 * k + 1) ^ 2) % 2 = 0

/-- The holomorphic part: `Σ_{(k, n)} = Σ_{k ∈ K} H((D − 5(2k + 1)²)/2)`. -/
lemma n77_rr_sum_inl_K (D : ℕ) :
    ∑' p : ℕ × ℕ, n77_rr_val D (Sum.inl p) =
      ∑ k ∈ n77_rr_K D, (hurwitzH ((D - 5 * (2 * k + 1) ^ 2) / 2) : ℂ) := by
  set s := (n77_rr_K D).image fun k ↦ (k, (D - 5 * (2 * k + 1) ^ 2) / 2) with hs
  rw [tsum_eq_sum (s := s) fun p hp ↦ ?_]
  · rw [hs, sum_image (fun a _ b _ h ↦ by simpa using congrArg Prod.fst h)]
    refine sum_congr rfl fun k hk ↦ ?_
    simp only [n77_rr_K, Finset.mem_filter, Finset.mem_range] at hk
    have hN : n77_rr_N (Sum.inl (k, (D - 5 * (2 * k + 1) ^ 2) / 2)) = D := by
      simp only [n77_rr_N]
      have : 5 * (2 * k + 1) ^ 2 + 2 * ((D - 5 * (2 * k + 1) ^ 2) / 2) = D := by
        generalize (2 * k + 1) ^ 2 = K at *; omega
      exact_mod_cast this
    simp [n77_rr_val, hN]
  · by_contra hne
    have hN : n77_rr_N (Sum.inl p) = D := by
      by_contra h; exact hne (by simp [n77_rr_val, h])
    obtain ⟨k, n⟩ := p
    have h := n77_rr_N_inl_le hN
    have hk : k ≤ (2 * k + 1) ^ 2 := by nlinarith
    refine hp (Finset.mem_image.2 ⟨k, ?_, ?_⟩)
    · simp only [n77_rr_K, Finset.mem_filter, Finset.mem_range]
      generalize (2 * k + 1) ^ 2 = K at *; omega
    · simp only [Prod.mk.injEq, true_and]
      generalize (2 * k + 1) ^ 2 = K at *; omega

/-- `A(D) = 2·Σ_{k ∈ K} H((D − 5(2k + 1)²)/2)` (the odd `m = ±(2k + 1)`). -/
lemma n77_rr_taA_eq (D : ℕ) :
    n72_taA D = 2 * ∑ k ∈ n77_rr_K D, hurwitzH ((D - 5 * (2 * k + 1) ^ 2) / 2) := by
  rw [n72_taA, ← sum_filter_add_sum_filter_not _ (fun m : ℤ ↦ 0 < m), two_mul]
  congr 1
  · refine sum_nbij' (fun m ↦ (m.toNat - 1) / 2) (fun k ↦ ((2 * k + 1 : ℕ) : ℤ))
      (fun m hm ↦ ?_) (fun k hk ↦ ?_) (fun m hm ↦ ?_) (fun k hk ↦ ?_) (fun m hm ↦ ?_)
    · simp only [n72_taYs, Finset.mem_filter, Finset.mem_Icc] at hm
      simp only [n77_rr_K, Finset.mem_filter, Finset.mem_range]
      obtain ⟨⟨⟨-, h2⟩, h3, h4, h5⟩, h6⟩ := hm
      have hn : m.natAbs = 2 * ((m.toNat - 1) / 2) + 1 := by omega
      rw [← hn]; exact ⟨by omega, h4, h5⟩
    · simp only [n77_rr_K, Finset.mem_filter, Finset.mem_range] at hk
      simp only [n72_taYs, Finset.mem_filter, Finset.mem_Icc, Int.natAbs_natCast]
      have : 2 * k + 1 ≤ (2 * k + 1) ^ 2 := by nlinarith
      exact ⟨⟨⟨by omega, by omega⟩, by omega, hk.2.1, hk.2.2⟩, by omega⟩
    · simp only [n72_taYs, Finset.mem_filter, Finset.mem_Icc] at hm
      omega
    · omega
    · simp only [n72_taYs, Finset.mem_filter, Finset.mem_Icc] at hm
      have hn : m.natAbs = 2 * ((m.toNat - 1) / 2) + 1 := by omega
      rw [hn]
  · refine sum_nbij' (fun m ↦ ((-m).toNat - 1) / 2) (fun k ↦ -((2 * k + 1 : ℕ) : ℤ))
      (fun m hm ↦ ?_) (fun k hk ↦ ?_) (fun m hm ↦ ?_) (fun k hk ↦ ?_) (fun m hm ↦ ?_)
    · simp only [n72_taYs, Finset.mem_filter, Finset.mem_Icc] at hm
      simp only [n77_rr_K, Finset.mem_filter, Finset.mem_range]
      obtain ⟨⟨⟨h1, -⟩, h3, h4, h5⟩, h6⟩ := hm
      have hn : m.natAbs = 2 * (((-m).toNat - 1) / 2) + 1 := by omega
      rw [← hn]; exact ⟨by omega, h4, h5⟩
    · simp only [n77_rr_K, Finset.mem_filter, Finset.mem_range] at hk
      simp only [n72_taYs, Finset.mem_filter, Finset.mem_Icc, Int.natAbs_neg,
        Int.natAbs_natCast]
      have : 2 * k + 1 ≤ (2 * k + 1) ^ 2 := by nlinarith
      exact ⟨⟨⟨by omega, by omega⟩, by omega, hk.2.1, hk.2.2⟩, by omega⟩
    · simp only [n72_taYs, Finset.mem_filter, Finset.mem_Icc] at hm
      omega
    · omega
    · simp only [n72_taYs, Finset.mem_filter, Finset.mem_Icc] at hm
      have hn : m.natAbs = 2 * (((-m).toNat - 1) / 2) + 1 := by omega
      rw [hn]

/-- **The Sturm coefficients of `G₁₀` for every `D ≥ 1`**: `c_D(π_hol G₁₀) = holProjCoeff G₁₀ D`
is half the `D`-th coefficient `A(D) − C(D)/480` of `Φ = θ₂(20τ)Ĥ(2τ) − N̂/480`. -/
theorem n77_rr_coeff_all {D : ℕ} (hD : 0 < D) :
    holProjCoeff n77_rr_G10 D = (((n72_taA D - n72_taC D / 480) / 2 : ℚ) : ℂ) := by
  have hint : ∀ i, Integrable (n77_rr_F D i) (volume.restrict (Ioi 0)) :=
    fun i ↦ (n77_rr_F_int hD i).1
  have hsum : Summable fun i ↦ ∫ v, ‖n77_rr_F D i v‖ ∂(volume.restrict (Ioi 0)) := by
    refine ((n77_rr_summable_val_all hD).div_const (4 * π * D)).congr fun i ↦ ?_
    have := (n77_rr_F_int hD i).2.2
    field_simp
    linarith
  have hv : holProjCoeff n77_rr_G10 D = ∑' i, n77_rr_val D i := by
    unfold holProjCoeff
    rw [setIntegral_congr_fun measurableSet_Ioi (fun v hv ↦ n77_rr_fourier_mul D hv),
      ← integral_tsum_of_summable_integral_norm hint hsum, ← tsum_mul_left]
    exact tsum_congr fun i ↦ (n77_rr_F_int hD i).2.1
  have hsv := (n77_rr_summable_val_all hD).of_norm
  rw [hv, Summable.tsum_sum (f := n77_rr_val D) (hsv.comp_injective Sum.inl_injective)
    (hsv.comp_injective Sum.inr_injective), n77_rr_sum_inl_K]
  simp_rw [n77_rr_val_inr_all]
  have hh := (n77_rr_hasSum_half_all hD).tsum_eq
  simp only [Function.comp_apply] at hh
  rw [← Int.cast_sum] at hh
  rw [← Complex.ofReal_tsum, hh, n77_rr_taA_eq, n77_rr_taC_eq]
  generalize ∑ x ∈ n77_rr_E D, (5 * x.1 - 3 * |x.2|) = S
  push_cast
  ring

/-! ### The Sturm series of `G₁₀` is `Φ/2` -/

lemma n77_rr_coeff_zero : n72_taA 0 - n72_taC 0 / 480 = 0 := by
  have hE : n77_rr_E 0 = ∅ := by
    ext p; simp [n77_rr_E]
  have hY : n72_taYs 0 = ∅ := by
    ext m; simp [n72_taYs]; omega
  rw [n77_rr_taC_eq, hE, n72_taA, hY]
  simp

/-- The Sturm series `Σ_{D≥1} c_D(π_hol G₁₀) q^D` of `G₁₀`. -/
def n77_rr_Fproj (τ : ℂ) : ℂ :=
  ∑' D : ℕ, (if D = 0 then 0 else holProjCoeff n77_rr_G10 D) * cexp (2 * π * I * τ * D)

/-- **The Sturm series of `G₁₀` is `Φ/2`**: `Σ_{D≥1} c_D q^D` converges on `ℍ` to
`(θ₂(20τ)Ĥ(2τ) − N̂(τ)/480)/2`, the holomorphic Vignéras completion of `MockTheta.N72Vig10`. -/
theorem n77_rr_hasSum_proj {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun D : ℕ ↦ (if D = 0 then 0 else holProjCoeff n77_rr_G10 D) *
      cexp (2 * π * I * τ * D)) ((n72_taTh τ * zagierHat (2 * τ) - n72_taN τ / 480) / 2) := by
  convert (n72_ta_hasSum hτ).div_const 2 using 1
  funext D
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · rw [n77_rr_coeff_zero]; simp
  · rw [if_neg hD.ne', n77_rr_coeff_all hD]
    push_cast
    ring

/-- **The law of the Sturm series**: for `γ = (a b; c d) ∈ SL₂(ℤ)` with `160 ∣ c`,
`F(γτ) = (10 / d)·(cτ + d)²·F(τ)`, `F = Σ_{D≥1} c_D(π_hol G₁₀) q^D`. -/
theorem n77_rr_Fproj_moebius {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : 160 ∣ c)
    {τ : ℂ} (hτ : 0 < τ.im) :
    n77_rr_Fproj ((a * τ + b) / (c * τ + d)) =
      moebChi 10 1 d * (c * τ + d) ^ 2 * n77_rr_Fproj τ := by
  have hw := im_moebius_pos hdet hτ
  rw [n77_rr_Fproj, n77_rr_Fproj, (n77_rr_hasSum_proj hw).tsum_eq, (n77_rr_hasSum_proj hτ).tsum_eq,
    n72_taThZ_moebius hdet hc hτ, n72_taN_moebius hdet hc τ hτ]
  ring

/-- **v247 Theorem 270 with the Vignéras completion**: (1) and (2) as in `n77_rr_theorem270`
(`3c_D = n25_F10 D` for `D ≡ 3 (mod 8)`, with Sturm's coefficient
formula `c_D = holProjCoeff G₁₀ D`, and the congruences); moreover for every `D ≥ 1`,
`c_D = (A(D) − C(D)/480)/2`, the series `F = Σ_{D≥1} c_D q^D` converges on `ℍ` to the
holomorphic function `(θ₂(20τ)Ĥ(2τ) − N̂(τ)/480)/2`, and `F(γτ) = (10 / d)(cτ + d)²F(τ)` for
`160 ∣ c`.

Scope: `c_D(F₁₀)` is Sturm's coefficient formula `holProjCoeff` of `G₁₀ = ½θ₂(20τ)Ĥ(2τ)`;
`N̂` is the `ℚ(√10)` Vignéras completion `N72.n72_taN`. Not formalised: the law on `Γ₀(80)` for
`F` (only `160 ∣ c`; `G₁₀` itself has the law for `80 ∣ c`, `n77_rr_G10_moebius`), and the growth
at the cusps that would place `F` in Mathlib's `ModularForm` space.
[formalises: v247 Theorem 270 (1 and 2, F₁₀ holomorphic with χ₄₀ law at level 160)] -/
theorem n77_rr_theorem270_v :
    (∀ D : ℕ, D % 8 = 3 → 3 * holProjCoeff n77_rr_G10 D = (n25_F10 D : ℂ) ∧
      ∃ a b : ℤ, 3 * holProjCoeff n77_rr_G10 D = a ∧ Z4.z4_H3 D = b ∧ a ≡ b [ZMOD 2]) ∧
    (∀ D : ℕ, D % 8 = 3 → (D % 5 = 1 ∨ D % 5 = 4) →
      (∀ j m : ℤ, 5 * j ^ 2 - 2 * m ^ 2 ≠ (D : ℤ)) ∧ n25_e_F10non D = 0 ∧
        (2 : ℤ) ∣ n25_nh5 D ∧
        ∃ a h : ℤ, n25_e_F10hol D = a ∧ n25_H (D : ℤ) = h ∧ a ≡ h + n25_nh5 D [ZMOD 2]) ∧
    (∀ D : ℕ, 0 < D → holProjCoeff n77_rr_G10 D =
      (((n72_taA D - n72_taC D / 480) / 2 : ℚ) : ℂ)) ∧
    (∀ τ : ℂ, 0 < τ.im → HasSum (fun D : ℕ ↦ (if D = 0 then 0 else holProjCoeff n77_rr_G10 D) *
      cexp (2 * π * I * τ * D)) ((n72_taTh τ * zagierHat (2 * τ) - n72_taN τ / 480) / 2)) ∧
    (∀ a b c d : ℤ, a * d - b * c = 1 → 160 ∣ c → ∀ τ : ℂ, 0 < τ.im →
      n77_rr_Fproj ((a * τ + b) / (c * τ + d)) =
        moebChi 10 1 d * (c * τ + d) ^ 2 * n77_rr_Fproj τ) :=
  ⟨n77_rr_theorem270.1, n77_rr_theorem270.2, fun _ hD ↦ n77_rr_coeff_all hD,
    fun _ hτ ↦ n77_rr_hasSum_proj hτ, fun _ _ _ _ hdet hc _ hτ ↦ n77_rr_Fproj_moebius hdet hc hτ⟩

end MockTheta.N77
