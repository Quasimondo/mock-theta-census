module

public import Mathlib.Data.Int.Interval
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Half-reduced matrices of determinant `n`: an elementary count

For `N = [[a, b], [c, d]]` (a quadruple `(a, b, c, d)`, `Mat4`) of determinant `n ≥ 1` with
form `[c, d − a, −b]` half-reduced (`c ≥ 1`, `0 ≤ d − a ≤ c ≤ −b`), weighted by the angle
`χ⁻` of the half fundamental domain at its fixed point (`halfWeight`: `1/6` at `ρ²`, `1/4` at
`i`, `1/2` on the other edges), the weighted number is
`hrSum n = Σ_{qp = n, q < p} p + [n = m²](m/2 + 1/12)` (`hrSum_eq`).

This is Popa–Zagier's tessellation proof of the Kronecker–Hurwitz relation (*A combinatorial
refinement of the Kronecker–Hurwitz class number relation*), recast without geometry:

* `coneW_rec`: for all integers `a, b` and `c, d ≥ 1`, the cone weight `κ(N)` (`coneW`, a weighted
  indicator of `a − d + c ≥ 0`, `−b − c ≥ 0`) satisfies `κ(N) = w(N) + w(NS) + κ(NL) + κ(NR)`
  with `NS = [[b, −a], [d, −c]]`, `NL = N[[1,1],[0,1]]`, `NR = N[[1,0],[1,1]]`;
* `sum_tw_posSet`: summed over determinant `n`, `c, d ≥ 1`, the children cancel (`N ↦ NL`,
  `N ↦ NR` are bijections onto `c < d`, `c > d`), leaving the roots `c = d`;
* `hrSum_eq_split`, `sum_roots`, `sum_strips`: the half-reduced matrices with `d ≠ 0` are the
  `N`, `NS` of the telescoped sum, those with `d = 0` form a strip; both are evaluated over the
  factorisations `n = qp` (`n.divisorsAntidiagonal`).
-/

@[expose] public section

open Finset

namespace QSeries.ClassNumber

/-- The angle weight `χ⁻` of a half-reduced form `[A, B, C]` (`0 ≤ B ≤ A ≤ C`). -/
def halfWeight (A B C : ℤ) : ℚ :=
  if B = A ∧ A = C then 1 / 6 else if B = 0 ∧ A = C then 1 / 4 else
    if B = 0 ∨ B = A ∨ A = C then 1 / 2 else 1

/-- The weight of `N = [[a, b], [c, d]]`: `halfWeight` of its form `[c, d − a, −b]` if this is
half-reduced, else `0`. -/
def triW (a b c d : ℤ) : ℚ :=
  if 1 ≤ c ∧ 0 ≤ d - a ∧ d - a ≤ c ∧ c ≤ -b then halfWeight c (d - a) (-b) else 0

/-- The cone weight of `N = [[a, b], [c, d]]`: with `α = a − d + c`, `β = −b − c`, it is `0` if
`α < 0` or `β < 0`, `1/6` if `α = β = 0`, `1/2` if exactly one vanishes, `1` otherwise. -/
def coneW (a b c d : ℤ) : ℚ :=
  if a - d + c < 0 ∨ -b - c < 0 then 0 else if a - d + c = 0 ∧ -b - c = 0 then 1 / 6 else
    if a - d + c = 0 ∨ -b - c = 0 then 1 / 2 else 1

/-- **The local identity.** `κ(N) = w(N) + w(NS) + κ(NL) + κ(NR)` for `c, d ≥ 1`. -/
theorem coneW_rec (a b c d : ℤ) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    coneW a b c d = triW a b c d + triW b (-a) d (-c) + coneW a (a + b) c (c + d) +
      coneW (a + b) b (c + d) d := by
  unfold coneW triW halfWeight
  by_cases h0 : a - d + c < 0 ∨ -b - c < 0
  · simp (disch := omega) only [ite_eq_left, ite_eq_right]; norm_num
  rcases lt_trichotomy a d with h1 | h1 | h1 <;>
  rcases lt_trichotomy (-b - c) 0 with h2 | h2 | h2 <;>
  rcases lt_trichotomy (-b - c) d with h3 | h3 | h3 <;>
  rcases lt_trichotomy (-b - c) a with h4 | h4 | h4 <;>
  rcases lt_trichotomy (a - d + c) 0 with h5 | h5 | h5 <;>
  simp (disch := omega) only [ite_eq_left, ite_eq_right] <;> norm_num <;> omega

lemma coneW_ne_zero {a b c d : ℤ} (h : coneW a b c d ≠ 0) : 0 ≤ a - d + c ∧ 0 ≤ -b - c := by
  unfold coneW at h
  split_ifs at h <;> first | omega | norm_num at h

lemma triW_ne_zero {a b c d : ℤ} (h : triW a b c d ≠ 0) :
    1 ≤ c ∧ 0 ≤ d - a ∧ d - a ≤ c ∧ c ≤ -b := by
  unfold triW at h
  split_ifs at h with h1
  · exact h1
  · exact absurd rfl h

/-! ## Matrices as quadruples -/

/-- An integer matrix `N = [[a, b], [c, d]]` as the quadruple `(a, b, c, d)`. -/
abbrev Mat4 := ℤ × ℤ × ℤ × ℤ

/-- The determinant `ad − bc`. -/
def det4 (N : Mat4) : ℤ := N.1 * N.2.2.2 - N.2.1 * N.2.2.1

/-- `triW` of a quadruple. -/
def tw (N : Mat4) : ℚ := triW N.1 N.2.1 N.2.2.1 N.2.2.2

/-- `coneW` of a quadruple. -/
def cw (N : Mat4) : ℚ := coneW N.1 N.2.1 N.2.2.1 N.2.2.2

/-- `N ↦ NS = [[b, −a], [d, −c]]`. -/
def mS (N : Mat4) : Mat4 := (N.2.1, -N.1, N.2.2.2, -N.2.2.1)

/-- `N ↦ N [[1, 1], [0, 1]] = [[a, a + b], [c, c + d]]`. -/
def mL (N : Mat4) : Mat4 := (N.1, N.1 + N.2.1, N.2.2.1, N.2.2.1 + N.2.2.2)

/-- `N ↦ N [[1, 0], [1, 1]] = [[a + b, b], [c + d, d]]`. -/
def mR (N : Mat4) : Mat4 := (N.1 + N.2.1, N.2.1, N.2.2.1 + N.2.2.2, N.2.2.2)

/-- The box `[−K, K]⁴`. -/
def box (K : ℤ) : Finset Mat4 := Icc (-K) K ×ˢ Icc (-K) K ×ˢ Icc (-K) K ×ˢ Icc (-K) K

lemma mem_box {K : ℤ} {N : Mat4} : N ∈ box K ↔
    (-K ≤ N.1 ∧ N.1 ≤ K) ∧ (-K ≤ N.2.1 ∧ N.2.1 ≤ K) ∧ (-K ≤ N.2.2.1 ∧ N.2.2.1 ≤ K) ∧
      (-K ≤ N.2.2.2 ∧ N.2.2.2 ≤ K) := by
  simp [box, mem_product, mem_Icc]

/-- The matrices of determinant `n` in the box `[−3n, 3n]⁴`. -/
def matSet (n : ℕ) : Finset Mat4 := (box (3 * n)).filter fun N ↦ det4 N = n

/-- The matrices of `matSet n` with `c, d ≥ 1`. -/
def posSet (n : ℕ) : Finset Mat4 := (matSet n).filter fun N ↦ 1 ≤ N.2.2.1 ∧ 1 ≤ N.2.2.2

lemma mem_matSet {n : ℕ} {N : Mat4} : N ∈ matSet n ↔ N ∈ box (3 * n) ∧ det4 N = n := by
  rw [matSet, mem_filter]

lemma mem_posSet {n : ℕ} {N : Mat4} :
    N ∈ posSet n ↔ (N ∈ box (3 * n) ∧ det4 N = n) ∧ 1 ≤ N.2.2.1 ∧ 1 ≤ N.2.2.2 := by
  rw [posSet, mem_filter, mem_matSet]

/-- A matrix of determinant `n` with `c, d ≥ 1` in the cone `a − d + c ≥ 0`, `−b − c ≥ 0` lies
in the box `[−3n, 3n]⁴` (`n = αd + βc + c² − cd + d²`). -/
lemma cone_mem_box {n : ℕ} {a b c d : ℤ} (hdet : a * d - b * c = n) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hα : 0 ≤ a - d + c) (hβ : 0 ≤ -b - c) : (a, b, c, d) ∈ box (3 * n) := by
  set α := a - d + c with hα'
  set β := -b - c with hβ'
  have ha : a = α + d - c := by omega
  have hb : b = -β - c := by omega
  have e : (n : ℤ) = α * d + β * c + (c * c - c * d + d * d) := by
    rw [← hdet, ha, hb]; ring
  have h1 : 0 ≤ α * d := mul_nonneg hα (by omega)
  have h2 : 0 ≤ β * c := mul_nonneg hβ (by omega)
  have hq : 3 * (c * c) ≤ 4 * (c * c - c * d + d * d) := by nlinarith [sq_nonneg (2 * d - c)]
  have hq' : 3 * (d * d) ≤ 4 * (c * c - c * d + d * d) := by nlinarith [sq_nonneg (2 * c - d)]
  have hcc : c ≤ c * c := by nlinarith
  have hdd : d ≤ d * d := by nlinarith
  have hcn : c ≤ 2 * n := by nlinarith
  have hdn : d ≤ 2 * n := by nlinarith
  have hαn : α ≤ n := by nlinarith
  have hβn : β ≤ n := by nlinarith
  rw [mem_box]
  simp only
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> push_cast <;> omega

/-- `coneW` vanishes outside the box: if `cw N ≠ 0`, `det N = n`, `c, d ≥ 1`, then
`N ∈ posSet n`. -/
lemma mem_posSet_of_cw {n : ℕ} {N : Mat4} (hdet : det4 N = n) (hc : 1 ≤ N.2.2.1)
    (hd : 1 ≤ N.2.2.2) (h : cw N ≠ 0) : N ∈ posSet n := by
  obtain ⟨a, b, c, d⟩ := N
  obtain ⟨hα, hβ⟩ := coneW_ne_zero h
  exact mem_posSet.mpr ⟨⟨cone_mem_box hdet hc hd hα hβ, hdet⟩, hc, hd⟩

/-! ## Telescoping -/

lemma coneW_ne_zero_of {a b c d : ℤ} (h1 : 0 ≤ a - d + c) (h2 : 0 ≤ -b - c) :
    coneW a b c d ≠ 0 := by
  unfold coneW; split_ifs <;> first | omega | norm_num

/-- Summing the local identity `coneW_rec` over `posSet n`: the cone weights of the children
`NL`, `NR` cancel all cone weights except those of the roots `c = d`. -/
theorem sum_tw_posSet (n : ℕ) :
    ∑ N ∈ posSet n, (tw N + tw (mS N)) =
      ∑ N ∈ (posSet n).filter (fun N ↦ N.2.2.1 = N.2.2.2), cw N := by
  have hrec : ∑ N ∈ posSet n, cw N = ∑ N ∈ posSet n, (tw N + tw (mS N)) +
      ∑ N ∈ posSet n, cw (mL N) + ∑ N ∈ posSet n, cw (mR N) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun N hN ↦ ?_
    rw [mem_posSet] at hN
    exact coneW_rec _ _ _ _ hN.2.1 hN.2.2
  have hL : ∑ N ∈ posSet n, cw (mL N) =
      ∑ N ∈ (posSet n).filter (fun N ↦ N.2.2.1 < N.2.2.2), cw N := by
    refine sum_bij_ne_zero (fun N _ _ ↦ mL N) ?_ ?_ ?_ ?_
    · rintro ⟨a, b, c, d⟩ hN h
      try dsimp only [cw, tw, mL, mR] at h
      simp only [mem_posSet, det4] at hN
      rw [mem_filter]
      refine ⟨mem_posSet_of_cw ?_ ?_ ?_ h, ?_⟩ <;> simp only [mL, det4] <;>
        first | omega | (rw [← hN.1.2]; ring)
    · rintro ⟨a, b, c, d⟩ _ _ ⟨a', b', c', d'⟩ _ _ h
      simp only [mL, Prod.mk.injEq] at h
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨a, b, c, d⟩ hN h
      try dsimp only [cw, tw, mL, mR] at h
      simp only [mem_filter, mem_posSet, det4] at hN
      obtain ⟨hα, hβ⟩ := coneW_ne_zero h
      refine ⟨(a, b - a, c, d - c), ?_, ?_, ?_⟩
      · refine mem_posSet_of_cw ?_ (by simp only; omega) (by simp only; omega)
          (coneW_ne_zero_of (by dsimp only; omega) (by dsimp only; omega))
        simp only [det4]; rw [← hN.1.1.2]; ring
      · simpa [cw, mL] using h
      · simp [mL]
    · intro N _ _
      rfl
  have hR : ∑ N ∈ posSet n, cw (mR N) =
      ∑ N ∈ (posSet n).filter (fun N ↦ N.2.2.2 < N.2.2.1), cw N := by
    refine sum_bij_ne_zero (fun N _ _ ↦ mR N) ?_ ?_ ?_ ?_
    · rintro ⟨a, b, c, d⟩ hN h
      try dsimp only [cw, tw, mL, mR] at h
      simp only [mem_posSet, det4] at hN
      rw [mem_filter]
      refine ⟨mem_posSet_of_cw ?_ ?_ ?_ h, ?_⟩ <;> simp only [mR, det4] <;>
        first | omega | (rw [← hN.1.2]; ring)
    · rintro ⟨a, b, c, d⟩ _ _ ⟨a', b', c', d'⟩ _ _ h
      simp only [mR, Prod.mk.injEq] at h
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨a, b, c, d⟩ hN h
      try dsimp only [cw, tw, mL, mR] at h
      simp only [mem_filter, mem_posSet, det4] at hN
      obtain ⟨hα, hβ⟩ := coneW_ne_zero h
      refine ⟨(a - b, b, c - d, d), ?_, ?_, ?_⟩
      · refine mem_posSet_of_cw ?_ (by simp only; omega) (by simp only; omega)
          (coneW_ne_zero_of (by dsimp only; omega) (by dsimp only; omega))
        simp only [det4]; rw [← hN.1.1.2]; ring
      · simpa [cw, mR] using h
      · simp [mR]
    · intro N _ _
      rfl
  have hsplit : ∑ N ∈ posSet n, cw N =
      ∑ N ∈ (posSet n).filter (fun N ↦ N.2.2.1 < N.2.2.2), cw N +
      ∑ N ∈ (posSet n).filter (fun N ↦ N.2.2.1 = N.2.2.2), cw N +
      ∑ N ∈ (posSet n).filter (fun N ↦ N.2.2.2 < N.2.2.1), cw N := by
    rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun N _ ↦ by split_ifs <;> first | omega | simp
  linarith

/-! ## Splitting the half-reduced matrices by the sign of `d` -/

/-- The weighted number of half-reduced matrices of determinant `n`. -/
def hrSum (n : ℕ) : ℚ := ∑ N ∈ matSet n, tw N

/-- The half-reduced matrices with `d ≥ 1` and those with `d ≤ −1` (via `N ↦ NS⁻¹`) together
give `Σ_{posSet} (w(N) + w(NS))`; the rest is the strip `d = 0`. -/
theorem hrSum_eq_split (n : ℕ) :
    hrSum n = ∑ N ∈ posSet n, (tw N + tw (mS N)) +
      ∑ N ∈ (matSet n).filter (fun N ↦ N.2.2.2 = 0), tw N := by
  have e : hrSum n = ∑ N ∈ (matSet n).filter (fun N ↦ 1 ≤ N.2.2.2), tw N +
      ∑ N ∈ (matSet n).filter (fun N ↦ N.2.2.2 = 0), tw N +
      ∑ N ∈ (matSet n).filter (fun N ↦ N.2.2.2 < 0), tw N := by
    rw [hrSum, sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun N _ ↦ by split_ifs <;> first | omega | simp
  have h1 : ∑ N ∈ (matSet n).filter (fun N ↦ 1 ≤ N.2.2.2), tw N = ∑ N ∈ posSet n, tw N := by
    symm
    refine sum_subset (fun N hN ↦ ?_) (fun N hN hN' ↦ ?_)
    · rw [mem_posSet] at hN; rw [mem_filter, mem_matSet]; exact ⟨hN.1, hN.2.2⟩
    · rw [mem_posSet] at hN'; rw [mem_filter, mem_matSet] at hN
      by_contra h
      exact hN' ⟨hN.1, (triW_ne_zero h).1, hN.2⟩
  have h2 : ∑ N ∈ (matSet n).filter (fun N ↦ N.2.2.2 < 0), tw N =
      ∑ N ∈ posSet n, tw (mS N) := by
    refine sum_bij_ne_zero (fun N _ _ ↦ (-N.2.1, N.1, -N.2.2.2, N.2.2.1)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b, c, d⟩ hN h
      try dsimp only [cw, tw, mL, mR] at h
      have hc := (triW_ne_zero h).1
      simp only [mem_filter, mem_matSet, mem_box, det4] at hN
      simp only [mem_posSet, mem_box, det4]
      refine ⟨⟨by omega, by rw [← hN.1.2]; ring⟩, by omega, hc⟩
    · rintro ⟨a, b, c, d⟩ _ _ ⟨a', b', c', d'⟩ _ _ h
      simp only [Prod.mk.injEq] at h
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨a, b, c, d⟩ hN h
      try dsimp only [cw, tw, mL, mR] at h
      simp only [mem_posSet, mem_box, det4] at hN
      refine ⟨mS (a, b, c, d), ?_, ?_, ?_⟩
      · rw [mem_filter, mem_matSet, mem_box]
        dsimp only [mS, det4]
        refine ⟨⟨by omega, by rw [← hN.1.2]; ring⟩, by omega⟩
      · simpa [tw, mS] using h
      · simp [mS]
    · rintro ⟨a, b, c, d⟩ _ _
      simp [tw, mS]
  rw [e, h1, h2, sum_add_distrib]
  ring

/-! ## Evaluation of the roots and of the strip -/

/-- `Σ_{lo ≤ a ≤ hi} f(a) = f(lo) + f(hi) + Σ_{lo < a < hi} f(a)` for `lo < hi`. -/
lemma sum_Icc_ends (f : ℤ → ℚ) {lo hi : ℤ} (h : lo < hi) :
    ∑ a ∈ Icc lo hi, f a = f lo + f hi + ∑ a ∈ Ioo lo hi, f a := by
  rw [Icc_eq_cons_Ioc h.le, sum_cons, Ioc_eq_cons_Ioo h, sum_cons]
  ring

/-- A sum of a constant over `lo < a < hi`. -/
lemma sum_Ioo_const (f : ℤ → ℚ) {lo hi : ℤ} (h : lo < hi) (v : ℚ)
    (hf : ∀ a, lo < a → a < hi → f a = v) :
    ∑ a ∈ Ioo lo hi, f a = (hi - lo - 1 : ℤ) * v := by
  rw [sum_congr rfl fun a ha ↦ hf a (mem_Ioo.mp ha).1 (mem_Ioo.mp ha).2, sum_const,
    Int.card_Ioo, nsmul_eq_mul]
  congr 1
  have : (0 : ℤ) ≤ hi - lo - 1 := by omega
  exact_mod_cast Int.toNat_of_nonneg this

/-- The root sum for `q·p = n`: `Σ_{0 ≤ a ≤ p − q} κ([[a, a − p], [q, q]])`. -/
def rootVal (q p : ℕ) : ℚ := if q < p then (p : ℚ) - q else if q = p then 1 / 6 else 0

/-- The strip sum for `q·p = n`: `Σ_{−q ≤ a ≤ 0} w([[a, −p], [q, 0]])`. -/
def stripVal (q p : ℕ) : ℚ := if q < p then (q : ℚ) else if q = p then q / 2 - 1 / 12 else 0

lemma sum_root (q p : ℕ) :
    ∑ a ∈ Icc (0 : ℤ) (p - q), coneW a (a - p) q q = rootVal q p := by
  unfold rootVal
  rcases lt_trichotomy q p with h | h | h
  · rw [if_pos h, sum_Icc_ends _ (by omega),
      sum_Ioo_const _ (by omega) 1 fun a h1 h2 ↦ by
        unfold coneW; split_ifs <;> first | omega | norm_num]
    unfold coneW
    simp (disch := omega) only [ite_eq_left, ite_eq_right]
    push_cast; ring
  · subst h
    simp [coneW]
  · rw [if_neg (by omega), if_neg (by omega), Icc_eq_empty (by omega), sum_empty]

lemma sum_strip (q p : ℕ) (hq : 1 ≤ q) :
    ∑ a ∈ Icc (-(q : ℤ)) 0, triW a (-p) q 0 = stripVal q p := by
  unfold stripVal
  rcases lt_trichotomy q p with h | h | h
  · rw [if_pos h, sum_Icc_ends _ (by omega),
      sum_Ioo_const _ (by omega) 1 fun a h1 h2 ↦ by
        unfold triW halfWeight; split_ifs <;> first | omega | norm_num]
    unfold triW halfWeight
    simp (disch := omega) only [ite_eq_left, ite_eq_right]
    push_cast; ring
  · subst h
    rw [if_neg (lt_irrefl _), if_pos rfl, sum_Icc_ends _ (by omega),
      sum_Ioo_const _ (by omega) (1 / 2) fun a h1 h2 ↦ by
        unfold triW halfWeight; split_ifs <;> first | omega | norm_num]
    unfold triW halfWeight
    simp (disch := omega) only [ite_eq_left, ite_eq_right]
    push_cast; ring
  · rw [if_neg (by omega), if_neg (by omega)]
    refine sum_eq_zero fun a _ ↦ ?_
    unfold triW; rw [if_neg (by omega)]

/-- The root matrices `[[a, b], [q, q]]` (`q(a − b) = n`) contribute `Σ_{qp = n} rootVal q p`. -/
theorem sum_roots (n : ℕ) (hn : 0 < n) :
    ∑ N ∈ (posSet n).filter (fun N ↦ N.2.2.1 = N.2.2.2), cw N =
      ∑ x ∈ n.divisorsAntidiagonal, rootVal x.1 x.2 := by
  have hR : ∑ x ∈ n.divisorsAntidiagonal, rootVal x.1 x.2 = ∑ x ∈ n.divisorsAntidiagonal,
      ∑ a ∈ Icc (0 : ℤ) (x.2 - x.1), coneW a (a - x.2) x.1 x.1 :=
    sum_congr rfl fun x _ ↦ (sum_root x.1 x.2).symm
  rw [hR, sum_sigma']
  refine sum_bij_ne_zero (fun N _ _ ↦ ⟨(N.2.2.1.toNat, (N.1 - N.2.1).toNat), N.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨a, b, c, d⟩ hN h
    have h' : coneW a b c d ≠ 0 := h
    obtain ⟨hα, hβ⟩ := coneW_ne_zero h'
    rw [mem_filter, mem_posSet] at hN
    simp only [det4] at hN
    obtain ⟨⟨-, hdet⟩, hc, hd⟩ := hN.1
    have hcd : c = d := hN.2
    subst hcd
    have hab : 1 ≤ a - b := by
      by_contra h0
      have : c * (a - b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      have : (0 : ℤ) < n := by exact_mod_cast hn
      nlinarith
    rw [mem_sigma, Nat.mem_divisorsAntidiagonal, mem_Icc]
    refine ⟨⟨?_, hn.ne'⟩, ?_, ?_⟩
    · have : ((c.toNat * (a - b).toNat : ℕ) : ℤ) = n := by
        push_cast
        rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega), ← hdet]; ring
      exact_mod_cast this
    · dsimp only; omega
    · dsimp only; omega
  · rintro ⟨a, b, c, d⟩ hN _ ⟨a', b', c', d'⟩ hN' _ h
    rw [mem_filter, mem_posSet] at hN hN'
    simp only [Sigma.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h3' : a = a' := eq_of_heq h3
    simp only [det4] at hN hN'
    obtain ⟨⟨⟨-, e1⟩, hc, -⟩, hcd⟩ := hN
    obtain ⟨⟨⟨-, e2⟩, hc', -⟩, hcd'⟩ := hN'
    have hcc : c = c' := by omega
    subst hcc hcd hcd' h3'
    have hbb : c * (b' - b) = 0 := by linarith
    rcases mul_eq_zero.mp hbb with h0 | h0
    · omega
    · have : b' = b := by linarith
      rw [this]
  · rintro ⟨⟨q, p⟩, a⟩ hx h
    rw [mem_sigma, Nat.mem_divisorsAntidiagonal, mem_Icc] at hx
    dsimp only at hx
    obtain ⟨⟨hqp, -⟩, ha0, ha1⟩ := hx
    have hq : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · subst h0; simp at hqp; omega
      · exact h0
    refine ⟨(a, a - p, q, q), ?_, ?_, ?_⟩
    · rw [mem_filter]
      refine ⟨mem_posSet_of_cw ?_ (by simp only; omega) (by simp only; omega) h, rfl⟩
      simp only [det4]
      rw [← hqp]; push_cast; ring
    · exact h
    · simp only [Sigma.mk.injEq, Prod.mk.injEq]
      refine ⟨⟨by simp, by simp⟩, heq_of_eq rfl⟩
  · rintro ⟨a, b, c, d⟩ hN h
    rw [mem_filter, mem_posSet] at hN
    simp only [det4] at hN
    obtain ⟨⟨-, hdet⟩, hc, hd⟩ := hN.1
    have hcd : c = d := hN.2
    subst hcd
    have hab : 0 ≤ a - b := by
      by_contra h0
      have : c * (a - b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      have : (0 : ℤ) < n := by exact_mod_cast hn
      nlinarith
    simp only [cw, Int.toNat_of_nonneg hab, Int.toNat_of_nonneg (show 0 ≤ c by omega)]
    congr 1
    ring

/-- The strip matrices `[[a, −p], [q, 0]]` (`qp = n`) contribute `Σ_{qp = n} stripVal q p`. -/
theorem sum_strips (n : ℕ) (hn : 0 < n) :
    ∑ N ∈ (matSet n).filter (fun N ↦ N.2.2.2 = 0), tw N =
      ∑ x ∈ n.divisorsAntidiagonal, stripVal x.1 x.2 := by
  have hq1 : ∀ x ∈ n.divisorsAntidiagonal, 1 ≤ x.1 := by
    intro x hx
    rw [Nat.mem_divisorsAntidiagonal] at hx
    rcases Nat.eq_zero_or_pos x.1 with h0 | h0
    · rw [h0] at hx; simp at hx; omega
    · exact h0
  have hS : ∑ x ∈ n.divisorsAntidiagonal, stripVal x.1 x.2 = ∑ x ∈ n.divisorsAntidiagonal,
      ∑ a ∈ Icc (-(x.1 : ℤ)) 0, triW a (-x.2) x.1 0 :=
    sum_congr rfl fun x hx ↦ (sum_strip x.1 x.2 (hq1 x hx)).symm
  rw [hS, sum_sigma']
  refine sum_bij_ne_zero (fun N _ _ ↦ ⟨(N.2.2.1.toNat, (-N.2.1).toNat), N.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨a, b, c, d⟩ hN h
    have h' : triW a b c d ≠ 0 := h
    obtain ⟨hc, h1, h2, h3⟩ := triW_ne_zero h'
    rw [mem_filter, mem_matSet] at hN
    simp only [det4] at hN
    obtain ⟨⟨-, hdet⟩, hd⟩ := hN
    subst hd
    rw [mem_sigma, Nat.mem_divisorsAntidiagonal, mem_Icc]
    refine ⟨⟨?_, hn.ne'⟩, ?_, ?_⟩
    · have : ((c.toNat * (-b).toNat : ℕ) : ℤ) = n := by
        push_cast
        rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega), ← hdet]; ring
      exact_mod_cast this
    · simp only at h1 h2 ⊢; omega
    · simp only at h1 ⊢; omega
  · rintro ⟨a, b, c, d⟩ hN h ⟨a', b', c', d'⟩ hN' h' he
    have k1 := triW_ne_zero (show triW a b c d ≠ 0 from h)
    have k2 := triW_ne_zero (show triW a' b' c' d' ≠ 0 from h')
    rw [mem_filter] at hN hN'
    simp only [Sigma.mk.injEq, Prod.mk.injEq] at he
    obtain ⟨⟨e1, e2⟩, e3⟩ := he
    have e3' : a = a' := eq_of_heq e3
    simp only at hN hN'
    simp only [Prod.mk.injEq]
    omega
  · rintro ⟨⟨q, p⟩, a⟩ hx h
    have hq := hq1 _ (mem_sigma.mp hx).1
    rw [mem_sigma, Nat.mem_divisorsAntidiagonal, mem_Icc] at hx
    dsimp only at hx
    obtain ⟨⟨hqp, -⟩, ha0, ha1⟩ := hx
    simp only at hq
    have hqn : q ≤ n := Nat.le_of_dvd hn ⟨p, hqp.symm⟩
    have hpn : p ≤ n := Nat.le_of_dvd hn ⟨q, by rw [← hqp]; ring⟩
    refine ⟨(a, -p, q, 0), ?_, ?_, ?_⟩
    · rw [mem_filter, mem_matSet, mem_box]
      simp only [det4]
      refine ⟨⟨?_, ?_⟩, by simp⟩
      · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> push_cast <;> omega
      · rw [← hqp]; push_cast; ring
    · exact h
    · simp only [Sigma.mk.injEq, Prod.mk.injEq]
      refine ⟨⟨by simp, by simp⟩, heq_of_eq rfl⟩
  · rintro ⟨a, b, c, d⟩ hN h
    have h' : triW a b c d ≠ 0 := h
    obtain ⟨hc, h1, h2, h3⟩ := triW_ne_zero h'
    rw [mem_filter] at hN
    obtain ⟨-, hd⟩ := hN
    subst hd
    simp only [tw, Int.toNat_of_nonneg (show 0 ≤ -b by omega),
      Int.toNat_of_nonneg (show 0 ≤ c by omega), neg_neg]

/-- The value per factorisation `n = qp`: `p` for `q < p`, `q/2 + 1/12` for `q = p`. -/
def gVal (q p : ℕ) : ℚ := if q < p then (p : ℚ) else if q = p then q / 2 + 1 / 12 else 0

/-- **The weighted number of half-reduced matrices.** For `n ≥ 1`,
`Σ_{N} χ⁻(N) = Σ_{qp = n} gVal q p = Σ_{qp = n, q < p} p + [n = m²](m/2 + 1/12)`. -/
theorem hrSum_eq (n : ℕ) (hn : 0 < n) :
    hrSum n = ∑ x ∈ n.divisorsAntidiagonal, gVal x.1 x.2 := by
  rw [hrSum_eq_split, sum_tw_posSet, sum_roots n hn, sum_strips n hn, ← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  unfold rootVal stripVal gVal
  split_ifs <;> first | omega | ring

end QSeries.ClassNumber
