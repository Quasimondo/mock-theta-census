module

public import MockTheta.IrrMaassSharp
public import MockTheta.IrrMockB2
public import MockTheta.IrrMockGDeg
import Mathlib.Tactic

/-!
# v243 Theorem 262, Step 2: the window divisors for `f` and `ω`

In the Padé coefficients `e_j`, `p_m` of v243 Lemma P328 (b) every term carries a block
`(c Q^a; Q)_L` of `L ≥ M` consecutive factors.

* For `f(q)` (`c = −q`, `Q = q`) the factors are `1 + q^{i+1}`; for even `d = 2r`,
  `Φ_d ∣ 1 + q^n` when `n ≡ r (mod d)`, so `g_M^{(f)} = ∏_{d ≤ M even} Φ_d^{⌊M/d⌋}` divides
  every block. Its degree is half that of `gZ2` (`φ(2p) = 2φ(p)` for even `p`), hence
  `deg g_M^{(f)} / M² → 1/6`.
* For `ω(q)` (`c = q³`, `Q = q²`) the factors are `1 − q^{2i+3}`; for odd `d`,
  `Φ_d ∣ 1 − q^{2i+3}` when `d ∣ 2i + 3`, a single class of `i` mod `d`, so
  `g_M^{(ω)} = ∏_{d ≤ M odd} Φ_d^{⌊M/d⌋} = gZp M` divides every block;
  `deg gZp / M² → 1/3` (`tendsto_gZp`).

Any `L ≥ M` consecutive integers contain at least `⌊M/d⌋` elements of a class mod `d`
(`sh_window`), and distinct cyclotomic polynomials are coprime (`qb_prod_dvd`).
-/

@[expose] public section

open Finset Polynomial Filter Topology Real

namespace MockTheta.V239

/-- The window divisor for `f`: `g_M^{(f)} = ∏_{d ≤ M even} Φ_d^{⌊M/d⌋}`. -/
noncomputable def gF (M : ℕ) : ℤ[X] :=
  ∏ d ∈ (Icc 1 M).filter Even, cyclotomic d ℤ ^ (M / d)

lemma gF_monic (M : ℕ) : (gF M).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ (cyclotomic.monic _ ℤ).pow _

/-- `2 deg g_M^{(f)} = deg gZ2`. -/
lemma win243_natDegree_gF (M : ℕ) : 2 * (gF M).natDegree = (gZ2 M).natDegree := by
  rw [gF, gZ2, natDegree_prod_of_monic _ _ fun _ _ ↦ (cyclotomic.monic _ ℤ).pow _,
    natDegree_prod_of_monic _ _ fun _ _ ↦ (cyclotomic.monic _ ℤ).pow _, mul_sum]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [natDegree_pow, natDegree_pow, natDegree_cyclotomic, natDegree_cyclotomic,
    Nat.totient_mul_of_dvd (even_iff_two_dvd.1 (mem_filter.1 hp).2)]
  ring

/-- `deg g_M^{(f)} / M² → 1/6`. [formalises: v243 Theorem 262 (f and ω, window divisors)] -/
theorem tendsto_gF :
    Tendsto (fun M : ℕ ↦ ((gF M).natDegree : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 (1 / 6)) := by
  have h := tendsto_gZ2.const_mul (1 / 2 : ℝ)
  rw [show (1 / 2 : ℝ) * (1 / 3) = 1 / 6 by norm_num] at h
  refine h.congr fun M ↦ ?_
  have e : 2 * ((gF M).natDegree : ℝ) = (gZ2 M).natDegree := by
    exact_mod_cast win243_natDegree_gF M
  rw [← e]; ring

theorem abs_log_gF_le {x : ℝ} (hx : |x| ≤ 1 / 2) (M : ℕ) :
    (gF M).eval₂ (Int.castRingHom ℝ) x ≠ 0 ∧
      |Real.log (abs ((gF M).eval₂ (Int.castRingHom ℝ) x))| ≤ 8 * M * (1 + Real.log M) :=
  gd_abs_log_le hx M _ (filter_subset _ _) id fun _ hp ↦ (mem_Icc.1 (mem_filter.1 hp).1).1

/-- At least `⌊M/d⌋` elements of a class mod `d` in `L ≥ M` consecutive integers. -/
lemma win243_count {a L M d e : ℕ} (hL : M ≤ L) :
    M / d ≤ (a + L + e) / d - (a + e) / d := by
  have h1 := Nat.div_add_div_le_add_div (x := a + e) (y := L) (z := d)
  have h2 : M / d ≤ L / d := Nat.div_le_div_right hL
  rw [show a + e + L = a + L + e by omega] at h1
  omega

/-- The block `(−q · q^a; q)_L = ∏_{i < L} (1 + q^{a+i+1})` of `f`. -/
lemma win243_apoch_f (a L : ℕ) : apoch (-(X : ℤ[X])) X a L =
    ∏ i ∈ range L, (fun n : ℕ ↦ 1 + (X : ℤ[X]) ^ (n + 1)) (a + i) := by
  unfold apoch
  exact prod_congr rfl fun i _ ↦ by ring

/-- The block `(q³ · q^{2a}; q²)_L = ∏_{i < L} (1 − q^{2(a+i)+3})` of `ω`. -/
lemma win243_apoch_w (a L : ℕ) : apoch ((X : ℤ[X]) ^ 3) (X ^ 2) a L =
    ∏ i ∈ range L, (fun n : ℕ ↦ 1 - (X : ℤ[X]) ^ (2 * n + 3)) (a + i) := by
  unfold apoch
  exact prod_congr rfl fun i _ ↦ by ring

/-- `Φ_d^{⌊M/d⌋}` divides the `f`-block, `d = 2r` even. -/
lemma win243_cyc_pow_dvd_f {r M a L : ℕ} (hr : 0 < r) (hL : M ≤ L) :
    cyclotomic (2 * r) ℤ ^ (M / (2 * r)) ∣ apoch (-(X : ℤ[X])) X a L := by
  rw [win243_apoch_f]
  refine (pow_dvd_pow _ (win243_count (a := a) (e := r) hL)).trans
    (sh_window (c := cyclotomic (2 * r) ℤ) (p := 2 * r) (e := r)
      (fun n : ℕ ↦ 1 + (X : ℤ[X]) ^ (n + 1)) (fun i hi ↦ ?_) L a)
  obtain ⟨k, hk⟩ := hi
  refine cyc_two_mul_dvd_one_add hr ⟨k - 1, ?_⟩
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · rw [h0, mul_zero] at hk; omega
  · obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    nlinarith [hk]

/-- `Φ_d^{⌊M/d⌋}` divides the `ω`-block, `d` odd. -/
lemma win243_cyc_pow_dvd_w {d M a L : ℕ} (hd : Odd d) (hL : M ≤ L) :
    cyclotomic d ℤ ^ (M / d) ∣ apoch ((X : ℤ[X]) ^ 3) (X ^ 2) a L := by
  rw [win243_apoch_w]
  refine (pow_dvd_pow _ (win243_count (a := a) (e := (d + 1) / 2) hL)).trans
    (sh_window (c := cyclotomic d ℤ) (p := d) (e := (d + 1) / 2)
      (fun n : ℕ ↦ 1 - (X : ℤ[X]) ^ (2 * n + 3)) (fun i hi ↦ ?_) L a)
  have h2 : d ∣ 2 * i + 3 := by
    obtain ⟨t, ht⟩ := hd
    obtain ⟨k, hk⟩ := hi
    have he : (d + 1) / 2 = t + 1 := by omega
    rw [he] at hk
    exact ⟨2 * k - 1, by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0, mul_zero] at hk; omega
      · rw [Nat.mul_sub, mul_one]
        have : d * (2 * k) = 2 * (d * k) := by ring
        omega⟩
  have := qb_cyc_dvd_X_pow_sub_one (d := d) h2
  rw [← neg_sub]
  exact dvd_neg.2 this

/-- **v243 Theorem 262, Step 2, `f`.** `g_M^{(f)} = ∏_{d ≤ M even} Φ_d^{⌊M/d⌋}` divides every
block `(c Q^a; Q)_L = ∏_{i < L} (1 + q^{a+i+1})` with `L ≥ M` (`c = −q`, `Q = q`).
[formalises: v243 Theorem 262 (f and ω, window divisors)] -/
theorem gF_dvd_apoch {M L : ℕ} (hL : M ≤ L) (a : ℕ) :
    gF M ∣ apoch (-(X : ℤ[X])) X a L := by
  refine qb_prod_dvd (e := id) (Set.injOn_id _) fun d hd ↦ ?_
  obtain ⟨h1, ⟨r, hr⟩⟩ := mem_filter.1 hd
  have h0 := (mem_Icc.1 h1).1
  rw [id, hr, ← two_mul]
  exact win243_cyc_pow_dvd_f (by omega) hL

/-- **v243 Theorem 262, Step 2, `ω`.** `g_M^{(ω)} = ∏_{d ≤ M odd} Φ_d^{⌊M/d⌋}` (`= gZp M`)
divides every block `(c Q^a; Q)_L = ∏_{i < L} (1 − q^{2(a+i)+3})` with `L ≥ M`
(`c = q³`, `Q = q²`). [formalises: v243 Theorem 262 (f and ω, window divisors)] -/
theorem gZp_dvd_apoch_w {M L : ℕ} (hL : M ≤ L) (a : ℕ) :
    gZp M ∣ apoch ((X : ℤ[X]) ^ 3) (X ^ 2) a L :=
  qb_prod_dvd (e := id) (Set.injOn_id _) fun _ hd ↦
    win243_cyc_pow_dvd_w (mem_filter.1 hd).2 hL

end MockTheta.V239
