module

public import MockTheta.N64DCor72b
public import MockTheta.N75QSigma
import Mathlib.Tactic

/-!
# v209 Observation M84 (b): `k = 1`, the coefficients of `u_{(1,1)}`, `u_{(2,1)}`, `u_{(3,1)}`

For `k = 1` (`p = 4`, `p′ = 3`) the coefficient `c(m) = Σ_{Q(r)=m} w(r)(−1)^{n+ν}` of
`u_{(α,1)} = U_a`, `a = (α/8, 1/6)` (`MockTheta.N64.n64_coeff`, the Fourier coefficient by
`n64_fourier`), at `m = D₀/192`, is half the integer `n64_cInt` over the box `|X|, |Y| ≤ s`
whenever `2|D₀| ≤ s²` (`n75_q_coeff_eq`), and half the integer `n75_q_cL`, the same sum taken row
by row with an integer square root (`n75_q_coeff_cL`). Cohen's `T(n)` is `n75_q_T` (from the
coefficients of `σ`, `σ*`), computed by `n75_q_Tc`. The three tables (`n ≡ 1 mod 6`, `n ≡ 1`,
`25 mod 48`, `|n| ≤ 960`; 400 coefficients) are checked by `decide +kernel`.
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section

namespace MockTheta.N75

open MockTheta.ZwegersS MockTheta.V209 MockTheta.N64

/-- With `2|D₀| ≤ s²`: `c(m) = n64_cInt/2` at `m = D₀/(16(2k + 1)(2k + 2))`. -/
lemma n75_q_coeff_eq {k : ℕ} {α β D₀ : ℤ} {s : ℕ} (hs : 2 * |D₀| ≤ (s : ℤ) * s) :
    n64_coeff k (ev k α β) ((D₀ : ℝ) / (16 * (2 * k + 1) * (2 * k + 2))) =
      (n64_cInt k (2 * α) (2 * β) D₀ s : ℂ) / 2 := by
  rw [n64_coeff]
  simp_rw [n64_term_eq]
  rw [tsum_eq_sum (s := n64_box k (2 * α) (2 * β) s) fun n hn ↦ by
    rw [show n64_cterm k (2 * α) (2 * β) D₀ n = 0 from by
      by_contra h; exact hn (n64_mem_box hs n h)]; simp]
  rw [← Finset.sum_div, ← Int.cast_sum, n64_cInt]

/-! ### One row `ν` of the lattice, by a square root -/

/-- The term at `X = t` of the row `ν`: `n64_cterm` at `n = (t − X₀)/16` if `16 ∣ t − X₀`. -/
def n75_q_pick (X₀ Y₀ D₀ ν t : ℤ) : ℤ :=
  if (t - X₀) % 16 = 0 then n64_cterm 1 X₀ Y₀ D₀ ((t - X₀) / 16, ν) else 0

/-- The row `ν` (`Y = Y₀ + 12ν`): `3X² = D₀ + 4Y²` has the solutions `X = ±r`,
`r = √((D₀ + 4Y²)/3)`, when this is an integer. -/
def n75_q_g (X₀ Y₀ D₀ ν : ℤ) : ℤ :=
  if (D₀ + 4 * (Y₀ + 12 * ν) ^ 2) % 3 = 0 ∧ Int.sqrt ((D₀ + 4 * (Y₀ + 12 * ν) ^ 2) / 3) *
      Int.sqrt ((D₀ + 4 * (Y₀ + 12 * ν) ^ 2) / 3) = (D₀ + 4 * (Y₀ + 12 * ν) ^ 2) / 3 then
    n75_q_pick X₀ Y₀ D₀ ν (Int.sqrt ((D₀ + 4 * (Y₀ + 12 * ν) ^ 2) / 3)) +
      if Int.sqrt ((D₀ + 4 * (Y₀ + 12 * ν) ^ 2) / 3) ≠ 0 then
        n75_q_pick X₀ Y₀ D₀ ν (-Int.sqrt ((D₀ + 4 * (Y₀ + 12 * ν) ^ 2) / 3)) else 0
  else 0

lemma n75_q_cterm_eq {X₀ Y₀ D₀ : ℤ} (n : ℤ × ℤ) (h : n64_cterm 1 X₀ Y₀ D₀ n ≠ 0) :
    3 * (X₀ + 16 * n.1) ^ 2 - 4 * (Y₀ + 12 * n.2) ^ 2 = D₀ := by
  unfold n64_cterm at h
  split_ifs at h with hD
  · push_cast at hD; linarith
  · exact absurd rfl h

lemma n75_q_tsum_single (X₀ t : ℤ) (f : ℤ → ℂ) :
    ∑' n1 : ℤ, (if X₀ + 16 * n1 = t then f n1 else 0) =
      if (t - X₀) % 16 = 0 then f ((t - X₀) / 16) else 0 := by
  split_ifs with h
  · rw [tsum_eq_single ((t - X₀) / 16) fun n1 hn ↦ ite_eq_right_iff.2 fun he ↦ absurd (by omega) hn]
    rw [ite_eq_left_iff.2 fun he ↦ absurd (by omega) he]
  · exact (tsum_congr fun n1 ↦ ite_eq_right_iff.2 fun he ↦ absurd (by omega) h).trans tsum_zero

lemma n75_q_summable_fin {f : ℤ → ℂ} (s : Finset ℤ) (h : ∀ n ∉ s, f n = 0) : Summable f :=
  summable_of_ne_finset_zero h

/-- The sum over a row is `n75_q_g`. -/
lemma n75_q_row (X₀ Y₀ D₀ ν : ℤ) :
    ∑' n1 : ℤ, (n64_cterm 1 X₀ Y₀ D₀ (n1, ν) : ℂ) = n75_q_g X₀ Y₀ D₀ ν := by
  set E := D₀ + 4 * (Y₀ + 12 * ν) ^ 2 with hE
  have hsol : ∀ n1, n64_cterm 1 X₀ Y₀ D₀ (n1, ν) ≠ 0 →
      E % 3 = 0 ∧ E / 3 = (X₀ + 16 * n1) ^ 2 := by
    intro n1 h
    have := n75_q_cterm_eq (n1, ν) h
    simp only at this
    constructor <;> omega
  unfold n75_q_g
  rw [← hE]
  split_ifs with hg hr
  · set r := Int.sqrt (E / 3)
    have hr0 : 0 ≤ r := Int.sqrt_nonneg _
    have hdec : ∀ n1 : ℤ, (n64_cterm 1 X₀ Y₀ D₀ (n1, ν) : ℂ) =
        (if X₀ + 16 * n1 = r then (n64_cterm 1 X₀ Y₀ D₀ (n1, ν) : ℂ) else 0) +
        (if X₀ + 16 * n1 = -r then (n64_cterm 1 X₀ Y₀ D₀ (n1, ν) : ℂ) else 0) := by
      intro n1
      by_cases hc : n64_cterm 1 X₀ Y₀ D₀ (n1, ν) = 0
      · simp [hc]
      obtain ⟨-, hX⟩ := hsol n1 hc
      have hsq : (X₀ + 16 * n1) ^ 2 = r ^ 2 := by rw [← hX, ← hg.2]; ring
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h1 | h1
      · rw [if_pos h1, if_neg (by omega)]; ring
      · rw [if_neg (by omega), if_pos h1]; ring
    have hs1 : Summable fun n1 : ℤ ↦
        (if X₀ + 16 * n1 = r then (n64_cterm 1 X₀ Y₀ D₀ (n1, ν) : ℂ) else 0) :=
      n75_q_summable_fin {(r - X₀) / 16} fun n hn ↦ ite_eq_right_iff.2 fun he ↦
        absurd (Finset.mem_singleton.2 (by omega)) hn
    have hs2 : Summable fun n1 : ℤ ↦
        (if X₀ + 16 * n1 = -r then (n64_cterm 1 X₀ Y₀ D₀ (n1, ν) : ℂ) else 0) :=
      n75_q_summable_fin {(-r - X₀) / 16} fun n hn ↦ ite_eq_right_iff.2 fun he ↦
        absurd (Finset.mem_singleton.2 (by omega)) hn
    rw [tsum_congr hdec, hs1.tsum_add hs2, n75_q_tsum_single, n75_q_tsum_single, n75_q_pick,
      n75_q_pick]
    push_cast
    rfl
  · have hr' : Int.sqrt (E / 3) = 0 := by simpa using hr
    have h0 : E / 3 = 0 := by rw [← hg.2, hr', mul_zero]
    have hdec : ∀ n1 : ℤ, (n64_cterm 1 X₀ Y₀ D₀ (n1, ν) : ℂ) =
        (if X₀ + 16 * n1 = Int.sqrt (E / 3) then (n64_cterm 1 X₀ Y₀ D₀ (n1, ν) : ℂ) else 0) := by
      intro n1
      by_cases hc : n64_cterm 1 X₀ Y₀ D₀ (n1, ν) = 0
      · simp [hc]
      obtain ⟨-, hX⟩ := hsol n1 hc
      have hsq : (X₀ + 16 * n1) ^ 2 = 0 := by rw [← hX, h0]
      rw [hr', if_pos (pow_eq_zero_iff two_ne_zero |>.1 hsq)]
    rw [tsum_congr hdec, n75_q_tsum_single, n75_q_pick]
    push_cast
    simp
  · rw [Int.cast_zero]
    refine (tsum_congr fun n1 ↦ ?_).trans tsum_zero
    by_contra hc
    have hc' : n64_cterm 1 X₀ Y₀ D₀ (n1, ν) ≠ 0 := fun h0 ↦ hc (by rw [h0]; simp)
    obtain ⟨h3, hX⟩ := hsol n1 hc'
    apply hg
    refine ⟨h3, ?_⟩
    rw [hX, sq, Int.sqrt_eq, Int.natAbs_mul_self']

/-- The coefficient as a sum over the rows `|ν| ≤ B`. -/
def n75_q_cL (X₀ Y₀ D₀ : ℤ) (B : ℕ) : ℤ :=
  ((List.range (2 * B + 1)).map fun i : ℕ ↦ n75_q_g X₀ Y₀ D₀ (-(B : ℤ) + (i : ℤ))).sum

lemma n75_q_list_sumZ (m : ℕ) (f : ℕ → ℤ) :
    ((List.range m).map f).sum = ∑ i ∈ range m, f i := n75_q_list_sum m f

/-- With `2|D₀| ≤ s²` and `B = (s + |2β|)/12`: `c(D₀/192) = n75_q_cL/2` (`k = 1`). -/
lemma n75_q_coeff_cL {α β D₀ : ℤ} {s B : ℕ} (hs : 2 * |D₀| ≤ (s : ℤ) * s)
    (hB : (B : ℤ) = (s + |2 * β|) / 12) :
    n64_coeff 1 (ev 1 α β) ((D₀ : ℝ) / (16 * (2 * (1 : ℕ) + 1) * (2 * (1 : ℕ) + 2))) =
      (n75_q_cL (2 * α) (2 * β) D₀ B : ℂ) / 2 := by
  rw [n64_coeff]
  simp_rw [n64_term_eq]
  rw [tsum_div_const]
  congr 1
  set f : ℤ × ℤ → ℂ := fun n ↦ (n64_cterm 1 (2 * α) (2 * β) D₀ n : ℂ)
  have hbox : ∀ n, f n ≠ 0 → n ∈ n64_box 1 (2 * α) (2 * β) s := fun n hn ↦
    n64_mem_box hs n fun h0 ↦ hn (by simp [f, h0])
  have hsum : Summable f := summable_of_ne_finset_zero fun n hn ↦ by
    by_contra h; exact hn (hbox n h)
  have hν : ∀ n, f n ≠ 0 → -(B : ℤ) ≤ n.2 ∧ n.2 ≤ B := by
    intro n hn
    have := hbox n hn
    rw [n64_box, mem_product, mem_Icc, mem_Icc] at this
    rw [hB]; push_cast at this ⊢; omega
  change ∑' n, f n = _
  have hs' : Summable fun c ↦ f (Equiv.prodComm ℤ ℤ c) := hsum.comp_injective (Equiv.injective _)
  rw [← (Equiv.prodComm ℤ ℤ).tsum_eq f, hs'.tsum_prod' fun ν ↦
    hs'.comp_injective (fun a b h ↦ (Prod.ext_iff.1 h).2)]
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, f]
  simp_rw [n75_q_row]
  have hzero : ∀ ν ∉ Finset.Icc (-(B : ℤ)) B, (n75_q_g (2 * α) (2 * β) D₀ ν : ℂ) = 0 := by
    intro ν hν'
    rw [← n75_q_row]
    refine (tsum_congr fun n1 ↦ ?_).trans tsum_zero
    by_contra hc
    exact hν' (Finset.mem_Icc.2 (hν (n1, ν) hc))
  rw [tsum_eq_sum hzero, Int.Icc_eq_finset_map, Finset.sum_map, n75_q_cL, n75_q_list_sumZ]
  push_cast
  refine Finset.sum_congr (by congr 1; omega) fun i _ ↦ ?_
  simp

/-- `χ(n) = 1` for `n ≡ 1, 25 (mod 96)`, `−1` otherwise. -/
def n75_q_chi (n : ℤ) : ℤ := if n % 96 = 1 ∨ n % 96 = 25 then 1 else -1

/-- A box size with `2|D| ≤ s²`. -/
def n75_q_bs (D : ℤ) : ℕ := Nat.sqrt (2 * D.natAbs) + 1

/-- The check of one coefficient: `2|D₀| ≤ s²` and `n75_q_cL = t` (`Y₀ = 2`, `B = (s + 2)/12`). -/
def n75_q_chk (X₀ D₀ t : ℤ) : Bool :=
  decide (2 * |D₀| ≤ (n75_q_bs D₀ : ℤ) * n75_q_bs D₀) &&
    decide (n75_q_cL X₀ 2 D₀ ((n75_q_bs D₀ + 2) / 12) = t)

/-- `u_{(2,1)}`: `2c(n/6) = 2T(n)` for `n ≡ 1 (mod 6)`, `|n| ≤ 960`. -/
def n75_q_tab21 : Bool := (List.range 320).all fun j ↦
  n75_q_chk 4 (32 * (-959 + 6 * (j : ℤ))) (2 * n75_q_Tc 40 (-959 + 6 * (j : ℤ)))

/-- `u_{(1,1)}`: `2c(−n/48) = χ(n)T(n)` for `n ≡ 1 (mod 48)`, `|n| ≤ 960`. -/
def n75_q_tab11 : Bool := (List.range 40).all fun j ↦
  n75_q_chk 2 (-4 * (-959 + 48 * (j : ℤ)))
    (n75_q_chi (-959 + 48 * (j : ℤ)) * n75_q_Tc 40 (-959 + 48 * (j : ℤ)))

/-- `u_{(3,1)}`: `2c(−n/48) = χ(n)T(n)` for `n ≡ 25 (mod 48)`, `|n| ≤ 960`. -/
def n75_q_tab31 : Bool := (List.range 40).all fun j ↦
  n75_q_chk 6 (-4 * (-935 + 48 * (j : ℤ)))
    (n75_q_chi (-935 + 48 * (j : ℤ)) * n75_q_Tc 40 (-935 + 48 * (j : ℤ)))

theorem n75_q_tab21_ok : n75_q_tab21 = true := by decide +kernel

theorem n75_q_tab11_ok : n75_q_tab11 = true := by decide +kernel

theorem n75_q_tab31_ok : n75_q_tab31 = true := by decide +kernel

lemma n75_q_of_chk {α D₀ t : ℤ} (h : n75_q_chk (2 * α) D₀ t = true) :
    n64_coeff 1 (ev 1 α 1) ((D₀ : ℝ) / (16 * (2 * (1 : ℕ) + 1) * (2 * (1 : ℕ) + 2))) =
      (t : ℂ) / 2 := by
  simp only [n75_q_chk, Bool.and_eq_true, decide_eq_true_eq] at h
  have h2 : |(2 : ℤ) * 1| = 2 := by norm_num
  rw [n75_q_coeff_cL (β := 1) (B := (n75_q_bs D₀ + 2) / 12) h.1 (by rw [h2]; push_cast; omega),
    mul_one, h.2]

lemma n75_q_T_cast (n : ℤ) (hn : |n| ≤ 960) : (n75_q_T n : ℂ) = (n75_q_Tc 40 n : ℂ) := by
  have h : (24 : ℤ) * (40 : ℕ) = 960 := by norm_num
  rw [n75_q_T_eq 40 n (by rw [h]; exact hn)]
  simp

/-- **v209 Observation M84 (b)** (`k = 1`). With Cohen's `T(n)` (`n75_q_T`: `T(n)` the
coefficient of `q^{(n−1)/24}` in `σ(q)` for `n > 0`, of `q^{(1−n)/24}` in `σ*(q)` for `n < 0`,
`n ≡ 1 mod 24`; `0` otherwise), for `|n| ≤ 960`:

* `u_{(2,1)}` has the coefficient `T(n)` at the frequency `n/6` (every `n ≡ 1 mod 6`; so `0` for
  `n ≢ 1 mod 24`);
* `u_{(1,1)}` has `½χ(n)T(n)` at `−n/48` for `n ≡ 1 (mod 48)`, and `u_{(3,1)}` has `½χ(n)T(n)` at
  `−n/48` for `n ≡ 25 (mod 48)`, `χ(n) = 1` for `n ≡ 1, 25` and `−1` for `n ≡ 49, 73 (mod 96)`.

Scope: `u_{(α,1)}` is the `K₀`-series `Uk 1 (ev 1 α 1)` (`= uK 1 α 0`), its coefficients
`n64_coeff` (the Fourier coefficients, `n64_fourier`); the frequencies of `u_{(1,1)}`, `u_{(3,1)}`
lie in `−1/48 + ℤ`, `−25/48 + ℤ` (`n64_QQ_jj`), so these are all their coefficients in the range.
`σ`, `σ*` are the power series `sigmaQ X`, `sigmaStar X` in `ℚ⟦X⟧`. Exact, `400` coefficients, by
`decide +kernel`.
[formalises: v209 Observation M84 (b)] -/
theorem n75_q_obsM84_b (n : ℤ) (hn : |n| ≤ 960) :
    (n % 6 = 1 → n64_coeff 1 (ev 1 2 1) ((n : ℝ) / 6) = (n75_q_T n : ℂ)) ∧
    (n % 48 = 1 → n64_coeff 1 (ev 1 1 1) (-(n : ℝ) / 48) =
      1 / 2 * (n75_q_chi n : ℂ) * (n75_q_T n : ℂ)) ∧
    (n % 48 = 25 → n64_coeff 1 (ev 1 3 1) (-(n : ℝ) / 48) =
      1 / 2 * (n75_q_chi n : ℂ) * (n75_q_T n : ℂ)) := by
  have hn' := abs_le.1 hn
  rw [n75_q_T_cast n hn]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have ht := n75_q_tab21_ok
    simp only [n75_q_tab21, List.all_eq_true, List.mem_range] at ht
    have hj := ht ((n + 959) / 6).toNat (by omega)
    have e : -959 + 6 * (((n + 959) / 6).toNat : ℤ) = n := by omega
    rw [e] at hj
    have hc := n75_q_of_chk (α := 2) hj
    rw [show ((32 * n : ℤ) : ℝ) / (16 * (2 * ((1 : ℕ) : ℝ) + 1) * (2 * ((1 : ℕ) : ℝ) + 2)) =
      (n : ℝ) / 6 by push_cast; ring] at hc
    rw [hc]; push_cast; ring
  · have ht := n75_q_tab11_ok
    simp only [n75_q_tab11, List.all_eq_true, List.mem_range] at ht
    have hj := ht ((n + 959) / 48).toNat (by omega)
    have e : -959 + 48 * (((n + 959) / 48).toNat : ℤ) = n := by omega
    rw [e] at hj
    have hc := n75_q_of_chk (α := 1) hj
    rw [show ((-4 * n : ℤ) : ℝ) / (16 * (2 * ((1 : ℕ) : ℝ) + 1) * (2 * ((1 : ℕ) : ℝ) + 2)) =
      -(n : ℝ) / 48 by push_cast; ring] at hc
    rw [hc]; push_cast; ring
  · have ht := n75_q_tab31_ok
    simp only [n75_q_tab31, List.all_eq_true, List.mem_range] at ht
    have hj := ht ((n + 935) / 48).toNat (by omega)
    have e : -935 + 48 * (((n + 935) / 48).toNat : ℤ) = n := by omega
    rw [e] at hj
    have hc := n75_q_of_chk (α := 3) hj
    rw [show ((-4 * n : ℤ) : ℝ) / (16 * (2 * ((1 : ℕ) : ℝ) + 1) * (2 * ((1 : ℕ) : ℝ) + 2)) =
      -(n : ℝ) / 48 by push_cast; ring] at hc
    rw [hc]; push_cast; ring

end MockTheta.N75
