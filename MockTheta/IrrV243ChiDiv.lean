module

public import MockTheta.IrrV243Eis
public import MockTheta.IrrV243GChi
public import MockTheta.IrrV243Deg
public import MockTheta.IrrV243Real
public import MockTheta.IrrV243SeriesChi
public import MockTheta.IrrV243Win
import Mathlib.Tactic

/-!
# v243 Theorem 262 for `χ` and `ρ`: the divisors

For `χ` (`Q = q`, `a = −ω`, `c = −ωq`, `z₀ = −ω²q`) and `ρ` (`Q = q²`, `a = ωq`, `c = ωq³`,
`z₀ = ω²q`), with `B_{M,k}`, `A_{M,k}` over `ℤ[ω₃]`:
* (Step 2) `Φ_d^{⌊M/d⌋}` divides every block `(cQ^s; Q)_L` with `L ≥ M`, for `6 ∣ d` (`χ`) and
  for odd `d` with `3 ∣ d` (`ρ`): at a primitive `d`-th root `ζ`, the factor `1 − cQ^n` vanishes
  on one residue class of `n` mod `d`;
* (Step 3) by Lemma P328 (c) (`fe243_P328c_complex`), `Φ_d^{⌊M/(2d)⌋}` (`χ`, `(d, 6) = 1`) and
  `Φ_d^{⌊M/d⌋}` (`ρ`, `d` even, `3 ∤ d`) divide `Q_M(Q^k z₀)` and `P_M(Q^k z₀)`, since
  `c^p + z^p ≡ 1 mod Φ_d`.
So `g^{(χ)}`, `g^{(ρ)}` divide `B_{M,k}` and `A_{M,k}` in `ℂ[q]`, hence (they are monic) in
`ℤ[ω₃][q]`.
-/

@[expose] public section

open Finset Polynomial

namespace MockTheta.V243

open MockTheta.V239

/-- `ω₃` as an Eisenstein integer. -/
noncomputable def tc243_ωS : crit243_Zω := ⟨crit243_ω, ⟨0, 1, by simp⟩⟩

@[simp] lemma tc243_ωS_coe : ((tc243_ωS : crit243_Zω) : ℂ) = crit243_ω := rfl

/-! ### Cyclotomic polynomials over `ℂ` -/

lemma tc243_cyc_coprime {n m : ℕ} (h : n ≠ m) :
    IsCoprime (cyclotomic n ℂ) (cyclotomic m ℂ) := by
  have := (cyclotomic.isCoprime_rat h).map (Polynomial.mapRingHom (algebraMap ℚ ℂ))
  simpa [map_cyclotomic] using this

lemma tc243_prod_dvd (s : Finset ℕ) (e : ℕ → ℕ) {f : ℂ[X]}
    (h : ∀ d ∈ s, cyclotomic d ℂ ^ e d ∣ f) : ∏ d ∈ s, cyclotomic d ℂ ^ e d ∣ f :=
  prod_dvd_of_coprime (fun _ _ _ _ hab ↦ (tc243_cyc_coprime hab).pow) h

lemma tc243_prod_coprime {s t : Finset ℕ} (e e' : ℕ → ℕ) (hst : Disjoint s t) :
    IsCoprime (∏ d ∈ s, cyclotomic d ℂ ^ e d) (∏ d ∈ t, cyclotomic d ℂ ^ e' d) :=
  IsCoprime.prod_left fun i hi ↦ IsCoprime.prod_right fun j hj ↦
    (tc243_cyc_coprime fun h ↦ disjoint_left.1 hst hi (by rw [h]; exact hj)).pow

/-- `Φ_d^e ∣ Y` from `(X − ζ)^e ∣ Y` at every primitive `d`-th root `ζ`. -/
lemma tc243_cyc_dvd {d : ℕ} (hd : 0 < d) (e : ℕ) {Y : ℂ[X]}
    (h : ∀ ζ : ℂ, IsPrimitiveRoot ζ d → (X - C ζ) ^ e ∣ Y) : cyclotomic d ℂ ^ e ∣ Y := by
  have hζ := Complex.isPrimitiveRoot_exp d hd.ne'
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, ← prod_pow]
  exact prod_dvd_of_coprime (fun a _ b _ hab ↦
    (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 hab).isUnit).pow)
    fun μ hμ ↦ h μ ((mem_primitiveRoots hd).1 hμ)

/-- A window: if `f n` vanishes at `ζ` whenever `η^{n+1} = t` (`η` a primitive `d`-th root,
`t^d = 1`), then `(X − ζ)^{⌊M/d⌋}` divides `∏_{i < L} f(a + i)` for `L ≥ M`. -/
lemma tc243_root_window {ζ η t : ℂ} {d : ℕ} (hd : 0 < d) (hη : IsPrimitiveRoot η d)
    (ht : t ^ d = 1) (f : ℕ → ℂ[X]) (hf : ∀ n, η ^ (n + 1) = t → (f n).IsRoot ζ) {M L : ℕ}
    (hL : M ≤ L) (a : ℕ) : (X - C ζ) ^ (M / d) ∣ ∏ i ∈ range L, f (a + i) := by
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨n0, hn0, hn0t⟩ := hη.eq_pow_of_pow_eq_one ht
  refine (pow_dvd_pow _ (win243_count (a := a) (e := d - n0) hL)).trans
    (sh_window (c := X - C ζ) (p := d) (e := d - n0) f (fun i hi ↦ ?_) L a)
  rw [dvd_iff_isRoot]
  apply hf
  obtain ⟨m, hm⟩ := hi
  have h1 : η ^ (i + 1) * η ^ (d - n0) = η ^ n0 * η ^ (d - n0) := by
    rw [← pow_add, ← pow_add, show i + 1 + (d - n0) = i + (d - n0) + 1 by omega, hm, pow_mul,
      hη.pow_eq_one, one_pow, show n0 + (d - n0) = d by omega, hη.pow_eq_one]
  rw [← hn0t]
  exact mul_right_cancel₀ (pow_ne_zero _ (hη.ne_zero hd.ne')) h1

/-- `ω^d + ω^{2d} + 1 = 0` for `3 ∤ d`. -/
lemma tc243_ω_sum {d : ℕ} (hd : ¬ 3 ∣ d) :
    crit243_ω ^ d + crit243_ω ^ (2 * d) + 1 = 0 := by
  have h3 := fc243_ω_cube
  have hr := fc243_ω_rel
  obtain ⟨q, r, hr3, rfl⟩ : ∃ q r, r < 3 ∧ d = 3 * q + r :=
    ⟨d / 3, d % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod d 3).symm⟩
  have hp : ∀ n, crit243_ω ^ (3 * n) = 1 := fun n ↦ by rw [pow_mul, h3, one_pow]
  interval_cases r
  · omega
  · rw [show 2 * (3 * q + 1) = 3 * (2 * q) + 2 by ring, pow_add, pow_add, hp, hp]
    linear_combination hr
  · rw [show 2 * (3 * q + 2) = 3 * (2 * q + 1) + 1 by ring, pow_add, pow_add, hp, hp]
    linear_combination hr

/-! ### The divisors over `ℂ[q]` -/

lemma tc243_dvd_BF_AF_of {Q a z g : ℂ[X]} {M k : ℕ} (hQ : g ∣ QF Q (a * Q) M (Q ^ k * z))
    (hP : g ∣ PF Q (a * Q) M (Q ^ k * z)) : g ∣ BF Q a z M k ∧ g ∣ AF Q a z M k :=
  ⟨dvd_mul_of_dvd_left hQ _, dvd_sub (dvd_mul_of_dvd_right hP _) (dvd_mul_of_dvd_left hQ _)⟩

lemma tc243_map_prod (s : Finset ℕ) (e : ℕ → ℕ) :
    (∏ d ∈ s, cyclotomic d ℤ ^ e d).map (Int.castRingHom ℂ) = ∏ d ∈ s, cyclotomic d ℂ ^ e d := by
  simp [Polynomial.map_prod, map_cyclotomic]

/-- Step 2 for `χ`: `g^{(χ,0)}` divides every block `(−ωq · q^s; q)_L`, `L ≥ M`. -/
lemma tc243_χ0_apoch {M L : ℕ} (hL : M ≤ L) (s : ℕ) :
    (gχ0 M).map (Int.castRingHom ℂ) ∣ apoch (C (-crit243_ω) * X) X s L := by
  rw [gχ0, tc243_map_prod]
  refine tc243_prod_dvd _ _ fun d hd ↦ ?_
  obtain ⟨hd1, h6⟩ := mem_filter.1 hd
  have hd0 : 0 < d := (mem_Icc.1 hd1).1
  refine tc243_cyc_dvd hd0 _ fun ζ hζ ↦ ?_
  have ht : (-crit243_ω ^ 2) ^ d = 1 := by
    obtain ⟨m, rfl⟩ := h6
    have h6' : (-crit243_ω ^ 2) ^ 6 = (crit243_ω ^ 3) ^ 4 := by ring
    rw [pow_mul, h6', fc243_ω_cube, one_pow, one_pow]
  exact tc243_root_window (ζ := ζ) hd0 hζ ht (fun n ↦ 1 - C (-crit243_ω) * X * X ^ n) (fun n hn ↦ by
    simp only [IsRoot, eval_sub, eval_one, eval_mul, eval_C, eval_X, eval_pow]
    rw [mul_assoc, ← pow_succ', hn]
    linear_combination -fc243_ω_cube) hL s

/-- Step 2 for `ρ`: `g^{(ρ,0)}` divides every block `(ωq³ · q^{2s}; q²)_L`, `L ≥ M`. -/
lemma tc243_ρ0_apoch {M L : ℕ} (hL : M ≤ L) (s : ℕ) :
    (gρ0 M).map (Int.castRingHom ℂ) ∣ apoch (C crit243_ω * X * X ^ 2) (X ^ 2) s L := by
  rw [gρ0, tc243_map_prod]
  refine tc243_prod_dvd _ _ fun d hd ↦ ?_
  obtain ⟨hd1, hodd, h3⟩ := mem_filter.1 hd
  have hd0 : 0 < d := (mem_Icc.1 hd1).1
  refine tc243_cyc_dvd hd0 _ fun ζ hζ ↦ ?_
  have hη : IsPrimitiveRoot (ζ ^ 2) d :=
    hζ.pow_of_coprime 2 (Nat.Coprime.symm (Nat.coprime_two_right.2 hodd))
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hd0.ne'
  have ht : (crit243_ω ^ 2 * ζ ^ (d - 1)) ^ d = 1 := by
    obtain ⟨m, rfl⟩ := h3
    rw [mul_pow, ← pow_mul, ← pow_mul, show 2 * (3 * m) = 3 * (2 * m) by ring, pow_mul,
      fc243_ω_cube, one_pow, one_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hζd : ζ * ζ ^ (d - 1) = 1 := by
    rw [← pow_succ', show d - 1 + 1 = d by omega, hζ.pow_eq_one]
  exact tc243_root_window (ζ := ζ) hd0 hη ht (fun n ↦ 1 - C crit243_ω * X * X ^ 2 * (X ^ 2) ^ n)
    (fun n hn ↦ by
      simp only [IsRoot, eval_sub, eval_one, eval_mul, eval_C, eval_X, eval_pow]
      have hn' : (ζ ^ 2) ^ n * ζ ^ 2 = crit243_ω ^ 2 * ζ ^ (d - 1) := by
        rw [← pow_succ]; exact hn
      linear_combination (-crit243_ω * ζ) * hn' - crit243_ω ^ 3 * hζd - fc243_ω_cube) hL s

lemma tc243_pow_one (u ζ : ℂ) (m : ℕ) {d : ℕ} (hζ : ζ ^ d = 1) : (u * ζ ^ m) ^ d = u ^ d := by
  rw [mul_pow, ← pow_mul, mul_comm m d, pow_mul, hζ, one_pow, mul_one]

lemma tc243_pow_odd (u ζ : ℂ) {m p : ℕ} (hζ : ζ ^ p = -1) (hm : Odd m) :
    (u * ζ ^ m) ^ p = -u ^ p := by
  rw [mul_pow, ← pow_mul, mul_comm m p, pow_mul, hζ, hm.neg_one_pow]; ring

/-- Step 3 for `χ` (Lemma P328 (c)): for `(d, 6) = 1`, `Φ_d^{⌊M/(2d)⌋}` divides `Q_M(q^k z₀)` and
`P_M(q^k z₀)`, `c = −ωq`, `z₀ = −ω²q`. -/
lemma tc243_χ1_QF_PF {d : ℕ} (hd0 : 0 < d) (h6 : Nat.Coprime d 6) (M k : ℕ) :
    cyclotomic d ℂ ^ (M / (2 * d)) ∣
        QF X (C (-crit243_ω) * X) M (X ^ k * (C (-crit243_ω ^ 2) * X)) ∧
      cyclotomic d ℂ ^ (M / (2 * d)) ∣
        PF X (C (-crit243_ω) * X) M (X ^ k * (C (-crit243_ω ^ 2) * X)) := by
  have h2 : ¬ 2 ∣ d := fun h ↦ by
    have := Nat.Coprime.coprime_dvd_left h h6; norm_num at this
  have h3 : ¬ 3 ∣ d := fun h ↦ by
    have := Nat.Coprime.coprime_dvd_left h h6; norm_num at this
  have hodd : Odd d := Nat.odd_iff.2 (by omega)
  have hcz : cyclotomic d ℂ ∣ (C (-crit243_ω) * X) ^ (d / d.gcd 1) +
      (X ^ k * (C (-crit243_ω ^ 2) * X)) ^ (d / d.gcd 1) - 1 := by
    rw [Nat.gcd_one_right, Nat.div_one]
    have := tc243_cyc_dvd hd0 1 (Y := (C (-crit243_ω) * X) ^ d +
      (X ^ k * (C (-crit243_ω ^ 2) * X)) ^ d - 1) fun ζ hζ ↦ by
        rw [pow_one, dvd_iff_isRoot]
        simp only [IsRoot, eval_sub, eval_add, eval_pow, eval_mul, eval_C, eval_X, eval_one]
        rw [show -crit243_ω * ζ = -crit243_ω * ζ ^ 1 by ring,
          show ζ ^ k * (-crit243_ω ^ 2 * ζ) = -crit243_ω ^ 2 * ζ ^ (k + 1) by ring,
          tc243_pow_one _ _ _ hζ.pow_eq_one, tc243_pow_one _ _ _ hζ.pow_eq_one,
          hodd.neg_pow, hodd.neg_pow, ← pow_mul, mul_comm 2 d]
        linear_combination -tc243_ω_sum h3
    simpa using this
  obtain ⟨hQ, hP⟩ := fe243_P328c_complex hd0 one_ne_zero hcz M
  have hc1 : C (-crit243_ω) * (X : ℂ[X]) ≠ 1 := fun h ↦ by
    have := congrArg (Polynomial.eval 0) h; simp at this
  rw [Nat.gcd_one_right, Nat.div_one, pow_one] at hQ hP
  refine ⟨(pow_dvd_pow _ ?_).trans hQ, hP hc1⟩
  rw [mul_comm 2 d, ← Nat.div_div_eq_div_mul]
  omega

/-- Step 3 for `ρ` (Lemma P328 (c)): for even `d` with `3 ∤ d`, `Φ_d^{⌊M/d⌋}` divides
`Q_M(q^{2k} z₀)` and `P_M(q^{2k} z₀)`, `c = ωq³`, `Q = q²`, `z₀ = ω²q`. -/
lemma tc243_ρ1_QF_PF {d : ℕ} (hd0 : 0 < d) (he : Even d) (h3 : ¬ 3 ∣ d) (M k : ℕ) :
    cyclotomic d ℂ ^ (M / d) ∣
        QF (X ^ 2) (C crit243_ω * X * X ^ 2) M ((X ^ 2) ^ k * (C (crit243_ω ^ 2) * X)) ∧
      cyclotomic d ℂ ^ (M / d) ∣
        PF (X ^ 2) (C crit243_ω * X * X ^ 2) M ((X ^ 2) ^ k * (C (crit243_ω ^ 2) * X)) := by
  obtain ⟨p, rfl⟩ : ∃ p, d = 2 * p := ⟨d / 2, by obtain ⟨r, hr⟩ := he; omega⟩
  have hp0 : 0 < p := by omega
  have hg : (2 * p).gcd 2 = 2 := Nat.gcd_eq_right (dvd_mul_right 2 p)
  have hpd : 2 * p / (2 * p).gcd 2 = p := by rw [hg]; omega
  have h3p : ¬ 3 ∣ p := fun h ↦ h3 (h.mul_left 2)
  have hcz : cyclotomic (2 * p) ℂ ∣ (C crit243_ω * X * X ^ 2) ^ (2 * p / (2 * p).gcd 2) +
      ((X ^ 2) ^ k * (C (crit243_ω ^ 2) * X)) ^ (2 * p / (2 * p).gcd 2) - 1 := by
    rw [hpd]
    have := tc243_cyc_dvd hd0 1 (Y := (C crit243_ω * X * X ^ 2) ^ p +
      ((X ^ 2) ^ k * (C (crit243_ω ^ 2) * X)) ^ p - 1) fun ζ hζ ↦ by
        rw [pow_one, dvd_iff_isRoot]
        simp only [IsRoot, eval_sub, eval_add, eval_pow, eval_mul, eval_C, eval_X, eval_one]
        have hζp : ζ ^ p = -1 := by
          have h := hζ.pow_of_dvd hp0.ne' (dvd_mul_left p 2)
          rw [show 2 * p / p = 2 by rw [Nat.mul_div_cancel _ hp0]] at h
          exact h.eq_neg_one_of_two_right
        rw [show crit243_ω * ζ * ζ ^ 2 = crit243_ω * ζ ^ 3 by ring,
          show (ζ ^ 2) ^ k * (crit243_ω ^ 2 * ζ) = crit243_ω ^ 2 * ζ ^ (2 * k + 1) by ring,
          tc243_pow_odd _ _ hζp (by decide), tc243_pow_odd _ _ hζp (odd_two_mul_add_one k),
          ← pow_mul, mul_comm 2 p]
        linear_combination -tc243_ω_sum h3p
    simpa using this
  obtain ⟨hQ, hP⟩ := fe243_P328c_complex hd0 two_ne_zero hcz M
  have hc1 : C crit243_ω * X * (X : ℂ[X]) ^ 2 ≠ 1 := fun h ↦ by
    have := congrArg (Polynomial.eval 0) h; simp at this
  rw [hpd] at hQ hP
  refine ⟨(pow_dvd_pow _ ?_).trans hQ, hP hc1⟩
  rw [mul_comm 2 p, ← Nat.div_div_eq_div_mul]
  omega

/-- `g^{(χ)}` divides `B_{M,k}` and `A_{M,k}` for `χ` in `ℂ[q]`. -/
lemma tc243_gχ_dvd_C (M k : ℕ) :
    (gχ M).map (Int.castRingHom ℂ) ∣ BF X (C (-crit243_ω)) (C (-crit243_ω ^ 2) * X) M k ∧
      (gχ M).map (Int.castRingHom ℂ) ∣ AF X (C (-crit243_ω)) (C (-crit243_ω ^ 2) * X) M k := by
  have h0 := fd243_dvd_BF_AF (M := M) (a := C (-crit243_ω)) (Q := X) (z := C (-crit243_ω ^ 2) * X)
    (fun s L hL ↦ tc243_χ0_apoch hL s) k
  have h1 : (gχ1 M).map (Int.castRingHom ℂ) ∣ BF X (C (-crit243_ω)) (C (-crit243_ω ^ 2) * X) M k ∧
      (gχ1 M).map (Int.castRingHom ℂ) ∣ AF X (C (-crit243_ω)) (C (-crit243_ω ^ 2) * X) M k := by
    rw [gχ1, tc243_map_prod]
    refine tc243_dvd_BF_AF_of (tc243_prod_dvd _ _ fun d hd ↦ ?_)
      (tc243_prod_dvd _ _ fun d hd ↦ ?_) <;>
    · obtain ⟨hd1, h6⟩ := mem_filter.1 hd
      have := tc243_χ1_QF_PF (mem_Icc.1 hd1).1 h6 M k
      first | exact this.1 | exact this.2
  have hcop : IsCoprime ((gχ0 M).map (Int.castRingHom ℂ)) ((gχ1 M).map (Int.castRingHom ℂ)) := by
    rw [gχ0, gχ1, tc243_map_prod, tc243_map_prod]
    refine tc243_prod_coprime _ _ (disjoint_left.2 fun d h0 h1 ↦ ?_)
    obtain ⟨hd1, h6⟩ := mem_filter.1 h0
    obtain ⟨_, hc⟩ := mem_filter.1 h1
    have := Nat.Coprime.coprime_dvd_left h6 hc
    have : d = 0 := by simp at this
    have := (mem_Icc.1 hd1).1; omega
  rw [gχ, Polynomial.map_mul]
  exact ⟨hcop.mul_dvd h0.1 h1.1, hcop.mul_dvd h0.2 h1.2⟩

/-- `g^{(ρ)}` divides `B_{M,k}` and `A_{M,k}` for `ρ` in `ℂ[q]`. -/
lemma tc243_gρ_dvd_C (M k : ℕ) :
    (gρ M).map (Int.castRingHom ℂ) ∣ BF (X ^ 2) (C crit243_ω * X) (C (crit243_ω ^ 2) * X) M k ∧
      (gρ M).map (Int.castRingHom ℂ) ∣
        AF (X ^ 2) (C crit243_ω * X) (C (crit243_ω ^ 2) * X) M k := by
  have h0 := fd243_dvd_BF_AF (M := M) (a := C crit243_ω * X) (Q := X ^ 2)
    (z := C (crit243_ω ^ 2) * X) (fun s L hL ↦ tc243_ρ0_apoch hL s) k
  have h1 : (gρ1 M).map (Int.castRingHom ℂ) ∣
        BF (X ^ 2) (C crit243_ω * X) (C (crit243_ω ^ 2) * X) M k ∧
      (gρ1 M).map (Int.castRingHom ℂ) ∣
        AF (X ^ 2) (C crit243_ω * X) (C (crit243_ω ^ 2) * X) M k := by
    rw [gρ1, tc243_map_prod]
    refine tc243_dvd_BF_AF_of (tc243_prod_dvd _ _ fun d hd ↦ ?_)
      (tc243_prod_dvd _ _ fun d hd ↦ ?_) <;>
    · obtain ⟨hd1, he, h3⟩ := mem_filter.1 hd
      have := tc243_ρ1_QF_PF (mem_Icc.1 hd1).1 he h3 M k
      first | exact this.1 | exact this.2
  have hcop : IsCoprime ((gρ0 M).map (Int.castRingHom ℂ)) ((gρ1 M).map (Int.castRingHom ℂ)) := by
    rw [gρ0, gρ1, tc243_map_prod, tc243_map_prod]
    refine tc243_prod_coprime _ _ (disjoint_left.2 fun d h0 h1 ↦ ?_)
    obtain ⟨_, hodd, _⟩ := mem_filter.1 h0
    obtain ⟨_, he, _⟩ := mem_filter.1 h1
    exact (Nat.not_even_iff_odd.2 hodd) he
  rw [gρ, Polynomial.map_mul]
  exact ⟨hcop.mul_dvd h0.1 h1.1, hcop.mul_dvd h0.2 h1.2⟩

/-! ### Over `ℤ[ω₃]` -/

/-- `B_{M,M+1}` for `χ` over `ℤ[ω₃]` (`Q = q`, `a = −ω`, `z₀ = −ω²q`). -/
noncomputable def tc243_Bχ (M : ℕ) : Polynomial crit243_Zω :=
  BF ((X : Polynomial crit243_Zω) ^ 1) (C (-tc243_ωS) * X ^ (1 - 1)) (C (-tc243_ωS ^ 2) * X) M
    (M + 1)

/-- `A_{M,M+1}` for `χ` over `ℤ[ω₃]`. -/
noncomputable def tc243_Aχ (M : ℕ) : Polynomial crit243_Zω :=
  AF ((X : Polynomial crit243_Zω) ^ 1) (C (-tc243_ωS) * X ^ (1 - 1)) (C (-tc243_ωS ^ 2) * X) M
    (M + 1)

/-- `B_{M,M}` for `ρ` over `ℤ[ω₃]` (`Q = q²`, `a = ωq`, `z₀ = ω²q`). -/
noncomputable def tc243_Bρ (M : ℕ) : Polynomial crit243_Zω :=
  BF ((X : Polynomial crit243_Zω) ^ 2) (C tc243_ωS * X ^ (2 - 1)) (C (tc243_ωS ^ 2) * X) M M

/-- `A_{M,M}` for `ρ` over `ℤ[ω₃]`. -/
noncomputable def tc243_Aρ (M : ℕ) : Polynomial crit243_Zω :=
  AF ((X : Polynomial crit243_Zω) ^ 2) (C tc243_ωS * X ^ (2 - 1)) (C (tc243_ωS ^ 2) * X) M M

/-- Divisibility descends from `ℂ[q]` to `ℤ[ω₃][q]` for a monic integer divisor. -/
lemma tc243_lift {g : ℤ[X]} (hg : g.Monic) {f : Polynomial crit243_Zω}
    (h : g.map (Int.castRingHom ℂ) ∣ f.map crit243_Zω.subtype) :
    g.map (Int.castRingHom crit243_Zω) ∣ f := by
  rw [← map_dvd_map crit243_Zω.subtype Subtype.val_injective (hg.map _), Polynomial.map_map,
    show crit243_Zω.subtype.comp (Int.castRingHom crit243_Zω) = Int.castRingHom ℂ from
      RingHom.ext_int _ _]
  exact h

lemma tc243_map_Bχ (M : ℕ) : (tc243_Bχ M).map crit243_Zω.subtype =
    BF X (C (-crit243_ω)) (C (-crit243_ω ^ 2) * X) M (M + 1) := by
  rw [tc243_Bχ, ← coe_mapRingHom, map_BF]
  simp

lemma tc243_map_Aχ (M : ℕ) : (tc243_Aχ M).map crit243_Zω.subtype =
    AF X (C (-crit243_ω)) (C (-crit243_ω ^ 2) * X) M (M + 1) := by
  rw [tc243_Aχ, ← coe_mapRingHom, map_AF]
  simp

lemma tc243_map_Bρ (M : ℕ) : (tc243_Bρ M).map crit243_Zω.subtype =
    BF (X ^ 2) (C crit243_ω * X) (C (crit243_ω ^ 2) * X) M M := by
  rw [tc243_Bρ, ← coe_mapRingHom, map_BF]
  simp

lemma tc243_map_Aρ (M : ℕ) : (tc243_Aρ M).map crit243_Zω.subtype =
    AF (X ^ 2) (C crit243_ω * X) (C (crit243_ω ^ 2) * X) M M := by
  rw [tc243_Aρ, ← coe_mapRingHom, map_AF]
  simp

/-- **v243 Theorem 262**, Steps 2–3 for `χ`: `g^{(χ)} = g^{(χ,0)} g^{(χ,1)}` divides `B_{M,M+1}`
and `A_{M,M+1}` in `ℤ[ω₃][q]`. [formalises: v243 Theorem 262 (χ and ρ, divisors)] -/
theorem gχ_dvd_BA (M : ℕ) :
    (gχ M).map (Int.castRingHom crit243_Zω) ∣ tc243_Bχ M ∧
      (gχ M).map (Int.castRingHom crit243_Zω) ∣ tc243_Aχ M := by
  obtain ⟨h1, h2⟩ := tc243_gχ_dvd_C M (M + 1)
  exact ⟨tc243_lift (gχ_monic M) (by rw [tc243_map_Bχ]; exact h1),
    tc243_lift (gχ_monic M) (by rw [tc243_map_Aχ]; exact h2)⟩

/-- **v243 Theorem 262**, Steps 2–3 for `ρ`: `g^{(ρ)} = g^{(ρ,0)} g^{(ρ,1)}` divides `B_{M,M}`
and `A_{M,M}` in `ℤ[ω₃][q]`. [formalises: v243 Theorem 262 (χ and ρ, divisors)] -/
theorem gρ_dvd_BA (M : ℕ) :
    (gρ M).map (Int.castRingHom crit243_Zω) ∣ tc243_Bρ M ∧
      (gρ M).map (Int.castRingHom crit243_Zω) ∣ tc243_Aρ M := by
  obtain ⟨h1, h2⟩ := tc243_gρ_dvd_C M M
  exact ⟨tc243_lift (gρ_monic M) (by rw [tc243_map_Bρ]; exact h1),
    tc243_lift (gρ_monic M) (by rw [tc243_map_Aρ]; exact h2)⟩

end MockTheta.V243
