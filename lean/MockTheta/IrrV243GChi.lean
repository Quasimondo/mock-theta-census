module

public import MockTheta.IrrMockGDeg
import Mathlib.Tactic

/-!
# v243 Theorem 262: the window divisors for `χ` and `ρ`

* `gχ0 M = ∏_{d ≤ M, 6 ∣ d} Φ_d^{⌊M/d⌋}` and `gχ1 M = ∏_{d ≤ M/2, (d, 6) = 1} Φ_d^{⌊M/(2d)⌋}`,
  of degrees `M²/24 + O(M)` and `M²/16 + O(M)`; `gχ = gχ0 gχ1` (`5M²/48`);
* `gρ0 M = ∏_{d ≤ M, d odd, 3 ∣ d} Φ_d^{⌊M/d⌋}` and `gρ1 M = ∏_{d ≤ M, d even, 3 ∤ d} Φ_d^{⌊M/d⌋}`,
  of degrees `M²/12 + O(M)` and `M²/8 + O(M)`; `gρ = gρ0 gρ1` (`5M²/24`).

The degrees are `Σ_{d ≤ M, P(d)} φ(d)⌊M/d⌋ = Σ_{n ≤ M} Σ_{d ∣ n, P(d)} φ(d)`. For `P(d)`:
`(d, m) = 1` the inner sum `f_m(n)` is `n` when `(n, m) = 1` and `f_m(pn) = f_m(n)` for `p ∣ m`,
which gives recursions `F₃(M) = A₃(M) + F₃(⌊M/3⌋)` (`F₃ = 3M²/8 + O(M)`),
`U(M) = C(M) + U(⌊M/3⌋)` over odd `n` (`U = 3M²/16 + O(M)`) and `F₆(M) = U(M) + F₆(⌊M/2⌋)`
(`F₆ = M²/4 + O(M)`); the four divisors follow by inclusion–exclusion with `Σ_{d odd}` (`gd_T`,
`M²/3`) and `Σ_d = M(M+1)/2`. For `|x| ≤ 1/2`, `|log |g(x)|| ≤ 8M(1 + log M)` (`16M(…)` for the
products).
-/

@[expose] public section

open Finset Polynomial Filter Topology Real

namespace MockTheta.V243

open MockTheta.V239

/-- `g_M^{(χ,0)} = ∏_{d ≤ M, 6 ∣ d} Φ_d^{⌊M/d⌋}`. -/
noncomputable def gχ0 (M : ℕ) : ℤ[X] :=
  ∏ d ∈ (Icc 1 M).filter (fun d ↦ 6 ∣ d), cyclotomic d ℤ ^ (M / d)

/-- `g_M^{(χ,1)} = ∏_{d ≤ M/2, (d, 6) = 1} Φ_d^{⌊M/(2d)⌋}`. -/
noncomputable def gχ1 (M : ℕ) : ℤ[X] :=
  ∏ d ∈ (Icc 1 (M / 2)).filter (fun d ↦ Nat.Coprime d 6), cyclotomic d ℤ ^ (M / (2 * d))

/-- `g_M^{(ρ,0)} = ∏_{d ≤ M, d odd, 3 ∣ d} Φ_d^{⌊M/d⌋}`. -/
noncomputable def gρ0 (M : ℕ) : ℤ[X] :=
  ∏ d ∈ (Icc 1 M).filter (fun d ↦ Odd d ∧ 3 ∣ d), cyclotomic d ℤ ^ (M / d)

/-- `g_M^{(ρ,1)} = ∏_{d ≤ M, d even, 3 ∤ d} Φ_d^{⌊M/d⌋}`. -/
noncomputable def gρ1 (M : ℕ) : ℤ[X] :=
  ∏ d ∈ (Icc 1 M).filter (fun d ↦ Even d ∧ ¬ 3 ∣ d), cyclotomic d ℤ ^ (M / d)

/-- `g_M^{(χ)} = g_M^{(χ,0)} g_M^{(χ,1)}`. -/
noncomputable def gχ (M : ℕ) : ℤ[X] := gχ0 M * gχ1 M

/-- `g_M^{(ρ)} = g_M^{(ρ,0)} g_M^{(ρ,1)}`. -/
noncomputable def gρ (M : ℕ) : ℤ[X] := gρ0 M * gρ1 M

/-! ### Monicity -/

lemma gc243_monic (s : Finset ℕ) (e : ℕ → ℕ) : (∏ d ∈ s, cyclotomic d ℤ ^ e d).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ (cyclotomic.monic _ ℤ).pow _

lemma gχ0_monic (M : ℕ) : (gχ0 M).Monic := gc243_monic _ _
lemma gχ1_monic (M : ℕ) : (gχ1 M).Monic := gc243_monic _ _
lemma gρ0_monic (M : ℕ) : (gρ0 M).Monic := gc243_monic _ _
lemma gρ1_monic (M : ℕ) : (gρ1 M).Monic := gc243_monic _ _
lemma gχ_monic (M : ℕ) : (gχ M).Monic := (gχ0_monic M).mul (gχ1_monic M)
lemma gρ_monic (M : ℕ) : (gρ M).Monic := (gρ0_monic M).mul (gρ1_monic M)

lemma gc243_natDegree (s : Finset ℕ) (e : ℕ → ℕ) :
    (∏ d ∈ s, cyclotomic d ℤ ^ e d).natDegree = ∑ d ∈ s, e d * d.totient := by
  rw [natDegree_prod_of_monic _ _ fun _ _ ↦ (cyclotomic.monic _ ℤ).pow _]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [natDegree_pow, natDegree_cyclotomic]

/-! ### Counting: `Σ_{d ≤ M, P(d)} φ(d)⌊M/d⌋ = Σ_{n ≤ M} Σ_{d ∣ n, P(d)} φ(d)` -/

lemma gc243_swap (P : ℕ → Prop) [DecidablePred P] (M : ℕ) :
    ∑ d ∈ (Icc 1 M).filter P, M / d * d.totient =
      ∑ n ∈ Icc 1 M, ∑ d ∈ n.divisors.filter P, d.totient := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_Icc_succ_top (by omega), ← ih]
    have e1 : ∑ d ∈ (Icc 1 (M + 1)).filter P, (M + 1) / d * d.totient =
        ∑ d ∈ (Icc 1 (M + 1)).filter P, M / d * d.totient +
          ∑ d ∈ (Icc 1 (M + 1)).filter P, if d ∣ M + 1 then d.totient else 0 := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun d _ ↦ ?_
      rw [Nat.succ_div]
      split_ifs <;> ring
    have e2 : ∑ d ∈ (Icc 1 (M + 1)).filter P, M / d * d.totient =
        ∑ d ∈ (Icc 1 M).filter P, M / d * d.totient := by
      symm
      refine sum_subset (fun d hd ↦ ?_) fun d hd hd' ↦ ?_
      · simp only [mem_filter, mem_Icc] at hd ⊢; exact ⟨⟨hd.1.1, by omega⟩, hd.2⟩
      · simp only [mem_filter, mem_Icc] at hd hd'
        have : M < d := by by_contra h; exact hd' ⟨⟨hd.1.1, by omega⟩, hd.2⟩
        rw [Nat.div_eq_of_lt this, zero_mul]
    have e3 : ∑ d ∈ (Icc 1 (M + 1)).filter P, (if d ∣ M + 1 then d.totient else 0) =
        ∑ d ∈ (M + 1).divisors.filter P, d.totient := by
      rw [← sum_filter, filter_filter]
      congr 1
      ext d
      simp only [mem_filter, mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨-, hP, h⟩; exact ⟨⟨h, by omega⟩, hP⟩
      · rintro ⟨⟨h, -⟩, hP⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), Nat.le_of_dvd (by omega) h⟩, hP, h⟩
    rw [e1, e2, e3]

/-- `f_m(n) = Σ_{d ∣ n, (d, m) = 1} φ(d)`. -/
def gc243_f (m n : ℕ) : ℕ := ∑ d ∈ n.divisors.filter (fun d ↦ Nat.Coprime d m), d.totient

lemma gc243_f_cop {m n : ℕ} (h : Nat.Coprime n m) : gc243_f m n = n := by
  rw [gc243_f, filter_true_of_mem fun d hd ↦
    Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_divisors hd) h, Nat.sum_totient]

lemma gc243_f_mul {m p : ℕ} (hp : p ∣ m) (hp0 : 0 < p) (k : ℕ) :
    gc243_f m (p * k) = gc243_f m k := by
  rw [gc243_f, gc243_f]
  congr 1
  ext d
  simp only [mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, hne⟩, hc⟩
    refine ⟨⟨(Nat.Coprime.dvd_mul_left (Nat.Coprime.coprime_dvd_right hp hc)).1 hd, ?_⟩, hc⟩
    rintro rfl; simp at hne
  · rintro ⟨⟨hd, hne⟩, hc⟩
    exact ⟨⟨Dvd.dvd.mul_left hd p, mul_ne_zero hp0.ne' hne⟩, hc⟩

/-- Splitting a sum over `n ≤ M` by `ℓ ∣ n`. -/
lemma gc243_split (ℓ M : ℕ) (hℓ : 0 < ℓ) (Q : ℕ → Prop) [DecidablePred Q] (g : ℕ → ℕ) :
    ∑ n ∈ (Icc 1 M).filter Q, g n = ∑ n ∈ (Icc 1 M).filter (fun n ↦ Q n ∧ ¬ ℓ ∣ n), g n +
      ∑ k ∈ (Icc 1 (M / ℓ)).filter (fun k ↦ Q (ℓ * k)), g (ℓ * k) := by
  rw [← sum_filter_add_sum_filter_not ((Icc 1 M).filter Q) (fun n ↦ ℓ ∣ n), filter_filter,
    filter_filter, add_comm]
  congr 1
  have himg : ((Icc 1 (M / ℓ)).filter (fun k ↦ Q (ℓ * k))).image (ℓ * ·) =
      (Icc 1 M).filter (fun n ↦ Q n ∧ ℓ ∣ n) := by
    ext n
    simp only [mem_image, mem_filter, mem_Icc]
    constructor
    · rintro ⟨k, ⟨⟨hk1, hk2⟩, hq⟩, rfl⟩
      have := (Nat.le_div_iff_mul_le hℓ).1 hk2
      refine ⟨⟨by nlinarith, by linarith [mul_comm ℓ k]⟩, hq, dvd_mul_right _ _⟩
    · rintro ⟨⟨h1, h2⟩, hq, ⟨k, rfl⟩⟩
      refine ⟨k, ⟨⟨?_, (Nat.le_div_iff_mul_le hℓ).2 (by linarith [mul_comm ℓ k])⟩, hq⟩, rfl⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at h1
      · exact hk
  rw [← himg, sum_image fun a _ b _ h ↦ Nat.eq_of_mul_eq_mul_left hℓ h]

lemma gc243_split_all (ℓ M : ℕ) (hℓ : 0 < ℓ) (g : ℕ → ℕ) :
    ∑ n ∈ Icc 1 M, g n = ∑ n ∈ (Icc 1 M).filter (fun n ↦ ¬ ℓ ∣ n), g n +
      ∑ k ∈ Icc 1 (M / ℓ), g (ℓ * k) := by
  have h := gc243_split ℓ M hℓ (fun _ ↦ True) g
  simp only [true_and] at h
  rwa [filter_true_of_mem (fun _ _ ↦ trivial), filter_true_of_mem (fun _ _ ↦ trivial)] at h

lemma gc243_sum_id (M : ℕ) : 2 * ∑ n ∈ Icc 1 M, n = M * (M + 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_Icc_succ_top (by omega), mul_add, ih]; ring

lemma gc243_cop3 {n : ℕ} : Nat.Coprime n 3 ↔ ¬ 3 ∣ n := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]

lemma gc243_cop6 {n : ℕ} : Nat.Coprime n 6 ↔ ¬ 2 ∣ n ∧ ¬ 3 ∣ n := by
  rw [show (6 : ℕ) = 2 * 3 by rfl, Nat.coprime_mul_iff_right, gc243_cop3, Nat.coprime_comm,
    Nat.Prime.coprime_iff_not_dvd Nat.prime_two]

/-! ### The recursions -/

/-- `F₃(M) = Σ_{n ≤ M} f₃(n)`. -/
def gc243_F3 (M : ℕ) : ℕ := ∑ n ∈ Icc 1 M, gc243_f 3 n
/-- `F₆(M) = Σ_{n ≤ M} f₆(n)`. -/
def gc243_F6 (M : ℕ) : ℕ := ∑ n ∈ Icc 1 M, gc243_f 6 n
/-- `U(M) = Σ_{n ≤ M odd} f₆(n)`. -/
def gc243_U (M : ℕ) : ℕ := ∑ n ∈ (Icc 1 M).filter (fun n ↦ ¬ 2 ∣ n), gc243_f 6 n
/-- `A₃(M) = Σ_{n ≤ M, 3 ∤ n} n`. -/
def gc243_A3 (M : ℕ) : ℕ := ∑ n ∈ (Icc 1 M).filter (fun n ↦ ¬ 3 ∣ n), n
/-- `O(M) = Σ_{n ≤ M odd} n`. -/
def gc243_Od (M : ℕ) : ℕ := ∑ n ∈ (Icc 1 M).filter (fun n ↦ ¬ 2 ∣ n), n
/-- `C(M) = Σ_{n ≤ M, (n, 6) = 1} n`. -/
def gc243_C (M : ℕ) : ℕ := ∑ n ∈ (Icc 1 M).filter (fun n ↦ ¬ 2 ∣ n ∧ ¬ 3 ∣ n), n

lemma gc243_F3_rec (M : ℕ) : gc243_F3 M = gc243_A3 M + gc243_F3 (M / 3) := by
  rw [gc243_F3, gc243_split_all 3 M (by norm_num), gc243_A3, gc243_F3]
  congr 1
  · exact sum_congr rfl fun n hn ↦ gc243_f_cop (gc243_cop3.2 (mem_filter.1 hn).2)
  · exact sum_congr rfl fun k _ ↦ gc243_f_mul (dvd_refl 3) (by norm_num) k

lemma gc243_F6_rec (M : ℕ) : gc243_F6 M = gc243_U M + gc243_F6 (M / 2) := by
  rw [gc243_F6, gc243_split_all 2 M (by norm_num), gc243_U, gc243_F6]
  congr 1
  exact sum_congr rfl fun k _ ↦ gc243_f_mul (by norm_num) (by norm_num) k

lemma gc243_U_rec (M : ℕ) : gc243_U M = gc243_C M + gc243_U (M / 3) := by
  rw [gc243_U, gc243_split 3 M (by norm_num), gc243_C, gc243_U]
  congr 1
  · exact sum_congr rfl fun n hn ↦ gc243_f_cop (gc243_cop6.2 (mem_filter.1 hn).2)
  · rw [filter_congr fun k _ ↦ show ¬ 2 ∣ 3 * k ↔ ¬ 2 ∣ k by omega]
    exact sum_congr rfl fun k _ ↦ gc243_f_mul (by norm_num) (by norm_num) k

lemma gc243_id_rec3 (M : ℕ) :
    ∑ n ∈ Icc 1 M, n = gc243_A3 M + 3 * ∑ k ∈ Icc 1 (M / 3), k := by
  rw [gc243_split_all 3 M (by norm_num), gc243_A3, mul_sum]

lemma gc243_id_rec2 (M : ℕ) :
    ∑ n ∈ Icc 1 M, n = gc243_Od M + 2 * ∑ k ∈ Icc 1 (M / 2), k := by
  rw [gc243_split_all 2 M (by norm_num), gc243_Od, mul_sum]

lemma gc243_Od_rec (M : ℕ) : gc243_Od M = gc243_C M + 3 * gc243_Od (M / 3) := by
  rw [gc243_Od, gc243_split 3 M (by norm_num), gc243_C, gc243_Od, mul_sum]
  congr 1
  rw [filter_congr fun k _ ↦ show ¬ 2 ∣ 3 * k ↔ ¬ 2 ∣ k by omega]

/-! ### Estimates -/

lemma gc243_A3_est (M : ℕ) : |(gc243_A3 M : ℝ) - (M : ℝ) ^ 2 / 3| ≤ (M : ℝ) := by
  have h1 := gc243_id_rec3 M
  have h2 := gc243_sum_id M
  have h3 := gc243_sum_id (M / 3)
  have hb1 : 3 * (M / 3) ≤ M := Nat.mul_div_le M 3
  have hb2 : M < 3 * (M / 3) + 3 := by omega
  set h := M / 3
  have e : 2 * (gc243_A3 M : ℝ) = M * (M + 1) - 3 * (h * (h + 1)) := by
    have : (2 * gc243_A3 M : ℕ) + 3 * (h * (h + 1)) = M * (M + 1) := by
      rw [← h2, ← h3, h1]; ring
    have := congrArg (fun n : ℕ ↦ (n : ℝ)) this
    push_cast at this; linarith
  have hb1' : 3 * (h : ℝ) ≤ M := by exact_mod_cast hb1
  have hb2' : (M : ℝ) ≤ 3 * h + 2 := by exact_mod_cast (show M ≤ 3 * h + 2 by omega)
  have hh : (0 : ℝ) ≤ h := by positivity
  rw [abs_le]; constructor <;> nlinarith

lemma gc243_Od_est (M : ℕ) : |(gc243_Od M : ℝ) - (M : ℝ) ^ 2 / 4| ≤ (M : ℝ) := by
  have h1 := gc243_id_rec2 M
  have h2 := gc243_sum_id M
  have h3 := gc243_sum_id (M / 2)
  set h := M / 2
  have e : (gc243_Od M : ℝ) = M * (M + 1) / 2 - h * (h + 1) := by
    have : (2 * gc243_Od M : ℕ) + 2 * (h * (h + 1)) = M * (M + 1) := by
      rw [← h2, ← h3, h1]; ring
    have := congrArg (fun n : ℕ ↦ (n : ℝ)) this
    push_cast at this; linarith
  have hb1' : 2 * (h : ℝ) ≤ M := by exact_mod_cast (show 2 * h ≤ M by omega)
  have hb2' : (M : ℝ) ≤ 2 * h + 1 := by exact_mod_cast (show M ≤ 2 * h + 1 by omega)
  have hh : (0 : ℝ) ≤ h := by positivity
  rw [e, abs_le]; constructor <;> nlinarith

lemma gc243_C_est (M : ℕ) : |(gc243_C M : ℝ) - (M : ℝ) ^ 2 / 6| ≤ 3 * (M : ℝ) := by
  have h1 := gc243_Od_rec M
  have e1 := gc243_Od_est M
  have e2 := gc243_Od_est (M / 3)
  set h := M / 3
  have hb1' : 3 * (h : ℝ) ≤ M := by exact_mod_cast (Nat.mul_div_le M 3)
  have hb2' : (M : ℝ) ≤ 3 * h + 2 := by exact_mod_cast (show M ≤ 3 * h + 2 by omega)
  have hh : (0 : ℝ) ≤ h := by positivity
  have e : (gc243_C M : ℝ) = gc243_Od M - 3 * gc243_Od h := by
    have := congrArg (fun n : ℕ ↦ (n : ℝ)) h1
    push_cast at this; linarith
  rw [e]
  rw [abs_le] at e1 e2 ⊢
  constructor <;> nlinarith

/-- The recursion `F(M) = A(M) + F(⌊M/ℓ⌋)` with `A(M) = γ(1 − ℓ⁻²)M² + O(M)` gives
`F(M) = γM² + O(M)`. -/
lemma gc243_rec {F A : ℕ → ℝ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {γ a K : ℝ} (hγ : 0 ≤ γ) (hK0 : 0 ≤ K)
    (hF0 : F 0 = 0) (hrec : ∀ M, F M = A M + F (M / ℓ))
    (hA : ∀ M : ℕ, |A M - γ * (1 - 1 / (ℓ : ℝ) ^ 2) * (M : ℝ) ^ 2| ≤ a * M)
    (hK : a + (2 * γ + K) / ℓ ≤ K) : ∀ M : ℕ, |F M - γ * (M : ℝ) ^ 2| ≤ K * M := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp [hF0]
    have hlt : M / ℓ < M := Nat.div_lt_self hM (by omega)
    have h1 := ih (M / ℓ) hlt
    have h2 := hA M
    have hb1 : M / ℓ * ℓ ≤ M := Nat.div_mul_le_self M ℓ
    have hb2 : M < M / ℓ * ℓ + ℓ := Nat.lt_div_mul_add (by omega)
    set m := M / ℓ
    set L : ℝ := (ℓ : ℝ) with hL
    have hL0 : 0 < L := by rw [hL]; exact_mod_cast (show 0 < ℓ by omega)
    set x : ℝ := (M : ℝ) with hxdef
    set y : ℝ := x / L with hy
    have hxy : x = L * y := by rw [hy]; field_simp
    have hm1 : (m : ℝ) * L ≤ x := by rw [hL, hxdef]; exact_mod_cast hb1
    have hm2 : x < (m : ℝ) * L + L := by rw [hL, hxdef]; exact_mod_cast hb2
    have hmy : (m : ℝ) ≤ y := by rw [hxy] at hm1; nlinarith
    have hym : y < (m : ℝ) + 1 := by rw [hxy] at hm2; nlinarith
    have hm0 : (0 : ℝ) ≤ m := by positivity
    have hy0 : 0 ≤ y := le_trans hm0 hmy
    rw [hrec M]
    have e : A M + F m - γ * x ^ 2 = (A M - γ * (1 - 1 / L ^ 2) * x ^ 2) +
        (F m - γ * (m : ℝ) ^ 2) + γ * ((m : ℝ) ^ 2 - y ^ 2) := by
      rw [hxy]; field_simp; ring
    rw [e]
    have e3 : |γ * ((m : ℝ) ^ 2 - y ^ 2)| ≤ γ * (2 * y) := by
      have hsq : (m : ℝ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hm0 hmy 2
      have h4 : (y - m) * (y + m) ≤ 1 * (y + m) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have hsq2 : y ^ 2 - (m : ℝ) ^ 2 ≤ 2 * y := by nlinarith
      rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hγ (by linarith))]
      nlinarith [mul_le_mul_of_nonneg_left hsq2 hγ]
    have hKm : K * (m : ℝ) ≤ K * y := mul_le_mul_of_nonneg_left hmy hK0
    have hfin : a * x + K * y + γ * (2 * y) ≤ K * x := by
      have hx0 : 0 ≤ x := by positivity
      have := mul_le_mul_of_nonneg_left hK hx0
      have e4 : x * ((2 * γ + K) / L) = K * y + γ * (2 * y) := by rw [hy]; field_simp; ring
      nlinarith
    calc _ ≤ |A M - γ * (1 - 1 / L ^ 2) * x ^ 2| + |F m - γ * (m : ℝ) ^ 2| +
          |γ * ((m : ℝ) ^ 2 - y ^ 2)| := abs_add_three _ _ _
      _ ≤ a * x + K * m + γ * (2 * y) := by gcongr
      _ ≤ K * x := by linarith

lemma gc243_F3_est (M : ℕ) : |(gc243_F3 M : ℝ) - 3 / 8 * (M : ℝ) ^ 2| ≤ 2 * (M : ℝ) := by
  refine gc243_rec (F := fun M ↦ (gc243_F3 M : ℝ)) (A := fun M ↦ (gc243_A3 M : ℝ)) (ℓ := 3)
    (a := 1) (by norm_num) (by norm_num) (by norm_num) (by simp [gc243_F3])
    (fun M ↦ by rw [gc243_F3_rec M]; push_cast; ring) (fun M ↦ ?_) (by norm_num) M
  have := gc243_A3_est M
  convert this using 2 <;> ring

lemma gc243_U_est (M : ℕ) : |(gc243_U M : ℝ) - 3 / 16 * (M : ℝ) ^ 2| ≤ 5 * (M : ℝ) := by
  refine gc243_rec (F := fun M ↦ (gc243_U M : ℝ)) (A := fun M ↦ (gc243_C M : ℝ)) (ℓ := 3)
    (a := 3) (by norm_num) (by norm_num) (by norm_num) (by simp [gc243_U])
    (fun M ↦ by rw [gc243_U_rec M]; push_cast; ring) (fun M ↦ ?_) (by norm_num) M
  have := gc243_C_est M
  convert this using 2; norm_num; ring

lemma gc243_F6_est (M : ℕ) : |(gc243_F6 M : ℝ) - 1 / 4 * (M : ℝ) ^ 2| ≤ 11 * (M : ℝ) := by
  refine gc243_rec (F := fun M ↦ (gc243_F6 M : ℝ)) (A := fun M ↦ (gc243_U M : ℝ)) (ℓ := 2)
    (a := 5) (by norm_num) (by norm_num) (by norm_num) (by simp [gc243_F6])
    (fun M ↦ by rw [gc243_F6_rec M]; push_cast; ring) (fun M ↦ ?_) (by norm_num) M
  have := gc243_U_est M
  convert this using 2; norm_num

/-! ### The degrees -/

lemma gc243_F3_eq (M : ℕ) :
    ∑ d ∈ (Icc 1 M).filter (fun d ↦ Nat.Coprime d 3), M / d * d.totient = gc243_F3 M :=
  gc243_swap _ M

lemma gc243_F6_eq (M : ℕ) :
    ∑ d ∈ (Icc 1 M).filter (fun d ↦ Nat.Coprime d 6), M / d * d.totient = gc243_F6 M :=
  gc243_swap _ M

lemma gc243_natDegree_gχ0 (M : ℕ) :
    2 * (gχ0 M).natDegree + 2 * gd_T M + 2 * gc243_F3 M = M * (M + 1) + 2 * gc243_F6 M := by
  rw [gχ0, gc243_natDegree, ← gc243_F3_eq, ← gc243_F6_eq, gd_T, ← gd_total M]
  simp only [sum_filter]
  rw [← mul_add, ← mul_add, ← mul_add, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun d _ ↦ ?_
  simp only [gc243_cop3, gc243_cop6, Nat.odd_iff]
  split_ifs <;> omega

lemma gc243_natDegree_gρ0 (M : ℕ) : (gρ0 M).natDegree + gc243_F6 M = gd_T M := by
  rw [gρ0, gc243_natDegree, ← gc243_F6_eq, gd_T]
  simp only [sum_filter]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun d _ ↦ ?_
  simp only [gc243_cop6, Nat.odd_iff]
  split_ifs <;> omega

lemma gc243_natDegree_gρ1 (M : ℕ) : (gρ1 M).natDegree + gc243_F6 M = gc243_F3 M := by
  rw [gρ1, gc243_natDegree, ← gc243_F6_eq, ← gc243_F3_eq]
  simp only [sum_filter]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun d _ ↦ ?_
  simp only [gc243_cop6, gc243_cop3, Nat.even_iff]
  split_ifs <;> omega

lemma gc243_natDegree_gχ1 (M : ℕ) : (gχ1 M).natDegree = gc243_F6 (M / 2) := by
  rw [gχ1, gc243_natDegree, ← gc243_F6_eq]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [Nat.div_div_eq_div_mul]

/-- From `|f(M) − cM²| ≤ C M` to `f(M)/M² → c`. -/
lemma gc243_squeeze (f : ℕ → ℝ) (c C : ℝ) (h : ∀ M : ℕ, |f M - c * (M : ℝ) ^ 2| ≤ C * M) :
    Tendsto (fun M : ℕ ↦ f M / (M : ℝ) ^ 2) atTop (𝓝 c) := by
  have h0 : Tendsto (fun M : ℕ ↦ 1 / (M : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hlo : Tendsto (fun M : ℕ ↦ c - C * (1 / (M : ℝ))) atTop (𝓝 (c - C * 0)) :=
    tendsto_const_nhds.sub (h0.const_mul C)
  have hhi : Tendsto (fun M : ℕ ↦ c + C * (1 / (M : ℝ))) atTop (𝓝 (c + C * 0)) :=
    tendsto_const_nhds.add (h0.const_mul C)
  rw [mul_zero, sub_zero] at hlo
  rw [mul_zero, add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with M hM
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hb := abs_le.1 (h M)
    rw [le_div_iff₀ (by positivity)]
    have e : (c - C * (1 / (M : ℝ))) * (M : ℝ) ^ 2 = c * (M : ℝ) ^ 2 - C * M := by field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with M hM
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hb := abs_le.1 (h M)
    rw [div_le_iff₀ (by positivity)]
    have e : (c + C * (1 / (M : ℝ))) * (M : ℝ) ^ 2 = c * (M : ℝ) ^ 2 + C * M := by field_simp
    linarith

/-- `deg g^{(χ,0)}/M² → 1/24`. [formalises: v243 Theorem 262 (χ and ρ, divisor degrees)] -/
theorem tendsto_gχ0 :
    Tendsto (fun M : ℕ ↦ ((gχ0 M).natDegree : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 (1 / 24)) := by
  refine gc243_squeeze _ _ 16 fun M ↦ ?_
  have e := gc243_natDegree_gχ0 M
  have e' : 2 * ((gχ0 M).natDegree : ℝ) + 2 * gd_T M + 2 * gc243_F3 M =
      M * (M + 1) + 2 * gc243_F6 M := by exact_mod_cast e
  have h1 := gd_T_real M
  have h2 := gc243_F3_est M
  have h3 := gc243_F6_est M
  have hM : (0 : ℝ) ≤ M := by positivity
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> nlinarith

/-- `deg g^{(χ,1)}/M² → 1/16`. [formalises: v243 Theorem 262 (χ and ρ, divisor degrees)] -/
theorem tendsto_gχ1 :
    Tendsto (fun M : ℕ ↦ ((gχ1 M).natDegree : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 (1 / 16)) := by
  refine gc243_squeeze _ _ 6 fun M ↦ ?_
  rw [gc243_natDegree_gχ1]
  have h3 := gc243_F6_est (M / 2)
  have hb1 : 2 * ((M / 2 : ℕ) : ℝ) ≤ M := by exact_mod_cast (show 2 * (M / 2) ≤ M by omega)
  have hb2 : (M : ℝ) ≤ 2 * ((M / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show M ≤ 2 * (M / 2) + 1 by omega)
  have hh : (0 : ℝ) ≤ ((M / 2 : ℕ) : ℝ) := by positivity
  rw [abs_le] at h3 ⊢
  constructor <;> nlinarith

/-- `deg g^{(ρ,0)}/M² → 1/12`. [formalises: v243 Theorem 262 (χ and ρ, divisor degrees)] -/
theorem tendsto_gρ0 :
    Tendsto (fun M : ℕ ↦ ((gρ0 M).natDegree : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 (1 / 12)) := by
  refine gc243_squeeze _ _ 13 fun M ↦ ?_
  have e' : ((gρ0 M).natDegree : ℝ) + gc243_F6 M = gd_T M := by
    exact_mod_cast gc243_natDegree_gρ0 M
  have h1 := gd_T_real M
  have h3 := gc243_F6_est M
  rw [abs_le] at h1 h3 ⊢
  constructor <;> nlinarith

/-- `deg g^{(ρ,1)}/M² → 1/8`. [formalises: v243 Theorem 262 (χ and ρ, divisor degrees)] -/
theorem tendsto_gρ1 :
    Tendsto (fun M : ℕ ↦ ((gρ1 M).natDegree : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 (1 / 8)) := by
  refine gc243_squeeze _ _ 13 fun M ↦ ?_
  have e' : ((gρ1 M).natDegree : ℝ) + gc243_F6 M = gc243_F3 M := by
    exact_mod_cast gc243_natDegree_gρ1 M
  have h2 := gc243_F3_est M
  have h3 := gc243_F6_est M
  rw [abs_le] at h2 h3 ⊢
  constructor <;> nlinarith

/-- `deg g^{(χ)}/M² → 5/48`. [formalises: v243 Theorem 262 (χ and ρ, divisor degrees)] -/
theorem tendsto_gχ :
    Tendsto (fun M : ℕ ↦ ((gχ M).natDegree : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 (5 / 48)) := by
  have h := tendsto_gχ0.add tendsto_gχ1
  rw [show (1 / 24 : ℝ) + 1 / 16 = 5 / 48 by norm_num] at h
  refine h.congr fun M ↦ ?_
  rw [gχ, (gχ0_monic M).natDegree_mul (gχ1_monic M)]
  push_cast; ring

/-- `deg g^{(ρ)}/M² → 5/24`. [formalises: v243 Theorem 262 (χ and ρ, divisor degrees)] -/
theorem tendsto_gρ :
    Tendsto (fun M : ℕ ↦ ((gρ M).natDegree : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 (5 / 24)) := by
  have h := tendsto_gρ0.add tendsto_gρ1
  rw [show (1 / 12 : ℝ) + 1 / 8 = 5 / 24 by norm_num] at h
  refine h.congr fun M ↦ ?_
  rw [gρ, (gρ0_monic M).natDegree_mul (gρ1_monic M)]
  push_cast; ring

/-! ### Sizes at `|x| ≤ 1/2` -/

theorem abs_log_gχ0_le {x : ℝ} (hx : |x| ≤ 1 / 2) (M : ℕ) :
    (gχ0 M).eval₂ (Int.castRingHom ℝ) x ≠ 0 ∧
      |Real.log (abs ((gχ0 M).eval₂ (Int.castRingHom ℝ) x))| ≤ 8 * M * (1 + Real.log M) :=
  gd_abs_log_le hx M _ (filter_subset _ _) id fun _ hp ↦ (mem_Icc.1 (mem_filter.1 hp).1).1

theorem abs_log_gρ0_le {x : ℝ} (hx : |x| ≤ 1 / 2) (M : ℕ) :
    (gρ0 M).eval₂ (Int.castRingHom ℝ) x ≠ 0 ∧
      |Real.log (abs ((gρ0 M).eval₂ (Int.castRingHom ℝ) x))| ≤ 8 * M * (1 + Real.log M) :=
  gd_abs_log_le hx M _ (filter_subset _ _) id fun _ hp ↦ (mem_Icc.1 (mem_filter.1 hp).1).1

theorem abs_log_gρ1_le {x : ℝ} (hx : |x| ≤ 1 / 2) (M : ℕ) :
    (gρ1 M).eval₂ (Int.castRingHom ℝ) x ≠ 0 ∧
      |Real.log (abs ((gρ1 M).eval₂ (Int.castRingHom ℝ) x))| ≤ 8 * M * (1 + Real.log M) :=
  gd_abs_log_le hx M _ (filter_subset _ _) id fun _ hp ↦ (mem_Icc.1 (mem_filter.1 hp).1).1

lemma gc243_mono {h M : ℕ} (hh : h ≤ M) :
    8 * (h : ℝ) * (1 + Real.log h) ≤ 8 * M * (1 + Real.log M) := by
  rcases Nat.eq_zero_or_pos h with rfl | h0
  · have := Real.log_natCast_nonneg M
    simp only [CharP.cast_eq_zero, mul_zero, zero_mul]; positivity
  have h1 : (h : ℝ) ≤ M := by exact_mod_cast hh
  have h2 : Real.log h ≤ Real.log M := Real.log_le_log (by exact_mod_cast h0) h1
  have h3 := Real.log_natCast_nonneg h
  gcongr

theorem abs_log_gχ1_le {x : ℝ} (hx : |x| ≤ 1 / 2) (M : ℕ) :
    (gχ1 M).eval₂ (Int.castRingHom ℝ) x ≠ 0 ∧
      |Real.log (abs ((gχ1 M).eval₂ (Int.castRingHom ℝ) x))| ≤ 8 * M * (1 + Real.log M) := by
  have e : gχ1 M = ∏ d ∈ (Icc 1 (M / 2)).filter (fun d ↦ Nat.Coprime d 6),
      cyclotomic d ℤ ^ (M / 2 / d) := by
    rw [gχ1]; exact prod_congr rfl fun d _ ↦ by rw [Nat.div_div_eq_div_mul]
  obtain ⟨h1, h2⟩ := gd_abs_log_le hx (M / 2) ((Icc 1 (M / 2)).filter (fun d ↦ Nat.Coprime d 6))
    (filter_subset _ _) id
    fun _ hp ↦ (mem_Icc.1 (mem_filter.1 hp).1).1
  rw [e]
  exact ⟨h1, h2.trans (gc243_mono (Nat.div_le_self M 2))⟩

lemma gc243_log_mul {x : ℝ} {g h : ℤ[X]} {B : ℝ}
    (hg : g.eval₂ (Int.castRingHom ℝ) x ≠ 0 ∧
      |Real.log (abs (g.eval₂ (Int.castRingHom ℝ) x))| ≤ B)
    (hh : h.eval₂ (Int.castRingHom ℝ) x ≠ 0 ∧
      |Real.log (abs (h.eval₂ (Int.castRingHom ℝ) x))| ≤ B) :
    (g * h).eval₂ (Int.castRingHom ℝ) x ≠ 0 ∧
      |Real.log (abs ((g * h).eval₂ (Int.castRingHom ℝ) x))| ≤ 2 * B := by
  rw [eval₂_mul]
  refine ⟨mul_ne_zero hg.1 hh.1, ?_⟩
  rw [abs_mul, Real.log_mul (abs_ne_zero.2 hg.1) (abs_ne_zero.2 hh.1)]
  linarith [abs_add_le (Real.log (abs (g.eval₂ (Int.castRingHom ℝ) x)))
    (Real.log (abs (h.eval₂ (Int.castRingHom ℝ) x))), hg.2, hh.2]

theorem abs_log_gχ_le {x : ℝ} (hx : |x| ≤ 1 / 2) (M : ℕ) :
    (gχ M).eval₂ (Int.castRingHom ℝ) x ≠ 0 ∧
      |Real.log (abs ((gχ M).eval₂ (Int.castRingHom ℝ) x))| ≤ 16 * M * (1 + Real.log M) := by
  have := gc243_log_mul (abs_log_gχ0_le hx M) (abs_log_gχ1_le hx M)
  rw [gχ]; convert this using 2; ring

theorem abs_log_gρ_le {x : ℝ} (hx : |x| ≤ 1 / 2) (M : ℕ) :
    (gρ M).eval₂ (Int.castRingHom ℝ) x ≠ 0 ∧
      |Real.log (abs ((gρ M).eval₂ (Int.castRingHom ℝ) x))| ≤ 16 * M * (1 + Real.log M) := by
  have := gc243_log_mul (abs_log_gρ0_le hx M) (abs_log_gρ1_le hx M)
  rw [gρ]; convert this using 2; ring

end MockTheta.V243
