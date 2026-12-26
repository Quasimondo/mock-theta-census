module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-!
# Sums of the second Bernoulli function over arithmetic progressions

With `B₂(u) = u² − u + 1/6` (`bernTwo`) and `{·}` the fractional part:

* `sum_bernTwo_add_div`: `Σ_{r<n} B₂((r + s)/n) = B₂(s)/n` (a polynomial identity);
* `sum_bernTwo_fract`: the distribution relation `Σ_{i<n} B₂({w + i/n}) = B₂({nw})/n`;
* `sum_bernTwo_fract_progression`: for `k ≥ 1`, `u, v ∈ ℤ` and `g = gcd(v, k)`,
  `Σ_{j<k} B₂({(u + vj)/k}) = (g²/k)·B₂({u/g})`.
-/

@[expose] public section

open Finset

noncomputable section

namespace QSeries.Modular

/-- The second Bernoulli polynomial `B₂(u) = u² − u + 1/6`. -/
def bernTwo (u : ℝ) : ℝ := u ^ 2 - u + 1 / 6

lemma sum_range_sq_real (n : ℕ) :
    ∑ r ∈ range n, ((r : ℝ)) ^ 2 = (n - 1) * n * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_range_real (n : ℕ) : ∑ r ∈ range n, (r : ℝ) = (n - 1) * n / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- `Σ_{r<n} B₂((r + s)/n) = B₂(s)/n`. -/
theorem sum_bernTwo_add_div {n : ℕ} (hn : 0 < n) (s : ℝ) :
    ∑ r ∈ range n, bernTwo ((r + s) / n) = bernTwo s / n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : ∀ r : ℕ, bernTwo ((r + s) / n) =
      ((r : ℝ) ^ 2 + 2 * s * r + s ^ 2) / n ^ 2 - (r + s) / n + 1 / 6 := fun r ↦ by
    simp only [bernTwo]; field_simp; ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← sum_div, sum_const, card_range,
    nsmul_eq_mul, ← mul_sum, sum_range_sq_real, sum_range_real]
  simp only [bernTwo]
  field_simp
  ring

/-- `T(w) = Σ_{i<n} F({w + i/n})` is `1/n`-periodic. -/
lemma sum_fract_add_inv {n : ℕ} (F : ℝ → ℝ) (w : ℝ) :
    ∑ i ∈ range n, F (Int.fract (w + 1 / n + i / n)) =
      ∑ i ∈ range n, F (Int.fract (w + i / n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 := sum_range_succ (fun i : ℕ ↦ F (Int.fract (w + i / n))) n
  have h2 := sum_range_succ' (fun i : ℕ ↦ F (Int.fract (w + i / n))) n
  have e : ∀ i : ℕ, w + 1 / n + i / n = w + ((i + 1 : ℕ) : ℝ) / n := fun i ↦ by
    push_cast; ring
  have hlast : F (Int.fract (w + (n : ℝ) / n)) = F (Int.fract (w + ((0 : ℕ) : ℝ) / n)) := by
    rw [div_self hn', Int.fract_add_one]; simp
  simp only [e]
  linarith

lemma sum_fract_add_int {n : ℕ} (F : ℝ → ℝ) (w : ℝ) (m : ℤ) :
    ∑ i ∈ range n, F (Int.fract (w + m / n + i / n)) =
      ∑ i ∈ range n, F (Int.fract (w + i / n)) := by
  induction m using Int.induction_on generalizing w with
  | zero => simp
  | succ m ih =>
    rw [← ih w, ← sum_fract_add_inv F (w + ((m : ℤ) : ℝ) / n)]
    congr 1; ext i; congr 3; push_cast; ring
  | pred m ih =>
    rw [← ih w, ← sum_fract_add_inv F (w + ((-(m : ℤ) - 1 : ℤ) : ℝ) / n)]
    congr 1; ext i; congr 3; push_cast; ring

/-- **Distribution relation** `Σ_{i<n} B₂({w + i/n}) = B₂({nw})/n`. -/
theorem sum_bernTwo_fract {n : ℕ} (hn : 0 < n) (w : ℝ) :
    ∑ i ∈ range n, bernTwo (Int.fract (w + i / n)) = bernTwo (Int.fract (n * w)) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set s := Int.fract (n * w)
  set m := ⌊(n : ℝ) * w⌋
  have hw : w = s / n + m / n := by
    simp only [s, m]; rw [← add_div, Int.fract_add_floor]; field_simp
  rw [hw, sum_fract_add_int bernTwo (s / n) m, ← sum_bernTwo_add_div hn s]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.1 hi
  have hs0 := Int.fract_nonneg ((n : ℝ) * w)
  have hs1 := Int.fract_lt_one ((n : ℝ) * w)
  rw [show s / n + i / n = (i + s) / n by ring, Int.fract_eq_self.2 ⟨by positivity, by
    rw [div_lt_one hn']; linarith⟩]

/-- `Σ_{j < gK} f j = g·Σ_{j<K} f j` for `K`-periodic `f`. -/
lemma sum_range_mul_periodic {K : ℕ} (f : ℕ → ℝ) (hf : ∀ j, f (j + K) = f j) (g : ℕ) :
    ∑ j ∈ range (g * K), f j = g * ∑ j ∈ range K, f j := by
  have hp : ∀ a j, f (a * K + j) = f j := by
    intro a; induction a with
    | zero => simp
    | succ a ih => intro j; rw [show (a + 1) * K + j = (a * K + j) + K by ring, hf, ih]
  induction g with
  | zero => simp
  | succ g ih =>
    rw [show (g + 1) * K = g * K + K by ring, sum_range_add, ih]
    simp only [hp]; push_cast; ring

/-- Multiplication by `v` coprime to `K` permutes the residues: `Σ_{j<K} F({w + vj/K}) =
Σ_{j<K} F({w + j/K})`. -/
lemma sum_fract_mul_coprime {K : ℕ} (hK : 0 < K) (F : ℝ → ℝ) (w : ℝ) {v : ℤ}
    (hv : IsCoprime v K) :
    ∑ j ∈ range K, F (Int.fract (w + v * j / K)) = ∑ j ∈ range K, F (Int.fract (w + j / K)) := by
  have hK' : (K : ℤ) ≠ 0 := by exact_mod_cast hK.ne'
  have hKr : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  let σ : ℕ → ℕ := fun j ↦ ((v * j) % K).toNat
  have hσ : ∀ j, ((σ j : ℕ) : ℤ) = (v * j) % K := fun j ↦
    Int.toNat_of_nonneg (Int.emod_nonneg _ hK')
  have hmem : ∀ j ∈ range K, σ j ∈ range K := fun j _ ↦ by
    rw [mem_range, ← Int.ofNat_lt, hσ]; exact Int.emod_lt_of_pos _ (by exact_mod_cast hK)
  have hinj : Set.InjOn σ (range K) := by
    intro a ha b hb hab
    have ha' : (a : ℤ) < K := by exact_mod_cast mem_range.1 ha
    have hb' : (b : ℤ) < K := by exact_mod_cast mem_range.1 hb
    have h1 : (v * a) % K = (v * b) % K := by rw [← hσ, ← hσ, hab]
    have h2 : (K : ℤ) ∣ v * (a - b) := by
      rw [mul_sub]; exact Int.ModEq.dvd h1.symm
    have h3 : (K : ℤ) ∣ (a - b) := hv.symm.dvd_of_dvd_mul_left h2
    have h4 : (a : ℤ) - b = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd h3 ?_
      rw [abs_lt]; constructor <;> omega
    exact_mod_cast (sub_eq_zero.1 h4)
  have hsurj : Set.SurjOn σ (range K) (range K) := by
    have := Finset.surj_on_of_inj_on_of_card_le (s := range K) (t := range K)
      (fun j hj ↦ σ j) (fun j hj ↦ hmem j hj) (fun a b ha hb h ↦ hinj ha hb h) le_rfl
    intro b hb
    obtain ⟨a, ha, h⟩ := this b hb
    exact ⟨a, ha, h.symm⟩
  refine sum_nbij σ hmem hinj hsurj ?_
  intro j _
  congr 1
  have hd : (v * j : ℤ) = (v * j) % K + K * ((v * j) / K) := (Int.emod_add_mul_ediv _ _).symm
  have : w + (v : ℝ) * j / K = w + ((σ j : ℕ) : ℝ) / K + (((v * j) / K : ℤ) : ℝ) := by
    have hc : ((σ j : ℕ) : ℝ) = (((v * j) % K : ℤ) : ℝ) := by exact_mod_cast hσ j
    rw [hc]
    have hd' : (v : ℝ) * j = (((v * j) % K : ℤ) : ℝ) + K * (((v * j) / K : ℤ) : ℝ) := by
      exact_mod_cast hd
    rw [hd']; field_simp; ring
  rw [this, Int.fract_add_intCast]

/-- **`Σ_{j<k} B₂({(u + vj)/k}) = (g²/k)·B₂({u/g})`** with `g = gcd(v, k)`. -/
theorem sum_bernTwo_fract_progression {k : ℕ} (hk : 0 < k) (u v : ℤ) :
    ∑ j ∈ range k, bernTwo (Int.fract ((u + v * j) / k)) =
      ((Int.gcd v k : ℕ) : ℝ) ^ 2 / k * bernTwo (Int.fract (u / (Int.gcd v k : ℕ))) := by
  set g := Int.gcd v k with hg
  have hg0 : 0 < g := Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast hk.ne')
  obtain ⟨K, hK⟩ : (g : ℤ) ∣ (k : ℤ) := Int.gcd_dvd_right _ _
  obtain ⟨v', hv'⟩ : (g : ℤ) ∣ v := Int.gcd_dvd_left _ _
  have hKpos : 0 < K := by
    by_contra h; push Not at h
    have : (k : ℤ) ≤ 0 := by rw [hK]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    omega
  obtain ⟨K', rfl⟩ : ∃ K' : ℕ, K = K' := ⟨K.toNat, (Int.toNat_of_nonneg hKpos.le).symm⟩
  have hK'pos : 0 < K' := by exact_mod_cast hKpos
  have hkK : k = g * K' := by exact_mod_cast hK
  have hcop : IsCoprime v' K' := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have h := Int.gcd_div_gcd_div_gcd (show 0 < Int.gcd v k from hg0)
    rw [← hg] at h
    have e1 : v / (g : ℤ) = v' := by rw [hv']; exact Int.mul_ediv_cancel_left _ (by omega)
    have e2 : (k : ℤ) / (g : ℤ) = K' := by rw [hK]; exact Int.mul_ediv_cancel_left _ (by omega)
    rw [e1, e2] at h; exact h
  have hgr : (g : ℝ) ≠ 0 := by exact_mod_cast hg0.ne'
  have hKr : (K' : ℝ) ≠ 0 := by exact_mod_cast hK'pos.ne'
  have hkr : (k : ℝ) = g * K' := by exact_mod_cast hkK
  have hvr : (v : ℝ) = g * v' := by exact_mod_cast hv'
  have e : ∀ j : ℕ, (u + v * j : ℝ) / k = u / k + v' * j / K' := fun j ↦ by
    rw [hkr, hvr]; field_simp
  simp only [e]
  rw [hkK, sum_range_mul_periodic _ (fun j ↦ by
      rw [show ((j + K' : ℕ) : ℝ) = j + K' by push_cast; ring,
        show (u : ℝ) / ↑(g * K') + v' * (j + K') / K' =
          (u : ℝ) / ↑(g * K') + v' * j / K' + ((v' : ℤ) : ℝ) by field_simp; ring,
        Int.fract_add_intCast]),
    sum_fract_mul_coprime hK'pos bernTwo _ hcop, sum_bernTwo_fract hK'pos]
  have : (K' : ℝ) * (u / ↑(g * K')) = u / g := by push_cast; field_simp
  rw [this]; push_cast; field_simp

end QSeries.Modular
