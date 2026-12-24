module

public import MockTheta.Z2SchurRoot
import Mathlib.Tactic

/-!
# v261 Lemma P355: the amplitude `𝒲_{[h]}` as a cut-off Rogers–Ramanujan sum

`h` odd, `p` a primitive `h`-th root of unity, `d = (h − 1)/2`,
`𝒲_{[h]}(T; p) = Σ_{n ≤ d} c_n Tⁿ`, `c_n = (−1)ⁿ p^{n(n+1)} (p; p²)_n`. With `Q = p²`:
`𝒲_{[h]}(T; p) = (Q; Q)_d T^d Σ_{m ≤ d} Q^{m²} (p/T)^m / (Q; Q)_m`.
-/

@[expose] public section

open Finset
open scoped QTheory

noncomputable section

namespace MockTheta.Z2

variable {K : Type*} [Field K]

/-- `c_n = (−1)ⁿ p^{n(n+1)} (p; p²)_n`. -/
def zf_c (p : K) (n : ℕ) : K := (-1) ^ n * p ^ (n * (n + 1)) * (p; p ^ 2)_n

/-- `𝒲_{[h]}(T; p) = Σ_{n=0}^{(h−1)/2} c_n Tⁿ`. -/
def zf_W (h : ℕ) (p T : K) : K := ∑ n ∈ range ((h - 1) / 2 + 1), zf_c p n * T ^ n

lemma zf_c_zero (p : K) : zf_c p 0 = 1 := by simp [zf_c]

lemma zf_c_succ (p : K) (n : ℕ) :
    zf_c p (n + 1) = -(p ^ (2 * n + 2) * (1 - p ^ (2 * n + 1))) * zf_c p n := by
  rw [zf_c, zf_c, qPochhammer_succ', ← pow_mul, show p * p ^ (2 * n) = p ^ (2 * n + 1) by ring,
    show (n + 1) * (n + 1 + 1) = n * (n + 1) + (2 * n + 2) by ring, pow_add, pow_succ (-1 : K)]
  ring

/-- Powers of `p` depend only on the exponent modulo `h`. -/
lemma zf_zpow_congr {p : K} {h : ℕ} (hp : p ^ h = 1) {a b : ℤ} (t : ℤ) (hab : a = b + h * t) :
    p ^ a = p ^ b := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · rw [hab]; simp
  have hp0 : p ≠ 0 := by
    rintro rfl; rw [zero_pow hh.ne'] at hp; exact zero_ne_one hp
  rw [hab, zpow_add₀ hp0, zpow_mul, zpow_natCast, hp, one_zpow, mul_one]

variable {h : ℕ} {p : K}

/-- `c_n (Q; Q)_{d−n} = Q^{n(n−d)} (Q; Q)_d` for `n ≤ d`, `Q = p²`. -/
lemma zf_c_mul (hp : IsPrimitiveRoot p h) (hodd : Odd h) {n : ℕ} (hn : n ≤ (h - 1) / 2) :
    zf_c p n * (p ^ 2; p ^ 2)_((h - 1) / 2 - n) =
      p ^ (2 * ((n : ℤ) * (n - (((h - 1) / 2 : ℕ) : ℤ)))) * (p ^ 2; p ^ 2)_((h - 1) / 2) := by
  obtain ⟨d, rfl⟩ := hodd
  have hd : (2 * d + 1 - 1) / 2 = d := by omega
  rw [hd] at hn ⊢
  have hp0 : p ≠ 0 := hp.ne_zero (by omega)
  have hph := hp.pow_eq_one
  induction n with
  | zero => simp [zf_c_zero]
  | succ n ih =>
    have ih := ih (by omega)
    rw [zf_c_succ]
    obtain ⟨k, hk⟩ : ∃ k, d - n = k + 1 := ⟨d - n - 1, by omega⟩
    rw [hk, qPochhammer_succ'] at ih
    rw [show d - (n + 1) = k by omega]
    -- `1 − p^{2n+1} = −p^{2n+1} (1 − Q^{d−n})`
    have e : 1 - p ^ (2 * n + 1) = -p ^ (2 * n + 1) * (1 - p ^ 2 * (p ^ 2) ^ k) := by
      have : p ^ (2 * n + 1) * (p ^ 2 * (p ^ 2) ^ k) = 1 := by
        rw [← pow_mul, ← pow_add, ← pow_add, show 2 * n + 1 + (2 + 2 * k) = 2 * d + 1 by omega,
          hph]
      linear_combination -this
    have e2 : p ^ (2 * ((((n + 1 : ℕ) : ℤ)) * ((n + 1 : ℕ) - (d : ℤ)))) =
        p ^ (4 * n + 3) * p ^ (2 * ((n : ℤ) * (n - d))) := by
      rw [← zpow_natCast, ← zpow_add₀ hp0]
      exact zf_zpow_congr hph (-1) (by push_cast; ring)
    rw [e2, mul_assoc _ (p ^ (2 * ((n : ℤ) * (n - d)))), ← ih, e]
    ring

/-- **Lemma P355** (v261): `𝒲_{[h]}(T; p) = (Q; Q)_d T^d G_d(p/T; Q)`, `Q = p²`,
`G_d(x; Q) = Σ_{m ≤ d} Q^{m²} x^m / (Q; Q)_m`, `d = (h − 1)/2`.

Scope: in a field `K`; `p` a primitive `h`-th root of unity, `h` odd, `T ≠ 0`. Nothing omitted.

[formalises: v261 Lemma P355] -/
theorem lemmaP355 (hp : IsPrimitiveRoot p h) (hodd : Odd h) {T : K} (hT : T ≠ 0) :
    zf_W h p T = (p ^ 2; p ^ 2)_((h - 1) / 2) * T ^ ((h - 1) / 2) *
      ∑ m ∈ range ((h - 1) / 2 + 1), (p ^ 2) ^ (m ^ 2) * (p / T) ^ m / (p ^ 2; p ^ 2)_m := by
  have hh : 0 < h := hodd.pos
  have hQ : IsPrimitiveRoot (p ^ 2) h :=
    hp.pow_of_coprime 2 hodd.coprime_two_right.symm
  have hp0 : p ≠ 0 := hp.ne_zero hh.ne'
  set d := (h - 1) / 2 with hd
  have hdh : 2 * d + 1 = h := by obtain ⟨k, rfl⟩ := hodd; omega
  have hne : ∀ j ≤ d, (p ^ 2; p ^ 2)_j ≠ 0 := fun j hj ↦ zf_qPoch_ne_zero hQ (by omega)
  rw [zf_W, ← sum_range_reflect, mul_sum]
  refine sum_congr rfl fun n hn ↦ ?_
  have hn' : n ≤ d := by rw [mem_range] at hn; omega
  set m := d + 1 - 1 - n
  have hm : m = d - n := rfl
  have hc := zf_c_mul hp hodd (show d - n ≤ (h - 1) / 2 by omega)
  rw [← hd, show d - (d - n) = n by omega] at hc
  have hc' : zf_c p m = p ^ (2 * (((d - n : ℕ) : ℤ) * ((d - n : ℕ) - (d : ℤ)))) *
      (p ^ 2; p ^ 2)_d / (p ^ 2; p ^ 2)_n := by
    rw [eq_div_iff (hne n hn'), hm, hc]
  rw [hc']
  have hT' : T ^ m * T ^ n = T ^ d := by rw [← pow_add]; congr 1; omega
  have ez : p ^ (2 * (((d - n : ℕ) : ℤ) * ((d - n : ℕ) - (d : ℤ)))) =
      (p ^ 2) ^ (n ^ 2) * p ^ n := by
    rw [← pow_mul, ← pow_add, ← zpow_natCast]
    refine zf_zpow_congr hp.pow_eq_one (-n) ?_
    push_cast [Nat.cast_sub hn']
    rw [← hdh]; push_cast; ring
  rw [ez, div_pow, ← hT']
  field_simp

end MockTheta.Z2

end
