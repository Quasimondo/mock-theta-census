module

public import MockTheta.N77R11P3a
public import QSeries.Analytic.QPochhammerHolo
public import Mathlib.Analysis.SumOverResidueClass
import Mathlib.Tactic

/-!
# v281 Lemma P391: the residue-class splitting of `ω₀(p^{n+1})`

At an odd cusp, `p = ζe^{−t}` (`ζ = e(h/k)`, `k` odd), `q = p²`, `Re t > 0`: splitting
`s = kj + r` in `ω₀(p^{n+1}) = Σ_s p^{s(s+1)/2 + s(n+1)}/(q; q)_s` and writing
`1/(q; q)_s = (q^{s+1}; q)_∞/(q; q)_∞`,

  `ω₀(p^{n+1}) = Σ_{r<k} ζ^{r(r+1)/2 + r(n+1)}/(q; q)_∞ · Σ_{j≥0} F_r(j)`   (`n77_r12_dec`),

  `F_r(z) = exp(−t[k²z²/2 + k(r + n + 3/2)z + r(r+1)/2 + r(n+1)])·(e^{−2ktz}q^{r+1}; q)_∞`,

an entire function of `z` (`n77_r12_F`, `n77_r12_F_differentiable`); `F_r(j) = …(q^{kj+r+1}; q)_∞`
since `q^k = e^{−2kt}`.
-/

open Complex Finset Filter Topology QSeries.Modular QSeries.Analytic MockTheta.N74
open MockTheta.V118C
open scoped QTheory Real

@[expose] public section

noncomputable section

namespace MockTheta.N77

/-- `q = p²`, `p = e(h/k)e^{−t}`. -/
def n77_r12_q (h : ℤ) (k : ℕ) (t : ℂ) : ℂ := cuspQ h k t ^ 2

/-- The phase exponent `r(r+1)/2 + r(n+1)`. -/
def n77_r12_c (n r : ℕ) : ℕ := (r + 1).choose 2 + r * (n + 1)

/-- `F_r(z) = exp(−t[k²z²/2 + k(r+n+3/2)z + c_r])·(e^{−2ktz}q^{r+1}; q)_∞`. -/
def n77_r12_F (h : ℤ) (k n r : ℕ) (t z : ℂ) : ℂ :=
  cexp (-(t * ((k : ℂ) ^ 2 * z ^ 2 / 2 + k * ((r : ℂ) + n + 3 / 2) * z + (n77_r12_c n r : ℂ)))) *
    qPochhammerInf (cexp (-(2 * k * t * z)) * n77_r12_q h k t ^ (r + 1)) (n77_r12_q h k t)

lemma n77_r12_norm_q (h : ℤ) (k : ℕ) (t : ℂ) : ‖n77_r12_q h k t‖ = Real.exp (-(2 * t.re)) := by
  rw [n77_r12_q, norm_pow, norm_cuspQ, ← Real.exp_nat_mul]; ring_nf

lemma n77_r12_norm_q_lt (h : ℤ) (k : ℕ) {t : ℂ} (ht : 0 < t.re) : ‖n77_r12_q h k t‖ < 1 := by
  rw [n77_r12_norm_q, Real.exp_lt_one_iff]; linarith

lemma n77_r12_F_differentiable (h : ℤ) (k n r : ℕ) {t : ℂ} (ht : 0 < t.re) :
    Differentiable ℂ (n77_r12_F h k n r t) := by
  unfold n77_r12_F
  have hq := differentiable_qPochhammerInf (n77_r12_norm_q_lt h k ht)
  exact (by fun_prop : Differentiable ℂ fun z : ℂ ↦ cexp (-(t * ((k : ℂ) ^ 2 * z ^ 2 / 2 +
    k * ((r : ℂ) + n + 3 / 2) * z + (n77_r12_c n r : ℂ))))).mul
    (hq.comp (by fun_prop : Differentiable ℂ fun z : ℂ ↦
      cexp (-(2 * k * t * z)) * n77_r12_q h k t ^ (r + 1)))

lemma n77_r12_zeta_pow_k {h : ℤ} {k : ℕ} (hk : k ≠ 0) : qOf ((h : ℂ) / k) ^ k = 1 := by
  rw [qOf_pow, show (k : ℂ) * ((h : ℂ) / k) = (h : ℂ) by field_simp]; exact qOf_int h

/-- `q^{kj} = e^{−2ktj}`. -/
lemma n77_r12_q_pow_kj {h : ℤ} {k : ℕ} (hk : k ≠ 0) (t : ℂ) (j : ℕ) :
    n77_r12_q h k t ^ (k * j) = cexp (-(2 * k * t * j)) := by
  rw [n77_r12_q, ← pow_mul, cuspQ_pow, show 2 * (k * j) = k * (2 * j) by ring, pow_mul,
    n77_r12_zeta_pow_k hk, one_pow, one_mul]
  congr 1; push_cast; ring

/-- `ζ^{s(s+1)/2 + s(n+1)} = ζ^{c_r}` for `s = kj + r`, `k` odd. -/
lemma n77_r12_zeta_phase {h : ℤ} {k : ℕ} (hk : Odd k) (n r j : ℕ) :
    qOf ((h : ℂ) / k) ^ ((k * j + r + 1).choose 2 + (k * j + r) * (n + 1)) =
      qOf ((h : ℂ) / k) ^ n77_r12_c n r := by
  have hk0 : k ≠ 0 := by obtain ⟨m, rfl⟩ := hk; omega
  set M := (k * j + r + 1).choose 2 + (k * j + r) * (n + 1)
  have tc : ∀ m : ℕ, 2 * (m + 1).choose 2 = (m + 1) * m := fun m ↦ by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_div_cancel']
    exact (mul_comm m (m + 1) ▸ Nat.even_mul_succ_self m).two_dvd
  set X := j * (k * j + 2 * r + 1) + 2 * j * (n + 1)
  have h2 : 2 * M = 2 * n77_r12_c n r + k * X := by
    simp only [M, n77_r12_c, X, Nat.mul_add, tc (k * j + r), tc r]
    ring
  have hle : n77_r12_c n r ≤ M := by
    have : 2 * n77_r12_c n r ≤ 2 * M := by omega
    omega
  have hdvd : k ∣ M - n77_r12_c n r := by
    have e : 2 * (M - n77_r12_c n r) = k * X := by rw [Nat.mul_sub]; omega
    have : k ∣ 2 * (M - n77_r12_c n r) := ⟨X, e⟩
    exact (Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_comm.1
      ((Nat.coprime_two_left).2 hk)) this)
  obtain ⟨d, hd⟩ := hdvd
  rw [show M = n77_r12_c n r + k * d by omega, pow_add, pow_mul, n77_r12_zeta_pow_k hk0, one_pow,
    mul_one]

lemma n77_r12_qq_ne (h : ℤ) (k : ℕ) {t : ℂ} (ht : 0 < t.re) :
    qPochhammerInf (n77_r12_q h k t) (n77_r12_q h k t) ≠ 0 := by
  have hq := n77_r12_norm_q_lt h k ht
  refine qPochhammerInf_ne_zero _ hq fun i hi ↦ ?_
  have : ‖n77_r12_q h k t * n77_r12_q h k t ^ i‖ < 1 := by
    rw [← pow_succ', norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
  rw [hi, norm_one] at this; exact lt_irrefl _ this

/-- The term `s = kj + r` of `ω₀(p^{n+1})`. -/
lemma n77_r12_term {h : ℤ} {k : ℕ} (hk : Odd k) {t : ℂ} (ht : 0 < t.re) (n r j : ℕ) :
    cωt (cuspQ h k t) (cuspQ h k t ^ (n + 1)) (k * j + r) =
      qOf ((h : ℂ) / k) ^ n77_r12_c n r /
        qPochhammerInf (n77_r12_q h k t) (n77_r12_q h k t) * n77_r12_F h k n r t j := by
  have hk0 : k ≠ 0 := by obtain ⟨m, rfl⟩ := hk; omega
  have hq := n77_r12_norm_q_lt h k ht
  have hD := n77_r12_qq_ne h k ht
  obtain ⟨q, hqd⟩ : ∃ q, q = n77_r12_q h k t := ⟨_, rfl⟩
  rw [← hqd] at hq hD
  set s := k * j + r
  -- `1/(q; q)_s = (q^{s+1}; q)_∞/(q; q)_∞`
  have hsplit := qPochhammerInf_eq_qPochhammer_mul q hq s
  have hs0 : qPochhammer q q s ≠ 0 := fun h0 ↦ hD (by rw [hsplit, h0, zero_mul])
  have harg : q * q ^ s = cexp (-(2 * k * t * j)) * q ^ (r + 1) := by
    rw [hqd, ← n77_r12_q_pow_kj hk0, ← pow_succ', ← pow_add]; congr 1
  -- the power of `p`
  have hp : cuspQ h k t ^ (s + 1).choose 2 * (cuspQ h k t ^ (n + 1)) ^ s =
      qOf ((h : ℂ) / k) ^ n77_r12_c n r * cexp (-(t * ((k : ℂ) ^ 2 * (j : ℂ) ^ 2 / 2 +
        k * ((r : ℂ) + n + 3 / 2) * j + (n77_r12_c n r : ℂ)))) := by
    rw [← pow_mul, ← pow_add, cuspQ_pow, mul_comm (n + 1) s, n77_r12_zeta_phase hk n r j]
    congr 2
    simp only [s, n77_r12_c]
    push_cast
    rw [Nat.cast_choose_two, Nat.cast_choose_two]
    push_cast
    ring
  have hA : qPochhammerInf (cexp (-(2 * k * t * j)) * q ^ (r + 1)) q ≠ 0 := by
    intro h0; apply hD; rw [hsplit, harg, h0, mul_zero]
  have hA' : qPochhammerInf (cexp (-(k * t * j * 2)) * q ^ (r + 1)) q ≠ 0 := by
    convert hA using 4; ring
  rw [cωt, ← n77_r12_q, ← hqd, hp, n77_r12_F, ← hqd, hsplit, harg]
  field_simp

/-- `j ↦ F_r(j)` is summable. -/
lemma n77_r12_F_summable {h : ℤ} {k : ℕ} (hk : Odd k) {t : ℂ} (ht : 0 < t.re) (n r : ℕ) :
    Summable fun j : ℕ ↦ n77_r12_F h k n r t j := by
  have hk0 : k ≠ 0 := by obtain ⟨m, rfl⟩ := hk; omega
  have hp := norm_cuspQ_lt_one h k ht
  have hs := (summable_cωt hp (cuspQ h k t ^ (n + 1))).comp_injective
    (i := fun j : ℕ ↦ k * j + r) (fun a b hab ↦ by
      simp only at hab; exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk0) (by omega))
  have hc : qOf ((h : ℂ) / k) ^ n77_r12_c n r /
      qPochhammerInf (n77_r12_q h k t) (n77_r12_q h k t) ≠ 0 := by
    refine div_ne_zero (pow_ne_zero _ ?_) (n77_r12_qq_ne h k ht)
    rw [qOf]; exact Complex.exp_ne_zero _
  refine (hs.mul_left (qOf ((h : ℂ) / k) ^ n77_r12_c n r /
      qPochhammerInf (n77_r12_q h k t) (n77_r12_q h k t))⁻¹).congr fun j ↦ ?_
  simp only [Function.comp_apply, n77_r12_term hk ht]
  have h1 : qOf ((h : ℂ) / k) ^ n77_r12_c n r ≠ 0 := pow_ne_zero _ (by
    rw [qOf]; exact Complex.exp_ne_zero _)
  have h2 := n77_r12_qq_ne h k ht
  field_simp

/-- **The residue-class splitting** `ω₀(p^{n+1}) = Σ_{r<k} ζ^{c_r}/(q; q)_∞·Σ_j F_r(j)`. -/
theorem n77_r12_dec {h : ℤ} {k : ℕ} (hk : Odd k) {t : ℂ} (ht : 0 < t.re) (n : ℕ) :
    n74_d_a (cuspQ h k t) n = ∑ r ∈ range k, qOf ((h : ℂ) / k) ^ n77_r12_c n r /
      qPochhammerInf (n77_r12_q h k t) (n77_r12_q h k t) * ∑' j : ℕ, n77_r12_F h k n r t j := by
  have hk0 : k ≠ 0 := by obtain ⟨a, rfl⟩ := hk; omega
  have hp := norm_cuspQ_lt_one h k ht
  have : NeZero k := ⟨hk0⟩
  rw [n74_d_a, cω, show cuspQ h k t ^ ((n : ℤ) + 1) = cuspQ h k t ^ (n + 1) by
    rw [← zpow_natCast]; push_cast; rfl]
  rw [Nat.sumByResidueClasses (summable_cωt hp _) k]
  have hZ : ∀ g : ℕ → ℂ, ∑ j : ZMod k, g j.val = ∑ r ∈ range k, g r := by
    intro g
    rw [Finset.sum_range]
    refine Fintype.sum_bijective (fun j : ZMod k ↦ (⟨j.val, ZMod.val_lt j⟩ : Fin k))
      ⟨fun a b hab ↦ ZMod.val_injective k (by simpa using congrArg Fin.val hab),
        fun i ↦ ⟨(i.val : ZMod k), by ext; simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.2]⟩⟩
      _ _ fun j ↦ rfl
  rw [hZ (fun r ↦ ∑' i, cωt (cuspQ h k t) (cuspQ h k t ^ (n + 1)) (r + k * i))]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  rw [show r + k * j = k * j + r from add_comm _ _, n77_r12_term hk ht]

end MockTheta.N77
