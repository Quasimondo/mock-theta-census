module

public import MockTheta.N77AE1Cor158
public import QSeries.Ball.RootOfUnity
import Mathlib.Tactic

/-!
# `|σ(ζ)| ≥ 2` at the primitive roots of unity of order `q`, by ball arithmetic

`σ(ζ) = 2Σ_{n<q}(−1)^n(ζ; ζ)_n` at a primitive `q`-th root `ζ` (`n77_ae1_sigM_two`). The
recursion `(ζ^n, (−1)^n(ζ; ζ)_n, Σ_{i<n}(−1)^i(ζ; ζ)_i)` runs on balls at scale `2¹²⁸`
(`n77_ah1_sst`), for every `ζ = e^{2πik/q}`, `gcd(k, q) = 1` (`QSeries.Ball.powLoop`), and
`n77_ah1_chkqr q i n` checks `|Σ| ≥ 1` for `i ≤ k < i + n`; `k > q/2` by conjugation. The
kernel checks are in `N77AH1SigA`–`N77AH1SigF`.
-/

@[expose] public section

open Complex Finset QSeries.Ball
open scoped Real QTheory

noncomputable section

namespace MockTheta.N77

open MockTheta.N6 CBall

/-- The last part of a step, with `ζ^{n+1}` already computed. -/
def n77_ah1_sfin (pw a s : CBall) : CBall × CBall × CBall :=
  (pw, mulS0 S128 a (add pw (neg (oneS S128))), add s a)

/-- One step `n ↦ n + 1` of `(ζ^n, (−1)^n(ζ; ζ)_n, Σ_{i<n}(−1)^i(ζ; ζ)_i)` on balls. -/
def n77_ah1_sstep (z : CBall) (t : CBall × CBall × CBall) : CBall × CBall × CBall :=
  match t with
  | (pw, a, s) => n77_ah1_sfin (mulS0 S128 pw z) a s

/-- `(ζ^n, (−1)^n(ζ; ζ)_n, Σ_{i<n}(−1)^i(ζ; ζ)_i)` on balls. -/
def n77_ah1_sst (z : CBall) : ℕ → CBall × CBall × CBall
  | 0 => (oneS S128, oneS S128, zero)
  | n + 1 => n77_ah1_sstep z (n77_ah1_sst z n)

lemma n77_ah1_mem_sst {ζ : ℂ} {z : CBall} (hz : MemS S128 ζ z) (n : ℕ) :
    MemS S128 (ζ ^ n) (n77_ah1_sst z n).1 ∧
    MemS S128 ((-1) ^ n * (ζ; ζ)_n) (n77_ah1_sst z n).2.1 ∧
    MemS S128 (∑ i ∈ range n, (-1) ^ i * (ζ; ζ)_i) (n77_ah1_sst z n).2.2 := by
  induction n with
  | zero =>
    simp only [n77_ah1_sst, pow_zero, qPochhammer, range_zero, prod_empty, mul_one, sum_empty]
    exact ⟨mem_oneS S128_pos, mem_oneS S128_pos, mem_zeroS⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rcases e : n77_ah1_sst z n with ⟨pw, a, s⟩
    rw [e] at h1 h2 h3
    simp only [n77_ah1_sst, e, n77_ah1_sstep, n77_ah1_sfin]
    have hp := mem_mulS0 S128_pos h1 hz
    rw [← pow_succ] at hp
    refine ⟨hp, ?_, ?_⟩
    · have := mem_mulS0 S128_pos h2 (mem_addS hp (mem_negS (mem_oneS S128_pos)))
      convert this using 1
      simp only [qPochhammer, prod_range_succ, pow_succ]
      ring
    · rw [sum_range_succ]
      exact mem_addS h3 h2

/-- At `k`: either `gcd(k, q) ≠ 1`, or `|Σ_{n<q}(−1)^n(ζ; ζ)_n| ≥ 1` on the ball. -/
def n77_ah1_sigOK (q k : ℕ) (z : CBall) : Bool :=
  Nat.gcd k q != 1 || absGe (n77_ah1_sst z q).2.2 S128

/-- `w^i` on balls, by `mulS0` (the same balls as in `powLoop`). -/
def n77_ah1_powM (w : CBall) : ℕ → CBall
  | 0 => oneS S128
  | i + 1 => mulS0 S128 (n77_ah1_powM w i) w

lemma n77_ah1_mem_powM {u : ℂ} {w : CBall} (hw : MemS S128 u w) (i : ℕ) :
    MemS S128 (u ^ i) (n77_ah1_powM w i) := by
  induction i with
  | zero => simpa [n77_ah1_powM] using mem_oneS S128_pos
  | succ i ih => rw [pow_succ]; exact mem_mulS0 S128_pos ih hw

/-- The check for `e^{2πik/q}`, `i ≤ k < i + n`. -/
def n77_ah1_chkqr (q i n : ℕ) : Bool :=
  (rootB128 q).isSome && powLoop (n77_ah1_sigOK q) ((rootB128 q).getD zero) n i
    (n77_ah1_powM ((rootB128 q).getD zero) i)

lemma n77_ah1_chkqr_spec {q i n : ℕ} (hc : n77_ah1_chkqr q i n = true) :
    ∃ w, rootB128 q = some w ∧
      powLoop (n77_ah1_sigOK q) w n i (n77_ah1_powM w i) = true := by
  simp only [n77_ah1_chkqr, Bool.and_eq_true, Option.isSome_iff_exists] at hc
  obtain ⟨⟨w, hw⟩, h⟩ := hc
  refine ⟨w, hw, ?_⟩
  rw [hw] at h
  exact h

lemma n77_ah1_sig_norm {q k : ℕ} (hq : 1 < q) (hk : k < q) (hcop : Nat.Coprime k q) :
    n6_sigM (cexp (2 * π * I * (k / q))) q =
      2 * ∑ n ∈ range q,
        (-1) ^ n * (cexp (2 * π * I * (k / q)); cexp (2 * π * I * (k / q)))_n := by
  have hroot := (Complex.isPrimitiveRoot_iff _ q (by omega)).2 ⟨k, hk, hcop, rfl⟩
  exact n77_ae1_sigM_two (n77_ae1_poch_root (by omega) hroot.pow_eq_one)

/-- From the check on `[i, i + n)`: `|σ(e(k/q))| ≥ 2` for `i ≤ k < i + n`, `k < q` coprime. -/
theorem n77_ah1_sig_ge_of_chkqr {q i n : ℕ} (hq : 1 < q) (hc : n77_ah1_chkqr q i n = true)
    {k : ℕ} (hik : i ≤ k) (hkn : k < i + n) (hk : k < q) (hcop : Nat.Coprime k q) :
    2 ≤ ‖n6_sigM (cexp (2 * π * I * (k / q))) q‖ := by
  obtain ⟨w, e, hc⟩ := n77_ah1_chkqr_spec hc
  have hw := mem_rootB128 (by omega) e
  obtain ⟨x, hx, hf⟩ := powLoop_spec hw n i _ (n77_ah1_mem_powM hw i) hc k hik hkn
  simp only [n77_ah1_sigOK, Bool.or_eq_true, bne_iff_ne, ne_eq, hcop, not_true_eq_false,
    false_or] at hf
  have hζk : cexp (2 * π * I / q) ^ k = cexp (2 * π * I * (k / q)) := by
    rw [← Complex.exp_nat_mul]; exact congrArg cexp (by ring)
  rw [hζk] at hx
  have hP := absGe_specS S128_pos (n77_ah1_mem_sst hx q).2.2 hf
  have hS : ((S128 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast S128_pos.ne'
  rw [div_self hS] at hP
  rw [n77_ah1_sig_norm hq hk hcop, norm_mul]
  norm_num
  linarith

/-- `σ(e(k/q)) = conj σ(e((q − k)/q))`. -/
lemma n77_ah1_sig_conj {q k : ℕ} (hk : k ≤ q) :
    n6_sigM (cexp (2 * π * I * (k / q))) q =
      (starRingEnd ℂ) (n6_sigM (cexp (2 * π * I * ((q - k : ℕ) / q))) q) := by
  rw [n77_ae1_sigM_conj, ← Complex.exp_conj]
  congr 1
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have : (starRingEnd ℂ) (2 * π * I * ((q - k : ℕ) / q : ℂ)) =
      2 * π * I * (k / q) + -(2 * π * I) := by
    simp only [map_mul, map_div₀, map_natCast, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    push_cast [Nat.cast_sub hk]
    field_simp
    ring
  rw [this, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]

/-- From chunks `[1 + Wt, 1 + W(t + 1))`, `t < T`, covering `[1, q/2]`: `|σ(ζ)| ≥ 2` at every
primitive `q`-th root of unity `ζ`. -/
theorem n77_ah1_sig_of_chunks {q W T : ℕ} (hq : 1 < q) (hW : 0 < W) (hT : q / 2 ≤ W * T)
    (h : ∀ t < T, n77_ah1_chkqr q (1 + W * t) W = true) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ q) :
    2 ≤ ‖n6_sigM ζ q‖ := by
  have key : ∀ k, 1 ≤ k → k ≤ q / 2 → Nat.Coprime k q →
      2 ≤ ‖n6_sigM (cexp (2 * π * I * (k / q))) q‖ := by
    intro k hk1 hk2 hcop
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hdm := Nat.div_add_mod k' W
    have hml := Nat.mod_lt k' hW
    have ht : k' / W < T := by
      rw [Nat.div_lt_iff_lt_mul hW]; rw [mul_comm] at hT; omega
    exact n77_ah1_sig_ge_of_chkqr hq (h _ ht) (by omega) (by omega) (by omega) hcop
  obtain ⟨k, hk, hcop, rfl⟩ := (Complex.isPrimitiveRoot_iff _ q (by omega)).1 hζ
  have hk0 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp at hcop; omega
    · exact h
  rcases le_or_gt k (q / 2) with hle | hgt
  · exact key k hk0 hle hcop
  · rw [n77_ah1_sig_conj hk.le, Complex.norm_conj]
    refine key (q - k) (by omega) (by omega) ?_
    exact (Nat.coprime_self_sub_left hk.le).2 hcop

end MockTheta.N77
