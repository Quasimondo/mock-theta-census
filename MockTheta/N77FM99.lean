module

public import MockTheta.N76BM99
public import MockTheta.N76CM107
public import QSeries.Ball.Scaled
public import QSeries.Ball.Pi128
import Mathlib.Tactic

/-!
# v237 Observation M99 (a) whole: the smallest modulus of `S′_{m−1}(1; ζ)`

For odd `5 ∣ m ≤ 85`, `gcd(h, m) = 1`, `h ≡ ±1 (mod 5)`, `ζ = e(h/m)`: `|S′_{m−1}(1; ζ)| ≥ 3` for
`m ≥ 15` (`n77_f_m99_ge3`), by the recurrence of `(S_k, S′_k)` at `x = 1` on the certified balls
of `QSeries.Ball` (`n77_f_chk`, evaluated by `decide +kernel`); at `m = 5` the modulus is
`2 sin(π/5) < 3` (Lemma P316 (d)). So `2 sin(π/5)` is the smallest modulus, attained exactly at
`h/m = 1/5, 4/5`. The 136 fractions are counted as well (`n77_f_m99_count`).
-/

@[expose] public section

open Polynomial Complex QSeries.Ball QSeries.Ball.CBall

noncomputable section

namespace MockTheta.N77

open MockTheta.T3 MockTheta.Z2 MockTheta.N76

/-! ### The recurrence of the derivative -/

lemma n77_f_dP_two (q x a b : ℂ) (n : ℕ) :
    t3_dP q x a b (n + 2) = t3_dP q x a b (n + 1) + q ^ n * t3_P q x a b n +
      x * q ^ n * t3_dP q x a b n := by
  have e : t3_Pp q a b (n + 2) = t3_Pp q a b (n + 1) + X * C q ^ n * t3_Pp q a b n := rfl
  have hc : derivative (C q ^ n) = 0 := by rw [← C_pow, derivative_C]
  rw [t3_dP, t3_dP, t3_dP, e, t3_P_eq_eval]
  simp only [derivative_add, derivative_mul, derivative_X, hc, eval_add, eval_mul, eval_one,
    eval_X, eval_pow, eval_C, eval_zero]
  ring

/-! ### Balls (at scale `2¹²⁸`) -/

/-- The product at scale `2¹²⁸`. -/
def n77_f_mul (x y : CBall) : CBall := mulS0 S128 x y

/-- One step `(P_n, P_{n+1}, D_n, D_{n+1}, z^n) ↦ (P_{n+1}, P_{n+2}, D_{n+1}, D_{n+2}, z^{n+1})`
at `x = 1`. -/
def n77_f_step (zb : CBall) : CBall × CBall × CBall × CBall × CBall →
    CBall × CBall × CBall × CBall × CBall
  | (p0, p1, d0, d1, w) => (p1, add p1 (n77_f_mul w p0), d1,
      add d1 (add (n77_f_mul w p0) (n77_f_mul w d0)), n77_f_mul w zb)

/-- The state after `n` steps. -/
def n77_f_st (zb : CBall) : ℕ → CBall × CBall × CBall × CBall × CBall
  | 0 => (zero, oneS S128, zero, zero, oneS S128)
  | n + 1 => n77_f_step zb (n77_f_st zb n)

/-- Powers. -/
def n77_f_pw (zb : CBall) : ℕ → CBall
  | 0 => oneS S128
  | n + 1 => n77_f_mul (n77_f_pw zb n) zb

lemma n77_f_mem_mul {z w : ℂ} {x y : CBall} (hz : MemS S128 z x) (hw : MemS S128 w y) :
    MemS S128 (z * w) (n77_f_mul x y) := mem_mulS0 S128_pos hz hw

lemma n77_f_mem_pw {z : ℂ} {zb : CBall} (hz : MemS S128 z zb) : ∀ n,
    MemS S128 (z ^ n) (n77_f_pw zb n)
  | 0 => by simpa [n77_f_pw] using mem_oneS S128_pos
  | n + 1 => by rw [pow_succ]; exact n77_f_mem_mul (n77_f_mem_pw hz n) hz

lemma n77_f_mem_st {z : ℂ} {zb : CBall} (hz : MemS S128 z zb) : ∀ n,
    MemS S128 (t3_P z 1 0 1 n) (n77_f_st zb n).1 ∧
    MemS S128 (t3_P z 1 0 1 (n + 1)) (n77_f_st zb n).2.1 ∧
    MemS S128 (t3_dP z 1 0 1 n) (n77_f_st zb n).2.2.1 ∧
    MemS S128 (t3_dP z 1 0 1 (n + 1)) (n77_f_st zb n).2.2.2.1 ∧
    MemS S128 (z ^ n) (n77_f_st zb n).2.2.2.2
  | 0 => by
    have h0 : t3_dP z 1 0 1 0 = 0 := by simp [t3_dP, t3_Pp]
    have h1 : t3_dP z 1 0 1 1 = 0 := by simp [t3_dP, t3_Pp]
    refine ⟨by simpa [n77_f_st] using mem_zeroS, by simpa [n77_f_st] using mem_oneS S128_pos,
      ?_, ?_, by simpa [n77_f_st] using mem_oneS S128_pos⟩
    · rw [h0]; exact mem_zeroS
    · rw [zero_add, h1]; exact mem_zeroS
  | n + 1 => by
    obtain ⟨h0, h1, h2, h3, h4⟩ := n77_f_mem_st hz n
    obtain ⟨p0, p1, d0, d1, w⟩ := n77_f_st zb n
    refine ⟨h1, ?_, h3, ?_, ?_⟩
    · rw [t3_P_two, one_mul]
      exact mem_addS h1 (n77_f_mem_mul h4 h0)
    · rw [n77_f_dP_two, one_mul, add_assoc]
      exact mem_addS h3 (mem_addS (n77_f_mem_mul h4 h0) (n77_f_mem_mul h4 h2))
    · rw [pow_succ]; exact n77_f_mem_mul h4 hz

/-- The residues `h` of the observation. -/
def n77_f_hs (m : ℕ) : List ℕ :=
  (List.range m).filter fun h ↦ Nat.Coprime h m && (h % 5 == 1 || h % 5 == 4)

/-- The ball of `2πi/m` at scale `2¹²⁸`. -/
def n77_f_x0 (m : ℕ) : CBall := divInt (mulI (add piB128 piB128)) m

/-- The check: `|S′_{m−1}(1; e(h/m))| ≥ 3` for all `h` of `n77_f_hs m`. -/
def n77_f_chk (m : ℕ) : Bool :=
  Option.any (fun Qb ↦ (n77_f_hs m).all fun h ↦
    absGe (n77_f_st (n77_f_pw Qb h) m).2.2.1 (3 * S128)) (expB8S S128 130 (n77_f_x0 m))

theorem n77_f_chk15 : n77_f_chk 15 = true := by decide +kernel
theorem n77_f_chk25 : n77_f_chk 25 = true := by decide +kernel
theorem n77_f_chk35 : n77_f_chk 35 = true := by decide +kernel
theorem n77_f_chk45 : n77_f_chk 45 = true := by decide +kernel
theorem n77_f_chk55 : n77_f_chk 55 = true := by decide +kernel
theorem n77_f_chk65 : n77_f_chk 65 = true := by decide +kernel
theorem n77_f_chk75 : n77_f_chk 75 = true := by decide +kernel
theorem n77_f_chk85 : n77_f_chk 85 = true := by decide +kernel

lemma n77_f_chk_all {m : ℕ} (hodd : Odd m) (h5 : 5 ∣ m) (hm : m ≤ 85) (hm5 : m ≠ 5) :
    n77_f_chk m = true := by
  obtain ⟨k, rfl⟩ := hodd
  obtain ⟨j, hj⟩ := h5
  have : k = 7 ∨ k = 12 ∨ k = 17 ∨ k = 22 ∨ k = 27 ∨ k = 32 ∨ k = 37 ∨ k = 42 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n77_f_chk15
  · exact n77_f_chk25
  · exact n77_f_chk35
  · exact n77_f_chk45
  · exact n77_f_chk55
  · exact n77_f_chk65
  · exact n77_f_chk75
  · exact n77_f_chk85

/-- `|S′_{m−1}(1; ζ)| ≥ 3` for odd `5 ∣ m`, `15 ≤ m ≤ 85`, `gcd(h, m) = 1`, `h ≡ ±1 (mod 5)`,
`ζ = e(h/m)`. -/
theorem n77_f_m99_ge3 {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (h5 : 5 ∣ m) (hm : m ≤ 85)
    (hm5 : m ≠ 5) (hcop : h.Coprime m) (hζd : ζ = cexp (2 * Real.pi * I * (h / m)))
    (hh : h % 5 = 1 ∨ h % 5 = 4) : 3 ≤ ‖deriv (fun x ↦ zf_S ζ x (m - 1)) 1‖ := by
  have hm0 : 0 < m := hodd.pos
  obtain ⟨Qb, hE, hc⟩ := n76_m107_any (n77_f_chk_all hodd h5 hm hm5)
  have hQ : MemS S128 (cexp (2 * Real.pi * I / m)) Qb := by
    have hx : MemS S128 (I * (Real.pi + Real.pi) / ((m : ℤ) : ℂ)) (n77_f_x0 m) :=
      mem_divIntS S128_pos (mem_mulIS (mem_addS mem_piB128 mem_piB128))
        (by exact_mod_cast hm0)
    have he : 2 * Real.pi * I / m = I * (Real.pi + Real.pi) / ((m : ℤ) : ℂ) := by
      push_cast; ring
    rw [he]
    exact mem_expB8S S128_pos hx hE
  have hprim : IsPrimitiveRoot (cexp (2 * Real.pi * I / m)) m :=
    Complex.isPrimitiveRoot_exp m hm0.ne'
  have hζ : ζ = cexp (2 * Real.pi * I / m) ^ (h % m) := by
    have e1 : ζ = cexp (2 * Real.pi * I / m) ^ h := by
      rw [hζd, ← Complex.exp_nat_mul,
        show (h : ℂ) * (2 * Real.pi * I / m) = 2 * Real.pi * I * (h / m) by ring]
    rw [e1]
    conv_lhs => rw [← Nat.mod_add_div h m, pow_add, pow_mul, hprim.pow_eq_one, one_pow, mul_one]
  have hmem : h % m ∈ n77_f_hs m := by
    simp only [n77_f_hs, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq, decide_eq_true_eq]
    refine ⟨Nat.mod_lt _ hm0, ?_, ?_⟩
    · change Nat.gcd (h % m) m = 1
      rw [← Nat.gcd_rec, Nat.gcd_comm]; exact hcop
    · rw [Nat.mod_mod_of_dvd _ h5]; exact hh
  rw [List.all_eq_true] at hc
  have hg := hc _ hmem
  have hz := n77_f_mem_pw hQ (h % m)
  rw [← hζ] at hz
  have hb := absGe_specS S128_pos (n77_f_mem_st hz m).2.2.1 hg
  rw [N6.n6_t258_dS hm0]
  have : ((3 * S128 : ℤ) : ℝ) / S128 = 3 := by
    have : (S128 : ℝ) ≠ 0 := by exact_mod_cast S128_pos.ne'
    push_cast; field_simp
  linarith

/-- There are `136` fractions `h/m`, `0 < h < m`, with odd `5 ∣ m ≤ 85`, `gcd(h, m) = 1` and
`h ≡ ±1 (mod 5)`. -/
theorem n77_f_m99_count :
    ((List.range 9).map fun k ↦ (n77_f_hs (10 * k + 5)).length).sum = 136 := by
  decide +kernel

/-- The smallest modulus: for odd `5 ∣ m ≤ 85`, `gcd(h, m) = 1`, `h ≡ ±1 (mod 5)`,
`ζ = e(h/m)`, `|S′_{m−1}(1; ζ)| ≥ 2 sin(π/5)`, with equality if and only if `m = 5`. -/
theorem n77_f_m99_min {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (h5 : 5 ∣ m) (hm : m ≤ 85)
    (hcop : h.Coprime m) (hζd : ζ = cexp (2 * Real.pi * I * (h / m)))
    (hh : h % 5 = 1 ∨ h % 5 = 4) :
    2 * Real.sin (Real.pi / 5) ≤ ‖deriv (fun x ↦ zf_S ζ x (m - 1)) 1‖ ∧
      (‖deriv (fun x ↦ zf_S ζ x (m - 1)) 1‖ = 2 * Real.sin (Real.pi / 5) ↔ m = 5) := by
  by_cases hm5 : m = 5
  · subst hm5
    have := (n76_m99_a.{0}).2.1 hcop hζd hh
    exact ⟨this.ge, fun _ ↦ rfl, fun _ ↦ this⟩
  · have h3 := n77_f_m99_ge3 hodd h5 hm hm5 hcop hζd hh
    have hs := Real.sin_le_one (Real.pi / 5)
    refine ⟨by linarith, fun he ↦ absurd he (by linarith), fun he ↦ absurd he hm5⟩

/-- **Observation M99 (a)** of v237. Among the `136` fractions `h/m` (`0 < h < m`) with odd
`5 ∣ m ≤ 85`, `gcd(h, m) = 1`, `h ≡ ±1 (mod 5)`, and `ζ = e(h/m)`: `S′_{m−1}(1; ζ) ≠ 0` (for every
odd `5 ∣ m`); the smallest modulus is `2 sin(π/5)`, attained exactly at `m = 5` (`h/m = 1/5, 4/5`);
and in `ℤ[ζ_m]` the `𝔭`-adic valuation of `S′_{m−1}(1; ζ)` at every prime `𝔭 ∋ 5` is `1` for
`5 ‖ m` and `9` for `25 ‖ m`.

Scope: as `N76.n76_m99_a` (non-vanishing and valuations for every odd `5 ∣ m`, the valuation
"in `𝔽₅[z]/(Φ_m)`" read as `emultiplicity` at the primes above `5`), with the minimality over
`m ≤ 85` from a certified ball computation (`n77_f_m99_ge3`: `|S′| ≥ 3` for `m ≥ 15`).
[formalises: v237 Observation M99 (a)] -/
theorem n77_f_m99_a :
    ((List.range 9).map fun k ↦ (n77_f_hs (10 * k + 5)).length).sum = 136 ∧
    (∀ {m h : ℕ} {ζ : ℂ}, Odd m → 5 ∣ m → h.Coprime m → ζ = cexp (2 * Real.pi * I * (h / m)) →
      (h % 5 = 1 ∨ h % 5 = 4) → deriv (fun x ↦ zf_S ζ x (m - 1)) 1 ≠ 0) ∧
    (∀ {m h : ℕ} {ζ : ℂ}, Odd m → 5 ∣ m → m ≤ 85 → h.Coprime m →
      ζ = cexp (2 * Real.pi * I * (h / m)) → (h % 5 = 1 ∨ h % 5 = 4) →
      2 * Real.sin (Real.pi / 5) ≤ ‖deriv (fun x ↦ zf_S ζ x (m - 1)) 1‖ ∧
      (‖deriv (fun x ↦ zf_S ζ x (m - 1)) 1‖ = 2 * Real.sin (Real.pi / 5) ↔ m = 5)) ∧
    (∀ {K : Type*} [Field K] [NumberField K] {m r : ℕ} [IsCyclotomicExtension {m} ℚ K],
      Odd r → ¬ 5 ∣ r → ∀ {ζ : NumberField.RingOfIntegers K}, IsPrimitiveRoot ζ m →
      ∀ (P : Ideal (NumberField.RingOfIntegers K)) [P.IsPrime],
        (5 : NumberField.RingOfIntegers K) ∈ P →
        (m = 5 * r → emultiplicity P (Ideal.span {t3_dP ζ 1 0 1 m}) = 1) ∧
        (m = 25 * r → emultiplicity P (Ideal.span {t3_dP ζ 1 0 1 m}) = 9)) :=
  ⟨n77_f_m99_count, (n76_m99_a.{0}).1,
    fun hodd h5 hm hcop hζd hh ↦ n77_f_m99_min hodd h5 hm hcop hζd hh, n76_m99_a.2.2⟩

end MockTheta.N77
