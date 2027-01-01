module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-!
# v247 Lemma P336: the coefficients of the Eisenstein combination `E_B`

`χ₈ = (8/·)`, `χ₅ = (5/·)`, `χ₄₀ = χ₈χ₅`, as functions `ℕ → ℤ` given by residues (`t2_χ8`,
`t2_χ5`, `t2_χ40`). The coefficients of the four weight-2 Eisenstein series of v247 §2, for
`n ≥ 1`:
`c_n(E₁) = Σ_{d|n} χ₄₀(d)d`, `c_n(E₂) = Σ_{d|n} χ₄₀(n/d)d`, `c_n(E₃) = Σ_{d|n} χ₈(n/d)χ₅(d)d`,
`c_n(E₄) = Σ_{d|n} χ₅(n/d)χ₈(d)d`; `E₁` has a constant term (`b`, any value; v247 has
`−B_{2,χ₄₀}/4`), the others none. The odd projections `Ẽ₁ = E₁(τ) − E₁(2τ)`, `Ẽ₂ = E₂(τ) − 2E₂(2τ)`,
`Ẽ₃ = E₃(τ) + 2E₃(2τ)`, `Ẽ₄ = E₄(τ) + E₄(2τ)` and `E_B = (3Ẽ₁ − Ẽ₂ − 3Ẽ₃ + Ẽ₄)/16`, coefficientwise.

The proof is that of v247: the divisor sums are Dirichlet convolutions of completely
multiplicative functions, hence multiplicative; `c_{2k}(E_j) = λ_j c_k(E_j)` from the values at
powers of 2; for odd `D`, `c_D(E₃) = χ₈(D)c_D(E₁)` and `c_D(E₂) = χ₈(D)c_D(E₄)` termwise; the
factor `5^a` separates by multiplicativity.
-/

@[expose] public section

open Finset ArithmeticFunction

namespace MockTheta.T2

/-! ## The characters -/

/-- `χ₈(n) = (8/n)`: `1` for `n ≡ ±1`, `−1` for `n ≡ ±3 (mod 8)`, `0` for even `n`. -/
def t2_χ8 (n : ℕ) : ℤ :=
  if n % 8 = 1 ∨ n % 8 = 7 then 1 else if n % 8 = 3 ∨ n % 8 = 5 then -1 else 0

/-- `χ₅(n) = (5/n) = (n/5)`. -/
def t2_χ5 (n : ℕ) : ℤ :=
  if n % 5 = 1 ∨ n % 5 = 4 then 1 else if n % 5 = 2 ∨ n % 5 = 3 then -1 else 0

/-- `χ₄₀ = χ₈χ₅`. -/
def t2_χ40 (n : ℕ) : ℤ := t2_χ8 n * t2_χ5 n

lemma t2_χ8_mod (n : ℕ) : t2_χ8 n = t2_χ8 (n % 8) := by simp [t2_χ8]

lemma t2_χ5_mod (n : ℕ) : t2_χ5 n = t2_χ5 (n % 5) := by simp [t2_χ5]

lemma t2_χ8_mul (m n : ℕ) : t2_χ8 (m * n) = t2_χ8 m * t2_χ8 n := by
  have key : ∀ a < 8, ∀ b < 8, t2_χ8 (a * b % 8) = t2_χ8 a * t2_χ8 b := by decide
  rw [t2_χ8_mod, Nat.mul_mod, key _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)),
    ← t2_χ8_mod m, ← t2_χ8_mod n]

lemma t2_χ5_mul (m n : ℕ) : t2_χ5 (m * n) = t2_χ5 m * t2_χ5 n := by
  have key : ∀ a < 5, ∀ b < 5, t2_χ5 (a * b % 5) = t2_χ5 a * t2_χ5 b := by decide
  rw [t2_χ5_mod, Nat.mul_mod, key _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)),
    ← t2_χ5_mod m, ← t2_χ5_mod n]

lemma t2_χ40_mul (m n : ℕ) : t2_χ40 (m * n) = t2_χ40 m * t2_χ40 n := by
  simp only [t2_χ40, t2_χ8_mul, t2_χ5_mul]; ring

lemma t2_χ8_sq_of_odd {n : ℕ} (h : n % 2 = 1) : t2_χ8 n * t2_χ8 n = 1 := by
  have key : ∀ a < 8, a % 2 = 1 → t2_χ8 a * t2_χ8 a = 1 := by decide
  rw [t2_χ8_mod]
  exact key _ (Nat.mod_lt _ (by norm_num)) (by omega)

lemma t2_χ5_sq_of_not_dvd {n : ℕ} (h : ¬ 5 ∣ n) : t2_χ5 n * t2_χ5 n = 1 := by
  have key : ∀ a < 5, a ≠ 0 → t2_χ5 a * t2_χ5 a = 1 := by decide
  rw [t2_χ5_mod]
  exact key _ (Nat.mod_lt _ (by norm_num)) (by omega)

lemma t2_χ8_of_even {n : ℕ} (h : 2 ∣ n) : t2_χ8 n = 0 := by
  have key : ∀ a < 8, a % 2 = 0 → t2_χ8 a = 0 := by decide
  rw [t2_χ8_mod]
  exact key _ (Nat.mod_lt _ (by norm_num)) (by omega)

lemma t2_χ5_of_dvd {n : ℕ} (h : 5 ∣ n) : t2_χ5 n = 0 := by
  rw [t2_χ5_mod, Nat.dvd_iff_mod_eq_zero.1 h]
  rfl

lemma t2_χ_pow (f : ℕ → ℤ) (hf : ∀ m n, f (m * n) = f m * f n) (h1 : f 1 = 1) (p m : ℕ) :
    f (p ^ m) = f p ^ m := by
  induction m with
  | zero => simpa using h1
  | succ m ih => rw [pow_succ, hf, ih, pow_succ]

/-! ## Completely multiplicative functions as arithmetic functions -/

/-- `f` on `n ≥ 1`, `0` at `0`. -/
def t2_cm (f : ℕ → ℤ) : ArithmeticFunction ℤ :=
  ⟨fun n ↦ if n = 0 then 0 else f n, by simp⟩

lemma t2_cm_apply (f : ℕ → ℤ) {n : ℕ} (hn : n ≠ 0) : t2_cm f n = f n := by
  simp [t2_cm, hn]

lemma t2_cm_mult (f : ℕ → ℤ) (hf : ∀ m n, f (m * n) = f m * f n) (h1 : f 1 = 1) :
    IsMultiplicative (t2_cm f) := by
  refine ⟨by simp [t2_cm, h1], fun {m n} _ ↦ ?_⟩
  by_cases hm : m = 0
  · simp [t2_cm, hm]
  by_cases hn : n = 0
  · simp [t2_cm, hn]
  rw [t2_cm_apply f (mul_ne_zero hm hn), t2_cm_apply f hm, t2_cm_apply f hn, hf]

/-- `Σ_{d|n} u(n/d) w(d)` is the convolution `(u * w)(n)`. -/
lemma t2_conv (u w : ℕ → ℤ) (n : ℕ) :
    ∑ d ∈ n.divisors, u (n / d) * w d = (t2_cm u * t2_cm w) n := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (f := fun a b ↦ t2_cm u a *
    t2_cm w b)]
  refine sum_congr rfl fun d hd ↦ ?_
  have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
  have hq0 : n / d ≠ 0 := by
    have := Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_ne_zero hd0); omega
  rw [t2_cm_apply u hq0, t2_cm_apply w hd0]

/-- `Σ_{d | p^m} u(p^m/d) w(d) = Σ_{i ≤ m} u(p^{m−i}) w(p^i)`. -/
lemma t2_sum_prime_pow (u w : ℕ → ℤ) {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ∑ d ∈ (p ^ m).divisors, u (p ^ m / d) * w d =
      ∑ i ∈ range (m + 1), u (p ^ (m - i)) * w (p ^ i) := by
  rw [Nat.sum_divisors_prime_pow hp]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [Nat.pow_div (by have := mem_range.1 hi; omega) hp.pos]

/-! ## The Eisenstein coefficients -/

/-- `c_n(E₁) = Σ_{d|n} χ₄₀(d)d` (`n ≥ 1`); this is also `σ₁^{χ₄₀}(n)`. -/
def t2_E1 (n : ℕ) : ℤ := ∑ d ∈ n.divisors, t2_χ40 d * d

/-- `c_n(E₂) = Σ_{d|n} χ₄₀(n/d)d`. -/
def t2_E2 (n : ℕ) : ℤ := ∑ d ∈ n.divisors, t2_χ40 (n / d) * d

/-- `c_n(E₃) = Σ_{d|n} χ₈(n/d)χ₅(d)d`. -/
def t2_E3 (n : ℕ) : ℤ := ∑ d ∈ n.divisors, t2_χ8 (n / d) * t2_χ5 d * d

/-- `c_n(E₄) = Σ_{d|n} χ₅(n/d)χ₈(d)d`. -/
def t2_E4 (n : ℕ) : ℤ := ∑ d ∈ n.divisors, t2_χ5 (n / d) * t2_χ8 d * d

/-- The coefficient of `qⁿ` in `E₁`, with constant term `b`. -/
def t2_e1 (b : ℚ) (n : ℕ) : ℚ := if n = 0 then b else t2_E1 n

/-- The coefficients of the odd projections `Ẽ_j = E_j(τ) − λ_j E_j(2τ)`,
`λ = 1, 2, −2, −1`. -/
def t2_odd (c : ℕ → ℚ) (l : ℚ) (n : ℕ) : ℚ := c n - l * (if 2 ∣ n then c (n / 2) else 0)

/-- `c_n(E_B)`, `E_B = (3Ẽ₁ − Ẽ₂ − 3Ẽ₃ + Ẽ₄)/16`. -/
def t2_EB (b : ℚ) (n : ℕ) : ℚ :=
  (3 * t2_odd (t2_e1 b) 1 n - t2_odd (fun n ↦ (t2_E2 n : ℚ)) 2 n -
    3 * t2_odd (fun n ↦ (t2_E3 n : ℚ)) (-2) n + t2_odd (fun n ↦ (t2_E4 n : ℚ)) (-1) n) / 16

/-! ## Multiplicativity and the values at prime powers -/

/-- `S_{u,w}(n) = Σ_{d|n} u(n/d) w(d)`. -/
def t2_S (u w : ℕ → ℤ) (n : ℕ) : ℤ := ∑ d ∈ n.divisors, u (n / d) * w d

lemma t2_S_mul {u w : ℕ → ℤ} (hu : ∀ m n, u (m * n) = u m * u n) (hu1 : u 1 = 1)
    (hw : ∀ m n, w (m * n) = w m * w n) (hw1 : w 1 = 1) {m n : ℕ} (h : m.Coprime n) :
    t2_S u w (m * n) = t2_S u w m * t2_S u w n := by
  simp only [t2_S, t2_conv]
  exact ((t2_cm_mult u hu hu1).mul (t2_cm_mult w hw hw1)).map_mul_of_coprime h

/-- If `S(2^m) = l^m`, then `S(2k) = l·S(k)`. -/
lemma t2_S_two {u w : ℕ → ℤ} (hu : ∀ m n, u (m * n) = u m * u n) (hu1 : u 1 = 1)
    (hw : ∀ m n, w (m * n) = w m * w n) (hw1 : w 1 = 1) (l : ℤ)
    (h2 : ∀ m, t2_S u w (2 ^ m) = l ^ m) (k : ℕ) : t2_S u w (2 * k) = l * t2_S u w k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [t2_S]
  obtain ⟨b, k', hk', rfl⟩ := Nat.exists_eq_two_pow_mul_odd hk
  have hc : ∀ e, (2 ^ e).Coprime k' := fun e ↦ Nat.Coprime.pow_left e (Nat.coprime_two_left.2 hk')
  rw [← mul_assoc, ← pow_succ', t2_S_mul hu hu1 hw hw1 (hc _), t2_S_mul hu hu1 hw hw1 (hc _), h2,
    h2, pow_succ]
  ring

lemma t2_χ8_one : t2_χ8 1 = 1 := rfl
lemma t2_χ5_one : t2_χ5 1 = 1 := rfl
lemma t2_χ40_one : t2_χ40 1 = 1 := rfl

lemma t2_one_mul : ∀ m n : ℕ, (fun _ : ℕ ↦ (1 : ℤ)) (m * n) = 1 * 1 := fun _ _ ↦ by simp
lemma t2_id_mul : ∀ m n : ℕ, ((m * n : ℕ) : ℤ) = m * n := fun _ _ ↦ by push_cast; ring

lemma t2_E1_eq (n : ℕ) : t2_E1 n = t2_S (fun _ ↦ 1) (fun d ↦ t2_χ40 d * d) n := by
  simp [t2_E1, t2_S]

lemma t2_E2_eq (n : ℕ) : t2_E2 n = t2_S t2_χ40 (fun d ↦ (d : ℤ)) n := rfl

lemma t2_E3_eq (n : ℕ) : t2_E3 n = t2_S t2_χ8 (fun d ↦ t2_χ5 d * d) n := by
  simp only [t2_E3, t2_S, mul_assoc]

lemma t2_E4_eq (n : ℕ) : t2_E4 n = t2_S t2_χ5 (fun d ↦ t2_χ8 d * d) n := by
  simp only [t2_E4, t2_S, mul_assoc]

lemma t2_χ40d_mul (m n : ℕ) : t2_χ40 (m * n) * ((m * n : ℕ) : ℤ) =
    t2_χ40 m * m * (t2_χ40 n * n) := by rw [t2_χ40_mul]; push_cast; ring
lemma t2_χ5d_mul (m n : ℕ) : t2_χ5 (m * n) * ((m * n : ℕ) : ℤ) = t2_χ5 m * m * (t2_χ5 n * n) := by
  rw [t2_χ5_mul]; push_cast; ring
lemma t2_χ8d_mul (m n : ℕ) : t2_χ8 (m * n) * ((m * n : ℕ) : ℤ) = t2_χ8 m * m * (t2_χ8 n * n) := by
  rw [t2_χ8_mul]; push_cast; ring

lemma t2_E1_mul {m n : ℕ} (h : m.Coprime n) : t2_E1 (m * n) = t2_E1 m * t2_E1 n := by
  simp only [t2_E1_eq]
  exact t2_S_mul (u := fun _ ↦ 1) (w := fun d ↦ t2_χ40 d * d) (fun _ _ ↦ by simp) rfl t2_χ40d_mul
    (by simp [t2_χ40_one]) h

lemma t2_E4_mul {m n : ℕ} (h : m.Coprime n) : t2_E4 (m * n) = t2_E4 m * t2_E4 n := by
  simp only [t2_E4_eq]
  exact t2_S_mul t2_χ5_mul t2_χ5_one t2_χ8d_mul (by simp [t2_χ8_one]) h

lemma t2_χ8_two_pow {i : ℕ} (hi : i ≠ 0) : t2_χ8 (2 ^ i) = 0 :=
  t2_χ8_of_even (dvd_pow_self 2 hi)

lemma t2_χ5_five_pow {i : ℕ} (hi : i ≠ 0) : t2_χ5 (5 ^ i) = 0 :=
  t2_χ5_of_dvd (dvd_pow_self 5 hi)

lemma t2_χ5_two_pow (m : ℕ) : t2_χ5 (2 ^ m) = (-1) ^ m := by
  rw [t2_χ_pow _ t2_χ5_mul t2_χ5_one]; rfl

lemma t2_χ8_five_pow (m : ℕ) : t2_χ8 (5 ^ m) = (-1) ^ m := by
  rw [t2_χ_pow _ t2_χ8_mul t2_χ8_one]; rfl

/-- `c_{2^m}(E₁) = 1`. -/
lemma t2_E1_two_pow (m : ℕ) : t2_S (fun _ ↦ 1) (fun d ↦ t2_χ40 d * d) (2 ^ m) = 1 ^ m := by
  have e := t2_sum_prime_pow (fun _ ↦ (1 : ℤ)) (fun d ↦ t2_χ40 d * d) Nat.prime_two m
  rw [t2_S, e, sum_eq_single 0]
  · simp [t2_χ40_one]
  · intro i _ hi; simp [t2_χ40, t2_χ8_two_pow hi]
  · simp

/-- `c_{2^m}(E₂) = 2^m`. -/
lemma t2_E2_two_pow (m : ℕ) : t2_S t2_χ40 (fun d ↦ (d : ℤ)) (2 ^ m) = 2 ^ m := by
  rw [t2_S, t2_sum_prime_pow _ _ Nat.prime_two, sum_eq_single m]
  · simp [t2_χ40_one]
  · intro i hi him
    have : m - i ≠ 0 := by have := mem_range.1 hi; omega
    simp [t2_χ40, t2_χ8_two_pow this]
  · simp

/-- `c_{2^m}(E₃) = (−2)^m`. -/
lemma t2_E3_two_pow (m : ℕ) : t2_S t2_χ8 (fun d ↦ t2_χ5 d * d) (2 ^ m) = (-2) ^ m := by
  rw [t2_S, t2_sum_prime_pow _ _ Nat.prime_two, sum_eq_single m]
  · simp [t2_χ8_one, t2_χ5_two_pow, ← mul_pow]
  · intro i hi him
    have : m - i ≠ 0 := by have := mem_range.1 hi; omega
    simp [t2_χ8_two_pow this]
  · simp

/-- `c_{2^m}(E₄) = (−1)^m`. -/
lemma t2_E4_two_pow (m : ℕ) : t2_S t2_χ5 (fun d ↦ t2_χ8 d * d) (2 ^ m) = (-1) ^ m := by
  rw [t2_S, t2_sum_prime_pow _ _ Nat.prime_two, sum_eq_single 0]
  · simp [t2_χ8_one, t2_χ5_two_pow]
  · intro i _ hi; simp [t2_χ8_two_pow hi]
  · simp

/-- `c_{5^a}(E₁) = 1`. -/
lemma t2_E1_five_pow (a : ℕ) : t2_E1 (5 ^ a) = 1 := by
  have e := t2_sum_prime_pow (fun _ ↦ (1 : ℤ)) (fun d ↦ t2_χ40 d * d) Nat.prime_five a
  rw [t2_E1_eq, t2_S, e, sum_eq_single 0]
  · simp [t2_χ40_one]
  · intro i _ hi; simp [t2_χ40, t2_χ5_five_pow hi]
  · simp

/-- `c_{5^a}(E₄) = (−5)^a`. -/
lemma t2_E4_five_pow (a : ℕ) : t2_E4 (5 ^ a) = (-5) ^ a := by
  rw [t2_E4_eq, t2_S, t2_sum_prime_pow _ _ Nat.prime_five, sum_eq_single a]
  · simp [t2_χ5_one, t2_χ8_five_pow, ← mul_pow]
  · intro i hi hia
    have : a - i ≠ 0 := by have := mem_range.1 hi; omega
    simp [t2_χ5_five_pow this]
  · simp

/-! ## The relations at odd `D` and at `D` prime to 5 -/

lemma t2_χ8_div {D d : ℕ} (hD : D % 2 = 1) (hd : d ∣ D) : t2_χ8 (D / d) = t2_χ8 D * t2_χ8 d := by
  have hodd : d % 2 = 1 := Nat.odd_iff.1 (Odd.of_dvd_nat (Nat.odd_iff.2 hD) hd)
  conv_rhs => rw [← Nat.mul_div_cancel' hd, t2_χ8_mul]
  linear_combination (-(t2_χ8 (D / d))) * t2_χ8_sq_of_odd hodd

lemma t2_χ5_div {M d : ℕ} (hM : ¬ 5 ∣ M) (hd : d ∣ M) : t2_χ5 (M / d) = t2_χ5 M * t2_χ5 d := by
  have h5 : ¬ 5 ∣ d := fun h ↦ hM (h.trans hd)
  conv_rhs => rw [← Nat.mul_div_cancel' hd, t2_χ5_mul]
  linear_combination (-(t2_χ5 (M / d))) * t2_χ5_sq_of_not_dvd h5

/-- `c_D(E₃) = χ₈(D)c_D(E₁)` for odd `D`. -/
lemma t2_E3_odd {D : ℕ} (hD : D % 2 = 1) : t2_E3 D = t2_χ8 D * t2_E1 D := by
  rw [t2_E3, t2_E1, mul_sum]
  refine sum_congr rfl fun d hd ↦ ?_
  rw [t2_χ8_div hD (Nat.dvd_of_mem_divisors hd), t2_χ40]; ring

/-- `c_D(E₂) = χ₈(D)c_D(E₄)` for odd `D`. -/
lemma t2_E2_odd {D : ℕ} (hD : D % 2 = 1) : t2_E2 D = t2_χ8 D * t2_E4 D := by
  rw [t2_E2, t2_E4, mul_sum]
  refine sum_congr rfl fun d hd ↦ ?_
  rw [t2_χ40, t2_χ8_div hD (Nat.dvd_of_mem_divisors hd)]; ring

/-- `c_M(E₄) = χ₅(M)c_M(E₁)` for `5 ∤ M`. -/
lemma t2_E4_coprime {M : ℕ} (hM : ¬ 5 ∣ M) : t2_E4 M = t2_χ5 M * t2_E1 M := by
  rw [t2_E4, t2_E1, mul_sum]
  refine sum_congr rfl fun d hd ↦ ?_
  rw [t2_χ5_div hM (Nat.dvd_of_mem_divisors hd), t2_χ40]; ring

/-! ## Lemma P336 -/

lemma t2_E1_double (k : ℕ) : t2_E1 (2 * k) = t2_E1 k := by
  simp only [t2_E1_eq]
  rw [t2_S_two (u := fun _ ↦ 1) (w := fun d ↦ t2_χ40 d * d) (fun _ _ ↦ by simp) rfl t2_χ40d_mul
    (by simp [t2_χ40_one]) 1 t2_E1_two_pow, one_mul]

lemma t2_E2_double (k : ℕ) : t2_E2 (2 * k) = 2 * t2_E2 k :=
  t2_S_two t2_χ40_mul t2_χ40_one t2_id_mul (by simp) 2 t2_E2_two_pow k

lemma t2_E3_double (k : ℕ) : t2_E3 (2 * k) = -2 * t2_E3 k := by
  simp only [t2_E3_eq]
  exact t2_S_two t2_χ8_mul t2_χ8_one t2_χ5d_mul (by simp [t2_χ5_one]) (-2) t2_E3_two_pow k

lemma t2_E4_double (k : ℕ) : t2_E4 (2 * k) = -t2_E4 k := by
  simp only [t2_E4_eq]
  rw [t2_S_two t2_χ5_mul t2_χ5_one t2_χ8d_mul (by simp [t2_χ8_one]) (-1) t2_E4_two_pow k]
  ring

lemma t2_odd_of_odd (c : ℕ → ℚ) (l : ℚ) {n : ℕ} (hn : n % 2 = 1) : t2_odd c l n = c n := by
  simp [t2_odd, Nat.dvd_iff_mod_eq_zero, hn]

/-- `c_D(E_B)` at odd `D`. -/
lemma t2_EB_odd (b : ℚ) {D : ℕ} (hD : D % 2 = 1) :
    t2_EB b D = (3 * t2_E1 D - t2_χ8 D * t2_E4 D - 3 * (t2_χ8 D * t2_E1 D) + t2_E4 D) / 16 := by
  simp only [t2_EB, t2_odd_of_odd _ _ hD, t2_e1, show D ≠ 0 by omega, ite_false, t2_E3_odd hD,
    t2_E2_odd hD]
  push_cast; ring

/-- **Lemma P336** (v247), part 1 and the closed form of part 2:
(1) `c_n(E_B) = 0` for `n = 0`, `n` even, or `n ≡ 1, 7 (mod 8)`;
(2) for `D = 5^a M ≡ 3 (mod 8)`, `5 ∤ M`:
`c_D(E_B) = (3 + (−5)^a χ₅(M))/8 · σ₁^{χ₄₀}(M)`, `σ₁^{χ₄₀}(M) = Σ_{d|M} χ₄₀(d)d`.

[formalises: v247 Lemma P336 (1 and the closed form in 2)]

Scope: `E_B` coefficientwise (`t2_EB b n`, in `ℚ`), built as in v247 §2 from the four divisor
sums `t2_E1`–`t2_E4` (`n ≥ 1`), the constant term `b` of `E₁` arbitrary (the value `−B_{2,χ₄₀}/4`
is not needed), and the odd projections `Ẽ_j = E_j(τ) − λ_j E_j(2τ)` as `t2_odd`; `χ₈, χ₅, χ₄₀` by
residues (`t2_χ8`, `t2_χ5`, `t2_χ40`); `σ₁^{χ₄₀}` is `t2_E1`. Not formalised: that `E_B` is a
modular form in `M₂(Γ₀(80), χ₄₀)` (not used here), the integrality `c_D(E_B) ∈ ℤ` and the
congruence `c_D(E_B) ≡ 3H(D) (mod 2)` of part 2 (Hurwitz class numbers, genus theory). -/
theorem lemmaP336 (b : ℚ) :
    (∀ n : ℕ, (n = 0 ∨ 2 ∣ n ∨ n % 8 = 1 ∨ n % 8 = 7) → t2_EB b n = 0) ∧
    ∀ a M : ℕ, ¬ 5 ∣ M → (5 ^ a * M) % 8 = 3 →
      t2_EB b (5 ^ a * M) = (3 + (-5 : ℚ) ^ a * t2_χ5 M) / 8 * t2_E1 M := by
  refine ⟨fun n hn ↦ ?_, fun a M hM hD ↦ ?_⟩
  · rcases (show 2 ∣ n ∨ n % 8 = 1 ∨ n % 8 = 7 by rcases hn with rfl | h <;> simp_all) with
      ⟨k, rfl⟩ | h
    · have h0 : t2_odd (t2_e1 b) 1 (2 * k) = 0 := by
        rcases eq_or_ne k 0 with rfl | hk
        · simp [t2_odd]
        · simp [t2_odd, t2_e1, hk, t2_E1_double]
      rw [t2_EB, h0]
      simp only [t2_odd, dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ two_pos,
        t2_E2_double, t2_E3_double, t2_E4_double]
      push_cast; ring
    · have hD : n % 2 = 1 := by omega
      have h8 : t2_χ8 n = 1 := by
        rw [t2_χ8_mod]; rcases h with h | h <;> rw [h] <;> rfl
      rw [t2_EB_odd b hD, h8]; ring
  · have hD2 : (5 ^ a * M) % 2 = 1 := by omega
    have h8 : t2_χ8 (5 ^ a * M) = -1 := by rw [t2_χ8_mod, hD]; rfl
    have hc : (5 ^ a).Coprime M :=
      Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 hM)
    rw [t2_EB_odd b hD2, h8, t2_E1_mul hc, t2_E4_mul hc, t2_E1_five_pow, t2_E4_five_pow,
      t2_E4_coprime hM]
    push_cast; ring

end MockTheta.T2
