module

public import MockTheta.N22Res
public import MockTheta.N55AObsM5
public import MockTheta.N23T87Mero
import Mathlib.Tactic

/-!
# v110 Lemma P91 (i)–(iii): the three solutions of `k = 1` in the plane of `y`

Notation of v110: `Im x > 0`, `b = x^{1/2}` (`z9_b x`), `Q = e(x)` (`z9_Q x`),
`s = Q^{1/4} = e^{πix/2}` (`z7_r x`), `c_b = i(b + 1/b)/2` (`z7_cb x`), points
`i(Mb + N/b)` are `z9_pt x M N` (so `c_b` is `(½, ½)` and `c_b + i(mb + n/b)` is
`(m + ½, n + ½)`).

* `n74_l_zeta x y = e^{−πb(y − c_b)}`, `n74_l_z x y = z(y) = −e^{−2πb(y − c_b)} = −ζ(y)²`.
* `n74_l_Gz s k ζ = Ĝ^{(k)}`: the mean of `Ĝ_d` (`n22_Ghat s d`, a function of `ζ`, `z = −ζ²`)
  over `C₁ = {i, −i}`, `C₂ = {−1}`, `C₃ = {is, −i/s}` (as `n55_G1`, `n55_G2`, `n55_G3`).
* `n74_l_G x k y = G_k(y) = Ĝ^{(k)}(z(y))`.
* `n74_l_P x k = P_k = c_b + ω_k + Λ`: in coordinates `(ℤ, ℤ)`, `(ℤ, ℤ + ½)`, `(ℤ + ½, ℤ)`.
* `n74_l_u s j = u_j = Ĝ(−Qʲ)`, the lattice values of v85/v101, taken as `Ĝ^{(2)}(−Qʲ)`;
  `n74_l_u_unique`: every `Ĝ` of v85 (any `Θr` with the rule `Θr(±1) = ∓Q^{1/4}/2` and the
  relation of Theorem 86 on the lattice) has these values.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic QSeries.AppellLerch

noncomputable section

namespace MockTheta.N74

open MockTheta.Z7 MockTheta.Z9 MockTheta.N22 MockTheta.N23 MockTheta.N55
open scoped Real

variable {x : ℂ}

/-! ### Definitions -/

/-- The first direction of `C_k`: `i`, `−1`, `is`. -/
def n74_l_d1 (s : ℂ) (k : ℕ) : ℂ := if k = 1 then I else if k = 2 then -1 else I * s

/-- The second direction of `C_k`: `−i`, `−1`, `−i/s` (the inverse of the first). -/
def n74_l_d2 (s : ℂ) (k : ℕ) : ℂ := if k = 1 then -I else if k = 2 then -1 else -I / s

/-- `Ĝ^{(k)}`, the mean of `Ĝ_d` over `C_k`, as a function of `ζ` (`z = −ζ²`). -/
def n74_l_Gz (s : ℂ) (k : ℕ) (ζ : ℂ) : ℂ :=
  (n22_Ghat s (n74_l_d1 s k) ζ + n22_Ghat s (n74_l_d2 s k) ζ) / 2

/-- `ζ(y) = e^{−πb(y − c_b)}`, so that `z(y) = −ζ(y)²`. -/
def n74_l_zeta (x y : ℂ) : ℂ := cexp (-(π * z9_b x * (y - z7_cb x)))

/-- `z(y) = −e^{−2πb(y − c_b)}`. -/
def n74_l_z (x y : ℂ) : ℂ := -cexp (-(2 * π * z9_b x * (y - z7_cb x)))

/-- `G_k(y) = Ĝ^{(k)}(z(y))`. -/
def n74_l_G (x : ℂ) (k : ℕ) (y : ℂ) : ℂ := n74_l_Gz (z7_r x) k (n74_l_zeta x y)

/-- The first coordinate offset of `P_k`: `0, 0, ½`. -/
def n74_l_a (k : ℕ) : ℝ := if k = 3 then 1 / 2 else 0

/-- The second coordinate offset of `P_k`: `0, ½, 0`. -/
def n74_l_c (k : ℕ) : ℝ := if k = 2 then 1 / 2 else 0

/-- `P_k = c_b + ω_k + Λ`, `ω₁ = i(b + 1/b)/2`, `ω₂ = ib/2`, `ω₃ = i/(2b)`. -/
def n74_l_P (x : ℂ) (k : ℕ) : Set ℂ :=
  {y | ∃ m n : ℤ, y = z9_pt x (m + n74_l_a k) (n + n74_l_c k)}

/-- The lattice values `u_j = Ĝ(−Qʲ)` (v85, v101), `Q = s⁴`, as values of `Ĝ^{(2)}`. -/
def n74_l_u (s : ℂ) (j : ℤ) : ℂ := n22_Ghat s (-1) (s ^ (2 * j))

lemma n74_l_Gz_one (s : ℂ) : n74_l_Gz s 1 = n55_G1 s := rfl

lemma n74_l_Gz_two (s : ℂ) : n74_l_Gz s 2 = n55_G2 s := by
  funext ζ; simp [n74_l_Gz, n55_G2, n74_l_d1, n74_l_d2]

lemma n74_l_Gz_three (s : ℂ) : n74_l_Gz s 3 = n55_G3 s := rfl

lemma n74_l_d2_eq (s : ℂ) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    n74_l_d2 s k = (n74_l_d1 s k)⁻¹ := by
  rcases hk with rfl | rfl | rfl <;> simp [n74_l_d1, n74_l_d2, Complex.inv_I]
  ring

lemma n74_l_Gz_neg (s : ℂ) (k : ℕ) (ζ : ℂ) : n74_l_Gz s k (-ζ) = n74_l_Gz s k ζ := by
  simp only [n74_l_Gz, n22_Ghat_neg]

/-! ### `ζ(y)` -/

lemma n74_l_zeta_ne (x y : ℂ) : n74_l_zeta x y ≠ 0 := exp_ne_zero _

lemma n74_l_z_eq (x y : ℂ) : n74_l_z x y = -n74_l_zeta x y ^ 2 := by
  rw [n74_l_z, n74_l_zeta, sq, ← Complex.exp_add]; congr 2; ring

lemma n74_l_r_sq (x : ℂ) : z7_r x ^ 2 = cexp (π * I * x) := by
  rw [z7_r, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma n74_l_zeta_add_period (hx : 0 < x.im) (y : ℂ) :
    n74_l_zeta x (y + I / z9_b x) = -n74_l_zeta x y := by
  have hb := z9_b_ne_zero hx
  rw [n74_l_zeta, n74_l_zeta, show -(π * z9_b x * (y + I / z9_b x - z7_cb x)) =
    -(π * z9_b x * (y - z7_cb x)) + -(π * I) by field_simp; ring, Complex.exp_add,
    Complex.exp_neg (π * I), Complex.exp_pi_mul_I]
  ring

lemma n74_l_zeta_add_ib (hx : 0 < x.im) (y : ℂ) :
    n74_l_zeta x (y + I * z9_b x) = n74_l_zeta x y / z7_r x ^ 2 := by
  have h2 := z9_b_sq hx
  rw [n74_l_r_sq, n74_l_zeta, n74_l_zeta, div_eq_mul_inv, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  linear_combination (-(π * I)) * h2

lemma n74_l_zeta_add_two_ib (hx : 0 < x.im) (y : ℂ) :
    n74_l_zeta x (y + 2 * I * z9_b x) = n74_l_zeta x y / z7_r x ^ 4 := by
  rw [show y + 2 * I * z9_b x = y + I * z9_b x + I * z9_b x by ring, n74_l_zeta_add_ib hx,
    n74_l_zeta_add_ib hx, div_div, ← pow_add]

lemma n74_l_zeta_sq (x y : ℂ) :
    n74_l_zeta x y ^ 2 = cexp (-(2 * π * z9_b x * (y - z7_cb x))) := by
  have := n74_l_z_eq x y; rw [n74_l_z] at this; linear_combination this

/-- `b(z9_pt M N − c_b) = i((M − ½)x + (N − ½))`. -/
lemma n74_l_b_mul_sub (hx : 0 < x.im) (M N : ℝ) :
    z9_b x * (z9_pt x M N - z7_cb x) = I * ((M - 1 / 2) * x + (N - 1 / 2)) := by
  rw [mul_sub, z9_b_mul_pt hx, n22_cb_eq, z9_b_mul_pt hx]; push_cast; ring

/-! ### The pole sets -/

/-- `j(e(B + Ax)·ζ(y)²; Q) = 0` iff `y = (m + ½ + A, n + ½ + B)` for integers `m, n`. -/
lemma n74_l_jTheta_eq_zero_iff (hx : 0 < x.im) (A B : ℝ) (y : ℂ) :
    jTheta (z9_Q x) (cexp (2 * π * I * (B + A * x)) * n74_l_zeta x y ^ 2) = 0 ↔
      ∃ m n : ℤ, y = z9_pt x (m + 1 / 2 + A) (n + 1 / 2 + B) := by
  have hb := z9_b_ne_zero hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hw : cexp (2 * π * I * (B + A * x)) * n74_l_zeta x y ^ 2 ≠ 0 :=
    mul_ne_zero (exp_ne_zero _) (pow_ne_zero _ (n74_l_zeta_ne x y))
  rw [jTheta_eq_zero_iff (z9_Q_ne_zero x) (z9_norm_Q_lt_one hx) hw, n74_l_zeta_sq,
    ← Complex.exp_add]
  constructor
  · rintro ⟨k, hk⟩
    rw [z9_Q, ← Complex.exp_int_mul, Complex.exp_eq_exp_iff_exists_int] at hk
    obtain ⟨l, hl⟩ := hk
    refine ⟨-k, -l, mul_left_cancel₀ hb ?_⟩
    rw [z9_b_mul_pt hx]
    have e : z9_b x * y = z9_b x * z7_cb x + I * ((A - k) * x + (B - l)) := by
      have h2 : 2 * π * (z9_b x * y - z9_b x * z7_cb x - I * ((A - k) * x + (B - l))) =
          0 := by linear_combination (norm := ring_nf) (-1) * hl
      have : z9_b x * y - z9_b x * z7_cb x - I * ((A - k) * x + (B - l)) = 0 := by
        rcases mul_eq_zero.1 h2 with h | h
        · exfalso; simp [hpi] at h
        · exact h
      linear_combination this
    rw [e, n22_cb_eq, z9_b_mul_pt hx]; push_cast; ring
  · rintro ⟨m, n, rfl⟩
    refine ⟨-m, ?_⟩
    rw [z9_Q, ← Complex.exp_int_mul, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-n, ?_⟩
    have e := n74_l_b_mul_sub hx (m + 1 / 2 + A) (n + 1 / 2 + B)
    push_cast at e ⊢
    linear_combination (-(2 * π)) * e

/-- Reindexing the integer coordinates. -/
lemma n74_l_reindex (y : ℂ) {A B a c : ℝ} {i j : ℤ} (hA : 1 / 2 + A = i + a)
    (hB : 1 / 2 + B = j + c) :
    (∃ m n : ℤ, y = z9_pt x (m + 1 / 2 + A) (n + 1 / 2 + B)) ↔
      ∃ m n : ℤ, y = z9_pt x (m + a) (n + c) := by
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨m + i, n + j, by push_cast; rw [add_assoc, hA, add_assoc, hB]; ring_nf⟩
  · rintro ⟨m, n, rfl⟩
    exact ⟨m - i, n - j, by push_cast; rw [add_assoc, hA, add_assoc, hB]; ring_nf⟩

/-- The pole set of `ζ ↦ Ĝ_d(ζ(y))` for `d²s² = e(B + Ax)`. -/
lemma n74_l_pole_iff_of (hx : 0 < x.im) {d : ℂ} {A B : ℝ} (k : ℕ)
    (hd : d ^ 2 * cexp (π * I * x) = cexp (2 * π * I * (B + A * x)))
    (hA : ∃ i : ℤ, 1 / 2 + A = i + n74_l_a k) (hB : ∃ j : ℤ, 1 / 2 + B = j + n74_l_c k)
    (y : ℂ) :
    jTheta (z7_r x ^ 4) (d ^ 2 * z7_r x ^ 2 * n74_l_zeta x y ^ 2) = 0 ↔ y ∈ n74_l_P x k := by
  obtain ⟨i, hi⟩ := hA
  obtain ⟨j, hj⟩ := hB
  rw [z9_r_pow_four, n74_l_r_sq, hd, n74_l_jTheta_eq_zero_iff hx]
  exact n74_l_reindex y hi hj

lemma n74_l_d1_one (s : ℂ) : n74_l_d1 s 1 = I := by simp [n74_l_d1]
lemma n74_l_d1_two (s : ℂ) : n74_l_d1 s 2 = -1 := by simp [n74_l_d1]
lemma n74_l_d1_three (s : ℂ) : n74_l_d1 s 3 = I * s := by simp [n74_l_d1]
lemma n74_l_d2_one (s : ℂ) : n74_l_d2 s 1 = -I := by simp [n74_l_d2]
lemma n74_l_d2_two (s : ℂ) : n74_l_d2 s 2 = -1 := by simp [n74_l_d2]
lemma n74_l_d2_three (s : ℂ) : n74_l_d2 s 3 = -I / s := by simp [n74_l_d2]

/-- The pole sets of `Ĝ_d ∘ ζ` for the two directions of `C_k` are `P_k`. -/
lemma n74_l_pole_iff (hx : 0 < x.im) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) (y : ℂ) :
    (jTheta (z7_r x ^ 4) (n74_l_d1 (z7_r x) k ^ 2 * z7_r x ^ 2 * n74_l_zeta x y ^ 2) = 0 ↔
      y ∈ n74_l_P x k) ∧
    (jTheta (z7_r x ^ 4) (n74_l_d2 (z7_r x) k ^ 2 * z7_r x ^ 2 * n74_l_zeta x y ^ 2) = 0 ↔
      y ∈ n74_l_P x k) := by
  have hI2 : (I : ℂ) ^ 2 = cexp (2 * π * I * (1 / 2)) := by
    rw [I_sq, show 2 * π * I * (1 / 2 : ℂ) = π * I by ring, Complex.exp_pi_mul_I]
  rcases hk with rfl | rfl | rfl
  · have e : ∀ d : ℂ, d ^ 2 = I ^ 2 → d ^ 2 * cexp (π * I * x) =
        cexp (2 * π * I * (((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * x)) := fun d hd ↦ by
      rw [hd, hI2, ← Complex.exp_add]; push_cast; ring_nf
    have hA : ∃ i : ℤ, 1 / 2 + (1 / 2 : ℝ) = i + n74_l_a 1 := ⟨1, by norm_num [n74_l_a]⟩
    have hB : ∃ j : ℤ, 1 / 2 + (1 / 2 : ℝ) = j + n74_l_c 1 := ⟨1, by norm_num [n74_l_c]⟩
    rw [n74_l_d1_one, n74_l_d2_one]
    exact ⟨n74_l_pole_iff_of hx 1 (e I rfl) hA hB y,
      n74_l_pole_iff_of hx 1 (e (-I) (by ring)) hA hB y⟩
  · have e : ((-1 : ℂ)) ^ 2 * cexp (π * I * x) =
        cexp (2 * π * I * (((0 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * x)) := by
      push_cast; ring_nf
    have hA : ∃ i : ℤ, 1 / 2 + (1 / 2 : ℝ) = i + n74_l_a 2 := ⟨1, by norm_num [n74_l_a]⟩
    have hB : ∃ j : ℤ, 1 / 2 + (0 : ℝ) = j + n74_l_c 2 := ⟨0, by norm_num [n74_l_c]⟩
    rw [n74_l_d1_two, n74_l_d2_two]
    exact ⟨n74_l_pole_iff_of hx 2 e hA hB y, n74_l_pole_iff_of hx 2 e hA hB y⟩
  · have e1 : (I * z7_r x) ^ 2 * cexp (π * I * x) =
        cexp (2 * π * I * (((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * x)) := by
      rw [mul_pow, n74_l_r_sq, hI2, ← Complex.exp_add, ← Complex.exp_add]; push_cast; ring_nf
    have e2 : (-I / z7_r x) ^ 2 * cexp (π * I * x) =
        cexp (2 * π * I * (((1 / 2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * x)) := by
      have hr0 : z7_r x ^ 2 ≠ 0 := pow_ne_zero 2 (exp_ne_zero _)
      rw [div_pow, neg_sq, ← n74_l_r_sq, hI2, div_mul_cancel₀ _ hr0]
      push_cast; ring_nf
    rw [n74_l_d1_three, n74_l_d2_three]
    exact ⟨n74_l_pole_iff_of hx 3 e1 ⟨1, by norm_num [n74_l_a]⟩ ⟨1, by norm_num [n74_l_c]⟩ y,
      n74_l_pole_iff_of hx 3 e2 ⟨0, by norm_num [n74_l_a]⟩ ⟨1, by norm_num [n74_l_c]⟩ y⟩

/-! ### Non-poles on the lattice -/

lemma n74_l_hr (s : ℂ) : ‖s ^ 2‖ = ‖s‖ ^ (2 : ℤ) := by simp

/-- A unit `c ≠ 1` times an even power of `s` is not a power of `s²`. -/
lemma n74_l_ne_even {s c : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (hc : ‖c‖ = 1) (hc1 : c ≠ 1)
    (n : ℤ) : ∀ k : ℤ, c * s ^ (2 * n) ≠ (s ^ 2) ^ k := by
  intro k hk
  have h2 : (s ^ 2) ^ n = s ^ (2 * n) := by rw [zpow_mul]; norm_cast
  have hs2 : (s ^ 2) ^ n ≠ 0 := zpow_ne_zero _ (pow_ne_zero 2 hs0)
  refine n55_unit_ne_zpow hs0 hs hc hc1 (n := 2) (by norm_num) (n74_l_hr s) (k - n) ?_
  rw [zpow_sub₀ (pow_ne_zero 2 hs0), ← hk, ← h2]; field_simp

/-- A unit times an odd power of `s` is not a power of `s²`. -/
lemma n74_l_ne_odd {s c : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (hc : ‖c‖ = 1) (n : ℤ) :
    ∀ k : ℤ, c * s ^ (2 * n + 1) ≠ (s ^ 2) ^ k :=
  n55_ne_zpow hs0 hs (m := 2 * n + 1) (by rw [norm_mul, hc, one_mul, norm_zpow])
    (n74_l_hr s) (fun k h ↦ by omega)

lemma n74_l_odd_eq {s : ℂ} (hs0 : s ≠ 0) (j : ℤ) : s ^ (2 * j) / s = s ^ (2 * (j - 1) + 1) := by
  rw [show 2 * (j - 1) + 1 = 2 * j - 1 by ring, zpow_sub_one₀ hs0, div_eq_mul_inv]

lemma n74_l_even_eq {s : ℂ} (hs0 : s ≠ 0) (j : ℤ) : s ^ (2 * j) / s ^ 2 = s ^ (2 * (j - 1)) := by
  rw [show 2 * (j - 1) = 2 * j - 2 by ring, zpow_sub₀ hs0]; norm_cast

/-- The directions of `C_k` are not powers of `s²`. -/
lemma n74_l_dir_ne {s : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    (∀ j : ℤ, n74_l_d1 s k ≠ (s ^ 2) ^ j) ∧ ∀ j : ℤ, n74_l_d2 s k ≠ (s ^ 2) ^ j := by
  have hI : (I : ℂ) ≠ 1 := fun h ↦ by simpa using congrArg Complex.im h
  have hI' : -(I : ℂ) ≠ 1 := fun h ↦ by simpa using congrArg Complex.im h
  rcases hk with rfl | rfl | rfl
  · rw [n74_l_d1_one, n74_l_d2_one]
    exact ⟨n55_unit_ne_zpow hs0 hs (by simp) hI (by norm_num) (n74_l_hr s),
      n55_unit_ne_zpow hs0 hs (by simp) hI' (by norm_num) (n74_l_hr s)⟩
  · rw [n74_l_d1_two, n74_l_d2_two]
    have h := n55_unit_ne_zpow hs0 hs (x := -1) (by simp) (by norm_num) (n := 2) (by norm_num)
      (n74_l_hr s)
    exact ⟨h, h⟩
  · rw [n74_l_d1_three, n74_l_d2_three]
    exact ⟨n55_ne_zpow hs0 hs (m := 1) (by simp) (n74_l_hr s) (fun k h ↦ by omega),
      n55_ne_zpow hs0 hs (m := -1) (by simp) (n74_l_hr s) (fun k h ↦ by omega)⟩

/-- The lattice points `ζ = εs^{2j}` are not poles of `Θ_d`, `d ∈ C_k`. -/
lemma n74_l_lat_ne {s : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3)
    {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (j : ℤ) :
    (∀ l : ℤ, -(ε * s ^ (2 * j)) / s * n74_l_d1 s k ≠ (s ^ 2) ^ l) ∧
      ∀ l : ℤ, -(ε * s ^ (2 * j)) / s * n74_l_d2 s k ≠ (s ^ 2) ^ l := by
  have hεn : ‖ε‖ = 1 := by rcases hε with rfl | rfl <;> simp
  have hεI : ε * I ≠ 1 := by
    rcases hε with rfl | rfl <;> intro h <;> simpa using congrArg Complex.im h
  have hεI' : -ε * I ≠ 1 := by
    rcases hε with rfl | rfl <;> intro h <;> simpa using congrArg Complex.im h
  have hO := n74_l_odd_eq hs0 j
  have hE := n74_l_even_eq hs0 j
  rcases hk with rfl | rfl | rfl
  · rw [n74_l_d1_one, n74_l_d2_one]
    refine ⟨fun l ↦ ?_, fun l ↦ ?_⟩
    · rw [show -(ε * s ^ (2 * j)) / s * I = (-ε * I) * (s ^ (2 * j) / s) by ring, hO]
      exact n74_l_ne_odd hs0 hs (by simp [hεn]) (j - 1) l
    · rw [show -(ε * s ^ (2 * j)) / s * -I = (ε * I) * (s ^ (2 * j) / s) by ring, hO]
      exact n74_l_ne_odd hs0 hs (by simp [hεn]) (j - 1) l
  · rw [n74_l_d1_two, n74_l_d2_two]
    have h : ∀ l : ℤ, -(ε * s ^ (2 * j)) / s * -1 ≠ (s ^ 2) ^ l := fun l ↦ by
      rw [show -(ε * s ^ (2 * j)) / s * -1 = ε * (s ^ (2 * j) / s) by ring, hO]
      exact n74_l_ne_odd hs0 hs hεn (j - 1) l
    exact ⟨h, h⟩
  · rw [n74_l_d1_three, n74_l_d2_three]
    refine ⟨fun l ↦ ?_, fun l ↦ ?_⟩
    · rw [show -(ε * s ^ (2 * j)) / s * (I * s) = (-ε * I) * s ^ (2 * j) by field_simp]
      exact n74_l_ne_even hs0 hs (by simp [hεn]) hεI' j l
    · rw [show -(ε * s ^ (2 * j)) / s * (-I / s) = (ε * I) * (s ^ (2 * j) / s ^ 2) by
        field_simp, hE]
      exact n74_l_ne_even hs0 hs (by simp [hεn]) hεI (j - 1) l

/-! ### Lemma P91 (i), (ii): meromorphy, periodicity, the equation, the poles -/

lemma n74_l_r_ne (x : ℂ) : z7_r x ≠ 0 := exp_ne_zero _

lemma n74_l_hasDerivAt_zeta (x y : ℂ) :
    HasDerivAt (n74_l_zeta x) (n74_l_zeta x y * -(π * z9_b x)) y := by
  have h : HasDerivAt (fun y ↦ -(π * z9_b x * (y - z7_cb x))) (-(π * z9_b x)) y := by
    have := ((hasDerivAt_id y).sub_const (z7_cb x)).const_mul (π * z9_b x)
    rw [mul_one] at this
    exact this.neg
  exact h.cexp

lemma n74_l_analyticAt_zeta (x y : ℂ) : AnalyticAt ℂ (n74_l_zeta x) y := by
  have : Differentiable ℂ (n74_l_zeta x) := fun y ↦ (n74_l_hasDerivAt_zeta x y).differentiableAt
  exact this.analyticAt y

lemma n74_l_G_comp (x : ℂ) (k : ℕ) :
    n74_l_G x k = n74_l_Gz (z7_r x) k ∘ n74_l_zeta x := rfl

lemma n74_l_n22_eq (s d : ℂ) : n22_Ghat s d = n23_Ghat s d :=
  funext fun ζ ↦ (n23_Ghat_eq_n22 s d ζ).symm

lemma n74_l_dir_ne_zero {s : ℂ} (hs0 : s ≠ 0) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    n74_l_d1 s k ≠ 0 ∧ n74_l_d2 s k ≠ 0 := by
  rcases hk with rfl | rfl | rfl
  · rw [n74_l_d1_one, n74_l_d2_one]; exact ⟨I_ne_zero, neg_ne_zero.2 I_ne_zero⟩
  · rw [n74_l_d1_two, n74_l_d2_two]; norm_num
  · rw [n74_l_d1_three, n74_l_d2_three]
    exact ⟨mul_ne_zero I_ne_zero hs0, div_ne_zero (neg_ne_zero.2 I_ne_zero) hs0⟩

/-- **(ii), analyticity**: `G_k` is analytic off `P_k`. -/
theorem n74_l_analyticAt_G (hx : 0 < x.im) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) {y : ℂ}
    (hy : y ∉ n74_l_P x k) : AnalyticAt ℂ (n74_l_G x k) y := by
  have hr0 := n74_l_r_ne x
  have hr := z9_norm_r_lt_one hx
  obtain ⟨h1, h2⟩ := n74_l_pole_iff hx hk y
  obtain ⟨hd1, hd2⟩ := n74_l_dir_ne_zero hr0 hk
  have a1 := n23_analyticAt_Ghat hr0 hr hd1 (n74_l_zeta_ne x y) (fun h ↦ hy (h1.1 h))
  have a2 := n23_analyticAt_Ghat hr0 hr hd2 (n74_l_zeta_ne x y) (fun h ↦ hy (h2.1 h))
  rw [n74_l_G_comp]
  refine AnalyticAt.comp ?_ (n74_l_analyticAt_zeta x y)
  unfold n74_l_Gz
  rw [n74_l_n22_eq, n74_l_n22_eq]
  exact (a1.add a2).div_const

/-- **(i), (ii), meromorphy**: `G_k` is meromorphic everywhere, with poles at most simple. -/
theorem n74_l_simplePoleAt_G (hx : 0 < x.im) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) (y : ℂ) :
    MeromorphicAt (n74_l_G x k) y ∧ -1 ≤ meromorphicOrderAt (n74_l_G x k) y := by
  have hr0 := n74_l_r_ne x
  have hr := z9_norm_r_lt_one hx
  obtain ⟨hd1, hd2⟩ := n74_l_dir_ne_zero hr0 hk
  have s1 := n23_simplePoleAt_Ghat hr0 hr hd1 (n74_l_zeta_ne x y)
  have s2 := n23_simplePoleAt_Ghat hr0 hr hd2 (n74_l_zeta_ne x y)
  have s3 : n23_SimplePoleAt (n74_l_Gz (z7_r x) k) (n74_l_zeta x y) := by
    refine ((s1.add s2).analytic_mul (analyticAt_const (v := (1 / 2 : ℂ)))).congr
      (Eventually.of_forall fun ζ ↦ ?_)
    simp only [n74_l_Gz, n74_l_n22_eq]; ring
  have hz := n74_l_analyticAt_zeta x y
  have hd : deriv (n74_l_zeta x) y ≠ 0 := by
    rw [(n74_l_hasDerivAt_zeta x y).deriv]
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero (n74_l_zeta_ne x y) (neg_ne_zero.2 (mul_ne_zero hpi (z9_b_ne_zero hx)))
  rw [n74_l_G_comp]
  refine ⟨s3.1.comp_analyticAt hz, ?_⟩
  rw [meromorphicOrderAt_comp_of_deriv_ne_zero hz hd]
  exact s3.2

/-- **(i), periodicity**: `G_k(y + i/b) = G_k(y)`. -/
theorem n74_l_G_periodic (hx : 0 < x.im) (k : ℕ) (y : ℂ) :
    n74_l_G x k (y + I / z9_b x) = n74_l_G x k y := by
  rw [n74_l_G, n74_l_zeta_add_period hx, n74_l_Gz_neg, n74_l_G]

/-- **(i), the equation**: `G_k(y) = 1 + (z(y)/Q)·G_k(y + ib) − (z(y)/Q²)·G_k(y + 2ib)` off
`P_k`. -/
theorem n74_l_G_eq (hx : 0 < x.im) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) {y : ℂ}
    (hy : y ∉ n74_l_P x k) :
    n74_l_G x k y = 1 + n74_l_z x y / z9_Q x * n74_l_G x k (y + I * z9_b x) -
      n74_l_z x y / z9_Q x ^ 2 * n74_l_G x k (y + 2 * I * z9_b x) := by
  have hr0 := n74_l_r_ne x
  have hr := z9_norm_r_lt_one hx
  obtain ⟨h1, h2⟩ := n74_l_pole_iff hx hk y
  obtain ⟨hd1, hd2⟩ := n74_l_dir_ne_zero hr0 hk
  obtain ⟨hn1, hn2⟩ := n74_l_dir_ne hr0 hr hk
  have e1 := (n23_theorem87_a hr0 hr hd1 hn1).2.2.1 _ (n74_l_zeta_ne x y) (fun h ↦ hy (h1.1 h))
  have e2 := (n23_theorem87_a hr0 hr hd2 hn2).2.2.1 _ (n74_l_zeta_ne x y) (fun h ↦ hy (h2.1 h))
  simp only [n74_l_G, n74_l_Gz, n74_l_zeta_add_ib hx, n74_l_zeta_add_two_ib hx, n74_l_n22_eq,
    n74_l_z_eq, ← z9_r_pow_four]
  rw [e1, e2]
  ring

/-! ### Lemma P91 (iii): the values on the lattice -/

/-- Two functions with the same values at `±1` and the relation of Theorem 86 at the lattice
points `εs^{2j}` agree at all lattice points. -/
lemma n74_l_lattice_unique {s : ℂ} (hs0 : s ≠ 0) {Θ Θ' : ℂ → ℂ} (h1 : Θ 1 = Θ' 1)
    (hm1 : Θ (-1) = Θ' (-1))
    (hΘ : ∀ ε : ℂ, (ε = 1 ∨ ε = -1) → ∀ j : ℤ,
      Θ (ε * s ^ (2 * j)) - ε * s ^ (2 * j) / s ^ 3 * Θ (ε * s ^ (2 * j) / s ^ 2) = 1)
    (hΘ' : ∀ ε : ℂ, (ε = 1 ∨ ε = -1) → ∀ j : ℤ,
      Θ' (ε * s ^ (2 * j)) - ε * s ^ (2 * j) / s ^ 3 * Θ' (ε * s ^ (2 * j) / s ^ 2) = 1)
    {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (j : ℤ) : Θ (ε * s ^ (2 * j)) = Θ' (ε * s ^ (2 * j)) := by
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hstep : ∀ i : ℤ, ε * s ^ (2 * i) / s ^ 2 = ε * s ^ (2 * (i - 1)) := fun i ↦ by
    rw [mul_div_assoc, n74_l_even_eq hs0]
  induction j using Int.induction_on with
  | zero => rcases hε with rfl | rfl <;> simpa
  | succ i ih =>
    have a := hΘ ε hε (i + 1)
    have b := hΘ' ε hε (i + 1)
    rw [hstep, add_sub_cancel_right, ih] at a
    rw [hstep, add_sub_cancel_right] at b
    linear_combination a - b
  | pred i ih =>
    have a := hΘ ε hε (-i)
    have b := hΘ' ε hε (-i)
    rw [hstep, ih] at a
    rw [hstep] at b
    have hc : ε * s ^ (2 * -(i : ℤ)) / s ^ 3 ≠ 0 :=
      div_ne_zero (mul_ne_zero hε0 (zpow_ne_zero _ hs0)) (pow_ne_zero 3 hs0)
    have := mul_left_cancel₀ hc (by linear_combination b - a :
      ε * s ^ (2 * -(i : ℤ)) / s ^ 3 * Θ (ε * s ^ (2 * (-(i : ℤ) - 1))) =
        ε * s ^ (2 * -(i : ℤ)) / s ^ 3 * Θ' (ε * s ^ (2 * (-(i : ℤ) - 1))))
    exact this

/-- `Ĝ` of v85 depends only on the values of `Θr` at `±ζ`. -/
lemma n74_l_GhatOf_congr {s : ℂ} {Θ Θ' : ℂ → ℂ} {ζ : ℂ} (h : Θ ζ = Θ' ζ)
    (h' : Θ (-ζ) = Θ' (-ζ)) : n23_GhatOf s Θ ζ = n23_GhatOf s Θ' ζ := by
  simp only [n23_GhatOf, n23_ThatOf, h, h']

/-- The rule of v85 and the relation of Theorem 86 on the lattice for `Θr`. -/
def n74_l_Rule (s : ℂ) (Θr : ℂ → ℂ) : Prop :=
  Θr 1 = -(s / 2) ∧ Θr (-1) = s / 2 ∧ ∀ ε : ℂ, (ε = 1 ∨ ε = -1) → ∀ j : ℤ,
    Θr (ε * s ^ (2 * j)) - ε * s ^ (2 * j) / s ^ 3 * Θr (ε * s ^ (2 * j) / s ^ 2) = 1

/-- The mean of `Θ_d` over `C_k` satisfies the rule (Theorem 87 (a), (b)). -/
lemma n74_l_rule_mean {s : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {k : ℕ}
    (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    n74_l_Rule s (fun ζ ↦ (n23_Theta s (n74_l_d1 s k) ζ + n23_Theta s (n74_l_d2 s k) ζ) / 2) := by
  obtain ⟨hd1, hd2⟩ := n74_l_dir_ne_zero hs0 hk
  obtain ⟨hn1, hn2⟩ := n74_l_dir_ne hs0 hs hk
  have hinv := n74_l_d2_eq s hk
  have hb := n23_theorem87_b hs0 hs hd1 hn1
  refine ⟨?_, ?_, ?_⟩
  · rw [hinv]
    refine (hb.2.2.1 fun l h ↦ (n74_l_lat_ne hs0 hs hk (Or.inl rfl) 0).1 l ?_).trans (by ring)
    rw [← h]; simp only [mul_zero, zpow_zero, mul_one]; ring
  · rw [hinv]
    refine hb.2.2.2 fun l h ↦ (n74_l_lat_ne hs0 hs hk (Or.inr rfl) 0).1 l ?_
    rw [← h]; simp only [mul_zero, zpow_zero, mul_one]; ring
  · intro ε hε j
    have hz : ε * s ^ (2 * j) ≠ 0 := mul_ne_zero (by rcases hε with rfl | rfl <;> norm_num)
      (zpow_ne_zero _ hs0)
    obtain ⟨l1, l2⟩ := n74_l_lat_ne hs0 hs hk hε j
    have a1 := (n23_theorem87_a hs0 hs hd1 hn1).1 _ hz fun l ↦ by
      have := l1 l; rwa [neg_div] at this ⊢
    have a2 := (n23_theorem87_a hs0 hs hd2 hn2).1 _ hz fun l ↦ by
      have := l2 l; rwa [neg_div] at this ⊢
    simp only
    linear_combination (a1 + a2) / 2

/-- `Ĝ^{(k)} = Ĝ` of v85 for `Θr` the mean of `Θ_d` over `C_k`. -/
lemma n74_l_Gz_eq_GhatOf (s : ℂ) (k : ℕ) (ζ : ℂ) :
    n74_l_Gz s k ζ = n23_GhatOf s
      (fun ζ ↦ (n23_Theta s (n74_l_d1 s k) ζ + n23_Theta s (n74_l_d2 s k) ζ) / 2) ζ := by
  simp only [n74_l_Gz, n74_l_n22_eq, n23_Ghat_eq, n23_GhatOf, n23_ThatOf]; ring

/-- **The lattice values of v85.** Every `Θr` with the rule `Θr(±1) = ∓Q^{1/4}/2` and the
relation `Θr(ζ) − ζQ^{−3/4}Θr(ζQ^{−1/2}) = 1` at the lattice points `ζ = εQ^{j/2}` gives a `Ĝ`
(Theorem 86 of v85) with `Ĝ(εQ^{j/2}) = u_j` (`z = −Qʲ`). -/
theorem n74_l_u_unique {s : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {Θr : ℂ → ℂ}
    (hΘ : n74_l_Rule s Θr) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (j : ℤ) :
    n23_GhatOf s Θr (ε * s ^ (2 * j)) = n74_l_u s j := by
  have h2 := n74_l_rule_mean hs0 hs (k := 2) (Or.inr (Or.inl rfl))
  simp only [n74_l_d1_two, n74_l_d2_two, add_self_div_two] at h2
  have hu : n74_l_u s j = n23_GhatOf s (n23_Theta s (-1)) (ε * s ^ (2 * j)) := by
    rw [n74_l_u, n74_l_n22_eq, n23_Ghat_eq]
    rcases hε with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul, n23_GhatOf_neg]
  have hU := fun {ε : ℂ} (hε : ε = 1 ∨ ε = -1) ↦ n74_l_lattice_unique hs0
    (hΘ.1.trans h2.1.symm) (hΘ.2.1.trans h2.2.1.symm) hΘ.2.2 h2.2.2 hε j
  rw [hu]
  refine n74_l_GhatOf_congr (hU hε) ?_
  rw [← neg_mul]
  exact hU (by rcases hε with rfl | rfl <;> norm_num)

/-- `ζ` at the lattice point `c_b + i(mb + n/b)` is `±s^{−2m}`. -/
lemma n74_l_zeta_lattice (hx : 0 < x.im) (m n : ℤ) :
    n74_l_zeta x (z9_pt x (m + 1 / 2) (n + 1 / 2)) = z7_r x ^ (2 * -m) ∨
      n74_l_zeta x (z9_pt x (m + 1 / 2) (n + 1 / 2)) = -(z7_r x ^ (2 * -m)) := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg, n74_l_zeta_sq, mul_assoc (2 * (π : ℂ)),
    n74_l_b_mul_sub hx, z7_r,
    ← Complex.exp_int_mul, ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-n, by push_cast; ring⟩

/-- **(iii)**: `G_k(c_b + i(mb + n/b)) = u_{−m}` for all `m, n ∈ ℤ`. -/
theorem n74_l_G_lattice (hx : 0 < x.im) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) (m n : ℤ) :
    n74_l_G x k (z9_pt x (m + 1 / 2) (n + 1 / 2)) = n74_l_u (z7_r x) (-m) := by
  have hr0 := n74_l_r_ne x
  have hr := z9_norm_r_lt_one hx
  rw [n74_l_G, n74_l_Gz_eq_GhatOf]
  rcases n74_l_zeta_lattice hx m n with h | h <;> rw [h]
  · simpa using n74_l_u_unique hr0 hr (n74_l_rule_mean hr0 hr hk) (Or.inl rfl) (-m)
  · rw [n23_GhatOf_neg]
    simpa using n74_l_u_unique hr0 hr (n74_l_rule_mean hr0 hr hk) (Or.inl rfl) (-m)

/-! ### Lemma P91 (i)–(iii) -/

/-- **Lemma P91 (i)** of v110: `G_k` is meromorphic, `G_k(y + i/b) = G_k(y)`, and
`G_k(y) = 1 + (z(y)/Q)·G_k(y + ib) − (z(y)/Q²)·G_k(y + 2ib)`.

Scope: `Im x > 0`, `b = x^{1/2}` principal, `k ∈ {1, 2, 3}`; `G_k = n74_l_G x k` is
`Ĝ^{(k)}(z(y))` with `Ĝ^{(k)}` the mean of `Ĝ_d` (`n22_Ghat`) over `C_k` as a function of
`ζ = e^{−πb(y − c_b)}`, `z = −ζ²` (`n74_l_z`); meromorphic at every `y ∈ ℂ`; the equation is
stated off `P_k` (`n74_l_P x k`), where the three values are finite (at `P_k` the Lean function
has junk values).
[formalises: v110 Lemma P91 (i)] -/
theorem n74_l_lemmaP91_i (hx : 0 < x.im) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    (∀ y : ℂ, MeromorphicAt (n74_l_G x k) y) ∧
    (∀ y : ℂ, n74_l_G x k (y + I / z9_b x) = n74_l_G x k y) ∧
    ∀ y : ℂ, y ∉ n74_l_P x k →
      n74_l_G x k y = 1 + n74_l_z x y / z9_Q x * n74_l_G x k (y + I * z9_b x) -
        n74_l_z x y / z9_Q x ^ 2 * n74_l_G x k (y + 2 * I * z9_b x) :=
  ⟨fun y ↦ (n74_l_simplePoleAt_G hx hk y).1, n74_l_G_periodic hx k,
    fun _ hy ↦ n74_l_G_eq hx hk hy⟩

/-- **Lemma P91 (ii)** of v110: the poles of `G_k` are at most simple and lie in
`P_k = c_b + ω_k + Λ`, `ω₁ = i(b + 1/b)/2`, `ω₂ = ib/2`, `ω₃ = i/(2b)`.

Scope: as in (i). `P_k` is `n74_l_P x k = {i((m + a_k)b + (n + c_k)/b) : m, n ∈ ℤ}` with
`(a_k, c_k) = (0, 0), (0, ½), (½, 0)`, which is `c_b + ω_k + Λ` since `c_b = i(½b + ½/b)`;
"at most simple" is `meromorphicOrderAt ≥ −1` at every point, "lie in `P_k`" is analyticity
off `P_k`.
[formalises: v110 Lemma P91 (ii)] -/
theorem n74_l_lemmaP91_ii (hx : 0 < x.im) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    (∀ y : ℂ, -1 ≤ meromorphicOrderAt (n74_l_G x k) y) ∧
    ∀ y : ℂ, y ∉ n74_l_P x k → AnalyticAt ℂ (n74_l_G x k) y :=
  ⟨fun y ↦ (n74_l_simplePoleAt_G hx hk y).2, fun _ hy ↦ n74_l_analyticAt_G hx hk hy⟩

/-- **Lemma P91 (iii)** of v110: `G_k(c_b + i(mb + n/b)) = u_{−m}` for all `m, n ∈ ℤ`.

Scope: as in (i); `c_b + i(mb + n/b)` is `z9_pt x (m + ½) (n + ½)`. The lattice values
`u_j = Ĝ(−Qʲ)` of v85/v101 are `n74_l_u (z7_r x) j`; the second clause says that they are the
values `Ĝ(εQ^{j/2})` (`z = −Qʲ`) of the `Ĝ` of Theorem 86 of v85 for every `Θr` with the rule
`Θr(±1) = ∓Q^{1/4}/2` and the relation `Θr(ζ) − ζQ^{−3/4}Θr(ζQ^{−1/2}) = 1` at the lattice
points (`n74_l_Rule`), so they do not depend on a choice. Their expression as the double sums of
Lemma P80 of v102 (`MockTheta.N60.n60g_u`) is not formalised here.
[formalises: v110 Lemma P91 (iii)] -/
theorem n74_l_lemmaP91_iii (hx : 0 < x.im) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    (∀ m n : ℤ, n74_l_G x k (z9_pt x (m + 1 / 2) (n + 1 / 2)) = n74_l_u (z7_r x) (-m)) ∧
    ∀ Θr : ℂ → ℂ, n74_l_Rule (z7_r x) Θr → ∀ ε : ℂ, (ε = 1 ∨ ε = -1) → ∀ j : ℤ,
      n23_GhatOf (z7_r x) Θr (ε * z7_r x ^ (2 * j)) = n74_l_u (z7_r x) j :=
  ⟨n74_l_G_lattice hx hk, fun _ hΘ _ hε j ↦
    n74_l_u_unique (n74_l_r_ne x) (z9_norm_r_lt_one hx) hΘ hε j⟩

end MockTheta.N74
