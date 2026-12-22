module

public import MockTheta.K138
public import MockTheta.K137P110
import Mathlib.Tactic

/-!
# v139: Lemma P112, Theorems 133 and 134; Lemma P110 (C4) of v137

* `kf_J_single`: `J_{M,κ} = −Σ_{a,d≥0} Q^{E+2a+1−d}·[d; 2a+1]·[M+a+1; 2d]` (Pascal's rule and
  `a → a + 1`), `E = 2(a²−ad+d²) − κd`.
* `kf_J_sub`: `J_{M,κ} − J_{M+1,κ} = Q^{M+2−κ}·P^{(1,0)}_{M,κ}` (Pascal's rule and `d → d + 1`);
  this is Theorem 133 (a), (E) with `(M, κ) = (i + m, 2i)` and (O) with `(i + m, 2i + 1)`.
* Lemma P112, Theorems 133 (b), (c), 134 (a)–(c), and (C4).
-/

@[expose] public section

open Finset
open scoped LaurentSeries

namespace MockTheta.K4

variable {K : Type*} [Field K]

/-! ## Vanishing for `M < 0` -/

lemma kf_P_neg (Q : K) (ε δ κ : ℤ) {M : ℤ} (hM : M < 0) : kf_P Q ε δ M κ = 0 := by
  refine sum_eq_zero fun d _ ↦ sum_eq_zero fun a _ ↦ ?_
  by_contra h
  have := kf_Pt_ne_zero h
  omega

lemma kf_PL_neg (Q : K) (κ : ℤ) {M : ℤ} (hM : M < 0) : kf_PL Q M κ = 0 := by
  refine sum_eq_zero fun d _ ↦ sum_eq_zero fun a _ ↦ ?_
  by_contra h
  have := kf_PLt_ne_zero h
  omega

lemma kf_J_neg (Q : K) (κ : ℤ) {M : ℤ} (hM : M < 0) : kf_J Q M κ = 0 := by
  rw [kf_J, kf_P_neg Q 0 0 κ hM, kf_PL_neg Q κ hM, sub_zero]

/-! ## The single-sum form of `J` and Theorem 133 (a) -/

/-- The summand `Q^{E+2a+1−d}·[d; 2a+1]·[M+a+1; 2d]` of `−J_{M,κ}`. -/
def kf_Jt (Q : K) (M κ : ℤ) (d a : ℕ) : K :=
  Q ^ (kf_E 0 0 κ a d + 2 * a + 1 - d) * kf_gb Q d (2 * a + 1) * kf_gb Q (M + a + 1) (2 * d)

/-- `J_{M,κ} = −Σ_{a,d≥0} Q^{E+2a+1−d}·[d; 2a+1]·[M+a+1; 2d]` (v139 §2, with `a → a + 1` in
the last form of `J` in v137). -/
lemma kf_J_single (Q : K) (hQ : Q ≠ 0) (M κ : ℤ) {B : ℕ} (hB : M.toNat + 2 ≤ B) :
    kf_J Q M κ = -∑ d ∈ range B, ∑ a ∈ range B, kf_Jt Q M κ d a := by
  let W : ℕ → ℕ → K := fun d a ↦
    Q ^ (kf_E 0 0 κ a d + (d + 1 - 2 * a)) * kf_gb Q d (2 * a - 1) * kf_gb Q (M + a) (2 * d)
  have hW : ∀ d a, kf_Pt Q 0 0 M κ d a - kf_PLt Q M κ d a = -W d a := by
    intro d a
    simp only [kf_Pt, kf_PLt, W, add_zero]
    rw [kf_gb_pascal' Q (by omega), zpow_add₀ hQ]
    ring
  have hJt : ∀ d a, W d (a + 1) = kf_Jt Q M κ d a := by
    intro d a
    simp only [W, kf_Jt]
    rw [show 2 * ((a + 1 : ℕ) : ℤ) - 1 = 2 * a + 1 by push_cast; ring,
      show M + ((a + 1 : ℕ) : ℤ) = M + a + 1 by push_cast; ring]
    congr 3
    unfold kf_E
    push_cast
    ring
  rw [kf_J, kf_P_eq Q 0 0 M κ (by omega : M.toNat + 1 ≤ B),
    kf_PL_eq Q M κ (by omega : M.toNat + 1 ≤ B),
    ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib, hW, sum_neg_distrib]
  rw [← kf_shift_a W B (fun d ↦ ?_) (fun d ↦ ?_)]
  · simp_rw [hJt]
  · simp only [W]; apply kf_gb2_zero; omega
  · simp only [W]; apply kf_gb2_zero; omega

/-- `J_{M,κ} − J_{M+1,κ} = Q^{M+2−κ}·P^{(1,0)}_{M,κ}` for every integer `M`. -/
theorem kf_J_sub (Q : K) (hQ : Q ≠ 0) (M κ : ℤ) :
    kf_J Q M κ - kf_J Q (M + 1) κ = Q ^ (M + 2 - κ) * kf_P Q 1 0 M κ := by
  rcases lt_or_ge M (-1) with hM | hM
  · rw [kf_J_neg Q κ (by omega : M < 0), kf_J_neg Q κ (by omega : M + 1 < 0),
      kf_P_neg Q 1 0 κ (by omega : M < 0)]; ring
  set B := M.toNat + 4
  let Y : ℕ → ℕ → K := fun d a ↦
    Q ^ (kf_E 0 0 κ a d + 2 * a + 1 - d + (M + a + 2 - 2 * d)) * kf_gb Q d (2 * a + 1) *
      kf_gb Q (M + a + 1) (2 * d - 1)
  have hY : ∀ d a, kf_Jt Q (M + 1) κ d a - kf_Jt Q M κ d a = Y d a := by
    intro d a
    simp only [kf_Jt, Y]
    rw [show M + 1 + a + 1 = (M + a + 1) + 1 by ring, kf_gb_pascal' Q (by omega),
      zpow_add₀ hQ, show M + a + 1 + 1 - 2 * (d : ℤ) = M + a + 2 - 2 * d by ring]
    ring
  have hY1 : ∀ d a, Y (d + 1) a = Q ^ (M + 2 - κ) * kf_Pt Q 1 0 M κ d a := by
    intro d a
    simp only [Y, kf_Pt]
    rw [show 2 * ((d + 1 : ℕ) : ℤ) - 1 = 2 * d + 1 by push_cast; ring,
      show M + a + 1 + 0 = M + a + 1 by ring, show 2 * (d : ℤ) + 1 + 0 = 2 * d + 1 by ring,
      show (d : ℤ) + 1 = ((d + 1 : ℕ) : ℤ) by push_cast; ring, ← mul_assoc, ← mul_assoc,
      kf_zpow_mul Q hQ]
    congr 3
    unfold kf_E
    push_cast
    ring
  rw [kf_J_single Q hQ M κ (by omega : M.toNat + 2 ≤ B),
    kf_J_single Q hQ (M + 1) κ (by omega : (M + 1).toNat + 2 ≤ B),
    kf_P_eq Q 1 0 M κ (by omega : M.toNat + 1 ≤ B), mul_sum, neg_sub_neg, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib, hY, mul_sum, ← hY1]
  rw [kf_shift_d Y B (fun a ↦ ?_) (fun a ↦ ?_)]
  · simp only [Y]; apply kf_gb2_zero; push_cast; omega
  · simp only [Y]; apply kf_gb2_zero; omega

/-- **Theorem 133 (a)**, (E): `P^{(1,0)}_{i+m,2i} = Q^{i−m−2}·(J(i, m) − J(i, m+1))` for all
integers `i` and `m ≥ 0`. -/
theorem kf_thm133E (Q : K) (hQ : Q ≠ 0) (i : ℤ) (m : ℕ) :
    kf_P Q 1 0 (i + m) (2 * i) = Q ^ (i - m - 2) * (kf_Jm Q i m - kf_Jm Q i (m + 1)) := by
  rw [kf_Jm, kf_Jm, show i + ((m + 1 : ℕ) : ℤ) = i + m + 1 by push_cast; ring, kf_J_sub Q hQ,
    ← mul_assoc, kf_zpow_mul Q hQ, show i - m - 2 + (i + m + 2 - 2 * i) = 0 by ring, zpow_zero,
    one_mul]

/-- **Theorem 133 (a)**, (O): `P^{(1,0)}_{i+m,2i+1} = Q^{i−m−1}·(J°(i, m−1) − J°(i, m))` for all
integers `i` and `m ≥ 0`, with `J°(i, m−1) = J_{i+m,2i+1}` (also for `m = 0`). -/
theorem kf_thm133O (Q : K) (hQ : Q ≠ 0) (i : ℤ) (m : ℕ) :
    kf_P Q 1 0 (i + m) (2 * i + 1) =
      Q ^ (i - m - 1) * (kf_J Q (i + m) (2 * i + 1) - kf_Jo Q i m) := by
  rw [kf_Jo, kf_J_sub Q hQ, ← mul_assoc, kf_zpow_mul Q hQ,
    show i - m - 1 + (i + m + 2 - (2 * i + 1)) = 0 by ring, zpow_zero, one_mul]

/-! ## Lemma P112 -/

/-- `J°(i, −1) = J_{i,2i+1}`. -/
def kf_Jom (Q : K) (i : ℤ) : K := kf_J Q i (2 * i + 1)

/-- **Lemma P112** (the generating function), coefficientwise: the coefficient of `zᴺ` in
`Σ_{d<D} Q^d S_d/((Qw; Q)_{2d}(1 − z))` (`ℋ₋₁/(1 − z)` truncated at `D`) is `J°(N, −1)` once
`D > N`

Scope: Laurent series in `z` (`K⸨X⸩`, `w = z⁻¹`) over a field `K` with `Q ≠ 0`; `ℋ₋₁/(1 − z)` is
replaced by its truncation `kf_HD Q 0 1` over `d < D`, whose coefficient of `zᴺ` is the same for all
`D > N`; the infinite sum over `d` is not formed in Lean.

[formalises: v139 Lemma P112 (generating function, coefficientwise)] -/
theorem kf_P112_gen (Q : K) (hQ : Q ≠ 0) {D : ℕ} {N : ℤ} (hD : N.toNat + 1 ≤ D) :
    (kf_HD Q 0 1 D).coeff N = kf_Jom Q N :=
  kf_HD_coeff Q hQ (c := 0) (by simp) (by simp) (by simpa using hD)

/-- **Lemma P112** (the last claim): `J°(i, −1) = J°(i, 0) + Q·U_i` for `i ≥ 0`

Scope: over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`); the sums
`P^{(ε,δ)}_{M,κ}`, `K`, `J`, `K°`, `J°`, `U_i`, `V_i` are the finite double sums of v137, v138
(`kf_P`, `kf_K`, `kf_Jm`, `kf_Ko`, `kf_Jo`), `J°(i, −1) = J_{i,2i+1}` (`kf_Jom`); added hypothesis
`Q ≠ 1` (the proof divides by `Q(1 − Q)`, as the addendum's does).

[formalises: v139 Lemma P112 (J° identity)] -/
theorem kf_P112 (Q : K) (hQ : Q ≠ 0) (hQ1 : Q ≠ 1) {i : ℤ} (hi : 0 ≤ i) :
    kf_Jom Q i = kf_Jo Q i 0 + Q * kf_Ko Q i 0 := by
  set D := i.toNat + 4
  have h := congrArg (fun f : K⸨X⸩ ↦ f.coeff i) (kf_sysH Q hQ 0 1 D)
  simp only [HahnSeries.coeff_sub, HahnSeries.coeff_add, add_mul, one_mul, mul_sub,
    kf_q_mul_coeff, kf_qpow_mul_coeff] at h
  have e0 : (kf_HD Q 0 1 (D + 1)).coeff i = kf_Jom Q i := kf_P112_gen Q hQ (by omega)
  have e0' : (kf_HD Q 0 1 D).coeff i = kf_Jom Q i := kf_P112_gen Q hQ (by omega)
  have e1 : (kf_HD Q 1 3 (D + 1)).coeff i = kf_Jo Q i 0 := kf_Jo_HD Q hQ (m := 0) rfl (by omega)
  have e2 : (kf_HD Q 2 5 (D + 1)).coeff i = kf_Jo Q i 1 := kf_Jo_HD Q hQ (m := 1) rfl (by omega)
  have e3 : (kf_FD Q 1 2 D).coeff i = kf_Ko Q i 0 := kf_Ko_FD Q hQ (m := 0) rfl (by omega)
  rw [e0, e0', e1, e2, e3] at h
  have hA := kf_relAo Q hQ (i := i) (by omega) (by omega)
  have hB := kf_relBo Q hQ (i := i) (by omega) (by omega)
  have key : Q ^ 2 * (1 - Q) * (kf_Jom Q i - (kf_Jo Q i 0 + Q * kf_Ko Q i 0)) = 0 := by
    linear_combination Q * h + (1 + Q ^ 2) * hA - hB
  have h1 : (1 - Q) ≠ 0 := sub_ne_zero.2 (Ne.symm hQ1)
  have := (mul_eq_zero.1 key).resolve_left (mul_ne_zero (pow_ne_zero 2 hQ) h1)
  linear_combination this

/-- **Lemma P112** (the relation of the series), coefficientwise: for every `N`, the coefficient
of `zᴺ` of `(ℋ₋₁ − ℋ₀)/(1 − z) = (Q·ℱ₀ + Q(1 − w))/(1 − z)`

Scope: the coefficients of `zᴺ`, for every integer `N`, over a field `K` with `Q ≠ 0`: those of
`ℋ₋₁/(1 − z)`, `ℋ₀/(1 − z)`, `ℱ₀/(1 − z)` are `J°(N, −1)`, `J°(N, 0)`, `U_N` (generating functions
above and Lemma P111 (a)), and those of `Q(1 − w)/(1 − z)` are written out; added hypothesis `Q ≠
1`; the identity of the infinite sums is not formed in Lean.

[formalises: v139 Lemma P112 (series relation, coefficientwise)] -/
theorem kf_P112_series (Q : K) (hQ : Q ≠ 0) (hQ1 : Q ≠ 1) (N : ℤ) :
    kf_Jom Q N - kf_Jo Q N 0 =
      Q * kf_Ko Q N 0 + Q * ((if 0 ≤ N then 1 else 0) - (if 0 ≤ N + 1 then 1 else 0)) := by
  rcases le_or_gt 0 N with hN | hN
  · rw [kf_P112 Q hQ hQ1 hN]
    simp only [hN, show (0 : ℤ) ≤ N + 1 by omega, ↓reduceIte]
    ring
  rcases eq_or_ne N (-1) with rfl | hN'
  · have h1 : kf_Jom Q (-1) = 0 := kf_J_neg Q _ (by norm_num)
    have h2 : kf_Jo Q (-1) 0 = 0 := by
      simp [kf_Jo, kf_J, kf_P, kf_PL, kf_Pt, kf_PLt, kf_gb, kf_E]
    have h3 : kf_Ko Q (-1) 0 = 1 := by
      simp [kf_Ko, kf_P, kf_Pt, kf_gb, kf_E]
    rw [h1, h2, h3]; norm_num
  · have h1 : kf_Jom Q N = 0 := kf_J_neg Q _ (by omega)
    have h2 : kf_Jo Q N 0 = 0 := kf_J_neg Q _ (by push_cast; omega)
    have h3 : kf_Ko Q N 0 = 0 := kf_P_neg Q 0 0 _ (by push_cast; omega)
    rw [h1, h2, h3]
    simp only [show ¬(0 : ℤ) ≤ N by omega, show ¬(0 : ℤ) ≤ N + 1 by omega, ↓reduceIte]
    ring

/-- Lemma P112, the three statements as formalised: the generating function of `J°(·, −1)`, the
relation `ℋ₋₁ − ℋ₀ = Q·ℱ₀ + Q(1 − w)` coefficientwise, and `J°(i, −1) = J°(i, 0) + Q·U_i`
for `i ≥ 0`. -/
theorem kf_lemmaP112 (Q : K) (hQ : Q ≠ 0) (hQ1 : Q ≠ 1) :
    (∀ (D : ℕ) (N : ℤ), N.toNat + 1 ≤ D → (kf_HD Q 0 1 D).coeff N = kf_Jom Q N) ∧
    (∀ N : ℤ, kf_Jom Q N - kf_Jo Q N 0 =
      Q * kf_Ko Q N 0 + Q * ((if 0 ≤ N then 1 else 0) - (if 0 ≤ N + 1 then 1 else 0))) ∧
    (∀ i : ℤ, 0 ≤ i → kf_Jom Q i = kf_Jo Q i 0 + Q * kf_Ko Q i 0) :=
  ⟨fun _ _ hD ↦ kf_P112_gen Q hQ hD, kf_P112_series Q hQ hQ1, fun _ hi ↦ kf_P112 Q hQ hQ1 hi⟩

/-! ## Theorem 133 (b), (c) -/

/-- `g_m = Q^{−m−2}(c_m − c_{m+1})` (v142 §2, Step 5). -/
def kf_g (Q : K) (m : ℕ) : K := Q ^ (-(m : ℤ) - 2) * (kf_c Q m - kf_c Q (m + 1))
/-- `h_m = Q^{−m−2}(e_m − e_{m+1})`. -/
def kf_h (Q : K) (m : ℕ) : K := Q ^ (-(m : ℤ) - 2) * (kf_ee Q m - kf_ee Q (m + 1))
/-- `g°₀ = 1`, `g°_m = Q^{−m−2}(c°_{m−1} − c°_m)` for `m ≥ 1`. -/
def kf_go (Q : K) : ℕ → K
  | 0 => 1
  | m + 1 => Q ^ (-((m + 1 : ℕ) : ℤ) - 2) * (kf_co Q m - kf_co Q (m + 1))
/-- `h°₀ = 0`, `h°_m = Q^{−m−2}(e°_{m−1} − e°_m)` for `m ≥ 1`. -/
def kf_ho (Q : K) : ℕ → K
  | 0 => 0
  | m + 1 => Q ^ (-((m + 1 : ℕ) : ℤ) - 2) * (kf_eo Q m - kf_eo Q (m + 1))

/-- **Theorem 133 (b)**, even `κ`: `P^{(1,0)}_{i+m,2i} = Qⁱ·(g_m·K(i, 0) + h_m·J(i, 0))`. -/
theorem kf_thm133b_even (Q : K) (hQ : Q ≠ 0) {i : ℤ} (hi : 0 ≤ i) (m : ℕ) :
    kf_P Q 1 0 (i + m) (2 * i) = Q ^ i * (kf_g Q m * kf_K Q i 0 + kf_h Q m * kf_Jm Q i 0) := by
  rw [kf_thm133E Q hQ, (kf_thm131b Q hQ hi m).2, (kf_thm131b Q hQ hi (m + 1)).2,
    show i - m - 2 = i + (-(m : ℤ) - 2) by ring, zpow_add₀ hQ, kf_g, kf_h]
  ring

/-- **Theorem 133 (b)**, odd `κ`: `P^{(1,0)}_{i+m,2i+1} = Qⁱ·(g°_m·U_i + h°_m·V_i)`. -/
theorem kf_thm133b_odd (Q : K) (hQ : Q ≠ 0) (hQ1 : Q ≠ 1) {i : ℤ} (hi : 0 ≤ i) (m : ℕ) :
    kf_P Q 1 0 (i + m) (2 * i + 1) =
      Q ^ i * (kf_go Q m * kf_Ko Q i 0 + kf_ho Q m * kf_Ko Q i 1) := by
  rw [kf_thm133O Q hQ]
  rcases m with _ | m
  · rw [show i + ((0 : ℕ) : ℤ) = i by simp, ← kf_Jom, kf_P112 Q hQ hQ1 hi,
      show i - ((0 : ℕ) : ℤ) - 1 = i + (-1) by simp; ring, zpow_add₀ hQ, zpow_neg_one]
    simp only [kf_go, kf_ho]
    field_simp
    ring
  · have h1 := (kf_thm132b Q hQ hi m).2
    have h2 := (kf_thm132b Q hQ hi (m + 1)).2
    rw [show kf_J Q (i + ((m + 1 : ℕ) : ℤ)) (2 * i + 1) = kf_Jo Q i m by
      rw [kf_Jo]; push_cast; ring_nf]
    rw [show i - ((m + 1 : ℕ) : ℤ) - 1 = i + (-((m + 1 : ℕ) : ℤ) - 2) + 1 by ring,
      zpow_add₀ hQ, zpow_add₀ hQ, zpow_one]
    simp only [kf_go, kf_ho]
    linear_combination (Q ^ i * Q ^ (-((m + 1 : ℕ) : ℤ) - 2)) * (h1 - h2)

/-- **Theorem 133 (b)**, (O₀): `P^{(1,0)}_{i,2i+1} = Qⁱ·U_i`. -/
theorem kf_thm133O0 (Q : K) (hQ : Q ≠ 0) (hQ1 : Q ≠ 1) {i : ℤ} (hi : 0 ≤ i) :
    kf_P Q 1 0 i (2 * i + 1) = Q ^ i * kf_Ko Q i 0 := by
  have h := kf_thm133b_odd Q hQ hQ1 hi 0
  simp only [Nat.cast_zero, add_zero, kf_go, kf_ho] at h
  rw [h]; ring

/-- **Theorem 133 (c)**: the minors at `i, m ∈ {0, 1}` of `P^{(1,0)}_{i+m,2i}` and
`P^{(1,0)}_{i+m,2i+1}` are `Q²` and `1`

Scope: over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`); the sums
`P^{(ε,δ)}_{M,κ}`, `K`, `J`, `K°`, `J°`, `U_i`, `V_i` are the finite double sums of v137, v138
(`kf_P`, `kf_K`, `kf_Jm`, `kf_Ko`, `kf_Jo`); "rank exactly 2" is (b) together with these nonzero
minors (no `Matrix.rank`).

[formalises: v139 Theorem 133 (c)] -/
theorem kf_thm133c (Q : K) :
    kf_P Q 1 0 0 0 * kf_P Q 1 0 2 2 - kf_P Q 1 0 1 0 * kf_P Q 1 0 1 2 = Q ^ 2 ∧
    kf_P Q 1 0 0 1 * kf_P Q 1 0 2 3 - kf_P Q 1 0 1 1 * kf_P Q 1 0 1 3 = 1 := by
  constructor
  · simp [kf_P, kf_Pt, kf_E, kf_gb, sum_range_succ, qChoose_succ_succ]
    field_simp
    ring
  · simp [kf_P, kf_Pt, kf_E, kf_gb, sum_range_succ, qChoose_succ_succ]
    field_simp
    ring

/-! ## Theorem 134 -/

/-- **Theorem 134 (a)**, (★): for all `κ` and `M ≥ 0`,
`P^{(1,1)}_{M−2,κ} = Q^{κ−1}·[Q^{−M}·(P^{(1,0)}_{M,κ} − P^{(1,0)}_{M−1,κ}) − P^{(0,0)}_{M,κ}]`

Scope: over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`); the sums
`P^{(ε,δ)}_{M,κ}`, `K`, `J`, `K°`, `J°`, `U_i`, `V_i` are the finite double sums of v137, v138
(`kf_P`, `kf_K`, `kf_Jm`, `kf_Ko`, `kf_Jo`); nothing is left out.

[formalises: v139 Theorem 134 (a)] -/
theorem kf_thm134a (Q : K) (hQ : Q ≠ 0) (κ : ℤ) {M : ℤ} (hM : 0 ≤ M) :
    kf_P Q 1 1 (M - 2) κ = Q ^ (κ - 1) * (Q ^ (-M) * (kf_P Q 1 0 M κ - kf_P Q 1 0 (M - 1) κ) -
      kf_P Q 0 0 M κ) := by
  have h1 := kf_C1 Q hQ 1 0 κ (M := M - 1) (by omega)
  have h2 := kf_C2 Q hQ (-1) M κ
  rw [show M - 1 + 1 = M by ring, show (0 : ℤ) - 1 = -1 by norm_num] at h1
  rw [show (-1 : ℤ) + 1 = 0 by norm_num, show (-1 : ℤ) + 2 = 1 by norm_num,
    show 3 + 2 * (-1 : ℤ) - κ = 1 - κ by ring] at h2
  have e1 : Q ^ (-M) * Q ^ M = 1 := by rw [kf_zpow_mul Q hQ, neg_add_cancel, zpow_zero]
  have e2 : Q ^ (κ - 1) * Q ^ (1 - κ) = 1 := by
    rw [kf_zpow_mul Q hQ, show κ - 1 + (1 - κ) = 0 by ring, zpow_zero]
  linear_combination (-(Q ^ (κ - 1) * Q ^ (-M))) * h1 + (-Q ^ (κ - 1)) * h2 +
    (-(Q ^ (κ - 1)) * kf_P Q 1 (-1) M κ) * e1 + (-kf_P Q 1 1 (M - 2) κ) * e2

/-- `G_n = Q^{−n−3}(g_{n+2} − g_{n+1}) − Q⁻¹a_{n+2}`, indexed by `n' = n + 1 ≥ 0`. -/
def kf_G (Q : K) (n' : ℕ) : K :=
  Q ^ (-(n' : ℤ) - 2) * (kf_g Q (n' + 1) - kf_g Q n') - Q⁻¹ * kf_a Q (n' + 1)
/-- `H_n = Q^{−n−3}(h_{n+2} − h_{n+1}) − Q⁻¹b_{n+2}`, indexed by `n' = n + 1 ≥ 0`. -/
def kf_H (Q : K) (n' : ℕ) : K :=
  Q ^ (-(n' : ℤ) - 2) * (kf_h Q (n' + 1) - kf_h Q n') - Q⁻¹ * kf_b Q (n' + 1)
/-- `G°_n = Q^{−n−2}(g°_{n+2} − g°_{n+1}) − A_{n+1}`, indexed by `n' = n + 1 ≥ 0`. -/
def kf_Go (Q : K) (n' : ℕ) : K :=
  Q ^ (-(n' : ℤ) - 1) * (kf_go Q (n' + 1) - kf_go Q n') - kf_A Q n'
/-- `H°_n = Q^{−n−2}(h°_{n+2} − h°_{n+1}) − B_{n+1}`, indexed by `n' = n + 1 ≥ 0`. -/
def kf_Ho (Q : K) (n' : ℕ) : K :=
  Q ^ (-(n' : ℤ) - 1) * (kf_ho Q (n' + 1) - kf_ho Q n') - kf_B Q n'

lemma kf_zpow_split (Q : K) (hQ : Q ≠ 0) (i : ℤ) (n : ℕ) :
    Q ^ (-(i + ((n + 1 : ℕ) : ℤ))) = (Q ^ i)⁻¹ * (Q ^ (n + 1))⁻¹ := by
  rw [neg_add, zpow_add₀ hQ, zpow_neg, zpow_neg, zpow_natCast]

/-- **Theorem 134 (b)**, even `κ`: for `i ≥ 0` and `n ≥ −1` (`n' = n + 1`),
`P^{(1,1)}_{i+n,2i} = Q^{2i}·(G_n·K(i, 0) + H_n·J(i, 0))`. -/
theorem kf_thm134b_even (Q : K) (hQ : Q ≠ 0) {i : ℤ} (hi : 0 ≤ i) (n' : ℕ) :
    kf_P Q 1 1 (i + n' - 1) (2 * i) =
      Q ^ (2 * i) * (kf_G Q n' * kf_K Q i 0 + kf_H Q n' * kf_Jm Q i 0) := by
  have h := kf_thm134a Q hQ (2 * i) (M := i + ((n' + 1 : ℕ) : ℤ)) (by omega)
  rw [show i + ((n' + 1 : ℕ) : ℤ) - 2 = i + n' - 1 by push_cast; ring,
    show i + ((n' + 1 : ℕ) : ℤ) - 1 = i + (n' : ℕ) by push_cast; ring,
    kf_thm133b_even Q hQ hi, kf_thm133b_even Q hQ hi,
    show kf_P Q 0 0 (i + ((n' + 1 : ℕ) : ℤ)) (2 * i) = kf_K Q i (n' + 1) from rfl,
    (kf_thm131b Q hQ hi (n' + 1)).1, kf_zpow_split Q hQ] at h
  rw [h, kf_G, kf_H, show (2 : ℤ) * i - 1 = i + i + (-1) by ring, show (2 : ℤ) * i = i + i by ring,
    zpow_add₀ hQ, zpow_add₀ hQ, zpow_neg_one, show -(n' : ℤ) - 2 = -((n' + 1 : ℕ) : ℤ) - 1 by
      push_cast; ring, sub_eq_add_neg _ (1 : ℤ), zpow_add₀ hQ, zpow_neg, zpow_natCast,
    zpow_neg_one]
  have hi' : Q ^ i ≠ 0 := zpow_ne_zero i hQ
  field_simp
  ring

/-- **Theorem 134 (b)**, odd `κ`: for `i ≥ 0` and `n ≥ −1` (`n' = n + 1`),
`P^{(1,1)}_{i+n,2i+1} = Q^{2i}·(G°_n·U_i + H°_n·V_i)`. -/
theorem kf_thm134b_odd (Q : K) (hQ : Q ≠ 0) (hQ1 : Q ≠ 1) {i : ℤ} (hi : 0 ≤ i) (n' : ℕ) :
    kf_P Q 1 1 (i + n' - 1) (2 * i + 1) =
      Q ^ (2 * i) * (kf_Go Q n' * kf_Ko Q i 0 + kf_Ho Q n' * kf_Ko Q i 1) := by
  have h := kf_thm134a Q hQ (2 * i + 1) (M := i + ((n' + 1 : ℕ) : ℤ)) (by omega)
  rw [show i + ((n' + 1 : ℕ) : ℤ) - 2 = i + n' - 1 by push_cast; ring,
    show i + ((n' + 1 : ℕ) : ℤ) - 1 = i + (n' : ℕ) by push_cast; ring,
    kf_thm133b_odd Q hQ hQ1 hi, kf_thm133b_odd Q hQ hQ1 hi,
    show kf_P Q 0 0 (i + ((n' + 1 : ℕ) : ℤ)) (2 * i + 1) = kf_Ko Q i n' by
      rw [kf_Ko]; push_cast; ring_nf,
    (kf_thm132b Q hQ hi n').1, kf_zpow_split Q hQ] at h
  rw [h, kf_Go, kf_Ho, show (2 : ℤ) * i + 1 - 1 = i + i by ring, show (2 : ℤ) * i = i + i by ring,
    zpow_add₀ hQ, show -(n' : ℤ) - 1 = -((n' + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
    zpow_natCast]
  have hi' : Q ^ i ≠ 0 := zpow_ne_zero i hQ
  field_simp
  ring

/-- **Theorem 134 (c)**: the minors at `i, n ∈ {0, 1}` of `P^{(1,1)}_{i+n,2i}` and
`P^{(1,1)}_{i+n,2i+1}` are `Q⁴ − Q² − Q` and `−Q`

Scope: over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`); the sums
`P^{(ε,δ)}_{M,κ}`, `K`, `J`, `K°`, `J°`, `U_i`, `V_i` are the finite double sums of v137, v138
(`kf_P`, `kf_K`, `kf_Jm`, `kf_Ko`, `kf_Jo`); "rank exactly 2" is (b) together with these minors,
nonzero as Laurent polynomials (the statement here is the value of the minors).

[formalises: v139 Theorem 134 (c)] -/
theorem kf_thm134c (Q : K) :
    kf_P Q 1 1 0 0 * kf_P Q 1 1 2 2 - kf_P Q 1 1 1 0 * kf_P Q 1 1 1 2 = Q ^ 4 - Q ^ 2 - Q ∧
    kf_P Q 1 1 0 1 * kf_P Q 1 1 2 3 - kf_P Q 1 1 1 1 * kf_P Q 1 1 1 3 = -Q := by
  constructor
  · simp [kf_P, kf_Pt, kf_E, kf_gb, sum_range_succ, qChoose_succ_succ]
    ring
  · simp [kf_P, kf_Pt, kf_E, kf_gb, sum_range_succ, qChoose_succ_succ]
    ring

/-! ## Lemma P110 (C4) -/

/-- **Lemma P110 (C4)**: for `i ≥ 0`, `v_i = K(i, 1) − K(i, 0) = Q^{i+1}·P^{(0,−1)}_{i+1,2i}
= Q^{2−2i}·P^{(1,1)}_{i−1,2i}`

Scope: over a field `K` with `Q ≠ 0`; `P^{(ε,δ)}_{M,κ}` is the finite double sum `kf_P`, `v_i = K(i,
1) − K(i, 0)` (v137 §0); nothing is left out.

[formalises: v137 Lemma P110 (C4)] -/
theorem kf_C4 (Q : K) (hQ : Q ≠ 0) {i : ℤ} (hi : 0 ≤ i) :
    kf_K Q i 1 - kf_K Q i 0 = Q ^ (i + 1) * kf_P Q 0 (-1) (i + 1) (2 * i) ∧
      kf_K Q i 1 - kf_K Q i 0 = Q ^ (2 - 2 * i) * kf_P Q 1 1 (i - 1) (2 * i) := by
  constructor
  · have h := kf_C1 Q hQ 0 0 (2 * i) (M := i) (by omega)
    rw [show (0 : ℤ) - 1 = -1 by norm_num] at h
    rw [kf_K, kf_K, Nat.cast_one, Nat.cast_zero, add_zero, h]
    ring
  · have h := kf_thm134a Q hQ (2 * i) (M := i + 1) (by omega)
    rw [show i + 1 - 2 = i - 1 by ring, show i + 1 - 1 = i + ((0 : ℕ) : ℤ) by simp,
      show kf_P Q 0 0 (i + 1) (2 * i) = kf_K Q i 1 by rw [kf_K]; push_cast; ring_nf] at h
    have hE1 := kf_thm133E Q hQ i 1
    have hE0 := kf_thm133E Q hQ i 0
    have hb := kf_relb Q hQ 0 i
    have hA := kf_relA Q hQ (i := i) (by omega)
    rw [show i + ((1 : ℕ) : ℤ) = i + 1 by simp] at hE1
    rw [h, hE1, hE0, hb]
    simp only [Nat.cast_one, Nat.cast_zero, mul_zero, zero_add]
    rw [show (2 : ℤ) - 2 * i = -(i + i) + 2 by ring, show (2 : ℤ) * i - 1 = i + i + (-1) by ring,
      show -(i + 1) = -i + (-1) by ring, show i - 1 - 2 = i + (-3) by ring,
      show i - 0 - 2 = i + (-2) by ring]
    simp only [zpow_add₀ hQ, zpow_neg]
    have hi' : Q ^ i ≠ 0 := zpow_ne_zero i hQ
    field_simp
    linear_combination Q ^ 3 * hA

/-- **Lemma P110** (whole): (C1)–(C4).

Scope: over a field `K` with `Q ≠ 0`, for all integers `ε, δ, M, κ` as stated; `P^{(ε,δ)}_{M,κ}` is
the finite double sum `kf_P`, `v_i = K(i, 1) − K(i, 0)`; nothing is left out.

[formalises: v137 Lemma P110] -/
theorem kf_lemmaP110 (Q : K) (hQ : Q ≠ 0) :
    (∀ ε δ κ M : ℤ, -ε - δ ≤ M →
      kf_P Q ε δ (M + 1) κ = kf_P Q ε δ M κ + Q ^ (M + 1) * kf_P Q ε (δ - 1) (M + 1) κ) ∧
    (∀ δ M κ : ℤ, kf_P Q 1 δ M κ =
      kf_P Q 0 (δ + 1) M κ + Q ^ (3 + 2 * δ - κ) * kf_P Q 1 (δ + 2) (M - 2) κ) ∧
    (∀ δ M κ : ℤ, kf_P Q 0 δ M κ = Q ^ (6 + 3 * δ - 2 * κ) * kf_P Q 1 (δ + 3) (M - 3) κ +
      Q ^ (2 + 2 * δ - κ) * kf_P Q 0 (δ + 2) (M - 2) κ + kf_gb Q (M + δ) δ) ∧
    (∀ i : ℤ, 0 ≤ i →
      kf_K Q i 1 - kf_K Q i 0 = Q ^ (i + 1) * kf_P Q 0 (-1) (i + 1) (2 * i) ∧
      kf_K Q i 1 - kf_K Q i 0 = Q ^ (2 - 2 * i) * kf_P Q 1 1 (i - 1) (2 * i)) :=
  ⟨fun ε δ κ _ hM ↦ kf_C1 Q hQ ε δ κ hM, kf_C2 Q hQ, kf_C3 Q hQ, fun _ hi ↦ kf_C4 Q hQ hi⟩

/-- **Theorem 133 (a)**: (E) and (O) for all integers `i` and all `m ≥ 0`.

Scope: over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`); the sums
`P^{(ε,δ)}_{M,κ}`, `K`, `J`, `K°`, `J°`, `U_i`, `V_i` are the finite double sums of v137, v138
(`kf_P`, `kf_K`, `kf_Jm`, `kf_Ko`, `kf_Jo`); `J°(i, m−1)` is `J_{i+m,2i+1}`, also for `m = 0`;
nothing is left out.

[formalises: v139 Theorem 133 (a)] -/
theorem kf_thm133a (Q : K) (hQ : Q ≠ 0) :
    (∀ (i : ℤ) (m : ℕ),
      kf_P Q 1 0 (i + m) (2 * i) = Q ^ (i - m - 2) * (kf_Jm Q i m - kf_Jm Q i (m + 1))) ∧
    (∀ (i : ℤ) (m : ℕ), kf_P Q 1 0 (i + m) (2 * i + 1) =
      Q ^ (i - m - 1) * (kf_J Q (i + m) (2 * i + 1) - kf_Jo Q i m)) :=
  ⟨kf_thm133E Q hQ, kf_thm133O Q hQ⟩

/-- **Theorem 133 (b)**: for all `i, m ≥ 0`, `P^{(1,0)}_{i+m,2i} = Qⁱ(g_m K(i, 0) + h_m J(i, 0))`,
`P^{(1,0)}_{i+m,2i+1} = Qⁱ(g°_m U_i + h°_m V_i)`, and (O₀) `P^{(1,0)}_{i,2i+1} = Qⁱ·U_i`.

Scope: over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`); the sums
`P^{(ε,δ)}_{M,κ}`, `K`, `J`, `K°`, `J°`, `U_i`, `V_i` are the finite double sums of v137, v138
(`kf_P`, `kf_K`, `kf_Jm`, `kf_Ko`, `kf_Jo`); `g, h, g°, h°` are `kf_g`, `kf_h`, `kf_go`, `kf_ho`
(v139 §2, v142 §2 Step 5); added hypothesis `Q ≠ 1` (through Lemma P112) for the odd case and (O₀).

[formalises: v139 Theorem 133 (b)] -/
theorem kf_thm133b (Q : K) (hQ : Q ≠ 0) (hQ1 : Q ≠ 1) :
    (∀ (i : ℤ) (m : ℕ), 0 ≤ i →
      kf_P Q 1 0 (i + m) (2 * i) = Q ^ i * (kf_g Q m * kf_K Q i 0 + kf_h Q m * kf_Jm Q i 0)) ∧
    (∀ (i : ℤ) (m : ℕ), 0 ≤ i → kf_P Q 1 0 (i + m) (2 * i + 1) =
      Q ^ i * (kf_go Q m * kf_Ko Q i 0 + kf_ho Q m * kf_Ko Q i 1)) ∧
    (∀ i : ℤ, 0 ≤ i → kf_P Q 1 0 i (2 * i + 1) = Q ^ i * kf_Ko Q i 0) :=
  ⟨fun _ m hi ↦ kf_thm133b_even Q hQ hi m, fun _ m hi ↦ kf_thm133b_odd Q hQ hQ1 hi m,
    fun _ hi ↦ kf_thm133O0 Q hQ hQ1 hi⟩

/-- **Theorem 133** (whole): parts (a)–(c).

Scope: over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`); the sums
`P^{(ε,δ)}_{M,κ}`, `K`, `J`, `K°`, `J°`, `U_i`, `V_i` are the finite double sums of v137, v138
(`kf_P`, `kf_K`, `kf_Jm`, `kf_Ko`, `kf_Jo`); added hypothesis `Q ≠ 1` (through Lemma P112); "rank
exactly 2" is (b) with the nonzero minors of (c).

[formalises: v139 Theorem 133] -/
theorem kf_theorem133 (Q : K) (hQ : Q ≠ 0) (hQ1 : Q ≠ 1) :
    ((∀ (i : ℤ) (m : ℕ),
      kf_P Q 1 0 (i + m) (2 * i) = Q ^ (i - m - 2) * (kf_Jm Q i m - kf_Jm Q i (m + 1))) ∧
    (∀ (i : ℤ) (m : ℕ), kf_P Q 1 0 (i + m) (2 * i + 1) =
      Q ^ (i - m - 1) * (kf_J Q (i + m) (2 * i + 1) - kf_Jo Q i m))) ∧
    ((∀ (i : ℤ) (m : ℕ), 0 ≤ i →
      kf_P Q 1 0 (i + m) (2 * i) = Q ^ i * (kf_g Q m * kf_K Q i 0 + kf_h Q m * kf_Jm Q i 0)) ∧
    (∀ (i : ℤ) (m : ℕ), 0 ≤ i → kf_P Q 1 0 (i + m) (2 * i + 1) =
      Q ^ i * (kf_go Q m * kf_Ko Q i 0 + kf_ho Q m * kf_Ko Q i 1)) ∧
    (∀ i : ℤ, 0 ≤ i → kf_P Q 1 0 i (2 * i + 1) = Q ^ i * kf_Ko Q i 0)) ∧
    (kf_P Q 1 0 0 0 * kf_P Q 1 0 2 2 - kf_P Q 1 0 1 0 * kf_P Q 1 0 1 2 = Q ^ 2 ∧
    kf_P Q 1 0 0 1 * kf_P Q 1 0 2 3 - kf_P Q 1 0 1 1 * kf_P Q 1 0 1 3 = 1) :=
  ⟨kf_thm133a Q hQ, kf_thm133b Q hQ hQ1, kf_thm133c Q⟩

/-- **Theorem 134 (b)**: for all `i ≥ 0` and `n ≥ −1` (`n' = n + 1 ≥ 0`),
`P^{(1,1)}_{i+n,2i} = Q^{2i}(G_n K(i, 0) + H_n J(i, 0))` and
`P^{(1,1)}_{i+n,2i+1} = Q^{2i}(G°_n U_i + H°_n V_i)`.

Scope: over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`); the sums
`P^{(ε,δ)}_{M,κ}`, `K`, `J`, `K°`, `J°`, `U_i`, `V_i` are the finite double sums of v137, v138
(`kf_P`, `kf_K`, `kf_Jm`, `kf_Ko`, `kf_Jo`); `G_n, H_n, G°_n, H°_n` are `kf_G`, `kf_H`, `kf_Go`,
`kf_Ho` at `n' = n + 1`; added hypothesis `Q ≠ 1` (through Theorem 133 (b)) for odd `κ`.

[formalises: v139 Theorem 134 (b)] -/
theorem kf_thm134b (Q : K) (hQ : Q ≠ 0) (hQ1 : Q ≠ 1) :
    (∀ (i : ℤ) (n' : ℕ), 0 ≤ i → kf_P Q 1 1 (i + n' - 1) (2 * i) =
      Q ^ (2 * i) * (kf_G Q n' * kf_K Q i 0 + kf_H Q n' * kf_Jm Q i 0)) ∧
    (∀ (i : ℤ) (n' : ℕ), 0 ≤ i → kf_P Q 1 1 (i + n' - 1) (2 * i + 1) =
      Q ^ (2 * i) * (kf_Go Q n' * kf_Ko Q i 0 + kf_Ho Q n' * kf_Ko Q i 1)) :=
  ⟨fun _ n' hi ↦ kf_thm134b_even Q hQ hi n', fun _ n' hi ↦ kf_thm134b_odd Q hQ hQ1 hi n'⟩

/-- **Theorem 134** (whole): parts (a)–(c).

Scope: over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`); the sums
`P^{(ε,δ)}_{M,κ}`, `K`, `J`, `K°`, `J°`, `U_i`, `V_i` are the finite double sums of v137, v138
(`kf_P`, `kf_K`, `kf_Jm`, `kf_Ko`, `kf_Jo`); added hypothesis `Q ≠ 1` (through Theorem 133 (b));
"rank exactly 2" is (b) with the minors of (c).

[formalises: v139 Theorem 134] -/
theorem kf_theorem134 (Q : K) (hQ : Q ≠ 0) (hQ1 : Q ≠ 1) :
    (∀ κ M : ℤ, 0 ≤ M → kf_P Q 1 1 (M - 2) κ = Q ^ (κ - 1) *
      (Q ^ (-M) * (kf_P Q 1 0 M κ - kf_P Q 1 0 (M - 1) κ) - kf_P Q 0 0 M κ)) ∧
    ((∀ (i : ℤ) (n' : ℕ), 0 ≤ i → kf_P Q 1 1 (i + n' - 1) (2 * i) =
      Q ^ (2 * i) * (kf_G Q n' * kf_K Q i 0 + kf_H Q n' * kf_Jm Q i 0)) ∧
    (∀ (i : ℤ) (n' : ℕ), 0 ≤ i → kf_P Q 1 1 (i + n' - 1) (2 * i + 1) =
      Q ^ (2 * i) * (kf_Go Q n' * kf_Ko Q i 0 + kf_Ho Q n' * kf_Ko Q i 1))) ∧
    (kf_P Q 1 1 0 0 * kf_P Q 1 1 2 2 - kf_P Q 1 1 1 0 * kf_P Q 1 1 1 2 = Q ^ 4 - Q ^ 2 - Q ∧
    kf_P Q 1 1 0 1 * kf_P Q 1 1 2 3 - kf_P Q 1 1 1 1 * kf_P Q 1 1 1 3 = -Q) :=
  ⟨fun κ _ hM ↦ kf_thm134a Q hQ κ hM, kf_thm134b Q hQ hQ1, kf_thm134c Q⟩

end MockTheta.K4
