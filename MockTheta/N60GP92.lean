module

public import MockTheta.N22P93
public import MockTheta.N55EP92
import Mathlib.Tactic

/-!
# v111 Lemma P92 (iii), (iv): the rule term `ℛ(u)` of Theorem 121 at the special points

Notation of v110, v111 (`MockTheta.Z7`, `MockTheta.N22`): `Im x > 0`, `b = x^{1/2}`,
`r = Q^{1/4} = e^{πix/2}` (`z7_r`), `s = Q̃^{1/4} = e^{−πi/(2x)}` (`crt`),
`Y = i·Q^{1/4}e^{−2πub}` (`z7_Y`), `Ỹ = −i·Q̃^{1/4}e^{−2πu/b}` (`z7_Yt`), the special points
`u_{j,N} = i(1 − 4N)/(4b) + i(2j + 1)b/4` (`n22_u`), `ω(Y; q) = Σ_s q^{s²/4}Yˢ/(q; q)_s`
(`cωq`) with even and odd parts `cE`, `cO`, `ω̃ = ω(·; Q̃)`.

The rule `Λ[x^κ] = u_{−κ}` applied to the even and odd parts of `ω(Yx)` gives
`𝔈(Y) = Σ_{m even} Q^{m²/4}Y^m u_{−m}/(Q)_m` and `𝔒(Y)` (the same over odd `m`)
(`n60g_fE`, `n60g_fO`), and the rule term of Theorem 121 of v110 is
`ℛ(u) = pref(u)·[𝔈Ẽ + 𝔈Õ + 𝔒Ẽ − 𝔒Õ]` (`n60g_R`), with
`pref(u) = −ib·e^{−πic_b²/2+2πiuc_b}(Q)∞/(Q̃)∞` (`n60g_pref`) and `Ẽ, Õ` the even and odd
parts of `ω̃` at `Ỹ`. The lattice values `u_j` are an arbitrary sequence `lv : ℤ → ℂ` here
(Theorem 121 itself is not formalised); only the identifications with `𝔲_±, 𝔴_±, 𝔳_±` of
v104, v105 use a bound `|u_{−m}| ≤ C·Rᵐ` (in the text `|u_{−m}| ≤ C·3ᵐ`, Theorem 121's proof).

* `n60g_Y_special`, `n60g_Yt_special`: `Y = Q^{−j/2}`, `Ỹ = (−1)^{j+1}Q̃^{1/2−N}` at `u_{j,N}`;
* `n60g_R_div_pref`: `ℛ(u)/pref(u) = 𝔈·ω̃(Ỹ) + 𝔒·ω̃(−Ỹ)`;
* `n60g_det`: Lemma P92 (ii) over `ℂ` (from the Wronskian `V118C.cω_wronskian`);
* `n60g_solve`: the two formulas of (iv);
* `n60g_ident`: the six identifications;
* `n60_lemmaP92_iii_iv`, `n60_lemmaP92`: the tagged statements.
-/

@[expose] public section

open Complex Filter Topology Finset QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N60

open MockTheta.V118C MockTheta.Z7 MockTheta.Z9 MockTheta.N22

/-! ### Definitions -/

/-- The term `Q^{m²/4}Y^m u_{−m}/(Q)_m` (`Q = r⁴`). -/
def n60g_lt (r Y : ℂ) (lv : ℤ → ℂ) (m : ℕ) : ℂ :=
  r ^ (m ^ 2) * Y ^ m * lv (-(m : ℤ)) / qPochhammer (r ^ 4) (r ^ 4) m

/-- `𝔈(Y) = Λ[E(Yx)] = Σ_{m even} Q^{m²/4}Y^m u_{−m}/(Q)_m`. -/
def n60g_fE (r : ℂ) (lv : ℤ → ℂ) (Y : ℂ) : ℂ := ∑' i : ℕ, n60g_lt r Y lv (2 * i)

/-- `𝔒(Y) = Λ[O(Yx)] = Σ_{m odd} Q^{m²/4}Y^m u_{−m}/(Q)_m`. -/
def n60g_fO (r : ℂ) (lv : ℤ → ℂ) (Y : ℂ) : ℂ := ∑' i : ℕ, n60g_lt r Y lv (2 * i + 1)

/-- `pref(u) = −ib·e^{−πic_b²/2+2πiuc_b}·(Q)∞/(Q̃)∞`. -/
def n60g_pref (x u : ℂ) : ℂ :=
  -I * Complex.sqrt x * cexp (-(π * I * z7_cb x ^ 2 / 2) + 2 * π * I * u * z7_cb x) *
    (z7_Pq x / z7_Pq (-1 / x))

/-- The rule term of Theorem 121 of v110, `ℛ(u) = pref(u)·[𝔈Ẽ + 𝔈Õ + 𝔒Ẽ − 𝔒Õ]`, for the
lattice values `lv j = u_j`. -/
def n60g_R (x u : ℂ) (lv : ℤ → ℂ) : ℂ :=
  n60g_pref x u *
    (n60g_fE (z7_r x) lv (z7_Y x u) * cE (crt x) (z7_Yt x u) +
      n60g_fE (z7_r x) lv (z7_Y x u) * cO (crt x) (z7_Yt x u) +
      n60g_fO (z7_r x) lv (z7_Y x u) * cE (crt x) (z7_Yt x u) -
      n60g_fO (z7_r x) lv (z7_Y x u) * cO (crt x) (z7_Yt x u))

/-! ### The sums of `k = 2` (v104, v105) -/

/-- `𝔲₊ = Σ_{i≥0} Q^{i²−i}u_{−2i}/(Q)_{2i}`. -/
def n60g_up (r : ℂ) (lv : ℤ → ℂ) : ℂ :=
  ∑' i : ℕ, r ^ (4 * ((i : ℤ) ^ 2 - i)) * lv (-((2 * i : ℕ) : ℤ)) /
    qPochhammer (r ^ 4) (r ^ 4) (2 * i)

/-- `𝔲₋ = Σ_{i≥0} Q^{i²}u_{−2i−1}/(Q)_{2i+1}`. -/
def n60g_um (r : ℂ) (lv : ℤ → ℂ) : ℂ :=
  ∑' i : ℕ, r ^ (4 * (i : ℤ) ^ 2) * lv (-((2 * i + 1 : ℕ) : ℤ)) /
    qPochhammer (r ^ 4) (r ^ 4) (2 * i + 1)

/-- `𝔴₊ = Σ_{i≥0} Q^{i²−2i}u_{−2i}/(Q)_{2i}`. -/
def n60g_wp (r : ℂ) (lv : ℤ → ℂ) : ℂ :=
  ∑' i : ℕ, r ^ (4 * ((i : ℤ) ^ 2 - 2 * i)) * lv (-((2 * i : ℕ) : ℤ)) /
    qPochhammer (r ^ 4) (r ^ 4) (2 * i)

/-- `𝔴₋ = Σ_{i≥0} Q^{i²−i}u_{−2i−1}/(Q)_{2i+1}`. -/
def n60g_wm (r : ℂ) (lv : ℤ → ℂ) : ℂ :=
  ∑' i : ℕ, r ^ (4 * ((i : ℤ) ^ 2 - i)) * lv (-((2 * i + 1 : ℕ) : ℤ)) /
    qPochhammer (r ^ 4) (r ^ 4) (2 * i + 1)

/-- `𝔳₊ = Σ_{i≥1} Q^{(i−1)(i−2)}u_{−2i}/(Q)_{2i−1}`, written with `i = k + 1`. -/
def n60g_vp (r : ℂ) (lv : ℤ → ℂ) : ℂ :=
  ∑' k : ℕ, r ^ (4 * ((k : ℤ) * (k - 1))) * lv (-((2 * (k + 1) : ℕ) : ℤ)) /
    qPochhammer (r ^ 4) (r ^ 4) (2 * k + 1)

/-- `𝔳₋ = Σ_{i≥0} Q^{(i−1)²}u_{−2i−1}/(Q)_{2i}`. -/
def n60g_vm (r : ℂ) (lv : ℤ → ℂ) : ℂ :=
  ∑' i : ℕ, r ^ (4 * ((i : ℤ) - 1) ^ 2) * lv (-((2 * i + 1 : ℕ) : ℤ)) /
    qPochhammer (r ^ 4) (r ^ 4) (2 * i)

/-! ### The special points -/

lemma n60g_r_ne (x : ℂ) : z7_r x ≠ 0 := Complex.exp_ne_zero _

/-- `Y = i·Q^{1/4}e^{−2πub} = Q^{−j/2}` at `u = u_{j,N}`. -/
theorem n60g_Y_special {x : ℂ} (hx : 0 < x.im) (j N : ℤ) :
    z7_Y x (n22_u x j N) = z7_r x ^ (-(2 * j)) := by
  have h := n22_Y0 hx j N
  have hr := n60g_r_ne x
  rw [show z9_b x = Complex.sqrt x from rfl] at h
  rw [z7_Y, h, show -(2 * j) - 1 = -(2 * j) + (-1 : ℤ) by ring, zpow_add₀ hr, zpow_neg_one]
  have hI : I * I = -1 := I_mul_I
  have hrr : z7_r x * (z7_r x)⁻¹ = 1 := mul_inv_cancel₀ hr
  linear_combination (-(z7_r x ^ (-(2 * j)) * z7_r x * (z7_r x)⁻¹)) * hI +
    z7_r x ^ (-(2 * j)) * hrr

/-- `Ỹ = −i·Q̃^{1/4}e^{−2πu/b} = (−1)^{j+1}Q̃^{1/2−N}` at `u = u_{j,N}`. -/
theorem n60g_Yt_special {x : ℂ} (hx : 0 < x.im) (j N : ℤ) :
    z7_Yt x (n22_u x j N) = (-1) ^ (j + 1) * crt x ^ (2 - 4 * N) := by
  have h := n22_Yt0 hx j N
  have hs := crt_ne_zero x
  rw [show z9_b x = Complex.sqrt x from rfl] at h
  rw [z7_Yt, h, neg_one_zpow_succ, show 2 - 4 * N = 1 + (1 - 4 * N) by ring, zpow_add₀ hs,
    zpow_one]
  have : I * I = -1 := I_mul_I
  linear_combination ((-1) ^ j * crt x * crt x ^ (1 - 4 * N)) * this

/-! ### Part (iii): the form of `ℛ` -/

lemma n60g_sqrtI_ne : Complex.sqrt I ≠ 0 := by
  rw [Complex.sqrt_I]
  refine mul_ne_zero (by simp) fun h1 ↦ ?_
  have := congrArg Complex.re h1; simp at this

theorem n60g_pref_ne {x : ℂ} (hx : 0 < x.im) (u : ℂ) : n60g_pref x u ≠ 0 := by
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hx; simp at hx
  rw [n60g_pref, z7_Pq_div hx]
  have := z7_sqrt_ne hx0
  have := n60g_sqrtI_ne
  have := I_ne_zero
  simp only [ne_eq, mul_eq_zero, div_eq_zero_iff, neg_eq_zero, Complex.exp_ne_zero, or_false,
    not_or]
  tauto

/-- `ℛ(u)/pref(u) = 𝔈·ω̃(Ỹ) + 𝔒·ω̃(−Ỹ)` for every `u`. -/
theorem n60g_R_div_pref {x : ℂ} (hx : 0 < x.im) (u : ℂ) (lv : ℤ → ℂ) :
    n60g_R x u lv / n60g_pref x u =
      n60g_fE (z7_r x) lv (z7_Y x u) * cωq (crt x) (z7_Yt x u) +
        n60g_fO (z7_r x) lv (z7_Y x u) * cωq (crt x) (-z7_Yt x u) := by
  rw [n60g_R, mul_div_cancel_left₀ _ (n60g_pref_ne hx u), cE, cO]
  ring

/-! ### Lemma P92 (ii) over `ℂ` -/

/-- `ω(Z) = ω(QZ) + Q^{1/4}Z·ω(Q^{1/2}Z)` over `ℂ`. -/
lemma n60g_rec {s : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (Z : ℂ) :
    cωq s Z = cωq s (s ^ 4 * Z) + s * Z * cωq s (s ^ 2 * Z) := by
  have h := cω_rec (norm_sq_lt_one hs) (Z / s)
  rw [cωq_eq hs0, cωq_eq hs0, cωq_eq hs0]
  rw [show s ^ 4 * Z / s = (s ^ 2) ^ 2 * (Z / s) by field_simp,
    show s ^ 2 * Z / s = s ^ 2 * (Z / s) by ring]
  rw [h]
  field_simp

/-- `ω(Z)ω(−Q^{1/2}Z) + ω(−Z)ω(Q^{1/2}Z) = 2` over `ℂ`. -/
lemma n60g_wr {s : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (Z : ℂ) :
    cωq s Z * cωq s (-(s ^ 2 * Z)) + cωq s (-Z) * cωq s (s ^ 2 * Z) = 2 := by
  have h := cω_wronskian (norm_sq_lt_one hs) (Z / s)
  rw [cωq_eq hs0, cωq_eq hs0, cωq_eq hs0, cωq_eq hs0]
  rw [show -(s ^ 2 * Z) / s = -(s ^ 2 * (Z / s)) by ring, show -Z / s = -(Z / s) by ring,
    show s ^ 2 * Z / s = s ^ 2 * (Z / s) by ring]
  exact h

/-- Lemma P92 (ii) over `ℂ`: for `a₀ = εQ^{1/2}`, `a₁ = εQ^{−1/2}` (any `ε`),
`ω(a₀)ω(−a₁) − ω(−a₀)ω(a₁) = −2εQ^{−1/4}`. -/
theorem n60g_det {s : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (ε : ℂ) :
    cωq s (ε * s ^ 2) * cωq s (-(ε * (s ^ 2)⁻¹)) -
      cωq s (-(ε * s ^ 2)) * cωq s (ε * (s ^ 2)⁻¹) = -2 * ε * s⁻¹ := by
  have h1 := n60g_rec hs0 hs (ε * (s ^ 2)⁻¹)
  have h2 := n60g_rec hs0 hs (-(ε * (s ^ 2)⁻¹))
  have hw := n60g_wr hs0 hs ε
  have e1 : s ^ 4 * (ε * (s ^ 2)⁻¹) = ε * s ^ 2 := by field_simp
  have e2 : s ^ 2 * (ε * (s ^ 2)⁻¹) = ε := by field_simp
  have e3 : s * (ε * (s ^ 2)⁻¹) = ε * s⁻¹ := by field_simp
  rw [e1, e2, e3] at h1
  have e4 : s ^ 4 * -(ε * (s ^ 2)⁻¹) = -(ε * s ^ 2) := by field_simp
  have e5 : s ^ 2 * -(ε * (s ^ 2)⁻¹) = -ε := by field_simp
  have e6 : s * -(ε * (s ^ 2)⁻¹) = -(ε * s⁻¹) := by field_simp
  rw [e4, e5, e6] at h2
  rw [h1, h2, show -(s ^ 2 * ε) = -(ε * s ^ 2) by ring, show s ^ 2 * ε = ε * s ^ 2 by ring] at *
  linear_combination (-(ε * s⁻¹)) * hw

/-! ### Part (iv): solving the two equations -/

/-- The two formulas of Lemma P92 (iv). -/
theorem n60g_solve {x : ℂ} (hx : 0 < x.im) (j : ℤ) (lv : ℤ → ℂ) :
    n60g_fE (z7_r x) lv (z7_r x ^ (-(2 * j))) =
        -(-1) ^ (j + 1) * (crt x / 2) *
          (cωq (crt x) (-((-1) ^ (j + 1) * (crt x ^ 2)⁻¹)) *
              (n60g_R x (n22_u x j 0) lv / n60g_pref x (n22_u x j 0)) -
            cωq (crt x) (-((-1) ^ (j + 1) * crt x ^ 2)) *
              (n60g_R x (n22_u x j 1) lv / n60g_pref x (n22_u x j 1))) ∧
      n60g_fO (z7_r x) lv (z7_r x ^ (-(2 * j))) =
        -(-1) ^ (j + 1) * (crt x / 2) *
          (-cωq (crt x) ((-1) ^ (j + 1) * (crt x ^ 2)⁻¹) *
              (n60g_R x (n22_u x j 0) lv / n60g_pref x (n22_u x j 0)) +
            cωq (crt x) ((-1) ^ (j + 1) * crt x ^ 2) *
              (n60g_R x (n22_u x j 1) lv / n60g_pref x (n22_u x j 1))) := by
  have hs0 := crt_ne_zero x
  have hs := norm_crt_lt_one hx
  have r0 := n60g_R_div_pref hx (n22_u x j 0) lv
  have r1 := n60g_R_div_pref hx (n22_u x j 1) lv
  rw [n60g_Y_special hx, n60g_Yt_special hx] at r0 r1
  rw [show (2 : ℤ) - 4 * 0 = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast] at r0
  rw [show (2 : ℤ) - 4 * 1 = -((2 : ℕ) : ℤ) by norm_num, zpow_neg (crt x), zpow_natCast] at r1
  rw [r0, r1]
  set ε : ℂ := (-1) ^ (j + 1)
  have hε : ε * ε = 1 := by
    simp only [ε]
    rcases neg_one_zpow_cases (j + 1) with h | h <;> rw [h] <;> norm_num
  have hD := n60g_det hs0 hs ε
  set s := crt x
  set E := n60g_fE (z7_r x) lv (z7_r x ^ (-(2 * j)))
  set O := n60g_fO (z7_r x) lv (z7_r x ^ (-(2 * j)))
  have hss : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0
  constructor
  · linear_combination (ε * s * E / 2) * hD - E * ε * ε * hss - E * hε
  · linear_combination (ε * s * O / 2) * hD - O * ε * ε * hss - O * hε

/-! ### The identifications with the sums of `k = 2` -/

lemma n60g_lt_zpow {r : ℂ} (hr : r ≠ 0) (k : ℤ) (lv : ℤ → ℂ) (m : ℕ) :
    n60g_lt r (r ^ k) lv m =
      r ^ ((m : ℤ) ^ 2 + k * m) * lv (-(m : ℤ)) / qPochhammer (r ^ 4) (r ^ 4) m := by
  rw [n60g_lt, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hr]
  push_cast
  ring_nf

lemma n60g_summable {r : ℂ} (hr0 : r ≠ 0) (hr : ‖r‖ < 1) {lv : ℤ → ℂ} {C R : ℝ}
    (hu : ∀ m : ℕ, ‖lv (-(m : ℤ))‖ ≤ C * R ^ m) (Y : ℂ) :
    Summable (n60g_lt r Y lv) := by
  have hp := norm_sq_lt_one hr
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hu 0)
  refine Summable.of_norm_bounded ((summable_bound hp (‖Y / r‖ * |R|)).mul_left C) fun m ↦ ?_
  have e : n60g_lt r Y lv m = cωt (r ^ 2) (Y / r) m * lv (-(m : ℤ)) := by
    rw [← cωq_term hr0, n60g_lt]; ring
  rw [e, norm_mul]
  have h1 := norm_cωt_le hp (le_refl ‖Y / r‖) m
  have h2 : ‖lv (-(m : ℤ))‖ ≤ C * |R| ^ m :=
    (hu m).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans_eq' rfl |>.trans
      (by rw [abs_pow])) hC |>.trans' le_rfl)
  calc ‖cωt (r ^ 2) (Y / r) m‖ * ‖lv (-(m : ℤ))‖
      ≤ (cρ (r ^ 2) ^ m.choose 2 * ‖Y / r‖ ^ m / qPochhammerInf ‖(r ^ 2) ^ 2‖ ‖(r ^ 2) ^ 2‖) *
          (C * |R| ^ m) := mul_le_mul h1 h2 (norm_nonneg _) (by
            have := (norm_nonneg _).trans h1; exact this)
    _ = C * (cρ (r ^ 2) ^ m.choose 2 * (‖Y / r‖ * |R|) ^ m /
          qPochhammerInf ‖(r ^ 2) ^ 2‖ ‖(r ^ 2) ^ 2‖) := by rw [mul_pow]; ring

/-- The identifications of Lemma P92 (iv): `𝔈(Q^{−1/2}) = 𝔲₊`, `𝔒(Q^{−1/2}) = Q^{−1/4}𝔲₋`,
`𝔈(Q⁻¹) = 𝔴₊`, `𝔒(Q⁻¹) = Q^{−3/4}𝔴₋`, `Q^{1/4}𝔳₊ = Q^{9/4}[𝔈(Q^{−3/2}) − 𝔈(Q^{−1/2})]`,
`𝔳₋ = Q^{9/4}[𝔒(Q^{−3/2}) − 𝔒(Q^{−1/2})]`. -/
theorem n60g_ident {r : ℂ} (hr0 : r ≠ 0) (hr : ‖r‖ < 1) (lv : ℤ → ℂ) :
    n60g_fE r lv (r ^ (-2 : ℤ)) = n60g_up r lv ∧
    n60g_fO r lv (r ^ (-2 : ℤ)) = r ^ (-1 : ℤ) * n60g_um r lv ∧
    n60g_fE r lv (r ^ (-4 : ℤ)) = n60g_wp r lv ∧
    n60g_fO r lv (r ^ (-4 : ℤ)) = r ^ (-3 : ℤ) * n60g_wm r lv ∧
    ((∃ C R : ℝ, ∀ m : ℕ, ‖lv (-(m : ℤ))‖ ≤ C * R ^ m) →
      r * n60g_vp r lv = r ^ 9 * (n60g_fE r lv (r ^ (-6 : ℤ)) - n60g_fE r lv (r ^ (-2 : ℤ))) ∧
      n60g_vm r lv = r ^ 9 * (n60g_fO r lv (r ^ (-6 : ℤ)) - n60g_fO r lv (r ^ (-2 : ℤ)))) := by
  have hq : ‖r ^ 4‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg r) hr (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine tsum_congr fun i ↦ ?_
    rw [n60g_lt_zpow hr0]
    congr 3
    push_cast; ring
  · rw [n60g_um, ← tsum_mul_left]
    refine tsum_congr fun i ↦ ?_
    rw [n60g_lt_zpow hr0, mul_div_assoc', ← mul_assoc, ← zpow_add₀ hr0]
    congr 3
    push_cast; ring
  · refine tsum_congr fun i ↦ ?_
    rw [n60g_lt_zpow hr0]
    congr 3
    push_cast; ring
  · rw [n60g_wm, ← tsum_mul_left]
    refine tsum_congr fun i ↦ ?_
    rw [n60g_lt_zpow hr0, mul_div_assoc', ← mul_assoc, ← zpow_add₀ hr0]
    congr 3
    push_cast; ring
  · rintro ⟨C, R, hu⟩
    have hS := n60g_summable hr0 hr hu
    have hE : ∀ k : ℤ, Summable fun i : ℕ ↦ n60g_lt r (r ^ k) lv (2 * i) := fun k ↦
      (hS _).comp_injective (mul_right_injective₀ two_ne_zero)
    have hO : ∀ k : ℤ, Summable fun i : ℕ ↦ n60g_lt r (r ^ k) lv (2 * i + 1) := fun k ↦
      (hS _).comp_injective fun a b h ↦ by simpa using h
    have h4 : (r ^ 4) ≠ 0 := pow_ne_zero _ hr0
    constructor
    · rw [n60g_fE, n60g_fE, ← (hE _).tsum_sub (hE _), ← tsum_mul_left,
        ((hE _).sub (hE _)).mul_left _ |>.tsum_eq_zero_add, n60g_vp, ← tsum_mul_left]
      have h0 : r ^ 9 * (n60g_lt r (r ^ (-6 : ℤ)) lv (2 * 0) -
          n60g_lt r (r ^ (-2 : ℤ)) lv (2 * 0)) = 0 := by simp [n60g_lt]
      rw [h0, zero_add]
      refine tsum_congr fun k ↦ ?_
      rw [n60g_lt_zpow hr0, n60g_lt_zpow hr0, show 2 * (k + 1) = 2 * k + 1 + 1 by ring,
        qPochhammer_succ' (n := 2 * k + 1)]
      have hP := qPochhammer_self_ne_zero hq (2 * k + 1)
      have hP1 : (1 : ℂ) - r ^ 4 * (r ^ 4) ^ (2 * k + 1) ≠ 0 := by
        have := qPochhammer_self_ne_zero hq (2 * k + 1 + 1)
        rw [qPochhammer_succ'] at this
        exact right_ne_zero_of_mul this
      set a : ℤ := 4 * ((k : ℤ) * (k - 1))
      have e1 : r ^ (9 : ℕ) * r ^ ((((2 * k + 1 + 1 : ℕ)) : ℤ) ^ 2 + -6 * ((2 * k + 1 + 1 : ℕ) : ℤ))
          = r * r ^ a := by
        rw [← zpow_natCast, ← zpow_add₀ hr0, ← zpow_one_add₀ hr0]; congr 1; push_cast; ring
      have e2 : r ^ (9 : ℕ) * r ^ ((((2 * k + 1 + 1 : ℕ)) : ℤ) ^ 2 + -2 * ((2 * k + 1 + 1 : ℕ) : ℤ))
          = r * r ^ a * (r ^ 4 * (r ^ 4) ^ (2 * k + 1)) := by
        rw [← pow_succ', ← pow_mul, ← zpow_natCast r 9, ← zpow_natCast r (4 * _),
          ← zpow_add₀ hr0, ← zpow_one_add₀ hr0, ← zpow_add₀ hr0]
        congr 1; push_cast; ring
      simp only [mul_sub, mul_div_assoc', ← mul_assoc, e1, e2]
      field_simp
    · rw [n60g_fO, n60g_fO, ← (hO _).tsum_sub (hO _), ← tsum_mul_left, n60g_vm]
      refine tsum_congr fun i ↦ ?_
      rw [n60g_lt_zpow hr0, n60g_lt_zpow hr0, qPochhammer_succ' (n := 2 * i)]
      have hP := qPochhammer_self_ne_zero hq (2 * i)
      have hP1 : (1 : ℂ) - r ^ 4 * (r ^ 4) ^ (2 * i) ≠ 0 := by
        have := qPochhammer_self_ne_zero hq (2 * i + 1)
        rw [qPochhammer_succ'] at this
        exact right_ne_zero_of_mul this
      set a : ℤ := 4 * ((i : ℤ) - 1) ^ 2
      have e1 : r ^ (9 : ℕ) * r ^ ((((2 * i + 1 : ℕ)) : ℤ) ^ 2 + -6 * ((2 * i + 1 : ℕ) : ℤ))
          = r ^ a := by
        rw [← zpow_natCast, ← zpow_add₀ hr0]; congr 1; push_cast; ring
      have e2 : r ^ (9 : ℕ) * r ^ ((((2 * i + 1 : ℕ)) : ℤ) ^ 2 + -2 * ((2 * i + 1 : ℕ) : ℤ))
          = r ^ a * (r ^ 4 * (r ^ 4) ^ (2 * i)) := by
        rw [← pow_succ', ← pow_mul, ← zpow_natCast r 9, ← zpow_natCast r (4 * _),
          ← zpow_add₀ hr0, ← zpow_add₀ hr0]
        congr 1; push_cast; ring
      simp only [mul_sub, mul_div_assoc', ← mul_assoc, e1, e2]
      field_simp

/-! ### The tagged statements -/

/-- **Lemma P92 (iii and iv)** of v111: (iii) at `u = u_{j,N}`, `Y = i·Q^{1/4}e^{−2πub} = Q^{−j/2}`
and `Ỹ = −i·Q̃^{1/4}e^{−2πu/b} = (−1)^{j+1}Q̃^{1/2−N}`, and for every `u`,
`ℛ(u)/pref(u) = 𝔈·ω̃(Ỹ) + 𝔒·ω̃(−Ỹ)`, `𝔈 = Λ[E(Yx)]`, `𝔒 = Λ[O(Yx)]`; (iv) with
`r_N = ℛ(u_{j,N})/pref(u_{j,N})`, `ε = (−1)^{j+1}`, `a₀ = εQ̃^{1/2}`, `a₁ = εQ̃^{−1/2}`:
`𝔈(Q^{−j/2}) = −ε(Q̃^{1/4}/2)·[ω̃(−a₁)r₀ − ω̃(−a₀)r₁]`,
`𝔒(Q^{−j/2}) = −ε(Q̃^{1/4}/2)·[−ω̃(a₁)r₀ + ω̃(a₀)r₁]`; and `𝔈(Q^{−1/2}) = 𝔲₊`,
`𝔒(Q^{−1/2}) = Q^{−1/4}𝔲₋`, `𝔈(Q⁻¹) = 𝔴₊`, `𝔒(Q⁻¹) = Q^{−3/4}𝔴₋`,
`Q^{1/4}𝔳₊ = Q^{9/4}[𝔈(Q^{−3/2}) − 𝔈(Q^{−1/2})]`, `𝔳₋ = Q^{9/4}[𝔒(Q^{−3/2}) − 𝔒(Q^{−1/2})]`.

Scope: over `ℂ`, `Im x > 0`, notation of `MockTheta.Z7` (`z7_Y`, `z7_Yt`, `z7_r x = Q^{1/4}`,
`crt x = Q̃^{1/4}`), `u_{j,N} = n22_u x j N`, `ω̃(Y) = cωq (crt x) Y`. Theorem 121 is not
formalised: `ℛ(u)` is its rule term written out, `n60g_R x u lv = pref(u)·[𝔈Ẽ + 𝔈Õ + 𝔒Ẽ − 𝔒Õ]`
(`n60g_pref`; `Ẽ, Õ = cE, cO` at `Ỹ`), for an arbitrary sequence `lv : ℤ → ℂ` in place of the
lattice values `u_j`; `𝔈 = n60g_fE`, `𝔒 = n60g_fO` are the `tsum`s
`Σ_{m even/odd} Q^{m²/4}Y^m u_{−m}/(Q)_m`. The identifications are stated for every nome
`Q = r⁴`, `0 < |r| < 1`, with `𝔲_±, 𝔴_±, 𝔳_±` the sums of v104, v105 (`n60g_up` …
`n60g_vm`, `𝔳₊` reindexed from `i = k + 1`); the two for `𝔳_±` assume `|u_{−m}| ≤ C·Rᵐ` (used
for the summability of the difference; the other four are termwise). The solution of (iv)
uses (ii) over `ℂ` at the nome `Q̃` (`n60g_det`, from the Wronskian `V118C.cω_wronskian`).
[formalises: v111 Lemma P92 (iii and iv)] -/
theorem n60_lemmaP92_iii_iv {x : ℂ} (hx : 0 < x.im) :
    (∀ j N : ℤ, z7_Y x (n22_u x j N) = z7_r x ^ (-(2 * j)) ∧
      z7_Yt x (n22_u x j N) = (-1) ^ (j + 1) * crt x ^ (2 - 4 * N)) ∧
    (∀ (u : ℂ) (lv : ℤ → ℂ), n60g_R x u lv / n60g_pref x u =
      n60g_fE (z7_r x) lv (z7_Y x u) * cωq (crt x) (z7_Yt x u) +
        n60g_fO (z7_r x) lv (z7_Y x u) * cωq (crt x) (-z7_Yt x u)) ∧
    (∀ (j : ℤ) (lv : ℤ → ℂ),
      n60g_fE (z7_r x) lv (z7_r x ^ (-(2 * j))) =
        -(-1) ^ (j + 1) * (crt x / 2) *
          (cωq (crt x) (-((-1) ^ (j + 1) * (crt x ^ 2)⁻¹)) *
              (n60g_R x (n22_u x j 0) lv / n60g_pref x (n22_u x j 0)) -
            cωq (crt x) (-((-1) ^ (j + 1) * crt x ^ 2)) *
              (n60g_R x (n22_u x j 1) lv / n60g_pref x (n22_u x j 1))) ∧
      n60g_fO (z7_r x) lv (z7_r x ^ (-(2 * j))) =
        -(-1) ^ (j + 1) * (crt x / 2) *
          (-cωq (crt x) ((-1) ^ (j + 1) * (crt x ^ 2)⁻¹) *
              (n60g_R x (n22_u x j 0) lv / n60g_pref x (n22_u x j 0)) +
            cωq (crt x) ((-1) ^ (j + 1) * crt x ^ 2) *
              (n60g_R x (n22_u x j 1) lv / n60g_pref x (n22_u x j 1)))) ∧
    ∀ (r : ℂ), r ≠ 0 → ‖r‖ < 1 → ∀ lv : ℤ → ℂ,
      n60g_fE r lv (r ^ (-2 : ℤ)) = n60g_up r lv ∧
      n60g_fO r lv (r ^ (-2 : ℤ)) = r ^ (-1 : ℤ) * n60g_um r lv ∧
      n60g_fE r lv (r ^ (-4 : ℤ)) = n60g_wp r lv ∧
      n60g_fO r lv (r ^ (-4 : ℤ)) = r ^ (-3 : ℤ) * n60g_wm r lv ∧
      ((∃ C R : ℝ, ∀ m : ℕ, ‖lv (-(m : ℤ))‖ ≤ C * R ^ m) →
        r * n60g_vp r lv =
          r ^ 9 * (n60g_fE r lv (r ^ (-6 : ℤ)) - n60g_fE r lv (r ^ (-2 : ℤ))) ∧
        n60g_vm r lv =
          r ^ 9 * (n60g_fO r lv (r ^ (-6 : ℤ)) - n60g_fO r lv (r ^ (-2 : ℤ)))) :=
  ⟨fun j N ↦ ⟨n60g_Y_special hx j N, n60g_Yt_special hx j N⟩, fun u lv ↦ n60g_R_div_pref hx u lv,
    fun j lv ↦ n60g_solve hx j lv, fun _ hr0 hr lv ↦ n60g_ident hr0 hr lv⟩

section Whole

open MockTheta.Theorem31 MockTheta.PropN MockTheta.V107 MockTheta.V104 MockTheta.N55
open scoped LaurentSeries

/-- **Lemma P92** of v111, all four parts: (i) the functional equation of `ω` and the reduction
of `ω(±Q^{k/2})` to Rogers' series; (ii) `ω(a₀)ω(−a₁) − ω(−a₀)ω(a₁) = −2εQ^{−1/4}`; (iii) the
special points and `ℛ(u)/pref(u) = 𝔈·ω̃(Ỹ) + 𝔒·ω̃(−Ỹ)`; (iv) `𝔈, 𝔒` at `Y = Q^{−j/2}` from
`ℛ(u_{j,0})`, `ℛ(u_{j,1})`, and the identifications with `𝔲_±, 𝔴_±, 𝔳_±`.

Scope: (i), (ii) as in `MockTheta.N55.n55e_lemmaP92_i`, `n55e_lemmaP92_ii` (formal, in `K⸨X⸩`
with `Q = X`, `Q^{1/4} = t` in a field over `K⸨X⸩`; (ii) also over `ℂ` as `n60g_det`);
(iii), (iv) as in `n60_lemmaP92_iii_iv` (over `ℂ`, with `ℛ(u)` the rule term of Theorem 121
for an arbitrary sequence of lattice values).
[formalises: v111 Lemma P92] -/
theorem n60_lemmaP92 {K : Type*} [Field K] {A : Type*} [Field A] [Algebra K⸨X⸩ A] (t ε : A)
    (ht : t ^ 4 = algebraMap K⸨X⸩ A pp) {x : ℂ} (hx : 0 < x.im) :
    ((eS (K := K) = PowerSeries.rescale ((pp : K⸨X⸩) ^ 2) eS +
      PowerSeries.C (pp : K⸨X⸩) * PowerSeries.X * PowerSeries.rescale (pp : K⸨X⸩) oS) ∧
    (oS (K := K) = PowerSeries.C (pp : K⸨X⸩) * PowerSeries.rescale ((pp : K⸨X⸩) ^ 2) oS +
      PowerSeries.rescale (pp : K⸨X⸩) eS) ∧
    (∀ k : ℤ, n55e_E (K := K) k = n55e_E (k + 2) + (pp : K⸨X⸩) ^ (k + 1) * n55e_O (k + 1)) ∧
    (∀ k : ℤ, n55e_O (K := K) k = (pp : K⸨X⸩) * n55e_O (k + 2) + n55e_E (k + 1)) ∧
    ∀ k : ℤ, n55e_E (K := K) k ∈ Submodule.span (n55e_ZQ (K := K))
        {zR 0 0, zR 1 0, zR 0 1, zR 1 1} ∧
      n55e_O (K := K) k ∈ Submodule.span (n55e_ZQ (K := K)) {zR 0 0, zR 1 0, zR 0 1, zR 1 1}) ∧
    ((algebraMap K⸨X⸩ A (n55e_E 1) + ε * t ^ 3 * algebraMap K⸨X⸩ A (n55e_O 1)) *
        (algebraMap K⸨X⸩ A (n55e_E (-1)) - ε * t⁻¹ * algebraMap K⸨X⸩ A (n55e_O (-1))) -
      (algebraMap K⸨X⸩ A (n55e_E 1) - ε * t ^ 3 * algebraMap K⸨X⸩ A (n55e_O 1)) *
        (algebraMap K⸨X⸩ A (n55e_E (-1)) + ε * t⁻¹ * algebraMap K⸨X⸩ A (n55e_O (-1))) =
      -2 * ε * t⁻¹) ∧
    (∀ j N : ℤ, z7_Y x (n22_u x j N) = z7_r x ^ (-(2 * j)) ∧
      z7_Yt x (n22_u x j N) = (-1) ^ (j + 1) * crt x ^ (2 - 4 * N)) ∧
    (∀ (u : ℂ) (lv : ℤ → ℂ), n60g_R x u lv / n60g_pref x u =
      n60g_fE (z7_r x) lv (z7_Y x u) * cωq (crt x) (z7_Yt x u) +
        n60g_fO (z7_r x) lv (z7_Y x u) * cωq (crt x) (-z7_Yt x u)) ∧
    (∀ (j : ℤ) (lv : ℤ → ℂ),
      n60g_fE (z7_r x) lv (z7_r x ^ (-(2 * j))) =
        -(-1) ^ (j + 1) * (crt x / 2) *
          (cωq (crt x) (-((-1) ^ (j + 1) * (crt x ^ 2)⁻¹)) *
              (n60g_R x (n22_u x j 0) lv / n60g_pref x (n22_u x j 0)) -
            cωq (crt x) (-((-1) ^ (j + 1) * crt x ^ 2)) *
              (n60g_R x (n22_u x j 1) lv / n60g_pref x (n22_u x j 1))) ∧
      n60g_fO (z7_r x) lv (z7_r x ^ (-(2 * j))) =
        -(-1) ^ (j + 1) * (crt x / 2) *
          (-cωq (crt x) ((-1) ^ (j + 1) * (crt x ^ 2)⁻¹) *
              (n60g_R x (n22_u x j 0) lv / n60g_pref x (n22_u x j 0)) +
            cωq (crt x) ((-1) ^ (j + 1) * crt x ^ 2) *
              (n60g_R x (n22_u x j 1) lv / n60g_pref x (n22_u x j 1)))) ∧
    ∀ (r : ℂ), r ≠ 0 → ‖r‖ < 1 → ∀ lv : ℤ → ℂ,
      n60g_fE r lv (r ^ (-2 : ℤ)) = n60g_up r lv ∧
      n60g_fO r lv (r ^ (-2 : ℤ)) = r ^ (-1 : ℤ) * n60g_um r lv ∧
      n60g_fE r lv (r ^ (-4 : ℤ)) = n60g_wp r lv ∧
      n60g_fO r lv (r ^ (-4 : ℤ)) = r ^ (-3 : ℤ) * n60g_wm r lv ∧
      ((∃ C R : ℝ, ∀ m : ℕ, ‖lv (-(m : ℤ))‖ ≤ C * R ^ m) →
        r * n60g_vp r lv =
          r ^ 9 * (n60g_fE r lv (r ^ (-6 : ℤ)) - n60g_fE r lv (r ^ (-2 : ℤ))) ∧
        n60g_vm r lv =
          r ^ 9 * (n60g_fO r lv (r ^ (-6 : ℤ)) - n60g_fO r lv (r ^ (-2 : ℤ)))) :=
  ⟨n55e_lemmaP92_i, n55e_lemmaP92_ii t ε ht, n60_lemmaP92_iii_iv hx⟩

end Whole

end MockTheta.N60
