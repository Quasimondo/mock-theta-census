module

public import QSeries.Indefinite.ShadowFive
import Mathlib.Tactic

/-!
# Shadow cancellation in v247 Theorem 269

The two sides of v247 Theorem 269, multiplied by `θ₄(τ)` and completed (Step 1 and Step 2 of the
proof), are

  `L̂(τ) = ½(Û(τ/2) + e(−ε/10)·Û((τ + 1)/2))`,  `Û = θ₃·Θ̂_u`        (`Lhat`, `Uhat`),
  `R̂(τ) = θ₄(τ)·F̂_{u′}(τ)`                                          (`Rhat`),

with `(u, ε, u′) = (2, 1, 1)` for `φ` and `(4, −1, −3)` for `ψ`: `Θ̂_u` is the completed `ℚ(√5)`
theta function of `QSeries.Indefinite.ShadowFive` (`= θ₄φ̂₁₀`, resp. `θ₄ψ̂₁₀`), `Û = θ₃θ₄φ̂₁₀ =
θ₄(2τ)²φ̂₁₀`, `L̂` its even part (the operator `U_{2,0}`), and `F̂_{u′}` the completed `ℚ(√10)`
theta function of `QSeries.Indefinite.ShadowTen`. `L`, `R` (`Lhol`, `Rhol`) are the same
expressions with the holomorphic parts `Θ_u`, `F_{u′}`. We prove:

* `th3_mul_th4`: `θ₃(τ)θ₄(τ) = θ₄(2τ)²`;
* `H5_dissect`: `½(H_{w₀}(τ/2) + e(−ε/10)H_{w₀}((τ+1)/2)) = G_{w₀}(τ)` if `10 ∣ w₀² + ε`
  (only the `n` even survive in `H_{w₀}`, and `5(2s) + w₀ = 10s + w₀`);
* **`shadow_cancel_phi`, `shadow_cancel_psi`** (Step 2 of the proof of Theorem 269, "the shadows
  cancel identically"): `L̂ − R̂ = L − R`. Indeed `L̂ − L = θ₄(τ)²·G_{w₀}(τ) = R̂ − R` by
  `shadowFive_phi`, `th3_mul_th4`, `H5_dissect` and `shadowTen_phi` (resp. the `ψ` versions,
  `w₀ = 3`, resp. `1`).

So the difference `Δ = L̂ − R̂` of the two completed (real-analytic, modular) functions equals the
difference of their holomorphic parts.
-/

@[expose] public section

noncomputable section

open Complex Real

namespace QSeries.Indefinite

/-! ### `θ₃θ₄ = θ₄(2τ)²` -/

/-- The term `q^{k²}` of `θ₃`. -/
def th3Term (τ : ℂ) (k : ℤ) : ℂ := cexp (2 * π * I * τ * (k : ℂ) ^ 2)

/-- `θ₃(τ) = Σ_{k∈ℤ} q^{k²}`. -/
def th3 (τ : ℂ) : ℂ := ∑' k : ℤ, th3Term τ k

lemma norm_th3Term (τ : ℂ) (k : ℤ) : ‖th3Term τ k‖ = ‖th4Term τ k‖ := by
  simp [th3Term, th4Term, norm_zpow]

lemma summable_norm_th4Term (τ : ℂ) (hτ : 0 < τ.im) : Summable fun k ↦ ‖th4Term τ k‖ :=
  (summable_gauss1 (by linarith) one_ne_zero 0).congr fun k ↦ (norm_th4Term τ k).symm

lemma summable_norm_th3Term (τ : ℂ) (hτ : 0 < τ.im) : Summable fun k ↦ ‖th3Term τ k‖ :=
  (summable_norm_th4Term τ hτ).congr fun k ↦ (norm_th3Term τ k).symm

lemma th4Term_add_one (τ : ℂ) (k : ℤ) : th4Term (τ + 1) k = th4Term τ k := by
  simp only [th4Term]
  congr 1
  have : cexp (2 * π * I * ((k ^ 2 : ℤ) : ℂ)) = 1 := by
    rw [Complex.exp_eq_one_iff]; exact ⟨k ^ 2, by ring⟩
  rw [show 2 * π * I * (τ + 1) * (k : ℂ) ^ 2 = 2 * π * I * τ * (k : ℂ) ^ 2 +
    2 * π * I * ((k ^ 2 : ℤ) : ℂ) by push_cast; ring, Complex.exp_add, this, mul_one]

lemma th4_add_one (τ : ℂ) : th4 (τ + 1) = th4 τ := by
  simp only [th4, th4Term_add_one]

/-- The map `(a, c) ↦ (a, c − a)`. -/
def diagShear : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.1, p.2 - p.1)
  invFun p := (p.1, p.2 + p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- **`θ₃(τ)θ₄(τ) = θ₄(2τ)²`.** -/
theorem th3_mul_th4 (τ : ℂ) (hτ : 0 < τ.im) : th3 τ * th4 τ = th4 (2 * τ) ^ 2 := by
  have h2 : 0 < (2 * τ).im := by simp; linarith
  set T : ℤ × ℤ → ℂ := fun p ↦ th3Term τ p.1 * th4Term τ p.2
  have hT : Summable T :=
    summable_mul_of_summable_norm (summable_norm_th3Term τ hτ) (summable_norm_th4Term τ hτ)
  rw [th3, th4, tsum_mul_tsum_of_summable_norm (summable_norm_th3Term τ hτ)
    (summable_norm_th4Term τ hτ)]
  change ∑' p, T p = _
  rw [← diagShear.tsum_eq]
  have hA : Summable fun p ↦ T (diagShear p) := diagShear.summable_iff.2 hT
  rw [tsum_split_even_odd hA]
  -- the class `a + b` odd vanishes
  have hodd : ∑' n : ℤ × ℤ, T (diagShear (n.1, 2 * n.2 + 1)) = 0 := by
    set f : ℤ × ℤ → ℂ := fun n ↦ T (diagShear (n.1, 2 * n.2 + 1))
    let σ : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun p ↦ (2 * p.2 + 1 - p.1, p.2)
        invFun := fun p ↦ (2 * p.2 + 1 - p.1, p.2)
        left_inv := fun p ↦ by ext <;> simp
        right_inv := fun p ↦ by ext <;> simp }
    have hf : ∀ p, f (σ p) = -f p := by
      rintro ⟨a, m⟩
      simp only [f, σ, T, diagShear, Equiv.coe_fn_mk, th3Term, th4Term]
      have h3 : Odd ((2 * m + 1 - (2 * m + 1 - a)) - (2 * m + 1 - a)) := by
        have : (2 * m + 1 - (2 * m + 1 - a)) - (2 * m + 1 - a) = 2 * (a - m) - 1 := by ring
        rw [this]; exact Even.sub_odd (even_two_mul _) odd_one
      rw [neg_one_zpow_of_odd h3, show (2 * m + 1 - (2 * m + 1 - a)) = a by ring]
      push_cast
      ring
    have e : ∑' p, f p = -∑' p, f p := by
      rw [← tsum_neg, ← σ.tsum_eq]; exact tsum_congr hf
    have : (2 : ℂ) * ∑' p, f p = 0 := by linear_combination e
    simpa using this
  rw [hodd, add_zero]
  -- the class `a + b` even
  have hev : ∀ p : ℤ × ℤ, T (diagShear (p.1, 2 * p.2 + 0)) =
      th4Term (2 * τ) (p.1 + -p.2) * th4Term (2 * τ) p.2 := by
    rintro ⟨a, m⟩
    simp only [T, diagShear, Equiv.coe_fn_mk, th3Term, th4Term]
    have hs : (-1 : ℂ) ^ (2 * m + 0 - a) = (-1) ^ (a + -m) * (-1) ^ m := by
      rw [← zpow_add₀ (by norm_num)]
      have e : 2 * m + 0 - a = (a + -m + m) + 2 * (m - a) := by ring
      rw [e, zpow_add₀ (by norm_num), zpow_mul]; simp
    rw [hs]
    have he : cexp (2 * π * I * τ * (a : ℂ) ^ 2) *
        cexp (2 * π * I * τ * ((2 * m + 0 - a : ℤ) : ℂ) ^ 2) =
          cexp (2 * π * I * (2 * τ) * ((a + -m : ℤ) : ℂ) ^ 2) *
            cexp (2 * π * I * (2 * τ) * (m : ℂ) ^ 2) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination ((-1 : ℂ) ^ (a + -m) * (-1) ^ m) * he
  rw [tsum_congr hev, sq]
  exact tsum_mul_shift _ _ (fun m ↦ -m) ((summable_classes hA).1.congr hev)

/-! ### The dissection of `H_{w₀}` -/

lemma summable_H5Term (w0 : ℤ) (τ : ℂ) (hτ : 0 < τ.im) : Summable (H5Term w0 τ) := by
  refine Summable.of_norm_bounded ((summable_gauss1 (δ := 2 / 5 * τ.im) (by positivity)
    (s := 5) (by norm_num) w0)) fun n ↦ ?_
  rw [H5Term, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  set t : ℝ := ((5 * n + w0 : ℤ) : ℝ)
  have h1 := abs_erfE_sub_sign_le (t * √(4 / 5 * τ.im))
  have hsg : Real.sign (t * √(4 / 5 * τ.im)) = Real.sign t := by
    rw [mul_comm]; exact sign_pos_mul (Real.sqrt_pos.2 (by positivity)) t
  rw [hsg, abs_sub_comm, mul_pow, Real.sq_sqrt (by positivity)] at h1
  have hre : (-(2 * π * I * τ * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 5))).re =
      2 * π * τ.im * t ^ 2 / 5 := by
    simp only [t]; push_cast; simp [pow_two]; ring
  rw [hre]
  calc |Real.sign t - erfE (t * √(4 / 5 * τ.im))| * rexp (2 * π * τ.im * t ^ 2 / 5) ≤
      rexp (-π * (t ^ 2 * (4 / 5 * τ.im))) * rexp (2 * π * τ.im * t ^ 2 / 5) :=
        mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    _ = rexp (-π * (2 / 5 * τ.im) * (5 * n + w0) ^ 2) := by
        rw [← Real.exp_add]; congr 1; simp only [t]; push_cast; ring

/-- `H_{w₀}`-term at `(τ + 1)/2` in terms of the term at `τ/2`. -/
lemma H5Term_shift {w0 ε : ℤ} (h : 10 ∣ w0 ^ 2 + ε) (τ : ℂ) (n : ℤ) :
    cexp (-(2 * π * I * (ε : ℂ) / 10)) * H5Term w0 ((τ + 1) / 2) n =
      (-1 : ℂ) ^ n * H5Term w0 (τ / 2) n := by
  obtain ⟨d, hd⟩ := h
  have him : ((τ + 1) / 2).im = (τ / 2).im := by simp
  simp only [H5Term, him]
  have hpar : (-1 : ℂ) ^ n = cexp (2 * π * I * (((5 * n ^ 2 : ℤ) : ℂ) / 2)) := by
    rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, Even.neg_one_zpow ⟨k, rfl⟩, eq_comm, Complex.exp_eq_one_iff]
      exact ⟨5 * (2 * k ^ 2), by push_cast; ring⟩
    · rw [hk, Odd.neg_one_zpow ⟨k, rfl⟩]
      rw [show (2 * π * I * (((5 * (2 * k + 1) ^ 2 : ℤ) : ℂ) / 2)) =
        π * I + 2 * π * I * ((5 * (2 * k ^ 2 + 2 * k) + 2 : ℤ) : ℂ) by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_mul_I]
      rw [show cexp (2 * π * I * ((5 * (2 * k ^ 2 + 2 * k) + 2 : ℤ) : ℂ)) = 1 from
        Complex.exp_eq_one_iff.2 ⟨_, by ring⟩]
      ring
  have he : cexp (-(2 * π * I * (ε : ℂ) / 10)) *
      cexp (-(2 * π * I * ((τ + 1) / 2) * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 5))) =
      cexp (2 * π * I * (((5 * n ^ 2 : ℤ) : ℂ) / 2)) *
        cexp (-(2 * π * I * (τ / 2) * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 5))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-(d + n * w0 + 5 * n ^ 2), ?_⟩
    have hd' : (ε : ℂ) = 10 * d - (w0 : ℂ) ^ 2 := by
      have := congrArg (fun x : ℤ ↦ (x : ℂ)) hd; push_cast at this; linear_combination this
    rw [hd']
    push_cast
    ring
  rw [← hpar] at he
  linear_combination ((-1 : ℂ) ^ n * ((Real.sign ((5 * n + w0 : ℤ) : ℝ) -
    erfE (((5 * n + w0 : ℤ) : ℝ) * √(4 / 5 * (τ / 2).im)) : ℝ) : ℂ)) * he

/-- **The dissection** `½(H_{w₀}(τ/2) + e(−ε/10)H_{w₀}((τ+1)/2)) = G_{w₀}(τ)` for
`10 ∣ w₀² + ε`. -/
theorem H5_dissect {w0 ε : ℤ} (h : 10 ∣ w0 ^ 2 + ε) (τ : ℂ) (hτ : 0 < τ.im) :
    (H5 w0 (τ / 2) + cexp (-(2 * π * I * (ε : ℂ) / 10)) * H5 w0 ((τ + 1) / 2)) / 2 =
      G10 w0 τ := by
  have h2 : 0 < (τ / 2).im := by simp; linarith
  have h2' : 0 < ((τ + 1) / 2).im := by simp; linarith
  have s1 := summable_H5Term w0 (τ / 2) h2
  have s2 := summable_H5Term w0 ((τ + 1) / 2) h2'
  set b : ℤ → ℂ := fun n ↦ (1 + (-1 : ℂ) ^ n) * H5Term w0 (τ / 2) n
  have hb : Summable b := (s1.add ((s2.mul_left (cexp (-(2 * π * I * (ε : ℂ) / 10)))).congr
      fun n ↦ H5Term_shift h τ n)).congr fun n ↦ by simp only [b]; ring
  have e1 : H5 w0 (τ / 2) + cexp (-(2 * π * I * (ε : ℂ) / 10)) * H5 w0 ((τ + 1) / 2) =
      ∑' n, b n := by
    rw [H5, H5, ← tsum_mul_left, ← s1.tsum_add (s2.mul_left _)]
    refine tsum_congr fun n ↦ ?_
    rw [H5Term_shift h τ n]; simp only [b]; ring
  have hc : Summable (b ∘ evenOddEquiv) := evenOddEquiv.summable_iff.2 hb
  have hl : Summable ((b ∘ evenOddEquiv) ∘ Sum.inl) := hc.comp_injective Sum.inl_injective
  have hr : Summable ((b ∘ evenOddEquiv) ∘ Sum.inr) := hc.comp_injective Sum.inr_injective
  rw [e1, ← evenOddEquiv.tsum_eq b,
    show ∑' c, b (evenOddEquiv c) = ∑' c, (b ∘ evenOddEquiv) c from rfl, Summable.tsum_sum hl hr]
  have hodd : ∀ k : ℤ, b (evenOddEquiv (Sum.inr k)) = 0 := by
    intro k
    rw [evenOddEquiv_inr]
    simp only [b]
    rw [zpow_add₀ (by norm_num), zpow_mul]; simp
  have hev : ∀ k : ℤ, b (evenOddEquiv (Sum.inl k)) = 2 * G10Term w0 τ k := by
    intro k
    rw [evenOddEquiv_inl]
    have hk2 : (-1 : ℂ) ^ (2 * k) = 1 := (even_two_mul k).neg_one_zpow
    simp only [b, H5Term, G10Term, hk2]
    have e2 : 5 * (2 * k) + w0 = 10 * k + w0 := by ring
    have e3 : (4 : ℝ) / 5 * (τ / 2).im = 2 / 5 * τ.im := by simp; ring
    rw [e2, e3]
    have e4 : -(2 * π * I * (τ / 2) * (((10 * k + w0 : ℤ) : ℂ) ^ 2 / 5)) =
        -(2 * π * I * τ * (((10 * k + w0 : ℤ) : ℂ) ^ 2 / 10)) := by ring
    rw [e4]; ring
  simp only [Function.comp_apply, hodd, tsum_zero, add_zero, hev, tsum_mul_left, G10]
  ring

/-! ### The cancellation -/

/-- `Û_u = θ₃·Θ̂_u`. -/
def Uhat (u : ℤ) (τ : ℂ) : ℂ := th3 τ * Th5hat u τ

/-- `U_u = θ₃·Θ_u`. -/
def Uhol (u : ℤ) (τ : ℂ) : ℂ := th3 τ * Th5hol u τ

/-- `L̂ = ½(Û_u(τ/2) + e(−ε/10)Û_u((τ+1)/2))`, the even part of `Û_u`. -/
def Lhat (u ε : ℤ) (τ : ℂ) : ℂ :=
  (Uhat u (τ / 2) + cexp (-(2 * π * I * (ε : ℂ) / 10)) * Uhat u ((τ + 1) / 2)) / 2

/-- `L = ½(U_u(τ/2) + e(−ε/10)U_u((τ+1)/2))`. -/
def Lhol (u ε : ℤ) (τ : ℂ) : ℂ :=
  (Uhol u (τ / 2) + cexp (-(2 * π * I * (ε : ℂ) / 10)) * Uhol u ((τ + 1) / 2)) / 2

/-- `R̂ = θ₄·F̂_{u′}`. -/
def Rhat (u : ℤ) (τ : ℂ) : ℂ := th4 τ * F10hat u τ

/-- `R = θ₄·F_{u′}`. -/
def Rhol (u : ℤ) (τ : ℂ) : ℂ := th4 τ * F10hol u τ

lemma Lhat_sub {u ε w0 : ℤ} (hsh : ∀ τ : ℂ, 0 < τ.im → Th5hat u τ - Th5hol u τ = th4 τ * H5 w0 τ)
    (h : 10 ∣ w0 ^ 2 + ε) (τ : ℂ) (hτ : 0 < τ.im) :
    Lhat u ε τ - Lhol u ε τ = th4 τ ^ 2 * G10 w0 τ := by
  have h2 : 0 < (τ / 2).im := by simp; linarith
  have h2' : 0 < ((τ + 1) / 2).im := by simp; linarith
  have a1 : Uhat u (τ / 2) - Uhol u (τ / 2) = th4 τ ^ 2 * H5 w0 (τ / 2) := by
    rw [Uhat, Uhol, ← mul_sub, hsh _ h2, ← mul_assoc, th3_mul_th4 _ h2,
      show 2 * (τ / 2) = τ by ring]
  have a2 : Uhat u ((τ + 1) / 2) - Uhol u ((τ + 1) / 2) =
      th4 τ ^ 2 * H5 w0 ((τ + 1) / 2) := by
    rw [Uhat, Uhol, ← mul_sub, hsh _ h2', ← mul_assoc, th3_mul_th4 _ h2',
      show 2 * ((τ + 1) / 2) = τ + 1 by ring, th4_add_one]
  rw [← H5_dissect h τ hτ, Lhat, Lhol]
  linear_combination (1 / 2 : ℂ) * a1 + (cexp (-(2 * π * I * (ε : ℂ) / 10)) / 2) * a2

/-- **Shadow cancellation for `φ`** (v247 Theorem 269, Step 2): for `τ ∈ ℍ`,
`L̂_φ(τ) − R̂_φ(τ) = L_φ(τ) − R_φ(τ)`, where `L̂_φ = ½(θ₃Θ̂₂(τ/2) + e(−1/10)θ₃Θ̂₂((τ+1)/2))` is the
even part of `θ₃θ₄φ̂₁₀ = θ₄(2τ)²φ̂₁₀` and `R̂_φ = θ₄F̂₁` is `θ₄` times the completed `ℚ(√10)` side;
both non-holomorphic parts are `θ₄(τ)²G₃(τ)`. -/
theorem shadow_cancel_phi (τ : ℂ) (hτ : 0 < τ.im) :
    Lhat 2 1 τ - Rhat 1 τ = Lhol 2 1 τ - Rhol 1 τ := by
  have h1 := Lhat_sub (u := 2) (ε := 1) (w0 := 3) shadowFive_phi (by norm_num) τ hτ
  have h2 : Rhat 1 τ - Rhol 1 τ = th4 τ ^ 2 * G10 3 τ := by
    rw [Rhat, Rhol, ← mul_sub, shadowTen_phi τ hτ]; ring
  linear_combination h1 - h2

/-- **Shadow cancellation for `ψ`** (v247 Theorem 269, Step 2): `L̂_ψ − R̂_ψ = L_ψ − R_ψ` with
`L̂_ψ = ½(θ₃Θ̂₄(τ/2) + e(1/10)θ₃Θ̂₄((τ+1)/2))` and `R̂_ψ = θ₄F̂₋₃`; both non-holomorphic parts are
`θ₄(τ)²G₁(τ)`. -/
theorem shadow_cancel_psi (τ : ℂ) (hτ : 0 < τ.im) :
    Lhat 4 (-1) τ - Rhat (-3) τ = Lhol 4 (-1) τ - Rhol (-3) τ := by
  have h1 := Lhat_sub (u := 4) (ε := -1) (w0 := 1) shadowFive_psi (by norm_num) τ hτ
  have h2 : Rhat (-3) τ - Rhol (-3) τ = th4 τ ^ 2 * G10 1 τ := by
    rw [Rhat, Rhol, ← mul_sub, shadowTen_psi τ hτ]; ring
  linear_combination h1 - h2

end QSeries.Indefinite
