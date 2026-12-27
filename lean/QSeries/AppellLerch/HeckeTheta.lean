module

public import QSeries.AppellLerch.HeckeG
import Mathlib.Tactic

/-!
# The theta part `θ_{n,p}(x, y, q)` of Hickerson–Mortenson's Theorem 0.3 and its functional
equation

For `n = 2h + 1` odd, `p ≥ 1`, `b = n + p`, `D = p(2n + p)`, `e = p(n + p)/2 = ph + p(p+1)/2`,
Hickerson and Mortenson (*Hecke-type double sums, Appell–Lerch sums, and mock theta functions,
I*, Proc. LMS 109 (2014), Theorem 0.3) define `θ_{n,p}(x, y, q) = Σ_{r,s=0}^{p−1} T_{r,s}` with

`T_{r,s} = q^{n·C(R) + b·RS + n·C(S)} (−x)^R (−y)^S J³_{pD} j(−q^{np(s−r)}xⁿ/yⁿ; q^{np²})
  j(q^{D(r+s)+2e}x^p y^p; q^{pD})
  / (j(q^{Dr+e}(−y)^b/(−x)ⁿ; q^{pD}) j(q^{Ds+e}(−x)^b/(−y)ⁿ; q^{pD}))`,

`R = r − h`, `S = s + h + 1`, `C(k) = k(k−1)/2` (`heckeThetaT`, defined for all `r, s ∈ ℤ`,
written with `(−x)`, `(−y)`; `heckeTheta`). For `0 < ‖q‖ < 1`, `x, y ≠ 0`:

* `heckeThetaT_add_left`, `heckeThetaT_add_right`: `T_{r+p,s} = T_{r,s} = T_{r,s+p}`;
* `heckeThetaT_shift_x`: `T_{r,s}(q^D x) = κ·T_{r−n,s+n}(x)`,
  `κ = q^{n(np + p(p+1)/2)}(−x)ⁿ(−y)^{−b}`;
* `heckeTheta_shift_x`: **H–M Lemma 5.9**, `θ_{n,p}(q^D x, y, q) = κ·θ_{n,p}(x, y, q)` — the
  same multiplier as in the functional equation of `f_{n,b,n}` (`heckeK`, `heckeK_eq_thetaK`).

Monomial identities are checked by writing `q = e^τ`, `−x = e^ξ`, `−y = e^η` (`ht_mono`).
Not covered here: the poles of `θ_{n,p}` (H–M Lemma 5.10) and Theorem 0.3 itself; `n` even.
-/

@[expose] public section

namespace QSeries.AppellLerch

open QSeries.Identities Finset Complex

noncomputable section

/-- `D = p(2n + p)` for `n = 2h + 1`. -/
def heckeThD (h p : ℤ) : ℤ := p * (2 * (2 * h + 1) + p)

/-- `e = p(n + p)/2 = ph + p(p + 1)/2` for `n = 2h + 1`. -/
def heckeThE (h p : ℤ) : ℤ := p * h + zChoose2 (p + 1)

/-- The term `T_{r,s}` of `θ_{n,p}`, `n = 2h + 1`. -/
def heckeThetaT (h p : ℤ) (x y q : ℂ) (r s : ℤ) : ℂ :=
  q ^ ((2 * h + 1) * zChoose2 (r - h) + (2 * h + 1 + p) * ((r - h) * (s + h + 1)) +
      (2 * h + 1) * zChoose2 (s + h + 1)) * (-x) ^ (r - h) * (-y) ^ (s + h + 1) *
    qPochhammerInf (q ^ (p * heckeThD h p)) (q ^ (p * heckeThD h p)) ^ 3 *
    jTheta (q ^ ((2 * h + 1) * p ^ 2))
      (q ^ ((2 * h + 1) * p * (s - r)) * (-((-x) ^ (2 * h + 1) / (-y) ^ (2 * h + 1)))) *
    jTheta (q ^ (p * heckeThD h p))
      (q ^ (heckeThD h p * (r + s) + 2 * heckeThE h p) * ((-x) ^ p * (-y) ^ p)) /
    (jTheta (q ^ (p * heckeThD h p))
        (q ^ (heckeThD h p * r + heckeThE h p) * ((-y) ^ (2 * h + 1 + p) / (-x) ^ (2 * h + 1))) *
      jTheta (q ^ (p * heckeThD h p))
        (q ^ (heckeThD h p * s + heckeThE h p) * ((-x) ^ (2 * h + 1 + p) / (-y) ^ (2 * h + 1))))

/-- Hickerson–Mortenson's `θ_{n,p}(x, y, q) = Σ_{r,s=0}^{p−1} T_{r,s}`, `n = 2h + 1`. -/
def heckeTheta (h p : ℤ) (x y q : ℂ) : ℂ :=
  ∑ r ∈ range p.toNat, ∑ s ∈ range p.toNat, heckeThetaT h p x y q r s

/-- The multiplier `κ = q^{n(np + p(p+1)/2)}(−x)ⁿ(−y)^{−(n+p)}` of `θ_{n,p}`. -/
def heckeThetaK (h p : ℤ) (x y q : ℂ) : ℂ :=
  q ^ ((2 * h + 1) * ((2 * h + 1) * p + zChoose2 (p + 1))) * (-x) ^ (2 * h + 1) *
    (-y) ^ (-(2 * h + 1 + p))

/-! ### Tools -/

theorem ht_exp_mul_exp_mul (a b c : ℂ) : exp a * (exp b * c) = exp (a + b) * c := by
  rw [← mul_assoc, ← exp_add]

theorem ht_zc2_cast (k : ℤ) : ((zChoose2 k : ℤ) : ℂ) = (k : ℂ) * ((k : ℂ) - 1) / 2 := by
  have h := zChoose2_mul_two k
  have h2 : ((zChoose2 k * 2 : ℤ) : ℂ) = ((k * (k - 1) : ℤ) : ℂ) := by rw [h]
  push_cast at h2
  linear_combination h2 / 2

theorem ht_exists_exp {z : ℂ} (hz : z ≠ 0) : ∃ τ : ℂ, z = exp τ := ⟨log z, (exp_log hz).symm⟩

/-- Normalises an identity between signed monomials `±∏ exp(·)^(·)` and compares exponents. -/
macro "ht_mono" : tactic => `(tactic| (
  simp only [div_eq_mul_inv, mul_inv, inv_neg, mul_zpow, inv_zpow', neg_mul, mul_neg, neg_neg,
    ← exp_neg, ← exp_int_mul, inv_one, one_mul, mul_one, mul_assoc, ht_exp_mul_exp_mul,
    ← exp_add, heckeThD, heckeThE]
  try rw [neg_inj]
  congr 1
  push_cast [ht_zc2_cast]
  ring))

/-- `exp L = exp L'` when `L − L'` is an integer multiple of a period `Δ` (`exp Δ = 1`). -/
theorem ht_exp_eq_of {Δ L L' : ℂ} (hΔ : exp Δ = 1) (c : ℤ) (h : L = L' + c * Δ) :
    exp L = exp L' := by
  rw [h, exp_add, exp_int_mul, hΔ, one_zpow, mul_one]

/-- `exp L = exp L'` when `L − L' = c₁Δ₁ + c₂Δ₂` with periods `exp Δᵢ = 1`. -/
theorem ht_exp_eq_of₂ {Δ₁ Δ₂ L L' : ℂ} (h₁ : exp Δ₁ = 1) (h₂ : exp Δ₂ = 1) (c₁ c₂ : ℤ)
    (h : L = L' + c₁ * Δ₁ + c₂ * Δ₂) : exp L = exp L' := by
  rw [h, exp_add, exp_add, exp_int_mul, exp_int_mul, h₁, h₂, one_zpow, one_zpow, mul_one,
    mul_one]

/-- `j(q/z; q) = j(z; q)`. -/
theorem jTheta_q_div {q z : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hz : z ≠ 0) :
    jTheta q (q / z) = jTheta q z := by
  rw [div_eq_mul_inv, jTheta_mul_q hq0 hq (inv_ne_zero hz), jTheta_inv hq hz]
  field_simp

/-- The normalisation step of `ht_mono`. -/
macro "ht_simp" : tactic => `(tactic| (
  simp only [div_eq_mul_inv, mul_inv, inv_neg, mul_zpow, inv_zpow', neg_mul, mul_neg, neg_neg,
    ← exp_neg, ← exp_int_mul, inv_one, one_mul, mul_one, mul_assoc, ht_exp_mul_exp_mul,
    ← exp_add, heckeThD, heckeThE]))

/-- `ht_mono` up to an integer multiple `c` of a period `Δ` with `hΔ : exp Δ = 1`. -/
macro "ht_mono_with " hΔ:term:max c:term:max : tactic => `(tactic| (
  ht_simp
  try rw [neg_inj]
  refine ht_exp_eq_of $hΔ $c ?_
  push_cast [ht_zc2_cast]
  ring))

/-- The finishing step with a sign `hπ : −1 = exp π'` and two periods. -/
macro "ht_fin " hπ:term:max hΔ₁:term:max hΔ₂:term:max c₁:term:max c₂:term:max : tactic =>
  `(tactic| (
  ht_simp
  try rw [neg_inj]
  try rw [neg_eq_neg_one_mul (cexp _), $hπ:term, ← exp_add]
  try rw [neg_eq_neg_one_mul (cexp _), $hπ:term, ← exp_add]
  refine ht_exp_eq_of₂ $hΔ₁ $hΔ₂ $c₁ $c₂ ?_
  push_cast [ht_zc2_cast, heckeThD, heckeThE]
  ring))

theorem ht_norm_zpow_lt_one {q : ℂ} (hq : ‖q‖ < 1) {m : ℤ} (hm : 1 ≤ m) : ‖q ^ m‖ < 1 :=
  heckeNorm_zpow_lt_one hq hm

/-- `j(q^{m+E}W; q^m) = −(q^E W)⁻¹·j(q^E W; q^m)`. -/
theorem jTheta_shift_one {q W : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {m : ℤ} (hm : 1 ≤ m) (E : ℤ)
    (hW : W ≠ 0) :
    jTheta (q ^ m) (q ^ (m + E) * W) = -(q ^ E * W)⁻¹ * jTheta (q ^ m) (q ^ E * W) := by
  have h := jTheta_zpow_mul (zpow_ne_zero m hq0) (ht_norm_zpow_lt_one hq hm)
    (mul_ne_zero (zpow_ne_zero E hq0) hW) 1
  rw [zpow_one, ← mul_assoc, ← zpow_add₀ hq0] at h
  rw [h, show zChoose2 1 = 0 by decide]
  simp

/-- `j(q^{−m+E}W; q^m) = −q^{−m}(q^E W)·j(q^E W; q^m)`. -/
theorem jTheta_shift_neg_one {q W : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {m : ℤ} (hm : 1 ≤ m)
    (E : ℤ) (hW : W ≠ 0) :
    jTheta (q ^ m) (q ^ (-m + E) * W) = -(q ^ (-m) * (q ^ E * W)) * jTheta (q ^ m) (q ^ E * W) := by
  have h := jTheta_zpow_mul (zpow_ne_zero m hq0) (ht_norm_zpow_lt_one hq hm)
    (mul_ne_zero (zpow_ne_zero E hq0) hW) (-1)
  rw [← zpow_mul, mul_neg_one, ← mul_assoc, ← zpow_add₀ hq0] at h
  rw [h, show zChoose2 (-1) = 1 by decide, ← zpow_mul, neg_neg, zpow_one, mul_neg_one,
    zpow_neg_one]
  simp

/-- The bookkeeping step: rewriting the four theta functions of a term by monomial factors. -/
theorem ht_aux {M M' K A c₁ c₂ c₃ c₄ J₁ J₂ J₃ J₄ J₁' J₂' J₃' J₄' : ℂ} (h₁ : J₁' = c₁ * J₁)
    (h₂ : J₂' = c₂ * J₂) (h₃ : J₃' = c₃ * J₃) (h₄ : J₄' = c₄ * J₄) (hc₃ : c₃ ≠ 0) (hc₄ : c₄ ≠ 0)
    (h : M * c₁ * c₂ = K * M' * c₃ * c₄) :
    M * A * J₁' * J₂' / (J₃' * J₄') = K * (M' * A * J₁ * J₂ / (J₃ * J₄)) := by
  subst h₁ h₂ h₃ h₄
  by_cases hJ : J₃ * J₄ = 0
  · rw [show c₃ * J₃ * (c₄ * J₄) = c₃ * c₄ * (J₃ * J₄) by ring, hJ]; simp
  · have h3 : J₃ ≠ 0 := left_ne_zero_of_mul hJ
    have h4 : J₄ ≠ 0 := right_ne_zero_of_mul hJ
    calc M * A * (c₁ * J₁) * (c₂ * J₂) / (c₃ * J₃ * (c₄ * J₄))
        = (M * c₁ * c₂) * (A * J₁ * J₂) / (c₃ * c₄ * (J₃ * J₄)) := by ring
      _ = (K * M' * c₃ * c₄) * (A * J₁ * J₂) / (c₃ * c₄ * (J₃ * J₄)) := by rw [h]
      _ = K * (M' * A * J₁ * J₂ / (J₃ * J₄)) := by field_simp

/-- A sum of a `p`-periodic function over a full period is invariant under translation. -/
theorem ht_sum_periodic {f : ℤ → ℂ} {p : ℤ} (hp : 0 ≤ p) (hf : ∀ r, f (r + p) = f r) (c : ℤ) :
    ∑ r ∈ range p.toNat, f (r + c) = ∑ r ∈ range p.toNat, f r := by
  have hpn : ((p.toNat : ℕ) : ℤ) = p := Int.toNat_of_nonneg hp
  have step : ∀ c : ℤ, ∑ r ∈ range p.toNat, f (r + (c + 1)) = ∑ r ∈ range p.toNat, f (r + c) := by
    intro c
    have h1 := sum_range_succ (fun r : ℕ ↦ f (r + c)) p.toNat
    have h2 := sum_range_succ' (fun r : ℕ ↦ f (r + c)) p.toNat
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, hpn] at h1 h2
    have e : ∀ r : ℕ, f ((r : ℤ) + (c + 1)) = f ((r : ℤ) + 1 + c) := fun r ↦ by ring_nf
    simp only [e]
    have h3 := hf c
    rw [add_comm c p] at h3
    linear_combination h1 - h2 + h3
  induction c using Int.induction_on with
  | zero => simp
  | succ c ih => rw [step, ih]
  | pred c ih =>
    have := step (-(c : ℤ) - 1)
    rw [show -(c : ℤ) - 1 + 1 = -c by ring] at this
    rw [← this, ih]

/-! ### Periodicity and the shift -/

variable {h p : ℤ} {x y q : ℂ}

lemma ht_D_pos (hh : 0 ≤ h) (hp : 1 ≤ p) : 1 ≤ heckeThD h p := by
  unfold heckeThD; nlinarith

/-- `T_{r+p,s} = T_{r,s}`. -/
theorem heckeThetaT_add_left (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 0 ≤ h) (hp : 1 ≤ p) (hx : x ≠ 0)
    (hy : y ≠ 0) (r s : ℤ) : heckeThetaT h p x y q (r + p) s = heckeThetaT h p x y q r s := by
  have hX : -x ≠ 0 := neg_ne_zero.mpr hx
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  have hD := ht_D_pos hh hp
  have hm1 : 1 ≤ (2 * h + 1) * p ^ 2 := by nlinarith
  have hm2 : 1 ≤ p * heckeThD h p := by nlinarith
  have hW1 : -((-x) ^ (2 * h + 1) / (-y) ^ (2 * h + 1)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (zpow_ne_zero _ hX) (zpow_ne_zero _ hY))
  have hW2 : (-x) ^ p * (-y) ^ p ≠ 0 := mul_ne_zero (zpow_ne_zero _ hX) (zpow_ne_zero _ hY)
  have hW3 : (-y) ^ (2 * h + 1 + p) / (-x) ^ (2 * h + 1) ≠ 0 :=
    div_ne_zero (zpow_ne_zero _ hY) (zpow_ne_zero _ hX)
  have hW4 : (-x) ^ (2 * h + 1 + p) / (-y) ^ (2 * h + 1) ≠ 0 :=
    div_ne_zero (zpow_ne_zero _ hX) (zpow_ne_zero _ hY)
  unfold heckeThetaT
  rw [show (2 * h + 1) * p * (s - (r + p)) = -((2 * h + 1) * p ^ 2) + (2 * h + 1) * p * (s - r) by
      ring,
    show heckeThD h p * (r + p + s) + 2 * heckeThE h p =
      p * heckeThD h p + (heckeThD h p * (r + s) + 2 * heckeThE h p) by ring,
    show heckeThD h p * (r + p) + heckeThE h p =
      p * heckeThD h p + (heckeThD h p * r + heckeThE h p) by ring]
  refine (ht_aux (K := 1) (jTheta_shift_neg_one hq0 hq hm1 _ hW1)
    (jTheta_shift_one hq0 hq hm2 _ hW2) (jTheta_shift_one hq0 hq hm2 _ hW3) (one_mul _).symm
    (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero (zpow_ne_zero _ hq0) hW3))) one_ne_zero
    ?_).trans (one_mul _)
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨ξ, hξ⟩ := ht_exists_exp hX
  obtain ⟨η, hη⟩ := ht_exists_exp hY
  rw [hξ, hη]
  ht_mono

/-- `T_{r,s+p} = T_{r,s}`. -/
theorem heckeThetaT_add_right (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 0 ≤ h) (hp : 1 ≤ p)
    (hx : x ≠ 0) (hy : y ≠ 0) (r s : ℤ) :
    heckeThetaT h p x y q r (s + p) = heckeThetaT h p x y q r s := by
  have hX : -x ≠ 0 := neg_ne_zero.mpr hx
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  have hD := ht_D_pos hh hp
  have hm1 : 1 ≤ (2 * h + 1) * p ^ 2 := by nlinarith
  have hm2 : 1 ≤ p * heckeThD h p := by nlinarith
  have hW1 : -((-x) ^ (2 * h + 1) / (-y) ^ (2 * h + 1)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (zpow_ne_zero _ hX) (zpow_ne_zero _ hY))
  have hW2 : (-x) ^ p * (-y) ^ p ≠ 0 := mul_ne_zero (zpow_ne_zero _ hX) (zpow_ne_zero _ hY)
  have hW4 : (-x) ^ (2 * h + 1 + p) / (-y) ^ (2 * h + 1) ≠ 0 :=
    div_ne_zero (zpow_ne_zero _ hX) (zpow_ne_zero _ hY)
  unfold heckeThetaT
  rw [show (2 * h + 1) * p * (s + p - r) = (2 * h + 1) * p ^ 2 + (2 * h + 1) * p * (s - r) by
      ring,
    show heckeThD h p * (r + (s + p)) + 2 * heckeThE h p =
      p * heckeThD h p + (heckeThD h p * (r + s) + 2 * heckeThE h p) by ring,
    show heckeThD h p * (s + p) + heckeThE h p =
      p * heckeThD h p + (heckeThD h p * s + heckeThE h p) by ring]
  refine (ht_aux (K := 1) (jTheta_shift_one hq0 hq hm1 _ hW1) (jTheta_shift_one hq0 hq hm2 _ hW2)
    (one_mul _).symm (jTheta_shift_one hq0 hq hm2 _ hW4) one_ne_zero
    (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero (zpow_ne_zero _ hq0) hW4))) ?_).trans (one_mul _)
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨ξ, hξ⟩ := ht_exists_exp hX
  obtain ⟨η, hη⟩ := ht_exists_exp hY
  rw [hξ, hη]
  ht_mono

section shift

variable {X Y : ℂ}

lemma ht_e1 (hq0 : q ≠ 0) (hX : X ≠ 0) (hY : Y ≠ 0) (r s : ℤ) :
    q ^ ((2 * h + 1) * p * (s - r)) *
        -((q ^ heckeThD h p * X) ^ (2 * h + 1) / Y ^ (2 * h + 1)) =
      q ^ ((2 * h + 1) * p ^ 2 + (2 * h + 1) * p * (s + (2 * h + 1) - (r - (2 * h + 1)))) *
        -(X ^ (2 * h + 1) / Y ^ (2 * h + 1)) := by
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨ξ, rfl⟩ := ht_exists_exp hX
  obtain ⟨η, rfl⟩ := ht_exists_exp hY
  ht_mono

lemma ht_e2 (hq0 : q ≠ 0) (hX : X ≠ 0) (hY : Y ≠ 0) (r s : ℤ) :
    q ^ (heckeThD h p * (r + s) + 2 * heckeThE h p) * ((q ^ heckeThD h p * X) ^ p * Y ^ p) =
      q ^ (p * heckeThD h p + (heckeThD h p * (r - (2 * h + 1) + (s + (2 * h + 1))) +
        2 * heckeThE h p)) * (X ^ p * Y ^ p) := by
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨ξ, rfl⟩ := ht_exists_exp hX
  obtain ⟨η, rfl⟩ := ht_exists_exp hY
  ht_mono

lemma ht_e3 (hq0 : q ≠ 0) (hX : X ≠ 0) (hY : Y ≠ 0) (r : ℤ) :
    q ^ (heckeThD h p * r + heckeThE h p) *
        (Y ^ (2 * h + 1 + p) / (q ^ heckeThD h p * X) ^ (2 * h + 1)) =
      q ^ (heckeThD h p * (r - (2 * h + 1)) + heckeThE h p) *
        (Y ^ (2 * h + 1 + p) / X ^ (2 * h + 1)) := by
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨ξ, rfl⟩ := ht_exists_exp hX
  obtain ⟨η, rfl⟩ := ht_exists_exp hY
  ht_mono

lemma ht_e4 (hq0 : q ≠ 0) (hX : X ≠ 0) (hY : Y ≠ 0) (s : ℤ) :
    q ^ (heckeThD h p * s + heckeThE h p) *
        ((q ^ heckeThD h p * X) ^ (2 * h + 1 + p) / Y ^ (2 * h + 1)) =
      q ^ (p * heckeThD h p + (heckeThD h p * (s + (2 * h + 1)) + heckeThE h p)) *
        (X ^ (2 * h + 1 + p) / Y ^ (2 * h + 1)) := by
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨ξ, rfl⟩ := ht_exists_exp hX
  obtain ⟨η, rfl⟩ := ht_exists_exp hY
  ht_mono

end shift

/-- **The shift in `x`**: `T_{r,s}(q^D x) = κ·T_{r−n,s+n}(x)`. -/
theorem heckeThetaT_shift_x (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 0 ≤ h) (hp : 1 ≤ p)
    (hx : x ≠ 0) (hy : y ≠ 0) (r s : ℤ) :
    heckeThetaT h p (q ^ heckeThD h p * x) y q r s =
      heckeThetaK h p x y q * heckeThetaT h p x y q (r - (2 * h + 1)) (s + (2 * h + 1)) := by
  have hX : -x ≠ 0 := neg_ne_zero.mpr hx
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  have hD := ht_D_pos hh hp
  have hm1 : 1 ≤ (2 * h + 1) * p ^ 2 := by nlinarith
  have hm2 : 1 ≤ p * heckeThD h p := by nlinarith
  have hW1 : -((-x) ^ (2 * h + 1) / (-y) ^ (2 * h + 1)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (zpow_ne_zero _ hX) (zpow_ne_zero _ hY))
  have hW2 : (-x) ^ p * (-y) ^ p ≠ 0 := mul_ne_zero (zpow_ne_zero _ hX) (zpow_ne_zero _ hY)
  have hW4 : (-x) ^ (2 * h + 1 + p) / (-y) ^ (2 * h + 1) ≠ 0 :=
    div_ne_zero (zpow_ne_zero _ hX) (zpow_ne_zero _ hY)
  unfold heckeThetaT
  rw [show -(q ^ heckeThD h p * x) = q ^ heckeThD h p * -x by ring, ht_e1 hq0 hX hY,
    ht_e2 hq0 hX hY, ht_e3 hq0 hX hY, ht_e4 hq0 hX hY]
  refine ht_aux (jTheta_shift_one hq0 hq hm1 _ hW1) (jTheta_shift_one hq0 hq hm2 _ hW2)
    (one_mul _).symm (jTheta_shift_one hq0 hq hm2 _ hW4) one_ne_zero
    (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero (zpow_ne_zero _ hq0) hW4))) ?_
  unfold heckeThetaK
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨ξ, hξ⟩ := ht_exists_exp hX
  obtain ⟨η, hη⟩ := ht_exists_exp hY
  rw [hξ, hη]
  ht_mono

/-- **H–M Lemma 5.9**: `θ_{n,p}(q^D x, y, q) = κ·θ_{n,p}(x, y, q)`. -/
theorem heckeTheta_shift_x (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 0 ≤ h) (hp : 1 ≤ p)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    heckeTheta h p (q ^ heckeThD h p * x) y q = heckeThetaK h p x y q * heckeTheta h p x y q := by
  unfold heckeTheta
  simp only [heckeThetaT_shift_x hq0 hq hh hp hx hy, ← mul_sum]
  congr 1
  have h1 : ∀ r : ℤ, ∑ s ∈ range p.toNat, heckeThetaT h p x y q r ((s : ℤ) + (2 * h + 1)) =
      ∑ s ∈ range p.toNat, heckeThetaT h p x y q r s := fun r ↦
    ht_sum_periodic (f := fun s ↦ heckeThetaT h p x y q r s) (by omega)
      (heckeThetaT_add_right hq0 hq hh hp hx hy r) _
  simp only [h1, sub_eq_add_neg]
  exact ht_sum_periodic (f := fun r ↦ ∑ s ∈ range p.toNat, heckeThetaT h p x y q r s)
    (by omega) (fun r ↦ by simp only [heckeThetaT_add_left hq0 hq hh hp hx hy]) _

/-- The multiplier of `f_{n,n+p,n}` is that of `θ_{n,p}`. -/
theorem heckeK_eq_thetaK (hq0 : q ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    heckeK (2 * h + 1) (2 * h + 1 + p) (2 * h + 1) x y q = heckeThetaK h p x y q := by
  have hX : -x ≠ 0 := neg_ne_zero.mpr hx
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  unfold heckeK heckeThetaK
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨ξ, hξ⟩ := ht_exists_exp hX
  obtain ⟨η, hη⟩ := ht_exists_exp hY
  rw [hξ, hη]
  ht_mono

end

end QSeries.AppellLerch
