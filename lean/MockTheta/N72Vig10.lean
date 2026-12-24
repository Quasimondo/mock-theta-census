module

public import MockTheta.N72Vig15
public import QSeries.ClassNumber.ScaledTheta
import Mathlib.Tactic

/-!
# The Vignéras route to v247 Theorem 270 (1): cancelling the non-holomorphic part of `θ₂(20τ)Ĥ(2τ)`

Scope: the `ℚ(√10)` instance of the weight-2 completed indefinite theta series of
`QSeries.IndefTwo` which cancels the non-holomorphic part of `θ₂(20τ)·Ĥ(2τ)` exactly (replacing the
holomorphic projection of the text), the `q`-expansion of the resulting holomorphic function, and
the identification of its indefinite-theta coefficients on `D ≡ 3 (mod 8)` with the Pell sum of
Theorem 270 (1). Here `θ₂(20τ) = Σ_{j odd} q^{5j²} = θ(5τ) − θ(20τ)` (`n72_taTh`).

The lattice is `r = (y, x) ∈ ℤ²` with `Q(r) = 5y² − 2x²` (`N₁ = 10`, `N₂ = 4`); the condition
`y` odd is `(1 − (−1)^y)/2`, the difference of the characteristics `b = 0` and `b = (1/20, 0)`
(`twistV 10 4 e 0`, `e = 0, 1`). The cone is `c₁ = (0, 1)` (`B(c₁, r) = −4x`),
`c₂ = εc₁ = (12, 19)` (`B(c₂, r) = 120y − 76x`, `ε = 19 + 6√10` acting as
`f(r) = (19r₁ + 12r₂, 30r₁ + 19r₂)`), and the linear factor is `B(r, w) = 190y − 120x` for
`w = (19, 30)`; with `g = f⁻¹`, `g(w) = (1, 0)`, so the correction series of `c₂` vanishes
(`n72_taCorr2`), while that of `c₁` is `30·T₀·U₂^{(4)}(0, 0; τ)` (`n72_taCorr1`). The
non-holomorphic part of `Ĥ(2τ)` is `U₂^{(4)}(0, 0; τ)/16` (`unaryU2_two_mul`). Hence, with
`N̂ = (N̂₀ − N̂₁)/2` (`n72_taN`):

* `n72_ta_cancel`: `θ₂(20τ)Ĥ(2τ) − N̂(τ)/480 = θ₂(20τ)·Σ H(n)q^{2n} − (holomorphic part)/480`;
* `n72_ta_hasSum`: this is `Σ_D (A(D) − C(D)/480) q^D` with
  `A(D) = Σ_{j odd, 5j² ≤ D, D − 5j² even} H((D − 5j²)/2)` (`n72_taA`) and
  `C(D) = Σ_{5y² − 2x² = D, y odd} (sgn(−4x) − sgn(120y − 76x))(190y − 120x)` (`n72_taC`);
* `n72_taC_eq`: for `D ≡ 3 (mod 8)`, `C(D) = −160·Σ_{𝓟(D)} (5j − 3m)`, with
  `𝓟(D) = {5j² − 2m² = D, j > 0 odd, 0 < 2m < 3j}` (`n25_e_pell`).

The cone sum: the points with `y > 0` odd, `0 < x < 30y/19` are those of `𝓟(D)` (`2x < 3y`) and
their images under the involution `(y, x) ↦ ε(y, −x) = (19y − 12x, 30y − 19x)`, which maps the
weight `19y − 12x` to `y`.
-/

@[expose] public section

noncomputable section

open Complex Real Finset
open QSeries.IndefTwo QSeries.Indefinite QSeries.ClassNumber MockTheta.N25

namespace MockTheta.N72

/-! ## The instance -/

/-- The linear factor `w = (19, 30)`: `B(r, w) = 190y − 120x`. -/
def n72_taw : ℝ × ℝ := (19, 30)

/-- `c₂ = εc₁ = (12, 19)`. -/
def n72_tac2 : ℝ × ℝ := (12, 19)

/-- `N̂_e(τ) = Θ̂^{c₁,c₂}_{w; 0, (e/20, 0)}(τ)` for `Q = 5y² − 2x²`. -/
def n72_taNe (e : ℤ) (τ : ℂ) : ℂ := thetaHatLin 10 4 n72_taw n72_vc1 n72_tac2 0 (twistV 10 4 e 0) τ

/-- Its holomorphic part. -/
def n72_taHole (e : ℤ) (τ : ℂ) : ℂ :=
  thetaHolLin 10 4 n72_taw n72_vc1 n72_tac2 0 (twistV 10 4 e 0) τ

/-- `N̂ = (N̂₀ − N̂₁)/2`, the sum over `y` odd. -/
def n72_taN (τ : ℂ) : ℂ := (n72_taNe 0 τ - n72_taNe 1 τ) / 2

/-- The holomorphic part of `N̂`. -/
def n72_taHol (τ : ℂ) : ℂ := (n72_taHole 0 τ - n72_taHole 1 τ) / 2

/-- `θ₂(20τ) = Σ_{j odd} q^{5j²} = θ(5τ) − θ(20τ)`. -/
def n72_taTh (τ : ℂ) : ℂ := th3 (5 * τ) - th3 (20 * τ)

lemma n72_tac2_negCone : NegCone 10 4 n72_tac2 := by
  constructor <;> norm_num [n72_tac2, Qf]

lemma n72_tac1_negCone : NegCone 10 4 n72_vc1 := by
  constructor <;> norm_num [n72_vc1, Qf]

/-- The isometry `ε`. -/
def n72_taf (r : ℝ × ℝ) : ℝ × ℝ := (19 * r.1 + 12 * r.2, 30 * r.1 + 19 * r.2)

/-- Its adjoint `g = ε⁻¹`. -/
def n72_tag (s : ℝ × ℝ) : ℝ × ℝ := (19 * s.1 - 12 * s.2, -30 * s.1 + 19 * s.2)

/-- `ε` on `ℤ²`. -/
def n72_tafZ : ℤ × ℤ ≃ ℤ × ℤ where
  toFun n := (19 * n.1 + 12 * n.2, 30 * n.1 + 19 * n.2)
  invFun m := (19 * m.1 - 12 * m.2, -30 * m.1 + 19 * m.2)
  left_inv n := by ext <;> simp <;> ring
  right_inv m := by ext <;> simp <;> ring

lemma n72_twistV_fst (e : ℤ) : (twistV 10 4 e 0).1 = (e : ℝ) / 20 := by
  simp only [twistV]; norm_num

/-- **The correction series of `c₁`**: `Σ_{c₁} = 30·T₀(0, e/20)·U₂^{(4)}(0, 0; τ)`. -/
theorem n72_taCorr1 (e : ℤ) (τ : ℂ) (hτ : 0 < τ.im) :
    thetaCorrLin 10 4 n72_taw n72_vc1 0 (twistV 10 4 e 0) τ =
      30 * (unaryT0 10 0 ((e : ℝ) / 20) τ * unaryU2 4 0 0 τ) := by
  have h := thetaCorrLin_factor_even (N1 := 10) (N2 := 4) (by norm_num) (by norm_num)
    (κ := 1) one_pos n72_taw 0 (twistV 10 4 e 0) τ hτ ⟨0, by simp⟩
    ⟨e, by rw [n72_twistV_fst]; ring⟩ ⟨0, by simp⟩
  rw [n72_vc1, h, n72_twistV_fst]
  simp only [twistV, n72_taw, Prod.fst_zero, Prod.snd_zero]
  norm_num

/-- **The correction series of `c₂ = εc₁` vanishes**: `Σ_{εc₁; w} = Σ_{c₁; g(w)}` with
`g(w) = (1, 0)`. -/
theorem n72_taCorr2 (e : ℤ) (τ : ℂ) (hτ : 0 < τ.im) :
    thetaCorrLin 10 4 n72_taw n72_tac2 0 (twistV 10 4 e 0) τ = 0 := by
  have hiso : ∀ r s, Bf 10 4 (n72_taf r) (n72_taf s) = Bf 10 4 r s := fun r s ↦ by
    simp only [Bf, n72_taf]; ring
  have hadj : ∀ r s, Bf 10 4 (n72_taf r) s = Bf 10 4 r (n72_tag s) := fun r s ↦ by
    simp only [Bf, n72_taf, n72_tag]; ring
  have hl : ∀ n, n72_taf (lpt 0 n) = lpt 0 (n72_tafZ n) := fun n ↦ by
    simp only [n72_taf, lpt, n72_tafZ, Equiv.coe_fn_mk, zero_add]
    push_cast; ext <;> ring
  have hc : n72_tac2 = n72_taf n72_vc1 := by
    simp only [n72_tac2, n72_taf, n72_vc1]; ext <;> norm_num
  rw [hc, thetaCorrLin_isometry hiso hadj n72_tafZ hl, n72_vc1,
    thetaCorrLin_factor_even (by norm_num) (by norm_num) one_pos _ _ _ τ hτ ⟨0, by simp⟩
      ⟨19 * e, by simp only [n72_tag, twistV]; push_cast; ring⟩ ⟨0, by simp⟩]
  norm_num [n72_tag, n72_taw]

/-- `N̂_e = (holomorphic part) + 30·T₀(0, e/20)·U₂^{(4)}(0, 0; τ)`. -/
theorem n72_taNe_eq (e : ℤ) (τ : ℂ) (hτ : 0 < τ.im) :
    n72_taNe e τ = n72_taHole e τ + 30 * (unaryT0 10 0 ((e : ℝ) / 20) τ * unaryU2 4 0 0 τ) := by
  rw [n72_taNe, thetaHatLin_eq_hol_add (by norm_num) (by norm_num) n72_tac1_negCone
    n72_tac2_negCone _ _ _ τ hτ, n72_taCorr1 e τ hτ, n72_taCorr2 e τ hτ, n72_taHole]
  ring

/-- `qeU 10 0 (e/20) τ m = (−1)^{em} q^{5m²}`. -/
lemma n72_ta_qeU (e : ℤ) (τ : ℂ) (m : ℤ) :
    qeU 10 0 ((e : ℝ) / 20) τ m = (n72_vchi (e * m) : ℂ) * th3Term (5 * τ) m := by
  rw [qeU, th3Term, ← n72_cexp_pi_int, mul_comm]
  congr 2
  · push_cast; ring
  · push_cast; ring

/-- `(T₀(0, 0) − T₀(0, 1/20))/2 = θ(5τ) − θ(20τ)`. -/
theorem n72_taT0_sub (τ : ℂ) (hτ : 0 < τ.im) :
    (unaryT0 10 0 ((0 : ℤ) / 20 : ℝ) τ - unaryT0 10 0 ((1 : ℤ) / 20 : ℝ) τ) / 2 = n72_taTh τ := by
  have h5 : 0 < (5 * τ).im := by simp; linarith
  have s0 := (summable_norm_qeU (N := 10) (by norm_num) 0 ((0 : ℤ) / 20 : ℝ) τ hτ).of_norm
  have s1 := (summable_norm_qeU (N := 10) (by norm_num) 0 ((1 : ℤ) / 20 : ℝ) τ hτ).of_norm
  have h := (hasSum_th3_odd h5).mul_left 2
  rw [show 4 * (5 * τ) = 20 * τ by ring] at h
  rw [unaryT0, unaryT0, ← s0.tsum_sub s1, n72_taTh]
  have e1 : ∀ m : ℤ, qeU 10 0 ((0 : ℤ) / 20 : ℝ) τ m - qeU 10 0 ((1 : ℤ) / 20 : ℝ) τ m =
      2 * (if m % 2 = 1 then th3Term (5 * τ) m else 0) := fun m ↦ by
    rw [n72_ta_qeU, n72_ta_qeU]
    unfold n72_vchi
    split_ifs <;> first | ring1 | (exfalso; omega)
  rw [tsum_congr e1, h.tsum_eq]
  ring

/-- `N̂ = (holomorphic part) + 30·θ₂(20τ)·U₂^{(4)}(0, 0; τ)`. -/
theorem n72_taN_eq (τ : ℂ) (hτ : 0 < τ.im) :
    n72_taN τ = n72_taHol τ + 30 * (n72_taTh τ * unaryU2 4 0 0 τ) := by
  rw [n72_taN, n72_taNe_eq 0 τ hτ, n72_taNe_eq 1 τ hτ, n72_taHol, ← n72_taT0_sub τ hτ]
  push_cast
  ring

/-- **Exact cancellation of the non-holomorphic parts**:
`θ₂(20τ)Ĥ(2τ) − N̂(τ)/480 = θ₂(20τ)·Σ_{n≥0} H(n)q^{2n} − (holomorphic part of N̂)/480`. -/
theorem n72_ta_cancel (τ : ℂ) (hτ : 0 < τ.im) :
    n72_taTh τ * zagierHat (2 * τ) - n72_taN τ / 480 =
      n72_taTh τ * zagierHol (2 * τ) - n72_taHol τ / 480 := by
  have h2 : 0 < (2 * τ).im := by simp; linarith
  rw [zagierHat_eq h2, unaryU2_two_mul hτ, n72_taN_eq τ hτ]
  ring

/-! ## The `q`-expansion -/

/-- The odd `j` with `5j² ≤ D` and `D − 5j²` even. -/
def n72_taYs (D : ℕ) : Finset ℤ := (Icc (-(D : ℤ)) D).filter fun m ↦
  m % 2 = 1 ∧ 5 * m.natAbs ^ 2 ≤ D ∧ (D - 5 * m.natAbs ^ 2) % 2 = 0

/-- `A(D) = Σ_{j odd, 5j² ≤ D, D − 5j² even} H((D − 5j²)/2)`, the `D`-th coefficient of
`θ₂(20τ)·Σ H(n)q^{2n}`. -/
def n72_taA (D : ℕ) : ℚ := ∑ m ∈ n72_taYs D, hurwitzH ((D - 5 * m.natAbs ^ 2) / 2)

lemma n72_th3Term_natAbs (σ : ℂ) (m : ℤ) :
    th3Term σ m = cexp (2 * π * I * σ * ((m.natAbs ^ 2 : ℕ) : ℂ)) := by
  rw [th3Term, n72_natAbs_sq_cast]

/-- **The `q`-expansion of `θ₂(20τ)·Σ H(n)q^{2n}`**: `Σ_D A(D) q^D`. -/
theorem n72_taTh_hol_hasSum {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun D : ℕ ↦ (n72_taA D : ℂ) * cexp (2 * π * I * τ * D))
      (n72_taTh τ * zagierHol (2 * τ)) := by
  have h5 : 0 < (5 * τ).im := by simp; linarith
  have h2 : 0 < (2 * τ).im := by simp; linarith
  set f : ℤ → ℂ := fun m ↦ if m % 2 = 1 then th3Term (5 * τ) m else 0 with hf
  have hT0 : HasSum f (n72_taTh τ) := by
    have h := hasSum_th3_odd h5
    rw [show 4 * (5 * τ) = 20 * τ by ring] at h
    exact h
  have s1 : Summable fun m ↦ ‖f m‖ := by
    refine (summable_norm_th3Term _ h5).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    simp only [hf]; split_ifs <;> simp
  have s2 := summable_norm_zagierHol h2
  have hp := summable_mul_of_summable_norm s1 s2
  rw [← hT0.tsum_eq, zagierHol, tsum_mul_tsum_of_summable_norm s1 s2]
  let g : ℤ × ℕ → ℕ := fun z ↦ 5 * z.1.natAbs ^ 2 + 2 * z.2
  let T : ℕ → Finset (ℤ × ℕ) := fun D ↦
    (n72_taYs D).image fun m ↦ (m, (D - 5 * m.natAbs ^ 2) / 2)
  have hT : ∀ z : ℤ × ℕ, f z.1 * ((hurwitzH z.2 : ℂ) * cexp (2 * π * I * (2 * τ) * z.2)) ≠ 0 →
      z ∈ T (g z) := fun z hz ↦ by
    have hodd : z.1 % 2 = 1 := by
      by_contra h; apply hz; simp [hf, h]
    simp only [T, g, mem_image, n72_taYs, mem_filter, mem_Icc]
    refine ⟨z.1, ⟨⟨?_, ?_⟩, hodd, by omega, by omega⟩, by ext <;> simp⟩
    · have hk : z.1.natAbs ≤ 5 * z.1.natAbs ^ 2 + 2 * z.2 := by
        nlinarith [Nat.le_self_pow two_ne_zero z.1.natAbs]
      have hk' : (z.1.natAbs : ℤ) ≤ ((5 * z.1.natAbs ^ 2 + 2 * z.2 : ℕ) : ℤ) := by
        exact_mod_cast hk
      rw [Int.natCast_natAbs] at hk'
      exact (abs_le.1 hk').1
    · have hk : z.1.natAbs ≤ 5 * z.1.natAbs ^ 2 + 2 * z.2 := by
        nlinarith [Nat.le_self_pow two_ne_zero z.1.natAbs]
      have hk' : (z.1.natAbs : ℤ) ≤ ((5 * z.1.natAbs ^ 2 + 2 * z.2 : ℕ) : ℤ) := by
        exact_mod_cast hk
      rw [Int.natCast_natAbs] at hk'
      exact (abs_le.1 hk').2
  have hg : ∀ D, ∀ z ∈ T D, g z = D := fun D z hz ↦ by
    simp only [T, mem_image, n72_taYs, mem_filter] at hz
    obtain ⟨m, ⟨-, -, h1, h2⟩, rfl⟩ := hz
    simp only [g]; omega
  convert hasSum_fiber_finset hp.hasSum g T hT hg using 1
  funext D
  rw [sum_image (fun y _ y' _ h ↦ (Prod.ext_iff.1 h).1), n72_taA]
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun m hm ↦ ?_
  simp only [n72_taYs, mem_filter] at hm
  obtain ⟨-, hodd, hle, hev⟩ := hm
  simp only [hf, hodd, ↓reduceIte]
  rw [n72_th3Term_natAbs]
  have hD : ((D : ℕ) : ℂ) =
      5 * ((m.natAbs ^ 2 : ℕ) : ℂ) + 2 * (((D - 5 * m.natAbs ^ 2) / 2 : ℕ) : ℂ) := by
    have : D = 5 * m.natAbs ^ 2 + 2 * ((D - 5 * m.natAbs ^ 2) / 2) := by omega
    conv_lhs => rw [this]
    push_cast; ring
  rw [hD, show 2 * π * I * τ * (5 * ((m.natAbs ^ 2 : ℕ) : ℂ) +
      2 * (((D - 5 * m.natAbs ^ 2) / 2 : ℕ) : ℂ)) =
      2 * π * I * (5 * τ) * ((m.natAbs ^ 2 : ℕ) : ℂ) +
      2 * π * I * (2 * τ) * (((D - 5 * m.natAbs ^ 2) / 2 : ℕ) : ℂ) by ring, Complex.exp_add]
  ring

/-- The weight `(sgn(−4x) − sgn(120y − 76x))(190y − 120x)` of `r = (y, x)` in `N̂_e`. -/
def n72_taW (n : ℤ × ℤ) : ℤ :=
  (Int.sign (-4 * n.2) - Int.sign (120 * n.1 - 76 * n.2)) * (190 * n.1 - 120 * n.2)

/-- The points `(y, x)` of `5y² − 2x² = D` in the box `|y| ≤ 80D`, `|x| ≤ 160D`. -/
def n72_taT (D : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (-(80 * D : ℤ)) (80 * D)) ×ˢ (Icc (-(160 * D : ℤ)) (160 * D))).filter fun n ↦
    5 * n.1 ^ 2 - 2 * n.2 ^ 2 = (D : ℤ)

/-- `C(D) = Σ_{5y² − 2x² = D, y odd} (sgn(−4x) − sgn(120y − 76x))(190y − 120x)`, the `D`-th
coefficient of the holomorphic part of `N̂`. -/
def n72_taC (D : ℕ) : ℤ := ∑ n ∈ n72_taT D, if n.1 % 2 = 1 then n72_taW n else 0

lemma n72_ta_holTerm (e : ℤ) (τ : ℂ) (n : ℤ × ℤ) :
    holLinTerm 10 4 n72_taw n72_vc1 n72_tac2 (twistV 10 4 e 0) τ (lpt 0 n) =
      (n72_taW n : ℂ) * (n72_vchi (e * n.1) : ℂ) *
        cexp (2 * π * I * τ * ((5 * n.1 ^ 2 - 2 * n.2 ^ 2 : ℤ) : ℂ)) := by
  have hr : lpt 0 n = ((n.1 : ℝ), (n.2 : ℝ)) := by simp [lpt]
  have h1 : Bf 10 4 n72_vc1 (lpt 0 n) = ((-4 * n.2 : ℤ) : ℝ) := by
    rw [hr]; simp only [Bf, n72_vc1]; push_cast; ring
  have h2 : Bf 10 4 n72_tac2 (lpt 0 n) = ((120 * n.1 - 76 * n.2 : ℤ) : ℝ) := by
    rw [hr]; simp only [Bf, n72_tac2]; push_cast; ring
  have h3 : Bf 10 4 (lpt 0 n) n72_taw = ((190 * n.1 - 120 * n.2 : ℤ) : ℝ) := by
    rw [hr]; simp only [Bf, n72_taw]; push_cast; ring
  have h4 : Qf 10 4 (lpt 0 n) = ((5 * n.1 ^ 2 - 2 * n.2 ^ 2 : ℤ) : ℝ) := by
    rw [hr]; simp only [Qf]; push_cast; ring
  have h5 : cexp (2 * π * I * Bf 10 4 (lpt 0 n) (twistV 10 4 e 0)) = (n72_vchi (e * n.1) : ℂ) := by
    rw [← n72_cexp_pi_int, hr]; congr 1; simp only [Bf, twistV]; push_cast; ring
  rw [holLinTerm, h1, h2, h3, h4, h5, Real.sign_intCast, Real.sign_intCast, n72_taW]
  push_cast
  ring

lemma n72_ta_sign_cases {x y : ℤ} (h : Int.sign (-4 * x) - Int.sign (120 * y - 76 * x) ≠ 0) :
    (0 < y ∧ 0 ≤ x ∧ 19 * x ≤ 30 * y) ∨ (y < 0 ∧ x ≤ 0 ∧ 30 * y ≤ 19 * x) := by
  rcases n72_sign_tri (-4 * x) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases n72_sign_tri (120 * y - 76 * x) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
    rw [h1, h2] at h <;> omega

/-- A point of nonzero weight lies in the cone `19|x| ≤ 30|y|`, `y ≠ 0`, hence `Q(r) ≥ 1`,
`|y| ≤ 80Q(r)`, `|x| ≤ 160Q(r)`. -/
lemma n72_taW_ne {n : ℤ × ℤ} (h : n72_taW n ≠ 0) :
    1 ≤ 5 * n.1 ^ 2 - 2 * n.2 ^ 2 ∧ -(80 * (5 * n.1 ^ 2 - 2 * n.2 ^ 2)) ≤ n.1 ∧
      n.1 ≤ 80 * (5 * n.1 ^ 2 - 2 * n.2 ^ 2) ∧ -(160 * (5 * n.1 ^ 2 - 2 * n.2 ^ 2)) ≤ n.2 ∧
      n.2 ≤ 160 * (5 * n.1 ^ 2 - 2 * n.2 ^ 2) := by
  have h0 : Int.sign (-4 * n.2) - Int.sign (120 * n.1 - 76 * n.2) ≠ 0 := by
    intro h0; apply h; rw [n72_taW, h0]; ring
  obtain ⟨y, x⟩ := n
  dsimp only at h0 ⊢
  rcases n72_ta_sign_cases h0 with ⟨hy, hx, hxy⟩ | ⟨hy, hx, hxy⟩
  · have hs : (19 * x) ^ 2 ≤ (30 * y) ^ 2 := pow_le_pow_left₀ (by omega) hxy 2
    have ht : y ≤ y ^ 2 := by nlinarith
    have hQ : 5 * y ^ 2 ≤ 361 * (5 * y ^ 2 - 2 * x ^ 2) := by nlinarith
    have hQ1 : 1 ≤ 5 * y ^ 2 - 2 * x ^ 2 := by nlinarith
    refine ⟨hQ1, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · have hs : (19 * x) ^ 2 ≤ (30 * y) ^ 2 := by nlinarith
    have ht : -y ≤ y ^ 2 := by nlinarith
    have hQ : 5 * y ^ 2 ≤ 361 * (5 * y ^ 2 - 2 * x ^ 2) := by nlinarith
    have hQ1 : 1 ≤ 5 * y ^ 2 - 2 * x ^ 2 := by nlinarith
    refine ⟨hQ1, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- **The `q`-expansion of the holomorphic part of `N̂`**: `Σ_D C(D) q^D`. -/
theorem n72_taHol_hasSum {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun D : ℕ ↦ (n72_taC D : ℂ) * cexp (2 * π * I * τ * D)) (n72_taHol τ) := by
  have hs0 := (summable_norm_holLinTerm (N1 := 10) (N2 := 4) (by norm_num) (by norm_num)
    n72_tac1_negCone n72_tac2_negCone n72_taw 0 (twistV 10 4 0 0) τ hτ).of_norm
  have hs1 := (summable_norm_holLinTerm (N1 := 10) (N2 := 4) (by norm_num) (by norm_num)
    n72_tac1_negCone n72_tac2_negCone n72_taw 0 (twistV 10 4 1 0) τ hτ).of_norm
  have hs := (hs0.sub hs1).div_const 2
  rw [n72_taHol, n72_taHole, n72_taHole, thetaHolLin, thetaHolLin, ← hs0.tsum_sub hs1,
    ← tsum_div_const]
  set F : ℤ × ℤ → ℂ := fun n ↦ (if n.1 % 2 = 1 then (n72_taW n : ℂ) else 0) *
    cexp (2 * π * I * τ * ((5 * n.1 ^ 2 - 2 * n.2 ^ 2 : ℤ) : ℂ)) with hF
  have hFe : ∀ n, (holLinTerm 10 4 n72_taw n72_vc1 n72_tac2 (twistV 10 4 0 0) τ (lpt 0 n) -
      holLinTerm 10 4 n72_taw n72_vc1 n72_tac2 (twistV 10 4 1 0) τ (lpt 0 n)) / 2 = F n := by
    intro n
    rw [n72_ta_holTerm, n72_ta_holTerm, hF]
    simp only
    unfold n72_vchi
    split_ifs <;> first | ring1 | (exfalso; omega)
  simp_rw [hFe] at hs ⊢
  let g : ℤ × ℤ → ℕ := fun n ↦ (5 * n.1 ^ 2 - 2 * n.2 ^ 2).toNat
  have hT : ∀ n, F n ≠ 0 → n ∈ n72_taT (g n) := fun n hn ↦ by
    have hW : n72_taW n ≠ 0 := fun h0 ↦ hn (by simp [hF, h0])
    obtain ⟨h1, h2, h3, h4, h5⟩ := n72_taW_ne hW
    have hg : ((g n : ℕ) : ℤ) = 5 * n.1 ^ 2 - 2 * n.2 ^ 2 := by simp only [g]; omega
    simp only [n72_taT, mem_filter, mem_product, mem_Icc]
    rw [hg]
    omega
  have hg : ∀ D, ∀ n ∈ n72_taT D, g n = D := fun D n hn ↦ by
    simp only [n72_taT, mem_filter] at hn
    simp only [g, hn.2]; simp
  convert hasSum_fiber_finset hs.hasSum g n72_taT hT hg using 1
  funext D
  rw [n72_taC]
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun n hn ↦ ?_
  simp only [n72_taT, mem_filter] at hn
  rw [hF]
  simp only [hn.2]
  split_ifs <;> push_cast <;> ring

/-- **The holomorphic function `θ₂(20τ)Ĥ(2τ) − N̂(τ)/480` as a `q`-series**:
`Σ_{D≥0} (A(D) − C(D)/480) q^D`. -/
theorem n72_ta_hasSum {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun D : ℕ ↦ ((n72_taA D - n72_taC D / 480 : ℚ) : ℂ) * cexp (2 * π * I * τ * D))
      (n72_taTh τ * zagierHat (2 * τ) - n72_taN τ / 480) := by
  rw [n72_ta_cancel τ hτ]
  convert (n72_taTh_hol_hasSum hτ).sub ((n72_taHol_hasSum hτ).div_const 480) using 1
  funext D
  push_cast
  ring

/-! ## The cone sum and the Pell sum of Theorem 270 -/

lemma n72_taW_neg (n : ℤ × ℤ) : n72_taW (-n) = n72_taW n := by
  simp only [n72_taW, Prod.fst_neg, Prod.snd_neg]
  rw [show -4 * -n.2 = -(-4 * n.2) by ring,
    show 120 * -n.1 - 76 * -n.2 = -(120 * n.1 - 76 * n.2) by ring, Int.sign_neg, Int.sign_neg]
  ring

lemma n72_odd_sq_mod8 {y : ℤ} (hy : y % 2 = 1) : y ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, y = 2 * k + 1 := ⟨y / 2, by omega⟩
  obtain ⟨w, hw⟩ := Int.even_mul_succ_self k
  have : (2 * k + 1) ^ 2 = 8 * w + 1 := by linear_combination 4 * hw
  omega

/-- On `y > 0` odd, for `D ≡ 3 (mod 8)`, the weight is `−20(19y − 12x)` inside the cone
`0 < x < 30y/19` and `0` outside (the boundary rays carry no point). -/
lemma n72_taW_pos {D : ℕ} (h8 : D % 8 = 3) {n : ℤ × ℤ}
    (hQ : 5 * n.1 ^ 2 - 2 * n.2 ^ 2 = (D : ℤ)) (hn : 0 < n.1) (hodd : n.1 % 2 = 1) :
    n72_taW n = if 0 < n.2 ∧ 19 * n.2 < 30 * n.1 then -20 * (19 * n.1 - 12 * n.2) else 0 := by
  have hy8 := n72_odd_sq_mod8 hodd
  have hb1 : n.2 ≠ 0 := by
    intro h; rw [h] at hQ; omega
  have hb2 : 19 * n.2 ≠ 30 * n.1 := by
    intro h
    have : 361 * (D : ℤ) = 5 * n.1 ^ 2 := by
      have h2 : 361 * n.2 ^ 2 = 900 * n.1 ^ 2 := by
        have := congrArg (fun t : ℤ ↦ t ^ 2) h; linear_combination this
      linear_combination -361 * hQ - 2 * h2
    omega
  rcases n72_sign_tri (-4 * n.2) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases n72_sign_tri (120 * n.1 - 76 * n.2) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
    rw [n72_taW, h1, h2] <;> split_ifs with hc <;> first | ring1 | (exfalso; omega)

lemma n72_mem_taT {D : ℕ} (n : ℤ × ℤ) : n ∈ n72_taT D ↔
    ((-(80 * D : ℤ) ≤ n.1 ∧ n.1 ≤ 80 * D) ∧ -(160 * D : ℤ) ≤ n.2 ∧ n.2 ≤ 160 * D) ∧
      5 * n.1 ^ 2 - 2 * n.2 ^ 2 = (D : ℤ) := by
  simp only [n72_taT, mem_filter, mem_product, mem_Icc]

lemma n72_mem_pell_box {D : ℕ} {p : ℤ × ℤ} (hp : p ∈ n25_e_pell D) :
    (1 ≤ p.1 ∧ p.1 ≤ 2 * D) ∧ (1 ≤ p.2 ∧ p.2 ≤ 3 * D) := by
  simp only [n25_e_pell, mem_filter, mem_product, mem_Icc] at hp
  exact hp.1

/-- **The cone sum of `N̂` is the Pell sum of Theorem 270**: for `D ≡ 3 (mod 8)`,
`C(D) = −160·Σ_{(j,m) ∈ 𝓟(D)} (5j − 3m)`. -/
theorem n72_taC_eq {D : ℕ} (h8 : D % 8 = 3) :
    n72_taC D = -160 * ∑ p ∈ n25_e_pell D, (5 * p.1 - 3 * p.2) := by
  rw [n72_taC, ← sum_filter, ← sum_filter_add_sum_filter_not _ (fun n ↦ 0 < n.1)]
  -- the half `y < 0` is the image of the half `y > 0` under `r ↦ −r`
  have hneg : ∑ n ∈ ((n72_taT D).filter fun n ↦ n.1 % 2 = 1).filter (fun n ↦ ¬ 0 < n.1),
      n72_taW n =
      ∑ n ∈ ((n72_taT D).filter fun n ↦ n.1 % 2 = 1).filter (fun n ↦ 0 < n.1), n72_taW n := by
    refine sum_nbij' (fun n ↦ -n) (fun n ↦ -n) (fun n hn ↦ ?_) (fun n hn ↦ ?_)
      (fun n _ ↦ neg_neg n) (fun n _ ↦ neg_neg n) (fun n _ ↦ (n72_taW_neg n).symm)
    · simp only [mem_filter, n72_mem_taT, Prod.fst_neg, Prod.snd_neg, neg_sq] at hn ⊢
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, hQ⟩, hod⟩, hy⟩ := hn
      have hy0 : n.1 ≠ 0 := by omega
      refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, hQ⟩, ?_⟩, ?_⟩ <;> omega
    · simp only [mem_filter, n72_mem_taT, Prod.fst_neg, Prod.snd_neg, neg_sq] at hn ⊢
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, hQ⟩, hod⟩, hy⟩ := hn
      refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, hQ⟩, ?_⟩, ?_⟩ <;> omega
  rw [hneg]
  set P := (((n72_taT D).filter fun n ↦ n.1 % 2 = 1).filter fun n ↦ 0 < n.1).filter
    fun n ↦ 0 < n.2 ∧ 19 * n.2 < 30 * n.1
  have hpos : ∑ n ∈ ((n72_taT D).filter fun n ↦ n.1 % 2 = 1).filter (fun n ↦ 0 < n.1),
      n72_taW n = ∑ n ∈ P, -20 * (19 * n.1 - 12 * n.2) := by
    have e : ∑ n ∈ P, -20 * (19 * n.1 - 12 * n.2) =
        ∑ n ∈ ((n72_taT D).filter fun n ↦ n.1 % 2 = 1).filter (fun n ↦ 0 < n.1),
          if 0 < n.2 ∧ 19 * n.2 < 30 * n.1 then -20 * (19 * n.1 - 12 * n.2) else 0 :=
      sum_filter _ _
    rw [e]
    refine sum_congr rfl fun n hn ↦ ?_
    simp only [mem_filter, n72_mem_taT] at hn
    exact n72_taW_pos h8 hn.1.1.2 hn.2 hn.1.2
  rw [hpos, ← sum_filter_add_sum_filter_not P (fun n ↦ 2 * n.2 < 3 * n.1)]
  -- `2x < 3y`: the points of `𝓟(D)`
  have hF1 : ∑ n ∈ P.filter (fun n ↦ 2 * n.2 < 3 * n.1), -20 * (19 * n.1 - 12 * n.2) =
      ∑ p ∈ n25_e_pell D, -20 * (19 * p.1 - 12 * p.2) := by
    refine sum_nbij' (fun n ↦ n) (fun p ↦ p) (fun n hn ↦ ?_) (fun p hp ↦ ?_)
      (fun n _ ↦ rfl) (fun p _ ↦ rfl) (fun n _ ↦ rfl)
    · simp only [P, mem_filter, n72_mem_taT] at hn
      obtain ⟨j, m⟩ := n
      rw [n25_e_mem_pell]
      simp only at hn
      omega
    · have hb := n72_mem_pell_box hp
      obtain ⟨j, m⟩ := p
      rw [n25_e_mem_pell] at hp
      simp only at hb
      simp only [P, mem_filter, n72_mem_taT]
      omega
  -- `2x > 3y`: the images `ε(j, −m) = (19j − 12m, 30j − 19m)` of the points of `𝓟(D)`
  have hF2 : ∑ n ∈ P.filter (fun n ↦ ¬ 2 * n.2 < 3 * n.1), -20 * (19 * n.1 - 12 * n.2) =
      ∑ p ∈ n25_e_pell D, -20 * p.1 := by
    refine sum_nbij' (fun n ↦ (19 * n.1 - 12 * n.2, 30 * n.1 - 19 * n.2))
      (fun p ↦ (19 * p.1 - 12 * p.2, 30 * p.1 - 19 * p.2)) (fun n hn ↦ ?_) (fun p hp ↦ ?_)
      (fun n _ ↦ by ext <;> simp <;> ring) (fun p _ ↦ by ext <;> simp <;> ring) (fun n _ ↦ rfl)
    · simp only [P, mem_filter, n72_mem_taT] at hn
      obtain ⟨⟨⟨⟨⟨_, hQ⟩, hod⟩, h1⟩, h2, h3⟩, h4⟩ := hn
      have h6 : 2 * n.2 ≠ 3 * n.1 := by omega
      rw [n25_e_mem_pell]
      refine ⟨by linear_combination hQ, by omega, by omega, by omega, by omega⟩
    · have hb := n72_mem_pell_box hp
      obtain ⟨j, m⟩ := p
      rw [n25_e_mem_pell] at hp
      obtain ⟨hQ, hj, hod, hm, hjm⟩ := hp
      simp only at hb
      simp only [P, mem_filter, n72_mem_taT]
      refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_, ?_⟩, ?_⟩
      all_goals first | linear_combination hQ | omega
  rw [hF1, hF2, ← sum_add_distrib, mul_sum, ← two_mul, mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  ring

/-- **The `D`-th coefficient on `D ≡ 3 (mod 8)`**: `A(D) − C(D)/480 =
Σ_{j odd} H((D − 5j²)/2) + Σ_{𝓟(D)} (5j − 3m)/3`; so `3/2` of it is the right-hand side
`3c_D(F₁₀)` of Theorem 270 (1). -/
theorem n72_ta_coeff {D : ℕ} (h8 : D % 8 = 3) :
    n72_taA D - n72_taC D / 480 =
      n72_taA D + (∑ p ∈ n25_e_pell D, (5 * p.1 - 3 * p.2 : ℤ) : ℚ) / 3 := by
  rw [n72_taC_eq h8]
  push_cast
  ring

end MockTheta.N72
