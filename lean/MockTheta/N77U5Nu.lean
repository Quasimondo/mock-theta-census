module

public import MockTheta.N77U5Mult
import Mathlib.Tactic

/-!
# v282 Lemma P393 (2): the multiplier `ν_s` on `Γ₁(20) ∩ Γ₀(160)`

For `γ = (a b; c d)` with `ad − bc = 1`, `a ≡ 1 mod 20`, `160 ∣ c` and `c, d > 0`, the eight
functions of `MockTheta/N77U5Defs.lean` satisfy
`f(γτ) = (40c/d)·e^{2πis²bd/40}·(cτ + d)^{3/2}·f(τ)` (`n77_u5_nu`).

Route: for `40 ∣ b` each theta factor `S_{K,ν}(Mτ)` of the theta forms of `W_{s,1}, W_{s,2}`
transforms by `signedTheta_moebius_eval`, and all four `W` pick up the same constant
`Λ(a, k) = ε(a)X(a, 20k)X(a, 10k)X(a, 2k)` (`c = 160k`, `X(a, N) = g(a, N)/(e^{πi/4}√N)`,
`ε(a) = ±1` for `a ≡ 1, 5 mod 8`), `n77_u5_mult_b40`. The Gauss sum evaluation `gaussQ_eval`
and quadratic reciprocity give `Λ(a, k) = (40c/d)` (`n77_u5_Lam_eq`). A general `b` is reduced to
`40 ∣ b` by a translation `γ = γ' T^j`, `j ≡ −bd mod 40`.
-/

@[expose] public section

open Complex
open scoped QTheory Real MatrixGroups

noncomputable section

namespace MockTheta.N77

open MockTheta.N21 QSeries.Analytic QSeries.Modular

variable {τ : ℂ}

/-- The normalised Gauss sum `X(a, N) = g(a, N)/(e^{πi/4}√N)`. -/
def n77_u5_X (a : ℤ) (N : ℕ) : ℂ := gaussQ a N / (cexp (π * I / 4) * (Real.sqrt N : ℂ))

lemma n77_u5_X_spec (a : ℤ) {N : ℕ} (hN : 0 < N) :
    gaussQ a N = cexp (π * I / 4) * (Real.sqrt N : ℂ) * n77_u5_X a N := by
  have h1 : cexp (π * I / 4) ≠ 0 := Complex.exp_ne_zero _
  have h2 : (Real.sqrt N : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hN)).ne'
  rw [n77_u5_X]; field_simp

/-- `ε(a) = 1` for `a ≡ 1 mod 8`, else `−1`. -/
def n77_u5_eps (a : ℤ) : ℂ := if a % 8 = 1 then 1 else -1

/-- The common multiplier constant `Λ(a, k) = ε(a)X(a, 20k)X(a, 10k)X(a, 2k)`. -/
def n77_u5_Lam (a : ℤ) (k : ℕ) : ℂ :=
  n77_u5_eps a * n77_u5_X a (20 * k) * n77_u5_X a (10 * k) * n77_u5_X a (2 * k)

lemma n77_u5_eps20 {a : ℤ} (ha : a % 20 = 1) (ν : ℤ) (hν : ν % 2 = 1) :
    (n77_u5_eps a = 1 ∧ (2 * (20 : ℕ) : ℤ) ∣ a * ν - ν) ∨
      (n77_u5_eps a = -1 ∧ (2 * (20 : ℕ) : ℤ) ∣ a * ν - ν - (20 : ℕ)) := by
  obtain ⟨t, ht⟩ : ∃ t, a = 20 * t + 1 := ⟨a / 20, by omega⟩
  obtain ⟨w, hw⟩ : ∃ w, ν = 2 * w + 1 := ⟨ν / 2, by omega⟩
  by_cases h8 : a % 8 = 1
  · left
    obtain ⟨u, hu⟩ : ∃ u, t = 2 * u := ⟨t / 2, by omega⟩
    exact ⟨by simp [n77_u5_eps, h8], ⟨u * ν, by rw [ht, hu]; push_cast; ring⟩⟩
  · right
    obtain ⟨u, hu⟩ : ∃ u, t = 2 * u + 1 := ⟨t / 2, by omega⟩
    exact ⟨by simp [n77_u5_eps, h8], ⟨2 * u * w + u + w, by rw [ht, hu, hw]; push_cast; ring⟩⟩

lemma n77_u5_eps4 {a : ℤ} (ha : a % 20 = 1) :
    (n77_u5_eps a = 1 ∧ (2 * (4 : ℕ) : ℤ) ∣ a * -1 - -1) ∨
      (n77_u5_eps a = -1 ∧ (2 * (4 : ℕ) : ℤ) ∣ a * -1 - -1 - (4 : ℕ)) := by
  by_cases h8 : a % 8 = 1
  · left; exact ⟨by simp [n77_u5_eps, h8], by push_cast; omega⟩
  · right; exact ⟨by simp [n77_u5_eps, h8], by push_cast; omega⟩

lemma n77_u5_eps10 {a : ℤ} (ha : a % 20 = 1) (ν : ℤ) :
    ((1 : ℂ) = 1 ∧ (2 * (10 : ℕ) : ℤ) ∣ a * ν - ν) ∨
      ((1 : ℂ) = -1 ∧ (2 * (10 : ℕ) : ℤ) ∣ a * ν - ν - (10 : ℕ)) := by
  obtain ⟨t, ht⟩ : ∃ t, a = 20 * t + 1 := ⟨a / 20, by omega⟩
  exact Or.inl ⟨rfl, ⟨t * ν, by rw [ht]; push_cast; ring⟩⟩

lemma n77_u5_eps1 (a : ℤ) :
    ((1 : ℂ) = 1 ∧ (2 * (1 : ℕ) : ℤ) ∣ a * 0 - 0) ∨
      ((1 : ℂ) = -1 ∧ (2 * (1 : ℕ) : ℤ) ∣ a * 0 - 0 - (1 : ℕ)) :=
  Or.inl ⟨rfl, by simp⟩

/-- The hypotheses on `γ` with `40 ∣ b`, packaged. -/
structure n77_u5_Hyp (a b c d : ℤ) (k : ℕ) : Prop where
  det : a * d - b * c = 1
  hc : c = 160 * k
  hk : 0 < k
  ha : a % 20 = 1

lemma n77_u5_Hyp.im {a b c d : ℤ} {k : ℕ} (h : n77_u5_Hyp a b c d k) (hτ : 0 < τ.im) :
    0 < ((a * τ + b) / (c * τ + d)).im := by
  let γ : SL(2, ℤ) := ⟨!![a, b; c, d], by simp [Matrix.det_fin_two]; linarith [h.det]⟩
  have := UpperHalfPlane.im_pos (γ • (⟨τ, hτ⟩ : UpperHalfPlane))
  rw [← UpperHalfPlane.coe_im, coe_smul_eq] at this
  simpa [γ, dnm] using this

lemma n77_u5_Hyp.ne {a b c d : ℤ} {k : ℕ} (h : n77_u5_Hyp a b c d k) (hτ : 0 < τ.im) :
    (c : ℂ) * τ + d ≠ 0 := by
  intro h0
  have : ((c : ℂ) * τ + d).im = 0 := by rw [h0]; simp
  have hc : 0 < c := by rw [h.hc]; have := h.hk; omega
  simp at this
  rcases this with h1 | h1
  · omega
  · linarith

lemma n77_u5_cube {z : ℂ} (hz : z ≠ 0) :
    z ^ (1 / 2 : ℂ) * z ^ (1 / 2 : ℂ) * z ^ (1 / 2 : ℂ) = z ^ (3 / 2 : ℂ) := by
  rw [← cpow_add _ _ hz, ← cpow_add _ _ hz]; norm_num

/-- `S_{1,0}(2γτ)`. -/
lemma n77_u5_f1 {a b c d : ℤ} {k : ℕ} (h : n77_u5_Hyp a b c d k) (hτ : 0 < τ.im) :
    signedTheta 1 0 (2 * ((a * τ + b) / (c * τ + d))) =
      n77_u5_X a (20 * k) * (c * τ + d) ^ (1 / 2 : ℂ) * signedTheta 1 0 (2 * τ) := by
  have := signedTheta_moebius_eval (K := 1) (M := 2) (N := 20 * k) one_pos two_pos
    (by have := h.hk; omega) ⟨10 * k, by ring⟩ h.det (by rw [h.hc]; push_cast; ring)
    ⟨b, by push_cast; ring⟩ 0 (n77_u5_eps1 a) (n77_u5_X_spec a (by have := h.hk; omega)) hτ
  simpa using this

/-- `S_{1,0}(4γτ)`. -/
lemma n77_u5_f2 {a b c d : ℤ} {k : ℕ} (h : n77_u5_Hyp a b c d k) (hτ : 0 < τ.im) :
    signedTheta 1 0 (4 * ((a * τ + b) / (c * τ + d))) =
      n77_u5_X a (10 * k) * (c * τ + d) ^ (1 / 2 : ℂ) * signedTheta 1 0 (4 * τ) := by
  have := signedTheta_moebius_eval (K := 1) (M := 4) (N := 10 * k) one_pos (by norm_num)
    (by have := h.hk; omega) ⟨5 * k, by ring⟩ h.det (by rw [h.hc]; push_cast; ring)
    ⟨2 * b, by push_cast; ring⟩ 0 (n77_u5_eps1 a) (n77_u5_X_spec a (by have := h.hk; omega)) hτ
  simpa using this

/-- `S_{20,ν}(γτ)`, `ν` odd. -/
lemma n77_u5_f20 {a b c d : ℤ} {k : ℕ} (h : n77_u5_Hyp a b c d k) (hb : 40 ∣ b) (ν : ℤ)
    (hν : ν % 2 = 1) (hτ : 0 < τ.im) :
    signedTheta 20 ν ((a * τ + b) / (c * τ + d)) =
      n77_u5_eps a * n77_u5_X a (2 * k) * (c * τ + d) ^ (1 / 2 : ℂ) * signedTheta 20 ν τ := by
  obtain ⟨b', hb'⟩ := hb
  have := signedTheta_moebius_eval (K := 20) (M := 1) (N := 2 * k) (by norm_num) one_pos
    (by have := h.hk; omega) ⟨k, by ring⟩ h.det (by rw [h.hc]; push_cast; ring)
    ⟨b', by rw [hb']; push_cast; ring⟩ ν (n77_u5_eps20 h.ha ν hν)
    (n77_u5_X_spec a (by have := h.hk; omega)) hτ
  simpa using this

/-- `S_{4,−1}(γτ)`. -/
lemma n77_u5_f4 {a b c d : ℤ} {k : ℕ} (h : n77_u5_Hyp a b c d k) (hb : 40 ∣ b)
    (hτ : 0 < τ.im) :
    signedTheta 4 (-1) ((a * τ + b) / (c * τ + d)) =
      n77_u5_eps a * n77_u5_X a (10 * k) * (c * τ + d) ^ (1 / 2 : ℂ) * signedTheta 4 (-1) τ := by
  obtain ⟨b', hb'⟩ := hb
  have := signedTheta_moebius_eval (K := 4) (M := 1) (N := 10 * k) (by norm_num) one_pos
    (by have := h.hk; omega) ⟨5 * k, by ring⟩ h.det (by rw [h.hc]; push_cast; ring)
    ⟨5 * b', by rw [hb']; push_cast; ring⟩ (-1) (n77_u5_eps4 h.ha)
    (n77_u5_X_spec a (by have := h.hk; omega)) hτ
  simpa using this

/-- `S_{10,ν}(2γτ)`. -/
lemma n77_u5_f10 {a b c d : ℤ} {k : ℕ} (h : n77_u5_Hyp a b c d k) (hb : 40 ∣ b) (ν : ℤ)
    (hτ : 0 < τ.im) :
    signedTheta 10 ν (2 * ((a * τ + b) / (c * τ + d))) =
      n77_u5_X a (2 * k) * (c * τ + d) ^ (1 / 2 : ℂ) * signedTheta 10 ν (2 * τ) := by
  obtain ⟨b', hb'⟩ := hb
  have := signedTheta_moebius_eval (K := 10) (M := 2) (N := 2 * k) (by norm_num) two_pos
    (by have := h.hk; omega) ⟨k, by ring⟩ h.det (by rw [h.hc]; push_cast; ring)
    ⟨4 * b', by rw [hb']; push_cast; ring⟩ ν (n77_u5_eps10 h.ha ν)
    (n77_u5_X_spec a (by have := h.hk; omega)) hτ
  simpa using this

/-- The four `W` transform with the common constant `Λ(a, k)` when `40 ∣ b`. -/
lemma n77_u5_W_b40 {a b c d : ℤ} {k : ℕ} (h : n77_u5_Hyp a b c d k) (hb : 40 ∣ b)
    (hτ : 0 < τ.im) :
    n77_u5_W11 ((a * τ + b) / (c * τ + d)) =
        n77_u5_Lam a k * (c * τ + d) ^ (3 / 2 : ℂ) * n77_u5_W11 τ ∧
    n77_u5_W12 ((a * τ + b) / (c * τ + d)) =
        n77_u5_Lam a k * (c * τ + d) ^ (3 / 2 : ℂ) * n77_u5_W12 τ ∧
    n77_u5_W31 ((a * τ + b) / (c * τ + d)) =
        n77_u5_Lam a k * (c * τ + d) ^ (3 / 2 : ℂ) * n77_u5_W31 τ ∧
    n77_u5_W32 ((a * τ + b) / (c * τ + d)) =
        n77_u5_Lam a k * (c * τ + d) ^ (3 / 2 : ℂ) * n77_u5_W32 τ := by
  have hγ := h.im hτ
  have hr := n77_u5_cube (h.ne hτ)
  set r := ((c : ℂ) * τ + d) ^ (1 / 2 : ℂ)
  have e1 := n77_u5_f1 h hτ
  have e2 := n77_u5_f2 h hτ
  have e4 := n77_u5_f4 h hb hτ
  rw [n77_u5_W11_eq hγ, n77_u5_W11_eq hτ, n77_u5_W12_eq hγ, n77_u5_W12_eq hτ,
    n77_u5_W31_eq hγ, n77_u5_W31_eq hτ, n77_u5_W32_eq hγ, n77_u5_W32_eq hτ, e1, e2, e4,
    n77_u5_f20 h hb 1 (by norm_num) hτ, n77_u5_f20 h hb 11 (by norm_num) hτ,
    n77_u5_f20 h hb 3 (by norm_num) hτ, n77_u5_f20 h hb 13 (by norm_num) hτ,
    n77_u5_f10 h hb 3 hτ, n77_u5_f10 h hb 1 hτ, n77_u5_Lam, ← hr]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-! ### Evaluation of `Λ(a, k)` -/

lemma n77_u5_X_eval {a : ℤ} {e m : ℕ} (he : 1 ≤ e) (hm : Odd m) (ha : a % 4 = 1)
    (hcop : IsCoprime a m) :
    n77_u5_X a (2 ^ e * m) = ((ZMod.χ₈ a : ℤ) : ℂ) ^ (e + 1) * (jacobiSym a m : ℂ) := by
  have hN : 0 < 2 ^ e * m := by have := hm.pos; positivity
  have h1 : cexp (π * I / 4) ≠ 0 := Complex.exp_ne_zero _
  have h2 : (Real.sqrt ((2 ^ e * m : ℕ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hN)).ne'
  rw [n77_u5_X, gaussQ_eval he hm ha hcop]
  field_simp

lemma n77_u5_eps_eq {a : ℤ} (ha : a % 20 = 1) : n77_u5_eps a = ((ZMod.χ₈ a : ℤ) : ℂ) := by
  rw [ZMod.χ₈_int_eq_if_mod_eight, ite_eq_right (show a % 2 ≠ 0 by omega)]
  by_cases h8 : a % 8 = 1
  · simp [n77_u5_eps, h8]
  · have h5 : a % 8 = 5 := by omega
    simp [n77_u5_eps, h5]

lemma n77_u5_Hyp.cop {a b c d : ℤ} {k : ℕ} (h : n77_u5_Hyp a b c d k) {n : ℤ} (hn : n ∣ c) :
    IsCoprime a n := by
  obtain ⟨t, ht⟩ := hn
  exact ⟨d, -b * t, by linear_combination h.det + b * ht⟩

lemma n77_u5_Hyp.copd {a b c d : ℤ} {k : ℕ} (h : n77_u5_Hyp a b c d k) {n : ℤ} (hn : n ∣ c) :
    IsCoprime d n := by
  obtain ⟨t, ht⟩ := hn
  exact ⟨a, -b * t, by linear_combination h.det + b * ht⟩

/-- `Λ(a, k) = χ₈(a)^f (a/m)` for `k = 2^f m`, `m` odd. -/
lemma n77_u5_Lam_formula {a b c d : ℤ} {k f m : ℕ} (h : n77_u5_Hyp a b c d k) (hm : Odd m)
    (hkm : k = 2 ^ f * m) :
    n77_u5_Lam a k = ((ZMod.χ₈ a : ℤ) : ℂ) ^ f * (jacobiSym a m : ℂ) := by
  have ha4 : a % 4 = 1 := by have := h.ha; omega
  have hao : Odd a := ⟨a / 2, by have := h.ha; omega⟩
  have h5m : Odd (5 * m) := (by decide : Odd 5).mul hm
  have hc5 : IsCoprime a ((5 * m : ℕ) : ℤ) :=
    h.cop ⟨32 * 2 ^ f, by rw [h.hc, hkm]; push_cast; ring⟩
  have hcm : IsCoprime a (m : ℤ) := h.cop ⟨160 * 2 ^ f, by rw [h.hc, hkm]; push_cast; ring⟩
  have hj5 : (jacobiSym a (5 * m) : ℂ) ^ 2 = 1 := by
    exact_mod_cast jacobiSym.sq_one (Int.isCoprime_iff_gcd_eq_one.1 hc5)
  have hχ := chi8_sq_eq_one hao
  rw [n77_u5_Lam, show 20 * k = 2 ^ (f + 2) * (5 * m) by rw [hkm]; ring,
    show 10 * k = 2 ^ (f + 1) * (5 * m) by rw [hkm]; ring,
    show 2 * k = 2 ^ (f + 1) * m by rw [hkm]; ring, n77_u5_X_eval (by omega) h5m ha4 hc5,
    n77_u5_X_eval (by omega) h5m ha4 hc5, n77_u5_X_eval (by omega) hm ha4 hcm,
    n77_u5_eps_eq h.ha]
  have : ((ZMod.χ₈ a : ℤ) : ℂ) * (((ZMod.χ₈ a : ℤ) : ℂ) ^ (f + 2 + 1) *
      (jacobiSym a (5 * m) : ℂ)) * (((ZMod.χ₈ a : ℤ) : ℂ) ^ (f + 1 + 1) *
      (jacobiSym a (5 * m) : ℂ)) * (((ZMod.χ₈ a : ℤ) : ℂ) ^ (f + 1 + 1) * (jacobiSym a m : ℂ)) =
      ((ZMod.χ₈ a : ℤ) : ℂ) ^ f * (jacobiSym a m : ℂ) *
        (((ZMod.χ₈ a : ℤ) : ℂ) ^ 2) ^ (f + 4) * (jacobiSym a (5 * m) : ℂ) ^ 2 := by ring
  rw [this, hχ, hj5]; ring

lemma n77_u5_k_split {k : ℕ} (hk : 0 < k) : ∃ f m : ℕ, Odd m ∧ k = 2 ^ f * m :=
  Nat.exists_eq_two_pow_mul_odd hk.ne'

/-- `Λ(a, k)² = 1`. -/
lemma n77_u5_Lam_sq {a b c d : ℤ} {k : ℕ} (h : n77_u5_Hyp a b c d k) : n77_u5_Lam a k ^ 2 = 1 := by
  obtain ⟨f, m, hm, hkm⟩ := n77_u5_k_split h.hk
  have hcm : IsCoprime a (m : ℤ) := h.cop ⟨160 * 2 ^ f, by rw [h.hc, hkm]; push_cast; ring⟩
  have hj : (jacobiSym a m : ℂ) ^ 2 = 1 := by
    exact_mod_cast jacobiSym.sq_one (Int.isCoprime_iff_gcd_eq_one.1 hcm)
  have hχ := chi8_sq_eq_one (⟨a / 2, by have := h.ha; omega⟩ : Odd a)
  rw [n77_u5_Lam_formula h hm hkm, mul_pow, ← pow_mul, mul_comm f, pow_mul, hχ, hj]; simp

/-- **Gauss sum evaluation**: `Λ(a, k) = (40c/d)` for `d > 0`. -/
lemma n77_u5_Lam_eq {a b c d : ℤ} {k : ℕ} (h : n77_u5_Hyp a b c d k) (hd : 0 < d) :
    n77_u5_Lam a k = (jacobiSym (40 * c) d.natAbs : ℂ) := by
  obtain ⟨D, rfl⟩ : ∃ D : ℕ, d = D := ⟨d.natAbs, (Int.natAbs_of_nonneg hd.le).symm⟩
  rw [Int.natAbs_natCast]
  obtain ⟨f, m, hm, hkm⟩ := n77_u5_k_split h.hk
  rw [n77_u5_Lam_formula h hm hkm]
  obtain ⟨t, ht⟩ : ∃ t, a = 20 * t + 1 := ⟨a / 20, by have := h.ha; omega⟩
  have hD : (D : ℤ) = 1 + 20 * (8 * b * k - t * D) := by
    linear_combination h.det - (D : ℤ) * ht + b * h.hc
  have hD4 : D % 4 = 1 := by omega
  have hDo : Odd D := Nat.odd_iff.2 (by omega)
  have h80 : Int.gcd 80 (D : ℤ) = 1 := Int.isCoprime_iff_gcd_eq_one.1
    (h.copd ⟨2 * k, by rw [h.hc]; ring⟩).symm
  have hcm : IsCoprime a (m : ℤ) := h.cop ⟨160 * 2 ^ f, by rw [h.hc, hkm]; push_cast; ring⟩
  have hjm : jacobiSym a m ^ 2 = 1 := jacobiSym.sq_one (Int.isCoprime_iff_gcd_eq_one.1 hcm)
  -- `(d/m) = (a/m)`
  have hJ : jacobiSym (D : ℤ) m = jacobiSym a m := by
    have hmul : jacobiSym a m * jacobiSym (D : ℤ) m = 1 := by
      rw [← jacobiSym.mul_left, ← jacobiSym.one_left m]
      apply jacobiSym.mod_left'
      rw [show a * (D : ℤ) = 1 + (m : ℤ) * (b * 160 * 2 ^ f) by
        rw [show (m : ℤ) * (b * 160 * 2 ^ f) = b * c by rw [h.hc, hkm]; push_cast; ring]
        linear_combination h.det]
      exact Int.add_mul_emod_self_left _ _ _
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hmul with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [h1, h2]
  -- `χ₈(d) = χ₈(a)`
  have hχ : ZMod.χ₈ (D : ZMod 8) = ZMod.χ₈ (a : ZMod 8) := by
    have hmul : ZMod.χ₈ (a : ZMod 8) * ZMod.χ₈ (D : ZMod 8) = 1 := by
      rw [← map_mul]
      have e : ((a * (D : ℤ) : ℤ) : ZMod 8) = 1 := by
        rw [show a * (D : ℤ) = 1 + b * c by linear_combination h.det, h.hc]
        push_cast
        rw [show (160 : ZMod 8) = 0 by decide]; ring
      push_cast at e
      rw [e, map_one]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hmul with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [h1, h2]
  have key : jacobiSym (40 * c) D = (ZMod.χ₈ a) ^ f * jacobiSym a m := by
    rw [show 40 * c = 80 ^ 2 * (2 ^ f * (m : ℤ)) by rw [h.hc, hkm]; push_cast; ring,
      jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.sq_one' h80, jacobiSym.pow_left,
      jacobiSym.at_two hDo, ← jacobiSym.quadratic_reciprocity_one_mod_four hD4 hm, hχ, hJ,
      one_mul]
  rw [key]; push_cast; ring

/-! ### General `b` -/

/-- The four `W` for `c = 160k > 0`, any `b`, any `d`:
`W(γτ) = Λ(a, k)·e^{2πis²bd/40}·(cτ + d)^{3/2}·W(τ)`. -/
lemma n77_u5_W_gen {a b c d : ℤ} {k : ℕ} (h : n77_u5_Hyp a b c d k) (hτ : 0 < τ.im) :
    n77_u5_W11 ((a * τ + b) / (c * τ + d)) = n77_u5_Lam a k *
        cexp (2 * π * I * 1 ^ 2 * b * d / 40) * (c * τ + d) ^ (3 / 2 : ℂ) * n77_u5_W11 τ ∧
    n77_u5_W12 ((a * τ + b) / (c * τ + d)) = n77_u5_Lam a k *
        cexp (2 * π * I * 1 ^ 2 * b * d / 40) * (c * τ + d) ^ (3 / 2 : ℂ) * n77_u5_W12 τ ∧
    n77_u5_W31 ((a * τ + b) / (c * τ + d)) = n77_u5_Lam a k *
        cexp (2 * π * I * 3 ^ 2 * b * d / 40) * (c * τ + d) ^ (3 / 2 : ℂ) * n77_u5_W31 τ ∧
    n77_u5_W32 ((a * τ + b) / (c * τ + d)) = n77_u5_Lam a k *
        cexp (2 * π * I * 3 ^ 2 * b * d / 40) * (c * τ + d) ^ (3 / 2 : ℂ) * n77_u5_W32 τ := by
  -- `γ = γ' T^{−bd}` with `γ' = (a, −b²c; c, d − bdc)`
  have h' : n77_u5_Hyp a (b + (-b * d) * a) c (d + (-b * d) * c) k :=
    ⟨by linear_combination h.det, h.hc, h.hk, h.ha⟩
  have hb : 40 ∣ b + (-b * d) * a :=
    ⟨-4 * b ^ 2 * k, by linear_combination (-b) * h.det - b ^ 2 * h.hc⟩
  set τ' := τ + ((b * d : ℤ) : ℂ) with hτ'def
  have hτ' : 0 < τ'.im := by simpa [τ'] using hτ
  have hγ : ((a : ℂ) * τ' + ((b + (-b * d) * a : ℤ) : ℂ)) /
      ((c : ℂ) * τ' + ((d + (-b * d) * c : ℤ) : ℂ)) = (a * τ + b) / (c * τ + d) := by
    congr 1 <;> (simp only [τ']; push_cast; ring)
  have hz : (c : ℂ) * τ' + ((d + (-b * d) * c : ℤ) : ℂ) = c * τ + d := by
    simp only [τ']; push_cast; ring
  obtain ⟨w1, w2, w3, w4⟩ := n77_u5_W_b40 h' hb hτ'
  obtain ⟨t1, t2, -, -, t3, t4, -, -⟩ := n77_u5_add_int hτ (b * d)
  rw [hγ, hz] at w1 w2 w3 w4
  rw [w1, w2, w3, w4, t1, t2, t3, t4]
  push_cast
  refine ⟨by ring_nf, by ring_nf, by ring_nf, by ring_nf⟩

/-- `ν_s(γ) = (40c/d)·e^{2πis²bd/40}`. -/
def n77_u5_nu (s b c d : ℤ) : ℂ :=
  (jacobiSym (40 * c) d.natAbs : ℂ) * cexp (2 * π * I * s ^ 2 * b * d / 40)

/-- The eight functions transform with `Λ(a, k)·e^{2πis²bd/40}` for `c = 160k > 0`. -/
lemma n77_u5_law_gen {a b c d : ℤ} {k : ℕ} (h : n77_u5_Hyp a b c d k) (hτ : 0 < τ.im) :
    let L1 := n77_u5_Lam a k * cexp (2 * π * I * 1 ^ 2 * b * d / 40)
    let L3 := n77_u5_Lam a k * cexp (2 * π * I * 3 ^ 2 * b * d / 40)
    let z := (c : ℂ) * τ + d
    let γτ := (a * τ + b) / (c * τ + d)
    n77_u5_W11 γτ = L1 * z ^ (3 / 2 : ℂ) * n77_u5_W11 τ ∧
    n77_u5_W12 γτ = L1 * z ^ (3 / 2 : ℂ) * n77_u5_W12 τ ∧
    n77_u5_T11 γτ = L1 * z ^ (3 / 2 : ℂ) * n77_u5_T11 τ ∧
    n77_u5_R 1 γτ = L1 * z ^ (3 / 2 : ℂ) * n77_u5_R 1 τ ∧
    n77_u5_W31 γτ = L3 * z ^ (3 / 2 : ℂ) * n77_u5_W31 τ ∧
    n77_u5_W32 γτ = L3 * z ^ (3 / 2 : ℂ) * n77_u5_W32 τ ∧
    n77_u5_T31 γτ = L3 * z ^ (3 / 2 : ℂ) * n77_u5_T31 τ ∧
    n77_u5_R 3 γτ = L3 * z ^ (3 / 2 : ℂ) * n77_u5_R 3 τ := by
  intro L1 L3 z γτ
  have hγ := h.im hτ
  obtain ⟨w1, w2, w3, w4⟩ := n77_u5_W_gen h hτ
  refine ⟨w1, w2, ?_, ?_, w3, w4, ?_, ?_⟩
  · rw [n77_u5_T11_eq hγ, n77_u5_T11_eq hτ, w1, w2]; ring
  · rw [n77_u5_R1_eq hγ, n77_u5_R1_eq hτ, w1, w2]; ring
  · rw [n77_u5_T31_eq hγ, n77_u5_T31_eq hτ, w3, w4]; ring
  · rw [n77_u5_R3_eq hγ, n77_u5_R3_eq hτ, w3, w4]; ring

/-! ### The multiplier on all of `Γ` -/

/-- The transformation law with constants `ν₁` (for `s = 1`) and `ν₃` (for `s = 3`) under
`(a b; c d)`, for all eight functions. -/
def n77_u5_Law (ν₁ ν₃ : ℂ) (a b c d : ℤ) : Prop :=
  ∀ τ : ℂ, 0 < τ.im →
    let z := (c : ℂ) * τ + d
    let γτ := (a * τ + b) / (c * τ + d)
    n77_u5_W11 γτ = ν₁ * z ^ (3 / 2 : ℂ) * n77_u5_W11 τ ∧
    n77_u5_W12 γτ = ν₁ * z ^ (3 / 2 : ℂ) * n77_u5_W12 τ ∧
    n77_u5_T11 γτ = ν₁ * z ^ (3 / 2 : ℂ) * n77_u5_T11 τ ∧
    n77_u5_R 1 γτ = ν₁ * z ^ (3 / 2 : ℂ) * n77_u5_R 1 τ ∧
    n77_u5_W31 γτ = ν₃ * z ^ (3 / 2 : ℂ) * n77_u5_W31 τ ∧
    n77_u5_W32 γτ = ν₃ * z ^ (3 / 2 : ℂ) * n77_u5_W32 τ ∧
    n77_u5_T31 γτ = ν₃ * z ^ (3 / 2 : ℂ) * n77_u5_T31 τ ∧
    n77_u5_R 3 γτ = ν₃ * z ^ (3 / 2 : ℂ) * n77_u5_R 3 τ

lemma n77_u5_hyp_of {a b c d : ℤ} (hdet : a * d - b * c = 1) (ha : a % 20 = 1)
    (hc : 160 ∣ c) (hc0 : 0 < c) : ∃ k : ℕ, n77_u5_Hyp a b c d k := by
  obtain ⟨t, rfl⟩ := hc
  refine ⟨t.toNat, hdet, by rw [Int.toNat_of_nonneg (by omega)], by omega, ha⟩

lemma n77_u5_cexp_pow40 (x : ℤ) : cexp (2 * π * I * x / 40) ^ 40 = 1 := by
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  exact ⟨x, by push_cast; ring⟩

lemma n77_u5_law_pos {a b c d : ℤ} {k : ℕ} (h : n77_u5_Hyp a b c d k) :
    n77_u5_Law (n77_u5_Lam a k * cexp (2 * π * I * 1 ^ 2 * b * d / 40))
      (n77_u5_Lam a k * cexp (2 * π * I * 3 ^ 2 * b * d / 40)) a b c d :=
  fun _ hτ ↦ n77_u5_law_gen h hτ

lemma n77_u5_Lam_pow40 {a b c d : ℤ} {k : ℕ} (h : n77_u5_Hyp a b c d k) (s : ℂ) (n : ℤ)
    (hs : s = n) : (n77_u5_Lam a k * cexp (2 * π * I * s ^ 2 * b * d / 40)) ^ 40 = 1 := by
  rw [mul_pow, show (40 : ℕ) = 2 * 20 from rfl, pow_mul (n77_u5_Lam a k), n77_u5_Lam_sq h,
    one_pow, one_mul, show 2 * 20 = 40 from rfl]
  have := n77_u5_cexp_pow40 (n ^ 2 * b * d)
  push_cast at this
  rwa [hs, show (2 : ℂ) * π * I * n ^ 2 * b * d = 2 * π * I * (n ^ 2 * b * d) by ring]

lemma n77_u5_im_moeb {a b c d : ℤ} (hdet : a * d - b * c = 1) (hτ : 0 < τ.im) :
    0 < ((a * τ + b) / (c * τ + d)).im := by
  let γ : SL(2, ℤ) := ⟨!![a, b; c, d], by simp [Matrix.det_fin_two]; linarith⟩
  have := UpperHalfPlane.im_pos (γ • (⟨τ, hτ⟩ : UpperHalfPlane))
  rw [← UpperHalfPlane.coe_im, coe_smul_eq] at this
  simpa [γ, dnm] using this

lemma n77_u5_flip {L P u v : ℂ} (hL : L ≠ 0) (hP : P ≠ 0) (h : u = L * P⁻¹ * v) :
    v = L⁻¹ * P * u := by
  rw [h]; field_simp

/-- From the law for `γ⁻¹ = (d −b; −c a)` to the law for `γ`, `c ≠ 0`. -/
lemma n77_u5_Law_inv {a b c d : ℤ} {ν₁ ν₃ : ℂ} (hdet : a * d - b * c = 1) (hc : c ≠ 0)
    (h1 : ν₁ ≠ 0) (h3 : ν₃ ≠ 0) (hL : n77_u5_Law ν₁ ν₃ d (-b) (-c) a) :
    n77_u5_Law ν₁⁻¹ ν₃⁻¹ a b c d := by
  intro τ hτ
  have hdetC : (a : ℂ) * d - b * c = 1 := by exact_mod_cast hdet
  have hz0 : (c : ℂ) * τ + d ≠ 0 := by
    intro h0
    have : ((c : ℂ) * τ + d).im = 0 := by rw [h0]; simp
    simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero] at this
    rcases mul_eq_zero.1 this with h | h
    · exact hc (by exact_mod_cast h)
    · linarith
  have hzim : ((c : ℂ) * τ + d).im ≠ 0 := by
    simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero]
    exact mul_ne_zero (by exact_mod_cast hc) hτ.ne'
  have harg : ((c : ℂ) * τ + d).arg ≠ π := by
    rw [Ne, Complex.arg_eq_pi_iff]; exact fun h ↦ hzim h.2
  have hP : ((c : ℂ) * τ + d) ^ (3 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h ↦ hz0 h.1
  set w := ((a : ℂ) * τ + b) / (c * τ + d) with hw
  have hwim : 0 < w.im := n77_u5_im_moeb hdet hτ
  have hzw : ((-c : ℤ) : ℂ) * w + a = ((c : ℂ) * τ + d)⁻¹ := by
    have hinv : ((c : ℂ) * τ + d) * ((c : ℂ) * τ + d)⁻¹ = 1 := mul_inv_cancel₀ hz0
    rw [hw, div_eq_mul_inv]; push_cast
    linear_combination (-(a : ℂ)) * hinv + ((c : ℂ) * τ + d)⁻¹ * hdetC
  have hτw : ((d : ℂ) * w + ((-b : ℤ) : ℂ)) / (((-c : ℤ) : ℂ) * w + a) = τ := by
    have hinv : ((c : ℂ) * τ + d) * ((c : ℂ) * τ + d)⁻¹ = 1 := mul_inv_cancel₀ hz0
    rw [hzw, hw, div_inv_eq_mul, div_eq_mul_inv]; push_cast
    linear_combination ((d : ℂ) * (a * τ + b)) * hinv + τ * hdetC
  have H := hL w hwim
  dsimp only at H ⊢
  rw [hτw, hzw, inv_cpow _ _ harg] at H
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := H
  exact ⟨n77_u5_flip h1 hP e1, n77_u5_flip h1 hP e2, n77_u5_flip h1 hP e3, n77_u5_flip h1 hP e4,
    n77_u5_flip h3 hP e5, n77_u5_flip h3 hP e6, n77_u5_flip h3 hP e7, n77_u5_flip h3 hP e8⟩

/-- The translation law in the form of `n77_u5_Law`. -/
lemma n77_u5_law_T (b : ℤ) :
    n77_u5_Law (cexp (2 * π * I * ((1 : ℤ) : ℂ) ^ 2 * b / 40))
      (cexp (2 * π * I * ((3 : ℤ) : ℂ) ^ 2 * b / 40)) 1 b 0 1 := by
  intro τ hτ
  dsimp only
  push_cast
  simp only [one_mul, zero_mul, zero_add, div_one, one_cpow]
  simp only [mul_one]
  exact n77_u5_add_int hτ b

/-- **Lemma P393 (2) for `c, d > 0`**: for `γ = (a b; c d)` with `ad − bc = 1`, `a ≡ 1 mod 20`,
`160 ∣ c`, `c > 0`, `d > 0`, all eight functions satisfy
`f(γτ) = ν_s(γ)(cτ + d)^{3/2} f(τ)` with `ν_s(γ) = (40c/d)e^{2πis²bd/40}`, and `ν_s(γ)^{40} = 1`.
(`d ≡ 1 mod 20` follows from the other conditions.) -/
theorem n77_u5_nu_pos {a b c d : ℤ} (hdet : a * d - b * c = 1) (ha : a % 20 = 1)
    (hc : 160 ∣ c) (hc0 : 0 < c) (hd : 0 < d) :
    n77_u5_Law (n77_u5_nu 1 b c d) (n77_u5_nu 3 b c d) a b c d ∧
      n77_u5_nu 1 b c d ^ 40 = 1 ∧ n77_u5_nu 3 b c d ^ 40 = 1 := by
  obtain ⟨k, h⟩ := n77_u5_hyp_of hdet ha hc hc0
  have e : ∀ s : ℤ, n77_u5_nu s b c d = n77_u5_Lam a k * cexp (2 * π * I * s ^ 2 * b * d / 40) :=
    fun s ↦ by rw [n77_u5_nu, n77_u5_Lam_eq h hd]
  have e1 := e 1
  have e3 := e 3
  push_cast at e1 e3
  refine ⟨?_, by rw [e]; exact n77_u5_Lam_pow40 h _ 1 rfl,
    by rw [e]; exact n77_u5_Lam_pow40 h _ 3 rfl⟩
  rw [e1, e3]
  exact n77_u5_law_pos h

/-- **Lemma P393 (2) for `T^b`**: `ν_s(T^b) = e^{2πis²b/40}`, which is also the value of the
formula `(40c/d)e^{2πis²bd/40}` at `(c, d) = (0, 1)`. -/
theorem n77_u5_nu_T (b : ℤ) :
    n77_u5_Law (n77_u5_nu 1 b 0 1) (n77_u5_nu 3 b 0 1) 1 b 0 1 ∧
      (∀ s : ℤ, n77_u5_nu s b 0 1 = cexp (2 * π * I * s ^ 2 * b / 40)) ∧
      n77_u5_nu 1 b 0 1 ^ 40 = 1 ∧ n77_u5_nu 3 b 0 1 ^ 40 = 1 := by
  have e : ∀ s : ℤ, n77_u5_nu s b 0 1 = cexp (2 * π * I * s ^ 2 * b / 40) := fun s ↦ by
    simp [n77_u5_nu, jacobiSym.one_right]
  have p : ∀ s : ℤ, n77_u5_nu s b 0 1 ^ 40 = 1 := fun s ↦ by
    rw [e]
    have := n77_u5_cexp_pow40 (s ^ 2 * b)
    push_cast at this
    rwa [show (2 : ℂ) * π * I * s ^ 2 * b = 2 * π * I * (s ^ 2 * b) by ring]
  refine ⟨?_, e, p 1, p 3⟩
  rw [e, e]
  exact n77_u5_law_T b

/-- **Lemma P393 (2) on all of `Γ`**: for every `γ = (a b; c d) ∈ Γ₁(20) ∩ Γ₀(160)` there are
`ν₁, ν₃` with `ν₁^{40} = ν₃^{40} = 1` such that all eight functions satisfy
`f(γτ) = ν_s(cτ + d)^{3/2} f(τ)`; for `c, d > 0` and for `γ = T^b` the values are the explicit
`ν_s(γ)` (`n77_u5_nu_pos`, `n77_u5_nu_T`). -/
theorem n77_u5_nu_exists {a b c d : ℤ} (hdet : a * d - b * c = 1) (ha : a % 20 = 1)
    (hd : d % 20 = 1) (hc : 160 ∣ c) :
    ∃ ν₁ ν₃ : ℂ, ν₁ ^ 40 = 1 ∧ ν₃ ^ 40 = 1 ∧ n77_u5_Law ν₁ ν₃ a b c d := by
  rcases lt_trichotomy c 0 with hc0 | rfl | hc0
  · obtain ⟨k, h⟩ := n77_u5_hyp_of (a := d) (b := -b) (c := -c) (d := a)
      (by linear_combination hdet) hd (dvd_neg.2 hc) (by omega)
    have p1 := n77_u5_Lam_pow40 h 1 1 (by norm_num)
    have p3 := n77_u5_Lam_pow40 h 3 3 (by norm_num)
    refine ⟨_, _, by rw [inv_pow, p1, inv_one], by rw [inv_pow, p3, inv_one],
      n77_u5_Law_inv hdet hc0.ne ?_ ?_ (n77_u5_law_pos h)⟩
    · intro h0; rw [h0] at p1; norm_num at p1
    · intro h0; rw [h0] at p3; norm_num at p3
  · have had : a * d = 1 := by linarith
    have ha1 : a = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one had with h | h <;> omega
    have hd1 : d = 1 := by rw [ha1, one_mul] at had; exact had
    subst ha1 hd1
    obtain ⟨hL, -, p1, p3⟩ := n77_u5_nu_T b
    exact ⟨_, _, p1, p3, hL⟩
  · obtain ⟨k, h⟩ := n77_u5_hyp_of hdet ha hc hc0
    exact ⟨_, _, n77_u5_Lam_pow40 h 1 1 (by norm_num), n77_u5_Lam_pow40 h 3 3 (by norm_num),
      n77_u5_law_pos h⟩

/-- **v282 Lemma P393 (2)**: on `Γ = Γ₁(20) ∩ Γ₀(160)` the eight functions
`W₁,₁, W₁,₂, T₁,₁, R₁` (`s = 1`) and `W₃,₁, W₃,₂, T₃,₁, R₃` (`s = 3`) satisfy
`f(γτ) = ν_s(γ)(cτ + d)^{3/2} f(τ)` (`n77_u5_Law`) with `ν_s(γ) = (40c/d)e^{2πis²bd/40}` for
`c, d > 0`, `ν_s(T^b) = e^{2πis²b/40}`, and for every `γ ∈ Γ` with a multiplier `ν_s(γ)` satisfying
`ν_s(γ)^{40} = 1`. Scope: for `γ ∈ Γ` with `c < 0` or `d < 0` the text gives no formula for
`ν_s(γ)`; there the theorem gives its existence with `ν_s(γ)^{40} = 1`.
[formalises: v282 Lemma P393 (2)] -/
theorem n77_u5_P393_2 :
    (∀ a b c d : ℤ, a * d - b * c = 1 → a % 20 = 1 → 160 ∣ c → 0 < c → 0 < d →
      n77_u5_Law (n77_u5_nu 1 b c d) (n77_u5_nu 3 b c d) a b c d ∧
        n77_u5_nu 1 b c d ^ 40 = 1 ∧ n77_u5_nu 3 b c d ^ 40 = 1) ∧
    (∀ b : ℤ, n77_u5_Law (n77_u5_nu 1 b 0 1) (n77_u5_nu 3 b 0 1) 1 b 0 1 ∧
      ∀ s : ℤ, n77_u5_nu s b 0 1 = cexp (2 * π * I * s ^ 2 * b / 40)) ∧
    (∀ a b c d : ℤ, a * d - b * c = 1 → a % 20 = 1 → d % 20 = 1 → 160 ∣ c →
      ∃ ν₁ ν₃ : ℂ, ν₁ ^ 40 = 1 ∧ ν₃ ^ 40 = 1 ∧ n77_u5_Law ν₁ ν₃ a b c d) :=
  ⟨fun _ _ _ _ hdet ha hc hc0 hd ↦ n77_u5_nu_pos hdet ha hc hc0 hd,
    fun b ↦ ⟨(n77_u5_nu_T b).1, (n77_u5_nu_T b).2.1⟩,
    fun _ _ _ _ hdet ha hd hc ↦ n77_u5_nu_exists hdet ha hd hc⟩

end MockTheta.N77
