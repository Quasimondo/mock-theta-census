module

public import MockTheta.N25C110
public import QSeries.Indefinite.HolCone
import Mathlib.Tactic

/-!
# The holomorphic indefinite theta functions are the cone sums of v245 P332 and v247 Thm 269

For `τ ∈ ℍ`, `q = e^{2πiτ}`:

* `n32_F10hol_phi`: `F₁(τ) = q^{1/10}·Σ_{m≥0} n25_cone10φ(m) q^m`,
  `n32_F10hol_psi`: `F₋₃(τ) = q^{−1/10}·Σ_{m≥0} n25_cone10ψ(m) q^m`: the holomorphic
  `ℚ(√10)` theta functions `F_u = (ϑ_{(u/10,0),0} − ϑ_{(u/10,1/2),0})/2` on `diag(20, −8)`
  (`QSeries.Indefinite.ShadowTen`) are the right-hand sides of v247 Theorem 269;
* `n32_Th5hol_phi`: `Θ₂(τ) = q^{1/5}·Σ_{n≥0} n25_cone5(5n + 1) qⁿ`,
  `n32_Th5hol_psi`: `Θ₄(τ) = q^{−1/5}·Σ_{n≥0} n25_cone5(5n − 1) qⁿ`: the holomorphic `ℚ(√5)`
  theta functions `Θ_u` on `diag(10, −2)` (`QSeries.Indefinite.ShadowFive`) are the norm-cone
  sums of v245 Lemma P332, i.e. (by `MockTheta.N25.n25_a_conv_phi`) the `q`-series of
  `θ₄φ₁₀`, `θ₄ψ₁₀`.

The proofs: `F_u` is `½Σ_{x≡u (10), y} (−1)^y (sgn(3x − 10y) + sgn(3x + 10y)) q^{(x²−10y²)/10}`
(`F10hol_eq`, `tsum_progression`); pairing `(x, y)` with `(−x, −y)` gives the one-sided sum over
the cone `x > 0`, `|10y| < 3x` with the weight `(−1)^y χ(x)` (`tsum_symm`, `n32_key10`); grouping
by `m = (x² − 10y² ∓ 1)/10` gives the `q`-series (`tsum_fiber`). For `Θ_u` the pairing uses the
residues of `x mod 10`, `y mod 2` forced by `x² − 5y² ≡ ±4 (mod 20)` (`n32_res5`, `n32_key5`).
-/

@[expose] public section

noncomputable section

open Complex Real Finset QSeries.Indefinite MockTheta.N25

namespace MockTheta.N32

/-! ### Signs -/

lemma n32_neg_one_zpow (y : ℤ) : (-1 : ℂ) ^ y = (((-1 : ℤ) ^ y.natAbs : ℤ) : ℂ) := by
  rcases Int.even_or_odd y with h | h
  · rw [h.neg_one_zpow, (Int.natAbs_even.2 h).neg_one_pow]; simp
  · rw [h.neg_one_zpow, (Int.natAbs_odd.2 h).neg_one_pow]; simp

lemma n32_neg_one_pow_natAbs (y : ℤ) : (-1 : ℤ) ^ y.natAbs = if y % 2 = 0 then 1 else -1 := by
  rcases Int.even_or_odd y with h | h
  · rw [(Int.natAbs_even.2 h).neg_one_pow, if_pos (Int.even_iff.1 h)]
  · rw [(Int.natAbs_odd.2 h).neg_one_pow, if_neg (by rw [Int.odd_iff] at h; omega)]

lemma n32_exp_neg (τ : ℂ) (D : ℂ) (x y : ℤ) (c : ℤ) :
    cexp (2 * π * I * τ * ((((-x) ^ 2 - c * (-y) ^ 2 : ℤ) : ℂ) / D)) =
      cexp (2 * π * I * τ * (((x ^ 2 - c * y ^ 2 : ℤ) : ℂ) / D)) := by
  congr 4; ring

/-! ### The `ℚ(√10)` side -/

/-- The pairing identity for `F₁`: the two-sided weight `[x ≡ 1 (10)](sgn(3x−10y) + sgn(3x+10y))`
symmetrised in `(x, y) ↦ (−x, −y)` is twice the one-sided weight `[x > 0, |10y| < 3x]χ₁₀*(x)`. -/
lemma n32_key10 {u : ℤ} (χ : ℤ → ℤ)
    (hχ : ∀ x, χ x = if (x - u) % 10 = 0 then 1 else if (-x - u) % 10 = 0 then -1 else 0)
    (hu : (2 * u) % 10 ≠ 0 ∧ u % 10 ≠ 0) (x y : ℤ) :
    (if (x - u) % 10 = 0 then Int.sign (3 * x - 10 * y) + Int.sign (3 * x + 10 * y) else 0) +
      (if (-x - u) % 10 = 0 then Int.sign (3 * -x - 10 * -y) + Int.sign (3 * -x + 10 * -y)
        else 0) =
      2 * ((if 0 < x ∧ |10 * y| < 3 * x then χ x else 0) +
        (if 0 < -x ∧ |10 * -y| < 3 * -x then χ (-x) else 0)) := by
  simp only [hχ, abs_lt]
  have e1 : 3 * -x - 10 * -y = -(3 * x - 10 * y) := by ring
  have e2 : 3 * -x + 10 * -y = -(3 * x + 10 * y) := by ring
  rw [e1, e2, Int.sign_neg, Int.sign_neg]
  rcases lt_trichotomy (3 * x - 10 * y) 0 with h1 | h1 | h1 <;>
  rcases lt_trichotomy (3 * x + 10 * y) 0 with h2 | h2 | h2 <;>
  simp only [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, h1, h2, Int.sign_zero] <;>
  split_ifs <;> omega

/-- The two-sided sum with the weight `½(sgn + sgn)` over `x ≡ u (10)` as the one-sided cone sum. -/
lemma n32_F10hol_cone {u : ℤ} (χ : ℤ → ℤ)
    (hχ : ∀ x, χ x = if (x - u) % 10 = 0 then 1 else if (-x - u) % 10 = 0 then -1 else 0)
    (hu : (2 * u) % 10 ≠ 0 ∧ u % 10 ≠ 0) (τ : ℂ) (hτ : 0 < τ.im) :
    let V : ℤ × ℤ → ℂ := fun p ↦ if 0 < p.1 ∧ |10 * p.2| < 3 * p.1 then
      (((-1 : ℤ) ^ p.2.natAbs * χ p.1 : ℤ) : ℂ) *
        cexp (2 * π * I * τ * (((p.1 ^ 2 - 10 * p.2 ^ 2 : ℤ) : ℂ) / 10)) else 0
    Summable V ∧ F10hol u τ = ∑' p, V p := by
  intro V
  obtain ⟨hs, h⟩ := F10hol_eq u τ hτ
  set f : ℤ × ℤ → ℂ := fun p ↦ if (p.1 - u) % 10 = 0 then (-1 : ℂ) ^ p.2 * hH10 τ p / 2 else 0
  have hf : Summable f := by
    have := ((tsum_progression (D := 10) (by norm_num) u (fun p ↦ (-1 : ℂ) ^ p.2 * hH10 τ p)))
    have hs2 : Summable fun p : ℤ × ℤ ↦ (-1 : ℂ) ^ p.2 * hH10 τ (u + 10 * p.1, p.2) / 2 :=
      hs.div_const 2
    have hi : Function.Injective fun p : ℤ × ℤ ↦ (u + 10 * p.1, p.2) := by
      intro p q hpq; simp only [Prod.mk.injEq] at hpq; ext <;> omega
    refine (hi.summable_iff (f := f) ?_).1 ?_
    · intro p hp
      simp only [f]
      rw [if_neg]
      intro h0
      exact hp ⟨((p.1 - u) / 10, p.2), by ext <;> simp only; omega⟩
    · refine hs2.congr fun p ↦ ?_
      simp only [Function.comp_apply, f]
      rw [if_pos (by omega)]
  have e1 : F10hol u τ = ∑' p, f p := by
    rw [h, ← tsum_div_const, tsum_progression (D := 10) (by norm_num) u
      (fun p ↦ (-1 : ℂ) ^ p.2 * hH10 τ p / 2)]
  have hkey : ∀ p, f p + f (-p) = V p + V (-p) := by
    rintro ⟨x, y⟩
    have k := n32_key10 χ hχ hu x y
    simp only [f, V, hH10, Prod.fst_neg, Prod.snd_neg, n32_exp_neg]
    rw [n32_neg_one_zpow, n32_neg_one_zpow (-y), Int.natAbs_neg]
    set E := cexp (2 * π * I * τ * (((x ^ 2 - 10 * y ^ 2 : ℤ) : ℂ) / 10))
    set c : ℤ := (-1) ^ y.natAbs
    have k' := congrArg (fun n : ℤ ↦ (n : ℂ) * (c : ℂ) * E / 2) k
    split_ifs at k' ⊢ <;> push_cast at k' ⊢ <;> linear_combination k'
  have hV : ∀ p, V p = if 0 < p.1 then f p + f (-p) else 0 := by
    intro p
    split_ifs with hp
    · have h0 : V (-p) = 0 := by
        simp only [V, Prod.fst_neg]; rw [if_neg (by intro h; linarith [h.1])]
      rw [hkey p, h0, add_zero]
    · simp only [V]; rw [if_neg (by intro h; exact hp h.1)]
  obtain ⟨hVs, hfV⟩ := tsum_symm hf hkey hV
  exact ⟨hVs, e1.trans hfV⟩

/-- Grouping the one-sided cone sum into a `q`-series, for `x² − 10y² = 10m + ε` on its support. -/
lemma n32_cone10_group {χ : ℤ → ℤ} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hres : ∀ x y : ℤ, χ x ≠ 0 → 0 < x ^ 2 - 10 * y ^ 2 → (x ^ 2 - 10 * y ^ 2 - ε) % 10 = 0)
    (τ : ℂ) (V : ℤ × ℤ → ℂ)
    (hV : V = fun p ↦ if 0 < p.1 ∧ |10 * p.2| < 3 * p.1 then
      (((-1 : ℤ) ^ p.2.natAbs * χ p.1 : ℤ) : ℂ) *
        cexp (2 * π * I * τ * (((p.1 ^ 2 - 10 * p.2 ^ 2 : ℤ) : ℂ) / 10)) else 0)
    (hVs : Summable V) :
    ∑' p, V p = cexp (2 * π * I * τ * ε / 10) * ∑' m : ℕ,
      ((∑ p ∈ n25_cone10Set (10 * m + ε), (-1 : ℤ) ^ p.2.natAbs * χ p.1 : ℤ) : ℂ) *
        cexp (2 * π * I * τ * m) := by
  set μ : ℤ × ℤ → ℕ := fun p ↦ ((p.1 ^ 2 - 10 * p.2 ^ 2 - ε) / 10).toNat
  set w : ℤ × ℤ → ℂ := fun p ↦ if 0 < p.1 ∧ |10 * p.2| < 3 * p.1 then
    (((-1 : ℤ) ^ p.2.natAbs * χ p.1 : ℤ) : ℂ) else 0
  have hpos : ∀ p : ℤ × ℤ, 0 < p.1 ∧ |10 * p.2| < 3 * p.1 → 0 < p.1 ^ 2 - 10 * p.2 ^ 2 := by
    rintro p ⟨h1, h2⟩
    have h3 := abs_lt.1 h2
    nlinarith
  have hμ : ∀ p : ℤ × ℤ, 0 < p.1 ∧ |10 * p.2| < 3 * p.1 → χ p.1 ≠ 0 →
      p.1 ^ 2 - 10 * p.2 ^ 2 = 10 * (μ p : ℤ) + ε := by
    intro p hp hχ
    have h1 := hres p.1 p.2 hχ (hpos p hp)
    have h2 := hpos p hp
    simp only [μ]
    rw [Int.toNat_of_nonneg (by rcases hε with rfl | rfl <;> omega)]
    omega
  have hVw : ∀ p, V p = cexp (2 * π * I * τ * ε / 10) * (w p * cexp (2 * π * I * τ * (μ p : ℂ)))
      := by
    intro p
    rw [hV]
    simp only [w]
    split_ifs with hp
    · by_cases hχ : χ p.1 = 0
      · simp [hχ]
      · rw [hμ p hp hχ, mul_left_comm, ← Complex.exp_add]
        congr 2
        push_cast; ring
    · simp
  have hws : Summable fun p ↦ w p * cexp (2 * π * I * τ * (μ p : ℂ)) := by
    refine (hVs.mul_left (cexp (-(2 * π * I * τ * ε / 10)))).congr fun p ↦ ?_
    rw [hVw p, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  rw [tsum_congr hVw, tsum_mul_left, tsum_fiber (fun n ↦ n25_cone10Set (10 * n + ε)) _ _ τ hws]
  · congr 1
    refine tsum_congr fun n ↦ ?_
    congr 1
    push_cast
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [n25_fmem_cone10Set] at hp
    simp only [w]
    rw [if_pos ⟨hp.2.1, hp.2.2⟩]
    push_cast; rfl
  · intro p hp
    simp only [w] at hp
    split_ifs at hp with hc
    · have hχ : χ p.1 ≠ 0 := fun h ↦ hp (by simp [h])
      rw [n25_fmem_cone10Set]
      exact ⟨hμ p hc hχ, hc.1, hc.2⟩
    · exact absurd rfl hp
  · intro n p hp
    rw [n25_fmem_cone10Set] at hp
    simp only [μ, hp.1]
    rcases hε with rfl | rfl <;> omega

lemma n32_sq_mod (x : ℤ) : ∃ a, x ^ 2 = 10 * a + (x % 10) ^ 2 :=
  ⟨10 * (x / 10) ^ 2 + 2 * (x / 10) * (x % 10), by
    have h := Int.mul_ediv_add_emod x 10
    nth_rewrite 1 [← h]; ring⟩

/-- **The holomorphic part of `RHS_φ`**: `F₁(τ) = q^{1/10}·Σ_{m≥0} n25_cone10φ(m)·q^m`. -/
theorem n32_F10hol_phi (τ : ℂ) (hτ : 0 < τ.im) :
    F10hol 1 τ = cexp (2 * π * I * τ / 10) * ∑' m : ℕ, (n25_cone10φ m : ℂ) *
      cexp (2 * π * I * τ * m) := by
  have hχ : ∀ x, n25_fχφ x = if (x - 1) % 10 = 0 then 1 else if (-x - 1) % 10 = 0 then -1
      else 0 := by
    intro x; simp only [n25_fχφ]; split_ifs <;> omega
  obtain ⟨hVs, h⟩ := n32_F10hol_cone n25_fχφ hχ (by decide) τ hτ
  rw [h, n32_cone10_group (ε := 1) (Or.inl rfl) ?_ τ _ rfl hVs]
  · push_cast
    simp only [mul_one, n25_cone10φ]
    push_cast; rfl
  · intro x y hx _
    obtain ⟨a, ha⟩ := n32_sq_mod x
    simp only [n25_fχφ] at hx
    split_ifs at hx with h1 h2
    · rw [ha, h1]; omega
    · rw [ha, h2]; omega
    · exact absurd rfl hx

/-- **The holomorphic part of `RHS_ψ`**: `F₋₃(τ) = q^{−1/10}·Σ_{m≥0} n25_cone10ψ(m)·q^m`. -/
theorem n32_F10hol_psi (τ : ℂ) (hτ : 0 < τ.im) :
    F10hol (-3) τ = cexp (-(2 * π * I * τ / 10)) * ∑' m : ℕ, (n25_cone10ψ m : ℂ) *
      cexp (2 * π * I * τ * m) := by
  have hχ : ∀ x, n25_fχψ x = if (x - -3) % 10 = 0 then 1 else if (-x - -3) % 10 = 0 then -1
      else 0 := by
    intro x; simp only [n25_fχψ]; split_ifs <;> omega
  obtain ⟨hVs, h⟩ := n32_F10hol_cone n25_fχψ hχ (by decide) τ hτ
  rw [h, n32_cone10_group (ε := -1) (Or.inr rfl) ?_ τ _ rfl hVs]
  · congr 1
    congr 1; push_cast; ring
  · intro x y hx _
    obtain ⟨a, ha⟩ := n32_sq_mod x
    simp only [n25_fχψ] at hx
    split_ifs at hx with h1 h2
    · rw [ha, h1]; omega
    · rw [ha, h2]; omega
    · exact absurd rfl hx

/-! ### The `ℚ(√5)` side -/

lemma n32_res5_reduce (x y ε : ℤ) :
    (x ^ 2 - 5 * y ^ 2 - 4 * ε) % 20 = ((x % 10) ^ 2 - 5 * (y % 2) ^ 2 - 4 * ε) % 20 := by
  have hx := Int.mul_ediv_add_emod x 10
  have hy := Int.mul_ediv_add_emod y 2
  have h : x ^ 2 - 5 * y ^ 2 - 4 * ε = 20 * (5 * (x / 10) ^ 2 + (x / 10) * (x % 10) -
      (y / 2) ^ 2 - (y / 2) * (y % 2)) + ((x % 10) ^ 2 - 5 * (y % 2) ^ 2 - 4 * ε) := by
    nth_rewrite 1 [← hx]; nth_rewrite 1 [← hy]; ring
  omega

/-- `x² − 5y² ≡ 4ε (mod 20)` iff `x ≡ 5y ± u (mod 10)`, for `(u, ε) = (2, 1)`, `(4, −1)`. -/
lemma n32_res5 {u ε : ℤ} (hu : (u = 2 ∧ ε = 1) ∨ (u = 4 ∧ ε = -1)) (x y : ℤ) :
    (x ^ 2 - 5 * y ^ 2 - 4 * ε) % 20 = 0 ↔
      (x - 5 * y - u) % 10 = 0 ∨ (x - 5 * y + u) % 10 = 0 := by
  rw [n32_res5_reduce]
  have hr : 0 ≤ x % 10 ∧ x % 10 < 10 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _
    (by norm_num)⟩
  have hs : 0 ≤ y % 2 ∧ y % 2 < 2 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _
    (by norm_num)⟩
  have e1 : (x - 5 * y - u) % 10 = 0 ↔ (x % 10 - 5 * (y % 2) - u) % 10 = 0 := by omega
  have e2 : (x - 5 * y + u) % 10 = 0 ↔ (x % 10 - 5 * (y % 2) + u) % 10 = 0 := by omega
  rw [e1, e2]
  generalize x % 10 = r at hr ⊢
  generalize y % 2 = t at hs ⊢
  obtain ⟨hr0, hr1⟩ := hr
  obtain ⟨hs0, hs1⟩ := hs
  rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  interval_cases r <;> interval_cases t <;> decide

set_option maxHeartbeats 4000000 in
-- 18 sign/residue cases, each closed by `omega` after `split_ifs`
/-- The pairing identity for `Θ_u`, `(u, ε) = (2, 1)`, `(4, −1)`. -/
lemma n32_key5 {u ε : ℤ} (hu : (u = 2 ∧ ε = 1) ∨ (u = 4 ∧ ε = -1)) (x y : ℤ) :
    (if (x - 5 * y - u) % 10 = 0 then
        (-1 : ℤ) ^ y.natAbs * (Int.sign (x - 5 * y) + Int.sign (x + 5 * y)) else 0) +
      (if (-x - 5 * -y - u) % 10 = 0 then
        (-1 : ℤ) ^ (-y).natAbs * (Int.sign (-x - 5 * -y) + Int.sign (-x + 5 * -y)) else 0) =
      2 * ((if 0 < x ∧ |5 * y| < x ∧ (x ^ 2 - 5 * y ^ 2 - 4 * ε) % 20 = 0 then
          (-1 : ℤ) ^ (x / 5).natAbs else 0) +
        (if 0 < -x ∧ |5 * -y| < -x ∧ ((-x) ^ 2 - 5 * (-y) ^ 2 - 4 * ε) % 20 = 0 then
          (-1 : ℤ) ^ (-x / 5).natAbs else 0)) := by
  have hR := n32_res5 hu x y
  have hR' := n32_res5 hu (-x) (-y)
  simp only [hR, hR', n32_neg_one_pow_natAbs, abs_lt]
  have e1 : -x - 5 * -y = -(x - 5 * y) := by ring
  have e2 : -x + 5 * -y = -(x + 5 * y) := by ring
  rw [e1, e2, Int.sign_neg, Int.sign_neg]
  rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases lt_trichotomy (x - 5 * y) 0 with h1 | h1 | h1 <;>
  rcases lt_trichotomy (x + 5 * y) 0 with h2 | h2 | h2 <;>
  simp only [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, h1, h2, Int.sign_zero] <;>
  split_ifs <;> omega

/-- The two-sided sum over `x ≡ 5y + u (10)` as the one-sided cone sum. -/
lemma n32_Th5hol_cone {u ε : ℤ} (hu : (u = 2 ∧ ε = 1) ∨ (u = 4 ∧ ε = -1)) (τ : ℂ)
    (hτ : 0 < τ.im) :
    let V : ℤ × ℤ → ℂ := fun p ↦ if 0 < p.1 ∧ |5 * p.2| < p.1 ∧
        (p.1 ^ 2 - 5 * p.2 ^ 2 - 4 * ε) % 20 = 0 then
      (((-1 : ℤ) ^ (p.1 / 5).natAbs : ℤ) : ℂ) *
        cexp (2 * π * I * τ * (((p.1 ^ 2 - 5 * p.2 ^ 2 : ℤ) : ℂ) / 20)) else 0
    Summable V ∧ Th5hol u τ = ∑' p, V p := by
  intro V
  obtain ⟨hs, h⟩ := Th5hol_eq u τ hτ
  set f : ℤ × ℤ → ℂ := fun p ↦
    if (p.1 - 5 * p.2 - u) % 10 = 0 then (-1 : ℂ) ^ p.2 * hH5 τ p / 2 else 0
  have hf : Summable f := by
    have hs2 : Summable fun p : ℤ × ℤ ↦ (-1 : ℂ) ^ p.2 * hH5 τ (5 * p.2 + u + 10 * p.1, p.2) / 2 :=
      hs.div_const 2
    have hi : Function.Injective fun p : ℤ × ℤ ↦ (5 * p.2 + u + 10 * p.1, p.2) := by
      intro p q hpq; simp only [Prod.mk.injEq] at hpq; ext <;> omega
    refine (hi.summable_iff (f := f) ?_).1 ?_
    · intro p hp
      simp only [f]
      rw [if_neg]
      intro h0
      exact hp ⟨((p.1 - 5 * p.2 - u) / 10, p.2), by ext <;> simp only; omega⟩
    · refine hs2.congr fun p ↦ ?_
      simp only [Function.comp_apply, f]
      rw [if_pos (by omega)]
  have e1 : Th5hol u τ = ∑' p, f p := by
    rw [h, ← tsum_div_const, tsum_progression5 u (fun p ↦ (-1 : ℂ) ^ p.2 * hH5 τ p / 2)]
  have hkey : ∀ p, f p + f (-p) = V p + V (-p) := by
    rintro ⟨x, y⟩
    have k := n32_key5 hu x y
    simp only [f, V, hH5, Prod.fst_neg, Prod.snd_neg, n32_exp_neg]
    rw [n32_neg_one_zpow, n32_neg_one_zpow (-y)]
    set E := cexp (2 * π * I * τ * (((x ^ 2 - 5 * y ^ 2 : ℤ) : ℂ) / 20))
    have k' := congrArg (fun n : ℤ ↦ (n : ℂ) * E / 2) k
    split_ifs at k' ⊢ <;> push_cast at k' ⊢ <;> linear_combination k'
  have hV : ∀ p, V p = if 0 < p.1 then f p + f (-p) else 0 := by
    intro p
    split_ifs with hp
    · have h0 : V (-p) = 0 := by
        simp only [V, Prod.fst_neg]; rw [if_neg (by intro h; linarith [h.1])]
      rw [hkey p, h0, add_zero]
    · simp only [V]; rw [if_neg (by intro h; exact hp h.1)]
  obtain ⟨hVs, hfV⟩ := tsum_symm hf hkey hV
  exact ⟨hVs, e1.trans hfV⟩

/-- Membership in `n25_coneSet M`. -/
lemma n32_mem_coneSet {M : ℕ} {p : ℤ × ℤ} :
    p ∈ n25_coneSet M ↔ p.1 ^ 2 - 5 * p.2 ^ 2 = 4 * (M : ℤ) ∧ 0 < p.1 ∧ |5 * p.2| < p.1 := by
  simp only [n25_coneSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, -⟩, -⟩, h2, h3⟩
    exact ⟨h2, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have h4 := abs_lt.mp h3
    have h5 : 25 * p.2 ^ 2 < p.1 ^ 2 := by nlinarith
    have h6 : p.1 ^ 2 < 5 * M := by nlinarith
    have h7 : p.1 ≤ p.1 ^ 2 := by nlinarith
    have h8 : |p.2| ≤ p.2 ^ 2 := by
      rcases abs_cases p.2 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith [sq_nonneg (p.2 + 1),
        sq_nonneg (p.2 - 1)]
    have h9 := abs_le.mp (h8.trans (by nlinarith : p.2 ^ 2 ≤ (M : ℤ)))
    exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, h1, h3⟩

/-- Grouping the `ℚ(√5)` cone sum into a `q`-series. -/
lemma n32_cone5_group {u ε : ℤ} (hu : (u = 2 ∧ ε = 1) ∨ (u = 4 ∧ ε = -1)) (τ : ℂ)
    (V : ℤ × ℤ → ℂ)
    (hV : V = fun p ↦ if 0 < p.1 ∧ |5 * p.2| < p.1 ∧ (p.1 ^ 2 - 5 * p.2 ^ 2 - 4 * ε) % 20 = 0
      then (((-1 : ℤ) ^ (p.1 / 5).natAbs : ℤ) : ℂ) *
        cexp (2 * π * I * τ * (((p.1 ^ 2 - 5 * p.2 ^ 2 : ℤ) : ℂ) / 20)) else 0)
    (hVs : Summable V) :
    ∑' p, V p = cexp (2 * π * I * τ * ε / 5) * ∑' n : ℕ,
      (n25_cone5 ((5 * (n : ℤ) + ε).toNat) : ℂ) * cexp (2 * π * I * τ * n) := by
  set μ : ℤ × ℤ → ℕ := fun p ↦ ((p.1 ^ 2 - 5 * p.2 ^ 2 - 4 * ε) / 20).toNat
  set w : ℤ × ℤ → ℂ := fun p ↦ if 0 < p.1 ∧ |5 * p.2| < p.1 ∧
    (p.1 ^ 2 - 5 * p.2 ^ 2 - 4 * ε) % 20 = 0 then (((-1 : ℤ) ^ (p.1 / 5).natAbs : ℤ) : ℂ) else 0
  have hpos : ∀ p : ℤ × ℤ, 0 < p.1 → |5 * p.2| < p.1 → 0 < p.1 ^ 2 - 5 * p.2 ^ 2 := by
    intro p h1 h2
    have h3 := abs_lt.1 h2
    nlinarith
  have hμ : ∀ p : ℤ × ℤ, 0 < p.1 → |5 * p.2| < p.1 → (p.1 ^ 2 - 5 * p.2 ^ 2 - 4 * ε) % 20 = 0 →
      p.1 ^ 2 - 5 * p.2 ^ 2 = 20 * (μ p : ℤ) + 4 * ε ∧ (ε = -1 → 1 ≤ μ p) := by
    intro p h1 h2 h3
    have h4 := hpos p h1 h2
    simp only [μ]
    rw [Int.toNat_of_nonneg (by rcases hu with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega)]
    rcases hu with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega
  have hM : ∀ p : ℤ × ℤ, 0 < p.1 → |5 * p.2| < p.1 → (p.1 ^ 2 - 5 * p.2 ^ 2 - 4 * ε) % 20 = 0 →
      p ∈ n25_coneSet ((5 * (μ p : ℤ) + ε).toNat) := by
    intro p h1 h2 h3
    obtain ⟨h4, h5⟩ := hμ p h1 h2 h3
    rw [n32_mem_coneSet, Int.toNat_of_nonneg (by rcases hu with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega)]
    exact ⟨by linarith, h1, h2⟩
  have hVw : ∀ p, V p = cexp (2 * π * I * τ * ε / 5) * (w p * cexp (2 * π * I * τ * (μ p : ℂ)))
      := by
    intro p
    rw [hV]
    simp only [w]
    split_ifs with hp
    · rw [(hμ p hp.1 hp.2.1 hp.2.2).1, mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast; ring
    · simp
  have hws : Summable fun p ↦ w p * cexp (2 * π * I * τ * (μ p : ℂ)) := by
    refine (hVs.mul_left (cexp (-(2 * π * I * τ * ε / 5)))).congr fun p ↦ ?_
    rw [hVw p, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  rw [tsum_congr hVw, tsum_mul_left,
    tsum_fiber (fun n ↦ n25_coneSet ((5 * (n : ℤ) + ε).toNat)) _ _ τ hws]
  · congr 1
    refine tsum_congr fun n ↦ ?_
    congr 1
    simp only [n25_cone5]
    push_cast
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [n32_mem_coneSet] at hp
    simp only [w]
    rw [if_pos ⟨hp.2.1, hp.2.2, by
      have : (0 : ℤ) ≤ 5 * n + ε := by
        rcases hu with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · omega
        · rcases Nat.eq_zero_or_pos n with h0 | h0
          · exfalso
            subst h0
            have h5 := hpos p hp.2.1 hp.2.2
            simp at hp
            omega
          · omega
      rw [Int.toNat_of_nonneg this] at hp
      rw [hp.1]; omega⟩]
    push_cast; rfl
  · intro p hp
    simp only [w] at hp
    split_ifs at hp with hc
    · exact hM p hc.1 hc.2.1 hc.2.2
    · exact absurd rfl hp
  · intro n p hp
    rw [n32_mem_coneSet] at hp
    have h5 := hpos p hp.2.1 hp.2.2
    simp only [μ]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      rcases hu with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp at hp <;> omega
    · rw [hp.1, Int.toNat_of_nonneg (by rcases hu with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega)]
      rcases hu with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega

/-- **The holomorphic part of `Θ̂_φ`**: `Θ₂(τ) = q^{1/5}·Σ_{n≥0} n25_cone5(5n + 1)·qⁿ`. -/
theorem n32_Th5hol_phi (τ : ℂ) (hτ : 0 < τ.im) :
    Th5hol 2 τ = cexp (2 * π * I * τ / 5) * ∑' n : ℕ, (n25_cone5 (5 * n + 1) : ℂ) *
      cexp (2 * π * I * τ * n) := by
  have hu : ((2 : ℤ) = 2 ∧ (1 : ℤ) = 1) ∨ ((2 : ℤ) = 4 ∧ (1 : ℤ) = -1) := Or.inl ⟨rfl, rfl⟩
  obtain ⟨hVs, h⟩ := n32_Th5hol_cone hu τ hτ
  rw [h, n32_cone5_group hu τ _ rfl hVs]
  have e : ∀ n : ℕ, (5 * (n : ℤ) + 1).toNat = 5 * n + 1 := fun n ↦ by omega
  simp only [e]
  congr 2
  push_cast; ring

/-- **The holomorphic part of `Θ̂_ψ`**: `Θ₄(τ) = q^{−1/5}·Σ_{n≥0} n25_cone5(5n − 1)·qⁿ`
(`5n − 1` in `ℕ`). -/
theorem n32_Th5hol_psi (τ : ℂ) (hτ : 0 < τ.im) :
    Th5hol 4 τ = cexp (-(2 * π * I * τ / 5)) * ∑' n : ℕ, (n25_cone5 (5 * n - 1) : ℂ) *
      cexp (2 * π * I * τ * n) := by
  have hu : ((4 : ℤ) = 2 ∧ (-1 : ℤ) = 1) ∨ ((4 : ℤ) = 4 ∧ (-1 : ℤ) = -1) := Or.inr ⟨rfl, rfl⟩
  obtain ⟨hVs, h⟩ := n32_Th5hol_cone hu τ hτ
  rw [h, n32_cone5_group hu τ _ rfl hVs]
  have e : ∀ n : ℕ, (5 * (n : ℤ) + -1).toNat = 5 * n - 1 := fun n ↦ by omega
  simp only [e]
  congr 2
  push_cast; ring

end MockTheta.N32
