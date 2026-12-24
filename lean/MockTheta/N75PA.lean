module

public import MockTheta.N75MT183
import Mathlib.Tactic

/-!
# v179 Theorem 183 (b): real inequalities

Real lemmas for the two-variable contour argument of Theorem 183 (b) of v179: the definitions of
`Ψ` and `S_HH`, absorbing a linear term into a Gaussian (`n75_p_absorb`), the positive definite
form, the cross term `−t·b·Re((Nk + r)(Nl + r′))`, the convex function `ψ` of the `H × L` part and
the bound `χ ≤ −c(Θ + Θ′)` of the `L × L` part (along rays from the origin).
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

/-- `Ψ(U, U′) = −αU²/2 − bUU′ − γU′²/2 + R(U; Θ₁) + R(U′; Θ₂)`, `Θ₁ = π/(2α − 1)`,
`Θ₂ = π/(2γ − 1)`. -/
def n75_p_Psi (α b γ : ℤ) (U U' : ℝ) : ℝ :=
  -(α * U ^ 2 / 2) - b * U * U' - γ * U' ^ 2 / 2 + n75_R U (n75_Θ0 α) + n75_R U' (n75_Θ0 γ)

/-- The constant `αΘ₁²/2 + |b|Θ₁Θ₂ + γΘ₂²/2 − π(Θ₁ + Θ₂)` of `S_HH`. -/
def n75_p_kHH (α b γ : ℤ) : ℝ :=
  α * n75_Θ0 α ^ 2 / 2 + |(b : ℝ)| * n75_Θ0 α * n75_Θ0 γ + γ * n75_Θ0 γ ^ 2 / 2 -
    π * (n75_Θ0 α + n75_Θ0 γ)

/-- `S_HH = sup_{U,U′≥0} Ψ(U, U′) + αΘ₁²/2 + |b|Θ₁Θ₂ + γΘ₂²/2 − π(Θ₁ + Θ₂)` (v179). -/
def n75_p_SHH (α b γ : ℤ) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ n75_p_Psi α b γ p.1 p.2) '' (Set.Ici 0 ×ˢ Set.Ici 0)) + n75_p_kHH α b γ

/-- `S° = max(S_HH, W(α), W(γ))` (v179). -/
def n75_p_Sdeg (α b γ : ℤ) : ℝ := max (n75_p_SHH α b γ) (max (n75_Walpha α) (n75_Walpha γ))

/-- The positive definite form: `−αU²/2 − bUU′ − γU′²/2 ≤ −(U² + U′²)/(2(α + γ))`. -/
lemma n75_p_pd {α b γ : ℤ} (hα : 0 < α) (hγ : 0 < γ) (hb : b ^ 2 < α * γ) (U U' : ℝ) :
    -(α * U ^ 2 / 2) - b * U * U' - γ * U' ^ 2 / 2 ≤ -((U ^ 2 + U' ^ 2) / (2 * (α + γ))) := by
  have hdet : (1 : ℝ) ≤ α * γ - b ^ 2 := by
    have : (1 : ℤ) ≤ α * γ - b ^ 2 := by omega
    exact_mod_cast this
  have ha' : (0 : ℝ) < α := by exact_mod_cast hα
  have hc' : (0 : ℝ) < γ := by exact_mod_cast hγ
  have hQ : (U ^ 2 + U' ^ 2) / (α + γ) ≤ α * U ^ 2 + 2 * b * U * U' + γ * U' ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg ((α : ℝ) * U + b * U'), sq_nonneg ((b : ℝ) * U + γ * U'),
      mul_nonneg (sub_nonneg.2 hdet) (add_nonneg (sq_nonneg U) (sq_nonneg U'))]
  have e : (U ^ 2 + U' ^ 2) / (2 * (α + γ)) = (U ^ 2 + U' ^ 2) / (α + γ) / 2 := by
    rw [div_div, mul_comm]
  rw [e]
  linarith

lemma n75_p_SHH_bdd {α b γ : ℤ} (hα : 0 < α) (hγ : 0 < γ) (hb : b ^ 2 < α * γ) :
    BddAbove ((fun p : ℝ × ℝ ↦ n75_p_Psi α b γ p.1 p.2) '' (Set.Ici 0 ×ˢ Set.Ici 0)) := by
  refine ⟨2 * (π ^ 2 / 3), ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  simp only [Set.mem_prod, Set.mem_Ici] at hp
  have h1 := n75_R_le hp.1 (n75_Θ0 α)
  have h2 := n75_R_le hp.2 (n75_Θ0 γ)
  have h3 := n75_p_pd hα hγ hb p.1 p.2
  have h4 : 0 ≤ (p.1 ^ 2 + p.2 ^ 2) / (2 * (α + γ)) := by
    have : (0 : ℝ) < α := by exact_mod_cast hα
    have : (0 : ℝ) < γ := by exact_mod_cast hγ
    positivity
  unfold n75_p_Psi
  linarith

/-- `Ψ(U, U′) + const ≤ S_HH` for `U, U′ ≥ 0`. -/
lemma n75_p_le_SHH {α b γ : ℤ} (hα : 0 < α) (hγ : 0 < γ) (hb : b ^ 2 < α * γ) {U U' : ℝ}
    (hU : 0 ≤ U) (hU' : 0 ≤ U') : n75_p_Psi α b γ U U' + n75_p_kHH α b γ ≤ n75_p_SHH α b γ := by
  unfold n75_p_SHH
  have := le_csSup (n75_p_SHH_bdd hα hγ hb) ⟨(U, U'), ⟨hU, hU'⟩, rfl⟩
  linarith

/-- `−αU²/2 + R(U; Θ₁) + αΘ₁²/2 − πΘ₁ ≤ W(α)` for `U ≥ 0`. -/
lemma n75_p_le_Walpha {α : ℤ} (hα : 0 < α) {U : ℝ} (hU : 0 ≤ U) :
    -(α * U ^ 2 / 2) + n75_R U (n75_Θ0 α) + n75_κ0 α ≤ n75_Walpha α := by
  unfold n75_Walpha
  have hbdd : BddAbove ((fun U : ℝ ↦ -(α * U ^ 2 / 2) + n75_R U (n75_Θ0 α)) '' Set.Ici 0) := by
    refine ⟨π ^ 2 / 3, ?_⟩
    rintro _ ⟨V, hV, rfl⟩
    have := n75_R_le (Set.mem_Ici.1 hV) (n75_Θ0 α)
    have : (0 : ℝ) ≤ α * V ^ 2 / 2 := by
      have : (0 : ℝ) < α := by exact_mod_cast hα
      positivity
    simp only
    linarith
  have := le_csSup hbdd ⟨U, hU, rfl⟩
  simp only at this
  linarith

/-- **Absorbing a linear term.** If `X ≤ S` and `X ≤ C₀ − λs²` (`λ > 0`, `s ≥ 0`), then for
`0 < T ≤ N`: `X/T + cs ≤ S/T + C′ − s` with `C′` independent of `T`. -/
lemma n75_p_absorb {X S C0 lam c T Nsq s : ℝ} (hX1 : X ≤ S) (hX2 : X ≤ C0 - lam * s ^ 2)
    (hlam : 0 < lam) (hT : 0 < T) (hTN : T ≤ Nsq) :
    X / T + c * s ≤ S / T + ((C0 - S) / Nsq + (|c| + 1) ^ 2 * Nsq / (4 * lam)) - s := by
  have hN : 0 < Nsq := hT.trans_le hTN
  have h1 : (X - S) / T ≤ (X - S) / Nsq := by
    rw [div_le_div_iff₀ hT hN]
    nlinarith
  have h2 : (X - S) / Nsq ≤ (C0 - S - lam * s ^ 2) / Nsq :=
    div_le_div_of_nonneg_right (by linarith) hN.le
  have h3 : (|c| + 1) * |s| ≤ lam * s ^ 2 / Nsq + (|c| + 1) ^ 2 * Nsq / (4 * lam) := by
    have e : lam * s ^ 2 / Nsq + (|c| + 1) ^ 2 * Nsq / (4 * lam) - (|c| + 1) * |s| =
        (2 * lam * |s| - (|c| + 1) * Nsq) ^ 2 / (4 * lam * Nsq) := by
      field_simp
      rw [← sq_abs s]
      ring
    have : 0 ≤ (2 * lam * |s| - (|c| + 1) * Nsq) ^ 2 / (4 * lam * Nsq) := by positivity
    linarith
  have h4 : c * s + s ≤ (|c| + 1) * |s| := by
    have := le_abs_self (c * s + s)
    have h5 : |c * s + s| ≤ (|c| + 1) * |s| := by
      calc |c * s + s| ≤ |c * s| + |s| := abs_add_le _ _
        _ = (|c| + 1) * |s| := by rw [abs_mul]; ring
    linarith
  have e1 : X / T = S / T + (X - S) / T := by ring
  have e2 : (C0 - S - lam * s ^ 2) / Nsq = (C0 - S) / Nsq - lam * s ^ 2 / Nsq := by ring
  linarith

/-- **The cross term.** With `x = Nκ + r`, `x′ = Nκ′ + r′`, `U = N²tκ`, `Θ = N²t|τ|`, for
`κ, κ′ ≥ −J − ½`, `0 ≤ r, r′ < N`, `0 < t ≤ 1`:
`−tb(xx′ − N²ττ′) ≤ (−bU⁺U′⁺ + |b|ΘΘ′)/(N²t) + |b|(J + 2)(U⁺ + U′⁺) + |b|(2J + 3)²N²`. -/
lemma n75_p_cross {Nr t κ κ' τ τ' r r' : ℝ} (J : ℕ) (b : ℤ) (hN : 0 < Nr) (ht : 0 < t)
    (ht1 : t ≤ 1) (hκ : -(J : ℝ) - 1 / 2 ≤ κ) (hκ' : -(J : ℝ) - 1 / 2 ≤ κ') (hr : 0 ≤ r)
    (hrN : r < Nr) (hr' : 0 ≤ r') (hrN' : r' < Nr) :
    -(t * (b * ((Nr * κ + r) * (Nr * κ' + r') - (Nr * τ) * (Nr * τ')))) ≤
      (-(b * max (Nr ^ 2 * t * κ) 0 * max (Nr ^ 2 * t * κ') 0) +
          |(b : ℝ)| * (Nr ^ 2 * t * |τ|) * (Nr ^ 2 * t * |τ'|)) / (Nr ^ 2 * t) +
        |(b : ℝ)| * (J + 2) * (max (Nr ^ 2 * t * κ) 0 + max (Nr ^ 2 * t * κ') 0) +
        |(b : ℝ)| * (2 * J + 3) ^ 2 * Nr ^ 2 := by
  have hT : 0 < Nr ^ 2 * t := by positivity
  set U := Nr ^ 2 * t * κ with hU
  set U' := Nr ^ 2 * t * κ' with hU'
  have hJ : (0 : ℝ) ≤ J := J.cast_nonneg
  have hb0 : 0 ≤ |(b : ℝ)| := abs_nonneg _
  -- the imaginary part
  have him : t * (b * ((Nr * τ) * (Nr * τ'))) ≤
      |(b : ℝ)| * (Nr ^ 2 * t * |τ|) * (Nr ^ 2 * t * |τ'|) / (Nr ^ 2 * t) := by
    have e : |(b : ℝ)| * (Nr ^ 2 * t * |τ|) * (Nr ^ 2 * t * |τ'|) / (Nr ^ 2 * t) =
        t * (|(b : ℝ)| * (Nr ^ 2 * (|τ| * |τ'|))) := by field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ ht.le
    have : (b : ℝ) * ((Nr * τ) * (Nr * τ')) = b * (Nr ^ 2 * (τ * τ')) := by ring
    rw [this]
    calc (b : ℝ) * (Nr ^ 2 * (τ * τ')) ≤ |(b : ℝ) * (Nr ^ 2 * (τ * τ'))| := le_abs_self _
      _ = |(b : ℝ)| * (Nr ^ 2 * (|τ| * |τ'|)) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Nr ^ 2)]
  -- the real part
  have e1 : t * ((Nr * κ + r) * (Nr * κ' + r')) =
      U * U' / (Nr ^ 2 * t) + U * r' / Nr + U' * r / Nr + t * r * r' := by
    rw [hU, hU']; field_simp; ring
  -- `|U r'/N| ≤ |U|` etc.
  have hUr : |U * r' / Nr| ≤ |U| := by
    rw [abs_div, abs_mul, abs_of_nonneg hr', abs_of_pos hN, div_le_iff₀ hN]
    exact mul_le_mul_of_nonneg_left hrN'.le (abs_nonneg _)
  have hUr' : |U' * r / Nr| ≤ |U'| := by
    rw [abs_div, abs_mul, abs_of_nonneg hr, abs_of_pos hN, div_le_iff₀ hN]
    exact mul_le_mul_of_nonneg_left hrN.le (abs_nonneg _)
  have htrr : |t * r * r'| ≤ Nr ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos ht, abs_of_nonneg hr, abs_of_nonneg hr']
    have : r * r' ≤ Nr * Nr := mul_le_mul hrN.le hrN'.le hr' hN.le
    nlinarith
  -- `|U| ≤ U⁺ + (J + ½)N²` and the product
  have hUabs : ∀ {κ₀ : ℝ}, -(J : ℝ) - 1 / 2 ≤ κ₀ →
      |Nr ^ 2 * t * κ₀| ≤ max (Nr ^ 2 * t * κ₀) 0 + (J + 1 / 2) * Nr ^ 2 := by
    intro κ₀ hκ₀
    rcases le_total 0 κ₀ with h | h
    · rw [abs_of_nonneg (by positivity), max_eq_left (by positivity)]
      have : 0 ≤ ((J : ℝ) + 1 / 2) * Nr ^ 2 := by positivity
      linarith
    · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hT.le h)]
      have : -(Nr ^ 2 * t * κ₀) ≤ (J + 1 / 2) * Nr ^ 2 := by
        have h1 : -(Nr ^ 2 * t * κ₀) = Nr ^ 2 * t * (-κ₀) := by ring
        rw [h1]
        calc Nr ^ 2 * t * (-κ₀) ≤ Nr ^ 2 * 1 * (J + 1 / 2) := by
              gcongr
              · nlinarith
              · linarith
          _ = _ := by ring
      have := le_max_right (Nr ^ 2 * t * κ₀) 0
      linarith
  have hsmall : ∀ {κ₀ : ℝ}, -(J : ℝ) - 1 / 2 ≤ κ₀ → κ₀ ≤ 0 →
      |Nr ^ 2 * t * κ₀| ≤ (J + 1 / 2) * (Nr ^ 2 * t) := by
    intro κ₀ hκ₀ h
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hT.le h)]
    nlinarith
  have hprod : -(b * (U * U')) / (Nr ^ 2 * t) ≤
      -(b * max U 0 * max U' 0) / (Nr ^ 2 * t) + |(b : ℝ)| * (J + 1) * (|U| + |U'|) := by
    rcases le_total 0 κ with h | h
    · rcases le_total 0 κ' with h' | h'
      · rw [max_eq_left (by positivity : 0 ≤ U), max_eq_left (by positivity : 0 ≤ U')]
        have : 0 ≤ |(b : ℝ)| * (J + 1) * (|U| + |U'|) := by positivity
        have e : -((b : ℝ) * (U * U')) / (Nr ^ 2 * t) = -(b * U * U') / (Nr ^ 2 * t) := by ring
        linarith
      · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hT.le h' : U' ≤ 0)]
        have hs := hsmall hκ' h'
        have e : -((b : ℝ) * max U 0 * 0) / (Nr ^ 2 * t) = 0 := by ring
        rw [e, zero_add]
        have : |-(b * (U * U')) / (Nr ^ 2 * t)| ≤ |(b : ℝ)| * (J + 1 / 2) * |U| := by
          rw [abs_div, abs_of_pos hT, div_le_iff₀ hT, abs_neg, abs_mul, abs_mul]
          calc |(b : ℝ)| * (|U| * |U'|) ≤ |(b : ℝ)| * (|U| * ((J + 1 / 2) * (Nr ^ 2 * t))) := by
                gcongr
            _ = _ := by ring
        have h2 := le_abs_self (-(b * (U * U')) / (Nr ^ 2 * t))
        have : |(b : ℝ)| * (J + 1 / 2) * |U| ≤ |(b : ℝ)| * (J + 1) * (|U| + |U'|) := by
          have h5 : |(b : ℝ)| * (J + 1 / 2) * |U| ≤ |(b : ℝ)| * (J + 1) * |U| := by
            gcongr; linarith
          have h6 : |(b : ℝ)| * (J + 1) * |U| ≤ |(b : ℝ)| * (J + 1) * (|U| + |U'|) := by
            gcongr; linarith [abs_nonneg U, abs_nonneg U']
          exact h5.trans h6
        linarith
    · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hT.le h : U ≤ 0)]
      have hs := hsmall hκ h
      have e : -((b : ℝ) * 0 * max U' 0) / (Nr ^ 2 * t) = 0 := by ring
      rw [e, zero_add]
      have : |-(b * (U * U')) / (Nr ^ 2 * t)| ≤ |(b : ℝ)| * (J + 1 / 2) * |U'| := by
        rw [abs_div, abs_of_pos hT, div_le_iff₀ hT, abs_neg, abs_mul, abs_mul]
        calc |(b : ℝ)| * (|U| * |U'|) ≤ |(b : ℝ)| * (((J + 1 / 2) * (Nr ^ 2 * t)) * |U'|) := by
              gcongr
          _ = _ := by ring
      have h2 := le_abs_self (-(b * (U * U')) / (Nr ^ 2 * t))
      have : |(b : ℝ)| * (J + 1 / 2) * |U'| ≤ |(b : ℝ)| * (J + 1) * (|U| + |U'|) := by
        have h5 : |(b : ℝ)| * (J + 1 / 2) * |U'| ≤ |(b : ℝ)| * (J + 1) * |U'| := by
          gcongr; linarith
        have h6 : |(b : ℝ)| * (J + 1) * |U'| ≤ |(b : ℝ)| * (J + 1) * (|U| + |U'|) := by
          gcongr; linarith [abs_nonneg U, abs_nonneg U']
        exact h5.trans h6
      linarith
  have hA := hUabs hκ
  have hA' := hUabs hκ'
  rw [← hU] at hA
  rw [← hU'] at hA'
  -- combine
  have hreal : -(t * (b * ((Nr * κ + r) * (Nr * κ' + r')))) ≤
      -(b * max U 0 * max U' 0) / (Nr ^ 2 * t) + |(b : ℝ)| * (J + 2) * (|U| + |U'|) +
        |(b : ℝ)| * Nr ^ 2 := by
    have e2 : -(t * (b * ((Nr * κ + r) * (Nr * κ' + r')))) =
        -(b * (U * U')) / (Nr ^ 2 * t) - b * (U * r' / Nr) - b * (U' * r / Nr) -
          b * (t * r * r') := by
      have := e1
      rw [show t * (b * ((Nr * κ + r) * (Nr * κ' + r'))) =
        b * (t * ((Nr * κ + r) * (Nr * κ' + r'))) by ring, this]
      ring
    rw [e2]
    have t1 : -(b * (U * r' / Nr)) ≤ |(b : ℝ)| * |U| :=
      (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hUr (abs_nonneg _))
    have t2 : -(b * (U' * r / Nr)) ≤ |(b : ℝ)| * |U'| :=
      (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hUr' (abs_nonneg _))
    have t3 : -(b * (t * r * r')) ≤ |(b : ℝ)| * Nr ^ 2 :=
      (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left htrr (abs_nonneg _))
    have : |(b : ℝ)| * (J + 1) * (|U| + |U'|) + |(b : ℝ)| * |U| + |(b : ℝ)| * |U'| =
        |(b : ℝ)| * (J + 2) * (|U| + |U'|) := by ring
    linarith
  have hfin : |(b : ℝ)| * (J + 2) * (|U| + |U'|) + |(b : ℝ)| * Nr ^ 2 ≤
      |(b : ℝ)| * (J + 2) * (max U 0 + max U' 0) + |(b : ℝ)| * (2 * J + 3) ^ 2 * Nr ^ 2 := by
    have h1 : |(b : ℝ)| * (J + 2) * (|U| + |U'|) ≤
        |(b : ℝ)| * (J + 2) * (max U 0 + max U' 0 + (2 * J + 1) * Nr ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    have h2 : |(b : ℝ)| * (J + 2) * ((2 * J + 1) * Nr ^ 2) + |(b : ℝ)| * Nr ^ 2 ≤
        |(b : ℝ)| * (2 * J + 3) ^ 2 * Nr ^ 2 := by
      have : (J + 2) * (2 * J + 1) + 1 ≤ ((2 : ℝ) * J + 3) ^ 2 := by nlinarith
      have hN2 : 0 ≤ Nr ^ 2 := by positivity
      calc |(b : ℝ)| * (J + 2) * ((2 * J + 1) * Nr ^ 2) + |(b : ℝ)| * Nr ^ 2 =
            |(b : ℝ)| * Nr ^ 2 * ((J + 2) * (2 * J + 1) + 1) := by ring
        _ ≤ |(b : ℝ)| * Nr ^ 2 * ((2 * J + 3) ^ 2) := by gcongr
        _ = _ := by ring
    nlinarith
  have e3 : -(t * (b * ((Nr * κ + r) * (Nr * κ' + r') - (Nr * τ) * (Nr * τ')))) =
      -(t * (b * ((Nr * κ + r) * (Nr * κ' + r')))) + t * (b * ((Nr * τ) * (Nr * τ'))) := by ring
  rw [e3, add_div]
  linarith

/-- **The convex function `ψ`.** For `A ≥ 0`, `0 ≤ x ≤ X`: `Ax² + Bx ≤ max(0, AX² + BX)`. -/
lemma n75_p_convex_le {A B x X : ℝ} (hA : 0 ≤ A) (hx : 0 ≤ x) (hxX : x ≤ X) :
    A * x ^ 2 + B * x ≤ max 0 (A * X ^ 2 + B * X) := by
  have h1 : A * x ^ 2 + B * x ≤ x * (A * X + B) := by
    have : A * x * x ≤ A * x * X := mul_le_mul_of_nonneg_left hxX (mul_nonneg hA hx)
    nlinarith
  rcases le_total (A * X + B) 0 with h | h
  · exact h1.trans ((mul_nonpos_of_nonneg_of_nonpos hx h).trans (le_max_left _ _))
  · refine h1.trans (le_trans ?_ (le_max_right _ _))
    calc x * (A * X + B) ≤ X * (A * X + B) := mul_le_mul_of_nonneg_right hxX h
      _ = A * X ^ 2 + B * X := by ring

/-- **`χ` along rays.** For `χ(x, y) = A₁x² + A₂y² + βxy − L(x + y)` with `A₁, A₂, β ≥ 0`, if
`χ ≤ −c₀` at the three corners `(Θ₁, 0)`, `(0, Θ₂)`, `(Θ₁, Θ₂)`, then
`χ(x, y) ≤ −c₀(x + y)/(Θ₁ + Θ₂)` on `[0, Θ₁] × [0, Θ₂]`. -/
lemma n75_p_ray {A₁ A₂ β L Θ₁ Θ₂ c₀ x y : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hβ : 0 ≤ β)
    (hΘ₁ : 0 < Θ₁) (hΘ₂ : 0 < Θ₂) (hc0 : 0 ≤ c₀)
    (h10 : A₁ * Θ₁ ^ 2 - L * Θ₁ ≤ -c₀) (h01 : A₂ * Θ₂ ^ 2 - L * Θ₂ ≤ -c₀)
    (h11 : A₁ * Θ₁ ^ 2 + A₂ * Θ₂ ^ 2 + β * Θ₁ * Θ₂ - L * (Θ₁ + Θ₂) ≤ -c₀)
    (hx : 0 ≤ x) (hx1 : x ≤ Θ₁) (hy : 0 ≤ y) (hy1 : y ≤ Θ₂) :
    A₁ * x ^ 2 + A₂ * y ^ 2 + β * x * y - L * (x + y) ≤ -(c₀ * (x + y) / (Θ₁ + Θ₂)) := by
  -- the general step: on the edge `x = Θ₁` (resp. `y = Θ₂`) and then along the ray
  have key : ∀ {A₁ A₂ Θ₁ Θ₂ x y : ℝ}, 0 ≤ A₁ → 0 ≤ A₂ → 0 < Θ₁ → 0 < Θ₂ →
      A₁ * Θ₁ ^ 2 - L * Θ₁ ≤ -c₀ →
      A₁ * Θ₁ ^ 2 + A₂ * Θ₂ ^ 2 + β * Θ₁ * Θ₂ - L * (Θ₁ + Θ₂) ≤ -c₀ →
      0 < x → x ≤ Θ₁ → 0 ≤ y → y * Θ₁ ≤ x * Θ₂ →
      A₁ * x ^ 2 + A₂ * y ^ 2 + β * x * y - L * (x + y) ≤ -(c₀ * (x + y) / (Θ₁ + Θ₂)) := by
    intro A₁ A₂ Θ₁ Θ₂ x y hA₁ hA₂ hΘ₁ hΘ₂ h10 h11 hx hx1 hy hyx
    set s := x / Θ₁ with hs
    set u := y * Θ₁ / x with hu
    have hs0 : 0 < s := div_pos hx hΘ₁
    have hs1 : s ≤ 1 := (div_le_one hΘ₁).2 hx1
    have hu0 : 0 ≤ u := by positivity
    have huΘ : u ≤ Θ₂ := by rw [hu, div_le_iff₀ hx]; linarith
    have hxs : x = s * Θ₁ := by rw [hs]; field_simp
    have hys : y = s * u := by rw [hs, hu]; field_simp
    -- the edge
    have hedge : A₁ * Θ₁ ^ 2 + A₂ * u ^ 2 + β * Θ₁ * u - L * (Θ₁ + u) ≤ -c₀ := by
      have hl : A₂ * u ^ 2 ≤ A₂ * u * Θ₂ := by
        have := mul_le_mul_of_nonneg_left huΘ (mul_nonneg hA₂ hu0); nlinarith
      -- convex combination of the two corners with weight `u/Θ₂`
      have hw0 : 0 ≤ u / Θ₂ := by positivity
      have hw1 : u / Θ₂ ≤ 1 := (div_le_one hΘ₂).2 huΘ
      have hcomb : A₁ * Θ₁ ^ 2 - L * Θ₁ + (u / Θ₂) * (A₂ * Θ₂ ^ 2 + β * Θ₁ * Θ₂ - L * Θ₂) ≤
          -c₀ := by
        have e : A₁ * Θ₁ ^ 2 - L * Θ₁ + (u / Θ₂) * (A₂ * Θ₂ ^ 2 + β * Θ₁ * Θ₂ - L * Θ₂) =
            (1 - u / Θ₂) * (A₁ * Θ₁ ^ 2 - L * Θ₁) +
              (u / Θ₂) * (A₁ * Θ₁ ^ 2 + A₂ * Θ₂ ^ 2 + β * Θ₁ * Θ₂ - L * (Θ₁ + Θ₂)) := by ring
        rw [e]
        have h1 : (1 - u / Θ₂) * (A₁ * Θ₁ ^ 2 - L * Θ₁) ≤ (1 - u / Θ₂) * -c₀ :=
          mul_le_mul_of_nonneg_left h10 (by linarith)
        have h2 : (u / Θ₂) * (A₁ * Θ₁ ^ 2 + A₂ * Θ₂ ^ 2 + β * Θ₁ * Θ₂ - L * (Θ₁ + Θ₂)) ≤
            (u / Θ₂) * -c₀ := mul_le_mul_of_nonneg_left h11 hw0
        nlinarith
      have e2 : (u / Θ₂) * (A₂ * Θ₂ ^ 2 + β * Θ₁ * Θ₂ - L * Θ₂) = A₂ * u * Θ₂ + β * Θ₁ * u - L * u
        := by field_simp
      rw [e2] at hcomb
      nlinarith
    -- along the ray
    have hQ : 0 ≤ A₁ * Θ₁ ^ 2 + A₂ * u ^ 2 + β * Θ₁ * u := by positivity
    have hray : A₁ * x ^ 2 + A₂ * y ^ 2 + β * x * y - L * (x + y) ≤ s * (-c₀) := by
      rw [hxs, hys]
      have e : A₁ * (s * Θ₁) ^ 2 + A₂ * (s * u) ^ 2 + β * (s * Θ₁) * (s * u) -
          L * (s * Θ₁ + s * u) = s * (s * (A₁ * Θ₁ ^ 2 + A₂ * u ^ 2 + β * Θ₁ * u) -
            L * (Θ₁ + u)) := by ring
      rw [e]
      apply mul_le_mul_of_nonneg_left _ hs0.le
      have : s * (A₁ * Θ₁ ^ 2 + A₂ * u ^ 2 + β * Θ₁ * u) ≤
          A₁ * Θ₁ ^ 2 + A₂ * u ^ 2 + β * Θ₁ * u := mul_le_of_le_one_left hQ hs1
      linarith
    have hsum : (x + y) / (Θ₁ + Θ₂) ≤ s := by
      rw [div_le_iff₀ (by linarith), hxs, hys]
      have := mul_le_mul_of_nonneg_left huΘ hs0.le
      linarith
    have : c₀ * ((x + y) / (Θ₁ + Θ₂)) ≤ c₀ * s := mul_le_mul_of_nonneg_left hsum hc0
    rw [mul_div_assoc]
    linarith
  rcases le_total (y * Θ₁) (x * Θ₂) with h | h
  · rcases eq_or_lt_of_le hx with hx0 | hx0
    · subst hx0
      have : y = 0 := by nlinarith
      subst this
      simp
    · exact key hA₁ hA₂ hΘ₁ hΘ₂ h10 h11 hx0 hx1 hy h
  · rcases eq_or_lt_of_le hy with hy0 | hy0
    · subst hy0
      have : x = 0 := by nlinarith
      subst this
      simp
    · have h11' : A₂ * Θ₂ ^ 2 + A₁ * Θ₁ ^ 2 + β * Θ₂ * Θ₁ - L * (Θ₂ + Θ₁) ≤ -c₀ := by linarith
      have := key (x := y) (y := x) hA₂ hA₁ hΘ₂ hΘ₁ h01 h11' hy0 hy1 hx (by linarith)
      have e1 : A₁ * x ^ 2 + A₂ * y ^ 2 + β * x * y - L * (x + y) =
          A₂ * y ^ 2 + A₁ * x ^ 2 + β * y * x - L * (y + x) := by ring
      rw [e1, show x + y = y + x by ring, show Θ₁ + Θ₂ = Θ₂ + Θ₁ by ring]
      exact this

end MockTheta.N75
