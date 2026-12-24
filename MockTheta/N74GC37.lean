module

public import MockTheta.N74GT162
import Mathlib.Tactic

/-!
# v170 Corollary 37: the Rogers–Ramanujan continued fraction at roots of even order

`K(ζ) = 1 + ζ/(1 + ζ²/(1 + ⋯))` with the approximants `f_n = S_n(1)`, `S_n = A₀ ⋯ A_{n−1}`
(`n6_v170_S`), i.e. `f_n = num_n/den_n` with `num_n = D_{n+2}`, `den_n = e_{n+2}`.

* `D_{κ+N} = D_{N+1} D_κ + D_N e_κ`, `e_{κ+N} = e_{N+1} D_κ + e_N e_κ` (`n74_g_shift`), so the
  combinations `G_λ(κ) = e_{N+1} D_κ − (D_{N+1} − λ) e_κ` with `λ² = λ + 1` are multiplied by `λ`
  under `κ ↦ κ + N` (`n74_g_G_shift`);
* (i) for `5 ∤ N`, `G_φ(j) ≠ 0` for all `j` (`√5 ∉ ℚ(ζ)` and the Wronskian), so every residue
  class of `f` tends to the attracting fixed point `u⁺ = (D_{N+1} + 1/φ)/e_{N+1} = −1/ρ`;
* (ii) for `5 ∣ N`, `T = diag(δ, 1 − δ)`, `f_{n+N} = (δ/(1 − δ)) f_n` and the two subsequences.
-/

@[expose] public section

open Finset Complex IntermediateField Filter Topology

noncomputable section

namespace MockTheta.N74

open MockTheta.RK MockTheta.N6 QSeries.Cyclotomic

/-- Numerator of the approximant `f_n = S_n(1)`. -/
def n74_g_num (ζ : ℂ) (n : ℕ) : ℂ := n6_v170_S ζ n 0 0 + n6_v170_S ζ n 0 1

/-- Denominator of the approximant `f_n = S_n(1)`. -/
def n74_g_den (ζ : ℂ) (n : ℕ) : ℂ := n6_v170_S ζ n 1 0 + n6_v170_S ζ n 1 1

/-- The approximant `f_n = 1 + ζ/(1 + ⋯ + ζ^n/1) = S_n(1)` (value `0` where `den_n = 0`, i.e.
where `f_n = ∞`). -/
def n74_g_f (ζ : ℂ) (n : ℕ) : ℂ := n74_g_num ζ n / n74_g_den ζ n

lemma n74_g_num_eq (ζ : ℂ) (n : ℕ) : n74_g_num ζ n = n6_v170_D ζ (n + 2) := by
  rw [n74_g_num, n6_v170_S_eq, n6_v170_D_rec]; simp

lemma n74_g_den_eq (ζ : ℂ) (n : ℕ) : n74_g_den ζ n = n6_v170_e ζ (n + 2) := by
  rw [n74_g_den, n6_v170_S_eq, n6_v170_e_rec]; simp

/-- Any solution of `y_{κ+2} = y_{κ+1} + ζ^κ y_κ` with `ζ^N = 1` has
`y_{κ+N} = y_{N+1} D_κ + y_N e_κ`. -/
lemma n74_g_shift {ζ : ℂ} {N : ℕ} (hN : ζ ^ N = 1) (y : ℕ → ℂ)
    (hy : ∀ κ, y (κ + 2) = y (κ + 1) + ζ ^ κ * y κ) (κ : ℕ) :
    y (κ + N) = y (N + 1) * n6_v170_D ζ κ + y N * n6_v170_e ζ κ ∧
    y (κ + 1 + N) = y (N + 1) * n6_v170_D ζ (κ + 1) + y N * n6_v170_e ζ (κ + 1) := by
  induction κ with
  | zero =>
    refine ⟨?_, ?_⟩ <;> simp [n6_v170_D, n6_v170_e, V107.ySeq, add_comm]
  | succ κ ih =>
    refine ⟨ih.2, ?_⟩
    rw [show κ + 1 + 1 + N = (κ + N) + 2 by ring, hy, show κ + N + 1 = κ + 1 + N by ring,
      ih.2, ih.1, show κ + 1 + 1 = κ + 2 by ring, n6_v170_D_rec, n6_v170_e_rec, pow_add, hN,
      mul_one]
    ring

/-- The Wronskian `D_{κ+1} e_κ − D_κ e_{κ+1}` does not vanish. -/
lemma n74_g_wr {ζ : ℂ} (hz : ζ ≠ 0) (κ : ℕ) :
    n6_v170_D ζ (κ + 1) * n6_v170_e ζ κ - n6_v170_D ζ κ * n6_v170_e ζ (κ + 1) ≠ 0 := by
  induction κ with
  | zero => simp [n6_v170_D, n6_v170_e, V107.ySeq]
  | succ κ ih =>
    rw [show κ + 1 + 1 = κ + 2 by ring, n6_v170_D_rec, n6_v170_e_rec]
    intro h
    apply ih
    have h2 : ζ ^ κ * (n6_v170_D ζ (κ + 1) * n6_v170_e ζ κ -
        n6_v170_D ζ κ * n6_v170_e ζ (κ + 1)) = 0 := by linear_combination -h
    exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hz)

/-- If every residue class modulo `N` of `g` tends to `L`, so does `g`. -/
lemma n74_g_tendsto_of_residues {g : ℕ → ℂ} {L : ℂ} {N : ℕ} (hN : 0 < N)
    (h : ∀ j < N, Tendsto (fun n ↦ g (j + n * N)) atTop (𝓝 L)) : Tendsto g atTop (𝓝 L) := by
  intro U hU
  have hall : ∀ᶠ n in atTop, ∀ j ∈ range N, g (j + n * N) ∈ U :=
    (eventually_all_finset _).2 fun j hj ↦ h j (mem_range.1 hj) hU
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hall
  refine mem_map.2 (eventually_atTop.2 ⟨n₀ * N, fun κ hκ ↦ ?_⟩)
  have := hn₀ (κ / N) ((Nat.le_div_iff_mul_le hN).2 hκ) (κ % N) (mem_range.2 (Nat.mod_lt _ hN))
  rwa [Nat.mod_add_div' κ N] at this

lemma n74_g_lim_geom (A B Δ u r : ℂ) (hr : ‖r‖ < 1) (hA : A ≠ 0) :
    Tendsto (fun n : ℕ ↦ u + A * Δ / (A - r ^ n * B)) atTop (𝓝 (u + Δ)) := by
  have h1 : Tendsto (fun n : ℕ ↦ A - r ^ n * B) atTop (𝓝 (A - 0 * B)) :=
    tendsto_const_nhds.sub ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr).mul tendsto_const_nhds)
  rw [zero_mul, sub_zero] at h1
  have h2 := tendsto_const_nhds (x := u) |>.add ((tendsto_const_nhds (x := A * Δ)).div h1 hA)
  convert h2 using 2
  field_simp

/-- `G_λ(κ) = e_{N+1} D_κ − (D_{N+1} − λ) e_κ`. -/
def n74_g_G (ζ : ℂ) (N : ℕ) (l : ℂ) (κ : ℕ) : ℂ :=
  n6_v170_e ζ (N + 1) * n6_v170_D ζ κ - (n6_v170_D ζ (N + 1) - l) * n6_v170_e ζ κ

/-- For a root `λ` of `t² = t + 1` (an eigenvalue of `T`): `G_λ(κ + nN) = λⁿ G_λ(κ)`. -/
lemma n74_g_G_shift {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {l : ℂ}
    (hl : l ^ 2 = l + 1) (κ n : ℕ) :
    n74_g_G ζ (2 * M) l (κ + n * (2 * M)) = l ^ n * n74_g_G ζ (2 * M) l κ := by
  have hN := hζ.pow_eq_one
  have hdet := n6_v170_T_det hM hζ (ζ := ζ)
  rw [n6_v170_T_eq hζ, Matrix.det_fin_two_of] at hdet
  have htr : n6_v170_e ζ (2 * M) = 1 - n6_v170_D ζ (2 * M + 1) := by
    obtain ⟨-, ⟨-, -, -, -, h⟩, -⟩ := n6_v170_lemmaP164 M hM ζ hζ
    exact h
  have one : ∀ κ, n74_g_G ζ (2 * M) l (κ + 2 * M) = l * n74_g_G ζ (2 * M) l κ := fun κ ↦ by
    have hD := (n74_g_shift hN (n6_v170_D ζ) (n6_v170_D_rec ζ) κ).1
    have he := (n74_g_shift hN (n6_v170_e ζ) (n6_v170_e_rec ζ) κ).1
    rw [n74_g_G, n74_g_G, hD, he]
    rw [htr] at hdet ⊢
    linear_combination (n6_v170_e ζ κ) * (-hdet - hl)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show κ + (n + 1) * (2 * M) = (κ + n * (2 * M)) + 2 * M by ring, one, ih, pow_succ]
    ring

/-- (i), the limit: for `5 ∤ N`, `f_n → (D_{N+1} + 1/φ)/e_{N+1}`. -/
lemma n74_g_lim {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    (h5 : ¬ 5 ∣ 2 * M) :
    Tendsto (n74_g_f ζ) atTop (𝓝 ((n6_v170_D ζ (2 * M + 1) + ((Real.goldenRatio : ℝ) : ℂ)⁻¹) /
      n6_v170_e ζ (2 * M + 1))) := by
  obtain ⟨hφ, hx⟩ := rk_P163_C M hM
  set φ : ℂ := ((Real.goldenRatio : ℝ) : ℂ) with hφdef
  have hφ0 : φ ≠ 0 := rk_phi163_ne hx
  set μ : ℂ := -φ⁻¹ with hμdef
  have hμ : μ ^ 2 = μ + 1 := by
    rw [hμdef]; field_simp; linear_combination -hφ
  obtain ⟨-, hc0, -⟩ := n74_g_De hζ hM h5
  have hz0 : ζ ≠ 0 := rk_zeta163_ne hM hζ
  set a := n6_v170_D ζ (2 * M + 1)
  set c := n6_v170_e ζ (2 * M + 1)
  have hX : ∀ j, n74_g_G ζ (2 * M) φ j ≠ 0 := by
    intro j hG
    unfold n74_g_G at hG
    by_cases hej : n6_v170_e ζ j = 0
    · rw [hej, mul_zero, sub_zero] at hG
      have hDj : n6_v170_D ζ j = 0 := (mul_eq_zero.1 hG).resolve_left hc0
      apply n74_g_wr hz0 j; rw [hDj, hej]; ring
    · apply goldenRatio_not_mem_adjoin hζ (by omega) h5
      have : φ = a - c * n6_v170_D ζ j / n6_v170_e ζ j := by
        field_simp; linear_combination hG
      rw [← hφdef, this]
      exact sub_mem (n74_g_D_mem ζ _) (div_mem (mul_mem (n74_g_e_mem ζ _) (n74_g_D_mem ζ _))
        (n74_g_e_mem ζ _))
  have hφμ : φ - μ ≠ 0 := by
    have : φ - μ = ((Real.goldenRatio + Real.goldenRatio⁻¹ : ℝ) : ℂ) := by
      rw [hμdef, hφdef]; push_cast; ring
    rw [this]
    exact Complex.ofReal_ne_zero.2 (by have := Real.goldenRatio_pos; positivity)
  have hr : ‖μ / φ‖ < 1 := by
    have : μ / φ = ((-(Real.goldenRatio⁻¹ / Real.goldenRatio) : ℝ) : ℂ) := by
      rw [hμdef, hφdef]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by have := Real.goldenRatio_pos; positivity)]
    have h1 := Real.one_lt_goldenRatio
    rw [div_lt_one (by linarith)]
    exact (inv_lt_one_of_one_lt₀ h1).trans h1
  have hres : ∀ j < 2 * M, Tendsto (fun n ↦ n6_v170_D ζ (j + n * (2 * M)) /
      n6_v170_e ζ (j + n * (2 * M))) atTop (𝓝 ((a + φ⁻¹) / c)) := by
    intro j _
    set X := n74_g_G ζ (2 * M) φ j
    set Y := n74_g_G ζ (2 * M) μ j
    have hlim := n74_g_lim_geom X Y ((φ - μ) / c) ((a - φ) / c) (μ / φ) hr (hX j)
    have hval : (a - φ) / c + (φ - μ) / c = (a + φ⁻¹) / c := by rw [hμdef]; ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    have hev : ∀ᶠ n : ℕ in atTop, X - (μ / φ) ^ n * Y ≠ 0 := by
      have h1 : Tendsto (fun n : ℕ ↦ X - (μ / φ) ^ n * Y) atTop (𝓝 (X - 0 * Y)) :=
        tendsto_const_nhds.sub
          ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr).mul tendsto_const_nhds)
      rw [zero_mul, sub_zero] at h1
      exact h1.eventually_ne (hX j)
    filter_upwards [hev] with n hn
    set D' := n6_v170_D ζ (j + n * (2 * M))
    set e' := n6_v170_e ζ (j + n * (2 * M))
    have h1 : c * D' - (a - φ) * e' = φ ^ n * X := n74_g_G_shift hζ hM hφ j n
    have h2 : c * D' - (a - μ) * e' = μ ^ n * Y := n74_g_G_shift hζ hM hμ j n
    clear_value μ X Y D' e'
    have hP : φ ^ n ≠ 0 := pow_ne_zero _ hφ0
    have hR : μ ^ n = (μ / φ) ^ n * φ ^ n := by rw [div_pow, div_mul_cancel₀ _ hP]
    set R := (μ / φ) ^ n
    clear_value R
    have he' : e' * (φ - μ) = φ ^ n * (X - R * Y) := by
      linear_combination h1 - h2 - Y * hR
    have he'0 : e' ≠ 0 := fun h ↦ by
      rw [h, zero_mul] at he'; exact mul_ne_zero hP hn he'.symm
    rw [eq_div_iff he'0]
    field_simp
    linear_combination -(X - R * Y) * h1 + X * he'
  have hall := (n74_g_tendsto_of_residues (g := fun κ ↦ n6_v170_D ζ κ / n6_v170_e ζ κ)
    (by omega : 0 < 2 * M) hres).comp
    (tendsto_add_atTop_nat 2)
  refine hall.congr fun n ↦ ?_
  simp [n74_g_f, n74_g_num_eq, n74_g_den_eq]

attribute [local instance] n6_v170_fact5

/-- **v170 Corollary 37 (i).** For `5 ∤ N` the continued fraction `K(ζ)` converges, and
`K(ζ) = −1/ρ(ζ) = (D_{N+1} + 1/φ)/e_{N+1}`, with the four closed forms and Schur's formula.

Scope: `ζ ∈ ℂ` a primitive root of unity of even order `N = 2M` with `5 ∤ N`; the approximants
are `f_n = S_n(1)` (`n74_g_f`, the text's definition), and "converges" is `f_n → K` in `ℂ`;
`ρ = Λ₂/Λ₀` with `Λ₀ = λ₀`, `Λ₂ = λ₁` the finite sums of v169 (`rk_lam163`), as in Theorem 164.
The closed forms are written with `N = 10m + r` as in `n6_v170_theorem164_i`
(`ζ^{−(N−2)/10} = (ζ^m)⁻¹` etc.); Schur's formula `K(ζ) = λ·ζ^{(1−λσN)/5}·K(λ)` with
`λ = (N/5)` (`legendreSym 5 N`), `σ = N mod 5`, `K(1) = φ`, `K(−1) = 1/φ`, the exponent an
integer (`zpow`). That these are Schur's values in the literature is not formalised.
[formalises: v170 Corollary 37 (i)] -/
theorem n74_g_corollary37_i (M : ℕ) (hM : 0 < M) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ (2 * M))
    (h5 : ¬ 5 ∣ 2 * M) :
    let φ : ℂ := Real.goldenRatio
    let x : ℂ := ((Real.goldenRatio ^ (-1 / (2 * M : ℝ)) : ℝ) : ℂ)
    let ρ := rk_lam163 ζ x (2 * M) 1 / rk_lam163 ζ x (2 * M) 0
    let K := (n6_v170_D ζ (2 * M + 1) + φ⁻¹) / n6_v170_e ζ (2 * M + 1)
    let χ := legendreSym 5 ((2 * M : ℕ) : ℤ)
    Tendsto (n74_g_f ζ) atTop (𝓝 K) ∧ K = -1 / ρ ∧
    (∀ m, 2 * M = 10 * m + 2 → K = (ζ ^ m)⁻¹ / φ) ∧
    (∀ m, 2 * M = 10 * m + 4 → K = φ * ζ ^ (2 * m + 1)) ∧
    (∀ m, 2 * M = 10 * m + 6 → K = φ * (ζ ^ (2 * m + 1))⁻¹) ∧
    (∀ m, 2 * M = 10 * m + 8 → K = ζ ^ (m + 1) / φ) ∧
    K = χ * ζ ^ ((1 - χ * (((2 * M : ℕ) : ℤ) % 5) * ((2 * M : ℕ) : ℤ)) / 5) *
      (if χ = 1 then φ else φ⁻¹) := by
  intro φ x ρ K χ
  obtain ⟨hφ, hx⟩ := rk_P163_C M hM
  have hφ0 : φ ≠ 0 := rk_phi163_ne hx
  have hinv : φ⁻¹ = φ - 1 := n6_v170_phi_inv hφ hφ0
  obtain ⟨hD, hc0, -⟩ := n74_g_De hζ hM h5
  have hz0 : ζ ≠ 0 := rk_zeta163_ne hM hζ
  have hzM : ζ ^ M = -1 := rk_zetaM163 hM hζ
  have hzN : ζ ^ (2 * M) = 1 := hζ.pow_eq_one
  have hd0 : n6_v170_D ζ (2 * M + 1) + φ⁻¹ ≠ 0 := by
    rcases hD with h | h <;> rw [h]
    · simpa using hφ0
    · rw [hinv]; simpa using hφ0
  obtain ⟨-, -, hρ, h2, h4, h6, h8, -, -⟩ := n6_v170_theorem164_i M hM ζ hζ h5
  replace hρ : ρ = -n6_v170_e ζ (2 * M + 1) / (n6_v170_D ζ (2 * M + 1) + φ⁻¹) := hρ
  replace h2 : ∀ m, 2 * M = 10 * m + 2 → ρ = -φ * ζ ^ m := h2
  replace h4 : ∀ m, 2 * M = 10 * m + 4 → ρ = -(ζ ^ (2 * m + 1))⁻¹ / φ := h4
  replace h6 : ∀ m, 2 * M = 10 * m + 6 → ρ = -ζ ^ (2 * m + 1) / φ := h6
  replace h8 : ∀ m, 2 * M = 10 * m + 8 → ρ = -φ * (ζ ^ (m + 1))⁻¹ := h8
  have hK : K = -1 / ρ := by
    change (n6_v170_D ζ (2 * M + 1) + φ⁻¹) / n6_v170_e ζ (2 * M + 1) = -1 / ρ
    rw [hρ]; field_simp
  have hleg := n6_v170_leg ((2 * M : ℕ) : ℤ)
  refine ⟨n74_g_lim hζ hM h5, hK, fun m hm ↦ ?_, fun m hm ↦ ?_, fun m hm ↦ ?_,
    fun m hm ↦ ?_, ?_⟩
  · rw [hK, h2 m hm]; field_simp
  · rw [hK, h4 m hm]; field_simp
  · rw [hK, h6 m hm]; field_simp
  · rw [hK, h8 m hm]; field_simp
  · have hr : 2 * M % 10 = 2 ∨ 2 * M % 10 = 4 ∨ 2 * M % 10 = 6 ∨ 2 * M % 10 = 8 := by omega
    rcases hr with hr | hr | hr | hr
    · set m := 2 * M / 10
      have hχ : χ = -1 := hleg.2 (by push_cast; omega)
      have hex : (1 - χ * (((2 * M : ℕ) : ℤ) % 5) * ((2 * M : ℕ) : ℤ)) / 5 =
          ((4 * m + 1 : ℕ) : ℤ) := by
        rw [hχ, show ((2 * M : ℕ) : ℤ) % 5 = 2 by omega]; push_cast; omega
      rw [hex, zpow_natCast, hχ, ite_eq_right_of_eq_false _ _ (by decide), hK, h2 m (by omega)]
      have : ζ ^ (4 * m + 1) * ζ ^ m = -1 := by
        rw [← pow_add, show 4 * m + 1 + m = M by omega, hzM]
      field_simp
      push_cast
      linear_combination this
    · set m := 2 * M / 10
      have hχ : χ = 1 := hleg.1 (by push_cast; omega)
      have hex : (1 - χ * (((2 * M : ℕ) : ℤ) % 5) * ((2 * M : ℕ) : ℤ)) / 5 =
          -((8 * m + 3 : ℕ) : ℤ) := by
        rw [hχ, show ((2 * M : ℕ) : ℤ) % 5 = 4 by omega]; push_cast; omega
      rw [hex, zpow_neg, zpow_natCast, hχ, ite_eq_left_of_eq_true _ _ (by decide), hK,
        h4 m (by omega)]
      have : ζ ^ (8 * m + 3) * ζ ^ (2 * m + 1) = 1 := by
        rw [← pow_add, show 8 * m + 3 + (2 * m + 1) = 2 * M by omega, hzN]
      rw [inv_eq_of_mul_eq_one_right this]
      field_simp
      push_cast; ring
    · set m := 2 * M / 10
      have hχ : χ = 1 := hleg.1 (by push_cast; omega)
      have hex : (1 - χ * (((2 * M : ℕ) : ℤ) % 5) * ((2 * M : ℕ) : ℤ)) / 5 =
          -((2 * m + 1 : ℕ) : ℤ) := by
        rw [hχ, show ((2 * M : ℕ) : ℤ) % 5 = 1 by omega]; push_cast; omega
      rw [hex, zpow_neg, zpow_natCast, hχ, ite_eq_left_of_eq_true _ _ (by decide), hK,
        h6 m (by omega)]
      field_simp
      push_cast; ring
    · set m := 2 * M / 10
      have hχ : χ = -1 := hleg.2 (by push_cast; omega)
      have hex : (1 - χ * (((2 * M : ℕ) : ℤ) % 5) * ((2 * M : ℕ) : ℤ)) / 5 =
          ((6 * m + 5 : ℕ) : ℤ) := by
        rw [hχ, show ((2 * M : ℕ) : ℤ) % 5 = 3 by omega]; push_cast; omega
      rw [hex, zpow_natCast, hχ, ite_eq_right_of_eq_false _ _ (by decide), hK, h8 m (by omega)]
      have : ζ ^ (6 * m + 5) = -ζ ^ (m + 1) := by
        rw [show 6 * m + 5 = M + (m + 1) by omega, pow_add, hzM]; ring
      rw [this]
      field_simp
      push_cast; ring

/-- `y_{κ+N} = s·y_κ` for all `κ` gives `y_{κ+nN} = sⁿ y_κ`. -/
lemma n74_g_iter {y : ℕ → ℂ} {N : ℕ} {s : ℂ} (h : ∀ κ, y (κ + N) = s * y κ) (κ n : ℕ) :
    y (κ + n * N) = s ^ n * y κ := by
  induction n with
  | zero => simp
  | succ n ih => rw [show κ + (n + 1) * N = κ + n * N + N by ring, h, ih, pow_succ]; ring

/-- **v170 Corollary 37 (ii).** For `5 ∣ N` the continued fraction `K(ζ)` diverges:
`f_{n+N} = −φ^{±2} f_n`, while `f_{N−2} = 0` (`h ≡ ±1 mod 5`) or `f_{N−1} = ∞` (`h ≡ ±2 mod 5`).

Scope: `N = 2M` with `5 ∣ N`, `ζ = e(h/N)` with `h` prime to `N`, `δ = 2cos(πh/5)`;
`f_n = num_n/den_n = S_n(1)` (`n74_g_num`, `n74_g_den`, `n74_g_f`), and `f_n = ∞` means
`den_n = 0 ≠ num_n`. The relation is `num_{n+N} = δ num_n`, `den_{n+N} = (1 − δ) den_n` (so
`f_{n+N} = (δ/(1 − δ)) f_n`, also with the value `0` of `x/0` in `ℂ`) with `δ/(1 − δ) = −φ²` or
`−φ^{−2}`. Divergence is shown on the Riemann sphere by two subsequences: for `h ≡ ±1`,
`|f_{nN}| → ∞` while `f_{nN+N−2} = 0`; for `h ≡ ±2`, `f_{nN} → 0` while `f_{nN+N−1} = ∞`.
[formalises: v170 Corollary 37 (ii)] -/
theorem n74_g_corollary37_ii (M h : ℕ) (hM : 0 < M) (h5 : 5 ∣ 2 * M)
    (hh : h.Coprime (2 * M)) :
    let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((h : ℂ) / ((2 * M : ℕ) : ℂ)))
    let φ : ℂ := Real.goldenRatio
    let δ : ℂ := ((2 * Real.cos (Real.pi * h / 5) : ℝ) : ℂ)
    (∀ n, n74_g_num ζ (n + 2 * M) = δ * n74_g_num ζ n ∧
      n74_g_den ζ (n + 2 * M) = (1 - δ) * n74_g_den ζ n ∧
      n74_g_f ζ (n + 2 * M) = δ / (1 - δ) * n74_g_f ζ n) ∧
    ((h % 5 = 1 ∨ h % 5 = 4) → δ / (1 - δ) = -φ ^ 2 ∧
      (∀ n, n74_g_num ζ (n * (2 * M) + (2 * M - 2)) = 0 ∧
        n74_g_den ζ (n * (2 * M) + (2 * M - 2)) ≠ 0) ∧
      Tendsto (fun n ↦ ‖n74_g_f ζ (n * (2 * M))‖) atTop atTop) ∧
    ((h % 5 = 2 ∨ h % 5 = 3) → δ / (1 - δ) = -(φ ^ 2)⁻¹ ∧
      (∀ n, n74_g_den ζ (n * (2 * M) + (2 * M - 1)) = 0 ∧
        n74_g_num ζ (n * (2 * M) + (2 * M - 1)) ≠ 0) ∧
      Tendsto (fun n ↦ n74_g_f ζ (n * (2 * M))) atTop (𝓝 0)) := by
  intro ζ φ δ
  obtain ⟨hφ, hx⟩ := rk_P163_C M hM
  have hφ0 : φ ≠ 0 := rk_phi163_ne hx
  have hinv : φ⁻¹ = φ - 1 := n6_v170_phi_inv hφ hφ0
  obtain ⟨hζ, -⟩ := n6_v170_exp_prim M h hM hh
  have hN := hζ.pow_eq_one
  obtain ⟨-, hT, hA, hB⟩ := n6_v170_theorem164_ii M h hM h5 hh
  replace hT : n6_v170_S ζ (2 * M) = !![δ, 0; 0, 1 - δ] := hT
  rw [n6_v170_T_eq hζ] at hT
  have ha : n6_v170_D ζ (2 * M + 1) = δ := congrFun (congrFun hT 0) 0
  have hb : n6_v170_D ζ (2 * M) = 0 := congrFun (congrFun hT 0) 1
  have hc : n6_v170_e ζ (2 * M + 1) = 0 := congrFun (congrFun hT 1) 0
  have hd : n6_v170_e ζ (2 * M) = 1 - δ := congrFun (congrFun hT 1) 1
  have hDs : ∀ κ, n6_v170_D ζ (κ + 2 * M) = δ * n6_v170_D ζ κ := fun κ ↦ by
    rw [(n74_g_shift hN (n6_v170_D ζ) (n6_v170_D_rec ζ) κ).1, ha, hb]; ring
  have hes : ∀ κ, n6_v170_e ζ (κ + 2 * M) = (1 - δ) * n6_v170_e ζ κ := fun κ ↦ by
    rw [(n74_g_shift hN (n6_v170_e ζ) (n6_v170_e_rec ζ) κ).1, hc, hd]; ring
  have hnum : ∀ n, n74_g_num ζ (n + 2 * M) = δ * n74_g_num ζ n := fun n ↦ by
    rw [n74_g_num_eq, n74_g_num_eq, show n + 2 * M + 2 = n + 2 + 2 * M by ring, hDs]
  have hden : ∀ n, n74_g_den ζ (n + 2 * M) = (1 - δ) * n74_g_den ζ n := fun n ↦ by
    rw [n74_g_den_eq, n74_g_den_eq, show n + 2 * M + 2 = n + 2 + 2 * M by ring, hes]
  have hf : ∀ n, n74_g_f ζ (n + 2 * M) = δ / (1 - δ) * n74_g_f ζ n := fun n ↦ by
    rw [n74_g_f, n74_g_f, hnum, hden, mul_div_mul_comm]
  have hf0 : n74_g_f ζ 0 = 1 := by
    simp [n74_g_f, n74_g_num_eq, n74_g_den_eq, n6_v170_D, n6_v170_e, V107.ySeq]
  have hfn : ∀ n, n74_g_f ζ (n * (2 * M)) = (δ / (1 - δ)) ^ n := fun n ↦ by
    have := n74_g_iter (y := n74_g_f ζ) hf 0 n
    rw [zero_add, hf0, mul_one] at this; exact this
  have hiD := n74_g_iter (y := n6_v170_D ζ) hDs
  have hie := n74_g_iter (y := n6_v170_e ζ) hes
  refine ⟨fun n ↦ ⟨hnum n, hden n, hf n⟩, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · obtain ⟨e1, -, -⟩ := hA h1
    replace e1 : δ = φ := e1
    have h1d : 1 - δ = -φ⁻¹ := by rw [e1, hinv]; ring
    have hq : δ / (1 - δ) = -φ ^ 2 := by rw [h1d, e1]; field_simp
    refine ⟨hq, fun n ↦ ?_, ?_⟩
    · rw [n74_g_num_eq, n74_g_den_eq, show n * (2 * M) + (2 * M - 2) + 2 = 2 * M + n * (2 * M)
        by omega, hiD, hie, hb, hd, h1d]
      exact ⟨mul_zero _, mul_ne_zero (pow_ne_zero _ (by simpa using hφ0)) (by simpa using hφ0)⟩
    · simp_rw [hfn, hq, norm_pow, norm_neg, norm_pow]
      refine tendsto_pow_atTop_atTop_of_one_lt ?_
      have : ‖φ‖ = Real.goldenRatio := by
        rw [show φ = ((Real.goldenRatio : ℝ) : ℂ) from rfl, Complex.norm_real,
          Real.norm_of_nonneg Real.goldenRatio_pos.le]
      rw [this]
      nlinarith [Real.one_lt_goldenRatio]
  · obtain ⟨e2, -, -⟩ := hB h2
    replace e2 : δ = -φ⁻¹ := e2
    have h2d : 1 - δ = φ := by rw [e2, hinv]; ring
    have hq : δ / (1 - δ) = -(φ ^ 2)⁻¹ := by rw [h2d, e2]; field_simp
    refine ⟨hq, fun n ↦ ?_, ?_⟩
    · rw [n74_g_num_eq, n74_g_den_eq, show n * (2 * M) + (2 * M - 1) + 2 = 2 * M + 1 +
        n * (2 * M) by omega, hiD, hie, ha, hc, e2]
      exact ⟨mul_zero _, mul_ne_zero (pow_ne_zero _ (by simpa using hφ0)) (by simpa using hφ0)⟩
    · simp_rw [hfn, hq]
      refine tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_
      have : ‖φ‖ = Real.goldenRatio := by
        rw [show φ = ((Real.goldenRatio : ℝ) : ℂ) from rfl, Complex.norm_real,
          Real.norm_of_nonneg Real.goldenRatio_pos.le]
      rw [norm_neg, norm_inv, norm_pow, this]
      have h1 := Real.one_lt_goldenRatio
      exact inv_lt_one_of_one_lt₀ (by nlinarith)

/-- **v170 Corollary 37**, whole: (i) and (ii).

Scope: the conjunction of `n74_g_corollary37_i` (`5 ∤ N`, any primitive `ζ` of order `N`) and
`n74_g_corollary37_ii` (`5 ∣ N`, `ζ = e(h/N)`), with their scope notes: `f_n = S_n(1)`,
convergence in `ℂ` for (i), divergence on the Riemann sphere through two subsequences for (ii);
the literature comparison with Schur's formula is the closed form, not the citation.
[formalises: v170 Corollary 37] -/
theorem n74_g_corollary37 (M : ℕ) (hM : 0 < M) :
    let φ : ℂ := Real.goldenRatio
    let x : ℂ := ((Real.goldenRatio ^ (-1 / (2 * M : ℝ)) : ℝ) : ℂ)
    (∀ ζ : ℂ, IsPrimitiveRoot ζ (2 * M) → ¬ 5 ∣ 2 * M →
      let ρ := rk_lam163 ζ x (2 * M) 1 / rk_lam163 ζ x (2 * M) 0
      let K := (n6_v170_D ζ (2 * M + 1) + φ⁻¹) / n6_v170_e ζ (2 * M + 1)
      let χ := legendreSym 5 ((2 * M : ℕ) : ℤ)
      Tendsto (n74_g_f ζ) atTop (𝓝 K) ∧ K = -1 / ρ ∧
      (∀ m, 2 * M = 10 * m + 2 → K = (ζ ^ m)⁻¹ / φ) ∧
      (∀ m, 2 * M = 10 * m + 4 → K = φ * ζ ^ (2 * m + 1)) ∧
      (∀ m, 2 * M = 10 * m + 6 → K = φ * (ζ ^ (2 * m + 1))⁻¹) ∧
      (∀ m, 2 * M = 10 * m + 8 → K = ζ ^ (m + 1) / φ) ∧
      K = χ * ζ ^ ((1 - χ * (((2 * M : ℕ) : ℤ) % 5) * ((2 * M : ℕ) : ℤ)) / 5) *
        (if χ = 1 then φ else φ⁻¹)) ∧
    (∀ h : ℕ, h.Coprime (2 * M) → 5 ∣ 2 * M →
      let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((h : ℂ) / ((2 * M : ℕ) : ℂ)))
      let δ : ℂ := ((2 * Real.cos (Real.pi * h / 5) : ℝ) : ℂ)
      (∀ n, n74_g_num ζ (n + 2 * M) = δ * n74_g_num ζ n ∧
        n74_g_den ζ (n + 2 * M) = (1 - δ) * n74_g_den ζ n ∧
        n74_g_f ζ (n + 2 * M) = δ / (1 - δ) * n74_g_f ζ n) ∧
      ((h % 5 = 1 ∨ h % 5 = 4) → δ / (1 - δ) = -φ ^ 2 ∧
        (∀ n, n74_g_num ζ (n * (2 * M) + (2 * M - 2)) = 0 ∧
          n74_g_den ζ (n * (2 * M) + (2 * M - 2)) ≠ 0) ∧
        Tendsto (fun n ↦ ‖n74_g_f ζ (n * (2 * M))‖) atTop atTop) ∧
      ((h % 5 = 2 ∨ h % 5 = 3) → δ / (1 - δ) = -(φ ^ 2)⁻¹ ∧
        (∀ n, n74_g_den ζ (n * (2 * M) + (2 * M - 1)) = 0 ∧
          n74_g_num ζ (n * (2 * M) + (2 * M - 1)) ≠ 0) ∧
        Tendsto (fun n ↦ n74_g_f ζ (n * (2 * M))) atTop (𝓝 0))) :=
  ⟨fun ζ hζ h5 ↦ n74_g_corollary37_i M hM ζ hζ h5,
    fun h hh h5 ↦ n74_g_corollary37_ii M h hM h5 hh⟩

end MockTheta.N74
