module

public import MockTheta.N77M9Desc
public import MockTheta.N77M9Num
public import MockTheta.N77M9P377b
import Mathlib.Tactic

/-!
# The certification of a subinterval of a block (v276 Lemma P377 (3))

For a block `γ = g°` and a subinterval `α ∈ [u°, v°]` with `|u|, |v| ≤ A < 90`, the descent
inequality on the left (`n77_m9_subL`) and right (`n77_m9_subR`) half follows from

* the quadratic margins `n77_m9_qOK` at both endpoints (concavity of `sin(γ − α)` in `α` and the
  monotonicity of `τ`, `½|sin|`, `M`, `K` in `|α|`, `MockTheta.N77M9Desc`), checked in ball
  arithmetic, and
* a linear margin `κ ≤ 2πc cos γ + σ log 2 |sin γ|` (`σ = −1`, `0` or `1` by the case of
  v276 Lemma P377 (3)).

The codes: `ik = 0` (`ι = τ`) or `1` (`ι = ½|sin|`), `mk = 0` (`μ = 0`), `1` (`M`), `2` (`K`).
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N49

lemma n77_m9_deg_le {u v : ℤ} (h : u ≤ v) : n77_m9_deg u ≤ n77_m9_deg v := by
  unfold n77_m9_deg
  have : (u : ℝ) ≤ v := by exact_mod_cast h
  have := Real.pi_pos
  apply div_le_div_of_nonneg_right _ (by norm_num); nlinarith

lemma n77_m9_deg_sub (g u : ℤ) : n77_m9_deg g - n77_m9_deg u = n77_m9_deg (g - u) := by
  unfold n77_m9_deg; push_cast; ring

lemma n77_m9_deg_zero : n77_m9_deg 0 = 0 := by simp [n77_m9_deg]

lemma n77_m9_deg_180 : n77_m9_deg 180 = π := by unfold n77_m9_deg; push_cast; ring

lemma n77_m9_deg_90 : n77_m9_deg 90 = π / 2 := by unfold n77_m9_deg; push_cast; ring

lemma n77_m9_deg_neg (k : ℤ) : n77_m9_deg (-k) = -n77_m9_deg k := by
  unfold n77_m9_deg; push_cast; ring

lemma n77_m9_abs_le_deg {α : ℝ} {u v A : ℤ} (hu : -A ≤ u) (hv : v ≤ A)
    (h1 : n77_m9_deg u ≤ α) (h2 : α ≤ n77_m9_deg v) : |α| ≤ n77_m9_deg A := by
  have a := n77_m9_deg_le hu; have b := n77_m9_deg_le hv
  rw [n77_m9_deg_neg] at a
  rw [abs_le]; constructor <;> linarith

lemma n77_m9_tau_le_sin {α : ℝ} (hα : |α| < π / 2) : n77_m9_tauA α ≤ |Real.sin α| / 2 := by
  unfold n77_m9_tauA n77_m9_cotA
  have hc : 0 ≤ Real.cos |α| := Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg α], hα.le⟩
  have hs : 0 ≤ Real.sin |α| :=
    Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg α) (by linarith [Real.pi_pos])
  have : Real.exp (-(π * (Real.cos |α| / Real.sin |α|))) ≤ 1 :=
    Real.exp_le_one_iff.2 (by have := div_nonneg hc hs; nlinarith [Real.pi_pos])
  have h2 : 0 ≤ |Real.sin α| / 2 := by positivity
  nlinarith

/-- `ι_−(α) ≤ ι(ik, A)` for `|α| ≤ A°`. -/
lemma n77_m9_iotaL_le {α : ℝ} {A : ℤ} {ik : ℕ} (h0 : 0 < A) (h1 : A < 90)
    (hα : |α| ≤ n77_m9_deg A) (hik : (α ≤ 0 ∧ ik = 0) ∨ ik = 1) :
    n77_m9_iotaL α ≤ n77_m9_iota ik A := by
  obtain ⟨hA0, hA1⟩ := n77_m9_deg_pos h0 h1
  have hα' : |α| < π / 2 := lt_of_le_of_lt hα hA1
  have hs := n77_m9_abs_sin_mono hα hA1.le
  have hsA := (n77_m9_abs_deg h0 h1).2.1
  rcases hik with ⟨ha, rfl⟩ | rfl
  · simp only [n77_m9_iotaL, ha, ↓reduceIte, n77_m9_iota]
    exact n77_m9_tau_mono hA0 hα hA1
  · simp only [n77_m9_iota, one_ne_zero, ↓reduceIte, hsA]
    unfold n77_m9_iotaL
    split_ifs with ha
    · have := n77_m9_tau_le_sin hα'; linarith
    · have : Real.sin α ≤ |Real.sin α| := le_abs_self _
      linarith

/-- `ι_+(α) ≤ ι(ik, A)` for `|α| ≤ A°`. -/
lemma n77_m9_iotaR_le {α : ℝ} {A : ℤ} {ik : ℕ} (h0 : 0 < A) (h1 : A < 90)
    (hα : |α| ≤ n77_m9_deg A) (hik : (0 ≤ α ∧ ik = 0) ∨ ik = 1) :
    n77_m9_iotaR α ≤ n77_m9_iota ik A := by
  obtain ⟨hA0, hA1⟩ := n77_m9_deg_pos h0 h1
  have hα' : |α| < π / 2 := lt_of_le_of_lt hα hA1
  have hs := n77_m9_abs_sin_mono hα hA1.le
  have hsA := (n77_m9_abs_deg h0 h1).2.1
  rcases hik with ⟨ha, rfl⟩ | rfl
  · simp only [n77_m9_iotaR, n77_m9_iota, ↓reduceIte]
    split_ifs with h
    · have : α = 0 := le_antisymm h ha
      subst this
      simp only [Real.sin_zero, abs_zero, zero_div]
      unfold n77_m9_tauA; positivity
    · exact n77_m9_tau_mono hA0 hα hA1
  · simp only [n77_m9_iota, one_ne_zero, ↓reduceIte, hsA]
    unfold n77_m9_iotaR
    split_ifs with ha
    · linarith
    · have := n77_m9_tau_le_sin hα'; linarith

/-- `sin(γ − α) ≥ min` of the endpoint values, `γ − α ∈ [γ − v, γ − u] ⊆ [0, π]`. -/
lemma n77_m9_sin_sub_ge {α : ℝ} {g u v : ℤ} (hvg : v ≤ g) (hgu : g - u ≤ 180)
    (h1 : n77_m9_deg u ≤ α) (h2 : α ≤ n77_m9_deg v) :
    min (Real.sin (n77_m9_deg g - n77_m9_deg u)) (Real.sin (n77_m9_deg g - n77_m9_deg v)) ≤
      Real.sin (n77_m9_deg g - α) := by
  have a := n77_m9_deg_le (show (0 : ℤ) ≤ g - v by omega)
  have b := n77_m9_deg_le hgu
  rw [n77_m9_deg_zero, ← n77_m9_deg_sub] at a
  rw [n77_m9_deg_180, ← n77_m9_deg_sub] at b
  rw [min_comm]
  exact n77_m9_sin_ge_min a b (by linarith) (by linarith)

lemma n77_m9_qOK_ge {A g w : ℤ} {Q : ℤ} {ik mk : ℕ} (h0 : 0 < A) (h1 : A < 90)
    (h : n77_m9_qOK Q g w A ik mk = true) :
    n77_m9_iota ik A * Real.cos (n77_m9_deg g) + n77_m9_mu mk A * |Real.sin (n77_m9_deg g)| ≤
      Q * Real.sin (n77_m9_deg g - n77_m9_deg w) := by
  have := n77_m9_qOK_sound h0 h1 h
  unfold n77_m9_qR at this
  linarith

/-- The linear margin at `c ≥ cn/cd`. -/
lemma n77_m9_lin {g cn cd σ kn kd : ℤ} (h : n77_m9_lOK g cn cd σ kn kd = true) {c : ℝ}
    (hc : (cn : ℝ) / cd ≤ c) (hcos : 0 ≤ Real.cos (n77_m9_deg g)) :
    (kn : ℝ) / kd ≤ 2 * π * c * Real.cos (n77_m9_deg g) +
      σ * Real.log 2 * |Real.sin (n77_m9_deg g)| := by
  have h1 := n77_m9_lOK_sound h
  unfold n77_m9_lR at h1
  have : 2 * π * ((cn : ℝ) / cd) * Real.cos (n77_m9_deg g) ≤
      2 * π * c * Real.cos (n77_m9_deg g) := by
    have := Real.pi_pos
    apply mul_le_mul_of_nonneg_right _ hcos; nlinarith
  linarith

/-- The sign of `sin γ` and the positivity of `cos γ` at `γ = g°`, `|g| < 90`. -/
lemma n77_m9_trig_g {g : ℤ} (hg0 : -90 < g) (hg1 : g < 90) :
    0 < Real.cos (n77_m9_deg g) ∧ (0 ≤ g → 0 ≤ Real.sin (n77_m9_deg g)) ∧
      (g ≤ 0 → Real.sin (n77_m9_deg g) ≤ 0) := by
  have a := n77_m9_deg_le (show -90 ≤ g by omega)
  have b := n77_m9_deg_le (show g ≤ 90 by omega)
  rw [n77_m9_deg_neg, n77_m9_deg_90] at a; rw [n77_m9_deg_90] at b
  have hpi := Real.pi_pos
  refine ⟨Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := n77_m9_deg_le (show -89 ≤ g by omega)
    rw [n77_m9_deg_neg] at this
    have : n77_m9_deg 89 < n77_m9_deg 90 := by unfold n77_m9_deg; push_cast; nlinarith
    rw [n77_m9_deg_90] at this; linarith
  · have := n77_m9_deg_le (show g ≤ 89 by omega)
    have : n77_m9_deg 89 < n77_m9_deg 90 := by unfold n77_m9_deg; push_cast; nlinarith
    rw [n77_m9_deg_90] at this; linarith
  · have := n77_m9_deg_le h; rw [n77_m9_deg_zero] at this
    exact Real.sin_nonneg_of_nonneg_of_le_pi this (by linarith)
  · have := n77_m9_deg_le h; rw [n77_m9_deg_zero] at this
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le this (by linarith)

/-- **A subinterval, left half**: `E_L ≤ −κρ` for `α = β − δ ∈ [u°, v°]`, `β + δ = g°`. -/
theorem n77_m9_subL {g u v A : ℤ} {ik mk : ℕ} {σ : ℤ} {κ c β δ ρ : ℝ}
    (h0 : 0 < A) (h1 : A < 90) (hu : -A ≤ u) (hv : v ≤ A) (hvg : v ≤ g) (hgu : g - u ≤ 180)
    (hg0 : -90 < g) (hg1 : g < 90)
    (hik : (v ≤ 0 ∧ ik = 0) ∨ ik = 1)
    (hcode : (0 ≤ g ∧ σ = -1 ∧ mk = 0) ∨ (g < 0 ∧ σ = 0 ∧ mk = 1))
    (hqu : n77_m9_qOK 1 g u A ik mk = true) (hqv : n77_m9_qOK 1 g v A ik mk = true)
    (hlin : κ ≤ 2 * π * c * Real.cos (n77_m9_deg g) +
      σ * Real.log 2 * |Real.sin (n77_m9_deg g)|)
    (hadm : n49_adm β δ) (hγ : β + δ = n77_m9_deg g)
    (hα1 : n77_m9_deg u ≤ β - δ) (hα2 : β - δ ≤ n77_m9_deg v) (hρ : 0 ≤ ρ) :
    n49_psi β δ ρ (n49_GL (n49_wL ρ (β - δ))) + π * ρ * Real.cos (β + δ) -
      2 * π * c * ρ * Real.cos (β + δ) ≤ -(κ * ρ) := by
  have hαA := n77_m9_abs_le_deg hu hv hα1 hα2
  obtain ⟨hA0, hA1⟩ := n77_m9_deg_pos h0 h1
  have hα' : |β - δ| < π / 2 := lt_of_le_of_lt hαA hA1
  obtain ⟨hcg, hsg1, hsg2⟩ := n77_m9_trig_g hg0 hg1
  have hι := n77_m9_iotaL_le h0 h1 hαA (hik.imp_left fun ⟨h, e⟩ ↦
    ⟨by have := n77_m9_deg_le h; rw [n77_m9_deg_zero] at this; linarith, e⟩)
  have hsin := n77_m9_sin_sub_ge hvg hgu hα1 hα2
  have hu' := n77_m9_qOK_ge h0 h1 hqu
  have hv' := n77_m9_qOK_ge h0 h1 hqv
  have h2δ : Real.sin (2 * δ) = Real.sin (n77_m9_deg g - (β - δ)) := by
    rw [show 2 * δ = n77_m9_deg g - (β - δ) by linarith]
  simp only [Int.cast_one, one_mul] at hu' hv'
  rcases hcode with ⟨hg, rfl, rfl⟩ | ⟨hg, rfl, rfl⟩
  · have hX := n77_m9_X_left_pos (γ := β + δ) hρ hα' (by rw [hγ]; exact hsg1 hg)
    refine n77_m9_desc_left hadm hρ hι hX (by
      rw [hγ]; simp only [Int.cast_neg, Int.cast_one, Int.cast_zero] at hlin; linarith) ?_
    rw [h2δ, hγ]
    simp only [n77_m9_mu, ↓reduceIte, zero_mul, add_zero] at hu' hv'
    have := min_le_iff.1 hsin
    rcases this with h | h <;> linarith
  · have hX := n77_m9_X_left_neg (γ := β + δ) hρ hα' (by rw [hγ]; exact hsg2 hg.le)
      (n77_m9_M_mono hA0 hαA hA1)
    refine n77_m9_desc_left hadm hρ hι hX (by
      rw [hγ]; simp only [Int.cast_neg, Int.cast_one, Int.cast_zero] at hlin; linarith) ?_
    rw [h2δ, hγ]
    simp only [n77_m9_mu, one_ne_zero, ↓reduceIte] at hu' hv'
    have := min_le_iff.1 hsin
    rcases this with h | h <;> linarith

/-- **A subinterval, right half**: `E_R ≤ −κρ` for `α = β − δ ∈ [u°, v°]`, `β + δ = g°`. -/
theorem n77_m9_subR {g u v A : ℤ} {ik mk : ℕ} {σ : ℤ} {κ c β δ ρ : ℝ}
    (h0 : 0 < A) (h1 : A < 90) (hu : -A ≤ u) (hv : v ≤ A) (hvg : v ≤ g) (hgu : g - u ≤ 180)
    (hg0 : -90 < g) (hg1 : g < 90)
    (hik : (0 ≤ u ∧ ik = 0) ∨ ik = 1)
    (hcode : (g ≤ 0 ∧ σ = -1 ∧ mk = 0) ∨ (0 < g ∧ σ = 0 ∧ mk = 1) ∨ (0 < g ∧ σ = 1 ∧ mk = 2))
    (hqu : n77_m9_qOK 2 g u A ik mk = true) (hqv : n77_m9_qOK 2 g v A ik mk = true)
    (hlin : κ ≤ 2 * π * c * Real.cos (n77_m9_deg g) +
      σ * Real.log 2 * |Real.sin (n77_m9_deg g)|)
    (hadm : n49_adm β δ) (hγ : β + δ = n77_m9_deg g)
    (hα1 : n77_m9_deg u ≤ β - δ) (hα2 : β - δ ≤ n77_m9_deg v) (hρ : 0 ≤ ρ) :
    n49_psi β δ ρ (n49_GR (n49_wR ρ (β - δ))) + π * ρ * Real.cos (β + δ) -
      2 * π * c * ρ * Real.cos (β + δ) ≤ -(κ * ρ) := by
  have hαA := n77_m9_abs_le_deg hu hv hα1 hα2
  obtain ⟨hA0, hA1⟩ := n77_m9_deg_pos h0 h1
  have hα' : |β - δ| < π / 2 := lt_of_le_of_lt hαA hA1
  obtain ⟨hcg, hsg1, hsg2⟩ := n77_m9_trig_g hg0 hg1
  have hι := n77_m9_iotaR_le h0 h1 hαA (hik.imp_left fun ⟨h, e⟩ ↦
    ⟨by have := n77_m9_deg_le h; rw [n77_m9_deg_zero] at this; linarith, e⟩)
  have hsin := n77_m9_sin_sub_ge hvg hgu hα1 hα2
  have hu' := n77_m9_qOK_ge h0 h1 hqu
  have hv' := n77_m9_qOK_ge h0 h1 hqv
  have h2δ : Real.sin (2 * δ) = Real.sin (n77_m9_deg g - (β - δ)) := by
    rw [show 2 * δ = n77_m9_deg g - (β - δ) by linarith]
  simp only [Int.cast_ofNat] at hu' hv'
  rcases hcode with ⟨hg, rfl, rfl⟩ | ⟨hg, rfl, rfl⟩ | ⟨hg, rfl, rfl⟩
  · have hX := n77_m9_X_right_neg (γ := β + δ) hρ hα' (by rw [hγ]; exact hsg2 hg)
    refine n77_m9_desc_right hadm hρ hι hX (by
      rw [hγ]; simp only [Int.cast_neg, Int.cast_one, Int.cast_zero] at hlin; linarith) ?_
    rw [h2δ, hγ]
    simp only [n77_m9_mu, ↓reduceIte, zero_mul, add_zero] at hu' hv'
    have := min_le_iff.1 hsin
    rcases this with h | h <;> linarith
  · have hX := n77_m9_X_right_A (γ := β + δ) hρ hα' (by rw [hγ]; exact hsg1 hg.le)
      (n77_m9_M_mono hA0 hαA hA1)
    refine n77_m9_desc_right hadm hρ hι hX (by
      rw [hγ]; simp only [Int.cast_neg, Int.cast_one, Int.cast_zero] at hlin; linarith) ?_
    rw [h2δ, hγ]
    simp only [n77_m9_mu, one_ne_zero, ↓reduceIte] at hu' hv'
    have := min_le_iff.1 hsin
    rcases this with h | h <;> linarith
  · have hX := n77_m9_X_right_B (γ := β + δ) hρ hα' (by rw [hγ]; exact hsg1 hg.le)
      (n77_m9_K_mono hA0 hαA hA1)
    refine n77_m9_desc_right hadm hρ hι hX (by
      rw [hγ]; simp only [Int.cast_neg, Int.cast_one, Int.cast_zero] at hlin; linarith) ?_
    rw [h2δ, hγ]
    simp only [n77_m9_mu, OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one] at hu' hv'
    have := min_le_iff.1 hsin
    rcases this with h | h <;> linarith

end MockTheta.N77
