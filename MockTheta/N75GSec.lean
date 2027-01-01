module

public import MockTheta.N75GHank
public import MockTheta.N75GT227u
public import MockTheta.N71F2Sector
import Mathlib.Tactic

/-!
# The sectors at `q = ±i` with the cut `J₄ = ⌊√n/8⌋` (v219, proof of Theorem 232)

With `t = t_n`, `λ = √15`, `J = J₄(n)` and `τ = t(1 + iσ)`: on the sector `|θ − π/2| ≤ λt`
(`θ = π/2 − tσ`) the integrand is `(−i)ⁿθ₄(ie^{−τ})𝒪(ie^{−τ})e^{nτ}` (`N71.n71_f2_G`). With
`θ₄(ie^{−τ}) = √πτ^{−1/2}(½(1 − i) + ϑ)`, `|ϑ| ≤ 6e^{−π²ϰ/4}`, and the uniform form of Theorem 227
(`n75_g_T227u`, given Lemma P273 (c)) `𝒪 = e^{A/τ}(S + ε) + 𝔈`, `S = Σ_{j<J} d^±_jτ^j`:

  `θ₄𝒪e^{nτ} − √π·½(1 − i)·Σ_{j<J} d^±_je^{A/τ+nτ}τ^{j−1/2}
     = √πτ^{−1/2}e^{nτ}[½(1 − i)(e^{A/τ}ε + 𝔈) + ϑ(e^{A/τ}(S + ε) + 𝔈)]`

(`n75_g_core`), with `A = ±iV/8` for `±σ ≥ 0`. The three terms give `t^{−k}e^{x*/t}`:
`e^{a₄/t}e^{nt}|ε|` by `n75_g_K`, `e^{nt}|𝔈|` has the exponent `V/16 + V/32`, and
`e^{nt}|S| ≤ Ct^{−2}e^{V/(16t)}`. The segments are completed with `n75_g_hankel`; the sector at
`q = −i` is the complex conjugate (`N71.n71_f2_sector_conj`), so the two sectors give
`2·Re[(−i)ⁿ√π·½(1 − i)Σ_{j<J}(d⁺_j𝔅^{½}_j(iV/8, n) + d⁻_j𝔅^{½}_j(−iV/8, n))] = C⁽⁴⁾_J(n)`
(`n75_g_sectors`).
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Finset
open scoped Interval

noncomputable section

namespace MockTheta.N75

open MockTheta.V189 MockTheta.V210 MockTheta.V215 MockTheta.N60 MockTheta.N71 MockTheta.N44
  MockTheta.N48

lemma n75_g_continuous_g_line (A : ℂ) (n : ℝ) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    Continuous fun σ : ℝ ↦ n60d_g A n j (n44_tau t σ) := by
  have h := n60d_continuous_g_vert A n j ht
  have e : (fun σ : ℝ ↦ n60d_g A n j (n44_tau t σ)) =
      (fun y : ℝ ↦ n60d_g A n j (t + y * I)) ∘ (fun σ : ℝ ↦ t * σ) := by
    funext σ; simp only [Function.comp, n44_tau]; congr 1; push_cast; ring
  rw [e]; exact h.comp (by fun_prop)

/-- `e^{A/τ+nτ}τ^{j−1/2} = e^{A/τ}e^{nτ}τ^{−1/2}τ^j`. -/
lemma n75_g_g_split (A : ℂ) (n : ℝ) (j : ℕ) {τ : ℂ} (hτ : τ ≠ 0) :
    n60d_g A n j τ = cexp (A / τ) * cexp (n * τ) * τ ^ (-(1 / 2 : ℂ)) * τ ^ j := by
  rw [n60d_g, Complex.exp_add, show (j : ℂ) - 1 / 2 = (j : ℂ) + (-(1 / 2 : ℂ)) by ring,
    Complex.cpow_add _ _ hτ, Complex.cpow_natCast]
  ring

/-- **The integrand at one point of the sector against the cut model.** -/
lemma n75_g_core {t σ : ℝ} (ht : 0 < t) (ht64 : t ≤ 1 / 64) (hσ : |σ| ≤ √15) (n : ℕ)
    {A : ℂ} (J : ℕ) (d : ℕ → ℂ) {ε E : ℂ}
    (hO : oeF (I * cexp (-n44_tau t σ)) =
      cexp (A / n44_tau t σ) * (∑ j ∈ range J, d j * n44_tau t σ ^ j + ε) + E)
    (hA0 : 0 ≤ (A / n44_tau t σ).re)
    (hA : (A / n44_tau t σ).re ≤ Vcl * |σ| / (8 * t * (1 + σ ^ 2))) :
    ‖n71_f2_G t n σ - ((√π : ℝ) : ℂ) * ((1 - I) / 2) *
        ∑ j ∈ range J, d j * n60d_g A n j (n44_tau t σ)‖ ≤
      √π / √t * Real.exp (n * t) * (7 * (‖cexp (A / n44_tau t σ)‖ * ‖ε‖) + 7 * ‖E‖ +
        6 * ‖∑ j ∈ range J, d j * n44_tau t σ ^ j‖) := by
  set τ := n44_tau t σ
  have hre : 0 < τ.re := by simpa [τ, n44_tau] using ht
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hre; simp at hre
  have hσ2 := n60d_sigma_sq hσ
  have hD : 0 < 1 + σ ^ 2 := by positivity
  have hκ := n71_f2_re_inv (σ := σ) ht
  have hy1 : 1 ≤ (1 / τ).re := by
    rw [hκ, le_div_iff₀ (by positivity)]; nlinarith
  obtain ⟨ϑ, hθ, hϑ⟩ := n71_f2_theta4_i_expand hre hy1
  have hnorm : t ≤ ‖τ‖ := by
    have := Complex.re_le_norm τ; simpa [τ, n44_tau] using this
  have hP : ‖((√π : ℝ) : ℂ) * τ ^ (-(1 / 2 : ℂ))‖ ≤ √π / √t := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      norm_cpow_neg_half, div_eq_mul_inv]
    gcongr
  have hN : ‖cexp (n * τ)‖ = Real.exp (n * t) := by
    rw [Complex.norm_exp]; congr 1; simp [τ, n44_tau]
  set y := Real.exp (-(π ^ 2 * (1 / τ).re / 4))
  have hay : ‖cexp (A / τ)‖ * y ≤ 1 := by
    rw [Complex.norm_exp, ← Real.exp_add, Real.exp_le_one_iff, hκ]
    have hV := Vcl_le
    have hπ : 9 < π ^ 2 := by nlinarith [Real.pi_gt_three]
    have h4 : |σ| ≤ 4 := hσ.trans (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩)
    have e : Vcl * |σ| / (8 * t * (1 + σ ^ 2)) + -(π ^ 2 * (1 / (t * (1 + σ ^ 2))) / 4) =
        (Vcl * |σ| - 2 * π ^ 2) / (8 * t * (1 + σ ^ 2)) := by field_simp; ring
    have : (Vcl * |σ| - 2 * π ^ 2) / (8 * t * (1 + σ ^ 2)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [abs_nonneg σ]) (by positivity)
    linarith
  have hy : y ≤ 1 :=
    Real.exp_le_one_iff.2 (by have : 0 ≤ π ^ 2 * (1 / τ).re := by positivity
                              linarith)
  have hy0 : 0 ≤ y := (Real.exp_pos _).le
  have he1 : 1 ≤ ‖cexp (A / τ)‖ := by
    rw [Complex.norm_exp]; exact Real.one_le_exp hA0
  set S := ∑ j ∈ range J, d j * τ ^ j
  have hsum : ∑ j ∈ range J, d j * n60d_g A n j τ =
      cexp (A / τ) * cexp (n * τ) * τ ^ (-(1 / 2 : ℂ)) * S := by
    simp only [S, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [n75_g_g_split A n j hτ0]; push_cast; ring
  have hG : n71_f2_G t n σ = ((√π : ℝ) : ℂ) * τ ^ (-(1 / 2 : ℂ)) * ((1 - I) / 2 + ϑ) *
      ((cexp (A / τ) * (S + ε) + E) * cexp (n * τ)) := by
    rw [n71_f2_G, hθ, hO]; ring
  have hid : n71_f2_G t n σ - ((√π : ℝ) : ℂ) * ((1 - I) / 2) *
      ∑ j ∈ range J, d j * n60d_g A n j τ =
      (((√π : ℝ) : ℂ) * τ ^ (-(1 / 2 : ℂ))) * cexp (n * τ) *
        ((1 - I) / 2 * (cexp (A / τ) * ε + E) + ϑ * (cexp (A / τ) * (S + ε) + E)) := by
    rw [hG, hsum]; ring
  rw [hid]
  have h1I : ‖(1 - I : ℂ) / 2‖ ≤ 1 := by
    rw [norm_div, RCLike.norm_ofNat, div_le_one (by norm_num)]
    exact (norm_sub_le _ _).trans (by simp; norm_num)
  set eA := ‖cexp (A / τ)‖
  have hin : ‖(1 - I) / 2 * (cexp (A / τ) * ε + E) + ϑ * (cexp (A / τ) * (S + ε) + E)‖ ≤
      7 * (eA * ‖ε‖) + 7 * ‖E‖ + 6 * ‖S‖ := by
    have hA1 : ‖(1 - I) / 2 * (cexp (A / τ) * ε + E)‖ ≤ eA * ‖ε‖ + ‖E‖ := by
      rw [norm_mul]
      have : ‖cexp (A / τ) * ε + E‖ ≤ eA * ‖ε‖ + ‖E‖ :=
        (norm_add_le _ _).trans (by rw [norm_mul])
      calc ‖(1 - I : ℂ) / 2‖ * ‖cexp (A / τ) * ε + E‖ ≤ 1 * (eA * ‖ε‖ + ‖E‖) := by
            gcongr
        _ = _ := one_mul _
    have hA2 : ‖ϑ * (cexp (A / τ) * (S + ε) + E)‖ ≤ 6 * ‖S‖ + 6 * (eA * ‖ε‖) + 6 * ‖E‖ := by
      rw [norm_mul]
      have hb : ‖cexp (A / τ) * (S + ε) + E‖ ≤ eA * (‖S‖ + ‖ε‖) + ‖E‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]; gcongr; exact norm_add_le _ _
      have hS0 := norm_nonneg S
      have hε0 := norm_nonneg ε
      have hE0 := norm_nonneg E
      calc ‖ϑ‖ * ‖cexp (A / τ) * (S + ε) + E‖ ≤ (6 * y) * (eA * (‖S‖ + ‖ε‖) + ‖E‖) := by
            gcongr
        _ = 6 * ((eA * y) * (‖S‖ + ‖ε‖)) + 6 * y * ‖E‖ := by ring
        _ ≤ 6 * (1 * (‖S‖ + ‖ε‖)) + 6 * 1 * ‖E‖ := by gcongr
        _ ≤ 6 * ‖S‖ + 6 * (eA * ‖ε‖) + 6 * ‖E‖ := by nlinarith
    linarith [norm_add_le ((1 - I) / 2 * (cexp (A / τ) * ε + E))
      (ϑ * (cexp (A / τ) * (S + ε) + E))]
  rw [norm_mul, norm_mul, hN]
  have h0 : 0 ≤ ‖(1 - I) / 2 * (cexp (A / τ) * ε + E) + ϑ * (cexp (A / τ) * (S + ε) + E)‖ :=
    norm_nonneg _
  calc ‖((√π : ℝ) : ℂ) * τ ^ (-(1 / 2 : ℂ))‖ * Real.exp (n * t) *
        ‖(1 - I) / 2 * (cexp (A / τ) * ε + E) + ϑ * (cexp (A / τ) * (S + ε) + E)‖
      ≤ √π / √t * Real.exp (n * t) * (7 * (eA * ‖ε‖) + 7 * ‖E‖ + 6 * ‖S‖) := by
        gcongr

/-- `Re(±iV/(8τ)) = ±Vσ/(8t(1 + σ²))`. -/
lemma n75_g_re_A {t : ℝ} (ht : 0 < t) (σ s : ℝ) :
    ((s : ℂ) * (I * ((Vcl / 8 : ℝ) : ℂ)) / n44_tau t σ).re =
      s * (Vcl * σ / (8 * t * (1 + σ ^ 2))) := by
  have e : (s : ℂ) * (I * ((Vcl / 8 : ℝ) : ℂ)) / n44_tau t σ =
      I * ((s * (Vcl / 8) : ℝ) : ℂ) / ((t : ℂ) + ((t * σ : ℝ) : ℂ) * I) := by
    simp only [n44_tau]; push_cast; ring
  rw [e, n75_g_re_div]
  have hD : 0 < 1 + σ ^ 2 := by positivity
  field_simp

/-- `e^{−nt}`-free form: `√π/√t ≤ √π·t^{−1}` for `0 < t ≤ 1`. -/
lemma n75_g_sqrt_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) : √π / √t ≤ √π * (1 / t) := by
  rw [div_eq_mul_one_div]
  gcongr
  rw [Real.le_sqrt' ht]; nlinarith

/-- One side of the sector: the integrand against the cut model, uniformly on the side. -/
lemma n75_g_side_pt {D : ℝ} {k : ℕ} {K : ℝ} (hD0 : 0 ≤ D)
    (hK : ∀ j : ℕ, ‖n48_dp227 j‖ ≤ K * j.factorial * (1 / 0.096) ^ j ∧
      ‖n48_dm227 j‖ ≤ K * j.factorial * (1 / 0.096) ^ j)
    {n : ℕ} (hn : 2 ≤ n) (h : n75_g_Cut (n71_f_t n) n (n75_b2_J4 n))
    {s σ : ℝ} (hs : s = 1 ∨ s = -1) (hσ0 : 0 ≤ s * σ) (hσ : |σ| ≤ √15) {ε E : ℂ}
    (hO : oeF (I * cexp (-n44_tau (n71_f_t n) σ)) =
      cexp ((s : ℂ) * (I * ((Vcl / 8 : ℝ) : ℂ)) / n44_tau (n71_f_t n) σ) *
        (∑ j ∈ range (n75_b2_J4 n), (if s = 1 then n48_dp227 j else n48_dm227 j) *
          n44_tau (n71_f_t n) σ ^ j + ε) + E)
    (hε : ‖ε‖ ≤ D / n71_f_t n ^ k * n75_g_W (n71_f_t n) σ (n75_b2_J4 n))
    (hE : ‖E‖ ≤ D * n71_f_t n ^ (-D) * Real.exp (Vcl / (32 * n71_f_t n))) :
    ‖n71_f2_G (n71_f_t n) n σ - ((√π : ℝ) : ℂ) * ((1 - I) / 2) *
        ∑ j ∈ range (n75_b2_J4 n), (if s = 1 then n48_dp227 j else n48_dm227 j) *
          n60d_g ((s : ℂ) * (I * ((Vcl / 8 : ℝ) : ℂ))) n j (n44_tau (n71_f_t n) σ)‖ ≤
      √π * (7 * D * (1 + 40 * Real.exp 3) + 7 * D + 6 * (K * (1 + Real.exp 1))) *
        (1 / n71_f_t n) ^ (k + 4 + ⌈D⌉₊) * Real.exp (n75_b3_xs / n71_f_t n) := by
  have hn1 : 1 ≤ n := by omega
  set t := n71_f_t n with htdef
  set J := n75_b2_J4 n
  have ht := h.pos
  have ht1 : t ≤ 1 := by linarith [h.small]
  have ht64 : t ≤ 1 / 64 := by linarith [h.small]
  have h1t := h.one_le_inv
  have hK0 : 0 ≤ K := by
    have := (norm_nonneg _).trans (hK 0).1; simpa using this
  set d : ℕ → ℂ := fun j ↦ if s = 1 then n48_dp227 j else n48_dm227 j
  have hd : ∀ j, ‖d j‖ ≤ K * j.factorial * (1 / 0.096) ^ j := fun j ↦ by
    simp only [d]; split_ifs
    · exact (hK j).1
    · exact (hK j).2
  set A := (s : ℂ) * (I * ((Vcl / 8 : ℝ) : ℂ))
  have hre := n75_g_re_A ht σ s
  have hσ2 : σ ^ 2 ≤ 15 := by
    have := sq_le_sq' (abs_le.1 hσ).1 (abs_le.1 hσ).2
    rwa [Real.sq_sqrt (by norm_num)] at this
  have hsσ : s * σ = |σ| := by
    rcases hs with rfl | rfl
    · rw [one_mul] at hσ0 ⊢; exact (abs_of_nonneg hσ0).symm
    · rw [neg_one_mul] at hσ0 ⊢; exact (abs_of_nonpos (by linarith)).symm
  have hreA : (A / n44_tau t σ).re = Vcl * |σ| / (8 * t * (1 + σ ^ 2)) := by
    rw [hre, ← hsσ]; ring
  have hA0 : 0 ≤ (A / n44_tau t σ).re := by
    rw [hreA]; exact div_nonneg (mul_nonneg n71_f_Vpos.le (abs_nonneg σ)) (by positivity)
  have hc := n75_g_core ht ht64 hσ n J d hO hA0 hreA.le
  refine hc.trans ?_
  -- the three terms
  have hnt := h.nt
  set X := Real.exp (n75_b3_xs / t)
  have hX0 : 0 < X := Real.exp_pos _
  have hpow : ∀ m, m ≤ k + 4 + ⌈D⌉₊ → (1 / t) ^ m ≤ (1 / t) ^ (k + 4 + ⌈D⌉₊) :=
    fun m hm ↦ pow_le_pow_right₀ h1t hm
  -- `e^{nt}e^{a₄/t}|ε|`
  have heA : ‖cexp (A / n44_tau t σ)‖ = Real.exp (Vcl * |σ| / (8 * t * (1 + σ ^ 2))) := by
    rw [Complex.norm_exp, hreA]
  have hWσ : n75_g_W t σ J = n75_g_W t |σ| J := by
    rcases abs_choice σ with h' | h' <;> rw [h']
    exact (n75_g_W_neg t σ J).symm
  have hσ2' : |σ| ^ 2 = σ ^ 2 := sq_abs σ
  have hK1 := n75_g_K h (abs_nonneg σ) hσ
  rw [hσ2'] at hK1
  have h1 : Real.exp (n * t) * (‖cexp (A / n44_tau t σ)‖ * ‖ε‖) ≤
      D * (1 + 40 * Real.exp 3) * (1 / t) ^ (k + 3) * X := by
    rw [heA]
    have hW0 := n75_g_W_nonneg ht σ J
    have : n75_g_W t σ J = Real.exp (-(0.0392 * (1 / (t * (1 + σ ^ 2))))) +
        J * n75_g_MJ J (1 / (t * (1 + σ ^ 2))) := rfl
    calc Real.exp (n * t) * (Real.exp (Vcl * |σ| / (8 * t * (1 + σ ^ 2))) * ‖ε‖)
        ≤ Real.exp (n * t) * (Real.exp (Vcl * |σ| / (8 * t * (1 + σ ^ 2))) *
            (D / t ^ k * n75_g_W t σ J)) := by gcongr
      _ = D * (1 / t) ^ k * (Real.exp (Vcl * |σ| / (8 * t * (1 + σ ^ 2))) *
            Real.exp (n * t) * n75_g_W t σ J) := by rw [one_div_pow]; field_simp
      _ ≤ D * (1 / t) ^ k * ((1 + 40 * Real.exp 3) * (1 / t) ^ 3 * X) := by
          rw [this]; gcongr
      _ = _ := by ring
  -- `e^{nt}|𝔈|`
  have h2 : Real.exp (n * t) * ‖E‖ ≤ D * (1 / t) ^ ⌈D⌉₊ * X := by
    have hr := n71_f2_rpow_le (C := D) ht ht1
    rw [abs_of_nonneg hD0] at hr
    have he : Real.exp (n * t) * Real.exp (Vcl / (32 * t)) ≤ X := by
      rw [← Real.exp_add, hnt]; refine Real.exp_le_exp.2 ?_
      rw [show Vcl / (16 * t) + Vcl / (32 * t) = (Vcl / 16 + Vcl / 32) / t by field_simp]
      refine div_le_div_of_nonneg_right ?_ ht.le
      have := Vcl_le'; have := n75_g_xs_lo; linarith
    calc Real.exp (n * t) * ‖E‖ ≤ Real.exp (n * t) * (D * (t ^ ⌈D⌉₊)⁻¹ *
          Real.exp (Vcl / (32 * t))) := by
          gcongr; exact hE.trans (by gcongr)
      _ = D * (1 / t) ^ ⌈D⌉₊ * (Real.exp (n * t) * Real.exp (Vcl / (32 * t))) := by
          rw [one_div_pow]; ring
      _ ≤ _ := by gcongr
  -- `e^{nt}|S|`
  have h3 : Real.exp (n * t) * ‖∑ j ∈ range J, d j * n44_tau t σ ^ j‖ ≤
      K * (1 + Real.exp 1) * (1 / t) ^ 2 * X := by
    have hτ4 : ‖n44_tau t σ‖ ≤ 4 * t := n44_norm_tau_le ht hσ
    have hS : ‖∑ j ∈ range J, d j * n44_tau t σ ^ j‖ ≤ K * (1 + Real.exp 1) * (1 / t) ^ 2 := by
      refine (norm_sum_le _ _).trans ?_
      refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_) (n75_g_sum_t hd hn1 ht1)
      rw [norm_mul, norm_pow]; gcongr
    have he : Real.exp (n * t) ≤ X := by
      rw [hnt]; refine Real.exp_le_exp.2 ?_
      rw [show Vcl / (16 * t) = (Vcl / 16) / t by field_simp]
      refine div_le_div_of_nonneg_right ?_ ht.le
      have := Vcl_le'; have := n75_g_xs_lo; linarith
    calc Real.exp (n * t) * ‖∑ j ∈ range J, d j * n44_tau t σ ^ j‖
        ≤ X * (K * (1 + Real.exp 1) * (1 / t) ^ 2) := by gcongr
      _ = _ := by ring
  have hsq := n75_g_sqrt_le ht ht1
  have hk3 := hpow (k + 3) (by omega)
  have hkD := hpow ⌈D⌉₊ (by omega)
  have hk2 := hpow 2 (by omega)
  have hP : 0 ≤ (1 / t) ^ (k + 4 + ⌈D⌉₊) := by positivity
  have hsum3 : 7 * (Real.exp (n * t) * (‖cexp (A / n44_tau t σ)‖ * ‖ε‖)) +
      7 * (Real.exp (n * t) * ‖E‖) +
      6 * (Real.exp (n * t) * ‖∑ j ∈ range J, d j * n44_tau t σ ^ j‖) ≤
      (7 * D * (1 + 40 * Real.exp 3) + 7 * D + 6 * (K * (1 + Real.exp 1))) *
        (1 / t) ^ (k + 3 + ⌈D⌉₊) * X := by
    have hk3' : (1 / t) ^ (k + 3) ≤ (1 / t) ^ (k + 3 + ⌈D⌉₊) := pow_le_pow_right₀ h1t (by omega)
    have hkD' : (1 / t) ^ ⌈D⌉₊ ≤ (1 / t) ^ (k + 3 + ⌈D⌉₊) := pow_le_pow_right₀ h1t (by omega)
    have hk2' : (1 / t) ^ 2 ≤ (1 / t) ^ (k + 3 + ⌈D⌉₊) := pow_le_pow_right₀ h1t (by omega)
    have hc1 : 0 ≤ D * (1 + 40 * Real.exp 3) := by positivity
    have hc3 : 0 ≤ K * (1 + Real.exp 1) := by positivity
    have e1 : D * (1 + 40 * Real.exp 3) * (1 / t) ^ (k + 3) * X ≤
        D * (1 + 40 * Real.exp 3) * (1 / t) ^ (k + 3 + ⌈D⌉₊) * X := by gcongr
    have e2 : D * (1 / t) ^ ⌈D⌉₊ * X ≤ D * (1 / t) ^ (k + 3 + ⌈D⌉₊) * X := by gcongr
    have e3 : K * (1 + Real.exp 1) * (1 / t) ^ 2 * X ≤
        K * (1 + Real.exp 1) * (1 / t) ^ (k + 3 + ⌈D⌉₊) * X := by gcongr
    nlinarith
  have hpk : (1 / t) * (1 / t) ^ (k + 3 + ⌈D⌉₊) = (1 / t) ^ (k + 4 + ⌈D⌉₊) := by
    rw [← pow_succ']; congr 1; omega
  have hC0 : 0 ≤ 7 * D * (1 + 40 * Real.exp 3) + 7 * D + 6 * (K * (1 + Real.exp 1)) := by
    positivity
  calc √π / √t * Real.exp (n * t) * (7 * (‖cexp (A / n44_tau t σ)‖ * ‖ε‖) + 7 * ‖E‖ +
        6 * ‖∑ j ∈ range J, d j * n44_tau t σ ^ j‖)
      = √π / √t * (7 * (Real.exp (n * t) * (‖cexp (A / n44_tau t σ)‖ * ‖ε‖)) +
          7 * (Real.exp (n * t) * ‖E‖) +
          6 * (Real.exp (n * t) * ‖∑ j ∈ range J, d j * n44_tau t σ ^ j‖)) := by ring
    _ ≤ √π * (1 / t) * ((7 * D * (1 + 40 * Real.exp 3) + 7 * D + 6 * (K * (1 + Real.exp 1))) *
          (1 / t) ^ (k + 3 + ⌈D⌉₊) * X) := by
        gcongr
    _ = √π * (7 * D * (1 + 40 * Real.exp 3) + 7 * D + 6 * (K * (1 + Real.exp 1))) *
          ((1 / t) * (1 / t) ^ (k + 3 + ⌈D⌉₊)) * X := by ring
    _ = _ := by rw [hpk]

end MockTheta.N75
