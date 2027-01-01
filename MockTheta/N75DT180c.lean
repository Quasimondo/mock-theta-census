module

public import MockTheta.N75DT180b
import Mathlib.Tactic

/-!
# v177 Theorem 180, part 3: the part `Σ β_n T_n` and the limit inside a block

`Σ β_n T_n` is small (`n75_d_T180_pt`, as in Theorem 176). Inside the block `k`, with `u = kN²t`:
`Σ_j R_j(u, t)·L_{Nk+j}` is close to `G(u, t) = Σ_j R_j(u, t)·A_j(u/N + jt)/(1 + 2e^{−b(u+Njt)})`
(`n75_d_W_approx`, from Theorem 178), `G` is continuous (`n75_d_G180_cont`) and `G(v_c, 0) = Ω⁻(ζ)`
(`n75_d_G180_vc`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.N60

/-! ### The part `Σ β_n T_n` -/

/-- The part `Σ β_n T_n`: pointwise bound. -/
lemma n75_d_T180_pt {N : ℕ} [NeZero N] (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    {a b c d e : ℤ} (ha : 1 ≤ a) (had : Even (a + d)) (hce : Even (c + e))
    (hD : 0 < a * c - b ^ 2) : ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ, 0 < t → (N : ℝ) ^ 2 * t ≤ 1 →
      ∀ n : ℕ, ‖n75_d_beta180 ζ c e t n * (n75_d_I178 ζ a b d t n - n75_d_L178 N ζ a b d t n)‖ ≤
        A / t * Real.exp (-((π ^ 2 / (2 * a + 1) - Real.log 2 ^ 2 * (a + c - 2 * b) /
          (2 * (a * c - b ^ 2))) / (N ^ 2 * t))) * Real.exp (-t) ^ n := by
  obtain ⟨C, C₁, hC, hC₁, hT0, -⟩ := n75_d_thm178 (b := b) hN hζ ha had
  obtain ⟨C₀, hC₀, hβ⟩ := n75_d_beta180_bd hN hζ hce
  have hT := fun t ht ht1 n ↦ (hT0 t ht ht1 n).2.2
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (show (0 : ℤ) < a by linarith)
  have hD' : (0 : ℝ) < a * c - b ^ 2 := by exact_mod_cast hD
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN.pos
  set l := Real.log 2 with hl
  set D : ℝ := a * c - b ^ 2 with hDdef
  set Q := l ^ 2 * (a + c - 2 * b) / (2 * D) with hQ
  set P := π ^ 2 / (2 * a + 1) with hP
  set K := C₁ + |(e : ℝ)| / 2 with hK
  have hK0 : 0 ≤ K := by positivity
  set α := D / (2 * a) with hα
  have hα0 : 0 < α := by positivity
  set β := K + 1 + l * (1 - b / a) with hβdef
  set K₂ := β ^ 2 / (4 * α) + l ^ 2 / (2 * a) - Q with hK₂
  refine ⟨Real.exp C₀ * C * Real.exp K₂, by positivity, fun t ht ht1 n ↦ ?_⟩
  set τ : ℝ := N ^ 2 * t with hτ
  have hτ0 : 0 < τ := by positivity
  set v : ℝ := n * t with hv
  have hv0 : 0 ≤ v := by positivity
  set V : ℝ := N * v with hV
  have hV0 : 0 ≤ V := by positivity
  have hvV : v ≤ V := by rw [hV]; nlinarith
  set R := l ^ 2 / (2 * a) + l * (1 - b / a) * V - α * V ^ 2 with hR
  have hkM : n75_d_k c V + n75_d_M a b V ≤ R := by
    have h1 := n75_d_M_sub_le (b := (b : ℝ)) 0 ha0 (v := V)
    have h2 := n75_d_B_le hV0
    have e1 : Real.log 2 ^ 2 / (2 * a) - b * Real.log 2 / a * V -
        (a * 0 - (b : ℝ) ^ 2) / (2 * a) * V ^ 2 - c * V ^ 2 / 2 + V * l = R := by
      rw [hR, hα, hDdef, hl]; field_simp; ring
    rw [n75_d_k]
    linarith
  have hRQ : R - Q ≤ 0 := by
    have e : Q - R = (l * (a - b) - D * V) ^ 2 / (2 * a * D) := by
      rw [hQ, hR, hα]; field_simp; ring
    have : 0 ≤ Q - R := by rw [e]; positivity
    linarith
  have hRQt : (R - Q) / τ ≤ R - Q := by
    rw [div_le_iff₀ hτ0]; nlinarith
  have hquad : K * V + (R - Q) ≤ K₂ - V := by
    have e : K₂ - V - (K * V + (R - Q)) = (2 * α * V - β) ^ 2 / (4 * α) := by
      rw [hK₂, hR, hβdef]; field_simp; ring
    have : 0 ≤ (2 * α * V - β) ^ 2 / (4 * α) := by positivity
    linarith
  have hKv : K * v ≤ K * V := mul_le_mul_of_nonneg_left hvV hK0
  have hb : ‖n75_d_beta180 ζ c e t n‖ ≤
      Real.exp C₀ * Real.exp (n75_d_k c V / τ + |(e : ℝ)| / 2 * v) := by
    refine (hβ t ht n).2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (Real.exp_pos _).le)
    have := mul_le_mul_of_nonneg_right (neg_le_abs (e : ℝ)) hv0
    linarith
  rw [norm_mul]
  have hTn := hT t ht ht1 n
  have hexp : n75_d_k c V / τ + |(e : ℝ)| / 2 * v + C₁ * v + (n75_d_M a b V - P) / τ ≤
      -((P - Q) / τ) + K₂ + -v := by
    have h3 : n75_d_k c V / τ + (n75_d_M a b V - P) / τ =
        (n75_d_k c V + n75_d_M a b V - R) / τ + (R - Q) / τ - (P - Q) / τ := by
      ring
    have h4 : (n75_d_k c V + n75_d_M a b V - R) / τ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hτ0.le
    have hKv' : K * v = C₁ * v + |(e : ℝ)| / 2 * v := by rw [hK]; ring
    linarith
  calc ‖n75_d_beta180 ζ c e t n‖ * ‖n75_d_I178 ζ a b d t n - n75_d_L178 N ζ a b d t n‖ ≤
      Real.exp C₀ * Real.exp (n75_d_k c V / τ + |(e : ℝ)| / 2 * v) *
        (C / t * Real.exp (C₁ * v) * Real.exp ((n75_d_M a b V - P) / τ)) :=
        mul_le_mul hb hTn (norm_nonneg _) (by positivity)
    _ = Real.exp C₀ * C / t * Real.exp (n75_d_k c V / τ + |(e : ℝ)| / 2 * v + C₁ * v +
          (n75_d_M a b V - P) / τ) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]; ring
    _ ≤ Real.exp C₀ * C / t * Real.exp (-((P - Q) / τ) + K₂ + -v) := by gcongr
    _ = _ := by
        rw [show -((P - Q) / τ) + K₂ + -v = -((P - Q) / τ) + (K₂ - n * t) by rw [hv]; ring,
          Real.exp_add, n75_d_exp_lin]
        ring

/-! ### The limit function inside a block -/

/-- `A_{j+Nk}(v) = A_j(v)`. -/
lemma n75_d_A178_period {N : ℕ} [NeZero N] (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (a b d : ℤ) (j k : ℕ) (v : ℝ) :
    n75_d_A178 N ζ a b d (j + N * k) v = n75_d_A178 N ζ a b d j v := by
  unfold n75_d_A178
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 3
  have : n75_d_E1 a d i.val + b * i.val * ((j + N * k : ℕ) : ℤ) =
      n75_d_E1 a d i.val + b * i.val * j + N * (b * i.val * k) := by push_cast; ring
  rw [this, n75_d_zpow_N hN.pos hζ]

/-- `G(u, t) = Σ_j R_j(u, t)·A_j(u/N + jt)/(1 + 2e^{−bN(u/N + jt)})`. -/
def n75_d_G180 (N : ℕ) [NeZero N] (ζ : ℂ) (a b c d e : ℤ) (u t : ℝ) : ℂ :=
  ∑ j : ZMod N, n75_d_R180 N ζ c e j.val u t *
    (n75_d_A178 N ζ a b d j.val (u / N + j.val * t) /
      (1 + 2 * (Real.exp (-(b * N * (u / N + j.val * t))) : ℂ)))

/-- `Ω⁻(ζ) = (1/(1 + 2y_c^b))·Σ_{s<N} ζ^{E₂(s)}x^{cs}(−ζx; ζ)_s·Σ_{r<N} (−1)^r ζ^{E₁(r)+brs}x^{br}
(−ζ; ζ)_r` with `x = e^{−v_c/N}`, `y_c = e^{−v_c}`. -/
def n75_d_Omega (N : ℕ) [NeZero N] (ζ : ℂ) (a b c d e : ℤ) (vc : ℝ) : ℂ :=
  1 / (1 + 2 * (Real.exp (-(b * vc)) : ℂ)) * ∑ s : ZMod N, ζ ^ n75_d_E1 c e s.val *
    (Real.exp (-(c * vc * s.val / N)) : ℂ) *
    qPochhammer (-ζ * (Real.exp (-(vc / N)) : ℂ)) ζ s.val *
    ∑ r : ZMod N, (-1) ^ r.val * ζ ^ (n75_d_E1 a d r.val + b * r.val * s.val) *
      (Real.exp (-(b * vc * r.val / N)) : ℂ) * qPochhammer (-ζ) ζ r.val

lemma n75_d_den180_ne (x : ℝ) : (1 + 2 * (Real.exp x : ℂ)) ≠ 0 := by
  have : (1 + 2 * (Real.exp x : ℂ)) = ((1 + 2 * Real.exp x : ℝ) : ℂ) := by push_cast; ring
  rw [this]; exact_mod_cast (by positivity : (0 : ℝ) < 1 + 2 * Real.exp x).ne'

/-- `G(v_c, 0) = Ω⁻(ζ)`. -/
lemma n75_d_G180_vc {N : ℕ} [NeZero N] (hN : 0 < N) (ζ : ℂ) (a b c d e : ℤ) (vc : ℝ) :
    n75_d_G180 N ζ a b c d e vc 0 = n75_d_Omega N ζ a b c d e vc := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hden : (1 + 2 * (Real.exp (-(b * N * (vc / N + 0))) : ℂ)) =
      1 + 2 * (Real.exp (-(b * vc)) : ℂ) := by
    rw [show (b : ℝ) * N * (vc / N + 0) = b * vc by rw [add_zero]; field_simp]
  unfold n75_d_G180 n75_d_Omega
  simp only [mul_zero, add_zero]
  rw [show (vc / N + 0 : ℝ) = vc / N by ring] at hden
  simp only [hden]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  unfold n75_d_R180 n75_d_A178
  simp only [neg_zero, Real.exp_zero, ofReal_one, mul_one, zero_mul]
  have hx : ∀ r : ℕ, (Real.exp (-(b * (vc / N) * r)) : ℂ) = (Real.exp (-(b * vc * r / N)) : ℂ) :=
    fun r ↦ by congr 3; ring
  simp only [hx]
  field_simp

/-- `G` is continuous on `ℝ × ℝ`. -/
lemma n75_d_G180_cont (N : ℕ) [NeZero N] (ζ : ℂ) (a b c d e : ℤ) :
    Continuous (fun p : ℝ × ℝ ↦ n75_d_G180 N ζ a b c d e p.1 p.2) := by
  unfold n75_d_G180
  refine continuous_finsetSum _ fun j _ ↦ ?_
  refine Continuous.mul ?_ (Continuous.div ?_ (by fun_prop) fun p ↦ n75_d_den180_ne _)
  · unfold n75_d_R180 qPochhammer
    refine Continuous.mul (by fun_prop) (continuous_finsetProd _ fun i _ ↦ by fun_prop)
  · unfold n75_d_A178
    exact continuous_finsetSum _ fun i _ ↦ by fun_prop

/-- `|R_j(u, t)| ≤ e^{|E₂(j)|}·2^j` for `u ≥ 0`, `0 ≤ t ≤ 1`, `c ≥ 0`. -/
lemma n75_d_R180_bd {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {c e : ℤ}
    (hc : 0 ≤ c) (j : ℕ) {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖n75_d_R180 N ζ c e j u t‖ ≤ Real.exp |(n75_d_E1 c e j : ℝ)| * 2 ^ j := by
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hN.ne'
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
  rw [n75_d_R180, norm_mul, norm_mul, norm_mul, norm_zpow, hζ1, one_zpow, one_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 : Real.exp (-(c * u * j / N)) ≤ 1 := Real.exp_le_one_iff.2 (by
    rw [neg_nonpos]; positivity)
  have h2 : Real.exp (-(t * n75_d_E1 c e j)) ≤ Real.exp |(n75_d_E1 c e j : ℝ)| := by
    refine Real.exp_le_exp.2 ?_
    have : |t * (n75_d_E1 c e j : ℝ)| ≤ |(n75_d_E1 c e j : ℝ)| := by
      rw [abs_mul, abs_of_nonneg ht]
      exact mul_le_of_le_one_left (abs_nonneg _) ht1
    linarith [neg_abs_le (t * (n75_d_E1 c e j : ℝ))]
  have h3 : ‖qPochhammer (-(ζ * (Real.exp (-t) : ℂ)) * (Real.exp (-(u / N)) : ℂ))
      (ζ * (Real.exp (-t) : ℂ)) j‖ ≤ 2 ^ j := by
    rw [qPochhammer, norm_prod]
    calc ∏ i ∈ Finset.range j, ‖1 - -(ζ * (Real.exp (-t) : ℂ)) * (Real.exp (-(u / N)) : ℂ) *
          (ζ * (Real.exp (-t) : ℂ)) ^ i‖ ≤ ∏ _i ∈ Finset.range j, (2 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
          refine (norm_sub_le _ _).trans ?_
          rw [norm_one, norm_mul, norm_mul, norm_neg, norm_pow, norm_mul, hζ1, one_mul,
            Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
            Real.norm_of_nonneg (Real.exp_pos _).le]
          have e1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
          have e2 : Real.exp (-(u / N)) ≤ 1 := Real.exp_le_one_iff.2 (by
            rw [neg_nonpos]; positivity)
          have e3 : Real.exp (-t) ^ i ≤ 1 := pow_le_one₀ (Real.exp_pos _).le e1
          have e4 : Real.exp (-t) * Real.exp (-(u / N)) * Real.exp (-t) ^ i ≤ 1 := by
            have h0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
            calc Real.exp (-t) * Real.exp (-(u / N)) * Real.exp (-t) ^ i ≤ 1 * 1 * 1 := by
                  gcongr
              _ = 1 := by ring
          linarith
      _ = 2 ^ j := by simp
  calc Real.exp (-(c * u * j / N)) * Real.exp (-(t * n75_d_E1 c e j)) *
        ‖qPochhammer (-(ζ * (Real.exp (-t) : ℂ)) * (Real.exp (-(u / N)) : ℂ))
          (ζ * (Real.exp (-t) : ℂ)) j‖ ≤ 1 * Real.exp |(n75_d_E1 c e j : ℝ)| * 2 ^ j := by
        gcongr
    _ = _ := by ring

end MockTheta.N75
