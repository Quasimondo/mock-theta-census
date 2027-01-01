module

public import MockTheta.N74BT169e
import Mathlib.Tactic

/-!
# v174 Theorem 169, part 6: the limit `f/ψ^{(c,e)} → 1/(1 − s₁y_c^b/2)`
-/

@[expose] public section

open Finset Complex Real Filter Topology Set

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.V189 MockTheta.K159 QSeries.Analytic

/-- `L = 1/(1 − s₁y_c^b/2)`, `y_c = e^{−v_c}`. -/
def n74_b_L169 (s₁ : ℂ) (b c : ℤ) : ℂ :=
  1 / (1 - s₁ * ((Real.exp (-(b * n74_b_vc c)) / 2 : ℝ) : ℂ))

lemma n74_b_bm_lt {a b c : ℤ} (hh : n74_b_hyp169 a b c) :
    max 0 (-(b : ℝ)) * n74_b_vc c < Real.log 2 := by
  rcases hh with hb | ⟨hb, -, hlog⟩
  · have : max 0 (-(b : ℝ)) = 0 := max_eq_left (by
      have : (0 : ℝ) ≤ b := by exact_mod_cast hb
      linarith)
    rw [this, zero_mul]; exact Real.log_pos (by norm_num)
  · have hb' : (b : ℝ) < 0 := by exact_mod_cast hb
    rw [max_eq_right (by linarith), ← abs_of_neg hb']; exact hlog

lemma n74_b_den_ne {s₁ : ℂ} (hs₁ : s₁ = 1 ∨ s₁ = -1) {x : ℝ} (hx : x < Real.log 2) :
    1 - s₁ * ((Real.exp x / 2 : ℝ) : ℂ) ≠ 0 := by
  intro h0
  have h := congrArg norm (sub_eq_zero.1 h0)
  rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
  have : ‖s₁‖ = 1 := by rcases hs₁ with rfl | rfl <;> simp
  rw [this, one_mul] at h
  have : Real.exp x < 2 := by
    calc Real.exp x < Real.exp (Real.log 2) := Real.exp_lt_exp.2 hx
      _ = 2 := Real.exp_log two_pos
  linarith

set_option maxHeartbeats 1000000 in
/-- The limit `f/ψ^{(c,e)} → L`. -/
theorem n74_b_T169_lim {a b c d e : ℤ} {s₁ : ℂ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (ha : 0 < a)
    (hc : 0 < c) (hb2 : b ^ 2 < a * c) (had : Even (a - d)) (hce : Even (c - e))
    (hh : n74_b_hyp169 a b c) :
    Tendsto (fun t ↦ n74_b_f 1 t s₁ 1 a b c d e 1 (-1) / (n74_b_psi c e t : ℂ)) (𝓝[>] 0)
      (𝓝 (n74_b_L169 s₁ b c)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  obtain ⟨hv0, -⟩ := n74_b_vc_spec hc
  set v := n74_b_vc c
  set k := n74_b_kc c v
  have hk0 : 0 ≤ k := n74_b_kc_vc_nonneg hc
  set bm := max 0 (-(b : ℝ))
  have hbm0 : 0 ≤ bm := le_max_left _ _
  have hbmv : bm * v < Real.log 2 := n74_b_bm_lt hh
  have hbmb : bm ≤ |(b : ℝ)| := max_le (abs_nonneg _) (neg_le_abs _)
  have hnb : -(b : ℝ) ≤ bm := le_max_right _ _
  set w₀ := (Real.log 2 + bm * v) / 2
  have hw₀ : w₀ < Real.log 2 := by simp only [w₀]; linarith
  set wl := -(|(b : ℝ)| * (v + 1))
  set η' := η / 4
  have hη' : 0 < η' := by positivity
  set L := n74_b_L169 s₁ b c
  set Lf : ℝ → ℂ := fun x ↦ 1 / (1 - s₁ * ((Real.exp (-(b * x)) / 2 : ℝ) : ℂ))
  have hbv : -(b * v) < Real.log 2 := by
    have : -((b : ℝ) * v) ≤ bm * v := by nlinarith
    linarith
  have hLc : ContinuousAt Lf v := by
    refine continuousAt_const.div ?_ (n74_b_den_ne hs₁ hbv)
    refine continuousAt_const.sub (continuousAt_const.mul ?_)
    exact Complex.continuous_ofReal.continuousAt.comp (by fun_prop)
  obtain ⟨ε₀, hε₀, hLε⟩ := Metric.continuousAt_iff.1 hLc η' hη'
  set ε := min (min 1 (ε₀ / 2)) ((Real.log 2 - bm * v) / (2 * (|(b : ℝ)| + 1)))
  have hD : 0 < Real.log 2 - bm * v := by linarith
  have hε : 0 < ε := lt_min (lt_min one_pos (by positivity)) (by positivity)
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hεε₀ : ε < ε₀ := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have hεb : |(b : ℝ)| * ε ≤ (Real.log 2 - bm * v) / 2 := by
    have h1 : ε ≤ (Real.log 2 - bm * v) / (2 * (|(b : ℝ)| + 1)) := min_le_right _ _
    have h2 : |(b : ℝ)| * ε ≤ |(b : ℝ)| * ((Real.log 2 - bm * v) / (2 * (|(b : ℝ)| + 1))) :=
      mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have h3 : |(b : ℝ)| * ((Real.log 2 - bm * v) / (2 * (|(b : ℝ)| + 1))) ≤
        (Real.log 2 - bm * v) / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [abs_nonneg (b : ℝ)]
    linarith
  obtain ⟨γ, hγ, hgap⟩ := n74_b_H1_gap ha hc hh hε
  obtain ⟨CP, hCP, hP⟩ := n74_b_P167 one_pos IsPrimitiveRoot.one hs₁ (Or.inl rfl) d e ha hc
    hb2 (Or.inl rfl) (Or.inr rfl) hγ
  obtain ⟨t₁, CI, ht₁, ht₁1, hCI, -, hunif⟩ := n74_b_Phi_unif hs₁ d ha (wl := wl) hw₀
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := hunif η' hη'
  obtain ⟨c₁, Cψ, hc₁, hCψ, hψ⟩ := n74_b_psi_bounds e hc
  set X := η' * c₁ * γ ^ 7 / ((1 + ‖L‖) * CP * 5040)
  have hX : 0 < X := by positivity
  refine ⟨min (min δ₁ t₁) (min 1 X), lt_min (lt_min hδ₁ ht₁) (lt_min one_pos hX),
    fun {t} ht htδ ↦ ?_⟩
  have ht0 : (0 : ℝ) < t := ht
  rw [Real.dist_eq, sub_zero, abs_of_pos ht0] at htδ
  have htδ₁ : t < δ₁ := htδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ht1 : t ≤ 1 := (htδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have htX : t < X := htδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hsa, -, hf, hGa, hβa, hind⟩ := n74_b_decomp hs₁ ha hc hb2 had hce ht0 ht1
  obtain ⟨hβs, hψlo, -⟩ := hψ t ht0 ht1
  have hβ0 := n74_b_beta_pos c e t
  -- the window
  have hW : ∀ n ∈ {n : ℕ | |(n : ℝ) * t - v| ≤ ε},
      ‖(n74_b_beta c e t n : ℂ) * n74_b_Phi s₁ a d t (-(b * n * t)) -
        L * n74_b_beta c e t n‖ ≤ 2 * η' * n74_b_beta c e t n := by
    intro n hn
    have hn' : |(n : ℝ) * t - v| ≤ ε := hn
    have hnt := abs_le.1 hn'
    have hnt0 : (0 : ℝ) ≤ n * t := by positivity
    set w := -((b : ℝ) * n * t)
    have hw0 : w ≤ w₀ := by
      have h1 : w ≤ bm * (n * t) := by simp only [w]; nlinarith
      have h2 : bm * (n * t) ≤ bm * v + bm * ε := by nlinarith
      have h3 : bm * ε ≤ |(b : ℝ)| * ε := mul_le_mul_of_nonneg_right hbmb hε.le
      simp only [w₀]; linarith
    have hwl : wl ≤ w := by
      have h1 : -(|(b : ℝ)| * (n * t)) ≤ w := by
        simp only [w]; nlinarith [le_abs_self (b : ℝ)]
      have h2 : |(b : ℝ)| * (n * t) ≤ |(b : ℝ)| * (v + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      simp only [wl]; linarith
    have h1 := hδ₁' t w ht0 htδ₁ hwl hw0
    have h2 : dist (Lf (n * t)) (Lf v) < η' := hLε (by rw [Real.dist_eq]; linarith)
    have hLf : Lf (n * t) = 1 / (1 - s₁ * ((Real.exp w / 2 : ℝ) : ℂ)) := by
      simp only [Lf, w]; ring_nf
    rw [dist_eq_norm, hLf] at h2
    have h3 : ‖n74_b_Phi s₁ a d t w - L‖ ≤ 2 * η' := by
      have := norm_sub_le_norm_sub_add_norm_sub (n74_b_Phi s₁ a d t w)
        (1 / (1 - s₁ * ((Real.exp w / 2 : ℝ) : ℂ))) L
      have hLv : Lf v = L := rfl
      rw [hLv] at h2
      linarith
    have e : (n74_b_beta c e t n : ℂ) * n74_b_Phi s₁ a d t w - L * n74_b_beta c e t n =
        (n74_b_beta c e t n : ℂ) * (n74_b_Phi s₁ a d t w - L) := by ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hβ0 n).le, mul_comm]
    exact mul_le_mul_of_nonneg_right h3 (hβ0 n).le
  obtain ⟨-, hmain⟩ := n74_b_split_bound {n : ℕ | |(n : ℝ) * t - v| ≤ ε} (η := 2 * η')
    (by positivity) (fun n ↦ (hβ0 n).le) hβs hsa hGa hβa hW
  rw [← hf, ← hind ε v] at hmain
  -- the bound of Lemma P167 outside the window
  have hPb := (hP {x : ℝ × ℝ | ε < |x.2 - v|} (k - γ)
    (fun U V hU hV hx ↦ hgap U V hU hV (le_of_lt hx)) t ht0 ht1).2
  have hmax : max (k - γ) (-γ) = k - γ := max_eq_left (by linarith)
  have hexp : Real.exp ((k - γ) / t) = Real.exp (k / t) * Real.exp (-(γ / t)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hdec := n74_b_decay hγ ht0
  have ht3 : t ^ 3 ≤ X := by
    have : t ^ 3 ≤ t := by
      have : t ^ 2 ≤ 1 := by nlinarith
      nlinarith
    linarith
  set Sout := ∑' p : ℕ × ℕ, {p : ℕ × ℕ | (((1 : ℕ) : ℝ) * (p.1 * t), ((1 : ℕ) : ℝ) * (p.2 * t)) ∈
    {x : ℝ × ℝ | ε < |x.2 - v|}}.indicator
    (fun p ↦ ‖n74_b_term 1 t s₁ 1 a b c d e 1 (-1) p‖) p
  have hSout : Sout ≤ η' * c₁ / (1 + ‖L‖) * Real.exp (k / t) := by
    have e1 : Sout ≤ CP / t ^ 4 * Real.exp ((k - γ) / t) :=
      hPb.trans_eq (by rw [hmax, Nat.cast_one, one_pow, one_mul])
    rw [hexp] at e1
    have e2 : CP / t ^ 4 * (Real.exp (k / t) * Real.exp (-(γ / t))) =
        CP * (1 / t ^ 4 * Real.exp (-(γ / t))) * Real.exp (k / t) := by ring
    have e3 : CP * (1 / t ^ 4 * Real.exp (-(γ / t))) ≤ CP * (5040 * X / γ ^ 7) := by
      refine mul_le_mul_of_nonneg_left (hdec.trans ?_) hCP.le
      gcongr
    have e4 : CP * (5040 * X / γ ^ 7) = η' * c₁ / (1 + ‖L‖) := by
      simp only [X]; field_simp
    rw [e2] at e1
    calc Sout ≤ CP * (1 / t ^ 4 * Real.exp (-(γ / t))) * Real.exp (k / t) := e1
      _ ≤ CP * (5040 * X / γ ^ 7) * Real.exp (k / t) := by gcongr
      _ = η' * c₁ / (1 + ‖L‖) * Real.exp (k / t) := by rw [e4]
  have hψpos : 0 < n74_b_psi c e t := lt_of_lt_of_le (by positivity) hψlo
  have hψc : (n74_b_psi c e t : ℂ) ≠ 0 := by exact_mod_cast hψpos.ne'
  have hfin : ‖n74_b_f 1 t s₁ 1 a b c d e 1 (-1) - L * (n74_b_psi c e t : ℂ)‖ ≤
      3 * η' * n74_b_psi c e t := by
    have e5 : (1 + ‖L‖) * Sout ≤ η' * c₁ * Real.exp (k / t) := by
      have := mul_le_mul_of_nonneg_left hSout (show 0 ≤ 1 + ‖L‖ by positivity)
      have e : (1 + ‖L‖) * (η' * c₁ / (1 + ‖L‖) * Real.exp (k / t)) =
          η' * c₁ * Real.exp (k / t) := by field_simp
      linarith
    have e6 : η' * c₁ * Real.exp (k / t) ≤ η' * n74_b_psi c e t := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hψlo hη'.le
    have : ‖n74_b_f 1 t s₁ 1 a b c d e 1 (-1) - L * (n74_b_psi c e t : ℂ)‖ ≤
        2 * η' * n74_b_psi c e t + (1 + ‖L‖) * Sout := hmain
    linarith
  rw [dist_eq_norm, show n74_b_f 1 t s₁ 1 a b c d e 1 (-1) / (n74_b_psi c e t : ℂ) - L =
    (n74_b_f 1 t s₁ 1 a b c d e 1 (-1) - L * (n74_b_psi c e t : ℂ)) / (n74_b_psi c e t : ℂ) by
    rw [sub_div, mul_div_assoc, div_self hψc, mul_one], norm_div, Complex.norm_real,
    Real.norm_of_nonneg hψpos.le,
    div_lt_iff₀ hψpos]
  have : 3 * η' * n74_b_psi c e t < η * n74_b_psi c e t := by
    simp only [η']; nlinarith
  linarith

end MockTheta.N74
