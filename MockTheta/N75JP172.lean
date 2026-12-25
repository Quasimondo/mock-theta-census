module

public import MockTheta.N75JP172a
import Mathlib.Tactic

/-!
# v178 Lemma P172 (a): `Φ⁻(ε)/E → φ^{1/2}λ_{ε+N}`

The window estimate with a sign (`n75_j_coreS`) gives `Φ⁻(2k)/E → Λ⁻_{2k}` for `k ≥ 0`; since
`(−1)^c = ζ^{Mc}` and `x_N^{−M} = φ^{1/2}`, `Λ⁻_{2k} = φ^{1/2}Λ_{2k+N}`. For `k < 0` the relation
`Φ⁻(e) + Φ⁻(e + 2) = 2 − q^{1+e/2}Φ⁻(e + 4)` (the signed Lemma P156) and the recurrence of `λ`
(the limit of Lemma P156, with `ζ^M = −1`) carry the limit downwards.
-/

@[expose] public section

open Finset Complex QSeries.Analytic Filter Topology

noncomputable section

namespace MockTheta.N75

open MockTheta.N55 MockTheta.N57 MockTheta.N69 MockTheta.N74

variable {M : ℕ} {ζ : ℂ}

/-- Downward induction over `ℤ` from the non-negative integers. -/
lemma n75_j_down {P : ℤ → Prop} (h0 : ∀ k : ℕ, P k)
    (h : ∀ k : ℤ, k < 0 → P (k + 1) → P (k + 2) → P k) : ∀ k, P k := by
  have key : ∀ n : ℕ, ∀ k : ℤ, -(n : ℤ) ≤ k → P k := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have := h0 k.toNat
      rwa [Int.toNat_of_nonneg (by simpa using hk)] at this
    | succ n ih =>
      intro k hk
      push_cast at hk
      rcases lt_or_ge k (-(n : ℤ)) with hlt | hle
      · exact h k (by omega) (ih _ (by omega)) (ih _ (by omega))
      · exact ih k hle
  intro k
  exact key k.natAbs k (by omega)

/-- The signed Lemma P156: `Φ⁻(e) + Φ⁻(e + 2) = 2 − q^{1+e/2}Φ⁻(e + 4)`, `e = 2k`. -/
lemma n75_j_PhiS_rec (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (k : ℤ) :
    n75_j_PhiS ζ t (-1) k + n75_j_PhiS ζ t (-1) (k + 1) =
      2 - (ζ * cexp (-t)) ^ (1 + k) * n75_j_PhiS ζ t (-1) (k + 2) := by
  obtain ⟨C, hC⟩ := n74_a_bounds hζ hM
  have hs := fun j ↦ n75_j_summable_S hC hζ hM ht ht1 j (s := -1) (Or.inr rfl)
  set q := ζ * cexp (-t) with hq
  have hq0 : q ≠ 0 := n74_a_q_ne hζ hM t
  rw [sub_eq_add_neg, ← neg_mul]
  unfold n75_j_PhiS
  rw [← (hs k).tsum_add (hs (k + 1)), ((hs k).add (hs (k + 1))).tsum_eq_zero_add,
    ← tsum_mul_left]
  have h0 : (-1 : ℂ) ^ 0 * n74_a_T ζ t k 0 + (-1) ^ 0 * n74_a_T ζ t (k + 1) 0 = 2 := by
    simp [n74_a_T, qPochhammer]; norm_num
  rw [h0]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have key : n74_a_T ζ t k (n + 1) + n74_a_T ζ t (k + 1) (n + 1) =
      q ^ (1 + k) * n74_a_T ζ t (k + 2) n := by
    have hP := n74_a_negPoch_ne hζ hM ht n
    have h1 : 1 + q ^ (n + 1) ≠ 0 := n74_a_one_add_ne (n74_a_norm_q_pow_lt hζ hM ht n.succ_pos)
    unfold n74_a_T
    rw [← hq, n74_a_negPoch_succ]
    have e1 : ((n + 1 : ℕ) : ℤ) ^ 2 + (k + 1) * ((n + 1 : ℕ) : ℤ) =
        (((n + 1 : ℕ) : ℤ) ^ 2 + k * ((n + 1 : ℕ) : ℤ)) + ((n + 1 : ℕ) : ℤ) := by ring
    have e2 : (1 + k) + ((n : ℤ) ^ 2 + (k + 2) * n) =
        ((n + 1 : ℕ) : ℤ) ^ 2 + k * ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    have hA : q ^ (((n + 1 : ℕ) : ℤ) ^ 2 + (k + 1) * ((n + 1 : ℕ) : ℤ)) =
        q ^ (((n + 1 : ℕ) : ℤ) ^ 2 + k * ((n + 1 : ℕ) : ℤ)) * q ^ (n + 1) := by
      rw [e1, zpow_add₀ hq0, zpow_natCast]
    have hB : q ^ (1 + k) * q ^ ((n : ℤ) ^ 2 + (k + 2) * n) =
        q ^ (((n + 1 : ℕ) : ℤ) ^ 2 + k * ((n + 1 : ℕ) : ℤ)) := by
      rw [← zpow_add₀ hq0, e2]
    rw [hA, mul_div_assoc', hB]
    field_simp
  rw [pow_succ]
  linear_combination (-1 : ℂ) ^ n * (-1) * key

/-- `φ^{1/2}·x_N^M = 1`. -/
lemma n75_j_sqrt_x (hM : 0 < M) : Real.sqrt Real.goldenRatio * n74_a_x M ^ M = 1 := by
  rw [n74_a_x, n57c_uN, ← Real.exp_nat_mul, Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos Real.goldenRatio_pos, ← Real.exp_add, Real.exp_eq_one_iff]
  have : (M : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma n75_j_zeta_M (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) : ζ ^ M = -1 := by
  have h2 : IsPrimitiveRoot (ζ ^ M) 2 := hζ.pow (by omega) (by ring)
  exact h2.eq_neg_one_of_two_right

/-- `Λ⁻_{2k} = φ^{1/2}Λ_{2k+N}`. -/
lemma n75_j_LamS_neg (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (k : ℕ) :
    n75_j_LamS M ζ (-1) k = (Real.sqrt Real.goldenRatio : ℂ) * n74_a_Lam M ζ (k + M) := by
  have hsx : ((Real.sqrt Real.goldenRatio : ℝ) : ℂ) * ((n74_a_x M : ℝ) : ℂ) ^ M = 1 := by
    exact_mod_cast n75_j_sqrt_x hM
  have hζM := n75_j_zeta_M hζ hM
  unfold n75_j_LamS n74_a_Lam
  rw [mul_sum]
  refine sum_congr rfl fun c _ ↦ ?_
  have e1 : ζ ^ (c ^ 2 + (k + M) * c) = ζ ^ (c ^ 2 + k * c) * (-1) ^ c := by
    rw [show c ^ 2 + (k + M) * c = (c ^ 2 + k * c) + M * c by ring, pow_add, pow_mul, hζM]
  have e2 : ((n74_a_x M : ℝ) : ℂ) ^ (2 * c + (k + M)) =
      ((n74_a_x M : ℝ) : ℂ) ^ (2 * c + k) * ((n74_a_x M : ℝ) : ℂ) ^ M := by
    rw [show 2 * c + (k + M) = (2 * c + k) + M by ring, pow_add]
  rw [e1, e2]
  linear_combination (-((-1 : ℂ) ^ c * ζ ^ (c ^ 2 + k * c) * ((n74_a_x M : ℝ) : ℂ) ^ (2 * c + k) /
    qPochhammer (-(ζ * (n74_a_x M : ℝ))) ζ c)) * hsx

/-- The recurrence of `λ` at every integer: `λ_e + λ_{e+2} = ζ^{1+e/2}λ_{e+4}` (the limit of
Lemma P156). -/
lemma n75_j_lam_rec (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (j : ℤ) :
    n74_a_lam M ζ j + n74_a_lam M ζ (j + 1) = ζ ^ (1 + j) * n74_a_lam M ζ (j + 2) := by
  obtain ⟨-, -, hlam, -⟩ := n74_a_T161 hζ hM
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hqc : ContinuousAt (fun t : ℝ ↦ (ζ * cexp (-(t : ℂ))) ^ (1 + j)) 0 :=
    ((by fun_prop : Continuous fun t : ℝ ↦ ζ * cexp (-(t : ℂ))).continuousAt).zpow₀ _
      (Or.inl (by simp [hζ0]))
  have hq : Tendsto (fun t : ℝ ↦ (ζ * cexp (-(t : ℂ))) ^ (1 + j)) (𝓝[>] 0) (𝓝 (ζ ^ (1 + j))) := by
    have := hqc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  have h1 := (hlam j).add (hlam (j + 1))
  have h2 := ((n74_a_inv_E_tendsto hζ hM).const_mul 2).add (hq.mul (hlam (j + 2)))
  rw [mul_zero, zero_add] at h2
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT one_pos] with t ht ht'
  have := n74_a_lemmaP156 hζ hM ht ht'.2.le j
  rw [← add_div, this]
  ring

/-- **v178 Lemma P172 (a).** At `q = ζe^{−t}`, `ζ` a primitive root of unity of even order
`N = 2M`, with `Φ⁻(ε) = Σ_n (−1)^n q^{n²+εn/2}/(−q)_n` and `E` of Theorem 161:
`Φ⁻(ε)/E → λ⁻_ε(ζ) = φ^{1/2}·λ_{ε+N}(ζ)` for every even `ε`, and
`|Φ⁻(ε)| ≤ (C/t²)·e^{π²/(15N²t)}`; for `ε ≥ 0` the limit is
`Λ⁻_ε = Σ_{c<N} (−1)^c ζ^{c²+εc/2}x_N^{2c+ε/2}/(−ζx_N; ζ)_c = φ^{1/2}Λ_{ε+N}`.

Scope: `ε = 2k`, `Φ⁻(2k) = n75_j_PhiS ζ t (−1) k`, `λ_{2k} = n74_a_lam M ζ k` and
`Λ_{2k} = n74_a_Lam M ζ k` as in Theorem 161; the limits are `t → 0+`; the bound is for
`0 < t ≤ t₀`, with `C` depending on `k`.
[formalises: v178 Lemma P172 (a)] -/
theorem n75_j_P172a (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    (∀ k : ℤ, Tendsto (fun t ↦ n75_j_PhiS ζ t (-1) k / n74_a_E M ζ t) (𝓝[>] 0)
      (𝓝 ((Real.sqrt Real.goldenRatio : ℂ) * n74_a_lam M ζ (k + M)))) ∧
    (∀ k : ℕ, Tendsto (fun t ↦ n75_j_PhiS ζ t (-1) k / n74_a_E M ζ t) (𝓝[>] 0)
      (𝓝 (n75_j_LamS M ζ (-1) k))) ∧
    (∀ k : ℕ, n75_j_LamS M ζ (-1) k = (Real.sqrt Real.goldenRatio : ℂ) * n74_a_Lam M ζ (k + M)) ∧
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ k : ℤ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖n75_j_PhiS ζ t (-1) k‖ ≤ C / t ^ 2 * Real.exp (n74_a_H M / t) := by
  set sφ : ℂ := (Real.sqrt Real.goldenRatio : ℂ)
  -- `k ≥ 0`
  have hnat : ∀ k : ℕ, Tendsto (fun t ↦ n75_j_PhiS ζ t (-1) k / n74_a_E M ζ t) (𝓝[>] 0)
      (𝓝 (n75_j_LamS M ζ (-1) k)) := by
    intro k
    obtain ⟨c, hc, h⟩ := n75_j_coreS hζ hM (s := -1) (Or.inr rfl) k
    refine n74_a_tendsto_of_core fun η hη ↦ ?_
    obtain ⟨t₁, ht₁, h1⟩ := h η hη
    refine ⟨t₁, ht₁, fun t ht htt ↦ ⟨?_, (h1 t ht htt).2⟩⟩
    have := (h1 t ht htt).1
    intro h0
    rw [h0, norm_zero] at this
    have : 0 < c * t * Real.exp (n74_a_H M / t) := by positivity
    linarith
  have hLamS := n75_j_LamS_neg hζ hM
  refine ⟨?_, hnat, hLamS, ?_⟩
  · refine n75_j_down (fun k ↦ ?_) (fun k hk h1 h2 ↦ ?_)
    · have := hnat k
      rwa [hLamS, ← n74_a_lam_nat, Nat.cast_add] at this
    · have hζM := n75_j_zeta_M hζ hM
      have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
      have hqc : ContinuousAt (fun t : ℝ ↦ (ζ * cexp (-(t : ℂ))) ^ (1 + k)) 0 :=
        ((by fun_prop : Continuous fun t : ℝ ↦ ζ * cexp (-(t : ℂ))).continuousAt).zpow₀ _
          (Or.inl (by simp [hζ0]))
      have hq : Tendsto (fun t : ℝ ↦ (ζ * cexp (-(t : ℂ))) ^ (1 + k)) (𝓝[>] 0)
          (𝓝 (ζ ^ (1 + k))) := by
        have := hqc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        simpa using this
      have h3 := (((n74_a_inv_E_tendsto hζ hM).const_mul 2).sub (hq.mul h2)).sub h1
      have hrec := n75_j_lam_rec hζ hM (k + M)
      have hz : ζ ^ (1 + (k + M)) = -ζ ^ (1 + k) := by
        rw [← add_assoc, zpow_add₀ hζ0, zpow_natCast, hζM]; ring
      have hval : 2 * 0 - ζ ^ (1 + k) * (sφ * n74_a_lam M ζ (k + 2 + M)) -
          sφ * n74_a_lam M ζ (k + 1 + M) = sφ * n74_a_lam M ζ (k + M) := by
        rw [hz] at hrec
        rw [show k + 1 + (M : ℤ) = k + M + 1 by ring, show k + 2 + (M : ℤ) = k + M + 2 by ring]
        linear_combination (-sφ) * hrec
      rw [hval] at h3
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT one_pos] with t ht ht'
      have := n75_j_PhiS_rec hζ hM ht ht'.2.le k
      have e : n75_j_PhiS ζ t (-1) k = 2 - (ζ * cexp (-t)) ^ (1 + k) *
          n75_j_PhiS ζ t (-1) (k + 2) - n75_j_PhiS ζ t (-1) (k + 1) := by
        linear_combination this
      rw [e]
      ring
  · -- the bound
    obtain ⟨⟨c, C, t₀, hc, ht₀, hE⟩, -⟩ := n74_a_T161 hζ hM
    refine ⟨min t₀ 1, lt_min ht₀ one_pos, ?_⟩
    have hH : 0 ≤ n74_a_H M := by unfold n74_a_H; positivity
    refine n75_j_down (fun k ↦ ?_) (fun k hk h1 h2 ↦ ?_)
    · refine ⟨max C 0, le_max_right _ _, fun t ht htt ↦ ?_⟩
      obtain ⟨-, hk⟩ := hE t ht (htt.trans (min_le_left _ _))
      obtain ⟨hsm, hsum, -⟩ := hk k
      have hsm' : Summable (fun n : ℕ ↦ ‖(-1 : ℂ) ^ n * n74_a_T ζ t k n‖) :=
        hsm.congr fun n ↦ by rw [norm_mul, n75_j_norm_spow (Or.inr rfl), one_mul]
      calc ‖n75_j_PhiS ζ t (-1) k‖ ≤ ∑' n : ℕ, ‖(-1 : ℂ) ^ n * n74_a_T ζ t k n‖ :=
            norm_tsum_le_tsum_norm hsm'
        _ = ∑' n : ℕ, ‖n74_a_T ζ t k n‖ := by
            refine tsum_congr fun n ↦ ?_
            rw [norm_mul, n75_j_norm_spow (Or.inr rfl), one_mul]
        _ ≤ C / t ^ 2 * Real.exp (n74_a_H M / t) := hsum
        _ ≤ max C 0 / t ^ 2 * Real.exp (n74_a_H M / t) := by gcongr; exact le_max_left _ _
    · obtain ⟨C₁, hC₁, hb₁⟩ := h1
      obtain ⟨C₂, hC₂, hb₂⟩ := h2
      refine ⟨2 + Real.exp |1 + (k : ℝ)| * C₂ + C₁,
        add_nonneg (add_nonneg (by norm_num) (mul_nonneg (Real.exp_pos _).le hC₂)) hC₁,
        fun t ht htt ↦ ?_⟩
      have ht1 : t ≤ 1 := htt.trans (min_le_right _ _)
      have hrec := n75_j_PhiS_rec hζ hM ht ht1 k
      have e : n75_j_PhiS ζ t (-1) k = 2 - (ζ * cexp (-t)) ^ (1 + k) *
          n75_j_PhiS ζ t (-1) (k + 2) - n75_j_PhiS ζ t (-1) (k + 1) := by
        linear_combination hrec
      set X := Real.exp (n74_a_H M / t) / t ^ 2 with hX
      have hX1 : 1 ≤ X := by
        rw [hX, le_div_iff₀ (by positivity), one_mul]
        have : t ^ 2 ≤ 1 := by nlinarith
        have : 1 ≤ Real.exp (n74_a_H M / t) := Real.one_le_exp (by positivity)
        linarith
      have hqn : ‖(ζ * cexp (-t)) ^ (1 + k)‖ ≤ Real.exp |1 + (k : ℝ)| := by
        rw [n74_a_norm_zpow hζ hM]
        refine Real.exp_le_exp.2 ?_
        push_cast
        have := neg_abs_le (1 + (k : ℝ))
        have := abs_nonneg (1 + (k : ℝ))
        nlinarith
      have hb1 := hb₁ t ht htt
      have hb2 := hb₂ t ht htt
      have eX : ∀ C' : ℝ, C' / t ^ 2 * Real.exp (n74_a_H M / t) = C' * X := fun C' ↦ by
        rw [hX]; ring
      rw [eX] at hb1 hb2 ⊢
      rw [e]
      calc ‖2 - (ζ * cexp (-t)) ^ (1 + k) * n75_j_PhiS ζ t (-1) (k + 2) -
            n75_j_PhiS ζ t (-1) (k + 1)‖
          ≤ ‖(2 : ℂ)‖ + ‖(ζ * cexp (-t)) ^ (1 + k)‖ * ‖n75_j_PhiS ζ t (-1) (k + 2)‖ +
            ‖n75_j_PhiS ζ t (-1) (k + 1)‖ := by
            have h1 := norm_sub_le ((2 : ℂ) - (ζ * cexp (-t)) ^ (1 + k) *
              n75_j_PhiS ζ t (-1) (k + 2)) (n75_j_PhiS ζ t (-1) (k + 1))
            have h2 := norm_sub_le (2 : ℂ) ((ζ * cexp (-t)) ^ (1 + k) *
              n75_j_PhiS ζ t (-1) (k + 2))
            rw [norm_mul] at h2
            linarith
        _ ≤ 2 * X + Real.exp |1 + (k : ℝ)| * (C₂ * X) + C₁ * X := by
            have : ‖(2 : ℂ)‖ = 2 := by norm_num
            rw [this]
            gcongr
            · linarith
        _ = (2 + Real.exp |1 + (k : ℝ)| * C₂ + C₁) * X := by ring

end MockTheta.N75
