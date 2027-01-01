module

public import MockTheta.N74BT166b
import Mathlib.Tactic

/-!
# v172 Theorem 166, part 3: the window estimate

For every `η > 0` and small `t`: `|𝔉_C − Ω·E_C| ≤ η|E_C|` and `|E_C| ≥ c₀·e^{π²/(60N²t)}`.
-/

@[expose] public section

open Finset Complex Real Filter Topology Set

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.V189 MockTheta.K159 QSeries.Analytic

variable {N : ℕ} {ζ : ℂ}

lemma n74_b_abs_scale {a v M : ℝ} (hM : 0 < M) (b : ℝ) :
    a * |M * b - v| = a * M * |b - v / M| := by
  rw [show M * b - v = M * (b - v / M) by field_simp, abs_mul, abs_of_pos hM]; ring

lemma n74_b_geo_sum {a M : ℝ} (ha : 0 < a) (hM : 0 < M) (v : ℝ) :
    Summable (fun b : ℕ ↦ Real.exp (-(a * |M * b - v|))) ∧
    ∑' b : ℕ, Real.exp (-(a * |M * b - v|)) ≤ 2 * Real.exp (a * M) * (1 + 1 / (a * M)) := by
  simp_rw [n74_b_abs_scale hM]
  exact n74_b_two_sided (mul_pos ha hM) (v / M)

lemma n74_b_exp_lip {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → Real.exp (-a) - Real.exp (-b) ≤ b - a := by
    intro a b ha hab
    have h2 := Real.add_one_le_exp (-(b - a))
    have h3 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
      rw [← Real.exp_add]; ring_nf
    have h4 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h5 : 0 ≤ 1 - Real.exp (-(b - a)) := by
      have := Real.exp_le_one_iff.2 (show -(b - a) ≤ 0 by linarith); linarith
    rw [h3]
    calc Real.exp (-a) - Real.exp (-a) * Real.exp (-(b - a))
        = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by ring
      _ ≤ 1 * (1 - Real.exp (-(b - a))) := mul_le_mul_of_nonneg_right h4 h5
      _ ≤ b - a := by linarith
  rcases le_total a b with h | h
  · have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.2 (by linarith)
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    linarith [key a b ha h]
  · have h1 : Real.exp (-a) ≤ Real.exp (-b) := Real.exp_le_exp.2 (by linarith)
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    linarith [key b a hb h]

/-- The phase drift over `j` blocks. -/
lemma n74_b_drift (hodd : Odd N) (hζ : IsPrimitiveRoot ζ N) {d : ℕ} (hd : Odd d) {t : ℝ}
    (ht : 0 < t) (b j : ℕ) :
    ‖n74_b_unit (n74_b_bm ζ d t (N * (b + j))) - n74_b_unit (n74_b_bm ζ d t (N * b))‖ ≤
      j * (2 ^ (N + 1) * (N : ℝ) ^ 2 * t) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := n74_b_phase_step hodd hζ hd ht (b + j)
    rw [show b + (j + 1) = b + j + 1 by ring]
    calc _ ≤ ‖n74_b_unit (n74_b_bm ζ d t (N * (b + j + 1))) -
            n74_b_unit (n74_b_bm ζ d t (N * (b + j)))‖ +
          ‖n74_b_unit (n74_b_bm ζ d t (N * (b + j))) - n74_b_unit (n74_b_bm ζ d t (N * b))‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by push_cast; linarith

lemma n74_b_drift2 (hodd : Odd N) (hζ : IsPrimitiveRoot ζ N) {d : ℕ} (hd : Odd d) {t : ℝ}
    (ht : 0 < t) (b b' : ℕ) :
    ‖n74_b_unit (n74_b_bm ζ d t (N * b)) - n74_b_unit (n74_b_bm ζ d t (N * b'))‖ ≤
      |(b : ℝ) - b'| * (2 ^ (N + 1) * (N : ℝ) ^ 2 * t) := by
  rcases le_total b' b with h | h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    have := n74_b_drift hodd hζ hd ht b' j
    rwa [show ((b' + j : ℕ) : ℝ) - b' = j by push_cast; ring,
      abs_of_nonneg (Nat.cast_nonneg _)]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    have := n74_b_drift hodd hζ hd ht b j
    rw [norm_sub_rev]
    rwa [show (b : ℝ) - ((b + j : ℕ) : ℝ) = -j by push_cast; ring, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg _)]

lemma n74_b_central_aux {C K u m t D Nr kv X : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hD : 0 ≤ D)
    (hs1 : m * t ≤ u) (hs2 : u - Nr * t < m * t) (hNr : 0 ≤ Nr) (hk : K - (m * t - u) ^ 2 ≤ kv)
    (h : Real.exp (-C) * Real.exp (kv / t - D * m * t / 2) ≤ X) :
    Real.exp (-C - Nr ^ 2 - D * u / 2) * Real.exp (K / t) ≤ X := by
  refine le_trans ?_ h
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h1 : (m * t - u) ^ 2 ≤ (Nr * t) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have h2 : (K - (Nr * t) ^ 2) / t ≤ kv / t := div_le_div_of_nonneg_right (by linarith) ht.le
  have h3 : (K - (Nr * t) ^ 2) / t = K / t - Nr ^ 2 * t := by field_simp
  have h4 : Nr ^ 2 * t ≤ Nr ^ 2 := by nlinarith [sq_nonneg Nr]
  have h5 : D * m * t / 2 ≤ D * u / 2 := by
    have : D * (m * t) ≤ D * u := mul_le_mul_of_nonneg_left hs1 hD
    linarith [show D * m * t = D * (m * t) by ring]
  linarith

set_option maxHeartbeats 1000000 in
/-- The window estimate. -/
theorem n74_b_T166_core (hodd : Odd N) (hζ : IsPrimitiveRoot ζ N) {d : ℕ} (hd : Odd d) (k : ℕ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ η : ℝ, 0 < η → ∃ τ : ℝ, 0 < τ ∧ ∀ t : ℝ, 0 < t → t < τ →
      ‖n74_b_FC ζ t d k - n74_b_Om N ζ d k * n74_b_EC N ζ d t‖ ≤ η * ‖n74_b_EC N ζ d t‖ ∧
      c₀ * Real.exp (π ^ 2 / (60 * (N : ℝ) ^ 2) / t) ≤ ‖n74_b_EC N ζ d t‖ := by
  have hN := hodd.pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set K := π ^ 2 / (60 * (N : ℝ) ^ 2) with hK
  set u₁ := n74_b_u1 N with hu₁def
  have hu₁ : 0 < u₁ := div_pos (Real.log_pos one_lt_goldenRatio) hNr
  obtain ⟨C, hC0, hbm⟩ := n74_b_bm_gauss hodd hζ hd
  obtain ⟨CG, hCG, hGb⟩ := n74_b_G_bound hodd hζ d k
  obtain ⟨hGc, hGx⟩ := n74_b_G_cont hodd hζ d k
  set Ω := n74_b_Om N ζ d k
  set c₀ := Real.exp (-C - (N : ℝ) ^ 2 - d * u₁ / 2)
  have hc₀ : 0 < c₀ := Real.exp_pos _
  refine ⟨c₀ / 4, by positivity, fun η hη ↦ ?_⟩
  obtain ⟨ρ, hρ, hρG⟩ := Metric.continuousWithinAt_iff.1 hGc (η / 8) (by positivity)
  set δ := min (ρ / 2) (1 / (2 ^ (N + 3) * (N : ℝ)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδρ : δ ≤ ρ / 2 := min_le_left _ _
  have hδN : δ * (2 ^ (N + 3) * (N : ℝ)) ≤ 1 := by
    have := min_le_right (ρ / 2) (1 / (2 ^ (N + 3) * (N : ℝ)))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  set Mδ := 2 * (2 * Real.exp (δ * N) * (1 + 1 / (δ * N)))
  have hMδ : 0 < Mδ := by positivity
  set M := CG + ‖Ω‖
  have hM : 0 < M := by positivity
  set θ := min (1 / 4) (η / (8 * (M + 1)))
  have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ4 : θ ≤ 1 / 4 := min_le_left _ _
  have hθM : M * θ ≤ η / 8 := by
    have := min_le_right (1 / 4 : ℝ) (η / (8 * (M + 1)))
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  set τ := min (min 1 (δ / N)) (min (ρ / 2) (θ * c₀ * δ ^ 2 / (2 * (Real.exp C * Mδ))))
  have hτ : 0 < τ := lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity)
    (by positivity))
  refine ⟨τ, hτ, fun t ht htτ ↦ ?_⟩
  have ht1 : t ≤ 1 := (htτ.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
  have htδ : N * t ≤ δ := by
    have := htτ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ hNr] at this; linarith
  have htρ : t < ρ / 2 := htτ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htT : t < θ * c₀ * δ ^ 2 / (2 * (Real.exp C * Mδ)) :=
    htτ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  -- the blocks
  set β : ℕ → ℂ := fun b ↦ n74_b_bm ζ d t (N * b)
  set yb : ℕ → ℝ := fun b ↦ Real.exp (-(N * b * t))
  set Gb : ℕ → ℂ := fun b ↦ n74_b_G N ζ d k (yb b) t
  set A := Real.exp C * Real.exp (K / t)
  have hA : 0 < A := by positivity
  have hβle : ∀ b : ℕ, ‖β b‖ ≤ A * Real.exp (-((N * b * t - u₁) ^ 2 / (2 * t))) := by
    intro b
    have := (hbm t ht (N * b)).2
    push_cast at this
    calc ‖β b‖ ≤ _ := this
      _ = _ := rfl
  have hβgeo : ∀ b : ℕ, ‖β b‖ ≤ A * Real.exp (1 / 2) * Real.exp (-(t * |N * b - u₁ / t|)) := by
    intro b
    refine (hβle b).trans ?_
    rw [mul_assoc A]
    exact mul_le_mul_of_nonneg_left (n74_b_gauss_all (x := N * b) ht ht1) hA.le
  obtain ⟨hgs, -⟩ := n74_b_geo_sum (M := (N : ℝ)) ht hNr (u₁ / t)
  have hβs : Summable (fun b ↦ ‖β b‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hβgeo (hgs.mul_left _)
  have hyb : ∀ b, 0 ≤ yb b ∧ yb b ≤ 1 := by
    intro b
    have : (0 : ℝ) ≤ N * b * t := by positivity
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
  have hGle : ∀ b, ‖Gb b‖ ≤ CG := fun b ↦ hGb _ _ (hyb b).1 (hyb b).2 ht.le
  have hβGs : Summable (fun b ↦ β b * Gb b) := by
    refine Summable.of_norm_bounded (hβs.mul_right CG) fun b ↦ ?_
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hGle b) (norm_nonneg _)
  have hFC := (n74_b_FC_blocks hodd hζ hd k ht ht1).2.2
  have hdiff : n74_b_FC ζ t d k - Ω * n74_b_EC N ζ d t = ∑' b, β b * (Gb b - Ω) := by
    rw [hFC, n74_b_EC, ← tsum_mul_left, ← (hβGs).tsum_sub (hβs.of_norm.mul_left Ω)]
    exact tsum_congr fun b ↦ by simp only [β, Gb, yb]; ring
  -- the window
  set B := ⌈(u₁ + δ) / (N * t)⌉₊ + 1
  set W := (range B).filter (fun b : ℕ ↦ |N * b * t - u₁| ≤ δ)
  have hin : ∀ b ∈ W, |N * b * t - u₁| ≤ δ := fun b hb ↦ (mem_filter.1 hb).2
  have hout : ∀ b ∉ W, δ < |N * b * t - u₁| := by
    intro b hb
    by_contra hc
    push_neg at hc
    refine hb (mem_filter.2 ⟨mem_range.2 ?_, hc⟩)
    have h1 : N * b * t - u₁ ≤ δ := (le_abs_self _).trans hc
    have h2 : (b : ℝ) ≤ (u₁ + δ) / (N * t) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h3 := Nat.le_ceil ((u₁ + δ) / (N * t))
    have : (b : ℝ) < B := by simp only [B]; push_cast; linarith
    exact_mod_cast this
  -- inside the window
  have hGin : ∀ b ∈ W, ‖Gb b - Ω‖ < η / 8 := by
    intro b hb
    have hmem : (yb b, t) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
      ⟨⟨(hyb b).1, (hyb b).2⟩, ⟨ht.le, ht1⟩⟩
    have hdist : dist (yb b, t) (n74_b_x N, (0 : ℝ)) < ρ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos ht]
      refine ⟨?_, by linarith⟩
      have := n74_b_exp_lip (a := N * b * t) (b := u₁) (by positivity) hu₁.le
      simp only [yb, n74_b_x]
      linarith [hin b hb]
    have := hρG hmem hdist
    rwa [hGx, dist_eq_norm] at this
  -- the tail
  set e1 : ℕ → ℝ := fun b ↦ Real.exp (-(δ * |N * b - (u₁ + δ) / t|))
  set e2 : ℕ → ℝ := fun b ↦ Real.exp (-(δ * |N * b - (u₁ - δ) / t|))
  obtain ⟨he1s, he1le⟩ := n74_b_geo_sum (M := (N : ℝ)) hδ hNr ((u₁ + δ) / t)
  obtain ⟨he2s, he2le⟩ := n74_b_geo_sum (M := (N : ℝ)) hδ hNr ((u₁ - δ) / t)
  set Q := A * Real.exp (-(δ ^ 2 / (2 * t)))
  have hQ : 0 < Q := by positivity
  set tf : ℕ → ℝ := fun b ↦ Q * (e1 b + e2 b)
  have htfs : Summable tf := (he1s.add he2s).mul_left Q
  have htf0 : ∀ b, 0 ≤ tf b := fun b ↦ by positivity
  have htfsum : ∑' b, tf b ≤ Q * Mδ := by
    rw [tsum_mul_left, he1s.tsum_add he2s]
    refine mul_le_mul_of_nonneg_left ?_ hQ.le
    simp only [Mδ]; linarith
  have hβout : ∀ b ∉ W, ‖β b‖ ≤ tf b := by
    intro b hb
    refine (hβle b).trans ?_
    simp only [tf, Q]
    rw [mul_assoc A]
    exact mul_le_mul_of_nonneg_left (n74_b_gauss_tail (x := N * b) ht hδ (hout b hb)) hA.le
  have hT : Q * Mδ ≤ θ * c₀ * Real.exp (K / t) := by
    have h1 : Real.exp (-(δ ^ 2 / (2 * t))) ≤ 2 * t / δ ^ 2 := by
      have h := Real.add_one_le_exp (δ ^ 2 / (2 * t))
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
      linarith
    have h2 : Real.exp C * Mδ * (2 * t / δ ^ 2) ≤ θ * c₀ := by
      rw [lt_div_iff₀ (by positivity)] at htT
      rw [show Real.exp C * Mδ * (2 * t / δ ^ 2) = t * (2 * (Real.exp C * Mδ)) / δ ^ 2 by ring,
        div_le_iff₀ (by positivity)]
      linarith
    calc Q * Mδ = Real.exp C * Mδ * Real.exp (-(δ ^ 2 / (2 * t))) * Real.exp (K / t) := by
          simp only [Q, A]; ring
      _ ≤ Real.exp C * Mδ * (2 * t / δ ^ 2) * Real.exp (K / t) := by gcongr
      _ ≤ θ * c₀ * Real.exp (K / t) := by gcongr
  -- the central block
  set bs := ⌊u₁ / (N * t)⌋₊
  have hbs1 : (N : ℝ) * bs * t ≤ u₁ := by
    have := Nat.floor_le (div_nonneg hu₁.le (by positivity : (0 : ℝ) ≤ N * t))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hbs2 : u₁ - N * t < (N : ℝ) * bs * t := by
    have := Nat.lt_floor_add_one (u₁ / (N * t))
    rw [div_lt_iff₀ (by positivity)] at this; linarith
  have hbsW : bs ∈ W := by
    by_contra hc
    have := hout bs hc
    rw [abs_of_nonpos (by linarith)] at this
    linarith
  have hβbs : c₀ * Real.exp (K / t) ≤ ‖β bs‖ := by
    have hbs1' : ((N * bs : ℕ) : ℝ) * t ≤ u₁ := by push_cast; exact hbs1
    have hbs2' : u₁ - N * t < ((N * bs : ℕ) : ℝ) * t := by push_cast; exact hbs2
    exact n74_b_central_aux (K := π ^ 2 / (60 * (N : ℝ) ^ 2)) ht ht1 (Nat.cast_nonneg d) hbs1'
      hbs2' hNr.le (n74_b_kN_ge hN _) (hbm t ht (N * bs)).1
  -- alignment in the window
  set v := n74_b_unit (β bs)
  have hβ0 : ∀ b, β b ≠ 0 := fun b ↦
    mul_ne_zero (pow_ne_zero _ (mul_ne_zero (hζ.ne_zero hN.ne') (Complex.exp_ne_zero _)))
      (n74_b_poch_ne hodd hζ t _)
  have hv : ‖v‖ = 1 := n74_b_norm_unit (hβ0 bs)
  have halign : (∑ b ∈ W, ‖β b‖) / 2 ≤ ‖∑ b ∈ W, β b‖ := by
    refine n74_b_a_aligned_sum W β hv fun b hb _ ↦ ?_
    have h := n74_b_drift2 hodd hζ hd ht b bs
    have hbb : |(b : ℝ) - bs| * (N * t) ≤ 2 * δ := by
      have e : |(b : ℝ) - bs| * (N * t) = |N * b * t - N * bs * t| := by
        rw [show (N : ℝ) * b * t - N * bs * t = (b - bs) * (N * t) by ring, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < N * t)]
      rw [e]
      have h1 := hin b hb
      have h2 := hin bs hbsW
      calc |(N : ℝ) * b * t - N * bs * t| ≤ |N * b * t - u₁| + |N * bs * t - u₁| := by
            rw [abs_sub_comm (N * bs * t : ℝ) u₁]; exact abs_sub_le _ _ _
        _ ≤ 2 * δ := by linarith
    have e2 : |(b : ℝ) - bs| * (2 ^ (N + 1) * (N : ℝ) ^ 2 * t) =
        |(b : ℝ) - bs| * (N * t) * (2 ^ (N + 1) * N) := by ring
    have h3 : |(b : ℝ) - bs| * (N * t) * (2 ^ (N + 1) * N) ≤ 2 * δ * (2 ^ (N + 1) * N) :=
      mul_le_mul_of_nonneg_right hbb (by positivity)
    have h4 : 2 * δ * (2 ^ (N + 1) * (N : ℝ)) ≤ 1 / 2 := by
      have : (2 : ℝ) ^ (N + 3) = 2 ^ (N + 1) * 4 := by ring
      rw [this] at hδN; nlinarith
    have : ‖n74_b_unit (β b) - v‖ ≤ 1 / 2 := by
      simp only [v, β]; linarith
    simpa [n74_b_unit] using this
  set S := ∑ b ∈ W, ‖β b‖
  have hS : c₀ * Real.exp (K / t) ≤ S :=
    hβbs.trans (single_le_sum (f := fun b ↦ ‖β b‖) (fun _ _ ↦ norm_nonneg _) hbsW)
  -- `E_C` from below
  set βo : ℕ → ℂ := fun b ↦ if b ∈ W then 0 else β b
  set βi : ℕ → ℂ := fun b ↦ if b ∈ W then β b else 0
  have hβo_le : ∀ b, ‖βo b‖ ≤ tf b := by
    intro b; simp only [βo]; split_ifs with h
    · rw [norm_zero]; exact htf0 b
    · exact hβout b h
  have hβos : Summable βo := Summable.of_norm_bounded htfs hβo_le
  have hβis : Summable βi := summable_of_ne_finset_zero (s := W) fun b hb ↦ if_neg hb
  have hβi : ∑' b, βi b = ∑ b ∈ W, β b := by
    rw [tsum_eq_sum (s := W) fun b hb ↦ if_neg hb]
    exact sum_congr rfl fun b hb ↦ if_pos hb
  have hEC : n74_b_EC N ζ d t = ∑ b ∈ W, β b + ∑' b, βo b := by
    rw [← hβi, ← hβis.tsum_add hβos, n74_b_EC]
    exact tsum_congr fun b ↦ by simp only [βi, βo, β]; split_ifs <;> simp
  have hβo_sum : ‖∑' b, βo b‖ ≤ Q * Mδ :=
    (tsum_of_norm_bounded htfs.hasSum hβo_le).trans htfsum
  have hECge : S / 2 - Q * Mδ ≤ ‖n74_b_EC N ζ d t‖ := by
    rw [hEC]
    have := norm_sub_le (∑ b ∈ W, β b + ∑' b, βo b) (∑' b, βo b)
    rw [add_sub_cancel_right] at this
    linarith
  have hTS : Q * Mδ ≤ θ * S :=
    hT.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hS hθ.le)
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hEC4 : S / 4 ≤ ‖n74_b_EC N ζ d t‖ := by
    have := mul_le_mul_of_nonneg_right hθ4 hS0
    linarith
  -- the difference
  set g : ℕ → ℝ := fun b ↦ (if b ∈ W then η / 8 * ‖β b‖ else 0) + M * tf b
  have hgs : Summable g :=
    (summable_of_ne_finset_zero (s := W) fun b hb ↦ if_neg hb).add (htfs.mul_left M)
  have hgle : ∀ b, ‖β b * (Gb b - Ω)‖ ≤ g b := by
    intro b
    rw [norm_mul]
    simp only [g]
    split_ifs with h
    · have := mul_le_mul_of_nonneg_left (hGin b h).le (norm_nonneg (β b))
      nlinarith [htf0 b]
    · have h1 : ‖Gb b - Ω‖ ≤ M := (norm_sub_le _ _).trans (by linarith [hGle b])
      have := mul_le_mul (hβout b h) h1 (norm_nonneg _) (htf0 b)
      linarith
  have hgsum : ∑' b, g b ≤ η / 8 * S + M * (Q * Mδ) := by
    rw [(summable_of_ne_finset_zero (s := W) fun b hb ↦ if_neg hb).tsum_add (htfs.mul_left M),
      tsum_mul_left, tsum_eq_sum (s := W) fun b hb ↦ if_neg hb]
    rw [sum_congr rfl fun b hb ↦ if_pos hb, ← mul_sum]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left htfsum hM.le)
  have hD : ‖n74_b_FC ζ t d k - Ω * n74_b_EC N ζ d t‖ ≤ η / 8 * S + M * (Q * Mδ) := by
    rw [hdiff]; exact (tsum_of_norm_bounded hgs.hasSum hgle).trans hgsum
  refine ⟨hD.trans ?_, ?_⟩
  · have h1 : M * (Q * Mδ) ≤ η / 8 * S := by
      calc M * (Q * Mδ) ≤ M * (θ * S) := mul_le_mul_of_nonneg_left hTS hM.le
        _ = M * θ * S := by ring
        _ ≤ η / 8 * S := mul_le_mul_of_nonneg_right hθM (hS.trans' (by positivity))
    nlinarith
  · have := hS; nlinarith

end MockTheta.N74
