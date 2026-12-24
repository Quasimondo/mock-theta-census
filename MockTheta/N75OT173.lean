module

public import MockTheta.N75OR1
public import MockTheta.N74BC38b
import Mathlib.Tactic

/-!
# v175 Theorem 173: the constants of the class of d1151 at the roots of even order

`Ξ_{2k,2l}(ζ) = Σ_{c₁,c₂<N} ζ^{c₁²−c₁c₂+c₂²+kc₁+lc₂}·v_{c₁}v_{c₂}`, `v_c = x^c/(−ζx; ζ)_c`,
`x = 2^{−1/N}`, is `n75_o_Xi M ζ k l` (`N = 2M`); it is the constant `Ξ_f` of Theorem 170 of v174
for the class (`n75_o_Xif_eq`), so `𝔉(2k, 2l)/E₂ → x^{k+l}Ξ_{2k,2l}(ζ)` for all integers `k, l`.

The proof of (ii) is the text's: Theorem 172 (b) gives `𝔉(2i, 2j′) = (−1)^s T_s(−i; 1/q)𝔉(0, 0) + σ`
with `σ = A + B f₀ + C f₁`, `A, B, C` Laurent polynomials in `q`. To have the same polynomials for
all `t`, Theorem 172 (b) is applied (`n75_o_Rel.b`) in the ring of functions of
`t ∈ (0, 1]` (`n75_o_ι → ℂ`), where Laurent polynomials in `q` have limits as `t → 0`
(`n75_o_Lq_tendsto`); `σ/E₂ → 0` by Theorem 161 (i) of v168 and the lower bound of `|E₂|`.
-/

@[expose] public section

open Finset Complex Filter Topology

noncomputable section

namespace MockTheta.N75

open MockTheta.N74 MockTheta.RK MockTheta.K159

/-! ### Generic limits -/

lemma n75_o_exp_div_tendsto {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Tendsto (fun t : ℝ ↦ Real.exp (-a / t) / t ^ n) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ (a * x) ^ n * Real.exp (-(a * x))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp (tendsto_id.const_mul_atTop ha)
  have h2 : Tendsto (fun x : ℝ ↦ (a ^ n)⁻¹ * ((a * x) ^ n * Real.exp (-(a * x)))) atTop
      (𝓝 0) := by simpa using h1.const_mul (a ^ n)⁻¹
  have h3 := h2.comp tendsto_inv_nhdsGT_zero
  refine h3.congr' (Eventually.of_forall fun t ↦ ?_)
  have ha' : a ^ n ≠ 0 := pow_ne_zero _ ha.ne'
  simp only [Function.comp]
  rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ha', one_mul, inv_pow, neg_div,
    div_eq_mul_inv a t, div_eq_mul_inv, mul_comm]

/-! ### The ring of functions of `t ∈ (0, 1]` -/

/-- The parameter set `(0, 1]`. -/
abbrev n75_o_ι : Type := ↥(Set.Ioc (0 : ℝ) 1)

/-- `t → 0⁺` on `(0, 1]`. -/
def n75_o_filt : Filter n75_o_ι := Filter.comap Subtype.val (𝓝[>] (0 : ℝ))

lemma n75_o_range_mem : Set.range (Subtype.val : n75_o_ι → ℝ) ∈ 𝓝[>] (0 : ℝ) := by
  rw [Subtype.range_coe]; exact Ioc_mem_nhdsGT one_pos

lemma n75_o_tendsto_iff {f : ℝ → ℂ} {l : Filter ℂ} :
    Tendsto (fun t : n75_o_ι ↦ f t.1) n75_o_filt l ↔ Tendsto f (𝓝[>] 0) l :=
  tendsto_comap'_iff (m := f) n75_o_range_mem

instance n75_o_filt_neBot : n75_o_filt.NeBot := by
  have h : Filter.map Subtype.val n75_o_filt = 𝓝[>] (0 : ℝ) := map_comap_of_mem n75_o_range_mem
  have : (Filter.map Subtype.val n75_o_filt).NeBot := by rw [h]; infer_instance
  exact this.of_map

variable {M : ℕ} {ζ : ℂ}

/-- `q = ζe^{−t}` as a unit of the ring of functions of `t`. -/
def n75_o_uF (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) : (n75_o_ι → ℂ)ˣ where
  val := fun t ↦ ζ * cexp (-(t.1 : ℂ))
  inv := fun t ↦ (ζ * cexp (-(t.1 : ℂ)))⁻¹
  val_inv := funext fun t ↦ mul_inv_cancel₀ (n75_o_q_ne hζ hM t.1)
  inv_val := funext fun t ↦ inv_mul_cancel₀ (n75_o_q_ne hζ hM t.1)

lemma n75_o_QF (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (z : ℤ) (t : n75_o_ι) :
    n75_o_Q (n75_o_uF hζ hM) z t = (ζ * cexp (-(t.1 : ℂ))) ^ z := by
  have h := congrArg Units.val (map_zpow (Units.map (Pi.evalMonoidHom (fun _ : n75_o_ι ↦ ℂ) t))
    (n75_o_uF hζ hM) z)
  rw [Units.val_zpow_eq_zpow_val, Units.coe_map, Units.coe_map] at h
  exact h

/-- `𝔉(2i, 2j)`, `Φ(2k)` and `T_s(k; 1/q)` as functions of `t ∈ (0, 1]`. -/
def n75_o_GF (ζ : ℂ) (i j : ℤ) : n75_o_ι → ℂ := fun t ↦ n75_o_F ζ t.1 i j

/-- `Φ(2k)` as a function of `t`. -/
def n75_o_PF (ζ : ℂ) (k : ℤ) : n75_o_ι → ℂ := fun t ↦ n74_a_Phi ζ t.1 k

/-- `T_s(k; 1/q)` as a function of `t`. -/
def n75_o_τF (ζ : ℂ) (s : ℕ) (k : ℤ) : n75_o_ι → ℂ := fun t ↦ n75_o_tau ζ t.1 s k

lemma n75_o_relF (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    n75_o_Rel (n75_o_uF hζ hM) (n75_o_GF ζ) (n75_o_PF ζ) (n75_o_τF ζ) := by
  have H := fun t : n75_o_ι ↦ n75_o_rel_at hζ hM t.2.1 t.2.2
  refine ⟨fun i j ↦ funext fun t ↦ ?_, fun i j ↦ funext fun t ↦ ?_, fun k ↦ funext fun t ↦ ?_,
    funext fun t ↦ ?_, funext fun t ↦ ?_, fun k ↦ funext fun t ↦ ?_, fun s k ↦ funext fun t ↦ ?_⟩
  · have h := (H t).R1 i j; rw [n75_o_Q_u] at h
    simpa [n75_o_GF, n75_o_PF, n75_o_QF] using h
  · exact (H t).symm i j
  · have h := (H t).RP k; rw [n75_o_Q_u] at h
    simpa [n75_o_PF, n75_o_QF] using h
  · exact (H t).τ00
  · exact (H t).τ01
  · have h := (H t).τ0 k; rw [n75_o_Q_u] at h
    simpa [n75_o_τF, n75_o_QF] using h
  · have h := (H t).τs s k; rw [n75_o_Q_u] at h
    simpa [n75_o_τF, n75_o_QF] using h

lemma n75_o_q_tendsto (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    Tendsto (fun t : ℝ ↦ ζ * cexp (-(t : ℂ))) (𝓝[>] 0) (𝓝 ζ) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds ?_
  have : Continuous (fun t : ℝ ↦ ζ * cexp (-(t : ℂ))) := by fun_prop
  simpa using this.tendsto 0

/-- Laurent polynomials in `q` have limits as `t → 0⁺`. -/
lemma n75_o_Lq_tendsto (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {x : n75_o_ι → ℂ}
    (hx : x ∈ n75_o_Lq (n75_o_uF hζ hM)) : ∃ L, Tendsto x n75_o_filt (𝓝 L) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  induction hx using Subring.closure_induction with
  | mem y hy =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact ⟨ζ, n75_o_tendsto_iff.2 (n75_o_q_tendsto hζ hM)⟩
    · exact ⟨ζ⁻¹, n75_o_tendsto_iff.2 ((n75_o_q_tendsto hζ hM).inv₀ hζ0)⟩
  | zero => exact ⟨0, tendsto_const_nhds⟩
  | one => exact ⟨1, tendsto_const_nhds⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy; exact ⟨a + b, ha.add hb⟩
  | neg x _ hx => obtain ⟨a, ha⟩ := hx; exact ⟨-a, ha.neg⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy; exact ⟨a * b, ha.mul hb⟩

/-- `E₂` of the class at `q = ζe^{−t}`. -/
abbrev n75_o_E2 (M : ℕ) (ζ : ℂ) (t : ℝ) : ℂ := n74_b_E2 M ζ t 2 (-1) 2

/-- `1/E₂ → 0` and `Φ(2k)/E₂ → 0` (`k ≥ 0`): Theorem 161 (i) of v168 against the lower bound
`c·t²·e^{π²/(6N²t)} ≤ |E₂|` of Theorem 165 of v171. -/
lemma n75_o_small (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    Tendsto (fun t ↦ (n75_o_E2 M ζ t)⁻¹) (𝓝[>] 0) (𝓝 0) ∧
    ∀ n k : ℕ, Tendsto (fun t ↦ n74_a_Phi ζ t k / (t ^ n * n75_o_E2 M ζ t)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨c₀, hc₀, hlow⟩ := (n74_b_theorem165 hζ hM 0 0).1
  obtain ⟨⟨c, C, t₀, -, ht₀, hb⟩, -⟩ := n74_a_T161 hζ hM
  set N : ℝ := ((2 * M : ℕ) : ℝ) with hN
  have hNp : 0 < N := by rw [hN]; exact_mod_cast (by omega : 0 < 2 * M)
  set B : ℝ := Real.pi ^ 2 / (6 * N ^ 2) with hB
  have hBp : 0 < B := by positivity
  set a : ℝ := B - n74_a_H M with ha
  have hap : 0 < a := by
    have : n74_a_H M < B := by
      rw [n74_a_H, hB, ← hN]
      apply div_lt_div_of_pos_left (by positivity) (by positivity)
      nlinarith
    linarith
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ t₀ := by
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ t₀ :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.eventually (eventually_le_nhds ht₀)
    exact h1.and h2
  have hexpB : ∀ t : ℝ, Real.exp (Real.pi ^ 2 / (6 * N ^ 2 * t)) = Real.exp (B / t) := by
    intro t; congr 1; rw [hB]; ring
  refine ⟨?_, fun n k ↦ ?_⟩
  · refine squeeze_zero_norm' ?_ ((n75_o_exp_div_tendsto hBp 2).const_mul c₀⁻¹ |>.trans
      (by rw [mul_zero]))
    filter_upwards [hlow, hpos] with t hl ht
    rw [hexpB] at hl
    have hE : 0 < ‖n75_o_E2 M ζ t‖ := lt_of_lt_of_le (by have := ht.1; positivity) hl
    rw [norm_inv, neg_div, Real.exp_neg]
    rw [show c₀⁻¹ * ((Real.exp (B / t))⁻¹ / t ^ 2) = (c₀ * t ^ 2 * Real.exp (B / t))⁻¹ by
      field_simp]
    exact inv_anti₀ (by have := ht.1; positivity) hl
  · refine squeeze_zero_norm' ?_ ((n75_o_exp_div_tendsto hap (4 + n)).const_mul (C / c₀) |>.trans
      (by rw [mul_zero]))
    filter_upwards [hlow, hpos] with t hl ht
    rw [hexpB] at hl
    have ht0 := ht.1
    have hE : 0 < ‖n75_o_E2 M ζ t‖ := lt_of_lt_of_le (by positivity) hl
    have hΦ := ((hb t ht.1 ht.2).2 k).2.2
    have htn : 0 < t ^ n := pow_pos ht0 n
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le,
      div_le_iff₀ (by positivity)]
    have e : Real.exp (n74_a_H M / t) = Real.exp (-a / t) * Real.exp (B / t) := by
      rw [← Real.exp_add]; congr 1; rw [ha]; field_simp; ring
    have hC : 0 ≤ C := by
      by_contra hneg
      push Not at hneg
      have : C / t ^ 2 * Real.exp (n74_a_H M / t) < 0 :=
        mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hneg (by positivity)) (Real.exp_pos _)
      linarith [(norm_nonneg _).trans hΦ]
    calc ‖n74_a_Phi ζ t k‖ ≤ C / t ^ 2 * Real.exp (n74_a_H M / t) := hΦ
      _ = C / c₀ * (Real.exp (-a / t) / t ^ (4 + n)) * (t ^ n * (c₀ * t ^ 2 *
            Real.exp (B / t))) := by
          rw [e]; field_simp; ring
      _ ≤ C / c₀ * (Real.exp (-a / t) / t ^ (4 + n)) * (t ^ n * ‖n75_o_E2 M ζ t‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl htn.le)
            (mul_nonneg (div_nonneg hC hc₀.le) (by positivity))

/-- `σ/E₂ → 0` for `σ ∈ 𝒮` (as functions of `t`). -/
lemma n75_o_inS_small (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {σ : n75_o_ι → ℂ}
    (hσ : n75_o_inS (n75_o_uF hζ hM) (n75_o_PF ζ) σ) :
    Tendsto (fun t : n75_o_ι ↦ σ t / n75_o_E2 M ζ t.1) n75_o_filt (𝓝 0) := by
  obtain ⟨A, hA, B, hB, C, hC, rfl⟩ := hσ
  obtain ⟨a, ha⟩ := n75_o_Lq_tendsto hζ hM hA
  obtain ⟨b, hb⟩ := n75_o_Lq_tendsto hζ hM hB
  obtain ⟨c, hc⟩ := n75_o_Lq_tendsto hζ hM hC
  obtain ⟨h0, hk⟩ := n75_o_small hζ hM
  have h0' := n75_o_tendsto_iff.2 h0
  have h1 := n75_o_tendsto_iff.2 (by simpa using hk 0 0)
  have h2 := n75_o_tendsto_iff.2 (by simpa using hk 0 1)
  have := (ha.mul h0').add ((hb.mul h1).add (hc.mul h2))
  simp only [mul_zero, add_zero] at this
  refine this.congr fun t ↦ ?_
  simp only [Pi.add_apply, Pi.mul_apply, n75_o_PF, Nat.cast_zero, Nat.cast_one]
  ring

/-! ### `T_s(k; p)` is continuous in `p` -/

lemma n75_o_qChoose_cont (n k : ℕ) : Continuous (fun p : ℂ ↦ qChoose p n k) := by
  induction n generalizing k with
  | zero => cases k <;> simp [qChoose] <;> exact continuous_const
  | succ n ih =>
    cases k with
    | zero => simp only [qChoose]; exact continuous_const
    | succ k =>
      simp only [qChoose]
      exact (ih k).add ((continuous_pow (k + 1)).mul (ih (k + 1)))

lemma n75_o_Ts_eq (p : ℂ) (s : ℕ) (k : ℤ) :
    rk_Ts p s k = ∑ l ∈ Finset.Icc (min 0 k - s) (max 0 k), rk_Tt p s k l := by
  rw [rk_Ts]
  apply finsum_eq_sum_of_support_subset
  intro l hl
  rw [Finset.coe_Icc, Set.mem_Icc]
  simp only [Function.mem_support, rk_Tt] at hl
  by_contra h
  simp only [not_and_or, not_le] at h
  apply hl
  rcases h with h | h
  · rw [rk_gb_of_gt (by omega), mul_zero]
  · rw [rk_gb_of_neg (by omega), mul_zero]

lemma n75_o_Ts_cont (s : ℕ) (k : ℤ) : Continuous (fun p : ℂ ↦ rk_Ts p s k) := by
  simp only [n75_o_Ts_eq]
  refine continuous_finsetSum _ fun l _ ↦ ?_
  simp only [rk_Tt]
  have hz : (fun p : ℂ ↦ p ^ (l ^ 2)) = fun p ↦ p ^ (l ^ 2).toNat := funext fun p ↦ by
    rw [← zpow_natCast, Int.toNat_of_nonneg (sq_nonneg l)]
  have hg : Continuous (fun p : ℂ ↦ rk_gb p s (k - 2 * l)) := by
    by_cases h : 0 ≤ k - 2 * l
    · simp only [rk_gb, if_pos h]; exact n75_o_qChoose_cont _ _
    · simp only [rk_gb, if_neg h]; exact continuous_const
  refine (continuous_const.mul ?_).mul hg
  rw [hz]; exact continuous_pow _

lemma n75_o_tau_tendsto (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (s : ℕ) (k : ℤ) :
    Tendsto (fun t ↦ n75_o_tau ζ t s k) (𝓝[>] 0) (𝓝 (rk_Ts ζ⁻¹ s k)) :=
  ((n75_o_Ts_cont s k).tendsto _).comp ((n75_o_q_tendsto hζ hM).inv₀ (hζ.ne_zero (by omega)))

/-! ### The constants -/

/-- `Ξ_{2k,2l}(ζ) = Σ_{c₁,c₂<N} ζ^{c₁²−c₁c₂+c₂²+kc₁+lc₂} x^{c₁+c₂}/((−ζx; ζ)_{c₁}(−ζx; ζ)_{c₂})`,
`x = 2^{−1/N}`, `N = 2M`. -/
def n75_o_Xi (M : ℕ) (ζ : ℂ) (k l : ℤ) : ℂ :=
  ∑ c₁ ∈ range (2 * M), ∑ c₂ ∈ range (2 * M),
    ζ ^ ((c₁ : ℤ) ^ 2 - c₁ * c₂ + (c₂ : ℤ) ^ 2 + k * c₁ + l * c₂) *
      (n74_b_xo (2 * M) : ℂ) ^ (c₁ + c₂) /
      (qPochhammer (-(ζ * n74_b_xo (2 * M))) ζ c₁ * qPochhammer (-(ζ * n74_b_xo (2 * M))) ζ c₂)

lemma n75_o_Xif_eq (M : ℕ) (ζ : ℂ) (k l : ℤ) :
    n74_b_Xif M ζ 1 1 2 (-1) 2 k l = n75_o_Xi M ζ k l := by
  unfold n74_b_Xif n75_o_Xi
  simp only [n74_b_x1_d1151, n74_b_x2_d1151]
  have hx : (n74_b_xo (2 * M) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  refine sum_congr rfl fun c₁ _ ↦ sum_congr rfl fun c₂ _ ↦ ?_
  have hX : (n74_b_xo (2 * M) : ℂ) ^ (2 * (c₁ : ℤ) + -1 * c₂) *
      (n74_b_xo (2 * M) : ℂ) ^ (-1 * (c₁ : ℤ) + 2 * c₂) = (n74_b_xo (2 * M) : ℂ) ^ (c₁ + c₂) := by
    rw [← zpow_add₀ hx, ← zpow_natCast]; congr 1; push_cast; ring
  rw [n75_o_kfE, ← hX]
  simp only [one_pow, one_mul, n75_o_E]
  ring

lemma n75_o_Xi_nat (M : ℕ) (ζ : ℂ) (k l : ℕ) : n75_o_Xi M ζ k l = n74_b_Xi (2 * M) ζ k l := rfl

/-- `𝔉(2k, 2l)/E₂ → x^k x^l Ξ_{2k,2l}(ζ)` for all integers `k, l` (Theorem 170 of v174). -/
lemma n75_o_lim170 (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (i j : ℤ) :
    Tendsto (fun t ↦ n75_o_F ζ t i j / n75_o_E2 M ζ t) (𝓝[>] 0)
      (𝓝 ((n74_b_xo (2 * M) : ℂ) ^ i * (n74_b_xo (2 * M) : ℂ) ^ j * n75_o_Xi M ζ i j)) := by
  have h1 : (1 : ℂ) = 1 ∨ (1 : ℂ) = -1 := Or.inl rfl
  obtain ⟨-, -, -, hlim, -, -⟩ := n74_b_theorem170 hζ hM h1 h1 (a := 2) (b := -1) (c := 2)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) i j
  rw [n74_b_x1_d1151, n74_b_x2_d1151, n75_o_Xif_eq] at hlim
  exact hlim

lemma n75_o_Xi_period (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {k l k' l' : ℤ}
    (hk : ((2 * M : ℕ) : ℤ) ∣ k - k') (hl : ((2 * M : ℕ) : ℤ) ∣ l - l') :
    n75_o_Xi M ζ k l = n75_o_Xi M ζ k' l' := by
  obtain ⟨a, ha⟩ := hk
  obtain ⟨b, hb⟩ := hl
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have h1 : ζ ^ (((2 * M : ℕ) : ℤ)) = 1 := by rw [zpow_natCast]; exact hζ.pow_eq_one
  unfold n75_o_Xi
  refine sum_congr rfl fun c₁ _ ↦ sum_congr rfl fun c₂ _ ↦ ?_
  rw [show (c₁ : ℤ) ^ 2 - c₁ * c₂ + (c₂ : ℤ) ^ 2 + k * c₁ + l * c₂ =
      ((c₁ : ℤ) ^ 2 - c₁ * c₂ + (c₂ : ℤ) ^ 2 + k' * c₁ + l' * c₂) +
        ((2 * M : ℕ) : ℤ) * (a * c₁ + b * c₂) by linear_combination (c₁ : ℤ) * ha + (c₂ : ℤ) * hb,
    zpow_add₀ hζ0, zpow_mul, h1, one_zpow, mul_one]

lemma n75_o_T_period (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (s : ℕ) {k k' : ℤ}
    (h : ((2 * M : ℕ) : ℤ) ∣ k - k') : rk_Ts ζ⁻¹ s k = rk_Ts ζ⁻¹ s k' := by
  obtain ⟨m, hm⟩ := h
  have hper : Function.Periodic (rk_Ts ζ⁻¹ s) ((2 * M : ℕ) : ℤ) :=
    fun k ↦ rk_T_period hζ.inv hM s k
  rw [show k = k' + m * ((2 * M : ℕ) : ℤ) by linear_combination hm]
  exact hper.int_mul m k'

/-- **Theorem 173 (ii).** `Ξ_{2i,2j}(ζ) = (−x)^s T_s(−i; ζ̄) Ξ_{0,0}(ζ)` for `0 ≤ s < N`,
`s ≡ −(i + j) mod N`. -/
theorem n75_o_T173ii (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (i j : ℤ) (s : ℕ)
    (hd : ((2 * M : ℕ) : ℤ) ∣ s + i + j) :
    n75_o_Xi M ζ i j = (-(n74_b_xo (2 * M) : ℂ)) ^ s * rk_Ts ζ⁻¹ s (-i) * n75_o_Xi M ζ 0 0 := by
  set j' : ℤ := -(s : ℤ) - i with hj'
  have hb := (n75_o_relF hζ hM).b s i j' (by rw [hj']; ring)
  have L1 : Tendsto (fun t : n75_o_ι ↦ n75_o_GF ζ i j' t / n75_o_E2 M ζ t.1) n75_o_filt
      (𝓝 ((n74_b_xo (2 * M) : ℂ) ^ i * (n74_b_xo (2 * M) : ℂ) ^ j' * n75_o_Xi M ζ i j')) :=
    n75_o_tendsto_iff.2 (n75_o_lim170 hζ hM i j')
  have L0 : Tendsto (fun t : n75_o_ι ↦ n75_o_GF ζ 0 0 t / n75_o_E2 M ζ t.1) n75_o_filt
      (𝓝 ((n74_b_xo (2 * M) : ℂ) ^ (0 : ℤ) * (n74_b_xo (2 * M) : ℂ) ^ (0 : ℤ) *
        n75_o_Xi M ζ 0 0)) :=
    n75_o_tendsto_iff.2 (n75_o_lim170 hζ hM 0 0)
  have Lτ : Tendsto (n75_o_τF ζ s (-i)) n75_o_filt (𝓝 (rk_Ts ζ⁻¹ s (-i))) :=
    n75_o_tendsto_iff.2 (n75_o_tau_tendsto hζ hM s (-i))
  have Lσ := n75_o_inS_small hζ hM hb
  have L2 := Lσ.add ((tendsto_const_nhds (x := ((-1 : ℂ) ^ s))).mul Lτ |>.mul L0)
  have L2' : Tendsto (fun t : n75_o_ι ↦ n75_o_GF ζ i j' t / n75_o_E2 M ζ t.1) n75_o_filt
      (𝓝 (0 + (-1) ^ s * rk_Ts ζ⁻¹ s (-i) * ((n74_b_xo (2 * M) : ℂ) ^ (0 : ℤ) *
        (n74_b_xo (2 * M) : ℂ) ^ (0 : ℤ) * n75_o_Xi M ζ 0 0))) := by
    refine L2.congr fun t ↦ ?_
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply]
    ring
  have e := tendsto_nhds_unique L1 L2'
  have hx : (n74_b_xo (2 * M) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have hper : n75_o_Xi M ζ i j' = n75_o_Xi M ζ i j :=
    n75_o_Xi_period hζ hM (by simp) (by rw [hj']; exact ⟨-((s + i + j) / ((2 * M : ℕ) : ℤ)), by
      rw [mul_neg, Int.mul_ediv_cancel' hd]; ring⟩)
  rw [hper, ← zpow_add₀ hx, show i + j' = -(s : ℤ) by rw [hj']; ring, zpow_neg, zpow_natCast,
    zpow_zero, one_mul, one_mul, zero_add] at e
  have hxs : (n74_b_xo (2 * M) : ℂ) ^ s ≠ 0 := pow_ne_zero _ hx
  calc n75_o_Xi M ζ i j = (n74_b_xo (2 * M) : ℂ) ^ s *
        (((n74_b_xo (2 * M) : ℂ) ^ s)⁻¹ * n75_o_Xi M ζ i j) := by field_simp
    _ = _ := by rw [e, neg_pow]; ring

/-! ### The orthogonality sum -/

lemma n75_o_geom (hζ : IsPrimitiveRoot ζ (2 * M)) (c : ℕ) (hc : c < 2 * M) :
    ∑ i ∈ range (2 * M), ζ ^ ((i : ℤ) * c) = if c = 0 then ((2 * M : ℕ) : ℂ) else 0 := by
  split_ifs with h0
  · subst h0; simp
  · have hne : ζ ^ c ≠ 1 := hζ.pow_ne_one_of_pos_of_lt h0 hc
    have e : ∀ i : ℕ, ζ ^ ((i : ℤ) * c) = (ζ ^ c) ^ i := fun i ↦ by
      rw [← pow_mul, ← zpow_natCast]; push_cast; ring_nf
    simp only [e]
    rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
      zero_div]

/-- `Σ_{(i,j) mod N} Ξ_{2i,2j}(ζ) = N²`. -/
lemma n75_o_orth (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    ∑ i ∈ range (2 * M), ∑ j ∈ range (2 * M), n75_o_Xi M ζ i j = ((2 * M : ℕ) : ℂ) ^ 2 := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  set R := range (2 * M)
  set W : ℕ → ℕ → ℂ := fun c₁ c₂ ↦ ζ ^ ((c₁ : ℤ) ^ 2 - c₁ * c₂ + (c₂ : ℤ) ^ 2) *
    (n74_b_xo (2 * M) : ℂ) ^ (c₁ + c₂) /
    (qPochhammer (-(ζ * n74_b_xo (2 * M))) ζ c₁ * qPochhammer (-(ζ * n74_b_xo (2 * M))) ζ c₂)
  have key : ∀ i j : ℕ, n75_o_Xi M ζ i j =
      ∑ c₁ ∈ R, ∑ c₂ ∈ R, W c₁ c₂ * (ζ ^ ((i : ℤ) * c₁) * ζ ^ ((j : ℤ) * c₂)) := by
    intro i j
    unfold n75_o_Xi
    refine sum_congr rfl fun c₁ _ ↦ sum_congr rfl fun c₂ _ ↦ ?_
    simp only [W]
    rw [zpow_add₀ hζ0, zpow_add₀ hζ0]
    ring
  simp only [key]
  calc ∑ i ∈ R, ∑ j ∈ R, ∑ c₁ ∈ R, ∑ c₂ ∈ R, W c₁ c₂ * (ζ ^ ((i : ℤ) * c₁) * ζ ^ ((j : ℤ) * c₂))
      = ∑ c₁ ∈ R, ∑ c₂ ∈ R, W c₁ c₂ * ((∑ i ∈ R, ζ ^ ((i : ℤ) * c₁)) *
          ∑ j ∈ R, ζ ^ ((j : ℤ) * c₂)) := by
        have e : ∀ c₁ c₂ : ℕ, W c₁ c₂ * ((∑ i ∈ R, ζ ^ ((i : ℤ) * c₁)) *
            ∑ j ∈ R, ζ ^ ((j : ℤ) * c₂)) = ∑ i ∈ R, ∑ j ∈ R,
              W c₁ c₂ * (ζ ^ ((i : ℤ) * c₁) * ζ ^ ((j : ℤ) * c₂)) := fun c₁ c₂ ↦ by
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          exact sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
        simp only [e]
        calc _ = ∑ i ∈ R, ∑ c₁ ∈ R, ∑ j ∈ R, ∑ c₂ ∈ R,
              W c₁ c₂ * (ζ ^ ((i : ℤ) * c₁) * ζ ^ ((j : ℤ) * c₂)) :=
              sum_congr rfl fun i _ ↦ Finset.sum_comm
          _ = ∑ c₁ ∈ R, ∑ i ∈ R, ∑ j ∈ R, ∑ c₂ ∈ R,
              W c₁ c₂ * (ζ ^ ((i : ℤ) * c₁) * ζ ^ ((j : ℤ) * c₂)) := Finset.sum_comm
          _ = ∑ c₁ ∈ R, ∑ i ∈ R, ∑ c₂ ∈ R, ∑ j ∈ R,
              W c₁ c₂ * (ζ ^ ((i : ℤ) * c₁) * ζ ^ ((j : ℤ) * c₂)) :=
              sum_congr rfl fun c₁ _ ↦ sum_congr rfl fun i _ ↦ Finset.sum_comm
          _ = _ := sum_congr rfl fun c₁ _ ↦ Finset.sum_comm
    _ = ∑ c₁ ∈ R, ∑ c₂ ∈ R, W c₁ c₂ * ((if c₁ = 0 then ((2 * M : ℕ) : ℂ) else 0) *
          (if c₂ = 0 then ((2 * M : ℕ) : ℂ) else 0)) := by
        refine sum_congr rfl fun c₁ h₁ ↦ sum_congr rfl fun c₂ h₂ ↦ ?_
        rw [n75_o_geom hζ c₁ (mem_range.1 h₁), n75_o_geom hζ c₂ (mem_range.1 h₂)]
    _ = ((2 * M : ℕ) : ℂ) ^ 2 := by
        simp only [mul_ite, mul_zero, ite_mul, zero_mul]
        have h0 : 0 ∈ R := mem_range.2 (by omega)
        simp only [Finset.sum_ite_eq', h0, ite_true, W]
        simp [qPochhammer]
        ring

/-! ### Sums of periodic functions -/

lemma n75_o_sum_shift (g : ℤ → ℂ) (N : ℕ) (hg : ∀ x, g (x + N) = g x) (a : ℤ) :
    ∑ j ∈ range N, g (j + a) = ∑ j ∈ range N, g j := by
  have step : ∀ a : ℤ, ∑ j ∈ range N, g (j + (a + 1)) = ∑ j ∈ range N, g (j + a) := by
    intro a
    have h1 := Finset.sum_range_succ (fun j : ℕ ↦ g (j + a)) N
    have h2 := Finset.sum_range_succ' (fun j : ℕ ↦ g (j + a)) N
    have e : ∀ j : ℕ, g (((j + 1 : ℕ) : ℤ) + a) = g (j + (a + 1)) := fun j ↦ by
      congr 1; push_cast; ring
    simp only [e, Nat.cast_zero, zero_add] at h2
    have h3 := hg a
    rw [add_comm] at h3
    rw [h3] at h1
    linear_combination h2.symm.trans h1
  induction a using Int.induction_on with
  | zero => simp
  | succ i ih => rw [step, ih]
  | pred i ih =>
    have := step (-(i : ℤ) - 1)
    rw [show -(i : ℤ) - 1 + 1 = -i by ring] at this
    rw [← this, ih]

lemma n75_o_sum_neg (g : ℤ → ℂ) (N : ℕ) (hg : ∀ x, g (x + N) = g x) :
    ∑ j ∈ range N, g (-j) = ∑ j ∈ range N, g j := by
  rw [← Finset.sum_range_reflect (fun j : ℕ ↦ g (-j)) N]
  rw [← n75_o_sum_shift g N hg (1 - N)]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' := mem_range.1 hj
  congr 1
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast; ring

/-- The index `s ∈ {0, …, N − 1}` with `s ≡ −(i + j) mod N`. -/
def n75_o_sidx (M : ℕ) (i j : ℤ) : ℕ := ((-(i + j)) % ((2 * M : ℕ) : ℤ)).toNat

lemma n75_o_sidx_spec (hM : 0 < M) (i j : ℤ) :
    n75_o_sidx M i j < 2 * M ∧ ((2 * M : ℕ) : ℤ) ∣ n75_o_sidx M i j + i + j := by
  have hN : (0 : ℤ) < ((2 * M : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < 2 * M)
  have h0 := Int.emod_nonneg (-(i + j)) hN.ne'
  have h1 := Int.emod_lt_of_pos (-(i + j)) hN
  unfold n75_o_sidx
  refine ⟨by omega, ?_⟩
  rw [Int.toNat_of_nonneg h0]
  refine ⟨-((-(i + j)) / ((2 * M : ℕ) : ℤ)), ?_⟩
  have := Int.emod_add_mul_ediv (-(i + j)) ((2 * M : ℕ) : ℤ)
  linear_combination this

lemma n75_o_sidx_period (M : ℕ) (i j : ℤ) :
    n75_o_sidx M i (j + ((2 * M : ℕ) : ℤ)) = n75_o_sidx M i j := by
  unfold n75_o_sidx
  rw [show -(i + (j + ((2 * M : ℕ) : ℤ))) = -(i + j) + (-1) * ((2 * M : ℕ) : ℤ) by ring,
    Int.add_mul_emod_self_right]

/-- **Theorem 173 (i), (iii).** `Ξ_{0,0}(ζ)·g(ζ̄)·Σ_{s<N} (−x)^s H_s(ζ̄) = N²`. -/
lemma n75_o_T173iii (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    n75_o_Xi M ζ 0 0 * ((∑ l ∈ range M, (-1 : ℂ) ^ l * ζ⁻¹ ^ (l ^ 2)) *
      ∑ s ∈ range (2 * M), (-(n74_b_xo (2 * M) : ℂ)) ^ s *
        ∑ a ∈ range (s + 1), qChoose ζ⁻¹ s a) = ((2 * M : ℕ) : ℂ) ^ 2 := by
  rw [← n75_o_orth hζ hM]
  set N := 2 * M with hN
  set x : ℂ := -(n74_b_xo N : ℂ)
  set X0 := n75_o_Xi M ζ 0 0
  -- the inner sums over `j`
  have inner : ∀ i : ℕ, ∑ j ∈ range N, n75_o_Xi M ζ i j =
      ∑ s ∈ range N, x ^ s * rk_Ts ζ⁻¹ s (-(i : ℤ)) * X0 := by
    intro i
    set h : ℤ → ℂ := fun j ↦ x ^ n75_o_sidx M i j * rk_Ts ζ⁻¹ (n75_o_sidx M i j) (-(i : ℤ)) * X0
    have hh : ∀ j : ℤ, h (j + N) = h j := fun j ↦ by simp only [h, hN, n75_o_sidx_period]
    have e1 : ∀ j : ℕ, n75_o_Xi M ζ i j = h j := fun j ↦
      n75_o_T173ii hζ hM i j _ (n75_o_sidx_spec hM i j).2
    simp only [e1]
    rw [← n75_o_sum_neg h N hh]
    have hh' : ∀ j : ℤ, (fun j ↦ h (-j)) (j + N) = (fun j ↦ h (-j)) j := fun j ↦ by
      simp only
      rw [show -(j + (N : ℤ)) = -j - N by ring, ← hh (-j - N)]
      ring_nf
    rw [← n75_o_sum_shift (fun j ↦ h (-j)) N hh' i]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj' := mem_range.1 hj
    simp only [h]
    have : n75_o_sidx M i (-((j : ℤ) + i)) = j := by
      unfold n75_o_sidx
      rw [show -((i : ℤ) + -((j : ℤ) + i)) = j by ring,
        Int.emod_eq_of_lt (by omega) (by rw [← hN]; exact_mod_cast hj')]
      simp
    rw [this]
  simp only [inner]
  rw [Finset.sum_comm]
  have hT : ∀ s : ℕ, ∑ i ∈ range N, rk_Ts ζ⁻¹ s (-(i : ℤ)) =
      (∑ l ∈ range M, (-1 : ℂ) ^ l * ζ⁻¹ ^ (l ^ 2)) * ∑ a ∈ range (s + 1), qChoose ζ⁻¹ s a := by
    intro s
    rw [n75_o_sum_neg (rk_Ts ζ⁻¹ s) N (fun k ↦ rk_T_period hζ.inv hM s k)]
    exact rk_T_sum hζ.inv hM s
  symm
  calc ∑ s ∈ range N, ∑ i ∈ range N, x ^ s * rk_Ts ζ⁻¹ s (-(i : ℤ)) * X0
      = ∑ s ∈ range N, x ^ s * (∑ i ∈ range N, rk_Ts ζ⁻¹ s (-(i : ℤ))) * X0 :=
        sum_congr rfl fun s _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ s ∈ range N, X0 * ((∑ l ∈ range M, (-1 : ℂ) ^ l * ζ⁻¹ ^ (l ^ 2)) *
          (x ^ s * ∑ a ∈ range (s + 1), qChoose ζ⁻¹ s a)) :=
        sum_congr rfl fun s _ ↦ by rw [hT s]; ring
    _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum]

/-- `Ξ_{0,0}(ζ) ≠ 0`, with the closed form (iii). -/
lemma n75_o_Xi00 (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    n75_o_Xi M ζ 0 0 ≠ 0 ∧
    n75_o_Xi M ζ 0 0 = ((2 * M : ℕ) : ℂ) ^ 2 / ((∑ l ∈ range M, (-1 : ℂ) ^ l * ζ⁻¹ ^ (l ^ 2)) *
      ∑ s ∈ range (2 * M), (-(n74_b_xo (2 * M) : ℂ)) ^ s *
        ∑ a ∈ range (s + 1), qChoose ζ⁻¹ s a) := by
  have h := n75_o_T173iii hζ hM
  have hN : ((2 * M : ℕ) : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : 2 * M ≠ 0))
  rw [← h] at hN
  refine ⟨left_ne_zero_of_mul hN, ?_⟩
  rw [← h, mul_div_assoc, div_self (right_ne_zero_of_mul hN), mul_one]

end MockTheta.N75
