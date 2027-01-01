module

public import MockTheta.N77Q10Gev
public import MockTheta.N77M9T308F
import Mathlib.Tactic

/-!
# Theorems 307 (3) and 308 (1), (2) for the patch function `n77_q10_Fp` (half degrees)

Copies of the parts of `MockTheta.N77M9T307F`, `MockTheta.N77M9Glue` and `MockTheta.N77M9T308F`
for blocks and sectors in half degrees:

* `n77_q10_chain`: the blocks cover the `ε`-range `[e₁, e₂]` with overlapping open ranges;
* `n77_q10_T307F_of`: Theorem 307 (3) for `F(a; ·) = n77_q10_Fp P (c a)` on the sector
  (holomorphy, real values, uniqueness, Gevrey bound on the closed sector);
* `n77_q10_T308F_of`: Theorem 308 (1), (2) on the directions `[θ₋, θ₊]` with
  `e₁ ≤ θ₋`, `θ₊ + 180° ≤ e₂` (Nevanlinna–Sokal).
-/

@[expose] public section

open Complex Set Filter Topology Metric MeasureTheory QSeries.Analytic QSeries.Borel
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N49 MockTheta.N62 MockTheta.N63

/-! ### Covering a sector by blocks -/

/-- The blocks of the list, in order, cover the `ε`-range `[e₁, e₂]` (in degrees) with
overlapping open `ε`-ranges `(γ + α₁, γ + α₂)`. -/
def n77_q10_chain : List (ℤ × ℤ × ℤ) → ℤ → ℤ → Bool
  | [], _, _ => false
  | [b], e1, e2 => decide (b.1 + b.2.1 ≤ e1) && decide (e2 ≤ b.1 + b.2.2)
  | b :: c :: l, e1, e2 => decide (b.1 + b.2.1 ≤ e1) && decide (c.1 + c.2.1 < b.1 + b.2.2) &&
      n77_q10_chain (c :: l) (c.1 + c.2.1) e2

lemma n77_q10_chain_open : ∀ (l : List (ℤ × ℤ × ℤ)) (e1 e2 : ℤ), n77_q10_chain l e1 e2 = true →
    ∀ ε : ℝ, n77_q10_hd e1 < ε → ε < n77_q10_hd e2 → ∃ b ∈ l,
      n77_q10_hd b.2.1 < ε - n77_q10_hd b.1 ∧ ε - n77_q10_hd b.1 < n77_q10_hd b.2.2
  | [], _, _, h => by simp [n77_q10_chain] at h
  | [b], e1, e2, h => by
    intro ε h1 h2
    simp only [n77_q10_chain, Bool.and_eq_true, decide_eq_true_eq] at h
    have l1 := n77_q10_hd_le h.1; have l2 := n77_q10_hd_le h.2
    rw [n77_q10_hd_add] at l1 l2
    exact ⟨b, by simp, by linarith, by linarith⟩
  | b :: c :: l, e1, e2, h => by
    intro ε h1 h2
    simp only [n77_q10_chain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hb1, hbc⟩, hrest⟩ := h
    have l1 := n77_q10_hd_le hb1; have l2 := n77_q10_hd_lt hbc
    rw [n77_q10_hd_add] at l1; rw [n77_q10_hd_add, n77_q10_hd_add] at l2
    by_cases hε : ε < n77_q10_hd (b.1 + b.2.2)
    · rw [n77_q10_hd_add] at hε
      exact ⟨b, by simp, by linarith, by linarith⟩
    · push_neg at hε; rw [n77_q10_hd_add] at hε
      obtain ⟨d, hd, hd'⟩ := n77_q10_chain_open (c :: l) _ e2 hrest ε
        (by rw [n77_q10_hd_add]; linarith) h2
      exact ⟨d, List.mem_cons_of_mem _ hd, hd'⟩

lemma n77_q10_chain_closed : ∀ (l : List (ℤ × ℤ × ℤ)) (e1 e2 : ℤ), n77_q10_chain l e1 e2 = true →
    ∀ ε : ℝ, n77_q10_hd e1 ≤ ε → ε ≤ n77_q10_hd e2 → ∃ b ∈ l,
      n77_q10_hd b.2.1 ≤ ε - n77_q10_hd b.1 ∧ ε - n77_q10_hd b.1 ≤ n77_q10_hd b.2.2
  | [], _, _, h => by simp [n77_q10_chain] at h
  | [b], e1, e2, h => by
    intro ε h1 h2
    simp only [n77_q10_chain, Bool.and_eq_true, decide_eq_true_eq] at h
    have l1 := n77_q10_hd_le h.1; have l2 := n77_q10_hd_le h.2
    rw [n77_q10_hd_add] at l1 l2
    exact ⟨b, by simp, by linarith, by linarith⟩
  | b :: c :: l, e1, e2, h => by
    intro ε h1 h2
    simp only [n77_q10_chain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hb1, hbc⟩, hrest⟩ := h
    have l1 := n77_q10_hd_le hb1; have l2 := n77_q10_hd_lt hbc
    rw [n77_q10_hd_add] at l1; rw [n77_q10_hd_add, n77_q10_hd_add] at l2
    by_cases hε : ε ≤ n77_q10_hd (b.1 + b.2.2)
    · rw [n77_q10_hd_add] at hε
      exact ⟨b, by simp, by linarith, by linarith⟩
    · push_neg at hε; rw [n77_q10_hd_add] at hε
      obtain ⟨d, hd, hd'⟩ := n77_q10_chain_closed (c :: l) _ e2 hrest ε
        (by rw [n77_q10_hd_add]; linarith) h2
      exact ⟨d, List.mem_cons_of_mem _ hd, hd'⟩

/-! ### The sector and the identity theorem -/

/-- The open sector `{x ∈ ℂ \ (−∞, 0] : |x| < x₁, ε₋ < arg x < ε₊}` (degrees). -/
def n77_q10_sec (x1 : ℝ) (e1 e2 : ℤ) : Set ℂ :=
  {x : ℂ | x ∈ slitPlane ∧ ‖x‖ < x1 ∧ n77_q10_hd e1 < arg x ∧ arg x < n77_q10_hd e2}

lemma n77_q10_sec_eq (x1 : ℝ) (e1 e2 : ℤ) (h1 : -360 ≤ e1) (h2 : e2 ≤ 360) :
    n77_q10_sec x1 e1 e2 =
      Complex.polarCoord.symm '' (Ioo 0 x1 ×ˢ Ioo (n77_q10_hd e1) (n77_q10_hd e2)) := by
  have l1 := n77_q10_hd_le h1; have l2 := n77_q10_hd_le h2
  rw [n77_q10_hd_neg, n77_q10_hd_360] at l1; rw [n77_q10_hd_360] at l2
  ext x; constructor
  · rintro ⟨hx, hn, ha, hb⟩
    refine ⟨Complex.polarCoord x, ?_, Complex.polarCoord.left_inv (by
      rw [Complex.polarCoord_source]; exact hx)⟩
    rw [Complex.polarCoord_apply]
    exact ⟨⟨norm_pos_iff.2 (slitPlane_ne_zero hx), hn⟩, ha, hb⟩
  · rintro ⟨p, ⟨⟨hp1, hp2⟩, hp3, hp4⟩, rfl⟩
    have ht : p ∈ Complex.polarCoord.target := by
      rw [Complex.polarCoord_target]; exact ⟨hp1, by linarith, by linarith⟩
    have hs := Complex.polarCoord.map_target ht
    have hr := Complex.polarCoord.right_inv ht
    rw [Complex.polarCoord_source] at hs
    rw [Complex.polarCoord_apply, Prod.ext_iff] at hr
    obtain ⟨hr1, hr2⟩ := hr
    simp only at hr1 hr2
    refine ⟨hs, ?_, ?_, ?_⟩
    · rw [hr1]; exact hp2
    · rw [hr2]; exact hp3
    · rw [hr2]; exact hp4

lemma n77_q10_sec_conn (x1 : ℝ) (e1 e2 : ℤ) (h1 : -360 ≤ e1) (h2 : e2 ≤ 360) :
    IsPreconnected (n77_q10_sec x1 e1 e2) := by
  rw [n77_q10_sec_eq x1 e1 e2 h1 h2]
  have l1 := n77_q10_hd_le h1; have l2 := n77_q10_hd_le h2
  rw [n77_q10_hd_neg, n77_q10_hd_360] at l1; rw [n77_q10_hd_360] at l2
  refine (isPreconnected_Ioo.prod isPreconnected_Ioo).image _
    (Complex.polarCoord.continuousOn_symm.mono ?_)
  rintro p ⟨⟨hp1, -⟩, hp3, hp4⟩
  rw [Complex.polarCoord_target]; exact ⟨hp1, by linarith, by linarith⟩

lemma n77_q10_sec_open (x1 : ℝ) (e1 e2 : ℤ) : IsOpen (n77_q10_sec x1 e1 e2) := by
  have hc : ContinuousOn (fun x : ℂ ↦ (arg x, ‖x‖)) slitPlane :=
    continuousOn_arg.prodMk continuous_norm.continuousOn
  have ht : IsOpen {p : ℝ × ℝ | p.2 < x1 ∧ n77_q10_hd e1 < p.1 ∧ p.1 < n77_q10_hd e2} :=
    (isOpen_lt continuous_snd continuous_const).inter
      ((isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_fst continuous_const))
  have := hc.isOpen_inter_preimage isOpen_slitPlane ht
  convert this using 1
  ext x; simp only [n77_q10_sec, mem_setOf_eq, mem_inter_iff, mem_preimage]; try tauto

lemma n77_q10_real_mem_sec {x1 : ℝ} {e1 e2 : ℤ} (h1 : e1 < 0) (h2 : 0 < e2) {x : ℝ} (hx : 0 < x)
    (hx1 : x < x1) : (x : ℂ) ∈ n77_q10_sec x1 e1 e2 := by
  have l1 := n77_q10_hd_lt h1; have l2 := n77_q10_hd_lt h2
  rw [n77_q10_hd_zero] at l1 l2
  refine ⟨Or.inl (by simpa using hx), ?_, ?_, ?_⟩
  · rw [Complex.norm_real, Real.norm_of_nonneg hx.le]; exact hx1
  · rw [Complex.arg_ofReal_of_nonneg hx.le]; exact l1
  · rw [Complex.arg_ofReal_of_nonneg hx.le]; exact l2

/-- **Identity theorem on the sector**: two holomorphic functions on the sector that agree at
real `0 < x < x₁` agree on the sector. -/
lemma n77_q10_sec_unique {x1 : ℝ} (hx1 : 0 < x1) {e1 e2 : ℤ} (h1 : -360 ≤ e1) (h1' : e1 < 0)
    (h2' : 0 < e2) (h2 : e2 ≤ 360) {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (n77_q10_sec x1 e1 e2))
    (hg : DifferentiableOn ℂ g (n77_q10_sec x1 e1 e2))
    (hfg : ∀ x : ℝ, 0 < x → x < x1 → f x = g x) : EqOn f g (n77_q10_sec x1 e1 e2) := by
  have hU := n77_q10_sec_open x1 e1 e2
  refine (hf.analyticOnNhd hU).eqOn_of_preconnected_of_mem_closure (hg.analyticOnNhd hU)
    (n77_q10_sec_conn x1 e1 e2 h1 h2) (z₀ := ((x1 / 2 : ℝ) : ℂ))
    (n77_q10_real_mem_sec h1' h2' (by positivity) (by linarith)) ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  set u := min ε (x1 / 2) / 2
  have hu : 0 < u := by positivity
  have hu1 : u < x1 / 2 := by
    have := min_le_right ε (x1 / 2); simp only [u]; linarith
  have hu2 : u < ε := by
    have := min_le_left ε (x1 / 2); simp only [u]; linarith
  refine ⟨((x1 / 2 + u : ℝ) : ℂ), ⟨hfg _ (by positivity) (by linarith), ?_⟩, ?_⟩
  · simp only [mem_singleton_iff, ofReal_inj]; linarith
  · rw [dist_eq_norm, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show x1 / 2 - (x1 / 2 + u) = -u by ring, abs_neg, abs_of_pos hu]
    exact hu2

/-- **Theorem 307 (3) for `F`**, from Theorem 307 (3) on the blocks. -/
theorem n77_q10_Fp_gev {C0 x0 : ℝ} (hC0 : 0 < C0) (hΦ : n77_q10_Phi C0 x0)
    {P : List (ℤ × ℤ × ℤ)} (hok : ∀ b ∈ P, n77_q10_blkOK b) {S : Set ℝ} {c : ℝ → ℝ}
    (hT : n77_q10_T307 (fun a x s ↦ n77_m9_H x (c a) s) P S) :
    ∃ A B t₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < t₀ ∧ ∀ a ∈ S, ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x0 →
      (∃ b ∈ P, n77_q10_inBlk b x) → ‖n62_s_t x‖ ≤ t₀ → ∀ K : ℕ,
        ‖n77_q10_Fp P (c a) x -
          ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) * n62_s_t x ^ k‖ ≤
        A * K ! * (B * ‖n62_s_t x‖) ^ K := by
  obtain ⟨A, B, t₀, hA, hB, ht₀, h⟩ := hT
  refine ⟨A, B, t₀, hA, hB, ht₀, fun a ha x hx0 hxs ⟨⟨g, lo, hi⟩, hb, h1, h2⟩ ht K ↦ ?_⟩
  have := h a ha g lo hi hb x hx0 ht h1 h2 K
  rw [n77_q10_heg] at this
  rw [n77_q10_Fp_eq hC0 hΦ hok hb hx0 hxs h1 h2]
  exact this


/-! ### Theorem 307 (3) for `F` on a patch -/

/-- Theorem 307 (3) for the function `F(a; ·) = n77_q10_Fp P (c a)` on the sector `(e₁, e₂)`,
for `a ∈ S`, with real-axis values `tgt a x`. -/
def n77_q10_T307F (P : List (ℤ × ℤ × ℤ)) (S : Set ℝ) (c : ℝ → ℝ) (tgt : ℝ → ℝ → ℂ)
    (e1 e2 : ℤ) : Prop :=
  ∃ x1 A B t₀ : ℝ, 0 < x1 ∧ 0 < A ∧ 0 < B ∧ 0 < t₀ ∧ t₀ ≤ 2 * π * x1 ∧ ∀ a ∈ S,
    DifferentiableOn ℂ (n77_q10_Fp P (c a)) (n77_q10_sec x1 e1 e2) ∧
    (∀ x : ℝ, 0 < x → x < x1 → n77_q10_Fp P (c a) x = tgt a x) ∧
    (∀ G : ℂ → ℂ, DifferentiableOn ℂ G (n77_q10_sec x1 e1 e2) →
      (∀ x : ℝ, 0 < x → x < x1 → G x = tgt a x) →
        EqOn G (n77_q10_Fp P (c a)) (n77_q10_sec x1 e1 e2)) ∧
    (∀ x : ℂ, x ≠ 0 → n77_q10_hd e1 ≤ arg x → arg x ≤ n77_q10_hd e2 → ‖n62_s_t x‖ ≤ t₀ →
      ∀ K : ℕ, ‖n77_q10_Fp P (c a) x -
        ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) * n62_s_t x ^ k‖ ≤
        A * K ! * (B * ‖n62_s_t x‖) ^ K)

lemma n77_q10_norm_t (x : ℂ) : ‖n62_s_t x‖ = 2 * π * ‖x‖ := by
  rw [n62_s_t, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]

/-- **From the block results to `F`**: Theorem 307 (3) on the blocks, a chain of blocks covering
`[e₁, e₂]`, a block containing `ε = 0` and the real-axis identification give Theorem 307 (3)
for `F`. -/
theorem n77_q10_T307F_of {P : List (ℤ × ℤ × ℤ)} (hok : ∀ b ∈ P, n77_q10_blkOK b) {S : Set ℝ}
    {c : ℝ → ℝ} {tgt : ℝ → ℝ → ℂ} {e1 e2 : ℤ} (h1 : -360 ≤ e1) (h1' : e1 < 0) (h2' : 0 < e2)
    (h2 : e2 ≤ 360) (hch : n77_q10_chain P e1 e2 = true)
    (hT : n77_q10_T307 (fun a x s ↦ n77_m9_H x (c a) s) P S) {g0 lo0 hi0 : ℤ}
    (hb0 : (g0, lo0, hi0) ∈ P) (hlo0 : lo0 ≤ -g0) (hhi0 : -g0 ≤ hi0)
    (htgt : ∀ a ∈ S, ∀ x : ℝ, 0 < x → x ≤ 1 / 4 →
      I * n33_P x * cexp (-(π * I * (c a : ℝ))) * n29_FJ (π / 18) x ((c a : ℂ) / z9_b x) =
        tgt a x) :
    n77_q10_T307F P S c tgt e1 e2 := by
  have hpi := Real.pi_pos
  obtain ⟨C0, x0, hC0, hx0, hΦ⟩ := n77_q10_Phi_ex
  obtain ⟨A, B, t₀, hA, hB, ht₀, hgev⟩ := n77_q10_Fp_gev hC0 hΦ hok hT
  set x1 := min x0 (1 / 4)
  have hx1 : 0 < x1 := lt_min hx0 (by norm_num)
  have hx10 : x1 ≤ x0 := min_le_left _ _
  have hx14 : x1 ≤ 1 / 4 := min_le_right _ _
  have hreal : ∀ a ∈ S, ∀ x : ℝ, 0 < x → x < x1 → n77_q10_Fp P (c a) x = tgt a x :=
    fun a ha x hx hxx ↦ by
      rw [n77_q10_Fp_real hC0 hΦ hok hb0 hlo0 hhi0 (c a) hx (by linarith) (by linarith)]
      exact htgt a ha x hx (by linarith)
  have hholo : ∀ a ∈ S, DifferentiableOn ℂ (n77_q10_Fp P (c a)) (n77_q10_sec x1 e1 e2) :=
    fun a _ ↦ (n77_q10_Fp_holo hC0 hΦ hok (c a)).mono fun x ⟨hx, hn, ha, hb⟩ ↦ by
      obtain ⟨b, hb, hb'⟩ := n77_q10_chain_open P e1 e2 hch (arg x) ha hb
      exact ⟨b, hb, hx, by linarith, hb'⟩
  refine ⟨x1, A, B, min t₀ (2 * π * x1), hx1, hA, hB, lt_min ht₀ (by positivity),
    min_le_right _ _, fun a ha ↦ ⟨hholo a ha, hreal a ha, fun G hG hGr ↦ ?_, ?_⟩⟩
  · exact n77_q10_sec_unique hx1 h1 h1' h2' h2 hG (hholo a ha) fun x hx hxx ↦ by
      rw [hGr x hx hxx, hreal a ha x hx hxx]
  · intro x hx0' hxa hxb ht K
    have hxs : ‖x‖ ≤ x0 := by
      have := ht.trans (min_le_right _ _)
      rw [n77_q10_norm_t] at this
      have : ‖x‖ ≤ x1 := le_of_mul_le_mul_left this (by positivity)
      linarith
    exact hgev a ha x hx0' hxs (n77_q10_chain_closed P e1 e2 hch (arg x) hxa hxb) (ht.trans
      (min_le_left _ _)) K

/-- `C_R(θ)` lies in the sector `(e₁, e₂)` when `e₁ ≤ θ`, `θ + 180° ≤ e₂` and `R ≤ 2πx₁`, after
`x = it/2π`. -/
lemma n77_q10_disc_sec {R x1 θ : ℝ} {e1 e2 : ℤ} (h1 : -360 ≤ e1) (h2 : e2 ≤ 360) (hR : 0 < R)
    (hRx : R ≤ 2 * π * x1) (hθ1 : n77_q10_hd e1 ≤ θ) (hθ2 : θ + π ≤ n77_q10_hd e2) {t : ℂ}
    (ht : cexp (-(θ * I)) * t ∈ borelDisc R) : I * t / (2 * π) ∈ n77_q10_sec x1 e1 e2 := by
  have hpi := Real.pi_pos
  have l1 := n77_q10_hd_le h1; have l2 := n77_q10_hd_le h2
  rw [n77_q10_hd_neg, n77_q10_hd_360] at l1; rw [n77_q10_hd_360] at l2
  set u := cexp (-(θ * I)) * t with hu
  have hun : ‖u‖ < R := n77_m9_norm_lt_of_disc hR ht
  have hu0 : u ≠ 0 := by
    rintro h; rw [mem_borelDisc_iff, h, inv_zero, zero_re] at ht
    have : 0 < 1 / R := by positivity
    linarith
  have hure : 0 < u.re := by
    have h := ht; rw [mem_borelDisc_iff, Complex.inv_re] at h
    have hn : 0 < normSq u := Complex.normSq_pos.2 hu0
    have : 0 < u.re / normSq u := lt_trans (by positivity) h
    exact (div_pos_iff_of_pos_right hn).1 this
  have harg := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hure))
  have ht' : t = cexp (θ * I) * u := by
    rw [hu, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have hn0 := norm_pos_iff.2 hu0
  set ph := θ + π / 2 + arg u
  have hx : I * t / (2 * π) = ((‖u‖ / (2 * π) : ℝ) : ℂ) * cexp ((ph : ℂ) * I) := by
    have hu' := norm_mul_exp_arg_mul_I u
    rw [ht']
    calc I * (cexp (θ * I) * u) / (2 * π) =
        I * (cexp (θ * I) * (‖u‖ * cexp (arg u * I))) / (2 * π) := by rw [hu']
      _ = _ := by
        simp only [ph]
        push_cast
        rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add,
          show (π : ℂ) / 2 * I = π / 2 * I from rfl, Complex.exp_pi_div_two_mul_I]
        field_simp
  have hph1 : -π < ph := by simp only [ph]; linarith
  have hph2 : ph < π := by simp only [ph]; linarith
  have harg' : arg (I * t / (2 * π)) = ph := by
    rw [hx, arg_real_mul _ (by positivity), Complex.exp_mul_I,
      arg_cos_add_sin_mul_I ⟨hph1, hph2.le⟩]
  have hnorm : ‖I * t / (2 * π)‖ = ‖u‖ / (2 * π) := by
    rw [hx, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  refine ⟨mem_slitPlane_iff_arg.2 ⟨by rw [harg']; exact hph2.ne, ?_⟩, ?_, ?_, ?_⟩
  · rw [← norm_pos_iff, hnorm]; positivity
  · rw [hnorm, div_lt_iff₀ (by positivity)]; linarith
  · rw [harg']; simp only [ph]; linarith
  · rw [harg']; simp only [ph]; linarith

lemma n77_q10_t_it (t : ℂ) : n62_s_t (I * t / (2 * π)) = t := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  rw [n62_s_t]; field_simp; rw [I_sq]; ring

lemma n77_q10_it_t (x : ℂ) : I * n62_s_t x / (2 * π) = x := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  rw [n62_s_t]; field_simp; rw [I_sq]; ring

/-- Theorem 308 (1), (2) for `F(a; t) = n77_q10_Fp P (c a) (it/2π)` on the directions
`θ ∈ [θ₋, θ₊]`, with real-axis values `tgt a x`. -/
def n77_q10_T308F (P : List (ℤ × ℤ × ℤ)) (S : Set ℝ) (c : ℝ → ℝ) (tgt : ℝ → ℝ → ℂ)
    (θm θp : ℝ) : Prop :=
  ∃ A σ R : ℝ, 0 < A ∧ 0 < σ ∧ 0 < R ∧ ∀ a ∈ S, ∃ B : ℂ → ℂ,
    DifferentiableOn ℂ B {ξ : ℂ | ∃ θ ∈ Icc θm θp, cexp (-(θ * I)) * ξ ∈ borelStrip σ⁻¹} ∧
    (∀ ξ ∈ ball (0 : ℂ) σ⁻¹, HasSum (fun k ↦ n77_m9_c k (cexp (2 * π * I * a)) * ξ ^ k /
      (k ! : ℂ)) (B ξ)) ∧
    (∀ σ' > σ, ∀ θ ∈ Icc θm θp, ∀ ξ : ℂ, cexp (-(θ * I)) * ξ ∈ borelStrip σ'⁻¹ →
      ‖B ξ‖ ≤ sokalConst A σ σ' R * Real.exp (‖ξ‖ / R)) ∧
    (∀ θ ∈ Icc θm θp, ∀ t : ℂ, cexp (-(θ * I)) * t ∈ borelDisc R →
      n77_q10_Fp P (c a) (I * t / (2 * π)) = borelSum θ B t) ∧
    (∀ θ ∈ Icc θm θp, ∀ x : ℝ, 0 < x → 2 * π * x < R * Real.cos (θ + π / 2) →
      tgt a x = borelSum θ B (n62_s_t x))

/-- **Theorem 308 (1), (2) on a patch**, from Theorem 307 (3) for `F`. -/
theorem n77_q10_T308F_of {P : List (ℤ × ℤ × ℤ)} {S : Set ℝ} {c : ℝ → ℝ} {tgt : ℝ → ℝ → ℂ}
    {e1 e2 : ℤ} (h1 : -360 ≤ e1) (h2 : e2 ≤ 360) (h : n77_q10_T307F P S c tgt e1 e2) {θm θp : ℝ}
    (hθ : θm ≤ θp) (hθ1 : n77_q10_hd e1 ≤ θm) (hθ2 : θp + π ≤ n77_q10_hd e2) :
    n77_q10_T308F P S c tgt θm θp := by
  have hpi := Real.pi_pos
  obtain ⟨x1, A, Bc, t₀, hx1, hA, hB, ht₀, ht₀x, hF⟩ := h
  refine ⟨A, Bc, t₀, hA, hB, ht₀, fun a ha ↦ ?_⟩
  obtain ⟨hholo, hreal, -, hgev⟩ := hF a ha
  have hsec : ∀ θ ∈ Icc θm θp, ∀ t : ℂ, cexp (-(θ * I)) * t ∈ borelDisc t₀ →
      I * t / (2 * π) ∈ n77_q10_sec x1 e1 e2 := fun θ hθ' t ht ↦
    n77_q10_disc_sec h1 h2 ht₀ ht₀x (hθ1.trans hθ'.1) (by linarith [hθ'.2]) ht
  have hdiffL : Differentiable ℂ (fun t : ℂ ↦ I * t / (2 * π)) := by fun_prop
  obtain ⟨B, hBd, hBs, hBb, hBe⟩ := nevanlinna_sokal_sector (f := fun t ↦
      n77_q10_Fp P (c a) (I * t / (2 * π))) (c := fun k ↦ n77_m9_c k (cexp (2 * π * I * a)))
    (A := A) (σ := Bc) (R := t₀) (Θ := Icc θm θp) (θ₀ := θm) ⟨le_rfl, hθ⟩ hB ht₀
    (fun θ hθ' ↦ hholo.comp hdiffL.differentiableOn fun t ht ↦ hsec θ hθ' t ht)
    (fun θ hθ' N t ht ↦ by
      have hm := hsec θ hθ' t ht
      have hn := n77_m9_norm_lt_of_disc ht₀ ht
      rw [n77_m9_norm_rot] at hn
      have := hgev (I * t / (2 * π)) (slitPlane_ne_zero hm.1) hm.2.2.1.le hm.2.2.2.le
        (by rw [n77_q10_t_it]; exact hn.le) N
      rw [n77_q10_t_it] at this
      refine this.trans (le_of_eq ?_)
      rw [mul_pow]; ring)
  refine ⟨B, hBd, hBs, hBb, hBe, fun θ hθ' x hx hxR ↦ ?_⟩
  have hd := n77_m9_real_disc ht₀ hx hxR
  have := hBe θ hθ' _ hd
  rw [n77_q10_it_t] at this
  rw [← this, hreal x hx]
  have hc : Real.cos (θ + π / 2) ≤ 1 := Real.cos_le_one _
  have : 2 * π * x < 2 * π * x1 := by nlinarith
  nlinarith


end MockTheta.N77
