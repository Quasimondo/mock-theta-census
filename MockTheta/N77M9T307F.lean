module

public import MockTheta.N77M9Glue
public import MockTheta.N63ELine
import Mathlib.Tactic

/-!
# v276 Theorem 307 (3) for the function `F(a; t)` itself

`F(a; ·)` on a patch is `MockTheta.N77.n77_m9_Fp`, the block integral `e^{t/8}∫_{Γ_γ} H_a` over
any block containing `x` (`MockTheta.N77M9Glue`). Here, on each patch with sector
`ε₋ < arg x < ε₊`, `0 < |x| < x₁`:

* `F(a; ·)` is holomorphic on the open sector;
* `F(a; x) = iPe^{−πia}J(a/b)` (Patches B–D, C5-5) resp. `iPe^{−πia}(J(a/b) − I(a/b))` (Patch A)
  at real `0 < x < x₁`, `J = n29_FJ (π/18)`, `I = n29_FI (π/18)` as in Theorem 307 (1), (2);
* every function holomorphic on the open sector with these real values is `F(a; ·)` there
  (identity theorem: `F` is the analytic continuation of the real-axis function);
* the Gevrey bound of Theorem 307 (3) holds on the closed sector `ε₋ ≤ arg x ≤ ε₊`,
  `0 < |t| ≤ t₀`.
-/

@[expose] public section

open Complex Set Filter Topology Metric MeasureTheory QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N49 MockTheta.N62 MockTheta.N63

/-! ### Covering a sector by blocks -/

/-- The blocks of the list, in order, cover the `ε`-range `[e₁, e₂]` (in degrees) with
overlapping open `ε`-ranges `(γ + α₁, γ + α₂)`. -/
def n77_m9_chain : List (ℤ × ℤ × ℤ) → ℤ → ℤ → Bool
  | [], _, _ => false
  | [b], e1, e2 => decide (b.1 + b.2.1 ≤ e1) && decide (e2 ≤ b.1 + b.2.2)
  | b :: c :: l, e1, e2 => decide (b.1 + b.2.1 ≤ e1) && decide (c.1 + c.2.1 < b.1 + b.2.2) &&
      n77_m9_chain (c :: l) (c.1 + c.2.1) e2

lemma n77_m9_chain_open : ∀ (l : List (ℤ × ℤ × ℤ)) (e1 e2 : ℤ), n77_m9_chain l e1 e2 = true →
    ∀ ε : ℝ, n77_m9_deg e1 < ε → ε < n77_m9_deg e2 → ∃ b ∈ l,
      n77_m9_deg b.2.1 < ε - n77_m9_deg b.1 ∧ ε - n77_m9_deg b.1 < n77_m9_deg b.2.2
  | [], _, _, h => by simp [n77_m9_chain] at h
  | [b], e1, e2, h => by
    intro ε h1 h2
    simp only [n77_m9_chain, Bool.and_eq_true, decide_eq_true_eq] at h
    have l1 := n77_m9_deg_le h.1; have l2 := n77_m9_deg_le h.2
    rw [n77_m9_deg_add] at l1 l2
    exact ⟨b, by simp, by linarith, by linarith⟩
  | b :: c :: l, e1, e2, h => by
    intro ε h1 h2
    simp only [n77_m9_chain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hb1, hbc⟩, hrest⟩ := h
    have l1 := n77_m9_deg_le hb1; have l2 := n77_m9_deg_lt hbc
    rw [n77_m9_deg_add] at l1; rw [n77_m9_deg_add, n77_m9_deg_add] at l2
    by_cases hε : ε < n77_m9_deg (b.1 + b.2.2)
    · rw [n77_m9_deg_add] at hε
      exact ⟨b, by simp, by linarith, by linarith⟩
    · push_neg at hε; rw [n77_m9_deg_add] at hε
      obtain ⟨d, hd, hd'⟩ := n77_m9_chain_open (c :: l) _ e2 hrest ε
        (by rw [n77_m9_deg_add]; linarith) h2
      exact ⟨d, List.mem_cons_of_mem _ hd, hd'⟩

lemma n77_m9_chain_closed : ∀ (l : List (ℤ × ℤ × ℤ)) (e1 e2 : ℤ), n77_m9_chain l e1 e2 = true →
    ∀ ε : ℝ, n77_m9_deg e1 ≤ ε → ε ≤ n77_m9_deg e2 → ∃ b ∈ l,
      n77_m9_deg b.2.1 ≤ ε - n77_m9_deg b.1 ∧ ε - n77_m9_deg b.1 ≤ n77_m9_deg b.2.2
  | [], _, _, h => by simp [n77_m9_chain] at h
  | [b], e1, e2, h => by
    intro ε h1 h2
    simp only [n77_m9_chain, Bool.and_eq_true, decide_eq_true_eq] at h
    have l1 := n77_m9_deg_le h.1; have l2 := n77_m9_deg_le h.2
    rw [n77_m9_deg_add] at l1 l2
    exact ⟨b, by simp, by linarith, by linarith⟩
  | b :: c :: l, e1, e2, h => by
    intro ε h1 h2
    simp only [n77_m9_chain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hb1, hbc⟩, hrest⟩ := h
    have l1 := n77_m9_deg_le hb1; have l2 := n77_m9_deg_lt hbc
    rw [n77_m9_deg_add] at l1; rw [n77_m9_deg_add, n77_m9_deg_add] at l2
    by_cases hε : ε ≤ n77_m9_deg (b.1 + b.2.2)
    · rw [n77_m9_deg_add] at hε
      exact ⟨b, by simp, by linarith, by linarith⟩
    · push_neg at hε; rw [n77_m9_deg_add] at hε
      obtain ⟨d, hd, hd'⟩ := n77_m9_chain_closed (c :: l) _ e2 hrest ε
        (by rw [n77_m9_deg_add]; linarith) h2
      exact ⟨d, List.mem_cons_of_mem _ hd, hd'⟩

/-! ### The sector and the identity theorem -/

/-- The open sector `{x ∈ ℂ \ (−∞, 0] : |x| < x₁, ε₋ < arg x < ε₊}` (degrees). -/
def n77_m9_sec (x1 : ℝ) (e1 e2 : ℤ) : Set ℂ :=
  {x : ℂ | x ∈ slitPlane ∧ ‖x‖ < x1 ∧ n77_m9_deg e1 < arg x ∧ arg x < n77_m9_deg e2}

lemma n77_m9_sec_eq (x1 : ℝ) (e1 e2 : ℤ) (h1 : -180 ≤ e1) (h2 : e2 ≤ 180) :
    n77_m9_sec x1 e1 e2 =
      Complex.polarCoord.symm '' (Ioo 0 x1 ×ˢ Ioo (n77_m9_deg e1) (n77_m9_deg e2)) := by
  have l1 := n77_m9_deg_le h1; have l2 := n77_m9_deg_le h2
  rw [n77_m9_deg_neg, n77_m9_deg_180] at l1; rw [n77_m9_deg_180] at l2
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

lemma n77_m9_sec_conn (x1 : ℝ) (e1 e2 : ℤ) (h1 : -180 ≤ e1) (h2 : e2 ≤ 180) :
    IsPreconnected (n77_m9_sec x1 e1 e2) := by
  rw [n77_m9_sec_eq x1 e1 e2 h1 h2]
  have l1 := n77_m9_deg_le h1; have l2 := n77_m9_deg_le h2
  rw [n77_m9_deg_neg, n77_m9_deg_180] at l1; rw [n77_m9_deg_180] at l2
  refine (isPreconnected_Ioo.prod isPreconnected_Ioo).image _
    (Complex.polarCoord.continuousOn_symm.mono ?_)
  rintro p ⟨⟨hp1, -⟩, hp3, hp4⟩
  rw [Complex.polarCoord_target]; exact ⟨hp1, by linarith, by linarith⟩

lemma n77_m9_sec_open (x1 : ℝ) (e1 e2 : ℤ) : IsOpen (n77_m9_sec x1 e1 e2) := by
  have hc : ContinuousOn (fun x : ℂ ↦ (arg x, ‖x‖)) slitPlane :=
    continuousOn_arg.prodMk continuous_norm.continuousOn
  have ht : IsOpen {p : ℝ × ℝ | p.2 < x1 ∧ n77_m9_deg e1 < p.1 ∧ p.1 < n77_m9_deg e2} :=
    (isOpen_lt continuous_snd continuous_const).inter
      ((isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_fst continuous_const))
  have := hc.isOpen_inter_preimage isOpen_slitPlane ht
  convert this using 1
  ext x; simp only [n77_m9_sec, mem_setOf_eq, mem_inter_iff, mem_preimage]; try tauto

lemma n77_m9_real_mem_sec {x1 : ℝ} {e1 e2 : ℤ} (h1 : e1 < 0) (h2 : 0 < e2) {x : ℝ} (hx : 0 < x)
    (hx1 : x < x1) : (x : ℂ) ∈ n77_m9_sec x1 e1 e2 := by
  have l1 := n77_m9_deg_lt h1; have l2 := n77_m9_deg_lt h2
  rw [n77_m9_deg_zero] at l1 l2
  refine ⟨Or.inl (by simpa using hx), ?_, ?_, ?_⟩
  · rw [Complex.norm_real, Real.norm_of_nonneg hx.le]; exact hx1
  · rw [Complex.arg_ofReal_of_nonneg hx.le]; exact l1
  · rw [Complex.arg_ofReal_of_nonneg hx.le]; exact l2

/-- **Identity theorem on the sector**: two holomorphic functions on the sector that agree at
real `0 < x < x₁` agree on the sector. -/
lemma n77_m9_sec_unique {x1 : ℝ} (hx1 : 0 < x1) {e1 e2 : ℤ} (h1 : -180 ≤ e1) (h1' : e1 < 0)
    (h2' : 0 < e2) (h2 : e2 ≤ 180) {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (n77_m9_sec x1 e1 e2))
    (hg : DifferentiableOn ℂ g (n77_m9_sec x1 e1 e2))
    (hfg : ∀ x : ℝ, 0 < x → x < x1 → f x = g x) : EqOn f g (n77_m9_sec x1 e1 e2) := by
  have hU := n77_m9_sec_open x1 e1 e2
  refine (hf.analyticOnNhd hU).eqOn_of_preconnected_of_mem_closure (hg.analyticOnNhd hU)
    (n77_m9_sec_conn x1 e1 e2 h1 h2) (z₀ := ((x1 / 2 : ℝ) : ℂ))
    (n77_m9_real_mem_sec h1' h2' (by positivity) (by linarith)) ?_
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

/-! ### Theorem 307 (3) for `F` on a patch -/

/-- The value `iPe^{−πia}J(a/b)` at real `x`. -/
def n77_m9_tgtJ (a x : ℝ) : ℂ :=
  I * n33_P x * cexp (-(π * I * a)) * n29_FJ (π / 18) x ((a : ℂ) / z9_b x)

/-- The value `iPe^{−πia}(J(a/b) − I(a/b))` at real `x`. -/
def n77_m9_tgtJI (a x : ℝ) : ℂ :=
  I * n33_P x * cexp (-(π * I * a)) *
    (n29_FJ (π / 18) x ((a : ℂ) / z9_b x) - n29_FI (π / 18) x ((a : ℂ) / z9_b x))

/-- Theorem 307 (3) for the function `F(a; ·) = n77_m9_Fp P (c a)` on the sector `(e₁, e₂)`,
for `a ∈ S`, with real-axis values `tgt a x`. -/
def n77_m9_T307F (P : List (ℤ × ℤ × ℤ)) (S : Set ℝ) (c : ℝ → ℝ) (tgt : ℝ → ℝ → ℂ)
    (e1 e2 : ℤ) : Prop :=
  ∃ x1 A B t₀ : ℝ, 0 < x1 ∧ 0 < A ∧ 0 < B ∧ 0 < t₀ ∧ t₀ ≤ 2 * π * x1 ∧ ∀ a ∈ S,
    DifferentiableOn ℂ (n77_m9_Fp P (c a)) (n77_m9_sec x1 e1 e2) ∧
    (∀ x : ℝ, 0 < x → x < x1 → n77_m9_Fp P (c a) x = tgt a x) ∧
    (∀ G : ℂ → ℂ, DifferentiableOn ℂ G (n77_m9_sec x1 e1 e2) →
      (∀ x : ℝ, 0 < x → x < x1 → G x = tgt a x) →
        EqOn G (n77_m9_Fp P (c a)) (n77_m9_sec x1 e1 e2)) ∧
    (∀ x : ℂ, x ≠ 0 → n77_m9_deg e1 ≤ arg x → arg x ≤ n77_m9_deg e2 → ‖n62_s_t x‖ ≤ t₀ →
      ∀ K : ℕ, ‖n77_m9_Fp P (c a) x -
        ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) * n62_s_t x ^ k‖ ≤
        A * K ! * (B * ‖n62_s_t x‖) ^ K)

lemma n77_m9_norm_t (x : ℂ) : ‖n62_s_t x‖ = 2 * π * ‖x‖ := by
  rw [n62_s_t, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]

/-- **From the block results to `F`**: Theorem 307 (3) on the blocks, a chain of blocks covering
`[e₁, e₂]`, a block containing `ε = 0` and the real-axis identification give Theorem 307 (3)
for `F`. -/
theorem n77_m9_T307F_of {P : List (ℤ × ℤ × ℤ)} (hok : ∀ b ∈ P, n77_m9_blkOK b) {S : Set ℝ}
    {c : ℝ → ℝ} {tgt : ℝ → ℝ → ℂ} {e1 e2 : ℤ} (h1 : -180 ≤ e1) (h1' : e1 < 0) (h2' : 0 < e2)
    (h2 : e2 ≤ 180) (hch : n77_m9_chain P e1 e2 = true)
    (hT : n77_m9_T307 (fun a x s ↦ n77_m9_H x (c a) s) P S) {g0 lo0 hi0 : ℤ}
    (hb0 : (g0, lo0, hi0) ∈ P) (hlo0 : lo0 ≤ -g0) (hhi0 : -g0 ≤ hi0)
    (htgt : ∀ a ∈ S, ∀ x : ℝ, 0 < x → x ≤ 1 / 4 →
      I * n33_P x * cexp (-(π * I * (c a : ℝ))) * n29_FJ (π / 18) x ((c a : ℂ) / z9_b x) =
        tgt a x) :
    n77_m9_T307F P S c tgt e1 e2 := by
  have hpi := Real.pi_pos
  obtain ⟨C0, x0, hC0, hx0, hΦ⟩ := n77_m9_PhiProp_ex
  obtain ⟨A, B, t₀, hA, hB, ht₀, hgev⟩ := n77_m9_Fp_gev hC0 hΦ hok hT
  set x1 := min x0 (1 / 4)
  have hx1 : 0 < x1 := lt_min hx0 (by norm_num)
  have hx10 : x1 ≤ x0 := min_le_left _ _
  have hx14 : x1 ≤ 1 / 4 := min_le_right _ _
  have hreal : ∀ a ∈ S, ∀ x : ℝ, 0 < x → x < x1 → n77_m9_Fp P (c a) x = tgt a x :=
    fun a ha x hx hxx ↦ by
      rw [n77_m9_Fp_real hC0 hΦ hok hb0 hlo0 hhi0 (c a) hx (by linarith) (by linarith)]
      exact htgt a ha x hx (by linarith)
  have hholo : ∀ a ∈ S, DifferentiableOn ℂ (n77_m9_Fp P (c a)) (n77_m9_sec x1 e1 e2) :=
    fun a _ ↦ (n77_m9_Fp_holo hC0 hΦ hok (c a)).mono fun x ⟨hx, hn, ha, hb⟩ ↦ by
      obtain ⟨b, hb, hb'⟩ := n77_m9_chain_open P e1 e2 hch (arg x) ha hb
      exact ⟨b, hb, hx, by linarith, hb'⟩
  refine ⟨x1, A, B, min t₀ (2 * π * x1), hx1, hA, hB, lt_min ht₀ (by positivity),
    min_le_right _ _, fun a ha ↦ ⟨hholo a ha, hreal a ha, fun G hG hGr ↦ ?_, ?_⟩⟩
  · exact n77_m9_sec_unique hx1 h1 h1' h2' h2 hG (hholo a ha) fun x hx hxx ↦ by
      rw [hGr x hx hxx, hreal a ha x hx hxx]
  · intro x hx0' hxa hxb ht K
    have hxs : ‖x‖ ≤ x0 := by
      have := ht.trans (min_le_right _ _)
      rw [n77_m9_norm_t] at this
      have : ‖x‖ ≤ x1 := le_of_mul_le_mul_left this (by positivity)
      linarith
    exact hgev a ha x hx0' hxs (n77_m9_chain_closed P e1 e2 hch (arg x) hxa hxb) (ht.trans
      (min_le_left _ _)) K

/-! ### The patches -/

lemma n77_m9_T307_mono {G : ℝ → ℂ → ℂ → ℂ} {P : List (ℤ × ℤ × ℤ)} {S S' : Set ℝ}
    (hS : S' ⊆ S) (h : n77_m9_T307 G P S) : n77_m9_T307 G P S' := by
  obtain ⟨A, B, t₀, hA, hB, ht₀, h⟩ := h
  exact ⟨A, B, t₀, hA, hB, ht₀, fun a ha ↦ h a (hS ha)⟩

lemma n77_m9_T307_append {G : ℝ → ℂ → ℂ → ℂ} {P Q : List (ℤ × ℤ × ℤ)} {S : Set ℝ}
    (hP : n77_m9_T307 G P S) (hQ : n77_m9_T307 G Q S) : n77_m9_T307 G (P ++ Q) S := by
  obtain ⟨A, B, t₀, hA, hB, ht₀, hP⟩ := hP
  obtain ⟨A', B', t₀', hA', hB', ht₀', hQ⟩ := hQ
  refine ⟨max A A', max B B', min t₀ t₀', lt_max_of_lt_left hA, lt_max_of_lt_left hB,
    lt_min ht₀ ht₀', fun a ha g lo hi hb x hx ht h1 h2 K ↦ ?_⟩
  have key : ∀ A₁ B₁ : ℝ, 0 ≤ A₁ → 0 ≤ B₁ → A₁ ≤ max A A' → B₁ ≤ max B B' →
      A₁ * K ! * (B₁ * ‖n62_s_t x‖) ^ K ≤ max A A' * K ! * (max B B' * ‖n62_s_t x‖) ^ K :=
    fun A₁ B₁ hA₁ hB₁ hAA hBB ↦ by gcongr
  rcases List.mem_append.1 hb with hb | hb
  · exact (hP a ha g lo hi hb x hx (ht.trans (min_le_left _ _)) h1 h2 K).trans
      (key A B hA.le hB.le (le_max_left _ _) (le_max_left _ _))
  · exact (hQ a ha g lo hi hb x hx (ht.trans (min_le_right _ _)) h1 h2 K).trans
      (key A' B' hA'.le hB'.le (le_max_right _ _) (le_max_right _ _))

lemma n77_m9_tgt_H (a : ℝ) (x : ℝ) :
    I * n33_P x * cexp (-(π * I * ((fun a : ℝ ↦ a) a : ℝ))) *
      n29_FJ (π / 18) x (((fun a : ℝ ↦ a) a : ℂ) / z9_b x) = n77_m9_tgtJ a x := rfl

lemma n77_m9_tgt_Ht (a : ℝ) {x : ℝ} (hx : 0 < x) :
    I * n33_P x * cexp (-(π * I * ((a + 1 : ℝ) : ℂ))) *
      n29_FJ (π / 18) x (((a + 1 : ℝ) : ℂ) / z9_b x) = n77_m9_tgtJI a x := by
  have hpi := Real.pi_pos
  have hJI : n29_FJ (π / 18) (x : ℂ) ((a : ℂ) / z9_b x) - n29_FI (π / 18) x ((a : ℂ) / z9_b x) =
      -n29_FJ (π / 18) x (((a + 1 : ℝ) : ℂ) / z9_b x) := by
    rw [n63_e_JmI_line hx (by positivity) (by linarith) a, n63_e_J_line hx (a + 1)]
  have hph : cexp (-(π * I * ((a + 1 : ℝ) : ℂ))) = -cexp (-(π * I * a)) := by
    rw [show -(π * I * ((a + 1 : ℝ) : ℂ)) = -(π * I * a) + -(π * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_neg (π * I), Complex.exp_pi_mul_I]; ring
  rw [n77_m9_tgtJI, hJI, hph]; ring

lemma n77_m9_Ht_fun :
    (fun a x s ↦ n77_m9_Ht x a s) = (fun a x s ↦ n77_m9_H x ((fun a : ℝ ↦ a + 1) a) s) := by
  funext a x s; exact n77_m9_Ht_eq x a s

/-- Patch A: `0 < a ≤ 0.11`, `F = iPe^{−πia}(J − I)`, `−36° < ε < 145°`. -/
theorem n77_m9_thm307F_A : n77_m9_T307F n77_m9_blocksA {a | 0 < a ∧ a ≤ 11 / 100}
    (fun a ↦ a + 1) n77_m9_tgtJI (-36) 145 := by
  have hT := n77_m9_thm307_threeA
  rw [n77_m9_Ht_fun] at hT
  exact n77_m9_T307F_of (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) hT (g0 := 47) (lo0 := -83) (hi0 := 31) (by decide) (by norm_num) (by norm_num)
    fun a _ x hx _ ↦ n77_m9_tgt_Ht a hx

/-- Patch B: `0.10 ≤ a ≤ 0.16`, `F = iPe^{−πia}J`, `−112° < ε < 70°`. -/
theorem n77_m9_thm307F_B : n77_m9_T307F n77_m9_blocksB {a | 10 / 100 ≤ a ∧ a ≤ 16 / 100}
    (fun a ↦ a) n77_m9_tgtJ (-112) 70 :=
  n77_m9_T307F_of (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) n77_m9_thm307_threeB (g0 := 41) (lo0 := -84) (hi0 := 29) (by decide)
    (by norm_num) (by norm_num) fun a _ x _ _ ↦ rfl

/-- Patch C: `0.15 ≤ a ≤ 0.88`, `F = iPe^{−πia}J`, `−112° < ε < 92°`. -/
theorem n77_m9_thm307F_C : n77_m9_T307F n77_m9_blocksC {a | 15 / 100 ≤ a ∧ a ≤ 88 / 100}
    (fun a ↦ a) n77_m9_tgtJ (-112) 92 :=
  n77_m9_T307F_of (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) n77_m9_thm307_threeC (g0 := 52) (lo0 := -84) (hi0 := 40) (by decide)
    (by norm_num) (by norm_num) fun a _ x _ _ ↦ rfl

/-- Patch D: `0.85 ≤ a ≤ 1`, `F = iPe^{−πia}J`, `−72° < ε < 138°`. -/
theorem n77_m9_thm307F_D : n77_m9_T307F n77_m9_blocksD {a | 85 / 100 ≤ a ∧ a ≤ 1}
    (fun a ↦ a) n77_m9_tgtJ (-72) 138 :=
  n77_m9_T307F_of (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) n77_m9_thm307_threeD (g0 := 10) (lo0 := -82) (hi0 := 6) (by decide)
    (by norm_num) (by norm_num) fun a _ x _ _ ↦ rfl

/-- The extended Patch C at `a = ½` (blocks of Patch C and C5-5): `−112° < ε < 139°`. -/
theorem n77_m9_thm307F_E : n77_m9_T307F (n77_m9_blocksC ++ n77_m9_blocksE)
    {a | 1 / 2 ≤ a ∧ a ≤ 1 / 2} (fun a ↦ a) n77_m9_tgtJ (-112) 139 :=
  n77_m9_T307F_of (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (n77_m9_T307_append (n77_m9_T307_mono (S := {a | 15 / 100 ≤ a ∧ a ≤ 88 / 100})
      (fun a (h : 1 / 2 ≤ a ∧ a ≤ 1 / 2) ↦ ⟨by linarith [h.1], by linarith [h.2]⟩)
      n77_m9_thm307_threeC) n77_m9_thm307_threeE) (g0 := 52) (lo0 := -84)
    (hi0 := 40) (by decide) (by norm_num) (by norm_num) fun a _ x _ _ ↦ rfl

end MockTheta.N77
