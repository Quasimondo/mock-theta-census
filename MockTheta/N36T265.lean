module

public import MockTheta.N36Laws
public import MockTheta.N36Expand
public import MockTheta.N36Rhs
public import MockTheta.N36Modes
public import MockTheta.N36Vanish
import Mathlib.Tactic

/-!
# v245 Theorem 265 without hypotheses

`docs/addendum-v245.md` §3. For each of the ten identities `θ₄²·Φ_r = P_i·R₁`,
`θ₄²·Ψ_r = P_i·R₂` of `MockTheta.N25.n25_theorem265` we take the dissection component
`V_r = (1/8)Σ_j e(−jα_r)W((τ + j)/8)` of `W = θ₃(σ)θ₃(2σ)²θ₃(4σ)⁴Θ̂_u(σ)` (`n36_V`) and the
right-hand side `θ₄⁶·P_i·R` (`n36_RHS`):

* `V_r = e(α_rτ)·Σ_k (θ₄⁸Φ_r)[k]qᵏ` (`n36_V_expand_phi`: the shadow of `V_r` vanishes for the
  five classes `r` of the theorem) and `θ₄⁶P_iR = e(α_rτ)·Σ_k (θ₄⁶P_iR)[k]qᵏ`
  (`n36_RHS_ser_one`);
* both transform under `γ ∈ n36_G` with the same multiplier `K_γ·(−i(Cτ + d)/C)^{9/2}`
  (`n36_V_law`: the eight shift constants of `W` agree by `n36_modes`, and the one at `j = 0` is
  `n36_KW` by `n36_W_law`; `n36_RHS_law`; `n36_KW_eq_KR`);
* the coefficients agree for `k < 55` (`n25_hfin265`), so they agree for all `k` by the valence
  step `n36_vanish_sub`, and `θ₄⁶` cancels in `ℤ⟦X⟧`.

`n36_theorem265`: the ten identities; `n36_hypVal265`: the former hypothesis
`n25_HypVal265`; `n36_theorem265_quot`: the quotient form of the text.
-/

@[expose] public section

noncomputable section

open Complex Real PowerSeries QSeries.Indefinite QSeries.Modular MockTheta.N25

namespace MockTheta.N36

/-! ### The common factor -/

lemma n36_s_pow_differentiableOn {C : ℕ} (hC : 0 < C) (d : ℤ) :
    DifferentiableOn ℂ (fun τ ↦ n36_s C d τ ^ 9) {τ : ℂ | 0 < τ.im} := by
  intro τ hτ
  have hτ' : 0 < τ.im := hτ
  refine DifferentiableAt.differentiableWithinAt ?_
  refine DifferentiableAt.pow (DifferentiableAt.cpow_const (by fun_prop) ?_) 9
  left
  have : (-I * ((C * τ + d) / C)).re = τ.im := by
    have hc0 : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
    rw [show -I * ((C * τ + d) / C) = -I * τ - I * ((d : ℂ) / C) by field_simp; ring]
    simp [Complex.div_re, Complex.normSq]
  rw [this]; exact hτ'

lemma n36_s_pow_ne_zero {C : ℕ} (hC : 0 < C) (d : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    n36_s C d τ ^ 9 ≠ 0 := by
  have h0 := den_ne_zero hC d hτ
  have hc0 : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  refine pow_ne_zero _ (cpow_ne_zero_iff.2 (Or.inl ?_))
  exact mul_ne_zero (neg_ne_zero.2 I_ne_zero) (div_ne_zero h0 hc0)

/-! ### The law of the dissection components -/

/-- **The law of `V_r`**: `V_r(γτ) = K_W(γ)·(−i(Cτ + d)/C)^{9/2}·V_r(τ)` for `γ ∈ n36_G`. -/
theorem n36_V_law {u ε w0 : ℤ} (huw : (u = 2 ∧ ε = 1 ∧ w0 = 3) ∨ (u = 4 ∧ ε = -1 ∧ w0 = 1))
    (A : ℕ → ℤ⟦X⟧) (hA : ∀ s < 8, PolyBdC fun k ↦ ((coeff k (A s) : ℤ) : ℂ))
    (hexp : ∀ s : ℕ, s < 8 → ∀ τ : ℂ, 0 < τ.im → n36_V u ε s τ =
      cexp (2 * π * I * n36_α ε s * τ) * qser (fun k ↦ ((coeff k (A s) : ℤ) : ℂ)) τ +
      th4 τ ^ 8 * ∑' n : ℤ, (if (40 : ℤ) ∣ 5 * s + ε + (5 * n + w0) ^ 2 then 1 else 0) *
        H5Term w0 (τ / 8) n)
    {a b d : ℤ} {C : ℕ} (hG : n36_G a b d C) (r : ℕ) (hr : r < 8) {τ : ℂ} (hτ : 0 < τ.im) :
    n36_V u ε r ((a * τ + b) / (C * τ + d)) = n36_KW a C * n36_s C d τ ^ 9 * n36_V u ε r τ := by
  have hu : u = 2 ∨ u = 4 := by rcases huw with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hC := hG.1
  have hdet := hG.2.1
  set K : ℕ → ℂ := fun j ↦ if j = 0 then n36_KW a C else
    Classical.choose (n36_W_law_shift hG hu j) with hK
  have hK0 : K 0 = n36_KW a C := by simp [hK]
  have hKj : ∀ j : ℕ, j < 8 → ∀ τ : ℂ, 0 < τ.im →
      n36_W u (((a * τ + b) / (C * τ + d) + j) / 8) =
        K j * n36_s C d τ ^ 9 * n36_W u ((τ + j) / 8) := by
    intro j _ τ hτ
    by_cases hj : j = 0
    · subst hj
      simp only [Nat.cast_zero, add_zero, hK0]
      exact n36_W_law hG u hτ
    · simp only [hK, hj, ite_false]
      exact Classical.choose_spec (n36_W_law_shift hG hu j) τ hτ
  set hol : ℕ → ℂ → ℂ := fun s ↦ if s < 8 then
    fun τ ↦ cexp (2 * π * I * n36_α ε s * τ) * qser (fun k ↦ ((coeff k (A s) : ℤ) : ℂ)) τ
    else fun _ ↦ 0 with hhol
  have hholD : ∀ s, DifferentiableOn ℂ (hol s) {τ : ℂ | 0 < τ.im} := by
    intro s
    by_cases hs : s < 8
    · simp only [hhol, hs, ite_true]
      exact ((differentiable_id.const_mul _).cexp.differentiableOn).mul
        (qser_differentiableOn (hA s hs))
    · simp only [hhol, hs, ite_false]
      exact differentiableOn_const _
  have h := n36_modes huw (fun τ ↦ (a * τ + b) / (C * τ + d))
    (fun τ hτ ↦ moeb_im_pos hC hdet hτ)
    (fun τ hτ ↦ by
      refine DifferentiableAt.differentiableWithinAt ?_
      exact (by fun_prop : DifferentiableAt ℂ (fun τ : ℂ ↦ a * τ + b) τ).div (by fun_prop)
        (den_ne_zero hC d hτ))
    (fun τ ↦ n36_s C d τ ^ 9) (n36_s_pow_differentiableOn hC d)
    (fun τ hτ ↦ n36_s_pow_ne_zero hC d hτ) K hKj hol hholD
    (fun s hs τ hτ ↦ by simp only [hhol, hs, ite_true]; exact hexp s hs τ hτ) r hr
  rw [h τ hτ, hK0]

/-! ### Auxiliary facts -/

lemma n36_sq_mod_forty (n w : ℤ) : (5 * n + w) ^ 2 % 40 = (5 * (n % 8) + w) ^ 2 % 40 := by
  have h : n % 8 + 8 * (n / 8) = n := Int.emod_add_mul_ediv n 8
  set m := n % 8
  set q := n / 8
  have e : (5 * n + w) ^ 2 = (5 * m + w) ^ 2 + 40 * (40 * q ^ 2 + 2 * q * (5 * m + w)) := by
    rw [← h]; ring
  rw [e, Int.add_mul_emod_self_left]

lemma n36_formal {F G : ℤ⟦X⟧}
    (h : ∀ k, ((coeff k (n25_hθ4 ^ 8 * F) : ℤ) : ℂ) = ((coeff k (n25_hθ4 ^ 6 * G) : ℤ) : ℂ)) :
    n25_hθ4 ^ 2 * F = G := by
  have e : n25_hθ4 ^ 6 * (n25_hθ4 ^ 2 * F) = n25_hθ4 ^ 6 * G := by
    ext k
    have := h k
    rw [Int.cast_inj] at this
    rw [← this]; ring_nf
  exact (n25_hθ4_isUnit.pow 6).mul_left_cancel e


/-! ### One identity -/

/-- **One identity from the valence step**: if the class `r` has no shadow, `V_r` and the
right-hand side `θ₄⁶·P·R` have the expansions with the same exponent `α_r ≥ 0`, and the
identity `θ₄²·Φ_r = P·R` holds modulo `q⁵⁵`, then it holds. -/
theorem n36_identity {u ε w0 : ℤ}
    (huw : (u = 2 ∧ ε = 1 ∧ w0 = 3) ∨ (u = 4 ∧ ε = -1 ∧ w0 = 1)) (Φ : ℕ → ℤ⟦X⟧)
    (hA : ∀ s < 8, PolyBdC fun k ↦ ((coeff k (n25_hθ4 ^ 8 * Φ s) : ℤ) : ℂ))
    (hexp : ∀ s : ℕ, s < 8 → ∀ τ : ℂ, 0 < τ.im → n36_V u ε s τ =
      cexp (2 * π * I * n36_α ε s * τ) * qser (fun k ↦ ((coeff k (n25_hθ4 ^ 8 * Φ s) : ℤ) : ℂ)) τ +
      th4 τ ^ 8 * ∑' n : ℤ, (if (40 : ℤ) ∣ 5 * s + ε + (5 * n + w0) ^ 2 then 1 else 0) *
        H5Term w0 (τ / 8) n)
    (r : ℕ) (hr : r < 8) (hα : 0 ≤ 5 * (r : ℤ) + ε)
    (hgood : ∀ n : ℤ, ¬ (40 : ℤ) ∣ 5 * (r : ℤ) + ε + (5 * n + w0) ^ 2)
    {R : ℂ → ℂ} (hR : R = n36_R1 ∨ R = n36_R2) (i : ℕ) (P R' : ℤ⟦X⟧)
    (hB : PolyBdC fun k ↦ ((coeff k (n25_hθ4 ^ 6 * P * R') : ℤ) : ℂ))
    (hser : ∀ τ : ℂ, 0 < τ.im → n36_RHS R i τ = cexp (2 * π * I * n36_α ε r * τ) *
      qser (fun k ↦ ((coeff k (n25_hθ4 ^ 6 * P * R') : ℤ) : ℂ)) τ)
    (hfin : n25_hEqTo 55 (n25_hθ4 ^ 2 * Φ r) (P * R')) :
    n25_hθ4 ^ 2 * Φ r = P * R' := by
  set α : ℝ := ((5 * (r : ℤ) + ε : ℤ) : ℝ) / 40 with hαdef
  have hαc : (α : ℂ) = n36_α ε r := by simp only [hαdef, n36_α]; push_cast; ring
  have hα0 : 0 ≤ α := by simp only [hαdef]; have : (0 : ℝ) ≤ ((5 * (r : ℤ) + ε : ℤ) : ℝ) := by
                          exact_mod_cast hα
                         positivity
  have hassoc : n25_hθ4 ^ 6 * (P * R') = n25_hθ4 ^ 6 * P * R' := by ring
  refine n36_formal fun k ↦ ?_
  rw [hassoc]
  refine n36_vanish_sub (V := n36_V u ε r) (R := n36_RHS R i) hα0 (hA r hr) hB
    (fun τ hτ ↦ ?_) (fun τ hτ ↦ by rw [hser τ hτ, hαc]) (fun a b d C hG ↦ ?_) (fun n hn ↦ ?_) k
  · rw [hexp r hr τ hτ, hαc]
    have h0 : ∀ n : ℤ, (if (40 : ℤ) ∣ 5 * (r : ℤ) + ε + (5 * n + w0) ^ 2 then (1 : ℂ) else 0) *
        H5Term w0 (τ / 8) n = 0 := fun n ↦ by simp [hgood n]
    simp only [h0, tsum_zero, mul_zero, add_zero]
  · refine ⟨n36_KW a C, fun τ hτ ↦ ⟨n36_V_law huw (fun s ↦ n25_hθ4 ^ 8 * Φ s) hA hexp hG r hr hτ,
      ?_⟩⟩
    rw [n36_RHS_law hG hR i hτ, n36_KW_eq_KR hG]
  · have h := n25_hEqTo_mul (n25_hEqTo_refl 55 (n25_hθ4 ^ 6)) hfin n hn
    have e : n25_hθ4 ^ 8 * Φ r = n25_hθ4 ^ 6 * (n25_hθ4 ^ 2 * Φ r) := by ring
    rw [e, h, hassoc]

/-! ### The ten identities -/

lemma n36_good_phi (r : ℕ) (hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 4 ∨ r = 5) (n : ℤ) :
    ¬ (40 : ℤ) ∣ 5 * (r : ℤ) + 1 + (5 * n + 3) ^ 2 := by
  have h := n36_sq_mod_forty n 3
  have h0 : 0 ≤ n % 8 := Int.emod_nonneg n (by norm_num)
  have h8 : n % 8 < 8 := Int.emod_lt_of_pos n (by norm_num)
  intro hd
  interval_cases hm : n % 8 <;> rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega

lemma n36_good_psi (r : ℕ) (hr : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 6 ∨ r = 7) (n : ℤ) :
    ¬ (40 : ℤ) ∣ 5 * (r : ℤ) + -1 + (5 * n + 1) ^ 2 := by
  have h := n36_sq_mod_forty n 1
  have h0 : 0 ≤ n % 8 := Int.emod_nonneg n (by norm_num)
  have h8 : n % 8 < 8 := Int.emod_lt_of_pos n (by norm_num)
  intro hd
  interval_cases hm : n % 8 <;> rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega

/-- The identities for `φ₁₀`. -/
lemma n36_phi (i r : ℕ) (hi : i ≤ 4) (hri : (r : ℤ) = n36_rφ i)
    (hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 4 ∨ r = 5)
    (hfin : n25_hEqTo 55 (n25_hθ4 ^ 2 * n25_hΦ r) (n36_fP i * n25_hR1)) :
    n25_hθ4 ^ 2 * n25_hΦ r = n36_fP i * n25_hR1 :=
  n36_identity (u := 2) (Or.inl ⟨rfl, rfl, rfl⟩) n25_hΦ (fun s hs ↦ n36_polyBd_Φ hs)
    (fun s hs τ hτ ↦ n36_V_expand_phi s hs hτ) r (by omega) (by omega) (n36_good_phi r hr)
    (Or.inl rfl) i _ _ (n36_polyBd_RHS_one i)
    (fun τ hτ ↦ by rw [n36_RHS_ser_one i hi hτ, hri]) hfin

/-- The identities for `ψ₁₀`. -/
lemma n36_psi (i r : ℕ) (hi : i ≤ 4) (hri : (r : ℤ) = n36_rψ i)
    (hr : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 6 ∨ r = 7)
    (hfin : n25_hEqTo 55 (n25_hθ4 ^ 2 * n25_hΨ r) (n36_fP i * n25_hR2)) :
    n25_hθ4 ^ 2 * n25_hΨ r = n36_fP i * n25_hR2 :=
  n36_identity (u := 4) (Or.inr ⟨rfl, rfl, rfl⟩) n25_hΨ (fun s hs ↦ n36_polyBd_Ψ hs)
    (fun s hs τ hτ ↦ by simpa only [sub_eq_add_neg] using n36_V_expand_psi s hs hτ) r
    (by omega) (by omega) (n36_good_psi r hr)
    (Or.inr rfl) i _ _ (n36_polyBd_RHS_two i)
    (fun τ hτ ↦ by rw [n36_RHS_ser_two i hi hτ, hri]) hfin

/-- **v245 Theorem 265** (`docs/addendum-v245.md` §3): the ten identities
`θ₄²·Φ₀ = θ₃²R₁`, `θ₄²·Φ₂ = 2ψ(q²)θ₃R₁`, `θ₄²·Φ₄ = 4ψ(q²)²R₁`, `θ₄²·Φ₁ = 2ψ(q)θ₃(q²)R₁`,
`θ₄²·Φ₅ = 4ψ(q)ψ(q⁴)R₁` and the same for `Ψ₂, Ψ₄, Ψ₆, Ψ₃, Ψ₇` with `R₂`, in `ℤ⟦X⟧`, without
hypotheses.
Scope: all ten identities of the theorem, in the form cleared of the denominator `θ₄²`
(`n36_theorem265_quot` gives the quotient form).
[formalises: v245 Theorem 265] -/
theorem n36_theorem265 :
    (n25_hθ4 ^ 2 * n25_hΦ 0 = n25_hθ3 ^ 2 * n25_hR1 ∧
      n25_hθ4 ^ 2 * n25_hΦ 2 = 2 * n25_hψd 2 * n25_hθ3 * n25_hR1 ∧
      n25_hθ4 ^ 2 * n25_hΦ 4 = 4 * n25_hψd 2 ^ 2 * n25_hR1 ∧
      n25_hθ4 ^ 2 * n25_hΦ 1 = 2 * n25_hψ * n25_hθ3d 2 * n25_hR1 ∧
      n25_hθ4 ^ 2 * n25_hΦ 5 = 4 * n25_hψ * n25_hψd 4 * n25_hR1) ∧
    (n25_hθ4 ^ 2 * n25_hΨ 2 = n25_hθ3 ^ 2 * n25_hR2 ∧
      n25_hθ4 ^ 2 * n25_hΨ 4 = 2 * n25_hψd 2 * n25_hθ3 * n25_hR2 ∧
      n25_hθ4 ^ 2 * n25_hΨ 6 = 4 * n25_hψd 2 ^ 2 * n25_hR2 ∧
      n25_hθ4 ^ 2 * n25_hΨ 3 = 2 * n25_hψ * n25_hθ3d 2 * n25_hR2 ∧
      n25_hθ4 ^ 2 * n25_hΨ 7 = 4 * n25_hψ * n25_hψd 4 * n25_hR2) := by
  obtain ⟨⟨c1, c2, c3, c4, c5⟩, d1, d2, d3, d4, d5⟩ := n25_hfin265
  exact ⟨⟨n36_phi 0 0 (by norm_num) rfl (by norm_num) c1,
    n36_phi 1 2 (by norm_num) rfl (by norm_num) c2,
    n36_phi 2 4 (by norm_num) rfl (by norm_num) c3,
    n36_phi 3 1 (by norm_num) rfl (by norm_num) c4,
    n36_phi 4 5 (by norm_num) rfl (by norm_num) c5⟩,
    n36_psi 0 2 (by norm_num) rfl (by norm_num) d1,
    n36_psi 1 4 (by norm_num) rfl (by norm_num) d2,
    n36_psi 2 6 (by norm_num) rfl (by norm_num) d3,
    n36_psi 3 3 (by norm_num) rfl (by norm_num) d4,
    n36_psi 4 7 (by norm_num) rfl (by norm_num) d5⟩

/-- The former hypothesis `n25_HypVal265` of `MockTheta.N25.n25_theorem265` holds (the ten
identities hold outright). -/
theorem n36_hypVal265 : n25_HypVal265 := by
  obtain ⟨⟨c1, c2, c3, c4, c5⟩, d1, d2, d3, d4, d5⟩ := n36_theorem265
  exact ⟨⟨fun _ ↦ c1, fun _ ↦ c2, fun _ ↦ c3, fun _ ↦ c4, fun _ ↦ c5⟩,
    fun _ ↦ d1, fun _ ↦ d2, fun _ ↦ d3, fun _ ↦ d4, fun _ ↦ d5⟩

/-- v245 Theorem 265 in the quotient form of the text (`U = θ₄⁻¹` in `ℤ⟦X⟧`), without
hypotheses. -/
theorem n36_theorem265_quot :
    ∃ U : ℤ⟦X⟧, n25_hθ4 * U = 1 ∧
      (n25_hΦ 0 = U ^ 2 * (n25_hθ3 ^ 2 * n25_hR1) ∧
        n25_hΦ 2 = U ^ 2 * (2 * n25_hψd 2 * n25_hθ3 * n25_hR1) ∧
        n25_hΦ 4 = U ^ 2 * (4 * n25_hψd 2 ^ 2 * n25_hR1) ∧
        n25_hΦ 1 = U ^ 2 * (2 * n25_hψ * n25_hθ3d 2 * n25_hR1) ∧
        n25_hΦ 5 = U ^ 2 * (4 * n25_hψ * n25_hψd 4 * n25_hR1)) ∧
      (n25_hΨ 2 = U ^ 2 * (n25_hθ3 ^ 2 * n25_hR2) ∧
        n25_hΨ 4 = U ^ 2 * (2 * n25_hψd 2 * n25_hθ3 * n25_hR2) ∧
        n25_hΨ 6 = U ^ 2 * (4 * n25_hψd 2 ^ 2 * n25_hR2) ∧
        n25_hΨ 3 = U ^ 2 * (2 * n25_hψ * n25_hθ3d 2 * n25_hR2) ∧
        n25_hΨ 7 = U ^ 2 * (4 * n25_hψ * n25_hψd 4 * n25_hR2)) :=
  n25_htheorem265_quot n36_hypVal265

end MockTheta.N36
