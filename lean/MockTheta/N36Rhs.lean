module

public import MockTheta.N36Defs
public import MockTheta.N35Step
public import QSeries.Modular.QSeriesBounds
import Mathlib.Tactic

/-!
# The right-hand sides `θ₄⁶·P_i·R` of the valence step as `q`-series

`docs/addendum-v245.md` §3. With the formal theta products `n36_fP i` of
`MockTheta.N25.n25_theorem265` (`θ₃²`, `2ψ(q²)θ₃`, `4ψ(q²)²`, `2ψ(q)θ₃(q²)`, `4ψ(q)ψ(q⁴)`) and the
residues `n36_rφ i = 0, 2, 4, 1, 5`, `n36_rψ i = 2, 4, 6, 3, 7`:

* `n36_Ser F α A`: "`F(τ) = e(ατ)·Σ_k A[k]qᵏ` on `ℍ`, with polynomially bounded coefficients";
  it is stable under products (`n36_Ser.mul`, Cauchy product) and powers (`n36_Ser.pow`);
* the factors: `θ₃`, `θ₄`, `θ₃(2τ)` (exponent `0`), `θ₂(τ) = θ₃(τ/4) − θ₃(τ)`,
  `θ₂(τ/2)`, `θ₂(2τ)` (exponents `1/4`, `1/8`, `1/2`, coefficients `2ψ(q²)`, `2ψ(q)`,
  `2ψ(q⁴)`: the odd `k` of `Σ e(τk²/4)`, `k²/4 = j(j + 1) + 1/4`), and
  `q^{1/40}R₁ = θ_{20,−1} − θ_{20,9}`, `q^{9/40}R₂ = θ_{20,−3} − θ_{20,7}` (the theta series
  `Σ_r (−1)^r q^{(10r − 1)²/40}`, `Σ_r (−1)^r q^{(10r − 3)²/40}`, split by the parity of `r`);
* `n36_RHS_ser_one`, `n36_RHS_ser_two`: `θ₄⁶·P_i·q^{1/40}R₁ = e(α_{1, rφ_i}τ)·Σ_k c_k qᵏ` with
  `c = θ₄⁶·fP_i·R₁`, and likewise with `R₂`, `α_{−1, rψ_i}`; `n36_polyBd_RHS_one`, `_two`: the
  coefficients are polynomially bounded.
-/

@[expose] public section

noncomputable section

open Complex PowerSeries QSeries.Indefinite QSeries.Modular MockTheta.N25 MockTheta.N32
open scoped Real

namespace MockTheta.N36

/-! ### The formal theta products and the residues -/

/-- The formal theta products of `n25_theorem265`: `θ₃²`, `2ψ(q²)θ₃`, `4ψ(q²)²`,
`2ψ(q)θ₃(q²)`, `4ψ(q)ψ(q⁴)`. -/
def n36_fP : ℕ → ℤ⟦X⟧
  | 0 => n25_hθ3 ^ 2
  | 1 => 2 * n25_hψd 2 * n25_hθ3
  | 2 => 4 * n25_hψd 2 ^ 2
  | 3 => 2 * n25_hψ * n25_hθ3d 2
  | _ => 4 * n25_hψ * n25_hψd 4

/-- The residues `r = 0, 2, 4, 1, 5` of the components `Φ_r` (`5` for `i ≥ 4`). -/
def n36_rφ : ℕ → ℤ
  | 0 => 0
  | 1 => 2
  | 2 => 4
  | 3 => 1
  | _ => 5

/-- The residues `r = 2, 4, 6, 3, 7` of the components `Ψ_r` (`7` for `i ≥ 4`). -/
def n36_rψ : ℕ → ℤ
  | 0 => 2
  | 1 => 4
  | 2 => 6
  | 3 => 3
  | _ => 7

/-! ### `q`-series with an exponent -/

/-- `F(τ) = e(ατ)·Σ_k A[k]qᵏ` on `ℍ`, with polynomially bounded coefficients. -/
def n36_Ser (F : ℂ → ℂ) (α : ℂ) (A : ℤ⟦X⟧) : Prop :=
  PolyBdC (fun k ↦ ((coeff k A : ℤ) : ℂ)) ∧
    ∀ τ : ℂ, 0 < τ.im → F τ = cexp (2 * π * I * α * τ) * qser (fun k ↦ ((coeff k A : ℤ) : ℂ)) τ

/-- `PolyBdC` of an integer sequence is `n32_PolyBd`. -/
theorem n36_polyBd_of {a : ℕ → ℤ} (h : PolyBdC fun k ↦ (a k : ℂ)) : n32_PolyBd a := by
  obtain ⟨K, D, h⟩ := h
  exact ⟨K, D, fun n ↦ by have := h n; rwa [Complex.norm_intCast] at this⟩

/-- `n32_PolyBd` of an integer sequence is `PolyBdC`. -/
theorem n36_polyBdC_of {a : ℕ → ℤ} (h : n32_PolyBd a) : PolyBdC fun k ↦ (a k : ℂ) := by
  obtain ⟨K, D, h⟩ := h
  exact ⟨K, D, fun n ↦ by rw [Complex.norm_intCast]; exact h n⟩

/-- The coefficients of a product as a Cauchy product over `range`. -/
theorem n36_coeff_mul (A B : ℤ⟦X⟧) (n : ℕ) :
    coeff n (A * B) = n25_conv (fun k ↦ coeff k A) (fun k ↦ coeff k B) n := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

/-- Change of the exponent and of the series along equalities. -/
theorem n36_Ser.congr {F G : ℂ → ℂ} {α β : ℂ} {A B : ℤ⟦X⟧} (h : n36_Ser F α A)
    (hFG : ∀ τ : ℂ, 0 < τ.im → F τ = G τ) (hαβ : α = β) (hAB : A = B) : n36_Ser G β B := by
  subst hαβ hAB
  exact ⟨h.1, fun τ hτ ↦ (hFG τ hτ).symm.trans (h.2 τ hτ)⟩

/-- Products. -/
theorem n36_Ser.mul {F G : ℂ → ℂ} {α β : ℂ} {A B : ℤ⟦X⟧} (hF : n36_Ser F α A)
    (hG : n36_Ser G β B) : n36_Ser (fun τ ↦ F τ * G τ) (α + β) (A * B) := by
  have hc : (fun k ↦ ((coeff k (A * B) : ℤ) : ℂ)) = fun n ↦ ∑ i ∈ Finset.range (n + 1),
      ((coeff i A : ℤ) : ℂ) * ((coeff (n - i) B : ℤ) : ℂ) := by
    funext n
    rw [n36_coeff_mul, n25_conv]
    push_cast
    rfl
  refine ⟨hc ▸ polyBdC_conv hF.1 hG.1, fun τ hτ ↦ ?_⟩
  change F τ * G τ = _
  rw [hF.2 τ hτ, hG.2 τ hτ]
  have h := (n32_cauchy (n36_polyBd_of hF.1) (n36_polyBd_of hG.1) τ hτ).2
  have e : qser (fun k ↦ ((coeff k (A * B) : ℤ) : ℂ)) τ =
      qser (fun k ↦ ((coeff k A : ℤ) : ℂ)) τ * qser (fun k ↦ ((coeff k B : ℤ) : ℂ)) τ := by
    simp only [qser]
    rw [h]
    simp only [n36_coeff_mul]
  rw [e, show 2 * π * I * (α + β) * τ = 2 * π * I * α * τ + 2 * π * I * β * τ by ring,
    Complex.exp_add]
  ring

/-- The constant `1`. -/
theorem n36_Ser.one : n36_Ser (fun _ ↦ 1) 0 1 := by
  have hc : (fun k ↦ ((coeff k (1 : ℤ⟦X⟧) : ℤ) : ℂ)) = fun k ↦ if k = 0 then 1 else 0 := by
    funext k
    rw [coeff_one]
    split_ifs <;> simp
  refine ⟨⟨1, 0, fun n ↦ ?_⟩, fun τ _ ↦ ?_⟩
  · rw [hc]
    dsimp only
    split_ifs <;> simp
  · rw [hc, qser, tsum_eq_single 0 (fun n hn ↦ by simp [hn])]
    simp

/-- Powers. -/
theorem n36_Ser.pow {F : ℂ → ℂ} {α : ℂ} {A : ℤ⟦X⟧} (hF : n36_Ser F α A) (n : ℕ) :
    n36_Ser (fun τ ↦ F τ ^ n) (n * α) (A ^ n) := by
  induction n with
  | zero => exact n36_Ser.one.congr (fun τ _ ↦ by simp) (by simp) (by simp)
  | succ n ih =>
    exact (ih.mul hF).congr (fun τ _ ↦ by rw [pow_succ]) (by push_cast; ring) (by rw [pow_succ])

/-! ### Tools for theta series -/

/-- Grouping a series `Σ_k w(k)q^{e(k)}` by the exponent: the coefficient of `qⁿ` is the sum
of the `w(k)` over the fibre `e(k) = n`, which lies in the finite set `S n`. -/
theorem n36_tsum_fiber {β : Type*} (w : β → ℂ) (e : β → ℕ) (S : ℕ → Finset β) (c : ℕ → ℂ)
    (hS : ∀ k, k ∈ S (e k)) (hc : ∀ n, c n = ∑ k ∈ S n, if e k = n then w k else 0) {τ : ℂ}
    (hs : Summable fun k ↦ w k * cexp (2 * π * I * τ * (e k : ℂ))) :
    ∑' k, w k * cexp (2 * π * I * τ * (e k : ℂ)) =
      ∑' n : ℕ, c n * cexp (2 * π * I * τ * (n : ℂ)) := by
  classical
  refine (hs.hasSum.tsum_fiberwise e).tsum_eq.symm.trans (tsum_congr fun n ↦ ?_)
  rw [tsum_subtype (e ⁻¹' {n}) (fun k ↦ w k * cexp (2 * π * I * τ * (e k : ℂ))),
    tsum_eq_sum (s := S n), hc, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff]
    split_ifs with h
    · rw [h]
    · rw [zero_mul]
  · intro k hk
    rw [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, ite_eq_right]
    rintro rfl
    exact hk (hS k)

/-- Splitting a series over `ℤ` by parity. -/
theorem n36_hasSum_int_even_odd {f : ℤ → ℂ} {a b : ℂ} (he : HasSum (fun n : ℤ ↦ f (2 * n)) a)
    (ho : HasSum (fun n : ℤ ↦ f (2 * n + 1)) b) : HasSum f (a + b) := by
  have h2 : Function.Injective fun n : ℤ ↦ 2 * n := fun x y h ↦ by simpa using h
  have h3 : Function.Injective fun n : ℤ ↦ 2 * n + 1 := fun x y h ↦ by simpa using h
  refine (h2.hasSum_range_iff.2 he).add_isCompl ?_ (h3.hasSum_range_iff.2 ho)
  have e1 : Set.range (fun n : ℤ ↦ 2 * n) = {n | Even n} := by
    ext x
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n, by ring⟩
    · rintro ⟨r, rfl⟩
      exact ⟨r, by ring⟩
  have e2 : Set.range (fun n : ℤ ↦ 2 * n + 1) = {n | Odd n} := by
    ext x
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨r, rfl⟩
      exact ⟨r, rfl⟩
  rw [e1, e2]
  exact Int.isCompl_even_odd

/-- Dilation: `Σ_n a(n)e(dσn) = Σ_m (a dilated by d)(m)e(σm)`. -/
theorem n36_tsum_dil (a : ℕ → ℤ) {d : ℕ} (hd : 0 < d) (σ : ℂ) :
    ∑' n : ℕ, (a n : ℂ) * cexp (2 * π * I * ((d : ℂ) * σ) * (n : ℂ)) =
      ∑' m : ℕ, (n25_hdil d a m : ℂ) * cexp (2 * π * I * σ * (m : ℂ)) := by
  have hg : Function.Injective fun n : ℕ ↦ d * n := fun x y h ↦ by
    simpa [hd.ne'] using h
  rw [← hg.tsum_eq (f := fun m : ℕ ↦ (n25_hdil d a m : ℂ) * cexp (2 * π * I * σ * (m : ℂ)))]
  · refine tsum_congr fun n ↦ ?_
    simp only [n25_hdil, dvd_mul_right, ite_true, Nat.mul_div_cancel_left n hd]
    push_cast
    ring_nf
  · intro m hm
    by_contra hc
    apply hm
    have h : ¬ d ∣ m := by
      rintro ⟨k, rfl⟩
      exact hc ⟨k, rfl⟩
    simp [n25_hdil, h]

/-- Dilation keeps polynomial bounds. -/
theorem n36_polyBd_hdil {a : ℕ → ℤ} (h : n32_PolyBd a) (d : ℕ) :
    n32_PolyBd (n25_hdil d a) := by
  obtain ⟨K, D, h⟩ := h
  have hK : 0 ≤ K := by simpa using (abs_nonneg _).trans (h 0)
  refine ⟨K, D, fun n ↦ ?_⟩
  simp only [n25_hdil]
  split_ifs
  · refine (h _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hK)
    have : ((n / d : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n d
    linarith
  · simp only [Int.cast_zero, abs_zero]
    positivity

/-- `|Σ_{x ∈ s} [p x]·v(x)| ≤ #s` for `|v| ≤ 1`. -/
theorem n36_abs_sum_ite_le {γ : Type*} (s : Finset γ) (p : γ → Prop) [DecidablePred p]
    (v : γ → ℤ) (hv : ∀ x, |v x| ≤ 1) : |∑ x ∈ s, if p x then v x else 0| ≤ s.card := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ x ∈ s, |if p x then v x else 0| ≤ ∑ _x ∈ s, (1 : ℤ) := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        split_ifs
        · exact hv x
        · simp
    _ = s.card := by simp

/-- `|ψ(q)[n]| ≤ n + 1`. -/
theorem n36_polyBd_psi : n32_PolyBd n25_hpsic := by
  refine ⟨1, 1, fun n ↦ ?_⟩
  have h := n36_abs_sum_ite_le (Finset.range (n + 1)) (fun j ↦ j * (j + 1) = 2 * n)
    (fun _ ↦ 1) (fun _ ↦ by simp)
  rw [Finset.card_range] at h
  have h1 : |n25_hpsic n| ≤ ((n + 1 : ℕ) : ℤ) := h
  have h' : |(n25_hpsic n : ℝ)| ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at h'
  linarith

/-- `coeff k (2·A) = 2·coeff k A`. -/
theorem n36_coeff_two (A : ℤ⟦X⟧) (k : ℕ) : coeff k (2 * A) = 2 * coeff k A := by
  rw [show (2 : ℤ⟦X⟧) = C (2 : ℤ) from (map_ofNat C 2).symm, coeff_C_mul]

/-- `Σ_k (2·mk a)[k]qᵏ = 2·Σ_k a(k)qᵏ`, with polynomially bounded coefficients. -/
theorem n36_qser_two {a : ℕ → ℤ} (ha : n32_PolyBd a) :
    PolyBdC (fun k ↦ ((coeff k (2 * PowerSeries.mk a) : ℤ) : ℂ)) ∧ ∀ τ : ℂ,
      qser (fun k ↦ ((coeff k (2 * PowerSeries.mk a) : ℤ) : ℂ)) τ =
        2 * ∑' n : ℕ, (a n : ℂ) * cexp (2 * π * I * τ * (n : ℂ)) := by
  have hc : (fun k ↦ ((coeff k (2 * PowerSeries.mk a) : ℤ) : ℂ)) = fun k ↦ 2 * (a k : ℂ) := by
    funext k
    rw [n36_coeff_two, coeff_mk]
    push_cast
    rfl
  refine ⟨?_, fun τ ↦ ?_⟩
  · obtain ⟨K, D, h⟩ := n36_polyBdC_of ha
    refine ⟨2 * K, D, fun n ↦ ?_⟩
    rw [hc, norm_mul, mul_assoc]
    simp only [Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (h n) (by norm_num)
  · rw [hc, qser, ← tsum_mul_left]
    exact tsum_congr fun n ↦ by ring

/-! ### The factors -/

/-- `θ₃ = Σ_k θ₃[k]qᵏ`. -/
theorem n36_ser_th3 : n36_Ser th3 0 n25_hθ3 := by
  refine ⟨by simpa [n25_hθ3, coeff_mk] using n36_polyBdC_of n32_polyBd_θ3c, fun τ hτ ↦ ?_⟩
  rw [n32_th3_nat τ hτ]
  simp [qser, n25_hθ3, coeff_mk]

/-- `θ₄ = Σ_k θ₄[k]qᵏ`. -/
theorem n36_ser_th4 : n36_Ser th4 0 n25_hθ4 := by
  refine ⟨by simpa [n25_hθ4, coeff_mk] using n36_polyBdC_of n32_polyBd_θ4c, fun τ hτ ↦ ?_⟩
  rw [n32_th4_nat τ hτ]
  simp [qser, n25_hθ4, coeff_mk]

/-- `θ₃(2τ) = Σ_k θ₃(q²)[k]qᵏ`. -/
theorem n36_ser_th3_two : n36_Ser (fun τ ↦ th3 (2 * τ)) 0 (n25_hθ3d 2) := by
  refine ⟨by simpa [n25_hθ3d, coeff_mk] using
    n36_polyBdC_of (n36_polyBd_hdil n32_polyBd_θ3c 2), fun τ hτ ↦ ?_⟩
  have h2 : 0 < (2 * τ).im := by simp; linarith
  have hd := n36_tsum_dil n25_θ3c two_pos τ
  push_cast at hd
  change th3 (2 * τ) = _
  rw [n32_th3_nat _ h2, hd]
  simp [qser, n25_hθ3d, coeff_mk]

/-- `θ₂(σ) = θ₃(σ/4) − θ₃(σ) = e(σ/4)·2·Σ_n ψ(q)[n]·e(2σn)`: the odd `k = 2j + 1` of
`Σ_k e(σk²/4)`, with `k²/4 = j(j + 1) + 1/4`; `j` and `−1 − j` give the same term. -/
theorem n36_th2_eq {σ : ℂ} (hσ : 0 < σ.im) :
    n36_th2 σ = cexp (2 * π * I * (1 / 4) * σ) *
      (2 * ∑' n : ℕ, (n25_hpsic n : ℂ) * cexp (2 * π * I * (2 * σ) * (n : ℂ))) := by
  have h4 : 0 < (σ / 4).im := by simp; linarith
  set f : ℤ → ℂ := fun k ↦ cexp (2 * π * I * (σ / 4) * (k : ℂ) ^ 2) with hf
  have hfs : Summable f := (summable_norm_th3Term (σ / 4) h4).of_norm
  have he : HasSum (fun n : ℤ ↦ f (2 * n)) (th3 σ) := by
    have : (fun n : ℤ ↦ f (2 * n)) = th3Term σ := by
      funext n
      simp only [hf, th3Term]
      push_cast
      ring_nf
    rw [this]
    exact (summable_norm_th3Term σ hσ).of_norm.hasSum
  have hinj : Function.Injective fun n : ℤ ↦ 2 * n + 1 := fun x y h ↦ by simpa using h
  have ho : HasSum (fun n : ℤ ↦ f (2 * n + 1)) (∑' n : ℤ, f (2 * n + 1)) :=
    (hfs.comp_injective hinj).hasSum
  have hsplit := (n36_hasSum_int_even_odd he ho).unique hfs.hasSum
  have h2 : n36_th2 σ = ∑' n : ℤ, f (2 * n + 1) := by
    rw [n36_th2, show th3 (σ / 4) = ∑' k, f k from rfl, ← hsplit]
    ring
  set c := cexp (2 * π * I * (1 / 4) * σ) with hc
  set g : ℤ → ℂ := fun n ↦ cexp (2 * π * I * σ * ((n : ℂ) * (n + 1))) with hg
  have hfg : ∀ n : ℤ, f (2 * n + 1) = c * g n := by
    intro n
    simp only [hf, hc, hg]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hc0 : c ≠ 0 := Complex.exp_ne_zero _
  have hgs : Summable g := by
    refine (ho.summable.mul_left c⁻¹).congr fun n ↦ ?_
    rw [hfg, inv_mul_cancel_left₀ hc0]
  have hgneg : ∀ n : ℕ, g (-((n : ℤ) + 1)) = g n := by
    intro n
    simp only [hg]
    congr 1
    push_cast
    ring
  have hgnat : Summable fun n : ℕ ↦ g n := hgs.comp_injective Nat.cast_injective
  have hgZ : ∑' n : ℤ, g n = 2 * ∑' n : ℕ, g n := by
    rw [tsum_of_nat_of_neg_add_one hgnat (hgnat.congr fun n ↦ (hgneg n).symm)]
    simp only [hgneg]
    ring
  have hT : ∀ j : ℕ, g j = 1 * cexp (2 * π * I * (2 * σ) * ((j * (j + 1) / 2 : ℕ) : ℂ)) := by
    intro j
    have h := Nat.div_mul_cancel (Nat.even_mul_succ_self j).two_dvd
    have h' : ((j * (j + 1) / 2 : ℕ) : ℂ) * 2 = (j : ℂ) * (j + 1) := by exact_mod_cast h
    simp only [hg, one_mul]
    congr 1
    push_cast
    linear_combination (-(2 * π * I * σ)) * h'
  have hfib := n36_tsum_fiber (fun _ ↦ 1) (fun j ↦ j * (j + 1) / 2)
    (fun n ↦ Finset.range (n + 1)) (fun n ↦ (n25_hpsic n : ℂ)) (fun j ↦ ?_) (fun n ↦ ?_)
    (τ := 2 * σ) (hgnat.congr hT)
  · rw [h2, tsum_congr hfg, tsum_mul_left, hgZ, tsum_congr hT, hfib]
  · rw [Finset.mem_range]
    have := (Nat.even_mul_succ_self j).two_dvd
    have : j ≤ j * j := Nat.le_mul_self j
    have : j * (j + 1) = j * j + j := by ring
    omega
  · simp only [n25_hpsic]
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have : j * (j + 1) / 2 = n ↔ j * (j + 1) = 2 * n := by
      have := (Nat.even_mul_succ_self j).two_dvd
      generalize j * (j + 1) = m at *
      omega
    simp only [this]

/-- `θ₂(τ/2) = e(τ/8)·Σ_k 2ψ(q)[k]qᵏ`. -/
theorem n36_ser_th2_half : n36_Ser (fun τ ↦ n36_th2 (τ / 2)) (1 / 8) (2 * n25_hψ) := by
  obtain ⟨hb, hq⟩ := n36_qser_two n36_polyBd_psi
  refine ⟨hb, fun τ hτ ↦ ?_⟩
  have h2 : 0 < (τ / 2).im := by simp; linarith
  change n36_th2 (τ / 2) = _
  unfold n25_hψ
  rw [n36_th2_eq h2, hq, show 2 * (τ / 2) = τ by ring,
    show 2 * π * I * (1 / 4) * (τ / 2) = 2 * π * I * (1 / 8) * τ by ring]

/-- `θ₂(τ) = e(τ/4)·Σ_k 2ψ(q²)[k]qᵏ`. -/
theorem n36_ser_th2 : n36_Ser n36_th2 (1 / 4) (2 * n25_hψd 2) := by
  obtain ⟨hb, hq⟩ := n36_qser_two (n36_polyBd_hdil n36_polyBd_psi 2)
  refine ⟨hb, fun τ hτ ↦ ?_⟩
  have hd := n36_tsum_dil n25_hpsic two_pos τ
  push_cast at hd
  unfold n25_hψd
  rw [n36_th2_eq hτ, hq, hd]

/-- `θ₂(2τ) = e(τ/2)·Σ_k 2ψ(q⁴)[k]qᵏ`. -/
theorem n36_ser_th2_two : n36_Ser (fun τ ↦ n36_th2 (2 * τ)) (1 / 2) (2 * n25_hψd 4) := by
  obtain ⟨hb, hq⟩ := n36_qser_two (n36_polyBd_hdil n36_polyBd_psi 4)
  refine ⟨hb, fun τ hτ ↦ ?_⟩
  have h2 : 0 < (2 * τ).im := by simp; linarith
  have hd := n36_tsum_dil n25_hpsic (d := 4) (by norm_num) τ
  push_cast at hd
  change n36_th2 (2 * τ) = _
  unfold n25_hψd
  rw [n36_th2_eq h2, hq, show 2 * (2 * τ) = 4 * τ by ring, hd,
    show 2 * π * I * (1 / 4) * (2 * τ) = 2 * π * I * (1 / 2) * τ by ring]

/-- `r(5r − b)` is even and nonnegative for odd `0 ≤ b ≤ 3`, so `⌊r(5r − b)/2⌋₊·2 = r(5r − b)`. -/
theorem n36_eR_cast (b r : ℤ) (hb0 : 0 ≤ b) (hb : b ≤ 3) (hodd : Odd b) :
    (((r * (5 * r - b) / 2).toNat : ℕ) : ℤ) * 2 = r * (5 * r - b) := by
  have h2 : 2 ∣ r * (5 * r - b) := by
    obtain ⟨t, rfl⟩ := hodd
    rcases Int.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (5 * (m + m) - (2 * t + 1)), by ring⟩
    · exact ⟨(2 * m + 1) * (5 * m + 2 - t), by ring⟩
  have h0 : 0 ≤ r * (5 * r - b) := by
    rcases le_or_gt r 0 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos h (by linarith)
    · have : 1 ≤ r := h
      exact mul_nonneg h.le (by linarith)
  generalize r * (5 * r - b) = x at *
  omega

/-- The coefficients `Σ_{r(5r − b) = 2n} (−1)^r` are bounded by `2n + 1`. -/
theorem n36_polyBd_R (b : ℤ) (c : ℕ → ℤ)
    (hc : ∀ n, c n = ∑ r ∈ Finset.Icc (-(n : ℤ)) n,
      if r * (5 * r - b) = 2 * n then (-1) ^ r.natAbs else 0) :
    PolyBdC fun k ↦ ((coeff k (PowerSeries.mk c) : ℤ) : ℂ) := by
  refine ⟨2, 1, fun n ↦ ?_⟩
  have h := n36_abs_sum_ite_le (Finset.Icc (-(n : ℤ)) n)
    (fun r ↦ r * (5 * r - b) = 2 * n) (fun r ↦ (-1) ^ r.natAbs) (fun _ ↦ by simp)
  rw [Int.card_Icc, ← hc] at h
  have h1 : |c n| ≤ 2 * (n : ℤ) + 1 := by
    have : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
    rw [this] at h
    exact_mod_cast h
  have h' : |(c n : ℝ)| ≤ 2 * (n : ℝ) + 1 := by exact_mod_cast h1
  simp only [coeff_mk, Complex.norm_intCast]
  linarith

/-- `|r| ≤ r(5r − b)/2` for `0 ≤ b ≤ 3`: the box `Icc (−n) n` contains the fibre. -/
theorem n36_R_box (b r : ℤ) (hb0 : 0 ≤ b) (hb : b ≤ 3) (hodd : Odd b) :
    r ∈ Finset.Icc (-(((r * (5 * r - b) / 2).toNat : ℕ) : ℤ))
      (((r * (5 * r - b) / 2).toNat : ℕ) : ℤ) := by
  have h := n36_eR_cast b r hb0 hb hodd
  rw [Finset.mem_Icc]
  generalize (((r * (5 * r - b) / 2).toNat : ℕ) : ℤ) = x at h ⊢
  have key : 2 * |r| ≤ r * (5 * r - b) := by
    rcases lt_trichotomy r 0 with h0 | rfl | h0
    · rw [abs_of_neg h0]
      nlinarith
    · simp
    · rw [abs_of_pos h0]
      have : 1 ≤ r := h0
      nlinarith
  have : |r| ≤ x := by linarith
  exact ⟨by linarith [neg_abs_le r], by linarith [le_abs_self r]⟩

/-- `e(b²τ/40)·e(τ·r(5r − b)/2) = e(τ(10r − b)²/40)`. -/
theorem n36_R_key (b r : ℤ) (hb0 : 0 ≤ b) (hb : b ≤ 3) (hodd : Odd b) (τ : ℂ) :
    cexp (2 * π * I * ((b : ℂ) ^ 2 / 40) * τ) *
        cexp (2 * π * I * τ * (((r * (5 * r - b) / 2).toNat : ℕ) : ℂ)) =
      cexp (π * I * (((10 * r - b : ℤ)) : ℂ) ^ 2 * τ / 20) := by
  have hEc : (((r * (5 * r - b) / 2).toNat : ℕ) : ℂ) = (r : ℂ) * (5 * r - b) / 2 := by
    rw [eq_div_iff two_ne_zero]
    exact_mod_cast n36_eR_cast b r hb0 hb hodd
  rw [← Complex.exp_add, hEc]
  congr 1
  push_cast
  ring

/-- The coefficient of `qⁿ` as a fibre sum. -/
theorem n36_R_coeff (b : ℤ) (hb0 : 0 ≤ b) (hb : b ≤ 3) (hodd : Odd b) (c : ℕ → ℤ)
    (hc : ∀ n, c n = ∑ r ∈ Finset.Icc (-(n : ℤ)) n,
      if r * (5 * r - b) = 2 * n then (-1) ^ r.natAbs else 0) (n : ℕ) :
    (c n : ℂ) = ∑ r ∈ Finset.Icc (-(n : ℤ)) n,
      if (r * (5 * r - b) / 2).toNat = n then (-1 : ℂ) ^ r.natAbs else 0 := by
  rw [hc n]
  push_cast
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have : (r * (5 * r - b) / 2).toNat = n ↔ r * (5 * r - b) = 2 * n := by
    have h := n36_eR_cast b r hb0 hb hodd
    generalize (r * (5 * r - b) / 2).toNat = x at h ⊢
    omega
  simp only [this]

/-- `θ_{20,−b} − θ_{20,10−b} = e(b²τ/40)·Σ_n c(n)qⁿ` with
`c(n) = Σ_{r(5r − b) = 2n} (−1)^r` (odd `0 ≤ b ≤ 3`): both are `Σ_r (−1)^r e(τ(10r − b)²/40)`,
`r = 2n` giving `20n − b` and `r = 2n + 1` giving `20n + 10 − b`, and
`(10r − b)²/40 = r(5r − b)/2 + b²/40`. -/
theorem n36_ser_R (b : ℤ) (hb0 : 0 ≤ b) (hb : b ≤ 3) (hodd : Odd b) (c : ℕ → ℤ)
    (hc : ∀ n, c n = ∑ r ∈ Finset.Icc (-(n : ℤ)) n,
      if r * (5 * r - b) = 2 * n then (-1) ^ r.natAbs else 0) :
    n36_Ser (fun τ ↦ thetaRes 20 (-b) τ - thetaRes 20 (10 - b) τ) ((b : ℂ) ^ 2 / 40)
      (PowerSeries.mk c) := by
  refine ⟨n36_polyBd_R b c hc, fun τ hτ ↦ ?_⟩
  set E : ℤ → ℕ := fun r ↦ (r * (5 * r - b) / 2).toNat with hE
  set C0 := cexp (2 * π * I * ((b : ℂ) ^ 2 / 40) * τ) with hC0
  set w : ℤ → ℂ := fun r ↦ (-1 : ℂ) ^ r.natAbs with hw
  have key : ∀ r : ℤ, C0 * cexp (2 * π * I * τ * (E r : ℂ)) =
      cexp (π * I * (((10 * r - b : ℤ)) : ℂ) ^ 2 * τ / 20) :=
    fun r ↦ n36_R_key b r hb0 hb hodd τ
  have hev : HasSum (fun n : ℤ ↦ C0 * (w (2 * n) * cexp (2 * π * I * τ * (E (2 * n) : ℂ))))
      (thetaRes 20 (-b) τ) := by
    refine (hasSum_thetaRes (K := 20) (by norm_num) (-b) hτ).congr_fun fun n ↦ ?_
    have : w (2 * n) = 1 := by simp [hw, Int.natAbs_mul]
    rw [this, one_mul, key]
    exact congrArg cexp (by push_cast; ring)
  have hod : HasSum (fun n : ℤ ↦ C0 * (w (2 * n + 1) *
      cexp (2 * π * I * τ * (E (2 * n + 1) : ℂ)))) (-thetaRes 20 (10 - b) τ) := by
    refine (hasSum_thetaRes (K := 20) (by norm_num) (10 - b) hτ).neg.congr_fun fun n ↦ ?_
    have : w (2 * n + 1) = -1 := by
      simp only [hw]
      exact (Int.natAbs_odd.2 ⟨n, rfl⟩).neg_one_pow
    rw [this, neg_one_mul, mul_neg, key]
    exact congrArg (fun z ↦ -cexp z) (by push_cast; ring)
  have hall := n36_hasSum_int_even_odd
    (f := fun r ↦ C0 * (w r * cexp (2 * π * I * τ * (E r : ℂ)))) hev hod
  have hs : Summable fun r ↦ w r * cexp (2 * π * I * τ * (E r : ℂ)) := by
    refine (hall.summable.mul_left C0⁻¹).congr fun r ↦ ?_
    rw [inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]
  have hfib := n36_tsum_fiber w E (fun n ↦ Finset.Icc (-(n : ℤ)) n) (fun n ↦ (c n : ℂ))
    (fun r ↦ n36_R_box b r hb0 hb hodd) (n36_R_coeff b hb0 hb hodd c hc) hs
  change thetaRes 20 (-b) τ - thetaRes 20 (10 - b) τ = _
  rw [sub_eq_add_neg, ← hall.tsum_eq, tsum_mul_left, hfib]
  simp only [qser, coeff_mk]

/-- `q^{1/40}R₁ = θ_{20,−1} − θ_{20,9} = e(τ/40)·Σ_k R₁[k]qᵏ`. -/
theorem n36_ser_R1 : n36_Ser n36_R1 (1 / 40) n25_hR1 :=
  (n36_ser_R 1 (by norm_num) (by norm_num) odd_one n25_hR1c (fun _ ↦ rfl)).congr
    (fun τ _ ↦ by norm_num [n36_R1]) (by norm_num) rfl

/-- `q^{9/40}R₂ = θ_{20,−3} − θ_{20,7} = e(9τ/40)·Σ_k R₂[k]qᵏ`. -/
theorem n36_ser_R2 : n36_Ser n36_R2 (9 / 40) n25_hR2 :=
  (n36_ser_R 3 (by norm_num) (by norm_num) ⟨1, by norm_num⟩ n25_hR2c (fun _ ↦ rfl)).congr
    (fun τ _ ↦ by norm_num [n36_R2]) (by norm_num) rfl

/-! ### The right-hand sides -/

/-- `P_i = e(5rφ_i·τ/40)·Σ_k fP_i[k]qᵏ` (exponents `0, 1/4, 1/2, 1/8, 5/8`). -/
theorem n36_ser_P (i : ℕ) : n36_Ser (n36_P i) (5 * (n36_rφ i : ℂ) / 40) (n36_fP i) := by
  rcases i with _ | _ | _ | _ | i
  · exact (n36_ser_th3.pow 2).congr (fun τ _ ↦ rfl) (by simp [n36_rφ]) rfl
  · exact (n36_ser_th2.mul n36_ser_th3).congr (fun τ _ ↦ rfl) (by norm_num [n36_rφ]) rfl
  · exact (n36_ser_th2.pow 2).congr (fun τ _ ↦ rfl) (by norm_num [n36_rφ])
      (by simp only [n36_fP]; ring)
  · exact (n36_ser_th2_half.mul n36_ser_th3_two).congr (fun τ _ ↦ rfl) (by norm_num [n36_rφ])
      rfl
  · exact (n36_ser_th2_half.mul n36_ser_th2_two).congr (fun τ _ ↦ rfl) (by norm_num [n36_rφ])
      (by simp only [n36_fP]; ring)

/-- `rψ_i = rφ_i + 2`. -/
theorem n36_rψ_eq (i : ℕ) : n36_rψ i = n36_rφ i + 2 := by
  rcases i with _ | _ | _ | _ | i <;> rfl

/-- `θ₄⁶·P_i·q^{1/40}R₁ = e(α_{1, rφ_i}τ)·Σ_k (θ₄⁶·fP_i·R₁)[k]qᵏ`, for every `i`. -/
theorem n36_Ser_RHS_one (i : ℕ) :
    n36_Ser (n36_RHS n36_R1 i) (n36_α 1 (n36_rφ i)) (n25_hθ4 ^ 6 * n36_fP i * n25_hR1) :=
  (((n36_ser_th4.pow 6).mul (n36_ser_P i)).mul n36_ser_R1).congr (fun τ _ ↦ rfl)
    (by simp only [n36_α]; push_cast; ring) rfl

/-- `θ₄⁶·P_i·q^{9/40}R₂ = e(α_{−1, rψ_i}τ)·Σ_k (θ₄⁶·fP_i·R₂)[k]qᵏ`, for every `i`. -/
theorem n36_Ser_RHS_two (i : ℕ) :
    n36_Ser (n36_RHS n36_R2 i) (n36_α (-1) (n36_rψ i)) (n25_hθ4 ^ 6 * n36_fP i * n25_hR2) :=
  (((n36_ser_th4.pow 6).mul (n36_ser_P i)).mul n36_ser_R2).congr (fun τ _ ↦ rfl)
    (by simp only [n36_α, n36_rψ_eq]; push_cast; ring) rfl

/-- **The right-hand side `θ₄⁶·P_i·q^{1/40}R₁` as a `q`-series**:
`θ₄(τ)⁶·P_i(τ)·(θ_{20,−1} − θ_{20,9})(τ) = e(α_{1, rφ_i}τ)·Σ_k c_k qᵏ` with
`c = θ₄⁶·fP_i·R₁ ∈ ℤ⟦X⟧`, `α_{1, r} = (5r + 1)/40` (holds for all `i`; the hypothesis `i ≤ 4`
is not needed). -/
theorem n36_RHS_ser_one (i : ℕ) (_hi : i ≤ 4) {τ : ℂ} (hτ : 0 < τ.im) :
    n36_RHS n36_R1 i τ = cexp (2 * π * I * n36_α 1 (n36_rφ i) * τ) *
      qser (fun k ↦ ((coeff k (n25_hθ4 ^ 6 * n36_fP i * n25_hR1) : ℤ) : ℂ)) τ :=
  (n36_Ser_RHS_one i).2 τ hτ

/-- **The right-hand side `θ₄⁶·P_i·q^{9/40}R₂` as a `q`-series**:
`θ₄(τ)⁶·P_i(τ)·(θ_{20,−3} − θ_{20,7})(τ) = e(α_{−1, rψ_i}τ)·Σ_k c_k qᵏ` with
`c = θ₄⁶·fP_i·R₂ ∈ ℤ⟦X⟧`, `α_{−1, r} = (5r − 1)/40` (holds for all `i`). -/
theorem n36_RHS_ser_two (i : ℕ) (_hi : i ≤ 4) {τ : ℂ} (hτ : 0 < τ.im) :
    n36_RHS n36_R2 i τ = cexp (2 * π * I * n36_α (-1) (n36_rψ i) * τ) *
      qser (fun k ↦ ((coeff k (n25_hθ4 ^ 6 * n36_fP i * n25_hR2) : ℤ) : ℂ)) τ :=
  (n36_Ser_RHS_two i).2 τ hτ

/-- The coefficients of `θ₄⁶·fP_i·R₁` are polynomially bounded. -/
theorem n36_polyBd_RHS_one (i : ℕ) :
    PolyBdC fun k ↦ ((coeff k (n25_hθ4 ^ 6 * n36_fP i * n25_hR1) : ℤ) : ℂ) :=
  (n36_Ser_RHS_one i).1

/-- The coefficients of `θ₄⁶·fP_i·R₂` are polynomially bounded. -/
theorem n36_polyBd_RHS_two (i : ℕ) :
    PolyBdC fun k ↦ ((coeff k (n25_hθ4 ^ 6 * n36_fP i * n25_hR2) : ℤ) : ℂ) :=
  (n36_Ser_RHS_two i).1

end MockTheta.N36
