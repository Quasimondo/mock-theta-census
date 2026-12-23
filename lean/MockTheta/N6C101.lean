module

public import MockTheta.N6C101Cont
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# v236 Corollary 101: `φ₀`, `φ₁` at `−ζ²` and the radial limits of `F₀`, `χ₀`, `F₁`, `χ₁`

`m` odd, `gcd(h, m) = 1`, `ζ = e(h/m)`, `ω = ζ²`. The ten fifth-order series are defined
literally as in the notation paragraph of `docs/addendum-v236.md` (as `tsum`s, meaningful for
`|q| < 1`; at the root `ζ` the values `f₀(ζ)`, `f₁(ζ)` are the convergent series of Lemma P314).

(a) `φ₀(−ζ²)`, `φ₁(−ζ²)` terminate at `n = (m − 1)/2` (proved outright, `n6_c101_phi_root`), the
series are radially continuous at `−ζ²` (proved outright, `N6C101Cont`), and with Watson's
relations `2φ₀(−q²) − f₀(q) = θ₄(0, q)G(q)`, `f₁(q) + 2φ₁(−q²)/q = θ₄(0, q)H(q)`, the classical
bounds for `θ₄`, `G`, `H` near `ζ` and Lemma P314 (b): `φ₀(−ζ²) = ½f₀(ζ) = (ψ₀)_{[m]}(ζ)`,
`φ₁(−ζ²) = −(ζ/2)f₁(ζ) = −ζ(ψ₁)_{[m]}(ζ)`.

(b) With Watson's relations (A0), (A1) of `docs/addendum-v30.md` §1, Theorem 248 (a) and (a):
the radial limits of `F₀`, `χ₀` (`h ≡ ±1 mod 5`) and `F₁`, `χ₁` (`h ≡ ±2 mod 5`) at `ω`.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N6

/-! ### The fifth-order functions -/

/-- `φ₀(q) = Σ_n q^{n²}(−q; q²)_n`. -/
def n6_c101_phi0 (q : ℂ) : ℂ := ∑' n : ℕ, q ^ (n ^ 2) * (-q; q ^ 2)_n

/-- `φ₁(q) = Σ_n q^{(n+1)²}(−q; q²)_n`. -/
def n6_c101_phi1 (q : ℂ) : ℂ := ∑' n : ℕ, q ^ ((n + 1) ^ 2) * (-q; q ^ 2)_n

/-- `ψ₀(q) = Σ_n q^{(n+1)(n+2)/2}(−q; q)_n`. -/
def n6_c101_psi0 (q : ℂ) : ℂ := ∑' n : ℕ, q ^ ((n + 1) * (n + 2) / 2) * (-q; q)_n

/-- `ψ₁(q) = Σ_n q^{n(n+1)/2}(−q; q)_n`. -/
def n6_c101_psi1 (q : ℂ) : ℂ := ∑' n : ℕ, q ^ (n * (n + 1) / 2) * (-q; q)_n

/-- `f₀(q) = Σ_n q^{n²}/(−q; q)_n`. -/
def n6_c101_f0 (q : ℂ) : ℂ := ∑' n : ℕ, q ^ (n ^ 2) / (-q; q)_n

/-- `f₁(q) = Σ_n q^{n²+n}/(−q; q)_n`. -/
def n6_c101_f1 (q : ℂ) : ℂ := ∑' n : ℕ, q ^ (n ^ 2 + n) / (-q; q)_n

/-- `F₀(q) = Σ_n q^{2n²}/(q; q²)_n`. -/
def n6_c101_F0 (q : ℂ) : ℂ := ∑' n : ℕ, q ^ (2 * n ^ 2) / (q; q ^ 2)_n

/-- `F₁(q) = Σ_n q^{2n²+2n}/(q; q²)_{n+1}`. -/
def n6_c101_F1 (q : ℂ) : ℂ := ∑' n : ℕ, q ^ (2 * n ^ 2 + 2 * n) / (q; q ^ 2)_(n + 1)

/-- `χ₀(q) = 2F₀(q) − φ₀(−q)`. -/
def n6_c101_chi0 (q : ℂ) : ℂ := 2 * n6_c101_F0 q - n6_c101_phi0 (-q)

/-- `χ₁(q) = 2F₁(q) + φ₁(−q)/q`. -/
def n6_c101_chi1 (q : ℂ) : ℂ := 2 * n6_c101_F1 q + n6_c101_phi1 (-q) / q

/-- `θ₄(0, q) = 1 + 2Σ_{n≥1}(−1)ⁿq^{n²}`. -/
def n6_c101_theta4 (q : ℂ) : ℂ := 1 + 2 * ∑' n : ℕ, (-1) ^ (n + 1) * q ^ ((n + 1) ^ 2)

/-- `G(q) = Σ_n q^{n²}/(q; q)_n`. -/
def n6_c101_G (q : ℂ) : ℂ := ∑' n : ℕ, q ^ (n ^ 2) / (q; q)_n

/-- `H(q) = Σ_n q^{n²+n}/(q; q)_n`. -/
def n6_c101_H (q : ℂ) : ℂ := ∑' n : ℕ, q ^ (n ^ 2 + n) / (q; q)_n

/-- The truncation `(ψ₀)_{[m]}(ζ) = Σ_{n<m} ζ^{(n+1)(n+2)/2}(−ζ; ζ)_n`. -/
def n6_c101_psi0m (m : ℕ) (ζ : ℂ) : ℂ := ∑ n ∈ range m, ζ ^ ((n + 1) * (n + 2) / 2) * (-ζ; ζ)_n

/-- The truncation `(ψ₁)_{[m]}(ζ) = Σ_{n<m} ζ^{n(n+1)/2}(−ζ; ζ)_n`. -/
def n6_c101_psi1m (m : ℕ) (ζ : ℂ) : ℂ := ∑ n ∈ range m, ζ ^ (n * (n + 1) / 2) * (-ζ; ζ)_n

/-! ### Termination and radial continuity at `−ζ²` -/

lemma n6_c101_vanish {m : ℕ} (hm : Odd m) {ω : ℂ} (hω : ω ^ m = 1) (e : ℕ → ℕ) :
    ∀ n ∉ range ((m - 1) / 2 + 1), (-ω) ^ e n * (-(-ω); (-ω) ^ 2)_n = 0 := fun n hn ↦ by
  rw [neg_neg, neg_sq, Z2.zf_poch_vanish hm hω (by simp at hn; omega), mul_zero]

/-- `φ₀(−ω)`, `φ₁(−ω)` terminate at `n = (m − 1)/2` for `ω^m = 1`, `m` odd. -/
lemma n6_c101_phi_root {m : ℕ} (hm : Odd m) {ω : ℂ} (hω : ω ^ m = 1) :
    n6_c101_phi0 (-ω) = Z2.zf_phi0 m ω ∧ n6_c101_phi1 (-ω) = Z2.zf_phi1 m ω := by
  constructor
  · rw [n6_c101_phi0, tsum_eq_sum (n6_c101_vanish hm hω fun n ↦ n ^ 2), Z2.zf_phi0]
    exact sum_congr rfl fun n _ ↦ by rw [neg_neg, neg_sq]
  · rw [n6_c101_phi1, tsum_eq_sum (n6_c101_vanish hm hω fun n ↦ (n + 1) ^ 2), Z2.zf_phi1]
    exact sum_congr rfl fun n _ ↦ by rw [neg_neg, neg_sq]

lemma n6_c101_sq_tendsto : Tendsto (fun s : ℝ ↦ s ^ 2) (𝓝[<] 1) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Tendsto (fun s : ℝ ↦ s ^ 2) (𝓝 1) (𝓝 1) := by
      simpa using (continuous_pow 2).tendsto (1 : ℝ)
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT one_pos] with s hs
    exact pow_lt_one₀ hs.1.le hs.2 two_ne_zero

/-- Radial continuity of `Σ_n w^{e(n)}(−w; w²)_n` at `w = −ζ²` along `w = −(sζ)²`. -/
lemma n6_c101_gen_radial {ζ : ℂ} {m : ℕ} (hm : Odd m) (hζ : IsPrimitiveRoot ζ m) (e : ℕ → ℕ)
    (he : ∀ n, n ^ 2 ≤ e n) :
    Tendsto (fun s : ℝ ↦ ∑' n, (-((s : ℂ) * ζ) ^ 2) ^ e n *
        (-(-((s : ℂ) * ζ) ^ 2); (-((s : ℂ) * ζ) ^ 2) ^ 2)_n) (𝓝[<] 1)
      (𝓝 (∑' n, (-ζ ^ 2) ^ e n * (-(-ζ ^ 2); (-ζ ^ 2) ^ 2)_n)) := by
  have hω : IsPrimitiveRoot (ζ ^ 2) m := hζ.pow_of_coprime 2 (Nat.coprime_two_left.2 hm)
  have hR := n6_c101_radial hω hm e he
  have hval : ∑' n, (-ζ ^ 2) ^ e n * (-(-ζ ^ 2); (-ζ ^ 2) ^ 2)_n =
      ∑ n ∈ range ((m - 1) / 2 + 1),
        (-(ζ ^ 2)) ^ e n * ∏ j ∈ range n, n6_c101_fac 1 (ζ ^ 2) j := by
    rw [tsum_eq_sum (n6_c101_vanish hm hω.pow_eq_one e)]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [neg_neg, neg_sq, ← n6_c101_poch_eq, ofReal_one, one_mul]
  rw [hval]
  refine (hR.comp n6_c101_sq_tendsto).congr' (Eventually.of_forall fun s ↦ ?_)
  simp only [Function.comp]
  refine tsum_congr fun n ↦ ?_
  have hu : -((s : ℂ) * ζ) ^ 2 = -(((s ^ 2 : ℝ) : ℂ) * ζ ^ 2) := by push_cast; ring
  rw [hu, neg_neg, neg_sq, n6_c101_poch_eq]

lemma n6_c101_phi0_radial {ζ : ℂ} {m : ℕ} (hm : Odd m) (hζ : IsPrimitiveRoot ζ m) :
    Tendsto (fun s : ℝ ↦ n6_c101_phi0 (-((s : ℂ) * ζ) ^ 2)) (𝓝[<] 1)
      (𝓝 (n6_c101_phi0 (-ζ ^ 2))) :=
  n6_c101_gen_radial hm hζ (fun n ↦ n ^ 2) fun _ ↦ le_rfl

lemma n6_c101_phi1_radial {ζ : ℂ} {m : ℕ} (hm : Odd m) (hζ : IsPrimitiveRoot ζ m) :
    Tendsto (fun s : ℝ ↦ n6_c101_phi1 (-((s : ℂ) * ζ) ^ 2)) (𝓝[<] 1)
      (𝓝 (n6_c101_phi1 (-ζ ^ 2))) :=
  n6_c101_gen_radial hm hζ (fun n ↦ (n + 1) ^ 2) fun n ↦ Nat.pow_le_pow_left (by omega) 2

/-! ### Exponential decay of `θ₄·G`, `θ₄·H` -/

/-- From `|A(ζe^{−t})| ≤ C t^{−1/2} e^{−π²/(4m²t)}` and `|B(ζe^{−t})| ≤ C e^{π²/(60m²t)}`:
`A(rζ)B(rζ) → 0` as `r → 1⁻`. -/
lemma n6_c101_decay {m : ℕ} (hm0 : 0 < m) (ζ : ℂ) (A B : ℂ → ℂ)
    (hA : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      ‖A (ζ * (Real.exp (-t) : ℂ))‖ ≤
        C * t ^ (-(1 / 2 : ℝ)) * Real.exp (-(π ^ 2 / (4 * m ^ 2 * t))))
    (hB : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      ‖B (ζ * (Real.exp (-t) : ℂ))‖ ≤ C * Real.exp (π ^ 2 / (60 * m ^ 2 * t))) :
    Tendsto (fun r : ℝ ↦ A (r * ζ) * B (r * ζ)) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨C₁, t₁, ht₁, h₁⟩ := hA
  obtain ⟨C₂, t₂, ht₂, h₂⟩ := hB
  set b : ℝ := 7 * π ^ 2 / (30 * m ^ 2) with hbdef
  have hb : 0 < b := by positivity
  have hx : Tendsto (fun t : ℝ ↦ t⁻¹ ^ (1 / 2 : ℝ) * Real.exp (-b * t⁻¹)) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) b hb).comp tendsto_inv_nhdsGT_zero
  have hg : Tendsto (fun t : ℝ ↦ A (ζ * (Real.exp (-t) : ℂ)) * B (ζ * (Real.exp (-t) : ℂ)))
      (𝓝[>] 0) (𝓝 0) := by
    have hlim := hx.const_mul (|C₁| * |C₂|)
    rw [mul_zero] at hlim
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Ioo_mem_nhdsGT (lt_min ht₁ ht₂)] with t ht
    have ht0 : 0 < t := ht.1
    have hta := h₁ t ht0 (ht.2.trans_le (min_le_left _ _))
    have htb := h₂ t ht0 (ht.2.trans_le (min_le_right _ _))
    set E₁ := Real.exp (-(π ^ 2 / (4 * m ^ 2 * t)))
    set E₂ := Real.exp (π ^ 2 / (60 * m ^ 2 * t))
    have hT : t ^ (-(1 / 2 : ℝ)) = t⁻¹ ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_neg ht0.le, Real.inv_rpow ht0.le]
    have hE : E₁ * E₂ = Real.exp (-b * t⁻¹) := by
      rw [← Real.exp_add]
      congr 1
      rw [hbdef]
      field_simp
      ring
    have hA' : ‖A (ζ * (Real.exp (-t) : ℂ))‖ ≤ |C₁| * t ^ (-(1 / 2 : ℝ)) * E₁ := by
      refine hta.trans ?_
      gcongr
      exact le_abs_self _
    have hB' : ‖B (ζ * (Real.exp (-t) : ℂ))‖ ≤ |C₂| * E₂ := by
      refine htb.trans ?_
      gcongr
      exact le_abs_self _
    rw [norm_mul]
    calc ‖A (ζ * (Real.exp (-t) : ℂ))‖ * ‖B (ζ * (Real.exp (-t) : ℂ))‖
        ≤ (|C₁| * t ^ (-(1 / 2 : ℝ)) * E₁) * (|C₂| * E₂) :=
          mul_le_mul hA' hB' (norm_nonneg _) (by positivity)
      _ = |C₁| * |C₂| * (t⁻¹ ^ (1 / 2 : ℝ) * Real.exp (-b * t⁻¹)) := by
          rw [← hE, hT]; ring
  have hlog : Tendsto (fun r : ℝ ↦ -Real.log r) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Tendsto (fun r : ℝ ↦ -Real.log r) (𝓝 1) (𝓝 0) := by
        simpa using (Real.continuousAt_log one_ne_zero).tendsto.neg
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT one_pos] with r hr
      exact neg_pos.2 (Real.log_neg hr.1 hr.2)
  refine (hg.comp hlog).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with r hr
  simp only [Function.comp, neg_neg, Real.exp_log hr.1, mul_comm ζ]

/-! ### Radial helpers -/

lemma n6_c101_ofReal_tendsto (ζ : ℂ) :
    Tendsto (fun s : ℝ ↦ (s : ℂ) * ζ) (𝓝[<] 1) (𝓝 ζ) := by
  have hc : Continuous fun s : ℝ ↦ (s : ℂ) * ζ := by fun_prop
  have h : Tendsto (fun s : ℝ ↦ (s : ℂ) * ζ) (𝓝 1) (𝓝 ζ) := by
    simpa using hc.tendsto 1
  exact h.mono_left nhdsWithin_le_nhds

lemma n6_c101_norm_lt {ζ : ℂ} (hζ : ‖ζ‖ = 1) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    ‖(s : ℂ) * ζ‖ < 1 := by
  rw [norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]
  exact hs.2

/-- From a limit along `q² = (sζ)²` to the radial limit at `ζ²` (`s = √r`). -/
lemma n6_c101_sqrt_comp {ζ : ℂ} {f : ℂ → ℂ} {L : ℂ}
    (hf : Tendsto (fun s : ℝ ↦ f (((s : ℂ) * ζ) ^ 2)) (𝓝[<] 1) (𝓝 L)) :
    Tendsto (fun r : ℝ ↦ f ((r : ℂ) * ζ ^ 2)) (𝓝[<] 1) (𝓝 L) := by
  have hs : Tendsto Real.sqrt (𝓝[<] 1) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := Real.continuous_sqrt.tendsto 1
      rw [Real.sqrt_one] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT one_pos] with r hr
      rw [Set.mem_Iio, Real.sqrt_lt' one_pos, one_pow]
      exact hr.2
  refine (hf.comp hs).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with r hr
  simp only [Function.comp]
  congr 1
  rw [mul_pow, ← ofReal_pow, Real.sq_sqrt hr.1.le]

/-! ### Corollary 101 -/

/-- **Corollary 101 (a)** (v236): at every primitive root of unity `ζ = e(h/m)` of odd order
`m`, `φ₀(−ζ²)` and `φ₁(−ζ²)` terminate at `n = (m − 1)/2` and
`φ₀(−ζ²) = ½f₀(ζ) = (ψ₀)_{[m]}(ζ)`, `φ₁(−ζ²) = −(ζ/2)f₁(ζ) = −ζ(ψ₁)_{[m]}(ζ)`.

Scope: all series are the literal `tsum`s (`n6_c101_phi0`, …); the termination is stated as
`φ_j(−ζ²) = zf_phi_j m (ζ²)`, the finite sums over `n ≤ (m − 1)/2`, and is proved outright, as is
the radial continuity of `φ₀(−q²)`, `φ₁(−q²)` at `q = ζ` (the block domination of the proof,
`n6_c101_radial`). Hypotheses: Watson's relations `2φ₀(−q²) − f₀(q) = θ₄(0, q)G(q)` and
`f₁(q) + 2φ₁(−q²)/q = θ₄(0, q)H(q)` for `|q| < 1` (`hW0`, `hW1`, literature); the classical bounds
`|θ₄(0, ζe^{−t})| ≤ Ct^{−1/2}e^{−π²/(4m²t)}` and `|G(ζe^{−t})|, |H(ζe^{−t})| ≤ Ce^{π²/(60m²t)}` for
small `t > 0` (`hθ`, `hG`, `hH`, cited in the text as standard and from the Rogers–Ramanujan
law (Q1)); and Lemma P314 (b) at this `ζ`, for `f₀` and `f₁`: `lim_{r→1⁻} f_j(rζ) = f_j(ζ)` with
`f₀(ζ) = 2(ψ₀)_{[m]}(ζ)`, `f₁(ζ) = 2(ψ₁)_{[m]}(ζ)` (`hP0`, `hP1`).

Not a formalisation of the text: the hypotheses `hG`, `hH` (the text's bound with
`π²/(60m²t)`) are false, see `MockTheta.N9.n9_rr_hG_false`; the corollary is
`MockTheta.N9.n9_c101_a`. -/
theorem n6_c101_a {m h : ℕ} (hm : Odd m) (hh : h.Coprime m) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m)))
    (hW0 : ∀ q : ℂ, ‖q‖ < 1 →
      2 * n6_c101_phi0 (-q ^ 2) - n6_c101_f0 q = n6_c101_theta4 q * n6_c101_G q)
    (hW1 : ∀ q : ℂ, ‖q‖ < 1 →
      n6_c101_f1 q + 2 * n6_c101_phi1 (-q ^ 2) / q = n6_c101_theta4 q * n6_c101_H q)
    (hθ : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      ‖n6_c101_theta4 (ζ * (Real.exp (-t) : ℂ))‖ ≤
        C * t ^ (-(1 / 2 : ℝ)) * Real.exp (-(π ^ 2 / (4 * m ^ 2 * t))))
    (hG : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      ‖n6_c101_G (ζ * (Real.exp (-t) : ℂ))‖ ≤ C * Real.exp (π ^ 2 / (60 * m ^ 2 * t)))
    (hH : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      ‖n6_c101_H (ζ * (Real.exp (-t) : ℂ))‖ ≤ C * Real.exp (π ^ 2 / (60 * m ^ 2 * t)))
    (hP0 : Tendsto (fun r : ℝ ↦ n6_c101_f0 (r * ζ)) (𝓝[<] 1) (𝓝 (n6_c101_f0 ζ)) ∧
      n6_c101_f0 ζ = 2 * n6_c101_psi0m m ζ)
    (hP1 : Tendsto (fun r : ℝ ↦ n6_c101_f1 (r * ζ)) (𝓝[<] 1) (𝓝 (n6_c101_f1 ζ)) ∧
      n6_c101_f1 ζ = 2 * n6_c101_psi1m m ζ) :
    n6_c101_phi0 (-ζ ^ 2) = Z2.zf_phi0 m (ζ ^ 2) ∧
    n6_c101_phi1 (-ζ ^ 2) = Z2.zf_phi1 m (ζ ^ 2) ∧
    n6_c101_phi0 (-ζ ^ 2) = n6_c101_f0 ζ / 2 ∧ n6_c101_f0 ζ / 2 = n6_c101_psi0m m ζ ∧
    n6_c101_phi1 (-ζ ^ 2) = -(ζ / 2) * n6_c101_f1 ζ ∧
    -(ζ / 2) * n6_c101_f1 ζ = -ζ * n6_c101_psi1m m ζ := by
  have hm0 := hm.pos
  have hprim : IsPrimitiveRoot ζ m :=
    hζ ▸ Complex.isPrimitiveRoot_exp_of_coprime h m hm0.ne' hh
  have hω : (ζ ^ 2) ^ m = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
  have hζ0 : ζ ≠ 0 := hprim.ne_zero hm0.ne'
  have hζn : ‖ζ‖ = 1 := hprim.norm'_eq_one hm0.ne'
  obtain ⟨ht0, ht1⟩ := n6_c101_phi_root hm hω
  have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Set.Ioo 0 1 := Ioo_mem_nhdsLT one_pos
  have hdec0 := n6_c101_decay hm0 ζ _ _ hθ hG
  have hdec1 := n6_c101_decay hm0 ζ _ _ hθ hH
  -- `φ₀`
  have hL0 : Tendsto (fun s : ℝ ↦ 2 * n6_c101_phi0 (-((s : ℂ) * ζ) ^ 2)) (𝓝[<] 1)
      (𝓝 (n6_c101_f0 ζ + 0)) := by
    refine (hP0.1.add hdec0).congr' ?_
    filter_upwards [hev] with s hs
    have := hW0 _ (n6_c101_norm_lt hζn hs)
    linear_combination (-1 : ℂ) * this
  have e0 : 2 * n6_c101_phi0 (-ζ ^ 2) = n6_c101_f0 ζ + 0 :=
    tendsto_nhds_unique ((n6_c101_phi0_radial hm hprim).const_mul 2) hL0
  -- `φ₁`
  have hq := n6_c101_ofReal_tendsto ζ
  have hL1 : Tendsto (fun s : ℝ ↦ 2 * n6_c101_phi1 (-((s : ℂ) * ζ) ^ 2) / ((s : ℂ) * ζ))
      (𝓝[<] 1) (𝓝 (0 - n6_c101_f1 ζ)) := by
    refine (hdec1.sub hP1.1).congr' ?_
    filter_upwards [hev] with s hs
    have := hW1 _ (n6_c101_norm_lt hζn hs)
    linear_combination (-1 : ℂ) * this
  have e1 : 2 * n6_c101_phi1 (-ζ ^ 2) / ζ = 0 - n6_c101_f1 ζ :=
    tendsto_nhds_unique (((n6_c101_phi1_radial hm hprim).const_mul 2).div hq hζ0) hL1
  refine ⟨ht0, ht1, by linear_combination e0 / 2, by rw [hP0.2]; ring, ?_,
    by rw [hP1.2]; ring⟩
  field_simp at e1
  linear_combination e1 / 2

/-- **Corollary 101 (b)** (v236): for `5 | m`, `ζ = e(h/m)`, `ω = ζ²`:
if `h ≡ ±1 (mod 5)`, `F₀(rω) → 1 − (ψ₀)_{[m]}(ζ) = 1 − φ₀(−ω)` and
`χ₀(rω) → 2 − 3(ψ₀)_{[m]}(ζ) = 2 − 3φ₀(−ω)`; if `h ≡ ±2 (mod 5)`,
`F₁(rω) → −ζ⁻¹(ψ₁)_{[m]}(ζ) = ω⁻¹φ₁(−ω)` and `χ₁(rω) → −3ζ⁻¹(ψ₁)_{[m]}(ζ) = 3ω⁻¹φ₁(−ω)`,
as `r → 1⁻`.

Scope: the classes are stated through `h` (the text's `k ≡ ±2` resp. `k ≡ ±1 (mod 5)` for
`ω = e(k/m)`, `k ≡ 2h`, are equivalent to them, as the text notes). Hypotheses: those of
`n6_c101_a` (for (a)); Watson's relations (A0) `f₀(q) + 2F₀(q²) − 2 = φ₀(−q²) + ψ₀(q)` and
(A1) `f₁(q) + 2qF₁(q²) = ψ₁(q) − φ₁(−q²)/q` for `|q| < 1` (`hA0`, `hA1`; literature, Watson 1937,
as quoted in `docs/addendum-v30.md` §1; with the definitions (R1), (R2) of `χ₀`, `χ₁` they are
the relations used in the proof); and Theorem 248 (a) at this `ζ`, as the radial limits
`ψ₀(rζ) → −(ψ₀)_{[m]}(ζ)` for `5 | m`, `h ≡ ±1` and `ψ₁(rζ) → −(ψ₁)_{[m]}(ζ)` for `5 | m`,
`h ≡ ±2` (`hT0`, `hT1`).

Not a formalisation of the text: the hypotheses `hG`, `hH` (the text's bound with
`π²/(60m²t)`) are false, see `MockTheta.N9.n9_rr_hG_false`; the corollary is
`MockTheta.N9.n9_c101_b`. -/
theorem n6_c101_b {m h : ℕ} (hm : Odd m) (hm5 : 5 ∣ m) (hh : h.Coprime m) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m)))
    (hW0 : ∀ q : ℂ, ‖q‖ < 1 →
      2 * n6_c101_phi0 (-q ^ 2) - n6_c101_f0 q = n6_c101_theta4 q * n6_c101_G q)
    (hW1 : ∀ q : ℂ, ‖q‖ < 1 →
      n6_c101_f1 q + 2 * n6_c101_phi1 (-q ^ 2) / q = n6_c101_theta4 q * n6_c101_H q)
    (hA0 : ∀ q : ℂ, ‖q‖ < 1 →
      n6_c101_f0 q + 2 * n6_c101_F0 (q ^ 2) - 2 = n6_c101_phi0 (-q ^ 2) + n6_c101_psi0 q)
    (hA1 : ∀ q : ℂ, ‖q‖ < 1 →
      n6_c101_f1 q + 2 * q * n6_c101_F1 (q ^ 2) = n6_c101_psi1 q - n6_c101_phi1 (-q ^ 2) / q)
    (hθ : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      ‖n6_c101_theta4 (ζ * (Real.exp (-t) : ℂ))‖ ≤
        C * t ^ (-(1 / 2 : ℝ)) * Real.exp (-(π ^ 2 / (4 * m ^ 2 * t))))
    (hG : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      ‖n6_c101_G (ζ * (Real.exp (-t) : ℂ))‖ ≤ C * Real.exp (π ^ 2 / (60 * m ^ 2 * t)))
    (hH : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      ‖n6_c101_H (ζ * (Real.exp (-t) : ℂ))‖ ≤ C * Real.exp (π ^ 2 / (60 * m ^ 2 * t)))
    (hP0 : Tendsto (fun r : ℝ ↦ n6_c101_f0 (r * ζ)) (𝓝[<] 1) (𝓝 (n6_c101_f0 ζ)) ∧
      n6_c101_f0 ζ = 2 * n6_c101_psi0m m ζ)
    (hP1 : Tendsto (fun r : ℝ ↦ n6_c101_f1 (r * ζ)) (𝓝[<] 1) (𝓝 (n6_c101_f1 ζ)) ∧
      n6_c101_f1 ζ = 2 * n6_c101_psi1m m ζ)
    (hT0 : 5 ∣ m → h % 5 = 1 ∨ h % 5 = 4 →
      Tendsto (fun r : ℝ ↦ n6_c101_psi0 (r * ζ)) (𝓝[<] 1) (𝓝 (-n6_c101_psi0m m ζ)))
    (hT1 : 5 ∣ m → h % 5 = 2 ∨ h % 5 = 3 →
      Tendsto (fun r : ℝ ↦ n6_c101_psi1 (r * ζ)) (𝓝[<] 1) (𝓝 (-n6_c101_psi1m m ζ))) :
    (h % 5 = 1 ∨ h % 5 = 4 →
      Tendsto (fun r : ℝ ↦ n6_c101_F0 (r * ζ ^ 2)) (𝓝[<] 1) (𝓝 (1 - n6_c101_psi0m m ζ)) ∧
      1 - n6_c101_psi0m m ζ = 1 - n6_c101_phi0 (-ζ ^ 2) ∧
      Tendsto (fun r : ℝ ↦ n6_c101_chi0 (r * ζ ^ 2)) (𝓝[<] 1)
        (𝓝 (2 - 3 * n6_c101_psi0m m ζ)) ∧
      2 - 3 * n6_c101_psi0m m ζ = 2 - 3 * n6_c101_phi0 (-ζ ^ 2)) ∧
    (h % 5 = 2 ∨ h % 5 = 3 →
      Tendsto (fun r : ℝ ↦ n6_c101_F1 (r * ζ ^ 2)) (𝓝[<] 1)
        (𝓝 (-ζ⁻¹ * n6_c101_psi1m m ζ)) ∧
      -ζ⁻¹ * n6_c101_psi1m m ζ = (ζ ^ 2)⁻¹ * n6_c101_phi1 (-ζ ^ 2) ∧
      Tendsto (fun r : ℝ ↦ n6_c101_chi1 (r * ζ ^ 2)) (𝓝[<] 1)
        (𝓝 (-3 * ζ⁻¹ * n6_c101_psi1m m ζ)) ∧
      -3 * ζ⁻¹ * n6_c101_psi1m m ζ = 3 * (ζ ^ 2)⁻¹ * n6_c101_phi1 (-ζ ^ 2)) := by
  have hm0 := hm.pos
  have hprim : IsPrimitiveRoot ζ m :=
    hζ ▸ Complex.isPrimitiveRoot_exp_of_coprime h m hm0.ne' hh
  have hζ0 : ζ ≠ 0 := hprim.ne_zero hm0.ne'
  have hζn : ‖ζ‖ = 1 := hprim.norm'_eq_one hm0.ne'
  obtain ⟨-, -, a0, a0', a1, a1'⟩ := n6_c101_a hm hh hζ hW0 hW1 hθ hG hH hP0 hP1
  have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Set.Ioo 0 1 := Ioo_mem_nhdsLT one_pos
  have hq := n6_c101_ofReal_tendsto ζ
  have hφ0 := n6_c101_phi0_radial hm hprim
  have hφ1 := n6_c101_phi1_radial hm hprim
  set X := n6_c101_psi0m m ζ
  set Y := n6_c101_psi1m m ζ
  have hX : n6_c101_phi0 (-ζ ^ 2) = X := a0.trans a0'
  have hY : n6_c101_phi1 (-ζ ^ 2) = -ζ * Y := a1.trans a1'
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · -- `F₀(q²) = (φ₀(−q²) + ψ₀(q) − f₀(q) + 2)/2`
    have hF : Tendsto (fun s : ℝ ↦ n6_c101_F0 (((s : ℂ) * ζ) ^ 2)) (𝓝[<] 1) (𝓝 (1 - X)) := by
      have hlim := ((((hφ0.add (hT0 hm5 hc)).sub hP0.1).add_const 2).div_const 2)
      rw [hX, hP0.2, show (X + -X - 2 * X + 2) / 2 = 1 - X by ring] at hlim
      refine hlim.congr' ?_
      filter_upwards [hev] with s hs
      have := hA0 _ (n6_c101_norm_lt hζn hs)
      linear_combination (-1 / 2 : ℂ) * this
    have hχ : Tendsto (fun s : ℝ ↦ n6_c101_chi0 (((s : ℂ) * ζ) ^ 2)) (𝓝[<] 1)
        (𝓝 (2 - 3 * X)) := by
      have hlim := (hF.const_mul 2).sub hφ0
      rw [hX, show 2 * (1 - X) - X = 2 - 3 * X by ring] at hlim
      refine hlim.congr' (Eventually.of_forall fun s ↦ ?_)
      simp only [n6_c101_chi0]
    exact ⟨n6_c101_sqrt_comp hF, by rw [hX], n6_c101_sqrt_comp hχ, by rw [hX]⟩
  · -- `F₁(q²) = (ψ₁(q) − φ₁(−q²)/q − f₁(q))/(2q)`
    have hF : Tendsto (fun s : ℝ ↦ n6_c101_F1 (((s : ℂ) * ζ) ^ 2)) (𝓝[<] 1)
        (𝓝 (-ζ⁻¹ * Y)) := by
      have hlim := (((hT1 hm5 hc).sub (hφ1.div hq hζ0)).sub hP1.1).div (hq.const_mul 2)
        (mul_ne_zero two_ne_zero hζ0)
      rw [hY, hP1.2, show (-Y - -ζ * Y / ζ - 2 * Y) / (2 * ζ) = -ζ⁻¹ * Y by
        field_simp; ring] at hlim
      refine hlim.congr' ?_
      filter_upwards [hev] with s hs
      have hs0 : (s : ℂ) * ζ ≠ 0 :=
        mul_ne_zero (ofReal_ne_zero.2 hs.1.ne') hζ0
      have := hA1 _ (n6_c101_norm_lt hζn hs)
      simp only [Pi.div_apply]
      rw [div_eq_iff (mul_ne_zero two_ne_zero hs0)]
      linear_combination (-1 : ℂ) * this
    have hχ : Tendsto (fun s : ℝ ↦ n6_c101_chi1 (((s : ℂ) * ζ) ^ 2)) (𝓝[<] 1)
        (𝓝 (-3 * ζ⁻¹ * Y)) := by
      have hlim := (hF.const_mul 2).add (hφ1.div (hq.pow 2) (pow_ne_zero 2 hζ0))
      rw [hY, show 2 * (-ζ⁻¹ * Y) + -ζ * Y / ζ ^ 2 = -3 * ζ⁻¹ * Y by
        field_simp; ring] at hlim
      refine hlim.congr' (Eventually.of_forall fun s ↦ ?_)
      simp only [n6_c101_chi1, Pi.div_apply]
    refine ⟨n6_c101_sqrt_comp hF, ?_, n6_c101_sqrt_comp hχ, ?_⟩
    · rw [hY]; field_simp
    · rw [hY]; field_simp

end MockTheta.N6

end
