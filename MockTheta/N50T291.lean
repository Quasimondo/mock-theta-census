module

public import MockTheta.N50P353
public import MockTheta.N47T9
public import MockTheta.Theorem242
import Mathlib.Tactic

/-!
# v260 Theorem 291: `F_k(z)` at `q₀ = e^{2πih/k}` by the state integrals at `x₀ = h/k`

`h` odd, `k` even, `gcd(h, k) = 1`, `x₀ = h/k`, `b = x₀^{1/2}`, `z = e^{2πia}`,
`p₀ = e^{−πik/h}` (a primitive `h`-th root of unity), `T₀ = e^{πi(2a−1)k/h}`,
`F_k(z) = Σ_{n<k/2} zⁿq₀^{n(n+1)/2}(−q₀; q₀)ₙ`. Then

  `F_k(z) = i·P·e^{−πia}·[J(a/b) − I((a−1)/b)·𝒲_{[h]}(T₀; p₀) + p₀T₀·I(a/b)·𝒲_{[h]}(p₀²T₀; p₀)]`

with `P`, `I`, `J` at the real point `x₀`. The proof is that of the text: the strip form of
Theorem Z of v18 along `x = x₀ + iε`, `ε → 0⁺`; Theorem 242 of v231 for the left side; Lemma P353
(b) for `𝒲(T; p) → 𝒲_{[h]}(T₀; p₀)` (`p = p₀e^{−τ}`, `τ = πi(1/x − 1/x₀)`,
`|Im τ| = (x₀/π)|τ|²`); Lemma R3 (`n47_lemmaR3`) for the integrals.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N50

open MockTheta.Z2 MockTheta.N21 MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N47
  QSeries.Modular

/-! ### The path `x = x₀ + iε` and `τ = πi(1/x − 1/x₀)` -/

/-- `τ = πi(1/x − 1/x₀)` on the path `x = x₀ + iε`. -/
def n50_t291_tau (x₀ ε : ℝ) : ℂ := π * I * ((n47_xe x₀ ε)⁻¹ - (x₀ : ℂ)⁻¹)

lemma n50_t291_inv_re (x₀ ε : ℝ) : ((n47_xe x₀ ε)⁻¹).re = x₀ / (x₀ ^ 2 + ε ^ 2) := by
  simp [n47_xe, Complex.inv_re, normSq_apply, sq]

lemma n50_t291_inv_im (x₀ ε : ℝ) : ((n47_xe x₀ ε)⁻¹).im = -ε / (x₀ ^ 2 + ε ^ 2) := by
  simp [n47_xe, Complex.inv_im, normSq_apply, sq, neg_div]

lemma n50_t291_tau_re (x₀ ε : ℝ) : (n50_t291_tau x₀ ε).re = π * ε / (x₀ ^ 2 + ε ^ 2) := by
  have h1 := n50_t291_inv_im x₀ ε
  have h2 : ((x₀ : ℂ)⁻¹).im = 0 := by simp [Complex.inv_im]
  simp only [n50_t291_tau, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, sub_re, sub_im,
    h1, h2]
  ring

lemma n50_t291_tau_im {x₀ : ℝ} (hx₀ : 0 < x₀) (ε : ℝ) :
    (n50_t291_tau x₀ ε).im = -(π * ε ^ 2 / (x₀ * (x₀ ^ 2 + ε ^ 2))) := by
  have h1 := n50_t291_inv_re x₀ ε
  have h2 : ((x₀ : ℂ)⁻¹).re = x₀⁻¹ := by simp [Complex.inv_re, normSq_apply]
  simp only [n50_t291_tau, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, sub_re, sub_im,
    h1, h2]
  have : 0 < x₀ ^ 2 + ε ^ 2 := by positivity
  field_simp
  ring

lemma n50_t291_tau_re_pos {x₀ ε : ℝ} (hε : 0 < ε) : 0 < (n50_t291_tau x₀ ε).re := by
  rw [n50_t291_tau_re]
  have : 0 < x₀ ^ 2 + ε ^ 2 := by positivity
  positivity

/-- `|Im τ| = (x₀/π)|τ|²` on the path. -/
lemma n50_t291_tau_im_le {x₀ : ℝ} (hx₀ : 0 < x₀) (ε : ℝ) :
    |(n50_t291_tau x₀ ε).im| ≤ x₀ / π * ‖n50_t291_tau x₀ ε‖ ^ 2 := by
  have hpi := Real.pi_pos
  rw [Complex.sq_norm, normSq_apply, n50_t291_tau_re, n50_t291_tau_im hx₀,
    abs_neg, abs_of_nonneg (by positivity)]
  have : 0 < x₀ ^ 2 + ε ^ 2 := by positivity
  apply le_of_eq
  field_simp

lemma n50_t291_tau_tendsto {x₀ : ℝ} (hx₀ : 0 < x₀) :
    Tendsto (n50_t291_tau x₀) (𝓝[>] 0) (𝓝 0) := by
  have hx0 : (x₀ : ℂ) ≠ 0 := by exact_mod_cast hx₀.ne'
  have hc : ContinuousAt (fun x : ℂ ↦ π * I * (x⁻¹ - (x₀ : ℂ)⁻¹)) (x₀ : ℂ) :=
    continuousAt_const.mul ((continuousAt_inv₀ hx0).sub continuousAt_const)
  have := hc.tendsto.comp (n47_xe_tendsto x₀)
  have h0 : (π : ℂ) * I * ((x₀ : ℂ)⁻¹ - (x₀ : ℂ)⁻¹) = 0 := by ring
  rw [h0] at this
  exact this

/-- `p = e^{−πi/x} = p₀e^{−τ}` with `p₀ = e^{−πi/x₀}`. -/
lemma n50_t291_p_eq (x₀ ε : ℝ) :
    n21_p (n47_xe x₀ ε) = cexp (-(π * I / x₀)) * cexp (-n50_t291_tau x₀ ε) := by
  rw [n21_p_eq, ← Complex.exp_add, n50_t291_tau]
  congr 1
  rw [div_eq_mul_inv, div_eq_mul_inv]
  ring

lemma n50_t291_norm_exp (x₀ ε c : ℝ) :
    ‖cexp (c * I * (n47_xe x₀ ε)⁻¹)‖ = Real.exp (c * ε / (x₀ ^ 2 + ε ^ 2)) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, n50_t291_inv_im]
  ring

/-- Eventually on the path, `Im x > 0` and `δ = π/18 < π/2 − arg b`. -/
lemma n50_t291_ev_path {x₀ : ℝ} (hx₀ : 0 < x₀) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    0 < (n47_xe x₀ ε).im ∧ π / 18 < π / 2 - arg (z9_b (n47_xe x₀ ε)) := by
  have hpi := Real.pi_pos
  have hslit : (x₀ : ℂ) ∈ slitPlane := Or.inl (by simpa using hx₀)
  have hc := (n33_continuousAt_arg_b hslit).tendsto.comp (n47_xe_tendsto x₀)
  rw [n29_arg_b_real hx₀] at hc
  have hlt : (0 : ℝ) < π / 3 := by positivity
  filter_upwards [n47_ev_pos, hc (gt_mem_nhds hlt)] with ε hε ha
  refine ⟨by rw [n47_xe_im]; exact hε, ?_⟩
  simp only [Set.mem_preimage, Function.comp_apply, Set.mem_ofPred_eq] at ha
  linarith

/-! ### The dual series along the path -/

/-- `zf_W h` is continuous in `(p, T)`. -/
lemma n50_t291_continuous_zf_W (h : ℕ) : Continuous fun q : ℂ × ℂ ↦ zf_W h q.1 q.2 := by
  unfold zf_W zf_c qPochhammer
  refine continuous_finsetSum _ fun n _ ↦ ?_
  refine Continuous.mul (Continuous.mul (by fun_prop) ?_) (by fun_prop)
  exact continuous_finsetProd _ fun i _ ↦ by fun_prop

/-- Along `x = x₀ + iε`, `𝒲(S; p) → 𝒲_{[h]}(S₀; p₀)` if `S → S₀` and `|S| ≤ |p|⁻¹`, where
`p₀ = e^{−πi/x₀}` is a primitive `h`-th root of unity, `h` odd (Lemma P353 (b)). -/
lemma n50_t291_W_tendsto {h : ℕ} (hodd : Odd h) {x₀ : ℝ} (hx₀ : 0 < x₀)
    {p₀ : ℂ} (hp₀ : IsPrimitiveRoot p₀ h) (hpeq : p₀ = cexp (-(π * I / x₀))) {S : ℝ → ℂ} {S₀ : ℂ}
    (hS : Tendsto S (𝓝[>] 0) (𝓝 S₀))
    (hSb : ∀ᶠ ε in 𝓝[>] 0, ‖S ε‖ ≤ ‖n21_p (n47_xe x₀ ε)‖⁻¹) :
    Tendsto (fun ε ↦ n21_W (n21_p (n47_xe x₀ ε)) (S ε)) (𝓝[>] 0)
      (𝓝 (zf_W h p₀ S₀)) := by
  have hpi := Real.pi_pos
  obtain ⟨τ₀, hτ₀, C, C', hP⟩ := MockTheta.N50.n50_p353 hp₀ hodd (K := x₀ / π) (by positivity)
  have hτ := n50_t291_tau_tendsto hx₀
  -- the cut series converges by continuity
  have hpτ : Tendsto (fun ε ↦ p₀ * cexp (-n50_t291_tau x₀ ε)) (𝓝[>] 0) (𝓝 p₀) := by
    have : Tendsto (fun ε ↦ p₀ * cexp (-n50_t291_tau x₀ ε)) (𝓝[>] 0)
        (𝓝 (p₀ * cexp (-0))) :=
      tendsto_const_nhds.mul ((Complex.continuous_exp.tendsto _).comp hτ.neg)
    rwa [neg_zero, Complex.exp_zero, mul_one] at this
  have hcut : Tendsto (fun ε ↦ zf_W h (p₀ * cexp (-n50_t291_tau x₀ ε)) (S ε)) (𝓝[>] 0)
      (𝓝 (zf_W h p₀ S₀)) := by
    have hc := (n50_t291_continuous_zf_W h).tendsto (p₀, S₀)
    have h2 := hpτ.prodMk_nhds hS
    have h3 := hc.comp h2
    exact h3
  -- the difference tends to `0`
  have hdiff : Tendsto (fun ε ↦ n21_W (p₀ * cexp (-n50_t291_tau x₀ ε)) (S ε) -
      zf_W h (p₀ * cexp (-n50_t291_tau x₀ ε)) (S ε)) (𝓝[>] 0) (𝓝 0) := by
    have hg : Tendsto (fun ε ↦ C' * √‖n50_t291_tau x₀ ε‖) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun ε ↦ C' * √‖n50_t291_tau x₀ ε‖) (𝓝[>] 0) (𝓝 (C' * √‖(0 : ℂ)‖)) :=
        tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto _).comp hτ.norm)
      simpa using this
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [n47_ev_pos, hτ.norm (gt_mem_nhds (by simpa using hτ₀) : _), hSb]
      with ε hε hsmall hSε
    have hre := n50_t291_tau_re_pos (x₀ := x₀) hε
    refine (hP _ hre (n50_t291_tau_im_le hx₀ ε) ?_).2 _ ?_
    · simpa using hsmall.le
    · rw [n50_t291_p_eq, ← hpeq, norm_mul, hp₀.norm'_eq_one hodd.pos.ne', one_mul, Complex.norm_exp,
        neg_re, Real.exp_neg, inv_inv] at hSε
      exact hSε
  have := hdiff.add hcut
  simp only [sub_add_cancel, zero_add] at this
  refine this.congr fun ε ↦ ?_
  rw [n50_t291_p_eq, hpeq]

/-! ### Theorem 291 -/

/-- The real point `x₀ = h/k`. -/
def n50_t291_x0 (h k : ℕ) : ℂ := ((h / k : ℝ) : ℂ)

/-- `p₀ = e^{−πik/h}`. -/
def n50_t291_p0 (h k : ℕ) : ℂ := cexp (-(π * I * k / h))

/-- `T₀ = e^{πi(2a−1)k/h}`. -/
def n50_t291_T0 (h k : ℕ) (a : ℝ) : ℂ := cexp (π * I * (2 * a - 1) * k / h)

/-- `F_k(z) = Σ_{n<k/2} zⁿq₀^{n(n+1)/2}(−q₀; q₀)ₙ`, `q₀ = e^{2πih/k}`. -/
def n50_t291_Fk (h k : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ range (k / 2), z ^ n * V231.zeta h k ^ (n * (n + 1) / 2) * V231.pochN (V231.zeta h k) n

lemma n50_t291_F_eq (q z : ℂ) : n21_F q z = V231.Fz z q := by
  unfold n21_F V231.Fz V231.pochN qPochhammer
  refine tsum_congr fun n ↦ ?_
  rw [mul_comm (q ^ _) (z ^ n)]
  congr 1
  refine prod_congr rfl fun i _ ↦ ?_
  ring

lemma n50_t291_p0_prim {h k : ℕ} (hodd : Odd h) (hk : Even k) (hhk : h.Coprime k) :
    IsPrimitiveRoot (n50_t291_p0 h k) h := by
  obtain ⟨m, rfl⟩ := hk
  have hm : m.Coprime h := by
    have : h.Coprime (2 * m) := by rwa [two_mul]
    exact (Nat.Coprime.coprime_mul_left_right this).symm
  have hprim := Complex.isPrimitiveRoot_exp_of_coprime m h hodd.pos.ne' hm
  have e : n50_t291_p0 h (m + m) = (cexp (2 * π * I * (m / h)))⁻¹ := by
    rw [n50_t291_p0, ← Complex.exp_neg]
    congr 1
    push_cast
    ring
  rw [e]
  exact hprim.inv

lemma n50_t291_x0_inv {h k : ℕ} (hh : 0 < h) (hk : 0 < k) :
    π * I / (((h / k : ℝ)) : ℂ) = π * I * k / h := by
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  push_cast
  field_simp

/-- **v260 Theorem 291** (the exact formula at `q₀ = e^{2πih/k}`, `h` odd, `k` even). With
`x₀ = h/k`, `b = x₀^{1/2}`, `z = e^{2πia}`, `p₀ = e^{−πik/h}`, `T₀ = e^{πi(2a−1)k/h}`:
`F_k(z) = i·P·e^{−πia}·[J(a/b) − I((a−1)/b)·𝒲_{[h]}(T₀; p₀) + p₀T₀·I(a/b)·𝒲_{[h]}(p₀²T₀; p₀)]`,
the state integrals at the real point `x₀`.

[formalises: v260 Theorem 291]

Scope: `F_k(z)` is `n50_t291_Fk` (the finite sum of Theorem 242, `(−q₀; q₀)ₙ = pochN`);
`P = n33_P x₀ = 2^{−1/2}e^{π²/(12t) + t/6}/b`; `I`, `J` at real `x₀` are `n29_FI (π/18)`,
`n29_FJ (π/18)` (lines `e^{−iδ}ℝ`, `δ = 10°`, Faddeev's `Φ_b`, as in Lemma R3); `𝒲_{[h]}` is
`zf_W h`. Every real `a ≤ 1` (the text: `0 < a < 1`) and every even `k > 0` prime to `h` (the
text also assumes `k > h`). -/
theorem n50_t291 {h k : ℕ} (hodd : Odd h) (hk : Even k) (hk0 : 0 < k) (hhk : h.Coprime k)
    {a : ℝ} (ha : a ≤ 1) :
    n50_t291_Fk h k (cexp (2 * π * I * a)) =
      I * n33_P (n50_t291_x0 h k) * cexp (-(π * I * a)) *
        (n29_FJ (π / 18) (n50_t291_x0 h k) (a / z9_b (n50_t291_x0 h k)) -
          n29_FI (π / 18) (n50_t291_x0 h k) ((a - 1) / z9_b (n50_t291_x0 h k)) *
            zf_W h (n50_t291_p0 h k) (n50_t291_T0 h k a) +
          n50_t291_p0 h k * n50_t291_T0 h k a *
            n29_FI (π / 18) (n50_t291_x0 h k) (a / z9_b (n50_t291_x0 h k)) *
            zf_W h (n50_t291_p0 h k) (n50_t291_p0 h k ^ 2 * n50_t291_T0 h k a)) := by
  have hpi := Real.pi_pos
  have hh : 0 < h := hodd.pos
  set x₀ : ℝ := h / k with hx₀def
  have hx₀ : 0 < x₀ := by positivity
  have hx0c : (x₀ : ℂ) ≠ 0 := by exact_mod_cast hx₀.ne'
  have hX : n50_t291_x0 h k = (x₀ : ℂ) := rfl
  rw [hX]
  set δ : ℝ := π / 18
  have hxt := n47_xe_tendsto x₀
  -- `p₀`, `T₀` as values at `x₀`
  have hp0 : n50_t291_p0 h k = cexp (-(π * I / x₀)) := by
    rw [n50_t291_p0, hx₀def, n50_t291_x0_inv hh hk0]
  set Tf : ℂ → ℂ := fun y ↦ n21_p y * cexp (2 * π * I * a / y) with hTf
  have hT0 : Tf x₀ = n50_t291_T0 h k a := by
    simp only [hTf, n21_p_eq, n50_t291_T0, ← Complex.exp_add]
    congr 1
    rw [hx₀def]
    have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
    push_cast
    field_simp
    ring
  have hprim : IsPrimitiveRoot (cexp (-(π * I / x₀))) h := by
    rw [← hp0]; exact n50_t291_p0_prim hodd hk hhk
  -- continuity of `p`, `T` at `x₀`
  have hpc : ContinuousAt n21_p (x₀ : ℂ) := by
    have : n21_p = fun y : ℂ ↦ cexp (-(π * I / y)) := funext n21_p_eq
    rw [this]
    exact ((continuousAt_const.div continuousAt_id hx0c).neg).cexp
  have hTc : ContinuousAt Tf (x₀ : ℂ) :=
    hpc.mul ((continuousAt_const.div continuousAt_id hx0c).cexp)
  have hpt : Tendsto (fun ε ↦ n21_p (n47_xe x₀ ε)) (𝓝[>] 0) (𝓝 (n50_t291_p0 h k)) := by
    have := hpc.tendsto.comp hxt
    rwa [n21_p_eq, ← hp0] at this
  have hTt : Tendsto (fun ε ↦ Tf (n47_xe x₀ ε)) (𝓝[>] 0) (𝓝 (n50_t291_T0 h k a)) := by
    have := hTc.tendsto.comp hxt
    rwa [hT0] at this
  -- `|T| ≤ |p|⁻¹` and `|p²T| ≤ |p|⁻¹` on the path
  have hpn : ∀ ε, ‖n21_p (n47_xe x₀ ε)‖ = Real.exp (-π * ε / (x₀ ^ 2 + ε ^ 2)) := by
    intro ε
    rw [n21_p_eq, div_eq_mul_inv,
      show -(π * I * (n47_xe x₀ ε)⁻¹) = ((-π : ℝ) : ℂ) * I * (n47_xe x₀ ε)⁻¹ by push_cast; ring,
      n50_t291_norm_exp]
  have hTn : ∀ ε, 0 < ε → ‖Tf (n47_xe x₀ ε)‖ ≤ ‖n21_p (n47_xe x₀ ε)‖⁻¹ := by
    intro ε hε
    have hD : 0 < x₀ ^ 2 + ε ^ 2 := by positivity
    have he : ‖cexp (2 * π * I * a / n47_xe x₀ ε)‖ =
        Real.exp (2 * π * a * ε / (x₀ ^ 2 + ε ^ 2)) := by
      rw [div_eq_mul_inv, show 2 * π * I * (a : ℂ) * (n47_xe x₀ ε)⁻¹ =
        ((2 * π * a : ℝ) : ℂ) * I * (n47_xe x₀ ε)⁻¹ by push_cast; ring, n50_t291_norm_exp]
    simp only [hTf, norm_mul, he, hpn, ← Real.exp_neg, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [show -(-π * ε / (x₀ ^ 2 + ε ^ 2)) = π * ε / (x₀ ^ 2 + ε ^ 2) by ring, ← add_div,
      div_le_div_iff_of_pos_right hD]
    have := mul_le_mul_of_nonneg_left ha (mul_pos hpi hε).le
    nlinarith
  have hp1 : ∀ ε, 0 < ε → ‖n21_p (n47_xe x₀ ε)‖ ≤ 1 := fun ε hε ↦ by
    rw [hpn]; refine Real.exp_le_one_iff.2 ?_
    have : 0 < x₀ ^ 2 + ε ^ 2 := by positivity
    rw [neg_mul, neg_div]
    have : 0 ≤ π * ε / (x₀ ^ 2 + ε ^ 2) := by positivity
    linarith
  -- the left side: Theorem 242 of v231
  obtain ⟨t₀, ht₀, C₂, hC₂⟩ := V231.theorem242 k hk0 hk
  have hz : ‖cexp (2 * π * I * a)‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have hq : ∀ ε : ℝ, qOf (n47_xe x₀ ε) = V231.zeta h k * cexp (-((2 * π * ε : ℝ) : ℂ)) := by
    intro ε
    simp only [n47_xe, qOf, V231.zeta, ← Complex.exp_add]
    congr 1
    rw [hx₀def]
    push_cast
    linear_combination (2 * π * ε : ℂ) * I_sq
  have hL : Tendsto (fun ε ↦ n21_F (qOf (n47_xe x₀ ε)) (cexp (2 * π * I * a))) (𝓝[>] 0)
      (𝓝 (n50_t291_Fk h k (cexp (2 * π * I * a)))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hg : Tendsto (fun ε : ℝ ↦ C₂ * (2 * π * ε)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun ε : ℝ ↦ C₂ * (2 * π * ε)) (𝓝 0) (𝓝 (C₂ * (2 * π * 0))) :=
        Continuous.tendsto (by fun_prop) _
      simpa using this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hg
    have hc : (0 : ℝ) < t₀ / (2 * π) := by positivity
    filter_upwards [n47_ev_pos, n47_ev_lt hc] with ε hε hε2
    rw [n50_t291_F_eq, hq]
    have h2 : 2 * π * ε ≤ t₀ := by rw [lt_div_iff₀ (by positivity)] at hε2; linarith
    exact hC₂ h hhk _ hz _ (by positivity) h2
  -- the strip form of Theorem Z on the path
  set RHS : ℂ → ℂ := fun y ↦ I * n33_P y * cexp (-(π * I * a)) *
      (n29_FJ δ y (a / z9_b y) - n29_FI δ y ((a - 1) / z9_b y) * n21_W (n21_p y) (Tf y) +
        n21_p y * Tf y * n29_FI δ y (a / z9_b y) * n21_W (n21_p y) (n21_p y ^ 2 * Tf y))
    with hRHS
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      n21_F (qOf (n47_xe x₀ ε)) (cexp (2 * π * I * a)) = RHS (n47_xe x₀ ε) := by
    filter_upwards [n50_t291_ev_path hx₀] with ε ⟨him, hδ'⟩
    have hδ0 : (0 : ℝ) < δ := by positivity
    have hZ := (n21_thmZ him hδ0 hδ' (a : ℂ)).2.2.1
    have hPP : n21_P (n47_xe x₀ ε) = n33_P (n47_xe x₀ ε) := n21_m_P him
    rw [hZ, hPP]
    have hFI : ∀ u, n29_FI δ (n47_xe x₀ ε) u = n21_I (n47_xe x₀ ε) δ u := fun u ↦ by
      simp [n29_FI, him]
    have hFJ : ∀ u, n29_FJ δ (n47_xe x₀ ε) u = n21_J (n47_xe x₀ ε) δ u := fun u ↦ by
      simp [n29_FJ, him]
    simp only [hRHS, hTf, hFI, hFJ]
  -- the limits of the pieces
  have R3 := (n47_lemmaR3 hx₀).1
  have hb := n47_b_cont hx₀
  have hb0 := n47_b_ne hx₀
  have hu : ∀ c : ℂ, ContinuousAt (fun y ↦ c / z9_b y) (x₀ : ℂ) :=
    fun c ↦ continuousAt_const.div hb hb0
  have hJ := ((R3 _ (hu a)).2.tendsto).comp hxt
  have hI1 := ((R3 _ (hu (a - 1))).1.tendsto).comp hxt
  have hI2 := ((R3 _ (hu a)).1.tendsto).comp hxt
  have hslit : (x₀ : ℂ) ∈ slitPlane := Or.inl (by simpa using hx₀)
  have hP := ((n33_differentiableAt_P hslit).continuousAt.tendsto).comp hxt
  have hprim := n50_t291_p0_prim hodd hk hhk
  have hW1 := n50_t291_W_tendsto hodd hx₀ hprim hp0 hTt
    (by filter_upwards [n47_ev_pos] with ε hε using hTn ε hε)
  have hW2 := n50_t291_W_tendsto hodd hx₀ hprim hp0 ((hpt.pow 2).mul hTt) (by
    filter_upwards [n47_ev_pos] with ε hε
    rw [norm_mul, norm_pow]
    calc ‖n21_p (n47_xe x₀ ε)‖ ^ 2 * ‖Tf (n47_xe x₀ ε)‖ ≤ 1 * ‖Tf (n47_xe x₀ ε)‖ := by
          gcongr; exact pow_le_one₀ (norm_nonneg _) (hp1 ε hε)
      _ ≤ _ := by rw [one_mul]; exact hTn ε hε)
  have hR := ((tendsto_const_nhds (x := I)).mul hP).mul (tendsto_const_nhds
    (x := cexp (-(π * I * a)))) |>.mul
      ((hJ.sub (hI1.mul hW1)).add (((hpt.mul hTt).mul hI2).mul hW2))
  exact tendsto_nhds_unique hL (hR.congr' (key.mono fun ε h ↦ h.symm))

end MockTheta.N50
