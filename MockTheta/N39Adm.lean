module

public import MockTheta.N34LMCont
public import MockTheta.N34EDef
import Mathlib.Tactic

/-!
# Admissible lines on the whole cut plane

For `x ∈ ℂ \ (−∞, 0]`, `b = √x` (`z9_b x`, `Re b > 0`), the notation of `MockTheta.N34LDefs`:
heights `h(y) = Im(y·e^{iδ})` (`n28_ht`), kernel poles `s_n` (`n34_l_s`), `c_b` (`n34_l_cb`),
admissibility for the strip `k` (`n34_l_adm`).

* `n39_ht_cb_neg`: `h(−c_b) < 0` for every admissible direction;
* `n39_good_of_ht`: a point above the height of `−c_b` is not a zero of `Φ_b`;
* `n39_line_good`, `n39_ker_ne`: an admissible line contains no zero of `Φ_b` and no kernel pole;
* `n39_s_good`: the kernel poles `s_n`, `n ≥ k`, are not zeros of `Φ_b`;
* `n39_dom_open`: admissibility is an open condition in `(x, c₀)` on the cut plane;
* `n39_exists_chart`: every `(x, c₀)` has admissible lines with `h₀ ≥ 0`, for arbitrarily large
  `k`, avoiding two given directions;
* `n39_P_iff`: `−s₀` is not a zero of `Φ_b` iff `κ = c₀ + x/2 ∉ P`.
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N39

open MockTheta.Z9 MockTheta.N28 MockTheta.N29 MockTheta.N33 MockTheta.N34

variable {x c₀ : ℂ} {k : ℤ} {δ h₀ : ℝ}

/-- `−c_b = (−½)·ib + (−½)·i/b`. -/
lemma n39_neg_cb (x : ℂ) :
    -n34_l_cb x = ((-(1 / 2) : ℝ) : ℂ) * (I * z9_b x) + ((-(1 / 2) : ℝ) : ℂ) * (I / z9_b x) := by
  rw [n34_l_cb]; push_cast; ring

theorem n39_ht_cb_neg (hx : x ∈ slitPlane) (hδ : 0 < δ) (hδ' : δ < π / 2 - |arg (z9_b x)|) :
    n28_ht δ (-n34_l_cb x) < 0 := by
  obtain ⟨hA, hB⟩ := n33_m_ht_pos (n33_b_ne hx) hδ hδ'
  rw [n39_neg_cb, n33_m_ht_add, n33_m_ht_smul, n33_m_ht_smul]
  nlinarith

theorem n39_good_of_ht (hx : x ∈ slitPlane) (hδ : 0 < δ) (hδ' : δ < π / 2 - |arg (z9_b x)|)
    {y : ℂ} (h : n28_ht δ (-n34_l_cb x) < n28_ht δ y) : n29_good x y := by
  intro m n hy
  set b := z9_b x
  obtain ⟨hA, hB⟩ := n33_m_ht_pos (n33_b_ne hx) hδ hδ'
  have e2 : y = ((-(m + 1 / 2) : ℝ) : ℂ) * (I / b) + ((-(n + 1 / 2) : ℝ) : ℂ) * (I * b) := by
    rw [hy]; push_cast; ring
  rw [n39_neg_cb, e2, n33_m_ht_add, n33_m_ht_add, n33_m_ht_smul, n33_m_ht_smul, n33_m_ht_smul,
    n33_m_ht_smul] at h
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith [mul_nonneg hm hB.le, mul_nonneg hn hA.le]

/-- The point `y₀ + s·e^{−iδ}` of the line has height `h₀`. -/
lemma n39_ht_line (δ h₀ s : ℝ) : n28_ht δ (n33_m_y0 δ h₀ + s * cexp (-(δ * I))) = h₀ :=
  n33_m_ht_line δ h₀ s

theorem n39_line_good (hx : x ∈ slitPlane) (ha : n34_l_adm x c₀ k δ h₀) (s : ℝ) :
    n29_good x (n33_m_y0 δ h₀ + s * cexp (-(δ * I))) := by
  obtain ⟨hδ, hδ', -, h2, -⟩ := ha
  exact n39_good_of_ht hx hδ hδ' (by rw [n39_ht_line]; exact h2)

/-- A zero of the kernel denominator `1 + e^{2πy/b}/w̃` is a kernel pole `s_j`. -/
lemma n39_ker_zero (hx : x ∈ slitPlane) {y : ℂ}
    (h0 : 1 + cexp (2 * π * y / z9_b x) / cexp (2 * π * I * c₀ / x) = 0) :
    ∃ j : ℤ, y = n34_l_s x c₀ j := by
  set b := z9_b x
  have hb := n33_b_ne hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h3 : cexp (2 * π * y / b - 2 * π * I * c₀ / x - π * I) = 1 := by
    rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_pi_mul_I]
    have : cexp (2 * π * y / b) / cexp (2 * π * I * c₀ / x) = -1 := by linear_combination h0
    rw [this]; norm_num
  obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.1 h3
  refine ⟨j, ?_⟩
  have e3 : 2 * π * y / b = j * (2 * π * I) + 2 * π * I * c₀ / x + π * I := by
    linear_combination hj
  have e4 : y = b / (2 * π) * (2 * π * y / b) := by
    field_simp; exact (mul_div_cancel_right₀ y hb).symm
  rw [e4, e3, n34_l_s]; field_simp; ring

/-- `h(s_n) = h(s_k) + (n − k)·h(ib)`. -/
lemma n39_ht_s_sub (δ : ℝ) (x c₀ : ℂ) (n k : ℤ) :
    n28_ht δ (n34_l_s x c₀ n) =
      n28_ht δ (n34_l_s x c₀ k) + ((n : ℝ) - k) * n28_ht δ (I * z9_b x) := by
  have e : n34_l_s x c₀ n = n34_l_s x c₀ k + (((n : ℝ) - k : ℝ) : ℂ) * (I * z9_b x) := by
    unfold n34_l_s; push_cast; ring
  rw [e, n33_m_ht_add, n33_m_ht_smul]

/-- On an admissible line, `h(s_n) < h₀` for `n < k` and `h₀ < h(s_n)` for `n ≥ k`. -/
lemma n39_ht_s_side (hx : x ∈ slitPlane) (ha : n34_l_adm x c₀ k δ h₀) (n : ℤ) :
    (n ≤ k - 1 → n28_ht δ (n34_l_s x c₀ n) < h₀) ∧ (k ≤ n → h₀ < n28_ht δ (n34_l_s x c₀ n)) := by
  obtain ⟨hδ, hδ', h1, -, h3⟩ := ha
  have hI := (n33_m_ht_pos (n33_b_ne hx) hδ hδ').1
  constructor
  · intro hn
    have hs := n39_ht_s_sub δ x c₀ n (k - 1)
    have hn' : ((n : ℝ) - ((k - 1 : ℤ) : ℝ)) ≤ 0 := by
      have : ((n : ℤ) : ℝ) ≤ ((k - 1 : ℤ) : ℝ) := by exact_mod_cast hn
      linarith
    nlinarith
  · intro hn
    have hs := n39_ht_s_sub δ x c₀ n k
    have hn' : 0 ≤ ((n : ℝ) - k) := by
      have : (k : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    nlinarith

theorem n39_ker_ne (hx : x ∈ slitPlane) (ha : n34_l_adm x c₀ k δ h₀) (s : ℝ) :
    1 + cexp (2 * π * (n33_m_y0 δ h₀ + s * cexp (-(δ * I))) / z9_b x) /
      cexp (2 * π * I * c₀ / x) ≠ 0 := by
  intro h0
  obtain ⟨j, hj⟩ := n39_ker_zero hx h0
  have hh := n39_ht_line δ h₀ s
  rw [hj] at hh
  obtain ⟨h1, h2⟩ := n39_ht_s_side hx ha j
  rcases le_or_gt k j with hn | hn
  · exact (h2 hn).ne' hh
  · exact (h1 (by omega)).ne hh

theorem n39_s_good (hx : x ∈ slitPlane) (ha : n34_l_adm x c₀ k δ h₀) {n : ℤ} (hn : k ≤ n) :
    n29_good x (n34_l_s x c₀ n) := by
  have h := (n39_ht_s_side hx ha n).2 hn
  obtain ⟨hδ, hδ', -, h2, -⟩ := ha
  exact n39_good_of_ht hx hδ hδ' (h2.trans h)

theorem n39_dom_open (k : ℤ) (δ h₀ : ℝ) :
    IsOpen {p : ℂ × ℂ | p.1 ∈ slitPlane ∧ n34_l_adm p.1 p.2 k δ h₀} := by
  refine isOpen_iff_mem_nhds.2 fun p ⟨hp, hδ, hδ', h1, h2, h3⟩ ↦ ?_
  have hp0 : p.1 ≠ 0 := slitPlane_ne_zero hp
  have hb0 := n33_b_ne hp
  have hfst : ContinuousAt (fun q : ℂ × ℂ ↦ q.1) p := continuous_fst.continuousAt
  have hb : ContinuousAt (fun q : ℂ × ℂ ↦ z9_b q.1) p :=
    (n33_differentiableAt_b hp).continuousAt.comp hfst
  have harg : ContinuousAt (fun q : ℂ × ℂ ↦ π / 2 - |arg (z9_b q.1)|) p :=
    continuousAt_const.sub ((n33_continuousAt_arg_b hp).comp hfst).abs
  have hs : ∀ n : ℤ, ContinuousAt (fun q : ℂ × ℂ ↦ n28_ht δ (n34_l_s q.1 q.2 n)) p := by
    intro n
    simp only [n28_ht, n34_l_s]
    refine continuous_im.continuousAt.comp ((hb.mul ?_).mul continuousAt_const)
    exact continuousAt_const.add ((continuousAt_const.mul continuous_snd.continuousAt).div
      hfst hp0)
  have hcb : ContinuousAt (fun q : ℂ × ℂ ↦ n28_ht δ (-n34_l_cb q.1)) p := by
    simp only [n28_ht, n34_l_cb]
    refine continuous_im.continuousAt.comp (ContinuousAt.mul ?_ continuousAt_const)
    exact ((continuousAt_const.mul (hb.add (continuousAt_const.div hb hb0))).div
      continuousAt_const two_ne_zero).neg
  filter_upwards [(isOpen_slitPlane.preimage continuous_fst).mem_nhds hp,
    continuousAt_const.eventually_lt harg hδ', (hs (k - 1)).eventually_lt continuousAt_const h1,
    hcb.eventually_lt continuousAt_const h2, continuousAt_const.eventually_lt (hs k) h3]
    with q k1 k2 k3 k4 k5
  exact ⟨k1, hδ, k2, k3, k4, k5⟩

/-- Among `M/2, M/3, M/4` one differs from both `δ₁` and `δ₂`. -/
lemma n39_exists_dir {M : ℝ} (hM : 0 < M) (δ₁ δ₂ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < M ∧ δ ≠ δ₁ ∧ δ ≠ δ₂ := by
  by_cases h2 : M / 2 ≠ δ₁ ∧ M / 2 ≠ δ₂
  · exact ⟨M / 2, by linarith, by linarith, h2.1, h2.2⟩
  by_cases h3 : M / 3 ≠ δ₁ ∧ M / 3 ≠ δ₂
  · exact ⟨M / 3, by linarith, by linarith, h3.1, h3.2⟩
  refine ⟨M / 4, by linarith, by linarith, ?_, ?_⟩ <;>
  · intro h4
    simp only [not_and_or, not_not] at h2 h3
    rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> linarith

theorem n39_exists_chart (hx : x ∈ slitPlane) (c₀ : ℂ) (δ₁ δ₂ : ℝ) (K : ℤ) :
    ∃ k : ℤ, K ≤ k ∧ ∃ δ h₀ : ℝ, δ ≠ δ₁ ∧ δ ≠ δ₂ ∧ 0 ≤ h₀ ∧ n34_l_adm x c₀ k δ h₀ := by
  have hM : 0 < π / 2 - |arg (z9_b x)| := by linarith [n33_abs_arg_b hx]
  obtain ⟨δ, hδ, hδ', hd1, hd2⟩ := n39_exists_dir hM δ₁ δ₂
  have hI := (n33_m_ht_pos (n33_b_ne hx) hδ hδ').1
  have hcb := n39_ht_cb_neg hx hδ hδ'
  set A := n28_ht δ (n34_l_s x c₀ 0)
  set B := n28_ht δ (I * z9_b x)
  set k := max K (⌈-A / B⌉ + 1)
  have hk : (⌈-A / B⌉ : ℝ) + 1 ≤ k := by exact_mod_cast le_max_right K (⌈-A / B⌉ + 1)
  have hc := Int.le_ceil (-A / B)
  have hkA : -A / B < k := by linarith
  rw [div_lt_iff₀ hI] at hkA
  have hsk : n28_ht δ (n34_l_s x c₀ k) = A + k * B := by
    rw [n39_ht_s_sub δ x c₀ k 0]; push_cast; ring
  have hsk1 : n28_ht δ (n34_l_s x c₀ (k - 1)) = A + k * B - B := by
    rw [n39_ht_s_sub δ x c₀ (k - 1) 0]; push_cast; ring
  refine ⟨k, le_max_left _ _, δ, (max (n28_ht δ (n34_l_s x c₀ (k - 1))) 0 +
    n28_ht δ (n34_l_s x c₀ k)) / 2, hd1, hd2, ?_, hδ, hδ', ?_, ?_, ?_⟩ <;>
  · have := le_max_left (n28_ht δ (n34_l_s x c₀ (k - 1))) 0
    have := le_max_right (n28_ht δ (n34_l_s x c₀ (k - 1))) 0
    have : max (n28_ht δ (n34_l_s x c₀ (k - 1))) 0 < n28_ht δ (n34_l_s x c₀ k) :=
      max_lt (by rw [hsk, hsk1]; linarith) (by rw [hsk]; linarith)
    linarith

theorem n39_P_iff (hx : x ∈ slitPlane) (c₀ : ℂ) :
    n29_good x (-n34_l_s x c₀ 0) ↔ c₀ + x / 2 ∉ n34_mc_P x := by
  have hb := n33_b_ne hx
  have hb2 := n33_b_sq hx
  have hx0 := slitPlane_ne_zero hx
  -- `−s₀ = −i((m + ½)/b + (n + ½)b)` iff `c₀ + x/2 = (n + ½)x + m + ½`
  have key : ∀ m n : ℕ, -n34_l_s x c₀ 0 = -(I * ((m + 1 / 2) / z9_b x + (n + 1 / 2) * z9_b x)) ↔
      c₀ + x / 2 = ((n : ℂ) + 1 / 2) * x + m + 1 / 2 := by
    intro m n
    unfold n34_l_s
    rw [neg_inj]
    generalize z9_b x = b at hb hb2
    subst hb2
    constructor
    · intro h
      have h' : b * (b * (I * ((0 : ℤ) + 1 / 2) + I * c₀ / b ^ 2)) =
          b * (I * ((m + 1 / 2) / b + (n + 1 / 2) * b)) := by rw [h]
      field_simp at h'
      push_cast at h'
      linear_combination h' / 2
    · intro h
      have hc : c₀ = ((n : ℂ) + 1 / 2) * b ^ 2 + m + 1 / 2 - b ^ 2 / 2 := by
        linear_combination h
      rw [hc]
      field_simp
      push_cast
      ring
  constructor
  · rintro hg ⟨m, n, hmn⟩
    exact hg n m ((key n m).2 hmn)
  · intro hP m n h
    exact hP ⟨n, m, (key m n).1 h⟩

end MockTheta.N39
