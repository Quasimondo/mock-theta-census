module

public import MockTheta.N37Y
import Mathlib.Tactic

/-!
# v35 Theorem Y′: the exact formula on parallel lines

Notation of v34, v35 (`MockTheta.N37Defs`, `MockTheta.N34LDefs`). For `Im x > 0`, `κ = c₀ + x/2`,
`k ∈ ℤ` with `κ + kx ∉ Σ(x)` there is a line `e^{−iδ}(ih₀ + ℝ)` admissible for the strip `k`
(Lemma L (i)), and `J_k` is the kernel integral along it (`n33_m_Jup x c₀ δ h₀`).

* `n54_y_tsum_shift`: `Σ_{n≥k} f(n) = Σ_{n≥0} f(n) − Σ_{0≤n<k} f(n)` (read as `+ Σ_{k≤n<0}` for
  `k < 0`) for a function `f : ℤ → ℂ` summable on `ℕ`;
* `n54_y_Ybr`: the bracket
  `J_k(a₁/b) − w̃·I((a₁−1)/b)·𝔉(−T, w̃p; p²) + w̃pT·I(a₁/b)·𝔉(−p²T, w̃p; p²)`;
* `n54_y_thmYp_offP`: Theorem Y′ for `κ ∉ P`, from Theorem Y for all `c₀` (`n37_Y_all`, with the
  continuation `𝒥` of Proposition M (i)) and `𝒥 = ν·J_k + Σ_{0≤n<k} t_n` (`n34_mc_cJ_eq`);
* `n54_y_thmYp_onP`: at the poles `κ ∈ P` of `ν` as a limit;
* `n54_y_thmYp`: **Theorem Y′** of v35.
-/

@[expose] public section

open Complex Set Filter Topology Finset
open scoped Real QTheory

noncomputable section

namespace MockTheta.N54

open MockTheta.Z9 MockTheta.N21 MockTheta.N28 MockTheta.N33 MockTheta.N34 MockTheta.N37
  QSeries.Analytic

variable {x : ℂ}

lemma n54_y_sum_Ico (f : ℤ → ℂ) (a : ℤ) (m : ℕ) :
    ∑ n ∈ Ico a (a + m), f n = ∑ i ∈ range m, f (a + i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, ← Finset.Ico_union_Ico_eq_Ico (b := a + m) (by omega)
      (by omega), Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
    rw [show a + ((m + 1 : ℕ) : ℤ) = a + m + 1 by push_cast; ring]
    rw [Finset.Ico_add_one_right_eq_Icc, Finset.Icc_self, Finset.sum_singleton]

/-- `Σ_{n≥k} f(n) = Σ_{n≥0} f(n) − Σ_{0≤n<k} f(n)`, with `Σ_{0≤n<k}` read as `−Σ_{k≤n<0}` for
`k < 0`. -/
theorem n54_y_tsum_shift (f : ℤ → ℂ) (hs : Summable fun n : ℕ ↦ f n) (k : ℤ) :
    Summable (fun n : ℕ ↦ f (k + n)) ∧
      ∑' n : ℕ, f (k + n) = ∑' n : ℕ, f n -
        (if 0 ≤ k then ∑ n ∈ Ico 0 k, f n else -∑ n ∈ Ico k 0, f n) := by
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m := ⟨k.toNat, by omega⟩
    have e : ∀ n : ℕ, f ((m : ℤ) + n) = f ((n + m : ℕ) : ℤ) := fun n ↦ by push_cast; ring_nf
    simp only [e, hk, ↓reduceIte]
    refine ⟨(summable_nat_add_iff m).2 hs, ?_⟩
    have h := hs.sum_add_tsum_nat_add m
    have h2 := n54_y_sum_Ico f 0 m
    simp only [zero_add] at h2
    rw [h2, ← h]
    ring
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = -(m : ℤ) := ⟨(-k).toNat, by omega⟩
    have hk' : ¬ 0 ≤ k := by omega
    simp only [hk', ↓reduceIte, sub_neg_eq_add]
    set g : ℕ → ℂ := fun n ↦ f (k + n)
    have e : ∀ n : ℕ, g (n + m) = f n := fun n ↦ by
      simp only [g, hm]; push_cast; ring_nf
    have hg : Summable g := (summable_nat_add_iff m).1 (by simpa only [e] using hs)
    refine ⟨hg, ?_⟩
    have h := hg.sum_add_tsum_nat_add m
    simp only [e] at h
    have h2 := n54_y_sum_Ico f k m
    rw [show k + (m : ℤ) = 0 by omega] at h2
    rw [h2]
    linear_combination -h

/-- The bracket of Theorem Y′ on the line `(δ, h₀)`. -/
def n54_y_Ybr (x : ℂ) (δ h₀ : ℝ) (a c₀ : ℂ) : ℂ :=
  n33_m_Jup x c₀ δ h₀ ((a - c₀) / z9_b x) -
    n37_wt x c₀ * n21_I x δ ((a - c₀ - 1) / z9_b x) *
      n37_F (-n37_T x a) (n37_wt x c₀ * n21_p x) (n21_p x ^ 2) +
    n37_wt x c₀ * n21_p x * n37_T x a * n21_I x δ ((a - c₀) / z9_b x) *
      n37_F (-(n21_p x ^ 2 * n37_T x a)) (n37_wt x c₀ * n21_p x) (n21_p x ^ 2)

lemma n54_y_t_summable (hx : 0 < x.im) (a c₀ : ℂ) :
    Summable fun n : ℕ ↦ n34_l_t x a c₀ n := by
  have h := (n37_F_summable (z9_norm_Q_lt_one hx) (cexp (2 * π * I * a))
    (n34_l_yv x c₀)).of_norm
  simpa only [n37_F_eq_t] using h

lemma n54_y_F_eq_tsum (a c₀ : ℂ) :
    n37_F (cexp (2 * π * I * a)) (n34_l_yv x c₀) (z9_Q x) = ∑' n : ℕ, n34_l_t x a c₀ n := by
  unfold n37_F
  simp only [n37_F_eq_t]

/-- `Σ_{n≥k} t_n = 𝔉(z, y; q) − Σ_{0≤n<k} t_n`. -/
lemma n54_y_tail (hx : 0 < x.im) (a c₀ : ℂ) (k : ℤ) :
    Summable (fun n : ℕ ↦ n34_l_t x a c₀ (k + n)) ∧
      ∑' n : ℕ, n34_l_t x a c₀ (k + n) =
        n37_F (cexp (2 * π * I * a)) (n34_l_yv x c₀) (z9_Q x) - n34_mc_tsum x a c₀ k := by
  obtain ⟨h1, h2⟩ := n54_y_tsum_shift (fun n ↦ n34_l_t x a c₀ n) (n54_y_t_summable hx a c₀) k
  exact ⟨h1, by rw [h2, n54_y_F_eq_tsum]; rfl⟩

lemma n54_y_delta_lt (hx : 0 < x.im) {c₀ : ℂ} {k : ℤ} {δ h₀ : ℝ}
    (hadm : n34_l_adm x c₀ k δ h₀) : δ < π / 2 - arg (z9_b x) := by
  have := hadm.2.1
  rwa [abs_of_pos (z9_arg_b hx).1] at this

/-- Theorem Y′ off the poles of `ν`. -/
theorem n54_y_thmYp_offP (hx : 0 < x.im) {a c₀ : ℂ} {k : ℤ} {δ h₀ : ℝ}
    (hadm : n34_l_adm x c₀ k δ h₀) (hg : n34_mc_good x c₀) :
    ∑' n : ℕ, n34_l_t x a c₀ (k + n) = n34_l_nu x a c₀ * n54_y_Ybr x δ h₀ a c₀ := by
  rw [(n54_y_tail hx a c₀ k).2, n37_Y_all hx hadm.1 (n54_y_delta_lt hx hadm) a hg]
  unfold n37_Yrhs n37_i0 n37_i1 n54_y_Ybr
  simp only [n34_mc_cJ_eq hx hadm hg, n34_mc_G]
  ring

/-- Theorem Y′ at a pole `κ ∈ P` of `ν`, as a limit, where `Σ_{n≥k} t_n` is defined. -/
theorem n54_y_thmYp_onP (hx : 0 < x.im) {a c₀ : ℂ} {k : ℤ} {δ h₀ : ℝ}
    (hadm : n34_l_adm x c₀ k δ h₀) (hP : c₀ + x / 2 ∈ n34_mc_P x)
    (hpole : ∀ m : ℤ, k ≤ m → m < 0 → 1 - n34_l_yv x c₀ * z9_Q x ^ m ≠ 0) :
    Tendsto (fun c ↦ n34_l_nu x a c * n54_y_Ybr x δ h₀ a c) (𝓝[≠] c₀)
      (𝓝 (∑' n : ℕ, n34_l_t x a c₀ (k + n))) := by
  have hF : Continuous fun c ↦ n37_F (cexp (2 * π * I * a)) (n34_l_yv x c) (z9_Q x) :=
    ((n37_F_diff (z9_norm_Q_lt_one hx) _).comp n34_mc_yv_diff).continuous
  have hT : ContinuousAt (fun c ↦ n34_mc_tsum x a c k) c₀ := by
    have h := (n34_mc_tsum_diff (x := x) k (a, c₀) hpole).continuousAt
    exact h.comp (f := fun c ↦ (a, c)) (by fun_prop)
  have hL : ContinuousAt (fun c ↦ ∑' n : ℕ, n34_l_t x a c (k + n)) c₀ := by
    have e : (fun c ↦ ∑' n : ℕ, n34_l_t x a c (k + n)) = fun c ↦
        n37_F (cexp (2 * π * I * a)) (n34_l_yv x c) (z9_Q x) - n34_mc_tsum x a c k :=
      funext fun c ↦ (n54_y_tail hx a c k).2
    rw [e]
    exact hF.continuousAt.sub hT
  refine (hL.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  have hopen : ∀ᶠ c in 𝓝 c₀, n34_l_adm x c k δ h₀ :=
    (n34_l_g_adm_isOpen x k δ h₀).mem_nhds hadm
  have hball : ∀ᶠ c in 𝓝 c₀, ‖c - c₀‖ < min x.im 1 := by
    have := Metric.ball_mem_nhds c₀ (lt_min hx one_pos)
    filter_upwards [this] with c hc using by rwa [Metric.mem_ball, dist_eq_norm] at hc
  filter_upwards [nhdsWithin_le_nhds hopen, nhdsWithin_le_nhds hball,
    self_mem_nhdsWithin] with c hc hd hne
  have hcP : c + x / 2 ∉ n34_mc_P x := by
    intro hc'
    apply hne
    rw [Set.mem_singleton_iff]
    have := n37_P_sep hx hc' hP (by rwa [show c + x / 2 - (c₀ + x / 2) = c - c₀ by ring])
    linear_combination this
  exact n54_y_thmYp_offP (a := a) hx hc (n34_mc_good_of hx hcP)

/-- **Theorem Y′** of v35. Let `Im x > 0`, `a, κ ∈ ℂ` and `k ∈ ℤ` with `κ + k·x ∉ Σ(x)`. Then a
line admissible for the strip `k` exists, and for every such line
`Σ_{n≥k} zⁿq^{n(n+1)/2}(y; q)ₙ =
ν(a)·[J_k(a₁/b) − w̃·I((a₁−1)/b)·𝔉(−T, w̃p; p²) + w̃·p·T·I(a₁/b)·𝔉(−p²T, w̃p; p²)]`;
for `k = 0` the left side is `𝔉(z, y; q)`.

Scope: `κ = c₀ + x/2`; `Σ(x)` is `n34_l_Sigma x`; the lines are `e^{−iδ}(ih₀ + ℝ)` with
`n34_l_adm x c₀ k δ h₀`, `J_k` = `n33_m_Jup x c₀ δ h₀` and `I` = `n21_I x δ` on the parallel line
through `0` (same `δ`); `(y; q)ₙ` for `n < 0` is `1/(yqⁿ; q)_{−n}` (`n34_l_poch`); the left side is
`∑' n : ℕ, t_{k+n}` (summable). The identity is stated off the poles `P` of `ν`
(`κ ∉ n34_mc_P x`); at `κ ∈ P` it holds as the limit `c → c₀`, wherever `Σ_{n≥k} t_n` has no pole
at `c₀` (`1 − yqᵐ ≠ 0` for `k ≤ m < 0`; automatic for `k ≥ 0`). For `k < 0` the identity at a pole
`y = qʲ` of the left side is the equality of Lean's values (`(0)⁻¹ = 0`), not of meromorphic
functions; the text states it as an identity of meromorphic functions. The proof: Theorem Y for
all `c₀` with the continued `𝒥` (`n37_Y_all`) and `𝒥 = ν·J_k + Σ_{0≤n<k} t_n`.
[formalises: v35 Theorem Y′] -/
theorem n54_y_thmYp (hx : 0 < x.im) (a c₀ : ℂ) (k : ℤ)
    (hS : c₀ + x / 2 + k * x ∉ n34_l_Sigma x) :
    (∃ δ h₀ : ℝ, n34_l_adm x c₀ k δ h₀) ∧
    Summable (fun n : ℕ ↦ n34_l_t x a c₀ (k + n)) ∧
    (k = 0 → ∑' n : ℕ, n34_l_t x a c₀ (k + n) =
      n37_F (cexp (2 * π * I * a)) (n34_l_yv x c₀) (z9_Q x)) ∧
    ∀ δ h₀ : ℝ, n34_l_adm x c₀ k δ h₀ →
      (c₀ + x / 2 ∉ n34_mc_P x →
        ∑' n : ℕ, n34_l_t x a c₀ (k + n) = n34_l_nu x a c₀ * n54_y_Ybr x δ h₀ a c₀) ∧
      (c₀ + x / 2 ∈ n34_mc_P x →
        (∀ m : ℤ, k ≤ m → m < 0 → 1 - n34_l_yv x c₀ * z9_Q x ^ m ≠ 0) →
        Tendsto (fun c ↦ n34_l_nu x a c * n54_y_Ybr x δ h₀ a c) (𝓝[≠] c₀)
          (𝓝 (∑' n : ℕ, n34_l_t x a c₀ (k + n)))) := by
  refine ⟨(n34_l_lemmaL_i hx c₀ k).2 hS, (n54_y_tail hx a c₀ k).1, fun hk ↦ ?_,
    fun δ h₀ hadm ↦ ⟨fun hP ↦ n54_y_thmYp_offP hx hadm (n34_mc_good_of hx hP),
      fun hP hpole ↦ n54_y_thmYp_onP hx hadm hP hpole⟩⟩
  rw [(n54_y_tail hx a c₀ k).2, hk, n34_mc_tsum_zero, sub_zero]

end MockTheta.N54
