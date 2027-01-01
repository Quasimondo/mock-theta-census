module

public import MockTheta.N75DT178
import Mathlib.Tactic

/-!
# v177 Theorem 178: the statement

From the block identity (`n75_d_block178`) and the abstract Theorem 175 (`n75_d_y_thm175`) for each
residue `r < N` at `T = N²t`: `I_n = Σ_r c_r I_{n,r}` (`n75_d_I178_eq`), and the bounds and the
limit of Theorem 178 (`n75_d_thm178`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.N60

/-- `M_{a,b/N}(n·N²t) = M_{a,b}(N·nt)`. -/
lemma n75_d_M_scale (a b : ℝ) {N : ℕ} (hN : 0 < N) (n : ℕ) (t : ℝ) :
    n75_d_M a (b / N) (n * (N ^ 2 * t)) = n75_d_M a b (N * (n * t)) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold n75_d_M n75_d_G
  congr 1; funext u; congr 2; field_simp

/-- `‖c_r‖ ≤ e^{|E₁(r)|}·e^{|b|N·nt}` for `0 < t ≤ 1`, `r < N`. -/
lemma n75_d_norm_c178 {N : ℕ} {ζ : ℂ} (hN : 0 < N) (hζ : IsPrimitiveRoot ζ N) (a b d : ℤ)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (n : ℕ) {r : ℕ} (hr : r < N) :
    ‖n75_d_c178 ζ a b d t n r‖ ≤
      Real.exp |(n75_d_E1 a d r : ℝ)| * Real.exp (|(b : ℝ)| * N * (n * t)) := by
  have h1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hN.ne'
  rw [n75_d_c178, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_zpow,
    h1, one_zpow, one_mul, Complex.norm_exp, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have e : (-((t : ℂ) * (((n75_d_E1 a d r + b * r * n : ℤ) : ℝ) : ℂ))).re =
      -(t * n75_d_E1 a d r) - b * r * (n * t) := by
    push_cast; simp; ring
  rw [e]
  have hnt : 0 ≤ (n : ℝ) * t := by positivity
  have h2 : -(t * (n75_d_E1 a d r : ℝ)) ≤ |(n75_d_E1 a d r : ℝ)| := by
    have := neg_abs_le (n75_d_E1 a d r : ℝ)
    have h3 : |t * (n75_d_E1 a d r : ℝ)| ≤ |(n75_d_E1 a d r : ℝ)| := by
      rw [abs_mul, abs_of_pos ht]
      exact mul_le_of_le_one_left (abs_nonneg _) ht1
    linarith [neg_abs_le (t * (n75_d_E1 a d r : ℝ))]
  have h3 : -((b : ℝ) * r * (n * t)) ≤ |(b : ℝ)| * N * (n * t) := by
    have hr' : (r : ℝ) ≤ N := by exact_mod_cast hr.le
    have h4 : -((b : ℝ) * r) ≤ |(b : ℝ)| * N := by
      have := neg_abs_le (b : ℝ)
      calc -((b : ℝ) * r) ≤ |(b : ℝ)| * r := by
            rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_le_abs _) (by positivity)
        _ ≤ |(b : ℝ)| * N := mul_le_mul_of_nonneg_left hr' (abs_nonneg _)
    nlinarith
  linarith

/-- The final arithmetic of the uniform limit. -/
lemma n75_d_arith178 {K₂ K₃ EV ε t : ℝ} (hK₂ : 0 ≤ K₂) (hK₃ : 0 ≤ K₃) (hEV : 0 < EV)
    (hε : 0 < ε) (ht : 0 ≤ t) (htε : t ≤ ε / (2 * (2 * K₃ + 1) * EV)) :
    K₂ * EV * (ε / (2 * (K₂ + 1) * EV)) + EV * K₃ * (2 * t) ≤ ε := by
  have h1 : K₂ * EV * (ε / (2 * (K₂ + 1) * EV)) ≤ ε / 2 := by
    rw [show K₂ * EV * (ε / (2 * (K₂ + 1) * EV)) = ε / 2 * (K₂ / (K₂ + 1)) by
      field_simp]
    have : K₂ / (K₂ + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith
  have h2 : EV * K₃ * (2 * t) ≤ ε / 2 := by
    rw [le_div_iff₀ (by positivity)] at htε
    nlinarith
  linarith

section Main

variable {N : ℕ} [NeZero N] (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {a b d : ℤ}
  (ha : 1 ≤ a) (had : Even (a + d))
include hN hζ ha had

omit [NeZero N] in
lemma n75_d_gen178 (r : ℕ) (hr : r < N) : ∃ C C₁ : ℝ, 0 < C ∧ 0 < C₁ ∧
      (∀ T : ℝ, 0 < T → T ≤ 1 → ∀ n : ℕ,
        Summable (fun k : ℕ ↦ (-1 : ℂ) ^ k *
          n75_d_y_g (n75_d_Pr N ζ r) a (b / N) (n75_d_dr N a d r) T n k) ∧
        ‖n75_d_y_L (n75_d_Pr N ζ r) a (b / N) (n75_d_dr N a d r) T n‖ ≤
          C * Real.exp ((b / N : ℝ) * (n * T) / 2) ∧
        ‖n75_d_y_I (n75_d_Pr N ζ r) a (b / N) (n75_d_dr N a d r) T n -
          n75_d_y_L (n75_d_Pr N ζ r) a (b / N) (n75_d_dr N a d r) T n‖ ≤
          C / T * Real.exp (C₁ * (n * T)) *
            Real.exp ((n75_d_M a (b / N) (n * T) - π ^ 2 / (2 * a + 1)) / T)) ∧
      (∀ V : ℝ, 0 ≤ V → ∀ ε : ℝ, 0 < ε → ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ T : ℝ, 0 < T → T ≤ t₁ →
        ∀ n : ℕ, (n : ℝ) * T ≤ V →
          ‖n75_d_y_L (n75_d_Pr N ζ r) a (b / N) (n75_d_dr N a d r) T n -
            qPochhammer (-ζ) ζ r / (1 + 2 * (Real.exp (-((b / N : ℝ) * (n * T))) : ℂ))‖ ≤ ε) := by
  have : n75_d_y_Hyp (n75_d_Pr N ζ r) := n75_d_Pr_hyp hN hζ hr
  exact n75_d_y_thm175 (a : ℝ) (b / N) (n75_d_dr N a d r) (by exact_mod_cast ha)
    (n75_d_Pr_asy hN hζ r)

/-- `I_n = Σ_r c_r I_{n,r}`, and `Σ_m` converges absolutely by residue classes. -/
lemma n75_d_I178_eq {t : ℝ} (ht : 0 < t) (ht1 : (N : ℝ) ^ 2 * t ≤ 1) (n : ℕ) :
    Summable (n75_d_F178 ζ a b d t n) ∧
    n75_d_I178 ζ a b d t n = ∑ j : ZMod N, n75_d_c178 ζ a b d t n j.val *
      n75_d_y_I (n75_d_Pr N ζ j.val) a (b / N) (n75_d_dr N a d j.val) (N ^ 2 * t) n := by
  have hT : (0 : ℝ) < N ^ 2 * t := by
    have := n75_d_N2_pos hN hζ; positivity
  have hs : ∀ j : ZMod N, Summable (fun k : ℕ ↦ n75_d_F178 ζ a b d t n (j.val + N * k)) := by
    intro j
    obtain ⟨C, C₁, -, -, h, -⟩ := n75_d_gen178 (b := b) hN hζ ha had j.val (ZMod.val_lt j)
    have h2 := ((h _ hT ht1 n).1).mul_left (n75_d_c178 ζ a b d t n j.val)
    refine h2.congr fun k ↦ ?_
    rw [n75_d_block178 hN hζ had ht]
  set G : ZMod N × ℕ → ℂ := fun p ↦ n75_d_F178 ζ a b d t n (p.1.val + N * p.2) with hG
  have hGs : Summable G := by
    refine Summable.of_norm ?_
    refine (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).2 ⟨fun j ↦ (hs j).norm, ?_⟩
    exact Summable.of_finite
  have hF : Summable (n75_d_F178 ζ a b d t n) := by
    have := (Nat.residueClassesEquiv N).summable_iff.2 hGs
    refine this.congr fun m ↦ ?_
    simp only [hG, Function.comp_apply, Nat.residueClassesEquiv, Equiv.coe_fn_mk,
      ZMod.val_natCast]
    rw [Nat.mod_add_div]
  refine ⟨hF, ?_⟩
  rw [n75_d_I178, Nat.sumByResidueClasses hF N]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [n75_d_y_I, ← tsum_mul_left]
  exact tsum_congr fun k ↦ n75_d_block178 hN hζ had ht n j.val k

/-- **Theorem 178** of v177: for `a ≥ 1` and all `n ≥ 0`, with `v = nt`: `I_n = L_n + T_n` where
`|L_n| ≤ C·e^{C₁v}`, `L_n − A_n(v)/(1 + 2e^{−bNv}) → 0` uniformly for `v ≤ V₀`, and
`|T_n| ≤ (C/t)·e^{C₁v}·e^{(M(Nv) − π²/(2a+1))/(N²t)}`.

Scope: `ζ` a primitive root of unity of odd order `N`, `q = ζe^{−t}`, integers `a ≥ 1`, `b`, `d`
with `a + d` even (so that `q^{E₁(m)}` is an integer power), `I_n = Σ_m (−1)^m q^{E₁(m)+bmn}(−q)_m`
(`n75_d_I178`, shown to converge absolutely), `L_n` as in the text (`n75_d_L178`, the sum over
`r = j.val`, `j : ZMod N`), `A_n(v)` (`n75_d_A178`), `M = n75_d_M`; `T_n = I_n − L_n`.
Hypotheses that differ: the bounds are stated for `0 < t ≤ 1/N²` (the text's small `t`); the
uniform limit is an `ε`–`t₁` statement for `nt ≤ V₀`. Not formalised: nothing.
[formalises: v177 Theorem 178] -/
theorem n75_d_thm178 : ∃ C C₁ : ℝ, 0 < C ∧ 0 < C₁ ∧
    (∀ t : ℝ, 0 < t → (N : ℝ) ^ 2 * t ≤ 1 → ∀ n : ℕ,
      Summable (n75_d_F178 ζ a b d t n) ∧
      ‖n75_d_L178 N ζ a b d t n‖ ≤ C * Real.exp (C₁ * (n * t)) ∧
      ‖n75_d_I178 ζ a b d t n - n75_d_L178 N ζ a b d t n‖ ≤
        C / t * Real.exp (C₁ * (n * t)) *
          Real.exp ((n75_d_M a b (N * (n * t)) - π ^ 2 / (2 * a + 1)) / (N ^ 2 * t))) ∧
    (∀ V₀ : ℝ, 0 ≤ V₀ → ∀ ε : ℝ, 0 < ε → ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ →
      ∀ n : ℕ, (n : ℝ) * t ≤ V₀ →
        ‖n75_d_L178 N ζ a b d t n -
          n75_d_A178 N ζ a b d n (n * t) / (1 + 2 * (Real.exp (-(b * N * (n * t))) : ℂ))‖ ≤ ε) := by
  have hN0 : 0 < N := hN.pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  have hN2 : (1 : ℝ) ≤ N ^ 2 := by nlinarith
  have hgen := fun j : ZMod N ↦ n75_d_gen178 (b := b) hN hζ ha had j.val (ZMod.val_lt j)
  choose C C₁ hC hC₁ hbd hlim using hgen
  set eE : ZMod N → ℝ := fun j ↦ Real.exp |(n75_d_E1 a d j.val : ℝ)| with heE
  set S₁ := ∑ j : ZMod N, eE j * C j with hS₁
  have hS₁0 : 0 ≤ S₁ := Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.exp_pos _).le (hC j).le
  set SC₁ := ∑ j : ZMod N, C₁ j with hSC₁
  have hSC₁0 : 0 ≤ SC₁ := Finset.sum_nonneg fun j _ ↦ (hC₁ j).le
  set K₁ := 2 * |(b : ℝ)| * N + N ^ 2 * SC₁ + 1 with hK₁
  have hK₁0 : 0 < K₁ := by positivity
  refine ⟨S₁ + 1, K₁, by linarith, hK₁0, fun t ht ht1 n ↦ ?_, ?_⟩
  · -- the bounds
    have htt : t ≤ 1 := by nlinarith
    have hT : (0 : ℝ) < N ^ 2 * t := by positivity
    obtain ⟨hF, hI⟩ := n75_d_I178_eq hN hζ ha had ht ht1 n
    set v : ℝ := n * t with hv
    have hv0 : 0 ≤ v := by positivity
    have hnT : (n : ℝ) * (N ^ 2 * t) = N ^ 2 * v := by rw [hv]; ring
    have hc : ∀ j : ZMod N, ‖n75_d_c178 ζ a b d t n j.val‖ ≤ eE j * Real.exp (|(b : ℝ)| * N * v) :=
      fun j ↦ n75_d_norm_c178 hN0 hζ a b d ht htt n (ZMod.val_lt j)
    have hexp1 : ∀ j : ZMod N, Real.exp (|(b : ℝ)| * N * v) * Real.exp (C₁ j * (N ^ 2 * v)) ≤
        Real.exp (K₁ * v) := by
      intro j
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h1 : C₁ j ≤ SC₁ :=
        Finset.single_le_sum (fun i _ ↦ (hC₁ i).le) (Finset.mem_univ j)
      have h2 : N ^ 2 * (C₁ j * v) ≤ N ^ 2 * (SC₁ * v) := by gcongr
      have h3 : 0 ≤ |(b : ℝ)| * N * v := by positivity
      nlinarith
    refine ⟨hF, ?_, ?_⟩
    · rw [n75_d_L178]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j : ZMod N, ‖n75_d_c178 ζ a b d t n j.val *
            n75_d_y_L (n75_d_Pr N ζ j.val) a (b / N) (n75_d_dr N a d j.val) (N ^ 2 * t) n‖ ≤
          ∑ j : ZMod N, eE j * C j * Real.exp (K₁ * v) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_mul]
            have hL := ((hbd j) _ hT ht1 n).2.1
            have hb2 : Real.exp ((b / N : ℝ) * (n * (N ^ 2 * t)) / 2) ≤
                Real.exp (|(b : ℝ)| * N * v) := by
              refine Real.exp_le_exp.2 ?_
              rw [hnT]
              have : (b / N : ℝ) * (N ^ 2 * v) / 2 = b * N * v / 2 := by field_simp
              rw [this]
              have h0 : 0 ≤ |(b : ℝ)| * N * v := by positivity
              have h1 : (b : ℝ) * N * v ≤ |(b : ℝ)| * N * v := by
                have : (0 : ℝ) ≤ N * v := by positivity
                nlinarith [le_abs_self (b : ℝ)]
              linarith
            calc _ ≤ (eE j * Real.exp (|(b : ℝ)| * N * v)) *
                  (C j * Real.exp ((b / N : ℝ) * (n * (N ^ 2 * t)) / 2)) :=
                  mul_le_mul (hc j) hL (norm_nonneg _) (by positivity)
              _ ≤ (eE j * Real.exp (|(b : ℝ)| * N * v)) * (C j * Real.exp (|(b : ℝ)| * N * v)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb2 (hC j).le)
                    (by positivity)
              _ = eE j * C j * (Real.exp (|(b : ℝ)| * N * v) * Real.exp (|(b : ℝ)| * N * v)) := by
                  ring
              _ ≤ _ := by
                  have : 0 ≤ eE j * C j := mul_nonneg (Real.exp_pos _).le (hC j).le
                  refine mul_le_mul_of_nonneg_left ?_ this
                  rw [← Real.exp_add]
                  refine Real.exp_le_exp.2 ?_
                  have : 0 ≤ N ^ 2 * SC₁ * v + v := by positivity
                  rw [hK₁]; nlinarith
        _ = S₁ * Real.exp (K₁ * v) := by rw [hS₁, Finset.sum_mul]
        _ ≤ _ := by gcongr; linarith
    · rw [hI, n75_d_L178, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      set E := Real.exp ((n75_d_M a b (N * v) - π ^ 2 / (2 * a + 1)) / (N ^ 2 * t)) with hE
      calc ∑ j : ZMod N, ‖n75_d_c178 ζ a b d t n j.val *
            n75_d_y_I (n75_d_Pr N ζ j.val) a (b / N) (n75_d_dr N a d j.val) (N ^ 2 * t) n -
            n75_d_c178 ζ a b d t n j.val *
            n75_d_y_L (n75_d_Pr N ζ j.val) a (b / N) (n75_d_dr N a d j.val) (N ^ 2 * t) n‖ ≤
          ∑ j : ZMod N, eE j * C j / t * Real.exp (K₁ * v) * E := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [← mul_sub, norm_mul]
            have hTb := ((hbd j) _ hT ht1 n).2.2
            rw [n75_d_M_scale (a : ℝ) (b : ℝ) hN0 n t, ← hv, hnT, ← hE] at hTb
            have h1 : C j / (N ^ 2 * t) ≤ C j / t :=
              div_le_div_of_nonneg_left (hC j).le ht (by nlinarith)
            calc _ ≤ (eE j * Real.exp (|(b : ℝ)| * N * v)) *
                  (C j / (N ^ 2 * t) * Real.exp (C₁ j * (N ^ 2 * v)) * E) :=
                  mul_le_mul (hc j) hTb (norm_nonneg _) (by positivity)
              _ ≤ (eE j * Real.exp (|(b : ℝ)| * N * v)) *
                  (C j / t * Real.exp (C₁ j * (N ^ 2 * v)) * E) := by
                  gcongr
              _ = eE j * C j / t * E *
                  (Real.exp (|(b : ℝ)| * N * v) * Real.exp (C₁ j * (N ^ 2 * v))) := by ring
              _ ≤ eE j * C j / t * E * Real.exp (K₁ * v) := by
                  have : 0 ≤ eE j * C j / t * E :=
                    mul_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le (hC j).le) ht.le)
                      (Real.exp_pos _).le
                  exact mul_le_mul_of_nonneg_left (hexp1 j) this
              _ = _ := by ring
        _ = S₁ / t * Real.exp (K₁ * v) * E := by
            rw [hS₁, Finset.sum_div, Finset.sum_mul, Finset.sum_mul]
        _ ≤ _ := by gcongr; linarith
  · -- the uniform limit
    intro V₀ hV₀ ε hε
    set EV := Real.exp (|(b : ℝ)| * N * V₀) with hEV
    set K₂ := ∑ j : ZMod N, eE j with hK₂
    have hK₂0 : 0 ≤ K₂ := Finset.sum_nonneg fun j _ ↦ by positivity
    set K₃ := ∑ j : ZMod N, ‖qPochhammer (-ζ) ζ j.val‖ * |(n75_d_E1 a d j.val : ℝ)| with hK₃
    have hK₃0 : 0 ≤ K₃ := Finset.sum_nonneg fun j _ ↦ by positivity
    set K₄ := ∑ j : ZMod N, |(n75_d_E1 a d j.val : ℝ)| with hK₄
    have hK₄0 : 0 ≤ K₄ := Finset.sum_nonneg fun j _ ↦ by positivity
    set ε' := ε / (2 * (K₂ + 1) * EV) with hε'
    have hε'0 : 0 < ε' := by positivity
    -- the limits for each residue, eventually in `t`
    have hev : ∀ j : ZMod N, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ n : ℕ, (n : ℝ) * t ≤ V₀ →
        ‖n75_d_y_L (n75_d_Pr N ζ j.val) a (b / N) (n75_d_dr N a d j.val) (N ^ 2 * t) n -
          qPochhammer (-ζ) ζ j.val /
            (1 + 2 * (Real.exp (-((b / N : ℝ) * (n * (N ^ 2 * t)))) : ℂ))‖ ≤ ε' := by
      intro j
      obtain ⟨t₁, ht₁, h⟩ := hlim j (N ^ 2 * V₀) (by positivity) ε' hε'0
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < t₁ / N ^ 2 by positivity)] with t ht n hn
      refine h _ (by have := ht.1; positivity) ?_ n ?_
      · have := ht.2; rw [lt_div_iff₀ (by positivity)] at this; linarith
      · have : (n : ℝ) * (N ^ 2 * t) = N ^ 2 * (n * t) := by ring
        rw [this]; gcongr
    have hall := (Filter.eventually_all.2 hev).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < min ((1 : ℝ) / N ^ 2)
        (min (1 / (K₄ + 1)) (ε / (2 * (2 * K₃ + 1) * EV))) by positivity))
    obtain ⟨t₁, ht₁, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hall
    refine ⟨t₁ / 2, by positivity, fun t ht htt n hn ↦ ?_⟩
    have hmem : t ∈ Metric.ball (0 : ℝ) t₁ ∩ Ioi 0 := by
      refine ⟨?_, ht⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]; linarith
    obtain ⟨hL, htm⟩ := hsub hmem
    have hm1 := htm.2
    have htN : t ≤ (1 : ℝ) / N ^ 2 := (hm1.trans_le (min_le_left _ _)).le
    have htK : t ≤ 1 / (K₄ + 1) :=
      (hm1.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
    have htε : t ≤ ε / (2 * (2 * K₃ + 1) * EV) :=
      (hm1.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
    have htt1 : t ≤ 1 := htN.trans (by rw [div_le_one (by positivity)]; exact hN2)
    set v : ℝ := n * t with hv
    have hv0 : 0 ≤ v := by positivity
    set den : ℂ := 1 + 2 * (Real.exp (-(b * N * v)) : ℂ) with hden
    have hden1 : 1 ≤ ‖den‖ := by
      have : den = ((1 + 2 * Real.exp (-(b * N * v)) : ℝ) : ℂ) := by rw [hden]; push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [Real.exp_pos (-(b * N * v))]
    have hden0 : den ≠ 0 := fun h ↦ by rw [h, norm_zero] at hden1; linarith
    have hdenj : ∀ j : ZMod N, (1 + 2 * (Real.exp (-((b / N : ℝ) * (n * (N ^ 2 * t)))) : ℂ)) =
        den := by
      intro j; rw [hden, hv]; congr 3; field_simp
    have hEV : Real.exp (|(b : ℝ)| * N * v) ≤ EV := by
      refine Real.exp_le_exp.2 ?_
      have : |(b : ℝ)| * N * v ≤ |(b : ℝ)| * N * V₀ := by gcongr
      exact this
    -- the decomposition
    have hterm : ∀ j : ZMod N,
        n75_d_c178 ζ a b d t n j.val *
          n75_d_y_L (n75_d_Pr N ζ j.val) a (b / N) (n75_d_dr N a d j.val) (N ^ 2 * t) n -
        (-1) ^ j.val * ζ ^ (n75_d_E1 a d j.val + b * j.val * n) *
          (Real.exp (-(b * v * j.val)) : ℂ) * qPochhammer (-ζ) ζ j.val / den =
        n75_d_c178 ζ a b d t n j.val *
          (n75_d_y_L (n75_d_Pr N ζ j.val) a (b / N) (n75_d_dr N a d j.val) (N ^ 2 * t) n -
            qPochhammer (-ζ) ζ j.val / den) +
        (-1) ^ j.val * ζ ^ (n75_d_E1 a d j.val + b * j.val * n) *
          (Real.exp (-(b * v * j.val)) : ℂ) * (qPochhammer (-ζ) ζ j.val / den) *
          (cexp (-(t * (n75_d_E1 a d j.val : ℝ))) - 1) := by
      intro j
      have hc : n75_d_c178 ζ a b d t n j.val = (-1) ^ j.val *
          ζ ^ (n75_d_E1 a d j.val + b * j.val * n) * (Real.exp (-(b * v * j.val)) : ℂ) *
          cexp (-(t * (n75_d_E1 a d j.val : ℝ))) := by
        rw [n75_d_c178, mul_assoc _ (Real.exp _ : ℂ), Complex.ofReal_exp, ← Complex.exp_add, hv]
        congr 2; push_cast; ring
      rw [hc]; ring
    have hA : n75_d_A178 N ζ a b d n v / den = ∑ j : ZMod N, (-1) ^ j.val *
        ζ ^ (n75_d_E1 a d j.val + b * j.val * n) * (Real.exp (-(b * v * j.val)) : ℂ) *
        qPochhammer (-ζ) ζ j.val / den := by
      rw [n75_d_A178, Finset.sum_div]
    rw [hA, n75_d_L178, ← Finset.sum_sub_distrib]
    simp only [hterm]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j : ZMod N, ‖n75_d_c178 ζ a b d t n j.val *
          (n75_d_y_L (n75_d_Pr N ζ j.val) a (b / N) (n75_d_dr N a d j.val) (N ^ 2 * t) n -
            qPochhammer (-ζ) ζ j.val / den) +
        (-1) ^ j.val * ζ ^ (n75_d_E1 a d j.val + b * j.val * n) *
          (Real.exp (-(b * v * j.val)) : ℂ) * (qPochhammer (-ζ) ζ j.val / den) *
          (cexp (-(t * (n75_d_E1 a d j.val : ℝ))) - 1)‖ ≤
        ∑ j : ZMod N, (eE j * EV * ε' +
          EV * (‖qPochhammer (-ζ) ζ j.val‖ * |(n75_d_E1 a d j.val : ℝ)|) * (2 * t)) := by
          refine Finset.sum_le_sum fun j _ ↦ (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul]
            have h1 := n75_d_norm_c178 hN0 hζ a b d ht htt1 n (ZMod.val_lt j)
            have h2 := (hL j) n hn
            rw [hdenj j] at h2
            calc _ ≤ (eE j * Real.exp (|(b : ℝ)| * N * v)) * ε' :=
                  mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
              _ ≤ eE j * EV * ε' := by gcongr
          · have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hN0.ne'
            have hw : ‖(-(t * (n75_d_E1 a d j.val : ℝ)) : ℂ)‖ ≤ 1 := by
              rw [norm_neg, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg ht.le,
                Real.norm_eq_abs]
              have h1 : |(n75_d_E1 a d j.val : ℝ)| ≤ K₄ :=
                Finset.single_le_sum (f := fun j : ZMod N ↦ |(n75_d_E1 a d j.val : ℝ)|)
                  (fun i _ ↦ abs_nonneg _) (Finset.mem_univ j)
              rw [le_div_iff₀ (by positivity)] at htK
              nlinarith [abs_nonneg (n75_d_E1 a d j.val : ℝ)]
            have hex := norm_exp_sub_one_le hw
            have hk : ‖qPochhammer (-ζ) ζ j.val / den‖ ≤ ‖qPochhammer (-ζ) ζ j.val‖ := by
              rw [norm_div]; exact div_le_self (norm_nonneg _) hden1
            have hr : Real.exp (-(b * v * j.val)) ≤ EV := by
              refine Real.exp_le_exp.2 ?_
              have hr' : ((j.val : ℕ) : ℝ) ≤ N := by exact_mod_cast (ZMod.val_lt j).le
              have h4 : -((b : ℝ) * j.val) ≤ |(b : ℝ)| * N := by
                calc -((b : ℝ) * j.val) ≤ |(b : ℝ)| * j.val := by
                      rw [← neg_mul]
                      exact mul_le_mul_of_nonneg_right (neg_le_abs _) (by positivity)
                  _ ≤ |(b : ℝ)| * N := mul_le_mul_of_nonneg_left hr' (abs_nonneg _)
              have : |(b : ℝ)| * N * v ≤ |(b : ℝ)| * N * V₀ := by gcongr
              nlinarith
            rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
              one_mul, norm_zpow, hζ1, one_zpow, one_mul, Complex.norm_real,
              Real.norm_of_nonneg (Real.exp_pos _).le]
            have hex' : ‖cexp (-(t * (n75_d_E1 a d j.val : ℝ))) - 1‖ ≤
                2 * (t * |(n75_d_E1 a d j.val : ℝ)|) := by
              refine hex.trans_eq ?_
              rw [norm_neg, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg ht.le, Real.norm_eq_abs]
            calc _ ≤ EV * ‖qPochhammer (-ζ) ζ j.val‖ * (2 * (t * |(n75_d_E1 a d j.val : ℝ)|)) :=
                  mul_le_mul (mul_le_mul hr hk (norm_nonneg _) (by positivity)) hex'
                    (norm_nonneg _) (by positivity)
              _ = _ := by ring
      _ = K₂ * EV * ε' + EV * K₃ * (2 * t) := by
          rw [Finset.sum_add_distrib, hK₂, hK₃, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum,
            Finset.sum_mul]
      _ ≤ ε := n75_d_arith178 hK₂0 hK₃0 (Real.exp_pos _) hε ht.le htε

end Main

end MockTheta.N75
