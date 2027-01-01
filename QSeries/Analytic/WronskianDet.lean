module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-!
# Wronskians of `d` holomorphic functions

For `v : Fin d → ℂ → ℂ`, `wronskian v z = det (v_i^{(m)}(z))_{i, m < d}`.

* `iteratedDeriv_mul_comp`: for `f`, `s` holomorphic on an open `V` with `s(V) ⊆ U` there are
  holomorphic `A_j` (`A_j = 0` for `j > m`, `A_m = f·(s′)^m`) with
  `(f·(g∘s))^{(m)} = Σ_{j ≤ m} A_j·(g^{(j)}∘s)` on `V` for every `g` holomorphic on `U`;
* `wronskian_mul_comp`: `W(f·(v∘s)) = f^d·(s′)^{d(d−1)/2}·W(v)∘s` (so `W(f·v) = f^d·W(v)` and the
  chain rule `W(v∘s) = (s′)^{d(d−1)/2}·W(v)∘s`);
* `wronskian_linear`: `W(ρ·v) = det ρ·W(v)` for a constant matrix `ρ`;
* `exists_dep_of_wronskian_eq_zero`: if `W(v) = 0` on a connected open set `U ≠ ∅`, the
  components are linearly dependent on `U` (induction on `d`, dividing by `v₀`); hence
  `exists_wronskian_ne_zero`: linearly independent components have a Wronskian `≢ 0`.
-/

@[expose] public section

open Complex Set Filter Topology Finset

noncomputable section

namespace QSeries.Analytic

/-- The Wronskian `det (v_i^{(m)}(z))_{i, m < d}`. -/
def wronskian {d : ℕ} (v : Fin d → ℂ → ℂ) (z : ℂ) : ℂ :=
  (Matrix.of fun i m : Fin d ↦ iteratedDeriv m (v i) z).det

lemma differentiableOn_iteratedDeriv {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (j : ℕ) : DifferentiableOn ℂ (iteratedDeriv j g) U := by
  induction j with
  | zero => simpa using hg
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv hU

/-- The derivatives of `f·(g∘s)` are combinations of `g^{(j)}∘s` with coefficients that do not
depend on `g`. -/
theorem iteratedDeriv_mul_comp {f s : ℂ → ℂ} {U V : Set ℂ} (hV : IsOpen V) (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f V) (hs : DifferentiableOn ℂ s V) (hsV : MapsTo s V U) (m : ℕ) :
    ∃ A : ℕ → ℂ → ℂ, (∀ j, DifferentiableOn ℂ (A j) V) ∧ (∀ j, m < j → A j = 0) ∧
      (∀ z ∈ V, A m z = f z * deriv s z ^ m) ∧
      ∀ g : ℂ → ℂ, DifferentiableOn ℂ g U → ∀ z ∈ V,
        iteratedDeriv m (fun x ↦ f x * g (s x)) z =
          ∑ j ∈ range (m + 1), A j z * iteratedDeriv j g (s z) := by
  induction m with
  | zero =>
    refine ⟨fun j ↦ if j = 0 then f else 0, fun j ↦ ?_, fun j hj ↦ ?_, fun z _ ↦ ?_,
      fun g _ z _ ↦ ?_⟩
    · by_cases hj : j = 0
      · simp only [hj, ite_true]; exact hf
      · simp only [hj, ite_false]; exact differentiableOn_const 0
    · simp [Nat.pos_iff_ne_zero.1 hj]
    · simp
    · simp
  | succ m ih =>
    obtain ⟨A, hAd, hA0, hAm, hAg⟩ := ih
    have hs' : DifferentiableOn ℂ (deriv s) V := hs.deriv hV
    refine ⟨fun j z ↦ deriv (A j) z + (if j = 0 then 0 else A (j - 1) z * deriv s z),
      fun j ↦ ?_, fun j hj ↦ ?_, fun z hz ↦ ?_, fun g hg z hz ↦ ?_⟩
    · refine ((hAd j).deriv hV).add ?_
      split_ifs
      · exact differentiableOn_const 0
      · exact (hAd (j - 1)).mul hs'
    · funext z
      have h1 : A j = 0 := hA0 j (by omega)
      have h2 : A (j - 1) = 0 := hA0 (j - 1) (by omega)
      simp [h1, h2]
    · have h1 : A (m + 1) = 0 := hA0 (m + 1) (by omega)
      simp only [h1, Nat.add_sub_cancel, add_eq_zero, one_ne_zero, and_false, ite_false]
      rw [hAm z hz]; simp; ring
    · rw [iteratedDeriv_succ]
      have hev : iteratedDeriv m (fun x ↦ f x * g (s x)) =ᶠ[𝓝 z]
          fun x ↦ ∑ j ∈ range (m + 1), A j x * iteratedDeriv j g (s x) :=
        Filter.eventually_of_mem (hV.mem_nhds hz) fun x hx ↦ hAg g hg x hx
      rw [hev.deriv_eq]
      have hd : ∀ j ∈ range (m + 1), HasDerivAt (fun x ↦ A j x * iteratedDeriv j g (s x))
          (deriv (A j) z * iteratedDeriv j g (s z) +
            A j z * (iteratedDeriv (j + 1) g (s z) * deriv s z)) z := by
        intro j _
        have hA : HasDerivAt (A j) (deriv (A j) z) z :=
          ((hAd j).differentiableAt (hV.mem_nhds hz)).hasDerivAt
        have hsz : HasDerivAt s (deriv s z) z := (hs.differentiableAt (hV.mem_nhds hz)).hasDerivAt
        have hG : HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j + 1) g (s z)) (s z) := by
          rw [iteratedDeriv_succ]
          exact ((differentiableOn_iteratedDeriv hU hg j).differentiableAt
            (hU.mem_nhds (hsV hz))).hasDerivAt
        exact hA.mul (hG.comp z hsz)
      rw [(HasDerivAt.fun_sum hd).deriv]
      have hm1 : A (m + 1) = 0 := hA0 (m + 1) (by omega)
      set G : ℕ → ℂ := fun j ↦ iteratedDeriv j g (s z) with hG
      have e1 : ∑ j ∈ range (m + 1 + 1), deriv (A j) z * G j =
          ∑ j ∈ range (m + 1), deriv (A j) z * G j := by
        rw [sum_range_succ, hm1]; simp
      have e2 : ∑ j ∈ range (m + 1 + 1), (if j = 0 then 0 else A (j - 1) z * deriv s z) * G j =
          ∑ j ∈ range (m + 1), A j z * (G (j + 1) * deriv s z) := by
        rw [sum_range_succ']; simp only [add_tsub_cancel_right, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, ite_false, ite_true, zero_mul, add_zero]
        exact sum_congr rfl fun j _ ↦ by ring
      simp only [add_mul, sum_add_distrib]
      exact (congrArg₂ (· + ·) e1 e2).symm

/-- `W(f·(v∘s)) = f^d·(s′)^{d(d−1)/2}·W(v)∘s` on `V`. -/
theorem wronskian_mul_comp {d : ℕ} {f s : ℂ → ℂ} {U V : Set ℂ} (hV : IsOpen V) (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f V) (hs : DifferentiableOn ℂ s V) (hsV : MapsTo s V U)
    {v : Fin d → ℂ → ℂ} (hv : ∀ i, DifferentiableOn ℂ (v i) U) {z : ℂ} (hz : z ∈ V) :
    wronskian (fun i x ↦ f x * v i (s x)) z =
      f z ^ d * deriv s z ^ (d * (d - 1) / 2) * wronskian v (s z) := by
  choose A hAd hA0 hAm hAg using fun m ↦ iteratedDeriv_mul_comp hV hU hf hs hsV m
  set B : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun j m ↦ A m j z with hB
  have hM : (Matrix.of fun i m : Fin d ↦ iteratedDeriv m (fun x ↦ f x * v i (s x)) z) =
      (Matrix.of fun i j : Fin d ↦ iteratedDeriv j (v i) (s z)) * B := by
    ext i m
    rw [Matrix.of_apply, hAg m (v i) (hv i) z hz, Matrix.mul_apply]
    simp only [hB, Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ iteratedDeriv j (v i) (s z) * A m j z) d]
    have hc : ∀ j, A m j z * iteratedDeriv j (v i) (s z) =
        iteratedDeriv j (v i) (s z) * A m j z := fun j ↦ mul_comm _ _
    simp_rw [hc]
    refine Finset.sum_subset (range_subset_range.2 (by omega)) fun j _ hj ↦ ?_
    rw [Finset.mem_range, not_lt] at hj
    rw [hA0 m j (by omega)]; simp
  have hBt : B.IsUpperTriangular := fun i j hij ↦ by
    simp only [hB, Matrix.of_apply]; rw [hA0 j i hij]; rfl
  rw [wronskian, hM, Matrix.det_mul, Matrix.det_of_isUpperTriangular hBt]
  simp only [hB, Matrix.of_apply, hAm _ z hz]
  rw [Finset.prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum,
    Fin.sum_univ_eq_sum_range (fun m ↦ m) d, sum_range_id, wronskian]
  ring

/-- The Wronskian at `z` depends only on the germs of the functions at `z`. -/
lemma wronskian_congr {d : ℕ} {v w : Fin d → ℂ → ℂ} {z : ℂ} (h : ∀ i, v i =ᶠ[𝓝 z] w i) :
    wronskian v z = wronskian w z := by
  simp only [wronskian, (h _).iteratedDeriv_eq]

lemma iteratedDeriv_sum_const_mul {d : ℕ} {U : Set ℂ} (hU : IsOpen U) {v : Fin d → ℂ → ℂ}
    (hv : ∀ i, DifferentiableOn ℂ (v i) U) (c : Fin d → ℂ) (m : ℕ) :
    ∀ z ∈ U, iteratedDeriv m (fun x ↦ ∑ j, c j * v j x) z =
      ∑ j, c j * iteratedDeriv m (v j) z := by
  induction m with
  | zero => intro z _; simp
  | succ m ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m (fun x ↦ ∑ j, c j * v j x) =ᶠ[𝓝 z]
        fun x ↦ ∑ j, c j * iteratedDeriv m (v j) x :=
      Filter.eventually_of_mem (hU.mem_nhds hz) ih
    rw [hev.deriv_eq]
    have hd : ∀ j ∈ (univ : Finset (Fin d)), HasDerivAt (fun x ↦ c j * iteratedDeriv m (v j) x)
        (c j * iteratedDeriv (m + 1) (v j) z) z := fun j _ ↦ by
      rw [iteratedDeriv_succ]
      exact (((differentiableOn_iteratedDeriv hU (hv j) m).differentiableAt
        (hU.mem_nhds hz)).hasDerivAt).const_mul (c j)
    exact (HasDerivAt.fun_sum hd).deriv

/-- `W(ρ·v) = det ρ·W(v)` for a constant matrix `ρ`. -/
theorem wronskian_linear {d : ℕ} {U : Set ℂ} (hU : IsOpen U) {v : Fin d → ℂ → ℂ}
    (hv : ∀ i, DifferentiableOn ℂ (v i) U) (ρ : Matrix (Fin d) (Fin d) ℂ) {z : ℂ} (hz : z ∈ U) :
    wronskian (fun i x ↦ ∑ j, ρ i j * v j x) z = ρ.det * wronskian v z := by
  rw [wronskian, wronskian, ← Matrix.det_mul]
  congr 1
  ext i m
  rw [Matrix.of_apply, iteratedDeriv_sum_const_mul hU hv (ρ i) m z hz, Matrix.mul_apply]
  simp

/-- **Vanishing Wronskian ⇒ dependence.** If `W(v) = 0` on a connected open set `U ≠ ∅`, then
`Σ c_i v_i = 0` on `U` for some `c ≠ 0`. -/
theorem exists_dep_of_wronskian_eq_zero {d : ℕ} : ∀ {U : Set ℂ}, IsOpen U → IsPreconnected U →
    U.Nonempty → ∀ {v : Fin d → ℂ → ℂ}, (∀ i, DifferentiableOn ℂ (v i) U) →
    (∀ z ∈ U, wronskian v z = 0) → ∃ c : Fin d → ℂ, c ≠ 0 ∧ ∀ z ∈ U, ∑ i, c i * v i z = 0 := by
  induction d with
  | zero =>
    intro U _ _ hne v _ hW
    obtain ⟨z, hz⟩ := hne
    have := hW z hz
    simp [wronskian, Matrix.det_isEmpty] at this
  | succ d ih =>
    intro U hU hc hne v hv hW
    by_cases h0 : ∀ z ∈ U, v 0 z = 0
    · refine ⟨Pi.single 0 1, fun h ↦ ?_, fun z hz ↦ ?_⟩
      · have := congrFun h 0; simp at this
      · rw [Fin.sum_univ_succ]; simp [h0 z hz, Fin.succ_ne_zero]
    push Not at h0
    obtain ⟨z₀, hz₀U, hz₀⟩ := h0
    have hcont : ContinuousAt (v 0) z₀ := (hv 0).continuousOn.continuousAt (hU.mem_nhds hz₀U)
    obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1
      (Filter.inter_mem (hU.mem_nhds hz₀U) (hcont.eventually_ne hz₀))
    set B := Metric.ball z₀ r with hBdef
    have hBU : B ⊆ U := fun z hz ↦ (hrsub hz).1
    have hB0 : ∀ z ∈ B, v 0 z ≠ 0 := fun z hz ↦ (hrsub hz).2
    have hBo : IsOpen B := Metric.isOpen_ball
    set w : Fin (d + 1) → ℂ → ℂ := fun i x ↦ v i x / v 0 x with hwdef
    have hwd : ∀ i, DifferentiableOn ℂ (w i) B := fun i ↦
      ((hv i).mono hBU).div ((hv 0).mono hBU) hB0
    have hWw : ∀ z ∈ B, wronskian w z = 0 := by
      intro z hz
      have e : wronskian v z = wronskian (fun i x ↦ v 0 x * w i (id x)) z :=
        wronskian_congr fun i ↦ Filter.eventually_of_mem (hBo.mem_nhds hz) fun x hx ↦ by
          simp only [hwdef, id]; field_simp [hB0 x hx]
      have h2 := wronskian_mul_comp hBo hBo ((hv 0).mono hBU) differentiableOn_id
        (mapsTo_id B) hwd hz
      rw [← e, hW z (hBU hz), deriv_id, one_pow, mul_one, id] at h2
      exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ (hB0 z hz))
    have hlap : ∀ z ∈ B, wronskian w z = wronskian (fun i : Fin d ↦ deriv (w i.succ)) z := by
      intro z hz
      have h1 : w 0 =ᶠ[𝓝 z] fun _ ↦ 1 := Filter.eventually_of_mem (hBo.mem_nhds hz)
        fun x hx ↦ by simp only [hwdef]; exact div_self (hB0 x hx)
      rw [wronskian, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      simp only [Matrix.of_apply, h1.iteratedDeriv_eq, iteratedDeriv_const, Fin.val_zero,
        Fin.val_succ, Nat.succ_ne_zero, ite_true, ite_false, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero, pow_zero, one_mul, Fin.succAbove_zero]
      rw [wronskian]
      congr 1
      ext i m
      simp [Matrix.submatrix_apply, iteratedDeriv_succ']
    have hd' : ∀ i : Fin d, DifferentiableOn ℂ (deriv (w i.succ)) B := fun i ↦
      (hwd _).deriv hBo
    obtain ⟨c', hc'0, hc'⟩ := ih hBo (convex_ball z₀ r).isPreconnected
      ⟨z₀, Metric.mem_ball_self hr⟩ hd' fun z hz ↦ by rw [← hlap z hz]; exact hWw z hz
    have hGd : DifferentiableOn ℂ (fun x ↦ ∑ i : Fin d, c' i * w i.succ x) B :=
      DifferentiableOn.fun_sum fun i _ ↦ (hwd _).const_mul _
    obtain ⟨a, ha⟩ := hBo.exists_is_const_of_deriv_eq_zero (convex_ball z₀ r).isPreconnected
      hGd fun z hz ↦ by
        have hd : ∀ i ∈ (univ : Finset (Fin d)), HasDerivAt (fun x ↦ c' i * w i.succ x)
            (c' i * deriv (w i.succ) z) z := fun i _ ↦
          (((hwd _).differentiableAt (hBo.mem_nhds hz)).hasDerivAt).const_mul _
        rw [(HasDerivAt.fun_sum hd).deriv, Pi.zero_apply]; exact hc' z hz
    refine ⟨Fin.cons (-a) c', fun h ↦ hc'0 (funext fun i ↦ ?_), ?_⟩
    · have := congrFun h i.succ; simpa using this
    have hΦ : AnalyticOnNhd ℂ (fun x ↦ ∑ i, (Fin.cons (-a) c' : Fin (d + 1) → ℂ) i * v i x) U :=
      (DifferentiableOn.fun_sum fun i _ ↦ (hv i).const_mul _).analyticOnNhd hU
    have hev : (fun x ↦ ∑ i, (Fin.cons (-a) c' : Fin (d + 1) → ℂ) i * v i x) =ᶠ[𝓝 z₀] 0 :=
      Filter.eventually_of_mem (hBo.mem_nhds (Metric.mem_ball_self hr)) fun x hx ↦ by
        change ∑ i, (Fin.cons (-a) c' : Fin (d + 1) → ℂ) i * v i x = 0
        rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        have h1 : ∑ i : Fin d, c' i * v i.succ x = v 0 x * ∑ i : Fin d, c' i * w i.succ x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [hwdef]; field_simp [hB0 x hx]
        rw [h1, ha x hx]; ring
    exact fun z hz ↦ hΦ.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hz₀U hev hz

/-- **Wronskian of independent functions.** If the components of `v` are holomorphic on a
connected open set `U ≠ ∅` and linearly independent there, `W(v)` does not vanish identically on
`U`. -/
theorem exists_wronskian_ne_zero {d : ℕ} {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    (hne : U.Nonempty) {v : Fin d → ℂ → ℂ} (hv : ∀ i, DifferentiableOn ℂ (v i) U)
    (hind : ∀ c : Fin d → ℂ, (∀ z ∈ U, ∑ i, c i * v i z = 0) → c = 0) :
    ∃ z ∈ U, wronskian v z ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨c, hc0, hc⟩ := exists_dep_of_wronskian_eq_zero hU hc hne hv h
  exact hc0 (hind c hc)

end QSeries.Analytic
