module

public import MockTheta.N77IM58
import Mathlib.Tactic

/-!
# v182 Observation M58 (a)–(c)

The relations of bounded degree from the kernel checks of `MockTheta.N77IM58`, the dependence of
five consecutive diagonals with `1` over `ℚ(q)` (cleared to polynomials), and the combined theorem
with the algebra of (d) (`n75_M58_d`).
-/

@[expose] public section

open Finset PowerSeries QSeries.LinearAlgebra
open scoped QTheory LaurentSeries

noncomputable section

namespace MockTheta.N77

open MockTheta.RK MockTheta.N25 MockTheta.T4 MockTheta.Theorem31 MockTheta.N75

lemma n77_ii_one_neg (k : ℤ) (hk : k < 0) : (1 : ℚ⸨X⸩).coeff k = 0 := by
  rw [← map_one n25_dι]; exact n77_ii_ι_neg 1 k hk

lemma n77_ii_one_co (k : ℕ) : (1 : ℚ⸨X⸩).coeff (k : ℤ) = ((coeff k (1 : ℤ⟦X⟧) : ℤ) : ℚ) := by
  rw [← map_one n25_dι]; exact n77_ii_ι_coeff_nat 1 k

/-- The five members of the class of d1152 other than d1152 with `Ψ(0), Ψ(2), Ψ(4)`, `1`. -/
def n77_ii_FA : Fin 9 → ℚ⸨X⸩ :=
  ![rk_GG 0 1, rk_GG 0 2, rk_GG 1 1, rk_GG 1 2, rk_GG 2 2, rk_Ψ 0, rk_Ψ 1, rk_Ψ 2, 1]

/-- Their truncations. -/
def n77_ii_TAv : Fin 9 → ℤ⟦X⟧ :=
  ![n77_ii_TG 18 0 1, n77_ii_TG 18 0 2, n77_ii_TG 18 1 1, n77_ii_TG 18 1 2, n77_ii_TG 18 2 2,
    n77_ii_TΨ 18 0, n77_ii_TΨ 18 1, n77_ii_TΨ 18 2, 1]

lemma n77_ii_FA_noRel (P : Fin 9 → Polynomial ℚ) (hP : ∀ s, (P s).natDegree ≤ 17)
    (hrel : ∑ s, Polynomial.aeval (pp : ℚ⸨X⸩) (P s) * n77_ii_FA s = 0) : P = 0 := by
  refine n77_ii_nprel (K := 162) n77_ii_FA n77_ii_TAv n77_ii_gA ?_ ?_ ?_ n77_ii_chkA P hP hrel
  · intro s k hk
    fin_cases s
    · exact n77_ii_GG_neg 0 1 hk
    · exact n77_ii_GG_neg 0 2 hk
    · exact n77_ii_GG_neg 1 1 hk
    · exact n77_ii_GG_neg 1 2 hk
    · exact n77_ii_GG_neg 2 2 hk
    · exact n77_ii_Ψ_neg 0 hk
    · exact n77_ii_Ψ_neg 1 hk
    · exact n77_ii_Ψ_neg 2 hk
    · exact n77_ii_one_neg k hk
  · intro s k hk
    fin_cases s
    · exact n77_ii_GG_coeff (B := 18) (by norm_num) hk
    · exact n77_ii_GG_coeff (B := 18) (by norm_num) hk
    · exact n77_ii_GG_coeff (B := 18) (by norm_num) hk
    · exact n77_ii_GG_coeff (B := 18) (by norm_num) hk
    · exact n77_ii_GG_coeff (B := 18) (by norm_num) hk
    · exact n77_ii_Ψ_coeff (B := 18) (by norm_num) hk
    · exact n77_ii_Ψ_coeff (B := 18) (by norm_num) hk
    · exact n77_ii_Ψ_coeff (B := 18) (by norm_num) hk
    · exact n77_ii_one_co k
  · intro s
    fin_cases s
    · exact n77_ii_rep_gg (by norm_num) 18 0 1
    · exact n77_ii_rep_gg (by norm_num) 18 0 2
    · exact n77_ii_rep_gg (by norm_num) 18 1 1
    · exact n77_ii_rep_gg (by norm_num) 18 1 2
    · exact n77_ii_rep_gg (by norm_num) 18 2 2
    · exact n77_ii_rep_psi (by norm_num) 18 0
    · exact n77_ii_rep_psi (by norm_num) 18 1
    · exact n77_ii_rep_psi (by norm_num) 18 2
    · exact n77_ii_rep_one (by norm_num)

/-- d1152, `ψ₀², ψ₀ψ₁, ψ₁², ψ₀, ψ₁, 1`. -/
def n77_ii_FB : Fin 7 → ℚ⸨X⸩ :=
  ![rk_GG 0 0, t4_ψ0 ^ 2, t4_ψ0 * t4_ψ1, t4_ψ1 ^ 2, t4_ψ0, t4_ψ1, 1]

/-- Their truncations (the fifth-order functions exactly). -/
def n77_ii_TBv : Fin 7 → ℤ⟦X⟧ :=
  ![n77_ii_TG 16 0 0, n25_dpsi0 ^ 2, n25_dpsi0 * n25_dpsi1, n25_dpsi1 ^ 2, n25_dpsi0,
    n25_dpsi1, 1]

lemma n77_ii_rψ0 : Rep2 119 n77_ii_ψ0b (n77_ii_μ n25_dpsi0) :=
  n77_ii_rep_ψ0 (by norm_num) (by decide)

lemma n77_ii_rψ1 : Rep2 119 n77_ii_ψ1b (n77_ii_μ n25_dpsi1) :=
  n77_ii_rep_ψ1 (by norm_num) (by decide)

lemma n77_ii_FB_noRel (P : Fin 7 → Polynomial ℚ) (hP : ∀ s, (P s).natDegree ≤ 16)
    (hrel : ∑ s, Polynomial.aeval (pp : ℚ⸨X⸩) (P s) * n77_ii_FB s = 0) : P = 0 := by
  have e0 := n77_ii_ψ0_eq
  have e1 := n77_ii_ψ1_eq
  refine n77_ii_nprel (K := 119) n77_ii_FB n77_ii_TBv n77_ii_gB ?_ ?_ ?_ n77_ii_chkB P hP hrel
  · intro s k hk
    fin_cases s
    · exact n77_ii_GG_neg 0 0 hk
    · simp only [n77_ii_FB]; rw [e0, ← map_pow]; exact n77_ii_ι_neg _ k hk
    · simp only [n77_ii_FB]; rw [e0, e1, ← map_mul]; exact n77_ii_ι_neg _ k hk
    · simp only [n77_ii_FB]; rw [e1, ← map_pow]; exact n77_ii_ι_neg _ k hk
    · simp only [n77_ii_FB]; rw [e0]; exact n77_ii_ι_neg _ k hk
    · simp only [n77_ii_FB]; rw [e1]; exact n77_ii_ι_neg _ k hk
    · exact n77_ii_one_neg k hk
  · intro s k hk
    fin_cases s
    · exact n77_ii_GG_coeff (B := 16) (by norm_num) hk
    · simp only [n77_ii_FB, n77_ii_TBv]; rw [e0, ← map_pow]; exact n77_ii_ι_coeff_nat _ k
    · simp only [n77_ii_FB, n77_ii_TBv]; rw [e0, e1, ← map_mul]; exact n77_ii_ι_coeff_nat _ k
    · simp only [n77_ii_FB, n77_ii_TBv]; rw [e1, ← map_pow]; exact n77_ii_ι_coeff_nat _ k
    · simp only [n77_ii_FB, n77_ii_TBv]; rw [e0]; exact n77_ii_ι_coeff_nat _ k
    · simp only [n77_ii_FB, n77_ii_TBv]; rw [e1]; exact n77_ii_ι_coeff_nat _ k
    · exact n77_ii_one_co k
  · intro s
    fin_cases s
    · exact n77_ii_rep_gg (by norm_num) 16 0 0
    · change Rep2 119 (mul2 119 n77_ii_ψ0b n77_ii_ψ0b) (n77_ii_μ (n25_dpsi0 ^ 2))
      rw [map_pow, sq]; exact rep2_mul n77_ii_rψ0 n77_ii_rψ0
    · change Rep2 119 (mul2 119 n77_ii_ψ0b n77_ii_ψ1b) (n77_ii_μ (n25_dpsi0 * n25_dpsi1))
      rw [map_mul]; exact rep2_mul n77_ii_rψ0 n77_ii_rψ1
    · change Rep2 119 (mul2 119 n77_ii_ψ1b n77_ii_ψ1b) (n77_ii_μ (n25_dpsi1 ^ 2))
      rw [map_pow, sq]; exact rep2_mul n77_ii_rψ1 n77_ii_rψ1
    · exact n77_ii_rψ0
    · exact n77_ii_rψ1
    · exact n77_ii_rep_one (by norm_num)

/-- The diagonals `S₀, …, S₃` and `1`. -/
def n77_ii_FC : Fin 5 → ℚ⸨X⸩ := ![rk_Ad 0 0, rk_Ad 1 0, rk_Ad 2 0, rk_Ad 3 0, 1]

/-- Their truncations. -/
def n77_ii_TCv : Fin 5 → ℤ⟦X⟧ := ![n77_ii_TA 9 0, n77_ii_TA 9 1, n77_ii_TA 9 2, n77_ii_TA 9 3, 1]

lemma n77_ii_FC_noRel (P : Fin 5 → Polynomial ℚ) (hP : ∀ s, (P s).natDegree ≤ 12)
    (hrel : ∑ s, Polynomial.aeval (pp : ℚ⸨X⸩) (P s) * n77_ii_FC s = 0) : P = 0 := by
  refine n77_ii_nprel (K := 65) n77_ii_FC n77_ii_TCv n77_ii_gC ?_ ?_ ?_ n77_ii_chkC P hP hrel
  · intro s k hk
    fin_cases s
    · exact n77_ii_Ad_neg 0 hk
    · exact n77_ii_Ad_neg 1 hk
    · exact n77_ii_Ad_neg 2 hk
    · exact n77_ii_Ad_neg 3 hk
    · exact n77_ii_one_neg k hk
  · intro s k hk
    fin_cases s
    · exact n77_ii_Ad_coeff (B := 9) (by norm_num) hk
    · exact n77_ii_Ad_coeff (B := 9) (by norm_num) hk
    · exact n77_ii_Ad_coeff (B := 9) (by norm_num) hk
    · exact n77_ii_Ad_coeff (B := 9) (by norm_num) hk
    · exact n77_ii_one_co k
  · intro s
    fin_cases s
    · exact n77_ii_rep_ad (by norm_num) 9 0
    · exact n77_ii_rep_ad (by norm_num) 9 1
    · exact n77_ii_rep_ad (by norm_num) 9 2
    · exact n77_ii_rep_ad (by norm_num) 9 3
    · exact n77_ii_rep_one (by norm_num)

/-! ### Five consecutive diagonals with `1` are dependent -/

lemma n77_ii_Qq_frac {x : ℚ⸨X⸩} (hx : x ∈ rk_Qq (K := ℚ)) :
    ∃ a b : Polynomial ℚ, Polynomial.aeval (pp : ℚ⸨X⸩) b ≠ 0 ∧
      x * Polynomial.aeval (pp : ℚ⸨X⸩) b = Polynomial.aeval (pp : ℚ⸨X⸩) a := by
  induction hx using Subfield.closure_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact ⟨Polynomial.X, 1, by simp, by simp⟩
  | one => exact ⟨1, 1, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, hb, h⟩ := hx
    obtain ⟨a', b', hb', h'⟩ := hy
    refine ⟨a * b' + a' * b, b * b', by simp [hb, hb'], ?_⟩
    simp only [map_add, map_mul]
    rw [← h, ← h']
    ring
  | neg x _ hx =>
    obtain ⟨a, b, hb, h⟩ := hx
    exact ⟨-a, b, hb, by rw [map_neg, ← h]; ring⟩
  | inv x _ hx =>
    obtain ⟨a, b, hb, h⟩ := hx
    by_cases h0 : x = 0
    · exact ⟨0, 1, by simp, by simp [h0]⟩
    · refine ⟨b, a, ?_, ?_⟩
      · rw [← h]; exact mul_ne_zero h0 hb
      · rw [← h]; field_simp
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, hb, h⟩ := hx
    obtain ⟨a', b', hb', h'⟩ := hy
    refine ⟨a * a', b * b', by simp [hb, hb'], ?_⟩
    simp only [map_mul]
    rw [← h, ← h']
    ring

/-- `S_d, …, S_{d+4}` and `1`. -/
def n77_ii_F6 (d : ℕ) : Fin 6 → ℚ⸨X⸩ :=
  ![rk_Ad d 0, rk_Ad (d + 1) 0, rk_Ad (d + 2) 0, rk_Ad (d + 3) 0, rk_Ad (d + 4) 0, 1]

/-- `1, A₀(0), …, A₀(3)`. -/
def n77_ii_basA : Fin 5 → ℚ⸨X⸩ := ![1, rk_Ad 0 0, rk_Ad 0 1, rk_Ad 0 2, rk_Ad 0 3]

lemma n77_ii_mem_span {x : ℚ⸨X⸩} (hx : rk_inA (K := ℚ) x) :
    x ∈ Submodule.span (rk_Qq (K := ℚ)) (Set.range n77_ii_basA) := by
  obtain ⟨c, hc, c₀, h₀, c₁, h₁, c₂, h₂, c₃, h₃, rfl⟩ := hx
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨![⟨c, hc⟩, ⟨c₀, h₀⟩, ⟨c₁, h₁⟩, ⟨c₂, h₂⟩, ⟨c₃, h₃⟩], ?_⟩
  rw [Fin.sum_univ_five]
  change c * 1 + c₀ * rk_Ad 0 0 + c₁ * rk_Ad 0 1 + c₂ * rk_Ad 0 2 + c₃ * rk_Ad 0 3 = _
  ring

lemma n77_ii_F6_not_indep (d : ℕ) : ¬ LinearIndependent (rk_Qq (K := ℚ)) (n77_ii_F6 d) := by
  classical
  intro hli
  have hsub : Set.range (n77_ii_F6 d) ≤
      Submodule.span (rk_Qq (K := ℚ)) (Set.range n77_ii_basA) := by
    rintro _ ⟨s, rfl⟩
    fin_cases s
    · exact n77_ii_mem_span (rk_inA_Ad d 0)
    · exact n77_ii_mem_span (rk_inA_Ad (d + 1) 0)
    · exact n77_ii_mem_span (rk_inA_Ad (d + 2) 0)
    · exact n77_ii_mem_span (rk_inA_Ad (d + 3) 0)
    · exact n77_ii_mem_span (rk_inA_Ad (d + 4) 0)
    · exact n77_ii_mem_span (rk_inA_const (one_mem _))
  have h1 := linearIndependent_le_span' _ hli _ hsub
  have h2 : Fintype.card (Set.range n77_ii_basA) ≤ 5 := by
    simpa using Fintype.card_range_le n77_ii_basA
  rw [Cardinal.mk_fintype, Fintype.card_fin] at h1
  have h3 : (6 : ℕ) ≤ Fintype.card (Set.range n77_ii_basA) := by exact_mod_cast h1
  omega

/-- Five consecutive diagonals with `1` satisfy a non-trivial polynomial relation. -/
lemma n77_ii_F6_rel (d : ℕ) : ∃ P : Fin 6 → Polynomial ℚ, P ≠ 0 ∧
    ∑ s, Polynomial.aeval (pp : ℚ⸨X⸩) (P s) * n77_ii_F6 d s = 0 := by
  classical
  obtain ⟨g, hg, i0, hi0⟩ := Fintype.not_linearIndependent_iff.1 (n77_ii_F6_not_indep d)
  choose a b hb hab using fun s ↦ n77_ii_Qq_frac (g s).2
  set B : ℚ⸨X⸩ := ∏ j, Polynomial.aeval (pp : ℚ⸨X⸩) (b j)
  have hB : B ≠ 0 := prod_ne_zero_iff.2 fun j _ ↦ hb j
  set P : Fin 6 → Polynomial ℚ := fun s ↦ a s * ∏ j ∈ univ.erase s, b j
  have hP : ∀ s, Polynomial.aeval (pp : ℚ⸨X⸩) (P s) = (g s : ℚ⸨X⸩) * B := by
    intro s
    simp only [P, map_mul, map_prod, B, ← hab s, mul_assoc]
    rw [mul_prod_erase _ (fun x ↦ Polynomial.aeval (pp : ℚ⸨X⸩) (b x)) (mem_univ s)]
  refine ⟨P, fun h0 ↦ ?_, ?_⟩
  · have := hP i0
    rw [h0, Pi.zero_apply, map_zero] at this
    exact mul_ne_zero (fun h ↦ hi0 (Subtype.ext h)) hB this.symm
  · simp only [hP]
    have e : ∑ s, (g s : ℚ⸨X⸩) * B * n77_ii_F6 d s = B * ∑ s, (g s : ℚ⸨X⸩) * n77_ii_F6 d s := by
      rw [mul_sum]; exact sum_congr rfl fun s _ ↦ by ring
    rw [e]
    have : ∑ s, (g s : ℚ⸨X⸩) * n77_ii_F6 d s = 0 := hg
    rw [this, mul_zero]

/-! ### (a) -/

/-- The six members of the class of d1152 with `Ψ(0), Ψ(2), Ψ(4)`, `1`: d1152 `= 𝔊(0, 0)`,
`𝔊(0, 2)`, `𝔊(0, 4)`, d1244 `= 𝔊(2, 2)`, d1269 `= 𝔊(2, 4)`, d1329 `= 𝔊(4, 4)`. -/
def n77_ii_F10 : Fin 10 → ℚ⸨X⸩ :=
  ![rk_GG 0 0, rk_GG 0 1, rk_GG 0 2, rk_GG 1 1, rk_GG 1 2, rk_GG 2 2, rk_Ψ 0, rk_Ψ 1, rk_Ψ 2, 1]

/-- The coefficients of the relation of Lemma P176 (b). -/
def n77_ii_R10 : Fin 10 → Polynomial ℚ :=
  ![1, 0, 0, -Polynomial.X, -2 * Polynomial.X ^ 2, -Polynomial.X ^ 3, -2, 0, 0, 1]

lemma n77_ii_R10_rel : ∑ s, Polynomial.aeval (pp : ℚ⸨X⸩) (n77_ii_R10 s) * n77_ii_F10 s = 0 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, n77_ii_R10, n77_ii_F10]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, map_one, map_zero, map_neg, map_mul,
    map_pow, Polynomial.aeval_X, map_ofNat]
  rw [rk_P176_d1152]
  ring

lemma n77_ii_R10_deg (s : Fin 10) : (n77_ii_R10 s).natDegree ≤ 3 := by
  fin_cases s <;> simp only [n77_ii_R10] <;> simp

lemma n77_ii_obsM58_a (P : Fin 10 → Polynomial ℚ) (hP : ∀ s, (P s).natDegree ≤ 14) :
    ∑ s, Polynomial.aeval (pp : ℚ⸨X⸩) (P s) * n77_ii_F10 s = 0 ↔
      ∃ c : Polynomial ℚ, ∀ s, P s = c * n77_ii_R10 s := by
  constructor
  · intro hrel
    refine ⟨P 0, fun s ↦ ?_⟩
    set Q : Fin 10 → Polynomial ℚ := fun s ↦ P s - P 0 * n77_ii_R10 s
    have hQ0 : Q 0 = 0 := by simp [Q, n77_ii_R10]
    have hQrel : ∑ s, Polynomial.aeval (pp : ℚ⸨X⸩) (Q s) * n77_ii_F10 s = 0 := by
      simp only [Q, map_sub, map_mul, sub_mul, sum_sub_distrib, hrel, mul_assoc, ← mul_sum,
        n77_ii_R10_rel, mul_zero, sub_zero]
    have hQd : ∀ s, (Q s).natDegree ≤ 17 := fun s ↦
      (Polynomial.natDegree_sub_le _ _).trans (max_le ((hP s).trans (by norm_num))
        ((Polynomial.natDegree_mul_le).trans (by linarith [hP 0, n77_ii_R10_deg s])))
    have h9 := n77_ii_FA_noRel (fun s ↦ Q s.succ) (fun s ↦ hQd _) (by
      rw [Fin.sum_univ_succ, hQ0, map_zero, zero_mul, zero_add] at hQrel
      convert hQrel using 2 with s
      fin_cases s <;> rfl)
    have hQ : Q s = 0 := by
      refine Fin.cases hQ0 (fun i ↦ ?_) s
      exact congrFun h9 i
    exact sub_eq_zero.1 hQ
  · rintro ⟨c, hc⟩
    simp only [hc, map_mul, mul_assoc, ← mul_sum, n77_ii_R10_rel, mul_zero]

/-- **Observation M58** (v182), the class of d1152 (`𝔊(d, e) = Σ_{m,n≥0}
q^{m²−mn+n²+(dm+en)/2}(−q)_m(−q)_n`, `Ψ(e) = Σ_n q^{n²+en/2}(−q)_n`, `S_d = A_d(0)` the
diagonals):
(a) the relations `Σ_s P_s(q)·F_s = 0` among the six functions d1152 `= 𝔊(0, 0)`, `𝔊(0, 2)`,
`𝔊(0, 4)`, d1244 `= 𝔊(2, 2)`, d1269 `= 𝔊(2, 4)`, d1329 `= 𝔊(4, 4)` and `Ψ(0), Ψ(2), Ψ(4), 1` with
polynomials `P_s ∈ ℚ[q]` of degree `≤ 14` are exactly the multiples `c·R` of the relation
`d1152 = q·d1244 + 2q²·d1269 + q³·d1329 + 2Ψ(0) − 1` of Lemma P176 (b);
(b) d1152 satisfies no relation of degree `≤ 16` with `ψ₀², ψ₀ψ₁, ψ₁², ψ₀, ψ₁, 1`;
(c) `S₀, …, S₃` and `1` satisfy no relation of degree `≤ 12`; five consecutive ones
`S_d, …, S_{d+4}` with `1` satisfy a non-trivial polynomial relation (all `S_d` lie in the
`ℚ(q)`-span of `1, A₀(0), …, A₀(3)`, Lemma P176 (d));
(d) the exact algebra `C/π = 2φ/√(50 − 14√5)`, norm `1520 = 16·95`, not a square nor `5` times
one (`n75_M58_d`).

Scope: in `ℚ((q))`, the indices by their halves (`rk_GG d e = 𝔊(2d, 2e)`, `rk_Ψ e = Ψ(2e)`);
proved by computing the coefficients modulo `2` below `q^162`, `q^119`, `q^65` and elimination
over `𝔽₂` in the kernel. "Five consecutive ones" is read with `1`, as in the independent check
of the text. Not formalised: the rank remarks of (a) (rank 2 for the class of d1151, at least 5
here), the comparison with d1151 after (c), and the asymptotics and numerics of (d).
[formalises: v182 Observation M58 (a except the ranks, b, c and the algebra of d)] -/
theorem n77_ii_obsM58 :
    (∀ P : Fin 10 → Polynomial ℚ, (∀ s, (P s).natDegree ≤ 14) →
      (∑ s, Polynomial.aeval (pp : ℚ⸨X⸩) (P s) * n77_ii_F10 s = 0 ↔
        ∃ c : Polynomial ℚ, ∀ s, P s = c * n77_ii_R10 s)) ∧
    (∀ P : Fin 7 → Polynomial ℚ, (∀ s, (P s).natDegree ≤ 16) →
      ∑ s, Polynomial.aeval (pp : ℚ⸨X⸩) (P s) * n77_ii_FB s = 0 → P = 0) ∧
    (∀ P : Fin 5 → Polynomial ℚ, (∀ s, (P s).natDegree ≤ 12) →
      ∑ s, Polynomial.aeval (pp : ℚ⸨X⸩) (P s) * n77_ii_FC s = 0 → P = 0) ∧
    (∀ d : ℕ, ∃ P : Fin 6 → Polynomial ℚ, P ≠ 0 ∧
      ∑ s, Polynomial.aeval (pp : ℚ⸨X⸩) (P s) * n77_ii_F6 d s = 0) ∧
    (n75_C / Real.pi = 2 * Real.goldenRatio / √(50 - 14 * √5) ∧
      (50 - 14 * √5) * (50 + 14 * √5) = 1520 ∧ (1520 : ℕ) = 16 * 95 ∧
      (∀ r : ℚ, r * r ≠ 1520) ∧ ∀ r : ℚ, 5 * (r * r) ≠ 1520) :=
  ⟨n77_ii_obsM58_a, n77_ii_FB_noRel, n77_ii_FC_noRel, n77_ii_F6_rel, n75_M58_d⟩

end MockTheta.N77
