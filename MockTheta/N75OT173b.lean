module

public import MockTheta.N75OT173
import Mathlib.Tactic

/-!
# v175 Theorem 173: the statement

Combines (ii) (`n75_o_T173ii`) and the orthogonality sum (`n75_o_T173iii`) into (i)–(v).
-/

@[expose] public section

open Finset Complex Filter Topology

noncomputable section

namespace MockTheta.N75

open MockTheta.N74 MockTheta.RK MockTheta.K159

variable {M : ℕ} {ζ : ℂ}

/-- (i): the exponent `1/24` of d1151 at `ζ`: `t·log|d1151(ζe^{−t})| → π²/(6N²)`. -/
lemma n75_o_T173i (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    Tendsto (fun t ↦ t * Real.log ‖n75_o_F ζ t 0 0‖) (𝓝[>] 0)
      (𝓝 (Real.pi ^ 2 / 6 / ((2 * M : ℕ) : ℝ) ^ 2)) := by
  have h := n74_b_C38i hζ hM 0 0 (by
    rw [← n75_o_Xi_nat]; simpa using (n75_o_Xi00 hζ hM).1)
  refine h.congr fun t ↦ ?_
  simp [n74_b_Fde, n75_o_F]

/-- (iv): the zeros. -/
lemma n75_o_T173iv (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    (∀ (i j : ℤ) (s : ℕ), ((2 * M : ℕ) : ℤ) ∣ s + i + j →
      (n75_o_Xi M ζ i j = 0 ↔ rk_Ts ζ⁻¹ s (-i) = 0)) ∧
    (∀ i j : ℤ, ((2 * M : ℕ) : ℤ) ∣ i + j → (n75_o_Xi M ζ i j = 0 ↔ Odd i)) ∧
    (Even M → ∀ i j : ℤ, (((2 * M : ℕ) : ℤ) ∣ i - M ∧ ((2 * M : ℕ) : ℤ) ∣ j - (M + 1)) ∨
      (((2 * M : ℕ) : ℤ) ∣ i - (M + 1) ∧ ((2 * M : ℕ) : ℤ) ∣ j - M) → n75_o_Xi M ζ i j = 0) := by
  have hx : (-(n74_b_xo (2 * M) : ℂ)) ≠ 0 :=
    neg_ne_zero.2 (by exact_mod_cast (Real.exp_pos _).ne')
  have h00 := (n75_o_Xi00 hζ hM).1
  have hA : ∀ (i j : ℤ) (s : ℕ), ((2 * M : ℕ) : ℤ) ∣ s + i + j →
      (n75_o_Xi M ζ i j = 0 ↔ rk_Ts ζ⁻¹ s (-i) = 0) := by
    intro i j s hd
    rw [n75_o_T173ii hζ hM i j s hd]
    simp [hx, h00]
  refine ⟨hA, fun i j hd ↦ ?_, fun hM2 i j hij ↦ ?_⟩
  · rw [hA i j 0 (by simpa using hd), rk_T_zero]
    have hζ0 : ζ⁻¹ ≠ 0 := inv_ne_zero (hζ.ne_zero (by omega))
    by_cases he : Even i
    · rw [if_pos (even_neg.2 he)]
      simp only [mul_eq_zero, zpow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0), zpow_ne_zero _ hζ0,
        or_self, false_iff, Int.not_odd_iff_even]
      exact he
    · rw [if_neg (by rwa [even_neg])]
      simp only [true_iff]
      exact Int.not_even_iff_odd.1 he
  · obtain ⟨h1, h2⟩ := rk_T_top hζ.inv hM hM2
    have hs : (((2 * M - 1 : ℕ) : ℤ)) = 2 * M - 1 := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * M)]; ring
    rcases hij with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    · rw [hA i j (2 * M - 1) ⟨2 + a + b, by
        rw [hs]; push_cast at ha hb ⊢; linear_combination ha + hb⟩]
      rw [n75_o_T_period hζ hM _ (k' := M) ⟨-1 - a, by
        push_cast at ha ⊢; linear_combination -ha⟩]
      exact h1
    · rw [hA i j (2 * M - 1) ⟨2 + a + b, by
        rw [hs]; push_cast at ha hb ⊢; linear_combination ha + hb⟩]
      rw [n75_o_T_period hζ hM _ (k' := M - 1) ⟨-1 - a, by
        push_cast at ha ⊢; linear_combination -ha⟩]
      exact h2

/-- (v): the constants of the sign twist `(−1)^m`: `Ξ⁻_{2k,2l} = Ξ_{2k+N,2l}`. -/
lemma n75_o_T173v (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (k l : ℤ) :
    n74_b_Xif M ζ (-1) 1 2 (-1) 2 k l = n75_o_Xi M ζ (k + M) l := by
  rw [← n75_o_Xif_eq]
  unfold n74_b_Xif
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hpM := rk_pM hζ hM
  refine sum_congr rfl fun c₁ _ ↦ sum_congr rfl fun c₂ _ ↦ ?_
  rw [n75_o_kfE, n75_o_kfE, show n75_o_E (k + M) l c₁ c₂ = n75_o_E k l c₁ c₂ + M * c₁ by
    unfold n75_o_E; ring, zpow_add₀ hζ0, zpow_mul, zpow_natCast, zpow_natCast, hpM]
  ring

/-- The leading constant of the twist, from Theorem 170 of v174 and (v). -/
lemma n75_o_T173v_lim (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (k l : ℤ) :
    Tendsto (fun t ↦ n74_b_f ζ t (-1) 1 2 (-1) 2 (2 * k) (2 * l) 1 1 / n75_o_E2 M ζ t) (𝓝[>] 0)
      (𝓝 ((n74_b_xo (2 * M) : ℂ) ^ k * (n74_b_xo (2 * M) : ℂ) ^ l *
        n75_o_Xi M ζ (k + M) l)) := by
  obtain ⟨-, -, -, hlim, -, -⟩ := n74_b_theorem170 hζ hM (Or.inr rfl) (Or.inl rfl) (a := 2)
    (b := -1) (c := 2) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) k l
  rw [n74_b_x1_d1151, n74_b_x2_d1151, n75_o_T173v hζ hM] at hlim
  exact hlim

/-- `Ξ_{0,0}(−1) = 4/(1 − √2)`. -/
lemma n75_o_Xi00_neg_one : n75_o_Xi 1 (-1) 0 0 = 4 / (1 - (√2 : ℝ)) := by
  have hζ : IsPrimitiveRoot (-1 : ℂ) (2 * 1) := by
    simpa using IsPrimitiveRoot.neg_one 0 (by norm_num)
  rw [(n75_o_Xi00 hζ one_pos).2]
  have hx : ((n74_b_xo 2 : ℝ) : ℂ) = (((√2)⁻¹ : ℝ) : ℂ) := by rw [n74_b_xo_two]
  have h2 : (2 : ℝ) * (√2)⁻¹ = √2 := by
    have : √2 ≠ 0 := by positivity
    field_simp; rw [Real.sq_sqrt (by norm_num)]
  simp only [Nat.reduceMul, Finset.sum_range_succ, Finset.sum_range_zero, hx]
  simp [qChoose]
  rw [show (2 : ℂ) ^ 2 = 4 by norm_num]
  congr 1
  have : (2 : ℂ) * (((√2)⁻¹ : ℝ) : ℂ) = ((√2 : ℝ) : ℂ) := by exact_mod_cast h2
  push_cast at this ⊢
  linear_combination -this

/-- The field `ℚ(ζ, 2^{1/N})`, as `ℚ(ζ, x)` with `x = 2^{−1/N}`. -/
abbrev n75_o_KF (M : ℕ) (ζ : ℂ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ({ζ, (n74_b_xo (2 * M) : ℂ)} : Set ℂ)

lemma n75_o_Ts_mem (s : ℕ) (k : ℤ) : rk_Ts ζ⁻¹ s k ∈ n75_o_KF M ζ := by
  have hζ : ζ ∈ n75_o_KF M ζ := IntermediateField.subset_adjoin _ _ (by simp)
  have hζi : ζ⁻¹ ∈ n75_o_KF M ζ := inv_mem hζ
  have hq : ∀ n a : ℕ, qChoose ζ⁻¹ n a ∈ n75_o_KF M ζ := by
    intro n
    induction n with
    | zero => intro a; cases a <;> simp [qChoose, one_mem, zero_mem]
    | succ n ih =>
      intro a
      cases a with
      | zero => simp only [qChoose]; exact one_mem _
      | succ a => simp only [qChoose]; exact add_mem (ih a) (mul_mem (pow_mem hζi _) (ih _))
  rw [n75_o_Ts_eq]
  refine sum_mem fun l _ ↦ ?_
  simp only [rk_Tt]
  refine mul_mem (mul_mem (zpow_mem (neg_mem (one_mem _)) _) (zpow_mem hζi _)) ?_
  unfold rk_gb
  split_ifs
  · exact hq _ _
  · exact zero_mem _

/-- (iii): every constant `Ξ_{2i,2j}(ζ)` lies in `ℚ(ζ, 2^{1/N})`. -/
lemma n75_o_Xi_mem (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (i j : ℤ) :
    n75_o_Xi M ζ i j ∈ n75_o_KF M ζ := by
  have hζ' : ζ ∈ n75_o_KF M ζ := IntermediateField.subset_adjoin _ _ (by simp)
  have hx : (n74_b_xo (2 * M) : ℂ) ∈ n75_o_KF M ζ := IntermediateField.subset_adjoin _ _ (by simp)
  have hζi : ζ⁻¹ ∈ n75_o_KF M ζ := inv_mem hζ'
  have h00 : n75_o_Xi M ζ 0 0 ∈ n75_o_KF M ζ := by
    rw [(n75_o_Xi00 hζ hM).2]
    refine div_mem (pow_mem (natCast_mem _ _) _) (mul_mem (sum_mem fun l _ ↦
      mul_mem (pow_mem (neg_mem (one_mem _)) _) (pow_mem hζi _)) (sum_mem fun s _ ↦
        mul_mem (pow_mem (neg_mem hx) _) (sum_mem fun a _ ↦ ?_)))
    have := n75_o_Ts_mem (M := M) (ζ := ζ) s a
    have hq : ∀ n a : ℕ, qChoose ζ⁻¹ n a ∈ n75_o_KF M ζ := by
      intro n
      induction n with
      | zero => intro a; cases a <;> simp [qChoose, one_mem, zero_mem]
      | succ n ih =>
        intro a
        cases a with
        | zero => simp only [qChoose]; exact one_mem _
        | succ a => simp only [qChoose]; exact add_mem (ih a) (mul_mem (pow_mem hζi _) (ih _))
    exact hq s a
  obtain ⟨hs, hd⟩ := n75_o_sidx_spec hM i j
  rw [n75_o_T173ii hζ hM i j _ hd]
  exact mul_mem (mul_mem (pow_mem (neg_mem hx) _) (n75_o_Ts_mem _ _)) h00

/-- **v175 Theorem 173.** `ζ` a primitive root of unity of even order `N = 2M`, `ζ̄ = 1/ζ`,
`x = 2^{−1/N}`, `Ξ_{2k,2l}(ζ) = n75_o_Xi M ζ k l`.
(i) `Ξ_{0,0}(ζ) ≠ 0` and `t·log|d1151(ζe^{−t})| → π²/(6N²)`.
(ii) For all integers `i, j` and `s ≡ −(i + j) mod N`: `Ξ_{2i,2j} = (−x)^s T_s(−i; ζ̄) Ξ_{0,0}`.
(iii) `Ξ_{0,0}(ζ) = N²/(g(ζ̄)·Σ_{s<N} (−x)^s H_s(ζ̄))`, every `Ξ_{2i,2j}(ζ)` lies in
`ℚ(ζ, 2^{1/N})`, and `Ξ_{0,0}(−1) = 4/(1 − √2)`.
(iv) `Ξ_{2i,2j} = 0` exactly when `T_s(−i; ζ̄) = 0`; for `i + j ≡ 0 mod N` exactly when `i` is
odd; and, if `4 ∣ N`, for `(i, j) ≡ (N/2, N/2 + 1)` or `(N/2 + 1, N/2)` mod `N`.
(v) For the sign twist `(−1)^m`: `Ξ⁻_{d,e} = Ξ_{d+N,e}`, and `𝔉⁻(2k, 2l)/E₂ → x^{k+l}Ξ_{2k+N,2l}`.

Scope: `𝔉(2i, 2j) = n75_o_F ζ t i j` at `q = ζe^{−t}` (the double sum of Theorem 170 of v174),
`E₂ = n75_o_E2`, `T_s = rk_Ts` (Lemma P169), `g(p) = Σ_{l<M} (−1)^l p^{l²}`,
`H_s(p) = Σ_{a≤s} [s choose a]_p`; (ii) holds for every `s ≥ 0` with `s ≡ −(i + j)` (not only
`s < N`); `ℚ(ζ, 2^{1/N})` is the intermediate field `ℚ(ζ, x)` of `ℂ`. Theorem 172 (b) is
re-proved for the analytic double sums from (R1) (`N75OR1`, `N75OAlg`).
[formalises: v175 Theorem 173] -/
theorem n75_o_theorem173 (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    (n75_o_Xi M ζ 0 0 ≠ 0 ∧ Tendsto (fun t ↦ t * Real.log ‖n75_o_F ζ t 0 0‖) (𝓝[>] 0)
      (𝓝 (Real.pi ^ 2 / 6 / ((2 * M : ℕ) : ℝ) ^ 2))) ∧
    (∀ (i j : ℤ) (s : ℕ), ((2 * M : ℕ) : ℤ) ∣ s + i + j →
      n75_o_Xi M ζ i j = (-(n74_b_xo (2 * M) : ℂ)) ^ s * rk_Ts ζ⁻¹ s (-i) * n75_o_Xi M ζ 0 0) ∧
    (n75_o_Xi M ζ 0 0 = ((2 * M : ℕ) : ℂ) ^ 2 /
      ((∑ l ∈ range M, (-1 : ℂ) ^ l * ζ⁻¹ ^ (l ^ 2)) *
        ∑ s ∈ range (2 * M), (-(n74_b_xo (2 * M) : ℂ)) ^ s *
          ∑ a ∈ range (s + 1), qChoose ζ⁻¹ s a) ∧
      (∀ i j : ℤ, n75_o_Xi M ζ i j ∈ n75_o_KF M ζ) ∧
      n75_o_Xi 1 (-1) 0 0 = 4 / (1 - (√2 : ℝ))) ∧
    ((∀ (i j : ℤ) (s : ℕ), ((2 * M : ℕ) : ℤ) ∣ s + i + j →
      (n75_o_Xi M ζ i j = 0 ↔ rk_Ts ζ⁻¹ s (-i) = 0)) ∧
    (∀ i j : ℤ, ((2 * M : ℕ) : ℤ) ∣ i + j → (n75_o_Xi M ζ i j = 0 ↔ Odd i)) ∧
    (Even M → ∀ i j : ℤ, (((2 * M : ℕ) : ℤ) ∣ i - M ∧ ((2 * M : ℕ) : ℤ) ∣ j - (M + 1)) ∨
      (((2 * M : ℕ) : ℤ) ∣ i - (M + 1) ∧ ((2 * M : ℕ) : ℤ) ∣ j - M) →
        n75_o_Xi M ζ i j = 0)) ∧
    (∀ k l : ℤ, n74_b_Xif M ζ (-1) 1 2 (-1) 2 k l = n75_o_Xi M ζ (k + M) l ∧
      Tendsto (fun t ↦ n74_b_f ζ t (-1) 1 2 (-1) 2 (2 * k) (2 * l) 1 1 / n75_o_E2 M ζ t)
        (𝓝[>] 0) (𝓝 ((n74_b_xo (2 * M) : ℂ) ^ k * (n74_b_xo (2 * M) : ℂ) ^ l *
          n75_o_Xi M ζ (k + M) l))) :=
  ⟨⟨(n75_o_Xi00 hζ hM).1, n75_o_T173i hζ hM⟩, n75_o_T173ii hζ hM,
    ⟨(n75_o_Xi00 hζ hM).2, n75_o_Xi_mem hζ hM, n75_o_Xi00_neg_one⟩, n75_o_T173iv hζ hM,
    fun k l ↦ ⟨n75_o_T173v hζ hM k l, n75_o_T173v_lim hζ hM k l⟩⟩

end MockTheta.N75
