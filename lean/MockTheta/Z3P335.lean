module

public import MockTheta.T325
public import MockTheta.Z2Frob
public import QSeries.WeightFiltration
import Mathlib.Tactic

/-!
# v246 Lemma P335: weighted expansions of `N_{3^a}` and `N_{5^a}`

In `𝔽_p[π][s]` (`π = C X`, `s = X`) with `wt π = p`, `wt s = p − 1`, the ideal
`wI p (p − 1) V` is spanned by the monomials of weight `≥ V`
(`QSeries.WeightFiltration`). The transfer matrix `N_k(x; q)` is `T3.t3_N`, over any commutative
ring. The inductions of the paper: `N_{pL}(x) = Π_k N_L(x q^{kL})`, where
`N_L(x q^{kL}) = N_L(s + Δ_k)` differs from `N_L(s)` by higher weight (Taylor in `s`), then the
`p`-th power in characteristic `p`, Cayley–Hamilton, and the trace (Lemma P334 (3)) and
determinant (Lemma P309 (b)) of `N_L`.
-/

@[expose] public section

open Polynomial Finset Matrix QSeries.WeightFiltration MockTheta.T3 MockTheta.Z2

noncomputable section

namespace MockTheta.Z3

/-! ## Generic facts about `N_k` and `2 × 2` matrices -/

section Gen

variable {R : Type*} [CommRing R]

/-- **Lemma P309 (b)** over any commutative ring: `det N_k(x; q) = (−x)^k q^{k(k−1)/2}`. -/
lemma z3_det (q x : R) : ∀ k, (t3_N q x k).det = (-x) ^ k * q ^ (k * (k - 1) / 2)
  | 0 => by simp [t3_N_zero]
  | k + 1 => by
    rw [t3_N_succ, det_mul, z3_det q x k, det_fin_two_of, Nat.add_sub_cancel, zf_tri k,
      pow_add, pow_succ]
    ring

lemma z3_CH (E : Matrix (Fin 2) (Fin 2) R) : E * E = E.trace • E - E.det • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, trace_fin_two, det_fin_two] <;> ring

lemma z3_det_add_smul_one (N : Matrix (Fin 2) (Fin 2) R) (c : R) :
    (N + c • 1).det = N.det + c * N.trace + c ^ 2 := by
  simp [det_fin_two, trace_fin_two]; ring

lemma z3_trace_add_smul_one (N : Matrix (Fin 2) (Fin 2) R) (c : R) :
    (N + c • 1).trace = N.trace + 2 * c := by
  simp [trace_fin_two]; ring

/-- `E³ = (τ² − δ)E − τδ` for a `2 × 2` matrix with trace `τ` and determinant `δ`. -/
lemma z3_cube (E : Matrix (Fin 2) (Fin 2) R) :
    E ^ 3 = (E.trace ^ 2 - E.det) • E - (E.trace * E.det) • 1 := by
  have h := z3_CH E
  calc E ^ 3 = (E * E) * E := by rw [pow_succ, pow_two]
    _ = (E.trace • E - E.det • 1) * E := by rw [h]
    _ = E.trace • (E * E) - E.det • E := by rw [sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
    _ = _ := by rw [h]; module

/-- `E⁵ = (τ⁴ − 3τ²δ + δ²)E − (τ³ − 2τδ)δ` for a `2 × 2` matrix. -/
lemma z3_pow5 (E : Matrix (Fin 2) (Fin 2) R) :
    E ^ 5 = (E.trace ^ 4 - 3 * E.trace ^ 2 * E.det + E.det ^ 2) • E -
      ((E.trace ^ 3 - 2 * E.trace * E.det) * E.det) • 1 := by
  have h := z3_CH E
  have h4 : E ^ 4 = (E.trace ^ 3 - 2 * E.trace * E.det) • E - ((E.trace ^ 2 - E.det) * E.det) • 1 :=
    calc E ^ 4 = E ^ 3 * E := pow_succ _ _
      _ = ((E.trace ^ 2 - E.det) • E - (E.trace * E.det) • 1) * E := by rw [z3_cube]
      _ = (E.trace ^ 2 - E.det) • (E * E) - (E.trace * E.det) • E := by
        rw [sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
      _ = _ := by rw [h]; module
  calc E ^ 5 = E ^ 4 * E := pow_succ _ _
    _ = ((E.trace ^ 3 - 2 * E.trace * E.det) • E - ((E.trace ^ 2 - E.det) * E.det) • 1) * E := by
      rw [h4]
    _ = (E.trace ^ 3 - 2 * E.trace * E.det) • (E * E) - ((E.trace ^ 2 - E.det) * E.det) • E := by
      rw [sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
    _ = _ := by rw [h]; module

lemma z3_natCast_mul_smul (k : ℕ) (c : R) (M : Matrix (Fin 2) (Fin 2) R) :
    (k : Matrix (Fin 2) (Fin 2) R) * (c • M) = ((k : R) * c) • M := by
  rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul R, smul_smul]

lemma z3_smul_one_ofNat (n : ℕ) [n.AtLeastTwo] :
    ((OfNat.ofNat n : R) • 1 : Matrix (Fin 2) (Fin 2) R) = OfNat.ofNat n := by
  rw [← Nat.cast_ofNat (R := R), Nat.cast_smul_eq_nsmul, nsmul_one, Nat.cast_ofNat]

lemma z3_N_eq_Mf {K : Type*} [Field K] (q x : K) (m : ℕ) : t3_N q x m = zf_Mf q x 0 m := by
  rw [zf_Mf_entries]; ext i j; fin_cases i <;> fin_cases j <;> simp [t3_N, t3_P_eq_zf]

lemma z3_ti_map {S : Type*} [CommRing S] (f : R →+* S) (m i : ℕ) (q : R) :
    f (zf_ti m i q) = zf_ti m i (f q) := by
  simp [zf_ti, map_qChoose]

variable [IsDomain R]

/-- **Lemma P309 (a)**: `tr N_m(x; q) − 1 = Σ_{i=1}^{(m−1)/2} t_i(q) xⁱ` over a domain. -/
lemma z3_trace (q x : R) {m : ℕ} (hm : Odd m) :
    (t3_N q x m).trace - 1 = ∑ j ∈ range ((m - 1) / 2), x ^ (j + 1) * zf_ti m (j + 1) q := by
  apply IsFractionRing.injective R (FractionRing R)
  have h := zf_trace_ti (algebraMap R (FractionRing R) q) (algebraMap R _ x) hm
  rw [← z3_N_eq_Mf, ← t3_N_map] at h
  simp only [trace_fin_two, Matrix.map_apply] at h
  simp only [map_sub, map_one, map_sum, map_mul, map_pow, z3_ti_map, trace_fin_two, map_add]
  exact h

/-- `T_m(η^{−1}u; q) = η^{−1} u Q_m(u; q)` with `η^{−1} = q^{(m−1)/2}`, over a domain. -/
lemma z3_T_Q {m : ℕ} (hm : Odd m) (q u : R) :
    t3_P q (q ^ ((m - 1) / 2) * u) 1 0 (m + 1) = q ^ ((m - 1) / 2) * u * (zf_Q m q).eval u := by
  apply IsFractionRing.injective R (FractionRing R)
  have h := zf_T_Q hm (algebraMap R (FractionRing R) q) (algebraMap R _ u)
  simp only [zf_T, ← t3_P_eq_zf] at h
  rw [map_mul, map_mul, map_pow, t3_P_map, map_mul, map_pow, map_one, map_zero, ← eval₂_hom,
    ← eval_map, zf_Q_map]
  exact h

end Gen

/-! ## Matrices with entries of high weight -/

section Weight

variable {A : Type*} [CommRing A] {a b : ℕ}

lemma z3_MW_mul {U V W : ℕ} {M N : Matrix (Fin 2) (Fin 2) A[X][X]} (hM : MI (wI a b U) M)
    (hN : MI (wI a b V) N)
    (h : W ≤ U + V) : MI (wI a b W) (M * N) :=
  MI_mul ((wI_mul_le U V).trans (wI_anti h)) hM hN

lemma z3_MW_smul {U V W : ℕ} {c : A[X][X]} {M : Matrix (Fin 2) (Fin 2) A[X][X]}
    (hc : c ∈ wI a b U) (hM : MI (wI a b V) M) (h : W ≤ U + V) : MI (wI a b W) (c • M) :=
  MI_smul ((wI_mul_le U V).trans (wI_anti h)) hc hM

lemma z3_MW_anti {V V' : ℕ} {M : Matrix (Fin 2) (Fin 2) A[X][X]} (hM : MI (wI a b V') M)
    (h : V ≤ V') : MI (wI a b V) M :=
  MI_mono (wI_anti h) hM

/-- Substituting `s ↦ s + Δ` in every entry changes a matrix by higher weight. -/
lemma z3_MW_comp {W D : ℕ} {E : Matrix (Fin 2) (Fin 2) A[X][X]} {Δ : A[X][X]}
    (hE : MI (wI a b W) E)
    (hΔ : Δ ∈ wI a b D) (hbD : b ≤ D) :
    MI (wI a b (W + D - b)) (E.map (compRingHom (X + Δ)) - E) := fun i j ↦ by
  have h := comp_sub_mem (hE i j) hΔ hbD
  simpa [compRingHom, Polynomial.comp] using h

/-- Three factors: `G₂G₁G₀ − N³` is a sum of terms with one `G_k − N`. -/
lemma z3_prod3 {J : Ideal A[X][X]} {N G0 G1 G2 : Matrix (Fin 2) (Fin 2) A[X][X]}
    (h0 : MI J (G0 - N)) (h1 : MI J (G1 - N)) (h2 : MI J (G2 - N)) :
    MI J (G2 * G1 * G0 - N ^ 3) := by
  have e : G2 * G1 * G0 - N ^ 3 = (G2 - N) * G1 * G0 + N * (G1 - N) * G0 + N * N * (G0 - N) := by
    noncomm_ring
  rw [e]
  exact MI_add (MI_add (MI_mul_right _ (MI_mul_right _ h2))
    (MI_mul_right _ (MI_mul_left _ h1))) (MI_mul_left _ h0)

lemma z3_MW_pow {U : ℕ} {E : Matrix (Fin 2) (Fin 2) A[X][X]} (hE : MI (wI a b U) E) :
    ∀ n : ℕ, MI (wI a b (n * U)) (E ^ n)
  | 0 => by rw [zero_mul]; exact fun _ _ ↦ mem_zero _
  | n + 1 => by rw [pow_succ]; exact z3_MW_mul (z3_MW_pow hE n) hE (by rw [add_mul, one_mul])

lemma z3_MW_deriv {W : ℕ} {E : Matrix (Fin 2) (Fin 2) A[X][X]} (hE : MI (wI a b W) E) :
    MI (wI a b (W - b)) (E.map derivative) := fun i j ↦ derivative_mem (hE i j)

/-- Taylor to second order for matrices. -/
lemma z3_MW_comp2 {W D : ℕ} {E : Matrix (Fin 2) (Fin 2) A[X][X]} {Δ : A[X][X]}
    (hE : MI (wI a b W) E) (hΔ : Δ ∈ wI a b D) (hbD : b ≤ D) :
    MI (wI a b (W + 2 * D - 2 * b))
      (E.map (compRingHom (X + Δ)) - E - Δ • E.map derivative) := fun i j ↦ by
  have h := comp_sub_deriv_mem (hE i j) hΔ hbD
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  exact h

/-- Five factors: `G₄⋯G₀ − H₄⋯H₀` is a sum of terms with one `G_k − H_k`. -/
lemma z3_prod5 {J : Ideal A[X][X]} {G H : ℕ → Matrix (Fin 2) (Fin 2) A[X][X]}
    (h : ∀ k, MI J (G k - H k)) :
    MI J (G 4 * G 3 * G 2 * G 1 * G 0 - H 4 * H 3 * H 2 * H 1 * H 0) := by
  have e : G 4 * G 3 * G 2 * G 1 * G 0 - H 4 * H 3 * H 2 * H 1 * H 0 =
      (G 4 - H 4) * G 3 * G 2 * G 1 * G 0 + H 4 * (G 3 - H 3) * G 2 * G 1 * G 0 +
      H 4 * H 3 * (G 2 - H 2) * G 1 * G 0 + H 4 * H 3 * H 2 * (G 1 - H 1) * G 0 +
      H 4 * H 3 * H 2 * H 1 * (G 0 - H 0) := by noncomm_ring
  rw [e]
  refine MI_add (MI_add (MI_add (MI_add ?_ ?_) ?_) ?_) ?_
  · exact MI_mul_right _ (MI_mul_right _ (MI_mul_right _ (MI_mul_right _ (h 4))))
  · exact MI_mul_right _ (MI_mul_right _ (MI_mul_right _ (MI_mul_left _ (h 3))))
  · exact MI_mul_right _ (MI_mul_right _ (MI_mul_left _ (h 2)))
  · exact MI_mul_right _ (MI_mul_left _ (h 1))
  · exact MI_mul_left _ (h 0)

/-- Linearisation of `Π_{k=4}^{0} (N + kD)`: the terms with two or more `D` are negligible. -/
lemma z3_lin5 {J K : Ideal A[X][X]} (hJK : J * J ≤ K) {N D : Matrix (Fin 2) (Fin 2) A[X][X]}
    (hD : MI J D) :
    MI K ((N + 4 * D) * (N + 3 * D) * (N + 2 * D) * (N + 1 * D) * N - (N ^ 5 +
      (N ^ 3 * D * N + 2 * (N ^ 2 * D * N ^ 2) + 3 * (N * D * N ^ 3) + 4 * (D * N ^ 4)))) := by
  set S2 := N * D * N + 2 * (D * N ^ 2)
  set S3 := N * S2 + 3 * (D * N ^ 3)
  have e : (N + 4 * D) * (N + 3 * D) * (N + 2 * D) * (N + 1 * D) * N - (N ^ 5 +
      (N ^ 3 * D * N + 2 * (N ^ 2 * D * N ^ 2) + 3 * (N * D * N ^ 3) + 4 * (D * N ^ 4))) =
      4 * (D * S3) + (N + 4 * D) * (3 * (D * S2) + (N + 3 * D) * (2 * (D * (D * N)))) := by
    simp only [S2, S3]; noncomm_ring
  have hS2 : MI J S2 := MI_add (MI_mul_right _ (MI_mul_left _ hD))
    (MI_mul_left _ (MI_mul_right _ hD))
  have hS3 : MI J S3 := MI_add (MI_mul_left _ hS2) (MI_mul_left _ (MI_mul_right _ hD))
  rw [e]
  refine MI_add (MI_mul_left _ (MI_mul hJK hD hS3)) (MI_mul_left _ (MI_add
    (MI_mul_left _ (MI_mul hJK hD hS2)) (MI_mul_left _ (MI_mul_left _ ?_))))
  exact MI_mul hJK hD (MI_mul_right _ hD)

/-- With `N = 3 + E` in characteristic `5`, the single-`D` part of the linearised product is a sum
of terms `E^a D E^b` with `a + b ≥ 3` (the sums `10, 10, 30, 5, 20, 35` vanish mod `5`). -/
lemma z3_S4 {J : Ideal A[X][X]} {E D : Matrix (Fin 2) (Fin 2) A[X][X]}
    (h5' : (5 : Matrix (Fin 2) (Fin 2) A[X][X]) = 0)
    (h : ∀ i j : ℕ, 3 ≤ i + j → i ≤ 3 → j ≤ 4 → MI J (E ^ i * D * E ^ j)) :
    MI J ((3 + E) ^ 3 * D * (3 + E) + 2 * ((3 + E) ^ 2 * D * (3 + E) ^ 2) +
      3 * ((3 + E) * D * (3 + E) ^ 3) + 4 * (D * (3 + E) ^ 4)) := by
  have e : (3 + E) ^ 3 * D * (3 + E) + 2 * ((3 + E) ^ 2 * D * (3 + E) ^ 2) +
      3 * ((3 + E) * D * (3 + E) ^ 3) + 4 * (D * (3 + E) ^ 4) =
      5 * (162 * D + 162 * (D * E) + 63 * (D * E ^ 2) + 54 * (E * D) + 36 * (E * D * E) +
        9 * (E ^ 2 * D)) +
      (57 * (E ^ 0 * D * E ^ 3) + 4 * (E ^ 0 * D * E ^ 4) + 39 * (E ^ 1 * D * E ^ 2) +
        3 * (E ^ 1 * D * E ^ 3) + 21 * (E ^ 2 * D * E ^ 1) + 2 * (E ^ 2 * D * E ^ 2) +
        3 * (E ^ 3 * D * E ^ 0) + 1 * (E ^ 3 * D * E ^ 1)) := by
    noncomm_ring
  rw [e, h5', zero_mul, zero_add]
  refine MI_add (MI_add (MI_add (MI_add (MI_add (MI_add (MI_add ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;>
    exact MI_mul_left _ (h _ _ (by norm_num) (by norm_num) (by norm_num))

end Weight

/-! ## From `N_m` to `Q_m` -/

section QofT

variable {A : Type*} [CommRing A] {a b : ℕ}

lemma z3_shift' (q k : A[X]) (y : A[X][X]) (L : ℕ) :
    t3_N (C q) y L = (t3_N (C q) (X + C k) L).map (compRingHom (X + (y - (X + C k)))) := by
  rw [t3_N_map]
  congr 1
  · change C q = (C q).comp _
    rw [C_comp]
  · change y = (X + C k : A[X][X]).comp (X + (y - (X + C k)))
    rw [add_comp, X_comp, C_comp]
    ring

variable [IsDomain A]

/-- If `T_m(u₀ + s; q) = k · main + O(wt > W)` with `u₀ = k`, `k² = 1`, `q = C q₀`,
`q₀^{(m−1)/2} ≡ 1` modulo weight `b + 1`, then `Q_m(u₀ + t; q) = main + O(wt > W)`. -/
lemma z3_Q_of_T {W m : ℕ} (hm : Odd m) (hb : 1 ≤ b) (q0 k : A[X]) (hk : k * k = 1)
    {main : A[X][X]} (hmain : main ∈ wI a b W)
    (hq : C (q0 ^ ((m - 1) / 2) - 1) ∈ wI a b (b + 1))
    (hT : (t3_N (C q0) (X + C k) m) 0 1 - C k * main ∈ wI a b (W + 1)) :
    (zf_Q m (C q0)).eval (X + C k) - main ∈ wI a b (W + 1) := by
  set d := (m - 1) / 2
  set u : A[X][X] := X + C k
  set y : A[X][X] := C q0 ^ d * u
  have hqd : (C q0 : A[X][X]) ^ d - 1 = C (q0 ^ d - 1) := by rw [map_sub, map_pow, map_one]
  have hε : y - u ∈ wI a b (b + 1) := by
    rw [show y - u = (C q0 ^ d - 1) * u by ring, hqd]; exact Ideal.mul_mem_right _ _ hq
  -- `T_m(y) = k main + O(wt > W)`
  have hTy : (t3_N (C q0) y m) 0 1 - C k * main ∈ wI a b (W + 1) := by
    rw [z3_shift' q0 k y m, Matrix.map_apply]
    set T := t3_N (C q0) (X + C k) m 0 1
    have h1 := comp_mem hT hε (Nat.le_succ b)
    have h2 := comp_sub_mem hmain hε (Nat.le_succ b)
    rw [sub_comp, mul_comp, C_comp] at h1
    have e : (compRingHom (X + (y - (X + C k)))) T - C k * main =
        (T.comp (X + (y - u)) - C k * main.comp (X + (y - u))) +
          C k * (main.comp (X + (y - u)) - main) := by
      change T.comp _ - _ = _; ring
    rw [e]
    exact Ideal.add_mem _ h1 (Ideal.mul_mem_left _ _ (mem_anti h2 (by omega)))
  have hTQ : (t3_N (C q0) y m) 0 1 = C q0 ^ d * u * (zf_Q m (C q0)).eval u := by
    have := z3_T_Q hm (C q0) u
    simpa [t3_N] using this
  rw [hTQ] at hTy
  have hk' : C k * C k = (1 : A[X][X]) := by rw [← map_mul, hk, map_one]
  refine cancel_mem (u := C k * (C q0 ^ d * u)) ?_ ?_
  · have e1 : C k * (C q0 ^ d * u) - 1 = C k * C q0 ^ d * X + (C q0 ^ d - 1) := by
      simp only [u]; linear_combination (C q0 ^ d) * hk'
    rw [e1, hqd]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (mem_anti X_mem hb))
      (mem_anti hq (by omega))
  · have e : C k * (C q0 ^ d * u) * ((zf_Q m (C q0)).eval u - main) =
        C k * (C q0 ^ d * u * (zf_Q m (C q0)).eval u - C k * main) +
          main * (1 - C k * C q0 ^ d * u) := by linear_combination main * hk'
    have e2 : 1 - C k * C q0 ^ d * u = -((C q0 ^ d - 1) + C k * C q0 ^ d * X) := by
      simp only [u]; linear_combination (-(C q0 ^ d)) * hk'
    rw [e, e2, hqd]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ hTy) (mul_mem' hmain ((Ideal.neg_mem_iff _).2
      (Ideal.add_mem _ (mem_anti hq (Nat.le_succ b)) (Ideal.mul_mem_left _ _ X_mem))) (by omega))

end QofT

/-! ## `p = 3` -/

section P3

local notation "R3" => (ZMod 3)[X][X]

/-- `J₃ = (−1 −1; 1 1)`. -/
def z3_J3 : Matrix (Fin 2) (Fin 2) R3 := !![-1, -1; 1, 1]

/-- `s(s³ + π²)ⁿ`, of weight `6n + 2`. -/
def z3_m3 (n : ℕ) : R3 := X * (X ^ 3 + C X ^ 2) ^ n

lemma z3_h3 : (3 : R3) = 0 := by
  have : ((3 : ℕ) : R3) = 0 := CharP.cast_eq_zero _ 3
  exact_mod_cast this

lemma z3_P3_mem : (X ^ 3 + C X ^ 2 : R3) ∈ wI 3 2 6 :=
  Ideal.add_mem _ (pow_mem (X_mem (a := 3) (b := 2)) 3) (pow_mem (CX_mem (a := 3) (b := 2)) 2)

lemma z3_m3_mem (n : ℕ) : z3_m3 n ∈ wI 3 2 (6 * n + 2) :=
  mul_mem' X_mem (pow_mem z3_P3_mem n) (by omega)

lemma z3_mem3 {f : R3} (g h : R3) (e : f = C X * g + X ^ 2 * h) : f ∈ wI 3 2 3 := by
  rw [e]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ CX_mem)
    (Ideal.mul_mem_right _ _ (mem_anti (pow_mem X_mem 2) (by norm_num)))

/-- Base case `a = 1`: `N₃(−1 + s; 1 + π) = −I + sJ₃ + O(wt ≥ 3)`. -/
lemma z3_base3 : MI (wI 3 2 3 : Ideal R3)
    (t3_N (C (1 + X) : R3) (X - 1) 3 - (-1 + z3_m3 0 • z3_J3)) := by
  have e : t3_N (C (1 + X) : R3) (X - 1) 3 - (-1 + z3_m3 0 • z3_J3) =
      !![2 + X + (X - 1) * ((1 + C X) + (1 + C X) ^ 2),
        (X - 1) + (X - 1) * (1 + C X) ^ 2 * (X - 1) + X;
        1 + (X - 1) * (1 + C X) - X, 0] := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [t3_N, t3_P, z3_m3, z3_J3] <;> ring
  rw [e]
  refine MI_of (z3_mem3 (C X * (X - 1)) 0 ?_) (z3_mem3 ((X - 1) ^ 2 * (2 + C X)) 1 ?_)
    (z3_mem3 (X - 1) 0 ?_) (Ideal.zero_mem _)
  · linear_combination (X + (X - 1) * C X) * z3_h3
  · ring
  · ring

/-- `q = 1 + π` and `x = −1 + s` in `𝔽₃[π][s]`. -/
abbrev z3_q3 : R3 := C (1 + X)
abbrev z3_x3 : R3 := X - 1

/-- `π^{3^e} ∣ q^{3^e c} − 1` (Frobenius). -/
lemma z3_qpow3 (e c : ℕ) : (C X ^ 3 ^ e : R3) ∣ z3_q3 ^ (3 ^ e * c) - 1 := by
  have h := sub_dvd_pow_sub_pow (1 + C X ^ 3 ^ e : R3) 1 c
  rw [one_pow, add_sub_cancel_left] at h
  have e1 : (C (1 + X) : R3) ^ (3 ^ e * c) = (1 + C X ^ 3 ^ e) ^ c := by
    rw [pow_mul, ← map_pow, add_pow_char_pow, one_pow, map_add, map_one, map_pow]
  rw [show z3_q3 = C (1 + X) from rfl, e1]
  exact h

lemma z3_Δ3 (e c : ℕ) : z3_x3 * z3_q3 ^ (3 ^ e * c) - z3_x3 ∈ (wI 3 2 (3 * 3 ^ e) : Ideal R3) := by
  rw [show z3_x3 * z3_q3 ^ (3 ^ e * c) - z3_x3 = z3_x3 * (z3_q3 ^ (3 ^ e * c) - 1) by ring]
  refine dvd_mem (mem_anti (pow_mem CX_mem (3 ^ e)) (by rw [mul_comm])) ?_
  exact Dvd.dvd.mul_left (z3_qpow3 e c) _

/-- The coefficients `t_i(1 + π)` for `m = 3^{a+1}` (Lemma P334 (3)). -/
lemma z3_ti3 (a : ℕ) {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ (3 ^ (a + 1) - 1) / 2) :
    ∃ w : (ZMod 3)[X], zf_ti (3 ^ (a + 1)) i (1 + X) =
      (if i = 3 ^ a then X ^ (2 * 3 ^ a) else 0) + X ^ (2 * 3 ^ a + 1) * w := by
  have h := zf_P334_3_coeff (p := 3) (a := a + 1) (by omega) hi1 hi
  have e : 3 ^ (a + 1) - 3 ^ a = 2 * 3 ^ a := by rw [pow_succ]; omega
  simp only [Nat.add_sub_cancel, e] at h
  obtain ⟨w, hw⟩ := h
  refine ⟨w, ?_⟩
  have ht : 1 ≤ 3 ^ a := Nat.one_le_pow _ _ (by norm_num)
  have hdiv : 3 ^ a ∣ i ↔ i = 3 ^ a := by
    refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ h ▸ dvd_rfl⟩
    have h3 : 3 ^ (a + 1) = 3 * 3 ^ a := by rw [pow_succ]; ring
    rw [h3, hc] at hi
    have hc2 : c < 2 := by
      by_contra hc2
      have : 3 ^ a * 2 ≤ 3 ^ a * c := Nat.mul_le_mul_left _ (by omega)
      omega
    have hc0 : c ≠ 0 := by rintro rfl; omega
    rw [hc, show c = 1 by omega, mul_one]
  by_cases h' : i = 3 ^ a
  · have hd : 3 ^ a ∣ i := hdiv.2 h'
    subst h'
    simp only [hd, ite_true, Nat.div_self (pow_pos (by norm_num : 0 < 3) a)] at hw
    norm_num at hw
    simp only [ite_true]
    linear_combination hw
  · have hd : ¬ 3 ^ a ∣ i := fun h ↦ h' (hdiv.1 h)
    simp only [hd, h', ite_false, sub_zero] at hw ⊢
    rw [hw, zero_add]

/-- `τ = tr N_{3^{a+1}}(−1 + s; 1 + π) − 1 = −π^{2·3^a} + O(wt > 2·3^{a+1})`. -/
lemma z3_tau3 (a : ℕ) : (t3_N z3_q3 z3_x3 (3 ^ (a + 1))).trace - 1 + C X ^ (2 * 3 ^ a) ∈
    (wI 3 2 (2 * 3 ^ (a + 1) + 1) : Ideal R3) := by
  have ht : 1 ≤ 3 ^ a := Nat.one_le_pow _ _ (by norm_num)
  have h3 : 3 ^ (a + 1) = 3 * 3 ^ a := by rw [pow_succ]; ring
  have hodd : Odd (3 ^ (a + 1)) := Odd.pow (by decide)
  rw [z3_trace z3_q3 z3_x3 hodd]
  have hj0 : 3 ^ a - 1 ∈ range ((3 ^ (a + 1) - 1) / 2) := mem_range.2 (by omega)
  rw [← Finset.add_sum_erase _ _ hj0, add_right_comm]
  refine Ideal.add_mem _ ?_ (Ideal.sum_mem _ fun j hj ↦ ?_)
  swap
  · obtain ⟨hj1, hj⟩ := mem_erase.1 hj
    have hj := mem_range.1 hj
    obtain ⟨w, hw⟩ := z3_ti3 a (i := j + 1) (by omega) (by omega)
    rw [ite_eq_right (by omega), zero_add] at hw
    rw [show z3_q3 = C (1 + X) from rfl, ← z3_ti_map, hw, map_mul, map_pow]
    refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ ?_)
    exact mem_anti (pow_mem CX_mem _) (by omega)
  · obtain ⟨w, hw⟩ := z3_ti3 a (i := 3 ^ a - 1 + 1) (by omega) (by omega)
    rw [ite_eq_left (by omega), show 3 ^ a - 1 + 1 = 3 ^ a by omega] at hw
    rw [show 3 ^ a - 1 + 1 = 3 ^ a by omega, show z3_q3 = C (1 + X) from rfl, ← z3_ti_map, hw,
      map_add, map_mul, map_pow, map_pow, show z3_x3 = X - 1 from rfl, sub_pow_char_pow, one_pow]
    have e : (X ^ 3 ^ a - 1) * (C X ^ (2 * 3 ^ a) +
        C X ^ (2 * 3 ^ a + 1) * C w) + C X ^ (2 * 3 ^ a) = X ^ 3 ^ a * C X ^ (2 * 3 ^ a) +
        (X ^ 3 ^ a - 1) * (C X ^ (2 * 3 ^ a + 1) * C w) := by ring
    rw [e]
    refine Ideal.add_mem _ (mul_mem' (pow_mem X_mem _) (pow_mem CX_mem _) ?_)
      (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (mem_anti (pow_mem CX_mem _) ?_)))
    · omega
    · omega

/-- `det N_{3^{a+1}}(−1 + s; 1 + π) = 1 − s^{3^{a+1}} + O(wt ≥ 3^{a+2})`. -/
lemma z3_detN3 (a : ℕ) : (t3_N z3_q3 z3_x3 (3 ^ (a + 1))).det - (1 - X ^ 3 ^ (a + 1)) ∈
    (wI 3 2 (3 * 3 ^ (a + 1)) : Ideal R3) := by
  obtain ⟨k, hk⟩ : Odd (3 ^ (a + 1)) := Odd.pow (by decide)
  have h2 : 3 ^ (a + 1) * (3 ^ (a + 1) - 1) / 2 = 3 ^ (a + 1) * k := by
    rw [hk, Nat.add_sub_cancel, show (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) by ring,
      Nat.mul_div_cancel_left _ two_pos]
  rw [z3_det, h2, show -z3_x3 = 1 - X by ring, sub_pow_char_pow, one_pow]
  rw [show (1 - X ^ 3 ^ (a + 1)) * z3_q3 ^ (3 ^ (a + 1) * k) - (1 - X ^ 3 ^ (a + 1)) =
    (1 - X ^ 3 ^ (a + 1)) * (z3_q3 ^ (3 ^ (a + 1) * k) - 1) by ring]
  exact dvd_mem (mem_anti (pow_mem CX_mem _) (by rw [mul_comm])) ((z3_qpow3 _ k).mul_left _)

/-- `N_L(y) = N_L(x)` with `s ↦ s + (y − x)` in every entry. -/
lemma z3_shift {A : Type*} [CommRing A] (q : A[X]) (y : A[X][X]) (L : ℕ) :
    t3_N (C q) y L = (t3_N (C q) (X - 1) L).map (compRingHom (X + (y - (X - 1)))) := by
  rw [t3_N_map]
  congr 1
  · change C q = (C q).comp _
    rw [C_comp]
  · change y = (X - 1 : A[X][X]).comp (X + (y - (X - 1)))
    rw [sub_comp, X_comp, one_comp]
    ring

/-- The inductive step of Lemma P335 (1). -/
lemma z3_step3 (a : ℕ) (ih : MI (wI 3 2 (3 ^ (a + 1)) : Ideal R3)
    (t3_N z3_q3 z3_x3 (3 ^ (a + 1)) - (-1 + z3_m3 ((3 ^ a - 1) / 2) • z3_J3))) :
    MI (wI 3 2 (3 ^ (a + 2)) : Ideal R3)
      (t3_N z3_q3 z3_x3 (3 ^ (a + 2)) - (-1 + z3_m3 ((3 ^ (a + 1) - 1) / 2) • z3_J3)) := by
  have ht : 1 ≤ 3 ^ a := Nat.one_le_pow _ _ (by norm_num)
  have hL : 3 ^ (a + 1) = 3 * 3 ^ a := by rw [pow_succ]; ring
  have h3L : 3 ^ (a + 2) = 3 * 3 ^ (a + 1) := by rw [pow_succ]; ring
  obtain ⟨n, hn⟩ : Odd (3 ^ a) := Odd.pow (by decide)
  have hn1 : (3 ^ a - 1) / 2 = n := by omega
  have hn2 : (3 ^ (a + 1) - 1) / 2 = 3 ^ a + n := by omega
  rw [hn1] at ih
  rw [hn2, h3L]
  set L := 3 ^ (a + 1) with hLdef
  set L' := 3 ^ a with hL'def
  set N := t3_N z3_q3 z3_x3 L with hN
  set E := N + 1 with hE
  have h6n : 6 * n + 2 = L - 1 := by omega
  -- `E = mJ + O(wt ≥ L)`, so `E = O(wt ≥ L − 1)`
  have hmJ : MI (wI 3 2 (L - 1) : Ideal R3) (z3_m3 n • z3_J3) :=
    MI_smul_of_mem (mem_anti (z3_m3_mem n) h6n.ge) _
  have hR : MI (wI 3 2 L : Ideal R3) (E - z3_m3 n • z3_J3) := by
    convert ih using 1; rw [hE]; abel
  have hEw : MI (wI 3 2 (L - 1) : Ideal R3) E := by
    have := MI_add (z3_MW_anti hR (Nat.sub_le L 1)) hmJ
    rwa [sub_add_cancel] at this
  -- the three blocks
  have hblk : t3_N z3_q3 z3_x3 (3 * L) = t3_N z3_q3 (z3_x3 * z3_q3 ^ (L + L)) L *
      t3_N z3_q3 (z3_x3 * z3_q3 ^ L) L * N := by
    rw [show 3 * L = (L + L) + L by ring, t3_N_add, t3_N_add, mul_assoc]
  have hG : ∀ c : ℕ, MI (wI 3 2 (3 * L) : Ideal R3)
      (t3_N z3_q3 (z3_x3 * z3_q3 ^ (L * c)) L - N) := fun c ↦ by
    rw [show z3_q3 = C (1 + X) from rfl, z3_shift, show (C (1 + X) : R3) = z3_q3 from rfl]
    have hd := z3_Δ3 (a + 1) c
    rw [← hLdef] at hd
    have e : (t3_N z3_q3 (X - 1) L).map (compRingHom (X + (z3_x3 * z3_q3 ^ (L * c) - (X - 1))))
        - N = E.map (compRingHom (X + (z3_x3 * z3_q3 ^ (L * c) - z3_x3))) - E := by
      rw [hE, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _)]; abel
    rw [e]
    exact z3_MW_anti (z3_MW_comp hEw hd (by omega)) (by omega)
  have hprod := z3_prod3 (G0 := N) (G1 := t3_N z3_q3 (z3_x3 * z3_q3 ^ L) L)
    (G2 := t3_N z3_q3 (z3_x3 * z3_q3 ^ (L + L)) L) (J := (wI 3 2 (3 * L) : Ideal R3))
    (by rw [sub_self]; exact MI_zero _)
    (by have := hG 1; rwa [mul_one] at this) (by have := hG 2; rwa [mul_two] at this)
  -- Frobenius and Cayley–Hamilton
  have hN3 : N ^ 3 = E ^ 3 - 1 := by
    rw [show N = E - 1 by rw [hE]; abel, sub_pow_char_of_commute 3 (Commute.one_right _),
      one_pow]
  set τ := E.trace with hτdef
  set δ := E.det with hδdef
  set P := (X ^ 3 + C X ^ 2 : R3) ^ L' with hPdef
  have hP : P = X ^ L + C X ^ (2 * L') := by
    rw [hPdef, add_pow_char_pow, ← pow_mul, ← pow_mul, hL, mul_comm 3, mul_comm 2]
  have hPw : P ∈ (wI 3 2 (2 * L) : Ideal R3) :=
    mem_anti (pow_mem z3_P3_mem L') (by omega)
  have hτ1 : τ + C X ^ (2 * L') ∈ (wI 3 2 (2 * L + 1) : Ideal R3) := by
    have e : τ + C X ^ (2 * L') = (N.trace - 1 + C X ^ (2 * L')) + 3 * 1 := by
      rw [hτdef, hE, show N + 1 = N + (1 : R3) • 1 by rw [one_smul], z3_trace_add_smul_one]
      ring
    rw [e, z3_h3, zero_mul, add_zero]
    exact z3_tau3 a
  have hδ1 : δ + P ∈ (wI 3 2 (2 * L + 1) : Ideal R3) := by
    have e : δ + P = (N.det - (1 - X ^ L)) + (N.trace - 1 + C X ^ (2 * L')) + 3 * 1 := by
      rw [hδdef, hE, show N + 1 = N + (1 : R3) • 1 by rw [one_smul], z3_det_add_smul_one, hP]
      ring
    rw [e, z3_h3, zero_mul, add_zero]
    exact Ideal.add_mem _ (mem_anti (z3_detN3 a) (by omega)) (z3_tau3 a)
  have hτ : τ ∈ (wI 3 2 (2 * L) : Ideal R3) := by
    have := Ideal.sub_mem _ (mem_anti hτ1 (Nat.le_succ _))
      (mem_anti (pow_mem (CX_mem (a := 3) (b := 2)) (2 * L')) (by omega) :
        (C X ^ (2 * L') : R3) ∈ wI 3 2 (2 * L))
    rwa [add_sub_cancel_right] at this
  have hδ : δ ∈ (wI 3 2 (2 * L) : Ideal R3) := by
    have := Ideal.sub_mem _ (mem_anti hδ1 (Nat.le_succ _)) hPw
    rwa [add_sub_cancel_right] at this
  have hm' : z3_m3 (L' + n) = P * z3_m3 n := by rw [z3_m3, z3_m3, pow_add]; ring
  have key : t3_N z3_q3 z3_x3 (3 * L) - (-1 + z3_m3 (L' + n) • z3_J3) =
      (t3_N z3_q3 (z3_x3 * z3_q3 ^ (L + L)) L * t3_N z3_q3 (z3_x3 * z3_q3 ^ L) L * N - N ^ 3) +
      τ ^ 2 • E - (δ + P) • E + P • (E - z3_m3 n • z3_J3) - (τ * δ) • 1 := by
    rw [hblk, hN3, z3_cube E, hm', ← hτdef, ← hδdef]
    module
  rw [key]
  refine MI_sub (MI_add (MI_sub (MI_add hprod ?_) ?_) ?_) ?_
  · exact z3_MW_smul (pow_mem hτ 2) hEw (by omega)
  · exact z3_MW_smul hδ1 hEw (by omega)
  · exact z3_MW_smul hPw hR (by omega)
  · exact MI_smul_of_mem (mul_mem' hτ hδ (by omega)) _

/-- **Lemma P335 (1)**, the weighted expansion of `N_{3^a}`: for `a ≥ 1`, in `𝔽₃[π][s]`,
`N_{3^a}(−1 + s; 1 + π) = −I + s(s³ + π²)^{(3^{a−1}−1)/2} J₃ + O(wt > 3^a − 1)`. -/
theorem z3_P335_N3 {a : ℕ} (ha : 1 ≤ a) : MI (wI 3 2 (3 ^ a) : Ideal R3)
    (t3_N (C (1 + X) : R3) (X - 1) (3 ^ a) - (-1 + z3_m3 ((3 ^ (a - 1) - 1) / 2) • z3_J3)) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  induction b with
  | zero => simpa using z3_base3
  | succ b ih =>
    have := z3_step3 b (by simpa using ih (by omega))
    simpa using this

/-- **Lemma P335 (1)**, the weighted expansion of `Q_{3^a}`: for `a ≥ 1`, in `𝔽₃[π][t]`,
`Q_{3^a}(−1 + t; 1 + π) = t(t³ + π²)^{(3^{a−1}−1)/2} + O(wt > 3^a − 1)`. -/
theorem z3_P335_Q3 {a : ℕ} (ha : 1 ≤ a) :
    (zf_Q (3 ^ a) (C (1 + X) : R3)).eval (X - 1) - z3_m3 ((3 ^ (a - 1) - 1) / 2) ∈
      (wI 3 2 (3 ^ a) : Ideal R3) := by
  have hodd : Odd (3 ^ a) := Odd.pow (by decide)
  have hw : 6 * ((3 ^ (a - 1) - 1) / 2) + 2 + 1 = 3 ^ a := by
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    obtain ⟨n, hn⟩ : Odd (3 ^ b) := Odd.pow (by decide)
    rw [Nat.add_sub_cancel, hn, pow_succ]; omega
  have hX : (X - 1 : R3) = X + C (-1) := by rw [map_neg, map_one]; ring
  have h := z3_Q_of_T (a := 3) (b := 2) (W := 6 * ((3 ^ (a - 1) - 1) / 2) + 2) hodd
    (by norm_num) (1 + X : (ZMod 3)[X]) (-1) (by ring) (z3_m3_mem _) ?_ ?_
  · rwa [← hX, hw] at h
  · have hd := sub_dvd_pow_sub_pow (1 + X : (ZMod 3)[X]) 1 ((3 ^ a - 1) / 2)
    rw [one_pow, add_sub_cancel_left] at hd
    exact dvd_mem CX_mem (map_dvd C hd)
  · have h1 := z3_P335_N3 ha 0 1
    rw [hw, ← hX]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, z3_J3] at h1
    convert h1 using 1
    simp

end P3

/-! ## `p = 5` -/

section P5

local notation "R5" => (ZMod 5)[X][X]

local instance z3_fact5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- `J₅ = (3 1; 1 2)`. -/
def z3_J5 : Matrix (Fin 2) (Fin 2) R5 := !![3, 1; 1, 2]

/-- `s²(s⁵ + π⁴)ⁿ`, of weight `20n + 8`. -/
def z3_m5 (n : ℕ) : R5 := X ^ 2 * (X ^ 5 + C X ^ 4) ^ n

/-- `q = 1 + π` and `x = 1 + s` in `𝔽₅[π][s]`. -/
abbrev z3_q5 : R5 := C (1 + X)
abbrev z3_x5 : R5 := X + 1

lemma z3_h5 : (5 : R5) = 0 := by
  have : ((5 : ℕ) : R5) = 0 := CharP.cast_eq_zero _ 5
  exact_mod_cast this

lemma z3_h5M : (5 : Matrix (Fin 2) (Fin 2) R5) = 0 := by
  have : ((5 : ℕ) : Matrix (Fin 2) (Fin 2) R5) = 0 := CharP.cast_eq_zero _ 5
  exact_mod_cast this

lemma z3_P5_mem : (X ^ 5 + C X ^ 4 : R5) ∈ wI 5 4 20 :=
  Ideal.add_mem _ (pow_mem (X_mem (a := 5) (b := 4)) 5) (pow_mem (CX_mem (a := 5) (b := 4)) 4)

lemma z3_m5_mem (n : ℕ) : z3_m5 n ∈ wI 5 4 (20 * n + 8) :=
  mul_mem' (pow_mem X_mem 2) (pow_mem z3_P5_mem n) (by omega)

lemma z3_mem5 {f : R5} (A B Cc D : R5)
    (e : f = C X ^ 2 * A + C X * X * B + X ^ 3 * Cc + 5 * D) : f ∈ wI 5 4 9 := by
  rw [e, z3_h5, zero_mul, add_zero]
  refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
  · exact Ideal.mul_mem_right _ _ (mem_anti (pow_mem CX_mem 2) (by norm_num))
  · exact Ideal.mul_mem_right _ _ (mul_mem' CX_mem X_mem (by norm_num))
  · exact Ideal.mul_mem_right _ _ (mem_anti (pow_mem X_mem 3) (by norm_num))

/-- Base case `a = 1`: `N₅(1 + s; 1 + π) = 3I + s²J₅ + O(wt ≥ 9)`. -/
lemma z3_base5 : MI (wI 5 4 9 : Ideal R5)
    (t3_N z3_q5 z3_x5 5 - ((3 : R5) • 1 + z3_m5 0 • z3_J5)) := by
  intro i j
  fin_cases i <;> fin_cases j
  · refine z3_mem5 (C X ^ 4 * X ^ 2 + 2 * C X ^ 4 * X + C X ^ 4 + 7 * C X ^ 3 * X ^ 2 + 14 * C X ^
  3 * X + 7 * C X ^ 3 + 21 * C X ^ 2 * X ^ 2 + 43 * C X ^ 2 * X + 22 * C X ^ 2 + 34 * C X * X ^ 2
  + 73 * C X * X + 39 * C X + 31 * X ^ 2 + 72 * X + 41) (15 * X + 40) (0) (5 * C X + 2 * X + 1) ?_
    simp [t3_N, t3_P, z3_m5, z3_J5]; ring
  · refine z3_mem5 (C X ^ 4 * X ^ 3 + 3 * C X ^ 4 * X ^ 2 + 3 * C X ^ 4 * X + C X ^ 4 + 6 * C X ^
  3 * X ^ 3 + 18 * C X ^ 3 * X ^ 2 + 18 * C X ^ 3 * X + 6 * C X ^ 3 + 15 * C X ^ 2 * X ^ 3 + 46 *
  C X ^ 2 * X ^ 2 + 47 * C X ^ 2 * X + 16 * C X ^ 2 + 20 * C X * X ^ 3 + 65 * C X * X ^ 2 + 70 * C
  X * X + 25 * C X + 15 * X ^ 3 + 55 * X ^ 2 + 65 * X + 25) (6 * X ^ 2 + 27 * X + 36) (1) (3 * C X
  + X ^ 2 + 2 * X + 1) ?_
    simp [t3_N, t3_P, z3_m5, z3_J5]; ring
  · refine z3_mem5 (C X ^ 2 * X ^ 2 + 2 * C X ^ 2 * X + C X ^ 2 + 4 * C X * X ^ 2 + 9 * C X * X +
  5 * C X + 6 * X ^ 2 + 16 * X + 10) (4 * X + 14) (0) (2 * C X + X + 1) ?_
    simp [t3_N, t3_P, z3_m5, z3_J5]; ring
  · refine z3_mem5 (C X * X ^ 2 + 2 * C X * X + C X + 4 * X ^ 2 + 8 * X + 4) (5 * X + 10) (0) (C X
  + X) ?_
    simp [t3_N, t3_P, z3_m5, z3_J5]; ring

/-- `π^{5^e} ∣ q^{5^e c} − 1` (Frobenius). -/
lemma z3_qpow5 (e c : ℕ) : (C X ^ 5 ^ e : R5) ∣ z3_q5 ^ (5 ^ e * c) - 1 := by
  have h := sub_dvd_pow_sub_pow (1 + C X ^ 5 ^ e : R5) 1 c
  rw [one_pow, add_sub_cancel_left] at h
  have e1 : (C (1 + X) : R5) ^ (5 ^ e * c) = (1 + C X ^ 5 ^ e) ^ c := by
    rw [pow_mul, ← map_pow, add_pow_char_pow, one_pow, map_add, map_one, map_pow]
  rw [show z3_q5 = C (1 + X) from rfl, e1]
  exact h

lemma z3_sq_dvd {R : Type*} [CommRing R] (Y : R) : ∀ k : ℕ, Y ^ 2 ∣ (1 + Y) ^ k - 1 - k * Y
  | 0 => by simp
  | k + 1 => by
    obtain ⟨c, hc⟩ := z3_sq_dvd Y k
    exact ⟨(1 + Y) * c + k, by rw [pow_succ, Nat.cast_succ]; linear_combination (1 + Y) * hc⟩

/-- `Δ_c = x(q^{cL} − 1) = c x π^L + O(π^{2L})`. -/
lemma z3_Δ5 (e c : ℕ) : z3_x5 * z3_q5 ^ (5 ^ e * c) - z3_x5 - (c : R5) * z3_x5 * C X ^ 5 ^ e ∈
    (wI 5 4 (10 * 5 ^ e) : Ideal R5) := by
  have e1 : (C (1 + X) : R5) ^ (5 ^ e * c) = (1 + C X ^ 5 ^ e) ^ c := by
    rw [pow_mul, ← map_pow, add_pow_char_pow, one_pow, map_add, map_one, map_pow]
  rw [show z3_q5 = C (1 + X) from rfl, e1, show z3_x5 * (1 + C X ^ 5 ^ e) ^ c - z3_x5 -
    (c : R5) * z3_x5 * C X ^ 5 ^ e = z3_x5 * ((1 + C X ^ 5 ^ e) ^ c - 1 - (c : R5) * C X ^ 5 ^ e)
    by ring]
  refine Ideal.mul_mem_left _ _ (dvd_mem ?_ (z3_sq_dvd _ c))
  rw [← pow_mul]
  exact mem_anti (pow_mem CX_mem _) (by rw [mul_comm]; omega)

lemma z3_Δ5' (e c : ℕ) : z3_x5 * z3_q5 ^ (5 ^ e * c) - z3_x5 ∈ (wI 5 4 (5 * 5 ^ e) : Ideal R5) := by
  rw [show z3_x5 * z3_q5 ^ (5 ^ e * c) - z3_x5 = z3_x5 * (z3_q5 ^ (5 ^ e * c) - 1) by ring]
  refine dvd_mem (mem_anti (pow_mem CX_mem (5 ^ e)) (by rw [mul_comm])) ?_
  exact Dvd.dvd.mul_left (z3_qpow5 e c) _

/-- The coefficients `t_i(1 + π)` for `m = 5^{a+1}` (Lemma P334 (3)). -/
lemma z3_ti5 (a : ℕ) {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ (5 ^ (a + 1) - 1) / 2) :
    ∃ w : (ZMod 5)[X], zf_ti (5 ^ (a + 1)) i (1 + X) =
      (if i = 5 ^ a ∨ i = 2 * 5 ^ a then X ^ (4 * 5 ^ a) else 0) + X ^ (4 * 5 ^ a + 1) * w := by
  have h := zf_P334_3_coeff (p := 5) (a := a + 1) (by omega) hi1 hi
  have e : 5 ^ (a + 1) - 5 ^ a = 4 * 5 ^ a := by rw [pow_succ]; omega
  simp only [Nat.add_sub_cancel, e] at h
  obtain ⟨w, hw⟩ := h
  refine ⟨w, ?_⟩
  have ht : 1 ≤ 5 ^ a := Nat.one_le_pow _ _ (by norm_num)
  have h5 : 5 ^ (a + 1) = 5 * 5 ^ a := by rw [pow_succ]; ring
  have hdiv : 5 ^ a ∣ i ↔ i = 5 ^ a ∨ i = 2 * 5 ^ a := by
    refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ dvd_rfl) fun h ↦ h ▸ dvd_mul_left _ _⟩
    rw [h5, hc] at hi
    have hc2 : c < 3 := by
      by_contra hc2
      have : 5 ^ a * 3 ≤ 5 ^ a * c := Nat.mul_le_mul_left _ (by omega)
      omega
    have hc0 : c ≠ 0 := by rintro rfl; omega
    obtain rfl | rfl : c = 1 ∨ c = 2 := by omega
    · left; rw [hc, mul_one]
    · right; rw [hc, mul_comm]
  by_cases h' : i = 5 ^ a ∨ i = 2 * 5 ^ a
  · have hd : 5 ^ a ∣ i := hdiv.2 h'
    simp only [hd, ite_true] at hw
    simp only [h', ite_true]
    rcases h' with rfl | rfl
    · rw [Nat.div_self (pow_pos (by norm_num : 0 < 5) a)] at hw
      have hc : ((((1 : ℕ) : ZMod 5)⁻¹ * (((5 - 1 - 1).choose (1 - 1) : ℕ) : ZMod 5))) = 1 := by
        norm_num
      rw [hc, C_1, one_mul] at hw
      linear_combination hw
    · rw [Nat.mul_div_cancel _ (pow_pos (by norm_num : 0 < 5) a)] at hw
      have hc : ((((2 : ℕ) : ZMod 5)⁻¹ * (((5 - 1 - 2).choose (2 - 1) : ℕ) : ZMod 5))) = 1 := by
        rw [show (5 - 1 - 2 : ℕ).choose (2 - 1) = 2 from rfl, Nat.cast_ofNat]
        exact inv_mul_cancel₀ (by decide)
      rw [hc, C_1, one_mul] at hw
      linear_combination hw
  · have hd : ¬ 5 ^ a ∣ i := fun h ↦ h' (hdiv.1 h)
    simp only [hd, h', ite_false, sub_zero] at hw ⊢
    rw [hw, zero_add]

/-- `τ = tr N_{5^{a+1}}(1 + s; 1 + π) − 1 = 2π^{4·5^a} + O(wt > 4·5^{a+1})`. -/
lemma z3_tau5 (a : ℕ) : (t3_N z3_q5 z3_x5 (5 ^ (a + 1))).trace - 1 - 2 * C X ^ (4 * 5 ^ a) ∈
    (wI 5 4 (4 * 5 ^ (a + 1) + 1) : Ideal R5) := by
  have ht : 1 ≤ 5 ^ a := Nat.one_le_pow _ _ (by norm_num)
  have h5 : 5 ^ (a + 1) = 5 * 5 ^ a := by rw [pow_succ]; ring
  have hodd : Odd (5 ^ (a + 1)) := Odd.pow (by decide)
  rw [z3_trace z3_q5 z3_x5 hodd]
  have hj0 : 5 ^ a - 1 ∈ range ((5 ^ (a + 1) - 1) / 2) := mem_range.2 (by omega)
  have hj1 : 2 * 5 ^ a - 1 ∈ ((range ((5 ^ (a + 1) - 1) / 2)).erase (5 ^ a - 1)) :=
    mem_erase.2 ⟨by omega, mem_range.2 (by omega)⟩
  rw [← Finset.add_sum_erase _ _ hj0, ← Finset.add_sum_erase _ _ hj1,
    show ∀ u v w : R5, u + (v + w) - 2 * C X ^ (4 * 5 ^ a) =
      (u + v - 2 * C X ^ (4 * 5 ^ a)) + w from fun u v w ↦ by ring]
  refine Ideal.add_mem _ ?_ (Ideal.sum_mem _ fun j hj ↦ ?_)
  · obtain ⟨w1, hw1⟩ := z3_ti5 a (i := 5 ^ a - 1 + 1) (by omega) (by omega)
    obtain ⟨w2, hw2⟩ := z3_ti5 a (i := 2 * 5 ^ a - 1 + 1) (by omega) (by omega)
    rw [ite_eq_left (by omega)] at hw1 hw2
    rw [show 5 ^ a - 1 + 1 = 5 ^ a by omega] at hw1 ⊢
    rw [show 2 * 5 ^ a - 1 + 1 = 2 * 5 ^ a by omega] at hw2 ⊢
    rw [show z3_q5 = C (1 + X) from rfl, ← z3_ti_map, ← z3_ti_map, hw1, hw2]
    simp only [map_add, map_mul, map_pow]
    rw [show z3_x5 = X + 1 from rfl, pow_mul' (X + 1 : R5) 2 (5 ^ a), add_pow_char_pow,
      one_pow]
    have e : (X ^ 5 ^ a + 1) * (C X ^ (4 * 5 ^ a) + C X ^ (4 * 5 ^ a + 1) * C w1) +
        (X ^ 5 ^ a + 1) ^ 2 * (C X ^ (4 * 5 ^ a) + C X ^ (4 * 5 ^ a + 1) * C w2) -
        2 * C X ^ (4 * 5 ^ a) = X ^ 5 ^ a * C X ^ (4 * 5 ^ a) * (X ^ 5 ^ a + 3) +
        C X ^ (4 * 5 ^ a + 1) * ((X ^ 5 ^ a + 1) * C w1 + (X ^ 5 ^ a + 1) ^ 2 * C w2) := by ring
    rw [e]
    have h1 : X ^ 5 ^ a * C X ^ (4 * 5 ^ a) ∈ (wI 5 4 (24 * 5 ^ a) : Ideal R5) :=
      mul_mem' (pow_mem X_mem _) (pow_mem CX_mem _) (by omega)
    have h2 : C X ^ (4 * 5 ^ a + 1) ∈ (wI 5 4 (20 * 5 ^ a + 5) : Ideal R5) :=
      mem_anti (pow_mem CX_mem _) (by omega)
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (mem_anti h1 ?_))
      (Ideal.mul_mem_right _ _ (mem_anti h2 ?_))
    · rw [h5]; omega
    · rw [h5]; omega
  · obtain ⟨hj1', hj⟩ := mem_erase.1 hj
    obtain ⟨hj0', hj⟩ := mem_erase.1 hj
    have hj := mem_range.1 hj
    obtain ⟨w, hw⟩ := z3_ti5 a (i := j + 1) (by omega) (by omega)
    rw [ite_eq_right (by omega), zero_add] at hw
    rw [show z3_q5 = C (1 + X) from rfl, ← z3_ti_map, hw, map_mul, map_pow]
    refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ ?_)
    exact mem_anti (pow_mem CX_mem _) (by omega)

/-- `det N_{5^{a+1}}(1 + s; 1 + π) = −1 − s^{5^{a+1}} + O(wt ≥ 5^{a+2})`. -/
lemma z3_detN5 (a : ℕ) : (t3_N z3_q5 z3_x5 (5 ^ (a + 1))).det + 1 + X ^ 5 ^ (a + 1) ∈
    (wI 5 4 (5 * 5 ^ (a + 1)) : Ideal R5) := by
  obtain ⟨k, hk⟩ : Odd (5 ^ (a + 1)) := Odd.pow (by decide)
  have h2 : 5 ^ (a + 1) * (5 ^ (a + 1) - 1) / 2 = 5 ^ (a + 1) * k := by
    rw [hk, Nat.add_sub_cancel, show (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) by ring,
      Nat.mul_div_cancel_left _ two_pos]
  have hodd : Odd (5 ^ (a + 1)) := ⟨k, hk⟩
  rw [z3_det, h2, show -z3_x5 = -(X + 1) by rfl, hodd.neg_pow, add_pow_char_pow, one_pow]
  rw [show -(X ^ 5 ^ (a + 1) + 1) * z3_q5 ^ (5 ^ (a + 1) * k) + 1 + X ^ 5 ^ (a + 1) =
    -(X ^ 5 ^ (a + 1) + 1) * (z3_q5 ^ (5 ^ (a + 1) * k) - 1) by ring]
  exact dvd_mem (mem_anti (pow_mem CX_mem _) (by rw [mul_comm])) ((z3_qpow5 _ k).mul_left _)

lemma z3_shift5 (y : R5) (L : ℕ) :
    t3_N z3_q5 y L = (t3_N z3_q5 z3_x5 L).map (compRingHom (X + (y - z3_x5))) := by
  have h := z3_shift' (1 + X) 1 y L
  rwa [map_one] at h

/-- The inductive step of Lemma P335 (2). -/
lemma z3_step5 (a : ℕ) (ih : MI (wI 5 4 (2 * 5 ^ (a + 1) - 1) : Ideal R5)
    (t3_N z3_q5 z3_x5 (5 ^ (a + 1)) - ((3 : R5) • 1 + z3_m5 ((5 ^ a - 1) / 2) • z3_J5))) :
    MI (wI 5 4 (2 * 5 ^ (a + 2) - 1) : Ideal R5)
      (t3_N z3_q5 z3_x5 (5 ^ (a + 2)) - ((3 : R5) • 1 +
        z3_m5 ((5 ^ (a + 1) - 1) / 2) • z3_J5)) := by
  have ht : 1 ≤ 5 ^ a := Nat.one_le_pow _ _ (by norm_num)
  have hL : 5 ^ (a + 1) = 5 * 5 ^ a := by rw [pow_succ]; ring
  have h5L : 5 ^ (a + 2) = 5 * 5 ^ (a + 1) := by rw [pow_succ]; ring
  obtain ⟨n, hn⟩ : Odd (5 ^ a) := Odd.pow (by decide)
  have hn1 : (5 ^ a - 1) / 2 = n := by omega
  have hn2 : (5 ^ (a + 1) - 1) / 2 = 2 * 5 ^ a + n := by omega
  rw [hn1] at ih
  rw [hn2, h5L]
  set L := 5 ^ (a + 1) with hLdef
  set L' := 5 ^ a with hL'def
  set N := t3_N z3_q5 z3_x5 L with hN
  set E := N - (3 : R5) • 1 with hE
  have h20n : 20 * n + 8 = 2 * L - 2 := by omega
  have hmJ : MI (wI 5 4 (2 * L - 2) : Ideal R5) (z3_m5 n • z3_J5) :=
    MI_smul_of_mem (mem_anti (z3_m5_mem n) h20n.ge) _
  have hR : MI (wI 5 4 (2 * L - 1) : Ideal R5) (E - z3_m5 n • z3_J5) := by
    convert ih using 1; rw [hE]; abel
  have hEw : MI (wI 5 4 (2 * L - 2) : Ideal R5) E := by
    have := MI_add (z3_MW_anti hR (by omega : 2 * L - 2 ≤ 2 * L - 1)) hmJ
    rwa [sub_add_cancel] at this
  -- the five blocks
  obtain ⟨G, hG⟩ : ∃ G : ℕ → Matrix (Fin 2) (Fin 2) R5,
      ∀ k, G k = t3_N z3_q5 (z3_x5 * z3_q5 ^ (L * k)) L := ⟨_, fun _ ↦ rfl⟩
  have hb : ∀ k, t3_N z3_q5 z3_x5 (L * (k + 1)) = G k * t3_N z3_q5 z3_x5 (L * k) := fun k ↦ by
    rw [hG, mul_add, mul_one, t3_N_add]
  have hblk : t3_N z3_q5 z3_x5 (5 * L) = G 4 * G 3 * G 2 * G 1 * G 0 := by
    rw [show 5 * L = L * (4 + 1) by ring, hb 4, show L * 4 = L * (3 + 1) by ring, hb 3,
      show L * 3 = L * (2 + 1) by ring, hb 2, show L * 2 = L * (1 + 1) by ring, hb 1,
      show L * 1 = L * (0 + 1) by ring, hb 0, mul_zero, t3_N_zero, mul_one]
    simp only [mul_assoc]
  -- linearisation `G_k = N + k D + O(wt ≥ 10L − 1)`
  set D := (z3_x5 * C X ^ L) • E.map derivative with hD
  have hE' : MI (wI 5 4 (2 * L - 6) : Ideal R5) (E.map derivative) := by
    have := z3_MW_deriv hEw; rwa [show 2 * L - 2 - 4 = 2 * L - 6 by omega] at this
  have hDw : MI (wI 5 4 (7 * L - 6) : Ideal R5) D :=
    z3_MW_smul (U := 5 * L) (Ideal.mul_mem_left _ _ (mem_anti (pow_mem CX_mem L) (by omega)))
      hE' (by omega)
  have hGk : ∀ k : ℕ, MI (wI 5 4 (10 * L - 1) : Ideal R5)
      (G k - (N + (k : Matrix (Fin 2) (Fin 2) R5) * D)) := fun k ↦ by
    have hΔ := z3_Δ5 (a + 1) k
    have hΔ' := z3_Δ5' (a + 1) k
    rw [← hLdef] at hΔ hΔ'
    rw [hG, z3_shift5]
    set Δ := z3_x5 * z3_q5 ^ (L * k) - z3_x5
    have e : (t3_N z3_q5 z3_x5 L).map (compRingHom (X + Δ)) - (N + (k : Matrix _ _ R5) * D) =
        (E.map (compRingHom (X + Δ)) - E - Δ • E.map derivative) +
          (Δ - (k : R5) * z3_x5 * C X ^ L) • E.map derivative := by
      have hNE : N = E + (3 : R5) • 1 := by rw [hE, sub_add_cancel]
      have hσ3 : ((3 : R5) • (1 : Matrix (Fin 2) (Fin 2) R5)).map (compRingHom (X + Δ)) =
          (3 : R5) • 1 := by
        refine Matrix.ext fun i j ↦ ?_
        by_cases h : i = j <;> simp [h]
      rw [← hN, hNE, Matrix.map_add _ (map_add _), hσ3, hD, z3_natCast_mul_smul]
      module
    rw [e]
    refine MI_add (z3_MW_anti (z3_MW_comp2 hEw hΔ' (by omega)) (by omega))
      (z3_MW_smul hΔ hE' (by omega))
  have hprod := z3_prod5 (J := (wI 5 4 (10 * L - 1) : Ideal R5)) (G := G)
    (H := fun k ↦ N + (k : Matrix (Fin 2) (Fin 2) R5) * D) hGk
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, zero_mul, add_zero] at hprod
  have hlin := z3_lin5 (K := (wI 5 4 (10 * L - 1) : Ideal R5)) (N := N)
    ((wI_mul_le _ _).trans (wI_anti (by omega))) hDw
  have h3 : N = 3 + E := by rw [hE, z3_smul_one_ofNat]; abel
  have hS4 := z3_S4 (J := (wI 5 4 (10 * L - 1) : Ideal R5)) (D := D) z3_h5M (E := E)
    (fun i j hij hi hj ↦ by
      refine z3_MW_mul (z3_MW_mul (z3_MW_pow hEw i) hDw le_rfl) (z3_MW_pow hEw j) ?_
      have : 3 * (2 * L - 2) ≤ (i + j) * (2 * L - 2) := Nat.mul_le_mul_right _ hij
      rw [add_mul] at this
      omega)
  rw [← h3] at hS4
  -- Frobenius and Cayley–Hamilton
  have hN5 : N ^ 5 = 3 + E ^ 5 := by
    rw [h3, add_pow_char_of_commute (p := 5) (Commute.ofNat_left 3 E),
      show (3 : Matrix (Fin 2) (Fin 2) R5) ^ 5 = 3 + 48 * 5 by norm_num, z3_h5M, mul_zero, add_zero]
  set τ := E.trace with hτdef
  set δ := E.det with hδdef
  set P := (X ^ 5 + C X ^ 4 : R5) ^ L' with hPdef
  have hP : P = X ^ L + C X ^ (4 * L') := by
    rw [hPdef, add_pow_char_pow, ← pow_mul, ← pow_mul, hL, mul_comm 5, mul_comm 4]
  have hPw : P ∈ (wI 5 4 (4 * L) : Ideal R5) := mem_anti (pow_mem z3_P5_mem L') (by omega)
  have hτ1 : τ - 2 * C X ^ (4 * L') ∈ (wI 5 4 (4 * L + 1) : Ideal R5) := by
    have e : τ - 2 * C X ^ (4 * L') = (N.trace - 1 - 2 * C X ^ (4 * L')) - 5 := by
      rw [hτdef, hE, show N - (3 : R5) • 1 = N + (-3 : R5) • 1 by rw [neg_smul]; abel,
        z3_trace_add_smul_one]
      ring
    rw [e, z3_h5, sub_zero]
    exact z3_tau5 a
  have hδ1 : δ + P ∈ (wI 5 4 (4 * L + 1) : Ideal R5) := by
    have e : δ + P = (N.det + 1 + X ^ L) - 3 * (N.trace - 1 - 2 * C X ^ (4 * L')) +
        5 * (1 - C X ^ (4 * L')) := by
      rw [hδdef, hE, show N - (3 : R5) • 1 = N + (-3 : R5) • 1 by rw [neg_smul]; abel,
        z3_det_add_smul_one, hP]
      ring
    rw [e, z3_h5, zero_mul, add_zero]
    exact Ideal.sub_mem _ (mem_anti (z3_detN5 a) (by omega)) (Ideal.mul_mem_left _ _ (z3_tau5 a))
  have hτ : τ ∈ (wI 5 4 (4 * L) : Ideal R5) := by
    have := Ideal.add_mem _ (mem_anti hτ1 (Nat.le_succ _))
      (Ideal.mul_mem_left _ (2 : R5) (mem_anti (pow_mem (CX_mem (a := 5) (b := 4)) (4 * L'))
        (by omega) : (C X ^ (4 * L') : R5) ∈ wI 5 4 (4 * L)))
    rwa [sub_add_cancel] at this
  have hδ : δ ∈ (wI 5 4 (4 * L) : Ideal R5) := by
    have := Ideal.sub_mem _ (mem_anti hδ1 (Nat.le_succ _)) hPw
    rwa [add_sub_cancel_right] at this
  have hsq : (τ ^ 2 + δ) ^ 2 - P ^ 2 ∈ (wI 5 4 (8 * L + 1) : Ideal R5) := by
    have h1 : τ ^ 2 + δ + P ∈ (wI 5 4 (4 * L + 1) : Ideal R5) :=
      by rw [add_assoc]; exact Ideal.add_mem _ (mem_anti (pow_mem hτ 2) (by omega)) hδ1
    have h2 : τ ^ 2 + δ - P ∈ (wI 5 4 (4 * L) : Ideal R5) := by
      rw [show τ ^ 2 + δ - P = (τ ^ 2 + δ + P) - 2 * P by ring]
      exact Ideal.sub_mem _ (mem_anti h1 (Nat.le_succ _)) (Ideal.mul_mem_left _ _ hPw)
    rw [show (τ ^ 2 + δ) ^ 2 - P ^ 2 = (τ ^ 2 + δ + P) * (τ ^ 2 + δ - P) by ring]
    exact mul_mem' h1 h2 (by omega)
  have hm' : z3_m5 (2 * L' + n) = P ^ 2 * z3_m5 n := by
    simp only [z3_m5, hPdef]; ring
  have key : t3_N z3_q5 z3_x5 (5 * L) - ((3 : R5) • 1 + z3_m5 (2 * L' + n) • z3_J5) =
      (G 4 * G 3 * G 2 * G 1 * G 0 - (N + 4 * D) * (N + 3 * D) * (N + 2 * D) * (N + 1 * D) * N) +
      ((N + 4 * D) * (N + 3 * D) * (N + 2 * D) * (N + 1 * D) * N - (N ^ 5 +
        (N ^ 3 * D * N + 2 * (N ^ 2 * D * N ^ 2) + 3 * (N * D * N ^ 3) + 4 * (D * N ^ 4)))) +
      (N ^ 3 * D * N + 2 * (N ^ 2 * D * N ^ 2) + 3 * (N * D * N ^ 3) + 4 * (D * N ^ 4)) +
      (((τ ^ 2 + δ) ^ 2 - P ^ 2) • E + P ^ 2 • (E - z3_m5 n • z3_J5) - (5 * τ ^ 2 * δ) • E -
        ((τ ^ 3 - 2 * τ * δ) * δ) • 1) := by
    rw [hblk, hN5, z3_pow5 E, hm', ← hτdef, ← hδdef, z3_smul_one_ofNat]
    have e5 : τ ^ 4 - 3 * τ ^ 2 * δ + δ ^ 2 = (τ ^ 2 + δ) ^ 2 - 5 * τ ^ 2 * δ := by ring
    rw [e5]
    module
  rw [key, z3_h5, zero_mul, zero_mul, zero_smul, sub_zero]
  rw [show 2 * (5 * L) - 1 = 10 * L - 1 by omega]
  refine MI_add (MI_add (MI_add hprod hlin) hS4) (MI_sub (MI_add ?_ ?_) ?_)
  · exact z3_MW_smul hsq hEw (by omega)
  · exact z3_MW_smul (pow_mem hPw 2) hR (by omega)
  · have h1 : τ ^ 3 - 2 * τ * δ ∈ (wI 5 4 (8 * L) : Ideal R5) := by
      refine Ideal.sub_mem _ (mem_anti (pow_mem hτ 3) (by omega)) ?_
      rw [mul_assoc]
      exact Ideal.mul_mem_left _ _ (mul_mem' hτ hδ (by omega))
    have h2 : (τ ^ 3 - 2 * τ * δ) * δ ∈ (wI 5 4 (10 * L - 1) : Ideal R5) :=
      mul_mem' h1 hδ (by omega)
    exact MI_smul_of_mem h2 _

/-- **Lemma P335 (2)**, the weighted expansion of `N_{5^a}`: for `a ≥ 1`, in `𝔽₅[π][s]`,
`N_{5^a}(1 + s; 1 + π) = 3I + s²(s⁵ + π⁴)^{(5^{a−1}−1)/2} J₅ + O(wt > 2·5^a − 2)`. -/
theorem z3_P335_N5 {a : ℕ} (ha : 1 ≤ a) : MI (wI 5 4 (2 * 5 ^ a - 1) : Ideal R5)
    (t3_N (C (1 + X) : R5) (X + 1) (5 ^ a) -
      ((3 : R5) • 1 + z3_m5 ((5 ^ (a - 1) - 1) / 2) • z3_J5)) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  induction b with
  | zero => simpa using z3_base5
  | succ b ih =>
    have := z3_step5 b (by simpa using ih (by omega))
    simpa using this

/-- **Lemma P335 (2)**, the weighted expansion of `Q_{5^a}`: for `a ≥ 1`, in `𝔽₅[π][t]`,
`Q_{5^a}(1 + t; 1 + π) = t²(t⁵ + π⁴)^{(5^{a−1}−1)/2} + O(wt > 2·5^a − 2)`. -/
theorem z3_P335_Q5 {a : ℕ} (ha : 1 ≤ a) :
    (zf_Q (5 ^ a) (C (1 + X) : R5)).eval (X + 1) - z3_m5 ((5 ^ (a - 1) - 1) / 2) ∈
      (wI 5 4 (2 * 5 ^ a - 1) : Ideal R5) := by
  have hodd : Odd (5 ^ a) := Odd.pow (by decide)
  have hw : 20 * ((5 ^ (a - 1) - 1) / 2) + 8 + 1 = 2 * 5 ^ a - 1 := by
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    obtain ⟨n, hn⟩ : Odd (5 ^ b) := Odd.pow (by decide)
    rw [Nat.add_sub_cancel, hn, pow_succ]; omega
  have hX : (X + 1 : R5) = X + C 1 := by rw [map_one]
  have h := z3_Q_of_T (a := 5) (b := 4) (W := 20 * ((5 ^ (a - 1) - 1) / 2) + 8) hodd
    (by norm_num) (1 + X : (ZMod 5)[X]) 1 (by ring) (z3_m5_mem _) ?_ ?_
  · rwa [← hX, hw] at h
  · have hd := sub_dvd_pow_sub_pow (1 + X : (ZMod 5)[X]) 1 ((5 ^ a - 1) / 2)
    rw [one_pow, add_sub_cancel_left] at hd
    exact dvd_mem CX_mem (map_dvd C hd)
  · have h1 := z3_P335_N5 ha 0 1
    rw [hw, ← hX]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, z3_J5] at h1
    convert h1 using 1
    simp

end P5

/-! ## The weighted expansions of Lemma P335 -/

/-- **Lemma P335 (1)**, the weighted expansions for `p = 3`. In `𝔽₃[π][s]` with `wt s = 2`,
`wt π = 3`, `J₃ = (−1 −1; 1 1)` and every `a ≥ 1`:
`N_{3^a}(−1 + s; 1 + π) = −I + s(s³ + π²)^{(3^{a−1}−1)/2} J₃ + O(wt > 3^a − 1)` and
`Q_{3^a}(−1 + t; 1 + π) = t(t³ + π²)^{(3^{a−1}−1)/2} + O(wt > 3^a − 1)`.

Scope: `𝔽₃[π][s]` is `(ZMod 3)[X][X]` with `π = C X` and `s = t = X`; `O(wt > W)` is membership
in the ideal `wI 3 2 (W + 1)` spanned by the monomials `π^j s^i` with `3j + 2i > W`, entrywise
for matrices (`MI`). `N_m` is `t3_N` (`∏_{k=m−1}^{0} (1, x q^k; 1, 0)`) and `Q_m` is `zf_Q`, with
`q = 1 + π` as a polynomial. The valuation clause `v_π(Q_{3^a}(−1; ζ)) = 3^{a−1} + 1` is not
included.

[formalises: v246 Lemma P335 (1, weighted expansions)] -/
theorem lemmaP335_1 {a : ℕ} (ha : 1 ≤ a) :
    MI (wI 3 2 (3 ^ a)) (t3_N (C (1 + X) : (ZMod 3)[X][X]) (X - 1) (3 ^ a) -
      (-1 + (X * (X ^ 3 + C X ^ 2) ^ ((3 ^ (a - 1) - 1) / 2) : (ZMod 3)[X][X]) •
        (!![-1, -1; 1, 1] : Matrix (Fin 2) (Fin 2) (ZMod 3)[X][X]))) ∧
    (zf_Q (3 ^ a) (C (1 + X) : (ZMod 3)[X][X])).eval (X - 1) -
      X * (X ^ 3 + C X ^ 2) ^ ((3 ^ (a - 1) - 1) / 2) ∈ wI 3 2 (3 ^ a) :=
  ⟨z3_P335_N3 ha, z3_P335_Q3 ha⟩

/-- **Lemma P335 (2)** (case `p = 5`). In `𝔽₅[π][s]` with `wt s = 4`, `wt π = 5`,
`J₅ = (3 1; 1 2)` and every `a ≥ 1`:
`N_{5^a}(1 + s; 1 + π) = 3I + s²(s⁵ + π⁴)^{(5^{a−1}−1)/2} J₅ + O(wt > 2·5^a − 2)` and
`Q_{5^a}(1 + t; 1 + π) = t²(t⁵ + π⁴)^{(5^{a−1}−1)/2} + O(wt > 2·5^a − 2)`.

Scope: `𝔽₅[π][s]` is `(ZMod 5)[X][X]` with `π = C X` and `s = t = X`; `O(wt > W)` is membership
in the ideal `wI 5 4 (W + 1)` spanned by the monomials `π^j s^i` with `5j + 4i > W`, entrywise
for matrices (`MI`). `N_m` is `t3_N` and `Q_m` is `zf_Q`, with `q = 1 + π` as a polynomial.

[formalises: v246 Lemma P335 (2)] -/
theorem lemmaP335_2 {a : ℕ} (ha : 1 ≤ a) :
    MI (wI 5 4 (2 * 5 ^ a - 1)) (t3_N (C (1 + X) : (ZMod 5)[X][X]) (X + 1) (5 ^ a) -
      ((3 : (ZMod 5)[X][X]) • 1 + (X ^ 2 * (X ^ 5 + C X ^ 4) ^ ((5 ^ (a - 1) - 1) / 2) :
        (ZMod 5)[X][X]) •
        (!![3, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod 5)[X][X]))) ∧
    (zf_Q (5 ^ a) (C (1 + X) : (ZMod 5)[X][X])).eval (X + 1) -
      X ^ 2 * (X ^ 5 + C X ^ 4) ^ ((5 ^ (a - 1) - 1) / 2) ∈ wI 5 4 (2 * 5 ^ a - 1) :=
  ⟨z3_P335_N5 ha, z3_P335_Q5 ha⟩

end MockTheta.Z3

end
