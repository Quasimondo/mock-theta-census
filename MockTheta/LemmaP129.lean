module

public import MockTheta.ThetaE
import Mathlib.Tactic

/-!
# Lemma P129 (v149): the triangular transform

Power series in `w` over `K[[s]]` (`Q = s²`): `T f(w) = f(Qw)`, `D = (1 − T)/w`, `e(w) =
1/(Qw; Q)∞ = Σ Q^κw^κ/(Q)_κ`, `U = Σ v_κw^κ/(Q)_κ = e·V`, `V = Σ B_iwⁱ/(Q)_i`.
-/

@[expose] public section

open PowerSeries Finset
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.ZS

variable {K : Type*} [Field K]

/-- The variable `w`. -/
noncomputable abbrev wX : K⟦X⟧⟦X⟧ := PowerSeries.X

/-- `T f(w) = f(Qw)`. -/
noncomputable def Tw (f : K⟦X⟧⟦X⟧) : K⟦X⟧⟦X⟧ := rescale ((X : K⟦X⟧) ^ 2) f

/-- `D f(w) = (f(w) − f(Qw))/w`. -/
noncomputable def Dw (f : K⟦X⟧⟦X⟧) : K⟦X⟧⟦X⟧ :=
  mk fun n ↦ coeff (n + 1) f * (1 - X ^ (2 * (n + 1)))

lemma coeff_Tw (f : K⟦X⟧⟦X⟧) (n : ℕ) : coeff n (Tw f) = X ^ (2 * n) * coeff n f := by
  rw [Tw, coeff_rescale, ← pow_mul]

lemma Tw_mul (f g : K⟦X⟧⟦X⟧) : Tw (f * g) = Tw f * Tw g := map_mul _ _ _

lemma wX_mul_Dw (f : K⟦X⟧⟦X⟧) : wX * Dw f = f - Tw f := by
  refine PowerSeries.ext fun n ↦ ?_
  rcases n with _ | n
  · rw [coeff_zero_X_mul, map_sub, coeff_Tw]; ring
  · rw [coeff_succ_X_mul, Dw, coeff_mk, map_sub, coeff_Tw]; ring

lemma wX_ne_zero : (wX : K⟦X⟧⟦X⟧) ≠ 0 := PowerSeries.X_ne_zero

lemma Dw_mul (f g : K⟦X⟧⟦X⟧) : Dw (f * g) = Dw f * g + Tw f * Dw g := by
  apply mul_left_cancel₀ (wX_ne_zero (K := K))
  have a := wX_mul_Dw f
  have b := wX_mul_Dw g
  rw [wX_mul_Dw, Tw_mul]
  linear_combination (-g) * a - Tw f * b

/-- `mkP b = Σ_n b_n wⁿ/(Q)_n`. -/
noncomputable def mkP (b : ℕ → K⟦X⟧) : K⟦X⟧⟦X⟧ := mk fun n ↦ b n * Pinv n

lemma coeff_mkP (b : ℕ → K⟦X⟧) (n : ℕ) : coeff n (mkP b) = b n * Pinv n := coeff_mk _ _

lemma Pinv_ne_zero (n : ℕ) : (Pinv n : K⟦X⟧) ≠ 0 := fun h ↦ by
  have := poch_mul_Pinv (K := K) n; rw [h, mul_zero] at this; exact zero_ne_one this

lemma mkP_eq_zero {b : ℕ → K⟦X⟧} : mkP b = 0 ↔ ∀ n, b n = 0 := by
  constructor
  · intro h n
    have := congrArg (coeff n) h
    rw [coeff_mkP, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_right (Pinv_ne_zero n)
  · intro h; ext n; simp [coeff_mkP, h]

lemma mkP_add (a b : ℕ → K⟦X⟧) : mkP a + mkP b = mkP (fun n ↦ a n + b n) := by
  refine PowerSeries.ext fun n ↦ ?_; simp [coeff_mkP]; ring

lemma mkP_sub (a b : ℕ → K⟦X⟧) : mkP a - mkP b = mkP (fun n ↦ a n - b n) := by
  refine PowerSeries.ext fun n ↦ ?_; simp [coeff_mkP]; ring

lemma C_mul_mkP (c : K⟦X⟧) (b : ℕ → K⟦X⟧) : C c * mkP b = mkP (fun n ↦ c * b n) := by
  refine PowerSeries.ext fun n ↦ ?_; simp [coeff_mkP]; ring

lemma Dw_mkP (b : ℕ → K⟦X⟧) : Dw (mkP b) = mkP (fun n ↦ b (n + 1)) := by
  refine PowerSeries.ext fun n ↦ ?_; rw [Dw, coeff_mk, coeff_mkP, coeff_mkP, mul_assoc, Pinv_succ]

lemma Tw_mkP (b : ℕ → K⟦X⟧) : Tw (mkP b) = mkP (fun n ↦ X ^ (2 * n) * b n) := by
  refine PowerSeries.ext fun n ↦ ?_; rw [coeff_Tw, coeff_mkP, coeff_mkP]; ring

lemma wX_mul_mkP (b : ℕ → K⟦X⟧) : wX * mkP b =
    mkP (fun n ↦ if n = 0 then 0 else b (n - 1) * (1 - X ^ (2 * n))) := by
  refine PowerSeries.ext fun n ↦ ?_
  rcases n with _ | n
  · simp [coeff_mkP]
  · rw [coeff_succ_X_mul, coeff_mkP, coeff_mkP]
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [mul_assoc, mul_comm (1 - _), Pinv_succ]

lemma one_eq_mkP : (1 : K⟦X⟧⟦X⟧) = mkP (fun n ↦ if n = 0 then 1 else 0) := by
  refine PowerSeries.ext fun n ↦ ?_; rcases n with _ | n <;> simp [coeff_mkP, Pinv]

/-- The coefficients of a product: `(Q)_n·[wⁿ](mkP a·mkP b) = Σ_i [n; i]a_ib_{n−i}`. -/
lemma mkP_mul (a b : ℕ → K⟦X⟧) : mkP a * mkP b = mkP (fun n ↦
    ∑ i ∈ range (n + 1), qChoose (X ^ 2 : K⟦X⟧) n i * a i * b (n - i)) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_mul, coeff_mkP, sum_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i (mkP a) * coeff j (mkP b))]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ n := by simp at hi; omega
  rw [coeff_mkP, coeff_mkP]
  have := Pinv_mul_Pinv (K := K) n i hi'
  linear_combination (a i * b (n - i)) * this

/-! ## `e(w) = 1/(Qw; Q)∞` and its inverse -/

/-- `e(w) = Σ_n Qⁿwⁿ/(Q)_n = 1/(Qw; Q)∞`. -/
noncomputable def ee : K⟦X⟧⟦X⟧ := mkP fun n ↦ X ^ (2 * n)

/-- `(Qw; Q)∞ = Σ_n (−1)ⁿQ^{n(n+1)/2}wⁿ/(Q)_n`. -/
noncomputable def einv : K⟦X⟧⟦X⟧ := mkP fun n ↦ (-1) ^ n * X ^ (2 * (n + 1).choose 2)

lemma einv_mul_ee : (einv * ee : K⟦X⟧⟦X⟧) = 1 := by
  rw [einv, ee, mkP_mul, one_eq_mkP]
  congr 1
  funext n
  have h : ∑ i ∈ range (n + 1), qChoose (X ^ 2 : K⟦X⟧) n i * ((-1) ^ i *
      X ^ (2 * (i + 1).choose 2)) * X ^ (2 * (n - i)) = X ^ (2 * n) * (1; X ^ 2)_n := by
    rw [qPochhammer_eq_sum_qChoose, mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi' : i ≤ n := by simp at hi; omega
    have e : 2 * (i + 1).choose 2 + 2 * (n - i) = 2 * n + 2 * i.choose 2 := by
      have h2 : (i + 1).choose 2 = i + i.choose 2 := by simpa using Nat.choose_succ_succ' i 1
      omega
    rw [← pow_mul, show (-(1 : K⟦X⟧)) ^ i = (-1) ^ i from rfl]
    calc _ = qChoose (X ^ 2 : K⟦X⟧) n i * (-1) ^ i * X ^ (2 * (i + 1).choose 2 + 2 * (n - i)) := by
          rw [pow_add]; ring
      _ = _ := by rw [e, pow_add]; ring
  rw [h]
  rcases n with _ | n
  · simp
  · rw [qPochhammer_succ]; simp

lemma ee_mul_einv : (ee * einv : K⟦X⟧⟦X⟧) = 1 := by rw [mul_comm, einv_mul_ee]

lemma Tw_ee : Tw (ee : K⟦X⟧⟦X⟧) = (1 - C (X ^ 2) * wX) * ee := by
  rw [sub_mul, one_mul, mul_assoc, ee, wX_mul_mkP, C_mul_mkP, mkP_sub, Tw_mkP]
  congr 1
  funext n
  rcases n with _ | n
  · simp
  · simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]; ring

lemma Dw_ee : Dw (ee : K⟦X⟧⟦X⟧) = C (X ^ 2) * ee := by
  rw [ee, Dw_mkP, C_mul_mkP]
  congr 1
  funext n
  ring

/-- `D(e·f) = e·(D + QT)f`. -/
lemma Dw_ee_mul (f : K⟦X⟧⟦X⟧) : Dw (ee * f) = ee * (Dw f + C (X ^ 2) * Tw f) := by
  rw [Dw_mul, Dw_ee, Tw_ee]
  have := wX_mul_Dw f
  linear_combination (-(C (X ^ 2) * ee)) * this

/-! ## The two relations -/

/-- `M = D + QT`. -/
noncomputable def Mop (f : K⟦X⟧⟦X⟧) : K⟦X⟧⟦X⟧ := Dw f + C (X ^ 2) * Tw f

lemma Mop_mkP (b : ℕ → K⟦X⟧) :
    Mop (mkP b) = mkP (fun n ↦ b (n + 1) + X ^ (2 * (n + 1)) * b n) := by
  rw [Mop, Dw_mkP, Tw_mkP, C_mul_mkP, mkP_add]
  congr 1
  funext n
  ring

/-- `L U = D²U − Q·DU − Q²·TU + c·Q²·e`, the relation for `v` as an operator. -/
noncomputable def Lop (c : K⟦X⟧) (U : K⟦X⟧⟦X⟧) : K⟦X⟧⟦X⟧ :=
  Dw (Dw U) - C (X ^ 2) * Dw U - C (X ^ 4) * Tw U + C (c * X ^ 4) * ee

/-- `𝔇V + c·Q²` with `𝔇 = M² − Q·M − Q²(1 − Qw)T`. -/
noncomputable def Wop (c : K⟦X⟧) (V : K⟦X⟧⟦X⟧) : K⟦X⟧⟦X⟧ :=
  Mop (Mop V) - C (X ^ 2) * Mop V - C (X ^ 4) * (Tw V - C (X ^ 2) * (wX * Tw V)) + C (c * X ^ 4)

lemma Lop_ee_mul (c : K⟦X⟧) (V : K⟦X⟧⟦X⟧) : Lop c (ee * V) = ee * Wop c V := by
  rw [Lop, Wop, Dw_ee_mul, Dw_ee_mul, Tw_mul, Tw_ee]
  simp only [Mop]
  ring

lemma Lop_mkP (c : K⟦X⟧) (v : ℕ → K⟦X⟧) : Lop c (mkP v) = mkP (fun κ ↦
    v (κ + 2) - X ^ 2 * v (κ + 1) - X ^ (2 * (κ + 2)) * v κ + c * X ^ (2 * (κ + 2))) := by
  rw [Lop, Dw_mkP, Dw_mkP, Tw_mkP, C_mul_mkP, C_mul_mkP, ee, C_mul_mkP, mkP_sub, mkP_sub,
    mkP_add]
  congr 1
  funext n
  ring

/-- The coefficients of `𝔇V + c·Q²`, times `(Q)_n`. -/
noncomputable def ωF (c : K⟦X⟧) (B : ℕ → K⟦X⟧) (n : ℕ) : K⟦X⟧ :=
  (B (n + 2) + X ^ (2 * (n + 2)) * B (n + 1)) +
    X ^ (2 * (n + 1)) * (B (n + 1) + X ^ (2 * (n + 1)) * B n) -
    X ^ 2 * (B (n + 1) + X ^ (2 * (n + 1)) * B n) - X ^ 4 * (X ^ (2 * n) * B n) +
    (if n = 0 then c * X ^ 4 else X ^ 6 * X ^ (2 * (n - 1)) * B (n - 1) * (1 - X ^ (2 * n)))

lemma Wop_mkP (c : K⟦X⟧) (B : ℕ → K⟦X⟧) : Wop c (mkP B) = mkP (ωF c B) := by
  rw [Wop, Mop_mkP, Mop_mkP, Tw_mkP, wX_mul_mkP]
  refine PowerSeries.ext fun n ↦ ?_
  have hc : (C (c * X ^ 4) : K⟦X⟧⟦X⟧) = C (c * X ^ 4) * 1 := (mul_one _).symm
  rw [hc, one_eq_mkP]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mkP, ωF]
  rcases n with _ | n
  · simp
    ring
  · simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, show n + 1 + 1 = n + 2 by ring]
    ring

/-! ## Lemma P129 -/

lemma mkP_inj {a b : ℕ → K⟦X⟧} : mkP a = mkP b ↔ ∀ n, a n = b n := by
  rw [← sub_eq_zero, mkP_sub, mkP_eq_zero]
  exact forall_congr' fun n ↦ sub_eq_zero

/-- `B_i = Σ_{κ≤i} [i; κ](−1)^{i−κ}Q^{(i−κ)(i−κ+1)/2}v_κ` (Lemma P129), written with
`j = i − κ`. -/
noncomputable def Bt (v : ℕ → K⟦X⟧) (i : ℕ) : K⟦X⟧ :=
  ∑ j ∈ range (i + 1), qChoose (X ^ 2 : K⟦X⟧) i j * ((-1) ^ j * X ^ (2 * (j + 1).choose 2)) *
    v (i - j)

lemma mkP_Bt (v : ℕ → K⟦X⟧) : mkP (Bt v) = einv * mkP v := by
  rw [einv, mkP_mul]; rfl

lemma cc_expand (B v : ℕ → K⟦X⟧) :
    (∀ κ, v κ = ∑ i ∈ range (κ + 1), cc κ i * B i) ↔ mkP v = mkP B * ee := by
  rw [ee, mkP_mul, mkP_inj]
  refine forall_congr' fun n ↦ ?_
  rw [sum_congr rfl fun i _ ↦ show cc n i * B i =
    qChoose (X ^ 2 : K⟦X⟧) n i * B i * X ^ (2 * (n - i)) by rw [cc]; ring]

lemma ωF_zero (c : K⟦X⟧) (B : ℕ → K⟦X⟧) :
    ωF c B 0 = B 2 + X ^ 4 * B 1 - X ^ 4 * B 0 + c * X ^ 4 * (X ^ 2; X ^ 2)_0 := by
  simp [ωF]

lemma ωF_succ (c : K⟦X⟧) (B : ℕ → K⟦X⟧) (m : ℕ) : ωF c B (m + 1) =
    (B (m + 3) + X ^ (2 * (m + 3)) * B (m + 2) - X ^ (2 * (m + 3)) * B (m + 1) +
      c * X ^ (2 * (m + 3)) * (X ^ 2; X ^ 2)_(m + 1)) +
    (X ^ (2 * (m + 2)) - X ^ 2) * (B (m + 2) + X ^ (2 * (m + 2)) * B (m + 1) -
      X ^ (2 * (m + 2)) * B m + c * X ^ (2 * (m + 2)) * (X ^ 2; X ^ 2)_m) := by
  have hP : ((X : K⟦X⟧) ^ 2; X ^ 2)_(m + 1) = (X ^ 2; X ^ 2)_m * (1 - X ^ (2 * (m + 1))) := by
    rw [qPochhammer_succ', ← pow_succ', ← pow_mul]
  simp only [ωF, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel,
    show m + 1 + 2 = m + 3 by ring, show m + 1 + 1 = m + 2 by ring]
  linear_combination (-(c * X ^ (2 * (m + 3)))) * hP

/-- **Lemma P129** (v149). Let `v₀, v₁, …` and `c` be power series in `Q` and
`B_i = Σ_{κ≤i} [i; κ](−1)^{i−κ}Q^{(i−κ)(i−κ+1)/2}v_κ`. Then `v_κ = Σ_i [κ; i]Q^{κ−i}B_i`, and
`v_{κ+2} = Q^{κ+2}(v_κ − c) + Q·v_{κ+1}` for every `κ ≥ 0` if and only if
`B_{i+2} + Q^{i+2}B_{i+1} − Q^{i+2}B_i = −c·Q^{i+2}(Q)_i` for every `i ≥ 0`.

Scope: in `K[[s]]` (`K` any field), `Q = s²`, `v` and `c` any power series in `s` (in
particular in `Q`); `B_i` is `Bt v i`, with the summation index `j = i − κ`. The proof is the
addendum's: the operators `D`, `T` on power series in `w` over `K[[s]]`, `U = e·V` with
`e = 1/(Qw; Q)∞`, and `(D² − QD − Q²T)U + cQ²e = e·(𝔇V + cQ²)`.

[formalises: v149 Lemma P129] -/
theorem lemmaP129 (v : ℕ → K⟦X⟧) (c : K⟦X⟧) :
    (∀ κ, v κ = ∑ i ∈ range (κ + 1), cc κ i * Bt v i) ∧
    ((∀ κ, v (κ + 2) = X ^ (2 * (κ + 2)) * (v κ - c) + X ^ 2 * v (κ + 1)) ↔
      ∀ i, Bt v (i + 2) + X ^ (2 * (i + 2)) * Bt v (i + 1) - X ^ (2 * (i + 2)) * Bt v i =
        -c * X ^ (2 * (i + 2)) * (X ^ 2; X ^ 2)_i) := by
  have hU : mkP v = mkP (Bt v) * ee := by
    rw [mkP_Bt]
    calc mkP v = (einv * ee) * mkP v := by rw [einv_mul_ee, one_mul]
      _ = _ := by ring
  refine ⟨(cc_expand _ _).mpr hU, ?_⟩
  have hL : Lop c (mkP v) = ee * mkP (ωF c (Bt v)) := by
    rw [hU, mul_comm, Lop_ee_mul, Wop_mkP]
  -- the relation for `v` is `L U = 0`
  have h1 : (∀ κ, v (κ + 2) = X ^ (2 * (κ + 2)) * (v κ - c) + X ^ 2 * v (κ + 1)) ↔
      Lop c (mkP v) = 0 := by
    rw [Lop_mkP, mkP_eq_zero]
    exact forall_congr' fun κ ↦ ⟨fun h ↦ by linear_combination h,
      fun h ↦ by linear_combination h⟩
  -- `L U = 0` iff `𝔇V + cQ² = 0`
  have h2 : Lop c (mkP v) = 0 ↔ ∀ n, ωF c (Bt v) n = 0 := by
    rw [hL, ← mkP_eq_zero]
    constructor
    · intro h
      calc mkP (ωF c (Bt v)) = einv * (ee * mkP (ωF c (Bt v))) := by
            rw [← mul_assoc, einv_mul_ee, one_mul]
        _ = 0 := by rw [h, mul_zero]
    · intro h; rw [h, mul_zero]
  rw [h1, h2]
  -- `𝔇V + cQ² = 0` iff `Δ_i = 0` for every `i`
  set Δ : ℕ → K⟦X⟧ := fun i ↦ Bt v (i + 2) + X ^ (2 * (i + 2)) * Bt v (i + 1) -
    X ^ (2 * (i + 2)) * Bt v i + c * X ^ (2 * (i + 2)) * (X ^ 2; X ^ 2)_i with hΔ
  have e0 : ωF c (Bt v) 0 = Δ 0 := by rw [ωF_zero]
  have e1 : ∀ m, ωF c (Bt v) (m + 1) = Δ (m + 1) + (X ^ (2 * (m + 2)) - X ^ 2) * Δ m := by
    intro m; rw [ωF_succ]
  have hiff : (∀ n, ωF c (Bt v) n = 0) ↔ ∀ i, Δ i = 0 := by
    constructor
    · intro h i
      induction i with
      | zero => rw [← e0]; exact h 0
      | succ m ih => have := h (m + 1); rw [e1, ih, mul_zero, add_zero] at this; exact this
    · intro h n
      rcases n with _ | m
      · rw [e0, h]
      · rw [e1, h, h, mul_zero, add_zero]
  rw [hiff]
  exact forall_congr' fun i ↦ ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- The `B_i` with `v_κ = Σ_i [κ; i]Q^{κ−i}B_i` are the `B_i` of Lemma P129. -/
lemma Bt_eq_of (v B : ℕ → K⟦X⟧) (hv : ∀ κ, v κ = ∑ i ∈ range (κ + 1), cc κ i * B i) :
    Bt v = B := by
  have h1 := (cc_expand B v).mp hv
  have h2 : mkP B = mkP (Bt v) := by
    rw [mkP_Bt, h1]
    calc mkP B = (ee * einv) * mkP B := by rw [ee_mul_einv, one_mul]
      _ = _ := by ring
  exact funext fun n ↦ ((mkP_inj.mp h2) n).symm

/-- The direction of Lemma P129 used for Theorem 144: if `v_κ = Σ_i [κ; i]Q^{κ−i}B_i` and
`B_{i+2} + Q^{i+2}B_{i+1} − Q^{i+2}B_i = −c·Q^{i+2}(Q)_i`, then
`v_{κ+2} = Q^{κ+2}(v_κ − c) + Q·v_{κ+1}`. -/
lemma lemmaP129_of (v B : ℕ → K⟦X⟧) (c : K⟦X⟧)
    (hv : ∀ κ, v κ = ∑ i ∈ range (κ + 1), cc κ i * B i)
    (hB : ∀ i, B (i + 2) + X ^ (2 * (i + 2)) * B (i + 1) - X ^ (2 * (i + 2)) * B i =
      -c * X ^ (2 * (i + 2)) * (X ^ 2; X ^ 2)_i) (κ : ℕ) :
    v (κ + 2) = X ^ (2 * (κ + 2)) * (v κ - c) + X ^ 2 * v (κ + 1) :=
  (lemmaP129 v c).2.mpr (by rw [Bt_eq_of v B hv]; exact hB) κ

/-! ## Lemma P128 (ii) and the recurrence (γ) of Theorem 144 -/

/-- **Lemma P128 (ii)** (v149): with `G_i = Σ_{κ≤i} [i; κ](−1)^{i−κ}Q^{(i−κ)(i−κ+1)/2}ỹ_κ`,
`G_i = Σ_{l≥0} x_{i+l}/(Q)_l`.

Scope: in `K[[s]]` (`K` any field), `Q = s²`; `ỹ_κ = s^κ·CT[Θ·E·H_κ·L(sz)]` (`yt`), `x_m`
(`xm`) and the constant terms in `K[z, z⁻¹][[s]]`; `G_i` is `Bt yt i`, the sum over `l` in the
coefficientwise topology. In place of the q-Mehler formula (Lemma P128 (i), not formalised in
its two-variable form) the proof uses its coefficient of `w^κ`, `E(z)·s^κH_κ(z) =
Σ_i [κ; i]Q^{κ−i}A_i` with `A_i = Σ_l s^{i+l}H_{i+l}/(Q)_l` (`E_mul_H`), proved by induction
from the q-Hermite recurrence and the Rogers–Szegő series of `E`.

[formalises: v149 Lemma P128 (ii)] -/
theorem lemmaP128_ii (i : ℕ) :
    HasSum (fun l ↦ Pinv l * xm (i + l)) (Bt (yt (K := K)) i) := by
  rw [Bt_eq_of yt Gp yt_eq]
  exact hasSum_Gp i

/-- **Theorem 144 (γ)** (v149): `ỹ_{κ+2} = Q^{κ+2}(ỹ_κ + 2) + Q·ỹ_{κ+1}` for every `κ ≥ 0`.

Scope: in `K[[s]]` (`K` any field), `Q = s²`, `ỹ_κ = s^κ·CT[Θ·E·H_κ·L(sz)]` (`yt`). From
Lemma P127 (ii), (iii), Lemma P128 (ii) and Lemma P129 with `c = −2`, as in the addendum. The
starting values (α), (β) (Lemma P130) and the identification with the lattice values are not
formalised here.

[formalises: v149 Theorem 144 (γ)] -/
theorem theorem144_γ (κ : ℕ) : (yt (κ + 2) : K⟦X⟧) =
    X ^ (2 * (κ + 2)) * (yt κ + 2) + X ^ 2 * yt (κ + 1) := by
  have := lemmaP129_of (yt (K := K)) Gp (-2) yt_eq (fun i ↦ by rw [Gp_rel]; ring) κ
  rw [this]; ring

end MockTheta.ZS
