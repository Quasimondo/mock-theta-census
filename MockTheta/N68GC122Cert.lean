module

public import MockTheta.N50C121
public import QSeries.Ball.Pi128
import Mathlib.Tactic

/-!
# v259 Corollary 122, the computed table: the ball-arithmetic checker

For odd `X` the sequences `j_k = n50_c122_jseq X k`, `ℓ_k = n50_c122_lseq X k` satisfy
`y_{m+2} = e^{−πi/X}(e^{−2πi(m+1/2)/X}y_m − y_{m+1})`. The checker `n68_g_c122_chk X` runs this
recurrence on balls (`QSeries.Ball.Scaled` at the scale `s = 2¹²⁸`; at `2⁶⁴` the radii, which grow
like `φᵏ` along the recurrence, are too large for `X ≳ 43`) for `0 ≤ k < X`, starting from balls
of `e^{−πi/X}`, `e^{−3πi/(5X)}`, `e^{−3πi/5}` (by `expB8S` from the ball `piB128` of `π`), of
`e^{−3πiX/5} = (e^{−3πi/5})^{X mod 10}` and of `φ`, `φ⁻¹`, and checks at every `k` except `k = 1`
with `5 ∣ X` that `‖φ·j_k − ℓ_k‖ ≥ q/s` with `q ≥ 1` and `100·s·q ≥ 43·(φ⁺·t_j + s·t_ℓ)`, where
`φ⁺/s ≥ φ`, `t_j/s ≥ ‖j_k‖`, `t_ℓ/s ≥ ‖ℓ_k‖`. Soundness: `n68_g_c122_chk_sound`.
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N68

open MockTheta.N50 QSeries.Ball QSeries.Ball.CBall

/-! ### The checker -/

/-- The state at index `k`: balls of `e^{−2πi(k+1/2)/X}`, `j_k`, `j_{k+1}`, `ℓ_k`, `ℓ_{k+1}`. -/
structure n68_g_c122_St where
  F : CBall
  j0 : CBall
  j1 : CBall
  l0 : CBall
  l1 : CBall

/-- The product at scale `2¹²⁸`. -/
def n68_g_c122_mul (x y : CBall) : CBall := mulSS S128 x y

/-- One step of the recurrence on balls (`A` the ball of `e^{−πi/X}`, `Z` that of
`e^{−2πi/X}`). -/
def n68_g_c122_step (A Z : CBall) (s : n68_g_c122_St) : n68_g_c122_St :=
  ⟨n68_g_c122_mul s.F Z, s.j1, n68_g_c122_mul A (add (n68_g_c122_mul s.F s.j0) (neg s.j1)), s.l1,
    n68_g_c122_mul A (add (n68_g_c122_mul s.F s.l0) (neg s.l1))⟩

/-- `43·(φ⁺·t_j + s·t_ℓ)` for balls `J`, `L`. -/
def n68_g_c122_rhs (J L : CBall) : ℤ :=
  43 * (((goldenBS S128).re + 1) * (sqrtUp J + J.rad) + S128 * (sqrtUp L + L.rad))

/-- The check of `‖φj − ℓ‖ ≥ 0.43·(φ‖j‖ + ‖ℓ‖)` and `φj − ℓ ≠ 0` on balls `J ∋ j`, `L ∋ ℓ`. -/
def n68_g_c122_ratio (J L : CBall) : Bool :=
  normUpOK J (sqrtUp J) && normUpOK L (sqrtUp L) &&
    decide (0 < n68_g_c122_rhs J L / (100 * S128) + 1) &&
    decide (n68_g_c122_rhs J L ≤ 100 * S128 * (n68_g_c122_rhs J L / (100 * S128) + 1)) &&
    absGe (add (n68_g_c122_mul (goldenBS S128) J) (neg L))
      (n68_g_c122_rhs J L / (100 * S128) + 1)

/-- The loop over `k, k + 1, …, k + n − 1`. -/
def n68_g_c122_go (X : ℕ) (A Z : CBall) : ℕ → ℕ → n68_g_c122_St → Bool
  | 0, _, _ => true
  | n + 1, k, s => ((k == 1 && X % 5 == 0) || n68_g_c122_ratio s.j0 s.l0) &&
      n68_g_c122_go X A Z n (k + 1) (n68_g_c122_step A Z s)

/-- The ball of `i·(−π/X)`. -/
def n68_g_c122_aA (X : ℕ) : CBall := mulI (neg (divInt piB128 X))

/-- The ball of `i·(−3π/(5X))`. -/
def n68_g_c122_aE (X : ℕ) : CBall :=
  mulI (neg (divInt (add (add piB128 piB128) piB128) (5 * X)))

/-- The ball of `φ⁻¹ = φ − 1`. -/
def n68_g_c122_gInv : CBall := add (goldenBS S128) (neg (oneS S128))

/-- The check for one `X`, given the balls `A ∋ e^{−πi/X}`, `E ∋ e^{−3πi/(5X)}`,
`E5 ∋ e^{−3πi/5}`. -/
def n68_g_c122_chkW (X : ℕ) (A E E5 : CBall) : Bool :=
  n68_g_c122_go X A (n68_g_c122_mul A A) X 0
    ⟨A, oneS S128, n68_g_c122_mul n68_g_c122_gInv E,
      n68_g_c122_mul n68_g_c122_gInv (powBS S128 E5 (X % 10)),
      neg (n68_g_c122_mul (powBS S128 E5 (X % 10)) E)⟩

/-- The check for one `X` (`130` terms of the exponential series). -/
def n68_g_c122_chk (X : ℕ) : Bool :=
  goldenOK S128 &&
  (expB8S S128 130 (n68_g_c122_aA X)).elim false fun A ↦
    (expB8S S128 130 (n68_g_c122_aE X)).elim false fun E ↦
      (expB8S S128 130 (n68_g_c122_aE 1)).elim false fun E5 ↦ n68_g_c122_chkW X A E E5

/-! ### Soundness -/

/-- Membership at scale `2¹²⁸`. -/
abbrev n68_g_c122_Mem (z : ℂ) (x : CBall) : Prop := MemS S128 z x

lemma n68_g_c122_mem_mul {z w : ℂ} {x y : CBall} (hz : n68_g_c122_Mem z x)
    (hw : n68_g_c122_Mem w y) : n68_g_c122_Mem (z * w) (n68_g_c122_mul x y) :=
  mem_mulSS S128_pos hz hw

lemma n68_g_c122_ratio_sound {j l : ℂ} {J L : CBall} (hG : goldenOK S128 = true)
    (hj : n68_g_c122_Mem j J) (hl : n68_g_c122_Mem l L) (h : n68_g_c122_ratio J L = true) :
    (43 / 100 : ℝ) * (Real.goldenRatio * ‖j‖ + ‖l‖) ≤ ‖(Real.goldenRatio : ℂ) * j - l‖ ∧
      (Real.goldenRatio : ℂ) * j - l ≠ 0 := by
  simp only [n68_g_c122_ratio, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  set q := n68_g_c122_rhs J L / (100 * S128) + 1
  have hs := S128_pos
  have hS := rs_pos hs
  have nj := norm_le_of_normUpOK_S hs hj h1
  have nl := norm_le_of_normUpOK_S hs hl h2
  have hd := absGe_specS hs
    (mem_addS (n68_g_c122_mem_mul (mem_goldenBS hs hG) hj) (mem_negS hl)) h5
  rw [← sub_eq_add_neg] at hd
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast h3
  unfold n68_g_c122_rhs at h4
  have h4' : (43 : ℝ) * ((((goldenBS S128).re + 1 : ℤ) : ℝ) * ((sqrtUp J + J.rad : ℤ) : ℝ) +
      S128 * ((sqrtUp L + L.rad : ℤ) : ℝ)) ≤ 100 * S128 * q := by exact_mod_cast h4
  have hg := (goldenBS_bounds hs hG).2
  have hg0 : (0 : ℝ) ≤ Real.goldenRatio := Real.goldenRatio_pos.le
  have ht0 : (0 : ℝ) ≤ ((sqrtUp J + J.rad : ℤ) : ℝ) / S128 := (norm_nonneg _).trans nj
  refine ⟨le_trans ?_ hd, fun h0 ↦ ?_⟩
  · have e1 : Real.goldenRatio * ‖j‖ ≤
        (((goldenBS S128).re + 1 : ℤ) : ℝ) / S128 * (((sqrtUp J + J.rad : ℤ) : ℝ) / S128) :=
      mul_le_mul hg nj (norm_nonneg _) ((hg0.trans hg))
    have e2 : (43 / 100 : ℝ) * ((((goldenBS S128).re + 1 : ℤ) : ℝ) / S128 *
        (((sqrtUp J + J.rad : ℤ) : ℝ) / S128) + ((sqrtUp L + L.rad : ℤ) : ℝ) / S128) ≤
        (q : ℝ) / S128 := by
      have ee : (43 / 100 : ℝ) * ((((goldenBS S128).re + 1 : ℤ) : ℝ) / S128 *
          (((sqrtUp J + J.rad : ℤ) : ℝ) / S128) + ((sqrtUp L + L.rad : ℤ) : ℝ) / S128) =
          (43 : ℝ) * ((((goldenBS S128).re + 1 : ℤ) : ℝ) * ((sqrtUp J + J.rad : ℤ) : ℝ) +
            S128 * ((sqrtUp L + L.rad : ℤ) : ℝ)) / (100 * S128 * S128) := by
        field_simp
      rw [ee, div_le_div_iff₀ (by positivity) hS]
      nlinarith
    nlinarith
  · rw [h0, norm_zero] at hd
    have : (0 : ℝ) < (q : ℝ) / S128 := by positivity
    linarith

/-- The invariant of the loop at index `k`. -/
def n68_g_c122_Inv (X k : ℕ) (s : n68_g_c122_St) : Prop :=
  n68_g_c122_Mem (cexp (-(2 * π * I * ((k : ℂ) + 1 / 2) / X))) s.F ∧
    n68_g_c122_Mem (n50_c122_jseq X k) s.j0 ∧ n68_g_c122_Mem (n50_c122_jseq X (k + 1)) s.j1 ∧
    n68_g_c122_Mem (n50_c122_lseq X k) s.l0 ∧ n68_g_c122_Mem (n50_c122_lseq X (k + 1)) s.l1

/-- The conclusion at index `k`. -/
def n68_g_c122_Good (X k : ℕ) : Prop :=
  ¬(k = 1 ∧ 5 ∣ X) →
    (43 / 100 : ℝ) * (Real.goldenRatio * ‖n50_c122_jseq X k‖ + ‖n50_c122_lseq X k‖) ≤
      ‖(Real.goldenRatio : ℂ) * n50_c122_jseq X k - n50_c122_lseq X k‖ ∧
    (Real.goldenRatio : ℂ) * n50_c122_jseq X k - n50_c122_lseq X k ≠ 0

lemma n68_g_c122_yseq_step (X : ℕ) (y₀ y₁ : ℂ) (m : ℕ) :
    n50_c122_yseq X y₀ y₁ (m + 2) = cexp (-(π * I / X)) *
      (cexp (-(2 * π * I * ((m : ℂ) + 1 / 2) / X)) * n50_c122_yseq X y₀ y₁ m +
        -n50_c122_yseq X y₀ y₁ (m + 1)) := by
  rw [n50_c122_yseq, sub_eq_add_neg]

lemma n68_g_c122_step_inv {X k : ℕ} {A Z : CBall} {s : n68_g_c122_St}
    (hA : n68_g_c122_Mem (cexp (-(π * I / X))) A)
    (hZ : n68_g_c122_Mem (cexp (-(π * I / X)) * cexp (-(π * I / X))) Z)
    (h : n68_g_c122_Inv X k s) : n68_g_c122_Inv X (k + 1) (n68_g_c122_step A Z s) := by
  obtain ⟨hF, hj0, hj1, hl0, hl1⟩ := h
  refine ⟨?_, hj1, ?_, hl1, ?_⟩
  · have := n68_g_c122_mem_mul hF hZ
    change n68_g_c122_Mem _ (n68_g_c122_mul s.F Z)
    convert this using 1
    simp only [← Complex.exp_add]
    congr 1
    push_cast
    ring
  · rw [show k + 1 + 1 = k + 2 by ring, n50_c122_jseq, n68_g_c122_yseq_step]
    exact n68_g_c122_mem_mul hA (mem_addS (n68_g_c122_mem_mul hF hj0) (mem_negS hj1))
  · rw [show k + 1 + 1 = k + 2 by ring, n50_c122_lseq, n68_g_c122_yseq_step]
    exact n68_g_c122_mem_mul hA (mem_addS (n68_g_c122_mem_mul hF hl0) (mem_negS hl1))

lemma n68_g_c122_go_sound {X : ℕ} {A Z : CBall} (hG : goldenOK S128 = true)
    (hA : n68_g_c122_Mem (cexp (-(π * I / X))) A)
    (hZ : n68_g_c122_Mem (cexp (-(π * I / X)) * cexp (-(π * I / X))) Z) :
    ∀ (n k : ℕ) (s : n68_g_c122_St), n68_g_c122_Inv X k s → n68_g_c122_go X A Z n k s = true →
      ∀ i, k ≤ i → i < k + n → n68_g_c122_Good X i := by
  intro n
  induction n with
  | zero => intro k s _ _ i h1 h2; omega
  | succ n ih =>
    intro k s hs hgo i h1 h2
    simp only [n68_g_c122_go, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hgo
    obtain ⟨hk, hrest⟩ := hgo
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
    · intro hn
      rcases hk with ⟨hk1, hk5⟩ | hr
      · exact absurd ⟨hk1, Nat.dvd_of_mod_eq_zero hk5⟩ hn
      · exact n68_g_c122_ratio_sound hG hs.2.1 hs.2.2.2.1 hr
    · exact ih (k + 1) _ (n68_g_c122_step_inv hA hZ hs) hrest i h1' (by omega)

lemma n68_g_c122_mem_aA (X : ℕ) (hX : 0 < X) :
    n68_g_c122_Mem (I * -(π / ((X : ℤ) : ℂ))) (n68_g_c122_aA X) :=
  mem_mulIS (mem_negS (mem_divIntS S128_pos mem_piB128 (by exact_mod_cast hX)))

lemma n68_g_c122_mem_aE (X : ℕ) (hX : 0 < X) :
    n68_g_c122_Mem (I * -((π + π + π) / ((5 * X : ℤ) : ℂ))) (n68_g_c122_aE X) :=
  mem_mulIS (mem_negS (mem_divIntS S128_pos
    (mem_addS (mem_addS mem_piB128 mem_piB128) mem_piB128) (by positivity)))

lemma n68_g_c122_exp_mod (X : ℕ) :
    cexp (-(3 * π * I * X / 5)) = cexp (-(3 * π * I / 5)) ^ (X % 10) := by
  have h10 : cexp (-(3 * π * I / 5)) ^ 10 = 1 := by
    rw [← Complex.exp_nat_mul]
    have : ((10 : ℕ) : ℂ) * -(3 * π * I / 5) = ((-3 : ℤ) : ℂ) * (2 * π * I) := by
      push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  conv_lhs => rw [← Nat.mod_add_div X 10]
  rw [show -(3 * π * I * ((X % 10 + 10 * (X / 10) : ℕ) : ℂ) / 5) =
      ((X % 10 : ℕ) : ℂ) * -(3 * π * I / 5) + ((X / 10 : ℕ) : ℂ) * (10 * -(3 * π * I / 5)) by
    push_cast; ring, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul,
    show (10 : ℂ) * -(3 * π * I / 5) = ((10 : ℕ) : ℂ) * -(3 * π * I / 5) by norm_num,
    Complex.exp_nat_mul, h10, one_pow, mul_one]

/-- Soundness of the check for one `X`. -/
theorem n68_g_c122_chk_sound {X : ℕ} (hX : 0 < X) (h : n68_g_c122_chk X = true) :
    ∀ k < X, n68_g_c122_Good X k := by
  have hs := S128_pos
  unfold n68_g_c122_chk at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hG, h⟩ := h
  cases hA : expB8S S128 130 (n68_g_c122_aA X) with
  | none => rw [hA] at h; cases h
  | some A =>
  cases hE : expB8S S128 130 (n68_g_c122_aE X) with
  | none => rw [hA, hE] at h; cases h
  | some E =>
  cases hE5 : expB8S S128 130 (n68_g_c122_aE 1) with
  | none => rw [hA, hE, hE5] at h; cases h
  | some E5 =>
  rw [hA, hE, hE5] at h
  simp only [Option.elim] at h
  have hX' : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have mA : n68_g_c122_Mem (cexp (-(π * I / X))) A := by
    have := mem_expB8S hs (n68_g_c122_mem_aA X hX) hA
    convert this using 2; push_cast; ring
  have mE : n68_g_c122_Mem (cexp (-(3 * π * I / (5 * X)))) E := by
    have := mem_expB8S hs (n68_g_c122_mem_aE X hX) hE
    convert this using 2; push_cast; ring
  have mE5 : n68_g_c122_Mem (cexp (-(3 * π * I / 5))) E5 := by
    have := mem_expB8S hs (n68_g_c122_mem_aE 1 one_pos) hE5
    convert this using 2; push_cast; ring
  have mP := mem_powBS hs mE5 (X % 10)
  rw [← n68_g_c122_exp_mod] at mP
  have mGi : n68_g_c122_Mem ((Real.goldenRatio : ℂ)⁻¹) n68_g_c122_gInv := by
    have h := mem_addS (mem_goldenBS hs hG) (mem_negS (mem_oneS hs))
    have e : (Real.goldenRatio : ℂ)⁻¹ = Real.goldenRatio + -1 := by
      have : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
        rw [Real.inv_goldenRatio]; linarith [Real.goldenRatio_add_goldenConj]
      rw [← Complex.ofReal_inv, this]; push_cast; ring
    rw [e]; exact h
  refine fun k hk ↦ n68_g_c122_go_sound hG mA (n68_g_c122_mem_mul mA mA) X 0 _ ?_ h k
    (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · convert mA using 2; push_cast; field_simp; norm_num
  · simpa [n50_c122_jseq, n50_c122_yseq] using mem_oneS hs
  · simp only [n50_c122_jseq, n50_c122_yseq]
    exact n68_g_c122_mem_mul mGi mE
  · simp only [n50_c122_lseq, n50_c122_yseq]
    exact n68_g_c122_mem_mul mGi mP
  · simp only [n50_c122_lseq, n50_c122_yseq]
    have e : -cexp (-(3 * π * I * (X + 1 / X) / 5)) =
        -(cexp (-(3 * π * I * X / 5)) * cexp (-(3 * π * I / (5 * X)))) := by
      have e0 : -(3 * π * I * (X + 1 / X) / 5 : ℂ) =
          -(3 * π * I * X / 5) + -(3 * π * I / (5 * X)) := by
        field_simp; ring
      rw [e0, Complex.exp_add]
    rw [e]
    exact mem_negS (n68_g_c122_mem_mul mP mE)

end MockTheta.N68
