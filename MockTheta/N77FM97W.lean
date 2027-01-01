module

public import MockTheta.N77FM97C1
public import MockTheta.N77FM97C2
public import MockTheta.N77FM97C3
public import MockTheta.N77FM97C4
public import MockTheta.N77FM97C5
public import MockTheta.N77FM97C6
public import MockTheta.N77FM97C7
public import MockTheta.N77FM97C8
public import MockTheta.N77FM97C9
public import MockTheta.N77FM97C10
public import MockTheta.N77FM97C11
public import MockTheta.N77FM97C12
public import MockTheta.N77FM97C13
public import MockTheta.N77FM97C14
public import MockTheta.N77FM97C15
public import MockTheta.N77FM97C16
public import MockTheta.N77FM97C17
public import MockTheta.N77FM97Z
public import MockTheta.N77FM97T
public import QSeries.Ball.PowNorm
import Mathlib.Tactic

/-!
# v234 Observation M97 whole

Adds to `N76.n76_cm97` (the characterisation of the zeros) the counts of the text (`1356` roots,
`32` zeros, `2006` fractions, `344` zeros), the extra zero at `m = 3` with `|w| = 1`, and the
smallest modulus of the other `W_j`: `|W_j| ≥ 0.0546` (certificates `N77FM97C1`–`C17` check
`|W_j| ≥ ⌊0.0547·2¹²⁸⌋/2¹²⁸`), with `|W_{40}| < 0.0549` at `h/m = 64/89`.
-/

@[expose] public section

open Complex Finset QSeries.Ball QSeries.Ball.CBall

noncomputable section

namespace MockTheta.N77

open MockTheta.Z2 MockTheta.N76

/-- `|W_j| ≥ 0.0546` for every odd `3 ≤ m ≤ 99` and `j` not a zero of Corollary 99 (c). -/
theorem n77_f_wb_all {m h j : ℕ} {ζ : ℂ} (hodd : Odd m) (h3 : 3 ≤ m) (h99 : m ≤ 99)
    (hcop : h.Coprime m) (hζd : ζ = cexp (2 * Real.pi * I * (h / m))) {y : ℝ} (hy0 : 0 < y)
    (hy : y ^ m = zf_wφ) (hZ : n77_f_isZ m h j = false) :
    0.0546 ≤ ‖zf_Wc m ζ (ζ ^ j) y 0‖ := by
  have key : (∃ lo hi : ℕ, ∃ Ls : List (List ℕ),
      Ls.all (n77_f_wb_chk m lo hi 18613445470575333951446591026517721166) = true ∧
      ∀ h < m, h.Coprime m → ∃ L ∈ Ls, h ∈ L ∨ m - h ∈ L) →
      0.0546 ≤ ‖zf_Wc m ζ (ζ ^ j) y 0‖ := fun ⟨_, _, _, hc, hcov⟩ ↦ by
    refine le_trans ?_ (n77_f_wb_of_chunks (by omega) hc hcov hcop hζd hy0 hy hZ)
    rw [le_div_iff₀ (rs_pos S128_pos)]; norm_num [S128]
  obtain ⟨k, rfl⟩ := hodd
  have hk1 : 1 ≤ k := by omega
  have hk49 : k ≤ 49 := by omega
  interval_cases k
  · exact key n77_f_wcm_3
  · exact key n77_f_wcm_5
  · exact key n77_f_wcm_7
  · exact key n77_f_wcm_9
  · exact key n77_f_wcm_11
  · exact key n77_f_wcm_13
  · exact key n77_f_wcm_15
  · exact key n77_f_wcm_17
  · exact key n77_f_wcm_19
  · exact key n77_f_wcm_21
  · exact key n77_f_wcm_23
  · exact key n77_f_wcm_25
  · exact key n77_f_wcm_27
  · exact key n77_f_wcm_29
  · exact key n77_f_wcm_31
  · exact key n77_f_wcm_33
  · exact key n77_f_wcm_35
  · exact key n77_f_wcm_37
  · exact key n77_f_wcm_39
  · exact key n77_f_wcm_41
  · exact key n77_f_wcm_43
  · exact key n77_f_wcm_45
  · exact key n77_f_wcm_47
  · exact key n77_f_wcm_49
  · exact key n77_f_wcm_51
  · exact key n77_f_wcm_53
  · exact key n77_f_wcm_55
  · exact key n77_f_wcm_57
  · exact key n77_f_wcm_59
  · exact key n77_f_wcm_61
  · exact key n77_f_wcm_63
  · exact key n77_f_wcm_65
  · exact key n77_f_wcm_67
  · exact key n77_f_wcm_69
  · exact key n77_f_wcm_71
  · exact key n77_f_wcm_73
  · exact key n77_f_wcm_75
  · exact key n77_f_wcm_77
  · exact key n77_f_wcm_79
  · exact key n77_f_wcm_81
  · exact key n77_f_wcm_83
  · exact key n77_f_wcm_85
  · exact key n77_f_wcm_87
  · exact key n77_f_wcm_89
  · exact key n77_f_wcm_91
  · exact key n77_f_wcm_93
  · exact key n77_f_wcm_95
  · exact key n77_f_wcm_97
  · exact key n77_f_wcm_99

/-- The upper check at `h/m = 64/89`, `j = 40`: `|W_{40}| ≤ 0.0549`. -/
def n77_f_wu_chk : Bool :=
  let lo : ℕ := 338447467893721077353333083342748981938
  let hi : ℕ := 338447467893721077353333083342748981943
  n77_f_yok 89 lo hi && Option.any (fun Q1 ↦
    let zb := n77_f_q_pw Q1 64
    let v := n77_f_hor (n77_f_q_pw zb 40) (n77_f_dl zb (n77_f_yb lo hi) 89 (oneS S128)
      (oneS S128))
    normUpOK v (sqrtUp v) && decide (sqrtUp v + v.rad ≤ 549 * S128 / 10000))
    (expB8S S128 130 (n77_f_q_x0 89))

theorem n77_f_wu : n77_f_wu_chk = true := by decide +kernel

/-- `|W_{40}| < 0.0549` at `h/m = 64/89` (so the bound `0.0546` is sharp to `3·10⁻⁴`). -/
theorem n77_f_wu_val {ζ : ℂ} (hζd : ζ = cexp (2 * Real.pi * I * ((64 : ℕ) / (89 : ℕ))))
    {y : ℝ} (hy0 : 0 < y) (hy : y ^ 89 = zf_wφ) : ‖zf_Wc 89 ζ (ζ ^ 40) y 0‖ < 0.0549 := by
  have hc := n77_f_wu
  simp only [n77_f_wu_chk, Bool.and_eq_true] at hc
  obtain ⟨hyok, hc⟩ := hc
  obtain ⟨Q1, hE, hc⟩ := n76_m107_any hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have hQ1 : MemS S128 (cexp (2 * Real.pi * I / (89 : ℕ))) Q1 := by
    have hx : MemS S128 (I * (Real.pi + Real.pi) / (((89 : ℕ) : ℤ) : ℂ)) (n77_f_q_x0 89) :=
      mem_divIntS S128_pos (mem_mulIS (mem_addS mem_piB128 mem_piB128)) (by norm_num)
    have he : 2 * Real.pi * I / (89 : ℕ) = I * (Real.pi + Real.pi) / (((89 : ℕ) : ℤ) : ℂ) := by
      push_cast; ring
    rw [he]; exact mem_expB8S S128_pos hx hE
  have hζ : ζ = cexp (2 * Real.pi * I / (89 : ℕ)) ^ 64 := by
    rw [hζd, ← Complex.exp_nat_mul]; refine congrArg cexp ?_; push_cast; ring
  have hzb := n77_f_q_mem_pw hQ1 64
  rw [← hζ] at hzb
  have hzz := n77_f_q_mem_pw hzb 40
  have hyb := n77_f_y_mem (by norm_num) hy0 hy hyok
  have hm := n77_f_hor_mem hzb hyb hzz 89 0 _ _ (by simpa [zf_cc] using mem_oneS S128_pos)
    (by simpa using mem_oneS S128_pos)
  have hle := norm_le_of_normUpOK_S S128_pos hm hc.1
  rw [n77_f_Wc_eq]
  refine lt_of_le_of_lt hle ?_
  rw [div_lt_iff₀ (rs_pos S128_pos)]
  have h2 := (Int.cast_le (R := ℝ)).2 hc.2
  refine lt_of_le_of_lt h2 ?_
  norm_num [S128]

/-- **Observation M97** of v234. Let `m ≥ 3` be odd, `gcd(h, m) = 1`, `ζ = e^{2πih/m}`.
(a) For odd `3 ≤ m ≤ 27`: the polynomials `T_m(x; ζ)/x` have `1356` roots in all; with `|w| < 1`
the zeros of `A(h/m; z)` on `|z| = 1` are `z = 1` for `5 ∣ m`, `h ≡ ±2`, and `z = ζ` for `5 ∣ m`,
`h ≡ ±1 (mod 5)`, `32` zeros (at `m = 5, 15, 25`), and no others; one more zero lies on the
circle with `|w| = 1`, at `m = 3`, `z³ = −1`.
(b) For the `2006` fractions with odd `3 ≤ m ≤ 99` and all `j`, `W_j = A(h/m; ζ^j)` vanishes only
for `j ≡ 0, 1` as in Corollary 99 (c) (`344` zeros), and the smallest other `|W_j|` (at the real
`y = φ^{−1/m}`) is `0.055`: all are `≥ 0.0546`, and `|W_{40}| < 0.0549` at `h/m = 64/89`.

Scope: the characterisation is `N76.n76_cm97` (proved for every odd `m ≤ 501`); the zeros are
counted as the sets `n77_f_Za m h ⊆ ℂ`, `n77_f_Zb m h ⊆ {0, …, m − 1}` summed over `h < m`; the
roots of `T_m/x` with multiplicity (`n77_f_T_roots`); the extra zero at `m = 3` is at
`z = e^{iπ/3}`, `h = 1`, `w = e^{−2πi/3}`; "the smallest other `|W_j|` is `0.055`" is the
two-sided bound above, from certified balls.
[formalises: v234 Observation M97] -/
theorem n77_f_m97 :
    (∀ {m h : ℕ} {ζ : ℂ}, Odd m → 3 ≤ m → m ≤ 27 → h.Coprime m →
      ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m)) →
      ∀ {z w y : ℂ}, ‖z‖ = 1 → w ^ 2 + w = (z ^ m)⁻¹ → y ^ m = w → ‖w‖ < 1 →
        (zf_Wc m ζ z y 0 = 0 ↔ m % 5 = 0 ∧
          ((z = 1 ∧ (h % 5 = 2 ∨ h % 5 = 3)) ∨ (z = ζ ∧ (h % 5 = 1 ∨ h % 5 = 4))))) ∧
    ∑ m ∈ (range 28).filter (fun m ↦ m % 2 = 1 ∧ 3 ≤ m),
      ∑ h ∈ (range m).filter (fun h ↦ h.Coprime m),
        (Polynomial.divX (MockTheta.T3.t3_Pp (cexp (2 * Real.pi * I * (h / m))) 1 0
          (m + 1))).roots.card = 1356 ∧
    ∑ m ∈ n77_f_ms 27, ∑ h ∈ n77_f_hs97 m, (n77_f_Za m h).ncard = 32 ∧
    (∀ m ∈ n77_f_ms 27, m ≠ 5 → m ≠ 15 → m ≠ 25 → ∀ h ∈ n77_f_hs97 m, n77_f_Za m h = ∅) ∧
    (∀ {y : ℂ}, y ^ 3 = cexp (2 * Real.pi * I / 3) ^ 2 →
      ‖-cexp (2 * Real.pi * I / 3) ^ 2‖ = 1 ∧ (-cexp (2 * Real.pi * I / 3) ^ 2) ^ 3 = -1 ∧
      ‖cexp (2 * Real.pi * I / 3) ^ 2‖ = 1 ∧
      (cexp (2 * Real.pi * I / 3) ^ 2) ^ 2 + cexp (2 * Real.pi * I / 3) ^ 2 =
        ((-cexp (2 * Real.pi * I / 3) ^ 2) ^ 3)⁻¹ ∧
      zf_Wc 3 (cexp (2 * Real.pi * I / 3)) (-cexp (2 * Real.pi * I / 3) ^ 2) y 0 = 0) ∧
    (∀ {m h : ℕ} {ζ : ℂ}, Odd m → 3 ≤ m → m ≤ 99 → h.Coprime m →
      ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m)) →
      ∀ (j : ℕ) {w y : ℂ}, w ^ 2 + w = ((ζ ^ j) ^ m)⁻¹ → y ^ m = w → ‖w‖ < 1 →
        (zf_Wc m ζ (ζ ^ j) y 0 = 0 ↔ m % 5 = 0 ∧
          ((j % m = 0 ∧ (h % 5 = 2 ∨ h % 5 = 3)) ∨ (j % m = 1 ∧ (h % 5 = 1 ∨ h % 5 = 4))))) ∧
    ∑ m ∈ n77_f_ms 99, (n77_f_hs97 m).card = 2006 ∧
    ∑ m ∈ n77_f_ms 99, ∑ h ∈ n77_f_hs97 m, (n77_f_Zb m h).ncard = 344 ∧
    (∀ {m h j : ℕ} {ζ : ℂ}, Odd m → 3 ≤ m → m ≤ 99 → h.Coprime m →
      ζ = cexp (2 * Real.pi * I * (h / m)) → ∀ {y : ℝ}, 0 < y → y ^ m = zf_wφ →
      n77_f_isZ m h j = false → 0.0546 ≤ ‖zf_Wc m ζ (ζ ^ j) y 0‖) ∧
    (∀ {ζ : ℂ}, ζ = cexp (2 * Real.pi * I * ((64 : ℕ) / (89 : ℕ))) → ∀ {y : ℝ}, 0 < y →
      y ^ 89 = zf_wφ → ‖zf_Wc 89 ζ (ζ ^ 40) y 0‖ < 0.0549) := by
  obtain ⟨c1, c2, c3, c4⟩ := n77_f_m97_counts
  refine ⟨fun hodd h3 h27 hcop hζd ↦ n76_cm97.1 hodd (Or.inr ⟨h3, by omega⟩) hcop hζd,
    n77_f_T_roots, c1, c2, fun hy ↦ n77_f_m3_extra hy,
    fun hodd h3 h99 hcop hζd ↦ n76_cm97.2 hodd (by omega) (Or.inr (Or.inr (by omega))) hcop hζd,
    c3, c4, fun hodd h3 h99 hcop hζd _ hy0 hy hZ ↦ n77_f_wb_all hodd h3 h99 hcop hζd hy0 hy hZ,
    fun hζd _ hy0 hy ↦ n77_f_wu_val hζd hy0 hy⟩

end MockTheta.N77
