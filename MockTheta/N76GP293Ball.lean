module

public import MockTheta.N76GLi2
public import MockTheta.N71CBall
public import MockTheta.N52CBP290Ball
import Mathlib.Tactic

/-!
# v228 Lemma P293: the phase on the line `𝔏` and its ball enclosures

`Φ(u) = −u²/2 + Li₂(e^{iû})/2`, `û = u + π/2`, with `Li₂(e^{iû})` continued as in Lemma P292 (b)
of v228 (`N69.n69_f_L`: the series for `Im û ≥ 0`, `−Li₂(e^{−iû}) − π²/6 + (û − π)²/2` below);
the line `𝔏: û = π/3 + λe^{iθ}`, `θ = π/12`; `𝔣(λ) = Φ(u_s) − Φ(u_s + λe^{iθ})`, `u_s = −π/6`;
`h_φ(λ) = Re[e^{−iφ}𝔣(λ)]` (`n76_gp_h`). `Φ(u_s) = iV/2` (`n76_gp_Phi_us`).

This file: the ball evaluation of `h_φ` on an interval of `λ` (`n76_gp_hB`, by `li2eB` of
`QSeries.Ball.Dilog`) and of `h_φ″ = Re[e^{−iφ}e^{2iθ}(1 − S/2)]`, `S = −z/(1 − z)`,
`z = e^{iû}` (`n76_gp_H2B`), the checks on a chain of intervals (`n76_gp_chain`,
`n76_gp_chain2`) and their soundness. The certificates are in `MockTheta.N76GP293C`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V189 MockTheta.N69 MockTheta.N52 MockTheta.N71 QSeries.Ball QSeries.Ball.CBall

/-! ### The functions -/

/-- `Φ(u) = −u²/2 + Li₂(e^{iû})/2`, `û = u + π/2`, `Li₂(e^{iû})` continued (`n69_f_L`). -/
def n76_gp_Phi (u : ℂ) : ℂ := -u ^ 2 / 2 + n69_f_L (u + π / 2) / 2

/-- `e^{iθ}`, `θ = π/12`. -/
def n76_gp_eth : ℂ := cexp (((π / 12 : ℝ) : ℂ) * I)

/-- The point `û = π/3 + λe^{iθ}` of `𝔏`. -/
def n76_gp_w (l : ℝ) : ℂ := π / 3 + l * n76_gp_eth

/-- `𝔣(λ) = Φ(u_s) − Φ(u_s + λe^{iθ})`, `u_s = −π/6`. -/
def n76_gp_f (l : ℝ) : ℂ := n76_gp_Phi (-(π / 6)) - n76_gp_Phi (-(π / 6) + l * n76_gp_eth)

/-- `h_φ(λ) = Re[e^{−iφ}𝔣(λ)]`. -/
def n76_gp_h (φ l : ℝ) : ℝ := (cexp (-(φ * I)) * n76_gp_f l).re

/-- `S(w) = −e^{iw}/(1 − e^{iw})`, the second derivative of the continued `Li₂(e^{iw})`. -/
def n76_gp_H2 (φ l : ℝ) : ℝ :=
  (cexp (-(φ * I)) * n76_gp_eth ^ 2 * (1 - n69_f_S (n76_gp_w l) / 2)).re

lemma n76_gp_arg (l : ℝ) : -(π / 6 : ℂ) + l * n76_gp_eth = n76_gp_w l - π / 2 := by
  simp only [n76_gp_w]; ring

lemma n76_gp_Phi_line (l : ℝ) : n76_gp_Phi (-(π / 6) + l * n76_gp_eth) =
    -(n76_gp_w l - π / 2) ^ 2 / 2 + n69_f_L (n76_gp_w l) / 2 := by
  rw [n76_gp_Phi, n76_gp_arg, sub_add_cancel]

/-- `Φ(u_s) = iV/2`. -/
lemma n76_gp_Phi_us : n76_gp_Phi (-(π / 6)) = V211.A1 := by
  have e1 : (-(π / 6 : ℂ) + π / 2) = ((π / 3 : ℝ) : ℂ) := by push_cast; ring
  have hL : n69_f_L ((π / 3 : ℝ) : ℂ) = V210.Li2 (cexp (((π / 3 : ℝ) : ℂ) * I)) := by
    simp only [n69_f_L, ofReal_im, le_refl, ↓reduceIte]
    rw [mul_comm]
  have hc := Cc2_eq (x := π / 3) (by positivity) (by linarith [Real.pi_pos])
  rw [n76_gp_Phi, e1, hL, Li2_exp, hc, V211.A1, V210.Vcl_eq]
  push_cast
  ring

/-! ### Balls of the constants -/

/-- A check that a computed ball is the given one. -/
def n76_gp_isB (o : Option CBall) (y : CBall) : Bool :=
  match o with
  | some x => x.re == y.re && x.im == y.im && x.rad == y.rad
  | none => false

lemma n76_gp_isB_spec {o : Option CBall} {y : CBall} (h : n76_gp_isB o y = true) : o = some y := by
  unfold n76_gp_isB at h
  split at h
  · next x =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    cases x; cases y; simp_all
  · cases h

/-- `e^{iθ}`. -/
def n76_gp_ethB : CBall := ⟨17818186511740872227, 4774368686408090003, 954⟩

/-- `e^{−iπ/12}`. -/
def n76_gp_emaB : CBall := ⟨17818186511740872223, -4774368686408090030, 954⟩

/-- `e^{−iπ/2}`. -/
def n76_gp_embB : CBall := ⟨-23, -18446744073709551610, 1519⟩

/-- `e^{2iθ}`. -/
def n76_gp_e2B : CBall := ⟨15975348984942515097, 9223372036854775767, 1912⟩

lemma n76_gp_mem_pidiv (d : ℤ) (hd : 0 < d) :
    Mem (((π / d : ℝ) : ℂ)) (divInt piB d) := by
  have := mem_divInt mem_pi hd
  convert this using 1; push_cast; ring

lemma n76_gp_mem_eth : Mem n76_gp_eth n76_gp_ethB := by
  have h : expA (mulI (divInt piB 12)) = some n76_gp_ethB :=
    n76_gp_isB_spec (by decide +kernel)
  have := mem_expA (mem_mulI (n76_gp_mem_pidiv 12 (by norm_num))) h
  convert this using 2
  rw [n76_gp_eth, mul_comm]; push_cast; ring

lemma n76_gp_mem_ema : Mem (cexp (-(((π / 12 : ℝ) : ℂ) * I))) n76_gp_emaB := by
  have h : expA (neg (mulI (divInt piB 12))) = some n76_gp_emaB :=
    n76_gp_isB_spec (by decide +kernel)
  have := mem_expA (mem_neg (mem_mulI (n76_gp_mem_pidiv 12 (by norm_num)))) h
  convert this using 2
  push_cast; ring

lemma n76_gp_mem_emb : Mem (cexp (-(((π / 2 : ℝ) : ℂ) * I))) n76_gp_embB := by
  have h : expA (neg (mulI (divInt piB 2))) = some n76_gp_embB :=
    n76_gp_isB_spec (by decide +kernel)
  have := mem_expA (mem_neg (mem_mulI (n76_gp_mem_pidiv 2 (by norm_num)))) h
  convert this using 2
  push_cast; ring

lemma n76_gp_mem_e2 : Mem (n76_gp_eth ^ 2) n76_gp_e2B := by
  have h : n76_gp_isB (some (mulH n76_gp_ethB n76_gp_ethB)) n76_gp_e2B = true := by
    decide +kernel
  have h2 := n76_gp_isB_spec h
  simp only [Option.some.injEq] at h2
  rw [sq, ← h2]
  exact mem_mulH n76_gp_mem_eth n76_gp_mem_eth

/-! ### `h_φ` on a ball of `λ` -/

/-- `h_φ` on the ball `Λ` of `λ`, with `em` a ball of `e^{−iφ}`. -/
def n76_gp_hB (em Λ : CBall) (ρ : ℤ) (N : ℕ) : Option CBall :=
  let w := add (divInt piB 3) (mulH Λ n76_gp_ethB)
  (li2eB w ρ N).map fun L ↦
    let u := add w (neg (divInt piB 2))
    mulH em (add n71_c_A1B (neg (add (neg (divInt (mulH u u) 2)) (divInt L 2))))

lemma n76_gp_mem_w {l : ℝ} {Λ : CBall} (hl : Mem (l : ℂ) Λ) :
    Mem (n76_gp_w l) (add (divInt piB 3) (mulH Λ n76_gp_ethB)) := by
  have := mem_add (n76_gp_mem_pidiv 3 (by norm_num)) (mem_mulH hl n76_gp_mem_eth)
  convert this using 1
  simp only [n76_gp_w]; push_cast; ring

lemma n76_gp_mem_hB {φ l : ℝ} {em Λ y : CBall} (he : Mem (cexp (-(φ * I))) em)
    (hl : Mem (l : ℂ) Λ) {ρ : ℤ} {N : ℕ} (h : n76_gp_hB em Λ ρ N = some y) :
    Mem (cexp (-(φ * I)) * n76_gp_f l) y := by
  unfold n76_gp_hB at h
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 h
  have hw := n76_gp_mem_w hl
  have hLm := mem_li2eB hw hL
  rw [n76_gd_li2e_eq] at hLm
  have hu := mem_add hw (mem_neg (n76_gp_mem_pidiv 2 (by norm_num)))
  have hP := mem_add (mem_neg (mem_divInt (mem_mulH hu hu) (d := 2) (by norm_num)))
    (mem_divInt hLm (d := 2) (by norm_num))
  have hF := mem_add n71_c_mem_A1 (mem_neg hP)
  have := mem_mulH he hF
  dsimp only
  convert this using 2
  rw [n76_gp_f, n76_gp_Phi_us, n76_gp_Phi_line]
  push_cast; ring

/-- `(re − rad)/S ≤ Re w` on a ball. -/
lemma n76_gp_re_ge {v : ℂ} {x : CBall} (hv : Mem v x) : ((x.re - x.rad : ℤ) : ℝ) / S ≤ v.re := by
  have hS := S_pos
  unfold Mem at hv
  have h := (Complex.abs_re_le_norm (v - x.c)).trans hv
  rw [sub_re, abs_le] at h
  simp only [c] at h
  push_cast
  rw [sub_div]
  linarith [h.1]

/-- `Re w ≤ (re + rad)/S` on a ball. -/
lemma n76_gp_re_le {v : ℂ} {x : CBall} (hv : Mem v x) : v.re ≤ ((x.re + x.rad : ℤ) : ℝ) / S := by
  have hS := S_pos
  unfold Mem at hv
  have h := (Complex.abs_re_le_norm (v - x.c)).trans hv
  rw [sub_re, abs_le] at h
  simp only [c] at h
  push_cast
  rw [add_div]
  linarith [h.2]

/-! ### The interval checks -/

/-- `0.05·min(b², b) ≤ h` on `[A/D, B/D]`, `b = max(|A|, |B|)/D`, read off the lower end. -/
def n76_gp_boxOK (em : CBall) (A B D ρ : ℤ) (N : ℕ) : Bool :=
  match n76_gp_hB em (n52_cb_ivB A B D) ρ N with
  | some y => decide (S * min (max (nab A) (nab B) * max (nab A) (nab B))
      (max (nab A) (nab B) * D) ≤ 20 * D * D * (y.re - y.rad))
  | none => false

/-- A chain of intervals `[a, b₁], [b₁, b₂], …` (scaled by `D`), each with its `ρ` and `N`. -/
def n76_gp_chain (em : CBall) (D : ℤ) : ℤ → List (ℤ × ℤ × ℕ) → Bool
  | _, [] => true
  | a, (b, ρ, N) :: t => decide (a ≤ b) && n76_gp_boxOK em a b D ρ N && n76_gp_chain em D b t

/-- The right end of a chain. -/
def n76_gp_last : ℤ → List (ℤ × ℤ × ℕ) → ℤ
  | a, [] => a
  | _, (b, _, _) :: t => n76_gp_last b t

lemma n76_gp_min_mono {l b : ℝ} (hlb : |l| ≤ b) : min (l ^ 2) |l| ≤ min (b ^ 2) b := by
  have h0 := abs_nonneg l
  have hsq : l ^ 2 ≤ b ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ h0 hlb 2
  exact min_le_min hsq hlb

lemma n76_gp_boxOK_sound {φ : ℝ} {em : CBall} (he : Mem (cexp (-(φ * I))) em) {A B D ρ : ℤ}
    {N : ℕ} (hD : 0 < D) (h : n76_gp_boxOK em A B D ρ N = true) {l : ℝ} (h1 : (A : ℝ) / D ≤ l)
    (h2 : l ≤ (B : ℝ) / D) : 0.05 * min (l ^ 2) |l| ≤ n76_gp_h φ l := by
  unfold n76_gp_boxOK at h
  split at h
  · next y hy =>
    have hm := n76_gp_mem_hB he (n52_cb_mem_ivB hD h1 h2) hy
    have hre := n76_gp_re_ge hm
    simp only [decide_eq_true_eq] at h
    have hS := S_pos
    have hD' : (0 : ℝ) < D := by exact_mod_cast hD
    set bb : ℤ := max (nab A) (nab B)
    have hbb : |l| ≤ (bb : ℝ) / D := by
      have hA : |(A : ℝ)| ≤ bb := by
        rw [← nab_cast]; exact_mod_cast le_max_left _ _
      have hB : |(B : ℝ)| ≤ bb := by
        rw [← nab_cast]; exact_mod_cast le_max_right _ _
      rw [abs_le]
      constructor
      · have : -((bb : ℝ) / D) ≤ (A : ℝ) / D := by
          rw [neg_div', div_le_div_iff_of_pos_right hD']; linarith [neg_abs_le (A : ℝ)]
        linarith
      · have : (B : ℝ) / D ≤ (bb : ℝ) / D := by
          rw [div_le_div_iff_of_pos_right hD']; linarith [le_abs_self (B : ℝ)]
        linarith
    have hmin := n76_gp_min_mono hbb
    have hcast : ((S * min (bb * bb) (bb * D) : ℤ) : ℝ) ≤
        ((20 * D * D * (y.re - y.rad) : ℤ) : ℝ) := by
      exact_mod_cast h
    have emin : min (((bb : ℝ) / D) ^ 2) ((bb : ℝ) / D) =
        min ((bb : ℝ) * bb) (bb * D) / (D * D) := by
      rw [div_pow, show ((bb : ℝ) / D) = (bb * D) / (D * D) by field_simp, ← min_div_div_right
        (by positivity)]
      ring_nf
    unfold n76_gp_h
    calc 0.05 * min (l ^ 2) |l| ≤ 0.05 * min (((bb : ℝ) / D) ^ 2) ((bb : ℝ) / D) := by gcongr
      _ = ((S * min (bb * bb) (bb * D) : ℤ) : ℝ) / (20 * D * D * S) := by
          rw [emin]; push_cast; field_simp; ring
      _ ≤ ((20 * D * D * (y.re - y.rad) : ℤ) : ℝ) / (20 * D * D * S) := by gcongr
      _ = ((y.re - y.rad : ℤ) : ℝ) / S := by push_cast; field_simp
      _ ≤ _ := hre
  · cases h

lemma n76_gp_chain_sound {φ : ℝ} {em : CBall} (he : Mem (cexp (-(φ * I))) em) {D : ℤ}
    (hD : 0 < D) : ∀ (L : List (ℤ × ℤ × ℕ)) (a b ρ : ℤ) (N : ℕ),
    n76_gp_chain em D a ((b, ρ, N) :: L) = true →
    ∀ l : ℝ, (a : ℝ) / D ≤ l → l ≤ (n76_gp_last a ((b, ρ, N) :: L) : ℝ) / D →
      0.05 * min (l ^ 2) |l| ≤ n76_gp_h φ l
  | [], a, b, ρ, N, h, l, h1, h2 => by
    simp only [n76_gp_chain, Bool.and_eq_true, decide_eq_true_eq] at h
    exact n76_gp_boxOK_sound he hD h.1.2 h1 (by simpa [n76_gp_last] using h2)
  | (c, ρ', N') :: t, a, b, ρ, N, h, l, h1, h2 => by
    simp only [n76_gp_chain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨_, hbox⟩, hc, ht⟩ := h
    rcases le_or_gt l ((b : ℝ) / D) with hl | hl
    · exact n76_gp_boxOK_sound he hD hbox h1 hl
    · refine n76_gp_chain_sound he hD t b c ρ' N' ?_ l hl.le (by simpa [n76_gp_last] using h2)
      simp only [n76_gp_chain, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hc, ht⟩

/-! ### Two values of `h_φ` -/

/-- `h(a/D) ≥ 0.05|a|/D` and `h(b/D) − h(a/D) ≥ 0.05|b − a|/D`. -/
def n76_gp_twoOK (em : CBall) (a b D ρ : ℤ) (N : ℕ) : Bool :=
  match n76_gp_hB em (n52_cb_ivB a a D) ρ N, n76_gp_hB em (n52_cb_ivB b b D) ρ N with
  | some ya, some yb => decide (S * nab a ≤ 20 * D * (ya.re - ya.rad)) &&
      decide (S * nab (b - a) ≤ 20 * D * ((yb.re - yb.rad) - (ya.re + ya.rad)))
  | _, _ => false

lemma n76_gp_twoOK_sound {φ : ℝ} {em : CBall} (he : Mem (cexp (-(φ * I))) em) {a b D ρ : ℤ}
    {N : ℕ} (hD : 0 < D) (h : n76_gp_twoOK em a b D ρ N = true) :
    0.05 * |(a : ℝ) / D| ≤ n76_gp_h φ (a / D) ∧
      0.05 * |(b : ℝ) / D - a / D| ≤ n76_gp_h φ (b / D) - n76_gp_h φ (a / D) := by
  unfold n76_gp_twoOK at h
  split at h
  · next ya yb hya hyb =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    have hS := S_pos
    have hD' : (0 : ℝ) < D := by exact_mod_cast hD
    have ma := n76_gp_mem_hB he (n52_cb_mem_ivB hD le_rfl le_rfl) hya
    have mb := n76_gp_mem_hB he (n52_cb_mem_ivB hD le_rfl le_rfl) hyb
    have la := n76_gp_re_ge ma
    have ua := n76_gp_re_le ma
    have lb := n76_gp_re_ge mb
    have h1' : ((S * nab a : ℤ) : ℝ) ≤ ((20 * D * (ya.re - ya.rad) : ℤ) : ℝ) := by
      exact_mod_cast h1
    have h2' : ((S * nab (b - a) : ℤ) : ℝ) ≤
        ((20 * D * ((yb.re - yb.rad) - (ya.re + ya.rad)) : ℤ) : ℝ) := by exact_mod_cast h2
    push_cast at h1' h2' la ua lb
    rw [nab_cast] at h1' h2'
    push_cast at h2'
    unfold n76_gp_h
    constructor
    · rw [abs_div, abs_of_pos hD']
      have : 0.05 * (|(a : ℝ)| / D) ≤ ((ya.re : ℝ) - ya.rad) / S := by
        rw [le_div_iff₀ hS]
        rw [show 0.05 * (|(a : ℝ)| / D) * S = (S * |(a : ℝ)|) / (20 * D) by field_simp; ring]
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith
    · rw [← sub_div, abs_div, abs_of_pos hD']
      have : 0.05 * (|(b : ℝ) - a| / D) ≤
          (((yb.re : ℝ) - yb.rad) - (ya.re + ya.rad)) / S := by
        rw [le_div_iff₀ hS]
        rw [show 0.05 * (|(b : ℝ) - a| / D) * S = (S * |(b : ℝ) - a|) / (20 * D) by
          field_simp; ring]
        rw [div_le_iff₀ (by positivity)]
        linarith
      rw [sub_div] at this
      linarith
  · cases h

/-! ### `h_φ″` on a ball of `λ` -/

/-- `e^{−iφ}e^{2iθ}(1 − S/2)` on the ball `Λ`, `S = −z/(1 − z)`, `z = e^{iû}`. -/
def n76_gp_H2B (em Λ : CBall) : Option CBall :=
  let w := add (divInt piB 3) (mulH Λ n76_gp_ethB)
  (expA (mulI w)).bind fun z ↦ (invB (add one (neg z))).map fun q ↦
    mulH (mulH em n76_gp_e2B) (add one (neg (divInt (neg (mulH z q)) 2)))

lemma n76_gp_mem_H2B {φ l : ℝ} {em Λ y : CBall} (he : Mem (cexp (-(φ * I))) em)
    (hl : Mem (l : ℂ) Λ) (h : n76_gp_H2B em Λ = some y) :
    Mem (cexp (-(φ * I)) * n76_gp_eth ^ 2 * (1 - n69_f_S (n76_gp_w l) / 2)) y := by
  unfold n76_gp_H2B at h
  obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
  have hw := n76_gp_mem_w hl
  have mz := mem_expA (mem_mulI hw) hz
  have m1 : Mem (1 - cexp (I * n76_gp_w l)) (add one (neg z)) := by
    rw [sub_eq_add_neg]; exact mem_add mem_one (mem_neg mz)
  obtain ⟨mq, -⟩ := mem_invB m1 hq
  have := mem_mulH (mem_mulH he n76_gp_mem_e2) (mem_add mem_one (mem_neg
    (mem_divInt (mem_neg (mem_mulH mz mq)) (d := 2) (by norm_num))))
  convert this using 1
  rw [n69_f_S]; push_cast; ring

/-- `h_φ″ ≥ 0.1` on `[A/D, B/D]`. -/
def n76_gp_box2OK (em : CBall) (A B D : ℤ) : Bool :=
  match n76_gp_H2B em (n52_cb_ivB A B D) with
  | some y => decide (S ≤ 10 * (y.re - y.rad))
  | none => false

/-- A chain of intervals for `n76_gp_box2OK`. -/
def n76_gp_chain2 (em : CBall) (D : ℤ) : ℤ → List ℤ → Bool
  | _, [] => true
  | a, b :: t => decide (a ≤ b) && n76_gp_box2OK em a b D && n76_gp_chain2 em D b t

/-- The right end of a chain of `n76_gp_chain2`. -/
def n76_gp_last2 : ℤ → List ℤ → ℤ
  | a, [] => a
  | _, b :: t => n76_gp_last2 b t

lemma n76_gp_box2OK_sound {φ : ℝ} {em : CBall} (he : Mem (cexp (-(φ * I))) em) {A B D : ℤ}
    (hD : 0 < D) (h : n76_gp_box2OK em A B D = true) {l : ℝ} (h1 : (A : ℝ) / D ≤ l)
    (h2 : l ≤ (B : ℝ) / D) : 0.1 ≤ n76_gp_H2 φ l := by
  unfold n76_gp_box2OK at h
  split at h
  · next y hy =>
    have hre := n76_gp_re_ge (n76_gp_mem_H2B he (n52_cb_mem_ivB hD h1 h2) hy)
    simp only [decide_eq_true_eq] at h
    have hS := S_pos
    have h' : (S : ℝ) ≤ 10 * ((y.re : ℝ) - y.rad) := by exact_mod_cast h
    push_cast at hre
    unfold n76_gp_H2
    refine le_trans ?_ hre
    rw [le_div_iff₀ hS]
    linarith
  · cases h

lemma n76_gp_chain2_sound {φ : ℝ} {em : CBall} (he : Mem (cexp (-(φ * I))) em) {D : ℤ}
    (hD : 0 < D) : ∀ (L : List ℤ) (a b : ℤ), n76_gp_chain2 em D a (b :: L) = true →
    ∀ l : ℝ, (a : ℝ) / D ≤ l → l ≤ (n76_gp_last2 a (b :: L) : ℝ) / D → 0.1 ≤ n76_gp_H2 φ l
  | [], a, b, h, l, h1, h2 => by
    simp only [n76_gp_chain2, Bool.and_eq_true, decide_eq_true_eq] at h
    exact n76_gp_box2OK_sound he hD h.1.2 h1 (by simpa [n76_gp_last2] using h2)
  | c :: t, a, b, h, l, h1, h2 => by
    simp only [n76_gp_chain2, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨_, hbox⟩, hc, ht⟩ := h
    rcases le_or_gt l ((b : ℝ) / D) with hl | hl
    · exact n76_gp_box2OK_sound he hD hbox h1 hl
    · refine n76_gp_chain2_sound he hD t b c ?_ l hl.le (by simpa [n76_gp_last2] using h2)
      simp only [n76_gp_chain2, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hc, ht⟩

end MockTheta.N76
