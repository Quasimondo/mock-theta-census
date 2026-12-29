module

public import MockTheta.N77AK7Fricke
public import QSeries.Indefinite.SiegelQuad
import Mathlib.Tactic

/-!
# The Fricke law with the weight `N`: `Θ₀[N](1/(2V), u) = −√2·V³·Θ_D[N](V, u)`

`siegel_S_quad` (the `S`-law with the factor `Q(r)`, `Q(a + n) = N(λ)/24` on the left and
`Q(r) = N(Λ)/48` on the right) gives `n77_ak7_FrickeN`, the analogue of `n77_ak7_Fricke` for
the weight `h(N) = N`.
-/

@[expose] public section

open Real Complex QSeries.Indefinite

noncomputable section

namespace MockTheta.N77

/-- The norm `N(Λ) = ((4m₁ − 1)² − 3(1 − 2m₂)²)/2` on the dual side. -/
def n77_ak7_NR (m : ℤ × ℤ) : ℤ := 8 * m.1 ^ 2 - 4 * m.1 - 6 * m.2 ^ 2 + 6 * m.2 - 1

lemma n77_ak7_lR_mul (m : ℤ × ℤ) : n77_ak7_lR m * n77_ak7_lRc m = n77_ak7_NR m := by
  simp only [n77_ak7_lR, n77_ak7_lRc, n77_ak7_NR]; push_cast
  rw [div_mul_div_comm, ← sq, n77_ak7_s2sq]
  linear_combination (-(1 - 2 * (m.2 : ℝ)) ^ 2 / 2) * n77_ak7_s3

lemma n77_ak7_HW_id : n77_ak7_HW fun n ↦ (n : ℝ) := ⟨1, fun n ↦ by
  rw [one_mul]; linarith [abs_nonneg (n : ℝ)]⟩

/-- `Σ_m ε(m₁) h(N(Λ)) f(V, u, Λ_m) = Θ_D[h](V, u)`. -/
lemma n77_ak7_dual_eq_w {h : ℤ → ℝ} (hh : n77_ak7_HW h) {V : ℝ} (hV : 0 < V) (u : ℝ) :
    HasSum (fun m ↦ n77_ak7_eps6 m.1 * h (n77_ak7_NR m) *
      n77_ak7_f V u (n77_ak7_lR m) (n77_ak7_lRc m)) (n77_ak7_ThD h V u) := by
  let TD : ℤ × ℤ → ℝ := fun q ↦ n77_ak7_chi q.1 * h (n77_ak7_ND q) *
    n77_ak7_f V u (n77_ak7_lD q) (n77_ak7_lDc q)
  have hT : HasSum TD (n77_ak7_ThD h V u) := (n77_ak7_summableD hh hV u).hasSum
  let eD := Equiv.ofBijective n77_ak7_ED n77_ak7_ED_bij
  have hD : HasSum (fun x ↦ TD (eD x)) (n77_ak7_ThD h V u) := eD.hasSum_iff.2 hT
  have s1 : HasSum (fun x : ℤ × ℤ ↦ TD (n77_ak7_ED (Sum.inl x)))
      (∑' x : ℤ × ℤ, TD (n77_ak7_ED (Sum.inl x))) :=
    ((n77_ak7_summableD hh hV u).comp_injective
      (n77_ak7_ED_bij.1.comp Sum.inl_injective)).hasSum
  have s2 : HasSum (fun x : ℤ × ℤ ↦ TD (n77_ak7_ED (Sum.inr x)))
      (∑' x : ℤ × ℤ, TD (n77_ak7_ED (Sum.inr x))) :=
    ((n77_ak7_summableD hh hV u).comp_injective
      (n77_ak7_ED_bij.1.comp Sum.inr_injective)).hasSum
  set a1 := ∑' x : ℤ × ℤ, TD (n77_ak7_ED (Sum.inl x))
  set a2 := ∑' x : ℤ × ℤ, TD (n77_ak7_ED (Sum.inr x))
  have hsum : HasSum (fun x ↦ TD (n77_ak7_ED x)) (a1 + a2) :=
    HasSum.sum (f := fun x ↦ TD (n77_ak7_ED x)) s1 s2
  have heq : n77_ak7_ThD h V u = a1 + a2 := hD.unique hsum
  rw [heq]
  refine (Equiv.ofBijective _ n77_ak7_ER_bij).hasSum_iff.1 ?_
  have h0 : HasSum (fun _ : ℤ × ℤ ↦ (0 : ℝ)) 0 := hasSum_zero
  have hs3 := HasSum.sum (f := Sum.elim (Sum.elim (fun x ↦ TD (n77_ak7_ED (Sum.inl x)))
    (fun x ↦ TD (n77_ak7_ED (Sum.inr x)))) (fun _ ↦ (0 : ℝ)))
    (HasSum.sum (f := Sum.elim (fun x ↦ TD (n77_ak7_ED (Sum.inl x)))
      (fun x ↦ TD (n77_ak7_ED (Sum.inr x)))) s1 s2) h0
  rw [add_zero] at hs3
  refine hs3.congr_fun ?_
  rintro ((⟨k, j⟩ | ⟨k, j⟩) | ⟨k, j⟩)
  · have e := n77_ak7_dual_inl V u k j
    have hN : n77_ak7_NR (3 * k + 2, -j) = n77_ak7_ND (2 * k + 1, j) := by
      simp only [n77_ak7_NR, n77_ak7_ND]; ring
    change n77_ak7_eps6 (3 * k + 2) * h (n77_ak7_NR (3 * k + 2, -j)) *
        n77_ak7_f V u (n77_ak7_lR (3 * k + 2, -j)) (n77_ak7_lRc (3 * k + 2, -j)) =
      n77_ak7_chi (2 * k + 1) * h (n77_ak7_ND (2 * k + 1, j)) *
        n77_ak7_f V u (n77_ak7_lD (2 * k + 1, j)) (n77_ak7_lDc (2 * k + 1, j))
    rw [hN]
    linear_combination (h (n77_ak7_ND (2 * k + 1, j))) * e
  · have e := n77_ak7_dual_inr V u k j
    have hN : n77_ak7_NR (3 * k, j + 1) = n77_ak7_ND (-2 * k, j) := by
      simp only [n77_ak7_NR, n77_ak7_ND]; ring
    change n77_ak7_eps6 (3 * k) * h (n77_ak7_NR (3 * k, j + 1)) *
        n77_ak7_f V u (n77_ak7_lR (3 * k, j + 1)) (n77_ak7_lRc (3 * k, j + 1)) =
      n77_ak7_chi (-2 * k) * h (n77_ak7_ND (-2 * k, j)) *
        n77_ak7_f V u (n77_ak7_lD (-2 * k, j)) (n77_ak7_lDc (-2 * k, j))
    rw [hN]
    linear_combination (h (n77_ak7_ND (-2 * k, j))) * e
  · change n77_ak7_eps6 (3 * k + 1) * _ * _ = 0
    rw [n77_ak7_eps6_zero, zero_mul, zero_mul]

lemma n77_ak7_summable_RN {V : ℝ} (hV : 0 < V) (u : ℝ) :
    Summable fun m ↦ (n77_ak7_NR m : ℝ) * n77_ak7_f V u (n77_ak7_lR m) (n77_ak7_lRc m) := by
  refine n77_ak7_maj_summable (u := u)
    (F := fun m v ↦ (n77_ak7_NR m : ℝ) * n77_ak7_f V v (n77_ak7_lR m) (n77_ak7_lRc m))
    (n77_ak7_maj (M := |u|) (H := 1) (κ := 1) (s₁ := 4) (s₂ := -2) (o₁ := -1) (o₂ := 1) hV
      one_pos (by norm_num) (by norm_num) (fun m ↦ ?_) (fun m ↦ ?_))
  · rw [← n77_ak7_lR_mul, abs_mul]
    nlinarith [abs_nonneg (n77_ak7_lR m), abs_nonneg (n77_ak7_lRc m), sq_abs (n77_ak7_lR m),
      sq_abs (n77_ak7_lRc m), sq_nonneg (|n77_ak7_lR m| - |n77_ak7_lRc m|)]
  · have e : n77_ak7_lR m ^ 2 + n77_ak7_lRc m ^ 2 =
        (4 * m.1 - 1) ^ 2 + 3 * (1 - 2 * (m.2 : ℝ)) ^ 2 := by
      rw [n77_ak7_lR, n77_ak7_lRc, div_pow, div_pow, n77_ak7_s2sq]
      linear_combination ((1 - 2 * (m.2 : ℝ)) ^ 2) * n77_ak7_s3
    rw [e]; nlinarith [sq_nonneg (1 - 2 * (m.2 : ℝ))]

lemma n77_ak7_QL (n : ℤ × ℤ) :
    Qf 3 4 (n77_ak7_a + ((n.1 : ℝ), (n.2 : ℝ))) = (n77_ak7_N0 n : ℝ) / 24 := by
  simp only [Qf, n77_ak7_a, n77_ak7_N0, Prod.fst_add, Prod.snd_add]; push_cast; ring

lemma n77_ak7_QR (m : ℤ × ℤ) :
    Qf 3 4 (((m.1 : ℝ) / 3, -(m.2 : ℝ) / 4) - n77_ak7_b) = (n77_ak7_NR m : ℝ) / 48 := by
  simp only [Qf, n77_ak7_b, n77_ak7_NR, Prod.fst_sub, Prod.snd_sub]; push_cast; ring

/-- **The Fricke law with the weight `N`.** -/
theorem n77_ak7_FrickeN {V : ℝ} (hV : 0 < V) (u : ℝ) :
    n77_ak7_Th0 (fun n ↦ (n : ℝ)) (1 / (2 * V)) u =
      -(√2 * V ^ 3) * n77_ak7_ThD (fun n ↦ (n : ℝ)) V u := by
  have hw : (0 : ℝ) < 1 / (2 * V) := by positivity
  have S := siegel_S_quad (P := 3) (P' := 4) (by norm_num) (by norm_num) (n77_ak7_cu u)
    (n77_ak7_cu_form u) n77_ak7_a n77_ak7_b (y := 2 * V) (by positivity)
  have hB : Bf 3 4 n77_ak7_a n77_ak7_b = 1 / 24 := by
    simp only [Bf, n77_ak7_a, n77_ak7_b]; norm_num
  rw [hB] at S
  simp only [n77_ak7_termL, n77_ak7_termR, n77_ak7_QL, n77_ak7_QR] at S
  simp only [n77_ak7_lR_exp] at S
  set FL := fun n : ℤ × ℤ ↦ n77_ak7_f (1 / (2 * V)) u (n77_ak7_l0 n) (n77_ak7_l0c n)
  set FR := fun m : ℤ × ℤ ↦ n77_ak7_f V u (n77_ak7_lR m) (n77_ak7_lRc m)
  set zL := fun n : ℤ × ℤ ↦ (((n77_ak7_N0 n : ℝ) / 24 : ℝ) : ℂ) * ((FL n : ℂ) *
    cexp (2 * π * I * (((1 + 6 * n.1 : ℝ) / 24 + n.2 / 2 : ℝ) : ℂ)))
  set zR := fun m : ℤ × ℤ ↦ (((n77_ak7_NR m : ℝ) / 48 : ℝ) : ℂ) * ((FR m : ℂ) *
    cexp (2 * π * I * (((4 * m.1 - 1) / 24 : ℝ) : ℂ)))
  set C := (2 * V) ^ 3 / √(3 * 4)
  set e12 := cexp (2 * π * I * ((1 / 12 : ℝ) : ℂ))
  set e24 := cexp (2 * π * I * ((1 / 24 : ℝ) : ℂ))
  have hS : ∑' n, zL n = -(C : ℂ) * e24 * ∑' m, zR m := by
    simp only [zL, zR, FL, FR, C, e24]
    convert S using 3
  have sL : Summable zL := by
    refine Summable.of_norm_bounded
      (((n77_ak7_summable0 n77_ak7_HW_id hw u).abs).div_const 24) fun n ↦ ?_
    simp only [zL]
    rw [norm_mul, n77_ak7_norm_ofReal_mul_cexp (n77_ak7_f_pos _ _ _ _).le, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_mul, n77_ak7_abs_phi0, abs_div,
      abs_of_pos (n77_ak7_f_pos _ _ _ _)]
    exact le_of_eq (by ring)
  have sR : Summable zR := by
    refine Summable.of_norm_bounded (((n77_ak7_summable_RN hV u).abs).div_const 48) fun m ↦ ?_
    simp only [zR]
    rw [norm_mul, n77_ak7_norm_ofReal_mul_cexp (n77_ak7_f_pos _ _ _ _).le, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (n77_ak7_f_pos _ _ _ _)]
    exact le_of_eq (by norm_num; ring)
  have eL : ∀ n, n77_ak7_phi0 n * (n77_ak7_N0 n : ℝ) * FL n =
      24 * ((√2 : ℂ) * (e12 * zL n)).re := by
    intro n
    have : (√2 : ℂ) * (e12 * zL n) =
        ((√2 * ((n77_ak7_N0 n : ℝ) / 24) * FL n : ℝ) : ℂ) * cexp (2 * π * I *
          ((1 / 12 + ((1 + 6 * n.1 : ℝ) / 24 + n.2 / 2) : ℝ) : ℂ)) := by
      simp only [zL, e12]
      rw [show 2 * (π : ℂ) * I * ((1 / 12 + ((1 + 6 * n.1 : ℝ) / 24 + n.2 / 2) : ℝ) : ℂ) =
        2 * π * I * ((1 / 12 : ℝ) : ℂ) + 2 * π * I * (((1 + 6 * n.1 : ℝ) / 24 + n.2 / 2 : ℝ) : ℂ)
        by push_cast; ring, Complex.exp_add]
      push_cast; ring
    rw [this, n77_ak7_re_mul_cexp,
      show 2 * π * (1 / 12 + ((1 + 6 * (n.1 : ℝ)) / 24 + n.2 / 2)) =
        π * (2 * ((n.1 + 2 * n.2 : ℤ) : ℝ) + 1) / 4 by push_cast; ring,
      n77_ak7_cos8, n77_ak7_chi_add_two_mul, n77_ak7_phi0]
    have := n77_ak7_s2sq
    linear_combination (-(FL n) * n77_ak7_chi n.1 * n77_ak7_par n.2 * (n77_ak7_N0 n : ℝ) / 2) *
      this
  have eR : ∀ m, -(√2 * V ^ 3) * (n77_ak7_eps6 m.1 * (n77_ak7_NR m : ℝ) * FR m) =
      24 * ((√2 : ℂ) * (e12 * (-(C : ℂ) * e24 * zR m))).re := by
    intro m
    have : (√2 : ℂ) * (e12 * (-(C : ℂ) * e24 * zR m)) =
        ((-(√2 * C * ((n77_ak7_NR m : ℝ) / 48)) * FR m : ℝ) : ℂ) * cexp (2 * π * I *
          ((1 / 12 + 1 / 24 + (4 * m.1 - 1) / 24 : ℝ) : ℂ)) := by
      simp only [zR, e12, e24]
      rw [show 2 * (π : ℂ) * I * ((1 / 12 + 1 / 24 + (4 * m.1 - 1) / 24 : ℝ) : ℂ) =
        2 * π * I * ((1 / 12 : ℝ) : ℂ) + 2 * π * I * ((1 / 24 : ℝ) : ℂ) +
          2 * π * I * (((4 * m.1 - 1) / 24 : ℝ) : ℂ) by push_cast; ring,
        Complex.exp_add, Complex.exp_add]
      push_cast; ring
    rw [this, n77_ak7_re_mul_cexp,
      show 2 * π * (1 / 12 + 1 / 24 + (4 * (m.1 : ℝ) - 1) / 24) =
        π * (2 * (m.1 : ℝ) + 1) / 6 by ring, n77_ak7_cos6]
    have h12 : √(3 * 4 : ℝ) = 2 * √3 := by
      rw [show (3 * 4 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    simp only [C]
    rw [h12]
    have h3 := n77_ak7_s3_pos.ne'
    field_simp
    ring
  have hL : HasSum (fun n ↦ n77_ak7_phi0 n * (fun n : ℤ ↦ (n : ℝ)) (n77_ak7_N0 n) * FL n)
      (24 * ((√2 : ℂ) * (e12 * ∑' n, zL n)).re) := by
    have := (((sL.hasSum.mul_left e12).mul_left (√2 : ℂ)).mapL Complex.reCLM).mul_left 24
    exact this.congr_fun fun n ↦ by rw [eL n]; rfl
  have hR : HasSum (fun m ↦ -(√2 * V ^ 3) * (n77_ak7_eps6 m.1 * (n77_ak7_NR m : ℝ) * FR m))
      (24 * ((√2 : ℂ) * (e12 * (-(C : ℂ) * e24 * ∑' m, zR m))).re) := by
    have := ((((sR.hasSum.mul_left (-(C : ℂ) * e24)).mul_left e12).mul_left
      (√2 : ℂ)).mapL Complex.reCLM).mul_left 24
    exact this.congr_fun fun m ↦ by rw [eR m]; rfl
  rw [hS] at hL
  rw [n77_ak7_Th0, hL.tsum_eq, ← hR.tsum_eq, tsum_mul_left,
    (n77_ak7_dual_eq_w n77_ak7_HW_id hV u).tsum_eq]

end MockTheta.N77
