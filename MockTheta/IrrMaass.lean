module

public import MockTheta.IrrPadeA
public import MockTheta.IrrMaassReal
public import MockTheta.IrrMaassSeries
public import MockTheta.IrrMaassWindow
public import MockTheta.IrrMaassDegree
import Mathlib.Tactic

/-!
# v239, Theorem 254: the `ℚ(√2)` Maass companions `W₂(1/b)` and `L(1/b)`

`Q = x²`, `a = −xˢ` (`s = 3` for `W₂`, `s = 4` for `L`), `k = M`, `x = 1/b`, `b ≥ 2`.
The common divisor is `g_M = g_M^{(0)} g_M^{(1)}` (`gT`): the window divisor `g0` (even
cyclotomic indices, Lemma P322 (b)) times the odd divisor `gM2 M M` (Lemma P321 (a)); they are
coprime over `ℚ`. With `D_s = 6M² + (s+2)M + (s−3)` (Lemma P322 (a)), `E_s = 6M² + (s+4)M + 1`,
`deg g_M/M² → C_tot = 7/3 − 134/(9π²)`, the criterion gives `μ ≤ 6/C_tot = 54π²/(21π² − 134)`.
-/

@[expose] public section

open Finset Polynomial Filter Topology Real

namespace MockTheta.V239

/-- A window divisor for the construction at `a = −qˢ`, `k = M`: monic, dividing `A_{M,M}` and
`B_{M,M}`, coprime to the odd divisor `g_M^{(1)}`, with `|log |G(x)|| ≤ 4M(1 + log M)` for
`|x| ≤ 1/2` and `deg G/M² → C₀`. Instances: `g_M^{(0)}` (v239 Theorem 254) and
`g_M^{(0,♯)}` (v240 Theorem 257). -/
structure WinDiv where
  G : ℕ → ℕ → ℤ[X]
  C0 : ℝ
  monic : ∀ s M, (G s M).Monic
  dvd : ∀ s M, (s = 3 ∨ s = 4) → G s M ∣ AA ((X : ℤ[X]) ^ 2) X (-(X ^ (s - 2))) M M ∧
    G s M ∣ BA ((X : ℤ[X]) ^ 2) X (-(X ^ (s - 2))) M M
  cop : ∀ s M, IsCoprime ((G s M).map (Int.castRingHom ℚ)) ((gM2 M M).map (Int.castRingHom ℚ))
  log_le : ∀ x : ℝ, |x| ≤ 1 / 2 → ∀ s M, (G s M).eval₂ (Int.castRingHom ℝ) x ≠ 0 ∧
    |log (abs ((G s M).eval₂ (Int.castRingHom ℝ) x))| ≤ 4 * M * (1 + log M)
  lim : ∀ s, (s = 3 ∨ s = 4) →
    Tendsto (fun M : ℕ ↦ ((G s M).natDegree : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 C0)
  C0_nonneg : 0 ≤ C0
  C0_lt : C0 < 5

variable (W : WinDiv)

/-- `g_M = G_M g_M^{(1)}`. -/
noncomputable def gT (s M : ℕ) : ℤ[X] := W.G s M * gM2 M M

lemma gT_monic (s M : ℕ) : (gT W s M).Monic := (W.monic s M).mul (gM2_monic M M)

lemma natDegree_gT (s M : ℕ) :
    (gT W s M).natDegree = (W.G s M).natDegree + (gM2 M M).natDegree :=
  (W.monic s M).natDegree_mul (gM2_monic M M)

/-- The coprimality in **Lemma P322 (b)** of v239: the window divisor `g_M^{(0)}` (even
cyclotomic indices) and the odd-index divisor `g_M^{(1)}` are coprime.

[formalises: v239 Lemma P322 (b)]

Over `ℚ` (Bézout); both are monic products of distinct cyclotomic polynomials, so this is the
paper's coprimality in `ℤ[q]` (no common factor). -/
theorem isCoprime_g0_gM2 (s M : ℕ) :
    IsCoprime ((g0 s M).map (Int.castRingHom ℚ)) ((gM2 M M).map (Int.castRingHom ℚ)) := by
  rw [g0, gM2, Polynomial.map_prod, Polynomial.map_prod]
  refine IsCoprime.prod_left fun p _ ↦ IsCoprime.prod_right fun d hd ↦ ?_
  simp only [Polynomial.map_pow, map_cyclotomic]
  refine (cyclotomic.isCoprime_rat ?_).pow
  intro h
  have hodd := (mem_filter.1 hd).2
  rw [← h] at hodd
  exact Nat.not_even_iff_odd.2 hodd (even_two_mul p)

/-- `g_M = G_M g_M^{(1)}` divides `A_{M,M}` and `B_{M,M}` (v239 Theorem 254, Step 2). -/
theorem gT_dvd_AA_BA {s M : ℕ} (hs : s = 3 ∨ s = 4) :
    gT W s M ∣ AA ((X : ℤ[X]) ^ 2) X (-(X ^ (s - 2))) M M ∧
      gT W s M ∣ BA ((X : ℤ[X]) ^ 2) X (-(X ^ (s - 2))) M M := by
  obtain ⟨h0A, h0B⟩ := W.dvd s M hs
  obtain ⟨h1A, h1B⟩ := gM2_dvd_AA_BA (show 2 ≤ s by omega) M
  have key : ∀ p : ℤ[X], W.G s M ∣ p → gM2 M M ∣ p → gT W s M ∣ p := fun p h0 h1 ↦ by
    rw [← map_dvd_map (Int.castRingHom ℚ) (RingHom.injective_int _) (gT_monic W s M), gT,
      Polynomial.map_mul]
    exact (W.cop s M).mul_dvd (Polynomial.map_dvd _ h0) (Polynomial.map_dvd _ h1)
  exact ⟨key _ h0A h1A, key _ h0B h1B⟩

/-- `|log |g_M(x)|| ≤ 8M(1 + log M)`. -/
lemma abs_log_gT_le {x : ℝ} (hx : |x| ≤ 1 / 2) (s M : ℕ) :
    (gT W s M).eval₂ (Int.castRingHom ℝ) x ≠ 0 ∧
      |log (abs ((gT W s M).eval₂ (Int.castRingHom ℝ) x))| ≤ 8 * M * (1 + log M) := by
  obtain ⟨h0, l0⟩ := W.log_le x hx s M
  obtain ⟨h1, l1⟩ := abs_log_gM2_le hx M M
  rw [gT, eval₂_mul]
  refine ⟨mul_ne_zero h0 h1, ?_⟩
  rw [abs_mul, log_mul (abs_ne_zero.2 h0) (abs_ne_zero.2 h1)]
  linarith [abs_add_le (log |(W.G s M).eval₂ (Int.castRingHom ℝ) x|)
    (log |(gM2 M M).eval₂ (Int.castRingHom ℝ) x|)]

/-- `D_s − deg g_M`. -/
noncomputable def DpA (s M : ℕ) : ℕ := Ds s M - (gT W s M).natDegree

/-- `c_M = 8M(1 + log M)`. -/
noncomputable def cT (M : ℕ) : ℝ := 8 * (M : ℝ) * (1 + log M)

/-- The per-`M` construction and bounds for `ξ = G_{−xˢ}(x; x²)`, `x = 1/b` (`b ≥ 2`,
`M ≥ 3`), given the degree bounds of Lemma P322 (a). -/
theorem perMA {b : ℤ} (hb : 2 ≤ b) {s M : ℕ} (hs : s = 3 ∨ s = 4) (hM : 3 ≤ M)
    (hdA : (AA ((X : ℤ[X]) ^ 2) X (-(X ^ (s - 2))) M M).natDegree ≤ Ds s M)
    (hdB : (BA ((X : ℤ[X]) ^ 2) X (-(X ^ (s - 2))) M M).natDegree ≤ Ds s M) : ∃ q p : ℤ,
    (q : ℝ) * GA ((b : ℝ)⁻¹ ^ 2) (-((b : ℝ)⁻¹ ^ s)) (b : ℝ)⁻¹ - p ≠ 0 ∧
    |(q : ℝ)| ≤ 4096 * (M + 1) * exp (DpA W s M * log |(b : ℝ)| + cT M) ∧
    |(q : ℝ) * GA ((b : ℝ)⁻¹ ^ 2) (-((b : ℝ)⁻¹ ^ s)) (b : ℝ)⁻¹ - p| ≤
      64 * exp (((DpA W s M : ℝ) - Es s M) * log |(b : ℝ)| + cT M) ∧
    exp (((DpA W s M : ℝ) - Es s M) * log |(b : ℝ)| - cT M) / 64 ≤
      |(q : ℝ) * GA ((b : ℝ)⁻¹ ^ 2) (-((b : ℝ)⁻¹ ^ s)) (b : ℝ)⁻¹ - p| := by
  have hb' : 2 ≤ |b| := hb.trans (le_abs_self b)
  set x : ℝ := (b : ℝ)⁻¹ with hxdef
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hx0 : 0 < x := inv_pos.2 (by linarith)
  have hx : x ≤ 1 / 2 := by rw [hxdef, one_div]; exact inv_anti₀ (by norm_num) hbR
  have hxa : |x| ≤ 1 / 2 := by rw [abs_of_pos hx0]; exact hx
  have hxabs : |x| = x := abs_of_pos hx0
  obtain ⟨⟨cA, hcA⟩, ⟨cB, hcB⟩⟩ := gT_dvd_AA_BA W (M := M) hs
  have hdeg : ∀ c P : ℤ[X], P = gT W s M * c → P.natDegree ≤ Ds s M →
      c.natDegree ≤ DpA W s M := by
    intro c P hP hPD
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · rw [hP, (gT_monic W s M).natDegree_mul' hc] at hPD
      unfold DpA; omega
  have hb0 : b ≠ 0 := by omega
  set ev : ℤ[X] →+* ℝ := eval₂RingHom (Int.castRingHom ℝ) x
  have hevX : ev X = x := by simp [ev]
  have hevb : ev (-(X ^ (s - 2))) = -(x ^ (s - 2)) := by rw [map_neg, map_pow, hevX]
  have hevX2 : ev (X ^ 2) = x ^ 2 := by rw [map_pow, hevX]
  obtain ⟨hgv0, hgvlog⟩ := abs_log_gT_le W hxa s M
  set gv := (gT W s M).eval₂ (Int.castRingHom ℝ) x
  have hgv : ev (gT W s M) = gv := rfl
  have hB : ev cB = BA (x ^ 2) x (-(x ^ (s - 2))) M M / gv := by
    have := congrArg ev hcB
    rw [map_BA, hevX2, hevX, hevb, map_mul, hgv] at this
    rw [this]; field_simp
  have hA : ev cA = AA (x ^ 2) x (-(x ^ (s - 2))) M M / gv := by
    have := congrArg ev hcA
    rw [map_AA, hevX2, hevX, hevb, map_mul, hgv] at this
    rw [this]; field_simp
  refine ⟨revInt cB (DpA W s M) b, revInt cA (DpA W s M) b, ?_⟩
  have hq : (revInt cB (DpA W s M) b : ℝ) =
      (b : ℝ) ^ DpA W s M * (BA (x ^ 2) x (-(x ^ (s - 2))) M M / gv) := by
    rw [revInt_cast (hdeg cB _ hcB hdB) hb0, ← hB]; rfl
  have hp : (revInt cA (DpA W s M) b : ℝ) =
      (b : ℝ) ^ DpA W s M * (AA (x ^ 2) x (-(x ^ (s - 2))) M M / gv) := by
    rw [revInt_cast (hdeg cA _ hcA hdA) hb0, ← hA]; rfl
  set WR := WA (x ^ 2) x (-(x ^ (s - 2))) M * RA (x ^ 2) (-(x ^ s)) M (x * (x ^ 2) ^ M)
  obtain ⟨hWR1, hWR2⟩ := WA_RA_bounds hx0 hx hs (M := M) (by omega)
    (fun Q b' M' m hm ↦ rA_eq Q b' hm)
  have hL : (revInt cB (DpA W s M) b : ℝ) * GA (x ^ 2) (-(x ^ s)) x - revInt cA (DpA W s M) b =
      (b : ℝ) ^ DpA W s M * WR / gv := by
    have h := BA_xi_sub_AA hx0 hx (show 3 ≤ s by omega) M M
    rw [hq, hp, show WR = _ from h.symm]; ring
  have hgabs : 0 < |gv| := abs_pos.2 hgv0
  have hc : cT M = 8 * M * (1 + log M) := rfl
  have hgl : exp (-cT M) ≤ |gv| := by
    rw [← Real.exp_log hgabs, Real.exp_le_exp, hc]; linarith [neg_abs_le (log |gv|)]
  have hgi : 1 / |gv| ≤ exp (cT M) := by
    have := one_div_le_one_div_of_le (Real.exp_pos _) hgl
    rwa [one_div (exp _), Real.exp_neg, inv_inv] at this
  have hbD := pow_b_eq hb' (DpA W s M)
  have hxE := pow_x_eq hb' (Es s M)
  rw [← hxdef, hxabs] at hxE
  have hWRpos : 0 < |WR| := lt_of_lt_of_le (by positivity) hWR1
  have hLabs : |(revInt cB (DpA W s M) b : ℝ) * GA (x ^ 2) (-(x ^ s)) x - revInt cA (DpA W s M) b| =
      |(b : ℝ)| ^ DpA W s M * |WR| / |gv| := by
    rw [hL, abs_div, abs_mul, abs_pow]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0
    have := congrArg abs h0
    rw [hLabs, abs_zero] at this
    have : 0 < |(b : ℝ)| ^ DpA W s M * |WR| / |gv| := by
      have := absb_pos hb'; positivity
    linarith
  · rw [hq, abs_mul, abs_div, abs_pow]
    have h1 := abs_BA_le hx0 hx hs (M := M)
    calc |(b : ℝ)| ^ DpA W s M * (|BA (x ^ 2) x (-(x ^ (s - 2))) M M| / |gv|) =
          |(b : ℝ)| ^ DpA W s M * |BA (x ^ 2) x (-(x ^ (s - 2))) M M| * (1 / |gv|) := by ring
      _ ≤ |(b : ℝ)| ^ DpA W s M * (4096 * (M + 1)) * exp (cT M) := by gcongr
      _ = 4096 * (M + 1) * exp (DpA W s M * log |(b : ℝ)| + cT M) := by
          rw [hbD, Real.exp_add]; ring
  · rw [hLabs]
    calc |(b : ℝ)| ^ DpA W s M * |WR| / |gv| = |(b : ℝ)| ^ DpA W s M * |WR| * (1 / |gv|) := by ring
      _ ≤ |(b : ℝ)| ^ DpA W s M * (64 * x ^ Es s M) * exp (cT M) := by gcongr
      _ = 64 * exp (((DpA W s M : ℝ) - Es s M) * log |(b : ℝ)| + cT M) := by
          rw [hbD, hxE]
          have : ((DpA W s M : ℝ) - Es s M) * log |(b : ℝ)| + cT M =
              DpA W s M * log |(b : ℝ)| + -(Es s M * log |(b : ℝ)|) + cT M := by ring
          rw [this, Real.exp_add, Real.exp_add]; ring
  · rw [hLabs, le_div_iff₀ hgabs]
    calc exp (((DpA W s M : ℝ) - Es s M) * log |(b : ℝ)| - cT M) / 64 * |gv|
        ≤ exp (((DpA W s M : ℝ) - Es s M) * log |(b : ℝ)| - cT M) / 64 * exp (cT M) := by
          gcongr
          rw [← Real.exp_log hgabs, Real.exp_le_exp, hc]; exact (le_abs_self _).trans hgvlog
      _ = |(b : ℝ)| ^ DpA W s M * (x ^ Es s M / 64) := by
          rw [hbD, hxE, mul_div_assoc', ← Real.exp_add]
          rw [div_mul_eq_mul_div, ← Real.exp_add]; ring_nf
      _ ≤ |(b : ℝ)| ^ DpA W s M * |WR| := by gcongr

/-! ### Asymptotics -/

/-- `C_tot = C₀ + 1 − 6/π²`. -/
noncomputable def Ctot : ℝ := W.C0 + (1 - 6 / π ^ 2)

lemma Ctot_pos : 0 < Ctot W := by
  have : 6 / π ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith [pi_gt_three]
  unfold Ctot; linarith [W.C0_nonneg]

lemma Ctot_lt : Ctot W < 6 := by
  have : 0 < 6 / π ^ 2 := by positivity
  unfold Ctot; linarith [W.C0_lt]

lemma tendsto_gT {s : ℕ} (hs : s = 3 ∨ s = 4) :
    Tendsto (fun M : ℕ ↦ ((gT W s M).natDegree : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 (Ctot W)) := by
  have h := (W.lim s hs).add tendsto_gM2M
  refine h.congr fun M ↦ ?_
  rw [natDegree_gT]; push_cast; ring

lemma tendsto_Ds (s : ℕ) :
    Tendsto (fun M : ℕ ↦ (Ds s M : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 6) := by
  have hs := tendsto_inv_M
  have hlim := ((tendsto_const_nhds (x := (6 : ℝ))).add (hs.const_mul ((s : ℝ) + 2))).add
    ((hs.pow 2).const_mul ((s - 3 : ℕ) : ℝ))
  rw [mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [Ds]; push_cast
  field_simp

lemma tendsto_EsDs (s : ℕ) :
    Tendsto (fun M : ℕ ↦ ((Es s M : ℝ) - Ds s M) / (M : ℝ) ^ 2) atTop (𝓝 0) := by
  have hs := tendsto_inv_M
  have hlim := (hs.const_mul 2).add ((hs.pow 2).const_mul (1 - ((s - 3 : ℕ) : ℝ)))
  rw [mul_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [Es, Ds]; push_cast
  field_simp
  ring

lemma DpA_real {s : ℕ} (hs : s = 3 ∨ s = 4) :
    ∀ᶠ M : ℕ in atTop, (DpA W s M : ℝ) = Ds s M - (gT W s M).natDegree := by
  have hC := Ctot_lt W
  filter_upwards [(tendsto_gT W hs).eventually (gt_mem_nhds hC), eventually_gt_atTop 0]
    with M h hM
  have hM' : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have h1 : ((gT W s M).natDegree : ℝ) ≤ Ds s M := by
    rw [div_lt_iff₀ hM'] at h
    have : (6 : ℝ) * (M : ℝ) ^ 2 ≤ Ds s M := by
      rw [Ds]; push_cast; nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    linarith
  have h1' : (gT W s M).natDegree ≤ Ds s M := by exact_mod_cast h1
  rw [DpA, Nat.cast_sub h1']

lemma tendsto_DpA {s : ℕ} (hs : s = 3 ∨ s = 4) :
    Tendsto (fun M : ℕ ↦ (DpA W s M : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 (6 - Ctot W)) := by
  refine ((tendsto_Ds s).sub (tendsto_gT W hs)).congr' ?_
  filter_upwards [DpA_real W hs] with M hM
  rw [hM]; ring

lemma tendsto_DpAE {s : ℕ} (hs : s = 3 ∨ s = 4) :
    Tendsto (fun M : ℕ ↦ ((DpA W s M : ℝ) - Es s M) / (M : ℝ) ^ 2) atTop (𝓝 (-Ctot W)) := by
  have h := ((tendsto_EsDs s).add (tendsto_gT W hs)).neg
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [DpA_real W hs] with M hM
  rw [hM]; ring

/-- The error term `2 errM2 B M + c/M² → 0`. -/
noncomputable def errT (B c : ℝ) (M : ℕ) : ℝ := 2 * errM2 B M + c / (M : ℝ) ^ 2

lemma tendsto_errT (B c : ℝ) : Tendsto (fun M ↦ errT B c M) atTop (𝓝 0) := by
  have h := ((tendsto_errM2 B).const_mul 2).add ((tendsto_inv_M.pow 2).const_mul c)
  rw [mul_zero, zero_pow two_ne_zero, mul_zero, add_zero] at h
  refine h.congr fun M ↦ ?_
  rw [errT]; ring

/-! ### The theorem -/

/-- From the construction for `ξ_s = G_{−xˢ}(x; x²)` to any `ξ'` with `u ξ' = v ξ_s`
(`u, v ∈ ℤ ∖ {0}`): irrationality and `μ(ξ') ≤ 54π²/(21π² − 134)`. -/
theorem irr_of_GA {b : ℤ} (hb : 2 ≤ b) {s : ℕ} (hs : s = 3 ∨ s = 4)
    (hdA : ∀ M, (AA ((X : ℤ[X]) ^ 2) X (-(X ^ (s - 2))) M M).natDegree ≤ Ds s M)
    (hdB : ∀ M, (BA ((X : ℤ[X]) ^ 2) X (-(X ^ (s - 2))) M M).natDegree ≤ Ds s M)
    {ξ' : ℝ} (u v : ℤ) (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : (u : ℝ) * ξ' = v * GA ((b : ℝ)⁻¹ ^ 2) (-((b : ℝ)⁻¹ ^ s)) (b : ℝ)⁻¹) :
    Irrational ξ' ∧ IrrExpLe ξ' (6 / Ctot W) := by
  set x : ℝ := (b : ℝ)⁻¹ with hxdef
  set B : ℝ := |(b : ℝ)| with hBdef
  have hb' : 2 ≤ |b| := hb.trans (le_abs_self b)
  have hBpos : 0 < B := absb_pos hb'
  have hB2 : 2 ≤ B := by rw [hBdef, ← Int.cast_abs]; exact_mod_cast hb'
  have hlogb : 0 < log B := log_pos (by linarith)
  set ξ := GA (x ^ 2) (-(x ^ s)) x
  have hU : (1 : ℝ) ≤ |(u : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hu
  have hV : (1 : ℝ) ≤ |(v : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hv
  set c : ℝ := log |(u : ℝ)| + log |(v : ℝ)|
  have hlu : 0 ≤ log |(u : ℝ)| := log_nonneg hU
  have hlv : 0 ≤ log |(v : ℝ)| := log_nonneg hV
  classical
  set qS : ℕ → ℤ := fun M ↦ if h : 3 ≤ M then (perMA W hb hs h (hdA M) (hdB M)).choose else 0
  set pS : ℕ → ℤ := fun M ↦
    if h : 3 ≤ M then (perMA W hb hs h (hdA M) (hdB M)).choose_spec.choose else 0
  have hspec : ∀ M (h : 3 ≤ M), (qS M : ℝ) * ξ - pS M ≠ 0 ∧
      |(qS M : ℝ)| ≤ 4096 * (M + 1) * exp (DpA W s M * log B + cT M) ∧
      |(qS M : ℝ) * ξ - pS M| ≤ 64 * exp (((DpA W s M : ℝ) - Es s M) * log B + cT M) ∧
      exp (((DpA W s M : ℝ) - Es s M) * log B - cT M) / 64 ≤ |(qS M : ℝ) * ξ - pS M| := by
    intro M h
    simp only [qS, pS, h, ↓reduceDIte]
    exact (perMA W hb hs h (hdA M) (hdB M)).choose_spec.choose_spec
  set Q' : ℕ → ℤ := fun M ↦ u * qS M
  set P' : ℕ → ℤ := fun M ↦ v * pS M
  have hLeq : ∀ M, (Q' M : ℝ) * ξ' - P' M = v * ((qS M : ℝ) * ξ - pS M) := by
    intro M; simp only [Q', P']; push_cast
    linear_combination (qS M : ℝ) * huv
  set α : ℝ := 6 - Ctot W
  set β : ℝ := Ctot W
  have hα : 0 ≤ α := by simp only [α]; linarith [Ctot_lt W]
  have hβ : 0 < β := Ctot_pos W
  have hμ : 1 + α / β = 6 / Ctot W := by
    rw [eq_div_iff hβ.ne', add_mul, div_mul_cancel₀ _ hβ.ne']; simp only [α, β]; ring
  rw [← hμ]
  set a : ℕ → ℝ := fun M ↦ (M : ℝ) ^ 2 * log B
  have ha : Tendsto a atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp
      tendsto_natCast_atTop_atTop).atTop_mul_const hlogb
  have hapos : ∀ M, 3 ≤ M → 0 < a M := fun M hM ↦ by
    have : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
    simp only [a]; positivity
  have hmul : ∀ M, 3 ≤ M → ∀ w e : ℝ,
      a M * (w / (M : ℝ) ^ 2 + e / log B) = w * log B + e * (M : ℝ) ^ 2 := by
    intro M hM w e
    have : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    simp only [a]; field_simp
  have herr := tendsto_errT B c
  have hM2 : ∀ M : ℕ, 3 ≤ M → (M : ℝ) ^ 2 ≠ 0 := fun M hM ↦ by
    have : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
    positivity
  -- `errT · M²` dominates all the logarithmic losses
  have hdom : ∀ M : ℕ, 3 ≤ M → cT M + log (4096 * ((M : ℝ) + 1)) + log 64 + log B + c ≤
      errT B c M * (M : ℝ) ^ 2 := by
    intro M hM
    rw [errT, add_mul, mul_assoc, errM2, div_mul_cancel₀ _ (hM2 M hM),
      div_mul_cancel₀ _ (hM2 M hM)]
    have hM1 : (1 : ℝ) ≤ M + 1 := by have := (M.cast_nonneg : (0 : ℝ) ≤ M); linarith
    have e1 : log (4096 * ((M : ℝ) + 1)) ≤ 2 * log (1024 * ((M : ℝ) + 1)) := by
      rw [← log_rpow (by positivity)]
      refine log_le_log (by positivity) ?_
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith
    have e2 : log (64 : ℝ) ≤ 2 * log 32 := by
      rw [← log_rpow (by norm_num)]; refine log_le_log (by norm_num) ?_; norm_num
    have e3 : cT M = 2 * cM2 M := by rw [cT, cM2]; ring
    linarith
  refine criterion (P := P') (Q := Q') ha hα hβ ?_ ?_ ?_ ?_ ?_
  · intro ε hε
    have h1 : Tendsto (fun M : ℕ ↦ (1 + 1 / (M : ℝ)) ^ 2) atTop (𝓝 ((1 + 0) ^ 2)) :=
      (tendsto_const_nhds.add tendsto_inv_M).pow 2
    rw [add_zero, one_pow] at h1
    filter_upwards [h1.eventually (gt_mem_nhds (show (1 : ℝ) < 1 + ε by linarith)),
      eventually_ge_atTop 1] with M h hM
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    simp only [a]; push_cast
    have e : ((M : ℝ) + 1) ^ 2 = (1 + 1 / (M : ℝ)) ^ 2 * (M : ℝ) ^ 2 := by field_simp
    rw [e]
    have : 0 < (M : ℝ) ^ 2 * log B := by positivity
    nlinarith
  · filter_upwards [eventually_ge_atTop 3] with M hM
    rw [hLeq]
    exact mul_ne_zero (by exact_mod_cast hv) (hspec M hM).1
  · intro ε hε
    have hlim : Tendsto (fun M ↦ (DpA W s M : ℝ) / (M : ℝ) ^ 2 + errT B c M / log B) atTop
        (𝓝 (α + 0 / log B)) := (tendsto_DpA W hs).add (herr.div_const _)
    rw [zero_div, add_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds (show α < α + ε by linarith)),
      eventually_ge_atTop 3] with M h hM
    obtain ⟨-, hq, -, -⟩ := hspec M hM
    have hkey := hmul M hM (DpA W s M) (errT B c M)
    have hle : (DpA W s M : ℝ) * log B + errT B c M * (M : ℝ) ^ 2 ≤ (α + ε) * a M := by
      rw [← hkey, mul_comm]; exact mul_le_mul_of_nonneg_right h.le (hapos M hM).le
    have hd := hdom M hM
    calc |(Q' M : ℝ)| = |(u : ℝ)| * |(qS M : ℝ)| := by simp only [Q']; push_cast; rw [abs_mul]
      _ ≤ |(u : ℝ)| * (4096 * (M + 1) * exp (DpA W s M * log B + cT M)) := by gcongr
      _ = exp (log |(u : ℝ)| + log (4096 * (M + 1)) + (DpA W s M * log B + cT M)) := by
          simp only [Real.exp_add]
          rw [Real.exp_log (by positivity), Real.exp_log (by positivity)]
          ring
      _ ≤ exp ((DpA W s M : ℝ) * log B + errT B c M * (M : ℝ) ^ 2) := by
          rw [Real.exp_le_exp]
          have : 0 ≤ log (64 : ℝ) := log_nonneg (by norm_num)
          linarith
      _ ≤ exp ((α + ε) * a M) := Real.exp_le_exp.2 hle
  · intro ε hε
    have hlim : Tendsto (fun M ↦ ((DpA W s M : ℝ) - Es s M) / (M : ℝ) ^ 2 + errT B c M / log B)
        atTop (𝓝 (-β + 0 / log B)) := (tendsto_DpAE W hs).add (herr.div_const _)
    rw [zero_div, add_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds (show -β < -(β - ε) by linarith)),
      eventually_ge_atTop 3] with M h hM
    obtain ⟨-, -, hLu, -⟩ := hspec M hM
    have hkey := hmul M hM ((DpA W s M : ℝ) - Es s M) (errT B c M)
    have hle : ((DpA W s M : ℝ) - Es s M) * log B + errT B c M * (M : ℝ) ^ 2 ≤
        -((β - ε) * a M) := by
      rw [← hkey, neg_mul_eq_neg_mul, mul_comm (-(β - ε))]
      exact mul_le_mul_of_nonneg_left h.le (hapos M hM).le
    have hd := hdom M hM
    have hl4 : 0 ≤ log (4096 * ((M : ℝ) + 1)) := log_nonneg (by
      have : (0 : ℝ) ≤ M := M.cast_nonneg
      linarith)
    rw [hLeq, abs_mul]
    calc |(v : ℝ)| * |(qS M : ℝ) * ξ - pS M|
        ≤ |(v : ℝ)| * (64 * exp (((DpA W s M : ℝ) - Es s M) * log B + cT M)) := by gcongr
      _ = exp (log |(v : ℝ)| + log 64 + (((DpA W s M : ℝ) - Es s M) * log B + cT M)) := by
          simp only [Real.exp_add]
          rw [Real.exp_log (by positivity), Real.exp_log (by norm_num)]
          ring
      _ ≤ exp (((DpA W s M : ℝ) - Es s M) * log B + errT B c M * (M : ℝ) ^ 2) := by
          rw [Real.exp_le_exp]; linarith
      _ ≤ exp (-((β - ε) * a M)) := Real.exp_le_exp.2 hle
  · intro ε hε
    have hlim : Tendsto (fun M ↦ ((DpA W s M : ℝ) - Es s M) / (M : ℝ) ^ 2 + -errT B c M / log B)
        atTop (𝓝 (-β + -0 / log B)) := (tendsto_DpAE W hs).add (herr.neg.div_const _)
    rw [neg_zero, zero_div, add_zero] at hlim
    filter_upwards [hlim.eventually (lt_mem_nhds (show -(β + ε) < -β by linarith)),
      eventually_ge_atTop 3] with M h hM
    obtain ⟨-, -, -, hLl⟩ := hspec M hM
    have hkey := hmul M hM ((DpA W s M : ℝ) - Es s M) (-errT B c M)
    have hle : -((β + ε) * a M) ≤
        ((DpA W s M : ℝ) - Es s M) * log B + -errT B c M * (M : ℝ) ^ 2 := by
      rw [← hkey, neg_mul_eq_neg_mul, mul_comm (-(β + ε))]
      exact mul_le_mul_of_nonneg_left h.le (hapos M hM).le
    have hd := hdom M hM
    have hl4 : 0 ≤ log (4096 * ((M : ℝ) + 1)) := log_nonneg (by
      have : (0 : ℝ) ≤ M := M.cast_nonneg
      linarith)
    rw [hLeq, abs_mul]
    refine le_trans ?_ (le_trans hLl (le_mul_of_one_le_left (abs_nonneg _) hV))
    calc exp (-((β + ε) * a M))
        ≤ exp (((DpA W s M : ℝ) - Es s M) * log B + -errT B c M * (M : ℝ) ^ 2) :=
          Real.exp_le_exp.2 hle
      _ ≤ exp (-log 64 + (((DpA W s M : ℝ) - Es s M) * log B - cT M)) := by
          rw [Real.exp_le_exp]; linarith
      _ = exp (((DpA W s M : ℝ) - Es s M) * log B - cT M) / 64 := by
          rw [Real.exp_add (-log 64), Real.exp_neg, Real.exp_log (by norm_num)]; ring

/-- `W₂(1/b)` and `L(1/b)` (`b ≥ 2`) are irrational with `μ ≤ 6/C_tot`, for any window divisor
`W` (with the degree bounds of Lemma P322 (a)). -/
theorem irr_maass (W : WinDiv) {b : ℤ} (hb : 2 ≤ b) :
    (Irrational (W2s (b : ℝ)⁻¹) ∧ IrrExpLe (W2s (b : ℝ)⁻¹) (6 / Ctot W)) ∧
    (Irrational (Ls (b : ℝ)⁻¹) ∧ IrrExpLe (Ls (b : ℝ)⁻¹) (6 / Ctot W)) := by
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hx0 : 0 < (b : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have hx : (b : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hbR
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  constructor
  · refine irr_of_GA W hb (Or.inl rfl) (fun _ ↦ natDegree_AA_le (Or.inl rfl))
      (fun _ ↦ natDegree_BA_le (Or.inl rfl)) (b + 1) (-2) (by omega) (by norm_num) ?_
    rw [W2s_eq hx0 hx]
    have : (1 : ℝ) + (b : ℝ)⁻¹ ≠ 0 := by positivity
    push_cast
    field_simp
  · refine irr_of_GA W hb (Or.inr rfl) (fun _ ↦ natDegree_AA_le (Or.inr rfl))
      (fun _ ↦ natDegree_BA_le (Or.inr rfl)) (b ^ 2 + 1) b (by positivity) (by omega) ?_
    rw [Ls_eq hx0 hx]
    have : (1 : ℝ) + (b : ℝ)⁻¹ ^ 2 ≠ 0 := by positivity
    push_cast
    field_simp

/-- The window divisor `g_M^{(0)}` of v239 Lemma P322 (b), `C₀ = 4/3 − 80/(9π²)`. -/
noncomputable def W254 : WinDiv where
  G := g0
  C0 := 4 / 3 - 80 / (9 * π ^ 2)
  monic := g0_monic
  dvd := fun _ _ hs ↦ g0_dvd_AA_BA hs
  cop := isCoprime_g0_gM2
  log_le := fun _ hx s M ↦ abs_log_g0_le hx s M
  lim := fun _ hs ↦ tendsto_g0 hs
  C0_nonneg := by
    have : 80 / (9 * π ^ 2) ≤ 4 / 3 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [pi_gt_three]
    linarith
  C0_lt := by have : 0 < 80 / (9 * π ^ 2) := by positivity
              linarith

/-- **Theorem 254** of v239: for every integer `b ≥ 2`, the `ℚ(√2)` Maass companions
`W₂(1/b) = Σ_{n ≥ 1} (−1; q²)_n (−q)ⁿ/(q; q²)_n` and
`L(1/b) = Σ_{n ≥ 0} (q²; q²)_n q^{n+1}/(−q²; q²)_{n+1}` (`q = 1/b`) are irrational, with
irrationality exponent at most `54π²/(21π² − 134) = 7.2747…`.

[formalises: v239 Theorem 254]

Both are rational multiples of `ξ_s = G_{−qˢ}(q; q²)` (`s = 3`, `4`; Fine's transformation,
`W2s_eq`, `Ls_eq`), and the Padé construction at `a = −qˢ`, `k = M` with the divisor
`g_M = g_M^{(0)} g_M^{(1)}` gives `α = 6 − C_tot`, `β = C_tot = 7/3 − 134/(9π²)`. -/
theorem theorem254 {b : ℤ} (hb : 2 ≤ b) :
    (Irrational (W2s (b : ℝ)⁻¹) ∧
      IrrExpLe (W2s (b : ℝ)⁻¹) (54 * π ^ 2 / (21 * π ^ 2 - 134))) ∧
    (Irrational (Ls (b : ℝ)⁻¹) ∧
      IrrExpLe (Ls (b : ℝ)⁻¹) (54 * π ^ 2 / (21 * π ^ 2 - 134))) := by
  have e : 6 / Ctot W254 = 54 * π ^ 2 / (21 * π ^ 2 - 134) := by
    have h1 : 21 * π ^ 2 - 134 ≠ 0 := by nlinarith [pi_gt_three]
    have hC : Ctot W254 = (21 * π ^ 2 - 134) / (9 * π ^ 2) := by
      simp only [Ctot, W254]; field_simp; ring
    rw [hC]; field_simp; ring
  rw [← e]; exact irr_maass W254 hb
end MockTheta.V239
