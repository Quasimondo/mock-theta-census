module

public import MockTheta.Dilog
public import MockTheta.N77QRMid
public import QSeries.Ball.Dilog
public import QSeries.Ball.SqrtLog
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Balls of `Φ(t) = Li₂(e^{−t}) − π²/6` and of `log(1 − e^{−t})` at rational `t > 0`

`n77_qr_phiLogB p q` computes balls (`QSeries.Ball`, scale `2⁶⁴`) of `Φ(t)` (`qdPhi`) and of
`qdLog t = log(1 − e^{−t})` at `t = p/q`, sound by `n77_qr_mem_phiLogB`:

* `t ≥ 24`: `Φ(t) + π²/6 ∈ [0, 2^{−33}]` and `qdLog t ∈ [−2^{−33}, 0]`;
* `7/10 ≤ t < 24`: `x = e^{−t} = (e^{−t/64})^{64}`, `Φ(t) = Li₂(x) − π²/6` and
  `qdLog t = −Σ x^j/j`, the series with geometric tails (`QSeries.Ball.serB`, `x < 1/2`; the
  tails are `≲ 10^{−13}`);
* `t < 7/10`: `y = 1 − e^{−t} < 0.51`, `Φ(t) = t·log y − Li₂(y)` (the reflection formula,
  `MockTheta.V189.Li2R_reflection`) and `log y = log t + log(y/t)` with
  `log t = −j·log 2 + log(2^j t)`, `2^j t ∈ [2/3, 4/3)`, and `y/t ∈ (0.71, 1]`: three logarithm
  series with geometric tails.
-/

@[expose] public section

open Real QSeries.Ball QSeries.Ball.CBall QSeries.Analytic

noncomputable section

namespace MockTheta.N77

/-! ## Identities -/

lemma n77_qr_phi_li2 {t : ℝ} (ht : 0 ≤ t) : qdPhi t = V189.Li2R (exp (-t)) - π ^ 2 / 6 := by
  have hx0 : 0 ≤ exp (-t) := (exp_pos _).le
  have hx1 : exp (-t) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have hs1 : HasSum (fun r : ℕ ↦ exp (-t) ^ (r + 1) / ((r : ℝ) + 1) ^ 2)
      (V189.Li2R (exp (-t))) := by
    refine (summable_inv_succ_sq.of_nonneg_of_le (fun r ↦ by positivity) (fun r ↦ ?_)).hasSum
    exact div_le_div_of_nonneg_right (pow_le_one₀ hx0 hx1) (by positivity)
  have h := hasSum_inv_succ_sq.sub hs1
  have e : (fun r : ℕ ↦ 1 / ((r : ℝ) + 1) ^ 2 - exp (-t) ^ (r + 1) / ((r : ℝ) + 1) ^ 2) =
      fun r : ℕ ↦ (1 - exp (-(((r : ℝ) + 1) * t))) / ((r : ℝ) + 1) ^ 2 := by
    funext r
    have : exp (-t) ^ (r + 1) = exp (-(((r : ℝ) + 1) * t)) := by
      rw [← exp_nat_mul]; congr 1; push_cast; ring
    rw [this]; ring
  rw [e] at h
  rw [qdPhi, h.tsum_eq]; ring

lemma n77_qr_phi_reflect {t : ℝ} (ht : 0 < t) :
    qdPhi t = t * qdLog t - V189.Li2R (1 - exp (-t)) := by
  have h := V189.Li2R_reflection (x := exp (-t)) (exp_pos _) (exp_lt_one_iff.2 (by linarith))
  rw [log_exp] at h
  rw [n77_qr_phi_li2 ht.le, qdLog]
  linear_combination h

lemma n77_qr_polylog2_ofReal (x : ℝ) : polylogSeries 2 (x : ℂ) = (V189.Li2R x : ℂ) := by
  unfold polylogSeries V189.Li2R
  rw [Complex.ofReal_tsum]
  congr 1; funext j; push_cast; rfl

lemma n77_qr_neglog_ofReal {x : ℝ} (hx : x ≤ 1) :
    -Complex.log (1 - (x : ℂ)) = ((-Real.log (1 - x) : ℝ) : ℂ) := by
  have : (1 : ℂ) - x = ((1 - x : ℝ) : ℂ) := by push_cast; ring
  rw [this, ← Complex.ofReal_log (by linarith)]; push_cast; ring

lemma n77_qr_exp24 : exp (-24 : ℝ) ≤ 1 / 2 ^ 34 := by
  rw [exp_neg, one_div, inv_le_inv₀ (exp_pos _) (by positivity)]
  have h := exp_one_gt_d9
  have e : exp 24 = exp 1 ^ 24 := by rw [← exp_nat_mul]; norm_num
  rw [e]
  calc (2 : ℝ) ^ 34 ≤ 2.7182818283 ^ 24 := by norm_num
    _ ≤ exp 1 ^ 24 := pow_le_pow_left₀ (by norm_num) h.le 24

lemma n77_qr_x_small {t : ℝ} (ht : 24 ≤ t) : exp (-t) ≤ 1 / 2 ^ 34 :=
  (exp_le_exp.2 (by linarith)).trans n77_qr_exp24

lemma n77_qr_phi_large {t : ℝ} (ht : 24 ≤ t) :
    0 ≤ qdPhi t + π ^ 2 / 6 ∧ qdPhi t + π ^ 2 / 6 ≤ 1 / 2 ^ 33 := by
  rw [n77_qr_phi_li2 (by linarith), sub_add_cancel]
  set x := exp (-t)
  have hx0 : 0 ≤ x := (exp_pos _).le
  have hx := n77_qr_x_small ht
  have hx1 : x < 1 := by have : (1 : ℝ) / 2 ^ 34 < 1 := by norm_num
                         linarith
  constructor
  · exact tsum_nonneg fun r ↦ by positivity
  have hs1 : HasSum (fun r : ℕ ↦ x ^ (r + 1) / ((r : ℝ) + 1) ^ 2) (V189.Li2R x) := by
    refine (summable_inv_succ_sq.of_nonneg_of_le (fun r ↦ by positivity) (fun r ↦ ?_)).hasSum
    exact div_le_div_of_nonneg_right (pow_le_one₀ hx0 hx1.le) (by positivity)
  have hg := (hasSum_geometric_of_lt_one hx0 hx1).mul_left x
  have hle := hasSum_le (fun r ↦ by
    rw [← pow_succ']
    exact div_le_self (by positivity) (one_le_pow₀ (by
      have := (Nat.cast_nonneg r : (0 : ℝ) ≤ r); linarith))) hs1 hg
  have h2 : x * (1 - x)⁻¹ ≤ 2 * x := by
    rw [mul_comm, inv_mul_le_iff₀ (by linarith)]
    have : x ≤ 1 / 2 := hx.trans (by norm_num)
    nlinarith
  calc V189.Li2R x ≤ 2 * x := hle.trans h2
    _ ≤ 2 * (1 / 2 ^ 34) := by gcongr
    _ = 1 / 2 ^ 33 := by norm_num

lemma n77_qr_log_large {t : ℝ} (ht : 24 ≤ t) : -(1 / 2 ^ 33) ≤ qdLog t ∧ qdLog t ≤ 0 := by
  unfold qdLog
  set x := exp (-t)
  have hx0 : 0 < x := exp_pos _
  have hx := n77_qr_x_small ht
  have hx2 : x ≤ 1 / 2 := hx.trans (by norm_num)
  constructor
  · have h := one_sub_inv_le_log_of_pos (x := 1 - x) (by linarith)
    have h2 : -(2 * x) ≤ 1 - (1 - x)⁻¹ := by
      have : (1 - x)⁻¹ ≤ 1 + 2 * x := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
      linarith
    have : 2 * x ≤ 1 / 2 ^ 33 := by
      calc 2 * x ≤ 2 * (1 / 2 ^ 34) := by gcongr
        _ = 1 / 2 ^ 33 := by norm_num
    linarith
  · exact log_nonpos (by linarith) (by linarith)

/-! ## Balls -/

lemma n77_qr_mem_congr {z w : ℂ} {B : CBall} (h : Mem z B) (e : z = w) : Mem w B := e ▸ h

/-- `e^z` for `‖z‖ ≤ 1/2` on the ball: 20 terms of the series. -/
def n77_qr_expB20 (x : CBall) : Option CBall :=
  if 2 * (nab x.re + nab x.im + x.rad) ≤ S then
    some ⟨(expT x 20).2.re, (expT x 20).2.im, (expT x 20).2.rad + 1⟩
  else none

lemma n77_qr_mem_expB20 {z : ℂ} {x y : CBall} (hz : Mem z x) (h : n77_qr_expB20 x = some y) :
    Mem (Complex.exp z) y := by
  unfold n77_qr_expB20 at h
  split_ifs at h with hc
  cases h
  have hS := S_pos
  have rx := rad_nonneg hz
  have hn : ‖z‖ ≤ 1 / 2 := by
    have e1 := norm_c_le x
    have : ‖z‖ ≤ ‖x.c‖ + (x.rad : ℝ) / S := by
      have := norm_add_le (z - x.c) x.c
      rw [sub_add_cancel] at this
      unfold Mem at hz
      linarith
    have hc' : (2 : ℝ) * ((nab x.re + nab x.im : ℤ) + x.rad) ≤ S := by exact_mod_cast hc
    have : ‖z‖ ≤ (((nab x.re + nab x.im : ℤ) : ℝ) + x.rad) / S := by
      rw [add_div]; linarith
    refine this.trans ?_
    rw [div_le_iff₀ hS]; linarith
  have hb := Complex.exp_bound (x := z) (by linarith) (n := 20) (by norm_num)
  have he : ‖Complex.exp z - ∑ m ∈ Finset.range 20, z ^ m / m.factorial‖ ≤ (1 : ℝ) / S := by
    refine hb.trans ?_
    have hS' : (S : ℝ) = 2 ^ 64 := by norm_num [S]
    rw [hS']
    calc ‖z‖ ^ 20 * ((Nat.succ 20 : ℝ) * ((Nat.factorial 20 : ℝ) * (20 : ℕ))⁻¹)
        ≤ (1 / 2) ^ 20 * ((Nat.succ 20 : ℝ) * ((Nat.factorial 20 : ℝ) * (20 : ℕ))⁻¹) := by
          gcongr
      _ ≤ 1 / 2 ^ 64 := by norm_num [Nat.factorial]
  have hT := (mem_expT hz 20).2
  unfold Mem at hT ⊢
  rw [c_rad]
  calc ‖Complex.exp z - (expT x 20).2.c‖ ≤
        ‖Complex.exp z - ∑ m ∈ Finset.range 20, z ^ m / m.factorial‖ +
        ‖∑ m ∈ Finset.range 20, z ^ m / m.factorial - (expT x 20).2.c‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (1 : ℝ) / S + ((expT x 20).2.rad : ℝ) / S := add_le_add he hT
    _ = _ := by push_cast; ring

/-- `e^{−p/q} = (e^{−p/(64q)})^{64}`. -/
def n77_qr_expNeg (p q : ℕ) : Option CBall :=
  (n77_qr_expB20 (ofRat (-(p : ℤ)) (64 * q))).map (sqIter 6)

lemma n77_qr_mem_expNeg {p q : ℕ} (hq : 0 < q) {e : CBall} (h : n77_qr_expNeg p q = some e) :
    Mem ((exp (-((p : ℝ) / q)) : ℝ) : ℂ) e := by
  obtain ⟨e0, he0, rfl⟩ := Option.map_eq_some_iff.1 h
  have h1 := n77_qr_mem_expB20 (mem_ofRat (-(p : ℤ)) (q := 64 * q) (by positivity)) he0
  refine n77_qr_mem_congr (mem_sqIter 6 h1) ?_
  rw [Complex.ofReal_exp]
  apply congrArg
  push_cast; field_simp; ring

/-- The radius bound `1/2 + 2^{−64}` of the series at `1/2`. -/
def n77_qr_rhoA : ℤ := 9223372036854775809

/-- `0.51` (scaled). -/
def n77_qr_rhoB : ℤ := 9407839477591871489

/-- `0.34` (scaled). -/
def n77_qr_rhoC : ℤ := 6271892985061248001

/-- `0.30` (scaled). -/
def n77_qr_rhoD : ℤ := 5534023222112865281

/-- A ball of `log 2 = −log(1 − 1/2)`. -/
def n77_qr_l2B : Option CBall := serB (ofRat 1 2) n77_qr_rhoA 72 1

lemma n77_qr_mem_l2B {B : CBall} (h : n77_qr_l2B = some B) : Mem ((log 2 : ℝ) : ℂ) B := by
  have h1 := mem_serB_neg_log (mem_ofRat 1 (q := 2) (by norm_num)) h
  refine n77_qr_mem_congr h1 ?_
  have e : ((1 : ℤ) : ℂ) / ((2 : ℤ) : ℂ) = (((1 : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e, n77_qr_neglog_ofReal (by norm_num)]
  congr 1
  rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, log_inv, neg_neg]

/-- The least `j ≥ j₀` (within the fuel) with `2^j·p/q ≥ 2/3`. -/
def n77_qr_findJ (p q : ℕ) : ℕ → ℕ → ℕ
  | 0, j => j
  | f + 1, j => if 2 * q ≤ 3 * (p * 2 ^ j) then j else n77_qr_findJ p q f (j + 1)

/-- Balls of `(Φ(p/q), log(1 − e^{−p/q}))`. -/
def n77_qr_phiLogB (p q : ℕ) : Option (CBall × CBall) :=
  if 24 * q ≤ p then
    some (add (neg pi26B) (realB 0 (S / 2 ^ 33)), realB (-(S / 2 ^ 33)) 0)
  else if 7 * q ≤ 10 * p then
    (n77_qr_expNeg p q).bind fun x ↦
      (serB x n77_qr_rhoA 44 2).bind fun li ↦
        (serB x n77_qr_rhoA 44 1).map fun nl ↦ (add li (neg pi26B), neg nl)
  else
    (n77_qr_expNeg p q).bind fun x ↦
      (serB (add one (neg x)) n77_qr_rhoB 46 2).bind fun li ↦
        n77_qr_l2B.bind fun l2 ↦
          (serB (add one (neg (ofRat ((p * 2 ^ n77_qr_findJ p q 200 0 : ℕ) : ℤ) q)))
            n77_qr_rhoC 30 1).bind fun ls ↦
            (serB (add one (neg (mul (add one (neg x)) (ofRat q p)))) n77_qr_rhoD 28 1).map
              fun lr ↦
                (add (mul (ofRat p q) (add (add (neg (mul l2 (ofRat (n77_qr_findJ p q 200 0) 1)))
                  (neg ls)) (neg lr))) (neg li),
                  add (add (neg (mul l2 (ofRat (n77_qr_findJ p q 200 0) 1))) (neg ls)) (neg lr))

lemma n77_qr_S_div : ((S / 2 ^ 33 : ℤ) : ℝ) = (S : ℝ) / 2 ^ 33 := by norm_num [S]

/-- **Soundness of `n77_qr_phiLogB`.** -/
theorem n77_qr_mem_phiLogB {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {B₁ B₂ : CBall}
    (h : n77_qr_phiLogB p q = some (B₁, B₂)) :
    Mem ((qdPhi ((p : ℝ) / q) : ℝ) : ℂ) B₁ ∧ Mem ((qdLog ((p : ℝ) / q) : ℝ) : ℂ) B₂ := by
  have hS := S_pos
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  set t : ℝ := (p : ℝ) / q with ht
  have ht0 : 0 < t := by positivity
  unfold n77_qr_phiLogB at h
  split_ifs at h with h24 h07
  · -- `t ≥ 24`
    cases h
    have ht24 : 24 ≤ t := by
      rw [ht, le_div_iff₀ hq']; exact_mod_cast h24
    obtain ⟨hφ0, hφ1⟩ := n77_qr_phi_large ht24
    obtain ⟨hl0, hl1⟩ := n77_qr_log_large ht24
    constructor
    · have hm := mem_add (mem_neg mem_pi26) (mem_realB (x0 := 0) (x1 := S / 2 ^ 33)
        (a := qdPhi t + π ^ 2 / 6) (by push_cast; positivity) (by
          rw [n77_qr_S_div]
          calc (qdPhi t + π ^ 2 / 6) * (S : ℝ) ≤ 1 / 2 ^ 33 * (S : ℝ) := by gcongr
            _ = (S : ℝ) / 2 ^ 33 := by ring))
      refine n77_qr_mem_congr hm ?_
      push_cast; ring
    · refine mem_realB (by
          rw [Int.cast_neg, n77_qr_S_div]
          calc -((S : ℝ) / 2 ^ 33) = -(1 / 2 ^ 33) * S := by ring
            _ ≤ qdLog t * S := by gcongr) (by push_cast; nlinarith)
  · -- `7/10 ≤ t < 24`
    have ht7 : 7 / 10 ≤ t := by
      rw [ht, le_div_iff₀ hq']
      have : ((7 * q : ℕ) : ℝ) ≤ ((10 * p : ℕ) : ℝ) := by exact_mod_cast h07
      push_cast at this; linarith
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨li, hli, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨nl, hnl, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    have hxm := n77_qr_mem_expNeg hq hx
    rw [← ht] at hxm
    have hx1 : exp (-t) ≤ 1 := exp_le_one_iff.2 (by linarith)
    constructor
    · have h1 := mem_serB_polylog hxm hli
      rw [n77_qr_polylog2_ofReal] at h1
      refine n77_qr_mem_congr (mem_add h1 (mem_neg mem_pi26)) ?_
      rw [n77_qr_phi_li2 ht0.le]; push_cast; ring
    · have h1 := mem_serB_neg_log hxm hnl
      rw [n77_qr_neglog_ofReal hx1] at h1
      refine n77_qr_mem_congr (mem_neg h1) ?_
      rw [qdLog]; push_cast; ring
  · -- `t < 7/10`
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨li, hli, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨l2, hl2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ls, hls, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨lr, hlr, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    set j := n77_qr_findJ p q 200 0
    have hxm := n77_qr_mem_expNeg hq hx
    rw [← ht] at hxm
    set y := 1 - exp (-t) with hy
    have hy0 : 0 < y := by rw [hy, sub_pos]; exact exp_lt_one_iff.2 (by linarith)
    have hy1 : y ≤ 1 := by rw [hy]; linarith [exp_pos (-t)]
    have hym : Mem ((y : ℝ) : ℂ) (add one (neg x)) :=
      n77_qr_mem_congr (mem_add mem_one (mem_neg hxm)) (by rw [hy]; push_cast; ring)
    have hLi := mem_serB_polylog hym hli
    rw [n77_qr_polylog2_ofReal] at hLi
    have hl2m := n77_qr_mem_l2B hl2
    -- `log(2^j t)`
    set s' : ℝ := ((p * 2 ^ j : ℕ) : ℝ) / q with hs'
    have hs'0 : 0 < s' := by rw [hs']; positivity
    have hsm : Mem ((s' : ℝ) : ℂ) (ofRat ((p * 2 ^ j : ℕ) : ℤ) q) :=
      n77_qr_mem_congr (mem_ofRat _ (by exact_mod_cast hq)) (by rw [hs']; push_cast; ring)
    have h1s : Mem (((1 - s' : ℝ)) : ℂ) (add one (neg (ofRat ((p * 2 ^ j : ℕ) : ℤ) q))) :=
      n77_qr_mem_congr (mem_add mem_one (mem_neg hsm)) (by push_cast; ring)
    have hlsm := mem_serB_neg_log h1s hls
    rw [n77_qr_neglog_ofReal (by linarith), show (1 : ℝ) - (1 - s') = s' by ring] at hlsm
    -- `log(y/t)`
    set v : ℝ := y * ((q : ℝ) / p) with hv
    have hv0 : 0 < v := by rw [hv]; positivity
    have hvm : Mem ((v : ℝ) : ℂ) (mul (add one (neg x)) (ofRat q p)) :=
      n77_qr_mem_congr (mem_mul hym (mem_ofRat q (q := p) (by exact_mod_cast hp)))
        (by rw [hv]; push_cast; ring)
    have h1v : Mem (((1 - v : ℝ)) : ℂ) (add one (neg (mul (add one (neg x)) (ofRat q p)))) :=
      n77_qr_mem_congr (mem_add mem_one (mem_neg hvm)) (by push_cast; ring)
    have hlrm := mem_serB_neg_log h1v hlr
    rw [n77_qr_neglog_ofReal (by linarith), show (1 : ℝ) - (1 - v) = v by ring] at hlrm
    have hjm : Mem (((j : ℝ) : ℝ) : ℂ) (ofRat (j : ℤ) 1) :=
      n77_qr_mem_congr (mem_ofRat (j : ℤ) (q := 1) one_pos) (by push_cast; ring)
    -- the logarithm
    have hlogy : log y = -(log 2 * j) + -(-log s') + -(-log v) := by
      have e1 : s' = t * 2 ^ j := by rw [hs', ht]; push_cast; ring
      have e2 : v = y / t := by rw [hv, ht]; field_simp
      rw [e1, e2, log_mul ht0.ne' (by positivity), log_pow, log_div hy0.ne' ht0.ne']
      ring
    have hLm : Mem ((qdLog t : ℝ) : ℂ)
        (add (add (neg (mul l2 (ofRat (j : ℤ) 1))) (neg ls)) (neg lr)) := by
      refine n77_qr_mem_congr (mem_add (mem_add (mem_neg (mem_mul hl2m hjm)) (mem_neg hlsm))
        (mem_neg hlrm)) ?_
      rw [qdLog, ← hy, hlogy]; push_cast; ring
    have htm : Mem ((t : ℝ) : ℂ) (ofRat (p : ℤ) (q : ℤ)) :=
      n77_qr_mem_congr (mem_ofRat (p : ℤ) (q := q) (by exact_mod_cast hq))
        (by rw [ht]; push_cast; ring)
    refine ⟨?_, hLm⟩
    refine n77_qr_mem_congr (mem_add (mem_mul htm hLm) (mem_neg hLi)) ?_
    rw [n77_qr_phi_reflect ht0, ← hy]; push_cast; ring

/-- The upper end of a ball of a real number. -/
lemma n77_qr_le_hi {x : ℝ} {B : CBall} (h : Mem (x : ℂ) B) :
    x ≤ ((B.re + B.rad : ℤ) : ℝ) / S := by
  have hS := S_pos
  unfold Mem at h
  have h1 : |x - (B.re : ℝ) / S| ≤ ‖(x : ℂ) - B.c‖ := by
    have := Complex.abs_re_le_norm ((x : ℂ) - B.c)
    simpa [CBall.c] using this
  have h2 := (abs_le.1 (h1.trans h)).2
  push_cast; rw [add_div]; linarith

end MockTheta.N77
