module

public import MockTheta.Paths
import Mathlib.Tactic

/-!
# Lemmas P121 and P122 (v146), whole: the bijections

`MockTheta/Paths.lean` proves the generating function of the cuttings (`cnt_eq`) and the summed
form of the contraction (`contraction`). Here the bijections themselves.

* Lemma P121: a cutting `r` of a word `h` into `R` blocks has the cuts `t₁, …, t_{R−1}`
  (`k3_cuts`); `m_v` is the number of cuts equal to `v` (`k3_m`). Then `m = ε(h) + 2d` with
  `m_C = 2d_C` (`k3_mD`), and `r ↦ d` is a bijection onto the `d ∈ ℕ^{C+1}` with
  `Σ d = (R − 1 − E(h))/2` (`k3_cutEquiv`); its inverse rebuilds the blocks from the multiplicities
  (`k3_ofM`). `Σ t_j = W(h) + 2Σ v·d_v`.
* Lemma P122: the canonical form `D^{ρ₁}U^{ρ₂}⋯` of a word (`k3_canon`), `r(g)` (`k3_rg`) and the
  bijection `g ↦ (h(g), r(g))` (`k3_conEquiv`), with the inverse `(h, r) ↦ blk (shiftL σ r)`.
-/

@[expose] public section

open Finset MockTheta.Paths

namespace MockTheta.K3

/-! ## Lists of naturals -/

/-- The cuts `t₁, …, t_{R−1}` (`t_j = r₁ + ⋯ + r_j`) of a list of block lengths. -/
def k3_cuts : List ℕ → List ℕ
  | [] => []
  | [_] => []
  | r :: s :: rs => r :: (k3_cuts (s :: rs)).map (r + ·)

/-- `(m₀, …, m_C)`, `m_v` the number of cuts of `r` equal to `v`. -/
def k3_m (C : ℕ) (r : List ℕ) : List ℕ := (List.range (C + 1)).map fun v ↦ (k3_cuts r).count v

/-- `(ε₀(h), …, ε_{C−1}(h))`: `ε_v = 1` if the vertex `v` is turning (previous letter `p`). -/
def k3_eps : Bool → List Bool → List ℕ
  | _, [] => []
  | p, x :: g => (if x = p then 0 else 1) :: k3_eps x g

/-- `m` from `d`: `m_v = ε_v + 2d_v` for `v < C`, `m_C = 2d_C` (first argument `ε`). -/
def k3_mD : List ℕ → List ℕ → List ℕ
  | e :: es, x :: xs => (e + 2 * x) :: k3_mD es xs
  | [], xs => xs.map (2 * ·)
  | _ :: _, [] => []

/-- `d` from `m`: `d_v = (m_v − ε_v)/2`, `d_C = m_C/2`. -/
def k3_dM : List ℕ → List ℕ → List ℕ
  | e :: es, x :: xs => ((x - e) / 2) :: k3_dM es xs
  | [], xs => xs.map (· / 2)
  | _ :: _, [] => []

/-- `Σ_i (v + i)·x_i`. -/
def k3_ws : ℕ → List ℕ → ℕ
  | _, [] => 0
  | v, x :: xs => v * x + k3_ws (v + 1) xs

/-- Add one to the first entry. -/
def k3_inc : List ℕ → List ℕ
  | [] => []
  | a :: l => (a + 1) :: l

/-- The block lengths with the multiplicities `m` of the cuts. -/
def k3_ofM : List ℕ → List ℕ
  | [] => [0]
  | [m] => List.replicate (m + 1) 0
  | 0 :: m' :: ms => k3_inc (k3_ofM (m' :: ms))
  | (m + 1) :: m' :: ms => 0 :: k3_ofM (m :: m' :: ms)
termination_by l => l.sum + l.length

/-- `m_v ≡ ε_v mod 2` for `v < C`. -/
def k3_par : List ℕ → List ℕ → Prop
  | [], _ => True
  | _ :: _, [] => False
  | e :: es, m :: ms => m % 2 = e ∧ k3_par es ms

/-! ## Cuts and multiplicities -/

theorem k3_cuts_length : ∀ r : List ℕ, (k3_cuts r).length = r.length - 1
  | [] => rfl
  | [_] => rfl
  | r :: s :: rs => by simp [k3_cuts, k3_cuts_length (s :: rs)]

lemma k3_sum_map_add (c : ℕ) (L : List ℕ) : (L.map (c + ·)).sum = c * L.length + L.sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; ring

theorem k3_cuts_sum : ∀ r : List ℕ, (k3_cuts r).sum = cutS r
  | [] => rfl
  | [_] => by simp [k3_cuts, cutS]
  | r :: s :: rs => by
    simp only [k3_cuts, List.sum_cons, k3_sum_map_add, k3_cuts_sum (s :: rs), k3_cuts_length,
      cutS, List.length_cons]
    simp only [Nat.add_sub_cancel]
    ring

lemma k3_cuts_succ (a : ℕ) : ∀ rs : List ℕ,
    k3_cuts ((a + 1) :: rs) = (k3_cuts (a :: rs)).map (· + 1)
  | [] => rfl
  | s :: rs => by
    simp only [k3_cuts, List.map_cons, List.map_map]
    congr 1
    refine List.map_congr_left fun x _ ↦ ?_
    simp only [Function.comp_apply]; ring

lemma k3_cuts_zero (s : ℕ) (rs : List ℕ) : k3_cuts (0 :: s :: rs) = 0 :: k3_cuts (s :: rs) := by
  simp [k3_cuts]

lemma k3_cuts_rep (k : ℕ) : k3_cuts (List.replicate (k + 1) 0) = List.replicate k 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.replicate_succ, k3_cuts_zero, ← List.replicate_succ, ih]
    rfl

lemma k3_m_zero (C s : ℕ) (rs : List ℕ) : k3_m C (0 :: s :: rs) = k3_inc (k3_m C (s :: rs)) := by
  simp only [k3_m, k3_cuts_zero, List.range_succ_eq_map, List.map_cons, List.map_map, k3_inc,
    List.count_cons_self, List.cons.injEq, true_and]
  refine List.map_congr_left fun v _ ↦ ?_
  simp [List.count_cons]

lemma k3_m_succ (C a : ℕ) (rs : List ℕ) : k3_m (C + 1) ((a + 1) :: rs) = 0 :: k3_m C (a :: rs) := by
  rw [k3_m, k3_cuts_succ, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · exact List.count_eq_zero.2 (by simp)
  · refine List.map_congr_left fun v _ ↦ ?_
    simp only [Function.comp_apply]
    exact List.count_map_of_injective _ _ (fun x y h ↦ by omega) _

lemma k3_m_single (C a : ℕ) : k3_m C [a] = List.replicate (C + 1) 0 := by
  simp [k3_m, k3_cuts, List.map_const']

/-! ## Rebuilding the blocks -/

lemma k3_ofM_zero_cons {m : List ℕ} (hm : m ≠ []) : k3_ofM (0 :: m) = k3_inc (k3_ofM m) := by
  obtain ⟨m', ms, rfl⟩ := List.exists_cons_of_ne_nil hm
  rw [k3_ofM]

lemma k3_ofM_succ_cons (k : ℕ) {m : List ℕ} (hm : m ≠ []) :
    k3_ofM ((k + 1) :: m) = 0 :: k3_ofM (k :: m) := by
  obtain ⟨m', ms, rfl⟩ := List.exists_cons_of_ne_nil hm
  rw [k3_ofM]

lemma k3_ofM_inc {m : List ℕ} (hm : m ≠ []) : k3_ofM (k3_inc m) = 0 :: k3_ofM m := by
  obtain ⟨k, ms, rfl⟩ := List.exists_cons_of_ne_nil hm
  cases ms with
  | nil => simp [k3_inc, k3_ofM, List.replicate_succ]
  | cons m' ms => rw [k3_inc, k3_ofM_succ_cons _ (by simp)]

lemma k3_ofM_rep (C : ℕ) : k3_ofM (List.replicate (C + 1) 0) = [C] := by
  induction C with
  | zero => simp [k3_ofM]
  | succ C ih =>
    rw [List.replicate_succ, k3_ofM_zero_cons (by simp), ih]
    rfl

lemma k3_inc_length (l : List ℕ) : (k3_inc l).length = l.length := by
  cases l <;> rfl

lemma k3_inc_sum {l : List ℕ} (hl : l ≠ []) : (k3_inc l).sum = l.sum + 1 := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  simp [k3_inc]; ring

theorem k3_ofM_length : ∀ m : List ℕ, (k3_ofM m).length = m.sum + 1
  | [] => by simp [k3_ofM]
  | [m] => by simp [k3_ofM]
  | 0 :: m' :: ms => by
    rw [k3_ofM, k3_inc_length, k3_ofM_length (m' :: ms)]; simp
  | (m + 1) :: m' :: ms => by
    rw [k3_ofM, List.length_cons, k3_ofM_length (m :: m' :: ms)]; simp; ring
termination_by m => m.sum + m.length

lemma k3_ofM_ne (m : List ℕ) : k3_ofM m ≠ [] := by
  intro h; have := k3_ofM_length m; rw [h] at this; simp at this

theorem k3_ofM_sum : ∀ m : List ℕ, (k3_ofM m).sum = m.length - 1
  | [] => by simp [k3_ofM]
  | [m] => by simp [k3_ofM]
  | 0 :: m' :: ms => by
    rw [k3_ofM, k3_inc_sum (k3_ofM_ne _), k3_ofM_sum (m' :: ms)]; simp
  | (m + 1) :: m' :: ms => by
    rw [k3_ofM, List.sum_cons, k3_ofM_sum (m :: m' :: ms)]; simp
termination_by m => m.sum + m.length

/-- The blocks are determined by the multiplicities of the cuts. -/
theorem k3_ofM_m : ∀ (C : ℕ) (r : List ℕ), r ≠ [] → r.sum = C → k3_ofM (k3_m C r) = r
  | _, [], h, _ => absurd rfl h
  | C, [a], _, hs => by
    simp only [List.sum_cons, List.sum_nil, add_zero] at hs
    subst hs; rw [k3_m_single, k3_ofM_rep]
  | C, 0 :: s :: rs, _, hs => by
    rw [k3_m_zero, k3_ofM_inc (by simp [k3_m]),
      k3_ofM_m C (s :: rs) (by simp) (by simpa using hs)]
  | 0, (a + 1) :: s :: rs, _, hs => by simp only [List.sum_cons] at hs; omega
  | C + 1, (a + 1) :: s :: rs, _, hs => by
    rw [k3_m_succ, k3_ofM_zero_cons (by simp [k3_m]),
      k3_ofM_m C (a :: s :: rs) (by simp) (by simp only [List.sum_cons] at hs ⊢; omega)]
    rfl
termination_by C r => C + r.length

/-- The multiplicities of the cuts of the rebuilt blocks. -/
theorem k3_m_ofM : ∀ m : List ℕ, m ≠ [] → k3_m (m.length - 1) (k3_ofM m) = m
  | [], h => absurd rfl h
  | [k], _ => by
    simp [k3_ofM, k3_m, k3_cuts_rep, List.count_replicate]
  | 0 :: m' :: ms, _ => by
    have ih := k3_m_ofM (m' :: ms) (by simp)
    obtain ⟨a, rs, e⟩ := List.exists_cons_of_ne_nil (k3_ofM_ne (m' :: ms))
    rw [e] at ih
    rw [k3_ofM, e]
    simp only [List.length_cons] at ih ⊢
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [k3_inc, k3_m_succ, ih]
  | (k + 1) :: m' :: ms, _ => by
    have ih := k3_m_ofM (k :: m' :: ms) (by simp)
    obtain ⟨a, rs, e⟩ := List.exists_cons_of_ne_nil (k3_ofM_ne (k :: m' :: ms))
    rw [e] at ih
    rw [k3_ofM, e, k3_m_zero]
    simp only [List.length_cons] at ih ⊢
    rw [ih]; rfl
termination_by m => m.sum + m.length

lemma k3_ws_succ (v : ℕ) (l : List ℕ) : k3_ws (v + 1) l = k3_ws v l + l.sum := by
  induction l generalizing v with
  | nil => rfl
  | cons x l ih => simp only [k3_ws, ih, List.sum_cons]; ring

/-- `Σ_j t_j = Σ_v v·m_v`. -/
theorem k3_cutS_ofM : ∀ m : List ℕ, m ≠ [] → cutS (k3_ofM m) = k3_ws 0 m
  | [], h => absurd rfl h
  | [k], _ => by simp [k3_ofM, cutS_replicate_zero, k3_ws]
  | 0 :: m' :: ms, _ => by
    have ih := k3_cutS_ofM (m' :: ms) (by simp)
    have hl := k3_ofM_length (m' :: ms)
    obtain ⟨a, rs, e⟩ := List.exists_cons_of_ne_nil (k3_ofM_ne (m' :: ms))
    rw [e] at ih hl
    have hw : k3_ws 0 (0 :: m' :: ms) = k3_ws 0 (m' :: ms) + (m' :: ms).sum := by
      rw [k3_ws, zero_mul, zero_add, k3_ws_succ]
    rw [k3_ofM, e, k3_inc, hw, ← ih]
    simp only [cutS, List.length_cons] at hl ⊢
    rw [show (m' :: ms).sum = rs.length by omega]; ring
  | (k + 1) :: m' :: ms, _ => by
    have ih := k3_cutS_ofM (k :: m' :: ms) (by simp)
    rw [k3_ofM, cutS, zero_mul, zero_add, ih]
    simp [k3_ws]
termination_by m => m.sum + m.length

/-! ## The words -/

lemma k3_eps_length (p : Bool) (h : List Bool) : (k3_eps p h).length = h.length := by
  induction h generalizing p with
  | nil => rfl
  | cons x h ih => simp [k3_eps, ih]

lemma k3_eps_le (p : Bool) (h : List Bool) : ∀ e ∈ k3_eps p h, e ≤ 1 := by
  induction h generalizing p with
  | nil => simp [k3_eps]
  | cons x h ih =>
    simp only [k3_eps, List.mem_cons, forall_eq_or_imp]
    exact ⟨by split_ifs <;> omega, ih x⟩

lemma k3_eps_sum (p : Bool) (h : List Bool) : (k3_eps p h).sum = tE p h := by
  induction h generalizing p with
  | nil => rfl
  | cons x h ih => simp [k3_eps, tE, ih]

lemma k3_eps_ws (p : Bool) (v : ℕ) (h : List Bool) : k3_ws v (k3_eps p h) = tW p v h := by
  induction h generalizing p v with
  | nil => rfl
  | cons x h ih => simp only [k3_eps, k3_ws, tW, ih]; split_ifs <;> ring

lemma k3_blk_inc (p : Bool) {r : List ℕ} (hr : r ≠ []) : blk p (k3_inc r) = p :: blk p r := by
  obtain ⟨a, rs, rfl⟩ := List.exists_cons_of_ne_nil hr
  simp [k3_inc, blk, List.replicate_succ]

/-- The parity argument of Lemma P121: rebuilt blocks spell `h` exactly if `m_v ≡ ε_v(h)`. -/
theorem k3_blk_ofM (h : List Bool) :
    ∀ (p : Bool) (m : List ℕ), m.length = h.length + 1 →
      (blk p (k3_ofM m) = h ↔ k3_par (k3_eps p h) m) := by
  induction h with
  | nil =>
    intro p m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = [k] := List.length_eq_one_iff.1 hm
    simp [k3_ofM, blk_replicate_zero, k3_eps, k3_par]
  | cons x h ih =>
    intro p m hm
    obtain ⟨k, m', rfl⟩ := List.exists_cons_of_length_eq_add_one hm
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hm
    have hm' : m' ≠ [] := by intro e; subst e; simp at hm
    induction k generalizing p with
    | zero =>
      rw [k3_ofM_zero_cons hm', k3_blk_inc _ (k3_ofM_ne _)]
      simp only [List.cons.injEq, k3_eps, k3_par]
      by_cases hx : x = p
      · subst hx; simp [ih x m' hm]
      · simp [hx, Ne.symm hx]
    | succ k ihk =>
      rw [k3_ofM_succ_cons _ hm']
      simp only [blk, List.replicate_zero, List.nil_append]
      refine (ihk (!p)).trans ?_
      simp only [k3_eps, k3_par]
      cases x <;> cases p <;> simp <;> omega

/-! ## Arithmetic of `m = ε + 2d` -/

lemma k3_mD_length : ∀ (es d : List ℕ), d.length = es.length + 1 →
    (k3_mD es d).length = es.length + 1
  | [], d, h => by simp [k3_mD, h]
  | _ :: _, [], h => by simp at h
  | _ :: es, _ :: d, h => by
    simp only [k3_mD, List.length_cons] at h ⊢
    rw [k3_mD_length es d (by omega)]

lemma k3_dM_length : ∀ (es m : List ℕ), m.length = es.length + 1 →
    (k3_dM es m).length = es.length + 1
  | [], d, h => by simp [k3_dM, h]
  | _ :: _, [], h => by simp at h
  | _ :: es, _ :: d, h => by
    simp only [k3_dM, List.length_cons] at h ⊢
    rw [k3_dM_length es d (by omega)]

lemma k3_sum_two (d : List ℕ) : (d.map (2 * ·)).sum = 2 * d.sum := by
  induction d with
  | nil => rfl
  | cons x d ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma k3_ws_two (v : ℕ) (d : List ℕ) : k3_ws v (d.map (2 * ·)) = 2 * k3_ws v d := by
  induction d generalizing v with
  | nil => rfl
  | cons x d ih => simp only [List.map_cons, k3_ws, ih]; ring

lemma k3_mD_sum : ∀ (es d : List ℕ), d.length = es.length + 1 →
    (k3_mD es d).sum = es.sum + 2 * d.sum
  | [], d, _ => by simp only [k3_mD, List.sum_nil, zero_add, k3_sum_two]
  | _ :: _, [], h => by simp at h
  | e :: es, x :: d, h => by
    simp only [k3_mD, List.sum_cons, List.length_cons] at h ⊢
    rw [k3_mD_sum es d (by omega)]; ring

lemma k3_mD_ws : ∀ (v : ℕ) (es d : List ℕ), d.length = es.length + 1 →
    k3_ws v (k3_mD es d) = k3_ws v es + 2 * k3_ws v d
  | v, [], d, _ => by simp only [k3_mD, k3_ws, zero_add, k3_ws_two]
  | _, _ :: _, [], h => by simp at h
  | v, e :: es, x :: d, h => by
    simp only [k3_mD, k3_ws, List.length_cons] at h ⊢
    rw [k3_mD_ws (v + 1) es d (by omega)]; ring

lemma k3_par_mD : ∀ (es d : List ℕ), (∀ e ∈ es, e ≤ 1) → d.length = es.length + 1 →
    k3_par es (k3_mD es d)
  | [], _, _, _ => trivial
  | _ :: _, [], _, h => by simp at h
  | e :: es, x :: d, he, h => by
    simp only [List.mem_cons, forall_eq_or_imp, List.length_cons] at he h
    simp only [k3_mD, k3_par]
    exact ⟨by omega, k3_par_mD es d he.2 (by omega)⟩

lemma k3_dM_mD : ∀ (es d : List ℕ), d.length = es.length + 1 → k3_dM es (k3_mD es d) = d
  | [], d, _ => by
    simp only [k3_mD, k3_dM, List.map_map]
    conv_rhs => rw [← List.map_id d]
    exact List.map_congr_left fun x _ ↦ by simp
  | _ :: _, [], h => by simp at h
  | e :: es, x :: d, h => by
    simp only [List.length_cons] at h
    simp only [k3_mD, k3_dM, k3_dM_mD es d (by omega), List.cons.injEq, and_true]
    omega

lemma k3_mD_dM : ∀ (es m : List ℕ), m.length = es.length + 1 → k3_par es m →
    (2 : ℤ) ∣ (m.sum : ℤ) - es.sum → k3_mD es (k3_dM es m) = m
  | [], m, hl, _, h2 => by
    obtain ⟨k, rfl⟩ : ∃ k, m = [k] := List.length_eq_one_iff.1 hl
    simp only [List.sum_cons, List.sum_nil, add_zero, CharP.cast_eq_zero, sub_zero] at h2
    simp only [k3_dM, k3_mD, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    omega
  | _ :: _, [], h, _, _ => by simp at h
  | e :: es, x :: m, hl, hp, h2 => by
    simp only [List.length_cons] at hl
    simp only [k3_par] at hp
    simp only [List.sum_cons, Nat.cast_add] at h2
    have h2' : (2 : ℤ) ∣ (m.sum : ℤ) - es.sum := by
      have : (2 : ℤ) ∣ (x : ℤ) - e := by omega
      have := dvd_sub h2 this
      rwa [show (x : ℤ) + m.sum - (e + es.sum) - (x - e) = m.sum - es.sum by ring] at this
    simp only [k3_dM, k3_mD, k3_mD_dM es m (by omega) hp.2 h2', List.cons.injEq, and_true]
    omega

/-! ## Lemma P121: the bijection `r ↦ d` -/

/-- A cutting `r` of `h` into `R` blocks (`R − 1 − E(h) = 2𝔡`): `r` is rebuilt from `m`, the
parities hold, `Σ m = R − 1`, and `m = ε + 2d` for `d = (m − ε)/2`. -/
lemma k3_cut_facts (p : Bool) (R : ℕ) (h : List Bool) (δ : ℤ)
    (hδ : (R : ℤ) - 1 - tE p h = 2 * δ) (r : List ℕ) (hr : r.length = R ∧ blk p r = h) :
    k3_ofM (k3_m h.length r) = r ∧ (k3_m h.length r).sum + 1 = R ∧
      k3_mD (k3_eps p h) (k3_dM (k3_eps p h) (k3_m h.length r)) = k3_m h.length r := by
  have hne : r ≠ [] := by
    rintro rfl
    obtain ⟨h1, h2⟩ := hr
    simp only [blk] at h2; subst h2
    simp only [List.length_nil] at h1; subst h1
    simp [tE] at hδ; omega
  have hsum : r.sum = h.length := by rw [← hr.2, length_blk]
  have h1 := k3_ofM_m _ r hne hsum
  have hlen : (k3_m h.length r).length = h.length + 1 := by simp [k3_m]
  have hS : (k3_m h.length r).sum + 1 = R := by rw [← k3_ofM_length, h1, hr.1]
  refine ⟨h1, hS, k3_mD_dM _ _ (by rw [k3_eps_length]; exact hlen) ?_ ?_⟩
  · rw [← k3_blk_ofM h p _ hlen, h1]; exact hr.2
  · rw [k3_eps_sum]; exact ⟨δ, by push_cast [← hS] at hδ ⊢; linarith⟩

/-- The bijection `r ↦ d` of Lemma P121, with the inverse `d ↦ k3_ofM (ε + 2d)`. -/
def k3_cutEquiv (p : Bool) (R : ℕ) (h : List Bool) (δ : ℤ)
    (hδ : (R : ℤ) - 1 - tE p h = 2 * δ) :
    {r : List ℕ // r.length = R ∧ blk p r = h} ≃
      {d : List ℕ // d.length = h.length + 1 ∧ (d.sum : ℤ) = δ} where
  toFun r := ⟨k3_dM (k3_eps p h) (k3_m h.length r.1), by
    obtain ⟨-, hS, hmd⟩ := k3_cut_facts p R h δ hδ r.1 r.2
    have hl := k3_dM_length (k3_eps p h) (k3_m h.length r.1)
      (by simp [k3_m, k3_eps_length])
    rw [k3_eps_length] at hl
    refine ⟨hl, ?_⟩
    have := k3_mD_sum (k3_eps p h) (k3_dM (k3_eps p h) (k3_m h.length r.1))
      (by rw [k3_eps_length]; exact hl)
    rw [hmd, k3_eps_sum] at this
    have : ((k3_m h.length r.1).sum : ℤ) = tE p h + 2 * (k3_dM (k3_eps p h)
      (k3_m h.length r.1)).sum := by exact_mod_cast this
    have hS' : ((k3_m h.length r.1).sum : ℤ) + 1 = R := by exact_mod_cast hS
    linarith⟩
  invFun d := ⟨k3_ofM (k3_mD (k3_eps p h) d.1), by
    have hl : d.1.length = (k3_eps p h).length + 1 := by rw [k3_eps_length]; exact d.2.1
    refine ⟨?_, ?_⟩
    · rw [k3_ofM_length, k3_mD_sum _ _ hl, k3_eps_sum]
      have := d.2.2
      omega
    · rw [k3_blk_ofM h p _ (by rw [k3_mD_length _ _ hl, k3_eps_length])]
      exact k3_par_mD _ _ (k3_eps_le p h) hl⟩
  left_inv r := by
    obtain ⟨h1, -, hmd⟩ := k3_cut_facts p R h δ hδ r.1 r.2
    refine Subtype.ext ?_
    change k3_ofM (k3_mD (k3_eps p h) (k3_dM (k3_eps p h) (k3_m h.length r.1))) = r.1
    rw [hmd, h1]
  right_inv d := by
    have hl : d.1.length = (k3_eps p h).length + 1 := by rw [k3_eps_length]; exact d.2.1
    have hm := k3_m_ofM (k3_mD (k3_eps p h) d.1) (by
      intro e; have := k3_mD_length _ _ hl; rw [e] at this; simp at this)
    rw [k3_mD_length _ _ hl, k3_eps_length, Nat.add_sub_cancel] at hm
    refine Subtype.ext ?_
    change k3_dM (k3_eps p h) (k3_m h.length (k3_ofM (k3_mD (k3_eps p h) d.1))) = d.1
    rw [hm, k3_dM_mD _ _ hl]

lemma k3_cutEquiv_apply (p : Bool) (R : ℕ) (h : List Bool) (δ : ℤ)
    (hδ : (R : ℤ) - 1 - tE p h = 2 * δ) (r : {r : List ℕ // r.length = R ∧ blk p r = h}) :
    (k3_cutEquiv p R h δ hδ r).1 = k3_dM (k3_eps p h) (k3_m h.length r.1) := rfl

/-- **Lemma P121** (v146), whole. A cutting `r` of a word `h` into `R` blocks (the first a power
of `p`, any possibly empty) with the cuts `t₁, …, t_{R−1}` (`k3_cuts`) and `m_v` the number of
cuts equal to `v`, `0 ≤ v ≤ C` (`k3_m`): `r ↦ d = (m − ε(h))/2` is a bijection onto the
`d ∈ ℕ^{C+1}` with `Σ d_v = 𝔡`, `m_v = ε_v(h) + 2d_v` for `v < C` and `m_C = 2d_C` (`k3_mD`),
`Σ_j t_j = W(h) + 2Σ_v v·d_v`; hence (`cnt_eq`) `Σ_r t^{Σ t_j} = t^{W(h)}·[C + 𝔡; C]_{t²}`; and the
empty word has exactly one cutting into `R` blocks, all of whose cuts are `0`.

Scope: every word `h` (also `C = 0`), every first letter `p` (the text has `p = D`), every `R`
and `𝔡 ∈ ℤ` with `R − 1 − E(h) = 2𝔡` (for `𝔡 < 0` both sides of the bijection are empty);
`ε`, `E = Σ ε_v` (`tE`) and `W = Σ v·ε_v` (`tW`) with the previous letter `p`; the generating
function over any field, `Q = t²`.

[formalises: v146 Lemma P121] -/
theorem lemmaP121 {F : Type*} [Field F] (p : Bool) (R : ℕ) (h : List Bool) (δ : ℤ)
    (hδ : (R : ℤ) - 1 - tE p h = 2 * δ) :
    (∃ e : {r : List ℕ // r.length = R ∧ blk p r = h} ≃
        {d : List ℕ // d.length = h.length + 1 ∧ (d.sum : ℤ) = δ},
      ∀ r, (e r).1 = k3_dM (k3_eps p h) (k3_m h.length r.1) ∧
        k3_m h.length r.1 = k3_mD (k3_eps p h) (e r).1 ∧
        (k3_cuts r.1).sum = tW p 0 h + 2 * k3_ws 0 (e r).1) ∧
    (∀ t : F, cnt t R p h = t ^ tW p 0 h * gG (t ^ 2) h.length δ) ∧
    (h = [] → ∀ r : List ℕ, (r.length = R ∧ blk p r = h ↔ r = List.replicate R 0) ∧
      (r = List.replicate R 0 → k3_cuts r = List.replicate (R - 1) 0)) := by
  refine ⟨⟨k3_cutEquiv p R h δ hδ, fun r ↦ ⟨rfl, ?_, ?_⟩⟩, fun t ↦ cnt_eq t h R p δ hδ, ?_⟩
  · exact (k3_cut_facts p R h δ hδ r.1 r.2).2.2.symm
  · obtain ⟨h1, -, hmd⟩ := k3_cut_facts p R h δ hδ r.1 r.2
    have hl := k3_dM_length (k3_eps p h) (k3_m h.length r.1) (by simp [k3_m, k3_eps_length])
    rw [k3_cuts_sum, ← h1, k3_cutS_ofM _ (by simp [k3_m]), ← hmd, k3_mD_ws _ _ _ hl,
      k3_eps_ws]
    rfl
  · rintro rfl r
    refine ⟨?_, ?_⟩
    · rw [List.eq_replicate_iff]
      refine and_congr_right fun _ ↦ ?_
      rw [← List.length_eq_zero_iff, length_blk, List.sum_eq_zero_iff]
    · rintro rfl
      cases R with
      | zero => rfl
      | succ R => exact k3_cuts_rep R

/-! ## The canonical form of a word -/

/-- The canonical form `p^{ρ₁}(¬p)^{ρ₂}⋯` of a word: its maximal runs, with a first run of `p`
of length `ρ₁ ≥ 0`. -/
def k3_canon : Bool → List Bool → List ℕ
  | _, [] => [0]
  | p, x :: g => if x = p then k3_inc (k3_canon p g) else 0 :: k3_inc (k3_canon x g)

lemma k3_inc_ne {l : List ℕ} (hl : l ≠ []) : k3_inc l ≠ [] := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hl; simp [k3_inc]

lemma k3_canon_ne (p : Bool) (g : List Bool) : k3_canon p g ≠ [] := by
  induction g generalizing p with
  | nil => simp [k3_canon]
  | cons x g ih => simp only [k3_canon]; split_ifs <;> simp [k3_inc_ne (ih _)]

lemma k3_blk_canon (p : Bool) (g : List Bool) : blk p (k3_canon p g) = g := by
  induction g generalizing p with
  | nil => rfl
  | cons x g ih =>
    simp only [k3_canon]
    split_ifs with hx
    · subst hx; rw [k3_blk_inc _ (k3_canon_ne _ _), ih]
    · have : (!p) = x := by cases x <;> cases p <;> simp_all
      simp only [blk, List.replicate_zero, List.nil_append, this]
      rw [k3_blk_inc _ (k3_canon_ne _ _), ih]

lemma k3_canon_tail (p : Bool) (g : List Bool) : ∀ y ∈ (k3_canon p g).tail, 1 ≤ y := by
  induction g generalizing p with
  | nil => simp [k3_canon]
  | cons x g ih =>
    simp only [k3_canon]
    obtain ⟨a, l, e⟩ := List.exists_cons_of_ne_nil (k3_canon_ne x g)
    split_ifs with hx
    · subst hx; have := ih x; rw [e] at this ⊢; simpa [k3_inc] using this
    · have := ih x; rw [e] at this ⊢
      simp only [k3_inc, List.tail_cons, List.mem_cons, forall_eq_or_imp] at this ⊢
      exact ⟨by omega, this⟩

lemma k3_canon_length (p : Bool) (g : List Bool) : (k3_canon p g).length = tE p g + 1 := by
  induction g generalizing p with
  | nil => rfl
  | cons x g ih =>
    simp only [k3_canon, tE]
    split_ifs with hx
    · subst hx; simp [k3_inc_length, ih]
    · simp [k3_inc_length, ih]; ring

lemma k3_canon_rep (p : Bool) (r : ℕ) (X : List Bool) :
    k3_canon p (List.replicate r p ++ X) =
      ((k3_canon p X).headD 0 + r) :: (k3_canon p X).tail := by
  induction r with
  | zero =>
    obtain ⟨a, l, e⟩ := List.exists_cons_of_ne_nil (k3_canon_ne p X)
    simp [e]
  | succ r ih =>
    rw [List.replicate_succ, List.cons_append, k3_canon]
    simp only [↓reduceIte, ih, k3_inc, List.cons.injEq, and_true]; ring

/-- The canonical form is unique: a block list with all blocks after the first non-empty is the
canonical form of its word. -/
lemma k3_canon_blk (p : Bool) (r : ℕ) (rs : List ℕ) (hrs : ∀ y ∈ rs, 1 ≤ y) :
    k3_canon p (blk p (r :: rs)) = r :: rs := by
  induction rs generalizing p r with
  | nil => simpa [blk, k3_canon] using k3_canon_rep p r []
  | cons s ss ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hrs
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    have h1 := ih (!p) s' hrs.2
    have hnp : (!p) ≠ p := by cases p <;> decide
    rw [blk, k3_canon_rep, blk, List.replicate_succ, List.cons_append, k3_canon]
    simp only [blk] at h1
    simp only [hnp, ↓reduceIte, h1, k3_inc, List.headD_cons, zero_add, List.tail_cons]

/-! ## Lemma P122: the contraction `g ↦ (h(g), r(g))` -/

/-- `(ρ₁ − σ, ρ₂ − 1, …, ρ_R − 1)`. -/
def k3_unshift (σ : ℕ) : List ℕ → List ℕ
  | [] => []
  | ρ :: ρs => (ρ - σ) :: ρs.map (· - 1)

/-- `r(g)`: the canonical form of `g`, shortened (`ρ₁ − σ, ρ₂ − 1, …`). -/
def k3_rg (σ : ℕ) (g : List Bool) : List ℕ := k3_unshift σ (k3_canon false g)

lemma k3_shiftL_unshift (σ ρ : ℕ) (ρs : List ℕ) (hρ : σ ≤ ρ) (hρs : ∀ y ∈ ρs, 1 ≤ y) :
    shiftL σ (k3_unshift σ (ρ :: ρs)) = ρ :: ρs := by
  simp only [k3_unshift, shiftL, List.map_map, List.cons.injEq]
  refine ⟨by omega, ?_⟩
  conv_rhs => rw [← List.map_id ρs]
  exact List.map_congr_left fun y hy ↦ by
    have := hρs y hy; simp only [Function.comp_apply, id]; omega

lemma k3_unshift_shiftL (σ : ℕ) (r : List ℕ) : k3_unshift σ (shiftL σ r) = r := by
  cases r with
  | nil => rfl
  | cons r rs =>
    simp only [shiftL, k3_unshift, List.map_map, Nat.add_sub_cancel, List.cons.injEq, true_and]
    conv_rhs => rw [← List.map_id rs]
    exact List.map_congr_left fun y _ ↦ by simp

lemma k3_unshift_length (σ : ℕ) (r : List ℕ) : (k3_unshift σ r).length = r.length := by
  cases r <;> simp [k3_unshift]

lemma k3_canon_shiftL (σ r : ℕ) (rs : List ℕ) :
    k3_canon false (blk false (shiftL σ (r :: rs))) = shiftL σ (r :: rs) :=
  k3_canon_blk false (r + σ) (rs.map (· + 1)) (by simp)

lemma k3_shiftL_sum (σ r : ℕ) (rs : List ℕ) :
    (shiftL σ (r :: rs)).sum = (r :: rs).sum + σ + rs.length := by
  simp only [shiftL, List.sum_cons]
  induction rs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

lemma k3_tW_rep (p : Bool) (v r : ℕ) (X : List Bool) :
    tW p v (List.replicate r p ++ X) = tW p (v + r) X := by
  induction r generalizing v with
  | zero => rfl
  | succ r ih =>
    rw [List.replicate_succ, List.cons_append, tW]
    simp only [↓reduceIte, ih, zero_add]; ring_nf

/-- The weight of a block word in canonical form: its turning vertices are the cuts. -/
lemma k3_tW_blk (p : Bool) (v r : ℕ) (rs : List ℕ) (hrs : ∀ y ∈ rs, 1 ≤ y) :
    tW p v (blk p (r :: rs)) = cutS (r :: rs) + v * rs.length := by
  induction rs generalizing p v r with
  | nil => simpa [blk, tW, cutS] using k3_tW_rep p v r []
  | cons s ss ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hrs
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    have h1 := ih (!p) (v + r) (s' + 1) hrs.2
    rw [blk, k3_tW_rep]
    have hX : blk (!p) ((s' + 1) :: ss) = (!p) :: (List.replicate s' (!p) ++ blk (!!p) ss) := by
      simp [blk, List.replicate_succ]
    have hf : ∀ (u : ℕ) (Y : List Bool), tW p u ((!p) :: Y) = u + tW (!p) u ((!p) :: Y) := by
      intro u Y; cases p <;> simp [tW]
    rw [hX, hf, ← hX, h1]
    simp only [cutS, List.length_cons]
    ring

lemma k3_off_nxt (p : Bool) (n : ℕ) : off (nxt p n) = if Even n then off p else off (!p) := by
  induction n generalizing p with
  | zero => simp [nxt]
  | succ n ih =>
    rw [nxt, ih]
    cases p <;> by_cases h : Even n <;> simp [h, Nat.even_add_one]

/-- Lemma P122 (i): for `g ∈ 𝒢`, `shiftL σ (r(g))` is the canonical form (so `ρ₁ ≥ σ` and the
subtractions are exact), `r(g)` has `R` entries and `h(g)` is a path in `[1, w]` from `a` to `E`
of length `|g| − σ − (R − 1)`. -/
lemma k3_rg_facts (w a E : ℤ) (σ R' : ℕ) (ha : 1 ≤ a ∧ a ≤ w) (hσ1 : σ ≤ 1)
    (hσ : σ = 1 → a = w) (hE : 1 ≤ E ∧ E ≤ w) (g : List Bool)
    (hg : isP (w + 1) (a + σ) (E + off (nxt true R')) g ∧ (k3_canon false g).length = R' + 1) :
    shiftL σ (k3_rg σ g) = k3_canon false g ∧ (k3_rg σ g).length = R' + 1 ∧
      isP w a E (blk false (k3_rg σ g)) ∧ (blk false (k3_rg σ g)).length + σ + R' = g.length ∧
      tW false 0 g = (k3_cuts (k3_rg σ g)).sum + R' * σ + R' * (R' - 1) / 2 := by
  obtain ⟨ρ, ρs, e⟩ := List.exists_cons_of_ne_nil (k3_canon_ne false g)
  have ht : ∀ y ∈ ρs, 1 ≤ y := by have := k3_canon_tail false g; rwa [e] at this
  have hb : blk false (ρ :: ρs) = g := by rw [← e, k3_blk_canon]
  have hl : ρs.length = R' := by have := hg.2; rw [e] at this; simpa using this
  have hp := hg.1
  rw [← hb, ← hl] at hp
  have hρ := head_ge w a E σ ha hσ1 hσ hE ρ ρs ht hp
  have hsh : shiftL σ (k3_rg σ g) = k3_canon false g := by
    rw [k3_rg, e, k3_shiftL_unshift σ ρ ρs hρ ht]
  have hlen : (k3_rg σ g).length = R' + 1 := by
    rw [k3_rg, k3_unshift_length, hg.2]
  obtain ⟨r, rs, er⟩ := List.exists_cons_of_ne_nil (by
    intro h0; rw [h0] at hlen; simp at hlen : k3_rg σ g ≠ [])
  have hrs : rs.length = R' := by rw [er] at hlen; simpa using hlen
  have hg' : blk false (shiftL σ (r :: rs)) = g := by rw [← er, hsh, k3_blk_canon]
  refine ⟨hsh, hlen, ?_, ?_, ?_⟩
  · rw [er, ← contr_path w a E σ ha hσ1 hσ hE r rs, hg', hrs]; exact hg.1
  · rw [er, length_blk, ← hg', length_blk, k3_shiftL_sum, hrs]
  · rw [er, k3_cuts_sum]
    conv_lhs => rw [← hg']
    have ht' : ∀ y ∈ rs.map (· + 1), 1 ≤ y := by simp
    have hs : shiftL σ (r :: rs) = (r + σ) :: rs.map (· + 1) := rfl
    rw [hs, k3_tW_blk false 0 _ _ ht', ← hs, cutS_shiftL, hrs, Nat.choose_two_right]
    simp

/-- The bijection `g ↦ (h(g), r(g))` of Lemma P122, with the inverse `(h, r) ↦ blk (shiftL σ r)`
(`β = E + off (nxt true R')`: `E` for `R = R' + 1` odd, `E + 1` for `R` even). -/
def k3_conEquiv (w a E : ℤ) (σ R' : ℕ) (ha : 1 ≤ a ∧ a ≤ w) (hσ1 : σ ≤ 1)
    (hσ : σ = 1 → a = w) (hE : 1 ≤ E ∧ E ≤ w) :
    {g : List Bool // isP (w + 1) (a + σ) (E + off (nxt true R')) g ∧
        (k3_canon false g).length = R' + 1} ≃
      {hr : List Bool × List ℕ // isP w a E hr.1 ∧ hr.2.length = R' + 1 ∧ blk false hr.2 = hr.1}
    where
  toFun g := ⟨(blk false (k3_rg σ g.1), k3_rg σ g.1), by
    obtain ⟨-, hlen, hP, -⟩ := k3_rg_facts w a E σ R' ha hσ1 hσ hE g.1 g.2
    exact ⟨hP, hlen, rfl⟩⟩
  invFun hr := ⟨blk false (shiftL σ hr.1.2), by
    obtain ⟨hP, hlen, hb⟩ := hr.2
    obtain ⟨r₁, rs, e⟩ := List.exists_cons_of_length_eq_add_one hlen
    rw [e] at hlen hb ⊢
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    rw [← hb] at hP
    subst hlen
    refine ⟨(contr_path w a E σ ha hσ1 hσ hE r₁ rs).2 hP, ?_⟩
    rw [k3_canon_shiftL]
    simp [shiftL]⟩
  left_inv g := by
    obtain ⟨hsh, -⟩ := k3_rg_facts w a E σ R' ha hσ1 hσ hE g.1 g.2
    refine Subtype.ext ?_
    change blk false (shiftL σ (k3_rg σ g.1)) = g.1
    rw [hsh, k3_blk_canon]
  right_inv hr := by
    obtain ⟨-, hlen, hb⟩ := hr.2
    obtain ⟨r₁, rs, e⟩ := List.exists_cons_of_length_eq_add_one hlen
    have hk : k3_rg σ (blk false (shiftL σ hr.1.2)) = hr.1.2 := by
      rw [e, k3_rg, k3_canon_shiftL, k3_unshift_shiftL]
    refine Subtype.ext ?_
    change (blk false (k3_rg σ (blk false (shiftL σ hr.1.2))),
      k3_rg σ (blk false (shiftL σ hr.1.2))) = hr.1
    rw [hk, hb]

/-- **Lemma P122** (v146), whole: the contraction. `𝒢` is the set of the paths `g` in
`[1, w+1]` from `a + σ` to `β` whose canonical form `D^{ρ₁}U^{ρ₂}⋯` (`k3_canon`: `blk` of it is
`g`, the factors after the first are non-empty, and it is the only such block list) has exactly
`R = R' + 1` factors; `r(g) = (ρ₁ − σ, ρ₂ − 1, …)` (`k3_rg`), `h(g) = blk D r(g)`. Then (i)
`ρ₁ ≥ σ` (`shiftL σ r(g)` is the canonical form, so `r(g) ∈ ℕ^R` without truncation), and `h(g)`
is a path in `[1, w]` from `a` to `β′` of length `|g| − σ − (R − 1)`; (ii) `g ↦ (h(g), r(g))` is
a bijection from `𝒢` onto the pairs `(h, r)` of a path `h` in `[1, w]` from `a` to `β′` and a
cutting `r` of `h` into `R` blocks; (iii) `W(g) = Σ_j t_j + (R − 1)σ + (R − 1)(R − 2)/2`; and,
with Lemma P121, the summed form `contraction`.

Scope: `w ≥ 1` (implied by `1 ≤ a ≤ w`), `σ ∈ {0, 1}`, `1 ≤ a ≤ w`, `a = w` if `σ = 1`; every
end `β′ = E` with `1 ≤ E ≤ w`, and `β = E` for `R` odd, `β = E + 1` for `R` even (the text has
`(β, β′) = (1, 1)` and `(w + 1, w)`); the summed form over any field with `Q = t²`.

[formalises: v146 Lemma P122] -/
theorem lemmaP122 {F : Type*} [Field F] (w a E : ℤ) (σ R' : ℕ) (ha : 1 ≤ a ∧ a ≤ w)
    (hσ1 : σ ≤ 1) (hσ : σ = 1 → a = w) (hE : 1 ≤ E ∧ E ≤ w) :
    (∀ g : List Bool, blk false (k3_canon false g) = g ∧
      (∀ y ∈ (k3_canon false g).tail, 1 ≤ y) ∧
      ∀ r rs, (∀ y ∈ rs, 1 ≤ y) → blk false (r :: rs) = g → k3_canon false g = r :: rs) ∧
    (∀ g, isP (w + 1) (a + σ) (E + if Even R' then 0 else 1) g →
      (k3_canon false g).length = R' + 1 →
      shiftL σ (k3_rg σ g) = k3_canon false g ∧ (k3_rg σ g).length = R' + 1 ∧
      isP w a E (blk false (k3_rg σ g)) ∧ (blk false (k3_rg σ g)).length + σ + R' = g.length ∧
      tW false 0 g = (k3_cuts (k3_rg σ g)).sum + R' * σ + R' * (R' - 1) / 2) ∧
    (∃ e : {g : List Bool // isP (w + 1) (a + σ) (E + if Even R' then 0 else 1) g ∧
        (k3_canon false g).length = R' + 1} ≃
      {hr : List Bool × List ℕ // isP w a E hr.1 ∧ hr.2.length = R' + 1 ∧ blk false hr.2 = hr.1},
      ∀ g, (e g).1 = (blk false (k3_rg σ g.1), k3_rg σ g.1)) ∧
    (∀ (t : F) (C : ℕ),
      wsum (C + σ + R') (fun g ↦ if isP (w + 1) (a + σ) (E + if Even R' then 0 else 1) g ∧
        tE false g = R' then t ^ tW false 0 g else 0) =
      t ^ (R' * σ + R'.choose 2) *
        wsum C (fun h ↦ if isP w a E h then cnt t (R' + 1) false h else 0)) := by
  have hβ : off (nxt true R') = if Even R' then 0 else 1 := by
    rw [k3_off_nxt]; simp [off]
  rw [← hβ]
  refine ⟨fun g ↦ ⟨k3_blk_canon false g, k3_canon_tail false g, fun r rs hrs hb ↦ ?_⟩,
    fun g hg hl ↦ k3_rg_facts w a E σ R' ha hσ1 hσ hE g ⟨hg, hl⟩,
    ⟨k3_conEquiv w a E σ R' ha hσ1 hσ hE, fun _ ↦ rfl⟩,
    fun t C ↦ contraction t w a E σ R' C ha hσ1 hσ hE⟩
  rw [← hb, k3_canon_blk false r rs hrs]

end MockTheta.K3
