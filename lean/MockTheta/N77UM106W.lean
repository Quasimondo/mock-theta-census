module

public import MockTheta.N77UM106D01
public import MockTheta.N77UM106D02
public import MockTheta.N77UM106D03
public import MockTheta.N77UM106D04
public import MockTheta.N77UM106D05
public import MockTheta.N77UM106D06
public import MockTheta.N77UM106D07
public import MockTheta.N77UM106D08
public import MockTheta.N77UM106D09
public import MockTheta.N77UM106D10
public import MockTheta.N77UM106D11
public import MockTheta.N77UM106D12
public import MockTheta.N77UM106D13
public import MockTheta.N77UM106D14
public import MockTheta.N77UM106D15
public import MockTheta.N77UM106D16
public import MockTheta.N77UM106D17
public import MockTheta.N77UM106D18
public import MockTheta.N77UM106D19
public import MockTheta.N77UM106D20
public import MockTheta.N77UM106D21
public import MockTheta.N77UM106D22
public import MockTheta.N77UM106D23
public import MockTheta.N77UM106D24
public import MockTheta.N77UM106D25
public import MockTheta.N77UM106D26
public import MockTheta.N77UM106D27
public import MockTheta.N77UM106D28
public import MockTheta.N77UM106D29
public import MockTheta.N77UM106D30
public import MockTheta.N77UM106D31
public import MockTheta.N77UM106D32
public import MockTheta.N77UM106E1
public import MockTheta.N77UM106E2
public import MockTheta.N77UM106E3
public import MockTheta.N77FM106W
import Mathlib.Tactic

/-!
# v261 Observation M106: the 14 failures are all failures of the search of §3

The search of §3 of v261 (check 4) runs through the odd `h ≤ 9999` and tries the primes `ℓ ∣ h` in
the order of increasing cofactor `r = h/ℓ^a` (`ℓ^a ∥ h`), until the criterion of Theorem 293 holds
at `(r, ℓ)` or `r = 1` (`n77_uu_tried h`: the pairs tried for `h`; 3600 different pairs in all).
`n77_uu_m106_search`: at every tried pair other than the 14 of `N77.n77_f106_m106_pairs` the
criterion holds in the sense of `N1.n1_Cert r ℓ` (all orbits), and each of the 14 is tried.
For `r = 3, 5, 7` this is `n77_uu_cert3`, `N1.n1_cert5`, `N1.n1_cert7`; for the 105 cofactors
`7 < r ≤ 501` the certificates of `N77UM106D01` … (`n77_uu_okC_sound`); for `(585, 17)`,
`(633, 7)`, `(693, 13)` two certificates each (`n77_uu_n1pair`); `(841, 5)` and `(1257, 5)` are
left open.
-/

@[expose] public section

namespace MockTheta.N77

open MockTheta.N1 MockTheta.N17

/-! ### The search of §3 -/

/-- Strips the factor `p` from `n`: `(n / p^a, q·p^a)` (at most `fuel` steps). -/
def n77_uu_strip (p : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, n, q => (n, q)
  | fuel + 1, n, q => if n % p = 0 then n77_uu_strip p fuel (n / p) (q * p) else (n, q)

/-- The pairs `(ℓ, ℓ^a)`, `ℓ^a ∥ n`, of an odd `n`, by trial division from `p` on. -/
def n77_uu_fac : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | fuel + 1, n, p =>
    if n = 1 then [] else if n < p * p then [(n, n)] else
    if n % p = 0 then (p, (n77_uu_strip p 20 n 1).2) ::
      n77_uu_fac fuel (n77_uu_strip p 20 n 1).1 (p + 2)
    else n77_uu_fac fuel n (p + 2)

/-- Insertion by increasing cofactor `h / ℓ^a`. -/
def n77_uu_ins (h : ℕ) (e : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [e]
  | a :: L => if h / e.2 ≤ h / a.2 then e :: a :: L else a :: n77_uu_ins h e L

/-- The pairs tried, in order, from a list `(ℓ, ℓ^a)` sorted by cofactor: `(h/ℓ^a, ℓ)` until the
first one outside the 14 failures, stopping before a cofactor `1`. -/
def n77_uu_go (h : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | e :: L => if h / e.2 = 1 then [] else
    (h / e.2, e.1) :: if n77_f106_m106_pairs.contains (h / e.2, e.1) then n77_uu_go h L else []

/-- The pairs `(r, ℓ)` tried for `h` in the search of §3 of v261. -/
def n77_uu_tried (h : ℕ) : List (ℕ × ℕ) :=
  n77_uu_go h ((n77_uu_fac 60 h 3).foldr (n77_uu_ins h) [])

/-! ### The certificates -/

/-- The certificates, by cofactor `r`. -/
def n77_uu_byR : List (ℕ × List N17Cert) :=
  [(9, n77_uu_T9), (11, n77_uu_T11), (13, n77_uu_T13), (15, n77_uu_T15), (17, n77_uu_T17), (19,
   n77_uu_T19), (21, n77_uu_T21), (23, n77_uu_T23), (25, n77_uu_T25), (27, n77_uu_T27), (29,
   n77_uu_T29), (31, n77_uu_T31), (33, n77_uu_T33), (35, n77_uu_T35), (37, n77_uu_T37), (39,
   n77_uu_T39), (41, n77_uu_T41), (43, n77_uu_T43), (45, n77_uu_T45), (47, n77_uu_T47), (49,
   n77_uu_T49), (51, n77_uu_T51), (53, n77_uu_T53), (55, n77_uu_T55), (57, n77_uu_T57), (59,
   n77_uu_T59), (61, n77_uu_T61), (63, n77_uu_T63), (65, n77_uu_T65), (67, n77_uu_T67), (69,
   n77_uu_T69), (71, n77_uu_T71), (73, n77_uu_T73), (75, n77_uu_T75), (77, n77_uu_T77), (79,
   n77_uu_T79), (81, n77_uu_T81), (83, n77_uu_T83), (85, n77_uu_T85), (87, n77_uu_T87), (89,
   n77_uu_T89), (91, n77_uu_T91), (93, n77_uu_T93), (95, n77_uu_T95), (97, n77_uu_T97), (99,
   n77_uu_T99), (105, n77_uu_T105), (109, n77_uu_T109), (111, n77_uu_T111), (115, n77_uu_T115),
   (117, n77_uu_T117), (119, n77_uu_T119), (123, n77_uu_T123), (129, n77_uu_T129), (133,
   n77_uu_T133), (135, n77_uu_T135), (141, n77_uu_T141), (143, n77_uu_T143), (145, n77_uu_T145),
   (147, n77_uu_T147), (153, n77_uu_T153), (155, n77_uu_T155), (159, n77_uu_T159), (161,
   n77_uu_T161), (163, n77_uu_T163), (165, n77_uu_T165), (171, n77_uu_T171), (175, n77_uu_T175),
   (185, n77_uu_T185), (187, n77_uu_T187), (189, n77_uu_T189), (195, n77_uu_T195), (197,
   n77_uu_T197), (203, n77_uu_T203), (205, n77_uu_T205), (207, n77_uu_T207), (209, n77_uu_T209),
   (217, n77_uu_T217), (221, n77_uu_T221), (225, n77_uu_T225), (231, n77_uu_T231), (247,
   n77_uu_T247), (253, n77_uu_T253), (255, n77_uu_T255), (261, n77_uu_T261), (271, n77_uu_T271),
   (273, n77_uu_T273), (275, n77_uu_T275), (285, n77_uu_T285), (297, n77_uu_T297), (299,
   n77_uu_T299), (315, n77_uu_T315), (319, n77_uu_T319), (323, n77_uu_T323), (325, n77_uu_T325),
   (349, n77_uu_T349), (357, n77_uu_T357), (385, n77_uu_T385), (391, n77_uu_T391), (399,
   n77_uu_T399), (411, n77_uu_T411), (429, n77_uu_T429), (455, n77_uu_T455), (495, n77_uu_T495),
   (501, n77_uu_T501)]

theorem n77_uu_byR_ok : ∀ e ∈ n77_uu_byR, n77_uu_AllOk e.2 := by
  simp only [n77_uu_byR, List.forall_mem_cons]
  exact ⟨n77_uu_T9_ok, n77_uu_T11_ok, n77_uu_T13_ok, n77_uu_T15_ok, n77_uu_T17_ok,
    n77_uu_T19_ok, n77_uu_T21_ok, n77_uu_T23_ok, n77_uu_T25_ok, n77_uu_T27_ok, n77_uu_T29_ok,
    n77_uu_T31_ok, n77_uu_T33_ok, n77_uu_T35_ok, n77_uu_T37_ok, n77_uu_T39_ok, n77_uu_T41_ok,
    n77_uu_T43_ok, n77_uu_T45_ok, n77_uu_T47_ok, n77_uu_T49_ok, n77_uu_T51_ok, n77_uu_T53_ok,
    n77_uu_T55_ok, n77_uu_T57_ok, n77_uu_T59_ok, n77_uu_T61_ok, n77_uu_T63_ok, n77_uu_T65_ok,
    n77_uu_T67_ok, n77_uu_T69_ok, n77_uu_T71_ok, n77_uu_T73_ok, n77_uu_T75_ok, n77_uu_T77_ok,
    n77_uu_T79_ok, n77_uu_T81_ok, n77_uu_T83_ok, n77_uu_T85_ok, n77_uu_T87_ok, n77_uu_T89_ok,
    n77_uu_T91_ok, n77_uu_T93_ok, n77_uu_T95_ok, n77_uu_T97_ok, n77_uu_T99_ok, n77_uu_T105_ok,
    n77_uu_T109_ok, n77_uu_T111_ok, n77_uu_T115_ok, n77_uu_T117_ok, n77_uu_T119_ok,
    n77_uu_T123_ok, n77_uu_T129_ok, n77_uu_T133_ok, n77_uu_T135_ok, n77_uu_T141_ok,
    n77_uu_T143_ok, n77_uu_T145_ok, n77_uu_T147_ok, n77_uu_T153_ok, n77_uu_T155_ok,
    n77_uu_T159_ok, n77_uu_T161_ok, n77_uu_T163_ok, n77_uu_T165_ok, n77_uu_T171_ok,
    n77_uu_T175_ok, n77_uu_T185_ok, n77_uu_T187_ok, n77_uu_T189_ok, n77_uu_T195_ok,
    n77_uu_T197_ok, n77_uu_T203_ok, n77_uu_T205_ok, n77_uu_T207_ok, n77_uu_T209_ok,
    n77_uu_T217_ok, n77_uu_T221_ok, n77_uu_T225_ok, n77_uu_T231_ok, n77_uu_T247_ok,
    n77_uu_T253_ok, n77_uu_T255_ok, n77_uu_T261_ok, n77_uu_T271_ok, n77_uu_T273_ok,
    n77_uu_T275_ok, n77_uu_T285_ok, n77_uu_T297_ok, n77_uu_T299_ok, n77_uu_T315_ok,
    n77_uu_T319_ok, n77_uu_T323_ok, n77_uu_T325_ok, n77_uu_T349_ok, n77_uu_T357_ok,
    n77_uu_T385_ok, n77_uu_T391_ok, n77_uu_T399_ok, n77_uu_T411_ok, n77_uu_T429_ok,
    n77_uu_T455_ok, n77_uu_T495_ok, n77_uu_T501_ok, List.forall_mem_nil _⟩

/-- The certificates for the cofactor `r`. -/
def n77_uu_find (r : ℕ) : List (ℕ × List N17Cert) → List N17Cert
  | [] => []
  | e :: L => if e.1 = r then e.2 else n77_uu_find r L

lemma n77_uu_find_mem {r : ℕ} {C : N17Cert} :
    ∀ {L : List (ℕ × List N17Cert)}, C ∈ n77_uu_find r L → ∃ e ∈ L, C ∈ e.2
  | [], h => absurd h List.not_mem_nil
  | e :: L, h => by
    unfold n77_uu_find at h
    split_ifs at h
    · exact ⟨e, List.mem_cons_self .., h⟩
    · obtain ⟨e', he', h'⟩ := n77_uu_find_mem h
      exact ⟨e', List.mem_cons_of_mem _ he', h'⟩

/-- The pairs certified by two certificates (`N77UM106E1` …). -/
def n77_uu_grp : List (ℕ × ℕ) := [(585, 17), (633, 7), (693, 13)]

lemma n77_uu_grp_ok {p : ℕ × ℕ} (h : p ∈ n77_uu_grp) : n1_Cert p.1 p.2 := by
  simp only [n77_uu_grp, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact n77_uu_n1_585_17
  · exact n77_uu_n1_633_7
  · exact n77_uu_n1_693_13

/-- The two tried pairs not certified here (`r = 841, 1257`; the certificates would need numbers
beyond the size the kernel computes with). -/
def n77_uu_open : List (ℕ × ℕ) := [(841, 5), (1257, 5)]

/-- The check of a tried pair: one of the 14 failures, one of the two pairs of `n77_uu_open`, or
`r = 3, 5, 7` with `ℓ` prime to `2`, `29`, `2·338687`, or certificates. -/
def n77_uu_pass (p : ℕ × ℕ) : Bool :=
  n77_f106_m106_pairs.contains p || n77_uu_open.contains p || n77_uu_grp.contains p ||
    (p.1 == 3 && Nat.gcd 2 p.2 == 1) ||
    (p.1 == 5 && Nat.gcd 29 p.2 == 1) || (p.1 == 7 && Nat.gcd 677374 p.2 == 1) ||
    (n77_uu_find p.1 n77_uu_byR).any fun C ↦ C.r == p.1 && C.l == p.2

lemma n77_uu_pass_sound {p : ℕ × ℕ} (h : n77_uu_pass p = true) :
    p ∈ n77_f106_m106_pairs ∨ p ∈ n77_uu_open ∨ n1_Cert p.1 p.2 := by
  obtain ⟨r, l⟩ := p
  simp only [n77_uu_pass, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem,
    List.any_eq_true] at h
  rcases h with (((((h | h) | h) | ⟨rfl, h⟩) | ⟨rfl, h⟩) | ⟨rfl, h⟩) | ⟨C, hC, rfl, rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (n77_uu_grp_ok h))
  · exact Or.inr (Or.inr (n77_uu_cert3 h))
  · exact Or.inr (Or.inr (n1_cert5 h))
  · exact Or.inr (Or.inr (n1_cert7 h))
  · obtain ⟨e, he, hCe⟩ := n77_uu_find_mem hC
    exact Or.inr (Or.inr (n77_uu_okC_sound (n77_uu_byR_ok e he C hCe)))

set_option maxRecDepth 100000 in
lemma n77_uu_search_chk :
    ((List.range 4999).all fun i ↦ (n77_uu_tried (2 * i + 3)).all n77_uu_pass) = true := by
  decide +kernel

/-- Witnesses `h` at which the 14 failures are tried. -/
def n77_uu_wit : List ℕ :=
  [145, 6285, 861, 3507, 4431, 1081, 8725, 1431, 2943, 7317, 6683, 9653, 2793, 9453]

lemma n77_uu_wit_chk : ((n77_f106_m106_pairs.zip n77_uu_wit).all fun e ↦
    e.2 % 2 == 1 && e.2 ≤ 9999 && (n77_uu_tried e.2).contains e.1) = true ∧
    n77_f106_m106_pairs.length = n77_uu_wit.length := by
  decide +kernel

/-- **v261 Observation M106, exhaustiveness of the list of failures.** In the search of §3 (check
4) of v261, which tries for each odd `3 ≤ h ≤ 9999` the primes `ℓ ∣ h` in the order of increasing
cofactor `r = h/ℓ^a` until the criterion of Theorem 293 holds (`n77_uu_tried h`), the criterion
holds at every tried pair `(r, ℓ)` other than the 14 pairs of §3 and the two pairs `(841, 5)`,
`(1257, 5)` (in the sense of `N1.n1_Cert r ℓ`: `A_r`, `B_r` have no common root at an element of
order `r` over any ring with `ℓ = 0`); each of the 14 is tried, and fails there
(`N77.n77_f106_m106`).

Scope: "the criterion holds" is `N1.n1_Cert r ℓ` (`ℓ ∤ N_r`); `N_r` itself is not defined. Not
formalised: the pairs `(841, 5)` and `(1257, 5)` (they pass in the python mirror of the checker,
but the certificates, even for one Frobenius orbit of degree `406` or `418`, need numbers beyond
the size the kernel computes with); "the 14 pairs with `ℓ·r ≤ 9999`" for pairs outside the search
(3600 pairs).
[formalises: v261 Observation M106 (completeness of the failure list, but for two pairs)] -/
theorem n77_uu_m106_search :
    (∀ h : ℕ, Odd h → 3 ≤ h → h ≤ 9999 → ∀ p ∈ n77_uu_tried h,
      p ∈ n77_f106_m106_pairs ∨ p ∈ n77_uu_open ∨ n1_Cert p.1 p.2) ∧
    (∀ e ∈ n77_f106_m106_pairs, (∃ h : ℕ, Odd h ∧ h ≤ 9999 ∧ e ∈ n77_uu_tried h) ∧
      ¬ n1_Cert e.1 e.2) := by
  refine ⟨fun h hodd h3 h9 p hp ↦ ?_, fun e he ↦ ⟨?_, n77_f106_m106.1 e he⟩⟩
  · have hc := n77_uu_search_chk
    simp only [List.all_eq_true, List.mem_range] at hc
    obtain ⟨k, rfl⟩ := hodd
    exact n77_uu_pass_sound (hc (k - 1) (by omega) p (by
      rw [show 2 * (k - 1) + 3 = 2 * k + 1 by omega]; exact hp))
  · obtain ⟨hc, hlen⟩ := n77_uu_wit_chk
    simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.contains_iff_mem] at hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hmem : (n77_f106_m106_pairs[i], n77_uu_wit[i]'(hlen ▸ hi)) ∈
        n77_f106_m106_pairs.zip n77_uu_wit := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp only [List.length_zip, lt_min_iff]; exact ⟨hi, hlen ▸ hi⟩, by simp⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc _ hmem
    exact ⟨_, Nat.odd_iff.2 h1, h2, h3⟩

end MockTheta.N77

end
