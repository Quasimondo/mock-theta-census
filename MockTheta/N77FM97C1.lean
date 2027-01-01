module

public import MockTheta.N77FM97B
import Mathlib.Tactic

/-!
# v234 Observation M97 (b): certificates `|W_j| ≥ 0.0547` for odd `3 ≤ m ≤ 49`

Each `n77_f_wc_m_i` checks a few residues `h ≤ m/2` (the others follow by conjugation,
`n77_f_wb_of_chunks`); `n77_f_wcm_m` collects them with the covering condition.
-/

@[expose] public section

namespace MockTheta.N77

theorem n77_f_wc_3_0 :
    n77_f_wb_chk 3 289852398349132992859400142145121244703
      289852398349132992859400142145121244708 18613445470575333951446591026517721166
      [1] = true := by
  decide +kernel

theorem n77_f_wcm_3 : ∃ lo hi : ℕ, ∃ Ls : List (List ℕ),
    Ls.all (n77_f_wb_chk 3 lo hi 18613445470575333951446591026517721166) = true ∧
    ∀ h < 3, h.Coprime 3 → ∃ L ∈ Ls, h ∈ L ∨ 3 - h ∈ L := by
  refine ⟨289852398349132992859400142145121244703,
    289852398349132992859400142145121244708, ?_⟩
  refine ⟨[[1]], ?_, ?_⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      n77_f_wc_3_0, and_self]
  · decide +kernel

theorem n77_f_wc_5_0 :
    n77_f_wb_chk 5 309059371394198063187712193067373652957
      309059371394198063187712193067373652962 18613445470575333951446591026517721166
      [1,2] = true := by
  decide +kernel

theorem n77_f_wcm_5 : ∃ lo hi : ℕ, ∃ Ls : List (List ℕ),
    Ls.all (n77_f_wb_chk 5 lo hi 18613445470575333951446591026517721166) = true ∧
    ∀ h < 5, h.Coprime 5 → ∃ L ∈ Ls, h ∈ L ∨ 5 - h ∈ L := by
  refine ⟨309059371394198063187712193067373652957,
    309059371394198063187712193067373652962, ?_⟩
  refine ⟨[[1,2]], ?_, ?_⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      n77_f_wc_5_0, and_self]
  · decide +kernel

theorem n77_f_wc_7_0 :
    n77_f_wb_chk 7 317675752846062962385896910216603807728
      317675752846062962385896910216603807733 18613445470575333951446591026517721166
      [1,2,3] = true := by
  decide +kernel

theorem n77_f_wcm_7 : ∃ lo hi : ℕ, ∃ Ls : List (List ℕ),
    Ls.all (n77_f_wb_chk 7 lo hi 18613445470575333951446591026517721166) = true ∧
    ∀ h < 7, h.Coprime 7 → ∃ L ∈ Ls, h ∈ L ∨ 7 - h ∈ L := by
  refine ⟨317675752846062962385896910216603807728,
    317675752846062962385896910216603807733, ?_⟩
  refine ⟨[[1,2,3]], ?_, ?_⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      n77_f_wc_7_0, and_self]
  · decide +kernel

theorem n77_f_wc_9_0 :
    n77_f_wb_chk 9 322566005439995485661264407952716625048
      322566005439995485661264407952716625053 18613445470575333951446591026517721166
      [1,2,4] = true := by
  decide +kernel

theorem n77_f_wcm_9 : ∃ lo hi : ℕ, ∃ Ls : List (List ℕ),
    Ls.all (n77_f_wb_chk 9 lo hi 18613445470575333951446591026517721166) = true ∧
    ∀ h < 9, h.Coprime 9 → ∃ L ∈ Ls, h ∈ L ∨ 9 - h ∈ L := by
  refine ⟨322566005439995485661264407952716625048,
    322566005439995485661264407952716625053, ?_⟩
  refine ⟨[[1,2,4]], ?_, ?_⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      n77_f_wc_9_0, and_self]
  · decide +kernel

theorem n77_f_wc_11_0 :
    n77_f_wb_chk 11 325717106882323967778104672147091992102
      325717106882323967778104672147091992107 18613445470575333951446591026517721166
      [1,2,3,4,5] = true := by
  decide +kernel

theorem n77_f_wcm_11 : ∃ lo hi : ℕ, ∃ Ls : List (List ℕ),
    Ls.all (n77_f_wb_chk 11 lo hi 18613445470575333951446591026517721166) = true ∧
    ∀ h < 11, h.Coprime 11 → ∃ L ∈ Ls, h ∈ L ∨ 11 - h ∈ L := by
  refine ⟨325717106882323967778104672147091992102,
    325717106882323967778104672147091992107, ?_⟩
  refine ⟨[[1,2,3,4,5]], ?_, ?_⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      n77_f_wc_11_0, and_self]
  · decide +kernel

theorem n77_f_wc_13_0 :
    n77_f_wb_chk 13 327916653087145111928684735411080854044
      327916653087145111928684735411080854049 18613445470575333951446591026517721166
      [1,2,3,4,5,6] = true := by
  decide +kernel

theorem n77_f_wcm_13 : ∃ lo hi : ℕ, ∃ Ls : List (List ℕ),
    Ls.all (n77_f_wb_chk 13 lo hi 18613445470575333951446591026517721166) = true ∧
    ∀ h < 13, h.Coprime 13 → ∃ L ∈ Ls, h ∈ L ∨ 13 - h ∈ L := by
  refine ⟨327916653087145111928684735411080854044,
    327916653087145111928684735411080854049, ?_⟩
  refine ⟨[[1,2,3,4,5,6]], ?_, ?_⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      n77_f_wc_13_0, and_self]
  · decide +kernel

theorem n77_f_wc_15_0 :
    n77_f_wb_chk 15 329539088137969739915866627977238544839
      329539088137969739915866627977238544844 18613445470575333951446591026517721166
      [1,2,4,7] = true := by
  decide +kernel

theorem n77_f_wcm_15 : ∃ lo hi : ℕ, ∃ Ls : List (List ℕ),
    Ls.all (n77_f_wb_chk 15 lo hi 18613445470575333951446591026517721166) = true ∧
    ∀ h < 15, h.Coprime 15 → ∃ L ∈ Ls, h ∈ L ∨ 15 - h ∈ L := by
  refine ⟨329539088137969739915866627977238544839,
    329539088137969739915866627977238544844, ?_⟩
  refine ⟨[[1,2,4,7]], ?_, ?_⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      n77_f_wc_15_0, and_self]
  · decide +kernel

theorem n77_f_wc_17_0 :
    n77_f_wb_chk 17 330785188031591208510196627375104330682
      330785188031591208510196627375104330687 18613445470575333951446591026517721166
      [1,2,3,4,5,6,7,8] = true := by
  decide +kernel

theorem n77_f_wcm_17 : ∃ lo hi : ℕ, ∃ Ls : List (List ℕ),
    Ls.all (n77_f_wb_chk 17 lo hi 18613445470575333951446591026517721166) = true ∧
    ∀ h < 17, h.Coprime 17 → ∃ L ∈ Ls, h ∈ L ∨ 17 - h ∈ L := by
  refine ⟨330785188031591208510196627375104330682,
    330785188031591208510196627375104330687, ?_⟩
  refine ⟨[[1,2,3,4,5,6,7,8]], ?_, ?_⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      n77_f_wc_17_0, and_self]
  · decide +kernel

theorem n77_f_wc_19_0 :
    n77_f_wb_chk 19 331772278594545043993568920577467637951
      331772278594545043993568920577467637956 18613445470575333951446591026517721166
      [1,2,3,4,5,6,7,8,9] = true := by
  decide +kernel

theorem n77_f_wcm_19 : ∃ lo hi : ℕ, ∃ Ls : List (List ℕ),
    Ls.all (n77_f_wb_chk 19 lo hi 18613445470575333951446591026517721166) = true ∧
    ∀ h < 19, h.Coprime 19 → ∃ L ∈ Ls, h ∈ L ∨ 19 - h ∈ L := by
  refine ⟨331772278594545043993568920577467637951,
    331772278594545043993568920577467637956, ?_⟩
  refine ⟨[[1,2,3,4,5,6,7,8,9]], ?_, ?_⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      n77_f_wc_19_0, and_self]
  · decide +kernel

theorem n77_f_wc_21_0 :
    n77_f_wb_chk 21 332573508905000849590017266339257569619
      332573508905000849590017266339257569624 18613445470575333951446591026517721166
      [1,2,4,5,8,10] = true := by
  decide +kernel

theorem n77_f_wcm_21 : ∃ lo hi : ℕ, ∃ Ls : List (List ℕ),
    Ls.all (n77_f_wb_chk 21 lo hi 18613445470575333951446591026517721166) = true ∧
    ∀ h < 21, h.Coprime 21 → ∃ L ∈ Ls, h ∈ L ∨ 21 - h ∈ L := by
  refine ⟨332573508905000849590017266339257569619,
    332573508905000849590017266339257569624, ?_⟩
  refine ⟨[[1,2,4,5,8,10]], ?_, ?_⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      n77_f_wc_21_0, and_self]
  · decide +kernel

theorem n77_f_wc_23_0 :
    n77_f_wb_chk 23 333236854068356466515600733689703537313
      333236854068356466515600733689703537318 18613445470575333951446591026517721166
      [1,2,3,4,5,6,7,8,9,10,11] = true := by
  decide +kernel

theorem n77_f_wcm_23 : ∃ lo hi : ℕ, ∃ Ls : List (List ℕ),
    Ls.all (n77_f_wb_chk 23 lo hi 18613445470575333951446591026517721166) = true ∧
    ∀ h < 23, h.Coprime 23 → ∃ L ∈ Ls, h ∈ L ∨ 23 - h ∈ L := by
  refine ⟨333236854068356466515600733689703537313,
    333236854068356466515600733689703537318, ?_⟩
  refine ⟨[[1,2,3,4,5,6,7,8,9,10,11]], ?_, ?_⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      n77_f_wc_23_0, and_self]
  · decide +kernel

theorem n77_f_wc_25_0 :
    n77_f_wb_chk 25 333795086385750555619480984720858051581
      333795086385750555619480984720858051586 18613445470575333951446591026517721166
      [1,2,3,4,6,7,8,9,11,12] = true := by
  decide +kernel

theorem n77_f_wcm_25 : ∃ lo hi : ℕ, ∃ Ls : List (List ℕ),
    Ls.all (n77_f_wb_chk 25 lo hi 18613445470575333951446591026517721166) = true ∧
    ∀ h < 25, h.Coprime 25 → ∃ L ∈ Ls, h ∈ L ∨ 25 - h ∈ L := by
  refine ⟨333795086385750555619480984720858051581,
    333795086385750555619480984720858051586, ?_⟩
  refine ⟨[[1,2,3,4,6,7,8,9,11,12]], ?_, ?_⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      n77_f_wc_25_0, and_self]
  · decide +kernel

theorem n77_f_wc_27_0 :
    n77_f_wb_chk 27 334271355151870013303466868390694554948
      334271355151870013303466868390694554953 18613445470575333951446591026517721166
      [1,2,4,5,7,8,10,11,13] = true := by
  decide +kernel

theorem n77_f_wcm_27 : ∃ lo hi : ℕ, ∃ Ls : List (List ℕ),
    Ls.all (n77_f_wb_chk 27 lo hi 18613445470575333951446591026517721166) = true ∧
    ∀ h < 27, h.Coprime 27 → ∃ L ∈ Ls, h ∈ L ∨ 27 - h ∈ L := by
  refine ⟨334271355151870013303466868390694554948,
    334271355151870013303466868390694554953, ?_⟩
  refine ⟨[[1,2,4,5,7,8,10,11,13]], ?_, ?_⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      n77_f_wc_27_0, and_self]
  · decide +kernel

theorem n77_f_wc_29_0 :
    n77_f_wb_chk 29 334682477059853094069803635362359765851
      334682477059853094069803635362359765856 18613445470575333951446591026517721166
      [1,2,3,4,5,6,7,8,9,10,11,12,13,14] = true := by
  decide +kernel

theorem n77_f_wcm_29 : ∃ lo hi : ℕ, ∃ Ls : List (List ℕ),
    Ls.all (n77_f_wb_chk 29 lo hi 18613445470575333951446591026517721166) = true ∧
    ∀ h < 29, h.Coprime 29 → ∃ L ∈ Ls, h ∈ L ∨ 29 - h ∈ L := by
  refine ⟨334682477059853094069803635362359765851,
    334682477059853094069803635362359765856, ?_⟩
  refine ⟨[[1,2,3,4,5,6,7,8,9,10,11,12,13,14]], ?_, ?_⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      n77_f_wc_29_0, and_self]
  · decide +kernel

theorem n77_f_wc_31_0 :
    n77_f_wb_chk 31 335040962942020888406409514465522310264
      335040962942020888406409514465522310269 18613445470575333951446591026517721166
      [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] = true := by
  decide +kernel

theorem n77_f_wcm_31 : ∃ lo hi : ℕ, ∃ Ls : List (List ℕ),
    Ls.all (n77_f_wb_chk 31 lo hi 18613445470575333951446591026517721166) = true ∧
    ∀ h < 31, h.Coprime 31 → ∃ L ∈ Ls, h ∈ L ∨ 31 - h ∈ L := by
  refine ⟨335040962942020888406409514465522310264,
    335040962942020888406409514465522310269, ?_⟩
  refine ⟨[[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]], ?_, ?_⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      n77_f_wc_31_0, and_self]
  · decide +kernel

theorem n77_f_wc_33_0 :
    n77_f_wb_chk 33 335356312964366772358574232077608643542
      335356312964366772358574232077608643547 18613445470575333951446591026517721166
      [1,2,4,5,7,8,10,13,14,16] = true := by
  decide +kernel

theorem n77_f_wcm_33 : ∃ lo hi : ℕ, ∃ Ls : List (List ℕ),
    Ls.all (n77_f_wb_chk 33 lo hi 18613445470575333951446591026517721166) = true ∧
    ∀ h < 33, h.Coprime 33 → ∃ L ∈ Ls, h ∈ L ∨ 33 - h ∈ L := by
  refine ⟨335356312964366772358574232077608643542,
    335356312964366772358574232077608643547, ?_⟩
  refine ⟨[[1,2,4,5,7,8,10,13,14,16]], ?_, ?_⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      n77_f_wc_33_0, and_self]
  · decide +kernel

theorem n77_f_wc_35_0 :
    n77_f_wb_chk 35 335635870847215203782034081641342301621
      335635870847215203782034081641342301626 18613445470575333951446591026517721166
      [1,2,3,4,6,8,9,11,12,13,16,17] = true := by
  decide +kernel

theorem n77_f_wcm_35 : ∃ lo hi : ℕ, ∃ Ls : List (List ℕ),
    Ls.all (n77_f_wb_chk 35 lo hi 18613445470575333951446591026517721166) = true ∧
    ∀ h < 35, h.Coprime 35 → ∃ L ∈ Ls, h ∈ L ∨ 35 - h ∈ L := by
  refine ⟨335635870847215203782034081641342301621,
    335635870847215203782034081641342301626, ?_⟩
  refine ⟨[[1,2,3,4,6,8,9,11,12,13,16,17]], ?_, ?_⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      n77_f_wc_35_0, and_self]
  · decide +kernel

theorem n77_f_wc_37_0 :
    n77_f_wb_chk 37 335885402864833742492078228208894195849
      335885402864833742492078228208894195854 18613445470575333951446591026517721166
      [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] = true := by
  decide +kernel

theorem n77_f_wc_37_1 :
    n77_f_wb_chk 37 335885402864833742492078228208894195849
      335885402864833742492078228208894195854 18613445470575333951446591026517721166
      [16,17,18] = true := by
  decide +kernel

theorem n77_f_wcm_37 : ∃ lo hi : ℕ, ∃ Ls : List (List ℕ),
    Ls.all (n77_f_wb_chk 37 lo hi 18613445470575333951446591026517721166) = true ∧
    ∀ h < 37, h.Coprime 37 → ∃ L ∈ Ls, h ∈ L ∨ 37 - h ∈ L := by
  refine ⟨335885402864833742492078228208894195849,
    335885402864833742492078228208894195854, ?_⟩
  refine ⟨[[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15], [16,17,18]], ?_, ?_⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      n77_f_wc_37_0, n77_f_wc_37_1, and_self]
  · decide +kernel

theorem n77_f_wc_39_0 :
    n77_f_wb_chk 39 336109499802849112496529991698934102731
      336109499802849112496529991698934102736 18613445470575333951446591026517721166
      [1,2,4,5,7,8,10,11,14,16,17,19] = true := by
  decide +kernel

theorem n77_f_wcm_39 : ∃ lo hi : ℕ, ∃ Ls : List (List ℕ),
    Ls.all (n77_f_wb_chk 39 lo hi 18613445470575333951446591026517721166) = true ∧
    ∀ h < 39, h.Coprime 39 → ∃ L ∈ Ls, h ∈ L ∨ 39 - h ∈ L := by
  refine ⟨336109499802849112496529991698934102731,
    336109499802849112496529991698934102736, ?_⟩
  refine ⟨[[1,2,4,5,7,8,10,11,14,16,17,19]], ?_, ?_⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      n77_f_wc_39_0, and_self]
  · decide +kernel

theorem n77_f_wc_41_0 :
    n77_f_wb_chk 41 336311861967288058677608251018696008295
      336311861967288058677608251018696008300 18613445470575333951446591026517721166
      [1,2,3,4,5,6,7,8,9,10,11,12] = true := by
  decide +kernel

theorem n77_f_wc_41_1 :
    n77_f_wb_chk 41 336311861967288058677608251018696008295
      336311861967288058677608251018696008300 18613445470575333951446591026517721166
      [13,14,15,16,17,18,19,20] = true := by
  decide +kernel

theorem n77_f_wcm_41 : ∃ lo hi : ℕ, ∃ Ls : List (List ℕ),
    Ls.all (n77_f_wb_chk 41 lo hi 18613445470575333951446591026517721166) = true ∧
    ∀ h < 41, h.Coprime 41 → ∃ L ∈ Ls, h ∈ L ∨ 41 - h ∈ L := by
  refine ⟨336311861967288058677608251018696008295,
    336311861967288058677608251018696008300, ?_⟩
  refine ⟨[[1,2,3,4,5,6,7,8,9,10,11,12], [13,14,15,16,17,18,19,20]], ?_, ?_⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      n77_f_wc_41_0, n77_f_wc_41_1, and_self]
  · decide +kernel

theorem n77_f_wc_43_0 :
    n77_f_wb_chk 43 336495505105678530413854162783525700018
      336495505105678530413854162783525700023 18613445470575333951446591026517721166
      [1,2,3,4,5,6,7,8,9,10,11] = true := by
  decide +kernel

theorem n77_f_wc_43_1 :
    n77_f_wb_chk 43 336495505105678530413854162783525700018
      336495505105678530413854162783525700023 18613445470575333951446591026517721166
      [12,13,14,15,16,17,18,19,20,21] = true := by
  decide +kernel

theorem n77_f_wcm_43 : ∃ lo hi : ℕ, ∃ Ls : List (List ℕ),
    Ls.all (n77_f_wb_chk 43 lo hi 18613445470575333951446591026517721166) = true ∧
    ∀ h < 43, h.Coprime 43 → ∃ L ∈ Ls, h ∈ L ∨ 43 - h ∈ L := by
  refine ⟨336495505105678530413854162783525700018,
    336495505105678530413854162783525700023, ?_⟩
  refine ⟨[[1,2,3,4,5,6,7,8,9,10,11], [12,13,14,15,16,17,18,19,20,21]], ?_, ?_⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      n77_f_wc_43_0, n77_f_wc_43_1, and_self]
  · decide +kernel

theorem n77_f_wc_45_0 :
    n77_f_wb_chk 45 336662911712207327002829623973508083036
      336662911712207327002829623973508083041 18613445470575333951446591026517721166
      [1,2,4,7,8,11,13,14,16,17] = true := by
  decide +kernel

theorem n77_f_wc_45_1 :
    n77_f_wb_chk 45 336662911712207327002829623973508083036
      336662911712207327002829623973508083041 18613445470575333951446591026517721166
      [19,22] = true := by
  decide +kernel

theorem n77_f_wcm_45 : ∃ lo hi : ℕ, ∃ Ls : List (List ℕ),
    Ls.all (n77_f_wb_chk 45 lo hi 18613445470575333951446591026517721166) = true ∧
    ∀ h < 45, h.Coprime 45 → ∃ L ∈ Ls, h ∈ L ∨ 45 - h ∈ L := by
  refine ⟨336662911712207327002829623973508083036,
    336662911712207327002829623973508083041, ?_⟩
  refine ⟨[[1,2,4,7,8,11,13,14,16,17], [19,22]], ?_, ?_⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      n77_f_wc_45_0, n77_f_wc_45_1, and_self]
  · decide +kernel

theorem n77_f_wc_47_0 :
    n77_f_wb_chk 47 336816143901284811777394834421356818472
      336816143901284811777394834421356818477 18613445470575333951446591026517721166
      [1,2,3,4,5,6,7,8,9] = true := by
  decide +kernel

theorem n77_f_wc_47_1 :
    n77_f_wb_chk 47 336816143901284811777394834421356818472
      336816143901284811777394834421356818477 18613445470575333951446591026517721166
      [10,11,12,13,14,15,16,17,18] = true := by
  decide +kernel

theorem n77_f_wc_47_2 :
    n77_f_wb_chk 47 336816143901284811777394834421356818472
      336816143901284811777394834421356818477 18613445470575333951446591026517721166
      [19,20,21,22,23] = true := by
  decide +kernel

theorem n77_f_wcm_47 : ∃ lo hi : ℕ, ∃ Ls : List (List ℕ),
    Ls.all (n77_f_wb_chk 47 lo hi 18613445470575333951446591026517721166) = true ∧
    ∀ h < 47, h.Coprime 47 → ∃ L ∈ Ls, h ∈ L ∨ 47 - h ∈ L := by
  refine ⟨336816143901284811777394834421356818472,
    336816143901284811777394834421356818477, ?_⟩
  refine ⟨[[1,2,3,4,5,6,7,8,9], [10,11,12,13,14,15,16,17,18], [19,20,21,22,23]], ?_, ?_⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      n77_f_wc_47_0, n77_f_wc_47_1, n77_f_wc_47_2, and_self]
  · decide +kernel

theorem n77_f_wc_49_0 :
    n77_f_wb_chk 49 336956928775475084488953087004067120832
      336956928775475084488953087004067120837 18613445470575333951446591026517721166
      [1,2,3,4,5,6,8,9] = true := by
  decide +kernel

theorem n77_f_wc_49_1 :
    n77_f_wb_chk 49 336956928775475084488953087004067120832
      336956928775475084488953087004067120837 18613445470575333951446591026517721166
      [10,11,12,13,15,16,17,18] = true := by
  decide +kernel

theorem n77_f_wc_49_2 :
    n77_f_wb_chk 49 336956928775475084488953087004067120832
      336956928775475084488953087004067120837 18613445470575333951446591026517721166
      [19,20,22,23,24] = true := by
  decide +kernel

theorem n77_f_wcm_49 : ∃ lo hi : ℕ, ∃ Ls : List (List ℕ),
    Ls.all (n77_f_wb_chk 49 lo hi 18613445470575333951446591026517721166) = true ∧
    ∀ h < 49, h.Coprime 49 → ∃ L ∈ Ls, h ∈ L ∨ 49 - h ∈ L := by
  refine ⟨336956928775475084488953087004067120832,
    336956928775475084488953087004067120837, ?_⟩
  refine ⟨[[1,2,3,4,5,6,8,9], [10,11,12,13,15,16,17,18], [19,20,22,23,24]], ?_, ?_⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      n77_f_wc_49_0, n77_f_wc_49_1, n77_f_wc_49_2, and_self]
  · decide +kernel

end MockTheta.N77
