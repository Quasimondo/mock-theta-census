module

public import MockTheta.N77FM106M
import Mathlib.Tactic

/-!
# v261 Observation M106: the pairs at which the criterion of Theorem 293 fails

For each pair `(r, ℓ)` named in Observation M106 (the 14 failures with `ℓ·r ≤ 9999` and the
primes found in `N_r` for `r ≤ 15`): an element `x` of order `r` in `𝔽_{ℓ^f}` (`f = ord_r ℓ`,
computed in the models `n77_f106_M2`, `n77_f106_M3`), `u = x⁻¹`, and a common root `t` of `A_r`,
`B_r`;
so `¬ n1_Cert r ℓ`, i.e. `ℓ ∣ N_r` (`N1.n1_Cert` is the condition `ℓ ∤ N_r` of the text, in the form
"no common root of `A_r`, `B_r` over any ring with `ℓ = 0`"). The data were computed in python.
-/

@[expose] public section

namespace MockTheta.N77

open MockTheta.N1

lemma n77_f106_hws {r : ℕ} {L : List ℕ} (hr : 0 < r)
    (h : ∀ q < r + 1, q.Prime → q ∣ r → q ∈ L) : ∀ q, q.Prime → q ∣ r → q ∈ L :=
  fun q hq hqr ↦ h q (Nat.lt_succ_of_le (Nat.le_of_dvd hr hqr)) hq hqr

/-- The criterion of Theorem 293 fails at `(r, ℓ) = (5, 29)`. -/
theorem n77_f106_fail_5_29 : ¬ n1_Cert 5 29 :=
  n77_f106_notCert2 (n := 2) (by norm_num) (by norm_num)
    (n77_f106_hws (by norm_num) (by decide +kernel))
    (x := (17, 12)) (u := (17, 17)) (t := (14, 5))
    (ws := [(5, (14, 4))]) (by decide +kernel)

/-- The criterion of Theorem 293 fails at `(r, ℓ) = (15, 419)`. -/
theorem n77_f106_fail_15_419 : ¬ n1_Cert 15 419 :=
  n77_f106_notCert2 (n := 2) (by norm_num) (by norm_num)
    (n77_f106_hws (by norm_num) (by decide +kernel))
    (x := (267, 345)) (u := (267, 74)) (t := (333, 312))
    (ws := [(3, (209, 232)), (5, (209, 246))]) (by decide +kernel)

/-- The criterion of Theorem 293 fails at `(r, ℓ) = (21, 41)`. -/
theorem n77_f106_fail_21_41 : ¬ n1_Cert 21 41 :=
  n77_f106_notCert2 (n := 3) (by norm_num) (by norm_num)
    (n77_f106_hws (by norm_num) (by decide +kernel))
    (x := (31, 22)) (u := (31, 19)) (t := (11, 9))
    (ws := [(3, (20, 22)), (7, (20, 14))]) (by decide +kernel)

/-- The criterion of Theorem 293 fails at `(r, ℓ) = (21, 167)`. -/
theorem n77_f106_fail_21_167 : ¬ n1_Cert 21 167 :=
  n77_f106_notCert2 (n := 5) (by norm_num) (by norm_num)
    (n77_f106_hws (by norm_num) (by decide +kernel))
    (x := (18, 76)) (u := (18, 91)) (t := (27, 43))
    (ws := [(3, (83, 8)), (7, (83, 13))]) (by decide +kernel)

/-- The criterion of Theorem 293 fails at `(r, ℓ) = (21, 211)`. -/
theorem n77_f106_fail_21_211 : ¬ n1_Cert 21 211 :=
  n77_f106_notCert2 (n := 0) (by norm_num) (by norm_num)
    (n77_f106_hws (by norm_num) (by decide +kernel))
    (x := (161, 0)) (u := (173, 0)) (t := (20, 0))
    (ws := [(3, (145, 0)), (7, (64, 0))]) (by decide +kernel)

/-- The criterion of Theorem 293 fails at `(r, ℓ) = (23, 47)`. -/
theorem n77_f106_fail_23_47 : ¬ n1_Cert 23 47 :=
  n77_f106_notCert2 (n := 0) (by norm_num) (by norm_num)
    (n77_f106_hws (by norm_num) (by decide +kernel))
    (x := (34, 0)) (u := (18, 0)) (t := (18, 0))
    (ws := [(23, (10, 0))]) (by decide +kernel)

/-- The criterion of Theorem 293 fails at `(r, ℓ) = (25, 349)`. -/
theorem n77_f106_fail_25_349 : ¬ n1_Cert 25 349 :=
  n77_f106_notCert2 (n := 2) (by norm_num) (by norm_num)
    (n77_f106_hws (by norm_num) (by decide +kernel))
    (x := (302, 299)) (u := (302, 50)) (t := (52, 286))
    (ws := [(5, (174, 23))]) (by decide +kernel)

/-- The criterion of Theorem 293 fails at `(r, ℓ) = (27, 53)`. -/
theorem n77_f106_fail_27_53 : ¬ n1_Cert 27 53 :=
  n77_f106_notCert2 (n := 2) (by norm_num) (by norm_num)
    (n77_f106_hws (by norm_num) (by decide +kernel))
    (x := (18, 33)) (u := (18, 20)) (t := (28, 43))
    (ws := [(3, (26, 8))]) (by decide +kernel)

/-- The criterion of Theorem 293 fails at `(r, ℓ) = (27, 109)`. -/
theorem n77_f106_fail_27_109 : ¬ n1_Cert 27 109 :=
  n77_f106_notCert2 (n := 0) (by norm_num) (by norm_num)
    (n77_f106_hws (by norm_num) (by decide +kernel))
    (x := (9, 0)) (u := (97, 0)) (t := (91, 0))
    (ws := [(3, (57, 0))]) (by decide +kernel)

/-- The criterion of Theorem 293 fails at `(r, ℓ) = (27, 271)`. -/
theorem n77_f106_fail_27_271 : ¬ n1_Cert 27 271 :=
  n77_f106_notCert2 (n := 0) (by norm_num) (by norm_num)
    (n77_f106_hws (by norm_num) (by decide +kernel))
    (x := (259, 0)) (u := (158, 0)) (t := (47, 0))
    (ws := [(3, (261, 0))]) (by decide +kernel)

/-- The criterion of Theorem 293 fails at `(r, ℓ) = (41, 163)`. -/
theorem n77_f106_fail_41_163 : ¬ n1_Cert 41 163 :=
  n77_f106_notCert2 (n := 2) (by norm_num) (by norm_num)
    (n77_f106_hws (by norm_num) (by decide +kernel))
    (x := (7, 26)) (u := (7, 137)) (t := (130, 50))
    (ws := [(41, (81, 138))]) (by decide +kernel)

/-- The criterion of Theorem 293 fails at `(r, ℓ) = (49, 197)`. -/
theorem n77_f106_fail_49_197 : ¬ n1_Cert 49 197 :=
  n77_f106_notCert2 (n := 0) (by norm_num) (by norm_num)
    (n77_f106_hws (by norm_num) (by decide +kernel))
    (x := (85, 0)) (u := (51, 0)) (t := (195, 0))
    (ws := [(7, (152, 0))]) (by decide +kernel)

/-- The criterion of Theorem 293 fails at `(r, ℓ) = (57, 7)`. -/
theorem n77_f106_fail_57_7 : ¬ n1_Cert 57 7 :=
  n77_f106_notCert3 (m0 := 1) (m1 := 3) (by norm_num) (by norm_num)
    (n77_f106_hws (by norm_num) (by decide +kernel))
    (x := (5, 2, 2)) (u := (0, 1, 3)) (t := (0, 2, 0))
    (ws := [(3, (1, 0, 0)), (19, (6, 5, 3))]) (by decide +kernel)

/-- The criterion of Theorem 293 fails at `(r, ℓ) = (69, 137)`. -/
theorem n77_f106_fail_69_137 : ¬ n1_Cert 69 137 :=
  n77_f106_notCert2 (n := 3) (by norm_num) (by norm_num)
    (n77_f106_hws (by norm_num) (by decide +kernel))
    (x := (6, 69)) (u := (6, 68)) (t := (19, 95))
    (ws := [(3, (68, 108)), (23, (68, 9))]) (by decide +kernel)

/-- The criterion of Theorem 293 fails at `(r, ℓ) = (7, 2)`. -/
theorem n77_f106_fail_7_2 : ¬ n1_Cert 7 2 :=
  n77_f106_notCert3 (m0 := 1) (m1 := 1) (by norm_num) (by norm_num)
    (n77_f106_hws (by norm_num) (by decide +kernel))
    (x := (0, 0, 1)) (u := (1, 1, 1)) (t := (1, 0, 0))
    (ws := [(7, (0, 1, 0))]) (by decide +kernel)

/-- The criterion of Theorem 293 fails at `(r, ℓ) = (7, 338687)`. -/
theorem n77_f106_fail_7_338687 : ¬ n1_Cert 7 338687 :=
  n77_f106_notCert2 (n := 5) (by norm_num) (by norm_num)
    (n77_f106_hws (by norm_num) (by decide +kernel))
    (x := (190594, 259880)) (u := (190594, 78807)) (t := (241278, 166327))
    (ws := [(7, (169343, 210515))]) (by decide +kernel)

/-- The criterion of Theorem 293 fails at `(r, ℓ) = (9, 512009)`. -/
theorem n77_f106_fail_9_512009 : ¬ n1_Cert 9 512009 :=
  n77_f106_notCert2 (n := 3) (by norm_num) (by norm_num)
    (n77_f106_hws (by norm_num) (by decide +kernel))
    (x := (221524, 72926)) (u := (221524, 439083)) (t := (109968, 469366))
    (ws := [(3, (256004, 472385))]) (by decide +kernel)

/-- The criterion of Theorem 293 fails at `(r, ℓ) = (9, 939349)`. -/
theorem n77_f106_fail_9_939349 : ¬ n1_Cert 9 939349 :=
  n77_f106_notCert2 (n := 0) (by norm_num) (by norm_num)
    (n77_f106_hws (by norm_num) (by decide +kernel))
    (x := (826984, 0)) (u := (370707, 0)) (t := (280674, 0))
    (ws := [(3, (209132, 0))]) (by decide +kernel)

/-- The criterion of Theorem 293 fails at `(r, ℓ) = (11, 19997)`. -/
theorem n77_f106_fail_11_19997 : ¬ n1_Cert 11 19997 :=
  n77_f106_notCert2 (n := 2) (by norm_num) (by norm_num)
    (n77_f106_hws (by norm_num) (by decide +kernel))
    (x := (18191, 5739)) (u := (18191, 14258)) (t := (9349, 12772))
    (ws := [(11, (9998, 513))]) (by decide +kernel)

end MockTheta.N77
