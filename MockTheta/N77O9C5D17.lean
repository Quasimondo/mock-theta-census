module

public import MockTheta.N77O9C5Sound
import Mathlib.Tactic

/-!
# v278 Corollary 146 (5): certificates, part 17 of 17

Certificates `(h, q, ρ, ρ', ps)` for Theorem 312 (1), `1978 ≤ h ≤ 2000` (`h ≠ 3`), each
checked in the kernel by `n77_o9_chk` (`decide +kernel`); generated data.
-/

@[expose] public section

-- sequential checking keeps the kernel caches of the proofs from piling up in memory
set_option Elab.async false

namespace MockTheta.N77

theorem n77_o9_ok1978 : n77_o9_chk (1978, 31649, 6561, 21437, [2, 23, 43]) = true := by
  decide +kernel

theorem n77_o9_ok1979 : n77_o9_chk (1979, 39581, 1024, 2899, [2, 1979]) = true := by
  decide +kernel

theorem n77_o9_ok1980 : n77_o9_chk (1980, 19801, 14875, 7553, [2, 3, 5, 11]) = true := by
  decide +kernel

theorem n77_o9_ok1981 : n77_o9_chk (1981, 11887, 27, 10126, [2, 7, 283]) = true := by
  decide +kernel

theorem n77_o9_ok1982 : n77_o9_chk (1982, 27749, 2187, 9643, [2, 991]) = true := by
  decide +kernel

theorem n77_o9_ok1983 : n77_o9_chk (1983, 3967, 6, 3306, [2, 3, 661]) = true := by
  decide +kernel

theorem n77_o9_ok1984 : n77_o9_chk (1984, 7937, 9, 882, [2, 31]) = true := by
  decide +kernel

theorem n77_o9_ok1985 : n77_o9_chk (1985, 15881, 81, 3137, [2, 5, 397]) = true := by
  decide +kernel

theorem n77_o9_ok1986 : n77_o9_chk (1986, 15889, 3813, 7059, [2, 3, 331]) = true := by
  decide +kernel

theorem n77_o9_ok1987 : n77_o9_chk (1987, 7949, 4, 5962, [2, 1987]) = true := by
  decide +kernel

theorem n77_o9_ok1988 : n77_o9_chk (1988, 23857, 15625, 19478, [2, 7, 71]) = true := by
  decide +kernel

theorem n77_o9_ok1989 : n77_o9_chk (1989, 15913, 625, 13316, [2, 3, 13, 17]) = true := by
  decide +kernel

theorem n77_o9_ok1990 : n77_o9_chk (1990, 11941, 1000, 4048, [2, 5, 199]) = true := by
  decide +kernel

theorem n77_o9_ok1991 : n77_o9_chk (1991, 23893, 15625, 22162, [2, 11, 181]) = true := by
  decide +kernel

theorem n77_o9_ok1992 : n77_o9_chk (1992, 11953, 125, 765, [2, 3, 83]) = true := by
  decide +kernel

theorem n77_o9_ok1993 : n77_o9_chk (1993, 11959, 27, 6201, [2, 1993]) = true := by
  decide +kernel

theorem n77_o9_ok1994 : n77_o9_chk (1994, 3989, 2, 1995, [2, 997]) = true := by
  decide +kernel

theorem n77_o9_ok1995 : n77_o9_chk (1995, 11971, 1000, 826, [2, 3, 5, 7, 19]) = true := by
  decide +kernel

theorem n77_o9_ok1996 : n77_o9_chk (1996, 19961, 7776, 17145, [2, 499]) = true := by
  decide +kernel

theorem n77_o9_ok1997 : n77_o9_chk (1997, 87869, 64461, 20980, [2, 1997]) = true := by
  decide +kernel

theorem n77_o9_ok1998 : n77_o9_chk (1998, 7993, 25, 5755, [2, 3, 37]) = true := by
  decide +kernel

theorem n77_o9_ok1999 : n77_o9_chk (1999, 19991, 1123, 17481, [2, 1999]) = true := by
  decide +kernel

theorem n77_o9_ok2000 : n77_o9_chk (2000, 4001, 3, 1334, [2, 5]) = true := by
  decide +kernel

/-- `𝒲̃_{[h]}` has no zero on `|T| = 1` for `1978 ≤ h ≤ 2000`, `h ≠ 3`. -/
theorem n77_o9_nzD17 : ∀ h : ℕ, 1978 ≤ h → h ≤ 2000 → h ≠ 3 → n77_o9_NZ h := by
  intro h h1 h2 h3
  interval_cases h
  · exact n77_o9_chk_sound n77_o9_ok1978
  · exact n77_o9_chk_sound n77_o9_ok1979
  · exact n77_o9_chk_sound n77_o9_ok1980
  · exact n77_o9_chk_sound n77_o9_ok1981
  · exact n77_o9_chk_sound n77_o9_ok1982
  · exact n77_o9_chk_sound n77_o9_ok1983
  · exact n77_o9_chk_sound n77_o9_ok1984
  · exact n77_o9_chk_sound n77_o9_ok1985
  · exact n77_o9_chk_sound n77_o9_ok1986
  · exact n77_o9_chk_sound n77_o9_ok1987
  · exact n77_o9_chk_sound n77_o9_ok1988
  · exact n77_o9_chk_sound n77_o9_ok1989
  · exact n77_o9_chk_sound n77_o9_ok1990
  · exact n77_o9_chk_sound n77_o9_ok1991
  · exact n77_o9_chk_sound n77_o9_ok1992
  · exact n77_o9_chk_sound n77_o9_ok1993
  · exact n77_o9_chk_sound n77_o9_ok1994
  · exact n77_o9_chk_sound n77_o9_ok1995
  · exact n77_o9_chk_sound n77_o9_ok1996
  · exact n77_o9_chk_sound n77_o9_ok1997
  · exact n77_o9_chk_sound n77_o9_ok1998
  · exact n77_o9_chk_sound n77_o9_ok1999
  · exact n77_o9_chk_sound n77_o9_ok2000

end MockTheta.N77
