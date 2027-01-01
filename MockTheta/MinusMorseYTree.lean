module

public import MockTheta.MinusMorseYQ0
public import MockTheta.MinusMorseYQ1
public import MockTheta.MinusMorseYQ2
public import MockTheta.MinusMorseYQ3
import Mathlib.Tactic

/-!
# v212: the certified bound for `Re f″(û₀ + y)/f″(û₀)` on `|y| ≤ 0.86`

The four quadrants of `[−1, 1]²` (`MinusMorseYQ0.lean`, …, `MinusMorseYQ3.lean`) with
`treeOK_spec` of `MinusMorseYCert.lean`.
-/

@[expose] public section

open Complex

namespace MockTheta.Ball.MY

/-- **The certified bound**: `Re(f″(û₀ + z)/f″(û₀)) ≥ m_j/1000` on `|z| ≤ 0.86·j/40`. -/
theorem concl {z : ℂ} (hz : ‖z‖ ≤ 1) : Concl z := by
  have hS := S_pos
  have hr := abs_le.1 ((abs_re_le_norm z).trans hz)
  have hi := abs_le.1 ((abs_im_le_norm z).trans hz)
  have a1 : -(S : ℝ) ≤ z.re * S := by nlinarith
  have a2 : z.re * S ≤ S := by nlinarith
  have b1 : -(S : ℝ) ≤ z.im * S := by nlinarith
  have b2 : z.im * S ≤ S := by nlinarith
  have c1 : ((-S : ℤ) : ℝ) = -(S : ℝ) := by push_cast; ring
  have c0 : ((0 : ℤ) : ℝ) = 0 := Int.cast_zero
  rcases le_total z.re 0 with hx | hx <;> rcases le_total z.im 0 with hy | hy
  · exact treeOK_spec 11 tree_ok0 (by nlinarith) (by nlinarith)
      (by nlinarith) (by nlinarith)
  · exact treeOK_spec 11 tree_ok2 (by nlinarith) (by nlinarith)
      (by nlinarith) (by nlinarith)
  · exact treeOK_spec 11 tree_ok1 (by nlinarith) (by nlinarith)
      (by nlinarith) (by nlinarith)
  · exact treeOK_spec 11 tree_ok3 (by nlinarith) (by nlinarith)
      (by nlinarith) (by nlinarith)

end MockTheta.Ball.MY
