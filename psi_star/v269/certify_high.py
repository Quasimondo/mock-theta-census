"""Certificate for docs/addendum-v269.md (Lemma P364 (b)): the contour of v267 for 0.95 <= a <= 0.99.
Claude Fable 5.2, 22 Dec 2026.  Nothing new: the functions of psi_star/v267/certify_contour.py (Lemma P362) are run
on boxes of a of width 0.0025 instead of 0.01, wedge angle 60 degrees, c = 0.05. (With boxes of width 0.01 the
enclosures of the geometry are too wide for a > 0.95.)  Run: python3 certify_high.py   (seconds; writes high.json)
"""
import sys, os, json, time
sys.argv = [sys.argv[0], '0.95', '0.99', '60']
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'v267'))
import certify_contour as cc
t0 = time.time(); HB = 0.0025; table = []; allok = True
print("certificate: a in [0.95, 0.99], wedge angle 60 degrees, c = 0.05, boxes of width %.4f" % HB)
print("box | case | direction of d (deg) | eta_L | core |s|<= | line s in [-S_R, S_L] | axis from | left ray from | mu")
for k in range(16):
    a_lo = round(0.95 + k*HB, 6); a_hi = round(a_lo + HB, 6)
    info, err = cc.box(a_lo, a_hi)
    if info is None:
        allok = False; print("[%.4f, %.4f]  FAIL: %s" % (a_lo, a_hi, err)); continue
    if k % 3 == 0 or k == 15:
        print("[%.4f, %.4f]  %s  %.1f  %.3f  %.2f  [-%.3f, %.3f]  %.3f  %.3f  %.2f" % (a_lo, a_hi, info['case'], info['th'], info['eta_L'], info['s_core'], info['S_R'], info['S_L'], info['R_k'], info['R_L'], info['mu']))
    table.append(dict(a_lo=a_lo, a_hi=a_hi, **info))
print("boxes evaluated: core %d, line %d, ray %d, points %d;  %.0f s" % (cc.count['core'], cc.count['line'], cc.count['ray'], cc.count['point'], time.time() - t0))
if allok:
    print("CERTIFIED: on C_a, Im D >= 0.05 min(dist^2, dist) and Re D <= 0, for all a in [0.95, 0.99], wedge angle 60 degrees")
    json.dump(dict(eps=60.0, c=0.05, boxes=table), open('high.json', 'w'), indent=0); print("the table of the contours is written to high.json")
else:
    print("NOT CERTIFIED")
