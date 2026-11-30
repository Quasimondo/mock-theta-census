"""the two weakest near-axis points of sign.py d again at 32 digits: is the loss there numerical (precision of N, M from
Theorems 37, 38 at -1 - 0.02i, and of the series G at -2 - 0.05i, |P| = 0.96)?"""
import sign
sign.run([-1 - 0.02j, -2 - 0.05j], 32, nm=sign.NM37)
