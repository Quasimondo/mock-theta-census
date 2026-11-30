"""Priority 4 (what round 6b left): the sign-twist law at |tau| > 10 near the real axis, with N, M from my Theorems 37, 38
(stress6b/thm3738.py, tested there against quadrature); the same columns as stress6b/sign.py."""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "stress6b"))
import sign   # noqa: E402  round 6b, own
sign.run([12 - 0.5j, -15 - 0.8j, 11 - 0.15j], 24, nm=sign.NM37)
