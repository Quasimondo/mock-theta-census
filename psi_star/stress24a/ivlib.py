"""Round 24a: interval tools (python-flint arb/acb), own code.

Branch cuts. In the variable uh (= u-hat) the functions Li2(e^{i uh}) and log(1 - e^{i uh}) (principal) jump on
  CUT = {Re uh in 2 pi Z, Im uh <= 0}.
Arb does not flag a ball that straddles the cut: it returns a hull of both sides (round 23b). So every ball is tested
against CUT explicitly (cut_hit). The continued functions (Phi on the strip S^theta, Lemma P292 (b) of v228) use, for
Im uh < 0, Li2(e^{i uh}) = -Li2(e^{-i uh}) - pi^2/6 + (uh - pi)^2/2 and log(1 - e^{i uh}) = i(uh - pi) + log(1 - e^{-i uh}),
whose own cut is {Re uh in 2 pi Z, Im uh >= 0}; a ball is evaluated with the form whose cut it misses.
"""
import math
from flint import arb, acb, ctx

ctx.prec = 80
PI = arb.pi()
I = acb(0, 1)
V = (I * PI / 3).exp().polylog(2).imag      # Cl2(pi/3)


def iv(lo, hi):
    return arb(lo).union(arb(hi))


def box(xlo, xhi, ylo, yhi):
    return acb(iv(xlo, xhi), iv(ylo, yhi))


def _meets_2piZ(re):
    lo = float(re.lower()) / (2 * math.pi); hi = float(re.upper()) / (2 * math.pi)
    return math.floor(hi + 1e-12) >= math.ceil(lo - 1e-12)


def cut_hit(uh):
    """ball meets {Re uh in 2 pi Z, Im uh <= 0}"""
    return _meets_2piZ(uh.real) and not (uh.imag > 0)


def cut_hit_cont(uh):
    """ball meets the cut of the continued form, {Re uh in 2 pi Z, Im uh >= 0}"""
    return _meets_2piZ(uh.real) and not (uh.imag < 0)


class CutError(Exception):
    pass


def li2e(uh):
    """principal Li2(e^{i uh}); raises CutError if the ball may meet the cut"""
    if cut_hit(uh):
        raise CutError
    return (I * uh).exp().polylog(2)


def log1me(uh):
    if cut_hit(uh):
        raise CutError
    return (1 - (I * uh).exp()).log()


def _in_strip(re):
    return bool(re > 0) and bool(re < 2 * PI)


def li2e_cont(uh):
    """Li2(e^{i uh}) continued from the strip 0 < Re uh < 2 pi across the real axis (Lemma P292 (b) of v228):
    principal for Im uh >= 0, the reflected form for Im uh < 0; a ball straddling Im uh = 0 must lie in the strip
    (there both forms agree with the principal value)."""
    if bool(uh.imag >= 0):
        return li2e(uh)
    if bool(uh.imag < 0):
        if cut_hit_cont(uh):
            raise CutError
        return -(-I * uh).exp().polylog(2) - PI ** 2 / 6 + (uh - PI) ** 2 / 2
    if _in_strip(uh.real):
        return li2e(uh)
    raise CutError


def log1me_cont(uh):
    if bool(uh.imag >= 0):
        return log1me(uh)
    if bool(uh.imag < 0):
        if cut_hit_cont(uh):
            raise CutError
        return I * (uh - PI) + (1 - (-I * uh).exp()).log()
    if _in_strip(uh.real):
        return log1me(uh)
    raise CutError


def _minabs(x):
    lo, hi = float(x.lower()), float(x.upper())
    return 0.0 if lo <= 0 <= hi else min(abs(lo), abs(hi))


def _maxabs(x):
    return max(abs(float(x.lower())), abs(float(x.upper())))


def absl(z):
    """lower bound of |z| (floats; the factor 1 - 1e-12 covers the rounding of the conversion)"""
    return math.hypot(_minabs(z.real), _minabs(z.imag)) * (1 - 1e-12)


def absu(z):
    return math.hypot(_maxabs(z.real), _maxabs(z.imag)) * (1 + 1e-12)


def selftest():
    out = []
    b = box(-0.05, 0.05, -0.3, -0.1)
    out.append("cut self-test: uh in [-0.05,0.05] x [-0.3,-0.1]: cut_hit = %s; Arb Li2(e^{i uh}) = %s (a finite hull, not flagged)" % (
        cut_hit(b), (I * b).exp().polylog(2)))
    out.append("               uh in [-0.05,0.05] x [0.1,0.3]: cut_hit = %s; [2pi-0.1, 2pi+0.1] x [-1,-0.5]: cut_hit = %s; [1,2] x [-1,0]: %s" % (
        cut_hit(box(-0.05, 0.05, 0.1, 0.3)), cut_hit(box(2 * math.pi - 0.1, 2 * math.pi + 0.1, -1, -0.5)), cut_hit(box(1, 2, -1, 0))))
    z = acb(0.7, -0.4)
    out.append("continuation check at uh = 0.7 - 0.4i (both forms valid): |difference| = %.1e" % absu(li2e(z) - (-(-I * z).exp().polylog(2) - PI ** 2 / 6 + (z - PI) ** 2 / 2)))
    return out


# ---------------------------------------------------------------- generic certification helpers
def boundary_cert(F, corners, thresh, maxdepth=40, init=64):
    """F(ball) -> acb enclosure of f on the ball (raises CutError). Boundary of the polygon with the given corners
    (complex numbers, counter-clockwise). Certifies |f| > thresh on the boundary and returns the winding number
    (sum of principal argument differences between consecutive certified segment end points; each segment's
    enclosure has radius < |centre|, so the argument varies by less than pi on it).
    Returns (ok, winding, min lower bound of |f| over segments, number of segments)."""
    segs = []
    n = len(corners)
    for k in range(n):
        a, b = corners[k], corners[(k + 1) % n]
        for j in range(init):
            segs.append((a + (b - a) * j / init, a + (b - a) * (j + 1) / init, 0))
    ok = True; total = 0.0; minlb = 1e9; count = 0
    stack = list(reversed(segs))
    while stack:
        a, b, d = stack.pop()
        z = acb(iv(min(a.real, b.real), max(a.real, b.real)), iv(min(a.imag, b.imag), max(a.imag, b.imag)))
        good = False
        try:
            fz = F(z)
            lb = absl(fz)
            rad = max(float(fz.real.rad()), float(fz.imag.rad()))
            mid = complex(float(fz.real.mid()), float(fz.imag.mid()))
            good = lb > thresh and rad * 1.5 < abs(mid)
        except CutError:
            good = False
        if not good:
            if d >= maxdepth:
                ok = False; continue
            m = (a + b) / 2
            stack.append((m, b, d + 1)); stack.append((a, m, d + 1))
            continue
        count += 1
        minlb = min(minlb, lb)
        fa = F(acb(a.real, a.imag)); fb = F(acb(b.real, b.imag))
        ca = complex(float(fa.real.mid()), float(fa.imag.mid())); cb = complex(float(fb.real.mid()), float(fb.imag.mid()))
        dphi = math.atan2((cb / ca).imag, (cb / ca).real)
        total += dphi
    return ok, total / (2 * math.pi), minlb, count


def region_bound(G, xlo, xhi, ylo, yhi, test, maxdepth=30, init=16):
    """test(enclosure) -> True if the box passes; G(ball) -> enclosure. Bisects failing boxes.
    Returns (ok, number of boxes, list of failed boxes)."""
    stack = []
    for i in range(init):
        for j in range(init):
            stack.append((xlo + (xhi - xlo) * i / init, xlo + (xhi - xlo) * (i + 1) / init,
                          ylo + (yhi - ylo) * j / init, ylo + (yhi - ylo) * (j + 1) / init, 0))
    cnt = 0; fails = []
    while stack:
        a, b, c, d, dep = stack.pop()
        z = box(a, b, c, d)
        try:
            good = test(G(z), z)
        except CutError:
            good = False
        if good:
            cnt += 1; continue
        if dep >= maxdepth:
            fails.append((a, b, c, d)); continue
        if (b - a) >= (d - c):
            m = (a + b) / 2; stack += [(a, m, c, d, dep + 1), (m, b, c, d, dep + 1)]
        else:
            m = (c + d) / 2; stack += [(a, b, c, m, dep + 1), (a, b, m, d, dep + 1)]
    return not fails, cnt, fails


if __name__ == "__main__":
    print("== 24a ivlib: branch-cut detector self-test ==")
    for line in selftest():
        print("  " + line)
