# T3 of docs/related-tmin.md, the geometric side (needs SnapPy: pip install snappy).
# The closed manifold of Gang-Tachikawa-Yonekura for U(1)_{-3/2} + one chiral: the (-6, 1), (-3, 2) filling of the Whitehead link.
import warnings, cmath, math, itertools
warnings.filterwarnings('ignore')
import snappy
V = snappy.Manifold('m007(3,1)')
print("m007(3,1): volume", V.volume(), " H_1 =", V.homology())
K = snappy.Link(braid_closure=[1, -2, 1, -2, -2]); E = K.exterior()
print("closure of sigma_1 sigma_2^-1 sigma_1 sigma_2^-2: exterior isometric to the Whitehead link complement m129:", E.is_isometric_to(snappy.Manifold('m129')))
for s in ([(-6, 1), (-3, 2)], [(6, 1), (3, 2)]):
    M = E.copy(); M.dehn_fill(s)
    iso = M.is_isometric_to(V) if abs(float(M.volume()) - 1.0149416) < 1e-6 else False
    print("  filling", s, ": volume", M.volume(), " H_1 =", M.homology(), " isometric to m007(3,1):", iso)
T = snappy.Link(braid_closure=[1, 1, 1]); ET = T.exterior()
print("conventions: writhe of the closure of sigma_1^3:", T.writhe(), ";  covers of degree 5 of its (1,1) and (-1,1) fillings:",
      [len((lambda M: (M.dehn_fill(s), M)[1])(ET.copy()).covers(5)) for s in ((1, 1), (-1, 1))], "(the Poincare sphere has one)")
print("Chern-Simons invariants (SnapPy's normalization, modulo 1/2), through the cusped manifolds:")
for nm, fill, label in (('m007', (3, 1), 'Vol3'), ('m003', (-3, 1), 'Weeks'), ('m004', (5, 1), 'Thurston/Meyerhoff')):
    N = snappy.Manifold(nm); N.chern_simons(); N.dehn_fill(fill)
    cs = float(N.chern_simons())
    print(f"  {label:20s} {nm}{fill}: volume {float(N.volume()):.10f}, cs = {cs:+.10f}, 24 cs = {24*cs:+.6f}")
print("shortest closed geodesics of m007(3,1): complex length l, and 2 cosh(l/2)")
for g in V.length_spectrum(1.6):
    l = complex(g.length); tr = 2*cmath.cosh(l/2)
    print(f"  l = {l.real:.10f} {l.imag:+.10f} i  (multiplicity {g.multiplicity}):  2 cosh(l/2) = {abs(tr):.10f} * exp({cmath.phase(tr)/math.pi:+.6f} pi i)")
print("the saddle of the family at z = -1 and z = -q^{1/2}: X = e^{+-2 pi i/3}, -X = e^{-+ i pi/3}, 1 + X = e^{+- i pi/3}")
