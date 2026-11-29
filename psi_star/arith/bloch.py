import cypari2, mpmath as mp
pari = cypari2.Pari(); pari.set_real_precision(60); mp.mp.dps = 50
def D(x):                                   # Bloch-Wigner
    x = mp.mpc(x); return mp.im(mp.polylog(2, x)) + mp.arg(1 - x)*mp.log(abs(x))
def run(n):
    f = pari(f'polresultant(polcyclo({n},z), z*(W^2+W)-1, z)')
    for g in pari.factor(f)[0]:
        g = pari.polredabs(g) if False else g
        nf = pari.nfinit(g); r1, r2 = [int(v) for v in nf[1]]; d = int(nf[2]); deg = int(pari.poldegree(g))
        zeta2 = mp.mpf(str(pari(f'lfun(lfuncreate({g}), 2)')))
        roots = [mp.mpc(str(pari.real(r)), str(pari.imag(r))) for r in pari.polroots(g)]
        cplx = [r for r in roots if mp.im(r) > 1e-30]            # one embedding per complex place: W -> root
        # second element from the cyclotomic subfield: z = 1/(W(W+1)); xi2 = z (n=4) or -z... use [zeta_n] related element
        def sub(Wv):
            zz = 1/(Wv*(Wv + 1)); return zz if n in (4,) else -zz   # i for n=4; -omega etc. for n=3,6 gives a primitive 6th root
        rows = []
        for Wv in cplx: rows.append([D(-Wv), D(sub(Wv))])
        vols = [abs(D(-Wv)) for Wv in cplx]
        if r2 == 1:
            reg = abs(rows[0][0]); R = zeta2*mp.sqrt(abs(d))/mp.pi**(2*(r1 + r2))/reg
        elif r2 == 2:
            reg = abs(rows[0][0]*rows[1][1] - rows[0][1]*rows[1][0]); R = zeta2*mp.sqrt(abs(d))/mp.pi**(2*(r1 + r2))/reg if reg > 1e-30 else None
        else: R = None
        Rs = mp.nstr(R, 25) if R is not None else 'n/a'
        rat = mp.identify(R) if R is not None else ''
        print(f'n = {n}: field {g} (deg {deg}, r1 = {r1}, r2 = {r2}, d = {d}); Vol(z) over its places = {[mp.nstr(v, 12) for v in vols]};  zeta_F(2) sqrt|d| / pi^(2(r1+r2)) / regulator = {Rs}  ~ {rat}')
for n in (1, 2, 3, 4, 6): run(n)
