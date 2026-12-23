"""Reading request L3: Cohen, q-identities for Maass waveforms, Invent. Math. 91 (1988) 409-422, (8),
as read from the PAGE IMAGE of the scan (p. 412, 300 and 600 dpi; 23 Dec 2026), against sigma* from
Cohen's definition (2), and against the formula after Theorem 2.7 (thm:D) of the all-k paper:
  (8) sigma*(q) = sum_{|j| >= |6n+1|/8} (-1)^j q^{3j^2 - n(3n+1)/2}
      sigma*(q) = sum_{|j| >= |6n+1|/6} (-1)^{n(n+1)/2 + j} q^{2j^2 - n(3n+1)/2}
  ours: sigma*(Q^2) = sum_{|8n+2| < |6nu+1|} (-1)^{nu+n} Q^{nu(3nu+1)/2 - n(2n+1)}
Then a search for a change of variables: our terms (X, Y) = (6nu+1, 4n+1) in Z[sqrt3], divided by
1+sqrt3 (norm -2), times a unit +-(2+sqrt3)^k (|k| <= 3), possibly conjugated, against the terms
(X', Y') = (6n+1, 4j) of the second line of (8).
Run: ~/venvs/general/bin/python check_cohen8_image.py  (a few seconds).
"""
N=160  # q-order
def sigstar(N):
    # sigma*(q) = -2 sum_{n>=0} q^{n+1}(1-q^2)...(1-q^{2n})   (Cohen (2), second form)
    tot=[0]*(N+1); P=[1]+[0]*N
    for n in range(0,N):
        if n>=1:
            P=[P[i]-(P[i-2*n] if i>=2*n else 0) for i in range(N+1)]
        for i in range(N+1-(n+1)): tot[i+n+1]+=-2*P[i]
    return tot
S=sigstar(N)
def c1():
    o=[0]*(N+1)
    for n in range(-60,61):
        for j in range(-60,61):
            if 8*abs(j)>=abs(6*n+1):
                e=3*j*j-n*(3*n+1)//2
                if 0<=e<=N: o[e]+=(-1)**(j%2)
    return o
def c2():
    o=[0]*(N+1)
    for n in range(-60,61):
        for j in range(-60,61):
            if 6*abs(j)>=abs(6*n+1):
                e=2*j*j-n*(3*n+1)//2
                if 0<=e<=N: o[e]+=(-1)**((n*(n+1)//2+j)%2)
    return o
def ours():
    o=[0]*(2*N+1); terms=[]
    for nu in range(-90,91):
        for n in range(-90,91):
            if abs(8*n+2)<abs(6*nu+1):
                e=nu*(3*nu+1)//2-n*(2*n+1)
                if 0<=e<=2*N: o[e]+=(-1)**((nu+n)%2); terms.append((nu,n,e))
    return o,terms
o,terms=ours()
print("Cohen (8) line 1:", c1()==S, " line 2:", c2()==S)
print("ours even coeffs = sigma*:", [o[2*i] for i in range(N+1)]==S, " odd coeffs all 0:", all(o[2*i+1]==0 for i in range(N)))
print("sigma* first terms", S[:16])

def mul(z,w): return (z[0]*w[0]+3*z[1]*w[1], z[0]*w[1]+z[1]*w[0])
units={}
for k in range(-3,4):
    u=(1,0)
    base=(2,1) if k>=0 else (2,-1)
    for _ in range(abs(k)): u=mul(u,base)
    for s in (1,-1): units[(k,s)]=(s*u[0],s*u[1])
from collections import Counter
stats=Counter(); oddstats=Counter()
for nu,n,e in terms:
    X,Y=6*nu+1,4*n+1
    a,b=(3*Y-X)//2,(X-Y)//2
    assert (X-Y)%2==0
    for conj in (0,1):
        z=(a,-b) if conj else (a,b)
        for key,u in units.items():
            Xp,Yp=mul(z,u)
            if Xp%6==1 and Yp%4==0:
                jj=Yp//4; nn=(Xp-1)//6
                incone = 6*abs(jj)>=abs(6*nn+1)
                sgn_c=(-1)**((nn*(nn+1)//2+jj)%2); sgn_o=(-1)**((nu+n)%2)
                (stats if e%2==0 else oddstats)[(conj,key,incone,sgn_c==sgn_o)]+=1
print("even-E terms:",len([t for t in terms if t[2]%2==0]), stats.most_common(8))
print("odd-E terms:",len([t for t in terms if t[2]%2]), oddstats.most_common(8))

coh=set()
for nn in range(-60,61):
    for jj in range(-60,61):
        if 6*abs(jj)>=abs(6*nn+1):
            e=2*jj*jj-nn*(3*nn+1)//2
            if 0<=e<=N: coh.add((nn,jj))
imgs=Counter(); nomap=0
for nu,n,e in terms:
    if e%2: continue
    X,Y=6*nu+1,4*n+1; z=((3*Y-X)//2,(X-Y)//2)
    found=set()
    for conj in (0,1):
        zz=(z[0],-z[1]) if conj else z
        for key,u in units.items():
            Xp,Yp=mul(zz,u)
            if Xp%6==1 and Yp%4==0:
                jj=Yp//4; nn=(Xp-1)//6
                if 6*abs(jj)>=abs(6*nn+1) and (-1)**((nn*(nn+1)//2+jj)%2)==(-1)**((nu+n)%2):
                    found.add((nn,jj))
    if len(found)!=1: nomap+=1
    for f in found: imgs[f]+=1
print("Cohen-2 terms:",len(coh)," even ours:",sum(1 for t in terms if t[2]%2==0)," terms with !=1 image:",nomap,
      " images all distinct:",all(v==1 for v in imgs.values())," onto:",set(imgs)==coh)

# per residue class (nu mod 4, n mod 2), which (conj,unit) work for ALL terms of the class
from collections import defaultdict
cls=defaultdict(list)
for nu,n,e in terms:
    if e%2==0: cls[(nu%4,n%2)].append((nu,n))
good={}
for c,lst in cls.items():
    ok=[]
    for conj in (0,1):
        for key,u in units.items():
            allok=True; im=[]
            for nu,n in lst:
                X,Y=6*nu+1,4*n+1; z=((3*Y-X)//2,(X-Y)//2)
                zz=(z[0],-z[1]) if conj else z
                Xp,Yp=mul(zz,u)
                if not(Xp%6==1 and Yp%4==0): allok=False;break
                jj=Yp//4; nn=(Xp-1)//6
                if not(6*abs(jj)>=abs(6*nn+1) and (-1)**((nn*(nn+1)//2+jj)%2)==(-1)**((nu+n)%2)): allok=False;break
                im.append((nn,jj))
            if allok: ok.append((conj,key))
    good[c]=ok
    print("class",c,len(lst),"maps valid for whole class:",ok)
# odd-E terms: look for a sign-reversing, exponent-preserving involution
odd=[(nu,n,e) for nu,n,e in terms if e%2]
byE=defaultdict(list)
for nu,n,e in odd: byE[e].append((nu,n))
print("odd-E exponent classes with nonzero signed sum:",sum(1 for e,l in byE.items() if sum((-1)**((a+b)%2) for a,b in l)!=0))
# try candidate involutions on odd terms
cands={"nu->-nu-1/3?":None}
def inv_try(f):
    s=set((nu,n) for nu,n,e in odd)
    return all((f(nu,n) in s) and (-1)**((sum(f(nu,n)))%2)!=(-1)**((nu+n)%2) for nu,n,e in odd if abs(nu)<40 and abs(n)<40)
