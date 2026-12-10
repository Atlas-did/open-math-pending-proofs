import itertools, sys
sys.stdout.reconfigure(encoding="utf-8")
K=5
types=[]
for v in itertools.product(range(1,5), repeat=K):
    if sum(1 for x in v if x==1)>1: continue
    e=sum(x-2 for x in v if x>=3)
    if e>=1: types.append((v,e))
perms=list(itertools.permutations(range(K)))
def count(n):
    Emax=n-2*K; seen=set()
    for t in range(0, Emax+1):
        for combo in itertools.combinations_with_replacement(types, t):
            E=sum(e for _,e in combo)
            if E>Emax: continue
            S=[0]*K
            for v,_ in combo:
                for r in range(K): S[r]+=v[r]
            m=n-t
            q=[S[r]-2*t+2 for r in range(K)]
            if any(x<0 or x>m for x in q) or sum(q)>m: continue
            best=None
            for p in perms:
                cols=tuple(sorted(tuple(v[p[r]] for r in range(K)) for v,_ in combo))
                key=(cols, tuple(q[p[r]] for r in range(K)))
                if best is None or key<best: best=key
            seen.add(best)
    return len(seen)
for n in (11,12):
    print(n, count(n))
