import itertools, json, sys, time, os
from multiprocessing import Pool
sys.stdout.reconfigure(encoding="utf-8")
K=5

def types_for(Emax):
    out=[]
    for v in itertools.product(range(1,Emax+3), repeat=K):
        if sum(1 for x in v if x==1)>1: continue
        e=sum(x-2 for x in v if x>=3)
        if 1<=e<=Emax: out.append((v,e))
    out.sort(key=lambda x:x[1]); return out

def work(args):
    m,types,n,E,perms=args
    N=len(types); seen={}
    def canon(combo,q):
        best=None
        for p in perms:
            cols=tuple(sorted(tuple(v[p[r]] for r in range(K)) for v,_ in combo))
            key=(cols, tuple(q[p[r]] for r in range(K)))
            if best is None or key<best: best=key
        return best
    vm,em=types[m]
    def leaf(combo):
        S=[0]*K
        for v,_ in combo:
            for r in range(K): S[r]+=v[r]
        L=len(combo); mm=n-L
        q=[S[r]-2*L+2 for r in range(K)]
        if any(x<0 or x>mm for x in q) or sum(q)>mm: return
        key=canon(combo,q)
        if key in seen: return
        mat=[[2]*n for _ in range(K)]; c=0
        for v,_ in combo:
            for r in range(K): mat[r][c]=v[r]
            c+=1
        for r in range(K):
            for _ in range(q[r]): mat[r][c]=1; c+=1
        seen[key]=mat
    # at least one copy of m; other elements from indices < m
    for t in range(1,E+1):
        if em+(t-1)>E: break
        for j in range(1,t+1):
            if j*em>E: break
            # choose t-j elements from indices < m (multiset, nondecreasing), total extras <= E-j*em
            def rec(start,left,extras,acc):
                if left==0:
                    leaf([(vm,em)]*j+acc); return
                for i in range(start,m):
                    v,e=types[i]
                    if e>extras: continue
                    if extras-e < left-1: break
                    rec(i,left-1,extras-e,acc+[(v,e)])
            rec(0,t-j,E-j*em,[])
    return seen

if __name__=="__main__":
    n=int(sys.argv[1]); outdir=sys.argv[2]; os.makedirs(outdir,exist_ok=True)
    Emax=n-2*K; types=types_for(Emax); perms=list(itertools.permutations(range(K)))
    N=len(types); print("n",n,"types",N,flush=True)
    args=[(m,types,n,Emax,perms) for m in range(N)]
    t0=time.time(); merged={}
    with Pool(8) as p:
        for k,d in enumerate(p.imap_unordered(work,args,chunksize=4)):
            merged.update(d)
            if (k+1)%300==0: print("maxidx",k+1,"classes",len(merged),"s",round(time.time()-t0,1),flush=True)
    q=[2]*K
    mat=[[2]*n for _ in range(K)]; c=0
    for r in range(K):
        for _ in range(2): mat[r][c]=1; c+=1
    merged[("allpath",)]=mat
    mats=list(merged.values())
    json.dump({"k":5,"n":n,"class_count":len(mats),"matrices":mats}, open(outdir+f"/matrices_k5_{n}.json","w"))
    print("classes",len(mats),"seconds",round(time.time()-t0,1),flush=True)
