import sys,random,collections,time
sys.stdout.reconfigure(encoding="utf-8")
import networkx as nx
def lift_ok(G,mid,maxL=16):
    # mid: dict vertex -> edge index (0,1,2) chosen as mid
    adj=collections.defaultdict(list)
    for v in G:
        for i,w in enumerate(G[v]):
            adj[v].append((w,i))
    # need consistent edge index at both ends; build edge ids
    eid={}; adj=collections.defaultdict(list)
    for u,v in G.edges():
        k=len(eid); eid[(u,v)]=k; eid[(v,u)]=k
        adj[u].append((v,k)); adj[v].append((u,k))
    # mid edge for each gadget vertex
    mids={v:None for v in G}
    for v in G:
        inc=[k for (w,k) in adj[v]]
        mids[v]=None if mid[v] is None else inc[mid[v]%3]
    def dfs(s,path,usedges):
        if len(path)>maxL: return True
        u=path[-1]
        for w,k in adj[u]:
            if w==s and len(path)>=3:
                # compute min
                kk=len(path); edges=usedges+[k]; mn=kk
                for i,b in enumerate(path):
                    if b not in mids or mids[b] is None: continue
                    ein=edges[i]; eout=edges[(i+1)%kk]
                    mn += 2 if (ein==mids[b] or eout==mids[b]) else 3
                mx=kk+6*sum(1 for b in path if mids.get(b) is not None)
                for t in (4,8,16):
                    if mn<=t<=mx: return False
                return True
            if w==s or w in path or w<s: continue
            if not dfs(s,path+[w],usedges+[k]): return False
        return True
    for s in G:
        if not dfs(s,[s],[]): return False
    return True
random.seed(1)
for q in [16,18,19]:
    found=0; tried=0; t0=time.time()
    for _ in range(800):
        try: G=nx.random_regular_graph(3,q)
        except: continue
        if not nx.is_connected(G): continue
        if not nx.check_planarity(G)[0]: continue
        tried+=1
        for c in range(0,min(6,q)+1):
            caps=set(random.sample(list(G),c))
            mid={v:random.randrange(3) for v in G if v not in caps}
            for v in caps: mid[v]=None
            if lift_ok(G,mid):
                found+=1; print("FOUND q",q,"c",c,"edges",list(G.edges())); break
        if found: break
    print("q",q,"tried",tried,"found",found,"time",round(time.time()-t0,1))
