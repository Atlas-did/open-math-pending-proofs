import sys,time,collections
sys.stdout.reconfigure(encoding="utf-8")
import networkx as nx
base="D:/MathResearch/repos/oma-pending-proofs/docs/research/discoveries/eg-search/graphs/"
def build(G):
    ok,emb=nx.check_planarity(G)
    faces=[]; seen=set()
    for u,v in emb.edges():
        f=frozenset(emb.traverse_face(u,v))
        if f not in seen: seen.add(f); faces.append(set(f))
    D=nx.Graph(); D.add_nodes_from(range(len(faces)))
    for u,v in G.edges():
        ids=[i for i,f in enumerate(faces) if u in f and v in f]
        if len(ids)==2: D.add_edge(ids[0],ids[1])
    assign={}; blocks=[]
    for i,f in enumerate(faces):
        if len(f)!=5: continue
        tris=[j for j in D[i] if len(faces[j])==3]
        verts=set(f)
        for j in tris: verts|=faces[j]
        bid=len(blocks); blocks.append(verts)
        for v in verts: assign[v]=bid
    leftover=[v for v in G if v not in assign]
    left_ids={v:len(blocks)+i for i,v in enumerate(leftover)}
    port_of={}; block_ports={}
    for v in G:
        if v in assign:
            ext=[w for w in G[v] if assign.get(w)!=assign.get(v)]
            if ext:
                port_of[v]=len(block_ports.setdefault(assign[v],[]))
                block_ports[assign[v]].append(v)
    def qid(v): return assign.get(v,left_ids.get(v))
    E=[]
    for u,v in G.edges():
        a,b=qid(u),qid(v)
        if a==b: continue
        E.append((a,b,port_of.get(u),port_of.get(v)))
    return blocks,leftover,E,block_ports
def roles(G,blocks,block_ports):
    out={}
    for b in range(len(blocks)):
        H=G.subgraph(blocks[b]); ps=block_ports[b]; r={}
        for i in range(3):
            d=sorted(nx.shortest_path_length(H,ps[i],ps[j]) for j in range(3) if j!=i)
            r[i]='tip' if d==[2,3] else 'mid'
        out[b]=r
    return out
def check(name,maxL=16,cap=3000000):
    G=nx.from_graph6_bytes(open(base+name).read().strip().encode())
    blocks,leftover,E,block_ports=build(G); role=roles(G,blocks,block_ports)
    n=len(blocks)+len(leftover)
    adj=collections.defaultdict(list)
    for a,b,pa,pb in E:
        adj[a].append((b,pa,pb)); adj[b].append((a,pb,pa))
    cnt=collections.Counter(); dangerous=[]; t0=time.time()
    def dfs(s,path,inports):
        if len(path)>maxL: return
        u=path[-1]
        for w,pu,pw in adj[u]:
            if w==s and len(path)>=3:
                k=len(path)
                inports2=list(inports); inports2[0]=pw
                mn=k; g=0
                # incoming port at path[i] is inports[i]; outgoing at path[i] is edge to path[i+1]
                ok=True
                for i,b in enumerate(path):
                    if b>=len(blocks): continue
                    g+=1
                    pin=inports2[i]
                    nxt=path[(i+1)%k]
                    pout=None
                    # find port at b for edge to nxt
                    for w2,pu2,pw2 in adj[b]:
                        if w2==nxt: pout=pu2; break
                    if pout is None: ok=False; break
                    mn += 3 if (role[b][pin]=='tip' and role[b][pout]=='tip') else 2
                if ok:
                    cnt[k]+=1
                    if mn<=16<=k+6*g and len(dangerous)<5:
                        dangerous.append((tuple(path),mn,k+6*g))
                return
            if len(path)>=maxL: return
            if w==s or w in path: continue
            # simple canonical: w must be greater than s by index in nodes order
            # use vertex label min? use index
            if idx[w]<=idx[s]: continue
            dfs(s,path+[w],inports+[pw])
            if sum(cnt.values())>cap: return
    nodes_list=list(range(n)); idx={v:i for i,v in enumerate(nodes_list)}
    for s in nodes_list:
        dfs(s,[s],[None])
        if sum(cnt.values())>cap: break
    print("\n==",name,"cycles",dict(sorted(cnt.items())),"dangerous",dangerous,"time",round(time.time()-t0,1))
for name in ["markstrom24.g6","devallibus104.g6","c24_h7_168.g6"]:
    check(name)
