import sys,collections,itertools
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
    Q=nx.Graph(); Q.add_nodes_from(range(len(blocks)+len(leftover)))
    labels={}
    for u,v in G.edges():
        a,b=qid(u),qid(v)
        if a==b: continue
        pa=port_of.get(u); pb=port_of.get(v)
        Q.add_edge(a,b); labels[(a,b)]=(pa,pb); labels[(b,a)]=(pb,pa)
    return G,blocks,leftover,Q,labels,block_ports,assign,left_ids
def gadget_dists(G,verts):
    H=G.subgraph(verts)
    return {(a,b):nx.shortest_path_length(H,a,b) for a in verts for b in verts if a!=b}
def cycles_upto(Q,L):
    # enumerate simple cycles length <= L, canonical by min vertex and direction
    nodes=list(Q); adj={v:list(Q[v]) for v in nodes}; out=set()
    for s in nodes:
        def dfs(path):
            u=path[-1]
            for w in adj[u]:
                if w==s and len(path)>=3:
                    cyc=path[:]
                    # canonical rotate to min
                    k=cyc.index(min(cyc)); cyc=cyc[k:]+cyc[:k]
                    if tuple(cyc[::-1])<tuple(cyc): cyc=cyc[::-1]
                    out.add(tuple(cyc))
                elif w>s and w not in path and len(path)<L:
                    dfs(path+[w])
        dfs([s])
    return list(out)
for name in ["markstrom24.g6","devallibus104.g6","c24_h7_168.g6"]:
    G=nx.from_graph6_bytes(open(base+name).read().strip().encode())
    G,blocks,leftover,Q,labels,block_ports,assign,left_ids=build(G)
    dists={b:gadget_dists(G,blocks[b]) for b in range(len(blocks))}
    def lift(cyc):
        k=len(cyc); total=k
        for i,b in enumerate(cyc):
            if b>=len(blocks): continue
            prev=cyc[i-1]; nxt=cyc[(i+1)%k]
            p_in=labels[(b,prev)][0]  # port at b on edge to prev
            p_out=labels[(b,nxt)][0]
            total+=dists[b][(block_ports[b][p_in],block_ports[b][p_out])]
        return total
    maxL=16
    cycs=cycles_upto(Q,maxL)
    hist=collections.Counter(lift(c) for c in cycs)
    print("\n==",name,"cycles<=16",len(cycs))
    print("lift lengths",dict(sorted(hist.items())))
    bad=[(c,hist[lift(c)]) for c in cycs if lift(c) in (4,8,16)]
    print("cycles lifting to 4/8/16",len(bad))
    for c,l in bad[:5]: print(" ",c,"->",l)
