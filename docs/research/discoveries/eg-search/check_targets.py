import sys,collections
sys.stdout.reconfigure(encoding="utf-8")
import networkx as nx
base="D:/MathResearch/repos/oma-pending-proofs/docs/research/discoveries/eg-search/graphs/"
sys.path.insert(0,"D:/MathResearch/repos/oma-pending-proofs/docs/research/discoveries/eg-search")
import lift_exact as L
def check(name,targets=(4,8,16)):
    G=nx.from_graph6_bytes(open(base+name).read().strip().encode())
    blocks,leftover,E,block_ports=L.build(G); role=L.roles(G,blocks,block_ports)
    n=len(blocks)+len(leftover); adj=collections.defaultdict(list)
    for a,b,pa,pb in E:
        adj[a].append((b,pa,pb)); adj[b].append((a,pb,pa))
    hit=[]
    def dfs(s,path,inp):
        if len(path)>16: return
        u=path[-1]
        for w,pu,pw in adj[u]:
            if w==s and len(path)>=3:
                k=len(path); inp2=list(inp); inp2[0]=pw
                mn=k; g=0
                for i,b in enumerate(path):
                    if b>=len(blocks): continue
                    g+=1
                    pin=inp2[i]; nxt=path[(i+1)%k]; pout=None
                    for w2,pu2,pw2 in adj[b]:
                        if w2==nxt: pout=pu2; break
                    mn += 3 if (role[b][pin]=='tip' and role[b][pout]=='tip') else 2
                mx=k+6*g
                for t in targets:
                    if mn<=t<=mx: hit.append((t,k,tuple(path),mn,mx))
                return
            if w==s or w in path or w<s: continue
            dfs(s,path+[w],inp+[pw])
    for s in range(n): dfs(s,[s],[None])
    print(name,"hits",len(hit),hit[:3])
for name in ["markstrom24.g6","devallibus104.g6","c24_h7_168.g6"]:
    check(name)
