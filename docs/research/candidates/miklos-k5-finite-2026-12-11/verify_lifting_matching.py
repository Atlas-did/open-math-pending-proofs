import gzip, json, sys, time
sys.stdout.reconfigure(encoding="utf-8")
p="D:/MathResearch/repos/oma-pending-proofs/docs/research/candidates/miklos-k5-finite-2026-12-11/results_k5_17_milp.json.gz"
with gzip.open(p,"rt",encoding="utf8") as f: data=json.load(f)

def find_matching(edges_by_tree, k=5):
    # edges: list of list of (u,v)
    cand=[]
    for es in edges_by_tree:
        cand.append([(1<<u)|(1<<v) for u,v in es])
    order=sorted(range(k), key=lambda i: len(cand[i]))
    def dfs(pos, used):
        if pos==k: return []
        i=order[pos]
        for m in cand[i]:
            if m & used: continue
            r=dfs(pos+1, used|m)
            if r is not None: return [(i,m)]+r
        return None
    return dfs(0,0)

t0=time.time(); fails=[]; n=0
for rec in data["records"]:
    sol=rec["solution"]
    ebt=[sol[str(i)] if isinstance(sol,dict) else sol[i] for i in range(5)]
    m=find_matching(ebt)
    n+=1
    if m is None: fails.append(rec["class"])
print("checked",n,"fails",len(fails),"first",fails[:10],"s",round(time.time()-t0,1))
