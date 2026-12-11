import json, math, sys
sys.stdout.reconfigure(encoding="utf-8")
def T_num(k,H): return 6*((H+1)*(2*k-1)-2*k)
def T_den(H): return H-5
def threshold(k,H):
    # n > T_num/T_den  <=>  n*T_den > T_num
    # smallest integer n: floor(T)+1
    return T_num(k,H)//T_den(H) + 1
def N(k):
    best=None
    for H in range(6,80):
        v=max(threshold(k,H),36*H)
        if best is None or v<best[0]: best=(v,H,threshold(k,H),36*H)
    return best
rows=[]
for k in range(5,41):
    v,H,t,c=N(k)
    paper=max(22*k-11,396)
    # verify: at n=v, H+1 high vertices contradict; capping count >=3
    ok_conc = v*T_den(H) > T_num(k,H)
    ok_cap = v >= 36*H
    rows.append({"k":k,"N":v,"H":H,"T":t,"cap":c,"paper":paper,"gain":paper-v,"conc_ok":ok_conc,"cap_ok":ok_cap})
print(json.dumps({"rows":rows},indent=1)[:1200])
with open("C:/Users/finef/.dsh/im/optimized-threshold-receipt.json","w",encoding="utf8") as f: json.dump({"method":"N(k)=min_H max(floor(6((H+1)(2k-1)-2k)/(H-5))+1,36H)","rows":rows},f,indent=1)
