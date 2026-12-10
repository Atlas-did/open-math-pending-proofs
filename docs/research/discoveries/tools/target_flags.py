#!/usr/bin/env python3
"""Flag suspicious platform Lean targets (D005 follow-up).

Usage: python target_flags.py id1 id2 ...
Fetches https://lefttosolve.com/p/<id>/agent.txt, extracts the
'== THE EXACT LEAN TARGET' block, and flags:
  - trivial-nonneg: target is just '0 <= a n' style
  - short: target body < 40 chars
  - true-literal: target concludes True
"""
import re, sys, json, urllib.request
sys.stdout.reconfigure(encoding="utf-8")

def fetch(pid):
    url = f"https://lefttosolve.com/p/{pid}/agent.txt"
    req = urllib.request.Request(url, headers={"User-Agent": "x"})
    return urllib.request.urlopen(req, timeout=60).read().decode("utf-8", "replace")

def extract(s):
    m = re.search(r"== THE EXACT LEAN TARGET[^\n]*\n([\s\S]*?)\n\n", s)
    if not m:
        return ""
    body = m.group(1)
    body = body.split("Declaration ")[0]
    return body.strip()

def flags(t):
    out = []
    if re.search(r":\s*∀[^,]*,\s*0\s*≤", t) or "0 ≤ a n" in t:
        out.append("trivial-nonneg")
    if len(t) < 40:
        out.append("short")
    if re.search(r"\bTrue\b", t):
        out.append("true-literal")
    return out

def main():
    args = sys.argv[1:]
    csv_path = None
    md = False
    ids = []
    i = 0
    while i < len(args):
        a = args[i]
        if a == "--csv" and i + 1 < len(args):
            csv_path = args[i + 1]; i += 2; continue
        if a == "--md":
            md = True; i += 1; continue
        ids.append(a); i += 1
    if csv_path:
        with open(csv_path, encoding="utf-8") as f:
            lines = [l for l in f.read().splitlines() if l.strip()]
        ids += [l.split(",")[0] for l in lines[1:]]
    res = []
    for pid in ids:
        try:
            t = extract(fetch(pid))
            res.append({"id": pid, "target": t[:400], "flags": flags(t)})
        except Exception as e:
            res.append({"id": pid, "error": str(e)[:120]})
    if md:
        print("| id | flags | target |")
        print("| --- | --- | --- |")
        for r in res:
            t = (r.get("target") or r.get("error") or "").replace("|", "\\|").replace("\n", " ")
            print(f"| {r['id']} | {','.join(r.get('flags', [])) or '-'} | {t[:80]} |")
    else:
        print(json.dumps(res, indent=1, ensure_ascii=False))

if __name__ == "__main__":
    main()
