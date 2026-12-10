#!/usr/bin/env python3
"""Check lefttosolve target status banners (ALREADY SOLVED etc.)."""
import re, sys, json, urllib.request
sys.stdout.reconfigure(encoding="utf-8")

def status(pid):
    url = f"https://lefttosolve.com/p/{pid}/agent.txt"
    req = urllib.request.Request(url, headers={"User-Agent": "x"})
    s = urllib.request.urlopen(req, timeout=60).read().decode("utf-8", "replace")
    m = re.search(r"== STATUS: ([A-Z _]+) =+\n([^\n]*)", s)
    if not m:
        return {"id": pid, "status": "no-banner"}
    return {"id": pid, "status": m.group(1).strip(), "detail": m.group(2).strip()[:160]}

if __name__ == "__main__":
    print(json.dumps([status(x) for x in sys.argv[1:]], indent=1, ensure_ascii=False))
