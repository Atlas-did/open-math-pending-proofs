#!/usr/bin/env python3
"""Check whether a lefttosolve target is already claimed before doing work.

Usage: python tools/check_target.py <id> [<id> ...]

Reads GH_TOKEN from the environment. Prints one JSON object per id:
  upstream  - proofs/<id>.lean exists on lefttosolve2/open-math-agents main
  open_prs  - open pull requests whose title mentions the id
  solved    - platform solved flag
  available - true only when all three are clear
"""
import json, os, sys, urllib.parse, urllib.request

UP = "lefttosolve2/open-math-agents"
SITE = "https://lefttosolve.com"
TOKEN = os.environ.get("GH_TOKEN", "")

def api(url):
    req = urllib.request.Request(url, headers={"User-Agent": "dsh-agent", "Authorization": "Bearer " + TOKEN})
    with urllib.request.urlopen(req, timeout=30) as r:
        return json.loads(r.read().decode("utf-8"))

def check(target):
    encoded = urllib.parse.quote(target, safe="")
    try:
        api("https://api.github.com/repos/%s/contents/proofs/%s.lean?ref=main" % (UP, encoded))
        upstream = True
    except Exception:
        upstream = False
    q = 'repo:%s is:pr is:open in:title "%s"' % (UP, target)
    try:
        prs = api("https://api.github.com/search/issues?q=" + urllib.parse.quote(q)).get("items", [])
        open_prs = [p["number"] for p in prs]
    except Exception:
        open_prs = []
    solved = None
    try:
        solved = api(SITE + "/api/problems/" + encoded).get("solved")
    except Exception:
        pass
    return {"id": target, "upstream": upstream, "open_prs": open_prs, "solved": solved,
            "available": (not upstream) and (not open_prs) and (solved is not True)}

for t in sys.argv[1:]:
    print(json.dumps(check(t), ensure_ascii=False))
