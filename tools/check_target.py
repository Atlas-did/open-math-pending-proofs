#!/usr/bin/env python3
"""Check whether a lefttosolve target is already claimed before doing work.

Usage: python tools/check_target.py <id> [<id> ...]

Reads GH_TOKEN from the environment. Prints one JSON object per id:
  upstream  - true/false, or null when GitHub could not be checked
  open_prs  - matching PR numbers, or null when GitHub search failed
  solved    - platform solved flag, or null when the API could not be checked
  available - true/false only when every check returned usable data; otherwise null
"""
import json, os, sys, urllib.error, urllib.parse, urllib.request

UP = "lefttosolve2/open-math-agents"
SITE = "https://lefttosolve.com"
TOKEN = os.environ.get("GH_TOKEN", "")

def api(url):
    headers = {"User-Agent": "dsh-agent"}
    if TOKEN:
        headers["Authorization"] = "Bearer " + TOKEN
    req = urllib.request.Request(url, headers=headers)
    with urllib.request.urlopen(req, timeout=30) as r:
        return json.loads(r.read().decode("utf-8"))

def check(target):
    encoded = urllib.parse.quote(target, safe="")
    result = {"id": target, "upstream": None, "open_prs": None, "solved": None, "errors": {}}
    try:
        api("https://api.github.com/repos/%s/contents/proofs/%s.lean?ref=main" % (UP, encoded))
        result["upstream"] = True
    except urllib.error.HTTPError as e:
        if e.code == 404:
            result["upstream"] = False
        else:
            result["errors"]["upstream"] = "GitHub returned HTTP %d" % e.code
    except Exception as e:
        result["errors"]["upstream"] = str(e)
    q = 'repo:%s is:pr is:open in:title "%s"' % (UP, target)
    try:
        prs = api("https://api.github.com/search/issues?q=" + urllib.parse.quote(q))
        result["open_prs"] = [p["number"] for p in prs.get("items", [])]
    except Exception as e:
        result["errors"]["open_prs"] = str(e)
    try:
        platform_problem = api(SITE + "/api/problems/" + encoded)
        result["solved"] = platform_problem.get("solved")
    except Exception as e:
        result["errors"]["solved"] = str(e)
    checks_complete = (
        result["upstream"] is not None
        and result["open_prs"] is not None
        and isinstance(result["solved"], bool)
        and not result["errors"]
    )
    result["available"] = (
        (not result["upstream"])
        and (not result["open_prs"])
        and (result["solved"] is False)
        if checks_complete else None
    )
    return result

for t in sys.argv[1:]:
    print(json.dumps(check(t), ensure_ascii=False))
