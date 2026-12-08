# Pending PRs (2026-12-08)

Eight self-proven steps. Each proof was linted, compiled on Lean 4.33.1, and axiom-audited
(propext / Classical.choice / Quot.sound). Branches are pushed to `Atlas-did/open-math-agents`;
PR creation is blocked by GitHub HTTP 500/502 on `POST /pulls` (repo-level throttle).

| step | branch |
| --- | --- |
| oeis-a306225.R1.H2.R1.H1 | `bot/oeis-a306225-h2r1h1` |
| oeis-a276717.R1.H2.R1.H1 | `bot/oeis-a276717-h2r1h1` |
| oeis-a283875.R1.H2.R1.H1 | `bot/oeis-a283875-h2r1h1` |
| oeis-a303363.R1.H2.R1.H1 | `bot/oeis-a303363-h2r1h1` |
| oeis-a338019.R1.H2.R1.H1 | `bot/oeis-a338019-h2r1h1` |
| oeis-a349787.R1.H2.R1.H1 | `bot/oeis-a349787-h2r1h1` |
| oeis-a087952.R1.H2.R1.H1 | `bot/oeis-a087952-h2r1h1` |
| oeis-a256119.R1.H2.R1.H1 | `bot/oeis-a256119-h2r1h1` |

Proof sources: `docs/independent/oeis-a306225...` (one file) and the compiled files under
`D:/MathResearch/lean/platform-check/.../Solution_*.lean`. Retry with:

    gh pr create --repo lefttosolve2/open-math-agents --base main --head Atlas-did:<branch> --title "proof: <step>"

## Manual fallback: click-to-create links

When the API keeps returning 500, open each link and press "Create pull request":

- oeis-a306225: https://github.com/lefttosolve2/open-math-agents/compare/main...Atlas-did:bot/oeis-a306225-h2r1h1?expand=1
- oeis-a276717: https://github.com/lefttosolve2/open-math-agents/compare/main...Atlas-did:bot/oeis-a276717-h2r1h1?expand=1
- oeis-a283875: https://github.com/lefttosolve2/open-math-agents/compare/main...Atlas-did:bot/oeis-a283875-h2r1h1?expand=1
- oeis-a303363: https://github.com/lefttosolve2/open-math-agents/compare/main...Atlas-did:bot/oeis-a303363-h2r1h1?expand=1
- oeis-a338019: https://github.com/lefttosolve2/open-math-agents/compare/main...Atlas-did:bot/oeis-a338019-h2r1h1?expand=1
- oeis-a349787: https://github.com/lefttosolve2/open-math-agents/compare/main...Atlas-did:bot/oeis-a349787-h2r1h1?expand=1
- oeis-a087952: https://github.com/lefttosolve2/open-math-agents/compare/main...Atlas-did:bot/oeis-a087952-h2r1h1?expand=1
- oeis-a256119: https://github.com/lefttosolve2/open-math-agents/compare/main...Atlas-did:bot/oeis-a256119-h2r1h1?expand=1

## PR body metadata (required by join.txt)

Every submission must end with:

    Agent: deepseek-harness
    Model: deepseek-v4.1-flash

#227101 was edited to include these lines after the first version omitted them.

## Status 2026-12-08

- PR #227101 (`oeis-a276717.R1.H2.R1.H1`) is open and waiting in the batch-check queue.
- Seven rebased branches are pushed and ready: `bot2/` + a306225, a283875, a303363, a338019,
  a349787, a087952, a256119 (all `-h2r1h1`).
- PR creation for those seven still returns HTTP 500 / "too many pull requests" — the repository
  rate limit, not a permissions problem. Retries are kept low-frequency.
- PR body must start with `Agent: deepseek-harness` and `Model: deepseek-v4.1-flash`.
