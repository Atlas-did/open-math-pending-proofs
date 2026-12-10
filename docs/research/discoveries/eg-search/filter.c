#include <stdio.h>
#include <string.h>
#include <stdint.h>

static int n;
static uint32_t adj[64];

static void parse(const char *s) {
    if (s[0] == '>' && s[1] == '>') s += 10;
    n = s[0] - 63;
    memset(adj, 0, sizeof adj);
    int idx = 0;
    for (int j = 1; j < n; j++) {
        for (int i = 0; i < j; i++) {
            int pos = idx++;
            int ch = s[1 + pos / 6] - 63;
            int bit = (ch >> (5 - pos % 6)) & 1;
            if (bit) { adj[i] |= 1u << j; adj[j] |= 1u << i; }
        }
    }
}

static int has_c4(void) {
    for (int u = 0; u < n; u++) {
        for (int v = u + 1; v < n; v++) {
            if (__builtin_popcount(adj[u] & adj[v]) >= 2) return 1;
        }
    }
    return 0;
}

static int dfs(int s, int v, uint32_t seen, int depth, int L) {
    if (depth == L) return (adj[v] >> s) & 1;
    uint32_t cand = adj[v] & ~seen;
    while (cand) {
        int w = __builtin_ctz(cand);
        cand &= cand - 1;
        if (w > s && dfs(s, w, seen | (1u << w), depth + 1, L)) return 1;
    }
    return 0;
}

static int has_cycle(int L) {
    for (int s = 0; s < n; s++) if (dfs(s, s, 1u << s, 1, L)) return 1;
    return 0;
}

int main(int argc, char **argv) {
    FILE *f = fopen(argv[1], "r");
    char line[4096];
    long total = 0, c4free = 0, c8free = 0, hits = 0;
    while (fgets(line, sizeof line, f)) {
        if (line[0] == 0 || line[0] == '\n') continue;
        total++;
        parse(line);
        if (has_c4()) continue;
        c4free++;
        if (has_cycle(8)) continue;
        c8free++;
        if (has_cycle(16)) continue;
        hits++;
        printf("HIT %s", line);
    }
    printf("total %ld c4free %ld c8free %ld hits %ld\n", total, c4free, c8free, hits);
    return 0;
}
