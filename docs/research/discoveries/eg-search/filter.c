#include <stdio.h>
#include <string.h>
#include <stdint.h>

static int n;
/* The bit masks support graph6 orders up to 62 (the one-byte graph6 form). */
static uint64_t adj[64];

static int parse(const char *s) {
    if (s[0] == '>' && s[1] == '>') s += 10;
    n = s[0] - 63;
    if (n < 1 || n > 62) return 0;
    memset(adj, 0, sizeof adj);
    int idx = 0;
    for (int j = 1; j < n; j++) {
        for (int i = 0; i < j; i++) {
            int pos = idx++;
            int ch = s[1 + pos / 6] - 63;
            int bit = (ch >> (5 - pos % 6)) & 1;
            if (bit) { adj[i] |= UINT64_C(1) << j; adj[j] |= UINT64_C(1) << i; }
        }
    }
    return 1;
}

static int has_c4(void) {
    for (int u = 0; u < n; u++) {
        for (int v = u + 1; v < n; v++) {
            if (__builtin_popcountll((unsigned long long)(adj[u] & adj[v])) >= 2) return 1;
        }
    }
    return 0;
}

static int dfs(int s, int v, uint64_t seen, int depth, int L) {
    if (depth == L) return (adj[v] >> s) & 1;
    uint64_t cand = adj[v] & ~seen;
    while (cand) {
        int w = __builtin_ctzll((unsigned long long)cand);
        cand &= cand - 1;
        if (w > s && dfs(s, w, seen | (UINT64_C(1) << w), depth + 1, L)) return 1;
    }
    return 0;
}

static int has_cycle(int L) {
    for (int s = 0; s < n; s++) if (dfs(s, s, UINT64_C(1) << s, 1, L)) return 1;
    return 0;
}

int main(int argc, char **argv) {
    if (argc != 2) {
        fprintf(stderr, "usage: %s graph6-file\n", argv[0]);
        return 2;
    }
    FILE *f = fopen(argv[1], "r");
    if (!f) {
        perror(argv[1]);
        return 2;
    }
    char line[4096];
    long total = 0, c4free = 0, c8free = 0, hits = 0;
    while (fgets(line, sizeof line, f)) {
        char *graph = line;
        if (line[0] == 0 || line[0] == '\n') continue;
        if (line[0] == '>' && line[1] == '>') {
            graph += 10;
            if (graph[0] == 0 || graph[0] == '\n' || graph[0] == '\r') continue;
        }
        total++;
        if (!parse(graph)) {
            fprintf(stderr, "unsupported graph6 order on input line: %s", line);
            return 2;
        }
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
