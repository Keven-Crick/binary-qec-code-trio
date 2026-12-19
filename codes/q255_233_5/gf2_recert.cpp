// Clean-room ISO C++20 GF(2) Symplectic Stabilizer Re-Certifier.
// Standard C++20 stdlib only; zero external libraries; zero author code; zero GF(4) assumptions.
//
// Input matrix format:
//   Line 1: n m
//   Next m lines: 2*n binary digits (0/1), columns 0..n-1 = X, n..2n-1 = Z.
//
// CLI:
//   gf2_recert <mat_txt> <d_target> <mode> <i_lo> <i_hi>
//     mode:
//       full_and_wit         : comm + rank + exact 2^m ball + direct brute-force w=1..d-1 + wt-d witness (e not in S)
//       ball_and_wit         : comm + rank + exact 2^m ball + wt-d witness (e not in S)
//       bf_w123_and_w4_range : comm + rank + direct brute-force w=1..3 + w=4 on i in [i_lo, i_hi)
//       bf_w4_range          : comm + rank + direct brute-force w=4 on i in [i_lo, i_hi)
//       bf_w1_to_d           : comm + rank + direct brute-force w=1..d_target (finds min logical in C^perp \ S)

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <utility>
#include <vector>

namespace {

constexpr int MAX_N = 256;
constexpr int MAX_M = 24;

struct BitVec512 {
    std::array<uint64_t, 8> w{};
    void set(int b) { w[static_cast<size_t>(b >> 6)] |= (1ULL << (b & 63)); }
    bool get(int b) const { return (w[static_cast<size_t>(b >> 6)] >> (b & 63)) & 1ULL; }
    void xor_with(const BitVec512 &o) {
        for (size_t i = 0; i < 8; i++) w[i] ^= o.w[i];
    }
    bool is_zero() const {
        uint64_t acc = 0;
        for (size_t i = 0; i < 8; i++) acc |= w[i];
        return acc == 0ULL;
    }
};

struct PauliItem {
    int q;
    int p; // 0 = X (1,0), 1 = Z (0,1), 2 = Y (1,1)
};

struct CodeGF2 {
    int n = 0;
    int m = 0;
    int rank = 0;
    int comm_errors = 0;
    std::vector<BitVec512> rows;
    std::vector<BitVec512> rref;
    std::vector<int> pivs;
    // Column syndromes: c0[q]=X, c1[q]=Z, c2[q]=Y (m-bit uint32_t)
    std::array<uint32_t, MAX_N> c0{}, c1{}, c2{};

    bool load(const std::string &path) {
        std::ifstream in(path);
        if (!in) return false;
        in >> n >> m;
        if (n <= 0 || n > MAX_N || m <= 0 || m > MAX_M) return false;
        rows.assign(static_cast<size_t>(m), BitVec512{});
        for (int r = 0; r < m; r++) {
            for (int c = 0; c < 2 * n; c++) {
                int v = 0;
                if (!(in >> v)) return false;
                if (v & 1) rows[static_cast<size_t>(r)].set(c);
            }
        }
        // 1. Exact GF(2) symplectic commutation check
        comm_errors = 0;
        for (int i = 0; i < m; i++) {
            for (int j = i; j < m; j++) {
                int acc = 0;
                for (int q = 0; q < n; q++) {
                    acc ^= (rows[static_cast<size_t>(i)].get(q) & rows[static_cast<size_t>(j)].get(n + q));
                    acc ^= (rows[static_cast<size_t>(i)].get(n + q) & rows[static_cast<size_t>(j)].get(q));
                }
                if (acc) comm_errors++;
            }
        }
        // 2. Exact GF(2) RREF for rank and in_rowspace_S
        rref = rows;
        pivs.clear();
        int r = 0;
        for (int c = 0; c < 2 * n && r < m; c++) {
            int p = -1;
            for (int i = r; i < m; i++) {
                if (rref[static_cast<size_t>(i)].get(c)) { p = i; break; }
            }
            if (p < 0) continue;
            if (p != r) std::swap(rref[static_cast<size_t>(r)], rref[static_cast<size_t>(p)]);
            for (int i = 0; i < m; i++) {
                if (i != r && rref[static_cast<size_t>(i)].get(c)) {
                    rref[static_cast<size_t>(i)].xor_with(rref[static_cast<size_t>(r)]);
                }
            }
            pivs.push_back(c);
            r++;
        }
        rank = r;
        rref.resize(static_cast<size_t>(rank));

        // 3. Build single-qubit binary symplectic syndromes
        // Symplectic inner product of row r=(rx,rz) with Pauli (px,pz) is rx*pz ^ rz*px
        for (int q = 0; q < n; q++) {
            uint32_t sx = 0, sz = 0, sy = 0;
            for (int ri = 0; ri < m; ri++) {
                bool rx = rows[static_cast<size_t>(ri)].get(q);
                bool rz = rows[static_cast<size_t>(ri)].get(n + q);
                if (rz) sx |= (1U << ri);        // X = (1,0) -> rz
                if (rx) sz |= (1U << ri);        // Z = (0,1) -> rx
                if (rx ^ rz) sy |= (1U << ri);   // Y = (1,1) -> rx ^ rz
            }
            c0[static_cast<size_t>(q)] = sx;
            c1[static_cast<size_t>(q)] = sz;
            c2[static_cast<size_t>(q)] = sy;
        }
        return true;
    }

    BitVec512 items_to_vec(const std::vector<PauliItem> &items) const {
        BitVec512 v{};
        for (const auto &it : items) {
            if (it.p == 0 || it.p == 2) v.set(it.q);
            if (it.p == 1 || it.p == 2) v.set(n + it.q);
        }
        return v;
    }

    bool in_rowspace_S(const BitVec512 &vec) const {
        BitVec512 cur = vec;
        for (int i = 0; i < rank; i++) {
            if (cur.get(pivs[static_cast<size_t>(i)])) {
                cur.xor_with(rref[static_cast<size_t>(i)]);
            }
        }
        return cur.is_zero();
    }

    bool commutes_all(const BitVec512 &vec) const {
        for (int i = 0; i < m; i++) {
            int acc = 0;
            for (int q = 0; q < n; q++) {
                acc ^= (rows[static_cast<size_t>(i)].get(q) & vec.get(n + q));
                acc ^= (rows[static_cast<size_t>(i)].get(n + q) & vec.get(q));
            }
            if (acc) return false;
        }
        return true;
    }

    bool is_nontrivial_logical(const std::vector<PauliItem> &items) const {
        BitVec512 v = items_to_vec(items);
        return commutes_all(v) && !in_rowspace_S(v);
    }

    uint32_t col_syn(int q, int p) const {
        return (p == 0) ? c0[static_cast<size_t>(q)]
                        : ((p == 1) ? c1[static_cast<size_t>(q)] : c2[static_cast<size_t>(q)]);
    }

    // Method 1: Exact direct-indexed 2^m syndrome-ball injectivity (zero hash collisions!)
    bool check_exact_ball(int radius, int64_t &ball_size_out) const {
        size_t tsz = 1ULL << static_cast<unsigned>(m);
        std::vector<uint8_t> seen(tsz, 0);
        seen[0] = 1;
        int64_t cnt = 1;
        if (radius >= 1) {
            for (int i = 0; i < n; i++) {
                for (int p1 = 0; p1 < 3; p1++) {
                    uint32_t s1 = col_syn(i, p1);
                    if (seen[s1]) { ball_size_out = cnt; return false; }
                    seen[s1] = 1; cnt++;
                }
            }
        }
        if (radius >= 2) {
            for (int i = 0; i < n; i++) {
                for (int p1 = 0; p1 < 3; p1++) {
                    uint32_t s1 = col_syn(i, p1);
                    for (int j = i + 1; j < n; j++) {
                        uint32_t a = s1 ^ c0[static_cast<size_t>(j)];
                        uint32_t b = s1 ^ c1[static_cast<size_t>(j)];
                        uint32_t c = s1 ^ c2[static_cast<size_t>(j)];
                        if (seen[a] || seen[b] || seen[c]) { ball_size_out = cnt; return false; }
                        seen[a] = 1; seen[b] = 1; seen[c] = 1; cnt += 3;
                    }
                }
            }
        }
        if (radius >= 3) {
            for (int i = 0; i < n; i++) {
                for (int p1 = 0; p1 < 3; p1++) {
                    uint32_t s1 = col_syn(i, p1);
                    for (int j = i + 1; j < n; j++) {
                        for (int p2 = 0; p2 < 3; p2++) {
                            uint32_t s2 = s1 ^ col_syn(j, p2);
                            for (int k = j + 1; k < n; k++) {
                                uint32_t a = s2 ^ c0[static_cast<size_t>(k)];
                                uint32_t b = s2 ^ c1[static_cast<size_t>(k)];
                                uint32_t c = s2 ^ c2[static_cast<size_t>(k)];
                                if (seen[a] || seen[b] || seen[c]) { ball_size_out = cnt; return false; }
                                seen[a] = 1; seen[b] = 1; seen[c] = 1; cnt += 3;
                            }
                        }
                    }
                }
            }
        }
        ball_size_out = cnt;
        return true;
    }

    // Find explicit weight-d logical witness via direct-indexed 2^m meet-in-the-middle (verified e not in S!)
    bool find_weight_d_witness(int d, std::vector<PauliItem> &wit_out) const {
        wit_out.clear();
        size_t tsz = 1ULL << static_cast<unsigned>(m);
        if (d == 3) {
            // Store wt-1 in table, test wt-2
            std::vector<int32_t> tab(tsz, -1);
            for (int i = 0; i < n; i++) {
                for (int p = 0; p < 3; p++) tab[col_syn(i, p)] = i * 3 + p;
            }
            for (int i = 0; i < n; i++) {
                for (int p1 = 0; p1 < 3; p1++) {
                    uint32_t s1 = col_syn(i, p1);
                    for (int j = i + 1; j < n; j++) {
                        for (int p2 = 0; p2 < 3; p2++) {
                            int32_t enc = tab[s1 ^ col_syn(j, p2)];
                            if (enc >= 0) {
                                int k = enc / 3, p3 = enc % 3;
                                if (k != i && k != j) {
                                    std::vector<PauliItem> cand = {{i, p1}, {j, p2}, {k, p3}};
                                    if (is_nontrivial_logical(cand)) { wit_out = std::move(cand); return true; }
                                }
                            }
                        }
                    }
                }
            }
            return false;
        }
        if (d == 5) {
            // Store wt-2 in table (packed (i*3+p1) | ((j*3+p2)<<12)), test wt-3
            std::vector<int32_t> tab(tsz, -1);
            for (int i = 0; i < n; i++) {
                for (int p1 = 0; p1 < 3; p1++) {
                    uint32_t s1 = col_syn(i, p1);
                    for (int j = i + 1; j < n; j++) {
                        for (int p2 = 0; p2 < 3; p2++) {
                            tab[s1 ^ col_syn(j, p2)] = (i * 3 + p1) | ((j * 3 + p2) << 12);
                        }
                    }
                }
            }
            for (int i = 0; i < n; i++) {
                for (int p1 = 0; p1 < 3; p1++) {
                    uint32_t s1 = col_syn(i, p1);
                    for (int j = i + 1; j < n; j++) {
                        for (int p2 = 0; p2 < 3; p2++) {
                            uint32_t s2 = s1 ^ col_syn(j, p2);
                            for (int k = j + 1; k < n; k++) {
                                for (int p3 = 0; p3 < 3; p3++) {
                                    int32_t enc = tab[s2 ^ col_syn(k, p3)];
                                    if (enc >= 0) {
                                        int a = (enc & 4095) / 3, pa = (enc & 4095) % 3;
                                        int b = (enc >> 12) / 3, pb = (enc >> 12) % 3;
                                        if (a != i && a != j && a != k && b != i && b != j && b != k) {
                                            std::vector<PauliItem> cand = {{i, p1}, {j, p2}, {k, p3}, {a, pa}, {b, pb}};
                                            if (is_nontrivial_logical(cand)) { wit_out = std::move(cand); return true; }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            return false;
        }
        if (d == 7) {
            // Store wt-3 in table (packed 3x10 bits), test wt-4
            std::vector<int32_t> tab(tsz, -1);
            for (int i = 0; i < n; i++) {
                for (int p1 = 0; p1 < 3; p1++) {
                    uint32_t s1 = col_syn(i, p1);
                    for (int j = i + 1; j < n; j++) {
                        for (int p2 = 0; p2 < 3; p2++) {
                            uint32_t s2 = s1 ^ col_syn(j, p2);
                            for (int k = j + 1; k < n; k++) {
                                for (int p3 = 0; p3 < 3; p3++) {
                                    int32_t enc = (i * 3 + p1) | ((j * 3 + p2) << 10) | ((k * 3 + p3) << 20);
                                    tab[s2 ^ col_syn(k, p3)] = enc;
                                }
                            }
                        }
                    }
                }
            }
            for (int i = 0; i < n; i++) {
                for (int p1 = 0; p1 < 3; p1++) {
                    uint32_t s1 = col_syn(i, p1);
                    for (int j = i + 1; j < n; j++) {
                        for (int p2 = 0; p2 < 3; p2++) {
                            uint32_t s2 = s1 ^ col_syn(j, p2);
                            for (int k = j + 1; k < n; k++) {
                                for (int p3 = 0; p3 < 3; p3++) {
                                    uint32_t s3 = s2 ^ col_syn(k, p3);
                                    for (int l = k + 1; l < n; l++) {
                                        for (int p4 = 0; p4 < 3; p4++) {
                                            int32_t enc = tab[s3 ^ col_syn(l, p4)];
                                            if (enc >= 0) {
                                                int a = (enc & 1023) / 3, pa = (enc & 1023) % 3;
                                                int b = ((enc >> 10) & 1023) / 3, pb = ((enc >> 10) & 1023) % 3;
                                                int c = ((enc >> 20) & 1023) / 3, pc = ((enc >> 20) & 1023) % 3;
                                                if (a != i && a != j && a != k && a != l &&
                                                    b != i && b != j && b != k && b != l &&
                                                    c != i && c != j && c != k && c != l) {
                                                    std::vector<PauliItem> cand = {{i, p1}, {j, p2}, {k, p3}, {l, p4}, {a, pa}, {b, pb}, {c, pc}};
                                                    if (is_nontrivial_logical(cand)) { wit_out = std::move(cand); return true; }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            return false;
        }
        return false;
    }

    // Method 2: Direct brute-force check over EVERY binary Pauli of weight w in [i_lo, i_hi)
    // Returns true if a nontrivial logical (in C^perp \ S) was found.
    bool brute_force_weight(int w, int i_lo, int i_hi, int64_t &checked_out, int64_t &in_cperp_out,
                            std::vector<PauliItem> &found_wit) const {
        checked_out = 0;
        in_cperp_out = 0;
        found_wit.clear();
        const uint32_t *p0 = c0.data(), *p1 = c1.data(), *p2 = c2.data();
        if (w == 1) {
            for (int i = i_lo; i < i_hi && i < n; i++) {
                checked_out += 3;
                if (__builtin_expect((p0[i] == 0U) | (p1[i] == 0U) | (p2[i] == 0U), 0)) {
                    for (int pa = 0; pa < 3; pa++) {
                        if (col_syn(i, pa) == 0U) {
                            in_cperp_out++;
                            std::vector<PauliItem> cand = {{i, pa}};
                            if (is_nontrivial_logical(cand)) { found_wit = std::move(cand); return true; }
                        }
                    }
                }
            }
            return false;
        }
        if (w == 2) {
            for (int i = i_lo; i < i_hi && i < n; i++) {
                for (int pa = 0; pa < 3; pa++) {
                    uint32_t s1 = col_syn(i, pa);
                    for (int j = i + 1; j < n; j++) {
                        checked_out += 3;
                        if (__builtin_expect((s1 == p0[j]) | (s1 == p1[j]) | (s1 == p2[j]), 0)) {
                            for (int pb = 0; pb < 3; pb++) {
                                if (s1 == col_syn(j, pb)) {
                                    in_cperp_out++;
                                    std::vector<PauliItem> cand = {{i, pa}, {j, pb}};
                                    if (is_nontrivial_logical(cand)) { found_wit = std::move(cand); return true; }
                                }
                            }
                        }
                    }
                }
            }
            return false;
        }
        if (w == 3) {
            for (int i = i_lo; i < i_hi && i < n; i++) {
                for (int pa = 0; pa < 3; pa++) {
                    uint32_t s1 = col_syn(i, pa);
                    for (int j = i + 1; j < n; j++) {
                        for (int pb = 0; pb < 3; pb++) {
                            uint32_t s2 = s1 ^ col_syn(j, pb);
                            for (int k = j + 1; k < n; k++) {
                                checked_out += 3;
                                if (__builtin_expect((s2 == p0[k]) | (s2 == p1[k]) | (s2 == p2[k]), 0)) {
                                    for (int pc = 0; pc < 3; pc++) {
                                        if (s2 == col_syn(k, pc)) {
                                            in_cperp_out++;
                                            std::vector<PauliItem> cand = {{i, pa}, {j, pb}, {k, pc}};
                                            if (is_nontrivial_logical(cand)) { found_wit = std::move(cand); return true; }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            return false;
        }
        if (w == 4) {
            for (int i = i_lo; i < i_hi && i < n; i++) {
                for (int pa = 0; pa < 3; pa++) {
                    uint32_t s1 = col_syn(i, pa);
                    for (int j = i + 1; j < n; j++) {
                        for (int pb = 0; pb < 3; pb++) {
                            uint32_t s2 = s1 ^ col_syn(j, pb);
                            for (int k = j + 1; k < n; k++) {
                                for (int pc = 0; pc < 3; pc++) {
                                    uint32_t s3 = s2 ^ col_syn(k, pc);
                                    for (int l = k + 1; l < n; l++) {
                                        checked_out += 3;
                                        if (__builtin_expect((s3 == p0[l]) | (s3 == p1[l]) | (s3 == p2[l]), 0)) {
                                            for (int pd = 0; pd < 3; pd++) {
                                                if (s3 == col_syn(l, pd)) {
                                                    in_cperp_out++;
                                                    std::vector<PauliItem> cand = {{i, pa}, {j, pb}, {k, pc}, {l, pd}};
                                                    if (is_nontrivial_logical(cand)) { found_wit = std::move(cand); return true; }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            return false;
        }
        if (w == 5) {
            for (int i = i_lo; i < i_hi && i < n; i++) {
                for (int pa = 0; pa < 3; pa++) {
                    uint32_t s1 = col_syn(i, pa);
                    for (int j = i + 1; j < n; j++) {
                        for (int pb = 0; pb < 3; pb++) {
                            uint32_t s2 = s1 ^ col_syn(j, pb);
                            for (int k = j + 1; k < n; k++) {
                                for (int pc = 0; pc < 3; pc++) {
                                    uint32_t s3 = s2 ^ col_syn(k, pc);
                                    for (int l = k + 1; l < n; l++) {
                                        for (int pd = 0; pd < 3; pd++) {
                                            uint32_t s4 = s3 ^ col_syn(l, pd);
                                            for (int a = l + 1; a < n; a++) {
                                                checked_out += 3;
                                                if (__builtin_expect((s4 == p0[a]) | (s4 == p1[a]) | (s4 == p2[a]), 0)) {
                                                    for (int pe = 0; pe < 3; pe++) {
                                                        if (s4 == col_syn(a, pe)) {
                                                            in_cperp_out++;
                                                            std::vector<PauliItem> cand = {{i, pa}, {j, pb}, {k, pc}, {l, pd}, {a, pe}};
                                                            if (is_nontrivial_logical(cand)) { found_wit = std::move(cand); return true; }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            return false;
        }
        if (w == 6) {
            for (int i = i_lo; i < i_hi && i < n; i++) {
                for (int pa = 0; pa < 3; pa++) {
                    uint32_t s1 = col_syn(i, pa);
                    for (int j = i + 1; j < n; j++) {
                        for (int pb = 0; pb < 3; pb++) {
                            uint32_t s2 = s1 ^ col_syn(j, pb);
                            for (int k = j + 1; k < n; k++) {
                                for (int pc = 0; pc < 3; pc++) {
                                    uint32_t s3 = s2 ^ col_syn(k, pc);
                                    for (int l = k + 1; l < n; l++) {
                                        for (int pd = 0; pd < 3; pd++) {
                                            uint32_t s4 = s3 ^ col_syn(l, pd);
                                            for (int a = l + 1; a < n; a++) {
                                                for (int pe = 0; pe < 3; pe++) {
                                                    uint32_t s5 = s4 ^ col_syn(a, pe);
                                                    for (int b = a + 1; b < n; b++) {
                                                        checked_out += 3;
                                                        if (__builtin_expect((s5 == p0[b]) | (s5 == p1[b]) | (s5 == p2[b]), 0)) {
                                                            for (int pf = 0; pf < 3; pf++) {
                                                                if (s5 == col_syn(b, pf)) {
                                                                    in_cperp_out++;
                                                                    std::vector<PauliItem> cand = {{i, pa}, {j, pb}, {k, pc}, {l, pd}, {a, pe}, {b, pf}};
                                                                    if (is_nontrivial_logical(cand)) { found_wit = std::move(cand); return true; }
                                                                }
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            return false;
        }
        return false;
    }
};

void print_wit_json(const std::vector<PauliItem> &wit) {
    std::cout << "[";
    for (size_t i = 0; i < wit.size(); i++) {
        if (i) std::cout << ",";
        std::cout << "[" << wit[i].q << "," << wit[i].p << "]";
    }
    std::cout << "]";
}

} // namespace

int main(int argc, char **argv) {
    if (argc != 6) {
        std::cerr << "Usage: gf2_recert <mat_txt> <d_target> <mode> <i_lo> <i_hi>\n";
        return 2;
    }
    auto t0 = std::chrono::steady_clock::now();
    std::string mpath = argv[1];
    int d_target = std::atoi(argv[2]);
    std::string mode = argv[3];
    int i_lo = std::atoi(argv[4]);
    int i_hi = std::atoi(argv[5]);

    CodeGF2 C;
    if (!C.load(mpath)) {
        std::cerr << "Failed to load matrix: " << mpath << "\n";
        return 2;
    }

    bool ball_checked_flag = false;
    bool ball_ok = false;
    int64_t ball_size = 0;
    bool wit_found = false;
    std::vector<PauliItem> wit_d;

    struct WStep {
        int w;
        int64_t checked;
        int64_t in_cperp;
        bool logical_found;
        double wall_s;
    };
    std::vector<WStep> bf_steps;
    bool any_low_logical = false;
    int low_logical_wt = 0;
    std::vector<PauliItem> low_wit;

    if (mode == "full_and_wit" || mode == "ball_and_wit") {
        ball_checked_flag = true;
        ball_ok = C.check_exact_ball((d_target - 1) / 2, ball_size);
        wit_found = C.find_weight_d_witness(d_target, wit_d);
    }

    if (mode == "full_and_wit" || mode == "bf_w1_to_d") {
        int wmax = (mode == "full_and_wit") ? (d_target - 1) : d_target;
        for (int w = 1; w <= wmax; w++) {
            auto tw0 = std::chrono::steady_clock::now();
            int64_t ch = 0, ic = 0;
            std::vector<PauliItem> fw;
            bool lf = C.brute_force_weight(w, 0, C.n, ch, ic, fw);
            double dw = std::chrono::duration<double>(std::chrono::steady_clock::now() - tw0).count();
            bf_steps.push_back({w, ch, ic, lf, dw});
            if (lf) {
                any_low_logical = true;
                low_logical_wt = w;
                low_wit = std::move(fw);
                break;
            }
        }
    } else if (mode == "bf_w123_and_w4_range") {
        for (int w = 1; w <= 3; w++) {
            auto tw0 = std::chrono::steady_clock::now();
            int64_t ch = 0, ic = 0;
            std::vector<PauliItem> fw;
            bool lf = C.brute_force_weight(w, 0, C.n, ch, ic, fw);
            double dw = std::chrono::duration<double>(std::chrono::steady_clock::now() - tw0).count();
            bf_steps.push_back({w, ch, ic, lf, dw});
            if (lf) { any_low_logical = true; low_logical_wt = w; low_wit = std::move(fw); break; }
        }
        if (!any_low_logical) {
            auto tw0 = std::chrono::steady_clock::now();
            int64_t ch = 0, ic = 0;
            std::vector<PauliItem> fw;
            bool lf = C.brute_force_weight(4, i_lo, i_hi, ch, ic, fw);
            double dw = std::chrono::duration<double>(std::chrono::steady_clock::now() - tw0).count();
            bf_steps.push_back({4, ch, ic, lf, dw});
            if (lf) { any_low_logical = true; low_logical_wt = 4; low_wit = std::move(fw); }
        }
    } else if (mode == "bf_w4_range") {
        auto tw0 = std::chrono::steady_clock::now();
        int64_t ch = 0, ic = 0;
        std::vector<PauliItem> fw;
        bool lf = C.brute_force_weight(4, i_lo, i_hi, ch, ic, fw);
        double dw = std::chrono::duration<double>(std::chrono::steady_clock::now() - tw0).count();
        bf_steps.push_back({4, ch, ic, lf, dw});
        if (lf) { any_low_logical = true; low_logical_wt = 4; low_wit = std::move(fw); }
    } else if (mode != "ball_and_wit") {
        std::cerr << "Unknown mode: " << mode << "\n";
        return 2;
    }

    double total_wall = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "{\"n\":" << C.n << ",\"m\":" << C.m
              << ",\"comm_errors\":" << C.comm_errors
              << ",\"rank\":" << C.rank << ",\"k\":" << (C.n - C.rank)
              << ",\"mode\":\"" << mode << "\",\"d_target\":" << d_target
              << ",\"i_lo\":" << i_lo << ",\"i_hi\":" << i_hi
              << ",\"ball_checked\":" << (ball_checked_flag ? "true" : "false")
              << ",\"ball_injective\":" << (ball_ok ? "true" : "false")
              << ",\"ball_size\":" << ball_size
              << ",\"wit_d_found\":" << (wit_found ? "true" : "false")
              << ",\"wit_d\":";
    print_wit_json(wit_d);
    std::cout << ",\"low_logical_found\":" << (any_low_logical ? "true" : "false")
              << ",\"low_logical_wt\":" << low_logical_wt
              << ",\"low_wit\":";
    print_wit_json(low_wit);
    std::cout << ",\"bf_steps\":[";
    for (size_t i = 0; i < bf_steps.size(); i++) {
        if (i) std::cout << ",";
        std::cout << "{\"w\":" << bf_steps[i].w
                  << ",\"checked\":" << bf_steps[i].checked
                  << ",\"in_cperp\":" << bf_steps[i].in_cperp
                  << ",\"logical_found\":" << (bf_steps[i].logical_found ? "true" : "false")
                  << ",\"wall_s\":" << bf_steps[i].wall_s << "}";
    }
    std::cout << "],\"wall_s\":" << total_wall << "}\n";
    return 0;
}
