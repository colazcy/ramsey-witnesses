// Independent certifier. No search scripts, seed files or recipes are read.
// c++ -O3 -std=c++20 tools/check_capped_lifts.cpp -o check
// ./check witness.matrix witness.g6 blocks s t
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using Matrix = vector<string>;
using U = uint64_t;
void require(bool ok, const string& why) {
    if (!ok) throw runtime_error(why);
}
Matrix read_matrix(const string& path) {
    ifstream file(path);
    Matrix a;
    for (string r; file >> r;) a.push_back(r);
    int n = (int)a.size();
    require(n > 0 && n <= 4096, "order outside checker's range");
    for (int i = 0; i < n; ++i) {
        require((int)a[i].size() == n && a[i].find_first_not_of("01") == string::npos,
                "expected binary square matrix");
        require(a[i][i] == '0', "loop");
        for (int j = 0; j < i; ++j) require(a[i][j] == a[j][i], "asymmetry");
    }
    return a;
}
void verify_g6(const Matrix& a, const string& path) {
    ifstream in(path);
    string g, extra;
    int n = (int)a.size();
    require((in >> g) && !(in >> extra), "expected a single graph6 record");
    for (unsigned char c : g) require(c >= 63 && c <= 126, "graph6 character");
    require(g.size() == 4+(n*(n-1)/2+5)/6 && g[0] == '~', "graph6 length");
    require(4096*(g[1]-63)+64*(g[2]-63)+g[3]-63 == n, "graph6 order");
    int k = 0;
    for (int j = 1; j < n; ++j)
        for (int i = 0; i < j; ++i, ++k)
            if (((g[4+k/6]-63) >> (5-k%6) & 1) != (a[i][j]-'0'))
                throw runtime_error("graph6 mismatch");
    if (k%6) require(((g.back()-63)&((1<<(6-k%6))-1)) == 0, "graph6 padding");
}

// A branch stops only if there are too few vertices left, or if an explicit
// partition into independent colour classes gives a sufficient upper bound.
// A successful search returns a concrete clique, checked again by the caller.
template<int W>
struct Clique {
    using Mask = array<U,W>;
    vector<Mask> row;
    int n;
    vector<int> path;
    uint64_t nodes = 0;
    Clique(const Matrix& a, bool invert):row(a.size()), n(a.size()) {
        require(n <= 64*W, "bitset overflow");
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                if (i != j && (a[i][j] == '1') != invert)
                    row[i][j/64] |= U(1) << (j%64);
    }
    static int size(const Mask& c) {
        int k = 0;
        for (U w : c) k += popcount(w);
        return k;
    }
    static int next(const Mask& c) {
        for (int w = 0; w < W; ++w) if (c[w]) return 64*w+countr_zero(c[w]);
        return -1;
    }
    static void erase(Mask& c, int v) {c[v/64] &= ~(U(1) << (v%64));}
    bool dfs(Mask c, int need) {
        ++nodes;
        if (need == 0) return true;
        if (size(c) < need) return false;
        // Vertices left after need-1 independent classes meet every possible
        // clique of the required size. Branch only on those vertices.
        Mask high = c;
        for (int col = 1; col < need; ++col) {
            Mask free = high;
            for (int w = 0; w < W; ++w) {
                while (free[w]) {
                    int v = w*64 + countr_zero(free[w]);
                    erase(high,v);
                    erase(free,v);
                    for (int i = w; i < W; ++i) free[i] &= ~row[v][i];
                }
            }
            if (next(high) < 0) return false;
        }
        for (int w = 0; w < W; ++w) {
            while (high[w]) {
                int v = w*64+countr_zero(high[w]);
                high[w] &= high[w]-1;
                erase(c,v);
                Mask sub;
                for (int j = 0; j < W; ++j) sub[j] = c[j] & row[v][j];
                path.push_back(v);
                if (dfs(sub,need-1)) return true;
                path.pop_back();
            }
        }
        return false;
    }
    bool find(int need) {
        path.clear();
        Mask all{};
        for (int i = 0; i < n; ++i) all[i/64] |= U(1) << (i%64);
        return dfs(all,need);
    }
};

void exhibit(const Matrix& a, const vector<int>& set, int want, bool independent) {
    require((int)set.size() == want, "wrong attaining set size");
    for (int i = 0; i < want; ++i) {
        int v = set[i];
        require(v >= 0 && v < (int)a.size(), "vertex out of bounds");
        for (int j = 0; j < i; ++j)
            require(v != set[j] && a[v][set[j]] == (independent?'0':'1'), "bad attaining set");
    }
    cout << (independent?"independent_set":"clique") << " =";
    for (int v : set) cout << ' ' << v;
    cout << '\n';
}

// Explore *all* independent subsets of a single block, then propagate the
// set of forbidden labels.  For two paths with equal mask, only the larger
// cardinality can matter. Predecessors recover a concrete optimum.
struct Chain {
    struct State {int score, parent, used;};
    vector<int> best{0}, labels;
    explicit Chain(int height) {
        constexpr int count = 1<<21;
        int out[21]{}, inside[21]{};
        for (int i = 0; i < 21; ++i) for (int j = 0; j < 21; ++j) {
            if (i%3 != j%3 && i%7 != j%7) inside[i] |= 1<<j;
            int d = (j-i+21)%21;
            if ((i%3 != j%3 && d%7 == 0) ||
                (i%3 == j%3 && (d%7 == 3 || d%7 == 5 || d%7 == 6)))
                out[i] |= 1<<j;
        }
        vector<pair<int,int>> options;
        for (int used = 0; used < count; ++used) {
            int ban = 0, rest = used;
            for (; rest; rest &= rest-1) {
                int i = countr_zero((unsigned)rest);
                if (inside[i] & used) break;
                ban |= out[i];
            }
            if (!rest) options.emplace_back(used,ban);
        }
        vector<int> index(count,-1);
        vector<vector<State>> states(height+1);
        vector<int> prev{0};
        states[0].push_back({0,-1,0});
        int winner = 0;
        for (int h = 1; h <= height; ++h) {
            vector<int> masks;
            for (int p = 0; p < (int)prev.size(); ++p) {
                int F = prev[p];
                for (auto [u,f] : options) if (!(u&F)) {
                    int k = F|f;
                    int& id = index[k];
                    if (id < 0) {
                        id = (int)masks.size();
                        states[h].push_back({-1,0,0});
                        masks.push_back(k);
                    }
                    int z = states[h-1][p].score + popcount((unsigned)u);
                    if (z > states[h][id].score) states[h][id] = {z,p,u};
                }
            }
            winner = 0;
            for (int i = 0; i < (int)masks.size(); ++i) {
                if (states[h][i].score > states[h][winner].score) winner = i;
                index[masks[i]] = -1;
            }
            best.push_back(states[h][winner].score);
            prev.swap(masks);
        }
        labels.resize(height);
        for (int h = height; h; --h) {
            labels[h-1] = states[h][winner].used;
            winner = states[h][winner].parent;
        }
        cout << "chain_alpha =";
        for (int z : best) cout << ' ' << z;
        cout << '\n';
    }
};

// Reconstruct a quotient with one node for each full 21-block and one node
// for each extra vertex. Validate every edge of the matrix, using CRT rather
// than the generator's Z/21 difference list.
Matrix quotient(const Matrix& a, int b) {
    int n = (int)a.size(), end = 21*b, q = b+n-end;
    Matrix r(q,string(q,'0'));
    for (int i = 0; i < n; ++i) {
        int u = i < end ? i/21 : b+i-end;
        for (int j = i+1; j < n; ++j) {
            int v = j < end ? j/21 : b+j-end;
            bool edge;
            if (j < end) {
                bool join = u != v && a[21*u][21*v] == '1';
                if (join) r[u][v] = r[v][u] = '1';
                int d = (j-i)%7;
                edge = u == v ? (i%3 != j%3 && d != 0) :
                    join || (i%3 != j%3 ? d == 0 : d == 3 || d == 5 || d == 6);
            } else {
                edge = a[i < end ? 21*u : i][j] == '1';
                if (edge) r[u][v] = r[v][u] = '1';
            }
            if (edge != (a[i][j] == '1')) throw runtime_error("matrix is not a uniform lift");
        }
    }
    return r;
}

void check_blue(const Matrix& a, int b, int t) {
    Matrix q = quotient(a,b);
    int z = (int)q.size()-b;
    int h = t-6;
    Matrix base(b,string(b,'0')), caps(z,string(z,'0'));
    for (int i = 0; i < b; ++i) base[i] = q[i].substr(0,b);
    for (int i = 0; i < z; ++i) caps[i] = q[b+i].substr(b);
    Clique<3> all(q,true);
    require(!all.find(h+1), "independent set too large in quotient");
    Clique<2> old(base,true);
    require(old.find(h), "no attaining independent set in base");
    Clique<2> aux(caps,true);
    int cap_alpha = 0;
    while (aux.find(cap_alpha+1)) ++cap_alpha;
    Chain dp(h);
    int upper = 0;
    for (int k = 0; k <= min(cap_alpha,h); ++k)
        upper = max(upper,k+dp.best[h-k]);
    cout << "quotient_alpha=" << h << " quotient_nodes_searched=" << all.nodes
         << " extra_alpha=" << cap_alpha << " alpha_upper=" << upper << '\n';
    require(upper == t-1, "blue bound did not close");
    sort(old.path.begin(),old.path.end());
    vector<int> example;
    for (int i = 0; i < h; ++i) for (int j = 0; j < 21; ++j)
        if ((dp.labels[i]>>j)&1) example.push_back(21*old.path[i]+j);
    exhibit(a,example,t-1,true);
}

// Every orbit of cliques meeting the old blocks has one with the least
// occupied block's first label set to 0.  Check the permutation itself
// before using it. All-extra cliques are searched separately.
void check_red(const Matrix& a, int b, int s) {
    int n = (int)a.size(), end = 21*b;
    auto shift = [end](int i) {return i >= end ? i : 21*(i/21)+(i+1)%21;};
    for (int i = 0; i < n; ++i) for (int j = 0; j < i; ++j)
        if (a[shift(i)][shift(j)] != a[i][j]) throw runtime_error("invalid symmetry");
    vector<int> example;
    uint64_t nodes = 0;
    for (int pivot = -1; pivot < end; pivot += (pivot < 0 ? 1 : 21)) {
        vector<int> vs;
        for (int j = pivot < 0 ? end : pivot+1; j < n; ++j)
            if (pivot < 0 || a[pivot][j] == '1') vs.push_back(j);
        int m = (int)vs.size();
        Matrix sub(m,string(m,'0'));
        for (int i = 0; i < m; ++i) for (int j = 0; j < m; ++j)
            sub[i][j] = a[vs[i]][vs[j]];
        auto run = [&](auto words) {
            Clique<decltype(words)::value> search(sub,false);
            int k = s-(pivot >= 0);
            require(!search.find(k), "red forbidden clique");
            if (example.empty() && search.find(k-1)) {
                if (pivot >= 0) example.push_back(pivot);
                for (int v : search.path) example.push_back(vs[v]);
            }
            nodes += search.nodes;
        };
        if (m <= 256) run(integral_constant<int,4>{});
        else if (m <= 512) run(integral_constant<int,8>{});
        else if (m <= 768) run(integral_constant<int,12>{});
        else if (m <= 1024) run(integral_constant<int,16>{});
        else run(integral_constant<int,64>{});
    }
    cout << "red_pivots=" << b+1 << " red_nodes_searched=" << nodes << '\n';
    exhibit(a,example,s-1,false);
}

int main(int argc, char** argv) {
    try {
        require(argc == 6, "usage: check MATRIX GRAPH6 BLOCKS S T");
        Matrix a = read_matrix(argv[1]);
        int n = (int)a.size(), b = stoi(argv[3]), s = stoi(argv[4]), t = stoi(argv[5]);
        require(b > 0 && b <= n/21 && s >= 4 && s <= n && t >= 11 && t <= 50, "parameters");
        verify_g6(a,argv[2]);
        int e = 0;
        for (auto& row : a) e += count(row.begin(),row.end(),'1');
        cout << "order=" << n << " edges=" << e/2 << " graph6=OK blocks=" << b
             << " extra_vertices=" << n-21*b << endl;
        check_blue(a,b,t);
        cout.flush();
        check_red(a,b,s);
        cout << "PASS omega(G)=" << s-1 << " omega(complement)=" << t-1
             << " R(" << s << ',' << t << ") >= " << n+1 << endl;
        return 0;
    } catch (const exception& e) {
        cerr << "FAIL " << e.what() << endl;
        return 1;
    }
}
