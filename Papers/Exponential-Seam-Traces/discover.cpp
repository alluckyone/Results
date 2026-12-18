// Optional discovery replay, not part of the proof. No input or unbounded search.
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

using Pairing = std::array<int, 24>;  // At most 12 black and 12 white sites.

struct Trial {
    Pairing options{};
    bool want;
};

// Suppress each centre, pairing the two sites joined through it.
Trial trial(bool driver, const std::vector<int>& sizes, int n, int x, int z, int y) {
    Trial t{};
    auto link = [&](int i, int j) {
        t.options[i] = j;
        t.options[j] = i;
    };
    int i = 0, j = 0;
    auto theta = [&](int omitted) {
        int first = -1, last = -1;
        for (int arm = 0; arm < 3; ++arm) {
            int end = i + sizes[j++];
            if (arm == omitted) {
                for (; i < end; ++i) link(i, n+i);
            } else {
                if (first < 0) {
                    first = i;
                    last = n+end-1;
                } else {
                    link(first, i);
                    link(last, n+end-1);
                }
                for (; i < end-1; ++i) link(n+i, i+1);
                ++i;
            }
        }
    };
    auto bit = [&](int value) {
        int len = sizes[j++];
        for (int a = 0; a < len; ++a) link(i+a, n+i+(a+value)%len);
        i += len;
    };
    theta(x);
    if (driver) {
        bit(z);
        bit(y);
        t.want = z == 0 ? (y == 0 && x != 2) : (y == 0 ? x != 0 : x != 1);
    } else {
        theta(z);
        theta(y);
        t.want = (z+3-x)%3 < 2 && (y+6-x-z)%3 < 2;
    }
    return t;
}

int score(const std::vector<Trial>& table, const Pairing& wire, int n, int stop) {
    int errors = 0;
    for (const auto& t : table) {
        int v = 0, length = 0;
        do {
            v = wire[t.options[v]];
            ++length;
        } while (v != 0);
        if ((length == n) != t.want && ++errors >= stop) break;
    }
    return errors;
}

void transpose(Pairing& wire, int i, int j) {
    std::swap(wire[wire[i]], wire[wire[j]]);
    std::swap(wire[i], wire[j]);
}

bool search(bool driver) {
    std::mt19937 rng(driver ? 85 : 53);
    const int attempts = driver ? 2000 : 12000;
    for (int a = 0; a < attempts; ++a) {
        auto sizes = driver ? std::vector<int>{1,1,1,2,2} : std::vector<int>(9, 1);
        for (int k = 0; k < (driver ? 2 : 3); ++k) ++sizes[rng() % sizes.size()];
        int n = std::accumulate(sizes.begin(), sizes.end(), 0);
        std::vector<Trial> table;
        for (int x = 0; x < 3; ++x)
            for (int z = 0; z < (driver ? 2 : 3); ++z)
                for (int y = 0; y < (driver ? 2 : 3); ++y)
                    table.push_back(trial(driver, sizes, n, x, z, y));
        std::stable_partition(table.begin(), table.end(), [](const Trial& t) { return t.want; });
        Pairing wire{};
        std::iota(wire.begin(), wire.begin()+n, n);
        std::shuffle(wire.begin(), wire.begin()+n, rng);
        for (int i = 0; i < n; ++i) wire[wire[i]] = i;
        int cost = score(table, wire, n, table.size());
        for (int s = 0; s < 500 && cost; ++s) {
            int i = rng()%n;
            int j = rng()%n;
            if (i == j) continue;
            transpose(wire, i, j);
            int next = score(table, wire, n, cost+3);
            unsigned threshold = (next == cost+1 ? 2700 : 700) * (500-s) / 500;
            if (next <= cost || (next < cost+3 && rng()%10000 < threshold))
                cost = next;
            else
                transpose(wire, i, j);
        }
        if (cost == 0) {
            std::cout << (driver ? "driver" : "rotor") << " attempt " << a+1 << "; sizes:";
            for (int r : sizes) std::cout << ' ' << r;
            std::cout << "; wires:";
            for (int i = 0; i < n; ++i) std::cout << ' ' << wire[i]-n;
            std::cout << '\n';
            return true;
        }
    }
    std::cerr << "No zero-error wiring within the search budget\n";
    return false;
}

int main() {
    return search(true) && search(false) ? 0 : 1;
}
