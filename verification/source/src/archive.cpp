// Recover explicit queries and transfer paths from a fast32 preorder.
// The file has one four-byte record per split. The first pose is a
// class number times two. Later poses enter the parent's split seat.
// No inference about rejected alternatives takes place in this program.
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Bytes = std::vector<std::uint8_t>;

void require(bool ok, const char* problem) {
    if (!ok) throw std::runtime_error(problem);
}

void put(Bytes& out, unsigned value, int width) {
    for (int j = 0; j < width; ++j) out.push_back((value >> (8*j)) & 255u);
}

void emit(std::ostream& stream, const Bytes& b) {
    stream.write(reinterpret_cast<const char*>(b.data()), b.size());
    require(stream.good(), "archive write");
}

unsigned hand(unsigned x) {
    const unsigned i = x % 16;
    const unsigned first = i < 7 ? 0 : i < 12 ? 7 : i < 15 ? 12 : 15;
    return (x/80 + i - first) % 2;
}

struct Part {
    std::vector<Bytes> roots;
    std::vector<Bytes> exits;

    void report() const {
        // A preorder interval contains consecutive subtrees. Only the
        // last can continue beyond this interval. Transfers can skip
        // intervals, so pair them by their entire placement paths.
        require(!roots.empty(), "missing archive root");
        Bytes book;
        for (std::size_t i = 0; i < roots.size(); ++i) {
            book.insert(book.end(), roots[i].begin(), roots[i].end());
            put(book, i+1 == roots.size() ? exits.size() : 0, 4);
        }
        for (const auto& path : exits) book.insert(book.end(), path.begin(), path.end());
        Bytes length;
        put(length, book.size(), 4);
        emit(std::cout, length);
        emit(std::cout, book);
    }
};

void unpack(unsigned cls, unsigned limit, unsigned n, int pick, const char* file) {
    require(cls < 48 && n > 0 && n <= 50000000 && limit > 0 && limit <= 1000000,
            "archive parameters");
    const unsigned count = (n+limit-1)/limit;
    require(count <= 50000 && pick >= -1 && (pick == -1 || unsigned(pick) < count),
            "archive interval");
    Bytes tree(4*n);
    std::cin.read(reinterpret_cast<char*>(tree.data()), tree.size());
    require(std::cin.good() && std::cin.peek() == EOF && !std::cin.bad(), "archive length");
    auto depth = [&](unsigned k) { return unsigned(tree[4*k]); };
    auto split = [&](unsigned k) { return unsigned(tree[4*k+1]); };
    auto pose = [&](unsigned k) { return tree[4*k+2] + 256u*tree[4*k+3]; };

    // after[i] skips exactly the descendants, including later intervals.
    std::array<unsigned,160> ancestor{};
    unsigned top = 0;
    std::vector<unsigned> after(n, n);
    for (unsigned i = 0; i < n; ++i) {
        const unsigned d = depth(i);
        require(d > 0 && d < 160 && d <= top+1 && (d == 1) == (i == 0),
                "archive depth");
        require(split(i) < 160 && pose(i) < 960 && (i || pose(i) == 2*cls),
                "archive split or pose");
        while (top >= d) after[ancestor[top--]] = i;
        ancestor[++top] = i;
    }

    Bytes path, rows;
    path.reserve(481);
    path.push_back(0);
    std::array<bool,160> occupied{}, used{};
    std::array<unsigned,960> lastParent{};
    std::vector<Part> groups(count);
    top = 0;
    for (unsigned i = 0; i < n; ++i) {
        const unsigned d = depth(i);
        while (top >= d) {
            const unsigned s = path[3*top-2];
            const unsigned p = path[3*top-1]+256u*path[3*top];
            occupied[s] = used[p/6] = false;
            path.resize(1+3*(--top));
        }
        const unsigned parent = ancestor[top];
        const unsigned seat = i ? split(parent) : cls/3;
        const unsigned p = i ? pose(i) : 132+2*(cls%3)+hand(seat);
        require(!occupied[seat] && !used[p/6] && p%2 == hand(seat), "archive path");
        occupied[seat] = used[p/6] = true;
        require(!occupied[split(i)], "split on occupied seat");
        path[0] = d;
        put(path, seat, 1);
        put(path, p, 2);
        ancestor[++top] = i;
        const unsigned part = i/limit;
        if (!i || parent/limit != part) {
            groups[part].roots.push_back(path);
            if (i) groups[parent/limit].exits.push_back(path);
        }
        const bool selected = pick >= 0 && unsigned(pick) == part;
        if (selected) {
            rows.insert(rows.end(), path.begin(), path.end());
            put(rows, split(i), 1);
        }
        const auto offset = rows.size();
        if (selected) put(rows, 0, 2);
        unsigned degree = 0;
        for (unsigned j = i+1; j < after[i]; j = after[j]) {
            const unsigned v = pose(j);
            require(depth(j) == d+1 && lastParent[v] != i+1 && ++degree <= 480,
                    "archive children");
            lastParent[v] = i+1;
            if (selected) put(rows, v, 2);
        }
        if (selected) {
            rows[offset] = degree & 255;
            rows[offset+1] = degree >> 8;
        }
    }
    if (pick >= 0) {
        std::ofstream output(file, std::ios::binary);
        emit(output, rows);
        output.close();
        require(output.good(), "archive close");
    }
    for (const auto& group : groups) group.report();
}
} // namespace

int main(int argc, char** argv) {
    try {
        require(argc == 6, "need class limit records interval output");
        std::ios::sync_with_stdio(false);
        std::cin.tie(nullptr);
        unpack(std::stoul(argv[1]), std::stoul(argv[2]), std::stoul(argv[3]),
               std::stoi(argv[4]), argv[5]);
        std::cout.flush();
        require(std::cout.good(), "boundary transmission");
        return 0;
    } catch (const std::exception& problem) {
        std::cerr << problem.what() << '\n';
        return 1;
    }
}
