"""Exact finite certificates for simple uniform edge coloring. No file access."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product, permutations
from math import comb, gcd
from functools import lru_cache


class Rejection(RuntimeError):
    pass


def check(ok, reason):
    if not ok:
        raise Rejection(reason)


rejections = set()


def reject(name, why, fn, *args, **kwargs):
    check(name not in rejections, "control name repeated")
    try:
        fn(*args, **kwargs)
    except Rejection as err:
        if err.args != (why,):
            raise RuntimeError("wrong rejection of " + name + ": " + str(err)) from err
        rejections.add(name)
        return
    raise RuntimeError("accepted " + name)


def pc(n):
    return bin(n).count("1")


def bits(n):
    while n:
        a = n & -n
        yield a.bit_length() - 1
        n ^= a


def simple(E, k):
    seen = set()
    for e in E:
        check(len(e) == k, "wrong uniformity")
        key = tuple(sorted(e))
        check(len(set(key)) == k, "point repeated in edge")
        check(key not in seen, "parallel supports")
        seen.add(key)


def profile(E, k, target, regular=False):
    check(len(target) == k, "profile length")
    if not E:
        check(not any(target), "empty profile")
        return
    # Every nonempty subset is counted only at its least vertex.
    # This stores one vertex link at a time, even for the full private lift.
    links = defaultdict(list)
    for e in E:
        z = tuple(sorted(e))
        for j, v in enumerate(z):
            links[v].append(z[j+1:])
    maxi = [0] * k
    for tails in links.values():
        maxi[0] = max(maxi[0], len(tails))
        for i in range(1, k):
            if len(tails) > maxi[i]:
                counts = Counter(a for tail in tails for a in combinations(tail, i))
                maxi[i] = max(maxi[i], max(counts.values(), default=0))
    for i, (actual, goal) in enumerate(zip(maxi, target), 1):
        check(actual == goal, "codegree order %d" % i)
    if regular:
        check(all(len(row) == target[0] for row in links.values()), "nonregular")


def is_matching(E, row):
    used = set()
    for i in row:
        check(0 <= i < len(E), "job out of range")
        check(used.isdisjoint(E[i]), "matching collision")
        used.update(E[i])


def lp(E, rows, dual, objective):
    # A general nonnegative edge price certificate, enumerating all matchings.
    total, cov = Q(0), [Q(0)] * len(E)
    for w, row in rows:
        check(w > 0, "nonpositive matching mass")
        is_matching(E, row)
        total += w
        for i in row:
            cov[i] += w
    check(all(x == 1 for x in cov), "wrong coverage")
    check(total == objective, "wrong objective")
    check(len(dual) == len(E) and all(x >= 0 for x in dual), "negative price")
    check(sum(dual) == total, "dual mass")
    stack = [(0, set(), Q(0))]
    count = 0
    while stack:
        start, used, value = stack.pop()
        count += 1
        check(value <= 1, "dual violation")
        for i in range(start, len(E)):
            if used.isdisjoint(E[i]):
                stack.append((i + 1, used.union(E[i]), value + dual[i]))
    return count


def cover(E, columns, color, D, a, exact=False):
    # Column masks encode the matching rows of weight one half.
    check(len(E) == len(columns) == len(color), "missing label")
    used, ordinary = {}, {}
    for e, m, c in zip(E, columns, color):
        check(0 <= m < 1 << (2 * D), "column outside palette")
        check(pc(m) == 2, "label coverage")
        check(0 <= c < a, "color outside palette")
        for v in e:
            check(used.get(v, 0) & m == 0, "column collision")
            check(ordinary.get(v, 0) & (1 << c) == 0, "color collision")
            used[v] = used.get(v, 0) | m
            ordinary[v] = ordinary.get(v, 0) | (1 << c)
    full = (1 << (2 * D)) - 1
    check(full in used.values(), "no star dual")
    if exact:
        check(all(m == full for m in used.values()), "missed regular vertex")
    return used, ordinary


def lift(E, k):
    check(k >= 4 and all(1 <= len(e) <= 3 for e in E), "lift dimensions")
    if not E:
        return []
    z = max(max(e) for e in E) + 1
    out = []
    for e in E:
        j = k - len(e)
        out.append(e + tuple(range(z, z + j)))
        z += j
    return out


def lift_test(E, H, k):
    check(len(E) == len(H), "lift label count")
    old = {v for e in E for v in e}
    fresh = set()
    for e, f in zip(E, H):
        check(len(f) == k and set(f) & old == set(e), "changed old incidence")
        new = set(f) - old
        check(len(new) == k - len(e) and new.isdisjoint(fresh), "nonprivate site")
        fresh.update(new)
    simple(H, k)


def petersen(d):
    check(d >= 3, "mode degree")
    return ([(j, (j + 1) % 5) for j in range(5)] +
            [(5 + j, 5 + (j + 2) % 5) for j in range(5)] +
            [(j, 5 + j) for layer in range(d - 2) for j in range(5)])


def role_map(E):
    out = []
    for i in range(10):
        unavailable = {z for j, z in enumerate(out) if (i, j) in E or (j, i) in E}
        out.append(min(set(range(4)) - unavailable))
    return out


def valid_role(lam):
    check(len(lam) == 10 and all(0 <= v < 4 for v in lam), "role range")
    check(all(lam[x] != lam[y] for x, y in petersen(3)), "role clash")


def perfect_check(E, d, rows):
    check(len(E) == 5 * d and Counter(v for e in E for v in e) ==
          Counter({i: d for i in range(10)}), "Petersen degree")
    check(len(rows) == 6, "base perfect count")
    for t in rows:
        is_matching(E, t)
        check(len(t) == 5, "perfect size")
    check(Counter(i for t in rows for i in t) == Counter({i: 2 for i in range(15)}),
          "base perfect coverage")
    for j in range(5):
        possible = {e - 10 for t in rows if j in t for e in t if e >= 10}
        check(possible == {(j - 1) % 5, (j - 3) % 5}, "spoke equations")


@lru_cache(None)
def pales(d):
    E = petersen(d)
    rows = [t for t in combinations(range(15), 5)
            if len(set(v for j in t for v in E[j])) == 10]
    perfect_check(E, d, rows)
    for t in product(range(d + 1), repeat=5):
        check(any(t[(j - 1) % 5] + t[(j - 3) % 5] != 1 for j in range(5)),
              "integer spoke obstruction")
    for b in range(d + 2):
        check((5 * (d - b) if b < d else 2 if b == d else 0) >= 2 * (d + 1 - b),
              "deficit inequality")
    for miss in range(15):
        deg = Counter(v for j, e in enumerate(E) if j != miss for v in e)
        check(sorted(deg.values()) == [d - 1] * 2 + [d] * 8, "defect parity")
    for t in range(3, d):
        rows.extend([tuple(range(5 * t, 5 * t + 5))] * 2)
    check(len(rows) == 2 * d, "mode columns")
    return tuple(sum(1 << j for j, row in enumerate(rows) if i in row)
                 for i in range(len(E)))


def mode_intersection(a, b, i):
    check(a & b == 1 << i, "mode intersection")


def zero_mask(w):
    return sum(1 << j for j, a in enumerate(w) if a == 0)


def layout(q, lam):
    valid_role(lam)
    hit = set()
    for i in range(q):
        for z in product(range(4), repeat=q - 1):
            words = [tuple(0 if j == i else (z[j - int(j > i)] + a) % 4
                           for j in range(q)) for a in lam]
            masks = [zero_mask(w) for w in words]
            for x, w in enumerate(words):
                check((i, x, w) not in hit, "mode overlap")
                hit.add((i, x, w))
            for x, y in petersen(3):
                mode_intersection(masks[x], masks[y], i)
            yield i, words, masks
    check(len(hit) == 10 * q * 4 ** (q - 1), "placement size")


def local_colors(d, q, masks, i, offset, D):
    out = [-1] * 10 + [offset + j // 5 for j in range(5 * (d - 2))]
    E = petersen(d)
    for base, step in ((0, 1), (5, 2)):
        ring = [base + (j * step) % 5 for j in range(5)]
        cut = next(j for j, a in enumerate(ring) if q > 2 or
                   all(masks[v] == 1 << i for v in E[a]))
        out[ring[cut]] = D if q <= 2 else D + i
        for h in range(4):
            out[ring[(cut + h + 1) % 5]] = offset + d - 2 + h % 2
    return out


def partition(sets, full):
    used = 0
    for a in sets:
        check(not (a & used), "truth overlap")
        used |= a
    check(used == full, "truth gap")


def word_data(w):
    cell = tuple(sum(1 << j for j, a in enumerate(w) if a == i) for i in range(4))
    full = (1 << len(w)) - 1
    C, unused, y01, y10 = cell
    A, B = C | y10, C | y01
    for r in (cell, (y10, C, full ^ A), (y01, C, full ^ B),
              (y01, y10, full ^ (A ^ B)), (C, full ^ C)):
        partition(r, full)
    return cell, (A, B, A ^ B, C)


def truth_tables():
    for a, b, c, d in product(range(2), repeat=4):
        for first in (0, 1):
            good = 0
            for y11, y00, y01, y10 in product(range(2), repeat=4):
                if first and y11 + y00 + y01 + y10 != 1:
                    continue
                if not first and y00:
                    continue
                if (y10 + y11, y01 + y11, y10 + y01, y11) == (a, b, c, d):
                    good += 1
            check(good == int((c, d) == (a ^ b, a * b)), "row logic")
    cnt = 0
    for q in (1, 2, 3):
        n = 1 << q
        ab = tuple(product(range(n), repeat=2))
        for f in product(range(2), repeat=n):
            cnt += 1
            linear = sum((f[a] ^ f[b]) != f[a ^ b] for a, b in ab)
            bad = sum(((f[a] ^ f[b]), f[a] * f[b]) != (f[a ^ b], f[a & b])
                      for a, b in ab)
            H = [sum((-1) ** (f[a] + pc(a & t)) for a in range(n)) for t in range(n)]
            check(sum(h * h for h in H) == n * n, "Parseval")
            check(sum(h ** 3 for h in H) == n * (n * n - 2 * linear), "cubic identity")
            t = H.index(max(H))
            g = [pc(t & a) % 2 for a in range(n)]
            check(sum(f[a] != g[a] for a in range(n)) * n <= bad, "parity error")
            check(sum(f[a & b] != g[a] * g[b] for a, b in ab) <= 3 * bad, "biased error")
            if t:
                check(sum(g[a] * g[b] for a, b in ab) * 4 == n * n, "product density")
            if pc(t) > 1:
                check(24 * bad >= n * n, "parity cutoff")
    counts = Counter(a ^ b for a in (0, 1, 2) for b in (0, 1, 2))
    check([counts[j] for j in range(4)] == [3, 2, 2, 2], "xor counts")
    for i in range(4):
        check(min(counts[i], 9 - counts[i]) >= 2, "translated error")
    return cnt


def expansion_constants():
    a = [Q(sum(comb(5 * u, k) ** 2 for k in range(u)), comb(2 * u, u) ** 4)
         for u in range(1, 8)]
    bounds = (63, 78, 71, 56, 42, 29, 20)
    check(all(x * 1000 < b for x, b in zip(a, bounds)), "head sum")
    check(sum(bounds) == 359 and Q(359, 1000) + Q(4, 50) < 1, "union total")
    check(Q(comb(40, 8) ** 2, 15 * comb(16, 8) ** 4) < Q(1, 50), "tail base")
    check(Q(5 ** 5, 4 ** 4) ** 2 * Q(9, 34) ** 4 < Q(3, 4), "tail ratio")
    for n in range(2, 51):
        for u in range(1, n // 2 + 1):
            for k in range(u):
                value = Q(comb(5 * (n - u), k), comb(n, u) ** 4)
                new = Q(comb(5 * (n + 1 - u), k), comb(n + 1, u) ** 4)
                check(new <= value, "union monotonicity")
    check(Q(144, 2 ** 14) < Q(1, 2), "old escape sum")


def matrix_test(n, shifts):
    check(n >= 1 and len(shifts) == 5, "five maps")
    # Positive definiteness on all vectors gives strict positivity on 1-perp.
    mat = [[Q(6 * int(i == j) - sum(((i + d) % n == j) + ((j + d) % n == i)
                                     for d in shifts)) + Q(5, n)
            for j in range(n)] for i in range(n)]
    for i in range(n):
        pivot = mat[i][i]
        check(pivot > 0, "expansion pivot")
        for j in range(i + 1, n):
            a = mat[j][i] * Q(pivot.denominator, pivot.numerator)
            for k in range(i + 1, n):
                mat[j][k] -= a * mat[i][k]


def affine_test(n, slope, t):
    check(gcd(n, slope) == 1, "not a permutation")
    walk = [1] + [0] * (n - 1)
    for step in range(t):
        nxt = [0] * n
        for i, a in enumerate(walk):
            for j in range(16):
                nxt[(slope * i + j) % n] += a
        walk = nxt
    check(sum(walk) == 16 ** t, "walk mass")
    check(n * min(walk) >= 2 * t * 16 ** (t - 1), "walk expansion")


@lru_cache(None)
def maps(n, old):
    if old:
        affine_test(n, 17, 2)
        pi = [[(17 * i + j) % n for i in range(n)] for j in range(16)]
    else:
        shifts = {25: (1, 2, 3, 4, 7), 27: (1, 2, 3, 4, 8),
                  33: (1, 2, 3, 4, 11), 51: (1, 2, 3, 6, 19)}.get(n, (1, 2, 3, 4, 5))
        matrix_test(n, shifts)
        pi = [[(i + j) % n for i in range(n)] for j in shifts]
    check(all(sorted(row) == list(range(n)) for row in pi), "image set")
    if n <= 15:
        for u in range(1, n // 2 + 1):
            for U in combinations(range(n), u):
                check(sum(r[i] not in U for i in U for r in pi) >= u, "cut expansion")
    return pi


def link_distance(a, b, t):
    check(pc(a ^ b) == t and (a | b) in (a, b), "link distance")


class Core:
    def __init__(self, D, old=False):
        check(D >= 3 and (not old or (D >= 6 and D % 3 == 0)), "degree parameter")
        self.old, self.D, self.q = old, D, D // 3
        self.M = 4 ** self.q
        self.full = (1 << self.q) - 1
        self.d = (3 + D % 3,) + (3,) * (self.q - 1)
        self.a = D + (1 if self.q <= 2 else self.q)
        self.nv = 0
        self.edges, self.masks = [], []
        self.ports, self.endpoints = defaultdict(list), {}
        self.arcs, self.roots = [], []
        self.data, self.light = {}, []
        self.lam = role_map(petersen(3))
        for w in product(range(4), repeat=self.q):
            self.word(w)
        for key, entries in self.ports.items():
            if self.old:
                self.cycle_network(key[1], entries)
            else:
                self.tree_network(key[1], entries)
        self.designated = self.nv
        expected = (1265 if old else (4 * 14 + 3 + 13 + 10)) * self.M
        check(self.nv == expected, "designated sites")
        self.E, self.F, self.C = [], [], []
        self.used = []
        for e, m in zip(self.edges, self.masks):
            check(1 <= len(e) <= 3 and len(e) == len(set(e)), "node positions")
            z = tuple(e) + tuple(self.point() for j in range(3 - len(e)))
            used = 0
            for i in bits(m):
                left = sum(self.d[:i])
                for c in range(left, left + self.d[i]):
                    self.E.append(z)
                    self.F.append(3 << (2 * c))
                    self.C.append(c)
                    used |= 1 << c
            self.used.append(used)
        self.base = len(self.E)
        self.nodes = len(set(self.E))
        for i, words, masks in layout(self.q, self.lam):
            d, left = self.d[i], sum(self.d[:i])
            f = pales(d)
            local = local_colors(d, self.q, masks, i, left, D)
            for j, (v, w) in enumerate(petersen(d)):
                self.E.append((self.endpoints[v, words[v]], self.endpoints[w, words[w]],
                               self.point()))
                self.F.append(f[j] << (2 * left))
                self.C.append(local[j])
                self.light.append(i)
        check(len(self.light) == 5 * D * self.M // 4, "light job count")
        u, ordinary = cover(self.E, self.F, self.C, D, self.a)
        check(all(pc(u.get(i, 0)) == 2 * D and pc(ordinary[i]) == D
                  for i in range(self.designated)), "saturation")
        check(max(Counter(self.E).values()) == D, "triple witness")
        if self.old:
            check(len(set(self.E[self.base:])) == len(self.light), "old light edges")
        else:
            self.aggregate()

    def point(self):
        self.nv += 1
        return self.nv - 1

    def node(self, mask, points=()):
        self.masks.append(mask)
        self.edges.append(list(points))
        return len(self.edges) - 1

    def link(self, i, j):
        check(self.masks[i] ^ self.masks[j] == self.full, "link polarities")
        v = self.point()
        self.edges[i].append(v)
        self.edges[j].append(v)
        return v

    def word(self, w):
        cell, x = word_data(w)
        C = x[3]
        ends = [self.point() for i in range(10)]
        for i, v in enumerate(ends):
            self.endpoints[i, w] = v
        if self.old:
            Y = [(1, m, w, i) for i, m in enumerate(cell)]
            X = [(0, a) for a in x]
            for row in (Y, [Y[3], Y[0], X[0]], [Y[2], Y[0], X[1]],
                        [Y[2], Y[3], X[2]], [Y[0], X[3]]):
                v = self.point()
                for z in row:
                    self.ports[z].append((v, z[0]))
            for v in ends:
                self.ports[0, C].append((v, 0))
            return
        a, b, c, d = [self.point() for _ in range(4)]
        self.node(cell[3], (a, c))
        self.node(cell[2], (b, c))
        Y = self.node(C, (a, b))
        for j, v in enumerate((a, b, c, d)):
            self.ports[0, x[j]].append((v, w, j))
        p0 = self.node(C, (d,))
        n1, n2 = [self.node(self.full ^ C) for i in range(2)]
        u, v = self.link(p0, n1), self.link(n1, Y)
        self.link(p0, n2)
        leaves = []
        for parent in (n1, n2, n2):
            p = self.node(C)
            self.link(parent, p)
            for j in range(2):
                m = len(leaves)
                leaf = self.node(self.full ^ C, ends[2*m:2*m+2])
                self.link(p, leaf)
                leaves.append(leaf)
        self.data[w] = [x, (a, b, c, d, u, v), leaves, [None] * 4]

    def tree_network(self, mask, entries):
        n = len(entries)
        pm = maps(n, False)
        check(n == 3 * 2 ** self.q + 3 ** (self.q - pc(mask)), "port histogram")
        trees = []
        for v, w, pos in entries:
            z = [self.node(mask if i in (1, 2, 7, 8, 9) else self.full ^ mask)
                 for i in range(10)]
            self.edges[z[0]].append(v)
            self.data[w][3][pos] = z[0]
            for i, j in enumerate((0, 0, 1, 1, 2, 2, 3, 4, 5), 1):
                self.link(z[i], z[j])
            trees.append(z)
        roots = [z[0] for z in trees]
        self.roots.append((mask, roots))
        for i, z in enumerate(trees):
            for r, (tail, head) in enumerate(zip((7, 7, 8, 8, 9), (3, 4, 5, 6, 6))):
                other = trees[pm[r][i]]
                self.link(z[tail], other[head])
                self.arcs.append((z[0], other[0]))

    def cycle_network(self, mask, entries):
        n = len(entries)
        pm = maps(n, True)
        cycles = []
        for v, positive in entries:
            z = [self.node(mask if i % 2 == 0 else self.full ^ mask) for i in range(34)]
            for j in range(34):
                self.link(z[j - 1], z[j])
            self.edges[z[1 - positive]].append(v)
            cycles.append(z)
        for j, z in enumerate(cycles):
            for i in range(16):
                self.link(z[2 * i + 2], cycles[pm[i][j]][2 * i + 3])

    def split_test(self):
        orig = self.a, self.C, self.used
        self.C = [c + ((j + j // 7) % 2) * self.a for j, c in enumerate(self.C)]
        self.a *= 2
        cover(self.E, self.F, self.C, self.D, self.a)
        self.used = []
        index = 0
        for mask in self.masks:
            cnt = sum(self.d[i] for i in bits(mask))
            self.used.append(sum(1 << c for c in self.C[index:index+cnt]))
            index += cnt
        check(index == self.base, "node label groups")
        cost = self.aggregate()
        self.a, self.C, self.used = orig
        return cost

    def aggregate(self):
        allbits = (1 << self.a) - 1
        t = self.a - self.D
        use = self.used
        absent = [allbits ^ m for m in use]
        f = {}
        total = 0
        for mask, group in self.roots:
            f[mask] = sum(1 << j for j in range(self.a)
                          if 2 * sum((absent[z] >> j) & 1 for z in group) > len(group))
            err = sum(pc(absent[z] ^ f[mask]) for z in group)
            check(err <= 15 * len(group) * t, "majority cost")
            total += err
        crossing = [pc(absent[i] ^ absent[j]) for i, j in self.arcs]
        check(max(crossing) <= 6 * t and 2 * total <= sum(crossing), "root paths")
        dirty = [0] * self.a
        losses = [0] * self.a
        used = [0] * self.designated
        for e, c in zip(self.E, self.C):
            for v in e:
                if v < self.designated:
                    used[v] |= 1 << c
        for w, (x, pts, leaves, rr) in self.data.items():
            m = 0
            for v in pts:
                m |= allbits ^ used[v]
            for a, root in zip(x, rr):
                m |= f[a] ^ absent[root]
            clean = allbits ^ m
            a, b, c, d = [f[j] for j in x]
            check(((a ^ b ^ c) | ((a & b) ^ d)) & clean == 0, "clean word")
            for j in bits(m):
                dirty[j] += 1
            for i in range(10):
                loss = absent[leaves[i // 2]] & use[rr[3]]
                check(pc(loss) <= 2 * t, "one-sided leaf errors")
                for j in bits(loss):
                    losses[j] += 1
        check(sum(dirty) <= 66 * t * self.M and sum(losses) <= 20 * t * self.M,
              "dirty totals")
        assigned = []
        for j in range(self.a):
            walsh = [sum((-1) ** (((f[x] >> j) & 1) + pc(x & m))
                         for x in range(1 << self.q)) for m in range(1 << self.q)]
            m = walsh.index(max(walsh))
            i = next(bits(m)) if pc(m) == 1 else 0
            assigned.append(i)
            wrong = sum(c == j and k != i for c, k in zip(self.C[self.base:], self.light))
            check(wrong <= 45 * dirty[j] + losses[j], "off-mode inequality")
        for i in range(self.q):
            wrong = sum(k == i and assigned[c] != i
                        for k, c in zip(self.light, self.C[self.base:]))
            check(2 * wrong >= self.M * (self.d[i] + 1 - assigned.count(i)),
                  "mode deficit")
        return total, sum(losses)


def prime(n):
    return n > 1 and all(n % a for a in range(2, n) if a * a <= n)


def validate_field(k, D, p):
    check(p > max(k, D), "field size")
    check(prime(p), "field primality")


def slope_test(k, p, t, family):
    check(len(family) == t * p, "slope count")
    hits = Counter(x for e in family for x in e)
    check(hits == Counter({(a, z): t for a in range(k) for z in range(p)}),
          "slope degrees")
    seen = set()
    for e in family:
        check(len(e) == k and sorted(a for a, z in e) == list(range(k)), "transversal")
        pairs = set(combinations(sorted(e), 2))
        check(not (seen & pairs), "slope intersection")
        seen |= pairs


def lateral(k, p, h, z):
    return tuple((a, (z + a * h) % p) for a in range(k))


def regular_system(E, columns, color, k, D, a, p):
    validate_field(k, D, p)
    simple(E, k)
    u, ordinary = cover(E, columns, color, D, a)
    H, F, C = [], [], []

    def vtx(x, b, y):
        return (x * k + b) * p + y

    for e, m, c in zip(E, columns, color):
        for b, y in product(range(k), range(p)):
            H.append(tuple(vtx(x, b, y) for x in e))
            F.append(m)
            C.append(c)
    for x in u:
        free = list(bits(((1 << (2 * D)) - 1) ^ u[x]))
        avail = list(bits(((1 << a) - 1) ^ ordinary[x]))
        t = len(free) // 2
        check(len(free) == 2 * t and len(avail) >= t, "deficit budget")
        for h in range(t):
            mask = (1 << free[2*h]) | (1 << free[2*h+1])
            for z in range(p):
                H.append(tuple(vtx(x, b, y) for b, y in lateral(k, p, h, z)))
                F.append(mask)
                C.append(avail[h])
    simple(H, k)
    check(len(H) == len(u) * p * D, "regular incidence total")
    profile(H, k, (D, D, D) + (1,) * (k - 3), True)
    cover(H, F, C, D, a, True)
    return len(H)


def color_count(E, a, first=False):
    # Recursion uses precisely the proper assignments counted in (6.1).
    nbr = [set(j for j, f in enumerate(E) if j != i and set(e).intersection(f))
           for i, e in enumerate(E)]
    used = [-1] * len(E)

    def rec(left, top):
        if not left:
            return 1
        i = max(sorted(left), key=lambda j: (len({used[k] for k in nbr[j] if used[k] >= 0}),
                                             len(nbr[j])))
        bad = {used[k] for k in nbr[i]}
        total = 0
        for c in range(min(a, top + 1)):
            if c not in bad:
                used[i] = c
                total += (a - top if c == top else 1) * rec(left - {i}, max(top, c+1))
                used[i] = -1
                if first and total:
                    return 1
        return total
    return rec(set(range(len(E))), 0)


def polynomial(E, a):
    edges = [(i, j) for i, j in combinations(range(len(E)), 2) if set(E[i]) & set(E[j])]
    ans = 0
    for m in range(1 << len(edges)):
        parts = list(range(len(E)))
        for idx in bits(m):
            i, j = edges[idx]
            p, q = parts[i], parts[j]
            parts = [p if t == q else t for t in parts]
        ans += (-1) ** pc(m) * a ** len(set(parts))
    return ans


def prefix(m, counts):
    check(0 < m < len(counts), "prefix range")
    check(counts[m] == 0, "prefix still colorable")
    check(counts[m-1] > 0, "not first zero")


def instances():
    P = petersen(3)
    sizes = tuple(sum(1 for _ in layout(q, role_map(P))) for q in range(1, 6))
    check(sizes == (1, 8, 48, 256, 1280), "geometry counts")
    for t in range(8):
        for a in (2, 3, 4):
            check(color_count(P[:t], a) == polynomial(P[:t], a), "count formula")
    for k, D, p in ((4, 3, 5), (5, 3, 7), (7, 6, 11), (11, 9, 13)):
        validate_field(k, D, p)
        family = [lateral(k, p, h, z) for h in range(D) for z in range(p)]
        slope_test(k, p, D, family)
    old = Core(6, True)
    check((len(old.E), len(set(old.E)), old.designated) == (40920, 9572, 20240),
          "original full instance")
    H = lift(old.E, 4)
    lift_test(old.E, H, 4)
    profile(H, 4, (6, 6, 6, 1))
    cover(H, old.F, old.C, 6, 7)
    print("Original D=6: supports=9572 jobs=40920 designated=20240 F=6 chi=7")
    del H, old
    special, lengths, direct = [], [], []
    for d in range(3, 9):
        obj = Core(d)
        lengths.append(len(obj.E))
        profile(obj.E, 3, (d, d, d))
        m = len(obj.E)
        if obj.q == 1:
            # The only light copy is disjoint from the positive-multiplicity core.
            check({v for e in obj.E[:obj.base] for v in e}.isdisjoint(
                  v for e in obj.E[obj.base:] for v in e), "one-mode factorization")
            rows = obj.E[obj.base:]
            counts = [color_count(rows[:i], d, True) for i in range(len(rows)+1)]
            hit = counts.index(0)
            prefix(hit, counts)
            check(not any(counts[hit:]), "zero propagation")
            special.append(hit)
            m = obj.base + hit
            check(color_count(rows[:hit], d+1, True) > 0, "prefix upper certificate")
        for k in (4, 5, 7):
            E = lift(obj.E, k)
            lift_test(obj.E, E, k)
            profile(E, k, (d, d, d) + (1,) * (k - 3))
            cover(E, obj.F, obj.C, d, obj.a)
            cover(E[:m], obj.F[:m], obj.C[:m], d, obj.a)
            if d == 3 and k in (4, 5):
                for size in (len(E), m):
                    p = 5 if k == 4 else 7
                    direct.append(regular_system(E[:size], obj.F[:size], obj.C[:size],
                                                 k, d, obj.a, p))
    check(lengths == [348, 464, 580, 2784, 3248, 3712], "short network sizes")
    check(special == [14, 19, 24], "first failing prefixes")
    check(direct == [10590, 10560, 22134, 22071], "regular example sizes")
    check(sizes == (1, 8, 48, 256, 1280), "shift geometry sizes")
    extra = Core(9)
    errors, losses = extra.split_test()
    check(errors == 1108 and losses == 2146, "noncanonical discrepancies")
    H = lift(extra.E, 4)
    lift_test(extra.E, H, 4)
    profile(H, 4, (9, 9, 9, 1))
    cover(H, extra.F, extra.C, 9, 12)
    print("D=9 jobs=%d split-color root errors=%d directed leaf errors=%d" %
          (len(H), errors, losses))
    print("Short network D=3..8: jobs=%s full chi=D+1 ranks=4,5,7" % (tuple(lengths),))
    print("First failing light prefixes D=3..5: %s" % (tuple(special),))
    print("Regular D=3: rank 4 then 5, full and prefix sizes=%s" % (tuple(direct),))
    print("Shift geometry q=1..5: %s" % (sizes,))


def negative_budget(distance=6, fan=5, port=15, roots=4, checks=6, dirt=66,
                    cut=24, charge=45, leaf=2, off=2990, factor=5981,
                    mult=17943, all_d=17945, original=247737603):
    check(distance >= 3 + 1 + 2, "path cost")
    check(fan == 5 and 2 * port >= distance * fan, "majority coefficient")
    check(roots == 4, "root count")
    check(checks == 3 + 3, "equation links")
    check(dirt >= roots * port + checks, "dirty budget")
    check(Q(9, 16) * Q(2, 9) == Q(1, 8) and cut >= 3 * 8, "parity threshold")
    check(charge >= 3 * 10 and charge >= 5 * (Q(cut, 4) + 3), "bad-color cost")
    check(2 * leaf >= 4, "directed leaf cost")
    check(off >= charge * dirt + 10 * leaf, "off-mode cost")
    check(factor >= 1 + 2 * off, "defect conversion")
    check(mult >= 3 * factor, "divisible slope")
    check(all_d >= mult + 2, "remainder slope")
    check(all_d < original, "slope comparison")
    check(34 == 2 * (1 + 16) and 50 == 34 + 16 and 2 * 16 + 1 == 33, "old wiring")
    check(15 == 4 + 3 * 3 + 2 and 1265 == 50 * 25 + 5 + 10, "old sites")
    check(34 * 30 + 33 == 1053 and 34 * 24 == 816 and 5 * 816 == 4080,
          "old decoder")
    check(1 + 16 * 4080 * 1265 == 82579201 and original >= 3 * 82579201,
          "old slope")
    for q in (1, 2, factor-1, factor, factor+1, 2*factor-1, 3*factor, 10**40):
        t = (q + factor - 1) // factor
        for r in range(3):
            check((t-1)*factor < q <= t*factor and all_d*t >= 3*q+r, "ceiling example")
    check(4 * 14 + 3 + 13 + 10 == 82, "new sites")


def dom(name, terms, b, power):
    # Exponents in eighths. For s>=2^1024 compare after dividing by s^(power/8).
    total = Q(0)
    for coeff, exp in terms:
        check(coeff >= 0 and exp <= power, name + " exponent")
        total += Q(coeff) * Q(1, 1 << min(256, 128 * (power - exp)))
    check(total <= b, name + " margin")


def power_checks(degree=72, threshold=26, array=34, switch=8, step=2,
                 mix=17, charge=13, joint=20, eta=28, growth=12,
                 error=1026, pal0=100, pal1=300, pal2=600, pal3=800):
    # Rational coefficient checks and monomial dominations on the entire range.
    check(degree == 72 and Q(degree - 1, degree) < Q(510, 511), "degree scale")
    check(error >= 1024 + 2, "greedy range")
    check(1 << 32 > 1024 and 1024 > 2 * 32, "log endpoint and derivative")
    check(2**30 <= 2**32 and 7202 * (1 << 32) < 1 << 512, "LLL exponent")
    check(pal0 >= 4 * 25 and pal1 - pal0 >= 4 * 50, "vacancy slack")
    check(pal2 - pal1 >= 4 * 75, "job slack")
    check(pal3 - pal2 >= 200, "repair palette")
    dom("palette", [(3, 0), (pal3+1, -8)], 4, 0)
    check(Q((50-12)**2, 2*50) >= Q(1, 8), "repair tail")
    check(threshold + 1 - degree <= -45, "pair atom")
    check(3 - threshold <= -23, "singleton pair atom")
    check(array - 2*step - threshold >= 4, "initial tail")
    check(switch - 2*step - 1 >= 3, "waiting tail")
    check(mix >= step * 8 + 1, "mix trial count")
    check(8*switch + 1 + 2*mix <= 8 * charge, "freeze partners")
    check(Q(1, 4) + Q(1, 8) <= Q(3, 4) and 1-Q(2, 8)==Q(3, 4),
          "geometric powers")
    check(Q(1, 2) * Q(1, 8) == Q(1, 16) and 2 * 33 == 66, "geometric sum")
    dom("mix width", [(300, 8*step)], 1, mix)
    dom("array log", [(35, 0)], 1, 1)
    check(35 <= (1 << 96), "array log domination")
    dom("geometric dependence", [(2, 2*mix)], 1, 16*array)
    dom("init exponent", [(64*(6+102+6), 1)], 1, 32)
    dom("relative error", [(6600, -16), (300, -15)], 1, -8)
    check(Q(1, 8) * Q(1, 2) * Q(1, 4) == Q(1, 64), "array Chernoff")
    # Multiplicative losses measured in units of h, using xi<=h/100.
    check(75 - 2*3*Q(1, 100) >= 74 and 50 - Q(6, 100) >= 49, "initial bounds")
    dom("step sum", [(4, -15)], Q(1, 100), -8)
    check(74 - 2 * Q(4, 100) >= 70 and 49 - Q(7, 100) >= 45, "switch bounds")
    check(64 * 3 * 2 * 4 == 1536 and 8*(array-45) + 2*mix == -54, "early row")
    check(64 * 3 * 2 == 384 and 8*(switch-23) + 2*mix == -86, "late row")
    dom("variance", [(1536, -54), (384, -86)], 1, -48)
    dom("dependency", [(1, 0), (120, 16*degree+8*array+2*mix)], 1, 800*degree)
    dom("freeze", [(1, 8*(charge-23)), (4, 8*(charge-45)),
                   (4, 8*(charge+threshold-45))], 1, -40)
    check(charge-45 <= -32 and 2*3-23 == -17, "frozen row")
    dom("designation slack", [(210,-8)], 1, 0)
    check(70 - 3*Q(4, 3) >= 66 and Q(6**2, 2*4*2) >= 1, "designation mean")
    check(45-3 >= 42 and 3-5 <= -2, "designation atom")
    dom("slots", [(1, -16), (44, -8)], 1, 0)
    dom("joint weight", [(1, -160), (4, -336), (12, -232)], 2, -8 * joint)
    check(3 * 4 <= growth and growth - joint <= -8, "joint survival")
    check(16 * 2 == 32 and 32 < 1 << 128, "inflation coefficient")
    check(5 * (1 << 32) <= 1 << 128, "rounds margin")
    dom("slot drift", [(4, 17-eta)], 1, -8)
    dom("normalization error", [(72, -32)], 1, -eta)
    dom("round growth", [(8, 17 - 32)], Q(1, 2), 0)
    dom("theta", [(32, -64)], 1, -16)
    check(4*(1+4)==20 and 20*10==200 and 4*3+2*comb(3, 2)==18, "resampling constants")
    check(2*18==36 and 200*6*2==2400 and 16*2400==38400 and
          38400*32==1228800, "nibble arithmetic")
    check(64-2*eta >= 8, "nibble tail power")
    for coeff, e in ((8, 8*(degree-3)), (8, 328), (4, 16), (12, 24),
                     (1, 320), (12, 120), (1228800, 8), (800, 8*(degree-12))):
        dom("two tails", [(2 * coeff, 4)], 1, e)
    check(800 == 4 * 200 and 5*2 == 10, "count and radius")
    dom("round LLL", [(2**10, 160*degree)], 1, 800*degree)
    dom("greedy repair", [(24, -32)], Q(1, 2), -24)
    check(2+2 == 4 and 3 * 4 == 12, "local remainder")


def blocks(E, cutoff):
    simple(E, 3)
    check(cutoff > 0, "nonpositive cutoff")
    out = [None] * len(E)
    for pair in sorted(set(p for e in E for p in combinations(sorted(e), 2))):
        rows = [i for i, e in enumerate(E) if out[i] is None and set(pair).issubset(e)]
        if len(rows) >= cutoff:
            for i in rows:
                out[i] = (pair, tuple(sorted(set(E[i]) - set(pair))))
    for i, e in enumerate(E):
        if out[i] is None:
            out[i] = tuple((v,) for v in e)
    validate_blocks(E, out, cutoff)
    return out


def validate_blocks(E, partitioning, threshold):
    check(threshold > 0, "nonpositive cutoff")
    check(len(E) == len(partitioning), "block row count")
    count, both = Counter(), Counter()
    for e, parts in zip(E, partitioning):
        check(all(len(p) in (1, 2) for p in parts), "large block")
        check(sorted(v for p in parts for v in p) == sorted(e), "invalid block partition")
        count.update(parts)
        both.update(combinations(sorted(parts), 2))
    check(all(m >= threshold for p, m in count.items() if len(p) == 2), "small selected pair")
    for (x, y), m in both.items():
        if len(x)+len(y) == 2:
            check(m < threshold, "heavy singleton pair")
        else:
            check(m <= 1, "repeated pair-singleton")


def feasible(E, color, lists):
    check(len(E) == len(color) == len(lists), "list assignment size")
    memo = set()
    for e, c, options in zip(E, color, lists):
        check(c in options, "outside list")
        flag = {(v, c) for v in e}
        check(not (flag & memo), "bad list coloring")
        memo.update(flag)


def vertex_tests():
    # Opposite books and a path of competing pairs.
    E = [(0, 1, i) for i in (2, 3, 4)] + [(0, 2, i) for i in (5, 6, 7)]
    B = blocks(E, 3)
    check(sum(len(p) == 2 for p in B) == 6, "heavy example")
    exact = 0
    for t in range(1, 9):
        F = [(0, 1, j+3) for j in range(t)] + [(0, 2, j+3+t) for j in range(t)]
        F += [(1, 2, j+3+2*t) for j in range(t)]
        simple(F, 3)
        profile(F, 3, (2*t, t, 1))
        exact += lp(F, [(1, [i]) for i in range(3*t)], [1]*(3*t), 3*t)
        V = [(j, 2*t+j, i+3*t) for j, i in product(range(t), repeat=2)]
        simple(V, 3)
        profile(V, 3, (t, t, 1))
        color = [(i+j) % t for j, i in product(range(t), repeat=2)]
        feasible(V, color, [range(t)]*len(V))
        cover(V, [3 << (2*c) for c in color], color, t, t)
        for e in (F, V):
            for s in (1, 2, t, t+1):
                blocks(e, s)
    # All three pairs can be heavy with a threshold of 1.
    K = list(combinations(range(5), 3))
    simple(K, 3)
    profile(K, 3, (6, 3, 1))
    exact += lp(K, [(1, (i,)) for i in range(10)], [1]*10, 10)
    T = list(combinations(range(6), 3))
    rows = [(i, T.index(tuple(sorted(set(range(6)) - set(e)))))
            for i, e in enumerate(T) if 0 in e]
    exact += lp(T, [(1, pair) for pair in rows], [int(0 in e) for e in T], 10)
    for s in (2, 3, 4, 5):
        blocks(K, s)
        blocks(T, s)
    # A simple triple book on each Petersen pair, with many spokes.
    for d in (3, 4, 5, 8, 14):
        G = petersen(d)
        H = [e + (10+i,) for i, e in enumerate(G)]
        simple(H, 3)
        profile(H, 3, (d, d-2, 1))
        cover(H, pales(d), local_colors(d, 1, [1]*10, 0, 0, d), d, d+1)
    # Fractional and integer optima of C5 joined with two and three vertices.
    cycle = [(i, (i+1) % 5) for i in range(5)]
    for t in (2, 3):
        H = [e + (5+j,) for e in cycle for j in range(t)]
        simple(H, 3)
        profile(H, 3, (max(2*t, 5), max(t, 2), 1))
        pairs = [s for s in combinations(range(5), 2)
                 if set(cycle[s[0]]).isdisjoint(cycle[s[1]])]
        law = [(Q(1, 2*(t-1)), (i*t+a, j*t+b)) for i, j in pairs
               for a, b in permutations(range(t), 2)]
        exact += lp(H, law, [Q(1, 2)]*len(H), Q(5*t, 2))
        check(color_count(H, (5*t+1)//2, True) == 1, "cycle suspension")
    # Blow up two intersecting triples; a matching can now use both.
    for t in (2, 3, 4):
        G = [(0, 1, 2), (0, 3, 4)]
        H = [tuple(t*x+y for x, y in zip(e, j)) for e in G
             for j in product(range(t), repeat=3)]
        simple(H, 3)
        profile(H, 3, (2*t*t, t, 1))
        is_matching(H, [0, t**3 + t**2])
    # The old degree estimate D/T for the heavy graph is false even at threshold 1.
    H = [(0, 1+2*i, 2+2*i) for i in range(6)]
    check(len({x for e in H for x in e if x}) == 2 * len(H), "star endpoints")
    return exact


def mix_outcomes(n, cycle, L):
    check(n >= 1 and L >= 2 and (not cycle or (n >= 4 and n % 2 == 0)), "mix component")
    links = [(i, i+1) for i in range(n-1)] + ([(n-1, 0)] if cycle else [])
    b = n // L
    intervals = [range(j*L, n if j+1 == b else (j+1)*L) for j in range(b)]
    mass = 1
    for interval in intervals:
        check(L <= len(interval) <= 2*L-1, "interval length")
        mass *= len(interval)
    for cuts in product(*intervals):
        unvisited = set(range(n)) - set(cuts)
        parts = []
        while unvisited:
            comp = {min(unvisited)}
            for _ in range(n):
                comp |= {x for a, b1 in links if a in comp or b1 in comp
                         for x in (a, b1) if x in unvisited}
            unvisited -= comp
            parts.append(comp)
        for coin in product(range(2), repeat=len(parts)):
            out = set(x for i, comp in enumerate(parts) for x in comp if x % 2 == coin[i])
            check(not any(a in out and b1 in out for a, b1 in links), "mix conflict")
            check(all(len(comp) < 4*L for comp in parts), "segment reach")
            yield Q(1, mass * 2**len(parts)), out


def support_check(sets, frozen):
    active = [s for i, s in enumerate(sets) if i not in frozen]
    check(all(x.isdisjoint(y) for x, y in combinations(active, 2)), "unfrozen dependence")


def mix_tests():
    cases = 0
    for n, cyc, L in product(range(1, 11), (0, 1), (2, 3, 5)):
        if cyc and (n < 4 or n % 2):
            continue
        outcomes = list(mix_outcomes(n, cyc, L))
        cases += len(outcomes)
        check(sum(a for a, s in outcomes) == 1, "mix mass")
        for i in range(n):
            y = sum(a for a, s in outcomes if i in s)
            check(Q(L-1, 2*L) <= y <= Q(1, 2), "mix frequency")
    # Alternative matchings on uz, zv leave the two end vacancies anticorrelated.
    point = [(0, 2), (2, 1)]
    free = [(int(0 not in e), int(1 not in e)) for e in point]
    check(sum(a*b for a, b in free) == 0 and sum(a for a, b in free) ==
          sum(b for a, b in free) == 1, "path covariance")
    for labels in product(range(3), repeat=3):
        uses = [{i} for i in labels]
        frozen = {i for i in range(3) if labels.count(labels[i]) > 1}
        support_check(uses, frozen)
        for omitted in (set(), {0}, {1}, {2}):
            for deleted in (2, 5):
                p = [Q(1, 2), Q(1, 3), Q(1, 4)]
                old = [Q(1, 2) if i not in omitted else Q(1) for i in range(3)]
                base = Q(1)
                for i in range(3):
                    base *= old[i] * Q(1, p[i])
                val = Q(0)
                for flags in product(range(2), repeat=3):
                    term = Q(1)
                    for i in range(3):
                        y = old[i] if i in frozen | omitted else flags[labels[i]]
                        term *= y * Q(1, p[i])
                    check(term <= 8*base, "one-step product")
                    wt = Q(1)
                    for f in flags:
                        wt *= Q(deleted - 1 if f else deleted + 1, 2*deleted)
                    val += wt * term
                check((1-Q(3, deleted))*base <= val <= base, "omitted product")
    return cases


def reserve_tests():
    cnt = 0
    for b in (3, 5, 8):
        h = Q(1, b)
        for frozen in range(8):
            n = pc(frozen)
            changed, upper = Q(0), Q(0)
            for mask in range(8):
                prob = h ** pc(mask) * (1-h) ** (3-pc(mask))
                changed += prob * b ** n * (frozen == mask)
                upper += prob * b ** n * ((mask & frozen) == frozen)
                cnt += 1
            check(changed == (1-h)**(3-n) and upper == 1, "designation expectation")
    return cnt


def boundary_tests():
    # Exhaust all labeled simple systems on five vertices and all integer
    # thresholds in the nonvacuous range, including the first no-pair cutoff.
    universe = list(combinations(range(5), 3))
    tested = 0
    for mask in range(1, 1 << len(universe)):
        H = [universe[i] for i in bits(mask)]
        deg = Counter(v for e in H for v in e)
        pair = Counter(p for e in H for p in combinations(e, 2))
        D = max(deg.values())
        for v in deg:
            check(sum(m for p, m in pair.items() if v in p) == 2 * deg[v], "pair sum")
        for T in range(1, max(pair.values()) + 2):
            heavy = set(p for p in pair if pair[p] >= T)
            g = Counter(v for p in heavy for v in p)
            b = 2*D // T
            check(max(g.values(), default=0) <= b, "heavy degree")
            multi = [e for e in H if sum(p in heavy for p in combinations(e, 2)) >= 2]
            delta = Counter(v for e in multi for v in e)
            check(max(delta.values(), default=0) <= comb(b, 2) + b * max(b-1, 0),
                  "two-heavy incidence")
            blocks(H, T)
            tested += 1
    for t in (3, 5, 7, 9):
        H = [(a, t+b, 2*t+(a+b) % t) for a, b in product(range(t), repeat=2)]
        color = [(a-b) % t for a, b in product(range(t), repeat=2)]
        simple(H, 3)
        profile(H, 3, (t, 1, 1), True)
        cover(H, [3 << (2*c) for c in color], color, t, t, True)
    # Alternating paths and the size inequalities in the fixed-core lemma.
    for b in range(2, 30):
        p = comb(b, 2)
        R = p + b // 2
        for m in (R, R+1, 2*R):
            check(m - p >= b // 2 and comb(b-1, 2) <= p, "core matching cut")
    for x in range(2, 50):
        for y in range(x-1):
            check((x-1)**2+(y+1)**2 < x*x+y*y, "equalization descent")
    return tested


def extra_geometry():
    fano = [tuple((i+j) % 7 for j in (0, 1, 3)) for i in range(7)]
    simple(fano, 3)
    profile(fano, 3, (3, 1, 1), True)
    check(lp(fano, [(1, (i,)) for i in range(7)], [1]*7, 7) == 8, "Fano dual")
    check(sorted((i-j) % 7 for i, j in permutations((0, 1, 3), 2)) ==
          list(range(1, 7)), "difference set")
    base = [(0, 1, 3), (1, 2, 4), (0, 2, 5)]
    blown = [tuple(2*x+y for x, y in zip(e, j))
             for e in base for j in product(range(2), repeat=3)]
    simple(blown, 3)
    profile(blown, 3, (8, 2, 1))
    is_matching(blown, (0, 12, 22))
    check(3*Q(1, 2) > 1 and 1-Q(26, 72)==Q(23, 36)>Q(1, 2), "blowup")
    for b in range(2, 16):
        H = [(0, i, j) for i, j in combinations(range(1, b+1), 2)]
        profile(H, 3, (comb(b, 2), b-1, 1))
        check(b*(b-1) == 2*len(H), "saturated heavy bound")
    for m in range(1, 80):
        for r in range(3):
            n = 3*m + r
            d = comb(n-1, 2)
            check(Q(comb(n, 3), m) == d + Q(r*d, 3*m), "complete density")
    for n in range(3, 8):
        E = list(combinations(range(n), 3))
        demand = Counter()
        for z in permutations(range(n)):
            row = [tuple(sorted(z[i:i+3])) for i in range(0, n-2, 3)]
            check(len(set(v for e in row for v in e)) == n - n%3, "complete matching")
            demand.update(row)
        check(len(set(demand.values())) == 1 and set(demand) == set(E), "complete cover")
    # A projected pair cover with vertices sometimes occupied as singletons.
    H = [(0, 1, 5), (0, 1, 6), (1, 2, 7), (1, 2, 8),
         (0, 3, 4), (2, 3, 9), (3, 5, 8)]
    parts = blocks(H, 2)
    names = Counter(x for row in parts for x in row)
    P0, h = 5, Q(1, 500)
    states = [((0, 1),), ((0, 1),), ((1, 2),), ((1, 2),), ()]
    for name, n in names.items():
        p = Q(n, P0) + (h if len(name)==1 else 0)
        if len(name) == 2:
            check(Q(sum(name in s for s in states), P0) == p, "projected marginal")
        else:
            vacant = Q(sum(all(name[0] not in e for e in s) for s in states), P0)
            check(vacant >= p + 24*h, "flag vacancy")
            coin = p * Q(vacant.denominator, vacant.numerator)
            check(0 <= coin <= 1 and coin * vacant == p, "conditional flag")
    for L in (2, 3, 5, 20, 1000):
        check(2 * (2 * (6*L+6)+1) <= 100*(L+1), "mix support radius")


def valid_loads(E, weights, jobs, exact=False):
    check(len(E) == len(weights) and min(weights) > 0, "invalid option weight")
    V = set(x for e in E for x in e)
    loads = {v: sum(w for e, w in zip(E, weights) if v in e) for v in V}
    check(all(loads.get(x, 0) == 1 for x in jobs), "job-normalization")
    check(max(loads.values()) <= 1, "overloaded slot")
    if exact:
        check(min(loads.values()) == 1, "unsupplemented slot")
    return loads


def option_geometry(E, jobs):
    seen = set()
    for e in E:
        check(len(set(e)) == len(e) and 2 <= len(e) <= 4, "malformed option")
        check(len(set(e) & jobs) == 1, "job count in option")
        j = next(iter(set(e) & jobs))
        names = {v[0] for v in e if v not in jobs}
        check(len(names) == 1, "mixed colors")
        pair = (j, next(iter(names)))
        check(pair not in seen, "duplicate choice")
        seen.add(pair)


def check_survival(j, theta, lam, prob):
    check(0 <= j <= 3 and 0 < theta < 1 and 0 <= lam <= theta, "survival range")
    check(1-j*theta <= prob <= 1-j*theta+4*j*theta**2+comb(j, 2)*(theta*lam+theta**2),
          "joint survival")
    check(abs(prob-(1-theta)**j) <= 18*theta**2, "survival comparison")


def nibble():
    A, B, C, D, E = (0, 0), (0, 1), (1, 0), (1, 1), (1, 2)
    jobs = {0, 1}
    G = [(0, A, B), (0, C), (1, A), (1, D, E)]
    w = [Q(1, 2)]*4
    option_geometry(G, jobs)
    d = valid_loads(G, w, jobs)
    real = len(G)
    for v, z in d.items():
        if z < 1:
            G.append((v,))
            w.append(1-z)
    valid_loads(G, w, jobs, True)
    V = list(d)
    lam = max(sum(w[i] for i, e in enumerate(G) if x in e and y in e)
              for x, y in combinations(V, 2))
    check(lam == Q(1, 2), "joint loads")
    masks = range(1 << len(G))
    keep, survivors = [], []
    for mask in masks:
        retained = frozenset(j for j in bits(mask)
                             if all(j == i or set(G[j]).isdisjoint(G[i]) for i in bits(mask)))
        is_matching(G, retained)
        keep.append(retained)
        survivors.append(set(V) - {v for i in retained for v in G[i]})
    cnt = 0
    for theta in (Q(1, 8), Q(1, 16), Q(1, 2)):
        u = 1-theta
        law = []
        means = dict.fromkeys(V, Q(0))
        for mask in masks:
            p = Q(1)
            for i, a in enumerate(w):
                p *= theta*a if mask & (1 << i) else 1-theta*a
            law.append(p)
            R = Counter()
            for i, a in enumerate(w):
                other = mask ^ (1 << i)
                changed = keep[mask] ^ keep[other]
                touched = set(v for j in changed for v in G[j])
                check(len(touched) <= 20, "retention support")
                change = 1-theta*a if mask & (1 << i) else theta*a
                for v in touched:
                    R[v] += change
            check(max(R.values(), default=0) <= 10, "resampling sum")
            live = survivors[mask]
            Y = {v: sum((w[i] * Q(u.denominator, u.numerator)**(len(G[i])-1)
                         for i in range(real) if v in G[i] and set(G[i]) - {v} <= live), Q(0))
                 for v in V}
            for v in V:
                means[v] += p * Y[v]
            for j in jobs & live:
                available = [i for i in range(real) if j in G[i] and set(G[i]) <= live]
                if Y[j]:
                    check(sum(w[i]*Q(u.denominator, u.numerator)**(len(G[i])-1) *
                              Q(Y[j].denominator, Y[j].numerator) for i in available) == 1,
                          "job update")
            cnt += 1
        check(sum(law) == 1, "mark law")
        for i in range(len(G)):
            x = sum(law[j] for j in masks if i in keep[j])
            check((1-4*theta)*theta*w[i] <= x <= theta*w[i], "hit probability")
        for x, y in combinations(V, 2):
            check(sum(law[j] for j in masks if not (survivors[j] & {x, y}))
                  <= theta*lam + theta**2, "double hit")
        if lam <= theta:
            for j in range(4):
                for U in combinations(V, j):
                    check_survival(j, theta, lam, sum(law[m] for m in masks
                                                      if set(U) <= survivors[m]))
            for v in V:
                check(abs(means[v]-d[v]) <= 36*theta**2, "provisional mean")
    return cnt


def nibble_small_theta(colors=8):
    # Exact small-theta survival and provisional-mean test on two intersecting
    # 3-uniform jobs with 4-point real options (1 shared + 2 private slots/color)
    # and supplementary singletons, giving lambda = theta = 1/colors.
    theta = Q(1, colors)
    lam = Q(1, colors)
    u = 1 - theta
    p0 = theta * Q(1, colors)
    p1 = theta * Q(1, colors)
    ps = theta * Q(colors - 2, colors)
    pp = theta * Q(colors - 1, colors)

    def color_dist(slot_mask):
        dist = defaultdict(Q)
        for mask in range(1 << 7):
            m0 = (mask >> 0) & 1
            m1 = (mask >> 1) & 1
            ms = (mask >> 2) & 1
            ma0 = (mask >> 3) & 1
            mb0 = (mask >> 4) & 1
            ma1 = (mask >> 5) & 1
            mb1 = (mask >> 6) & 1
            prob = ((p0 if m0 else 1 - p0) *
                    (p1 if m1 else 1 - p1) *
                    (ps if ms else 1 - ps) *
                    (pp if ma0 else 1 - pp) *
                    (pp if mb0 else 1 - pp) *
                    (pp if ma1 else 1 - pp) *
                    (pp if mb1 else 1 - pp))
            iso0 = 1 if (m0 and not (m1 or ms or ma0 or mb0)) else 0
            iso1 = 1 if (m1 and not (m0 or ms or ma1 or mb1)) else 0
            sup_hits = ((1 if (ms and not m0 and not m1) else 0) |
                        ((1 if (ma0 and not m0) else 0) << 1) |
                        ((1 if (mb0 and not m0) else 0) << 2) |
                        ((1 if (ma1 and not m1) else 0) << 3) |
                        ((1 if (mb1 and not m1) else 0) << 4))
            surv_flags = 0
            for k0_eq1 in (0, 1):
                for k1_eq1 in (0, 1):
                    r0 = iso0 & k0_eq1
                    r1 = iso1 & k1_eq1
                    hits = sup_hits | (0b00111 if r0 else 0) | (0b11001 if r1 else 0)
                    if (hits & slot_mask) == 0:
                        surv_flags |= 1 << (k0_eq1 + 2 * k1_eq1)
            dist[(m0, m1, iso0, iso1, surv_flags)] += prob
        return dist

    def convolve(d1, d2):
        out = defaultdict(Q)
        for (c0, c1, h0, h1, s1), v1 in d1.items():
            for (m0, m1, i0, i1, s2), v2 in d2.items():
                nc0 = min(2, c0 + m0)
                nc1 = min(2, c1 + m1)
                out[(nc0, nc1, h0 | i0, h1 | i1, s1 & s2)] += v1 * v2
        return out

    base_untouched = color_dist(0)
    untouched_pow = [{(0, 0, 0, 0, 0b1111): Q(1)}]
    for _ in range(colors):
        untouched_pow.append(convolve(untouched_pow[-1], base_untouched))
    slot_dists = {sm: color_dist(sm) for sm in range(1, 32)}

    @lru_cache(maxsize=None)
    def survival_prob(need_j0, need_j1, touched_masks):
        rem = colors - len(touched_masks)
        cur = untouched_pow[rem]
        for sm in touched_masks:
            cur = convolve(cur, slot_dists[sm])
        total = Q(0)
        for (c0, c1, h0, h1, sflags), prob in cur.items():
            k0_eq1 = 1 if c0 == 1 else 0
            k1_eq1 = 1 if c1 == 1 else 0
            if not (sflags & (1 << (k0_eq1 + 2 * k1_eq1))):
                continue
            if need_j0 and (h0 and k0_eq1):
                continue
            if need_j1 and (h1 and k1_eq1):
                continue
            total += prob
        return total

    pts = [("J", 0), ("J", 1)] + [("S", c, s) for c in range(colors) for s in range(5)]
    subset_count = 0
    for j in range(4):
        for U in combinations(pts, j):
            need_j0 = ("J", 0) in U
            need_j1 = ("J", 1) in U
            cmasks = defaultdict(int)
            for item in U:
                if item[0] == "S":
                    cmasks[item[1]] |= 1 << item[2]
            key_masks = tuple(sorted(cmasks.values()))
            prob = survival_prob(need_j0, need_j1, key_masks)
            check_survival(j, theta, lam, prob)
            subset_count += 1
    check(subset_count == sum(comb(2 + 5 * colors, j) for j in range(4)),
          "small-theta subset count")

    u_inv3 = Q(u.denominator, u.numerator) ** 3
    mean_j0 = u_inv3 * survival_prob(False, False, (0b00111,))
    mean_s = Q(2, colors) * u_inv3 * survival_prob(True, False, (0b00110,))
    mean_p = Q(1, colors) * u_inv3 * survival_prob(True, False, (0b00101,))
    check(abs(mean_j0 - Q(1)) <= 36 * theta ** 2, "small-theta job mean")
    check(abs(mean_s - Q(2, colors)) <= 36 * theta ** 2, "small-theta shared slot mean")
    check(abs(mean_p - Q(1, colors)) <= 36 * theta ** 2, "small-theta private slot mean")
    return subset_count


def controls():
    H = [(0, 1, 2), (2, 3, 4)]
    V = [(0, 1, 2), (3, 4, 5)]
    F = [(1, (0,)), (1, (1,))]
    reject("degenerate edge", "point repeated in edge", simple, [(1, 2, 2)], 3)
    reject("unordered duplicate", "parallel supports", simple, [(2, 1, 0), (0, 1, 2)], 3)
    reject("missing private point", "wrong uniformity", simple, H, 4)
    reject("fourth site shared between labels", "nonprivate site", lift_test, V,
           [(0, 1, 2, 7), (3, 4, 5, 7)], 4)
    reject("site changes core", "changed old incidence", lift_test, H,
           [(0, 1, 3, 6), (2, 3, 4, 7)], 4)
    reject("loss of labeled copy", "lift label count", lift_test, H, [(0, 1, 2, 6)], 4)
    reject("private lift without spare rank", "lift dimensions", lift, H, 3)
    reject("underestimated degree", "codegree order 1", profile, H, 3, (1, 1, 1))
    reject("pair through disjoint edges", "codegree order 2", profile, V, 3, (1, 2, 1))
    reject("multiplicity ignored", "codegree order 3", profile, H[:1]*2, 3, (2, 2, 1))
    reject("false full-rank repetition", "codegree order 4", profile, lift(H, 4), 4,
           (2, 1, 1, 2))
    reject("regularity without filling", "nonregular", profile, H, 3, (2, 1, 1), True)
    reject("intersecting jobs", "matching collision", is_matching, H, [0, 1])
    reject("absent job", "job out of range", is_matching, V, [2])
    reject("negative LP mass", "nonpositive matching mass", lp, H, [(-1, [0])], [1, 1], 2)
    reject("uncovered demand", "wrong coverage", lp, H, F[1:], [1, 1], 2)
    reject("objective below star", "wrong objective", lp, H, F, [1, 1], 1)
    reject("dual price sign", "negative price", lp, H, F, [-1, 3], 2)
    reject("dual underpayment", "dual mass", lp, H, F, [0, 1], 2)
    reject("dual ignores size-two matching", "dual violation", lp, V, F, [1, 1], 2)
    reject("omitted half-column", "label coverage", cover, H, [1, 12], [0, 1], 2, 2)
    reject("false fractional layer", "column outside palette", cover, H,
           [3, 20], [0, 1], 2, 2)
    reject("fractional row collision", "column collision", cover, H,
           [3, 6], [0, 1], 2, 2)
    reject("integral row collision", "color collision", cover, H,
           [3, 12], [0, 0], 2, 2)
    reject("extra ordinary color", "color outside palette", cover, H,
           [3, 12], [0, 2], 2, 2)
    reject("missing tight witness", "no star dual", cover, V, [3, 12], [0, 1], 2, 2)
    reject("list overrun", "outside list", feasible, H, [0, 1], [{0}, {0}])
    reject("shared terminal collision", "bad list coloring", feasible, H,
           [0, 0], [{0}, {0}])
    reject("rank consumes field", "field size", validate_field, 5, 3, 5)
    reject("composite modulus", "field primality", validate_field, 4, 5, 9)
    fam = [lateral(4, 5, 0, j) for j in range(5)]
    reject("missing intercept", "slope count", slope_test, 4, 5, 1, fam[:-1])
    reject("skew fiber coverage", "slope degrees", slope_test, 4, 5, 1, fam[:-1]+fam[:1])
    reject("repeated slopes", "slope intersection", slope_test, 4, 5, 2, fam*2)
    reject("absent degree regime", "degree parameter", Core, 2)
    reject("too small mode", "mode degree", petersen, 2)
    reject("invalid role symbol", "role range", valid_role, list(range(10)))
    reject("equal adjacent shifts", "role clash", valid_role, [0]*10)
    reject("second common coordinate", "mode intersection", mode_intersection, 7, 5, 0)
    reject("truth cells overlap", "truth overlap", partition, [3, 2], 3)
    reject("truth cells gap", "truth gap", partition, [1, 2], 7)
    P = petersen(3)
    rows = [r for r in combinations(range(15), 5) if len({v for j in r for v in P[j]}) == 10]
    reject("missing outer edge", "Petersen degree", perfect_check, P[1:], 3, rows)
    reject("missing spoke factor", "base perfect count", perfect_check, P, 3, rows[:-1])
    reject("duplicated matching", "base perfect coverage", perfect_check, P, 3, rows[:-1]+rows[:1])
    reject("four comparisons only", "five maps", matrix_test, 7, range(4))
    reject("trapped port", "expansion pivot", matrix_test, 7, [0]*5)
    reject("nonbijective affine maps", "not a permutation", affine_test, 17, 17, 2)
    reject("short walks miss cuts", "walk expansion", affine_test, 111, 17, 1)
    reject("unnested adjacent color sets", "link distance", link_distance, 3, 6, 2)
    reject("selector too early", "prefix still colorable", prefix, 1, [1, 1, 0])
    reject("selector too late", "not first zero", prefix, 2, [1, 0, 0])
    reject("nonpositive selection threshold", "nonpositive cutoff", blocks, V, 0)
    reject("triple in state", "large block", validate_blocks, H[:1], [(H[0],)], 1)
    reject("site used twice", "invalid block partition", validate_blocks, H[:1],
           [((0, 1), (1,))], 1)
    reject("early promoted pair", "small selected pair", validate_blocks, H[:1],
           [((0, 1), (2,))], 2)
    reject("heavy pair ignored", "heavy singleton pair", validate_blocks, H[:1],
           [((0,), (1,), (2,))], 1)
    reject("parallel jobs in simple model", "repeated pair-singleton", validate_blocks,
           H[:1]*2, [((0, 1), (2,))]*2, 2)
    reject("odd mixing cycle", "mix component", list, mix_outcomes(5, True, 2))
    reject("dependent product retained", "unfrozen dependence", support_check, [{0}, {0}], set())
    reject("two jobs per option", "job count in option", option_geometry, [(0, 1)], {0, 1})
    reject("inconsistent option colors", "mixed colors", option_geometry,
           [(0, (1, 0), (2, 0))], {0})
    reject("same job and color twice", "duplicate choice", option_geometry,
           [(0, (1, 0)), (0, (1, 1))], {0})
    reject("deficient job", "job-normalization", valid_loads, [(0, 2)], [Q(1, 2)], {0})
    reject("overloaded pair slot", "overloaded slot", valid_loads, [(0, 2), (1, 2)],
           [1, 1], {0, 1})
    reject("insufficient supplement", "unsupplemented slot", valid_loads,
           [(0, 2), (0, 3)], [Q(1, 2)]*2, {0}, True)
    reject("oversized joint weight", "survival range", check_survival, 2, Q(1, 4), Q(1, 3), 1)
    reject("failure of survival lower bound", "joint survival", check_survival, 2,
           Q(1, 16), Q(1, 32), Q(3, 4))

    for name, why, params in (
        ("shortened arc", "path cost", dict(distance=5)),
        ("minority undercharge", "majority coefficient", dict(port=14)),
        ("omitted variable", "root count", dict(roots=3)),
        ("path with missing equation", "equation links", dict(checks=5)),
        ("dirty words undercounted", "dirty budget", dict(dirt=65)),
        ("permissive parity cutoff", "parity threshold", dict(cut=23)),
        ("bad colors omitted", "bad-color cost", dict(charge=44)),
        ("misdirected leaf cost", "directed leaf cost", dict(leaf=1)),
        ("missing off-mode charge", "off-mode cost", dict(off=2989)),
        ("deleted palette remainder", "defect conversion", dict(factor=5980)),
        ("inflated multiple-of-three gap", "divisible slope", dict(mult=17942)),
        ("omitted arithmetic residue", "remainder slope", dict(all_d=17944)),
        ("inflated original gap", "old slope", dict(original=247737602))):
        reject(name, why, negative_budget, **params)
    for name, why, params in (
        ("small-degree shortcut", "greedy range", dict(error=1025)),
        ("insufficient vacancy slack", "vacancy slack", dict(pal0=99)),
        ("omitted color slack", "job slack", dict(pal2=599)),
        ("insufficient repair difference", "repair palette", dict(pal3=799)),
        ("inverse pair weight too large", "pair atom", dict(threshold=27)),
        ("two singleton mass too large", "singleton pair atom", dict(threshold=25)),
        ("short initial array", "initial tail", dict(array=33)),
        ("early switch variance", "waiting tail", dict(switch=7)),
        ("locality understated", "mix trial count", dict(mix=16)),
        ("unpaid partner count", "freeze partners", dict(charge=12)),
        ("overstated slot sparsity", "joint weight exponent", dict(joint=21)),
        ("underestimated inflation", "joint survival", dict(growth=11)),
        ("excessively tight update", "normalization error margin", dict(eta=32))):
        reject(name, why, power_checks, **params)
    check(lift([], 4) == [], "empty lift")
    check(lp([], [], [], 0) == 1, "empty lp")
    reject("truncated block certificate", "block row count",
           validate_blocks, [(0, 1, 2)], [], 1)
    reject("surplus block certificate", "block row count",
           validate_blocks, [(0, 1, 2)], [((0,), (1,), (2,)), ((0,), (1,), (2,))], 1)
    check(len(rejections) == 94, "negative control count")


def main():
    expansion_constants()
    negative_budget()
    power_checks()
    print("Gaps 1/17945 and 1/17943; triple saving 1/72; exact inequalities OK")
    bt = truth_tables()
    check(bt == 276, "boolean function count")
    print("Boolean functions checked=%d" % bt)
    instances()
    extra_geometry()
    bc = boundary_tests()
    check(bc == 3680, "five-vertex cutoff count")
    print("Five-vertex hypergraph and cutoff cases=%d" % bc)
    vt = vertex_tests()
    check(vt == 225, "dual matching row count")
    print("Exhaustive dual matching rows=%d" % vt)
    mt, rt, nt, st = mix_tests(), reserve_tests(), nibble(), nibble_small_theta()
    check((mt, rt, nt, st) == (3492, 192, 768, 12384), "rounding check counts")
    print("Mix outcomes=%d designation tests=%d mark outcomes=%d small-theta subsets=%d" %
          (mt, rt, nt, st))
    controls()
    print("Distinct named semantic negative controls=%d" % len(rejections))
    print("PASS")


if __name__ == "__main__":
    main()

