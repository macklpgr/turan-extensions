"""Finite cross-checks for the cyclic extension paper. Python 3.10+, stdlib only."""
from collections import Counter
from itertools import combinations, product
from math import comb

if not __debug__:
    raise SystemExit("Run without -O: the tests use assertions.")


def subsets(S, k):
    return map(frozenset, combinations(sorted(S), k))


def cyclic(parts):
    edges = {frozenset(t) for t in product(*parts)}
    for i, A in enumerate(parts):
        edges.update(p | {b} for p in subsets(A, 2) for b in parts[(i+1) % 3])
    return edges


def check_free(V, H):
    for Q in subsets(V, 4):
        assert not all(Q - {v} in H for v in Q)


class Core:
    def __init__(self, m):
        self.m = m
        self.V = frozenset(range(3*m))
        self.parts = tuple(frozenset(range(i*m, (i+1)*m)) for i in range(3))
        self.T = cyclic(self.parts)
        self.pairs = list(subsets(self.V, 2))
        self.bits = {p: 1 << i for i, p in enumerate(self.pairs)}
        self.full = (1 << len(self.bits)) - 1
        self.forbidden = sorted(self.inside(e) for e in self.T)
        self.M = (5*m*m-m)//2
        check_free(self.V, self.T)
        assert len(self.T) == (5*m**3-3*m*m)//2
        for t in subsets(self.V, 3):
            if t not in self.T:
                assert any(all(t - {v} | {w} in self.T for v in t) for w in self.V-t)

    def inside(self, A):
        return sum(self.bits[p] for p in subsets(A, 2))

    def cross(self, A, B):
        assert A.isdisjoint(B)
        return sum(self.bits[frozenset((u, v))] for u in A for v in B)

    def admissible(self, x):
        return not any(t & x == t for t in self.forbidden)

    def parts_at(self, i):
        return self.parts[i:] + self.parts[:i]

    def family(self, i, Y, Z):
        A, B, C = self.parts_at(i)
        W = C-Z
        return (self.cross(A, B) | self.cross(A, W) | self.cross(Y, Z)
                | (self.inside(B) ^ self.inside(Y)) | (self.inside(C) ^ self.inside(W)))

    def listed(self):
        m = self.m
        found = set()
        for i in range(3):
            A, B, C = self.parts_at(i)
            for p, q in product(range(m+1), repeat=2):
                for Y, Z in product(subsets(B, p), subsets(C, q)):
                    x = self.family(i, Y, Z)
                    assert self.admissible(x)
                    assert x.bit_count() == self.M-(p-q)*(p-q-1)//2
                    if p-q in (0, 1):
                        found.add(x)
        if m == 2:
            for a, b, c in product(*self.parts):
                side = {a, b, c}
                found.add(self.cross(side, self.V-side))
        assert len(found) == 3*(comb(2*m+1, m)-m-1) + 4*(m == 2)
        return found

    def search(self, allowed, target):
        """All admissible masks of size >= target by branching on a violation.

        At a leaf include all sufficiently large submasks. 'keep' records
        earlier edges of the chosen triangle so branches are disjoint.
        A greedy packing of edge-disjoint triangles bounds deletions below.
        """
        def visit(mask, keep, todo):
            budget = mask.bit_count()-target
            if budget < 0:
                return
            packed = 0
            choice = None
            for t in todo:
                if not t & packed:
                    packed |= t
                    budget -= 1
                    if budget < 0:
                        return
                if t & keep == t:
                    return
                if choice is None or (t & ~keep).bit_count() < choice.bit_count():
                    choice = t & ~keep
            if choice is None:
                loose = [bit for bit in self.bits.values() if bit & mask & ~keep]
                for size in range(budget+1):
                    for D in combinations(loose, size):
                        yield mask ^ sum(D)
                return
            while choice:
                bit = choice & -choice
                yield from visit(mask ^ bit, keep, [t for t in todo if not t & bit])
                choice ^= bit
                keep |= bit

        return visit(allowed, 0, [t for t in self.forbidden if t & allowed == t])

    def realize(self, links, sets, triple):
        new = list(range(3*self.m, 3*self.m+len(links)))
        H = self.T.copy()
        for v, mask in zip(new, links):
            H.update(p | {v} for p, b in self.bits.items() if mask & b)
        for (u, v), S in zip(combinations(new, 2), sets, strict=True):
            H.update(frozenset((u, v, w)) for w in S)
        if triple:
            H.add(frozenset(new))
        check_free(self.V | set(new), H)
        return len(H)-len(self.T)

    def witnesses(self):
        m = self.m
        A, B, C = self.parts
        y = self.family(1, C, A)
        for size in range(3*m+1):
            k = max(0, size-2*m)
            W = frozenset(sorted(B)[:k])
            x = self.family(0, B-W, C)
            S = frozenset(sorted(A | W | C)[:size])
            assert self.realize([x, y], [S], False) == 2*self.M+size-comb(k+1, 2)

    def triple_list(self, present):
        """Sorted links, then old codegree sets in pair order 01,02,12."""
        def key(links, omissions):
            assert len(set(links)) == 3 or (self.m == 1 and not present)
            i, j, k = sorted(range(3), key=links.__getitem__)
            return (*(links[t] for t in (i, j, k)),
                    *(self.V-omissions[t] for t in (k, j, i)))
        P, F = self.cross, self.inside
        m = self.m
        if present:
            for q in range(1, m+1):
                for D in product(*(subsets(A, q) for A in self.parts)):
                    links = [self.family(i, D[(i+1)%3], D[(i+2)%3]) for i in range(3)]
                    for h in range(1 + (q == m)):
                        omit = [None]*3
                        for i in range(3):
                            j, k = (i+1)%3, (i+2)%3
                            omit[k] = (self.parts[i]-D[i]) | D[j if h else k]
                        yield key(links, omit)
        else:
            for i in range(3):
                A, B, C = self.parts_at(i)
                for b in subsets(B, 1):
                    R = B-b
                    x = P(A, B) | P(R, C) | P(b, R) | F(C)
                    y = P(A, C) | P(A, R) | P(b, C) | F(R) | P(b, R)
                    z = P(A, C) | P(B, C) | F(A)
                    yield key((x, y, z), (C, R, R))


def max_links(G):
    m = G.m
    if m <= 2:
        all_links = [x for x in range(G.full+1) if G.admissible(x)]
        hits = {x for x in all_links if x.bit_count() >= G.M}
        assert set(G.search(G.full, G.M)) == hits
    else:
        hits = set(G.search(G.full, G.M))
        all_links = None
    assert hits == G.listed()
    if m == 2:
        A, B, C = G.parts
        # Dropping either exceptional family must change this set.
        assert G.family(0, B, {4}) in hits
        assert G.cross({0, 2, 4}, {1, 3, 5}) in hits
        # One more pair in a maximum mask always creates a violation.
        assert all(not G.admissible(x | b) for x in hits
                   for b in G.bits.values() if not (x & b))
    print(f"m={m}: {len(hits)} maximum links")
    return hits, all_links


def covers(G, mask, size):
    """Return complements of all independent sets of the given size."""
    edges = [p for p, b in G.bits.items() if b & mask]

    def rec(D):
        e = next((p for p in edges if p.isdisjoint(D)), None)
        if e is None:
            for E in subsets(G.V-D, size-len(D)):
                yield D | E
        elif len(D) < size:
            for v in e:
                yield from rec(D | {v})

    return set(rec(frozenset()))


def check_table(G, table):
    """Compare the displayed cover list to every actual size-m cover."""
    m = G.m
    if m == 1:
        assert all(len(v) == (1 if x == y else 2) for (x, y), v in table.items())
        return
    normalized = {}
    for i in range(3):
        _, B, C = G.parts_at(i)
        for q in range(1, m+1):
            for p in range(q, min(q+1, m)+1):
                for P, Q in product(subsets(B, p), subsets(C, q)):
                    x = G.family(i, P, Q)
                    assert x not in normalized
                    normalized[x] = (i, P, Q)
    for (x, y), actual in table.items():
        if x not in normalized or y not in normalized or normalized[x][0] == normalized[y][0]:
            assert not actual
            continue
        i, P, Q = normalized[x]
        j, D, E = normalized[y]
        if j != (i+1) % 3:
            i, P, Q, D, E = j, D, E, P, Q
        A, B, C = G.parts_at(i)
        predicted = set()
        if Q == D == C:
            predicted.add(B)
        if Q <= D and len(D) == len(E):
            predicted.add((A-E) | D)
        if D == C and E == A and len(P) == len(Q):
            predicted.add(P | (C-Q))
        assert actual == predicted
    print(f"m={m}: {sum(bool(v) for v in table.values())} compatible maximum-link pairs")


def orientation_cases():
    """All nested orientations on three labelled classes of size two."""
    G = Core(2)
    m = G.m
    arcs = [(x, y) for i, A in enumerate(G.parts) for x in A
            for y in G.parts[(i+1) % 3]]
    outcomes = {}
    regular = []
    diagrams = set()
    for mask in range(1 << len(arcs)):
        out = {v: set() for v in G.V}
        for i, (u, v) in enumerate(arcs):
            if mask & (1 << i):
                out[u].add(v)
            else:
                out[v].add(u)
        if any(not (out[u] & B <= out[v] & B or out[v] & B <= out[u] & B)
               for i in range(3) for A, B, _ in [G.parts_at(i)] for u, v in [tuple(A)]):
            continue
        H = {t for t in subsets(G.V, 3)
             if all(len(out[v] & t) <= 1 for v in t) and sum(len(out[v] & t) for v in t) >= 2}
        check_free(G.V, H)
        assert 2*(len(G.T)-len(H)) == sum((len(n)-m)**2 for n in out.values())
        delta = sum(abs(len(n)-m) for n in out.values())
        outcomes[mask] = delta
        if delta == 0:
            regular.append(mask)
            diagrams.add(tuple(sorted(len(out[v] & G.parts[1]) for v in G.parts[0])))
        # Clear denominators in the four-set identity.
        n = len(G.V)
        triples, pairs, quads = comb(n, 3), comb(n, 2), comb(n, 4)
        h = len(H)
        sq = sum(sum(p <= t for t in H)**2 for p in G.bits)
        mixed = sum(1 <= sum(t <= S for t in H) <= 2 for S in subsets(G.V, 4))
        assert (mixed*triples*pairs*(n-2)*(n-3) + 6*sq*quads*triples ==
                (4*(n-3)+6)*h*quads*pairs*(n-2))
    for mask, delta in outcomes.items():
        distance = min((mask ^ r).bit_count() for r in regular)
        assert delta <= 2*distance <= 7*delta
    assert len(diagrams) == 2**m and len(outcomes) == 14**3
    print(f"m=2: {len(outcomes)} nested orientations, {len(regular)} regular")


def present_cases(G, hits):
    # For a present new triple, no old point can belong to all three sets.
    # Thus attaining 3M+6m+1 requires three maximum links and total size 6m.
    # Verify separately that no two maxima support a larger set than 2m.
    m = G.m
    table = {}
    for x in sorted(hits):
        for y in sorted(hits):
            if y < x:
                continue
            assert not covers(G, x & y, m-1)
            table[x, y] = covers(G, x & y, m)
    found = set()
    check_table(G, table)
    for (x, y), A in table.items():
        if A:
            for z in hits:
                if z < y:
                    continue
                for D, E in product(A, table[x, z]):
                    F = G.V-(D | E)
                    if D.isdisjoint(E) and F in table[y, z]:
                        found.add((x, y, z, G.V-D, G.V-E, G.V-F))
    assert found == set(G.triple_list(True))
    assert len(found) == 1+sum(comb(m, q)**3 for q in range(1, m+1))
    print(f"m={m}: {len(found)} extremal triples with new edge (up to new labels)")


def local_rule(G, x, y, R):
    """Find a transversal satisfying the equality rule, without using counts."""
    def mult(a, b):
        bit = G.bits[frozenset((a, b))]
        return int(bool(x & bit))+int(bool(y & bit))

    S = G.V-R
    options = []
    for i in range(3):
        A, B, C = G.parts_at(i)
        options.append([a for a in A & S
                        if all(mult(a, b) == 1 for b in S-A)
                        and all(mult(a, c) >= 1 for c in R & C)
                        and sum(mult(a, u) == 0 for u in A & S-{a}) ==
                            sum(mult(a, r) == 2 for r in B & R)])
    return any(all(mult(r, T[i])+mult(r, T[(i+1)%3]) == 3
                   for i, A in enumerate(G.parts) for r in A & R)
               for T in product(*options))


def two_and_absent(G, all_links):
    m = G.m
    # Subset maximum transform. For each S and x the second mask y
    # ranges over all admissible subsets of full minus x[S].
    best = [-1]*(G.full+1)
    for x in all_links:
        best[x] = x.bit_count()
    for bit in G.bits.values():
        for x in range(G.full+1):
            if x & bit and best[x ^ bit] > best[x]:
                best[x] = best[x ^ bit]
    profile = []
    for size in range(3*m+1):
        masks = [G.inside(S) for S in subsets(G.V, size)]
        profile.append(size + max(x.bit_count() + best[G.full ^ (x & mask)]
                                  for mask in masks for x in all_links))
    assert profile == [2*G.M+j-comb(max(0, j-2*m)+1, 2) for j in range(3*m+1)]
    print(f"m={m}: {len(all_links)} admissible masks, pair increments {profile}")

    # Independent of the profile formula: compute maximum independence
    # sizes directly. A triple without xyz scores half the sum of its
    # three pair scores. Only pairs that can reach the target even with
    # two best possible other scores can occur in a tie or improvement.
    masks = [(G.inside(S), size) for size in reversed(range(3*m+1))
             for S in subsets(G.V, size)]
    alpha = [next(s for t, s in masks if not t & x) for x in range(G.full+1)]
    max_pair = max(v+j for j, v in enumerate(profile))
    target = 3*G.M+6*m+1
    floor = 2*target-2*max_pair
    L = sorted(all_links, key=lambda x: (-x.bit_count(), x))
    edges = {}
    nbr = {x: set() for x in L}
    types = Counter()
    for i, x in enumerate(L):
        for j in range(i, len(L)):
            y = L[j]
            size = x.bit_count()+y.bit_count()
            if size+6*m < floor:
                break
            s = alpha[x & y]
            score = size+2*s
            if score < floor:
                continue
            if s > 2*m and size+s == profile[s]:
                for D in covers(G, x & y, 3*m-s):
                    assert local_rule(G, x, y, D)
                    types[s-2*m] += 1
            nbr[x].add(y)
            nbr[y].add(x)
            edges[x, y] = edges[y, x] = score
    found = set()
    for x in L:
        for y in nbr[x]:
            if x > y:
                continue
            for z in nbr[x] & nbr[y]:
                if z < y:
                    continue
                score = edges[x, y]+edges[x, z]+edges[y, z]
                assert score <= 2*target
                if score == 2*target:
                    choices = [covers(G, u & v, 3*m-alpha[u & v])
                               for u, v in combinations((x, y, z), 2)]
                    for D, E, F in product(*choices):
                        found.add((x, y, z, G.V-D, G.V-E, G.V-F))
    assert found == set(G.triple_list(False))
    assert len(found) == 3*m
    print(f"m={m}: {len(found)} extremal triples without new edge (up to new labels)")
    print(f"m={m}: tight positive pairs above score cutoff: {dict(types)}")


def tight_cases(G):
    # Every absent-edge equality has two incident tight pairs with
    # excess 1 or 2. Enumerate these pairs using the deficit sum to
    # bound the size of the larger link, then join and check the third.
    m = G.m
    counts = Counter()
    neighbors = {}
    for k in range(1, min(2, m)+1):
        loss = comb(k+1, 2)
        large = list(G.search(G.full, G.M-loss//2))
        for R in subsets(G.V, m-k):
            S = G.V-R
            mask = G.inside(S)
            for x in large:
                target = 2*G.M-loss-x.bit_count()
                for y in G.search(G.full ^ (x & mask), target):
                    assert y.bit_count() == target and local_rule(G, x, y, R)
                    if y.bit_count() > x.bit_count():
                        continue
                    counts[k] += 1
                    neighbors.setdefault(x, []).append((y, S))
                    neighbors.setdefault(y, []).append((x, S))
    found = set()
    for x, pairs in neighbors.items():
        for (y, A), (z, B) in product(pairs, repeat=2):
            if y > z:
                continue
            rest = 3*G.M+6*m+1-sum(t.bit_count() for t in (x, y, z))-len(A)-len(B)
            if rest > 3*m:
                continue
            assert rest >= 2*m
            for R in covers(G, y & z, 3*m-rest):
                links = (x, y, z)
                sets = (G.V-R, B, A)
                i, j, k = sorted(range(3), key=links.__getitem__)
                found.add((links[i], links[j], links[k], sets[k], sets[j], sets[i]))
    assert found == set(G.triple_list(False))
    print(f"m={m}: tight pairs by excess {dict(counts)}, {len(found)} absent-edge triples")


def regression():
    # At positive excess, cross-class pairs can be absent in both links.
    # The following tight example has just one such pair, between 0 and 3.
    G = Core(3)
    A, B, C = G.parts
    x = G.family(1, {6}, {0})
    y = (G.inside(A) | G.inside(B) | G.cross(A, C)
         | G.cross({0}, {4, 5}) | G.cross({3}, C))
    assert (x, y) == (68644212259, 133984763)
    R = frozenset((0, 3))
    assert G.realize((x, y), (G.V-R,), False) == 48
    assert G.full ^ (x | y) == G.bits[R]
    assert local_rule(G, x, y, R)


def profiles():
    # A pair (s, d) below gives excess and deficit of the opposite vertex.
    rows = set()
    for a, b in product((1, 2), repeat=2):
        for c in range(4):
            for x in range(2*a):
                y, z = 2*a-1-x, 2*b-1-x
                if z >= 0 and y+z == 2*c and y+z >= comb(c+1, 2):
                    rows.add(tuple(sorted(((a, z), (b, y), (c, x)))))
    expected = {
        ((1, 1, 0), (1, 0, 0)), ((2, 2, 0), (3, 0, 0)),
        ((2, 2, 3), (0, 3, 3)), ((1, 1, 1), (1, 1, 0)),
        ((1, 1, 2), (0, 2, 1)), ((1, 2, 2), (1, 1, 2)),
        ((1, 2, 2), (1, 0, 3)), ((2, 2, 2), (2, 2, 1))}
    assert rows == {tuple(sorted(zip(s, reversed(d)))) for s, d in expected}


def main():
    for m in (1, 2, 3):
        G = Core(m)
        G.witnesses()
        hits, all_links = max_links(G)
        present_cases(G, hits)
        for present in (True, False):
            for x, y, z, A, B, C in G.triple_list(present):
                assert G.realize([x, y, z], [A, B, C], present) == 3*G.M+6*m+1
        if all_links is not None:
            two_and_absent(G, all_links)
        tight_cases(G)
    for m in (4, 5):
        Core(m).witnesses()
    orientation_cases()
    regression()
    profiles()
    print("All checks passed.")


if __name__ == '__main__':
    main()
