#!/usr/bin/env python3
"""A second exact verifier for the capped 21-block certificate.

This file is deliberately independent of ``check_capped_lifts.cpp`` and of
the generator.  It reads only the plain matrix and graph6 certificate.  The
blue (independent-set) proof uses a quotient search and a finite 21-label
dynamic program.  The red proof checks the cyclic automorphism and searches
all old-block orbits with a separate integer-bitset Tomita search.
"""
from __future__ import annotations

import argparse
from pathlib import Path


def read_matrix(path: Path) -> list[int]:
    rows = [x.strip() for x in path.read_text().splitlines() if x.strip()]
    n = len(rows)
    if not n or any(len(x) != n or set(x) - {"0", "1"} for x in rows):
        raise ValueError("matrix is not square binary")
    out: list[int] = []
    for i, row in enumerate(rows):
        if row[i] != "0":
            raise ValueError("nonzero diagonal")
        for j in range(i):
            if row[j] != rows[j][i]:
                raise ValueError("matrix is not symmetric")
        out.append(sum((c == "1") << j for j, c in enumerate(row)))
    return out


def check_graph6(path: Path, adj: list[int]) -> None:
    raw = path.read_bytes().strip()
    n = len(adj)
    if n < 63:
        head = bytes([n + 63])
        payload = raw[1:]
    elif n <= 258047:
        head = b"~" + bytes([63 + (n >> 12), 63 + ((n >> 6) & 63), 63 + (n & 63)])
        payload = raw[4:]
    else:
        raise ValueError("unsupported graph6 order")
    if raw[: len(head)] != head:
        raise ValueError("wrong graph6 header")
    expected_payload = (n * (n - 1) // 2 + 5) // 6
    if len(payload) != expected_payload:
        raise ValueError("wrong graph6 payload length")
    bits = []
    for c in payload:
        if not 63 <= c <= 126:
            raise ValueError("invalid graph6 payload")
        bits.extend((c - 63 >> s) & 1 for s in (5, 4, 3, 2, 1, 0))
    at = 0
    for j in range(1, n):
        for i in range(j):
            if bits[at] != ((adj[j] >> i) & 1):
                raise ValueError(f"graph6 mismatch at {i},{j}")
            at += 1
    if any(bits[at:]):
        raise ValueError("nonzero graph6 padding")


def colour_order(candidates: int, adj: list[int]) -> tuple[list[int], list[int]]:
    """Greedy independent colour classes and their cumulative bounds."""
    order: list[int] = []
    bounds: list[int] = []
    left = candidates
    colour = 0
    while left:
        colour += 1
        available = left
        while available:
            bit = available & -available
            available ^= bit
            v = bit.bit_length() - 1
            order.append(v)
            bounds.append(colour)
            left ^= bit
            available &= ~adj[v]
    return order, bounds


def has_clique(candidates: int, adj: list[int], target: int) -> tuple[bool, int]:
    nodes = 0

    def expand(p: int, size: int) -> bool:
        nonlocal nodes
        nodes += 1
        if size >= target:
            return True
        if p.bit_count() < target - size:
            return False
        order, bounds = colour_order(p, adj)
        for pos in range(len(order) - 1, -1, -1):
            if size + bounds[pos] < target:
                return False
            v = order[pos]
            bit = 1 << v
            if p & bit and expand(p & adj[v], size + 1):
                return True
            p &= ~bit
        return False

    return expand(candidates, 0), nodes


def quotient(adj: list[int], b: int) -> tuple[list[int], int]:
    n = len(adj)
    old = 21 * b
    if n < old:
        raise ValueError("too few vertices for requested blocks")
    z = n - old
    qn = b + z
    q = [0] * qn
    # Every pair in the old blocks must be the ordered 21-lift rule.
    for u in range(b):
        for x in range(21):
            i = 21 * u + x
            for y in range(x):
                j = 21 * u + y
                expected = x % 3 != y % 3 and ((x - y) % 7) != 0
                if bool((adj[i] >> j) & 1) != expected:
                    raise ValueError("old block is not the ordered lift")
    for u in range(b):
        for v in range(u + 1, b):
            join = bool((adj[21 * v] >> (21 * u)) & 1)
            if join:
                q[u] |= 1 << v
                q[v] |= 1 << u
            for x in range(21):
                i = 21 * u + x
                for y in range(21):
                    j = 21 * v + y
                    d7 = (y - x) % 7
                    expected = join or ((x % 3 != y % 3 and d7 == 0) or
                                        (x % 3 == y % 3 and d7 in (3, 5, 6)))
                    if bool((adj[j] >> i) & 1) != expected:
                        raise ValueError("old-old block is not the ordered lift")
    # Set all extra-old entries from their first old-block vertex and validate.
    for k in range(z):
        e = old + k
        for u in range(b):
            bit = bool((adj[e] >> (21 * u)) & 1)
            for x in range(21):
                if bool((adj[e] >> (21 * u + x)) & 1) != bit:
                    raise ValueError("extra adjacency is not uniform on a block")
            if bit:
                q[e - old + b] |= 1 << u
                q[u] |= 1 << (b + k)
    for i in range(z):
        for j in range(i):
            if (adj[old + i] >> (old + j)) & 1:
                q[b + i] |= 1 << (b + j)
                q[b + j] |= 1 << (b + i)
    return q, z


def chain_best(height: int) -> list[int]:
    inside: list[int] = []
    outgoing: list[int] = []
    for i in range(21):
        ins = out = 0
        for j in range(21):
            if i % 3 != j % 3 and i % 7 != j % 7:
                ins |= 1 << j
            d = (j - i) % 21
            if ((i % 3 != j % 3 and d % 7 == 0) or
                    (i % 3 == j % 3 and d % 7 in (3, 5, 6))):
                out |= 1 << j
        inside.append(ins)
        outgoing.append(out)
    options: list[tuple[int, int]] = []
    for used in range(1 << 21):
        rest, ban = used, 0
        ok = True
        while rest:
            bit = rest & -rest
            rest ^= bit
            i = bit.bit_length() - 1
            if inside[i] & used:
                ok = False
                break
            ban |= outgoing[i]
        if ok:
            options.append((used, ban))
    states: dict[int, int] = {0: 0}
    best = [0]
    for _ in range(height):
        nxt: dict[int, int] = {}
        for forbidden, score in states.items():
            for used, ban in options:
                if not used & forbidden:
                    key = forbidden | ban
                    value = score + used.bit_count()
                    if value > nxt.get(key, -1):
                        nxt[key] = value
        states = nxt
        best.append(max(states.values(), default=0))
    return best


def check_blue(adj: list[int], b: int, t: int, q: list[int], z: int) -> None:
    qn = len(q)
    allq = (1 << qn) - 1
    compq = [allq ^ (1 << i) ^ q[i] for i in range(qn)]
    h = t - 6
    found, nodes = has_clique(allq, compq, h + 1)
    if found:
        raise ValueError("quotient has a forbidden independent set")
    oldq = q[:b]
    oldall = (1 << b) - 1
    oldcomp = [oldall ^ (1 << i) ^ oldq[i] for i in range(b)]
    found_old, _ = has_clique(oldall, oldcomp, h)
    if not found_old:
        raise ValueError("base lacks the required independent set")
    # Restrict the extra-vertex quotient to its own coordinates.  The rows
    # in ``q`` also contain old-block neighbours, which must not leak into
    # this induced subgraph.
    capq = [(q[b + i] >> b) for i in range(z)]
    capall = (1 << z) - 1
    capcomp = [capall ^ (1 << i) ^ capq[i] for i in range(z)]
    cap_alpha = 0
    while True:
        ok, _ = has_clique(capall, capcomp, cap_alpha + 1)
        if not ok:
            break
        cap_alpha += 1
    dp = chain_best(h)
    upper = max(k + dp[h - k] for k in range(min(cap_alpha, h) + 1))
    if upper != t - 1:
        raise ValueError(f"blue upper bound is {upper}, expected {t-1}")
    # The upper-bound proof is complemented by an independently found
    # attaining independent set.  This is the clique search in the full
    # complement, rather than the structural witness printed by the C++ tool.
    allv = (1 << len(adj)) - 1
    comp = [allv ^ (1 << i) ^ adj[i] for i in range(len(adj))]
    attained, _ = has_clique(allv, comp, t - 1)
    if not attained:
        raise ValueError("could not attain the claimed complement clique")
    print(f"blue=PASS quotient_nodes={nodes} chain_best={dp} alpha_upper={upper} "
          f"omega(complement)={t-1}")


def check_red(adj: list[int], b: int, s: int) -> None:
    n = len(adj)
    old = 21 * b

    def shift(v: int) -> int:
        if v >= old:
            return v
        return 21 * (v // 21) + ((v + 1) % 21)

    for i in range(n):
        for j in range(i):
            if ((adj[shift(i)] >> shift(j)) & 1) != ((adj[i] >> j) & 1):
                raise ValueError("cyclic label shift is not an automorphism")

    total_nodes = 0
    for pivot in [-1] + list(range(0, old, 21)):
        if pivot < 0:
            candidates = ((1 << n) - 1) ^ ((1 << old) - 1)
            target = s
        else:
            candidates = 0
            for v in range(pivot + 1, n):
                if (adj[pivot] >> v) & 1:
                    candidates |= 1 << v
            target = s - 1
        found, nodes = has_clique(candidates, adj, target)
        total_nodes += nodes
        if found:
            raise ValueError(f"forbidden red clique found at pivot {pivot}")
    allv = (1 << n) - 1
    attained, _ = has_clique(allv, adj, s - 1)
    if not attained:
        raise ValueError("could not attain the claimed graph clique")
    print(f"red=PASS pivots={b+1} nodes={total_nodes} omega(G)={s-1}")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("matrix", type=Path)
    ap.add_argument("graph6", type=Path)
    ap.add_argument("blocks", type=int)
    ap.add_argument("blue", type=int)
    ap.add_argument("red", type=int)
    a = ap.parse_args()
    adj = read_matrix(a.matrix)
    check_graph6(a.graph6, adj)
    q, z = quotient(adj, a.blocks)
    check_blue(adj, a.blocks, a.red, q, z)
    check_red(adj, a.blocks, a.blue)
    print(f"PASS independent verifier order={len(adj)} R({a.blue},{a.red}) >= {len(adj)+1}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
