#!/usr/bin/env python3
"""Direct check for MathOverflow question 285963, Conjecture 2.

Python 3.8+, standard library only. No files, network or solver required.
The graph is computed from actual vertex-set intersections. The hand proof
in README.md does not depend on this enumeration.
"""
from collections import Counter
from itertools import combinations


def count(x):
    return bin(x).count("1")


def check(condition, reason):
    if not condition:
        raise AssertionError(reason)


def g(u):
    return u if count(u) == 2 else (15 ^ u)


def face(free, fixed):
    return frozenset(x for x in range(256) if x & (255 ^ free) == fixed)


def main():
    # Left coordinates are the low nibble; right coordinates are the high one.
    deleted = {u + 16 * g(u) for u in range(15)}
    check(len(deleted) == 15 and all(count(x) == 4 for x in deleted),
          "incorrect deletion set")
    check({g(u) for u in range(15)} == set(range(1, 16)),
          "incorrect right-hand projection")
    print("deleted:", sorted(deleted))

    # Cross-check against the original search output under a cube isometry.
    seed = {0, 144, 120, 36, 204, 66, 170, 246, 9, 85, 189, 51, 219, 135, 111}
    permutation = (1, 2, 3, 4, 6, 5, 0, 7)

    def normalize(x):
        return sum(((x >> i) & 1) << j for j, i in enumerate(permutation)) ^ 240

    check({normalize(x) for x in seed} == deleted,
          "coordinate conversion does not reproduce the displayed set")

    # Enumerate all placements in all 70 orientations without a color assumption.
    directions = {sum(1 << j for j in axes)
                  for axes in combinations(range(8), 4)}
    all_faces = {}
    for free in sorted(directions):
        for fixed in range(256):
            if fixed & free:
                continue
            cube = face(free, fixed)
            check(len(cube) == 16, "incorrect face size")
            all_faces[(free, fixed)] = cube
    live = {v: cube for v, cube in all_faces.items() if cube.isdisjoint(deleted)}
    balanced = [v for v in all_faces if count(v[1]) == 2]
    check(len(all_faces) == 1120 and len(balanced) == 420, "face count")
    check(not any(v in live for v in balanced), "surviving balanced face")
    check(len(live) == 214, "surviving face count")
    print("4-faces:", len(all_faces), "balanced:", len(balanced), "live:", len(live))

    # Two distinct axis-aligned 4-faces share a 3-facet iff they meet in 8 vertices.
    graph = {v: set() for v in live}
    for v, w in combinations(live, 2):
        if len(live[v] & live[w]) == 8:
            graph[v].add(w)
            graph[w].add(v)
    edges = sum(map(len, graph.values())) // 2
    check(edges == 1064, "facet adjacency count")
    print("adjacent pairs:", edges)

    remaining = set(live)
    components = []
    while remaining:
        todo = [min(remaining)]
        remaining.remove(todo[0])
        component = set()
        while todo:
            v = todo.pop()
            component.add(v)
            others = graph[v] & remaining
            remaining.difference_update(others)
            todo.extend(others)
        components.append(component)

    check(len(components) == 2, "component count")
    missing_all = []
    for component in components:
        free_masks = {m for m, _ in component}
        missing = sorted(directions - free_masks)
        hist = Counter(count(x) for _, x in component)
        edge_count = sum(len(graph[v]) for v in component) // 2
        vertices = set().union(*(live[v] for v in component))
        print("component:", len(component), "faces,", edge_count, "adjacencies,",
              len(vertices), "vertices,", len(free_masks), "directions,",
              "missing free masks", missing, "fixed-one histogram", dict(sorted(hist.items())))
        check(len(component) == 107 and edge_count == 532 and len(vertices) == 200,
              "unexpected component sizes")
        check(len(missing) == 1, "unexpected direction coverage")
        missing_all += missing
    check(sorted(missing_all) == [15, 240], "unexpected missing directions")
    check(max(len(live[x] & live[y]) for x in components[0] for y in components[1]) == 4,
          "unexpected cross-component intersection")
    print("Verified: no facet-connected component realizes all 70 directions.")


if __name__ == "__main__":
    main()

