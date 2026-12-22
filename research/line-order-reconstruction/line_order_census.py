#!/usr/bin/env python3
"""Partition unlabeled trees by prefixes of their iterated line graph orders."""
from collections import defaultdict
from itertools import combinations
from subprocess import run
import sys

def decode_graph6(graph6):
    order = ord(graph6[0]) - 63
    bits = [(ord(char) - 63) >> shift & 1 for char in graph6[1:] for shift in range(5, -1, -1)]
    edges = [(i, j) for bit, (i, j) in zip(bits, ((i, j) for j in range(order) for i in range(j))) if bit]
    return order, edges

def edge_incidence(order, edges):
    incident = [[] for _ in range(order)]
    for i, (u, v) in enumerate(edges):
        incident[u].append(i)
        incident[v].append(i)
    return incident

def partition_trees(geng, n, max_depth=9, size_limit=3000000):
    source = run([geng, "-cq", str(n), f"{n-1}:{n-1}"], capture_output=True, text=True, check=True)
    codes = source.stdout.splitlines()
    graphs = [(code, *decode_graph6(code)) for code in codes]
    groups = [graphs]
    counts = [len(codes), len(codes) if len(codes) > 1 else 0]
    if counts[-1] == 0:
        return counts, [], None
    for depth in range(2, max_depth + 1):
        surviving = []
        for group in groups:
            buckets = defaultdict(list)
            for code, order, edges in group:
                incident = edge_incidence(order, edges)
                size = sum(len(xs) * (len(xs) - 1) // 2 for xs in incident)
                buckets[size].append((code, len(edges), incident))
            surviving.extend((size, bucket) for size, bucket in buckets.items() if len(bucket) > 1)
        counts.append(sum(len(bucket) for _, bucket in surviving))
        if not surviving:
            return counts, [], None
        if depth == max_depth:
            return counts, [[code for code, _, _ in bucket] for _, bucket in surviving], "depth"
        if any(size > size_limit for size, _ in surviving):
            final_groups = []
            for _, bucket in surviving:
                refined = defaultdict(list)
                for code, order, incident in bucket:
                    degree = [0] * order
                    for neighbors in incident:
                        contribution = len(neighbors) - 1
                        for edge in neighbors:
                            degree[edge] += contribution
                    next_order = sum(
                        (degree[left] + degree[right] - 2) * (degree[left] + degree[right] - 3) // 2
                        for neighbors in incident for left, right in combinations(neighbors, 2)
                    )
                    refined[next_order].append(code)
                final_groups.extend(group for group in refined.values() if len(group) > 1)
            counts.append(sum(map(len, final_groups)))
            return counts, final_groups, "adjacency size" if final_groups else None
        groups = [
            [
                (code, order, [edge for xs in incident for edge in combinations(xs, 2)])
                for code, order, incident in bucket
            ]
            for _, bucket in surviving
        ]
    raise AssertionError("unreachable")

if __name__ == "__main__":
    for n in range(1, int(sys.argv[2]) + 1):
        counts, groups, limit = partition_trees(sys.argv[1], n)
        print(n, counts, "unresolved groups", len(groups), "limit", limit, flush=True)
        if groups:
            print("first unresolved pair", groups[0][:2], flush=True)
