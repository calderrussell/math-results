"""Exact (1,1,2,3) packing-coloring search on small subcubic graphs."""

from collections import Counter
from itertools import combinations


def adjacency(order, edges):
    neighbors = [set() for _ in range(order)]
    for a, b in edges:
        assert 0 <= a < b < order and b not in neighbors[a]
        neighbors[a].add(b)
        neighbors[b].add(a)
    assert max(map(len, neighbors)) <= 3
    return neighbors


def solve(order, edges, all_solutions=False, assignments=None, radii=(1, 1, 2, 3)):
    """Generate colorings, optionally stopping after the first."""
    neighbors = adjacency(order, edges)
    conflicts = []
    for v in range(order):
        ball = {v}
        balls = []
        for _ in range(max(radii)):
            ball = ball.union(*(neighbors[u] for u in ball))
            balls.append(tuple(ball - {v}))
        conflicts.append(tuple(balls[radius - 1] for radius in radii))
    domains = [15] * order
    for vertex, color in (assignments or {}).items():
        domains[vertex] = 1 << color

    def visit(remaining):
        if not remaining:
            yield tuple(domain.bit_length() - 1 for domain in domains)
            return
        vertex = min(
            remaining,
            key=lambda v: (domains[v].bit_count(), -len(neighbors[v]), v),
        )
        unvisited = remaining - {vertex}
        old_domain = domains[vertex]
        choices = old_domain
        while choices:
            bit = choices & -choices
            choices ^= bit
            color = bit.bit_length() - 1
            domains[vertex] = bit
            changed = []
            for other in conflicts[vertex][color]:
                if other in unvisited and domains[other] & bit:
                    domains[other] ^= bit
                    changed.append(other)
                    if not domains[other]:
                        break
            else:
                yield from visit(unvisited)
            for other in changed:
                domains[other] ^= bit
        domains[vertex] = old_domain

    solutions = visit(set(range(order)))
    if all_solutions:
        yield from solutions
    else:
        first = next(solutions, None)
        if first is not None:
            yield first


def petersen():
    outer = [(i, (i + 1) % 5) for i in range(5)]
    inner = [(i + 5, (i + 2) % 5 + 5) for i in range(5)]
    spokes = [(i, i + 5) for i in range(5)]
    return sorted(tuple(sorted(edge)) for edge in outer + inner + spokes)


def triangle_expansion(selected):
    """Replace the selected Petersen vertices with port-labeled triangles."""
    ports = {vertex: [vertex] * 3 for vertex in range(10)}
    for i, vertex in enumerate(selected):
        ports[vertex] = [vertex, 10 + 2 * i, 11 + 2 * i]
    port_iterator = {vertex: iter(row) for vertex, row in ports.items()}
    edges = [
        tuple(sorted((next(port_iterator[a]), next(port_iterator[b]))))
        for a, b in petersen()
    ]
    for vertex in selected:
        edges.extend(combinations(ports[vertex], 2))
    return 10 + 2 * len(selected), sorted(edges)


def petersen_ring(copies):
    """Join edge-deleted Petersens in a ring, restoring the missing degrees."""
    edges = [
        (a + 10 * i, b + 10 * i)
        for i in range(copies)
        for a, b in petersen()[1:]
    ]
    edges.extend(
        tuple(sorted((10 * i + 1, 10 * ((i + 1) % copies))))
        for i in range(copies)
    )
    return 10 * copies, sorted(edges)


def verify_coloring(order, edges, colors):
    """Check a proposed coloring by propagating distance independently."""
    distances = [
        [0 if u == v else order for v in range(order)] for u in range(order)
    ]
    for u, v in edges:
        distances[u][v] = distances[v][u] = 1
    for w in range(order):
        for u in range(order):
            for v in range(order):
                distances[u][v] = min(distances[u][v], distances[u][w] + distances[w][v])
    return all(
        colors[u] != colors[v] or distances[u][v] > (1, 1, 2, 3)[colors[u]]
        for u, v in combinations(range(order), 2)
    )


if __name__ == "__main__":
    assert next(solve(10, petersen()), None) is None
    print("Confirmed the Petersen obstruction.")
    minus_edge = petersen()[1:]
    pairs = Counter((color[0], color[1]) for color in solve(10, minus_edge, True))
    assert pairs == dict.fromkeys([(0, 0), (1, 1), (0, 2), (2, 0), (1, 2), (2, 1)], 8)
    print("Enumerated 48 deleted-edge Petersen colorings.")

    checked = 0
    for size in range(1, 11):
        for subset in combinations(range(10), size):
            order, edges = triangle_expansion(subset)
            colors = next(solve(order, edges), None)
            assert colors is not None and verify_coloring(order, edges, colors)
            checked += 1
    print(f"Verified colorings of all {checked} nonempty Petersen triangle expansions.")

    for copies in range(2, 14):
        order, edges = petersen_ring(copies)
        colors = next(solve(order, edges), None)
        assert colors is not None and verify_coloring(order, edges, colors)
    print("Verified ring colorings for 2 through 13 deleted-edge Petersen copies.")
