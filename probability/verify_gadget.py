"""Independently verify the six finite witnesses in the construction."""

from itertools import combinations

EDGES = (
    (0, 1), (0, 5), (1, 2), (1, 6), (2, 3), (2, 7),
    (3, 8), (4, 6), (4, 7), (5, 7), (5, 8), (6, 8),
)
PORTS = (0, 3, 4)
RADII = (1, 1, 2, 3)
TEMPLATES = {
    ("001", 0): "012013001",
    ("001", 3): "012011003",
    ("010", 0): "010103210",
    ("010", 4): "010101230",
    ("100", 3): "101000123",
    ("100", 4): "101000132",
}


def verify():
    order = 9
    distances = [
        [0 if u == v else order for v in range(order)] for u in range(order)
    ]
    for u, v in EDGES:
        distances[u][v] = distances[v][u] = 1
    for middle in range(order):
        for u in range(order):
            for v in range(order):
                distances[u][v] = min(
                    distances[u][v], distances[u][middle] + distances[middle][v],
                )
    assert all(
        sum(distance == 1 for distance in distances[v]) == (2 if v in PORTS else 3)
        for v in range(order)
    )
    assert all(distances[u][v] >= 3 for u, v in combinations(PORTS, 2))
    assert set(TEMPLATES) == {
        (pattern, port)
        for pattern in ("001", "010", "100")
        for port, color in zip(PORTS, pattern)
        if color == "0"
    }

    for (pattern, mark), witness in TEMPLATES.items():
        colors = tuple(map(int, witness))
        assert "".join(witness[v] for v in PORTS) == pattern
        assert colors.count(3) == 1
        high = colors.index(3)
        assert {v for v in PORTS if distances[high][v] == 1} == {mark}
        assert all(
            colors[u] != colors[v] or distances[u][v] > RADII[colors[u]]
            for u, v in combinations(range(order), 2)
        )
    print(f"Verified port properties and all {len(TEMPLATES)} local witnesses.")


if __name__ == "__main__":
    verify()
