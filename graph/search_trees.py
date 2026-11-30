"""Audit Written on the Wall II conjectures 361, 365, 376, and 377 on small trees."""

from argparse import ArgumentParser
from functools import cache
from itertools import combinations


@cache
def rooted_trees(order):
    if order == 1:
        return ((),)
    options = [(size, tree) for size in range(1, order) for tree in rooted_trees(size)]

    def forests(left, start):
        if not left:
            yield ()
            return
        for index in range(start, len(options)):
            size, tree = options[index]
            if size > left:
                break
            for tail in forests(left - size, index):
                yield (tree,) + tail

    return tuple(forests(order - 1, 0))


def adjacency(tree):
    neighbors = []

    def add(children, parent):
        vertex = len(neighbors)
        neighbors.append([] if parent is None else [parent])
        if parent is not None:
            neighbors[parent].append(vertex)
        for child in children:
            add(child, vertex)

    add(tree, None)
    return neighbors


def total_domination(neighbors):
    infinity = len(neighbors) + 1

    @cache
    def cost(vertex, parent, chosen, parent_chosen):
        alternatives = [
            (cost(child, vertex, 0, chosen), cost(child, vertex, 1, chosen))
            for child in neighbors[vertex] if child != parent
        ]
        minima = [min(pair) for pair in alternatives]
        upgrade = 0 if parent_chosen else min(
            (pair[1] - minimum for pair, minimum in zip(alternatives, minima)),
            default=infinity,
        )
        return chosen + sum(minima) + upgrade

    return min(cost(0, -1, chosen, 0) for chosen in (0, 1))


def distances(neighbors, origins):
    result = dict.fromkeys(origins, 0)
    queue = list(origins)
    for vertex in queue:
        for next_vertex in neighbors[vertex]:
            if next_vertex not in result:
                result[next_vertex] = 1 + result[vertex]
                queue.append(next_vertex)
    return result


def brute_total_domination(neighbors):
    """Direct verification independent of the tree dynamic program."""
    vertices = range(len(neighbors))
    for size in vertices:
        for chosen in combinations(vertices, size):
            chosen = set(chosen)
            if all(chosen.intersection(adjacent) for adjacent in neighbors):
                return size
    return len(neighbors)


def conjecture_bounds(neighbors):
    degrees = list(map(len, neighbors))
    vertices = range(len(neighbors))
    support = {neighbors[v][0] for v in vertices if degrees[v] == 1}
    maximum = {v for v in vertices if degrees[v] == max(degrees)}

    def isolates(marked):
        return sum(not marked.intersection(neighbors[v]) for v in marked)

    distances_all = [distances(neighbors, [v]) for v in vertices]
    eccentricity = [max(distance.values()) for distance in distances_all]
    total_distance = [sum(distance.values()) for distance in distances_all]
    center_count = eccentricity.count(min(eccentricity))
    centroid_count = total_distance.count(min(total_distance))
    upper_median = sorted(degrees)[len(degrees) // 2]
    isolate_maximum = isolates(maximum)
    degree_two_edges = sum(v < w and degrees[w] == 2
                           for v in vertices if degrees[v] == 2
                           for w in neighbors[v])
    return {
        361: isolates(support) + center_count,
        365: isolates(support) + (degree_two_edges + 2) // 3,
        376: isolate_maximum + centroid_count,
        377: isolate_maximum + upper_median,
    }


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("max_order", type=int, nargs="?", default=15)
    parser.add_argument("--brute-through", type=int, default=9)
    options = parser.parse_args()

    checked = 0
    for order in range(3, options.max_order + 1):
        rooted = rooted_trees(order)
        for tree in rooted:
            neighbors = adjacency(tree)
            gamma = total_domination(neighbors)
            if order <= options.brute_through and brute_total_domination(neighbors) != gamma:
                raise AssertionError(f"domination checks disagree on {neighbors}")
            for conjecture, bound in conjecture_bounds(neighbors).items():
                if gamma < bound:
                    raise AssertionError(f"#{conjecture}: {gamma} < {bound} on {neighbors}")
        checked += len(rooted)
        print(f"order {order}: {len(rooted)} rooted trees checked", flush=True)
    print(f"{checked} rooted trees checked in total")


if __name__ == "__main__":
    main()
