"""Replay the published P_67 certificate using only the Python standard library."""
import ast
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
ORDER = 67


def load_dice():
    paper = (HERE / "dice-results.tex").read_text()
    appendix = paper.split(r"\begin{verbatim}", 1)[1].split(r"\end{verbatim}", 1)[0]
    generators = [list(map(int, block.split(None, 1)[1].split()))
                  for block in appendix.split("Permutation ")[1:]]
    assert len(generators) == 3
    assert all(sorted(row) == list(range(ORDER)) for row in generators)
    multipliers = [m for m in range(1, ORDER) if pow(m, 11, ORDER) == 1]
    rows = [[m * v % ORDER for v in generators[0]] for m in multipliers] + generators[1:]
    dice = [[1 + ORDER * i + row.index(v) for i, row in enumerate(rows)] for v in range(ORDER)]
    lean = (HERE / "PaleyDice.lean").read_text()
    array_literal = lean.split("def faces : Array (List Nat) := #", 1)[1].split("def die", 1)[0]
    assert ast.literal_eval(array_literal.strip()) == dice
    assert sorted(x for die in dice for x in die) == list(range(1, 872))
    return dice


def main():
    dice = load_dice()
    squares = {i * i % ORDER for i in range(1, ORDER)}
    dominators = [0] * ORDER
    counts = Counter()
    for i, j in combinations(range(ORDER), 2):
        wins = sum(x > y for x in dice[i] for y in dice[j])
        assert 2 * wins != 169
        assert (2 * wins > 169) == ((i - j) % ORDER in squares)
        winner, loser = (i, j) if 2 * wins > 169 else (j, i)
        dominators[loser] |= 1 << winner
        counts[max(wins, 169 - wins)] += 1
    assert counts == {85: 1790, 86: 368, 87: 52, 88: 1}
    least = min((dominators[a] & dominators[b] & dominators[c] & dominators[d]).bit_count()
                for a, b, c, d in combinations(range(ORDER), 4))
    assert least > 0
    print(f"All {comb(ORDER, 2):,} pairs realize P_67. Winning counts out of 169: {dict(sorted(counts.items()))}")
    print(f"All {comb(ORDER, 4):,} four-die openings have a reply. Minimum number of replies: {least}.")


if __name__ == "__main__":
    main()
