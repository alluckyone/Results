"""Exhaustively test pairwise chain separators on small split cycles."""
import argparse
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from audit_split import encode, necklace, orbit_count


def inspect(rows, k, split_x, split_y):
    n = len(rows)
    top = (1 << n) - 1
    intents = {top}
    for row in rows:
        intents.update(value & row for value in tuple(intents))
    assert 0 in intents

    upward = {value: [] for value in intents}
    for a in intents:
        for b in intents:
            if a == b or a & b != a:
                continue
            if not any(a != z != b and a & z == a and z & b == z
                       for z in intents):
                upward[a].append(b)

    adjacent = {value: set() for value in intents}
    for a, successors in upward.items():
        for b in successors:
            adjacent[a].add(b)
            adjacent[b].add(a)

    middle = (1 << (k + split_x)) - 1
    cycle = intents - {0, middle, top}
    assert len(cycle) == 4*k + 2*split_x + 2*split_y
    assert all(len(adjacent[value] & cycle) == 2 for value in cycle)
    reached = {next(iter(cycle))}
    todo = list(reached)
    while todo:
        for neighbor in adjacent[todo.pop()] & cycle - reached:
            reached.add(neighbor)
            todo.append(neighbor)
    assert reached == cycle

    @lru_cache(None)
    def maximal_chains(value):
        if value == top:
            return ((value,),)
        return tuple((value,) + suffix
                     for successor in upward[value]
                     for suffix in maximal_chains(successor))

    vertices = sorted(intents)
    index = {value: i for i, value in enumerate(vertices)}
    incomparable = [0] * len(vertices)
    for i, a in enumerate(vertices):
        for j in range(i + 1, len(vertices)):
            b = vertices[j]
            if a & b not in (a, b):
                incomparable[i] |= 1 << j
                incomparable[j] |= 1 << i

    chains = maximal_chains(0)
    unresolved = incomparable.copy()
    unresolved_through_middle = incomparable.copy()
    for chain in chains:
        # Remove the chain, find components, then record connectivity after
        # restoring either tested endpoint that the chain contained.
        deleted = {index[value] for value in chain}
        remaining = set(range(len(vertices))) - deleted
        connected = [0] * len(vertices)
        unseen = remaining.copy()
        while unseen:
            start = unseen.pop()
            component = {start}
            todo = [start]
            while todo:
                for neighbor in adjacent[vertices[todo.pop()]]:
                    j = index[neighbor]
                    if j in unseen:
                        unseen.remove(j)
                        component.add(j)
                        todo.append(j)
            mask = sum(1 << j for j in component)
            for j in component:
                connected[j] = mask

        # Restore a tested endpoint if the maximal chain contains it.
        for i in deleted:
            reachable = 0
            for neighbor in adjacent[vertices[i]]:
                j = index[neighbor]
                if j in remaining:
                    reachable |= connected[j]
            connected[i] = reachable
            for j in remaining:
                if reachable & (1 << j):
                    connected[j] |= 1 << i

        for i in range(len(vertices)):
            unresolved[i] &= connected[i]
            if middle in chain:
                unresolved_through_middle[i] &= connected[i]

    def failed_pairs(masks):
        return [
            (vertices[i], vertices[j])
            for i, mask in enumerate(masks)
            for j in range(i + 1, len(vertices))
            if mask & (1 << j)
        ]

    failures = failed_pairs(unresolved)
    middle_failures = failed_pairs(unresolved_through_middle)
    pair_count = sum(mask.bit_count() for mask in incomparable) // 2
    return (
        len(vertices), len(chains), pair_count, failures,
        pair_count - len(failures), middle_failures,
    )


def inspect_by_bfs(rows):
    """Independent direct check used to validate the bitset computation."""
    n = len(rows)
    top = (1 << n) - 1
    intents = {top}
    for row in rows:
        intents.update(value & row for value in tuple(intents))

    upward = {value: [] for value in intents}
    adjacent = {value: set() for value in intents}
    for a in intents:
        for b in intents:
            if a == b or a & b != a:
                continue
            if not any(a != z != b and a & z == a and z & b == z
                       for z in intents):
                upward[a].append(b)
                adjacent[a].add(b)
                adjacent[b].add(a)

    @lru_cache(None)
    def maximal_chains(value):
        if value == top:
            return ((value,),)
        return tuple((value,) + suffix
                     for successor in upward[value]
                     for suffix in maximal_chains(successor))

    chains = maximal_chains(0)
    failures = []
    pairs = [
        (a, b) for a, b in combinations(sorted(intents), 2)
        if a & b not in (a, b)
    ]
    for a, b in pairs:
        for chain in chains:
            allowed = (intents - set(chain)) | {a, b}
            reached = {a}
            todo = [a]
            while todo:
                for neighbor in (adjacent[todo.pop()] & allowed) - reached:
                    reached.add(neighbor)
                    todo.append(neighbor)
            if b not in reached:
                break
        else:
            failures.append((a, b))
    return len(intents), len(chains), len(pairs), failures


def check(max_k):
    for k in range(2, max_k + 1):
        representatives = {
            necklace(word)
            for word in product((0, 1), repeat=2*k)
        }
        assert len(representatives) == sum(
            orbit_count(k, split_count)
            for split_count in range(2*k + 1)
        )
        records = [
            (word, inspect(encode(word), k, sum(word[::2]), sum(word[1::2])))
            for word in sorted(representatives)
        ]
        for word, record in records:
            split_x = sum(word[::2])
            split_y = sum(word[1::2])
            expected = 2*k + (k + split_x) * (k + split_y)
            actual = record[1]
            assert actual == expected, (k, word, actual, expected)
            if k <= 3:
                assert record[:4] == inspect_by_bfs(encode(word)), word
            if k == 2:
                assert bool(record[3]) == (not split_x or not split_y), word
                assert record[3] == record[5], word
            else:
                assert not record[5], word

        stats = [record for _, record in records]
        failing_orbits = [
            (word, record[3])
            for word, record in records
            if record[3]
        ]
        print(
            f"C{2*k}: {len(representatives)} orbits; "
            f"intents {min(r[0] for r in stats)}..{max(r[0] for r in stats)}; "
            f"maximal chains {sum(r[1] for r in stats)}; "
            f"incomparable pairs {sum(r[2] for r in stats)}; "
            f"orbits with failures {len(failing_orbits)}; "
            f"pairs without separators {sum(len(pairs) for _, pairs in failing_orbits)}; "
            f"pairs without a P-chain separator {sum(len(r[5]) for r in stats)}; "
            f"pairs with a separator {sum(r[4] for r in stats)}"
        )
        if failing_orbits:
            word, pairs = failing_orbits[0]
            print(f"  first failure: word {word}; incomparable pair {pairs[0]}")

    print("Exactly one split on each shore, in every relative placement:")
    for k in range(2, 21):
        words = set()
        for offset in range(k):
            word = [0] * (2*k)
            word[0] = 1
            word[2*offset + 1] = 1
            words.add(necklace(tuple(word)))
        assert len(words) == (k + 1) // 2
        records = [inspect(encode(word), k, 1, 1) for word in sorted(words)]
        for intents, chains, pairs, failures, _, p_failures in records:
            assert intents == 4*k + 7
            assert chains == 2*k + (k + 1) ** 2
            assert pairs == 7*k*k + 8*k - 2
            assert not failures
            assert not p_failures
        print(
            f"C{2*k}: {len(words)} relative placements; "
            f"{sum(r[0] for r in records)} intent instances; "
            f"{sum(r[1] for r in records)} maximal chains; "
            f"{sum(r[2] for r in records)} incomparable pairs; "
            f"{sum(len(r[3]) for r in records)} pairs without separators"
        )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-k", type=int, default=8)
    args = parser.parse_args()
    if args.max_k < 2:
        parser.error("--max-k must be at least 2")
    check(args.max_k)
