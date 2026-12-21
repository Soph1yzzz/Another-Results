"""Check the 27-point counterexample using only Python's standard library."""
from itertools import combinations

positive = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15]
points = sorted([-n for n in positive] + [0] + positive)


def collision(five):
    seen = {}
    for size in range(6):
        for subset in combinations(five, size):
            total = sum(subset)
            if total in seen:
                return seen[total], subset
            seen[total] = subset
    return None


if __name__ == "__main__":
    if len(set(points)) != 27:
        raise SystemExit("Invalid witness")
    count = 0
    for choice in combinations(points, 5):
        if collision(choice) is None:
            raise SystemExit(f"Counterexample failed on {choice}")
        count += 1
    if count != 80730:
        raise SystemExit("Incomplete enumeration")
    print(f"{count:,} choices checked. Every five-element subset contains a collision.")
