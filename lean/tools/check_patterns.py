"""Reconstruct the ordered patterns from the forward difference set.

This independent count is for the proof notes. RedLabels.lean and
RedIff.lean prove both directions without trusting any Python enumeration.
"""

from collections import defaultdict
from itertools import combinations
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1] / "Capped"
D = {3, 6, 7, 12, 14}
OUT = [{(x + d) % 21 for d in D} for x in range(21)]


def pattern(word: tuple[int, ...]) -> int:
    return sum(1 << (8 * i + j) for i, j in combinations(range(8), 2)
               if word[j] not in OUT[word[i]])


def enumerate_words(word: tuple[int, ...], allowed: set[int]):
    if len(word) == 8:
        yield word
        return
    for x in sorted(allowed):
        future = allowed.copy()
        for y in word:
            # A failure y -> x forces at least one success on the
            # remaining two pairs of any triple y, x, z.
            if x not in OUT[y]:
                future &= OUT[y] | OUT[x]
        yield from enumerate_words((*word, x), future)


def main() -> None:
    words = defaultdict(list)
    for word in enumerate_words((0,), set(range(21))):
        words[pattern(word)].append(word)
    masks = (ROOT / "RedDefs.lean").read_text().split("def patterns : List Nat := [")[1]
    masks = list(map(int, re.findall(r"\d+", masks.split("]", 1)[0])))
    labels = (ROOT / "RedIff.lean").read_text().split("def labelAt")[1].split("\n]")[0]
    labels = [tuple(map(int, s.split(","))) for s in re.findall(r"!\[([\d, ]+)\]", labels)]
    if len(masks) != 12 or len(labels) != 12 or set(masks) != set(words):
        raise ValueError("ordered patterns differ")
    for i, (mask, rep) in enumerate(zip(masks, labels, strict=True), 1):
        if len(words[mask]) != 3 or rep not in words[mask]:
            raise ValueError(f"pattern {i}: unexpected multiplicity or representative")
        print(f"  P{i:02d}  {rep}  forced edges={mask.bit_count()}")
    print(f"{sum(map(len, words.values()))} normalized words, {len(words)} ordered patterns")


if __name__ == "__main__":
    main()
