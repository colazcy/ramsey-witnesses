"""Cross-check the five graph encodings and Lean data, using only Python 3.10+."""

from hashlib import sha256
import json
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[1]
# t, order, edges
CASES = [(16, 976, 191357), (17, 1103, 243626), (18, 1272, 313893),
         (20, 1547, 452599), (21, 1716, 545650)]


def require(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def unique_object(pairs: list[tuple]) -> dict:
    data = dict(pairs)
    require(len(data) == len(pairs), "duplicate JSON key")
    return data


def check_matrix(rows: list[str], n: int, name: str) -> None:
    require(isinstance(rows, list) and len(rows) == n, f"{name}: wrong row count")
    for i, row in enumerate(rows):
        require(isinstance(row, str) and len(row) == n and set(row) <= {"0", "1"},
                f"{name}: malformed row {i}")
        require(row[i] == "0", f"{name}: loop at {i}")
    for i, column in enumerate(zip(*rows)):
        require(rows[i] == "".join(column), f"{name}: asymmetric at row {i}")


def quotient(base: list[str], centres: list[int]) -> list[str]:
    # Each extra vertex meets its centre's closed neighbourhood and its mate.
    blocks = ["".join("1" if u == c else bit for u, bit in enumerate(base[c]))
              for c in centres]
    rows = [row + "".join(block[u] for block in blocks) for u, row in enumerate(base)]
    for i, block in enumerate(blocks):
        rows.append(block + "".join("1" if (i ^ j) == 1 else "0" for j in range(len(centres))))
    return rows


def cross_adj(x: int, y: int) -> bool:
    d = (y - x) % 7
    return d in (3, 5, 6) if x % 3 == y % 3 else d == 0


def lift(q: list[str], b: int) -> list[str]:
    """Reconstruct strict lower rows. In crossAdj, x is in the earlier block."""
    rows = []
    for u, row in enumerate(q[:b]):
        for y in range(21):
            unit = "".join("1" if x % 3 != y % 3 and x % 7 != y % 7 else "0"
                           for x in range(y))
            cross = "".join("1" if cross_adj(x, y) else "0" for x in range(21))
            rows.append("".join("1" * 21 if bit == "1" else cross for bit in row[:u]) + unit)
    for i, row in enumerate(q[b:]):
        rows.append("".join(bit * 21 for bit in row[:b]) + row[b:b + i])
    return rows


def graph6(lower: list[str]) -> bytes:
    # These orders all use the four-byte header. Comparing the canonical bytes
    # also checks the six-bit alphabet, trailing zero padding and final newline.
    n = len(lower)
    require(63 <= n <= 258047, "unsupported graph6 order")
    header = b"~" + bytes(63 + ((n >> shift) & 63) for shift in (12, 6, 0))
    bits = "".join(lower)
    bits += "0" * (-len(bits) % 6)
    return header + bytes(63 + int(bits[i:i + 6], 2) for i in range(0, len(bits), 6)) + b"\n"


def masks(rows: list[str]) -> list[int]:
    # Column zero is the least significant bit, including in the empty first row.
    return [int(row[::-1] or "0", 2) for row in rows]


def check_case(t: int, n: int, edges: int) -> tuple[str, str, str]:
    name = f"r8_{t}"
    folder = ROOT / "graphs" / name
    data = json.loads((folder / "recipe.json").read_text("utf-8"), object_pairs_hook=unique_object)
    old = n - (t - 6)
    b = old // 21
    metadata = dict(s=8, t=t, old_order=old, order=n, edges=edges)
    require(isinstance(data, dict) and set(data) == set(metadata) | {
        "base", "centres", "source_file", "source_sha256"}, "unexpected recipe fields")
    for key, value in metadata.items():
        require(type(data[key]) is int and data[key] == value, f"expected {key} = {value}")
    base, centres = data["base"], data["centres"]
    check_matrix(base, b, "base")
    require(isinstance(centres, list) and len(centres) == t - 6
            and all(type(c) is int and 0 <= c < b for c in centres)
            and len(set(centres)) == len(centres), "invalid centres")
    q = quotient(base, centres)
    lower = lift(q, b)
    require(data["source_file"] == f"graphs/R8_{t}_n{old}.g6", "incorrect source filename")
    require(data["source_sha256"] == sha256(graph6(lower[:old])).hexdigest(),
            "incorrect source graph6 digest")
    text = (folder / "witness.matrix").read_bytes().decode("ascii")
    require(text.endswith("\n"), "missing trailing LF in witness.matrix")
    matrix = text.removesuffix("\n").split("\n")
    check_matrix(matrix, n, "witness.matrix")
    for i, (row, expected) in enumerate(zip(matrix, lower, strict=True)):
        require(row[:i] == expected, f"witness.matrix: recipe mismatch in row {i}")
    require(sum(row.count("1") for row in lower) == edges, "incorrect edge count")
    require((folder / "witness.g6").read_bytes() == graph6(lower), "incorrect witness.g6")

    recipe = f"""def {name} : Recipe :=
        {{ b := {b} t := {t} baseRows := {masks(base)} centres := {centres}
           hb := by decide hz := by decide hbase := by decide
           hcentres := by decide hcentresBound := by decide }}"""
    matrix_def = f"def rows_{name} : List Nat := {masks(lower)}"
    qname = "qRows" if t == 16 else f"qRows_{name}"
    quotient_def = f"namespace CappedQData{t} def {qname} : List Nat := {masks(q)} end CappedQData{t}"
    return recipe, matrix_def, quotient_def


def check_lean(module: str, expected: str) -> None:
    # Compare the entire generated declarations, including names and list lengths.
    source = (ROOT / "Capped" / f"{module}.lean").read_text("utf-8")
    source = re.sub(r"/-.*?-/", " ", source, flags=re.DOTALL)
    tokens = r"\w+|:=|[^\w\s]"
    require(re.findall(tokens, source) == re.findall(tokens, expected),
            f"Capped/{module}.lean differs from the reconstructed data")


def main() -> None:
    cases = []
    for t, n, edges in CASES:
        try:
            cases.append(check_case(t, n, edges))
        except (ValueError, OSError) as error:
            raise ValueError(f"r8_{t}: {error}") from error
    recipes, matrices, quotients = (" ".join(defs) for defs in zip(*cases))
    check_lean("Recipes", "import Capped.Graph namespace CappedRecipes open CappedSemantic "
               + recipes + " end CappedRecipes")
    check_lean("MatrixData", "import Capped.Recipes namespace CappedMatrixData "
               + matrices + " end CappedMatrixData")
    check_lean("QuotientData", "import Capped.Foundation open Witness " + quotients)
    total = 0
    for t, n, edges in CASES:
        pairs = n * (n - 1) // 2
        total += pairs
        print(f"r8_{t}: order={n} edges={edges} pairs={pairs}")
    print(f"Checked {len(CASES)} graphs, {total} unordered vertex pairs")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as error:
        raise SystemExit(str(error)) from error
