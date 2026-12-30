"""Negative tests for the kernel checks, run inside the verification environment.

All mutations affect temporary inputs only. Each example must fail at a
specified proof, with a counterexample from the decision tactic.
"""

import argparse
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def source(name: str) -> str:
    return (ROOT / "Capped" / f"{name}.lean").read_text(encoding="utf-8")


def reject(folder: Path, label: str, code: str, expected: str) -> None:
    loc = folder / "Invalid.lean"
    loc.write_text(code, encoding="utf-8")
    p = subprocess.run(["lean", "-j1", "-s262144", str(loc)], cwd=ROOT, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if (p.returncode != 1 or p.stdout.count("error:") != 1 or
            "proved that the proposition" not in p.stdout or
            "is false" not in p.stdout or expected not in p.stdout):
        raise SystemExit(f"Unexpected outcome for {label} ({p.returncode})\n{p.stdout[:1500]}")
    print(f"  rejected  {label}", flush=True)


def main(folder: Path) -> None:
    # A legal graph6 character with one bit toggled changes exactly edge {0,1}.
    data = bytearray((ROOT / "graphs/r8_16/witness.g6").read_bytes())
    data[4] = 63 + ((data[4] - 63) ^ 32)
    (folder / "test.g6").write_bytes(data)
    bad = source("File16").replace("../graphs/r8_16/witness.g6", "test.g6")
    reject(folder, "r8_16 graph6 with one edge flipped", bad, "check 976 rows_r8_16")

    # An otherwise well-formed recipe with one wrong centre.
    recipe = (ROOT / "graphs/r8_16/recipe.json").read_bytes()
    data = recipe.replace(b'"centres": [\n    0,', b'"centres": [\n    3,')
    (folder / "test.json").write_bytes(data)
    bad = source("RecipeFiles").split("def file17")[0]
    bad = bad.replace("../graphs/r8_16/recipe.json", "test.json")
    reject(folder, "r8_16 recipe with wrong centre", bad + "end CappedRecipeFiles\n",
           "render r8_16 191357")

    # Map every quotient vertex to 0. Nonedges must have distinct images.
    bad = source("Q20").split("private theorem part1")[0]
    bad = re.sub(r"private def m : Nat := 0x[0-9a-f]+", "private def m : Nat := 0", bad)
    reject(folder, "q20 non-injective projection on nonedges",
           bad + "end CappedKernelQ20\n", "projectCheck 87")

    # The low 20 bits are the first instruction. Replace it with a bogus pivot.
    bad = source("Q21").split("private theorem part2")[0]
    bad = re.sub(r"(\(code := 0x[0-9a-f]+)[0-9a-f]{5}\)", r"\g<1>0007f)", bad)
    reject(folder, "q21 invalid branch instruction", bad + "end CappedKernelQ21\n", "run a")

    # The empty pattern embeds on any eight increasing vertices. Its exclusion
    # must fail even when the same search order is used as for a real pattern.
    red = source("RedPatterns").split("private theorem spacing")[0]
    red += """example : walk (pack r8_16.baseRows) 0 orders[0]! (initial r8_16.b) = true := by
  decide +kernel
end CappedKernelRed
"""
    reject(folder, "red exclusion with no required edges", red, "walk (pack")

    # An explicitly invalid next row for the empty option.
    src = source("Chain")
    chain = src[:src.index("private theorem shift_checked")]
    chain += src[src.index("private def action"):src.index("private theorem action_ok")]
    chain += src[src.index("private def capacity"):src.index("private def checkRow")]
    chain += """example : checkStep ⟨0, 0, []⟩ (0, 0) (126 * 62) = true := by
  decide +kernel
end CappedKernelChain
"""
    reject(folder, "chain transition beyond the table", chain, "checkStep")


def matrix_tests(folder: Path) -> None:
    # Each mutation leaves the entire strict lower triangle untouched.
    matrix = (ROOT / "graphs/r8_16/witness.matrix").read_bytes()
    code = """import FullMatrix.Check
import FullMatrix.Rows
open CappedFullMatrix CappedRecipes
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
def file : String := include_str "test.matrix"
def rows : List Nat := matrix_rows% file
example : fullCheck r8_16 rows = true := by decide +kernel
"""
    for j, label in [(0, "diagonal"), (975, "upper triangle")]:
        data = bytearray(matrix)
        data[j] ^= 1
        (folder / "test.matrix").write_bytes(data)
        reject(folder, f"r8_16 matrix with altered {label}", code, "fullCheck r8_16")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--matrices-only", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake", prefix="invalid-") as temp:
        (matrix_tests if args.matrices_only else main)(Path(temp))
