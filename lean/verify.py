#!/usr/bin/env python3
"""Rebuild the capped-lift proofs without reading previous project objects.

Python 3.10+, Lean 4 and the Mathlib dependencies pinned in lake-manifest.json.
From a fresh extraction run "lake exe cache get" first. For a prebuilt local
checkout of the pinned Mathlib revision, use --mathlib PATH instead.
"""

import argparse
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CASES = (16, 17, 18, 20, 21)
CORE = "Capped"
FULL = "FullMatrix"


def require(ok: bool, msg: str) -> None:
    if not ok:
        raise ValueError(msg)


def output(*cmd: str, cwd: Path = ROOT) -> str:
    return subprocess.run(cmd, cwd=cwd, check=True, text=True,
                          stdout=subprocess.PIPE).stdout.strip()


def timed(label: str, *cmd: str) -> str:
    print(label, flush=True)
    start = time.monotonic()
    p = subprocess.run(cmd, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       text=True)
    if p.stdout:
        print(p.stdout.rstrip(), flush=True)
    p.check_returncode()
    print(f"  OK  {time.monotonic() - start:.2f} s", flush=True)
    return p.stdout


def dependencies(mathlib: Path | None) -> list[str]:
    # Keep the toolchain and dependencies. Never import an old Capped.olean.
    os.environ.pop("LEAN_PATH", None)
    os.environ.pop("LEAN_SRC_PATH", None)
    os.environ["LEAN_NUM_THREADS"] = "1"
    version = output("lean", "--version")
    expected = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    print(version, flush=True)
    require(f"version {expected}," in version, "wrong Lean toolchain")
    packages = json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
    revision = next(p["rev"] for p in packages if p["name"] == "mathlib")
    cwd = mathlib.resolve() if mathlib else ROOT
    repo = cwd if mathlib else ROOT / ".lake/packages/mathlib"
    raw = output("lake", "env", "printenv", "LEAN_PATH", cwd=cwd)
    require(output("git", "rev-parse", "HEAD", cwd=repo) == revision,
            f"expected Mathlib revision {revision}")
    print("Mathlib", revision, flush=True)
    paths = [(cwd / p).resolve() for p in raw.split(os.pathsep) if p]
    paths = [p for p in paths if p != (ROOT / ".lake/build/lib/lean").resolve()]
    for p in paths:
        for lib in (CORE, FULL):
            require(not (p / f"{lib}.olean").exists() and not (p / lib).exists(),
                    f"unexpected {lib} objects on dependency path {p}")
    return list(map(str, paths))


def sources(roots: list[str]) -> dict[str, Path]:
    files = [f for lib in roots
             for f in [ROOT / f"{lib}.lean", *sorted((ROOT / lib).glob("*.lean"))]]
    modules = {f.relative_to(ROOT).with_suffix("").as_posix().replace("/", "."): f
               for f in files}
    graph = {}
    for name, src in modules.items():
        code = src.read_text(encoding="utf-8")
        graph[name] = re.findall(r"^(?:public )?import ((?:Capped|FullMatrix)(?:\.\w+)*)\s*$",
                                 code, re.M)
        for dep in graph[name]:
            require(dep in modules, f"missing source for {dep}")
    order = list(TopologicalSorter(graph).static_order())
    reachable = set()
    todo = [roots[-1]]
    while todo:
        name = todo.pop()
        if name not in reachable:
            reachable.add(name)
            todo.extend(graph[name])
    require(reachable == set(modules), f"unreachable sources: {set(modules) - reachable}")
    # Include the actual inputs to include_str, not just the Lean sources.
    digest = hashlib.sha256()
    audits = [ROOT / "Audit.lean"] + ([ROOT / "FullAudit.lean"] if FULL in roots else [])
    for f in [*files, *audits, *sorted((ROOT / "graphs").glob("*/*"))]:
        digest.update(f.relative_to(ROOT).as_posix().encode("utf-8") + b"\0")
        digest.update(hashlib.sha256(f.read_bytes()).digest())
        if f.suffix == ".lean":
            bad = re.search(r"\b(sorry|admit|native_decide|axiom|sorryAx|implemented_by)\b",
                            f.read_text(encoding="utf-8"))
            require(bad is None, f"unapproved token in {f.name}: {bad}")
    print(f"Proof and graph inputs SHA256  {digest.hexdigest()}", flush=True)
    return {name: modules[name].relative_to(ROOT) for name in order}


def audit(lean: list[str], lib: str) -> int:
    path = "FullAudit.lean" if lib == FULL else "Audit.lean"
    expected = re.findall(r"^#print axioms (\S+)$", (ROOT / path).read_text(), re.M)
    essential = ({"CappedKernelFive.all_certificates", "CappedFullMatrix.checked_text",
                  "CappedKernelFive.Certificate.rules_iff_files",
                  "CappedFullMatrix.render_injective"} if lib == FULL else
                 {"CappedKernelFive.all_five", "CappedKernelChain.sharp",
                  "CappedGraph6.encode_injective", "CappedTheory.criterion",
                  "CappedPaper.criterion", "CappedPaper.lower_bound",
                  "Capped21.independent_block_count", "CappedKernelRed.normalized_word_counts",
                  "CappedTheory.independence_of_maximum", "CappedTheory.five_from_bases"})
    for t in CASES:
        if lib == FULL:
            essential.update({f"CappedFullMatrix.r8_{t}_matrix",
                              f"CappedKernelFive.r8_{t}_certificate"})
            continue
        essential.update(f"CappedKernelFive.r8_{t}_{s}" for s in
                         ("witness", "lower", "exact", "edges", "file_witness"))
        essential.update({f"CappedKernelFive.q{t}_exact", f"CappedKernelQ{t}.checked",
                          f"CappedRecipeFiles.r8_{t}_recipe", f"CappedTheory.r8_{t}_base"})
    require(essential <= set(expected) and len(set(expected)) == len(expected),
            f"{path} is missing a required statement or contains duplicates")
    text = timed(f"Auditing statements and axioms in {path}", *lean, path)
    reports = re.findall(
        r"^'([^'\n]+)' (?:depends on axioms: \[([^\]\n]+)\]|does not depend on any axioms)$",
        text, re.M)
    require(sorted(n for n, _ in reports) == sorted(expected),
            "incomplete axiom reports")
    for name, axioms in reports:
        used = {s.strip() for s in axioms.split(",")} if axioms else set()
        require(used <= ALLOWED, f"{name}: unexpected axioms {used - ALLOWED}")
    print(f"{len(reports)} axiom reports passed", flush=True)
    return len(reports)


def set_stack(lib: str) -> None:
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    mib = 3072 if lib == FULL else 512
    stack = mib * 1024 * 1024
    if soft != resource.RLIM_INFINITY and soft < stack:
        require(hard == resource.RLIM_INFINITY or hard >= stack,
                f"{lib} replay requires a stack limit of at least {mib} MiB")
        resource.setrlimit(resource.RLIMIT_STACK, (stack, hard))


def replay(lib: str, modules: dict[str, Path]) -> None:
    # This tool treats an omitted prefix as a request to replay every module.
    # Always give one explicit project prefix, with one Lean worker.
    set_stack(lib)
    prefix = Path(output("lean", "--print-prefix"))
    if lib == FULL:
        # Pass the stack size to Lean's worker thread. The prebuilt
        # leanchecker does not expose -s. Run the identical, unmodified
        # LeanChecker.lean shipped with the pinned toolchain instead.
        source = prefix / "src/lean/LeanChecker.lean"
        require(source.is_file(), "Full replay requires the Lean distribution with sources")
        checker = ["lean", "-j1", "-s3145728", "--run", str(source)]
        print("Using the toolchain's LeanChecker.lean with a 3 GiB stack", flush=True)
    else:
        checker = [str(prefix / "bin" / "leanchecker")]
    result = timed(f"Replaying {lib} declarations with leanchecker", *checker, "-v", lib)
    done = re.findall(r"^replaying (\S+)$", result, re.M)
    expected = [m for m in modules if m.split(".")[0] == lib]
    require(sorted(done) == sorted(expected), f"unexpected leanchecker module list for {lib}")
    print(f"Kernel replay passed for all {len(done)} {lib} modules", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, help="use a prebuilt Mathlib Git checkout")
    parser.add_argument("--replay", action="store_true", help="also replay compiled project objects")
    parser.add_argument("--matrices", action="store_true",
                        help="add literal ASCII matrix proofs to the graph6 and recipe proofs")
    args = parser.parse_args()
    start = time.monotonic()
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    deps = dependencies(args.mathlib)
    roots = [CORE, FULL] if args.matrices else [CORE]
    modules = sources(roots)
    timed("Comparing graphs, matrices, recipes and Lean data", sys.executable,
          "tools/check_graphs.py")
    timed("Reconstructing ordered patterns", sys.executable, "tools/check_patterns.py")
    for kind in ("chain", "quotients"):
        timed(f"Reconstructing {kind.rstrip('s')} certificates", sys.executable,
              f"tools/emit_kernel_{kind}.py", "--check")
    (ROOT / ".lake").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake", prefix="verify-") as tmp:
        os.environ["LEAN_PATH"] = os.pathsep.join([tmp, *deps])
        for lib in roots:
            (Path(tmp) / lib).mkdir()
        lean = ["lean", "-j1", "-s262144", "-DwarningAsError=true"]
        i = reports = 0
        for lib in roots:
            if lib == FULL:
                set_stack(lib)
                lean = ["lean", "-j1", "-s3145728", "-DwarningAsError=true"]
            for name, path in modules.items():
                if name.split(".")[0] != lib:
                    continue
                i += 1
                dest = Path(tmp) / path.with_suffix(".olean")
                timed(f"[{i:02d}/{len(modules)}] {name}", *lean, str(path), "-o", str(dest))
                require(dest.is_file(), f"missing object for {name}")
            reports += audit(lean, lib)
            if lib == CORE:
                timed("Testing rejection of damaged inputs", sys.executable,
                      "tools/reject_invalid.py")
            else:
                timed("Testing upper triangle and diagonal", sys.executable,
                      "tools/reject_invalid.py", "--matrices-only")
            if args.replay:
                replay(lib, modules)
    if sys.platform.startswith("linux"):
        peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024
        print(f"Maximum child RSS  {peak:.1f} MiB")
    print(f"PASS  {len(modules)} modules, {reports} axiom checks, 5 Ramsey bounds, "
          f"{time.monotonic()-start:.2f} s")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        raise SystemExit(f"FAIL  {error}") from error
