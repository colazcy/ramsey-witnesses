#!/usr/bin/env python3
"""Generate ordinary two-colour Ramsey witnesses from small ordered bases.

The base data are from P. Vachharajani's 21-label lifts. The additional
vertices over independent base points and their matching are new here.
No third-party modules or downloads are needed for a rebuild.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
INPUT = ROOT / "results" / "capped_lifts"
OUT = ROOT / ".build" / "reconstructed"
SIZES = {16: 46, 17: 52, 18: 60, 20: 73, 21: 81}


def graph6(rows: list[bytes]) -> bytes:
    n = len(rows)
    if not 63 <= n <= 258047:
        raise ValueError("expected a medium-size graph6 header")
    data = bytearray([126, 63+(n >> 12), 63+((n >> 6) & 63), 63+(n & 63)])
    accumulator = width = 0
    for j, row in enumerate(rows):
        for digit in row[:j]:
            accumulator = (accumulator << 1) | (digit - 48)
            width += 1
            if width == 6:
                data.append(accumulator+63)
                accumulator = width = 0
    if width:
        data.append(63+(accumulator << (6-width)))
    return bytes(data) + b"\n"


def plain_lift(base: list[str]) -> list[bytes]:
    # Difference sets for the ordered chain, in the original Z/21 numbering.
    units = (1,2,4,5,8,10,11,13,16,17,19,20)
    delta = (3,6,7,12,14)
    blocks = [[bytes(48+int((y-x) % 21 in d) for y in range(21)) for x in range(21)]
              for d in (units, delta, tuple(21-j for j in delta), range(21))]
    return [b"".join(blocks[0 if u == v else 3 if c == "1" else 1 if u < v else 2][x]
                     for v,c in enumerate(row)) for u,row in enumerate(base) for x in range(21)]


def public_seed(t: int, directory: Path) -> dict:
    size = SIZES[t]
    stem = f"R8_{t}_n{21*size}"
    raw = (directory / (stem + ".g6")).read_bytes()
    data = [c-63 for c in raw.strip()]

    def bit(i: int, j: int) -> str:
        if i == j:
            return "0"
        if i > j:
            i, j = j, i
        index = j*(j-1)//2+i
        return str((data[4+index//6] >> (5-index%6)) & 1)

    base = ["".join(bit(i*21,j*21) for j in range(size)) for i in range(size)]
    if graph6(plain_lift(base)).strip() != raw.strip():
        raise ValueError("the downloaded graph does not match the expected lift")
    return {"base": base, "source_file": "graphs/" + stem + ".g6",
            "source_sha256": hashlib.sha256(raw).hexdigest()}


def find_set(base: list[str], size: int) -> list[int]:
    masks = [int(row[::-1],2) for row in base]

    def extend(candidates: int, need: int) -> list[int] | None:
        if need == 0:
            return []
        while candidates.bit_count() >= need:
            bit = candidates & -candidates
            candidates ^= bit
            i = bit.bit_length() - 1
            rest = extend(candidates & ~masks[i], need-1)
            if rest is not None:
                return [i] + rest
        return None

    result = extend((1 << len(base))-1,size)
    if result is None:
        raise ValueError("the required independent set does not exist")
    return result


def construct(record: dict, t: int) -> tuple[dict,list[bytes]]:
    base = record["base"]
    centres = find_set(base,t-6)
    seed = plain_lift(base)
    n0 = len(seed)
    caps = [b"".join((b"1" if c == "1" or u == centre else b"0")*21
                     for u,c in enumerate(base[centre])) for centre in centres]
    rows = [row + bytes(cap[i] for cap in caps) for i,row in enumerate(seed)]
    for i,cap in enumerate(caps):
        rows.append(cap + bytes(48+int((i^1) == j) for j in range(len(caps))))
    meta = dict(record, s=8, t=t, centres=centres, old_order=n0, order=len(rows),
                edges=sum(r.count(b"1") for r in rows)//2)
    return meta,rows


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--from-graph6", type=Path, help="import public .g6 sources once")
    parser.add_argument("--dest", type=Path, default=OUT,
                        help="output directory (default: .build/reconstructed)")
    parser.add_argument("t", nargs="*", type=int, help="default: 16 17 18 20 21")
    args = parser.parse_args()
    if any(t not in SIZES for t in args.t):
        parser.error("this release covers t = 16, 17, 18, 20, 21")
    for t in args.t or SIZES:
        dest = args.dest / f"r8_{t}"
        info = json.loads((INPUT / f"r8_{t}" / "recipe.json").read_text())
        if args.from_graph6:
            seed = public_seed(t,args.from_graph6)
            if seed["source_sha256"] != info["source_sha256"]:
                raise ValueError(f"r8_{t}: source graph6 checksum mismatch")
        else:
            seed = {k:info[k] for k in ("base","source_file","source_sha256")}
        meta,rows = construct(seed,t)
        dest.mkdir(parents=True,exist_ok=True)
        (dest / "recipe.json").write_text(json.dumps(meta,indent=2)+"\n")
        (dest / "witness.matrix").write_bytes(b"\n".join(rows)+b"\n")
        (dest / "witness.g6").write_bytes(graph6(rows))
        print(f"t={t}  order={len(rows)}  centres={meta['centres']}",flush=True)


if __name__ == "__main__":
    main()
