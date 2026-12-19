"""Emit ECMA-262 simple and common folds from the pinned Unicode 18.0.0 UCD.

The input is https://www.unicode.org/Public/18.0.0/ucd/CaseFolding.txt.
"""
from pathlib import Path
import argparse
import hashlib
from module_convert import module_text

root = Path(__file__).resolve().parents[1]
source = root / "spec/CaseFolding.txt"
out = root / "Ecma262/RegExp/CharSet/Folding.lean"


def point(text):
    n = int(text, 16)
    if not 0 <= n <= 0x10FFFF or 0xD800 <= n <= 0xDFFF:
        raise ValueError(text)
    return n


def read_folds():
    data = source.read_bytes()
    if hashlib.sha256(data).hexdigest() != "a004797658a457bec4dc11683e39f69249ea3b595b752dbea6721c4c9f587b0d":
        raise ValueError("unexpected CaseFolding.txt digest")
    result = {}
    for line in data.decode("utf-8").splitlines():
        record = line.partition("#")[0].strip()
        if not record:
            continue
        code, status, mapping, suffix = [s.strip() for s in record.split(";")]
        if suffix or status not in ("C", "S", "F", "T"):
            raise ValueError(line)
        if status in ("C", "S"):
            n = point(code)
            if n in result or len(mapping.split()) != 1:
                raise ValueError(line)
            result[n] = point(mapping)
    if any(result.get(dst, dst) != dst for dst in result.values()):
        raise ValueError("simple folding does not map to fixed points")
    return sorted(result.items())


def generate(entries):
    lines = [
        "-- Generated from Unicode 18.0.0 by tools/regexp_casefold.py.",
        "-- See spec/CaseFolding.txt and spec/UNICODE-LICENSE.txt.",
        "import Ecma262.Text", "", "namespace Ecma262.RegExp", "",
    ]
    blocks = []
    for i in range(0, len(entries), 32):
        name = f"fold_{i}"
        blocks.append((entries[i][0], name))
        pairs = [f"({k},{v})" for k, v in entries[i:i+32]]
        lines.append(f"private def {name} : List (Nat × CodePoint) :=")
        lines.append("  [" + ",\n   ".join(", ".join(pairs[j:j+6])
                                           for j in range(0, len(pairs), 6)) + "]")

    def branch(bs, indent):
        if len(bs) == 1:
            return indent + bs[0][1]
        mid = len(bs) // 2
        return (f"{indent}if n < {bs[mid][0]} then\n" + branch(bs[:mid], indent + "  ")
                + f"\n{indent}else\n" + branch(bs[mid:], indent + "  "))

    lines += ["private def foldBlock (n : Nat) : List (Nat × CodePoint) :=",
              branch(blocks, "  "), "",
              "/-- CaseFolding.txt entries with status C or S. -/",
              "def simpleCaseFolding (c : CodePoint) : CodePoint :=",
              "  ((foldBlock c.val).lookup c.val).getD c",
              "", "end Ecma262.RegExp"]
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    entries = read_folds()
    rendered = module_text(generate(entries))
    if args.check:
        if out.read_text() != rendered:
            raise SystemExit(f"outdated {out}")
    else:
        out.write_text(rendered)
    print(f"Unicode 18 simple case folding checked ({len(entries)} mappings)")
