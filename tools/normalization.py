"""Translate pinned Unicode 18.0.0 decomposition, composition and CCC data.

Sources under https://www.unicode.org/Public/18.0.0/ucd/ are UnicodeData.txt,
DerivedNormalizationProps.txt and NormalizationTest.txt. No host normalization
or Unicode library is used. The conformance vectors are only read by --test.
"""
import argparse
import hashlib
from pathlib import Path
import subprocess
from module_convert import module_text

ROOT = Path(__file__).resolve().parents[1]
SPEC = ROOT / "spec"
OUT = ROOT / "Ecma262/Grammar/Normalization.lean"


def data(name):
    manifest = "CaseSHA256SUMS" if name == "UnicodeData.txt" else "NormalizationSHA256SUMS"
    hashes = dict(line.split()[::-1] for line in (SPEC / manifest).read_text().splitlines())
    blob = (SPEC / name).read_bytes()
    if hashlib.sha256(blob).hexdigest() != hashes[name]:
        raise SystemExit(f"hash mismatch for {name}")
    for raw in blob.decode("utf-8").splitlines():
        text = raw.partition("#")[0].strip()
        if text:
            yield [field.strip() for field in text.split(";")]


def cp(text):
    n = int(text, 16)
    if not 0 <= n <= 0x10ffff:
        raise ValueError(f"invalid code point {text}")
    return n


def unicode_data():
    mappings, classes, assigned = {}, {}, set()
    pending = None
    for row in data("UnicodeData.txt"):
        if len(row) != 15:
            raise ValueError(row)
        source, ccc, mapping = cp(row[0]), int(row[3]), row[5].split()
        if row[1].endswith(", First>"):
            if pending or ccc or mapping:
                raise ValueError(row)
            pending = (source, row[1].removesuffix(", First>"))
        elif row[1].endswith(", Last>"):
            first, name = pending
            if name != row[1].removesuffix(", Last>") or ccc or mapping or first >= source:
                raise ValueError(row)
            assigned.update(range(first, source + 1))
            pending = None
        else:
            if pending or source in assigned:
                raise ValueError(row)
            assigned.add(source)
        if ccc:
            classes[source] = ccc
        if mapping:
            compatibility = mapping[0].startswith("<")
            targets = list(map(cp, mapping[1:] if compatibility else mapping))
            if not targets or 0xac00 <= source < 0xd7a4:
                raise ValueError(row)
            mappings[source] = (compatibility, targets)
    if pending or len(classes) != 1002 or len(mappings) != 5982:
        raise ValueError("unexpected Unicode 18 combining classes or decompositions")
    return mappings, classes, assigned


def composition_pairs(mappings, classes):
    excluded = set()
    for row in data("DerivedNormalizationProps.txt"):
        if row[1] == "Full_Composition_Exclusion":
            bounds = row[0].split("..")
            excluded.update(range(cp(bounds[0]), cp(bounds[-1]) + 1))
    pairs = {}
    for composite, (compatibility, parts) in mappings.items():
        if compatibility or composite in excluded:
            continue
        first, second = parts
        if first in classes or composite in classes:
            raise ValueError(f"non-starter primary composite {composite}")
        key = first * 0x110000 + second
        if key in pairs:
            raise ValueError(f"duplicate primary composite {composite}")
        pairs[key] = composite
    if len(excluded) != 1120 or len(pairs) != 961:
        raise ValueError("unexpected Unicode 18 composition table")
    return pairs


def emit(lines, name, value_type, entries):
    """Generate a balanced partition of the key space over sorted blocks."""
    xs = sorted(entries.items())
    blocks = []
    for i in range(0, len(xs), 32):
        identifier = f"{name}_{i}"
        blocks.append((xs[i][0], identifier))
        lines.append(f"private def {identifier} : List (Nat × {value_type}) :=")
        width = 1 if value_type == "Mapping" else 6
        literals = [f"({k},{v})" for k, v in xs[i:i+32]]
        lines.append("  [" + ",\n   ".join(", ".join(literals[j:j+width])
                                            for j in range(0, len(literals), width)) + "]")

    def branch(bs, indent):
        if len(bs) == 1:
            return indent + bs[0][1]
        mid = len(bs) // 2
        return (f"{indent}if n < {bs[mid][0]} then\n" + branch(bs[:mid], indent + "  ")
                + f"\n{indent}else\n" + branch(bs[mid:], indent + "  "))

    lines.append(f"def {name}Block (n : Nat) : List (Nat × {value_type}) :=")
    lines.append(branch(blocks, "  "))
    lines.append("")


def generate(mappings, classes):
    # Preserve every direct mapping and its compatibility tag in a finite
    # tree. Lean selects the relevant edges recursively for each form.
    def tree(p, path=()):
        if p in path:
            raise ValueError(f"cyclic decomposition at {p}")
        if p not in mappings:
            return f".point {p}"
        compat, parts = mappings[p]
        children = ", ".join(tree(q, path + (p,)) for q in parts)
        tag = "true" if compat else "false"
        return f".mapped {p} {tag} [{children}]"

    lines = [
        "-- Generated by tools/normalization.py from Unicode 18.0.0.",
        "-- See spec/UNICODE-LICENSE.txt, spec/CaseSHA256SUMS and spec/NormalizationSHA256SUMS.",
        "import Ecma262.Text", "", "namespace Ecma262.Grammar.Normalization", "",
        "inductive Mapping where",
        "  | point (p : CodePoint)",
        "  | mapped (p : CodePoint) (compatibility : Bool) (parts : List Mapping)", "",
    ]
    emit(lines, "decomposition", "Mapping", {p: tree(p) for p in mappings})
    lines.append("def decomposition (p : CodePoint) : Mapping :=")
    lines.append("  ((decompositionBlock p.val).lookup p.val).getD (.point p)\n")
    emit(lines, "ccc", "Nat", classes)
    lines.append("def ccc (p : CodePoint) : Nat := ((cccBlock p.val).lookup p.val).getD 0\n")
    emit(lines, "composition", "CodePoint", composition_pairs(mappings, classes))
    lines.append("def composition (a b : CodePoint) : Option CodePoint :=")
    lines.append("  let k := a.val * 1114112 + b.val")
    lines.append("  (compositionBlock k).lookup k\n")
    lines.append("end Ecma262.Grammar.Normalization")
    return "\n".join(lines) + "\n"


def test(assigned):
    part = None
    part1 = set()
    vectors = []
    for row in data("NormalizationTest.txt"):
        if row[0].startswith("@Part"):
            part = row[0]
            continue
        if len(row) != 6 or row[-1]:
            raise ValueError(row)
        columns = [list(map(cp, field.split())) for field in row[:5]]
        if part == "@Part1":
            source, = columns[0]
            part1.add(source)
        vectors.append(";".join(" ".join(map(str, xs)) for xs in columns))
    if len(vectors) != 20171 or len(part1) != 17154:
        raise ValueError("unexpected Unicode 18 conformance suite")
    # Test unchanged singletons for all assigned code points outside Part 1.
    ranges = []
    for p in sorted(assigned - part1):
        if ranges and ranges[-1][1] == p:
            ranges[-1][1] += 1
        else:
            ranges.append([p, p + 1])
    vectors.extend(f"{a};{b}" for a, b in ranges)
    subprocess.run(["lake", "env", "lean", "--run", "tools/CheckNormalization.lean"],
                   cwd=ROOT, input="\n".join(vectors) + "\n", text=True, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--test", action="store_true")
    args = parser.parse_args()
    mapping, ccc, assigned = unicode_data()
    lean = module_text(generate(mapping, ccc))
    if args.check or args.test:
        if OUT.read_text() != lean:
            raise SystemExit(f"outdated {OUT}")
    else:
        OUT.write_text(lean)
    print("Unicode 18 decomposition, combining class and composition tables checked", flush=True)
    if args.test:
        test(assigned)
