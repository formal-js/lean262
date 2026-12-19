"""Compile the Unicode 18 data for default case conversion into Lean tables.

The input files are byte-for-byte copies of
https://www.unicode.org/Public/18.0.0/ucd/{UnicodeData,SpecialCasing,DerivedCoreProperties}.txt
The rule for Final_Sigma is implemented in Runtime/CaseMapping.lean.
"""
from pathlib import Path
import argparse
import hashlib
from module_convert import module_text

root = Path(__file__).resolve().parents[1]
spec = root / "spec"
out = root / "Ecma262/Grammar/CaseMapping.lean"


def data(filename, manifest):
    data = (spec / filename).read_bytes()
    hashes = dict(line.split()[::-1] for line in (spec / manifest).read_text().splitlines())
    if hashlib.sha256(data).hexdigest() != hashes[filename]:
        raise SystemExit(f"hash mismatch for {filename}")
    for raw in data.decode("utf-8").splitlines():
        text = raw.partition("#")[0].strip()
        if text:
            yield [field.strip() for field in text.split(";")]


def cp(text):
    n = int(text, 16)
    if not 0 <= n <= 0x10FFFF or 0xD800 <= n <= 0xDFFF:
        raise ValueError(f"not a scalar value: {text}")
    return n


def mappings():
    lower, upper = {}, {}
    for row in data("UnicodeData.txt", "CaseSHA256SUMS"):
        if len(row) != 15:
            raise ValueError(row)
        for field, mapping in [(12, upper), (13, lower)]:
            if row[field]:
                source = cp(row[0])
                if source in mapping or row[1].endswith(("First>", "Last>")):
                    raise ValueError(f"unexpected range or repeated mapping for {row[0]}")
                mapping[source] = [cp(row[field])]
    special, finals = set(), []
    for row in data("SpecialCasing.txt", "CaseSHA256SUMS"):
        if len(row) not in (5, 6) or row[-1]:
            raise ValueError(row)
        source = cp(row[0])
        lo, up = [list(map(cp, row[field].split())) for field in (1, 3)]
        condition = row[4].split()
        if not condition:
            if source in special:
                raise ValueError(f"repeated unconditional entry {row}")
            special.add(source)
            lower[source], upper[source] = lo, up
        elif condition == ["Final_Sigma"]:
            finals.append((source, lo, up))
        elif condition[0] not in ("lt", "tr", "az"):
            raise ValueError(f"unhandled case condition {row}")
    if finals != [(0x03A3, [0x03C2], [0x03A3])]:
        raise ValueError(f"unexpected contextual mappings: {finals}")
    lower, upper = (sorted((k, v) for k, v in m.items() if [k] != v) for m in (lower, upper))
    if (len(lower), len(upper), len(special)) != (1508, 1601, 104):
        raise ValueError("unexpected Unicode 18 mapping counts")
    return lower, upper, finals[0]


def properties():
    tables = {"Cased": [], "Case_Ignorable": []}
    for row in data("DerivedCoreProperties.txt", "SHA256SUMS"):
        if row[1] in tables:
            bounds = row[0].split("..")
            start, end = cp(bounds[0]), cp(bounds[-1])
            table = tables[row[1]]
            if start > end or (table and start <= table[-1][1]):
                raise ValueError(f"unordered or overlapping range {row}")
            table.append((start, end))
    for prop, size in [("Cased", 4797), ("Case_Ignorable", 2890)]:
        if sum(b + 1 - a for a, b in tables[prop]) != size:
            raise ValueError(f"unexpected Unicode 18 {prop} count")
    return tables


def emit_table(lines, identifier, entries, mapping):
    # The range tests partition the input space at the first key in each
    # right subtree. Each leaf is searched for an actual hit, including
    # the interval's upper bound for binary properties.
    value_type = "List CodePoint" if mapping else "Nat"
    blocks = []
    for i in range(0, len(entries), 32):
        name = f"{identifier}_{i}"
        blocks.append((entries[i][0], name))
        lines.append(f"private def {name} : List (Nat × {value_type}) :=")
        literals = [f"({k},{v})" for k, v in entries[i:i+32]]
        lines.append("  [" + ",\n   ".join(", ".join(literals[j:j+6])
                                           for j in range(0, len(literals), 6)) + "]")
    def branch(bs, indent):
        if len(bs) == 1:
            return indent + bs[0][1]
        mid = len(bs) // 2
        return (f"{indent}if n < {bs[mid][0]} then\n" + branch(bs[:mid], indent + "  ")
                + f"\n{indent}else\n" + branch(bs[mid:], indent + "  "))
    lines.append(f"private def {identifier}Block (n : Nat) : List (Nat × {value_type}) :=")
    lines.append(branch(blocks, "  "))
    if mapping:
        lines.append(f"def {identifier} (p : CodePoint) : List CodePoint :=")
        lines.append(f"  (({identifier}Block p.val).lookup p.val).getD [p]")
    else:
        lines.append(f"def {identifier} (p : CodePoint) : Bool :=")
        lines.append(f"  ({identifier}Block p.val).any fun (a,b) => decide (a ≤ p.val ∧ p.val ≤ b)")
    lines.append("")


def generate():
    lower, upper, (sigma, final_lower, _) = mappings()
    props = properties()
    lines = [
        "-- Generated by tools/case_mapping.py from the Unicode 18.0.0 UCD.",
        "-- See spec/UNICODE-LICENSE.txt and spec/CaseSHA256SUMS.",
        "import Ecma262.Text", "", "namespace Ecma262.Grammar.CaseMapping", "",
        f"def capitalSigma : CodePoint := {sigma}",
        f"def finalSigma : List CodePoint := {final_lower}", "",
    ]
    emit_table(lines, "lower", lower, True)
    emit_table(lines, "upper", upper, True)
    emit_table(lines, "cased", props["Cased"], False)
    emit_table(lines, "caseIgnorable", props["Case_Ignorable"], False)
    lines.append("end Ecma262.Grammar.CaseMapping")
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    text = module_text(generate())
    if args.check:
        if out.read_text() != text:
            raise SystemExit(f"outdated {out}")
    else:
        out.write_text(text)
    print("Unicode 18 default case mappings and casing context properties checked")
