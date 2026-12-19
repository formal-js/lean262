"""Check the name columns of the pinned well-known intrinsics table."""
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
spec = (root / 'spec/spec.html').read_text()
lean = (root / 'Ecma262/Runtime/Intrinsic.lean').read_text()
table = spec.split('id="table-well-known-intrinsic-objects"', 1)[1].split('</emu-table>', 1)[0]
rows = re.findall(r'<td>\s*%([^%]+)%\s*</td>\s*<td>(.*?)</td>', table, re.S)
assert len(rows) == table.count('<tr>') - 1 and rows
names = [name for name, _ in rows]
visible = [name for name, cell in rows if cell.strip()]
assert all(cell.strip() == f'*"{name}"*' for name, cell in rows if cell.strip())
labels = re.findall(r'^  \| \.(\w+) => "(\w+)"$', lean, re.M)
assert labels == [(n, n) for n in names], 'Intrinsic.name does not match the spec table'

def members(group):
    text = lean.split('def ' + group + ' : List Intrinsic := [', 1)[1].split(']', 1)[0]
    return re.findall(r'\.(\w+)', text)

assert members('all') == names
assert sorted(members('functions') + members('constructors') + members('others')) == sorted(visible)
print(f'{len(rows)} intrinsic names and {len(visible)} global names matched the spec table')
