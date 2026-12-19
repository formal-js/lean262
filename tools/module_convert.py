"""Convert Lean files of this repository to the module system.

Every converted file starts with `module`, re-exports all of its imports with
`public import`, and wraps its contents in `@[expose] public section`. Thus
definitions keep their bodies for importers while theorem proofs stay in the
private olean. Usage: module_convert.py MODULE... (or --all, --level A B).
"""
import re, subprocess, sys
from pathlib import Path

root = Path(__file__).resolve().parents[1]
SECTION = '@[expose] public section'
# Exposed public definitions may refer to `private` definitions and instances
# of the same file. Exporting these private declarations, as before the
# conversion, keeps their names, and private definitions keep their bodies.
# The library is elaborated synchronously (see lakefile.toml), where theorem
# bodies never export private declarations, including a private theorem itself.
# A theorem that an exposed definition uses as a proof is therefore public.
PRIVATE_OPTS = ['set_option backward.privateInPublic true',
                'set_option backward.privateInPublic.warn false']
PRIVATE_DECL = re.compile(r'^[ \t]*(@\[[^\]]*\][ \t\n]*)?private[ \t]', re.M)

def header_opts(text):
    return PRIVATE_OPTS if PRIVATE_DECL.search(text) else []

def tracked():
    out = subprocess.check_output(['git', 'ls-files', 'Ecma262', 'Ecma262.lean'], cwd=root, text=True)
    return [f for f in out.split() if f.endswith('.lean')]

def module_name(path):
    return path[:-5].replace('/', '.')

def graph():
    mods = {}
    for f in tracked():
        imps = re.findall(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)', (root / f).read_text(), re.M)
        mods[module_name(f)] = [i for i in imps if i.startswith('Ecma262')]
    return mods

def depths(mods):
    sys.setrecursionlimit(100000)
    depth = {}
    def d(m):
        if m not in depth:
            depth[m] = 1 + max((d(i) for i in mods[m]), default=-1)
        return depth[m]
    for m in mods:
        d(m)
    return depth

def is_module(text):
    return re.match(r'(\s|--[^\n]*\n|/-(?!-?!)[\s\S]*?-/)*module\b', text) is not None

def module_text(text):
    """Return `text` as a module. Generators pass their output through this."""
    lines = text.split('\n')
    if is_module(text):
        opts = [o for o in header_opts(text) if o not in lines]
        if not opts or SECTION not in lines:
            return text
        i = lines.index(SECTION)
        return '\n'.join(lines[:i] + opts + lines[i:])
    # The header consists of blank lines, line comments and imports.
    last_import = -1
    for i, line in enumerate(lines):
        s = line.strip()
        if s.startswith('import '):
            last_import = i
        elif not (s == '' or s.startswith('--')):
            break
    head = ['module', '']
    for line in lines[:last_import + 1]:
        if line.strip().startswith('import '):
            line = re.sub(r'^(\s*)import\s', r'\1public import ', line)
        head.append(line)
    if last_import >= 0:
        head.append('')
    head += header_opts(text) + [SECTION, '']
    rest = lines[last_import + 1:]
    while rest and rest[0].strip() == '':
        rest = rest[1:]
    return '\n'.join(head + rest)

def convert(path):
    text = path.read_text()
    new = module_text(text)
    if new == text:
        return False
    path.write_text(new)
    return True

def main(args):
    mods = graph()
    if args[:1] == ['--all']:
        targets = list(mods)
    elif args[:1] == ['--level']:
        depth = depths(mods)
        lo, hi = int(args[1]), int(args[2])
        targets = [m for m in mods if lo <= depth[m] <= hi]
    else:
        targets = args
    changed = [m for m in targets if convert(root / (m.replace('.', '/') + '.lean'))]
    print('\n'.join(changed))

if __name__ == '__main__':
    main(sys.argv[1:])
