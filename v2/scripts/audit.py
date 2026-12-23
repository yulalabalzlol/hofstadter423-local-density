"""Fail closed on missing declarations, unexpected axioms or Lean diagnostics."""
import re
import sys
from pathlib import Path
src = Path('Hofstadter423_v2.lean').read_text()
names = re.findall(r'^#print axioms ([\w.]+)$', src, re.M)
expected = {'Hof423.' + n for n in names}
if len(names) != 30 or len(expected) != 30 or not {'Hof423.hof_growth', 'Hof423.hof_local', 'Hof423.restrictedMoment'} <= expected:
    sys.exit('Unexpected audit inventory')
if re.search(r'\b(sorry|admit|sorryAx|axiom|native_decide|unsafe)\b', src):
    sys.exit('Review prohibited source tokens')
log = Path(sys.argv[1]).read_text()
if re.search(r'sorryAx|error:|warning:', log):
    sys.exit('Compiler diagnostic or placeholder found')
seen = set()
for name, raw in re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", log, re.M):
    extras = set(raw.split(', ')) - {'propext','Classical.choice','Quot.sound'}
    if extras or name in seen:
        sys.exit(f'Unexpected dependencies or duplicate report for {name} {extras}')
    seen.add(name)
if seen != expected:
    sys.exit(f'Audit mismatch {seen ^ expected}')
print(f'PASS. Checked axiom lists for {len(seen)} declarations.')
