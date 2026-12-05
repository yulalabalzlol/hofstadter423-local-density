import pathlib
import re
import sys
source = pathlib.Path('lean/Hofstadter423_V9_WindowRepair.lean').read_text(encoding='utf-8')
log = pathlib.Path(sys.argv[1]).read_text(encoding='utf-8')
expected = set(re.findall(r'^#print axioms (\w+)\s*$', source, re.M))
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
reports = {}
for name, axioms in re.findall(r"'Hofstadter423\.(\w+)' depends on axioms:\s*\[([^\]]*)\]", log):
    reports[name] = {a.strip() for a in axioms.split(',') if a.strip()}
for name in re.findall(r"'Hofstadter423\.(\w+)' does not depend on any axioms", log):
    reports[name] = set()
missing = expected - reports.keys()
unexpected = {name: sorted(ax - allowed) for name, ax in reports.items() if ax - allowed}
if len(expected) != 40 or missing or unexpected:
    sys.exit(f'AUDIT FAILED: expected={len(expected)}, missing={sorted(missing)}, unexpected={unexpected}')
if 'HOFSTADTER V9 WINDOW REPAIR - END' not in log:
    sys.exit('AUDIT FAILED: missing end marker')
if 'sorryAx' in log or "declaration uses 'sorry'" in log:
    sys.exit('AUDIT FAILED: sorry detected')
print(f'PASS: all {len(expected)} explicit axiom reports use only allowed foundational axioms.')
