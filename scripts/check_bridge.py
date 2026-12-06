"""Check the pinned definitions and the Lean compiler's bridge audit output."""
import hashlib
import pathlib
import re
import sys

source = pathlib.Path("lean/Hofstadter423_Bridge.lean").read_text(encoding="utf-8")
log = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8")
# SHA-256 of each declaration from FormalConjectures/ErdosProblems/423.lean
# at 35e92bf1e2652d59a6f1a104cff7b81d001a6bc8, ending before the blank line.
upstream = {
    "IsConsecutiveBlockSum": "06105bf48787d0e4ea191636a944babd544dd2f56850b884a1927517c15b7472",
    "IsHofstadterSeq": "96adba41f5f0f3a557ff328bd34f7007bf35110e78cc6e77f03528c0aa469388",
}
for name, digest in upstream.items():
    decl = re.search(rf"^def {name}\b.*?(?=\n\n)", source, re.MULTILINE | re.DOTALL)
    if decl is None or hashlib.sha256(decl[0].encode()).hexdigest() != digest:
        sys.exit(f"Official declaration mismatch: {name}")

expected = {f"Erdos423.{name}" for name in upstream}
expected.update("Hofstadter423." + name for name in (
    "shift", "prefixSum", "TangBound", "block_iff_prefix", "standard_iff_greedy",
    "greedy_prefix_unique", "standard_exists", "standard_unique_pos",
    "standard_exists_unique_with_zero", "greedy_exists_unique", "tang_to_globalPower", "standard_upper_bound",
))
allowed = {"propext", "Classical.choice", "Quot.sound"}
seen = set()
for match in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log):
    name, raw = match.groups()
    axioms = {ax.strip() for ax in (raw or "").split(",") if ax.strip()}
    if axioms - allowed:
        sys.exit(f"Unexpected axioms for {name}: {sorted(axioms - allowed)}")
    seen.add(name)
if expected - seen:
    sys.exit(f"Missing bridge reports: {sorted(expected - seen)}")
if "sorryAx" in log or "declaration uses 'sorry'" in log:
    sys.exit("Admitted declaration in bridge log")
if "HOFSTADTER STANDARD BRIDGE - END" not in log:
    sys.exit("Missing bridge end marker")
print(f"PASS: both upstream definitions match and all {len(expected)} bridge declarations passed.")
