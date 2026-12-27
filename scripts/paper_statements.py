"""Export the Lean signatures used in the manuscript statement ledger."""
import hashlib
import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FORM = ROOT / "formalization"
COVERAGE = FORM / "coverage.json"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    report = json.loads((ROOT / "release/verification.json").read_text(encoding="utf-8"))
    for name, sha in report["modules"].items():
        if digest(ROOT.joinpath(*name.split(".")).with_suffix(".lean")) != sha:
            raise ValueError(f"Rerun verify.py after changing {name}")
    rows = json.loads(COVERAGE.read_text(encoding="utf-8"))
    tex = (ROOT / "source/main.tex").read_text(encoding="utf-8-sig").splitlines()
    queries = list(dict.fromkeys(p["name"] for row in rows for p in row["declarations"]))
    src = ["import DiskDet", "set_option format.width 102", "set_option pp.universes false"]
    for n in queries:
        src.extend([f'#eval IO.println "SIGNATURE {n}"', f"#check {n}"])
    run = subprocess.run(["lean", "-j3", "-DwarningAsError=true", "--stdin"], cwd=ROOT,
                         encoding="utf-8", input="\n".join(src) + "\n",
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if run.returncode:
        raise ValueError("\n".join(x for x in run.stdout.splitlines() if "error" in x) or run.stdout[-1500:])
    pairs = re.split(r"^SIGNATURE (\S+)\n", run.stdout, flags=re.M)
    if pairs[0].strip() or pairs[1::2] != queries or not all(s.strip() for s in pairs[2::2]):
        raise ValueError("Unexpected Lean signature output")
    sig = dict(zip(queries, pairs[2::2]))
    lines = ["# The manuscript statements in Lean", "",
             f"Lean printed {len(queries)} distinct signatures for the {len(rows)} rows of the "
             "[coverage table](PAPER_COVERAGE.md). Each heading links to the corresponding statement in the accompanying paper. "
             "Several results use more than one theorem or a named predicate. The linked source files in the table give the definitions.", "",
             f"Project source digest `{report['source_digest']}`. Generated with [paper_statements.py](../scripts/paper_statements.py).", ""]
    for row in rows:
        label, line, topic = row["label"], row["line"], row["topic"]
        env = "inputtheorem" if label.startswith("Input") else label.split()[0].lower()
        if not tex[int(line)-1].strip().startswith("\\begin{" + env + "}"):
            raise ValueError(f"Review statement link for {label}")
        lines.extend([f"## [{label}](../source/main.tex#L{line}) · {topic}", ""])
        for p in row["declarations"]:
            lines.extend(["```lean", sig[p["name"]].strip(), "```", ""])
    (FORM / "STATEMENTS.md").write_text("\n".join(lines), encoding="utf-8", newline="\n")
    print(f"Checked {len(rows)} paper links and {len(sig)} Lean signatures.")


if __name__ == "__main__":
    main()
