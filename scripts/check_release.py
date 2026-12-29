"""Check the release files and the statement ledger without invoking Lean or TeX."""
from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import verify
from build_paper import inputs as paper_inputs

FORM = ROOT / "formalization"
RELEASE = ROOT / "release"
CHECKSUMS = RELEASE / "SHA256SUMS"


def require(test, message):
    if not test:
        raise ValueError(message)


def read(path):
    return path.read_text(encoding="utf-8-sig")


def load(path):
    return json.loads(read(path))


def digest(path):
    return verify.sha(path.read_bytes())


def managed_files():
    """The top-level README can be edited to add a citation without refreezing the release."""
    roots = [".github", "DiskDet", "formalization", "paper", "release", "scripts", "source"]
    files = [ROOT / s for s in (".gitattributes", ".gitignore", "CONTRIBUTING.md",
             "DiskDet.lean", "LICENSE", "NOTICE.md", "PROOF_POLICY.md", "lake-manifest.json",
             "lakefile.lean", "lean-toolchain", "verify.py")]
    for name in roots:
        for p in (ROOT / name).rglob("*"):
            if "__pycache__" in p.parts or p == CHECKSUMS:
                continue
            require(not p.is_symlink(), f"Symlink in release tree: {p}")
            if p.is_file():
                files.append(p)
    for p in files:
        require(p.is_file() and not p.is_symlink(), f"Missing or linked file: {p}")
    return sorted(files, key=lambda p: p.relative_to(ROOT).as_posix())


def checksums(files):
    return "".join(f"{digest(p)}  {p.relative_to(ROOT).as_posix()}\n" for p in files).encode()


def check_links(files):
    count = 0
    for doc in [ROOT / "README.md", *(p for p in files if p.suffix == ".md")]:
        for rel in re.findall(r"\]\(([^)\n]+)\)", read(doc)):
            if rel.startswith(("http://", "https://", "mailto:", "#")):
                continue
            path, _, anchor = rel.partition("#")
            target = (doc.parent / path).resolve()
            require(target.is_relative_to(ROOT) and (target.exists() or target == CHECKSUMS),
                    f"Broken link in {doc.name}: {rel}")
            if anchor.startswith("L"):
                require(anchor[1:].isdigit() and 1 <= int(anchor[1:]) <= len(read(target).splitlines()),
                        f"Bad line number in {doc.name}: {rel}")
            count += 1
    return count


def check_project(report):
    modules = verify.sources()
    hashed = verify.proof_files(modules)
    require(hashed == report["modules"], "Lean sources differ from the recorded release")
    require(verify.sha(json.dumps(hashed, sort_keys=True).encode()) == report["source_digest"],
            "Project digest mismatch")
    require(verify.audit_inputs() == report["audit_inputs"], "Changed verification inputs")
    require(read(ROOT / "lean-toolchain").strip() == report["toolchain"] == "leanprover/lean4:v4.24.0"
            and verify.LEAN_COMMIT == report["lean_commit"], "Toolchain mismatch")
    manifest = load(ROOT / "lake-manifest.json")
    pins = {p["name"]: p["rev"] for p in manifest["packages"]}
    require(pins == report["dependency_revisions"] and pins["mathlib"] == verify.PIN
            and verify.PIN in read(ROOT / "lakefile.lean"), "Dependency pins disagree")
    graph = verify.import_graph(modules)
    require(graph == load(RELEASE / "import-graph.json"), "Import graph mismatch")
    todo, seen = ["DiskDet"], set()
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo.extend(graph[name])
    require(seen == set(modules), "Unreachable proof modules")
    return modules


def check_inventory(report, modules):
    public = load(RELEASE / "theorem-source-index.json")
    locations = verify.location_map(modules)
    names, axioms, theorem_modules, indexed = set(), set(), set(), set()
    kinds = Counter()
    for row in verify.read_rows(RELEASE / "kernel-types.json.gz"):
        name, mod, kind = row["name"], row["module"], row["kind"]
        require(name not in names and mod in modules and kind != "axiom" and not row["unsafe"],
                f"Duplicate or invalid declaration: {name}")
        require(row["axioms"] == sorted(set(row["axioms"])) and set(row["axioms"]) <= verify.ALLOWED,
                f"Unexpected axioms for {name}")
        require(verify.type_digest(row["type_expression"]) == row["type_sha256"],
                f"Kernel type digest mismatch for {name}")
        names.add(name)
        kinds[kind] += 1
        axioms.update(row["axioms"])
        if kind != "theorem":
            continue
        theorem_modules.add(mod)
        loc = locations.get((mod, name))
        if loc and name.startswith("DiskDet."):
            expected = dict(module=mod, file=loc[0], line=loc[1], axioms=row["axioms"],
                            type_sha256=row["type_sha256"])
            require(public.get(name) == expected, f"Incorrect source reference for {name}")
            indexed.add(name)
    require(set(modules) - {"DiskDet"} <= theorem_modules, "Module without a theorem")
    require(len(names) == report["declarations"] and dict(kinds) == report["kinds"]
            and sorted(axioms) == report["axioms_used"], "Declaration totals disagree")
    require(indexed == set(public) and len(public) == report["named_source_theorems"],
            "Source index mismatch")
    return public


def check_printed(report, public):
    src = read(ROOT / "scripts/MainResults.lean")
    expected = re.findall(r"^#print axioms (\S+)\s*$", src, re.M)
    transcript = read(FORM / "main-results.txt")
    entry = re.compile(r"^'(\S+)' depends on axioms: \[([^\]]*)\]", re.M)
    printed = entry.findall(transcript)
    require(not entry.sub("", transcript).strip(), "Unexpected output in named axiom checks")
    require(expected == [n for n, _ in printed] and len(expected) == len(set(expected)) == 379,
            "Incomplete named axiom checks")
    for name, axioms in printed:
        require(sorted(s.strip() for s in axioms.split(",")) == public[name]["axioms"],
                f"Direct axiom report differs for {name}")
    log = read(FORM / "kernel-replay.txt")
    require(not re.search(r"panic|uncaught exception|error:|failed", log, re.I),
            "Error in kernel replay transcript")
    require("Project SHA256 " + report["source_digest"] in log and
            "Replay script SHA256 " + digest(ROOT / "scripts/Replay.lean") in log and
            report["lean_commit"] in log, "Kernel replay identifies a different revision")
    partial = re.findall(r"^Compiler-generated partial implementation (\S+) is outside kernel replay\.$",
                         log, re.M)
    require(len(partial) == len(set(partial)) == 2 and all(n.endswith("._unsafe_rec") for n in partial),
            "Check the partial runtime implementations")
    total = report["declarations"] - len(partial)
    modules = len(report["modules"])
    require(log.strip().endswith(f"Kernel replay passed for {total} declarations in {modules} "
                                 "modules including the root."), "Incomplete kernel replay")
    return set(expected)


def check_paper(report, public, named):
    rows = load(FORM / "coverage.json")
    tex = read(ROOT / "source/main.tex")
    environments = re.finditer(
        r"\\begin\{(theorem|lemma|corollary|proposition|inputtheorem)\}.*?\\end\{\1\}", tex, re.S)
    statements = []
    for match in environments:
        ident = re.search(r"\\label\{([^}]+)\}", match[0])[1]
        start = 1 + tex.count("\n", 0, match.start())
        statements.append((ident, start, start + match[0].count("\n"), match[0]))
    require(len(rows) == len({r["id"] for r in rows}) == len(statements) == 29,
            "Expected 26 statements and three inputs")
    require([r["label"] for r in rows if r["label"].startswith("Input")] ==
            ["Input A", "Input B", "Input C"], "Incorrect input labels")
    receipt = load(ROOT / "paper/build-receipt.json")
    require(receipt["pdf_sha256"] == digest(ROOT / "paper/main.pdf")
            and receipt["inputs"] == paper_inputs(), "Rebuild the annotated paper")
    require(set(receipt["paper_locations"]) == {r["id"] for r in rows}, "PDF labels mismatch")
    table = read(FORM / "PAPER_COVERAGE.md")
    signatures = read(FORM / "STATEMENTS.md")
    require(report["source_digest"] in signatures, "Stale printed signatures")
    expected = []
    for row, (ident, start, end, body) in zip(rows, statements):
        title = row["label"]
        require((row["id"], row["line"], row["end_line"], row["statement_tex"]) ==
                (ident, start, end, body) and row["statement_sha256"] == verify.sha(body.encode())
                and row["manuscript"] == "source/main.tex" and row["status"] == "Checked",
                f"Incorrect manuscript text or location for {title}")
        kind = re.match(r"\\begin\{(\w+)\}", body)[1].replace("inputtheorem", "input")
        require(title.split()[0] == kind.capitalize(), f"Incorrect statement kind for {ident}")
        loc = receipt["paper_locations"][ident]
        require(loc["page"] > 0 and loc["number"] == title.split()[-1],
                f"Incorrect PDF location for {title}")
        anchor = f"[{title}](../source/main.tex#L{start})"
        links = [line for line in table.splitlines() if anchor in line]
        require(len(links) == 1 and f'## {anchor} · {row["topic"]}' in signatures
                and f'**{title}.** {row["argument"]}' in table and row["declarations"],
                f"Incomplete statement links for {title}")
        for d in row["declarations"]:
            name = d["name"]
            item = public[name]
            require(name in named and d["path"] == item["file"] and d["module"] == item["module"]
                    and d["line"] == item["line"] and
                    f'(../{d["path"]}#L{d["line"]})' in links[0], f"Bad Lean link for {name}")
            expected.append(name)
    # Lean sometimes prints the universe parameters after the qualified name.
    names = [s.partition(".{")[0] for s in re.findall(r"\x60{3}lean\n(\S+)", signatures)]
    require(len(set(expected)) == 62 and names == expected,
            "Signature list disagrees with statement ledger")
    return len(rows), len(set(expected))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-checksums", action="store_true",
                        help="refresh the inventory after a reviewed release change")
    args = parser.parse_args()
    files = managed_files()
    snapshot = checksums(files)
    if not args.write_checksums:
        require(snapshot == CHECKSUMS.read_bytes(), "Release checksums or file inventory differ")
    report = load(RELEASE / "verification.json")
    modules = check_project(report)
    public = check_inventory(report, modules)
    named = check_printed(report, public)
    n, signatures = check_paper(report, public, named)
    links = check_links(files)
    require(snapshot == checksums(managed_files()), "Release files changed during the check")
    if args.write_checksums:
        CHECKSUMS.write_bytes(snapshot)
    print(f"PASS: {len(files)} checksums, {len(modules)} Lean modules including root, "
          f"{report['declarations']} declarations, {len(public)} indexed theorems, "
          f"{len(named)} axiom checks, {n} paper statements, {signatures} signatures, "
          f"{links} local links.")


if __name__ == "__main__":
    main()
