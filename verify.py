"""Freshly compile the proof modules, inspect their kernel declarations and check the saved audit."""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED

ROOT = Path(__file__).resolve().parent
REPORT = ROOT / "release"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PIN = "f897ebcf72cd16f89ab4577d0c826cd14afaafc7"
LEAN_COMMIT = "797c613eb9b6d4ec95db23e3e00af9ac6657f24b"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def type_digest(expression):
    if (not isinstance(expression, dict) or expression.get("format") != "lean-expr-dag-v1"
            or not isinstance(expression.get("nodes"), list) or not expression["nodes"]
            or expression.get("root") != len(expression["nodes"]) - 1):
        raise ValueError("Incomplete kernel expression")
    canonical = json.dumps(expression, ensure_ascii=False, separators=(",", ":"),
                           sort_keys=True, allow_nan=False)
    return sha(canonical.encode("utf-8"))


def run(command, env=None):
    result = subprocess.run(command, cwd=ROOT, env=env, text=True, encoding="utf-8",
                            errors="replace", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(f"{command} failed\n{result.stdout[-10000:]}")
    return result.stdout


def dependency_paths(root):
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    revisions = {}
    paths = []
    for p in manifest["packages"]:
        checkout = (root / p["name"]).resolve()
        git = ["git", "-c", f"safe.directory={checkout.as_posix()}", "-C", str(checkout)]
        if run([*git, "rev-parse", "HEAD"]).strip() != p["rev"]:
            raise ValueError(f"Dependency revision differs from manifest: {p['name']}")
        if run([*git, "status", "--porcelain", "--untracked-files=no"]).strip():
            raise ValueError(f"Dependency has tracked edits: {p['name']}")
        revisions[p["name"]] = p["rev"]
        paths.append(checkout / ".lake/build/lib/lean")
    if revisions.get("mathlib") != PIN:
        raise ValueError("Unexpected mathlib revision")
    return paths, revisions


def sources():
    result = {"DiskDet": ROOT / "DiskDet.lean"}
    for path in sorted((ROOT / "DiskDet").rglob("*.lean")):
        result[".".join(path.relative_to(ROOT).with_suffix("").parts)] = path
    return result


def compile_fresh(modules, out, compiler, env, jobs):
    deps = {}
    for name, path in modules.items():
        src = path.read_text(encoding="utf-8")
        deps[name] = set(re.findall(r"^import (DiskDet(?:\.[\w.]+)?)\s*$", src, re.M))
        if re.search(r"\b(sorry|sorryAx|admit|axiom|native_decide|implemented_by|unsafe)\b", src):
            raise ValueError(f"Disallowed proof escape in {path.name}")
    if set(modules) - {mod for imp in deps.values() for mod in imp} != {"DiskDet"}:
        raise ValueError("The umbrella must reach every project module")

    def compile_one(name):
        obj = out / Path(*name.split(".")).with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        log = run([compiler, "-j3", "-DwarningAsError=true", "-o", str(obj), str(modules[name].relative_to(ROOT))], env)
        if log.strip():
            print(log.rstrip(), flush=True)
        print(f"Built {name}", flush=True)
        return name

    done = set()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        running = {}
        queued = set()
        while len(done) < len(modules):
            ready = sorted(n for n in modules if n not in queued and deps[n] <= done)
            for name in ready:
                running[pool.submit(compile_one, name)] = name
                queued.add(name)
            if not running:
                raise ValueError("Unknown or cyclic project imports")
            finished, _ = wait(running, return_when=FIRST_COMPLETED)
            for task in finished:
                done.add(task.result())
                del running[task]


def location_map(modules):
    """Index fully qualified names, including nested namespaces with repeated leaf names."""
    result = {}
    for module, path in modules.items():
        stack = []
        for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            scope = re.match(r"namespace ([\w.']+)", line)
            if scope:
                stack.append(scope[1])
                continue
            end = re.match(r"end ([\w.']+)", line)
            if end and stack and stack[-1] == end[1]:
                stack.pop()
                continue
            match = re.match(r"(?:@\[[^\]]+\]\s+)*(?:noncomputable )?(?:def|theorem|lemma|structure|abbrev) ([\w.']+)", line)
            if match:
                name = ".".join([*stack, match[1]])
                key = (module, name)
                if key in result:
                    raise ValueError("Ambiguous source declaration " + name)
                result[key] = [path.relative_to(ROOT).as_posix(), number]
    return result


def canonical(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"), allow_nan=False)


def json_bytes(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2,
                       allow_nan=False) + "\n").encode("utf-8")


def proof_files(modules):
    return {n: sha(p.read_bytes()) for n, p in modules.items()}


def audit_inputs():
    return {s: sha((ROOT/s).read_bytes()) for s in (
        "verify.py", "scripts/audit.lean", "scripts/check_type_encoding.lean",
        "scripts/CheckAxioms.lean", "scripts/Replay.lean", "scripts/MainResults.lean",
        "lean-toolchain", "lakefile.lean", "lake-manifest.json")}


def read_rows(path):
    """The compressed file is a JSON array with one declaration per line."""
    with gzip.open(path, "rt", encoding="utf-8") as f:
        if f.readline().strip() != "[":
            raise ValueError("Missing declaration array")
        more = True
        for raw in f:
            line = raw.strip()
            if line == "]":
                if more or f.read().strip():
                    raise ValueError("Invalid end of declaration array")
                return
            if not more:
                raise ValueError("Missing comma between declarations")
            more = line.endswith(",")
            yield json.loads(line.removesuffix(","))
        raise ValueError("Truncated declaration array")


def export(compiler, env, tmp):
    """Run Lean's own dependency collector as well as the per-name audit."""
    args = [compiler, "-j3", "-DwarningAsError=true"]
    union = json.loads(run([*args, "scripts/CheckAxioms.lean"], env))
    if set(union["axioms"]) - ALLOWED:
        raise ValueError("Untrusted dependency in the complete project")
    out = tmp / "declarations.txt"
    with out.open("wb") as f:
        result = subprocess.run([*args, "scripts/audit.lean"], env=env, cwd=ROOT,
                                stdout=f, stderr=subprocess.STDOUT)
    if result.returncode:
        with out.open("rb") as f:
            f.seek(max(0, out.stat().st_size - 5000))
            raise RuntimeError(f.read().decode("utf-8", errors="replace"))
    return union, out


def index_rows(log, modules, union, tmp):
    """Build an index with bounded memory. Never load the whole DAG archive into RAM."""
    wanted = set(modules) - {"DiskDet"}
    if set(union["modules"]) != wanted:
        raise ValueError("Mismatch between imported and local modules")
    locations = location_map(modules)
    indices, names, public, used, kinds = {}, set(), {}, set(), {}
    theorem_modules = set()
    total = None
    data = tmp / "sorted.bin"
    with log.open(encoding="utf-8") as f, data.open("wb") as out:
        for raw in f:
            if raw.startswith("TOTAL ") and total is None:
                total = int(raw[6:])
                continue
            if not raw.startswith("DECL ") or total is not None:
                raise ValueError("Unexpected output from Lean: " + raw[:300])
            r = json.loads(raw[5:])
            n, m, k = r["name"], r["module"], r["kind"]
            if n in names or m not in modules or k == "axiom" or r["unsafe"]:
                raise ValueError("Bad declaration " + n)
            if set(r["axioms"]) - ALLOWED:
                raise ValueError("Unexpected axiom in " + n)
            names.add(n)
            used.update(r["axioms"])
            kinds[k] = kinds.get(k, 0) + 1
            r["axioms"].sort()
            r["type_sha256"] = type_digest(r["type_expression"])
            loc = locations.get((m, n))
            if k == "theorem":
                theorem_modules.add(m)
                if loc and n.startswith("DiskDet."):
                    public[n] = dict(module=m, file=loc[0], line=loc[1],
                                     type_sha256=r["type_sha256"], axioms=r["axioms"])
            indices[n] = out.tell()
            out.write(canonical(r).encode("utf-8") + b"\n")
    if (total != len(names) or total != union["declarations"] or used != set(union["axioms"])
            or kinds.get("theorem") != union["theorems_including_auxiliaries"]
            or not wanted.issubset(theorem_modules)):
        raise ValueError("Incomplete declaration or dependency audit")
    return indices, public, kinds


def ordered(indices, tmp):
    with (tmp/"sorted.bin").open("rb") as f:
        for n, offset in sorted(indices.items()):
            f.seek(offset)
            yield f.readline().rstrip(b"\n")


def save_archive(indices, tmp):
    path = tmp / "kernel-types.json.gz"
    with path.open("wb") as out, gzip.GzipFile(filename="", mode="wb", fileobj=out,
                                               mtime=0, compresslevel=6) as z:
        z.write(b"[\n")
        for i, data in enumerate(ordered(indices, tmp)):
            if i:
                z.write(b",\n")
            z.write(data)
        z.write(b"\n]\n")
    return path


def compare_archive(path, indices, tmp, compiler, env):
    """Compare structure before an independent Lean walk of each serialized DAG."""
    lines = tmp / "types.jsonl"
    saved = read_rows(path)
    with lines.open("wb") as out:
        for data in ordered(indices, tmp):
            fresh = json.loads(data)
            row = next(saved, None)
            if row is None:
                raise ValueError("Missing type for " + fresh["name"])
            out.write(canonical(row).encode("utf-8") + b"\n")
            # Pretty-printing is for humans. The kernel expression is the comparison key.
            for r in (row, fresh):
                r.pop("readable_type", None)
            if fresh != row:
                raise ValueError("Changed type, module or axioms for " + fresh["name"])
        if next(saved, None) is not None:
            raise ValueError("Extra saved declaration")
    s = run([compiler, "-j3", "-DwarningAsError=true", "--run",
             "scripts/check_type_encoding.lean", str(lines)], env)
    if s.strip() != f"CHECKED {len(indices)}":
        raise ValueError("Incomplete kernel comparison: " + s[:300])


def import_graph(modules):
    return {n: sorted(set(re.findall(r"^import (DiskDet(?:\.[\w.]+)?)\s*$",
                                     p.read_text(encoding="utf-8"), re.M)))
            for n, p in modules.items()}


def finish(modules, hashes, pins, compiler, env, tmp, record, evidence=None):
    union, log = evidence if evidence is not None else export(compiler, env, tmp)
    indices, public, kinds = index_rows(log, modules, union, tmp)
    print(f"Checking {len(indices)} complete kernel types", flush=True)
    path = save_archive(indices, tmp) if record else REPORT / "kernel-types.json.gz"
    compare_archive(path, indices, tmp, compiler, env)
    if proof_files(sources()) != hashes:
        raise ValueError("Sources changed during the build")
    summary = dict(toolchain="leanprover/lean4:v4.24.0", lean_commit=LEAN_COMMIT,
                   type_encoding="lean-expr-dag-v1", dependency_revisions=pins,
                   audit_inputs=audit_inputs(), modules=hashes, declarations=len(indices),
                   source_digest=sha(json.dumps(hashes, sort_keys=True).encode()),
                   kinds=kinds, named_source_theorems=len(public), axioms_used=sorted(union["axioms"]))
    docs = {"verification.json": summary, "theorem-source-index.json": public,
            "import-graph.json": import_graph(modules)}
    if record:
        REPORT.mkdir(exist_ok=True)
        shutil.copyfile(path, REPORT / path.name)
        for name, payload in docs.items():
            (REPORT / name).write_bytes(json_bytes(payload))
    else:
        for name, payload in docs.items():
            if (REPORT / name).read_bytes() != json_bytes(payload):
                raise ValueError(f"Fresh check disagrees with release/{name}")
    print(f"PASS: {len(modules)-1} modules plus root, {len(indices)} declarations, "
          f"{kinds['theorem']} theorems including auxiliary results.")


def main():
    import tempfile
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dependency-root", type=Path, default=ROOT/".lake/packages")
    parser.add_argument("--lean", type=Path, help="path to the pinned Lean binary")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--record", action="store_true",
                        help="refresh the evidence after a deliberate proof change")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if (ROOT/"lean-toolchain").read_text().strip() != "leanprover/lean4:v4.24.0":
        raise ValueError("Unexpected toolchain pin")
    compiler = args.lean or shutil.which("lean")
    if not compiler:
        raise SystemExit("Install elan and place lean on PATH.")
    version = run([compiler, "--version"])
    if "version 4.24.0," not in version or LEAN_COMMIT not in version:
        raise ValueError("Unexpected compiler " + version)
    paths, pins = dependency_paths(args.dependency_root.resolve())
    modules = sources()
    hashes = proof_files(modules)
    audit_start = audit_inputs()
    cache = ROOT / ".lake"
    cache.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="proof-check-", dir=cache) as folder:
        tmp = Path(folder)
        env = {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, [tmp, *paths]))}
        compile_fresh(modules, tmp, compiler, env, args.jobs)
        print("Auditing all declarations and transitive axioms", flush=True)
        finish(modules, hashes, pins, compiler, env, tmp, args.record)
    if audit_start != audit_inputs():
        raise ValueError("Verification inputs changed during the run")


if __name__ == "__main__":
    main()
