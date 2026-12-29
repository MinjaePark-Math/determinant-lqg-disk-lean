"""Compile the annotated manuscript without writing into source/."""
from pathlib import Path
import hashlib
import json
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "paper"
SOURCE = ROOT / "source"
COVERAGE = ROOT / "formalization/coverage.json"
PAGES = [
    (3, "Three theorems about the disk",
     r"The paper first changes a measure on fields, then identifies the disk mixture, and finally changes a probability law at fixed perimeter. Click a result number to return to the statement. Each file below is in \texttt{DiskDet/}."),
    (4, "Fields and determinants",
     r"The Gaussian decomposition gives two independent coordinate blocks. Their finite energies enter the conformal anomaly formula. The spectral construction also supplies a proof of Input A."),
    (6, "The disk law and the standard limit",
     r"The three marks select a chart. At fixed perimeter the normalized boundary measure identifies the boundary parameter even after changing the bulk charge."),
    (6, "Changing the boundary charge",
     r"The two notions of joint convergence differ in what they do with the length record. Compare Corollary~\ref{cor:cross-disk} with Proposition~\ref{prop:unmodified-boundary}."),
    (5, "Boundary length and the strip law",
     r"The semicircle convention fixes the unit of length. In the critical limit the strip construction uses the rescaling $1/[2(2-\gamma)]$ before taking the logarithm of the perimeter."),
    (5, "Embeddings and harmonic modes",
     r"The marked formula keeps the positions of all three marks. The translation identity then explains the correction to the density of the harmonic projection."),
]


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def inputs():
    files = [COVERAGE, PAPER/"verification.tex", ROOT/"scripts/build_paper.py"]
    files.extend(p for p in sorted(SOURCE.rglob("*")) if p.is_file())
    return {p.relative_to(ROOT).as_posix(): sha(p) for p in files}


def escape(s):
    return s.replace("–", "--").replace("’", "'").replace("_", r"\_").replace("&", r"\&")


def render(rows):
    tex = (SOURCE/"main.tex").read_text(encoding="utf-8")
    tex = tex.replace(r"\input{macros}", "\\input{macros}\n\\input{verification}", 1)
    tex = tex.replace(r"\date{}", r"""\date{\sffamily\small\color{leanteal}
      Lean 4 companion\quad\textbullet\quad
      \hyperlink{guide-01}{Select a margin label for the proof guide}}""", 1)
    guide = [r"\begingroup\setlength{\parindent}{0pt}"]
    idx = 0
    for page, (count, title, intro) in enumerate(PAGES, 1):
        guide.append(r"\leanpage{" + str(page) + "}{" + title + "}{" + intro + "}")
        for row in rows[idx:idx+count]:
            idx += 1
            num = f"{idx:02}"
            marker = r"\label{" + row["id"] + "}"
            if tex.count(marker) != 1 or row["statement_tex"] not in tex:
                raise ValueError("Review the statement " + row["id"])
            tex = tex.replace(marker, marker + r"\leanlink{" + num + "}", 1)
            d = row["declarations"][0]
            name = d["name"].split(".")[-1]
            if row["id"] == "thm:fixed-perimeter":
                name += " / adjusted_change"
            args = [num, row["id"], row["label"], escape(row["topic"]), escape(row["argument"]),
                    escape(Path(d["path"]).name + ", line " + str(d["line"])), escape(name)]
            guide.append(r"\leancard" + "".join("{" + arg + "}" for arg in args))
        if page == 1:
            guide.extend([r"""\vspace{20pt}\par{\sffamily\bfseries\color{leanblue}Reading the formal statements}\par
\smallskip
The guide lists entry points for 26 results and three inputs. Each proof can use
several declarations. For the full signatures, see \texttt{formalization/STATEMENTS.md}.
The coverage table links each statement to its proofs. The comparison between the
formal definitions and the mathematical prose requires mathematical judgment."""])
        if page == 6:
            guide.append(r"""\vspace{15pt}\par{\small\color{leanslate}The repository contains the original manuscript separately in
\texttt{source/}. The Lean formalization and these guide notes were prepared with AI assistance.}\par""")
    if idx != len(rows) or idx != 29:
        raise ValueError("Review guide grouping")
    guide.append(r"\endgroup")
    return tex.replace(r"\end{document}", "\n".join(guide) + "\n" + r"\end{document}")


def main():
    rows = json.loads(COVERAGE.read_text(encoding="utf-8"))
    start = inputs()
    with tempfile.TemporaryDirectory(prefix="disk-paper-") as d:
        wd = Path(d)
        shutil.copytree(SOURCE, wd, dirs_exist_ok=True)
        shutil.copyfile(PAPER/"verification.tex", wd/"verification.tex")
        (wd/"main.tex").write_text(render(rows), encoding="utf-8", newline="\n")
        cmd = ["latexmk", "-pdf", "-interaction=nonstopmode", "-halt-on-error", "-file-line-error", "main.tex"]
        out = subprocess.run(cmd, cwd=wd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if out.returncode:
            raise RuntimeError(out.stdout.decode("utf-8", "replace")[-4000:])
        log = (wd/"main.log").read_text(encoding="utf-8", errors="replace")
        for phrase in ["There were undefined references", "undefined citations", "multiply defined",
                       "Rerun to get cross-references right", "Missing character:", "Overfull "]:
            if phrase.lower() in log.lower():
                problems = [l for l in log.splitlines() if phrase.lower() in l.lower()]
                raise ValueError("\n".join(problems[-15:]))
        aux = (wd/"main.aux").read_text(encoding="utf-8")
        numbers = {}
        for row in rows:
            m = re.search(r"\\newlabel\{" + re.escape(row["id"]) + r"\}\{\{([^}]*)\}\{(\d+)\}", aux)
            if not m or m.group(1) != row["label"].split()[-1]:
                raise ValueError("Incorrect paper number " + row["id"])
            numbers[row["id"]] = dict(number=m.group(1), page=int(m.group(2)))
        if start != inputs():
            raise ValueError("Paper changed during compilation")
        receipt = {"inputs": start, "pdf_sha256": sha(wd/"main.pdf"), "paper_locations": numbers}
        shutil.copyfile(wd/"main.pdf", PAPER/"main.pdf")
        (PAPER/"build-receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n",
                                                encoding="utf-8", newline="\n")
        print(f"Compiled paper/main.pdf and confirmed {len(rows)} statement numbers.")


if __name__ == "__main__":
    main()
