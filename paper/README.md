# Annotated manuscript

[Read the paper](main.pdf) · [Browse the proof table](../formalization/PAPER_COVERAGE.md) · [See the authoring source](../source/main.tex)

The first 33 pages contain the article. Select a **Lean** label in the margin to jump to the corresponding entry on pages 34–39. Each entry gives a proof outline, the source filename and line, and a link back to the statement. Download the PDF if the browser preview does not support internal links.

## Rebuild

Use Python 3.10 or later and a TeX installation with pdfLaTeX, latexmk, Biber and the manuscript packages. From the repository root run

```sh
python scripts/build_paper.py
```

The [builder](../scripts/build_paper.py) copies the [authoring files](../source/) into a temporary directory, inserts the annotations from the [ledger](../formalization/coverage.json) and typesets the guide with [verification.tex](verification.tex). It checks the LaTeX log and the numbering of all 29 statements. It writes [main.pdf](main.pdf) and the [build receipt](build-receipt.json). A local rebuild can change the PDF hash, for instance through TeX metadata.

For the manuscript without the Lean annotations, run `latexmk -pdf main.tex` in a separate copy of [source/](../source/).
