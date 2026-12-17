# NP-completeness of Andreev's problem

[**Jiachen Ren**](https://orcid.org/0009-0003-6606-5413) · Southwest Petroleum University, China · 2026

[Read the paper (PDF)](https://zenodo.org/records/25335481/files/andreev.pdf?download=1) · [Zenodo DOI 10.5281/zenodo.25335481](https://doi.org/10.5281/zenodo.25335481) · [Download v1.0.0](https://github.com/JiachenRen/andreev-problem/releases/tag/v1.0.0) · [BibTeX](CITATION.bib)

Does an explicit subset of the square of a finite field contain the entire graph of a polynomial of degree at most $d$? The paper proves NP-completeness and, for degrees below the field size, #P-completeness of the counting problem under parsimonious reductions.

> [!IMPORTANT]
> **Citation required.** If you use this work in research, a publication, a presentation or software, you must cite **Jiachen Ren** and link the [Zenodo DOI](https://doi.org/10.5281/zenodo.25335481). Use [BibTeX](CITATION.bib) or GitHub’s **Cite this repository** button.

## Reading the proof

[Main theorem](supplement/andreev.tex#L118) · [Manuscript source](supplement/andreev.tex) · [Supplement guide](supplement/README.md) · [Verification log](supplement/verification.txt)

The [proof guide](supplement/README.md) covers the finite construction, deletion of one incidence, exact counts and degree bounds. The paper supplies the bit-cost analysis, the general verifier translation and the complexity-class conclusions.

## Reproduce the checks

Run the finite checks from the repository root with Python 3.9 or later and assertions enabled. They use the standard library. Compare the results with the [published output](supplement/checks.txt).

```sh
python -B -X utf8 supplement/check.py
```

For the Lean proofs, use Python 3.9 or later, Lean 4.12.0 and a built [Mathlib v4.12.0](https://github.com/leanprover-community/mathlib4/tree/v4.12.0). To prepare Mathlib, run `lake exe cache get` in a checkout of that tag. From the repository root, replace the two paths below with absolute paths to the Lean executable and the Mathlib directory.

```sh
python -B -X utf8 supplement/verify.py --lean /path/to/lean --mathlib /path/to/mathlib4
```

The [verification driver](supplement/verify.py) compiles the local modules and replays their proofs. Look for the following line in the output.

```text
Replayed 195 theorem declarations from 10 local modules.
```

## Verify the archive

The [release](https://github.com/JiachenRen/andreev-problem/releases/tag/v1.0.0) includes the original Zenodo PDF and ZIP. All 17 files in [supplement/](supplement/) retain their archived paths and bytes. GitHub’s generated source archives also include the repository documentation.

Run `python -B scripts/verify.py` from the repository root to download both files from Zenodo, check their SHA-256 digests and compare every ZIP member with the checkout. The script writes no files. For an offline check, place `andreev.pdf` and `andreev-supplement.zip` in one directory and run `python -B scripts/verify.py --from-dir PATH` with that directory.

## Credit and licensing

Jiachen Ren (2026). *NP-completeness of Andreev's problem*. Zenodo, preprint. [https://doi.org/10.5281/zenodo.25335481](https://doi.org/10.5281/zenodo.25335481) · [Citation metadata](CITATION.cff)

The author supplied the main mathematical ideas. AI assisted with proofs, literature review, writing and computational checks.

The author’s text is licensed under [CC BY 4.0](LICENSE-CC-BY). When sharing it, credit Jiachen Ren, link the [source](https://doi.org/10.5281/zenodo.25335481) and [license](https://creativecommons.org/licenses/by/4.0/), and indicate changes. The author’s code is licensed under the [Apache License 2.0](LICENSE). Retain applicable [notices](NOTICE) when redistributing it. Third-party material retains its own terms. The scholarly citation policy leaves the license terms unchanged.
