# NP-completeness of Andreev's problem

Jiachen Ren · Southwest Petroleum University, China · [ORCID 0009-0003-6606-5413](https://orcid.org/0009-0003-6606-5413) · 17 December 2026

## What is verified

The target has a list at **every** element of a finite field. A solution is a single coefficient vector obeying the degree bound and all those lists. For an ordered three-CNF with r variables and s clauses, let H = 8rs + 8. For every prime p > H and p − 1 ≤ d ≤ p⁸ − 5p the construction gives a table T and a distinguished address x over the field of size p⁸.

* The zero polynomial fits T and is the only fitting polynomial that takes zero at x.
* Erasing the incidence (x, 0) leaves all lists nonempty. There is a bijection between the satisfying assignments and the remaining polynomials.
* The counts before and after deletion are respectively the number of satisfying assignments plus one and the number of satisfying assignments.

The Lean definitions are in the namespace `Andreev`. In `Formula n m`, r = n + 1 and s = m + 1. Each occurrence is a variable and a required Boolean value. Slots, variables and clauses start at zero. Unused variables are retained. `Word E (d+1)` includes leading zero coefficients. `ev_poly` identifies power-sum evaluation with evaluation of an ordinary polynomial of degree less than d + 1. `Table E` is a binary predicate. `Isolated` includes a nonzero alternative at the distinguished address. `Realizes` adds the equivalence with models. The complete displayed types and their hypotheses can be read in [verification.txt](verification.txt).

## Proof map

| Paper | Source and declarations | What to inspect |
|---|---|---|
| §3 | [Clauses](formal/Clauses.lean) · `test_iff`, `choose_first`, `assignments` | Earlier occurrences are checked in their own rows. The unique first true slot prevents counting a model twice. |
| §4 | [Reflect](formal/Reflect.lean) · `Mirror.reflect`, `Mirror.pad_exists`, `Mirror.Pad.unique`, `Mirror.Pad.extend` | Extension uses a set of exactly p distinct nodes. Each additional zero lies outside the orbit and on the axis. |
| §5 | [Geometry](formal/Geometry.lean) · `Plane.rows`, `Plane.cols` and [Grid](formal/Grid.lean) · `Lane.propagate`, `Board.decode`, `Board.complete`, `Board.inject` | Each direction uses a different pair of mirrors. The grid relation is enforced by a test at one address. |
| §6 | [Pack](formal/Pack.lean) · `packed_eval`, `gridIso`, `split`, `after_deletion` | Evaluation commutes with the linear coordinate map at embedded K addresses only. At every other address the base table is unrestricted. |
| §§5–7 | [Fields](formal/Fields.lean) · `plane_exists`, `embed`, `coordinates`, `layout` | The quadratic field and the four coordinates over it are supplied in the final theorem. No external grid or field-existence premise remains. |
| §7 | [Padding](formal/Padding.lean) · `factor`, `raiseIso`, `commute_drop`, `lift_many`, `nonempty_lists` | Each step consumes one distinct unrestricted address away from the deletion. Multiplication and division preserve every solution and the nonzero alternative. |
| §§6, 9 | [Projection](formal/Projection.lean) · `separate_cells`, `site_size`, `corner_option`, `anchor_entry`, `mask_iff` | The bound of seven applies at grid sites. The incidence lemma assumes a positive first literal. The mask equivalence assumes the first literal is true in every model. Both hold for the fresh positive repeated clause. |
| §§2, 6–8 | [Construction](formal/Construction.lean) · `base`, `active_bound`, `untouched`, `prescribed`, `main_reduction`, `counts`, `model_iff` | H < p ≤ 2H in the base result. At most 5p potentially restricted addresses at degree p − 1. `prescribed` quantifies over all primes and degrees in the stated range. |
| §8 | [Rate](formal/Rate.lean) · `rounded`, `fixed_rate` | For positive integers a < b, choose H + b < p ≤ 2(H + b). The proof bounds the number of incidences by (2(H + b))¹⁶. In the complexity corollary a and b are fixed. |

**Written arguments.** The Lean proofs use classical choice and abstract finite fields. The manuscript supplies the uniform bit algorithms for field presentation and table generation, the usual conversion of verifiers to three-CNF, and the NP and #P classifications. The linear-subspace description off the grid follows directly from the displayed tests. The uniform monotone family reduction, including the placement of the added clause and movement of marked bits at higher degree, is written. The Lean masking theorem concerns the base table with the ordinary pairs. The Boolean family, its verifier and a time bound for that verifier are outside the formalization. No claims are made here for prime fields alone or a uniform constant bound on every list.

## Reproduction

Use Python 3.9 or newer with the standard library, [Lean 4.12.0](https://github.com/leanprover/lean4/releases/tag/v4.12.0) and a built [Mathlib v4.12.0](https://github.com/leanprover-community/mathlib4/tree/v4.12.0) with its matching packages. With a fresh Mathlib checkout of that tag, run `lake exe cache get` inside Mathlib to fetch matching build products, or build the imports there. The compiler path should point to the actual Lean binary for that toolchain. From the directory containing this file run

```text
python -B -X utf8 verify.py --lean /path/to/lean --mathlib /path/to/mathlib4
python -B -X utf8 check.py
```

[verify.py](verify.py) uses a fresh temporary directory and a search path limited to the temporary build and Mathlib with its dependencies. It prints the definitions, selected types and dependencies. [Replay.lean](Replay.lean) imports only external dependencies as the replay base, submits the local declarations to Lean's kernel via `Environment.replay`, and checks the transitive axioms of every local theorem. The reference run uses Lean commit dc2533473114 and reports **195 theorem declarations in ten modules**, including generated lemmas. These include 82 explicit theorem statements in the source. The only proof axioms are `propext`, `Classical.choice` and `Quot.sound`. The 15 unsafe compiler placeholders are excluded from replay by Lean and are outside all proof dependencies. No local proof axiom is admitted. The imported library and Lean kernel are trusted. The library itself is not rebuilt by this driver. Axiom order can differ.

[check.py](check.py) performs a separate finite test, recorded in [checks.txt](checks.txt). It constructs the coefficient equations over a quadratic field using a nonsquare, with no imposed reflection identities or row and column propagation. Gaussian elimination checks the nullity and reconstructs a basis. Direct evaluation checks propagation and conjugation on that basis. The program tests every ordered formula for 1 ≤ r,s ≤ 2, allowing repeated literals. It checks all counts against direct truth tables, including mixed zero labels in its search. It also checks 538 masks and 512 degree lifts with and without deletion. It does not print a p¹⁶-bit table.

The paper source is `andreev.tex` at the root of the source archive. Run pdfLaTeX three times on that file. The local build used pdfTeX 1.40.24 with SOURCE_DATE_EPOCH=1797465600, FORCE_SOURCE_DATE=1 and TZ=UTC. A different TeX distribution can change the PDF bytes.

## Acknowledgment

The author supplied the main mathematical ideas. AI assisted with proofs, literature review, writing and computational checks.
