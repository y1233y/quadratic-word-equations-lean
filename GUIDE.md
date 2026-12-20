# Reading and checking the formalization

## Start with the statements

[Results.lean](Results.lean) gives short entry points. For a comparison with the mathematical definitions in the paper, see [StatementAudit.lean](StatementAudit.lean).

* `StatementAudit.systems` counts each variable across all equations. The system size includes the number of equations. For a solution the common word length counts one side per equation.
* `StatementAudit.graph` measures a single equation by the combined lengths of its two sides. The diameter bound applies to every reachable pair of vertices of the Nielsen graph, even if the initial equation has no solution.
* `StatementAudit.problem` relates satisfiability to the language on bit strings. The alphabet comes with the input and has at least two constants. Empty words are allowed.
* `StatementAudit.regular_ordered`, `strict_input` and `conditional_result` address the source problem in the hardness argument, including the convention that both sides must be nonempty.

### Two explicit inputs to the paper's argument

The results in [PaperBounds.lean](Qwe/PaperBounds.lean) follow the proof in the paper. They take the permutation case of the Day–Manea diameter bound as an argument, `Diameter811`. [PaperClosed.lean](Qwe/PaperClosed.lean) supplies that argument using `Qwe.Rauzy.Paper.independent`. Theorem 1, Theorem 2 and the upper bound in Corollary 3 therefore require no external diameter theorem in [Results.lean](Results.lean).

The second input is the known NP-hardness result for regular-ordered equations, used only for the lower bound. The formalization proves the reduction to quadratic equations, including the handling of malformed inputs. It leaves NP-hardness of the source language as an explicit hypothesis. In particular, `Qwe.Paper.verified` proves a conjunction. Its first component proves membership, and its second takes a hardness proof as an argument. An axiom report by itself does not display hypotheses of implications.

The formal model uses [bit strings](Qwe/BitCode.lean) and [constructor programs](Qwe/PaperMachine.lean) with sharing. See [the semantics](Qwe/PaperMachineRun.lean), [the verifier](Qwe/BitVerifier.lean), [the source language](Qwe/PaperOrdered.lean) and [the definitions of NP and reductions](Qwe/PaperNP.lean). The paper explains the polynomial overhead of Turing machine simulation. That simulation and the cited hardness theorem are outside the formalization.

## Map of the proofs

Each link leads to a file containing the relevant proof or its assembly from other modules. The top-level import [Qwe.lean](Qwe.lean) also includes alternative arguments and examples.

| Paper | Where to look |
| --- | --- |
| §§2–3, paths and complexity | [Nielsen semantics](Qwe/Semantics.lean), [path shortening](Qwe/PaperPaths.lean), [diameter](Qwe/Segments.lean), [certificate bounds](Qwe/PaperBounds.lean) |
| §4, boundary matching | [Boundary reduction](Qwe/Duality.lean), [paths of letters](Qwe/PaperLetterPaths.lean), [recovery over the input alphabet](Qwe/DualFinite.lean) |
| §5, balanced systems | [Pieces](Qwe/PaperPieceRule.lean), [reconstruction](Qwe/PaperPieces.lean), [counting and length bounds](Qwe/PaperPotentialBounds.lean) |
| §§6–7, shortening | [Proposition 11](Qwe/PaperBounds.lean), [literal return](Qwe/PaperLiteral.lean), [repeating a trip](Qwe/PaperRound.lean), [chord matrix](Qwe/PaperChordGeneral.lean), [positive pairs](Qwe/PaperPositive.lean) |
| §§8–9, projections | [Exchanges](Qwe/PaperExchange.lean), [paths to representatives](Qwe/PaperSevenRoutes.lean), [parity](Qwe/SevenComplete.lean) |
| §§10–12, entry and return | [Entry](Qwe/PaperEntry.lean), [standard form](Qwe/PaperReturnBlocks.lean), [first entry](Qwe/PaperReturn.lean), [induced paths](Qwe/ReturnReach.lean) |
| §§13–14, contraction and representatives | [Contracting chains](Qwe/CutBound.lean), [reduced forms](Qwe/PaperReduced.lean), [representative bound](Qwe/PaperPool.lean) |
| Appendix A, finite checks | [Exchange graphs](Qwe/PaperExchange.lean), [entry distances](Qwe/PaperEntryTable.lean), [return witnesses](Qwe/Local.lean), [three chords](Qwe/PaperTripleCheck.lean) |
| Appendix B, sharper bounds | [Conditional results](Qwe/PaperAppendixBounds.lean) |

In Appendix B, `theorem40_of_lemma41` gives the implication from Lemma 41 to Theorem 40. The alternative `theorem40_of_two` still assumes `TwoRepresentatives` for large contracted pairs. Neither is a complete verification of the sharper bounds.

## What the checks do

The recommended command in the [README](README.md) serializes the Lean processes in [check.sh](check.sh). For an individual check after building the library, use `lake env lean` followed by the file name.

| Check | What it establishes |
| --- | --- |
| [Audit.lean](Audit.lean) | Rejects axiom declarations in imported project modules. For theorem declarations in those modules, checks that axiom dependencies are confined to `propext`, `Classical.choice` and `Quot.sound`. |
| [AuditPieces.lean](AuditPieces.lean) | Checks the rules for pieces in Lemma 12, including an example with minimum cost seven. |
| [AuditPaper.lean](AuditPaper.lean) | Follows references in proof terms from the main declarations and checks for specified intermediate results and alternative proofs. |
| [AuditRoutes.lean](AuditRoutes.lean) and [check_routes.py](tools/check_routes.py) | Export two reference graphs and test the ordered chains in [routes.txt](routes.txt). Output goes to `.lake/routes.tsv`. |

In the route file, `1`, `2` and `3` refer to the three paper statements, and `V` to `Qwe.Paper.verified`. A named root starts a local check. A plus sign requires a chain through the listed declarations in order. A minus sign excludes the last link after the given prefix. One traversal inspects all references in declaration values. The other omits certain type references and unused arguments. These checks can detect a change of proof path. They cannot establish that a formal statement expresses exactly what its informal counterpart says.

## Finite computations

The project contains the certificates needed to build the proofs. No external search program has to succeed during the Lean build. For the seven-name exchange graph in Appendix A.2, [PaperExchange77.lean](Qwe/PaperExchange77.lean) divides the longest lists of candidates into consecutive slices. The lemma `join77` joins the checks of a prefix and its entire remaining suffix, so a partial last slice cannot be omitted.

For the six-name witness in Appendix A.3, [PaperEntryDistance.lean](Qwe/PaperEntryDistance.lean) splits the depth-13 check into smaller computations. Each split uses the same two successors of the recursive layer test. Lean checks the initial moves as well as the remaining branches.

The standard check runs [check_appendix.py](tools/check_appendix.py) on the included data. Passing the paper source as an argument also compares the six rows of the Appendix A.5 table with the manuscript.

```sh
python3 tools/check_appendix.py /path/to/main.tex
```

Expected results include 12, 212 and 3,848 eligible cases with respective maximum distances 6, 10 and 14 in A.3, 30 round trips and 41 one-way witnesses in A.4, and six rows in A.5. These computations check the finite data separately from the logical arguments that reduce general instances to them.

To rerun the table generators without changing the checked sources, use

```sh
python3 tools/check_generators.py
```

The script runs the generators in a temporary directory and compares the 120 outputs in [generated.txt](tools/generated.txt) byte for byte. Running an individual `gen_*.py` directly may overwrite files in `Qwe/`. Some generated comments use the original path prefix `lean/tools/`, which corresponds to `tools/` in this repository.
