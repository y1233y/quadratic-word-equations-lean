# Quadratic Word Equation is NP-complete

Lean 4 formalization accompanying Yuki Yonemoto’s paper [*Quadratic Word Equation is NP-complete*](paper.pdf) (PDF, 71 pages).

A word equation is quadratic when each variable occurs at most twice in total. The central result is a polynomial bound on the length of an accepting Nielsen path. A verifier can check the path without writing down a potentially much longer solution.

## What Lean proves

Open [Results.lean](Results.lean) for the four statements below. [StatementAudit.lean](StatementAudit.lean) expands the definitions of size, alphabet, solution and reachability. The [guide](GUIDE.md) connects the paper to the proofs and explains the checks.

| Paper | Lean declaration in `Manuscript` | Scope |
| --- | --- | --- |
| Theorem 1 | `theorem1` | Every satisfiable quadratic system has a solution of total common word length at most $2^{O(N^{13})}$. |
| Theorem 2 | `theorem2` | A satisfiable equation admits an accepting path of length $O(N^{15})$. The directed diameter is $O(N^{16})$ for every quadratic equation. |
| Corollary 3, upper bound | `membership` | Unconditional NP membership in the formalized model. |
| Corollary 3, lower bound | `completeness` | NP-completeness assuming NP-hardness of regular-ordered satisfiability in the same model. |

The complexity statements use bit strings and first-order constructor programs with sharing. The simulation by a Turing machine is given in §3.1 of the paper. The formalization supplies its own proof of the permutation diameter bound needed in §7. Appendix B is partially formalized. Its sharper exponents are independent of the main proof and are not claimed here as unconditional Lean results.

## Reproduce the checks

Use **Lean 4.37.1** with Lake, Python 3 and a POSIX shell on macOS or Linux. The [toolchain file](lean-toolchain) selects the Lean release when using [elan](https://github.com/leanprover/elan). The project has no external Lake packages or third-party Python requirements.

From the repository root, run

```sh
python3 tools/serial_check.py --compact
```

This builds the library, checks both entry files, audits axiom dependencies, tests proof references and repeats the computations in Appendix A.3–A.5. The last line of a successful run is `Verification completed.`

The launcher runs one Lean process at a time. It requests a 2,560 MiB Lean memory limit per process and monitors resident memory. On macOS it also watches system memory pressure. If it pauses for memory, let memory pressure fall and repeat the command. Lake reuses completed modules. Diagnostics are in `.lake/serial-check.log`. The monitor samples periodically, so actual peaks can exceed its settings.

For a quick look at the statements after the build, run

```sh
lake env lean Results.lean
```

Each result reports its axiom dependencies. See [GUIDE.md](GUIDE.md) for the individual checks and the optional regeneration of certificate tables.

## Authorship and reuse

Yuki Yonemoto directed the research and selected the results and proofs for the paper. OpenAI Codex developed mathematical arguments and wrote and ran the Lean development and computational checks. The paper’s AI Usage Disclosure describes the use of Codex and Anthropic Claude during the research and preparation of the manuscript.

The code and documentation in this repository are licensed under the [Apache License, Version 2.0](LICENSE). This license does not cover the paper. Citation metadata is in [CITATION.cff](CITATION.cff).
