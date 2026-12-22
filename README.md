# Restricted Turán problems in hypergraphs

Lean 4 companion to two manuscripts by Wanfang Chen and Junpeng Zhou.

| Manuscript | Lean sources |
| --- | --- |
| *Turán problems in non-k-partite hypergraphs* | [Main proofs](Paper37A.lean), [general cores](Paper37ACores.lean), [graph comparisons](Paper37Graphs.lean) |
| *Turán problems in non-2-colorable hypergraphs* | [Main proofs](Paper37B.lean), [stability](Paper37BStability.lean) |

[Vertex-deletion estimates shared by both papers](Paper37Cost.lean)

## Verification

The project pins Lean and Mathlib in [lean-toolchain](lean-toolchain) and [lakefile.toml](lakefile.toml). Run **lake build** from the repository root. On Windows, **./Verify.ps1** reruns the source and dependency checks.

The papers' mathematical hypotheses appear in the formal statements. The recorded dependency audit uses the standard Lean axioms and contains no local postulates or unfinished proofs.

- [Theorem index and statements (Chinese)](MainResults.zh-CN.md)
- [Proof scope and verification details (Chinese)](README.zh-CN.md)
- [Machine-readable audit](verified/audit.json) and [kernel replay log](verified/kernel.log)
