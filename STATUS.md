STATUS: SOLVED

**Lane 18.** The exact SODA 2026 open question has a negative answer: recognizing whether a graph sandwich problem is a CSP is undecidable uniformly in its finite forbidden induced subgraphs, even when every forbidden graph is point-determining.

- [Target and prior-art audit](TARGET.md): accepted manuscript §9, p. 27, third bullet; v2 §10, second bullet. No prior answer or recorded collision found as of 2026-12-15 UTC.
- [Full proof](paper/main.pdf): bounded obstruction compiler, joint-embedding transfer, guarded tiling reduction and application of the CSP characterization.
- [Independent referee](REVIEW.md): passed after repairing the unguarded wheel step; no unresolved mathematical gaps identified.
- [Lean build and axiom audit](lean/build.log): exit 0, no proof holes, only propext, Classical.choice and Quot.sound across the nine audited declarations. The Lean scope is the new core, not an end-to-end formalization of the literature inputs.
- [Exact replay](verification/verify.log): exit 0; 1,100 input graphs, 25,587 bounded witnesses, 13,200 compiler comparisons, and adversarial cofinality and wheel regressions.
- Local delivery only: no push, remote repository creation, or email.
