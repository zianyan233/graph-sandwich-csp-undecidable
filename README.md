# Recognizing Graph Sandwich CSPs Is Undecidable

**Answer:** No algorithm can decide, from a finite list of forbidden induced subgraphs, whether the corresponding graph sandwich problem is a CSP. This remains undecidable when every forbidden graph is point-determining.

This answers the question in Manuel Bodirsky and Santiago Guzmán-Pro, [*A CSP approach to Graph Sandwich Problems*](https://doi.org/10.1137/1.9781611978971.85), SODA 2026, using the [accepted manuscript's formulation](TARGET.md). “Is a CSP” means equality to the language of a fixed, possibly infinite, two-edge-coloured template.

## Proof

The compiler replaces each obstruction of order n with its point-determining induced extensions of order at most n+n². Avoidance of the compiled list is exactly avoidance of the original list after quotienting by equal open neighborhoods. A same-tile-type adjacency guard repairs a wheel-creation issue in Braunfeld's tiling application; the resulting graph classes have cofinal point-determining members, so joint embedding transfers both ways.

- [Paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex)
- [Target and literature check](TARGET.md) · [Independent referee audit](REVIEW.md) · [Status](STATUS.md)
- [Lean core](lean/Sandwich.lean) · [Build and axiom log](lean/build.log)
- [Exact Python compiler and replay](verification/verify.py) · [Replay log](verification/verify.log)

## Reproduce

    python3 verification/verify.py
    ./lean/check.sh
    cd paper && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex

Lean 4 and Mathlib are pinned by the toolchain and manifest in the Lean directory. If provisioning Mathlib requires a Lake update, run it under the same /tmp/math-sprint-lean-build.lock mutex used by the build script. Lean proves the new mathematical core; the guarded tiling argument and published sandwich/CSP criterion are not machine-checked end to end.

The Python CLI accepts --compile path.json, with input such as [{"n":2,"edges":[]}], and emits an equivalent finite list of point-determining obstructions. The exact compiler is exponential in the square of its maximum enumerated order; it is intended for small inputs and replay, not as an efficient algorithm.
