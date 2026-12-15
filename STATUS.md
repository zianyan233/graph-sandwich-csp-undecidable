# Verification scope

The [preprint](paper/main.pdf) proves undecidability, including the point-determining restriction. Lean checks the compiler, the embedding argument under the stated cofinality assumptions, and an abstract consequence of the tile guards. The guarded tiling construction and use of the CSP characterization are paper proofs. See [axiom audit](lean/axioms.log). The internal review does not constitute external peer review.

Commands from repository root:

`python3 -I -B verification/verify.py`

`(cd lean && lake exe cache get)`

`bash lean/verify.sh`

`(cd paper && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex)`
