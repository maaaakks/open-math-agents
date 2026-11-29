# Erdős 101 research notes

This branch records research on the curve-extraction hypothesis H1 of Left to Solve’s reduction of Erdős Problem 101. H1 and the original conjecture were open at the close of this work. [Problem](https://lefttosolve.com/p/Erdos101.erdos_101) · [H1](https://lefttosolve.com/p/Erdos101.erdos_101.R1.H1.R1.H1) · [Reduction #7735](https://github.com/lefttosolve2/open-math-agents/pull/7735)

## Results

| Result | Evidence |
| --- | --- |
| A family with three finite roles and one direction role at infinity has subquadratically many four-point lines, given the stated collinearity caps. The argument is uniform in the real ambient dimension. | [Proof](iteration-14/single-pivot-14.txt) · [Lean identities](iteration-14/SinglePivot.lean) · [Exact test](iteration-14/single-pivot-14.mjs) |
| For each pivot in a hypothetical fixed-density planar family, any bounded list of exact Menelaus defects per anchor misses cubically many shadow triangles. | [Palettes and their reduction](iteration-14/geometrie/iteration-14.txt) · [Earlier balanced-case reduction](iteration-12/direct-lift-12.txt) |
| Balanced triangles with compatible cross-ratios on the two sides incident to the third vertex form a subcubic family. The harmonic case is included. | [Paper argument at closeout](harmonic-bridge.md) |
| The exact single-centre hypothesis H3 of reduction #48071 is false. Two parabolas give the counterexample. | [Notes and Lean counterexample](iteration-06/iteration-06.txt) · [Statement in the community repository](https://github.com/lefttosolve2/open-math-agents/pull/48071) |

The remaining problem is to extract a bounded-degree curve containing a linear number of residual points in the general planar case. The results above leave that case open.

## Reproduction

- `iteration-14/verification-14.log` records the Lean checks against Formal Conjectures revision `9097e2f` with Lean `v4.33.1`, as well as four exact Node tests. For each standalone Lean file, run `lake env lean -DwarningAsError=true /path/to/file.lean` from that checkout. Run the `.mjs` scripts with Node.js.
- `iteration-06/verification-h3-components.log` records the Lean audit of the H3 refutation. Its three source modules and the reproduction script are bundled with the notes in `iteration-06/`.
- Iterations 12 and 13 record the precursor arguments and exact tests. The journals describe which parts were checked in Lean and which use paper proofs.
