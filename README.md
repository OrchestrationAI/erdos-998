# Erdős Problem 998 — A Short, Lean-Verified Proof by Small Returns of an Irrational Rotation

[C. M. Hong](https://github.com/cm-hong) · [OrchestrationAI.com](https://OrchestrationAI.com) · [ORCID](https://orcid.org/0009-0008-3012-2822)

[Paper and original Lean archive](https://doi.org/10.5281/zenodo.25678748) · [Problem 998](https://www.erdosproblems.com/998) · [Research catalogue](https://github.com/OrchestrationAI/mathematics)

## Result

For an irrational rotation, the visit discrepancy of a half-open interval is eventually bounded exactly when its length is an integer linear combination of the rotation angle and one. Both endpoints can lie outside the orbit. The proof also characterizes the allowed return windows for tolerances up to one third and bounds the discrepancy by the tolerance divided by the window width.

The length criterion holds for 0 ≤ u < v ≤ 1. A separate example refutes the assertion that each endpoint must itself be on the orbit. The window result assumes positive width and tolerance 0 < c ≤ 1/3.

## Formal statements and proofs

[Challenge.lean](Challenge.lean) gives the definitions and statements. Its `sorry` placeholders are the targets for comparison. [Solution.lean](Solution.lean) contains the proofs, adapted from `Book998.lean` in the Zenodo archive by adding a module header and public imports and declarations.

[comparator.json](comparator.json) selects these declarations for checking.

- `Book998.erdos_998`
- `Book998.both_endpoints`
- `Book998.window_iff`
- `Book998.discrepancy_of_window`

## Reproduce the comparison

With Git and Elan installed, run these commands from the repository root. The project pins Lean 4.37.1 and Mathlib v4.37.1.

```sh
lake exe cache get
lake build
lake comparator
```

See [GitHub Actions](https://github.com/OrchestrationAI/erdos-998/actions) for the status of the Palomar mechanical preflight. The original audit logs are in the published archive. A successful preflight is separate from registry review and registration.

## Prior work and credits

H. Kesten, [On a conjecture of Erdős and Szüsz related to uniform distribution mod 1](https://doi.org/10.4064/aa-12-2-193-212). The paper also cites [an earlier Lean formalization](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos998.lean).

C. M. Hong directed and reviewed the research. Orchestration AI, Orly AI, Anthropic and OpenAI assisted with proofs, literature searches, computation and drafting. See [formalization.yaml](formalization.yaml) for the scope and provenance of this project.

[Creative Commons Attribution 4.0 International](LICENSE)
