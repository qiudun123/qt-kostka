# A combinatorial formula for modified $(q,t)$-Kostka polynomials, in Lean 4

**Version 1.0.0** · [Citation](CITATION.cff) · [Manuscript index](docs/MANUSCRIPT.md)

[Feng Gu](mailto:fgu@mail.nankai.edu.cn) · [Peter L. Guo](mailto:lguo@nankai.edu.cn) · [Dun Qiu](mailto:qiudun@nankai.edu.cn) · [Minhao Zhang](mailto:carpentercheungmath@gmail.com)

Center for Combinatorics, LPMC, Nankai University, Tianjin 300071, P. R. China

This repository contains a Lean 4 proof of the odd-filling and standard-tableau formulas for
$\widetilde K_{\lambda\mu}(q,t)$, with the refined Schur expansion, the underlying Hecke
module results and the interpolation argument. The numbering follows `qtkostka3.tex`.

For a tableau $T$ of shape $\lambda$, the construction deletes earlier descent multisets and
matches the sorted lists at the cocharge of $T$. Write $D_\mu(T)$ for its assigned set.
The result is

$$
\widetilde K_{\lambda\mu}(q,t)
 =\sum_{T\in\mathrm{SYT}(\lambda)}
 q^{\mathrm{cocharge}(T)-c_\mu(D_\mu(T))}
 t^{a_\mu(D_\mu(T))}.
$$

The proof gives the bound $c_\mu(D_\mu(T))\leq\mathrm{cocharge}(T)$ before taking powers.
Both partitions range over all partitions of the same size.

The [index](docs/MANUSCRIPT.md) covers 39 numbered results and claims, including both
statements of the bijection in Theorems 1.10 and 6.3. They share a proof. The
[hook example](docs/SEMANTICS.md#the-hook-example) includes the two forced choices
and the count $13+12=25$.

## Read the mathematics

| Question | Start here |
|---|---|
| What is being proved independently of the proof library? | [Mathlib-only challenge](comparator/Challenge.lean) and [solution](comparator/Solution.lean) |
| How is the modified basis identified? | [Algebra bridge](QtKostka/AlgebraBridge.lean) |
| Does the parity rule use the original exchanges and colors? | [Incidence and list bridge](QtKostka/WordBridge.lean) |
| Where are the two main formulas? | [Odd fillings](Papers/QtKostka/OddFormula.lean) and [standard tableaux](Papers/QtKostka/TableauFormula.lean) |
| What does the bijection preserve? | [All weak compositions](Papers/QtKostka/TableauBijection.lean) |
| Which proof corresponds to a particular step? | [Manuscript index](docs/MANUSCRIPT.md) and [proof guide](docs/PROOF.md) |
| Which conventions, ranges and exceptional cases matter? | [Semantic review](docs/SEMANTICS.md) |
| How are the modules organized? | [Architecture](docs/ARCHITECTURE.md) and [API examples](docs/API.md) |

## Build and check

Install Lean through elan, Python 3.11 or later and Git. The toolchain is pinned to Lean 4.35.0.
Run the following commands at the repository root.

```sh
lake exe cache get
lake build
lake env lean Examples/ReadResults.lean
bash Verification/run.sh
```

The last command performs a clean package build and runs the source, type, dependency and axiom
audits. In a Git checkout it requires a clean working tree. It can also run on a source archive.
For the additional checks on Linux with working bubblewrap, run

```sh
lake comparator
python3 scripts/replay.py
```

The first command checks the 13 challenge statements. The second exports all 6,808 named
declarations in the proof tree, checks the same challenge against that packet and runs six
checkers on the proof packet. It requires a successful clean audit of the same sources.
[Verification details](docs/VERIFICATION.md) explain the checks, resource options and controls.

The only unfinished proof terms in the distribution are the deliberately isolated statement
holes in `comparator/Challenge.lean`. No proof imports that module. The approved axiom set is
`propext`, `Classical.choice` and `Quot.sound`. The challenge has no definition holes.

## Acknowledgments

The authors acknowledge the contributions of several versions of ChatGPT to the
mathematical ideas in the paper and take responsibility for the work. OpenAI Codex
assisted with the Lean formalization, verification and documentation.

## License

[Apache-2.0](LICENSE). See [NOTICE](NOTICE), the [pinned dependencies](docs/DEPENDENCIES.md)
and [contribution guidelines](CONTRIBUTING.md).
