# Contributing

Use the pinned Lean toolchain and Lake manifest. For mathematical changes, state the
range of parameters, the normalization, and the relation to the cited manuscript item.
Keep both forced choices in the hook example covered by the comparison tests.

Keep general mathematics in `SymmetricFunctions`. A paper module can import the public
`Core` and `Models` entries and other modules in the same paper. Maintain the independent
Mathlib-only specification on both sides of the comparator. Any change to a definition
or to the list of targets deserves separate mathematical review.

After editing the source, run `python3 Verification/generate_audit.py --write` and
`python3 Verification/indices.py --write`. Review the resulting diffs. Refresh the
file hashes in `audit/library.sha256` only after reviewing the changes to the library.
A change in scope may require an explicit update to the inventory or mapping checks.
Never weaken a type guard merely to obtain a successful build.

Run the [verification steps](docs/VERIFICATION.md) on a clean commit. Report separately the
build, axiom audit, comparison, kernel runs and controls that were actually executed.
