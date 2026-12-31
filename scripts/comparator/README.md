# Checking the comparator inputs

Run the following commands from the package root after building the library.

```sh
lake build Challenge Solution
lake env lean --run scripts/comparator/CheckFidelity.lean
lake env python3 scripts/comparator/test_fidelity.py
```

`ChallengeDefs.lean` imports only Mathlib. It contains copies of the
definitions needed to state the 25 results, under `TetrominoDepositionDefs`.
`Challenge.lean` imports those definitions and leaves each proof as a
`sorry` for the comparator. `Solution.lean` independently supplies the
proofs under the same theorem names. It imports the definitions and the
original library. In particular, it proves that the two route predicates
agree, that scores agree for a fixed output, and that the two recursive
readers agree at every finite depth.

The fidelity check loads the challenge and the original library together.
It compares the types and bodies of the copied definitions, the inductive
declarations and their constructors and recursors, and the types of the
25 theorems. It aligns namespaces and universe parameters, drops elaborator
metadata, and compares generated auxiliary proofs by their propositions.
The comparator checks the solutions separately.

The Python test changes a unit height increment and then adds a conjunct
to one statement. It compiles each change in a temporary directory, requires
a failure at the corresponding declaration, and repeats the check on the
original objects.

## Reproducing the source copies

With Python 3 and PyYAML installed, run the following after building
`Solution`.

```sh
python3 scripts/comparator/generate.py
```

`CopySpans.lean` finds the library declarations reachable from the theorem
types and reports their source ranges. The generator reads the original
definitions and theorem headers from those files, qualifies names and checks
the two generated files byte for byte. Pass `--write` to regenerate them.
The bridges in `Solution.lean` are written separately, not produced by the generator.
