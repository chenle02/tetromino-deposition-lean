# Tetromino deposition in Lean

**Website: <https://chenle02.github.io/tetromino-deposition-lean/>**

Lean 4 proofs of the main results of the book *Tetromino deposition, height fluctuations and KPZ scaling* by Le Chen. The book and its source are in the repository [tetromino-deposition](https://github.com/chenle02/tetromino-deposition).

[What is proved](https://chenle02.github.io/tetromino-deposition-lean/proved.html) · [What is not proved](https://chenle02.github.io/tetromino-deposition-lean/not-proved.html) · [How to read a statement](https://chenle02.github.io/tetromino-deposition-lean/read.html) · [Axioms](https://chenle02.github.io/tetromino-deposition-lean/axioms.html) · [Credits](https://chenle02.github.io/tetromino-deposition-lean/credits.html)

The text of these pages is also in [DETAILS.md](DETAILS.md). Where another file of this repository refers to the README for results or credits, it means that file.

## How to build and check

```bash
git clone https://github.com/chenle02/tetromino-deposition-lean
cd tetromino-deposition-lean
lake exe cache get        # installs Lean, downloads Mathlib already compiled
lake build                # checks all proofs
lake env lean Audit.lean  # prints the axioms of the results
```

Requirements, times and error messages: [How to build and check](https://chenle02.github.io/tetromino-deposition-lean/build.html).

## Credits

This work builds on the work of others, and we are grateful for it. The works and what we use from them: [Credits](https://chenle02.github.io/tetromino-deposition-lean/credits.html), also in [DETAILS.md](DETAILS.md#credits).

Amy, the AI research system of Le Chen, did all the work in Lean. [AI-USE.md](AI-USE.md) names the language models and says what was checked.

Developed and verified with [lean-pkg](https://github.com/lean-pkg/lean-pkg) ([doi:10.5281/zenodo.23272098](https://doi.org/10.5281/zenodo.23272098)).

This work was completed in part with resources provided by the [Auburn University Easley Cluster](https://hpc.auburn.edu/hpc/docs/hpcdocs/build/html/easley/intro.html).

## Citing, licence, errors

Please cite the book and this repository, see [CITATION.cff](CITATION.cff). The DOI of the book is [10.5281/zenodo.25857128](https://doi.org/10.5281/zenodo.25857128) for version 1.0.0 and [10.5281/zenodo.25857127](https://doi.org/10.5281/zenodo.25857127) for all versions. The DOI of this repository is [10.5281/zenodo.25856901](https://doi.org/10.5281/zenodo.25856901) for version 1.0.0 and [10.5281/zenodo.25856900](https://doi.org/10.5281/zenodo.25856900) for all versions. The code is under the [Apache License 2.0](LICENSE). The book has its own licence in its [repository](https://github.com/chenle02/tetromino-deposition). To report an error, use one of the two issue pages named below, or write to Le Chen. The most useful report names one Lean statement and says where it differs from the book.

Questions, corrections and missed references are welcome. For anything about the mathematics or the book, please use the [issue page of the book's repository](https://github.com/chenle02/tetromino-deposition/issues). For the Lean code, please use the [issue page of this repository](https://github.com/chenle02/tetromino-deposition-lean/issues). You can also write to Le Chen at <le.chen@auburn.edu>. There is a Zulip channel for discussion of the book. Write to the same address for an invitation.
