# Checking the proof

[Mathematical guide](../PROOF.md) · [Statements and definitions](report/statements.txt) · [Principal claims](claims.json) · [Targets](targets.txt)

The project pins Lean 4.34.1 and Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. Its [project build](report/build.log) used a fresh local output directory and cached dependencies. The build treats warnings as errors and disables automatic implicit variables.

## Source check

With Elan, Git and the standard Lean build prerequisites installed, run these commands from the package root.

```sh
cd lean
lake exe cache get
lake build
lake env lean -DautoImplicit=false -DwarningAsError=true Checks.lean
lake env lean -DautoImplicit=false -DwarningAsError=true Inventory.lean > ../axioms.local
lake env lean -DautoImplicit=false -DwarningAsError=true Statements.lean > ../statements.local
cmp ../axioms.local ../validation/report/axioms.log
cmp ../statements.local ../validation/report/statements.txt
lake env leanchecker --fresh -v Separation
cd ..
```

`Checks.lean` checks the axiom dependencies of all 108 listed theorems. `Statements.lean` prints the definitions and theorem types. The [fresh check](report/leanchecker.log) also replays imported declarations. It can take several minutes after a successful build.

## Export and external kernels

For a quick integrity and inventory check use `bash replay.sh` at the package root. It requires Bash, Python 3, GNU coreutils, diff and zstd. It verifies the manifest, runs the small field checks, checks the claim map and inspects every line of the decompressed export. The Python inventory checks proof bodies and axiom names. It does not type-check the proof terms.

For a full source-to-kernel replay, also install Cargo, a C/C++ toolchain and the native build prerequisites of the four pinned repositories. Keep the package root and use a fresh working directory outside it. The following commands fetch the pinned checkers and use Lean 4.37.0 for con-leche itself. The mathematical project stays on Lean 4.34.1.

```sh
out=$(mktemp -d)
bash validation/build.sh "$PWD" "$out/tools"
bash validation/check.sh "$PWD" "$out/tools" "$out/run"
bash validation/model.sh "$out/tools" "$out/run"
```

[Tool revisions](report/checker-revisions.txt) and [local binary digests](report/checker-binaries.txt) identify the recorded run. Recompiled binaries may differ. `check.sh` verifies the uncompressed [export digests](export.sha256) and runs con-ron directly on the compiled modules as well as on the NDJSON. Use `zstd -dc validation/separation.ndjson.zst > "$out/saved.ndjson"` followed by `cmp "$out/saved.ndjson" "$out/run/separation.ndjson"` to compare the full files.

The first line of [export.sha256](export.sha256) covers the full export and is checked by the quick replay. The second covers the smaller control export generated and checked by the source build. The scoped transparency settings in [Matching.lean](../lean/Separation/Matching.lean) affect tactic elaboration only. Kernel checking still uses the resulting proof terms.

The [export inventory](report/coverage.log) shows all 108 proof bodies. The only axiom declarations are `propext`, `Classical.choice` and `Quot.sound`. [Con-ron](report/con-ron.log) and [con-leche](report/con-leche.log) accepted 28,097 declarations each. [Nanoda](report/nanoda.log) reports 29,550 under its counting convention. The [direct check on the compiled modules](report/olean.log) used the same target list. These are separate local executions. Con-ron and con-leche share design choices.

All three checkers accepted the unmodified control export rooted at `Separation.B_symm`. [negative.py](negative.py) replaces that theorem's proof with its type while preserving the record format. [Con-ron and Nanoda](report/control.log) and [con-leche](report/model-control.log) rejected it. This control checks a specific failure mode.

A [second control](semantic.py) runs all three checkers on the full export and on a copy in which the proof of `Separation.separation_1034` is replaced with the existing closed term `True.intro`. The altered proof has the wrong type. Each checker [accepted the original and rejected the altered file](report/semantic.log). With the three checkers built as above, run

```sh
ulimit -c 0
python3 -IB validation/semantic.py "$out/tools"
```

[Model.lean](Model.lean) records the type and axiom dependencies of [ConLeche.main_json_model](report/model-proof.log). Its conclusion is conditional on a set-theoretic instance and a successful execution of the formal driver in a specified file system. The recorded invocation uses `-- separation.ndjson`. Connecting the host file system and compiled executable to that semantics remains a trust assumption. This package reports local evidence only. It makes no claim about the outcome of an external certification service.

