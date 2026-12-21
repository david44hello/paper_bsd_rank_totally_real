# Comparator Challenge

This folder holds the independent statement challenge (`Challenge.lean`), workspace manifest (`lakefile.toml`), and configuration (`comparator.json`) for checking all 28 declarations in `../lean/` with `lake comparator` (`permitted_axioms = ["propext", "Classical.choice", "Quot.sound"]`). Because `comparator/` is shipped as a sibling directory alongside `lean/` without duplicating the Lean library source or toolchain pin, combine the two folders into a single staging workspace before running `lake comparator`.

## Tested Staging Commands

From the repository root:

```bash
mkdir -p comp_stage/.lake
cp -a lean/lean-toolchain lean/lake-manifest.json lean/BSDRankTotallyReal.lean lean/BSDRankTotallyReal comp_stage/
cp -a comparator/lakefile.toml comparator/Challenge.lean comparator/comparator.json comp_stage/

# Optional: hard-link a local read-only Lean v4.35.0 / Mathlib v4.35.0 package cache
# on the same filesystem (without mutating the shared pool); otherwise omit these two lines
# so Lake fetches packages normally.
# cp -alT -- "$POOL" comp_stage/.lake/packages
# find -P comp_stage/.lake/packages -type d -exec chmod u+w -- {} +

cd comp_stage
# Ensure the Lean v4.35.0 toolchain bin/ is on PATH so bundled nanoda_bin, lean4lean,
# leanchecker-paranoid, con-leche, and con-ron are resolved:
export PATH="$(dirname "$(elan which lean)"):$PATH"

lake --no-cache build BSDRankTotallyReal Challenge
lake comparator --config=comparator.json
lake comparator --paranoid --config=comparator.json
```

To run standalone `nanoda 0.4.32`, create a scratch copy `comparator_nanoda0432.json` of `comparator.json` with `"enable_nanoda"` omitted (or `false`) and add `"external_kernels": { "nanoda": ["<path-to-nanoda-0.4.32-bin>"] }`, then run:

```bash
lake comparator --config=comparator_nanoda0432.json
```

## Modes Checked

All three comparator configurations passed on 28 targets and their dependencies (`Your solution is okay!` on every run; stage build `0:56.97`, peak RSS `1.69 GiB`):

- **Standard mode** (`lake comparator --config=comparator.json`, `2:06.78`, `2` invocations): Lean default kernel (`bf8d54e4`) and bundled `nanoda` (`cbf13950`).
- **Paranoid mode** (`lake comparator --paranoid --config=comparator.json`, `4:57.88`, `7` invocations across `6` distinct binaries): Lean default kernel (`bf8d54e4`), Lean paranoid kernel `leanchecker-paranoid` (`ca74d1e9`), `lean4lean` (`baaec030`, `35,112` declarations), bundled `nanoda` (`cbf13950`, run twice), `con-leche` (`23a32522`, `35,115` declarations with `--verified`), and `con-ron` (`60f4ca9f`, `35,115` declarations with `--verified`).
- **Standalone `nanoda 0.4.32` mode** (`lake comparator --config=comparator_nanoda0432.json`, `1:55.82`, `2` invocations): Lean default kernel (`bf8d54e4`) and standalone `nanoda 0.4.32` (`9b5b5be4`, commit `3a3b9bb9`).

The logs record 11 checker invocations across seven distinct binaries or modes. Paranoid mode ran bundled NanoDa twice. The bundled and standalone versions use the same implementation, and Lean default and paranoid are two modes of Lean's kernel; no separate whole-library export was run beyond the 15-module native replays and the 28 target exports and their dependencies. A changed-statement negative control tampering `base_bsd_rank_eq` in `Challenge.lean` was rejected (`exit 1`).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
