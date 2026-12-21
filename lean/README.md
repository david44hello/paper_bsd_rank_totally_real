# Lean 4 Formalization

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_bsd_rank_totally_real).

This folder formalizes the main theorems and corollaries of *The Birch and Swinnerton-Dyer Rank Conjecture Proven Over Every Totally Real Field*: Theorem 1.1 (untwisted rank equality, Equation (5), twisted Birch and Swinnerton-Dyer–Deligne–Gross multiplicity formula, and the Case (1) nonnormal overfield reduction), Lemma 2.1, Proposition 2.2, Lemma 3.1, the Section 3.4 nonnormal quartic `D_8` formulas, Corollary 4.1 (quadratic-twist and real-`j` branches), the Section 4 CM Remark, and Corollary 4.2 (abelian varieties isogenous to products of elliptic curves).

The comparison covers 28 declarations: 12 paper deductions with explicit outside inputs and 16 unconditional results proved in Lean 4 / Mathlib under their stated mathematical hypotheses (14 supporting mathematical results and 2 standalone checks: Lemma 3.1 on the non-split central extension `Q_8` and synthetic interface model-consistency witnesses). All 28 declarations use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero computational premises. External published/preprint results (Chandler 2026, OpenAI 2026, Goel December 17, 2026, Goel December 20, 2026, Sutherland Fall 2023) and standard Galois/Artin/Weierstrass/isogeny formalism enter explicitly as structure hypotheses; arithmetic realization of these interfaces remains outside Lean.

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for the proof guide, scope of each claim, external inputs, and verification record.

## How to verify

Install Lean via `elan` (the toolchain is pinned in `lean-toolchain`) and run from the `lean/` directory:

```bash
bash scripts/check.sh
```

The command exits 0 and ends with:

```text
Audited 28 distinct declarations across 28 mapped rows (0 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
