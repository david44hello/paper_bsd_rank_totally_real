# Partial Lean 4 Formalization

**Status: Partial formalization (full formalization forthcoming).**

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_bsd_rank_totally_real).

This folder provides a **partial** Lean 4 formalization of *The Birch and Swinnerton-Dyer Rank Conjecture Proven Over Every Totally Real Field*: Proposition 2.2, Theorem 1.1 (untwisted rank equality, Equation (5), twisted Birch and Swinnerton-Dyer–Deligne–Gross multiplicity formula, and the Case (1) nonnormal overfield reduction), Lemma 2.1, Lemma 3.1, the Section 3.4 nonnormal quartic `D_8` formulas, Corollary 4.1 (quadratic-twist and real-`j` branches), the Section 4 CM Remark, and Corollary 4.2 (abelian varieties isogenous to products of elliptic curves).

The comparison covers **28 declarations**:
- **16 unconditional results** proved in Lean 4 / Mathlib under their stated mathematical hypotheses (14 supporting mathematical results and 2 standalone checks: Lemma 3.1 on the non-split central extension `Q_8` and synthetic interface model-consistency witnesses);
- **12 conditional paper deductions** stated over abstract arithmetic interfaces (`BSDRankTotallyReal/Defs/BSDInterfaces.lean`, `Defs/IsogenyAlgebra.lean`, `Defs/QuarticD8.lean`).

All 28 declarations use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero computational premises. However, the 12 conditional deductions assume **steps proved in this paper itself** (25 of 62 grouped hypotheses, audited independently) alongside separate cited external results, earlier papers of the author, and standard arithmetic facts; arithmetic realization of the interfaces is not formalized in Lean.

## Steps of This Paper Assumed by the Partial Formalization

The following deductions of this paper are currently assumed as explicit structure fields rather than proved in Lean (affecting all 12 conditional statements):

1. **Modularity completion matching (§2):** checking that supplied cuspidal parameters satisfy Chandler's completion criterion (`IsModular` shared by `chandler_modular`, `oai030_modular`, `baseChange_modular` in `BSDInterfaces.lean`).
2. **Uniform potential modularity realization and cyclic specialization (§2):** choosing a single normal closure, taking symmetric power one, and specializing solvable subgroups to cyclic ones with matching arithmetic data (`goel_pm_realization` in `BSDInterfaces.lean`).
3. **Scalar-extension rank identities and permutation-twist L-order formulas (§§2–3):** identifying downstairs ranks with invariant dimensions upstairs and equating fixed-field and intermediate-field L-orders with permutation-twist / induced orders (`rk_base_eq`, `rk_cyc_eq`, `rkSubfield_eq_invariants`, `ordL_cyc_eq`, `ordLSubfield_eq_perm`, `ordLOver_eq_ind` in `BSDInterfaces.lean`).
4. **Complex conjugation, central-order duality, and quadratic-twist sign laws (§3):** complex conjugations fixing the real normal closure, equality of dual central L-orders, induced sign-twist L-order formula, and twist-rank eigenspace identification (`hConj_mem`, `ordLRep_dual`, `ordL_ind_sign`, `rk_twist_eq_eigenspace` in `BSDInterfaces.lean`).
5. **Nonnormal overfield Case (1) construction (§3):** abelianness and restriction maps on conjugate extensions, joint faithfulness on the compositum, and construction of the Case (1) system preserving order and rank (`instConjGrp`, `resHom`, `resHom_joint_faithful`, `toSystem` in `BSDInterfaces.lean`).
6. **Dihedral quartic arithmetic realization (§3.4):** realizing the quartic example as a dihedral system with the specified subgroup `A` (`sys`, `hA_eq` in `BSDInterfaces.lean`).
7. **CM normal-closure descent and real root of the class polynomial (§4):** elementary abelian structure and conjugation generation of the CM normal closure, Case (1) system for `E_0`, sign-twist order and rank matching over `M`, canonical-model quadratic-twist descent, and existence of a real root of the class polynomial (`hB_elem`, `hG_gen`, `sysE0`, `ordLE_M_eq`, `rkE_M_eq`, `twistOfCanonicalModel`, `realRoot`, `realRoot_root_classPoly` in `BSDInterfaces.lean`).
8. **Product-isogeny Hom-space and twisted cohomology L-order identities (§4):** identifying rational Hom spaces with column spaces, Galois equivariance and column splitting of evaluation, direct-sum additivity of twisted cohomology L-orders including bad primes, and elliptic-factor L-order identification (`homColEquiv`, `evalAct_equivariant`, `evalAct_col_compat` in `IsogenyAlgebra.lean`; `ordLH1_directSum_factors`, `ordLH1_factor_eq` in `BSDInterfaces.lean`).

Separately from the paper's own steps above, the interfaces also take cited external results (Chandler 2026, OpenAI 2026, Sutherland 2023), earlier papers of the author (Goel Dec 17, 2026; Goel Dec 20, 2026), and standard Galois/Artin/Mordell–Weil/Tate-module facts as explicit fields. See [WHAT_TO_READ.md](WHAT_TO_READ.md) for the statement-by-statement map and verification record (note: `WHAT_TO_READ.md` preserves the earlier v2 file and has not yet been rewritten to separate own-paper steps from external inputs; this `README.md` supersedes its scope summary).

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
