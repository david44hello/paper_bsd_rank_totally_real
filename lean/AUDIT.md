# Kernel axiom audit

Lean reported dependencies for 28 distinct declarations in 28 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `BSDRankTotallyReal.base_bsd_rank_eq` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankTotallyReal.commuting_conjugations_elem_abelian_normal` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankTotallyReal.cor_abelian_variety_intermediate_rank` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankTotallyReal.cor_abelian_variety_twisted_bsd` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankTotallyReal.cor_cm_curves_over_cm_field` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankTotallyReal.cor_quadratic_twists_over_cm_field` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankTotallyReal.cor_real_j_and_quadratic_twists` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankTotallyReal.cyclic_perm_chars_basis` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankTotallyReal.d8_quartic_mixed_orbit_decomp` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankTotallyReal.d8_quartic_tot_imag_orbit_decomp` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankTotallyReal.equiv_of_character_eq` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankTotallyReal.isogeny_evaluation_equiv` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankTotallyReal.main_nonnormal_subextension_untwisted` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankTotallyReal.main_orbit_sum_and_untwisted_rank` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankTotallyReal.main_twisted_bsd_dg_multiplicity` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankTotallyReal.main_twisted_of_tau_rational_real_part` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankTotallyReal.non_split_q8_sign_orbits` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankTotallyReal.quartic_mixed_bsd_rank_formula` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankTotallyReal.quartic_tot_imag_bsd_rank_formula` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankTotallyReal.rat_dual_tensor_rat_real_part` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankTotallyReal.rational_char_int_linear_comb_perm` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankTotallyReal.rational_char_mem_cyclicClassFunc` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankTotallyReal.sign_orbit_char_eq` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankTotallyReal.sign_orbit_perm_iso` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankTotallyReal.systems_nonvacuous` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankTotallyReal.tensor_hom_multiplicity_sum` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDRankTotallyReal.twoTorsionSubgroup_normal_elem_abelian` | 21 | `propext` |
| `BSDRankTotallyReal.weierstrass_j_invariant_model_spec` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
