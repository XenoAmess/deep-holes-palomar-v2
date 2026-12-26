# Minimum Area and Extremal Configurations of Polyominoes with Deep Holes

Jin Xu · [Preprint v2 and the original Lean archive](https://doi.org/10.5281/zenodo.25649331)

For every positive integer h, the least occupied area for h deep holes is
**3h + 2⌈2√h⌉ + 1**. A hole must avoid even corner contact with the exterior
and every other hole. Additional shallow holes are allowed. Equality forces
single-cell holes and an interval condition on their vertices. At fixed
area a maximizing polyomino has only five possible individual deep-hole
shapes, with an exact feasibility test for each one.

## Reading the verification

Start with the planar statements in DeepHoles.lean. Coordinates index
closed unit squares by their lower left corners. A polyomino is nonempty
and edge-connected. The topology lemmas identify bounded components and
frontier disjointness with the corresponding grid conditions.
Theorem 1.2 asks for each shape separately. Its examples need not be
realized simultaneously. Appendix A concerns the printed counts in
Baralić and Uppal, [arXiv:2601.06840v1](https://arxiv.org/abs/2601.06840v1).
The proofs compare the transcribed formulas. The reference check and
exploratory computer tests are separate from the Lean proofs.

Run the following with the pinned Lean and Mathlib dependencies.

~~~sh
lake exe cache get
lake build Solution Challenge
lake comparator --json
~~~

Challenge.lean imports only Mathlib and states the targets without their
proofs. Its placeholders are intentional. Solution.lean imports the actual
proofs, with no placeholders. The development comes from the 61 Lean
modules in deep-holes-v2.zip. Each now uses the Lean module system. The
rectangle definition Rows.rect is exposed so that the definition of
Rows.block can use it in both modules. The independent statement file gives the numeral 2 in g its explicit Lean instance to preserve the original name of the compiler-generated proof. The mathematical statements and
proofs are unchanged. The comparator accepts only propext, Classical.choice
and Quot.sound. It compares all 335 named public theorems. Of these, 172
are listed directly in the preprint's claim index. The inclusive dependency
closure contains 324. The remaining 11 are independently proved companions.
The alignment entries in formalization.yaml include all 335.

OpenAI Codex contributed to the research, proofs, experiments, figures,
manuscript, statement extraction, review and verification setup. See
formalization.yaml for attribution. This MIT-licensed repository is a
verification snapshot. A mechanical check does not imply registration
or journal peer review.

## Guide to the statements

All names in the table are in the DeepHoles namespace. The source lines
refer to manuscript/main.tex in the deposited archive.

| Group | Result | Source lines | Direct declarations |
|---|---|---|---|
| T | Lemma 2.1. Planar complement, connected interior, boundedness, frontier contact, count | 63–71, 157–180 | `poly_iff_isConnected_interior`, `bounded_component_iff`, `frontier_disjoint_iff`, `existsUnique_unbounded_component`, `deep_iff_planeDeep`, `has_iff_planeDeep`, `exact_iff_planeDeep` |
| L | Lemma 2.2. Two one-step expansions and equality | 182–216 | `verts_bound`, `dil_bound`, `dil_eq_iff`, `dil_rows`, `verts_eq_iff` |
| K | Lemma 2.3. Rank packing and parity at equality | 229–244 | `pick_cells`, `packing`, `packing_sum`, `packing_full`, `packing_all` |
| M | Theorem 1.1. Minimum for at least and exactly h, pure realizations and inverse | 35–86, 99–101, 218–227, 246–295 | `area_lower`, `exists_seed`, `attain`, `pure_area_iff`, `exact_area_iff`, `planar_area`, `planar_exact`, `planar_max`, `capacity_small`, `ordinary_seven_lower`, `ordinary_seven_minimum`, `connected_run_bound`, `ordinary_run_charge`, `ordinary_corner`, `ordinary_example`, `SeparatedFamily.shell_union`, `outside_dil_ray`, `rings_exact`, `mixed_rings_exact`, `elbow_shell`, `numerical_thresholds`, `capacity_density` |
| E | Theorem 3.1. All minimizing configurations and absence of other holes | 297–315, 336–345 | `extremal_iff_intervals`, `planar_extremizers`, `Pattern.even`, `seed_poly`, `extremal_holes`, `deep_singleton_iff` |
| X | Lemma 3.2. Full rows and columns and uniqueness of the tiling | 313–335 | `cross_bounds`, `connected_of_cross`, `separated_verts_injective`, `verts_eq_iff`, `edge_connected_of_cross`, `full_cross` |
| U | Theorem 3.3. Lattice congruence, square or consecutive product | 347–403 | `congruent_iff_sqDist`, `centers_of_rectangle`, `exists_seed_pair`, `nonunique_partial`, `unique_full`, `uniqueness`, `LatticeMotion.parityClasses_card`, `congr_centers_parity_card`, `Rows.block_parity`, `Rows.array_parity`, `Rows.array_parity_counts`, `Rows.partial_parity_counts`, `FigureOne.expands`, `FigureOne.minimizers`, `FigureOne.noncongruent` |
| D | Theorem 4.1. Reconstruction and surplus bound for every maximizer | 405–437 | `witness_iff_family`, `projection_increment`, `projection_budget_full`, `capacity_slack`, `maximizer_iff`, `adjacent_thresholds`, `surplus_interval` |
| S | Theorem 4.2. Every maximizing deep hole has at most four cells, sharp | 439–463 | `large_hole_threshold`, `maximizer_hole_size`, `planar_small_holes`, `four_example`, `sharp_four` |
| R | Theorem 5.1. Exact minimum with one prescribed subrectangle, also realized as a whole deep hole | 473–558 | `verts_rectAt`, `box_packing`, `box_lower`, `boxHalf_optimal`, `boxHalf_attain`, `box_cost_iff`, `box_ideal`, `Grid.layout_pack`, `Grid.layout_rows`, `Grid.layout_cols`, `Grid.layout_connected`, `box_ring`, `box_deep_iff`, `box_ordinary_iff`, `pure_rectangle_iff`, `rectangle_area_iff`, `planar_rectangle`, `box_unit`, `root_rounding`, `quotient_rounding`, `half_rounding`, `box_half_formula` |
| L3 | Lemma 5.2. The L-shaped triomino, its rank bound and both sharp layouts | 560–718 | `ell_description`, `elbow_shape`, `elbow_verts`, `ell_packing`, `ell_lower`, `hole_ring`, `ell_attain`, `ell_odd`, `mem_indices`, `stripe_pack`, `mem_field`, `ell_even`, `place_bounds`, `places_upper`, `ell_at_area`, `ell_odd_exact`, `ell_even_exact`, `figure_two_layout`, `figure_two_panels`, `figure_two_holes`, `figure_two_maximizer` |
| F | Theorem 1.2. Five possible individual shapes and exact areas for each, including the four-cell criterion | 116–152, 465–471, 720–744 | `four_is_square`, `partial_slack`, `box_four_iff`, `four_at_area`, `planar_four_at_area`, `square_examples`, `five_shapes`, `rect_possible_iff`, `rect_rotate`, `unit_at_area`, `domino_at_area`, `bar_at_area`, `ell_at_area`, `single_hole_spectrum`, `spectrum_examples`, `congruent_rectAt`, `congruent_rectAt_swap`, `congruent_elbow`, `five_shapes_congruent`, `maximizer_hole_congruent`, `places_floor` |
| C | Theorem A.1. All relaxation gaps and step-three progressions | 747–809 | `upper_spec_real`, `upper_spec`, `capacity_spec_ceil`, `capacity_bounds`, `capacity_gap_iff`, `block_coordinates`, `capacity_gap_offsets`, `capacity_floor_by_offsets`, `continuous_interval`, `inverse_indicator`, `square_threshold`, `gap_row_one`, `gap_row_two`, `gap_row_three`, `gap_row_four` |
| B | Corollary A.2. Conflict with Theorem 6.8 and validity of 6.7 | 811–849 | `conflict68_iff`, `capacity67_floor`, `conflict68_values`, `first_conflict68`, `at_33`, `upper_33` |
| P | Proposition A.3. Construction 3.1 counts, Proposition 3.1 inequality and Proposition 6.10 | 850–905 | `capacity_block_iff`, `construction31_counts`, `prop31_correction`, `prop610_correction`, `block_thresholds`, `block_threshold_endpoints`, `block_threshold_step`, `capacity_short`, `construction31_overlap`, `prop31_sharp`, `prop31_equality_witness` |
