# Leash Proof Chain — Kernel-Verified Dependency Graph

Every theorem listed below is formally verified in Lean 4 (`v4.37.0-rc1` + Mathlib) with **zero `sorry`**, **zero warnings**, and axioms restricted to `[propext, Classical.choice, Quot.sound]`.

---

## 1. End-to-End Dependency DAG (`PROVEN`)

```text
  Recurrence: 2 * y (t + 1) = 3 * y t + ε t   (ε t ≤ 1, y 0 ≥ 1)
       │
       ├──► orbit_kernel_divisibility (2^L * Z_L(c) = 3^L * Z_0(c), 2^L ∣ Z_0(c))
       │         │
       │         ├──► bordered_det_dvd_two_pow           [Group 4a]
       │         │      bordered_matrix_det_dvd_two_pow  [Group 4a' — Laplace Matrix.det]
       │         │      (arbitrary idx : Fin (L+1) → ℕ; |det| < 2^L ⇒ det = 0)
       │         │
       │         ├──► sharpened_theorem_C_branch1        [Group 2a]
       │         │      (Z_0(c) ≠ 0 ⇒ 2^(L+r-1) ≤ r * B * 3^(r-1) * (y 0 + 1))
       │         │
       │         └──► filtration_lambda_00_iff           [Group 3]
       │                (c = (2S-3I) q ⇒ P_c(3/2)=0 ∧ (q ∈ ker(W^+_{L,r}) ↔ c ∈ Λ_0))
       │                        │
       │                        ▼ (+ div_two_X_sub_three_linf_contraction [Group 1] + mahler_tail_exists [Group 2b'])
       │                sharpened_theorem_C_combined     [Group 1+2+3 End-to-End]
       │                (automatic recursive descent to primitive core c^* ∉ Λ_00, L^*+r^* = L+r)
       │                        │
       │                        ├──► Branch 1: sharpened_theorem_C_branch1           [Group 2a]
       │                        └──► Branch 2: sharpened_theorem_C_branch2_from_rec  [Group 2b'']
       │                               (Z_L = 0, P_c(3/2) ≠ 0 ⇒ (3/2)^L ≤ r * B * 2^(r-1))
       │                                       │
       │                                       ▼
       │                        sharpened_theorem_C_threshold                        [Group 2c]
       │                        (2^1000 < 3^631, 2^271 < 3^171 ⇒ > 0.369, < 1.71)
       │
       ├──► minor_bound_singularity_rowspace             [Group 4b]
       │      (y ∈ rowspace(W_{L, L+2}) ⇒ ∃ β ≠ 0, ∑ β_j (3/2)^j = -1, det(W_{L+1,L+1}) = 0)
       │
       ├──► codim_one_rowspace_exclusion_nonzero         [Group 5a — Theorem A2]
       │      (y_i = c_0 + ∑ α_j ε_{i+j} ⇒ ∃ γ on Fin(L+2), ∑ γ_j (3/2)^j = -1/2 ≠ 0)
       │         │
       │         └──► (+ full_rank_W_L_plus_2_from_square_minor [Module #45, Thm 3C])
       │              codim_one_rowspace_impossible_at_nonsingular_minor [Module #45, Thm 3C]
       │                (det(W_{d,d}) ≠ 0, L+2 ≤ d ≤ r-2 ⇒ y ∉ rowspace(W_{L,r}) + ℚ·1_r)
       │                        ▲
       │                        │
       │              orbit_infinitely_many_nonsingular_hankel [Module #45, Thm 3B]
       │                (∀ N, ∃ d ≥ N, det(W_{d,d}) ≠ 0; via frobenius_hankel_persistence [Thm 3A]
       │                 + sharpened_theorem_C_combined)
       │
       ├──► sherman_morrison_rank_one_solve              [Group 5b — Theorem A1]
       │    sherman_morrison_adjugate_identity           [Group 5c — Theorem A1]
       │      (exact scalar-denominator Δ_C ≠ 0 rank-1 elimination for Z/aZ wraparound)
       │
       └──► {K, K+1} Gap-Word Structure, Mayer–Vietoris Duality, Unconditional Leash, Universal Seed Bounds, Covolume/Sublattice/1D Exclusion, Converse Rigidity, Universal 2-Way Dichotomy, Universal ℤ_{(2)}-Rational 2^{Ω(K²)} Bounds, Golden-Ratio Tschakaloff Padé, Diophantine-Exponent / Height-1 Padé Thue–Morse Exclusion, Rudin–Shapiro Sym² Mahler Exclusion, Positive-Entropy / Density-Zero / Mahler Z-Number / 3-Adic Reciprocity, Impossibility Barriers / Ultrametric Capacity / Critical-Slope / Carry-Cascade, Dyadic Haar-Slope Energy / Full-Measure Cubic 2^{Ω(K³)} Seed Bounds, Golden-Mean Subshift Exact Diameter / Capacity / Morphism / IFS Theorems, Sparse Height-1 Binomial Annihilator Exclusion (r ≥ 1.38) / Full-Entropy Staircase Class Ω_{staircase, 2}, Co-Evolving ℓ₁-Ball Symbolic Lattice Annihilator / Stretched-Exponential Exclusion, 34-Term Height-3 Sparse Annihilator `family_129_m34` / `geom 1.30` / `Ω_{staircase, 34}`, State-Entropy Obstruction / Discrepancy / Full-`M_n` Reciprocity / Law 72 §4 No-Splitting & Pigeonhole Block-Complexity / Sharp Duality / Degree-`d` Collapse / Base-3 Carry-Polynomial Identity [Modules #45–#71]
              ├──► gap_word_window_sum_eq_one → unconditional_ones_perp_V_beta [Module #45, Thm 1B]
              │      (ε(i+β)=0 ⇒ ∑_{j=1}^K ε(i+β+j)=1 ⇒ 1_r ⊥ V_β via integer lift ∑_{j=β+1}^{β+K} e_j)
              ├──► pair_balanced_codim_le_one [Module #45, Thm 2 — 3-Window Proof, β ∈ {K, 1, 2}]
              │      (K ≥ 3, a = 2K+1, S = {0, K, K+1}, (ND) ⇒ ⋂ V_β^⊥ ⊆ rowspace(W_{Pa,Qa}) + ℚ·1_r)
              ├──► nonsingular_hankel_imp_pair_balanced_indep → nonsingular_hankel_imp_augmentedBitHankel_rank [Module #46, Thm 4.1]
              │      (det(W_{d,d}) ≠ 0, (P+s)a < d ≤ (Q-1)a ⇒ rank([H_b^(s); 1_Q^T]) = P + 1 unconditionally)
              │         │
              │         ├──► pair_balanced_ones_not_in_rowspace_of_ND [Module #46, Lem 4.3a]
              │         │      ((ND) at s=0,1 ⇒ 1_{Qa} ∉ rowspace(W_{Pa,Qa}); exact codimension 1)
              │         └──► unconditional_pair_balanced_sliding_window_leash [Module #46, Cor 4.2]
              │                (∀ N, ∃ P ≥ N, Q = P+3, d: unconditional (ND), exact codim 1,
              │                 ∃ β ∈ {K, 1, 2}, ∃ v ∈ V_β, ∑ v_i = 0 ∧ ∑ v_i y_i ≠ 0)
              ├──► General q ≥ 2, 1 ≤ d < q Block-Band Theory, 3-Window Gluing, Unconditional Leash & Clustered Seed Bounds [Modules #46–#49]
              │      ├──► ones_not_in_rowspace_of_ND_q [Modules #46–#47, Lem 4.3a for all q ≥ 2, K ≥ D + 1]
              │      ├──► q_band_four_cut_exact_cut_set & q_band_four_cut_bridged_by_zero [Module #46, Thm 4.3b–c]
              │      ├──► nonsingular_hankel_imp_qband_sim_indep [Module #47, Thm 5.1 — sharp general-q first-difference lift]
              │      ├──► q_band_codim_le_one [Module #47, Thm 5.2 — 3-window {0, D+1, D+2} gluing for K ≥ 2D + 2]
              │      ├──► conditional_q_band_sliding_window_leash [Module #47, Cor 5.3 — exact codim 1 + witness v ∈ V_β]
              │      ├──► Generalized Rowspace Exclusion & 100% Unconditional General-q Leash [Module #48, Round 7]
              │      │      ├──► generalized_rowspace_exclusion_impossible_at_nonsingular_minor [Sec. 1]
              │      │      ├──► exists_qband_nonvanishing_operator [Sec. 2 — ℚ[X]-PID M/T ≅ ℚ[X]^{r_*}, r_* ≥ 1, W_{k₀}((3/2)^a) ≠ 0, Q₀(B)]
              │      │      ├──► qband_rgood_D_disjoint & qband_prefix_diff_eq_q [Sec. 3 — sharp 2D + 1 ≤ K]
              │      │      ├──► unconditional_qband_generalized_rowspace_gluing [Sec. 4 — convolved gluing w̃(i+a)-w̃(i) = qC₀ + ⟨ĉ, ε_{i+·}⟩]
              │      │      └──► unconditional_q_band_sliding_window_leash [Sec. 5 — 100% unconditional for all q ≥ 2, 1 ≤ d < q, K ≥ 2D + 1, ZERO (ND_q)!]
              │      └──► Clustered Dominance & Unconditional General-q Double-Exponential Seed Bounds [Module #49, Round 8]
              │             ├──► base_three_halves_a_dominance_seed_bound [Sec. 1 — sharpened q=2 dominance B < (3/2)^a - 1; K=2 ⇒ y₀ ≥ 55, K=3 ⇒ y₀ ≥ 1.65×10⁹]
              │             ├──► clustered_base_three_halves_K_dominance_descent [Sec. 2 — base-(3/2)^K cluster dominance + (2S - 3I) cluster descent]
              │             ├──► qband_clustered_row_count_bound [Sec. 3 — ≤ q(m + 2D)P nonzero rows on R_{q,m}]
              │             ├──► pigeonhole_short_kernel_vector [Sec. 4a — elementary Siegel/Pigeonhole on {0,1}-matrices]
              │             └──► unconditional_qband_clustered_seed_bound [Sec. 4b — 100% unconditional general-q seed bound, ZERO (ND_q), ZERO Q₀; log₂(y₀+1) ≥ Ω_{q,d}(qK·2^{(2η-ε)K})]
              ├──► 100% Universal Arbitrary {K, K+1} Gap Word 2^{Ω(K²)} Seed Bounds [Module #50 — ZERO IsQBandGapWord!]
              │      ├──► beattyAnchor_K_spaced / beattyAnchor_cluster_fit / beattyAnchor_horizon_lt [Sec. 1a — pure-integer Beatty anchors t(c) = ⌊c p / N₀⌋]
              │      ├──► arbitrary_gap_word_universal_span [Sec. 1b — 4(δ(b) - δ(a)) ≤ N₀² ⇒ D = ⌊(N₀ + 3)/4⌋]
              │      ├──► beatty_clustered_row_count_bound [Sec. 2a — sharp |S_nz| ≤ P(m + D) via wrap-around covering map]
              │      ├──► beatty_clustered_row_sum_le_C & pigeonhole_short_kernel_vector_row_sum [Sec. 2b — row sum ≤ C ⇒ (CB+1)^R < (B+1)^{Cm}]
              │      ├──► universal_discrepancy_clustered_seed_bound [Sec. 3 — master parametrized D seed bound]
              │      ├──► universal_arbitrary_gap_clustered_seed_bound [Sec. 4a — plugs D = ⌊(P+C+3)/4⌋, ZERO discrepancy assumption]
              │      ├──► universal_arbitrary_gap_seed_bound_nonvacuous [Sec. 4b — ALL P₀ ≥ 4, K ≥ 50 P₀ (ALL K ≥ 200): (2/3)(128/81)^{P₀ K} ≤ (56 P₀²)(4 P₀)⁶(y₀ + 1)]
              │      └──► universal_arbitrary_gap_K200_y0_ge_2_pow_493 & universal_arbitrary_gap_K400_y0_ge_2_pow_2070 [Sec. 4c — K=200 ⇒ y₀ ≥ 2⁴⁹³, K=400 ⇒ y₀ ≥ 2²⁰⁷⁰]
              ├──► Periodic-Run Exclusion, Rank-Based Pigeonhole & Wide Unclustered Hankel Frontier [Module #51]
              │      ├──► periodic_gap_run_imp_isPeriodicRunOn & periodic_run_seed_lower_bound [Sec. 1a — 2^{T(b)-T(a+q)} ≤ (3/2)^{T(a+q)}(y₀ + 1)]
              │      ├──► geometric_block_run_no_positive_orbit & constant_ratio_periodic_runs_no_positive_orbit [Sec. 1b — kills geom r > log₂ 3 & 5 T(b) ≥ 8 T(a+q)]
              │      ├──► subcritical_variation_no_positive_orbit [Sec. 1c — kills r(N) ≤ (1 - δ) ln(N)/ln(log₂ 3) via threshold-splitting pigeonhole]
              │      ├──► pigeonhole_short_kernel_vector_rank_row_sum & _of_span [Sec. 2 — rank_ℚ(W) ≤ r preserves row sum ≤ C ⇒ (CB+1)^r < (B+1)^N]
              │      ├──► global_two_S_sub_three_descent_linf_bound [Sec. 3a — global P_v(X) = (2X - 3) P_u(X) ⇒ ‖u‖_∞ ≤ B, ZERO height blowup, ZERO clustering]
              │      └──► wide_hankel_y_not_in_rowspace & wide_hankel_Z0_nonvanishing [Sec. 3b — full row rank of W_{L+1, M-1} ⇒ y ∉ RowSpace_ℚ(W_{L,M}) ⇒ ∃ v ∈ ker_ℤ(W_{L,M}), Z₀(v) ≠ 0]
              ├──► Span-Limited Exclusion, Weight-≤4 All-Span Exclusion, Quotient Height & Exact Covolume Exclusion [Module #52]
              │      ├──► span_limited_short_vector_exclusion [Sec. 1, Thm A — 100% analysis-free finite exclusion via remainder identity & (2X-3) descent]
              │      ├──► weight_le_four_Z0_zero_span_le_eight & weight_le_four_all_span_exclusion [Sec. 2 — sharp span ≤ 8 for Z₀=0, all-span exclusion for L ≥ 19]
              │      ├──► quotient_Q_LM_H32_height_lower_bound [Sec. 3, Thm B1 — exact ℤ-saturation D(ker W_{L+1,M-1}) = H_{3/2} ∩ ker(Z₀) & ℓ_∞/ℓ_2 lower bounds]
              │      └──► covolume_exclusion_theorem, orthogonal_lattice_gram_det_le & gram_det_covolume_exclusion [Sec. 4, Thm C — unimodular Euclidean reduction + Schur complement ⇒ 5·2^{2L} < 9(y₀+1)²(3/2)^{2(M-1)} det(W Wᵀ), zero Minkowski/d^{d/2}, kills chirp8 & geom r=1.3]
              ├──► Row-Differenced & Single-Spike Covolume Exclusion [Module #53 — Round 13]
              │      ├──► gram_det_unit_triangular_eq, gram_det_le_prod_row_sq_norm & gram_det_orth_proj_bound [Sec. 1, Lem 53.1–53.2b — Hadamard, unimodular invariance & closed-form orthogonal-projection bound]
              │      ├──► gram_det_optimal_aspect_ratio_monotone & hankel_gram_det_optimal_aspect_ratio_monotone [Sec. 1 — det(A_trunc A_truncᵀ) ≤ det(A Aᵀ) & det(W_{L,M} W_{L,M}ᵀ) ≤ det(W_{L,M+1} W_{L,M+1}ᵀ), confirming M = L + 2 optimality]
              │      ├──► asymptotic_gram_det_infinite_orbit_exclusion [Sec. 2, Thm 53.3 — Master Bridge: Module #45 + Module #52 at M = L + 2 ⇒ det(W Wᵀ) ≤ C·θ^L (θ < 16/9) gives False]
              │      ├──► direct_binary_variation_product_exclusion [Sec. 3, Thm 53.4 — U₁ = I - S⁻¹ sliding-window binary variation product exclusion]
              │      └──► singleSpikeMatrix_det_eq_one, gap_word_single_spike_entry, gap_word_single_spike_row_sq_norm, gap_word_single_spike_unimodular_exclusion & gap_word_single_spike_transition_exclusion [Sec. 4, Thm 53.5 — U_K = (∑_{r<K} S^{-r})(I - S^{-(K+1)}), det U_K = 1, pointwise {-1,0,1} single-spike & exact {K, K+1} gap-transition norm/exclusion for arbitrary T₀ up to geom r < 1.38 / V(N) = N^α]
              ├──► Proper-Sublattice Z₀-Nonvanishing, Covolume Exclusion & Collapse Laws [Module #54 — Round 14 Attack 1]
              │      ├──► one_dim_H32_Z0_nonvanishing & two_dim_sublattice_Z0_nonvanishing [Sec. 1 — 100% word-only, y₀-independent integer identity E₀(u) = intEvalThreeHalves(v₂)·Z₀(v₁) - intEvalThreeHalves(v₁)·Z₀(v₂) ⇒ E₀(u) ≠ 0 → Z₀(v₁) ≠ 0 ∨ Z₀(v₂) ≠ 0]
              │      ├──► two_dim_sublattice_covolume_exclusion & two_dim_sublattice_norm_exclusion [Sec. 2 — 5·2^{2L} < 9(y₀+1)²(3/2)^{2(M-1)} det(B₂ B₂ᵀ) ≤ 9(y₀+1)²(3/2)^{2(M-1)}‖v₁‖₂²‖v₂‖₂², shattering the full-lattice L log(L/K) wall on geom13, V_sqrt & 50/50 rand_gap]
              │      ├──► sublattice_Z0_nonvanishing_of_avoids_Dker & general_sublattice_covolume_exclusion [Sec. 3 — general d' ≥ 2: finrank_ℚ(V_ℚ ⊓ D(ker_ℚ W_{L+1,M-1})) < d' - 1 ⇒ ∃ k, Z₀(B k) ≠ 0 + exact covolume exclusion]
              │      ├──► asymptotic_two_dim_sublattice_infinite_orbit_exclusion [Sec. 4 — unboundedly small 2D covolume ratio with E₀(u) ≠ 0 gives False]
              │      └──► genuine_orbit_short_pair_collapse & genuine_orbit_short_sublattice_collapse [Sec. 5 — contrapositive structural laws: every short pair/d'-sublattice below threshold collapses into E₀(u) = 0 / dim(V_ℚ ⊓ Dker_ℚ) ≥ d' - 1]
              ├──► 1D Positivity-Only Exponential P_v(3/2)-Nonvanishing, Analytic Corollaries & ℙ¹(ℚ) Hyperplane Equivalence [Module #55 — Round 15]
              │      ├──► one_dim_positivity_Z0_nonvanishing, one_dim_positivity_l1_exclusion & one_dim_positivity_norm_exclusion [Sec. 1 — 2^{L+M-1}‖v‖₁ ≤ 3^L |intEvalThreeHalves v| ⇒ Z₀(v) ≠ 0, ℓ₂ & ℓ₁ exclusion; strictly dominates 2D, crushes geom13/V_sqrt/rand_gap/sturmian/periodic6 at k=0 up to L=300, α=1.3]
              │      ├──► asymptotic_one_dim_positivity_infinite_orbit_exclusion & genuine_orbit_one_dim_exponential_P32_collapse [Sec. 1 — asymptotic False & contrapositive exponential (2/3)^L-neighborhood collapse law]
              │      ├──► two_sparse_repeated_column_exclusion & leading_gap_three_sign_vector_exclusion [Sec. 2 — unconditional analytic 1D corollaries for e_a - e_b (L ≥ 4) & gap-3 {-1,0,1} sign vectors]
              │      └──► ker_Phi_eq_Dker, shift_pair_collapse, induced_rational_seed_collapse_iff & hyperplane_equivalence_of_sublattice_collapse [Sec. 3 — exact ker Φ = D(ker_ℚ W_{L+1,M-1}), shift-pair collapse, induced rational seed equality & ℙ¹(ℚ) hyperplane equivalence]
              ├──► Zero-Band Exclusion, Q_K(S) Dipole Pullback, General Rational-Orbit Collapse & Converse Rigidity Theorem [Module #56 — Round 16]
              │      ├──► zero_band_short_vector_exclusion [Sec. 1 — zero-band width g below top index m with 4B·2^g ≤ 3^g & 2^{L+M}‖v‖₁ ≤ 3^{L+m} 2^{M-1-m} ⇒ Z₀(v) ≠ 0, ℓ₂ & ℓ₁ exclusion]
              │      ├──► qK_operator_pullback_1D_exclusion, two_transition_dipole_match_exclusion & two_transition_dipole_match_exclusion_K2 [Sec. 2 — Q_K(S) = (I-S^K)(I-S^{K+1}) dipole pullback; 2^L < 8(y₀+1)(3/2)^{M-1} for K ≥ 1, L ≥ 8 and K ≥ 2, L ≥ 5]
              │      ├──► rational_orbit_one_dim_exponential_P32_collapse & rational_orbit_norm_threshold_P32_collapse [Sec. 3 — general q ≥ 1 collapse |a₀ + q c_N|·|P_v(3/2)| < q(2/3)^L ‖v‖₁ dropping |a₀/q + c_N| ≥ 1]
              │      └──► exists_two_adic_seed_mod_two_pow, collapsing_two_adic_dvd, collapsing_real_approx, single_collapsing_vector_rational_orbit_extraction & rational_orbit_bit_agreement_of_dvd [Sec. 4 — Converse Rigidity Theorem: single collapsing v ∉ D(ker_ℚ W_{L+1,M-1}) extracts reduced ℤ_{(2)}-rational orbit p/q agreeing bit-for-bit with ε on [0, T), completing the 3-way dichotomy]
              ├──► Sharp Strict D-Contraction, Universal 2-Way Dichotomy, Two-Scale Stabilization & Unconditional ℤ_{(2)}-Rational Orbit Lifts [Module #57 — Round 17]
              │      ├──► two_S_sub_three_l2_sq_identity, _strict_l2/l1/linf_contraction, B_int_two_S_sub_three_eq & shortest_kernel_vector_avoids_Dker_l2/l1/linf [Sec. 1 — sharp +12/+4/+2 strict D-contraction ⇒ unconditional Case-2 kill for ALL L ≥ 0, M ≥ 2]
              │      ├──► siegel_short_kernel_vector_row_sum & exists_l2_shortest_kernel_vector [Sec. 2 — row-sum Siegel + Nat.find ⇒ v_min ∈ ker_ℤ(W_{L,M}) \ Dker with ‖v_min‖₂² ≤ MB², ‖v_min‖₁ ≤ MB]
              │      ├──► universal_two_way_dichotomy, dichotomy_distinct_rational/integer_seed_exclusion & rational_orbit_stabilization_of_two_scales [Sec. 3 — clean 2-way dichotomy (1D positive-orbit exclusion OR small-height ℤ_{(2)}-rational orbit shadowing), distinct-seed exclusion & two-scale stabilization]
              │      └──► wide_hankel_rational_orbit_not_in_rowspace, rational_orbit_gram_det_covolume_exclusion, rational_orbit_bounded_core_periodicity & rational_orbit_periodic_run_height_lower_bound [Sec. 4 — unconditional finite-horizon lifts of rowspace, Gram-det covolume, fixed-point-aware bounded-core periodicity & periodic-run height bounds to all ℤ_{(2)}-rational orbits]
              ├──► Universal ℤ_{(2)}-Rational Clustered Dominance & Aperiodic 2^{Ω(K²)} Height Bounds [Module #58 — Round 13 / Round 18]
              │      ├──► mahler_tail_exists_rational, rational_escaping_alpha_lower_bound & clustered_base_three_halves_K_dominance_descent_rational [Sec. 1 — rational Mahler tail, (2/9)q ≤ |α|, clustered dominance descent at cost 9/2 < (3/2)^4]
              │      ├──► universal_rational_discrepancy_clustered_seed_bound, universal_rational_arbitrary_gap_clustered_seed_bound, universal_rational_arbitrary_gap_seed_bound_nonvacuous, universal_rational_escaping_K200_height_ge_2_pow_493 & universal_rational_escaping_K400_height_ge_2_pow_2070 [Sec. 2 — ZERO parameter changes from Module #50; ALL P₀ ≥ 4, K ≥ 50 P₀ escaping rational orbits: K=200 ⇒ |a₀|+q ≥ 2⁴⁹³, K=400 ⇒ |a₀|+q ≥ 2²⁰⁷⁰]
              │      ├──► rational_orbit_bounded_core_eventually_periodic, bounded_core_escape_height_bound, universal_rational_aperiodic_seed_bound_nonvacuous, universal_rational_aperiodic_K200_height_ge_2_pow_375 & universal_rational_aperiodic_K400_height_ge_2_pow_1834 [Sec. 3 — ALL aperiodic ℤ_{(2)}-rational orbits incl. bounded core a₀ ∈ [-q, 0]: K=200 ⇒ |a₀|+q ≥ 2³⁷⁵, K=400 ⇒ |a₀|+q ≥ 2¹⁸³⁴]
              │      └──► Round 18 Non-Hankel Diophantine Companions [analytic, accompanying Module #58]
              │             ├──► Schlickewei's p-adic Subspace Theorem on geom λ (kills all λ > 1, ineffective)
              │             └──► Honest negatives (FALSIFIED): raw V_sqrt at s = 2 (fails Tschakaloff Padé non-vanishing) & compressed 2-branch map (no uniform contradiction on arbitrary sparse gap words)
              ├──► Golden-Ratio Tschakaloff Padé 2-Adic Irrationality & Unconditional V_sqrt_balanced Exclusion [Module #59 — Round 14]
              │      ├──► cK_const_eq, cK_const_ne_zero, gap_word_telescoping_identity, vSqrtBalanced_is_gap_word & vSqrtBalanced_transition_times [Sec. 1 — exact 2-adic telescoping & quadratic transition times T(x_k) = K(K+1)·k(k+1)/2]
              │      ├──► qBinom_thm, qBinom_denom_bound, qBinom_real_upper_bound & tschakaloff_pade_vanishing_and_remainder [Sec. 2 — division-free q-binomials, qBinom ≤ 20 (zero exp/log), exact Padé vanishing & remainder]
              │      ├──► S_int_spec, tschakaloff_pade_remainder_exact_val, tschakaloff_pade_int_remainder_exact_val & tschakaloff_pade_det_ne_zero [Sec. 3 — golden-ratio (3k, 5k) clearing D_exp = M(17k²+4k), exact valuation V_exp = M(55k²+21k+2)/2, Padé det ≠ 0]
              │      └──► tschakaloff_pade_2adic_irrational, tschakaloff_pade_effective_height_bound, vSqrtBalanced_no_rational_orbit & vSqrtBalanced_no_positive_orbit [Sec. 4 — zero-log 2-adic irrationality via 2⁵⁵ > 2·3³⁴, effective finite-scale height bound, 100% unconditional V_sqrt_balanced exclusion from ALL positive 3/2-orbits AND ALL ℤ_{(2)}-rational orbits for EVERY K ≥ 1]
              ├──► General-Argument Golden-Ratio Tschakaloff Padé & ALL Eventually-Quadratic {g₁, g₂} Gap Words [Module #60 — Round 15 / Round 19]
              │      ├──► qBinom_thm, qBinom_denom_bound, qBinom_real_upper_bound, tschakaloff_gen_pade_vanishing_and_remainder, S_int_spec, tschakaloff_gen_pade_remainder_exact_val, tschakaloff_gen_pade_int_remainder_exact_val, tschakaloff_gen_pade_det_ne_zero, tschakaloff_general_z_2adic_irrational & tschakaloff_general_z_effective_height_bound [Sec. 1 — general z = σ(2/3)^L (M ≥ 1, L ≥ 1, σ ∈ {±1}), D_exp = M(17k²-k)+5Lk, V_exp = M(55k²+5k)/2+L(8k+1), zero-log via 2·3³⁴ ≤ 2⁵⁵ & 3¹⁰ ≤ 2¹⁶, tail-robust N₀]
              │      ├──► general_two_gap_telescoping_identity, eventually_quadratic_gap_word_no_rational_orbit & eventually_quadratic_gap_word_no_positive_orbit [Sec. 2 — 100% unconditional exclusion of EVERY eventually-quadratic alternating {g₁, g₂} (g₁ ≠ g₂) gap word with arbitrary finite prefix k < k₀ from ALL ℤ_{(2)}-rational & positive 3/2-orbits]
              │      ├──► halfRateBalanced_is_gap_word, halfRateBalanced_transition_times, half_rate_balanced_quadratic_no_rational_orbit & half_rate_balanced_quadratic_no_positive_orbit [Sec. 3 — concrete minimal half-rate {K, K+1} family M = a·K(K+1)/2 (a ≥ 1), doubling V_sqrt_balanced density]
              │      └──► Round 19 Elementary Padé Boundaries (FALSIFIED): raw V_sqrt (s = 2) blocked across Type I (1.000), Type II (1.281), direct K = 100 (0.807), perturbation (1.003); degree p ≥ 3 blocked by V₃/D₃ = O(1/d) → 0
              ├──► Unified Diophantine-Exponent Theorem (dio(ε) > log₂ 3) & Height-1 Sub-Diagonal Padé Thue–Morse Exclusion [Module #61 — Round 16 / Rounds 20–22]
              │      ├──► shifted_repetition_seed_lower_bound_nat, shifted_repetition_seed_lower_bound, diophantine_exponent_gt_log2_three_no_positive_orbit & prefix_repetition_gt_log2_three_no_positive_orbit [Sec. 1a — zero-log Adamczewski–Bugeaud exclusion for 3^b < 2^a & a(t₀+p) ≤ b(t₀+p+L)]
              │      ├──► thueMorse_gap_word_dio_ge_five_thirds & thueMorse_gap_no_positive_orbit [Sec. 1b — Thue–Morse {K, K+1} gap words, dio ≥ 5/3 via 3³ < 2⁵, ∀ K ≥ 1]
              │      ├──► tribWord_prefix_square, tribWord_prefix_gt_two, tribGap_word_dio_ge_two & tribGap_no_positive_orbit [Sec. 1c — Tribonacci word dio > 2 (2 + |W_n|/|W_{n+4}| > 2) & positive gap codings g : Fin 3 → ℕ via 3¹ < 2²]
              │      ├──► tmProd_eq_tmPoly, tmProd_pade_identity, tmProdInt_spec, thueMorse_product_2adic_irrational, tmGap_pair_sum_identity & thueMorse_gap_no_rational_orbit [Sec. 2 — exact m = n + 2 height-1 sub-diagonal Padé & (4/3)^{r·2^n} contradiction excluding Thue–Morse {K, K+1} from ALL ℤ_{(2)}-rational orbits (Odd q) for EVERY K ≥ 1]
              │      └──► Rounds 20–22 Impossibility Map & Precision Boundary (FALSIFIED): B1_CarryComplexity, M96, M97, W3.113, Baker/Yu LFL, FLP 𝒪_K overlap cylinder, survivor forensics & solenoid Smale-entropy obstruction eliminated; Raw V_sqrt & Cubic gap have dio = 1 (NOT ∞) and Rudin–Shapiro has dio = 3/2 < log₂ 3 (outside Module #61)
              ├──► Rudin–Shapiro Sym² Bivariate Mahler Exclusion & ZMod 7 Cramer-Rule Certificate [Module #62 — Round 17 / Round 23]
              │      ├──► K-independent u-substitution (u = x^{2K} y², (x, u) ↦ (x², x² u⁴)), 3×3 Mahler inverse N(x, u)/Q(x, u) (‖Q‖₁ = 12, ‖N_{r,c}‖₁ ≤ 12), 6×6 Sym² lifting & exact fraction-free orbit-exponent sum bSeq_sum_exact [Sec. 1–2]
              │      ├──► ZMod 7 Cramer-rule Hermite–Padé certificate (d_u = 12, B_u = 72, zero native_decide) & A_poly2_det_ne_zero [Sec. 3 — det A(2, 3) ≠ 0 (mod 7) via 9 chunked rfl verifications]
              │      └──► rudin_shapiro_phi_linear_independent, rudin_shapiro_no_rational_orbit & rudin_shapiro_no_positive_orbit [Sec. 4 — both c₂ ≠ 0 & c₂ = 0 ∧ c₁ ≠ 0 cases, pure-ℤ column replacement + 3¹³⁸ < 2²¹⁹, 100% elementary zero-Padic zero-log exclusion of Rudin–Shapiro {K, K+1} from ALL ℤ_{(2)}-rational (Odd q) & positive 3/2-orbits for EVERY K ≥ 1]
              ├──► Positive-Entropy Exclusion, Power-Saving Density Zero, Mahler Z-Number Bridge, 3-Adic Disjointness & Exact 2-Adic/3-Adic Reciprocity [Module #63 — Rounds 24–27]
              │      ├──► blockedIndices_card_bound, freeIndices_card_ge, omegaSparse_no_positive_orbit & omegaSparse_exponential_prefixes [Sec. 1 — Ω_sparse(K) has ≥ 2^(N/3) length-N prefixes (entropy ≥ 1/3 bit/step) yet NO positive 3/2-orbit for all K ≥ 2 via pure-ℕ 2^(K·n) ∣ Φ(n) & 3^(K+1) < 2^(2K+1)]
              │      ├──► surviving_seeds_card_le_pow [Sec. 2 — #(survivors in [1, 2^M]) ≤ 2^(M/K + 2) (≤ 2^(M/K + 1)), unconditional power-saving density zero]
              │      ├──► gap_orbit_implies_mahler_Z_number & K1_negative_integer_orbit_exists [Sec. 3 — K ≥ 3 positive gap orbit ⇒ explicit Mahler Z-number with tail ≤ 9/19 < 1/2; sharp K = 1 negative-integer witness v_n = -1, δ_n = 0]
              │      ├──► no_biinfinite_integer_gap_orbit_of_K_ge_2 [Sec. 4 — Ẽ_K^{(3)} ∩ ℤ = ∅ for all K ≥ 2 via well-founded descent on |y t|]
              │      └──► exact_two_three_reciprocity, unconditional_3adic_positive_floor & sharpened_3adic_negative_floor [Sec. 5 — (2^t·A : ℤ) - 3^t·B = C_val t ω, 1 ≤ B ∧ 3^t < 2^t·A, and 7·3^t ≤ 5·2^t·M for t ≥ 2 with no adjacent 1s]
              ├──► Impossibility Barriers, Exact Ultrametric Capacity Algebra, Critical-Slope Stopping Time & Multi-Step Carry-Cascade Identity [Module #64 — Rounds 24 & 28–30]
              │      ├──► parseval_l2_lower_bound_on_support & parseval_square_root_strict_gap [Sec. 1 — 1 ≤ |S|·∑ (μ x)² and 1/|S| < 1/√|S| for |S| ≥ 2, exact factor-of-2 Fourier decay barrier]
              │      ├──► zero_trit_continuation_critical_slope_bound & zero_trit_continuation_forward_orbit_bijection [Sec. 2 — IsZeroTritContinuation m d B ω → 3^d < 2^(m+d) & exact ↔ bijection with forward 3/2-orbits]
              │      ├──► ultrametric_equilibrium_weights_bounds, ultrametric_equilibrium_branch0_eq, ultrametric_equilibrium_branch1_eq & ultrametric_capacity_quadratic [Sec. 3 — K ≥ 1: 0 < p < 1, branch-0/branch-1 equilibrium equations, V² - 2KV - K = 0 & 2K < V < 2K + 1]
              │      └──► multistep_carry_cascade_polynomial_identity, multistep_carry_cascade_eval_two & multistep_carry_cascade_eval_one [Sec. 4 — exact d-step Polynomial ℤ telescoping identity + X = 2 scalar orbit & X = 1 popcount-carry evaluations]
              ├──► Exact Dyadic Haar-Slope Energy Conservation & Full-Measure 50/50 Cubic 2^{Ω(K³)} / Sublinear-Discrepancy 2^{Ω(K^{1+α})} Seed Bounds [Module #65 — Whiteboard Session #1]
              │      ├──► dyadic_haar_energy_step, dyadic_haar_slope_energy_conservation, dyadic_haar_slope_energy_le_quarter & exists_dyadic_scale_small_mean_square_jump [Sec. 1 — exact 1-level polarization, telescoping energy conservation, binary ≤ 1/4 cap & ∃ j < r, mean_square_jump(j) ≤ 1/r]
              │      └──► universal_discrepancy_clustered_seed_bound, sublinear_discrepancy_beats_quadratic, sqrt_discrepancy_cubic_seed_bound, sqrt_discrepancy_explicit_K_cubed & sqrt_discrepancy_K200_y0_ge_2_pow_1400 [Sec. 2–3 — zero-log Beatty-clustered dominance under D^α ≤ c^α N₀ ⇒ 2^{Ω(K^{1+α})}, literal (128/81)^{(K/104)^3} (K ≥ 104) & K = 200, N₀ = 77, D² ≤ 77 ⇒ y₀ ≥ 2¹⁴⁰⁰]
              ├──► Golden-Mean Subshift Exact Fractional-Part Diameter, Ultrametric Capacity, Morphism Embedding & Compressed IFS Theorems [Module #66 — Round 36 / Section 40]
              │      ├──► goldenMean_diam_exact, goldenMean_diam_gt_one_third & goldenMean_diam_lt_full_diam [Sec. 1 — exact rational diameter > 1/3 and strictly smaller FLP excess than full 2-shift for all K ≥ 1]
              │      ├──► gm_equilibrium_weight_bounds, gm_equilibrium_branch0_eq, gm_equilibrium_branch1_eq, gm_capacity_quadratic & gm_capacity_K4_exact [Sec. 2 — K ≥ 1: 0 < p < 1, branch-0/branch-1 equilibrium equations, U² - 2KU - K(K+1) = 0, 2K < U & U(4) = 10]
              │      ├──► psi1_closed_form & gm_K1_negative_fixed_point [Sec. 3 — exact ψ₁ = φ₁ ∘ φ₀ closed form & sharp K = 1 negative fixed point φ₀(1, -1) = -1]
              │      └──► embedGM_isGoldenMean & embedGM_injective [Sec. 4 — 0 ↦ 00, 1 ↦ 10 injective embedding of {0, 1}^ℕ into Σ_GM]
              ├──► Sparse Height-1 Binomial Annihilator Exclusion (r ≥ 1.38) & Full-Entropy Staircase Class Ω_{staircase, 2} [Module #67 — Round 37 / Section 42]
              │      ├──► sparse_binomial_exact_v2_nonzero & sparse_binomial_no_rational_value [Sec. 1 — pure-ℤ/ℚ zero-log 2-term height-1 sparse binomial annihilator A_k(w) = 1 + w^{d_k}: 2^{V_k} ‖ N_k, |N_k| ≤ (2|p|+6q)3^{D_k}]
              │      ├──► two_gap_telescoping_identity, two_gap_orbit_to_alt_series, sparse_binomial_gap_word_no_rational_orbit & sparse_binomial_gap_word_no_positive_orbit [Sec. 2 — exact {g₁, g₂} / {K, K+1} telescoping bridge to ℤ_{(2)}-rational & positive 3/2-orbits]
              │      ├──► local_staircase_zero_log_growth, geom_ratio_ge_138_no_rational_value, geom_ratio_ge_138_gap_word_no_rational_orbit & geom_ratio_ge_138_gap_word_no_positive_orbit [Sec. 3 — zero-log via 3¹⁷ < 2²⁷, unconditionally excluding ALL geom r ≥ 1.38]
              │      └──► stairBlockedIndices_scale_bound, stairFreeIndices_card_ge, stairFreeIndices_card_at_scale, omegaStaircase2_no_rational_orbit, omegaStaircase2_no_positive_orbit, omegaStaircase2_exponential_prefixes & omegaStaircase2_disjoint_from_omegaSparse [Sec. 4 — full-entropy Ω_{staircase, 2}(K) (K ≥ 2), free ≥ N/3 globally & ≥ 399/400 along stairStart m, strictly disjoint from Ω_sparse]
              ├──► Co-Evolving ℓ₁-Ball Symbolic Lattice Annihilator & Stretched-Exponential Exclusion (Beating Schlickewei's Subspace Theorem!) [Module #68 — Round 39 / Section 44]
              │      ├──► discrete_telescoping_volume_surplus_card, discrete_telescoping_volume_surplus & l1_ball_shift_injection_step [Sec. 1 — exact 5-line dimension-free telescoping-pigeonhole volume-surplus theorem + p-bin / q-shift injection q·|P_set| ≤ p·|S_next|]
              │      ├──► pigeonhole_siegel_l1_bound, siegel_poly_height_theta_seven_eighths & siegel_poly_height_theta_seven_eighths_exists [Sec. 2 — row-ℓ₁ Siegel's Lemma + polynomial height ‖x‖_∞ ≤ (2L+1)⁷ at surplus θ = 7/8]
              │      ├──► sparse_annihilator_unique_tail_bound & coevolving_l1_annihilator_no_rational_value [Sec. 3 — pure-ℤ/ℚ zero-log unique-tail-minimum automatic 2-adic non-vanishing without oddness on c s*]
              │      └──► two_gap_orbit_to_alt_series, coevolving_l1_annihilator_gap_word_no_rational_orbit, coevolving_l1_annihilator_gap_word_no_positive_orbit, stretched_exp_witness_k16_bounds, subexp_ratio_tends_to_one_example & coevolving_l1_annihilator_nonvacuous [Sec. 4 — exact {g₁, g₂} / {K, K+1} gap-word bridge + stretched-exp e_{k+1}/e_k → 1 regime verification]
              ├──► 34-Term Height-3 Sparse Annihilator `family_129_m34`, Unconditional Zero-Log `geom 1.30` Exclusion & Full-Entropy Class `Ω_{staircase, 34}` [Module #69 — Round 38]
              │      ├──► c_fam_l1_norm, c_fam_linf_norm, family129_interior_sum_zero, family129_cancel_rat, family129_exact_v2_nonzero & family129_no_rational_value [Sec. 1 — 38-group symbolic cancellation of all 80 interior terms, 2^{e(k+2)} ‖ N_fam, 2^{e(k+2)} ≤ (42|p|+126q)3^{D_k}]
              │      ├──► two_gap_telescoping_identity, two_gap_orbit_to_alt_series, family129_gap_word_no_rational_orbit, family129_gap_word_no_positive_orbit, family129_KK1_no_rational_orbit & family129_KK1_no_positive_orbit [Sec. 2 — exact {g₁, g₂} / {K, K+1} gap-word bridge]
              │      ├──► local_geom130_admissible, local_geom130_zero_log_growth, geom_130_no_rational_value, geom_130_no_rational_orbit & geom_130_no_positive_orbit [Sec. 3 — zero-log via 3¹⁷ < 2²⁷, unconditionally excluding geom 1.30 with zero Subspace Theorem]
              │      └──► stair34BlockedIndices_scale_bound, stair34FreeIndices_card_ge, stair34FreeIndices_card_at_scale, omegaStaircase34_no_rational_orbit, omegaStaircase34_no_positive_orbit, omegaStaircase34_exponential_prefixes, omegaStaircase34_disjoint_from_omegaSparse & omegaStaircase34_disjoint_from_omegaStaircase2 [Sec. 4 — full-entropy Ω_{staircase, 34}(K) (K ≥ 2), free ≥ N/13 globally & ≥ 499/500 along stair34Start m, strictly disjoint from BOTH Ω_sparse AND Ω_{staircase, 2}]
              ├──► State-Entropy Obstruction, Exact Discrepancy Identities, Full-`M_n` Reciprocity & Law 72 §4 No-Splitting [Module #70 — Rounds 31, 33 & Section 41]
              │      ├──► state_entropy_late_block_obstruction & state_entropy_late_block_nat_form [Sec. 1 — Theorem 1B: 2^(T1+W+L) ≤ 3^T1 forces every residue mod 2^(W+L) into [(3/2)^T1, 2(3/2)^T1]]
              │      ├──► equioscillation_endpoint_eq, Dlin_eq_equioscillation_div_two_Mstar, Dlin_pos, Dchord_pos, Dlin_chirp8, Dlin_r15 & Dlin_r2 [Sec. 2 — exact closed-form Mstar, Dlin, Dchord, positivity for r > 1, D_lin(8) = 28/639, D_lin(3/2) = 3/55, D_lin(2) = 1/15]
              │      ├──► coprime_two_pow_three_pow_sub_two_pow, full_Mn_reciprocity_lt, full_Mn_reciprocity_cong & full_Mn_reciprocity_unique [Sec. 3 — exact full-M_n reciprocity W_n(δ) = A_n(δ) - B_n(δ) mod (3^P - 2^Q)]
              │      └──► law72_band_no_splitting_even, law72_band_no_splitting_odd & law72_band_no_splitting [Sec. 4 — every step-i band [3m/2, 3m/2 + 3/4] intersects at most one step-(i+1) band [m', m' + 1/2)]
              └──► 5-Line Pigeonhole Block-Complexity Floor, Sharp Duality Identity, Degree-`d` Contrapositive Collapse & Base-3 Carry-Polynomial Identity [Module #71 — Rounds 41–42]
                     ├──► orbit_agreement_two_pow_dvd, orbit_agreement_exponential_bound, pigeonhole_block_complexity_bound, subcritical_linear_complexity_no_positive_orbit, subcritical_strong_exp_no_positive_orbit & sturmian_complexity_no_positive_orbit [Sec. 1 — 2^((B+2)K-1+t₂) < 3^t₂(y_0+1), zero-log sub-critical & Sturmian K ≥ 2 exclusion]
                     ├──► exists_unique_dual_seed, dual_lift_bounds_and_mod, dual_lift_unique, sharp_duality_rat_identity, sharp_duality_target_window_iff, meet_in_the_middle_divisibility & meet_in_the_middle_iff [Sec. 2 — L/3^T = x_0/2^T + C/(2^T 3^T), L·2^T < (v_0+1)3^T ↔ x_0 ≤ v_0, bidirectional meet-in-the-middle]
                     ├──► two_pow_dvd_collapse_zero, degree_d_contrapositive_collapse, quadratic_vanishing_discriminant_eq_sq, quadratic_non_square_discriminant_nonvanishing, quadratic_mod3_eq2_discriminant_nonvanishing, quadratic_mod5_non_residue_discriminant_nonvanishing & witnesses [Sec. 3 — degree-d codim-1 collapse & universal quadratic non-square discriminant certificates]
                     └──► base3_carry_poly_dvd, base3_carry_poly_exists_unique, base3_digit_sum_identity, base3_eval_two_identity, base3_canonical_carry_coeff_mem_zero_one & base3_canonical_eval_two_mono [Sec. 4 — (3-Y) ∣ (2Q_{t+1}(Y) - Y Q_t(Y) - ε), 2s_3(y_{t+1}) - s_3(y_t) = 2c_3 + ε, unconditional Q_t(2) monotonicity]
```

---

## 2. Kernel Verification Ledger (Modules #44–#71)

Verified via:
```bash
cd lean && \
  lake env lean CoEvolutionaryLeash/CoEvolutionaryLeashTheorems.lean && \
  lake env lean CoEvolutionaryLeash/MayerVietorisAndFullRankTheorems.lean && \
  lake env lean CoEvolutionaryLeash/UnconditionalLeashAndGeneralQTheorems.lean && \
  lake env lean CoEvolutionaryLeash/GeneralQGluingTheorems.lean && \
  lake env lean CoEvolutionaryLeash/GeneralizedRowspaceExclusionTheorems.lean && \
  lake env lean CoEvolutionaryLeash/ClusteredDominanceSeedBounds.lean && \
  lake env lean CoEvolutionaryLeash/UniversalClusteredDominanceTheorems.lean && \
  lake env lean CoEvolutionaryLeash/PeriodicRunAndWideHankelTheorems.lean && \
  lake env lean CoEvolutionaryLeash/SpanLimitedAndCovolumeExclusionTheorems.lean && \
  lake env lean CoEvolutionaryLeash/RowDifferencedCovolumeExclusionTheorems.lean && \
  lake env lean CoEvolutionaryLeash/ProperSublatticeExclusionTheorems.lean && \
  lake env lean CoEvolutionaryLeash/PositivityOneDimAndInducedSeedTheorems.lean && \
  lake env lean CoEvolutionaryLeash/ZeroBandDipoleAndCollapseRigidityTheorems.lean && \
  lake env lean CoEvolutionaryLeash/ShortestVectorDichotomyAndRationalExclusionTheorems.lean && \
  lake env lean CoEvolutionaryLeash/UniversalRationalClusteredDominanceTheorems.lean && \
  lake env lean CoEvolutionaryLeash/TschakaloffGoldenRatioPadeIrrationalityTheorems.lean && \
  lake env lean CoEvolutionaryLeash/TschakaloffGeneralQuadraticWordsTheorems.lean && \
  lake env lean CoEvolutionaryLeash/DiophantineExponentAndThueMorseExclusionTheorems.lean && \
  lake env lean CoEvolutionaryLeash/RudinShapiroSym2MahlerExclusionTheorems.lean && \
  lake env lean CoEvolutionaryLeash/PositiveEntropyDensityZeroAndMahlerBridgeTheorems.lean && \
  lake env lean CoEvolutionaryLeash/ImpossibilityBarriersAndCapacityTheorems.lean && \
  lake env lean CoEvolutionaryLeash/FullMeasureCubicSeedBoundAndDyadicEnergyTheorems.lean && \
  lake env lean CoEvolutionaryLeash/GoldenMeanSubshiftExactTheorems.lean && \
  lake env lean CoEvolutionaryLeash/SparseBinomialStaircaseExclusionTheorems.lean && \
  lake env lean CoEvolutionaryLeash/CoEvolvingL1BallStretchedExpExclusionTheorems.lean && \
  lake env lean CoEvolutionaryLeash/SparseFamily129Geom130ExclusionTheorems.lean && \
  lake env lean CoEvolutionaryLeash/StateEntropyObstructionAndReciprocityTheorems.lean && \
  lake env lean CoEvolutionaryLeash/PigeonholeComplexityDualityAndDegreeDCollapseTheorems.lean
```

### Module #44 (`CoEvolutionaryLeashTheorems.lean`)

| Group | Lean Theorem | Status | Axioms |
| :--- | :--- | :--- | :--- |
| **1** | `div_two_X_sub_three_linf_contraction` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **2a** | `sharpened_theorem_C_branch1` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **2b** | `sharpened_theorem_C_branch2` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **2b'** | `mahler_tail_exists` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **2b''** | `sharpened_theorem_C_branch2_from_rec` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **2c** | `sharpened_theorem_C_threshold` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **3** | `filtration_lambda_00_iff` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **1–3** | `sharpened_theorem_C_combined` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **4a** | `bordered_det_dvd_two_pow` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **4a'** | `bordered_matrix_det_dvd_two_pow` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **4b** | `minor_bound_singularity_rowspace` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **5a** | `codim_one_rowspace_exclusion_nonzero` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **5b** | `sherman_morrison_rank_one_solve` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **5c** | `sherman_morrison_adjugate_identity` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |

### Module #45 (`MayerVietorisAndFullRankTheorems.lean`)

| Target | Lean Theorem | Status | Axioms |
| :--- | :--- | :--- | :--- |
| **1a (Thm 1B)** | `gap_word_window_sum_eq_one` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **1b (Thm 1B)** | `unconditional_ones_perp_V_beta` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **2a (Thm 3C)** | `full_rank_W_L_plus_2_from_square_minor` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **2b (Thm 3C)** | `codim_one_rowspace_impossible_at_nonsingular_minor` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **3a (Thm 3A)** | `frobenius_hankel_persistence` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **3b (Thm 3B)** | `orbit_infinitely_many_nonsingular_hankel` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **4a (Thm 2)** | `pair_balanced_codim_le_one` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **4b (Thm 2, `Matrix.rank`)** | `pair_balanced_codim_le_one_of_rank` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |

### Module #46 (`UnconditionalLeashAndGeneralQTheorems.lean`)

| Target | Lean Theorem | Status | Axioms |
| :--- | :--- | :--- | :--- |
| **Blueprint A (Thm 4.1a)** | `nonsingular_hankel_imp_pair_balanced_indep` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Blueprint A (Thm 4.1b)** | `nonsingular_hankel_imp_augmentedBitHankel_rank` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Blueprint A (Lem 4.3a)** | `pair_balanced_ones_not_in_rowspace_of_ND` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Blueprint A (Thm 1B/ℚ)** | `pair_balanced_ones_perp_V_beta` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Blueprint A (Cor 4.2)** | `unconditional_pair_balanced_sliding_window_leash` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Blueprint B (Thm 4.3a)** | `ones_not_in_rowspace_of_ND_q` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Blueprint B (Thm 4.3b)** | `q_band_four_cut_exact_cut_set` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Blueprint B (Thm 4.3c)** | `q_band_four_cut_bridged_by_zero` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |

### Module #47 (`GeneralQGluingTheorems.lean`)

| Target | Lean Theorem | Status | Axioms |
| :--- | :--- | :--- | :--- |
| **Target 1 (Thm 5.1)** | `nonsingular_hankel_imp_qband_sim_indep` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Target 2 (Thm 5.2)** | `q_band_codim_le_one` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Target 3a (Lem 4.3a)** | `ones_not_in_rowspace_of_ND_q` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Target 3b (Cor 5.3)** | `conditional_q_band_sliding_window_leash` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |

### Module #48 (`GeneralizedRowspaceExclusionTheorems.lean`)

| Section | Lean Theorem | Status | Axioms |
| :--- | :--- | :--- | :--- |
| **Section 1** | `generalized_rowspace_exclusion_impossible_at_nonsingular_minor` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2** | `exists_qband_nonvanishing_operator` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3a** | `qband_rgood_D_disjoint` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3b** | `qband_prefix_diff_eq_q` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4** | `unconditional_qband_generalized_rowspace_gluing` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 5 (Master)** | `unconditional_q_band_sliding_window_leash` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |

### Module #49 (`ClusteredDominanceSeedBounds.lean`)

| Section | Lean Theorem | Status | Axioms |
| :--- | :--- | :--- | :--- |
| **Section 0a** | `hankel_kernel_divisibility` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 0b** | `mahler_tail_exists` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 0c** | `div_two_X_sub_three_linf_contraction` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1 (Target 1)** | `base_three_halves_a_dominance_seed_bound` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1a** | `base_three_halves_a_dominance_K2_a5` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1b** | `base_three_halves_a_dominance_K3_a7` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1c** | `base_three_halves_a_dominance_K2_a5_y0_ge_55` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1d** | `base_three_halves_a_dominance_K3_a7_y0_ge_1648M` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2 (Target 2)** | `clustered_base_three_halves_K_dominance_descent` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3 (Target 3)** | `qband_clustered_row_count_bound` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4a (Target 4)** | `pigeonhole_short_kernel_vector` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4b (Master)** | `unconditional_qband_clustered_seed_bound` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4c (Non-vacuity)** | `unconditional_qband_clustered_seed_bound_nonvacuous` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |

### Module #50 (`UniversalClusteredDominanceTheorems.lean`)

| Section | Lean Theorem | Status | Axioms |
| :--- | :--- | :--- | :--- |
| **Section 0a** | `hankel_kernel_divisibility` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 0b** | `mahler_tail_exists` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 0c** | `div_two_X_sub_three_linf_contraction` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 0d** | `clustered_base_three_halves_K_dominance_descent` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1a** | `beattyAnchor_K_spaced` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1b** | `beattyAnchor_cluster_fit` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1c** | `beattyAnchor_horizon_lt` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1d** | `arbitrary_gap_word_universal_span` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2a** | `beatty_clustered_row_count_bound` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2b** | `beatty_clustered_row_sum_le_C` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2c** | `pigeonhole_short_kernel_vector_row_sum` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3 (Master)** | `universal_discrepancy_clustered_seed_bound` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4a (Universal)** | `universal_arbitrary_gap_clustered_seed_bound` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4b (Non-vacuous $2^{\Omega(K^2)}$)** | `universal_arbitrary_gap_seed_bound_nonvacuous` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4c (Witness $K = 200$)** | `universal_arbitrary_gap_K200_y0_ge_2_pow_493` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4d (Witness $K = 400$)** | `universal_arbitrary_gap_K400_y0_ge_2_pow_2070` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |

### Module #51 (`PeriodicRunAndWideHankelTheorems.lean`)

| Section | Lean Theorem | Status | Axioms |
| :--- | :--- | :--- | :--- |
| **Section 1a (Bridge)** | `periodic_gap_run_imp_isPeriodicRunOn` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1b (Seed Bound)** | `periodic_run_seed_lower_bound` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1c (Geometric Runs)** | `geometric_block_run_no_positive_orbit` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1d (Ratio $8/5$)** | `constant_ratio_periodic_runs_no_positive_orbit` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1e (Variation)** | `subcritical_variation_no_positive_orbit` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2a (Rank Pigeonhole)** | `pigeonhole_short_kernel_vector_rank_row_sum` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2b (Span Pigeonhole)** | `pigeonhole_short_kernel_vector_rank_row_sum_of_span` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2c (`Matrix.rank` Pigeonhole)** | `pigeonhole_short_kernel_vector_of_matrix_rank_row_sum` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3a (`ℤ[X]` Bridge)** | `isTwoSSubThreeProduct_of_polynomial_eq` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3b (Global Descent)** | `global_two_S_sub_three_descent_linf_bound` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3c (Rowspace)** | `wide_hankel_y_not_in_rowspace` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3d ($Z_0 \ne 0$)** | `wide_hankel_Z0_nonvanishing` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |

### Module #52 (`SpanLimitedAndCovolumeExclusionTheorems.lean`)

| Section | Lean Theorem | Status | Axioms |
| :--- | :--- | :--- | :--- |
| **Section 1 (Theorem A)** | `span_limited_short_vector_exclusion` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2a (Sharp Span $\le 8$)** | `weight_le_four_Z0_zero_span_le_eight` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2b (All-Span Wt $\le 4$)** | `weight_le_four_all_span_exclusion` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3 (Theorem B1)** | `quotient_Q_LM_H32_height_lower_bound` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4a (Theorem C)** | `covolume_exclusion_theorem` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4b (Gram Duality)** | `orthogonal_lattice_gram_det_le` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4c (Direct $W_{L,M}$)** | `gram_det_covolume_exclusion` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |

### Module #53 (`RowDifferencedCovolumeExclusionTheorems.lean`)

| Section | Lean Theorem | Status | Axioms |
| :--- | :--- | :--- | :--- |
| **Section 1 (Lemma 53.2a)** | `gram_det_unit_triangular_eq` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1 (Lemma 53.1)** | `gram_det_le_prod_row_sq_norm` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1 (Lemma 53.2b)** | `gram_det_orth_proj_bound` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1 (Corollary)** | `gram_det_optimal_aspect_ratio_monotone` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1 (Hankel Cor.)** | `hankel_gram_det_optimal_aspect_ratio_monotone` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2 (Theorem 53.3)** | `asymptotic_gram_det_infinite_orbit_exclusion` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3 (Theorem 53.4)** | `direct_binary_variation_product_exclusion` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4 (Lemma 53.5a)** | `singleSpikeMatrix_det_eq_one` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4 (Lemma 53.5b')** | `gap_word_single_spike_entry` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4 (Lemma 53.5b)** | `gap_word_single_spike_row_sq_norm` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4 (Theorem 53.5)** | `gap_word_single_spike_unimodular_exclusion` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4 (Corollary 53.5c)** | `gap_word_single_spike_transition_exclusion` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |

### Module #54 (`ProperSublatticeExclusionTheorems.lean`)

| Section | Lean Theorem | Status | Axioms |
| :--- | :--- | :--- | :--- |
| **Section 1 (1D $H_{3/2}$)** | `one_dim_H32_Z0_nonvanishing` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1 (2D Word-Only)** | `two_dim_sublattice_Z0_nonvanishing` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2 (2D Covolume)** | `two_dim_sublattice_covolume_exclusion` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2 (2D Norm Cor.)** | `two_dim_sublattice_norm_exclusion` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3 (General $d' \ge 2$)** | `sublattice_Z0_nonvanishing_of_avoids_Dker` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3 (General Covol.)** | `general_sublattice_covolume_exclusion` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4 (Asymptotic 2D)** | `asymptotic_two_dim_sublattice_infinite_orbit_exclusion` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 5 (Pair Collapse)** | `genuine_orbit_short_pair_collapse` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 5 (Sublattice Collapse)** | `genuine_orbit_short_sublattice_collapse` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |

### Module #55 (`PositivityOneDimAndInducedSeedTheorems.lean`)

| Section | Lean Theorem | Status | Axioms |
| :--- | :--- | :--- | :--- |
| **Section 1 (1D $Z_0 \ne 0$)** | `one_dim_positivity_Z0_nonvanishing` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1 (1D $\ell_1$ Excl.)** | `one_dim_positivity_l1_exclusion` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1 (1D $\ell_2$/$\ell_1$ Excl.)** | `one_dim_positivity_norm_exclusion` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1 (Asymptotic 1D)** | `asymptotic_one_dim_positivity_infinite_orbit_exclusion` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1 (Exp. Collapse)** | `genuine_orbit_one_dim_exponential_P32_collapse` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2 (2-Sparse Col.)** | `two_sparse_repeated_column_exclusion` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2 (Gap-3 Sign)** | `leading_gap_three_sign_vector_exclusion` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3 ($\ker \Phi = D\ker$)** | `ker_Phi_eq_Dker` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3 (Shift Pair)** | `shift_pair_collapse` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3 (Induced Seed)** | `induced_rational_seed_collapse_iff` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3 ($\mathbb{P}^1(\mathbb{Q})$ Equiv.)** | `hyperplane_equivalence_of_sublattice_collapse` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |

### Module #56 (`ZeroBandDipoleAndCollapseRigidityTheorems.lean`)

| Section | Lean Theorem | Status | Axioms |
| :--- | :--- | :--- | :--- |
| **Section 1 (Zero-Band Excl.)** | `zero_band_short_vector_exclusion` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2a ($Q_K(S)$ Pullback)** | `qK_operator_pullback_1D_exclusion` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2b (Dipole $K \ge 1, L \ge 8$)** | `two_transition_dipole_match_exclusion` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2c (Dipole $K \ge 2, L \ge 5$)** | `two_transition_dipole_match_exclusion_K2` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3a (Rational Collapse)** | `rational_orbit_one_dim_exponential_P32_collapse` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3b (Norm Threshold)** | `rational_orbit_norm_threshold_P32_collapse` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4a ($2$-Adic Seed)** | `exists_two_adic_seed_mod_two_pow` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4b ($2$-Adic Div.)** | `collapsing_two_adic_dvd` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4c (Real Approx.)** | `collapsing_real_approx` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4d (Converse Rigidity)** | `single_collapsing_vector_rational_orbit_extraction` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4e (Bit Agreement)** | `rational_orbit_bit_agreement_of_dvd` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |

### Module #57 (`ShortestVectorDichotomyAndRationalExclusionTheorems.lean`)

| Section | Lean Theorem | Status | Axioms |
| :--- | :--- | :--- | :--- |
| **Section 1 ($\ell_2^2$ Identity)** | `two_S_sub_three_l2_sq_identity` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1 (Sharp $+12$)** | `two_S_sub_three_strict_l2_contraction` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1 (Sharp $+4$)** | `two_S_sub_three_strict_l1_contraction` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1 (Sharp $+2$)** | `two_S_sub_three_strict_linf_contraction` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1 ($B_{\mathrm{int}}$ Id.)** | `B_int_two_S_sub_three_eq` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1 (Case-2 Kill $\ell_2$)** | `shortest_kernel_vector_avoids_Dker_l2` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1 (Case-2 Kill $\ell_1$)** | `shortest_kernel_vector_avoids_Dker_l1` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1 (Case-2 Kill $\ell_\infty$)** | `shortest_kernel_vector_avoids_Dker_linf` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2 (Siegel Row-Sum)** | `siegel_short_kernel_vector_row_sum` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2 ($v_{\min}$ Existence)** | `exists_l2_shortest_kernel_vector` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3 (2-Way Dichotomy)** | `universal_two_way_dichotomy` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3 (Rational Seed Excl.)** | `dichotomy_distinct_rational_seed_exclusion` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3 (Integer Seed Cor.)** | `dichotomy_distinct_integer_seed_exclusion` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3 (2-Scale Stab.)** | `rational_orbit_stabilization_of_two_scales` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4 (Rational Rowspace)** | `wide_hankel_rational_orbit_not_in_rowspace` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4 (Rational Gram-Det)** | `rational_orbit_gram_det_covolume_exclusion` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4 (Bounded Core Per.)** | `rational_orbit_bounded_core_periodicity` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4 (Rational Per. Run)** | `rational_orbit_periodic_run_height_lower_bound` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |

### Module #58 (`UniversalRationalClusteredDominanceTheorems.lean`)

| Section | Lean Theorem | Status | Axioms |
| :--- | :--- | :--- | :--- |
| **Section 0a (Rational Div.)** | `hankel_kernel_divisibility_rational` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 0b ($\ell_\infty$ Contr.)** | `div_two_X_sub_three_linf_contraction` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1a (Rational Mahler)** | `mahler_tail_exists_rational` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1b (Escaping $|\alpha|$)** | `rational_escaping_alpha_lower_bound` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1c (Rational Descent)** | `clustered_base_three_halves_K_dominance_descent_rational` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2a (Beatty Spacing)** | `beattyAnchor_K_spaced` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2b (Beatty Fit)** | `beattyAnchor_cluster_fit` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2c (Beatty Horizon)** | `beattyAnchor_horizon_lt` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2d (Universal Span)** | `arbitrary_gap_word_universal_span` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2e (Row Count)** | `beatty_clustered_row_count_bound` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2f (Row Sum $\le C$)** | `beatty_clustered_row_sum_le_C` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2g (Pigeonhole)** | `pigeonhole_short_kernel_vector_row_sum` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2h (Master Discrep.)** | `universal_rational_discrepancy_clustered_seed_bound` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2i (Universal Gap)** | `universal_rational_arbitrary_gap_clustered_seed_bound` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2j (Escaping $2^{\Omega(K^2)}$)** | `universal_rational_arbitrary_gap_seed_bound_nonvacuous` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2k (Escaping $K = 200$)** | `universal_rational_escaping_K200_height_ge_2_pow_493` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2l (Escaping $K = 400$)** | `universal_rational_escaping_K400_height_ge_2_pow_2070` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3a (Core Periodicity)** | `rational_orbit_bounded_core_eventually_periodic` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3b (Core Escape)** | `bounded_core_escape_height_bound` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3c (Aperiodic $2^{\Omega(K^2)}$)** | `universal_rational_aperiodic_seed_bound_nonvacuous` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3d (Aperiodic $K = 200$)** | `universal_rational_aperiodic_K200_height_ge_2_pow_375` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3e (Aperiodic $K = 400$)** | `universal_rational_aperiodic_K400_height_ge_2_pow_1834` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |

### Module #59 (`TschakaloffGoldenRatioPadeIrrationalityTheorems.lean`)

| Section | Lean Theorem | Status | Axioms |
| :--- | :--- | :--- | :--- |
| **Section 1a (Jump Constant)** | `cK_const_eq` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1b (Jump Nonzero)** | `cK_const_ne_zero` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1c (2-Adic Telescoping)** | `gap_word_telescoping_identity` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1d (`V_sqrt_balanced` Word)** | `vSqrtBalanced_is_gap_word` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1e (Transition Times)** | `vSqrtBalanced_transition_times` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2a (`q`-Binomial Thm)** | `qBinom_thm` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2b (`3`-Power Clearing)** | `qBinom_denom_bound` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2c (Uniform Bound $\le 20$)** | `qBinom_real_upper_bound` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2d (Padé Remainder)** | `tschakaloff_pade_vanishing_and_remainder` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3a (Cleared Partial Sum)** | `S_int_spec` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3b (Exact 2-Adic Val.)** | `tschakaloff_pade_remainder_exact_val` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3c (Int. Exact Val.)** | `tschakaloff_pade_int_remainder_exact_val` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3d (Padé Det $\ne 0$)** | `tschakaloff_pade_det_ne_zero` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4a (2-Adic Irrationality)** | `tschakaloff_pade_2adic_irrational` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4b (Effective Height)** | `tschakaloff_pade_effective_height_bound` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4c (Rational Exclusion)** | `vSqrtBalanced_no_rational_orbit` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4d (Positive Exclusion)** | `vSqrtBalanced_no_positive_orbit` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |

### Module #60 (`TschakaloffGeneralQuadraticWordsTheorems.lean`)

| Section | Lean Theorem | Status | Axioms |
| :--- | :--- | :--- | :--- |
| **Section 1a (`q`-Binomial Thm)** | `qBinom_thm` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1b (`3`-Power Clearing)** | `qBinom_denom_bound` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1c (Uniform Bound $\le 20$)** | `qBinom_real_upper_bound` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1d (Gen. Padé Remainder)** | `tschakaloff_gen_pade_vanishing_and_remainder` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1e (Cleared Partial Sum)** | `S_int_spec` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1f (Exact 2-Adic Val.)** | `tschakaloff_gen_pade_remainder_exact_val` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1g (Int. Exact Val.)** | `tschakaloff_gen_pade_int_remainder_exact_val` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1h (Padé Det $\ne 0$)** | `tschakaloff_gen_pade_det_ne_zero` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1i (Gen. 2-Adic Irrat.)** | `tschakaloff_general_z_2adic_irrational` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1j (Gen. Eff. Height)** | `tschakaloff_general_z_effective_height_bound` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2a (Gen. Telescoping)** | `general_two_gap_telescoping_identity` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2b (All Quad. Rational)** | `eventually_quadratic_gap_word_no_rational_orbit` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2c (All Quad. Positive)** | `eventually_quadratic_gap_word_no_positive_orbit` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3a (Half-Rate Word)** | `halfRateBalanced_is_gap_word` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3b (Half-Rate Times)** | `halfRateBalanced_transition_times` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3c (Half-Rate Rational)** | `half_rate_balanced_quadratic_no_rational_orbit` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3d (Half-Rate Positive)** | `half_rate_balanced_quadratic_no_positive_orbit` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |

### Module #61 (`DiophantineExponentAndThueMorseExclusionTheorems.lean`)

| Section | Lean Theorem | Status | Axioms |
| :--- | :--- | :--- | :--- |
| **Section 1a (Shifted Rep. `ℕ`)** | `shifted_repetition_seed_lower_bound_nat` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1b (Shifted Rep. `ℝ`)** | `shifted_repetition_seed_lower_bound` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1c (Unified $\operatorname{dio} > \log_2 3$)** | `diophantine_exponent_gt_log2_three_no_positive_orbit` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1d (Prefix Rep. Cor.)** | `prefix_repetition_gt_log2_three_no_positive_orbit` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1e (TM Bit Bounds)** | `tmBit_le_one`, `tmBit_zero`, `tmBit_two_mul`, `tmBit_two_mul_add_one`, `tmBit_pair_sum` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1f (TM Block Sym.)** | `tmBit_mul_two_pow_add`, `tmBit_prefix_five_thirds` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1g (TM Gap Closed Form)** | `tmGapEps_le_one`, `tmGapT_even`, `tmGapT_odd` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1h (TM $\operatorname{dio} \ge 5/3$)** | `thueMorse_gap_word_dio_ge_five_thirds` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1i (TM Pos. Excl.)** | `thueMorse_gap_no_positive_orbit` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1j (Trib. Prefix Sq. & $> 2$)** | `tribWord_prefix_square`, `tribWord_prefix_gt_two` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1k (Trib. $\operatorname{dio} \ge 2$)** | `tribGap_word_dio_ge_two` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1l (Trib. Pos. Excl.)** | `tribGap_no_positive_orbit` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2a (Prod = Poly)** | `tmProd_eq_tmPoly` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2b (Height-1 Padé Id.)** | `tmProd_pade_identity` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2c (Cleared Spec.)** | `tmProdInt_spec` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2d (TM 2-Adic Irrat.)** | `thueMorse_product_2adic_irrational` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2e (TM Pair-Sum Id.)** | `tmGap_pair_sum_identity` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2f (TM Rational Excl.)** | `thueMorse_gap_no_rational_orbit` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |

### Module #62 (`RudinShapiroSym2MahlerExclusionTheorems.lean`)

| Section | Lean Theorem | Status | Axioms |
| :--- | :--- | :--- | :--- |
| **Section 2 (Exponent Sum)** | `bSeq_sum_exact` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3 (`ZMod 7` Det $\ne 0$)** | `A_poly2_det_ne_zero` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4a ($\mathbb{Q}$-Lin. Indep.)** | `rudin_shapiro_phi_linear_independent` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4b (RS Rational Excl.)** | `rudin_shapiro_no_rational_orbit` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4c (RS Positive Excl.)** | `rudin_shapiro_no_positive_orbit` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |

### Module #63 (`PositiveEntropyDensityZeroAndMahlerBridgeTheorems.lean`)

| Section | Lean Theorem | Status | Axioms |
| :--- | :--- | :--- | :--- |
| **Section 1a (Blocked Density)** | `blockedIndices_card_bound` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1b (Free Density)** | `freeIndices_card_ge` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1c (`Ω_sparse` Excl.)** | `omegaSparse_no_positive_orbit` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1d (Positive Entropy)** | `omegaSparse_exponential_prefixes` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2 (Density Zero)** | `surviving_seeds_card_le_pow` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3a (Mahler Z-Number)** | `gap_orbit_implies_mahler_Z_number` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3b ($K = 1$ Witness)** | `K1_negative_integer_orbit_exists` | `PROVEN` | `[propext, Quot.sound]` |
| **Section 4 (3-Adic Disjointness)** | `no_biinfinite_integer_gap_orbit_of_K_ge_2` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 5a (Exact Reciprocity)** | `exact_two_three_reciprocity` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 5b (Positive Floor)** | `unconditional_3adic_positive_floor` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 5c (Negative Floor)** | `sharpened_3adic_negative_floor` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |

### Module #64 (`ImpossibilityBarriersAndCapacityTheorems.lean`)

| Section | Lean Theorem | Status | Axioms |
| :--- | :--- | :--- | :--- |
| **Section 1a (Parseval `L²` Bound)** | `parseval_l2_lower_bound_on_support` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1b (Strict √-Gap)** | `parseval_square_root_strict_gap` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2a (Critical-Slope Bound)** | `zero_trit_continuation_critical_slope_bound` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2b (Forward-Orbit Bijection)** | `zero_trit_continuation_forward_orbit_bijection` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3a (Equilibrium Weights)** | `ultrametric_equilibrium_weights_bounds` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3b (Branch-0 Equilibrium)** | `ultrametric_equilibrium_branch0_eq` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3c (Branch-1 Equilibrium)** | `ultrametric_equilibrium_branch1_eq` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3d (Capacity Quadratic)** | `ultrametric_capacity_quadratic` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4a (Carry-Cascade Identity)** | `multistep_carry_cascade_polynomial_identity` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4b (`X = 2` Orbit Eval)** | `multistep_carry_cascade_eval_two` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4c (`X = 1` Popcount Eval)** | `multistep_carry_cascade_eval_one` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |

### Module #65 (`FullMeasureCubicSeedBoundAndDyadicEnergyTheorems.lean`)

| Section | Lean Theorem | Status | Axioms |
| :--- | :--- | :--- | :--- |
| **Section 1a (1-Level Polarization)** | `dyadic_haar_energy_step` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1b (Energy Conservation)** | `dyadic_haar_slope_energy_conservation` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1c (Binary `1/4` Cap)** | `dyadic_haar_slope_energy_le_quarter` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1d (Scale Pigeonhole)** | `exists_dyadic_scale_small_mean_square_jump` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2 (Beatty-Clustered Engine)** | `universal_discrepancy_clustered_seed_bound` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3a (Arbitrary-Slope Reduction)** | `hasSqrtDiscrepancy_of_arbitrary_slope` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3b (`2^{Ω(K^{1+α})}` Family)** | `sublinear_discrepancy_beats_quadratic` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3c (Full-Measure `2^{Ω(K³)}`)** | `sqrt_discrepancy_cubic_seed_bound` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3d (Literal `K³` Exponent, `ℝ`)** | `sqrt_discrepancy_explicit_K_cubed` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3e (Literal `K³` Exponent, `ℚ`)** | `sqrt_discrepancy_explicit_K_cubed_rat` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3f (`K = 200 ⇒ y₀ ≥ 2¹⁴⁰⁰`)** | `sqrt_discrepancy_K200_y0_ge_2_pow_1400` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |

### Module #66 (`GoldenMeanSubshiftExactTheorems.lean`)

| Section | Lean Theorem | Status | Axioms |
| :--- | :--- | :--- | :--- |
| **Section 1a (Exact GM Diameter)** | `goldenMean_diam_exact` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1b (Strict `> 1/3` Bound)** | `goldenMean_diam_gt_one_third` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1c (Strictly `< Full 2-Shift`)** | `goldenMean_diam_lt_full_diam` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2a (Equilibrium Weights)** | `gm_equilibrium_weight_bounds` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2b (Branch-0 Equilibrium)** | `gm_equilibrium_branch0_eq` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2c (Branch-1 Equilibrium)** | `gm_equilibrium_branch1_eq` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2d (Capacity Quadratic)** | `gm_capacity_quadratic` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2e (`K = 4 ⇒ U = 10`)** | `gm_capacity_K4_exact` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3a (Compressed IFS `ψ₁`)** | `psi1_closed_form` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3b (`K = 1` Negative Witness)** | `gm_K1_negative_fixed_point` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4a (GM Morphism Validity)** | `embedGM_isGoldenMean` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4b (GM Morphism Injectivity)** | `embedGM_injective` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |

### Module #67 (`SparseBinomialStaircaseExclusionTheorems.lean`)

| Section | Lean Theorem | Status | Axioms |
| :--- | :--- | :--- | :--- |
| **Section 1a (Exact `v₂` & Archimedean Bound)** | `sparse_binomial_exact_v2_nonzero` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1b (Master 2-Term Irrationality)** | `sparse_binomial_no_rational_value` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2a (`{g₁, g₂}` Telescoping Identity)** | `two_gap_telescoping_identity` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2b (Orbit-to-Alt-Series Bridge)** | `two_gap_orbit_to_alt_series` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2c (`ℤ_{(2)}`-Rational Orbit Exclusion)** | `sparse_binomial_gap_word_no_rational_orbit` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2d (Positive Orbit Exclusion)** | `sparse_binomial_gap_word_no_positive_orbit` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3a (Local 4-Switch Zero-Log Growth)** | `local_staircase_zero_log_growth` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3b (`geom r ≥ 1.38` Irrationality)** | `geom_ratio_ge_138_no_rational_value` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3c (`geom r ≥ 1.38` Rational Orbits)** | `geom_ratio_ge_138_gap_word_no_rational_orbit` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3d (`geom r ≥ 1.38` Positive Orbits)** | `geom_ratio_ge_138_gap_word_no_positive_orbit` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4a (Scale Blocked Density `≤ 1/400`)** | `stairBlockedIndices_scale_bound` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4b (Global Blocked Density `≤ 2/3`)** | `stairBlockedIndices_card_bound` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4c (Global Free Density `≥ 1/3`)** | `stairFreeIndices_card_ge` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4d (Scale Free Density `≥ 399/400`)** | `stairFreeIndices_card_at_scale` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4e (`Ω_{staircase, 2}` Rational Orbits)** | `omegaStaircase2_no_rational_orbit` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4f (`Ω_{staircase, 2}` Positive Orbits)** | `omegaStaircase2_no_positive_orbit` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4g (Exponential Prefix Injection)** | `omegaStaircase2_exponential_prefixes` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4h (Disjointness from `Ω_sparse`)** | `omegaStaircase2_disjoint_from_omegaSparse` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |

### Module #68 (`CoEvolvingL1BallStretchedExpExclusionTheorems.lean`)

| Section | Lean Theorem | Status | Axioms |
| :--- | :--- | :--- | :--- |
| **Section 1a (Telescoping Surplus, Card)** | `discrete_telescoping_volume_surplus_card` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1b (Telescoping Surplus, Finset)** | `discrete_telescoping_volume_surplus` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1c (`p`-Bin / `q`-Shift Injection)** | `l1_ball_shift_injection_step` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2a (Row-`ℓ₁` Siegel's Lemma)** | `pigeonhole_siegel_l1_bound` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2b (`θ = 7/8` Poly-Height Bound)** | `siegel_poly_height_theta_seven_eighths` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2c (`θ = 7/8` Kernel Existence)** | `siegel_poly_height_theta_seven_eighths_exists` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3a (Unique-Tail Automatic `v₂` Bound)** | `sparse_annihilator_unique_tail_bound` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3b (Co-Evolving Irrationality Master)** | `coevolving_l1_annihilator_no_rational_value` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4a (`{g₁, g₂}` Telescoping Identity)** | `two_gap_telescoping_identity` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4b (`{g₁, g₂}` Orbit Bridge)** | `two_gap_orbit_to_alt_series` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4c (`ℤ_{(2)}`-Rational Orbit Exclusion)** | `coevolving_l1_annihilator_gap_word_no_rational_orbit` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4d (Positive Orbit Exclusion)** | `coevolving_l1_annihilator_gap_word_no_positive_orbit` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4e (`{K, K + 1}` Rational Exclusion)** | `coevolving_l1_annihilator_KK1_no_rational_orbit` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4f (`{K, K + 1}` Positive Exclusion)** | `coevolving_l1_annihilator_KK1_no_positive_orbit` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4g (Stretched-Exp Parameter Bounds)** | `stretched_exp_witness_k16_bounds` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4h (`e_{k+1}/e_k → 1` Regime)** | `subexp_ratio_tends_to_one_example` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4i (Annihilator Non-Vacuousness)** | `coevolving_l1_annihilator_nonvacuous` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4j (Nontrivial `D_k < V_k` & Even Lead)** | `coevolving_l1_annihilator_nontrivial_cancel_even_lead` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |

### Module #69 (`SparseFamily129Geom130ExclusionTheorems.lean`)

| Section | Lean Theorem | Status | Axioms |
| :--- | :--- | :--- | :--- |
| **Section 1a (`‖c‖₁ = 42` & `‖c‖_∞ ≤ 3`)** | `c_fam_l1_norm`, `c_fam_linf_norm` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` / none |
| **Section 1b (38-Group Interior Cancellation)** | `family129_interior_sum_zero`, `family129_cancel_rat` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1c (Exact `v₂` & `(42|p|+126q)3^{D_k}`)** | `family129_exact_v2_nonzero` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1d (Irrationality Master)** | `family129_no_rational_value` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2a (`{g₁, g₂}` Telescoping Bridge)** | `two_gap_telescoping_identity`, `two_gap_orbit_to_alt_series` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2b (`{g₁, g₂}` / `{K, K+1}` Orbits)** | `family129_gap_word_no_rational_orbit`, `_no_positive_orbit`, `family129_KK1_no_rational_orbit`, `_no_positive_orbit` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3a (Local `[1.299, 1.301]` Admissibility)** | `local_geom130_admissible`, `local_geom130_zero_log_growth` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3b (Unconditional `geom 1.30` Exclusion & Non-Vacuity)** | `geom_130_no_rational_value`, `geom130_canonical_no_rational_value`, `geom_130_no_rational_orbit`, `geom_130_no_positive_orbit` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4a (Free-Index Density Bounds)** | `stair34BlockedIndices_scale_bound`, `_card_bound`, `stair34FreeIndices_card_ge`, `_card_at_scale` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4b (`Ω_{staircase, 34}` Orbit Exclusion)** | `omegaStaircase34_no_rational_orbit`, `omegaStaircase34_no_positive_orbit` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4c (Exponential Prefix Injection)** | `omegaStaircase34_exponential_prefixes` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4d (Disjoint from `Ω_sparse` & `Ω_{staircase, 2}`)** | `omegaStaircase34_disjoint_from_omegaSparse`, `omegaStaircase34_disjoint_from_omegaStaircase2` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |

### Module #70 (`StateEntropyObstructionAndReciprocityTheorems.lean`)

| Section | Lean Theorem | Status | Axioms |
| :--- | :--- | :--- | :--- |
| **Section 1 (Theorem 1B — State-Entropy Late Block)** | `state_entropy_late_block_obstruction`, `state_entropy_late_block_nat_form` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2a (Equioscillation & `D_lin` Reduction)** | `equioscillation_endpoint_eq`, `Dlin_eq_equioscillation_div_two_Mstar` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2b (Positivity & Exact Rational Witnesses)** | `Dlin_pos`, `Dchord_pos`, `Dlin_chirp8`, `Dlin_r15`, `Dlin_r2` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3 (Full-`M_n` Reciprocity `W = A - B`)** | `coprime_two_pow_three_pow_sub_two_pow`, `full_Mn_reciprocity_lt`, `full_Mn_reciprocity_cong`, `full_Mn_reciprocity_unique` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4 (Law 72 §4 Band No-Splitting)** | `law72_band_no_splitting_even`, `law72_band_no_splitting_odd`, `law72_band_no_splitting` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |

### Module #71 (`PigeonholeComplexityDualityAndDegreeDCollapseTheorems.lean`)

| Section | Lean Theorem | Status | Axioms |
| :--- | :--- | :--- | :--- |
| **Section 1a (Exact Carry & Agreement Divisibility)** | `orbit_strictMono`, `orbit_two_pow_mul_eq`, `orbitCarry_add_two_pow_le`, `orbit_two_pow_mul_lt`, `orbit_agreement_two_pow_dvd`, `orbit_agreement_exponential_bound`, `orbit_agreement_exponential_bound_of_le` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 1b (Finset Pigeonhole & Zero-Log Exclusion)** | `IsKK1VisitSeq.periodic_witness`, `visit_le`, `visit_add_ge`, `strictMono`, `agree_of_same_gapSubword`, `pigeonhole_block_complexity_bound`, `subcritical_linear_complexity_no_positive_orbit`, `subcritical_strong_exp_no_positive_orbit`, `sturmian_complexity_no_positive_orbit` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2a (Dual Seed & Unique Lift `L`)** | `exists_unique_dual_seed`, `dual_lift_bounds_and_mod`, `dual_lift_unique` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 2b (Sharp Duality, Target Window & Meet-in-the-Middle)** | `sharp_duality_rat_identity`, `sharp_duality_target_window_iff`, `sharp_duality_target_window_rat_iff`, `meet_in_the_middle_divisibility`, `meet_in_the_middle_iff`, `meet_in_the_middle_seed_eq` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3a (Generalized Degree-`d` Collapse)** | `abs_degreeDRemainder_le`, `two_pow_dvd_collapse_zero`, `degree_d_contrapositive_collapse`, `degreeDRemainder_two_eq`, `quadratic_degree2_contrapositive_obstruction` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 3b (Quadratic Discriminant Non-Vanishing)** | `quadratic_vanishing_discriminant_eq_sq`, `quadratic_non_square_discriminant_nonvanishing`, `quadratic_neg_discriminant_nonvanishing`, `quadratic_mod_non_residue_discriminant_nonvanishing`, `quadratic_mod3_eq2_discriminant_nonvanishing`, `quadratic_mod5_non_residue_discriminant_nonvanishing`, `quadratic_witness_mod3_nonvanishing`, `quadratic_witness_mod5_nonvanishing` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4a (Base-3 Carry Factorization & `Y = 1, 2` Identities)** | `base3_eval_three`, `base3_carry_poly_dvd`, `base3_carry_poly_exists_unique`, `base3_digit_sum_identity`, `base3_eval_two_identity`, `base3_eval_two_mono_of_carry_nonneg`, `eval_two_nonneg_of_coeff_nonneg` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |
| **Section 4b (Canonical Base-3 Digits & Unconditional `Q_t(2)` Monotonicity)** | `base3Poly_eval_three`, `base3Poly_eval_one`, `base3_canonical_digit_sum_identity`, `base3_canonical_carry_coeff_mem_zero_one`, `base3_canonical_eval_two_mono` | `PROVEN` | `[propext, Classical.choice, Quot.sound]` |

Cross-references to companion kernel-verified modules in the same directory:
- [`ComplexityAndBarrierTheorems.lean`](../lean/CoEvolutionaryLeash/ComplexityAndBarrierTheorems.lean) (`theorem_A_factor_repetition_bound`, `theorem_B_subword_complexity_bound`, `no_ultimately_periodic_itinerary`, `diam_SK_exact_excess`, `pade_product_formula_duality`)
- [`NewFrontierTheorems.lean`](../lean/CoEvolutionaryLeash/NewFrontierTheorems.lean) (`phase_boundary_theorem`, `case_B_4_3_empty`, `switch_annihilator_bezout_chain`, `hankel_kernel_hyperplane_trapping`, `hensel_newton_step_mod_two_pow`)
