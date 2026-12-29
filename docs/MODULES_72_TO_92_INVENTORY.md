# Complete Inventory of Modules #72–#92 (Bridge A, Arch 4253, Twisted Intersection, Target B & Beyond-Sturmian Rigidity)

Every module listed below resides in [`lean/CoEvolutionaryLeash/`](../lean/CoEvolutionaryLeash/), compiles cleanly under `lake env lean` (`leanprover/lean4:v4.37.0-rc1`) with exit code `0`, and passes `./verify_all.sh --audit-only` with **0 `sorry`, 0 `admit`, 0 `native_decide`, 0 custom `axiom`** (standard axioms `[propext, Classical.choice, Quot.sound]` only).

---

## 1. End-to-End Stretched-Exponential Closure & Bidirectional Equivalence (#72–#73)

| # | Module File | Scope & Key Theorems |
|---:|---|---|
| **72** | `UnconditionalStretchedExpEndToEndTheorems.lean` | Zero-`hgrow` end-to-end unconditional exclusion of concrete strictly convex $\beta = 3/4$ stretched-exponential sequence `e_stretched` and its $\{K, K+1\}$ gap-word orbits with constructive non-vacuity witness. |
| **73** | `MahlerZAdmissibleEquivalenceTheorems.lean` | Complete bidirectional Dedekind $\mathbb{R}_{>0}$ equivalence between Mahler $Z$-numbers $\xi > 0$ and $Z$-admissible integer orbits, gap laws, and $\{K, K+1\}$ word-level converse refutation. |

---

## 2. Bridge A Pure-Lean Algebraic Cores (#74–#77 — 88 Theorems)

| # | Module File | Theorems | Scope & Key Theorems |
|---:|---|---:|---|
| **74** | `BridgeA_Cycles38to96_Core.lean` | 28 | Core Bridge A identities from Cycles 38–42, Local 96-L, Seam 3.2, and Seam 4.1. |
| **75** | `BridgeA_Cycles94to97_Lifts.lean` | 17 | Quotient–remainder split, base-3 digit-sum parity, unit-defect chain, floor-collision transfer, exact LTE dyadic-shift recurrence, Phase 2 Theorem C1. |
| **76** | `BridgeA_Seam1_Seam4.lean` | 26 | Canonical greedy $z=1$ orbit, Seam 1 $T$-orbit / greedy-digit lock, $d$-word injectivity mod $2^m$, Seam 4 inversion-free 3-adic dual orbit and mod-3 congruence. |
| **77** | `BridgeA_Seam2_A98_A102.lean` | 17 | Algebraic core identities for Bridge A Seams A98–A102 under $r_{n+1} = 3 r_n - d_{n+1} 2^{n+1}$. |

---

## 3. Arch 4253 Pure-Lean Cores (#78–#88 — 563 Theorems)

| # | Module File | Theorems | Scope & Key Theorems |
|---:|---|---:|---|
| **78** | `Arch4253ZeroRunCRT.lean` | 37 | Zero-run $3^{s+1}$ amplification (Theorem B5.1 / C2-Shock) and CRT core. |
| **79** | `Arch4253HermitePade.lean` | 34 | Hermite–Padé $2^L$-divisibility and Theorem C2.1 (Mod-3 Instant Kill). |
| **80** | `Arch4253StammeringKill.lean` | 36 | Periodic-shadowing repulsion (Theorem W4253-3 / J3 Core). |
| **81** | `Arch4253SubspaceAlgebraicCore.lean` | 41 | Exact algebraic core of the 3D $p$-adic Subspace stammering upgrade ($0.585 \to 0^+$). |
| **82** | `Arch4253SturmianStrictSpread.lean` | 48 | Universal Sturmian stammering ($\ge \varphi^{-1} > 3/5 > \log_2(3/2)$), Fibonacci/golden-ratio exponential separation, and strict global spread $> 1/3$ closure. |
| **83** | `Arch4253RankOneObstruction.lean` | 43 | Maximal $\mathbb{Z}$-preserving diagonal torus, 1D Lyapunov collinearity, 2D semigroup-cone integrality blindness, $T_3 \subseteq T_2$ invariance law, 2-adic unit rotation non-invariance. |
| **84** | `Arch4253DoubleLockCore.lean` | 47 | Exact $y_0$-free double-sided modular lock & $2n$-congruence equivalence, and exact $k$-fold symbolic-energy collapse for $k < p$. |
| **85** | `Arch4253OrbitLatticeCore.lean` | 43 | Exact 1-step sublattice-lift isomorphism, non-collinear universal floor, rank-2 multi-shift collapse, $q^L$-preserving $d=2$ coupling, and Lagrange-orbit mod-5 obstruction. |
| **86** | `Arch4253DrainDescentCore.lean` | 91 | Exact $(3z - 2)$ factorization, $I_5$ carry-shadow decomposition, and drain descent ($d=1, d=2$, general $d$). |
| **87** | `Arch4253CarryShadowCore.lean` | 70 | Bi-local carry-shadow invariance, $d=2$ Casoratian $y_0$-cancellation, supercritical $I_5$ & reciprocal conservation laws, bilinear orbit convolution, and rational-$r_0$ perfect-square pole-residue factorization. |
| **88** | `Arch4253SignedCarryGreedyCore.lean` | 73 | Exact ceiling map $T(y)=(3y+y\bmod 2)/2$, lift pairing $T^n(a+2^n)=T^n(a)+3^n$, simultaneous intersection theorem, and uniform gap-$\ge 2$ expansion. |

---

## 4. Twisted Binary–Ternary Intersection, High-Bit Zero-Wall, Target B, Beyond-Sturmian $\mathrm{dio}^{\ast}$, $6\times 6$ Tensor & Adaptive $\mathbb{Q}$ (#89–#92 — 129 Theorems)

| # | Module File | Theorems | Key Kernel-Verified Theorems |
|---:|---|---:|---|
| **89** | `TwistedBinaryTernaryIntersectionTheorems.lean` | 51 | `exact_reserve_conservation` ($\sum_{w \in W_m} R(w) = 3^m$), `liveCount_lower_bound` ($3^m \le \lvert W_m \rvert 2^m$), `liveCount_upper_bound` ($\lvert W_m \rvert 2^m + 2\cdot 2^m \le 3\cdot 3^m$), `two_sided_single_orbit_collapse` ($Y_n \in A_{K_n} \cap B_{L_n} \cap [3^{K_n-1}, 3^{K_n})$), `subcritical_dimension_gap` ($(3^L)^{289} 2^{19K} < (2^{K+L})^{289} 2^{160}$), `finite_scale_elimination` ($I_K = \emptyset \implies$ no immortal $1 \le a < 2^K$), `telescoping_s_unit_forward` & `telescoping_s_unit_backward`. |
| **90** | `HighBitZeroWallAndTargetBTheorems.lean` | 38 | `orbit_lift` ($T^m(a + 2^m u) = T^m(a) + 3^m u$), `high_bit_zero_wall_contraction` ($S(2^m, m+L) \le \mu^{\ast}(K,L) N(m-K)$), `phiScale_bounds` ($\frac{1}{2} t \le \phi(t) \le \frac{3}{2} t$), `targetB_exact_transfer_cell` ($16 L_{n+1} = 15 L_n + 6 D_n$), `upper_lift_conservation_cell` ($16 J_{n+1} = 3 L_n - 2 D_n$), `interior_extinction_constant` ($5\cdot 15^4 < 4\cdot 16^4$), `targetB_iterated_transfer`, and full 2-adic Hensel lifts `astra_2bit_defeat_phase` ($\forall m \ge 3, \exists r: 2^m \mid 15\cdot 3^r + 1$) & `ip2_1bit_defeat_phase` ($\forall m \ge 3, \exists r: 2^m \mid 27\cdot 3^r + 13$). |
| **91** | `BeyondSturmianDioAndLCPTheorems.lean` | 27 | `pow2_dvd_iff_lcp` ($2^L \mid (y-x) \iff \forall i < L, d_i(x)=d_i(y)$), `orbit_lcp_divisibility`, `dio_star_master_bound` ($2^{L+s} < (a+1)3^s$), `no_unbounded_13_8_stammering` (kills all 3-letter AR/Tribonacci words), `no_unbounded_8_5_stammering` (kills all 1-hole Toeplitz / paperfolding words & all `11`-free binary substitution fixed points), `zero_run_pow3_dvd` ($3^m \mid Y_{n+m}$), `global_master_burst_equation`, `char_bias_one_third`. |
| **92** | `TwoPrimeTensorAdaptiveQAndOddCharTheorems.lean` | 13 | `perm6_conservation`, `perm6Inv_perm6` & `perm6_perm6Inv` (exact $6\times 6$ bijective two-prime permutation tensor), `odd_char_recurrence` ($2O_{n+1} = 3O_n - \chi_4(O_n)$), `odd_char_kronecker_transition` ($\chi_4(O_{n+1}) = (-2/O_n)$), `triple_shift_exact_orbit` & `triple_shift_mod19_confinement` ($S_n \bmod 19 \in \{0,6,10\}$), `positive_resampling_minimax` ($\inf_Q \max W \ge L_n$), `adaptive_Q_radon_nikodym_exact`. |
| **93** | `TrackBAndTargetBMahlerReductionTheorems.lean` | 68 | Unconditional end-to-end reductions to full Mahler's $Z$-number conjecture (`¬ ∃ a ≥ 1, Immortal a`): `target1_implies_no_immortal_positive_orbit` ($I_K = \emptyset\ \forall K \ge K_0$), `target2_implies_no_immortal_positive_orbit` ($I_K = \emptyset$ for infinitely many $K$), `target4_implies_no_immortal_positive_orbit` (no infinite $T$-orbit in $\bigcup_K I_K$), `targetB_global_exact_transfer` ($2 L_{\mathrm{int}}(n+1) = 15 L_{\mathrm{int}}(n) + 3 D_{\mathrm{int}}(n)$), `targetB_global_upper_bound` ($L_{\mathrm{int}}(n) \le 10^n$), `immortal_odd_seed_window_spike`, and `targetB_implies_no_immortal_positive_orbit` (`TargetB_Holds ⟹ ¬ ∃ a ≥ 1, Immortal a`). |
| **94** | `BaumSweetSym2MahlerExclusionTheorems.lean` | 8 | Pure-`Polynomial ℤ` **Monomial Universality Theorem** (`monomial_universality_det_eq_C_mul_X_pow`, `monomial_universality_eval_ne_zero`, `monomial_universality_detH0_ne_zero_not_sufficient`) + unconditional $\mathrm{Sym}^2$ Mahler exclusion of **Baum–Sweet** via $d=14, B=84$ `ZMod 7` Cramer certificate ($2^{84} > 3^{48}$, `A_poly_det_ne_zero`, `A_poly_det_monomial`, `baum_sweet_linear_independent`, `baum_sweet_no_rational_orbit`, `baum_sweet_no_positive_orbit`). |
| **95** | `RudinShapiro100AndGeneralRSSym2MahlerExclusionTheorems.lean` | 7 | Unconditional $\mathrm{Sym}^2$ Mahler exclusion of **General Rudin–Shapiro** and the dense-regime benchmark **`RS_100`** ($4$-dilated $\{0,100\}^{\mathbb{N}}$ word) via all-truncated $m=3$ system $(E, R, T)$, $d=16, B=96$ `ZMod 7` Cramer certificate ($2^{96} > 3^{60}$), and Archimedean clearing bound $1 + \frac{3}{2}z_j \le (1 + z_j)^2$ (`rs100_exact_4M_relation`, `A_poly_det_ne_zero`, `rs_triple_linear_independent`, `general_rudin_shapiro_no_rational_orbit`, `general_rudin_shapiro_no_positive_orbit`, `rs100_no_rational_orbit`, `rs100_no_positive_orbit`). |

---

## 5. External Analytic & Computational Results *(Not Formalized in Lean 4 and Not Bundled in This Repository)*
- **Equidistribution & $Z(X) = o(X^{\log_2(3/2)})$ *(External — conditional on Evertse–van der Poorten–Schlickewei)*:** Combining `telescoping_s_unit_forward` (Module #89) with external $S$-unit theory gives $A_K/3^K \Rightarrow \mathrm{Leb}[0,1]$, $A_K \bmod 2^{L'} \Rightarrow \mathrm{Unif}(\mathbb{Z}/2^{L'}\mathbb{Z})$, and $Z(X) = o(X^{\log_2(3/2)})$.
- **Sharpened Fixed-Dim $p$-Adic Subspace Theorem *(External — conditional on Schlickewei 1977)*:** Combining `zero_run_pow3_dvd` (Module #91) with Schlickewei (1977) gives $\#\{j \in [N, (1+\theta)N) : d_j = 1\} \to \infty$ for every $\theta > \log_2(3/2) \approx 0.58496$, eliminating all $N_1(n) = O(\log n)$ and geometric-spacing models.
- **External C++ Enumerations *(Not included in this repository / not Lean-verified)*:** Separate C++ computations report $I_K = \emptyset$ for $K = 15, \dots, 34$, $D(15) = 165$, and $\mu^{\ast}(10,7) = 50 < (3/2)^{10}$, $\mu^{\ast}(11,8) = 67$.
