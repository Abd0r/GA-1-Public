# Grounding Algebra 1 (GA-1) & Co-Evolutionary Leash Formalization

### Machine-Verified Lean 4 Proof Suite for Mahler's $Z$-Number Problem

**Author:** Syed Abdur Rehman Ali (Independent Researcher, India) · `ra2157218@gmail.com` · [ORCID: 0009-0004-6611-2918](https://orcid.org/0009-0004-6611-2918)  
**Toolchain:** Lean 4 (`leanprover/lean4:v4.37.0-rc1`) + Mathlib (`13152f691ca86292b172528f895fe70cfd1b84a2`)  
**Formalization Status:** **318** audited foundational GA-1 declarations (`lean/GA1/`) + **95** standalone zero-`sorry` Lean 4 modules (`lean/CoEvolutionaryLeash/`), totaling **131** audited Lean 4 files using standard axioms `[propext, Classical.choice, Quot.sound]` only (zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms).

---

## Overview

In 1968, Kurt Mahler asked whether there exists a real number $\xi > 0$ whose fractional parts $\{\xi (3/2)^n\}$ remain in $[0, 1/2)$ for all $n \ge 0$ (a **$Z$-number**). Writing $y_n = \lfloor \xi (3/2)^n \rfloor$ and $\varepsilon_n = y_n \bmod 2 \in \{0, 1\}$, this is governed by the integer recurrence

$$2 y_{n+1} = 3 y_n + \varepsilon_n, \qquad \varepsilon_n \in \{0, 1\}, \qquad y_0 \ge 1.$$

This repository contains the complete, self-contained, independently verifiable Lean 4 formalization and mathematical papers for **Grounding Algebra 1 (GA-1)** (Laws 23–73) and its **Benchmark B Closure / Co-Evolutionary Leash** program (Rounds 1–42, Bridge A, Arch 4253, and Twisted Binary–Ternary Intersection / Target B). Among its headline results, the **Co-Evolving $\ell_1$-Ball Symbolic Lattice Annihilator** (Module #68, conditional on `hgrow`) and its **zero-`hgrow` end-to-end unconditional closure** (Module #72, [`UnconditionalStretchedExpEndToEndTheorems.lean`](lean/CoEvolutionaryLeash/UnconditionalStretchedExpEndToEndTheorems.lean)) unconditionally exclude the explicitly constructed strictly convex stretched-exponential sequence `e_stretched` (satisfying $e_{k+1}/e_k \to 1$) and its scaled alternating $\{K, K+1\}$ gap-word orbits with **zero external growth hypothesis** and a constructive non-vacuity witness, using purely elementary, zero-log symbolic-lattice arithmetic. *(Informal remark: unlike classical applications of Schlickewei's 1977 $p$-adic Subspace Theorem to geometric ratios $e_{k+1}/e_k \ge r > 1$, `e_stretched` lies in the sub-geometric regime $e_{k+1}/e_k \to 1$; no comparison with Schlickewei's theorem is formalized in Lean.)*

> **Strict Honesty Statement:** We do **not** claim a proof of Mahler's full 1968 $Z$-number conjecture. The remaining shift-invariant positive-entropy 50/50 wall below $\beta = 1/2$ remains **OPEN** and maps into Mahler's 1968 $Z$-number conjecture via Module #63's unconditional one-way reduction (any positive $\{K, K+1\}$ gap-word orbit for $K \ge 3$ yields a Mahler $Z$-number; full Mahler is equivalent to the unrestricted $Z$-admissible wall $r_t(\varepsilon) < 1/2$).

---

## Papers (Two Editions)

Both complete editions are included in [`papers/`](papers/) in Markdown, LaTeX, and compiled PDF formats:

| Edition | Title & Audience | PDF | Markdown | LaTeX Source |
| :--- | :--- | :--- | :--- | :--- |
| **Version 1 — Journal / arXiv Edition** | *Co-Evolutionary Symbolic Lattice Annihilators for Mahler's $Z$-Number Problem, Part I: Stretched-Exponential Exclusions, Sharp Phase Boundaries, and 92 Machine-Checked Lean 4 Modules* — for number theorists & formal verification researchers | [`GA1_Mahler_Z_Numbers.pdf`](papers/GA1_Mahler_Z_Numbers.pdf) | [`GA1_PAPER.md`](papers/GA1_PAPER.md) | [`GA1_Mahler_Z_Numbers.tex`](papers/GA1_Mahler_Z_Numbers.tex) |
| **Version 2 — Accessible Companion Edition** | *Co-Evolutionary Symbolic Lattice Annihilators for Mahler's $Z$-Number Problem, Part I: A Self-Contained Guide to 92 Machine-Checked Lean 4 Modules* — plain-English intuition, worked examples, full step-by-step proofs, and notation glossary | [`GA1_Mahler_Z_Numbers_Explained.pdf`](papers/GA1_Mahler_Z_Numbers_Explained.pdf) | [`GA1_PAPER_EXPLAINED.md`](papers/GA1_PAPER_EXPLAINED.md) | [`GA1_Mahler_Z_Numbers_Explained.tex`](papers/GA1_Mahler_Z_Numbers_Explained.tex) |

---

## 1-Command Independent Verification

Anyone can clone this repository and independently kernel-verify every Lean 4 proof on their own machine.

### Prerequisites
- [elan](https://lean-lang.org/install/) (the Lean 4 toolchain manager — automatically installs `leanprover/lean4:v4.37.0-rc1` from [`lean/lean-toolchain`](lean/lean-toolchain))
- Python 3 (for the Step 1 comment-aware token audit)

### Run Verification
```bash
git clone https://github.com/Abd0r/GA-1-Public.git
cd GA-1-Public
./verify_all.sh
```

`verify_all.sh` supports three modes:
- `./verify_all.sh` (or `./verify_all.sh --full`): Runs the zero-`sorry`/zero-`admit`/zero-`native_decide`/zero-custom-`axiom` token audit across all 131 Lean files, fetches the prebuilt Mathlib `.olean` cache (`lake exe cache get`), builds foundational `GA1` (`lake build GA1`), and kernel-checks **all 95** standalone modules in `lean/CoEvolutionaryLeash/`.
- `./verify_all.sh --quick`: Runs the full token audit + `lake build GA1` + the **17 flagship modules** (`#62`, `#63`, `#65`, `#67`, `#68`, `#69`, `#70`, `#71`, `#72`, `#73`, `#89`, `#90`, `#91`, `#92`, `#93`, `#94`, `#95`).
- `./verify_all.sh --audit-only`: Runs the comment-aware token audit only (no Lean installation required; finishes in < 1 second).

---

## What Is Proven vs. What Remains Open

| Result / Itinerary Class | Status | Key Quantitative Result / Mechanism | Lean 4 Proof |
| :--- | :--- | :--- | :--- |
| **Foundational GA-1 (Laws 23–73)** | **PROVEN** (see note) | Tri-adic grounding space $\mathcal{X}_{2,3,\infty}$, Shock-to-Shock engine, 3-adic & 2-adic LTE, Bi-local Cantor convergence, Ghost repulsion, CRT coupling, Law 62 sparse-square kill, Law 72 exact escape register *(Note: Theorem 0B covers $\xi \ge 1$ while Module #73 covers all $\xi > 0$; Subspace/AF bridge laws `law44b`, `law45a`, `law54a`, `law55a` are conditional on external-theorem hypotheses)* | [`lean/GA1/Audit.lean`](lean/GA1/Audit.lean) (318 decls) |
| **Linear-complexity kernel threshold** | **PROVEN** (finite inequalities) | Two-Branch Sharpened Theorem C kernel-vector inequalities (`sharpened_theorem_C_branch1/branch2/combined`) and numerical threshold `369/1000 < 1 - 1/log₂ 3` (`sharpened_theorem_C_threshold`); paper-level asymptotic deduction $L_{\mathrm{lin}}(N)/N \ge 1 - 1/\log_2 3 \approx 0.369070$ | [`CoEvolutionaryLeashTheorems.lean`](lean/CoEvolutionaryLeash/CoEvolutionaryLeashTheorems.lean) (#44) |
| **Pigeonhole block-complexity bound** | **PROVEN** (finite inequalities) | 5-line Pigeonhole Multi-Visit finite inequality (`pigeonhole_block_complexity_bound`) and zero-log exclusions (`subcritical_linear_complexity_no_positive_orbit`, `sturmian_complexity_no_positive_orbit`); paper-level asymptotic reading $\liminf p_b(B)/B \ge \frac{K}{K+1}\log_{3/2}(2)$ | [`PigeonholeComplexityDualityAndDegreeDCollapseTheorems.lean`](lean/CoEvolutionaryLeash/PigeonholeComplexityDualityAndDegreeDCollapseTheorems.lean) (#71) |
| **Universal $\{K, K+1\}$ quadratic & discrepancy-conditional cubic seed bounds** | **PROVEN** | All positive & $\mathbb{Z}_{(2)}$-rational orbits: $y_0 \ge 2^{\Omega(K^2)}$ ($y_0 \ge 2^{493}$ at $K=200$, $y_0 \ge 2^{2070}$ at $K=400$); exact dyadic Haar-slope energy identities ($\le 1/4$) and cubic bound $y_0 \ge 2^{1400}$ at $K=200$ under `HasSqrtDiscrepancy` *(no probability measure is formalized in Lean)* | [`UniversalClusteredDominanceTheorems.lean`](lean/CoEvolutionaryLeash/UniversalClusteredDominanceTheorems.lean) (#50), [`UniversalRationalClusteredDominanceTheorems.lean`](lean/CoEvolutionaryLeash/UniversalRationalClusteredDominanceTheorems.lean) (#58), [`FullMeasureCubicSeedBoundAndDyadicEnergyTheorems.lean`](lean/CoEvolutionaryLeash/FullMeasureCubicSeedBoundAndDyadicEnergyTheorems.lean) (#65) |
| **Sturmian, quadratic, Tribonacci, Thue–Morse & Rudin–Shapiro $\{K, K+1\}$** | **PROVEN** | Zero Subspace Theorem / zero Adamczewski–Faverjon: Golden-Ratio Tschakaloff Padé, $\mathrm{dio}(\varepsilon) > \log_2 3$, height-1 Padé, and $\mathrm{Sym}^2$ bivariate Mahler + `ZMod 7` $72\times 72$ Cramer certificate | [`TschakaloffGeneralQuadraticWordsTheorems.lean`](lean/CoEvolutionaryLeash/TschakaloffGeneralQuadraticWordsTheorems.lean) (#60), [`DiophantineExponentAndThueMorseExclusionTheorems.lean`](lean/CoEvolutionaryLeash/DiophantineExponentAndThueMorseExclusionTheorems.lean) (#61), [`RudinShapiroSym2MahlerExclusionTheorems.lean`](lean/CoEvolutionaryLeash/RudinShapiroSym2MahlerExclusionTheorems.lean) (#62) |
| **Positive-entropy $\Omega_{\mathrm{sparse}}$, density zero, Mahler bridge & 3-adic disjointness** | **PROVEN** | Uncountable positive-entropy ($\ge 1/3$ bit/step) exclusion ($K \ge 2$); power-saving density $\le 4(2^M)^{1/K}$; $K \ge 3 \Rightarrow Z$-number ($\le 9/19 < 1/2$); $\widetilde{E}_K^{(3)} \cap \mathbb{Z} = \emptyset$ | [`PositiveEntropyDensityZeroAndMahlerBridgeTheorems.lean`](lean/CoEvolutionaryLeash/PositiveEntropyDensityZeroAndMahlerBridgeTheorems.lean) (#63) |
| **Sparse Annihilator Ladder (`geom 1.38`, `geom 1.30`, $\Omega_{\mathrm{staircase}, 2}$, $\Omega_{\mathrm{staircase}, 34}$)** | **PROVEN** | 2-term ($r > 1.3727$) & 34-term height-3 ($r > 1.2905$) zero-log exclusions; pairwise-disjoint full-entropy staircase classes | [`SparseBinomialStaircaseExclusionTheorems.lean`](lean/CoEvolutionaryLeash/SparseBinomialStaircaseExclusionTheorems.lean) (#67), [`SparseFamily129Geom130ExclusionTheorems.lean`](lean/CoEvolutionaryLeash/SparseFamily129Geom130ExclusionTheorems.lean) (#69) |
| **Stretched-exponential concrete sequence `e_stretched` ($e_{k+1}/e_k \to 1$)** | **PROVEN** (unconditional for `e_stretched` in #72; conditional on `hgrow` in #68) | Co-Evolving $\ell_1$-Ball Symbolic Lattice Annihilator (#68, conditional on `hgrow`) + **zero-`hgrow` end-to-end unconditional exclusion** of the explicitly constructed strictly convex sequence `e_stretched` ($e_{k+1}/e_k \to 1$) and its scaled alternating $\{K, K+1\}$ gap-word orbits with constructive non-vacuity witness (#72). *(General $\lfloor 2^{k^\beta}\rfloor$ for all $\beta \in (1/2, 1)$ and $2^{A\sqrt{k}}$ are paper-level heuristic/analytic extensions, not unconditionally formalized in Lean.)* | [`CoEvolvingL1BallStretchedExpExclusionTheorems.lean`](lean/CoEvolutionaryLeash/CoEvolvingL1BallStretchedExpExclusionTheorems.lean) (#68), [`UnconditionalStretchedExpEndToEndTheorems.lean`](lean/CoEvolutionaryLeash/UnconditionalStretchedExpEndToEndTheorems.lean) (#72) |
| **Sharp obstruction map ($\beta = 1/2$ tightness, state-entropy, sharp duality, degree-$d$ collapse)** | **PROVEN** | Petridis–Plünnecke–Ruzsa tightness of $\beta = 1/2$, Theorem 1B late-block state-entropy obstruction, exact $D_{\mathrm{lin}}/D_{\mathrm{chord}}$, Law 72 §4 no-splitting, Exact Sharp Duality Identity, and 36 closed barrier paradigms | [`ImpossibilityBarriersAndCapacityTheorems.lean`](lean/CoEvolutionaryLeash/ImpossibilityBarriersAndCapacityTheorems.lean) (#64), [`StateEntropyObstructionAndReciprocityTheorems.lean`](lean/CoEvolutionaryLeash/StateEntropyObstructionAndReciprocityTheorems.lean) (#70), [`PigeonholeComplexityDualityAndDegreeDCollapseTheorems.lean`](lean/CoEvolutionaryLeash/PigeonholeComplexityDualityAndDegreeDCollapseTheorems.lean) (#71) |
| **Bidirectional Dedekind $\mathbb{R}_{>0}$ $Z$-number $\leftrightarrow$ $Z$-admissible equivalence** | **PROVEN** | Exact bidirectional equivalence between Mahler $Z$-numbers $\xi \in \mathbb{R}_{>0}$ and $Z$-admissible integer orbits, gap laws, and $\{K,K+1\}$ word-level converse refutation | [`MahlerZAdmissibleEquivalenceTheorems.lean`](lean/CoEvolutionaryLeash/MahlerZAdmissibleEquivalenceTheorems.lean) (#73) |
| **Bridge A & Arch 4253 Algebraic Cores (15 pure-Lean modules, 651 theorems)** | **PROVEN** | Zero-run $3^{s+1}$ CRT, Hermite–Padé $2^L$-divisibility, periodic-shadowing repulsion, 3D $p$-adic subspace algebraic core, universal Sturmian strict spread $> 1/3$, rank-1 obstruction, $y_0$-free double-sided lock, orbit-lattice spectral gap, drain descent, bi-local carry-shadow, signed-carry greedy core | `BridgeA_*.lean` (#74–#77), `Arch4253*.lean` (#78–#88) ([inventory](docs/MODULES_72_TO_92_INVENTORY.md)) |
| **Twisted Binary–Ternary Intersection, High-Bit Zero-Wall & Target B** | **PROVEN** | 4-line exact bounds $(3/2)^m \le \lvert W_m \rvert < 3(3/2)^m$; exact collapse $Y_n \in A_{K_n} \cap B_{L_n}$; integer power-saving dim gap $19/289$; finite-scale elimination ($I_K = \emptyset \implies$ no immortal $a < 2^K$); high-bit zero-wall $S(2^m, m+L) \le \mu^{\ast}(K,L)N(m-K)$; Target B transfer $16 L_{n+1} = 15 L_n + 6 D_n$, interior contraction $5\cdot 15^4 < 4\cdot 16^4$, and 2-adic Hensel defeat phases | [`TwistedBinaryTernaryIntersectionTheorems.lean`](lean/CoEvolutionaryLeash/TwistedBinaryTernaryIntersectionTheorems.lean) (#89), [`HighBitZeroWallAndTargetBTheorems.lean`](lean/CoEvolutionaryLeash/HighBitZeroWallAndTargetBTheorems.lean) (#90) |
| **Beyond-Sturmian $\mathrm{dio}^{\ast} \le \log_2 3$, Exact LCP, $6\times 6$ Tensor, Adaptive $\mathbb{Q}$ & Triple-Shift** | **PROVEN** | Exact $2^L \mid (Y_s - Y_r) \iff d[r:r+L] = d[s:s+L]$; master bound $2^{L+s} < (a+1)3^s$ killing all $(13/8)$-stammering and $(8/5)$-stammering orbits *(paper-level combinatorial corollary: eliminates 3-letter AR/Tribonacci, 1-hole Toeplitz / paperfolding, and `11`-free binary substitution fixed points)*; $6\times 6$ bijective two-prime tensor; odd-character mod-8 Kronecker transition; mod-19 triple-shift confinement; positive-resampling minimax; Adaptive $\mathbb{Q}$ Radon–Nikodym identity | [`BeyondSturmianDioAndLCPTheorems.lean`](lean/CoEvolutionaryLeash/BeyondSturmianDioAndLCPTheorems.lean) (#91), [`TwoPrimeTensorAdaptiveQAndOddCharTheorems.lean`](lean/CoEvolutionaryLeash/TwoPrimeTensorAdaptiveQAndOddCharTheorems.lean) (#92) |
| **End-to-End Track B & Target B $\implies$ Full Mahler Reductions** | **PROVEN** | Unconditional Lean 4 proofs that **Target 1** ($I_K = \emptyset\ \forall K \ge K_0$), **Target 2** ($I_K = \emptyset$ for infinitely many $K$), **Target 4** (no infinite $T$-orbit in $\bigcup_K I_K$), and **Target B** ($\liminf_N \max_{[N, 10N]} D_n^{\mathrm{pop}}(1/4) \le 0$, via global transfer $2 L_{\mathrm{int}}(n+1) = 15 L_{\mathrm{int}}(n) + 3 D_{\mathrm{int}}(n)$, $L_{\mathrm{int}}(n) \le 10^n$, and immortal window spike) each imply **no immortal positive integer orbit exists** | [`TrackBAndTargetBMahlerReductionTheorems.lean`](lean/CoEvolutionaryLeash/TrackBAndTargetBMahlerReductionTheorems.lean) (#93) |
| **Monomial Universality, Baum–Sweet, `RS_100` & General Rudin–Shapiro $\mathrm{Sym}^2$ Mahler Exclusions** | **PROVEN** | Zero Subspace Theorem / zero Adamczewski–Faverjon / zero `Padic` / zero `native_decide`: general **Monomial Universality Theorem** ($\det A(z) = c \cdot z^{md}$, $c \neq 0$, giving $N_A = 0$ + sharpness counterexample); unconditional exclusion of **Baum–Sweet** ($1, K_0(2/3), K_1(2/3)$ 2-adic linear independence via $d=14, B=84$ `ZMod 7` Cramer certificate, $2^{84} > 3^{48}$); unconditional exclusion of **General Rudin–Shapiro** and the dense-regime benchmark **`RS_100`** ($4$-dilated $\{0,100\}^{\mathbb{N}}$ word via all-truncated $m=3$ system $(E, R, T)$, $d=16, B=96$ `ZMod 7` Cramer certificate, $2^{96} > 3^{60}$) from ALL positive & $\mathbb{Z}_{(2)}$-rational $3/2$-orbits | [`BaumSweetSym2MahlerExclusionTheorems.lean`](lean/CoEvolutionaryLeash/BaumSweetSym2MahlerExclusionTheorems.lean) (#94), [`RudinShapiro100AndGeneralRSSym2MahlerExclusionTheorems.lean`](lean/CoEvolutionaryLeash/RudinShapiro100AndGeneralRSSym2MahlerExclusionTheorems.lean) (#95) |
| **Remaining Open Frontier (Full Mahler $Z$-Number Conjecture)** | **OPEN** | Two surviving single-orbit regimes: (i) dense bounded-return $\{0,100\}^{\mathbb{N}}$ ($\mathrm{dio}^{\ast} \le \log_2 3$, $p_d(n) \ge 1.7095n$, sub-critical dim-sum $0.8994 < 1$, with Baum–Sweet, `RS_100` & General RS now eliminated); (ii) zero-density sparse output with unbounded ones per $[N, 1.585N)$. Proving any of Targets 1, 2, 4, or Target B closes full Mahler (kernel-verified in Module #93). | Open Frontier ([`docs/REMAINING_OBSTRUCTIONS.md`](docs/REMAINING_OBSTRUCTIONS.md)) |

---

## Repository Structure

```text
GA-1-Public/
├── README.md                  # Public overview, papers, verification guide & honest status table
├── LICENSE                    # MIT License
├── verify_all.sh              # 1-command token audit + Lean 4 kernel verification (--full / --quick / --audit-only)
├── papers/
│   ├── GA1_PAPER.md                          # Journal / arXiv Edition (Markdown)
│   ├── GA1_Mahler_Z_Numbers.tex              # Journal / arXiv Edition (LaTeX)
│   ├── GA1_Mahler_Z_Numbers.pdf              # Journal / arXiv Edition (15-page compiled PDF)
│   ├── GA1_PAPER_EXPLAINED.md                # Accessible Companion Edition (Markdown)
│   ├── GA1_Mahler_Z_Numbers_Explained.tex    # Accessible Companion Edition (LaTeX)
│   └── GA1_Mahler_Z_Numbers_Explained.pdf    # Accessible Companion Edition (compiled PDF)
├── lean/
│   ├── lean-toolchain         # leanprover/lean4:v4.37.0-rc1
│   ├── lakefile.toml          # Self-contained Mathlib dependency (zero local paths)
│   ├── lake-manifest.json     # Pinned Mathlib rev 13152f691ca86292b172528f895fe70cfd1b84a2
│   ├── GA1.lean               # Root import for Foundational GA-1
│   ├── GA1/                   # 35 foundational GA-1 Lean 4 modules (Laws 23–73, 318 audited decls)
│   └── CoEvolutionaryLeash/   # 95 standalone zero-sorry Lean 4 modules (Rounds 1–42 + Bridge A + Arch 4253 + Twisted Intersection / Target B + Sym^2 Exclusions)
├── docs/
│   ├── CO_EVOLUTIONARY_LEASH.md      # Research architecture & round-by-round breakthroughs
│   ├── LEASH_PROOF_CHAIN.md          # Kernel-verified dependency DAG & theorem ledger
│   ├── UNIVERSAL_COVERAGE.md         # Master coverage matrix across itinerary classes
│   ├── LEASH_BARRIER_ANALYSIS.md     # Closed-barrier taxonomy (original 26 + 10 Track B / Twisted Intersection barriers)
│   ├── LEASH_COUNTEREXAMPLES.md      # Exact witnesses, counterexamples & sharp tightness constructions
│   ├── REMAINING_OBSTRUCTIONS.md     # Exact map of the open frontier (50/50 wall, Model (a) & Model (b'))
│   └── MODULES_72_TO_92_INVENTORY.md # Complete inventory of Modules #72–#92 (Bridge A, Arch 4253, Twisted Intersection, Target B)
└── .github/workflows/
    └── verify.yml             # GitHub Actions CI for token audit & Lean 4 verification
```

---

## Citation

If you build on this formalization or research framework, please cite:

```bibtex
@misc{ali2026ga1,
  author       = {Syed Abdur Rehman Ali},
  title        = {Grounding Algebra 1 (GA-1): Tri-Adic Structure, Symbolic Lattice Annihilators, and Sharp Obstruction Map of Mahler's Z-Number Problem},
  year         = {2026},
  howpublished = {\url{https://github.com/Abd0r/GA-1-Public}},
  note         = {Lean 4 + Mathlib formalization (318 foundational declarations + 95 standalone modules)}
}
```

## License

Released under the [MIT License](LICENSE).
