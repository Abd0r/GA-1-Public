# Grounding Algebra 1 (GA-1) & Co-Evolutionary Leash Formalization

### Machine-Verified Lean 4 Proof Suite for Mahler's $Z$-Number Problem

**Author:** Syed Abdur Rehman Ali (Independent Researcher, India) · `ra2157218@gmail.com` · [ORCID: 0009-0004-6611-2918](https://orcid.org/0009-0004-6611-2918)  
**Toolchain:** Lean 4 (`leanprover/lean4:v4.37.0-rc1`) + Mathlib (`13152f691ca86292b172528f895fe70cfd1b84a2`)  
**Formalization Status:** **318** audited foundational GA-1 declarations (`lean/GA1/`) + **72** standalone zero-`sorry` Lean 4 modules (`lean/CoEvolutionaryLeash/`), using standard axioms `[propext, Classical.choice, Quot.sound]` only (zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms).

---

## Overview

In 1968, Kurt Mahler asked whether there exists a real number $\xi > 0$ whose fractional parts $\{\xi (3/2)^n\}$ remain in $[0, 1/2)$ for all $n \ge 0$ (a **$Z$-number**). Writing $y_n = \lfloor \xi (3/2)^n \rfloor$ and $\varepsilon_n = y_n \bmod 2 \in \{0, 1\}$, this is governed by the integer recurrence

$$2 y_{n+1} = 3 y_n + \varepsilon_n, \qquad \varepsilon_n \in \{0, 1\}, \qquad y_0 \ge 1.$$

This repository contains the complete, self-contained, independently verifiable Lean 4 formalization and mathematical papers for **Grounding Algebra 1 (GA-1)** (Laws 23–73) and its **Benchmark B Closure / Co-Evolutionary Leash** program (Rounds 1–42). Among its headline results, the **Co-Evolving $\ell_1$-Ball Symbolic Lattice Annihilator** (Module #68) and its **zero-`hgrow` end-to-end unconditional closure** (Module #72, [`UnconditionalStretchedExpEndToEndTheorems.lean`](lean/CoEvolutionaryLeash/UnconditionalStretchedExpEndToEndTheorems.lean)) unconditionally exclude concrete strictly convex stretched-exponential staircases ($\beta = 3/4 \in (1/2, 1)$) and their alternating $\{K, K+1\}$ gap-word orbits with **zero external growth hypothesis** and a constructive non-vacuity witness, **strictly surpassing Schlickewei's 1977 $p$-adic Subspace Theorem** in the regime $e_{k+1}/e_k \to 1$ using purely elementary, zero-log symbolic-lattice arithmetic.

> **Strict Honesty Statement:** We do **not** claim a proof of Mahler's full 1968 $Z$-number conjecture. The remaining shift-invariant positive-entropy 50/50 wall below $\beta = 1/2$ remains **OPEN** and maps into Mahler's 1968 $Z$-number conjecture via Module #63's unconditional one-way reduction (any positive $\{K, K+1\}$ gap-word orbit for $K \ge 3$ yields a Mahler $Z$-number; full Mahler is equivalent to the unrestricted $Z$-admissible wall $r_t(\varepsilon) < 1/2$).

---

## Papers (Two Editions)

Both complete editions are included in [`papers/`](papers/) in Markdown, LaTeX, and compiled PDF formats:

| Edition | Title & Audience | PDF | Markdown | LaTeX Source |
| :--- | :--- | :--- | :--- | :--- |
| **Version 1 — Journal / arXiv Edition (15 pp.)** | *Co-Evolutionary Symbolic Lattice Annihilators for Mahler's $Z$-Number Problem, Part I: Stretched-Exponential Exclusions, Sharp Phase Boundaries, and 71 Machine-Checked Lean 4 Modules* — for number theorists & formal verification researchers | [`GA1_Mahler_Z_Numbers.pdf`](papers/GA1_Mahler_Z_Numbers.pdf) | [`GA1_PAPER.md`](papers/GA1_PAPER.md) | [`GA1_Mahler_Z_Numbers.tex`](papers/GA1_Mahler_Z_Numbers.tex) |
| **Version 2 — Accessible Companion Edition (15 pp.)** | *Co-Evolutionary Symbolic Lattice Annihilators for Mahler's $Z$-Number Problem, Part I: A Self-Contained Guide to 71 Machine-Checked Lean 4 Modules* — plain-English intuition, worked examples, full step-by-step proofs, and notation glossary | [`GA1_Mahler_Z_Numbers_Explained.pdf`](papers/GA1_Mahler_Z_Numbers_Explained.pdf) | [`GA1_PAPER_EXPLAINED.md`](papers/GA1_PAPER_EXPLAINED.md) | [`GA1_Mahler_Z_Numbers_Explained.tex`](papers/GA1_Mahler_Z_Numbers_Explained.tex) |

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
- `./verify_all.sh` (or `./verify_all.sh --full`): Runs the zero-`sorry`/zero-`admit`/zero-`native_decide`/zero-custom-`axiom` token audit across all 108 Lean files, fetches the prebuilt Mathlib `.olean` cache (`lake exe cache get`), builds foundational `GA1` (`lake build GA1`), and kernel-checks **all 72** standalone modules in `lean/CoEvolutionaryLeash/`.
- `./verify_all.sh --quick`: Runs the full token audit + `lake build GA1` + the **9 flagship modules** (`#62`, `#63`, `#65`, `#67`, `#68`, `#69`, `#70`, `#71`, `#72`).
- `./verify_all.sh --audit-only`: Runs the comment-aware token audit only (no Lean installation required; finishes in < 1 second).

---

## What Is Proven vs. What Remains Open

| Result / Itinerary Class | Status | Key Quantitative Result / Mechanism | Lean 4 Proof |
| :--- | :--- | :--- | :--- |
| **Foundational GA-1 (Laws 23–73)** | **PROVEN** | Tri-adic grounding space $\mathcal{X}_{2,3,\infty}$, Shock-to-Shock engine, 3-adic & 2-adic LTE, Bi-local Cantor convergence, Ghost repulsion, CRT coupling, Law 62 sparse-square kill, Law 72 exact escape register | [`lean/GA1/Audit.lean`](lean/GA1/Audit.lean) (318 decls) |
| **Universal linear complexity floor** | **PROVEN** | $L_{\mathrm{lin}}(N)/N \ge 1 - 1/\log_2 3 \approx 0.369070$ (Two-Branch Sharpened Theorem C) | [`CoEvolutionaryLeashTheorems.lean`](lean/CoEvolutionaryLeash/CoEvolutionaryLeashTheorems.lean) (#44) |
| **Universal block complexity floor** | **PROVEN** | $\liminf p_b(B)/B \ge \frac{K}{K+1}\log_{3/2}(2) \approx 1.7095(1 - \frac{1}{K+1})$ (5-line Pigeonhole Multi-Visit) | [`PigeonholeComplexityDualityAndDegreeDCollapseTheorems.lean`](lean/CoEvolutionaryLeash/PigeonholeComplexityDualityAndDegreeDCollapseTheorems.lean) (#71) |
| **Universal $\{K, K+1\}$ quadratic & full-measure cubic seed bounds** | **PROVEN** | All positive & $\mathbb{Z}_{(2)}$-rational orbits: $y_0 \ge 2^{\Omega(K^2)}$ ($y_0 \ge 2^{493}$ at $K=200$, $y_0 \ge 2^{2070}$ at $K=400$); full-measure 50/50 Haar-energy cubic bound $y_0 \ge 2^{\Omega(K^3)}$ ($y_0 \ge 2^{1400}$ at $K=200$) | [`UniversalClusteredDominanceTheorems.lean`](lean/CoEvolutionaryLeash/UniversalClusteredDominanceTheorems.lean) (#50), [`UniversalRationalClusteredDominanceTheorems.lean`](lean/CoEvolutionaryLeash/UniversalRationalClusteredDominanceTheorems.lean) (#58), [`FullMeasureCubicSeedBoundAndDyadicEnergyTheorems.lean`](lean/CoEvolutionaryLeash/FullMeasureCubicSeedBoundAndDyadicEnergyTheorems.lean) (#65) |
| **Sturmian, quadratic, Tribonacci, Thue–Morse & Rudin–Shapiro $\{K, K+1\}$** | **PROVEN** | Zero Subspace Theorem / zero Adamczewski–Faverjon: Golden-Ratio Tschakaloff Padé, $\operatorname{dio}(\varepsilon) > \log_2 3$, height-1 Padé, and $\operatorname{Sym}^2$ bivariate Mahler + `ZMod 7` $72\times 72$ Cramer certificate | [`TschakaloffGeneralQuadraticWordsTheorems.lean`](lean/CoEvolutionaryLeash/TschakaloffGeneralQuadraticWordsTheorems.lean) (#60), [`DiophantineExponentAndThueMorseExclusionTheorems.lean`](lean/CoEvolutionaryLeash/DiophantineExponentAndThueMorseExclusionTheorems.lean) (#61), [`RudinShapiroSym2MahlerExclusionTheorems.lean`](lean/CoEvolutionaryLeash/RudinShapiroSym2MahlerExclusionTheorems.lean) (#62) |
| **Positive-entropy $\Omega_{\mathrm{sparse}}$, density zero, Mahler bridge & 3-adic disjointness** | **PROVEN** | Uncountable positive-entropy ($\ge 1/3$ bit/step) exclusion ($K \ge 2$); power-saving density $\le 4(2^M)^{1/K}$; $K \ge 3 \Rightarrow Z$-number ($\le 9/19 < 1/2$); $\widetilde{E}_K^{(3)} \cap \mathbb{Z} = \emptyset$ | [`PositiveEntropyDensityZeroAndMahlerBridgeTheorems.lean`](lean/CoEvolutionaryLeash/PositiveEntropyDensityZeroAndMahlerBridgeTheorems.lean) (#63) |
| **Sparse Annihilator Ladder (`geom 1.38`, `geom 1.30`, $\Omega_{\mathrm{staircase}, 2}$, $\Omega_{\mathrm{staircase}, 34}$)** | **PROVEN** | 2-term ($r > 1.3727$) & 34-term height-3 ($r > 1.2905$) zero-log exclusions; pairwise-disjoint full-entropy staircase classes | [`SparseBinomialStaircaseExclusionTheorems.lean`](lean/CoEvolutionaryLeash/SparseBinomialStaircaseExclusionTheorems.lean) (#67), [`SparseFamily129Geom130ExclusionTheorems.lean`](lean/CoEvolutionaryLeash/SparseFamily129Geom130ExclusionTheorems.lean) (#69) |
| **Stretched-exponential staircases $e_k = \lfloor 2^{k^\beta} \rfloor$ ($\beta > 1/2$) & $2^{A\sqrt{k}}$** | **PROVEN** | **Strictly beats Schlickewei's 1977 $p$-adic Subspace Theorem** ($e_{k+1}/e_k \to 1$): Co-Evolving $\ell_1$-Ball Symbolic Lattice Annihilator (#68) + **zero-`hgrow` end-to-end unconditional exclusion** of concrete strictly convex $\beta=3/4$ sequence `e_stretched` and its $\{K, K+1\}$ gap-word orbits with constructive non-vacuity witness (#72) | [`CoEvolvingL1BallStretchedExpExclusionTheorems.lean`](lean/CoEvolutionaryLeash/CoEvolvingL1BallStretchedExpExclusionTheorems.lean) (#68), [`UnconditionalStretchedExpEndToEndTheorems.lean`](lean/CoEvolutionaryLeash/UnconditionalStretchedExpEndToEndTheorems.lean) (#72) |
| **Sharp obstruction map ($\beta = 1/2$ tightness, state-entropy, sharp duality, degree-$d$ collapse)** | **PROVEN** | Petridis–Plünnecke–Ruzsa tightness of $\beta = 1/2$, Theorem 1B late-block state-entropy obstruction, exact $D_{\mathrm{lin}}/D_{\mathrm{chord}}$, Law 72 §4 no-splitting, Exact Sharp Duality Identity, and 26 closed barrier paradigms | [`ImpossibilityBarriersAndCapacityTheorems.lean`](lean/CoEvolutionaryLeash/ImpossibilityBarriersAndCapacityTheorems.lean) (#64), [`StateEntropyObstructionAndReciprocityTheorems.lean`](lean/CoEvolutionaryLeash/StateEntropyObstructionAndReciprocityTheorems.lean) (#70), [`PigeonholeComplexityDualityAndDegreeDCollapseTheorems.lean`](lean/CoEvolutionaryLeash/PigeonholeComplexityDualityAndDegreeDCollapseTheorems.lean) (#71) |
| **Remaining 50/50 Wall ($\beta \le 1/2$, shift-invariant positive entropy)** | **OPEN** | **One-way reduction to Mahler $Z$-numbers for all $K \ge 3$ (Module #63; full Mahler $\iff$ unrestricted $Z$-admissible wall $r_t(\varepsilon) < 1/2$)** (also open: `Cubic gap`, `Raw V_sqrt`, Baum–Sweet, Paperfolding) | Open Frontier ([`docs/REMAINING_OBSTRUCTIONS.md`](docs/REMAINING_OBSTRUCTIONS.md)) |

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
│   ├── GA1_Mahler_Z_Numbers.pdf              # Journal / arXiv Edition (16-page compiled PDF)
│   ├── GA1_PAPER_EXPLAINED.md                # Accessible Companion Edition (Markdown)
│   ├── GA1_Mahler_Z_Numbers_Explained.tex    # Accessible Companion Edition (LaTeX)
│   └── GA1_Mahler_Z_Numbers_Explained.pdf    # Accessible Companion Edition (compiled PDF)
├── lean/
│   ├── lean-toolchain         # leanprover/lean4:v4.37.0-rc1
│   ├── lakefile.toml          # Self-contained Mathlib dependency (zero local paths)
│   ├── lake-manifest.json     # Pinned Mathlib rev 13152f691ca86292b172528f895fe70cfd1b84a2
│   ├── GA1.lean               # Root import for Foundational GA-1
│   ├── GA1/                   # 35 foundational GA-1 Lean 4 modules (Laws 23–73, 318 audited decls)
│   └── CoEvolutionaryLeash/   # 72 standalone zero-sorry Lean 4 modules (Rounds 1–42)
├── docs/
│   ├── CO_EVOLUTIONARY_LEASH.md      # Research architecture & round-by-round breakthroughs
│   ├── LEASH_PROOF_CHAIN.md          # Kernel-verified dependency DAG & theorem ledger
│   ├── UNIVERSAL_COVERAGE.md         # Master coverage matrix across itinerary classes
│   ├── LEASH_BARRIER_ANALYSIS.md     # 26-paradigm closed-barrier taxonomy
│   ├── LEASH_COUNTEREXAMPLES.md      # Exact witnesses, counterexamples & sharp tightness constructions
│   └── REMAINING_OBSTRUCTIONS.md     # Exact map of the open 50/50 wall below β = 1/2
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
  note         = {Lean 4 + Mathlib formalization (318 foundational declarations + 72 standalone modules)}
}
```

## License

Released under the [MIT License](LICENSE).
