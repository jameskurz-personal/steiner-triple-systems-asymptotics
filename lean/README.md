# Lean 4.37.0 Formalization Guide (`StsV4`)

**Author:** James Kurz (`james.kurz@gmail.com` · ORCID `0009-0005-1784-7675`), Independent Researcher.

This directory contains the complete, unconditional Lean 4.37.0 formalization of *The Asymptotic Number of Steiner Triple Systems* (version 5.0).

## Summary Metrics

- **Toolchain:** `leanprover/lean4:v4.37.0` with Mathlib `v4.37.0`
- **Library size:** 64 modules (`StsV4/**`), 62,144 lines of Lean
- **Core Lean files:** 68 files (`62,844` lines including `StsV4.lean`, `PalomarChallenge.lean`, `PalomarSolution.lean`, `Audit.lean`)
- **Total Lean files including comparator:** 69 files (`62,967` lines including `scripts/KernelComparator.lean`)
- **Proof hygiene:** `0` `sorry`, `0` `admit`, `0` custom `axiom`, `0` `native_decide`, `0` `unsafe` outside the intentional 11 challenge stubs in `PalomarChallenge.lean`
- **Module headers:** Every `.lean` file (69/69) begins with `module` on line 1
- **Axioms:** All 45 flagship declarations in `Audit.lean` depend strictly on `[propext, Classical.choice, Quot.sound]`
- **Kernel replay:** `LEAN_NUM_THREADS=1 lake env leanchecker` exits `0` on `PalomarSolution`, `StsV4` (replaying all 64 library modules), and `Audit`
- **Comparator:** `scripts/KernelComparator.lean` confirms exact definitional equality between `PalomarChallenge` and `PalomarSolution` on all 11 theorem statements

## Architecture by Paper Section

| Paper Section | Modules | Highlights |
| :--- | :--- | :--- |
| **Core & Definitions** | `Defs`, `PalomarDefs`, `Interop`, `Existence/Kirkman`, `Analysis/Telescoping`, `Prob/{Finite,Freedman}`, `Kernel/Words`, `Gauss/{Moments,Permanent}` | Block systems, Bose–Skolem existence (`stsCount_pos_iff`), Freedman concentration, Gaussian permanent integral |
| **Section 2 (Pattern & Ledger)** | `PatternLemma`, `AsymptoticLedger`, `Ledger/Bridge` | Exact reserve-pattern factorization (Lemma 2.1), $H = 3$ finite ledger, unconditional Proposition 2.2 |
| **Section 3 (Partial Systems)** | `SecondOrderSystem`, `PathFlips`, `Partial/{Loop,Leading,Typical,PathCount,Rare,ManyPaths,Correlations,Expansion,Theorem12}` | Kernel-checked 601-equation rational system (3.12) (`StsV4.SecondOrder.full_system`), Theorem 1.2 (i)–(ii) & Corollary 3.13 |
| **Section 4 (Degree Pinning)** | `Local/{Prescription,Toggles,Contraction,Iterate}`, `Pinning/{ParityMultinomial,Marginals,Concentration,LocalLaw,Ratio,Theorem13}` | Exact finite parity-multinomial identity, Theorem 4.1 (pinned local law), Theorem 1.3 |
| **Section 5 (Colourings & Gap)** | `Colour/{Palette,Pairing,Integral,Cells,Moments,Disjoint,PaletteBridge}`, `Gap/{K6,Abstract,Irreducible,Switching,HighMoments}` | Proposition 5.1, Lemma 5.6, Proposition 5.7, $K_6$ spectral gap ($B^2 = 3I - 2B + 3J$), Proposition 5.8, Corollary 5.9 |
| **Section 6 (Three Groups)** | `Three/{Exchangeable,Reduction,TwoReserves}` | Lemma 6.1, Proposition 6.2 (via algebraic AM–GM + Young), Proposition 6.3, Corollary 6.4 |
| **Section 7 (Fixed-Host Law & Configs)** | `Host/{Tests,Smoothing,Restricted,Switch,RandomGraph,Deletion,Sampling,Coloured,Law,Main,DeletionBridge,SchemeBridge,Configurations,ConfigBridge}` | Theorem 7.1, Proposition 7.13 (`proposition_7_13_reserve` & `proposition_7_13_unconditional`), `W = pairW`, Theorem 1.4 (fixed configurations & $\mathrm{Poisson}(1/168)$ Fano subsystems) |
| **Top-Level Assembly** | `StsV4/Main`, `StsV4`, `PalomarSolution`, `Audit` | Unconditional assembly of Theorems 1.1–1.4, 11/11 Palomar wrappers, 45-theorem axiom audit |

## Running Locally

```bash
cd lean
./verify_all.sh
```
