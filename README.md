# The Asymptotic Number of Steiner Triple Systems

**James Kurz** (`james.kurz@gmail.com` · [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675))

[![Palomar PALOMAR-2027-01-02-000092](https://data.palomar-registry.org/badges/PALOMAR-2027-01-02-000092.svg)](https://palomar-registry.org/entry?id=PALOMAR-2027-01-02-000092)

[Paper (PDF)](paper/paper.pdf) · [Lean statements](lean/PalomarChallenge.lean) · [Lean guide](lean/README.md) · [Zenodo (latest version)](https://doi.org/10.5281/zenodo.25651760) · [Hexagon](https://hexagonmath.org/2612.08276) · [Palomar PALOMAR-2027-01-02-000092](https://palomar-registry.org/entry?id=PALOMAR-2027-01-02-000092)

How many Steiner triple systems exist on $n$ labelled points? Wilson (1974) conjectured and Keevash (2018) proved the leading exponential term $(n/\mathrm{e}^2)^{n(n-1)/6}$ up to a factor of $\mathrm{e}^{o(n^2)}$. This paper establishes the complete $(1+o(1))$ asymptotic formula through all admissible orders $n \equiv 1, 3 \pmod 6$:

$$S_n = (1 + o(1)) \sqrt{\frac{3}{2}}\,\mathrm{e}^{19/72}\left(\frac{n}{\mathrm{e}^2}\right)^{n(n-1)/6}\exp\!\left(\left(\frac{1}{12} + \frac{\log 2}{2}\right)n\right).$$

As a consequence of the same fixed-host local law, any fixed partial triple system of $b$ blocks appears in a uniformly random Steiner triple system with probability $(1+o(1))n^{-b}$, and the number of order-$7$ (Fano plane) subsystems converges in distribution to $\mathrm{Poisson}(1/168)$, giving a positive asymptotic probability $1 - \mathrm{e}^{-1/168}$ of containing a Fano plane. The entire proof of Theorems 1.1–1.4 is formalized unconditionally in Lean 4.37.0 over Mathlib (64 library modules, 62,144 lines of Lean; 68 core Lean files / 62,844 lines; 69 Lean files / 62,967 lines including the kernel comparator script), and one command checks both the Python verification scripts and the full Lean proof.

## Verify in One Command

```bash
git clone https://github.com/jameskurz-personal/steiner-triple-systems-asymptotics.git
cd steiner-triple-systems-asymptotics
./verify_all.sh
```

The script exits `0` only if every gate passes:

- **Python checks.** Two deterministic scripts in [`scripts/`](scripts/) independently verify the 601-equation rational-function system (3.12) of Section 3 (`second_order.py`) and Tables 1 and 3 together with the 280-digit asymptotic ledger evaluation (`verify_tables.py`) under `python3 -I -W error`.
- **Source hygiene & strict Lean 4.37.0 build.** Every `.lean` file begins with a Lean 4 `module` header, zero proof files outside `PalomarChallenge.lean` contain `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`, `lake build --wfail StsV4 PalomarSolution Audit` compiles with zero errors and zero warnings, and `lake build PalomarChallenge` compiles the Mathlib-only specification separately.
- **Independent kernel replay.** `LEAN_NUM_THREADS=1 lake env leanchecker` replays `PalomarSolution`, `StsV4` (covering all 64 library modules), and `Audit` through the Lean kernel a second time.
- **Strict standard-axiom audit.** [`lean/Audit.lean`](lean/Audit.lean) prints the axiom dependencies of all 45 flagship declarations (all 11 `PalomarSolution` wrappers plus Theorems 1.1–1.4, Theorem 4.1, Theorem 7.1, and selected intermediate propositions). The verifier parses all 45 lines and fails unless every declaration depends strictly on `[propext, Classical.choice, Quot.sound]`.
- **Statement comparator.** [`lean/scripts/KernelComparator.lean`](lean/scripts/KernelComparator.lean) checks in kernel terms that all 11 proved statements in `PalomarSolution` are definitionally identical to the Mathlib-only specifications in [`lean/PalomarChallenge.lean`](lean/PalomarChallenge.lean).

| Option | Use |
| :--- | :--- |
| `--python-only` | Run only the Python scripts (a few seconds) |
| `--lean-only` | Run only the Lean 4.37.0 verification gates |
| `--keep-build` | Build incrementally instead of fetching cache first |
| `--skip-build` | Repeat `leanchecker`, axiom audit, and comparator on an existing build |
| `--jobs N` | Limit Lean build threads |

You need `git`, Python 3, and [elan](https://github.com/leanprover/elan). On our reference build machine (macOS ARM64, 27 December 2026), a clean from-scratch Lean build took about 4 minutes once Mathlib's `v4.37.0` cache was fetched.

### 5-Minute Referee Statement Check

Because the Lean kernel and `leanchecker` check every proof step, a referee only needs to inspect the formal statements in [`lean/PalomarChallenge.lean`](lean/PalomarChallenge.lean) (which imports only Mathlib and uses intentional `sorry` stubs, tied to `PalomarSolution.lean` by the kernel comparator) and, for Theorem 1.4, the definitions in [`lean/StsV4/Host/Configurations.lean`](lean/StsV4/Host/Configurations.lean) together with the theorems in [`lean/StsV4/Main.lean`](lean/StsV4/Main.lean#L269-L307).

**1. The definitions.** A Steiner triple system on `Fin n` is a `Finset` of `3`-element subsets covering every distinct pair exactly once, and `stsCount n` is its cardinality ([`PalomarChallenge.lean`](lean/PalomarChallenge.lean#L59-L116)):

```lean
def IsSTS (B : Finset (Finset α)) : Prop :=
  (∀ b ∈ B, b.card = 3) ∧ ∀ u v : α, u ≠ v → ∃! b, b ∈ B ∧ u ∈ b ∧ v ∈ b

abbrev SteinerTripleSystem (n : ℕ) := {B : Finset (Finset (Fin n)) // IsSTS B}

noncomputable def stsCount (n : ℕ) : ℕ := Fintype.card (SteinerTripleSystem n)

def Admissible (n : ℕ) : Prop := n % 6 = 1 ∨ n % 6 = 3

noncomputable def mainStsFormula (n : ℕ) : ℝ :=
  Real.sqrt (3 / 2) * Real.exp (19 / 72) *
    ((n : ℝ) / Real.exp 2) ^ ((n : ℝ) * ((n : ℝ) - 1) / 6) *
      Real.exp ((1 / 12 + Real.log 2 / 2) * n)
```

**2. Theorem 1.1 in full** ([`PalomarChallenge.lean`](lean/PalomarChallenge.lean#L277-L285)):

```lean
theorem main_thm_1_1 :
    Tendsto (fun n : ℕ => (stsCount n : ℝ) / mainStsFormula n)
      (atTop ⊓ 𝓟 {n | Admissible n}) (𝓝 1)

theorem main_thm_1_1_log :
    Tendsto (fun n : ℕ => Real.log (stsCount n) - mainStsLog n)
      (atTop ⊓ 𝓟 {n | Admissible n}) (𝓝 0)
```

## Paper-to-Lean Theorem Map

| Paper result | Description | Lean declaration |
| :--- | :--- | :--- |
| **Theorem 1.1** | Full $(1+o(1))$ asymptotic formula for $S_n$ (ratio & log) | [`PalomarStsV4.main_thm_1_1`](lean/PalomarSolution.lean#L48), [`main_thm_1_1_log`](lean/PalomarSolution.lean#L54) |
| **Theorem 1.2 (i)–(ii)** | Partial Steiner triple systems up to $1 + O(\log N / N)$ | [`PalomarStsV4.main_thm_1_2_ratio`](lean/PalomarSolution.lean#L64), [`main_thm_1_2_count`](lean/PalomarSolution.lean#L75) |
| **Theorem 1.3** | Pinning leave degrees ($H \asymp N^\kappa$, $0 < \kappa < 1/3$, prescribed $H/(H-2)$ degree list with parity and divisibility) | [`PalomarStsV4.main_thm_1_3`](lean/PalomarSolution.lean#L86), [`main_thm_1_3_log`](lean/PalomarSolution.lean#L95) |
| **Theorem 1.4 (i)–(iii)** | Fixed configurations $(1+o(1))n^{-b}$ & $\mathrm{Poisson}(1/168)$ Fano subsystems | [`StsV4.Main.theorem_1_4_i`](lean/StsV4/Main.lean#L269), [`theorem_1_4_ii`](lean/StsV4/Main.lean#L276), [`theorem_1_4_iii_poisson_prob`](lean/StsV4/Main.lean#L294) |
| **Lemma 2.1** | Reserve-pattern factorization & finite ledger for $H = 3$ | [`PalomarStsV4.lemma_2_1_independent`](lean/PalomarSolution.lean#L113), [`lemma_2_1_bounds`](lean/PalomarSolution.lean#L119), [`lemma_2_1_sum`](lean/PalomarSolution.lean#L127), [`lemma_2_1_finite_ledger`](lean/PalomarSolution.lean#L133) |
| **Proposition 2.2** | Asymptotic ledger $U_H$ matching $L_n + cn + C_0$ ($H \asymp n^a$, $0 < a < 1/100$, admissible $n$) | [`PalomarStsV4.prop_2_2`](lean/PalomarSolution.lean#L145) |
| **System (3.12)** | Exact 601-equation rational system for $c_2(q)$ | [`StsV4.SecondOrder.full_system`](lean/StsV4/SecondOrderSystem.lean#L581) |
| **Theorem 4.1** | Pinned local law for random packings | [`StsV4.Pinning.LocalLaw.theorem_4_1`](lean/StsV4/Pinning/LocalLaw.lean#L913) |
| **Proposition 5.1** | First and second moments of random edge-colourings | [`StsV4.Colour.Moments.palette_moments`](lean/StsV4/Colour/Moments.lean#L387) |
| **Proposition 5.7** | Disjoint random tuples avoiding a sparse graph | [`StsV4.Colour.Disjoint.proposition57`](lean/StsV4/Colour/Disjoint.lean#L1256) |
| **Prop. 5.8 & Cor. 5.9** | Spectral gap and high moments for $K_6$-switchings | [`StsV4.Gap.proposition_5_8`](lean/StsV4/Gap/Switching.lean#L1940), [`corollary_5_9`](lean/StsV4/Gap/HighMoments.lean#L242) |
| **Props. 6.2–6.3 & Cor. 6.4** | Three-group exchangeability & two-reserve comparison | [`StsV4.Main.proposition_6_2`](lean/StsV4/Main.lean#L188), [`proposition_6_3`](lean/StsV4/Main.lean#L203), [`corollary_6_4`](lean/StsV4/Main.lean#L250) |
| **Theorem 7.1** | Fixed-host local law for packings avoiding $F$ | [`StsV4.Host.SchemeBridge.theorem_7_1_unconditional`](lean/StsV4/Host/SchemeBridge.lean#L180) |
| **Proposition 7.13** | Fourth-moment concentration ($O(k^3/N)$ rate via `HostLaw`, and floor-power $o(1)$ specialization) | [`StsV4.Host.proposition_7_13_reserve`](lean/StsV4/Host/Main.lean#L458), [`StsV4.Host.SchemeBridge.proposition_7_13_unconditional`](lean/StsV4/Host/SchemeBridge.lean#L184) |

## Repository Structure

```text
.
├── verify_all.sh                    # One-command verifier (Python + Lean + leanchecker + axioms + comparator)
├── paper/
│   ├── paper.pdf                    # Compiled manuscript (v5.0, 58 pages)
│   ├── paper.tex                    # Main LaTeX source
│   ├── steiner_triple_systems_v5.tex# Flattened single-file LaTeX source
│   └── sections/                    # Section-by-section LaTeX sources
├── scripts/
│   ├── second_order.py              # Independent symbolic check of the 601 rational-function equations (3.12)
│   └── verify_tables.py             # Independent check of Tables 1 and 3 and 280-digit ledger algebra
├── lean/
│   ├── PalomarChallenge.lean        # Standalone Mathlib-only specification (11 challenge stubs)
│   ├── PalomarSolution.lean         # One-term wrappers discharging all 11 stubs (zero sorry)
│   ├── StsV4.lean                   # Library root importing all 64 proof modules
│   ├── StsV4/                       # 64 Lean 4.37.0 proof modules (62,144 lines)
│   ├── Audit.lean                   # #print axioms audit of 45 flagship declarations
│   ├── comparator_sts_v4.json       # Palomar comparator configuration
│   ├── formalization.yaml           # Palomar v0.4 formalization metadata
│   ├── scripts/KernelComparator.lean# Kernel-level statement equivalence verifier
│   └── verify_all.sh                # 5-gate Lean verification script
└── .github/workflows/verify.yml     # GitHub Actions CI running Python + strict Lean build + leanchecker + comparator
```

## Provenance, Verification Scope, and License

- **Author:** James Kurz (`james.kurz@gmail.com`, ORCID [`0009-0005-1784-7675`](https://orcid.org/0009-0005-1784-7675)), Independent Researcher.
- **AI disclosure:** The author chose the problem, set the targets, directed the proof architecture and formalization, and takes full responsibility for the content. The mathematical proofs, manuscript, verification scripts, and Lean 4.37.0 formalization were produced under this direction using large language models and automated proof-checking tools, with independent cross-family adversarial reviews and prior-art scans.
- **Scope note:** Mechanical verification in Lean 4 checks that all formalized theorems follow from Mathlib and Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and eliminates any dependence on external scripts for the 601-equation system (3.12). It does not substitute for external human peer review or independent human inspection of statement fidelity between the paper and `PalomarChallenge.lean` (or `StsV4/Main.lean` for Theorem 1.4).
- **License:** Creative Commons Attribution 4.0 International ([CC BY 4.0](LICENSE)).
