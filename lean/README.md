# Lean formalization

[Overview](../README.md) · [The main theorems](docs/theorems.md) · [Correspondence with the paper](docs/correspondence.md) · [Differences from the paper](docs/differences.md) · [Credits](docs/credits.md)

A complete formalization in [Lean 4](https://lean-lang.org) and [Mathlib](https://github.com/leanprover-community/mathlib4) of the [paper](../paper/quantum-diffusion.pdf): Theorems 1, 2 and 3 and everything they use. The library has about 475,000 lines in 3,800 files, not counting comments and blank lines. It contains no `sorry`, no axiom besides the standard ones (`propext`, `Classical.choice`, `Quot.sound`), and no option which bypasses the kernel. It depends on Mathlib only.

## Main results

| In the paper | Statement | Proof |
|---|---|---|
| Theorem 1: delocalization and quantum diffusion | [`QD.Main.Stmt`](QD/Statements/Main.lean#L66) | [`QD/Proofs/Main.lean`](QD/Proofs/Main.lean#L101) |
| Theorems 2 and 3: random conductances, and diffusion at one energy | [`QD.RandomLocal.Stmt`](QD/Statements/RandomLocal.lean#L83) | [`QD/Proofs/RandomLocal.lean`](QD/Proofs/RandomLocal.lean#L127) |
| Theorem 3.3: the induction over lengths | [`QD.Induction.Stmt`](QD/Statements/M9/Induction.lean#L77) | [`QD/Proofs/Induction.lean`](QD/Proofs/Induction.lean#L76) |
| Proposition 3.4: boundary values | [`QD.Boundaryvalues.Stmt`](QD/Statements/P1/Boundaryvalues.lean#L78) | [`QD/Proofs/Boundaryvalues.lean`](QD/Proofs/Boundaryvalues.lean#L64) |
| Proposition 3.5: homogenization at one length | [`QD.Onelength.Stmt`](QD/Statements/P1/Onelength.lean#L64) | [`QD/Proofs/Onelength.lean`](QD/Proofs/Onelength.lean#L74) |
| Proposition 3.6: the limit of the coefficients | [`QD.Coefficients.Stmt`](QD/Statements/P1/Coefficients.lean#L60) | [`QD/Proofs/Coefficients.lean`](QD/Proofs/Coefficients.lean#L51) |
| Proposition 3.7: the evolution between two sites | [`QD.Evolution.Stmt`](QD/Statements/P1/Evolution.lean#L56) | [`QD/Proofs/Evolution.lean`](QD/Proofs/Evolution.lean#L59) |
| Proposition 3.8: filtered local preparations | [`QD.Preparations.Stmt`](QD/Statements/P1/Preparations.lean#L52) | [`QD/Proofs/Preparations.lean`](QD/Proofs/Preparations.lean#L54) |

The last column leads to the proof of each result from the results which it uses. The files in [`QD/Final`](QD/Final) insert all of these into each other, so that the theorems in [`QD/Final.lean`](QD/Final.lean) have no hypotheses left. The [correspondence](docs/correspondence.md) lists every numbered result of the paper with its statements and proofs in Lean.

## How close it is to the paper

The theorems are those of the paper, and the proof has the same architecture: the same induction over lengths, with the same hypothesis, and the same propositions. Inside the proofs the Lean sometimes takes another way. The main examples:

- The existence of the shifted resolvent (Proposition 5.1) is proved by continuation in a parameter, and not with Brouwer's fixed point theorem.
- The drift which appears when the Brownian motion is conditioned on a rare event (Section 13) is constructed directly for this event, and not taken from Föllmer's representation.
- The spectral densities are obtained from the boundary values of the resolvent, and not from Lemma 15.6.
- Some estimates of norms use sums over matrix entries instead of nets of unit vectors.

The page [Differences from the paper](docs/differences.md) lists the differences, and the few remarks of the paper which are not in Lean.

## What the theorems say

The page [The main theorems](docs/theorems.md) explains the formal statements in words. The main points:

- The matrix $H$ is any random matrix, on any probability space, with the law described in the paper. The existence of such a matrix is a theorem of its own.
- The constants are chosen before the probability space. They depend on what the paper says, and this is visible in the order of the quantifiers.
- Functions of the unbounded operator $H$, such as $e^{-itH}$, are given by its Borel functional calculus, which is constructed in the library `UnboundedSpectral`.
- Theorems 2 and 3 are one statement, because they share the matrix $D_M$.

## How it is checked

- **Build.** Lean checks every proof when the library is built.
- **Sources.** [`scripts/check-sources.py`](scripts/check-sources.py) checks that the code contains no `sorry`, no axiom and no option which bypasses the kernel.
- **Axioms.** [`scripts/check-axioms.py`](scripts/check-axioms.py) asks Lean for the axioms of the main theorems.
- **Comparator.** [`Comparator/Main/Challenge.lean`](Comparator/Main/Challenge.lean) states Theorems 1, 2 and 3 in one file of about 690 lines. It imports only Mathlib and contains every definition which the statements need. Its one `sorry`, in place of the proof, is intentional. [`Solution.lean`](Comparator/Main/Solution.lean) proves the same statement from the library, with the help of [`SolutionBasic.lean`](Comparator/Main/SolutionBasic.lean). The program `lake comparator` checks that the two statements agree and that the proof uses only the standard axioms. Then it replays the proof in Lean's kernel and in two independent kernels, NanoDa and con-ron.

The workflows [Build and verify](https://github.com/scottnarmstrong/quantum-diffusion/actions/workflows/build.yml) and [Comparator](https://github.com/scottnarmstrong/quantum-diffusion/actions/workflows/comparator.yml) are set up to repeat these checks on GitHub.

**What no machine checks.** That the formal statements express the theorems of the paper is a matter of reading. AI agents who had not written the statements compared them with the paper, clause by clause. The Challenge file is made for readers who want to do this themselves.

## Building

Requirements: [elan](https://github.com/leanprover/elan). The file `lean-toolchain` selects the version of Lean, and Mathlib is pinned to an exact commit in `lakefile.lean`. The library is large, and the first build takes several hours on an ordinary computer.

```bash
git clone https://github.com/scottnarmstrong/quantum-diffusion && cd quantum-diffusion/lean
lake exe cache get                  # Mathlib, already compiled
lake build QD UnboundedSpectral Comparator
python3 scripts/check-sources.py
python3 scripts/check-axioms.py
scripts/verify-comparator.sh        # needs bubblewrap
```

## Organization

| | |
|---|---|
| [`QD/Defs`](QD/Defs) | definitions; those of the main theorems are in [`Model`](QD/Defs/Model) and [`Observables`](QD/Defs/Observables) |
| [`QD/Statements`](QD/Statements) | the statements of the theorems, propositions and lemmas, as definitions `X.Stmt : Prop` |
| [`QD/Proofs`](QD/Proofs) | their proofs, as theorems `X.proof`, with the statements which they use as hypotheses |
| [`QD/Lib`](QD/Lib) | tools which several proofs share |
| [`QD/Final`](QD/Final) | the proofs are put together |
| [`UnboundedSpectral`](UnboundedSpectral) | unbounded self-adjoint operators, their functional calculus and spectral measures; independent of the rest |
| [`Comparator`](Comparator) | the independent statement and its proof from the library |
| [`docs`](docs) | documentation |
| [`scripts`](scripts) | the checks |

**Names.** The statements are sorted by the sections of the paper. The names `M1` to `M17` are not the numbers of the sections:

| Section | Name | Section | Name | Section | Name |
|---|---|---|---|---|---|
| 5 Walks and the shifted resolvent | `M1` | 11 The continuation estimate | `M7a` | 17 The diffusion matrix | `M12` |
| 6 Stochastic calculus | `M2` | 12 Changes of data | `M7b` | 18 Rows for a vector | `M13` |
| 7 Fourth powers | `M3` | 13 The spectral count | `M8` | 19 Shells and retained mass | `M14` |
| 8 Orbital tests | `M4` | 14 The length induction | `M9` | 20 Increments and tails | `M15` |
| 9 Gaussian minors | `M5` | 15 Infinite-volume spectrum | `M10` | 21 Filters at two sites | `M17` |
| 10 Short lengths | `M6` | 16 Homogenization | `M11` | 22 Filtered local preparations | `M16` |

In the comments of the code, numbers such as Lemma 7.5, (7.20) or §7.5 are those of the paper.
