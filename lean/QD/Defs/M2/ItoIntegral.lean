module

public import Mathlib.Probability.Process.LocalProperty
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# The Itô integral against a finite family of real Brownian motions, characterized (§§6–7)

Mathlib has no stochastic integral, and `QD/Defs` imports only Mathlib, so the integral is **characterized, not
constructed**: `QD.IsItoIntegral P ℱ W B I` says that `I` is (a version of) `∑ᵢ ∫₀ᵗ Bᵢ dWᵢ`. Its existence, uniqueness up to
indistinguishability, linearity and behaviour under stopping are `QD.Background.ItoIntegralExists.Stmt`; its moments are
`QD.Background.ItoIsometry.Stmt`; Itô's formula is `QD.Background.ItoFormula.Stmt`.

Paper: the stochastic integrals `∫ ∑_ι B_ι dW_ι` of Lemma 6.6 ("`B_ι` predictable `n₁ × n₂` matrices"),
the martingale parts `-∑_ι G V'_ι G dW_ι`, `∑_ι N_ι dW_ι` of (6.5), (6.8) (Lemma 6.1, proof of Lemma 6.2), the increment of a
group of roots (§7.1) and `Δᵢ` (§7.6).

**The characterization (real case).** Let `W = (Wᵢ)_{i ∈ κ}` (`κ` finite) be a Brownian family for `ℱ` (`QD.IsBrownianFamily`)
and `bᵢ` progressive with `∫₀ᵗ bᵢ² ds < ∞` for all `t`, almost surely. The Itô integral `I = ∑ᵢ ∫ bᵢ dWᵢ` is the unique (up to
indistinguishability) adapted process with almost surely continuous paths and `I₀ = 0` such that
`I`, `I² - ∫₀ᵗ ∑ᵢ bᵢ² ds` and `I Wᵢ - ∫₀ᵗ bᵢ ds` (each `i`) are continuous local martingales.
Source: Revuz–Yor, *Continuous martingales and Brownian motion*, Ch. IV, Thm. (2.2): `H·M` is the unique continuous local
martingale vanishing at `0` with `⟨H·M, N⟩ = H·⟨M, N⟩` for every continuous local martingale `N`. Here the brackets are prescribed
only against `I` itself and the `Wᵢ`, which suffices: if `I'` also qualifies, then `⟨I'⟩ = ∫ ∑ bᵢ²` and `⟨I', Wᵢ⟩ = ∫ bᵢ`, so by
Kunita–Watanabe `⟨I', I⟩ = ∑ᵢ ∫ bᵢ d⟨I', Wᵢ⟩ = ∫ ∑ bᵢ²` and `⟨I' - I⟩ = 0`. Existence: Itô's product rule for the constructed
integral (`⟨I⟩ = ∫ ∑ bᵢ²`, `⟨I, Wᵢ⟩ = ∫ bᵢ`). "Continuous local martingale" (`QD.IsContLocalMartingale`) means almost surely
continuous paths and a process `Y` indistinguishable from `X` that satisfies Mathlib's `ProbabilityTheory.Locally` of `Martingale`.
The version is needed because the filtration is not assumed complete or right-continuous and `QD.IsBrownianFamily` gives `W` only
adapted with almost surely continuous paths: Mathlib's `Martingale` asks every stopped process to be exactly adapted, which can fail
for `I Wᵢ` stopped at a continuous-valued stopping time. With versions, existence
uses the progressive version `W̃_t = limsup_k W_{⌊2ᵏt⌋/2ᵏ}` (indistinguishable from `W`) and the localizing times
`ρₙ = inf {t : ∫₀ᵗ ∑ bᵢ² ≥ n}` (decided at rational times, so `ℱ`-stopping times); uniqueness is unchanged. Progressive (not predictable) integrands: the paper's predictable `B_ι` are
progressive, and progressive is the natural class for integrals against Brownian motion (Karatzas–Shreve 3.2.D).

**Vector-valued case.** For a finite-dimensional real vector space `E` (complex matrices, as a real vector space, included), `I` is
the Itô integral of `B` when `ℓ ∘ I` is the real Itô integral of `ℓ ∘ B` for every real linear functional `ℓ`.

**Relation to DOV** (`KPZ-directed-landscape/contrib/DirectedLandscapeDOV`, contributed by Chris Janjigian, with work adapted from
Yuchen Liao). DOV constructs the integral (`PathLaws.brownianIntegralL2`, the `L²` isometric extension from elementary integrands,
`P12L2Integral`), with a continuous version `PathLaws.IsContinuousBrownianIntegral` and a localized version
`PathLaws.IsLocalBrownianIntegral` , on a horizon `[0, T]` for a vector `IsBrownianVectorOn ℱ a T B P`. That
construction cannot be imported by `QD/Defs` (Mathlib only) and is a few thousand lines, so it is not copied here; DOV's objects
satisfy this characterization (by its martingale, stopped-isometry and quadratic-sum theorems), which is how `ItoIntegralExists` is proved.

**Use with the lattice family.** `QD.IsBrownianFamily` is indexed by the infinite `QD.LatticeDirection M`; on a cube pass the
finite family `fun ι : CubeDirection Λ M => W ι.toLattice` as `W` here (a subfamily of a Brownian family is one).

Time is `ℝ≥0` (Mathlib's Brownian motion); time integrals are interval integrals on `ℝ` (`QD.timeIntegral`), since `ℝ≥0` carries
no Lebesgue measure in Mathlib.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace QD

/-- `∫ₐᵇ f(s) ds` for a function of the time `s ∈ ℝ≥0`: the interval integral on `ℝ` of `s ↦ f (max s 0)` (Lebesgue measure,
oriented; `0` if not integrable, so statements assert integrability where they read it). -/
noncomputable def timeIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ≥0 → E) (a b : ℝ≥0) : E :=
  ∫ s in (a : ℝ)..(b : ℝ), f s.toNNReal

variable {Ω κ E : Type*} {mΩ : MeasurableSpace Ω}

/-- `X` is a continuous local martingale for `ℱ` under `P`, up to indistinguishability: almost surely continuous paths, and a
process `Y` indistinguishable from `X` (`∀ᵐ ω, ∀ t, X t ω = Y t ω`) with Mathlib's local martingale property (a localizing
sequence of stopping times `τₙ` with every stopped process a martingale). -/
def IsContLocalMartingale (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ᵐ ω ∂P, Continuous fun t => X t ω) ∧
    ∃ Y : ℝ≥0 → Ω → ℝ, (∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω) ∧ Locally (fun Y => Martingale Y ℱ P) ℱ Y P

/-- `I = ∑ᵢ ∫₀^· bᵢ dWᵢ` (real case): each `bᵢ` is progressive with `∫₀ᵗ bᵢ² ds < ∞` for all `t` almost surely, `I` is adapted with
`I₀ = 0` almost surely, and `I`, `I² - ∫₀ᵗ ∑ᵢ bᵢ² ds`, `I Wᵢ - ∫₀ᵗ bᵢ ds` are continuous local martingales. Meaningful when `W` is a
Brownian family for `ℱ` (`QD.IsBrownianFamily P ℱ W`), which statements assert. -/
def IsItoIntegralReal [Fintype κ] (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (W : κ → ℝ≥0 → Ω → ℝ)
    (b : κ → ℝ≥0 → Ω → ℝ) (I : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ i, IsStronglyProgressive ℱ (b i)) ∧
    (∀ᵐ ω ∂P, ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ => b i s.toNNReal ω ^ 2) volume 0 t) ∧
    StronglyAdapted ℱ I ∧ (∀ᵐ ω ∂P, I 0 ω = 0) ∧ IsContLocalMartingale P ℱ I ∧
    IsContLocalMartingale P ℱ (fun t ω => I t ω ^ 2 - timeIntegral (fun s => ∑ i, b i s ω ^ 2) 0 t) ∧
    ∀ i, IsContLocalMartingale P ℱ (fun t ω => I t ω * W i t ω - timeIntegral (fun s => b i s ω) 0 t)

/-- `I = ∑ᵢ ∫₀^· Bᵢ dWᵢ` for processes in a real vector space `E` (meaningful for finite-dimensional `E`, e.g. complex matrices
as a real vector space): for every real linear functional `ℓ`, `ℓ ∘ I` is the real Itô integral of `ℓ ∘ B`. -/
def IsItoIntegral [Fintype κ] [AddCommGroup E] [Module ℝ E] (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : κ → ℝ≥0 → Ω → ℝ) (B : κ → ℝ≥0 → Ω → E) (I : ℝ≥0 → Ω → E) : Prop :=
  ∀ ℓ : Module.Dual ℝ E, IsItoIntegralReal P ℱ W (fun i t ω => ℓ (B i t ω)) (fun t ω => ℓ (I t ω))

/-! ### Examples

The zero process is the Itô integral of the zero integrand, for any family `W`, filtration and measure. Nondegenerate examples need
a Brownian motion, whose existence is the background statement `QD.Background.BrownianFamilyExists.Stmt`. -/

/-- The zero process is a continuous local martingale. -/
example (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) : IsContLocalMartingale P ℱ (fun _ _ => (0 : ℝ)) :=
  ⟨ae_of_all _ fun _ => continuous_const, _, ae_of_all _ fun _ _ => rfl, Locally.of_prop (martingale_zero ℝ ℱ P)⟩

/-- The zero process is the real Itô integral of the zero integrand. -/
example [Fintype κ] (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (W : κ → ℝ≥0 → Ω → ℝ) :
    IsItoIntegralReal P ℱ W (fun _ _ _ => 0) (fun _ _ => 0) := by
  have h0 : IsContLocalMartingale P ℱ (fun _ _ => (0 : ℝ)) :=
    ⟨ae_of_all _ fun _ => continuous_const, _, ae_of_all _ fun _ _ => rfl, Locally.of_prop (martingale_zero ℝ ℱ P)⟩
  refine ⟨fun _ => isStronglyProgressive_const ℱ 0, ae_of_all _ fun _ _ _ => by simp, stronglyAdapted_const ℱ 0,
    ae_of_all _ fun _ => rfl, h0, ?_, fun _ => ?_⟩ <;> simpa [timeIntegral] using h0

/-- The zero process is the Itô integral of the zero integrand, with values in complex matrices. -/
example [Fintype κ] (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (W : κ → ℝ≥0 → Ω → ℝ) :
    IsItoIntegral P ℱ W (fun _ _ _ => (0 : Matrix (Fin 2) (Fin 2) ℂ)) (fun _ _ => 0) := by
  intro ℓ
  have h0 : IsContLocalMartingale P ℱ (fun _ _ => (0 : ℝ)) :=
    ⟨ae_of_all _ fun _ => continuous_const, _, ae_of_all _ fun _ _ => rfl, Locally.of_prop (martingale_zero ℝ ℱ P)⟩
  refine ⟨fun _ => by simpa using isStronglyProgressive_const ℱ (0 : ℝ), ae_of_all _ fun _ _ _ => by simp,
    by simpa using stronglyAdapted_const ℱ (0 : ℝ), ae_of_all _ fun _ => by simp, by simpa using h0, ?_, fun _ => ?_⟩ <;>
    simpa [timeIntegral] using h0

end QD
