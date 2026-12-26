module

public import QD.Proofs.M8Distances.EStrict

/-!
# Lemma 13.8, the strict-bounds step split into blocks, distances and displacement errors (proof of Lemma 13.8)

`StrictRight` (the part-D hypothesis of `distances_of_C`) follows from three propositions, each in the setting and constant order of
`QD.M8Distances.Stmt` (`strictRight_of_parts`; constants: `C_dist`, `C_m`, `C` of `StrictDist`, `μ_max` the minimum, `μ₀max` the
minimum, `q*₀` and `M₀` the maxima):
* `StrictBlocks` (deterministic, every distance bound `K` and mesh exponent `C_m`): blocks of `G_{t⁺} - G₀` are `< ℓ_in^{-0.02}`
  (`block_right_lt`, jumps from `correction_jumps`, intervals from `CSample` at the horizon `c'`);
* `StrictDist` (deterministic): both distances at `t⁺` are `< K = C_dist μ₀ + Cℓ_in^{-0.014}` (`distOpp_interleave_le`,
  `distSame_interleave_le`, links from `correction_jumps`, `CSample`, `mesh_last_step`);
* `StrictDisp` (every `K`, outside an event of probability `≤ ε/5`, the damping event of (13.21)): while `h̃ ≤ 2h` the
  displacement errors at `t⁺` are `< 1/2` (Step 4 and the displacement jump at a correction).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal ComplexConjugate ComplexOrder

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- Strict block bounds at one side (input `H`) for every `j ≤ j_fin` and every upper solution. -/
def BlocksLt (S : Matrix Λ Λ ℝ) (E ℓ ℓin : ℝ) (G0 : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (t : ℝ) : Prop :=
  ∀ j, j ≤ M8.jFin ℓ ℓin → ∀ g : Λ → ℂ, IsUpperSolution H S t (M8.param E ℓ j) g →
    ∀ x y : Λ, matOpNorm (block (shiftedResolvent H S t (M8.param E ℓ j) g - G0 j) x y) < ℓin ^ (-0.02 : ℝ)

/-- Strict distance bounds at one side. -/
def DistLt (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (E ℓ ℓin K : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (t : ℝ) :
    Prop :=
  ∀ j, j ≤ M8.jFin ℓ ℓin → ∀ g : Λ → ℂ, IsUpperSolution H S t (M8.param E ℓ j) g →
    let z := M8.param E ℓ j
    let G := shiftedResolvent H S t z g
    distFromWalk S 𝒬 t z (conj z) (scStieltjes z) (scStieltjes (conj z)) g (fun x => conj (g x)) (twoRes G Gᴴ) <
      ENNReal.ofReal K ∧
    distSame (1 - t) z.im (twoRes G G) (walkKernel S t (scStieltjes z) (scStieltjes z)) < K

/-- Strict displacement bounds at one side (while `h̃ ≤ 2h`). -/
def DispLt (S : Matrix Λ Λ ℝ) (E ℓ ℓin : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (t : ℝ) : Prop :=
  ∀ j, j ≤ M8.jFin ℓ ℓin → ∀ g : Λ → ℂ, IsUpperSolution H S t (M8.param E ℓ j) g →
    let z := M8.param E ℓ j
    let G := shiftedResolvent H S t z g
    heightLength (1 - t) 0 ≤ 2 * heightLength (1 - t) z.im →
      ∀ i : Fin 3, displacementError (1 - t) z.im i (twoRes G Gᴴ)
        (walkKernel S t (scStieltjes z) (scStieltjes (conj z))) < 1 / 2

lemma sideGoodLt_of {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {E ℓ ℓin K : ℝ} {G0 : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {t : ℝ} (h1 : BlocksLt S E ℓ ℓin G0 H t) (h2 : DistLt S 𝒬 E ℓ ℓin K H t)
    (h3 : DispLt S E ℓ ℓin H t) : SideGoodLt S 𝒬 E ℓ ℓin K G0 H t := fun j hj g hg =>
  ⟨h1 j hj g hg, (h2 j hj g hg).1, (h2 j hj g hg).2, h3 j hj g hg⟩

/-- **Strict bounds, blocks.** -/
def StrictBlocks : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ Cpr : ℝ, 1 ≤ Cpr →
  ∀ c₁ C₁ : ℝ, 0 < c₁ → c₁ ≤ 1 / 2 → 3 ≤ C₁ →
  ∃ μmax : ℝ, 0 < μmax ∧ μmax ≤ 1 / 16 ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μmax →
  ∃ μ₀max : ℝ, 0 < μ₀max ∧ μ₀max < μ ∧ ∀ μ₀ : ℝ, 0 < μ₀ → μ₀ ≤ μ₀max →
  ∀ b₁ b₂ : ℝ, 2 ≤ b₁ → b₁ ≤ b₂ → ∀ Cvol : ℝ, 0 < Cvol →
  ∀ qpol : ℕ, 2 * (10 : ℝ) ^ (5 : ℕ) * Cvol ≤ qpol →
  ∃ qStar₀ : ℕ, ∀ qStar : ℕ, qStar₀ ≤ qStar → ∀ qin : ℕ, ∀ cbox : ℝ, 0 < cbox →
  ∀ Cgrid : ℝ, 0 < Cgrid →
  ∃ M₀ : ℝ, ∀ M : ℕ, M₀ ≤ M →
  ∀ Θ ℓ : ℝ, M8.IsSetup M b₁ b₂ cbox Θ ℓ → 1 ≤ M8.cellSide Θ →
  ∀ E : ℝ, E ∈ Set.Icc a b →
  ∀ Λ : Finset (Fin 3 → ℤ), [Nonempty Λ] → IsCubeOfSide Λ (M8.sideLength ℓ) →
  ∀ Λobs : Finset (Fin 3 → ℤ), Λobs ⊆ Λ → IsCubeOfSide Λobs (M8.nObs M Θ cbox) →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ Cgrid * M8.ellIn M Θ →
  M8.Orders M Θ ℓ (M8.ellIn M Θ) (M8.sideLength ℓ) Cvol qpol qStar qin →
    let S := walkMatrix c Λ
    let 𝒬 := cellAverage 𝒢
    let ℓin := M8.ellIn M Θ
    let s₀ := M8.startTime ℓin
    let sFin := M8.finTime ℓ
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ sF : ℝ≥0, (sF : ℝ) = sFin →
    ∀ F : Set Ω, MeasurableSet F → P F ≠ 0 →
    ∀ (ℱ' : Filtration ℝ≥0 mΩ) (What : LatticeDirection M → ℝ≥0 → Ω → ℝ)
      (Hdot : ℝ → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      M8.IsLawDrift P[|F] ℱ ℱ' S W What Hdot sF →
    ∀ (g₀ : Ω → ℕ → Λ → ℂ) (Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      (∀ s' : ℝ≥0, Measurable[ℱ' s'] (fun ω => Ytilde ω (s' : ℝ))) →
      (∀ ω, M8.IsCorrectionRule S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar c₁ C₁
        (fun s => hermitianBM S What s.toNNReal ω) (fun u => Hdot u ω) (Ytilde ω) (g₀ ω)) →
    let Hhat : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω s => hermitianBM S What s.toNNReal ω
    let RL : Ω → ℝ → Prop := fun ω t =>
      M8.IsReachedLeft S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar (Hhat ω) (Ytilde ω) (g₀ ω) t
    let RR : Ω → ℝ → Prop := fun ω t =>
      M8.IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar (Hhat ω) (Ytilde ω) (g₀ ω) t
    let G0 : Ω → ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω j =>
      shiftedResolvent (Hhat ω s₀) S s₀ (M8.param E ℓ j) (g₀ ω j)
    ∀ K : ℝ, ∀ Cm : ℕ, ∀ ω, Continuous (Hhat ω) →
      CSample S 𝒬 E ℓ ℓin K Cm (RL ω) (RR ω) (Hhat ω) (Ytilde ω) (G0 ω) →
      ∀ t, s₀ ≤ t → t ≤ sFin → RR ω t → EarlierGood S 𝒬 E ℓ ℓin K (RL ω) (RR ω) (Hhat ω) (Ytilde ω) (G0 ω) t →
        SideGood S 𝒬 E ℓ ℓin K (G0 ω) (M8.comparisonPathLeft ℓ ℓin (Hhat ω) (Ytilde ω) t) t →
        BlocksLt S E ℓ ℓin (G0 ω) (M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) t) t

/-- **Strict bounds, distances.** -/
def StrictDist : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ Cpr : ℝ, 1 ≤ Cpr →
  ∀ c₁ C₁ : ℝ, 0 < c₁ → c₁ ≤ 1 / 2 → 3 ≤ C₁ →
  ∃ Cdist : ℝ, 1 ≤ Cdist ∧
  ∃ μmax : ℝ, 0 < μmax ∧ μmax ≤ 1 / 16 ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μmax →
  ∃ μ₀max : ℝ, 0 < μ₀max ∧ μ₀max < μ ∧ ∀ μ₀ : ℝ, 0 < μ₀ → μ₀ ≤ μ₀max →
  ∀ b₁ b₂ : ℝ, 2 ≤ b₁ → b₁ ≤ b₂ → ∀ Cvol : ℝ, 0 < Cvol →
  ∀ qpol : ℕ, 2 * (10 : ℝ) ^ (5 : ℕ) * Cvol ≤ qpol →
  ∃ Cm : ℕ, ∃ qStar₀ : ℕ, ∀ qStar : ℕ, qStar₀ ≤ qStar → ∀ qin : ℕ, ∀ cbox : ℝ, 0 < cbox →
  ∀ Cgrid : ℝ, 0 < Cgrid →
  ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℝ, ∀ M : ℕ, M₀ ≤ M →
  ∀ Θ ℓ : ℝ, M8.IsSetup M b₁ b₂ cbox Θ ℓ → 1 ≤ M8.cellSide Θ →
  ∀ E : ℝ, E ∈ Set.Icc a b →
  ∀ Λ : Finset (Fin 3 → ℤ), [Nonempty Λ] → IsCubeOfSide Λ (M8.sideLength ℓ) →
  ∀ Λobs : Finset (Fin 3 → ℤ), Λobs ⊆ Λ → IsCubeOfSide Λobs (M8.nObs M Θ cbox) →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ Cgrid * M8.ellIn M Θ →
  M8.Orders M Θ ℓ (M8.ellIn M Θ) (M8.sideLength ℓ) Cvol qpol qStar qin →
    let S := walkMatrix c Λ
    let 𝒬 := cellAverage 𝒢
    let ℓin := M8.ellIn M Θ
    let s₀ := M8.startTime ℓin
    let sFin := M8.finTime ℓ
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ sF : ℝ≥0, (sF : ℝ) = sFin →
    ∀ F : Set Ω, MeasurableSet F → P F ≠ 0 →
    ∀ (ℱ' : Filtration ℝ≥0 mΩ) (What : LatticeDirection M → ℝ≥0 → Ω → ℝ)
      (Hdot : ℝ → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      M8.IsLawDrift P[|F] ℱ ℱ' S W What Hdot sF →
    ∀ (g₀ : Ω → ℕ → Λ → ℂ) (Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      (∀ s' : ℝ≥0, Measurable[ℱ' s'] (fun ω => Ytilde ω (s' : ℝ))) →
      (∀ ω, M8.IsCorrectionRule S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar c₁ C₁
        (fun s => hermitianBM S What s.toNNReal ω) (fun u => Hdot u ω) (Ytilde ω) (g₀ ω)) →
    let Hhat : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω s => hermitianBM S What s.toNNReal ω
    let RL : Ω → ℝ → Prop := fun ω t =>
      M8.IsReachedLeft S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar (Hhat ω) (Ytilde ω) (g₀ ω) t
    let RR : Ω → ℝ → Prop := fun ω t =>
      M8.IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar (Hhat ω) (Ytilde ω) (g₀ ω) t
    let G0 : Ω → ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω j =>
      shiftedResolvent (Hhat ω s₀) S s₀ (M8.param E ℓ j) (g₀ ω j)
    let K := Cdist * μ₀ + C * ℓin ^ (-0.014 : ℝ)
    ∀ ω, Continuous (Hhat ω) →
      CSample S 𝒬 E ℓ ℓin K Cm (RL ω) (RR ω) (Hhat ω) (Ytilde ω) (G0 ω) →
      ∀ t, s₀ ≤ t → t ≤ sFin → RR ω t → EarlierGood S 𝒬 E ℓ ℓin K (RL ω) (RR ω) (Hhat ω) (Ytilde ω) (G0 ω) t →
        SideGood S 𝒬 E ℓ ℓin K (G0 ω) (M8.comparisonPathLeft ℓ ℓin (Hhat ω) (Ytilde ω) t) t →
        DistLt S 𝒬 E ℓ ℓin K (M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) t) t

/-- **Strict bounds, displacement errors.** -/
def StrictDisp : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ Cpr : ℝ, 1 ≤ Cpr →
  ∀ c₁ C₁ : ℝ, 0 < c₁ → c₁ ≤ 1 / 2 → 3 ≤ C₁ →
  ∃ μmax : ℝ, 0 < μmax ∧ μmax ≤ 1 / 16 ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μmax →
  ∃ μ₀max : ℝ, 0 < μ₀max ∧ μ₀max < μ ∧ ∀ μ₀ : ℝ, 0 < μ₀ → μ₀ ≤ μ₀max →
  ∀ b₁ b₂ : ℝ, 2 ≤ b₁ → b₁ ≤ b₂ → ∀ Cvol : ℝ, 0 < Cvol →
  ∀ qpol : ℕ, 2 * (10 : ℝ) ^ (5 : ℕ) * Cvol ≤ qpol →
  ∃ qStar₀ : ℕ, ∀ qStar : ℕ, qStar₀ ≤ qStar → ∀ qin : ℕ, ∀ cbox : ℝ, 0 < cbox →
  ∀ Cgrid : ℝ, 0 < Cgrid →
  ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, ∀ M : ℕ, M₀ ≤ M →
  ∀ Θ ℓ : ℝ, M8.IsSetup M b₁ b₂ cbox Θ ℓ → 1 ≤ M8.cellSide Θ →
  ∀ E : ℝ, E ∈ Set.Icc a b →
  ∀ Λ : Finset (Fin 3 → ℤ), [Nonempty Λ] → IsCubeOfSide Λ (M8.sideLength ℓ) →
  ∀ Λobs : Finset (Fin 3 → ℤ), Λobs ⊆ Λ → IsCubeOfSide Λobs (M8.nObs M Θ cbox) →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ Cgrid * M8.ellIn M Θ →
  M8.Orders M Θ ℓ (M8.ellIn M Θ) (M8.sideLength ℓ) Cvol qpol qStar qin →
    let S := walkMatrix c Λ
    let 𝒬 := cellAverage 𝒢
    let ℓin := M8.ellIn M Θ
    let s₀ := M8.startTime ℓin
    let sFin := M8.finTime ℓ
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ sF : ℝ≥0, (sF : ℝ) = sFin →
    ∀ F : Set Ω, MeasurableSet F → P F ≠ 0 →
    ∀ (ℱ' : Filtration ℝ≥0 mΩ) (What : LatticeDirection M → ℝ≥0 → Ω → ℝ)
      (Hdot : ℝ → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      M8.IsLawDrift P[|F] ℱ ℱ' S W What Hdot sF →
    ∀ (g₀ : Ω → ℕ → Λ → ℂ) (Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      (∀ s' : ℝ≥0, Measurable[ℱ' s'] (fun ω => Ytilde ω (s' : ℝ))) →
      (∀ ω, M8.IsCorrectionRule S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar c₁ C₁
        (fun s => hermitianBM S What s.toNNReal ω) (fun u => Hdot u ω) (Ytilde ω) (g₀ ω)) →
    let P' := P[|F]
    let Hhat : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω s => hermitianBM S What s.toNNReal ω
    let RL : Ω → ℝ → Prop := fun ω t =>
      M8.IsReachedLeft S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar (Hhat ω) (Ytilde ω) (g₀ ω) t
    let RR : Ω → ℝ → Prop := fun ω t =>
      M8.IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar (Hhat ω) (Ytilde ω) (g₀ ω) t
    let G0 : Ω → ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω j =>
      shiftedResolvent (Hhat ω s₀) S s₀ (M8.param E ℓ j) (g₀ ω j)
    ∀ K : ℝ, ∃ B : Set Ω, P' B ≤ ENNReal.ofReal (ε / 5) ∧ ∀ ω, ω ∉ B → Continuous (Hhat ω) →
      ∀ t, s₀ ≤ t → t ≤ sFin → RR ω t → EarlierGood S 𝒬 E ℓ ℓin K (RL ω) (RR ω) (Hhat ω) (Ytilde ω) (G0 ω) t →
        SideGood S 𝒬 E ℓ ℓin K (G0 ω) (M8.comparisonPathLeft ℓ ℓin (Hhat ω) (Ytilde ω) t) t →
        DispLt S E ℓ ℓin (M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) t) t

/-- **Strict bounds from its three parts.** -/
theorem strictRight_of_parts (hB : StrictBlocks) (hDi : StrictDist) (hDp : StrictDisp) : StrictRight := by
  intro cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  obtain ⟨μ1, hμ1, hμ1', h1⟩ := hB cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  obtain ⟨Cdist, hCd, μ2, hμ2, -, h2⟩ := hDi cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  obtain ⟨μ3, hμ3, -, h3⟩ := hDp cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  refine ⟨Cdist, hCd, min μ1 (min μ2 μ3), lt_min hμ1 (lt_min hμ2 hμ3), (min_le_left _ _).trans hμ1',
    fun μ hμ hμle => ?_⟩
  obtain ⟨ν1, hν1, hν1', k1⟩ := h1 μ hμ (hμle.trans (min_le_left _ _))
  obtain ⟨ν2, hν2, -, k2⟩ := h2 μ hμ (hμle.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨ν3, hν3, -, k3⟩ := h3 μ hμ (hμle.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨min ν1 (min ν2 ν3), lt_min hν1 (lt_min hν2 hν3), (min_le_left _ _).trans_lt hν1',
    fun μ₀ hμ₀ hμ₀le b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol hqpol => ?_⟩
  obtain ⟨Q1, l1⟩ := k1 μ₀ hμ₀ (hμ₀le.trans (min_le_left _ _)) b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol hqpol
  obtain ⟨Cm, Q2, l2⟩ := k2 μ₀ hμ₀ (hμ₀le.trans ((min_le_right _ _).trans (min_le_left _ _))) b₁ b₂ hb₁ hb₁₂ Cvol
    hCvol qpol hqpol
  obtain ⟨Q3, l3⟩ := k3 μ₀ hμ₀ (hμ₀le.trans ((min_le_right _ _).trans (min_le_right _ _))) b₁ b₂ hb₁ hb₁₂ Cvol hCvol
    qpol hqpol
  refine ⟨Cm, max Q1 (max Q2 Q3), fun qStar hq qin cbox hcbox Cgrid hCgrid => ?_⟩
  obtain ⟨M1, m1⟩ := l1 qStar (le_of_max_le_left hq) qin cbox hcbox Cgrid hCgrid
  obtain ⟨C, hC, M2, m2⟩ := l2 qStar ((le_max_left _ _).trans ((le_max_right _ _).trans hq)) qin cbox hcbox Cgrid
    hCgrid
  refine ⟨C, hC, fun ε hε => ?_⟩
  obtain ⟨M3, m3⟩ := l3 qStar ((le_max_right _ _).trans ((le_max_right _ _).trans hq)) qin cbox hcbox Cgrid hCgrid ε hε
  refine ⟨max M1 (max M2 M3), fun M hM Θ ℓ hset hk E hE Λ _ hcube Λobs hobs hcobs c hc hdeg 𝒢 h𝒢 hord => ?_⟩
  have hM1 : M1 ≤ M := (le_max_left _ _).trans hM
  have hM2 : M2 ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have hM3 : M3 ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans hM)
  intro S 𝒬 ℓin s₀ sFin Ω mΩ P ℱ W hW sF hsF F hF hPF ℱ' What Hdot hlaw g₀ Ytilde hYm hrule P' Hhat RL RR G0 K
  obtain ⟨B, hBm, hBs⟩ := m3 M hM3 Θ ℓ hset hk E hE Λ hcube Λobs hobs hcobs c hc hdeg 𝒢 h𝒢 hord Ω mΩ P ℱ W hW sF hsF
    F hF hPF ℱ' What Hdot hlaw g₀ Ytilde hYm hrule K
  refine ⟨B, hBm, fun ω hωB hcont hCS t ht0 ht1 hRR hEG hSG =>
    sideGoodLt_of ?_ ?_ (hBs ω hωB hcont t ht0 ht1 hRR hEG hSG)⟩
  · exact m1 M hM1 Θ ℓ hset hk E hE Λ hcube Λobs hobs hcobs c hc hdeg 𝒢 h𝒢 hord Ω mΩ P ℱ W hW sF hsF F hF hPF ℱ'
      What Hdot hlaw g₀ Ytilde hYm hrule K Cm ω hcont hCS t ht0 ht1 hRR hEG hSG
  · exact m2 M hM2 Θ ℓ hset hk E hE Λ hcube Λobs hobs hcobs c hc hdeg 𝒢 h𝒢 hord Ω mΩ P ℱ W hW sF hsF F hF hPF ℱ'
      What Hdot hlaw g₀ Ytilde hYm hrule ω hcont hCS t ht0 ht1 hRR hEG hSG

end QD.M8Distances
