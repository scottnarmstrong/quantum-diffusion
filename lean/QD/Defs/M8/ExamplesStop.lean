module

public import QD.Defs.M8.Insertion
public import QD.Defs.M8.Stopping
public import QD.Defs.M8.Law

/-!
# Examples for the truncated correction, the stopping rule, the conditioned law and (13.26)

* The root part of a matrix at the site of the one-site cube is its block; enlarging a set by one layer within `Λ` contains it;
  embedding the compression to all of `Λ` gives the matrix back.
* The spectral truncation of `0`; the truncated correction of `Y' = 0` is `0`, and with no boxes it is `0`.
* An admissible choice of boxes on the one-site cube (one box `{0}`, corner `0`, `h̃ = 1`).
* (8.11) holds strictly and vacuously for `q_* = 0`; the strict orbital tests on the empty cube with no tested pairs.
* The left limit of the comparison path with no corrections is `Ĥ`.
* The energy of a zero drift is `0`; `b`, `q₁` of `G = 0` are `0`.

Weak examples: `QD.M8.StopClausesAt`, `QD.M8.UnstoppedLeft`, `QD.M8.UnstoppedRight`, `QD.M8.IsReachedLeft`,
`QD.M8.IsReachedRight`, `QD.M8.IsCorrectionRule`, `QD.M8.IsLawDrift`, `QD.M8.correctionsAfter`, `QD.M8.correctionsFrom`,
`QD.M8.prevCorrectionTime` have no example here (they need an upper solution at every `z_j`, a Brownian family, or the count of
the correction times); `QD.M8.boxWeight`, `QD.M8.truncatedBoxPart` are exhibited only through `QD.M8.truncatedCorrection`.
-/

@[expose] public section

open scoped Matrix

namespace QD.M8

/-- The one-site cube `{0}`. -/
abbrev PtS : Finset (Fin 3 → ℤ) := {0}

example (Y : Matrix (PtS × Fin 2) (PtS × Fin 2) ℂ) (x : PtS) :
    rootPart Y (.inl x) = siteProj 2 x * Y * siteProj 2 x := rfl

example (Λ : Finset (Fin 3 → ℤ)) (B : Finset (Fin 3 → ℤ)) (hB : B ⊆ Λ) : B ⊆ layerEnlarge Λ B := by
  intro x hx
  simp only [layerEnlarge, Finset.mem_filter]
  exact ⟨hB hx, x, hx, by simp [supDist]⟩

example (A : Matrix (PtS × Fin 2) (PtS × Fin 2) ℂ) : boxEmbed PtS (boxRestrict PtS A) = A := by
  funext p q
  simp [boxEmbed, boxRestrict]

example (θ : ℝ) : spectralTruncate θ (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  simp [spectralTruncate]

example (ℓin : ℝ) (qmax : ℕ) (γ : ℕ → ℝ) (Ψhat Y' : Matrix (PtS × Fin 2) (PtS × Fin 2) ℂ) (B : Fin 0 → Finset (Fin 3 → ℤ))
    (assign : Root PtS → Fin 0) (xQ : Fin 0 → Fin 3 → ℤ) : truncatedCorrection ℓin qmax γ Ψhat B assign xQ Y' = 0 := by
  simp [truncatedCorrection]

example (ℓin : ℝ) (qmax : ℕ) (γ : ℕ → ℝ) (Ψhat : Matrix (PtS × Fin 2) (PtS × Fin 2) ℂ) {N : ℕ}
    (B : Fin N → Finset (Fin 3 → ℤ)) (assign : Root PtS → Fin N) (xQ : Fin N → Fin 3 → ℤ) :
    truncatedCorrection ℓin qmax γ Ψhat B assign xQ 0 = 0 := by
  have h : ∀ r : Root PtS, rootPart (0 : Matrix (PtS × Fin 2) (PtS × Fin 2) ℂ) r = 0 := by
    intro r
    cases r <;> simp [rootPart]
  have h₀ : ∀ Q : Finset (Fin 3 → ℤ), boxEmbed (Λ := PtS) (M := 2) Q 0 = 0 := by
    intro Q
    funext p q
    unfold boxEmbed
    split_ifs <;> rfl
  simp [truncatedCorrection, h, h₀, boxRestrict, truncatedBoxPart, spectralTruncate]

example : IsInsertionBoxes PtS 1 1 1 (fun _ : Fin 1 => ({0} : Finset (Fin 3 → ℤ))) (fun _ => 0) (fun _ => 0) := by
  have hL : layerEnlarge PtS ({0} : Finset (Fin 3 → ℤ)) = box 0 0 := by
    ext x
    simp only [layerEnlarge, box, Finset.mem_filter, Finset.mem_Icc, PtS, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl, _⟩
      exact ⟨le_rfl, le_rfl⟩
    · rintro ⟨h₁, h₂⟩
      obtain rfl := le_antisymm h₁ h₂
      exact ⟨rfl, 0, rfl, by simp [supDist]⟩
  refine ⟨fun _ => le_rfl, fun x hx => ⟨0, hx, fun i _ => Subsingleton.elim i 0⟩, fun _ => ⟨0, 0, le_rfl, ?_, ?_⟩,
    fun r => Or.inl (Root.site r).2, fun _ => ⟨0, 0, hL, fun _ => Or.inl rfl⟩⟩
  · ext x
    simp [box, le_antisymm_iff]
  · intro k
    norm_num [boxSide]

example (S : Matrix PtS PtS ℝ) (L s η : ℝ) (g₀ : PtS → ℂ) (G : Matrix (PtS × Fin 2) (PtS × Fin 2) ℂ) :
    JumpWeightedStrict S L s η 0 g₀ G := by
  intro _ k h₁ h₂
  omega

example (S : Matrix (∅ : Finset (Fin 3 → ℤ)) (∅ : Finset (Fin 3 → ℤ)) ℝ) (g₀ : (∅ : Finset (Fin 3 → ℤ)) → ℂ)
    (G₀ G : Matrix ((∅ : Finset (Fin 3 → ℤ)) × Fin 2) ((∅ : Finset (Fin 3 → ℤ)) × Fin 2) ℂ) (h b f : ℝ) (w : ℝ → ℝ) :
    OrbitalTestsStrictAt S g₀ G₀ G h b f w 1 ∅ ∅ := by
  intro G' _
  exact ⟨fun x₀ => (Finset.notMem_empty x₀.1 x₀.2).elim, fun p hp => hp.elim⟩

example (ℓ ℓin : ℝ) (Hhat : ℝ → Matrix (PtS × Fin 2) (PtS × Fin 2) ℂ) (s : ℝ) :
    comparisonPathLeft ℓ ℓin Hhat (fun _ => 0) s = Hhat s := by
  simp [comparisonPathLeft]

example {Ω : Type*} {mΩ : MeasurableSpace Ω} (P' : MeasureTheory.Measure Ω) (sF : NNReal) :
    lawEnergy (M := 2) P' (fun _ _ => (0 : Matrix (PtS × Fin 2) (PtS × Fin 2) ℂ)) sF = 0 := by
  simp [lawEnergy, hsNorm]

example : boxdataMass (M := 2) PtS (0 : Matrix (PtS × Fin 2) (PtS × Fin 2) ℂ) = 0 := by
  have h : twoRes (0 : Matrix (PtS × Fin 2) (PtS × Fin 2) ℂ) 0 = 0 := by
    funext x y
    simp [twoRes]
  simp [boxdataMass, QD.M3.boxMass, h]

example : boxdataQ₁ (M := 2) PtS (0 : Matrix (PtS × Fin 2) (PtS × Fin 2) ℂ) = 0 := by
  funext x
  simp [boxdataQ₁, twoRes, Matrix.mulVec, dotProduct]

end QD.M8
