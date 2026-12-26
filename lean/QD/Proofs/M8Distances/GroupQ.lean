module

public import QD.Proofs.M8Distances.SegCirc

/-!
# Lemma 13.8: the clauses of (13.17) and (13.18) for the group derivatives (proof of Lemma 13.8)

"By (13.17) and (13.18) each such derivative has norm at most `ℓ_in^{-800}`."

The derivative clauses of `QD.M8Jump.Stmt` give, along upper solutions `gc ε` of `A + u₀Y + ε Y_{T'}`, a derivative `dG` of the
resolvents with a property `PJ T' dG` (the block and weighted bounds); those of `QD.M8XjumpClaim.Stmt` give a derivative `dX` of
`𝒳(G_ε, G_ε^*)` with a property `PX T' dX` (`‖dX‖ ≤ ℓ_in^{-900}h²`). At `ε = 0` the solution is the one at `u₀` (uniqueness,
`StableAt`), so `dX = 𝒳(dG, G^*) + 𝒳(G, dG^*)` (`hasMDeriv_twoRes`, uniqueness of derivatives). `hder_pair` combines the two
into one derivative clause with `Q T' dG = PJ T' dG ∧ PX T' (𝒳(dG, G^*) + 𝒳(G, dG^*))`, the shape of `hasMDeriv_segment_circ`.
`segment_circ_groups` is the resulting statement for the group derivatives of `C°`: each has zero sums and satisfies both
properties, which feed `norm_circDeriv_le` (`CircBound.lean`).
-/

@[expose] public section

open scoped Matrix

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The two derivative clauses as one** (with the derivative of `𝒳(G, G^*)` identified). -/
theorem hder_pair {S : Matrix Λ Λ ℝ} {s : ℝ} {z : ℂ} (hst : StableAt (M := M) S s z)
    {A Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {u₀ : ℝ} (hA' : (A + (u₀ : ℂ) • Y).IsHermitian) {ι : Type*} (T : Finset ι)
    (part : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {g₀ : Λ → ℂ} (hg₀ : IsUpperSolution (A + (u₀ : ℂ) • Y) S s z g₀)
    (PJ : Finset ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop) (PX : Finset ι → Matrix Λ Λ ℂ → Prop)
    (hJ : ∀ T' ⊆ T, ∀ gc : ℝ → Λ → ℂ,
      (∀ ε : ℝ, IsUpperSolution (A + (u₀ : ℂ) • Y + (ε : ℂ) • ∑ i ∈ T', part i) S s z (gc ε)) →
      ∃ dG : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
        HasDerivAt (fun ε : ℝ => Matrix.of.symm
          (shiftedResolvent (A + (u₀ : ℂ) • Y + (ε : ℂ) • ∑ i ∈ T', part i) S s z (gc ε))) (Matrix.of.symm dG) 0 ∧
        PJ T' dG)
    (hX : ∀ T' ⊆ T, ∀ gc : ℝ → Λ → ℂ,
      (∀ ε : ℝ, IsUpperSolution (A + (u₀ : ℂ) • Y + (ε : ℂ) • ∑ i ∈ T', part i) S s z (gc ε)) →
      ∃ dX : Matrix Λ Λ ℂ,
        HasDerivAt (fun ε : ℝ => Matrix.of.symm
          (twoRes (shiftedResolvent (A + (u₀ : ℂ) • Y + (ε : ℂ) • ∑ i ∈ T', part i) S s z (gc ε))
            (shiftedResolvent (A + (u₀ : ℂ) • Y + (ε : ℂ) • ∑ i ∈ T', part i) S s z (gc ε))ᴴ)) (Matrix.of.symm dX) 0 ∧
        PX T' dX) :
    let G₀ := shiftedResolvent (A + (u₀ : ℂ) • Y) S s z g₀
    ∀ T' ⊆ T, ∀ gc : ℝ → Λ → ℂ,
      (∀ ε : ℝ, IsUpperSolution (A + (u₀ : ℂ) • Y + (ε : ℂ) • ∑ i ∈ T', part i) S s z (gc ε)) →
      ∃ dG : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
        HasDerivAt (fun ε : ℝ => Matrix.of.symm
          (shiftedResolvent (A + (u₀ : ℂ) • Y + (ε : ℂ) • ∑ i ∈ T', part i) S s z (gc ε))) (Matrix.of.symm dG) 0 ∧
        (PJ T' dG ∧ PX T' (twoRes dG G₀ᴴ + twoRes G₀ dGᴴ)) := by
  intro G₀ T' hT' gc hgc
  obtain ⟨dG, hdG, hPJ⟩ := hJ T' hT' gc hgc
  obtain ⟨dX, hdX, hPX⟩ := hX T' hT' gc hgc
  have h0 : IsUpperSolution (A + (u₀ : ℂ) • Y) S s z (gc 0) := by
    simpa only [Complex.ofReal_zero, zero_smul, add_zero] using hgc 0
  have e0 : shiftedResolvent (A + (u₀ : ℂ) • Y + ((0 : ℝ) : ℂ) • ∑ i ∈ T', part i) S s z (gc 0) = G₀ := by
    rw [Complex.ofReal_zero, zero_smul, add_zero, (hst _ hA').1.unique h0 hg₀]
  have hm : HasMDeriv (fun ε : ℝ => shiftedResolvent (A + (u₀ : ℂ) • Y + (ε : ℂ) • ∑ i ∈ T', part i) S s z (gc ε)) dG 0 :=
    hdG
  have htw := hasMDeriv_twoRes hm hm.conjTranspose
  beta_reduce at htw
  rw [e0] at htw
  have e : dX = twoRes dG G₀ᴴ + twoRes G₀ dGᴴ := Matrix.of.symm.injective (hdX.unique htw)
  exact ⟨dG, hdG, hPJ, e ▸ hPX⟩

/-- **The group derivatives of `C°` along the segment, with the clauses of (13.17) and (13.18).** -/
theorem segment_circ_groups {S : Matrix Λ Λ ℝ} {s : ℝ} {z : ℂ} (hst : StableAt (M := M) S s z)
    {A Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hA : A.IsHermitian) {ι : Type*} (T : Finset ι)
    {part : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hpart : ∀ i, (part i).IsHermitian) (hY : Y = ∑ i ∈ T, part i)
    {g : ℝ → Λ → ℂ} (hg : ∀ u : ℝ, IsUpperSolution (A + (u : ℂ) • Y) S s z (g u)) (u₀ : ℝ)
    (PJ : Finset ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop) (PX : Finset ι → Matrix Λ Λ ℂ → Prop)
    (hJ : ∀ T' ⊆ T, ∀ gc : ℝ → Λ → ℂ,
      (∀ ε : ℝ, IsUpperSolution (A + (u₀ : ℂ) • Y + (ε : ℂ) • ∑ i ∈ T', part i) S s z (gc ε)) →
      ∃ dG : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
        HasDerivAt (fun ε : ℝ => Matrix.of.symm
          (shiftedResolvent (A + (u₀ : ℂ) • Y + (ε : ℂ) • ∑ i ∈ T', part i) S s z (gc ε))) (Matrix.of.symm dG) 0 ∧
        PJ T' dG)
    (hX : ∀ T' ⊆ T, ∀ gc : ℝ → Λ → ℂ,
      (∀ ε : ℝ, IsUpperSolution (A + (u₀ : ℂ) • Y + (ε : ℂ) • ∑ i ∈ T', part i) S s z (gc ε)) →
      ∃ dX : Matrix Λ Λ ℂ,
        HasDerivAt (fun ε : ℝ => Matrix.of.symm
          (twoRes (shiftedResolvent (A + (u₀ : ℂ) • Y + (ε : ℂ) • ∑ i ∈ T', part i) S s z (gc ε))
            (shiftedResolvent (A + (u₀ : ℂ) • Y + (ε : ℂ) • ∑ i ∈ T', part i) S s z (gc ε))ᴴ)) (Matrix.of.symm dX) 0 ∧
        PX T' dX)
    (𝒬 : Matrix Λ Λ ℂ) (τ : ℝ) (Δ vs : ℂ)
    (hZ : ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H'.IsHermitian → ∀ g' : Λ → ℂ, IsUpperSolution H' S s z g' →
      HasZeroSums (circOf S 𝒬 τ Δ vs (shiftedResolvent H' S s z g'))) :
    let G₀ := shiftedResolvent (A + (u₀ : ℂ) • Y) S s z (g u₀)
    let D : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun i => inputDrift S s G₀ (part i)
    HasMDeriv (fun u : ℝ => circOf S 𝒬 τ Δ vs (shiftedResolvent (A + (u : ℂ) • Y) S s z (g u)))
        (∑ i ∈ T, circDeriv S 𝒬 τ Δ vs G₀ (D i)) u₀ ∧
      ∀ i ∈ T, (PJ {i} (D i) ∧ PX {i} (twoRes (D i) G₀ᴴ + twoRes G₀ (D i)ᴴ)) ∧
        HasZeroSums (circDeriv S 𝒬 τ Δ vs G₀ (D i)) := by
  intro G₀ D
  have hA' : (A + (u₀ : ℂ) • Y).IsHermitian := hA.add (isHermitian_real_smul (hY ▸ isHermitian_sum T hpart) u₀)
  obtain ⟨h1, -, h3⟩ := hasMDeriv_segment_circ hst hA T hpart hY hg u₀
    (fun T' dG => PJ T' dG ∧ PX T' (twoRes dG G₀ᴴ + twoRes G₀ dGᴴ))
    (hder_pair hst hA' T part (hg u₀) PJ PX hJ hX) 𝒬 τ Δ vs hZ
  exact ⟨h1, h3⟩

end QD.M8Distances
