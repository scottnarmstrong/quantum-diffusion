module

public import QD.Proofs.Rowslattice.CubeInputs

/-!
# Proposition 18.2, piece (a): the observation at one mesh datum from the events of the inputs

proof of Proposition 18.2. `meshOk_of_inputs` is `meshOk_of_sample` with its hypotheses in the shapes the inputs give
them at one sample (field fixed, cube path `Hs`, `H₁ = Hs 1`, the lattice matrix `h`):
* `hlead`: the conclusion of Lemma 18.7 at the entry, parameters `z₁, z₂`, signs and test `f`;
* `hIa, hIb, hIE`: the first clause of Lemma 18.3 at `s_b` (parameters `z₁, z₂`) and at `s = 1` (parameter
  `E + ir⁻²` of the entry `(E, r⁻², [E + ir⁻²])`);
* `hcutv`: the vector clause of Proposition 15.1 on the cube, with the bounds `β` at `E + ir⁻²` and `K` at `z₁, z₂` (`hβ`,
  `hK₁`, `hK₂`);
* `hBd`: `BoundaryOk` (the measurable form of (15.2)), with `x, y ∈ S`, `r⁻² ≤ η₀`;
* `hBxx, hByy`: boundary blocks at `E` with the lag bounds `c ≤ Im B ≤ c'`;
* `hA₁, hA₂`: the adjoint identities of the lattice resolvents.
The coefficient is `κ = Ψ_f(x/r)` at the signed parameters (`0` for equal signs).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder NNReal

namespace QD.Rowslattice

variable {M : ℕ} {Λ : Finset Site}

/-- **The observation at one mesh datum from the events of the inputs.** -/
lemma meshOk_of_inputs {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : UnboundedSpectral.IsBorelCalculus (hamOp h).closure Φ)
    {Hs1 Hsb GE : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH1 : Hs1.IsHermitian) {S : Matrix Λ Λ ℝ} {sb : ℝ≥0}
    {z₁ z₂ : ℂ} {η : ℝ} (hz₁ : z₁.im = η) (hz₂ : z₂.im = η) (hη : 0 < η) (hη1 : η ≤ 1) (up₁ up₂ : Bool)
    (gb g1 : ℂ → Λ → ℂ) (gE : Λ → ℂ) (D : Matrix (Fin 3) (Fin 3) ℝ) {r : ℝ} {x y : Site} (hx : x ∈ Λ) (hy : y ∈ Λ)
    (f : R3 → ℝ) {F : ℝ} (hfF : ∀ w, ‖(((sampleScaled r f w : ℝ)) : ℂ)‖ ≤ F) (hF : 0 ≤ F) {W : Finset Site}
    (hW : ∀ w ∉ W, (((sampleScaled r f w : ℝ)) : ℂ) = 0)
    {E η₀ J ε₀ e β δ K c c' Cc cc bn R a b : ℝ} {n : ℕ} {Sb : Finset Site}
    (hJ : 0 < J) (hε₀ : 0 ≤ ε₀) (hc' : 0 ≤ c') (hr : 0 < r) (hK0 : 0 ≤ K)
    (hlead : ∀ ψ₂ ψ₁ : Λ × Fin M → ℂ, (∀ a : Λ × Fin M, a.1 ≠ ⟨x, hx⟩ → ψ₂ a = 0) →
      (∀ a : Λ × Fin M, a.1 ≠ ⟨y, hy⟩ → ψ₁ a = 0) → rowForm J GE ψ₁ = 1 → rowForm J GE ψ₂ = 1 →
      let G1₁ := M13.signedRes up₁ (shiftedResolvent Hs1 S ((1 : ℝ≥0) : ℝ) z₁ (g1 z₁))
      let G1₂ := M13.signedRes up₂ (shiftedResolvent Hs1 S ((1 : ℝ≥0) : ℝ) z₂ (g1 z₂))
      let fr : Λ → ℂ := fun w => ((sampleScaled r f w.1 : ℝ) : ℂ)
      let lhs : ℂ := ((r ^ 2)⁻¹ : ℂ) * M13.rowPair (rowVector G1₂ G1₁ ψ₂ ψ₁) fr
      (up₁ ≠ up₂ →
        ‖lhs - (star ψ₂ ⬝ᵥ (((2 * Complex.I)⁻¹ • difOf up₁ up₂ (shiftedResolvent Hsb S sb z₁ (gb z₁))
            (shiftedResolvent Hsb S sb z₂ (gb z₂))) *ᵥ ψ₁)) *
            rowSolutionPair D r (M13.signedParam up₁ z₁) (M13.signedParam up₂ z₂) f (r⁻¹ • Site.toE x)‖ ≤ ε₀) ∧
      (up₁ = up₂ → ‖lhs‖ ≤ ε₀))
    (hIa : ∀ u v : Λ, matOpNorm (block (shiftedResolvent Hsb S sb z₁ (gb z₁) - GE) u v) ≤ e)
    (hIb : ∀ u v : Λ, matOpNorm (block (shiftedResolvent Hsb S sb z₂ (gb z₂) - GE) u v) ≤ e)
    (hIE : ∀ u v : Λ, matOpNorm (block (shiftedResolvent Hs1 S ((1 : ℝ≥0) : ℝ)
      ((E : ℂ) + (((r ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I) gE - GE) u v) ≤ e)
    (hcutv : ∀ (E η R : ℝ), 0 < η → η ≤ 1 → 0 ≤ R →
      ∀ ψ : Hil M, (∀ p : Site × Fin M, ψ p ≠ 0 → p.1 ∈ Λ ∧ ∀ y : Site, y ∉ Λ → R ≤ (supDist p.1 y : ℝ)) →
        ‖Φ (fun s => ((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹) ψ -
            extendCubeVec ((Hs1 - ((E : ℂ) + (η : ℂ) * Complex.I) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹ *ᵥ
              restrictToCube Λ ψ)‖ ≤ Cc * (n : ℝ) ^ 4 * bn * η ^ (-2 : ℤ) * Real.exp (-(cc * R * η / bn)) * ‖ψ‖ ∧
        ‖ContinuousLinearMap.adjoint (Φ (fun s => ((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹)) ψ -
            extendCubeVec (((Hs1 - ((E : ℂ) + (η : ℂ) * Complex.I) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹)ᴴ *ᵥ
              restrictToCube Λ ψ)‖ ≤ Cc * (n : ℝ) ^ 4 * bn * η ^ (-2 : ℤ) * Real.exp (-(cc * R * η / bn)) * ‖ψ‖)
    (hR : 0 ≤ R) (hxR : ∀ w : Site, w ∉ Λ → R ≤ (supDist x w : ℝ)) (hyR : ∀ w : Site, w ∉ Λ → R ≤ (supDist y w : ℝ))
    (hr1 : (r ^ 2)⁻¹ ≤ 1) (hβ0 : 0 ≤ β)
    (hβ : Cc * (n : ℝ) ^ 4 * bn * ((r ^ 2)⁻¹) ^ (-2 : ℤ) * Real.exp (-(cc * R * (r ^ 2)⁻¹ / bn)) ≤ β)
    (hK : Cc * (n : ℝ) ^ 4 * bn * η ^ (-2 : ℤ) * Real.exp (-(cc * R * η / bn)) ≤ K)
    (hab : a ≤ b) (hη₀ : 0 < η₀) (hBd : BoundaryOk a b η₀ δ Sb h) (hxS : x ∈ Sb) (hyS : y ∈ Sb)
    (hE : E ∈ Set.Icc a b) (hrη₀ : (r ^ 2)⁻¹ ≤ η₀)
    {Bxx Byy : Matrix (Fin M) (Fin M) ℂ} (hBxx : IsBoundaryBlock Φ E x x Bxx) (hByy : IsBoundaryBlock Φ E y y Byy)
    (hlx : (matImPart Bxx - ((c : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef ∧
      (((c' : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - matImPart Bxx).PosSemidef)
    (hly : (matImPart Byy - ((c : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef ∧
      (((c' : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - matImPart Byy).PosSemidef)
    (hec : e + β + 2 * δ ≤ c)
    (hA₁ : ContinuousLinearMap.adjoint (Φ fun s => ((s : ℂ) - z₁)⁻¹) = Φ fun s => ((s : ℂ) - conj z₁)⁻¹)
    (hA₂ : ContinuousLinearMap.adjoint (Φ fun s => ((s : ℂ) - z₂)⁻¹) = Φ fun s => ((s : ℂ) - conj z₂)⁻¹) :
    let κ := rowSolutionPair D r (M13.signedParam up₁ z₁) (M13.signedParam up₂ z₂) f (r⁻¹ • Site.toE x)
    MeshOk ((r ^ 2)⁻¹) η₀
      (ε₀ * ((c' + (e + β + 2 * δ)) + J ^ (-(1 / 10 ^ 10 : ℝ))) + |(r ^ 2)⁻¹| * (F * K * (η⁻¹ + η⁻¹ + K)) +
        ‖κ‖ * (2 * e + β + δ))
      ⟨M13.signedParam up₂ z₂, M13.signedParam up₁ z₁, E, W, fun w => (((sampleScaled r f w : ℝ)) : ℂ), x, y, κ⟩ h := by
  intro κ
  have hzpos₁ : 0 < z₁.im := hz₁ ▸ hη
  have hzpos₂ : 0 < z₂.im := hz₂ ▸ hη
  set zE : ℂ := (E : ℂ) + (((r ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I with hzE
  have hzEim : zE.im = (r ^ 2)⁻¹ := by
    simp only [hzE, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im]
    ring
  have hr2 : 0 < (r ^ 2)⁻¹ := by positivity
  -- (15.1) at `E + ir⁻²` for the columns `x, y`, then the blocks
  have hcE : ∀ u ∈ ({x, y} : Set Site), ∀ ψ : Hil M, (∀ p : Site × Fin M, ψ p ≠ 0 → p.1 = u) →
      ‖(Φ fun s => ((s : ℂ) - zE)⁻¹) ψ -
        extendCubeVec ((Hs1 - zE • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹ *ᵥ restrictToCube Λ ψ)‖ ≤ β * ‖ψ‖ := by
    rintro u (rfl | rfl)
    · exact (cut_hd (z := zE) (K := β) hcutv hx hR hxR (by rw [hzEim]; exact hr2) (by rw [hzEim]; exact hr1) (by rw [hzEim]; exact hβ)).1
    · exact (cut_hd (z := zE) (K := β) hcutv hy hR hyR (by rw [hzEim]; exact hr2) (by rw [hzEim]; exact hr1) (by rw [hzEim]; exact hβ)).1
  have hC := cut_hC hx hy hβ0 hcE
  have hB := boundary_hB g hΦ hab hη₀ hBd hxS hyS hE ⟨hr2, hrη₀⟩
  have c₁ := cut_hd (z := z₁) (K := K) hcutv hy hR hyR hzpos₁ (hz₁ ▸ hη1) (by rw [hz₁]; exact hK)
  have c₂ := cut_hd (z := z₂) (K := K) hcutv hx hR hxR hzpos₂ (hz₂ ▸ hη1) (by rw [hz₂]; exact hK)
  have hκ : up₁ = up₂ → κ = 0 := fun hup => rowSolutionPair_signed_eq_zero D r hzpos₁ hzpos₂ hup f _
  exact meshOk_of_sample g hΦ hH1 hz₁ hz₂ hη up₁ up₂ hx hy hfF hF hW hJ hε₀ hK0 hc' hκ
    (leading_hL hzpos₁ hzpos₂ up₁ up₂ g1 D f hx hy hlead)
    (initial_hab hIa ⟨x, hx⟩ ⟨y, hy⟩) (initial_hab hIb ⟨x, hx⟩ ⟨y, hy⟩) (initial_hE hIE ⟨x, hx⟩ ⟨y, hy⟩) hC hB
    (lag_hl g hΦ hab hη₀ hBd hxS hE hBxx hlx.1 hlx.2) (lag_hl g hΦ hab hη₀ hBd hyS hE hByy hly.1 hly.2) hec
    hA₁ hA₂ c₁.1 c₁.2 c₂.1 c₂.2

end QD.Rowslattice
