module

public import QD.Proofs.M8Distances.SegDeriv
public import QD.Proofs.M8Distances.CircDeriv

/-!
# Lemma 13.8: group derivatives of a function of the resolvent along the insertion segment (proof of Lemma 13.8)

"For `u ∈ [0, 1]`, write the derivative of `C°` along `H + uỸ'` as a sum of group derivatives. By Lemma 5.8 the
centered matrix `C°_τ` for the conjugate pair has zero sums. Hence the same holds for each group derivative."

`C°` is a function `F` of the resolvent with a derivative map `L` additive in the direction: along every path `P` with
derivative `D` at `v`, `F ∘ P` has the derivative `L (P v) D` (for `C°`: `CircDeriv.lean`). `hasDerivAt_segment_comp`: along
`A + uY`, `Y = ∑_{i ∈ T} part i`, the path `F(G(u))` has at `u₀` the derivative `∑_{i ∈ T} Y i`, `Y i = L G(u₀) (D i)`,
`D i = inputDrift S s G(u₀) (part i)`. Each `Y i`
is the derivative of `F` along upper solutions of `A + u₀Y + ε part i`; so if `F` has zero sums at every upper solution of a
Hermitian input, each `Y i` has zero sums (`hasZeroSums_of_hasDerivAt`). The properties `Q` of the resolvent derivatives (the
derivative clauses of `QD.M8Jump.Stmt`, `QD.M8XjumpClaim.Stmt`) are passed on. `hasMDeriv_segment_circ` is the case `F = C°`
of the conjugate pair (`circOf`, `circDeriv`); its zero-sum hypothesis is Lemma 5.8 at the Ward pair of `(G, G^*)`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Operator

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {σ : Type*} [Fintype σ]

/-- **Group derivatives of a function of the resolvent along the segment.** -/
theorem hasDerivAt_segment_comp {S : Matrix Λ Λ ℝ} {s : ℝ} {z : ℂ} (hst : StableAt (M := M) S s z)
    {A Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hA : A.IsHermitian) {ι : Type*} (T : Finset ι)
    {part : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hpart : ∀ i, (part i).IsHermitian) (hY : Y = ∑ i ∈ T, part i)
    {g : ℝ → Λ → ℂ} (hg : ∀ u : ℝ, IsUpperSolution (A + (u : ℂ) • Y) S s z (g u)) (u₀ : ℝ)
    (Q : Finset ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop)
    (hder : ∀ T' ⊆ T, ∀ gc : ℝ → Λ → ℂ,
      (∀ ε : ℝ, IsUpperSolution (A + (u₀ : ℂ) • Y + (ε : ℂ) • ∑ i ∈ T', part i) S s z (gc ε)) →
      ∃ dG : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
        HasDerivAt (fun ε : ℝ => Matrix.of.symm
          (shiftedResolvent (A + (u₀ : ℂ) • Y + (ε : ℂ) • ∑ i ∈ T', part i) S s z (gc ε))) (Matrix.of.symm dG) 0 ∧
        Q T' dG)
    (F : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix σ σ ℂ)
    (L : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix σ σ ℂ)
    (hL : ∀ (P : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (D : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (v : ℝ),
      HasMDeriv P D v → HasMDeriv (fun w => F (P w)) (L (P v) D) v)
    (hLadd : ∀ G D₁ D₂, L G (D₁ + D₂) = L G D₁ + L G D₂)
    (hZ : ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H'.IsHermitian → ∀ g' : Λ → ℂ, IsUpperSolution H' S s z g' →
      HasZeroSums (F (shiftedResolvent H' S s z g'))) :
    let G₀ := shiftedResolvent (A + (u₀ : ℂ) • Y) S s z (g u₀)
    let D : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun i => inputDrift S s G₀ (part i)
    HasMDeriv (fun u : ℝ => F (shiftedResolvent (A + (u : ℂ) • Y) S s z (g u))) (∑ i ∈ T, L G₀ (D i)) u₀ ∧
      Q T (∑ i ∈ T, D i) ∧ ∀ i ∈ T, Q {i} (D i) ∧ HasZeroSums (L G₀ (D i)) := by
  intro G₀ D
  obtain ⟨hpath, hQ, hgr⟩ := hasDerivAt_segment hst hA T hpart hY hg u₀ Q hder
  have hA' : (A + (u₀ : ℂ) • Y).IsHermitian := hA.add (isHermitian_real_smul (hY ▸ isHermitian_sum T hpart) u₀)
  refine ⟨?_, hQ, fun i hi => ⟨(hgr i hi).1, ?_⟩⟩
  · have h := hL _ _ u₀ hpath
    rw [show L G₀ (∑ i ∈ T, D i) = ∑ i ∈ T, L G₀ (D i) from map_sum (AddMonoidHom.mk' (L G₀) (hLadd G₀)) D T] at h
    exact h
  · obtain ⟨-, gc, hgc, hd⟩ := hgr i hi
    have hH : ∀ ε : ℝ, (A + (u₀ : ℂ) • Y + (ε : ℂ) • part i).IsHermitian :=
      fun ε => hA'.add (isHermitian_real_smul (hpart i) ε)
    have h0 : IsUpperSolution (A + (u₀ : ℂ) • Y) S s z (gc 0) := by
      simpa only [Complex.ofReal_zero, zero_smul, add_zero] using hgc 0
    have e0 : shiftedResolvent (A + (u₀ : ℂ) • Y + ((0 : ℝ) : ℂ) • part i) S s z (gc 0) = G₀ := by
      rw [Complex.ofReal_zero, zero_smul, add_zero, (hst _ hA').1.unique h0 (hg u₀)]
    have hc := hL (fun ε : ℝ => shiftedResolvent (A + (u₀ : ℂ) • Y + (ε : ℂ) • part i) S s z (gc ε)) (D i) 0 hd
    beta_reduce at hc
    rw [e0] at hc
    exact hasZeroSums_of_hasDerivAt hc fun ε => hZ _ (hH ε) _ (hgc ε)

/-- **The group derivatives of `C°` of the conjugate pair along the segment** (the case `F = circOf` of
`hasDerivAt_segment_comp`). -/
theorem hasMDeriv_segment_circ {S : Matrix Λ Λ ℝ} {s : ℝ} {z : ℂ} (hst : StableAt (M := M) S s z)
    {A Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hA : A.IsHermitian) {ι : Type*} (T : Finset ι)
    {part : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hpart : ∀ i, (part i).IsHermitian) (hY : Y = ∑ i ∈ T, part i)
    {g : ℝ → Λ → ℂ} (hg : ∀ u : ℝ, IsUpperSolution (A + (u : ℂ) • Y) S s z (g u)) (u₀ : ℝ)
    (Q : Finset ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop)
    (hder : ∀ T' ⊆ T, ∀ gc : ℝ → Λ → ℂ,
      (∀ ε : ℝ, IsUpperSolution (A + (u₀ : ℂ) • Y + (ε : ℂ) • ∑ i ∈ T', part i) S s z (gc ε)) →
      ∃ dG : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
        HasDerivAt (fun ε : ℝ => Matrix.of.symm
          (shiftedResolvent (A + (u₀ : ℂ) • Y + (ε : ℂ) • ∑ i ∈ T', part i) S s z (gc ε))) (Matrix.of.symm dG) 0 ∧
        Q T' dG)
    (𝒬 : Matrix Λ Λ ℂ) (τ : ℝ) (Δ vs : ℂ)
    (hZ : ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H'.IsHermitian → ∀ g' : Λ → ℂ, IsUpperSolution H' S s z g' →
      HasZeroSums (circOf S 𝒬 τ Δ vs (shiftedResolvent H' S s z g'))) :
    let G₀ := shiftedResolvent (A + (u₀ : ℂ) • Y) S s z (g u₀)
    let D : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun i => inputDrift S s G₀ (part i)
    HasMDeriv (fun u : ℝ => circOf S 𝒬 τ Δ vs (shiftedResolvent (A + (u : ℂ) • Y) S s z (g u)))
        (∑ i ∈ T, circDeriv S 𝒬 τ Δ vs G₀ (D i)) u₀ ∧
      Q T (∑ i ∈ T, D i) ∧ ∀ i ∈ T, Q {i} (D i) ∧ HasZeroSums (circDeriv S 𝒬 τ Δ vs G₀ (D i)) :=
  hasDerivAt_segment_comp hst hA T hpart hY hg u₀ Q hder (circOf S 𝒬 τ Δ vs) (circDeriv S 𝒬 τ Δ vs)
    (fun _ _ _ h => hasMDeriv_circOf S 𝒬 τ Δ vs h) (circDeriv_add S 𝒬 τ Δ vs) hZ

end QD.M8Distances
