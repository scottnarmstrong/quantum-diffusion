module

public import QD.Lib.TraceCalculus
public import QD.Statements.M1.Stability
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Lemma 13.8: the derivative along the insertion segment splits into group derivatives (proof of Lemma 13.8)

"For `u ∈ [0, 1]`, write the derivative of `C°` along `H + uỸ'` as a sum of group derivatives. ... By (13.17) and
(13.18) each such derivative has norm at most `ℓ_in^{-800}` ... Integrate the derivative." The resolvents along
`H + uỸ'` and `H + uỸ' + εY_T` exist by Proposition 5.1 (cited at §13.2, proof of Lemma 13.7).

* `StableAt`: what Proposition 5.1 gives at a fixed walk, time and parameter (`stableAt_of`): for every Hermitian input a unique
  upper solution, with an invertible Jacobian `1 - τ𝒳(G, G)S`.
* `eq_inputDrift_of_hasDerivAt`: along `A + εY`, a derivative of the resolvent of a family of solutions at `ε = 0` is
  `inputDrift S s G Y = -G(Y - τ diag(S f))G`, `f = -𝓘⟨GYG⟩`, whenever the Jacobian at `ε = 0` is invertible (differentiate
  `G⁻¹` with `QD.Lib.TraceCalculus.hasDerivAt_shiftRes` and solve the trace equation with `eq_shiftSolve`).
* `inputDrift_sum`: `inputDrift` is additive in the direction.
* `hasDerivAt_segment`: along `A + uY` with `Y = ∑_{i ∈ T} part i`, if the resolvents along `A + u₀Y + εY_{T'}` have derivatives
  at `ε = 0` with a property `P` (the derivative clauses of `QD.M8Jump.Stmt`, `QD.M8XjumpClaim.Stmt`) for every `T' ⊆ T`, then
  the path `u ↦ G(u)` has at `u₀` the derivative `∑_{i ∈ T} D i`, where each group derivative `D i` has the property `P`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Operator

namespace QD.M8Distances

open QD.Lib.TraceCalculus

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **What Proposition 5.1 gives** at the walk `S`, time `s` and parameter `z`: every Hermitian input has a unique
upper
solution, and the Jacobian `1 - τ𝒳(G, G)S` of every upper solution is invertible. -/
def StableAt (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ) : Prop :=
  ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H'.IsHermitian →
    (∃! g : Λ → ℂ, IsUpperSolution H' S s z g) ∧ ∀ g : Λ → ℂ, IsUpperSolution H' S s z g →
      IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H' S s z g) (shiftedResolvent H' S s z g) * cplx S))

/-- Proposition 5.1 gives `StableAt` on a box, at `s ∈ [0, 1]` and `Im z > 0`. -/
lemma stableAt_of (hStab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hΛ : IsBox Λ)
    {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {z : ℂ} (hz : 0 < z.im) : StableAt (M := M) (walkMatrix c Λ) s z := fun H' hH => by
  obtain ⟨h1, h2, -⟩ := hStab cstar hc0 hc1 Λ hΛ c hc hdeg M hM H' hH s hs0 hs1
  exact ⟨h1 z hz, fun g hg => (h2 z g hg).2.2⟩

/-- A real multiple of a Hermitian matrix is Hermitian. -/
lemma isHermitian_real_smul {Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hY : Y.IsHermitian) (u : ℝ) :
    ((u : ℂ) • Y).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hY.eq, Complex.star_def, Complex.conj_ofReal]

/-- The resolvent as `shiftRes` at the state `(s, A)`. -/
lemma shiftedResolvent_eq_shiftRes (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (g : Λ → ℂ) : shiftedResolvent A S s z g = shiftRes S S z (s, Matrix.of.symm A) g := by
  rw [← resAt_eq_shiftRes]
  rfl

/-- **The derivative along a direction is `inputDrift`.** If `g ε` solves the trace equation of `A + εY` for every `ε`, the
resolvents have the derivative `dG` at `ε = 0` and the Jacobian at `ε = 0` is invertible, then `dG = inputDrift S s G Y`. -/
theorem eq_inputDrift_of_hasDerivAt {S : Matrix Λ Λ ℝ} {s : ℝ} {z : ℂ} {A Y dG : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {g : ℝ → Λ → ℂ} (hg : ∀ ε : ℝ, SolvesShifted (A + (ε : ℂ) • Y) S s z (g ε))
    (hd : HasDerivAt (fun ε : ℝ => Matrix.of.symm (shiftedResolvent (A + (ε : ℂ) • Y) S s z (g ε)))
      (Matrix.of.symm dG) 0)
    (hJ : IsUnit (1 - ((1 - s : ℝ) : ℂ) •
      (twoRes (shiftedResolvent A S s z (g 0)) (shiftedResolvent A S s z (g 0)) * cplx S))) :
    dG = inputDrift S s (shiftedResolvent A S s z (g 0)) Y := by
  set R : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ε => shiftedResolvent (A + (ε : ℂ) • Y) S s z (g ε) with hRdef
  have hR : HasDerivAt R dG 0 := ofL.hasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) hd
  have hgR : g = fun ε => traceL (R ε) := funext fun ε => funext fun x => (hg ε).2 x
  have hg' : HasDerivAt g (traceL dG) 0 := by
    rw [hgR]
    exact traceL.hasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) hR
  have hx : HasDerivAt (fun ε : ℝ => ((s, Matrix.of.symm (A + (ε : ℂ) • Y)) : State Λ M)) ((0 : ℝ), Matrix.of.symm Y) 0 := by
    refine (hasDerivAt_const (0 : ℝ) s).prodMk ?_
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (Matrix.of.symm Y)).const_add (Matrix.of.symm A)
    simp only [id, one_smul] at h
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε => ?_)
    funext p q
    simp [Complex.real_smul]
  have h0 : A + ((0 : ℝ) : ℂ) • Y = A := by simp
  have hu : IsUnit (shiftArg S S z (s, Matrix.of.symm (A + ((0 : ℝ) : ℂ) • Y)) (g 0)) := by
    rw [← argAt_eq_shiftArg]
    exact (hg 0).1
  have h := hasDerivAt_shiftRes S S z hx hg' hu
  simp only [← shiftedResolvent_eq_shiftRes] at h
  rw [h0] at h
  set G := shiftedResolvent A S s z (g 0)
  set τ : ℂ := ((1 - s : ℝ) : ℂ)
  have hdiag : ∀ f : Λ → ℂ, (orbDiag (cplx (S - s • S) *ᵥ f) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) =
      τ • orbDiag (cplx S *ᵥ f) := orbDiag_cplx_sub_smul S s
  have he : dG = -(G * (Y - τ • orbDiag (cplx S *ᵥ traceL dG)) * G) := by
    refine hR.unique (h.congr_deriv ?_)
    simp only [Complex.ofReal_zero, zero_smul, add_zero, hdiag]
    rfl
  set d := traceL dG with hd'
  have htr : d = -siteTraces (G * Y * G) + twoRes G G *ᵥ (cplx (S - s • S) *ᵥ d) := by
    conv_lhs => rw [hd', he]
    rw [Matrix.mulVec_mulVec, twoRes_mul_cplx_sub_smul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      ← siteTraces_orbDiag_sandwich]
    set D : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := orbDiag (cplx S *ᵥ d)
    have e1 : -(G * (Y - τ • D) * G) = -(G * Y * G) + (1 - s) • (G * D * G) := by
      have e2 : τ • D = (1 - s) • D := Complex.coe_smul (1 - s) D
      rw [e2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      abel
    rw [e1, map_add, map_neg, map_smul, ← Complex.coe_smul]
    rfl
  have hJ' : IsUnit (1 - twoRes G G * cplx (S - s • S)) := by
    rw [twoRes_mul_cplx_sub_smul]
    exact hJ
  have hsol := eq_shiftSolve hJ' htr
  rw [shiftSolve_sub_smul, Matrix.mulVec_neg] at hsol
  rw [he, inputDrift, inputTraceDrift, ← hsol]

/-- `inputDrift` is additive in the direction. -/
lemma inputDrift_add (S : Matrix Λ Λ ℝ) (s : ℝ) (G Y₁ Y₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    inputDrift S s G (Y₁ + Y₂) = inputDrift S s G Y₁ + inputDrift S s G Y₂ := by
  have hT : siteTraces (G * Y₁ * G + G * Y₂ * G) = siteTraces (G * Y₁ * G) + siteTraces (G * Y₂ * G) :=
    map_add (traceL (Λ := Λ) (M := M)) (G * Y₁ * G) (G * Y₂ * G)
  have ht : inputTraceDrift S s G (Y₁ + Y₂) = inputTraceDrift S s G Y₁ + inputTraceDrift S s G Y₂ := by
    simp only [inputTraceDrift, Matrix.mul_add, Matrix.add_mul]
    rw [hT, Matrix.mulVec_add, neg_add]
  have hD : (orbDiag (cplx S *ᵥ (inputTraceDrift S s G Y₁ + inputTraceDrift S s G Y₂)) :
      Matrix (Λ × Fin M) (Λ × Fin M) ℂ) =
      orbDiag (cplx S *ᵥ inputTraceDrift S s G Y₁) + orbDiag (cplx S *ᵥ inputTraceDrift S s G Y₂) :=
    map_add (diagL S (M := M)) _ _
  rw [inputDrift, inputDrift, inputDrift, ht, hD, smul_add]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul]
  abel

/-- `inputDrift` in the direction of a sum is the sum. -/
lemma inputDrift_sum (S : Matrix Λ Λ ℝ) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {ι : Type*} (T : Finset ι)
    (Y : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    inputDrift S s G (∑ i ∈ T, Y i) = ∑ i ∈ T, inputDrift S s G (Y i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using inputDrift_add S s G 0 0
  | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, inputDrift_add, ih]

/-- The sum of Hermitian matrices is Hermitian. -/
lemma isHermitian_sum {ι : Type*} (T : Finset ι) {part : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hpart : ∀ i, (part i).IsHermitian) : (∑ i ∈ T, part i).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => hpart i

/-- Along a direction from a Hermitian input, every derivative of the upper solutions' resolvents is `inputDrift` at the
upper solution of the input (Proposition 5.1: uniqueness and the Jacobian). -/
lemma eq_inputDrift_of_stable {S : Matrix Λ Λ ℝ} {s : ℝ} {z : ℂ} (hst : StableAt (M := M) S s z)
    {A Y dG : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hA : A.IsHermitian) {gc : ℝ → Λ → ℂ}
    (hgc : ∀ ε : ℝ, IsUpperSolution (A + (ε : ℂ) • Y) S s z (gc ε)) {g₀ : Λ → ℂ} (hg₀ : IsUpperSolution A S s z g₀)
    (hd : HasDerivAt (fun ε : ℝ => Matrix.of.symm (shiftedResolvent (A + (ε : ℂ) • Y) S s z (gc ε)))
      (Matrix.of.symm dG) 0) :
    dG = inputDrift S s (shiftedResolvent A S s z g₀) Y := by
  have h0 : IsUpperSolution A S s z (gc 0) := by
    simpa only [Complex.ofReal_zero, zero_smul, add_zero] using hgc 0
  rw [← (hst A hA).1.unique h0 hg₀]
  exact eq_inputDrift_of_hasDerivAt (fun ε => (hgc ε).2.1) hd ((hst A hA).2 _ h0)

/-- **The derivative along the insertion segment splits into group derivatives.** Along `A + uY`, `Y = ∑_{i ∈ T} part i`,
with Hermitian `A` and parts, suppose that for every `T' ⊆ T` and every family of upper solutions along
`A + u₀Y + εY_{T'}` the resolvents have a derivative at `ε = 0` with the property `Q T'` (the derivative clauses of
`QD.M8Jump.Stmt` and `QD.M8XjumpClaim.Stmt`). Then the resolvents along the segment have at `u₀` the derivative
`∑_{i ∈ T} D i`, with `D i = inputDrift S s G(u₀) (part i)`; it has the property `Q T`, and each `D i` has `Q {i}` and is
the derivative along a family of upper solutions of `A + u₀Y + ε part i`. -/
theorem hasDerivAt_segment {S : Matrix Λ Λ ℝ} {s : ℝ} {z : ℂ} (hst : StableAt (M := M) S s z)
    {A Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hA : A.IsHermitian) {ι : Type*} (T : Finset ι)
    {part : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hpart : ∀ i, (part i).IsHermitian) (hY : Y = ∑ i ∈ T, part i)
    {g : ℝ → Λ → ℂ} (hg : ∀ u : ℝ, IsUpperSolution (A + (u : ℂ) • Y) S s z (g u)) (u₀ : ℝ)
    (Q : Finset ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop)
    (hder : ∀ T' ⊆ T, ∀ gc : ℝ → Λ → ℂ,
      (∀ ε : ℝ, IsUpperSolution (A + (u₀ : ℂ) • Y + (ε : ℂ) • ∑ i ∈ T', part i) S s z (gc ε)) →
      ∃ dG : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
        HasDerivAt (fun ε : ℝ => Matrix.of.symm
          (shiftedResolvent (A + (u₀ : ℂ) • Y + (ε : ℂ) • ∑ i ∈ T', part i) S s z (gc ε))) (Matrix.of.symm dG) 0 ∧
        Q T' dG) :
    let D : ι → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun i =>
      inputDrift S s (shiftedResolvent (A + (u₀ : ℂ) • Y) S s z (g u₀)) (part i)
    HasDerivAt (fun u : ℝ => Matrix.of.symm (shiftedResolvent (A + (u : ℂ) • Y) S s z (g u)))
      (Matrix.of.symm (∑ i ∈ T, D i)) u₀ ∧ Q T (∑ i ∈ T, D i) ∧ ∀ i ∈ T, Q {i} (D i) ∧
        ∃ gc : ℝ → Λ → ℂ, (∀ ε : ℝ, IsUpperSolution (A + (u₀ : ℂ) • Y + (ε : ℂ) • part i) S s z (gc ε)) ∧
          HasDerivAt (fun ε : ℝ => Matrix.of.symm (shiftedResolvent (A + (u₀ : ℂ) • Y + (ε : ℂ) • part i) S s z (gc ε)))
            (Matrix.of.symm (D i)) 0 := by
  intro D
  have hA' : (A + (u₀ : ℂ) • Y).IsHermitian := hA.add (isHermitian_real_smul (hY ▸ isHermitian_sum T hpart) u₀)
  have hH : ∀ T' : Finset ι, ∀ ε : ℝ, (A + (u₀ : ℂ) • Y + (ε : ℂ) • ∑ i ∈ T', part i).IsHermitian :=
    fun T' ε => hA'.add (isHermitian_real_smul (isHermitian_sum T' hpart) ε)
  -- the whole segment, with the family `g (u₀ + ε)`
  have hshift : ∀ ε : ℝ, A + ((u₀ + ε : ℝ) : ℂ) • Y = A + (u₀ : ℂ) • Y + (ε : ℂ) • ∑ i ∈ T, part i := fun ε => by
    rw [← hY, Complex.ofReal_add, add_smul, add_assoc]
  obtain ⟨dG, hd, hQ⟩ := hder T le_rfl (fun ε => g (u₀ + ε)) fun ε => hshift ε ▸ hg (u₀ + ε)
  have he : dG = ∑ i ∈ T, D i := by
    rw [eq_inputDrift_of_stable hst hA' (fun ε => hshift ε ▸ hg (u₀ + ε)) (hg u₀) hd, inputDrift_sum]
  refine ⟨?_, he ▸ hQ, fun i hi => ?_⟩
  · have h1 : HasDerivAt (fun ε : ℝ => Matrix.of.symm (shiftedResolvent (A + ((u₀ + ε : ℝ) : ℂ) • Y) S s z (g (u₀ + ε))))
        (Matrix.of.symm (∑ i ∈ T, D i)) (u₀ - u₀) := by
      rw [sub_self, ← he]
      simpa only [hshift] using hd
    simpa only [add_sub_cancel] using h1.comp_sub_const u₀ u₀
  · choose gc hgc using fun ε => (hst _ (hH {i} ε)).1.exists
    obtain ⟨dGi, hdi, hQi⟩ := hder {i} (Finset.singleton_subset_iff.2 hi) gc hgc
    have hei := eq_inputDrift_of_stable hst hA' hgc (hg u₀) hdi
    simp only [Finset.sum_singleton] at hei hgc hdi
    rw [hei] at hQi hdi
    exact ⟨hQi, gc, hgc, hdi⟩

end QD.M8Distances
