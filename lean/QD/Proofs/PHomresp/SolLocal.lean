module

public import QD.Lib.UpperUniqueHermitian
public import QD.Lib.UpperExists
public import QD.Lib.UpperMeasurable
public import QD.Lib.M11CorrectorFields.Agree
public import QD.Lib.HomogStat

/-!
# Proposition 16.3: a choice of upper solutions that is local in the conductances

Lemma 16.9 and Lemma 16.10 take a choice `sol` that is local in the conductances (`SolLocal`). Proposition 16.3 holds
for every choice. `locSol sol` reads `sol` at a representative field with the same walk on the cube, so it is local and is still
a choice of upper solutions. On inputs whose field satisfies (C3), the upper solution at `(s_J, E + iJ^{-10})` exists and is
unique (`QD.Lib.UpperExists`, `QD.Lib.UpperUniqueHermitian`; the cube input is Hermitian). There the two choices agree, and so
do the masses `ϖ_J`, the kernel of `B_J`, `ρ_J` and `a_J` (the field satisfies (C3) almost surely).
-/

@[expose] public section

open MeasureTheory
open QD.Lib.M11CorrectorFields

namespace QD.PHomresp

variable {M : ℕ}

/-- A representative field with the same walk on `Λ` as `c`; it depends on `c` only through that walk. -/
noncomputable def walkRep (c : Cond) (Λ : Finset Site) : Cond :=
  Classical.epsilon fun c₀ : Cond => walkMatrix c₀ Λ = walkMatrix c Λ

lemma walkMatrix_walkRep (c : Cond) (Λ : Finset Site) : walkMatrix (walkRep c Λ) Λ = walkMatrix c Λ :=
  Classical.epsilon_spec (p := fun c₀ : Cond => walkMatrix c₀ Λ = walkMatrix c Λ) ⟨c, rfl⟩

/-- The local choice: `sol` read at the representative field. -/
noncomputable def locSol (sol : UpperSolMap M) : UpperSolMap M :=
  fun c Λ H' => sol (walkRep c Λ) Λ H'

lemma solLocal_locSol (sol : UpperSolMap M) : SolLocal (locSol sol) := by
  intro c c' Λ H' h
  simp only [locSol, walkRep, h]

lemma isUpperSolutionChoice_locSol {s : ℝ} {z : ℂ} {sol : UpperSolMap M} (hsol : IsUpperSolutionChoice s z sol) :
    IsUpperSolutionChoice s z (locSol sol) := by
  intro c Λ H' hex
  have h := hsol (walkRep c Λ) Λ H' (by rwa [walkMatrix_walkRep])
  rwa [walkMatrix_walkRep] at h

/-- On a field with nonnegative conductances and degree at most `1/2`, and a Hermitian input, the two choices agree. -/
lemma locSol_eq (hM : 0 < M) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {z : ℂ} (hz : 0 < z.im) {sol : UpperSolMap M}
    (hsol : IsUpperSolutionChoice s z sol) {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {Λ : Finset Site} {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H'.IsHermitian) :
    locSol sol c Λ H' = sol c Λ H' := by
  have hS := QD.Lib.Walk.walkMatrix_nonneg (Λ := Λ) hc hdeg
  obtain ⟨g, hg, hg'⟩ := QD.Lib.UpperExists.upper_exists hM hH hS
    (QD.Lib.UpperUniqueHermitian.wardFacts_of_hermitian hM hH _) hs0 hs1 z hz
  have hex : ∃ g, IsUpperSolution H' (walkMatrix c Λ) s z g := ⟨g, hz, hg, hg'⟩
  exact QD.Lib.UpperUniqueHermitian.upperSolution_unique hM hH hc hdeg hs0 hs1
    (isUpperSolutionChoice_locSol hsol c Λ H' hex) (hsol c Λ H' hex)

/-- The time `s_J` lies in `[0, 1]` and the parameter `E + iJ^{-10}` is above the real axis, for `J ≥ 1`. -/
lemma time_facts {J : ℝ} (hJ : 1 ≤ J) (E : ℝ) :
    0 ≤ timeOf J ∧ timeOf J ≤ 1 ∧ 0 < (auxParam E J).im := by
  have hJ0 : 0 < J := lt_of_lt_of_le one_pos hJ
  have h1 : J ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ (by norm_num)
  have h2 : 0 < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  refine ⟨by unfold timeOf; linarith, by unfold timeOf; linarith, ?_⟩
  rw [auxParam]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_add, add_zero]
  exact Real.rpow_pos_of_pos hJ0 _

section Agree

variable {sol : UpperSolMap M} {E J : ℝ}

/-- The two choices agree on every cube input of a field with (C3). -/
lemma locSol_cubeInput (hM : 0 < M) (hJ : 1 ≤ J) (hsol : IsUpperSolutionChoice (timeOf J) (auxParam E J) sol)
    {ω : Input M} (hc : ∀ x j, 0 ≤ ω.1 x j) (hdeg : ∀ x, ω.1.degree x ≤ 1 / 2) (Λ : Finset Site) :
    locSol sol ω.1 Λ (cubeInputOf ω.1 ω.2 Λ (timeOf J)) = sol ω.1 Λ (cubeInputOf ω.1 ω.2 Λ (timeOf J)) := by
  obtain ⟨h0, h1, hz⟩ := time_facts hJ E
  exact locSol_eq hM h0 h1 hz hsol hc hdeg (QD.Lib.UpperMeasurable.isHermitian_cubeInput _ _ _)

lemma auxRemainder_locSol (hM : 0 < M) (hJ : 1 ≤ J) (hsol : IsUpperSolutionChoice (timeOf J) (auxParam E J) sol)
    {ω : Input M} (hc : ∀ x j, 0 ≤ ω.1 x j) (hdeg : ∀ x, ω.1.degree x ≤ 1 / 2) :
    auxRemainder (locSol sol) E J ω = auxRemainder sol E J ω := by
  funext Λ
  simp only [auxRemainder]
  rw [locSol_cubeInput hM hJ hsol hc hdeg Λ]

lemma statQuadB_locSol (hM : 0 < M) (hJ : 1 ≤ J) (hsol : IsUpperSolutionChoice (timeOf J) (auxParam E J) sol)
    {ω : Input M} (hc : ∀ x j, 0 ≤ ω.1 x j) (hdeg : ∀ x, ω.1.degree x ≤ 1 / 2) :
    statQuadB (locSol sol) E J ω = statQuadB sol E J ω := by
  have h := auxRemainder_locSol hM hJ hsol hc hdeg
  funext p
  simp only [statQuadB, statBlock, statBlockRaw, h]

lemma statKernel_locSol (hM : 0 < M) (hJ : 1 ≤ J) (hsol : IsUpperSolutionChoice (timeOf J) (auxParam E J) sol)
    {ω : Input M} (hc : ∀ x j, 0 ≤ ω.1 x j) (hdeg : ∀ x, ω.1.degree x ≤ 1 / 2) :
    statKernel (locSol sol) E J ω = statKernel sol E J ω := by
  funext x a y b
  simp only [statKernel, statFormB, statQuadB_locSol hM hJ hsol hc hdeg]

lemma auxMass_locSol (hM : 0 < M) (hJ : 1 ≤ J) (hsol : IsUpperSolutionChoice (timeOf J) (auxParam E J) sol)
    {ω : Input M} (hc : ∀ x j, 0 ≤ ω.1 x j) (hdeg : ∀ x, ω.1.degree x ≤ 1 / 2) (x : Site) :
    auxMass (locSol sol) E J ω x = auxMass sol E J ω x := by
  simp only [auxMass, locSol_cubeInput hM hJ hsol hc hdeg]

variable {μ : Measure Cond} {cstar : ℝ} {Rdep : ℕ}

lemma ae_c3 (hμ : IsAdmissibleLaw μ cstar Rdep) :
    ∀ᵐ ω ∂(inputLaw μ : Measure (Input M)), (∀ x j, 0 ≤ ω.1 x j) ∧ ∀ x, ω.1.degree x ≤ 1 / 2 := by
  refine QD.Lib.HomogStat.ae_fst (p := fun c => (∀ x j, 0 ≤ c x j) ∧ ∀ x, c.degree x ≤ 1 / 2) ?_
  filter_upwards [hμ.2.2.2.2.2.2] with c hc
  exact ⟨fun x j => hμ.2.1.le.trans (hc.1 x j), hc.2⟩

lemma statApply_locSol (hM : 0 < M) (hJ : 1 ≤ J) (hsol : IsUpperSolutionChoice (timeOf J) (auxParam E J) sol)
    {ω : Input M} (hc : ∀ x j, 0 ≤ ω.1 x j) (hdeg : ∀ x, ω.1.degree x ≤ 1 / 2) (F : Input M → Option (Fin 3) → ℝ) :
    statApply (locSol sol) E J F ω = statApply sol E J F ω := by
  funext a
  simp only [statApply, statKernel_locSol hM hJ hsol hc hdeg]

lemma massJ_locSol (hμ : IsAdmissibleLaw μ cstar Rdep) (hM : 0 < M) (hJ : 1 ≤ J)
    (hsol : IsUpperSolutionChoice (timeOf J) (auxParam E J) sol) :
    massJ (inputLaw μ) (locSol sol) E J = massJ (inputLaw μ) sol E J := by
  refine integral_congr_ae ?_
  filter_upwards [ae_c3 hμ] with ω hω
  exact auxMass_locSol hM hJ hsol hω.1 hω.2 0

lemma stEnergy_locSol (hμ : IsAdmissibleLaw μ cstar Rdep) (hM : 0 < M) (hJ : 1 ≤ J)
    (hsol : IsUpperSolutionChoice (timeOf J) (auxParam E J) sol) (F : Input M → Option (Fin 3) → ℝ) :
    stEnergy (inputLaw μ) (locSol sol) E J F = stEnergy (inputLaw μ) sol E J F := by
  refine integral_congr_ae ?_
  filter_upwards [ae_c3 hμ] with ω hω
  simp only [statApply_locSol hM hJ hsol hω.1 hω.2]

lemma coeffQuadJ_locSol (hμ : IsAdmissibleLaw μ cstar Rdep) (hM : 0 < M) (hJ : 1 ≤ J)
    (hsol : IsUpperSolutionChoice (timeOf J) (auxParam E J) sol) (ξ : Fin 3 → ℝ) :
    coeffQuadJ (inputLaw μ) (locSol sol) E J ξ = coeffQuadJ (inputLaw μ) sol E J ξ := by
  simp only [coeffQuadJ, stEnergy_locSol hμ hM hJ hsol]

lemma isCoeffMatrixJ_locSol (hμ : IsAdmissibleLaw μ cstar Rdep) (hM : 0 < M) (hJ : 1 ≤ J)
    (hsol : IsUpperSolutionChoice (timeOf J) (auxParam E J) sol) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    IsCoeffMatrixJ (inputLaw μ) (locSol sol) E J A ↔ IsCoeffMatrixJ (inputLaw μ) sol E J A := by
  simp only [IsCoeffMatrixJ, coeffQuadJ_locSol hμ hM hJ hsol]

lemma isCoeffMinimizer_locSol (hμ : IsAdmissibleLaw μ cstar Rdep) (hM : 0 < M) (hJ : 1 ≤ J)
    (hsol : IsUpperSolutionChoice (timeOf J) (auxParam E J) sol) (ξ : Fin 3 → ℝ) (u : stGradClosure (inputLaw μ))
    (w : Lp ℝ 2 (inputLaw μ)) :
    IsCoeffMinimizer (inputLaw μ) (locSol sol) E J ξ u w ↔ IsCoeffMinimizer (inputLaw μ) sol E J ξ u w := by
  simp only [IsCoeffMinimizer, coeffQuadJ_locSol hμ hM hJ hsol, stEnergy_locSol hμ hM hJ hsol]

end Agree

end QD.PHomresp
