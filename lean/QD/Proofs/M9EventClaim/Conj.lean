module

public import QD.Proofs.M9EventClaim.Extras
public import QD.Lib.TransposeClauses

/-!
# The conjugate event: the clauses at `H̄ = Hᵀ`

proof of Lemma 14.12, §14.15 ("Conjugating the Hermitian input transposes the shifted resolvent … preserves `T`";
"intersect it with its image under conjugation"). For a Hermitian input the clauses of Lemma 14.20, of Lemma 14.21 and the
block of §1.3(a) hold at `Hᵀ` with the same positive branch: the conjugate error, (G1)–(G3), (14.38) and
(14.37) (`𝒞⁰` is transposed, `𝒰⁰` symmetric), the profiles (`p_J` is symmetric) and the tails (rows and columns
exchange). The other requirements are re-derived at `Hᵀ` (`Core.lean`), not transposed.
-/

@[expose] public section

open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M9EventClaim

open QD.Lib.TransposeResolvent QD.Lib.TransposeBasics QD.Lib.TransposeClauses

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

variable {S : Matrix Λ Λ ℝ}

/-- The common clauses of Lemma 14.20 and Lemma 14.21 at the transposed input. -/
lemma realClauses_transpose (hS : (cplx S)ᵀ = cplx S) {p : M9.Params} {Cpr Cemp J E a C ε N : ℝ} {n : ℕ}
    {𝒢 : Finpartition Λ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ}
    (h : M9RealClauses S p Cpr Cemp J n E 𝒢 a C ε N H g) : M9RealClauses S p Cpr Cemp J n E 𝒢 a C ε N Hᵀ g := by
  obtain ⟨hG1, hG2, hN, hord, htail, hdisp⟩ := h
  have hst : (1 - timeOf J : ℝ) = tauOf J := sub_sub_cancel 1 _
  have hN' : IsUnit (1 + ((1 - timeOf J : ℝ) : ℂ) • (twoRes (shiftedResolvent H S (timeOf J) (E : ℂ) g)
      (shiftedResolvent H S (timeOf J) (E : ℂ) g)ᴴ * (1 - cplx S))) := by rwa [hst]
  have hC := realC_transpose hS (cellAverage 𝒢) hN'
  refine ⟨regularG1_transpose hS hG1, regularG2_transpose hG2, ?_, ?_, ?_, fun i => ?_⟩
  · rw [shiftedResolvent_transpose, twoRes_conj_transpose]
    exact (transfer_transpose hS _ _ hN).1
  · rw [hC]
    have e : (realC S (cellAverage 𝒢) (timeOf J) E g (shiftedResolvent H S (timeOf J) (E : ℂ) g))ᵀ -
        (realC S (cellAverage 𝒢) (timeOf J) E g (shiftedResolvent H S (timeOf J) (E : ℂ) g))ᵀᵀ =
        (realC S (cellAverage 𝒢) (timeOf J) E g (shiftedResolvent H S (timeOf J) (E : ℂ) g) -
          (realC S (cellAverage 𝒢) (timeOf J) E g (shiftedResolvent H S (timeOf J) (E : ℂ) g))ᵀ)ᵀ := by
      rw [transpose_sub, transpose_transpose]
    rw [e]
    exact (norm_transpose_eq _).trans_le hord
  · rw [shiftedResolvent_transpose]
    exact blockTails_transpose htail
  · rw [shiftedResolvent_transpose, twoRes_conj_transpose, displacementError_transpose i (walkKernel_transpose hS _ _ _)]
    exact hdisp i

/-- `𝒰⁰` is symmetric. -/
lemma realU_transpose (hS : (cplx S)ᵀ = cplx S) (𝒬 : Matrix Λ Λ ℂ) (s E : ℝ) (g : Λ → ℂ) :
    (realU S 𝒬 s E g)ᵀ = realU S 𝒬 s E g :=
  formU_transpose hS _ _

/-- The conclusions of Lemma 14.20 at the transposed input. -/
lemma fullClauses_transpose (hS : (cplx S)ᵀ = cplx S) {p : M9.Params} {Cpr Cemp J E a e C ε N : ℝ} {n : ℕ}
    {𝒢 : Finpartition Λ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ}
    (h : M9FullClauses S p Cpr Cemp J n E 𝒢 a e C ε N H g) : M9FullClauses S p Cpr Cemp J n E 𝒢 a e C ε N Hᵀ g := by
  obtain ⟨hR, hsup⟩ := h
  have hst : (1 - timeOf J : ℝ) = tauOf J := sub_sub_cancel 1 _
  have hN' : IsUnit (1 + ((1 - timeOf J : ℝ) : ℂ) • (twoRes (shiftedResolvent H S (timeOf J) (E : ℂ) g)
      (shiftedResolvent H S (timeOf J) (E : ℂ) g)ᴴ * (1 - cplx S))) := by rw [hst]; exact hR.2.2.1
  refine ⟨realClauses_transpose hS hR, fun f hf => ?_⟩
  rw [realC_transpose hS (cellAverage 𝒢) hN', ← realU_transpose hS (cellAverage 𝒢) (timeOf J) E g, ← transpose_sub,
    form_transpose, realU_transpose hS]
  exact hsup f hf

/-- The conclusions of Lemma 14.21 at the transposed input. -/
lemma baseClauses_transpose (hS : (cplx S)ᵀ = cplx S) {p : M9.Params} {Cpr Cemp J E a e C ε N : ℝ} {n : ℕ}
    {𝒢 : Finpartition Λ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ}
    (h : M9BaseClauses S p Cpr Cemp J n E 𝒢 a e C ε N H g) : M9BaseClauses S p Cpr Cemp J n E 𝒢 a e C ε N Hᵀ g := by
  obtain ⟨hR, hG3⟩ := h
  have hst : (1 - timeOf J : ℝ) = tauOf J := sub_sub_cancel 1 _
  have hN' : IsUnit (1 + ((1 - timeOf J : ℝ) : ℂ) • (twoRes (shiftedResolvent H S (timeOf J) (E : ℂ) g)
      (shiftedResolvent H S (timeOf J) (E : ℂ) g)ᴴ * (1 - cplx S))) := by rw [hst]; exact hR.2.2.1
  refine ⟨realClauses_transpose hS hR, ?_⟩
  rw [realC_transpose hS (cellAverage 𝒢) hN', ← realU_transpose hS (cellAverage 𝒢) (timeOf J) E g, ← transpose_sub,
    relNorm_transpose (by rw [transpose_transpose, realU_transpose hS]), realU_transpose hS]
  exact hG3

/-- The block of §1.3(a) at the transposed input. -/
lemma extraBlock_transpose (hS : (cplx S)ᵀ = cplx S) {p : M9.Params} {Cpr J E C ε N : ℝ} {n : ℕ}
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ} (h : ExtraBlock S p Cpr J n E C ε N H g) :
    ExtraBlock S p Cpr J n E C ε N Hᵀ g := by
  obtain ⟨hX1, hz⟩ := h
  refine ⟨?_, fun z gz h0 h1 h2 hb => ?_⟩
  · change tauOf J * ‖twoRes (shiftedResolvent Hᵀ S (timeOf J) (E : ℂ) g) (shiftedResolvent Hᵀ S (timeOf J) (E : ℂ) g)ᴴ -
      walkKernel S (timeOf J) (mscBoundary E) (conj (mscBoundary E))‖ ≤ ε
    rw [shiftedResolvent_transpose, twoRes_conj_transpose,
      ← walkKernel_transpose hS (timeOf J) (mscBoundary E) (conj (mscBoundary E)), ← transpose_sub, norm_transpose_eq]
    exact hX1
  · have hb' := isStabilityBranch_transpose hb
    rw [transpose_transpose] at hb'
    obtain ⟨hp, ht⟩ := hz z gz h0 h1 h2 hb'
    rw [shiftedResolvent_transpose]
    refine ⟨fun x y => ?_, blockTails_transpose ht⟩
    change ‖block _ x y‖ ≤ _
    rw [norm_block_transpose, profile_comm]
    exact hp y x

end QD.M9EventClaim
