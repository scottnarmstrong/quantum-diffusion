module

public import QD.Proofs.M9EventClaim.Core
public import QD.Proofs.M9EventClaim.Conj
public import QD.Lib.GridBoxCells
public import QD.Lib.SmoothCompare
public import QD.Lib.SmoothForm

/-!
# The event at one input (`QD.M9Event`)

§14.15. On one Hermitian input of range one with its positive branch, the conclusions of
Lemma 14.20 (or Lemma 14.21 at level zero) and the block of §1.3(a) give `QD.M9EventClauses` (`Core.lean`); the same hypotheses
hold at the conjugate input `H̄ = Hᵀ` with the same branch (`Conj.lean`), so they give the clauses there too.
Also the monotonicity of the clauses in the error bounds and the constant.
-/

@[expose] public section

open Filter
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M9EventClaim

open QD.Lib.TransposeResolvent QD.Lib.TransposeClauses

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {S : Matrix Λ Λ ℝ} {p : M9.Params} {Cpr Cemp J E ε N : ℝ} {n : ℕ}
  {𝒢 : Finpartition Λ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ}

/-- The common clauses are monotone in `𝖺` and in the constant. -/
lemma realClauses_mono {a a' C C' : ℝ} (h : M9RealClauses S p Cpr Cemp J n E 𝒢 a C ε N H g) (ha : a ≤ a')
    (hC : C ≤ C') (hJ : 0 ≤ J) : M9RealClauses S p Cpr Cemp J n E 𝒢 a' C' ε N H g := by
  obtain ⟨hG1, hG2, hN, hord, htail, hdisp⟩ := h
  refine ⟨hG1, fun Q hQ hb => ?_, hN, hord.trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hJ _)), htail, hdisp⟩
  obtain ⟨hr, he1, he2⟩ := hG2 Q hQ hb
  exact ⟨hr.trans ha, he1.trans ha, he2.trans ha⟩

/-- The conclusions of Lemma 14.20 are monotone in `𝖺`, in `𝖾 > 0` and in the constant. -/
lemma fullClauses_mono {a a' e e' C C' : ℝ} (h : M9FullClauses S p Cpr Cemp J n E 𝒢 a e C ε N H g) (ha : a ≤ a')
    (he0 : 0 < e) (he : e ≤ e') (hC : C ≤ C') (hJ : 0 ≤ J) : M9FullClauses S p Cpr Cemp J n E 𝒢 a' e' C' ε N H g := by
  obtain ⟨hR, hsup⟩ := h
  refine ⟨realClauses_mono hR ha hC hJ, fun f hf => ?_⟩
  have h1 := hsup f hf
  have hQ : 0 ≤ ((fun x => (f x : ℂ)) ⬝ᵥ (realU S (cellAverage 𝒢) (timeOf J) E g *ᵥ fun x => (f x : ℂ))).re := by
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_pos_of_neg he0 hneg
    linarith [norm_nonneg ((fun x => (f x : ℂ)) ⬝ᵥ ((realC S (cellAverage 𝒢) (timeOf J) E g
      (shiftedResolvent H S (timeOf J) (E : ℂ) g) - realU S (cellAverage 𝒢) (timeOf J) E g) *ᵥ fun x => (f x : ℂ)))]
  exact h1.trans (mul_le_mul_of_nonneg_right he hQ)

/-- The conclusions of Lemma 14.21 are monotone in the constant. -/
lemma baseClauses_mono {a e C C' : ℝ} (h : M9BaseClauses S p Cpr Cemp J n E 𝒢 a e C ε N H g) (hC : C ≤ C')
    (hJ : 0 ≤ J) : M9BaseClauses S p Cpr Cemp J n E 𝒢 a e C' ε N H g :=
  ⟨realClauses_mono h.1 le_rfl hC hJ, h.2⟩

/-- The common clauses of either level. -/
lemma realClauses_of_ite {j : ℕ} {a e C : ℝ}
    (h : if j = 0 then M9BaseClauses S p Cpr Cemp J n E 𝒢 a e C ε N H g else
      M9FullClauses S p Cpr Cemp J n E 𝒢 a e C ε N H g) : M9RealClauses S p Cpr Cemp J n E 𝒢 a C ε N H g := by
  split_ifs at h
  · exact h.1
  · exact h.1

/-- The clauses of either level at the transposed input. -/
lemma clauses_ite_transpose (hS : (cplx S)ᵀ = cplx S) {j : ℕ} {a e C : ℝ}
    (h : if j = 0 then M9BaseClauses S p Cpr Cemp J n E 𝒢 a e C ε N H g else
      M9FullClauses S p Cpr Cemp J n E 𝒢 a e C ε N H g) :
    if j = 0 then M9BaseClauses S p Cpr Cemp J n E 𝒢 a e C ε N Hᵀ g else
      M9FullClauses S p Cpr Cemp J n E 𝒢 a e C ε N Hᵀ g := by
  split_ifs at h ⊢
  · exact baseClauses_transpose hS h
  · exact fullClauses_transpose hS h

/-- **The event at one input.** -/
theorem event_of (hEN : QD.Endnorm.Stmt) (hPC : QD.Paramchange.Stmt) (hCF : QD.M9ChangeformsClaim.Stmt)
    {cstar : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12) {A : ℝ} (hA0 : 0 ≤ A) (hA : A < 2) :
    ∃ c₀ Cb J₀ : ℝ, 0 < c₀ ∧ ∀ J : ℝ, J₀ ≤ J → 1 ≤ J →
    ∀ {Λ : Finset (Fin 3 → ℤ)} [Nonempty Λ] {n : ℕ}, IsCubeOfSide Λ n →
    ∀ {c : Cond}, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ {M : ℕ}, 0 < M → ∀ {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}, H.IsHermitian → IsRangeOne H →
    ∀ (p : M9.Params) {Cpr Cemp E η Cblk Cev ε' ε N a e : ℝ} (𝒢 : Finpartition Λ) (Z : List ℂ) {g : Λ → ℂ} (j : ℕ),
      0 ≤ Cpr → 0 ≤ p.q₀ → 0 ≤ p.qMid → |E| ≤ A →
      0 < η → η ≤ J ^ (-10 : ℝ) → (∀ z ∈ Z, z.im = η ∧ |z.re - E| ≤ J ^ (-10 : ℝ)) →
      IsGridOfLevel (ellOf J) Λ 𝒢 →
      IsPositiveBranch H (walkMatrix c Λ) (timeOf J) E g →
      (if j = 0 then M9BaseClauses (walkMatrix c Λ) p Cpr Cemp J n E 𝒢 a e Cev ε N H g else
        M9FullClauses (walkMatrix c Λ) p Cpr Cemp J n E 𝒢 a e Cev ε N H g) →
      a ≤ c₀ →
      ExtraBlock (walkMatrix c Λ) p Cpr J n E Cblk ε' N H g → ε' ≤ ε → ε' ≤ 1 / 12 →
      (M : ℝ) ^ (-Numbers.sameSignExp) ≤ c₀ →
      1 + (⌈3 * Real.logb 2 ((n : ℝ) + 1)⌉ : ℝ) * (J ^ (p.ν₀ / 2)) ^ 2 < J ^ (0.001 : ℝ) →
      J ^ (p.ν₀ / 2) < J ^ (0.001 : ℝ) →
      Cb ≤ Cev → Cblk ≤ Cev →
      M9Event (walkMatrix c Λ) p Cpr Cemp J n j E 𝒢 Z a e Cev ε N H := by
  obtain ⟨c₀, Cb, J₀, hc₀, hcore⟩ := extra_clauses hEN hPC hCF hc0 hc12 hA0 hA
  refine ⟨c₀, Cb, J₀, hc₀, ?_⟩
  intro J hJ hJ1 Λ _ n hcube c hc hdeg M hM H hH hR1 p Cpr Cemp E η Cblk Cev ε' ε N a e 𝒢 Z g j hCpr hq0 hqMid hEA
    hη0 hηJ hZ hgrid hpb hcl ha hblk hεε hε12 hμ hX3 hν hCb hCblk
  have hS : (cplx (walkMatrix c Λ))ᵀ = cplx (walkMatrix c Λ) :=
    QD.Lib.Smooth.cplx_transpose (QD.Lib.Smooth.isWalk_walkMatrix c (fun x j => hc0.le.trans (hc x j)) hdeg)
  have hJ0 : 0 < J := one_pos.trans_le hJ1
  have hℓ0 : 0 < ellOf J := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hJ0 _)
  -- one input
  have hone : ∀ {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}, H'.IsHermitian → IsRangeOne H' →
      IsPositiveBranch H' (walkMatrix c Λ) (timeOf J) E g →
      (if j = 0 then M9BaseClauses (walkMatrix c Λ) p Cpr Cemp J n E 𝒢 a e Cev ε N H' g else
        M9FullClauses (walkMatrix c Λ) p Cpr Cemp J n E 𝒢 a e Cev ε N H' g) →
      ExtraBlock (walkMatrix c Λ) p Cpr J n E Cblk ε' N H' g →
      M9EventClauses (walkMatrix c Λ) p Cpr Cemp J n j E 𝒢 Z a e Cev ε N H' := by
    intro H' hH' hR1' hpb' hcl' hblk'
    obtain ⟨hG1, hG2, hN, -⟩ := realClauses_of_ite hcl'
    have hcells : ∀ Q ∈ 𝒢.parts, rmsDeviation Q g (mscBoundary E) ≤ max a 0 := fun Q hQ =>
      ((hG2 Q (𝒢.le hQ) (QD.Lib.GridBoxCells.isBoxWithSidesAtLeast_of_mem_parts hℓ0 hgrid hQ)).1).trans
        (le_max_left _ _)
    obtain ⟨gZ, hup, hX⟩ := hcore J hJ hcube hc hdeg hM hH' p 𝒢 Z hCpr hq0 hqMid hEA hη0 hηJ hZ hpb' hG1 hN
      (le_max_right _ _) (max_le ha hc₀.le) hcells hblk' hεε hε12 hμ hX3 hν hCb hCblk
    exact ⟨hH', hR1', g, hpb', hcl', gZ, hup, hX⟩
  refine ⟨hone hH hR1 hpb hcl hblk, ?_⟩
  rw [entrywiseConj_eq_transpose hH]
  exact hone hH.transpose (isRangeOne_transpose hR1) (isPositiveBranch_transpose hpb) (clauses_ite_transpose hS hcl)
    (extraBlock_transpose hS hblk)

end QD.M9EventClaim
