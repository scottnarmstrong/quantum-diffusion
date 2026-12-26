module

public import QD.Statements.M2.M2HermitianLawClaim
public import QD.Statements.Background.BrownianFamilyExists
public import QD.Lib.CubeLaw
public import QD.Lib.RangeOne
public import QD.Lib.Walk

/-!
# The law of `H^Λ_s` (§6.1)

Each real coordinate of an entry of `H^Λ_s` on or above the diagonal is read from one Brownian direction `ι`: it is
`√(σ²_ι) W_ι(s)`, where `σ²_ι` is `S_{xx}/M` on the diagonal and `S_{xy}/(2M)` off it. Independence and the Gaussian laws are
those of the values `W_ι(s)`. The input `QD.BrownianFamilyExists.Stmt` is not used: the family is a hypothesis of the claim.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace QD.M2HermitianLawClaim

open QD.Lib.CubeLaw QD.Lib.ConjDirection QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The variance of the real coordinate which the direction `ι` fills. -/
noncomputable def dirVar (S : Matrix Λ Λ ℝ) : CubeDirection Λ M → ℝ
  | .inl (x, _) => S x x / M
  | .inr (.inl (p, _)) => S p.1.1 p.1.1 / (2 * M)
  | .inr (.inr (b, _, _, _)) => S b.1.1 b.upper / (2 * M)

lemma dirVar_nonneg {S : Matrix Λ Λ ℝ} (hS : ∀ x y, 0 ≤ S x y) (ι : CubeDirection Λ M) : 0 ≤ dirVar S ι := by
  rcases ι with ⟨x, a⟩ | ⟨p, im⟩ | ⟨b, a, a', im⟩ <;> exact div_nonneg (hS _ _) (by positivity)

/-- The entry of `V_ι` at its own pair of orbitals. -/
lemma direction_dirPair (S : Matrix Λ Λ ℝ) (ι : CubeDirection Λ M) :
    direction S ι (dirPair ι).1 (dirPair ι).2 =
      ((√(dirVar S ι) : ℝ) : ℂ) * if isImag ι then Complex.I else 1 := by
  rcases ι with ⟨x, a⟩ | ⟨⟨⟨x, a, b⟩, hab⟩, im⟩ | ⟨β, a, a', im⟩
  · simp [direction, dirPair, dirVar, isImag]
  · have h : ¬ (((x, a) : Λ × Fin M) = (x, b) ∧ ((x, b) : Λ × Fin M) = (x, a)) := fun h =>
      hab.ne (congrArg Prod.snd h.1)
    simp only [direction, hermPair, dirPair, dirVar, isImag, and_self, ite_true]
    exact (congrArg (HAdd.hAdd _) (ite_eq_right h)).trans (add_zero _)
  · have h : ¬ (((β.1.1, a) : Λ × Fin M) = (β.upper, a') ∧ ((β.upper, a') : Λ × Fin M) = (β.1.1, a)) := fun h =>
      (QD.Lib.BondEndpoints.adj_upper β).ne (congrArg Prod.fst h.1)
    simp only [direction, hermPair, dirPair, dirVar, isImag, and_self, ite_true]
    exact (congrArg (HAdd.hAdd _) (ite_eq_right h)).trans (add_zero _)

/-- A nonzero entry of `V_κ` is at its pair of orbitals or at the transposed pair. -/
lemma dirPair_of_direction_ne_zero (S : Matrix Λ Λ ℝ) (κ : CubeDirection Λ M) (r t : Λ × Fin M)
    (h : direction S κ r t ≠ 0) : dirPair κ = (r, t) ∨ dirPair κ = (t, r) := by
  rcases κ with ⟨x, a⟩ | ⟨p, im⟩ | ⟨β, a, a', im⟩
  · simp only [direction, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
    exact Or.inl (by rw [h.1.1, h.1.2]; rfl)
  all_goals
    rcases QD.Lib.MatrixNorms.hermPair_ne_zero h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (by rw [h1, h2]; rfl)
    · exact Or.inr (by rw [h1, h2]; rfl)

/-- The real coordinate of the input at the entry of `ι` reads the coefficient of `ι` only. -/
lemma coordinate_input (S : Matrix Λ Λ ℝ) (v : CubeDirection Λ M → ℝ) (ι : CubeDirection Λ M) :
    (if isImag ι then (input S v (dirPair ι).1 (dirPair ι).2).im else (input S v (dirPair ι).1 (dirPair ι).2).re) =
      √(dirVar S ι) * v ι := by
  set L : ℂ →ₗ[ℝ] ℝ := if isImag ι then Complex.imLm else Complex.reLm with hL
  have hLz : ∀ z : ℂ, (if isImag ι then z.im else z.re) = L z := fun z => by
    rw [hL]
    split_ifs <;> rfl
  have hsmul : ∀ (a : ℝ) (z : ℂ), L ((a : ℂ) * z) = a * L z := fun a z => by
    rw [← Complex.real_smul, map_smul, smul_eq_mul]
  rw [hLz, input, Matrix.sum_apply, map_sum, Finset.sum_eq_single ι]
  · rw [Matrix.smul_apply, smul_eq_mul, hsmul, direction_dirPair, hsmul, mul_comm]
    congr 1
    rw [← hLz]
    cases isImag ι <;> simp
  · intro κ _ hκ
    rw [Matrix.smul_apply, smul_eq_mul, hsmul]
    by_cases h0 : direction S κ (dirPair ι).1 (dirPair ι).2 = 0
    · rw [h0, map_zero, mul_zero]
    have hp : dirPair κ = dirPair ι := by
      rcases dirPair_of_direction_ne_zero S κ _ _ h0 with h | h
      · exact h
      · have hd := dir_swap (ι := κ) (κ := ι) h
        exact h.trans (Prod.ext hd.symm hd)
    have hflag : isImag κ ≠ isImag ι := fun h => hκ (dir_ext hp h)
    rw [← hp, direction_dirPair, hsmul, ← hLz]
    revert hflag
    cases isImag κ <;> cases isImag ι <;> simp
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **The law of `H^Λ_s`** (§6.1). -/
theorem proof : QD.BrownianFamilyExists.Stmt → QD.M2HermitianLawClaim.Stmt := by
  intro _ cstar hcs _ n Λ _ c hc hdeg M _ Ω mΩ P ℱ W hW s S H coord var
  obtain ⟨-, hB, hi, hm, -⟩ := hW
  have hS : ∀ x y, 0 ≤ S x y :=
    QD.Lib.Walk.walkMatrix_nonneg (fun x j => hcs.le.trans (hc x j)) hdeg
  have hcoord : ∀ ι, coord ι = (fun a => √(dirVar S ι) * a) ∘ W ι.toLattice s := by
    intro ι
    funext ω
    refine Eq.trans ?_ (coordinate_input S (coords W s ω) ι)
    rcases ι with ⟨x, a⟩ | ⟨p, im⟩ | ⟨b, a, a', im⟩
    · rfl
    · cases im <;> rfl
    · cases im <;> rfl
  refine ⟨fun ω => isHermitian_input S (coords W s ω), ?_, fun ι => ?_, fun ω p q hpq hnn => ?_⟩
  · rw [funext hcoord]
    exact (hi.precomp QD.Lib.toLattice_injective).comp (fun ι (f : ℝ≥0 → ℝ) => √(dirVar S ι) * f s)
      fun ι => (measurable_pi_apply s).const_mul _
  · rw [hcoord, ← Measure.map_map (measurable_const_mul _) ((hm _ s).mono (ℱ.le s) le_rfl),
      ((hB ι.toLattice).toIsPreBrownianReal.hasLaw_eval s).map_eq, gaussianReal_map_const_mul, mul_zero]
    congr 1
    refine NNReal.eq ?_
    have hv : ∀ a d : ℝ, 0 ≤ a → 0 ≤ d → a / d = dirVar S ι → var ι = Real.toNNReal (s * a / d) →
        √(dirVar S ι) ^ 2 * (s : ℝ) = var ι := fun a d ha hd e e' => by
      rw [Real.sq_sqrt (dirVar_nonneg hS ι), e', Real.coe_toNNReal _ (by positivity), ← e]
      ring
    rcases ι with ⟨x, a⟩ | ⟨p, im⟩ | ⟨b, a, a', im⟩
    · exact hv (S x x) M (hS _ _) (by positivity) rfl rfl
    · exact hv (S p.1.1 p.1.1) (2 * M) (hS _ _) (by positivity) rfl rfl
    · exact hv (S b.1.1 b.upper) (2 * M) (hS _ _) (by positivity) rfl rfl
  · exact congrFun (congrFun (QD.Lib.RangeOne.isRangeOne_sum_direction S (coords W s ω) p.1 q.1 hpq hnn) p.2) q.2

end QD.M2HermitianLawClaim
