module

public import QD.Statements.M12.M12Mass
public import QD.Statements.M12.M12Recovery
public import QD.Statements.M10.PCut
public import QD.Statements.M11.PHomog
public import QD.Statements.M12.PLimit
public import QD.Statements.P1.Onelength
public import QD.Statements.M12.PResponse
public import QD.Statements.M12.DMIdentifyClaim
public import QD.Statements.M12.M12rangeClaim
public import QD.Statements.Background.BrownianFamilyExists
public import QD.Statements.P1.Coefficients
public import QD.Lib.BulkInterval
public import QD.Proofs.Coefficients.Limit

/-!
# Proof of Proposition 3.6 (the limit of the coefficients)

Statement, proof Proposition 17.2 (joint with Proposition 17.2).

Map of the paper's proof:
* the ratio `B`: the prefix of Theorem 3.3 carried by Proposition 17.2, `M12rangeClaim`, `DMIdentifyClaim` is met at every
  large `B` by
  `QD.Lib.CoeffLimitTools.eventually_exists_admissible` (one admissible `p` with `p.B = B`, thresholds combined by max/min);
* `a_M, ρ_M`, the first estimate ((17.6), first line ), Hölder continuity and `IsCoeffLimit`:
  Proposition 17.2 (`QD.PLimit.Stmt`); the Hölder exponent is lowered to `min α 1` on the bounded interval;
* existence of `a_J` and the bound `C M^{-0.38}` at every length (§4.1): Proposition 3.5; passing to the limit
  `j → ∞` through `IsCoeffLimit` ("Passing to the limit also in (16.4)");
* `a_M` symmetric, `ρ_M ≥ 1/2 > 0`: limits of `a_J` symmetric and `ρ_J ≥ 1/2` (`M12rangeClaim`, `InCoeffRange`);
* the second assertion: `DMIdentifyClaim` (`AreLimitCoefficients` of every `IsCoeffLimit` pair).
Unused: Lemma 17.5, Lemma 17.4, Proposition 15.1, Proposition 16.1, Proposition 17.1, `BrownianFamilyExists` (their uses are
inside
the proofs of Proposition 17.2 and `DMIdentifyClaim`).
-/

public section

open MeasureTheory Filter Topology

namespace QD.Coefficients

/-- The interval `[a, b]` has diameter at most `max 1 (b - a)`. -/
lemma abs_sub_le_of_mem {a b s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) : |s - t| ≤ max 1 (b - a) :=
  (abs_sub_le_iff.2 ⟨by linarith only [hs.2, ht.1], by linarith only [hs.1, ht.2]⟩).trans (le_max_right _ _)

end QD.Coefficients

open QD.Lib.CoeffLimitTools in
/-- **Proposition 3.6** from its inputs. -/
theorem QD.Coefficients.proof : QD.M12Mass.Stmt → QD.M12Recovery.Stmt → QD.PCut.Stmt → QD.PHomog.Stmt → QD.PLimit.Stmt →
    QD.Onelength.Stmt → QD.PResponse.Stmt → QD.DMIdentifyClaim.Stmt → QD.M12rangeClaim.Stmt →
    QD.BrownianFamilyExists.Stmt → QD.Coefficients.Stmt := by
  intro _ _ _ _ hLim hOne _ hDM hRange _ μc cstar R hadm a b ha hab hb
  have hc0 : 0 < cstar := hadm.2.1
  have hc1 : cstar ≤ 1 / 12 := hadm.2.2.1
  obtain ⟨ν₁, γ₁, hν₁, hγ₁, Ce₁, q₁, m₁, hL⟩ := hLim cstar hc0 hc1 a b ha hab hb
  obtain ⟨-, ν₂, γ₂, hν₂, hγ₂, Ce₂, q₂, m₂, hR⟩ := hRange cstar hc0 hc1 a b ha hab hb
  obtain ⟨ν₃, γ₃, hν₃, hγ₃, Ce₃, q₃, m₃, hD⟩ := hDM cstar hc0 hc1 a b ha hab hb
  filter_upwards [hOne μc cstar R hadm a b ha hab hb,
    eventually_exists_admissible (min ν₁ (min ν₂ ν₃)) (min γ₁ (min γ₂ γ₃)) (lt_min hν₁ (lt_min hν₂ hν₃))
      (lt_min hγ₁ (lt_min hγ₂ hγ₃)) (fun x y z => max (Ce₁ x y z) (max (Ce₂ x y z) (Ce₃ x y z)))
      (fun x => max (q₁ x) (max (q₂ x) (q₃ x))) (fun x => max (m₁ x) (max (m₂ x) (m₃ x)))]
    with B hOB hP
  obtain ⟨p, rfl, hp, k₁, k₂, k₃, k₄, hpν, hpγ, Cemp, hCe, hq, hqm, hm⟩ := hP
  obtain ⟨c', C', M₀', -, hO, -⟩ := hOB
  obtain ⟨C, c, α, hc, hα, M₁, hM₁⟩ := (hL p hp k₁ k₂ k₃ k₄ (hpν.trans (min_le_left _ _))
    (hpγ.trans (min_le_left _ _)) Cemp ((le_max_left _ _).trans hCe) ((le_max_left _ _).trans hq) hqm
    ((le_max_left _ _).trans hm) μc R hadm).1
  obtain ⟨M₂, hM₂⟩ := hR p hp k₁ k₂ k₃ k₄ (hpν.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (hpγ.trans ((min_le_right _ _).trans (min_le_left _ _))) Cemp
    ((le_max_left _ _).trans ((le_max_right _ _).trans hCe)) ((le_max_left _ _).trans ((le_max_right _ _).trans hq)) hqm
    ((le_max_left _ _).trans ((le_max_right _ _).trans hm)) μc R hadm
  obtain ⟨M₃, hM₃⟩ := hD p hp k₁ k₂ k₃ k₄ (hpν.trans ((min_le_right _ _).trans (min_le_right _ _)))
    (hpγ.trans ((min_le_right _ _).trans (min_le_right _ _))) Cemp
    ((le_max_right _ _).trans ((le_max_right _ _).trans hCe)) ((le_max_right _ _).trans ((le_max_right _ _).trans hq)) hqm
    ((le_max_right _ _).trans ((le_max_right _ _).trans hm)) μc R hadm
  refine ⟨c, max C C', max (max (M₁ : ℝ) M₂) (max (M₃ : ℝ) M₀'), hc, fun M hM => ?_⟩
  have hM1 : M₁ ≤ M := by exact_mod_cast (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hM2 : M₂ ≤ M := by exact_mod_cast (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hM3 : M₃ ≤ M := by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have hM0 : M₀' ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans hM)
  obtain ⟨aM, ρM, hlim, -, hest, -, -, K, hK⟩ := hM₁ M hM1
  have hL1 : 1 ≤ max 1 (b - a) := le_max_left _ _
  obtain ⟨Ka, βa, hβa, hβa', hKa⟩ := holder_exponent_le_one hL1 (fun s hs t ht => abs_sub_le_of_mem hs ht) hα
    (F := fun s t => matOpNorm (aM s - aM t))
    fun s hs t ht => (le_add_of_nonneg_right (abs_nonneg _)).trans (hK s hs t ht)
  obtain ⟨Kρ, βρ, hβρ, hβρ', hKρ⟩ := holder_exponent_le_one hL1 (fun s hs t ht => abs_sub_le_of_mem hs ht) hα
    (F := fun s t => |ρM s - ρM t|)
    fun s hs t ht => (le_add_of_nonneg_left (norm_nonneg _)).trans (hK s hs t ht)
  refine ⟨aM, ρM, fun E hE => symm_pos_of_coeffLimit (hlim E hE) fun j sol hsol A hA => hM₂ M hM2 E hE j sol hsol A hA,
    ⟨Ka, βa, hβa, hβa', hKa⟩, ⟨Kρ, βρ, hβρ, hβρ', hKρ⟩, fun E hE j => ?_, fun Ā hĀ E hE => ?_,
    fun Ω _ P _ cf H hmap hcond Φ hΦ E hE => (hM₃ M hM3 E hE _ _ (hlim E hE) Ω P cf H hmap hcond Φ hΦ).1⟩
  · intro J sol hsol
    refine ⟨(hO M hM0 E hE j sol hsol).1, fun A hA => ?_⟩
    have h1 := (hest E hE j sol A hsol hA).1
    have h0 : 0 ≤ matOpNorm (diffusionMatrixOf (vStarReal E) (massJ (inputLaw μc) sol E (lengthJ M p.B j)) A -
        diffusionMatrixOf (vStarReal E) (ρM E) (aM E)) := norm_nonneg _
    have hJ : 0 ≤ lengthJ M p.B j ^ (-c) :=
      Real.rpow_nonneg (by rw [QD.Lib.BulkInterval.lengthJ_eq_exp]; positivity) _
    simp only [J]
    linarith only [h0, h1, mul_le_mul_of_nonneg_right (le_max_left C C') hJ]
  · refine bound_of_coeffLimit (hlim E hE) fun j sol hsol A hA => ?_
    exact ((hO M hM0 E hE j sol hsol).2.2 A hA Ā hĀ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg M) _))
