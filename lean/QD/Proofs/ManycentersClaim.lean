module

public import QD.Statements.M10.ManycentersClaim
public import QD.Statements.M10.PBoundary
public import QD.Lib.AdmissibleLength

/-!
# Claim `ManycentersClaim` (§15.3): many prescribed centers in Proposition 15.2

Proposition 15.2 is already uniform over the center, so the claim is its application with the exponent `D + |k|` (larger than
`D + k`
and positive for every real `k`) followed by a union bound over the list.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace QD.ManycentersClaim

/-- Union bound for the failure of an event at some point of a finite list. -/
private lemma measure_not_forall_le {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Finset ι)
    (Q : ι → Ω → Prop) (c : ℝ≥0∞) (h : ∀ x, P {ω | ¬ Q x ω} ≤ c) :
    P {ω | ¬ ∀ x ∈ X, Q x ω} ≤ X.card * c := by
  have hsub : {ω | ¬ ∀ x ∈ X, Q x ω} ⊆ ⋃ x ∈ X, {ω | ¬ Q x ω} := by
    intro ω hω
    by_contra hc
    exact hω fun x hx => by_contra fun hQ => hc (Set.mem_biUnion hx hQ)
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ fun x _ => h x).trans_eq ?_
  exact nsmul_eq_mul _ _

/-- The arithmetic of the union bound: at most `J^k` terms of size `J^{-(D+|k|)}` sum to at most `J^{-D}`. -/
private lemma natCast_mul_ofReal_le {N : ℕ} {J k D C : ℝ} (hJ : 1 ≤ J) (hN : (N : ℝ) ≤ J ^ k) :
    (N : ℝ≥0∞) * ENNReal.ofReal (C * J ^ (-(D + |k|))) ≤ ENNReal.ofReal (max C 0 * J ^ (-D)) := by
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  have hpow : (N : ℝ) * J ^ (-(D + |k|)) ≤ J ^ (-D) := by
    calc (N : ℝ) * J ^ (-(D + |k|)) ≤ J ^ |k| * J ^ (-(D + |k|)) := by
          gcongr
          exact hN.trans (Real.rpow_le_rpow_of_exponent_le hJ (le_abs_self k))
      _ = J ^ (-D) := by
          rw [← Real.rpow_add hJ0]
          congr 1
          ring
  have hle : ENNReal.ofReal (C * J ^ (-(D + |k|))) ≤ ENNReal.ofReal (max C 0 * J ^ (-(D + |k|))) := by
    gcongr
    exact le_max_left _ _
  refine (mul_le_mul_right hle _).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_left_comm]
  gcongr

theorem proof : QD.PBoundary.Stmt → QD.ManycentersClaim.Stmt := by
  intro hPB cstar hcstar hcstar' a a' b' b ha haa' hab' hbb' hb
  obtain ⟨ν₀max, γ₂max, hν, hγ, Cemp₀, qStar₀, m₀, hp⟩ :=
    hPB cstar hcstar hcstar' a a' b' b ha haa' hab' hbb' hb
  refine ⟨ν₀max, γ₂max, hν, hγ, Cemp₀, qStar₀, m₀, ?_⟩
  intro p hadm hqs hm hq₀ hqm hνle hγle Cemp hCemp hqCemp hqm' hmq ν₀ B
  obtain ⟨C, Ccut, ccut, hCcut, hccut, hD'⟩ :=
    hp p hadm hqs hm hq₀ hqm hνle hγle Cemp hCemp hqCemp hqm' hmq
  refine ⟨C, Ccut, ccut, hCcut, hccut, fun k D hD => ?_⟩
  obtain ⟨M₀, CD, Cb, hM⟩ := hD' (D + |k|) (add_pos_of_pos_of_nonneg hD (abs_nonneg k))
  refine ⟨M₀, max CD 0, Cb, ?_⟩
  intro M hMM cf hcf hdeg Ω mΩ P ℱ W hW j X J hX H blk n bn G
  refine (measure_not_forall_le P X _ _ fun x => hM M hMM cf hcf hdeg Ω mΩ P ℱ W hW j x).trans ?_
  exact natCast_mul_ofReal_le (QD.Lib.AdmissibleLength.one_le_lengthJ hadm M j) hX

end QD.ManycentersClaim
