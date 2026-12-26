module

public import QD.Statements.M1.Continuation
public import QD.Statements.M1.M1Segment
public import QD.Statements.M1.M1ContinuationClaim
public import QD.Statements.M1.EnergyFormClaim
public import QD.Statements.Exist.ExistDampedMoment
public import QD.Statements.Exist.ExitStopping
public import QD.Statements.P1.MscEquationClaim
public import QD.Statements.M1.WalkScalarClaim
public import QD.Statements.M1.WardPairClaim
public import QD.Proofs.Continuation.Clauses
public import QD.Proofs.Continuation.Real
public import QD.Proofs.Continuation.Cell

/-!
# Proof of Proposition 5.9 (Continuation)

Opposite signs: the change of transforms and the segment estimate
(Lemma 5.10) give existence and the Lipschitz bound (Steps 1-3); equal signs: (5.9) (Step 4); chains by
(5.21) and the triangle inequality (Step 5). The real conjugate pair: (5.37) and the variational bound
.
-/

@[expose] public section

open scoped Matrix ENNReal ComplexOrder Matrix.Norms.L2Operator

namespace QD.Continuation

open QD.Lib QD.Lib.Walk

theorem proof : QD.M1Segment.Stmt → QD.M1ContinuationClaim.Stmt → QD.EnergyFormClaim.Stmt →
    QD.ExistDampedMoment.Stmt → QD.ExitStopping.Stmt → QD.MscEquationClaim.Stmt → QD.WalkScalarClaim.Stmt →
    QD.WardPairClaim.Stmt → QD.Continuation.Stmt := by
  intro hSeg hCont _ _ _ hMsc hWS _
  refine ⟨?_, ?_⟩
  · intro cstar hc0 hc12 a b ha hab hb
    obtain ⟨c, Cy, hc, hCy, -, hWS2⟩ := hWS a b ha hab hb
    obtain ⟨c₀, Cs, hc₀, hCs, hSeg'⟩ := hSeg cstar hc0 hc12 a b ha hab hb
    have hc1 : c ≤ 1 := by
      have h := (hWS2 a a 0 ⟨le_rfl, hab⟩ ⟨le_rfl, hab⟩ le_rfl zero_le_one true true 0 le_rfl zero_le_one).2.2.2 rfl
      have h0 : (((0 : ℝ) : ℂ) / walkLambda (if (0 : ℝ) < 0 then scStieltjes ⟨a, if true = true then 0 else -0⟩
          else if true = true then mscBoundary a else (starRingEnd ℂ) (mscBoundary a))
          (if (0 : ℝ) < 0 then scStieltjes ⟨a, if true = true then 0 else -0⟩
          else if true = true then mscBoundary a else (starRingEnd ℂ) (mscBoundary a))).re = 0 := by
        rw [Complex.ofReal_zero, zero_div, Complex.zero_re]
      linarith
    have hc4 : 0 < c ^ 4 := by positivity
    have hc2 : 0 < c ^ 2 := by positivity
    set R₀ := min (c ^ 4 / 4) (min (c ^ 2 * c₀ / 4) (c / 4)) with hR₀
    have hR0 : 0 < R₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have hR4 : R₀ ≤ c ^ 4 / 4 := min_le_left _ _
    have hRs : R₀ ≤ c / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have hRc : 4 * ((c ^ 2)⁻¹ * R₀) ≤ c₀ := by
      have h : R₀ ≤ c ^ 2 * c₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
      rw [← mul_assoc, mul_comm 4, mul_assoc, inv_mul_le_iff₀ hc2]
      linarith
    refine ⟨R₀, max (48 * bigB c Cs c₀ Cy ^ 4) (16 / c ^ 2), hR0,
      lt_of_lt_of_le (by positivity) (le_max_right _ _), ?_⟩
    intro Λ hΛ cf hcf hdeg 𝒢 S 𝒬
    have hcf0 : ∀ x j, 0 ≤ cf x j := fun x j => hc0.le.trans (hcf x j)
    obtain ⟨-, -, -, hSn, hP, hL, -⟩ := walkMatrix_facts hcf0 hdeg
    obtain ⟨hM1, -, hpres, hcomp⟩ := hCont cstar hc0 hc12 Λ hΛ cf hcf hdeg
    have hcomp' := fun s s' s'' X hU => (hcomp s s' s'' X hU).2
    refine ⟨?_, ?_⟩
    · intro E₁ E₂ η hE₁ hE₂ hη0 hη1 z₁ z₂ m₁ m₂ Δ vs ref d
      have hsc := fun t (ht0 : 0 ≤ t) (ht1 : t ≤ 1) =>
        (hWS2 E₁ E₂ η hE₁ hE₂ hη0 hη1 true false t ht0 ht1).2.2.1 rfl rfl
      obtain ⟨hvs, hlam, hre, -, -⟩ := hsc 0 le_rfl zero_le_one
      exact opp_clause (S := S) (𝒬 := 𝒬) (m₁ := m₁) (m₂ := m₂) (Δ := Δ) (vs := vs) hP hL hSn hc hc1 hCy.le
        hCs.le hc₀.le hvs hlam hre (fun t u ht0 ht1 hu0 hu1 => (hsc t ht0 ht1).2.2.2.2 u hu0 hu1) hR0.le hR4 hRc
        (le_max_left _ _)
        (fun s s' hs0 hs1 hss' hs'1 hpos =>
          (hSeg' Λ hΛ cf hcf hdeg E₁ E₂ η hE₁ hE₂ hη0 hη1 s s' hs0 hs1 hss' hs'1 hpos true).2.2.1)
        (fun s s' hs0 hs1 hss' hs'1 hpos =>
          (hSeg' Λ hΛ cf hcf hdeg E₁ E₂ η hE₁ hE₂ hη0 hη1 s s' hs0 hs1 hss' hs'1 hpos true).2.2.2)
        (fun s s' => hpres s s' Δ) hcomp'
    · intro E₁ E₂ η hE₁ hE₂ hη0 hη1 up z₁ z₂ m₁ m₂ ref
      have hw := fun t (ht0 : 0 ≤ t) (ht1 : t ≤ 1) => hWS2 E₁ E₂ η hE₁ hE₂ hη0 hη1 up up t ht0 ht1
      exact same_clause (S := S) (m₁ := m₁) (m₂ := m₂) hP hL hM1 hcomp' hc hc1 hη0
        ((hw 0 le_rfl zero_le_one).1 (by linarith)).1 (fun t ht0 ht1 => (hw t ht0 ht1).2.2.2 rfl) hRs
        (le_max_right _ _)
  · intro cstar hc0 _ Λ _ cf hcf hdeg 𝒢 E hE1 hE2 s s' _ hss' hs'1 v X hv hX S 𝒬 vs τ τ' vc Xc hward hN herr
      Y F ι
    have hvs : 0 < vStarReal E := (hMsc.2 E hE1 hE2).2.2.2
    have hτ : 0 < 1 - s := by linarith
    have hτ' : 0 < 1 - s' := by linarith
    have hcf0 : ∀ x j, 0 ≤ cf x j := fun x j => hc0.le.trans (hcf x j)
    obtain ⟨-, -, -, -, -, hL, -⟩ := walkMatrix_facts hcf0 hdeg
    have hTT : transformT (cellAverage 𝒢) (1 - s') 0 (vStarReal E : ℂ) (fun x => (v x : ℂ)) =
        transformT (cellAverage 𝒢) (1 - s) 0 (vStarReal E : ℂ) (fun x => (v x : ℂ)) := by
      rw [transformT_zero_eq 𝒢 hvs hτ', transformT_zero_eq 𝒢 hvs hτ]
    have h := real_estimate (walkMatrix_nonneg hcf0 hdeg) hL (isUnit_transformT_zero 𝒢 hvs hv hτ)
      (transformT_zero_real 𝒢 hvs hτ) hss' hs'1 hv hX hward hN herr
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
      (congrArg (fun T => relError (walkMatrix cf Λ) (1 - s') T
        (continuation (walkMatrix cf Λ) (s' - s) (cplx X))) hTT).trans_le h.2.2.2.2⟩

end QD.Continuation
