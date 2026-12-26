module

public import QD.Statements.P1.MscEquationClaim
public import QD.Proofs.WardPairClaim.Core
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Proof of the text claim `WardPairClaim`

§5.4. The data part is the resolvent identity (`QD.WardPairClaim.data_pair`). The reference part
uses `λ = 1 + Δ/v_*` (`QD.WardPairClaim.reference_pair`), which needs the semicircle equation `m² + z m + 1 = 0` at the two
parameters: in the upper half-plane it is `MscEquationClaim`, on the real axis its limit, and at the lower parameter its
conjugate.
-/

public section

open Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace QD.WardPairClaim

/-- The semicircle law is a measure on the real line, so its Stieltjes transform takes conjugate values at conjugate points. -/
theorem scStieltjes_conj_apply (z : ℂ) : scStieltjes (conj z) = conj (scStieltjes z) := by
  rw [scStieltjes, scStieltjes, ← integral_conj]
  simp only [map_inv₀, map_sub, Complex.conj_ofReal]

/-- The value `msc(E + iη)`, read at `η = 0` as `msc(E + i0)`, solves the semicircle equation and has positive imaginary part. -/
theorem semicircle_upper (hmsc : QD.MscEquationClaim.Stmt) {E η : ℝ} (hE : -2 < E) (hE' : E < 2) (hη : 0 ≤ η) :
    let z : ℂ := ⟨E, η⟩
    let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
    m * m + z * m + 1 = 0 ∧ 0 < m.im := by
  intro z m
  have heq : ∀ w : ℂ, 0 < w.im → scStieltjes w * scStieltjes w + w * scStieltjes w + 1 = 0 := by
    intro w hw
    obtain ⟨h, him⟩ := hmsc.1 w hw
    have h0 : scStieltjes w ≠ 0 := by
      intro h0
      rw [h0] at him
      simp at him
    have h' := congrArg (· * scStieltjes w) h
    simp only [add_mul, inv_mul_cancel₀ h0] at h'
    linear_combination h'
  by_cases h : 0 < η
  · simp only [m, ite_eq_left h]
    exact ⟨heq z h, (hmsc.1 z h).2⟩
  · have hz : z = (E : ℂ) := Complex.ext rfl (le_antisymm (not_lt.mp h) hη)
    simp only [m, ite_eq_right h, hz]
    obtain ⟨hlim, -, -, hpos⟩ := hmsc.2 E hE hE'
    refine ⟨?_, hpos⟩
    have hpar : Tendsto (fun t : ℝ => (E : ℂ) + (t : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 (E : ℂ)) := by
      have hc : Continuous fun t : ℝ => (E : ℂ) + (t : ℂ) * Complex.I := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hF := ((hlim.mul hlim).add (hpar.mul hlim)).add_const 1
    refine tendsto_nhds_unique hF (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (heq _ (by simpa using ht)).symm

/-- `X(Δ𝟙 + τSv) = Xᵗ(Δ𝟙 + τSv) = v` for the data, and the reference pair `(v_*𝟙, K_s)`. -/
theorem proof : QD.MscEquationClaim.Stmt → QD.WardPairClaim.Stmt := by
  intro hmsc cstar hcstar _ Λ _ c hc hdeg s hs0 hs1 S τ
  refine ⟨fun M _ H' _ z₁ z₂ g₁ g₂ h₁ h₂ => data_pair h₁ h₂, ?_⟩
  intro E₁ E₂ η hE₁ hE₁' hE₂ hE₂' hη _ z₁ z₂ m₁ m₂ Δ vs hpos
  obtain ⟨heq₁, him₁⟩ := semicircle_upper hmsc hE₁ hE₁' hη
  have hlow : m₂ * m₂ + z₂ * m₂ + 1 = 0 ∧ m₂.im < 0 := by
    have hz : z₂ = conj (⟨E₂, η⟩ : ℂ) := rfl
    have hm : m₂ = conj (if 0 < η then scStieltjes ⟨E₂, η⟩ else mscBoundary E₂) := by
      by_cases h : 0 < η
      · simp only [m₂, ite_eq_left h]
        exact (congrArg scStieltjes hz).trans (scStieltjes_conj_apply _)
      · simp only [m₂, ite_eq_right h]
    obtain ⟨he, hp⟩ := semicircle_upper hmsc hE₂ hE₂' hη
    refine ⟨?_, ?_⟩
    · have h := congrArg conj he
      simpa only [map_add, map_mul, map_one, map_zero, ← hm, ← hz] using h
    · rw [hm, Complex.conj_im]
      exact neg_lt_zero.mpr hp
  exact reference_pair (fun x j => hcstar.le.trans (hc x j)) hdeg hs0 hs1 heq₁ him₁ hη hlow.1 hlow.2 (neg_nonpos.mpr hη) hpos

end QD.WardPairClaim
