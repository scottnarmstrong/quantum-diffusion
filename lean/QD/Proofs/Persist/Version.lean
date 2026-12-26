module

public import QD.Defs.M2.Ito
public import QD.Defs.M2.ItoIntegral

/-!
# Persistence: the Itô form of the resolvent for the progressive versions

Proposition 8.11, Lemma 8.20. `QD.Persist.piece_ito` states the Itô form of the resolvent `G` of the input on a
piece, and progressive versions `H₀, g₀` equal to the input and the trace field at the live times; `QD.Persist.test_ito` takes the
form for the resolvent of the versions. They agree at every live time, and the live times before a live time are live.
-/

public section

open MeasureTheory
open scoped Matrix NNReal

namespace QD.Persist

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The Itô form of the resolvent passes to the resolvent of the progressive versions. -/
lemma form_of_version {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {S : Matrix Λ Λ ℝ} {a b : ℝ≥0}
    {σ : Ω → WithTop ℝ≥0} {G Gv NG : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (heq : ∀ᵐ ω ∂P, ∀ t, a ≤ t ∧ t ≤ b ∧ (t : WithTop ℝ≥0) ≤ σ ω → Gv t ω = G t ω)
    (hform : ∀ᵐ ω ∂P, ∀ t, a ≤ t ∧ t ≤ b ∧ (t : WithTop ℝ≥0) ≤ σ ω →
      IntervalIntegrable (fun s : ℝ => Matrix.of.symm (resolventDrift S s.toNNReal (G s.toNNReal ω))) volume a t ∧
      G t ω = G a ω + (NG t ω - NG a ω) +
        Matrix.of (timeIntegral (fun s => Matrix.of.symm (resolventDrift S s (G s ω))) a t)) :
    ∀ᵐ ω ∂P, ∀ t, a ≤ t ∧ t ≤ b ∧ (t : WithTop ℝ≥0) ≤ σ ω →
      IntervalIntegrable (fun s : ℝ => Matrix.of.symm (resolventDrift S s.toNNReal (Gv s.toNNReal ω))) volume a t ∧
      Gv t ω = Gv a ω + (NG t ω - NG a ω) +
        Matrix.of (timeIntegral (fun s => Matrix.of.symm (resolventDrift S s (Gv s ω))) a t) := by
  filter_upwards [heq, hform] with ω he hf t ht
  -- the times of `[a, t]` are live
  have hlive : ∀ s : ℝ, s ∈ Set.uIcc (a : ℝ) t → a ≤ s.toNNReal ∧ s.toNNReal ≤ b ∧ (s.toNNReal : WithTop ℝ≥0) ≤ σ ω := by
    intro s hs
    rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 ht.1)] at hs
    have hs0 : (0 : ℝ) ≤ s := a.2.trans hs.1
    have h1 : a ≤ s.toNNReal := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs0]; exact hs.1
    have h2 : s.toNNReal ≤ t := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs0]; exact hs.2
    exact ⟨h1, h2.trans ht.2.1, (WithTop.coe_le_coe.2 h2).trans ht.2.2⟩
  have hcongr : Set.EqOn (fun s : ℝ => Matrix.of.symm (resolventDrift S s.toNNReal (Gv s.toNNReal ω)))
      (fun s : ℝ => Matrix.of.symm (resolventDrift S s.toNNReal (G s.toNNReal ω))) (Set.uIcc (a : ℝ) t) := by
    intro s hs
    simp only [he _ (hlive s hs)]
  obtain ⟨hi, hG⟩ := hf t ht
  have hta : a ≤ a ∧ a ≤ b ∧ (a : WithTop ℝ≥0) ≤ σ ω :=
    ⟨le_rfl, ht.1.trans ht.2.1, (WithTop.coe_le_coe.2 ht.1).trans ht.2.2⟩
  refine ⟨hi.congr (hcongr.symm.mono Set.uIoc_subset_uIcc), ?_⟩
  have hti : timeIntegral (fun s => Matrix.of.symm (resolventDrift S s (Gv s ω))) a t =
      timeIntegral (fun s => Matrix.of.symm (resolventDrift S s (G s ω))) a t :=
    intervalIntegral.integral_congr hcongr
  rw [hti, he t ht, he a ⟨le_rfl, hta.2.1, hta.2.2⟩]
  exact hG

end QD.Persist
