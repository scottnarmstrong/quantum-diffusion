module

public import QD.Proofs.Propagation.StandingFacts

/-!
# Proposition 11.1, Step 3: the event of the path norms

Source: ("including (11.7) on the event of Lemma 11.2") and
Lemma 11.2 ("The two norms in (11.7) stay below `R²/2` outside an event of conditional
probability at most `Cn³exp(-cMJ²R⁴)`"). The event of the lemma at an upper parameter `z` (`normEvent`) concerns the paths
whose start has the branch at `z` with the crude bounds; the initial estimate gives both (`init_branch_crude`). Off the
event, at a path with a good start, the two norms are below `R²/2` on `[s_J, s_fin]` (`pathNorm_of_notMem`).
-/

@[expose] public section

open scoped Matrix NNReal

namespace QD.Propagation

variable {M : ℕ} {Λ : Finset (Fin 3 → ℤ)} {Ω : Type}

/-- The event of Lemma 11.2 for the path norms at the parameter `z`. -/
def normEvent (S : Matrix Λ Λ ℝ) (Cpr : ℝ) (q₀ : ℕ) (J R : ℝ) (sJ sF : ℝ≥0)
    (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (z : ℂ) : Set Ω :=
  {ω | (∃ g : Λ → ℂ, M4.IsStabilityBranch (H' sJ ω) S sJ z g ∧
      CrudeBoundsCore Cpr q₀ J R (H' sJ ω) (shiftedResolvent (H' sJ ω) S sJ z g)) ∧
    ∃ s : ℝ≥0, sJ ≤ s ∧ s ≤ sF ∧
      (R ^ 2 / 2 ≤ matOpNorm (H' s ω) ∨ R ^ 2 / 2 ≤ matOpNorm (H' s ω - ∑ x, siteProj M x * H' s ω * siteProj M x))}

/-- **The initial estimate gives the branch with the crude bounds** at every parameter. -/
lemma init_branch_crude {B : Base} {c : Cond} {n : ℕ} {J ν₀ η : ℝ} {U : List ℂ} {𝒢 : Finpartition Λ} {sJ sF : ℝ≥0}
    (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) {q₀ : ℕ} {μ : ℝ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hI : initAt (walkMatrix c Λ) B.Cpr ν₀ B.Cemp q₀ J μ 𝒢 η U H) :
    ∀ z ∈ U, ∃ g : Λ → ℂ, M4.IsStabilityBranch H (walkMatrix c Λ) sJ z g ∧
      CrudeBoundsCore B.Cpr q₀ J (J ^ ν₀) H (shiftedResolvent H (walkMatrix c Λ) sJ z g) := by
  intro z hz
  rw [hst.timeJ]
  unfold initAt at hI
  split_ifs at hI with h0
  · obtain ⟨E, rfl, -, -, g, hg, hcr, -⟩ := hI
    rw [List.mem_singleton] at hz
    subst hz
    exact ⟨g, Or.inr ⟨by simp, by simpa using hg⟩, hcr⟩
  · obtain ⟨-, -, gU, hU, hcr, -⟩ := hI
    exact ⟨gU z, Or.inl (hU z hz), hcr z hz⟩

/-- **Off the event, the path norms are below `R²/2`.** -/
lemma pathNorm_of_notMem {S : Matrix Λ Λ ℝ} {Cpr : ℝ} {q₀ : ℕ} {J R : ℝ} {sJ sF : ℝ≥0}
    {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {z : ℂ} {ω : Ω}
    (hω : ω ∉ normEvent S Cpr q₀ J R sJ sF H' z)
    (hg : ∃ g : Λ → ℂ, M4.IsStabilityBranch (H' sJ ω) S sJ z g ∧
      CrudeBoundsCore Cpr q₀ J R (H' sJ ω) (shiftedResolvent (H' sJ ω) S sJ z g)) :
    ∀ t : ℝ≥0, sJ ≤ t → t ≤ sF →
      matOpNorm (H' t ω) ≤ R ^ 2 / 2 ∧ matOpNorm (H' t ω - ∑ x, siteProj M x * H' t ω * siteProj M x) ≤ R ^ 2 / 2 := by
  intro t h1 h2
  by_contra hne
  refine hω ⟨hg, t, h1, h2, ?_⟩
  rcases not_and_or.1 hne with h | h
  · exact Or.inl (le_of_lt (not_le.1 h))
  · exact Or.inr (le_of_lt (not_le.1 h))

end QD.Propagation
