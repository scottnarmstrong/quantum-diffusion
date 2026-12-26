module

public import QD.Defs.M8.Stopping
public import QD.Lib.HeightLength
public import QD.Lib.PersistShared2

/-!
# Strict and non-strict tests (§13.2, §13.5)

Converting between the strict clauses of the stopping rule and the tests of Proposition 8.11. The strict tests imply the tests
with
factor `1`. The tests with a factor `θ < 1` and positive thresholds imply the strict tests ("the orbital tests hold with factor
`3/4`"). A bound `θ h² Im g_{s₀,y}` with `θ < 3^{-2q_*}/100` implies (8.11) strictly ("including that in (8.11)").
-/

@[expose] public section

open scoped Matrix

namespace QD.M8PersistClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `a ≤ θ c` with `θ < 1` and `c > 0` gives `a < c`. -/
lemma lt_of_le_factor {a c θ : ℝ} (hθ : θ < 1) (hc : 0 < c) (h : a ≤ θ * c) : a < c :=
  h.trans_lt ((mul_lt_iff_lt_one_left hc).2 hθ)

/-- The tests with a factor `θ < 1` and positive thresholds imply the strict tests. -/
theorem orbitalTestsStrictAt_of_factor {θ : ℝ} (hθ : θ < 1) {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ}
    {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {h b f : ℝ} {w : ℝ → ℝ} {qpol : ℕ}
    {𝒯 : Set ((ℕ → ℝ) × (Fin 3 → ℕ))} {𝒦 : Set (Finset (Fin 3 → ℤ))}
    (hw : ∀ x₀ ψ, M3.IsUnitVec ψ → 0 < w (M4.testU G₀ x₀ ψ))
    (hU : ∀ x₀ ψ, M3.IsUnitVec ψ → 0 < h ^ 2 * M4.testU G₀ x₀ ψ) (hb : 0 < b) (hf : 0 < f * h ^ 2)
    (H : M4.OrbitalTestsAt θ S g₀ G₀ G h b f w qpol 𝒯 𝒦) : M8.OrbitalTestsStrictAt S g₀ G₀ G h b f w qpol 𝒯 𝒦 := by
  intro G' hG'
  obtain ⟨h1, h2⟩ := H G' hG'
  exact ⟨fun x₀ ψ hψ => ⟨lt_of_le_factor hθ (hw x₀ ψ hψ) (h1 x₀ ψ hψ).1,
      fun p hp => lt_of_le_factor hθ (hU x₀ ψ hψ) ((h1 x₀ ψ hψ).2 p hp)⟩,
    fun p hp => ⟨fun x y => lt_of_le_factor hθ hb ((h2 p hp).1 x y),
      fun Λ' hΛ' => lt_of_le_factor hθ hf ((h2 p hp).2 Λ' hΛ')⟩⟩

/-- The tests with jumps with a factor `θ < 1` imply the strict tests, where `U(ψ) > 0` on unit vectors. -/
theorem jumpTestsStrict_of_factor {θ : ℝ} (hθ : θ < 1) {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ}
    {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {L η s : ℝ} {qpol qstar qmax : ℕ} (hL : 0 < L)
    (hh : 0 < heightLength (1 - s) η) (hU : ∀ x₀ ψ, M3.IsUnitVec ψ → 0 < M4.testU G₀ x₀ ψ)
    (H : M4.JumpTests θ S g₀ G₀ G L η s qpol qstar qmax) : M8.JumpTestsStrict S g₀ G₀ G L η s qpol qstar qmax := by
  refine orbitalTestsStrictAt_of_factor hθ (fun _ _ _ => ?_) (fun x₀ ψ hψ => by have := hU x₀ ψ hψ; positivity)
    ?_ ?_ H
  · unfold M4.wJump; positivity
  · unfold M4.bJump; positivity
  · unfold M4.fJump; positivity

/-- (8.11) strictly implies its non-strict form. -/
theorem jumpWeightedHyp_of_strict {S : Matrix Λ Λ ℝ} {L s η : ℝ} {qstar : ℕ} {g₀ : Λ → ℂ}
    {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (H : M8.JumpWeightedStrict S L s η qstar g₀ G) :
    M4.JumpWeightedHyp S L s η qstar g₀ G :=
  fun hr k hk1 hk2 y => (H hr k hk1 hk2 y).le

/-- `h² ≤ (h̃²)^{1-a/q} (h²)^{a/q}` for `a ≤ q`, `0 < h ≤ h̃`. -/
lemma sq_le_interp {h ht a q : ℝ} (hh : 0 < h) (hht : h ≤ ht) (haq : a ≤ q) (hq : 0 < q) :
    h ^ 2 ≤ (ht ^ 2) ^ (1 - a / q) * (h ^ 2) ^ (a / q) := by
  have h2 : 0 < h ^ 2 := by positivity
  have e : h ^ 2 = (h ^ 2) ^ (1 - a / q) * (h ^ 2) ^ (a / q) := by
    rw [← Real.rpow_add h2]; norm_num
  have hexp : 0 ≤ 1 - a / q := by rw [sub_nonneg, div_le_one hq]; exact haq
  calc h ^ 2 = (h ^ 2) ^ (1 - a / q) * (h ^ 2) ^ (a / q) := e
    _ ≤ (ht ^ 2) ^ (1 - a / q) * (h ^ 2) ^ (a / q) := by
      gcongr

/-- A bound `θ h² Im g_{s₀,y}` with `θ < 3^{-2q_*}/100` gives (8.11) strictly. -/
theorem jumpWeightedStrict_of_bound {S : Matrix Λ Λ ℝ} {L s η θ : ℝ} {qstar : ℕ} {g₀ : Λ → ℂ}
    {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hθ : θ < (3 : ℝ) ^ (-(2 * (qstar : ℝ))) / 100) (hτ : 0 < 1 - s)
    (hη : 0 ≤ η) (hg : ∀ y, 0 < (g₀ y).im)
    (H : ∀ k : Fin 3 → ℕ, 0 < multiIndexAbs k → multiIndexAbs k < qstar → ∀ y : Λ,
      ∑ x, M4.weightField S g₀ x * ((displacementMonomial k (x.1 - y.1) : ℝ) ^ 2 /
          M3.jumpDenominators L (heightLength (1 - s) 0) qstar (multiIndexAbs k) ^ 2) *
        (twoRes G Gᴴ x y + twoRes G Gᴴ y x).re ≤ θ * heightLength (1 - s) η ^ 2 * (g₀ y).im) :
    M8.JumpWeightedStrict S L s η qstar g₀ G := by
  intro _ k hk1 hk2 y
  refine (H k hk1 hk2 y).trans_lt ?_
  have hh : 0 < heightLength (1 - s) η := by unfold heightLength; exact Real.rpow_pos_of_pos (by linarith) _
  have hq : (0 : ℝ) < qstar := by exact_mod_cast (hk1.trans hk2)
  have hkq : (multiIndexAbs k : ℝ) ≤ qstar := by exact_mod_cast hk2.le
  have hint := sq_le_interp hh (QD.Lib.PersistShared2.heightLength_le_zero hτ hη) hkq hq
  have hc : 0 < (3 : ℝ) ^ (-(2 * (qstar : ℝ))) / 100 := by positivity
  have hgy := hg y
  have h2 : 0 < heightLength (1 - s) η ^ 2 * (g₀ y).im := by positivity
  calc θ * heightLength (1 - s) η ^ 2 * (g₀ y).im
      = θ * (heightLength (1 - s) η ^ 2 * (g₀ y).im) := by ring
    _ < (3 : ℝ) ^ (-(2 * (qstar : ℝ))) / 100 * (heightLength (1 - s) η ^ 2 * (g₀ y).im) :=
      mul_lt_mul_of_pos_right hθ h2
    _ ≤ _ := by
      rw [← mul_assoc]
      gcongr

end QD.M8PersistClaim
