module

public import QD.Statements.M1.Continuation
public import QD.Statements.M1.M1RealChain
public import QD.Defs.M6.Profiles
public import QD.Proofs.M6DistanceClaim.ChainRun
public import QD.Proofs.M6DistanceClaim.RealRun
public import QD.Lib.Semicircle
public import QD.Lib.Box
public import QD.Lib.ConjStart

/-!
# `M6DistanceClaim`: the inputs Proposition 5.9 and Corollary 5.12 at the parameters of §10

The chain (C) of Proposition 5.9 at `z₁ = z = E + iη`, `z₂ = z̄` (whose semicircle value is `m̄`), clause (E) and
Corollary 5.12 at the real energy `E`, on the singleton grid; a cube of side `n ≥ 1` is a box, and the cube of side `0` is empty.
-/

public section

open scoped Matrix ComplexConjugate

namespace QD.M6DistanceClaim

/-- A cube is a box or empty. -/
lemma cube_box_or_empty {Λ : Finset (Fin 3 → ℤ)} {n : ℕ} (h : IsCubeOfSide Λ n) : IsBox Λ ∨ Λ = ∅ := by
  obtain ⟨a, rfl⟩ := h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · right
    ext z
    simp only [cube, QD.Lib.Box.mem_box_iff, Finset.notMem_empty, iff_false, not_forall, not_and, not_le]
    refine ⟨0, fun h => ?_⟩
    push_cast
    omega
  · left
    refine ⟨fun i => a i + 1, fun i => a i + n, fun i => ?_, rfl⟩
    have : (1 : ℤ) ≤ n := by exact_mod_cast hn
    simp only
    omega

/-- The chain (C) of Proposition 5.9 at `(z, z̄)` on the singleton grid. -/
lemma chain_inst (hCont : QD.Continuation.Stmt) {cstar a b' : ℝ} (hc : 0 < cstar) (hc' : cstar ≤ 1 / 12) (ha : -2 < a)
    (hab : a ≤ b') (hb : b' < 2) :
    ∃ R₀ C : ℝ, 0 < R₀ ∧ 0 < C ∧ ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ → ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) →
      (∀ x, cd.degree x ≤ 1 / 2) → ∀ E η : ℝ, E ∈ Set.Icc a b' → 0 ≤ η → η ≤ 1 →
      ChainProp (walkMatrix cd Λ) (cellAverage (M6.singletonGrid Λ)) (specGap ⟨E, η⟩ (conj ⟨E, η⟩))
        (vStarPair (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E)
          (conj (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E)))
        (fun t => walkKernel (walkMatrix cd Λ) t (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E)
          (conj (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E))) R₀ C := by
  obtain ⟨R₀, C, hR, hC, h⟩ := hCont.1 cstar hc hc' a b' ha hab hb
  refine ⟨R₀, C, hR, hC, fun Λ hΛ cd hcd hdeg E η hE hη0 hη1 => ?_⟩
  have h2 := ((h Λ hΛ cd hcd hdeg (M6.singletonGrid Λ)).1 E E η hE hE hη0 hη1).2
  dsimp only at h2
  rw [QD.Lib.ConjStart.lower_value_eq, QD.Lib.ConjStart.mk_neg_eq_conj] at h2
  exact h2

/-- Clause (E) of Proposition 5.9 at the real energy `E` on the singleton grid. -/
lemma e_inst (hCont : QD.Continuation.Stmt) {cstar : ℝ} (hc : 0 < cstar) (hc' : cstar ≤ 1 / 12)
    {Λ : Finset (Fin 3 → ℤ)} (hΛ : IsBox Λ) {cd : Cond} (hcd : ∀ x j, cstar ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2)
    {E : ℝ} (hE1 : -2 < E) (hE2 : E < 2) :
    EProp (walkMatrix cd Λ) (cellAverage (M6.singletonGrid Λ)) (vStarReal E : ℂ) := by
  intro s s' h0 hle hlt v X hv hX hW hU hr
  have h := hCont.2 cstar hc hc' Λ hΛ cd hcd hdeg (M6.singletonGrid Λ) E hE1 hE2 s s' h0 hle hlt v X hv hX hW hU hr
  dsimp only at h
  exact ⟨h.2.1, h.2.2.2.2⟩

/-- Corollary 5.12 at the real energy `E` on the singleton grid. -/
lemma real_inst (hRC : QD.M1RealChain.Stmt) {cstar : ℝ} (hc : 0 < cstar) (hc' : cstar ≤ 1 / 12) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ → ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) →
      (∀ x, cd.degree x ≤ 1 / 2) → ∀ E : ℝ, -2 < E → E < 2 →
      RealChainProp (walkMatrix cd Λ) (cellAverage (M6.singletonGrid Λ)) (vStarReal E : ℂ) c₀ C := by
  obtain ⟨c₀, C, hc₀, hC, h⟩ := hRC cstar hc hc'
  exact ⟨c₀, C, hc₀, hC, fun Λ hΛ cd hcd hdeg E hE1 hE2 => h Λ hΛ cd hcd hdeg (M6.singletonGrid Λ) E hE1 hE2⟩

end QD.M6DistanceClaim
