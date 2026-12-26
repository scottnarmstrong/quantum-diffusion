module

public import QD.Proofs.PHomresp.Decay
public import QD.Statements.M11.PDecay

/-!
# Proposition 16.3: the decay of `ū` (Proposition 16.2, proof of Proposition 16.3)

"By Proposition 16.2, `ū` and its derivatives of order at most four are bounded by `P(1 + |x|)^{-10}`." Proposition 16.2
bounds the derivatives of every family of decaying solutions `U(a', ζ')`; the family equal to `ū` at `(a_J, ζ)` and to a chosen
solution elsewhere (`decayFamily`) gives the bound for `ū` itself (`ubar_decay`).
-/

@[expose] public section

namespace QD.PHomresp


open Classical in
/-- The family equal to `ū` at `(A, ζ)` and to a decaying solution elsewhere. -/
noncomputable def decayFamily (A : Matrix (Fin 3) (Fin 3) ℝ) (ζ : ℂ) (ρ : ℝ) (f ubar : EuclideanSpace ℝ (Fin 3) → ℂ) :
    Matrix (Fin 3) (Fin 3) ℝ → ℂ → EuclideanSpace ℝ (Fin 3) → ℂ := fun a' ζ' =>
  if a' = A ∧ ζ' = ζ then ubar else
    if h : ∃ u, IsDecayingSolution a' ρ ζ' f u then Classical.choose h else 0

/-- **The decay of `ū`.** -/
theorem ubar_decay (hdec : QD.PDecay.Stmt) : ∃ (Ck : ℝ) (Nk : ℕ), ∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (ρ K : ℝ),
    A.IsSymm → A.PosDef → 0 < ρ → ∀ f : EuclideanSpace ℝ (Fin 3) → ℂ, IsTestFunctionWithin K f → ∀ ζ : ℂ, 0 < ζ.re → ∀ ubar : EuclideanSpace ℝ (Fin 3) → ℂ,
      IsDecayingSolution A ρ ζ f ubar →
      ContDiff ℝ 4 ubar ∧
        DecayBound 4 (Ck * (1 + K + (1 + ‖ζ‖ + ζ.re⁻¹) + (ρ + ρ⁻¹) + (matOpNorm A + matOpNorm A⁻¹)) ^ Nk) ubar := by
  obtain ⟨Ck, Nk, h⟩ := hdec 0
  refine ⟨Ck, Nk, fun A ρ K hs hp hρ f hf ζ hζ ubar hu => ?_⟩
  obtain ⟨hex, hfam⟩ := h A ρ K hs hp hρ f hf
  set U := decayFamily A ζ ρ f ubar with hU
  have hUsol : ∀ (a' : Matrix (Fin 3) (Fin 3) ℝ) (ζ' : ℂ), a'.IsSymm → a'.PosDef → 0 < ζ'.re →
      IsDecayingSolution a' ρ ζ' f (U a' ζ') := by
    intro a' ζ' hs' hp' hζ'
    simp only [hU, decayFamily]
    split_ifs with h1 h2
    · obtain ⟨rfl, rfl⟩ := h1
      exact hu
    · exact Classical.choose_spec h2
    · exact absurd (((h a' ρ K hs' hp' hρ f hf).1 ζ' hζ').exists) h2
  have hUA : (fun y => iteratedDeriv 0 (fun ζ' => U A ζ' y) ζ) = ubar := by
    funext y
    simp [hU, decayFamily, iteratedDeriv_zero]
  obtain ⟨-, hb⟩ := hfam U hUsol
  obtain ⟨hcd, -, hbd⟩ := hb ζ hζ
  rw [hUA] at hcd hbd
  exact ⟨hcd, fun m hm y => (hbd m hm y).1⟩

end QD.PHomresp
