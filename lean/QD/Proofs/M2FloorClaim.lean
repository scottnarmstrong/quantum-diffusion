module

public import QD.Statements.M2.M2FloorClaim
public import QD.Lib.EnergyForm

/-!
# Proof of `M2FloorClaim`: the energy floor and its kernel

The kernel of a form with a floor lies in the kernel of `1 - S`, which consists of the constants. The energy `ℰ_{τ,a}` is the
functional calculus of `1 - S`, so its floor is a scalar inequality.
-/

public section

open scoped Matrix ComplexOrder

open QD.Lib.EnergyForm

namespace QD.M2FloorClaim

/-- **Claim `M2FloorClaim`**. -/
theorem proof : QD.M2FloorClaim.Stmt := by
  intro cstar hc0 _ n Λ hΛ c hc hdeg
  have hnn : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  obtain ⟨-, -, -, -, -, hL, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hnn hdeg
  change (1 - cplx (walkMatrix c Λ)).PosSemidef at hL
  have hS : (walkMatrix c Λ).IsSymm := Matrix.IsSymm.ext fun x y => QD.Lib.Walk.walkMatrix_symm y x
  refine ⟨fun ℰ r c₁ hr hc₁ hfl => ?_, fun τ a r hτ ha hr hrτ => ?_⟩
  · have hker : ∀ f : Λ → ℂ, ℰ *ᵥ f = 0 → ∃ z : ℂ, f = z • fun _ => 1 := by
      intro f hf
      rcases Λ.eq_empty_or_nonempty with he | hne
      · have : IsEmpty Λ := ⟨fun x => by simpa [he] using x.2⟩
        exact ⟨0, Subsingleton.elim _ _⟩
      obtain ⟨b, rfl⟩ := hΛ
      have hbox : IsBox (cube b n) := by
        obtain ⟨x, hx⟩ := hne
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hx
        exact ⟨_, _, h1.trans h2, rfl⟩
      exact (walk_ker_iff hc0 hbox hc hdeg f).1 (mulVec_eq_zero_of_floor hL hr hc₁ hfl f hf)
    refine ⟨fun f hf => ?_, fun h1 Z hZ => ?_⟩
    · obtain ⟨z, rfl⟩ := hker f hf
      exact ⟨z, funext fun _ => by simp⟩
    have hZ' : relNorm ℰ Z < ⊤ := lt_top_iff_ne_top.2 hZ
    constructor
    · exact dotProduct_star_self_eq_zero.1 (dot_eq_zero_of_relNorm_lt_top hZ' (Or.inr h1))
    · have h : star (fun _ : Λ => (1 : ℂ)) = fun _ => 1 := by
        funext x
        simp
      funext x
      have h2 := dot_eq_zero_of_relNorm_lt_top hZ' (f := fun _ => 1) (w := Pi.single x 1) (Or.inl h1)
      rw [h, Matrix.dotProduct_mulVec, dotProduct_single, mul_one] at h2
      exact h2
  · have hat : 0 < a + τ := by linarith
    have hE : energyForm (walkMatrix c Λ) τ a =
        cfc (fun x : ℝ => (x + a) / (x + (a + τ))) (1 - cplx (walkMatrix c Λ)) :=
      (isUnit_add_and_eq_cfc hL a hat).2
    rw [hE]
    exact isEnergyFloor_cfc hS hL hτ ha hr hrτ

end QD.M2FloorClaim
