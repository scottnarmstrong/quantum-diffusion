module

public import QD.Defs.M11.Response
public import QD.Lib.Cplx

/-!
# Claim `WeakClaim`: testing, uniqueness and the weak equation (§16.3)

Given the minimizing split `u ↦ L u` of the form `⟨p', Bp⟩ = p'^* H p` on the pairs `p = (v, w)` with `v + Jw = u`, which pairs
with any split of `u'` to `τ u'^* 𝒞_s u`: the minimizing split is what testing with `u' = 0` gives, it is unique and linear,
and the weak equation at it, tested with all pairs, is the cube equation.
-/

public section

open scoped Matrix

namespace QD.WeakClaim

open QD.Lib.Cplx

variable {Λ : Finset Site} {P : Type*}

/-- The conclusions of the claim from the minimizing split `L`. -/
theorem of_minSplit {J τ : ℝ} (H : Matrix (Λ ⊕ Λ) (Λ ⊕ Λ) ℝ) (L : Matrix (Λ ⊕ Λ) Λ ℝ)
    {Cs T : Matrix Λ Λ ℂ} (pOf : (Λ → ℂ) → (Λ → ℂ) → P) (Bc : P → P → ℂ)
    (hBc : ∀ v' w' v w, Bc (pOf v' w') (pOf v w) = star (Sum.elim v' w') ⬝ᵥ (cplx H *ᵥ Sum.elim v w)) :
    let Ec : (Λ ⊕ Λ → ℂ) → (Λ → ℂ) := fun x => x ∘ Sum.inl + (J : ℂ) • (x ∘ Sum.inr)
    let IsSplit : (Λ → ℂ) → (Λ → ℂ) × (Λ → ℂ) → Prop := fun u vw => vw.1 + (J : ℂ) • vw.2 = u
    let IsMinSplit : (Λ → ℂ) → (Λ → ℂ) × (Λ → ℂ) → Prop := fun u vw =>
      IsSplit u vw ∧ ∀ vw' : (Λ → ℂ) × (Λ → ℂ), IsSplit u vw' →
        (Bc (pOf vw.1 vw.2) (pOf vw.1 vw.2)).re ≤ (Bc (pOf vw'.1 vw'.2) (pOf vw'.1 vw'.2)).re
    (∀ u, Ec (cplx L *ᵥ u) = u) →
    (∀ x, (∀ x', Ec x' = 0 → star x' ⬝ᵥ (cplx H *ᵥ x) = 0) ↔ x = cplx L *ᵥ Ec x) →
    (∀ x, (∀ x', Ec x' = Ec x → (star x ⬝ᵥ (cplx H *ᵥ x)).re ≤ (star x' ⬝ᵥ (cplx H *ᵥ x')).re) ↔
      x = cplx L *ᵥ Ec x) →
    (∀ u x', star x' ⬝ᵥ (cplx H *ᵥ (cplx L *ᵥ u)) = (τ : ℂ) * (star (Ec x') ⬝ᵥ (Cs *ᵥ u))) →
    (∀ (u : Λ → ℂ) (vw : (Λ → ℂ) × (Λ → ℂ)), IsSplit u vw →
      (IsMinSplit u vw ↔ ∀ vw' : (Λ → ℂ) × (Λ → ℂ), IsSplit 0 vw' → Bc (pOf vw'.1 vw'.2) (pOf vw.1 vw.2) = 0)) ∧
    (∃ Lm : (Λ → ℂ) →ₗ[ℂ] (Λ → ℂ) × (Λ → ℂ), ∀ u : Λ → ℂ,
      IsMinSplit u (Lm u) ∧ ∀ vw : (Λ → ℂ) × (Λ → ℂ), IsMinSplit u vw → vw = Lm u) ∧
    ∀ (r : ℝ), 0 < r → ∀ (ζ : ℂ) (f : EuclideanSpace ℝ (Fin 3) → ℂ) (u : Λ → ℂ) (vw : (Λ → ℂ) × (Λ → ℂ)),
      IsMinSplit u vw →
      ((∀ vw' : (Λ → ℂ) × (Λ → ℂ),
          let u' := vw'.1 + (J : ℂ) • vw'.2
          ((r ^ 2 * r ^ (-3 : ℤ) : ℝ) : ℂ) * Bc (pOf vw'.1 vw'.2) (pOf vw.1 vw.2) +
              ζ * scaledInner r u' (fun x => transposeSum T x * u x) =
            scaledInner r u' (cubeSource T r f)) ↔
        IsCubeResponse r τ Cs T ζ f u) := by
  intro Ec IsSplit IsMinSplit hEL htest hmin hpair
  -- the minimizing split
  set Lm : (Λ → ℂ) →ₗ[ℂ] (Λ → ℂ) × (Λ → ℂ) :=
    ((LinearMap.funLeft ℂ ℂ Sum.inl).prod (LinearMap.funLeft ℂ ℂ Sum.inr)).comp (cplx L).mulVecLin with hLm
  have hels : ∀ u, Sum.elim (Lm u).1 (Lm u).2 = cplx L *ᵥ u := fun u => Sum.elim_comp_inl_inr (cplx L *ᵥ u)
  have hsplit : ∀ u, IsSplit u (Lm u) := fun u => hEL u
  have hEc : ∀ (u : Λ → ℂ) (vw : (Λ → ℂ) × (Λ → ℂ)), IsSplit u vw → Ec (Sum.elim vw.1 vw.2) = u := fun _ _ h => h
  have hiff : ∀ (u : Λ → ℂ) (vw : (Λ → ℂ) × (Λ → ℂ)), Sum.elim vw.1 vw.2 = cplx L *ᵥ u ↔ vw = Lm u := by
    intro u vw
    constructor
    · intro h
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · exact congrFun h (Sum.inl i)
      · exact congrFun h (Sum.inr i)
    · rintro rfl
      exact hels u
  have hchar : ∀ u vw, IsSplit u vw → (IsMinSplit u vw ↔ vw = Lm u) := by
    intro u vw hvw
    have h := hmin (Sum.elim vw.1 vw.2)
    rw [hEc u vw hvw] at h
    rw [← hiff u vw, ← h]
    constructor
    · rintro ⟨-, hle⟩ x' hx'
      have h' := hle (x' ∘ Sum.inl, x' ∘ Sum.inr) hx'
      rwa [hBc, hBc, Sum.elim_comp_inl_inr] at h'
    · refine fun hle => ⟨hvw, fun vw' hvw' => ?_⟩
      rw [hBc, hBc]
      exact hle _ (hEc u vw' hvw')
  refine ⟨fun u vw hvw => ?_, ⟨Lm, fun u => ?_⟩, fun r hr ζ f u vw hvw => ?_⟩
  · have h := htest (Sum.elim vw.1 vw.2)
    rw [hEc u vw hvw] at h
    rw [hchar u vw hvw, ← hiff u vw, ← h]
    constructor
    · intro h' vw' hvw'
      rw [hBc]
      exact h' _ (hEc 0 vw' hvw')
    · intro h' x' hx'
      have h'' := h' (x' ∘ Sum.inl, x' ∘ Sum.inr) hx'
      rwa [hBc, Sum.elim_comp_inl_inr] at h''
  · exact ⟨(hchar u _ (hsplit u)).2 rfl, fun vw h => (hchar u vw h.1).1 h⟩
  · have hvw' := (hchar u vw hvw.1).1 hvw
    set A := cubeResponseMatrix r τ Cs (transposeSum T) ζ with hA
    have hr3 : ((r ^ (-3 : ℤ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (zpow_ne_zero _ hr.ne')
    -- the two sides at one test
    have hsides : ∀ vw' : (Λ → ℂ) × (Λ → ℂ),
        ((r ^ 2 * r ^ (-3 : ℤ) : ℝ) : ℂ) * Bc (pOf vw'.1 vw'.2) (pOf vw.1 vw.2) +
            ζ * scaledInner r (vw'.1 + (J : ℂ) • vw'.2) (fun x => transposeSum T x * u x) =
          ((r ^ (-3 : ℤ) : ℝ) : ℂ) * (star (vw'.1 + (J : ℂ) • vw'.2) ⬝ᵥ (A *ᵥ u)) := by
      intro vw'
      have e : Bc (pOf vw'.1 vw'.2) (pOf vw.1 vw.2) =
          (τ : ℂ) * (star (vw'.1 + (J : ℂ) • vw'.2) ⬝ᵥ (Cs *ᵥ u)) := by
        rw [hBc, (hiff u vw).2 hvw', hpair]
        rfl
      have e' : scaledInner r (vw'.1 + (J : ℂ) • vw'.2) (fun x => transposeSum T x * u x) =
          ((r ^ (-3 : ℤ) : ℝ) : ℂ) *
            (star (vw'.1 + (J : ℂ) • vw'.2) ⬝ᵥ (Matrix.diagonal (transposeSum T) *ᵥ u)) := by
        unfold scaledInner dotProduct
        simp only [Matrix.mulVec_diagonal, Pi.star_apply]
      rw [e, e', hA, cubeResponseMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      push_cast
      ring
    have hrhs : ∀ u' : Λ → ℂ, scaledInner r u' (cubeSource T r f) =
        ((r ^ (-3 : ℤ) : ℝ) : ℂ) * (star u' ⬝ᵥ cubeSource T r f) := fun _ => rfl
    change (∀ vw' : (Λ → ℂ) × (Λ → ℂ),
      ((r ^ 2 * r ^ (-3 : ℤ) : ℝ) : ℂ) * Bc (pOf vw'.1 vw'.2) (pOf vw.1 vw.2) +
          ζ * scaledInner r (vw'.1 + (J : ℂ) • vw'.2) (fun x => transposeSum T x * u x) =
        scaledInner r (vw'.1 + (J : ℂ) • vw'.2) (cubeSource T r f)) ↔ A *ᵥ u = cubeSource T r f
    constructor
    · intro h
      funext i
      have h' := h (Pi.single i 1, 0)
      rw [hsides, hrhs] at h'
      have h'' := mul_left_cancel₀ hr3 h'
      have e : star (Pi.single i 1 : Λ → ℂ) = Pi.single i 1 := by rw [← Pi.single_star, star_one]
      rwa [smul_zero, add_zero, e, single_one_dotProduct, single_one_dotProduct] at h''
    · intro h vw'
      rw [hsides, hrhs, h]

end QD.WeakClaim
