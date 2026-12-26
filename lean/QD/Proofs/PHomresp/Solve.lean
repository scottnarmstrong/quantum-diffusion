module

public import QD.Proofs.PHomresp.WeakForm

/-!
# Proposition 16.3: existence, uniqueness and the error of the cube solution

"This gives existence and uniqueness in finite dimension, hence also for the cube equation. Testing with the error pair divided by
its norm … bounds `‖u - u^a‖_{(r)}`."

Abstractly: a linear minimizing split `L` (`(L u).1 + J(L u).2 = u`), and the equivalence of the weak equation for `L u` with the
cube equation `M u = src f` (the form of `QD.WeakClaim.Stmt`), with a coercive weak form. Then `M u = src f` has a unique solution
(`existsUnique_solution`; injectivity at `f = 0`, where `src 0 = 0`), and for it `‖u - uᵃ‖_{(r)} ≤ 2ε/m` as soon as the trial pair
`vwᵃ` has residual at most `ε tnorm` (`scaledNorm_sub_le`).
-/

@[expose] public section

open scoped Matrix

namespace QD.PHomresp

variable {Λ : Finset Site}

lemma eq_of_scaledNorm_eq_zero {r : ℝ} (hr : 0 < r) {φ : Λ → ℂ} (h : scaledNorm r φ = 0) : φ = 0 := by
  have h2 : r ^ (-3 : ℤ) * ∑ x, ‖φ x‖ ^ 2 = 0 := by rw [← scaledNorm_sq hr, h]; ring
  have hr3 : r ^ (-3 : ℤ) ≠ 0 := (zpow_pos hr _).ne'
  have hs : ∑ x, ‖φ x‖ ^ 2 = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h hr3
    · exact h
  funext x
  have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg ‖φ x‖).1 hs x (Finset.mem_univ _)
  simpa using this

section Solve

variable {Q : EdgeScalarField Site → ℝ} {B : LinearMap.BilinForm ℝ (EdgeScalarField Site)}
  {cst r J : ℝ} {ζ : ℂ} {ϖ : Λ → ℂ} {F : Type*} {M : Matrix Λ Λ ℂ} {src : F → Λ → ℂ}
  {L : (Λ → ℂ) → (Λ → ℂ) × (Λ → ℂ)}

/-- Two solutions of the weak equation for the same source are equal. -/
lemma eq_of_weak (hQ : ∀ p, Q p = B p p) (hr : 0 < r) (hc : 0 < cst) (hζ : 0 < ζ.re)
    (hcoer : ∀ P, cst / 2 * cubeNorm Λ P ^ 2 ≤ polarize Q P P) (hϖ : ∀ x, (ϖ x).im = 0) (hϖ1 : ∀ x, 1 / 2 ≤ (ϖ x).re)
    (hsplit : ∀ u, (L u).1 + (J : ℂ) • (L u).2 = u) (hLsub : ∀ u₁ u₂, L (u₁ - u₂) = L u₁ - L u₂)
    {u₁ u₂ : Λ → ℂ} (h : ∀ vw', aform (polarize Q) r J ζ ϖ vw' (L u₁) = aform (polarize Q) r J ζ ϖ vw' (L u₂)) :
    u₁ = u₂ := by
  set e := L (u₁ - u₂) with he
  have h0 : aform (polarize Q) r J ζ ϖ e e = 0 := by
    rw [he, hLsub, aform_sub_right hQ, h, sub_self]
  have hco := re_aform_self_ge (J := J) hr hc hζ hcoer hϖ hϖ1 e
  rw [h0, Complex.zero_re] at hco
  have hm : 0 < min (cst / 2) (ζ.re / 2) / 2 := by
    have : 0 < min (cst / 2) (ζ.re / 2) := lt_min (by linarith) (by linarith)
    linarith
  have ht : tnorm r J e = 0 := by
    have h1 := tnorm_nonneg hr J e
    by_contra hne
    have hpos : 0 < tnorm r J e := lt_of_le_of_ne h1 (Ne.symm hne)
    nlinarith [mul_pos hm (pow_pos hpos 2)]
  have hs := scaledNorm_le_tnorm hr J e
  rw [ht, he, hsplit] at hs
  have : scaledNorm r (u₁ - u₂) = 0 := le_antisymm hs (scaledNorm_nonneg hr _)
  exact sub_eq_zero.1 (eq_of_scaledNorm_eq_zero hr this)

/-- **Existence and uniqueness** of the cube solution. -/
theorem existsUnique_solution (hQ : ∀ p, Q p = B p p) (hr : 0 < r) (hc : 0 < cst) (hζ : 0 < ζ.re)
    (hcoer : ∀ P, cst / 2 * cubeNorm Λ P ^ 2 ≤ polarize Q P P) (hϖ : ∀ x, (ϖ x).im = 0) (hϖ1 : ∀ x, 1 / 2 ≤ (ϖ x).re)
    (hsplit : ∀ u, (L u).1 + (J : ℂ) • (L u).2 = u) (hLsub : ∀ u₁ u₂, L (u₁ - u₂) = L u₁ - L u₂)
    (f₀ : F) (hsrc0 : src f₀ = 0)
    (hweak : ∀ f u, (∀ vw' : (Λ → ℂ) × (Λ → ℂ),
      aform (polarize Q) r J ζ ϖ vw' (L u) = scaledInner r (vw'.1 + (J : ℂ) • vw'.2) (src f)) ↔ M *ᵥ u = src f)
    (f : F) : ∃! u, M *ᵥ u = src f := by
  have huniq : ∀ g u₁ u₂, M *ᵥ u₁ = src g → M *ᵥ u₂ = src g → u₁ = u₂ := fun g u₁ u₂ h₁ h₂ =>
    eq_of_weak hQ hr hc hζ hcoer hϖ hϖ1 hsplit hLsub fun vw' => by
      rw [((hweak g u₁).2 h₁) vw', ((hweak g u₂).2 h₂) vw']
  have hinj : Function.Injective M.mulVec := by
    intro u₁ u₂ h
    have h₁ : M *ᵥ (u₁ - u₂) = src f₀ := by rw [Matrix.mulVec_sub, h, sub_self, hsrc0]
    have h₂ : M *ᵥ (0 : Λ → ℂ) = src f₀ := by rw [Matrix.mulVec_zero, hsrc0]
    exact sub_eq_zero.1 (huniq f₀ _ _ h₁ h₂)
  obtain ⟨u, hu⟩ := Matrix.mulVec_surjective_iff_isUnit.2 (Matrix.mulVec_injective_iff_isUnit.1 hinj) (src f)
  exact ⟨u, hu, fun u' hu' => huniq f _ _ hu' hu⟩

/-- **The error of the cube solution** against a trial pair with small residual. -/
theorem scaledNorm_sub_le (hQ : ∀ p, Q p = B p p) (hr : 0 < r) (hc : 0 < cst) (hζ : 0 < ζ.re) {ε : ℝ} (hε : 0 ≤ ε)
    (hcoer : ∀ P, cst / 2 * cubeNorm Λ P ^ 2 ≤ polarize Q P P) (hϖ : ∀ x, (ϖ x).im = 0) (hϖ1 : ∀ x, 1 / 2 ≤ (ϖ x).re)
    (hsplit : ∀ u, (L u).1 + (J : ℂ) • (L u).2 = u)
    {f : F} {u : Λ → ℂ}
    (hweak : ∀ vw' : (Λ → ℂ) × (Λ → ℂ),
      aform (polarize Q) r J ζ ϖ vw' (L u) = scaledInner r (vw'.1 + (J : ℂ) • vw'.2) (src f))
    (vwa : (Λ → ℂ) × (Λ → ℂ))
    (hres : ∀ vw' : (Λ → ℂ) × (Λ → ℂ), ‖aform (polarize Q) r J ζ ϖ vw' vwa -
      scaledInner r (vw'.1 + (J : ℂ) • vw'.2) (src f)‖ ≤ ε * tnorm r J vw') :
    scaledNorm r (u - (vwa.1 + (J : ℂ) • vwa.2)) ≤ 2 * ε / min (cst / 2) (ζ.re / 2) := by
  have h := tnorm_sub_le hQ hr hc hζ hε hcoer hϖ hϖ1 (fun vw' => scaledInner r (vw'.1 + (J : ℂ) • vw'.2) (src f))
    hweak hres
  have hs := scaledNorm_le_tnorm hr J (L u - vwa)
  have e : (L u - vwa).1 + (J : ℂ) • (L u - vwa).2 = u - (vwa.1 + (J : ℂ) • vwa.2) := by
    rw [Prod.fst_sub, Prod.snd_sub, smul_sub]
    conv_rhs => rw [← hsplit u]
    abel
  rw [e] at hs
  exact hs.trans h

end Solve

end QD.PHomresp
