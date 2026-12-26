module

public import QD.Defs.M10.Coupling
public import QD.Defs.Model.Semicircle
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Library: blocks of an operator close to a finite matrix extended by zero

proof of Lemma 15.5, proof of Proposition 15.2: the blocks of the infinite resolvent from the cut bound (15.1), and the blocks
of
the adjoint.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.Lib.CutBlock

variable {M : ℕ} {Λ : Finset Site}

/-- The norm of a block of an operator is at most `β` if the operator moves vectors of that column by at most `β` times their
norm, up to a finite matrix extended by zero. -/
lemma cut_block (A : Hil M →L[ℂ] Hil M) (G₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {x' : Site} (hx : x' ∈ Λ) {β : ℝ}
    (hβ : 0 ≤ β)
    (h : ∀ ψ : Hil M, (∀ p : Site × Fin M, ψ p ≠ 0 → p.1 = x') →
      ‖A ψ - extendCubeVec (G₁ *ᵥ restrictToCube Λ ψ)‖ ≤ β * ‖ψ‖)
    (y : Site) :
    ‖siteBlock M A y x' - (if hy : y ∈ Λ then block G₁ ⟨y, hy⟩ ⟨x', hx⟩ else 0)‖ ≤ β := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hβ fun v => ?_
  set ψ : Hil M := ∑ o : Fin M, v o • basisVec x' o with hψ
  have hψap : ∀ p : Site × Fin M, ψ p = if p.1 = x' then v p.2 else 0 := by
    intro p
    obtain ⟨z, a⟩ := p
    rw [hψ, lp.coeFn_sum, Finset.sum_apply]
    simp only [lp.coeFn_smul, Pi.smul_apply, basisVec, lp.single_apply, smul_eq_mul]
    by_cases hz : z = x'
    · subst hz
      rw [ite_eq_left rfl, Finset.sum_eq_single a]
      · simp
      · intro o _ ho
        rw [Pi.single_eq_of_ne (by simp [Ne.symm ho]), mul_zero]
      · simp
    · rw [ite_eq_right hz]
      refine Finset.sum_eq_zero fun o _ => ?_
      rw [Pi.single_eq_of_ne (by simp [hz]), mul_zero]
  have hsum : ∀ (s : Finset (Site × Fin M)) (f : Hil M), ∑ p ∈ s, ‖f p‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    intro s f
    have := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) f s
    simpa using this
  have hψn : ‖ψ‖ = ‖v‖ := by
    have h1 : ‖ψ‖ ≤ ‖v‖ := by
      refine lp.norm_le_of_forall_sum_le (p := 2) (by norm_num) (norm_nonneg _) fun s => ?_
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      rw [EuclideanSpace.norm_sq_eq]
      have hle : ∑ p ∈ s, ‖ψ p‖ ^ 2 ≤ ∑ p ∈ ({x'} : Finset Site) ×ˢ (Finset.univ : Finset (Fin M)), ‖ψ p‖ ^ 2 := by
        rw [← Finset.sum_filter_of_ne (s := s) (p := fun p => p.1 = x')]
        · refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => sq_nonneg _
          rw [Finset.mem_filter] at hp
          rw [Finset.mem_product, Finset.mem_singleton]
          exact ⟨hp.2, Finset.mem_univ _⟩
        · intro p _ hp
          by_contra hne
          rw [hψap, ite_eq_right hne] at hp
          simp at hp
      refine hle.trans_eq ?_
      rw [Finset.sum_product, Finset.sum_singleton]
      exact Finset.sum_congr rfl fun o _ => by rw [hψap, ite_eq_left rfl]
    have h2 : ‖v‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
      have := hsum (({x'} : Finset Site) ×ˢ (Finset.univ : Finset (Fin M))) ψ
      rw [Finset.sum_product, Finset.sum_singleton] at this
      rw [EuclideanSpace.norm_sq_eq]
      refine le_trans (le_of_eq ?_) this
      exact Finset.sum_congr rfl fun o _ => by rw [hψap, ite_eq_left rfl]
    exact le_antisymm h1 ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2)
  have hmain := h ψ fun p hp => by
    by_contra hne
    exact hp (by rw [hψap, ite_eq_right hne])
  set d : Hil M := A ψ - extendCubeVec (G₁ *ᵥ restrictToCube Λ ψ) with hd
  set B := siteBlock M A y x' - (if hy : y ∈ Λ then block G₁ ⟨y, hy⟩ ⟨x', hx⟩ else 0) with hB
  have hAψ : ∀ o : Fin M, (A ψ) (y, o) = (siteBlock M A y x' *ᵥ fun o' => v o') o := by
    intro o
    have e : ∀ f : Hil M, f (y, o) = inner ℂ (basisVec y o) f := by
      intro f
      rw [basisVec, lp.inner_single_left]
      simp
    rw [e, hψ, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun o' _ => ?_
    rw [map_smul, inner_smul_right, mul_comm]
    rfl
  have hrestr : ∀ q : Λ × Fin M, restrictToCube Λ ψ q = if q.1 = ⟨x', hx⟩ then v q.2 else 0 := by
    intro q
    rw [restrictToCube, hψap]
    simp only [Subtype.ext_iff]
  have hext : ∀ o : Fin M, (extendCubeVec (G₁ *ᵥ restrictToCube Λ ψ) : Hil M) (y, o) =
      ((if hy : y ∈ Λ then block G₁ ⟨y, hy⟩ ⟨x', hx⟩ else 0) *ᵥ fun o' => v o') o := by
    intro o
    have happ : ∀ w : Λ × Fin M → ℂ, (extendCubeVec w : Hil M) (y, o) =
        ∑ p : Λ × Fin M, if p.1.1 = y ∧ p.2 = o then w p else 0 := by
      intro w
      rw [extendCubeVec, lp.coeFn_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [lp.coeFn_smul, Pi.smul_apply, basisVec, lp.single_apply, smul_eq_mul]
      by_cases hp : p.1.1 = y ∧ p.2 = o
      · rw [ite_eq_left hp, hp.1, hp.2, Pi.single_eq_same, mul_one]
      · rw [ite_eq_right hp, Pi.single_eq_of_ne, mul_zero]
        rw [Ne, Prod.mk.injEq]
        exact fun hc => hp ⟨hc.1.symm, hc.2.symm⟩
    rw [happ]
    by_cases hy : y ∈ Λ
    · rw [dite_eq_left hy, Finset.sum_eq_single (⟨y, hy⟩, o)]
      · rw [ite_eq_left ⟨rfl, rfl⟩]
        change ∑ q : Λ × Fin M, G₁ (⟨y, hy⟩, o) q * restrictToCube Λ ψ q = ∑ o', block G₁ ⟨y, hy⟩ ⟨x', hx⟩ o o' * v o'
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (⟨x', hx⟩ : Λ)]
        · exact Finset.sum_congr rfl fun o' _ => by rw [hrestr, ite_eq_left rfl]; rfl
        · intro z _ hz
          exact Finset.sum_eq_zero fun o' _ => by rw [hrestr, ite_eq_right hz, mul_zero]
        · simp
      · intro p _ hp
        rw [ite_eq_right]
        exact fun hc => hp (Prod.ext (Subtype.ext hc.1) hc.2)
      · simp
    · rw [dite_eq_right hy, Matrix.zero_mulVec, Pi.zero_apply]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [ite_eq_right]
      exact fun hc => hy (hc.1 ▸ p.1.2)
  have hcomp : ∀ o : Fin M, (Matrix.toEuclideanCLM (𝕜 := ℂ) B v) o = d (y, o) := by
    intro o
    have h1 : (Matrix.toEuclideanCLM (𝕜 := ℂ) B v) o = (B *ᵥ fun o' => v o') o := rfl
    rw [h1, hB, Matrix.sub_mulVec, Pi.sub_apply, hd, lp.coeFn_sub, Pi.sub_apply, hAψ, hext]
  have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B v‖ ≤ ‖d‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.norm_sq_eq]
    have := hsum (({y} : Finset Site) ×ˢ (Finset.univ : Finset (Fin M))) d
    rw [Finset.sum_product, Finset.sum_singleton] at this
    refine le_trans (le_of_eq ?_) this
    exact Finset.sum_congr rfl fun o _ => by rw [hcomp]
  rw [← hψn]
  exact hle.trans hmain

/-- The blocks of the adjoint operator. -/
lemma siteBlock_adjoint (A : Hil M →L[ℂ] Hil M) (x y : Site) :
    siteBlock M (ContinuousLinearMap.adjoint A) x y = (siteBlock M A y x)ᴴ := by
  ext o o'
  change inner ℂ (basisVec x o) (ContinuousLinearMap.adjoint A (basisVec y o')) =
    star (inner ℂ (basisVec y o') (A (basisVec x o)))
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm]
  rfl

end QD.Lib.CutBlock
