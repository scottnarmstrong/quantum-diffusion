module

public import UnboundedSpectral.Proofs.MultiplicityEquivalence.Fibre
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Fibre vectors whose closed span contains every basis vector have Gram blocks of unbounded rank

A finite-dimensional span is closed, so it would contain the infinite orthonormal family `e n`; hence the span is
infinite-dimensional, and a maximal linearly independent subset of the fibre vectors is infinite. A linearly independent
finite subfamily has a positive definite Gram matrix (`posDef_gram_iff_linearIndependent`), of full rank.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder

namespace UnboundedSpectral.MultiplicityEquivalence

theorem orthonormal_e : Orthonormal ℂ e :=
  orthonormal_iff_ite.2 fun i j => inner_e i j

theorem rank_gram_eq {ι : Type*} {x : ι → L2N} (F : Finset ι) (hli : LinearIndependent ℂ fun i : F => x i) :
    (Matrix.of fun i j : F => ⟪x i, x j⟫_ℂ).rank = F.card := by
  classical
  have h := Matrix.rank_of_isUnit _ (Matrix.posDef_gram_iff_linearIndependent.2 hli).isUnit
  rw [Fintype.card_coe] at h
  exact h

/-- **Totality of the fibre vectors gives unbounded Gram ranks.** -/
theorem exists_rank_ge {ι : Type*} (x : ι → L2N)
    (hx : ∀ n, e n ∈ closure (Submodule.span ℂ (Set.range x) : Set L2N)) (k : ℕ) :
    ∃ F : Finset ι, k ≤ (Matrix.of fun i j : F => ⟪x i, x j⟫_ℂ).rank := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨t, hts, htspan, htli⟩ := exists_linearIndependent ℂ (Set.range x)
  have hex : ∀ y : t, ∃ i, x i = y := fun y => hts y.2
  choose φ hφ using hex
  have hφinj : Function.Injective φ := fun y y' h => Subtype.ext (by rw [← hφ y, ← hφ y', h])
  have htfin : t.Finite := by
    by_contra hinf
    have : Infinite t := Set.infinite_coe_iff.2 hinf
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq t k
    have hmem : ∀ i : s.image φ, x i ∈ t := by
      intro i
      obtain ⟨y, -, hy⟩ := Finset.mem_image.1 i.2
      rw [← hy, hφ y]
      exact y.2
    have hinj : Function.Injective fun i : s.image φ => (⟨x i, hmem i⟩ : t) := by
      intro i i' h
      have hx : x i = x i' := congrArg Subtype.val h
      obtain ⟨y, -, hy⟩ := Finset.mem_image.1 i.2
      obtain ⟨y', -, hy'⟩ := Finset.mem_image.1 i'.2
      have hyy : y = y' := Subtype.ext (by rw [← hφ y, ← hφ y', hy, hy', hx])
      exact Subtype.ext (by rw [← hy, ← hy', hyy])
    have hli : LinearIndependent ℂ fun i : s.image φ => x i := htli.comp _ hinj
    have hr := hcon (s.image φ)
    rw [rank_gram_eq _ hli, Finset.card_image_of_injective _ hφinj, hs] at hr
    exact lt_irrefl _ hr
  have : FiniteDimensional ℂ (Submodule.span ℂ t) := FiniteDimensional.span_of_finite ℂ htfin
  rw [htspan] at this
  have hcl := Submodule.closed_of_finiteDimensional (Submodule.span ℂ (Set.range x))
  have hmem : ∀ n, e n ∈ Submodule.span ℂ (Set.range x) := fun n => by
    have h := hx n
    rwa [hcl.closure_eq] at h
  have hli : LinearIndependent ℂ fun n : ℕ => (⟨e n, hmem n⟩ : Submodule.span ℂ (Set.range x)) :=
    LinearIndependent.of_comp (Submodule.span ℂ (Set.range x)).subtype orthonormal_e.linearIndependent
  exact Module.Finite.not_linearIndependent_of_infinite _ hli

end UnboundedSpectral.MultiplicityEquivalence
