module

public import QD.Lib.ResolventLimit
public import QD.Lib.LatticeSupport
public import QD.Defs.M14.Shells

/-!
# Library: a good matrix is in the setting of Definition 19.1

`QD.Lib.ResolventLimit.Good h` (Hermitian, supported on the nearest-neighbour stars, logarithmic growth) gives the setting of
Definition 19.1: Hermitian, `H_xy = 0` for `|x - y|₁ > 1`, essentially self-adjoint.
-/

@[expose] public section

namespace QD.Lib.ShellSetting

/-- A good matrix is in the setting of Definition 19.1. -/
lemma isShellSetting_of_good {M : ℕ} {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) : IsShellSetting h := by
  refine ⟨fun a b => g.herm b a, fun a b hab => g.star a b fun hmem => ?_, g.essentiallySelfAdjoint⟩
  have h1 : ∀ j : Fin 3, Site.norm1 (coordVec j) = 1 := fun j => by
    unfold Site.norm1
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [coordVec, hi]) fun hj => absurd (Finset.mem_univ _) hj]
    simp [coordVec]
  have h2 : ∀ j : Fin 3, Site.norm1 (-coordVec j) = 1 := fun j => by
    refine Eq.trans ?_ (h1 j)
    unfold Site.norm1
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.neg_apply, abs_neg]
  simp only [QD.Lib.LatticeSupport.starSites, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and] at hmem
  rcases hmem with e | ⟨j, e⟩ | ⟨j, e⟩
  · rw [e, sub_self] at hab
    simp [Site.norm1] at hab
  · rw [← e, add_sub_cancel_left, h1] at hab
    exact absurd hab (lt_irrefl _)
  · rw [← e, sub_sub_cancel_left, h2] at hab
    exact absurd hab (lt_irrefl _)

end QD.Lib.ShellSetting
