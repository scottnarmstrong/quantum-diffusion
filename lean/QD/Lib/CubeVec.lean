module

public import QD.Defs.M14.Shells
public import QD.Lib.ExtendCube
public import QD.Lib.ExtendCubeMem
public import QD.Lib.LatticeSelfAdjoint

/-!
# Library: vectors on finite sets of sites, and the matrix of `hamOp` on finitely supported vectors
-/

public section

open MeasureTheory Complex UnboundedSpectral
open scoped Matrix InnerProductSpace ComplexConjugate

namespace QD.Lib.CubeVec

open QD.Lib.ExtendCube QD.Lib.LatticeSelfAdjoint

variable {M : ℕ} {S : Finset Site}

lemma ext_add (u v : S × Fin M → ℂ) : extendCubeVec (u + v) = extendCubeVec u + extendCubeVec v :=
  map_add (Fintype.linearCombination ℂ fun p : S × Fin M => basisVec p.1.1 p.2) u v

lemma ext_smul (c : ℂ) (u : S × Fin M → ℂ) : extendCubeVec (c • u) = c • extendCubeVec u :=
  map_smul (Fintype.linearCombination ℂ fun p : S × Fin M => basisVec p.1.1 p.2) c u

lemma ext_neg (u : S × Fin M → ℂ) : extendCubeVec (-u) = -extendCubeVec u :=
  map_neg (Fintype.linearCombination ℂ fun p : S × Fin M => basisVec p.1.1 p.2) u

lemma restrict_ext (u : S × Fin M → ℂ) : restrictToCube S (extendCubeVec u) = u := by
  funext p
  rw [restrictToCube, extendCubeVec_apply, dite_eq_left p.1.2]

lemma ext_restrict {φ : Hil M} (h : ∀ a : Site × Fin M, φ a ≠ 0 → a.1 ∈ S) :
    extendCubeVec (restrictToCube S φ) = φ := by
  refine lp.ext (funext fun a => ?_)
  rw [extendCubeVec_apply]
  split_ifs with ha
  · rfl
  · by_contra k
    exact ha (h a (Ne.symm k))

lemma inner_ext_left (u : S × Fin M → ℂ) (φ : Hil M) :
    ⟪extendCubeVec u, φ⟫_ℂ = star u ⬝ᵥ restrictToCube S φ := by
  rw [extendCubeVec, sum_inner]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [inner_smul_left, basisVec, lp.inner_single_left]
  simp [restrictToCube]

lemma norm_ext (u : S × Fin M → ℂ) : ‖extendCubeVec u‖ = vecNorm2 u := by
  have h : ((‖extendCubeVec u‖ ^ 2 : ℝ) : ℂ) = ((∑ p, ‖u p‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [← Complex.coe_algebraMap, ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ), inner_ext_left, restrict_ext]
    exact Finset.sum_congr rfl fun p _ => RCLike.conj_mul (u p)
  rw [vecNorm2, ← Complex.ofReal_injective h, Real.sqrt_sq (norm_nonneg _)]

variable {H : Mat M}

lemma entry_eq_zero_of_notMem_near (hH : IsShellSetting H) (a b : Site × Fin M) (h : b.1 ∉ near a.1) : H a b = 0 := by
  refine hH.2.1 a b ?_
  obtain ⟨i, hi⟩ := not_forall.1 fun k => h (mem_near.2 k)
  have h1 : 2 ≤ |(a.1 - b.1) i| := by
    rw [Pi.sub_apply, le_abs]
    omega
  have h2 : |(a.1 - b.1) i| ≤ Site.norm1 (a.1 - b.1) :=
    Finset.single_le_sum (f := fun j => |(a.1 - b.1) j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  omega

lemma hamOp_eq_tsum (hH : IsShellSetting H) (v : (hamOp H).domain) (a : Site × Fin M) :
    hamOp H v a = ∑' b, H a b * (v : Hil M) b := by
  have hv : (Function.support ((v : Hil M) : Site × Fin M → ℂ)).Finite := v.2
  have h0 : ∀ b, b ∉ hv.toFinset → (v : Hil M) b = 0 := fun b hb => by
    by_contra k
    exact hb (hv.mem_toFinset.2 k)
  rw [hamOp_apply (entry_eq_zero_of_notMem_near hH) v _ h0, tsum_eq_sum (s := hv.toFinset)]
  intro b hb
  rw [h0 b hb, mul_zero]

end QD.Lib.CubeVec
