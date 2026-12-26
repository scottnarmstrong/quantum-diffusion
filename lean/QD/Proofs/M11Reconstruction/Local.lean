module

public import QD.Defs.M11.Recon
public import QD.Defs.Model.Semicircle
public import QD.Lib.ReconLinear
import QD.Lib.BoxMeans
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Lemma 16.6: the estimates on one box, one adjacent pair and one block (proof of Lemma 16.6)

The contraction of the orthogonal projection, the Poincaré inequality on a box, the difference of means on an adjacent pair and
the Cauchy–Schwarz bound for one block.
-/

public section

open scoped Matrix

namespace QD.M11Reconstruction

/-- The squared `ℓ²` norm of the edge values of `p` on the internal bonds of `Q`. -/
@[expose] def bondEnergy (Q : Finset Site) (p : EdgeScalarField Site) : ℝ :=
  ∑ x ∈ Q, ∑ i : Fin 3, if x + coordVec i ∈ Q then p x (some i) ^ 2 else 0

/-- The mean-zero potential of the projection of the edge part of `p` on `Q`, extended by zero. -/
@[expose] noncomputable def pot (Q : Finset Site) (p : EdgeScalarField Site) : Site → ℝ :=
  fun x => if h : x ∈ Q then regionPotential Q (edgeValues Q p) ⟨x, h⟩ else 0

lemma bondEnergy_nonneg (Q : Finset Site) (p : EdgeScalarField Site) : 0 ≤ bondEnergy Q p :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs
    exacts [sq_nonneg _, le_rfl]

/-- A sum over the internal bonds of `Q` as a sum over sites and directions. -/
private lemma sum_bonds (Q : Finset Site) (f : Site → Fin 3 → ℝ) :
    ∑ b : BondIndex Q, f b.1.1.1 b.1.2 = ∑ x ∈ Q, ∑ i : Fin 3, if x + coordVec i ∈ Q then f x i else 0 := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun q : Q × Fin 3 => q.1.1 + coordVec q.2 ∈ Q)
    (fun q => by simp) (fun q : Q × Fin 3 => f q.1.1 q.2), Finset.sum_filter, Fintype.sum_prod_type]
  exact Finset.sum_coe_sort Q fun x => ∑ i : Fin 3, if x + coordVec i ∈ Q then f x i else 0

private lemma regionPotential_bounds (Q : Finset Site) (r : BondIndex Q → ℝ) :
    ∑ b, regionGradFun Q (regionPotential Q r) b ^ 2 ≤ ∑ b, r b ^ 2 ∧ ∑ x, regionPotential Q r x = 0 := by
  set ψ := regionPotential Q r with hψ
  set e := LinearEquiv.ofInjective (regionGradPerp Q) (regionGradPerp_injective Q) with he
  set z := (LinearMap.range (regionGradPerp Q)).orthogonalProjectionOnto (WithLp.toLp 2 r) with hz
  have hψe : WithLp.toLp 2 ψ = (e.symm z : EuclideanSpace ℝ Q) := rfl
  have hperp : WithLp.toLp 2 ψ ∈ (LinearMap.ker (regionGrad Q))ᗮ := hψe ▸ (e.symm z).2
  have hgrad : regionGrad Q (WithLp.toLp 2 ψ) = (z : EuclideanSpace ℝ (BondIndex Q)) := by
    have h : ((e (e.symm z) : LinearMap.range (regionGradPerp Q)) : EuclideanSpace ℝ (BondIndex Q)) =
        regionGradPerp Q (e.symm z) := LinearEquiv.ofInjective_apply _ _
    rw [LinearEquiv.apply_symm_apply] at h
    rw [hψe, h]
    rfl
  constructor
  · have h := Submodule.norm_orthogonalProjectionOnto_apply_le (LinearMap.range (regionGradPerp Q)) (WithLp.toLp 2 r)
    rw [← hz] at h
    change ‖(z : EuclideanSpace ℝ (BondIndex Q))‖ ≤ _ at h
    rw [← hgrad] at h
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at h2
    exact h2
  · have h1 : WithLp.toLp 2 (fun _ : Q => (1 : ℝ)) ∈ LinearMap.ker (regionGrad Q) := by
      rw [LinearMap.mem_ker]
      change WithLp.toLp 2 (regionGradFun Q fun _ => 1) = 0
      have : regionGradFun Q (fun _ => 1) = 0 := funext fun _ => sub_self (1 : ℝ)
      rw [this, WithLp.toLp_zero]
    have h2 := Submodule.inner_right_of_mem_orthogonal h1 hperp
    rw [EuclideanSpace.inner_toLp_toLp] at h2
    simpa [dotProduct] using h2

lemma pot_of_mem {Q : Finset Site} {p : EdgeScalarField Site} {x : Site} (hx : x ∈ Q) :
    pot Q p x = regionPotential Q (edgeValues Q p) ⟨x, hx⟩ :=
  dite_eq_left hx

lemma reconU_of_mem (J : ℝ) {Q : Finset Site} (p : EdgeScalarField Site) {x : Site} (hx : x ∈ Q) :
    reconU J Q p x = pot Q p x + J * p x none := by
  rw [pot_of_mem hx]
  exact dite_eq_left hx

/-- The contraction of the orthogonal projection (proof of Lemma 16.6). -/
lemma pot_energy (Q : Finset Site) (p : EdgeScalarField Site) :
    ∑ x ∈ Q, ∑ i : Fin 3, (if x + coordVec i ∈ Q then (pot Q p (x + coordVec i) - pot Q p x) ^ 2 else 0) ≤
      bondEnergy Q p := by
  have h := (regionPotential_bounds Q (edgeValues Q p)).1
  have h1 : ∑ b, regionGradFun Q (regionPotential Q (edgeValues Q p)) b ^ 2 =
      ∑ b : BondIndex Q, (pot Q p (b.1.1.1 + coordVec b.1.2) - pot Q p b.1.1.1) ^ 2 := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [pot_of_mem b.2, pot_of_mem b.1.1.2]
    rfl
  have h2 : ∑ b, edgeValues Q p b ^ 2 = ∑ b : BondIndex Q, p b.1.1.1 (some b.1.2) ^ 2 := rfl
  rw [h1, h2, sum_bonds Q fun x i => (pot Q p (x + coordVec i) - pot Q p x) ^ 2,
    sum_bonds Q fun x i => p x (some i) ^ 2] at h
  exact h

lemma pot_sum (Q : Finset Site) (p : EdgeScalarField Site) : ∑ x ∈ Q, pot Q p x = 0 := by
  rw [← Finset.sum_coe_sort Q]
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (regionPotential_bounds Q (edgeValues Q p)).2
  exact pot_of_mem x.2

/-- The Poincaré inequality for the potential on a box of sides at most `N` (proof of Lemma 16.6).
-/
lemma pot_poincare {lo hi : Site} (hle : lo ≤ hi) {N : ℝ} (hN : ∀ i, (boxSide lo hi i : ℝ) ≤ N)
    (p : EdgeScalarField Site) :
    ∑ x ∈ box lo hi, pot (box lo hi) p x ^ 2 ≤ 3 * N ^ 2 * bondEnergy (box lo hi) p := by
  have h := Lib.AltSlopes.box_poincare_real (pot (box lo hi) p) lo hi hle N hN
  rw [pot_sum, zero_div] at h
  simp only [sub_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (pot_energy (box lo hi) p)) (by positivity))
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun k _ => ?_
  refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
  change x ∈ Finset.Icc lo hi at hx
  change _ ↔ x + coordVec k ∈ Finset.Icc lo hi
  rw [Finset.mem_Icc] at hx ⊢
  constructor
  · intro hk
    refine ⟨fun i => ?_, fun i => ?_⟩
    all_goals
      have h1 : lo i ≤ x i := hx.1 i
      have h2 : x i ≤ hi i := hx.2 i
      rcases eq_or_ne i k with rfl | hik
      · simp only [coordVec, Pi.add_apply, Pi.single_eq_same]
        omega
      · simpa only [coordVec, Pi.add_apply, Pi.single_eq_of_ne hik, add_zero]
  · intro h
    have h2 : (x + coordVec k) k ≤ hi k := h.2 k
    simp only [coordVec, Pi.add_apply, Pi.single_eq_same] at h2
    omega

/-- The difference of means on an adjacent pair, divided by the square root of the cell volume `v` (proof of Lemma
16.6). -/
lemma adjacentB_bound {Q Q' : Finset Site} {lo hi : Site} (hle : lo ≤ hi) (hU : Q ∪ Q' = box lo hi) {N v : ℝ}
    (hv : 0 < v) (hN : ∀ i, (boxSide lo hi i : ℝ) ≤ N) (hQ : v ≤ Q.card) (hQ' : v ≤ Q'.card)
    (p : EdgeScalarField Site) : v * adjacentB Q Q' p ^ 2 ≤ 12 * N ^ 2 * bondEnergy (Q ∪ Q') p := by
  set U := Q ∪ Q' with hUdef
  have hsQ : Q ⊆ U := Finset.subset_union_left
  have hsQ' : Q' ⊆ U := Finset.subset_union_right
  set g : U → ℝ := regionPotential U (edgeValues U p) with hg
  have hmean : ∀ R : Finset Site, R ⊆ U → Lib.AltSlopes.smean R g = boxMean R g := fun R hR => by
    have h : Lib.AltSlopes.smean R g =
        (∑ x ∈ Lib.AltSlopes.sites U R, g x) / (Lib.AltSlopes.sites U R).card := rfl
    rw [h, Lib.AltSlopes.card_sites hR]
    rfl
  have h := Lib.AltSlopes.mean_diff_le (Λ := U) hle hU.symm.subset hv hN (hU ▸ hsQ) (hU ▸ hsQ')
    (by rwa [Lib.AltSlopes.card_sites hsQ]) (by rwa [Lib.AltSlopes.card_sites hsQ']) g
  rw [hmean Q hsQ, hmean Q' hsQ'] at h
  refine h.trans (mul_le_mul_of_nonneg_left (le_trans ?_ (pot_energy U p)) (by positivity))
  rw [← Finset.sum_coe_sort U]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => ?_
  unfold edgeGrad
  split_ifs with hk
  · have e : g x = pot U p x.1 := (pot_of_mem x.2).symm
    have e' : M7.extendZero g (x.1 + coordVec k) = pot U p (x.1 + coordVec k) := rfl
    rw [e, e']
  · exact zero_pow two_ne_zero

/-- Cauchy–Schwarz for one block: the norm of the block bounds its bilinear form (proof of Lemma
16.6). -/
lemma block_bound (Q Q' : Finset Site) (R : Site → Site → ℝ) (f g : Site → ℝ) {K : ℝ}
    (hK : matOpNorm (Matrix.of fun x y : (Q ∪ Q' : Finset Site) => if x.1 ∈ Q ∧ y.1 ∈ Q' then R x.1 y.1 else 0) ≤ K) :
    |∑ x ∈ Q, ∑ y ∈ Q', f x * R x y * g y| ≤ K * √(∑ x ∈ Q, f x ^ 2) * √(∑ y ∈ Q', g y ^ 2) := by
  set U := Q ∪ Q' with hU
  set A := Matrix.of fun x y : U => if x.1 ∈ Q ∧ y.1 ∈ Q' then R x.1 y.1 else 0 with hA
  set u : EuclideanSpace ℝ U := WithLp.toLp 2 fun x => if x.1 ∈ Q then f x.1 else 0 with hu
  set w : EuclideanSpace ℝ U := WithLp.toLp 2 fun x => if x.1 ∈ Q' then g x.1 else 0 with hw
  have hnorm : ∀ (S : Finset Site), S ⊆ U → ∀ h : Site → ℝ,
      ‖WithLp.toLp 2 (fun x : U => if x.1 ∈ S then h x.1 else 0)‖ = √(∑ x ∈ S, h x ^ 2) := by
    intro S hS h
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp only [Real.norm_eq_abs, sq_abs, ite_pow, zero_pow two_ne_zero]
    rw [Finset.sum_coe_sort U (fun x => if x ∈ S then h x ^ 2 else 0), Finset.sum_ite_mem,
      Finset.inter_eq_right.2 hS]
  have hinner : inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) A w) = ∑ x ∈ Q, ∑ y ∈ Q', f x * R x y * g y := by
    have h1 : ∀ x y : U, (if x.1 ∈ Q then f x.1 else 0) * (A x y * if y.1 ∈ Q' then g y.1 else 0) =
        if x.1 ∈ Q then (if y.1 ∈ Q' then f x.1 * R x.1 y.1 * g y.1 else 0) else 0 := by
      intro x y
      by_cases hx : x.1 ∈ Q <;> by_cases hy : y.1 ∈ Q' <;> simp [hA, hx, hy, mul_assoc]
    rw [hu, hw, Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp]
    simp only [dotProduct, Matrix.mulVec, star_trivial]
    rw [Finset.sum_congr rfl fun x _ => mul_comm _ _]
    simp only [Finset.mul_sum, h1]
    rw [Finset.sum_coe_sort U (fun x => ∑ y : U, if x ∈ Q then
      (if y.1 ∈ Q' then f x * R x y.1 * g y.1 else 0) else 0)]
    have h2 : ∀ x, (∑ y : U, if x ∈ Q then (if y.1 ∈ Q' then f x * R x y.1 * g y.1 else 0) else 0) =
        if x ∈ Q then ∑ y ∈ Q', f x * R x y * g y else 0 := by
      intro x
      split_ifs with hx
      · rw [Finset.sum_coe_sort U (fun y => if y ∈ Q' then f x * R x y * g y else 0), Finset.sum_ite_mem,
          Finset.inter_eq_right.2 Finset.subset_union_right]
      · exact Finset.sum_const_zero
    simp only [h2]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 Finset.subset_union_left]
  have h := (abs_real_inner_le_norm u (Matrix.toEuclideanCLM (𝕜 := ℝ) A w)).trans
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg u))
  rw [hinner, hu, hw, hnorm Q Finset.subset_union_left, hnorm Q' Finset.subset_union_right] at h
  have hK' : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤ K := hK
  refine h.trans ?_
  calc √(∑ x ∈ Q, f x ^ 2) * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * √(∑ y ∈ Q', g y ^ 2))
      ≤ √(∑ x ∈ Q, f x ^ 2) * (K * √(∑ y ∈ Q', g y ^ 2)) := by gcongr
    _ = K * √(∑ x ∈ Q, f x ^ 2) * √(∑ y ∈ Q', g y ^ 2) := by ring

end QD.M11Reconstruction
