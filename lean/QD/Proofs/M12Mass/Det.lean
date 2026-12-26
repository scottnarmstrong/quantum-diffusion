module

public import QD.Proofs.M12Mass.Sample
public import QD.Defs.M10.Coupling
public import QD.Defs.M11.Cube
public import QD.Defs.Setting.Boundary

/-!
# Lemma 17.5: the estimate at one sample

The positive branch at time `s_J`, its continuation to time one, the cut of the cube matrix to
the lattice matrix and the boundary comparison, at one sample. All probabilistic inputs enter here as facts about one sample.
-/

@[expose] public section

open scoped Matrix InnerProductSpace ComplexConjugate

namespace QD.M12Mass

variable {M : ℕ}

/-- The imaginary part of the normalized trace of a block at `y`, divided by `v`, averaged over `T`. -/
noncomputable def meanIm {ι : Type*} (T : Finset ι) (B : ι → Matrix (Fin M) (Fin M) ℂ) (v : ℝ) : ℝ :=
  (∑ y ∈ T, ((B y).trace).im / M / v) / T.card

/-- **The entry of the lattice resolvent against the entry of the cube resolvent**, from the cut estimate applied to a basis
vector. -/
lemma entry_of_cut {Λ : Finset Site} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {z : ℂ}
    {G1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (y : Λ) (o : Fin M) {β : ℝ}
    (h : ‖Φ (fun s => ((s : ℂ) - z)⁻¹) (basisVec y.1 o) -
        extendCubeVec (G1 *ᵥ restrictToCube Λ (basisVec y.1 o))‖ ≤ β) :
    ‖latticeResolventBlock Φ z y.1 y.1 o o - G1 (y, o) (y, o)‖ ≤ β := by
  classical
  have hr : restrictToCube Λ (basisVec y.1 o) = Pi.single (y, o) 1 := by
    funext p
    rw [restrictToCube, basisVec, lp.single_apply, Pi.single_apply, Pi.single_apply]
    refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
    rw [Prod.ext_iff, Prod.ext_iff, Subtype.ext_iff]
  have hcol : G1 *ᵥ restrictToCube Λ (basisVec y.1 o) = fun p => G1 p (y, o) := by
    rw [hr, Matrix.mulVec_single_one]
    rfl
  have hinner : ∀ v : Λ × Fin M → ℂ, ⟪basisVec y.1 o, extendCubeVec v⟫_ℂ = v (y, o) := by
    intro v
    rw [basisVec, lp.inner_single_left]
    have e : (extendCubeVec v : Hil M) (y.1, o) = v (y, o) := by
      rw [extendCubeVec, lp.coeFn_sum, Finset.sum_apply]
      simp only [basisVec, lp.coeFn_smul, Pi.smul_apply, lp.single_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
      rw [Finset.sum_eq_single (y, o)]
      · rw [ite_eq_left rfl]
      · intro p _ hp
        refine ite_eq_right fun k => hp ?_
        rw [Prod.ext_iff] at k
        exact Prod.ext (Subtype.ext k.1.symm) k.2.symm
      · exact fun k => absurd (Finset.mem_univ _) k
    rw [e]
    simp
  have hone : ‖basisVec y.1 o‖ = 1 := by
    rw [basisVec, lp.norm_single (by norm_num)]
    exact norm_one
  have e : latticeResolventBlock Φ z y.1 y.1 o o - G1 (y, o) (y, o) =
      ⟪basisVec y.1 o, Φ (fun s => ((s : ℂ) - z)⁻¹) (basisVec y.1 o) -
        extendCubeVec (G1 *ᵥ restrictToCube Λ (basisVec y.1 o))⟫_ℂ := by
    rw [inner_sub_right, hinner, hcol]
    rfl
  rw [e]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hone, one_mul]
  exact h

/-- **The estimate at one sample** (proof of Lemma 17.5). -/
lemma det_estimate (hM : 0 < M) {n ℓ : ℕ} {a : Site} (hin : ∀ y : Site, supDist y 0 ≤ 2 * ℓ → y ∈ cube a n)
    (g g10 g12 : cube a n → ℂ) (m : ℂ) {v err δ β β' ρ : ℝ} (hv : 0 < v) (hm : m.im = v)
    (hrms : rmsDeviation (QD.Lib.SlidingAverage.nbhd (cube a n) ℓ 0) g m ≤ err)
    (h10 : ∀ y, ‖g10 y - g y‖ ≤ δ) (h12 : ∀ y, ‖g12 y - g y‖ ≤ δ)
    (GJ G1 : Matrix (cube a n × Fin M) (cube a n × Fin M) ℂ) (htr : ∀ y, g12 y = siteTrace GJ y)
    (hflow : ∀ y o, ‖GJ (y, o) (y, o) - G1 (y, o) (y, o)‖ ≤ β)
    (Gl B : cube a n → Matrix (Fin M) (Fin M) ℂ)
    (hcut : ∀ y ∈ centre (cube a n) ℓ, ∀ o, ‖Gl y o o - G1 (y, o) (y, o)‖ ≤ β)
    (hbd : ∀ y ∈ centre (cube a n) ℓ, matOpNorm (B y - Gl y) ≤ β')
    (hρ : (err + δ) / v ≤ ρ) :
    |clipTo (1 - ρ) (1 + ρ)
        (siteValue (transposeSum (slidingTransform (slidingAverage (cube a n) ℓ) (massRatio g10 v))) 0).re -
      meanIm (centre (cube a n) ℓ) B v| ≤ (2 * δ + (2 * β + β')) / v := by
  have h0 : (0 : Site) ∈ cube a n := hin 0 (by
    rw [QD.Lib.Walk.supDist_self]
    exact Nat.zero_le _)
  have hne : (centre (cube a n) ℓ).Nonempty := ⟨⟨0, h0⟩, mem_centre.2 (by
    change supDist (0 : Site) 0 ≤ ℓ
    rw [QD.Lib.Walk.supDist_self]
    exact Nat.zero_le _)⟩
  rw [mass_eq hin]
  refine clip_compare hne (g := g) (g12 := g12) (t := fun y => ((B y).trace).im / M) hv hm
    ((mean_le_rms hin g m).trans hrms) (fun y _ => h10 y) (fun y _ => h12 y) (fun y hy => ?_) hρ
  have e : (g12 y).im = ((Matrix.of fun o o' => GJ (y, o) (y, o')).trace).im / M := by
    rw [htr, siteTrace, inv_mul_eq_div, Complex.div_natCast_im]
    rfl
  have k1 : |((Matrix.of fun o o' => GJ (y, o) (y, o')).trace).im / M - ((Gl y).trace).im / M| ≤ 2 * β := by
    refine im_tr_div hM fun o => ?_
    change ‖GJ (y, o) (y, o) - Gl y o o‖ ≤ 2 * β
    have k := norm_sub_le_norm_sub_add_norm_sub (GJ (y, o) (y, o)) (G1 (y, o) (y, o)) (Gl y o o)
    have k2 : ‖G1 (y, o) (y, o) - Gl y o o‖ ≤ β := by
      rw [norm_sub_rev]
      exact hcut y hy o
    linarith [hflow y o]
  have k3 : |((Gl y).trace).im / M - ((B y).trace).im / M| ≤ β' := by
    rw [abs_sub_comm]
    exact im_tr_div_norm hM (hbd y hy)
  rw [e]
  exact (abs_sub_le _ (((Gl y).trace).im / M) _).trans (add_le_add k1 k3)

end QD.M12Mass
