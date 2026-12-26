module

public import QD.Defs.M5.Linear
public import QD.Defs.M5.Graphs
public import QD.Defs.M5.Gaussian

/-!
# Examples for the definitions of §9 (`QD/Defs/M5`)

Each definition of `QD/Defs/M5` is exhibited on a small object: a predicate by an object satisfying it, a construction by a
value. Linear algebra on one coordinate (`Unit`), where every eigenvalue is the single entry; graphs on two vertices; a local
region given by one cube of side `4`.
-/

@[expose] public section

open scoped Matrix
open MeasureTheory ProbabilityTheory

namespace QD

/-! ### Facts on `1 × 1` matrices -/

private theorem eigenvalues₀_unit (A : Matrix Unit Unit ℂ) (hA : A.IsHermitian) (h : 0 < Fintype.card Unit) :
    ((hA.eigenvalues₀ ⟨0, h⟩ : ℝ) : ℂ) = A () () := by
  have hdet := hA.det_eq_prod_eigenvalues
  rw [Matrix.det_unique, Fintype.prod_unique] at hdet
  rw [hdet, Matrix.IsHermitian.eigenvalues]
  congr 2
  apply Fin.ext
  have := ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card Unit))).symm (default : Unit)).2
  simp only [Fintype.card_unit] at this ⊢
  omega

private theorem eigDesc_unit (A : Matrix Unit Unit ℂ) (hA : A.IsHermitian) : ((eigDesc A 1 : ℝ) : ℂ) = A () () := by
  rw [eigDesc]
  split_ifs with h
  · exact eigenvalues₀_unit A hA _
  · exact absurd ⟨hA, le_rfl, by simp⟩ h

private theorem smul_one_inv {σ : Type*} [Fintype σ] [DecidableEq σ] (a : ℂ) :
    (a • (1 : Matrix σ σ ℂ))⁻¹ = a⁻¹ • 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  · exact Matrix.inv_eq_left_inv (by rw [smul_mul_smul_comm, one_mul, inv_mul_cancel₀ ha, one_smul])

/-- The `1 × 1` matrix `(2)`. -/
private abbrev two1 : Matrix Unit Unit ℂ := Matrix.of fun _ _ => 2

private theorem two1_herm : two1.IsHermitian := by
  ext i j; simp [two1, Matrix.conjTranspose_apply]

private theorem eigDesc_two1 : eigDesc two1 1 = 2 := by
  have h := eigDesc_unit two1 two1_herm
  simp only [two1, Matrix.of_apply] at h
  exact_mod_cast h

private instance instUniqueUniv : Unique (Finset.univ : Finset Unit) :=
  ⟨⟨⟨(), Finset.mem_univ _⟩⟩, fun _ => Subtype.ext (Subsingleton.elim _ _)⟩

/-! ### Linear algebra -/

/-- The resolvent of `0` at `z = i` is `i Id`. -/
example : matResolvent (0 : Matrix Unit Unit ℂ) Complex.I = Complex.I • 1 := by
  rw [matResolvent, zero_sub, ← neg_smul, smul_one_inv, inv_neg, Complex.inv_I, neg_neg]

example : orbitalsOf 2 ({()} : Finset Unit) = Finset.univ := by
  ext p; simp [orbitalsOf]

example : compress (1 : Matrix (Fin 2) (Fin 2) ℂ) Finset.univ = 1 := by
  ext i j; simp [compress, rectBlock, Matrix.one_apply]

example : rectBlock (1 : Matrix (Fin 2) (Fin 2) ℂ) {0} {1} = 0 := by
  ext i j
  have hi : (i : Fin 2) = 0 := Finset.mem_singleton.1 i.2
  have hj : (j : Fin 2) = 1 := Finset.mem_singleton.1 j.2
  simp [rectBlock, hi, hj]

private theorem compressedResolvent_zero :
    compressedResolvent (0 : Matrix Unit Unit ℂ) Complex.I Finset.univ = Complex.I • 1 := by
  ext i j
  simp [compressedResolvent, compress, rectBlock, matResolvent, Subsingleton.elim i j]

example : compressedResolvent (0 : Matrix Unit Unit ℂ) Complex.I Finset.univ = Complex.I • 1 := compressedResolvent_zero

private theorem compressionInverse_zero :
    compressionInverse (0 : Matrix Unit Unit ℂ) Complex.I Finset.univ = (-Complex.I) • 1 := by
  rw [compressionInverse, compressedResolvent_zero, smul_one_inv, Complex.inv_I]

example : compressionInverse (0 : Matrix Unit Unit ℂ) Complex.I Finset.univ = (-Complex.I) • 1 := compressionInverse_zero

/-- `Γ = -Im 𝒦 = 1 = (Im z) Id` for `H' = 0`, `z = i`. -/
example : compressionGamma (0 : Matrix Unit Unit ℂ) Complex.I Finset.univ = 1 := by
  rw [compressionGamma, compressionInverse_zero]
  ext i j
  simp [matImPart, Matrix.one_apply, Subsingleton.elim i j]
  field_simp
  rw [Complex.I_sq]
  ring

/-- Deleting the coordinate `0` from `0` on two coordinates leaves the resolvent `i Id` on the coordinate `1`. -/
example : deletedResolvent (0 : Matrix (Fin 2) (Fin 2) ℂ) Complex.I {0} = Complex.I • 1 := by
  have h : compress (0 : Matrix (Fin 2) (Fin 2) ℂ) ({0} : Finset (Fin 2))ᶜ = 0 := by
    ext i j; simp [compress, rectBlock]
  rw [deletedResolvent, h, matResolvent, zero_sub, ← neg_smul, smul_one_inv, inv_neg, Complex.inv_I, neg_neg]

example : eigDesc two1 1 = 2 := eigDesc_two1

example : eigCountAtLeast two1 1 = 1 := by
  simp [eigCountAtLeast, Finset.filter_singleton, eigDesc_two1]

/-- `ς((2)) = 2` on one coordinate. -/
example : varsigma two1 = 2 := by
  have hA := Matrix.isHermitian_conjTranspose_mul_self two1
  have hdet := hA.det_eq_prod_eigenvalues
  rw [Matrix.det_unique, Fintype.prod_unique] at hdet
  have he : hA.eigenvalues default = 4 := by
    have : ((hA.eigenvalues default : ℝ) : ℂ) = 4 := by
      calc ((hA.eigenvalues default : ℝ) : ℂ) = (two1ᴴ * two1) default default := hdet.symm
        _ = 4 := by simp [two1, Matrix.mul_apply]; norm_num
    exact_mod_cast this
  rw [varsigma, Fintype.prod_unique, he, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

example : principalMinor two1 Finset.univ = 2 := by
  simp [principalMinor, compress, rectBlock, Matrix.det_unique, two1]

example : minorAlong two1 (Equiv.refl (Finset.univ : Finset Unit)) = 2 := by
  simp [minorAlong, Matrix.det_unique, two1]

/-- The single coordinate vector is a leading eigenframe of `(2)`. -/
example : IsLeadingEigenframe two1 (Matrix.of fun _ _ => 1 : Matrix Unit (Fin 1) ℂ) := by
  refine ⟨?_, ?_⟩
  · ext i j; simp [Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim i j]
  · ext i j
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    simp [Matrix.mul_apply, eigDesc_two1, two1]

example : prescribedPoly two1 1 Finset.univ (Matrix.of fun _ _ => 1) = 2 := by
  simp [prescribedPoly, Matrix.det_unique, Matrix.mul_apply, two1]

private theorem eigenvalues₀_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (h : (1 : Matrix n n ℂ).IsHermitian) (j : Fin (Fintype.card n)) : h.eigenvalues₀ j = 1 := by
  have hm := h.eigenvalues_mem_spectrum_real ((Fintype.equivOfCardEq (Fintype.card_fin _)) j)
  rw [spectrum.one_eq, Set.mem_singleton_iff] at hm
  rw [← hm, Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]

/-- With three sites and one orbital, `𝒴 = i Id` has `Im 𝒴 = Id`, so `λ₃ = 1 ≥ e^{-1}`: the count holds with `b₀ = 1`. -/
example : M5.HasCount (M := 1) (Finset.univ : Finset (Fin 3)) 1 (Complex.I • 1) := by
  have hI : compress (matImPart (Complex.I • (1 : Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) ℂ)))
      (orbitalsOf 1 (Finset.univ : Finset (Fin 3))) = 1 := by
    ext i j
    simp [compress, rectBlock, matImPart, Matrix.one_apply]
    split_ifs with h
    · field_simp
      rw [Complex.I_sq]
      ring
    · simp
  have hc : Fintype.card (orbitalsOf 1 (Finset.univ : Finset (Fin 3))) = 3 := by
    rw [Fintype.card_coe]; rfl
  have hne : Nonempty (orbitalsOf 1 (Finset.univ : Finset (Fin 3))) := ⟨⟨(0, 0), by simp [orbitalsOf]⟩⟩
  rw [M5.HasCount, hI, eigDesc]
  split_ifs with h
  · rw [eigenvalues₀_one]
    simp
  · exact absurd ⟨Matrix.isHermitian_one, by norm_num, by rw [hc]⟩ h

/-! ### Graphs -/

example : latticeGraph.Adj 0 (coordVec 0) := by
  rw [latticeGraph, SimpleGraph.fromRel_adj]
  exact ⟨by decide, Or.inl (by decide)⟩

/-- `0` and `e₀` are adjacent in the nearest-neighbour graph of `{0, e₀}`. -/
example : (nnGraph {0, coordVec 0}).Adj ⟨0, by simp⟩ ⟨coordVec 0, by simp⟩ := by
  rw [nnGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun h => ?_, Or.inl (by decide)⟩
  have := congrArg Subtype.val h
  exact absurd this (by decide)

/-- Two orbitals at one site are adjacent in the orbital graph. -/
example : (orbitalGraph (⊥ : SimpleGraph Unit) {()} 2).Adj ⟨((), 0), by decide⟩ ⟨((), 1), by decide⟩ := by
  rw [orbitalGraph, SimpleGraph.fromRel_adj]
  exact ⟨by decide, Or.inl (Or.inl rfl)⟩

/-- In the complete graph on two vertices, the edge is a family of one disjoint path from `{0}` to `{1}`. -/
example : HasDisjointPaths (⊤ : SimpleGraph (Fin 2)) {0} {1} := by
  refine ⟨fun _ => 1, fun a => if h : a = 1 then h ▸ SimpleGraph.Walk.nil
    else SimpleGraph.Walk.cons (by simpa using h) SimpleGraph.Walk.nil, ⟨fun a ha => ?_, fun a ha a' ha' h => ?_⟩⟩
  · rw [Finset.mem_singleton] at ha
    subst ha
    refine ⟨by simp, ?_⟩
    simp
  · rw [Finset.mem_singleton] at ha ha'
    exact absurd (ha.trans ha'.symm) h

/-- The identity is an allowed bijection. -/
example : IsAllowedBijection (⊥ : SimpleGraph Unit) (fun p : Unit × Fin 2 => p.1)
    (Equiv.refl (Finset.univ : Finset (Unit × Fin 2))) :=
  fun _ => Or.inl rfl

example : outerBoundary (⊤ : SimpleGraph (Fin 2)) {0} = {1} := by
  ext y
  fin_cases y <;> simp [outerBoundary]

example : innerBoundary (⊤ : SimpleGraph (Fin 2)) {0} = {0} := by
  ext y
  simp only [innerBoundary, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · exact fun h => h.1
  · rintro rfl
    exact ⟨rfl, 1, by decide, by decide⟩

/-- The cube of side `4` is a local region for its corner `(1,1,1)`. -/
example : M5.IsLocalRegion (cube 0 4) (fun _ => 1) (cube 0 4) := by
  refine ⟨by simp [cube, box]; exact fun _ => by norm_num, subset_rfl, fun y hy _ => hy, 0, fun _ => 0, fun _ => 4,
    fun _ => ⟨le_rfl, subset_rfl⟩, ?_, fun i => i.elim0⟩
  simp

/-! ### Gaussian objects -/

example : gaussMatOfNoise (fun _ _ : Unit => (1 : ℝ)) (fun _ => 1) = Matrix.of fun _ _ => 1 := by
  ext i j
  simp [gaussMatOfNoise]
  norm_num

private theorem measurable_gaussMatOfNoise (sd : Unit → Unit → ℝ) : Measurable (gaussMatOfNoise sd) := by
  unfold gaussMatOfNoise
  fun_prop

/-- The Gaussian law on one coordinate with variance one is a probability measure. -/
example : IsProbabilityMeasure (gaussMatLaw (fun _ _ : Unit => (1 : ℝ))) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_gaussMatOfNoise _).aemeasurable).2 inferInstance

/-- One site, one orbital, variance one: the block Gaussian law with `c_g = C_g = 1`. -/
example : M5.IsBlockGaussianLaw (⊥ : SimpleGraph Unit) 1 1 1 (gaussMatLaw fun _ _ => √1) :=
  ⟨fun _ _ => 1, fun _ _ => rfl, fun _ => by norm_num, fun _ _ h => h.elim, fun x y h => absurd (Subsingleton.elim x y) h,
    rfl⟩

example : exteriorEntries ({0} : Finset (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℂ) ⟨(1, 1), by decide⟩ = 1 := by
  simp [exteriorEntries]

example : IsMultiaffine (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) := by
  intro m hm i
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.support_monomial] at hm
  simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hm
  subst hm
  fin_cases i <;> simp

example : HasGroupDegreeAtMost (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) (fun _ => ()) 2 := by
  intro m hm j
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.support_monomial] at hm
  simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hm
  subst hm
  simp [Finsupp.support_add_eq]

example : IsProbabilityMeasure (stdGaussianVec (Fin 2)) := by
  unfold stdGaussianVec; infer_instance

example : gaussPolyNorm (1 : MvPolynomial (Fin 2) ℂ) = 1 := by
  have : IsProbabilityMeasure (stdGaussianVec (Fin 2)) := by unfold stdGaussianVec; infer_instance
  simp [gaussPolyNorm]

/-- The circular Gaussian law with covariance `0` is the Dirac mass at `0`. -/
example : circGaussianLaw (0 : Matrix (Fin 2) (Fin 2) ℂ) = Measure.dirac 0 := by
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin 2 × Bool => gaussianReal 0 1) := by infer_instance
  simp [circGaussianLaw]

end QD
