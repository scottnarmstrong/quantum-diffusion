module

public import QD.Defs.M2.Ito
public import QD.Defs.M1.Shifted
public import QD.Lib.Direction
public import QD.Lib.ModDirection
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Library: the continuation map and the adjoint coefficients

`ψ(u, X) = (1 - (s' - u) X S)⁻¹ X`: its derivative is `R Z R' - a R X S R X` in the direction `(a, Z)`, and its second derivative
in the direction `(0, Z)` is `2 (s' - u) R Z S R Z R'` ((6.9)); `1 - δXS` and `1 - δSX` are invertible together and
`(1 - δXS)⁻¹X = X(1 - δSX)⁻¹`. The coefficients of Lemma 6.1 at the adjoint resolvent are the adjoint coefficients, and `𝒳` is real
bilinear. (Moved from the proof of Lemma 6.2.)
-/

public section

open scoped Matrix ComplexConjugate Topology Matrix.Norms.L2Operator
open Filter
open QD.Lib QD.Lib.Direction

namespace QD.Lib.ContinuationMap


/-- `1 - δXS` and `1 - δSX` are invertible together, and then `(1 - δXS)⁻¹X = X(1 - δSX)⁻¹`. -/
lemma continuation_swap {n : Type*} [Fintype n] [DecidableEq n] (S : Matrix n n ℝ) (δ : ℝ) (X : Matrix n n ℂ)
    (h : IsUnit (1 - (δ : ℂ) • (X * cplx S))) :
    IsUnit (1 - (δ : ℂ) • (cplx S * X)) ∧ continuation S δ X = X * (1 - (δ : ℂ) • (cplx S * X))⁻¹ := by
  have hdet : (1 - (δ : ℂ) • (cplx S * X)).det = (1 - (δ : ℂ) • (X * cplx S)).det := by
    rw [← Matrix.mul_smul, ← Matrix.smul_mul, Matrix.det_one_sub_mul_comm, Matrix.smul_mul]
  have hu : IsUnit (1 - (δ : ℂ) • (cplx S * X)) := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet, ← Matrix.isUnit_iff_isUnit_det]
    exact h
  refine ⟨hu, ?_⟩
  have hcomm : (1 - (δ : ℂ) • (X * cplx S)) * X = X * (1 - (δ : ℂ) • (cplx S * X)) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc]
  have h1 := (Matrix.isUnit_iff_isUnit_det _).1 h
  have h2 := (Matrix.isUnit_iff_isUnit_det _).1 hu
  set A := 1 - (δ : ℂ) • (X * cplx S)
  set B := 1 - (δ : ℂ) • (cplx S * X)
  calc continuation S δ X = A⁻¹ * X * (B * B⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ h2, Matrix.mul_one]
        rfl
    _ = A⁻¹ * (A * X) * B⁻¹ := by rw [hcomm]; simp only [Matrix.mul_assoc]
    _ = X * B⁻¹ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h1, Matrix.one_mul]



section Cont

variable {Λ : Finset (Fin 3 → ℤ)} (S : Matrix Λ Λ ℝ) (s' : ℝ)

/-- The domain of the continuation: the pairs `(u, X)` at which `1 - (s' - u) X S` is invertible. -/
@[expose] def contSet : Set (ℝ × (Λ → Λ → ℂ)) :=
  {p | IsUnit (1 - ((s' - p.1 : ℝ) : ℂ) • (Matrix.of p.2 * cplx S))}

/-- The continuation as a function of the time and the entries. -/
@[expose] noncomputable def contMap (p : ℝ × (Λ → Λ → ℂ)) : Λ → Λ → ℂ :=
  Matrix.of.symm (continuation S (s' - p.1) (Matrix.of p.2))

/-- The entries of a site matrix, as a continuous linear equivalence. -/
private noncomputable def e : (Λ → Λ → ℂ) ≃L[ℝ] Matrix Λ Λ ℂ :=
  (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv

private noncomputable def arg (q : ℝ × (Λ → Λ → ℂ)) : Matrix Λ Λ ℂ :=
  1 - ((s' - q.1 : ℝ) : ℂ) • (e q.2 * cplx S)

private noncomputable def f (q : ℝ × (Λ → Λ → ℂ)) : Matrix Λ Λ ℂ :=
  Ring.inverse (arg S s' q) * e q.2

private lemma contDiff_arg : ContDiff ℝ 2 (arg S s') := by
  have h1 : ContDiff ℝ 2 fun q : ℝ × (Λ → Λ → ℂ) => ((s' - q.1 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_fst)
  have h2 : ContDiff ℝ 2 fun q : ℝ × (Λ → Λ → ℂ) => e q.2 :=
    (e (Λ := Λ)).toContinuousLinearMap.contDiff.comp contDiff_snd
  exact contDiff_const.sub (h1.smul (h2.mul contDiff_const))

lemma isOpen_contSet : IsOpen (contSet S s') :=
  (Units.isOpen (R := Matrix Λ Λ ℂ)).preimage (contDiff_arg S s').continuous

private lemma contDiffOn_f : ContDiffOn ℝ 2 (f S s') (contSet S s') := by
  intro q hq
  refine ContDiffAt.contDiffWithinAt (ContDiffAt.mul ?_ ?_)
  · obtain ⟨u, hu⟩ : IsUnit (arg S s' q) := hq
    have h : ContDiffAt ℝ 2 Ring.inverse (arg S s' q) := by
      rw [← hu]
      exact contDiffAt_ringInverse ℝ u
    exact h.comp q (contDiff_arg S s').contDiffAt
  · exact ((e (Λ := Λ)).toContinuousLinearMap.contDiff.comp contDiff_snd).contDiffAt

private lemma contMap_eq : contMap S s' = fun q => (e (Λ := Λ)).symm (f S s' q) := by
  funext q
  change Matrix.of.symm ((arg S s' q)⁻¹ * e q.2) = Matrix.of.symm (Ring.inverse (arg S s' q) * e q.2)
  rw [Matrix.nonsing_inv_eq_ringInverse]

lemma contDiffOn_contMap : ContDiffOn ℝ 2 (contMap S s') (contSet S s') := by
  rw [contMap_eq]
  exact (e (Λ := Λ)).symm.toContinuousLinearMap.contDiff.comp_contDiffOn (contDiffOn_f S s')

/-- Derivatives of the factor and of the continuation along a line. -/
private lemma line (p : ℝ × (Λ → Λ → ℂ)) (hp : p ∈ contSet S s') (a : ℝ) (Z : Λ → Λ → ℂ) :
    let R := Ring.inverse (arg S s' p)
    let A' := (a : ℂ) • (e p.2 * cplx S) - ((s' - p.1 : ℝ) : ℂ) • (e Z * cplx S)
    HasDerivAt (fun r : ℝ => Ring.inverse (arg S s' (p + r • (a, Z)))) (-(R * A' * R)) 0 ∧
      HasDerivAt (fun r : ℝ => f S s' (p + r • (a, Z))) (-(R * A' * R) * e p.2 + R * e Z) 0 := by
  intro R A'
  have hX : HasDerivAt (fun r : ℝ => e (p + r • (a, Z)).2) (e Z) 0 := by
    have h : (fun r : ℝ => e (p + r • (a, Z)).2) = fun r : ℝ => e p.2 + r • e Z := by
      funext r
      simp [map_add, map_smul]
    rw [h]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e Z)).const_add (e p.2)
  have hc : HasDerivAt (fun r : ℝ => ((s' - (p + r • (a, Z)).1 : ℝ) : ℂ)) (-(a : ℂ)) 0 := by
    have h : HasDerivAt (fun r : ℝ => s' - (p.1 + r * a)) (-a) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const a).const_add p.1).const_sub s'
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h).congr_deriv (by simp)
  have hA : HasDerivAt (fun r : ℝ => arg S s' (p + r • (a, Z))) A' 0 := by
    have h := (hc.smul (hX.mul_const (cplx S))).const_sub (1 : Matrix Λ Λ ℂ)
    refine h.congr_deriv ?_
    simp only [zero_smul, add_zero, neg_smul, A']
    abel
  have hR : HasDerivAt (fun r : ℝ => Ring.inverse (arg S s' (p + r • (a, Z)))) (-(R * A' * R)) 0 := by
    obtain ⟨u, hu⟩ : IsUnit (arg S s' p) := hp
    have h0 : arg S s' (p + (0 : ℝ) • (a, Z)) = ↑u := by rw [zero_smul, add_zero, hu]
    have hf := hasFDerivAt_ringInverse (𝕜 := ℝ) u
    rw [← h0] at hf
    refine (hf.comp_hasDerivAt (0 : ℝ) hA).congr_deriv ?_
    have hRu : (↑u⁻¹ : Matrix Λ Λ ℂ) = R := by
      change _ = Ring.inverse (arg S s' p)
      rw [← hu, Ring.inverse_unit]
    simp [hRu]
  refine ⟨hR, ?_⟩
  have h := hR.mul hX
  simp only [zero_smul, add_zero] at h
  exact h

variable (hswap : ∀ (δ : ℝ) (X : Matrix Λ Λ ℂ), IsUnit (1 - (δ : ℂ) • (X * cplx S)) →
  IsUnit (1 - (δ : ℂ) • (cplx S * X)) ∧ continuation S δ X = X * (1 - (δ : ℂ) • (cplx S * X))⁻¹)

include hswap in
/-- `R' = 1 + δ S R X`, the form of the right factor through the left one. -/
private lemma right_factor (δ : ℝ) (X : Matrix Λ Λ ℂ) (h : IsUnit (1 - (δ : ℂ) • (X * cplx S))) :
    contFactorRight S δ X = 1 + (δ : ℂ) • (cplx S * (contFactorLeft S δ X * X)) := by
  obtain ⟨hu, he⟩ := hswap δ X h
  have e1 : contFactorLeft S δ X * X = X * contFactorRight S δ X := he
  have e2 : (1 - (δ : ℂ) • (cplx S * X)) * contFactorRight S δ X = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, sub_eq_iff_eq_add, Matrix.mul_assoc] at e2
  rw [e1]
  exact e2

include hswap in
private lemma fderiv_f (p : ℝ × (Λ → Λ → ℂ)) (hp : p ∈ contSet S s') (a : ℝ) (Z : Λ → Λ → ℂ) :
    let X := Matrix.of p.2
    let R := contFactorLeft S (s' - p.1) X
    let R' := contFactorRight S (s' - p.1) X
    fderiv ℝ (f S s') p (a, Z) = R * Matrix.of Z * R' - (a : ℂ) • (R * X * cplx S * R * X) := by
  intro X R R'
  have hd : DifferentiableAt ℝ (f S s') p :=
    ((contDiffOn_f S s').contDiffAt ((isOpen_contSet S s').mem_nhds hp)).differentiableAt two_ne_zero
  have hl : HasDerivAt (fun r : ℝ => p + r • (a, Z)) (a, Z) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((a, Z) : ℝ × (Λ → Λ → ℂ))).const_add p
  have hd' : HasFDerivAt (f S s') (fderiv ℝ (f S s') p) (p + (0 : ℝ) • (a, Z)) := by
    rw [zero_smul, add_zero]
    exact hd.hasFDerivAt
  have h1 := hd'.comp_hasDerivAt (0 : ℝ) hl
  have h2 := (line S s' p hp a Z).2
  have hRi : Ring.inverse (arg S s' p) = R := (Matrix.nonsing_inv_eq_ringInverse _).symm
  have hR' : R' = 1 + ((s' - p.1 : ℝ) : ℂ) • (cplx S * (R * X)) := right_factor S hswap _ X hp
  rw [h1.unique h2, hRi, hR']
  change -(R * ((a : ℂ) • (X * cplx S) - ((s' - p.1 : ℝ) : ℂ) • (Matrix.of Z * cplx S)) * R) * X + R * Matrix.of Z =
    R * Matrix.of Z * (1 + ((s' - p.1 : ℝ) : ℂ) • (cplx S * (R * X))) - (a : ℂ) • (R * X * cplx S * R * X)
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.mul_one, Matrix.mul_assoc]
  abel

include hswap in
lemma fderiv_contMap (p : ℝ × (Λ → Λ → ℂ)) (hp : p ∈ contSet S s') (a : ℝ) (Z : Λ → Λ → ℂ) :
    let X := Matrix.of p.2
    let R := contFactorLeft S (s' - p.1) X
    let R' := contFactorRight S (s' - p.1) X
    fderiv ℝ (contMap S s') p (a, Z) =
      Matrix.of.symm (R * Matrix.of Z * R' - (a : ℂ) • (R * X * cplx S * R * X)) := by
  intro X R R'
  have hd : DifferentiableAt ℝ (f S s') p :=
    ((contDiffOn_f S s').contDiffAt ((isOpen_contSet S s').mem_nhds hp)).differentiableAt two_ne_zero
  have h : HasFDerivAt (contMap S s') ((e (Λ := Λ)).symm.toContinuousLinearMap.comp (fderiv ℝ (f S s') p)) p := by
    rw [contMap_eq]
    exact (e (Λ := Λ)).symm.toContinuousLinearMap.hasFDerivAt.comp p hd.hasFDerivAt
  rw [h.fderiv]
  exact congrArg (e (Λ := Λ)).symm (fderiv_f S s' hswap p hp a Z)

include hswap in
lemma fderiv_fderiv_contMap (p : ℝ × (Λ → Λ → ℂ)) (hp : p ∈ contSet S s') (Z : Λ → Λ → ℂ) :
    let X := Matrix.of p.2
    let R := contFactorLeft S (s' - p.1) X
    let R' := contFactorRight S (s' - p.1) X
    fderiv ℝ (fderiv ℝ (contMap S s')) p (0, Z) (0, Z) =
      Matrix.of.symm (((2 * (s' - p.1) : ℝ) : ℂ) • (R * Matrix.of Z * cplx S * R * Matrix.of Z * R')) := by
  intro X R R'
  set δ : ℂ := ((s' - p.1 : ℝ) : ℂ) with hδ
  set v : ℝ × (Λ → Λ → ℂ) := (0, Z) with hv
  have hn := (isOpen_contSet S s').mem_nhds hp
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (contMap S s')) p :=
    (((contDiffOn_contMap S s').contDiffAt hn).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hl : HasDerivAt (fun r : ℝ => p + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hd2' : HasFDerivAt (fderiv ℝ (contMap S s')) (fderiv ℝ (fderiv ℝ (contMap S s')) p) (p + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact hd2.hasFDerivAt
  have h1 : HasDerivAt (fun r : ℝ => fderiv ℝ (contMap S s') (p + r • v) v)
      (fderiv ℝ (fderiv ℝ (contMap S s')) p v v) 0 :=
    (ContinuousLinearMap.apply ℝ (Λ → Λ → ℂ) v).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hd2'.comp_hasDerivAt (0 : ℝ) hl)
  -- the first derivative along the line
  set Rr : ℝ → Matrix Λ Λ ℂ := fun r => Ring.inverse (arg S s' (p + r • v)) with hRr
  set G : ℝ → Matrix Λ Λ ℂ := fun r => Rr r * e Z + δ • (Rr r * e Z * cplx S * f S s' (p + r • v)) with hG
  have hev : (fun r : ℝ => (e (Λ := Λ)).symm (G r)) =ᶠ[𝓝 0] fun r => fderiv ℝ (contMap S s') (p + r • v) v := by
    have hmem : ∀ᶠ r : ℝ in 𝓝 0, p + r • v ∈ contSet S s' := by
      have : ContinuousAt (fun r : ℝ => p + r • v) 0 := hl.continuousAt
      refine this.preimage_mem_nhds ?_
      rwa [zero_smul, add_zero]
    filter_upwards [hmem] with r hr
    have hfst : (p + r • v).1 = p.1 := by simp [hv]
    rw [hv, fderiv_contMap S s' hswap _ (hv ▸ hr) 0 Z, ← hv, hfst, Complex.ofReal_zero, zero_smul, sub_zero,
      right_factor S hswap _ _ (hfst ▸ hr)]
    have hRi : Rr r = contFactorLeft S (s' - p.1) (Matrix.of (p + r • v).2) := by
      rw [← hfst]
      exact (Matrix.nonsing_inv_eq_ringInverse _).symm
    have hfr : f S s' (p + r • v) = Rr r * Matrix.of (p + r • v).2 := rfl
    change Matrix.of.symm (G r) = _
    simp only [hG, hfr, hRi, ← hδ, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_assoc]
    rfl
  have h2 := line S s' p hp 0 Z
  simp only [Complex.ofReal_zero, zero_smul, zero_sub] at h2
  obtain ⟨hR, hF⟩ := h2
  have hGd := (hR.mul_const (e Z)).add (((hR.mul_const (e Z)).mul_const (cplx S)).mul hF |>.const_smul δ)
  have h3 := (e (Λ := Λ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hGd
  have h4 := (h3.congr_of_eventuallyEq hev.symm).unique h1
  have hes : ∀ N : Matrix Λ Λ ℂ, (e (Λ := Λ)).symm.toContinuousLinearMap N = Matrix.of.symm N := fun _ => rfl
  rw [← h4, hes]
  refine congrArg (Matrix.of.symm : Matrix Λ Λ ℂ → Λ → Λ → ℂ) ?_
  have hX2 : e p.2 = X := rfl
  have hRi : Ring.inverse (arg S s' p) = R := (Matrix.nonsing_inv_eq_ringInverse _).symm
  have hf0 : f S s' p = R * X := by rw [f, hRi]; rfl
  have hZ : e Z = Matrix.of Z := rfl
  have hR' : R' = 1 + δ • (cplx S * (R * X)) := right_factor S hswap _ X hp
  have h2δ : ((2 * (s' - p.1) : ℝ) : ℂ) = δ + δ := by rw [hδ]; push_cast; ring
  simp only [zero_smul, add_zero, hRi, hf0, hZ, hR', h2δ, hX2, ← hδ, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul,
    Matrix.smul_mul, neg_neg, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc, smul_add,
    add_smul]
  abel

end Cont

/-! ### Adjoints and bilinearity -/

section Adjoints

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}


lemma isUnit_map_star {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (h : IsUnit A) :
    IsUnit (A.map star) := by
  rw [Matrix.isUnit_iff_isUnit_det] at h ⊢
  have e : A.map star = Aᴴᵀ := by ext; simp
  rw [e, Matrix.det_transpose, Matrix.det_conjTranspose]
  exact h.star

variable (S : Matrix Λ Λ ℝ) (s : ℝ) (G V H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)

lemma isUnit_one_sub_conjTranspose {c : ℝ} (h : IsUnit (1 - (c : ℂ) • (twoRes G G * cplx S))) :
    IsUnit (1 - (c : ℂ) • (twoRes Gᴴ Gᴴ * cplx S)) := by
  rw [twoRes_conjTranspose, ← one_sub_map_star]
  exact isUnit_map_star h

lemma resolventNoise_conjTranspose (ι : CubeDirection Λ M) :
    resolventNoise S s Gᴴ ι = (resolventNoise S s G ι)ᴴ := by
  rw [resolventNoise, resolventNoise, modDirection_conjTranspose S s G _ ((isHermitian_direction S ι).eq),
    Matrix.conjTranspose_neg]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma upsilonZero_conjTranspose (b : Root Λ) : upsilonZero S s Gᴴ b = (upsilonZero S s G b)ᴴ := by
  rw [upsilonZero, upsilonZero, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [modDirection_conjTranspose S s G _ ((isHermitian_direction S ι).eq), Matrix.conjTranspose_sub]
  simp only [Matrix.conjTranspose_mul, (isHermitian_direction S _).eq, Matrix.mul_assoc]

lemma rootTraceDrift_conjTranspose (b : Root Λ) : rootTraceDrift S s Gᴴ b = star (rootTraceDrift S s G b) := by
  have h : Gᴴ * (upsilonZero S s G b)ᴴ * Gᴴ = (G * upsilonZero S s G b * G)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [rootTraceDrift, rootTraceDrift, traceSolve_conjTranspose, upsilonZero_conjTranspose, h,
    siteTraces_conjTranspose, mulVec_star_map]

lemma upsilon_conjTranspose (b : Root Λ) : upsilon S s Gᴴ b = (upsilon S s G b)ᴴ := by
  rw [upsilon, upsilon, upsilonZero_conjTranspose, rootTraceDrift_conjTranspose, cplx_mulVec_star, orbDiag_star,
    Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]

lemma resolventDrift_conjTranspose : resolventDrift S s Gᴴ = (resolventDrift S s G)ᴴ := by
  rw [resolventDrift, resolventDrift]
  simp only [upsilon_conjTranspose, ← Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma inputTraceDrift_conjTranspose (hH : Hᴴ = H) :
    inputTraceDrift S s Gᴴ H = star (inputTraceDrift S s G H) := by
  rw [inputTraceDrift, inputTraceDrift, traceSolve_conjTranspose, sandwich_conjTranspose _ _ hH,
    siteTraces_conjTranspose, mulVec_star_map, star_neg]

lemma inputDrift_conjTranspose (hH : Hᴴ = H) : inputDrift S s Gᴴ H = (inputDrift S s G H)ᴴ := by
  rw [inputDrift, inputDrift, inputTraceDrift_conjTranspose S s G H hH, sub_smul_orbDiag_conjTranspose S H _ _ hH,
    Matrix.conjTranspose_neg]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- `𝒳` as a real bilinear map. -/
noncomputable def twoResLin : Matrix (Λ × Fin M) (Λ × Fin M) ℂ →ₗ[ℝ] Matrix (Λ × Fin M) (Λ × Fin M) ℂ →ₗ[ℝ]
    Matrix Λ Λ ℂ :=
  LinearMap.mk₂ ℝ twoRes
    (fun A A' B => by
      ext x y
      change (M : ℂ)⁻¹ * ∑ a, ∑ b, (A (x, a) (y, b) + A' (x, a) (y, b)) * B (y, b) (x, a) =
        (M : ℂ)⁻¹ * ∑ a, ∑ b, A (x, a) (y, b) * B (y, b) (x, a) +
          (M : ℂ)⁻¹ * ∑ a, ∑ b, A' (x, a) (y, b) * B (y, b) (x, a)
      simp only [add_mul, Finset.sum_add_distrib, mul_add])
    (fun c A B => by
      ext x y
      change (M : ℂ)⁻¹ * ∑ a, ∑ b, (c • A (x, a) (y, b)) * B (y, b) (x, a) =
        c • ((M : ℂ)⁻¹ * ∑ a, ∑ b, A (x, a) (y, b) * B (y, b) (x, a))
      simp only [smul_mul_assoc, ← Finset.smul_sum, mul_smul_comm])
    (fun A B B' => by
      ext x y
      change (M : ℂ)⁻¹ * ∑ a, ∑ b, A (x, a) (y, b) * (B (y, b) (x, a) + B' (y, b) (x, a)) =
        (M : ℂ)⁻¹ * ∑ a, ∑ b, A (x, a) (y, b) * B (y, b) (x, a) +
          (M : ℂ)⁻¹ * ∑ a, ∑ b, A (x, a) (y, b) * B' (y, b) (x, a)
      simp only [mul_add, Finset.sum_add_distrib])
    (fun c A B => by
      ext x y
      change (M : ℂ)⁻¹ * ∑ a, ∑ b, A (x, a) (y, b) * (c • B (y, b) (x, a)) =
        c • ((M : ℂ)⁻¹ * ∑ a, ∑ b, A (x, a) (y, b) * B (y, b) (x, a))
      simp only [mul_smul_comm, ← Finset.smul_sum])

lemma twoResLin_apply (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : twoResLin A B = twoRes A B := by
  simp only [twoResLin, LinearMap.mk₂_apply]

end Adjoints

end QD.Lib.ContinuationMap
