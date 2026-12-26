module

public import QD.Proofs.M8Corner.Gauss
public import QD.Lib.M6Path
public import QD.Lib.Walk
public import Mathlib.Probability.Independence.Basic
public import QD.Lib.Lattice

/-!
# Lemma 13.14: invariance of the law (H) under site unitaries

The time-one matrix is the image of independent standard Gaussians in the Brownian directions; its law depends only on the
covariance of its entries, which is invariant under conjugation by block diagonal unitaries.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix ComplexConjugate

namespace QD.M8Corner

section Covariance

variable {ι N : Type*} [Fintype ι] [Fintype N] [DecidableEq N]

/-- A real linear functional on matrices is a complex linear combination of the entries on Hermitian matrices. -/
lemma exists_coeff_hermitian (φ : (N → N → ℂ) →L[ℝ] ℝ) :
    ∃ c : N → N → ℂ, ∀ Z : Matrix N N ℂ, Z.IsHermitian → (φ Z : ℂ) = ∑ r, ∑ t, c r t * Z r t := by
  set E : N → N → ℂ → (N → N → ℂ) := fun r t z => Pi.single r (Pi.single t z) with hE
  set a : N → N → ℝ := fun r t => φ (E r t 1) with ha
  set b : N → N → ℝ := fun r t => φ (E r t Complex.I) with hb
  refine ⟨fun r t => ((a r t : ℂ) - Complex.I * b r t) / 2 + ((a t r : ℂ) + Complex.I * b t r) / 2, fun Z hZ => ?_⟩
  have h1 : ∀ r t (z : ℂ), φ (E r t z) = z.re * a r t + z.im * b r t := by
    intro r t z
    have e : E r t z = z.re • E r t 1 + z.im • E r t Complex.I := by
      simp only [hE, ← Pi.single_smul]
      rw [← Pi.single_add, ← Pi.single_add, Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
    rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h2 : (show N → N → ℂ from Z) = ∑ r, ∑ t, E r t (Z r t) := by
    have e1 : ∀ r, ∑ t, E r t (Z r t) = Pi.single r (Z r) := by
      intro r
      have h := map_sum (AddMonoidHom.single (fun _ : N => N → ℂ) r) (fun t => Pi.single t (Z r t)) Finset.univ
      rw [Finset.univ_sum_single (Z r)] at h
      exact h.symm
    simp_rw [e1]
    exact (Finset.univ_sum_single (show N → N → ℂ from Z)).symm
  have h3 : ∀ r t, (((Z r t).re * a r t + (Z r t).im * b r t : ℝ) : ℂ) =
      ((a r t : ℂ) - Complex.I * b r t) / 2 * Z r t + ((a r t : ℂ) + Complex.I * b r t) / 2 * Z t r := by
    intro r t
    have e : Z t r = conj (Z r t) := (hZ.apply t r).symm
    have hre := Complex.re_add_im (Z r t)
    have hc : conj (Z r t) = (Z r t).re - (Z r t).im * Complex.I := by
      apply Complex.ext <;> simp
    rw [e, hc]
    conv_rhs => enter [1, 2]; rw [← hre]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have h4 : φ Z = ∑ r, ∑ t, ((Z r t).re * a r t + (Z r t).im * b r t) := by
    change φ (show N → N → ℂ from Z) = _
    conv_lhs => rw [h2]
    rw [map_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [map_sum]; exact Finset.sum_congr rfl fun t _ => h1 r t _
  have h5 : ∑ r, ∑ t, ((a r t : ℂ) + Complex.I * b r t) / 2 * Z t r =
      ∑ r, ∑ t, ((a t r : ℂ) + Complex.I * b t r) / 2 * Z r t := Finset.sum_comm
  rw [h4, Complex.ofReal_sum]
  simp_rw [Complex.ofReal_sum, h3, add_mul, Finset.sum_add_distrib]
  rw [h5]

lemma sum_sq_eq_of_cov {X Y : ι → Matrix N N ℂ} (hX : ∀ i, (X i).IsHermitian) (hY : ∀ i, (Y i).IsHermitian)
    (h : ∀ r t u v, ∑ i, X i r t * X i u v = ∑ i, Y i r t * Y i u v) (φ : (N → N → ℂ) →L[ℝ] ℝ) :
    ∑ i, φ (X i) ^ 2 = ∑ i, φ (Y i) ^ 2 := by
  obtain ⟨c, hc⟩ := exists_coeff_hermitian φ
  have key : ∀ Z : ι → Matrix N N ℂ, (∀ i, (Z i).IsHermitian) →
      ((∑ i, φ (Z i) ^ 2 : ℝ) : ℂ) =
        ∑ r, ∑ t, ∑ u, ∑ v, c r t * c u v * ∑ i, Z i r t * Z i u v := by
    intro Z hZ
    have e : ∀ i, ((φ (Z i) ^ 2 : ℝ) : ℂ) = ∑ r, ∑ t, ∑ u, ∑ v, c r t * c u v * (Z i r t * Z i u v) := by
      intro i
      rw [Complex.ofReal_pow, hc _ (hZ i), sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [Complex.ofReal_sum, Finset.sum_congr rfl fun i _ => e i, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
  have h1 := key X hX
  rw [Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun v _ => by rw [h r t u v], ← key Y hY] at h1
  exact_mod_cast h1

/-- The linear map of the noise into the matrices with the directions `X`. -/
noncomputable def noiseMap (X : ι → Matrix N N ℂ) : EuclideanSpace ℝ ι →L[ℝ] (N → N → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x r t => ∑ i, (x i : ℂ) * X i r t
      map_add' := fun x y => by
        funext r t
        simp only [PiLp.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib, Pi.add_apply]
      map_smul' := fun a x => by
        funext r t
        simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum, Pi.smul_apply,
          Complex.real_smul, RingHom.id_apply] }

/-- Two Gaussian Hermitian matrices with the same covariance of entries have the same law. -/
lemma map_noise_eq_of_cov {X Y : ι → Matrix N N ℂ} (hX : ∀ i, (X i).IsHermitian) (hY : ∀ i, (Y i).IsHermitian)
    (h : ∀ r t u v, ∑ i, X i r t * X i u v = ∑ i, Y i r t * Y i u v) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (noiseMap X) = (stdGaussian (EuclideanSpace ℝ ι)).map (noiseMap Y) := by
  classical
  refine Measure.ext_of_charFunDual ?_
  funext φ
  rw [charFunDual_map, charFunDual_map, charFunDual_stdGaussian, charFunDual_stdGaussian]
  have e : ∀ Z : ι → Matrix N N ℂ, ‖φ.comp (noiseMap Z)‖ ^ 2 = ∑ i, φ (Z i) ^ 2 := by
    intro Z
    rw [(EuclideanSpace.basisFun ι ℝ).norm_dual]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : noiseMap Z (EuclideanSpace.basisFun ι ℝ i) = Z i := by
      funext r t
      change ∑ j, ((EuclideanSpace.basisFun ι ℝ i j : ℝ) : ℂ) * Z j r t = Z i r t
      simp only [EuclideanSpace.basisFun_apply, PiLp.single_apply, apply_ite (fun x : ℝ => (x : ℂ)),
        Complex.ofReal_one, Complex.ofReal_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
    rw [ContinuousLinearMap.comp_apply, e1]
  have e2 : ‖φ.comp (noiseMap X)‖ ^ 2 = ‖φ.comp (noiseMap Y)‖ ^ 2 := by
    rw [e, e, sum_sq_eq_of_cov hX hY h]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, e2]

end Covariance

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The law of the Brownian coordinates of the cube at time one: independent standard Gaussians. -/
lemma map_coords_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) :
    Measurable (fun ω => QD.Lib.M6Path.coords (Λ := Λ) W 1 ω) ∧
      P.map (fun ω => QD.Lib.M6Path.coords (Λ := Λ) W 1 ω) = stdGaussianVec (CubeDirection Λ M) := by
  obtain ⟨hP, hB, hind, hm, -⟩ := hW
  have hm1 : ∀ i, Measurable (W i 1) := fun i => (hm i 1).mono (ℱ.le 1) le_rfl
  refine ⟨Measurable.of_eval fun ι => hm1 _, ?_⟩
  have h1 : iIndepFun (fun (ι : CubeDirection Λ M) ω => W ι.toLattice 1 ω) P :=
    (hind.precomp QD.Lib.toLattice_injective).comp (fun _ f => f 1) fun _ => measurable_pi_apply 1
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map fun ι => (hm1 _).aemeasurable).1 h1
  refine h2.trans ?_
  unfold stdGaussianVec
  congr 1
  funext ι
  exact ((hB ι.toLattice).toIsPreBrownianReal.hasLaw_eval 1).map_eq

/-! ### Invariance under block diagonal unitaries -/

lemma sum_direction_entries (c : Cond) (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (r t u v : Λ × Fin M) :
    ∑ ι : CubeDirection Λ M, direction (walkMatrix c Λ) ι r t * direction (walkMatrix c Λ) ι u v =
      if u = t ∧ v = r then (walkMatrix c Λ r.1 t.1 : ℂ) / M else 0 := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ CubeDirection.root]
  rw [Finset.sum_congr rfl fun b _ => QD.Lib.Direction.sum_direction_mul (walkMatrix c Λ)
    (QD.Lib.Walk.walkMatrix_nonneg hc hdeg) QD.Lib.Walk.walkMatrix_symm b r t u v]
  split_ifs
  · have h := QD.Lib.Direction.sum_rootMatrix c (walkMatrix c Λ) fun x y hxy => by
      unfold walkMatrix
      rw [ite_eq_right hxy]
    have h1 := congrFun (congrFun h r.1) t.1
    rw [Matrix.sum_apply] at h1
    rw [← Finset.sum_div, ← Complex.ofReal_sum, h1]
  · exact Finset.sum_const_zero

/-- The covariance of the entries is invariant under a block diagonal unitary. -/
lemma sum_conj_direction_entries (c : Cond) (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (U : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hU : U * Uᴴ = 1) (hb : ∀ p q, p.1 ≠ q.1 → U p q = 0)
    (r t u v : Λ × Fin M) :
    ∑ ι : CubeDirection Λ M, (U * direction (walkMatrix c Λ) ι * Uᴴ) r t *
        (U * direction (walkMatrix c Λ) ι * Uᴴ) u v =
      if u = t ∧ v = r then (walkMatrix c Λ r.1 t.1 : ℂ) / M else 0 := by
  set S := walkMatrix c Λ with hS
  have e : ∀ (ι : CubeDirection Λ M) (r t : Λ × Fin M), (U * direction S ι * Uᴴ) r t =
      ∑ q : (Λ × Fin M) × (Λ × Fin M), U r q.1 * conj (U t q.2) * direction S ι q.1 q.2 := by
    intro ι r t
    rw [Fintype.sum_prod_type_right, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def]
    ring
  have h1 : ∑ ι : CubeDirection Λ M, (U * direction S ι * Uᴴ) r t * (U * direction S ι * Uᴴ) u v =
      ∑ q : (Λ × Fin M) × (Λ × Fin M), (S r.1 t.1 : ℂ) / M * (U r q.1 * conj (U v q.1)) *
        (U u q.2 * conj (U t q.2)) := by
    simp_rw [e, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    have h2 : ∀ q' : (Λ × Fin M) × (Λ × Fin M), ∑ ι : CubeDirection Λ M,
        U r q.1 * conj (U t q.2) * direction S ι q.1 q.2 * (U u q'.1 * conj (U v q'.2) * direction S ι q'.1 q'.2) =
        if q' = (q.2, q.1) then U r q.1 * conj (U t q.2) * (U u q.2 * conj (U v q.1)) * ((S q.1.1 q.2.1 : ℂ) / M)
        else 0 := by
      intro q'
      have h3 := sum_direction_entries c hc hdeg q.1 q.2 q'.1 q'.2
      rw [← hS] at h3
      rw [Finset.sum_congr rfl fun ι _ => mul_mul_mul_comm (U r q.1 * conj (U t q.2)) (direction S ι q.1 q.2)
        (U u q'.1 * conj (U v q'.2)) (direction S ι q'.1 q'.2), ← Finset.mul_sum, h3]
      by_cases h : q' = (q.2, q.1)
      · subst h
        rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl]
      · rw [ite_eq_right h, ite_eq_right, mul_zero]
        exact fun h' => h (Prod.ext h'.1 h'.2)
    rw [Finset.sum_congr rfl fun q' _ => h2 q', Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _)]
    by_cases h4 : r.1 = q.1.1
    · by_cases h5 : t.1 = q.2.1
      · rw [h4, h5]
        ring
      · rw [hb t q.2 h5]
        simp
    · rw [hb r q.1 h4]
      simp
  have h6 : ∀ r v : Λ × Fin M, ∑ a, U r a * conj (U v a) = if r = v then 1 else 0 := by
    intro r v
    have := congrFun (congrFun hU r) v
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  rw [h1, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, h6]
  by_cases h : u = t ∧ v = r
  · rw [ite_eq_left h, ite_eq_left h.2.symm, ite_eq_left h.1, mul_one, mul_one]
  · rw [ite_eq_right h]
    rcases not_and_or.1 h with h | h
    · rw [ite_eq_right h, mul_zero]
    · rw [ite_eq_right (Ne.symm h), mul_zero, zero_mul]

/-- The law (H) is invariant under conjugation by a block diagonal unitary. -/
lemma map_input_conj (c : Cond) (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (U : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hU : U * Uᴴ = 1) (hb : ∀ p q, p.1 ≠ q.1 → U p q = 0)
    {E : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)} (hE : MeasurableSet E) :
    stdGaussianVec (CubeDirection Λ M) {g | U * QD.Lib.M6Path.input (walkMatrix c Λ) g * Uᴴ ∈ E} =
      stdGaussianVec (CubeDirection Λ M) {g | QD.Lib.M6Path.input (walkMatrix c Λ) g ∈ E} := by
  set X : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ι => direction (walkMatrix c Λ) ι with hX
  set Y : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ι => U * X ι * Uᴴ with hY
  have hXh : ∀ ι, (X ι).IsHermitian := fun ι => QD.Lib.Direction.isHermitian_direction _ ι
  have hYh : ∀ ι, (Y ι).IsHermitian := fun ι => Matrix.isHermitian_mul_mul_conjTranspose U (hXh ι)
  have h := map_noise_eq_of_cov hYh hXh fun r t u v => by
    rw [sum_conj_direction_entries c hc hdeg U hU hb, sum_direction_entries c hc hdeg]
  have e1 : ∀ g : CubeDirection Λ M → ℝ,
      (noiseMap X (WithLp.toLp 2 g) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) =
        QD.Lib.M6Path.input (walkMatrix c Λ) g := by
    intro g
    ext r t
    rw [QD.Lib.M6Path.input, Matrix.sum_apply]
    rfl
  have e2 : ∀ g : CubeDirection Λ M → ℝ,
      (noiseMap Y (WithLp.toLp 2 g) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) =
        U * QD.Lib.M6Path.input (walkMatrix c Λ) g * Uᴴ := by
    intro g
    rw [QD.Lib.M6Path.input, Matrix.mul_sum, Matrix.sum_mul]
    ext r t
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    rfl
  have key : ∀ Z : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      stdGaussianVec (CubeDirection Λ M)
          {g | (noiseMap Z (WithLp.toLp 2 g) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) ∈ E} =
        (stdGaussian (EuclideanSpace ℝ (CubeDirection Λ M))).map (noiseMap Z) E := by
    intro Z
    have hE' : MeasurableSet (α := Λ × Fin M → Λ × Fin M → ℂ) E := hE
    have hm : Measurable (noiseMap Z) := (noiseMap Z).continuous.measurable
    rw [← map_pi_eq_stdGaussian, Measure.map_map hm (by fun_prop), Measure.map_apply (hm.comp (by fun_prop)) hE']
    rfl
  have h' : (stdGaussian (EuclideanSpace ℝ (CubeDirection Λ M))).map (noiseMap Y) E =
      (stdGaussian (EuclideanSpace ℝ (CubeDirection Λ M))).map (noiseMap X) E :=
    congrFun (congrArg (fun μ : Measure (Λ × Fin M → Λ × Fin M → ℂ) => (μ : Set _ → ℝ≥0∞)) h) E
  have eY : {g : CubeDirection Λ M → ℝ | U * QD.Lib.M6Path.input (walkMatrix c Λ) g * Uᴴ ∈ E} =
      {g | (noiseMap Y (WithLp.toLp 2 g) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) ∈ E} := by
    ext g
    exact Iff.of_eq (congrArg (· ∈ E) (e2 g)).symm
  have eX : {g : CubeDirection Λ M → ℝ | (noiseMap X (WithLp.toLp 2 g) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) ∈ E} =
      {g | QD.Lib.M6Path.input (walkMatrix c Λ) g ∈ E} := by
    ext g
    exact Iff.of_eq (congrArg (· ∈ E) (e1 g))
  rw [eY, ← eX]
  exact (key Y).trans (h'.trans (key X).symm)

end QD.M8Corner
