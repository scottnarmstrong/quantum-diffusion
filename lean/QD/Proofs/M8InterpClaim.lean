module

public import QD.Statements.M8.M8InterpClaim
public import QD.Lib.SchurComplement
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Instances.Matrix

/-!
# `M8InterpClaim`: the interpolation row and its derivative in a diagonal entry

§13.7. The derivative is read off the exact identity `w_i(u) = w_i - u w_b(u) G'_{bi}`, which
follows from the resolvent identity `G(u) = G - G(u) (u E_bb) G` and `w_{𝓔₀}(u) = 0`.
-/

public section

open scoped Matrix
open Filter Topology

namespace QD.M8InterpClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M p : ℕ} {η : ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
  {A : Matrix (Fin (p + 1)) (Λ × Fin M) ℂ} {𝓔₀ : Fin p → Λ × Fin M}

/-- The first `p` rows of `AΦ`. -/
@[expose] noncomputable def topRows (η : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (A : Matrix (Fin (p + 1)) (Λ × Fin M) ℂ) :
    Matrix (Fin p) (Λ × Fin M) ℂ :=
  (A * (((Real.sqrt η : ℝ) : ℂ) • G)).submatrix Fin.castSucc id

/-- The last row of `AΦ`. -/
@[expose] noncomputable def lastRow (η : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (A : Matrix (Fin (p + 1)) (Λ × Fin M) ℂ) :
    Λ × Fin M → ℂ :=
  (A * (((Real.sqrt η : ℝ) : ℂ) • G)) (Fin.last p)

/-- The interpolation coefficients. -/
@[expose] noncomputable def coeff (η : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (A : Matrix (Fin (p + 1)) (Λ × Fin M) ℂ)
    (𝓔₀ : Fin p → Λ × Fin M) : Fin p → ℂ :=
  (lastRow η G A ∘ 𝓔₀) ᵥ* ((topRows η G A).submatrix id 𝓔₀)⁻¹

lemma interpRow_eq : M8.interpRow η G A 𝓔₀ = lastRow η G A - coeff η G A 𝓔₀ ᵥ* topRows η G A := rfl

/-- The row vector `(-coeff, 1)` applied to `A`. -/
noncomputable def combRow (A : Matrix (Fin (p + 1)) (Λ × Fin M) ℂ) (c : Fin p → ℂ) : Λ × Fin M → ℂ :=
  (Fin.snoc (-c) 1 : Fin (p + 1) → ℂ) ᵥ* A

lemma combRow_vecMul (c : Fin p → ℂ) :
    combRow A c ᵥ* (((Real.sqrt η : ℝ) : ℂ) • G) = lastRow η G A - c ᵥ* topRows η G A := by
  rw [combRow, Matrix.vecMul_vecMul]
  funext i
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Pi.neg_apply, neg_mul,
    Finset.sum_neg_distrib, one_mul, Pi.sub_apply, lastRow, topRows, Matrix.submatrix_apply, id_eq]
  ring

lemma interpRow_pivot (h : IsUnit ((topRows η G A).submatrix id 𝓔₀)) (j : Fin p) :
    M8.interpRow η G A 𝓔₀ (𝓔₀ j) = 0 := by
  have h1 : coeff η G A 𝓔₀ ᵥ* (topRows η G A).submatrix id 𝓔₀ = lastRow η G A ∘ 𝓔₀ := by
    rw [coeff, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 h), Matrix.vecMul_one]
  have h2 := congrFun h1 j
  rw [interpRow_eq, Pi.sub_apply, sub_eq_zero]
  exact h2.symm

/-- The exact identity `w_i(G₁) = w_i(G) - u w_b(G₁) G'_{bi}` when `G₁ = G - G₁ (u E_bb) G`. -/
lemma interpRow_perturb {G₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {u : ℂ} {b : Λ × Fin M}
    (hG : ∀ a i, G₁ a i = G a i - u * G₁ a b * G b i)
    (h : IsUnit ((topRows η G A).submatrix id 𝓔₀)) (h₁ : IsUnit ((topRows η G₁ A).submatrix id 𝓔₀)) (i : Λ × Fin M) :
    M8.interpRow η G₁ A 𝓔₀ i =
      M8.interpRow η G A 𝓔₀ i - u * M8.interpRow η G₁ A 𝓔₀ b * M8.interpResolvent η G A 𝓔₀ b i := by
  set s : ℂ := ((Real.sqrt η : ℝ) : ℂ) with hs
  set d : Fin p → ℂ := coeff η G A 𝓔₀ - coeff η G₁ A 𝓔₀ with hd
  set v := combRow A (coeff η G₁ A 𝓔₀) with hv
  set t := M8.interpRow η G₁ A 𝓔₀ b with ht
  have hw₁ : ∀ i, M8.interpRow η G₁ A 𝓔₀ i = s * (v ᵥ* G₁) i := by
    intro i
    rw [interpRow_eq, ← combRow_vecMul, ← hs, ← hv, Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul]
  have hvG : ∀ i, (v ᵥ* G₁) i = (v ᵥ* G) i - u * (v ᵥ* G₁) b * G b i := by
    intro i
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hG a i]
    ring
  have hsv : ∀ i, s * (v ᵥ* G) i = M8.interpRow η G A 𝓔₀ i + (d ᵥ* topRows η G A) i := by
    intro i
    have := congrFun (combRow_vecMul (η := η) (G := G) (A := A) (coeff η G₁ A 𝓔₀)) i
    rw [← hs, ← hv, Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul] at this
    rw [this, interpRow_eq, hd, Matrix.sub_vecMul]
    simp only [Pi.sub_apply]
    ring
  have key : ∀ i, M8.interpRow η G₁ A 𝓔₀ i =
      M8.interpRow η G A 𝓔₀ i + (d ᵥ* topRows η G A) i - u * t * G b i := by
    intro i
    rw [← hsv, ht, hw₁ i, hw₁ b, hvG i]
    ring
  have hdN : d ᵥ* (topRows η G A).submatrix id 𝓔₀ = (u * t) • (G b ∘ 𝓔₀) := by
    funext j
    have := key (𝓔₀ j)
    rw [interpRow_pivot h₁, interpRow_pivot h, zero_add] at this
    have e : (d ᵥ* (topRows η G A).submatrix id 𝓔₀) j = (d ᵥ* topRows η G A) (𝓔₀ j) := rfl
    rw [e, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    linear_combination -this
  have hdv : d = (u * t) • ((G b ∘ 𝓔₀) ᵥ* ((topRows η G A).submatrix id 𝓔₀)⁻¹) := by
    rw [← Matrix.smul_vecMul, ← hdN, Matrix.vecMul_vecMul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 h), Matrix.vecMul_one]
  have hR : M8.interpResolvent η G A 𝓔₀ b i =
      G b i - (((G b ∘ 𝓔₀) ᵥ* ((topRows η G A).submatrix id 𝓔₀)⁻¹) ᵥ* topRows η G A) i := by
    have e : M8.interpResolvent η G A 𝓔₀ =
        G - G.submatrix id 𝓔₀ * ((topRows η G A).submatrix id 𝓔₀)⁻¹ * topRows η G A := rfl
    rw [e, Matrix.sub_apply, Matrix.mul_apply_eq_vecMul]
    rfl
  rw [key i, hdv, Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul, hR]
  ring

/-- Continuity of one entry of the interpolation row in the matrix `G`, where the pivot matrix is invertible. -/
lemma continuousAt_interpRow (h : IsUnit ((topRows η G A).submatrix id 𝓔₀)) (i : Λ × Fin M) :
    ContinuousAt (fun X => M8.interpRow η X A 𝓔₀ i) G := by
  have hΦ : Continuous fun X : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => A * (((Real.sqrt η : ℝ) : ℂ) • X) :=
    continuous_const.matrix_mul (continuous_const_smul _)
  have htop : Continuous fun X => topRows η X A := hΦ.matrix_submatrix _ _
  have hlast : Continuous fun X => lastRow η X A := (continuous_apply (Fin.last p)).comp hΦ
  have hN : Continuous fun X => (topRows η X A).submatrix id 𝓔₀ := htop.matrix_submatrix _ _
  have hinv : ContinuousAt (fun X => ((topRows η X A).submatrix id 𝓔₀)⁻¹) G := by
    refine (continuousAt_matrix_inv _ ?_).comp (f := fun X => (topRows η X A).submatrix id 𝓔₀) hN.continuousAt
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).1 h).ne_zero
  have hc : ContinuousAt (fun X => coeff η X A 𝓔₀) G := by
    refine continuousAt_pi.2 fun j => ?_
    simp only [coeff, Matrix.vecMul, dotProduct, Function.comp_apply]
    refine tendsto_finsetSum _ fun k _ => ?_
    exact ((continuous_apply (𝓔₀ k)).comp hlast).continuousAt.mul
      ((continuous_apply_apply k j).continuousAt.comp hinv)
  simp only [interpRow_eq, Pi.sub_apply, Matrix.vecMul, dotProduct]
  refine ((continuous_apply i).comp hlast).continuousAt.sub (tendsto_finsetSum _ fun j _ => ?_)
  exact ((continuous_apply j).continuousAt.comp hc).mul ((htop.matrix_elem j i).continuousAt)

/-- `M8InterpClaim`, §13.7. -/
theorem proof : QD.M8InterpClaim.Stmt := by
  intro Λ M H E η hH hη p A 𝓔₀ z G hunit w
  have hunit' : IsUnit ((topRows η G A).submatrix id 𝓔₀) := hunit
  refine ⟨fun j => interpRow_pivot hunit' j, fun b i => ?_⟩
  set e : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
    fun u => Matrix.diagonal (fun q => if q = b then (u : ℂ) else 0) with he
  set R : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun u => matResolvent (H + e u) z with hR
  have hz : 0 < z.im := by simpa [z] using hη
  have hK : ∀ u : ℝ, IsUnit (H + e u - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)).det := by
    intro u
    have hd : (e u).IsHermitian := by
      refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
      funext q
      by_cases hq : q = b <;> simp [hq]
    exact (Matrix.isUnit_iff_isUnit_det _).1 (QD.Lib.SchurComplement.isUnit_sub_smul (hH.add hd) hz)
  have he0 : e 0 = 0 := by simp [he]
  have hR0 : R 0 = G := by simp [hR, he0, G]
  have hRc : ContinuousAt R 0 := by
    have hA : Continuous fun u : ℝ => H + e u - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
      refine (continuous_const.add (Continuous.matrix_diagonal (continuous_pi fun q => ?_))).sub continuous_const
      by_cases hq : q = b
      · simpa only [hq, ite_true] using Complex.continuous_ofReal
      · simpa only [hq, ite_false] using continuous_const
    refine (continuousAt_matrix_inv _ ?_).comp (f := fun u : ℝ => H + e u - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))
      hA.continuousAt
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (hK 0).ne_zero
  have hpert : ∀ (u : ℝ) a i, R u a i = G a i - (u : ℂ) * R u a b * G b i := by
    intro u a i
    have h1 : R u * (H + e u - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) = 1 := Matrix.nonsing_inv_mul _ (hK u)
    have h2 : (H - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) * G = 1 := by
      have := Matrix.mul_nonsing_inv _ (hK 0)
      rw [he0, add_zero] at this
      exact this
    have h3 : R u = G - R u * e u * G := by
      have h4 : R u * (H - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) = 1 - R u * e u := by
        rw [show H - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) =
          H + e u - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) - e u by abel, Matrix.mul_sub, h1]
      have h5 := congrArg (· * G) h4
      simp only [Matrix.mul_assoc, h2, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul] at h5
      rw [Matrix.mul_assoc]
      exact h5
    conv_lhs => rw [h3]
    rw [Matrix.sub_apply, Matrix.mul_apply, Finset.sum_eq_single b]
    · simp [he, mul_comm]
    · intro c _ hc
      simp [he, hc]
    · simp
  have hRu : ∀ᶠ u in 𝓝 (0 : ℝ), IsUnit ((topRows η (R u) A).submatrix id 𝓔₀) := by
    have hdet : ContinuousAt (fun u => ((topRows η (R u) A).submatrix id 𝓔₀).det) 0 := by
      have hc : Continuous fun X : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => ((topRows η X A).submatrix id 𝓔₀).det :=
        (((continuous_const.matrix_mul (continuous_const_smul _)).matrix_submatrix _ _).matrix_submatrix _ _).matrix_det
      exact hc.continuousAt.comp hRc
    have h0 : ((topRows η (R 0) A).submatrix id 𝓔₀).det ≠ 0 := by
      rw [hR0]
      exact ((Matrix.isUnit_iff_isUnit_det _).1 hunit').ne_zero
    filter_upwards [hdet.eventually_ne h0] with u hu
    exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hu)
  set f : ℝ → ℂ := fun u => M8.interpRow η (R u) A 𝓔₀ b with hf
  set g := M8.interpResolvent η G A 𝓔₀ b i with hg
  have hfc : ContinuousAt f 0 := by
    have : ContinuousAt (fun X => M8.interpRow η X A 𝓔₀ b) (R 0) := by
      rw [hR0]
      exact continuousAt_interpRow hunit' b
    exact this.comp hRc
  have hf0 : f 0 = w b := by simp only [hf, hR0, w]
  have hmul : HasDerivAt (fun u : ℝ => (u : ℂ) * f u) (f 0) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine (hfc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu
    simp [hu']
  have hfin := ((hmul.mul_const g).const_sub (w i))
  rw [hf0] at hfin
  refine hfin.congr_of_eventuallyEq ?_
  filter_upwards [hRu] with u hu
  exact interpRow_perturb (hpert u) hunit' hu i

end QD.M8InterpClaim
