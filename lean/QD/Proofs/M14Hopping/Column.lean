module

public import QD.Proofs.M14Hopping.Form
public import QD.Defs.M5.Gaussian
public import QD.Defs.Model.Semicircle
public import QD.Lib.CircBall
public import QD.Lib.Resample
public import QD.Lib.MeasurableFrame

/-!
# Lemma 19.7: one net vector ((19.5))

proof of Lemma 19.7. The block `H_{ab}` of the hopping between two shells is independent of the exterior
data: conditionally on them, `H_{ab} w` is a circular Gaussian vector (`measure_block_le`), and the conditional bound is
integrated by resampling the entries which meet the ball (`measure_cond_le`). The exterior form is `extForm`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder ENNReal
open QD.Lib.ComplexQuadForm

namespace QD.M14Hopping

variable {ι T R : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T] [Fintype R] [DecidableEq R]

/-- The small-ball bound for `‖Υ H_{ab} w‖²`, where `Υ^* Υ = C` is fixed. -/
lemma measure_block_le (hGB : QD.GaussBallClaim.Stmt) (sd : ι → ι → ℝ) {a : T → ι} {b : R → ι}
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ r c, a r ≠ b c) {C : Matrix T T ℂ}
    (hC : C.PosSemidef) {K : Finset T} {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} (hτ : 0 < τ) (hfr : HasFrame C K n τ)
    (w : R → ℂ) {s : ℝ} (hs : 0 < s) (hsd : ∀ r ∈ K, s ≤ ∑ c, sd (a r) (b c) ^ 2 * ‖w c‖ ^ 2) {ε : ℝ}
    (hε : 0 ≤ ε) :
    gaussMatLaw sd {H | qf C (H.submatrix a b *ᵥ w) ≤ ε} ≤
      ENNReal.ofReal ((Real.exp 1 * ε / (n * (s * τ))) ^ n) := by
  classical
  obtain ⟨F, dv, hF, hFK, hFC, hdv⟩ := hfr
  have hdv0 : ∀ i, 0 < dv i := fun i => hτ.trans_le (hdv i)
  set M₀ : Matrix T (T × R) ℂ :=
    Matrix.of fun r k => if r = k.1 then (sd (a r) (b k.2) : ℂ) * w k.2 else 0 with hM₀
  set σ : T → ℝ := fun r => ∑ c, sd (a r) (b c) ^ 2 * ‖w c‖ ^ 2 with hσ
  have hMM : M₀ * M₀ᴴ = Matrix.diagonal (fun r => (σ r : ℂ)) := by
    ext r r'
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
    · by_cases h : r = r'
      · subst h
        rw [Matrix.diagonal_apply_eq, hσ, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [hM₀, Matrix.conjTranspose_apply, Matrix.of_apply, ite_true]
        rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs]
      · rw [Matrix.diagonal_apply_ne _ h]
        refine Finset.sum_eq_zero fun c _ => ?_
        simp [hM₀, Ne.symm h]
    · intro t _ ht
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [hM₀, Ne.symm ht]
    · exact fun h => absurd (Finset.mem_univ _) h
  set f : Matrix ι ι ℂ → (T × R → ℂ) := fun H k => H (a k.1) (b k.2) with hf
  set E : Set (T × R → ℂ) := {ζ | qf C ((Matrix.of fun r c => ζ (r, c)) *ᵥ w) ≤ ε} with hE
  have hfm : Measurable f :=
    Measurable.of_eval fun k => (measurable_pi_apply (b k.2)).comp (measurable_pi_apply (a k.1))
  have hEm : MeasurableSet E := by
    have h : Continuous fun ζ : T × R → ℂ => qf C ((Matrix.of fun r c => ζ (r, c)) *ᵥ w) := by
      have h1 : Continuous fun ζ : T × R → ℂ => (Matrix.of fun r c => ζ (r, c)) *ᵥ w :=
        Continuous.matrix_mulVec (continuous_matrix fun r c => continuous_apply (r, c)) continuous_const
      unfold qf
      exact Complex.continuous_re.comp (h1.star.dotProduct (Continuous.matrix_mulVec continuous_const h1))
    exact measurableSet_le h.measurable measurable_const
  have hinj : Function.Injective
      (Sum.elim (fun k : T × R => (a k.1, b k.2)) (fun k : T × R => (b k.2, a k.1))) := by
    rintro (k | k) (l | l) h <;> simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
    · exact congrArg Sum.inl (Prod.ext (ha h.1) (hb h.2))
    · exact absurd h.1 (hab _ _)
    · exact absurd h.1.symm (hab _ _)
    · exact congrArg Sum.inr (Prod.ext (ha h.2) (hb h.1))
  have hgm : Measurable fun (ξ : T × R → ℂ) k => (sd (a k.1) (b k.2) : ℂ) * ξ k :=
    Measurable.of_eval fun k => (measurable_pi_apply k).const_mul _
  have hlaw := QD.Lib.CircBall.map_entries sd (a := fun k : T × R => a k.1) (b := fun k : T × R => b k.2) hinj
  have hev : {H : Matrix ι ι ℂ | qf C (H.submatrix a b *ᵥ w) ≤ ε} = f ⁻¹' E := rfl
  rw [hev, ← Measure.map_apply hfm hEm, hlaw, Measure.map_apply hgm hEm]
  set Z : Matrix (Fin n) (T × R) ℂ := frameMap C F dv * M₀ with hZ
  have hsub : (fun (ξ : T × R → ℂ) k => (sd (a k.1) (b k.2) : ℂ) * ξ k) ⁻¹' E ⊆
      {ξ | ∑ i, ‖(Z *ᵥ ξ) i‖ ^ 2 ≤ ε} := by
    intro ξ hξ
    have e : (Matrix.of fun r c => (sd (a r) (b c) : ℂ) * ξ (r, c)) *ᵥ w = M₀ *ᵥ ξ := by
      funext r
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hM₀, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single r]
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [ite_eq_left rfl]
        ring
      · intro t _ ht
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [ite_eq_right (Ne.symm ht), zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
    change qf C ((Matrix.of fun r c => (sd (a r) (b c) : ℂ) * ξ (r, c)) *ᵥ w) ≤ ε at hξ
    rw [e] at hξ
    change ∑ i, ‖(Z *ᵥ ξ) i‖ ^ 2 ≤ ε
    rw [hZ, ← Matrix.mulVec_mulVec]
    exact (frame_bound hC hdv0 hFC _).trans hξ
  refine (measure_mono hsub).trans ?_
  refine QD.Lib.CircBall.ball_bound hGB hn Z (mul_pos hs hτ) ?_ hε
  exact frame_gram hC.isHermitian hF hFK hFC hs.le hτ hdv M₀ hMM
    (fun r => Finset.sum_nonneg fun c _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hsd

/-- **One net vector** ((19.5), integrated): the block `H_{ab}` is independent of the form `C H`. -/
lemma measure_cond_le (hGB : QD.GaussBallClaim.Stmt) (sd : ι → ι → ℝ) {a : T → ι} {b : R → ι}
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ r c, a r ≠ b c) {S : Finset (ι × ι)}
    (hS : ∀ p q, (p, q) ∈ S → (q, p) ∈ S) (hSab : ∀ r c, (a r, b c) ∈ S) {C : Matrix ι ι ℂ → Matrix T T ℂ}
    (hCm : Measurable C) (hCS : ∀ H' H, C (QD.Lib.Resample.mixSet S H' H) = C H) {K : Finset T} {n : ℕ} (hn : 1 ≤ n)
    {τ : ℝ} (hτ : 0 < τ) (w : R → ℂ) {s : ℝ} (hs : 0 < s)
    (hsd : ∀ r ∈ K, s ≤ ∑ c, sd (a r) (b c) ^ 2 * ‖w c‖ ^ 2) {ε : ℝ} (hε : 0 ≤ ε) :
    gaussMatLaw sd {H | (C H).PosSemidef ∧ HasFrame (C H) K n τ ∧ qf (C H) (H.submatrix a b *ᵥ w) ≤ ε} ≤
      ENNReal.ofReal ((Real.exp 1 * ε / (n * (s * τ))) ^ n) := by
  classical
  set B : Set (Matrix ι ι ℂ) := {H | qf (C H) (H.submatrix a b *ᵥ w) ≤ ε} with hB
  have hBm : MeasurableSet B := by
    have hC' : ∀ i j, Measurable fun H => C H i j := fun i j => QD.Lib.MeasurableFrame.measurable_entry hCm i j
    have hx : ∀ r, Measurable fun H : Matrix ι ι ℂ => (H.submatrix a b *ᵥ w) r := fun r => by
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      exact Finset.measurable_sum _ fun c _ =>
        ((measurable_pi_apply (b c)).comp (measurable_pi_apply (a r))).mul_const _
    refine measurableSet_le ?_ measurable_const
    unfold qf
    refine Complex.measurable_re.comp ?_
    refine Finset.measurable_sum _ fun i _ => ?_
    refine (continuous_star.measurable.comp (hx i)).mul ?_
    exact Finset.measurable_sum _ fun j _ => (hC' i j).mul (hx j)
  refine (measure_mono ?_).trans (QD.Lib.Resample.measure_small_mixSet sd hS hBm
    (ENNReal.ofReal ((Real.exp 1 * ε / (n * (s * τ))) ^ n)))
  rintro H ⟨hpos, hfr, hq⟩
  refine ⟨?_, hq⟩
  have e : {H' | QD.Lib.Resample.mixSet S H' H ∈ B} = {H' | qf (C H) (H'.submatrix a b *ᵥ w) ≤ ε} := by
    ext H'
    have h1 : (QD.Lib.Resample.mixSet S H' H).submatrix a b = H'.submatrix a b := by
      ext r c
      simp [QD.Lib.Resample.mixSet, hSab r c]
    simp only [hB, Set.mem_ofPred_eq, hCS, h1]
  rw [e]
  exact measure_block_le hGB sd ha hb hab hpos hn hτ hfr w hs hsd hε

/-! ### The exterior form -/

/-- `(Im G^e)` on the coordinates `e`: the form of the resolvent of `H` with the coordinates `𝓑` deleted. -/
noncomputable def extForm (z : ℂ) (𝓑 : Finset ι) (e : T → (𝓑ᶜ : Finset ι)) (H : Matrix ι ι ℂ) : Matrix T T ℂ :=
  matImPart ((deletedResolvent H z 𝓑).submatrix e e)

omit [DecidableEq T] in
lemma measurable_extForm (z : ℂ) (𝓑 : Finset ι) (e : T → (𝓑ᶜ : Finset ι)) : Measurable (extForm z 𝓑 e) := by
  have h1 : Measurable fun H : Matrix ι ι ℂ => compress H 𝓑ᶜ - z • (1 : Matrix (𝓑ᶜ : Finset ι) (𝓑ᶜ : Finset ι) ℂ) :=
    QD.Lib.MeasurableFrame.measurable_matrix fun i j =>
      (QD.Lib.MeasurableFrame.measurable_entry measurable_id (i : ι) (j : ι)).sub_const _
  have h2 := QD.Lib.MeasurableFrame.measurable_inv h1
  have h3 : ∀ i j, Measurable fun H : Matrix ι ι ℂ => (deletedResolvent H z 𝓑) i j := fun i j =>
    QD.Lib.MeasurableFrame.measurable_entry h2 i j
  refine QD.Lib.MeasurableFrame.measurable_matrix fun i j => ?_
  simp only [extForm, matImPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply, smul_eq_mul]
  exact ((h3 _ _).sub (continuous_star.measurable.comp (h3 _ _))).const_mul _

omit [Fintype T] [DecidableEq T] in
lemma extForm_mixSet (z : ℂ) (𝓑 : Finset ι) (e : T → (𝓑ᶜ : Finset ι)) {S : Finset (ι × ι)}
    (hS : ∀ p q, (p, q) ∈ S → p ∈ 𝓑 ∨ q ∈ 𝓑) (H' H : Matrix ι ι ℂ) :
    extForm z 𝓑 e (QD.Lib.Resample.mixSet S H' H) = extForm z 𝓑 e H := by
  have h : compress (QD.Lib.Resample.mixSet S H' H) 𝓑ᶜ = compress H 𝓑ᶜ := by
    ext i j
    have : ((i : ι), (j : ι)) ∉ S := fun c => by
      rcases hS _ _ c with h | h
      · exact Finset.mem_compl.1 i.2 h
      · exact Finset.mem_compl.1 j.2 h
    change (if ((i : ι), (j : ι)) ∈ S then H' i j else H i j) = H i j
    rw [ite_eq_right this]
  unfold extForm deletedResolvent
  rw [h]

end QD.M14Hopping
