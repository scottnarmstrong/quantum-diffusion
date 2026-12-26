module

public import QD.Statements.M5.Multiaffine
public import QD.Statements.M5.M5FreshClaim
public import QD.Statements.Background.ExteriorPowerFormula
public import QD.Lib.M6Path
public import QD.Lib.ItoTools
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Lemma 14.7, Step 1: the tail of one minor under the fresh diagonal noise

proof of Lemma 14.7. The increments of the noise after `s_{J_-}` are independent Gaussians. Condition on all of
them except the real diagonal ones on the rows and columns of the minor (at most `2a` coordinates). The compression of the
resolvent to these coordinates is the inverse of `diag(x) + Ψ` (`M5FreshClaim`), the minor is bounded by `ς` of it
(`ExteriorPowerFormula`), and Proposition 9.5 bounds the half moment of `ς` (`minor_tail`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder ENNReal NNReal
open QD.Lib.M6Path (input isHermitian_input)

namespace QD.M9Imaginary

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- A minor of order `a` is bounded by `ς` (proof of Lemma 14.7). -/
lemma norm_det_submatrix_le_varsigma (hE : QD.ExteriorPowerFormula.Stmt) {n : Type} [Fintype n] [DecidableEq n]
    (Y : Matrix n n ℂ) {a : ℕ} (f g : Fin a ↪ n) : ‖(Y.submatrix f g).det‖ ≤ varsigma Y := by
  have hiso : ∀ h : Fin a ↪ n,
      ((1 : Matrix n n ℂ).submatrix id h)ᴴ * (1 : Matrix n n ℂ).submatrix id h = 1 := by
    intro h
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one,
      ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul]
    exact Matrix.submatrix_one _ h.injective
  have h1 := (hE n n n).2.1 a Y _ _ (hiso f) (hiso g)
  have h2 : ((1 : Matrix n n ℂ).submatrix id f)ᴴ * Y * (1 : Matrix n n ℂ).submatrix id g = Y.submatrix f g := by
    have h3 : (1 : Matrix n n ℂ).submatrix f id * Y = Y.submatrix f id := by
      have h := Matrix.one_submatrix_mul f (Equiv.refl n) Y
      simpa using h
    have h4 : Y.submatrix f id * (1 : Matrix n n ℂ).submatrix id g = Y.submatrix f g := by
      have h := Matrix.mul_submatrix_one (Equiv.refl n) g (Y.submatrix f id)
      simpa using h
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one, h3, h4]
  rw [h2] at h1
  exact h1.trans (((hE n n n).2.2.2 Y).1 a)

/-- The tail of the minor of `(diag x + Ψ)⁻¹` under independent Gaussians (Proposition 9.5 and Markov, proof of
Lemma 14.7). -/
lemma diag_minor_tail (hE : QD.ExteriorPowerFormula.Stmt) {C : ℝ}
    (hmom : ∀ (σg : ℝ) (k : ℕ) (m s : Fin k → ℝ), 0 < σg → (∀ i, σg ≤ s i) →
      ∀ Ψ : Matrix (Fin k) (Fin k) ℂ, (-matImPart Ψ).PosSemidef →
        (∀ᵐ x ∂(Measure.pi fun i => gaussianReal (m i) (Real.toNNReal (s i ^ 2))),
          IsUnit (Matrix.diagonal (fun i => ((x i : ℝ) : ℂ)) + Ψ)) ∧
        ∫⁻ x, ENNReal.ofReal (varsigma (Matrix.diagonal (fun i => ((x i : ℝ) : ℂ)) + Ψ)⁻¹ ^ (1 / 2 : ℝ))
          ∂(Measure.pi fun i => gaussianReal (m i) (Real.toNNReal (s i ^ 2))) ≤
        ENNReal.ofReal ((1 + C * σg ^ (-(1 / 2 : ℝ))) ^ k))
    {σ : ℝ} (hσ : 0 < σ) {k : ℕ} (m s : Fin k → ℝ) (hs : ∀ i, σ ≤ s i) (Ψ : Matrix (Fin k) (Fin k) ℂ)
    (hΨ : (-matImPart Ψ).PosSemidef) {a : ℕ} (f g : Fin a ↪ Fin k) {t : ℝ} (ht : 0 < t) :
    Measure.pi (fun i => gaussianReal (m i) (Real.toNNReal (s i ^ 2)))
        {x | t ≤ ‖((Matrix.diagonal (fun i => ((x i : ℝ) : ℂ)) + Ψ)⁻¹.submatrix f g).det‖} ≤
      ENNReal.ofReal ((1 + C * σ ^ (-(1 / 2 : ℝ))) ^ k / √t) := by
  set Y : (Fin k → ℝ) → Matrix (Fin k) (Fin k) ℂ := fun x =>
    (Matrix.diagonal (fun i => ((x i : ℝ) : ℂ)) + Ψ)⁻¹ with hY
  have hYm : Measurable Y := by
    refine QD.Lib.ItoTools.measurable_matinv (Measurable.of_eval fun i => Measurable.of_eval fun j => ?_)
    simp only [Matrix.add_apply, Matrix.diagonal_apply]
    split_ifs
    · exact (Complex.measurable_ofReal.comp (measurable_pi_apply i)).add measurable_const
    · exact measurable_const
  set h : (Fin k → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (√‖((Y x).submatrix f g).det‖) with hh
  have hhm : Measurable h := by
    have hd : Measurable fun x => ((Y x).submatrix f g).det :=
      QD.Lib.ItoTools.measurable_matdet fun i j =>
        (measurable_pi_apply (g j)).comp ((measurable_pi_apply (f i)).comp hYm)
    exact (hd.norm.sqrt).ennreal_ofReal
  have hsub : {x | t ≤ ‖((Y x).submatrix f g).det‖} ⊆ {x | ENNReal.ofReal (√t) ≤ h x} := fun _ hx =>
    ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hx)
  have hpos : ENNReal.ofReal (√t) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 ht)).ne'
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hhm.aemeasurable hpos ENNReal.ofReal_ne_top).trans ?_)
  rw [ENNReal.ofReal_div_of_pos (Real.sqrt_pos.2 ht)]
  refine ENNReal.div_le_div_right (le_trans (lintegral_mono fun x => ?_) (hmom σ k m s hσ hs Ψ hΨ).2) _
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_sqrt (norm_det_submatrix_le_varsigma hE (Y x) f g)

/-- **Step 1 of Lemma 14.7** for one minor: for the noise `u` at `s_{J_-}` and the increments `d` of variance `v`, the
minor of the time-one resolvent with rows `f` and columns `g` is at least `t` with probability at most
`(1 + Cσ^{-1/2})^{2a} / √t`, where `σ` bounds the deviations of the real diagonal increments from below. -/
lemma minor_tail (hE : QD.ExteriorPowerFormula.Stmt) (hF : QD.M5FreshClaim.Stmt) {C : ℝ} (hC : 0 ≤ C)
    (hmom : ∀ (σg : ℝ) (k : ℕ) (m s : Fin k → ℝ), 0 < σg → (∀ i, σg ≤ s i) →
      ∀ Ψ : Matrix (Fin k) (Fin k) ℂ, (-matImPart Ψ).PosSemidef →
        (∀ᵐ x ∂(Measure.pi fun i => gaussianReal (m i) (Real.toNNReal (s i ^ 2))),
          IsUnit (Matrix.diagonal (fun i => ((x i : ℝ) : ℂ)) + Ψ)) ∧
        ∫⁻ x, ENNReal.ofReal (varsigma (Matrix.diagonal (fun i => ((x i : ℝ) : ℂ)) + Ψ)⁻¹ ^ (1 / 2 : ℝ))
          ∂(Measure.pi fun i => gaussianReal (m i) (Real.toNNReal (s i ^ 2))) ≤
        ENNReal.ofReal ((1 + C * σg ^ (-(1 / 2 : ℝ))) ^ k))
    (S : Matrix Λ Λ ℝ) {σ : ℝ} (hσ : 0 < σ) {v : ℝ≥0} (hσS : ∀ x, σ ≤ √(S x x / M) * √(v : ℝ))
    (u : CubeDirection Λ M → ℝ) {z : ℂ} (hz : 0 < z.im) {a : ℕ} (f g : Fin a ↪ Λ × Fin M) {t : ℝ} (ht : 0 < t) :
    Measure.pi (fun _ : CubeDirection Λ M => gaussianReal 0 v)
        {d | t ≤ ‖((matResolvent (input S (u + d)) z).submatrix f g).det‖} ≤
      ENNReal.ofReal ((1 + C * σ ^ (-(1 / 2 : ℝ))) ^ (2 * a) / √t) := by
  classical
  set T : Finset (Λ × Fin M) := Finset.univ.map f ∪ Finset.univ.map g with hT
  have hfT : ∀ i, f i ∈ T := fun i => Finset.mem_union_left _ (Finset.mem_map_of_mem _ (Finset.mem_univ _))
  have hgT : ∀ i, g i ∈ T := fun i => Finset.mem_union_right _ (Finset.mem_map_of_mem _ (Finset.mem_univ _))
  have hTc : T.card ≤ 2 * a := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_map, Finset.card_map, Finset.card_univ, Fintype.card_fin, two_mul]
  set e : Fin T.card ≃ T := T.equivFin.symm with he
  set κ : Fin T.card → CubeDirection Λ M := fun j => Sum.inl (e j).1 with hκdef
  have hκ : Function.Injective κ := fun i j h => e.injective (Subtype.ext (Sum.inl.inj h))
  set f' : Fin a ↪ Fin T.card := ⟨fun i => e.symm ⟨f i, hfT i⟩,
    fun i j h => f.injective (Subtype.ext_iff.1 (e.symm.injective h))⟩ with hf'
  set g' : Fin a ↪ Fin T.card := ⟨fun i => e.symm ⟨g i, hgT i⟩,
    fun i j h => g.injective (Subtype.ext_iff.1 (e.symm.injective h))⟩ with hg'
  -- the noise splits into the diagonal directions on `T` and the rest
  have : Fintype {ι : CubeDirection Λ M // ι ∉ Set.range κ} := Fintype.ofFinite _
  set e' : Fin T.card ⊕ {ι : CubeDirection Λ M // ι ∉ Set.range κ} ≃ CubeDirection Λ M :=
    (Equiv.sumCongr (Equiv.ofInjective κ hκ) (Equiv.refl _)).trans (Equiv.sumCompl fun ι => ι ∈ Set.range κ) with he'
  set Φ := (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin T.card ⊕ {ι : CubeDirection Λ M // ι ∉ Set.range κ} =>
    ℝ).symm.trans (MeasurableEquiv.piCongrLeft (fun _ : CubeDirection Λ M => ℝ) e') with hΦ
  have hmp : MeasurePreserving Φ
      ((Measure.pi fun _ : Fin T.card => gaussianReal 0 v).prod
        (Measure.pi fun _ : {ι : CubeDirection Λ M // ι ∉ Set.range κ} => gaussianReal 0 v))
      (Measure.pi fun _ : CubeDirection Λ M => gaussianReal 0 v) := by
    have h1 := measurePreserving_sumPiEquivProdPi_symm
      (X := fun _ : Fin T.card ⊕ {ι : CubeDirection Λ M // ι ∉ Set.range κ} => ℝ) fun _ => gaussianReal 0 v
    have h2 := measurePreserving_piCongrLeft (α := fun _ : CubeDirection Λ M => ℝ) (fun _ => gaussianReal 0 v) e'
    exact h1.trans h2
  have hΦ1 : ∀ p (j : Fin T.card), Φ p (κ j) = p.1 j := fun p j =>
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : CubeDirection Λ M => ℝ) e' _ (Sum.inl j)
  have hΦ2 : ∀ p (ι : {ι : CubeDirection Λ M // ι ∉ Set.range κ}), Φ p ι.1 = p.2 ι := fun p ι =>
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : CubeDirection Λ M => ℝ) e' _ (Sum.inr ι)
  set B : Set (CubeDirection Λ M → ℝ) := {d | t ≤ ‖((matResolvent (input S (u + d)) z).submatrix f g).det‖} with hB
  have hBm : MeasurableSet B := by
    have h1 : Measurable fun d : CubeDirection Λ M → ℝ => input S (u + d) - z • (1 : Matrix _ _ ℂ) := by
      refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
      have hc := (QD.Lib.M6Path.continuous_input (M := M) S).comp (continuous_const.add continuous_id
        : Continuous fun d : CubeDirection Λ M → ℝ => u + d)
      exact ((hc.matrix_elem i j).sub continuous_const).measurable
    have h2 := QD.Lib.ItoTools.measurable_matinv h1
    have h3 := QD.Lib.ItoTools.measurable_matdet (A := fun d : CubeDirection Λ M → ℝ =>
      (matResolvent (input S (u + d)) z).submatrix f g) fun i j =>
      (measurable_pi_apply (g j)).comp ((measurable_pi_apply (f i)).comp h2)
    exact measurableSet_le measurable_const h3.norm
  rw [← hmp.measure_preimage hBm.nullMeasurableSet, Measure.prod_apply_symm (hBm.preimage Φ.measurable)]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal ((1 + C * σ ^ (-(1 / 2 : ℝ))) ^ (2 * a) / √t))
    fun r => ?_).trans_eq (by simp)
  -- the section at fixed values of the other directions
  set g₀ : CubeDirection Λ M → ℝ := Φ (0, r) with hg₀
  set Hr := input S (u + g₀) with hHr
  have hHrh : Hr.IsHermitian := isHermitian_input S _
  set s₀ : Fin T.card → ℝ := fun j => √(S (e j).1.1 (e j).1.1 / M) with hs₀
  have hsplit : ∀ w : Fin T.card → ℝ,
      input S (u + Φ (w, r)) = Hr + Matrix.diagonal fun i => ∑ j, if i = (e j).1 then ((s₀ j * w j : ℝ) : ℂ) else 0 := by
    intro w
    have h1 : input S (u + Φ (w, r)) = Hr + ∑ j, ((w j : ℝ) : ℂ) • direction S (κ j) := by
      have h2 : ∑ j, ((w j : ℝ) : ℂ) • direction S (κ j) =
          ∑ ι, (((Φ (w, r) ι - g₀ ι : ℝ)) : ℂ) • direction S ι := by
        refine Fintype.sum_of_injective κ hκ _ _ (fun ι hι => ?_) fun j => ?_
        · rw [hg₀, hΦ2 (w, r) ⟨ι, hι⟩, hΦ2 (0, r) ⟨ι, hι⟩, sub_self, Complex.ofReal_zero, zero_smul]
        · rw [hg₀, hΦ1, hΦ1]
          change _ = ((w j - 0 : ℝ) : ℂ) • direction S (κ j)
          rw [sub_zero]
      rw [h2, hHr, input, input, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ι _ => ?_
      rw [← add_smul, Pi.add_apply, Pi.add_apply]
      congr 1
      push_cast
      ring
    rw [h1]
    congr 1
    ext p q
    rw [Matrix.sum_apply, Matrix.diagonal_apply]
    have h4 : ∀ j, (((w j : ℝ) : ℂ) • direction S (κ j)) p q =
        if p = q then (if p = (e j).1 then ((s₀ j * w j : ℝ) : ℂ) else 0) else 0 := by
      intro j
      rw [Matrix.smul_apply, smul_eq_mul]
      change ((w j : ℝ) : ℂ) * (if p = ((e j).1.1, (e j).1.2) ∧ q = ((e j).1.1, (e j).1.2) then
        ((s₀ j : ℝ) : ℂ) else 0) = _
      rw [Prod.mk.eta]
      by_cases h1 : p = (e j).1
      · by_cases h2 : q = (e j).1
        · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left (h1.trans h2.symm), ite_eq_left h1, ← Complex.ofReal_mul, mul_comm]
        · rw [ite_eq_right fun h => h2 h.2, mul_zero, ite_eq_right fun h => h2 (h.symm.trans h1)]
      · rw [ite_eq_right fun h => h1 h.1, mul_zero, ite_eq_right h1, ite_self]
    simp_rw [h4]
    split_ifs with h
    · rfl
    · exact Finset.sum_const_zero
  set D₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := Matrix.diagonal fun p => if p ∈ T then Hr p p else 0 with hD₀
  set H₀ := Hr - D₀ with hH₀
  have hreal : ∀ p, (((Hr p p).re : ℝ) : ℂ) = Hr p p := fun p => hHrh.coe_re_apply_self p
  have hH₀h : H₀.IsHermitian := by
    refine hHrh.sub (Matrix.isHermitian_diagonal_of_self_adjoint _ ?_)
    refine funext fun p => ?_
    rw [Pi.star_apply]
    split_ifs
    · exact hHrh.apply p p
    · exact star_zero _
  have hdiag : ∀ p ∈ T, H₀ p p = 0 := by
    intro p hp
    rw [hH₀, Matrix.sub_apply, hD₀, Matrix.diagonal_apply_eq, ite_eq_left hp, sub_self]
  set m : Fin T.card → ℝ := fun j => (Hr (e j).1 (e j).1).re with hm
  set X : (Fin T.card → ℝ) → Fin T.card → ℝ := fun w j => s₀ j * w j + m j with hX
  have hmat : ∀ w : Fin T.card → ℝ, input S (u + Φ (w, r)) =
      H₀ + Matrix.diagonal fun i => if h : i ∈ T then ((X w (e.symm ⟨i, h⟩) : ℝ) : ℂ) else 0 := by
    intro w
    rw [hsplit w, hH₀, sub_add_eq_add_sub, add_sub_assoc, hD₀, Matrix.diagonal_sub]
    congr 2
    funext i
    by_cases hi : i ∈ T
    · have h1 : (e (e.symm ⟨i, hi⟩)).1 = i := by rw [e.apply_symm_apply]
      rw [dite_eq_left hi, ite_eq_left hi, hX]
      simp only [hm]
      rw [h1, Complex.ofReal_add, hreal, add_sub_cancel_right,
        Finset.sum_eq_single (e.symm ⟨i, hi⟩)]
      · rw [ite_eq_left h1.symm]
      · intro j _ hj
        refine ite_eq_right fun h => hj ?_
        rw [eq_comm, e.symm_apply_eq]
        exact Subtype.ext h
      · exact fun h => (h (Finset.mem_univ _)).elim
    · rw [dite_eq_right hi, ite_eq_right hi, sub_zero]
      exact Finset.sum_eq_zero fun j _ => ite_eq_right fun (h : i = (e j).1) => hi (h ▸ (e j).2)
  obtain ⟨Ψ, hΨ, hY⟩ := (hF (Λ × Fin M) H₀ hH₀h T hdiag z hz).1
  set Ψ' := Ψ.submatrix e e with hΨ'
  have hΨ'p : (-matImPart Ψ').PosSemidef := by
    have h1 : -matImPart Ψ' = (-matImPart Ψ).submatrix e e := by
      ext i j
      simp [matImPart, hΨ']
    rw [h1]
    exact hΨ.submatrix e
  have hminor : ∀ w : Fin T.card → ℝ,
      (matResolvent (input S (u + Φ (w, r))) z).submatrix f g =
        ((Matrix.diagonal (fun i => ((X w i : ℝ) : ℂ)) + Ψ')⁻¹).submatrix f' g' := by
    intro w
    obtain ⟨hu, hinv⟩ := hY fun p => X w (e.symm p)
    beta_reduce at hu hinv
    rw [← hmat w] at hu hinv
    set Y := compressedResolvent (input S (u + Φ (w, r))) z T with hYdef
    have h1 : Matrix.diagonal (fun i => ((X w i : ℝ) : ℂ)) + Ψ' =
        (Matrix.diagonal (fun p : T => ((X w (e.symm p) : ℝ) : ℂ)) + Ψ).submatrix e e := by
      rw [Matrix.submatrix_add]
      change _ = (Matrix.diagonal fun p : T => ((X w (e.symm p) : ℝ) : ℂ)).submatrix e e + Ψ'
      rw [Matrix.submatrix_diagonal_equiv]
      congr 2
      funext i
      rw [Function.comp_apply, e.symm_apply_apply]
    rw [h1, Matrix.inv_submatrix_equiv, ← hinv,
      Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu), Matrix.submatrix_submatrix]
    ext i j
    have h2 : ∀ i, (e (f' i)).1 = f i := fun i => congrArg Subtype.val (e.apply_symm_apply ⟨f i, hfT i⟩)
    have h3 : ∀ i, (e (g' i)).1 = g i := fun i => congrArg Subtype.val (e.apply_symm_apply ⟨g i, hgT i⟩)
    change matResolvent (input S (u + Φ (w, r))) z (f i) (g j) =
      matResolvent (input S (u + Φ (w, r))) z (e (f' i)).1 (e (g' j)).1
    rw [h2, h3]
  have hsec : (fun w => (w, r)) ⁻¹' (Φ ⁻¹' B) =
      X ⁻¹' {x | t ≤ ‖((Matrix.diagonal (fun i => ((x i : ℝ) : ℂ)) + Ψ')⁻¹.submatrix f' g').det‖} := by
    ext w
    simp only [Set.mem_preimage, hB, Set.mem_ofPred_eq, hminor w]
  have hXm : Measurable X := Measurable.of_eval fun j => ((measurable_pi_apply j).const_mul _).add_const _
  set s : Fin T.card → ℝ := fun j => s₀ j * √(v : ℝ) with hs
  have hmap : (Measure.pi fun _ : Fin T.card => gaussianReal 0 v).map X =
      Measure.pi fun j => gaussianReal (m j) (Real.toNNReal (s j ^ 2)) := by
    rw [hX, Measure.pi_map_pi (μ := fun _ : Fin T.card => gaussianReal 0 v) (f := fun j x => s₀ j * x + m j)
      (fun j => ((measurable_const_mul (s₀ j)).add_const _).aemeasurable)]
    refine congrArg Measure.pi (funext fun j => ?_)
    have h1 : (fun x => s₀ j * x + m j) = (fun x => x + m j) ∘ fun x => s₀ j * x := rfl
    rw [h1, ← Measure.map_map (measurable_add_const _) (measurable_const_mul _), gaussianReal_map_const_mul,
      gaussianReal_map_add_const, mul_zero, zero_add]
    refine congrArg _ (NNReal.eq ?_)
    rw [Real.coe_toNNReal _ (sq_nonneg _), NNReal.coe_mul, hs, mul_pow, Real.sq_sqrt v.coe_nonneg]
    rfl
  have hinvm : MeasurableSet
      {x : Fin T.card → ℝ | t ≤ ‖((Matrix.diagonal (fun i => ((x i : ℝ) : ℂ)) + Ψ')⁻¹.submatrix f' g').det‖} := by
    have h1 : Measurable fun x : Fin T.card → ℝ => Matrix.diagonal (fun i => ((x i : ℝ) : ℂ)) + Ψ' := by
      refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
      simp only [Matrix.add_apply, Matrix.diagonal_apply]
      split_ifs
      · exact (Complex.measurable_ofReal.comp (measurable_pi_apply i)).add measurable_const
      · exact measurable_const
    have h2 := QD.Lib.ItoTools.measurable_matinv h1
    have h3 := QD.Lib.ItoTools.measurable_matdet (A := fun x : Fin T.card → ℝ =>
      (Matrix.diagonal (fun i => ((x i : ℝ) : ℂ)) + Ψ')⁻¹.submatrix f' g') fun i j =>
      (measurable_pi_apply (g' j)).comp ((measurable_pi_apply (f' i)).comp h2)
    exact measurableSet_le measurable_const h3.norm
  rw [hsec, ← Measure.map_apply hXm hinvm, hmap]
  refine (diag_minor_tail hE hmom hσ m s (fun j => hσS _) Ψ' hΨ'p f' g' ht).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)))
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (mul_nonneg hC (Real.rpow_nonneg hσ.le _))) hTc

end QD.M9Imaginary
