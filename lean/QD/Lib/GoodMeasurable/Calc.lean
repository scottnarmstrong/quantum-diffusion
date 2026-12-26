module

public import QD.Lib.UpperMeasurable
public import QD.Lib.DistOppLimit
public import QD.Defs.Setting.Inputs
public import QD.Lib.CoordSymmetry

/-!
# Library: measurability of the matrices, forms and errors of §3 over a random walk and a random input

Entrywise measurability (`QD.Lib.PairIncrement.MeasM`) of the shifted resolvent, the resolvent of the walk, the transfer, the
energy form, the transforms and the forms `𝒰⁰`, `𝒞⁰` of (3.1) (§3.1) when the walk `S`,
the input and the trace fields depend measurably on a sample; measurability of the operator norm, the relative norm (lower
semicontinuous, `QD.Lib.DistOppLimit`), the distance from the walk, the excesses and the errors; and set combinators for finite
and countable conjunctions.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix ENNReal ComplexConjugate ComplexOrder

namespace QD.Lib.GoodMeasurable

open QD.Lib.PairIncrement QD.Lib.CoordSymmetry

variable {α : Type*} [MeasurableSpace α]

/-! ### Set combinators -/

lemma mset_and {P Q : α → Prop} (h1 : MeasurableSet {a | P a}) (h2 : MeasurableSet {a | Q a}) :
    MeasurableSet {a | P a ∧ Q a} :=
  h1.inter h2

lemma mset_forall {ι : Type*} [Countable ι] {P : ι → α → Prop} (h : ∀ i, MeasurableSet {a | P i a}) :
    MeasurableSet {a | ∀ i, P i a} := by
  rw [ofPred_forall]
  exact MeasurableSet.iInter h

lemma mset_imp {p : Prop} {P : α → Prop} (h : p → MeasurableSet {a | P a}) : MeasurableSet {a | p → P a} := by
  by_cases hp : p
  · simpa only [hp, true_imp_iff] using h hp
  · simp only [hp, false_imp_iff, ofPred_true, MeasurableSet.univ]

lemma mset_forall_mem_list {β : Type*} (Z : List β) {P : β → α → Prop} (h : ∀ z, MeasurableSet {a | P z a}) :
    MeasurableSet {a | ∀ z ∈ Z, P z a} := by
  have e : {a | ∀ z ∈ Z, P z a} = ⋂ z ∈ {z | z ∈ Z}, {a | P z a} := by
    ext a
    simp only [mem_ofPred_eq, mem_iInter]
  rw [e]
  exact MeasurableSet.biInter Z.finite_toSet.countable fun z _ => h z

/-! ### Matrices -/

variable {m n : Type*}

lemma measM_of_measurable {A : α → Matrix m n ℂ} (h : Measurable A) : MeasM A :=
  fun i j => (h.eval (a := i)).eval (a := j)

lemma measurable_of_measM [Countable m] [Countable n] {A : α → Matrix m n ℂ} (h : MeasM A) : Measurable A :=
  Measurable.of_eval fun i => Measurable.of_eval fun j => h i j

lemma measM_cplx {S : α → Matrix m n ℝ} (hS : Measurable S) : MeasM fun a => cplx (S a) :=
  fun i j => Complex.measurable_ofReal.comp ((hS.eval (a := i)).eval (a := j))

lemma measM_transpose {A : α → Matrix m n ℂ} (hA : MeasM A) : MeasM fun a => (A a)ᵀ :=
  fun i j => hA j i

lemma measM_const_smul {A : α → Matrix m n ℂ} (c : ℂ) (hA : MeasM A) : MeasM fun a => c • A a :=
  MeasM.smul measurable_const hA

lemma measM_diagonal [DecidableEq n] {v : α → n → ℂ} (hv : Measurable v) : MeasM fun a => Matrix.diagonal (v a) := by
  intro i j
  by_cases h : i = j
  · subst h
    simp only [Matrix.diagonal_apply_eq]
    exact hv.eval
  · simp only [Matrix.diagonal_apply_ne _ h]
    exact measurable_const

variable [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
lemma measurableSet_posSemidef {A : α → Matrix n n ℂ} (hA : MeasM A) :
    MeasurableSet {a | (A a).PosSemidef} :=
  measurable_of_measM hA QD.Lib.BranchRegularity.isClosed_posSemidef.measurableSet

omit [DecidableEq n] in
lemma measurableSet_isHermitian {A : α → Matrix n n ℂ} (hA : MeasM A) :
    MeasurableSet {a | (A a).IsHermitian} :=
  measurable_of_measM hA (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).measurableSet

omit [DecidableEq n] in
lemma measurable_relNorm_pi : Measurable fun p : (n → n → ℂ) × (n → n → ℂ) => relNorm (σ := n) p.1 p.2 := by
  have hc : Continuous fun p : (n → n → ℂ) × (n → n → ℂ) => ((p.1 : Matrix n n ℂ), (p.2 : Matrix n n ℂ)) :=
    continuous_fst.prodMk continuous_snd
  exact (QD.Lib.DistOppLimit.lowerSemicontinuous_relNorm.comp hc).measurable

omit [DecidableEq n] in
lemma measurable_relNorm {Φ Y : α → Matrix n n ℂ} (hΦ : MeasM Φ) (hY : MeasM Y) :
    Measurable fun a => relNorm (Φ a) (Y a) := by
  let F : α → (n → n → ℂ) × (n → n → ℂ) := fun a => (fun i j => Φ a i j, fun i j => Y a i j)
  have hφ : Measurable F :=
    (Measurable.of_eval fun i => Measurable.of_eval fun j => hΦ i j).prodMk
      (Measurable.of_eval fun i => Measurable.of_eval fun j => hY i j)
  have h := measurable_relNorm_pi.comp hφ
  exact h

/-! ### The matrices of §3 -/

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {S : α → Matrix Λ Λ ℝ}

lemma measM_block {G : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hG : MeasM G) (x y : Λ) :
    MeasM fun a => block (G a) x y :=
  fun i j => hG (x, i) (y, j)

omit [Fintype n] [DecidableEq n] in
lemma measM_matImPart {A : α → Matrix n n ℂ} (hA : MeasM A) : MeasM fun a => matImPart (A a) := by
  unfold matImPart
  exact measM_const_smul _ (MeasM.sub hA (MeasM.conjTranspose hA))

lemma measM_shifted (hS : Measurable S) {H : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : α → Λ → ℂ} (hH : MeasM H)
    (hg : Measurable g) (s : ℝ) (z : ℂ) : MeasM fun a => shiftedResolvent (H a) (S a) s z (g a) := by
  unfold shiftedResolvent shiftedArg
  exact MeasM.inv (MeasM.sub (MeasM.sub hH (measM_const _))
    (measM_const_smul _ (measM_orbDiag (measurable_mulVec (measM_cplx hS) hg))))

lemma measM_walkKernel (hS : Measurable S) (s : ℝ) (m₁ m₂ : ℂ) : MeasM fun a => walkKernel (S a) s m₁ m₂ := by
  unfold walkKernel
  exact MeasM.inv (MeasM.sub (measM_const _) (measM_const_smul _ (measM_cplx hS)))

lemma measM_transfer (hS : Measurable S) (τ : ℝ) {X : α → Matrix Λ Λ ℂ} (hX : MeasM X) :
    MeasM fun a => transfer (S a) τ (X a) := by
  unfold transfer
  exact MeasM.sub (measM_const _) (MeasM.mul (MeasM.inv (MeasM.add (measM_const _)
    (measM_const_smul _ (MeasM.mul hX (MeasM.sub (measM_const _) (measM_cplx hS)))))) (measM_const_smul _ hX))

lemma measM_energyForm (hS : Measurable S) (τ c : ℝ) : MeasM fun a => energyForm (S a) τ c := by
  unfold energyForm
  exact MeasM.mul (MeasM.add (MeasM.sub (measM_const _) (measM_cplx hS)) (measM_const _))
    (MeasM.inv (MeasM.add (MeasM.sub (measM_const _) (measM_cplx hS)) (measM_const _)))

lemma measM_formU (hS : Measurable S) (τ : ℝ) {T : α → Matrix Λ Λ ℂ} (hT : MeasM T) :
    MeasM fun a => formU (S a) τ (T a) := by
  unfold formU generalMinForm formP
  have hP : MeasM fun a => (T a)ᵀ * T a := MeasM.mul (measM_transpose hT) hT
  exact MeasM.sub hP (measM_const_smul _ (MeasM.mul (MeasM.mul hP (MeasM.inv (MeasM.add
    (MeasM.sub (measM_const _) (measM_cplx hS)) (measM_const_smul _ hP)))) hP))

lemma measM_transformT (𝒬 : Matrix Λ Λ ℂ) (τ : ℝ) (Δ vS : ℂ) {v : α → Λ → ℂ} (hv : Measurable v) :
    MeasM fun a => transformT 𝒬 τ Δ vS (v a) := by
  unfold transformT
  refine MeasM.add (measM_const _) (measM_const_smul _ (MeasM.mul (measM_diagonal ?_) (measM_const _)))
  exact Measurable.of_eval fun x => hv.eval.sub_const _

lemma measurable_traceGap {g₁ g₂ : α → Λ → ℂ} (h₁ : Measurable g₁) (h₂ : Measurable g₂) :
    Measurable fun a => traceGap (g₁ a) (g₂ a) := by
  unfold traceGap
  exact Measurable.of_eval fun _ => (h₁.eval.sub h₂.eval).div_const _

lemma measurable_conj {g : α → Λ → ℂ} (hg : Measurable g) : Measurable fun a x => conj (g a x) :=
  Measurable.of_eval fun _ => continuous_star.measurable.comp hg.eval

lemma measM_pairT (𝒬 : Matrix Λ Λ ℂ) (s : ℝ) (z₁ z₂ m₁ m₂ : ℂ) {g₁ g₂ : α → Λ → ℂ} (h₁ : Measurable g₁)
    (h₂ : Measurable g₂) : MeasM fun a => pairT 𝒬 s z₁ z₂ m₁ m₂ (g₁ a) (g₂ a) := by
  unfold pairT
  exact measM_transformT 𝒬 _ _ _ (measurable_traceGap h₁ h₂)

lemma measM_realT (𝒬 : Matrix Λ Λ ℂ) (s E : ℝ) {g : α → Λ → ℂ} (hg : Measurable g) :
    MeasM fun a => realT 𝒬 s E (g a) := by
  unfold realT
  exact measM_pairT 𝒬 s _ _ _ _ hg (measurable_conj hg)

lemma measM_realU (hS : Measurable S) (𝒬 : Matrix Λ Λ ℂ) (s E : ℝ) {g : α → Λ → ℂ} (hg : Measurable g) :
    MeasM fun a => realU (S a) 𝒬 s E (g a) := by
  unfold realU
  exact measM_formU hS _ (measM_realT 𝒬 s E hg)

lemma measM_realC (hS : Measurable S) (𝒬 : Matrix Λ Λ ℂ) (s E : ℝ) {g : α → Λ → ℂ} (hg : Measurable g)
    {G : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hG : MeasM G) : MeasM fun a => realC (S a) 𝒬 s E (g a) (G a) := by
  unfold realC comparisonC
  have hT := measM_realT 𝒬 s E hg
  exact MeasM.mul (MeasM.mul (measM_transpose hT) (measM_transfer hS _ (measM_twoRes hG (MeasM.conjTranspose hG)))) hT

lemma measM_centredC (hS : Measurable S) (τ : ℝ) {X T : α → Matrix Λ Λ ℂ} (hX : MeasM X) (hT : MeasM T) :
    MeasM fun a => centredC (S a) τ (X a) (T a) := by
  unfold centredC transformS
  exact MeasM.mul (MeasM.mul (measM_transpose (MeasM.add (measM_const _) (MeasM.mul (measM_cplx hS)
    (MeasM.sub hT (measM_const _))))) (MeasM.sub (measM_const _) (measM_const_smul _ (MeasM.mul hX (measM_cplx hS))))) hT

lemma measurable_distOpp (hS : Measurable S) (𝒬 : Matrix Λ Λ ℂ) (τ : ℝ) (Δ vS : ℂ) {v v' : α → Λ → ℂ}
    (hv : Measurable v) (hv' : Measurable v') {X X' : α → Matrix Λ Λ ℂ} (hX : MeasM X) (hX' : MeasM X') :
    Measurable fun a => distOpp (S a) 𝒬 τ Δ vS (v a) (X a) (v' a) (X' a) := by
  unfold distOpp
  have h1 : MeasM fun a => Matrix.diagonal (fun x => v a x - v' a x) * 𝒬 :=
    MeasM.mul (measM_diagonal (Measurable.of_eval fun x => hv.eval.sub hv'.eval)) (measM_const _)
  refine ((ENNReal.measurable_ofReal.comp (measurable_matOpNorm h1)).add (ENNReal.measurable_ofReal.comp
    (measurable_const.mul (measurable_matOpNorm (MeasM.sub hX hX'))))).add
      (measurable_relNorm (measM_energyForm hS _ _) ?_)
  exact MeasM.sub (measM_centredC hS _ hX (measM_transformT 𝒬 _ _ _ hv))
    (measM_centredC hS _ hX' (measM_transformT 𝒬 _ _ _ hv'))

lemma measurable_distFromWalk (hS : Measurable S) (𝒬 : Matrix Λ Λ ℂ) (s : ℝ) (z₁ z₂ m₁ m₂ : ℂ)
    {g₁ g₂ : α → Λ → ℂ} (h₁ : Measurable g₁) (h₂ : Measurable g₂) {X : α → Matrix Λ Λ ℂ} (hX : MeasM X) :
    Measurable fun a => distFromWalk (S a) 𝒬 s z₁ z₂ m₁ m₂ (g₁ a) (g₂ a) (X a) := by
  unfold distFromWalk
  exact measurable_distOpp hS 𝒬 _ _ _ (measurable_traceGap h₁ h₂) measurable_const hX (measM_walkKernel hS _ _ _)

/-! ### Errors, excesses, crude bounds -/

lemma measurable_boxMean {f : α → Λ → ℝ} (hf : Measurable f) (Q : Finset (Fin 3 → ℤ)) :
    Measurable fun a => boxMean Q (f a) := by
  unfold boxMean
  exact (Finset.measurable_sum _ fun x _ => hf.eval).div_const _

lemma measurable_excessNorm {f : α → Λ → ℝ} (hf : Measurable f) (Q : Finset (Fin 3 → ℤ)) (C : ℝ) :
    Measurable fun a => excessNorm Q C (f a) := by
  unfold excessNorm
  exact (measurable_boxMean (Measurable.of_eval fun x => ((hf.eval.sub_const C).max measurable_const).pow_const _)
    Q).pow_const _

lemma measurableSet_excessesAtMost (Cemp b : ℝ) (Q : Finset (Fin 3 → ℤ)) {G : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hG : MeasM G) {g : α → Λ → ℂ} (hg : Measurable g) : MeasurableSet {a | ExcessesAtMost Cemp b Q (G a) (g a)} := by
  unfold ExcessesAtMost
  refine mset_and (measurableSet_le (measurable_excessNorm ?_ Q Cemp) measurable_const)
    (measurableSet_le (measurable_excessNorm ?_ Q Cemp) measurable_const)
  · exact Measurable.of_eval fun x => measurable_matOpNorm (measM_block hG x x)
  · exact Measurable.of_eval fun x => (Complex.measurable_im.comp hg.eval).inv

lemma measurable_rmsDeviation (Q : Finset (Fin 3 → ℤ)) {g : α → Λ → ℂ} (hg : Measurable g) (c : ℂ) :
    Measurable fun a => rmsDeviation Q (g a) c := by
  unfold rmsDeviation
  exact (measurable_boxMean (Measurable.of_eval fun x => (hg.eval.sub_const c).norm.pow_const 2) Q).sqrt

lemma measurable_displacementError (τ η : ℝ) (i : Fin 3) {X K : α → Matrix Λ Λ ℂ} (hX : MeasM X) (hK : MeasM K) :
    Measurable fun a => displacementError τ η i (X a) (K a) := by
  unfold displacementError
  refine measurable_const.mul (measurable_matOpNorm fun x y => ?_)
  simp only [Matrix.of_apply]
  exact measurable_const.mul (MeasM.sub hX hK x y)

lemma measurable_sameSignError (τ η : ℝ) {X K : α → Matrix Λ Λ ℂ} (hX : MeasM X) (hK : MeasM K) :
    Measurable fun a => sameSignError τ η (X a) (K a) := by
  unfold sameSignError
  exact measurable_const.mul (measurable_matOpNorm (MeasM.sub hX hK))

lemma measurableSet_crudeBoundsCore (Cpr q J R : ℝ) {H G : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : MeasM H)
    (hG : MeasM G) : MeasurableSet {a | CrudeBoundsCore Cpr q J R (H a) (G a)} := by
  unfold CrudeBoundsCore
  refine mset_and (measurableSet_le (measurable_matOpNorm hH) measurable_const)
    (mset_and (mset_forall fun x => mset_and ?_ ?_) (mset_forall fun x => mset_forall fun y => ?_))
  · exact measurableSet_posSemidef (MeasM.sub (measM_matImPart (measM_block hG x x)) (measM_const _))
  · exact measurableSet_posSemidef (MeasM.sub (measM_const _) (measM_matImPart (measM_block hG x x)))
  · exact measurableSet_le (measurable_matOpNorm (measM_block hG x y)) measurable_const

end QD.Lib.GoodMeasurable
