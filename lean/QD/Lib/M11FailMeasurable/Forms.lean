module

public import QD.Lib.GoodMeasurable.Clauses
public import QD.Lib.M11FailMeasurable.Tools
public import QD.Lib.UpperExists
public import QD.Lib.UpperUniqueHermitian
public import QD.Defs.M11.Forms

/-!
# Library: the operators `B^Λ`, `B_J` and the masses of §16 are measurable in the inputs

For inputs `ω a` depending measurably on a sample `a`, a measurable trace field `g a` on the cube, and a choice `sol` of upper
solutions that is measurable on every auxiliary cube (`measurable_sol`, from uniqueness and existence on (C3) inputs), the
bilinear forms `cubeB` (`B^Λ`, §16.3) and `statFormB` (`B_J`) at fixed fields, the masses
`auxMass` (`ϖ_J`, §16.1) and the transpose sums of the transform are measurable functions of the sample. The
`finsum`s over pairs of boxes are handled by `QD.Lib.M11FailMeasurable.measurable_finsum`; the zero block and the radial clipping
 are measurable piecewise definitions.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix

namespace QD.Lib.M11FailMeasurable

open QD.Lib.PairIncrement QD.Lib.CoordSymmetry QD.Lib.GoodMeasurable

variable {α : Type*} [MeasurableSpace α] {M : ℕ}

/-! ### The cube matrices of the inputs -/

lemma measurable_walk_input {ω : α → Input M} (hω : Measurable ω) (Λ : Finset Site) :
    Measurable fun a => walkMatrix (ω a).1 Λ :=
  Measurable.of_eval fun u => Measurable.of_eval fun v =>
    QD.Lib.UpperMeasurable.measurable_walkMatrix hω.fst u v

lemma measM_cube_input {ω : α → Input M} (hω : Measurable ω) (Λ : Finset Site) (s : ℝ) :
    MeasM fun a => cubeInputOf (ω a).1 (ω a).2 Λ s :=
  QD.Lib.UpperMeasurable.measM_cubeInput hω.fst hω.snd s

/-- **The upper solutions chosen by `sol` are measurable** on every cube, for inputs satisfying (C3). -/
lemma measurable_sol (hM : 0 < M) {ω : α → Input M} (hω : Measurable ω) (hc : ∀ a x j, 0 ≤ (ω a).1 x j)
    (hdeg : ∀ a x, (ω a).1.degree x ≤ 1 / 2) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {z : ℂ} (hz : 0 < z.im)
    {sol : UpperSolMap M} (hsol : IsUpperSolutionChoice s z sol) (Λ : Finset Site) :
    Measurable fun a => sol (ω a).1 Λ (cubeInputOf (ω a).1 (ω a).2 Λ s) := by
  have hH : ∀ a, (cubeInputOf (ω a).1 (ω a).2 Λ s).IsHermitian := fun a =>
    QD.Lib.UpperMeasurable.isHermitian_cubeInput _ _ _
  refine QD.Lib.UpperMeasurable.measurable_upper (s := s) (z := z) (S := fun a => walkMatrix (ω a).1 Λ)
    (fun u v => QD.Lib.UpperMeasurable.measurable_walkMatrix hω.fst u v) (measM_cube_input hω Λ s) (fun a => ?_)
    (fun a g' hg' => ?_)
  · refine hsol _ _ _ ?_
    obtain ⟨g, hg1, hg2⟩ := QD.Lib.UpperExists.upper_exists hM (hH a) (QD.Lib.Walk.walkMatrix_nonneg (hc a) (hdeg a))
      (QD.Lib.UpperUniqueHermitian.wardFacts_of_hermitian hM (hH a) _) hs0 hs1 z hz
    exact ⟨g, hz, hg1, hg2⟩
  · have hex : ∃ g, IsUpperSolution (cubeInputOf (ω a).1 (ω a).2 Λ s) (walkMatrix (ω a).1 Λ) s z g := ⟨g', hg'⟩
    exact QD.Lib.UpperUniqueHermitian.upperSolution_unique hM (hH a) (hc a) (hdeg a) hs0 hs1 hg' (hsol _ _ _ hex)

/-! ### The transform, the remainder and the blocks -/

variable {Λ : Finset Site}

lemma measM_slidingTransform (𝒬 : Matrix Λ Λ ℂ) (v : ℝ) {g : α → Λ → ℂ} (hg : Measurable g) :
    MeasM fun a => slidingTransform 𝒬 (massRatio (g a) v) := by
  unfold slidingTransform massRatio
  refine MeasM.add (measM_const _) (MeasM.mul (measM_diagonal (Measurable.of_eval fun x => ?_)) (measM_const _))
  exact (Complex.measurable_ofReal.comp ((Complex.measurable_im.comp hg.eval).div_const _)).sub_const _

lemma measurable_transposeSum (𝒬 : Matrix Λ Λ ℂ) (v : ℝ) {g : α → Λ → ℂ} (hg : Measurable g) (x : Λ) :
    Measurable fun a => transposeSum (slidingTransform 𝒬 (massRatio (g a) v)) x := by
  unfold transposeSum
  exact (measurable_mulVec (measM_transpose (measM_slidingTransform 𝒬 v hg)) measurable_const).eval

lemma measM_cubeRemainder {S : α → Matrix Λ Λ ℝ} (hS : Measurable S) (𝒬 : Matrix Λ Λ ℂ) (τ v : ℝ) {g : α → Λ → ℂ}
    (hg : Measurable g) {G : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hG : MeasM G) :
    MeasM fun a => cubeRemainder (S a) 𝒬 τ v (g a) (G a) := by
  unfold cubeRemainder formRemainder symPart slidingComparison
  have hC := measM_comparisonC (measM_slidingTransform 𝒬 v hg) (measM_transfer hS τ (measM_twoRes hG (MeasM.conjTranspose hG)))
  exact MeasM.sub (measM_const_smul _ (MeasM.add hC (measM_transpose hC))) (measM_energyForm hS _ _)

variable {sol : UpperSolMap M} {E J : ℝ} {ω : α → Input M}

/-- The hypothesis that `sol` is measurable on every cube at the time `s_J`. -/
def SolMeas (sol : UpperSolMap M) (J : ℝ) (ω : α → Input M) : Prop :=
  ∀ Λ' : Finset Site, Measurable fun a => sol (ω a).1 Λ' (cubeInputOf (ω a).1 (ω a).2 Λ' (timeOf J))

lemma measurable_auxRemainder (hω : Measurable ω) (hsol : SolMeas sol J ω) (Λ' : Finset Site) (x y : Λ') :
    Measurable fun a => auxRemainder sol E J (ω a) Λ' x y := by
  have hS := measurable_walk_input hω Λ'
  have hH := measM_cube_input hω Λ' (timeOf J)
  have hG := measM_shifted hS hH (hsol Λ') (timeOf J) (auxParam E J)
  have hU := measurableSet_isUnit (MeasM.add (measM_const (1 : Matrix Λ' Λ' ℂ)) (measM_const_smul ((tauOf J : ℝ) : ℂ)
    (MeasM.mul (measM_twoRes hG (MeasM.conjTranspose hG)) (MeasM.sub (measM_const (1 : Matrix Λ' Λ' ℂ))
      (measM_cplx hS)))))
  have hR := measM_cubeRemainder hS (slidingAverage Λ' (ellOf J)) (tauOf J) (vStarReal E) (hsol Λ') hG
  unfold auxRemainder
  simp only [apply_ite (fun A : Matrix Λ' Λ' ℝ => A x y), Matrix.map_apply, Matrix.zero_apply]
  exact Measurable.ite hU (Complex.measurable_re.comp (hR x y)) measurable_const

lemma measurable_radialClip {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ℝ) {A : α → Matrix ι ι ℝ}
    (hA : ∀ i j, Measurable fun a => A a i j) (i j : ι) : Measurable fun a => radialClip b (A a) i j := by
  unfold radialClip
  simp only [apply_ite (fun B : Matrix ι ι ℝ => B i j), Matrix.smul_apply, smul_eq_mul]
  exact Measurable.ite (measurableSet_le (measurable_matOpNorm_real hA) measurable_const) (hA i j)
    ((measurable_const.div (measurable_matOpNorm_real hA)).mul (hA i j))

lemma measurable_matOnSites {A : α → Matrix Λ Λ ℝ} (hA : ∀ i j, Measurable fun a => A a i j) (x y : Site) :
    Measurable fun a => matOnSites (A a) x y := by
  unfold matOnSites
  by_cases hx : x ∈ Λ
  · by_cases hy : y ∈ Λ
    · simp only [hx, hy, ↓reduceDIte]
      exact hA _ _
    · simp only [hx, hy, ↓reduceDIte]
      exact measurable_const
  · simp only [hx, ↓reduceDIte]
    exact measurable_const

lemma measurable_statBlock (hω : Measurable ω) (hsol : SolMeas sol J ω) (t m m' x y : Site) :
    Measurable fun a => statBlock sol E J (ω a) t m m' x y := by
  have hraw : ∀ m m' x y : Site, Measurable fun a => statBlockRaw sol E J (ω a) t m m' x y := by
    intro m m' x y
    unfold statBlockRaw
    refine measurable_matOnSites (fun i j => measurable_radialClip _ (fun u v => ?_) i j) x y
    by_cases h : (u : Site) ∈ latticeBox t ⌈J⌉₊ m ∧ (v : Site) ∈ latticeBox t ⌈J⌉₊ m'
    · simp only [h]
      exact measurable_auxRemainder hω hsol _ u v
    · simp only [h, ite_false]
      exact measurable_const
  unfold statBlock
  split_ifs
  · exact measurable_const
  · exact hraw m m' x y
  · exact hraw m' m y x

/-! ### The forms -/

lemma measurable_meansTerm (J : ℝ) (boxes : Site → Finset Site) {R : α → Site → Site → ℝ}
    (hR : ∀ x y, Measurable fun a => R a x y) (p : EdgeScalarField Site) (m m' : Site) :
    Measurable fun a => meansTerm J boxes (R a) p m m' := by
  unfold meansTerm
  refine ((Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ =>
    (measurable_const.mul (hR x y)).mul measurable_const).add (measurable_const.mul
      (Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ => measurable_const.mul (hR x y)))).sub
    (measurable_const.mul (Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ => hR x y))

lemma measurable_cond (hω : Measurable ω) (x : Site) (i : Fin 3) : Measurable fun a => (ω a).1 x i :=
  (measurable_pi_apply i).comp ((measurable_pi_apply x).comp hω.fst)

lemma measurable_statQuadB (hω : Measurable ω) (hsol : SolMeas sol J ω) (p : EdgeScalarField Site) :
    Measurable fun a => statQuadB sol E J (ω a) p := by
  unfold statQuadB
  refine (measurable_finsum fun x => (Finset.measurable_sum _ fun i _ =>
    (measurable_cond hω x i).mul measurable_const).add measurable_const).add
    (measurable_const.mul (Finset.measurable_sum _ fun t _ => measurable_finsum fun mm' => ?_))
  exact measurable_meansTerm J _ (fun x y => measurable_statBlock hω hsol t mm'.1 mm'.2 x y) p _ _

/-- **`B_J` at fixed fields is measurable in the inputs.** -/
lemma measurable_statFormB (hω : Measurable ω) (hsol : SolMeas sol J ω) (p p' : EdgeScalarField Site) :
    Measurable fun a => statFormB sol E J (ω a) p p' := by
  unfold statFormB polarize
  exact ((measurable_statQuadB hω hsol _).sub (measurable_statQuadB hω hsol _)).div_const _

lemma measurable_realOnSites {A : α → Matrix Λ Λ ℂ} (hA : MeasM A) (x y : Site) :
    Measurable fun a => realOnSites (A a) x y := by
  unfold realOnSites
  by_cases hx : x ∈ Λ
  · by_cases hy : y ∈ Λ
    · simp only [hx, hy, ↓reduceDIte]
      exact Complex.measurable_re.comp (hA _ _)
    · simp only [hx, hy, ↓reduceDIte]
      exact measurable_const
  · simp only [hx, ↓reduceDIte]
    exact measurable_const

lemma measurable_cubeQuadB {cf : α → Cond} (hc : ∀ x i, Measurable fun a => cf a x i) (a₀ : Site) (n : ℕ) (J : ℝ)
    {R : α → Site → Site → ℝ} (hR : ∀ x y, Measurable fun a => R a x y) (p : EdgeScalarField Site) :
    Measurable fun a => cubeQuadB (cf a) a₀ n J (R a) p := by
  unfold cubeQuadB cubeDiagForm
  refine (Finset.measurable_sum _ fun x _ => (Finset.measurable_sum _ fun i _ => ?_).add measurable_const).add
    (measurable_const.mul (Finset.measurable_sum _ fun t _ => measurable_finsum fun mm' =>
      measurable_meansTerm J _ hR p _ _))
  exact Measurable.ite (MeasurableSet.const _) ((hc x i).mul measurable_const) measurable_const

/-- **`B^Λ` at fixed fields is measurable in the inputs and the trace field.** -/
lemma measurable_cubeB {cf : α → Cond} (hcf : Measurable cf) (a₀ : Site) (n : ℕ) (J E : ℝ)
    {H : α → Matrix (cube a₀ n × Fin M) (cube a₀ n × Fin M) ℂ} (hH : MeasM H) {g : α → cube a₀ n → ℂ}
    (hg : Measurable g) (p p' : EdgeScalarField Site) :
    Measurable fun a => cubeB (cf a) a₀ n J E (H a) (g a) p p' := by
  have hc : ∀ x i, Measurable fun a => cf a x i := fun x i =>
    (measurable_pi_apply i).comp ((measurable_pi_apply x).comp hcf)
  have hS : Measurable fun a => walkMatrix (cf a) (cube a₀ n) :=
    Measurable.of_eval fun u => Measurable.of_eval fun v => QD.Lib.UpperMeasurable.measurable_walkMatrix hcf u v
  have hR := measM_cubeRemainder hS (slidingAverage (cube a₀ n) (ellOf J)) (tauOf J) (vStarReal E) hg
    (measM_shifted hS hH hg (timeOf J) (E : ℂ))
  unfold cubeB cubeFormB polarize
  exact ((measurable_cubeQuadB hc a₀ n J (measurable_realOnSites hR) _).sub
    (measurable_cubeQuadB hc a₀ n J (measurable_realOnSites hR) _)).div_const _

/-- **The mass `ϖ_J(x)` is measurable in the inputs.** -/
lemma measurable_auxMass (hsol : SolMeas sol J ω) (x : Site) :
    Measurable fun a => auxMass sol E J (ω a) x := by
  unfold auxMass clipTo siteValue
  refine measurable_const.max (measurable_const.min (Complex.measurable_re.comp ?_))
  split_ifs with hx
  · exact measurable_transposeSum _ _ (hsol _) ⟨x, hx⟩
  · exact measurable_const

end QD.Lib.M11FailMeasurable
