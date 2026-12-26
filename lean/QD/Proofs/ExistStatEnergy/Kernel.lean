module

public import QD.Defs.M11.Forms
public import QD.Lib.PairIncrement
public import QD.Lib.CoordSymmetry
public import QD.Lib.CoordHerm
public import QD.Proofs.ExistStatEnergy.Measurable

/-!
# The matrix entries of `B_J` are measurable in the inputs

§16.3. On a set of inputs on which the upper solutions on the auxiliary cubes are unique, every
step of the construction of `B_J` is measurable: the walk and the cube matrix, the upper solution, the comparison matrix, the
zero block where the inverse in (16.2) fails, the radial clipping, and the sums over the boxes.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix
open QD.Lib.PairIncrement

namespace QD.ExistStatEnergy

variable {α : Type*} [MeasurableSpace α] {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma measurable_bond {c : α → Cond} (hc : Measurable c) (x y : Site) : Measurable fun a => (c a).bond x y := by
  have h : ∀ (z : Site) (j : Fin 3), Measurable fun a => c a z j := fun z j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply z).comp hc)
  unfold Cond.bond
  exact Finset.measurable_sum _ fun j _ => (Measurable.ite (MeasurableSet.const _) (h _ _) measurable_const).add
    (Measurable.ite (MeasurableSet.const _) (h _ _) measurable_const)

lemma measurable_walkMatrix {c : α → Cond} (hc : Measurable c) (x y : Λ) :
    Measurable fun a => walkMatrix (c a) Λ x y := by
  unfold walkMatrix
  split_ifs
  · exact measurable_const.sub (Finset.measurable_sum _ fun y' _ => measurable_bond hc _ _)
  · exact measurable_bond hc _ _

lemma measM_direction {S : α → Matrix Λ Λ ℝ} (hS : ∀ x y, Measurable fun a => S a x y) (ι : CubeDirection Λ M) :
    MeasM fun a => direction (S a) ι := by
  have hsq : ∀ (x y : Λ) (k : ℝ), Measurable fun a => ((√(S a x y / k) : ℝ) : ℂ) := fun x y k =>
    Complex.continuous_ofReal.measurable.comp ((hS x y).div_const k).sqrt
  have hpair : ∀ (p q : Λ × Fin M) (w : α → ℂ), Measurable w → MeasM fun a => hermPair p q (w a) := by
    intro p q w hw r t
    unfold hermPair
    exact (Measurable.ite (MeasurableSet.const _) hw measurable_const).add
      (Measurable.ite (MeasurableSet.const _) (continuous_star.measurable.comp hw) measurable_const)
  rcases ι with ⟨x, i⟩ | ⟨p, im⟩ | ⟨b, i, i', im⟩
  · intro r t
    exact Measurable.ite (MeasurableSet.const _) (hsq x x _) measurable_const
  · exact hpair _ _ _ ((hsq _ _ _).mul_const _)
  · exact hpair _ _ _ ((hsq _ _ _).mul_const _)

lemma measM_cubeInput {c : α → Cond} (hc : Measurable c) {w : α → LatticeDirection M → ℝ} (hw : Measurable w) (s : ℝ) :
    MeasM fun a => cubeInputOf (c a) (w a) Λ s := by
  intro p q
  simp only [cubeInputOf, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  exact measurable_const.mul (Finset.measurable_sum _ fun ι _ =>
    (Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply ι.toLattice).comp hw)).mul
      (measM_direction (fun x y => measurable_walkMatrix hc x y) ι p q))

lemma isHermitian_cubeInput (c : Cond) (w : LatticeDirection M → ℝ) (s : ℝ) : (cubeInputOf c w Λ s).IsHermitian := by
  have h := QD.Lib.CoordHerm.coordMatrix_herm (M := M) (walkMatrix c Λ) fun ι => w ι.toLattice
  unfold Matrix.IsHermitian
  change (((√s : ℝ) : ℂ) • coordMatrix (walkMatrix c Λ) fun ι : CubeDirection Λ M => w ι.toLattice)ᴴ =
    ((√s : ℝ) : ℂ) • coordMatrix (walkMatrix c Λ) fun ι : CubeDirection Λ M => w ι.toLattice
  rw [Matrix.conjTranspose_smul, h.eq, Complex.star_def, Complex.conj_ofReal]

lemma measM_transpose {m n : Type*} {A : α → Matrix m n ℂ} (hA : MeasM A) : MeasM fun a => (A a)ᵀ :=
  fun i j => hA j i

/-- The remainder `𝓡` of §16 is measurable in the walk, the trace field and the resolvent. -/
lemma measM_cubeRemainder {S : α → Matrix Λ Λ ℝ} (hS : ∀ x y, Measurable fun a => S a x y) (𝒬 : Matrix Λ Λ ℂ)
    (τ vstar : ℝ) {g : α → Λ → ℂ} (hg : Measurable g) {G : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hG : MeasM G) :
    MeasM fun a => cubeRemainder (S a) 𝒬 τ vstar (g a) (G a) := by
  have hSc : MeasM fun a => cplx (S a) := fun x y => Complex.continuous_ofReal.measurable.comp (hS x y)
  have h1 : MeasM fun a => (1 - cplx (S a) : Matrix Λ Λ ℂ) := (measM_const 1).sub hSc
  have hT : MeasM fun a => slidingTransform 𝒬 (massRatio (g a) vstar) := by
    refine (measM_const 1).add (MeasM.mul (fun x y => ?_) (measM_const 𝒬))
    by_cases h : x = y
    · subst h
      simp only [Matrix.diagonal_apply_eq]
      exact (Complex.continuous_ofReal.measurable.comp
        ((Complex.continuous_im.measurable.comp ((measurable_pi_apply x).comp hg)).div_const _)).sub_const _
    · simp only [Matrix.diagonal_apply_ne _ h]
      exact measurable_const
  have hF : MeasM fun a => transfer (S a) τ (twoRes (G a) (G a)ᴴ) := by
    have hX := measM_twoRes hG hG.conjTranspose
    exact (measM_const 1).sub (((measM_const 1).add (MeasM.smul measurable_const (hX.mul h1))).inv.mul
      (MeasM.smul measurable_const hX))
  have hC : MeasM fun a => slidingComparison (S a) 𝒬 τ vstar (g a) (G a) := ((measM_transpose hT).mul hF).mul hT
  have hE : MeasM fun a => energyForm (S a) τ 0 :=
    (h1.add (measM_const _)).mul (h1.add (measM_const _)).inv
  exact (MeasM.smul measurable_const (hC.add (measM_transpose hC))).sub hE

open Classical in
/-- The entries of `𝓡` on an auxiliary cube (the zero block where the inverse fails) are measurable, on inputs with unique
upper solutions. -/
lemma measurable_auxRemainder {sol : UpperSolMap M} {E J : ℝ} {ω : α → Input M} (hω : Measurable ω) (Λ' : Finset Site)
    (hsol : ∀ a, IsUpperSolution (cubeInputOf (ω a).1 (ω a).2 Λ' (timeOf J)) (walkMatrix (ω a).1 Λ') (timeOf J)
      (auxParam E J) (sol (ω a).1 Λ' (cubeInputOf (ω a).1 (ω a).2 Λ' (timeOf J))))
    (huniq : ∀ a g', IsUpperSolution (cubeInputOf (ω a).1 (ω a).2 Λ' (timeOf J)) (walkMatrix (ω a).1 Λ') (timeOf J)
      (auxParam E J) g' → g' = sol (ω a).1 Λ' (cubeInputOf (ω a).1 (ω a).2 Λ' (timeOf J))) (x y : Λ') :
    Measurable fun a => auxRemainder sol E J (ω a) Λ' x y := by
  have hc : Measurable fun a => (ω a).1 := measurable_fst.comp hω
  have hS : ∀ x y : Λ', Measurable fun a => walkMatrix (ω a).1 Λ' x y := measurable_walkMatrix hc
  have hH := measM_cubeInput (Λ := Λ') hc (measurable_snd.comp hω) (timeOf J)
  have hg := measurable_upper hS hH hsol huniq
  have hSc : MeasM fun a => cplx (walkMatrix (ω a).1 Λ') := fun x y =>
    Complex.continuous_ofReal.measurable.comp (hS x y)
  have hG : MeasM fun a => shiftedResolvent (cubeInputOf (ω a).1 (ω a).2 Λ' (timeOf J)) (walkMatrix (ω a).1 Λ')
      (timeOf J) (auxParam E J) (sol (ω a).1 Λ' (cubeInputOf (ω a).1 (ω a).2 Λ' (timeOf J))) :=
    ((hH.sub (measM_const _)).sub (MeasM.smul measurable_const (measM_orbDiag (measurable_mulVec hSc hg)))).inv
  have hU := QD.Lib.CoordSymmetry.measurableSet_isUnit ((measM_const 1).add
    (MeasM.smul (c := fun _ : α => ((tauOf J : ℝ) : ℂ)) measurable_const
      ((measM_twoRes hG hG.conjTranspose).mul ((measM_const 1).sub hSc))))
  have hR := measM_cubeRemainder (M := M) hS (slidingAverage Λ' (ellOf J)) (tauOf J) (vStarReal E) hg hG
  have e : (fun a => auxRemainder sol E J (ω a) Λ' x y) = fun a =>
      if IsUnit (1 + ((tauOf J : ℝ) : ℂ) • (twoRes
          (shiftedResolvent (cubeInputOf (ω a).1 (ω a).2 Λ' (timeOf J)) (walkMatrix (ω a).1 Λ') (timeOf J)
            (auxParam E J) (sol (ω a).1 Λ' (cubeInputOf (ω a).1 (ω a).2 Λ' (timeOf J))))
          (shiftedResolvent (cubeInputOf (ω a).1 (ω a).2 Λ' (timeOf J)) (walkMatrix (ω a).1 Λ') (timeOf J)
            (auxParam E J) (sol (ω a).1 Λ' (cubeInputOf (ω a).1 (ω a).2 Λ' (timeOf J))))ᴴ *
            (1 - cplx (walkMatrix (ω a).1 Λ'))))
      then (cubeRemainder (walkMatrix (ω a).1 Λ') (slidingAverage Λ' (ellOf J)) (tauOf J) (vStarReal E)
        (sol (ω a).1 Λ' (cubeInputOf (ω a).1 (ω a).2 Λ' (timeOf J)))
        (shiftedResolvent (cubeInputOf (ω a).1 (ω a).2 Λ' (timeOf J)) (walkMatrix (ω a).1 Λ') (timeOf J)
          (auxParam E J) (sol (ω a).1 Λ' (cubeInputOf (ω a).1 (ω a).2 Λ' (timeOf J)))) x y).re
      else 0 := by
    funext a
    unfold auxRemainder
    split_ifs with h
    · rfl
    · rfl
  rw [e]
  exact Measurable.ite hU (Complex.continuous_re.measurable.comp (hR x y)) measurable_const

/-- The operator norm of a measurable real matrix is measurable. -/
lemma measurable_matOpNorm_real {n : Type*} [Fintype n] [DecidableEq n] {A : α → Matrix n n ℝ}
    (hA : ∀ i j, Measurable fun a => A a i j) : Measurable fun a => matOpNorm (A a) := by
  have hc : Continuous fun p : n → n → ℝ =>
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := n) (Matrix.of p)‖ :=
    continuous_norm.comp (LinearMap.continuous_of_finiteDimensional
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := n)).toAlgEquiv.toLinearMap ∘ₗ
        (Matrix.ofLinearEquiv ℝ).toLinearMap))
  have hm : Measurable fun a => (Matrix.of.symm (A a) : n → n → ℝ) :=
    Measurable.of_eval fun i => Measurable.of_eval fun j => hA i j
  exact hc.measurable.comp hm

lemma measurable_radialClip {n : Type*} [Fintype n] [DecidableEq n] {A : α → Matrix n n ℝ}
    (hA : ∀ i j, Measurable fun a => A a i j) (b : ℝ) (i j : n) : Measurable fun a => radialClip b (A a) i j := by
  have hn := measurable_matOpNorm_real hA
  have e : (fun a => radialClip b (A a) i j) =
      fun a => if matOpNorm (A a) ≤ b then A a i j else b / matOpNorm (A a) * A a i j := by
    funext a
    unfold radialClip
    split_ifs <;> rfl
  rw [e]
  exact Measurable.ite (measurableSet_le hn measurable_const) (hA i j) ((measurable_const.div hn).mul (hA i j))

lemma measurable_matOnSites {s : Finset Site} {A : α → Matrix s s ℝ} (hA : ∀ i j, Measurable fun a => A a i j)
    (x y : Site) : Measurable fun a => matOnSites (A a) x y := by
  unfold matOnSites
  by_cases hx : x ∈ s
  swap
  · simp only [dite_eq_right hx]
    exact measurable_const
  by_cases hy : y ∈ s
  swap
  · simp only [dite_eq_right hy, dite_eq_ite, ite_self]
    exact measurable_const
  simp only [dite_eq_left hx, dite_eq_left hy]
  exact hA _ _

/-- A clipped block of measurable entries, read on `ℤ³ × ℤ³`, is measurable. -/
lemma measurable_clippedBlock {s : Finset Site} {P : s → s → Prop} [DecidableRel P] {R : α → s → s → ℝ}
    (hR : ∀ i j, Measurable fun a => R a i j) (b : ℝ) (x y : Site) :
    Measurable fun a => matOnSites (radialClip b (fun i j : s => if P i j then R a i j else 0)) x y :=
  measurable_matOnSites (fun i j => measurable_radialClip (A := fun a => Matrix.of fun i j => if P i j then R a i j else 0)
    (fun u v => Measurable.ite (MeasurableSet.const _) (hR u v) measurable_const) b i j) x y

lemma measurable_statBlockRaw {sol : UpperSolMap M} {E J : ℝ} {ω : α → Input M} (t m m' : Site)
    (haux : ∀ (p : Fin 3 → ℝ) (x y : auxCube J p), Measurable fun a => auxRemainder sol E J (ω a) (auxCube J p) x y)
    (x y : Site) : Measurable fun a => statBlockRaw sol E J (ω a) t m m' x y := by
  unfold statBlockRaw
  exact measurable_clippedBlock (haux _) _ x y

lemma measurable_statBlock {sol : UpperSolMap M} {E J : ℝ} {ω : α → Input M} (t m m' : Site)
    (haux : ∀ (p : Fin 3 → ℝ) (x y : auxCube J p), Measurable fun a => auxRemainder sol E J (ω a) (auxCube J p) x y)
    (x y : Site) : Measurable fun a => statBlock sol E J (ω a) t m m' x y := by
  unfold statBlock
  split_ifs
  · exact measurable_const
  · exact measurable_statBlockRaw t m m' haux x y
  · exact measurable_statBlockRaw t m' m haux y x

/-- The entries `B_J(ω)_{(x,a),(y,b)}` are measurable once the entries of `𝓡` on the auxiliary cubes are. -/
lemma measurable_statKernel {sol : UpperSolMap M} {E J : ℝ} {ω : α → Input M} (hω : Measurable ω)
    (haux : ∀ (p : Fin 3 → ℝ) (x y : auxCube J p), Measurable fun a => auxRemainder sol E J (ω a) (auxCube J p) x y)
    (x : Site) (u : Option (Fin 3)) (y : Site) (v : Option (Fin 3)) :
    Measurable fun a => statKernel sol E J (ω a) x u y v := by
  have hq : ∀ p : EdgeScalarField Site, Measurable fun a => statQuadB sol E J (ω a) p := by
    intro p
    unfold statQuadB
    refine (measurable_finsum_countable fun z => ?_).add (measurable_const.mul
      (Finset.measurable_sum _ fun t _ => measurable_finsum_countable fun mm => ?_))
    · refine (Finset.measurable_sum _ fun i _ => Measurable.mul_const ?_ _).add measurable_const
      exact (measurable_pi_apply i).comp ((measurable_pi_apply z).comp (measurable_fst.comp hω))
    · have hR := measurable_statBlock t mm.1 mm.2 haux
      have h2 : ∀ (f : Site → Site → ℝ), Measurable fun a =>
          ∑ z ∈ latticeBox t ⌈J⌉₊ mm.1, ∑ w ∈ latticeBox t ⌈J⌉₊ mm.2, f z w * statBlock sol E J (ω a) t mm.1 mm.2 z w :=
        fun f => Finset.measurable_sum _ fun z _ => Finset.measurable_sum _ fun w _ => (hR z w).const_mul _
      unfold meansTerm
      refine ((Finset.measurable_sum _ fun z _ => Finset.measurable_sum _ fun w _ =>
        ((hR z w).const_mul _).mul_const _).add ((h2 fun z _ => _).const_mul _)).sub
        ((Finset.measurable_sum _ fun z _ => Finset.measurable_sum _ fun w _ => hR z w).const_mul _)
  unfold statKernel statFormB polarize
  exact ((hq _).sub (hq _)).div_const _

end QD.ExistStatEnergy
