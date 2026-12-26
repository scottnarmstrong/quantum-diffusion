module

public import QD.Statements.M2.M2Ito
public import QD.Statements.M2.M2Continuation
public import QD.Statements.Background.ItoFormula
public import QD.Statements.Background.ItoIntegralExists
public import QD.Lib.M6Path
public import QD.Lib.PairIncrement
public import QD.Lib.Coeff
public import QD.Proofs.M6Relative.CentredIto

/-!
# Lemma 10.7, Step 1: Itô's formula for a function of the state `(v, 𝒴)`

Along the stopped path, from the start `s₀` of a doubling interval to the horizon `s'`, the state `p_t = (v_t, 𝒴_t)` with
`v = Im g = traceGap g ḡ` and `𝒴 = (1 - (s' - t)X⁺S)⁻¹X⁺` (`M7.contPoint`) has the noise `M7.contPointNoise` and the root drifts
`M7.contPointRootDrift` (Lemma 6.1 for `g`, Lemma 6.2 for `𝒴`). For a map `Φ` that is `C²` on an open set containing
the state, Itô's formula (`ItoFormula`) gives `Φ(p_t) = Φ(p_{s₀}) + N_t + ∫_{s₀}^t ∑_𝒜 (DΦ[d_𝒜] + ½∑_{ι∈𝒜} D²Φ[q_ι, q_ι])`
with `N` the Itô integral of `DΦ[q_ι]` at the live times (`state_ito`). For `Φ = C°_{τ'}` and `Φ = 𝒞_{τ'}` these are the
coefficients `M7.centredCircNoise`, `M7.centredCircRootDrift` of Lemma 6.3 and Lemma 7.10.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexConjugate NNReal

namespace QD.M6Relative

open QD.Lib.M6Path QD.Lib.PairIncrement

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `w ↦ Im w = (w - w̄)/(2i)`, as a real linear map. -/
noncomputable def imL : (Λ → ℂ) →ₗ[ℝ] (Λ → ℂ) where
  toFun w := traceGap w fun x => conj (w x)
  map_add' u w := by
    funext x
    simp only [traceGap, Pi.add_apply, map_add]
    ring
  map_smul' c w := by
    funext x
    simp only [traceGap, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal, RingHom.id_apply]
    ring

/-- The pair of two Itô integrals, after real linear maps, is an Itô integral. -/
lemma ito_pair (hEx : QD.ItoIntegralExists.Stmt) {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {κ : Type} [Fintype κ] {W : κ → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W)
    {E₁ E₂ F₁ F₂ : Type} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    {B₁ : κ → ℝ≥0 → Ω → E₁} {I₁ : ℝ≥0 → Ω → E₁} {B₂ : κ → ℝ≥0 → Ω → E₂} {I₂ : ℝ≥0 → Ω → E₂}
    (h₁ : IsItoIntegral P ℱ W B₁ I₁) (h₂ : IsItoIntegral P ℱ W B₂ I₂) (L₁ : E₁ →ₗ[ℝ] F₁) (L₂ : E₂ →ₗ[ℝ] F₂) :
    IsItoIntegral P ℱ W (fun i t ω => (L₁ (B₁ i t ω), L₂ (B₂ i t ω))) (fun t ω => (L₁ (I₁ t ω), L₂ (I₂ t ω))) := by
  have k₁ := QD.Lib.Ito.isItoIntegral_linearMap h₁ ((LinearMap.inl ℝ F₁ F₂).comp L₁)
  have k₂ := QD.Lib.Ito.isItoIntegral_linearMap h₂ ((LinearMap.inr ℝ F₁ F₂).comp L₂)
  have k := (hEx Ω mΩ P ℱ κ W hW (F₁ × F₂)).2.2.2.1 _ _ _ _ 1 1 k₁ k₂
  simp only [one_smul, LinearMap.coe_comp, Function.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
    Prod.mk_add_mk, add_zero, zero_add] at k
  exact k

lemma imL_apply (w : Λ → ℂ) : imL w = traceGap w fun x => conj (w x) := rfl

/-- The drift of `v = Im g`: `Im` of the drift of `g` (Lemma 6.1 with no input drift). -/
lemma imL_traceDrift (S : Matrix Λ Λ ℝ) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    imL (∑ r : Root Λ, rootTraceDrift S s G r + inputTraceDrift S s G 0) =
      ∑ r : Root Λ, M7.traceGapRootDrift S s G Gᴴ r := by
  have e : inputTraceDrift S s G 0 = 0 := by
    have e0 : siteTraces (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = 0 := by
      funext x
      simp [siteTraces, siteTrace]
    simp [inputTraceDrift, e0]
  rw [e, add_zero, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [M7.traceGapRootDrift, QD.Lib.ContinuationMap.rootTraceDrift_conjTranspose, imL_apply]
  rfl

/-- On the branch, the state is `(Im g, 𝒴)`. -/
lemma contPoint_eq (S : Matrix Λ Λ ℝ) (t s' : ℝ) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (z : ℂ) (g : Λ → ℂ)
    (hg : ∀ x, g x = siteTrace (shiftedResolvent H' S t z g) x) :
    M7.contPoint S t s' (shiftedResolvent H' S t z g) (shiftedResolvent H' S t z g)ᴴ =
      (imL g, Matrix.of.symm (continuation S (s' - t) (twoRes (shiftedResolvent H' S t z g)
        (shiftedResolvent H' S t z g)ᴴ))) := by
  have h1 : siteTraces (shiftedResolvent H' S t z g) = g := funext fun x => (hg x).symm
  rw [M7.contPoint, QD.Lib.siteTraces_conjTranspose, h1, imL_apply]
  rfl

lemma intervalIntegrable_pair {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {f₁ : ℝ → E₁} {f₂ : ℝ → E₂} {a b : ℝ}
    (h₁ : IntervalIntegrable f₁ volume a b) (h₂ : IntervalIntegrable f₂ volume a b) :
    IntervalIntegrable (fun r => (f₁ r, f₂ r)) volume a b := by
  have h := (QD.Lib.ItoTools.intervalIntegrable_clm_apply (L := fun _ => ContinuousLinearMap.inl ℝ E₁ E₂)
    continuousOn_const h₁).add (QD.Lib.ItoTools.intervalIntegrable_clm_apply
      (L := fun _ => ContinuousLinearMap.inr ℝ E₁ E₂) continuousOn_const h₂)
  refine h.congr fun r _ => ?_
  simp

/-- The resolvent along the path. -/
noncomputable def pathG (S : Matrix Λ Λ ℝ) {Ω : Type*} (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (z : ℂ)
    (gs : ℝ≥0 → Ω → Λ → ℂ) (t : ℝ≥0) (ω : Ω) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  shiftedResolvent (hermitianBM S W t ω) S t z (gs t ω)

/-- **Itô's formula for a function of the state `(v, 𝒴)`** on `[s₀, s' ∧ σ]`. -/
theorem state_ito (hIto : QD.M2Ito.Stmt) (hCont : QD.M2Continuation.Stmt) (hFormula : QD.ItoFormula.Stmt)
    (hEx : QD.ItoIntegralExists.Stmt) {cstar a b' : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12) (ha : -2 < a)
    (hab : a ≤ b') (hb' : b' < 2) {n : ℕ} (hΛ : IsCubeOfSide Λ n) (cd : Cond) (hcd : ∀ x j, cstar ≤ cd x j)
    (hdeg : ∀ x, cd.degree x ≤ 1 / 2) (hM : 1 ≤ M) (z : ℂ) (hzre : z.re ∈ Set.Icc a b') (hη0 : 0 ≤ z.im)
    (hη1 : z.im ≤ 1) {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) (σ : Ω → ℝ≥0)
    (hσ : IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0))) (gs : ℝ≥0 → Ω → Λ → ℂ) (s₀ s' : ℝ≥0) (hs : s₀ ≤ s')
    (hs' : (s' : ℝ) ≤ 1) {U : Set ((Λ → ℂ) × (Λ → Λ → ℂ))} (hU : IsOpen U)
    (Φ : (Λ → ℂ) × (Λ → Λ → ℂ) → (Λ → Λ → ℂ)) (hΦ : ContDiffOn ℝ 2 Φ U)
    (hgood : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s' → t ≤ σ ω →
      (if 0 < z.im then IsUpperSolution (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t z (gs t ω)
        else IsPositiveBranch (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t z.re (gs t ω)) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (pathG (walkMatrix cd Λ) W z gs t ω)
        (pathG (walkMatrix cd Λ) W z gs t ω) * cplx (walkMatrix cd Λ))) ∧
      IsUnit (1 - ((s' - t : ℝ) : ℂ) • (twoRes (pathG (walkMatrix cd Λ) W z gs t ω)
        (pathG (walkMatrix cd Λ) W z gs t ω)ᴴ * cplx (walkMatrix cd Λ))) ∧
      M7.contPoint (walkMatrix cd Λ) t s' (pathG (walkMatrix cd Λ) W z gs t ω)
        (pathG (walkMatrix cd Λ) W z gs t ω)ᴴ ∈ U) :
    ∃ (B : CubeDirection Λ M → ℝ≥0 → Ω → (Λ → Λ → ℂ)) (N : ℝ≥0 → Ω → (Λ → Λ → ℂ)),
      IsItoIntegral P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice) B N ∧
      (∀ᵐ ω ∂P, ∀ ι t, B ι t ω = if s₀ ≤ t ∧ t ≤ s' ∧ t ≤ σ ω then
          fderiv ℝ Φ (M7.contPoint (walkMatrix cd Λ) t s' (pathG (walkMatrix cd Λ) W z gs t ω)
            (pathG (walkMatrix cd Λ) W z gs t ω)ᴴ)
            (M7.contPointNoise (walkMatrix cd Λ) t s' (pathG (walkMatrix cd Λ) W z gs t ω)
              (pathG (walkMatrix cd Λ) W z gs t ω)ᴴ ι) else 0) ∧
      ∀ᵐ ω ∂P, ∀ t, s₀ ≤ t → t ≤ s' → t ≤ σ ω →
        Φ (M7.contPoint (walkMatrix cd Λ) t s' (pathG (walkMatrix cd Λ) W z gs t ω)
            (pathG (walkMatrix cd Λ) W z gs t ω)ᴴ) =
          Φ (M7.contPoint (walkMatrix cd Λ) s₀ s' (pathG (walkMatrix cd Λ) W z gs s₀ ω)
            (pathG (walkMatrix cd Λ) W z gs s₀ ω)ᴴ) + N t ω +
          timeIntegral (fun s => ∑ r : Root Λ, M7.itoRootDrift Φ
            (M7.contPoint (walkMatrix cd Λ) s s' (pathG (walkMatrix cd Λ) W z gs s ω)
              (pathG (walkMatrix cd Λ) W z gs s ω)ᴴ)
            (M7.contPointRootDrift (walkMatrix cd Λ) s s' (pathG (walkMatrix cd Λ) W z gs s ω)
              (pathG (walkMatrix cd Λ) W z gs s ω)ᴴ r) (M7.directionSet r)
            (M7.contPointNoise (walkMatrix cd Λ) s s' (pathG (walkMatrix cd Λ) W z gs s ω)
              (pathG (walkMatrix cd Λ) W z gs s ω)ᴴ)) s₀ t := by
  classical
  set G := pathG (walkMatrix cd Λ) W z gs with hGdef
  have hG2 : ∀ (t : ℝ≥0) (ω : Ω), shiftedResolvent (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t (conj z) (fun x => conj (gs t ω x)) =
      (G t ω)ᴴ := fun t ω => by
    have h := QD.Lib.PairIncrement.sideRes_eq (isHermitian_input (walkMatrix cd Λ) (coords W t ω)) (walkMatrix cd Λ) t true z (gs t ω)
    simp only [QD.Lib.PairIncrement.sideRes, ↓reduceIte] at h
    exact h
  have hHm : Measurable[ℱ s₀] ((fun t ω => hermitianBM (walkMatrix cd Λ) W t ω) s₀) :=
    (continuous_input (walkMatrix cd Λ)).measurable.comp (@Measurable.of_eval _ _ _ (ℱ s₀) _ _ fun ι => hW.2.2.2.1 ι.toLattice s₀)
  have hinterval : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s' →
      (fun t ω => hermitianBM (walkMatrix cd Λ) W t ω) t ω = (fun t ω => hermitianBM (walkMatrix cd Λ) W t ω) s₀ ω +
      ∑ ι : CubeDirection Λ M, ((W ι.toLattice t ω - W ι.toLattice s₀ ω : ℝ) : ℂ) • direction (walkMatrix cd Λ) ι +
        Matrix.of (timeIntegral (fun _ => Matrix.of.symm (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) s₀ t) := by
    refine ae_of_all _ fun ω t _ _ => ?_
    have e0 : timeIntegral (fun _ => Matrix.of.symm (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) s₀ t = 0 :=
      intervalIntegral.integral_zero
    have e : Matrix.of (timeIntegral (fun _ => Matrix.of.symm (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) s₀ t) =
        (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
      rw [e0]
      rfl
    rw [e, add_zero]
    exact input_sub (walkMatrix cd Λ) _ _
  have hbr1 : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (s₀ ≤ t ∧ t ≤ s' ∧ (t : WithTop ℝ≥0) ≤ (σ ω : WithTop ℝ≥0)) →
      (if 0 < z.im then IsUpperSolution (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t z (gs t ω)
        else IsPositiveBranch (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t z.re (gs t ω)) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t z (gs t ω))
        (shiftedResolvent (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t z (gs t ω)) * cplx (walkMatrix cd Λ))) := by
    filter_upwards [hgood] with ω hω t ht
    obtain ⟨h1, h2, -⟩ := hω t ht.1 ht.2.1 (WithTop.coe_le_coe.1 ht.2.2)
    exact ⟨h1, h2⟩
  have hbr2 : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (s₀ ≤ t ∧ t ≤ s' ∧ (t : WithTop ℝ≥0) ≤ (σ ω : WithTop ℝ≥0)) →
      ∀ zg ∈ [(z, gs), (z, gs)],
      (if 0 < zg.1.im then IsUpperSolution (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t zg.1 (zg.2 t ω)
        else IsPositiveBranch (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t zg.1.re (zg.2 t ω)) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t zg.1 (zg.2 t ω))
        (shiftedResolvent (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t zg.1 (zg.2 t ω)) * cplx (walkMatrix cd Λ))) := by
    filter_upwards [hbr1] with ω hω t ht zg hzg
    have e : zg = (z, gs) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hzg
      exact hzg
    rw [e]
    exact hω t ht
  -- Lemma 6.1 for the trace field
  obtain ⟨Hi, gi, -, -, hagi, NG, Ng, -, hNg, hdeci⟩ := hIto cstar hcs hcs' a b' ha hab hb' n Λ hΛ cd hcd hdeg M hM
    z hzre hη0 hη1 Ω mΩ P ℱ W hW s₀ s' (fun ω => (σ ω : WithTop ℝ≥0)) hs hs' hσ (fun t ω => hermitianBM (walkMatrix cd Λ) W t ω)
    (fun _ _ => 0) gs hHm (ae_of_all _ fun ω => isHermitian_input (walkMatrix cd Λ) _) (isStronglyProgressive_const _ _)
    (fun _ _ => Matrix.isHermitian_zero) (ae_of_all _ fun _ _ => intervalIntegrable_const) hinterval hbr1
  -- Lemma 6.2 for `𝒴`
  obtain ⟨H₀, g₁₀, g₂₀, hp1, hp2, hp3, hag, -, hcontd⟩ := hCont cstar hcs hcs' a b' ha hab hb' n Λ hΛ cd hcd hdeg M
    hM z z false true hzre hzre hη0 hη1 rfl Ω mΩ P ℱ W hW s₀ s' (fun ω => (σ ω : WithTop ℝ≥0)) hs hs' hσ
    (fun t ω => hermitianBM (walkMatrix cd Λ) W t ω) (fun _ _ => 0) gs gs hHm (ae_of_all _ fun ω => isHermitian_input (walkMatrix cd Λ) _)
    (isStronglyProgressive_const _ _) (fun _ _ => Matrix.isHermitian_zero)
    (ae_of_all _ fun _ _ => intervalIntegrable_const) hinterval hbr2
  obtain ⟨NY, hNY, hdecY⟩ := hcontd s' le_rfl hs' (by
    filter_upwards [hgood] with ω hω t ht
    simp only [↓reduceIte, Bool.false_eq_true, hG2]
    exact (hω t ht.1 ht.2.1 (WithTop.coe_le_coe.1 ht.2.2)).2.2.1)
  simp only [↓reduceIte, Bool.false_eq_true, hG2, inputDrift_zero_right, Matrix.mul_zero, Matrix.zero_mul,
    add_zero] at hdecY
  beta_reduce at hagi hNg hdeci hag hNY hdecY
  set S := walkMatrix cd Λ with hS
  -- the progressive version of the state
  set Gc : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H₀ t ω) S t z (g₁₀ t ω)
    with hGc
  set Gc' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω =>
    shiftedResolvent (H₀ t ω) S t (conj z) (fun x => conj (g₂₀ t ω x)) with hGc'
  set X₀ : ℝ≥0 → Ω → (Λ → ℂ) × (Λ → Λ → ℂ) := fun t ω =>
    (imL (g₁₀ t ω), Matrix.of.symm (continuation S (s' - t) (twoRes (Gc t ω) (Gc' t ω)))) with hX₀
  have hX₀p : IsStronglyProgressive ℱ X₀ := by
    refine progressive_of_measurable fun i => ?_
    let := ℱ i
    have hH : MeasM fun p : Set.Iic i × Ω => H₀ p.1 p.2 := fun x y =>
      measurable_pi_iff.1 (measurable_pi_iff.1 (measurable_of_progressive hp1 i) x) y
    have hg1 := measurable_of_progressive hp2 i
    have hg2 := measurable_of_progressive hp3 i
    have ht := measurable_time (ℱ := ℱ) i
    have mG : MeasM fun p : Set.Iic i × Ω => Gc p.1 p.2 := measM_shiftedResolvent S hH ht z hg1
    have mG' : MeasM fun p : Set.Iic i × Ω => Gc' p.1 p.2 := measM_shiftedResolvent S hH ht (conj z)
      (measurable_pi_iff.2 fun x => Complex.continuous_conj.measurable.comp (measurable_pi_iff.1 hg2 x))
    have hX := measM_twoRes mG mG'
    have hY : MeasM fun p : Set.Iic i × Ω =>
        continuation S (s' - ((p.1 : ℝ≥0) : ℝ)) (twoRes (Gc p.1 p.2) (Gc' p.1 p.2)) := by
      refine MeasM.mul (MeasM.inv ((measM_const _).sub (MeasM.smul ?_ (hX.mul (measM_const _))))) hX
      exact Complex.continuous_ofReal.measurable.comp (measurable_const.sub ht)
    refine Measurable.prodMk ?_ ?_
    · exact (LinearMap.continuous_of_finiteDimensional imL).measurable.comp hg1
    · exact measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y => hY x y
  set live : ℝ≥0 → Ω → Prop := fun t ω => s₀ ≤ t ∧ t ≤ s' ∧ (t : WithTop ℝ≥0) ≤ (σ ω : WithTop ℝ≥0) with hlive
  have hsolve : ∀ᵐ ω ∂P, ∀ t, live t ω → ∀ x, gs t ω x = siteTrace (G t ω) x := by
    filter_upwards [hgood] with ω hω t ht
    have hb := (hω t ht.1 ht.2.1 (WithTop.coe_le_coe.1 ht.2.2)).1
    split_ifs at hb with hz
    · exact hb.2.1.2
    · have ez : ((z.re : ℂ)) = z :=
        Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im]; linarith [not_lt.1 hz])
      have h := hb.2.1.2
      rw [ez] at h
      exact h
  have hlu : ∀ {t : ℝ≥0} {ω : Ω}, live t ω → ∀ r ∈ Set.uIcc (s₀ : ℝ) t, live r.toNNReal ω := by
    intro t ω ht r hr
    rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 ht.1)] at hr
    have h1 : s₀ ≤ r.toNNReal := NNReal.le_toNNReal_of_coe_le hr.1
    have h2 : r.toNNReal ≤ t := (Real.toNNReal_le_iff_le_coe).2 hr.2
    exact ⟨h1, h2.trans ht.2.1, (WithTop.coe_le_coe.2 h2).trans ht.2.2⟩
  -- on the live times the version is the state of the path
  have hX₀e : ∀ᵐ ω ∂P, ∀ t, live t ω →
      X₀ t ω = M7.contPoint S t s' (G t ω) (G t ω)ᴴ := by
    filter_upwards [hag, hsolve] with ω h0 hs t ht
    obtain ⟨e3, e4, e5⟩ := h0 t ht
    have eG : Gc t ω = G t ω := by
      change shiftedResolvent (H₀ t ω) S t z (g₁₀ t ω) = shiftedResolvent (hermitianBM S W t ω) S t z (gs t ω)
      rw [e3, e4]
    have eG' : Gc' t ω = (G t ω)ᴴ := by
      change shiftedResolvent (H₀ t ω) S t (conj z) (fun x => conj (g₂₀ t ω x)) = (G t ω)ᴴ
      rw [e3, e5]
      exact hG2 t ω
    refine Eq.trans ?_ (contPoint_eq S t s' (hermitianBM S W t ω) z (gs t ω) (hs t ht)).symm
    simp only [hX₀, eG, eG', e4]
    rfl
  have hWc := QD.Lib.ItoTools.brownian_subfamily hW (QD.Lib.toLattice_injective (Λ := Λ) (M := M))
  have hpair := ito_pair hEx hWc hNg hNY imL (Matrix.ofLinearEquiv ℝ).symm.toLinearMap
  set D : ℝ≥0 → Ω → (Λ → ℂ) × (Λ → Λ → ℂ) := fun s ω =>
    if live s ω then ∑ r : Root Λ, M7.contPointRootDrift S s s' (G s ω) (G s ω)ᴴ r else 0 with hD
  have hfD : ∀ (s : ℝ≥0) (ω : Ω), ∑ b : Root Λ, M7.contPointRootDrift S s s' (G s ω) (G s ω)ᴴ b =
      (imL (∑ b : Root Λ, rootTraceDrift S s (G s ω) b + inputTraceDrift S s (G s ω) 0),
        Matrix.of.symm (∑ b : Root Λ, M7.contRootDrift S s s' (G s ω) (G s ω)ᴴ b)) := fun s ω => by
    rw [QD.Lib.Coeff.sum_contPointRootDrift, imL_traceDrift]
  have hfint : ∀ᵐ ω ∂P, ∀ t, live t ω → IntervalIntegrable (fun r : ℝ =>
      ∑ b : Root Λ, M7.contPointRootDrift S r.toNNReal s' (G r.toNNReal ω) (G r.toNNReal ω)ᴴ b) volume s₀ t := by
    filter_upwards [hdeci, hdecY] with ω h1 h2 t ht
    simp only [hfD]
    exact intervalIntegrable_pair (QD.Lib.ItoTools.intervalIntegrable_clm_apply
      (L := fun _ => LinearMap.toContinuousLinearMap imL) continuousOn_const (h1 t ht).2.1) (h2 t ht).1
  have hDint : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => D s.toNNReal ω) volume s₀ t := by
    filter_upwards [hfint] with ω hω t
    have hDe : (fun r : ℝ => D r.toNNReal ω) = {r : ℝ | s₀ ≤ r.toNNReal ∧ r.toNNReal ≤ min (σ ω) s'}.indicator
        (fun r : ℝ => ∑ b : Root Λ, M7.contPointRootDrift S r.toNNReal s' (G r.toNNReal ω) (G r.toNNReal ω)ᴴ b) := by
      funext r
      have hiff : live r.toNNReal ω ↔ (s₀ ≤ r.toNNReal ∧ r.toNNReal ≤ min (σ ω) s') := by
        simp only [hlive, le_min_iff, WithTop.coe_le_coe]
        tauto
      by_cases h : live r.toNNReal ω
      · rw [Set.indicator_of_mem (show r ∈ {r : ℝ | s₀ ≤ r.toNNReal ∧ r.toNNReal ≤ min (σ ω) s'} from hiff.1 h)]
        simp only [hD, h, ↓reduceIte]
      · rw [Set.indicator_of_notMem
          (show r ∉ {r : ℝ | s₀ ≤ r.toNNReal ∧ r.toNNReal ≤ min (σ ω) s'} from mt hiff.2 h)]
        simp only [hD, h, ↓reduceIte]
    rw [hDe]
    exact intervalIntegrable_live s₀ _ _ (fun hT => hω _ ⟨hT, min_le_right _ _, WithTop.coe_le_coe.2 (min_le_left _ _)⟩) t
  have hdec : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ min (σ ω : WithTop ℝ≥0) (s' : WithTop ℝ≥0) →
      X₀ t ω = X₀ s₀ ω + ((imL (Ng t ω), (Matrix.ofLinearEquiv ℝ).symm.toLinearMap (NY t ω)) -
        (imL (Ng s₀ ω), (Matrix.ofLinearEquiv ℝ).symm.toLinearMap (NY s₀ ω))) +
        timeIntegral (fun s => D s ω) s₀ t ∧ X₀ t ω ∈ U := by
    filter_upwards [hX₀e, hdeci, hdecY, hgood, hfint, hsolve] with ω h1 hi hy hgω hfω hsω t ht0 ht
    have ht1 : t ≤ s' := WithTop.coe_le_coe.1 (ht.trans (min_le_right _ _))
    have ht2 : (t : WithTop ℝ≥0) ≤ (σ ω : WithTop ℝ≥0) := ht.trans (min_le_left _ _)
    have hl : live t ω := ⟨ht0, ht1, ht2⟩
    have hl0 : live s₀ ω := ⟨le_rfl, hs, (WithTop.coe_le_coe.2 ht0).trans ht2⟩
    refine ⟨?_, by rw [h1 t hl]; exact (hgω t ht0 ht1 (WithTop.coe_le_coe.1 ht2)).2.2.2⟩
    have hIe : timeIntegral (fun s => D s ω) s₀ t =
        timeIntegral (fun s => ∑ b : Root Λ, M7.contPointRootDrift S s s' (G s ω) (G s ω)ᴴ b) s₀ t := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      simp only [hD, hlu hl r hr, ↓reduceIte]
    have hF := hfω t hl
    have hp : ∀ u, live u ω → M7.contPoint S u s' (G u ω) (G u ω)ᴴ =
        (imL (gs u ω), Matrix.of.symm (continuation S (s' - u) (twoRes (G u ω) (G u ω)ᴴ))) := fun u hu => by
      exact contPoint_eq S u s' (hermitianBM S W u ω) z (gs u ω) (hsω u hu)
    rw [h1 t hl, h1 s₀ hl0, hIe, hp t hl, hp s₀ hl0]
    refine Prod.ext ?_ ?_
    · have hc := (ContinuousLinearMap.fst ℝ (Λ → ℂ) (Λ → Λ → ℂ)).intervalIntegral_comp_comm hF
      simp only [ContinuousLinearMap.coe_fst'] at hc
      rw [Prod.fst_add, Prod.fst_add, Prod.fst_sub, timeIntegral, ← hc]
      simp only [hfD]
      have hc2 := (LinearMap.toContinuousLinearMap imL).intervalIntegral_comp_comm (hi t hl).2.1
      simp only [LinearMap.coe_toContinuousLinearMap'] at hc2
      rw [(hi t hl).2.2.2.1, map_add, map_add, map_sub, timeIntegral, ← hc2]
      rfl
    · have hc := (ContinuousLinearMap.snd ℝ (Λ → ℂ) (Λ → Λ → ℂ)).intervalIntegral_comp_comm hF
      simp only [ContinuousLinearMap.coe_snd'] at hc
      rw [Prod.snd_add, Prod.snd_add, Prod.snd_sub, timeIntegral, ← hc]
      simp only [hfD]
      have hY : continuation S (s' - t) (twoRes (G t ω) (G t ω)ᴴ) =
          continuation S (s' - s₀) (twoRes (G s₀ ω) (G s₀ ω)ᴴ) + (NY t ω - NY s₀ ω) +
            Matrix.of (timeIntegral (fun s => Matrix.of.symm (∑ b : Root Λ, M7.contRootDrift S s s' (G s ω)
              (G s ω)ᴴ b)) s₀ t) := (hy t hl).2
      rw [hY]
      rfl
  obtain ⟨Nφ, hNφ, hφ⟩ := hFormula Ω mΩ P ℱ (CubeDirection Λ M) _ hWc _ _ U Φ hU hΦ s₀ _
    (hσ.min (isStoppingTime_const ℱ _)) X₀ _ _ D hX₀p hpair hDint hdec
  have hσe : ∀ᵐ ω ∂P, ∀ ι s, live s ω →
      (imL ({ω' | live s ω'}.indicator (fun ω' => traceCoeff S s (shiftedResolvent (Hi s ω') S s z (gi s ω'))
          (direction S ι)) ω),
        (Matrix.ofLinearEquiv ℝ).symm.toLinearMap ({ω' | live s ω'}.indicator (fun ω' =>
          contFactorLeft S (s' - s) (twoRes (Gc s ω') (Gc' s ω')) * pairNoise S s (Gc s ω') (Gc' s ω') ι *
            contFactorRight S (s' - s) (twoRes (Gc s ω') (Gc' s ω'))) ω)) =
        M7.contPointNoise S s s' (G s ω) (G s ω)ᴴ ι := by
    filter_upwards [hagi, hag] with ω hi h0 ι s hs
    obtain ⟨e1, e2⟩ := hi s hs
    obtain ⟨e3, e4, e5⟩ := h0 s hs
    have eG : Gc s ω = G s ω := by
      change shiftedResolvent (H₀ s ω) S s z (g₁₀ s ω) = shiftedResolvent (hermitianBM S W s ω) S s z (gs s ω)
      rw [e3, e4]
    have eG' : Gc' s ω = (G s ω)ᴴ := by
      change shiftedResolvent (H₀ s ω) S s (conj z) (fun x => conj (g₂₀ s ω x)) = (G s ω)ᴴ
      rw [e3, e5]
      exact hG2 s ω
    rw [Set.indicator_of_mem (show ω ∈ {ω' | live s ω'} from hs),
      Set.indicator_of_mem (show ω ∈ {ω' | live s ω'} from hs), e1, e2, eG, eG']
    refine Prod.ext ?_ rfl
    change imL (traceCoeff S s (G s ω) (direction S ι)) = M7.traceGapNoise S s (G s ω) (G s ω)ᴴ ι
    rw [M7.traceGapNoise, QD.Lib.traceCoeff_conjTranspose S s (G s ω) _
      (QD.Lib.Direction.isHermitian_direction S ι).eq, imL_apply]
    rfl
  refine ⟨_, Nφ, hNφ, ?_, ?_⟩
  · filter_upwards [hX₀e, hσe] with ω h1 h2 ι t
    by_cases ht : live t ω
    · have ht' : s₀ ≤ t ∧ (t : WithTop ℝ≥0) ≤ min (σ ω : WithTop ℝ≥0) (s' : WithTop ℝ≥0) :=
        ⟨ht.1, le_min ht.2.2 (WithTop.coe_le_coe.2 ht.2.1)⟩
      rw [Set.indicator_of_mem (show ω ∈ {ω' | s₀ ≤ t ∧ (t : WithTop ℝ≥0) ≤
        min (σ ω' : WithTop ℝ≥0) (s' : WithTop ℝ≥0)} from ht'),
        h1 t ht]
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with hc
      · exact congrArg (fderiv ℝ Φ _) (h2 ι t ht)
      · exact absurd ⟨ht.1, ht.2.1, WithTop.coe_le_coe.1 ht.2.2⟩ hc
    · have hn : ¬ (s₀ ≤ t ∧ t ≤ s' ∧ t ≤ σ ω) := fun h => ht ⟨h.1, h.2.1, WithTop.coe_le_coe.2 h.2.2⟩
      refine (Set.indicator_of_notMem ?_ _).trans (ite_eq_right_iff.2 fun h => absurd h hn).symm
      intro h
      exact ht ⟨h.1, WithTop.coe_le_coe.1 (h.2.trans (min_le_right _ _)), h.2.trans (min_le_left _ _)⟩
  · filter_upwards [hφ, hX₀e, hσe] with ω hφω h1 h2 t ht0 ht1 ht2
    have hl : live t ω := ⟨ht0, ht1, WithTop.coe_le_coe.2 ht2⟩
    have hl0 : live s₀ ω := ⟨le_rfl, hs, WithTop.coe_le_coe.2 (ht0.trans ht2)⟩
    rw [← h1 t hl, ← h1 s₀ hl0, hφω t ht0 (le_min (WithTop.coe_le_coe.2 ht2) (WithTop.coe_le_coe.2 ht1))]
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    have hlr := hlu hl r hr
    simp only
    rw [QD.Lib.Coeff.sum_itoRootDrift, h1 _ hlr]
    simp only [hD, hlr, ↓reduceIte]
    congr 2
    refine Finset.sum_congr rfl fun ι _ => ?_
    simp only [QD.Lib.Coeff.onRoots, Finset.mem_univ, ↓reduceIte]
    exact congrArg (fun q => fderiv ℝ (fderiv ℝ Φ) _ q q) (h2 ι _ hlr)

end QD.M6Relative
