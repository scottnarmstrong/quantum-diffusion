module

public import QD.Proofs.Persist.FactorPiece
public import QD.Proofs.Persist.BlockOk
public import QD.Lib.MatrixNorms

/-!
# Persistence: the block test on one piece

Proposition 8.11 (Steps 1 and 2 for the block test; Step 4: the block test is read through
`Re(u^* Y u')` for pairs of net points `u, u'`). The scalar test `φ(Z, (u, u')) = Re(u^* (Z^{[k]})_{xy} u')` is real-linear in `Z`
(`blockTestLin`), so its Itô drift is `φ(D)` (no second-order term) and its noise coefficients are `φ(B_ι)`; for unit vectors
`|u^* A u'| ≤ ‖A‖`. `QD.Persist.Setup.factor_piece` with `κ = 1`, a deterministic normalization `ξ = γ_{|k|} 𝖻` and `c_f = 0`;
the bounds of Lemma 8.20 where the bounds hold are the hypothesis `hF` (the form of `QD.Persist.block_ok`, with coefficients
`Bd`, `Bb`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix NNReal ENNReal ComplexConjugate Matrix.Norms.L2Operator

namespace QD.Persist

open QD.Lib.BranchRegularity

section Linear

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `|u^* w|² ≤ ‖u‖² ‖w‖²`. -/
lemma norm_star_dotProduct_sq_le {ι : Type*} [Fintype ι] (u w : ι → ℂ) :
    ‖star u ⬝ᵥ w‖ ^ 2 ≤ (∑ i, ‖u i‖ ^ 2) * ∑ i, ‖w i‖ ^ 2 := by
  have h : ‖star u ⬝ᵥ w‖ ≤ ∑ i, ‖u i‖ * ‖w i‖ := by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [Pi.star_apply, norm_mul, norm_star]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- **`|u^* A u'| ≤ ‖A‖` for unit vectors.** -/
lemma norm_star_dotProduct_mulVec_le {u u' : Fin M → ℂ} (hu : M3.IsUnitVec u) (hu' : M3.IsUnitVec u')
    (A : Matrix (Fin M) (Fin M) ℂ) : ‖star u ⬝ᵥ (A *ᵥ u')‖ ≤ matOpNorm A := by
  have hu1 : ∑ i, ‖u i‖ ^ 2 = 1 := hu
  have hu1' : ∑ i, ‖u' i‖ ^ 2 = 1 := hu'
  have h1 := norm_star_dotProduct_sq_le u (A *ᵥ u')
  have h2 := QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le A u'
  rw [hu1, one_mul] at h1
  rw [hu1', mul_one] at h2
  have hA : matOpNorm A = ‖A‖ := (Matrix.cstar_norm_def A).symm
  rw [hA]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (h1.trans h2)

lemma re_sq_le_norm_sq (w : ℂ) : w.re ^ 2 ≤ ‖w‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith [sq_nonneg w.im]

/-- The block test as a function of the entries and the pair of vectors. -/
@[expose] noncomputable def blockTest (k : Fin 3 → ℕ) (x y : Λ) (q : ((Λ × Fin M) → (Λ × Fin M) → ℂ) × ((Fin M → ℂ) × (Fin M → ℂ))) :
    ℝ :=
  (star q.2.1 ⬝ᵥ (block (orbDisplace k (Matrix.of q.1)) x y *ᵥ q.2.2)).re

lemma block_orbDisplace_smul (k : Fin 3 → ℕ) (x y : Λ) (r : ℝ) (Z : (Λ × Fin M) → (Λ × Fin M) → ℂ) :
    block (orbDisplace k (Matrix.of (r • Z))) x y = (r : ℂ) • block (orbDisplace k (Matrix.of Z)) x y := by
  ext i j
  simp only [block, orbDisplace, Matrix.of_apply, Pi.smul_apply, Complex.real_smul, Matrix.smul_apply, smul_eq_mul]
  ring

lemma block_orbDisplace_add (k : Fin 3 → ℕ) (x y : Λ) (Z Z' : (Λ × Fin M) → (Λ × Fin M) → ℂ) :
    block (orbDisplace k (Matrix.of (Z + Z'))) x y =
      block (orbDisplace k (Matrix.of Z)) x y + block (orbDisplace k (Matrix.of Z')) x y := by
  ext i j
  simp only [block, orbDisplace, Matrix.of_apply, Pi.add_apply, Matrix.add_apply]
  ring

/-- The block test is real-linear in the entries. -/
@[expose] noncomputable def blockTestLin (k : Fin 3 → ℕ) (x y : Λ) (u u' : Fin M → ℂ) :
    ((Λ × Fin M) → (Λ × Fin M) → ℂ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Z => blockTest k x y (Z, (u, u'))
      map_add' := fun Z Z' => by
        simp only [blockTest, block_orbDisplace_add, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
      map_smul' := fun r Z => by
        simp only [blockTest, block_orbDisplace_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          Complex.re_ofReal_mul, RingHom.id_apply] }

lemma blockTest_eq_lin (k : Fin 3 → ℕ) (x y : Λ) (u u' : Fin M → ℂ) :
    (fun Z => blockTest k x y (Z, (u, u'))) = blockTestLin k x y u u' := by
  funext Z
  simp only [blockTestLin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]

/-- **The block test is smooth.** -/
lemma contDiff_blockTest (k : Fin 3 → ℕ) (x y : Λ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (blockTest (M := M) k x y) := by
  have h : blockTest (M := M) k x y = fun q => (∑ i, star (q.2.1 i) *
      ∑ j, (displacementMonomial k (x.1 - y.1) : ℂ) * q.1 (x, i) (y, j) * q.2.2 j).re := by
    funext q
    simp only [blockTest, block, orbDisplace, Matrix.of_apply, Matrix.mulVec, dotProduct, Pi.star_apply]
  rw [h]
  refine Complex.reCLM.contDiff.comp (ContDiff.sum fun i _ => ContDiff.mul ?_ (ContDiff.sum fun j _ => ?_))
  · have : ContDiff ℝ n fun q : ((Λ × Fin M) → (Λ × Fin M) → ℂ) × ((Fin M → ℂ) × (Fin M → ℂ)) =>
        Complex.conjCLE (q.2.1 i) :=
      Complex.conjCLE.contDiff.comp ((contDiff_apply ℝ ℂ i).comp (contDiff_fst.comp contDiff_snd))
    exact this
  · exact (contDiff_const.mul ((contDiff_apply_apply ℝ ℂ (x, i) (y, j)).comp contDiff_fst)).mul
      ((contDiff_apply ℝ ℂ j).comp (contDiff_snd.comp contDiff_snd))

/-- The Itô drift of the linear test is its value at the drift. -/
lemma blockTest_drift {ι : Type*} [Fintype ι] (k : Fin 3 → ℕ) (x y : Λ) (u u' : Fin M → ℂ)
    (X D : (Λ × Fin M) → (Λ × Fin M) → ℂ) (N : ι → (Λ × Fin M) → (Λ × Fin M) → ℂ) :
    fderiv ℝ (fun Z => blockTest k x y (Z, (u, u'))) X D +
        (1 / 2 : ℝ) * ∑ i, fderiv ℝ (fderiv ℝ fun Z => blockTest k x y (Z, (u, u'))) X (N i) (N i) =
      blockTest k x y (D, (u, u')) := by
  rw [blockTest_eq_lin, ContinuousLinearMap.fderiv]
  have : fderiv ℝ (⇑(blockTestLin k x y u u')) = fun _ => blockTestLin k x y u u' :=
    funext fun _ => ContinuousLinearMap.fderiv _
  rw [this, fderiv_fun_const]
  have h0 : ∀ v w : (Λ × Fin M) → (Λ × Fin M) → ℂ,
      ((0 : ((Λ × Fin M) → (Λ × Fin M) → ℂ) →L[ℝ] ((Λ × Fin M) → (Λ × Fin M) → ℂ) →L[ℝ] ℝ) v) w = 0 :=
    fun _ _ => rfl
  simp only [Pi.zero_apply, h0, Finset.sum_const_zero, mul_zero, add_zero]
  rw [← blockTest_eq_lin]

/-- The noise coefficients of the linear test are its values. -/
lemma blockTest_noise (k : Fin 3 → ℕ) (x y : Λ) (u u' : Fin M → ℂ) (X N : (Λ × Fin M) → (Λ × Fin M) → ℂ) :
    fderiv ℝ (fun Z => blockTest k x y (Z, (u, u'))) X N = blockTest k x y (N, (u, u')) := by
  rw [blockTest_eq_lin, ContinuousLinearMap.fderiv]
  rfl

end Linear

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {cstar a₀ b₀ : ℝ} {n : ℕ} {c : Cond} {E η : ℝ} {cont : Bool}
  {L R ε₂ δ J s₀ : ℝ} {sIn sFin : ℝ≥0} {qpol qstar qmaxIn : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {T : Finset ℝ≥0}
  {qmax : ℝ≥0 → ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {H₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : Ω → Λ → ℂ}
  {H' Hpre : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g gpre : ℝ≥0 → Ω → Λ → ℂ}

/-- **The block test on one piece**, for a pair of unit vectors known at `a`. -/
theorem Setup.block_piece (hS : Setup cstar a₀ b₀ n c E η cont L R ε₂ δ J s₀ sIn sFin qpol qstar qmaxIn Cd further T
      qmax P ℱ W H₀ g₀ H' Hpre g gpre)
    {a b : ℝ≥0} (ha : sIn ≤ a) (hab : a < b) (hb : b ≤ sFin) (hT : ∀ u ∈ T, ¬ (a < u ∧ u < b))
    (adj : Bool) (k : Fin 3 → ℕ) (x y : Λ) {u u' : Ω → Fin M → ℂ}
    (hp : @StronglyMeasurable _ _ _ (ℱ.rightCont a) fun ω => (u ω, u' ω))
    (hu : ∀ ω, M3.IsUnitVec (u ω) ∧ M3.IsUnitVec (u' ω))
    {A : Set Ω} (hA : MeasurableSet[ℱ.rightCont a] A) {ξ r Bd Bb v : ℝ → ℝ} {K V x' : ℝ} (hK0 : 0 ≤ K) (hV0 : 0 < V)
    (hx0 : 0 < x') (hx : 16 * V ≤ x' ^ 2) :
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let hf : ℝ → ℝ := fun t => heightLength (1 - t) η
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H' t ω) S t z (g t ω)
    let Gpc : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => by
      classical exact if t = b ∧ b ∈ T then shiftedResolvent (Hpre b ω) S b z (gpre b ω) else G t ω
    let ok : Ω → ℝ → Prop := fun ω t => okAt cont n L R ε₂ η (if 0 < η then scStieltjes z else mscBoundary E) z S J
      sIn sFin qpol qstar Cd further qmax (g₀ ω) (shiftedResolvent (H₀ ω) S s₀ z (g₀ ω)) (fun t => H' t ω)
      (fun t => g t ω) t
    let φ := blockTest (M := M) k x y
    let p : Ω → (Fin M → ℂ) × (Fin M → ℂ) := fun ω => (u ω, u' ω)
    -- Lemma 8.20 where the bounds hold (`QD.Persist.block_ok`)
    (∀ ω (t : ℝ≥0), a ≤ t → t < b → ok ω t →
      (∀ u, (a : ℝ) ≤ u → u ≤ b → 0 < ξ u) ∧
      (∀ t₁ t₂, (a : ℝ) ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b →
        IntervalIntegrable r volume t₁ t₂ ∧ ∫ u in t₁..t₂, r u ≤ Real.log (ξ t₂) - Real.log (ξ t₁)) ∧
      matOpNorm (block (orbDisplace k (if adj then (resolventDrift S t (G t ω))ᴴ else resolventDrift S t (G t ω))) x y) ≤
        Bd t * ξ t ∧
      ∀ v v' : Fin M → ℂ, M3.IsUnitVec v → M3.IsUnitVec v' →
        ∑ ι, ‖star v ⬝ᵥ (block (orbDisplace k (if adj then (resolventNoise S t (G t ω) ι)ᴴ
          else resolventNoise S t (G t ω) ι)) x y *ᵥ v')‖ ^ 2 ≤ Bb t * ξ t ^ 2) →
    (∀ u ∈ Icc (a : ℝ) b, 0 ≤ r u) → ContinuousOn r (Icc (a : ℝ) b) →
    -- the drift is an error term (`c_f = 0`), and the deterministic variance
    (∀ u, (a : ℝ) ≤ u → u ≤ b → Bd u ≤ K * hf u ^ 2) →
    (∀ u, (a : ℝ) ≤ u → u ≤ b → hf u ≤ n → Bb u ≤ v u) →
    IntervalIntegrable v volume a b → (∀ s ∈ Icc (a : ℝ) b, 0 ≤ v s) → ∫ s in (a : ℝ)..b, v s ≤ V →
    P (A ∩ {ω | ∃ t : ℝ≥0, a < t ∧ t ≤ b ∧ (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω) ∧
        ξ a / ξ t * (φ (oriL adj (G a ω), p ω) / (posFactor 1 * ξ a)) + 0 * (1 - ξ a / ξ t) +
          K * (∫ s in (a : ℝ)..t, hf s ^ 2) + 2 * x' < φ (oriL adj (Gpc t ω), p ω) / (posFactor 1 * ξ t)}) ≤
      ENNReal.ofReal (2 * Real.exp (-(x' ^ 2 / (16 * V)))) * P A := by
  intro S z hf G Gpc ok φ p hF hr0 hr hK hBv hvi hv0 hV
  have hφ : ContDiff ℝ 2 φ := contDiff_blockTest k x y
  refine hS.factor_piece ha hab hb hT adj hφ hp (κ := fun _ => 1) measurable_const hA (ξ := ξ) (r := r) (B := Bd)
    (Bv := Bb) (v := v) (cf := 0) le_rfl hK0 hV0 hx0 hx ?_ hr0 hr (fun u h1 h2 => by rw [zero_mul, zero_add]; exact hK u h1 h2)
    hBv hvi hv0 hV
  intro ω t h1 h2 hok
  obtain ⟨hpos, hrate, hd, hbk⟩ := hF ω t h1 h2 hok
  obtain ⟨hu1, hu2⟩ := hu ω
  refine ⟨one_pos, fun w hw1 hw2 => by rw [one_mul]; exact hpos w hw1 hw2, fun t₁ t₂ h1 h12 h2 => ?_, ?_, ?_⟩
  · simp only [one_mul]; exact (hrate t₁ t₂ h1 h12 h2).2
  · rw [blockTest_drift, one_mul]
    simp only [oriL_apply, blockTest, Equiv.apply_symm_apply]
    exact (Complex.re_le_norm _).trans ((norm_star_dotProduct_mulVec_le hu1 hu2 _).trans hd)
  · simp only [φ, blockTest_noise, one_mul]
    simp only [oriL_apply, blockTest, Equiv.apply_symm_apply]
    refine le_trans (Finset.sum_le_sum fun ι _ => ?_) (hbk (u ω) (u' ω) hu1 hu2)
    exact re_sq_le_norm_sq _

end QD.Persist
