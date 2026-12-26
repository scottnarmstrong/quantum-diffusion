module

public import QD.Proofs.M9Realrelative.Tails
public import QD.Proofs.M9Realrelative.Step2
public import QD.Statements.M9.M9SumsClaim
public import QD.Statements.M1.M1TransfersumsClaim
public import QD.Statements.M9.M9Locality
public import QD.Lib.PositiveUnique
public import QD.Lib.CoordSymmetry
public import QD.Lib.TransposeResolvent
public import QD.Lib.Semicircle
public import QD.Lib.PropagationShared
public import QD.Lib.NoiseCore
public import QD.Lib.Resolvent

/-!
# Lemma 14.22: the differences and their deterministic properties

The real difference `𝒞⁰ - (𝒞⁰)ᵗ` and the mixed difference
`𝒞 - α_τ diag(Tᵗ𝟙) - 𝒞⁰`, built from the branches selected from the input: their sums vanish, conjugation of the input
transposes them, and their entries are negligible beyond `J^{1+γ₄}`.
-/

@[expose] public section

open Matrix MeasureTheory QD.Lib.PairIncrement QD.Lib.CoordSymmetry QD.Lib.PositiveUnique
open QD.Lib.BranchSel QD.Lib.TransposeResolvent
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ENNReal

namespace QD.M9Realrelative

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma matOpNorm_eq_norm {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : matOpNorm A = ‖A‖ := by
  rw [matOpNorm, Matrix.cstar_norm_def]

/-! ### The selected data -/

/-- The trace field selected from the input at the parameter `z`. -/
noncomputable def gsel (S : Matrix Λ Λ ℝ) (J : ℝ) (z : ℂ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Λ → ℂ :=
  branchSel S (timeOf J) z H

/-- The semicircle value at `z`, the boundary value at a real `z`. -/
noncomputable def mOf (z : ℂ) : ℂ :=
  if z.im = 0 then mscBoundary z.re else scStieltjes z

/-- The transform of the pair `(z, z̄')`. -/
noncomputable def Tmat (𝒬 : Matrix Λ Λ ℂ) (J : ℝ) (z z' : ℂ) (g g' : Λ → ℂ) : Matrix Λ Λ ℂ :=
  pairT 𝒬 (timeOf J) z (conj z') (mOf z) (conj (mOf z')) g (fun x => conj (g' x))

/-- The two-resolvent matrix of the pair `(z, z̄')`. -/
noncomputable def Xmat (S : Matrix Λ Λ ℝ) (J : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (z z' : ℂ) (g g' : Λ → ℂ) :
    Matrix Λ Λ ℂ :=
  twoRes (shiftedResolvent H S (timeOf J) z g) (shiftedResolvent H S (timeOf J) z' g')ᴴ

/-- The bounds of Lemma 14.10 at a single parameter. -/
def Single (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (J : ℝ) (n : ℕ) (Cfac N₀ γ₄ : ℝ)
    (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (z : ℂ) (g : Λ → ℂ) : Prop :=
  M4.IsStabilityBranch H S (timeOf J) z g ∧ matOpNorm H ≤ (n : ℝ) ^ (7 : ℝ) ∧
    matOpNorm (shiftedResolvent H S (timeOf J) z g) ≤ (n : ℝ) ^ (7 : ℝ) ∧
    (∀ x, 0 < (g x).im ∧ ((g x).im)⁻¹ ≤ (n : ℝ) ^ (7 : ℝ)) ∧
    FactorBounds S (tauOf J) Cfac (Tmat 𝒬 J z z g g) (Xmat S J H z z g g)
      (twoRes (shiftedResolvent H S (timeOf J) z g) (shiftedResolvent H S (timeOf J) z g)) ∧
    BlockTailsAtMost (J ^ (1 + γ₄ / 4)) ((n : ℝ) ^ (-N₀)) (shiftedResolvent H S (timeOf J) z g)

/-- The bounds of Lemma 14.10 at a pair of parameters. -/
def Bnd (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (J : ℝ) (n : ℕ) (Cfac N₀ γ₄ : ℝ)
    (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (z₁ z₂ : ℂ) (g₁ g₂ : Λ → ℂ) : Prop :=
  Single S 𝒬 J n Cfac N₀ γ₄ H z₁ g₁ ∧ Single S 𝒬 J n Cfac N₀ γ₄ H z₂ g₂ ∧
    TransferFactorBounds S (tauOf J) Cfac (Tmat 𝒬 J z₁ z₂ g₁ g₂) (Xmat S J H z₁ z₂ g₁ g₂) ∧
    ‖(tauOf J : ℂ) / (specGap z₁ (conj z₂) + tauOf J * vStarPair (mOf z₁) (conj (mOf z₂)))‖ +
      ‖alphaTau (tauOf J) (specGap z₁ (conj z₂)) (vStarPair (mOf z₁) (conj (mOf z₂)))‖ ≤ Cfac

/-- `𝒞` of the pair `(z, z̄')`, with the selected trace fields. -/
noncomputable def Cmat (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (J : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (z z' : ℂ) : Matrix Λ Λ ℂ :=
  comparisonC (Tmat 𝒬 J z z' (gsel S J z H) (gsel S J z' H))
    (transfer S (tauOf J) (Xmat S J H z z' (gsel S J z H) (gsel S J z' H)))

/-- `α_τ diag(Tᵗ𝟙)` of the pair `(z, z̄')`. -/
noncomputable def Amat (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (J : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (z z' : ℂ) : Matrix Λ Λ ℂ :=
  alphaTau (tauOf J) (specGap z (conj z')) (vStarPair (mOf z) (conj (mOf z'))) •
    diagonal ((Tmat 𝒬 J z z' (gsel S J z H) (gsel S J z' H))ᵀ *ᵥ fun _ => 1)

/-- The real difference `𝒞⁰ - (𝒞⁰)ᵗ`. -/
noncomputable def Dreal (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (J E : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    Matrix Λ Λ ℂ :=
  Cmat S 𝒬 J H E E - (Cmat S 𝒬 J H E E)ᵀ

/-- The mixed difference `𝒞 - α_τ diag(Tᵗ𝟙) - 𝒞⁰`. -/
noncomputable def Dmix (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (J E : ℝ) (z₁ z₂ : ℂ)
    (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Matrix Λ Λ ℂ :=
  Cmat S 𝒬 J H z₁ z₂ - Amat S 𝒬 J H z₁ z₂ - Cmat S 𝒬 J H E E

/-! ### Measurability -/

section Meas

variable {α : Type*} {mα : MeasurableSpace α} {H : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- The standing facts about the walk and the time. -/
structure Walk (S : Matrix Λ Λ ℝ) (cf : Cond) (J : ℝ) : Prop where
  walk : S = walkMatrix cf Λ
  nonneg : ∀ x j, 0 ≤ cf x j
  degree : ∀ x, cf.degree x ≤ 1 / 2
  large : 1 ≤ J

variable {S : Matrix Λ Λ ℝ} {cf : Cond} {J : ℝ} {𝒬 : Matrix Λ Λ ℂ}

lemma Walk.time (h : Walk S cf J) : 0 ≤ timeOf J ∧ timeOf J < 1 := by
  have hJ0 : 0 < J := lt_of_lt_of_le one_pos h.large
  have h1 : J ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h.large (by norm_num)
  have h2 : 0 < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  exact ⟨sub_nonneg.2 h1, sub_lt_self 1 h2⟩

lemma Walk.gsel_meas (h : Walk S cf J) (hM : 0 < M) (hHm : MeasM H) (hH : ∀ a, (H a).IsHermitian) (z : ℂ) :
    Measurable fun a => gsel S J z (H a) := by
  have hm : Measurable H := Measurable.of_eval fun i => Measurable.of_eval fun j => hHm i j
  unfold gsel
  rw [h.walk]
  exact measurable_branchSel_hermitian hM h.nonneg h.degree h.time.1 h.time.2.le z hm hH

lemma Walk.meas_res (h : Walk S cf J) (hM : 0 < M) (hHm : MeasM H) (hH : ∀ a, (H a).IsHermitian) (z : ℂ) :
    MeasM fun a => shiftedResolvent (H a) S (timeOf J) z (gsel S J z (H a)) :=
  measM_shiftedResolvent S hHm measurable_const z (h.gsel_meas hM hHm hH z)

lemma meas_Tmat {g g' : α → Λ → ℂ} (hg : Measurable g) (hg' : Measurable g') (z z' : ℂ) :
    MeasM fun a => Tmat 𝒬 J z z' (g a) (g' a) := by
  have hv : ∀ x, Measurable fun a => traceGap (g a) (fun y => conj (g' a y)) x := fun x => by
    unfold traceGap
    exact ((hg.eval (a := x)).sub (Complex.continuous_conj.measurable.comp (hg'.eval (a := x)))).div_const _
  have hd : MeasM fun a => diagonal fun x => traceGap (g a) (fun y => conj (g' a y)) x -
      vStarPair (mOf z) (conj (mOf z')) := fun i j => by
    rcases eq_or_ne i j with rfl | h
    · simp only [diagonal_apply_eq]
      exact (hv i).sub measurable_const
    · simp only [diagonal_apply_ne _ h]
      exact measurable_const
  unfold Tmat pairT transformT
  exact (measM_const 1).add (MeasM.smul measurable_const (hd.mul (measM_const _)))

lemma Walk.meas_Xmat (h : Walk S cf J) (hM : 0 < M) (hHm : MeasM H) (hH : ∀ a, (H a).IsHermitian) (z z' : ℂ) :
    MeasM fun a => Xmat S J (H a) z z' (gsel S J z (H a)) (gsel S J z' (H a)) :=
  measM_twoRes (h.meas_res hM hHm hH z) (h.meas_res hM hHm hH z').conjTranspose

lemma measM_one_add {n : Type*} [Fintype n] [DecidableEq n] {X : α → Matrix n n ℂ} (hX : MeasM X) (c : ℂ)
    (L : Matrix n n ℂ) : MeasM fun a => 1 + c • (X a * L) :=
  (measM_const 1).add (MeasM.smul measurable_const (hX.mul (measM_const _)))

lemma measM_one_sub {n : Type*} [Fintype n] [DecidableEq n] {X : α → Matrix n n ℂ} (hX : MeasM X) (c : ℂ)
    (L : Matrix n n ℂ) : MeasM fun a => 1 - c • (X a * L) :=
  (measM_const 1).sub (MeasM.smul measurable_const (hX.mul (measM_const _)))

lemma Walk.meas_Cmat (h : Walk S cf J) (hM : 0 < M) (hHm : MeasM H) (hH : ∀ a, (H a).IsHermitian) (z z' : ℂ) :
    MeasM fun a => Cmat S 𝒬 J (H a) z z' := by
  have hT := meas_Tmat (𝒬 := 𝒬) (J := J) (h.gsel_meas hM hHm hH z) (h.gsel_meas hM hHm hH z') z z'
  have hX := h.meas_Xmat hM hHm hH z z'
  have hF : MeasM fun a => transfer S (tauOf J) (Xmat S J (H a) z z' (gsel S J z (H a)) (gsel S J z' (H a))) :=
    (measM_const 1).sub ((measM_one_add hX _ _).inv.mul (MeasM.smul measurable_const hX))
  exact ((show MeasM fun a => (Tmat 𝒬 J z z' (gsel S J z (H a)) (gsel S J z' (H a)))ᵀ from fun i j => hT j i).mul hF).mul hT

lemma Walk.meas_Amat (h : Walk S cf J) (hM : 0 < M) (hHm : MeasM H) (hH : ∀ a, (H a).IsHermitian) (z z' : ℂ) :
    MeasM fun a => Amat S 𝒬 J (H a) z z' := by
  have hT := meas_Tmat (𝒬 := 𝒬) (J := J) (h.gsel_meas hM hHm hH z) (h.gsel_meas hM hHm hH z') z z'
  have hv : Measurable fun a => (Tmat 𝒬 J z z' (gsel S J z (H a)) (gsel S J z' (H a)))ᵀ *ᵥ fun _ => (1 : ℂ) :=
    QD.Lib.PairIncrement.measurable_mulVec (show MeasM fun a => (Tmat 𝒬 J z z' (gsel S J z (H a)) (gsel S J z' (H a)))ᵀ from fun i j => hT j i) measurable_const
  unfold Amat
  refine MeasM.smul measurable_const fun i j => ?_
  rcases eq_or_ne i j with rfl | hij
  · simp only [diagonal_apply_eq]
    exact hv.eval
  · simp only [diagonal_apply_ne _ hij]
    exact measurable_const

lemma measurableSet_blockTails {G : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hG : MeasM G) (r ε : ℝ) :
    MeasurableSet {a | BlockTailsAtMost r ε (G a)} := by
  have hb : ∀ x y : Λ, Measurable fun a => matOpNorm (block (G a) x y) := fun x y =>
    measurable_matOpNorm (A := fun a => block (G a) x y) fun i j => hG (x, i) (y, j)
  have h1 : Measurable fun a => absBlockRowSumBeyond r (G a) := by
    unfold absBlockRowSumBeyond
    exact Measurable.iSup fun x => Finset.measurable_sum _ fun y _ => hb x y
  have h2 : Measurable fun a => absBlockColSumBeyond r (G a) := by
    unfold absBlockColSumBeyond
    exact Measurable.iSup fun y => Finset.measurable_sum _ fun x _ => hb x y
  exact (measurableSet_le h1 measurable_const).inter (measurableSet_le h2 measurable_const)

lemma measurableSet_transferBounds {T X : α → Matrix Λ Λ ℂ} (hT : MeasM T) (hX : MeasM X) (S : Matrix Λ Λ ℝ)
    (τ C : ℝ) : MeasurableSet {a | TransferFactorBounds S τ C (T a) (X a)} := by
  have h1 : MeasM fun a => (τ : ℂ) • X a := MeasM.smul measurable_const hX
  have h2 := measM_one_add hX (τ : ℂ) (1 - cplx S)
  exact (measurableSet_le (measurable_matOpNorm hT) measurable_const).inter
    ((measurableSet_le (measurable_matOpNorm h1) measurable_const).inter
      ((measurableSet_isUnit h2).inter (measurableSet_le (measurable_matOpNorm h2.inv) measurable_const)))

lemma measurableSet_repeatedBounds {X : α → Matrix Λ Λ ℂ} (hX : MeasM X) (S : Matrix Λ Λ ℝ) (τ C : ℝ) :
    MeasurableSet {a | RepeatedFactorBounds S τ C (X a)} := by
  have h1 : MeasM fun a => (τ : ℂ) • X a := MeasM.smul measurable_const hX
  have h2 := measM_one_sub hX (τ : ℂ) (cplx S)
  exact (measurableSet_le (measurable_matOpNorm h1) measurable_const).inter
    ((measurableSet_isUnit h2).inter (measurableSet_le (measurable_matOpNorm h2.inv) measurable_const))

lemma Walk.measurableSet_single (h : Walk S cf J) (hM : 0 < M) (hHm : MeasM H) (hH : ∀ a, (H a).IsHermitian)
    (n : ℕ) (Cfac N₀ γ₄ : ℝ) (z : ℂ) :
    MeasurableSet {a | Single S 𝒬 J n Cfac N₀ γ₄ (H a) z (gsel S J z (H a))} := by
  have hm : Measurable H := Measurable.of_eval fun i => Measurable.of_eval fun j => hHm i j
  have hg := h.gsel_meas hM hHm hH z
  have hG := h.meas_res hM hHm hH z
  have h1 : MeasurableSet {a | M4.IsStabilityBranch (H a) S (timeOf J) z (gsel S J z (H a))} := by
    have e : {a | M4.IsStabilityBranch (H a) S (timeOf J) z (gsel S J z (H a))} =
        H ⁻¹' {A | ∃ g, M4.IsStabilityBranch A S (timeOf J) z g} := by
      ext a
      exact ⟨fun hb => ⟨_, hb⟩, fun hb => branchSel_spec hb⟩
    rw [e]
    exact hm (measurableSet_exists_branch S _ z)
  have h2 : MeasurableSet {a | ∀ x, 0 < (gsel S J z (H a) x).im ∧ ((gsel S J z (H a) x).im)⁻¹ ≤ (n : ℝ) ^ (7 : ℝ)} := by
    have e : {a | ∀ x, 0 < (gsel S J z (H a) x).im ∧ ((gsel S J z (H a) x).im)⁻¹ ≤ (n : ℝ) ^ (7 : ℝ)} =
        ⋂ x, {a | 0 < (gsel S J z (H a) x).im} ∩ {a | ((gsel S J z (H a) x).im)⁻¹ ≤ (n : ℝ) ^ (7 : ℝ)} := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
    rw [e]
    refine MeasurableSet.iInter fun x => ?_
    have hi : Measurable fun a => (gsel S J z (H a) x).im := Complex.measurable_im.comp (hg.eval (a := x))
    exact (measurableSet_lt measurable_const hi).inter (measurableSet_le hi.inv measurable_const)
  have hF : MeasurableSet {a | FactorBounds S (tauOf J) Cfac (Tmat 𝒬 J z z (gsel S J z (H a)) (gsel S J z (H a)))
      (Xmat S J (H a) z z (gsel S J z (H a)) (gsel S J z (H a)))
      (twoRes (shiftedResolvent (H a) S (timeOf J) z (gsel S J z (H a)))
        (shiftedResolvent (H a) S (timeOf J) z (gsel S J z (H a))))} :=
    (measurableSet_transferBounds (meas_Tmat hg hg z z) (h.meas_Xmat hM hHm hH z z) S _ _).inter
      (measurableSet_repeatedBounds (measM_twoRes hG hG) S _ _)
  exact h1.inter ((measurableSet_le (measurable_matOpNorm hHm) measurable_const).inter
    ((measurableSet_le (measurable_matOpNorm hG) measurable_const).inter
      (h2.inter (hF.inter (measurableSet_blockTails hG _ _)))))

lemma Walk.measurableSet_bnd (h : Walk S cf J) (hM : 0 < M) (hHm : MeasM H) (hH : ∀ a, (H a).IsHermitian)
    (n : ℕ) (Cfac N₀ γ₄ : ℝ) (z z' : ℂ) :
    MeasurableSet {a | Bnd S 𝒬 J n Cfac N₀ γ₄ (H a) z z' (gsel S J z (H a)) (gsel S J z' (H a))} :=
  (h.measurableSet_single hM hHm hH n Cfac N₀ γ₄ z).inter
    ((h.measurableSet_single hM hHm hH n Cfac N₀ γ₄ z').inter
      ((measurableSet_transferBounds (meas_Tmat (h.gsel_meas hM hHm hH z) (h.gsel_meas hM hHm hH z') z z')
        (h.meas_Xmat hM hHm hH z z') S _ _).inter (MeasurableSet.const _)))

end Meas

/-! ### Transposition of the input -/

variable {S : Matrix Λ Λ ℝ} {cf : Cond} {J : ℝ} {𝒬 : Matrix Λ Λ ℂ} {n : ℕ} {Cfac N₀ γ₄ : ℝ}
  {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- The selected trace field is the trace field of every stability branch. -/
lemma Walk.gsel_eq (h : Walk S cf J) (hM : 0 < M) (hH : H.IsHermitian) {z : ℂ} {g : Λ → ℂ}
    (hg : M4.IsStabilityBranch H S (timeOf J) z g) : gsel S J z H = g := by
  unfold gsel
  rw [h.walk] at hg ⊢
  exact branchSel_eq_of_branch hM hH h.nonneg h.degree h.time.1 h.time.2.le hg

lemma Walk.gsel_transpose (h : Walk S cf J) (hM : 0 < M) (hH : H.IsHermitian) {z : ℂ}
    (hg : M4.IsStabilityBranch H S (timeOf J) z (gsel S J z H)) : gsel S J z Hᵀ = gsel S J z H :=
  h.gsel_eq hM hH.transpose (isStabilityBranch_transpose hg)

lemma Xmat_transpose (z z' : ℂ) (g g' : Λ → ℂ) : Xmat S J Hᵀ z z' g g' = (Xmat S J H z z' g g')ᵀ := by
  unfold Xmat
  rw [shiftedResolvent_transpose, shiftedResolvent_transpose]
  have e : ((shiftedResolvent H S (timeOf J) z' g')ᵀ)ᴴ = ((shiftedResolvent H S (timeOf J) z' g')ᴴ)ᵀ := by
    ext i j
    rfl
  rw [e, twoRes_transpose]

lemma Walk.cplx_symm (h : Walk S cf J) : (cplx S)ᵀ = cplx S := by
  ext x y
  simp only [transpose_apply, cplx, map_apply, h.walk, QD.Lib.Walk.walkMatrix_symm y x]

/-- Transposing the input transposes `𝒞` and keeps `α_τ diag(Tᵗ𝟙)`. -/
lemma Walk.transpose (h : Walk S cf J) (hM : 0 < M) (hH : H.IsHermitian) {z z' : ℂ}
    (hb : Bnd S 𝒬 J n Cfac N₀ γ₄ H z z' (gsel S J z H) (gsel S J z' H)) :
    Cmat S 𝒬 J Hᵀ z z' = (Cmat S 𝒬 J H z z')ᵀ ∧ Amat S 𝒬 J Hᵀ z z' = Amat S 𝒬 J H z z' := by
  have e := h.gsel_transpose hM hH hb.1.1
  have e' := h.gsel_transpose hM hH hb.2.1.1
  refine ⟨?_, by unfold Amat; rw [e, e']⟩
  unfold Cmat
  rw [e, e', Xmat_transpose, (transfer_transpose h.cplx_symm _ _ hb.2.2.1.2.2.1).2, comparisonC, comparisonC,
    transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]

/-! ### The sums vanish -/

/-- A stability branch at a real energy is the positive branch. -/
lemma positive_of_stability {s E : ℝ} {g : Λ → ℂ} (h : M4.IsStabilityBranch H S s (E : ℂ) g) :
    IsPositiveBranch H S s E g := by
  rcases h with h | ⟨-, h⟩
  · exact absurd h.1 (by rw [Complex.ofReal_im]; exact lt_irrefl 0)
  · rwa [Complex.ofReal_re] at h

lemma mOf_real (E : ℝ) : mOf (E : ℂ) = mscBoundary E := by
  rw [mOf, ite_eq_left (Complex.ofReal_im E), Complex.ofReal_re]

lemma Tmat_real (E : ℝ) (g : Λ → ℂ) : Tmat 𝒬 J E E g g = realT 𝒬 (timeOf J) E g := by
  unfold Tmat realT
  rw [mOf_real, Complex.conj_ofReal]

/-- At a real energy the selected `𝒞` is `𝒞⁰` of the positive branch. -/
lemma Cmat_real (E : ℝ) :
    Cmat S 𝒬 J H E E = realC S 𝒬 (timeOf J) E (gsel S J E H) (shiftedResolvent H S (timeOf J) E (gsel S J E H)) := by
  have e : 1 - timeOf J = tauOf J := sub_sub_cancel 1 _
  rw [Cmat, Tmat_real, realC, e]
  rfl

/-- **The sums of `𝒞⁰` and `(𝒞⁰)ᵗ` vanish**, `M9SumsClaim`. -/
lemma Walk.sums_real (h : Walk S cf J) (hsums : QD.M9SumsClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ) (hc : ∀ x j, cstar ≤ cf x j) (hH : H.IsHermitian) {E : ℝ} (hE : |E| < 2)
    {𝒢 : Finpartition Λ} (hb : Single S (cellAverage 𝒢) J n Cfac N₀ γ₄ H E (gsel S J E H)) :
    Cmat S (cellAverage 𝒢) J H E E *ᵥ (fun _ => 1) = 0 ∧ (Cmat S (cellAverage 𝒢) J H E E)ᵀ *ᵥ (fun _ => 1) = 0 ∧
      realU S (cellAverage 𝒢) (timeOf J) E (gsel S J E H) *ᵥ (fun _ => 1) = 0 := by
  have hp := positive_of_stability hb.1
  have hu := hb.2.2.2.2.1.1.2.2.1
  have e : 1 - timeOf J = tauOf J := sub_sub_cancel 1 _
  have h' := hsums cstar hc0 hc1 Λ hbox cf hc h.degree M H hH (timeOf J) E (gsel S J E H) 𝒢 h.time.1 h.time.2 hE
  simp only [← h.walk] at h'
  rw [Cmat_real]
  refine h' hp ?_
  rw [e]
  rwa [Xmat] at hu

/-- The two Ward identities for the pair `(z₁, z̄₂)`. -/
lemma wardPair {z₁ z₂ : ℂ} {g₁ g₂ : Λ → ℂ} (h₁ : SolvesShifted H S (timeOf J) z₁ g₁)
    (h₂ : SolvesShifted H S (timeOf J) z₂ g₂) (hH : H.IsHermitian) :
    WardPair S (tauOf J) (specGap z₁ (conj z₂)) (traceGap g₁ (fun x => conj (g₂ x)))
      (Xmat S J H z₁ z₂ g₁ g₂) := by
  set s := timeOf J with hs
  have eτ : 1 - s = tauOf J := sub_sub_cancel 1 _
  set A₁ := shiftedArg H S s z₁ g₁ with hA₁
  set A₂ := shiftedArg H S s z₂ g₂ with hA₂
  set v := traceGap g₁ (fun x => conj (g₂ x)) with hv
  set d : Λ → ℂ := fun x => specGap z₁ (conj z₂) + ((tauOf J : ℂ) • (cplx S *ᵥ v)) x with hd
  have hG₁ : shiftedResolvent H S s z₁ g₁ = A₁⁻¹ := rfl
  have hG₂ : (shiftedResolvent H S s z₂ g₂)ᴴ = (A₂ᴴ)⁻¹ := by
    rw [shiftedResolvent, ← hA₂, conjTranspose_nonsing_inv]
  have u₁ : IsUnit A₁.det := (isUnit_iff_isUnit_det _).1 h₁.1
  have u₂ : IsUnit (A₂ᴴ).det := by
    rw [det_conjTranspose]
    exact ((isUnit_iff_isUnit_det _).1 h₂.1).star
  -- the difference of the two shifted arguments
  have hdiff : A₂ᴴ - A₁ = (2 * Complex.I) • orbDiag d := by
    have hS : ∀ f : Λ → ℂ, ∀ x, conj ((cplx S *ᵥ f) x) = (cplx S *ᵥ fun y => conj (f y)) x := fun f x => by
      simp only [mulVec, dotProduct, map_sum, map_mul]
      exact Finset.sum_congr rfl fun y _ => by simp [cplx]
    have hdx : ∀ x, (z₁ - conj z₂) + (tauOf J : ℂ) * ((cplx S *ᵥ g₁) x - conj ((cplx S *ᵥ g₂) x)) =
        2 * Complex.I * d x := fun x => by
      have e1 : (cplx S *ᵥ g₁) x - conj ((cplx S *ᵥ g₂) x) = 2 * Complex.I * (cplx S *ᵥ v) x := by
        have e2 : (fun y => g₁ y - conj (g₂ y)) = (2 * Complex.I) • v := by
          funext y
          rw [Pi.smul_apply, smul_eq_mul, hv, traceGap]
          field_simp
        rw [hS, ← Pi.sub_apply, ← mulVec_sub]
        change (cplx S *ᵥ fun y => g₁ y - conj (g₂ y)) x = _
        rw [e2, mulVec_smul, Pi.smul_apply, smul_eq_mul]
      rw [e1, hd]
      simp only [specGap, Pi.smul_apply, smul_eq_mul]
      field_simp
    have eA₂ : A₂ᴴ = H - conj z₂ • 1 - (tauOf J : ℂ) • orbDiag (fun x => conj ((cplx S *ᵥ g₂) x)) := by
      rw [hA₂, shiftedArg, eτ, conjTranspose_sub, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul,
        conjTranspose_one, hH.eq]
      congr 1
      rw [orbDiag, orbDiag, diagonal_conjTranspose, Complex.star_def, Complex.conj_ofReal]
      rfl
    rw [eA₂, hA₁, shiftedArg, eτ]
    ext p q
    simp only [Matrix.sub_apply, Matrix.smul_apply, orbDiag, smul_eq_mul]
    rcases eq_or_ne p q with rfl | hpq
    · simp only [one_apply_eq, diagonal_apply_eq]
      linear_combination hdx p.1
    · simp only [one_apply_ne hpq, diagonal_apply_ne _ hpq]
      ring
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have htr₁ : ∀ x, siteTrace A₁⁻¹ x = g₁ x := fun x => (h₁.2 x).symm
  have htr₂ : ∀ x, siteTrace (A₂ᴴ)⁻¹ x = conj (g₂ x) := fun x => by
    rw [← conjTranspose_nonsing_inv, h₂.2 x, shiftedResolvent, ← hA₂]
    simp only [siteTrace, conjTranspose_apply, map_mul, map_sum, map_inv₀, map_natCast, Complex.star_def]
  have htr : ∀ x, siteTrace (A₁⁻¹ - (A₂ᴴ)⁻¹) x = 2 * Complex.I * v x := fun x => by
    have e1 : siteTrace (A₁⁻¹ - (A₂ᴴ)⁻¹) x = siteTrace A₁⁻¹ x - siteTrace (A₂ᴴ)⁻¹ x := by
      simp only [siteTrace, Matrix.sub_apply, Finset.sum_sub_distrib, mul_sub]
    rw [e1, htr₁, htr₂, hv, traceGap]
    field_simp
  have hsm : ∀ (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ),
      siteTrace ((2 * Complex.I) • Z) x = 2 * Complex.I * siteTrace Z x := fun Z x => by
    simp only [siteTrace, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    ring
  have r₁ : A₁⁻¹ - (A₂ᴴ)⁻¹ = (2 * Complex.I) • (A₁⁻¹ * orbDiag d * (A₂ᴴ)⁻¹) := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← hdiff, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
      mul_nonsing_inv _ u₂, Matrix.mul_one, nonsing_inv_mul _ u₁, Matrix.one_mul]
  have r₂ : A₁⁻¹ - (A₂ᴴ)⁻¹ = (2 * Complex.I) • ((A₂ᴴ)⁻¹ * orbDiag d * A₁⁻¹) := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← hdiff, Matrix.mul_sub, Matrix.sub_mul, nonsing_inv_mul _ u₂,
      Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ u₁, Matrix.mul_one]
  have hX : Xmat S J H z₁ z₂ g₁ g₂ = twoRes A₁⁻¹ (A₂ᴴ)⁻¹ := by
    rw [Xmat, ← hs, hG₁, hG₂]
  refine ⟨?_, ?_⟩
  · funext x
    change (Xmat S J H z₁ z₂ g₁ g₂ *ᵥ d) x = v x
    have e := htr x
    rw [r₁, hsm, QD.Lib.siteTrace_mul_orbDiag_mul] at e
    rw [hX]
    exact mul_left_cancel₀ h2I e
  · funext x
    change ((Xmat S J H z₁ z₂ g₁ g₂)ᵀ *ᵥ d) x = v x
    have e := htr x
    rw [r₂, hsm, QD.Lib.siteTrace_mul_orbDiag_mul] at e
    rw [hX, ← QD.Lib.twoRes_swap]
    exact mul_left_cancel₀ h2I e

end QD.M9Realrelative
