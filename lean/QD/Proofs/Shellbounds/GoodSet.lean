module

public import QD.Proofs.Shellbounds.Spectral
public import QD.Lib.MeasurableFrame
public import QD.Lib.BranchRegularity.ClosedBounds
public import QD.Lib.BranchRegularity.Branch

/-!
# Proposition 19.4: the Borel set of matrices on which the shell bounds hold

The conditions on a matrix `h`, for the ball `𝖢` of radius `l` about `x₀` and
`𝖢⁺ = P`: `h` is good; its resolvent entries on `P` have uniform boundary values on `I' = [a, b]` and stay within `e₁` of the
height `η_L` below it (15.2); its entries on `P` are at most `bn` (Proposition 15.1); the hopping blocks have the lower bound
`L^{-ν₅}/2` (19.8); and at each energy `E'` of the mesh, `‖A(E')⁻¹‖ ≤ r`, `‖ℛ‖ ≤ r`, the imaginary part
`X(E') = [Im G(E' + iη)]_{PP}` has `‖X(E')‖ ≤ r + 1` and `ℛ^* X(E') ℛ ⪰ θ` ((19.8), (19.9) and (15.1)).
-/

@[expose] public section

open MeasureTheory Filter Topology QD.Lib.GoodHamSet QD.Lib.ResolventLimit
open scoped Matrix ComplexOrder

namespace QD.Shellbounds

variable {M : ℕ}

/-- The conditions at one energy `E` of the mesh. -/
def MeshCond (x₀ : Site) (l : ℕ) (r η θ E : ℝ) (h : Mat M) : Prop :=
  (∀ u, vecNorm2 u ≤ r * vecNorm2 (ballMatrix h x₀ l (E : ℂ) *ᵥ u)) ∧
    (∀ u, vecNorm2 (shellLoad h x₀ l *ᵥ u) ≤ r * vecNorm2 u) ∧
    matOpNorm (matImPart (entMat (shellBall x₀ (l + 1)) h (E, η))) ≤ r + 1 ∧
    ((shellLoad h x₀ l)ᴴ * matImPart (entMat (shellBall x₀ (l + 1)) h (E, η)) * shellLoad h x₀ l -
      (θ : ℂ) • (1 : Matrix (shellSet x₀ l × Fin M) (shellSet x₀ l × Fin M) ℂ)).PosSemidef

/-- The hopping lower bound `c‖u‖ ≤ ‖h_{𝒮_{k+1}𝒮_k} u‖` for `k < l`. -/
def HopCond (x₀ : Site) (l : ℕ) (c : ℝ) (h : Mat M) : Prop :=
  ∀ k : ℕ, k < l → ∀ u : shellSet x₀ k × Fin M → ℂ,
    c * vecNorm2 u ≤ vecNorm2 (matCompress h (shellSet x₀ (k + 1)) (shellSet x₀ k) *ᵥ u)

/-- The entries of `h` on `P` are at most `bn`. -/
def EntryCond (P : Finset Site) (bn : ℝ) (h : Mat M) : Prop :=
  ∀ a b : P × Fin M, ‖h (a.1.1, a.2) (b.1.1, b.2)‖ ≤ bn

/-- **The good set.** -/
def goodSet (x₀ : Site) (l : ℕ) (t : ℕ → Set (ℝ × ℝ × ℝ)) (s : Set (ℝ × ℝ)) (ηL e₁ bn c r η θ : ℝ)
    (mesh : Finset ℝ) : Set (Mat M) :=
  {h | QD.Lib.ResolventLimit.Good h} ∩ cauchySet (orb (shellBall x₀ (l + 1))) t ∩
    heightSet (orb (shellBall x₀ (l + 1))) s ηL e₁ ∩ {h | EntryCond (shellBall x₀ (l + 1)) bn h} ∩
    {h | HopCond x₀ l c h} ∩ {h | ∀ E ∈ mesh, MeshCond x₀ l r η θ E h}

/-! ### Measurability -/

lemma measurable_entry' (a b : Site × Fin M) : Measurable fun h : Mat M => h a b :=
  QD.Lib.MeasurableFrame.measurable_entry measurable_id a b

lemma measurable_matCompress (S T : Finset Site) : Measurable fun h : Mat M => matCompress h S T :=
  Matrix.measurable_iff.2 fun _ _ => measurable_entry' _ _

lemma measurable_ballMatrix (x₀ : Site) (l : ℕ) (z : ℂ) : Measurable fun h : Mat M => ballMatrix h x₀ l z := by
  refine Matrix.measurable_iff.2 fun a b => ?_
  simp only [ballMatrix, Matrix.sub_apply]
  exact ((measurable_entry' _ _).sub_const _).sub_const _

lemma measurable_shellLoad (x₀ : Site) (l : ℕ) : Measurable fun h : Mat M => shellLoad h x₀ l := by
  refine Matrix.measurable_iff.2 fun a b => ?_
  simp only [shellLoad]
  split_ifs
  exacts [measurable_const, measurable_entry' _ _, measurable_const]

lemma measurable_entMat (P : Finset Site) {p : ℝ × ℝ} (hp : p.2 ≠ 0) : Measurable fun h : Mat M => entMat P h p :=
  Matrix.measurable_iff.2 fun _ _ => measurable_ent _ _ hp

lemma continuous_vecNorm2 {n : Type*} [Fintype n] : Continuous (vecNorm2 : (n → ℂ) → ℝ) := by
  unfold vecNorm2
  fun_prop

lemma isClosed_lower {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) :
    IsClosed {A : Matrix m n ℂ | ∀ u, c * vecNorm2 u ≤ vecNorm2 (A *ᵥ u)} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun u => isClosed_le continuous_const
    (continuous_vecNorm2.comp (continuous_id.matrix_mulVec continuous_const))

lemma isClosed_upper {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) :
    IsClosed {A : Matrix m n ℂ | ∀ u, vecNorm2 (A *ᵥ u) ≤ c * vecNorm2 u} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun u => isClosed_le (continuous_vecNorm2.comp (continuous_id.matrix_mulVec continuous_const))
    continuous_const

lemma isClosed_inv_lower {n : Type*} [Fintype n] (c : ℝ) :
    IsClosed {A : Matrix n n ℂ | ∀ u, vecNorm2 u ≤ c * vecNorm2 (A *ᵥ u)} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun u => isClosed_le continuous_const
    (continuous_const.mul (continuous_vecNorm2.comp (continuous_id.matrix_mulVec continuous_const)))

lemma continuous_matImPart {n : Type*} [Fintype n] : Continuous fun A : Matrix n n ℂ => matImPart A := by
  unfold matImPart
  fun_prop

lemma measurableSet_meshCond (x₀ : Site) (l : ℕ) (r : ℝ) {η : ℝ} (hη : η ≠ 0) (θ E : ℝ) :
    MeasurableSet {h : Mat M | MeshCond x₀ l r η θ E h} := by
  have hX := (measurable_entMat (M := M) (shellBall x₀ (l + 1)) (p := (E, η)) hη)
  have hR := measurable_shellLoad (M := M) x₀ l
  have m1 := measurable_ballMatrix (M := M) x₀ l (E : ℂ) (isClosed_inv_lower r).measurableSet
  have m2 := hR (isClosed_upper r).measurableSet
  have m3 : MeasurableSet {h : Mat M |
      matOpNorm (matImPart (entMat (shellBall x₀ (l + 1)) h (E, η))) ≤ r + 1} :=
    measurableSet_le ((QD.Lib.BranchRegularity.continuous_matOpNorm.comp continuous_matImPart).measurable.comp hX)
      measurable_const
  have hc : Continuous fun p : (shellBall x₀ (l + 1) × Fin M → shellSet x₀ l × Fin M → ℂ) ×
      (shellBall x₀ (l + 1) × Fin M → shellBall x₀ (l + 1) × Fin M → ℂ) =>
      (Matrix.of p.1)ᴴ * matImPart (Matrix.of p.2) * Matrix.of p.1 -
        (θ : ℂ) • (1 : Matrix (shellSet x₀ l × Fin M) (shellSet x₀ l × Fin M) ℂ) := by
    unfold matImPart
    fun_prop
  have m4 := (hc.measurable.comp (hR.prodMk hX)) QD.Lib.BranchRegularity.isClosed_posSemidef.measurableSet
  refine (((m1.inter m2).inter m3).inter m4).congr ?_
  ext h
  exact ⟨fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨⟨⟨a, b⟩, c⟩, d⟩⟩

lemma measurableSet_goodSet {a b : ℝ} (x₀ : Site) (l : ℕ) {t : ℕ → Set (ℝ × ℝ × ℝ)} (ht : IsCauchyGrid a b t)
    {s : Set (ℝ × ℝ)} {ηL : ℝ} (hηL : 0 < ηL) (hs : IsHeightGrid a b ηL s) (e₁ bn c r : ℝ) {η : ℝ} (hη : η ≠ 0)
    (θ : ℝ) (mesh : Finset ℝ) :
    MeasurableSet (goodSet (M := M) x₀ l t s ηL e₁ bn c r η θ mesh) := by
  set P := shellBall x₀ (l + 1)
  have m1 : MeasurableSet {h : Mat M | EntryCond P bn h} := by
    simp only [EntryCond, Set.ofPred_forall]
    exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
      measurableSet_le (measurable_entry' _ _).norm measurable_const
  have m2 : MeasurableSet {h : Mat M | HopCond x₀ l c h} := by
    refine (MeasurableSet.iInter fun k : Fin l =>
      (measurable_matCompress (M := M) (shellSet x₀ (k.1 + 1)) (shellSet x₀ k.1)) (isClosed_lower c).measurableSet).congr ?_
    ext h
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, HopCond]
    exact ⟨fun H k hk => H ⟨k, hk⟩, fun H k => H k.1 k.2⟩
  have m3 : MeasurableSet {h : Mat M | ∀ E ∈ mesh, MeshCond x₀ l r η θ E h} := by
    refine (MeasurableSet.iInter fun E : mesh => measurableSet_meshCond (M := M) x₀ l r hη θ E.1).congr ?_
    ext h
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun H E hE => H ⟨E, hE⟩, fun H E => H E.1 E.2⟩
  exact ((((measurableSet_good.inter (measurableSet_cauchySet ht _)).inter (measurableSet_heightSet hηL hs _ _)).inter
    m1).inter m2).inter m3

end QD.Shellbounds
