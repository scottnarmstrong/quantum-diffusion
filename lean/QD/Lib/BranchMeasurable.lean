module

public import QD.Lib.BranchRegularity.OkRight
public import QD.Lib.ItoTools
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Sequences
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Library: measurability of the branch of Proposition 5.1 and of the failure sets of the exit time

Definition 8.10 and the proof of Proposition 8.11 (test vectors known at `s_in`). The branch of Proposition 5.1
is cut out by closed conditions (the equation, `Im g ≥ 0`) inside the open set `BranchOpen` (the matrix `H' - z - τ diag(S g)`
invertible, and at `η = 0` also `S Im g > 0` and `1 - τ X⁺⁺ S` invertible). A set closed inside an open set of a locally compact
second countable space is σ-compact, so its continuous images are Borel (`measurableSet_image_of_seqClosed`). Hence: the bounds
`ok` of the exit time (`QD.Lib.BranchRegularity.okAt`) are closed at a fixed time (`okAt_const_of_tendsto`), the failure set
`{ω | ¬ ok ω q}` is in `ℱ_q` (`measurableSet_not_okAt`), the trace field on the branch of a measurable Hermitian input is
measurable (`measurable_branch`), and so is its shifted resolvent (`measurable_shiftedResolvent`).
(Moved from the proof of Proposition 8.11.)
-/

@[expose] public section

namespace QD.Lib.BranchMeasurable

open QD.Lib.BranchRegularity

section Open

open Filter Topology Set
open scoped Matrix



/-- **Continuous images of relatively closed sets are Borel**: `A ⊆ V` with `V` open and `A` closed under limits in `V`. -/
lemma measurableSet_image_of_seqClosed {X Y : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {A V : Set X} (hV : IsOpen V) (hAV : A ⊆ V)
    (hA : ∀ (x : ℕ → X) (p : X), (∀ k, x k ∈ A) → Tendsto x atTop (𝓝 p) → p ∈ V → p ∈ A)
    {f : X → Y} (hf : Continuous f) : MeasurableSet (f '' A) := by
  have : LocallyCompactSpace V := hV.locallyCompactSpace
  obtain ⟨K, hK, hKV⟩ := isSigmaCompact_iff_sigmaCompactSpace.2 (inferInstance : SigmaCompactSpace V)
  have hcl : closure A ∩ V ⊆ A := by
    rintro p ⟨hp, hpV⟩
    obtain ⟨x, hx, hxp⟩ := mem_closure_iff_seq_limit.1 hp
    exact hA x p hx hxp hpV
  have e : A = ⋃ n, closure A ∩ K n := by
    refine Subset.antisymm (fun p hp => ?_) (iUnion_subset fun n => ?_)
    · rw [← hKV] at hAV
      obtain ⟨n, hn⟩ := mem_iUnion.1 (hAV hp)
      exact mem_iUnion.2 ⟨n, subset_closure hp, hn⟩
    · refine (subset_inter inter_subset_left ?_).trans hcl
      exact inter_subset_right.trans (hKV ▸ subset_iUnion K n)
  rw [e, image_iUnion]
  exact MeasurableSet.iUnion fun n => (((hK n).inter_left isClosed_closure).image hf).measurableSet

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ}

/-- The open conditions of the branch at `(H, g)`. -/
def BranchOpen (H : Matrix (σ × Fin M) (σ × Fin M) ℂ) (S : Matrix σ σ ℝ) (s : ℝ) (z : ℂ) (g : σ → ℂ) : Prop :=
  IsUnit (shiftedArg H S s z g) ∧ (z.im = 0 → (∀ x, 0 < (S *ᵥ fun y => (g y).im) x) ∧
    IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H S s (z.re : ℂ) g) (shiftedResolvent H S s (z.re : ℂ) g) *
      cplx S)))

lemma re_ofReal_eq {z : ℂ} (hz : z.im = 0) : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [hz])

lemma branchOpen_of_branch {H : Matrix (σ × Fin M) (σ × Fin M) ℂ} {S : Matrix σ σ ℝ} {s : ℝ} {z : ℂ} {g : σ → ℂ}
    (h : M4.IsStabilityBranch H S s z g) : BranchOpen H S s z g := by
  rcases h with h | ⟨hz, h⟩
  · exact ⟨h.2.1.1, fun hz => absurd hz h.1.ne'⟩
  · have e := re_ofReal_eq hz
    refine ⟨?_, fun _ => ⟨h.2.2.1, h.2.2.2⟩⟩
    have := h.2.1.1
    rwa [e] at this

lemma isOpen_isUnit_matrix {n : Type*} [Fintype n] [DecidableEq n] :
    IsOpen {A : Matrix n n ℂ | IsUnit A} := by
  have e : {A : Matrix n n ℂ | IsUnit A} = (fun A : Matrix n n ℂ => A.det) ⁻¹' {x | x ≠ 0} := by
    ext A; simp [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [e]
  exact isOpen_ne.preimage (continuous_id.matrix_det)

lemma isOpen_branchOpen (S : Matrix σ σ ℝ) (s : ℝ) (z : ℂ) :
    IsOpen {p : Matrix (σ × Fin M) (σ × Fin M) ℂ × (σ → ℂ) | BranchOpen p.1 S s z p.2} := by
  have harg : ∀ w : ℂ, Continuous fun p : Matrix (σ × Fin M) (σ × Fin M) ℂ × (σ → ℂ) => shiftedArg p.1 S s w p.2 :=
    fun w => (continuous_shiftedArg S w).comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hU : ∀ w : ℂ, IsOpen {p : Matrix (σ × Fin M) (σ × Fin M) ℂ × (σ → ℂ) | IsUnit (shiftedArg p.1 S s w p.2)} :=
    fun w => isOpen_isUnit_matrix.preimage (harg w)
  by_cases hz : z.im = 0
  · have e := re_ofReal_eq hz
    -- the resolvent is continuous where the matrix is invertible
    have hG : ContinuousOn (fun p : Matrix (σ × Fin M) (σ × Fin M) ℂ × (σ → ℂ) =>
        shiftedResolvent p.1 S s (z.re : ℂ) p.2) {p | IsUnit (shiftedArg p.1 S s (z.re : ℂ) p.2)} := by
      intro p hp
      refine ContinuousAt.continuousWithinAt ?_
      exact (continuousAt_shiftedResolvent (q := (p.1, s, p.2)) hp).comp
        (f := fun p : Matrix (σ × Fin M) (σ × Fin M) ℂ × (σ → ℂ) => (p.1, s, p.2))
        (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousAt
    have hdet : ContinuousOn (fun p : Matrix (σ × Fin M) (σ × Fin M) ℂ × (σ → ℂ) =>
        (1 - ((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent p.1 S s (z.re : ℂ) p.2)
          (shiftedResolvent p.1 S s (z.re : ℂ) p.2) * cplx S)).det)
        {p | IsUnit (shiftedArg p.1 S s (z.re : ℂ) p.2)} := by
      refine continuous_id.matrix_det.comp_continuousOn (continuousOn_const.sub
        ((continuous_const_smul (((1 - s : ℝ) : ℂ))).comp_continuousOn ?_))
      exact (continuous_id.matrix_mul continuous_const).comp_continuousOn (continuous_twoRes.comp_continuousOn hG)
    have hpos : Continuous fun p : Matrix (σ × Fin M) (σ × Fin M) ℂ × (σ → ℂ) =>
        (S *ᵥ fun y => (p.2 y).im) := by
      refine continuous_pi fun x => ?_
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun y _ => continuous_const.mul
        (Complex.continuous_im.comp ((continuous_apply y).comp continuous_snd))
    have e2 : {p : Matrix (σ × Fin M) (σ × Fin M) ℂ × (σ → ℂ) | BranchOpen p.1 S s z p.2} =
        ({p | IsUnit (shiftedArg p.1 S s (z.re : ℂ) p.2)} ∩ (fun p : Matrix (σ × Fin M) (σ × Fin M) ℂ × (σ → ℂ) =>
          (1 - ((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent p.1 S s (z.re : ℂ) p.2)
            (shiftedResolvent p.1 S s (z.re : ℂ) p.2) * cplx S)).det) ⁻¹' {x | x ≠ 0}) ∩
          ⋂ x, {p | 0 < (S *ᵥ fun y => (p.2 y).im) x} := by
      ext p
      simp only [BranchOpen, hz, true_imp_iff, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter, e,
        Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      tauto
    rw [e2]
    refine (hdet.isOpen_inter_preimage (hU _) isOpen_ne).inter (isOpen_iInter_of_finite fun x => ?_)
    exact isOpen_lt continuous_const ((continuous_apply x).comp hpos)
  · have e2 : {p : Matrix (σ × Fin M) (σ × Fin M) ℂ × (σ → ℂ) | BranchOpen p.1 S s z p.2} =
        {p | IsUnit (shiftedArg p.1 S s z p.2)} := by
      ext p; simp [BranchOpen, hz]
    rw [e2]
    exact hU z

/-- **The branch passes to limits** at which its open conditions hold. -/
lemma branch_of_tendsto {S : Matrix σ σ ℝ} {s : ℝ} {z : ℂ} {Hk : ℕ → Matrix (σ × Fin M) (σ × Fin M) ℂ}
    {H : Matrix (σ × Fin M) (σ × Fin M) ℂ} {gk : ℕ → σ → ℂ} {g : σ → ℂ} (hH : Tendsto Hk atTop (𝓝 H))
    (hg : Tendsto gk atTop (𝓝 g)) (hbr : ∀ k, M4.IsStabilityBranch (Hk k) S s z (gk k)) (ho : BranchOpen H S s z g) :
    M4.IsStabilityBranch H S s z g := by
  by_cases hz : z.im = 0
  · have e := re_ofReal_eq hz
    have hpb : ∀ k, IsPositiveBranch (Hk k) S s z.re (gk k) := fun k => by
      rcases hbr k with h | ⟨-, h⟩
      · exact absurd hz h.1.ne'
      · exact h
    have hsol := solvesShifted_of_tendsto (u := fun _ => s) hH tendsto_const_nhds hg (fun k => (hpb k).2.1)
      (by rw [e]; exact ho.1)
    exact Or.inr ⟨hz, (hpb 0).1, hsol.1, (ho.2 hz).1, (ho.2 hz).2⟩
  · have hup : ∀ k, IsUpperSolution (Hk k) S s z (gk k) := fun k => by
      rcases hbr k with h | ⟨h, -⟩
      · exact h
      · exact absurd h hz
    have hsol := solvesShifted_of_tendsto (u := fun _ => s) hH tendsto_const_nhds hg (fun k => (hup k).2.1) ho.1
    refine Or.inl ⟨(hup 0).1, hsol.1, fun x => ?_⟩
    exact ge_of_tendsto' ((Complex.continuous_im.tendsto _).comp (((continuous_apply x).tendsto g).comp hg))
      fun k => (hup k).2.2 x

end Open

section Failure

open Filter Topology MeasureTheory
open scoped Matrix NNReal ComplexConjugate



variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **`ok` is closed at a fixed time** along inputs, initial inputs and trace fields converging to a point where the open
conditions of the branch hold. -/
theorem okAt_const_of_tendsto {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {cont : Bool} {n : ℕ} {L R ε₂ E η J : ℝ} {sIn sFin : ℝ≥0} {qpol qstar : ℕ} {Cd : ℝ}
    {further : List (ℕ × ℝ)} {qmax : ℝ≥0 → ℕ} (hη : 0 ≤ η) (hE : E ^ 2 ≤ 4)
    (hlam : 1 / 2 < ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖)
    (hcont : cont = true → 0 < Cd ∧ ∀ F ∈ further, 0 < F.2) (hjump : cont = false → 0 < L ∧ 0 < qpol)
    {t : ℝ≥0} (ht1 : (t : ℝ) ≤ 1) (htη : η = 0 → (t : ℝ) < 1) (hjt : cont = false → (t : ℝ) < 1)
    {Hk : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {gk g₀k : ℕ → Λ → ℂ}
    {g g₀ : Λ → ℂ} {G₀k : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hH : Tendsto Hk atTop (𝓝 H)) (hg : Tendsto gk atTop (𝓝 g)) (hg₀ : Tendsto g₀k atTop (𝓝 g₀))
    (hG₀ : Tendsto G₀k atTop (𝓝 G₀)) (hopen : BranchOpen H (walkMatrix c Λ) t ⟨E, η⟩ g)
    (hok : ∀ k, okAt cont n L R ε₂ η (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) ⟨E, η⟩ (walkMatrix c Λ) J
      sIn sFin qpol qstar Cd further qmax (g₀k k) (G₀k k) (fun _ => Hk k) (fun _ => gk k) t) :
    okAt cont n L R ε₂ η (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) ⟨E, η⟩ (walkMatrix c Λ) J
      sIn sFin qpol qstar Cd further qmax g₀ G₀ (fun _ => H) (fun _ => g) t := by
  set S := walkMatrix c Λ
  simp only [okAt, Real.toNNReal_coe] at hok ⊢
  have hpos : 0 < 1 - (t : ℝ) + η := by
    rcases hη.eq_or_lt with h0 | h0
    · rw [← h0]; linarith [htη h0.symm]
    · linarith
  obtain ⟨hK, hK'⟩ := continuousAt_walkKernels (Λ := Λ) hc hdeg hη hE hlam t.2 ht1 htη
  have hbr := branch_of_tendsto hH hg (fun k => (hok k).1) hopen
  have h2 : Tendsto (fun k => (Hk k, (t : ℝ), gk k)) atTop (𝓝 (H, (t : ℝ), g)) :=
    hH.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hg)
  have h3 := (continuousAt_shiftedResolvent (S := S) (z := ⟨E, η⟩) (q := (H, (t : ℝ), g)) hopen.1).tendsto.comp h2
  have hG : Tendsto (fun k => shiftedResolvent (Hk k) S t ⟨E, η⟩ (gk k)) atTop
      (𝓝 (shiftedResolvent H S t ⟨E, η⟩ g)) := h3
  have hs : Tendsto (fun _ : ℕ => (t : ℝ)) atTop (𝓝 (t : ℝ)) := tendsto_const_nhds
  refine ⟨hbr, basicBounds_of_tendsto tendsto_const_nhds hG₀ hG fun k => (hok k).2.1, fun hct =>
    offDiagonalBound_of_tendsto hH fun k => (hok k).2.2.1 hct,
    evolutionCore_of_tendsto hs hG hg hpos hK hK' fun k => (hok k).2.2.2.1, fun hct =>
    momentHyp_of_tendsto hs hG hpos hK' fun k => (hok k).2.2.2.2.1 hct, fun hcf => ?_, ?_⟩
  · exact jumpWeightedHyp_of_tendsto hg₀ (hjump hcf).1 (hjt hcf) hη hs hG
      (fun hp => Eventually.of_forall fun _ => hp) fun k => (hok k).2.2.2.2.2.1 hcf
  · cases cont with
    | true =>
      obtain ⟨hCd, hfur⟩ := hcont rfl
      have hT := fun k => (hok k).2.2.2.2.2.2
      simp only [ite_true] at hT ⊢
      exact continuationTests_of_tendsto hCd hfur hpos hs (Eventually.of_forall fun _ => rfl) hg₀ hG₀ hG hT
    | false =>
      obtain ⟨hL, hqpol⟩ := hjump rfl
      have hT := fun k => (hok k).2.2.2.2.2.2
      simp only [Bool.false_eq_true, ite_false] at hT ⊢
      exact jumpTests_of_tendsto hqpol hL (hjt rfl) hη hs (Eventually.of_forall fun _ => rfl) hG hg₀ hG₀ hT

/-- `okAt` at a time reads the paths only at that time. -/
lemma okAt_iff_const {cont : Bool} {n : ℕ} {L R ε₂ η : ℝ} {m z : ℂ} {S : Matrix Λ Λ ℝ} {J : ℝ} {sIn sFin : ℝ≥0}
    {qpol qstar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {qmax : ℝ≥0 → ℕ} {g₀ : Λ → ℂ}
    {G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {H' : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : ℝ≥0 → Λ → ℂ}
    (q : ℝ≥0) :
    okAt cont n L R ε₂ η m z S J sIn sFin qpol qstar Cd further qmax g₀ G₀ H' g q ↔
      okAt cont n L R ε₂ η m z S J sIn sFin qpol qstar Cd further qmax g₀ G₀ (fun _ => H' q) (fun _ => g q) q := by
  simp only [okAt, Real.toNNReal_coe]

lemma isHermitian_of_tendsto {n : Type*} {Hk : ℕ → Matrix n n ℂ} {H : Matrix n n ℂ} (hH : Tendsto Hk atTop (𝓝 H))
    (h : ∀ k, (Hk k).IsHermitian) : H.IsHermitian := by
  have h1 : Tendsto (fun k => (Hk k)ᴴ) atTop (𝓝 Hᴴ) := (continuous_id.matrix_conjTranspose.tendsto H).comp hH
  exact tendsto_nhds_unique (h1.congr fun k => h k) hH

/-- A pair of inputs `(H, H₀)`, as functions. -/
abbrev InputPair (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) : Type :=
  (Λ × Fin M → Λ × Fin M → ℂ) × (Λ × Fin M → Λ × Fin M → ℂ)

/-- The `(H, H₀, g, g₀)` with `H, H₀` Hermitian, `g₀` on the branch at `s₀` and the bounds at `q`. -/
def okSet (c : Cond) (cont : Bool) (n : ℕ) (L R ε₂ E η J s₀ : ℝ) (sIn sFin : ℝ≥0) (qpol qstar : ℕ) (Cd : ℝ)
    (further : List (ℕ × ℝ)) (qmax : ℝ≥0 → ℕ) (q : ℝ≥0) : Set (InputPair Λ M × ((Λ → ℂ) × (Λ → ℂ))) :=
  {p | (Matrix.of p.1.1).IsHermitian ∧ (Matrix.of p.1.2).IsHermitian ∧
    M4.IsStabilityBranch (Matrix.of p.1.2) (walkMatrix c Λ) s₀ ⟨E, η⟩ p.2.2 ∧
    okAt cont n L R ε₂ η (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) ⟨E, η⟩ (walkMatrix c Λ) J sIn sFin qpol
      qstar Cd further qmax p.2.2 (shiftedResolvent (Matrix.of p.1.2) (walkMatrix c Λ) s₀ ⟨E, η⟩ p.2.2)
      (fun _ => Matrix.of p.1.1) (fun _ => p.2.1) q}

/-- **The inputs at which the bounds hold form a Borel set.** -/
theorem measurableSet_image_okSet {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {cont : Bool} {n : ℕ} {L R ε₂ E η J s₀ : ℝ} {sIn sFin : ℝ≥0} {qpol qstar : ℕ} {Cd : ℝ}
    {further : List (ℕ × ℝ)} {qmax : ℝ≥0 → ℕ} (hη : 0 ≤ η) (hE : E ^ 2 ≤ 4)
    (hlam : 1 / 2 < ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖)
    (hcont : cont = true → 0 < Cd ∧ ∀ F ∈ further, 0 < F.2) (hjump : cont = false → 0 < L ∧ 0 < qpol)
    {q : ℝ≥0} (hq1 : (q : ℝ) ≤ 1) (hqη : η = 0 → (q : ℝ) < 1) (hjq : cont = false → (q : ℝ) < 1) :
    MeasurableSet (Prod.fst '' okSet (Λ := Λ) (M := M) c cont n L R ε₂ E η J s₀ sIn sFin qpol qstar Cd further qmax q) := by
  set S := walkMatrix c Λ
  set z : ℂ := ⟨E, η⟩
  have c1 : Continuous fun p : InputPair Λ M × ((Λ → ℂ) × (Λ → ℂ)) =>
      ((Matrix.of p.1.1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), p.2.1) :=
    (continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)
  have c2 : Continuous fun p : InputPair Λ M × ((Λ → ℂ) × (Λ → ℂ)) =>
      ((Matrix.of p.1.2 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), p.2.2) :=
    (continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)
  have hV : IsOpen {p : InputPair Λ M × ((Λ → ℂ) × (Λ → ℂ)) |
      BranchOpen (Matrix.of p.1.1) S q z p.2.1 ∧ BranchOpen (Matrix.of p.1.2) S s₀ z p.2.2} :=
    ((isOpen_branchOpen (M := M) S q z).preimage c1).inter ((isOpen_branchOpen (M := M) S s₀ z).preimage c2)
  refine measurableSet_image_of_seqClosed hV (fun p hp => ⟨branchOpen_of_branch hp.2.2.2.1,
    branchOpen_of_branch hp.2.2.1⟩) ?_ continuous_fst
  intro x p hx hxp hpV
  have h1 : Tendsto (fun k => Matrix.of (x k).1.1) atTop (𝓝 (Matrix.of p.1.1)) :=
    ((continuous_fst.comp continuous_fst).tendsto p).comp hxp
  have h2 : Tendsto (fun k => Matrix.of (x k).1.2) atTop (𝓝 (Matrix.of p.1.2)) :=
    ((continuous_snd.comp continuous_fst).tendsto p).comp hxp
  have h3 : Tendsto (fun k => (x k).2.1) atTop (𝓝 p.2.1) := ((continuous_fst.comp continuous_snd).tendsto p).comp hxp
  have h4 : Tendsto (fun k => (x k).2.2) atTop (𝓝 p.2.2) := ((continuous_snd.comp continuous_snd).tendsto p).comp hxp
  have h5 : Tendsto (fun k => (Matrix.of (x k).1.2, s₀, (x k).2.2)) atTop (𝓝 (Matrix.of p.1.2, s₀, p.2.2)) :=
    h2.prodMk_nhds (tendsto_const_nhds.prodMk_nhds h4)
  have h6 := (continuousAt_shiftedResolvent (S := S) (z := z) (q := (Matrix.of p.1.2, s₀, p.2.2)) hpV.2.1).tendsto.comp h5
  have hG₀ : Tendsto (fun k => shiftedResolvent (Matrix.of (x k).1.2) S s₀ z (x k).2.2) atTop
      (𝓝 (shiftedResolvent (Matrix.of p.1.2) S s₀ z p.2.2)) := h6
  refine ⟨isHermitian_of_tendsto h1 fun k => (hx k).1, isHermitian_of_tendsto h2 fun k => (hx k).2.1,
    branch_of_tendsto h2 h4 (fun k => (hx k).2.2.1) hpV.2, ?_⟩
  exact okAt_const_of_tendsto hc hdeg hη hE hlam hcont hjump hq1 hqη hjq h1 h3 h4 hG₀ hpV.1 fun k => (hx k).2.2.2

/-- **The failure set at a time is known at that time.** -/
theorem measurableSet_not_okAt (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {cont : Bool} {n : ℕ} {L R ε₂ E η J s₀ : ℝ} {sIn sFin : ℝ≥0} {qpol qstar : ℕ} {Cd : ℝ}
    {further : List (ℕ × ℝ)} {qmax : ℝ≥0 → ℕ} (hη : 0 ≤ η) (hE : E ^ 2 ≤ 4)
    (hlam : 1 / 2 < ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖)
    (hcont : cont = true → 0 < Cd ∧ ∀ F ∈ further, 0 < F.2) (hjump : cont = false → 0 < L ∧ 0 < qpol)
    {q : ℝ≥0} (hq1 : (q : ℝ) ≤ 1) (hqη : η = 0 → (q : ℝ) < 1) (hjq : cont = false → (q : ℝ) < 1)
    (hs₀ : 0 ≤ s₀ ∧ s₀ ≤ 1) {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {H₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : Ω → Λ → ℂ}
    {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : ℝ≥0 → Ω → Λ → ℂ}
    (hH₀m : Measurable[ℱ q] H₀) (hH₀ : ∀ ω, (H₀ ω).IsHermitian)
    (hg₀ : ∀ ω, M4.IsStabilityBranch (H₀ ω) (walkMatrix c Λ) s₀ ⟨E, η⟩ (g₀ ω))
    (hH'm : Measurable[ℱ q] (H' q)) (hH' : ∀ ω, (H' q ω).IsHermitian)
    (hg : ∀ ω, (∃ g', M4.IsStabilityBranch (H' q ω) (walkMatrix c Λ) q ⟨E, η⟩ g') →
      M4.IsStabilityBranch (H' q ω) (walkMatrix c Λ) q ⟨E, η⟩ (g q ω)) :
    MeasurableSet[ℱ q] {ω | ¬ okAt cont n L R ε₂ η (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) ⟨E, η⟩
      (walkMatrix c Λ) J sIn sFin qpol qstar Cd further qmax (g₀ ω)
      (shiftedResolvent (H₀ ω) (walkMatrix c Λ) s₀ ⟨E, η⟩ (g₀ ω)) (fun t => H' t ω) (fun t => g t ω) q} := by
  have hB := measurableSet_image_okSet (Λ := Λ) (M := M) (fun x j => hc0.le.trans (hc x j)) hdeg (cont := cont) (n := n)
    (R := R) (ε₂ := ε₂) (J := J) (s₀ := s₀) (sIn := sIn) (sFin := sFin) (qstar := qstar) (further := further)
    (qmax := qmax) hη hE hlam hcont hjump hq1 hqη hjq
  have hφ : Measurable[ℱ q] fun ω => ((Matrix.of.symm (H' q ω), Matrix.of.symm (H₀ ω)) : InputPair Λ M) :=
    Measurable.prodMk hH'm hH₀m
  refine (hφ hB).compl.congr ?_
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage, Set.mem_image, not_iff_not]
  rw [okAt_iff_const]
  constructor
  · rintro ⟨p, ⟨-, -, hb₀, hp⟩, hpe⟩
    have e1 : Matrix.of p.1.1 = H' q ω := by rw [hpe]; rfl
    have e2 : Matrix.of p.1.2 = H₀ ω := by rw [hpe]; rfl
    rw [e1, e2] at hp
    rw [e2] at hb₀
    have hbq := hp.1
    have u1 : p.2.1 = g q ω := branch_unique hstab hc0 hc1 hbox hc hdeg hM (hH' ω) q.2 hq1 hbq (hg ω ⟨_, hbq⟩)
    have u2 : p.2.2 = g₀ ω := branch_unique hstab hc0 hc1 hbox hc hdeg hM (hH₀ ω) hs₀.1 hs₀.2 hb₀ (hg₀ ω)
    rw [u1, u2] at hp
    exact hp
  · intro h
    exact ⟨((Matrix.of.symm (H' q ω), Matrix.of.symm (H₀ ω)), (g q ω, g₀ ω)), ⟨hH' ω, hH₀ ω, hg₀ ω, h⟩, rfl⟩

end Failure

section Measurable

open MeasureTheory Filter Topology Set
open scoped Matrix



variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The branch of a measurable Hermitian input is measurable.** -/
theorem measurable_branch (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {s₀ : ℝ} (hs₀ : 0 ≤ s₀ ∧ s₀ ≤ 1) {z : ℂ} {α : Type*} {mα : MeasurableSpace α}
    {H : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {gb : α → Λ → ℂ} (hHm : Measurable H) (hH : ∀ a, (H a).IsHermitian)
    (hb : ∀ a, M4.IsStabilityBranch (H a) (walkMatrix c Λ) s₀ z (gb a)) : Measurable gb := by
  set S := walkMatrix c Λ
  refine measurable_of_isOpen fun O hO => ?_
  let A : Set ((Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ)) :=
    {p | (Matrix.of p.1).IsHermitian ∧ M4.IsStabilityBranch (Matrix.of p.1) S s₀ z p.2 ∧ p.2 ∈ O}
  have c1 : Continuous fun p : (Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ) =>
      ((Matrix.of p.1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), p.2) := continuous_fst.prodMk continuous_snd
  have hV : IsOpen {p : (Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ) | BranchOpen (Matrix.of p.1) S s₀ z p.2 ∧ p.2 ∈ O} :=
    ((isOpen_branchOpen (M := M) S s₀ z).preimage c1).inter (hO.preimage continuous_snd)
  have hA : MeasurableSet (Prod.fst '' A) := by
    refine measurableSet_image_of_seqClosed hV (fun p hp => ⟨branchOpen_of_branch hp.2.1, hp.2.2⟩) ?_ continuous_fst
    intro x p hx hxp hpV
    have h1 : Tendsto (fun k => Matrix.of (x k).1) atTop (𝓝 (Matrix.of p.1)) := (continuous_fst.tendsto p).comp hxp
    have h2 : Tendsto (fun k => (x k).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hxp
    exact ⟨isHermitian_of_tendsto h1 fun k => (hx k).1, branch_of_tendsto h1 h2 (fun k => (hx k).2.1) hpV.1, hpV.2⟩
  have hφ : Measurable fun a => (Matrix.of.symm (H a) : Λ × Fin M → Λ × Fin M → ℂ) := hHm
  refine (hφ hA).congr ?_
  ext a
  simp only [mem_preimage, mem_image]
  constructor
  · rintro ⟨p, ⟨hp1, hp2, hp3⟩, hpe⟩
    have e : Matrix.of p.1 = H a := by rw [hpe]; rfl
    rw [e] at hp2
    rwa [branch_unique hstab hc0 hc1 hbox hc hdeg hM (hH a) hs₀.1 hs₀.2 hp2 (hb a)] at hp3
  · intro h
    exact ⟨(Matrix.of.symm (H a), gb a), ⟨hH a, hb a, h⟩, rfl⟩

/-- **The shifted resolvent of a measurable input and a measurable trace field is measurable.** -/
lemma measurable_shiftedResolvent {α : Type*} {mα : MeasurableSpace α} {S : Matrix Λ Λ ℝ} {s : ℝ} {z : ℂ}
    {H : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {gb : α → Λ → ℂ} (hHm : Measurable H) (hgm : Measurable gb) :
    Measurable fun a => shiftedResolvent (H a) S s z (gb a) := by
  refine QD.Lib.ItoTools.measurable_matinv ?_
  have hc : Continuous fun p : (Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ) => (shiftedArg (Matrix.of p.1) S s z p.2 :
      Λ × Fin M → Λ × Fin M → ℂ) :=
    (continuous_shiftedArg S z).comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hφ : Measurable fun a => ((Matrix.of.symm (H a) : Λ × Fin M → Λ × Fin M → ℂ), gb a) := hHm.prodMk hgm
  exact hc.measurable.comp hφ

end Measurable

end QD.Lib.BranchMeasurable
