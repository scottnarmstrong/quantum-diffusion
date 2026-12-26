module

public import QD.Defs.M8.Setup
public import QD.Lib.BranchMeasurable
public import QD.Lib.DistOppLimit

/-!
# Library: the inputs satisfying the initial estimate form a Borel set

Definition 13.1. At one parameter the clauses are closed in `(H, g)` inside the open
set where `H - z - τ diag(S g)` is invertible; a relatively closed subset of an open set has Borel images under continuous maps
(`QD.Lib.BranchMeasurable.measurableSet_image_of_seqClosed`). No condition on the walk, and no uniqueness of the upper solution,
is used (`measurableSet_initialEstimate`). Used by `M8CorrectionRuleClaim` and `M8InitlawClaim`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Matrix ComplexConjugate ENNReal

namespace QD.Lib.InitialMeasurable

open QD.Lib.BranchRegularity QD.Lib.BranchMeasurable QD.Lib.DistOppLimit

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The clauses of Definition 13.1 at one parameter pass to limits of inputs, trace fields and resolvents.
-/
lemma initialClauses_of_tendsto {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ ℓin : ℝ}
    {Λobs : Finset (Fin 3 → ℤ)} {z : ℂ} {Hk : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {gk : ℕ → Λ → ℂ} {g : Λ → ℂ} (hH : Tendsto Hk atTop (𝓝 H))
    (hg : Tendsto gk atTop (𝓝 g))
    (hG : Tendsto (fun k => shiftedResolvent (Hk k) S (M8.startTime ℓin) z (gk k)) atTop
      (𝓝 (shiftedResolvent H S (M8.startTime ℓin) z g)))
    (h : ∀ k, M8.InitialClauses S 𝒬 Cpr qin μ₀ ℓin Λobs z (Hk k) (gk k)) :
    M8.InitialClauses S 𝒬 Cpr qin μ₀ ℓin Λobs z H g := by
  set s₀ := M8.startTime ℓin with hs₀
  set G := shiftedResolvent H S s₀ z g with hGdef
  set Gk := fun k => shiftedResolvent (Hk k) S s₀ z (gk k) with hGk
  have hblock : ∀ x y : Λ, Tendsto (fun k => block (Gk k) x y) atTop (𝓝 (block G x y)) := fun x y =>
    ((continuous_block x y).tendsto G).comp hG
  have him : ∀ x : Λ, Tendsto (fun k => matImPart (block (Gk k) x x)) atTop (𝓝 (matImPart (block G x x))) :=
    fun x => ((continuous_matImPart_block x).tendsto G).comp hG
  have hX : Tendsto (fun k => twoRes (Gk k) (Gk k)ᴴ) atTop (𝓝 (twoRes G Gᴴ)) :=
    (continuous_twoRes_adj.tendsto G).comp hG
  have hXX : Tendsto (fun k => twoRes (Gk k) (Gk k)) atTop (𝓝 (twoRes G G)) := (continuous_twoRes.tendsto G).comp hG
  have hcl : ∀ k, _ := fun k => h k
  unfold M8.InitialClauses at hcl ⊢
  simp only [← hs₀] at hcl ⊢
  refine ⟨⟨?_, fun x => ⟨?_, ?_⟩, fun x y => ?_⟩, ?_, ?_, ?_, fun i => ?_⟩
  · exact le_of_tendsto' ((continuous_matOpNorm.tendsto H).comp hH) fun k => (hcl k).1.1
  · exact isClosed_posSemidef.mem_of_tendsto ((him x).sub_const _)
      (Eventually.of_forall fun k => ((hcl k).1.2.1 x).1)
  · exact isClosed_posSemidef.mem_of_tendsto (tendsto_const_nhds.sub (him x))
      (Eventually.of_forall fun k => ((hcl k).1.2.1 x).2)
  · exact le_of_tendsto' ((continuous_matOpNorm.tendsto _).comp (hblock x y)) fun k => (hcl k).1.2.2 x y
  · have hv : Tendsto (fun k => traceGap (gk k) (fun x => conj (gk k x))) atTop
        (𝓝 (traceGap g (fun x => conj (g x)))) := by
      have : Continuous fun f : Λ → ℂ => traceGap f (fun x => conj (f x)) := by
        unfold traceGap
        fun_prop
      exact (this.tendsto g).comp hg
    have hd := fun h => (hcl h).2.1
    unfold distFromWalk distOpp at hd ⊢
    have hT : Tendsto (fun k => transformT 𝒬 (1 - s₀) (specGap z (conj z))
        (vStarPair (scStieltjes z) (scStieltjes (conj z))) (traceGap (gk k) (fun x => conj (gk k x)))) atTop
        (𝓝 (transformT 𝒬 (1 - s₀) (specGap z (conj z)) (vStarPair (scStieltjes z) (scStieltjes (conj z)))
          (traceGap g (fun x => conj (g x))))) := by
      have : Continuous fun w : Λ → ℂ => transformT 𝒬 (1 - s₀) (specGap z (conj z))
          (vStarPair (scStieltjes z) (scStieltjes (conj z))) w := by
        unfold transformT
        refine continuous_const.add ((continuous_const_smul _).comp (Continuous.matrix_mul ?_ continuous_const))
        exact (continuous_id.sub continuous_const).matrix_diagonal
      exact (this.tendsto _).comp hv
    have hY := (tendsto_centredC S (tendsto_const_nhds (x := 1 - s₀)) hX hT).sub_const
      (centredC S (1 - s₀) (walkKernel S s₀ (scStieltjes z) (scStieltjes (conj z)))
        (transformT 𝒬 (1 - s₀) (specGap z (conj z)) (vStarPair (scStieltjes z) (scStieltjes (conj z)))
          (fun _ => vStarPair (scStieltjes z) (scStieltjes (conj z)))))
    have hu : Tendsto (fun k => matOpNorm (Matrix.diagonal (fun x => traceGap (gk k) (fun x => conj (gk k x)) x -
        vStarPair (scStieltjes z) (scStieltjes (conj z))) * 𝒬)) atTop
        (𝓝 (matOpNorm (Matrix.diagonal (fun x => traceGap g (fun x => conj (g x)) x -
          vStarPair (scStieltjes z) (scStieltjes (conj z))) * 𝒬))) := by
      refine (continuous_matOpNorm.tendsto _).comp (Tendsto.mul_const _ ?_)
      exact (((continuous_id.sub continuous_const).matrix_diagonal.tendsto _).comp hv :)
    have hw := ((continuous_matOpNorm.tendsto _).comp (hX.sub_const
      (walkKernel S s₀ (scStieltjes z) (scStieltjes (conj z))))).const_mul (1 - s₀ + ‖specGap z (conj z)‖)
    exact le_of_tendsto_of_lsc lowerSemicontinuous_distSum
      (hu.prodMk_nhds (hw.prodMk_nhds ((tendsto_const_nhds (x := energyForm S (1 - s₀) ‖specGap z (conj z)‖)).prodMk_nhds
        hY))) (Eventually.of_forall hd)
  · refine le_of_tendsto' (x := atTop) (f := fun k => distSame (1 - s₀) z.im (twoRes (Gk k) (Gk k))
      (walkKernel S s₀ (scStieltjes z) (scStieltjes z))) ?_ fun k => (hcl k).2.2.1
    unfold distSame
    exact ((continuous_matOpNorm.tendsto _).comp (hXX.sub_const _)).const_mul _
  · have : Continuous fun f : Λ → ℂ => rmsDeviation Λobs f (scStieltjes z) := by
      unfold rmsDeviation boxMean
      fun_prop
    exact le_of_tendsto' ((this.tendsto g).comp hg) fun k => (hcl k).2.2.2.1
  · have : Continuous fun X : Matrix Λ Λ ℂ => displacementError (1 - s₀) z.im i X
        (walkKernel S s₀ (scStieltjes z) (scStieltjes (conj z))) := by
      unfold displacementError
      refine continuous_const.mul (continuous_matOpNorm.comp (continuous_matrix fun x y => ?_))
      exact continuous_const.mul ((continuous_id.matrix_elem x y).sub continuous_const)
    exact le_of_tendsto' ((this.tendsto _).comp hX) fun k => (hcl k).2.2.2.2 i

/-- The inputs with an upper solution satisfying the clauses of Definition 13.1 at one parameter form a Borel set.
-/
lemma measurableSet_exists_initialClauses (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (Cpr qin μ₀ ℓin : ℝ)
    (Λobs : Finset (Fin 3 → ℤ)) (z : ℂ) :
    MeasurableSet {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ | ∃ g : Λ → ℂ,
      IsUpperSolution H S (M8.startTime ℓin) z g ∧ M8.InitialClauses S 𝒬 Cpr qin μ₀ ℓin Λobs z H g} := by
  set s := M8.startTime ℓin with hs
  let A : Set ((Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ)) := {p | IsUpperSolution (Matrix.of p.1) S s z p.2 ∧
    M8.InitialClauses S 𝒬 Cpr qin μ₀ ℓin Λobs z (Matrix.of p.1) p.2}
  have c1 : Continuous fun p : (Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ) =>
      ((Matrix.of p.1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), p.2) := continuous_fst.prodMk continuous_snd
  have hV : IsOpen {p : (Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ) | BranchOpen (Matrix.of p.1) S s z p.2} :=
    (isOpen_branchOpen (M := M) S s z).preimage c1
  have hA : MeasurableSet (Prod.fst '' A) := by
    refine measurableSet_image_of_seqClosed hV (fun p hp => branchOpen_of_branch (Or.inl hp.1)) ?_ continuous_fst
    intro x p hx hxp hpV
    have h1 : Tendsto (fun k => Matrix.of (x k).1) atTop (𝓝 (Matrix.of p.1)) := (continuous_fst.tendsto p).comp hxp
    have h2 : Tendsto (fun k => (x k).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hxp
    have hb := branch_of_tendsto h1 h2 (fun k => Or.inl (hx k).1) hpV
    have hup : IsUpperSolution (Matrix.of p.1) S s z p.2 := by
      rcases hb with h | ⟨h0, -⟩
      · exact h
      · exact absurd h0 (hx 0).1.1.ne'
    have h3 := (continuousAt_shiftedResolvent (S := S) (z := z) (q := (Matrix.of p.1, s, p.2))
      hup.2.1.1).tendsto.comp (h1.prodMk_nhds (tendsto_const_nhds.prodMk_nhds h2))
    exact ⟨hup, initialClauses_of_tendsto h1 h2 h3 fun k => (hx k).2⟩
  have hφ : Measurable fun H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => (Matrix.of.symm H : Λ × Fin M → Λ × Fin M → ℂ) :=
    measurable_id
  refine (hφ hA).congr ?_
  ext H
  simp only [mem_preimage, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨p, hp, hpe⟩
    have e : Matrix.of p.1 = H := by rw [hpe]; rfl
    exact ⟨p.2, e ▸ hp⟩
  · rintro ⟨g, hg⟩
    exact ⟨(Matrix.of.symm H, g), hg, rfl⟩

/-- **The inputs satisfying the initial estimate Definition 13.1 form a Borel set.** -/
theorem measurableSet_initialEstimate (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (Cpr qin μ₀ E ℓ ℓin : ℝ)
    (Λobs : Finset (Fin 3 → ℤ)) :
    MeasurableSet {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ | M8.InitialEstimate S 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs H} := by
  unfold M8.InitialEstimate
  refine MeasurableSet.inter ?_ ?_
  · have : IsClosed {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ | matOpNorm H ≤ M8.radius ℓin} :=
      isClosed_le continuous_matOpNorm continuous_const
    have hφ : Measurable fun H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => (Matrix.of.symm H : Λ × Fin M → Λ × Fin M → ℂ) :=
      measurable_id
    have hc : Continuous fun f : Λ × Fin M → Λ × Fin M → ℂ => (Matrix.of f : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :=
      continuous_id
    exact hφ (this.preimage hc).measurableSet
  · change MeasurableSet {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ | ∀ j ≤ M8.jFin ℓ ℓin, ∃ g : Λ → ℂ,
      IsUpperSolution H S (M8.startTime ℓin) (M8.param E ℓ j) g ∧
        M8.InitialClauses S 𝒬 Cpr qin μ₀ ℓin Λobs (M8.param E ℓ j) H g}
    have e : {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ | ∀ j ≤ M8.jFin ℓ ℓin, ∃ g : Λ → ℂ,
        IsUpperSolution H S (M8.startTime ℓin) (M8.param E ℓ j) g ∧
          M8.InitialClauses S 𝒬 Cpr qin μ₀ ℓin Λobs (M8.param E ℓ j) H g} =
        ⋂ j ∈ Iic (M8.jFin ℓ ℓin), {H | ∃ g : Λ → ℂ, IsUpperSolution H S (M8.startTime ℓin) (M8.param E ℓ j) g ∧
          M8.InitialClauses S 𝒬 Cpr qin μ₀ ℓin Λobs (M8.param E ℓ j) H g} := by
      ext H
      simp
    rw [e]
    exact MeasurableSet.biInter (to_countable _) fun j _ =>
      measurableSet_exists_initialClauses S 𝒬 Cpr qin μ₀ ℓin Λobs _

end QD.Lib.InitialMeasurable
