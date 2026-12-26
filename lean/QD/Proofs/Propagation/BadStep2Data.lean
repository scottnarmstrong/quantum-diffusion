module

public import QD.Proofs.Propagation.BadStep2Moment
public import QD.Proofs.Propagation.BadFinLeft
public import QD.Proofs.Propagation.CommonStop
public import QD.Lib.Semicircle

/-!
# Proposition 11.1, Step 2: the data of Lemma 7.12 from the set of the stop

proof of Proposition 11.1 ("The stop gives the hypotheses of Lemma 7.12"). At a state of the set of the stop:
the branch and its Jacobian (`LiveAt`), `h ≤ n`, (7.46) at the threshold `ε₂` of the stop and `𝗆ᵢ ≤ 1`; the branch is
continuous on a window of the path inside the set; the regularized input continues from any time by the Brownian formula; the
values `m`, `m̄` of Lemma 7.12 are `mscOf z`, `mscLowOf z`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate NNReal

namespace QD.Propagation

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `m̄ = conj m`. -/
lemma mscLowOf_eq_conj (z : ℂ) : mscLowOf z = conj (mscOf z) := by
  unfold mscLowOf mscOf
  split_ifs
  · exact QD.Lib.Semicircle.scStieltjes_conj z
  · rfl

/-- The `m` of Lemma 7.12 at `E + iη` is `mscOf` of the parameter. -/
lemma mOf_eq {z : ℂ} {η : ℝ} (hz : z.im = η) : mOf z.re η = mscOf z := by
  rw [mscOf_eq hz]
  rfl

lemma mk_re_im_eq {z : ℂ} {η : ℝ} (hz : z.im = η) : (⟨z.re, η⟩ : ℂ) = z := Complex.ext rfl hz.symm

/-- The walk kernel of Lemma 7.12 is the one of `Tracked`. -/
lemma walkKernel_mOf (S : Matrix Λ Λ ℝ) (t : ℝ) {z : ℂ} {η : ℝ} (hz : z.im = η) :
    walkKernel S t (mOf z.re η) (starRingEnd ℂ (mOf z.re η)) = walkKernel S t (mscOf z) (mscLowOf z) := by
  rw [mOf_eq hz, mscLowOf_eq_conj]

variable {B : Base} {c : Cond} {n : ℕ} {J ν₀ η : ℝ} {U : List ℂ} {𝒢 : Finpartition Λ} {sJ sF : ℝ≥0}
  {R' ε₂ εd : ℝ} {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- **The data of the stop at one state** for one parameter: the branch and its Jacobian, `h ≤ n`, (7.46) at `ε₂`
and `𝗆ᵢ ≤ 1`. -/
theorem stop_live_data [Nonempty Λ] (hy : Hyps) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M)
    (hε : 0 ≤ ε₂) (hsmall : J ^ (-2 : ℝ) * (bulkC B)⁻¹ + ε₂ ≤ 1 / 2) {t : ℝ≥0} (hJt : sJ ≤ t) (htF : t ≤ sF)
    (hx : pathState sJ t H ∈ stopSet (M := M) c U η n J (J ^ ν₀) R' ε₂ εd sJ sF 𝒢) {z : ℂ} (hz : z ∈ U) :
    LiveAt (walkMatrix c Λ) (H t) t z ∧ heightLength (1 - t) η ≤ n ∧
      matOpNorm (twoRes (resOf (walkMatrix c Λ) (H t) t z) (resOf (walkMatrix c Λ) (H t) t z)ᴴ -
        walkKernel (walkMatrix c Λ) t (mscOf z) (mscLowOf z)) ≤ ε₂ * heightLength (1 - t) η ^ 2 ∧
      ∀ i, displacementError (1 - t) η i (twoRes (resOf (walkMatrix c Λ) (H t) t z) (resOf (walkMatrix c Λ) (H t) t z)ᴴ)
        (walkKernel (walkMatrix c Λ) t (mscOf z) (mscLowOf z)) ≤ 1 := by
  have hb := stop_branch_hyps hy hst hM hε hsmall hJt htF hx hz
  obtain ⟨-, hev⟩ := core_branchOf hy hst hM htF hx hz
  obtain ⟨_, _, g, g₀, hg, _, _, _, hQ⟩ := mem_stopSet_branchOf hy hst hM htF hx
  have hd := hQ.2.2.2.2.2.2.2.2.2.2 z hz
  rw [hg z hz] at hd
  refine ⟨⟨hb.1, hb.2.2⟩, hev.2.2.2.2.1, ?_, hd⟩
  rw [mscLowOf_eq_conj]
  exact hev.2.2.2.2.2

/-- **The branch is continuous on `[s_a, σ]`** along a path continuous there whose state is in the set of the stop on
`[s_J, σ]` (`hg` of `momentcons_live`; the companion of `continuousOn_resOf_stop`). -/
theorem continuousOn_branchOf_stop [Nonempty Λ] (hy : Hyps) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M)
    (hε : 0 ≤ ε₂) (hsmall : J ^ (-2 : ℝ) * (bulkC B)⁻¹ + ε₂ ≤ 1 / 2) {sa σ : ℝ≥0} (hJa : sJ ≤ sa) (hσF : σ ≤ sF)
    (hHc : ContinuousOn H (Set.Icc sa σ))
    (hF : ∀ u, sJ ≤ u → u ≤ σ → pathState sJ u H ∈ stopSet (M := M) c U η n J (J ^ ν₀) R' ε₂ εd sJ sF 𝒢)
    {z : ℂ} (hz : z ∈ U) :
    ContinuousOn (fun t => branchOf (walkMatrix c Λ) (H t) t z) (Set.Icc sa σ) := by
  set A : Set ℝ := Set.Icc (sa : ℝ) σ
  have hσ1 : (σ : ℝ) ≤ 1 := (NNReal.coe_le_coe.2 hσF).trans hst.sF_le_one
  have hA : A ⊆ Set.Icc 0 1 := fun r hr => ⟨sa.2.trans hr.1, hr.2.trans hσ1⟩
  have hmem : ∀ r ∈ A, sa ≤ r.toNNReal ∧ r.toNNReal ≤ σ := fun r hr => by
    have hr0 : 0 ≤ r := sa.2.trans hr.1
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr0]; exact hr.1
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr0]; exact hr.2
  have hH' : ContinuousOn (fun r : ℝ => H r.toNNReal) A :=
    hHc.comp continuous_real_toNNReal.continuousOn fun r hr => hmem r hr
  have hF' : ∀ r ∈ A, pathState sJ r.toNNReal H ∈ stopSet (M := M) c U η n J (J ^ ν₀) R' ε₂ εd sJ sF 𝒢 :=
    fun r hr => hF _ (hJa.trans (hmem r hr).1) (hmem r hr).2
  have hcont : ContinuousOn (fun r : ℝ => branchOf (walkMatrix c Λ) (H r.toNNReal) r z) A := by
    intro r hr
    have hr0 : 0 ≤ r := (hA hr).1
    have hk := stop_branch_hyps hy hst hM hε hsmall (hJa.trans (hmem r hr).1) ((hmem r hr).2.trans hσF) (hF' r hr) hz
    rw [Real.coe_toNNReal r hr0] at hk
    exact continuousWithinAt_branchOf_path (H := fun r : ℝ => H r.toNNReal) hy.stability B.hc0 B.hc1 hst.isBox
      hst.hc hst.hdeg hM hA (hH' r hr)
      (fun u hu => (mem_stopSet_branchOf hy hst hM ((hmem u hu).2.trans hσF) (hF' u hu)).1) hk.1 (fun _ => hk.2.1) hk.2.2
  have e : (fun t : ℝ≥0 => branchOf (walkMatrix c Λ) (H t) t z) =
      (fun r : ℝ => branchOf (walkMatrix c Λ) (H r.toNNReal) r z) ∘ (fun t : ℝ≥0 => (t : ℝ)) := by
    funext t
    simp only [Function.comp_apply, Real.toNNReal_coe]
  rw [e]
  exact hcont.comp NNReal.continuous_coe.continuousOn fun t ht => ⟨NNReal.coe_le_coe.2 ht.1, NNReal.coe_le_coe.2 ht.2⟩

/-- The regularized input continues from any time `s` by the Brownian formula. -/
lemma regInput_eq_from {Ω : Type} (S : Matrix Λ Λ ℝ) (W' : LatticeDirection M → ℝ≥0 → Ω → ℝ)
    (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (sJ s t : ℝ≥0) (ω : Ω) :
    regInput S W' H' sJ t ω = regInput S W' H' sJ s ω +
      ∑ ι : CubeDirection Λ M, ((W' ι.toLattice t ω - W' ι.toLattice s ω : ℝ) : ℂ) • direction S ι := by
  simp only [regInput, add_assoc, ← Finset.sum_add_distrib, ← add_smul, Complex.ofReal_sub]
  congr 1
  refine Finset.sum_congr rfl fun ι _ => ?_
  congr 1
  ring

end QD.Propagation
