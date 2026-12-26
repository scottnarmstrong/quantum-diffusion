module

public import QD.Proofs.Propagation.Bridge
public import QD.Lib.BranchMeasurable
public import QD.Lib.BranchRegularity.ClosedTests

/-!
# Proposition 11.1, Step 3: the good starts of Proposition 8.11 are known at `s_J`

proof of Proposition 11.1 ("Apply Proposition 8.11 to each upper parameter ... The initial ratios are below
`1/8` by Lemma 11.2") with (Proposition 8.11 asks (P1) and the tests with `1/8` at `s_in`
for every path). A start `H` is good at the parameter `z` (`StartGood`) if it is Hermitian and has a branch `g` of
Proposition 5.1 at `s_J` with the tests with `1/8` and (P1). The pairs `(H, g)` with these properties are closed inside the
open
set of the branch (`QD.Lib.BranchMeasurable.BranchOpen`): the tests are closed (`continuationTests_of_tendsto`), and so is
(P1) (`persistP1_of_tendsto`: the first empirical bound is lower semicontinuous in the weights, `w ↦ w⁻¹^{1000}` being `0`
at `0`, the second is continuous, and `c_w` can be taken `min(C_d^{-4}, 1)`). Hence the good starts of a measurable input form
a measurable set (`measurableSet_startGood`, `QD.Lib.BranchMeasurable.measurableSet_image_of_seqClosed`).
-/

@[expose] public section

open Filter Topology
open scoped Matrix NNReal

namespace QD.Propagation

open QD.Lib.BranchMeasurable QD.Lib.BranchRegularity

variable {M : ℕ} {Λ : Finset (Fin 3 → ℤ)}

/-- **A good start of Proposition 8.11** at the parameter `z`: the branch at `s_J` with the tests with `1/8` and
(P1). -/
def StartGood (S : Matrix Λ Λ ℝ) (n : ℕ) (J η : ℝ) (sJ sF : ℝ≥0) (qStar : ℕ) (Cd Cw : ℝ) (further : List (ℕ × ℝ))
    (z : ℂ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  H.IsHermitian ∧ ∃ g : Λ → ℂ, M4.IsStabilityBranch H S sJ z g ∧
    M4.ContinuationTests (1 / 8) S g (shiftedResolvent H S sJ z g) (shiftedResolvent H S sJ z g) n J η sJ sJ sF qStar Cd
      further ∧
    M4.PersistP1 η J Cd Cw n S g

/-- The mean of `w⁻¹^{1000}` passes to limits from above (lower semicontinuity: the terms at `w = 0` vanish). -/
lemma inv_pow_mean_le_of_tendsto {ι : Type*} (s : Finset ι) {d C : ℝ} (hd : 0 ≤ d) {wk : ℕ → ι → ℝ} {w : ι → ℝ}
    (hw : ∀ x, Tendsto (fun k => wk k x) atTop (𝓝 (w x)))
    (h : ∀ k, (∑ x ∈ s, (wk k x)⁻¹ ^ 1000) / d ≤ C) : (∑ x ∈ s, (w x)⁻¹ ^ 1000) / d ≤ C := by
  classical
  have e : ∑ x ∈ s.filter (fun x => w x ≠ 0), (w x)⁻¹ ^ 1000 = ∑ x ∈ s, (w x)⁻¹ ^ 1000 :=
    Finset.sum_filter_of_ne fun x _ hf hw0 => hf (by rw [hw0]; norm_num)
  have ht : Tendsto (fun k => (∑ x ∈ s.filter (fun x => w x ≠ 0), (wk k x)⁻¹ ^ 1000) / d) atTop
      (𝓝 ((∑ x ∈ s.filter (fun x => w x ≠ 0), (w x)⁻¹ ^ 1000) / d)) :=
    (tendsto_finsetSum _ fun x hx => ((hw x).inv₀ (Finset.mem_filter.1 hx).2).pow 1000).div_const d
  rw [← e]
  refine le_of_tendsto' ht fun k => le_trans (div_le_div_of_nonneg_right ?_ hd) (h k)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => by positivity

/-- **(P1) passes to limits** of the trace field. -/
lemma persistP1_of_tendsto {S : Matrix Λ Λ ℝ} {η J Cd Cw : ℝ} {n : ℕ} {gk : ℕ → Λ → ℂ} {g : Λ → ℂ} (hCd : 0 < Cd)
    (hg : Tendsto gk atTop (𝓝 g)) (h : ∀ k, M4.PersistP1 η J Cd Cw n S (gk k)) : M4.PersistP1 η J Cd Cw n S g := by
  have hw : ∀ x, Tendsto (fun k => M4.weightField S (gk k) x) atTop (𝓝 (M4.weightField S g x)) :=
    fun x => ((continuous_weightField S x).tendsto g).comp hg
  unfold M4.PersistP1 M4.EmpiricalBounds at h ⊢
  obtain ⟨hη, cw₀, -, hCw, -, -, -⟩ := h 0
  have hpos : 0 < min (Cd ^ (-4 : ℝ)) 1 := lt_min (Real.rpow_pos_of_pos hCd _) one_pos
  refine ⟨hη, min (Cd ^ (-4 : ℝ)) 1, min_le_left _ _, hCw, hpos, min_le_right _ _, fun Q hQ hbox => ⟨?_, ?_⟩⟩
  · unfold boxMean
    refine inv_pow_mean_le_of_tendsto _ (Nat.cast_nonneg _) hw fun k => ?_
    obtain ⟨-, cw, -, -, -, -, hE⟩ := h k
    have := (hE Q hQ hbox).1
    unfold boxMean at this
    exact this
  · have ht : Tendsto (fun k => √(boxMean Q fun x => max (M4.weightField S (gk k) x - Cw) 0 ^ 2)) atTop
        (𝓝 (√(boxMean Q fun x => max (M4.weightField S g x - Cw) 0 ^ 2))) := by
      unfold boxMean
      exact ((tendsto_finsetSum _ fun x _ => (((hw x).sub_const Cw).max tendsto_const_nhds).pow 2).div_const _).sqrt
    refine le_of_tendsto' ht fun k => ?_
    obtain ⟨-, cw, hcw, -, -, hcw1, hE⟩ := h k
    exact (hE Q hQ hbox).2.trans (le_min hcw hcw1)

/-- **The good starts of a measurable input form a measurable set.** -/
theorem measurableSet_startGood {S : Matrix Λ Λ ℝ} {n : ℕ} {J η : ℝ} {sJ sF : ℝ≥0} {qStar : ℕ} {Cd Cw : ℝ}
    {further : List (ℕ × ℝ)} {z : ℂ} (hCd : 0 < Cd) (hfur : ∀ F ∈ further, 0 < F.2) (hpos : 0 < 1 - (sJ : ℝ) + η)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {H₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH₀ : Measurable H₀) :
    MeasurableSet {ω | StartGood S n J η sJ sF qStar Cd Cw further z (H₀ ω)} := by
  let A : Set ((Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ)) :=
    {p | (Matrix.of p.1).IsHermitian ∧ M4.IsStabilityBranch (Matrix.of p.1) S sJ z p.2 ∧
      M4.ContinuationTests (1 / 8) S p.2 (shiftedResolvent (Matrix.of p.1) S sJ z p.2)
        (shiftedResolvent (Matrix.of p.1) S sJ z p.2) n J η sJ sJ sF qStar Cd further ∧ M4.PersistP1 η J Cd Cw n S p.2}
  have c1 : Continuous fun p : (Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ) =>
      ((Matrix.of p.1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), p.2) := continuous_fst.prodMk continuous_snd
  have hV : IsOpen {p : (Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ) | BranchOpen (Matrix.of p.1) S sJ z p.2} :=
    (isOpen_branchOpen (M := M) S sJ z).preimage c1
  have hA : MeasurableSet (Prod.fst '' A) := by
    refine measurableSet_image_of_seqClosed hV (fun p hp => branchOpen_of_branch hp.2.1) ?_ continuous_fst
    intro x p hx hxp hpV
    have h1 : Tendsto (fun k => Matrix.of (x k).1) atTop (𝓝 (Matrix.of p.1)) := (continuous_fst.tendsto p).comp hxp
    have h2 : Tendsto (fun k => (x k).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hxp
    have h5 : Tendsto (fun k => (Matrix.of (x k).1, (sJ : ℝ), (x k).2)) atTop (𝓝 (Matrix.of p.1, (sJ : ℝ), p.2)) :=
      h1.prodMk_nhds (tendsto_const_nhds.prodMk_nhds h2)
    have h6 := (continuousAt_shiftedResolvent (S := S) (z := z) (q := (Matrix.of p.1, (sJ : ℝ), p.2))
      hpV.1).tendsto.comp h5
    have hG : Tendsto (fun k => shiftedResolvent (Matrix.of (x k).1) S sJ z (x k).2) atTop
        (𝓝 (shiftedResolvent (Matrix.of p.1) S sJ z p.2)) := h6
    refine ⟨isHermitian_of_tendsto h1 fun k => (hx k).1, branch_of_tendsto h1 h2 (fun k => (hx k).2.1) hpV, ?_,
      persistP1_of_tendsto hCd h2 fun k => (hx k).2.2.2⟩
    exact continuationTests_of_tendsto (sk := fun _ => (sJ : ℝ)) hCd hfur hpos tendsto_const_nhds
      (Eventually.of_forall fun _ => rfl) h2 hG hG fun k => (hx k).2.2.1
  have hφ : Measurable fun ω => (Matrix.of.symm (H₀ ω) : Λ × Fin M → Λ × Fin M → ℂ) := hH₀
  refine (hφ hA).congr ?_
  ext ω
  simp only [Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, ⟨hp1, hp2, hp3, hp4⟩, hpe⟩
    have e : Matrix.of p.1 = H₀ ω := by rw [hpe]; rfl
    rw [e] at hp1 hp2 hp3
    exact ⟨hp1, p.2, hp2, hp3, hp4⟩
  · rintro ⟨hh, g, hb, ht, hp⟩
    exact ⟨(Matrix.of.symm (H₀ ω), g), ⟨hh, hb, ht, hp⟩, rfl⟩

end QD.Propagation
