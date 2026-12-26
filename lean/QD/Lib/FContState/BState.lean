module

public import QD.Lib.FContState.BItoJoint
public import QD.Lib.FContState.BStateV
public import QD.Lib.FContState.BStateY

/-!
# `QD.Lib.FContState` (from Proposition 11.5), Step 1: the state `(v, 𝒴)` is an Itô process up to the stop

§11.2 ("form `C°_{τ'}` and, at a real parameter, `𝒞_{τ'}` from `v_s, 𝒴`"). Under `StateHyp` the state
`p_t = QD.M7.contPoint S t s' G₁ G₂` satisfies, up to `σ`, `p_t = p_{s_in} + N_t - N_{s_in} + ∫_{s_in}^t ∑_b d_b`, with `N` the
Itô integral of the noise `QD.M7.contPointNoise` cut to `(s_in, σ]` and `d_b = QD.M7.contPointRootDrift` (`exists_state`): `v`
from `StateHyp.exists_v`, `𝒴` from `StateHyp.exists_Y`, joined by `exists_joint`. These are the hypotheses `hN`, `hdec` of
`exists_groupIncrement_univ`.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal Matrix ComplexConjugate

namespace QD.Lib.FContState

open QD.Lib.PairIncrement

variable {Ω : Type} {mΩ : MeasurableSpace Ω}

section Generic

variable {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]

lemma timeIntegral_fst {F : ℝ≥0 → E₁ × E₂} {a b : ℝ≥0}
    (hF : IntervalIntegrable (fun r : ℝ => F r.toNNReal) volume a b) :
    (timeIntegral F a b).1 = timeIntegral (fun s => (F s).1) a b :=
  ((ContinuousLinearMap.fst ℝ E₁ E₂).intervalIntegral_comp_comm hF).symm

lemma timeIntegral_snd {F : ℝ≥0 → E₁ × E₂} {a b : ℝ≥0}
    (hF : IntervalIntegrable (fun r : ℝ => F r.toNNReal) volume a b) :
    (timeIntegral F a b).2 = timeIntegral (fun s => (F s).2) a b :=
  ((ContinuousLinearMap.snd ℝ E₁ E₂).intervalIntegral_comp_comm hF).symm

omit [NormedSpace ℝ E₁] [NormedSpace ℝ E₂] [CompleteSpace E₁] [CompleteSpace E₂] in
lemma progressive_ite_fst {ℱ : Filtration ℝ≥0 mΩ} {A : ℝ≥0 → Ω → Prop} [∀ s ω, Decidable (A s ω)]
    {q : ℝ≥0 → Ω → E₁ × E₂} (hq : IsStronglyProgressive ℱ (fun s ω => if A s ω then q s ω else 0)) :
    IsStronglyProgressive ℱ (fun s ω => if A s ω then (q s ω).1 else 0) := by
  intro t
  have e : (fun p : Set.Iic t × Ω => if A p.1 p.2 then (q p.1 p.2).1 else 0) =
      Prod.fst ∘ (fun p : Set.Iic t × Ω => if A p.1 p.2 then q p.1 p.2 else 0) := by
    funext p
    simp only [Function.comp_apply]
    split_ifs
    · rfl
    · rfl
  rw [e]
  exact continuous_fst.comp_stronglyMeasurable (hq t)

omit [NormedSpace ℝ E₁] [NormedSpace ℝ E₂] [CompleteSpace E₁] [CompleteSpace E₂] in
lemma progressive_ite_snd {ℱ : Filtration ℝ≥0 mΩ} {A : ℝ≥0 → Ω → Prop} [∀ s ω, Decidable (A s ω)]
    {q : ℝ≥0 → Ω → E₁ × E₂} (hq : IsStronglyProgressive ℱ (fun s ω => if A s ω then q s ω else 0)) :
    IsStronglyProgressive ℱ (fun s ω => if A s ω then (q s ω).2 else 0) := by
  intro t
  have e : (fun p : Set.Iic t × Ω => if A p.1 p.2 then (q p.1 p.2).2 else 0) =
      Prod.snd ∘ (fun p : Set.Iic t × Ω => if A p.1 p.2 then q p.1 p.2 else 0) := by
    funext p
    simp only [Function.comp_apply]
    split_ifs
    · rfl
    · rfl
  rw [e]
  exact continuous_snd.comp_stronglyMeasurable (hq t)

omit [NormedSpace ℝ E₁] [NormedSpace ℝ E₂] [CompleteSpace E₁] [CompleteSpace E₂] in
lemma ite_pair {κ : Type} {A : ℝ≥0 → Ω → Prop} [∀ s ω, Decidable (A s ω)] (q : κ → ℝ≥0 → Ω → E₁ × E₂) :
    (fun i s ω => ((if A s ω then (q i s ω).1 else 0), (if A s ω then (q i s ω).2 else 0))) =
      fun i s ω => if A s ω then q i s ω else 0 := by
  funext i s ω
  split_ifs
  · rfl
  · rfl

end Generic

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {c : Cond} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {z₁ z₂ : ℂ} {l : Bool}
  {sIn s' : ℝ≥0} {σ : Ω → ℝ≥0} {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₁ g₂ : ℝ≥0 → Ω → Λ → ℂ}

/-- **The state `(v, 𝒴)` along the path** (Lemma 6.1 at `z₁`, `z₂`, and Lemma 6.2). -/
theorem StateHyp.exists_state (hito : QD.M2Ito.Stmt) (hcont : QD.M2Continuation.Stmt) (hIE : QD.ItoIntegralExists.Stmt)
    {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) {n : ℕ}
    (hΛ : IsCubeOfSide Λ n) (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 1 ≤ M)
    (hz₁ : z₁.re ∈ Icc a b) (hz₂ : z₂.re ∈ Icc a b) (h0 : 0 ≤ z₁.im) (h1 : z₁.im ≤ 1) (him : z₂.im = z₁.im)
    {P : Measure Ω} (hW : IsBrownianFamily P ℱ W) (h : StateHyp ℱ c W z₁ z₂ l sIn s' σ H g₁ g₂) :
    let S := walkMatrix c Λ
    ∃ N : ℝ≥0 → Ω → (Λ → ℂ) × (Λ → Λ → ℂ),
      IsItoIntegral P ℱ (fun ι => W ι.toLattice) (fun ι s ω => if sIn < s ∧ s ≤ σ ω then
        M7.contPointNoise S s s' (shiftedResolvent (H s ω) S s z₁ (g₁ s ω)) (sideRes (H s ω) S s l z₂ (g₂ s ω)) ι
          else 0) N ∧
      ∀ᵐ ω ∂P, ∀ t, sIn ≤ t → t ≤ σ ω →
        IntervalIntegrable (fun r : ℝ => ∑ q : Root Λ, M7.contPointRootDrift S r.toNNReal s'
          (shiftedResolvent (H r.toNNReal ω) S r.toNNReal z₁ (g₁ r.toNNReal ω))
          (sideRes (H r.toNNReal ω) S r.toNNReal l z₂ (g₂ r.toNNReal ω)) q) volume sIn t ∧
        M7.contPoint S t s' (shiftedResolvent (H t ω) S t z₁ (g₁ t ω)) (sideRes (H t ω) S t l z₂ (g₂ t ω)) =
          M7.contPoint S sIn s' (shiftedResolvent (H sIn ω) S sIn z₁ (g₁ sIn ω))
            (sideRes (H sIn ω) S sIn l z₂ (g₂ sIn ω)) + (N t ω - N sIn ω) +
          timeIntegral (fun s => ∑ q : Root Λ, M7.contPointRootDrift S s s' (shiftedResolvent (H s ω) S s z₁ (g₁ s ω))
            (sideRes (H s ω) S s l z₂ (g₂ s ω)) q) sIn t := by
  intro S
  have hz2 : 0 ≤ z₂.im := him ▸ h0
  have hWc : IsBrownianFamily P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice) :=
    QD.Lib.ItoTools.brownian_subfamily hW QD.Lib.toLattice_injective
  obtain ⟨Nv, hNv, hdv⟩ := h.exists_v hito hIE hc0 hc1 ha hab hb hΛ hc hdeg hM hz₁ hz₂ h0 h1 him hW
  obtain ⟨NY, hNY, hdY⟩ := h.exists_Y hcont hIE hc0 hc1 ha hab hb hΛ hc hdeg hM hz₁ hz₂ h0 h1 him hW
  obtain ⟨J, hJ, hJeq⟩ := exists_joint hIE hWc (fun ι => progressive_ite_fst (h.progressive_noise ι))
    (fun ι => progressive_ite_snd (h.progressive_noise ι))
    (ae_of_all _ fun ω ι t => intervalIntegrable_cut_sq ((h.continuousOn_coeffs h0 hz2 ω).2.1 ι).fst 0 t)
    (ae_of_all _ fun ω ι t => intervalIntegrable_cut_sq ((h.continuousOn_coeffs h0 hz2 ω).2.1 ι).snd 0 t) hNv hNY
  rw [ite_pair] at hJ
  refine ⟨J, hJ, ?_⟩
  filter_upwards [hdv, hdY, hJeq] with ω ev eY eJ t ht1 ht2
  have hi : IntervalIntegrable (fun r : ℝ => ∑ q : Root Λ, M7.contPointRootDrift S r.toNNReal s'
      (shiftedResolvent (H r.toNNReal ω) S r.toNNReal z₁ (g₁ r.toNNReal ω))
      (sideRes (H r.toNNReal ω) S r.toNNReal l z₂ (g₂ r.toNNReal ω)) q) volume sIn t :=
    intervalIntegrable_of_continuousOn (continuousOn_finsetSum _ fun q _ => (h.continuousOn_coeffs h0 hz2 ω).2.2 q)
      ht1 ht2
  refine ⟨hi, Prod.ext ?_ ?_⟩
  · rw [Prod.fst_add, Prod.fst_add, Prod.fst_sub, eJ t, eJ sIn, timeIntegral_fst hi]
    simp only [Prod.fst_sum]
    exact ev t ht1 ht2
  · rw [Prod.snd_add, Prod.snd_add, Prod.snd_sub, eJ t, eJ sIn, timeIntegral_snd hi]
    simp only [Prod.snd_sum]
    exact eY t ht1 ht2

end QD.Lib.FContState
