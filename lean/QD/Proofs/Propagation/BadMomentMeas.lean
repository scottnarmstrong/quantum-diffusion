module

public import QD.Proofs.Propagation.BadMomentM2
public import QD.Proofs.Propagation.BadMomentNoise
public import QD.Lib.CoeffContinuity
public import QD.Lib.DriftMeas

/-!
# Proposition 11.1, Step 2: measurability and continuity of the pair drift

Source: ("The stop gives the hypotheses of Lemma 7.12"). The hypotheses (7.20) of
Lemma 7.12 and `M3MomentconsClaim` read the drift `QD.M3.pairDriftOn` of `X = 𝒳(G, G^*)`: its time integral must be integrable
for every path (it is continuous along a continuous resolvent with invertible Jacobians, `continuousOn_pairDriftOn`), and
`QD.Propagation.isPairIncrement_of_ae` asks the measurability of the stopped pair process minus its drift integral. The drift is
an entrywise measurable function of the time and of the resolvents (`measM_pairDriftOn`), and the time integral of a process
measurable on `[0, t] × Ω` is measurable (`measurable_timeIntegral_of`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal

namespace QD.Propagation

open QD.Lib.PairIncrement

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

section Dual

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- A linear functional of an entrywise measurable matrix is measurable. -/
lemma measurable_dual_of_measM {α : Type*} [MeasurableSpace α] {F : α → Matrix Λ Λ ℂ} (hF : MeasM F)
    (ℓ : Module.Dual ℝ (Matrix Λ Λ ℂ)) : Measurable fun a => ℓ (F a) := by
  have hm : Measurable fun a => Matrix.of.symm (F a) :=
    measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y => hF x y
  have hc : Continuous fun A : Λ → Λ → ℂ => ℓ (Matrix.of A) :=
    (LinearMap.continuous_of_finiteDimensional ℓ).comp continuous_id
  exact (hc.comp_stronglyMeasurable hm.stronglyMeasurable).measurable

end Dual

/-! ### The time integral of a process measurable on `[0, t] × Ω` -/

/-- The time integral from `a` to `t ≥ a` of a process measurable on `[0, t] × Ω` is measurable. -/
lemma measurable_timeIntegral_of {Ω : Type*} [MeasurableSpace Ω] {f : ℝ≥0 → Ω → ℂ} {a t : ℝ≥0} (hat : a ≤ t)
    (hf : Measurable fun p : Set.Iic t × Ω => f p.1 p.2) : Measurable fun ω => timeIntegral (fun s => f s ω) a t := by
  have hF : StronglyMeasurable fun p : ℝ × Ω => f (min p.1.toNNReal t) p.2 :=
    hf.stronglyMeasurable.comp_measurable ((((measurable_real_toNNReal.comp measurable_fst).min
      measurable_const).subtype_mk.prodMk measurable_snd) : Measurable fun p : ℝ × Ω =>
        ((⟨min p.1.toNNReal t, min_le_right _ _⟩ : Set.Iic t), p.2))
  have h := hF.integral_prod_left' (μ := volume.restrict (Set.Ioc (a : ℝ) t))
  have e : (fun ω => timeIntegral (fun s => f s ω) a t) =
      fun ω => ∫ s in Set.Ioc (a : ℝ) t, f (min s.toNNReal t) ω := by
    funext ω
    rw [timeIntegral, intervalIntegral.integral_of_le (NNReal.coe_le_coe.2 hat)]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs.2)]
  rw [e]
  exact h.measurable

/-- The entrywise time integral of an entrywise measurable process on `[0, t] × Ω` is entrywise measurable. -/
lemma measM_matTimeIntegral {Ω : Type*} [MeasurableSpace Ω] {D : ℝ≥0 → Ω → Matrix Λ Λ ℂ} {a t : ℝ≥0} (hat : a ≤ t)
    (hD : MeasM fun p : Set.Iic t × Ω => D p.1 p.2) : MeasM fun ω => M3.matTimeIntegral (fun u => D u ω) a t :=
  fun x y => measurable_timeIntegral_of (f := fun u ω => D u ω x y) hat (hD x y)

/-! ### Continuity of the drift along a path -/

/-- **The pair drift of `X = 𝒳(G₁, G₂)` is continuous** along continuous resolvents with invertible Jacobians. -/
lemma continuousOn_pairDriftOn {X : Type*} [TopologicalSpace X] {u : Set X} {S : Matrix Λ Λ ℝ} (hS : ∀ x y, 0 ≤ S x y)
    (hsymm : ∀ x y, S x y = S y x) {s : X → ℝ} {G₁ G₂ : X → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hs : ContinuousOn s u)
    (hG₁ : ContinuousOn G₁ u) (hG₂ : ContinuousOn G₂ u)
    (h₁ : ∀ x ∈ u, IsUnit (1 - ((1 - s x : ℝ) : ℂ) • (twoRes (G₁ x) (G₁ x) * cplx S)))
    (h₂ : ∀ x ∈ u, IsUnit (1 - ((1 - s x : ℝ) : ℂ) • (twoRes (G₂ x) (G₂ x) * cplx S))) :
    ContinuousOn (fun x => M3.pairDriftOn S (s x) (G₁ x) (G₂ x) Finset.univ) u := by
  have e : (fun x => M3.pairDriftOn S (s x) (G₁ x) (G₂ x) Finset.univ) = fun x =>
      ∑ r : Root Λ, (twoRes (G₁ x) (G₂ x) * cplx (rootMatrix S r) * twoRes (G₁ x) (G₂ x) +
        pairRootDrift S (s x) (G₁ x) (G₂ x) r) +
      (twoRes (inputDrift S (s x) (G₁ x) 0) (G₂ x) + twoRes (G₁ x) (inputDrift S (s x) (G₂ x) 0)) :=
    funext fun x => (pairDrift_zero_input S hS hsymm (s x) (G₁ x) (G₂ x)).symm
  rw [e]
  simp only [QD.Lib.PersistShared.inputDrift_zero, twoRes_zero_left, twoRes_zero_right, add_zero]
  have hX := QD.Lib.CoeffContinuity.continuousOn_twoRes hG₁ hG₂
  exact continuousOn_finsetSum _ fun r _ => ((hX.mul continuousOn_const).mul hX).add
    (QD.Lib.CoeffContinuity.continuousOn_pairRootDrift hs hG₁ hG₂ h₁ h₂ r)

end QD.Propagation
