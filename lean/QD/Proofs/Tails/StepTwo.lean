module

public import QD.Proofs.Tails.Prob
public import QD.Defs.Model.Semicircle
public import QD.Defs.Setting.Boundary
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Proposition 20.1, Step 2: the event on which the filtered inputs have small mass

proof of Proposition 20.1: let `Ω` be the event that `sup_{λ ∈ I} ‖G_{x₀x₀}(λ + iη)‖ ≤ K` at the sites `|x₀| ≤ C₀ r`
(here for `0 < η ≤ h`, with `h` the height of the first bound of (1.8)); the moment bound of order `m` of Proposition 1.1 and
Markov's inequality give `P(Ωᶜ) ≤ #sites · C K^{-m}`. The event is chosen measurable, since Lemma 20.5 asks for a
measurable event: the suprema are replaced by measurable modifications and a measurable null set is removed.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace QD.Tails

variable {M : ℕ}

/-- An entry of a square matrix is bounded by its operator norm. -/
lemma norm_entry_le_matOpNorm (B : Matrix (Fin M) (Fin M) ℂ) (o o' : Fin M) : ‖B o o'‖ ≤ matOpNorm B := by
  set v : EuclideanSpace ℂ (Fin M) := EuclideanSpace.single o' (1 : ℂ) with hv
  have h1 : (Matrix.toEuclideanCLM (𝕜 := ℂ) B v).ofLp o = B o o' := by
    rw [Matrix.ofLp_toEuclideanCLM, hv]
    simp [Matrix.mulVec, dotProduct]
  have h2 : ‖v‖ = 1 := by rw [hv, EuclideanSpace.single, PiLp.norm_single, norm_one]
  rw [matOpNorm, ← h1]
  calc ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) B v).ofLp o‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B v‖ := PiLp.norm_apply_le _ o
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ := by rw [h2, mul_one]

/-- The diagonal matrix element of the resolvent at an orbital is bounded by the norm of the diagonal block. -/
lemma im_inner_res_le (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (z : ℂ) (x : Site) (o : Fin M) :
    (⟪basisVec x o, Φ (fun s => ((s : ℂ) - z)⁻¹) (basisVec x o)⟫_ℂ).im ≤ matOpNorm (latticeResolventBlock Φ z x x) := by
  have e : ⟪basisVec x o, Φ (fun s => ((s : ℂ) - z)⁻¹) (basisVec x o)⟫_ℂ = latticeResolventBlock Φ z x x o o := rfl
  rw [e]
  exact (Complex.im_le_norm _).trans (norm_entry_le_matOpNorm _ o o)

/-- The `ℝ≥0∞`-valued supremum in the first bound of (1.8), for a family of boundary values `G0`. -/
noncomputable def momSup {Ω : Type*} (Φf : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M)
    (G0 : Ω → Site → ℝ → Matrix (Fin M) (Fin M) ℂ) (a b h m : ℝ) (x : Site) (w : Ω) : ℝ≥0∞ :=
  ⨆ E ∈ Set.Icc a b, ⨆ η ∈ Set.Icc 0 h,
    ENNReal.ofReal ((matOpNorm (if η = 0 then G0 w x E else
      latticeResolventBlock (Φf w) ((E : ℂ) + (η : ℂ) * Complex.I) x x) +
      matOpNorm (matImPart (if η = 0 then G0 w x E else
        latticeResolventBlock (Φf w) ((E : ℂ) + (η : ℂ) * Complex.I) x x))⁻¹) ^ m)

/-- **Step 2**: a measurable event of probability at least `1 - #S · C K^{-m}` on which the calculus exists and the diagonal
blocks of the resolvent at the sites of `S` are bounded by `K` on `[a, b] × (0, h]`. -/
lemma step_two {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Φf : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (good : Ω → Prop) (hgood : ∀ᵐ w ∂P, good w)
    (G0 : Ω → Site → ℝ → Matrix (Fin M) (Fin M) ℂ) {a b h m C : ℝ} (hm : 0 < m) (S : Finset Site)
    (hmom : ∀ x ∈ S, AEMeasurable (momSup Φf G0 a b h m x) P ∧ ∫⁻ w, momSup Φf G0 a b h m x w ∂P ≤ ENNReal.ofReal C)
    {K : ℝ} (hK : 0 < K) :
    ∃ Ωe : Set Ω, MeasurableSet Ωe ∧ P Ωeᶜ ≤ ENNReal.ofReal (S.card * (C / K ^ m)) ∧
      ∀ w ∈ Ωe, good w ∧ ∀ x ∈ S, ∀ E ∈ Set.Icc a b, ∀ η, 0 < η → η ≤ h →
        matOpNorm (latticeResolventBlock (Φf w) ((E : ℂ) + (η : ℂ) * Complex.I) x x) ≤ K := by
  classical
  -- measurable modifications
  set g' : Site → Ω → ℝ≥0∞ := fun x => if hx : x ∈ S then (hmom x hx).1.mk else momSup Φf G0 a b h m x with hg'
  have hg'm : ∀ x ∈ S, Measurable (g' x) := fun x hx => by
    rw [hg']
    dsimp only
    rw [dite_eq_left hx]
    exact (hmom x hx).1.measurable_mk
  have hg'ae : ∀ x ∈ S, momSup Φf G0 a b h m x =ᵐ[P] g' x := fun x hx => by
    rw [hg']
    dsimp only
    rw [dite_eq_left hx]
    exact (hmom x hx).1.ae_eq_mk
  set N₀ : Set Ω := {w | ¬ good w} ∪ ⋃ x ∈ S, {w | momSup Φf G0 a b h m x w ≠ g' x w} with hN₀
  have hN₀0 : P N₀ = 0 := by
    refine measure_union_null (by rwa [ae_iff] at hgood) ?_
    refine (measure_biUnion_null_iff S.countable_toSet).2 fun x hx => ?_
    exact ae_iff.1 (hg'ae x hx)
  set N := toMeasurable P N₀ with hN
  set c : ℝ≥0∞ := ENNReal.ofReal (K ^ m) with hc
  refine ⟨(⋂ x ∈ S, {w | g' x w ≤ c}) \ N, ?_, ?_, ?_⟩
  · exact (Finset.measurableSet_biInter S fun x hx => measurableSet_le (hg'm x hx) measurable_const).diff
      (measurableSet_toMeasurable P N₀)
  · have hsub : ((⋂ x ∈ S, {w | g' x w ≤ c}) \ N)ᶜ ⊆ N ∪ ⋃ x ∈ S, {w | c ≤ g' x w} := by
      intro w hw
      by_cases hwN : w ∈ N
      · exact Or.inl hwN
      · right
        have : w ∉ ⋂ x ∈ S, {w | g' x w ≤ c} := fun h => hw ⟨h, hwN⟩
        simp only [Set.mem_iInter, Set.mem_ofPred_eq, not_forall, not_le] at this
        obtain ⟨x, hx, hlt⟩ := this
        exact Set.mem_biUnion hx hlt.le
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [hN, measure_toMeasurable, hN₀0, zero_add]
    refine (measure_biUnion_finset_le S _).trans ?_
    have hKm : 0 < K ^ m := Real.rpow_pos_of_pos hK m
    have hpt : ∀ x ∈ S, P {w | c ≤ g' x w} ≤ ENNReal.ofReal (C / K ^ m) := by
      intro x hx
      refine (meas_ge_le_lintegral_div (hg'm x hx).aemeasurable (by simpa using hKm)
        ENNReal.ofReal_ne_top).trans ?_
      rw [← lintegral_congr_ae (hg'ae x hx), ENNReal.ofReal_div_of_pos hKm]
      exact ENNReal.div_le_div_right (hmom x hx).2 _
    refine (Finset.sum_le_sum hpt).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg S.card), ENNReal.ofReal_natCast]
  · intro w hw
    have hwN₀ : w ∉ N₀ := fun h => hw.2 (subset_toMeasurable P N₀ h)
    have hgw : good w := by
      by_contra hcon
      exact hwN₀ (Or.inl hcon)
    refine ⟨hgw, fun x hx E hE η hη hηh => ?_⟩
    have heq : momSup Φf G0 a b h m x w = g' x w := by
      by_contra hcon
      exact hwN₀ (Or.inr (Set.mem_biUnion hx hcon))
    have hle : momSup Φf G0 a b h m x w ≤ c := by
      rw [heq]
      have := hw.1
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at this
      exact this x hx
    have hη0 : η ≠ 0 := hη.ne'
    set G := latticeResolventBlock (Φf w) ((E : ℂ) + (η : ℂ) * Complex.I) x x with hG
    have h1 : ENNReal.ofReal ((matOpNorm G + matOpNorm (matImPart G)⁻¹) ^ m) ≤ momSup Φf G0 a b h m x w := by
      unfold momSup
      refine le_iSup₂_of_le E hE (le_iSup₂_of_le η ⟨hη.le, hηh⟩ ?_)
      rw [ite_eq_right hη0]
    have h2 := (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hK.le m)).1 (h1.trans hle)
    have hG0 : 0 ≤ matOpNorm G := norm_nonneg _
    have hI0 : 0 ≤ matOpNorm (matImPart G)⁻¹ := norm_nonneg _
    have h3 : matOpNorm G ^ m ≤ K ^ m :=
      (Real.rpow_le_rpow hG0 (le_add_of_nonneg_right hI0) hm.le).trans h2
    exact (Real.rpow_le_rpow_iff hG0 hK.le hm).1 h3

end QD.Tails
