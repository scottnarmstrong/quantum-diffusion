module

public import QD.Defs.Setting.Inputs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Matrix.Normed

/-!
# Library: tools for the measurability of the event of Lemma 16.7 (proof of Proposition 16.3)

* `measurable_finsum`: a `finsum` over a countable index set of measurable functions is measurable (it is the eventually constant
  limit of the finite sums over an exhausting sequence when the support is finite, and `0` otherwise).
* `measurableSet_forall_of_isClosed`: a condition measurable at each point of a separable space and closed in the point is
  measurable when quantified over all points (it suffices to quantify over a countable dense set).
* `measurable_matOpNorm_real`: the operator norm of a real matrix with measurable entries is measurable.
* `good_mono`: `QD.Good` is monotone in its error bounds `(𝖺, 𝖾)`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace QD.Lib.M11FailMeasurable

variable {α : Type*} [MeasurableSpace α]

/-- **A `finsum` over a countable index set of measurable functions is measurable.** -/
lemma measurable_finsum {ι : Type*} [Countable ι] {F : α → ι → ℝ} (hF : ∀ i, Measurable fun a => F a i) :
    Measurable fun a => ∑ᶠ i, F a i := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp only [finsum_of_isEmpty]
    exact measurable_const
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  let T : ℕ → Finset ι := fun n => (Finset.range n).image e
  let f : ℕ → α → ℝ := fun n a => if ∀ i, i ∉ T n → F a i = 0 then ∑ i ∈ T n, F a i else 0
  have hfm : ∀ n, Measurable (f n) := by
    intro n
    have hs : MeasurableSet {a | ∀ i, i ∉ T n → F a i = 0} := by
      rw [ofPred_forall]
      refine MeasurableSet.iInter fun i => ?_
      by_cases hi : i ∈ T n
      · simp only [hi, not_true_eq_false, false_imp_iff, ofPred_true, MeasurableSet.univ]
      · simp only [hi, not_false_eq_true, true_imp_iff]
        exact measurableSet_eq_fun (hF i) measurable_const
    exact Measurable.ite hs (Finset.measurable_sum _ fun i _ => hF i) measurable_const
  refine measurable_of_tendsto_metrizable hfm (tendsto_pi_nhds.2 fun a => ?_)
  by_cases hfin : (Function.support fun i => F a i).Finite
  · have hev : ∀ᶠ n in atTop, ∀ i ∈ hfin.toFinset, i ∈ T n := by
      refine (Filter.eventually_all_finset _).2 fun i _ => ?_
      obtain ⟨k, hk⟩ := he i
      exact Filter.eventually_atTop.2 ⟨k + 1, fun n hn =>
        Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), hk⟩⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    have hsub : ∀ i, i ∉ T n → F a i = 0 := by
      intro i hi
      by_contra h
      exact hi (hn i (hfin.mem_toFinset.2 h))
    simp only [f]
    rw [ite_eq_left hsub]
    exact finsum_eq_sum_of_support_subset _ fun i hi => by
      by_contra h
      exact hi (hsub i h)
  · have h0 : ∀ n, f n a = 0 := by
      intro n
      simp only [f]
      refine ite_eq_right fun h => ?_
      refine hfin ((T n).finite_toSet.subset fun i hi => ?_)
      by_contra h'
      exact hi (h i h')
    rw [finsum_of_infinite_support hfin]
    simp only [h0]
    exact tendsto_const_nhds

/-- **A closed condition quantified over a separable space is measurable** when it is measurable at each point. -/
lemma measurableSet_forall_of_isClosed {V : Type*} [TopologicalSpace V] [TopologicalSpace.SeparableSpace V]
    {P : α → V → Prop} (hm : ∀ v, MeasurableSet {a | P a v}) (hc : ∀ a, IsClosed {v | P a v}) :
    MeasurableSet {a | ∀ v, P a v} := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense V
  have e : {a | ∀ v, P a v} = ⋂ v ∈ D, {a | P a v} := by
    ext a
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h v _ => h v, fun h v => ?_⟩
    have hsub : closure D ⊆ {v | P a v} := (hc a).closure_subset_iff.2 fun v hv => h v hv
    rw [hDd.closure_eq] at hsub
    exact hsub (mem_univ v)
  rw [e]
  exact MeasurableSet.biInter hDc fun v _ => hm v

/-- The operator norm of a real matrix with measurable entries is measurable. -/
lemma measurable_matOpNorm_real {n : Type*} [Fintype n] [DecidableEq n] {A : α → Matrix n n ℝ}
    (hA : ∀ i j, Measurable fun a => A a i j) : Measurable fun a => matOpNorm (A a) := by
  let L : (n → n → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) :=
    { toFun := fun p => Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of p)
      map_add' := fun p q => map_add (Matrix.toEuclideanCLM (𝕜 := ℝ)) (Matrix.of p) (Matrix.of q)
      map_smul' := fun c p => map_smul (Matrix.toEuclideanCLM (𝕜 := ℝ)) c (Matrix.of p) }
  have hL : Continuous fun p => ‖L p‖ := continuous_norm.comp L.continuous_of_finiteDimensional
  have hm : Measurable fun a => fun i j => A a i j := Measurable.of_eval fun i => Measurable.of_eval fun j => hA i j
  exact hL.measurable.comp hm

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The clauses (G1)–(G4) are monotone in the error bounds `(𝖺, 𝖾)`. -/
lemma regularClauses_mono {S : Matrix Λ Λ ℝ} {Cpr ν₀ Cemp q₀ γ₃ CG J E : ℝ} {𝒢 : Finpartition Λ} {a a' e e' : ℝ}
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ} (ha : a ≤ a') (he : e ≤ e')
    (h : RegularClauses S Cpr ν₀ Cemp q₀ γ₃ CG J E 𝒢 a e H g) :
    RegularClauses S Cpr ν₀ Cemp q₀ γ₃ CG J E 𝒢 a' e' H g := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, fun Q hQ hb => ?_, h3, h4.trans (ENNReal.ofReal_le_ofReal he), h5⟩
  obtain ⟨hr, hx1, hx2⟩ := h2 Q hQ hb
  exact ⟨hr.trans ha, hx1.trans ha, hx2.trans ha⟩

/-- **Definition 3.2 is monotone in the error bounds `(𝖺, 𝖾)`.** -/
lemma good_mono {S : Matrix Λ Λ ℝ} {Cpr ν₀ Cemp q₀ γ₃ CG J E : ℝ} {𝒢 : Finpartition Λ} {Z : List ℂ} {a a' e e' : ℝ}
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (ha : a ≤ a') (he : e ≤ e')
    (h : Good S Cpr ν₀ Cemp q₀ γ₃ CG J E 𝒢 Z a e H) : Good S Cpr ν₀ Cemp q₀ γ₃ CG J E 𝒢 Z a' e' H := by
  obtain ⟨hH, hR, g, hg, hrc, gZ, hu, hgc⟩ := h
  exact ⟨hH, hR, g, hg, regularClauses_mono ha he hrc, gZ, hu, hgc⟩

end QD.Lib.M11FailMeasurable
