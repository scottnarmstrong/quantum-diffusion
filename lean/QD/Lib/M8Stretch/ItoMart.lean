module

public import QD.Lib.M8Stretch.ItoPair
public import QD.Defs.M3.Increments

/-!
# `QD.Lib.M8Stretch`: the stopped increment of `X` as a group increment

From Itô's formula for `X = 𝒳(G, G^*)` on `[s_in, σ]` (`QD.Lib.M8Stretch.ItoSetup.exists_pairIto`), the increment
`X_{t ∧ σ} - X_{s_in}` is `QD.M3.IsPairIncrement` over all roots (`isPairIncrement_of`). The martingale part is defined so that
the identity of `QD.M3.IsGroupIncrement` holds at every path and time (`pairMart`): it is the increment minus the drift
integral cut at `σ`. It is adapted (the stopped process of a progressive process, and the time integral of a progressive process,
`QD.Lib.ItoWindow.measurable_intervalIntegral`) and almost surely equal to the Itô integral `Nφ` of the formula, because `Nφ` is
constant after `σ` (`QD.Lib.ItoWindow.ae_eq_min`, clauses (2) and (5) of `ItoIntegralExists`, proof of Proposition 7.1) and the
drift integral cut at `σ` is the one up to `t ∧ σ` (`QD.Lib.ItoWindow.timeIntegral_window`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal Matrix

namespace QD.Lib.M8Stretch

open QD.Lib.PairIncrement QD.Lib.ItoWindow

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}

/-- The drift integral of a matrix process cut at `c` is the integral up to `t ∧ c`. -/
lemma matTimeIntegral_window {n : Type*} [Fintype n] {Z : ℝ≥0 → Matrix n n ℂ} {a c t : ℝ≥0} (hac : a ≤ c) (hat : a ≤ t)
    (hint : IntervalIntegrable (fun r : ℝ => Matrix.of.symm (Z r.toNNReal)) volume a (min t c)) :
    Matrix.of.symm (M3.matTimeIntegral (fun u => if u ≤ c then Z u else 0) a t) =
      timeIntegral (fun s => Matrix.of.symm (Z s)) a (min t c) := by
  funext i j
  have hL := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n => ℂ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n => n → ℂ) i)).intervalIntegral_comp_comm hint
  refine Eq.trans ?_ hL
  have e : (fun s => (if s ≤ c then Z s else 0) i j) = fun s => if s ≤ c then Z s i j else 0 := by
    funext s
    split_ifs <;> rfl
  change timeIntegral (fun s => (if s ≤ c then Z s else 0) i j) a t = _
  rw [e, timeIntegral_window hac hat]
  rfl

lemma ofSymm_sub_sub {n : Type*} (A B C : Matrix n n ℂ) :
    Matrix.of.symm (A - B - C) = Matrix.of.symm A - Matrix.of.symm B - Matrix.of.symm C :=
  rfl

/-- The martingale part of the stopped increment of `X = 𝒳(G, G^*)`: from `s_in` on, the increment `X_{t ∧ σ} - X_{s_in}` minus
the drift integral cut at `σ`; before `s_in`, the Itô integral `Nφ`. -/
noncomputable def pairMart (S : Matrix Λ Λ ℝ) (z : ℂ) (sIn : ℝ≥0) (σ : Ω → ℝ≥0)
    (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : ℝ≥0 → Ω → Λ → ℂ) (Nφ : ℝ≥0 → Ω → (Λ → Λ → ℂ))
    (t : ℝ≥0) (ω : Ω) : Λ → Λ → ℂ :=
  if sIn ≤ t then
    Matrix.of.symm (twoRes (shiftedResolvent (H' (min t (σ ω)) ω) S ((min t (σ ω) : ℝ≥0) : ℝ) z (g (min t (σ ω)) ω))
        (shiftedResolvent (H' (min t (σ ω)) ω) S ((min t (σ ω) : ℝ≥0) : ℝ) z (g (min t (σ ω)) ω))ᴴ -
      twoRes (shiftedResolvent (H' sIn ω) S sIn z (g sIn ω)) (shiftedResolvent (H' sIn ω) S sIn z (g sIn ω))ᴴ -
      M3.matTimeIntegral (fun u => if u ≤ σ ω then M3.pairDriftOn S u (shiftedResolvent (H' u ω) S u z (g u ω))
        (shiftedResolvent (H' u ω) S u z (g u ω))ᴴ Finset.univ else 0) sIn t)
  else Nφ t ω

namespace ItoSetup

variable {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {S : Matrix Λ Λ ℝ} {z : ℂ}
  {sIn sFin : ℝ≥0} {σ : Ω → ℝ≥0} {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : ℝ≥0 → Ω → Λ → ℂ}
  {Nφ : ℝ≥0 → Ω → (Λ → Λ → ℂ)}

/-- `pairMart` is almost surely `Nφ`. -/
lemma ae_eq_pairMart (h : ItoSetup P ℱ W S z sIn sFin σ H' g) (hmin : ∀ᵐ ω ∂P, ∀ t, Nφ t ω = Nφ (min t (σ ω)) ω)
    (hdec : ∀ᵐ ω ∂P, ∀ t, sIn ≤ t → t ≤ σ ω →
      IntervalIntegrable (fun r : ℝ => Matrix.of.symm (M3.pairDriftOn S r.toNNReal
        (shiftedResolvent (H' r.toNNReal ω) S r.toNNReal z (g r.toNNReal ω))
        (shiftedResolvent (H' r.toNNReal ω) S r.toNNReal z (g r.toNNReal ω))ᴴ Finset.univ)) volume sIn t ∧
      Matrix.of.symm (twoRes (shiftedResolvent (H' t ω) S t z (g t ω)) (shiftedResolvent (H' t ω) S t z (g t ω))ᴴ) =
        Matrix.of.symm (twoRes (shiftedResolvent (H' sIn ω) S sIn z (g sIn ω))
          (shiftedResolvent (H' sIn ω) S sIn z (g sIn ω))ᴴ) + Nφ t ω +
        timeIntegral (fun s => Matrix.of.symm (M3.pairDriftOn S s (shiftedResolvent (H' s ω) S s z (g s ω))
          (shiftedResolvent (H' s ω) S s z (g s ω))ᴴ Finset.univ)) sIn t) :
    ∀ᵐ ω ∂P, ∀ t, Nφ t ω = pairMart S z sIn σ H' g Nφ t ω := by
  filter_upwards [hmin, hdec] with ω hm hd t
  by_cases ht : sIn ≤ t
  · have hT : sIn ≤ min t (σ ω) := le_min ht (h.start_le ω)
    obtain ⟨hi, he⟩ := hd (min t (σ ω)) hT (min_le_right _ _)
    rw [pairMart, ite_eq_left ht, hm t, ofSymm_sub_sub, matTimeIntegral_window (h.start_le ω) ht hi, he]
    abel
  · rw [pairMart, ite_eq_right ht]

/-- `pairMart` is adapted. -/
lemma stronglyAdapted_pairMart (h : ItoSetup P ℱ W S z sIn sFin σ H' g) (hN : StronglyAdapted ℱ Nφ) :
    StronglyAdapted ℱ (pairMart S z sIn σ H' g Nφ) := by
  intro t
  by_cases ht : sIn ≤ t
  · have hV : IsStronglyProgressive ℱ fun t ω => if sIn ≤ t ∧ t ≤ σ ω then Matrix.of.symm
        (twoRes (shiftedResolvent (H' t ω) S t z (g t ω)) (shiftedResolvent (H' t ω) S t z (g t ω))ᴴ) else 0 :=
      h.progressive_comp (measurable_pairAt S z)
    have hD : IsStronglyProgressive ℱ fun t ω => if sIn ≤ t ∧ t ≤ σ ω then Matrix.of.symm
        (M3.pairDriftOn S t (shiftedResolvent (H' t ω) S t z (g t ω)) (shiftedResolvent (H' t ω) S t z (g t ω))ᴴ
          Finset.univ) else 0 :=
      h.progressive_comp (measurable_pairDriftAt S z)
    have h1 := hV.stronglyAdapted_stoppedProcess h.isStopping t
    have h2 := (hV.stronglyAdapted sIn).mono (ℱ.mono ht)
    have h3 : @StronglyMeasurable _ _ _ (ℱ t) fun ω (i j : Λ) => ∫ r in (sIn : ℝ)..t,
        (if sIn ≤ r.toNNReal ∧ r.toNNReal ≤ σ ω then Matrix.of.symm (M3.pairDriftOn S r.toNNReal
          (shiftedResolvent (H' r.toNNReal ω) S r.toNNReal z (g r.toNNReal ω))
          (shiftedResolvent (H' r.toNNReal ω) S r.toNNReal z (g r.toNNReal ω))ᴴ Finset.univ) else 0) i j := by
      let := ℱ t
      exact (Measurable.of_eval fun i => Measurable.of_eval fun j =>
        measurable_intervalIntegral (progressive_entry hD i j) ht).stronglyMeasurable
    convert (h1.sub h2).sub h3 using 1
    funext ω
    have hm : sIn ≤ min t (σ ω) := le_min ht (h.start_le ω)
    have hst : ∀ V : ℝ≥0 → Ω → (Λ → Λ → ℂ), stoppedProcess V (fun ω => (σ ω : WithTop ℝ≥0)) t ω = V (min t (σ ω)) ω :=
      fun V => by rw [stoppedProcess, ← WithTop.coe_min]; rfl
    simp only [Pi.sub_apply]
    rw [pairMart, ite_eq_left ht, hst,
      ite_eq_left ⟨hm, min_le_right _ _⟩, ite_eq_left ⟨le_rfl, h.start_le ω⟩, ofSymm_sub_sub]
    congr 1
    funext i j
    simp only [M3.matTimeIntegral, Equiv.symm_apply_apply, timeIntegral]
    refine intervalIntegral.integral_congr fun r hr => ?_
    have hr' := NNReal.le_toNNReal_of_coe_le (Set.uIcc_of_le (NNReal.coe_le_coe.2 ht) ▸ hr).1
    by_cases hs : r.toNNReal ≤ σ ω
    · simp only [hs, hr', and_self, ite_true]
      rfl
    · simp only [hs, and_false, ite_false]
      rfl
  · convert hN t using 1
    funext ω
    rw [pairMart, ite_eq_right ht]

/-- **The stopped increment of `X`.** From Itô's formula for `X = 𝒳(G, G^*)` on `[s_in, σ]`, the increment `X_{t ∧ σ} - X_{s_in}`
is the increment over all roots of `QD.M3.IsPairIncrement`. -/
theorem isPairIncrement_of (hEx : QD.ItoIntegralExists.Stmt) (h : ItoSetup P ℱ W S z sIn sFin σ H' g)
    (hNφ : IsItoIntegral P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice) (fun ι t ω => if sIn < t ∧ t ≤ σ ω then
        Matrix.of.symm (pairNoise S t (shiftedResolvent (H' t ω) S t z (g t ω))
          (shiftedResolvent (H' t ω) S t z (g t ω))ᴴ ι) else 0) Nφ)
    (hdec : ∀ᵐ ω ∂P, ∀ t, sIn ≤ t → t ≤ σ ω →
      IntervalIntegrable (fun r : ℝ => Matrix.of.symm (M3.pairDriftOn S r.toNNReal
        (shiftedResolvent (H' r.toNNReal ω) S r.toNNReal z (g r.toNNReal ω))
        (shiftedResolvent (H' r.toNNReal ω) S r.toNNReal z (g r.toNNReal ω))ᴴ Finset.univ)) volume sIn t ∧
      Matrix.of.symm (twoRes (shiftedResolvent (H' t ω) S t z (g t ω)) (shiftedResolvent (H' t ω) S t z (g t ω))ᴴ) =
        Matrix.of.symm (twoRes (shiftedResolvent (H' sIn ω) S sIn z (g sIn ω))
          (shiftedResolvent (H' sIn ω) S sIn z (g sIn ω))ᴴ) + Nφ t ω +
        timeIntegral (fun s => Matrix.of.symm (M3.pairDriftOn S s (shiftedResolvent (H' s ω) S s z (g s ω))
          (shiftedResolvent (H' s ω) S s z (g s ω))ᴴ Finset.univ)) sIn t) :
    M3.IsPairIncrement P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice) S Finset.univ sIn σ
      (fun t ω => shiftedResolvent (H' t ω) S t z (g t ω)) (fun t ω => (shiftedResolvent (H' t ω) S t z (g t ω))ᴴ)
      (fun t ω => twoRes (shiftedResolvent (H' (min t (σ ω)) ω) S ((min t (σ ω) : ℝ≥0) : ℝ) z (g (min t (σ ω)) ω))
          (shiftedResolvent (H' (min t (σ ω)) ω) S ((min t (σ ω) : ℝ≥0) : ℝ) z (g (min t (σ ω)) ω))ᴴ -
        twoRes (shiftedResolvent (H' sIn ω) S sIn z (g sIn ω)) (shiftedResolvent (H' sIn ω) S sIn z (g sIn ω))ᴴ) := by
  have hmin := ae_eq_min hEx h.brownian_cube hNφ h.isStopping fun ι t ω ht =>
    ite_eq_right fun h' => absurd h'.2 (not_le.2 ht)
  have hM := QD.Lib.Ito.isItoIntegral_linearMap (isItoIntegral_of_indistinguishable hNφ
    (h.stronglyAdapted_pairMart (QD.Lib.Ito.stronglyAdapted_of_isItoIntegral hNφ)) (h.ae_eq_pairMart hmin hdec))
    (Matrix.ofLinearEquiv ℝ).toLinearMap
  refine ⟨fun t ω => Matrix.ofLinearEquiv ℝ (pairMart S z sIn σ H' g Nφ t ω), ?_, fun t ω ht => ?_⟩
  · convert hM using 1
    funext ι t ω
    by_cases hc : sIn < t ∧ t ≤ σ ω <;> simp [hc]
  · simp only [Matrix.coe_ofLinearEquiv]
    rw [pairMart, ite_eq_left ht, Equiv.apply_symm_apply, sub_add_cancel]

end ItoSetup

end QD.Lib.M8Stretch
