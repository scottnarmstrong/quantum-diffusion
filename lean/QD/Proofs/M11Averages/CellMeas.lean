module

public import QD.Proofs.M11Averages.Meas
public import QD.Proofs.M11Averages.Subbox

/-!
# Lemma 16.10: the box variables `‖Y‖²_{2,Q'}`

"The variables `‖Y_i‖²_{2,Q'}` are bounded by (16.30) and have means `‖Y_i‖²_st` by stationarity." `boxSq Q Y ω` is
`‖Y‖²_{2,Q}` at the sample `ω`. Extended by `0` off the (C3) samples it is measurable (`Meas`); its mean is `‖Y‖²_st` for a
translation invariant law (`integral_boxSq`); on a box cut into subboxes it is the weighted mean of the subbox variables.
-/

@[expose] public section

open MeasureTheory

namespace QD.M11Averages

open QD.Lib.HomogStat

variable {M : ℕ} {cstar : ℝ} {κ : Type*} [Fintype κ]

/-- `‖Y‖²_{2,Q}` at the sample `ω`. -/
noncomputable def boxSq (Q : Finset Site) (Y : Input M → κ → ℝ) (ω : Input M) : ℝ :=
  (Q.card : ℝ)⁻¹ * ∑ x ∈ Q, ∑ k, Y (inputShift x ω) k ^ 2

lemma boxRms_eq_sqrt (Q : Finset Site) (Y : Input M → κ → ℝ) (ω : Input M) :
    boxRms Q (fun x => Y (inputShift x ω)) = √(boxSq Q Y ω) := rfl

lemma boxSq_nonneg (Q : Finset Site) (Y : Input M → κ → ℝ) (ω : Input M) : 0 ≤ boxSq Q Y ω :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma boxSq_eq_sq (Q : Finset Site) (Y : Input M → κ → ℝ) (ω : Input M) :
    boxSq Q Y ω = boxRms Q (fun x => Y (inputShift x ω)) ^ 2 := by
  rw [boxRms_eq_sqrt, Real.sq_sqrt (boxSq_nonneg Q Y ω)]

lemma SMeas.sq {f : Input M → ℝ} (hf : SMeas cstar f) : SMeas cstar fun ω => f ω ^ 2 := by
  have e : (fun ω => f ω ^ 2) = f * f := funext fun ω => _root_.sq (f ω)
  rw [e]
  exact hf.mul hf

lemma sMeas_boxSq {Y : Input M → κ → ℝ} (hY : FMeas cstar Y) (Q : Finset Site) : SMeas cstar (boxSq Q Y) :=
  (sMeas_sum Q fun x _ => sMeas_sum Finset.univ fun k _ => ((hY k).shift x).sq).const_mul _

/-- A function measurable along (C3) families, extended by `0` off the (C3) samples, is measurable. -/
lemma measurable_indicator {f : Input M → ℝ} (hf : SMeas cstar f) : Measurable ((C3Set cstar).indicator f) := by
  refine measurable_of_restrict_of_restrict_compl (measurableSet_C3Set cstar) ?_ ?_
  · have e : (C3Set cstar).domRestrict ((C3Set cstar).indicator f) = fun a => f a.1 :=
      funext fun a => Set.indicator_of_mem a.2 f
    rw [e]
    exact hf _ Subtype.val measurable_subtype_coe fun a => a.2
  · have e : (C3Set cstar)ᶜ.domRestrict ((C3Set cstar).indicator f) = fun _ => 0 :=
      funext fun a => Set.indicator_of_notMem a.2 f
    rw [e]
    exact measurable_const

variable {P : Measure (Input M)}

/-- **The mean of `‖Y‖²_{2,Q}`** is `‖Y‖²_st` for a translation invariant law. -/
lemma integral_boxSq [IsProbabilityMeasure P] (hsh : ∀ z, MeasurePreserving (inputShift z) P P) {Y : Input M → κ → ℝ}
    (hL2 : ∀ k, MemLp (fun ω => Y ω k) 2 P) {Q : Finset Site} (hQ : Q.Nonempty) :
    ∫ ω, boxSq Q Y ω ∂P = stNorm P Y ^ 2 := by
  set g : Input M → ℝ := fun ω => ∑ k, Y ω k ^ 2 with hg
  have hgi : Integrable g P := integrable_finsetSum _ fun k _ => (hL2 k).integrable_sq
  have hx : ∀ x, ∫ ω, g (inputShift x ω) ∂P = ∫ ω, g ω ∂P := fun x => by
    have h := integral_map (hsh x).measurable.aemeasurable (f := g) (by rw [(hsh x).map_eq]; exact hgi.1)
    rw [(hsh x).map_eq] at h
    exact h.symm
  have hxi : ∀ x, Integrable (fun ω => g (inputShift x ω)) P := fun x =>
    (hsh x).integrable_comp_of_integrable hgi
  have hcard : (Q.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hQ.card_pos.ne'
  have e1 : ∫ ω, boxSq Q Y ω ∂P = (Q.card : ℝ)⁻¹ * ∑ x ∈ Q, ∫ ω, g (inputShift x ω) ∂P := by
    unfold boxSq
    rw [integral_const_mul, integral_finsetSum _ fun x _ => hxi x]
  rw [e1]
  simp only [hx, Finset.sum_const, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul, stNorm, stInner, Real.sq_sqrt (integral_nonneg fun ω =>
    Finset.sum_nonneg fun k _ => mul_self_nonneg _)]
  simp only [hg, sq]

/-- **The decomposition into subboxes**: `‖Y‖²_{2,Q} = ∑_{Q'} (|Q'|/|Q|) ‖Y‖²_{2,Q'}`. -/
lemma boxSq_eq_sum {lo hi : Site} {ℓ : ℕ} (hle : lo ≤ hi) (hℓ : 0 < ℓ) (hside : ∀ i, ℓ ≤ sideLen lo hi i)
    (Y : Input M → κ → ℝ) (ω : Input M) :
    boxSq (box lo hi) Y ω = ∑ t ∈ idx lo hi ℓ,
      ((sub lo hi ℓ t).card : ℝ) / (box lo hi).card * boxSq (sub lo hi ℓ t) Y ω := by
  unfold boxSq
  rw [sum_box_eq hle hℓ hside, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h := (Nat.cast_pos (α := ℝ)).2 (card_sub_pos (lo := lo) (hi := hi) hℓ t)
  field_simp

lemma sum_weights {lo hi : Site} {ℓ : ℕ} (hle : lo ≤ hi) (hℓ : 0 < ℓ) (hside : ∀ i, ℓ ≤ sideLen lo hi i) :
    ∑ t ∈ idx lo hi ℓ, ((sub lo hi ℓ t).card : ℝ) / (box lo hi).card = 1 := by
  have h : ((box lo hi).card : ℝ) = ∑ t ∈ idx lo hi ℓ, ((sub lo hi ℓ t).card : ℝ) := by
    rw [Finset.card_eq_sum_ones, sum_box_eq hle hℓ hside]
    push_cast
    simp
  have hpos : (0 : ℝ) < (box lo hi).card := by
    rw [h]
    obtain ⟨x, hx⟩ : (box lo hi).Nonempty := ⟨lo, Finset.mem_Icc.2 ⟨le_rfl, hle⟩⟩
    rw [box_eq_biUnion hle hℓ hside, Finset.mem_biUnion] at hx
    obtain ⟨t, ht, -⟩ := hx
    exact Finset.sum_pos (fun t _ => Nat.cast_pos.2 (card_sub_pos hℓ t)) ⟨t, ht⟩
  rw [← Finset.sum_div, ← h, div_self hpos.ne']

end QD.M11Averages
