module

public import QD.Lib.GoodHamSet
public import QD.Lib.GoodGaussian
public import QD.Lib.EntryOpNorm
public import QD.Lib.MatrixNorms
public import QD.Lib.CubeEntries
public import QD.Lib.BrownianExists
public import QD.Lib.AnnealedTransfer

/-!
# Proposition 21.4: the Borel set of the boundary comparison

The event of Proposition 15.2 about the sources `|x| ≤ C_supp r` is read through a Borel set of matrices: the good matrices
(`QD.Lib.ResolventLimit.Good`) whose resolvent entries on the orbitals of a finite set of sites move by at most `e` between the
heights `q ≤ η` and `η` (`QD.Lib.GoodHamSet.heightSet`). On it every calculus has the block bound `M e` (operator norm from the
entries). Its complement has small `hamLaw` measure when the failure sets of Proposition 15.2 do.
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped Matrix Matrix.Norms.L2Operator ENNReal NNReal

namespace QD.Narrow

open QD.Lib.GoodHamSet QD.Lib.ResolventLimit

variable {M : ℕ}

/-- The orbitals at the sites of `S`. -/
def orbs (M : ℕ) (S : Finset Site) : Finset (Site × Fin M) :=
  S ×ˢ Finset.univ

lemma mem_orbs {S : Finset Site} {x : Site} (hx : x ∈ S) (o : Fin M) : (x, o) ∈ orbs M S :=
  Finset.mem_product.2 ⟨hx, Finset.mem_univ o⟩

/-- The Borel set: good matrices in the height set of the orbitals of `S`. -/
def goodHeight (M : ℕ) (S : Finset Site) (s : Set (ℝ × ℝ)) (η e : ℝ) : Set (Mat M) :=
  {h | QD.Lib.ResolventLimit.Good h} ∩ heightSet (orbs M S) s η e

lemma measurableSet_goodHeight {a b η : ℝ} (hη : 0 < η) {s : Set (ℝ × ℝ)} (hs : IsHeightGrid a b η s)
    (S : Finset Site) (e : ℝ) : MeasurableSet (goodHeight M S s η e) :=
  measurableSet_good.inter (measurableSet_heightSet hη hs _ e)

/-- **The block bound on the set**, for every calculus: `‖G_{xy}(E + iq) - G_{xy}(E + iη)‖ ≤ M e`. -/
lemma block_sub_le_of_mem (hSA : SelfAdjointResolvent.Stmt) {a b η e : ℝ} (hη : 0 < η) (he : 0 ≤ e)
    {s : Set (ℝ × ℝ)} (hs : IsHeightGrid a b η s) {S : Finset Site} {h : Mat M} (hh : h ∈ goodHeight M S s η e)
    {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus (hamOp h).closure Φ) {x y : Site} (hx : x ∈ S)
    (hy : y ∈ S) {E q : ℝ} (hE : E ∈ Set.Icc a b) (hq : q ∈ Set.Ioc 0 η) :
    ‖latticeResolventBlock Φ ((E : ℂ) + (q : ℂ) * Complex.I) x y -
      latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x y‖ ≤ M * e := by
  set Z := latticeResolventBlock Φ ((E : ℂ) + (q : ℂ) * Complex.I) x y -
    latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x y
  have hent : ∀ o o' : Fin M, ‖Z o o'‖ ≤ e := by
    intro o o'
    have h1 := le_of_mem_heightSet hSA hη hs hh.1 hh.2 (mem_orbs hx o) (mem_orbs hy o') hE hq
    rw [← block_apply_eq hh.1 hΦ x y o o' hq.1.ne', ← block_apply_eq hh.1 hΦ x y o o' hη.ne'] at h1
    exact h1
  have h1 := QD.Lib.MatrixNorms.norm_sq_le_sum Z
  have h2 : ∑ i, ∑ j, ‖Z i j‖ ^ 2 ≤ ∑ _i : Fin M, ∑ _j : Fin M, e ^ 2 :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hent i j) 2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have hMe : 0 ≤ (M : ℝ) * e := mul_nonneg (Nat.cast_nonneg M) he
  refine (pow_le_pow_iff_left₀ (norm_nonneg Z) hMe two_ne_zero).1 (h1.trans (h2.trans (le_of_eq ?_)))
  ring

/-- **Entering the set**: a good matrix whose blocks of one calculus satisfy the comparison in operator norm. -/
lemma mem_goodHeight {a b η e : ℝ} (hη : 0 < η) {s : Set (ℝ × ℝ)} (hs : IsHeightGrid a b η s) {S : Finset Site}
    {h : Mat M} (g : QD.Lib.ResolventLimit.Good h) {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus (hamOp h).closure Φ)
    (H : ∀ x ∈ S, ∀ y : Site, ∀ E ∈ Set.Icc a b, ∀ q ∈ Set.Ioc 0 η,
      matOpNorm (latticeResolventBlock Φ ((E : ℂ) + (q : ℂ) * Complex.I) x y -
        latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x y) ≤ e) :
    h ∈ goodHeight M S s η e := by
  refine ⟨g, mem_heightSet hs ?_⟩
  rintro ⟨x, o⟩ hu ⟨y, o'⟩ - E hE q hq
  have hx : x ∈ S := (Finset.mem_product.1 hu).1
  have h1 := (QD.Lib.EntryOpNorm.norm_entry_le _ o o').trans (H x hx y E hE q hq)
  rw [Matrix.sub_apply, block_apply_eq g hΦ x y o o' hq.1.ne', block_apply_eq g hΦ x y o o' hη.ne'] at h1
  exact h1

/-- **The complement under the law at a fixed field**: at most the sum over the sources of the failure probabilities of a
Brownian realization (the non-good matrices are null). -/
lemma hamLaw_compl_goodHeight_le {cf : Cond} (hc0 : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) {a b η e : ℝ}
    (hη : 0 < η) {s : Set (ℝ × ℝ)} (hs : IsHeightGrid a b η s) (S : Finset Site) {q : ℝ}
    (H : ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W → ∀ x ∈ S,
        P {ω | ¬ ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (latticeBM cf W 1 ω)).closure Φ →
          ∀ y : Site, ∀ E ∈ Set.Icc a b, ∀ q ∈ Set.Ioc 0 η,
            matOpNorm (latticeResolventBlock Φ ((E : ℂ) + (q : ℂ) * Complex.I) x y -
              latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x y) ≤ e} ≤ ENNReal.ofReal q) :
    hamLaw M cf (goodHeight M S s η e)ᶜ ≤ ENNReal.ofReal (S.card * q) := by
  obtain ⟨Ω, mΩ, P, ℱ, W, hW⟩ := QD.Lib.BrownianExists.exists_isBrownianFamily (LatticeDirection M)
  have hWm : ∀ i t, Measurable (W i t) := fun i t => (hW.2.2.2.1 i t).mono (ℱ.le t) le_rfl
  have hm := QD.Lib.AnnealedTransfer.measurable_latticeBM_section hWm 1 cf
  have hg := QD.Lib.GoodGaussian.ae_good_hamLaw_of_walk_le (M := M) cf (QD.Lib.CubeEntries.walk_le_one hc0 hdeg)
  have hmono : hamLaw M cf (goodHeight M S s η e)ᶜ ≤ hamLaw M cf ({h : Mat M | QD.Lib.ResolventLimit.Good h} ∩ (goodHeight M S s η e)ᶜ) := by
    refine measure_mono_ae ?_
    filter_upwards [hg] with h hh hc using ⟨hh, hc⟩
  refine hmono.trans ?_
  rw [hamLaw_eq_map_latticeBM hW cf, Measure.map_apply hm
    (measurableSet_good.inter (measurableSet_goodHeight hη hs S e).compl)]
  have hsub : (fun ω => latticeBM cf W 1 ω) ⁻¹' ({h : Mat M | QD.Lib.ResolventLimit.Good h} ∩ (goodHeight M S s η e)ᶜ) ⊆
      ⋃ x ∈ S, {ω | ¬ ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (latticeBM cf W 1 ω)).closure Φ →
          ∀ y : Site, ∀ E ∈ Set.Icc a b, ∀ q ∈ Set.Ioc 0 η,
            matOpNorm (latticeResolventBlock Φ ((E : ℂ) + (q : ℂ) * Complex.I) x y -
              latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x y) ≤ e} := by
    rintro ω ⟨hgood, hnot⟩
    by_contra hc
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hc
    obtain ⟨Φ, hΦ⟩ := QD.Lib.ResolventLimit.Good.exists_calculus hgood
    exact hnot (mem_goodHeight hη hs hgood hΦ fun x hx => hc x hx Φ hΦ)
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun x hx => H Ω mΩ P ℱ W hW x hx).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  by_cases hq : 0 ≤ q
  · rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  · rw [ENNReal.ofReal_of_nonpos (not_le.1 hq).le, mul_zero, ENNReal.ofReal_of_nonpos]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_le.1 hq).le

end QD.Narrow
