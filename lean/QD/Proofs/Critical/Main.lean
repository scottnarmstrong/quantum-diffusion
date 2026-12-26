module

public import QD.Proofs.Critical.Pointwise
public import QD.Proofs.Critical.Levels
public import QD.Proofs.Critical.Prefix
public import QD.Lib.M11CorrectorFields.Setup
public import QD.Statements.M16.Critical
public import QD.Statements.M14.Mass
public import QD.Statements.M17.Narrow
public import QD.Statements.M16.M16Tails
public import QD.Statements.M16.M16Spread
public import QD.Statements.M16.M16Partition
public import QD.Statements.M11.PHomog
public import QD.Lib.HoldsWHPOps
public import QD.Lib.AhomExistence
public import QD.Lib.SiteNorm
public import QD.Lib.TailMoments

/-!
# Proposition 22.2: the assembly

The prefixes of Corollary 19.5, Proposition 21.4, Lemma 22.6 and Proposition 16.1 are combined; Proposition 21.4 is applied
to the profiles `θ^kχ` and to the tests `ζ(R(· - u))²` of Lemma 22.5 at the scale `R = J^{σ/2}` of the level `J` of `r`;
the events of Corollary 19.5, Proposition 21.4 and Lemma 22.6 are intersected, and on the intersection `realization` gives the
conclusions.
-/

@[expose] public section

open MeasureTheory Real UnboundedSpectral QD.Lib.HoldsWHPOps
open scoped ContDiff ComplexOrder

namespace QD.Critical

/-- **Proposition 22.2** from its inputs. -/
theorem main (hMass : QD.Mass.Stmt) (hPart : QD.M16Partition.Stmt) (hSpread : QD.M16Spread.Stmt)
    (hTails : QD.M16Tails.Stmt) (hHomog : QD.PHomog.Stmt) (hNarrow : QD.Narrow.Stmt) (hShells : QD.Shells.Stmt)
    (hLevel : QD.ExistLevel.Stmt) (hAlg : BorelCalculusAlgebra.Stmt) : QD.Critical.Stmt := by
  classical
  intro μc cstar Rdep hlaw a₀ b₀ ha₀ hab₀ hb₀
  -- the prefixes
  obtain ⟨ν1, γ1, hν1, hγ1, Ce1, qs1, m1, H1⟩ := hMass μc cstar Rdep hlaw a₀ b₀ ha₀ hab₀ hb₀
  obtain ⟨ν2, γ2, hν2, hγ2, Ce2, qs2, m2, H2⟩ := hNarrow μc cstar Rdep hlaw a₀ b₀ ha₀ hab₀ hb₀
  obtain ⟨ν3, γ3, hν3, hγ3, Ce3, qs3, m3, H3⟩ := hTails μc cstar Rdep hlaw a₀ b₀ ha₀ hab₀ hb₀
  obtain ⟨ν4, γ4, hν4, hγ4, Ce4, qs4, m4, H4⟩ := hHomog cstar hlaw.2.1 hlaw.2.2.1 a₀ b₀ ha₀ hab₀ hb₀
  refine ⟨min (min ν1 ν2) (min ν3 ν4), min (min γ1 γ2) (min γ3 γ4), lt_min (lt_min hν1 hν2) (lt_min hν3 hν4),
    lt_min (lt_min hγ1 hγ2) (lt_min hγ3 hγ4),
    fun x y z => max (max (Ce1 x y z) (Ce2 x y z)) (max (Ce3 x y z) (Ce4 x y z)),
    fun x => max (max (qs1 x) (qs2 x)) (max (qs3 x) (qs4 x)), fun x => max (max (m1 x) (m2 x)) (max (m3 x) (m4 x)), ?_⟩
  intro p hp hk1 hk2 hk3 hk4 hν hγ Cemp hCe hqs hqm hm
  have hνa : p.ν₀ ≤ ν1 := hν.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hνb : p.ν₀ ≤ ν2 := hν.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hνc : p.ν₀ ≤ ν3 := hν.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hνd : p.ν₀ ≤ ν4 := hν.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hγa : p.γ₂ ≤ γ1 := hγ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγb : p.γ₂ ≤ γ2 := hγ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγc : p.γ₂ ≤ γ3 := hγ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγd : p.γ₂ ≤ γ4 := hγ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCa := ((le_max_left _ _).trans (le_max_left _ _)).trans hCe
  have hCb := ((le_max_right _ _).trans (le_max_left _ _)).trans hCe
  have hCc := ((le_max_left _ _).trans (le_max_right _ _)).trans hCe
  have hCd := ((le_max_right _ _).trans (le_max_right _ _)).trans hCe
  have hqa := ((le_max_left _ _).trans (le_max_left _ _)).trans hqs
  have hqb := ((le_max_right _ _).trans (le_max_left _ _)).trans hqs
  have hqc := ((le_max_left _ _).trans (le_max_right _ _)).trans hqs
  have hqd := ((le_max_right _ _).trans (le_max_right _ _)).trans hqs
  have hma := ((le_max_left _ _).trans (le_max_left _ _)).trans hm
  have hmb := ((le_max_right _ _).trans (le_max_left _ _)).trans hm
  have hmc := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  have hmd := ((le_max_right _ _).trans (le_max_right _ _)).trans hm
  obtain ⟨cD1, nu1, hcD1, hnu1, G1⟩ := H1 p hp hk1 hk2 hk3 hk4 hνa hγa Cemp hCa hqa hqm hma
  obtain ⟨cD2, nu2, hcD2, hnu2, G2⟩ := H2 p hp hk1 hk2 hk3 hk4 hνb hγb Cemp hCb hqb hqm hmb
  obtain ⟨cD3, nu3, hcD3, hnu3, G3⟩ := H3 p hp hk1 hk2 hk3 hk4 hνc hγc Cemp hCc hqc hqm hmc
  obtain ⟨Ch, G4⟩ := H4 p hp hk1 hk2 hk3 hk4 hνd hγd Cemp hCd hqd hqm hmd
  obtain ⟨Mh, G4⟩ := G4 Rdep
  clear H1 H2 H3 H4 hMass hNarrow hTails hHomog
  refine ⟨min (min cD1 cD2) cD3, min (min nu1 nu2) nu3, lt_min (lt_min hcD1 hcD2) hcD3, lt_min (lt_min hnu1 hnu2) hnu3, ?_⟩
  intro ν₁ ν₂ σ β hrow hpow hbeta a b ha hab hb χ hχ hsupp hχ0 l Csupp T hCsupp hT
  have hrow1 := rowExponents_mono ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_left _ _).trans (min_le_left _ _)) hrow
  have hrow2 := rowExponents_mono ((min_le_left _ _).trans (min_le_right _ _))
    ((min_le_left _ _).trans (min_le_right _ _)) hrow
  have hrow3 := rowExponents_mono (min_le_right _ _) (min_le_right _ _) hrow
  -- the exponents
  have hσ : 0 < σ := hpow.1
  have hσ1 : σ < 1 / 8000 := by linarith only [hpow.2.2.1]
  have hβ : 0 < β := hbeta.1
  have hβ1 : β < 1 / 10 := hbeta.2.1
  have hβσ : 8000 * p.B * β ≤ σ := hbeta.2.2
  have hB1 : 1 < p.B := by
    obtain ⟨-, -, -, hb3, -, -, -, -, -, -, -, -, hB, -, -⟩ := hp
    have : 1000 * p.b₃ < p.B := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hB
    linarith only [this, hb3]
  have hB0 : 0 < p.B := by linarith only [hB1]
  have hBβ : 200 * p.B * β ≤ σ := by nlinarith only [mul_pos hB0 hβ, hβσ]
  have hc : HasCompactSupport χ := hasCompactSupport_of_tsupport hsupp
  -- the largest width
  set δmax : ℝ := min 1 (min (a - a₀) (b₀ - b) / 2) with hδmax
  have hm1 := min_le_left (a - a₀) (b₀ - b)
  have hm2 := min_le_right (a - a₀) (b₀ - b)
  have hm0 : 0 < min (a - a₀) (b₀ - b) := lt_min (by linarith only [ha]) (by linarith only [hb])
  have hδ0 : 0 < δmax := lt_min one_pos (by linarith only [hm0])
  have hδ1 : δmax ≤ 1 := min_le_left _ _
  have hδ2 : δmax ≤ min (a - a₀) (b₀ - b) / 2 := min_le_right _ _
  have ha' : a₀ < a - δmax := by linarith only [hδ2, hm1, hm0]
  have hb' : b + δmax < b₀ := by linarith only [hδ2, hm2, hm0]
  -- Lemma 22.5 and the tests
  obtain ⟨C₀, ζ, hζ, hζc, hζ1, hU⟩ := hPart
  set U : ℝ → Finset R3 := fun R => if h : 2 ≤ R then (hU R h).choose else ∅ with hUdef
  have hUspec : ∀ R (h : 2 ≤ R), U R = (hU R h).choose := fun R h => by simp [hUdef, h]
  obtain ⟨Cg, hCg0, hCg⟩ := exists_bound_testFn hζ hζc
  refine ⟨σ / (1600 * p.B), fun q => if hq : 0 ≤ q then Classical.choose (hSpread χ hχ hsupp hχ0 l q 3 hq) else 0,
    by positivity, ?_⟩
  -- Proposition 21.4
  set A := profileConst χ l with hAdef
  set L : List (ℝ → ℝ) := (List.range (l + 2)).map fun k => monomialProfile k χ with hLdef
  have hmemL : ∀ k ∈ Finset.range (l + 2), monomialProfile k χ ∈ L := fun k hk =>
    List.mem_map.2 ⟨k, List.mem_range.2 (Finset.mem_range.1 hk), rfl⟩
  have hL : ∀ χ' ∈ L, ContDiff ℝ ∞ χ' ∧ tsupport χ' ⊆ Set.Ioo (-1) 1 := by
    intro χ' h
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 h
    exact ⟨QD.Lib.SpreadPlancherel.contDiff_monomial hχ k, (tsupport_monomial_subset χ k).trans hsupp⟩
  set good : ℝ → ℕ → Prop := fun y r => 2 ≤ y ^ 8 ∧ Cg * (y ^ 8) ^ 12 ≤ (y ^ 8) ^ 24 ∧ C₀ * (y ^ 8) ^ 6 ≤ r
    with hgood_def
  set Lf := testList ζ U p.B σ good with hLf_def
  have hLf : ∀ (M r j : ℕ), IsLevelOf M p.B r j →
      ((Lf M r).length : ℝ) ≤ (r : ℝ) ^ 1 ∧
      ∀ f ∈ Lf M r, ContDiff ℝ ∞ f ∧ (∀ u, |f u| ≤ 1) ∧
        tsupport f ⊆ Metric.closedBall 0 (3 * lengthJ M p.B j ^ σ) ∧
        ∀ i ≤ 12, ∀ u, ‖iteratedFDeriv ℝ i f u‖ ≤ lengthJ M p.B j ^ (12 * σ) := by
    intro M r j hj
    have hJ1 := (QD.Lib.BoundaryLevels.lengthJ_mono (M := M) hB1.le).2 j
    have hY := scaleY_pow_eight M p.B σ j (by linarith only [hJ1])
    refine ⟨?_, ?_⟩
    · rw [pow_one]
      refine length_testList_le (Nat.cast_nonneg r) fun y hy => ?_
      rw [hUspec _ hy.1]
      exact ((hU (y ^ 8) hy.1).choose_spec.1).trans hy.2.2
    · intro f hf
      obtain ⟨-, hg, u, hu, rfl⟩ := mem_testList hLevel hB1 hj hf
      have hR2 : 2 ≤ scaleY M p.B σ j ^ 8 := hg.1
      have hJσ : lengthJ M p.B j ^ σ = (scaleY M p.B σ j ^ 8) ^ 2 := by
        rw [hY, rpow_pow_nat (by linarith only [hJ1])]
        congr 1
        push_cast
        ring
      have hJ12 : lengthJ M p.B j ^ (12 * σ) = (scaleY M p.B σ j ^ 8) ^ 24 := by
        rw [hY, rpow_pow_nat (by linarith only [hJ1])]
        congr 1
        push_cast
        ring
      refine ⟨contDiff_testFn hζ _ u, abs_testFn_le hζ1 _ u, ?_, ?_⟩
      · rw [hUspec _ hR2] at hu
        refine (tsupport_testFn_subset _ u).trans (((hU _ hR2).choose_spec.2.1 u hu).trans ?_)
        refine Metric.closedBall_subset_closedBall ?_
        rw [hJσ]
        exact mul_le_mul_of_nonneg_left (le_self_pow₀ (le_trans (by norm_num) hR2) (by norm_num)) (by norm_num)
      · intro i hi x
        rw [hJ12]
        exact (hCg _ (by linarith only [hR2]) u x i hi).trans hg.2.1
  have hN := G2 ν₁ ν₂ σ β hrow2 hpow hbeta a b ha hab hb (Csupp + 1) 1 (by linarith only [hCsupp]) le_rfl L hL Lf hLf
  have hM := G1 ν₁ ν₂ σ β hrow1 hpow hbeta a b δmax hab hδ0 hδ1 ha' hb' χ hχ.continuous hsupp hχ0 l Csupp hCsupp
  have hTl := G3 ν₁ ν₂ σ β hrow3 hpow hbeta a b δmax hab hδ0 hδ1 ha' hb' χ hχ hsupp hχ0 l Csupp T hCsupp hT
    (σ / (6400 * p.B)) 1 4 (by positivity) one_pos (by norm_num)
  refine holdsWHP_mono (holdsWHP_and hM (holdsWHP_and hN hTl)) ?_
  clear hM hN hTl hLf G1 G2 G3
  -- the threshold in `M`
  obtain ⟨M₂, hM₂⟩ := eventually_rate_le Ch
  have hμc : IsProbabilityMeasure μc := hlaw.1
  have hahom := QD.Lib.AhomExistence.exists_isHomogenizedMatrix (μ := μc)
    (QD.Lib.AhomEnergy.condBounds hlaw.2.1 hlaw.2.2.2.2.2.2)
  refine ⟨max (max Mh M₂) 1, fun M hMM => ?_⟩
  have hMh : Mh ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hMM)
  have hM2 : M₂ ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hMM)
  have hM1 : 1 ≤ M := (le_max_right _ _).trans hMM
  -- the constants at this `M`
  set C₂ := momConst (Classical.choose (hSpread χ hχ hsupp hχ0 l 2 3 (by norm_num))) Csupp T 2 with hC₂
  set C₈ := momConst (Classical.choose (hSpread χ hχ hsupp hχ0 l 8 3 (by norm_num))) Csupp T 8 with hC₈
  set Cε := epsConst χ l Cg M with hCε
  have hev : ∀ᶠ J : ℝ in Filter.atTop, (2 ≤ J ^ (σ / 2) ∧ Cg ≤ J ^ (6 * σ)) ∧ (C₀ ≤ J ^ σ ∧ T ≤ J ^ σ) ∧
      (2 ≤ J ^ (σ / 32) ∧ 2 * Cε ≤ J ^ (149 * σ)) ∧
      2 * Cε + 5 * max C₀ 0 + 5 * C₂ + 10 * max C₀ 0 * Cε + 1 + C₈ ≤ J ^ (σ / 8) :=
    (((tendsto_rpow_atTop (by positivity)).eventually_ge_atTop _).and
        ((tendsto_rpow_atTop (by positivity)).eventually_ge_atTop _)).and
      ((((tendsto_rpow_atTop hσ).eventually_ge_atTop _).and ((tendsto_rpow_atTop hσ).eventually_ge_atTop _)).and
        ((((tendsto_rpow_atTop (by positivity)).eventually_ge_atTop _).and
          ((tendsto_rpow_atTop (by positivity)).eventually_ge_atTop _)).and
          ((tendsto_rpow_atTop (by positivity)).eventually_ge_atTop _)))
  obtain ⟨J₀', hJ₀'⟩ := Filter.eventually_atTop.1 hev
  set J₁ := max J₀' 1 with hJ₁def
  refine ⟨max (max (lengthJ M p.B 0 ^ (200 : ℝ)) (J₁ ^ (200 * p.B))) (max ((l : ℝ) + 1) (max δmax⁻¹ 1)), ?_⟩
  intro r hr c' H hev
  obtain ⟨⟨hH, -, hMassB⟩, ⟨hΦex, hNB⟩, ⟨-, hTB⟩⟩ := hev
  have hr0 : lengthJ M p.B 0 ^ (200 : ℝ) ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
  have hrJ₁ : J₁ ^ (200 * p.B) ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans hr)
  have hrl : (l : ℝ) + 1 ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have hrδ : δmax⁻¹ ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hr))
  have hr1 : (1 : ℝ) ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hr))
  have hrpos : (0 : ℝ) < r := by linarith only [hr1]
  refine ⟨hΦex, fun Φ hΦ E hE x₀ hx₀ ψ hψ δ hδr1 hδr2 => ?_⟩
  -- Corollary 19.5 at this realization
  obtain ⟨K, hK1, hKr, hX⟩ := hMassB Φ hΦ
  obtain ⟨⟨Y, hSB, hYim⟩, hmassE⟩ := hX x₀ hx₀
  clear hX hMassB
  -- the level of `r`
  obtain ⟨j, hj⟩ := (hLevel M p.B hM1 hB1 r hr0).exists
  set J := lengthJ M p.B j with hJdef
  have hJ1 : 1 ≤ J := (QD.Lib.BoundaryLevels.lengthJ_mono (M := M) hB1.le).2 j
  have hJ0 : 0 < J := by linarith only [hJ1]
  have hJJ : J₁ ≤ J := le_lengthJ_of_level hB0 hB1.le hj hrJ₁
  obtain ⟨⟨hL1, hL2⟩, ⟨hL3, hL4⟩, ⟨hL5, hL6⟩, hL7⟩ := hJ₀' J ((le_max_left _ _).trans hJJ)
  -- the widths and the energy
  have hsq1 : 1 ≤ (r : ℝ) ^ 2 * δ := one_le_sq_mul hrpos hδr1
  have hsq2 : (r : ℝ) ^ 2 * δ ≤ J ^ σ :=
    (sq_mul_le hrpos hδr2).trans ((rpow_le_of_lt_level hrpos.le hJ1 hj.2 hβ.le).trans
      (rpow_le_rpow_of_one_le hJ1 hBβ))
  have hE' : E ∈ Set.Icc (a - δmax) (b + δmax) := ⟨by linarith only [hE.1, hδ0], by linarith only [hE.2, hδ0]⟩
  have hEsym : E ∈ intervalSym (Set.Icc a₀ b₀) := QD.Lib.M11CorrectorFields.mem_intervalSym_of_mem ha₀ hb₀
    ⟨by linarith only [hE.1, ha], by linarith only [hE.2, hb]⟩
  have hEI : E ∈ Set.Ioo (-2 : ℝ) 2 := ⟨by linarith only [hE.1, ha, ha₀], by linarith only [hE.2, hb, hb₀]⟩
  -- the scale of the tests
  set R := scaleY M p.B σ j ^ 8 with hRdef
  have hRJ : R = J ^ (σ / 2) := scaleY_pow_eight M p.B σ j hJ0.le
  have hR2 : 2 ≤ R := hRJ ▸ hL1
  have hJσ : J ^ σ = R ^ 2 := by
    rw [hRJ, rpow_pow_nat hJ0.le]
    congr 1
    push_cast
    ring
  have hJ6 : J ^ (6 * σ) = R ^ 12 := by
    rw [hRJ, rpow_pow_nat hJ0.le]
    congr 1
    push_cast
    ring
  have hJ4 : J ^ (4 * σ) = R ^ 8 := by
    rw [hRJ, rpow_pow_nat hJ0.le]
    congr 1
    push_cast
    ring
  have hgood : good (scaleY M p.B σ j) r := by
    refine ⟨hR2, ?_, ?_⟩
    · have h := hJ6 ▸ hL2
      calc Cg * R ^ 12 ≤ R ^ 12 * R ^ 12 := mul_le_mul_of_nonneg_right h (by positivity)
        _ = R ^ 24 := by ring
    · have h := hJσ ▸ hL3
      have h8 : R ^ 8 ≤ r := by
        rw [← hJ4]
        exact (rpow_le_rpow_of_one_le hJ1 (by linarith only [hσ1])).trans hj.1
      calc C₀ * R ^ 6 ≤ R ^ 2 * R ^ 6 := mul_le_mul_of_nonneg_right h (by positivity)
        _ = R ^ 8 := by ring
        _ ≤ r := h8
  -- Proposition 21.4 at this realization
  obtain ⟨hcoef, hNall⟩ := hNB Φ hΦ j hj E hE
  clear hNB
  have hsite : ∀ x : shellBall x₀ (l + 1), Site.norm x ≤ (Csupp + 1) * r := by
    intro x
    have h1 := QD.Lib.SiteNorm.norm_le_add_norm1 x x₀
    have h2 : (Site.norm1 ((x : Site) - x₀) : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by
      exact_mod_cast QD.Lib.L1Shells.mem_shellBall.1 x.2
    push_cast at h2
    linarith only [h1, h2, hx₀, hrl]
  have hblocks : ∀ (aM : Matrix (Fin 3) (Fin 3) ℝ) (ρM : ℝ), IsCoeffLimit μc M p.B E aM ρM → ∀ t : ℝ, |t| ≤ T →
      ∀ f ∈ (fun _ => (1 : ℝ)) :: Lf M r,
        NarrowBlocks Φ x₀ l E δ χ (diffusionMatrixOf (vStarReal E) ρM aM) f r t (J ^ (-(150 * σ))) := by
    intro aM ρM hlim t ht f hf k hk k' hk' x y'
    exact hNall aM ρM hlim δ ((Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by linarith only [hσ])).trans hsq1) hsq2 t
      (ht.trans hL4) _ (hmemL k hk) _ (hmemL k' hk') f hf x y' (hsite x) (hsite y')
  -- the diffusion matrices
  have hDM : ∀ (aM : Matrix (Fin 3) (Fin 3) ℝ) (ρM : ℝ), IsCoeffLimit μc M p.B E aM ρM →
      (diffusionMatrixOf (vStarReal E) ρM aM).IsSymm ∧ IsLoewnerBetween 0 3 (diffusionMatrixOf (vStarReal E) ρM aM) :=
    fun aM ρM hlim => isLoewnerBetween_of_goodDM (QD.Lib.DMGood.goodDM_of_coeffLimit hlim
      (fun j' sol hsol => (G4 μc hlaw M hMh E hEsym j' sol hsol).2.2.1) hahom (hM₂ M hM2))
  have hC7 : 2 * Cε + 5 * max C₀ 0 + 5 * C₂ + 10 * max C₀ 0 * Cε + 1 + C₈ ≤ (J ^ (σ / 16)) ^ 2 := by
    rw [rpow_pow_nat hJ0.le]
    refine hL7.trans (le_of_eq ?_)
    congr 1
    push_cast
    ring
  -- the conclusions at this point
  have P := point (U := (hU R hR2).choose) hAlg hShells hSpread hχ hsupp hχ0 hΦ hH hσ hσ1 hB1 hβ hβ1 hβσ hCsupp hT
    hδ0 hδ1 (by linarith only [ha', ha₀]) (by linarith only [hb', hb₀]) hE hEI hx₀ hψ hr1 hrδ hδr1 hδr2 hJ1 hj.1 hj.2 hK1 hKr hSB hYim
    (fun hδ' hδm => hmassE E hE δ hδ' hδm ψ hψ) (fun hδm => (hTB Φ hΦ E hE x₀ hx₀ ψ hψ δ hδr1 hδm).1)
    (fun hδm => (hTB Φ hΦ E hE x₀ hx₀ ψ hψ δ hδr1 hδm).2) hζ hζ1 hCg0 hCg hR2 ((hU R hR2).choose_spec.2.2) hDM
    (fun aM ρM hlim t ht => hblocks aM ρM hlim t ht _ (List.mem_cons.2 (Or.inl rfl)))
    (fun aM ρM hlim t ht u hu => hblocks aM ρM hlim t ht _ (List.mem_cons.2 (Or.inr
      (mem_testList_of hLevel hB1 hM1 hj hgood (by rw [hUspec R hR2]; exact hu)))))
    hL5 hL6 hC7
  obtain ⟨hZr, hunit, hrest⟩ := P
  obtain ⟨aM0, ρM0, hlim0⟩ := id hcoef
  obtain ⟨hz, hΓ, hmoms, -⟩ := hrest aM0 ρM0 hlim0
  refine ⟨hZr, fun _ => hunit, Y E, hYim E hE', ?_⟩
  intro 𝒵 Γ
  refine ⟨hz, hΓ, fun q hq => ⟨(hmoms q hq).1, (hmoms q hq).2.trans (le_of_eq (by simp [hq]))⟩, hcoef,
    fun aM ρM hlim t ht => ?_⟩
  intro πt ρt
  exact (hrest aM ρM hlim).2.2.2 t ht

end QD.Critical
