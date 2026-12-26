module

public import QD.Statements.P1.Moments
public import QD.Statements.M10.PBoundary
public import QD.Statements.M10.PCut
public import QD.Statements.M10.PPositivity
public import QD.Statements.M10.BoundaryAsClaim
public import QD.Statements.Background.BrownianFamilyExists
public import QD.Proofs.Moments.Functionals
public import QD.Lib.LatticeNoise
public import QD.Lib.ParamsExist
public import QD.Lib.Walk
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Proof of Proposition 1.1 (moments of the resolvent)

Proof Proposition 3.4: "Integrating the conditional statements over the law of
`c` gives the joint conclusions". For a fixed field `c` the law (H) is that of the matrix of the Brownian realization
(`QD.Lib.LatticeNoise.hamLaw_eq_map_noise`), to which Proposition 15.1 (essential self-adjointness), `BoundaryAsClaim` (uniform
limits) and
Proposition 15.3 (the two bounds) apply; the quantities are measurable functions of the matrix (`QD.Proofs.Moments.Resolvent`,
`Functionals`), so the bounds pass to the law of `H`, the mixture of the conditional laws. The input Proposition 15.2 is not used:
the
limits are read from `BoundaryAsClaim`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology UnboundedSpectral
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ENNReal NNReal ComplexConjugate

namespace QD.Moments

open QD.Lib.ResolventLimit

variable {M : ℕ}

lemma lintegral_le_of_mixture {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : Ω → Cond} {H : Ω → Mat M}
    (hH : IsConditionalHamiltonian M P c H) [IsProbabilityMeasure (P.map c)] {f : Mat M → ℝ≥0∞} (hf : Measurable f)
    {C : ℝ≥0∞} (h : ∀ᵐ cf ∂(P.map c), ∫⁻ h, f h ∂(hamLaw M cf) ≤ C) : ∫⁻ w, f (H w) ∂P ≤ C := by
  have hm : Measurable fun p : Cond × (LatticeDirection M → ℝ) => QD.Lib.LatticeNoise.noiseMatrix p.1 p.2 :=
    QD.Lib.LatticeNoise.measurable_noiseMatrix
  have hfm : Measurable fun p : Cond × (LatticeDirection M → ℝ) => f (QD.Lib.LatticeNoise.noiseMatrix p.1 p.2) :=
    hf.comp hm
  rw [← lintegral_map hf hH.2.1, map_eq_mixture hH, lintegral_map hf hm, lintegral_prod _ hfm.aemeasurable]
  refine (lintegral_mono_ae (g := fun _ => C) ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  filter_upwards [h] with cf k
  rwa [QD.Lib.LatticeNoise.hamLaw_eq_map_noise,
    lintegral_map hf (QD.Lib.LatticeNoise.measurable_noiseMatrix_right cf)] at k

/-- `F^m ≤ 1 + F^n` for `0 ≤ m ≤ n`. -/
lemma rpow_le_one_add_pow (F : ℝ≥0∞) {m : ℝ} {n : ℕ} (hm : 0 ≤ m) (hmn : m ≤ n) : F ^ m ≤ 1 + F ^ n := by
  rcases le_total F 1 with h | h
  · exact le_add_right (ENNReal.rpow_le_one h hm)
  · refine le_add_left ?_
    rw [← ENNReal.rpow_natCast]
    exact ENNReal.rpow_le_rpow_of_exponent_le h hmn

lemma iSup₂_rpow {ι : Type*} (s : Set ι) (f : ι → ℝ≥0∞) {m : ℝ} (hm : 0 < m) :
    ⨆ i ∈ s, f i ^ m = (⨆ i ∈ s, f i) ^ m := by
  exact (((ENNReal.orderIsoRpow m hm).map_iSup fun i => ⨆ _ : i ∈ s, f i).trans
    (iSup_congr fun i => (ENNReal.orderIsoRpow m hm).map_iSup _)).symm

/-- **The first supremum of (1.8)**, with `η = 0` included, is the `m`-th power of the supremum over `η > 0`. -/
lemma sup_moment_eq {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {x : Site} {a b η0 m : ℝ} (hm : 0 < m) (hη0 : 0 < η0)
    {G0 : ℝ → Matrix (Fin M) (Fin M) ℂ} (hG0 : ∀ E ∈ Set.Icc a b, IsBoundaryBlock Φ E x x (G0 E))
    (hpos : ∀ E ∈ Set.Icc a b, ∀ η ∈ Set.Ioc (0 : ℝ) η0,
      (matImPart (latticeResolventBlock Φ (pt E η) x x)).PosDef)
    {S : ℝ≥0∞} (hS : S = ⨆ E ∈ Set.Icc a b, ⨆ η ∈ Set.Ioc (0 : ℝ) η0,
      ENNReal.ofReal (sizeOf' (latticeResolventBlock Φ (pt E η) x x))) (htop : S ≠ ⊤)
    {G : ℝ → ℝ → Matrix (Fin M) (Fin M) ℂ} (hGz : ∀ E, G E 0 = G0 E)
    (hGp : ∀ E η, η ≠ 0 → G E η = latticeResolventBlock Φ (pt E η) x x) :
    (⨆ E ∈ Set.Icc a b, ⨆ η ∈ Set.Icc 0 η0, ENNReal.ofReal (sizeOf' (G E η) ^ m)) = S ^ m := by
  have he : ∀ E η, ENNReal.ofReal (sizeOf' (G E η) ^ m) = ENNReal.ofReal (sizeOf' (G E η)) ^ m := fun E η =>
    (ENNReal.ofReal_rpow_of_nonneg (sizeOf'_nonneg _) hm.le).symm
  have h1 : (⨆ E ∈ Set.Icc a b, ⨆ η ∈ Set.Icc 0 η0, ENNReal.ofReal (sizeOf' (G E η))) = S := by
    have hle : ∀ E ∈ Set.Icc a b, ∀ η ∈ Set.Ioc (0 : ℝ) η0,
        ENNReal.ofReal (sizeOf' (latticeResolventBlock Φ (pt E η) x x)) ≤ S := fun E hE η hη =>
      hS ▸ le_iSup₂_of_le E hE (le_iSup₂ (f := fun η _ =>
        ENNReal.ofReal (sizeOf' (latticeResolventBlock Φ (pt E η) x x))) η hη)
    refine le_antisymm (iSup₂_le fun E hE => iSup₂_le fun η hη => ?_) ?_
    · rcases hη.1.eq_or_lt with h0 | h0
      · rw [← h0, hGz]
        exact size_boundary_le hη0 (hG0 E hE) htop (hle E hE) (hpos E hE)
      · rw [hGp E η h0.ne']
        exact hle E hE η ⟨h0, hη.2⟩
    · rw [hS]
      refine iSup₂_mono fun E hE => iSup₂_le fun η hη => ?_
      rw [← hGp E η hη.1.ne']
      exact le_iSup₂_of_le η (Set.Ioc_subset_Icc_self hη) le_rfl
  simp only [he, iSup₂_rpow _ _ hm, h1]

/-- **Proposition 1.1**. -/
theorem proof : QD.PBoundary.Stmt → QD.PCut.Stmt → QD.PPositivity.Stmt → QD.BoundaryAsClaim.Stmt →
    QD.BrownianFamilyExists.Stmt → QD.Moments.Stmt := by
  intro _ hPC hPos hBA hBM cstar hc0 hc12 a b ha hab hb
  have ha0 : -2 < (a - 2) / 2 := by linarith only [ha]
  have haa : (a - 2) / 2 < a := by linarith only [ha]
  have hbb : b < (b + 2) / 2 := by linarith only [hb]
  have hb0 : (b + 2) / 2 < 2 := by linarith only [hb]
  obtain ⟨ν1, γ1, hν1, hγ1, Cemp1, qS1, m1, hP⟩ :=
    hPos cstar hc0 hc12 _ a b _ ha0 haa hab hbb hb0
  obtain ⟨ν2, γ2, hν2, hγ2, Cemp2, qS2, m2, hA⟩ := hBA cstar hc0 hc12 a b ha hab hb
  obtain ⟨p, hp, h1, h2, h3, h4, h5, h6, Cemp, h7, h8, h9, h10⟩ := QD.Lib.ParamsExist.exists_admissible
    (min ν1 ν2) (min γ1 γ2) (lt_min hν1 hν2) (lt_min hγ1 hγ2) (fun u v w => max (Cemp1 u v w) (Cemp2 u v w))
    (fun t => max (qS1 t) (qS2 t)) (fun t => max (m1 t) (m2 t))
  obtain ⟨-, C₂, hmom⟩ := hP p hp h1 h2 h3 h4 (h5.trans (min_le_left _ _)) (h6.trans (min_le_left _ _)) Cemp
    ((le_max_left _ _).trans h7) ((le_max_left _ _).trans h8) h9 ((le_max_left _ _).trans h10)
  obtain ⟨Cb, MB, hbdy⟩ := hA p hp h1 h2 h3 h4 (h5.trans (min_le_right _ _)) (h6.trans (min_le_right _ _)) Cemp
    ((le_max_right _ _).trans h7) ((le_max_right _ _).trans h8) h9 ((le_max_right _ _).trans h10)
  refine ⟨C₂, fun m hm => ?_⟩
  have hm0 : 0 < m := one_pos.trans_le hm
  set n : ℕ := ⌈m⌉₊ with hn
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hm0).ne'
  have hmn : m ≤ n := Nat.le_ceil m
  obtain ⟨M₁, Cm, hmomM⟩ := hmom n hn1
  refine ⟨(max (max M₁ MB) 1 : ℕ), 1 + max Cm 0, fun M hM μc R hμ Ω _ P _ c H hmap hH => ?_⟩
  have hM' : max (max M₁ MB) 1 ≤ M := by exact_mod_cast hM
  have hM₁ : M₁ ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM')
  have hMB : MB ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM')
  have hM1 : 1 ≤ M := (le_max_right _ _).trans hM'
  have : IsProbabilityMeasure μc := hμ.1
  have : IsProbabilityMeasure (P.map c) := hmap.symm ▸ hμ.1
  have hell : ∀ᵐ cf ∂(P.map c), (∀ x j, cstar ≤ cf x j) ∧ ∀ x, cf.degree x ≤ 1 / 2 := hmap.symm ▸ hμ.2.2.2.2.2.2
  -- the height and the dense sets
  set η0 : ℝ := Real.exp (-(12 * (M : ℝ) ^ (0.9 : ℝ))) with hη0
  have hη00 : 0 < η0 := Real.exp_pos _
  have hη01 : η0 ≤ 1 := by
    rw [hη0, Real.exp_le_one_iff, neg_nonpos]
    positivity
  obtain ⟨t, htc, hts, htd⟩ := TopologicalSpace.exists_countable_dense_subset (Set.Icc a b ×ˢ Set.Ioc (0 : ℝ) η0)
  obtain ⟨t3, ht3c, ht3s, ht3d⟩ := TopologicalSpace.exists_countable_dense_subset (triples a b)
  obtain ⟨t1, ht1c, ht1s, ht1d⟩ := TopologicalSpace.exists_countable_dense_subset (Set.Icc a b)
  have htpos : ∀ q ∈ t, 0 < q.2 := fun q hq => (hts hq).2.1
  -- the good set
  set S : Set (Mat M) := {h | QD.Lib.ResolventLimit.Good h} ∩ ⋂ x : Site, {h | CauchyOn t3 x h} with hSdef
  have hSm : MeasurableSet S := measurableSet_good.inter (MeasurableSet.iInter fun x =>
    measurableSet_cauchyOn ht3c (fun q hq => ⟨(ht3s hq).2.1.1, (ht3s hq).2.2.1⟩) x)
  have hSg : ∀ h ∈ S, QD.Lib.ResolventLimit.Good h := fun h hh => hh.1
  have hSc : ∀ h ∈ S, ∀ x, CauchyOn t3 x h := fun h hh x => Set.mem_iInter.1 hh.2 x
  have hbd : ∀ h ∈ S, ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp h).closure Φ → ∀ x : Site,
      ∃ Bf : ℝ → Matrix (Fin M) (Fin M) ℂ, ContinuousOn Bf (Set.Icc a b) ∧
        (∀ E ∈ Set.Icc a b, IsBoundaryBlock Φ E x x (Bf E)) ∧ ∀ E ∈ Set.Icc a b, bdry S x E h = Bf E := by
    intro h hh Φ hΦ x
    obtain ⟨Bf, hBc, hU⟩ := tendstoUniformlyOn_of_cauchyOn (hSg h hh) hΦ ht3s ht3d (hSc h hh x)
    have hB : ∀ E ∈ Set.Icc a b, IsBoundaryBlock Φ E x x (Bf E) := fun E hE => hU.tendsto_at hE
    exact ⟨Bf, hBc, hB, fun E hE => tendsto_bdry hh (hSg h hh) hΦ (hB E hE)⟩
  have hres : ∀ x : Site, ∀ E ∈ Set.Icc a b, ∀ h ∈ S, ∀ o o' : Fin M,
      ∃ L, Tendsto (fun k => res (pt E (ht k)) (x, o) (x, o') h) atTop (𝓝 L) := by
    intro x E hE h hh o o'
    obtain ⟨Φ, hΦ⟩ := (hSg h hh).exists_calculus
    obtain ⟨Bf, -, hB, -⟩ := hbd h hh Φ hΦ x
    have h1 : Tendsto (fun k => latticeResolventBlock Φ (pt E (ht k)) x x) atTop (𝓝 (Bf E)) :=
      (hB E hE).comp tendsto_ht
    refine ⟨Bf E o o', (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h1 o) o').congr fun k => ?_⟩
    rw [← resBlock_eq (hSg h hh) hΦ ((pt_im _ _).trans_ne (ht_pos k).ne')]
    rfl
  -- the Brownian realization
  obtain ⟨Ω', mΩ', P', ℱ, W, -, hW, -⟩ :=
    hBM (LatticeDirection M) Unit (Measure.dirac ()) inferInstance
  have : IsProbabilityMeasure P' := hW.1
  have hWm : ∀ ι t, Measurable (W ι t) := fun ι t => (hW.2.2.2.1 ι t).mono (ℱ.le t) le_rfl
  have hreal : ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
      (∀ᵐ h ∂(hamLaw M cf), h ∈ S) ∧
      (∀ x : Site, ∫⁻ h, supSize t x h ^ n ∂(hamLaw M cf) ≤ ENNReal.ofReal Cm) ∧
      ∀ x : Site, ∫⁻ h, supTrace S t1 x h ∂(hamLaw M cf) ≤ ENNReal.ofReal (C₂ * (M : ℝ) ^ (-0.46 : ℝ)) := by
    intro cf hcf hdeg
    set H' : Ω' → Mat M := fun ω => latticeBM cf W 1 ω with hH'
    have hlaw : hamLaw M cf = P'.map H' := hamLaw_eq_map_latticeBM hW cf
    have hH'm : Measurable H' := by
      have e : H' = QD.Lib.LatticeNoise.noiseMatrix cf ∘ fun ω ι => W ι 1 ω := rfl
      rw [e]
      exact (QD.Lib.LatticeNoise.measurable_noiseMatrix_right cf).comp (Measurable.of_eval fun ι => hWm ι 1)
    obtain ⟨C, cc, -, -, CD, hPC⟩ := hPC
    have hsa := (hPC cstar hc0 hc12 cf hcf hdeg M hM1 Ω' mΩ' P' ℱ W hW).2.1
    have hS' : ∀ᵐ ω ∂P', H' ω ∈ S := by
      filter_upwards [hsa, hbdy M hMB cf hcf hdeg Ω' mΩ' P' ℱ W hW] with ω hω hbω
      have g : QD.Lib.ResolventLimit.Good (H' ω) := good_of_growth
        (fun u v => QD.Lib.LatticeSelfAdjoint.latticeBM_herm cf W 1 ω u v)
        (fun u v huv => QD.Lib.LatticeSupport.latticeBM_eq_zero_of_notMem_starSites cf W 1 ω huv) hω.2
      refine ⟨g, Set.mem_iInter.2 fun x => ?_⟩
      obtain ⟨Φ, hΦ⟩ := g.exists_calculus
      obtain ⟨Bf, -, hU⟩ := (hbω Φ hΦ).1 x x
      exact cauchyOn_of_tendstoUniformlyOn g hΦ ht3s hU
    have hex : ∀ ω, ∃ Ψ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M,
        H' ω ∈ S → IsBorelCalculus (hamOp (H' ω)).closure Ψ := by
      intro ω
      by_cases k : H' ω ∈ S
      · obtain ⟨Ψ, hΨ⟩ := (hSg _ k).exists_calculus
        exact ⟨Ψ, fun _ => hΨ⟩
      · exact ⟨fun _ => 0, fun c => absurd c k⟩
    choose Φ' hΦ' using hex
    have hΦae : ∀ᵐ ω ∂P', IsBorelCalculus (hamOp (latticeBM cf W 1 ω)).closure (Φ' ω) := by
      filter_upwards [hS'] with ω hω
      exact hΦ' ω hω
    have hpos := hmomM M hM₁ cf hcf hdeg Ω' mΩ' P' ℱ W hW Φ' hΦae
    refine ⟨?_, fun x => ?_, fun x => ?_⟩
    · rw [hlaw]
      exact (ae_map_iff hH'm.aemeasurable hSm).2 hS'
    · have hm' := measurable_supSize (M := M) htc htpos x
      rw [hlaw, lintegral_map (hm'.pow_const _) hH'm]
      refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hpos x).1.2
      filter_upwards [hS'] with ω hω
      rw [supSize_eq (hSg _ hω) (hΦ' ω hω) x ha.le hb.le hη01 hts htd]
      rfl
    · have hm' := measurable_supTrace hSm ht1c x fun E hE => hres x E (ht1s hE)
      have hBf : ∀ᵐ ω ∂P', ∀ E ∈ Set.Icc a b, IsBoundaryBlock (Φ' ω) E x x (bdry S x E (H' ω)) := by
        filter_upwards [hS'] with ω hω E hE
        obtain ⟨Bf, -, hB, he⟩ := hbd _ hω (Φ' ω) (hΦ' ω hω) x
        rw [he E hE]
        exact hB E hE
      rw [hlaw, lintegral_map hm' hH'm]
      refine le_trans (le_of_eq (lintegral_congr_ae ?_)) ((hpos x).2 (fun ω E => bdry S x E (H' ω)) hBf).2
      filter_upwards [hS'] with ω hω
      obtain ⟨Bf, hBc, -, he⟩ := hbd _ hω (Φ' ω) (hΦ' ω hω) x
      exact supTrace_eq ht1s ht1d (hBc.congr he) fun _ _ => rfl
  -- the mixture over the law of `c`
  have hSae : ∀ᵐ w ∂P, H w ∈ S := ae_mem_of_mixture hH hSm (hell.mono fun cf k => (hreal cf k.1 k.2).1)
  refine ⟨?_, fun Φ hΦ => ⟨?_, fun G0 hG0 => ?_⟩⟩
  · filter_upwards [hSae] with w hw
    exact ⟨(hSg _ hw).finite_column, (hSg _ hw).exists_calculus⟩
  · filter_upwards [hSae, hΦ] with w hw hΦw x E hE
    obtain ⟨Bf, -, hB, -⟩ := hbd _ hw (Φ w) hΦw x
    exact ⟨Bf E, hB E hE⟩
  intro 𝒢 h x
  have hm' := measurable_supSize (M := M) htc htpos x
  have hint : ∫⁻ w, supSize t x (H w) ^ n ∂P ≤ ENNReal.ofReal Cm :=
    lintegral_le_of_mixture hH (hm'.pow_const _) (hell.mono fun cf k => (hreal cf k.1 k.2).2.1 x)
  have hfin : ∀ᵐ w ∂P, supSize t x (H w) ≠ ⊤ := by
    have h1 := ae_lt_top' (f := fun w => supSize t x (H w) ^ n) ((hm'.comp hH.2.1).pow_const _).aemeasurable
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hint)
    filter_upwards [h1] with w hw k
    rw [k, ENNReal.top_pow (Nat.one_le_iff_ne_zero.1 hn1)] at hw
    exact lt_irrefl _ hw
  have hF : (fun w => ⨆ E ∈ Set.Icc a b, ⨆ η ∈ Set.Icc 0 h,
      ENNReal.ofReal ((matOpNorm (𝒢 w x E η) + matOpNorm (matImPart (𝒢 w x E η))⁻¹) ^ m))
      =ᵐ[P] fun w => supSize t x (H w) ^ m := by
    filter_upwards [hSae, hΦ, hG0, hfin] with w hw hΦw hG0w hfinw
    have hE2 : ∀ E ∈ Set.Icc a b, |E| ≤ 2 := fun E hE =>
      abs_le.2 ⟨by linarith only [ha, hE.1], by linarith only [hb, hE.2]⟩
    exact sup_moment_eq (Φ := Φ w) (G0 := G0 w x) (G := 𝒢 w x) hm0 hη00 (hG0w x)
      (fun E hE η hη => posDef_block (hSg _ hw) hΦw x (hE2 E hE) hη.1 (hη.2.trans hη01))
      (supSize_eq (hSg _ hw) hΦw x ha.le hb.le hη01 hts htd) hfinw (fun E => ite_eq_left rfl)
      (fun E η k => ite_eq_right k)
  have hF₂ : (fun w => ⨆ E ∈ Set.Icc a b, ENNReal.ofReal ‖(M : ℂ)⁻¹ * (G0 w x E).trace - mscBoundary E‖)
      =ᵐ[P] fun w => supTrace S t1 x (H w) := by
    filter_upwards [hSae, hΦ, hG0] with w hw hΦw hG0w
    obtain ⟨Bf, hBc, -, he⟩ := hbd _ hw (Φ w) hΦw x
    have e : ∀ E ∈ Set.Icc a b, bdry S x E (H w) = G0 w x E := fun E hE =>
      tendsto_bdry hw (hSg _ hw) hΦw (hG0w x E hE)
    exact (supTrace_eq ht1s ht1d (hBc.congr fun E hE => (e E hE).symm.trans (he E hE)) e).symm
  have hm2 := measurable_supTrace hSm ht1c x fun E hE => hres x E (ht1s hE)
  refine ⟨⟨((hm'.comp hH.2.1).pow_const _).aemeasurable.congr hF.symm, ?_⟩,
    (hm2.comp hH.2.1).aemeasurable.congr hF₂.symm, ?_⟩
  · rw [lintegral_congr_ae hF]
    refine (lintegral_mono fun w => rpow_le_one_add_pow _ hm0.le hmn).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      ENNReal.ofReal_add zero_le_one (le_max_right _ _), ENNReal.ofReal_one]
    exact add_le_add le_rfl (hint.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  · rw [lintegral_congr_ae hF₂]
    exact lintegral_le_of_mixture hH hm2 (hell.mono fun cf k => (hreal cf k.1 k.2).2.2 x)

end QD.Moments
