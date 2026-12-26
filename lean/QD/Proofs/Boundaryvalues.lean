module

public import QD.Statements.P1.Boundaryvalues
public import QD.Statements.M10.M10Density
public import QD.Statements.M10.PBoundary
public import QD.Statements.M10.PCut
public import QD.Statements.M10.PPositivity
public import QD.Statements.M10.BoundaryAsClaim
public import QD.Statements.Exist.ExistHamLaw
public import QD.Statements.Background.BrownianFamilyExists
public import UnboundedSpectral.Statements.EssSelfAdjointCriterion
public import QD.Proofs.Boundaryvalues.Tset
public import QD.Proofs.Boundaryvalues.Density
public import QD.Proofs.Boundaryvalues.Sites
public import QD.Lib.ParamsExist
public import QD.Lib.AnnealedTransfer

/-!
# Proof of Proposition 3.4 (Boundary values)

Map of the paper's proof onto the inputs' statements, QD.Lib and Mathlib.

* Thresholds: `I = [a, b]`; the outer interval `I' = [(a-2)/2, (b+2)/2]` for Proposition 15.3; the structural parameters from
  `QD.Lib.ParamsExist.exists_admissible` (caps of Proposition 15.3 and `BoundaryAsClaim` combined); `M₀` the maximum of the thresholds of
  Proposition 15.3, `BoundaryAsClaim` and `1` (Proposition 15.1). "one fixed summable choice" is built into the inputs.
* The good set: a Borel set `T` of matrices (`Boundaryvalues/GoodSet.lean`) on which every clause of `Good` holds
  deterministically:
  - `QD.Lib.ResolventLimit.Good` (Hermitian, star support, log growth; measurable): finite columns, (i) essential self-adjointness
    and existence of a calculus (`Good.finite_column`, `Good.essentiallySelfAdjoint`, `Good.exists_calculus`).
  - `QD.Lib.GoodHamSet.cauchySet` for every pair of orbitals: (ii) uniform limits `G0 = bv` with continuity
    (`tendstoUniformlyOn_bv`, input `UnboundedSpectral.SelfAdjointResolvent`), and they are the boundary blocks of every calculus.
  - (ii) the density: deterministic on that set: `UnboundedSpectral.BorelCalculusMeasures` (spectral measure of the calculus is a spectral
    measure, `⟪ψ, Φ f ψ⟫ = ∫ f dμ`) turns `π⁻¹ Im⟪ψ, G(E+iη)ψ⟫` into the Stieltjes transform; the finite sum over the support of `ψ`
    converges uniformly on `I`; `UnboundedSpectral.StieltjesInversion` gives `0 ≤` and the density (`Boundaryvalues/Density.lean`).
  - (iii) positivity: `[Im G](E+i0)` on `S` is PSD for every `E` (`QD.Lib.BoundaryPositive`), so PosDef iff `det ≠ 0`
    (`Matrix.PosSemidef.posDef_iff_det_ne_zero`); on `I` compact and `E ↦ det` continuous this is `∃ n, |det| ≥ 1/(n+1)` on a
    countable dense subset: a Borel condition (bv measurable as a limit along `q = 1/(k+1)`).
* Almost surely for the Brownian realization `latticeBM cf W 1` (`Boundaryvalues/Brownian.lean`):
  - `Good`: Proposition 15.1 (a.s. clause, log growth) with `QD.Lib.ResolventLimit.good_of_growth` (proof of Proposition 3.4 "(i) is in
    Proposition 15.1").
  - Cauchy sets: `BoundaryAsClaim` (uniform limits on `I` for every calculus; "(ii) holds on the probability-one event in the proof
    of Proposition 15.2").
  - (iii): Proposition 15.3 first clause (`k = 1`, every site) and second clause on `⌊J^10⌋` sites of a grid of spacing `⌈J^100⌉` on a
    coordinate axis in `𝒜_J(0)` for one large `j` (`QD.Lib.LagPowers.tendsto_lengthJ`), compressed to `k` of them
    (`Matrix.PosDef.submatrix`).
* Transfer: `BrownianFamilyExists` gives a space; `hamLaw M c = P.map (latticeBM c W 1)`
  (`QD.Lib.ResolventLimit.hamLaw_eq_map_latticeBM`), so `hamLaw M c Tᶜ = 0`; deterministic form by `P.map H = hamLaw M c`; random
  form by `QD.Lib.ResolventLimit.ae_mem_of_mixture` ("integrating over the law of `c`").
* Not needed: `UnboundedSpectral.BorelCalculusAlgebra` (only linearity of `Φ f` is used).
* Unused inputs: Lemma 15.6 (its density holds on an event that is not a Borel set of matrices; the density is
  derived deterministically from the uniform limits instead), Proposition 15.2, `ExistHamLaw`, `UnboundedSpectral.EssSelfAdjointCriterion`.
-/

public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped NNReal ComplexOrder

namespace QD.Boundaryvalues

open QD.Lib.ResolventLimit QD.Lib.GoodHamSet

/-- **Proposition 3.4**. -/
theorem proof : QD.M10Density.Stmt → QD.PBoundary.Stmt → QD.PCut.Stmt → QD.PPositivity.Stmt →
    QD.BoundaryAsClaim.Stmt → QD.ExistHamLaw.Stmt → QD.BrownianFamilyExists.Stmt →
    UnboundedSpectral.BorelCalculusMeasures.Stmt → UnboundedSpectral.EssSelfAdjointCriterion.Stmt →
    UnboundedSpectral.SelfAdjointResolvent.Stmt → UnboundedSpectral.StieltjesInversion.Stmt → QD.Boundaryvalues.Stmt := by
  intro _ _ hPC hPos hBA _ hBM hBCM _ hSA hSI cstar hc0 hc12 a b ha hab hb
  have ha0 : -2 < (a - 2) / 2 := by linarith only [ha]
  have haa : (a - 2) / 2 < a := by linarith only [ha]
  have hbb : b < (b + 2) / 2 := by linarith only [hb]
  have hb0 : (b + 2) / 2 < 2 := by linarith only [hb]
  -- the structural parameters
  obtain ⟨ν1, γ1, hν1, hγ1, Cemp1, qS1, m1, hP⟩ := hPos cstar hc0 hc12 _ a b _ ha0 haa hab hbb hb0
  obtain ⟨ν2, γ2, hν2, hγ2, Cemp2, qS2, m2, hA⟩ := hBA cstar hc0 hc12 a b ha hab hb
  obtain ⟨p, hp, h1, h2, h3, h4, h5, h6, Cemp, h7, h8, h9, h10⟩ := QD.Lib.ParamsExist.exists_admissible
    (min ν1 ν2) (min γ1 γ2) (lt_min hν1 hν2) (lt_min hγ1 hγ2) (fun u v w => max (Cemp1 u v w) (Cemp2 u v w))
    (fun t => max (qS1 t) (qS2 t)) (fun t => max (m1 t) (m2 t))
  obtain ⟨⟨MP, hpos⟩, -⟩ := hP p hp h1 h2 h3 h4 (h5.trans (min_le_left _ _)) (h6.trans (min_le_left _ _)) Cemp
    ((le_max_left _ _).trans h7) ((le_max_left _ _).trans h8) h9 ((le_max_left _ _).trans h10)
  obtain ⟨Cb, MB, hbdy⟩ := hA p hp h1 h2 h3 h4 (h5.trans (min_le_right _ _)) (h6.trans (min_le_right _ _)) Cemp
    ((le_max_right _ _).trans h7) ((le_max_right _ _).trans h8) h9 ((le_max_right _ _).trans h10)
  obtain ⟨C, cc, -, -, CD, hPCs⟩ := hPC
  have hB : 1 < p.B := by
    obtain ⟨-, -, -, hb3, -, -, -, -, -, -, -, -, hBm, -⟩ := hp
    have := (le_max_left _ _).trans (le_max_right _ _) |>.trans_lt hBm
    linarith
  -- the countable dense sets
  obtain ⟨t, ht⟩ := exists_cauchyGrid a b
  obtain ⟨D, hDc, hDs, hDd⟩ := TopologicalSpace.exists_countable_dense_subset (Set.Icc a b)
  refine ⟨((max (max MP MB) 1 : ℕ) : ℝ), fun M hM => ?_⟩
  have hM' : max (max MP MB) 1 ≤ M := by exact_mod_cast hM
  have hMP : MP ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM')
  have hMB : MB ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM')
  have hM1 : 1 ≤ M := (le_max_right _ _).trans hM'
  intro Good
  have hTm : MeasurableSet (Tset (M := M) t D) := measurableSet_Tset hSA ht hDc hDs
  -- every matrix of the good set has the conclusions
  have hTG : ∀ h ∈ Tset (M := M) t D, Good h := by
    intro h hh
    obtain ⟨hc, hx, hk⟩ := hh
    refine ⟨hc.1.finite_column, hc.1.essentiallySelfAdjoint, hc.1.exists_calculus, fun Φ hΦ =>
      ⟨bvBlock h, fun x y => tendsto_block hSA ht hc hΦ x y,
        fun ψ hψ μ hμ => density hBCM hSI hΦ (tendsto_block_entry hSA ht hc hΦ) hψ hμ, fun k => ?_,
        fun x E hE => posDef_of_mem_posSet hSA ht hc hDs hDd (Set.mem_iInter.1 hx x) E hE⟩⟩
    obtain ⟨S, hS, hm⟩ := Set.mem_iUnion₂.1 (Set.mem_iInter.1 hk k)
    exact ⟨S, hS, posDef_of_mem_posSet hSA ht hc hDs hDd hm⟩
  -- the Brownian realization of the law (H) given a field
  obtain ⟨Ω', mΩ', P', ℱ, W, -, hW, -⟩ := hBM (LatticeDirection M) Unit (Measure.dirac ()) inferInstance
  have hWm : ∀ ι s, Measurable (W ι s) := fun ι s => (hW.2.2.2.1 ι s).mono (ℱ.le s) le_rfl
  have hreal : ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
      ∀ᵐ h ∂(hamLaw M cf), h ∈ Tset t D := by
    intro cf hcf hdeg
    rw [hamLaw_eq_map_latticeBM hW cf]
    refine (ae_map_iff (QD.Lib.AnnealedTransfer.measurable_latticeBM_section hWm 1 cf).aemeasurable hTm).2 ?_
    filter_upwards [(hPCs cstar hc0 hc12 cf hcf hdeg M hM1 Ω' mΩ' P' ℱ W hW).2.1,
      hbdy M hMB cf hcf hdeg Ω' mΩ' P' ℱ W hW, hpos M hMP cf hcf hdeg Ω' mΩ' P' ℱ W hW] with ω hω hbω hpω
    have g : QD.Lib.ResolventLimit.Good (latticeBM cf W 1 ω) := good_of_growth
      (fun u v => QD.Lib.LatticeSelfAdjoint.latticeBM_herm cf W 1 ω u v)
      (fun u v huv => QD.Lib.LatticeSupport.latticeBM_eq_zero_of_notMem_starSites cf W 1 ω huv) hω.2
    refine mem_Tset hSA ht hab hDs g (fun Φ hΦ x y => ?_)
      (fun Φ hΦ x E hE Bxx hBxx => ((hpω Φ hΦ).1 x E hE).2 Bxx hBxx)
      (fun Φ hΦ k => exists_sites_posDef hB hM1 (hpω Φ hΦ).2 k)
    obtain ⟨Bf, -, hU⟩ := (hbω Φ hΦ).1 x y
    exact ⟨Bf, hU⟩
  refine ⟨fun c hc hdeg Ω _ P _ H hH hmap => ?_, fun μc R hμ Ω _ P _ cf H hmap hcH => ?_⟩
  · have h0 := hreal c hc hdeg
    rw [← hmap] at h0
    filter_upwards [ae_of_ae_map hH.aemeasurable h0] with w hw
    exact hTG _ hw
  · have hell : ∀ᵐ c ∂(P.map cf), (∀ x j, cstar ≤ c x j) ∧ ∀ x, c.degree x ≤ 1 / 2 :=
      hmap.symm ▸ hμ.2.2.2.2.2.2
    filter_upwards [ae_mem_of_mixture hcH hTm (hell.mono fun c k => hreal c k.1 k.2)] with w hw
    exact hTG _ hw

end QD.Boundaryvalues
