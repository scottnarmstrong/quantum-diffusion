module

public import QD.Statements.M14.Shellbounds
public import QD.Statements.M10.M10Density
public import QD.Statements.M14.M14Elimination
public import QD.Statements.M14.M14Exterior
public import QD.Statements.M14.M14Hopping
public import QD.Statements.M14.M14Transfer
public import QD.Statements.M10.PBoundary
public import QD.Statements.M10.PCut
public import QD.Statements.M9.Induction
public import QD.Statements.M10.BoundaryAsClaim
public import UnboundedSpectral.Statements.SelfAdjointResolvent
public import UnboundedSpectral.Statements.StoneFormula
public import QD.Proofs.Shellbounds.Entering
public import QD.Proofs.Shellbounds.Assembly
public import QD.Lib.BrownianExists
public import QD.Lib.GoodAe
public import QD.Lib.LatticeNoise
public import QD.Lib.ShellSetting
public import QD.Lib.CubeCentred
public import QD.Lib.BallCount

/-!
# Proof of Proposition 19.4  

The law of `H` is `hamLaw`, so `P {¬ …} ≤ P (H ∉ G) = hamLaw Gᶜ` for the Borel good set `G` of `QD.Shellbounds.goodSet`, and
`hamLaw Gᶜ` is computed in a Brownian realization (`QD.Lib.BrownianExists`). There `H = H(1)` lies in `G` outside the union of
the failure events of Proposition 15.1 on the coupled cube `Λ` of side `n = ⌈L^{800}⌉` (confidence `D`), of Proposition 15.2
at the sources
`x ∈ 𝖢⁺` (confidence `D`, run on `I''`), and of Lemma 19.9 at the mesh energies of spacing `L^{-30}` in `I'`
(confidence `D + 30`, `η = L^{-12}`), up to the null sets of `QD.Lib.GoodAe` and of Proposition 3.4 on `I''`. On `G`
the shell bounds hold with `K = L^{1/50}` (`QD.Shellbounds.shellBounds_of_mem`) once the numerical inequalities of
`QD.Shellbounds.NumFacts` hold, which is the case for `M ≥ M₀`.

The exponents: `ν₅ = min(ν₅max, 1/100)`, `ν_e = νe₀`, `C_pr = C_pr₀`; the prefix of Theorem 3.3 is merged (minima of
`ν₀max`, `γ₂max`; maxima of `C_emp₀`, `q_*₀`, `m₀`) over Lemma 19.9, Proposition 15.2 and Proposition 3.4.
Inputs not used: `M10Density`, `M14Elimination`, `M14Exterior`, `M14Hopping`, `Induction` (they enter through
Lemma 19.9).
-/

@[expose] public section

open MeasureTheory Filter Topology QD.Lib.GoodHamSet QD.Lib.ResolventLimit QD.Lib.L1Shells UnboundedSpectral
open scoped Matrix NNReal ENNReal ComplexOrder

namespace QD.Shellbounds

theorem proof : QD.M10Density.Stmt → QD.M14Elimination.Stmt → QD.M14Exterior.Stmt → QD.M14Hopping.Stmt →
    QD.M14Transfer.Stmt → QD.PBoundary.Stmt → QD.PCut.Stmt → QD.Induction.Stmt → QD.BoundaryAsClaim.Stmt →
    UnboundedSpectral.SelfAdjointResolvent.Stmt → UnboundedSpectral.StoneFormula.Stmt → QD.Shellbounds.Stmt := by
  intro _ _ _ _ hMT hPB hPCs _ hBA hSA hStone cstar hc0 hc1 a'' b'' ha'' hab'' hb''
  obtain ⟨Cpr₀, hT⟩ := hMT cstar hc0 hc1 a'' b'' ha'' hab'' hb''
  obtain ⟨ν₀T, γ₂T, hν₀T, hγ₂T, CempT, qT, mT, hT⟩ := hT Cpr₀ le_rfl
  obtain ⟨ν₀B, γ₂B, hν₀B, hγ₂B, CempB, qB, mB, hB⟩ := hPB cstar hc0 hc1 a'' ((a'' + b'') / 2) ((a'' + b'') / 2) b''
    ha'' (by linarith) le_rfl (by linarith) hb''
  obtain ⟨ν₀A, γ₂A, hν₀A, hγ₂A, CempA, qA, mA, hA⟩ := hBA cstar hc0 hc1 a'' b'' ha'' hab''.le hb''
  obtain ⟨Ccut, ccut, hCcut, hccut, CD, hPC⟩ := hPCs
  refine ⟨min ν₀T (min ν₀B ν₀A), min γ₂T (min γ₂B γ₂A), lt_min hν₀T (lt_min hν₀B hν₀A),
    lt_min hγ₂T (lt_min hγ₂B hγ₂A), fun x y z => max (CempT x y z) (max (CempB x y z) (CempA x y z)),
    fun C => max (qT C) (max (qB C) (qA C)), fun q => max (mT q) (max (mB q) (mA q)), ?_⟩
  intro p hp hqS hm hq0 hqM hν hγ Cemp hCemp hqs hqm hm0 l a' b' ha' hab' hb' D hD
  obtain ⟨ν₅max, hν₅max, hT⟩ := hT p hp hqS hm hq0 hqM (hν.trans (min_le_left _ _)) (hγ.trans (min_le_left _ _)) Cemp
    ((le_max_left _ _).trans hCemp) ((le_max_left _ _).trans hqs) hqm ((le_max_left _ _).trans hm0) l a' b' ha' hab' hb'
  set ν₅ := min ν₅max (1 / 100) with hν₅
  have hν₅0 : 0 < ν₅ := lt_min hν₅max (by norm_num)
  obtain ⟨νe₀, hνe₀, hT⟩ := hT ν₅ hν₅0 (min_le_left _ _)
  obtain ⟨Cl, _hCl, hT⟩ := hT νe₀ hνe₀ le_rfl
  obtain ⟨M₀T, CT, hT⟩ := hT (D + 30) (by linarith)
  obtain ⟨CB, _Ccut', _ccut', -, -, hB2⟩ := hB p hp hqS hm hq0 hqM (hν.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (hγ.trans ((min_le_right _ _).trans (min_le_left _ _))) Cemp
    (((le_max_left _ _).trans (le_max_right _ _)).trans hCemp) (((le_max_left _ _).trans (le_max_right _ _)).trans hqs)
    hqm (((le_max_left _ _).trans (le_max_right _ _)).trans hm0)
  obtain ⟨M₀B, CDB, _Cb, hB3⟩ := hB2 D hD
  obtain ⟨_CA, M₀A, hA2⟩ := hA p hp hqS hm hq0 hqM (hν.trans ((min_le_right _ _).trans (min_le_right _ _)))
    (hγ.trans ((min_le_right _ _).trans (min_le_right _ _))) Cemp
    (((le_max_right _ _).trans (le_max_right _ _)).trans hCemp) (((le_max_right _ _).trans (le_max_right _ _)).trans hqs)
    hqm (((le_max_right _ _).trans (le_max_right _ _)).trans hm0)
  -- the constants and the threshold
  have hB1 : 1 ≤ p.B := by
    obtain ⟨-, -, -, hb3, -, -, -, -, -, -, -, -, hBmax, -⟩ := hp
    have h1 : 1000 * p.b₃ < p.B := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hBmax
    linarith
  set κ : ℝ := (2 * ((l + 1 : ℕ) : ℝ) + 1) ^ 3 with hκdef
  have hκ : 0 ≤ κ := by positivity
  set CDa : ℝ := |CD D| + 1 with hCDa
  have hev := eventually_numFacts (κ := κ) (CDa := CDa) (Cl := Cl) (CB := CB) l hκ
    (by have := abs_nonneg (CD D); linarith) hCcut hccut hν₅0 (min_le_right _ _)
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 ((QD.Lib.LengthLarge.eventually_forall_lengthJ hB1 hev).and
    (QD.Lib.LengthLarge.eventually_natCast_le_lengthJ_rpow hB1 (show (0 : ℝ) < 1 / 1000 by norm_num)))
  refine ⟨max M₁ (max M₀T (max M₀B (max M₀A 1))), 1 + κ * |CDB| + (b' - a' + 2) * |CT|, ?_⟩
  intro M hM c hcs hdeg Ω mΩ P H hP hH hlaw i x₀ hi
  have hMT' : M₀T ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have hMB' : M₀B ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hM)
  have hMA' : M₀A ≤ M :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hM)
  have hM1 : 1 ≤ M :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hM)
  obtain ⟨hNum, hML⟩ := hM₁ M ((le_max_left _ _).trans hM)
  set L := lengthJ M p.B i with hL
  have hN := hNum i
  have hML' : (M : ℝ) ≤ L ^ (1 / 1000 : ℝ) := hML i
  have hL2 := hN.two_le
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have rp : ∀ a : ℝ, 0 < L ^ a := fun a => Real.rpow_pos_of_pos hL0 a
  have hcnn : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hcs x j)
  -- the geometry
  set Ps := shellBall x₀ (l + 1) with hPs
  set n := nOf L with hn
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ n := hL1.trans hN.le_n
    exact_mod_cast this
  obtain ⟨Λ, hΛ⟩ := QD.Lib.CubeCentred.exists_centred x₀ n
  obtain ⟨a₀, hΛeq, ha₀⟩ := hΛ
  have hnear : ∀ x ∈ Ps, ∀ x' ∈ QD.Lib.LatticeSelfAdjoint.near x, x' ∈ Λ := fun x hx x' hx' => by
    rw [hΛeq]
    exact (mem_cube_of_near ha₀ (abs_sub_le_of_mem_near hx hx') hN.side).1
  have hPΛ : ∀ x ∈ Ps, x ∈ Λ ∧ ∀ y : Site, y ∉ Λ → (n : ℝ) / 4 ≤ (supDist x y : ℝ) := fun x hx => by
    have hx' : ∀ i, |x i - x₀ i| ≤ ((l + 2 : ℕ) : ℤ) := fun i =>
      (abs_sub_le_of_mem_shellBall hx i).trans (by push_cast; omega)
    rw [hΛeq]
    exact mem_cube_of_near ha₀ hx' hN.side
  have hx₀ : x₀ ∈ Ps := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨fun i => by simp; omega, fun i => by simp; omega⟩, by
    simp [Site.norm1]; omega⟩
  -- the grids, the mesh and the good set
  obtain ⟨t, ht⟩ := exists_cauchyGrid a' b'
  obtain ⟨s, hs⟩ := exists_heightGrid a' b' (L ^ (-12 : ℝ))
  obtain ⟨mesh, hmc, hmI, hmcov⟩ := exists_mesh hab' (rp (-30 : ℝ))
  set ε₀ := eps0Of κ Cl Ccut ccut CDa L with hε₀
  set G := goodSet (M := M) x₀ l t s (L ^ (-12 : ℝ)) (|CB| * L ^ (-(1 / 4 : ℝ))) (bcOf CDa L) (L ^ (-ν₅) / 2)
    (L ^ (1 / 100 : ℝ)) (L ^ (-12 : ℝ)) (L ^ (-(1 / 100 : ℝ)) - (L ^ (1 / 100 : ℝ)) ^ 2 * ε₀) mesh with hG
  have hGm : MeasurableSet G := measurableSet_goodSet x₀ l ht (rp _) hs _ _ _ _ (rp _).ne' _ mesh
  have hcard : (Fintype.card (Ps × Fin M) : ℝ) ≤ κ * L ^ (1 / 1000 : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul]
    exact mul_le_mul (QD.Lib.BallCount.card_ball_le_cube x₀ (l + 1)) hML' (Nat.cast_nonneg _) hκ
  -- Step 1: the shell bounds on the good set
  have hstep1 : P {w | ¬ (IsShellSetting (H w) ∧
      (∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp (H w)).closure Φ) ∧
      ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp (H w)).closure Φ →
        ∃ Y : ℝ → Matrix (shellBall x₀ (l + 1) × Fin M) (shellBall x₀ (l + 1) × Fin M) ℂ,
          ShellBoundsWith (H w) Φ x₀ l (shellConst L) (Set.Icc a' b') Y ∧
          ∀ s ∈ Set.Icc a' b', IsImBoundaryMatrix Φ s (shellBall x₀ (l + 1)) (Y s))} ≤ P (H ⁻¹' Gᶜ) := by
    refine measure_mono fun w hw hGw => hw ?_
    have hGw' : H w ∈ G := hGw
    have g : QD.Lib.ResolventLimit.Good (H w) := hGw'.1.1.1.1.1
    refine ⟨QD.Lib.ShellSetting.isShellSetting_of_good g, g.exists_calculus, fun Φ hΦ => ?_⟩
    obtain ⟨hk3a, hk3b⟩ := hN.k3
    refine shellBounds_of_mem hSA hStone ht (rp _) hs (rp _) le_rfl hmcov
      (by unfold bcOf; have := Real.sqrt_nonneg (Real.log (nOf L)); positivity)
      (mul_nonneg (abs_nonneg _) (rp _).le) (rp _).le ?_ ?_ hN.k2 hk3a hk3b hN.k4 ?_ hGw' hΦ
    · have h1 := mul_le_mul_of_nonneg_right hcard (by
        have := rp (-(1 / 4 : ℝ)); have := rp (-30 : ℝ); have := rp (-12 : ℝ); have := abs_nonneg CB; positivity :
        (0 : ℝ) ≤ 2 * (|CB| * L ^ (-(1 / 4 : ℝ))) + L ^ (-30 : ℝ) * ((L ^ (-12 : ℝ))⁻¹ * (L ^ (-12 : ℝ))⁻¹))
      exact h1
    · have h1 := mul_le_mul_of_nonneg_right hcard (by
        unfold bcOf; have := Real.sqrt_nonneg (Real.log (nOf L)); positivity : (0 : ℝ) ≤ bcOf CDa L)
      exact h1.trans hN.k1
    · have := hN.k6
      linarith
  refine hstep1.trans ?_
  -- Step 2: the law
  obtain ⟨Ω', mΩ', P', ℱ, W, hW⟩ := QD.Lib.BrownianExists.exists_isBrownianFamily (LatticeDirection M)
  have hWm : Measurable fun ω => fun ι => W ι 1 ω :=
    Measurable.of_eval fun ι => (hW.2.2.2.1 ι 1).mono (ℱ.le 1) le_rfl
  have hm : Measurable fun ω => latticeBM c W 1 ω := by
    have e : (fun ω => latticeBM c W 1 ω) = QD.Lib.LatticeNoise.noiseMatrix c ∘ fun ω => fun ι => W ι 1 ω := by
      funext ω
      rfl
    rw [e]
    exact (QD.Lib.LatticeNoise.measurable_noiseMatrix_right c).comp hWm
  have hlaw' := QD.Lib.ResolventLimit.hamLaw_eq_map_latticeBM hW c
  rw [← Measure.map_apply hH hGm.compl, hlaw, hlaw', Measure.map_apply hm hGm.compl]
  have hgood : ∀ᵐ ω ∂P', QD.Lib.ResolventLimit.Good (latticeBM c W 1 ω) := by
    have h := QD.Lib.GoodAe.ae_good_hamLaw (M := M) ⟨Ccut, ccut, hCcut, hccut, CD, hPC⟩ hc0 hc1 hcs hdeg hM1
    rw [hlaw', ae_map_iff hm.aemeasurable QD.Lib.ResolventLimit.measurableSet_good] at h
    exact h
  have hBV := hA2 M hMA' c hcs hdeg Ω' mΩ' P' ℱ W hW
  have hcutP := (hPC cstar hc0 hc1 c hcs hdeg M hM1 Ω' mΩ' P' ℱ W hW).2.2 D hD n Λ hn1 ⟨a₀, hΛeq⟩
  have hbdP := fun x => hB3 M hMB' c hcs hdeg Ω' mΩ' P' ℱ W hW i x
  have htrP := fun E (hE : E ∈ mesh) => hT M hMT' c hcs hdeg Ω' mΩ' P' ℱ W hW i hi E (hmI E hE) x₀ Λ ⟨a₀, hΛeq, ha₀⟩
    E (L ^ (-12 : ℝ)) hN.eta.1 (by rw [sub_self, abs_zero, zero_add]; exact hN.eta.2)
  -- Step 3: the union bound
  refine (measure_le_of_cover Ps mesh (a0 := L ^ (-D)) (a1 := |CDB| * L ^ (-D)) (a2 := |CT| * L ^ (-(D + 30)))
    (hcutP.trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hL0 hN.le_n (by linarith))))
    (fun x _ => (hbdP x).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) (rp _).le)))
    (fun E hE => (htrP E hE).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) (rp _).le)))
    ?_).trans (total_le hL1 (QD.Lib.BallCount.card_ball_le_cube x₀ (l + 1)) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hmc)
  -- Step 4: outside the failure events, `H(1)` lies in the good set
  filter_upwards [hgood, hBV] with ω g hbv hω
  by_contra hcon
  push Not at hcon
  obtain ⟨hcutE, hbdE, htrE⟩ := hcon
  apply hω
  have hcutE' := hcutE
  have hbdE' := hbdE
  have htrE' := htrE
  obtain ⟨Φ, hΦ⟩ := g.exists_calculus
  have hagree := agreeOn_cube W ω hcnn hdeg hnear
  have hbn0 : 0 ≤ cutBound (CD D) n M := (norm_nonneg _).trans (hcutE'.1 x₀ x₀ (Or.inl (hPΛ x₀ hx₀).1))
  have hbn : cutBound (CD D) n M ≤ bcOf CDa L := cutBound_le hM1 hn1
  have he2 : 0 ≤ e2Of Ccut ccut CDa L := by
    unfold e2Of
    have := rp (-12 : ℝ)
    have : 0 < bcOf CDa L := by
      unfold bcOf
      have := Real.sqrt_nonneg (Real.log (nOf L))
      have := abs_nonneg (CD D)
      positivity
    positivity
  have hsub : Set.Icc a' b' ⊆ Set.Icc a'' b'' := Set.Icc_subset_Icc ha'.le hb'.le
  refine ⟨⟨⟨⟨⟨g, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact mem_cauchySet_of_blocks g hΦ hsub ht _ (hbv Φ hΦ).1
  · refine mem_heightSet_of_blocks g hΦ hsub (rp _) hs Ps fun x hx E hE y η hη hηle => ?_
    have h1 := ((((hbdE' x hx).2 Φ hΦ).2.1 E hE y).2.2.1 η hη hηle).2
    exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (rp _).le)
  · exact entryCond_of_blocks (fun x hx => (hPΛ x hx).1) hcutE'.1 hbn
  · obtain ⟨E₀, hE₀, -⟩ := hmcov a' ⟨le_rfl, hab'⟩
    obtain ⟨⟨g₀, hg₀⟩, hrest⟩ := htrE' E₀ hE₀
    exact hopCond_of_transfer hagree (hrest g₀ hg₀).2.2.2.1
  · intro E hE
    obtain ⟨⟨g₀, hg₀⟩, hrest⟩ := htrE' E hE
    obtain ⟨hU, hR, hpsd, -, hcomp, -⟩ := hrest g₀ hg₀
    refine meshCond_of_transfer g hΦ ⟨0, hM1⟩ hL1 hCcut hccut hbn0 hbn he2 hcard hagree (fun x hx => (hPΛ x hx).1)
      hU hR hpsd hcomp (fun b hb => ?_) hN.k5
    refine (hcutE'.2.2 Φ hΦ E (L ^ (-12 : ℝ)) ((n : ℝ) / 4) (rp _)
      (Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)) (by positivity) (basisVec b.1 b.2)
      (fun q hq => ?_)).1
    rw [eq_of_basisVec_ne_zero hq]
    exact hPΛ b.1 hb

end QD.Shellbounds
