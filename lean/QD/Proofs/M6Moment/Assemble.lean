module

public import QD.Proofs.M6Moment.FarRun
public import QD.Proofs.M6Moment.NearRun
public import QD.Proofs.M6Moment.Point
public import QD.Lib.BlockRunStop
public import QD.Lib.BlockRunPath

/-!
# Lemma 10.9: one block

Along the stopped path of `block_path`, the far run up to `min(σ, T_f)` and the near run up to `min(σ, T)` give two events whose
union contains, up to a null set, the event that `Y_s > C_mom f_s/2` at a time `s` up to which the trace field `gp` is the
solution with the stopping bounds: such an `s` is before `σ` (the path is good up to `s`), and `gp = gs` up to `s` by uniqueness
(`block_bound`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal Matrix.Norms.L2Operator

namespace QD.M6Moment

open QD.Lib.BlockRun

open QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **One block.** -/
theorem block_bound (hIto : QD.M2Ito.Stmt) (hItoF : QD.ItoFormula.Stmt) (hMax : QD.M6MaximumClaim.Stmt)
    {cstar a b' : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b') (hb' : b' < 2) {n : ℕ}
    (hΛ : IsCubeOfSide Λ n) (cd : Cond) (hcd : ∀ x j, cstar ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) (hM : 1 ≤ M)
    (D : Setup Λ M) (hDS : D.S = walkMatrix cd Λ) (hzre : D.z.re ∈ Set.Icc a b') (hη0 : 0 ≤ D.z.im)
    (hη1 : D.z.im ≤ 1) (hT1 : D.T ≤ 1) (hT : 0 < 1 - D.T + D.z.im) (hTη : D.z.im = 0 → D.T < 1) (hc : 0 < D.c)
    (K : Consts) (hCpr : 0 < K.Cpr) (hq : 40 ≤ K.q) (hCm : 0 < K.Cmom) (hCB : 0 < K.CB) (hCqB : 0 ≤ K.CqB)
    (hCop : 0 < K.Cop) (x y : Λ)
    (hclosed : IsClosed (D.good (goodF D K x y)))
    (hstart : ((0 : ℝ), (0 : CubeDirection Λ M → ℝ)) ∈ D.good (goodF D K x y))
    (huniq : ∀ t : ℝ, t ≤ D.T → ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H'.IsHermitian → ∀ g g' G G' J J',
      D.Base t H' g G J → D.Base t H' g' G' J' → g = g')
    (h0 : ∀ g G J, D.Base 0 0 g G J →
      normMoment (blockL x y (Matrix.of.symm G)) ≤ K.Cmom * profAt K.Cpr K.q D.z.im x.1 y.1 0 / 32)
    (hF1 : ∀ Z : Fin M → Fin M → ℂ, ∃ (L : (Fin M → Fin M → ℂ) →L[ℝ] ℝ) (Γ : Matrix (Fin M) (Fin M) ℂ),
      HasFDerivAt (QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8) L Z ∧
      (∀ Z', L Z' = (Γᴴ * Matrix.of Z').trace.re) ∧
      schattenNorm 1 Γ ≤ 2 * ((Matrix.of Z).rank : ℝ) ^ (1 / (2 * ((8 : ℕ) : ℝ))) *
        schattenNorm (2 * ((8 : ℕ) : ℝ)) (Matrix.of Z))
    {CS : ℝ} (hCS : 0 ≤ CS)
    (hF2 : ∀ (B : CubeDirection Λ M → Matrix (Fin M) (Fin M) ℂ) (Z : Fin M → Fin M → ℂ), Z ≠ 0 →
      ContDiffAt ℝ 2 (QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8) Z ∧
      (1 / 2 : ℝ) * ∑ i, fderiv ℝ (fderiv ℝ (QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8)) Z
          (B i : Fin M → Fin M → ℂ) (B i : Fin M → Fin M → ℂ) ≤
        CS * ((8 : ℕ) : ℝ) * max (schattenNorm ((8 : ℕ) : ℝ) (∑ i, (B i)ᴴ * B i))
          (schattenNorm ((8 : ℕ) : ℝ) (∑ i, B i * (B i)ᴴ)))
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) (hW' : IsBrownianFamily P ℱ.rightCont W)
    (h3 : ∀ (s₀ : ℝ≥0) (σ : Ω → WithTop ℝ≥0), IsStoppingTime ℱ.rightCont σ →
      ∀ (Z N DZ : ℝ≥0 → Ω → (Fin M → Fin M → ℂ)) (B : CubeDirection Λ M → ℝ≥0 → Ω → Matrix (Fin M) (Fin M) ℂ),
      IsStronglyProgressive ℱ.rightCont Z →
      IsItoIntegral P ℱ.rightCont (fun ι : CubeDirection Λ M => W ι.toLattice)
        (fun i t ω => (B i t ω : Fin M → Fin M → ℂ)) N →
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => DZ s.toNNReal ω) volume s₀ t) →
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ σ ω →
        Z t ω = Z s₀ ω + (N t ω - N s₀ ω) + timeIntegral (fun s => DZ s ω) s₀ t) →
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => CS * ((8 : ℕ) : ℝ) *
        max (schattenNorm ((8 : ℕ) : ℝ) (∑ i, (B i s.toNNReal ω)ᴴ * B i s.toNNReal ω))
          (schattenNorm ((8 : ℕ) : ℝ) (∑ i, B i s.toNNReal ω * (B i s.toNNReal ω)ᴴ))) volume s₀ t) ∧
      ∃ NF : ℝ≥0 → Ω → ℝ,
        IsItoIntegral P ℱ.rightCont (fun ι : CubeDirection Λ M => W ι.toLattice)
          (fun i s ω => {ω' | s₀ ≤ s ∧ (s : WithTop ℝ≥0) ≤ σ ω'}.indicator
            (fun ω' => fderiv ℝ (QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8) (Z s ω')
              (B i s ω' : Fin M → Fin M → ℂ)) ω) NF ∧
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ σ ω →
          IntervalIntegrable (fun s : ℝ => fderiv ℝ (QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8)
            (Z s.toNNReal ω) (DZ s.toNNReal ω)) volume s₀ t ∧
          QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8 (Z t ω) ≤
            QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8 (Z s₀ ω) + NF t ω +
            timeIntegral (fun s => fderiv ℝ (QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8) (Z s ω) (DZ s ω) +
              CS * ((8 : ℕ) : ℝ) * max (schattenNorm ((8 : ℕ) : ℝ) (∑ i, (B i s ω)ᴴ * B i s ω))
                (schattenNorm ((8 : ℕ) : ℝ) (∑ i, B i s ω * (B i s ω)ᴴ))) s₀ t)
    {K₀ K₁ : ℝ} (hK : ∀ r, |deriv (deriv trans) r| ≤ K₀) (hK₁ : ∀ r, |deriv trans r| ≤ K₁) (hK₁0 : 0 < K₁)
    {Tf : ℝ≥0} (hTf : (Tf : ℝ) = K.Tf) (hTfT : (Tf : ℝ) ≤ D.T)
    (hfar : ∀ s : ℝ, 0 ≤ s → s < Tf → ∃ d, HasDerivAt (fun s => Real.log (profAt K.Cpr K.q D.z.im x.1 y.1 s)) d s ∧
      K.q * heightLength (1 - s) D.z.im ^ 2 / 4 ≤ d)
    {Cq' : ℝ} (hCq' : 0 < Cq')
    (hconv : ∀ t : ℝ, 0 ≤ t → t ≤ D.T → ∑ w : Λ, M6.sqProfile K.Cpr K.q (heightLength (1 - t) D.z.im) x.1 w.1 *
        M6.sqProfile K.Cpr K.q (heightLength (1 - t) D.z.im) w.1 y.1 ≤
      Cq' * min (heightLength (1 - t) D.z.im) (heightLength (1 - t) D.z.im ^ 2 *
        M6.sqProfile K.Cpr K.q (heightLength (1 - t) D.z.im) x.1 y.1))
    {cq CqN ℓ : ℝ} (hcq : 0 < cq) (hℓ : 0 ≤ ℓ)
    (hnear : ∀ s : ℝ, (Tf : ℝ) < s → s ≤ D.T →
      cq / (1 + ℓ) ≤ profAt K.Cpr K.q D.z.im x.1 y.1 s ∧ profAt K.Cpr K.q D.z.im x.1 y.1 s ≤ 1 / (1 + ℓ))
    {N : Set ℝ} (hNm : MeasurableSet N) (hsub : Set.Ioc (Tf : ℝ) D.T ⊆ N)
    (hFi : IntegrableOn (fun s => heightLength (1 - s) D.z.im / profAt K.Cpr K.q D.z.im x.1 y.1 s +
      heightLength (1 - s) D.z.im ^ (3 / 2 : ℝ) / √(profAt K.Cpr K.q D.z.im x.1 y.1 s)) N)
    (hFb : ∫ s in N, (heightLength (1 - s) D.z.im / profAt K.Cpr K.q D.z.im x.1 y.1 s +
      heightLength (1 - s) D.z.im ^ (3 / 2 : ℝ) / √(profAt K.Cpr K.q D.z.im x.1 y.1 s)) ≤ CqN)
    (hF0 : ∀ s ∈ N, 0 ≤ heightLength (1 - s) D.z.im / profAt K.Cpr K.q D.z.im x.1 y.1 s +
      heightLength (1 - s) D.z.im ^ (3 / 2 : ℝ) / √(profAt K.Cpr K.q D.z.im x.1 y.1 s))
    (hq128 : 2 * (K.CqB / (M : ℝ) ^ 2) / √K.Cmom + 8 * CS * K.CB ≤ K.q / 128)
    {L b : ℝ} (hL : 0 < L) (hLT : heightLength (1 - Tf) D.z.im ≤ L) (hb0 : 0 ≤ b) (hLM : L ≤ (M : ℝ) ^ b)
    (hsmallF : (1 / 2) * K₀ * (4 * (K.CB * K.Cop ^ 4 * Cq' / M) / K.Cmom) * ((1 + 2 * b) * (1 + Real.log M)) ≤ 1 / 4)
    (hsmallN : (2 * √K.Cmom * (K.CqB / (M : ℝ) ^ 2) + 8 * CS * K.CB * K.Cmom ^ (3 / 4 : ℝ)) / cq * CqN ≤ K.Cmom / 8)
    (gp : ℝ≥0 → Ω → Λ → ℂ) (Live : ℝ≥0 → Ω → Prop)
    (hLive : ∀ s ω, Live s ω → (s : ℝ) ≤ D.T ∧ ∀ u ≤ s, ∃ G J,
      D.Base u (hermitianBM D.S W u ω) (gp u ω) G J ∧ ((u : ℝ), coords W u ω, gp u ω, G, J) ∈ goodF D K x y) :
    P {ω | ¬ ∀ s : ℝ≥0, Live s ω →
        M6.blockMoment (shiftedResolvent (hermitianBM D.S W s ω) D.S s D.z (gp s ω)) x y ≤
          K.Cmom / 2 * M6.sqProfile K.Cpr K.q (heightLength (1 - s) D.z.im) x.1 y.1} ≤
      ENNReal.ofReal (2 * Real.exp (-((3 / 4) ^ 2 /
        (K₁ ^ 2 * (4 * (K.CB * K.Cop ^ 4 * Cq' / M) / K.Cmom) * ((1 + 2 * b) * (1 + Real.log M)))) / 2)) +
      ENNReal.ofReal (2 * Real.exp (-((K.Cmom * cq / (4 * (1 + ℓ))) ^ 2 /
        (4 * K.Cmom * (K.CB * K.Cop ^ 4 * Cq' / M) * CqN / (1 + ℓ) ^ 2)) / 2)) := by
  have hM0 : 0 < M := hM
  have hM1r : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hT0 : 0 ≤ D.T := hstart.1.2
  have hCq : 0 < K.Cpr * K.q := mul_pos hCpr (by linarith)
  have hWk : 0 < K.CB * K.Cop ^ 4 * Cq' / M := by positivity
  obtain ⟨σ, gs, Z, NZ, DZ, BZ, hσ, hσ1, hgsC, hZ, hNZ, hD, hae⟩ :=
    block_path hIto hcs hcs' ha hab hb' hΛ cd hcd hdeg hM D hDS hzre hη0 hη1 hT1 hT hTη hc _ hclosed hstart x y hW hW'
  have hWc' : IsBrownianFamily P ℱ.rightCont (fun ι : CubeDirection Λ M => W ι.toLattice) :=
    QD.Lib.ItoTools.brownian_subfamily hW' QD.Lib.toLattice_injective
  set sT : ℝ≥0 := D.T.toNNReal with hsT
  have hsTc : (sT : ℝ) = D.T := Real.coe_toNNReal _ hT0
  have hTfsT : Tf ≤ sT := by rw [← NNReal.coe_le_coe, hsTc]; exact hTfT
  -- the facts at the times before `σ` and `T`
  have hP : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ σ ω → (t : ℝ) ≤ D.T →
      Z t ω = blockL x y (Matrix.of.symm (pathRes D W gs t ω)) ∧
      Z t ω = Z 0 ω + (NZ t ω - NZ 0 ω) + timeIntegral (fun s => DZ s ω) 0 t ∧
      (∀ ι, BZ ι t ω = noise D.S t (pathRes D W gs t ω) x y ι) ∧
      DZ t ω = ((∑ b : Root Λ, block (rootDrift D.S t (pathRes D W gs t ω) b) x y : Matrix (Fin M) (Fin M) ℂ) :
        Fin M → Fin M → ℂ) ∧
      Bounds D K x y t (pathRes D W gs t ω) := by
    filter_upwards [hae] with ω hω t htσ htT
    obtain ⟨-, hgood, hrest⟩ := hω
    obtain ⟨e1, e2, e3, e4⟩ := hrest t htσ htT
    obtain ⟨G, J, hB, hF⟩ := hgsC t ω (hgood t htσ)
    have hG : G = pathRes D W gs t ω :=
      (hB.spec D hη0 hc (D.len_pos hT t) (htT.trans hT1) fun h => lt_of_le_of_lt htT (hTη h)).1
    have hb : Bounds D K x y t G := hF.2
    exact ⟨e1, e2, e3, e4, hG ▸ hb⟩
  -- the far run
  set τ : Ω → WithTop ℝ≥0 := fun ω => ((min (σ ω) Tf : ℝ≥0) : WithTop ℝ≥0) with hτdef
  have hτ : IsStoppingTime ℱ.rightCont τ := isStoppingTime_min_const hσ Tf
  have hτTf : ∀ ω, τ ω ≤ Tf := fun ω => WithTop.coe_le_coe.2 (min_le_right _ _)
  have hτle : ∀ ω (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ τ ω → t ≤ σ ω ∧ (t : ℝ) ≤ D.T := fun ω t ht => by
    have h := WithTop.coe_le_coe.1 ht
    exact ⟨h.trans (min_le_left _ _), (NNReal.coe_le_coe.2 (h.trans (min_le_right _ _))).trans hTfT⟩
  have hTfb : 0 < 1 - (Tf : ℝ) + D.z.im := by linarith
  have hdecF : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω →
      Z t ω = Z 0 ω + (NZ t ω - NZ 0 ω) + timeIntegral (fun s => DZ s ω) 0 t := by
    filter_upwards [hP] with ω hω t ht
    obtain ⟨h1, h2⟩ := hτle ω t ht
    exact (hω t h1 h2).2.1
  have hptF : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ ω →
      normMoment (Z s ω) ≤ K.Cmom * profAt K.Cpr K.q D.z.im x.1 y.1 s ∧
      (∀ ψ ψ' : Fin M → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 →
        ∑ ι, ‖star ψ ⬝ᵥ (BZ ι s ω *ᵥ ψ')‖ ^ 2 ≤
          K.CB * K.Cop ^ 4 * Cq' / M * heightLength (1 - s) D.z.im ^ 2 * profAt K.Cpr K.q D.z.im x.1 y.1 s) ∧
      ((s : ℝ) < Tf →
        ‖Matrix.of (DZ s ω)‖ ≤ K.CqB / (M : ℝ) ^ 2 *
          (heightLength (1 - s) D.z.im ^ 2 * profile K.Cpr K.q (heightLength (1 - s) D.z.im) x.1 y.1) ∧
        (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm ((8 : ℕ) : ℝ) (∑ i, (BZ i s ω)ᴴ * BZ i s ω) ≤
          K.CB * K.Cmom * heightLength (1 - s) D.z.im ^ 2 * profAt K.Cpr K.q D.z.im x.1 y.1 s ∧
        (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm ((8 : ℕ) : ℝ) (∑ i, BZ i s ω * (BZ i s ω)ᴴ) ≤
          K.CB * K.Cmom * heightLength (1 - s) D.z.im ^ 2 * profAt K.Cpr K.q D.z.im x.1 y.1 s) := by
    filter_upwards [hP] with ω hω s hs
    obtain ⟨h1, h2⟩ := hτle ω s hs
    obtain ⟨hZs, -, hBs, hDs, hBd⟩ := hω s h1 h2
    obtain ⟨p1, p2, -, p4, -, p6, -⟩ := run_point D K x y h2 hBd hCq'.le hCB.le hCqB (hconv s s.coe_nonneg h2)
    simp only [hZs, hDs, hBs]
    exact ⟨p1, p2, fun hsf => ⟨p4, p6 (hTf ▸ hsf)⟩⟩
  have h0F : ∀ᵐ ω ∂P, normMoment (Z 0 ω) ≤ K.Cmom * profAt K.Cpr K.q D.z.im x.1 y.1 0 / 32 := by
    filter_upwards [hae, hP] with ω hω hPω
    obtain ⟨hc0, hgood, -⟩ := hω
    have h00 : ((0 : ℝ≥0) : ℝ) ≤ D.T := by rw [NNReal.coe_zero]; exact hT0
    obtain ⟨hZ0, -⟩ := hPω 0 zero_le h00
    obtain ⟨G, J, hB, -⟩ := hgsC 0 ω (hgood 0 zero_le)
    have hG : G = pathRes D W gs 0 ω :=
      (hB.spec D hη0 hc (D.len_pos hT _) (h00.trans hT1) fun h => lt_of_le_of_lt h00 (hTη h)).1
    have hH0 : hermitianBM D.S W 0 ω = 0 := by rw [hermitianBM_eq_input, hc0, input_zero]
    rw [hH0, NNReal.coe_zero] at hB
    rw [hZ0, ← hG]
    exact h0 _ G J hB
  obtain ⟨E₁, hE₁, hfarω⟩ := far_run (W := fun ι : CubeDirection Λ M => W ι.toLattice) (x := x.1) (y := y.1) hItoF
    hMax hWc' hM0 hF1 hF2 hK hK₁ hK₁0 hCS hCm hCpr hq hη1 hWk hZ hNZ hD hτ hτTf hTfb hdecF hfar hptF hq128 h0F hL
    hLT hb0 hM1r hLM hsmallF
  -- the near run
  set ρ : Ω → WithTop ℝ≥0 := fun ω => ((min (σ ω) sT : ℝ≥0) : WithTop ℝ≥0) with hρdef
  have hρ : IsStoppingTime ℱ.rightCont ρ := isStoppingTime_min_const hσ sT
  have hρT : ∀ ω, ρ ω ≤ sT := fun ω => WithTop.coe_le_coe.2 (min_le_right _ _)
  have hρle : ∀ ω (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ ρ ω → t ≤ σ ω ∧ (t : ℝ) ≤ D.T := fun ω t ht => by
    have h := WithTop.coe_le_coe.1 ht
    refine ⟨h.trans (min_le_left _ _), ?_⟩
    rw [← hsTc]
    exact NNReal.coe_le_coe.2 (h.trans (min_le_right _ _))
  have hdecN : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ ρ ω →
      Z t ω = Z 0 ω + (NZ t ω - NZ 0 ω) + timeIntegral (fun s => DZ s ω) 0 t := by
    filter_upwards [hP] with ω hω t ht
    obtain ⟨h1, h2⟩ := hρle ω t ht
    exact (hω t h1 h2).2.1
  have hptN : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ ρ ω → Tf ≤ s →
      normMoment (Z s ω) ≤ K.Cmom * profAt K.Cpr K.q D.z.im x.1 y.1 s ∧
      (∀ ψ ψ' : Fin M → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 →
        ∑ ι, ‖star ψ ⬝ᵥ (BZ ι s ω *ᵥ ψ')‖ ^ 2 ≤ K.CB * K.Cop ^ 4 * Cq' / M * heightLength (1 - s) D.z.im) ∧
      (Tf < s →
        ‖Matrix.of (DZ s ω)‖ ≤ K.CqB / (M : ℝ) ^ 2 * heightLength (1 - s) D.z.im ^ (3 / 2 : ℝ) ∧
        (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm ((8 : ℕ) : ℝ) (∑ i, (BZ i s ω)ᴴ * BZ i s ω) ≤
          K.CB * K.Cmom ^ (3 / 4 : ℝ) * heightLength (1 - s) D.z.im ∧
        (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm ((8 : ℕ) : ℝ) (∑ i, BZ i s ω * (BZ i s ω)ᴴ) ≤
          K.CB * K.Cmom ^ (3 / 4 : ℝ) * heightLength (1 - s) D.z.im) := by
    filter_upwards [hP] with ω hω s hs _
    obtain ⟨h1, h2⟩ := hρle ω s hs
    obtain ⟨hZs, -, hBs, hDs, hBd⟩ := hω s h1 h2
    obtain ⟨p1, -, p3, -, p5, -, p7⟩ := run_point D K x y h2 hBd hCq'.le hCB.le hCqB (hconv s s.coe_nonneg h2)
    simp only [hZs, hDs, hBs]
    exact ⟨p1, p3, fun hsf => ⟨p5, p7 (hTf ▸ NNReal.coe_lt_coe.2 hsf)⟩⟩
  obtain ⟨E₂, hE₂, hnearω⟩ := near_run (W := fun ι : CubeDirection Λ M => W ι.toLattice) (x := x.1) (y := y.1)
    hMax hWc' hM0 hF1 h3 hCS hCm hCq (by linarith) (div_nonneg hCqB (sq_nonneg _)) hCB.le hWk hcq hℓ hZ hNZ hD hρ
    hρT (by rw [hsTc]; exact hT) hTfsT hdecN hptN (fun s h1 h2 => hnear s h1 (hsTc ▸ h2)) hNm
    (by rw [hsTc]; exact hsub) hFi hFb hF0 hsmallN
  -- the event
  have hbad : {ω | ¬ ∀ s : ℝ≥0, Live s ω →
      M6.blockMoment (shiftedResolvent (hermitianBM D.S W s ω) D.S s D.z (gp s ω)) x y ≤
        K.Cmom / 2 * M6.sqProfile K.Cpr K.q (heightLength (1 - s) D.z.im) x.1 y.1} ≤ᵐ[P] (E₁ ∪ E₂ : Set Ω) := by
    filter_upwards [hP, hfarω, hnearω] with ω hPω hfω hnω hbadω
    by_contra hnot
    have n1 : ω ∉ E₁ := fun h => hnot (Or.inl h)
    have n2 : ω ∉ E₂ := fun h => hnot (Or.inr h)
    refine hbadω fun s hs => ?_
    obtain ⟨hsT, hall⟩ := hLive s ω hs
    have hgood : ∀ u ≤ s, ((u : ℝ), coords W u ω) ∈ D.good (goodF D K x y) := fun u hu => by
      obtain ⟨G, J, hB, hF⟩ := hall u hu
      exact ⟨⟨u.coe_nonneg, (NNReal.coe_le_coe.2 hu).trans hsT⟩, gp u ω, G, J, hB, hF⟩
    have hsσ : s ≤ σ ω := hσ1 ω s hsT hgood
    have heq : gs s ω = gp s ω := by
      obtain ⟨G, J, hB, -⟩ := hgsC s ω (hgood s le_rfl)
      obtain ⟨G', J', hB', -⟩ := hall s le_rfl
      exact huniq s hsT _ (isHermitian_input _ _) _ _ _ _ _ _ hB hB'
    obtain ⟨hZs, -⟩ := hPω s hsσ hsT
    have hY : M6.blockMoment (shiftedResolvent (hermitianBM D.S W s ω) D.S s D.z (gp s ω)) x y =
        normMoment (Z s ω) := by
      rw [hZs, normMoment_blockL, pathRes, heq]
    rw [hY]
    have hfs := profAt_pos x.1 y.1 hCq (η := D.z.im) (t := s) (by linarith)
    have hpos := mul_pos hCm hfs
    change normMoment (Z s ω) ≤ K.Cmom / 2 * profAt K.Cpr K.q D.z.im x.1 y.1 s
    by_cases hsf : (s : ℝ) ≤ Tf
    · have hτs : (s : WithTop ℝ≥0) ≤ τ ω := WithTop.coe_le_coe.2 (le_min hsσ (NNReal.coe_le_coe.1 hsf))
      have := hfω n1 s hτs
      linarith
    · push Not at hsf
      have hsf' : Tf < s := NNReal.coe_lt_coe.1 hsf
      have hρs : (s : WithTop ℝ≥0) ≤ ρ ω :=
        WithTop.coe_le_coe.2 (le_min hsσ (by rw [← NNReal.coe_le_coe, hsTc]; exact hsT))
      have hTfτ : (Tf : WithTop ℝ≥0) ≤ τ ω := WithTop.coe_le_coe.2 (le_min (hsf'.le.trans hsσ) le_rfl)
      have := hnω n2 s hρs hsf' (hfω n1 Tf hTfτ).le
      linarith
  exact (measure_mono_ae hbad).trans ((measure_union_le E₁ E₂).trans (add_le_add hE₁ hE₂))

end QD.M6Moment
