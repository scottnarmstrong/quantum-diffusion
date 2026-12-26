module

public import QD.Proofs.M6Pole.Facts
public import QD.Lib.BlockRunPath
public import QD.Lib.BlockRunStop
public import QD.Lib.ItoTools

/-!
# Lemma 10.10: one block

Along the stopped path of `block_path` with the good set `goodP`, the far run up to `min(σ, T_f)` and the near run up to
`min(σ, T)` give two events whose union contains, up to a null set, the event that some level of `𝒦_{xy}` exceeds `3C_op/4` at
a time `s` up to which the trace field `gp` is the solution with the stopping bounds: such an `s` is before `σ`, `gp = gs` up to
`s` by uniqueness, and the level is `F(c_s Z_s)` (`level_eq`). Before `T_f` the far run gives `< C_op/2`; after it the near run,
started from the far bound at `T_f`, gives `< 3C_op/4` (`block_bound`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal Matrix.Norms.L2Operator

namespace QD.M6Pole

open QD.Lib.BlockRun QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {F : Matrix (Fin M) (Fin M) ℂ → ℝ}

/-- **One block.** -/
theorem block_bound (hIto : QD.M2Ito.Stmt) (hItoF : QD.ItoFormula.Stmt) (hMax : QD.M6MaximumClaim.Stmt)
    {cstar a b' : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b') (hb' : b' < 2) {n : ℕ}
    (hΛ : IsCubeOfSide Λ n) (cd : Cond) (hcd : ∀ x j, cstar ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) (hM : 1 ≤ M)
    (D : Setup Λ M) (hDS : D.S = walkMatrix cd Λ) (hzre : D.z.re ∈ Set.Icc a b') (hη0 : 0 ≤ D.z.im)
    (hη1 : D.z.im ≤ 1) (hT1 : D.T ≤ 1) (hT : 0 < 1 - D.T + D.z.im) (hTη : D.z.im = 0 → D.T < 1) (hc : 0 < D.c)
    (K : Consts) (hCpr : 0 < K.Cpr) (hq40 : 40 ≤ K.q) (hq : 128 * (32 * K.CB + 1) ≤ K.q) (hCB : 0 < K.CB)
    (hCqB : 0 ≤ K.CqB) (hCop : 16 < K.Cop) (x y : Λ)
    (hclosed : IsClosed (D.good (goodP D K x y)))
    (hstart : ((0 : ℝ), (0 : CubeDirection Λ M → ℝ)) ∈ D.good (goodP D K x y))
    (huniq : ∀ t : ℝ, t ≤ D.T → ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H'.IsHermitian → ∀ g g' G G' J J',
      D.Base t H' g G J → D.Base t H' g' G' J' → g = g')
    (hF : ∀ B, M6.IsPoleLevel K.Cop (dilation B) (F B)) (hFs : ContDiff ℝ 2 F) (hlow : ∀ B, K.Cop / 16 ≤ F B)
    (hLuniq : ∀ (B : Matrix (Fin M) (Fin M) ℂ) (l₁ l₂ : ℝ), M6.IsPoleLevel K.Cop (dilation B) l₁ →
      M6.IsPoleLevel K.Cop (dilation B) l₂ → l₁ = l₂)
    (h0 : ∀ g G J, D.Base 0 0 g G J →
      F (cInv K.Cpr K.q D.z.im x.1 y.1 0 • Matrix.of (blockL x y (Matrix.of.symm G))) < K.Cop / 4)
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) (hW' : IsBrownianFamily P ℱ.rightCont W)
    {K₀ K₁ : ℝ} (hK₀ : ∀ r, |deriv (deriv trans) r| ≤ K₀) (hK₁ : ∀ r, |deriv trans r| ≤ K₁) (hK₁0 : 0 < K₁)
    {Tf : ℝ≥0} (hTf : (Tf : ℝ) = K.Tf) (hTfT : (Tf : ℝ) ≤ D.T)
    (hfar : ∀ s : ℝ, 0 ≤ s → s < Tf → ∃ d, HasDerivAt (fun s => Real.log (profAt K.Cpr K.q D.z.im x.1 y.1 s)) d s ∧
      K.q * heightLength (1 - s) D.z.im ^ 2 / 4 ≤ d)
    {Cq' : ℝ} (hCq' : 0 < Cq')
    (hconv : ∀ t : ℝ, 0 ≤ t → t ≤ D.T → ∑ w : Λ, M6.sqProfile K.Cpr K.q (heightLength (1 - t) D.z.im) x.1 w.1 *
        M6.sqProfile K.Cpr K.q (heightLength (1 - t) D.z.im) w.1 y.1 ≤
      Cq' * min (heightLength (1 - t) D.z.im) (heightLength (1 - t) D.z.im ^ 2 *
        M6.sqProfile K.Cpr K.q (heightLength (1 - t) D.z.im) x.1 y.1))
    {CqN : ℝ} {N : Set ℝ} (hNm : MeasurableSet N) (hsub : Set.Ioc (Tf : ℝ) D.T ⊆ N)
    (hFi : IntegrableOn (fun s => heightLength (1 - s) D.z.im / profAt K.Cpr K.q D.z.im x.1 y.1 s +
      heightLength (1 - s) D.z.im ^ (3 / 2 : ℝ) / √(profAt K.Cpr K.q D.z.im x.1 y.1 s)) N)
    (hFb : ∫ s in N, (heightLength (1 - s) D.z.im / profAt K.Cpr K.q D.z.im x.1 y.1 s +
      heightLength (1 - s) D.z.im ^ (3 / 2 : ℝ) / √(profAt K.Cpr K.q D.z.im x.1 y.1 s)) ≤ CqN)
    (hF0 : ∀ s ∈ N, 0 ≤ heightLength (1 - s) D.z.im / profAt K.Cpr K.q D.z.im x.1 y.1 s +
      heightLength (1 - s) D.z.im ^ (3 / 2 : ℝ) / √(profAt K.Cpr K.q D.z.im x.1 y.1 s))
    (hsmall : K.CqB / (M : ℝ) ^ 2 + 192 * K.CB * Cq' * K.Cop ^ 3 / M +
      384 * 32 ^ 8 * K.CB * Cq' * K.Cmom ^ 4 / K.Cop ^ 5 ≤ 3 * K.Cop)
    (hsmallN : (K.CqB / (M : ℝ) ^ 2 + 96 * K.CB * √K.Cop + 192 * K.CB * K.Cop ^ 3 * Cq' / M +
      384 * 32 ^ 8 * K.CB * Cq' * K.Cmom ^ 4 / K.Cop ^ 5) * CqN ≤ K.Cop / 8)
    {L b : ℝ} (hL : 0 < L) (hLT : heightLength (1 - D.T) D.z.im ≤ L) (hb0 : 0 ≤ b) (hLM : L ≤ (M : ℝ) ^ b)
    (hsmallF : (1 / 2) * (K₀ / (8 * K.Cop) / (8 * K.Cop)) * (2 * (K.CB * K.Cop ^ 4 * Cq' / M)) *
      ((1 + 2 * b) * (1 + Real.log M)) ≤ 1 / 4)
    (gp : ℝ≥0 → Ω → Λ → ℂ) (Live : ℝ≥0 → Ω → Prop)
    (hLive : ∀ s ω, Live s ω → (s : ℝ) ≤ D.T ∧ ∀ u ≤ s, ∃ G J,
      D.Base u (hermitianBM D.S W u ω) (gp u ω) G J ∧ ((u : ℝ), coords W u ω, gp u ω, G, J) ∈ goodP D K x y) :
    P {ω | ¬ ∀ s : ℝ≥0, Live s ω → ∀ lam : ℝ, M6.IsPoleLevel K.Cop (M6.scaledDilation K.Cpr K.q
        (heightLength (1 - s) D.z.im) (shiftedResolvent (hermitianBM D.S W s ω) D.S s D.z (gp s ω)) x y) lam →
        lam ≤ 3 * K.Cop / 4} ≤
      ENNReal.ofReal (2 * Real.exp (-((3 / 4) ^ 2 / ((K₁ / (8 * K.Cop)) ^ 2 * (2 * (K.CB * K.Cop ^ 4 * Cq' / M)) *
        ((1 + 2 * b) * (1 + Real.log M)))) / 2)) +
      ENNReal.ofReal (2 * Real.exp (-((K.Cop / 8) ^ 2 /
        (2 * (K.CB * K.Cop ^ 4 * Cq' / M) * ((1 + 2 * b) * (1 + Real.log M)))) / 2)) := by
  have hT0 : 0 ≤ D.T := hstart.1.2
  have hCq : 0 < K.Cpr * K.q := mul_pos hCpr (by linarith)
  obtain ⟨σ, gs, Z, NZ, DZ, BZ, hσ, hσ1, hgsC, hZ, hNZ, hD, hae⟩ :=
    block_path hIto hcs hcs' ha hab hb' hΛ cd hcd hdeg hM D hDS hzre hη0 hη1 hT1 hT hTη hc _ hclosed hstart x y hW hW'
  have hWc' : IsBrownianFamily P ℱ.rightCont (fun ι : CubeDirection Λ M => W ι.toLattice) :=
    QD.Lib.ItoTools.brownian_subfamily hW' QD.Lib.toLattice_injective
  set sT : ℝ≥0 := D.T.toNNReal with hsT
  have hsTc : (sT : ℝ) = D.T := Real.coe_toNNReal _ hT0
  -- the facts at the times before `σ` and `T`
  have hP : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ σ ω → (t : ℝ) ≤ D.T →
      Z t ω = blockL x y (Matrix.of.symm (pathRes D W gs t ω)) ∧
      Z t ω = Z 0 ω + (NZ t ω - NZ 0 ω) + timeIntegral (fun s => DZ s ω) 0 t ∧
      (∀ ι, BZ ι t ω = noise D.S t (pathRes D W gs t ω) x y ι) ∧
      DZ t ω = ((∑ b : Root Λ, block (rootDrift D.S t (pathRes D W gs t ω) b) x y : Matrix (Fin M) (Fin M) ℂ) :
        Fin M → Fin M → ℂ) ∧
      PoleBounds D K x y t (pathRes D W gs t ω) := by
    filter_upwards [hae] with ω hω t htσ htT
    obtain ⟨-, hgood, hrest⟩ := hω
    obtain ⟨e1, e2, e3, e4⟩ := hrest t htσ htT
    obtain ⟨G, J, hB, hF'⟩ := hgsC t ω (hgood t htσ)
    have hG : G = pathRes D W gs t ω :=
      (hB.spec D hη0 hc (D.len_pos hT t) (htT.trans hT1) fun h => lt_of_le_of_lt htT (hTη h)).1
    have hb : PoleBounds D K x y t G := hF'.2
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
      (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm 16 (Matrix.of (Z s ω)) ^ 2 ≤
        K.Cmom * profAt K.Cpr K.q D.z.im x.1 y.1 s ∧
      (∀ ψ ψ' : Fin M → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 →
        ∑ ι, ‖star ψ ⬝ᵥ (BZ ι s ω *ᵥ ψ')‖ ^ 2 ≤
          K.CB * K.Cop ^ 4 * Cq' / M * heightLength (1 - s) D.z.im ^ 2 * profAt K.Cpr K.q D.z.im x.1 y.1 s) ∧
      ((s : ℝ) < Tf →
        ‖Matrix.of (DZ s ω)‖ ≤ K.CqB / (M : ℝ) ^ 2 *
          (heightLength (1 - s) D.z.im ^ 2 * profile K.Cpr K.q (heightLength (1 - s) D.z.im) x.1 y.1) ∧
        ‖∑ i, BZ i s ω * (BZ i s ω)ᴴ‖ ≤
          K.CB * K.Cop ^ 2 * heightLength (1 - s) D.z.im ^ 2 * profAt K.Cpr K.q D.z.im x.1 y.1 s ∧
        ‖∑ i, (BZ i s ω)ᴴ * BZ i s ω‖ ≤
          K.CB * K.Cop ^ 2 * heightLength (1 - s) D.z.im ^ 2 * profAt K.Cpr K.q D.z.im x.1 y.1 s) := by
    filter_upwards [hP] with ω hω s hs
    obtain ⟨h1, h2⟩ := hτle ω s hs
    obtain ⟨hZs, -, hBs, hDs, hBd⟩ := hω s h1 h2
    obtain ⟨p1, p2, -, p4, -, p6, -⟩ := pole_point D K x y h2 hBd hCq'.le hCB.le hCqB (hconv s s.coe_nonneg h2)
    simp only [hZs, hDs, hBs]
    exact ⟨p1, p2, fun hsf => ⟨p4, p6 (hTf ▸ hsf)⟩⟩
  have h0F : ∀ᵐ ω ∂P, F (cInv K.Cpr K.q D.z.im x.1 y.1 0 • Matrix.of (Z 0 ω)) < K.Cop / 4 := by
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
  have hLTf : heightLength (1 - Tf) D.z.im ≤ L := (QD.Lib.DoublingScales.heightLength_le hTfT hT).trans hLT
  obtain ⟨E₁, hE₁, hfarω⟩ := far_run (W := fun ι : CubeDirection Λ M => W ι.toLattice) (x := x.1) (y := y.1) hItoF
    hMax hWc' hM hF hFs hlow hCop hK₀ hK₁ hK₁0 hCpr hq40 hq hη1 hCB hCq' hZ hNZ hD hτ hτTf hTfb hdecF hfar hptF
    (by linarith) h0F hL hLTf hb0 hLM hsmallF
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
      (∀ ψ ψ' : Fin M → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 →
        ∑ ι, ‖star ψ ⬝ᵥ (BZ ι s ω *ᵥ ψ')‖ ^ 2 ≤
          K.CB * K.Cop ^ 4 * Cq' / M * heightLength (1 - s) D.z.im ^ 2 * profAt K.Cpr K.q D.z.im x.1 y.1 s) ∧
      (Tf < s →
        (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm 16 (Matrix.of (Z s ω)) ^ 2 ≤
          K.Cmom * profAt K.Cpr K.q D.z.im x.1 y.1 s ∧
        (∀ ψ ψ' : Fin M → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 →
          ∑ ι, ‖star ψ ⬝ᵥ (BZ ι s ω *ᵥ ψ')‖ ^ 2 ≤ K.CB * K.Cop ^ 4 * Cq' / M * heightLength (1 - s) D.z.im) ∧
        ‖Matrix.of (DZ s ω)‖ ≤ K.CqB / (M : ℝ) ^ 2 * heightLength (1 - s) D.z.im ^ (3 / 2 : ℝ) ∧
        ‖∑ i, BZ i s ω * (BZ i s ω)ᴴ‖ ≤ K.CB * K.Cop ^ (3 / 2 : ℝ) * heightLength (1 - s) D.z.im ∧
        ‖∑ i, (BZ i s ω)ᴴ * BZ i s ω‖ ≤ K.CB * K.Cop ^ (3 / 2 : ℝ) * heightLength (1 - s) D.z.im) := by
    filter_upwards [hP] with ω hω s hs _
    obtain ⟨h1, h2⟩ := hρle ω s hs
    obtain ⟨hZs, -, hBs, hDs, hBd⟩ := hω s h1 h2
    obtain ⟨p1, p2, p3, -, p5, -, p7⟩ := pole_point D K x y h2 hBd hCq'.le hCB.le hCqB (hconv s s.coe_nonneg h2)
    simp only [hZs, hDs, hBs]
    exact ⟨p2, fun hsf => ⟨p1, p3, p5, p7 (hTf ▸ NNReal.coe_lt_coe.2 hsf)⟩⟩
  obtain ⟨E₂, hE₂, hnearω⟩ := near_run (W := fun ι : CubeDirection Λ M => W ι.toLattice) (x := x.1) (y := y.1)
    hItoF hMax hWc' hM hF hFs hlow hCop hCpr hq40 hη1 hCB hCq' hCqB hZ hNZ hD hρ hρT (by rw [hsTc]; exact hT) hdecN
    hptN hNm (by rw [hsTc]; exact hsub) hFi hFb hF0 hsmallN hL (by rw [hsTc]; exact hLT) hb0 hLM
  -- the event
  have hbad : {ω | ¬ ∀ s : ℝ≥0, Live s ω → ∀ lam : ℝ, M6.IsPoleLevel K.Cop (M6.scaledDilation K.Cpr K.q
        (heightLength (1 - s) D.z.im) (shiftedResolvent (hermitianBM D.S W s ω) D.S s D.z (gp s ω)) x y) lam →
        lam ≤ 3 * K.Cop / 4} ≤ᵐ[P] (E₁ ∪ E₂ : Set Ω) := by
    filter_upwards [hP, hfarω, hnearω] with ω hPω hfω hnω hbadω
    by_contra hnot
    have n1 : ω ∉ E₁ := fun h => hnot (Or.inl h)
    have n2 : ω ∉ E₂ := fun h => hnot (Or.inr h)
    refine hbadω fun s hs lam hl => ?_
    obtain ⟨hsT, hall⟩ := hLive s ω hs
    have hgood : ∀ u ≤ s, ((u : ℝ), coords W u ω) ∈ D.good (goodP D K x y) := fun u hu => by
      obtain ⟨G, J, hB, hF'⟩ := hall u hu
      exact ⟨⟨u.coe_nonneg, (NNReal.coe_le_coe.2 hu).trans hsT⟩, gp u ω, G, J, hB, hF'⟩
    have hsσ : s ≤ σ ω := hσ1 ω s hsT hgood
    have heq : gs s ω = gp s ω := by
      obtain ⟨G, J, hB, -⟩ := hgsC s ω (hgood s le_rfl)
      obtain ⟨G', J', hB', -⟩ := hall s le_rfl
      exact huniq s hsT _ (isHermitian_input _ _) _ _ _ _ _ _ hB hB'
    obtain ⟨hZs, -⟩ := hPω s hsσ hsT
    have hlam := level_eq hLuniq hF _ x y (cInv_mul_profile (x := x.1) (y := y.1) hCpr hq40 (t := s) (by linarith)) hl
    rw [← heq, ← pathRes, ← hZs] at hlam
    rw [hlam]
    by_cases hsf : (s : ℝ) ≤ Tf
    · have hτs : (s : WithTop ℝ≥0) ≤ τ ω := WithTop.coe_le_coe.2 (le_min hsσ (NNReal.coe_le_coe.1 hsf))
      have := hfω n1 s hτs
      linarith
    · push Not at hsf
      have hsf' : Tf < s := NNReal.coe_lt_coe.1 hsf
      have hρs : (s : WithTop ℝ≥0) ≤ ρ ω :=
        WithTop.coe_le_coe.2 (le_min hsσ (by rw [← NNReal.coe_le_coe, hsTc]; exact hsT))
      have hTfτ : (Tf : WithTop ℝ≥0) ≤ τ ω := WithTop.coe_le_coe.2 (le_min (hsf'.le.trans hsσ) le_rfl)
      exact (hnω n2 s hρs hsf'.le (hfω n1 Tf hTfτ)).le
  exact (measure_mono_ae hbad).trans ((measure_union_le E₁ E₂).trans (add_le_add hE₁ hE₂))

end QD.M6Pole
